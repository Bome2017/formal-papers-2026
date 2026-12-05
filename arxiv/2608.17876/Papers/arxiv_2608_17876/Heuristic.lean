module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, "Exact and Heuristic Methods
   for $\Gamma$-Robust Min-Max Problems", arXiv:2608.17876, https://arxiv.org/abs/2608.17876.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17876.Problem
public import Papers.arxiv_2608_17876.LowerLevelCounterpart

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bertsimas–Sim Heuristic for $\Gamma$-Robust Min-Max Problems (Section 3)

Formalization of Section 3 of Yasmine Beck,
*Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems* (`arXiv:2608.17876`):

1. **Deterministic min-max subproblems (`Proposition 1`)**: `subprobMinVal`,
   `exists_isMinOn_subprobValFun`, `subprobMinVal_le_of_mem`, `proposition_1`,
   `proposition_1_literal`, `heuristicLowerBound`, `subprobMinVal_le_heuristicLowerBound`,
   `heuristicLowerBound_le_robOptVal`, and `heuristicLowerBound_le_literalRobOptVal`.
2. **Heuristic algorithm (`Algorithm 2`) and `Theorem 2`**: `detSubprobSol`, `detSubprobSol_spec`,
   `heuristicEvalUpper`, `heuristicLoopStep`, `heuristicLoop`, `heuristicRunWith`, `heuristicRun`,
   `theorem_2_heuristic_of_solutions`, and `theorem_2_heuristic`.
3. **Bertsimas–Sim exactness conditions**: `heuristic_exact_of_exists_subprobValFun_eq`,
   `heuristicRun_exact_of_exists_subprobValFun_eq`, `heuristicRun_exact_of_Gamma_eq_nY`,
   zero-budget exactness (`one_mem_leeKwonIndexSet_zero`, `subprobObj_zero_one_eq_robustLowerObj`,
   `subprobValFun_zero_one_eq_robustLowerVal`, `heuristicRun_exact_of_Gamma_eq_zero`), and
   active-support exactness (`robustLowerObj_le_subprobObj_of_support_card_le`,
   `heuristicRun_exact_of_support_card_le`, `robustLowerObj_le_subprobObj_of_prefix_support`,
   `heuristicRun_exact_of_active_support`).

## Source correspondence

Corresponds to Section 3 of
`exact-heuristic-gamma-robust-min-max.tex`.

## Formalization Notes

Under the literal Eq. `\eqref{eq:rob-min-max}` objective $c^\top x + f^\top y$, Algorithm 2's
upper bound $U = c^\top x^* + \Phi_{\mathrm{rob}}(x^*)$ bounds the epigraph problem
`\eqref{eq:rob-min-max-epi}` (`robOptVal`) rather than literal `\eqref{eq:rob-min-max}`
(`literalRobOptVal`), whereas $L$ (`heuristicLowerBound`) lower-bounds both
(`proposition_1_literal`, `heuristicLowerBound_le_literalRobOptVal`). `theorem_2_heuristic` and
the Bertsimas–Sim exactness criteria hold for all $\Gamma : \mathbb{N}$ (extending
$\Gamma \in [n_y]$).
-/

namespace Papers.arxiv_2608_17876

public section

open Optimization PaperLib.Optimization
open scoped Matrix

/-! ### 1. Deterministic min-max subproblems and Proposition 1 -/

namespace GammaRobustMinMaxProblem

section DeterministicRelaxation

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

private lemma continuous_dotProduct_upper (c : (Fin nC ⊕ Fin nD) → ℝ) :
    Continuous (fun x : (Fin nC ⊕ Fin nD) → ℝ ↦ c ⬝ᵥ x) := by
  change Continuous (fun x : (Fin nC ⊕ Fin nD) → ℝ ↦ ∑ i, c i * x i)
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma sInf_eq_of_isMinOn {α : Type*} {S : Set α} {φ : α → ℝ} {a : α}
    (hMin : IsMinOn φ S a) (ha : a ∈ S) : sInf (φ '' S) = φ a :=
  le_antisymm (csInf_le ⟨φ a, by rintro _ ⟨b, hb, rfl⟩; exact hMin hb⟩ ⟨a, ha, rfl⟩)
    (le_csInf ⟨φ a, a, ha, rfl⟩ (by rintro _ ⟨b, hb, rfl⟩; exact hMin hb))

/-- Optimal objective value `v_ℓ = inf_{x ∈ P.feasUpper} (c ⬝ᵥ x + Φ_ℓ(x))` of the `ℓ`-th
deterministic min-max relaxation. -/
noncomputable def subprobMinVal (Γ ℓ : ℕ) : ℝ :=
  sInf ((fun x ↦ P.c ⬝ᵥ x + P.subprobValFun Γ ℓ x) '' P.feasUpper)

lemma subprobMinVal_def (Γ ℓ : ℕ) :
    P.subprobMinVal Γ ℓ =
      sInf ((fun x ↦ P.c ⬝ᵥ x + P.subprobValFun Γ ℓ x) '' P.feasUpper) := by rfl

/-- Under lower-level nonemptiness, compact joint feasibility, and bounded integer linking, each
deterministic min-max problem `min_{x ∈ X} (c^\top x + \Phi_\ell(x))` attains its minimum at some
`x^ℓ ∈ P.feasUpper` with objective value `P.subprobMinVal Γ ℓ`. -/
theorem exists_isMinOn_subprobValFun {I : Set (Fin nC ⊕ Fin nD)}
    (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
    (hlink : P.HasBoundedIntLowerLinking I) (Γ ℓ : ℕ) :
    ∃ xℓ ∈ P.feasUpper,
      IsMinOn (fun x ↦ P.c ⬝ᵥ x + P.subprobValFun Γ ℓ x) P.feasUpper xℓ ∧
        P.subprobMinVal Γ ℓ = P.c ⬝ᵥ xℓ + P.subprobValFun Γ ℓ xℓ := by
  obtain ⟨xℓ, hxℓ, hmin⟩ := exists_isMinOn_of_compact_finiteIntFiber
    (f₀ := fun x ↦ P.c ⬝ᵥ x) (g := P.subprobValFun Γ ℓ)
    (P.nonempty_feasUpper_of_compactJoint hne hcomp)
    (P.isCompact_feasUpper_of_compactJoint hne hcomp)
    (continuous_dotProduct_upper P.c).continuousOn
    (P.finite_restrict_feasUpper_of_hasBoundedIntLowerLinking hlink)
    (P.subprobValFun_dependsOnlyOn Γ ℓ ((hasBoundedIntLowerLinking_iff P I).mp hlink).2.1)
  exact ⟨xℓ, hxℓ, hmin, P.subprobMinVal_def Γ ℓ ▸ sInf_eq_of_isMinOn hmin hxℓ⟩

/-- For every `x ∈ P.feasUpper`, `P.subprobMinVal Γ ℓ ≤ P.c ⬝ᵥ x + P.subprobValFun Γ ℓ x`. -/
theorem subprobMinVal_le_of_mem {I : Set (Fin nC ⊕ Fin nD)}
    (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
    (hlink : P.HasBoundedIntLowerLinking I) {Γ ℓ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : x ∈ P.feasUpper) :
    P.subprobMinVal Γ ℓ ≤ P.c ⬝ᵥ x + P.subprobValFun Γ ℓ x := by
  obtain ⟨xℓ, _, hmin, hEq⟩ := P.exists_isMinOn_subprobValFun hne hcomp hlink Γ ℓ
  rw [hEq]; exact hmin hx

/-- Under binary lower-level domains, lower-level nonemptiness, compact joint feasibility,
bounded integer linking, and nonincreasing nonnegative deviations `P.Δf`, for every
`ℓ ∈ leeKwonIndexSet nY Γ`, `P.subprobMinVal Γ ℓ` is a valid lower bound on `P.robOptVal Γ`. -/
theorem proposition_1 {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) {Γ ℓ : ℕ} (hℓ : ℓ ∈ leeKwonIndexSet nY Γ) :
    P.subprobMinVal Γ ℓ ≤ P.robOptVal Γ := by
  obtain ⟨xStar, hxStar, _, _, _, hrob⟩ :=
    P.exists_isMinOn_epiFeasibleSet Γ hbin hne hcomp hlink
  have h1 : P.subprobMinVal Γ ℓ ≤ P.c ⬝ᵥ xStar + P.subprobValFun Γ ℓ xStar :=
    P.subprobMinVal_le_of_mem hne hcomp hlink hxStar
  have h2 : P.subprobValFun Γ ℓ xStar ≤ P.robustLowerVal Γ xStar :=
    P.subprobValFun_le_robustLowerVal hbin hord (one_le_of_mem_leeKwonIndexSet_uncond hℓ)
      ((hasNonemptyLowerLevel_iff P).mp hne xStar hxStar)
  linarith [h1, h2, hrob]

/-- Under the hypotheses of `proposition_1`, `P.subprobMinVal Γ ℓ` is also a valid lower bound on
`P.literalRobOptVal Γ`. -/
theorem proposition_1_literal {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) {Γ ℓ : ℕ} (hℓ : ℓ ∈ leeKwonIndexSet nY Γ) :
    P.subprobMinVal Γ ℓ ≤ P.literalRobOptVal Γ :=
  (P.proposition_1 hbin hne hcomp hlink hord hℓ).trans
    (P.robOptVal_le_literalRobOptVal Γ hbin hne hcomp hlink)

/-- Aggregated heuristic lower bound `L = max_{ℓ ∈ leeKwonIndexSet nY Γ} P.subprobMinVal Γ ℓ`. -/
noncomputable def heuristicLowerBound (Γ : ℕ) : ℝ :=
  (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ) fun ℓ ↦ P.subprobMinVal Γ ℓ

lemma heuristicLowerBound_def (Γ : ℕ) :
    P.heuristicLowerBound Γ =
      (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ) fun ℓ ↦
        P.subprobMinVal Γ ℓ := by rfl

/-- Every deterministic relaxation value `P.subprobMinVal Γ ℓ` for `ℓ ∈ leeKwonIndexSet nY Γ` is
at most `P.heuristicLowerBound Γ`. -/
theorem subprobMinVal_le_heuristicLowerBound {Γ ℓ : ℕ} (hℓ : ℓ ∈ leeKwonIndexSet nY Γ) :
    P.subprobMinVal Γ ℓ ≤ P.heuristicLowerBound Γ :=
  Finset.le_sup' (fun ℓ' ↦ P.subprobMinVal Γ ℓ') hℓ

/-- The aggregated heuristic lower bound `L = max_{ℓ ∈ \mathcal{L}} v_ℓ` is a valid lower bound
on `P.robOptVal Γ`. -/
theorem heuristicLowerBound_le_robOptVal {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) (Γ : ℕ) :
    P.heuristicLowerBound Γ ≤ P.robOptVal Γ :=
  Finset.sup'_le _ _ fun _ hℓ ↦ P.proposition_1 hbin hne hcomp hlink hord hℓ

/-- The aggregated heuristic lower bound `L = max_{ℓ ∈ \mathcal{L}} v_ℓ` is also a valid lower
bound on `P.literalRobOptVal Γ`. -/
theorem heuristicLowerBound_le_literalRobOptVal {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) (Γ : ℕ) :
    P.heuristicLowerBound Γ ≤ P.literalRobOptVal Γ :=
  (P.heuristicLowerBound_le_robOptVal hbin hne hcomp hlink hord Γ).trans
    (P.robOptVal_le_literalRobOptVal Γ hbin hne hcomp hlink)

end DeterministicRelaxation

/-! ### 2. Heuristic algorithm (`heuristicRun`) and bound validity -/

section HeuristicAlgorithm

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

/-- Optimal leader decision `x^ℓ` solving the `ℓ`-th deterministic min-max subproblem
`min_{x ∈ X} (c^\top x + \Phi_\ell(x))`. -/
noncomputable def detSubprobSol {I : Set (Fin nC ⊕ Fin nD)}
    (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
    (hlink : P.HasBoundedIntLowerLinking I) (Γ ℓ : ℕ) : (Fin nC ⊕ Fin nD) → ℝ :=
  Classical.choose (P.exists_isMinOn_subprobValFun hne hcomp hlink Γ ℓ)

/-- Specification of `P.detSubprobSol`: it is upper-level feasible and attains `P.subprobMinVal`. -/
theorem detSubprobSol_spec {I : Set (Fin nC ⊕ Fin nD)}
    (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
    (hlink : P.HasBoundedIntLowerLinking I) (Γ ℓ : ℕ) :
    P.detSubprobSol hne hcomp hlink Γ ℓ ∈ P.feasUpper ∧
      IsMinOn (fun x ↦ P.c ⬝ᵥ x + P.subprobValFun Γ ℓ x) P.feasUpper
        (P.detSubprobSol hne hcomp hlink Γ ℓ) ∧
      P.subprobMinVal Γ ℓ =
        P.c ⬝ᵥ P.detSubprobSol hne hcomp hlink Γ ℓ +
          P.subprobValFun Γ ℓ (P.detSubprobSol hne hcomp hlink Γ ℓ) :=
  Classical.choose_spec (P.exists_isMinOn_subprobValFun hne hcomp hlink Γ ℓ)

/-- Upper-level objective `c^\top x + \max_{\ell \in \mathcal{L}} \Phi_\ell(x)` evaluated via the
Lee–Kwon lower-level decomposition. -/
noncomputable def heuristicEvalUpper (Γ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) : ℝ :=
  P.c ⬝ᵥ x +
    (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ) fun ℓ ↦ P.subprobValFun Γ ℓ x

lemma heuristicEvalUpper_def (Γ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) :
    P.heuristicEvalUpper Γ x = P.c ⬝ᵥ x +
      (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ) fun ℓ ↦
        P.subprobValFun Γ ℓ x := by rfl

/-- Under `HasBinaryLowerDomain`, `HasNonemptyLowerLevel`, and `IsNonincreasingDev P.Δf`, for
every `x ∈ P.feasUpper`, `P.heuristicEvalUpper Γ x` equals `P.c ⬝ᵥ x + P.robustLowerVal Γ x`. -/
theorem heuristicEvalUpper_eq_of_mem (hbin : P.HasBinaryLowerDomain)
    (hne : P.HasNonemptyLowerLevel) (hord : IsNonincreasingDev P.Δf)
    {Γ : ℕ} {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : x ∈ P.feasUpper) :
    P.heuristicEvalUpper Γ x = P.c ⬝ᵥ x + P.robustLowerVal Γ x := by
  rw [heuristicEvalUpper_def, P.lemma_1 hbin hne hord hx]

/-- Single iteration of the heuristic loop at index `ℓ`, updating `(x*, U)` whenever `L < U` and
`P.heuristicEvalUpper Γ (xSol ℓ) < U`. -/
noncomputable def heuristicLoopStep (Γ : ℕ) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ) (L : ℝ)
    (state : Option ((Fin nC ⊕ Fin nD) → ℝ) × WithTop ℝ) (ℓ : ℕ) :
    Option ((Fin nC ⊕ Fin nD) → ℝ) × WithTop ℝ :=
  @ite _ ((L : WithTop ℝ) < state.2) (Classical.propDecidable _)
    (let x := xSol ℓ
     let val := P.heuristicEvalUpper Γ x
     @ite _ ((val : WithTop ℝ) < state.2) (Classical.propDecidable _)
       (some x, (val : WithTop ℝ)) state)
    state

lemma heuristicLoopStep_def (Γ : ℕ) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ) (L : ℝ)
    (state : Option ((Fin nC ⊕ Fin nD) → ℝ) × WithTop ℝ) (ℓ : ℕ) :
    P.heuristicLoopStep Γ xSol L state ℓ =
      @ite _ ((L : WithTop ℝ) < state.2) (Classical.propDecidable _)
        (let x := xSol ℓ
         let val := P.heuristicEvalUpper Γ x
         @ite _ ((val : WithTop ℝ) < state.2) (Classical.propDecidable _)
           (some x, (val : WithTop ℝ)) state)
        state := by rfl

/-- Bounded heuristic `while`-loop initialized at `(none, ⊤)` (`x* ← None, U ← ∞`) over `ls`. -/
noncomputable def heuristicLoop (Γ : ℕ) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ) (L : ℝ)
    (ls : List ℕ) : Option ((Fin nC ⊕ Fin nD) → ℝ) × WithTop ℝ :=
  ls.foldl (P.heuristicLoopStep Γ xSol L) (none, (⊤ : WithTop ℝ))

lemma heuristicLoop_def (Γ : ℕ) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ) (L : ℝ) (ls : List ℕ) :
    P.heuristicLoop Γ xSol L ls =
      ls.foldl (P.heuristicLoopStep Γ xSol L) (none, (⊤ : WithTop ℝ)) := by rfl

/-- Complete heuristic execution parameterized by candidate map `xSol` and index list `ls`,
returning `(x*, L, U)`. -/
noncomputable def heuristicRunWith (Γ : ℕ) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ)
    (ls : List ℕ) : Option ((Fin nC ⊕ Fin nD) → ℝ) × ℝ × WithTop ℝ :=
  let L := P.heuristicLowerBound Γ; let st := P.heuristicLoop Γ xSol L ls; (st.1, L, st.2)

lemma heuristicRunWith_def (Γ : ℕ) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ) (ls : List ℕ) :
    P.heuristicRunWith Γ xSol ls =
      let L := P.heuristicLowerBound Γ; let st := P.heuristicLoop Γ xSol L ls; (st.1, L, st.2) :=
  by rfl

/-- Canonical heuristic execution using `P.detSubprobSol` and the sorted index list
`(leeKwonIndexSet nY Γ).sort (· ≤ ·)`. -/
noncomputable def heuristicRun {I : Set (Fin nC ⊕ Fin nD)}
    (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
    (hlink : P.HasBoundedIntLowerLinking I) (Γ : ℕ) :
    Option ((Fin nC ⊕ Fin nD) → ℝ) × ℝ × WithTop ℝ :=
  P.heuristicRunWith Γ (P.detSubprobSol hne hcomp hlink Γ) ((leeKwonIndexSet nY Γ).sort (· ≤ ·))

lemma heuristicRun_def {I : Set (Fin nC ⊕ Fin nD)}
    (hne : P.HasNonemptyLowerLevel) (hcomp : P.HasCompactJointFeasible)
    (hlink : P.HasBoundedIntLowerLinking I) (Γ : ℕ) :
    P.heuristicRun hne hcomp hlink Γ =
      P.heuristicRunWith Γ (P.detSubprobSol hne hcomp hlink Γ)
        ((leeKwonIndexSet nY Γ).sort (· ≤ ·)) := by rfl

private lemma heuristicLoop_foldl_inv (hbin : P.HasBinaryLowerDomain)
    (hne : P.HasNonemptyLowerLevel) (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    (L : ℝ) (hL_le : L ≤ P.robOptVal Γ)
    (hrob_le : ∀ x ∈ P.feasUpper, P.robOptVal Γ ≤ P.c ⬝ᵥ x + P.robustLowerVal Γ x)
    (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ) (xs seen : List ℕ)
    (hxs : ∀ ℓ ∈ xs, xSol ℓ ∈ P.feasUpper)
    (st : Option ((Fin nC ⊕ Fin nD) → ℝ) × WithTop ℝ)
    (hst : (st = (none, ⊤) ∧ seen = []) ∨
      ∃ x0 ∈ P.feasUpper, ∃ ℓ0 ∈ seen, ∃ u0 : ℝ,
        x0 = xSol ℓ0 ∧ st = (some x0, (u0 : WithTop ℝ)) ∧
        u0 = P.c ⬝ᵥ x0 + P.robustLowerVal Γ x0 ∧
        P.robOptVal Γ ≤ u0 ∧
        ∀ ℓ ∈ seen, u0 ≤ P.c ⬝ᵥ xSol ℓ + P.robustLowerVal Γ (xSol ℓ))
    (hne_case : st.1 = none → xs ≠ []) :
    let out := xs.foldl (P.heuristicLoopStep Γ xSol L) st
    ∃ xStar ∈ P.feasUpper, ∃ ℓStar ∈ seen ++ xs, ∃ u : ℝ,
      xStar = xSol ℓStar ∧ out = (some xStar, (u : WithTop ℝ)) ∧
      u = P.c ⬝ᵥ xStar + P.robustLowerVal Γ xStar ∧
      P.robOptVal Γ ≤ u ∧
      ∀ ℓ ∈ seen ++ xs, u ≤ P.c ⬝ᵥ xSol ℓ + P.robustLowerVal Γ (xSol ℓ) := by
  induction xs generalizing seen st with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    rcases hst with ⟨hst_eq, _⟩ | hok
    · rw [hst_eq] at hne_case; exact False.elim (hne_case rfl rfl)
    · exact hok
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have ha_feas : xSol a ∈ P.feasUpper := hxs a (by simp)
    have hrest_feas : ∀ ℓ ∈ rest, xSol ℓ ∈ P.feasUpper := fun ℓ hℓ ↦ hxs ℓ (by simp [hℓ])
    have ha_val := P.heuristicEvalUpper_eq_of_mem (Γ := Γ) hbin hne hord ha_feas
    have ha_rob := hrob_le (xSol a) ha_feas
    let st' := P.heuristicLoopStep Γ xSol L st a
    have hst' : ∃ x0 ∈ P.feasUpper, ∃ ℓ0 ∈ seen ++ [a], ∃ u0 : ℝ,
        x0 = xSol ℓ0 ∧ st' = (some x0, (u0 : WithTop ℝ)) ∧
        u0 = P.c ⬝ᵥ x0 + P.robustLowerVal Γ x0 ∧ P.robOptVal Γ ≤ u0 ∧
        ∀ ℓ ∈ seen ++ [a], u0 ≤ P.c ⬝ᵥ xSol ℓ + P.robustLowerVal Γ (xSol ℓ) := by
      rcases hst with ⟨hst_eq, hseen_nil⟩ | ⟨x0, hx0, ℓ0, hℓ0, u0, hx0_eq, hst_eq, hu0_eq,
          hu0_rob, hseen⟩
      · have hstep_eq : st' =
            (some (xSol a), (P.heuristicEvalUpper Γ (xSol a) : WithTop ℝ)) := by
          dsimp only [st']; rw [heuristicLoopStep_def, hst_eq]
          simp only [WithTop.coe_lt_top, ↓reduceIte]
        refine ⟨xSol a, ha_feas, a, by simp, _, rfl, ?_, rfl, ha_rob, ?_⟩
        · simpa [ha_val] using hstep_eq
        · intro ℓ hℓ; simp only [hseen_nil, List.nil_append, List.mem_singleton] at hℓ; rw [hℓ]
      · have hkeep (hstep : st' = st)
            (hnew : u0 ≤ P.c ⬝ᵥ xSol a + P.robustLowerVal Γ (xSol a)) :
            ∃ x1 ∈ P.feasUpper, ∃ ℓ1 ∈ seen ++ [a], ∃ u1 : ℝ,
              x1 = xSol ℓ1 ∧ st' = (some x1, (u1 : WithTop ℝ)) ∧
              u1 = P.c ⬝ᵥ x1 + P.robustLowerVal Γ x1 ∧ P.robOptVal Γ ≤ u1 ∧
              ∀ ℓ ∈ seen ++ [a], u1 ≤ P.c ⬝ᵥ xSol ℓ + P.robustLowerVal Γ (xSol ℓ) :=
          ⟨x0, hx0, ℓ0, List.mem_append_left [a] hℓ0, u0, hx0_eq, hstep.trans hst_eq, hu0_eq,
            hu0_rob, fun ℓ hℓ ↦ by
              rcases List.mem_append.mp hℓ with hℓs | hℓa
              · exact hseen ℓ hℓs
              · rw [List.mem_singleton.mp hℓa]; exact hnew⟩
        by_cases hL_lt : (L : WithTop ℝ) < st.2
        · by_cases hval_lt : (P.heuristicEvalUpper Γ (xSol a) : WithTop ℝ) < st.2
          · have hstep_eq : st' =
                (some (xSol a), (P.heuristicEvalUpper Γ (xSol a) : WithTop ℝ)) := by
              dsimp only [st']; rw [heuristicLoopStep_def]; simp only [hL_lt, ↓reduceIte, hval_lt]
            have hval_le : P.c ⬝ᵥ xSol a + P.robustLowerVal Γ (xSol a) ≤ u0 := by
              have hlt' : (P.heuristicEvalUpper Γ (xSol a) : WithTop ℝ) < (u0 : WithTop ℝ) := by
                rwa [hst_eq] at hval_lt
              exact ha_val ▸ (WithTop.coe_lt_coe.mp hlt').le
            refine ⟨xSol a, ha_feas, a, by simp, _, rfl, ?_, rfl, ha_rob, ?_⟩
            · simpa [ha_val] using hstep_eq
            · intro ℓ hℓ; rcases List.mem_append.mp hℓ with hℓs | hℓa
              · exact hval_le.trans (hseen ℓ hℓs)
              · rw [List.mem_singleton.mp hℓa]
          · refine hkeep (by dsimp only [st']; rw [heuristicLoopStep_def]; simp [hL_lt, hval_lt]) ?_
            have hnot : ¬ (P.heuristicEvalUpper Γ (xSol a) : WithTop ℝ) < (u0 : WithTop ℝ) := by
              rwa [hst_eq] at hval_lt
            exact ha_val ▸ WithTop.coe_le_coe.mp (le_of_not_gt hnot)
        · refine hkeep (by dsimp only [st']; rw [heuristicLoopStep_def]; simp [hL_lt]) ?_
          have hnot : ¬ (L : WithTop ℝ) < (u0 : WithTop ℝ) := by rwa [hst_eq] at hL_lt
          exact ((WithTop.coe_le_coe.mp (le_of_not_gt hnot)).trans hL_le).trans ha_rob
    have hst'_ne : st'.1 = none → rest ≠ [] := fun hnone ↦ by
      rcases hst' with ⟨_, _, _, _, _, _, hst'_eq, _, _, _⟩; rw [hst'_eq] at hnone; cases hnone
    simpa [List.append_assoc] using ih (seen ++ [a]) hrest_feas st' (Or.inr hst') hst'_ne

/-- Given any nonempty list `ls` of subproblem indices and any upper-level feasible candidate map
`xSol` on `ls`, `heuristicRunWith` returns a feasible leader decision `xStar = xSol ℓStar`
(`ℓStar ∈ ls`), valid lower bound `L = P.heuristicLowerBound Γ`, and finite upper bound
`u = c ⬝ᵥ xStar + P.robustLowerVal Γ xStar` satisfying `L ≤ P.robOptVal Γ ≤ u`, and `u` improves
on `c ⬝ᵥ xSol ℓ + P.robustLowerVal Γ (xSol ℓ)` for every `ℓ ∈ ls`. -/
theorem theorem_2_heuristic_of_solutions {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) (Γ : ℕ)
    (ls : List ℕ) (hls_ne : ls ≠ []) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ)
    (hxSol : ∀ ℓ ∈ ls, xSol ℓ ∈ P.feasUpper) :
    let res := P.heuristicRunWith Γ xSol ls
    ∃ xStar ∈ P.feasUpper, ∃ ℓStar ∈ ls, ∃ u : ℝ,
      xStar = xSol ℓStar ∧
      res = (some xStar, P.heuristicLowerBound Γ, (u : WithTop ℝ)) ∧
      (xStar, P.robustLowerVal Γ xStar) ∈ P.epiFeasibleSet Γ ∧
      u = P.c ⬝ᵥ xStar + P.robustLowerVal Γ xStar ∧
      P.heuristicLowerBound Γ ≤ P.robOptVal Γ ∧
      P.robOptVal Γ ≤ u ∧
      ∀ ℓ ∈ ls, u ≤ P.c ⬝ᵥ xSol ℓ + P.robustLowerVal Γ (xSol ℓ) := by
  have hL_le := P.heuristicLowerBound_le_robOptVal hbin hne hcomp hlink hord Γ
  have hrob_le : ∀ x ∈ P.feasUpper, P.robOptVal Γ ≤ P.c ⬝ᵥ x + P.robustLowerVal Γ x := by
    intro x hx
    obtain ⟨_, _, _, _, hminE, hEqE⟩ :=
      P.exists_isMinOn_epiFeasibleSet Γ hbin hne hcomp hlink
    rw [hEqE]
    exact hminE (show (x, P.robustLowerVal Γ x) ∈ P.epiFeasibleSet Γ from
      (P.mem_epiFeasibleSet_iff).mpr ⟨hx, le_rfl⟩)
  obtain ⟨xStar, hxStar, ℓStar, hℓStar, u, hxStar_eq, hloop_eq, hu_eq, hrob_u, hbest⟩ :=
    P.heuristicLoop_foldl_inv hbin hne hord (P.heuristicLowerBound Γ) hL_le hrob_le
      xSol ls [] hxSol (none, (⊤ : WithTop ℝ)) (Or.inl ⟨rfl, rfl⟩) (fun _ ↦ hls_ne)
  simp only [List.nil_append] at hℓStar hbest
  refine ⟨xStar, hxStar, ℓStar, hℓStar, u, hxStar_eq, ?_,
    (P.mem_epiFeasibleSet_iff).mpr ⟨hxStar, le_rfl⟩, hu_eq, hL_le, hrob_u, hbest⟩
  rw [heuristicRunWith_def]; simp only [heuristicLoop_def, hloop_eq]

private lemma sorted_leeKwonIndexSet_ne_nil (nY Γ : ℕ) :
    (leeKwonIndexSet nY Γ).sort (· ≤ ·) ≠ [] := by
  intro hnil
  have hmem : nY + 1 ∈ (leeKwonIndexSet nY Γ).sort (· ≤ ·) :=
    (Finset.mem_sort (r := (· ≤ ·))).mpr (nY_add_one_mem_leeKwonIndexSet nY Γ)
  rw [hnil] at hmem; cases hmem

/-- Under `HasBinaryLowerDomain`, `HasNonemptyLowerLevel`, `HasCompactJointFeasible`,
`HasBoundedIntLowerLinking I`, and `IsNonincreasingDev P.Δf`, `P.heuristicRun` terminates
returning a feasible leader decision `xStar ∈ P.feasUpper` (drawn from `P.detSubprobSol`), an
epigraph-feasible pair `(xStar, P.robustLowerVal Γ xStar)`, and finite valid bounds
`L ≤ P.robOptVal Γ ≤ u`, with `u` at most the objective of every `P.detSubprobSol`. -/
theorem theorem_2_heuristic {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) (Γ : ℕ) :
    let res := P.heuristicRun hne hcomp hlink Γ
    ∃ xStar ∈ P.feasUpper, ∃ ℓStar ∈ leeKwonIndexSet nY Γ, ∃ u : ℝ,
      xStar = P.detSubprobSol hne hcomp hlink Γ ℓStar ∧
      res = (some xStar, P.heuristicLowerBound Γ, (u : WithTop ℝ)) ∧
      (xStar, P.robustLowerVal Γ xStar) ∈ P.epiFeasibleSet Γ ∧
      u = P.c ⬝ᵥ xStar + P.robustLowerVal Γ xStar ∧
      P.heuristicLowerBound Γ ≤ P.robOptVal Γ ∧ P.robOptVal Γ ≤ u ∧
      ∀ ℓ ∈ leeKwonIndexSet nY Γ,
        u ≤ P.c ⬝ᵥ P.detSubprobSol hne hcomp hlink Γ ℓ +
          P.robustLowerVal Γ (P.detSubprobSol hne hcomp hlink Γ ℓ) := by
  let ls := (leeKwonIndexSet nY Γ).sort (· ≤ ·)
  have hls_iff : ∀ ℓ, ℓ ∈ ls ↔ ℓ ∈ leeKwonIndexSet nY Γ := fun ℓ ↦ Finset.mem_sort _
  obtain ⟨xStar, hxStar, ℓStar, hℓStar, u, hxStar_eq, hres_eq, hepi, hu_eq, hL_le, hrob_u,
      hbest⟩ :=
    P.theorem_2_heuristic_of_solutions hbin hne hcomp hlink hord Γ ls
      (sorted_leeKwonIndexSet_ne_nil nY Γ) (P.detSubprobSol hne hcomp hlink Γ)
      fun ℓ _ ↦ (P.detSubprobSol_spec hne hcomp hlink Γ ℓ).1
  refine ⟨xStar, hxStar, ℓStar, (hls_iff ℓStar).mp hℓStar, u, hxStar_eq, ?_, hepi, hu_eq, hL_le,
    hrob_u, fun ℓ hℓ ↦ hbest ℓ ((hls_iff ℓ).mpr hℓ)⟩
  simpa [heuristicRun_def] using hres_eq

end HeuristicAlgorithm

/-! ### 3. Bertsimas–Sim-type exactness conditions -/

section ExactnessConditions

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

private lemma heuristic_optimal_of_upper_le_lower {Γ : ℕ}
    {xStar : (Fin nC ⊕ Fin nD) → ℝ} (hxStar : xStar ∈ P.feasUpper)
    {L u : ℝ} (hL : L ≤ P.robOptVal Γ) (hu : P.robOptVal Γ ≤ u)
    (hu_val : u = P.c ⬝ᵥ xStar + P.robustLowerVal Γ xStar) (hle : u ≤ L)
    (hmin_bdd : ∃ xE, IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
      (xE, P.robustLowerVal Γ xE) ∧ P.robOptVal Γ = P.c ⬝ᵥ xE + P.robustLowerVal Γ xE) :
    u = L ∧ P.robOptVal Γ = u ∧ (xStar, P.robustLowerVal Γ xStar) ∈ P.epiFeasibleSet Γ ∧
      IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
        (xStar, P.robustLowerVal Γ xStar) := by
  have huL : u = L := le_antisymm hle (hL.trans hu)
  have hrob_eq : P.robOptVal Γ = u := le_antisymm hu (huL ▸ hL)
  refine ⟨huL, hrob_eq, (P.mem_epiFeasibleSet_iff).mpr ⟨hxStar, le_rfl⟩, ?_⟩
  obtain ⟨xE, hminE, hEqE⟩ := hmin_bdd
  rintro ⟨x, η⟩ hq
  have h1 : P.robOptVal Γ ≤ P.c ⬝ᵥ x + η := by rw [hEqE]; exact hminE hq
  change P.c ⬝ᵥ xStar + P.robustLowerVal Γ xStar ≤ P.c ⬝ᵥ x + η
  linarith [hu_val, hrob_eq, h1]

/-- Bertsimas–Sim-type exactness condition (`heuristicRunWith`): if some visited index
`ℓ ∈ ls ∩ leeKwonIndexSet nY Γ` has a deterministic relaxation minimizer `xSol ℓ` at which
`P.robustLowerVal Γ (xSol ℓ) ≤ P.subprobValFun Γ ℓ (xSol ℓ)`, then
`P.heuristicRunWith Γ xSol ls` terminates with zero gap and a globally optimal epigraph
solution. -/
theorem heuristic_exact_of_exists_subprobValFun_eq {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    (ls : List ℕ) (hls_ne : ls ≠ []) (xSol : ℕ → (Fin nC ⊕ Fin nD) → ℝ)
    (hxSol : ∀ ℓ ∈ ls, xSol ℓ ∈ P.feasUpper)
    {ℓ : ℕ} (hℓ_ls : ℓ ∈ ls) (hℓ_set : ℓ ∈ leeKwonIndexSet nY Γ)
    (hℓ_opt : P.c ⬝ᵥ xSol ℓ + P.subprobValFun Γ ℓ (xSol ℓ) = P.subprobMinVal Γ ℓ)
    (hℓ_tight : P.robustLowerVal Γ (xSol ℓ) ≤ P.subprobValFun Γ ℓ (xSol ℓ)) :
    let res := P.heuristicRunWith Γ xSol ls; ∃ xStar ∈ P.feasUpper, ∃ u : ℝ,
      res = (some xStar, P.heuristicLowerBound Γ, (u : WithTop ℝ)) ∧ u = P.heuristicLowerBound Γ ∧
      P.robOptVal Γ = u ∧ IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
        (xStar, P.robustLowerVal Γ xStar) := by
  obtain ⟨xStar, hxStar, _, _, u, _, hres_eq, _, hu_val, hL_le, hrob_u, hbest⟩ :=
    P.theorem_2_heuristic_of_solutions hbin hne hcomp hlink hord Γ ls hls_ne xSol hxSol
  have hu_le_L : u ≤ P.heuristicLowerBound Γ := by
    have h1 := hbest ℓ hℓ_ls
    have h2 : P.c ⬝ᵥ xSol ℓ + P.robustLowerVal Γ (xSol ℓ) ≤
        P.c ⬝ᵥ xSol ℓ + P.subprobValFun Γ ℓ (xSol ℓ) := add_le_add_right hℓ_tight _
    linarith [h1, h2, hℓ_opt, P.subprobMinVal_le_heuristicLowerBound hℓ_set]
  obtain ⟨xE, _, _, _, hminE, hEqE⟩ :=
    P.exists_isMinOn_epiFeasibleSet Γ hbin hne hcomp hlink
  obtain ⟨huL, hrob_eq, _, hminStar⟩ := P.heuristic_optimal_of_upper_le_lower hxStar hL_le hrob_u
    hu_val hu_le_L ⟨xE, hminE, hEqE⟩
  exact ⟨xStar, hxStar, u, hres_eq, huL, hrob_eq, hminStar⟩

/-- Bertsimas–Sim-type exactness condition (`heuristicRun`): if some `ℓ ∈ leeKwonIndexSet nY Γ`
satisfies `P.robustLowerVal Γ (x^ℓ) ≤ P.subprobValFun Γ ℓ (x^ℓ)` for `x^ℓ = P.detSubprobSol ... ℓ`,
then `P.heuristicRun` certifies global optimality (`u = L = P.robOptVal Γ`). -/
theorem heuristicRun_exact_of_exists_subprobValFun_eq {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    {ℓ : ℕ} (hℓ_set : ℓ ∈ leeKwonIndexSet nY Γ)
    (hℓ_tight : P.robustLowerVal Γ (P.detSubprobSol hne hcomp hlink Γ ℓ) ≤
      P.subprobValFun Γ ℓ (P.detSubprobSol hne hcomp hlink Γ ℓ)) :
    let res := P.heuristicRun hne hcomp hlink Γ; ∃ xStar ∈ P.feasUpper, ∃ u : ℝ,
      res = (some xStar, P.heuristicLowerBound Γ, (u : WithTop ℝ)) ∧ u = P.heuristicLowerBound Γ ∧
      P.robOptVal Γ = u ∧ IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
        (xStar, P.robustLowerVal Γ xStar) := by
  let ls := (leeKwonIndexSet nY Γ).sort (· ≤ ·)
  have hopt : P.c ⬝ᵥ P.detSubprobSol hne hcomp hlink Γ ℓ +
      P.subprobValFun Γ ℓ (P.detSubprobSol hne hcomp hlink Γ ℓ) = P.subprobMinVal Γ ℓ :=
    (P.detSubprobSol_spec hne hcomp hlink Γ ℓ).2.2.symm
  simpa [heuristicRun_def] using
    P.heuristic_exact_of_exists_subprobValFun_eq hbin hne hcomp hlink hord ls
      (sorted_leeKwonIndexSet_ne_nil nY Γ) (P.detSubprobSol hne hcomp hlink Γ)
      (fun k _ ↦ (P.detSubprobSol_spec hne hcomp hlink Γ k).1)
      ((Finset.mem_sort (r := (· ≤ ·))).mpr hℓ_set) hℓ_set hopt hℓ_tight

/-- Full-budget exactness (`Γ = nY`): when `Γ = nY`, `leeKwonIndexSet nY nY = {nY + 1}` is a
singleton and `P.heuristicRun` is always globally optimal (`u = L = P.robOptVal nY`). -/
theorem heuristicRun_exact_of_Gamma_eq_nY {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) :
    let res := P.heuristicRun hne hcomp hlink nY; ∃ xStar ∈ P.feasUpper, ∃ u : ℝ,
      res = (some xStar, P.heuristicLowerBound nY, (u : WithTop ℝ)) ∧ u = P.heuristicLowerBound nY ∧
      P.robOptVal nY = u ∧ IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet nY)
        (xStar, P.robustLowerVal nY xStar) := by
  have hL_eq : leeKwonIndexSet nY nY = {nY + 1} := by
    ext ℓ; rw [mem_leeKwonIndexSet_iff, Finset.mem_singleton]
    exact ⟨by rintro (rfl | ⟨hlo, hhi, _⟩) <;> [rfl; omega], fun h ↦ Or.inl h⟩
  have htight : P.robustLowerVal nY (P.detSubprobSol hne hcomp hlink nY (nY + 1)) ≤
      P.subprobValFun nY (nY + 1) (P.detSubprobSol hne hcomp hlink nY (nY + 1)) := by
    have hx := (P.detSubprobSol_spec hne hcomp hlink nY (nY + 1)).1
    rw [P.lemma_1 hbin hne hord hx]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [hL_eq, Finset.mem_singleton] at hk; rw [hk]
  exact P.heuristicRun_exact_of_exists_subprobValFun_eq hbin hne hcomp hlink hord
    (nY_add_one_mem_leeKwonIndexSet nY nY) htight

end ExactnessConditions

end GammaRobustMinMaxProblem

section ZeroBudgetAndSupportCriteria

/-- For `Γ = 0`, index `1` always belongs to `leeKwonIndexSet nY 0`. -/
theorem one_mem_leeKwonIndexSet_zero (nY : ℕ) : 1 ∈ leeKwonIndexSet nY 0 := by
  rw [mem_leeKwonIndexSet_iff]
  rcases Nat.eq_zero_or_pos nY with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr ⟨le_rfl, hn, by simp⟩

/-- When `Γ = 0`, `subprobObj f Δf 0 1 y` coincides identically with `robustLowerObj f Δf 0 y`. -/
theorem subprobObj_zero_one_eq_robustLowerObj {nY : ℕ} (f Δf : Fin nY → ℝ) (y : Fin nY → ℝ) :
    subprobObj f Δf 0 1 y = robustLowerObj f Δf 0 y := by
  rw [subprobObj_eq_dotProduct_sub, robustLowerObj_apply, discreteBudgetMax_zero]
  have hsum : (∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ i.1 < 1,
      (Δf i - devAt Δf 1) * y i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 : i.1 + 1 = 1 := by have := (Finset.mem_filter.mp hi).2; omega
    rw [← hi0, devAt_add_one_fin, sub_self, zero_mul]
  rw [hsum, Nat.cast_zero, zero_mul, zero_add]

/-- If a binary vector `y` has at most `Γ` active entries (`y i = 1`) and `0 ≤ Δf`, then
`robustLowerObj f Δf Γ y ≤ subprobObj f Δf Γ (nY + 1) y`. -/
theorem robustLowerObj_le_subprobObj_of_support_card_le {nY : ℕ} {f Δf : Fin nY → ℝ}
    (hnn : ∀ i, 0 ≤ Δf i) {Γ : ℕ} {y : Fin nY → ℝ} (hy : IsBinaryVec y)
    (hcard : (Finset.univ.filter fun i : Fin nY ↦ y i = 1).card ≤ Γ) :
    robustLowerObj f Δf Γ y ≤ subprobObj f Δf Γ (nY + 1) y := by
  let S : Finset (Fin nY) := Finset.univ.filter fun i : Fin nY ↦ y i = 1
  have hsum_eq : ∑ i ∈ S, Δf i * y i = ∑ i : Fin nY, Δf i * y i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (isBinary_iff (y i)).mp (hy i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdisc : discreteBudgetMax Γ (fun i ↦ Δf i * y i) = ∑ i : Fin nY, Δf i * y i :=
    le_antisymm
      (discreteBudgetMax_le_iff.mpr fun T _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ T) fun i _ _ ↦ mul_nonneg (hnn i) (hy i).nonneg)
      (hsum_eq ▸ sum_le_discreteBudgetMax hcard)
  rw [robustLowerObj_apply, subprobObj_nY_add_one, hdisc]

/-- Prefix active-support exactness at `1 ≤ ℓ ≤ nY`: if at most `Γ` entries among the first `ℓ - 1`
coordinates have `y i = 1` and at least `Γ` entries among the first `ℓ` coordinates have `y i = 1`,
then `robustLowerObj f Δf Γ y ≤ subprobObj f Δf Γ ℓ y`. -/
theorem robustLowerObj_le_subprobObj_of_prefix_support {nY : ℕ} {f Δf : Fin nY → ℝ}
    {Γ ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ nY) {y : Fin nY → ℝ} (hy : IsBinaryVec y)
    (hlo : (Finset.univ.filter fun i : Fin nY ↦ i.1 + 1 < ℓ ∧ y i = 1).card ≤ Γ)
    (hhi : Γ ≤ (Finset.univ.filter fun i : Fin nY ↦ i.1 + 1 ≤ ℓ ∧ y i = 1).card) :
    robustLowerObj f Δf Γ y ≤ subprobObj f Δf Γ ℓ y := by
  let Pℓ : Finset (Fin nY) := Finset.univ.filter fun i : Fin nY ↦ i.1 + 1 < ℓ ∧ y i = 1
  let Qℓ : Finset (Fin nY) := Finset.univ.filter fun i : Fin nY ↦ i.1 + 1 ≤ ℓ ∧ y i = 1
  change Pℓ.card ≤ Γ at hlo; change Γ ≤ Qℓ.card at hhi
  have hsum_Pℓ :
      (∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ i.1 < ℓ, (Δf i - devAt Δf ℓ) * y i) =
      (∑ i ∈ Pℓ, Δf i) - (Pℓ.card : ℝ) * devAt Δf ℓ := by
    rw [Finset.sum_filter]
    have hsub_eq :
        (∑ i : Fin nY, if i.1 < ℓ then (Δf i - devAt Δf ℓ) * y i else 0) =
        ∑ i : Fin nY, if i.1 + 1 < ℓ ∧ y i = 1 then Δf i - devAt Δf ℓ else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hilt : i.1 < ℓ
      · by_cases hi1 : i.1 + 1 < ℓ
        · rcases (isBinary_iff (y i)).mp (hy i) with hy0 | hy1
          · simp [hilt, hi1, hy0]
          · simp [hilt, hi1, hy1]
        · have hi_eq : i.1 + 1 = ℓ := by omega
          have hdev : devAt Δf ℓ = Δf i := by rw [← hi_eq, devAt_add_one_fin]
          simp [hilt, hi1, hdev]
      · have hnot : ¬ (i.1 + 1 < ℓ ∧ y i = 1) := by omega
        simp [hilt, hnot]
    rw [hsub_eq, ← Finset.sum_filter]
    change ∑ i ∈ Pℓ, (Δf i - devAt Δf ℓ) = (∑ i ∈ Pℓ, Δf i) - (Pℓ.card : ℝ) * devAt Δf ℓ
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hP_sum : ∑ i ∈ Pℓ, Δf i * y i = ∑ i ∈ Pℓ, Δf i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.2, mul_one]
  have hpen : (Γ : ℝ) * devAt Δf ℓ + ((∑ i ∈ Pℓ, Δf i) - (Pℓ.card : ℝ) * devAt Δf ℓ) ≤
      discreteBudgetMax Γ (fun i ↦ Δf i * y i) := by
    rcases eq_or_lt_of_le hlo with hcard_eq | hcard_lt
    · have hdisc : ∑ i ∈ Pℓ, Δf i ≤ discreteBudgetMax Γ (fun i ↦ Δf i * y i) :=
        hP_sum ▸ sum_le_discreteBudgetMax hlo
      rw [show (Pℓ.card : ℝ) = (Γ : ℝ) by exact_mod_cast hcard_eq]; linarith
    · let j : Fin nY := ⟨ℓ - 1, by omega⟩
      have hj_not : j ∉ Pℓ := fun hj ↦ by
        have := (Finset.mem_filter.mp hj).2.1; dsimp [j] at this; omega
      have hyj : y j = 1 := by
        by_contra hyj_ne
        have hsub : Qℓ ⊆ Pℓ := fun i hi ↦ by
          obtain ⟨hi_le, hyi⟩ := (Finset.mem_filter.mp hi).2
          have hine : i ≠ j := fun hij ↦ hyj_ne (hij ▸ hyi)
          have hlt : i.1 + 1 < ℓ := by
            have := Fin.val_ne_of_ne hine; dsimp [j] at this; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hyi⟩
        have := (Finset.card_le_card hsub).trans_lt hcard_lt; omega
      have hQ_sub : Qℓ ⊆ insert j Pℓ := fun i hi ↦ by
        obtain ⟨hi_le, hyi⟩ := (Finset.mem_filter.mp hi).2
        by_cases hlt : i.1 + 1 < ℓ
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hyi⟩)
        · exact (Fin.ext (by dsimp [j]; omega) : i = j) ▸ Finset.mem_insert_self j Pℓ
      have hQ_le : Qℓ.card ≤ Pℓ.card + 1 :=
        (Finset.card_le_card hQ_sub).trans_eq (Finset.card_insert_of_notMem hj_not)
      have hins_card : (insert j Pℓ).card ≤ Γ := by
        rw [Finset.card_insert_of_notMem hj_not]; omega
      have hj_dev : Δf j * y j = devAt Δf ℓ := by
        have hj_eq : j.1 + 1 = ℓ := by dsimp [j]; omega
        rw [hyj, mul_one, ← hj_eq, devAt_add_one_fin]
      have hdisc := sum_le_discreteBudgetMax (w := fun i ↦ Δf i * y i) hins_card
      rw [Finset.sum_insert hj_not, hj_dev, hP_sum] at hdisc
      have hcardR : (Γ : ℝ) = (Pℓ.card : ℝ) + 1 := by exact_mod_cast (by omega : Γ = Pℓ.card + 1)
      have hlin : (Γ : ℝ) * devAt Δf ℓ + ((∑ i ∈ Pℓ, Δf i) - (Pℓ.card : ℝ) * devAt Δf ℓ) =
          devAt Δf ℓ + ∑ i ∈ Pℓ, Δf i := by rw [hcardR]; ring
      exact hlin.trans_le hdisc
  rw [robustLowerObj_apply, subprobObj_eq_dotProduct_sub, hsum_Pℓ]; linarith

end ZeroBudgetAndSupportCriteria

namespace GammaRobustMinMaxProblem

section BertsimasSimCriteria

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

/-- When `Γ = 0`, `P.subprobValFun 0 1 x` equals `P.robustLowerVal 0 x` for every `x`. -/
theorem subprobValFun_zero_one_eq_robustLowerVal (x : (Fin nC ⊕ Fin nD) → ℝ) :
    P.subprobValFun 0 1 x = P.robustLowerVal 0 x := by
  have hfun : subprobObj P.f P.Δf 0 1 = robustLowerObj P.f P.Δf 0 :=
    funext fun y ↦ subprobObj_zero_one_eq_robustLowerObj P.f P.Δf y
  rw [subprobValFun_def, robustLowerVal_def, hfun]

/-- Zero-budget exactness (`Γ = 0`): `P.heuristicRun hne hcomp hlink 0` terminates with zero gap
(`u = L = P.robOptVal 0`) and a globally optimal epigraph solution. -/
theorem heuristicRun_exact_of_Gamma_eq_zero {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) :
    let res := P.heuristicRun hne hcomp hlink 0; ∃ xStar ∈ P.feasUpper, ∃ u : ℝ,
      res = (some xStar, P.heuristicLowerBound 0, (u : WithTop ℝ)) ∧ u = P.heuristicLowerBound 0 ∧
      P.robOptVal 0 = u ∧ IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet 0)
        (xStar, P.robustLowerVal 0 xStar) :=
  P.heuristicRun_exact_of_exists_subprobValFun_eq hbin hne hcomp hlink hord
    (one_mem_leeKwonIndexSet_zero nY)
    (P.subprobValFun_zero_one_eq_robustLowerVal (P.detSubprobSol hne hcomp hlink 0 1)).symm.le

/-- Active-support exactness at `ℓ = nY + 1`: if at
`x = P.detSubprobSol hne hcomp hlink Γ (nY + 1)` there exists `y ∈ P.robustLowerOptSet Γ x` with
`(Finset.univ.filter fun i : Fin nY ↦ y i = 1).card ≤ Γ`, then `P.heuristicRun hne hcomp hlink Γ`
certifies global optimality (`u = L = P.robOptVal Γ`). -/
theorem heuristicRun_exact_of_support_card_le {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    (hex : ∃ y ∈ P.robustLowerOptSet Γ (P.detSubprobSol hne hcomp hlink Γ (nY + 1)),
      (Finset.univ.filter fun i : Fin nY ↦ y i = 1).card ≤ Γ) :
    let res := P.heuristicRun hne hcomp hlink Γ; ∃ xStar ∈ P.feasUpper, ∃ u : ℝ,
      res = (some xStar, P.heuristicLowerBound Γ, (u : WithTop ℝ)) ∧ u = P.heuristicLowerBound Γ ∧
      P.robOptVal Γ = u ∧ IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
        (xStar, P.robustLowerVal Γ xStar) := by
  obtain ⟨y, hyOpt, hcard⟩ := hex
  obtain ⟨hyY, hyObj⟩ := (P.mem_robustLowerOptSet_iff).mp hyOpt
  refine P.heuristicRun_exact_of_exists_subprobValFun_eq hbin hne hcomp hlink hord
    (nY_add_one_mem_leeKwonIndexSet nY Γ) ?_
  rw [← hyObj]
  exact (robustLowerObj_le_subprobObj_of_support_card_le (isNonincreasingDev_iff.mp hord).2
    ((hasBinaryLowerDomain_iff P).mp hbin _ y hyY) hcard).trans
    (P.subprobObj_le_subprobValFun hbin hyY)

/-- Bertsimas–Sim active-support exactness criterion: if for some `ℓ ∈ leeKwonIndexSet nY Γ` at
`x = P.detSubprobSol hne hcomp hlink Γ ℓ` there exists `y ∈ P.robustLowerOptSet Γ x` satisfying
either `ℓ = nY + 1` with `|{i | y i = 1}| ≤ Γ` or `ℓ ≤ nY` with
`|{i | i + 1 < ℓ ∧ y i = 1}| ≤ Γ ≤ |{i | i + 1 ≤ ℓ ∧ y i = 1}|`, then
`P.heuristicRun hne hcomp hlink Γ` certifies global optimality (`u = L = P.robOptVal Γ`). -/
theorem heuristicRun_exact_of_active_support {I : Set (Fin nC ⊕ Fin nD)}
    (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hcomp : P.HasCompactJointFeasible) (hlink : P.HasBoundedIntLowerLinking I)
    (hord : IsNonincreasingDev P.Δf) {Γ ℓ : ℕ}
    (hℓ : ℓ ∈ leeKwonIndexSet nY Γ)
    (hex : ∃ y ∈ P.robustLowerOptSet Γ (P.detSubprobSol hne hcomp hlink Γ ℓ),
      (ℓ = nY + 1 ∧ (Finset.univ.filter fun i : Fin nY ↦ y i = 1).card ≤ Γ) ∨
        (ℓ ≤ nY ∧
          (Finset.univ.filter fun i : Fin nY ↦ i.1 + 1 < ℓ ∧ y i = 1).card ≤ Γ ∧
          Γ ≤ (Finset.univ.filter fun i : Fin nY ↦ i.1 + 1 ≤ ℓ ∧ y i = 1).card)) :
    let res := P.heuristicRun hne hcomp hlink Γ; ∃ xStar ∈ P.feasUpper, ∃ u : ℝ,
      res = (some xStar, P.heuristicLowerBound Γ, (u : WithTop ℝ)) ∧ u = P.heuristicLowerBound Γ ∧
      P.robOptVal Γ = u ∧ IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet Γ)
        (xStar, P.robustLowerVal Γ xStar) := by
  obtain ⟨y, hyOpt, hcond⟩ := hex
  rcases hcond with ⟨rfl, hcard⟩ | ⟨hℓn, hlo, hhi⟩
  · exact P.heuristicRun_exact_of_support_card_le hbin hne hcomp hlink hord ⟨y, hyOpt, hcard⟩
  · obtain ⟨hyY, hyObj⟩ := (P.mem_robustLowerOptSet_iff).mp hyOpt
    refine P.heuristicRun_exact_of_exists_subprobValFun_eq hbin hne hcomp hlink hord hℓ ?_
    rw [← hyObj]
    exact (robustLowerObj_le_subprobObj_of_prefix_support (one_le_of_mem_leeKwonIndexSet_uncond hℓ)
      hℓn ((hasBinaryLowerDomain_iff P).mp hbin _ y hyY) hlo hhi).trans
      (P.subprobObj_le_subprobValFun hbin hyY)

end BertsimasSimCriteria

end GammaRobustMinMaxProblem

end

end Papers.arxiv_2608_17876
