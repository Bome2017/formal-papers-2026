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

public import Papers.arxiv_2608_17876.BranchAndCut

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 2 Counterexamples for Branch-and-Cut (`Algorithm 1` and `Theorem 1`)

Counterexamples on genuine `GammaRobustMinMaxProblem` instances satisfying every standing
assumption of Yasmine Beck, *Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems*
(`arXiv:2608.17876`), documenting boundary conditions for Section 2:

1. `exists_compact_feasUpper_unbounded_contFeasUpper_irrational`: under real constraints
   `A \in \mathbb{R}^{l \times n_x}, a \in \mathbb{R}^l`, Assumption 1 gives compact `X` while
   allowing unbounded continuous relaxation `\bar{X}` and an unbounded-below master problem
   `\eqref{eq:master-prob}`.
2. `exists_alg1_branch_fallthrough_corrupts_ub`: boundary witness showing why `branch` in
   Algorithm 1 Line 8 must return to the main branch-and-bound loop rather than falling through
   to Lines 9–14 at `x^0 \notin X`.
3. `exists_arbitrary_valid_cuts_infinite_loop`: generic valid inequalities in Algorithm 1 Line 12
   can exclude `(x^k, \eta^k)` at every step without finite termination even on `X = \{0\}`.

## Main declarations

- `exists_compact_feasUpper_unbounded_contFeasUpper_irrational`,
  `exists_alg1_branch_fallthrough_corrupts_ub`,
  `exists_arbitrary_valid_cuts_infinite_loop`.

## Source correspondence

Corresponds to Section 2, `\eqref{eq:master-prob}`, Algorithm 1, and Theorem 1 of
`exact-heuristic-gamma-robust-min-max.tex`.

## Formalization Notes

Documents the two Section 2 Theorem 1 hypothesis statement divergences (items 1 and 3 above), while
item 2 (`exists_alg1_branch_fallthrough_corrupts_ub`) is a Line 8 control-flow boundary witness;
repaired finite exactness under rational constraints, standard branch-return control flow, and
bounded MIP cut rounds is proved in `Papers.arxiv_2608_17876.BranchAndCutConvergence`
(`theorem_1_bnc_finite_optimal`).
-/

namespace Papers.arxiv_2608_17876

@[expose] public section

open Optimization PaperLib.Optimization

section BranchAndCutCounterexamples

/-- **Irrational real constraints counterexample:** for real constraints `A ∈ ℝ^{l × n_x}` and
`a ∈ ℝ^l`, there exists an instance satisfying every standing hypothesis whose integer feasible set
is `X = {0}`, yet the continuous relaxation `\bar{X}` is unbounded and the root master relaxation
is unbounded below (`¬ BddBelow`). -/
theorem exists_compact_feasUpper_unbounded_contFeasUpper_irrational :
    ∃ (P : GammaRobustMinMaxProblem 0 2 1 3) (Γ : ℕ) (I : Set (Fin 0 ⊕ Fin 2)),
      P.HasBinaryLowerDomain ∧
      IsNonincreasingDev P.Δf ∧
      (1 ≤ Γ ∧ Γ ≤ 1) ∧
      P.HasNonemptyLowerLevel ∧
      P.HasCompactJointFeasible ∧
      P.HasBoundedIntLowerLinking I ∧
      (∀ x ∈ P.feasUpper, (0 : ℝ) ≤ P.robustLowerVal Γ x) ∧
      ¬ Bornology.IsBounded P.contFeasUpper ∧
      ¬ BddBelow (P.masterObj '' P.rootOmega 0) := by
  let y₀ : Fin 1 → ℝ := ![0]
  let A_mat : Matrix (Fin 3) (Fin 0 ⊕ Fin 2) ℝ := Matrix.of fun r k ↦
    match k with
    | Sum.inl i => Fin.elim0 i
    | Sum.inr j =>
      if r = 0 then if j = 0 then 1 else 0
      else if r = 1 then if j = 0 then -Real.sqrt 2 else 1
      else if j = 0 then Real.sqrt 2 else -1
  let P : GammaRobustMinMaxProblem 0 2 1 3 :=
    { c := Sum.elim Fin.elim0 ![-1, 0]
      f := ![0]
      Δf := ![0]
      A := A_mat
      a := ![0, 0, 0]
      Y := fun _ ↦ {y₀} }
  have hy₀_bin : IsBinaryVec y₀ := fun i ↦ by fin_cases i; exact isBinary_zero
  have hbin : P.HasBinaryLowerDomain := (P.hasBinaryLowerDomain_iff).mpr fun _ y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl; exact hy₀_bin
  have hord : IsNonincreasingDev P.Δf := isNonincreasingDev_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, fun i ↦ by fin_cases i; exact le_rfl⟩
  have hne : P.HasNonemptyLowerLevel :=
    (P.hasNonemptyLowerLevel_iff).mpr fun _ _ ↦ Set.singleton_nonempty y₀
  have hfeas_eq : P.feasUpper = {0} := by
    ext x
    rw [P.mem_feasUpper_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hA, hz⟩
      obtain ⟨z₀, hz₀⟩ := hz 0
      obtain ⟨z₁, hz₁⟩ := hz 1
      have hr1 : 0 ≤ -Real.sqrt 2 * x (Sum.inr 0) + x (Sum.inr 1) := by
        simpa [P, A_mat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hA 1
      have hr2 : 0 ≤ Real.sqrt 2 * x (Sum.inr 0) - x (Sum.inr 1) := by
        simpa [P, A_mat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          sub_eq_add_neg] using hA 2
      have hsqrt_eq : x (Sum.inr 1) = Real.sqrt 2 * x (Sum.inr 0) := by linarith
      have hz0_eq : z₀ = 0 := by
        by_contra hz0_ne
        have h0r : (z₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz0_ne
        have hEq : (z₁ : ℝ) = Real.sqrt 2 * (z₀ : ℝ) := by rw [hz₁, hz₀, hsqrt_eq]
        have hq : ((z₁ / z₀ : ℚ) : ℝ) = Real.sqrt 2 := by
          push_cast; rw [div_eq_iff h0r, hEq, mul_comm]
        exact irrational_sqrt_two.ne_rat (z₁ / z₀) hq.symm
      have hx0 : x (Sum.inr 0) = 0 := by rw [← hz₀, hz0_eq, Int.cast_zero]
      have hx1 : x (Sum.inr 1) = 0 := by rw [hsqrt_eq, hx0, mul_zero]
      ext k; rcases k with i | j
      · exact i.elim0
      · fin_cases j <;> simp [hx0, hx1]
    · rintro rfl
      refine ⟨fun r ↦ ?_, fun _ ↦ ⟨0, by simp⟩⟩
      fin_cases r <;> simp [P, A_mat, Matrix.mulVec, dotProduct]
  have hjoint_eq : P.jointFeasibleSet = {(0, y₀)} := by
    ext ⟨x, y⟩
    simp only [P.mem_jointFeasibleSet_iff, hfeas_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, Set.mem_singleton_iff.mp hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, by simp [P, hy]⟩⟩
  have hcomp : P.HasCompactJointFeasible := (P.hasCompactJointFeasible_iff).mpr
    ⟨⟨(0, y₀), hjoint_eq ▸ Set.mem_singleton _⟩, hjoint_eq ▸ isCompact_singleton⟩
  have hlink : P.HasBoundedIntLowerLinking (intCoordSet 0 2) :=
    P.hasBoundedIntLowerLinking_of_compact_intCoords Set.Subset.rfl
      ((dependsOnlyOn_iff _ _).mpr fun _ _ _ ↦ rfl)
      (P.isCompact_feasUpper_of_compactJoint hne hcomp)
  have hη : ∀ x ∈ P.feasUpper, (0 : ℝ) ≤ P.robustLowerVal 1 x := fun x _ ↦ by
    have hY : P.Y x = {y₀} := rfl
    rw [P.robustLowerVal_def, hY, Set.image_singleton, csSup_singleton, robustLowerObj_apply]
    simp [P, y₀, discreteBudgetMax_def]
  let ray : ℝ → (Fin 0 ⊕ Fin 2) → ℝ := fun t ↦ Sum.elim Fin.elim0 ![t, Real.sqrt 2 * t]
  have hray_cont : ∀ t : ℝ, 0 ≤ t → ray t ∈ P.contFeasUpper := fun t ht ↦ by
    rw [P.mem_contFeasUpper_iff]
    intro r
    fin_cases r <;> simp [P, A_mat, ray, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ht]
  have hnot_bdd : ¬ Bornology.IsBounded P.contFeasUpper := by
    intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    let t := max R 0 + 1
    have hmem := hR (hray_cont t (by positivity))
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hcoord : ‖ray t (Sum.inr 0)‖ ≤ ‖ray t‖ := norm_le_pi_norm (ray t) (Sum.inr 0)
    have hle : t ≤ R :=
      (le_abs_self t).trans (by simpa [ray, Real.norm_eq_abs] using hcoord.trans hmem)
    linarith [le_max_left R 0]
  have hnot_bddBelow : ¬ BddBelow (P.masterObj '' P.rootOmega 0) := by
    rintro ⟨L, hL⟩
    let t := max (-L) 0 + 1
    have hmem : (ray t, (0 : ℝ)) ∈ P.rootOmega 0 := ⟨hray_cont t (by positivity), le_rfl⟩
    have hle := hL ⟨(ray t, 0), hmem, rfl⟩
    have heval : P.masterObj (ray t, 0) = -t := by
      simp [P, ray, dotProduct, Fintype.sum_sum_type]
    rw [heval] at hle
    linarith [le_max_left (-L) 0]
  exact ⟨P, 1, intCoordSet 0 2, hbin, hord, ⟨le_rfl, le_rfl⟩, hne, hcomp, hlink, hη,
    hnot_bdd, hnot_bddBelow⟩

/-- **Branch-return boundary witness:** even on a rational compact pure-integer problem satisfying
all standing assumptions, the root LP optimum `(x⁰, η⁰) = (1/2, 0)` has `x⁰ ∈ \bar{X} \ X`, and
updating the upper bound `U` with `c^\top x⁰ + \Phi_{\mathrm{rob}}(x⁰) = 1/2` falls strictly below
`robOptVal = 1`, which would prune the unique feasible integer point `(1, 0)`. -/
theorem exists_alg1_branch_fallthrough_corrupts_ub :
    ∃ (P : GammaRobustMinMaxProblem 0 1 1 2) (Γ : ℕ) (I : Set (Fin 0 ⊕ Fin 1))
      (p₀ : ((Fin 0 ⊕ Fin 1) → ℝ) × ℝ),
      P.HasBinaryLowerDomain ∧
      IsNonincreasingDev P.Δf ∧
      (1 ≤ Γ ∧ Γ ≤ 1) ∧
      P.HasNonemptyLowerLevel ∧
      P.HasCompactJointFeasible ∧
      P.HasBoundedIntLowerLinking I ∧
      p₀ ∈ P.rootOmega 0 ∧
      IsMinOn P.masterObj (P.rootOmega 0) p₀ ∧
      p₀.1 ∉ P.feasUpper ∧
      P.c ⬝ᵥ p₀.1 + P.robustLowerVal Γ p₀.1 < P.robOptVal Γ := by
  let y₀ : Fin 1 → ℝ := ![0]
  let P : GammaRobustMinMaxProblem 0 1 1 2 :=
    { c := Sum.elim Fin.elim0 ![1]
      f := ![0]
      Δf := ![0]
      A := Matrix.of fun r _ ↦ if r = 0 then 2 else -1
      a := ![1, -1]
      Y := fun _ ↦ {y₀} }
  have hy₀_bin : IsBinaryVec y₀ := fun i ↦ by fin_cases i; exact isBinary_zero
  have hbin : P.HasBinaryLowerDomain := (P.hasBinaryLowerDomain_iff).mpr fun _ y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl; exact hy₀_bin
  have hord : IsNonincreasingDev P.Δf := isNonincreasingDev_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, fun i ↦ by fin_cases i; exact le_rfl⟩
  have hne : P.HasNonemptyLowerLevel :=
    (P.hasNonemptyLowerLevel_iff).mpr fun _ _ ↦ Set.singleton_nonempty y₀
  have hcont_iff : ∀ x : (Fin 0 ⊕ Fin 1) → ℝ,
      x ∈ P.contFeasUpper ↔ 1 / 2 ≤ x (Sum.inr 0) ∧ x (Sum.inr 0) ≤ 1 := fun x ↦ by
    rw [P.mem_contFeasUpper_iff]
    constructor
    · intro hA
      have h0 : 1 ≤ 2 * x (Sum.inr 0) := by
        simpa [P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hA 0
      have h1 : -1 ≤ -x (Sum.inr 0) := by
        simpa [P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hA 1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩ r
      fin_cases r
      · simpa [P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          (by linarith : 1 ≤ 2 * x (Sum.inr 0))
      · simpa [P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          (by linarith : -1 ≤ -x (Sum.inr 0))
  let x₁ : (Fin 0 ⊕ Fin 1) → ℝ := Sum.elim Fin.elim0 ![1]
  have hfeas_eq : P.feasUpper = {x₁} := by
    ext x
    rw [P.mem_feasUpper_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hA, hz⟩
      obtain ⟨z, hz0⟩ := hz 0
      obtain ⟨hlo, hhi⟩ := (hcont_iff x).mp ((P.mem_contFeasUpper_iff).mpr hA)
      have hz_pos : (0 : ℤ) < z := (Int.cast_lt (R := ℝ)).mp (by rw [hz0, Int.cast_zero]; linarith)
      have hz_le : z ≤ 1 := (Int.cast_le (R := ℝ)).mp (by rw [hz0, Int.cast_one]; linarith)
      have hz1 : z = 1 := by omega
      ext k; rcases k with i | j
      · exact i.elim0
      · fin_cases j; simp [x₁, ← hz0, hz1]
    · rintro rfl
      refine ⟨(P.mem_contFeasUpper_iff).mp ((hcont_iff x₁).mpr ⟨by norm_num [x₁], by simp [x₁]⟩),
        fun _ ↦ ⟨1, by simp [x₁]⟩⟩
  have hjoint_eq : P.jointFeasibleSet = {(x₁, y₀)} := by
    ext ⟨x, y⟩
    simp only [P.mem_jointFeasibleSet_iff, hfeas_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, Set.mem_singleton_iff.mp hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, by simp [P, hy]⟩⟩
  have hcomp : P.HasCompactJointFeasible := (P.hasCompactJointFeasible_iff).mpr
    ⟨⟨(x₁, y₀), hjoint_eq ▸ Set.mem_singleton _⟩, hjoint_eq ▸ isCompact_singleton⟩
  have hlink : P.HasBoundedIntLowerLinking (intCoordSet 0 1) :=
    P.hasBoundedIntLowerLinking_of_compact_intCoords Set.Subset.rfl
      ((dependsOnlyOn_iff _ _).mpr fun _ _ _ ↦ rfl)
      (P.isCompact_feasUpper_of_compactJoint hne hcomp)
  have hphi : ∀ x, P.robustLowerVal 1 x = 0 := fun x ↦ by
    have hY : P.Y x = {y₀} := rfl
    rw [P.robustLowerVal_def, hY, Set.image_singleton, csSup_singleton, robustLowerObj_apply]
    simp [P, y₀, discreteBudgetMax_def]
  have hrobOpt : P.robOptVal 1 = 1 := by
    obtain ⟨xS, hxS, _, _, _, hEq⟩ := P.exists_isMinOn_epiFeasibleSet 1 hbin hne hcomp hlink
    rw [hfeas_eq] at hxS
    rw [hEq, Set.mem_singleton_iff.mp hxS, hphi]
    simp [P, x₁, dotProduct, Fintype.sum_sum_type]
  let p₀ : ((Fin 0 ⊕ Fin 1) → ℝ) × ℝ := (Sum.elim Fin.elim0 ![1 / 2], 0)
  have hp₀_mem : p₀ ∈ P.rootOmega 0 :=
    ⟨(hcont_iff p₀.1).mpr ⟨by simp [p₀], by norm_num [p₀]⟩, le_rfl⟩
  have hp₀_min : IsMinOn P.masterObj (P.rootOmega 0) p₀ := by
    rintro ⟨x, η⟩ ⟨hx, hη⟩
    obtain ⟨hlo, _⟩ := (hcont_iff x).mp hx
    have hc1 : P.c ⬝ᵥ x = x (Sum.inr 0) := by simp [P, dotProduct, Fintype.sum_sum_type]
    have hc0 : P.c ⬝ᵥ p₀.1 = 1 / 2 := by simp [P, p₀, dotProduct, Fintype.sum_sum_type]
    change P.c ⬝ᵥ p₀.1 + p₀.2 ≤ P.c ⬝ᵥ x + η
    linarith
  have hp₀_not : p₀.1 ∉ P.feasUpper := by
    rw [hfeas_eq, Set.mem_singleton_iff]
    intro hEq
    have hval := congrFun hEq (Sum.inr 0)
    simp [p₀, x₁] at hval
  have hcorrupt : P.c ⬝ᵥ p₀.1 + P.robustLowerVal 1 p₀.1 < P.robOptVal 1 := by
    rw [hphi, hrobOpt]
    simp only [P, p₀, dotProduct, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
      Fintype.sum_unique, Sum.elim_inr, zero_add, add_zero]
    norm_num
  exact ⟨P, 1, intCoordSet 0 1, p₀, hbin, hord, ⟨le_rfl, le_rfl⟩, hne, hcomp, hlink,
    hp₀_mem, hp₀_min, hp₀_not, hcorrupt⟩

/-- **Arbitrary valid cuts infinite-loop counterexample:** even on a rational compact pure-integer
singleton `X = \bar{X} = {0}` satisfying every standing assumption, there exists an infinite
sequence of closed half-space cuts `C t` that are globally valid for `P.epiFeasibleSet 1` and
strictly exclude the current node relaxation optimum `p t` whenever `p t` is bilevel infeasible
(`(p t).2 < P.subprobValFun 1 2 (p t).1`), yet the cut loop never terminates at any finite step
`t`. -/
theorem exists_arbitrary_valid_cuts_infinite_loop :
    ∃ (P : GammaRobustMinMaxProblem 0 1 1 2) (Γ : ℕ) (I : Set (Fin 0 ⊕ Fin 1))
      (C : ℕ → Set (((Fin 0 ⊕ Fin 1) → ℝ) × ℝ))
      (p : ℕ → ((Fin 0 ⊕ Fin 1) → ℝ) × ℝ),
      P.HasBinaryLowerDomain ∧
      IsNonincreasingDev P.Δf ∧
      (1 ≤ Γ ∧ Γ ≤ 1) ∧
      P.HasNonemptyLowerLevel ∧
      P.HasCompactJointFeasible ∧
      P.HasBoundedIntLowerLinking I ∧
      (∀ t, IsClosed (C t) ∧ P.epiFeasibleSet Γ ⊆ C t) ∧
      (∀ t,
        let Ωt := P.rootOmega 0 ∩ ⋂ k < t, C k
        p t ∈ Ωt ∧ IsMinOn P.masterObj Ωt (p t) ∧
          p t ∉ C t ∧ (p t).1 ∈ P.feasUpper ∧
          (p t).2 < P.subprobValFun Γ 2 (p t).1) := by
  let y₁ : Fin 1 → ℝ := ![1]
  let P : GammaRobustMinMaxProblem 0 1 1 2 :=
    { c := 0
      f := ![1]
      Δf := ![0]
      A := Matrix.of fun r _ ↦ if r = 0 then 1 else -1
      a := ![0, 0]
      Y := fun _ ↦ {y₁} }
  have hy₁_bin : IsBinaryVec y₁ := fun i ↦ by fin_cases i; exact isBinary_one
  have hbin : P.HasBinaryLowerDomain := (P.hasBinaryLowerDomain_iff).mpr fun _ y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl; exact hy₁_bin
  have hord : IsNonincreasingDev P.Δf := isNonincreasingDev_iff.mpr
    ⟨fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl, fun i ↦ by fin_cases i; exact le_rfl⟩
  have hne : P.HasNonemptyLowerLevel :=
    (P.hasNonemptyLowerLevel_iff).mpr fun _ _ ↦ Set.singleton_nonempty y₁
  have hcont_eq : P.contFeasUpper = {0} := by
    ext x
    rw [P.mem_contFeasUpper_iff, Set.mem_singleton_iff]
    constructor
    · intro hA
      have h0 : 0 ≤ x (Sum.inr 0) := by
        simpa [P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hA 0
      have h1 : 0 ≤ -x (Sum.inr 0) := by
        simpa [P, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hA 1
      ext k; rcases k with i | j
      · exact i.elim0
      · fin_cases j; simp; linarith
    · rintro rfl r
      fin_cases r <;> simp [P, Matrix.mulVec, dotProduct]
  have hfeas_eq : P.feasUpper = {0} := by
    ext x
    rw [P.mem_feasUpper_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hA, _⟩
      exact Set.mem_singleton_iff.mp (hcont_eq ▸ (P.mem_contFeasUpper_iff).mpr hA)
    · rintro rfl
      exact ⟨(P.mem_contFeasUpper_iff).mp (hcont_eq ▸ rfl), fun _ ↦ ⟨0, by simp⟩⟩
  have hjoint_eq : P.jointFeasibleSet = {(0, y₁)} := by
    ext ⟨x, y⟩
    simp only [P.mem_jointFeasibleSet_iff, hfeas_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, Set.mem_singleton_iff.mp hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, by simp [P, hy]⟩⟩
  have hcomp : P.HasCompactJointFeasible := (P.hasCompactJointFeasible_iff).mpr
    ⟨⟨(0, y₁), hjoint_eq ▸ Set.mem_singleton _⟩, hjoint_eq ▸ isCompact_singleton⟩
  have hlink : P.HasBoundedIntLowerLinking (intCoordSet 0 1) :=
    P.hasBoundedIntLowerLinking_of_compact_intCoords Set.Subset.rfl
      ((dependsOnlyOn_iff _ _).mpr fun _ _ _ ↦ rfl)
      (P.isCompact_feasUpper_of_compactJoint hne hcomp)
  have hphi : ∀ x, P.robustLowerVal 1 x = 1 := fun x ↦ by
    have hY : P.Y x = {y₁} := rfl
    rw [P.robustLowerVal_def, hY, Set.image_singleton, csSup_singleton, robustLowerObj_apply]
    simp [P, y₁, discreteBudgetMax_def]
  have hsub2 : ∀ x, P.subprobValFun 1 2 x = 1 := fun x ↦ by
    have hY : P.Y x = {y₁} := rfl
    rw [P.subprobValFun_def, hY, Set.image_singleton, csSup_singleton, subprobObj_nY_add_one]
    simp [P, y₁]
  let C : ℕ → Set (((Fin 0 ⊕ Fin 1) → ℝ) × ℝ) :=
    fun t ↦ {q | 1 - (1 / 2 : ℝ) ^ (t + 1) ≤ q.2}
  let p : ℕ → ((Fin 0 ⊕ Fin 1) → ℝ) × ℝ :=
    fun t ↦ (0, 1 - (1 / 2 : ℝ) ^ t)
  have hC_valid : ∀ t, IsClosed (C t) ∧ P.epiFeasibleSet 1 ⊆ C t := fun t ↦ by
    refine ⟨isClosed_le continuous_const continuous_snd, ?_⟩
    rintro ⟨x, η⟩ hq
    obtain ⟨_, hη⟩ := (P.mem_epiFeasibleSet_iff).mp hq
    rw [hphi] at hη
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ (t + 1) := by positivity
    change 1 - (1 / 2 : ℝ) ^ (t + 1) ≤ η
    linarith
  have hloop : ∀ t,
      let Ωt := P.rootOmega 0 ∩ ⋂ k < t, C k
      p t ∈ Ωt ∧ IsMinOn P.masterObj Ωt (p t) ∧
        p t ∉ C t ∧ (p t).1 ∈ P.feasUpper ∧ (p t).2 < P.subprobValFun 1 2 (p t).1 := fun t ↦ by
    dsimp only
    have hp_pow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmem_root : p t ∈ P.rootOmega 0 := by
      rw [P.mem_rootOmega_iff, hcont_eq]
      exact ⟨rfl, sub_nonneg.mpr hp_pow⟩
    have hmem_inter : p t ∈ ⋂ k < t, C k := by
      simp only [Set.mem_iInter]
      intro k hk
      change 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ 1 - (1 / 2 : ℝ) ^ t
      have hpow_le : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hmin : IsMinOn P.masterObj (P.rootOmega 0 ∩ ⋂ k < t, C k) (p t) := by
      rintro ⟨x, η⟩ ⟨⟨_, hη0⟩, hCk⟩
      change P.c ⬝ᵥ (p t).1 + (p t).2 ≤ P.c ⬝ᵥ x + η
      simp only [P, zero_dotProduct, zero_add]
      cases t with
      | zero => simpa [p] using hη0
      | succ m =>
        have hm := (Set.mem_iInter.mp ((Set.mem_iInter.mp hCk) m)) (Nat.lt_succ_self m)
        simpa [C, p] using hm
    have hnot : p t ∉ C t := by
      change ¬ (1 - (1 / 2 : ℝ) ^ (t + 1) ≤ 1 - (1 / 2 : ℝ) ^ t)
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
      have hpow_lt : (1 / 2 : ℝ) ^ (t + 1) < (1 / 2 : ℝ) ^ t := by
        rw [pow_succ]; linarith
      linarith
    have hlt_sub : (p t).2 < P.subprobValFun 1 2 (p t).1 := by
      rw [hsub2]
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
      change 1 - (1 / 2 : ℝ) ^ t < 1; linarith
    exact ⟨⟨hmem_root, hmem_inter⟩, hmin, hnot, hfeas_eq ▸ rfl, hlt_sub⟩
  exact ⟨P, 1, intCoordSet 0 1, C, p, hbin, hord, ⟨le_rfl, le_rfl⟩, hne, hcomp, hlink,
    hC_valid, hloop⟩

end BranchAndCutCounterexamples

end

end Papers.arxiv_2608_17876
