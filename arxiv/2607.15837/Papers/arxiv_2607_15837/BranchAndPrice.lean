module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.Labeling
public import Papers.arxiv_2607_15837.Relaxation
public import Papers.arxiv_2607_15837.SafeDualBounds

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Column Generation Loop, Early Branching, Farkas Pricing, Heuristic BnP, and Round-Up Failure

Formalization of the second half of Section 6 (`\label{sec:bnp}`,
`main.tex:812–872`) and the round-up property counterexample from the Conclusion
(`main.tex:1116–1120`) of Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, and Edward Lam,
*"A Numerically-safe Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition
Problem"*, `arXiv:2607.15837v1`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Dual Stabilization**: `smoothedDual`, `sum_smoothedDual`, `reducedCost_smoothedDual`,
  `isDualFeasible_rmpMatrix_smoothedDual`, `isDualFeasible_mpMatrix_smoothedDual`,
  `smoothedDual_neg_reducedCost_implies_endpoint`, `smoothedDual_bound_of_no_neg_reducedCost`.
- **Column Generation Loop**: `cg_fathoming_sound`,
  `cg_relaxed_no_neg_implies_mp_optimal`, `intReducedCost_ge_iff_div_le`,
  `cg_safe_integer_lagrangian_bound`, `cg_safe_integer_lagrangian_bound_of_int`.
- **Early Branching**: `subproblem_opt_sandwich`, `early_branching_no_bound_improvement`.
- **Farkas Pricing & Root RMP Initialization**: `root_rmp_singletons_feasible`, `IsFarkasRay`,
  `rmp_infeasible_iff_exists_isFarkasRay`, `farkas_pricing_proves_subproblem_infeasible`,
  `farkas_pricing_necessary_column`.
- **Heuristic Branch-and-Price**: `HeuristicDominates`, `Dominates.toHeuristicDominates`,
  `exists_counterexample_heuristic_dominance`.
- **Failure of the Round-Up Property**: `exists_counterexample_roundUp_property`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`):
- Dual stabilization (line 821): `smoothedDual`, `sum_smoothedDual`, `reducedCost_smoothedDual`,
  `isDualFeasible_rmpMatrix_smoothedDual`, `isDualFeasible_mpMatrix_smoothedDual`,
  `smoothedDual_neg_reducedCost_implies_endpoint`, `smoothedDual_bound_of_no_neg_reducedCost`.
- Column generation loop (`\label{alg:cg-loop}`, lines 812–854): `cg_fathoming_sound`,
  `cg_relaxed_no_neg_implies_mp_optimal`, `cg_safe_integer_lagrangian_bound`,
  `cg_safe_integer_lagrangian_bound_of_int`.
- Early branching (lines 856–858): `subproblem_opt_sandwich`,
  `early_branching_no_bound_improvement`.
- Farkas pricing and root RMP initialization (lines 860–862): `root_rmp_singletons_feasible`,
  `IsFarkasRay`, `rmp_infeasible_iff_exists_isFarkasRay`,
  `farkas_pricing_proves_subproblem_infeasible`, `farkas_pricing_necessary_column`.
- Heuristic branch-and-price (lines 864–871): `HeuristicDominates`,
  `Dominates.toHeuristicDominates`, `exists_counterexample_heuristic_dominance`.
- Failure of the round-up property (lines 1116–1120): `exists_counterexample_roundUp_property`.

## Formalization notes

None in Section 6 (`main.tex:812–872`) or the Conclusion round-up discussion (`main.tex:1116–1120`).
-/

public section

namespace Papers.arxiv_2607_15837

open scoped Matrix

/-! ### 1. Dual Stabilization (`main.tex:821`) -/

section DualStabilization
variable {V : Type*}

/-- Smoothed dual vector $\tilde{\pi} = \alpha \pi + (1 - \alpha) \pi^{\mathrm{prev}}$ for dual
stabilization (`main.tex:821`). -/
def smoothedDual (α : ℝ) (π πPrev : V → ℝ) : V → ℝ :=
  fun i ↦ α * π i + (1 - α) * πPrev i

lemma smoothedDual_def (α : ℝ) (π πPrev : V → ℝ) :
    smoothedDual α π πPrev = fun i ↦ α * π i + (1 - α) * πPrev i := by rfl

@[simp, grind =] lemma smoothedDual_apply (α : ℝ) (π πPrev : V → ℝ) (i : V) :
    smoothedDual α π πPrev i = α * π i + (1 - α) * πPrev i := by rfl

/-- Linearity of the dual objective under smoothing. -/
theorem sum_smoothedDual [Fintype V] (α : ℝ) (π πPrev : V → ℝ) :
    ∑ i : V, smoothedDual α π πPrev i =
      α * ∑ i : V, π i + (1 - α) * ∑ i : V, πPrev i := by
  simp only [smoothedDual_apply, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Affine linearity of cycle reduced costs under dual smoothing. -/
theorem reducedCost_smoothedDual [DecidableEq V] {G : SimpleGraph V} (α : ℝ)
    (π πPrev : V → ℝ) (C : ElementaryCycle G) :
    reducedCost (smoothedDual α π πPrev) C =
      α * reducedCost π C + (1 - α) * reducedCost πPrev C := by
  simp only [reducedCost_apply, smoothedDual_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Convex dual smoothing preserves `(RMP)` dual feasibility. -/
theorem isDualFeasible_rmpMatrix_smoothedDual [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {Ω' : Finset (FeasibleCycle G t q)} {α : ℝ}
    {π πPrev : V → ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ : LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) π)
    (hPrev : LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) πPrev) :
    LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) (smoothedDual α π πPrev) := by
  rw [isDualFeasible_rmpMatrix_iff_reducedCost_nonneg] at hπ hPrev ⊢
  intro C hC
  rw [reducedCost_smoothedDual]
  exact add_nonneg (mul_nonneg hα0 (hπ C hC)) (mul_nonneg (sub_nonneg.mpr hα1) (hPrev C hC))

/-- Convex dual smoothing preserves `(MP)` dual feasibility. -/
theorem isDualFeasible_mpMatrix_smoothedDual [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {α : ℝ} {π πPrev : V → ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hπ : LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π)
    (hPrev : LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) πPrev) :
    LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) (smoothedDual α π πPrev) := by
  rw [isDualFeasible_mpMatrix_iff_reducedCost_nonneg] at hπ hPrev ⊢
  intro C
  rw [reducedCost_smoothedDual]
  exact add_nonneg (mul_nonneg hα0 (hπ C)) (mul_nonneg (sub_nonneg.mpr hα1) (hPrev C))

/-- Any column with negative reduced cost under smoothed duals (`α ∈ (0, 1]`) has negative
reduced cost under at least one of the two endpoint dual vectors `π` or `πPrev`. -/
theorem smoothedDual_neg_reducedCost_implies_endpoint [DecidableEq V] {G : SimpleGraph V}
    {α : ℝ} {π πPrev : V → ℝ} {C : ElementaryCycle G} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hneg : reducedCost (smoothedDual α π πPrev) C < 0) :
    reducedCost π C < 0 ∨ reducedCost πPrev C < 0 := by
  by_contra h
  push Not at h
  rw [reducedCost_smoothedDual] at hneg
  have h1 : 0 ≤ α * reducedCost π C := mul_nonneg hα0.le h.1
  have h2 : 0 ≤ (1 - α) * reducedCost πPrev C := mul_nonneg (sub_nonneg.mpr hα1) h.2
  linarith

/-- If no feasible cycle has negative reduced cost under `smoothedDual α π πPrev`, then its dual
objective bounds every `(MP)` primal-feasible objective and every cycle partition cardinality. -/
theorem smoothedDual_bound_of_no_neg_reducedCost [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {α : ℝ} {π πPrev : V → ℝ}
    (hnonneg : ∀ C : FeasibleCycle G t q, 0 ≤ reducedCost (smoothedDual α π πPrev) C.1) :
    (∀ x : FeasibleCycle G t q → ℝ,
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x →
      ∑ i : V, smoothedDual α π πPrev i ≤ (fun _ ↦ (1 : ℝ)) ⬝ᵥ x) ∧
    (∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P →
      ∑ i : V, smoothedDual α π πPrev i ≤ (P.card : ℝ)) := by
  have hdual : LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1)
      (smoothedDual α π πPrev) :=
    isDualFeasible_mpMatrix_iff_reducedCost_nonneg.mpr hnonneg
  refine ⟨fun x hx ↦ ?_, fun P hP ↦ dualObj_le_card_of_isCyclePartition hdual hP⟩
  simpa [dotProduct] using LinearProgramming.weak_duality hx hdual

end DualStabilization

/-! ### 2. Column Generation Loop (`\label{alg:cg-loop}`, `main.tex:812–854`) -/

section ColumnGenerationLoop
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t : V → V → ℝ} {q : V → ℝ}

/-- **Exact Fathoming / Pruning Soundness (`alg:cg-loop`, line 844)**: if the incumbent integer
upper bound `UB` satisfies `UB ≤ ⌈LB_{lg}(π, z)⌉`, then every valid cycle partition `P` has
cardinality at least `UB`, so pruning the node cannot discard any strictly better solution. -/
theorem cg_fathoming_sound {π z : V → ℝ} {UB : ℕ}
    (hz : ∀ s : V, ∀ C : FeasibleCycle G t q, s ∈ C.1.nodes → z s ≤ reducedCost π C.1)
    (hUB : (UB : ℤ) ≤ ⌈lagrangianLowerBound π z⌉)
    {P : Finset (FeasibleCycle G t q)} (hP : IsCyclePartition P) :
    UB ≤ P.card := by
  have hle : (UB : ℤ) ≤ (P.card : ℤ) :=
    hUB.trans (ceil_lagrangianLowerBound_le_card_of_isCyclePartition hP hz)
  exact_mod_cast hle

/-- **Relaxed-Pricing Termination Optimality (`main.tex:819, 853`)**: if `(x, π)` solves `(RMP)`
on `Ω'` with zero duality gap and a pricing relaxation `S` containing all length-feasible
elementary cycles admits no negative reduced-cost cycle, then `(extendColumns Ω' x, π)` is
primal-dual optimal for `(MP)`. -/
theorem cg_relaxed_no_neg_implies_mp_optimal {Ω' : Finset (FeasibleCycle G t q)}
    {x : Ω' → ℝ} {π : V → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x)
    (hπ : LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) π)
    (hgap : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = (fun _ ↦ (1 : ℝ)) ⬝ᵥ π)
    (S : Set (NonElemCycle G))
    (hS : ∀ C : FeasibleCycle G t q,
      ∃ c : PreCycle G, ElementaryCycle.mk c = C.1 ∧ c.toNonElemCycle ∈ S)
    (hnonneg : ∀ C ∈ S, 0 ≤ C.reducedCost π) :
    LinearProgramming.IsPrimalOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1)
        (extendColumns Ω' x) ∧
      LinearProgramming.IsDualOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) π := by
  refine column_generation_optimality hx hπ hgap fun C _ ↦ ?_
  obtain ⟨c, hc, hcS⟩ := hS C
  rw [← hc, ← c.toNonElemCycle_reducedCost]
  exact hnonneg c.toNonElemCycle hcS

omit [Fintype V] in
/-- Exact integer reduced-cost lower bound equivalence for scaled duals (`M > 0`). -/
theorem intReducedCost_ge_iff_div_le {M : ℕ} (hM : 0 < M) (π : V → ℝ) (zInt : ℤ)
    (C : ElementaryCycle G) :
    zInt ≤ (M : ℤ) - ∑ i ∈ C.nodes, scaledIntDual M π i ↔
      (zInt : ℝ) / (M : ℝ) ≤ reducedCost (repairedDual M π) C := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrc : reducedCost (repairedDual M π) C =
      (((M : ℤ) - ∑ i ∈ C.nodes, scaledIntDual M π i : ℤ) : ℝ) / (M : ℝ) := by
    rw [reducedCost_apply, Int.cast_sub, Int.cast_natCast, Int.cast_sum, sub_div,
      div_self hMpos.ne', Finset.sum_div]
    simp only [repairedDual_apply]
  rw [hrc, div_le_div_iff_of_pos_right hMpos]
  exact_mod_cast Iff.rfl

omit [DecidableEq V] in
private lemma safe_integer_lagrangian_eq {M : ℕ} (hM : 0 < M) (π : V → ℝ) (zInt : V → ℤ) :
    lagrangianLowerBound (repairedDual M π) (fun s ↦ (zInt s : ℝ) / (M : ℝ)) =
      (((∑ i : V, scaledIntDual M π i : ℤ) + ∑ s : V, min 0 (zInt s) : ℤ) : ℝ) / (M : ℝ) := by
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := (Nat.cast_pos.mpr hM).le
  rw [lagrangianLowerBound_apply, Int.cast_add, add_div, Int.cast_sum, Int.cast_sum,
    Finset.sum_div, Finset.sum_div]
  simp_rw [repairedDual_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : zInt s ≤ 0
  · have hsr : (zInt s : ℝ) ≤ 0 := by exact_mod_cast hs
    rw [min_eq_right hs, min_eq_right (div_nonpos_of_nonpos_of_nonneg hsr hMnn)]
  · push Not at hs
    have hsr : (0 : ℝ) ≤ (zInt s : ℝ) := by exact_mod_cast hs.le
    rw [min_eq_left hs.le, min_eq_left (div_nonneg hsr hMnn), Int.cast_zero, zero_div]

/-- **Numerically-Safe Exact-Integer Lagrangian Bound (`alg:cg-loop`, lines 833–835, 843)**:
combining `repairedDual M π` with integer-scaled per-node pricing lower bounds `zInt : V → ℤ`
produces a mathematically certified lower bound on `(MP)` and its integer ceiling bounds every
feasible cycle partition cardinality `P.card`. -/
theorem cg_safe_integer_lagrangian_bound {M : ℕ} (hM : 0 < M) (π : V → ℝ) (zInt : V → ℤ)
    (hz : ∀ s : V, ∀ C : FeasibleCycle G t q, s ∈ C.1.nodes →
      (zInt s : ℝ) / (M : ℝ) ≤ reducedCost (repairedDual M π) C.1) :
    (∀ x : FeasibleCycle G t q → ℝ,
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x →
      (((∑ i : V, scaledIntDual M π i : ℤ) + ∑ s : V, min 0 (zInt s) : ℤ) : ℝ) / (M : ℝ) ≤
        (fun _ ↦ (1 : ℝ)) ⬝ᵥ x) ∧
    (∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P →
      ⌈(((∑ i : V, scaledIntDual M π i : ℤ) + ∑ s : V, min 0 (zInt s) : ℤ) : ℝ) / (M : ℝ)⌉ ≤
        (P.card : ℤ)) := by
  have heq := safe_integer_lagrangian_eq hM π zInt
  refine ⟨fun x hx ↦ ?_, fun P hP ↦ ?_⟩
  · rw [← heq]
    exact lagrangianLowerBound_le_mp_obj hx (repairedDual M π)
      (fun s ↦ (zInt s : ℝ) / (M : ℝ)) hz
  · rw [← heq]
    exact ceil_lagrangianLowerBound_le_card_of_isCyclePartition hP hz

/-- Pure integer-arithmetic form of `cg_safe_integer_lagrangian_bound`. -/
theorem cg_safe_integer_lagrangian_bound_of_int {M : ℕ} (hM : 0 < M) (π : V → ℝ) (zInt : V → ℤ)
    (hz : ∀ s : V, ∀ C : FeasibleCycle G t q, s ∈ C.1.nodes →
      zInt s ≤ (M : ℤ) - ∑ i ∈ C.1.nodes, scaledIntDual M π i) :
    (∀ x : FeasibleCycle G t q → ℝ,
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x →
      (((∑ i : V, scaledIntDual M π i : ℤ) + ∑ s : V, min 0 (zInt s) : ℤ) : ℝ) / (M : ℝ) ≤
        (fun _ ↦ (1 : ℝ)) ⬝ᵥ x) ∧
    (∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P →
      ⌈(((∑ i : V, scaledIntDual M π i : ℤ) + ∑ s : V, min 0 (zInt s) : ℤ) : ℝ) / (M : ℝ)⌉ ≤
        (P.card : ℤ)) :=
  cg_safe_integer_lagrangian_bound hM π zInt fun s C hs ↦
    (intReducedCost_ge_iff_div_le hM π (zInt s) C.1).mp (hz s C hs)

end ColumnGenerationLoop

/-! ### 3. Early Branching (`main.tex:856–858`) -/

section EarlyBranching
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {t : V → V → ℝ} {q : V → ℝ}

private lemma sum_mul_liftSubColumns {Ω₁ Ω₂ : Finset (FeasibleCycle G t q)} (hsub : Ω₁ ⊆ Ω₂)
    (f : FeasibleCycle G t q → ℝ) (x : Ω₁ → ℝ) :
    (∑ C : Ω₂, f C.1 * extendColumns Ω₁ x C.1) = ∑ C : Ω₁, f C.1 * x C := by
  have h1 : (∑ C : Ω₂, f C.1 * extendColumns Ω₁ x C.1) =
      ∑ C ∈ Ω₂, f C * extendColumns Ω₁ x C :=
    Finset.sum_coe_sort Ω₂ (fun C ↦ f C * extendColumns Ω₁ x C)
  have h2 : (∑ C ∈ Ω₂, f C * extendColumns Ω₁ x C) = ∑ C ∈ Ω₁, f C * extendColumns Ω₁ x C :=
    (Finset.sum_subset hsub fun C _ hC ↦ by
      rw [extendColumns_apply_of_notMem Ω₁ x hC, mul_zero]).symm
  have h3 : (∑ C ∈ Ω₁, f C * extendColumns Ω₁ x C) = ∑ C : Ω₁, f C.1 * x C := by
    rw [← Finset.sum_coe_sort Ω₁ (fun C ↦ f C * extendColumns Ω₁ x C)]
    exact Finset.sum_congr rfl fun C _ ↦ by rw [extendColumns_apply_of_mem Ω₁ x C.2]
  exact h1.trans (h2.trans h3)

private lemma isPrimalFeasible_liftSubColumns {Ω₁ Ω₂ : Finset (FeasibleCycle G t q)}
    (hsub : Ω₁ ⊆ Ω₂) {x : Ω₁ → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (rmpMatrix Ω₁) (fun _ ↦ 1) x) :
    LinearProgramming.IsPrimalFeasible (rmpMatrix Ω₂) (fun _ ↦ 1)
      (fun C : Ω₂ ↦ extendColumns Ω₁ x C.1) := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  refine ⟨funext fun i ↦ ?_, fun C ↦ ?_⟩
  · have hmul : (rmpMatrix Ω₁ *ᵥ x) i = 1 := congrFun hx.mulVec_eq i
    simp only [Matrix.mulVec, dotProduct, rmpMatrix_apply] at hmul ⊢
    exact (sum_mul_liftSubColumns hsub (fun C ↦ cycleIncidence i C.1) x).trans hmul
  · by_cases hC : C.1 ∈ Ω₁
    · rw [extendColumns_apply_of_mem Ω₁ x hC]
      exact hx.nonneg ⟨C.1, hC⟩
    · rw [extendColumns_apply_of_notMem Ω₁ x hC]

private lemma dotProduct_one_liftSubColumns {Ω₁ Ω₂ : Finset (FeasibleCycle G t q)}
    (hsub : Ω₁ ⊆ Ω₂) (x : Ω₁ → ℝ) :
    (fun _ : Ω₂ ↦ (1 : ℝ)) ⬝ᵥ (fun C : Ω₂ ↦ extendColumns Ω₁ x C.1) =
      (fun _ : Ω₁ ↦ (1 : ℝ)) ⬝ᵥ x := by
  simpa only [dotProduct] using sum_mul_liftSubColumns hsub (fun _ ↦ 1) x

/-- **Branch-and-Bound Subproblem Sandwich (`main.tex:857–858`)**: for parent allowed columns
`Ω_p`, child allowed columns `Ω_n ⊆ Ω_p`, and initial child `(RMP)` columns `Ω'_n ⊆ Ω_n`, the
child `(MP)` optimum is sandwiched between the parent `(MP)` optimum and any feasible initial
child `(RMP)` objective: `z*_MP(p) ≤ z*_MP(n) ≤ z_RMP(n)`. -/
theorem subproblem_opt_sandwich {Ω_p Ω_n Ω'_n : Finset (FeasibleCycle G t q)}
    (hnp : Ω_n ⊆ Ω_p) (hrn : Ω'_n ⊆ Ω_n)
    {x_rmp : Ω'_n → ℝ} {x_mp_n : Ω_n → ℝ} {x_mp_p : Ω_p → ℝ}
    (hx_rmp : LinearProgramming.IsPrimalFeasible (rmpMatrix Ω'_n) (fun _ ↦ 1) x_rmp)
    (hx_mp_n : LinearProgramming.IsPrimalOptimal (rmpMatrix Ω_n) (fun _ ↦ 1) (fun _ ↦ 1) x_mp_n)
    (hx_mp_p : LinearProgramming.IsPrimalOptimal (rmpMatrix Ω_p) (fun _ ↦ 1) (fun _ ↦ 1) x_mp_p) :
    (∑ C : Ω_p, x_mp_p C) ≤ (∑ C : Ω_n, x_mp_n C) ∧
      (∑ C : Ω_n, x_mp_n C) ≤ (∑ C : Ω'_n, x_rmp C) := by
  have h1 := hx_mp_p.le_dotProduct (isPrimalFeasible_liftSubColumns hnp hx_mp_n.isPrimalFeasible)
  rw [dotProduct_one_liftSubColumns hnp x_mp_n] at h1
  have h2 := hx_mp_n.le_dotProduct (isPrimalFeasible_liftSubColumns hrn hx_rmp)
  rw [dotProduct_one_liftSubColumns hrn x_rmp] at h2
  exact ⟨by simpa [dotProduct] using h1, by simpa [dotProduct] using h2⟩

/-- **Early Branching Justification (`main.tex:856–858`)**: if a valid parent lower bound
`LB_parent ≤ z*_MP(p)` satisfies `⌈z_RMP(n)⌉ ≤ ⌈LB_parent⌉` (in particular
`⌈z_RMP(n)⌉ = ⌈LB_parent⌉`), then `⌈z*_MP(n)⌉ = ⌈LB_parent⌉`, so solving pricing at child `n`
cannot improve the rounded lower bound over the parent. -/
theorem early_branching_no_bound_improvement {Ω_p Ω_n Ω'_n : Finset (FeasibleCycle G t q)}
    (hnp : Ω_n ⊆ Ω_p) (hrn : Ω'_n ⊆ Ω_n)
    {x_rmp : Ω'_n → ℝ} {x_mp_n : Ω_n → ℝ} {x_mp_p : Ω_p → ℝ}
    (hx_rmp : LinearProgramming.IsPrimalFeasible (rmpMatrix Ω'_n) (fun _ ↦ 1) x_rmp)
    (hx_mp_n : LinearProgramming.IsPrimalOptimal (rmpMatrix Ω_n) (fun _ ↦ 1) (fun _ ↦ 1) x_mp_n)
    (hx_mp_p : LinearProgramming.IsPrimalOptimal (rmpMatrix Ω_p) (fun _ ↦ 1) (fun _ ↦ 1) x_mp_p)
    {LB_parent : ℝ} (hLB : LB_parent ≤ ∑ C : Ω_p, x_mp_p C)
    (hceil : ⌈∑ C : Ω'_n, x_rmp C⌉ ≤ ⌈LB_parent⌉) :
    ⌈∑ C : Ω_n, x_mp_n C⌉ = ⌈LB_parent⌉ := by
  obtain ⟨h1, h2⟩ := subproblem_opt_sandwich hnp hrn hx_rmp hx_mp_n hx_mp_p
  exact le_antisymm ((Int.ceil_mono h2).trans hceil) (Int.ceil_mono (hLB.trans h1))

end EarlyBranching

/-! ### 4. Farkas Pricing and Root `(RMP)` Initialization (`main.tex:860–862`) -/

section FarkasPricing
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {t : V → V → ℝ} {q : V → ℝ}

private lemma isPrimalFeasible_rmpMatrix_of_isCyclePartition_subset
    {Ω' P : Finset (FeasibleCycle G t q)} (hsub : P ⊆ Ω') (hP : IsCyclePartition P) :
    LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1)
        (fun C : Ω' ↦ cyclePartitionIndicator P C.1) ∧
      (fun _ : Ω' ↦ (1 : ℝ)) ⬝ᵥ (fun C : Ω' ↦ cyclePartitionIndicator P C.1) = (P.card : ℝ) := by
  have hxMP := (isSPBinaryFeasible_iff.mp (isSPBinaryFeasible_cyclePartitionIndicator hP)).1
  have hsum : ∀ f : FeasibleCycle G t q → ℝ,
      (∑ C : Ω', f C.1 * cyclePartitionIndicator P C.1) =
        ∑ C : FeasibleCycle G t q, f C * cyclePartitionIndicator P C := fun f ↦ by
    rw [Finset.sum_coe_sort Ω' (fun C ↦ f C * cyclePartitionIndicator P C)]
    exact Finset.sum_subset (Finset.subset_univ Ω') fun C _ hC ↦ by
      have hnotP : C ∉ P := fun hmem ↦ hC (hsub hmem)
      rw [cyclePartitionIndicator_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotP), mul_zero]
  refine ⟨LinearProgramming.isPrimalFeasible_iff.mpr ⟨funext fun i ↦ ?_, fun C ↦ ?_⟩, ?_⟩
  · have hmul : (mpMatrix G t q *ᵥ cyclePartitionIndicator P) i = 1 := congrFun hxMP.mulVec_eq i
    simp only [Matrix.mulVec, dotProduct, rmpMatrix_apply, mpMatrix_apply] at hmul ⊢
    exact (hsum (fun C ↦ cycleIncidence i C.1)).trans hmul
  · exact hxMP.nonneg C.1
  · have hobj := hsum (fun _ ↦ 1)
    simpa only [dotProduct] using hobj.trans (dotProduct_one_cyclePartitionIndicator P)

/-- **Root `(RMP)` Initialization Feasibility (`main.tex:862`)**: when `∀ i, 0 < q i` and `Ω'`
contains every singleton cycle `(i)`, `(RMP)` on `Ω'` is primal-feasible with objective
`(Fintype.card V : ℝ)`. -/
theorem root_rmp_singletons_feasible {hq : ∀ i : V, 0 < q i}
    {Ω' : Finset (FeasibleCycle G t q)}
    (hsing : ∀ i : V, FeasibleCycle.singleton G t q i (hq i).le ∈ Ω') :
    ∃ x : Ω' → ℝ, LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x ∧
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = (Fintype.card V : ℝ) := by
  let P : Finset (FeasibleCycle G t q) :=
    Finset.univ.image fun i : V ↦ FeasibleCycle.singleton G t q i (hq i).le
  have hP : IsCyclePartition P := by
    rw [isCyclePartition_iff_existsUnique]
    intro i
    refine ⟨FeasibleCycle.singleton G t q i (hq i).le,
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, by simp⟩, fun C ⟨hCP, hiC⟩ ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hCP
    simp only [FeasibleCycle.singleton_val, ElementaryCycle.nodes_singleton,
      Finset.mem_singleton] at hiC
    subst hiC; rfl
  have hcard : P.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ FeasibleCycle.singleton_injective, Finset.card_univ]
  have hsub : P ⊆ Ω' := by
    intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact hsing i
  obtain ⟨hfeas, hobj⟩ := isPrimalFeasible_rmpMatrix_of_isCyclePartition_subset hsub hP
  exact ⟨_, hfeas, hobj.trans (by exact_mod_cast hcard)⟩

/-- Dual Farkas infeasibility ray `y : V → ℝ` for `(RMP)` on `Ω'`:
`∑_{i ∈ C} y_i ≤ 0` for all `C ∈ Ω'` and `∑_{i ∈ V} y_i > 0`. -/
def IsFarkasRay (Ω' : Finset (FeasibleCycle G t q)) (y : V → ℝ) : Prop :=
  (∀ C ∈ Ω', ∑ i ∈ C.1.nodes, y i ≤ 0) ∧ 0 < ∑ i : V, y i

lemma isFarkasRay_def (Ω' : Finset (FeasibleCycle G t q)) (y : V → ℝ) :
    IsFarkasRay Ω' y = ((∀ C ∈ Ω', ∑ i ∈ C.1.nodes, y i ≤ 0) ∧ 0 < ∑ i : V, y i) := by rfl

@[simp, grind =] lemma isFarkasRay_iff {Ω' : Finset (FeasibleCycle G t q)} {y : V → ℝ} :
    IsFarkasRay Ω' y ↔ (∀ C ∈ Ω', ∑ i ∈ C.1.nodes, y i ≤ 0) ∧ 0 < ∑ i : V, y i := by rfl

private lemma rmpMatrix_transpose_mulVec_apply (Ω' : Finset (FeasibleCycle G t q))
    (y : V → ℝ) (C : Ω') :
    ((rmpMatrix Ω')ᵀ *ᵥ y) C = ∑ i ∈ C.1.1.nodes, y i := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rmpMatrix_apply]

/-- **Farkas Alternative for `(RMP)` (`main.tex:861`)**: `(RMP)` on `Ω'` is primal-infeasible if
and only if there exists a Farkas ray `y : V → ℝ` satisfying `IsFarkasRay Ω' y`. -/
theorem rmp_infeasible_iff_exists_isFarkasRay (Ω' : Finset (FeasibleCycle G t q)) :
    (¬ ∃ x : Ω' → ℝ, LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x) ↔
      ∃ y : V → ℝ, IsFarkasRay Ω' y := by
  have hfarkas := Matrix.farkas_homogeneous (rmpMatrix Ω')ᵀ (fun _ : V ↦ (1 : ℝ))
  have hlhs : (∃ u : Ω' → ℝ, 0 ≤ u ∧ ((rmpMatrix Ω')ᵀ)ᵀ *ᵥ u = fun _ ↦ 1) ↔
      ∃ x : Ω' → ℝ, LinearProgramming.IsPrimalFeasible (rmpMatrix Ω') (fun _ ↦ 1) x := by
    refine exists_congr fun u ↦ ?_
    rw [Matrix.transpose_transpose, LinearProgramming.isPrimalFeasible_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun C ↦ h1 C⟩, fun ⟨h1, h2⟩ ↦ ⟨fun C ↦ h2 C, h1⟩⟩
  rw [← hlhs, hfarkas]
  push Not
  refine exists_congr fun y ↦ ?_
  rw [isFarkasRay_iff]
  have hle : (rmpMatrix Ω')ᵀ *ᵥ y ≤ 0 ↔ ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, y i ≤ 0 := by
    constructor
    · intro h C hC
      have h0 := h ⟨C, hC⟩
      rwa [rmpMatrix_transpose_mulVec_apply] at h0
    · intro h ⟨C, hC⟩
      rw [rmpMatrix_transpose_mulVec_apply]
      exact h C hC
  have hdot : (0 : ℝ) < (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ y ↔ 0 < ∑ i : V, y i := by
    simp [dotProduct]
  exact and_congr hle hdot

/-- **Farkas Pricing Infeasibility Proof (`main.tex:861`)**: if `y` is a Farkas ray for `(RMP)`
on `Ω'` and Farkas pricing finds no allowed column `C ∈ Ω_n` with `0 < ∑ i ∈ C.1.nodes, y i`,
then the subproblem `(RMP)` on `Ω_n` is LP-infeasible and admits no valid cycle partition inside
`Ω_n`. -/
theorem farkas_pricing_proves_subproblem_infeasible {Ω' Ω_n : Finset (FeasibleCycle G t q)}
    {y : V → ℝ} (hy : IsFarkasRay Ω' y)
    (hpricing : ∀ C ∈ Ω_n, ∑ i ∈ C.1.nodes, y i ≤ 0) :
    (¬ ∃ x : Ω_n → ℝ, LinearProgramming.IsPrimalFeasible (rmpMatrix Ω_n) (fun _ ↦ 1) x) ∧
      (∀ P : Finset (FeasibleCycle G t q), P ⊆ Ω_n → ¬ IsCyclePartition P) := by
  have hinf : ¬ ∃ x : Ω_n → ℝ, LinearProgramming.IsPrimalFeasible (rmpMatrix Ω_n) (fun _ ↦ 1) x :=
    (rmp_infeasible_iff_exists_isFarkasRay Ω_n).mpr ⟨y, hpricing, hy.2⟩
  refine ⟨hinf, fun P hsub hP ↦ hinf ?_⟩
  exact ⟨_, (isPrimalFeasible_rmpMatrix_of_isCyclePartition_subset hsub hP).1⟩

/-- **Farkas Pricing Necessity (`main.tex:861`)**: if `y` is a Farkas ray for `(RMP)` on `Ω'`
and the full subproblem on `Ω_n` is LP-feasible, then there exists a missing column
`C ∈ Ω_n \ Ω'` with strictly positive Farkas weight `0 < ∑ i ∈ C.1.nodes, y i`. -/
theorem farkas_pricing_necessary_column {Ω' Ω_n : Finset (FeasibleCycle G t q)} {y : V → ℝ}
    (hy : IsFarkasRay Ω' y)
    (hfeas : ∃ x : Ω_n → ℝ, LinearProgramming.IsPrimalFeasible (rmpMatrix Ω_n) (fun _ ↦ 1) x) :
    ∃ C ∈ Ω_n, C ∉ Ω' ∧ 0 < ∑ i ∈ C.1.nodes, y i := by
  by_contra hno
  push Not at hno
  have hall : ∀ C ∈ Ω_n, ∑ i ∈ C.1.nodes, y i ≤ 0 := fun C hC ↦
    if hmem : C ∈ Ω' then hy.1 C hmem else hno C hC hmem
  exact (farkas_pricing_proves_subproblem_infeasible hy hall).1 hfeas

end FarkasPricing

/-! ### 5. Heuristic Branch-and-Price (`main.tex:864–871`) -/

section HeuristicBranchAndPrice

/-- Heuristic label dominance (`main.tex:868`): drops the visited-set subset condition from exact
dominance (`Dominates`) and compares only `(last, redCost, time, minCrit)`. -/
def HeuristicDominates {V : Type*} (ℓ_a ℓ_b : PathLabel V) : Prop :=
  ℓ_a.last = ℓ_b.last ∧ ℓ_a.redCost ≤ ℓ_b.redCost ∧
    ℓ_a.time ≤ ℓ_b.time ∧ ℓ_b.minCrit ≤ ℓ_a.minCrit

lemma heuristicDominates_def {V : Type*} (ℓ_a ℓ_b : PathLabel V) :
    HeuristicDominates ℓ_a ℓ_b =
      (ℓ_a.last = ℓ_b.last ∧ ℓ_a.redCost ≤ ℓ_b.redCost ∧
        ℓ_a.time ≤ ℓ_b.time ∧ ℓ_b.minCrit ≤ ℓ_a.minCrit) := by rfl

@[simp, grind =] lemma heuristicDominates_iff {V : Type*} {ℓ_a ℓ_b : PathLabel V} :
    HeuristicDominates ℓ_a ℓ_b ↔
      ℓ_a.last = ℓ_b.last ∧ ℓ_a.redCost ≤ ℓ_b.redCost ∧
        ℓ_a.time ≤ ℓ_b.time ∧ ℓ_b.minCrit ≤ ℓ_a.minCrit := by rfl

/-- Exact dominance implies heuristic dominance for valid labels (using `minCrit_ge_of_subset`). -/
theorem Dominates.toHeuristicDominates {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q π : V → ℝ} {s : V} {ℓ_a ℓ_b : PathLabel V}
    (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hdom : Dominates ℓ_a ℓ_b) : HeuristicDominates ℓ_a ℓ_b := by
  obtain ⟨hlast, hrc, htime, hsub⟩ := dominates_iff.mp hdom
  exact ⟨hlast, hrc, htime, minCrit_ge_of_subset hva hvb hsub⟩

private def heurGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private def heurTime (u v : Fin 4) : ℝ :=
  if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 2 else if u = v then 0 else 1

private lemma heurTime_symm (u v : Fin 4) : heurTime u v = heurTime v u := by
  simp only [heurTime]
  by_cases h03 : (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
  · have h30 : (v = 0 ∧ u = 3) ∨ (v = 3 ∧ u = 0) := by tauto
    simp [h03, h30]
  · have h30 : ¬ ((v = 0 ∧ u = 3) ∨ (v = 3 ∧ u = 0)) := by tauto
    simp [h03, h30, eq_comm]

private lemma heurTime_nonneg (u v : Fin 4) : 0 ≤ heurTime u v := by
  simp only [heurTime]; split_ifs <;> norm_num

private def heurCrit : Fin 4 → ℝ := fun _ ↦ 5
private noncomputable def heurDual : Fin 4 → ℝ := fun _ ↦ (1 / 2 : ℝ)

private lemma heurGraph_bipartite {u v : Fin 4} (h : heurGraph.Adj u v) :
    (u.1 + v.1) % 2 = 1 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def heurPreCycle4 : PreCycle heurGraph where
  verts := [0, 3, 2, 1]
  verts_ne_nil := List.cons_ne_nil _ _
  nodup := by decide
  adj_cyclic _ := fun ⟨k, hk⟩ ↦ by
    match k with
    | 0 => simp [heurGraph]
    | 1 => simp [heurGraph]
    | 2 => simp [heurGraph]
    | 3 => simp [heurGraph]
    | k + 4 => simp at hk

private lemma heurCycle4_feasible :
    (ElementaryCycle.mk heurPreCycle4).IsLengthFeasible heurTime heurCrit := by
  rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_mk_of_symm heurTime_symm]
  have hcrit : (ElementaryCycle.mk heurPreCycle4).critTime heurCrit = 5 := by
    rw [ElementaryCycle.critTime_def]
    exact Finset.inf'_const _ 5
  rw [hcrit, ite_eq_right_iff.mpr (by decide)]
  change (∑ k : Fin 4,
    heurTime ([0, 3, 2, 1][k.1]) ([0, 3, 2, 1][(k.1 + 1) % 4]'(Nat.mod_lt _ (by decide)))) ≤ 5
  rw [Fin.sum_univ_four]
  norm_num [heurTime]

private def heurCStar : FeasibleCycle heurGraph heurTime heurCrit :=
  ⟨ElementaryCycle.mk heurPreCycle4, heurCycle4_feasible⟩

private lemma heur_card_le_two_of_ne_cStar {C : FeasibleCycle heurGraph heurTime heurCrit}
    (hne : C ≠ heurCStar) : C.1.nodes.card ≤ 2 := by
  by_contra hgt
  obtain ⟨c, hc⟩ := C.1.exists_rep
  have hlen_gt : 2 < c.verts.length := by
    rw [← hc, ElementaryCycle.card_nodes_mk] at hgt; omega
  have hlen_le : c.verts.length ≤ 4 := by
    simpa [Fintype.card_fin] using c.nodup.length_le_card
  have hcases : c.verts.length = 3 ∨ c.verts.length = 4 := by omega
  rcases hcases with h3 | h4
  · have h01 := heurGraph_bipartite (c.adj_cyclic (by omega) ⟨0, by omega⟩)
    have h12 := heurGraph_bipartite (c.adj_cyclic (by omega) ⟨1, by omega⟩)
    have h20 := heurGraph_bipartite (c.adj_cyclic (by omega) ⟨2, by omega⟩)
    norm_num [h3] at h01 h12 h20
    omega
  · have hmem0 : (0 : Fin 4) ∈ c.verts := by
      have hcard : c.verts.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup c.nodup, h4]
      have huniv : c.verts.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ 0
    obtain ⟨idx, hidx, h0eq⟩ := List.mem_iff_getElem.mp hmem0
    let r := c.rotate idx
    have hrlen : r.verts.length = 4 := by rw [PreCycle.rotate_verts, List.length_rotate, h4]
    have hr0 : r.verts[0]'(by omega) = 0 := by
      simp [r, PreCycle.rotate_verts, List.getElem_rotate, Nat.mod_eq_of_lt hidx, h0eq]
    have hreq : ElementaryCycle.mk r = C.1 := (c.mk_rotate idx).trans hc
    have hradj0 := r.adj_cyclic (by omega) ⟨0, by omega⟩
    have hradj1 := r.adj_cyclic (by omega) ⟨1, by omega⟩
    have hradj2 := r.adj_cyclic (by omega) ⟨2, by omega⟩
    have hradj3 := r.adj_cyclic (by omega) ⟨3, by omega⟩
    simp only [hrlen] at hradj0 hradj1 hradj2 hradj3
    cases hlist : r.verts with
    | nil => simp [hlist] at hrlen
    | cons a l1 =>
      cases l1 with
      | nil => simp [hlist] at hrlen
      | cons b l2 =>
        cases l2 with
        | nil => simp [hlist] at hrlen
        | cons d l3 =>
          cases l3 with
          | nil => simp [hlist] at hrlen
          | cons e l4 =>
            cases l4 with
            | cons _ _ => simp [hlist] at hrlen
            | nil =>
              have ha0 : a = 0 := by simpa [hlist] using hr0
              subst ha0
              have hnd : ([0, b, d, e] : List (Fin 4)).Nodup := hlist ▸ r.nodup
              have hab : heurGraph.Adj 0 b := by simpa [hlist] using hradj0
              have hbd : heurGraph.Adj b d := by simpa [hlist] using hradj1
              have hde : heurGraph.Adj d e := by simpa [hlist] using hradj2
              have hea : heurGraph.Adj e 0 := by simpa [hlist] using hradj3
              have hdihed : r.DihedralEquiv heurPreCycle4 := by
                rw [PreCycle.dihedralEquiv_iff, hlist]
                change [0, b, d, e] ~r [0, 3, 2, 1] ∨ [0, b, d, e].reverse ~r [0, 3, 2, 1]
                fin_cases b <;> fin_cases d <;> fin_cases e <;>
                  simp [heurGraph] at hab hbd hde hea hnd
                · right; exact ⟨3, by decide⟩
                · left; exact ⟨0, by decide⟩
              apply hne
              apply Subtype.ext
              rw [← hreq]
              exact ElementaryCycle.mk_eq_mk_iff.mpr hdihed

/-- **Counterexample to Heuristic Dominance (`main.tex:868–871`)**: on the 4-cycle `C₄` with
symmetric nonnegative travel times `t`, `q ≡ 5`, and `(RMP)`-optimal dual `π ≡ 1/2` (giving
`z_RMP = 2`), two valid labels `ℓ_a` (`0 → 1 → 2`) and `ℓ_b` (`0 → 3 → 2`) satisfy
`HeuristicDominates ℓ_a ℓ_b` (with strictly smaller time `ℓ_a.time < ℓ_b.time`), yet:
- `ℓ_b` extends by `w = [1, 0]` to the unique negative reduced-cost cycle `C*` (`reducedCost = -1`),
- `ℓ_a` cannot extend by `w` without revisiting vertex `1` (`¬ Disjoint w.toFinset ℓ_a.nodes`),
- missing `C*` yields heuristic pricing bound `z_heur = 0` on all remaining cycles, producing a
  heuristic Lagrangian bound `2` that strictly exceeds both the true `(MP)` LP optimum `1` and the
  true integer optimum `P*.card = 1`. -/
theorem exists_counterexample_heuristic_dominance :
    ∃ (G : SimpleGraph (Fin 4)) (t : Fin 4 → Fin 4 → ℝ) (q π : Fin 4 → ℝ)
      (s : Fin 4) (ℓ_a ℓ_b : PathLabel (Fin 4)) (w : List (Fin 4))
      (Cstar : FeasibleCycle G t q) (Ω' : Finset (FeasibleCycle G t q))
      (x_rmp : Ω' → ℝ) (x_mp : FeasibleCycle G t q → ℝ) (π_mp : Fin 4 → ℝ)
      (Pstar : Finset (FeasibleCycle G t q)) (z_heur : ℝ)
      (hvbw : ValidLabel G t q π s (extendWalk t q π ℓ_b w))
      (hw_ne : (extendWalk t q π ℓ_b w).tail ≠ [])
      (hw_last : (extendWalk t q π ℓ_b w).last = s),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      ValidLabel G t q π s ℓ_a ∧ ValidLabel G t q π s ℓ_b ∧
      ℓ_a.time ≤ ℓ_a.minCrit ∧ ℓ_b.time ≤ ℓ_b.minCrit ∧
      HeuristicDominates ℓ_a ℓ_b ∧ ¬ Dominates ℓ_a ℓ_b ∧
      (extendWalk t q π ℓ_b w).time ≤ (extendWalk t q π ℓ_b w).minCrit ∧
      hvbw.toElementaryCycle hw_ne hw_last = Cstar.1 ∧
      reducedCost π Cstar.1 < 0 ∧
      ¬ Disjoint w.toFinset ℓ_a.nodes ∧
      ¬ (extendWalk t q π ℓ_a w).tail.Nodup ∧
      LinearProgramming.IsPrimalOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) x_rmp ∧
      LinearProgramming.IsDualOptimal (rmpMatrix Ω') (fun _ ↦ 1) (fun _ ↦ 1) π ∧
      (∀ C : FeasibleCycle G t q, C ≠ Cstar → z_heur ≤ reducedCost π C.1) ∧
      LinearProgramming.IsPrimalOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) x_mp ∧
      LinearProgramming.IsDualOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) π_mp ∧
      IsCyclePartition Pstar ∧
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ x_mp < (fun _ ↦ (1 : ℝ)) ⬝ᵥ x_rmp + min 0 z_heur ∧
      (Pstar.card : ℝ) < (fun _ ↦ (1 : ℝ)) ⬝ᵥ x_rmp + min 0 z_heur ∧
      (Pstar.card : ℝ) < lagrangianLowerBound π (fun _ ↦ z_heur) := by
  let ℓ_a := extendWalk heurTime heurCrit heurDual (initialLabel heurCrit 0) [1, 2]
  let ℓ_b := extendWalk heurTime heurCrit heurDual (initialLabel heurCrit 0) [3, 2]
  let w : List (Fin 4) := [1, 0]
  have hva : ValidLabel heurGraph heurTime heurCrit heurDual 0 ℓ_a :=
    validLabel_extendWalk (validLabel_initialLabel heurGraph) (by simp) (by decide) (by simp)
      (by decide) (by simp [heurGraph])
  have hvb : ValidLabel heurGraph heurTime heurCrit heurDual 0 ℓ_b :=
    validLabel_extendWalk (validLabel_initialLabel heurGraph) (by simp) (by decide) (by simp)
      (by decide) (by simp [heurGraph])
  have hvbw : ValidLabel heurGraph heurTime heurCrit heurDual 0
      (extendWalk heurTime heurCrit heurDual ℓ_b w) :=
    validLabel_extendWalk hvb (by simp [ℓ_b]) (by decide) (by simp [ℓ_b, w])
      (by decide) (by simp [ℓ_b, w, heurGraph])
  have hw_ne : (extendWalk heurTime heurCrit heurDual ℓ_b w).tail ≠ [] := by simp [ℓ_b, w]
  have hw_last : (extendWalk heurTime heurCrit heurDual ℓ_b w).last = 0 := by simp [ℓ_b, w]
  have hta : ℓ_a.time ≤ ℓ_a.minCrit := by
    simp only [ℓ_a, initialLabel_minCrit, extendWalk_cons, extendWalk_nil, extendLabel_minCrit,
      extendLabel_time, initialLabel_time, initialLabel_last, extendLabel_last, heurCrit]
    norm_num [heurTime]
  have htb : ℓ_b.time ≤ ℓ_b.minCrit := by
    simp only [ℓ_b, initialLabel_minCrit, extendWalk_cons, extendWalk_nil, extendLabel_minCrit,
      extendLabel_time, initialLabel_time, initialLabel_last, extendLabel_last, heurCrit]
    norm_num [heurTime]
  have htbw : (extendWalk heurTime heurCrit heurDual ℓ_b w).time ≤
      (extendWalk heurTime heurCrit heurDual ℓ_b w).minCrit := by
    simp only [ℓ_b, w, initialLabel_minCrit, extendWalk_cons, extendWalk_nil, extendLabel_minCrit,
      extendLabel_time, initialLabel_time, initialLabel_last, extendLabel_last, heurCrit]
    norm_num [heurTime]
  have hdom : HeuristicDominates ℓ_a ℓ_b := by
    rw [heuristicDominates_iff]
    refine ⟨by simp [ℓ_a, ℓ_b], ?_, ?_, ?_⟩
    · simp only [ℓ_a, ℓ_b, extendWalk_redCost, initialLabel_redCost, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, heurDual]
      norm_num
    · simp only [ℓ_a, ℓ_b, extendWalk_time, initialLabel_time, initialLabel_last,
        walkTime_cons_cons, walkTime_singleton, heurTime]
      norm_num
    · simp only [ℓ_a, ℓ_b, extendWalk_cons, extendWalk_nil, extendLabel_minCrit,
        initialLabel_minCrit, heurCrit]
      norm_num
  have hnotdom : ¬ Dominates ℓ_a ℓ_b := by
    rw [dominates_iff]
    rintro ⟨_, _, _, hsub⟩
    have h1a : (1 : Fin 4) ∈ ℓ_a.nodes := by simp [ℓ_a]
    have h1b : (1 : Fin 4) ∈ ℓ_b.nodes := hsub h1a
    simp [ℓ_b] at h1b
  have hcyc_bw : hvbw.toElementaryCycle hw_ne hw_last = heurCStar.1 := by
    have hfeas_bw : (hvbw.toElementaryCycle hw_ne hw_last).IsLengthFeasible heurTime heurCrit := by
      rw [ElementaryCycle.isLengthFeasible_iff,
        hvbw.travelTime_toElementaryCycle heurTime_symm hw_ne hw_last,
        hvbw.critTime_toElementaryCycle hw_ne hw_last]
      exact htbw
    by_contra hne
    have hle := heur_card_le_two_of_ne_cStar
      (C := ⟨hvbw.toElementaryCycle hw_ne hw_last, hfeas_bw⟩)
      (fun h ↦ hne (congrArg Subtype.val h))
    have huniv : (hvbw.toElementaryCycle hw_ne hw_last).nodes = Finset.univ := by
      rw [hvbw.nodes_toElementaryCycle hw_ne hw_last]
      ext x; fin_cases x <;> simp [ℓ_b, w]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hrc_star : reducedCost heurDual heurCStar.1 < 0 := by
    rw [reducedCost_apply]
    have huniv : heurCStar.1.nodes = Finset.univ := by
      ext x
      simp only [heurCStar, heurPreCycle4, ElementaryCycle.nodes_mk]
      fin_cases x <;> decide
    rw [huniv, Fin.sum_univ_four]
    norm_num [heurDual]
  let Ω' : Finset (FeasibleCycle heurGraph heurTime heurCrit) := Finset.univ.erase heurCStar
  have h01_adj : heurGraph.Adj 0 1 := by simp [heurGraph]
  have h23_adj : heurGraph.Adj 2 3 := by simp [heurGraph]
  let c01 : FeasibleCycle heurGraph heurTime heurCrit :=
    ⟨ElementaryCycle.twoCycle h01_adj, by
      rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
        ElementaryCycle.critTime_twoCycle]; norm_num [heurTime, heurCrit]⟩
  let c23 : FeasibleCycle heurGraph heurTime heurCrit :=
    ⟨ElementaryCycle.twoCycle h23_adj, by
      rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
        ElementaryCycle.critTime_twoCycle]; norm_num [heurTime, heurCrit]⟩
  have hPrmp :
      IsCyclePartition ({c01, c23} : Finset (FeasibleCycle heurGraph heurTime heurCrit)) := by
    rw [isCyclePartition_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · simp [Function.onFun, c01, c23]
      · simp [Function.onFun, c01, c23]
      · exact absurd rfl hxy
    · ext x; fin_cases x <;> simp [c01, c23]
  have hsub_rmp : ({c01, c23} : Finset _) ⊆ Ω' := by
    intro C hC
    rw [Finset.mem_erase]
    refine ⟨fun hEq ↦ ?_, Finset.mem_univ C⟩
    subst hEq
    have hcard : heurCStar.1.nodes.card = 4 := by
      rw [show heurCStar.1.nodes = Finset.univ from by
        ext x; simp only [heurCStar, heurPreCycle4, ElementaryCycle.nodes_mk]
        fin_cases x <;> decide]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with h1 | h2
    · rw [h1] at hcard; simp [c01] at hcard
    · rw [h2] at hcard; simp [c23] at hcard
  have hc01_ne_c23 : c01 ≠ c23 := by
    intro h
    have h0 : (0 : Fin 4) ∈ c01.1.nodes := by simp [c01]
    rw [h] at h0; simp [c23] at h0
  obtain ⟨hx_rmp_feas, hx_rmp_obj⟩ :=
    isPrimalFeasible_rmpMatrix_of_isCyclePartition_subset hsub_rmp hPrmp
  have hx_rmp_val : (fun _ : Ω' ↦ (1 : ℝ)) ⬝ᵥ
      (fun C : Ω' ↦ cyclePartitionIndicator ({c01, c23} : Finset _) C.1) = 2 := by
    rw [hx_rmp_obj, Finset.card_pair hc01_ne_c23]; norm_num
  have hnonneg_other : ∀ C : FeasibleCycle heurGraph heurTime heurCrit,
      C ≠ heurCStar → (0 : ℝ) ≤ reducedCost heurDual C.1 := fun C hne ↦ by
    rw [reducedCost_apply]
    have hle := heur_card_le_two_of_ne_cStar hne
    have hsum : ∑ i ∈ C.1.nodes, heurDual i = (C.1.nodes.card : ℝ) * (1 / 2) := by
      simp [heurDual]
    rw [hsum]
    have hler : (C.1.nodes.card : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  have hpi_rmp_feas : LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) heurDual :=
    isDualFeasible_rmpMatrix_iff_reducedCost_nonneg.mpr fun C hC ↦
      hnonneg_other C (Finset.mem_erase.mp hC).1
  have hpi_rmp_obj : (fun _ : Fin 4 ↦ (1 : ℝ)) ⬝ᵥ heurDual = 2 := by
    simp only [dotProduct, Fin.sum_univ_four, heurDual]; norm_num
  have hcs_rmp := (LinearProgramming.complementary_slackness_iff hx_rmp_feas hpi_rmp_feas).mp
    (hx_rmp_val.trans hpi_rmp_obj.symm)
  let Pstar : Finset (FeasibleCycle heurGraph heurTime heurCrit) := {heurCStar}
  have hPstar : IsCyclePartition Pstar := by
    rw [isCyclePartition_iff]
    refine ⟨by simp [Pstar], ?_⟩
    ext x
    simp only [Pstar, Finset.singleton_biUnion, heurCStar, heurPreCycle4,
      ElementaryCycle.nodes_mk]
    fin_cases x <;> decide
  let x_mp := cyclePartitionIndicator Pstar
  let π_mp : Fin 4 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hx_mp_feas : LinearProgramming.IsPrimalFeasible (mpMatrix heurGraph heurTime heurCrit)
      (fun _ ↦ 1) x_mp :=
    (isSPBinaryFeasible_iff.mp (isSPBinaryFeasible_cyclePartitionIndicator hPstar)).1
  have hx_mp_obj : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x_mp = 1 := by
    rw [dotProduct_one_cyclePartitionIndicator]; simp [Pstar]
  have hpi_mp_feas : LinearProgramming.IsDualFeasible (mpMatrix heurGraph heurTime heurCrit)
      (fun _ ↦ 1) π_mp := by
    rw [isDualFeasible_mpMatrix_iff]
    intro C
    have hcard : C.1.nodes.card ≤ 4 := by simpa using Finset.card_le_univ C.1.nodes
    have hcr : (C.1.nodes.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    simp only [Finset.sum_const, nsmul_eq_mul, π_mp]; linarith
  have hpi_mp_obj : (fun _ ↦ (1 : ℝ)) ⬝ᵥ π_mp = 1 := by
    simp only [dotProduct, Fin.sum_univ_four, π_mp]; norm_num
  have hcs_mp := (LinearProgramming.complementary_slackness_iff hx_mp_feas hpi_mp_feas).mp
    (hx_mp_obj.trans hpi_mp_obj.symm)
  refine ⟨heurGraph, heurTime, heurCrit, heurDual, 0, ℓ_a, ℓ_b, w, heurCStar, Ω',
    fun C : Ω' ↦ cyclePartitionIndicator ({c01, c23} : Finset _) C.1, x_mp, π_mp, Pstar, 0,
    hvbw, hw_ne, hw_last,
    heurTime_symm, fun u v _ ↦ heurTime_nonneg u v, fun _ ↦ by norm_num [heurCrit],
    hva, hvb, hta, htb, hdom, hnotdom, htbw, hcyc_bw, hrc_star, ?_, ?_,
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hx_rmp_feas hpi_rmp_feas hcs_rmp,
    LinearProgramming.isDualOptimal_of_complementary_slackness hx_rmp_feas hpi_rmp_feas hcs_rmp,
    hnonneg_other,
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hx_mp_feas hpi_mp_feas hcs_mp,
    LinearProgramming.isDualOptimal_of_complementary_slackness hx_mp_feas hpi_mp_feas hcs_mp,
    hPstar, ?_, ?_, ?_⟩
  · intro hdisj
    exact Finset.disjoint_left.mp hdisj (show (1 : Fin 4) ∈ w.toFinset by simp [w])
      (by simp [ℓ_a])
  · simp [ℓ_a, w]
  · rw [hx_mp_obj, hx_rmp_val]; norm_num
  · simp only [Pstar, Finset.card_singleton, Nat.cast_one, hx_rmp_val]; norm_num
  · simp only [Pstar, Finset.card_singleton, Nat.cast_one, lagrangianLowerBound_apply,
      Fin.sum_univ_four, heurDual]
    norm_num

end HeuristicBranchAndPrice

/-! ### 6. Failure of the Round-Up Property (`main.tex:1116–1120`) -/

section RoundUpCounterexample

private def ruTime (u v : Fin 6) : ℝ :=
  if (u.1 < 3 ↔ v.1 < 3) then (if u = v then 0 else 1) else 2

private lemma ruTime_symm (u v : Fin 6) : ruTime u v = ruTime v u := by
  simp only [ruTime, iff_comm, eq_comm]

private lemma ruTime_nonneg (u v : Fin 6) : 0 ≤ ruTime u v := by
  simp only [ruTime]; split_ifs <;> norm_num

private lemma ruTime_ge_one {u v : Fin 6} (hne : u ≠ v) : 1 ≤ ruTime u v := by
  simp only [ruTime, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  split_ifs <;> norm_num

private lemma ruTime_le_two (u v : Fin 6) : ruTime u v ≤ 2 := by
  simp only [ruTime]; split_ifs <;> norm_num

private lemma ruTime_triangle (u v w : Fin 6) : ruTime u w ≤ ruTime u v + ruTime v w := by
  by_cases huw : u = w
  · subst huw
    have h0 : ruTime u u = 0 := by simp [ruTime]
    linarith [h0, ruTime_nonneg u v, ruTime_nonneg v u]
  · by_cases huv : u = v
    · subst huv; simp only [ruTime, iff_self, ↓reduceIte, zero_add]; exact le_rfl
    · by_cases hvw : v = w
      · subst hvw; simp only [ruTime, iff_self, ↓reduceIte, add_zero]; exact le_rfl
      · linarith [ruTime_ge_one huv, ruTime_ge_one hvw, ruTime_le_two u w]

private def ruCrit : Fin 6 → ℝ := fun _ ↦ 2

private lemma ru_feasible_card_le_two (C : FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit) :
    C.1.nodes.card ≤ 2 := by
  by_contra hgt
  obtain ⟨c, hc⟩ := C.1.exists_rep
  have hlen : 3 ≤ c.verts.length := by
    rw [← hc, ElementaryCycle.card_nodes_mk] at hgt; omega
  have htime : (c.verts.length : ℝ) ≤ C.1.travelTime ruTime := by
    rw [← hc, ElementaryCycle.travelTime_mk_of_symm ruTime_symm, ite_eq_right_iff.mpr (by omega)]
    have hsum : (c.verts.length : ℝ) = ∑ _k : Fin c.verts.length, (1 : ℝ) := by simp
    rw [hsum]
    refine Finset.sum_le_sum fun k _ ↦ ruTime_ge_one ?_
    exact c.adj_cyclic (by omega) k
  have hcrit : C.1.critTime ruCrit = 2 := by
    rw [ElementaryCycle.critTime_def]
    exact Finset.inf'_const _ 2
  have hfeas : C.1.travelTime ruTime ≤ C.1.critTime ruCrit :=
    ElementaryCycle.isLengthFeasible_iff.mp C.2
  have h3r : (3 : ℝ) ≤ (c.verts.length : ℝ) := by exact_mod_cast hlen
  linarith

private lemma ru_feasible_same_side (C : FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit)
    {u v : Fin 6} (hu : u ∈ C.1.nodes) (hv : v ∈ C.1.nodes) :
    u.1 < 3 ↔ v.1 < 3 := by
  by_cases huv : u = v
  · subst huv; rfl
  · obtain ⟨c, hc⟩ := C.1.exists_rep
    have hcard : c.verts.length ≤ 2 := by
      rw [← ElementaryCycle.card_nodes_mk, hc]; exact ru_feasible_card_le_two C
    have hu' : u ∈ c.verts := ElementaryCycle.mem_nodes_mk.mp (hc ▸ hu)
    have hv' : v ∈ c.verts := ElementaryCycle.mem_nodes_mk.mp (hc ▸ hv)
    cases hl : c.verts with
    | nil => simp [hl] at hu'
    | cons a r =>
      cases r with
      | nil =>
        simp only [hl, List.mem_singleton] at hu' hv'
        exact absurd (hu'.trans hv'.symm) huv
      | cons b r' =>
        cases r' with
        | cons _ _ => simp [hl] at hcard
        | nil =>
          have hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
            simp only [hl, List.mem_cons, List.not_mem_nil, or_false] at hu' hv'
            rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
            · exact absurd rfl huv
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl huv
          have htime : C.1.travelTime ruTime = ruTime a b + ruTime b a := by
            rw [← hc, ElementaryCycle.travelTime_mk_of_symm ruTime_symm,
              ite_eq_right_iff.mpr (by simp [hl])]
            have hlen2 : c.verts.length = 2 := by simp [hl]
            have hcast := Fintype.sum_equiv (finCongr hlen2)
              (fun k : Fin c.verts.length ↦
                ruTime (c.verts[k.1])
                  (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos)))
              (fun k : Fin 2 ↦
                ruTime (c.verts[k.1]'(by omega))
                  (c.verts[(k.1 + 1) % 2]'(by omega)))
              (fun k ↦ by
                have hmod : (k.1 + 1) % c.verts.length = (k.1 + 1) % 2 :=
                  congrArg ((k.1 + 1) % ·) hlen2
                congr 1; simp [hmod])
            rw [hcast, Fin.sum_univ_two]
            simp [hl]
          have hcrit : C.1.critTime ruCrit = 2 := by
            rw [ElementaryCycle.critTime_def]
            exact Finset.inf'_const _ 2
          have hfeas : ruTime a b + ruTime b a ≤ 2 := by
            have h := C.2
            rw [ElementaryCycle.isLengthFeasible_iff, htime, hcrit] at h
            exact h
          have hru_le : ruTime u v ≤ 1 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              · rw [ruTime_symm v u] at hfeas; linarith
          by_contra hdiff
          have hru2 : ruTime u v = 2 := by
            simp only [ruTime, ite_eq_right_iff.mpr (fun h ↦ absurd h hdiff)]
          linarith

private def ruTwoCycle (u v : Fin 6) (hne : u ≠ v) (hside : u.1 < 3 ↔ v.1 < 3) :
    FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit :=
  ⟨ElementaryCycle.twoCycle (show (⊤ : SimpleGraph (Fin 6)).Adj u v from hne), by
    rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
      ElementaryCycle.critTime_twoCycle]
    simp only [ruTime, ruCrit, ite_eq_left_iff.mpr (fun h ↦ absurd hside h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hside.symm h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm)]
    norm_num⟩

/-- **Failure of the Round-Up Property (`main.tex:1116–1120`)**: on the complete 6-node graph `K₆`
with symmetric strictly metric travel times (`t = 1` within `{0, 1, 2}` and within `{3, 4, 5}`,
`t = 2` across the cut) and constant critical time `q ≡ 2`:
- `(MP)` has exact LP optimum `z_LP = 3` (attained by half-integral primal `x` on the six
  intra-clique 2-cycles and dual `π ≡ 1/2`), so `⌈z_LP⌉ = 3`,
- every feasible integer cycle partition `P` satisfies `4 ≤ P.card`,
- there exists a feasible integer cycle partition `P*` with `P*.card = 4`, so
  `z* = 4 > 3 = ⌈z_LP⌉`. -/
theorem exists_counterexample_roundUp_property :
    ∃ (G : SimpleGraph (Fin 6)) (t : Fin 6 → Fin 6 → ℝ) (q : Fin 6 → ℝ)
      (x : FeasibleCycle G t q → ℝ) (π : Fin 6 → ℝ)
      (Pstar : Finset (FeasibleCycle G t q)),
      (∀ u v, t u v = t v u) ∧
      (∀ u v, 0 ≤ t u v) ∧
      (∀ u v w, t u w ≤ t u v + t v w) ∧
      (∀ i, 0 < q i) ∧
      LinearProgramming.IsPrimalOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) x ∧
      LinearProgramming.IsDualOptimal (mpMatrix G t q) (fun _ ↦ 1) (fun _ ↦ 1) π ∧
      (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = 3 ∧
      ⌈(fun _ ↦ (1 : ℝ)) ⬝ᵥ x⌉ = 3 ∧
      (∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P → 4 ≤ P.card) ∧
      IsCyclePartition Pstar ∧
      Pstar.card = 4 ∧
      ⌈(fun _ ↦ (1 : ℝ)) ⬝ᵥ x⌉ < (Pstar.card : ℤ) := by
  let c01 := ruTwoCycle 0 1 (by decide) (by decide)
  let c12 := ruTwoCycle 1 2 (by decide) (by decide)
  let c20 := ruTwoCycle 2 0 (by decide) (by decide)
  let c34 := ruTwoCycle 3 4 (by decide) (by decide)
  let c45 := ruTwoCycle 4 5 (by decide) (by decide)
  let c53 := ruTwoCycle 5 3 (by decide) (by decide)
  let S6 : Finset (FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit) :=
    {c01, c12, c20, c34, c45, c53}
  have hS6_nodup : ([c01, c12, c20, c34, c45, c53] :
      List (FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit)).Nodup := by
    have hmap : (([c01, c12, c20, c34, c45, c53] : List _).map (fun C ↦ C.1.nodes)).Nodup := by
      simp only [List.map_cons, List.map_nil, c01, c12, c20, c34, c45, c53, ruTwoCycle,
        ElementaryCycle.nodes_twoCycle]
      decide
    exact List.Nodup.of_map _ hmap
  have hS6_card : S6.card = 6 := by
    have hEq : S6 = ([c01, c12, c20, c34, c45, c53] : List _).toFinset := by
      ext C; simp [S6]
    rw [hEq, List.toFinset_card_of_nodup hS6_nodup]; rfl
  let x : FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit → ℝ :=
    fun C ↦ if C ∈ S6 then (1 / 2 : ℝ) else 0
  let π : Fin 6 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx_feas : LinearProgramming.IsPrimalFeasible
      (mpMatrix (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit) (fun _ ↦ 1) x := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨funext fun i ↦ ?_, fun C ↦ by dsimp only [x]; split_ifs <;> norm_num⟩
    have hsum : (mpMatrix (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit *ᵥ x) i =
        ∑ C ∈ S6, cycleIncidence i C.1 * (1 / 2 : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, mpMatrix_apply, x]
      rw [← Finset.sum_subset (Finset.subset_univ S6) fun C _ hC ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hC), mul_zero]]
      refine Finset.sum_congr rfl fun C hC ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hC h)]
    rw [hsum]
    have hEq : S6 = ([c01, c12, c20, c34, c45, c53] : List _).toFinset := by ext C; simp [S6]
    rw [hEq, List.sum_toFinset _ hS6_nodup]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      cycleIncidence_apply, c01, c12, c20, c34, c45, c53, ruTwoCycle,
      ElementaryCycle.nodes_twoCycle]
    fin_cases i <;> norm_num
  have hx_obj : (fun _ ↦ (1 : ℝ)) ⬝ᵥ x = 3 := by
    simp only [dotProduct, one_mul, x]
    rw [← Finset.sum_subset (Finset.subset_univ S6) fun C _ hC ↦
      ite_eq_right_iff.mpr (fun h ↦ absurd h hC)]
    have hconst : ∑ C ∈ S6, (if C ∈ S6 then (1 / 2 : ℝ) else 0) = ∑ _C ∈ S6, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun C hC ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hC h)
    rw [hconst, Finset.sum_const, hS6_card, nsmul_eq_mul]; norm_num
  have hpi_feas : LinearProgramming.IsDualFeasible
      (mpMatrix (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit) (fun _ ↦ 1) π := by
    rw [isDualFeasible_mpMatrix_iff]
    intro C
    have hle : (C.1.nodes.card : ℝ) ≤ 2 := by exact_mod_cast ru_feasible_card_le_two C
    simp only [Finset.sum_const, nsmul_eq_mul, π]; linarith
  have hpi_obj : (fun _ : Fin 6 ↦ (1 : ℝ)) ⬝ᵥ π = 3 := by
    simp only [dotProduct, Fin.sum_univ_six, π]; norm_num
  have hcs := (LinearProgramming.complementary_slackness_iff hx_feas hpi_feas).mp
    (hx_obj.trans hpi_obj.symm)
  have hfour_le : ∀ P : Finset (FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit),
      IsCyclePartition P → 4 ≤ P.card := by
    intro P hP
    let PA := P.filter fun C ↦ ∃ i ∈ C.1.nodes, i.1 < 3
    let PB := P.filter fun C ↦ ∃ i ∈ C.1.nodes, ¬ i.1 < 3
    have hdisj : Disjoint PA PB := by
      rw [Finset.disjoint_left]
      intro C hCA hCB
      obtain ⟨_, i, hi, hilt⟩ := Finset.mem_filter.mp hCA
      obtain ⟨_, j, hj, hjge⟩ := Finset.mem_filter.mp hCB
      exact hjge ((ru_feasible_same_side C hi hj).mp hilt)
    have hcovA : ({0, 1, 2} : Finset (Fin 6)) ⊆ PA.biUnion (fun C ↦ C.1.nodes) := by
      intro i hi
      obtain ⟨C, ⟨hCP, hiC⟩, _⟩ := isCyclePartition_iff_existsUnique.mp hP i
      have hilt : i.1 < 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> decide
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCP, i, hiC, hilt⟩, hiC⟩
    have hcovB : ({3, 4, 5} : Finset (Fin 6)) ⊆ PB.biUnion (fun C ↦ C.1.nodes) := by
      intro i hi
      obtain ⟨C, ⟨hCP, hiC⟩, _⟩ := isCyclePartition_iff_existsUnique.mp hP i
      have hige : ¬ i.1 < 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> decide
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCP, i, hiC, hige⟩, hiC⟩
    have h3A : 3 ≤ 2 * PA.card := calc
      3 = ({0, 1, 2} : Finset (Fin 6)).card := by decide
      _ ≤ (PA.biUnion (fun C ↦ C.1.nodes)).card := Finset.card_le_card hcovA
      _ ≤ ∑ C ∈ PA, C.1.nodes.card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ PA, 2 := Finset.sum_le_sum fun C _ ↦ ru_feasible_card_le_two C
      _ = 2 * PA.card := by simp [mul_comm]
    have h3B : 3 ≤ 2 * PB.card := calc
      3 = ({3, 4, 5} : Finset (Fin 6)).card := by decide
      _ ≤ (PB.biUnion (fun C ↦ C.1.nodes)).card := Finset.card_le_card hcovB
      _ ≤ ∑ C ∈ PB, C.1.nodes.card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ PB, 2 := Finset.sum_le_sum fun C _ ↦ ru_feasible_card_le_two C
      _ = 2 * PB.card := by simp [mul_comm]
    have hunion : PA ∪ PB ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ P) (Finset.filter_subset _ P)
    have hcard_le : PA.card + PB.card ≤ P.card := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hunion
    omega
  let s2 := FeasibleCycle.singleton (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit 2
    (by norm_num [ruCrit])
  let s5 := FeasibleCycle.singleton (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit 5
    (by norm_num [ruCrit])
  have hc01 : c01.1.nodes = {0, 1} := by simp [c01, ruTwoCycle]
  have hs2 : s2.1.nodes = {2} := by
    rw [show s2.1 = ElementaryCycle.singleton (⊤ : SimpleGraph (Fin 6)) 2 from
      FeasibleCycle.singleton_val _ _ _ _ _, ElementaryCycle.nodes_singleton]
  have hc34 : c34.1.nodes = {3, 4} := by simp [c34, ruTwoCycle]
  have hs5 : s5.1.nodes = {5} := by
    rw [show s5.1 = ElementaryCycle.singleton (⊤ : SimpleGraph (Fin 6)) 5 from
      FeasibleCycle.singleton_val _ _ _ _ _, ElementaryCycle.nodes_singleton]
  let Pstar : Finset (FeasibleCycle (⊤ : SimpleGraph (Fin 6)) ruTime ruCrit) :=
    {c01, s2, c34, s5}
  have hPstar_nodup : ([c01, s2, c34, s5] : List _).Nodup := by
    have hmap : (([c01, s2, c34, s5] : List _).map (fun C ↦ C.1.nodes)).Nodup := by
      simp only [List.map_cons, List.map_nil, hc01, hs2, hc34, hs5]
      decide
    exact List.Nodup.of_map _ hmap
  have hPstar_card : Pstar.card = 4 := by
    have hEq : Pstar = ([c01, s2, c34, s5] : List _).toFinset := by ext C; simp [Pstar]
    rw [hEq, List.toFinset_card_of_nodup hPstar_nodup]; rfl
  have hPstar : IsCyclePartition Pstar := by
    rw [isCyclePartition_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Pstar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hab | simp [Function.onFun, hc01, hs2, hc34, hs5]
    · ext i
      fin_cases i <;> simp [Pstar, hc01, hs2, hc34, hs5]
  refine ⟨⊤, ruTime, ruCrit, x, π, Pstar, ruTime_symm, ruTime_nonneg, ruTime_triangle,
    fun _ ↦ by norm_num [ruCrit],
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hx_feas hpi_feas hcs,
    LinearProgramming.isDualOptimal_of_complementary_slackness hx_feas hpi_feas hcs,
    hx_obj, by rw [hx_obj]; norm_num, hfour_le, hPstar, hPstar_card, ?_⟩
  rw [hx_obj, hPstar_card]; norm_num

end RoundUpCounterexample

end Papers.arxiv_2607_15837
