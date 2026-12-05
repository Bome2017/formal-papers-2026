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

public import Papers.arxiv_2608_17876.BranchAndCutConvergence
public import Papers.arxiv_2608_17876.Heuristic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\Gamma$-Robust Knapsack Interdiction and Monotone Cuts (Sections 2 & 4)

Formalization of the $\Gamma$-robust knapsack interdiction model (`Section 4`) and monotone
interdiction cuts (`Section 2`, lines 235–238;
`Beck et al. 2023b`, `Beck 2024 §3.3`, `Fischetti et al. 2019`) of Yasmine Beck,
*Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems* (`arXiv:2608.17876`):

1. **General $\Gamma$-robust knapsack interdiction**: `knapsackConstraintMatrix`,
   `knapsackConstraintRhs`, `knapsackInterdictionSet`, `knapsackInterdictionProblem`, and
   verification of `Assumption 1` (`HasBinaryLowerDomain`, `HasNonemptyLowerLevel`,
   `HasCompactJointFeasible`, `HasBoundedIntLowerLinking`) and rational compactness.
2. **Monotone interdiction cuts**: antitonicity (`knapsackInterdictionSet_antitone`,
   `robustLowerVal_knapsackInterdiction_antitone`), `monotoneInterdictionCut`,
   `interdictionResponseCut`, closedness, separation, global epigraph validity, and inclusion
   `interdictionResponseCut_subset_monotoneInterdictionCut`.
3. **3-item benchmark**: `knapsackInterdictionFin3`, `knapsackInterdictionFin3_benchmark`, and
   `knapsackInterdictionFin3_monotoneCut_witness`.

## Source correspondence

Corresponds to Section 2 lines 235–238 and Section 4 of
`exact-heuristic-gamma-robust-min-max.tex`. The empirical runtime
study across 560 random instances (`Table 1`, `Figure 1`) is omitted.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17876

@[expose] public section

open Optimization PaperLib.Optimization
open scoped Matrix

/-! ### 1. General $\Gamma$-robust knapsack interdiction problem -/

section GeneralKnapsackInterdiction

/-- Constraint matrix for `{x ∈ ℝ^0 × ℤ^n | 0 ≤ x ≤ 1 ∧ v ⬝ᵥ x ≤ Bu}` in `A *ᵥ x ≥ a` form. -/
def knapsackConstraintMatrix {R : Type*} [Ring R] {n : ℕ} (v : Fin n → R) :
    Matrix (Fin (2 * n + 1)) (Fin 0 ⊕ Fin n) R :=
  Matrix.of fun r k ↦ match k with
    | Sum.inl i => Fin.elim0 i
    | Sum.inr j => if r.1 < n then if r.1 = j.1 then 1 else 0
      else if r.1 < 2 * n then if r.1 - n = j.1 then -1 else 0 else -v j
lemma knapsackConstraintMatrix_def {R : Type*} [Ring R] {n : ℕ} (v : Fin n → R) :
    knapsackConstraintMatrix v = Matrix.of fun r k ↦ match k with
      | Sum.inl i => Fin.elim0 i
      | Sum.inr j => if r.1 < n then if r.1 = j.1 then 1 else 0
        else if r.1 < 2 * n then if r.1 - n = j.1 then -1 else 0 else -v j := rfl

/-- Right-hand side vector for `knapsackConstraintMatrix v *ᵥ x ≥ knapsackConstraintRhs n Bu`. -/
def knapsackConstraintRhs {R : Type*} [Ring R] (n : ℕ) (Bu : R) : Fin (2 * n + 1) → R :=
  fun r ↦ if r.1 < n then 0 else if r.1 < 2 * n then -1 else -Bu
lemma knapsackConstraintRhs_def {R : Type*} [Ring R] (n : ℕ) (Bu : R) :
    knapsackConstraintRhs n Bu = fun r ↦ if r.1 < n then 0 else if r.1 < 2 * n then -1 else -Bu :=
  rfl

/-- Lower-level knapsack interdiction set `{y ∈ {0, 1}^n | w ⬝ᵥ y ≤ Bl ∧ ∀ i, y i ≤ 1 - x_i}`.
-/
def knapsackInterdictionSet {n : ℕ} (w : Fin n → ℝ) (Bl : ℝ)
    (x : (Fin 0 ⊕ Fin n) → ℝ) : Set (Fin n → ℝ) :=
  {y | IsBinaryVec y ∧ w ⬝ᵥ y ≤ Bl ∧ ∀ i : Fin n, y i ≤ 1 - x (Sum.inr i)}
lemma knapsackInterdictionSet_def {n : ℕ} (w : Fin n → ℝ) (Bl : ℝ) (x : (Fin 0 ⊕ Fin n) → ℝ) :
    knapsackInterdictionSet w Bl x =
      {y | IsBinaryVec y ∧ w ⬝ᵥ y ≤ Bl ∧ ∀ i : Fin n, y i ≤ 1 - x (Sum.inr i)} := rfl
@[simp, grind =]
lemma mem_knapsackInterdictionSet_iff {n : ℕ} {w : Fin n → ℝ} {Bl : ℝ}
    {x : (Fin 0 ⊕ Fin n) → ℝ} {y : Fin n → ℝ} :
    y ∈ knapsackInterdictionSet w Bl x ↔
      IsBinaryVec y ∧ w ⬝ᵥ y ≤ Bl ∧ ∀ i : Fin n, y i ≤ 1 - x (Sum.inr i) := Iff.rfl

/-- Constructor for the `n`-item $\Gamma$-robust knapsack interdiction problem. -/
def knapsackInterdictionProblem {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    GammaRobustMinMaxProblem 0 n n (2 * n + 1) where
  c := 0; f := f; Δf := Δf; A := knapsackConstraintMatrix v
  a := knapsackConstraintRhs n Bu; Y := knapsackInterdictionSet w Bl
lemma knapsackInterdictionProblem_def {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    knapsackInterdictionProblem v Bu w Bl f Δf =
      { c := 0, f := f, Δf := Δf, A := knapsackConstraintMatrix v,
        a := knapsackConstraintRhs n Bu, Y := knapsackInterdictionSet w Bl } := rfl

private lemma knapsackConstraintMatrix_mulVec_lt {n : ℕ} (v : Fin n → ℝ)
    (x : (Fin 0 ⊕ Fin n) → ℝ) {r : Fin (2 * n + 1)} (hr : r.1 < n) :
    (knapsackConstraintMatrix v *ᵥ x) r = x (Sum.inr ⟨r.1, hr⟩) := by
  simp only [knapsackConstraintMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add, Matrix.of_apply, hr, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨r.1, hr⟩]
  · simp
  · intro j _ hj; simp [show r.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma knapsackConstraintMatrix_mulVec_mid {n : ℕ} (v : Fin n → ℝ)
    (x : (Fin 0 ⊕ Fin n) → ℝ) {r : Fin (2 * n + 1)} (hlo : ¬ r.1 < n) (hhi : r.1 < 2 * n) :
    (knapsackConstraintMatrix v *ᵥ x) r = -x (Sum.inr ⟨r.1 - n, by omega⟩) := by
  simp only [knapsackConstraintMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add, Matrix.of_apply, hlo, ↓reduceIte, hhi]
  rw [Finset.sum_eq_single ⟨r.1 - n, by omega⟩]
  · simp
  · intro j _ hj; simp [show r.1 - n ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma knapsackConstraintMatrix_mulVec_last {n : ℕ} (v : Fin n → ℝ)
    (x : (Fin 0 ⊕ Fin n) → ℝ) :
    (knapsackConstraintMatrix v *ᵥ x) ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ =
      -(v ⬝ᵥ fun j ↦ x (Sum.inr j)) := by
  have h1 : ¬ (2 * n : ℕ) < n := by omega
  have h2 : ¬ (2 * n : ℕ) < 2 * n := lt_irrefl _
  simp only [knapsackConstraintMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add, Matrix.of_apply, h1, ↓reduceIte, h2,
    neg_mul, Finset.sum_neg_distrib]

/-- Characterization of `\bar{X}`: `[0, 1]^n ∩ {x | v ⬝ᵥ x ≤ Bu}`. -/
theorem mem_contFeasUpper_knapsackInterdiction_iff {n : ℕ} {v : Fin n → ℝ} {Bu : ℝ}
    {w : Fin n → ℝ} {Bl : ℝ} {f Δf : Fin n → ℝ} {x : (Fin 0 ⊕ Fin n) → ℝ} :
    x ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).contFeasUpper ↔
      (∀ j : Fin n, 0 ≤ x (Sum.inr j) ∧ x (Sum.inr j) ≤ 1) ∧
        v ⬝ᵥ (fun j ↦ x (Sum.inr j)) ≤ Bu := by
  rw [GammaRobustMinMaxProblem.mem_contFeasUpper_iff]; simp only [knapsackInterdictionProblem_def]
  constructor
  · intro hA; refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_⟩
    · have hr : (⟨j.1, by omega⟩ : Fin (2 * n + 1)).1 < n := j.2
      have h := hA ⟨j.1, by omega⟩
      rw [knapsackConstraintMatrix_mulVec_lt v x hr] at h; simpa [knapsackConstraintRhs, hr] using h
    · have hlo : ¬ (⟨n + j.1, by omega⟩ : Fin (2 * n + 1)).1 < n := by dsimp; omega
      have hhi : (⟨n + j.1, by omega⟩ : Fin (2 * n + 1)).1 < 2 * n := by dsimp; omega
      have h := hA ⟨n + j.1, by omega⟩
      rw [knapsackConstraintMatrix_mulVec_mid v x hlo hhi,
        show (⟨n + j.1 - n, by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega)] at h
      simp only [knapsackConstraintRhs, hlo, ↓reduceIte, hhi] at h; linarith
    · have h := hA ⟨2 * n, Nat.lt_succ_self (2 * n)⟩
      have h1 : ¬ (2 * n : ℕ) < n := by omega
      rw [knapsackConstraintMatrix_mulVec_last v x] at h
      simp only [knapsackConstraintRhs, h1, ↓reduceIte, lt_self_iff_false] at h; linarith
  · rintro ⟨hbox, hbu⟩ r
    by_cases hr1 : r.1 < n
    · rw [knapsackConstraintMatrix_mulVec_lt v x hr1]
      simp only [knapsackConstraintRhs, hr1, ↓reduceIte]; exact (hbox ⟨r.1, hr1⟩).1
    · by_cases hr2 : r.1 < 2 * n
      · rw [knapsackConstraintMatrix_mulVec_mid v x hr1 hr2]
        simp only [knapsackConstraintRhs, hr1, ↓reduceIte, hr2]; linarith [(hbox ⟨r.1 -
          n, by omega⟩).2]
      · have hr_eq : r = ⟨2 * n, Nat.lt_succ_self (2 * n)⟩ := Fin.ext (by dsimp; omega)
        subst hr_eq; rw [knapsackConstraintMatrix_mulVec_last v x]
        simp only [knapsackConstraintRhs, hr1, ↓reduceIte, lt_self_iff_false]; linarith

private lemma isBinary_of_bounds_int {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hz : ∃ z : ℤ, (z : ℝ) = r) : IsBinary r := by
  obtain ⟨z, rfl⟩ := hz
  have hz0 : (0 : ℤ) ≤ z := (Int.cast_le (R := ℝ)).mp (by rw [Int.cast_zero]; exact h0)
  have hz1 : z ≤ 1 := (Int.cast_le (R := ℝ)).mp (by rw [Int.cast_one]; exact h1)
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;>
    [rw [Int.cast_zero]; rw [Int.cast_one]] <;> [exact isBinary_zero; exact isBinary_one]

/-- Characterization of `feasUpper`: `{x ∈ {0, 1}^n | v ⬝ᵥ x ≤ Bu}`. -/
theorem mem_feasUpper_knapsackInterdiction_iff {n : ℕ} {v : Fin n → ℝ} {Bu : ℝ}
    {w : Fin n → ℝ} {Bl : ℝ} {f Δf : Fin n → ℝ} {x : (Fin 0 ⊕ Fin n) → ℝ} :
    x ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).feasUpper ↔
      IsBinaryVec (fun j ↦ x (Sum.inr j)) ∧ v ⬝ᵥ (fun j ↦ x (Sum.inr j)) ≤ Bu := by
  rw [GammaRobustMinMaxProblem.mem_feasUpper_iff,
    ← GammaRobustMinMaxProblem.mem_contFeasUpper_iff, mem_contFeasUpper_knapsackInterdiction_iff]
  constructor
  · rintro ⟨⟨hbox, hbu⟩, hz⟩; exact ⟨fun j ↦ isBinary_of_bounds_int (hbox j).1 (hbox j).2 (hz j),
    hbu⟩
  · rintro ⟨hbin, hbu⟩
    refine ⟨⟨fun j ↦ (hbin j).mem_Icc, hbu⟩, fun j ↦ ?_⟩
    rcases hbin j with hj | hj <;> [exact ⟨0, by simp [hj]⟩; exact ⟨1, by simp [hj]⟩]

/-- Every `knapsackInterdictionProblem` has binary lower-level variables. -/
theorem hasBinaryLowerDomain_knapsackInterdiction {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).HasBinaryLowerDomain := by
  rw [GammaRobustMinMaxProblem.hasBinaryLowerDomain_iff]; exact fun _ _ hy ↦ hy.1

/-- Nonnegative deviations characterization for `knapsackInterdictionProblem`. -/
theorem hasNonnegDev_knapsackInterdiction_iff {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).HasNonnegDev ↔ ∀ i : Fin n, 0 ≤ Δf i := by
  rw [GammaRobustMinMaxProblem.hasNonnegDev_iff]; rfl

/-- Nonincreasing nonnegative deviations characterization for `knapsackInterdictionProblem`. -/
theorem isNonincreasingDev_knapsackInterdiction_iff {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    IsNonincreasingDev (knapsackInterdictionProblem v Bu w Bl f Δf).Δf ↔
      Antitone Δf ∧ ∀ i : Fin n, 0 ≤ Δf i := by
  rw [isNonincreasingDev_iff]; rfl

/-- Lower-level feasibility `HasNonemptyLowerLevel` holds whenever `0 ≤ Bl` (`y = 0 ∈ Y(x)`). -/
theorem hasNonemptyLowerLevel_knapsackInterdiction {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) {Bl : ℝ} (hBl : 0 ≤ Bl) (f Δf : Fin n → ℝ) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).HasNonemptyLowerLevel := by
  rw [GammaRobustMinMaxProblem.hasNonemptyLowerLevel_iff]; intro x hx
  have hbin := ((mem_feasUpper_knapsackInterdiction_iff).mp hx).1
  exact ⟨0, isBinaryVec_zero, by simpa [dotProduct] using hBl,
    fun i ↦ sub_nonneg.mpr (hbin i).le_one⟩

/-- For every `knapsackInterdictionProblem`, `feasUpper` is finite. -/
theorem finite_feasUpper_knapsackInterdiction {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).feasUpper.Finite := by
  let S : Set ((Fin 0 ⊕ Fin n) → ℝ) :=
    {x | ∀ k : Fin 0 ⊕ Fin n, x k ∈ match k with
      | Sum.inl _ => ({0} : Set ℝ) | Sum.inr _ => ({0, 1} : Set ℝ)}
  have hS_fin : S.Finite := Set.Finite.pi' fun k ↦ by
    rcases k with i | _
    · exact i.elim0
    · exact (Set.finite_singleton (1 : ℝ)).insert 0
  refine hS_fin.subset fun x hx k ↦ ?_; rcases k with i | j
  · exact i.elim0
  · exact (isBinary_iff _).mp (((mem_feasUpper_knapsackInterdiction_iff).mp hx).1 j)

/-- Joint feasibility `HasCompactJointFeasible` holds whenever `0 ≤ Bu` and `0 ≤ Bl`. -/
theorem hasCompactJointFeasible_knapsackInterdiction {n : ℕ} (v : Fin n → ℝ) {Bu : ℝ}
    (hBu : 0 ≤ Bu) (w : Fin n → ℝ) {Bl : ℝ} (hBl : 0 ≤ Bl) (f Δf : Fin n → ℝ) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).HasCompactJointFeasible := by
  let P := knapsackInterdictionProblem v Bu w Bl f Δf
  have hY_fin : {y : Fin n → ℝ | IsBinaryVec y}.Finite :=
    Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0
  have hjoint_sub : P.jointFeasibleSet ⊆ P.feasUpper ×ˢ {y : Fin n → ℝ | IsBinaryVec y} :=
    fun ⟨x, y⟩ hxy ↦ ⟨((P.mem_jointFeasibleSet_iff).mp hxy).1,
      (GammaRobustMinMaxProblem.hasBinaryLowerDomain_iff P).mp
        (hasBinaryLowerDomain_knapsackInterdiction v Bu w Bl f Δf) x y
        ((P.mem_jointFeasibleSet_iff).mp hxy).2⟩
  exact (P.hasCompactJointFeasible_iff).mpr
    ⟨⟨(0, 0), (P.mem_jointFeasibleSet_iff).mpr
      ⟨(mem_feasUpper_knapsackInterdiction_iff).mpr ⟨isBinaryVec_zero, by simpa using hBu⟩,
        ⟨isBinaryVec_zero, by simpa using hBl, fun _ ↦ by norm_num⟩⟩⟩,
      (((finite_feasUpper_knapsackInterdiction v Bu w Bl f Δf).prod hY_fin).subset
        hjoint_sub).isCompact⟩

/-- `HasBoundedIntLowerLinking (intCoordSet 0 n)` holds unconditionally for
`knapsackInterdictionProblem`. -/
theorem hasBoundedIntLowerLinking_knapsackInterdiction {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).HasBoundedIntLowerLinking (intCoordSet 0 n) :=
  (knapsackInterdictionProblem v Bu w Bl f Δf).hasBoundedIntLowerLinking_of_compact_intCoords
    Set.Subset.rfl
    ((dependsOnlyOn_iff _ _).mpr fun x x' ha ↦ by
      change knapsackInterdictionSet w Bl x = knapsackInterdictionSet w Bl x'
      ext y; simp only [mem_knapsackInterdictionSet_iff]
      refine and_congr_right' (and_congr_right' (forall_congr' fun i ↦ ?_))
      rw [ha (Sum.inr i) (inr_mem_intCoordSet 0 n i)])
    (finite_feasUpper_knapsackInterdiction v Bu w Bl f Δf).isCompact

/-- Rational constraint presentation `(P.A, P.a)` when `v` and `Bu` are casts of rationals. -/
theorem knapsackInterdiction_rat_eq {n : ℕ} {v_rat : Fin n → ℚ} {Bu_rat : ℚ}
    {v : Fin n → ℝ} {Bu : ℝ} (hv : v = fun i ↦ (v_rat i : ℝ)) (hBu : Bu = (Bu_rat : ℝ))
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).A =
        (knapsackConstraintMatrix v_rat).map (Rat.cast : ℚ → ℝ) ∧
      (knapsackInterdictionProblem v Bu w Bl f Δf).a =
        fun r ↦ (knapsackConstraintRhs (R := ℚ) n Bu_rat r : ℝ) := by
  constructor
  · ext r k; rcases k with i | j; · exact i.elim0
    · simp only [knapsackInterdictionProblem_def, knapsackConstraintMatrix, Matrix.map_apply,
        Matrix.of_apply]; split_ifs <;> simp [hv]
  · ext r; simp only [knapsackInterdictionProblem_def, knapsackConstraintRhs]
    split_ifs <;> simp [hBu]

/-- Compactness of `\bar{X}` under rational `(v_rat, Bu_rat)` and `0 ≤ Bu`, `0 ≤ Bl`. -/
theorem isCompact_contFeasUpper_knapsackInterdiction_of_rat {n : ℕ}
    {v_rat : Fin n → ℚ} {Bu_rat : ℚ} {v : Fin n → ℝ} {Bu : ℝ}
    (hv : v = fun i ↦ (v_rat i : ℝ)) (hBu_eq : Bu = (Bu_rat : ℝ))
    (hBu : 0 ≤ Bu) (w : Fin n → ℝ) {Bl : ℝ} (hBl : 0 ≤ Bl) (f Δf : Fin n → ℝ) :
    IsCompact (knapsackInterdictionProblem v Bu w Bl f Δf).contFeasUpper :=
  (knapsackInterdictionProblem v Bu w Bl f Δf).isCompact_contFeasUpper_of_rat
    (A_rat := knapsackConstraintMatrix v_rat) (a_rat := knapsackConstraintRhs (R := ℚ) n Bu_rat)
    (knapsackInterdiction_rat_eq hv hBu_eq w Bl f Δf).1
    (knapsackInterdiction_rat_eq hv hBu_eq w Bl f Δf).2
    (hasNonemptyLowerLevel_knapsackInterdiction v Bu w hBl f Δf)
    (hasCompactJointFeasible_knapsackInterdiction v hBu w hBl f Δf)

end GeneralKnapsackInterdiction

/-! ### 2. Monotone interdiction cuts (Section 2 lines 235–238) -/

section MonotoneInterdictionCuts

/-- Antitonicity of `knapsackInterdictionSet w Bl` with respect to leader interdiction `x`. -/
theorem knapsackInterdictionSet_antitone {n : ℕ} (w : Fin n → ℝ) (Bl : ℝ)
    {x x' : (Fin 0 ⊕ Fin n) → ℝ} (hle : ∀ i : Fin n, x (Sum.inr i) ≤ x' (Sum.inr i)) :
    knapsackInterdictionSet w Bl x' ⊆ knapsackInterdictionSet w Bl x := by
  rintro y ⟨hy, hw, hi⟩; exact ⟨hy, hw, fun i ↦ (hi i).trans (sub_le_sub_left (hle i) 1)⟩

/-- Antitonicity of `\Phi_{\mathrm{rob}}` for knapsack interdiction whenever `Y(x')` is nonempty.
-/
theorem robustLowerVal_knapsackInterdiction_antitone {n : ℕ} (v : Fin n → ℝ) (Bu : ℝ)
    (w : Fin n → ℝ) (Bl : ℝ) (f Δf : Fin n → ℝ) (Γ : ℕ)
    {x x' : (Fin 0 ⊕ Fin n) → ℝ} (hle : ∀ i : Fin n, x (Sum.inr i) ≤ x' (Sum.inr i))
    (hne : (knapsackInterdictionSet w Bl x').Nonempty) :
    (knapsackInterdictionProblem v Bu w Bl f Δf).robustLowerVal Γ x' ≤
      (knapsackInterdictionProblem v Bu w Bl f Δf).robustLowerVal Γ x := by
  let P := knapsackInterdictionProblem v Bu w Bl f Δf
  have hbdd : BddAbove (robustLowerObj P.f P.Δf Γ '' P.Y x) :=
    ((P.finite_lower_of_hasBinaryLowerDomain
      (hasBinaryLowerDomain_knapsackInterdiction v Bu w Bl f Δf) x).image _).bddAbove
  rw [P.robustLowerVal_def Γ x', P.robustLowerVal_def Γ x]
  exact csSup_le_csSup hbdd (hne.image _)
    (Set.image_mono (knapsackInterdictionSet_antitone w Bl hle))

private lemma cut_rhs_le_of_exists_nonzero {n : ℕ} {S : Finset (Fin n)}
    {x : (Fin 0 ⊕ Fin n) → ℝ} {valHat ηMinus : ℝ}
    (hxbin : IsBinaryVec (fun i ↦ x (Sum.inr i))) (hex : ∃ i ∈ S, x (Sum.inr i) ≠ 0) :
    valHat - max (valHat - ηMinus) 0 * ∑ i ∈ S, x (Sum.inr i) ≤ ηMinus := by
  obtain ⟨i₀, hi₀, hne0⟩ := hex
  have hi₀_one : x (Sum.inr i₀) = 1 := ((isBinary_iff _).mp (hxbin i₀)).resolve_left hne0
  have hsum_ge : 1 ≤ ∑ i ∈ S, x (Sum.inr i) := by
    simpa [hi₀_one] using Finset.single_le_sum (fun i _ ↦ (hxbin i).nonneg) hi₀
  have hmul : max (valHat - ηMinus) 0 ≤ max (valHat - ηMinus) 0 * ∑ i ∈ S, x (Sum.inr i) := by
    simpa using mul_le_mul_of_nonneg_left hsum_ge (le_max_right (valHat - ηMinus) 0)
  linarith [le_max_left (valHat - ηMinus) 0]

/-- Superadditive monotone interdiction cut generated at `xHat`. -/
noncomputable def monotoneInterdictionCut {n : ℕ} (xHat : (Fin 0 ⊕ Fin n) → ℝ)
    (valHat ηMinus : ℝ) : Set (((Fin 0 ⊕ Fin n) → ℝ) × ℝ) :=
  {p | valHat - max (valHat - ηMinus) 0 *
    ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ xHat (Sum.inr i) = 0) (Classical.decPred _) Finset.univ,
      p.1 (Sum.inr i) ≤ p.2}
lemma monotoneInterdictionCut_def {n : ℕ} (xHat : (Fin 0 ⊕ Fin n) → ℝ) (valHat ηMinus : ℝ) :
    monotoneInterdictionCut xHat valHat ηMinus =
      {p | valHat - max (valHat - ηMinus) 0 *
        ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ xHat (Sum.inr i) = 0) (Classical.decPred _)
          Finset.univ, p.1 (Sum.inr i) ≤ p.2} := rfl
@[simp, grind =]
lemma mem_monotoneInterdictionCut_iff {n : ℕ} {xHat : (Fin 0 ⊕ Fin n) → ℝ}
    {valHat ηMinus : ℝ} {p : ((Fin 0 ⊕ Fin n) → ℝ) × ℝ} :
    p ∈ monotoneInterdictionCut xHat valHat ηMinus ↔
      valHat - max (valHat - ηMinus) 0 *
        ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ xHat (Sum.inr i) = 0) (Classical.decPred _)
          Finset.univ, p.1 (Sum.inr i) ≤ p.2 := Iff.rfl

/-- Every `monotoneInterdictionCut` half-space is closed. -/
theorem isClosed_monotoneInterdictionCut {n : ℕ} (xHat : (Fin 0 ⊕ Fin n) → ℝ)
    (valHat ηMinus : ℝ) : IsClosed (monotoneInterdictionCut xHat valHat ηMinus) :=
  isClosed_le (continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_apply (Sum.inr i)).comp continuous_fst))) continuous_snd

/-- Whenever `x_i = 0` on `{i | xHat_i = 0}` and `η < valHat`, `(x, η)` is separated. -/
theorem notMem_monotoneInterdictionCut {n : ℕ} {xHat x : (Fin 0 ⊕ Fin n) → ℝ}
    {valHat ηMinus η : ℝ} (hzero : ∀ i : Fin n, xHat (Sum.inr i) = 0 → x (Sum.inr i) = 0)
    (hlt : η < valHat) : (x, η) ∉ monotoneInterdictionCut xHat valHat ηMinus := by
  rw [mem_monotoneInterdictionCut_iff]
  have hsum : (∑ i ∈ @Finset.filter (Fin n) (fun i ↦ xHat (Sum.inr i) = 0)
      (Classical.decPred _) Finset.univ, x (Sum.inr i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
  rw [hsum, mul_zero, sub_zero]; exact not_le_of_gt hlt

/-- Global epigraph validity of `monotoneInterdictionCut`. -/
theorem mem_monotoneInterdictionCut_of_epiFeasible {n : ℕ} {v : Fin n → ℝ} {Bu : ℝ}
    {w : Fin n → ℝ} {Bl : ℝ} {f Δf : Fin n → ℝ} {Γ : ℕ} {ηMinus : ℝ}
    (hη : ∀ x ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).feasUpper,
      ηMinus ≤ (knapsackInterdictionProblem v Bu w Bl f Δf).robustLowerVal Γ x)
    {xHat : (Fin 0 ⊕ Fin n) → ℝ}
    (hxHat : xHat ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).feasUpper)
    (hne : (knapsackInterdictionSet w Bl xHat).Nonempty)
    {valHat : ℝ}
    (hval : valHat ≤ (knapsackInterdictionProblem v Bu w Bl f Δf).robustLowerVal Γ xHat)
    {p : ((Fin 0 ⊕ Fin n) → ℝ) × ℝ}
    (hp : p ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).epiFeasibleSet Γ) :
    p ∈ monotoneInterdictionCut xHat valHat ηMinus := by
  rcases p with ⟨x, η⟩
  obtain ⟨hx, hrob⟩ := (GammaRobustMinMaxProblem.mem_epiFeasibleSet_iff _).mp hp
  have hxbin := ((mem_feasUpper_knapsackInterdiction_iff).mp hx).1
  have hxHatbin := ((mem_feasUpper_knapsackInterdiction_iff).mp hxHat).1
  rw [mem_monotoneInterdictionCut_iff]
  let S := @Finset.filter (Fin n) (fun i ↦ xHat (Sum.inr i) = 0) (Classical.decPred _) Finset.univ
  by_cases hall : ∀ i ∈ S, x (Sum.inr i) = 0
  · have hsum : ∑ i ∈ S, x (Sum.inr i) = 0 := Finset.sum_eq_zero hall
    have hle : ∀ i : Fin n, x (Sum.inr i) ≤ xHat (Sum.inr i) := fun i ↦ by
      rcases (isBinary_iff _).mp (hxHatbin i) with h0 | h1
      · change xHat (Sum.inr i) = 0 at h0
        rw [h0, hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)]
      · change xHat (Sum.inr i) = 1 at h1; rw [h1]; exact (hxbin i).le_one
    rw [hsum, mul_zero, sub_zero]
    exact hval.trans ((robustLowerVal_knapsackInterdiction_antitone v Bu w Bl f Δf Γ hle hne).trans
      hrob)
  · push Not at hall
    exact (cut_rhs_le_of_exists_nonzero hxbin hall).trans ((hη x hx).trans hrob)

/-- Response-based interdiction cut generated from `yHat ∈ P.Y xHat`. -/
noncomputable def interdictionResponseCut {n : ℕ} (yHat : Fin n → ℝ) (valHat ηMinus : ℝ) :
    Set (((Fin 0 ⊕ Fin n) → ℝ) × ℝ) :=
  {p | valHat - max (valHat - ηMinus) 0 *
    ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ yHat i = 1) (Classical.decPred _) Finset.univ,
      p.1 (Sum.inr i) ≤ p.2}
lemma interdictionResponseCut_def {n : ℕ} (yHat : Fin n → ℝ) (valHat ηMinus : ℝ) :
    interdictionResponseCut yHat valHat ηMinus =
      {p | valHat - max (valHat - ηMinus) 0 *
        ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ yHat i = 1) (Classical.decPred _) Finset.univ,
          p.1 (Sum.inr i) ≤ p.2} := rfl
@[simp, grind =]
lemma mem_interdictionResponseCut_iff {n : ℕ} {yHat : Fin n → ℝ} {valHat ηMinus : ℝ}
    {p : ((Fin 0 ⊕ Fin n) → ℝ) × ℝ} :
    p ∈ interdictionResponseCut yHat valHat ηMinus ↔
      valHat - max (valHat - ηMinus) 0 *
        ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ yHat i = 1) (Classical.decPred _) Finset.univ,
          p.1 (Sum.inr i) ≤ p.2 := Iff.rfl

/-- Every `interdictionResponseCut` half-space is closed. -/
theorem isClosed_interdictionResponseCut {n : ℕ} (yHat : Fin n → ℝ) (valHat ηMinus : ℝ) :
    IsClosed (interdictionResponseCut yHat valHat ηMinus) :=
  isClosed_le (continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    (continuous_apply (Sum.inr i)).comp continuous_fst))) continuous_snd

/-- Whenever `x_i = 0` for all `i` with `yHat_i = 1` and `η < valHat`, `(x, η)` is separated. -/
theorem notMem_interdictionResponseCut {n : ℕ} {yHat : Fin n → ℝ}
    {x : (Fin 0 ⊕ Fin n) → ℝ} {valHat ηMinus η : ℝ}
    (hzero : ∀ i : Fin n, yHat i = 1 → x (Sum.inr i) = 0) (hlt : η < valHat) :
    (x, η) ∉ interdictionResponseCut yHat valHat ηMinus := by
  rw [mem_interdictionResponseCut_iff]
  have hsum : (∑ i ∈ @Finset.filter (Fin n) (fun i ↦ yHat i = 1)
      (Classical.decPred _) Finset.univ, x (Sum.inr i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2
  rw [hsum, mul_zero, sub_zero]; exact not_le_of_gt hlt

/-- Global epigraph validity of `interdictionResponseCut`. -/
theorem mem_interdictionResponseCut_of_epiFeasible {n : ℕ} {v : Fin n → ℝ} {Bu : ℝ}
    {w : Fin n → ℝ} {Bl : ℝ} {f Δf : Fin n → ℝ} {Γ : ℕ} {ηMinus : ℝ}
    (hη : ∀ x ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).feasUpper,
      ηMinus ≤ (knapsackInterdictionProblem v Bu w Bl f Δf).robustLowerVal Γ x)
    {xHat : (Fin 0 ⊕ Fin n) → ℝ} {yHat : Fin n → ℝ}
    (hyHat : yHat ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).Y xHat)
    {valHat : ℝ} (hval : valHat ≤ robustLowerObj f Δf Γ yHat)
    {p : ((Fin 0 ⊕ Fin n) → ℝ) × ℝ}
    (hp : p ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).epiFeasibleSet Γ) :
    p ∈ interdictionResponseCut yHat valHat ηMinus := by
  rcases p with ⟨x, η⟩; let P := knapsackInterdictionProblem v Bu w Bl f Δf
  obtain ⟨hx, hrob⟩ := (GammaRobustMinMaxProblem.mem_epiFeasibleSet_iff P).mp hp
  have hxbin := ((mem_feasUpper_knapsackInterdiction_iff).mp hx).1
  rw [mem_interdictionResponseCut_iff]
  let S := @Finset.filter (Fin n) (fun i ↦ yHat i = 1) (Classical.decPred _) Finset.univ
  by_cases hall : ∀ i ∈ S, x (Sum.inr i) = 0
  · have hsum : ∑ i ∈ S, x (Sum.inr i) = 0 := Finset.sum_eq_zero hall
    have hyx : yHat ∈ P.Y x := by
      refine ⟨hyHat.1, hyHat.2.1, fun i ↦ ?_⟩
      rcases (isBinary_iff _).mp (hyHat.1 i) with hy0 | hy1
      · rw [hy0]; exact sub_nonneg.mpr (hxbin i).le_one
      · rw [hy1, hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hy1⟩), sub_zero]
    have hle := P.robustLowerObj_le_robustLowerVal
      (hasBinaryLowerDomain_knapsackInterdiction v Bu w Bl f Δf) (Γ := Γ) hyx
    rw [hsum, mul_zero, sub_zero]; exact hval.trans (hle.trans hrob)
  · push Not at hall
    exact (cut_rhs_le_of_exists_nonzero hxbin hall).trans ((hη x hx).trans hrob)

/-- Strength comparison: for `yHat ∈ P.Y xHat` with `xHat ∈ P.feasUpper` and `0 ≤ p.1`,
`interdictionResponseCut yHat` dominates `monotoneInterdictionCut xHat`. -/
theorem interdictionResponseCut_subset_monotoneInterdictionCut {n : ℕ} {v : Fin n → ℝ} {Bu : ℝ}
    {w : Fin n → ℝ} {Bl : ℝ} {f Δf : Fin n → ℝ} {xHat : (Fin 0 ⊕ Fin n) → ℝ}
    {yHat : Fin n → ℝ} {valHat ηMinus : ℝ}
    (hxHat : xHat ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).feasUpper)
    (hyHat : yHat ∈ (knapsackInterdictionProblem v Bu w Bl f Δf).Y xHat)
    {p : ((Fin 0 ⊕ Fin n) → ℝ) × ℝ} (hp_nonneg : ∀ i : Fin n, 0 ≤ p.1 (Sum.inr i))
    (hp : p ∈ interdictionResponseCut yHat valHat ηMinus) :
    p ∈ monotoneInterdictionCut xHat valHat ηMinus := by
  have hxHatbin := ((mem_feasUpper_knapsackInterdiction_iff).mp hxHat).1
  have hsub : @Finset.filter (Fin n) (fun i ↦ yHat i = 1) (Classical.decPred _) Finset.univ ⊆
      @Finset.filter (Fin n) (fun i ↦ xHat (Sum.inr i) = 0) (Classical.decPred _) Finset.univ :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      le_antisymm (by linarith [hyHat.2.2 i, (Finset.mem_filter.mp hi).2]) (hxHatbin i).nonneg⟩
  have hsum :
      (∑ i ∈ @Finset.filter (Fin n) (fun i ↦ yHat i = 1) (Classical.decPred _) Finset.univ,
        p.1 (Sum.inr i)) ≤
      ∑ i ∈ @Finset.filter (Fin n) (fun i ↦ xHat (Sum.inr i) = 0) (Classical.decPred _)
        Finset.univ, p.1 (Sum.inr i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hp_nonneg i
  have hmul := mul_le_mul_of_nonneg_left hsum (le_max_right (valHat - ηMinus) 0)
  rw [mem_interdictionResponseCut_iff] at hp; rw [mem_monotoneInterdictionCut_iff]; linarith

end MonotoneInterdictionCuts

/-! ### 3. Non-degenerate 3-item multi-response benchmark instance -/

section Fin3Benchmark

/-- Concrete 3-item multi-response $\Gamma$-robust knapsack interdiction benchmark:
`v = ![1, 1, 1]`, `Bu = 1`, `w = ![2, 2, 2]`, `Bl = 4`, `f = ![10, 7, 5]`, `Δf = ![5, 2, 1]`. -/
def knapsackInterdictionFin3 : GammaRobustMinMaxProblem 0 3 3 7 :=
  knapsackInterdictionProblem ![1, 1, 1] 1 ![2, 2, 2] 4 ![10, 7, 5] ![5, 2, 1]
lemma knapsackInterdictionFin3_def :
    knapsackInterdictionFin3 =
      knapsackInterdictionProblem ![1, 1, 1] 1 ![2, 2, 2] 4 ![10, 7, 5] ![5, 2, 1] := rfl

private def ki3x0 : (Fin 0 ⊕ Fin 3) → ℝ := Sum.elim Fin.elim0 ![0, 0, 0]
private def ki3e0 : (Fin 0 ⊕ Fin 3) → ℝ := Sum.elim Fin.elim0 ![1, 0, 0]
private def ki3e1 : (Fin 0 ⊕ Fin 3) → ℝ := Sum.elim Fin.elim0 ![0, 1, 0]
private def ki3e2 : (Fin 0 ⊕ Fin 3) → ℝ := Sum.elim Fin.elim0 ![0, 0, 1]

private lemma ki3_ext_eq {a b : (Fin 0 ⊕ Fin 3) → ℝ} (h0 : a (Sum.inr 0) = b (Sum.inr 0))
    (h1 : a (Sum.inr 1) = b (Sum.inr 1)) (h2 : a (Sum.inr 2) = b (Sum.inr 2)) : a = b := by
  ext k; rcases k with i | j
  · exact i.elim0
  · fin_cases j <;> assumption

private lemma ki3_feasUpper_eq :
    knapsackInterdictionFin3.feasUpper = {ki3x0, ki3e0, ki3e1, ki3e2} := by
  ext x; rw [knapsackInterdictionFin3, mem_feasUpper_knapsackInterdiction_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hbin, hbu⟩; norm_num [dotProduct, Fin.sum_univ_three] at hbu
    rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;> rcases hbin 2 with h2 | h2
    · exact Or.inl (ki3_ext_eq (by simp [ki3x0, h0]) (by simp [ki3x0, h1]) (by simp [ki3x0, h2]))
    · exact Or.inr (Or.inr (Or.inr
        (ki3_ext_eq (by simp [ki3e2, h0]) (by simp [ki3e2, h1]) (by simp [ki3e2, h2]))))
    · exact Or.inr (Or.inr (Or.inl
        (ki3_ext_eq (by simp [ki3e1, h0]) (by simp [ki3e1, h1]) (by simp [ki3e1, h2]))))
    · exfalso; linarith
    · exact Or.inr (Or.inl
        (ki3_ext_eq (by simp [ki3e0, h0]) (by simp [ki3e0, h1]) (by simp [ki3e0, h2])))
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨fun j ↦ ?_, ?_⟩ <;>
      first | (fin_cases j <;> simp [ki3x0, ki3e0, ki3e1, ki3e2, isBinary_iff])
            | simp [ki3x0, ki3e0, ki3e1, ki3e2, dotProduct, Fin.sum_univ_three]

private lemma ki3_leeKwonIndexSet_eq : leeKwonIndexSet 3 1 = {2, 4} := by
  ext ℓ; rw [mem_leeKwonIndexSet_iff, Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro (rfl | ⟨hlo, hhi, hodd⟩)
    · right; rfl
    · left; have h3 : ℓ ≠ 3 := fun h ↦ (by decide : ¬ Odd (3 - 1)) (h ▸ hodd); omega
  · rintro (rfl | rfl)
    · exact Or.inr ⟨le_rfl, by decide, by decide⟩
    · exact Or.inl rfl

private lemma ki3_subprobObj_two (y : Fin 3 → ℝ) :
    subprobObj knapsackInterdictionFin3.f knapsackInterdictionFin3.Δf 1 2 y =
      -2 + 7 * y 0 + 7 * y 1 + 5 * y 2 := by
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
  rw [subprobObj_eq_dotProduct_sub, hfilt, Finset.sum_pair (by decide),
    show devAt knapsackInterdictionFin3.Δf 2 = knapsackInterdictionFin3.Δf 1 from
      devAt_add_one_fin knapsackInterdictionFin3.Δf 1, dotProduct, Fin.sum_univ_three]
  simp [knapsackInterdictionFin3, knapsackInterdictionProblem]; ring

private lemma ki3_subprobObj_four (y : Fin 3 → ℝ) :
    subprobObj knapsackInterdictionFin3.f knapsackInterdictionFin3.Δf 1 4 y =
      5 * y 0 + 5 * y 1 + 4 * y 2 := by
  rw [subprobObj_nY_add_one, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [knapsackInterdictionFin3, knapsackInterdictionProblem]; ring

private lemma ki3_y_mem {x : (Fin 0 ⊕ Fin 3) → ℝ} {y : Fin 3 → ℝ}
    (hy : IsBinaryVec y) (hsum : y 0 + y 1 + y 2 ≤ 2)
    (hi : ∀ i : Fin 3, y i ≤ 1 - x (Sum.inr i)) : y ∈ knapsackInterdictionFin3.Y x :=
  ⟨hy, by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith, hi⟩

private lemma ki3_y_bounds {x : (Fin 0 ⊕ Fin 3) → ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ knapsackInterdictionFin3.Y x) :
    (0 ≤ y 0 ∧ y 0 ≤ 1) ∧ (0 ≤ y 1 ∧ y 1 ≤ 1) ∧ (0 ≤ y 2 ∧ y 2 ≤ 1) ∧
      y 0 + y 1 + y 2 ≤ 2 ∧ ∀ i : Fin 3, y i ≤ 1 - x (Sum.inr i) := by
  rcases hy with ⟨hbin, hw, hi⟩
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hw
  exact ⟨(hbin 0).mem_Icc, (hbin 1).mem_Icc, (hbin 2).mem_Icc, by linarith, hi⟩

private lemma ki3_subprobVal_eq_of_witness (hne : knapsackInterdictionFin3.HasNonemptyLowerLevel)
    (hbin : knapsackInterdictionFin3.HasBinaryLowerDomain) {ℓ : ℕ}
    {x : (Fin 0 ⊕ Fin 3) → ℝ} (hx : x ∈ knapsackInterdictionFin3.feasUpper)
    {yW : Fin 3 → ℝ} (hyW : yW ∈ knapsackInterdictionFin3.Y x) {v : ℝ}
    (hle : ∀ y ∈ knapsackInterdictionFin3.Y x,
      subprobObj knapsackInterdictionFin3.f knapsackInterdictionFin3.Δf 1 ℓ y ≤ v)
    (hge : v ≤ subprobObj knapsackInterdictionFin3.f knapsackInterdictionFin3.Δf 1 ℓ yW) :
    knapsackInterdictionFin3.subprobValFun 1 ℓ x = v :=
  le_antisymm (knapsackInterdictionFin3.subprobValFun_le_of_forall
      ((GammaRobustMinMaxProblem.hasNonemptyLowerLevel_iff _).mp hne x hx) hle)
    (hge.trans (knapsackInterdictionFin3.subprobObj_le_subprobValFun hbin hyW))

private lemma ki3_x0_mem : ki3x0 ∈ knapsackInterdictionFin3.feasUpper :=
    ki3_feasUpper_eq ▸ Set.mem_insert _ _
private lemma ki3_e0_mem : ki3e0 ∈ knapsackInterdictionFin3.feasUpper :=
  ki3_feasUpper_eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
private lemma ki3_e1_mem : ki3e1 ∈ knapsackInterdictionFin3.feasUpper :=
  ki3_feasUpper_eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
private lemma ki3_e2_mem : ki3e2 ∈ knapsackInterdictionFin3.feasUpper :=
  ki3_feasUpper_eq ▸ Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
private lemma ki3_y110_mem {x : (Fin 0 ⊕ Fin 3) → ℝ}
    (hi : ∀ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i ≤ 1 - x (Sum.inr i)) :
    ![1, 1, 0] ∈ knapsackInterdictionFin3.Y x :=
  ki3_y_mem (fun i ↦ by fin_cases i <;> simp [isBinary_iff]) (by norm_num) hi
private lemma ki3_y011_e0 : ![0, 1, 1] ∈ knapsackInterdictionFin3.Y ki3e0 :=
  ki3_y_mem (fun i ↦ by fin_cases i <;> simp [isBinary_iff]) (by norm_num)
    fun i ↦ by fin_cases i <;> norm_num [ki3e0]
private lemma ki3_y101_e1 : ![1, 0, 1] ∈ knapsackInterdictionFin3.Y ki3e1 :=
  ki3_y_mem (fun i ↦ by fin_cases i <;> simp [isBinary_iff]) (by norm_num)
    fun i ↦ by fin_cases i <;> norm_num [ki3e1]

private lemma ki3_subprobVal_bounds (hne : knapsackInterdictionFin3.HasNonemptyLowerLevel)
    (hbin : knapsackInterdictionFin3.HasBinaryLowerDomain) :
    knapsackInterdictionFin3.subprobValFun 1 2 ki3x0 = 12 ∧
      knapsackInterdictionFin3.subprobValFun 1 2 ki3e0 = 10 ∧
      knapsackInterdictionFin3.subprobValFun 1 2 ki3e1 = 10 ∧
      knapsackInterdictionFin3.subprobValFun 1 2 ki3e2 = 12 ∧
      knapsackInterdictionFin3.subprobValFun 1 4 ki3x0 = 10 ∧
      knapsackInterdictionFin3.subprobValFun 1 4 ki3e0 = 9 ∧
      knapsackInterdictionFin3.subprobValFun 1 4 ki3e1 = 9 ∧
      knapsackInterdictionFin3.subprobValFun 1 4 ki3e2 = 10 := by
  have hx0_2 : ∀ {x}, x ∈ knapsackInterdictionFin3.feasUpper →
      ![1, 1, 0] ∈ knapsackInterdictionFin3.Y x →
      knapsackInterdictionFin3.subprobValFun 1 2 x = 12 := fun hx hyW ↦
    ki3_subprobVal_eq_of_witness hne hbin hx hyW (fun y hy ↦ by
      obtain ⟨_, _, ⟨hy2, _⟩, hsum, _⟩ := ki3_y_bounds hy; rw [ki3_subprobObj_two]; linarith)
      (by rw [ki3_subprobObj_two]; norm_num)
  have hx0_4 : ∀ {x}, x ∈ knapsackInterdictionFin3.feasUpper →
      ![1, 1, 0] ∈ knapsackInterdictionFin3.Y x →
      knapsackInterdictionFin3.subprobValFun 1 4 x = 10 := fun hx hyW ↦
    ki3_subprobVal_eq_of_witness hne hbin hx hyW (fun y hy ↦ by
      obtain ⟨_, _, ⟨hy2, _⟩, hsum, _⟩ := ki3_y_bounds hy; rw [ki3_subprobObj_four]; linarith)
      (by rw [ki3_subprobObj_four]; norm_num)
  refine ⟨hx0_2 ki3_x0_mem (ki3_y110_mem fun i ↦ by fin_cases i <;> norm_num [ki3x0]),
    ki3_subprobVal_eq_of_witness hne hbin ki3_e0_mem ki3_y011_e0 (fun y hy ↦ by
      obtain ⟨_, ⟨_, hy1⟩, ⟨_, hy2⟩, _, hi⟩ := ki3_y_bounds hy
      have := hi 0; norm_num [ki3e0] at this; rw [ki3_subprobObj_two]; linarith)
      (by rw [ki3_subprobObj_two]; norm_num),
    ki3_subprobVal_eq_of_witness hne hbin ki3_e1_mem ki3_y101_e1 (fun y hy ↦ by
      obtain ⟨⟨_, hy0⟩, _, ⟨_, hy2⟩, _, hi⟩ := ki3_y_bounds hy
      have := hi 1; norm_num [ki3e1] at this; rw [ki3_subprobObj_two]; linarith)
      (by rw [ki3_subprobObj_two]; norm_num),
    hx0_2 ki3_e2_mem (ki3_y110_mem fun i ↦ by fin_cases i <;> norm_num [ki3e2]),
    hx0_4 ki3_x0_mem (ki3_y110_mem fun i ↦ by fin_cases i <;> norm_num [ki3x0]),
    ki3_subprobVal_eq_of_witness hne hbin ki3_e0_mem ki3_y011_e0 (fun y hy ↦ by
      obtain ⟨_, ⟨_, hy1⟩, ⟨_, hy2⟩, _, hi⟩ := ki3_y_bounds hy
      have := hi 0; norm_num [ki3e0] at this; rw [ki3_subprobObj_four]; linarith)
      (by rw [ki3_subprobObj_four]; norm_num),
    ki3_subprobVal_eq_of_witness hne hbin ki3_e1_mem ki3_y101_e1 (fun y hy ↦ by
      obtain ⟨⟨_, hy0⟩, _, ⟨_, hy2⟩, _, hi⟩ := ki3_y_bounds hy
      have := hi 1; norm_num [ki3e1] at this; rw [ki3_subprobObj_four]; linarith)
      (by rw [ki3_subprobObj_four]; norm_num),
    hx0_4 ki3_e2_mem (ki3_y110_mem fun i ↦ by fin_cases i <;> norm_num [ki3e2])⟩

private lemma ki3_subprobMinVal_eq
    (hne : knapsackInterdictionFin3.HasNonemptyLowerLevel)
    (hcomp : knapsackInterdictionFin3.HasCompactJointFeasible)
    (hlink : knapsackInterdictionFin3.HasBoundedIntLowerLinking (intCoordSet 0 3))
    {ℓ : ℕ} {x₀ x₁ x₂ x₃ : (Fin 0 ⊕ Fin 3) → ℝ} {valLo valHi : ℝ}
    (hx_eq : knapsackInterdictionFin3.feasUpper = {x₀, x₁, x₂, x₃})
    (h0 : knapsackInterdictionFin3.subprobValFun 1 ℓ x₀ = valHi)
    (h1 : knapsackInterdictionFin3.subprobValFun 1 ℓ x₁ = valLo)
    (h2 : knapsackInterdictionFin3.subprobValFun 1 ℓ x₂ = valLo)
    (h3 : knapsackInterdictionFin3.subprobValFun 1 ℓ x₃ = valHi)
    (hle : valLo ≤ valHi) : knapsackInterdictionFin3.subprobMinVal 1 ℓ = valLo := by
  obtain ⟨xS, hxS, hmin, hEq⟩ :=
    knapsackInterdictionFin3.exists_isMinOn_subprobValFun hne hcomp hlink 1 ℓ
  have hc : ∀ x, knapsackInterdictionFin3.c ⬝ᵥ x = 0 := fun _ ↦ by
    simp [knapsackInterdictionFin3, knapsackInterdictionProblem]
  refine le_antisymm ?_ ?_
  · have hm := hmin (hx_eq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    change knapsackInterdictionFin3.c ⬝ᵥ xS + knapsackInterdictionFin3.subprobValFun 1 ℓ xS ≤
      knapsackInterdictionFin3.c ⬝ᵥ x₁ + knapsackInterdictionFin3.subprobValFun 1 ℓ x₁ at hm
    rw [hc xS, hc x₁, zero_add, zero_add, h1] at hm; linarith [hEq, hc xS]
  · rw [hx_eq] at hxS; rw [hEq, hc xS, zero_add]
    rcases hxS with rfl | rfl | rfl | rfl <;> linarith [h0, h1, h2, h3, hle]

private lemma ki3_robustLowerVal_of_subprob
    (hne : knapsackInterdictionFin3.HasNonemptyLowerLevel)
    (hbin : knapsackInterdictionFin3.HasBinaryLowerDomain)
    (hord : IsNonincreasingDev knapsackInterdictionFin3.Δf)
    {x : (Fin 0 ⊕ Fin 3) → ℝ} (hx : x ∈ knapsackInterdictionFin3.feasUpper)
    {v2 v4 : ℝ} (hv2 : knapsackInterdictionFin3.subprobValFun 1 2 x = v2)
    (hv4 : knapsackInterdictionFin3.subprobValFun 1 4 x = v4) (hle : v4 ≤ v2) :
    knapsackInterdictionFin3.robustLowerVal 1 x = v2 := by
  rw [knapsackInterdictionFin3.lemma_1 hbin hne hord hx]
  refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_)
    (hv2 ▸ Finset.le_sup' (fun ℓ ↦ knapsackInterdictionFin3.subprobValFun 1 ℓ x)
      (by rw [ki3_leeKwonIndexSet_eq]; exact Finset.mem_insert_self _ _))
  rw [ki3_leeKwonIndexSet_eq, Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl <;> linarith [hv2, hv4, hle]

private lemma ki3_hord : IsNonincreasingDev knapsackInterdictionFin3.Δf :=
  isNonincreasingDev_iff.mpr ⟨fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | norm_num [knapsackInterdictionFin3, knapsackInterdictionProblem],
    fun i ↦ by fin_cases i <;> norm_num [knapsackInterdictionFin3, knapsackInterdictionProblem]⟩

private lemma ki3_robustLowerVal_vals (hne : knapsackInterdictionFin3.HasNonemptyLowerLevel)
    (hbin : knapsackInterdictionFin3.HasBinaryLowerDomain) :
    knapsackInterdictionFin3.robustLowerVal 1 ki3x0 = 12 ∧
      knapsackInterdictionFin3.robustLowerVal 1 ki3e0 = 10 ∧
      knapsackInterdictionFin3.robustLowerVal 1 ki3e1 = 10 ∧
      knapsackInterdictionFin3.robustLowerVal 1 ki3e2 = 12 := by
  obtain ⟨h2_x0, h2_e0, h2_e1, h2_e2, h4_x0, h4_e0, h4_e1, h4_e2⟩ := ki3_subprobVal_bounds hne hbin
  exact ⟨ki3_robustLowerVal_of_subprob hne hbin ki3_hord ki3_x0_mem h2_x0 h4_x0 (by norm_num),
    ki3_robustLowerVal_of_subprob hne hbin ki3_hord ki3_e0_mem h2_e0 h4_e0 (by norm_num),
    ki3_robustLowerVal_of_subprob hne hbin ki3_hord ki3_e1_mem h2_e1 h4_e1 (by norm_num),
    ki3_robustLowerVal_of_subprob hne hbin ki3_hord ki3_e2_mem h2_e2 h4_e2 (by norm_num)⟩

/-- **3-item multi-response knapsack interdiction benchmark:** `knapsackInterdictionFin3`
satisfies `HasBinaryLowerDomain`, `IsNonincreasingDev`, `HasNonemptyLowerLevel`,
`HasCompactJointFeasible`, `HasBoundedIntLowerLinking`, compact `\bar{X}`,
`Φ_rob(0) = 12`, `Φ_rob(e₀) = 10`, `v_4 = 9 < 10 = v_2 = robOptVal`, exact `heuristicRun`, and
exact finite convergence of `bncRun`. -/
theorem knapsackInterdictionFin3_benchmark :
    let P := knapsackInterdictionFin3
    let vRat : Fin 3 → ℚ := ![1, 1, 1]
    let BuRat : ℚ := 1
    let hv : (![1, 1, 1] : Fin 3 → ℝ) = fun i ↦ (vRat i : ℝ) := by
      ext i; fin_cases i <;> norm_num [vRat]
    let hBu : (1 : ℝ) = (BuRat : ℝ) := by norm_num
    let hA := (knapsackInterdiction_rat_eq (v_rat := vRat) (Bu_rat := BuRat)
      hv hBu ![2, 2, 2] 4 ![10, 7, 5] ![5, 2, 1]).1
    let ha := (knapsackInterdiction_rat_eq (v_rat := vRat) (Bu_rat := BuRat)
      hv hBu ![2, 2, 2] 4 ![10, 7, 5] ![5, 2, 1]).2
    let hne := hasNonemptyLowerLevel_knapsackInterdiction
      (![1, 1, 1] : Fin 3 → ℝ) 1 ![2, 2, 2] (by norm_num : (0 : ℝ) ≤ 4) ![10, 7, 5] ![5, 2, 1]
    let hcomp := hasCompactJointFeasible_knapsackInterdiction
      (![1, 1, 1] : Fin 3 → ℝ) (by norm_num : (0 : ℝ) ≤ 1)
      ![2, 2, 2] (by norm_num : (0 : ℝ) ≤ 4) ![10, 7, 5] ![5, 2, 1]
    let hlink := hasBoundedIntLowerLinking_knapsackInterdiction
      (![1, 1, 1] : Fin 3 → ℝ) 1 ![2, 2, 2] 4 ![10, 7, 5] ![5, 2, 1]
    let hcompX := P.isCompact_contFeasUpper_of_rat
      (A_rat := knapsackConstraintMatrix vRat)
      (a_rat := knapsackConstraintRhs (R := ℚ) 3 BuRat)
      hA ha hne hcomp
    P.HasBinaryLowerDomain ∧ IsNonincreasingDev P.Δf ∧ (∀ i : Fin 3, 0 < P.Δf i) ∧
      P.robustLowerVal 1 (Sum.elim Fin.elim0 ![0, 0, 0]) = 12 ∧
      P.robustLowerVal 1 (Sum.elim Fin.elim0 ![1, 0, 0]) = 10 ∧
      P.subprobMinVal 1 4 = 9 ∧ P.subprobMinVal 1 2 = 10 ∧ P.robOptVal 1 = 10 ∧
      (∃ xH ∈ P.feasUpper,
        P.heuristicRun hne hcomp hlink 1 = (some xH, 10, ((10 : ℝ) : WithTop ℝ)) ∧
        (xH, P.robustLowerVal 1 xH) ∈ P.epiFeasibleSet 1 ∧
        IsMinOn (fun p ↦ P.c ⬝ᵥ p.1 + p.2) (P.epiFeasibleSet 1) (xH, P.robustLowerVal 1 xH)) ∧
      (let bnc := P.bncRun hcompX hlink (fun _ _ Ω ↦ Ω) 0 1 (defaultEtaLowerBound P.f P.Δf);
        1 ≤ bnc.1.nodeCount ∧ ∃ xB ηB, bnc.2 = some (xB, ηB) ∧
          (xB, ηB) ∈ P.epiFeasibleSet 1 ∧ P.c ⬝ᵥ xB + ηB = 10) := by
  intro P vRat BuRat hv hBu hA ha hne hcomp hlink hcompX
  have hbin : P.HasBinaryLowerDomain := hasBinaryLowerDomain_knapsackInterdiction
    (![1, 1, 1] : Fin 3 → ℝ) 1 ![2, 2, 2] 4 ![10, 7, 5] ![5, 2, 1]
  obtain ⟨h2_x0, h2_e0, h2_e1, h2_e2, h4_x0, h4_e0, h4_e1, h4_e2⟩ := ki3_subprobVal_bounds hne hbin
  obtain ⟨hphi_x0, hphi_e0, hphi_e1, _⟩ := ki3_robustLowerVal_vals hne hbin
  have hv4 : P.subprobMinVal 1 4 = 9 :=
    ki3_subprobMinVal_eq hne hcomp hlink ki3_feasUpper_eq h4_x0 h4_e0 h4_e1 h4_e2 (by norm_num)
  have hv2 : P.subprobMinVal 1 2 = 10 :=
    ki3_subprobMinVal_eq hne hcomp hlink ki3_feasUpper_eq h2_x0 h2_e0 h2_e1 h2_e2 (by norm_num)
  have h2_mem : (2 : ℕ) ∈ leeKwonIndexSet 3 1 := ki3_leeKwonIndexSet_eq ▸ Finset.mem_insert_self _ _
  have htight2 : P.robustLowerVal 1 (P.detSubprobSol hne hcomp hlink 1 2) ≤
      P.subprobValFun 1 2 (P.detSubprobSol hne hcomp hlink 1 2) := by
    obtain ⟨hxS, _, hEq⟩ := P.detSubprobSol_spec hne hcomp hlink 1 2
    have hc0 : P.c ⬝ᵥ P.detSubprobSol hne hcomp hlink 1 2 = 0 := by
      simp [P, knapsackInterdictionFin3, knapsackInterdictionProblem]
    rw [hv2, hc0, zero_add] at hEq
    change P.detSubprobSol hne hcomp hlink 1 2 ∈ P.feasUpper at hxS; rw [ki3_feasUpper_eq] at hxS
    rcases hxS with h0 | h1 | h2 | h3
    · exfalso; rw [h0, h2_x0] at hEq; norm_num at hEq
    · rw [h1, hphi_e0, h2_e0]
    · rw [h2, hphi_e1, h2_e1]
    · exfalso; rw [h3, h2_e2] at hEq; norm_num at hEq
  obtain ⟨xH, hxH, u, hresH, huL, hrob_eq, hminH⟩ :=
    P.heuristicRun_exact_of_exists_subprobValFun_eq hbin hne hcomp hlink ki3_hord h2_mem htight2
  have hL_val : P.heuristicLowerBound 1 = 10 := by
    rw [P.heuristicLowerBound_def]
    refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_)
      (hv2 ▸ Finset.le_sup' (fun ℓ ↦ P.subprobMinVal 1 ℓ) h2_mem)
    rw [ki3_leeKwonIndexSet_eq, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl <;> linarith [hv2, hv4]
  have hu10 : u = 10 := huL.trans hL_val; have hrob10 : P.robOptVal 1 = 10 := hrob_eq.trans hu10
  obtain ⟨hbnc1, xB, ηB, hbnc2, hbncMem, hbncEq⟩ :=
    P.theorem_1_bnc_pure_branch_default_eta hA ha hbin hne hcomp hlink ki3_hord
  exact ⟨hbin, ki3_hord,
    fun i ↦ by fin_cases i <;> norm_num [P, knapsackInterdictionFin3, knapsackInterdictionProblem],
    hphi_x0, hphi_e0, hv4, hv2, hrob10,
    ⟨xH, hxH, by simpa [hL_val, hu10] using hresH, (P.mem_epiFeasibleSet_iff).mpr ⟨hxH, le_rfl⟩,
      hminH⟩, hbnc1, xB, ηB, hbnc2, hbncMem, hbncEq.trans hrob10⟩

/-- Explicit monotone- and response-cut separation witness on `knapsackInterdictionFin3`:
separates `((0, 0, 0), 9)` while containing `epiFeasibleSet 1`, `(e₀, 10)`, and `(0, 12)`. -/
theorem knapsackInterdictionFin3_monotoneCut_witness :
    let P := knapsackInterdictionFin3
    let x0 : (Fin 0 ⊕ Fin 3) → ℝ := Sum.elim Fin.elim0 ![0, 0, 0]
    let e0 : (Fin 0 ⊕ Fin 3) → ℝ := Sum.elim Fin.elim0 ![1, 0, 0]
    let yHat : Fin 3 → ℝ := ![1, 1, 0]
    yHat ∈ P.Y x0 ∧ robustLowerObj P.f P.Δf 1 yHat = 12 ∧ P.robustLowerVal 1 x0 = 12 ∧
      (∀ x ∈ P.feasUpper, (9 : ℝ) ≤ P.robustLowerVal 1 x) ∧
      P.epiFeasibleSet 1 ⊆ interdictionResponseCut yHat 12 9 ∧
      P.epiFeasibleSet 1 ⊆ monotoneInterdictionCut x0 12 9 ∧
      (x0, (9 : ℝ)) ∉ interdictionResponseCut yHat 12 9 ∧
      (x0, (9 : ℝ)) ∉ monotoneInterdictionCut x0 12 9 ∧
      (e0, (10 : ℝ)) ∈ interdictionResponseCut yHat 12 9 ∧
      (e0, (10 : ℝ)) ∈ monotoneInterdictionCut x0 12 9 ∧
      (x0, (12 : ℝ)) ∈ interdictionResponseCut yHat 12 9 ∧
      (x0, (12 : ℝ)) ∈ monotoneInterdictionCut x0 12 9 := by
  intro P x0 e0 yHat
  have hbin : P.HasBinaryLowerDomain := hasBinaryLowerDomain_knapsackInterdiction
    (![1, 1, 1] : Fin 3 → ℝ) 1 ![2, 2, 2] 4 ![10, 7, 5] ![5, 2, 1]
  have hne : P.HasNonemptyLowerLevel := hasNonemptyLowerLevel_knapsackInterdiction
    (![1, 1, 1] : Fin 3 → ℝ) 1 ![2, 2, 2] (by norm_num : (0 : ℝ) ≤ 4) ![10, 7, 5] ![5, 2, 1]
  have hyHat_mem : yHat ∈ P.Y x0 := ki3_y110_mem fun i ↦ by fin_cases i <;> norm_num [yHat, x0]
  have hobj : robustLowerObj P.f P.Δf 1 yHat = 12 := by
    have hdis : discreteBudgetMax 1 (fun i : Fin 3 ↦ P.Δf i * yHat i) = 5 := by
      refine le_antisymm (discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_) ?_
      · rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨i, hi⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hi fun j _ _ ↦ mul_nonneg ?_
          (hyHat_mem.1 j).nonneg).trans ?_
        · fin_cases j <;> norm_num [P, knapsackInterdictionFin3, knapsackInterdictionProblem]
        · fin_cases i <;> norm_num [P, knapsackInterdictionFin3, knapsackInterdictionProblem, yHat]
      · exact (by norm_num [P, knapsackInterdictionFin3, knapsackInterdictionProblem, yHat] :
          ∑ i ∈ ({0} : Finset (Fin 3)), P.Δf i * yHat i = 5) ▸
          sum_le_discreteBudgetMax (by decide : ({0} : Finset (Fin 3)).card ≤ 1)
    rw [robustLowerObj_apply, hdis, dotProduct, Fin.sum_univ_three]
    norm_num [P, knapsackInterdictionFin3, knapsackInterdictionProblem, yHat]
  obtain ⟨hphi_x0, hphi_e0, hphi_e1, hphi_e2⟩ := ki3_robustLowerVal_vals hne hbin
  have hη9 : ∀ x ∈ P.feasUpper, (9 : ℝ) ≤ P.robustLowerVal 1 x := fun x hx ↦ by
    rw [ki3_feasUpper_eq] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> linarith [hphi_x0, hphi_e0, hphi_e1, hphi_e2]
  have hsubResp : P.epiFeasibleSet 1 ⊆ interdictionResponseCut yHat 12 9 := fun _ hp ↦
    mem_interdictionResponseCut_of_epiFeasible hη9 hyHat_mem (le_of_eq hobj.symm) hp
  have he0_resp : (e0, (10 : ℝ)) ∈ interdictionResponseCut yHat 12 9 :=
    hsubResp ((P.mem_epiFeasibleSet_iff).mpr ⟨ki3_e0_mem, le_of_eq hphi_e0⟩)
  have hx0_resp : (x0, (12 : ℝ)) ∈ interdictionResponseCut yHat 12 9 :=
    hsubResp ((P.mem_epiFeasibleSet_iff).mpr ⟨ki3_x0_mem, le_of_eq hphi_x0⟩)
  exact ⟨hyHat_mem, hobj, hphi_x0, hη9, hsubResp, fun _ hp ↦
      mem_monotoneInterdictionCut_of_epiFeasible hη9 ki3_x0_mem
        ⟨yHat, hyHat_mem⟩ (le_of_eq hphi_x0.symm) hp,
    notMem_interdictionResponseCut (fun i _ ↦ by fin_cases i <;> rfl) (by norm_num),
    notMem_monotoneInterdictionCut (fun i h ↦ h) (by norm_num), he0_resp,
    interdictionResponseCut_subset_monotoneInterdictionCut ki3_x0_mem hyHat_mem
      (fun i ↦ by fin_cases i <;> norm_num [e0]) he0_resp, hx0_resp,
    interdictionResponseCut_subset_monotoneInterdictionCut ki3_x0_mem hyHat_mem
      (fun i ↦ by fin_cases i <;> norm_num [x0]) hx0_resp⟩

end Fin3Benchmark

end

end Papers.arxiv_2608_17876
