module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Triloki Nath, Manohar Choudhary, Ram K.
   Pandey, "A Generalized $(k,m)$ Heron Problem:Optimality Conditions and Algorithm",
   arXiv:2601.11555, https://arxiv.org/abs/2601.11555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11555.Defs
public import Mathlib.Analysis.Convex.Strict

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Existence and Uniqueness for the Generalized `(k, m)`-Heron Problem

Formalization (under standard Lean axioms) of Sections 3.1–3.3 of Nath, Choudhary, and Pandey
(`arXiv:2601.11555v1`), building on `Papers.arxiv_2601_11555.Defs`.

## Main declarations

- `Papers.arxiv_2601_11555.isCompact_heronSublevel`,
  `Papers.arxiv_2601_11555.exists_isHeronSolution`.
- `Papers.arxiv_2601_11555.pt2D`, `Papers.arxiv_2601_11555.multSolFeasible`,
  `Papers.arxiv_2601_11555.multSolTarget`,
  `Papers.arxiv_2601_11555.isHeronSolution_multSol_iff`,
  `Papers.arxiv_2601_11555.heronObjective_multSol_eq`,
  `Papers.arxiv_2601_11555.infinite_isHeronSolution_multSol`,
  `Papers.arxiv_2601_11555.not_hyperplaneSeparates_multSol`.
- `Papers.arxiv_2601_11555.HyperplaneSeparates`,
  `Papers.arxiv_2601_11555.sum_unitDiff_ne_zero_of_mem_interior`,
  `Papers.arxiv_2601_11555.boundary_remark_forward`,
  `Papers.arxiv_2601_11555.not_neg_sum_mem_normalCone_of_mem_frontier`,
  `Papers.arxiv_2601_11555.exists_lt_heronObjective_of_mem_interior`,
  `Papers.arxiv_2601_11555.exists_lt_heronReducedObjective_of_mem_interior`,
  `Papers.arxiv_2601_11555.boundary_remark_interior_gt`,
  `Papers.arxiv_2601_11555.mem_frontier_of_isMinOn_heronReducedObjective`,
  `Papers.arxiv_2601_11555.uniqueness_of_isHeronSolution`,
  `Papers.arxiv_2601_11555.existsUnique_isHeronSolution`,
  `Papers.arxiv_2601_11555.exists_strictlyConvex_hyperplaneSeparated_no_isHeronSolution`,
  `Papers.arxiv_2601_11555.existsUnique_isHeronSolution_witness`,
  `Papers.arxiv_2601_11555.boundary_descent_interior_witness`.

## Source correspondence & formalization notes

Corresponds to Sections 3.1 (`thm:existence`, `eq:(k,m)HeronProblem`), 3.2 (four-disc example), and
3.3 (`Boundary_Remarks`, `boundary_lemma`, `thm:uniqueness`) of `km-Heron-Manuscript-upload.tex`
(`arXiv:2601.11555v1`). Two Section 3.3 statement discrepancies (`Boundary_Remarks` converse
implication; `thm:uniqueness` omitted boundedness hypothesis) are resolved via
`not_neg_sum_mem_normalCone_of_mem_frontier` and
`exists_strictlyConvex_hyperplaneSeparated_no_isHeronSolution`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11555

open Filter Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Existence of optimal solutions -/

section Existence

private def swapHeronVec {n k m : ℕ} (Z : HeronVec n k m) : HeronVec n m k :=
  mkHeronVec (yPart Z) (xPart Z)

private lemma mem_heronFeasibleSet_swapHeronVec {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {Z : HeronVec n k m} :
    swapHeronVec Z ∈ heronFeasibleSet C S ↔ Z ∈ heronFeasibleSet S C := by
  simp only [mem_heronFeasibleSet_iff, swapHeronVec, xPart_mkHeronVec, yPart_mkHeronVec, and_comm]

private lemma heronObjective_swapHeronVec {n k m : ℕ} (Z : HeronVec n k m) :
    heronObjective m k (swapHeronVec Z) = heronObjective k m Z := by
  simp only [heronObjective_def, swapHeronVec, xPart_mkHeronVec, yPart_mkHeronVec]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ norm_sub_rev _ _

private lemma norm_swapHeronVec {n k m : ℕ} (Z : HeronVec n k m) : ‖swapHeronVec Z‖ = ‖Z‖ := by
  have hsq : ‖swapHeronVec Z‖ ^ 2 = ‖Z‖ ^ 2 := by
    simp only [norm_sq_heronVec, swapHeronVec, xPart_mkHeronVec, yPart_mkHeronVec, add_comm]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma isBounded_heronSublevel_left {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hm : 0 < m) {i₀ : Fin k} (hbdd : Bornology.IsBounded (S i₀)) (M : ℝ) :
    Bornology.IsBounded {Z ∈ heronFeasibleSet S C | heronObjective k m Z ≤ M} := by
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  set R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  let B : ℝ := Real.sqrt (((k : ℝ) + m) * (2 * max M 0 + R₀) ^ 2)
  refine isBounded_iff_forall_norm_le.mpr ⟨B, fun Z ⟨hZ_mem, hZ_le⟩ ↦ ?_⟩
  rw [mem_heronFeasibleSet_iff] at hZ_mem
  have hM₀ : 0 ≤ max M 0 := le_max_right M 0
  have hterm : ∀ (i : Fin k) (j : Fin m), ‖xPart Z i - yPart Z j‖ ≤ max M 0 := fun i j ↦ by
    have h1 : ‖xPart Z i - yPart Z j‖ ≤ ∑ j' : Fin m, ‖xPart Z i - yPart Z j'‖ :=
      Finset.single_le_sum (f := fun j' ↦ ‖xPart Z i - yPart Z j'‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin m, ‖xPart Z i - yPart Z j'‖) ≤ heronObjective k m Z := by
      rw [heronObjective_def]
      exact Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, ‖xPart Z i' - yPart Z j'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact ((h1.trans h2).trans hZ_le).trans (le_max_left M 0)
  have hy_bd : ∀ j : Fin m, ‖yPart Z j‖ ≤ max M 0 + R₀ := fun j ↦ by
    have h := (norm_add_le (yPart Z j - xPart Z i₀) (xPart Z i₀)).trans
      (add_le_add ((norm_sub_rev _ _).trans_le (hterm i₀ j))
        ((hR _ (hZ_mem.1 i₀)).trans (le_max_left R 0)))
    simpa [sub_add_cancel] using h
  have hx_bd : ∀ i : Fin k, ‖xPart Z i‖ ≤ 2 * max M 0 + R₀ := fun i ↦ by
    have h := (norm_add_le (xPart Z i - yPart Z ⟨0, hm⟩) (yPart Z ⟨0, hm⟩)).trans
      (add_le_add (hterm i ⟨0, hm⟩) (hy_bd ⟨0, hm⟩))
    rw [sub_add_cancel] at h; linarith
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), norm_sq_heronVec]
  have hx_sum : (∑ i : Fin k, ‖xPart Z i‖ ^ 2) ≤ (k : ℝ) * (2 * max M 0 + R₀) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦
      sq_le_sq' (by linarith [norm_nonneg (xPart Z i)]) (hx_bd i)).trans (by simp)
  have hy_sum : (∑ j : Fin m, ‖yPart Z j‖ ^ 2) ≤ (m : ℝ) * (2 * max M 0 + R₀) ^ 2 := by
    have hle : ∀ j : Fin m, ‖yPart Z j‖ ^ 2 ≤ (2 * max M 0 + R₀) ^ 2 := fun j ↦
      sq_le_sq' (by linarith [norm_nonneg (yPart Z j)]) ((hy_bd j).trans (by linarith))
    exact (Finset.sum_le_sum fun j _ ↦ hle j).trans (by simp)
  linarith

/-- Every feasible sublevel set `{Z ∈ heronFeasibleSet S C | heronObjective k m Z ≤ M}` is compact
whenever `0 < k`, `0 < m`, all factor sets are closed, and at least one `S i` or `C j` is
bounded. -/
theorem isCompact_heronSublevel {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hk : 0 < k) (hm : 0 < m) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hbdd : (∃ i : Fin k, Bornology.IsBounded (S i)) ∨
      (∃ j : Fin m, Bornology.IsBounded (C j))) (M : ℝ) :
    IsCompact {Z ∈ heronFeasibleSet S C | heronObjective k m Z ≤ M} := by
  have hfin : FiniteDimensional ℝ (HeronVec n k m) :=
    (WithLp.linearEquiv 2 ℝ (Fin k ⊕ Fin m → EuclideanSpace ℝ (Fin n))).symm.finiteDimensional
  have hprop : ProperSpace (HeronVec n k m) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_heronFeasibleSet hS_cl hC_cl).inter
      (isClosed_le (continuous_heronObjective k m) continuous_const)) ?_
  rcases hbdd with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · exact isBounded_heronSublevel_left hm hi₀ M
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
      (isBounded_heronSublevel_left (S := C) (C := S) hk hj₀ M)
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun Z ⟨hZm, hZl⟩ ↦ ?_⟩
    rw [← norm_swapHeronVec Z]
    exact hR _ ⟨mem_heronFeasibleSet_swapHeronVec.mpr hZm, by rwa [heronObjective_swapHeronVec]⟩

/-- **Existence of an optimal solution** (`thm:existence` for `eq:(k,m)HeronProblem`): if every
`S i` and `C j` is nonempty and closed, and at least one `S i` or `C j` is bounded, then the
generalized `(k, m)`-Heron problem admits a global minimizer. Convexity of the factor sets is not
required for existence. -/
theorem exists_isHeronSolution {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : ∀ i : Fin k, (S i).Nonempty) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hbdd : (∃ i : Fin k, Bornology.IsBounded (S i)) ∨
      (∃ j : Fin m, Bornology.IsBounded (C j))) :
    ∃ Z : HeronVec n k m, IsHeronSolution S C Z := by
  obtain ⟨Z₀, hZ₀⟩ := nonempty_heronFeasibleSet_iff.mpr ⟨hS_ne, hC_ne⟩
  by_cases hk : k = 0
  · subst hk; exact ⟨Z₀, isHeronSolution_iff.mpr ⟨hZ₀, fun _ _ ↦ by simp [heronObjective_def]⟩⟩
  by_cases hm : m = 0
  · subst hm; exact ⟨Z₀, isHeronSolution_iff.mpr ⟨hZ₀, fun _ _ ↦ by simp [heronObjective_def]⟩⟩
  have hK : IsCompact {Z ∈ heronFeasibleSet S C | heronObjective k m Z ≤ heronObjective k m Z₀} :=
    isCompact_heronSublevel (Nat.pos_of_ne_zero hk) (Nat.pos_of_ne_zero hm) hS_cl hC_cl hbdd _
  obtain ⟨Z, hZ_mem, hZ_min⟩ :=
    hK.exists_isMinOn ⟨Z₀, hZ₀, le_rfl⟩ (continuous_heronObjective k m).continuousOn
  refine ⟨Z, isHeronSolution_iff.mpr ⟨hZ_mem.1, fun W hW ↦ ?_⟩⟩
  by_cases hle : heronObjective k m W ≤ heronObjective k m Z₀
  · exact hZ_min ⟨hW, hle⟩
  · exact (hZ_min ⟨hZ₀, le_rfl⟩).trans (le_of_not_ge hle)

end Existence

/-! ### 2. Symmetric four-disc example with infinitely many optimal solutions -/

section MultipleSolutionsExample

/-- Two-dimensional Euclidean point constructor `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2D (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
theorem pt2D_def (a b : ℝ) : pt2D a b = WithLp.toLp 2 ![a, b] := rfl
@[simp, grind =] theorem pt2D_apply_zero (a b : ℝ) : pt2D a b 0 = a := rfl
@[simp, grind =] theorem pt2D_apply_one (a b : ℝ) : pt2D a b 1 = b := rfl

theorem pt2D_eq_iff {a₁ b₁ a₂ b₂ : ℝ} : pt2D a₁ b₁ = pt2D a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg (· 1) h⟩,
    fun ⟨h₁, h₂⟩ ↦ by ext i; fin_cases i <;> simp [h₁, h₂]⟩

private lemma pt2D_eta (p : EuclideanSpace ℝ (Fin 2)) : pt2D (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

private lemma norm_sq_pt2D_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply]

private lemma norm_pt2D_sub_6 (a₁ a₂ : ℝ) : ‖pt2D a₁ 6 - pt2D a₂ 6‖ = |a₁ - a₂| := by
  have hsq : ‖pt2D a₁ 6 - pt2D a₂ 6‖ ^ 2 = |a₁ - a₂| ^ 2 := by
    rw [norm_sq_pt2D_sub]; simp [sq_abs]
  exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

/-- Feasible sets `S₁ = B̄((-6, 6), 2)` and `S₂ = B̄((6, 6), 2)` in `ℝ²`. -/
noncomputable def multSolFeasible : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![Metric.closedBall (pt2D (-6) 6) 2, Metric.closedBall (pt2D 6 6) 2]
theorem multSolFeasible_def :
    multSolFeasible = ![Metric.closedBall (pt2D (-6) 6) 2, Metric.closedBall (pt2D 6 6) 2] := rfl
@[simp] theorem multSolFeasible_zero : multSolFeasible 0 = Metric.closedBall (pt2D (-6) 6) 2 := rfl
@[simp] theorem multSolFeasible_one : multSolFeasible 1 = Metric.closedBall (pt2D 6 6) 2 := rfl

/-- Target sets `C₁ = B̄((-2, 6), 1)` and `C₂ = B̄((2, 6), 1)` in `ℝ²`. -/
noncomputable def multSolTarget : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![Metric.closedBall (pt2D (-2) 6) 1, Metric.closedBall (pt2D 2 6) 1]
theorem multSolTarget_def :
    multSolTarget = ![Metric.closedBall (pt2D (-2) 6) 1, Metric.closedBall (pt2D 2 6) 1] := rfl
@[simp] theorem multSolTarget_zero : multSolTarget 0 = Metric.closedBall (pt2D (-2) 6) 1 := rfl
@[simp] theorem multSolTarget_one : multSolTarget 1 = Metric.closedBall (pt2D 2 6) 1 := rfl

theorem nonempty_multSolFeasible (i : Fin 2) : (multSolFeasible i).Nonempty := by
  fin_cases i <;> simp [Metric.nonempty_closedBall]
theorem isClosed_multSolFeasible (i : Fin 2) : IsClosed (multSolFeasible i) := by
  fin_cases i <;> exact Metric.isClosed_closedBall
theorem convex_multSolFeasible (i : Fin 2) : Convex ℝ (multSolFeasible i) := by
  fin_cases i <;> exact convex_closedBall _ _
theorem strictConvex_multSolFeasible (i : Fin 2) : StrictConvex ℝ (multSolFeasible i) := by
  fin_cases i <;> exact strictConvex_closedBall ℝ _ _
theorem isBounded_multSolFeasible (i : Fin 2) : Bornology.IsBounded (multSolFeasible i) := by
  fin_cases i <;> exact Metric.isBounded_closedBall

theorem nonempty_multSolTarget (j : Fin 2) : (multSolTarget j).Nonempty := by
  fin_cases j <;> simp [Metric.nonempty_closedBall]
theorem isClosed_multSolTarget (j : Fin 2) : IsClosed (multSolTarget j) := by
  fin_cases j <;> exact Metric.isClosed_closedBall
theorem convex_multSolTarget (j : Fin 2) : Convex ℝ (multSolTarget j) := by
  fin_cases j <;> exact convex_closedBall _ _
theorem strictConvex_multSolTarget (j : Fin 2) : StrictConvex ℝ (multSolTarget j) := by
  fin_cases j <;> exact strictConvex_closedBall ℝ _ _
theorem isBounded_multSolTarget (j : Fin 2) : Bornology.IsBounded (multSolTarget j) := by
  fin_cases j <;> exact Metric.isBounded_closedBall

private lemma first_le_norm_sub (u v : EuclideanSpace ℝ (Fin 2)) : u 0 - v 0 ≤ ‖u - v‖ :=
  le_of_sq_le_sq (by rw [norm_sq_pt2D_sub]; linarith [sq_nonneg (u 1 - v 1)]) (norm_nonneg _)

private lemma sq_sub_le_of_ball_6 {p : EuclideanSpace ℝ (Fin 2)} {c r : ℝ}
    (hp : p ∈ Metric.closedBall (pt2D c 6) r) : (p 0 - c) ^ 2 + (p 1 - 6) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hp
  have hsq := sq_le_sq' (by linarith [norm_nonneg (p - pt2D c 6)]) hp
  rwa [norm_sq_pt2D_sub, pt2D_apply_zero, pt2D_apply_one] at hsq

private lemma second_eq_six_of_ball {p : EuclideanSpace ℝ (Fin 2)} {c r x0 : ℝ}
    (hp : p ∈ Metric.closedBall (pt2D c 6) r) (hx0 : p 0 = x0) (hd : (x0 - c) ^ 2 = r ^ 2) :
    p 1 = 6 := by
  have hsq := sq_sub_le_of_ball_6 hp; rw [hx0, hd] at hsq
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private lemma mem_Icc_of_ball_6 {p : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hp : p ∈ Metric.closedBall (pt2D c 6) 1) (hp1 : p 1 = 6) :
    p 0 ∈ Set.Icc (c - 1) (c + 1) := by
  have hsq := sq_sub_le_of_ball_6 hp
  rw [hp1, sub_self, zero_pow two_ne_zero, add_zero] at hsq
  have habs := abs_le_of_sq_le_sq' hsq zero_le_one
  exact ⟨by linarith, by linarith⟩

private lemma multSol_x_bounds {Z : HeronVec 2 2 2}
    (hZ : Z ∈ heronFeasibleSet multSolFeasible multSolTarget) :
    xPart Z 0 0 ≤ -4 ∧ 4 ≤ xPart Z 1 0 := by
  rw [mem_heronFeasibleSet_iff] at hZ
  have h0 : (xPart Z 0 0 + 6) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    have := sq_sub_le_of_ball_6 (by simpa using hZ.1 0); linarith [sq_nonneg (xPart Z 0 1 - 6)]
  have h1 : (6 - xPart Z 1 0) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    have := sq_sub_le_of_ball_6 (by simpa using hZ.1 1); linarith [sq_nonneg (xPart Z 1 1 - 6)]
  exact ⟨by linarith [le_of_sq_le_sq h0 (by norm_num : (0 : ℝ) ≤ 2)],
    by linarith [le_of_sq_le_sq h1 (by norm_num : (0 : ℝ) ≤ 2)]⟩

private lemma multSol_pair_ge_eight {Z : HeronVec 2 2 2}
    (hZ : Z ∈ heronFeasibleSet multSolFeasible multSolTarget) (j : Fin 2) :
    8 ≤ ‖xPart Z 0 - yPart Z j‖ + ‖xPart Z 1 - yPart Z j‖ := by
  obtain ⟨hx0, hx1⟩ := multSol_x_bounds hZ
  have h1 : yPart Z j 0 - xPart Z 0 0 ≤ ‖xPart Z 0 - yPart Z j‖ := by
    rw [norm_sub_rev]; exact first_le_norm_sub _ _
  linarith [first_le_norm_sub (xPart Z 1) (yPart Z j)]

private lemma multSol_char_mem_feasible {Z : HeronVec 2 2 2}
    (hx0 : xPart Z 0 = pt2D (-4) 6) (hx1 : xPart Z 1 = pt2D 4 6)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc (-3 : ℝ) (-1)) (hy0 : yPart Z 0 = pt2D c₁ 6)
    (hc₂ : c₂ ∈ Set.Icc (1 : ℝ) 3) (hy1 : yPart Z 1 = pt2D c₂ 6) :
    Z ∈ heronFeasibleSet multSolFeasible multSolTarget ∧ heronObjective 2 2 Z = 16 := by
  refine ⟨mem_heronFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · fin_cases i <;>
      [change xPart Z 0 ∈ multSolFeasible 0; change xPart Z 1 ∈ multSolFeasible 1] <;>
      simp [hx0, hx1, Metric.mem_closedBall, dist_eq_norm, norm_pt2D_sub_6] <;> norm_num
  · fin_cases j
    · change yPart Z 0 ∈ multSolTarget 0
      rw [hy0, multSolTarget_zero, Metric.mem_closedBall, dist_eq_norm, norm_pt2D_sub_6, abs_le]
      exact ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩
    · change yPart Z 1 ∈ multSolTarget 1
      rw [hy1, multSolTarget_one, Metric.mem_closedBall, dist_eq_norm, norm_pt2D_sub_6, abs_le]
      exact ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩
  · rw [heronObjective_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hx0, hx1, hy0, hy1, norm_pt2D_sub_6, norm_pt2D_sub_6, norm_pt2D_sub_6, norm_pt2D_sub_6,
      abs_of_nonpos (by linarith [hc₁.1]), abs_of_nonpos (by linarith [hc₂.1]),
      abs_of_nonneg (by linarith [hc₁.2]), abs_of_nonneg (by linarith [hc₂.2])]
    ring

/-- Exact characterization of all optimal solutions for the symmetric four-disc `(2, 2)`-Heron
configuration: `xPart Z 0 = (-4, 6)`, `xPart Z 1 = (4, 6)`, `yPart Z 0 = (c₁, 6)` for
`c₁ ∈ [-3, -1]`, and `yPart Z 1 = (c₂, 6)` for `c₂ ∈ [1, 3]`. -/
theorem isHeronSolution_multSol_iff {Z : HeronVec 2 2 2} :
    IsHeronSolution multSolFeasible multSolTarget Z ↔
      xPart Z 0 = pt2D (-4) 6 ∧ xPart Z 1 = pt2D 4 6 ∧
        (∃ c₁ ∈ Set.Icc (-3 : ℝ) (-1), yPart Z 0 = pt2D c₁ 6) ∧
        (∃ c₂ ∈ Set.Icc (1 : ℝ) 3, yPart Z 1 = pt2D c₂ 6) := by
  constructor
  · rintro ⟨hmem, hmin⟩
    let W₀ : HeronVec 2 2 2 := mkHeronVec ![pt2D (-4) 6, pt2D 4 6] ![pt2D (-2) 6, pt2D 2 6]
    have hW₀ := multSol_char_mem_feasible (Z := W₀) rfl rfl
      (by norm_num : (-2 : ℝ) ∈ Set.Icc (-3) (-1)) rfl (by norm_num : (2 : ℝ) ∈ Set.Icc 1 3) rfl
    have hobj_le : heronObjective 2 2 Z ≤ 16 := hW₀.2 ▸ hmin hW₀.1
    rw [heronObjective_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hobj_le
    have hp0 := multSol_pair_ge_eight hmem 0; have hp1 := multSol_pair_ge_eight hmem 1
    obtain ⟨hx0_le, hx1_ge⟩ := multSol_x_bounds hmem
    rw [mem_heronFeasibleSet_iff] at hmem
    have h0a : yPart Z 0 0 - xPart Z 0 0 ≤ ‖xPart Z 0 - yPart Z 0‖ := by
      rw [norm_sub_rev]; exact first_le_norm_sub _ _
    have h0b := first_le_norm_sub (xPart Z 1) (yPart Z 0)
    have h1a : yPart Z 1 0 - xPart Z 0 0 ≤ ‖xPart Z 0 - yPart Z 1‖ := by
      rw [norm_sub_rev]; exact first_le_norm_sub _ _
    have h1b := first_le_norm_sub (xPart Z 1) (yPart Z 1)
    have hx0_0 : xPart Z 0 0 = -4 := by linarith
    have hx1_0 : xPart Z 1 0 = 4 := by linarith
    have hx0_1 := second_eq_six_of_ball (by simpa using hmem.1 0) hx0_0 (by norm_num)
    have hx1_1 := second_eq_six_of_ball (by simpa using hmem.1 1) hx1_0 (by norm_num)
    have hny0 : ‖yPart Z 0 - xPart Z 0‖ ^ 2 = (yPart Z 0 0 - xPart Z 0 0) ^ 2 := by
      rw [norm_sub_rev, show ‖xPart Z 0 - yPart Z 0‖ = yPart Z 0 0 - xPart Z 0 0 by linarith]
    have hny1 : ‖yPart Z 1 - xPart Z 0‖ ^ 2 = (yPart Z 1 0 - xPart Z 0 0) ^ 2 := by
      rw [norm_sub_rev, show ‖xPart Z 0 - yPart Z 1‖ = yPart Z 1 0 - xPart Z 0 0 by linarith]
    rw [norm_sq_pt2D_sub] at hny0 hny1
    have hsq0 : (yPart Z 0 1 - xPart Z 0 1) ^ 2 = 0 := by linarith
    have hsq1 : (yPart Z 1 1 - xPart Z 0 1) ^ 2 = 0 := by linarith
    have hy0_1 : yPart Z 0 1 = 6 := by linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)]
    have hy1_1 : yPart Z 1 1 = 6 := by linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)]
    have hy0_Icc : yPart Z 0 0 ∈ Set.Icc (-3 : ℝ) (-1) := by
      have h := mem_Icc_of_ball_6 (by simpa using hmem.2 0) hy0_1; norm_num at h; exact h
    have hy1_Icc : yPart Z 1 0 ∈ Set.Icc (1 : ℝ) 3 := by
      have h := mem_Icc_of_ball_6 (by simpa using hmem.2 1) hy1_1; norm_num at h; exact h
    refine ⟨by rw [← pt2D_eta (xPart Z 0), hx0_0, hx0_1],
      by rw [← pt2D_eta (xPart Z 1), hx1_0, hx1_1],
      ⟨yPart Z 0 0, hy0_Icc, by rw [← hy0_1]; exact (pt2D_eta _).symm⟩,
      ⟨yPart Z 1 0, hy1_Icc, by rw [← hy1_1]; exact (pt2D_eta _).symm⟩⟩
  · rintro ⟨hx0, hx1, ⟨c₁, hc₁, hy0⟩, ⟨c₂, hc₂, hy1⟩⟩
    obtain ⟨hmem, hval⟩ := multSol_char_mem_feasible hx0 hx1 hc₁ hy0 hc₂ hy1
    refine isHeronSolution_iff.mpr ⟨hmem, fun W hW ↦ ?_⟩
    change heronObjective 2 2 Z ≤ heronObjective 2 2 W
    rw [hval, heronObjective_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    linarith [multSol_pair_ge_eight hW 0, multSol_pair_ge_eight hW 1]

/-- Every optimal solution to the symmetric four-disc problem attains objective value `16`. -/
theorem heronObjective_multSol_eq {Z : HeronVec 2 2 2}
    (hZ : IsHeronSolution multSolFeasible multSolTarget Z) : heronObjective 2 2 Z = 16 := by
  obtain ⟨hx0, hx1, ⟨c₁, hc₁, hy0⟩, ⟨c₂, hc₂, hy1⟩⟩ := isHeronSolution_multSol_iff.mp hZ
  exact (multSol_char_mem_feasible hx0 hx1 hc₁ hy0 hc₂ hy1).2

/-- The symmetric four-disc configuration admits infinitely many optimal solutions. -/
theorem infinite_isHeronSolution_multSol :
    {Z | IsHeronSolution multSolFeasible multSolTarget Z}.Infinite := by
  let g : ℝ → HeronVec 2 2 2 :=
    fun c ↦ mkHeronVec ![pt2D (-4) 6, pt2D 4 6] ![pt2D c 6, pt2D 2 6]
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    simpa [g] using congrArg (fun Z ↦ yPart Z 0 0) hab
  have hsub : g '' Set.Icc (-3 : ℝ) (-1) ⊆
      {Z | IsHeronSolution multSolFeasible multSolTarget Z} := by
    rintro _ ⟨c, hc, rfl⟩
    change IsHeronSolution multSolFeasible multSolTarget (g c)
    rw [isHeronSolution_multSol_iff]
    exact ⟨rfl, rfl, ⟨c, hc, rfl⟩, ⟨2, by norm_num, rfl⟩⟩
  exact ((Set.Icc_infinite (by norm_num : (-3 : ℝ) < -1)).image hg_inj.injOn).mono hsub

end MultipleSolutionsExample

/-! ### 3. Hyperplane separation, boundary behavior, and uniqueness -/

section Uniqueness

/-- Weak hyperplane separation between feasible sets `S` and target sets `C`. -/
def HyperplaneSeparates {n k m : ℕ} (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ∃ α : ℝ,
    (∀ i : Fin k, ∀ x ∈ S i, ⟪w, x⟫_ℝ ≤ α) ∧ (∀ j : Fin m, ∀ y ∈ C j, α ≤ ⟪w, y⟫_ℝ)

theorem hyperplaneSeparates_def {n k m : ℕ} (S : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (C : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    HyperplaneSeparates S C = (∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ∃ α : ℝ,
      (∀ i : Fin k, ∀ x ∈ S i, ⟪w, x⟫_ℝ ≤ α) ∧ (∀ j : Fin m, ∀ y ∈ C j, α ≤ ⟪w, y⟫_ℝ)) := rfl

theorem hyperplaneSeparates_iff {n k m : ℕ} {S : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    {C : Fin m → Set (EuclideanSpace ℝ (Fin n))} :
    HyperplaneSeparates S C ↔ ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ∃ α : ℝ,
      (∀ i : Fin k, ∀ x ∈ S i, ⟪w, x⟫_ℝ ≤ α) ∧ (∀ j : Fin m, ∀ y ∈ C j, α ≤ ⟪w, y⟫_ℝ) := Iff.rfl

private lemma hyperplaneSeparates_symm {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (h : HyperplaneSeparates S C) : HyperplaneSeparates C S := by
  obtain ⟨w, hw, α, hS, hC⟩ := h
  refine ⟨-w, neg_ne_zero.mpr hw, -α, fun j y hy ↦ ?_, fun i x hx ↦ ?_⟩
  · rw [inner_neg_left, neg_le_neg_iff]; exact hC j y hy
  · rw [inner_neg_left, neg_le_neg_iff]; exact hS i x hx

/-- The symmetric four-disc configuration admits no separating hyperplane between `multSolFeasible`
and `multSolTarget`. -/
theorem not_hyperplaneSeparates_multSol : ¬ HyperplaneSeparates multSolFeasible multSolTarget := by
  rintro ⟨w, hw, α, hS, hC⟩
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : EuclideanSpace ℝ (Fin 2) := (‖w‖⁻¹) • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnw.le), inv_mul_cancel₀ hnw.ne']
  have hu_inner : ⟪w, u⟫_ℝ = ‖w‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hnw.ne']
  have hle0 := hS 0 (pt2D (-6) 6 + (2 : ℝ) • u) (by
    rw [multSolFeasible_zero, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num), hu_norm]; norm_num)
  have hle1 := hS 1 (pt2D 6 6 + (2 : ℝ) • u) (by
    rw [multSolFeasible_one, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num), hu_norm]; norm_num)
  have hge0 := hC 0 (pt2D (-2) 6 - u) (by
    rw [multSolTarget_zero, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      hu_norm])
  rw [inner_add_right, real_inner_smul_right, hu_inner] at hle0 hle1
  rw [inner_sub_right, hu_inner] at hge0
  have hcomb : pt2D (-2) 6 = (2 / 3 : ℝ) • pt2D (-6) 6 + (1 / 3 : ℝ) • pt2D 6 6 := by
    ext i; fin_cases i <;> simp <;> norm_num
  have hlin : ⟪w, pt2D (-2) 6⟫_ℝ =
      (2 / 3 : ℝ) * ⟪w, pt2D (-6) 6⟫_ℝ + (1 / 3 : ℝ) * ⟪w, pt2D 6 6⟫_ℝ := by
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

private lemma inner_lt_of_mem_interior_of_forall_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} {w : H} (hw : w ≠ 0) {α : ℝ} (hΩ : ∀ z ∈ Ω, ⟪w, z⟫_ℝ ≤ α)
    {x : H} (hx : x ∈ interior Ω) : ⟪w, x⟫_ℝ < α := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let t : ℝ := r / (2 * ‖w‖)
  have ht_pos : 0 < t := by positivity
  have hball : x + t • w ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le, show t * ‖w‖ = r / 2 by dsimp [t]; field_simp [hnw.ne']]
    linarith
  have hle := hΩ (x + t • w) (hr hball)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  linarith [mul_pos ht_pos (sq_pos_of_pos hnw)]

private lemma eq_zero_of_mem_normalCone_of_mem_interior {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Set H} {x v : H} (hx : x ∈ interior Ω) (hv : v ∈ Optimization.normalCone Ω x) :
    v = 0 := by
  by_contra hv0
  exact lt_irrefl _ <| inner_lt_of_mem_interior_of_forall_inner_le hv0
    (fun z hz ↦ by
      have := (Optimization.mem_normalCone_iff.mp hv).2 z hz
      rw [inner_sub_right] at this; linarith)
    hx

private lemma hyperplane_negGrad_inner_pos {n m : ℕ} (hm : 0 < m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : Fin m → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) {α : ℝ}
    (hΩ : ∀ z ∈ Ω, ⟪w, z⟫_ℝ ≤ α) (hy : ∀ j : Fin m, α ≤ ⟪w, y j⟫_ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior Ω) :
    (∀ j : Fin m, x ≠ y j) ∧ 0 < ⟪w, ∑ j : Fin m, (‖x - y j‖⁻¹) • (y j - x)⟫_ℝ := by
  have hlt := inner_lt_of_mem_interior_of_forall_inner_le hw hΩ hx
  have hpair : ∀ j : Fin m, 0 < ⟪w, y j - x⟫_ℝ := fun j ↦ by rw [inner_sub_right]; linarith [hy j]
  have hne : ∀ j : Fin m, x ≠ y j := fun j heq ↦ by
    have hp := hpair j; rw [heq, sub_self, inner_zero_right] at hp; exact lt_irrefl 0 hp
  refine ⟨hne, ?_⟩
  rw [inner_sum]
  refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hne j)))) (hpair j)

/-- Interior nonvanishing of the sum of unit difference vectors (`Boundary_Remarks`): if `0 < m`,
a hyperplane separates `S₁` from singleton target points `{y j}`, and `x ∈ interior S₁`, then
`x ≠ y j` for every `j` and `∑ j, ‖x - y j‖⁻¹ • (x - y j) ≠ 0`. -/
theorem sum_unitDiff_ne_zero_of_mem_interior {n m : ℕ} (hm : 0 < m)
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} {y : Fin m → EuclideanSpace ℝ (Fin n)}
    (hsep : HyperplaneSeparates (fun _ : Fin 1 ↦ S₁) (fun j ↦ {y j}))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior S₁) :
    (∀ j : Fin m, x ≠ y j) ∧ ∑ j : Fin m, (‖x - y j‖⁻¹) • (x - y j) ≠ 0 := by
  obtain ⟨w, hw, α, hS, hC⟩ := hsep
  obtain ⟨hne, hpos⟩ := hyperplane_negGrad_inner_pos hm hw (hS 0)
    (fun j ↦ hC j (y j) (Set.mem_singleton (y j))) hx
  refine ⟨hne, fun hzero ↦ ?_⟩
  have hneg : (∑ j : Fin m, (‖x - y j‖⁻¹) • (y j - x)) = 0 := by
    have hrew : (∑ j : Fin m, (‖x - y j‖⁻¹) • (y j - x)) =
        -(∑ j : Fin m, (‖x - y j‖⁻¹) • (x - y j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
    rw [hrew, hzero, neg_zero]
  rw [hneg, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- Forward implication of the hyperplane boundary remark (`Boundary_Remarks`): if `0 < m`, a
hyperplane separates `S₁` from singleton target points `{y j}`, and `x` satisfies the normal-cone
optimality condition `-(∑ j, ‖x - y j‖⁻¹ • (x - y j)) ∈ normalCone S₁ x`, then
`x ∈ frontier S₁`. -/
theorem boundary_remark_forward {n m : ℕ} (hm : 0 < m)
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} {y : Fin m → EuclideanSpace ℝ (Fin n)}
    (hsep : HyperplaneSeparates (fun _ : Fin 1 ↦ S₁) (fun j ↦ {y j}))
    {x : EuclideanSpace ℝ (Fin n)}
    (hN : -(∑ j : Fin m, (‖x - y j‖⁻¹) • (x - y j)) ∈ Optimization.normalCone S₁ x) :
    x ∈ frontier S₁ := by
  refine ⟨subset_closure (Optimization.mem_normalCone_iff.mp hN).1, fun hx_int ↦ ?_⟩
  obtain ⟨w, hw, α, hS, hC⟩ := hsep
  have hsum_pos := (hyperplane_negGrad_inner_pos hm hw (hS 0)
    (fun j ↦ hC j (y j) (Set.mem_singleton (y j))) hx_int).2
  have hrew : (∑ j : Fin m, (‖x - y j‖⁻¹) • (y j - x)) =
      -(∑ j : Fin m, (‖x - y j‖⁻¹) • (x - y j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
  rw [hrew, eq_zero_of_mem_normalCone_of_mem_interior hx_int hN, inner_zero_right] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-- Counterexample showing that the converse direction of the hyperplane boundary remark
(`Boundary_Remarks`) fails: on the unit disc `S₁ = closedBall (pt2D 0 0) 1 ⊂ ℝ²` with two
singleton targets `{(2, 1), (2, -1)}` strictly separated from `S₁` by `x₁ = 3 / 2`, the boundary
point `x = (-1, 0) ∈ frontier S₁` does not satisfy the normal-cone inclusion. -/
theorem not_neg_sum_mem_normalCone_of_mem_frontier :
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (pt2D 0 0) 1
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2D 2 1, pt2D 2 (-1)]
    let x : EuclideanSpace ℝ (Fin 2) := pt2D (-1) 0
    S₁.Nonempty ∧ IsClosed S₁ ∧ StrictConvex ℝ S₁ ∧
      HyperplaneSeparates (fun _ : Fin 1 ↦ S₁) (fun j ↦ {y j}) ∧ x ∈ frontier S₁ ∧
      -(∑ j : Fin 2, (‖x - y j‖⁻¹) • (x - y j)) ∉ Optimization.normalCone S₁ x := by
  intro S₁ y x
  have hzero : pt2D 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> rfl
  have hw : pt2D 1 0 ≠ 0 := fun h ↦ by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have hsep : HyperplaneSeparates (fun _ : Fin 1 ↦ S₁) (fun j ↦ {y j}) := by
    refine ⟨pt2D 1 0, hw, (3 / 2 : ℝ), fun _ z hz ↦ ?_, fun j z hz ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hsq : (z 0) ^ 2 ≤ 1 ^ 2 := by
        have h := sq_le_sq' (by linarith [norm_nonneg (z - pt2D 0 0)]) hz
        rw [norm_sq_pt2D_sub, pt2D_apply_zero, pt2D_apply_one, sub_zero, sub_zero] at h
        linarith [sq_nonneg (z 1)]
      have hz0 : z 0 ≤ 1 := (abs_le_of_sq_le_sq' hsq zero_le_one).2
      simp only [PiLp.inner_apply, Fin.sum_univ_two, pt2D_apply_zero, pt2D_apply_one,
        RCLike.inner_apply, conj_trivial, mul_one, mul_zero, add_zero]
      linarith
    · rw [Set.mem_singleton_iff.mp hz]
      fin_cases j <;>
        simp [y, PiLp.inner_apply, Fin.sum_univ_two, pt2D_apply_zero, pt2D_apply_one] <;>
        norm_num
  have hx_fr : x ∈ frontier S₁ := by
    dsimp [S₁]
    rw [hzero, frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x]
  have hnot : -(∑ j : Fin 2, (‖x - y j‖⁻¹) • (x - y j)) ∉ Optimization.normalCone S₁ x := by
    intro hN
    have hmem0 : pt2D 0 0 ∈ S₁ := Metric.mem_closedBall_self zero_le_one
    have hle := (Optimization.mem_normalCone_iff.mp hN).2 (pt2D 0 0) hmem0
    have hnorm0 : ‖x - y 0‖ = Real.sqrt 10 := by
      have hsq : ‖x - y 0‖ ^ 2 = 10 := by
        rw [norm_sq_pt2D_sub]; simp [x, y]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have hnorm1 : ‖x - y 1‖ = Real.sqrt 10 := by
      have hsq : ‖x - y 1‖ ^ 2 = 10 := by
        rw [norm_sq_pt2D_sub]; simp [x, y]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [Fin.sum_univ_two, hnorm0, hnorm1, inner_neg_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left] at hle
    have hin0 : ⟪x - y 0, pt2D 0 0 - x⟫_ℝ = -3 := by
      simp [x, y, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    have hin1 : ⟪x - y 1, pt2D 0 0 - x⟫_ℝ = -3 := by
      simp [x, y, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
    rw [hin0, hin1] at hle
    have hpos : 0 < (Real.sqrt 10)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    linarith
  exact ⟨Metric.nonempty_closedBall.mpr zero_le_one, Metric.isClosed_closedBall,
    strictConvex_closedBall ℝ _ 1, hsep, hx_fr, hnot⟩

private lemma exists_descent_update_left {n k m : ℕ} (hm : 0 < m)
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hsep : HyperplaneSeparates S C) {Z : HeronVec n k m}
    (hZ : Z ∈ heronFeasibleSet S C) {i₀ : Fin k} (hi₀ : xPart Z i₀ ∈ interior (S i₀)) :
    ∃ W ∈ heronFeasibleSet S C, heronObjective k m W < heronObjective k m Z := by
  obtain ⟨w, hw, α, hS, hC⟩ := hsep
  let x₀ := xPart Z i₀
  let d : EuclideanSpace ℝ (Fin n) := ∑ j : Fin m, (‖x₀ - yPart Z j‖⁻¹) • (yPart Z j - x₀)
  obtain ⟨hne, hd_pos⟩ := hyperplane_negGrad_inner_pos hm hw (hS i₀)
    (fun j ↦ hC j (yPart Z j) ((mem_heronFeasibleSet_iff.mp hZ).2 j)) hi₀
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have : ⟪w, d⟫_ℝ = 0 := by rw [h0, inner_zero_right]
    linarith [hd_pos]
  let g : ℝ → ℝ := fun t ↦ ∑ j : Fin m, ‖(x₀ + t • d) - yPart Z j‖
  have hderiv_j : ∀ j : Fin m, HasDerivAt (fun t : ℝ ↦ ‖(x₀ + t • d) - yPart Z j‖)
      ⟪(‖x₀ - yPart Z j‖⁻¹) • (x₀ - yPart Z j), d⟫_ℝ 0 := fun j ↦ by
    let u := x₀ - yPart Z j
    let q : ℝ → ℝ := fun t ↦ ‖u‖ ^ 2 + 2 * ⟪u, d⟫_ℝ * t + ‖d‖ ^ 2 * t ^ 2
    have hq_eq : ∀ t : ℝ, ‖(x₀ + t • d) - yPart Z j‖ = Real.sqrt (q t) := fun t ↦ by
      rw [show (x₀ + t • d) - yPart Z j = u + t • d by dsimp [u]; abel,
        ← Real.sqrt_sq (norm_nonneg (u + t • d)), norm_add_sq_real, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_smul_right]; congr 1; dsimp [q]; ring
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne j))
    have hq_deriv : HasDerivAt q (2 * ⟪u, d⟫_ℝ) 0 := by
      simpa [q] using ((hasDerivAt_const 0 (‖u‖ ^ 2)).fun_add
        ((hasDerivAt_id 0).const_mul (2 * ⟪u, d⟫_ℝ))).fun_add
        ((hasDerivAt_pow 2 0).const_mul (‖d‖ ^ 2))
    have hval : 2 * ⟪u, d⟫_ℝ / (2 * Real.sqrt (q 0)) = ⟪(‖u‖⁻¹) • u, d⟫_ℝ := by
      rw [show Real.sqrt (q 0) = ‖u‖ by dsimp [q]; simp [Real.sqrt_sq (norm_nonneg u)],
        real_inner_smul_left]; field_simp [hnu]
    rw [funext hq_eq, ← hval]; simpa [div_eq_inv_mul] using hq_deriv.sqrt (by dsimp [q]; simp [hnu])
  have hg_deriv : HasDerivAt g (-(‖d‖ ^ 2)) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hderiv_j j
    have hsum_eq : (∑ j : Fin m, ⟪(‖x₀ - yPart Z j‖⁻¹) • (x₀ - yPart Z j), d⟫_ℝ) = -(‖d‖ ^ 2) := by
      rw [← sum_inner, ← real_inner_self_eq_norm_sq, ← inner_neg_left]
      congr 1; dsimp [d]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
    rwa [hsum_eq] at hsum
  have ht_mem : ∀ᶠ t in 𝓝 (0 : ℝ), x₀ + t • d ∈ interior (S i₀) :=
    (by fun_prop : Continuous fun t : ℝ ↦ x₀ + t • d).continuousAt.eventually_mem
      (by simpa using isOpen_interior.mem_nhds hi₀)
  have ht_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), (g t - g 0) / t < 0 := by
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := ({(0 : ℝ)}ᶜ))
        fun _ (ht : (0 : ℝ) < _) ↦ ne_of_gt ht)
    have hneg : -(‖d‖ ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
    exact (hlim.eventually (eventually_lt_nhds hneg)).mono
      fun t ht ↦ by simpa [slope_def_field, div_eq_inv_mul] using ht
  obtain ⟨t, ht_pos, ht_int, ht_dec⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((ht_mem.filter_mono nhdsWithin_le_nhds).and ht_slope)).exists
  have hgt : g t < g 0 := by
    have hmul := mul_neg_of_neg_of_pos ht_dec ht_pos
    rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul; linarith
  let W : HeronVec n k m := mkHeronVec (Function.update (xPart Z) i₀ (x₀ + t • d)) (yPart Z)
  refine ⟨W, mem_heronFeasibleSet_iff.mpr
    ⟨fun i ↦ ?_, fun j ↦ by simp [W, (mem_heronFeasibleSet_iff.mp hZ).2 j]⟩, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simpa [W] using interior_subset ht_int
    · simpa [W, hi] using (mem_heronFeasibleSet_iff.mp hZ).1 i
  · rw [heronObjective_def, heronObjective_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, by simpa [W, g] using hgt⟩
    by_cases hi : i = i₀
    · subst hi; simpa [W, g] using hgt.le
    · simp [W, hi]

/-- **Boundary descent lemma** (`boundary_lemma`): if `0 < k`, `0 < m`, `S` and `C` are separated by
a hyperplane, and a feasible point `Z` has at least one component `xPart Z i ∈ interior (S i)` or
`yPart Z j ∈ interior (C j)`, then there exists a feasible `W` with strictly smaller objective
`heronObjective k m W < heronObjective k m Z`. Closedness and convexity of the sets are not
required. -/
theorem exists_lt_heronObjective_of_mem_interior {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hk : 0 < k) (hm : 0 < m) (hsep : HyperplaneSeparates S C) {Z : HeronVec n k m}
    (hZ : Z ∈ heronFeasibleSet S C)
    (hint : (∃ i : Fin k, xPart Z i ∈ interior (S i)) ∨
      (∃ j : Fin m, yPart Z j ∈ interior (C j))) :
    ∃ W ∈ heronFeasibleSet S C, heronObjective k m W < heronObjective k m Z := by
  rcases hint with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · exact exists_descent_update_left hm hsep hZ hi₀
  · obtain ⟨W', hW'_mem, hW'_lt⟩ := exists_descent_update_left hk (hyperplaneSeparates_symm hsep)
      (mem_heronFeasibleSet_swapHeronVec.mpr hZ) (i₀ := j₀) hj₀
    refine ⟨swapHeronVec W', mem_heronFeasibleSet_swapHeronVec.mpr hW'_mem, ?_⟩
    rw [heronObjective_swapHeronVec W', ← heronObjective_swapHeronVec Z]; exact hW'_lt

/-- Reduced-problem interior descent: if `0 < m`, `C` consists of nonempty closed convex sets
separated from `S₁` by a hyperplane, and `x ∈ interior S₁`, then some `x' ∈ S₁` satisfies
`heronReducedObjective C x' < heronReducedObjective C x`. -/
theorem exists_lt_heronReducedObjective_of_mem_interior {n m : ℕ} (hm : 0 < m)
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hsep : HyperplaneSeparates (fun _ : Fin 1 ↦ S₁) C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior S₁) :
    ∃ x' ∈ S₁, heronReducedObjective C x' < heronReducedObjective C x := by
  let S : Fin 1 → Set (EuclideanSpace ℝ (Fin n)) := fun _ ↦ S₁
  let Z : HeronVec n 1 m := mkHeronVec (fun _ ↦ x) (fun j ↦ Optimization.metricProj (C j) x)
  have hZ_mem : Z ∈ heronFeasibleSet S C := mem_heronFeasibleSet_iff.mpr
    ⟨fun _ ↦ interior_subset hx,
      fun j ↦ Optimization.metricProj_mem (hC_ne j) (hC_cl j) (hC_cv j) x⟩
  obtain ⟨W, hW_mem, hW_lt⟩ := exists_lt_heronObjective_of_mem_interior zero_lt_one hm hsep hZ_mem
    (Or.inl ⟨0, hx⟩)
  have hW_eq : W = mkHeronVec (fun _ ↦ xPart W 0) (yPart W) :=
    heronVec_eq_iff.mpr ⟨fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  have hW_mem' := mem_heronFeasibleSet_iff.mp hW_mem
  refine ⟨xPart W 0, hW_mem'.1 0, ?_⟩
  calc heronReducedObjective C (xPart W 0)
      ≤ heronObjective 1 m (mkHeronVec (fun _ ↦ xPart W 0) (yPart W)) :=
        heronReducedObjective_le_heronObjective_one (xPart W 0) hW_mem'.2
    _ = heronObjective 1 m W := by rw [← hW_eq]
    _ < heronObjective 1 m Z := hW_lt
    _ = heronReducedObjective C x := heronObjective_one_metricProj_eq hC_ne hC_cl hC_cv x

/-- Every interior point `x ∈ interior S₁` has strictly greater reduced Heron objective than any
minimizer `xStar` on `S₁` under hyperplane separation (`Boundary_Remarks`). -/
theorem boundary_remark_interior_gt {n m : ℕ} (hm : 0 < m)
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hsep : HyperplaneSeparates (fun _ : Fin 1 ↦ S₁) C)
    {xStar x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (heronReducedObjective C) S₁ xStar) (hx : x ∈ interior S₁) :
    heronReducedObjective C xStar < heronReducedObjective C x := by
  obtain ⟨x', hx', hlt⟩ :=
    exists_lt_heronReducedObjective_of_mem_interior hm hC_ne hC_cl hC_cv hsep hx
  exact lt_of_le_of_lt (hmin hx') hlt

/-- Every minimizer `xStar ∈ S₁` of `heronReducedObjective C` lies on `frontier S₁` under
hyperplane separation when `0 < m` (`Boundary_Remarks`). -/
theorem mem_frontier_of_isMinOn_heronReducedObjective {n m : ℕ} (hm : 0 < m)
    {S₁ : Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_cv : ∀ j : Fin m, Convex ℝ (C j))
    (hsep : HyperplaneSeparates (fun _ : Fin 1 ↦ S₁) C)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ S₁)
    (hmin : IsMinOn (heronReducedObjective C) S₁ xStar) :
    xStar ∈ frontier S₁ :=
  ⟨subset_closure hxStar,
    fun hx_int ↦ lt_irrefl _ (boundary_remark_interior_gt hm hC_ne hC_cl hC_cv hsep hmin hx_int)⟩

/-- **Uniqueness of optimal solutions** (`thm:uniqueness` for `eq:(k,m)HeronProblem`): if `0 < k`,
`0 < m`, every `S i` and `C j` is strictly convex, and `S` and `C` are separated by a hyperplane,
then any two optimal solutions coincide. Closedness is not required for uniqueness when solutions
exist. -/
theorem uniqueness_of_isHeronSolution {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hk : 0 < k) (hm : 0 < m) (hS_scv : ∀ i : Fin k, StrictConvex ℝ (S i))
    (hC_scv : ∀ j : Fin m, StrictConvex ℝ (C j))
    (hsep : HyperplaneSeparates S C) {Z W : HeronVec n k m}
    (hZ : IsHeronSolution S C Z) (hW : IsHeronSolution S C W) : Z = W := by
  by_contra hne
  rw [isHeronSolution_iff] at hZ hW
  let M : HeronVec n k m := (1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • W
  have hM_mem : M ∈ heronFeasibleSet S C :=
    (convex_heronFeasibleSet (fun i ↦ (hS_scv i).convex) (fun j ↦ (hC_scv j).convex))
      hZ.1 hW.1 (by norm_num) (by norm_num) (by norm_num)
  have hcomp : (∃ i : Fin k, xPart Z i ≠ xPart W i) ∨ (∃ j : Fin m, yPart Z j ≠ yPart W j) := by
    by_contra hnone; push Not at hnone; exact hne (heronVec_eq_iff.mpr hnone)
  have hZ_mem := mem_heronFeasibleSet_iff.mp hZ.1
  have hW_mem := mem_heronFeasibleSet_iff.mp hW.1
  have hM_int : (∃ i : Fin k, xPart M i ∈ interior (S i)) ∨
      (∃ j : Fin m, yPart M j ∈ interior (C j)) := by
    rcases hcomp with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨i, ?_⟩
      simpa [M] using hS_scv i (hZ_mem.1 i) (hW_mem.1 i) hi (by norm_num) (by norm_num)
        (by norm_num)
    · refine Or.inr ⟨j, ?_⟩
      simpa [M] using hC_scv j (hZ_mem.2 j) (hW_mem.2 j) hj (by norm_num) (by norm_num)
        (by norm_num)
  obtain ⟨M', hM'_mem, hM'_lt⟩ := exists_lt_heronObjective_of_mem_interior hk hm hsep hM_mem hM_int
  have hZ_le_M' : heronObjective k m Z ≤ heronObjective k m M' := hZ.2 hM'_mem
  have hW_eq_Z : heronObjective k m W = heronObjective k m Z := le_antisymm (hW.2 hZ.1) (hZ.2 hW.1)
  have hcv := (convexOn_heronObjective (n := n) k m).2 (Set.mem_univ Z) (Set.mem_univ W)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcv
  linarith [hcv]

/-- **Existence and uniqueness** (`thm:existence` and `thm:uniqueness` for `eq:(k,m)HeronProblem`)
of the optimal solution to the generalized `(k, m)`-Heron problem when `0 < k`, `0 < m`, all sets
are nonempty, closed, and strictly convex, at least one set is bounded, and `S` and `C` are
separated by a hyperplane. -/
theorem existsUnique_isHeronSolution {n k m : ℕ}
    {S : Fin k → Set (EuclideanSpace ℝ (Fin n))} {C : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hk : 0 < k) (hm : 0 < m)
    (hS_ne : ∀ i : Fin k, (S i).Nonempty) (hS_cl : ∀ i : Fin k, IsClosed (S i))
    (hS_scv : ∀ i : Fin k, StrictConvex ℝ (S i))
    (hC_ne : ∀ j : Fin m, (C j).Nonempty) (hC_cl : ∀ j : Fin m, IsClosed (C j))
    (hC_scv : ∀ j : Fin m, StrictConvex ℝ (C j)) (hsep : HyperplaneSeparates S C)
    (hbdd : (∃ i : Fin k, Bornology.IsBounded (S i)) ∨
      (∃ j : Fin m, Bornology.IsBounded (C j))) :
    ∃! Z : HeronVec n k m, IsHeronSolution S C Z := by
  obtain ⟨Z, hZ⟩ := exists_isHeronSolution hS_ne hS_cl hC_ne hC_cl hbdd
  exact ⟨Z, hZ, fun W hW ↦ uniqueness_of_isHeronSolution hk hm hS_scv hC_scv hsep hW hZ⟩

private def hyperbolaBranch (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 1 ≤ s * p 1 ∧ 1 ≤ p 0 * (s * p 1 - 1)}

private lemma isClosed_hyperbolaBranch (s : ℝ) : IsClosed (hyperbolaBranch s) := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le continuous_const (continuous_const.mul hc1)).inter
      (isClosed_le continuous_const (hc0.mul ((continuous_const.mul hc1).sub continuous_const))))

private lemma strictConvex_hyperbolaBranch {s : ℝ} (hs : s ≠ 0) :
    StrictConvex ℝ (hyperbolaBranch s) := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := PiLp.continuous_apply 2 _ 1
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | 0 < q 0 ∧ 1 < s * q 1 ∧ 1 < q 0 * (s * q 1 - 1)}
  have hU_open : IsOpen U := (isOpen_lt continuous_const hc0).inter
    ((isOpen_lt continuous_const (continuous_const.mul hc1)).inter
      (isOpen_lt continuous_const (hc0.mul ((continuous_const.mul hc1).sub continuous_const))))
  have hU_sub : U ⊆ interior (hyperbolaBranch s) :=
    interior_maximal (fun _ hq ↦ ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩) hU_open
  intro p hp q hq hpq a b ha hb hab
  refine hU_sub ?_
  have hpos : ∀ r ∈ hyperbolaBranch s, 0 < r 0 ∧ 1 < s * r 1 := fun r ⟨hr0, hr1, hm⟩ ↦
    ⟨lt_of_le_of_ne hr0 fun h0 ↦ by rw [← h0, zero_mul] at hm; norm_num at hm,
     lt_of_le_of_ne hr1 fun h1 ↦ by rw [← h1, sub_self, mul_zero] at hm; norm_num at hm⟩
  obtain ⟨hp0, hp1⟩ := hpos p hp; obtain ⟨hq0, hq1⟩ := hpos q hq
  have hup : 1 / p 0 ≤ s * p 1 - 1 := (div_le_iff₀ hp0).mpr (by linarith [hp.2.2])
  have huq : 1 / q 0 ≤ s * q 1 - 1 := (div_le_iff₀ hq0).mpr (by linarith [hq.2.2])
  refine ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity,
    by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show s * (a * p 1 + b * q 1) - 1 = a * (s * p 1 - 1) + b * (s * q 1 - 1) by
    linear_combination hab]
  by_cases h0eq : p 0 = q 0
  · have h1ne : s * p 1 ≠ s * q 1 := fun h1 ↦
      hpq (by rw [← pt2D_eta p, ← pt2D_eta q, h0eq, mul_left_cancel₀ hs h1])
    have h1sum : 1 / p 0 = a * (1 / p 0) + b * (1 / p 0) := by linear_combination -(1 / p 0) * hab
    have hq_le : 1 / p 0 ≤ s * q 1 - 1 := h0eq ▸ huq
    have hlt_avg : 1 / p 0 < a * (s * p 1 - 1) + b * (s * q 1 - 1) := by
      rcases lt_or_gt_of_ne h1ne with hlt | hgt <;> nlinarith
    rw [show a * p 0 + b * q 0 = p 0 by rw [← h0eq]; linear_combination p 0 * hab]
    calc (1 : ℝ) = p 0 * (1 / p 0) := by field_simp [hp0.ne']
      _ < p 0 * (a * (s * p 1 - 1) + b * (s * q 1 - 1)) := mul_lt_mul_of_pos_left hlt_avg hp0
  · have hlow : a * (1 / p 0) + b * (1 / q 0) ≤ a * (s * p 1 - 1) + b * (s * q 1 - 1) := by
      nlinarith
    have h1sq : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    have hid : (a * p 0 + b * q 0) * (a * (1 / p 0) + b * (1 / q 0)) - 1 =
        a * b * (p 0 - q 0) ^ 2 / (p 0 * q 0) := by
      field_simp [hp0.ne', hq0.ne']; linear_combination p 0 * q 0 * h1sq
    have hne0 : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr h0eq
    have hdiff_pos : 0 < a * b * (p 0 - q 0) ^ 2 / (p 0 * q 0) := by positivity
    exact lt_of_lt_of_le (by linarith [hid]) (mul_le_mul_of_nonneg_left hlow (by positivity))

/-- Counterexample showing that without boundedness of at least one constraint set, strict
convexity and strict hyperplane separation of nonempty closed sets in `ℝ²` (`k = 2`, `m = 2`) do
not guarantee existence of an optimal solution (`thm:uniqueness`). -/
theorem exists_strictlyConvex_hyperplaneSeparated_no_isHeronSolution :
    ∃ (S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, (S i).Nonempty) ∧ (∀ i, IsClosed (S i)) ∧ (∀ i, StrictConvex ℝ (S i)) ∧
      (∀ j, (C j).Nonempty) ∧ (∀ j, IsClosed (C j)) ∧ (∀ j, StrictConvex ℝ (C j)) ∧
      HyperplaneSeparates S C ∧ (∀ i j, Disjoint (S i) (C j)) ∧
      ¬ ∃ Z, IsHeronSolution S C Z := by
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ hyperbolaBranch 1
  let C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ hyperbolaBranch (-1)
  have hsep : HyperplaneSeparates S C := by
    refine ⟨pt2D 0 (-1), fun h0 ↦ by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0, 0, ?_, ?_⟩
    · intro _ p hp; simp only [PiLp.inner_apply, Fin.sum_univ_two, pt2D_apply_zero, pt2D_apply_one,
        RCLike.inner_apply, conj_trivial]; linarith [hp.2.1]
    · intro _ q hq; simp only [PiLp.inner_apply, Fin.sum_univ_two, pt2D_apply_zero, pt2D_apply_one,
        RCLike.inner_apply, conj_trivial]; linarith [hq.2.1]
  refine ⟨S, C, fun _ ↦ ⟨pt2D 1 2, by simp [S, hyperbolaBranch]; norm_num⟩,
    fun _ ↦ isClosed_hyperbolaBranch 1, fun _ ↦ strictConvex_hyperbolaBranch one_ne_zero,
    fun _ ↦ ⟨pt2D 1 (-2), by simp [C, hyperbolaBranch]; norm_num⟩,
    fun _ ↦ isClosed_hyperbolaBranch (-1), fun _ ↦ strictConvex_hyperbolaBranch (by norm_num),
    hsep, fun _ _ ↦ Set.disjoint_left.mpr fun p hpS hpC ↦ by linarith [hpS.2.1, hpC.2.1], ?_⟩
  rintro ⟨Z, hZ⟩
  rw [isHeronSolution_iff] at hZ
  have hZ_mem := mem_heronFeasibleSet_iff.mp hZ.1
  have hterm : ∀ (i : Fin 2) (j : Fin 2), 2 < ‖xPart Z i - yPart Z j‖ := fun i j ↦ by
    have hxi : 1 < xPart Z i 1 := lt_of_le_of_ne (by linarith [(hZ_mem.1 i).2.1]) fun h1 ↦ by
      have hm := (hZ_mem.1 i).2.2; rw [← h1, one_mul, sub_self, mul_zero] at hm; norm_num at hm
    have hyj : yPart Z j 1 ≤ -1 := by linarith [(hZ_mem.2 j).2.1]
    have hsq : (xPart Z i 1 - yPart Z j 1) ^ 2 ≤ ‖xPart Z i - yPart Z j‖ ^ 2 := by
      rw [norm_sq_pt2D_sub]; linarith [sq_nonneg (xPart Z i 0 - yPart Z j 0)]
    linarith [le_of_sq_le_sq hsq (norm_nonneg _)]
  have hobj_gt : 8 < heronObjective 2 2 Z := by
    rw [heronObjective_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    linarith [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
  let t : ℝ := 16 / (heronObjective 2 2 Z - 8)
  have ht_pos : 0 < t := div_pos (by norm_num) (by linarith)
  let W : HeronVec 2 2 2 := mkHeronVec (fun _ ↦ pt2D t (1 + 1 / t)) (fun _ ↦ pt2D t (-1 - 1 / t))
  have hW_mem : W ∈ heronFeasibleSet S C := by
    have hinv : 0 < 1 / t := by positivity
    rw [mem_heronFeasibleSet_iff]
    refine ⟨fun _ ↦ ⟨ht_pos.le, ?_, ?_⟩, fun _ ↦ ⟨ht_pos.le, ?_, ?_⟩⟩
    · simp only [W, xPart_mkHeronVec, pt2D_apply_one]; linarith
    · change 1 ≤ t * (1 * (1 + 1 / t) - 1); ring_nf; rw [mul_inv_cancel₀ ht_pos.ne']
    · simp only [W, yPart_mkHeronVec, pt2D_apply_one]; linarith
    · change 1 ≤ t * ((-1) * (-1 - 1 / t) - 1); ring_nf; rw [mul_inv_cancel₀ ht_pos.ne']
  have hW_val : heronObjective 2 2 W = 8 + 8 / t := by
    rw [heronObjective_mkHeronVec]
    have hpair : ‖pt2D t (1 + 1 / t) - pt2D t (-1 - 1 / t)‖ = 2 + 2 / t := by
      have hx_eq : pt2D t (1 + 1 / t) - pt2D t (-1 - 1 / t) = pt2D 0 (2 + 2 / t) := by
        ext i; fin_cases i
        · simp
        · simp; ring
      rw [hx_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, pt2D_apply_zero, pt2D_apply_one,
        norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_of_nonneg (by positivity),
        Real.sqrt_sq (by positivity)]
    simp only [Fin.sum_univ_two, hpair]
    ring
  have hW_lt : heronObjective 2 2 W < heronObjective 2 2 Z := by
    rw [hW_val]
    have hdiv : 8 / t = (heronObjective 2 2 Z - 8) / 2 := by
      dsimp [t]; field_simp [show heronObjective 2 2 Z - 8 ≠ 0 by linarith]; ring
    linarith
  exact (hZ.2 hW_mem).not_gt hW_lt

private lemma hyperplaneSeparates_fourUnitDiscs :
    HyperplaneSeparates
      (![Metric.closedBall (pt2D (-2) 3) 1, Metric.closedBall (pt2D 2 3) 1] :
        Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (![Metric.closedBall (pt2D (-2) (-3)) 1, Metric.closedBall (pt2D 2 (-3)) 1] :
        Fin 2 → Set (EuclideanSpace ℝ (Fin 2))) := by
  have hy_bound : ∀ {c d : ℝ} {p : EuclideanSpace ℝ (Fin 2)},
      p ∈ Metric.closedBall (pt2D c d) 1 → d - 1 ≤ p 1 ∧ p 1 ≤ d + 1 := by
    intro c d p hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    have hsq := sq_le_sq' (by linarith [norm_nonneg (p - pt2D c d)]) hp
    rw [norm_sq_pt2D_sub, pt2D_apply_zero, pt2D_apply_one] at hsq
    have hsq1 : (p 1 - d) ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (p 0 - c)]
    have habs := abs_le_of_sq_le_sq' hsq1 zero_le_one
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  refine ⟨pt2D 0 (-1), fun h0 ↦ by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0, 0, ?_, ?_⟩
  · intro i p hp
    have hp1 : 2 ≤ p 1 := by
      fin_cases i
      · exact by linarith [(hy_bound (by simpa using hp)).1]
      · exact by linarith [(hy_bound (by simpa using hp)).1]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, pt2D_apply_zero, pt2D_apply_one,
      RCLike.inner_apply, conj_trivial]
    linarith
  · intro j q hq
    have hq1 : q 1 ≤ -2 := by
      fin_cases j
      · exact by linarith [(hy_bound (by simpa using hq)).2]
      · exact by linarith [(hy_bound (by simpa using hq)).2]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, pt2D_apply_zero, pt2D_apply_one,
      RCLike.inner_apply, conj_trivial]
    linarith

/-- Non-degenerate joint-hypothesis witness (`n = 2, k = 2, m = 2`) for
`existsUnique_isHeronSolution`: four unit discs separated by the horizontal line `y = 0`
satisfy all hypotheses and admit a unique optimal solution. -/
theorem existsUnique_isHeronSolution_witness :
    let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (pt2D (-2) 3) 1, Metric.closedBall (pt2D 2 3) 1]
    let C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (pt2D (-2) (-3)) 1, Metric.closedBall (pt2D 2 (-3)) 1]
    (∀ i, (S i).Nonempty) ∧ (∀ i, IsClosed (S i)) ∧ (∀ i, StrictConvex ℝ (S i)) ∧
      (∀ j, (C j).Nonempty) ∧ (∀ j, IsClosed (C j)) ∧ (∀ j, StrictConvex ℝ (C j)) ∧
      HyperplaneSeparates S C ∧ (∃ i, Bornology.IsBounded (S i)) ∧
      ∃! Z : HeronVec 2 2 2, IsHeronSolution S C Z := by
  intro S C
  have hS_ne : ∀ i, (S i).Nonempty := fun i ↦ by
    fin_cases i <;> exact Metric.nonempty_closedBall.mpr zero_le_one
  have hS_cl : ∀ i, IsClosed (S i) := fun i ↦ by
    fin_cases i <;> exact Metric.isClosed_closedBall
  have hS_scv : ∀ i, StrictConvex ℝ (S i) := fun i ↦ by
    fin_cases i <;> exact strictConvex_closedBall ℝ _ _
  have hC_ne : ∀ j, (C j).Nonempty := fun j ↦ by
    fin_cases j <;> exact Metric.nonempty_closedBall.mpr zero_le_one
  have hC_cl : ∀ j, IsClosed (C j) := fun j ↦ by
    fin_cases j <;> exact Metric.isClosed_closedBall
  have hC_scv : ∀ j, StrictConvex ℝ (C j) := fun j ↦ by
    fin_cases j <;> exact strictConvex_closedBall ℝ _ _
  have hsep : HyperplaneSeparates S C := hyperplaneSeparates_fourUnitDiscs
  have hbdd : ∃ i, Bornology.IsBounded (S i) := ⟨0, Metric.isBounded_closedBall⟩
  exact ⟨hS_ne, hS_cl, hS_scv, hC_ne, hC_cl, hC_scv, hsep, hbdd,
    existsUnique_isHeronSolution zero_lt_two zero_lt_two hS_ne hS_cl hS_scv hC_ne hC_cl hC_scv
      hsep (Or.inl hbdd)⟩

/-- Non-degenerate joint-hypothesis witness (`n = 2, k = 2, m = 2`) for
`exists_lt_heronObjective_of_mem_interior`: at the tuple of disc centers `Z₀` (whose
components lie in the interiors of the respective unit discs), hyperplane separation yields a
feasible `W` with strictly smaller interaction cost. -/
theorem boundary_descent_interior_witness :
    let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (pt2D (-2) 3) 1, Metric.closedBall (pt2D 2 3) 1]
    let C : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (pt2D (-2) (-3)) 1, Metric.closedBall (pt2D 2 (-3)) 1]
    let Z₀ : HeronVec 2 2 2 :=
      mkHeronVec ![pt2D (-2) 3, pt2D 2 3] ![pt2D (-2) (-3), pt2D 2 (-3)]
    HyperplaneSeparates S C ∧ Z₀ ∈ heronFeasibleSet S C ∧
      xPart Z₀ 0 ∈ interior (S 0) ∧
      ∃ W ∈ heronFeasibleSet S C, heronObjective 2 2 W < heronObjective 2 2 Z₀ := by
  intro S C Z₀
  have hsep : HyperplaneSeparates S C := hyperplaneSeparates_fourUnitDiscs
  have hZ₀ : Z₀ ∈ heronFeasibleSet S C := mem_heronFeasibleSet_iff.mpr ⟨
    fun i ↦ by fin_cases i <;> exact Metric.mem_closedBall_self zero_le_one,
    fun j ↦ by fin_cases j <;> exact Metric.mem_closedBall_self zero_le_one⟩
  have hint : xPart Z₀ 0 ∈ interior (S 0) := by
    change pt2D (-2) 3 ∈ interior (Metric.closedBall (pt2D (-2) 3) 1)
    rw [interior_closedBall _ one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  exact ⟨hsep, hZ₀, hint,
    exists_lt_heronObjective_of_mem_interior zero_lt_two zero_lt_two hsep hZ₀ (Or.inl ⟨0, hint⟩)⟩

end Uniqueness

end Papers.arxiv_2601_11555
