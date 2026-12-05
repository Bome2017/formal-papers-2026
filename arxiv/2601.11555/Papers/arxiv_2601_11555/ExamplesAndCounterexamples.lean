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
public import Papers.arxiv_2601_11555.ExistenceAndUniqueness
public import Papers.arxiv_2601_11555.OptimalityConditions
public import Papers.arxiv_2601_11555.ProjectedSubgradientAlgorithm

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Numerical Examples and Concrete Verification in `ℝ²` and `ℝ³`

Formalization of Section 5 (`sec:numerical-example`, `ex:2D_Heron`, and `ex:psa_3d`) of
Triloki Nath, Manohar Choudhary, and Ram K. Pandey, *A Generalized `(k, m)` Heron Problem:
Optimality Conditions and Algorithm* (`arXiv:2601.11555v1`), proved under standard Lean axioms:

1. **Axis-aligned boxes `boxSet`**: closed convex bounded hypercubes in `EuclideanSpace ℝ (Fin n)`.
2. **Two-dimensional `(4, 3)`-Heron configuration (`ex:2D_Heron`)**: four unit discs in `ℝ²`
   centered at `(8, 9)`, `(2, 9)`, `(-2, 12)`, `(-7, 8)` and three unit-half-side squares centered
   at `(4, 2)`, `(6, 12)`, `(-3, 6)`, proving nonemptiness, closedness, convexity, boundedness,
   pairwise disjointness, existence of an optimal solution satisfying `(O1)`–`(O3)`, convergence
   of the Projected Subgradient Algorithm with harmonic step size `1 / (t + 1)`, and finite-step
   termination.
3. **Three-dimensional `(3, 2)`-Heron configuration (`ex:psa_3d`)**: three unit spheres in `ℝ³`
   centered at `(-3, 1, 2)`, `(1, 4, 4)`, `(4, 1, 2)` and two unit-half-side cubes centered at
   `(-3, -1, -2)` and `(3, -3, -2)`, proving strict hyperplane separation (`z = 0`), existence of
   an optimal solution satisfying `(O1)`–`(O3)`, convergence of the Projected Subgradient Algorithm
   with harmonic step size `1 / (t + 1)`, and finite-step termination.

## Main declarations

- `Papers.arxiv_2601_11555.boxSet`, `boxSet_def`, `mem_boxSet_iff`, `nonempty_boxSet`,
  `isClosed_boxSet`, `convex_boxSet`, `isBounded_boxSet`.
- `Papers.arxiv_2601_11555.ex2DFeasible`, `ex2DTarget`, `disjoint_ex2DFeasible_ex2DTarget`,
  `paper_ex2D_init_x1_not_mem`, `paper_ex2D_opt_x1_not_mem`, `ex2DInit`, `ex2DInit_def`,
  `ex2DInit_mem`, `ex2DInit_mem_frontier`, `exists_isHeronSolution_and_psa_convergence_ex2D`,
  `exists_isHeronSolution_and_psa_convergence_ex2D_init`.
- `Papers.arxiv_2601_11555.pt3D`, `ex3DFeasible`, `ex3DTarget`,
  `disjoint_ex3DFeasible_ex3DTarget`, `hyperplaneSeparates_ex3D`,
  `paper_ex3D_init_x2_not_mem`, `ex3DInit`, `ex3DInit_def`, `ex3DInit_mem`,
  `ex3DInit_mem_frontier`, `ex3DInit_x1_mem_frontier`,
  `exists_isHeronSolution_and_psa_convergence_ex3D`,
  `exists_isHeronSolution_and_psa_convergence_ex3D_init`.

## Source correspondence

Formalizes Section 5 (`ex:2D_Heron` and `ex:psa_3d`, lines 1075–1206) of
`km-Heron-Manuscript-upload.tex` (`arXiv:2601.11555v1`).

## Formalization notes

Two arithmetic discrepancies in the printed points of Section 5 (`km-Heron-Manuscript-upload.tex`,
`arXiv:2601.11555v1`) are refuted and repaired:
- In `ex:2D_Heron` (lines 1078–1088), the printed initial point `x₁⁽⁰⁾ = (9, 5)` lies outside
  `S₁ = B̄((8, 9), 1)` since `‖(9, 5) - (8, 9)‖² = 17 > 1` (`paper_ex2D_init_x1_not_mem`), and
  the printed optimal point `x₁* = (7.0399, 5.2796)` likewise lies outside `S₁`
  (`paper_ex2D_opt_x1_not_mem`); `ex2DInit` repairs `x₁⁽⁰⁾` to
  `(9, 9) ∈ frontier (ex2DFeasible 0)` while keeping the remaining six initial points exact
  (`ex2DInit_mem`, `ex2DInit_mem_frontier`).
- In `ex:psa_3d` (lines 1141–1145), the printed initial point `x₂⁽⁰⁾ = (-1, 4, 5)` lies outside
  `S₂ = B̄((1, 4, 4), 1)` since `‖(-1, 4, 5) - (1, 4, 4)‖² = 5 > 1`
  (`paper_ex3D_init_x2_not_mem`); `ex3DInit` repairs `x₂⁽⁰⁾` to
  `(1, 4, 5) ∈ frontier (ex3DFeasible 1)` while keeping the remaining four initial points exact
  (`ex3DInit_mem`, `ex3DInit_mem_frontier`, `ex3DInit_x1_mem_frontier`).
-/

@[expose] public section

namespace Papers.arxiv_2601_11555

open Filter Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Axis-aligned hypercubes in Euclidean space -/

section BoxSet

/-- Closed `ℓ∞`-ball (hypercube of half-side length `r`) centered at `c` in
`EuclideanSpace ℝ (Fin n)`. -/
def boxSet {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |x i - c i| ≤ r}

theorem boxSet_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    boxSet c r = {x | ∀ i : Fin n, |x i - c i| ≤ r} := rfl

@[simp, grind =]
theorem mem_boxSet_iff {n : ℕ} {c x : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    x ∈ boxSet c r ↔ ∀ i : Fin n, |x i - c i| ≤ r := Iff.rfl

theorem nonempty_boxSet {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    (boxSet c r).Nonempty :=
  ⟨c, fun i ↦ by simpa using hr⟩

theorem isClosed_boxSet {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsClosed (boxSet c r) := by
  have heq : boxSet c r = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i - c i| ≤ r} := by
    ext x; simp [boxSet_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i - c i|) :=
    ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs
  exact isClosed_le hcont continuous_const

theorem convex_boxSet {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Convex ℝ (boxSet c r) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcomb : a * x i + b * y i - c i = a * (x i - c i) + b * (y i - c i) := by
    calc a * x i + b * y i - c i
        = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
      _ = a * (x i - c i) + b * (y i - c i) := by ring
  rw [hcomb]
  calc
    |a * (x i - c i) + b * (y i - c i)|
      ≤ |a * (x i - c i)| + |b * (y i - c i)| := abs_add_le _ _
    _ = a * |x i - c i| + b * |y i - c i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add
        (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = r := by linear_combination r * hab

theorem isBounded_boxSet {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Bornology.IsBounded (boxSet c r) := by
  let R : ℝ := Real.sqrt ((n : ℝ) * (max r 0) ^ 2)
  refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ + R, fun x hx ↦ ?_⟩
  have hdiff : ‖x - c‖ ≤ R := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin n, (x i - c i) ^ 2 ≤ (max r 0) ^ 2 := fun i ↦ by
      have habs : |x i - c i| ≤ max r 0 := (hx i).trans (le_max_left r 0)
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i - c i)]) habs
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp)
  have htri := norm_add_le c (x - c)
  rw [add_sub_cancel] at htri
  linarith

private lemma abs_sub_le_one_of_mem_closedBall {n : ℕ} {p c : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ Metric.closedBall c 1) (k : Fin n) : |p k - c k| ≤ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hp
  have hsq : (p k - c k) ^ 2 ≤ 1 ^ 2 := by
    have h1 : (p k - c k) ^ 2 ≤ ‖p - c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun i : Fin n ↦ ((p - c) i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    exact h1.trans (sq_le_sq' (by linarith [norm_nonneg (p - c)]) hp)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)

private lemma disjoint_closedBall_boxSet_of_sep {n : ℕ} {c₁ c₂ : EuclideanSpace ℝ (Fin n)}
    (k : Fin n) (hsep : 2 < |c₁ k - c₂ k|) :
    Disjoint (Metric.closedBall c₁ 1) (boxSet c₂ 1) := by
  refine Set.disjoint_left.mpr fun p hpS hpC ↦ ?_
  have hxk := abs_le.mp (abs_sub_le_one_of_mem_closedBall hpS k)
  have hyk := abs_le.mp (hpC k)
  rw [lt_abs] at hsep
  rcases hsep with hgt | hlt <;> linarith

private lemma mem_frontier_boxSet_one_of_abs_eq_one {n : ℕ}
    {x c : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet c 1) (k : Fin n)
    (hk : |x k - c k| = 1) : x ∈ frontier (boxSet c 1) := by
  refine ⟨subset_closure hx, fun hx_int ↦ ?_⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  let s : ℝ := if 0 ≤ x k - c k then 1 else -1
  have hs_abs : |s| = 1 := by
    by_cases hnonneg : 0 ≤ x k - c k
    · simp [s, hnonneg]
    · simp [s, hnonneg]
  have hs_mul : s * (x k - c k) = 1 := by
    by_cases hnonneg : 0 ≤ x k - c k
    · simpa [s, hnonneg, abs_of_nonneg hnonneg] using hk
    · have hneg : x k - c k < 0 := lt_of_not_ge hnonneg
      simpa [s, hnonneg, abs_of_neg hneg] using hk
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let y : EuclideanSpace ℝ (Fin n) := x + (δ * s) • EuclideanSpace.single k (1 : ℝ)
  have hsingle_norm : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [EuclideanSpace.single]
    exact le_antisymm (le_of_sq_le_sq (by linarith) zero_le_one)
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hsingle_norm,
      Real.norm_eq_abs, abs_mul, hs_abs, mul_one, mul_one, abs_of_pos hδ_pos]
    dsimp [δ]
    linarith
  have hy_box : y ∈ boxSet c 1 := hr hy_ball
  have hyk : |y k - c k| ≤ 1 := hy_box k
  have hdiff : y k - c k = (x k - c k) + δ * s := by
    simp [y, EuclideanSpace.single]
    ring
  have hmul_eq : s * (y k - c k) = 1 + δ := by
    rw [hdiff, mul_add, hs_mul]
    have hs_sq : s * s = 1 := by
      by_cases hnonneg : 0 ≤ x k - c k <;> simp [s, hnonneg]
    calc 1 + s * (δ * s) = 1 + δ * (s * s) := by ring
      _ = 1 + δ := by rw [hs_sq, mul_one]
  have habs_ge : 1 + δ ≤ |y k - c k| := by
    calc 1 + δ = s * (y k - c k) := hmul_eq.symm
      _ ≤ |s * (y k - c k)| := le_abs_self _
      _ = |s| * |y k - c k| := abs_mul _ _
      _ = |y k - c k| := by rw [hs_abs, one_mul]
  linarith

end BoxSet

/-! ### 2. Two-dimensional `(4, 3)`-Heron problem in `ℝ²` (`ex:2D_Heron`) -/

section Example2D

/-- Four unit-disc feasible sets in `ℝ²` centered at `(8, 9)`, `(2, 9)`, `(-2, 12)`, and
`(-7, 8)`. -/
noncomputable def ex2DFeasible : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![Metric.closedBall (pt2D 8 9) 1, Metric.closedBall (pt2D 2 9) 1,
    Metric.closedBall (pt2D (-2) 12) 1, Metric.closedBall (pt2D (-7) 8) 1]

theorem ex2DFeasible_def :
    ex2DFeasible = ![Metric.closedBall (pt2D 8 9) 1, Metric.closedBall (pt2D 2 9) 1,
      Metric.closedBall (pt2D (-2) 12) 1, Metric.closedBall (pt2D (-7) 8) 1] := rfl

@[simp] theorem ex2DFeasible_zero : ex2DFeasible 0 = Metric.closedBall (pt2D 8 9) 1 := rfl
@[simp] theorem ex2DFeasible_one : ex2DFeasible 1 = Metric.closedBall (pt2D 2 9) 1 := rfl
@[simp] theorem ex2DFeasible_two : ex2DFeasible 2 = Metric.closedBall (pt2D (-2) 12) 1 := rfl
@[simp] theorem ex2DFeasible_three : ex2DFeasible 3 = Metric.closedBall (pt2D (-7) 8) 1 := rfl

/-- Three unit-half-side square target sets in `ℝ²` centered at `(4, 2)`, `(6, 12)`, and
`(-3, 6)`. -/
def ex2DTarget : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
  ![boxSet (pt2D 4 2) 1, boxSet (pt2D 6 12) 1, boxSet (pt2D (-3) 6) 1]

theorem ex2DTarget_def :
    ex2DTarget = ![boxSet (pt2D 4 2) 1, boxSet (pt2D 6 12) 1, boxSet (pt2D (-3) 6) 1] := rfl

@[simp] theorem ex2DTarget_zero : ex2DTarget 0 = boxSet (pt2D 4 2) 1 := rfl
@[simp] theorem ex2DTarget_one : ex2DTarget 1 = boxSet (pt2D 6 12) 1 := rfl
@[simp] theorem ex2DTarget_two : ex2DTarget 2 = boxSet (pt2D (-3) 6) 1 := rfl

theorem nonempty_ex2DFeasible (i : Fin 4) : (ex2DFeasible i).Nonempty := by
  fin_cases i <;> simp [Metric.nonempty_closedBall]

theorem isClosed_ex2DFeasible (i : Fin 4) : IsClosed (ex2DFeasible i) := by
  fin_cases i <;> exact Metric.isClosed_closedBall

theorem convex_ex2DFeasible (i : Fin 4) : Convex ℝ (ex2DFeasible i) := by
  fin_cases i <;> exact convex_closedBall _ _

theorem strictConvex_ex2DFeasible (i : Fin 4) : StrictConvex ℝ (ex2DFeasible i) := by
  fin_cases i <;> exact strictConvex_closedBall ℝ _ _

theorem isBounded_ex2DFeasible (i : Fin 4) : Bornology.IsBounded (ex2DFeasible i) := by
  fin_cases i <;> exact Metric.isBounded_closedBall

theorem nonempty_ex2DTarget (j : Fin 3) : (ex2DTarget j).Nonempty := by
  fin_cases j <;> exact nonempty_boxSet _ zero_le_one

theorem isClosed_ex2DTarget (j : Fin 3) : IsClosed (ex2DTarget j) := by
  fin_cases j <;> exact isClosed_boxSet _ _

theorem convex_ex2DTarget (j : Fin 3) : Convex ℝ (ex2DTarget j) := by
  fin_cases j <;> exact convex_boxSet _ _

theorem isBounded_ex2DTarget (j : Fin 3) : Bornology.IsBounded (ex2DTarget j) := by
  fin_cases j <;> exact isBounded_boxSet _ _

/-- All feasible discs `ex2DFeasible i` and target squares `ex2DTarget j` are pairwise
disjoint. -/
theorem disjoint_ex2DFeasible_ex2DTarget (i : Fin 4) (j : Fin 3) :
    Disjoint (ex2DFeasible i) (ex2DTarget j) := by
  fin_cases i <;> fin_cases j
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 1 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 1 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 1 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 1 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)
  · exact disjoint_closedBall_boxSet_of_sep 0 (by simp; norm_num)

/-- Concrete verification of existence, first-order optimality conditions `(O1)`–`(O3)`, and
Projected Subgradient Algorithm convergence (with step size `1 / (t + 1)`) for the
two-dimensional `(4, 3)`-Heron configuration. -/
theorem exists_isHeronSolution_and_psa_convergence_ex2D
    {Z₀ : HeronVec 2 4 3} (hZ₀ : Z₀ ∈ heronFeasibleSet ex2DFeasible ex2DTarget) :
    (∃ ZStar : HeronVec 2 4 3, IsHeronSolution ex2DFeasible ex2DTarget ZStar ∧
      ∃ (nS : Fin 4 → EuclideanSpace ℝ (Fin 2)) (nC : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        (∀ i : Fin 4, nS i ∈ Optimization.normalCone (ex2DFeasible i) (xPart ZStar i)) ∧
        (∀ j : Fin 3, nC j ∈ Optimization.normalCone (ex2DTarget j) (yPart ZStar j)) ∧
        (∀ i : Fin 4,
          (∑ j : Fin 3, (‖xPart ZStar i - yPart ZStar j‖⁻¹) •
            (xPart ZStar i - yPart ZStar j)) + nS i = 0) ∧
        (∀ j : Fin 3,
          (∑ i : Fin 4, (‖yPart ZStar j - xPart ZStar i‖⁻¹) •
            (yPart ZStar j - xPart ZStar i)) + nC j = 0) ∧
        (∑ i : Fin 4, nS i + ∑ j : Fin 3, nC j = 0)) ∧
    (let α : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
     let Z : ℕ → HeronVec 2 4 3 := psaAlgoSeq ex2DFeasible ex2DTarget α Z₀
     (∀ t : ℕ, Z t ∈ heronFeasibleSet ex2DFeasible ex2DTarget) ∧
     (∃ ZBar : HeronVec 2 4 3, IsHeronSolution ex2DFeasible ex2DTarget ZBar ∧
       Tendsto (heronBestValue 4 3 Z) atTop (𝓝 (heronObjective 4 3 ZBar)) ∧
       Tendsto (fun t ↦ heronObjective 4 3 (Z t)) atTop (𝓝 (heronObjective 4 3 ZBar)) ∧
       Tendsto Z atTop (𝓝 ZBar)) ∧
     ∀ {ε : ℝ}, 0 < ε →
       ∃ t : ℕ, |heronObjective 4 3 (Z (t + 1)) - heronObjective 4 3 (Z t)| < ε) := by
  obtain ⟨ZStar, hZStar⟩ := exists_isHeronSolution nonempty_ex2DFeasible isClosed_ex2DFeasible
    nonempty_ex2DTarget isClosed_ex2DTarget (Or.inl ⟨0, isBounded_ex2DFeasible 0⟩)
  have hopt := (isHeronSolution_iff_normalCone convex_ex2DFeasible convex_ex2DTarget
    disjoint_ex2DFeasible_ex2DTarget hZStar.1).mp hZStar
  refine ⟨⟨ZStar, hZStar, hopt⟩, ?_⟩
  intro α Z
  obtain ⟨hbest, hobj, ZBar, hZBar, hZ_lim⟩ := psa_convergence_of_isHeronSolution
    isClosed_ex2DFeasible convex_ex2DFeasible isClosed_ex2DTarget convex_ex2DTarget
    hZStar (isPsaSeq_psaAlgoSeq α hZ₀) invSucc_pos not_summable_invSucc summable_invSucc_sq
  have hZBar_val : heronObjective 4 3 ZBar = heronObjective 4 3 ZStar :=
    le_antisymm (hZBar.2 hZStar.1) (hZStar.2 hZBar.1)
  refine ⟨psaAlgoSeq_mem α isClosed_ex2DFeasible convex_ex2DFeasible
      isClosed_ex2DTarget convex_ex2DTarget hZ₀,
    ⟨ZBar, hZBar, hZBar_val ▸ hbest, hZBar_val ▸ hobj, hZ_lim⟩, fun hε ↦ ?_⟩
  exact psaAlgoSeq_finite_stop_of_summable_sq isClosed_ex2DFeasible convex_ex2DFeasible
    isClosed_ex2DTarget convex_ex2DTarget hZ₀ summable_invSucc_sq hε

/-- The initial point `(9, 5)` printed in the two-dimensional example (`ex:2D_Heron`,
`km-Heron-Manuscript-upload.tex`, lines 1078–1081) is infeasible for the stated unit disc
`S₁ = B̄((8, 9), 1)` since `‖(9, 5) - (8, 9)‖² = 17 > 1`. -/
theorem paper_ex2D_init_x1_not_mem : pt2D 9 5 ∉ ex2DFeasible 0 := by
  rw [ex2DFeasible_zero, Metric.mem_closedBall, dist_eq_norm, not_le]
  have hsq : (1 : ℝ) ^ 2 < ‖pt2D 9 5 - pt2D 8 9‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, pt2D_apply_zero, pt2D_apply_one]
    norm_num
  nlinarith [norm_nonneg (pt2D 9 5 - pt2D 8 9)]

/-- The printed optimal point `x₁* = (7.0399, 5.2796)` in the two-dimensional example
(`ex:2D_Heron`, `km-Heron-Manuscript-upload.tex`, line 1087) also lies outside
`S₁ = B̄((8, 9), 1)` since `‖(7.0399, 5.2796) - (8, 9)‖² = 14.76316817 > 1`. -/
theorem paper_ex2D_opt_x1_not_mem : pt2D (70399 / 10000) (52796 / 10000) ∉ ex2DFeasible 0 := by
  rw [ex2DFeasible_zero, Metric.mem_closedBall, dist_eq_norm, not_le]
  have hsq : (1 : ℝ) ^ 2 < ‖pt2D (70399 / 10000) (52796 / 10000) - pt2D 8 9‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, pt2D_apply_zero, pt2D_apply_one]
    norm_num
  nlinarith [norm_nonneg (pt2D (70399 / 10000) (52796 / 10000) - pt2D 8 9)]

/-- Boundary-feasible initial configuration `Z₀ ∈ A` for `ex:2D_Heron`, repairing `x₁⁽⁰⁾` to
`(9, 9) ∈ frontier (ex2DFeasible 0)` while keeping all other six paper initial points exact. -/
def ex2DInit : HeronVec 2 4 3 :=
  mkHeronVec ![pt2D 9 9, pt2D 2 10, pt2D (-2) 13, pt2D (-8) 8]
    ![pt2D 5 1, pt2D 7 13, pt2D (-4) 5]

theorem ex2DInit_def :
    ex2DInit =
      mkHeronVec ![pt2D 9 9, pt2D 2 10, pt2D (-2) 13, pt2D (-8) 8]
        ![pt2D 5 1, pt2D 7 13, pt2D (-4) 5] := rfl

private lemma pt2D_mem_closedBall_one {x y cx cy : ℝ}
    (h : (x - cx) ^ 2 + (y - cy) ^ 2 ≤ 1) :
    pt2D x y ∈ Metric.closedBall (pt2D cx cy) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, pt2D_apply_zero, pt2D_apply_one]
  linarith

private lemma pt2D_mem_frontier_closedBall_one {x y cx cy : ℝ}
    (h : (x - cx) ^ 2 + (y - cy) ^ 2 = 1) :
    pt2D x y ∈ frontier (Metric.closedBall (pt2D cx cy) 1) := by
  rw [frontier_closedBall (pt2D cx cy) one_ne_zero, Metric.mem_sphere, dist_eq_norm]
  refine le_antisymm (le_of_sq_le_sq ?_ zero_le_one) (le_of_sq_le_sq ?_ (norm_nonneg _)) <;>
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, pt2D_apply_zero, pt2D_apply_one]
      linarith

private lemma pt2D_mem_boxSet_one {x y cx cy : ℝ}
    (hx : |x - cx| ≤ 1) (hy : |y - cy| ≤ 1) :
    pt2D x y ∈ boxSet (pt2D cx cy) 1 := by
  intro k
  fin_cases k
  · simpa using hx
  · simpa using hy

theorem ex2DInit_mem : ex2DInit ∈ heronFeasibleSet ex2DFeasible ex2DTarget := by
  refine mem_heronFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact pt2D_mem_closedBall_one (by norm_num)
    · exact pt2D_mem_closedBall_one (by norm_num)
    · exact pt2D_mem_closedBall_one (by norm_num)
    · exact pt2D_mem_closedBall_one (by norm_num)
  · fin_cases j
    · exact pt2D_mem_boxSet_one (by norm_num) (by norm_num)
    · exact pt2D_mem_boxSet_one (by norm_num) (by norm_num)
    · exact pt2D_mem_boxSet_one (by norm_num) (by norm_num)

/-- Every component of `ex2DInit` lies on the topological boundary (`frontier`) of its respective
feasible or target set in `ex:2D_Heron`. -/
theorem ex2DInit_mem_frontier :
    (∀ i : Fin 4, xPart ex2DInit i ∈ frontier (ex2DFeasible i)) ∧
      (∀ j : Fin 3, yPart ex2DInit j ∈ frontier (ex2DTarget j)) := by
  have hmem := mem_heronFeasibleSet_iff.mp ex2DInit_mem
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact pt2D_mem_frontier_closedBall_one (by norm_num)
    · exact pt2D_mem_frontier_closedBall_one (by norm_num)
    · exact pt2D_mem_frontier_closedBall_one (by norm_num)
    · exact pt2D_mem_frontier_closedBall_one (by norm_num)
  · fin_cases j
    · exact mem_frontier_boxSet_one_of_abs_eq_one (hmem.2 0) 0 (by simp [ex2DInit]; norm_num)
    · exact mem_frontier_boxSet_one_of_abs_eq_one (hmem.2 1) 0 (by simp [ex2DInit]; norm_num)
    · exact mem_frontier_boxSet_one_of_abs_eq_one (hmem.2 2) 0 (by simp [ex2DInit]; norm_num)

/-- Unconditional existence, first-order optimality conditions `(O1)`–`(O3)`, and Projected
Subgradient Algorithm convergence for `ex:2D_Heron` initialized at `ex2DInit`. -/
theorem exists_isHeronSolution_and_psa_convergence_ex2D_init :
    (∃ ZStar : HeronVec 2 4 3, IsHeronSolution ex2DFeasible ex2DTarget ZStar ∧
      ∃ (nS : Fin 4 → EuclideanSpace ℝ (Fin 2)) (nC : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        (∀ i : Fin 4, nS i ∈ Optimization.normalCone (ex2DFeasible i) (xPart ZStar i)) ∧
        (∀ j : Fin 3, nC j ∈ Optimization.normalCone (ex2DTarget j) (yPart ZStar j)) ∧
        (∀ i : Fin 4,
          (∑ j : Fin 3, (‖xPart ZStar i - yPart ZStar j‖⁻¹) •
            (xPart ZStar i - yPart ZStar j)) + nS i = 0) ∧
        (∀ j : Fin 3,
          (∑ i : Fin 4, (‖yPart ZStar j - xPart ZStar i‖⁻¹) •
            (yPart ZStar j - xPart ZStar i)) + nC j = 0) ∧
        (∑ i : Fin 4, nS i + ∑ j : Fin 3, nC j = 0)) ∧
    (let α : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
     let Z : ℕ → HeronVec 2 4 3 := psaAlgoSeq ex2DFeasible ex2DTarget α ex2DInit
     (∀ t : ℕ, Z t ∈ heronFeasibleSet ex2DFeasible ex2DTarget) ∧
     (∃ ZBar : HeronVec 2 4 3, IsHeronSolution ex2DFeasible ex2DTarget ZBar ∧
       Tendsto (heronBestValue 4 3 Z) atTop (𝓝 (heronObjective 4 3 ZBar)) ∧
       Tendsto (fun t ↦ heronObjective 4 3 (Z t)) atTop (𝓝 (heronObjective 4 3 ZBar)) ∧
       Tendsto Z atTop (𝓝 ZBar)) ∧
     ∀ {ε : ℝ}, 0 < ε →
       ∃ t : ℕ, |heronObjective 4 3 (Z (t + 1)) - heronObjective 4 3 (Z t)| < ε) :=
  exists_isHeronSolution_and_psa_convergence_ex2D ex2DInit_mem

end Example2D

/-! ### 3. Three-dimensional `(3, 2)`-Heron problem in `ℝ³` (`ex:psa_3d`) -/

section Example3D

/-- Three-dimensional Euclidean point constructor `(a, b, c)` in `EuclideanSpace ℝ (Fin 3)`. -/
def pt3D (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
theorem pt3D_def (a b c : ℝ) : pt3D a b c = WithLp.toLp 2 ![a, b, c] := rfl
@[simp, grind =] theorem pt3D_apply_zero (a b c : ℝ) : pt3D a b c 0 = a := rfl
@[simp, grind =] theorem pt3D_apply_one (a b c : ℝ) : pt3D a b c 1 = b := rfl
@[simp, grind =] theorem pt3D_apply_two (a b c : ℝ) : pt3D a b c 2 = c := rfl

/-- Three unit-sphere feasible sets in `ℝ³` centered at `(-3, 1, 2)`, `(1, 4, 4)`, and
`(4, 1, 2)`. -/
noncomputable def ex3DFeasible : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![Metric.closedBall (pt3D (-3) 1 2) 1, Metric.closedBall (pt3D 1 4 4) 1,
    Metric.closedBall (pt3D 4 1 2) 1]

theorem ex3DFeasible_def :
    ex3DFeasible = ![Metric.closedBall (pt3D (-3) 1 2) 1, Metric.closedBall (pt3D 1 4 4) 1,
      Metric.closedBall (pt3D 4 1 2) 1] := rfl

@[simp] theorem ex3DFeasible_zero : ex3DFeasible 0 = Metric.closedBall (pt3D (-3) 1 2) 1 := rfl
@[simp] theorem ex3DFeasible_one : ex3DFeasible 1 = Metric.closedBall (pt3D 1 4 4) 1 := rfl
@[simp] theorem ex3DFeasible_two : ex3DFeasible 2 = Metric.closedBall (pt3D 4 1 2) 1 := rfl

/-- Two unit-half-side cube target sets in `ℝ³` centered at `(-3, -1, -2)` and
`(3, -3, -2)`. -/
def ex3DTarget : Fin 2 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![boxSet (pt3D (-3) (-1) (-2)) 1, boxSet (pt3D 3 (-3) (-2)) 1]

theorem ex3DTarget_def :
    ex3DTarget = ![boxSet (pt3D (-3) (-1) (-2)) 1, boxSet (pt3D 3 (-3) (-2)) 1] := rfl

@[simp] theorem ex3DTarget_zero : ex3DTarget 0 = boxSet (pt3D (-3) (-1) (-2)) 1 := rfl
@[simp] theorem ex3DTarget_one : ex3DTarget 1 = boxSet (pt3D 3 (-3) (-2)) 1 := rfl

theorem nonempty_ex3DFeasible (i : Fin 3) : (ex3DFeasible i).Nonempty := by
  fin_cases i <;> simp [Metric.nonempty_closedBall]

theorem isClosed_ex3DFeasible (i : Fin 3) : IsClosed (ex3DFeasible i) := by
  fin_cases i <;> exact Metric.isClosed_closedBall

theorem convex_ex3DFeasible (i : Fin 3) : Convex ℝ (ex3DFeasible i) := by
  fin_cases i <;> exact convex_closedBall _ _

theorem strictConvex_ex3DFeasible (i : Fin 3) : StrictConvex ℝ (ex3DFeasible i) := by
  fin_cases i <;> exact strictConvex_closedBall ℝ _ _

theorem isBounded_ex3DFeasible (i : Fin 3) : Bornology.IsBounded (ex3DFeasible i) := by
  fin_cases i <;> exact Metric.isBounded_closedBall

theorem nonempty_ex3DTarget (j : Fin 2) : (ex3DTarget j).Nonempty := by
  fin_cases j <;> exact nonempty_boxSet _ zero_le_one

theorem isClosed_ex3DTarget (j : Fin 2) : IsClosed (ex3DTarget j) := by
  fin_cases j <;> exact isClosed_boxSet _ _

theorem convex_ex3DTarget (j : Fin 2) : Convex ℝ (ex3DTarget j) := by
  fin_cases j <;> exact convex_boxSet _ _

theorem isBounded_ex3DTarget (j : Fin 2) : Bornology.IsBounded (ex3DTarget j) := by
  fin_cases j <;> exact isBounded_boxSet _ _

/-- The horizontal plane `z = 0` strictly separates `ex3DFeasible` (`z ≥ 1`) from
`ex3DTarget` (`z ≤ -1`). -/
theorem hyperplaneSeparates_ex3D : HyperplaneSeparates ex3DFeasible ex3DTarget := by
  have hw : pt3D 0 0 (-1) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) h
  refine ⟨pt3D 0 0 (-1), hw, 0, fun i p hp ↦ ?_, fun j q hq ↦ ?_⟩
  · have hp2 : 1 ≤ p 2 := by
      fin_cases i
      · have h := abs_le.mp (abs_sub_le_one_of_mem_closedBall hp 2); simp at h; linarith
      · have h := abs_le.mp (abs_sub_le_one_of_mem_closedBall hp 2); simp at h; linarith
      · have h := abs_le.mp (abs_sub_le_one_of_mem_closedBall hp 2); simp at h; linarith
    simp only [PiLp.inner_apply, Fin.sum_univ_three, pt3D_apply_zero, pt3D_apply_one,
      pt3D_apply_two, RCLike.inner_apply, conj_trivial]
    linarith
  · have hq2 : q 2 ≤ -1 := by
      fin_cases j
      · have h := abs_le.mp (hq 2); simp at h; linarith
      · have h := abs_le.mp (hq 2); simp at h; linarith
    simp only [PiLp.inner_apply, Fin.sum_univ_three, pt3D_apply_zero, pt3D_apply_one,
      pt3D_apply_two, RCLike.inner_apply, conj_trivial]
    linarith

/-- All feasible spheres `ex3DFeasible i` and target cubes `ex3DTarget j` are pairwise
disjoint. -/
theorem disjoint_ex3DFeasible_ex3DTarget (i : Fin 3) (j : Fin 2) :
    Disjoint (ex3DFeasible i) (ex3DTarget j) := by
  fin_cases i <;> fin_cases j <;>
    exact disjoint_closedBall_boxSet_of_sep 2 (by simp; norm_num)

/-- Concrete verification of existence, first-order optimality conditions `(O1)`–`(O3)`, and
Projected Subgradient Algorithm convergence (with step size `1 / (t + 1)`) for the
three-dimensional `(3, 2)`-Heron configuration. -/
theorem exists_isHeronSolution_and_psa_convergence_ex3D
    {Z₀ : HeronVec 3 3 2} (hZ₀ : Z₀ ∈ heronFeasibleSet ex3DFeasible ex3DTarget) :
    (∃ ZStar : HeronVec 3 3 2, IsHeronSolution ex3DFeasible ex3DTarget ZStar ∧
      ∃ (nS : Fin 3 → EuclideanSpace ℝ (Fin 3)) (nC : Fin 2 → EuclideanSpace ℝ (Fin 3)),
        (∀ i : Fin 3, nS i ∈ Optimization.normalCone (ex3DFeasible i) (xPart ZStar i)) ∧
        (∀ j : Fin 2, nC j ∈ Optimization.normalCone (ex3DTarget j) (yPart ZStar j)) ∧
        (∀ i : Fin 3,
          (∑ j : Fin 2, (‖xPart ZStar i - yPart ZStar j‖⁻¹) •
            (xPart ZStar i - yPart ZStar j)) + nS i = 0) ∧
        (∀ j : Fin 2,
          (∑ i : Fin 3, (‖yPart ZStar j - xPart ZStar i‖⁻¹) •
            (yPart ZStar j - xPart ZStar i)) + nC j = 0) ∧
        (∑ i : Fin 3, nS i + ∑ j : Fin 2, nC j = 0)) ∧
    (let α : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
     let Z : ℕ → HeronVec 3 3 2 := psaAlgoSeq ex3DFeasible ex3DTarget α Z₀
     (∀ t : ℕ, Z t ∈ heronFeasibleSet ex3DFeasible ex3DTarget) ∧
     (∃ ZBar : HeronVec 3 3 2, IsHeronSolution ex3DFeasible ex3DTarget ZBar ∧
       Tendsto (heronBestValue 3 2 Z) atTop (𝓝 (heronObjective 3 2 ZBar)) ∧
       Tendsto (fun t ↦ heronObjective 3 2 (Z t)) atTop (𝓝 (heronObjective 3 2 ZBar)) ∧
       Tendsto Z atTop (𝓝 ZBar)) ∧
     ∀ {ε : ℝ}, 0 < ε →
       ∃ t : ℕ, |heronObjective 3 2 (Z (t + 1)) - heronObjective 3 2 (Z t)| < ε) := by
  obtain ⟨ZStar, hZStar⟩ := exists_isHeronSolution nonempty_ex3DFeasible isClosed_ex3DFeasible
    nonempty_ex3DTarget isClosed_ex3DTarget (Or.inl ⟨0, isBounded_ex3DFeasible 0⟩)
  have hopt := (isHeronSolution_iff_normalCone convex_ex3DFeasible convex_ex3DTarget
    disjoint_ex3DFeasible_ex3DTarget hZStar.1).mp hZStar
  refine ⟨⟨ZStar, hZStar, hopt⟩, ?_⟩
  intro α Z
  obtain ⟨hbest, hobj, ZBar, hZBar, hZ_lim⟩ := psa_convergence_of_isHeronSolution
    isClosed_ex3DFeasible convex_ex3DFeasible isClosed_ex3DTarget convex_ex3DTarget
    hZStar (isPsaSeq_psaAlgoSeq α hZ₀) invSucc_pos not_summable_invSucc summable_invSucc_sq
  have hZBar_val : heronObjective 3 2 ZBar = heronObjective 3 2 ZStar :=
    le_antisymm (hZBar.2 hZStar.1) (hZStar.2 hZBar.1)
  refine ⟨psaAlgoSeq_mem α isClosed_ex3DFeasible convex_ex3DFeasible
      isClosed_ex3DTarget convex_ex3DTarget hZ₀,
    ⟨ZBar, hZBar, hZBar_val ▸ hbest, hZBar_val ▸ hobj, hZ_lim⟩, fun hε ↦ ?_⟩
  exact psaAlgoSeq_finite_stop_of_summable_sq isClosed_ex3DFeasible convex_ex3DFeasible
    isClosed_ex3DTarget convex_ex3DTarget hZ₀ summable_invSucc_sq hε

/-- The initial point `(-1, 4, 5)` printed in the three-dimensional example (`ex:psa_3d`,
`km-Heron-Manuscript-upload.tex`, lines 1141–1145) is infeasible for the stated unit sphere
`S₂ = B̄((1, 4, 4), 1)` since `‖(-1, 4, 5) - (1, 4, 4)‖² = 5 > 1`. -/
theorem paper_ex3D_init_x2_not_mem : pt3D (-1) 4 5 ∉ ex3DFeasible 1 := by
  rw [ex3DFeasible_one, Metric.mem_closedBall, dist_eq_norm, not_le]
  have hsq : (1 : ℝ) ^ 2 < ‖pt3D (-1) 4 5 - pt3D 1 4 4‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, pt3D_apply_zero, pt3D_apply_one, pt3D_apply_two]
    norm_num
  nlinarith [norm_nonneg (pt3D (-1) 4 5 - pt3D 1 4 4)]

/-- Boundary-feasible initial configuration `Z₀ ∈ A` for `ex:psa_3d`, repairing `x₂⁽⁰⁾` to
`(1, 4, 5) ∈ frontier (ex3DFeasible 1)` while keeping all other four paper initial points
exact. -/
def ex3DInit : HeronVec 3 3 2 :=
  mkHeronVec ![pt3D (-4) 1 2, pt3D 1 4 5, pt3D 5 1 2]
    ![pt3D (-4) 0 (-3), pt3D 4 (-2) (-3)]

theorem ex3DInit_def :
    ex3DInit =
      mkHeronVec ![pt3D (-4) 1 2, pt3D 1 4 5, pt3D 5 1 2]
        ![pt3D (-4) 0 (-3), pt3D 4 (-2) (-3)] := rfl

private lemma pt3D_mem_closedBall_one {x y z cx cy cz : ℝ}
    (h : (x - cx) ^ 2 + (y - cy) ^ 2 + (z - cz) ^ 2 ≤ 1) :
    pt3D x y z ∈ Metric.closedBall (pt3D cx cy cz) 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, pt3D_apply_zero, pt3D_apply_one, pt3D_apply_two]
  linarith

private lemma pt3D_mem_frontier_closedBall_one {x y z cx cy cz : ℝ}
    (h : (x - cx) ^ 2 + (y - cy) ^ 2 + (z - cz) ^ 2 = 1) :
    pt3D x y z ∈ frontier (Metric.closedBall (pt3D cx cy cz) 1) := by
  rw [frontier_closedBall (pt3D cx cy cz) one_ne_zero, Metric.mem_sphere, dist_eq_norm]
  refine le_antisymm (le_of_sq_le_sq ?_ zero_le_one) (le_of_sq_le_sq ?_ (norm_nonneg _)) <;>
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, pt3D_apply_zero, pt3D_apply_one, pt3D_apply_two]
      linarith

private lemma pt3D_mem_boxSet_one {x y z cx cy cz : ℝ}
    (hx : |x - cx| ≤ 1) (hy : |y - cy| ≤ 1) (hz : |z - cz| ≤ 1) :
    pt3D x y z ∈ boxSet (pt3D cx cy cz) 1 := by
  intro k
  fin_cases k
  · simpa using hx
  · simpa using hy
  · simpa using hz

theorem ex3DInit_mem : ex3DInit ∈ heronFeasibleSet ex3DFeasible ex3DTarget := by
  refine mem_heronFeasibleSet_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact pt3D_mem_closedBall_one (by norm_num)
    · exact pt3D_mem_closedBall_one (by norm_num)
    · exact pt3D_mem_closedBall_one (by norm_num)
  · fin_cases j
    · exact pt3D_mem_boxSet_one (by norm_num) (by norm_num) (by norm_num)
    · exact pt3D_mem_boxSet_one (by norm_num) (by norm_num) (by norm_num)

/-- Every component of `ex3DInit` lies on the topological boundary (`frontier`) of its respective
feasible or target set in `ex:psa_3d`. -/
theorem ex3DInit_mem_frontier :
    (∀ i : Fin 3, xPart ex3DInit i ∈ frontier (ex3DFeasible i)) ∧
      (∀ j : Fin 2, yPart ex3DInit j ∈ frontier (ex3DTarget j)) := by
  have hmem := mem_heronFeasibleSet_iff.mp ex3DInit_mem
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact pt3D_mem_frontier_closedBall_one (by norm_num)
    · exact pt3D_mem_frontier_closedBall_one (by norm_num)
    · exact pt3D_mem_frontier_closedBall_one (by norm_num)
  · fin_cases j
    · exact mem_frontier_boxSet_one_of_abs_eq_one (hmem.2 0) 0 (by simp [ex3DInit]; norm_num)
    · exact mem_frontier_boxSet_one_of_abs_eq_one (hmem.2 1) 0 (by simp [ex3DInit]; norm_num)

/-- The repaired second initial point `(1, 4, 5)` lies on the topological boundary (`frontier`) of
`ex3DFeasible 1` in `ex:psa_3d`. -/
theorem ex3DInit_x1_mem_frontier : pt3D 1 4 5 ∈ frontier (ex3DFeasible 1) :=
  ex3DInit_mem_frontier.1 1

/-- Unconditional existence, first-order optimality conditions `(O1)`–`(O3)`, and Projected
Subgradient Algorithm convergence for `ex:psa_3d` initialized at `ex3DInit`. -/
theorem exists_isHeronSolution_and_psa_convergence_ex3D_init :
    (∃ ZStar : HeronVec 3 3 2, IsHeronSolution ex3DFeasible ex3DTarget ZStar ∧
      ∃ (nS : Fin 3 → EuclideanSpace ℝ (Fin 3)) (nC : Fin 2 → EuclideanSpace ℝ (Fin 3)),
        (∀ i : Fin 3, nS i ∈ Optimization.normalCone (ex3DFeasible i) (xPart ZStar i)) ∧
        (∀ j : Fin 2, nC j ∈ Optimization.normalCone (ex3DTarget j) (yPart ZStar j)) ∧
        (∀ i : Fin 3,
          (∑ j : Fin 2, (‖xPart ZStar i - yPart ZStar j‖⁻¹) •
            (xPart ZStar i - yPart ZStar j)) + nS i = 0) ∧
        (∀ j : Fin 2,
          (∑ i : Fin 3, (‖yPart ZStar j - xPart ZStar i‖⁻¹) •
            (yPart ZStar j - xPart ZStar i)) + nC j = 0) ∧
        (∑ i : Fin 3, nS i + ∑ j : Fin 2, nC j = 0)) ∧
    (let α : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
     let Z : ℕ → HeronVec 3 3 2 := psaAlgoSeq ex3DFeasible ex3DTarget α ex3DInit
     (∀ t : ℕ, Z t ∈ heronFeasibleSet ex3DFeasible ex3DTarget) ∧
     (∃ ZBar : HeronVec 3 3 2, IsHeronSolution ex3DFeasible ex3DTarget ZBar ∧
       Tendsto (heronBestValue 3 2 Z) atTop (𝓝 (heronObjective 3 2 ZBar)) ∧
       Tendsto (fun t ↦ heronObjective 3 2 (Z t)) atTop (𝓝 (heronObjective 3 2 ZBar)) ∧
       Tendsto Z atTop (𝓝 ZBar)) ∧
     ∀ {ε : ℝ}, 0 < ε →
       ∃ t : ℕ, |heronObjective 3 2 (Z (t + 1)) - heronObjective 3 2 (Z t)| < ε) :=
  exists_isHeronSolution_and_psa_convergence_ex3D ex3DInit_mem

end Example3D

end Papers.arxiv_2601_11555
