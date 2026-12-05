module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00071.Algorithm
public import Papers.arxiv_2603_00071.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Convex
import Papers.arxiv_2603_00071.Connectivity
import Papers.arxiv_2603_00071.Existence
import Papers.arxiv_2603_00071.Uniqueness

/-!
# Generalized Heron–Waist Problem: Non-Vacuity and Extended Convexity Witnesses

This module provides concrete non-degenerate non-vacuity witnesses for the Generalized Heron–Waist
Problem (`arXiv:2603.00071v1`, `Heron_Waist_Final.tex`):

1. **Strictly convex symmetric-general-position witness in `EuclideanSpace ℝ (Fin 2)` (`m = 3`)**:
   closed Euclidean balls of radius `1 / 2` centered at `(-3, 0), (3, 0), (0, 3)` for the chain
   sets and `(0, -3)` for the hub set, with nonuniform weights `ρ = (1, 2, 1)` and `ω = (1, 1, 2)`,
   instantiating both uniqueness theorems
   (`existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition` and
   `existsUnique_isGHWPOptimal_of_isGeneralPosition`), `(O1)`–`(O3)` equilibrium characterization,
   and harmonic PSA convergence (`strictWitness_theory`).
2. **Additional regime witnesses (`additionalWitnesses_theory`)**:
   jointly witnesses `IsHubConnectedComponent`, `IsPolygonalChainWithoutHub`, and
   `IsChainConnectedComponent` with `exists_isGHWPOptimal` on an unbounded hub set `Set.univ`,
   degenerate non-uniqueness via `not_unique_isGHWPOptimal_of_degenerate`, the `m = 1` uniqueness
   and equilibrium theorems (`existsUnique_isGHWPOptimal_one`, `isGHWPOptimal_iff_equilibrium_one`),
   and the boundary characterization (`mem_frontier_of_neg_sum_unit_mem_normalCone`,
   `sInf_ghpObj_lt_of_mem_interior`).
3. **Extended-real convexity witnesses (`extendedConvexityWitness_theory`)**:
   witnesses `IsConvexEFun` and `IsClosedEFun` for the indicator of the closed unit disc in `ℝ²`
   (`Optimization.erealIndicator (Metric.closedBall 0 1)`), and `IsStrictConvexEFun`,
   `IsConvexEFun`, and `IsClosedEFun` for the squared norm `x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)`.

## Main declarations

- **Strictly convex symmetric-general-position witness (`m = 3` in `ℝ²`)**:
  `Papers.arxiv_2603_00071.strictWitnessCenters`,
  `Papers.arxiv_2603_00071.strictWitnessChainSets`,
  `Papers.arxiv_2603_00071.strictWitnessHubSet`, `Papers.arxiv_2603_00071.strictWitnessRho`,
  `Papers.arxiv_2603_00071.strictWitnessOmega`, `Papers.arxiv_2603_00071.strictWitnessInit`
  (with `_def`/`_apply`/`mem_*_iff` API),
  `Papers.arxiv_2603_00071.strictWitness_isSymmetricGeneralPosition`,
  `Papers.arxiv_2603_00071.strictWitness_isGeneralPosition`,
  `Papers.arxiv_2603_00071.strictWitness_existsUnique_optimal`,
  `Papers.arxiv_2603_00071.strictWitness_existsUnique_optimal_of_generalPosition`,
  `Papers.arxiv_2603_00071.strictWitness_theory`.
- **Additional non-vacuity witnesses**:
  `Papers.arxiv_2603_00071.additionalWitnesses_theory`,
  `Papers.arxiv_2603_00071.extendedConvexityWitness_theory`.

## Source correspondence

- Strictly convex symmetric-general-position witness (`\label{thm:uniqueness}`, lines 901–908):
  `Papers.arxiv_2603_00071.strictWitnessCenters`,
  `Papers.arxiv_2603_00071.strictWitnessChainSets`,
  `Papers.arxiv_2603_00071.strictWitnessHubSet`, `Papers.arxiv_2603_00071.strictWitnessRho`,
  `Papers.arxiv_2603_00071.strictWitnessOmega`, `Papers.arxiv_2603_00071.strictWitnessInit`,
  `Papers.arxiv_2603_00071.strictWitness_isSymmetricGeneralPosition`,
  `Papers.arxiv_2603_00071.strictWitness_existsUnique_optimal`,
  `Papers.arxiv_2603_00071.strictWitness_existsUnique_optimal_of_generalPosition`, and
  `Papers.arxiv_2603_00071.strictWitness_theory`.
- Additional non-vacuity witnesses: `Papers.arxiv_2603_00071.additionalWitnesses_theory`
  jointly witnesses the hub-connected and hub-free chain regimes,
  degenerate non-uniqueness, the `m = 1` uniqueness/equilibrium regime, and Remark 3.5 boundary
  separation; `Papers.arxiv_2603_00071.extendedConvexityWitness_theory` witnesses Section 2
  (`Definition 2.2` / `Definition 2.3`) extended-real convexity, closedness, and strict convexity.

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2603_00071

/-! ### Private Euclidean ball and hyperplane separation helpers -/

section Helpers

private lemma abs_sub_apply_le_of_mem_closedBall {d : ℕ} {c x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hx : x ∈ Metric.closedBall c r) (k : Fin d) :
    |x k - c k| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hk : ‖(x - c) k‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) k
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hk.trans hx

private lemma mem_closedBall_of_sum_sq_le {d : ℕ} {c x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 ≤ r) (hsq : ∑ k : Fin d, (x k - c k) ^ 2 ≤ r ^ 2) :
    x ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq hr]
  refine Real.le_sqrt_of_sq_le ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq

private def linComb2 (c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun x := c₀ * x 0 + c₁ * x 1
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma linComb2_apply (c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linComb2 c₀ c₁ x = c₀ * x 0 + c₁ * x 1 := rfl

private lemma disjoint_convexHull_of_linear_sep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Set E} (f : E →ₗ[ℝ] ℝ) {α β : ℝ} (hαβ : α < β)
    (hA : ∀ x ∈ A, β ≤ f x) (hB : ∀ y ∈ B, f y ≤ α) :
    Disjoint A (convexHull ℝ B) := by
  have hsub : convexHull ℝ B ⊆ {z : E | f z ≤ α} :=
    convexHull_min hB ((convex_Iic α).linear_preimage f)
  refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
  have hfx : f x ≤ α := hsub hxB
  linarith [hA x hxA]

end Helpers

/-! ### Strictly convex symmetric-general-position witness (`m = 3` in `ℝ²`) -/

section StrictlyConvexWitness

/-- Centers `(-3, 0), (3, 0), (0, 3)` of the three strictly convex closed-ball chain constraint sets
in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def strictWitnessCenters : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(-3 : ℝ), 0],
    WithLp.toLp 2 ![(3 : ℝ), 0],
    WithLp.toLp 2 ![(0 : ℝ), 3]]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.strictWitnessCenters`. -/
theorem strictWitnessCenters_def :
    strictWitnessCenters =
      ![WithLp.toLp 2 ![(-3 : ℝ), 0],
        WithLp.toLp 2 ![(3 : ℝ), 0],
        WithLp.toLp 2 ![(0 : ℝ), 3]] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.strictWitnessCenters`. -/
@[simp, grind =]
theorem strictWitnessCenters_apply (i : Fin 3) :
    strictWitnessCenters i =
      (![WithLp.toLp 2 ![(-3 : ℝ), 0],
        WithLp.toLp 2 ![(3 : ℝ), 0],
        WithLp.toLp 2 ![(0 : ℝ), 3]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) i := rfl

/-- Strictly convex chain constraint sets `Metric.closedBall (strictWitnessCenters i) (1 / 2)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def strictWitnessChainSets (i : Fin 3) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (strictWitnessCenters i) (1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.strictWitnessChainSets`. -/
theorem strictWitnessChainSets_def (i : Fin 3) :
    strictWitnessChainSets i = Metric.closedBall (strictWitnessCenters i) (1 / 2) := rfl

/-- Membership characterization for `Papers.arxiv_2603_00071.strictWitnessChainSets`. -/
@[simp, grind =]
theorem mem_strictWitnessChainSets_iff {i : Fin 3} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ strictWitnessChainSets i ↔ dist x (strictWitnessCenters i) ≤ 1 / 2 :=
  Metric.mem_closedBall

/-- Strictly convex hub constraint set `Metric.closedBall (0, -3) (1 / 2)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def strictWitnessHubSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -3]) (1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.strictWitnessHubSet`. -/
theorem strictWitnessHubSet_def :
    strictWitnessHubSet = Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -3]) (1 / 2) := rfl

/-- Membership characterization for `Papers.arxiv_2603_00071.strictWitnessHubSet`. -/
@[simp, grind =]
theorem mem_strictWitnessHubSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ strictWitnessHubSet ↔ dist x (WithLp.toLp 2 ![(0 : ℝ), -3]) ≤ 1 / 2 :=
  Metric.mem_closedBall

/-- Nonuniform cyclic waist weights `ρ = (1, 2, 1)` for the strictly convex three-chain witness. -/
@[expose] def strictWitnessRho : Fin 3 → ℝ :=
  ![(1 : ℝ), 2, 1]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.strictWitnessRho`. -/
theorem strictWitnessRho_def : strictWitnessRho = ![(1 : ℝ), 2, 1] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.strictWitnessRho`. -/
@[simp, grind =]
theorem strictWitnessRho_apply (i : Fin 3) :
    strictWitnessRho i = (![(1 : ℝ), 2, 1] : Fin 3 → ℝ) i := rfl

/-- Nonuniform radial Heron weights `ω = (1, 1, 2)` for the strictly convex three-chain witness. -/
@[expose] def strictWitnessOmega : Fin 3 → ℝ :=
  ![(1 : ℝ), 1, 2]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.strictWitnessOmega`. -/
theorem strictWitnessOmega_def : strictWitnessOmega = ![(1 : ℝ), 1, 2] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.strictWitnessOmega`. -/
@[simp, grind =]
theorem strictWitnessOmega_apply (i : Fin 3) :
    strictWitnessOmega i = (![(1 : ℝ), 1, 2] : Fin 3 → ℝ) i := rfl

/-- Center configuration `ghwpMk strictWitnessCenters (0, -3)` in
`GHWPPoint 3 (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def strictWitnessInit : GHWPPoint 3 (EuclideanSpace ℝ (Fin 2)) :=
  ghwpMk strictWitnessCenters (WithLp.toLp 2 ![(0 : ℝ), -3])

/-- Definitional unfolding of `Papers.arxiv_2603_00071.strictWitnessInit`. -/
theorem strictWitnessInit_def :
    strictWitnessInit = ghwpMk strictWitnessCenters (WithLp.toLp 2 ![(0 : ℝ), -3]) := rfl

/-- Evaluating the `i`-th chain coordinate of `strictWitnessInit`. -/
@[grind =]
theorem strictWitnessInit_fst_apply (i : Fin 3) :
    strictWitnessInit.ofLp.1 i = strictWitnessCenters i := by
  rw [strictWitnessInit_def, ghwpMk_fst_apply]

/-- Evaluating the `i`-th chain coordinate of `strictWitnessInit` via `WithLp.fst`. -/
@[simp, grind =]
theorem strictWitnessInit_withLp_fst_apply (i : Fin 3) :
    (WithLp.fst strictWitnessInit) i = strictWitnessCenters i := by
  rw [strictWitnessInit_def, ghwpMk_withLp_fst_apply]

/-- Evaluating the hub coordinate of `strictWitnessInit`. -/
@[grind =]
theorem strictWitnessInit_snd :
    strictWitnessInit.ofLp.2 = WithLp.toLp 2 ![(0 : ℝ), -3] := by
  rw [strictWitnessInit_def, ghwpMk_snd]

/-- Evaluating the hub coordinate of `strictWitnessInit` via `WithLp.snd`. -/
@[simp, grind =]
theorem strictWitnessInit_withLp_snd :
    WithLp.snd strictWitnessInit = WithLp.toLp 2 ![(0 : ℝ), -3] := by
  rw [strictWitnessInit_def, ghwpMk_withLp_snd]

/-- Every chain ball `strictWitnessChainSets i` is nonempty. -/
theorem strictWitnessChainSets_nonempty :
    ∀ i : Fin 3, (strictWitnessChainSets i).Nonempty := fun i ↦ by
  rw [strictWitnessChainSets_def]
  exact Metric.nonempty_closedBall.mpr (by norm_num)

/-- Every chain ball `strictWitnessChainSets i` is closed. -/
theorem isClosed_strictWitnessChainSets :
    ∀ i : Fin 3, IsClosed (strictWitnessChainSets i) := fun i ↦ by
  rw [strictWitnessChainSets_def]
  exact Metric.isClosed_closedBall

/-- Every chain ball `strictWitnessChainSets i` is bounded. -/
theorem isBounded_strictWitnessChainSets :
    ∀ i : Fin 3, Bornology.IsBounded (strictWitnessChainSets i) := fun i ↦ by
  rw [strictWitnessChainSets_def]
  exact Metric.isBounded_closedBall

/-- Every chain ball `strictWitnessChainSets i` is strictly convex. -/
theorem strictConvex_strictWitnessChainSets :
    ∀ i : Fin 3, StrictConvex ℝ (strictWitnessChainSets i) := fun i ↦ by
  rw [strictWitnessChainSets_def]
  exact strictConvex_closedBall ℝ (strictWitnessCenters i) (1 / 2)

/-- The hub ball `strictWitnessHubSet` is nonempty. -/
theorem strictWitnessHubSet_nonempty : strictWitnessHubSet.Nonempty := by
  rw [strictWitnessHubSet_def]
  exact Metric.nonempty_closedBall.mpr (by norm_num)

/-- The hub ball `strictWitnessHubSet` is closed. -/
theorem isClosed_strictWitnessHubSet : IsClosed strictWitnessHubSet := by
  rw [strictWitnessHubSet_def]
  exact Metric.isClosed_closedBall

/-- The hub ball `strictWitnessHubSet` is bounded. -/
theorem isBounded_strictWitnessHubSet : Bornology.IsBounded strictWitnessHubSet := by
  rw [strictWitnessHubSet_def]
  exact Metric.isBounded_closedBall

/-- The hub ball `strictWitnessHubSet` is strictly convex. -/
theorem strictConvex_strictWitnessHubSet : StrictConvex ℝ strictWitnessHubSet := by
  rw [strictWitnessHubSet_def]
  exact strictConvex_closedBall ℝ (WithLp.toLp 2 ![(0 : ℝ), -3]) (1 / 2)

/-- The center configuration `strictWitnessInit` lies in
`ghwpFeasible strictWitnessChainSets strictWitnessHubSet`. -/
theorem strictWitnessInit_mem_ghwpFeasible :
    strictWitnessInit ∈ ghwpFeasible strictWitnessChainSets strictWitnessHubSet := by
  rw [mem_ghwpFeasible_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mem_strictWitnessChainSets_iff, strictWitnessInit_fst_apply, dist_self]
    norm_num
  · rw [mem_strictWitnessHubSet_iff, strictWitnessInit_snd, dist_self]
    norm_num

/-- The weight pair `(strictWitnessRho, strictWitnessOmega)` defines a polygonal chain with hub. -/
theorem strictWitness_isPolygonalChainWithHub :
    IsPolygonalChainWithHub strictWitnessRho strictWitnessOmega := by
  rw [isPolygonalChainWithHub_iff]
  intro i
  fin_cases i <;> norm_num

/-- The weight pair `(strictWitnessRho, strictWitnessOmega)` satisfies nondegeneracy. -/
theorem strictWitness_isNondegenerateWeights :
    IsNondegenerateWeights strictWitnessRho strictWitnessOmega := by
  rw [isNondegenerateWeights_iff]
  intro k
  fin_cases k <;> norm_num

private lemma abs_sub_strictWitnessCenters_le {j : Fin 3} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ strictWitnessChainSets j) (k : Fin 2) :
    |x k - strictWitnessCenters j k| ≤ 1 / 2 := by
  rw [strictWitnessChainSets_def] at hx
  exact abs_sub_apply_le_of_mem_closedBall hx k

private lemma abs_sub_strictWitnessHub_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ strictWitnessHubSet) (k : Fin 2) :
    |x k - (WithLp.toLp 2 ![(0 : ℝ), -3] : EuclideanSpace ℝ (Fin 2)) k| ≤ 1 / 2 := by
  rw [strictWitnessHubSet_def] at hx
  exact abs_sub_apply_le_of_mem_closedBall hx k

/-- The four closed balls `strictWitnessChainSets 0, 1, 2` and `strictWitnessHubSet` are in
symmetric general position, separated from the convex hulls of the remaining sets by the coordinate
functionals `-x₀`, `x₀`, `x₁`, and `-x₁`. -/
theorem strictWitness_isSymmetricGeneralPosition :
    IsSymmetricGeneralPosition strictWitnessChainSets strictWitnessHubSet := by
  rw [isSymmetricGeneralPosition_iff, isGeneralPosition_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [exclConvexHull_def]
    fin_cases i
    · refine disjoint_convexHull_of_linear_sep (linComb2 (-1) 0) (α := 1 / 2) (β := 5 / 2)
        (by norm_num) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · have h0 := (abs_le.mp (abs_sub_strictWitnessCenters_le hx 0)).2
        simp only [strictWitnessCenters_apply, linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
      · rcases hy with hyC | hyS
        · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
          obtain ⟨j, hj, hyj⟩ := hyC
          have h0 := (abs_le.mp (abs_sub_strictWitnessCenters_le hyj 0)).1
          fin_cases j <;> first
            | exact absurd rfl hj
            | (simp only [strictWitnessCenters_apply, linComb2_apply] at h0 ⊢;
                norm_num at h0 ⊢; linarith)
        · have h0 := (abs_le.mp (abs_sub_strictWitnessHub_le hyS 0)).1
          simp only [linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
    · refine disjoint_convexHull_of_linear_sep (linComb2 1 0) (α := 1 / 2) (β := 5 / 2)
        (by norm_num) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · have h0 := (abs_le.mp (abs_sub_strictWitnessCenters_le hx 0)).1
        simp only [strictWitnessCenters_apply, linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
      · rcases hy with hyC | hyS
        · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
          obtain ⟨j, hj, hyj⟩ := hyC
          have h0 := (abs_le.mp (abs_sub_strictWitnessCenters_le hyj 0)).2
          fin_cases j <;> first
            | exact absurd rfl hj
            | (simp only [strictWitnessCenters_apply, linComb2_apply] at h0 ⊢;
                norm_num at h0 ⊢; linarith)
        · have h0 := (abs_le.mp (abs_sub_strictWitnessHub_le hyS 0)).2
          simp only [linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
    · refine disjoint_convexHull_of_linear_sep (linComb2 0 1) (α := 1 / 2) (β := 5 / 2)
        (by norm_num) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · have h1 := (abs_le.mp (abs_sub_strictWitnessCenters_le hx 1)).1
        simp only [strictWitnessCenters_apply, linComb2_apply] at h1 ⊢; norm_num at h1 ⊢; linarith
      · rcases hy with hyC | hyS
        · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
          obtain ⟨j, hj, hyj⟩ := hyC
          have h1 := (abs_le.mp (abs_sub_strictWitnessCenters_le hyj 1)).2
          fin_cases j <;> first
            | exact absurd rfl hj
            | (simp only [strictWitnessCenters_apply, linComb2_apply] at h1 ⊢;
                norm_num at h1 ⊢; linarith)
        · have h1 := (abs_le.mp (abs_sub_strictWitnessHub_le hyS 1)).2
          simp only [linComb2_apply] at h1 ⊢; norm_num at h1 ⊢; linarith
  · refine disjoint_convexHull_of_linear_sep (linComb2 0 (-1)) (α := 1 / 2) (β := 5 / 2)
      (by norm_num) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have h1 := (abs_le.mp (abs_sub_strictWitnessHub_le hx 1)).2
      simp only [linComb2_apply] at h1 ⊢; norm_num at h1 ⊢; linarith
    · simp only [Set.mem_iUnion] at hy
      obtain ⟨j, hyj⟩ := hy
      have h1 := (abs_le.mp (abs_sub_strictWitnessCenters_le hyj 1)).1
      fin_cases j <;>
        (simp only [strictWitnessCenters_apply, linComb2_apply] at h1 ⊢;
          norm_num at h1 ⊢; linarith)

/-- The strictly convex three-chain witness satisfies `IsGeneralPosition`. -/
theorem strictWitness_isGeneralPosition :
    IsGeneralPosition strictWitnessChainSets strictWitnessHubSet :=
  ((isSymmetricGeneralPosition_iff _ _).mp strictWitness_isSymmetricGeneralPosition).1

/-- Existence and uniqueness of the optimal configuration for the strictly convex three-chain
witness via `existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition`. -/
theorem strictWitness_existsUnique_optimal :
    ∃! u : GHWPPoint 3 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal strictWitnessRho strictWitnessOmega
        strictWitnessChainSets strictWitnessHubSet u :=
  existsUnique_isGHWPOptimal_of_isSymmetricGeneralPosition
    strictWitnessChainSets_nonempty strictWitnessHubSet_nonempty
    isClosed_strictWitnessChainSets isClosed_strictWitnessHubSet
    strictConvex_strictWitnessChainSets strictConvex_strictWitnessHubSet
    strictWitness_isSymmetricGeneralPosition (Or.inl isBounded_strictWitnessHubSet)
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp strictWitness_isPolygonalChainWithHub i).1.le)
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp strictWitness_isPolygonalChainWithHub i).2)

/-- Existence and uniqueness of the optimal configuration for the strictly convex three-chain
witness via `existsUnique_isGHWPOptimal_of_isGeneralPosition` (`3 ≤ 3`). -/
theorem strictWitness_existsUnique_optimal_of_generalPosition :
    ∃! u : GHWPPoint 3 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal strictWitnessRho strictWitnessOmega
        strictWitnessChainSets strictWitnessHubSet u :=
  existsUnique_isGHWPOptimal_of_isGeneralPosition (by decide : 3 ≤ 3)
    strictWitnessChainSets_nonempty strictWitnessHubSet_nonempty
    isClosed_strictWitnessChainSets isClosed_strictWitnessHubSet
    strictConvex_strictWitnessChainSets strictConvex_strictWitnessHubSet.convex
    strictWitness_isGeneralPosition (Or.inl isBounded_strictWitnessHubSet)
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp strictWitness_isPolygonalChainWithHub i).1.le)
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp strictWitness_isPolygonalChainWithHub i).2)

/-- Complete verification bundle for the strictly convex three-chain witness: nonemptiness,
closedness, boundedness, strict convexity, `IsPolygonalChainWithHub`, `IsNondegenerateWeights`,
`IsSymmetricGeneralPosition`, `IsGeneralPosition`, existence and uniqueness via both uniqueness
theorems, `(O1)`–`(O3)` equilibrium characterization, harmonic PSA convergence, and finite-horizon
`psaRun` guarantees. -/
theorem strictWitness_theory :
    (∀ i : Fin 3, (strictWitnessChainSets i).Nonempty ∧ IsClosed (strictWitnessChainSets i) ∧
      Bornology.IsBounded (strictWitnessChainSets i) ∧
      StrictConvex ℝ (strictWitnessChainSets i)) ∧
    (strictWitnessHubSet.Nonempty ∧ IsClosed strictWitnessHubSet ∧
      Bornology.IsBounded strictWitnessHubSet ∧ StrictConvex ℝ strictWitnessHubSet) ∧
    IsPolygonalChainWithHub strictWitnessRho strictWitnessOmega ∧
    IsNondegenerateWeights strictWitnessRho strictWitnessOmega ∧
    IsSymmetricGeneralPosition strictWitnessChainSets strictWitnessHubSet ∧
    IsGeneralPosition strictWitnessChainSets strictWitnessHubSet ∧
    (∃! u : GHWPPoint 3 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal strictWitnessRho strictWitnessOmega
        strictWitnessChainSets strictWitnessHubSet u) ∧
    (∀ u : GHWPPoint 3 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal strictWitnessRho strictWitnessOmega
          strictWitnessChainSets strictWitnessHubSet u ↔
        ∃ (nC : Fin 3 → EuclideanSpace ℝ (Fin 2)) (nS : EuclideanSpace ℝ (Fin 2)),
          (∀ i : Fin 3,
            nC i ∈ Optimization.normalCone (strictWitnessChainSets i) (u.ofLp.1 i)) ∧
          nS ∈ Optimization.normalCone strictWitnessHubSet u.ofLp.2 ∧
          (∀ i : Fin 3, ghwpChainForce strictWitnessRho strictWitnessOmega u i + nC i = 0) ∧
          (ghwpHubForce strictWitnessOmega u + nS = 0) ∧
          ((∑ i : Fin 3, nC i) + nS = 0)) ∧
    (Tendsto
        (fun N ↦ psaBestVal
          (fun k ↦ ghwpObj strictWitnessRho strictWitnessOmega
            (psaIter strictWitnessChainSets strictWitnessHubSet strictWitnessRho
              strictWitnessOmega strictWitnessInit harmonicStep k)) N)
        atTop
        (𝓝 (ghwpOptVal strictWitnessRho strictWitnessOmega
          strictWitnessChainSets strictWitnessHubSet)) ∧
      ∃ u_star : GHWPPoint 3 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal strictWitnessRho strictWitnessOmega
            strictWitnessChainSets strictWitnessHubSet u_star ∧
          Tendsto
            (psaIter strictWitnessChainSets strictWitnessHubSet strictWitnessRho
              strictWitnessOmega strictWitnessInit harmonicStep)
            atTop (𝓝 u_star)) ∧
    (∀ (ε : ℝ) (K_max : ℕ),
      (psaRun strictWitnessChainSets strictWitnessHubSet strictWitnessRho strictWitnessOmega
          strictWitnessInit ε K_max).1 ∈
        ghwpFeasible strictWitnessChainSets strictWitnessHubSet ∧
      (psaRun strictWitnessChainSets strictWitnessHubSet strictWitnessRho strictWitnessOmega
          strictWitnessInit ε K_max).2 ≤
        ghwpObj strictWitnessRho strictWitnessOmega strictWitnessInit) := by
  have hconvC : ∀ i : Fin 3, Convex ℝ (strictWitnessChainSets i) :=
    fun i ↦ (strictConvex_strictWitnessChainSets i).convex
  have hconvS : Convex ℝ strictWitnessHubSet := strictConvex_strictWitnessHubSet.convex
  have hρ : ∀ i : Fin 3, 0 ≤ strictWitnessRho i :=
    fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp strictWitness_isPolygonalChainWithHub i).1.le
  have hω_pos : ∀ i : Fin 3, 0 < strictWitnessOmega i :=
    fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp strictWitness_isPolygonalChainWithHub i).2
  have hω : ∀ i : Fin 3, 0 ≤ strictWitnessOmega i := fun i ↦ (hω_pos i).le
  refine ⟨fun i ↦ ⟨strictWitnessChainSets_nonempty i, isClosed_strictWitnessChainSets i,
      isBounded_strictWitnessChainSets i, strictConvex_strictWitnessChainSets i⟩,
    ⟨strictWitnessHubSet_nonempty, isClosed_strictWitnessHubSet, isBounded_strictWitnessHubSet,
      strictConvex_strictWitnessHubSet⟩,
    strictWitness_isPolygonalChainWithHub, strictWitness_isNondegenerateWeights,
    strictWitness_isSymmetricGeneralPosition, strictWitness_isGeneralPosition,
    strictWitness_existsUnique_optimal,
    fun u ↦ isGHWPOptimal_iff_equilibrium (by decide : 2 ≤ 3) hconvC hconvS
      (fun _ _ hij ↦ strictWitness_isGeneralPosition.disjoint_chain hij)
      strictWitness_isGeneralPosition.disjoint_hub hρ hω u,
    psa_convergence_harmonic (by decide : 2 ≤ 3)
      strictWitnessChainSets_nonempty strictWitnessHubSet_nonempty
      isClosed_strictWitnessChainSets isClosed_strictWitnessHubSet hconvC hconvS
      (fun _ _ hij ↦ strictWitness_isGeneralPosition.disjoint_chain hij)
      strictWitness_isGeneralPosition.disjoint_hub hρ hω_pos
      (Or.inl isBounded_strictWitnessHubSet) strictWitnessInit_mem_ghwpFeasible,
    fun ε K_max ↦ ⟨psaRun_mem_ghwpFeasible
        isClosed_strictWitnessChainSets isClosed_strictWitnessHubSet hconvC hconvS
        strictWitnessRho strictWitnessOmega strictWitnessInit_mem_ghwpFeasible ε K_max,
      psaRun_obj_le_init strictWitnessChainSets strictWitnessHubSet strictWitnessRho
        strictWitnessOmega strictWitnessInit ε K_max⟩⟩

end StrictlyConvexWitness

/-! ### Additional non-vacuity and extended convexity witnesses -/

section AdditionalWitnesses

/-- Combined non-vacuity witness instantiating the remaining theoretical regimes in `ℝ²`:
(1) `IsHubConnectedComponent`, `IsPolygonalChainWithoutHub`, `IsChainConnectedComponent`, and
`exists_isGHWPOptimal` on the unbounded hub set `Set.univ`; (2) existence together with failure of
uniqueness under a degenerate weight vector via `not_unique_isGHWPOptimal_of_degenerate`; (3) the
`m = 1` uniqueness and equilibrium theorems `existsUnique_isGHWPOptimal_one` and
`isGHWPOptimal_iff_equilibrium_one`; and (4) the boundary characterization
`mem_frontier_of_neg_sum_unit_mem_normalCone` and `sInf_ghpObj_lt_of_mem_interior`. -/
theorem additionalWitnesses_theory :
    let C₂ : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (WithLp.toLp 2 ![(-2 : ℝ), 0]) 1,
        Metric.closedBall (WithLp.toLp 2 ![(2 : ℝ), 0]) 1]
    let C₁ : Fin 1 → Set (EuclideanSpace ℝ (Fin 2)) :=
      ![Metric.closedBall (WithLp.toLp 2 ![(-2 : ℝ), 0]) 1]
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (WithLp.toLp 2 ![(2 : ℝ), 0]) 1
    let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let xPts : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![(2 : ℝ), 0]]
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    (IsHubConnectedComponent ![(1 : ℝ), 1] ![(1 : ℝ), 1] Set.univ ∧
      IsPolygonalChainWithoutHub ![(1 : ℝ), 1] ![(0 : ℝ), 0] ∧
      IsChainConnectedComponent ![(1 : ℝ), 1] ![(0 : ℝ), 0] Set.univ ∧
      ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal ![(1 : ℝ), 1] ![(0 : ℝ), 0] C₂ Set.univ u) ∧
    ((∃ u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal ![(0 : ℝ), 0] ![(0 : ℝ), 1] C₂ Set.univ u) ∧
      ¬ ∃! v : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal ![(0 : ℝ), 0] ![(0 : ℝ), 1] C₂ Set.univ v) ∧
    ((∃! u : GHWPPoint 1 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal ![(1 : ℝ)] ![(1 : ℝ)] C₁ S₁ u) ∧
      (∀ u : GHWPPoint 1 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal ![(1 : ℝ)] ![(1 : ℝ)] C₁ S₁ u ↔
          ∃ (nC : Fin 1 → EuclideanSpace ℝ (Fin 2)) (nS : EuclideanSpace ℝ (Fin 2)),
            (∀ i : Fin 1, nC i ∈ Optimization.normalCone (C₁ i) (u.ofLp.1 i)) ∧
            nS ∈ Optimization.normalCone S₁ u.ofLp.2 ∧
            (∀ i : Fin 1, ghwpChainForce ![(1 : ℝ)] ![(1 : ℝ)] u i + nC i = 0) ∧
            (ghwpHubForce ![(1 : ℝ)] u + nS = 0) ∧
            ((∑ i : Fin 1, nC i) + nS = 0))) ∧
    ((-(∑ i : Fin 1, ‖xBar - xPts i‖⁻¹ • (xBar - xPts i)) ∈ Optimization.normalCone S₀ xBar ∧
        xBar ∈ frontier S₀) ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) ∈ interior S₀ ∧
        sInf ((fun x ↦ ∑ i : Fin 1, ‖x - xPts i‖) '' S₀) <
          ∑ i : Fin 1, ‖(0 : EuclideanSpace ℝ (Fin 2)) - xPts i‖)) := by
  intro C₂ C₁ S₁ S₀ xPts xBar
  have hneC₂ : ∀ i : Fin 2, (C₂ i).Nonempty :=
    fun i ↦ by fin_cases i <;> exact Metric.nonempty_closedBall.mpr zero_le_one
  have hclC₂ : ∀ i : Fin 2, IsClosed (C₂ i) :=
    fun i ↦ by fin_cases i <;> exact Metric.isClosed_closedBall
  have hbdC₂ : ∀ i : Fin 2, Bornology.IsBounded (C₂ i) :=
    fun i ↦ by fin_cases i <;> exact Metric.isBounded_closedBall
  have hxBar_norm : ‖xBar‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [xBar, Fin.sum_univ_two]
  have hhub : IsHubConnectedComponent ![(1 : ℝ), 1] ![(1 : ℝ), 1] Set.univ :=
    ((isPolygonalChainWithHub_iff _ _).mpr fun i ↦
      by fin_cases i <;> norm_num).isHubConnectedComponent_univ
  have hnohub : IsPolygonalChainWithoutHub ![(1 : ℝ), 1] ![(0 : ℝ), 0] :=
    (isPolygonalChainWithoutHub_iff _ _).mpr fun i ↦ by fin_cases i <;> norm_num
  have hS_unbdd : ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hle := hR ((|R| + 1) • xBar) trivial
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [abs_nonneg R]), hxBar_norm,
      mul_one] at hle
    linarith [le_abs_self R]
  have hex_nohub : ∃ u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal ![(1 : ℝ), 1] ![(0 : ℝ), 0] C₂ Set.univ u :=
    exists_isGHWPOptimal hneC₂ Set.univ_nonempty hclC₂ isClosed_univ
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun K hK ↦ by obtain ⟨k, _, hk⟩ := hK.1; fin_cases k <;> simp at hk)
      (fun K hK ↦ by obtain ⟨j, hj, _⟩ := hK.1; exact ⟨j, hj, hbdC₂ j⟩)
  have hex_deg : ∃ u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal ![(0 : ℝ), 0] ![(0 : ℝ), 1] C₂ Set.univ u :=
    exists_isGHWPOptimal hneC₂ Set.univ_nonempty hclC₂ isClosed_univ
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
      (fun K hK ↦ Or.inr ⟨1, hK.2.2.2 1 (by norm_num), hbdC₂ 1⟩)
      (fun K hK ↦ by obtain ⟨j, hj, _⟩ := hK.1; exact ⟨j, hj, hbdC₂ j⟩)
  have hnot_uniq : ¬ ∃! v : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal ![(0 : ℝ), 0] ![(0 : ℝ), 1] C₂ Set.univ v := by
    obtain ⟨u, hu⟩ := hex_deg
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), 0]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
    have hp : p ∈ C₂ 0 := Metric.mem_closedBall_self zero_le_one
    have hq : q ∈ C₂ 0 :=
      mem_closedBall_of_sum_sq_le zero_le_one (by rw [Fin.sum_univ_two]; norm_num [q])
    have hpq : p ≠ q := fun h ↦ by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; norm_num [p, q] at h0
    have hdeg : ![(0 : ℝ), 0] ((0 : Fin 2) - 1) + ![(0 : ℝ), 0] 0 + ![(0 : ℝ), 1] 0 = 0 := by
      norm_num
    by_cases hpu : p = u.ofLp.1 0
    · exact not_unique_isGHWPOptimal_of_degenerate (fun i ↦ by fin_cases i <;> norm_num)
        (fun i ↦ by fin_cases i <;> norm_num) hdeg hu hq (fun h ↦ hpq (hpu.trans h.symm))
    · exact not_unique_isGHWPOptimal_of_degenerate (fun i ↦ by fin_cases i <;> norm_num)
        (fun i ↦ by fin_cases i <;> norm_num) hdeg hu hp hpu
  have hgp₁ : IsGeneralPosition C₁ S₁ := by
    rw [isGeneralPosition_iff]; intro i; fin_cases i; rw [exclConvexHull_def]
    refine disjoint_convexHull_of_linear_sep (linComb2 (-1) 0) (α := -1) (β := 1) (by norm_num)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have h0 := (abs_le.mp (abs_sub_apply_le_of_mem_closedBall hx 0)).2
      simp only [linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
    · rcases hy with hyC | hyS
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
        obtain ⟨j, hj, _⟩ := hyC; exact absurd (Subsingleton.elim j 0) hj
      · have h0 := (abs_le.mp (abs_sub_apply_le_of_mem_closedBall hyS 0)).1
        simp only [linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
  have hinner : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪xBar, y⟫_ℝ = y 0 := fun y ↦ by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, xBar]
  have hsep_S : ∀ y ∈ S₀, ⟪xBar, y⟫_ℝ < (3 / 2 : ℝ) := fun y hy ↦ by
    have h0 := (abs_le.mp (abs_sub_apply_le_of_mem_closedBall hy 0)).2
    rw [hinner]; simp at h0; linarith
  have hsep_pts : ∀ i : Fin 1, (3 / 2 : ℝ) < ⟪xBar, xPts i⟫_ℝ := fun i ↦ by
    fin_cases i; rw [hinner]; norm_num [xPts]
  have hnorm : -(∑ i : Fin 1, ‖xBar - xPts i‖⁻¹ • (xBar - xPts i)) ∈
      Optimization.normalCone S₀ xBar := by
    have hsub : xBar - xPts 0 = -xBar := by ext k; fin_cases k <;> norm_num [xBar, xPts]
    rw [Fin.sum_univ_one, hsub, norm_neg, hxBar_norm, inv_one, one_smul, neg_neg,
      Optimization.mem_normalCone_iff]
    refine ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right, hxBar_norm]), fun y hy ↦ ?_⟩
    rw [inner_sub_right, hinner, hinner]
    have h0 := (abs_le.mp (abs_sub_apply_le_of_mem_closedBall hy 0)).2
    simp [xBar] at h0 ⊢; linarith
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior S₀ :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  exact ⟨⟨hhub, hnohub, hnohub.isChainConnectedComponent_univ (by decide : 2 ≤ 2), hS_unbdd,
      hex_nohub⟩,
    ⟨hex_deg, hnot_uniq⟩,
    ⟨existsUnique_isGHWPOptimal_one
        (Fin.forall_fin_one.mpr (Metric.nonempty_closedBall.mpr zero_le_one))
        (Metric.nonempty_closedBall.mpr zero_le_one)
        (Fin.forall_fin_one.mpr Metric.isClosed_closedBall) Metric.isClosed_closedBall
        (strictConvex_closedBall ℝ _ 1) (strictConvex_closedBall ℝ _ 1) hgp₁
        (Or.inl Metric.isBounded_closedBall)
        (Fin.forall_fin_one.mpr zero_le_one) (Fin.forall_fin_one.mpr zero_lt_one),
      fun u ↦ isGHWPOptimal_iff_equilibrium_one
        (Fin.forall_fin_one.mpr (strictConvex_closedBall ℝ _ 1).convex)
        (strictConvex_closedBall ℝ _ 1).convex hgp₁.disjoint_hub
        (Fin.forall_fin_one.mpr zero_le_one) (Fin.forall_fin_one.mpr zero_le_one) u⟩,
    ⟨⟨hnorm, mem_frontier_of_neg_sum_unit_mem_normalCone hsep_S hsep_pts hnorm⟩,
      ⟨h0_int, sInf_ghpObj_lt_of_mem_interior hsep_S hsep_pts h0_int⟩⟩⟩

/-- Non-degenerate witness for extended-real convexity, closedness, and strict convexity on
`EuclideanSpace ℝ (Fin 2)`:
(1) the extended-real indicator `Optimization.erealIndicator (Metric.closedBall 0 1)` satisfies
`IsConvexEFun` and `IsClosedEFun` with nontrivial effective domain `Metric.closedBall 0 1`; and
(2) the quadratic function `x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)` satisfies `IsStrictConvexEFun`,
`IsConvexEFun`, and `IsClosedEFun` with effective domain `Set.univ`. -/
theorem extendedConvexityWitness_theory :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ι : EuclideanSpace ℝ (Fin 2) → EReal := Optimization.erealIndicator B
    let q : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((‖x‖ ^ 2 : ℝ) : EReal)
    (IsConvexEFun ι ∧ IsClosedEFun ι ∧ effectiveDomain ι = B ∧
      ι 0 = 0 ∧ ι (WithLp.toLp 2 ![(2 : ℝ), 0]) = ⊤) ∧
    (IsStrictConvexEFun q ∧ IsConvexEFun q ∧ IsClosedEFun q ∧
      effectiveDomain q = Set.univ ∧ q 0 = 0 ∧ q (WithLp.toLp 2 ![(1 : ℝ), 0]) = 1) := by
  intro B ι q
  have hdom_ι : effectiveDomain ι = B := by
    ext x
    rw [mem_effectiveDomain_iff_ne_top, ne_eq, Optimization.erealIndicator_eq_top_iff, not_not]
  have hconv_ι : IsConvexEFun ι := by
    refine ⟨fun x ↦ Optimization.erealIndicator_ne_bot B x,
      hdom_ι.symm ▸ convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [hdom_ι] at hx hy
    have hxy : a • x + b • y ∈ B :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hx hy ha hb hab
    simp only [ι, Optimization.erealIndicator_of_mem hx, Optimization.erealIndicator_of_mem hy,
      Optimization.erealIndicator_of_mem hxy, mul_zero, add_zero, le_rfl]
  have hepi_ι : epigraph ι = B ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    rw [mem_epigraph_iff, Set.mem_prod, Set.mem_Ici]
    by_cases hx : x ∈ B
    · simp [ι, hx]
    · have htop : ι x = ⊤ := Optimization.erealIndicator_of_notMem hx
      simp [hx, htop, (EReal.coe_lt_top t).not_ge]
  have hclosed_ι : IsClosedEFun ι := by
    rw [isClosedEFun_iff, hepi_ι]
    exact Metric.isClosed_closedBall.prod isClosed_Ici
  have hι_top : ι (WithLp.toLp 2 ![(2 : ℝ), 0]) = ⊤ := by
    refine Optimization.erealIndicator_of_notMem ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 2, ‖(![(2 : ℝ), 0] : Fin 2 → ℝ) i‖ ^ 2) = 2 ^ 2 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hsum, Real.sqrt_sq zero_le_two]
    norm_num
  have hdom_q : effectiveDomain q = Set.univ := by
    ext x
    rw [mem_effectiveDomain_iff]
    exact iff_true_intro (EReal.coe_lt_top _)
  have hstrict_q : IsStrictConvexEFun q := by
    refine ⟨fun x ↦ EReal.coe_ne_bot _, hdom_q.symm ▸ convex_univ,
      fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [q, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
    have hident : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      have h1 : ‖a • x + b • y‖ ^ 2 =
          a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos ha, abs_of_pos hb, real_inner_smul_left, real_inner_smul_right]
        ring
      have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      have h1_sq : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 =
          a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 := by
        rw [hab, mul_one, mul_one]
      rw [h1, h2, h1_sq]
      ring
    linarith
  have hepi_q : epigraph q = {p : EuclideanSpace ℝ (Fin 2) × ℝ | ‖p.1‖ ^ 2 ≤ p.2} := by
    ext ⟨x, t⟩
    rw [mem_epigraph_iff]
    exact EReal.coe_le_coe_iff
  have hclosed_q : IsClosedEFun q := by
    rw [isClosedEFun_iff, hepi_q]
    exact isClosed_le ((continuous_norm.comp continuous_fst).pow 2) continuous_snd
  have hq1 : q (WithLp.toLp 2 ![(1 : ℝ), 0]) = 1 := by
    have hnorm : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    simp [q, hnorm]
  exact ⟨⟨hconv_ι, hclosed_ι, hdom_ι, Optimization.erealIndicator_of_mem
      (Metric.mem_closedBall_self zero_le_one), hι_top⟩,
    ⟨hstrict_q, hstrict_q.isConvexEFun, hclosed_q, hdom_q, by simp [q], hq1⟩⟩

/-- Direct witness for `IsPolygonalChainWithoutHub` with positive cyclic weights `ρ = (1, 1)` and
zero hub weights `ω = (0, 0)`. -/
theorem isPolygonalChainWithoutHub_witness :
    IsPolygonalChainWithoutHub ![(1 : ℝ), 1] ![(0 : ℝ), 0] :=
  (isPolygonalChainWithoutHub_iff _ _).mpr fun i ↦ by fin_cases i <;> norm_num

end AdditionalWitnesses

end Papers.arxiv_2603_00071
