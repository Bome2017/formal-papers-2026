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

public import Papers.arxiv_2603_00071.Formulation

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2603.00071v1`

This module formalizes two concrete counterexamples in `EuclideanSpace ℝ (Fin 2)` for statement
discrepancies in `Heron_Waist_Final.tex` (`arXiv:2603.00071v1`),
each satisfying every standing and local hypothesis of the source statement:

1. **Counterexample to uniqueness (`\label{thm:uniqueness}`, lines 901–908) for `m = 2`**:
   taking `C_0 = \overline{B}((-2, 0), 1/2)`, `C_1 = \overline{B}((2, 0), 1/2)`,
   `S = \overline{B}((0, 0), 1/2)`, and uniform unit weights `ρ = ω = 1`, every set is nonempty,
   closed, bounded, and strictly convex, `IsGeneralPosition C S` holds, and all weights are
   strictly positive, yet every configuration `((-3/2, 0), (3/2, 0), (t, 0))` for `t ∈ [-1/2, 1/2]`
   is optimal with optimal value `9`. In addition, `0 ∈ S ∩ conv(C_0 ∪ C_1)`, showing why
   `IsGeneralPosition` in `\label{def:general_position}` (lines 695–705) does not imply
   `IsSymmetricGeneralPosition`.
2. **Counterexample to the literal converse in the boundary characterization
   (`\label{rem:boundary_characterization}`, line 892)**: for `S = \overline{B}((0, 0), 1)` and
   singleton `{x_1} = {(2, 0)}`, the sets are strictly separated by the hyperplane `x_0 = 3/2`, yet
   at the boundary point `\bar{x} = (-1, 0) ∈ \mathrm{bd}(S)`, the negative normalized radial vector
   `-(‖\bar{x} - x_1‖⁻¹ • (\bar{x} - x_1))` does not belong to `N_S(\bar{x})` and `\bar{x}` is
   not optimal.

## Main declarations

- **Uniqueness counterexample (`m = 2`)**: `Papers.arxiv_2603_00071.counterexChainSets`,
  `Papers.arxiv_2603_00071.counterexChainSets_def`,
  `Papers.arxiv_2603_00071.counterexChainSets_zero`,
  `Papers.arxiv_2603_00071.counterexChainSets_one`, `Papers.arxiv_2603_00071.counterexHubSet`,
  `Papers.arxiv_2603_00071.counterexHubSet_def`, `Papers.arxiv_2603_00071.counterexWeights`,
  `Papers.arxiv_2603_00071.counterexWeights_def`,
  `Papers.arxiv_2603_00071.counterexWeights_apply`, `Papers.arxiv_2603_00071.counterexFamily`,
  `Papers.arxiv_2603_00071.counterexFamily_def`,
  `Papers.arxiv_2603_00071.counterexFamily_fst_zero`,
  `Papers.arxiv_2603_00071.counterexFamily_fst_one`,
  `Papers.arxiv_2603_00071.counterexFamily_snd`,
  `Papers.arxiv_2603_00071.uniqueness_counterexample_m2`,
  `Papers.arxiv_2603_00071.not_thm_uniqueness_m2`,
  `Papers.arxiv_2603_00071.not_isSymmetricGeneralPosition_counterex`.
- **Boundary-characterization converse counterexample**:
  `Papers.arxiv_2603_00071.remCounterexHubSet`,
  `Papers.arxiv_2603_00071.remCounterexHubSet_def`,
  `Papers.arxiv_2603_00071.remCounterexPoint`, `Papers.arxiv_2603_00071.remCounterexPoint_def`,
  `Papers.arxiv_2603_00071.remCounterexBdryPt`,
  `Papers.arxiv_2603_00071.remCounterexBdryPt_def`,
  `Papers.arxiv_2603_00071.boundary_characterization_converse_counterexample`,
  `Papers.arxiv_2603_00071.not_rem_boundary_characterization_iff`.

## Source correspondence

Anchored to Section 3.2 (`\label{subsec:uniqueness}`, lines 884–992) and Definition 3.1
(`\label{def:general_position}`, lines 695–705) of
`Heron_Waist_Final.tex`:
- `\label{thm:uniqueness}` (Theorem 3.6, lines 901–908) and `\label{def:general_position}`
  (lines 695–705): `Papers.arxiv_2603_00071.uniqueness_counterexample_m2`,
  `Papers.arxiv_2603_00071.not_thm_uniqueness_m2`, and
  `Papers.arxiv_2603_00071.not_isSymmetricGeneralPosition_counterex`.
- `\label{rem:boundary_characterization}` (Remark 3.5, lines 884–898, displayed `\iff` on line
  892): `Papers.arxiv_2603_00071.boundary_characterization_converse_counterexample` and
  `Papers.arxiv_2603_00071.not_rem_boundary_characterization_iff`.

## Formalization notes

- For Theorem 3.6 (`\label{thm:uniqueness}`, lines 901–908), `IsGeneralPosition` requires each
  `C_i` to be disjoint from
  `conv((⋃_{j ≠ i} C_j) ∪ S)`, without requiring `S` to be disjoint from `conv(⋃_i C_i)`;
  consequently, two optimal solutions can agree on all chain points and differ only at the hub
  variable when `0 ∈ S ∩ conv(⋃_i C_i)`, as demonstrated by
  `Papers.arxiv_2603_00071.uniqueness_counterexample_m2`,
  `Papers.arxiv_2603_00071.not_thm_uniqueness_m2`, and
  `Papers.arxiv_2603_00071.not_isSymmetricGeneralPosition_counterex`.
- For Remark 3.5 (`\label{rem:boundary_characterization}`, line 892), the forward implication from
  the normal-cone optimality condition to `x̄ ∈ bd(S)` holds under strict separation, whereas the
  displayed `\iff` fails in the converse direction `x̄ ∈ bd(S) → -∑ a_i(x̄) ∈ N_S(x̄)`, as
  witnessed by `Papers.arxiv_2603_00071.boundary_characterization_converse_counterexample` and
  `Papers.arxiv_2603_00071.not_rem_boundary_characterization_iff`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2603_00071

section Helpers

private lemma toLp_fin2_sub_toLp_zero (x y : ℝ) :
    (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![y, 0] =
      WithLp.toLp 2 ![x - y, 0] := by
  ext i
  fin_cases i <;> simp

private lemma norm_toLp_fin2_zero (x : ℝ) :
    ‖(WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2))‖ = |x| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq_eq_abs x

private lemma dist_toLp_fin2_zero (x y : ℝ) :
    dist (WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![y, 0]) = |x - y| := by
  rw [dist_eq_norm, toLp_fin2_sub_toLp_zero, norm_toLp_fin2_zero]

private lemma abs_apply_zero_le_norm (v : EuclideanSpace ℝ (Fin 2)) : |v 0| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)

private lemma coord_zero_bounds_of_mem_closedBall {c y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hy : y ∈ Metric.closedBall c r) : c 0 - r ≤ y 0 ∧ y 0 ≤ c 0 + r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hle : |y 0 - c 0| ≤ r := by
    have h0 : |(y - c) 0| ≤ ‖y - c‖ := abs_apply_zero_le_norm (y - c)
    simpa [PiLp.sub_apply] using h0.trans hy
  have habs := abs_le.mp hle
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### Counterexample to Theorem 3.6 (`m = 2` uniqueness) -/

section UniquenessCounterexample

/-- Chain constraint sets `C_0 = \overline{B}((-2, 0), 1/2)` and `C_1 = \overline{B}((2, 0), 1/2)`
in `EuclideanSpace ℝ (Fin 2)` for the `m = 2` uniqueness counterexample. -/
@[expose] noncomputable def counterexChainSets : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ if i = 0 then Metric.closedBall (WithLp.toLp 2 ![(-2 : ℝ), 0]) (1 / 2)
    else Metric.closedBall (WithLp.toLp 2 ![(2 : ℝ), 0]) (1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.counterexChainSets`. -/
theorem counterexChainSets_def :
    counterexChainSets =
      fun i : Fin 2 ↦ if i = 0 then Metric.closedBall (WithLp.toLp 2 ![(-2 : ℝ), 0]) (1 / 2)
        else Metric.closedBall (WithLp.toLp 2 ![(2 : ℝ), 0]) (1 / 2) := rfl

/-- Evaluation of `Papers.arxiv_2603_00071.counterexChainSets` at index `0`. -/
@[simp, grind =]
theorem counterexChainSets_zero :
    counterexChainSets 0 = Metric.closedBall (WithLp.toLp 2 ![(-2 : ℝ), 0]) (1 / 2) := rfl

/-- Evaluation of `Papers.arxiv_2603_00071.counterexChainSets` at index `1`. -/
@[simp, grind =]
theorem counterexChainSets_one :
    counterexChainSets 1 = Metric.closedBall (WithLp.toLp 2 ![(2 : ℝ), 0]) (1 / 2) := rfl

/-- Hub constraint set `S = \overline{B}((0, 0), 1/2)` in `EuclideanSpace ℝ (Fin 2)` for the
`m = 2` uniqueness counterexample. -/
@[expose] noncomputable def counterexHubSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2603_00071.counterexHubSet`. -/
theorem counterexHubSet_def :
    counterexHubSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := rfl

/-- Uniform strictly positive weight vector `fun _ ↦ 1` on `Fin 2` for the `m = 2` uniqueness
counterexample. -/
@[expose] def counterexWeights : Fin 2 → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `Papers.arxiv_2603_00071.counterexWeights`. -/
theorem counterexWeights_def : counterexWeights = fun _ : Fin 2 ↦ (1 : ℝ) := rfl

/-- Evaluation of `Papers.arxiv_2603_00071.counterexWeights` at any index `i : Fin 2`. -/
@[simp, grind =]
theorem counterexWeights_apply (i : Fin 2) : counterexWeights i = 1 := rfl

/-- Family of feasible configurations `((-3/2, 0), (3/2, 0), (t, 0))` parametrized by `t : ℝ`
for the `m = 2` uniqueness counterexample. -/
@[expose] noncomputable def counterexFamily (t : ℝ) : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)) :=
  ghwpMk
    (fun i : Fin 2 ↦
      if i = 0 then WithLp.toLp 2 ![(-3 / 2 : ℝ), 0] else WithLp.toLp 2 ![(3 / 2 : ℝ), 0])
    (WithLp.toLp 2 ![t, 0])

/-- Definitional unfolding of `Papers.arxiv_2603_00071.counterexFamily`. -/
theorem counterexFamily_def (t : ℝ) :
    counterexFamily t =
      ghwpMk
        (fun i : Fin 2 ↦
          if i = 0 then WithLp.toLp 2 ![(-3 / 2 : ℝ), 0] else WithLp.toLp 2 ![(3 / 2 : ℝ), 0])
        (WithLp.toLp 2 ![t, 0]) := rfl

/-- First chain coordinate of `Papers.arxiv_2603_00071.counterexFamily t`. -/
@[grind =]
theorem counterexFamily_fst_zero (t : ℝ) :
    (counterexFamily t).ofLp.1 0 = WithLp.toLp 2 ![(-3 / 2 : ℝ), 0] := rfl

/-- Second chain coordinate of `Papers.arxiv_2603_00071.counterexFamily t`. -/
@[grind =]
theorem counterexFamily_fst_one (t : ℝ) :
    (counterexFamily t).ofLp.1 1 = WithLp.toLp 2 ![(3 / 2 : ℝ), 0] := rfl

/-- Hub coordinate of `Papers.arxiv_2603_00071.counterexFamily t`. -/
@[grind =]
theorem counterexFamily_snd (t : ℝ) :
    (counterexFamily t).ofLp.2 = WithLp.toLp 2 ![t, 0] := rfl

private lemma counterexChainSets_zero_le {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ counterexChainSets 0) : y 0 ≤ -(3 / 2 : ℝ) := by
  rw [counterexChainSets_zero] at hy
  have h := (coord_zero_bounds_of_mem_closedBall hy).2
  norm_num at h
  exact h

private lemma counterexChainSets_one_ge {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ counterexChainSets 1) : (3 / 2 : ℝ) ≤ y 0 := by
  rw [counterexChainSets_one] at hy
  have h := (coord_zero_bounds_of_mem_closedBall hy).1
  norm_num at h
  exact h

private lemma counterexHubSet_coord_zero_bounds {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ counterexHubSet) : -(1 / 2 : ℝ) ≤ y 0 ∧ y 0 ≤ 1 / 2 := by
  rw [counterexHubSet_def] at hy
  have h := coord_zero_bounds_of_mem_closedBall hy
  simpa using h

private lemma counterex_isGeneralPosition :
    IsGeneralPosition counterexChainSets counterexHubSet := by
  rw [isGeneralPosition_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · let H₀ : Set (EuclideanSpace ℝ (Fin 2)) := {y | -(1 / 2 : ℝ) ≤ y 0}
    have hH₀_conv : Convex ℝ H₀ := by
      intro x hx y hy a b ha hb _
      simp only [H₀, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have hsub : exclConvexHull counterexChainSets counterexHubSet 0 ⊆ H₀ := by
      rw [exclConvexHull_def]
      refine convexHull_min ?_ hH₀_conv
      intro y hy
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hy
      rcases hy with ⟨j, hj, hyj⟩ | hyS
      · have hj1 : j = 1 := Fin.ext (by have := j.isLt; have := Fin.val_ne_of_ne hj; omega)
        subst hj1
        exact le_trans (by norm_num) (counterexChainSets_one_ge hyj)
      · exact (counterexHubSet_coord_zero_bounds hyS).1
    refine Set.disjoint_left.2 fun x hx hx_excl ↦ ?_
    have hx_le := counterexChainSets_zero_le hx
    have hx_ge : -(1 / 2 : ℝ) ≤ x 0 := hsub hx_excl
    linarith
  · let H₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ≤ (1 / 2 : ℝ)}
    have hH₁_conv : Convex ℝ H₁ := by
      intro x hx y hy a b ha hb _
      simp only [H₁, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have hsub : exclConvexHull counterexChainSets counterexHubSet 1 ⊆ H₁ := by
      rw [exclConvexHull_def]
      refine convexHull_min ?_ hH₁_conv
      intro y hy
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hy
      rcases hy with ⟨j, hj, hyj⟩ | hyS
      · have hj0 : j = 0 := Fin.ext (by have := j.isLt; have := Fin.val_ne_of_ne hj; omega)
        subst hj0
        exact le_trans (counterexChainSets_zero_le hyj) (by norm_num)
      · exact (counterexHubSet_coord_zero_bounds hyS).2
    refine Set.disjoint_left.2 fun x hx hx_excl ↦ ?_
    have hx_ge := counterexChainSets_one_ge hx
    have hx_le : x 0 ≤ 1 / 2 := hsub hx_excl
    linarith

private lemma counterex_ghwpObj_ge_nine {u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2))}
    (hu : u ∈ ghwpFeasible counterexChainSets counterexHubSet) :
    9 ≤ ghwpObj counterexWeights counterexWeights u := by
  rw [mem_ghwpFeasible_iff] at hu
  have ha0 : u.ofLp.1 0 0 ≤ -(3 / 2 : ℝ) := counterexChainSets_zero_le (hu.1 0)
  have ha1 : (3 / 2 : ℝ) ≤ u.ofLp.1 1 0 := counterexChainSets_one_ge (hu.1 1)
  set a₀ := u.ofLp.1 0
  set a₁ := u.ofLp.1 1
  set x := u.ofLp.2
  have h01 : (0 : Fin 2) + 1 = 1 := rfl
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  have h_a0a1 : 3 ≤ ‖a₀ - a₁‖ := by
    have hle := abs_apply_zero_le_norm (a₀ - a₁)
    have hneg : -(a₀ - a₁) 0 ≤ |((a₀ - a₁) 0)| := neg_le_abs _
    simp only [PiLp.sub_apply] at hle hneg
    linarith
  have h_a1a0 : 3 ≤ ‖a₁ - a₀‖ := by
    have hle := abs_apply_zero_le_norm (a₁ - a₀)
    have hpos : (a₁ - a₀) 0 ≤ |((a₁ - a₀) 0)| := le_abs_self _
    simp only [PiLp.sub_apply] at hle hpos
    linarith
  have h_a0x : x 0 - a₀ 0 ≤ ‖a₀ - x‖ := by
    have hle := abs_apply_zero_le_norm (a₀ - x)
    have hneg : -(a₀ - x) 0 ≤ |((a₀ - x) 0)| := neg_le_abs _
    simp only [PiLp.sub_apply] at hle hneg
    linarith
  have h_a1x : a₁ 0 - x 0 ≤ ‖a₁ - x‖ := by
    have hle := abs_apply_zero_le_norm (a₁ - x)
    have hpos : (a₁ - x) 0 ≤ |((a₁ - x) 0)| := le_abs_self _
    simp only [PiLp.sub_apply] at hle hpos
    linarith
  rw [ghwpObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [counterexWeights_apply, one_mul, h01, h11]
  change 9 ≤ (‖a₀ - a₁‖ + ‖a₁ - a₀‖) + (‖a₀ - x‖ + ‖a₁ - x‖)
  linarith

private lemma counterexFamily_mem_feasible {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    counterexFamily t ∈ ghwpFeasible counterexChainSets counterexHubSet := by
  rw [mem_ghwpFeasible_iff]
  refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
  · rw [counterexChainSets_zero, counterexFamily_fst_zero, Metric.mem_closedBall,
      dist_toLp_fin2_zero]
    norm_num
  · rw [counterexChainSets_one, counterexFamily_fst_one, Metric.mem_closedBall,
      dist_toLp_fin2_zero]
    norm_num
  · rw [counterexHubSet_def, counterexFamily_snd, Metric.mem_closedBall, dist_zero_right,
      norm_toLp_fin2_zero]
    exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩

private lemma counterexFamily_obj_eq_nine {t : ℝ} (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ghwpObj counterexWeights counterexWeights (counterexFamily t) = 9 := by
  have h01 : (0 : Fin 2) + 1 = 1 := rfl
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  rw [ghwpObj_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [counterexWeights_apply, one_mul, h01, h11, counterexFamily_fst_zero,
    counterexFamily_fst_one, counterexFamily_snd, toLp_fin2_sub_toLp_zero, norm_toLp_fin2_zero]
  have h1 : |(-3 / 2 : ℝ) - 3 / 2| = 3 := by norm_num
  have h2 : |(3 / 2 : ℝ) - -3 / 2| = 3 := by norm_num
  have h3 : |(-3 / 2 : ℝ) - t| = 3 / 2 + t := by
    rw [abs_of_nonpos (by linarith [ht.1])]
    ring
  have h4 : |(3 / 2 : ℝ) - t| = 3 / 2 - t := abs_of_nonneg (by linarith [ht.2])
  rw [h1, h2, h3, h4]
  ring

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing that when `m = 2`, strict convexity of
every constraint set, `IsGeneralPosition`, boundedness of all constraint sets, and strictly
positive weights `ρ = ω = 1` do not force uniqueness of optimal solutions: every configuration
`counterexFamily t` for `t ∈ [-1/2, 1/2]` attains the optimal value `9`. -/
theorem uniqueness_counterexample_m2 :
    (∀ i : Fin 2, (counterexChainSets i).Nonempty ∧ IsClosed (counterexChainSets i) ∧
        Bornology.IsBounded (counterexChainSets i) ∧ StrictConvex ℝ (counterexChainSets i)) ∧
      (counterexHubSet.Nonempty ∧ IsClosed counterexHubSet ∧
        Bornology.IsBounded counterexHubSet ∧ StrictConvex ℝ counterexHubSet) ∧
      IsGeneralPosition counterexChainSets counterexHubSet ∧
      (∀ i : Fin 2, 0 < counterexWeights i) ∧
      (∀ u ∈ ghwpFeasible counterexChainSets counterexHubSet,
        9 ≤ ghwpObj counterexWeights counterexWeights u) ∧
      ghwpOptVal counterexWeights counterexWeights counterexChainSets counterexHubSet = 9 ∧
      (∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet
          (counterexFamily t) ∧
          ghwpObj counterexWeights counterexWeights (counterexFamily t) = 9) ∧
      (∃ u₁ u₂ : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)), u₁ ≠ u₂ ∧
        IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet u₁ ∧
        IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet u₂) ∧
      ¬ ∃! u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet u := by
  have hC : ∀ i : Fin 2, (counterexChainSets i).Nonempty ∧ IsClosed (counterexChainSets i) ∧
      Bornology.IsBounded (counterexChainSets i) ∧ StrictConvex ℝ (counterexChainSets i) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [counterexChainSets_zero]
      exact ⟨Metric.nonempty_closedBall.2 (by norm_num), Metric.isClosed_closedBall,
        Metric.isBounded_closedBall, strictConvex_closedBall ℝ _ _⟩
    · rw [counterexChainSets_one]
      exact ⟨Metric.nonempty_closedBall.2 (by norm_num), Metric.isClosed_closedBall,
        Metric.isBounded_closedBall, strictConvex_closedBall ℝ _ _⟩
  have hS : counterexHubSet.Nonempty ∧ IsClosed counterexHubSet ∧
      Bornology.IsBounded counterexHubSet ∧ StrictConvex ℝ counterexHubSet := by
    rw [counterexHubSet_def]
    exact ⟨Metric.nonempty_closedBall.2 (by norm_num), Metric.isClosed_closedBall,
      Metric.isBounded_closedBall, strictConvex_closedBall ℝ _ _⟩
  have hgp : IsGeneralPosition counterexChainSets counterexHubSet := counterex_isGeneralPosition
  have hpos : ∀ i : Fin 2, 0 < counterexWeights i := fun i ↦ by simp
  have hlow : ∀ u ∈ ghwpFeasible counterexChainSets counterexHubSet,
      9 ≤ ghwpObj counterexWeights counterexWeights u :=
    fun u hu ↦ counterex_ghwpObj_ge_nine hu
  have hfam : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet
        (counterexFamily t) ∧
        ghwpObj counterexWeights counterexWeights (counterexFamily t) = 9 := by
    intro t ht
    have hfeas := counterexFamily_mem_feasible ht
    have hval := counterexFamily_obj_eq_nine ht
    refine ⟨?_, hval⟩
    rw [isGHWPOptimal_iff]
    exact ⟨hfeas, fun v hv ↦ by linarith [hval, hlow v hv]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hopt0 := (hfam 0 h0_mem).1
  have hoptHalf := (hfam (1 / 2) hhalf_mem).1
  have hoptVal :
      ghwpOptVal counterexWeights counterexWeights counterexChainSets counterexHubSet = 9 := by
    have hne : (ghwpFeasible counterexChainSets counterexHubSet).Nonempty :=
      ⟨counterexFamily 0, counterexFamily_mem_feasible h0_mem⟩
    have h_eq := (isGHWPOptimal_iff_eq_ghwpOptVal (fun i ↦ (hpos i).le)
      (fun i ↦ (hpos i).le) hne).mp hopt0
    rw [← h_eq.2, (hfam 0 h0_mem).2]
  have hne : counterexFamily 0 ≠ counterexFamily (1 / 2) := by
    intro heq
    have h0 := congrArg (fun u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)) ↦ u.ofLp.2 0) heq
    simp only [counterexFamily_snd] at h0
    norm_num at h0
  have hex : ∃ u₁ u₂ : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)), u₁ ≠ u₂ ∧
      IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet u₁ ∧
      IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet u₂ :=
    ⟨counterexFamily 0, counterexFamily (1 / 2), hne, hopt0, hoptHalf⟩
  have hnot_uniq : ¬ ∃! u : GHWPPoint 2 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal counterexWeights counterexWeights counterexChainSets counterexHubSet u := by
    rintro ⟨u, _, huniq⟩
    exact hne ((huniq _ hopt0).trans (huniq _ hoptHalf).symm)
  exact ⟨hC, hS, hgp, hpos, hlow, hoptVal, hfam, hex, hnot_uniq⟩

/-- Direct refutation of the universal `m = 2` uniqueness claim in Theorem 3.6
(`\label{thm:uniqueness}`, lines 901–908) under every standing hypothesis of Section 1.2 and every
local hypothesis of Theorem 3.6, witnessed by `uniqueness_counterexample_m2`. -/
theorem not_thm_uniqueness_m2 :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (C : Fin 2 → Set E) (S : Set E),
      (∀ i, (C i).Nonempty) → S.Nonempty →
      (∀ i, IsClosed (C i)) → IsClosed S →
      (∀ i, Convex ℝ (C i)) → Convex ℝ S →
      (∀ i, StrictConvex ℝ (C i)) → StrictConvex ℝ S →
      IsGeneralPosition C S →
      (Bornology.IsBounded S ∨ ∃ i, Bornology.IsBounded (C i)) →
      ∀ (ρ ω : Fin 2 → ℝ),
        (∀ i, 0 ≤ ρ i) → (∀ i, 0 ≤ ω i) →
        IsNondegenerateWeights ρ ω →
        (∀ i, 0 < ρ i) → (∀ i, 0 < ω i) →
        ∃! u : GHWPPoint 2 E, IsGHWPOptimal ρ ω C S u := by
  intro h
  obtain ⟨hC, hS, hgp, hpos, _, _, _, _, hnot_uniq⟩ := uniqueness_counterexample_m2
  exact hnot_uniq (h counterexChainSets counterexHubSet
    (fun i ↦ (hC i).1) hS.1
    (fun i ↦ (hC i).2.1) hS.2.1
    (fun i ↦ (hC i).2.2.2.convex) hS.2.2.2.convex
    (fun i ↦ (hC i).2.2.2) hS.2.2.2
    hgp (Or.inl hS.2.2.1)
    counterexWeights counterexWeights
    (fun i ↦ (hpos i).le) (fun i ↦ (hpos i).le)
    (fun k ↦ by simp only [counterexWeights_apply]; norm_num)
    hpos hpos)

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` lies in both `counterexHubSet` and
`convexHull ℝ (⋃ i, counterexChainSets i)`, demonstrating that `IsGeneralPosition` does not force
`IsSymmetricGeneralPosition`. -/
theorem not_isSymmetricGeneralPosition_counterex :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
        counterexHubSet ∩ convexHull ℝ (⋃ i : Fin 2, counterexChainSets i) ∧
      ¬ Disjoint counterexHubSet (convexHull ℝ (⋃ i : Fin 2, counterexChainSets i)) ∧
      ¬ IsSymmetricGeneralPosition counterexChainSets counterexHubSet := by
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ counterexHubSet := by
    rw [counterexHubSet_def, Metric.mem_closedBall, dist_self]
    norm_num
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (⋃ i : Fin 2, counterexChainSets i) := by
    let a₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-3 / 2 : ℝ), 0]
    let a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), 0]
    have ha₀ : a₀ ∈ convexHull ℝ (⋃ i : Fin 2, counterexChainSets i) := by
      refine subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨0, ?_⟩)
      rw [counterexChainSets_zero, Metric.mem_closedBall, dist_toLp_fin2_zero]
      norm_num
    have ha₁ : a₁ ∈ convexHull ℝ (⋃ i : Fin 2, counterexChainSets i) := by
      refine subset_convexHull ℝ _ (Set.mem_iUnion.2 ⟨1, ?_⟩)
      rw [counterexChainSets_one, Metric.mem_closedBall, dist_toLp_fin2_zero]
      norm_num
    have hmid := (convex_convexHull ℝ (⋃ i : Fin 2, counterexChainSets i)) ha₀ ha₁
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • a₀ + (1 / 2 : ℝ) • a₁ = 0 := by
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, a₀, a₁]
        norm_num
      · simp [a₀, a₁]
    rwa [hzero] at hmid
  have hdisj : ¬ Disjoint counterexHubSet (convexHull ℝ (⋃ i : Fin 2, counterexChainSets i)) :=
    Set.not_disjoint_iff.2 ⟨0, h0S, h0C⟩
  refine ⟨⟨h0S, h0C⟩, hdisj, ?_⟩
  rw [isSymmetricGeneralPosition_iff]
  exact fun h ↦ hdisj h.2

end UniquenessCounterexample

/-! ### Counterexample to Remark 3.5 (boundary characterization converse) -/

section BoundaryCharacterizationCounterexample

/-- Closed unit disk `\overline{B}((0, 0), 1)` in `EuclideanSpace ℝ (Fin 2)` for the
boundary-characterization converse counterexample. -/
@[expose] noncomputable def remCounterexHubSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Definitional unfolding of `Papers.arxiv_2603_00071.remCounterexHubSet`. -/
theorem remCounterexHubSet_def :
    remCounterexHubSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl

/-- Target singleton point `(2, 0)` in `EuclideanSpace ℝ (Fin 2)` strictly separated from
`remCounterexHubSet`. -/
@[expose] noncomputable def remCounterexPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(2 : ℝ), 0]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.remCounterexPoint`. -/
theorem remCounterexPoint_def :
    remCounterexPoint = (WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Boundary point `(-1, 0)` of `remCounterexHubSet` failing both the normal-cone inclusion and
optimality with respect to `remCounterexPoint`. -/
@[expose] noncomputable def remCounterexBdryPt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-1 : ℝ), 0]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.remCounterexBdryPt`. -/
theorem remCounterexBdryPt_def :
    remCounterexBdryPt = (WithLp.toLp 2 ![(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := rfl

/-- Counterexample in `EuclideanSpace ℝ (Fin 2)` showing that under strict hyperplane separation
between the closed strictly convex unit disk `remCounterexHubSet` and the singleton
`{remCounterexPoint}`, a boundary point `remCounterexBdryPt ∈ frontier remCounterexHubSet` need
neither satisfy the normal-cone optimality condition nor minimize the distance to
`remCounterexPoint`. -/
theorem boundary_characterization_converse_counterexample :
    (remCounterexHubSet.Nonempty ∧ IsClosed remCounterexHubSet ∧
        Convex ℝ remCounterexHubSet ∧ Bornology.IsBounded remCounterexHubSet ∧
        StrictConvex ℝ remCounterexHubSet) ∧
      (∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧ ∃ α : ℝ,
        (∀ y ∈ remCounterexHubSet, ⟪a, y⟫_ℝ < α) ∧ α < ⟪a, remCounterexPoint⟫_ℝ) ∧
      remCounterexBdryPt ∈ frontier remCounterexHubSet ∧
      remCounterexBdryPt ≠ remCounterexPoint ∧
      -(‖remCounterexBdryPt - remCounterexPoint‖⁻¹ •
          (remCounterexBdryPt - remCounterexPoint)) ∉
        Optimization.normalCone remCounterexHubSet remCounterexBdryPt ∧
      ∃ y ∈ remCounterexHubSet,
        ‖y - remCounterexPoint‖ < ‖remCounterexBdryPt - remCounterexPoint‖ := by
  have hS : remCounterexHubSet.Nonempty ∧ IsClosed remCounterexHubSet ∧
      Convex ℝ remCounterexHubSet ∧ Bornology.IsBounded remCounterexHubSet ∧
      StrictConvex ℝ remCounterexHubSet := by
    rw [remCounterexHubSet_def]
    exact ⟨Metric.nonempty_closedBall.2 zero_le_one, Metric.isClosed_closedBall,
      convex_closedBall 0 1, Metric.isBounded_closedBall, strictConvex_closedBall ℝ 0 1⟩
  have hsep : ∃ a : EuclideanSpace ℝ (Fin 2), a ≠ 0 ∧ ∃ α : ℝ,
      (∀ y ∈ remCounterexHubSet, ⟪a, y⟫_ℝ < α) ∧ α < ⟪a, remCounterexPoint⟫_ℝ := by
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    have ha_ne : a ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [a] at h0
    refine ⟨a, ha_ne, 3 / 2, fun y hy ↦ ?_, ?_⟩
    · rw [remCounterexHubSet_def, Metric.mem_closedBall, dist_zero_right] at hy
      have hinner : ⟪a, y⟫_ℝ = y 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [a, RCLike.inner_apply]
      have hy0 : y 0 ≤ 1 := (le_abs_self (y 0)).trans ((abs_apply_zero_le_norm y).trans hy)
      linarith
    · have hinner : ⟪a, remCounterexPoint⟫_ℝ = 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, remCounterexPoint_def]
        simp [a, RCLike.inner_apply]
      linarith
  have hbdry : remCounterexBdryPt ∈ frontier remCounterexHubSet := by
    rw [remCounterexHubSet_def, frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
      Metric.mem_sphere, dist_zero_right, remCounterexBdryPt_def, norm_toLp_fin2_zero]
    norm_num
  have hne : remCounterexBdryPt ≠ remCounterexPoint := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [remCounterexBdryPt_def, remCounterexPoint_def] at h0
    norm_num at h0
  have hsub_eq : remCounterexBdryPt - remCounterexPoint = WithLp.toLp 2 ![(-3 : ℝ), 0] := by
    rw [remCounterexBdryPt_def, remCounterexPoint_def, toLp_fin2_sub_toLp_zero]
    norm_num
  have hnorm_eq : ‖remCounterexBdryPt - remCounterexPoint‖ = 3 := by
    rw [hsub_eq, norm_toLp_fin2_zero]
    norm_num
  have hnot_normal :
      -(‖remCounterexBdryPt - remCounterexPoint‖⁻¹ •
          (remCounterexBdryPt - remCounterexPoint)) ∉
        Optimization.normalCone remCounterexHubSet remCounterexBdryPt := by
    rw [Optimization.mem_normalCone_iff]
    intro hmem
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ remCounterexHubSet := by
      rw [remCounterexHubSet_def]
      exact Metric.mem_closedBall_self zero_le_one
    have h0 := hmem.2 0 h0_mem
    have hdir :
        -(‖remCounterexBdryPt - remCounterexPoint‖⁻¹ •
            (remCounterexBdryPt - remCounterexPoint)) =
          WithLp.toLp 2 ![(1 : ℝ), 0] := by
      rw [hnorm_eq, hsub_eq]
      ext i
      fin_cases i
      · simp
      · simp
    have hdiff : (0 : EuclideanSpace ℝ (Fin 2)) - remCounterexBdryPt =
        WithLp.toLp 2 ![(1 : ℝ), 0] := by
      rw [remCounterexBdryPt_def]
      ext i
      fin_cases i <;> simp
    rw [hdir, hdiff, real_inner_self_eq_norm_sq, norm_toLp_fin2_zero] at h0
    norm_num at h0
  have hnot_opt : ∃ y ∈ remCounterexHubSet,
      ‖y - remCounterexPoint‖ < ‖remCounterexBdryPt - remCounterexPoint‖ := by
    refine ⟨0, by rw [remCounterexHubSet_def]; exact Metric.mem_closedBall_self zero_le_one, ?_⟩
    rw [hnorm_eq, zero_sub, norm_neg, remCounterexPoint_def, norm_toLp_fin2_zero]
    norm_num
  exact ⟨hS, hsep, hbdry, hne, hnot_normal, hnot_opt⟩

/-- Direct refutation of the universal `\iff` boundary characterization in Remark 3.5
(`\label{rem:boundary_characterization}`, line 892) under every standing and local hypothesis,
witnessed by `boundary_characterization_converse_counterexample`. -/
theorem not_rem_boundary_characterization_iff :
    ¬ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (n : ℕ) [NeZero n] (S : Set E) (xPts : Fin n → E),
      S.Nonempty → IsClosed S → Convex ℝ S → Bornology.IsBounded S → StrictConvex ℝ S →
      (∃ a : E, a ≠ 0 ∧ ∃ α : ℝ,
        (∀ y ∈ S, ⟪a, y⟫_ℝ < α) ∧ ∀ i : Fin n, α < ⟪a, xPts i⟫_ℝ) →
      ∀ xBar ∈ S,
        (-(∑ i : Fin n, ‖xBar - xPts i‖⁻¹ • (xBar - xPts i)) ∈
            Optimization.normalCone S xBar ↔
          xBar ∈ frontier S) := by
  intro h
  obtain ⟨hS, hsep, hbdry, _, hnot_norm, _⟩ := boundary_characterization_converse_counterexample
  have hx_mem : remCounterexBdryPt ∈ remCounterexHubSet := hS.2.1.frontier_subset hbdry
  have hiff := h 1 remCounterexHubSet (fun _ ↦ remCounterexPoint)
    hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2
    (by obtain ⟨a, ha, α, h1, h2⟩ := hsep; exact ⟨a, ha, α, h1, fun _ ↦ h2⟩)
    remCounterexBdryPt hx_mem
  have hsum : (∑ _i : Fin 1, ‖remCounterexBdryPt - remCounterexPoint‖⁻¹ •
      (remCounterexBdryPt - remCounterexPoint)) =
      ‖remCounterexBdryPt - remCounterexPoint‖⁻¹ • (remCounterexBdryPt - remCounterexPoint) := by
    simp
  rw [hsum] at hiff
  exact hnot_norm (hiff.mpr hbdry)

end BoundaryCharacterizationCounterexample

end Papers.arxiv_2603_00071
