module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Papers.arxiv_2605_08170.Defs
public import Papers.arxiv_2605_08170.SobolevFoundations

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2605_08170.SobolevCompactness
import Papers.arxiv_2605_08170.SobolevEquivalence
import Papers.arxiv_2605_08170.UniversalApproximation
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Burgers Equation Experimental Setup, Hypotheses 1 & 4, and `H^1`-Ball Non-Compactness

This module formalizes Section 5 (, `main.tex:329-410`) and Section 6.1
(`Experimental Setup`, `main.tex:418-446`) of Nicole Hao, *Quantitative Sobolev Approximation
Bounds for Neural Operators with Empirical Validation on Burgers' Equation* (`arXiv:2605.08170v2`)
under standard Lean axioms:

* **Discrete periodic `H^1` norm properties (`Section 6.1`)**: nonnegativity, positive-definiteness,
  constant characterization of zero finite-difference derivatives, linearity, and Cauchy–Schwarz
  inequality (`discretePeriodicH1Inner_cauchy_schwarz`).
* **Continuous `(0, 1)` Burgers domain and non-compactness (`Section 5`, `Section 6.1`,
  `README.md ## Formalization Notes` Item 2)**: bounded Lipschitz regularity of `unitIntervalOpen`,
  non-vacuity of `burgersInitBall R`, formal disproof that `burgersInitBall R` is compact in
  `H^1((0,1))` for any `R > 0` and specifically `R = 0.3`
  (`not_isCompact_closedBall_hilbertSobolevOne`, `not_isCompact_burgersInitBall_pointThree`,
  `exists_seq_burgersInitBall_dist_eq`), and the sharp Rellich–Kondrachov repair from `H^2((0,1))`
  to `H^1((0,1))` (`isPrecompact_sobolevEmbed_closedBall_two_to_one`).
* **Hypothesis 1 (Universal approximability on `(0, 1)`)**: `universal_approximation_burgers_h1`
  and `universal_approximation_burgers_h2_ball`.
* **Hypothesis 4 (Sobolev-norm fidelity & `L^2`-vs-`H^1` separation)**: exact value-and-derivative
  decomposition of `H^1((0, 1))` (`hilbertSobolevOne_norm_sq_eq`,
  `sobolev_value_and_deriv_le_h1_norm`, `tendsto_h1_iff_tendsto_value_and_deriv`), discrete `H^1`
  value-and-derivative control (`discretePeriodic_value_and_deriv_le_h1`), and explicit sequences
  converging to `0` in `L^2` while blowing up in `H^1`-derivative in both discrete
  (`exists_discrete_l2_small_deriv_large`) and continuous
  (`exists_seq_l2_tendsto_zero_h1_deriv_unbounded`) settings.

## Main declarations

* `Papers.arxiv_2605_08170.discretePeriodicH1NormSq_nonneg`,
  `discretePeriodicH1NormSq_eq_zero_iff`, `discretePeriodicDeriv_eq_zero_iff`,
  `discretePeriodicH1Inner_cauchy_schwarz`.
* `Papers.arxiv_2605_08170.isBoundedLipschitzDomain_unitIntervalOpen`,
  `not_isCompact_closedBall_hilbertSobolevOne`, `not_isCompact_burgersInitBall_pointThree`,
  `exists_seq_burgersInitBall_dist_eq`, `isPrecompact_sobolevEmbed_closedBall_two_to_one`.
* `Papers.arxiv_2605_08170.universal_approximation_burgers_h1`,
  `universal_approximation_burgers_h2_ball`.
* `Papers.arxiv_2605_08170.derivIndex1D`, `hilbertSobolevOne_norm_sq_eq`,
  `sobolev_value_and_deriv_le_h1_norm`, `tendsto_h1_iff_tendsto_value_and_deriv`,
  `discretePeriodic_value_and_deriv_le_h1`, `exists_discrete_l2_small_deriv_large`,
  `exists_seq_l2_tendsto_zero_h1_deriv_unbounded`.

## Source correspondence

* Section 5 (`Universal approximability in Sobolev norms`, `main.tex:357-370`):
  `universal_approximation_burgers_h1`, `universal_approximation_burgers_h2_ball`.
* Section 5 (`Compactness of the input set`, `main.tex:390-398`) & Section 6.1
  (`main.tex:425-431`): `not_isCompact_closedBall_hilbertSobolevOne`,
  `not_isCompact_burgersInitBall_pointThree`, `exists_seq_burgersInitBall_dist_eq`,
  `isPrecompact_sobolevEmbed_closedBall_two_to_one`.
* Section 5 (`Sobolev-norm fidelity`, `main.tex:400-410`) & Section 6.1 (`main.tex:435-445`):
  `hilbertSobolevOne_norm_sq_eq`, `sobolev_value_and_deriv_le_h1_norm`,
  `tendsto_h1_iff_tendsto_value_and_deriv`, `discretePeriodic_value_and_deriv_le_h1`,
  `exists_discrete_l2_small_deriv_large`, `exists_seq_l2_tendsto_zero_h1_deriv_unbounded`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Discrete Periodic `H^1` Norm Properties (`Section 6.1`) -/

section DiscretePeriodicH1

/-- Nonnegativity of the discrete periodic `L^2` norm squared. -/
lemma discretePeriodicL2NormSq_nonneg {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    0 ≤ discretePeriodicL2NormSq u := by
  rw [discretePeriodicL2NormSq_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Nonnegativity of the discrete periodic `H^1` norm squared (`Section 6.1`). -/
theorem discretePeriodicH1NormSq_nonneg {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    0 ≤ discretePeriodicH1NormSq u := by
  rw [discretePeriodicH1NormSq_def]
  exact add_nonneg (discretePeriodicL2NormSq_nonneg u)
    (discretePeriodicL2NormSq_nonneg (discretePeriodicDeriv u))

lemma discretePeriodicL2NormSq_eq_zero_iff {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    discretePeriodicL2NormSq u = 0 ↔ u = 0 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [discretePeriodicL2NormSq_def, mul_eq_zero, or_iff_right (one_div_ne_zero hN.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext j
    exact sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
  · rintro rfl j _
    simp

/-- Positive-definiteness of the discrete periodic `H^1` norm (`Section 6.1`). -/
theorem discretePeriodicH1NormSq_eq_zero_iff {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    discretePeriodicH1NormSq u = 0 ↔ u = 0 := by
  rw [discretePeriodicH1NormSq_def,
    add_eq_zero_iff_of_nonneg (discretePeriodicL2NormSq_nonneg u)
      (discretePeriodicL2NormSq_nonneg _),
    discretePeriodicL2NormSq_eq_zero_iff, discretePeriodicL2NormSq_eq_zero_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  ext j
  simp [discretePeriodicDeriv_def, h]

/-- Zero-derivative characterization on the discrete periodic grid: `∂_x u = 0` iff `u` is
constant (`u j = u 0` for all `j : ZMod N`). -/
theorem discretePeriodicDeriv_eq_zero_iff {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    discretePeriodicDeriv u = 0 ↔ ∀ j : ZMod N, u j = u 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · intro h j
    have hstep : ∀ m : ZMod N, u (m + 1) = u m := fun m ↦ by
      have hm := congrFun h m
      simp only [discretePeriodicDeriv_def, Pi.zero_apply, mul_eq_zero, or_iff_right hN,
        sub_eq_zero] at hm
      exact hm
    have hnat : ∀ k : ℕ, u (k : ZMod N) = u 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Nat.cast_succ, hstep, ih]
    rw [← ZMod.natCast_zmod_val j, hnat]
  · intro h
    ext j
    simp [discretePeriodicDeriv_def, h (j + 1), h j]

/-- Linearity of the discrete periodic finite-difference operator under subtraction. -/
lemma discretePeriodicDeriv_sub {N : ℕ} (u v : ZMod N → ℝ) :
    discretePeriodicDeriv (u - v) = discretePeriodicDeriv u - discretePeriodicDeriv v := by
  ext j
  simp only [discretePeriodicDeriv_def, Pi.sub_apply]
  ring

/-- The diagonal discrete periodic `H^1` inner product equals the discrete `H^1` norm squared. -/
lemma discretePeriodicH1Inner_self {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    discretePeriodicH1Inner u u = discretePeriodicH1NormSq u := by
  simp only [discretePeriodicH1Inner_def, discretePeriodicH1NormSq_def, discretePeriodicL2Inner_def,
    discretePeriodicL2NormSq_def, sq]

/-- Quadratic expansion of `discretePeriodicH1NormSq (u + t • v)`. -/
lemma discretePeriodicH1NormSq_add_smul {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) (t : ℝ) :
    discretePeriodicH1NormSq (u + t • v) =
      discretePeriodicH1NormSq u + 2 * t * discretePeriodicH1Inner u v +
        t ^ 2 * discretePeriodicH1NormSq v := by
  simp only [discretePeriodicH1NormSq_def, discretePeriodicH1Inner_def,
    discretePeriodicL2NormSq_def, discretePeriodicL2Inner_def, discretePeriodicDeriv_def,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ j : ZMod N, (u j + t * v j) ^ 2 =
      ∑ j : ZMod N, ((u j) ^ 2 + 2 * t * (u j * v j) + t ^ 2 * (v j) ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ j : ZMod N, ((N : ℝ) * (u (j + 1) + t * v (j + 1) - (u j + t * v j))) ^ 2 =
      ∑ j : ZMod N,
        (((N : ℝ) * (u (j + 1) - u j)) ^ 2 +
          2 * t * (((N : ℝ) * (u (j + 1) - u j)) * ((N : ℝ) * (v (j + 1) - v j))) +
          t ^ 2 * ((N : ℝ) * (v (j + 1) - v j)) ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Cauchy–Schwarz inequality for the discrete periodic `H^1` inner product (`Section 6.1`). -/
theorem discretePeriodicH1Inner_cauchy_schwarz {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    (discretePeriodicH1Inner u v) ^ 2 ≤
      discretePeriodicH1NormSq u * discretePeriodicH1NormSq v := by
  by_cases hv : discretePeriodicH1NormSq v = 0
  · have hquad : ∀ t : ℝ, 0 ≤ discretePeriodicH1NormSq u + 2 * t * discretePeriodicH1Inner u v := by
      intro t
      have h0 := discretePeriodicH1NormSq_nonneg (u + t • v)
      rw [discretePeriodicH1NormSq_add_smul, hv, mul_zero, add_zero] at h0
      exact h0
    have hinner0 : discretePeriodicH1Inner u v = 0 := by
      by_contra hne
      have hbad := hquad (-(discretePeriodicH1NormSq u + 1) / (2 * discretePeriodicH1Inner u v))
      have htwo : 2 * discretePeriodicH1Inner u v ≠ 0 := mul_ne_zero two_ne_zero hne
      field_simp at hbad
      linarith
    rw [hinner0, hv, mul_zero]
    norm_num
  · have hv_pos : 0 < discretePeriodicH1NormSq v :=
      lt_of_le_of_ne (discretePeriodicH1NormSq_nonneg v) (Ne.symm hv)
    have h0 := discretePeriodicH1NormSq_nonneg
      (u + (-(discretePeriodicH1Inner u v / discretePeriodicH1NormSq v)) • v)
    rw [discretePeriodicH1NormSq_add_smul] at h0
    have hclear : 0 ≤ discretePeriodicH1NormSq v *
        (discretePeriodicH1NormSq u +
          2 * -(discretePeriodicH1Inner u v / discretePeriodicH1NormSq v) *
            discretePeriodicH1Inner u v +
          (-(discretePeriodicH1Inner u v / discretePeriodicH1NormSq v)) ^ 2 *
            discretePeriodicH1NormSq v) :=
      mul_nonneg hv_pos.le h0
    have hsimp : discretePeriodicH1NormSq v *
        (discretePeriodicH1NormSq u +
          2 * -(discretePeriodicH1Inner u v / discretePeriodicH1NormSq v) *
            discretePeriodicH1Inner u v +
          (-(discretePeriodicH1Inner u v / discretePeriodicH1NormSq v)) ^ 2 *
            discretePeriodicH1NormSq v) =
        discretePeriodicH1NormSq u * discretePeriodicH1NormSq v -
          (discretePeriodicH1Inner u v) ^ 2 := by
      field_simp
      ring
    linarith

end DiscretePeriodicH1

/-! ### Section 2: `(0, 1)` Burgers Setup, Non-Compactness & Rellich–Kondrachov Repair -/

section BurgersCompactness

/-- Identification of the open unit interval `(0, 1) ⊂ ℝ^1` with the open ball `B(1/2, 1/2)`. -/
lemma unitIntervalOpen_eq_ball :
    (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) =
      Metric.ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  ext x
  rw [SetLike.mem_coe, mem_unitIntervalOpen_iff, Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖x - EuclideanSpace.single 0 (1 / 2 : ℝ)‖ = |x 0 - 1 / 2| := by
    have hsq : ‖x - EuclideanSpace.single 0 (1 / 2 : ℝ)‖ ^ 2 = |x 0 - 1 / 2| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [sq_abs]
    nlinarith [norm_nonneg (x - EuclideanSpace.single 0 (1 / 2 : ℝ)), abs_nonneg (x 0 - 1 / 2)]
  rw [hnorm, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

/-- `(0, 1) ⊂ ℝ^1` is a bounded Lipschitz domain (`Section 6.1`). -/
theorem isBoundedLipschitzDomain_unitIntervalOpen :
    MeasureTheory.IsBoundedLipschitzDomain
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [MeasureTheory.isBoundedLipschitzDomain_iff]
  refine ⟨?_, 1 / 4, 1, ?_⟩
  · rw [unitIntervalOpen_eq_ball]
    exact Metric.isBounded_ball
  · rw [MeasureTheory.hasLipschitzBoundary_iff]
    refine ⟨Nat.one_pos, by norm_num, by norm_num, unitIntervalOpen.isOpen, fun z hz ↦ ?_⟩
    have hfr : frontier (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) =
        {EuclideanSpace.single 0 (0 : ℝ), EuclideanSpace.single 0 (1 : ℝ)} := by
      have hcl : closure (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) =
          {x | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
        rw [unitIntervalOpen_eq_ball, closure_ball (EuclideanSpace.single 0 (1 / 2 : ℝ))
          (by norm_num)]
        ext x
        rw [Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq]
        have hnorm : ‖x - EuclideanSpace.single 0 (1 / 2 : ℝ)‖ = |x 0 - 1 / 2| := by
          have hsq : ‖x - EuclideanSpace.single 0 (1 / 2 : ℝ)‖ ^ 2 = |x 0 - 1 / 2| ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
            simp [sq_abs]
          nlinarith [norm_nonneg (x - EuclideanSpace.single 0 (1 / 2 : ℝ)),
            abs_nonneg (x 0 - 1 / 2)]
        rw [hnorm, abs_le]
        constructor <;> intro h <;> constructor <;> linarith
      rw [frontier, unitIntervalOpen.isOpen.interior_eq, hcl]
      ext x
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, SetLike.mem_coe, mem_unitIntervalOpen_iff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, hnot⟩
        by_cases hx0 : x 0 = 0
        · left; ext i; fin_cases i; simp [hx0]
        · right
          have hx1 : x 0 = 1 := by
            by_contra hne1
            exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 hne1⟩
          ext i; fin_cases i; simp [hx1]
      · rintro (rfl | rfl) <;> simp
    have hcyl : ∀ y : EuclideanSpace ℝ (Fin 1),
        y ∈ MeasureTheory.boundaryCylinder 1 (1 / 4) 1 ↔ |y 0| < 1 := by
      intro y
      rw [MeasureTheory.mem_boundaryCylinder]
      have ht : MeasureTheory.tangentialCoord y = 0 := by
        ext i; exact Fin.elim0 i
      have hv : MeasureTheory.verticalCoord y = y 0 :=
        MeasureTheory.verticalCoord_apply_of_pos Nat.one_pos y
      rw [ht, norm_zero, hv]
      norm_num
    have hvert : ∀ y : EuclideanSpace ℝ (Fin 1), MeasureTheory.verticalCoord y = y 0 :=
      MeasureTheory.verticalCoord_apply_of_pos Nat.one_pos
    rw [hfr, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · refine ⟨⟨EuclideanSpace.single 0 (0 : ℝ), LinearIsometryEquiv.refl ℝ _, fun _ ↦ 0⟩,
        rfl, rfl, fun _ _ ↦ by norm_num, ?_⟩
      rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff]
      have hfrom : ∀ y : EuclideanSpace ℝ (Fin 1),
          (⟨EuclideanSpace.single 0 (0 : ℝ), LinearIsometryEquiv.refl ℝ _, fun _ ↦ 0⟩ :
            MeasureTheory.BoundaryGraphChart 1).fromCoord y = y := by
        intro y
        rw [MeasureTheory.BoundaryGraphChart.fromCoord_apply]
        change EuclideanSpace.single 0 (0 : ℝ) + y = y
        ext i; fin_cases i; simp
      constructor <;> ext y <;>
        simp only [Set.mem_inter_iff, MeasureTheory.BoundaryGraphChart.mem_image_toCoord,
          hfrom, hcyl, Set.mem_ofPred_eq, hvert, SetLike.mem_coe, mem_unitIntervalOpen_iff,
          hfr, Set.mem_insert_iff, Set.mem_singleton_iff]
      · constructor
        · rintro ⟨⟨h0, _⟩, hy⟩; exact ⟨hy, h0⟩
        · rintro ⟨hy, h0⟩; exact ⟨⟨h0, (abs_lt.mp hy).2⟩, hy⟩
      · constructor
        · rintro ⟨rfl | rfl, hy⟩
          · exact ⟨hy, by simp⟩
          · simp at hy
        · rintro ⟨hy, hy0⟩
          refine ⟨Or.inl ?_, hy⟩
          ext i; fin_cases i; simp [hy0]
    · refine ⟨⟨EuclideanSpace.single 0 (1 : ℝ), LinearIsometryEquiv.neg ℝ, fun _ ↦ 0⟩,
        rfl, rfl, fun _ _ ↦ by norm_num, ?_⟩
      rw [MeasureTheory.BoundaryGraphChart.matchesCylinder_iff]
      have hfrom : ∀ y : EuclideanSpace ℝ (Fin 1),
          (⟨EuclideanSpace.single 0 (1 : ℝ), LinearIsometryEquiv.neg ℝ, fun _ ↦ 0⟩ :
            MeasureTheory.BoundaryGraphChart 1).fromCoord y =
              EuclideanSpace.single 0 (1 : ℝ) - y := by
        intro y
        rw [MeasureTheory.BoundaryGraphChart.fromCoord_apply]
        change EuclideanSpace.single 0 (1 : ℝ) + (-y) = _
        rw [sub_eq_add_neg]
      constructor <;> ext y <;>
        simp only [Set.mem_inter_iff, MeasureTheory.BoundaryGraphChart.mem_image_toCoord,
          hfrom, hcyl, Set.mem_ofPred_eq, hvert, SetLike.mem_coe, mem_unitIntervalOpen_iff,
          hfr, Set.mem_insert_iff, Set.mem_singleton_iff]
      · simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]
        constructor
        · rintro ⟨⟨_, h1⟩, hy⟩; exact ⟨hy, by linarith⟩
        · rintro ⟨hy, h0⟩; exact ⟨⟨by linarith [(abs_lt.mp hy).2], by linarith⟩, hy⟩
      · constructor
        · rintro ⟨hmem, hy⟩
          refine ⟨hy, ?_⟩
          rcases hmem with h0 | h1
          · have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
            simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte] at this
            linarith [(abs_lt.mp hy).2]
          · have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h1
            simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte] at this
            linarith
        · rintro ⟨hy, hy0⟩
          refine ⟨Or.inr ?_, hy⟩
          ext i; fin_cases i; simp [hy0]

/-- Nonemptiness of the open unit interval `(0, 1) ⊂ ℝ^1`. -/
lemma unitIntervalOpen_nonempty :
    (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
  refine ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_⟩
  rw [SetLike.mem_coe, mem_unitIntervalOpen_iff]
  simp only [PiLp.single_apply, ↓reduceIte]
  norm_num

/-- Non-vacuity witness: for any `R > 0`, `burgersInitBall R` contains a nonzero element of
`H^1((0,1))`. -/
theorem exists_nonzero_mem_burgersInitBall {R : ℝ} (hR : 0 < R) :
    ∃ u : HilbertSobolevSpace unitIntervalOpen 1, u ∈ burgersInitBall R ∧ u ≠ 0 := by
  obtain ⟨b⟩ := exists_nat_hilbertBasis_hilbertSobolevSpace Nat.one_pos unitIntervalOpen_nonempty 1
  refine ⟨R • b 0, ?_, ?_⟩
  · rw [mem_burgersInitBall_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR, b.orthonormal.1 0,
      mul_one]
  · intro h0
    have hn : ‖R • b 0‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, b.orthonormal.1 0, mul_one]
    rw [h0, norm_zero] at hn
    linarith

/-- **Disproof of `H^1`-ball compactness (`Section 5`, `Section 6.1`,
`main.tex:390-398, 425-431`)**:
for every radius `R > 0`, the closed ball `burgersInitBall R = {u_0 ∈ H^1((0,1)) | ‖u_0‖_{H^1} ≤ R}`
is **not** compact in `H^1((0,1))`. -/
theorem not_isCompact_closedBall_hilbertSobolevOne {R : ℝ} (hR : 0 < R) :
    ¬ IsCompact (burgersInitBall R) := by
  intro hcomp
  rw [burgersInitBall_def] at hcomp
  exact not_finiteDimensional_hilbertSobolevSpace Nat.one_pos unitIntervalOpen_nonempty 1
    (FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℝ) hR hcomp)

/-- Specialization to the paper's parameter `R = 0.3` (`burgersDefaultRadius`). -/
theorem not_isCompact_burgersInitBall_pointThree :
    ¬ IsCompact (burgersInitBall burgersDefaultRadius) := by
  rw [burgersDefaultRadius_def]
  exact not_isCompact_closedBall_hilbertSobolevOne (by norm_num)

/-- Explicit separated sequence in `burgersInitBall R`: scaling an orthonormal Hilbert basis of
`H^1((0,1))` by `R > 0` yields a sequence in `burgersInitBall R` with pairwise distance
`R * √2 > 0`, which therefore admits no convergent subsequence. -/
theorem exists_seq_burgersInitBall_dist_eq {R : ℝ} (hR : 0 < R) :
    ∃ u : ℕ → HilbertSobolevSpace unitIntervalOpen 1,
      (∀ n, u n ∈ burgersInitBall R) ∧
      ∀ m n, m ≠ n → dist (u m) (u n) = R * Real.sqrt 2 := by
  obtain ⟨b⟩ := exists_nat_hilbertBasis_hilbertSobolevSpace Nat.one_pos unitIntervalOpen_nonempty 1
  refine ⟨fun n ↦ R • b n, fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · simp only [mem_burgersInitBall_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      b.orthonormal.1 n, mul_one, le_refl]
  · have hdiff : R • b m - R • b n = R • (b m - b n) := (smul_sub R (b m) (b n)).symm
    have hsq : ‖b m - b n‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.1 m, b.orthonormal.1 n, b.orthonormal.2 hmn]
      ring
    have hbnorm : ‖b m - b n‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (b m - b n)), hsq]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hbnorm]

/-- **Sharp Rellich–Kondrachov repair (`Section 2.2`, `Section 6.1`)**: for `d = 1` and `t = 1`, the
Rellich–Kondrachov condition `s > t + d / 2 = 3 / 2` holds at `s = 2`, so the image in `H^1((0,1))`
of every bounded `H^2((0,1))`-ball `Metric.closedBall 0 R` (`R > 0`) is precompact. -/
theorem isPrecompact_sobolevEmbed_closedBall_two_to_one {R : ℝ} (hR : 0 < R) :
    IsCompact
      (closure
        (sobolevEmbedL (Ω := unitIntervalOpen) (by decide : 1 ≤ 2) ''
          Metric.closedBall (0 : HilbertSobolevSpace unitIntervalOpen 2) R)) := by
  have hK : IsCompactOperator (sobolevEmbedL (Ω := unitIntervalOpen) (by decide : 1 ≤ 2)) :=
    isCompactOperator_sobolevEmbedL_of_lt isBoundedLipschitzDomain_unitIntervalOpen
      (by decide : 1 < 2)
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall _ hR).mp hK

end BurgersCompactness

/-! ### Section 3: Hypotheses 1 and 4 (`Section 5`, `main.tex:357-410, 435-445`) -/

section Hypotheses

/-- **Hypothesis 1 (`Universal approximability in Sobolev norms`, `main.tex:357-370`)**:
every continuous operator `𝒢 : H^1((0,1)) → H^1((0,1))` can be uniformly approximated within `ε > 0`
on any compact subset `K ⊂ H^1((0,1))` by a finite-rank ReLU neural operator. -/
theorem universal_approximation_burgers_h1
    {𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1}
    (h𝒢 : Continuous 𝒢)
    {K : Set (HilbertSobolevSpace unitIntervalOpen 1)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : FiniteRankNeuralOperator
        (HilbertSobolevSpace unitIntervalOpen 1) (HilbertSobolevSpace unitIntervalOpen 1),
      ∀ f ∈ K, ‖𝒢 f - G.eval f‖ < ε := by
  obtain ⟨b⟩ := exists_nat_hilbertBasis_hilbertSobolevSpace Nat.one_pos unitIntervalOpen_nonempty 1
  exact exists_finiteRankNeuralOperator_approx b b h𝒢 hK hε

/-- **Hypothesis 1 on Bounded `H^2((0,1))`-Balls (`Section 5`, `Section 6.1`)**:
under the repaired `H^2((0,1))` initial-data compactness condition (`R > 0`), any continuous
solution operator `𝒢 : H^1((0,1)) → H^1((0,1))` is uniformly approximated within `ε > 0` on
`closure (sobolevEmbedL _ '' closedBall 0 R)` by a finite-rank ReLU neural operator. -/
theorem universal_approximation_burgers_h2_ball
    {𝒢 : HilbertSobolevSpace unitIntervalOpen 1 → HilbertSobolevSpace unitIntervalOpen 1}
    (h𝒢 : Continuous 𝒢) {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : FiniteRankNeuralOperator
        (HilbertSobolevSpace unitIntervalOpen 1) (HilbertSobolevSpace unitIntervalOpen 1),
      ∀ f ∈ closure
          (sobolevEmbedL (Ω := unitIntervalOpen) (by decide : 1 ≤ 2) ''
            Metric.closedBall (0 : HilbertSobolevSpace unitIntervalOpen 2) R),
        ‖𝒢 f - G.eval f‖ < ε :=
  universal_approximation_burgers_h1 h𝒢 (isPrecompact_sobolevEmbed_closedBall_two_to_one hR) hε

/-- First-order derivative multi-index `(1) ∈ MultiIndexLe 1 1` on `ℝ^1`. -/
def derivIndex1D : MultiIndexLe 1 1 :=
  ⟨Pi.single 0 1, by simp⟩

/-- Coordinate multi-index underlying `derivIndex1D`. -/
lemma derivIndex1D_val : (derivIndex1D.1 : MultiIndex 1) = Pi.single 0 1 := by
  rfl

/-- Distinctness of the order-0 and order-1 multi-indices in `MultiIndexLe 1 1`. -/
lemma zeroMultiIndexLe_ne_derivIndex1D : zeroMultiIndexLe 1 1 ≠ derivIndex1D := by
  intro h
  have h0 := congr_fun (congrArg Subtype.val h) 0
  simp [zeroMultiIndexLe_val, derivIndex1D_val] at h0

/-- Exhaustion of `MultiIndexLe 1 1`: every multi-index of order `≤ 1` in `1D` is `0` or `1`. -/
lemma multiIndexLe_one_one_cases (α : MultiIndexLe 1 1) :
    α = zeroMultiIndexLe 1 1 ∨ α = derivIndex1D := by
  have hord : α.1 0 ≤ 1 := by
    simpa [multiIndexOrder_def] using α.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hord with h0 | h1
  · left
    apply Subtype.ext
    ext i
    fin_cases i
    simp [zeroMultiIndexLe_val, h0]
  · right
    apply Subtype.ext
    ext i
    fin_cases i
    simp [derivIndex1D_val, h1]

/-- **Exact `H^1((0,1))` Value-Plus-Derivative Decomposition (`Hypothesis 4`,
`main.tex:400-410, 435-445`)**:
`‖u‖_{H^1((0,1))}^2 = ‖u‖_{L^2((0,1))}^2 + ‖∂_x u‖_{L^2((0,1))}^2`. -/
theorem hilbertSobolevOne_norm_sq_eq (u : HilbertSobolevSpace unitIntervalOpen 1) :
    ‖u‖ ^ 2 = ‖u.value‖ ^ 2 + ‖u.weakDeriv derivIndex1D‖ ^ 2 := by
  rw [u.norm_sq_eq_sum_norm_sq]
  have huniv : (Finset.univ : Finset (MultiIndexLe 1 1)) =
      {zeroMultiIndexLe 1 1, derivIndex1D} := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact multiIndexLe_one_one_cases α
  rw [huniv, Finset.sum_pair zeroMultiIndexLe_ne_derivIndex1D,
    HilbertSobolevSpace.weakDeriv_zero]

/-- **Hypothesis 4 (`Sobolev-norm fidelity`, `main.tex:400-410`)**:
`H^1((0,1))` error bounds both `L^2((0,1))` function-value error and `L^2((0,1))` spatial
derivative error. -/
theorem sobolev_value_and_deriv_le_h1_norm
    (u v : HilbertSobolevSpace unitIntervalOpen 1) :
    ‖u.value - v.value‖ ≤ ‖u - v‖ ∧
      ‖u.weakDeriv derivIndex1D - v.weakDeriv derivIndex1D‖ ≤ ‖u - v‖ := by
  have hsq := hilbertSobolevOne_norm_sq_eq (u - v)
  have hval : (u - v).value = u.value - v.value := by
    rw [sub_eq_add_neg, HilbertSobolevSpace.value_add, ← neg_one_smul ℝ v,
      HilbertSobolevSpace.value_smul, neg_one_smul, sub_eq_add_neg]
  have hder : (u - v).weakDeriv derivIndex1D =
      u.weakDeriv derivIndex1D - v.weakDeriv derivIndex1D := by
    rw [sub_eq_add_neg, HilbertSobolevSpace.weakDeriv_add, ← neg_one_smul ℝ v,
      HilbertSobolevSpace.weakDeriv_smul, neg_one_smul, sub_eq_add_neg]
  rw [hval, hder] at hsq
  have h1sq : ‖u.value - v.value‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u.weakDeriv derivIndex1D - v.weakDeriv derivIndex1D‖]
  have h2sq : ‖u.weakDeriv derivIndex1D - v.weakDeriv derivIndex1D‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u.value - v.value‖]
  exact ⟨by nlinarith [norm_nonneg (u.value - v.value), norm_nonneg (u - v)],
    by
      nlinarith [norm_nonneg (u.weakDeriv derivIndex1D - v.weakDeriv derivIndex1D),
        norm_nonneg (u - v)]⟩

/-- Convergence in `H^1((0,1))` is equivalent to simultaneous `L^2((0,1))` convergence of function
values and weak derivatives (`Hypothesis 4`). -/
theorem tendsto_h1_iff_tendsto_value_and_deriv
    {u : ℕ → HilbertSobolevSpace unitIntervalOpen 1}
    {u₀ : HilbertSobolevSpace unitIntervalOpen 1} :
    Tendsto u atTop (𝓝 u₀) ↔
      Tendsto (fun n ↦ (u n).value) atTop (𝓝 u₀.value) ∧
      Tendsto (fun n ↦ (u n).weakDeriv derivIndex1D) atTop (𝓝 (u₀.weakDeriv derivIndex1D)) := by
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun n hn ↦ by
        rw [dist_eq_norm]
        exact (sobolev_value_and_deriv_le_h1_norm (u n) u₀).1.trans_lt
          (by simpa [dist_eq_norm] using hN n hn)⟩
    · obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun n hn ↦ by
        rw [dist_eq_norm]
        exact (sobolev_value_and_deriv_le_h1_norm (u n) u₀).2.trans_lt
          (by simpa [dist_eq_norm] using hN n hn)⟩
  · rintro ⟨h1, h2⟩ ε hε
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) hε2
    obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) hε2
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have e1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
    have e2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
    rw [dist_eq_norm] at e1 e2 ⊢
    have hsq := hilbertSobolevOne_norm_sq_eq (u n - u₀)
    have hval : (u n - u₀).value = (u n).value - u₀.value := by
      rw [sub_eq_add_neg, HilbertSobolevSpace.value_add, ← neg_one_smul ℝ u₀,
        HilbertSobolevSpace.value_smul, neg_one_smul, sub_eq_add_neg]
    have hder : (u n - u₀).weakDeriv derivIndex1D =
        (u n).weakDeriv derivIndex1D - u₀.weakDeriv derivIndex1D := by
      rw [sub_eq_add_neg, HilbertSobolevSpace.weakDeriv_add, ← neg_one_smul ℝ u₀,
        HilbertSobolevSpace.weakDeriv_smul, neg_one_smul, sub_eq_add_neg]
    rw [hval, hder] at hsq
    have hlt_sq : ‖u n - u₀‖ ^ 2 < ε ^ 2 := by
      have hsum : ‖(u n).value - u₀.value‖ ^ 2 +
          ‖(u n).weakDeriv derivIndex1D - u₀.weakDeriv derivIndex1D‖ ^ 2 <
          (ε / 2) ^ 2 + (ε / 2) ^ 2 := by
        nlinarith [norm_nonneg ((u n).value - u₀.value),
          norm_nonneg ((u n).weakDeriv derivIndex1D - u₀.weakDeriv derivIndex1D)]
      nlinarith [hsq, hsum, sq_nonneg ε]
    nlinarith [norm_nonneg (u n - u₀), hε]

/-- **Discrete Periodic `H^1` Value and Derivative Fidelity (`Section 6.1`, `main.tex:435-445`)**:
small discrete `H^1` loss simultaneously bounds both the discrete `L^2` value error and the
discrete `L^2` finite-difference gradient error. -/
theorem discretePeriodic_value_and_deriv_le_h1 {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    discretePeriodicL2NormSq (u - v) ≤ discretePeriodicH1NormSq (u - v) ∧
      discretePeriodicL2NormSq (discretePeriodicDeriv u - discretePeriodicDeriv v) ≤
        discretePeriodicH1NormSq (u - v) := by
  rw [discretePeriodicH1NormSq_def, ← discretePeriodicDeriv_sub]
  exact ⟨le_add_of_nonneg_right (discretePeriodicL2NormSq_nonneg _),
    le_add_of_nonneg_left (discretePeriodicL2NormSq_nonneg _)⟩

/-- **Discrete `L^2`-vs-`H^1` Separation (`Hypothesis 4`, `main.tex:400-410, 435-445`)**:
small discrete `L^2` norm does not control the discrete spatial derivative `∂_x u`: for every
`ε > 0` and `M : ℝ`, there exists a periodic grid function with `‖u‖_{L^2}^2 < ε` and
`‖∂_x u‖_{L^2}^2 > M`. -/
theorem exists_discrete_l2_small_deriv_large (ε M : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N) (u : ZMod N → ℝ),
      discretePeriodicL2NormSq u < ε ∧
      M < discretePeriodicL2NormSq (discretePeriodicDeriv u) := by
  let k : ℕ := Nat.ceil (max ε⁻¹ M) + 1
  let m : ℕ := (k + 1) ^ 2
  let N : ℕ := 2 * m
  have hN_pos : 0 < N := by positivity
  have : NeZero N := ⟨hN_pos.ne'⟩
  let u : ZMod N → ℝ := fun j ↦ ((k : ℝ) + 1)⁻¹ * (if Even j.val then 1 else -1)
  have hL2 : discretePeriodicL2NormSq u = ((k : ℝ) + 1) ^ (-2 : ℤ) := by
    rw [discretePeriodicL2NormSq_def]
    have hsq : ∀ j : ZMod N, (u j) ^ 2 = (((k : ℝ) + 1)⁻¹) ^ 2 := fun j ↦ by
      dsimp [u]
      split_ifs <;> ring
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [← mul_assoc, one_div_mul_cancel hN_ne, one_mul, zpow_neg, zpow_two, inv_pow]
    ring
  have hstep_sq : ∀ j : ZMod N, (u (j + 1) - u j) ^ 2 = 4 * (((k : ℝ) + 1)⁻¹) ^ 2 := by
    intro j
    have h1_lt : 1 < N := by
      have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
      dsimp [N]
      omega
    have : Fact (1 < N) := ⟨h1_lt⟩
    have hval : (j + 1).val = (j.val + 1) % N := by
      rw [ZMod.val_add, ZMod.val_one]
    have hparity : (j + 1).val % 2 = (j.val + 1) % 2 := by
      rw [hval, Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]
    have hev_iff : Even (j + 1).val ↔ ¬ Even j.val := by
      rw [Nat.even_iff, Nat.even_iff, hparity]
      omega
    dsimp [u]
    rcases Nat.even_or_odd j.val with hj | hj
    · have hj1 : ¬ Even (j + 1).val := fun h1 ↦ hev_iff.mp h1 hj
      simp only [hj, ↓reduceIte, hj1]
      ring
    · have hj0 : ¬ Even j.val := Nat.not_even_iff_odd.mpr hj
      have hj1 : Even (j + 1).val := hev_iff.mpr hj0
      simp only [hj0, ↓reduceIte, hj1]
      ring
  have hderiv_sq : discretePeriodicL2NormSq (discretePeriodicDeriv u) =
      16 * ((k : ℝ) + 1) ^ 2 := by
    rw [discretePeriodicL2NormSq_def]
    have hterm : ∀ j : ZMod N, (discretePeriodicDeriv u j) ^ 2 = 16 * ((k : ℝ) + 1) ^ 2 := by
      intro j
      rw [discretePeriodicDeriv_def, mul_pow, hstep_sq j]
      have hN_eq : (N : ℝ) = 2 * ((k : ℝ) + 1) ^ 2 := by
        dsimp [N, m]; push_cast; ring
      rw [hN_eq]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
  have hk_gt_eps : ε⁻¹ < (k : ℝ) + 1 := by
    have h1 : ε⁻¹ ≤ (Nat.ceil (max ε⁻¹ M) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    dsimp [k]; push_cast; linarith
  have hk_gt_M : M < (k : ℝ) + 1 := by
    have h1 : M ≤ (Nat.ceil (max ε⁻¹ M) : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    dsimp [k]; push_cast; linarith
  refine ⟨N, inferInstance, u, ?_, ?_⟩
  · rw [hL2, zpow_neg, zpow_two, inv_lt_comm₀ (by positivity) hε]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  · rw [hderiv_sq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith

/-- **Continuous `L^2`-vs-`H^1` Separation (`Hypothesis 4`, `Section 5`, `main.tex:400-410`)**:
there exists a sequence `f : ℕ → H^1((0,1))` converging to `0` in `L^2((0,1))` whose spatial
derivative norm `‖∂_x f_n‖_{L^2((0,1))}` diverges to `+∞`. -/
theorem exists_seq_l2_tendsto_zero_h1_deriv_unbounded :
    ∃ f : ℕ → HilbertSobolevSpace unitIntervalOpen 1,
      Tendsto (fun n ↦ ‖(f n).value‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(f n).weakDeriv derivIndex1D‖) atTop atTop := by
  let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  obtain ⟨ψ, hψ_ts, hψ_cs, hψ_cd, _, hψ_c⟩ :=
    exists_contDiff_tsupport_subset (x := c) (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  let dψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ lineDeriv ℝ ψ x e₀
  have hdψ_cd : ContDiff ℝ (⊤ : ℕ∞) dψ := by
    have heq : dψ = fun x ↦ fderiv ℝ ψ x e₀ := by
      ext x
      exact ((hψ_cd.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
    rw [heq]
    exact (hψ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdψ_ts : tsupport dψ ⊆ tsupport ψ := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport ψ)
    by_contra hnx
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hzero : EqOn ψ 0 (tsupport ψ)ᶜ := fun y hy ↦ by
      by_contra hy0; exact hy (subset_tsupport ψ hy0)
    have hd0 : dψ x = 0 := by
      dsimp [dψ]
      rw [Filter.EventuallyEq.lineDeriv_eq
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hnx) hzero)]
      simp [lineDeriv]
    exact hx hd0
  have hdψ_cs : HasCompactSupport dψ :=
    IsCompact.of_isClosed_subset hψ_cs.isCompact (isClosed_tsupport _) hdψ_ts
  have hdψ_int_pos : 0 < ∫ x, (dψ x) ^ 2 := by
    have hsq_cont : Continuous fun x ↦ (dψ x) ^ 2 := hdψ_cd.continuous.pow 2
    have hsq_cs : HasCompactSupport fun x ↦ (dψ x) ^ 2 :=
      hdψ_cs.comp_left (zero_pow two_ne_zero)
    have hsq_int : Integrable (fun x ↦ (dψ x) ^ 2) volume :=
      hsq_cont.integrable_of_hasCompactSupport hsq_cs
    have hnn : 0 ≤ ∫ x, (dψ x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn (fun heq0 ↦ ?_)
    have hae0 : (fun x ↦ (dψ x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp heq0.symm
    have h0_all : ∀ x, dψ x = 0 := fun x ↦ by
      have hsq_eq : (fun y ↦ (dψ y) ^ 2) = 0 :=
        hsq_cont.ae_eq_iff_eq volume continuous_zero |>.mp hae0
      exact sq_eq_zero_iff.mp (congrFun hsq_eq x)
    have hf0 : ∀ x, fderiv ℝ ψ x = 0 := fun x ↦ by
      ext v
      have hv : v = (v 0) • e₀ := by
        ext i; fin_cases i; simp [e₀]
      rw [hv, ContinuousLinearMap.map_smul, zero_apply, smul_eq_mul]
      have hline : fderiv ℝ ψ x e₀ = dψ x :=
        ((hψ_cd.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv).symm
      rw [hline, h0_all x, mul_zero]
    have hconst := is_const_of_fderiv_eq_zero (hψ_cd.differentiable (by simp)) hf0
      c (EuclideanSpace.single 0 (2 : ℝ))
    have h2_out : EuclideanSpace.single 0 (2 : ℝ) ∉ Metric.ball c (1 / 4 : ℝ) := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt]
      have hval : ‖EuclideanSpace.single 0 (2 : ℝ) - c‖ = 3 / 2 := by
        have hsq : ‖EuclideanSpace.single 0 (2 : ℝ) - c‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
          simp [c]
          norm_num
        nlinarith [norm_nonneg (EuclideanSpace.single 0 (2 : ℝ) - c)]
      linarith
    have hψ2 : ψ (EuclideanSpace.single 0 (2 : ℝ)) = 0 := by
      by_contra hnz
      exact h2_out (hψ_ts (subset_tsupport ψ hnz))
    rw [hψ_c, hψ2] at hconst
    exact one_ne_zero hconst
  let T : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun n x ↦ c + ((n : ℝ) + 1) • (x - c)
  let ψn : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n x ↦ ψ (T n x)
  let dψn : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n x ↦ ((n : ℝ) + 1) * dψ (T n x)
  have hT_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (T n) := fun n ↦
    contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul ((n : ℝ) + 1))
  have hψn_ts : ∀ n, tsupport (ψn n) ⊆ Metric.closedBall c (1 / 4 : ℝ) := by
    intro n
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    have hTx : T n x ∈ Metric.ball c (1 / 4 : ℝ) := hψ_ts (subset_tsupport ψ hx)
    rw [Metric.mem_ball, dist_eq_norm] at hTx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : T n x - c = ((n : ℝ) + 1) • (x - c) := by dsimp [T]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hTx
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : ‖x - c‖ ≤ ((n : ℝ) + 1) * ‖x - c‖ := le_mul_of_one_le_left (norm_nonneg _) hn1
    exact hle.trans hTx.le
  have hdψn_ts : ∀ n, tsupport (dψn n) ⊆ Metric.closedBall c (1 / 4 : ℝ) := by
    intro n
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    have hnz : dψ (T n x) ≠ 0 := right_ne_zero_of_mul hx
    have hTx : T n x ∈ Metric.ball c (1 / 4 : ℝ) := hψ_ts (hdψ_ts (subset_tsupport dψ hnz))
    rw [Metric.mem_ball, dist_eq_norm] at hTx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : T n x - c = ((n : ℝ) + 1) • (x - c) := by dsimp [T]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hTx
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : ‖x - c‖ ≤ ((n : ℝ) + 1) * ‖x - c‖ := le_mul_of_one_le_left (norm_nonneg _) hn1
    exact hle.trans hTx.le
  have hsub_unit : Metric.closedBall c (1 / 4 : ℝ) ⊆
      (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [unitIntervalOpen_eq_ball]
    exact Metric.closedBall_subset_ball (by norm_num)
  have hψn_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψn n) := fun n ↦ hψ_cd.comp (hT_cd n)
  have hdψn_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (dψn n) := fun n ↦
    contDiff_const.mul (hdψ_cd.comp (hT_cd n))
  have hψn_cs : ∀ n, HasCompactSupport (ψn n) := fun n ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall c (1 / 4 : ℝ)) (isClosed_tsupport _)
      (hψn_ts n)
  have hdψn_cs : ∀ n, HasCompactSupport (dψn n) := fun n ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall c (1 / 4 : ℝ)) (isClosed_tsupport _)
      (hdψn_ts n)
  let u₀ : ℕ → Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun n ↦ ((hψn_cd n).continuous.memLp_of_hasCompactSupport (hψn_cs n)).toLp (ψn n)
  let u₁ : ℕ → Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun n ↦ ((hdψn_cd n).continuous.memLp_of_hasCompactSupport (hdψn_cs n)).toLp (dψn n)
  let u : ℕ → MultiIndexLe 1 1 →
      Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun n α ↦ if α = zeroMultiIndexLe 1 1 then u₀ n else u₁ n
  have hu_base : ∀ n, u n (zeroMultiIndexLe 1 1) = u₀ n := fun n ↦ by simp [u]
  have hu_deriv : ∀ n, u n derivIndex1D = u₁ n := fun n ↦ by
    simp [u, zeroMultiIndexLe_ne_derivIndex1D.symm]
  have hu_weak : ∀ n (α : MultiIndexLe 1 1),
      HasMultiIndexWeakDeriv unitIntervalOpen α.1
        (u n (zeroMultiIndexLe 1 1) : _ → ℝ) (u n α : _ → ℝ) := by
    intro n α
    rw [hu_base n]
    rcases multiIndexLe_one_one_cases α with rfl | rfl
    · rw [hu_base n, zeroMultiIndexLe_val]
      exact hasMultiIndexWeakDeriv_zero (Lp.locallyIntegrableOn _ (by norm_num))
    · rw [hu_deriv n, derivIndex1D_val, ← hasWeakLineDerivOn_single_iff_hasMultiIndexWeakDeriv]
      have hweak_smooth : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen (ψn n) (dψn n) e₀ := by
        refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          ((hψn_cd n).continuous.locallyIntegrable.locallyIntegrableOn _)
          ((hdψn_cd n).continuous.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
        let L_T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
          ((n : ℝ) + 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
        have hT_fderiv : HasFDerivAt (T n) L_T x := by
          have hsub : HasFDerivAt (fun y ↦ y - c)
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x :=
            (hasFDerivAt_id x).sub_const c
          have hsmul := hsub.const_smul ((n : ℝ) + 1)
          simpa [T, L_T] using hsmul.const_add c
        have hψ_fderiv : HasFDerivAt ψ (fderiv ℝ ψ (T n x)) (T n x) :=
          ((hψ_cd.differentiable (by simp)).differentiableAt).hasFDerivAt
        have hcomp := (hψ_fderiv.comp x hT_fderiv).hasLineDerivAt e₀
        have heq_val : ((fderiv ℝ ψ (T n x)).comp L_T) e₀ = dψn n x := by
          simp only [ContinuousLinearMap.comp_apply, L_T, smul_apply,
            ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul, dψn, dψ]
          have hline : fderiv ℝ ψ (T n x) e₀ = lineDeriv ℝ ψ (T n x) e₀ :=
            ((hψ_cd.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv).symm
          rw [hline]
        rwa [heq_val] at hcomp
      have hae0 : ψn n =ᵐ[volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
          (u₀ n : _ → ℝ) :=
        ((hψn_cd n).continuous.memLp_of_hasCompactSupport (hψn_cs n)).coeFn_toLp.symm
      have hae1 : dψn n =ᵐ[volume.restrict (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1)))]
          (u₁ n : _ → ℝ) :=
        ((hdψn_cd n).continuous.memLp_of_hasCompactSupport (hdψn_cs n)).coeFn_toLp.symm
      exact (hweak_smooth.congr_ae hae0).congr_ae_deriv hae1
  let f : ℕ → HilbertSobolevSpace unitIntervalOpen 1 :=
    fun n ↦ HilbertSobolevSpace.mk (u n) (hu_weak n)
  have hint_scale : ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin 1) → ℝ),
      ∫ x : EuclideanSpace ℝ (Fin 1), g (T n x) = ((n : ℝ) + 1)⁻¹ * ∫ x, g x := by
    intro n g
    have h1 : ∫ x : EuclideanSpace ℝ (Fin 1), g (T n x) =
        ∫ y : EuclideanSpace ℝ (Fin 1), g (c + ((n : ℝ) + 1) • y) := by
      simpa [T] using MeasureTheory.integral_sub_right_eq_self
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (c + ((n : ℝ) + 1) • y)) c
    have h2 : ∫ y : EuclideanSpace ℝ (Fin 1), g (c + ((n : ℝ) + 1) • y) =
        (((n : ℝ) + 1) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))⁻¹ •
          ∫ z : EuclideanSpace ℝ (Fin 1), g (c + z) := by
      simpa using MeasureTheory.Measure.integral_comp_smul_of_nonneg
        (μ := volume) (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (c + z)) ((n : ℝ) + 1)
        (hR := by positivity)
    have h3 : ∫ z : EuclideanSpace ℝ (Fin 1), g (c + z) = ∫ x, g x :=
      MeasureTheory.integral_add_left_eq_self g c
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    rw [h1, h2, h3, hfr, pow_one, smul_eq_mul]
  have hval_sq : ∀ n, ‖(f n).value‖ ^ 2 = ((n : ℝ) + 1)⁻¹ * ∫ x, (ψ x) ^ 2 := by
    intro n
    rw [HilbertSobolevSpace.value_mk, hu_base n, ← real_inner_self_eq_norm_sq, l2_inner_eq_integral]
    have hae : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          (u₀ n : _ → ℝ) x * (u₀ n : _ → ℝ) x =
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (ψn n x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [((hψn_cd n).continuous.memLp_of_hasCompactSupport (hψn_cs n)).coeFn_toLp]
        with x hx
      rw [hx, sq]
    have hfull : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (ψn n x) ^ 2 =
        ∫ x, (ψn n x) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnx : x ∉ tsupport (ψn n) := fun hmem ↦ hx (hsub_unit (hψn_ts n hmem))
      have h0 : ψn n x = 0 := by
        by_contra hnz
        exact hnx (subset_tsupport (ψn n) hnz)
      simp [h0]
    rw [hae, hfull]
    exact hint_scale n (fun x ↦ (ψ x) ^ 2)
  have hder_sq : ∀ n, ‖(f n).weakDeriv derivIndex1D‖ ^ 2 =
      ((n : ℝ) + 1) * ∫ x, (dψ x) ^ 2 := by
    intro n
    rw [HilbertSobolevSpace.weakDeriv_mk, hu_deriv n, ← real_inner_self_eq_norm_sq,
      l2_inner_eq_integral]
    have hae : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))),
          (u₁ n : _ → ℝ) x * (u₁ n : _ → ℝ) x =
        ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (dψn n x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [((hdψn_cd n).continuous.memLp_of_hasCompactSupport (hdψn_cs n)).coeFn_toLp]
        with x hx
      rw [hx, sq]
    have hfull : ∫ x in (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))), (dψn n x) ^ 2 =
        ∫ x, (dψn n x) ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnx : x ∉ tsupport (dψn n) := fun hmem ↦ hx (hsub_unit (hdψn_ts n hmem))
      have h0 : dψn n x = 0 := by
        by_contra hnz
        exact hnx (subset_tsupport (dψn n) hnz)
      simp [h0]
    have hmul_out : ∫ x, (dψn n x) ^ 2 =
        ((n : ℝ) + 1) ^ 2 * ∫ x, (dψ (T n x)) ^ 2 := by
      have heq : (fun x ↦ (dψn n x) ^ 2) = fun x ↦ ((n : ℝ) + 1) ^ 2 * (dψ (T n x)) ^ 2 := by
        ext x; dsimp [dψn]; ring
      rw [heq, integral_const_mul]
    rw [hae, hfull, hmul_out, hint_scale n (fun x ↦ (dψ x) ^ 2)]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  refine ⟨f, ?_, ?_⟩
  · have hlim_sq : Tendsto (fun n : ℕ ↦ ‖(f n).value‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hval_sq]
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      simpa using hinv.mul_const (∫ x, (ψ x) ^ 2)
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖(f n).value‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  · have hlim_sq : Tendsto (fun n : ℕ ↦ ‖(f n).weakDeriv derivIndex1D‖ ^ 2) atTop atTop := by
      simp_rw [hder_sq]
      exact Filter.Tendsto.atTop_mul_const hdψ_int_pos
        (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    rw [Filter.tendsto_atTop_atTop] at hlim_sq ⊢
    intro B
    obtain ⟨N, hN⟩ := hlim_sq ((max B 1) ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsq := hN n hn
    have hMB : B ≤ max B 1 := le_max_left B 1
    have hMpos : 0 < max B 1 := by positivity
    nlinarith [norm_nonneg ((f n).weakDeriv derivIndex1D)]

end Hypotheses

end Papers.arxiv_2605_08170
