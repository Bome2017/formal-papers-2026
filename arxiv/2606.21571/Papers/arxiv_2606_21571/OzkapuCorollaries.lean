module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 12", arXiv:2606.21571 (v1), https://arxiv.org/abs/2606.21571.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_21571.MishraAndOzkapu
public import PaperLib.Topology.FixedPoint.PropertyEA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Özkapu–Acar Corollaries 1–3 and Boxer's Coincidence-Point Theorem (Section 4.3)

Formalization of Subsection 4.3 of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital
Topology, 12*, `arXiv:2606.21571v1` (`main-06-19-26.tex`,
lines 709–767) together with Figure `OzEtalCors.png` (Corollaries 1, 2, 3 of `[OzEtal]`).

## Main declarations

- **Refutations of `OzEtalAssertion4` and Corollaries 1–3 (`OzEtalCors.png`)**:
  - `Papers.«arxiv-2606.21571».not_ozEtalAssertion4_of_dyadic`,
    `Papers.«arxiv-2606.21571».not_ozEtalAssertion4`,
    `Papers.«arxiv-2606.21571».ozCor1Rhs`,
    `Papers.«arxiv-2606.21571».OzEtalCorollary1`,
    `Papers.«arxiv-2606.21571».OzEtalCorollary1Guarded`,
    `Papers.«arxiv-2606.21571».OzEtalCorollary2`,
    `Papers.«arxiv-2606.21571».OzEtalCorollary3`,
    `Papers.«arxiv-2606.21571».not_ozEtalCorollary1`,
    `Papers.«arxiv-2606.21571».not_ozEtalCorollary1Guarded`,
    `Papers.«arxiv-2606.21571».not_ozEtalCorollary2`,
    `Papers.«arxiv-2606.21571».not_ozEtalCorollary3`,
    `Papers.«arxiv-2606.21571».eq_of_forall_dist_apply_le`.
- **Boxer's coincidence-point theorem (Theorem 4.6) and Euclidean benchmark**:
  - `Papers.«arxiv-2606.21571».dist_iterate_le_pow_mul`,
    `Papers.«arxiv-2606.21571».tendsto_dist_alternating_iterates_zero`,
    `Papers.«arxiv-2606.21571».exists_ge_isCoincidencePt_of_iterates`,
    `Papers.«arxiv-2606.21571».exists_isCoincidencePt_of_isUniformlyDiscreteSpace`,
    `Papers.«arxiv-2606.21571».exists_isCoincidencePt_euclidean`,
    `Papers.«arxiv-2606.21571».ozBenchmarkSet`,
    `Papers.«arxiv-2606.21571».ozBenchmarkMap`,
    `Papers.«arxiv-2606.21571».ozBenchmark_exists_isCoincidencePt`.

## Source correspondence

- Subsection 4.3 (lines 709–767, `OzEtalCors.png`, Theorem 4.6): `ozCor1Rhs`, `OzEtalCorollary1`,
  `OzEtalCorollary1Guarded`, `OzEtalCorollary2`, `OzEtalCorollary3`, `not_ozEtalAssertion4`,
  `not_ozEtalCorollary1`, `not_ozEtalCorollary1Guarded`, `not_ozEtalCorollary2`,
  `not_ozEtalCorollary3`, `exists_isCoincidencePt_of_isUniformlyDiscreteSpace`,
  `tendsto_dist_alternating_iterates_zero`, `exists_ge_isCoincidencePt_of_iterates`,
  `exists_isCoincidencePt_euclidean`, `ozBenchmarkSet`, `ozBenchmarkMap`,
  `ozBenchmark_exists_isCoincidencePt`.
-/

public section

namespace Papers.arxiv_2606_21571

open Finset Filter
open scoped Topology

/-! ### 1. Corollaries 1–3 of `[OzEtal]` (`OzEtalCors.png`) and Refutations -/

section OzEtalCorollaries

/-- Right-hand side of the contraction inequality in Corollary 1 of `OzEtalCors.png`. -/
@[expose] noncomputable def ozCor1Rhs {X : Type*} [PseudoMetricSpace X]
    (S T : X → X) (α β γ : ℝ) (c y : X) : ℝ :=
  α * dist c y +
  β * (dist c (S c) * dist y (T y) / dist c y) +
  γ * (dist y (T c) * dist c (T y) / dist c y)

theorem ozCor1Rhs_def {X : Type*} [PseudoMetricSpace X]
    (S T : X → X) (α β γ : ℝ) (c y : X) :
    ozCor1Rhs S T α β γ c y =
      α * dist c y +
      β * (dist c (S c) * dist y (T y) / dist c y) +
      γ * (dist y (T c) * dist c (T y) / dist c y) := rfl

/-- Literal statement of Corollary 1 in `OzEtalCors.png`. -/
@[expose] def OzEtalCorollary1 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → ∀ (S T : X → X),
      Set.range T ⊆ Set.range S →
      (κ.induce X).IsDigitalContinuous (κ.induce X) S →
      (∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
        ∀ c y : X, @Dist.dist X d.toDist (S c) (T y) ≤
          @ozCor1Rhs X d.toPseudoMetricSpace S T α β γ c y) →
      Function.Commute S T →
      ∃! x : X, Function.IsCommonFixedPt S T x

theorem ozEtalCorollary1_def : OzEtalCorollary1 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → ∀ (S T : X → X),
        Set.range T ⊆ Set.range S →
        (κ.induce X).IsDigitalContinuous (κ.induce X) S →
        (∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
          ∀ c y : X, @Dist.dist X d.toDist (S c) (T y) ≤
            @ozCor1Rhs X d.toPseudoMetricSpace S T α β γ c y) →
        Function.Commute S T →
        ∃! x : X, Function.IsCommonFixedPt S T x) := rfl

/-- Denominator-guarded (`c ≠ y`) formulation of Corollary 1 in `OzEtalCors.png`. -/
@[expose] def OzEtalCorollary1Guarded : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → ∀ (S T : X → X),
      Set.range T ⊆ Set.range S →
      (κ.induce X).IsDigitalContinuous (κ.induce X) S →
      (∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
        ∀ c y : X, c ≠ y → @Dist.dist X d.toDist (S c) (T y) ≤
          @ozCor1Rhs X d.toPseudoMetricSpace S T α β γ c y) →
      Function.Commute S T →
      ∃! x : X, Function.IsCommonFixedPt S T x

theorem ozEtalCorollary1Guarded_def : OzEtalCorollary1Guarded =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → ∀ (S T : X → X),
        Set.range T ⊆ Set.range S →
        (κ.induce X).IsDigitalContinuous (κ.induce X) S →
        (∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
          ∀ c y : X, c ≠ y → @Dist.dist X d.toDist (S c) (T y) ≤
            @ozCor1Rhs X d.toPseudoMetricSpace S T α β γ c y) →
        Function.Commute S T →
        ∃! x : X, Function.IsCommonFixedPt S T x) := rfl

/-- Literal statement of Corollary 2 in `OzEtalCors.png`. -/
@[expose] def OzEtalCorollary2 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → ∀ (S T : X → X),
      Set.range T ⊆ Set.range S →
      (κ.induce X).IsDigitalContinuous (κ.induce X) S →
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧
        ∀ c y : X, @Dist.dist X d.toDist (S c) (T y) ≤ α * @Dist.dist X d.toDist c y) →
      Function.Commute S T →
      ∃! x : X, Function.IsCommonFixedPt S T x

theorem ozEtalCorollary2_def : OzEtalCorollary2 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → ∀ (S T : X → X),
        Set.range T ⊆ Set.range S →
        (κ.induce X).IsDigitalContinuous (κ.induce X) S →
        (∃ α : ℝ, 0 < α ∧ α < 1 ∧
          ∀ c y : X, @Dist.dist X d.toDist (S c) (T y) ≤ α * @Dist.dist X d.toDist c y) →
        Function.Commute S T →
        ∃! x : X, Function.IsCommonFixedPt S T x) := rfl

/-- Literal statement of Corollary 3 in `OzEtalCors.png`. -/
@[expose] def OzEtalCorollary3 : Prop :=
  ∀ (n : ℕ) (X : Set (Fin n → ℤ)) (_κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
    X.Nonempty → ∀ (T : X → X),
      (∃ α : ℝ, 0 < α ∧ α < 1 ∧
        ∀ c y : X, @Dist.dist X d.toDist (T c) (T y) ≤ α * @Dist.dist X d.toDist c y) →
      ∃! x : X, Function.IsFixedPt T x

theorem ozEtalCorollary3_def : OzEtalCorollary3 =
    (∀ (n : ℕ) (X : Set (Fin n → ℤ)) (_κ : SimpleGraph (Fin n → ℤ)) (d : MetricSpace X),
      X.Nonempty → ∀ (T : X → X),
        (∃ α : ℝ, 0 < α ∧ α < 1 ∧
          ∀ c y : X, @Dist.dist X d.toDist (T c) (T y) ≤ α * @Dist.dist X d.toDist c y) →
        ∃! x : X, Function.IsFixedPt T x) := rfl

/-- Any pair `S, T` satisfying `d(S c, T y) ≤ α d(c, y)` for all `c, y` (as in Corollary 2)
must coincide identically (`S = T`), so strict `T(χ) ⊊ S(χ)` is impossible there. -/
theorem eq_of_forall_dist_apply_le {X : Type*} [MetricSpace X] {S T : X → X} {α : ℝ}
    (h : ∀ c y : X, dist (S c) (T y) ≤ α * dist c y) : S = T :=
  funext fun x ↦ dist_le_zero.mp <| (h x x).trans_eq (by simp)

/-- Refutation of `OzEtalAssertion4` via the non-complete connected digital metric space
`(posIntLineSet, dyadicExpMetricSpace, cuAdjGraph 1 1)` and `posIntLineShift`. -/
theorem not_ozEtalAssertion4_of_dyadic : ¬ OzEtalAssertion4 := by
  intro h
  have hcontr : @IsRationalTypeContraction posIntLineSet
      dyadicExpMetricSpace.toPseudoMetricSpace posIntLineShift posIntLineShift := by
    refine ⟨1 / 2, 1 / 16, 1 / 16, 1 / 16, 1 / 16, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun c y _ ↦ ?_⟩
    rw [@rationalContractionRhs_def posIntLineSet dyadicExpMetricSpace.toPseudoMetricSpace]
    have hdnn : ∀ u v : posIntLineSet,
        0 ≤ @Dist.dist posIntLineSet dyadicExpMetricSpace.toDist u v := fun u v ↦
      @dist_nonneg posIntLineSet dyadicExpMetricSpace.toPseudoMetricSpace u v
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (dist_posIntLineShift_eq c y).le ?_) ?_) ?_) ?_
    · exact mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (hdnn _ _) (hdnn _ _)) (hdnn _ _))
    · exact mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (hdnn _ _) (hdnn _ _)) (hdnn _ _))
    · exact mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (hdnn _ _) (hdnn _ _))
          (add_nonneg (add_nonneg (hdnn _ _) (hdnn _ _)) (hdnn _ _)))
    · exact mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (hdnn _ _) (hdnn _ _))
          (add_nonneg (hdnn _ _) (hdnn _ _)))
  obtain ⟨x, hx, -⟩ := h 1 posIntLineSet (Combinatorics.Grid.cuAdjGraph 1 1) dyadicExpMetricSpace
    posIntLineSet_nonempty posIntLineShift posIntLineShift Set.Subset.rfl
    isDigitalContinuous_posIntLineShift hcontr (Function.Commute.refl posIntLineShift)
  exact not_exists_isFixedPt_posIntLineShift ⟨x, hx.1⟩

/-- Refutation of `OzEtalAssertion4` even on the finite complete $c_1$-connected digital metric
space `(ozErratumInterval, euclideanMetricSpace)`. -/
theorem not_ozEtalAssertion4 : ¬ OzEtalAssertion4 := by
  intro h
  obtain ⟨x, hx, -⟩ := h 1 ozErratumInterval (Combinatorics.Grid.cuAdjGraph 1 1)
    (euclideanMetricSpace ozErratumInterval) ozErratumInterval_nonempty ozErratumS ozErratumT
    range_ozErratumT_subset_range_ozErratumS isDigitalContinuous_ozErratumS
    isRationalTypeContraction_ozErratum commute_ozErratumS_ozErratumT
  exact not_exists_commonFixedPt_ozErratum ⟨x, hx⟩

/-- Refutation of `OzEtalCorollary1` via `(posIntLineSet, dyadicExpMetricSpace)` and
`posIntLineShift` (even without a `c ≠ y` guard, since `S = T`). -/
theorem not_ozEtalCorollary1 : ¬ OzEtalCorollary1 := by
  intro h
  have hcontr : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
      ∀ c y : posIntLineSet,
        @Dist.dist posIntLineSet dyadicExpMetricSpace.toDist
          (posIntLineShift c) (posIntLineShift y) ≤
          @ozCor1Rhs posIntLineSet dyadicExpMetricSpace.toPseudoMetricSpace
            posIntLineShift posIntLineShift α β γ c y := by
    refine ⟨1 / 2, 1 / 8, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
      fun c y ↦ ?_⟩
    rw [@ozCor1Rhs_def posIntLineSet dyadicExpMetricSpace.toPseudoMetricSpace]
    have hdnn : ∀ u v : posIntLineSet,
        0 ≤ @Dist.dist posIntLineSet dyadicExpMetricSpace.toDist u v := fun u v ↦
      @dist_nonneg posIntLineSet dyadicExpMetricSpace.toPseudoMetricSpace u v
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (dist_posIntLineShift_eq c y).le ?_) ?_
    · exact mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (hdnn _ _) (hdnn _ _)) (hdnn _ _))
    · exact mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (hdnn _ _) (hdnn _ _)) (hdnn _ _))
  obtain ⟨x, hx, -⟩ := h 1 posIntLineSet (Combinatorics.Grid.cuAdjGraph 1 1) dyadicExpMetricSpace
    posIntLineSet_nonempty posIntLineShift posIntLineShift Set.Subset.rfl
    isDigitalContinuous_posIntLineShift hcontr (Function.Commute.refl posIntLineShift)
  exact not_exists_isFixedPt_posIntLineShift ⟨x, hx.left⟩

/-- Refutation of the denominator-guarded `OzEtalCorollary1Guarded` even on the finite complete
digital metric space `(ozErratumInterval, euclideanMetricSpace)` with non-vanishing denominators
for all `c ≠ y`. -/
theorem not_ozEtalCorollary1Guarded : ¬ OzEtalCorollary1Guarded := by
  intro h
  have h1 : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ < 1 ∧
      ∀ c y : ozErratumInterval, c ≠ y →
        @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
          (ozErratumS c) (ozErratumT y) ≤
          @ozCor1Rhs ozErratumInterval
            (euclideanMetricSpace ozErratumInterval).toPseudoMetricSpace
            ozErratumS ozErratumT α β γ c y := by
    refine ⟨1 / 10, 1 / 10, 7 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
      fun c y hcy ↦ ?_⟩
    rcases c with ⟨vc, hvc⟩
    have hvc' : 0 ≤ vc 0 ∧ vc 0 ≤ 3 := mem_ozErratumInterval.mp hvc
    rcases y with ⟨vy, hvy⟩
    have hvy' : 0 ≤ vy 0 ∧ vy 0 ≤ 3 := mem_ozErratumInterval.mp hvy
    have hc_cases : vc 0 = 0 ∨ vc 0 = 1 ∨ vc 0 = 2 ∨ vc 0 = 3 := by omega
    have hy_cases : vy 0 = 0 ∨ vy 0 = 1 ∨ vy 0 = 2 ∨ vy 0 = 3 := by omega
    have hdist_eq : ∀ a b : ozErratumInterval,
        @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist a b =
          |(a.1 0 : ℝ) - (b.1 0 : ℝ)| := fun a b ↦ by
      rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
    rw [@ozCor1Rhs_def ozErratumInterval
      (euclideanMetricSpace ozErratumInterval).toPseudoMetricSpace]
    change @Dist.dist ozErratumInterval (euclideanMetricSpace ozErratumInterval).toDist
        (ozErratumS ⟨vc, hvc⟩) (ozErratumT ⟨vy, hvy⟩) ≤ _
    have hcy0 : vc 0 ≠ vy 0 := fun h ↦
      hcy (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h))
    rcases hc_cases with hc0 | hc0 | hc0 | hc0 <;>
      rcases hy_cases with hy0 | hy0 | hy0 | hy0 <;>
      first
      | exact absurd (hc0.trans hy0.symm) hcy0
      | (simp only [ozErratumS_def, ozErratumT_def, hc0, hy0]
         split_ifs <;>
           first | omega | (simp only [hdist_eq, hc0, hy0, Matrix.cons_val_zero]; norm_num))
  obtain ⟨x, hx, -⟩ := h 1 ozErratumInterval (Combinatorics.Grid.cuAdjGraph 1 1)
    (euclideanMetricSpace ozErratumInterval) ozErratumInterval_nonempty ozErratumS ozErratumT
    range_ozErratumT_subset_range_ozErratumS isDigitalContinuous_ozErratumS h1
    commute_ozErratumS_ozErratumT
  exact not_exists_commonFixedPt_ozErratum ⟨x, hx.left, hx.right⟩

/-- Refutation of `OzEtalCorollary2` via `(posIntLineSet, dyadicExpMetricSpace)` and
`posIntLineShift`. -/
theorem not_ozEtalCorollary2 : ¬ OzEtalCorollary2 := by
  intro h
  obtain ⟨x, hx, -⟩ := h 1 posIntLineSet (Combinatorics.Grid.cuAdjGraph 1 1) dyadicExpMetricSpace
    posIntLineSet_nonempty posIntLineShift posIntLineShift Set.Subset.rfl
    isDigitalContinuous_posIntLineShift
    ⟨1 / 2, by norm_num, by norm_num, fun c y ↦ (dist_posIntLineShift_eq c y).le⟩
    (Function.Commute.refl posIntLineShift)
  exact not_exists_isFixedPt_posIntLineShift ⟨x, hx.left⟩

/-- Refutation of `OzEtalCorollary3` via `(posIntLineSet, dyadicExpMetricSpace)` and
`posIntLineShift` (demonstrating the necessity of completeness / uniform discreteness). -/
theorem not_ozEtalCorollary3 : ¬ OzEtalCorollary3 := by
  intro h
  obtain ⟨x, hx, -⟩ := h 1 posIntLineSet (Combinatorics.Grid.cuAdjGraph 1 1) dyadicExpMetricSpace
    posIntLineSet_nonempty posIntLineShift
    ⟨1 / 2, by norm_num, by norm_num, fun c y ↦ (dist_posIntLineShift_eq c y).le⟩
  exact not_exists_isFixedPt_posIntLineShift ⟨x, hx⟩

end OzEtalCorollaries

/-! ### 2. Boxer's Coincidence-Point Theorem (Theorem 4.6) -/

section BoxersCoincidenceTheorem

/-- Geometric decay `dist (S^[n] c₀) (T^[n] y₀) ≤ α ^ n * dist c₀ y₀` for parallel orbits
in the proof of Theorem 4.6. -/
theorem dist_iterate_le_pow_mul {X : Type*} [PseudoMetricSpace X] {S T : X → X} {α : ℝ}
    (hα0 : 0 ≤ α) (hcontr : ∀ c y : X, dist (S c) (T y) ≤ α * dist c y)
    (c₀ y₀ : X) (n : ℕ) :
    dist (S^[n] c₀) (T^[n] y₀) ≤ α ^ n * dist c₀ y₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply, Function.comp_apply]
    calc dist (S (S^[n] c₀)) (T (T^[n] y₀))
        ≤ α * dist (S^[n] c₀) (T^[n] y₀) := hcontr (S^[n] c₀) (T^[n] y₀)
      _ ≤ α * (α ^ n * dist c₀ y₀) := mul_le_mul_of_nonneg_left ih hα0
      _ = α ^ (n + 1) * dist c₀ y₀ := by ring

/-- Convergence `dist (S^[n] c₀) (T^[n] y₀) → 0` as `n → ∞` when `0 ≤ α < 1`. -/
theorem tendsto_dist_alternating_iterates_zero {X : Type*} [PseudoMetricSpace X]
    {S T : X → X} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ c y : X, dist (S c) (T y) ≤ α * dist c y) (c₀ y₀ : X) :
    Tendsto (fun n : ℕ ↦ dist (S^[n] c₀) (T^[n] y₀)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ α ^ n * dist c₀ y₀) atTop (nhds (0 * dist c₀ y₀)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const _
  rw [zero_mul] at hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ dist_nonneg) (dist_iterate_le_pow_mul hα0 hcontr c₀ y₀)

/-- Orbit-level coincidence criterion in Boxer's proof of Theorem 4.6: from any initial points
`c₀, y₀`, there exists `m : ℕ` such that `S^[n] c₀` is a coincidence point of `S` and `T` for all
`n ≥ m`. -/
theorem exists_ge_isCoincidencePt_of_iterates {X : Type*} [MetricSpace X]
    (hX : Metric.IsUniformlyDiscreteSpace X) {S T : X → X} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ c y : X, dist (S c) (T y) ≤ α * dist c y) (c₀ y₀ : X) :
    ∃ m : ℕ, ∀ n ≥ m, Function.IsCoincidencePt S T (S^[n] c₀) := by
  obtain ⟨ε, hε, hsep⟩ := isUniformlyDiscreteSpace_iff_lt_imp_eq.mp hX
  have htend := tendsto_dist_alternating_iterates_zero hα0 hα1 hcontr c₀ y₀
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend ε hε)
  refine ⟨m, fun n hn ↦ ?_⟩
  have hlt : dist (S^[n] c₀) (T^[n] y₀) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := S^[n] c₀) (y := T^[n] y₀))] using
      hm n hn
  have heq : S^[n] c₀ = T^[n] y₀ := hsep _ _ hlt
  have hle : dist (S (S^[n] c₀)) (T (S^[n] c₀)) ≤ 0 := by
    calc dist (S (S^[n] c₀)) (T (S^[n] c₀))
        = dist (S (S^[n] c₀)) (T (T^[n] y₀)) := by rw [heq]
      _ ≤ α * dist (S^[n] c₀) (T^[n] y₀) := hcontr _ _
      _ = 0 := by rw [heq, dist_self, mul_zero]
  exact dist_le_zero.mp hle

/-- **Theorem 4.6** (lines 730–767): if `(X, d)` is a nonempty uniformly discrete metric space and
`S, T : X → X` satisfy `d(Sc, Ty) ≤ α d(c, y)` for all `c, y ∈ X` with `0 ≤ α < 1`, then `S` and
`T` have at least one coincidence point. -/
theorem exists_isCoincidencePt_of_isUniformlyDiscreteSpace {X : Type*} [MetricSpace X]
    [Nonempty X] (hX : Metric.IsUniformlyDiscreteSpace X) {S T : X → X} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ c y : X, dist (S c) (T y) ≤ α * dist c y) :
    ∃ x : X, Function.IsCoincidencePt S T x := by
  obtain ⟨c₀⟩ := ‹Nonempty X›
  obtain ⟨m, hm⟩ := exists_ge_isCoincidencePt_of_iterates hX hα0 hα1 hcontr c₀ c₀
  exact ⟨S^[m] c₀, hm m le_rfl⟩

/-- Euclidean digital metric space specialization of Theorem 4.6. -/
theorem exists_isCoincidencePt_euclidean {ι : Type*} [Fintype ι] {X : Set (ι → ℤ)}
    (hX : X.Nonempty) {S T : X → X} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ c y : X,
      @Dist.dist X (euclideanMetricSpace X).toDist (S c) (T y) ≤
        α * @Dist.dist X (euclideanMetricSpace X).toDist c y) :
    ∃ x : X, Function.IsCoincidencePt S T x :=
  @exists_isCoincidencePt_of_isUniformlyDiscreteSpace X (euclideanMetricSpace X) hX.to_subtype
    (isUniformlyDiscreteSpace_euclideanMetricSpace X) S T α hα0 hα1 hcontr

/-- Three-point planar Euclidean digital image `{(0,0), (1,0), (0,2)} ⊆ ℤ²` for the non-vacuity
benchmark of Theorem 4.6. -/
@[expose] def ozBenchmarkSet : Set (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 2]}

theorem ozBenchmarkSet_def : ozBenchmarkSet = {![0, 0], ![1, 0], ![0, 2]} := rfl

/-- Non-constant self-map sending `(0, 2) ↦ (1, 0)` and other points of `ozBenchmarkSet`
to `(0, 0)`. -/
@[expose] def ozBenchmarkMap (x : ozBenchmarkSet) : ozBenchmarkSet :=
  if x.1 = ![0, 2] then ⟨![1, 0], Or.inr (Or.inl rfl)⟩ else ⟨![0, 0], Or.inl rfl⟩

theorem ozBenchmarkMap_def (x : ozBenchmarkSet) :
    ozBenchmarkMap x =
      if x.1 = ![0, 2] then ⟨![1, 0], Or.inr (Or.inl rfl)⟩ else ⟨![0, 0], Or.inl rfl⟩ := rfl

private lemma ozBenchmark_dist_00_02 :
    @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist
      ⟨![0, 0], Or.inl rfl⟩ ⟨![0, 2], Or.inr (Or.inr rfl)⟩ = 2 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma ozBenchmark_dist_10_02 :
    @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist
      ⟨![1, 0], Or.inr (Or.inl rfl)⟩ ⟨![0, 2], Or.inr (Or.inr rfl)⟩ = Real.sqrt 5 := by
  rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_two]; norm_num

private lemma ozBenchmark_dist_comm (a b : ozBenchmarkSet) :
    @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist a b =
      @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist b a :=
  @dist_comm _ (euclideanMetricSpace ozBenchmarkSet).toPseudoMetricSpace a b

/-- Joint satisfiability of Theorem 4.6 on `(ozBenchmarkSet, d_2)` with `α = 3 / 4` and the
non-constant map `ozBenchmarkMap`. -/
theorem ozBenchmark_exists_isCoincidencePt :
    ∃ x : ozBenchmarkSet, Function.IsCoincidencePt ozBenchmarkMap ozBenchmarkMap x := by
  have hne : ozBenchmarkSet.Nonempty := ⟨![0, 0], Or.inl rfl⟩
  refine exists_isCoincidencePt_euclidean hne (α := 3 / 4) (by norm_num) (by norm_num) ?_
  rintro ⟨c, hc⟩ ⟨y, hy⟩
  by_cases hc02 : c = ![0, 2] <;> by_cases hy02 : y = ![0, 2]
  · subst hc02; subst hy02
    have h0 : @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist
        (ozBenchmarkMap ⟨![0, 2], hc⟩) (ozBenchmarkMap ⟨![0, 2], hy⟩) = 0 :=
      @dist_self _ (euclideanMetricSpace ozBenchmarkSet).toPseudoMetricSpace _
    rw [h0]
    exact mul_nonneg (by norm_num)
      (@dist_nonneg _ (euclideanMetricSpace ozBenchmarkSet).toPseudoMetricSpace _ _)
  · subst hc02
    have hdistL : @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist
        (ozBenchmarkMap ⟨![0, 2], hc⟩) (ozBenchmarkMap ⟨y, hy⟩) = 1 := by
      rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_two]; simp [ozBenchmarkMap, hy02]
    rcases hy with rfl | rfl | rfl
    · rw [hdistL, ozBenchmark_dist_comm, ozBenchmark_dist_00_02]; norm_num
    · rw [hdistL, ozBenchmark_dist_comm, ozBenchmark_dist_10_02]
      have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · exact (hy02 rfl).elim
  · subst hy02
    have hdistL : @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist
        (ozBenchmarkMap ⟨c, hc⟩) (ozBenchmarkMap ⟨![0, 2], hy⟩) = 1 := by
      rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_two]; simp [ozBenchmarkMap, hc02]
    rcases hc with rfl | rfl | rfl
    · rw [hdistL, ozBenchmark_dist_00_02]; norm_num
    · rw [hdistL, ozBenchmark_dist_10_02]
      have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · exact (hc02 rfl).elim
  · have h0 : @Dist.dist ozBenchmarkSet (euclideanMetricSpace ozBenchmarkSet).toDist
        (ozBenchmarkMap ⟨c, hc⟩) (ozBenchmarkMap ⟨y, hy⟩) = 0 := by
      rw [euclideanMetricSpace_dist_eq, Fin.sum_univ_two]; simp [ozBenchmarkMap, hc02, hy02]
    rw [h0]
    exact mul_nonneg (by norm_num)
      (@dist_nonneg _ (euclideanMetricSpace ozBenchmarkSet).toPseudoMetricSpace _ _)

end BoxersCoincidenceTheorem

end Papers.arxiv_2606_21571
