module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Finite-State Mean-Field Game State Space and Markovian Controls

This module formalizes in Lean with standard axioms the core probability-simplex state space,
discrete gradient operators, transition-rate matrices, measurable Markovian controls, and global
existence and uniqueness of Carathéodory Kolmogorov forward state-law trajectories.

## Main declarations

- `Papers.arxiv_2602_13169.probSimplexSet`, `Papers.arxiv_2602_13169.ProbSimplex`,
  `Papers.arxiv_2602_13169.basisSimplex`, `Papers.arxiv_2602_13169.discreteGrad`,
  `Papers.arxiv_2602_13169.gradSubspace`: probability simplex in `EuclideanSpace ℝ (Fin d)`,
  standard point-mass distributions, discrete state gradient `(u y - u x)_y`, vanishing-at-`x`
  gradient subspace, and uniform coordinate-to-Euclidean norm bounds.
- `Papers.arxiv_2602_13169.AdmissibleRateVec`, `Papers.arxiv_2602_13169.constRateVec`,
  `Papers.arxiv_2602_13169.TransitionRateMatrix`, `Papers.arxiv_2602_13169.IsAdmissibleControl`,
  `Papers.arxiv_2602_13169.stateLawFrom`: admissible transition-rate vectors and matrices,
  measurable Markovian controls, global existence and uniqueness on `[t₀, T]` of the Carathéodory
  Kolmogorov forward state-law trajectory in the probability simplex, and classical derivative
  specialization for continuous controls.

## Source correspondence

- Section 2.1 & Appendix B:
  - Equation (2.1): `stateLawFrom`, `existsUnique_stateLawFrom`,
    `existsUnique_stateLawFrom_of_continuousOn`, `stateLawFrom_hasDerivWithinAt`,
    `stateLawFrom_basisSimplex_hasDerivWithinAt`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global scope notes.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped NNReal Topology RealInnerProductSpace intervalIntegral

namespace Papers.arxiv_2602_13169

/-! ## 1. Probability Simplex and Discrete Gradient on `EuclideanSpace ℝ (Fin d)` -/

/-- The probability simplex `{η : EuclideanSpace ℝ (Fin d) | (∀ x, 0 ≤ η x) ∧ ∑ x, η x = 1}`,
realized as the unit-mass compartmental simplex `ODE.massSimplex (Fin d) 1`. -/
def probSimplexSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ODE.massSimplex (Fin d) 1

/-- Subtype of probability distributions over `Fin d` embedded in `EuclideanSpace ℝ (Fin d)`. -/
abbrev ProbSimplex (d : ℕ) : Type := ↥(probSimplexSet d)

/-- Defining equality identifying `probSimplexSet d` with `ODE.massSimplex (Fin d) 1`. -/
theorem probSimplexSet_def (d : ℕ) : probSimplexSet d = ODE.massSimplex (Fin d) 1 := rfl

/-- Coordinatewise characterization of membership in `probSimplexSet d`. -/
@[simp, grind =]
theorem mem_probSimplexSet_iff {d : ℕ} {η : EuclideanSpace ℝ (Fin d)} :
    η ∈ probSimplexSet d ↔ (∀ x : Fin d, 0 ≤ η.ofLp x) ∧ ∑ x : Fin d, η.ofLp x = 1 :=
  Iff.rfl

/-- Every coordinate of `η : ProbSimplex d` is nonnegative. -/
theorem ProbSimplex.nonneg {d : ℕ} (η : ProbSimplex d) (x : Fin d) :
    0 ≤ (η : EuclideanSpace ℝ (Fin d)).ofLp x :=
  η.2.1 x

/-- Every coordinate of `η : ProbSimplex d` is at most `1`. -/
theorem ProbSimplex.le_one {d : ℕ} (η : ProbSimplex d) (x : Fin d) :
    (η : EuclideanSpace ℝ (Fin d)).ofLp x ≤ 1 :=
  ODE.coord_le_of_mem_massSimplex η.2 x

/-- The coordinates of `η : ProbSimplex d` sum to `1`. -/
@[simp]
theorem ProbSimplex.sum_eq_one {d : ℕ} (η : ProbSimplex d) :
    ∑ x : Fin d, (η : EuclideanSpace ℝ (Fin d)).ofLp x = 1 :=
  η.2.2

/-- Every point of `probSimplexSet d` has Euclidean norm at most `1`. -/
theorem norm_le_one_of_mem_probSimplexSet {d : ℕ} {η : EuclideanSpace ℝ (Fin d)}
    (hη : η ∈ probSimplexSet d) : ‖η‖ ≤ 1 :=
  ODE.norm_le_of_mem_massSimplex zero_le_one hη

/-- Every probability vector `η : ProbSimplex d` has Euclidean norm at most `1`. -/
theorem ProbSimplex.norm_le_one {d : ℕ} (η : ProbSimplex d) :
    ‖(η : EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
  norm_le_one_of_mem_probSimplexSet η.2

/-- The probability simplex `probSimplexSet d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_probSimplexSet (d : ℕ) : IsClosed (probSimplexSet d) :=
  ODE.isClosed_massSimplex (Fin d) 1

/-- The probability simplex `probSimplexSet d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_probSimplexSet (d : ℕ) : IsCompact (probSimplexSet d) :=
  ODE.isCompact_massSimplex (Fin d) 1

/-- Compactness instance for the subtype `ProbSimplex d`. -/
instance instCompactSpaceProbSimplex (d : ℕ) : CompactSpace (ProbSimplex d) :=
  isCompact_iff_compactSpace.mp (isCompact_probSimplexSet d)

/-- The probability simplex `probSimplexSet d` is convex. -/
theorem convex_probSimplexSet (d : ℕ) : Convex ℝ (probSimplexSet d) :=
  ODE.convex_massSimplex (Fin d) 1

/-- The point-mass (Dirac) probability distribution concentrated at state `x : Fin d`. -/
noncomputable def basisSimplex {d : ℕ} (x : Fin d) : ProbSimplex d :=
  ⟨WithLp.toLp 2 (fun y : Fin d ↦ if y = x then (1 : ℝ) else 0), by
    refine ⟨fun y ↦ ?_, ?_⟩
    · change 0 ≤ (if y = x then (1 : ℝ) else 0)
      split_ifs <;> norm_num
    · change (∑ y : Fin d, if y = x then (1 : ℝ) else 0) = 1
      simp⟩

/-- Coordinate formula for the point-mass distribution `basisSimplex x`. -/
@[simp, grind =]
theorem basisSimplex_ofLp {d : ℕ} (x y : Fin d) :
    ((basisSimplex x : ProbSimplex d) : EuclideanSpace ℝ (Fin d)).ofLp y =
      if y = x then 1 else 0 :=
  rfl

/-- For `d ≠ 0`, the probability simplex `probSimplexSet d` is nonempty. -/
theorem probSimplexSet_nonempty (d : ℕ) [NeZero d] : (probSimplexSet d).Nonempty :=
  ⟨(basisSimplex (0 : Fin d) : EuclideanSpace ℝ (Fin d)), (basisSimplex (0 : Fin d)).2⟩

/-- For `d ≠ 0`, `ProbSimplex d` is inhabited. -/
instance instNonemptyProbSimplex (d : ℕ) [NeZero d] : Nonempty (ProbSimplex d) :=
  ⟨basisSimplex (0 : Fin d)⟩

/-- Discrete state gradient `(discreteGrad u x)_y = u_y - u_x` of a vector
`u : EuclideanSpace ℝ (Fin d)` anchored at state `x : Fin d`. -/
def discreteGrad {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun y : Fin d ↦ u.ofLp y - u.ofLp x)

/-- Defining equality for `discreteGrad`. -/
theorem discreteGrad_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    discreteGrad u x = WithLp.toLp 2 (fun y : Fin d ↦ u.ofLp y - u.ofLp x) := rfl

/-- Coordinatewise evaluation of `discreteGrad u x`. -/
@[simp, grind =]
theorem discreteGrad_ofLp {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x y : Fin d) :
    (discreteGrad u x).ofLp y = u.ofLp y - u.ofLp x := rfl

/-- The `x`-th coordinate of `discreteGrad u x` vanishes. -/
theorem discreteGrad_self {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    (discreteGrad u x).ofLp x = 0 :=
  sub_self (u.ofLp x)

/-- Discrete gradient of the zero vector vanishes. -/
@[simp]
theorem discreteGrad_zero {d : ℕ} (x : Fin d) :
    discreteGrad (0 : EuclideanSpace ℝ (Fin d)) x = 0 := by
  ext y; simp

/-- Linearity of `discreteGrad` with respect to addition. -/
theorem discreteGrad_add {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    discreteGrad (u + v) x = discreteGrad u x + discreteGrad v x := by
  ext y; simp [discreteGrad_ofLp]; ring

/-- Linearity of `discreteGrad` with respect to subtraction. -/
theorem discreteGrad_sub {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    discreteGrad (u - v) x = discreteGrad u x - discreteGrad v x := by
  ext y; simp [discreteGrad_ofLp]; ring

/-- Linearity of `discreteGrad` with respect to scalar multiplication. -/
theorem discreteGrad_smul {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    discreteGrad (c • u) x = c • discreteGrad u x := by
  ext y; simp [discreteGrad_ofLp]; ring

/-- Continuous linear map packaging `u ↦ discreteGrad u x`. -/
noncomputable def discreteGradCLM {d : ℕ} (x : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ discreteGrad u x
      map_add' := fun u v ↦ discreteGrad_add u v x
      map_smul' := fun c u ↦ discreteGrad_smul c u x }

/-- `discreteGrad · x` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_discreteGrad {d : ℕ} (x : Fin d) :
    Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ discreteGrad u x) :=
  (discreteGradCLM x).continuous

/-- The subspace `{p : EuclideanSpace ℝ (Fin d) | p.ofLp x = 0}` of vectors vanishing at `x`,
containing all discrete gradients `discreteGrad u x`. -/
noncomputable def gradSubspace {d : ℕ} (x : Fin d) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.ker (EuclideanSpace.proj x).toLinearMap

/-- Defining equality for `gradSubspace x`. -/
theorem gradSubspace_def {d : ℕ} (x : Fin d) :
    gradSubspace x = LinearMap.ker (EuclideanSpace.proj x).toLinearMap := rfl

/-- Membership characterization for `gradSubspace x`. -/
@[simp, grind =]
theorem mem_gradSubspace_iff {d : ℕ} {x : Fin d} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ gradSubspace x ↔ p.ofLp x = 0 := Iff.rfl

/-- Every discrete gradient `discreteGrad u x` belongs to `gradSubspace x`. -/
theorem discreteGrad_mem_gradSubspace {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    discreteGrad u x ∈ gradSubspace x :=
  discreteGrad_self u x

/-- Squared Euclidean norm bound `‖discreteGrad u x‖ ^ 2 ≤ 4 * d * M ^ 2` from a coordinatewise
supremum bound `∀ y, |u.ofLp y| ≤ M`. -/
theorem norm_sq_discreteGrad_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hu : ∀ y : Fin d, |u.ofLp y| ≤ M) (x : Fin d) :
    ‖discreteGrad u x‖ ^ 2 ≤ 4 * (d : ℝ) * M ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    have hu0 : discreteGrad u x = 0 := Subsingleton.elim _ _
    simp [hu0]
  · have hM : 0 ≤ M := (abs_nonneg (u.ofLp x)).trans (hu x)
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ y : Fin d, ((discreteGrad u x).ofLp y) ^ 2
      _ ≤ ∑ _y : Fin d, (2 * M) ^ 2 := Finset.sum_le_sum fun y _ ↦ by
          rw [discreteGrad_ofLp, ← sq_abs]
          have hdiff : |u.ofLp y - u.ofLp x| ≤ 2 * M := by
            calc |u.ofLp y - u.ofLp x|
              _ ≤ |u.ofLp y| + |u.ofLp x| := abs_sub _ _
              _ ≤ M + M := add_le_add (hu y) (hu x)
              _ = 2 * M := by ring
          exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hdiff
      _ = 4 * (d : ℝ) * M ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Euclidean norm bound `‖discreteGrad u x‖ ≤ 2 * √d * M` from `∀ y, |u.ofLp y| ≤ M`. -/
theorem norm_discreteGrad_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ y : Fin d, |u.ofLp y| ≤ M) (x : Fin d) :
    ‖discreteGrad u x‖ ≤ 2 * Real.sqrt (d : ℝ) * M := by
  have hrhs : 0 ≤ 2 * Real.sqrt (d : ℝ) * M := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs]
  calc ‖discreteGrad u x‖ ^ 2
    _ ≤ 4 * (d : ℝ) * M ^ 2 := norm_sq_discreteGrad_le hu x
    _ = (2 * Real.sqrt (d : ℝ) * M) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        ring

/-! ## 2. Admissible Rate Vectors, Transition-Rate Matrices, and Markov State Law -/

/-- Set of admissible transition-rate vectors at state `x : Fin d` with off-diagonal rates in
`A : Set ℝ` and diagonal entry balancing the row sum to zero. -/
def AdmissibleRateVec {d : ℕ} (A : Set ℝ) (x : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {a | (∀ y : Fin d, y ≠ x → a.ofLp y ∈ A) ∧
    a.ofLp x = -∑ y ∈ Finset.univ.erase x, a.ofLp y}

/-- Defining equality for `AdmissibleRateVec A x`. -/
theorem admissibleRateVec_def {d : ℕ} (A : Set ℝ) (x : Fin d) :
    AdmissibleRateVec A x =
      {a | (∀ y : Fin d, y ≠ x → a.ofLp y ∈ A) ∧
        a.ofLp x = -∑ y ∈ Finset.univ.erase x, a.ofLp y} := rfl

/-- Membership characterization for `AdmissibleRateVec A x`. -/
@[simp, grind =]
theorem mem_admissibleRateVec_iff {d : ℕ} {A : Set ℝ} {x : Fin d}
    {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ AdmissibleRateVec A x ↔
      (∀ y : Fin d, y ≠ x → a.ofLp y ∈ A) ∧
        a.ofLp x = -∑ y ∈ Finset.univ.erase x, a.ofLp y := Iff.rfl

/-- Every admissible rate vector `a ∈ AdmissibleRateVec A x` has vanishing coordinate sum. -/
theorem sum_ofLp_eq_zero_of_mem_admissibleRateVec {d : ℕ} {A : Set ℝ} {x : Fin d}
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ AdmissibleRateVec A x) :
    ∑ y : Fin d, a.ofLp y = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ha.2, neg_add_cancel]

/-- Constant off-diagonal rate vector at state `x : Fin d`, equal to `r` on `y ≠ x` and
`-((d : ℝ) - 1) * r` at `x`. -/
def constRateVec {d : ℕ} (x : Fin d) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun y : Fin d ↦ if y = x then -(((d : ℝ) - 1) * r) else r)

/-- Defining equality for `constRateVec x r`. -/
theorem constRateVec_def {d : ℕ} (x : Fin d) (r : ℝ) :
    constRateVec x r =
      WithLp.toLp 2 (fun y : Fin d ↦ if y = x then -(((d : ℝ) - 1) * r) else r) := rfl

/-- Coordinatewise evaluation of `constRateVec x r`. -/
@[simp, grind =]
theorem constRateVec_ofLp {d : ℕ} (x : Fin d) (r : ℝ) (y : Fin d) :
    (constRateVec x r).ofLp y = if y = x then -(((d : ℝ) - 1) * r) else r := rfl

/-- For `r ∈ A`, `constRateVec x r` belongs to `AdmissibleRateVec A x`. -/
theorem constRateVec_mem_admissibleRateVec {d : ℕ} {A : Set ℝ} (x : Fin d) {r : ℝ} (hr : r ∈ A) :
    constRateVec x r ∈ AdmissibleRateVec A x := by
  have hcard : ((Finset.univ.erase x).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos x)), Nat.cast_one]
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · simp [constRateVec_ofLp, hy, hr]
  · have hsum : ∑ y ∈ Finset.univ.erase x, (constRateVec x r).ofLp y = ((d : ℝ) - 1) * r := by
      calc ∑ y ∈ Finset.univ.erase x, (constRateVec x r).ofLp y
        _ = ∑ _y ∈ Finset.univ.erase x, r := Finset.sum_congr rfl fun y hy ↦ by
            simp [constRateVec_ofLp, Finset.ne_of_mem_erase hy]
        _ = ((d : ℝ) - 1) * r := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
    change (if x = x then -(((d : ℝ) - 1) * r) else r) =
      -∑ y ∈ Finset.univ.erase x, (constRateVec x r).ofLp y
    rw [hsum]
    split_ifs with h
    · rfl
    · exact absurd rfl h

/-- Whenever `A` is nonempty, `AdmissibleRateVec A x` is nonempty. -/
theorem admissibleRateVec_nonempty {d : ℕ} {A : Set ℝ} (hA : A.Nonempty) (x : Fin d) :
    (AdmissibleRateVec A x).Nonempty := by
  obtain ⟨r, hr⟩ := hA
  exact ⟨constRateVec x r, constRateVec_mem_admissibleRateVec x hr⟩

/-- Convexity of `A` implies convexity of `AdmissibleRateVec A x`. -/
theorem convex_admissibleRateVec {d : ℕ} {A : Set ℝ} (hA : Convex ℝ A) (x : Fin d) :
    Convex ℝ (AdmissibleRateVec A x) := by
  intro a ha b hb u v hu hv huv
  refine ⟨fun y hy ↦ hA (ha.1 y hy) (hb.1 y hy) hu hv huv, ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha.2, hb.2, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Closedness of `A` implies closedness of `AdmissibleRateVec A x`. -/
theorem isClosed_admissibleRateVec {d : ℕ} {A : Set ℝ} (hA : IsClosed A) (x : Fin d) :
    IsClosed (AdmissibleRateVec A x) := by
  have heq : AdmissibleRateVec A x =
      (⋂ y ∈ Finset.univ.erase x, (fun a : EuclideanSpace ℝ (Fin d) ↦ a.ofLp y) ⁻¹' A) ∩
        {a : EuclideanSpace ℝ (Fin d) |
          a.ofLp x = -∑ y ∈ Finset.univ.erase x, a.ofLp y} := by
    ext a
    simp [mem_admissibleRateVec_iff, Finset.mem_erase]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_biInter fun y _ ↦ hA.preimage ?_
    exact (EuclideanSpace.proj y).continuous
  · refine isClosed_eq (EuclideanSpace.proj x).continuous ?_
    have hproj (y : Fin d) : Continuous (fun a : EuclideanSpace ℝ (Fin d) ↦ a.ofLp y) :=
      (EuclideanSpace.proj y).continuous
    fun_prop

/-- Compactness of `A` implies compactness of `AdmissibleRateVec A x`. -/
theorem isCompact_admissibleRateVec {d : ℕ} {A : Set ℝ} (hA : IsCompact A) (x : Fin d) :
    IsCompact (AdmissibleRateVec A x) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · by_cases hd1 : ∀ y : Fin d, y = x
    · have hsub : AdmissibleRateVec (∅ : Set ℝ) x = {0} := by
        ext a
        simp only [mem_admissibleRateVec_iff, mem_empty_iff_false, imp_false, not_not,
          mem_singleton_iff]
        constructor
        · intro ha
          ext y
          rw [hd1 y, ha.2]
          have hempty : Finset.univ.erase x = ∅ := by
            ext z; simp [hd1 z]
          simp [hempty]
        · rintro rfl
          refine ⟨fun y ↦ hd1 y, ?_⟩
          have hempty : Finset.univ.erase x = ∅ := by
            ext z; simp [hd1 z]
          simp [hempty]
      exact hsub ▸ isCompact_singleton
    · push Not at hd1
      obtain ⟨y, hy⟩ := hd1
      have hempty : AdmissibleRateVec (∅ : Set ℝ) x = ∅ :=
        eq_empty_of_forall_notMem fun a ha ↦ ha.1 y hy
      exact hempty ▸ isCompact_empty
  · obtain ⟨M, hM⟩ := hA.isBounded.subset_closedBall 0
    have hM0 : 0 ≤ M := by
      obtain ⟨r, hr⟩ := hne
      exact (norm_nonneg r).trans (by simpa using hM hr)
    refine isCompact_of_isClosed_isBounded (isClosed_admissibleRateVec hA.isClosed x) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(d : ℝ) * M, fun a ha ↦ ?_⟩
    have hcoord (y : Fin d) (hy : y ≠ x) : |a.ofLp y| ≤ M := by
      simpa [Real.dist_eq] using hM (ha.1 y hy)
    have hx_le : |a.ofLp x| ≤ ((d : ℝ) - 1) * M := by
      have hcard : ((Finset.univ.erase x).card : ℝ) = (d : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos x)), Nat.cast_one]
      rw [ha.2, abs_neg]
      calc |∑ y ∈ Finset.univ.erase x, a.ofLp y|
        _ ≤ ∑ y ∈ Finset.univ.erase x, |a.ofLp y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Finset.univ.erase x, M :=
            Finset.sum_le_sum fun y hy ↦ hcoord y (Finset.ne_of_mem_erase hy)
        _ = ((d : ℝ) - 1) * M := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos x)
    rw [← sq_le_sq₀ (norm_nonneg a) (by positivity), EuclideanSpace.real_norm_sq_eq]
    calc ∑ y : Fin d, (a.ofLp y) ^ 2
      _ = (a.ofLp x) ^ 2 + ∑ y ∈ Finset.univ.erase x, (a.ofLp y) ^ 2 :=
          (Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun y ↦ (a.ofLp y) ^ 2)
            (Finset.mem_univ x)).symm
      _ ≤ (((d : ℝ) - 1) * M) ^ 2 + ∑ _y ∈ Finset.univ.erase x, M ^ 2 := by
          refine add_le_add ?_ (Finset.sum_le_sum fun y hy ↦ ?_)
          · rw [← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) (by nlinarith) |>.mpr hx_le
          · rw [← sq_abs]
            exact sq_le_sq₀ (abs_nonneg _) hM0 |>.mpr (hcoord y (Finset.ne_of_mem_erase hy))
      _ = (((d : ℝ) - 1) ^ 2 + ((d : ℝ) - 1)) * M ^ 2 := by
          have hcard : ((Finset.univ.erase x).card : ℝ) = (d : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos x)), Nat.cast_one]
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
      _ ≤ ((d : ℝ) * M) ^ 2 := by nlinarith [sq_nonneg M]

/-- Set of `d × d` transition-rate matrices whose rows belong to `AdmissibleRateVec A x`. -/
def TransitionRateMatrix {d : ℕ} (A : Set ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {Q | ∀ x : Fin d, WithLp.toLp 2 (Q x) ∈ AdmissibleRateVec A x}

/-- Defining equality for `TransitionRateMatrix A`. -/
theorem transitionRateMatrix_def {d : ℕ} (A : Set ℝ) :
    TransitionRateMatrix A =
      {Q : Matrix (Fin d) (Fin d) ℝ |
        ∀ x : Fin d, WithLp.toLp 2 (Q x) ∈ AdmissibleRateVec A x} := rfl

/-- Rowwise characterization of membership in `TransitionRateMatrix A`. -/
@[simp, grind =]
theorem mem_transitionRateMatrix_iff {d : ℕ} {A : Set ℝ} {Q : Matrix (Fin d) (Fin d) ℝ} :
    Q ∈ TransitionRateMatrix A ↔
      ∀ x : Fin d, WithLp.toLp 2 (Q x) ∈ AdmissibleRateVec A x := Iff.rfl

/-- Every row of `Q ∈ TransitionRateMatrix A` sums to zero. -/
theorem row_sum_eq_zero_of_mem_transitionRateMatrix {d : ℕ} {A : Set ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ TransitionRateMatrix A) (x : Fin d) :
    ∑ y : Fin d, Q x y = 0 :=
  sum_ofLp_eq_zero_of_mem_admissibleRateVec (hQ x)

/-- Off-diagonal entries of `Q ∈ TransitionRateMatrix A` lie in `A`. -/
theorem offDiag_mem_of_mem_transitionRateMatrix {d : ℕ} {A : Set ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ TransitionRateMatrix A) {x y : Fin d}
    (hyx : y ≠ x) : Q x y ∈ A :=
  (hQ x).1 y hyx

private theorem continuousOn_entry_of_continuousOn_matrix {d : ℕ} {s : Set ℝ}
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : ContinuousOn α s) (y x : Fin d) :
    ContinuousOn (fun t ↦ α t y x) s := by
  have hrow : Continuous (fun Q : Matrix (Fin d) (Fin d) ℝ ↦ Q y) := continuous_apply y
  have hcol : Continuous (fun r : Fin d → ℝ ↦ r x) := continuous_apply x
  exact (hcol.comp hrow).comp_continuousOn hα

/-- Admissible Markovian control on `[t₀, T]`: an entrywise measurable trajectory `t ↦ α t`
on `Icc t₀ T` taking values in `TransitionRateMatrix A`. -/
def IsAdmissibleControl {d : ℕ} (A : Set ℝ) (t₀ T : ℝ) (α : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  (∀ x y : Fin d, Measurable (fun t : Icc t₀ T ↦ α t x y)) ∧
    ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A

/-- Defining equality for `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def {d : ℕ} (A : Set ℝ) (t₀ T : ℝ)
    (α : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    IsAdmissibleControl A t₀ T α =
      ((∀ x y : Fin d, Measurable (fun t : Icc t₀ T ↦ α t x y)) ∧
        ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A) := rfl

/-- Characterization of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff {d : ℕ} {A : Set ℝ} {t₀ T : ℝ}
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsAdmissibleControl A t₀ T α ↔
      (∀ x y : Fin d, Measurable (fun t : Icc t₀ T ↦ α t x y)) ∧
        ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A := Iff.rfl

/-- Any trajectory continuous on `Icc t₀ T` with values in `TransitionRateMatrix A` is an
admissible control. -/
theorem isAdmissibleControl_of_continuousOn {d : ℕ} {A : Set ℝ} {t₀ T : ℝ}
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα_cont : ContinuousOn α (Icc t₀ T))
    (hα_mem : ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A) :
    IsAdmissibleControl A t₀ T α :=
  ⟨fun x y ↦ (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_entry_of_continuousOn_matrix hα_cont x y)).measurable, hα_mem⟩

/-- Kolmogorov forward vector field `(kfpField α t μ)_x = ∑ y, μ_y * α(t)_{y, x}`. -/
def kfpField {d : ℕ} (α : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun x : Fin d ↦ ∑ y : Fin d, μ.ofLp y * α t y x)

/-- Coordinatewise evaluation of `kfpField`. -/
@[simp, grind =]
theorem kfpField_ofLp {d : ℕ} (α : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (x : Fin d) :
    (kfpField α t μ).ofLp x = ∑ y : Fin d, μ.ofLp y * α t y x := rfl

/-- Predicate stating that `μ` is a probability-simplex Carathéodory solution on `[t₀, T]` to
the Kolmogorov forward equation driven by measurable control `α` from `η` at `t₀`. -/
def IsStateLawFrom {d : ℕ} (t₀ T : ℝ) (η : ProbSimplex d) (α : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn μ (Icc t₀ T) ∧
    μ t₀ = (η : EuclideanSpace ℝ (Fin d)) ∧
    (∀ t ∈ Icc t₀ T, μ t ∈ probSimplexSet d) ∧
    ∀ t ∈ Icc t₀ T, ∀ x : Fin d,
      (μ t).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x +
        ∫ s in t₀..t, ∑ y : Fin d, (μ s).ofLp y * α s y x

/-- Defining equality for `IsStateLawFrom`. -/
theorem isStateLawFrom_def {d : ℕ} (t₀ T : ℝ) (η : ProbSimplex d)
    (α : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsStateLawFrom t₀ T η α μ =
      (ContinuousOn μ (Icc t₀ T) ∧
        μ t₀ = (η : EuclideanSpace ℝ (Fin d)) ∧
        (∀ t ∈ Icc t₀ T, μ t ∈ probSimplexSet d) ∧
        ∀ t ∈ Icc t₀ T, ∀ x : Fin d,
          (μ t).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x +
            ∫ s in t₀..t, ∑ y : Fin d, (μ s).ofLp y * α s y x) := rfl

private theorem continuousOn_toLp_of_coord {d : ℕ} {s : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ∀ x : Fin d, ContinuousOn (fun t ↦ (f t).ofLp x) s) :
    ContinuousOn f s := by
  have hpi : ContinuousOn (fun t ↦ fun x : Fin d ↦ (f t).ofLp x) s := continuousOn_pi.2 hf
  have heq : f = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘ (fun t x ↦ (f t).ofLp x) := rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn hpi

private theorem norm_le_sqrt_mul_of_abs_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ x : Fin d, |v.ofLp x| ≤ c) : ‖v‖ ≤ Real.sqrt (d : ℝ) * c := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ x : Fin d, (v.ofLp x) ^ 2
    _ ≤ ∑ _x : Fin d, c ^ 2 := Finset.sum_le_sum fun x _ ↦ by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hc).mpr (hv x)
    _ = (d : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem aestronglyMeasurable_entry_of_isAdmissible {d : ℕ} {A : Set ℝ} {t₀ T : ℝ}
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : IsAdmissibleControl A t₀ T α) (y x : Fin d) :
    AEStronglyMeasurable (fun t ↦ α t y x) (volume.restrict (Icc t₀ T)) :=
  (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc (hα.1 y x)).aestronglyMeasurable

private theorem integrableOn_of_ae_bound_Icc {t₀ T C : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ T)))
    (hC : ∀ t ∈ Icc t₀ T, |f t| ≤ C) : IntegrableOn f (Icc t₀ T) :=
  IntegrableOn.of_bound isCompact_Icc.measure_lt_top hf C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using hC t ht))

private theorem intervalIntegrable_of_integrableOn_Icc {t₀ T a b : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc t₀ T)) (ha : a ∈ Icc t₀ T) (hb : b ∈ Icc t₀ T) :
    IntervalIntegrable f volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)))
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      (hf.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hb.1 ha.2)))).symm

private theorem kfpIntegrableOn {d : ℕ} {A : Set ℝ} {t₀ T M_α : ℝ}
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : IsAdmissibleControl A t₀ T α)
    (hM : ∀ t ∈ Icc t₀ T, ∀ y x : Fin d, |α t y x| ≤ M_α)
    {ν : ℝ → EuclideanSpace ℝ (Fin d)} (hν_cont : ContinuousOn ν (Icc t₀ T)) (x : Fin d) :
    IntegrableOn (fun s ↦ ∑ y : Fin d, (ν s).ofLp y * α s y x) (Icc t₀ T) := by
  by_cases hI : (Icc t₀ T).Nonempty
  · obtain ⟨t₀', ht₀'⟩ := hI
    have hM0 : 0 ≤ M_α := (abs_nonneg _).trans (hM t₀' ht₀' x x)
    obtain ⟨C_ν, hCν⟩ := isCompact_Icc.exists_bound_of_continuousOn hν_cont
    have hC0 : 0 ≤ C_ν := (norm_nonneg _).trans (hCν t₀' ht₀')
    refine integrableOn_of_ae_bound_Icc (C := (d : ℝ) * (C_ν * M_α))
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun y _ ↦
        (((EuclideanSpace.proj y).continuous.comp_continuousOn hν_cont).aestronglyMeasurable
          measurableSet_Icc).mul (aestronglyMeasurable_entry_of_isAdmissible hα y x))
      fun s hs ↦ ?_
    calc |∑ y : Fin d, (ν s).ofLp y * α s y x|
      _ ≤ ∑ y : Fin d, |(ν s).ofLp y| * |α s y x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun y _ ↦ abs_mul _ _)
      _ ≤ ∑ _y : Fin d, C_ν * M_α := Finset.sum_le_sum fun y _ ↦ mul_le_mul
          (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ν s) y) (hCν s hs))
          (hM s hs y x) (abs_nonneg _) hC0
      _ = (d : ℝ) * (C_ν * M_α) := by simp [Finset.sum_const, nsmul_eq_mul]
  · rw [not_nonempty_iff_eq_empty] at hI; rw [hI]; exact integrableOn_empty

private theorem eqOn_of_isStateLawFrom_of_bound {d : ℕ} {A : Set ℝ} {t₀ T M_α : ℝ} (ht : t₀ ≤ T)
    (hM0 : 0 ≤ M_α) (η : ProbSimplex d) {α : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hα : IsAdmissibleControl A t₀ T α)
    (hM : ∀ t ∈ Icc t₀ T, ∀ y x : Fin d, |α t y x| ≤ M_α)
    {ν₁ ν₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hν₁ : IsStateLawFrom t₀ T η α ν₁) (hν₂ : IsStateLawFrom t₀ T η α ν₂) :
    EqOn ν₁ ν₂ (Icc t₀ T) := by
  have hdiff_int : ∀ x : Fin d,
      IntegrableOn (fun s ↦ ∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x) (Icc t₀ T) := by
    intro x
    refine integrableOn_of_ae_bound_Icc (C := (d : ℝ) * (2 * M_α))
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun y _ ↦
        (((EuclideanSpace.proj y).continuous.comp_continuousOn
          (hν₁.1.sub hν₂.1)).aestronglyMeasurable measurableSet_Icc).mul
            (aestronglyMeasurable_entry_of_isAdmissible hα y x))
      fun s hs ↦ ?_
    calc |∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x|
      _ ≤ ∑ y : Fin d, |(ν₁ s - ν₂ s).ofLp y| * |α s y x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun y _ ↦ abs_mul _ _)
      _ ≤ ∑ _y : Fin d, 2 * M_α := Finset.sum_le_sum fun y _ ↦ by
          have h1 : |((ν₁ s - ν₂ s).ofLp y)| ≤ 2 := by
            rw [PiLp.sub_apply]
            exact abs_le.mpr
              ⟨by linarith [(hν₁.2.2.1 s hs).1 y,
                  ODE.coord_le_of_mem_massSimplex (hν₂.2.2.1 s hs) y],
               by linarith [(hν₂.2.2.1 s hs).1 y,
                  ODE.coord_le_of_mem_massSimplex (hν₁.2.2.1 s hs) y]⟩
          exact mul_le_mul h1 (hM s hs y x) (abs_nonneg _) zero_le_two
      _ = (d : ℝ) * (2 * M_α) := by simp [Finset.sum_const, nsmul_eq_mul]
  let φ : ℝ → ℝ := fun t ↦ ‖ν₁ t - ν₂ t‖
  have hφ_cont : ContinuousOn φ (Icc t₀ T) := (hν₁.1.sub hν₂.1).norm
  have hφ_int : IntegrableOn φ (Icc t₀ T) :=
    (hφ_cont.integrableOn_Icc)
  let K : ℝ := Real.sqrt (d : ℝ) * (d : ℝ) * M_α
  have hgr : ∀ t ∈ Icc t₀ T, φ t ≤ 0 + K * ∫ s in t₀..t, φ s := by
    intro t ht_m
    rw [zero_add]
    refine (norm_le_sqrt_mul_of_abs_le (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM0)
      (intervalIntegral.integral_nonneg ht_m.1 fun s _ ↦ norm_nonneg _)) fun x ↦ ?_).trans_eq
      (by dsimp only [K]; ring)
    have hi₁ := intervalIntegrable_of_integrableOn_Icc
      (kfpIntegrableOn hα hM hν₁.1 x) ⟨le_rfl, ht⟩ ht_m
    have hi₂ := intervalIntegrable_of_integrableOn_Icc
      (kfpIntegrableOn hα hM hν₂.1 x) ⟨le_rfl, ht⟩ ht_m
    have heq : (ν₁ t - ν₂ t).ofLp x =
        ∫ s in t₀..t, ∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x := by
      rw [PiLp.sub_apply, hν₁.2.2.2 t ht_m x, hν₂.2.2.2 t ht_m x, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hi₁ hi₂]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by simp only [PiLp.sub_apply]; ring
    have hbd_int : IntervalIntegrable (fun s ↦ (d : ℝ) * M_α * φ s) volume t₀ t :=
      (intervalIntegrable_of_integrableOn_Icc hφ_int ⟨le_rfl, ht⟩ ht_m).const_mul _
    rw [heq]
    calc |∫ s in t₀..t, ∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x|
      _ ≤ ∫ s in t₀..t, |∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun s ↦ ∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x) ht_m.1
      _ ≤ ∫ s in t₀..t, (d : ℝ) * M_α * φ s := by
          refine intervalIntegral.integral_mono_on ht_m.1 ?_ hbd_int fun s hs ↦ ?_
          · exact (intervalIntegrable_of_integrableOn_Icc (hdiff_int x) ⟨le_rfl, ht⟩ ht_m).abs
          · calc |∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x|
              _ ≤ ∑ y : Fin d, |(ν₁ s - ν₂ s).ofLp y| * |α s y x| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans_eq
                    (Finset.sum_congr rfl fun y _ ↦ abs_mul _ _)
              _ ≤ ∑ _y : Fin d, φ s * M_α := Finset.sum_le_sum fun y _ ↦ mul_le_mul
                  (by simpa [φ, Real.norm_eq_abs] using PiLp.norm_apply_le (ν₁ s - ν₂ s) y)
                  (hM s ⟨hs.1, hs.2.trans ht_m.2⟩ y x) (abs_nonneg _) (norm_nonneg _)
              _ = (d : ℝ) * M_α * φ s := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = (d : ℝ) * M_α * ∫ s in t₀..t, φ s := intervalIntegral.integral_const_mul _ _
  intro t ht_m
  have hle0 := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hgr t ht_m
  rw [zero_mul] at hle0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

private theorem entry_bound_of_bddAbove {d : ℕ} {A : Set ℝ} {t₀ T : ℝ}
    (hA_nonneg : A ⊆ Ici 0) (hA_bdd : BddAbove A) {α : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hα_mem : ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ a ∈ A, 0 ≤ a ∧ a ≤ R) ∧
      ∀ t ∈ Icc t₀ T, ∀ y x : Fin d, |α t y x| ≤ (d : ℝ) * R := by
  let R : ℝ := max (sSup A) 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hAR : ∀ a ∈ A, 0 ≤ a ∧ a ≤ R := fun a ha ↦ ⟨hA_nonneg ha, (le_csSup hA_bdd ha).trans
    (le_max_left _ _)⟩
  refine ⟨R, hR0, hAR, fun t ht y x ↦ ?_⟩
  by_cases hyx : x = y
  · subst hyx
    have hdiag := (hα_mem t ht x).2
    change α t x x = -∑ z ∈ Finset.univ.erase x, α t x z at hdiag
    have hcard : ((Finset.univ.erase x).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans_eq (by simp))
    rw [hdiag, abs_neg]
    calc |∑ z ∈ Finset.univ.erase x, α t x z|
      _ ≤ ∑ z ∈ Finset.univ.erase x, |α t x z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z ∈ Finset.univ.erase x, R := Finset.sum_le_sum fun z hz ↦ by
          have hzA := hAR _ (offDiag_mem_of_mem_transitionRateMatrix (hα_mem t ht)
            (Finset.ne_of_mem_erase hz))
          rw [abs_of_nonneg hzA.1]; exact hzA.2
      _ = ((Finset.univ.erase x).card : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * R := mul_le_mul_of_nonneg_right hcard hR0
  · have hA_mem := hAR _ (offDiag_mem_of_mem_transitionRateMatrix (hα_mem t ht) hyx)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos y)
    rw [abs_of_nonneg hA_mem.1]
    exact hA_mem.2.trans (le_mul_of_one_le_left hR0 hd1)

/-- Global existence and uniqueness on `[t₀, T]` of the Carathéodory Kolmogorov forward state-law
trajectory starting at `η : ProbSimplex d` under a measurable admissible control `α`. -/
private theorem existsUnique_stateLawFrom_of_bounded {d : ℕ} {A : Set ℝ} {t₀ T M_α : ℝ}
    (ht : t₀ ≤ T) (hA_nonneg : A ⊆ Ici 0) (hM0 : 0 ≤ M_α) (η : ProbSimplex d)
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : IsAdmissibleControl A t₀ T α)
    (hM : ∀ t ∈ Icc t₀ T, ∀ y x : Fin d, |α t y x| ≤ M_α) :
    ∃ μ : ℝ → EuclideanSpace ℝ (Fin d),
      IsStateLawFrom t₀ T η α μ ∧
      ∀ ν : ℝ → EuclideanSpace ℝ (Fin d), IsStateLawFrom t₀ T η α ν → EqOn ν μ (Icc t₀ T) := by
  have huniq : ∀ ν₁ ν₂ : ℝ → EuclideanSpace ℝ (Fin d),
      IsStateLawFrom t₀ T η α ν₁ → IsStateLawFrom t₀ T η α ν₂ → EqOn ν₁ ν₂ (Icc t₀ T) :=
    fun ν₁ ν₂ h₁ h₂ ↦ eqOn_of_isStateLawFrom_of_bound ht hM0 η hα hM h₁ h₂
  let lam : ℝ := M_α + 1
  have hlam : 0 < lam := by positivity
  let expInt (ν : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (x : Fin d) : ℝ :=
    ∫ s in t₀..t, Real.exp (lam * (s - t₀)) * ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x)
  let picardOp (ν : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun x : Fin d ↦
      Real.exp (-lam * (t - t₀)) * ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt ν t x))
  have hexp_intOn : ∀ {ν : ℝ → EuclideanSpace ℝ (Fin d)}, ContinuousOn ν (Icc t₀ T) → ∀ x : Fin d,
      IntegrableOn (fun s ↦ Real.exp (lam * (s - t₀)) *
        ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x)) (Icc t₀ T) := by
    intro ν hν x
    have hk := kfpIntegrableOn hα hM hν x
    have hνx : IntegrableOn (fun s ↦ (ν s).ofLp x) (Icc t₀ T) :=
      ((EuclideanSpace.proj x).continuous.comp_continuousOn hν).integrableOn_Icc
    have hsum : IntegrableOn (fun s ↦ (kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x)
        (Icc t₀ T) := hk.add (hνx.const_mul lam)
    have hce : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * (s - t₀))) (Icc t₀ T) := by fun_prop
    obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn hce
    exact hsum.bdd_mul (hce.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hCe))
  have hpic_cont : ∀ {ν : ℝ → EuclideanSpace ℝ (Fin d)}, ContinuousOn ν (Icc t₀ T) →
      ContinuousOn (picardOp ν) (Icc t₀ T) := by
    intro ν hν
    refine continuousOn_toLp_of_coord fun x ↦ ?_
    have hint_cont : ContinuousOn (fun t ↦ expInt ν t x) (Icc t₀ T) :=
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        ((hexp_intOn hν x).mono_set Ioo_subset_Icc_self) ⟨le_rfl, ht⟩
    have he_cont : Continuous (fun t : ℝ ↦ Real.exp (-lam * (t - t₀))) := by fun_prop
    exact he_cont.continuousOn.mul (continuousOn_const.add hint_cont)
  have hpic_simp : ∀ {ν : ℝ → EuclideanSpace ℝ (Fin d)}, ContinuousOn ν (Icc t₀ T) →
      (∀ t ∈ Icc t₀ T, ν t ∈ probSimplexSet d) → ∀ t ∈ Icc t₀ T,
      picardOp ν t ∈ probSimplexSet d := by
    intro ν hν hν_simp t ht_m
    refine ⟨fun x ↦ ?_, ?_⟩
    · change 0 ≤ Real.exp (-lam * (t - t₀)) * ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt ν t x)
      refine mul_nonneg (Real.exp_pos _).le (add_nonneg (η.nonneg x) ?_)
      refine intervalIntegral.integral_nonneg ht_m.1 fun s hs ↦ ?_
      have hs_m : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans ht_m.2⟩
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hsplit : (kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x =
          (ν s).ofLp x * (α s x x + lam) +
            ∑ y ∈ Finset.univ.erase x, (ν s).ofLp y * α s y x := by
        rw [kfpField_ofLp, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; ring
      rw [hsplit]
      refine add_nonneg (mul_nonneg ((hν_simp s hs_m).1 x) ?_)
        (Finset.sum_nonneg fun y hy ↦ mul_nonneg ((hν_simp s hs_m).1 y)
          (hA_nonneg (offDiag_mem_of_mem_transitionRateMatrix (hα.2 s hs_m)
            (Finset.ne_of_mem_erase hy).symm)))
      have hdiag := hM s hs_m x x
      linarith [(abs_le.mp hdiag).1]
    · have hsum_int : ∑ x : Fin d, expInt ν t x = Real.exp (lam * (t - t₀)) - 1 := by
        have hi : ∀ x : Fin d, IntervalIntegrable (fun s ↦ Real.exp (lam * (s - t₀)) *
            ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x)) volume t₀ t :=
          fun x ↦ intervalIntegrable_of_integrableOn_Icc (hexp_intOn hν x) ⟨le_rfl, ht⟩ ht_m
        have hsum_comm : ∀ s_fin : Finset (Fin d),
            (∑ x ∈ s_fin, expInt ν t x = ∫ s in t₀..t, ∑ x ∈ s_fin,
              Real.exp (lam * (s - t₀)) * ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x)) ∧
            IntervalIntegrable (fun s ↦ ∑ x ∈ s_fin,
              Real.exp (lam * (s - t₀)) * ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x))
              volume t₀ t := by
          intro s_fin
          induction s_fin using Finset.induction_on with
          | empty => simp
          | @insert x₀ s_fin hx ih =>
            have heq : (fun s ↦ ∑ x ∈ insert x₀ s_fin, Real.exp (lam * (s - t₀)) *
                ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x)) =
                (fun s ↦ Real.exp (lam * (s - t₀)) *
                    ((kfpField α s (ν s)).ofLp x₀ + lam * (ν s).ofLp x₀) +
                  ∑ x ∈ s_fin, Real.exp (lam * (s - t₀)) *
                    ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x)) :=
              funext fun s ↦ Finset.sum_insert hx
            refine ⟨?_, heq ▸ (hi x₀).add ih.2⟩
            rw [Finset.sum_insert hx, ih.1, ← intervalIntegral.integral_add (hi x₀) ih.2, heq]
        rw [(hsum_comm Finset.univ).1]
        have hcongr : EqOn (fun s ↦ ∑ x : Fin d, Real.exp (lam * (s - t₀)) *
            ((kfpField α s (ν s)).ofLp x + lam * (ν s).ofLp x))
            (fun s ↦ lam * Real.exp (lam * (s - t₀))) (uIcc t₀ t) := by
          intro s hs
          dsimp only
          have hs_m : s ∈ Icc t₀ T :=
            ⟨(uIcc_of_le ht_m.1 ▸ hs).1, (uIcc_of_le ht_m.1 ▸ hs).2.trans ht_m.2⟩
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, (hν_simp s hs_m).2,
            mul_one]
          have hkfp0 : ∑ x : Fin d, (kfpField α s (ν s)).ofLp x = 0 := by
            simp_rw [kfpField_ofLp]
            rw [Finset.sum_comm]
            exact Finset.sum_eq_zero fun y _ ↦ by
              rw [← Finset.mul_sum, row_sum_eq_zero_of_mem_transitionRateMatrix (hα.2 s hs_m) y,
                mul_zero]
          rw [hkfp0, zero_add, mul_comm]
        rw [intervalIntegral.integral_congr hcongr]
        have hd : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun r ↦ Real.exp (lam * (r - t₀)))
            (lam * Real.exp (lam * (s - t₀))) s := fun s _ ↦ by
          simpa [mul_comm] using (((hasDerivAt_id' s).sub_const t₀).const_mul lam).exp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop :
            Continuous fun s ↦ lam * Real.exp (lam * (s - t₀))).intervalIntegrable t₀ t)]
        simp
      change ∑ x : Fin d, Real.exp (-lam * (t - t₀)) *
          ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt ν t x) = 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, η.sum_eq_one, hsum_int,
        add_sub_cancel, ← Real.exp_add]
      simp
  let K_coord : ℝ := (d : ℝ) * M_α + lam
  let K_op : ℝ := Real.sqrt (d : ℝ) * K_coord + 1
  have hK_coord : 0 ≤ K_coord := by positivity
  have hK_op : 0 < K_op := by positivity
  have hpic_diff : ∀ {ν₁ ν₂ : ℝ → EuclideanSpace ℝ (Fin d)},
      ContinuousOn ν₁ (Icc t₀ T) → ContinuousOn ν₂ (Icc t₀ T) →
      ∀ t ∈ Icc t₀ T,
      ‖picardOp ν₁ t - picardOp ν₂ t‖ ≤ K_op * ∫ s in t₀..t, ‖ν₁ s - ν₂ s‖ := by
    intro ν₁ ν₂ hν₁ hν₂ t ht_m
    have hnorm_int : IntervalIntegrable (fun s ↦ ‖ν₁ s - ν₂ s‖) volume t₀ t :=
      (hν₁.sub hν₂).norm.mono (Icc_subset_Icc_right ht_m.2) |>.intervalIntegrable_of_Icc ht_m.1
    have hint_nn : 0 ≤ ∫ s in t₀..t, ‖ν₁ s - ν₂ s‖ :=
      intervalIntegral.integral_nonneg ht_m.1 fun _ _ ↦ norm_nonneg _
    have hcoord : ∀ x : Fin d,
        |(picardOp ν₁ t - picardOp ν₂ t).ofLp x| ≤ K_coord * ∫ s in t₀..t, ‖ν₁ s - ν₂ s‖ := by
      intro x
      have hi₁ := intervalIntegrable_of_integrableOn_Icc (hexp_intOn hν₁ x) ⟨le_rfl, ht⟩ ht_m
      have hi₂ := intervalIntegrable_of_integrableOn_Icc (hexp_intOn hν₂ x) ⟨le_rfl, ht⟩ ht_m
      change |Real.exp (-lam * (t - t₀)) * ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt ν₁ t x) -
          Real.exp (-lam * (t - t₀)) * ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt ν₂ t x)| ≤ _
      rw [← mul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have h_int_norm :
          |∫ s in t₀..t, Real.exp (lam * (s - t₀)) *
              ((kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x) -
            Real.exp (lam * (s - t₀)) *
              ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x)| ≤
          ∫ s in t₀..t, |Real.exp (lam * (s - t₀)) *
              ((kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x) -
            Real.exp (lam * (s - t₀)) *
              ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x)| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦
            Real.exp (lam * (s - t₀)) * ((kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x) -
            Real.exp (lam * (s - t₀)) * ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x))
            ht_m.1
      calc Real.exp (-lam * (t - t₀)) *
            |∫ s in t₀..t, Real.exp (lam * (s - t₀)) *
                ((kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x) -
              Real.exp (lam * (s - t₀)) *
                ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x)|
        _ ≤ Real.exp (-lam * (t - t₀)) *
              ∫ s in t₀..t, |Real.exp (lam * (s - t₀)) *
                  ((kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x) -
                Real.exp (lam * (s - t₀)) *
                  ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x)| :=
            mul_le_mul_of_nonneg_left h_int_norm (Real.exp_pos _).le
        _ = ∫ s in t₀..t, Real.exp (-lam * (t - t₀)) *
              |Real.exp (lam * (s - t₀)) *
                  ((kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x) -
                Real.exp (lam * (s - t₀)) *
                  ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x)| := by
            rw [intervalIntegral.integral_const_mul]
        _ ≤ ∫ s in t₀..t, K_coord * ‖ν₁ s - ν₂ s‖ := by
            refine intervalIntegral.integral_mono_on ht_m.1
              ((hi₁.sub hi₂).abs.const_mul _) (hnorm_int.const_mul _) fun s hs ↦ ?_
            have hs_m : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans ht_m.2⟩
            have hexp_le : Real.exp (-lam * (t - t₀)) * Real.exp (lam * (s - t₀)) ≤ 1 := by
              rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [hs.2]
            have hsub_val : (kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x -
                ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x) =
                (∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x) + lam * (ν₁ s - ν₂ s).ofLp x := by
              calc (kfpField α s (ν₁ s)).ofLp x + lam * (ν₁ s).ofLp x -
                    ((kfpField α s (ν₂ s)).ofLp x + lam * (ν₂ s).ofLp x)
                _ = ((kfpField α s (ν₁ s)).ofLp x - (kfpField α s (ν₂ s)).ofLp x) +
                      (lam * (ν₁ s).ofLp x - lam * (ν₂ s).ofLp x) := by ring
                _ = (∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x) +
                      lam * (ν₁ s - ν₂ s).ofLp x := by
                    simp only [kfpField_ofLp, PiLp.sub_apply, ← Finset.sum_sub_distrib]
                    congr 1
                    · exact Finset.sum_congr rfl fun y _ ↦ by ring
                    · ring
            rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc, hsub_val]
            have hval_le : |(∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x) +
                lam * (ν₁ s - ν₂ s).ofLp x| ≤ K_coord * ‖ν₁ s - ν₂ s‖ := by
              calc |(∑ y : Fin d, (ν₁ s - ν₂ s).ofLp y * α s y x) +
                    lam * (ν₁ s - ν₂ s).ofLp x|
                _ ≤ (∑ y : Fin d, |(ν₁ s - ν₂ s).ofLp y| * |α s y x|) +
                      lam * |(ν₁ s - ν₂ s).ofLp x| := by
                    refine (abs_add_le _ _).trans
                      (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                        (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)) ?_)
                    rw [abs_mul, abs_of_pos hlam]
                _ ≤ (∑ _y : Fin d, ‖ν₁ s - ν₂ s‖ * M_α) + lam * ‖ν₁ s - ν₂ s‖ :=
                    add_le_add (Finset.sum_le_sum fun y _ ↦ mul_le_mul
                      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ν₁ s - ν₂ s) y)
                      (hM s hs_m y x) (abs_nonneg _) (norm_nonneg _))
                      (mul_le_mul_of_nonneg_left
                        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ν₁ s - ν₂ s) x)
                        hlam.le)
                _ = K_coord * ‖ν₁ s - ν₂ s‖ := by
                    simp only [K_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                      nsmul_eq_mul]; ring
            exact (mul_le_mul hexp_le hval_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = K_coord * ∫ s in t₀..t, ‖ν₁ s - ν₂ s‖ := intervalIntegral.integral_const_mul _ _
    exact (norm_le_sqrt_mul_of_abs_le (mul_nonneg hK_coord hint_nn) hcoord).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hint_nn)
  let μ_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ picardOp^[n] (fun _ ↦ (η : EuclideanSpace ℝ (Fin d)))
  have hseq_cont : ∀ n : ℕ, ContinuousOn (μ_seq n) (Icc t₀ T) := by
    intro n; induction n with
    | zero => exact continuousOn_const
    | succ n ih => simpa only [μ_seq, Function.iterate_succ_apply'] using hpic_cont ih
  have hseq_simp : ∀ n : ℕ, ∀ t ∈ Icc t₀ T, μ_seq n t ∈ probSimplexSet d := by
    intro n; induction n with
    | zero => exact fun _ _ ↦ η.2
    | succ n ih =>
      simpa only [μ_seq, Function.iterate_succ_apply'] using hpic_simp (hseq_cont n) ih
  have hseq_t₀ : ∀ n : ℕ, μ_seq n t₀ = (η : EuclideanSpace ℝ (Fin d)) := by
    intro n; cases n with
    | zero => rfl
    | succ n =>
      ext x
      simp [μ_seq, Function.iterate_succ_apply', picardOp, expInt]
  have hseq_diff : ∀ n : ℕ, ∀ t ∈ Icc t₀ T,
      ‖μ_seq (n + 1) t - μ_seq n t‖ ≤ 2 * (K_op * (t - t₀)) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht_m
      have h1 := norm_le_one_of_mem_probSimplexSet (hseq_simp 1 t ht_m)
      have h0 := norm_le_one_of_mem_probSimplexSet (hseq_simp 0 t ht_m)
      simpa using (norm_sub_le (μ_seq 1 t) (μ_seq 0 t)).trans (by linarith)
    | succ n ih =>
      intro t ht_m
      have hle := hpic_diff (hseq_cont (n + 1)) (hseq_cont n) t ht_m
      have hint_mono : ∫ s in t₀..t, ‖μ_seq (n + 1) s - μ_seq n s‖ ≤
          ∫ s in t₀..t, 2 * (K_op * (s - t₀)) ^ n / (n.factorial : ℝ) := by
        refine intervalIntegral.integral_mono_on ht_m.1
          (((hseq_cont (n + 1)).sub (hseq_cont n)).norm.mono (Icc_subset_Icc_right ht_m.2)
            |>.intervalIntegrable_of_Icc ht_m.1)
          ((by fun_prop : Continuous fun s ↦
            2 * (K_op * (s - t₀)) ^ n / (n.factorial : ℝ)).intervalIntegrable t₀ t)
          fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht_m.2⟩
      let G : ℝ → ℝ :=
        fun s ↦ 2 * (K_op * (s - t₀)) ^ (n + 1) / (K_op * ((n + 1).factorial : ℝ))
      have hG : ∀ s : ℝ, HasDerivAt G (2 * (K_op * (s - t₀)) ^ n / (n.factorial : ℝ)) s :=
        fun s ↦ by
          have hlin : HasDerivAt (fun r : ℝ ↦ K_op * (r - t₀)) (K_op * 1) s :=
            ((hasDerivAt_id' s).sub_const t₀).const_mul K_op
          have hpow := (hlin.pow (n + 1)).const_mul (2 / (K_op * ((n + 1).factorial : ℝ)))
          have hd_eq : 2 / (K_op * ((n + 1).factorial : ℝ)) *
              (((n + 1 : ℕ) : ℝ) * (K_op * (s - t₀)) ^ n * (K_op * 1)) =
              2 * (K_op * (s - t₀)) ^ n / (n.factorial : ℝ) := by
            have hfact : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
            have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            have hk0 : K_op ≠ 0 := hK_op.ne'
            rw [hfact]; field_simp
          refine (hpow.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
          · dsimp only [G]; simp only [Pi.pow_apply]; ring
          · rw [Nat.add_sub_cancel]; exact hd_eq
      have hG_int : ∫ s in t₀..t, 2 * (K_op * (s - t₀)) ^ n / (n.factorial : ℝ) = G t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG s)
          ((by fun_prop : Continuous fun s ↦
            2 * (K_op * (s - t₀)) ^ n / (n.factorial : ℝ)).intervalIntegrable t₀ t)]
        simp [G]
      calc ‖μ_seq (n + 2) t - μ_seq (n + 1) t‖
        _ = ‖picardOp (μ_seq (n + 1)) t - picardOp (μ_seq n) t‖ := by
            simp only [μ_seq, Function.iterate_succ_apply']
        _ ≤ K_op * ∫ s in t₀..t, ‖μ_seq (n + 1) s - μ_seq n s‖ := hle
        _ ≤ K_op * G t := by
            rw [← hG_int]; exact mul_le_mul_of_nonneg_left hint_mono hK_op.le
        _ = 2 * (K_op * (t - t₀)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
            dsimp only [G]; have hk0 : K_op ≠ 0 := hK_op.ne'; field_simp
  have : CompactSpace (Icc t₀ T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f_seq : ℕ → C(Icc t₀ T, EuclideanSpace ℝ (Fin d)) := fun n ↦
    { toFun := fun t ↦ μ_seq n t.1
      continuous_toFun := continuousOn_iff_continuous_domRestrict.mp (hseq_cont n) }
  have hcauchy : CauchySeq f_seq := by
    have hsum : Summable (fun n : ℕ ↦ 2 * (K_op * (T - t₀)) ^ n / (n.factorial : ℝ)) := by
      simpa only [mul_div_assoc] using
        (Real.summable_pow_div_factorial (K_op * (T - t₀))).mul_left 2
    refine cauchySeq_of_summable_dist (hsum.of_nonneg_of_le (fun _ ↦ dist_nonneg) fun n ↦ ?_)
    rw [dist_comm]
    refine ContinuousMap.dist_le (by positivity) |>.2 fun s ↦ ?_
    rw [dist_eq_norm]
    have hpow : (K_op * (s.1 - t₀)) ^ n ≤ (K_op * (T - t₀)) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hK_op.le (sub_nonneg.mpr s.2.1))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right s.2.2 t₀) hK_op.le) n
    exact (hseq_diff n s.1 s.2).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow zero_le_two) (Nat.cast_nonneg _))
  obtain ⟨f_lim, hf_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  let μ : ℝ → EuclideanSpace ℝ (Fin d) := IccExtend ht f_lim
  have hμ_cont : ContinuousOn μ (Icc t₀ T) := f_lim.continuous.Icc_extend'.continuousOn
  have hμ_eval : ∀ t (ht_m : t ∈ Icc t₀ T), μ t = f_lim ⟨t, ht_m⟩ :=
    fun t ht_m ↦ IccExtend_of_mem ht f_lim ht_m
  have hμ_tend : ∀ t ∈ Icc t₀ T, Tendsto (fun n ↦ μ_seq n t) atTop (𝓝 (μ t)) := fun t ht_m ↦ by
    rw [hμ_eval t ht_m, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hf_tend)
    change dist ((f_seq n) ⟨t, ht_m⟩) (f_lim ⟨t, ht_m⟩) ≤ dist (f_seq n) f_lim
    exact ContinuousMap.dist_apply_le_dist (⟨t, ht_m⟩ : Icc t₀ T)
  have hμ_t₀ : μ t₀ = (η : EuclideanSpace ℝ (Fin d)) :=
    tendsto_nhds_unique (hμ_tend t₀ ⟨le_rfl, ht⟩) (by simp_rw [hseq_t₀]; exact tendsto_const_nhds)
  have hμ_simp : ∀ t ∈ Icc t₀ T, μ t ∈ probSimplexSet d := fun t ht_m ↦
    (isClosed_probSimplexSet d).mem_of_tendsto (hμ_tend t ht_m)
      (Eventually.of_forall fun n ↦ hseq_simp n t ht_m)
  have hμ_fix : ∀ t ∈ Icc t₀ T, picardOp μ t = μ t := fun t ht_m ↦ by
    have hp_tend : Tendsto (fun n ↦ μ_seq (n + 1) t) atTop (𝓝 (picardOp μ t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n ↦ K_op * ((t - t₀) * dist (f_seq n) f_lim))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · have hle := hpic_diff (hseq_cont n) hμ_cont t ht_m
        have hm : ∫ s in t₀..t, ‖μ_seq n s - μ s‖ ≤
            ∫ _s in t₀..t, dist (f_seq n) f_lim := by
          refine intervalIntegral.integral_mono_on ht_m.1
            (((hseq_cont n).sub hμ_cont).norm.mono (Icc_subset_Icc_right ht_m.2)
              |>.intervalIntegrable_of_Icc ht_m.1)
            intervalIntegrable_const fun s hs ↦ ?_
          have hs_m : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans ht_m.2⟩
          rw [hμ_eval s hs_m, ← dist_eq_norm]
          change dist ((f_seq n) ⟨s, hs_m⟩) (f_lim ⟨s, hs_m⟩) ≤ dist (f_seq n) f_lim
          exact ContinuousMap.dist_apply_le_dist (⟨s, hs_m⟩ : Icc t₀ T)
        have hconst : ∫ _s in t₀..t, dist (f_seq n) f_lim = (t - t₀) * dist (f_seq n) f_lim := by
          simp [smul_eq_mul]
        calc ‖μ_seq (n + 1) t - picardOp μ t‖
          _ = ‖picardOp (μ_seq n) t - picardOp μ t‖ := by
              simp only [μ_seq, Function.iterate_succ_apply']
          _ ≤ K_op * ((t - t₀) * dist (f_seq n) f_lim) :=
              hle.trans (mul_le_mul_of_nonneg_left (hm.trans_eq hconst) hK_op.le)
      · have hd : Tendsto (fun n ↦ dist (f_seq n) f_lim) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hf_tend
        simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hd))
    exact tendsto_nhds_unique hp_tend ((hμ_tend t ht_m).comp (tendsto_add_atTop_nat 1))
  have hμ_int : ∀ t ∈ Icc t₀ T, ∀ x : Fin d,
      (μ t).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x +
        ∫ s in t₀..t, ∑ y : Fin d, (μ s).ofLp y * α s y x := by
    intro t ht_m x
    let g : ℝ → ℝ := fun s ↦
      Real.exp (lam * (s - t₀)) * ((kfpField α s (μ s)).ofLp x + lam * (μ s).ofLp x)
    have hg_int : IntervalIntegrable g volume t₀ T :=
      intervalIntegrable_of_integrableOn_Icc (hexp_intOn hμ_cont x) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    have hq_eq : ∀ s ∈ Icc t₀ T, (μ s).ofLp x =
        Real.exp (-lam * (s - t₀)) * ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt μ s x) :=
      fun s hs ↦ by rw [← hμ_fix s hs]
    have he_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Real.exp (-lam * (r - t₀))) t₀ T :=
      (ContDiff.contDiffOn (by fun_prop) :
        ContDiffOn ℝ 1 (fun r : ℝ ↦ Real.exp (-lam * (r - t₀)))
          (uIcc t₀ T)).absolutelyContinuousOnInterval
    have hint_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ expInt μ r x) t₀ T :=
      hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hconst_ac : AbsolutelyContinuousOnInterval
        (fun _ : ℝ ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x) t₀ T :=
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x)
        (uIcc t₀ T)).absolutelyContinuousOnInterval
    have hμ_ac : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ (μ r).ofLp x) t₀ T :=
      (he_ac.mul (hconst_ac.add hint_ac)).congr fun r hr ↦ by
        rw [uIcc_of_le ht] at hr; exact (hq_eq r hr).symm
    have h_ae_int := hg_int.ae_hasDerivAt_integral
    have hnot_end : ∀ᵐ r : ℝ, r ≠ t₀ ∧ r ≠ T := by
      simp only [ae_iff, not_and_or, not_not]
      have hset : {r : ℝ | r = t₀ ∨ r = T} = {t₀, T} := by ext r; simp
      rw [hset]
      exact Set.Finite.measure_zero (Set.toFinite ({t₀, T} : Set ℝ)) volume
    have hμ_ae : ∀ᵐ s : ℝ, s ∈ uIoc t₀ T →
        HasDerivAt (fun r ↦ (μ r).ofLp x) ((kfpField α s (μ s)).ofLp x) s := by
      filter_upwards [h_ae_int, hnot_end] with s hs_int ⟨_, hneT⟩ hs_ioc
      have hs_oo : s ∈ Ioo t₀ T := by
        rw [uIoc_of_le ht] at hs_ioc
        exact ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hneT⟩
      have hderiv_int : HasDerivAt (fun r ↦ expInt μ r x) (g s) s :=
        hs_int (uIcc_of_le ht ▸ Ioo_subset_Icc_self hs_oo) t₀ left_mem_uIcc
      have hderiv_e : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * (r - t₀)))
          (-lam * Real.exp (-lam * (s - t₀))) s := by
        simpa [mul_comm] using (((hasDerivAt_id' s).sub_const t₀).const_mul (-lam)).exp
      have hderiv_sum : HasDerivAt
          (fun r : ℝ ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt μ r x) (g s) s := by
        convert (hasDerivAt_const s ((η : EuclideanSpace ℝ (Fin d)).ofLp x)).add hderiv_int using 1
        simp
      have hderiv_q : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * (r - t₀)) *
          ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt μ r x))
          ((kfpField α s (μ s)).ofLp x) s := by
        have hmul := hderiv_e.mul hderiv_sum
        have heq_d : (-lam * Real.exp (-lam * (s - t₀))) *
            ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt μ s x) +
            Real.exp (-lam * (s - t₀)) * g s = (kfpField α s (μ s)).ofLp x := by
          have hs_cc := Ioo_subset_Icc_self hs_oo
          have h1 : Real.exp (-lam * (s - t₀)) *
              ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt μ s x) = (μ s).ofLp x :=
            (hq_eq s hs_cc).symm
          have h2 : Real.exp (-lam * (s - t₀)) * Real.exp (lam * (s - t₀)) = 1 := by
            rw [← Real.exp_add]; simp
          dsimp only [g]
          calc (-lam * Real.exp (-lam * (s - t₀))) *
                ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt μ s x) +
                Real.exp (-lam * (s - t₀)) * (Real.exp (lam * (s - t₀)) *
                  ((kfpField α s (μ s)).ofLp x + lam * (μ s).ofLp x))
            _ = -lam * (Real.exp (-lam * (s - t₀)) *
                  ((η : EuclideanSpace ℝ (Fin d)).ofLp x + expInt μ s x)) +
                  (Real.exp (-lam * (s - t₀)) * Real.exp (lam * (s - t₀))) *
                    ((kfpField α s (μ s)).ofLp x + lam * (μ s).ofLp x) := by ring
            _ = -lam * (μ s).ofLp x + 1 * ((kfpField α s (μ s)).ofLp x + lam * (μ s).ofLp x) := by
                rw [h1, h2]
            _ = (kfpField α s (μ s)).ofLp x := by ring
        exact heq_d ▸ hmul
      refine hderiv_q.congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hs_oo.1 hs_oo.2] with r hr
      exact hq_eq r hr
    have hsub_ucc : uIcc t₀ t ⊆ uIcc t₀ T := by
      rw [uIcc_of_le ht_m.1, uIcc_of_le ht]; exact Icc_subset_Icc_right ht_m.2
    have hftc := (hμ_ac.mono hsub_ucc).integral_eq_sub_of_ae_hasDerivAt
      (hμ_ae.mono fun s hs hs_ioc ↦ hs (by
        rw [uIoc_of_le ht_m.1] at hs_ioc; rw [uIoc_of_le ht]
        exact Ioc_subset_Ioc_right ht_m.2 hs_ioc))
    have hμ_t₀x : (μ t₀).ofLp x = (η : EuclideanSpace ℝ (Fin d)).ofLp x := by rw [hμ_t₀]
    simp_rw [kfpField_ofLp] at hftc
    linarith [hftc]
  exact ⟨μ, ⟨hμ_cont, hμ_t₀, hμ_simp, hμ_int⟩,
    fun ν hν ↦ huniq ν μ hν ⟨hμ_cont, hμ_t₀, hμ_simp, hμ_int⟩⟩

/-- Global existence and uniqueness on `[t₀, T]` of the Carathéodory Kolmogorov forward state-law
trajectory starting at `η : ProbSimplex d` under a measurable admissible control `α`. -/
theorem existsUnique_stateLawFrom {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hA_nonneg : A ⊆ Ici 0) (hA_bdd : BddAbove A) (η : ProbSimplex d)
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : IsAdmissibleControl A t₀ T α) :
    ∃ μ : ℝ → EuclideanSpace ℝ (Fin d),
      IsStateLawFrom t₀ T η α μ ∧
      ∀ ν : ℝ → EuclideanSpace ℝ (Fin d), IsStateLawFrom t₀ T η α ν → EqOn ν μ (Icc t₀ T) := by
  obtain ⟨R, hR0, _, hM⟩ := entry_bound_of_bddAbove hA_nonneg hA_bdd hα.2
  exact existsUnique_stateLawFrom_of_bounded ht hA_nonneg (mul_nonneg (Nat.cast_nonneg d) hR0) η
    hα hM

/-- Global existence and uniqueness on `[t₀, T]` of the Kolmogorov forward state-law
trajectory for a `ContinuousOn` admissible control (without requiring `BddAbove A`). -/
theorem existsUnique_stateLawFrom_of_continuousOn {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hA_nonneg : A ⊆ Ici 0) (η : ProbSimplex d) {α : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hα_cont : ContinuousOn α (Icc t₀ T))
    (hα_mem : ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A) :
    ∃ μ : ℝ → EuclideanSpace ℝ (Fin d),
      IsStateLawFrom t₀ T η α μ ∧
      ∀ ν : ℝ → EuclideanSpace ℝ (Fin d), IsStateLawFrom t₀ T η α ν → EqOn ν μ (Icc t₀ T) := by
  choose C hC using fun p : Fin d × Fin d ↦
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_entry_of_continuousOn_matrix hα_cont
      p.1 p.2)
  let M_α : ℝ := ∑ p : Fin d × Fin d, max (C p) 0
  have hM0 : 0 ≤ M_α := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hM : ∀ t ∈ Icc t₀ T, ∀ y x : Fin d, |α t y x| ≤ M_α := fun t ht_m y x ↦ by
    have h1 : |α t y x| ≤ max (C (y, x)) 0 :=
      le_trans (by simpa only [Real.norm_eq_abs] using hC (y, x) t ht_m) (le_max_left _ _)
    exact h1.trans (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ (y, x)))
  exact existsUnique_stateLawFrom_of_bounded ht hA_nonneg hM0 η
    (isAdmissibleControl_of_continuousOn hα_cont hα_mem) hM

/-- The state-law evolution `t ↦ μ(t)` on `[t₀, T]` starting at `η : ProbSimplex d` under control
`α`, choosing a trajectory satisfying `IsStateLawFrom t₀ T η α` whenever one exists and returning
the constant trajectory `η` otherwise. -/
noncomputable def stateLawFrom {d : ℕ} (t₀ T : ℝ) (η : ProbSimplex d)
    (α : ℝ → Matrix (Fin d) (Fin d) ℝ) : ℝ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ μ, IsStateLawFrom t₀ T η α μ then Classical.choose h
    else fun _ ↦ (η : EuclideanSpace ℝ (Fin d))

/-- Under `t₀ ≤ T`, `A ⊆ Ici 0`, `BddAbove A`, and `IsAdmissibleControl A t₀ T α`,
`stateLawFrom t₀ T η α` satisfies `IsStateLawFrom t₀ T η α`. -/
theorem isStateLawFrom_stateLawFrom {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hA_nonneg : A ⊆ Ici 0) (hA_bdd : BddAbove A) (η : ProbSimplex d)
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : IsAdmissibleControl A t₀ T α) :
    IsStateLawFrom t₀ T η α (stateLawFrom t₀ T η α) := by
  classical
  obtain ⟨μ, hμ, _⟩ := existsUnique_stateLawFrom ht hA_nonneg hA_bdd η hα
  have hex : ∃ ν, IsStateLawFrom t₀ T η α ν := ⟨μ, hμ⟩
  unfold stateLawFrom
  split_ifs
  exact Classical.choose_spec hex

/-- Under `t₀ ≤ T`, `A ⊆ Ici 0`, and a `ContinuousOn` transition-rate control `α`,
`stateLawFrom t₀ T η α` satisfies `IsStateLawFrom t₀ T η α`. -/
theorem isStateLawFrom_stateLawFrom_of_continuousOn {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hA_nonneg : A ⊆ Ici 0) (η : ProbSimplex d) {α : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hα_cont : ContinuousOn α (Icc t₀ T))
    (hα_mem : ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A) :
    IsStateLawFrom t₀ T η α (stateLawFrom t₀ T η α) := by
  classical
  obtain ⟨μ, hμ, _⟩ := existsUnique_stateLawFrom_of_continuousOn ht hA_nonneg η hα_cont hα_mem
  have hex : ∃ ν, IsStateLawFrom t₀ T η α ν := ⟨μ, hμ⟩
  unfold stateLawFrom
  split_ifs
  exact Classical.choose_spec hex

/-- Continuity of `stateLawFrom t₀ T η α` on `Icc t₀ T`. -/
theorem stateLawFrom_continuousOn {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hA_nonneg : A ⊆ Ici 0) (hA_bdd : BddAbove A) (η : ProbSimplex d)
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : IsAdmissibleControl A t₀ T α) :
    ContinuousOn (stateLawFrom t₀ T η α) (Icc t₀ T) :=
  (isStateLawFrom_stateLawFrom ht hA_nonneg hA_bdd η hα).1

/-- Initial condition `stateLawFrom t₀ T η α t₀ = η`. -/
@[simp]
theorem stateLawFrom_init {d : ℕ} (t₀ T : ℝ) (η : ProbSimplex d)
    (α : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    stateLawFrom t₀ T η α t₀ = (η : EuclideanSpace ℝ (Fin d)) := by
  classical
  unfold stateLawFrom
  split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · rfl

/-- Simplex invariance `stateLawFrom t₀ T η α t ∈ probSimplexSet d` for all `t ∈ Icc t₀ T`. -/
theorem stateLawFrom_mem_probSimplexSet {d : ℕ} (t₀ T : ℝ) (η : ProbSimplex d)
    (α : ℝ → Matrix (Fin d) (Fin d) ℝ) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    stateLawFrom t₀ T η α t ∈ probSimplexSet d := by
  classical
  unfold stateLawFrom
  split_ifs with h
  · exact (Classical.choose_spec h).2.2.1 t ht
  · exact η.2

/-- Coordinatewise classical Kolmogorov forward derivative of `stateLawFrom t₀ T η α` on
`Icc t₀ T` for a `ContinuousOn` transition-rate control `α`. -/
theorem stateLawFrom_hasDerivWithinAt {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hA_nonneg : A ⊆ Ici 0) (η : ProbSimplex d) {α : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hα_cont : ContinuousOn α (Icc t₀ T))
    (hα_mem : ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A)
    {t : ℝ} (ht_mem : t ∈ Icc t₀ T) (x : Fin d) :
    HasDerivWithinAt (fun s ↦ (stateLawFrom t₀ T η α s).ofLp x)
      (∑ y : Fin d, (stateLawFrom t₀ T η α t).ofLp y * α t y x) (Icc t₀ T) t := by
  have hlaw := isStateLawFrom_stateLawFrom_of_continuousOn ht hA_nonneg η hα_cont hα_mem
  let g : ℝ → ℝ := fun s ↦ ∑ y : Fin d, (stateLawFrom t₀ T η α s).ofLp y * α s y x
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    continuousOn_finsetSum _ fun y _ ↦
      ((EuclideanSpace.proj y).continuous.comp_continuousOn hlaw.1).mul
        (continuousOn_entry_of_continuousOn_matrix hα_cont y x)
  let gExt : ℝ → ℝ := IccExtend ht (fun s : Icc t₀ T ↦ g s.1)
  have hgExt_cont : Continuous gExt :=
    (continuousOn_iff_continuous_domRestrict.mp hg_cont).Icc_extend'
  have hgExt_eq : EqOn gExt g (Icc t₀ T) := fun s hs ↦ IccExtend_of_mem ht _ hs
  have hd : HasDerivAt (fun s ↦ (η : EuclideanSpace ℝ (Fin d)).ofLp x + ∫ r in t₀..s, gExt r)
      (gExt t) t := by
    refine (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable t₀ t)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt).const_add _
  rw [hgExt_eq ht_mem] at hd
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq
    (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_) ?_
  · dsimp only
    rw [hlaw.2.2.2 s hs x]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    exact (hgExt_eq ⟨hr.1, hr.2.trans hs.2⟩).symm
  · dsimp only
    rw [hlaw.2.2.2 t ht_mem x]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht_mem.1] at hr
    exact (hgExt_eq ⟨hr.1, hr.2.trans ht_mem.2⟩).symm

/-- Any solution `ν` satisfying `IsStateLawFrom t₀ T η α ν` agrees with `stateLawFrom t₀ T η α`
on `Icc t₀ T`. -/
theorem eqOn_stateLawFrom_of_isStateLawFrom {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ ≤ T)
    (hA_nonneg : A ⊆ Ici 0) (hA_bdd : BddAbove A) (η : ProbSimplex d)
    {α : ℝ → Matrix (Fin d) (Fin d) ℝ} (hα : IsAdmissibleControl A t₀ T α)
    {ν : ℝ → EuclideanSpace ℝ (Fin d)} (hν : IsStateLawFrom t₀ T η α ν) :
    EqOn ν (stateLawFrom t₀ T η α) (Icc t₀ T) := by
  obtain ⟨μ, _, huniq⟩ := existsUnique_stateLawFrom ht hA_nonneg hA_bdd η hα
  exact (huniq ν hν).trans
    (huniq (stateLawFrom t₀ T η α) (isStateLawFrom_stateLawFrom ht hA_nonneg hA_bdd η hα)).symm

/-- Infinitesimal transition-rate derivative at `t₀` starting from the point mass `basisSimplex x`:
for `t₀ < T`, the right-hand derivative of `(stateLawFrom t₀ T (basisSimplex x) α t)_y` at `t₀` is
`α t₀ x y`. -/
theorem stateLawFrom_basisSimplex_hasDerivWithinAt {d : ℕ} {A : Set ℝ} {t₀ T : ℝ} (ht : t₀ < T)
    (hA_nonneg : A ⊆ Ici 0) (x y : Fin d) {α : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hα_cont : ContinuousOn α (Icc t₀ T))
    (hα_mem : ∀ t ∈ Icc t₀ T, α t ∈ TransitionRateMatrix A) :
    HasDerivWithinAt (fun t ↦ (stateLawFrom t₀ T (basisSimplex x) α t).ofLp y)
      (α t₀ x y) (Icc t₀ T) t₀ := by
  have hd := stateLawFrom_hasDerivWithinAt ht.le hA_nonneg (basisSimplex x) hα_cont hα_mem
    ⟨le_rfl, ht.le⟩ y
  have hsum : ∑ z : Fin d, (stateLawFrom t₀ T (basisSimplex x) α t₀).ofLp z * α t₀ z y =
      α t₀ x y := by
    rw [stateLawFrom_init]
    simp [basisSimplex_ofLp]
  exact hsum ▸ hd

end Papers.arxiv_2602_13169
