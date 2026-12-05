module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import Papers.arxiv_2602_00967.ConstPositivityGenerators

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moment Lévy Measures, Generator Coefficient Sequences, and Gaussian Moments

This module establishes the foundational moment-measure, cutoff-drift, generator-sequence, and
Gaussian moment-representation machinery for Section 6 (`thm:mainPosGenerators`, lines 771–799) of
Philipp J. di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to
\mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver: A Short Review"*
(`arXiv:2602.00967v1`), proved under standard Lean axioms:

1. **Moment Lévy measures and cutoff drift conversion**:
   `IsMomentLevyMeasure`, `isSymm_and_posSemidef_iff`, `isLevyMeasure_of_quad_moments`,
   `integrableOn_coord_norm_ge_one`, `integrable_cutoff_shift`, `levyTripletOfCutoff`, and
   `cutoffDriftOfLevyTriplet`.
2. **Generator moment sequence and three-regime characterization**:
   `gaussianDiffSeq`, `jumpDiffSeq`, `levyGeneratorOpSeq`, `levyGeneratorSeq`, and
   `div_multiFactorial_eq_levyGeneratorOpSeq_iff`.
3. **Multivariate Gaussian moment representation**:
   `isKMomentRepresentingMeasure_dirac`, `isKMomentRepresentingMeasure_stdGaussian`,
   `isKMomentRepresentingMeasure_multivariateGaussian`, and
   `isConstDiffRepresentingMeasure_multivariateGaussian`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 6 (, lines 771–799).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open MvPolynomial ProbabilityTheory Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace

/-! ### 1. Moment Lévy measures and cutoff drift conversion -/

section MomentLevyMeasures

variable {n : ℕ}

/-- Monomial absolute bound $|x^\alpha| \le \|x\|^{|\alpha|}$ on Euclidean space. -/
theorem euclidMonomialEval_abs_le_norm_pow (α : Fin n →₀ ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    |euclidMonomialEval α x| ≤ ‖x‖ ^ (α.sum fun _ m ↦ m) := by
  calc |euclidMonomialEval α x|
    _ = ∏ i : Fin n, |x i| ^ α i := by
        rw [euclidMonomialEval_apply, Finset.abs_prod]
        exact Finset.prod_congr rfl fun i _ ↦ abs_pow (x i) (α i)
    _ ≤ ∏ i : Fin n, ‖x‖ ^ α i :=
        Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (abs_nonneg (x i)) (α i)) fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg (x i))
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (α i)
    _ = ‖x‖ ^ (α.sum fun _ m ↦ m) := by
        rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

/-- Evaluation of the degree-$1$ monomial `Finsupp.single i 1` at `x` is the coordinate `x i`. -/
theorem euclidMonomialEval_single_one (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclidMonomialEval (Finsupp.single i 1) x = x i := by
  rw [euclidMonomialEval_apply, Finset.prod_eq_single i
    (fun j _ hji ↦ by rw [Finsupp.single_eq_of_ne hji, pow_zero])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), Finsupp.single_eq_same, pow_one]

/-- Over `ℝ`, symmetry is automatically implied by positive semidefiniteness. -/
theorem isSymm_and_posSemidef_iff {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q.IsSymm ∧ Q.PosSemidef ↔ Q.PosSemidef :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.isHermitian.isSymm, h⟩⟩

/-- Predicate stating that a Borel measure `ν` on `EuclideanSpace ℝ (Fin n)` has no atom at `0`
and admits finite absolute moments of every order $|\alpha| \ge 2$. -/
def IsMomentLevyMeasure (ν : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ν {0} = 0 ∧ ∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
    Integrable (fun x ↦ |euclidMonomialEval α x|) ν

theorem isMomentLevyMeasure_def (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsMomentLevyMeasure ν ↔ ν {0} = 0 ∧ ∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
      Integrable (fun x ↦ |euclidMonomialEval α x|) ν := by rfl

@[simp, grind =]
theorem isMomentLevyMeasure_iff {ν : Measure (EuclideanSpace ℝ (Fin n))} :
    IsMomentLevyMeasure ν ↔ ν {0} = 0 ∧ ∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
      Integrable (fun x ↦ |euclidMonomialEval α x|) ν := by rfl

theorem integrable_abs_euclidMonomialEval_iff {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (α : Fin n →₀ ℕ) :
    Integrable (fun x ↦ |euclidMonomialEval α x|) ν ↔ Integrable (euclidMonomialEval α) ν := by
  have hm : AEStronglyMeasurable (euclidMonomialEval α) ν :=
    (continuous_euclidMonomialEval α).aestronglyMeasurable
  exact ⟨fun h ↦ (integrable_norm_iff hm).mp (by simpa only [Real.norm_eq_abs] using h),
    fun h ↦ by simpa only [Real.norm_eq_abs] using h.norm⟩

theorem integrable_euclidMonomialEval_iff_lintegral {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (α : Fin n →₀ ℕ) :
    Integrable (euclidMonomialEval α) ν ↔
      ∫⁻ x, ENNReal.ofReal |euclidMonomialEval α x| ∂ν < ∞ := by
  have hm : AEStronglyMeasurable (euclidMonomialEval α) ν :=
    (continuous_euclidMonomialEval α).aestronglyMeasurable
  exact ⟨fun h ↦ by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using h.hasFiniteIntegral,
    fun h ↦ ⟨hm, by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using h⟩⟩

/-- Integrability of `‖x‖^2` follows from integrability of all pure quadratic monomials $x_i^2$. -/
theorem integrable_norm_sq_of_quad_moments {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hquad : ∀ i : Fin n, Integrable (euclidMonomialEval (Finsupp.single i 2)) ν) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ν := by
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
    fun x ↦ ∑ i : Fin n, euclidMonomialEval (Finsupp.single i 2) x from
    funext norm_sq_eq_sum_euclidMonomialEval]
  exact integrable_finsetSum _ fun i _ ↦ hquad i

/-- A measure with no atom at `0` that integrates all pure quadratic monomials $x_i^2$ is a
Lévy measure. -/
theorem isLevyMeasure_of_quad_moments {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν0 : ν {0} = 0)
    (hquad : ∀ i : Fin n, Integrable (euclidMonomialEval (Finsupp.single i 2)) ν) :
    IsLevyMeasure ν := by
  have hfin : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ν < ∞ := by
    have h := (integrable_norm_sq_of_quad_moments hquad).hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ sq_nonneg ‖x‖)] at h
  exact ⟨hν0, (lintegral_mono (g := fun x ↦ ENNReal.ofReal (‖x‖ ^ 2)) fun x ↦
    ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hfin⟩

theorem IsMomentLevyMeasure.measure_singleton_zero {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsMomentLevyMeasure ν) : ν {0} = 0 :=
  (isMomentLevyMeasure_iff.mp hν).1

theorem IsMomentLevyMeasure.integrable_abs {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsMomentLevyMeasure ν) {α : Fin n →₀ ℕ} (hα : 2 ≤ (α.sum fun _ m ↦ m)) :
    Integrable (fun x ↦ |euclidMonomialEval α x|) ν :=
  (isMomentLevyMeasure_iff.mp hν).2 α hα

theorem isMomentLevyMeasure_mk {ν : Measure (EuclideanSpace ℝ (Fin n))} (h0 : ν {0} = 0)
    (hm : ∀ α : Fin n →₀ ℕ, 2 ≤ (α.sum fun _ m ↦ m) →
      Integrable (fun x ↦ |euclidMonomialEval α x|) ν) :
    IsMomentLevyMeasure ν :=
  isMomentLevyMeasure_iff.mpr ⟨h0, hm⟩

theorem IsMomentLevyMeasure.isLevyMeasure {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsMomentLevyMeasure ν) : IsLevyMeasure ν :=
  isLevyMeasure_of_quad_moments hν.measure_singleton_zero fun i ↦
    (integrable_abs_euclidMonomialEval_iff _).mp (hν.integrable_abs (by simp))

theorem IsMomentLevyMeasure.sigmaFinite {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsMomentLevyMeasure ν) : SigmaFinite ν := hν.isLevyMeasure.sigmaFinite

theorem IsMomentLevyMeasure.integrable {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsMomentLevyMeasure ν) {α : Fin n →₀ ℕ} (hα : 2 ≤ (α.sum fun _ m ↦ m)) :
    Integrable (euclidMonomialEval α) ν :=
  (integrable_abs_euclidMonomialEval_iff α).mp (hν.integrable_abs hα)

/-- If all quadratic monomials $x_j^2$ are `ν`-integrable, then the identity vector `x` is
integrable on `{x | 1 ≤ ‖x‖}`. -/
theorem integrableOn_vec_norm_ge_one {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hquad : ∀ j : Fin n, Integrable (euclidMonomialEval (Finsupp.single j 2)) ν) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x) {x | 1 ≤ ‖x‖} ν := by
  refine (integrable_norm_sq_of_quad_moments hquad).integrableOn.mono'
    continuous_id.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_norm).measurableSet]
    with x hx
  have hx1 : 1 ≤ ‖x‖ := hx; nlinarith

/-- If all quadratic monomials $x_j^2$ are `ν`-integrable, then every coordinate $x_i$ is
integrable on `{x | 1 ≤ ‖x‖}`. -/
theorem integrableOn_coord_norm_ge_one {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hquad : ∀ j : Fin n, Integrable (euclidMonomialEval (Finsupp.single j 2)) ν) (i : Fin n) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) {x | 1 ≤ ‖x‖} ν :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (integrableOn_vec_norm_ge_one hquad)

theorem IsMomentLevyMeasure.integrableOn_coord_norm_ge_one
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsMomentLevyMeasure ν) (i : Fin n) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) {x | 1 ≤ ‖x‖} ν :=
  Papers.arxiv_2602_00967.integrableOn_coord_norm_ge_one (fun j ↦ hν.integrable (by simp)) i

private lemma measurable_cutoffShift :
    Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / (1 + ‖x‖ ^ 2) -
        ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) x) • x :=
  (((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun x ↦ (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)).measurable).sub
    (measurable_const.indicator
      (isOpen_lt continuous_norm continuous_const).measurableSet)).smul measurable_id

/-- For any Lévy measure `ν`, the drift difference between smooth truncation `1 / (1 + ‖x‖^2)`
and indicator truncation `{‖x‖ < 1}` is `ν`-integrable. -/
theorem integrable_cutoff_shift {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsLevyMeasure ν) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / (1 + ‖x‖ ^ 2) -
        ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) x) • x) ν := by
  refine hν.integrable_min_one_norm_sq.mono' measurable_cutoffShift.aestronglyMeasurable ?_
  filter_upwards with x; rw [norm_smul]
  by_cases hx : ‖x‖ < 1
  · rw [Set.indicator_of_mem (show x ∈ {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1} from hx),
      min_eq_right (by nlinarith [norm_nonneg x])]
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [show 1 / (1 + ‖x‖ ^ 2) - 1 = -(‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)) by field_simp [hpos.ne']; ring,
      norm_neg, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖x‖])) hx.le
      (norm_nonneg x) (sq_nonneg _)).trans_eq (mul_one _)
  · have hx1 : 1 ≤ ‖x‖ := not_lt.mp hx
    rw [Set.indicator_of_notMem (show x ∉ {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1} from hx),
      sub_zero, Real.norm_of_nonneg (by positivity), min_eq_left (by nlinarith),
      one_div, inv_mul_eq_div, div_le_one (by positivity)]
    nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Construct a `ProbabilityTheory.LevyTriplet` from a `{‖x‖ < 1}` indicator-cutoff drift `b`,
positive-semidefinite covariance `Q`, and Lévy measure `ν`. -/
def levyTripletOfCutoff (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : IsLevyMeasure ν) :
    LevyTriplet n where
  drift := b + ∫ x, (1 / (1 + ‖x‖ ^ 2) -
    ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) x) • x ∂ν
  cov := Q; cov_posSemidef := hQ; levyMeasure := ν; isLevyMeasure := hν

@[simp, grind =]
theorem levyTripletOfCutoff_drift (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : IsLevyMeasure ν) :
    (levyTripletOfCutoff b Q hQ ν hν).drift = b + ∫ x, (1 / (1 + ‖x‖ ^ 2) -
      ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) x) • x ∂ν := by
  rfl

@[simp, grind =]
theorem levyTripletOfCutoff_cov (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosSemidef) (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : IsLevyMeasure ν) :
    (levyTripletOfCutoff b Q hQ ν hν).cov = Q := by rfl

@[simp, grind =]
theorem levyTripletOfCutoff_levyMeasure (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : IsLevyMeasure ν) :
    (levyTripletOfCutoff b Q hQ ν hν).levyMeasure = ν := by rfl

/-- Recover the `{‖x‖ < 1}` indicator-cutoff drift from a smooth-truncation `LevyTriplet`. -/
def cutoffDriftOfLevyTriplet (τ : LevyTriplet n) : EuclideanSpace ℝ (Fin n) :=
  τ.drift - ∫ x, (1 / (1 + ‖x‖ ^ 2) -
    ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) x) • x ∂τ.levyMeasure

theorem cutoffDriftOfLevyTriplet_def (τ : LevyTriplet n) :
    cutoffDriftOfLevyTriplet τ = τ.drift - ∫ x, (1 / (1 + ‖x‖ ^ 2) -
      ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < 1}).indicator (fun _ ↦ (1 : ℝ)) x) • x
        ∂τ.levyMeasure := by rfl

@[simp]
theorem cutoffDriftOfLevyTriplet_levyTripletOfCutoff (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : IsLevyMeasure ν) :
    cutoffDriftOfLevyTriplet (levyTripletOfCutoff b Q hQ ν hν) = b := by
  simp [cutoffDriftOfLevyTriplet_def]

@[simp]
theorem levyTripletOfCutoff_cutoffDriftOfLevyTriplet (τ : LevyTriplet n) :
    levyTripletOfCutoff (cutoffDriftOfLevyTriplet τ) τ.cov τ.cov_posSemidef
      τ.levyMeasure τ.isLevyMeasure = τ := by
  ext1 <;> simp [cutoffDriftOfLevyTriplet_def]

end MomentLevyMeasures

/-! ### 2. Exact generator moment sequence and three-regime characterization -/

section GeneratorMomentSequences

variable {n : ℕ}

/-- Constant-coefficient differential operator coefficient sequence for a Gaussian generator
$\sum_i b_i \partial_i + \frac{1}{2} \sum_{i,j} Q_{i,j} \partial_i \partial_j$. -/
def gaussianDiffSeq (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n →₀ ℕ) : ℝ :=
  (∑ i : Fin n, if α = Finsupp.single i 1 then b i else 0) +
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      if α = Finsupp.single i 1 + Finsupp.single j 1 then Q i j else 0

theorem gaussianDiffSeq_def (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    gaussianDiffSeq b Q = fun α ↦
      (∑ i : Fin n, if α = Finsupp.single i 1 then b i else 0) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          if α = Finsupp.single i 1 + Finsupp.single j 1 then Q i j else 0 := by rfl

/-- Total degree of any nonzero multi-index is positive. -/
theorem finsupp_degree_pos_of_ne_zero {α : Fin n →₀ ℕ} (h : α ≠ 0) :
    0 < (α.sum fun _ m ↦ m) := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra hall; push Not at hall; exact h (Finsupp.ext hall)
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi))

/-- Total degree of `Finsupp.single i 1` is `1`. -/
private lemma finsupp_degree_single_one (i : Fin n) :
    ((Finsupp.single i (1 : ℕ)).sum fun _ m ↦ m) = 1 := by simp

/-- Total degree of `Finsupp.single i 1 + Finsupp.single j 1` is `2`. -/
private lemma finsupp_degree_single_one_add (i j : Fin n) :
    ((Finsupp.single i (1 : ℕ) + Finsupp.single j 1).sum fun _ m ↦ m) = 2 := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp

private lemma single_one_ne_single_add_single (k i j : Fin n) :
    Finsupp.single k (1 : ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
  intro h; have hd := congrArg (fun α : Fin n →₀ ℕ ↦ α.sum fun _ m ↦ m) h
  rw [finsupp_degree_single_one, finsupp_degree_single_one_add] at hd; omega

private lemma single_one_add_single_one_eq_iff (i j a b : Fin n) :
    Finsupp.single i (1 : ℕ) + Finsupp.single j 1 =
        Finsupp.single a 1 + Finsupp.single b 1 ↔
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact add_comm _ _]⟩
  have hval := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same] at hval
  by_cases hij : i = j
  · subst hij; rw [Finsupp.single_eq_same] at hval
    have h1 : ∀ c : Fin n, (Finsupp.single c (1 : ℕ)) i ≤ 1 :=
      fun c ↦ by by_cases hic : i = c <;> simp [hic]
    have hia : i = a := by
      by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hval; have := h1 b; omega
    have hib : i = b := by
      by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hval; have := h1 a; omega
    exact Or.inl ⟨hia, hib⟩
  · rw [Finsupp.single_eq_of_ne hij, add_zero] at hval
    have hor : i = a ∨ i = b := by
      by_contra hne; push Not at hne
      rw [Finsupp.single_eq_of_ne hne.1, Finsupp.single_eq_of_ne hne.2] at hval; omega
    rcases hor with rfl | rfl
    · exact Or.inl ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩
    · exact Or.inr ⟨rfl, Finsupp.single_left_injective one_ne_zero
        (add_left_cancel (h.trans (add_comm _ _)))⟩

/-- Any multi-index of total degree `1` is of the form `Finsupp.single i 1`. -/
theorem exists_single_one_of_degree_one {α : Fin n →₀ ℕ}
    (hα : (α.sum fun _ m ↦ m) = 1) : ∃ i : Fin n, α = Finsupp.single i 1 := by
  have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra h0; push Not at h0; exact hne (Finsupp.ext h0)
  have hsum : ∑ j : Fin n, α j = 1 := by rwa [Finsupp.sum_fintype α _ fun _ ↦ rfl] at hα
  have hle : α i ≤ 1 := (Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq hsum
  have hai : α i = 1 := by omega
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hai]
  · have hpair : α i + α j ≤ 1 := (Finset.add_le_sum (f := fun k ↦ α k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)).trans_eq
      hsum
    rw [Finsupp.single_eq_of_ne hji]; omega

/-- Any multi-index of total degree `2` splits as `Finsupp.single i 1 + Finsupp.single j 1`. -/
theorem exists_add_single_one_of_degree_two {α : Fin n →₀ ℕ}
    (hα : (α.sum fun _ m ↦ m) = 2) :
    ∃ i j : Fin n, α = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra h0; push Not at h0; exact hne (Finsupp.ext h0)
  have hle : Finsupp.single i 1 ≤ α := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp; omega
    · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
  let β := α - Finsupp.single i 1
  have hadd : β + Finsupp.single i 1 = α := tsub_add_cancel_of_le hle
  have hdegβ : (β.sum fun _ m ↦ m) = 1 := by
    have hsum := congrArg (fun γ : Fin n →₀ ℕ ↦ γ.sum fun _ m ↦ m) hadd
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), finsupp_degree_single_one, hα]
      at hsum
    omega
  obtain ⟨j, hj⟩ := exists_single_one_of_degree_one hdegβ
  exact ⟨i, j, by rw [← hadd, hj, add_comm]⟩

@[simp, grind =]
theorem gaussianDiffSeq_zero_index (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    gaussianDiffSeq b Q 0 = 0 := by
  rw [gaussianDiffSeq_def]; dsimp only
  have h1 : ∀ i : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 :=
    fun i h ↦ Finsupp.single_ne_zero.mpr one_ne_zero h.symm
  have h2 : ∀ i j : Fin n, (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 :=
    fun i j h ↦ by
      have hd := congrArg (fun γ : Fin n →₀ ℕ ↦ γ.sum fun _ m ↦ m) h
      rw [finsupp_degree_single_one_add] at hd; simp at hd
  simp [h1, h2]

@[simp, grind =]
theorem gaussianDiffSeq_single_one (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : gaussianDiffSeq b Q (Finsupp.single i 1) = b i := by
  rw [gaussianDiffSeq_def]; dsimp only
  have h1 : (∑ k : Fin n, if Finsupp.single i 1 = Finsupp.single k 1 then b k else 0) = b i := by
    simp only [(Finsupp.single_left_injective one_ne_zero).eq_iff, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ k : Fin n, ∑ l : Fin n,
      if Finsupp.single i 1 = Finsupp.single k 1 + Finsupp.single l 1 then Q k l else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      ite_eq_right_iff.mpr fun h ↦ (single_one_ne_single_add_single i k l h).elim
  rw [h1, h2, mul_zero, add_zero]

theorem gaussianDiffSeq_add_single_one (b : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (i j : Fin n) :
    gaussianDiffSeq b Q (Finsupp.single i 1 + Finsupp.single j 1) =
      Q i j / (multiFactorial (Finsupp.single i 1 + Finsupp.single j 1) : ℝ) := by
  rw [gaussianDiffSeq_def]; dsimp only
  have h1 : (∑ k : Fin n,
      if Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single k 1 then b k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦
      ite_eq_right_iff.mpr fun h ↦ (single_one_ne_single_add_single k i j h.symm).elim
  rw [h1, zero_add]
  by_cases hij : i = j
  · subst hij
    have hcongr : ∀ k l : Fin n,
        (if Finsupp.single i 1 + Finsupp.single i 1 = Finsupp.single k 1 + Finsupp.single l 1
          then Q k l else 0) = if k = i ∧ l = i then Q k l else 0 := fun k l ↦ by
      simp only [single_one_add_single_one_eq_iff]
      split_ifs <;> first | rfl | (exfalso; tauto)
    simp_rw [hcongr, ite_and]
    have hsum : (∑ k : Fin n, ∑ l : Fin n, if k = i then if l = i then Q k l else 0 else 0) =
        Q i i := by simp [Finset.sum_ite_eq']
    have hfac : multiFactorial (Finsupp.single i (1 : ℕ) + Finsupp.single i 1) = 2 := by
      rw [← Finsupp.single_add, multiFactorial_single]; norm_num
    rw [hsum, hfac]; ring
  · have hsplit : ∀ k l : Fin n,
        (if Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single k 1 + Finsupp.single l 1
          then Q k l else 0) =
        (if i = k ∧ j = l then Q k l else 0) + (if i = l ∧ j = k then Q k l else 0) := by
      intro k l; simp only [single_one_add_single_one_eq_iff]
      split_ifs <;> first
        | exact (add_zero _).symm
        | exact (zero_add _).symm
        | (exfalso; tauto)
        | (exfalso; exact hij ((‹i = k ∧ j = l›).1.trans (‹i = l ∧ j = k›).2.symm))
    have hsum : (∑ k : Fin n, ∑ l : Fin n,
        if Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single k 1 + Finsupp.single l 1
          then Q k l else 0) = Q i j + Q j i := by
      simp_rw [hsplit, Finset.sum_add_distrib, ite_and]
      congr 1
      · simp [Finset.sum_ite_eq]
      · rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
    have hji : Q j i = Q i j := (hQ.apply j i).symm
    have hdisj : Disjoint (Finsupp.single i (1 : ℕ)).support (Finsupp.single j (1 : ℕ)).support :=
      by rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
         exact Finset.disjoint_singleton.mpr hij
    have hfac : multiFactorial (Finsupp.single i (1 : ℕ) + Finsupp.single j 1) = 1 := by
      rw [multiFactorial_add_of_disjoint hdisj, multiFactorial_single, multiFactorial_single]
      norm_num
    rw [hsum, hji, hfac]; norm_num; ring

theorem gaussianDiffSeq_eq_zero_of_three_le (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {α : Fin n →₀ ℕ} (hα : 3 ≤ (α.sum fun _ m ↦ m)) :
    gaussianDiffSeq b Q α = 0 := by
  rw [gaussianDiffSeq_def]; dsimp only
  have h1 : (∑ i : Fin n, if α = Finsupp.single i 1 then b i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      have hd := congrArg (fun γ : Fin n →₀ ℕ ↦ γ.sum fun _ m ↦ m) h
      rw [finsupp_degree_single_one] at hd; omega
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      if α = Finsupp.single i 1 + Finsupp.single j 1 then Q i j else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      have hd := congrArg (fun γ : Fin n →₀ ℕ ↦ γ.sum fun _ m ↦ m) h
      rw [finsupp_degree_single_one_add] at hd; omega
  rw [h1, h2, mul_zero, add_zero]

/-- Constant-coefficient differential operator coefficient sequence for the jump part of a
Lévy measure `ν` with `{‖x‖ < 1}` indicator truncation. -/
def jumpDiffSeq (ν : Measure (EuclideanSpace ℝ (Fin n))) (α : Fin n →₀ ℕ) : ℝ :=
  if (α.sum fun _ m ↦ m) = 0 then 0
  else if (α.sum fun _ m ↦ m) = 1 then
    ∑ i : Fin n, if α = Finsupp.single i 1 then
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν else 0
  else (∫ x, euclidMonomialEval α x ∂ν) / (multiFactorial α : ℝ)

theorem jumpDiffSeq_def (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    jumpDiffSeq ν = fun α ↦
      if (α.sum fun _ m ↦ m) = 0 then 0
      else if (α.sum fun _ m ↦ m) = 1 then
        ∑ i : Fin n, if α = Finsupp.single i 1 then
          ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν else 0
      else (∫ x, euclidMonomialEval α x ∂ν) / (multiFactorial α : ℝ) := by rfl

@[simp, grind =]
theorem jumpDiffSeq_zero_index (ν : Measure (EuclideanSpace ℝ (Fin n))) : jumpDiffSeq ν 0 = 0 := by
  simp [jumpDiffSeq_def]

@[simp, grind =]
theorem jumpDiffSeq_single_one (ν : Measure (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    jumpDiffSeq ν (Finsupp.single i 1) =
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν := by
  rw [jumpDiffSeq_def]; dsimp only
  simp only [finsupp_degree_single_one, Nat.one_ne_zero, ↓reduceIte,
    (Finsupp.single_left_injective one_ne_zero).eq_iff, Finset.sum_ite_eq, Finset.mem_univ]

theorem jumpDiffSeq_of_two_le (ν : Measure (EuclideanSpace ℝ (Fin n))) {α : Fin n →₀ ℕ}
    (hα : 2 ≤ (α.sum fun _ m ↦ m)) :
    jumpDiffSeq ν α = (∫ x, euclidMonomialEval α x ∂ν) / (multiFactorial α : ℝ) := by
  rw [jumpDiffSeq_def]; dsimp only; split_ifs <;> first | rfl | omega

/-- Operator-level coefficient sequence $d_\alpha = a_\alpha / \alpha!$ of a Lévy generator with
`{‖x‖ < 1}` indicator-cutoff drift `b`, covariance `Q`, and jump measure `ν`. -/
def levyGeneratorOpSeq (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) : (Fin n →₀ ℕ) → ℝ :=
  gaussianDiffSeq b Q + jumpDiffSeq ν

theorem levyGeneratorOpSeq_def (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    levyGeneratorOpSeq b Q ν = gaussianDiffSeq b Q + jumpDiffSeq ν := by rfl

@[simp, grind =]
theorem levyGeneratorOpSeq_zero_index (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    levyGeneratorOpSeq b Q ν 0 = 0 := by simp [levyGeneratorOpSeq_def]

@[simp, grind =]
theorem levyGeneratorOpSeq_single_one (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    levyGeneratorOpSeq b Q ν (Finsupp.single i 1) =
      b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν := by
  simp [levyGeneratorOpSeq_def]

theorem levyGeneratorOpSeq_add_single_one (b : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) :
    levyGeneratorOpSeq b Q ν (Finsupp.single i 1 + Finsupp.single j 1) =
      (Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) /
        (multiFactorial (Finsupp.single i 1 + Finsupp.single j 1) : ℝ) := by
  rw [levyGeneratorOpSeq_def, Pi.add_apply, gaussianDiffSeq_add_single_one b hQ i j,
    jumpDiffSeq_of_two_le ν (by rw [finsupp_degree_single_one_add]), add_div]

theorem levyGeneratorOpSeq_of_three_le (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) {α : Fin n →₀ ℕ}
    (hα : 3 ≤ (α.sum fun _ m ↦ m)) :
    levyGeneratorOpSeq b Q ν α = (∫ x, euclidMonomialEval α x ∂ν) / (multiFactorial α : ℝ) := by
  rw [levyGeneratorOpSeq_def, Pi.add_apply, gaussianDiffSeq_eq_zero_of_three_le b Q hα,
    jumpDiffSeq_of_two_le ν (by omega), zero_add]

theorem constDiffOp_levyGeneratorOpSeq_mem_constDiffLieAlgSet (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    constDiffOp (levyGeneratorOpSeq b Q ν) ∈ constDiffLieAlgSet n :=
  mem_constDiffLieAlgSet_iff.mpr
    ⟨levyGeneratorOpSeq b Q ν, levyGeneratorOpSeq_zero_index b Q ν, rfl⟩

/-- Moment sequence $(a_\alpha)_{\alpha \in \mathbb{N}_0^n}$ appearing in
$\sum_{\alpha \ne 0} \frac{a_\alpha}{\alpha!} \partial^\alpha$ for a Lévy triplet `(b, Q, ν)`. -/
def levyGeneratorSeq (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (α : Fin n →₀ ℕ) : ℝ :=
  (multiFactorial α : ℝ) * levyGeneratorOpSeq b Q ν α

theorem levyGeneratorSeq_def (b : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    levyGeneratorSeq b Q ν = fun α ↦ (multiFactorial α : ℝ) * levyGeneratorOpSeq b Q ν α := by
  rfl

@[simp, grind =]
theorem levyGeneratorSeq_zero_index (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    levyGeneratorSeq b Q ν 0 = 0 := by simp [levyGeneratorSeq_def]

@[simp, grind =]
theorem levyGeneratorSeq_single_one (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    levyGeneratorSeq b Q ν (Finsupp.single i 1) =
      b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν := by
  simp [levyGeneratorSeq_def]

theorem levyGeneratorSeq_add_single_one (b : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (i j : Fin n) :
    levyGeneratorSeq b Q ν (Finsupp.single i 1 + Finsupp.single j 1) =
      Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν := by
  have hfac : (multiFactorial (Finsupp.single i (1 : ℕ) + Finsupp.single j 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _)
  rw [levyGeneratorSeq_def]; dsimp only
  rw [levyGeneratorOpSeq_add_single_one b hQ ν i j, mul_div_cancel₀ _ hfac]

theorem levyGeneratorSeq_of_three_le (b : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) {α : Fin n →₀ ℕ}
    (hα : 3 ≤ (α.sum fun _ m ↦ m)) :
    levyGeneratorSeq b Q ν α = ∫ x, euclidMonomialEval α x ∂ν := by
  have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _)
  rw [levyGeneratorSeq_def]; dsimp only
  rw [levyGeneratorOpSeq_of_three_le b Q ν hα, mul_div_cancel₀ _ hfac]

/-- Three-regime equivalence: for any symmetric matrix `Q`, a sequence `a` satisfies
$a_\alpha / \alpha! = d_{\text{Gauss}}(b, Q)_\alpha + d_{\text{Jump}}(\nu)_\alpha$ for all
$\alpha \ne 0$ if and only if $a$ satisfies the three explicit moment identities of Theorem 6.6(ii)
for $|\alpha| = 1$, $|\alpha| = 2$, and $|\alpha| \ge 3$. -/
theorem div_multiFactorial_eq_levyGeneratorOpSeq_iff (a : (Fin n →₀ ℕ) → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    (∀ α : Fin n →₀ ℕ, α ≠ 0 → a α / (multiFactorial α : ℝ) = levyGeneratorOpSeq b Q ν α) ↔
      (∀ i : Fin n, a (Finsupp.single i 1) =
          b i + ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 ≤ ‖x‖}, x i ∂ν) ∧
        (∀ i j : Fin n, a (Finsupp.single i 1 + Finsupp.single j 1) =
          Q i j + ∫ x, euclidMonomialEval (Finsupp.single i 1 + Finsupp.single j 1) x ∂ν) ∧
        (∀ α : Fin n →₀ ℕ, 3 ≤ (α.sum fun _ m ↦ m) → a α = ∫ x, euclidMonomialEval α x ∂ν) := by
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i j ↦ ?_, fun α hα ↦ ?_⟩, fun ⟨h1, h2, h3⟩ α hα ↦ ?_⟩
  · simpa [levyGeneratorOpSeq_single_one] using
      h (Finsupp.single i 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
  · have hne : Finsupp.single i (1 : ℕ) + Finsupp.single j 1 ≠ 0 := fun hc ↦ by
      have hd := congrArg (fun γ : Fin n →₀ ℕ ↦ γ.sum fun _ m ↦ m) hc
      rw [finsupp_degree_single_one_add] at hd; simp at hd
    have hfac : (multiFactorial (Finsupp.single i (1 : ℕ) + Finsupp.single j 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _)
    have hij := h (Finsupp.single i 1 + Finsupp.single j 1) hne
    rw [levyGeneratorOpSeq_add_single_one b hQ ν i j, div_eq_div_iff hfac hfac] at hij
    exact mul_right_cancel₀ hfac hij
  · have ha := h α (fun hc ↦ by rw [hc] at hα; simp at hα)
    have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero _)
    rw [levyGeneratorOpSeq_of_three_le b Q ν hα, div_eq_div_iff hfac hfac] at ha
    exact mul_right_cancel₀ hfac ha
  · have hpos := finsupp_degree_pos_of_ne_zero hα
    by_cases hd1 : (α.sum fun _ m ↦ m) = 1
    · obtain ⟨i, rfl⟩ := exists_single_one_of_degree_one hd1; simp [h1 i]
    · by_cases hd2 : (α.sum fun _ m ↦ m) = 2
      · obtain ⟨i, j, rfl⟩ := exists_add_single_one_of_degree_two hd2
        rw [levyGeneratorOpSeq_add_single_one b hQ ν i j, h2 i j]
      · have hd3 : 3 ≤ (α.sum fun _ m ↦ m) := by omega
        rw [levyGeneratorOpSeq_of_three_le b Q ν hd3, h3 α hd3]

end GeneratorMomentSequences

/-! ### 3. Multivariate Gaussian moment representation -/

section GaussianMomentRepresentations

variable {n : ℕ}

/-- Single-term constant-coefficient operator `constDiffOp (Pi.single α c)` equals
`c • MvPolynomial.multiPDeriv α`. -/
theorem constDiffOp_single (α : Fin n →₀ ℕ) (c : ℝ) :
    constDiffOp (Pi.single α c) = c • MvPolynomial.multiPDeriv (R := ℝ) α := by
  refine LinearMap.ext fun p ↦ ?_
  let f : (Fin n →₀ ℕ) → ℝ := Pi.single α c
  let g : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ := Pi.single α (MvPolynomial.C c)
  have h1 : (fun β : Fin n →₀ ℕ ↦ MvPolynomial.C (f β)) = g := by
    ext β; by_cases hβ : β = α <;> simp [f, g, hβ]
  rw [constDiffOp_def, show (fun β : Fin n →₀ ℕ ↦ MvPolynomial.C ((Pi.single α c :
      (Fin n →₀ ℕ) → ℝ) β)) = g from h1, diffSeriesOp_single_apply, LinearMap.smul_apply,
    smul_eq_C_mul]

private lemma eval_zero_constDiffOp (q : (Fin n →₀ ℕ) → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval (0 : Fin n → ℝ) (constDiffOp q p) =
      rieszFunctional (fun α ↦ (multiFactorial α : ℝ) * q α) p := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
  | monomial α c =>
      rw [constDiffOp_def, diffSeriesOp_monomial, rieszFunctional_monomial]
      simp only [map_sum, map_mul, MvPolynomial.eval_C]
      refine (Finset.sum_eq_single α (fun β hβ hβα ↦ ?_)
        (fun hα ↦ (hα (Finset.mem_Iic.mpr le_rfl)).elim)).trans ?_
      · have hsub0 : α - β ≠ 0 := fun hc ↦
          hβα (le_antisymm (Finset.mem_Iic.mp hβ) (tsub_eq_zero_iff_le.mp hc))
        obtain ⟨i, hi⟩ : ∃ i, (α - β) i ≠ 0 := by
          by_contra hall; push Not at hall; exact hsub0 (Finsupp.ext hall)
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finset.prod_eq_zero (Finset.mem_univ i)
            (by simp [Finsupp.coe_tsub, zero_pow (by simpa [Finsupp.coe_tsub] using hi)]),
          mul_zero, mul_zero]
      · simp only [tsub_self, MvPolynomial.eval_monomial, Pi.zero_apply, Finsupp.prod_zero_index,
          mul_one, Finsupp.multiChoose_self, one_mul]; ring

private lemma multiConvPow_support_subset {f : (Fin n →₀ ℕ) → ℝ} {t : Finset (Fin n)}
    (hf : ∀ γ, f γ ≠ 0 → γ.support ⊆ t) :
    ∀ (m : ℕ) (γ : Fin n →₀ ℕ), multiConvPow f m γ ≠ 0 → γ.support ⊆ t
  | 0, γ, hγ => by
      rw [multiConvPow_zero] at hγ
      have h0 : γ = 0 := by by_contra hne; exact hγ (Pi.single_eq_of_ne hne _)
      simp [h0]
  | m + 1, γ, hγ => by
      rw [multiConvPow_succ, multiConv_apply] at hγ
      obtain ⟨α, hα, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
      rw [(add_tsub_cancel_of_le (Finset.mem_Iic.mp hα)).symm]
      exact Finsupp.support_add.trans (Finset.union_subset
        (multiConvPow_support_subset hf m α (left_ne_zero_of_mul hterm))
        (hf (γ - α) (right_ne_zero_of_mul hterm)))

private lemma expConstSeq_support_subset {f : (Fin n →₀ ℕ) → ℝ} {t : Finset (Fin n)}
    (hf : ∀ γ, f γ ≠ 0 → γ.support ⊆ t) {γ : Fin n →₀ ℕ}
    (hγ : expConstSeq f γ ≠ 0) : γ.support ⊆ t := by
  rw [expConstSeq_def] at hγ
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  exact multiConvPow_support_subset hf m γ (right_ne_zero_of_mul hm)

private lemma expConstSeq_finset_sum_single (s : Finset (Fin n))
    (f : Fin n → (Fin n →₀ ℕ) → ℝ) (hf0 : ∀ i, f i 0 = 0)
    (hfsupp : ∀ i γ, f i γ ≠ 0 → γ.support ⊆ {i}) :
    ∀ {α : Fin n →₀ ℕ}, α.support ⊆ s →
      expConstSeq (∑ i ∈ s, f i) α = ∏ i ∈ s, expConstSeq (f i) (Finsupp.single i (α i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro α hα; simp [Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hα)]
  | insert i s his ih =>
      intro α hα
      have hsum0 : (∑ j ∈ s, f j) 0 = 0 := by simp [Finset.sum_apply, hf0]
      have hsub_supp : ∀ γ, (∑ j ∈ s, f j) γ ≠ 0 → γ.support ⊆ s := fun γ hγ ↦ by
        simp only [Finset.sum_apply] at hγ
        obtain ⟨j, hj, hfj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
        exact (hfsupp j γ hfj).trans (Finset.singleton_subset_iff.mpr hj)
      rw [Finset.sum_insert his, expConstSeq_add (hf0 i) hsum0, multiConv_apply,
        Finset.prod_insert his]
      let β₀ := Finsupp.single i (α i)
      refine (Finset.sum_eq_single β₀ (fun β hβ hne ↦ ?_)
        (fun hc ↦ (hc (Finset.mem_Iic.mpr (Finsupp.single_le_iff.mpr le_rfl))).elim)).trans ?_
      · by_cases h1 : expConstSeq (f i) β = 0
        · rw [h1, zero_mul]
        · by_cases h2 : expConstSeq (∑ j ∈ s, f j) (α - β) = 0
          · rw [h2, mul_zero]
          · have hβ_eq : β = β₀ := by
              ext j; by_cases hji : j = i
              · subst hji
                have hnot : j ∉ (α - β).support :=
                  fun hc ↦ his (expConstSeq_support_subset hsub_supp h2 hc)
                rw [Finsupp.notMem_support_iff, Finsupp.coe_tsub, Pi.sub_apply,
                  tsub_eq_zero_iff_le] at hnot
                simp [β₀, le_antisymm (Finset.mem_Iic.mp hβ j) hnot]
              · have hnot : j ∉ β.support := fun hc ↦
                  hji (Finset.mem_singleton.mp (expConstSeq_support_subset (hfsupp i) h1 hc))
                rw [Finsupp.notMem_support_iff.mp hnot]
                simp [β₀, Finsupp.single_eq_of_ne hji]
            exact (hne hβ_eq).elim
      · have hα_sub : (α - β₀).support ⊆ s := fun j hj ↦ by
          rcases Finset.mem_insert.mp (hα (Finsupp.support_tsub hj)) with rfl | hjs
          · simp [β₀] at hj
          · exact hjs
        rw [ih hα_sub]; congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun hc ↦ his (hc ▸ hj)
        rw [show (α - β₀) j = α j by
          rw [Finsupp.coe_tsub, Pi.sub_apply, show β₀ j = 0 from Finsupp.single_eq_of_ne hji,
            tsub_zero]]

private lemma multiPDeriv_single_pow (i : Fin n) (m k : ℕ) :
    (MvPolynomial.multiPDeriv (R := ℝ) (Finsupp.single i m)) ^ k =
      MvPolynomial.multiPDeriv (R := ℝ) (Finsupp.single i (m * k)) := by
  induction k with
  | zero =>
      refine LinearMap.ext fun p ↦ ?_
      simp [MvPolynomial.multiPDeriv_zero]
  | succ k ih =>
      rw [pow_succ, ih, Module.End.mul_eq_comp, MvPolynomial.multiPDeriv_comp,
        ← Finsupp.single_add, ← Nat.mul_succ]

private lemma multiConvPow_single_one (i : Fin n) (c : ℝ) (k : ℕ) :
    multiConvPow (Pi.single (Finsupp.single i (1 : ℕ)) c) k =
      Pi.single (Finsupp.single i k) (c ^ k) := by
  apply constDiffOp_injective
  rw [← constDiffOp_pow, constDiffOp_single, constDiffOp_single, smul_pow,
    multiPDeriv_single_pow, one_mul]

private lemma multiConvPow_single_two (i : Fin n) (c : ℝ) (k : ℕ) :
    multiConvPow (Pi.single (Finsupp.single i (2 : ℕ)) c) k =
      Pi.single (Finsupp.single i (2 * k)) (c ^ k) := by
  apply constDiffOp_injective
  rw [← constDiffOp_pow, constDiffOp_single, constDiffOp_single, smul_pow,
    multiPDeriv_single_pow]

/-- The Dirac measure at `m` is the constant-coefficient representing measure of
$\exp(\sum_i m_i \partial_i)$. -/
theorem isKMomentRepresentingMeasure_dirac (m : EuclideanSpace ℝ (Fin n)) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq (gaussianDiffSeq m 0) α)
      (Measure.dirac m) := by
  have hd_eq : gaussianDiffSeq m (0 : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i : Fin n, Pi.single (Finsupp.single i 1) (m i) := by
    ext α; rw [gaussianDiffSeq_def]; dsimp only
    simp only [Matrix.zero_apply, ite_self, Finset.sum_const_zero, mul_zero, add_zero,
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : α = Finsupp.single i 1 <;> simp [h]
  rw [isKMomentRepresentingMeasure_iff]; refine ⟨subset_univ _, fun α ↦ ?_⟩
  rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ]
  refine ⟨integrable_dirac (by simp), ?_⟩; rw [integral_dirac, hd_eq]
  have hexp := expConstSeq_finset_sum_single (Finset.univ : Finset (Fin n))
    (fun i ↦ Pi.single (Finsupp.single i (1 : ℕ)) (m i))
    (fun i ↦ Pi.single_eq_of_ne (Finsupp.single_ne_zero.mpr one_ne_zero).symm _)
    (fun i γ hγ ↦ by
      have hEq : γ = Finsupp.single i 1 := by by_contra hne; exact hγ (Pi.single_eq_of_ne hne _)
      rw [hEq]; exact Finsupp.support_single_subset)
    (Finset.subset_univ α.support)
  rw [hexp, multiFactorial_eq_prod, Nat.cast_prod, ← Finset.prod_mul_distrib,
    euclidMonomialEval_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [expConstSeq_def]; dsimp only; simp only [multiConvPow_single_one, Finsupp.sum_single_index]
  rw [Finset.sum_eq_single (α i)]
  · have hfac : ((α i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Pi.single_eq_same]; field_simp [hfac]
  · intro k _ hki
    rw [Pi.single_eq_of_ne fun h ↦ hki (Finsupp.single_injective i h).symm, mul_zero]
  · intro hi; exact (hi (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private lemma integrable_pow_gaussianReal_zero_one (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  have hint : Integrable (fun x : ℝ ↦ (k.factorial : ℝ) * (Real.exp (1 * x) + Real.exp (-1 * x)))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1))).const_mul _
  refine hint.mono' (continuous_pow k).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hle : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
    Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have hexp_le : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos (-1 * x)]
    · rw [abs_of_nonpos hx, neg_one_mul]; linarith [Real.exp_pos (1 * x)]
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Real.norm_eq_abs, abs_pow,
    show |x| ^ k = (k.factorial : ℝ) * (|x| ^ k / (k.factorial : ℝ)) by field_simp [hfac.ne']]
  exact mul_le_mul_of_nonneg_left (hle.trans hexp_le) hfac.le

private lemma factorial_two_mul_eq (j : ℕ) :
    (2 * j).factorial = 2 ^ j * j.factorial * (2 * j - 1).doubleFactorial := by
  cases j with
  | zero => simp
  | succ r =>
      have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      have h2 := Nat.factorial_eq_mul_doubleFactorial (2 * r + 1)
      have h3 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [h1, ← h3, h2, h3, Nat.doubleFactorial_two_mul (r + 1)]

private lemma integral_pow_gaussianReal_zero_one_two_mul (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j) ∂(gaussianReal 0 1) =
      ((2 * j).factorial : ℝ) * ((j.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ j) := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal 0 1 j
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal, sub_zero,
    NNReal.coe_one, one_pow, one_mul] at h
  rw [h, factorial_two_mul_eq j, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [h2, hf]; rw [← mul_pow]; norm_num

private lemma integral_pow_gaussianReal_zero_one_two_mul_add_one (j : ℕ) :
    ∫ x : ℝ, x ^ (2 * j + 1) ∂(gaussianReal 0 1) = 0 := by
  simpa only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] using TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 j

/-- The standard multivariate normal distribution `stdGaussian (EuclideanSpace ℝ (Fin n))`
represents $\exp(\frac{1}{2} \Delta)$. -/
theorem isKMomentRepresentingMeasure_stdGaussian (n : ℕ) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) *
        expConstSeq (gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) 1) α)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hd_eq : gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i : Fin n, Pi.single (Finsupp.single i 2) (1 / 2 : ℝ) := by
    ext α; rw [gaussianDiffSeq_def]; dsimp only
    simp only [PiLp.zero_apply, ite_self, Finset.sum_const_zero, zero_add, Finset.mul_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
    simp only [Matrix.one_apply_eq, ← Finsupp.single_add]
    by_cases h : α = Finsupp.single i 2 <;> simp [h]
  let μpi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmap : stdGaussian (EuclideanSpace ℝ (Fin n)) = μpi.map (WithLp.toLp 2) :=
    ProbabilityTheory.map_pi_eq_stdGaussian.symm
  have hmeas : AEMeasurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) μpi :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.aemeasurable
  rw [isKMomentRepresentingMeasure_iff]; refine ⟨subset_univ _, fun α ↦ ?_⟩
  rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ, hmap]
  have hint_pi : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, x i ^ α i) μpi :=
    Integrable.fintype_prod fun i ↦ integrable_pow_gaussianReal_zero_one (α i)
  refine ⟨(integrable_map_measure (continuous_euclidMonomialEval α).aestronglyMeasurable
    hmeas).mpr (by simpa [Function.comp_def, euclidMonomialEval_apply] using hint_pi), ?_⟩
  rw [integral_map hmeas (continuous_euclidMonomialEval α).aestronglyMeasurable]
  simp_rw [euclidMonomialEval_apply]
  change (multiFactorial α : ℝ) * expConstSeq (gaussianDiffSeq 0 1) α =
    ∫ x : Fin n → ℝ, ∏ i : Fin n, x i ^ α i ∂μpi
  rw [integral_fintype_prod_eq_prod (fun i t ↦ t ^ α i), hd_eq]
  have hexp := expConstSeq_finset_sum_single (Finset.univ : Finset (Fin n))
    (fun i ↦ Pi.single (Finsupp.single i (2 : ℕ)) (1 / 2 : ℝ))
    (fun i ↦ Pi.single_eq_of_ne (Finsupp.single_ne_zero.mpr (by norm_num)).symm _)
    (fun i γ hγ ↦ by
      have hEq : γ = Finsupp.single i 2 := by by_contra hne; exact hγ (Pi.single_eq_of_ne hne _)
      rw [hEq]; exact Finsupp.support_single_subset)
    (Finset.subset_univ α.support)
  rw [hexp, multiFactorial_eq_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [expConstSeq_def]; dsimp only; simp only [multiConvPow_single_two, Finsupp.sum_single_index]
  rcases Nat.even_or_odd (α i) with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hai : α i = 2 * j := by omega
    rw [hai, integral_pow_gaussianReal_zero_one_two_mul j]; congr 1
    rw [Finset.sum_eq_single j]
    · simp [one_div]
    · intro k _ hkj
      rw [Pi.single_eq_of_ne fun h ↦ by have := Finsupp.single_injective i h; omega, mul_zero]
    · intro hjmem; exact (hjmem (Finset.mem_range.mpr (by omega))).elim
  · rw [hj, integral_pow_gaussianReal_zero_one_two_mul_add_one j]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
    rw [Pi.single_eq_of_ne fun h ↦ by have := Finsupp.single_injective i h; omega, mul_zero]

private lemma constDiffOp_gaussianZero_comp_aeval_sqrt {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (p : MvPolynomial (Fin n) ℝ) :
    constDiffOp (gaussianDiffSeq 0 (1 : Matrix (Fin n) (Fin n) ℝ))
        (MvPolynomial.aeval (fun i : Fin n ↦
          ∑ j : Fin n, MvPolynomial.C (CFC.sqrt Q i j) * MvPolynomial.X j) p) =
      MvPolynomial.aeval (fun i : Fin n ↦
          ∑ j : Fin n, MvPolynomial.C (CFC.sqrt Q i j) * MvPolynomial.X j)
        (constDiffOp (gaussianDiffSeq 0 Q) p) := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Q
  let g : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ ∑ j : Fin n, MvPolynomial.C (R i j) * MvPolynomial.X j
  let Φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := MvPolynomial.aeval g
  have hsum_op : ∀ (s : Finset (Fin n)) (F : Fin n → (Fin n →₀ ℕ) → ℝ),
      constDiffOp (∑ i ∈ s, F i) = ∑ i ∈ s, constDiffOp (F i) := fun s F ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, constDiffOp_add, ih]
  have hconstDiff_quad : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (q : MvPolynomial (Fin n) ℝ),
      constDiffOp (gaussianDiffSeq 0 M) q =
        (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (M i j) * MvPolynomial.pderiv i (MvPolynomial.pderiv j q) := fun M q ↦ by
    have hseq : gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) M = ∑ i : Fin n, ∑ j : Fin n,
        Pi.single (Finsupp.single i 1 + Finsupp.single j 1) ((1 / 2 : ℝ) * M i j) := by
      ext α; rw [gaussianDiffSeq_def]; dsimp only
      simp only [PiLp.zero_apply, ite_self, Finset.sum_const_zero, zero_add, Finset.mul_sum,
        Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : α = Finsupp.single i 1 + Finsupp.single j 1 <;> simp [h]
    rw [hseq, hsum_op]; simp_rw [hsum_op, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [constDiffOp_single, LinearMap.smul_apply, MvPolynomial.multiPDeriv_add,
      MvPolynomial.multiPDeriv_single_one, MvPolynomial.multiPDeriv_single_one]
    simp only [smul_eq_C_mul, map_mul, ← mul_assoc]
  have hpderiv_g : ∀ i k : Fin n, MvPolynomial.pderiv k (g i) = MvPolynomial.C (R i k) := by
    intro i k
    simp only [g, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul,
      MvPolynomial.pderiv_X]
    exact (Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)).trans (by simp)
  have hpderiv_Φ : ∀ (k : Fin n) (q : MvPolynomial (Fin n) ℝ),
      MvPolynomial.pderiv k (Φ q) =
        ∑ i : Fin n, MvPolynomial.C (R i k) * Φ (MvPolynomial.pderiv i q) := fun k q ↦ by
    change MvPolynomial.pderiv k (MvPolynomial.aeval g q) = _; rw [MvPolynomial.pderiv_aeval]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpderiv_g i k, mul_comm]
  rw [hconstDiff_quad 1 (Φ p), hconstDiff_quad Q p]
  have hdiag : (∑ k : Fin n, ∑ l : Fin n, MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℝ) k l) *
      MvPolynomial.pderiv k (MvPolynomial.pderiv l (Φ p))) =
      ∑ k : Fin n, MvPolynomial.pderiv k (MvPolynomial.pderiv k (Φ p)) :=
    Finset.sum_congr rfl fun k _ ↦ (Finset.sum_eq_single k
      (fun l _ hlk ↦ by simp [Matrix.one_apply_ne hlk.symm])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)).trans (by simp)
  have hexpand : ∀ k : Fin n, MvPolynomial.pderiv k (MvPolynomial.pderiv k (Φ p)) =
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (R i k * R j k) * Φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
    intro k; rw [hpderiv_Φ k p, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      hpderiv_Φ k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
  rw [hdiag]; simp_rw [hexpand]; rw [Finset.sum_comm]
  have hswap : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
      MvPolynomial.C (R i k * R j k) * Φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))) =
      ∑ i : Fin n, ∑ j : Fin n,
        MvPolynomial.C (Q i j) * Φ (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hRR : (∑ k : Fin n, R i k * R j k) = Q i j := by
      simpa [R, Matrix.mul_apply, Matrix.transpose_apply] using
        congrFun (congrFun hQ.sqrt_mul_transpose_sqrt i) j
    rw [← Finset.sum_mul, ← map_sum, hRR, MvPolynomial.pderiv_comm j i]
  rw [hswap, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

private lemma polyExp_gaussianZero_comp_aeval_sqrt {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (p : MvPolynomial (Fin n) ℝ) :
    polyExp (constDiffOp (gaussianDiffSeq 0 (1 : Matrix (Fin n) (Fin n) ℝ)))
        (constDiffOp_mem_polyExpGenSet _)
        (MvPolynomial.aeval (fun i : Fin n ↦
          ∑ j : Fin n, MvPolynomial.C (CFC.sqrt Q i j) * MvPolynomial.X j) p) =
      MvPolynomial.aeval (fun i : Fin n ↦
          ∑ j : Fin n, MvPolynomial.C (CFC.sqrt Q i j) * MvPolynomial.X j)
        (polyExp (constDiffOp (gaussianDiffSeq 0 Q)) (constDiffOp_mem_polyExpGenSet _) p) := by
  let Φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := MvPolynomial.aeval
    fun i ↦ ∑ j : Fin n, MvPolynomial.C (CFC.sqrt Q i j) * MvPolynomial.X j
  let L₁ := constDiffOp (gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) 1)
  let LQ := constDiffOp (gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) Q)
  have hpow : ∀ k : ℕ, ∀ q : MvPolynomial (Fin n) ℝ, (L₁ ^ k) (Φ q) = Φ ((LQ ^ k) q) := fun k ↦ by
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
        intro q; rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih,
          constDiffOp_gaussianZero_comp_aeval_sqrt hQ, ← LinearMap.comp_apply,
          ← Module.End.mul_eq_comp, ← pow_succ']
  let N := max (Φ p).totalDegree p.totalDegree
  have htrunc : ∀ (d : (Fin n →₀ ℕ) → ℝ) (hd0 : d 0 = 0) (q : MvPolynomial (Fin n) ℝ),
      q.totalDegree ≤ N → polyExp (constDiffOp d) (constDiffOp_mem_polyExpGenSet d) q =
        ∑ k ∈ Finset.range (N + 1), (1 / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) q := by
    intro d hd0 q hqN
    have h1 := hasSum_polyExp (constDiffOp d) (constDiffOp_mem_polyExpGenSet d) q
    have h2 : HasSum (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
          ((1 / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) q))
        (MvPolynomialLF.ofMvPolynomial
          (∑ k ∈ Finset.range (N + 1), (1 / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) q)) := by
      rw [MvPolynomialLF.ofMvPolynomial_sum]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hlt : q.totalDegree < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      rw [constDiffOp_pow_apply_eq_zero_of_totalDegree_lt hd0 q hlt, smul_zero,
        MvPolynomialLF.ofMvPolynomial_zero]
    exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)
  rw [htrunc _ (gaussianDiffSeq_zero_index 0 1) (Φ p) (le_max_left _ _),
    htrunc _ (gaussianDiffSeq_zero_index 0 Q) p (le_max_right _ _), map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hpow k p]

private lemma isKMomentRepresentingMeasure_multivariateGaussian_zero {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) *
        expConstSeq (gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) Q) α)
      (multivariateGaussian 0 Q) := by
  let g : Fin n → MvPolynomial (Fin n) ℝ :=
    fun i ↦ ∑ j : Fin n, MvPolynomial.C (CFC.sqrt Q i j) * MvPolynomial.X j
  let Φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ := MvPolynomial.aeval g
  let L₁ := constDiffOp (gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) 1)
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q) z
  have hT_meas : AEMeasurable T (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (continuous_const.add
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Q)).continuous).measurable.aemeasurable
  have heval_T : ∀ (p : MvPolynomial (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)),
      MvPolynomial.eval (T z) p = MvPolynomial.eval z (Φ p) := fun p z ↦ by
    change MvPolynomial.eval (T z : Fin n → ℝ) p =
      MvPolynomial.eval (z : Fin n → ℝ) (MvPolynomial.aeval g p)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂,
      show (MvPolynomial.eval (z : Fin n → ℝ)).comp
          (algebraMap ℝ (MvPolynomial (Fin n) ℝ)) = RingHom.id ℝ from
        RingHom.ext fun r ↦ by simp, MvPolynomial.eval₂_id]
    refine congrArg (fun x ↦ MvPolynomial.eval x p) (funext fun i ↦ ?_)
    simp [T, g, Matrix.mulVec, dotProduct]
  have hstd_func := (isKMomentRepresentingMeasure_iff_rieszFunctional Set.univ _ _).mp
    (isKMomentRepresentingMeasure_stdGaussian n)
  rw [isKMomentRepresentingMeasure_iff_rieszFunctional, isKMomentFunctionalMeasure_iff]
  refine ⟨subset_univ _, fun p ↦ ?_⟩
  rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ]
  have hgauss_map : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Q =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map T := rfl
  rw [hgauss_map]
  refine ⟨(integrable_map_measure (continuous_eval_euclideanSpace p).aestronglyMeasurable
      hT_meas).mpr (by simpa only [Function.comp_def, heval_T] using hstd_func.integrable (Φ p)),
    ?_⟩
  rw [integral_map hT_meas (continuous_eval_euclideanSpace p).aestronglyMeasurable]
  simp_rw [heval_T]
  rw [← hstd_func.eq_integral (Φ p),
    ← eval_zero_constDiffOp (expConstSeq (gaussianDiffSeq (0 : EuclideanSpace ℝ (Fin n)) 1)) (Φ p),
    ← polyExp_constDiffOp_of_zero (gaussianDiffSeq_zero_index 0 1)]
  change _ = MvPolynomial.eval (0 : Fin n → ℝ) (polyExp L₁ (constDiffOp_mem_polyExpGenSet _) (Φ p))
  rw [polyExp_gaussianZero_comp_aeval_sqrt hQ p,
    show ∀ q : MvPolynomial (Fin n) ℝ,
        MvPolynomial.eval (0 : Fin n → ℝ) (Φ q) = MvPolynomial.eval (0 : Fin n → ℝ) q from
      fun q ↦ by simpa [T] using (heval_T q 0).symm,
    polyExp_constDiffOp_of_zero (gaussianDiffSeq_zero_index 0 Q), eval_zero_constDiffOp]

/-- Every positive-semidefinite multivariate Gaussian distribution `multivariateGaussian m Q`
represents $\exp(\sum_i m_i \partial_i + \frac{1}{2} \sum_{i,j} Q_{i,j} \partial_i \partial_j)$. -/
theorem isKMomentRepresentingMeasure_multivariateGaussian (m : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq (gaussianDiffSeq m Q) α)
      (multivariateGaussian m Q) := by
  have hgauss_conv : multivariateGaussian m Q = Measure.dirac m ∗ multivariateGaussian 0 Q := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_conv, charFun_dirac, charFun_multivariateGaussian hQ,
      charFun_multivariateGaussian hQ, ← Complex.exp_add]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, real_inner_comm m u]
    ring_nf
  have hd_eq : gaussianDiffSeq m Q = gaussianDiffSeq m 0 + gaussianDiffSeq 0 Q := by
    ext α; rw [Pi.add_apply, gaussianDiffSeq_def, gaussianDiffSeq_def, gaussianDiffSeq_def]
    dsimp only; simp only [Matrix.zero_apply, ite_self, Finset.sum_const_zero, mul_zero,
      add_zero, PiLp.zero_apply, zero_add]
  rw [hgauss_conv, hd_eq, expConstSeq_add (gaussianDiffSeq_zero_index m 0)
    (gaussianDiffSeq_zero_index 0 Q)]
  exact constDiffOp_representingMeasure_conv (isKMomentRepresentingMeasure_dirac m)
    (isKMomentRepresentingMeasure_multivariateGaussian_zero hQ)

theorem isConstDiffRepresentingMeasure_multivariateGaussian (m : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    IsConstDiffRepresentingMeasure
      (polyExp (constDiffOp (gaussianDiffSeq m Q)) (constDiffOp_mem_polyExpGenSet _))
      (multivariateGaussian m Q) := by
  rw [polyExp_constDiffOp_of_zero (gaussianDiffSeq_zero_index m Q),
    isConstDiffRepresentingMeasure_constDiffOp_iff]
  exact isKMomentRepresentingMeasure_multivariateGaussian m hQ

end GaussianMomentRepresentations

end Papers.arxiv_2602_00967

end
