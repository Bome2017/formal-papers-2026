module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Minimax
   bounds for watermarked and masked recursive discrete distribution estimation",
   arXiv:2608.31091 (v1), https://arxiv.org/abs/2608.31091v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_31091.Setup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Linear Estimators, Recursive Variance Formulas, and Simplex Projection (Appendix B.1)

Formalizes the empirical distribution, weighted indicator sum expectation/variance formulas,
the uncombined recursive linear estimator (Lemma 5),
the inverse-variance linear combination lemma (Lemma 6)
together with a vector $\ell_2^2$ convex-combination bound, and the 1-Lipschitz Euclidean
projection onto the probability simplex $\Delta_k$.

## Main declarations

* `Papers.arxiv_2608_31091.indicatorVec`: one-hot indicator vector in $\mathbb{R}^k$.
* `Papers.arxiv_2608_31091.integral_weighted_indicatorVec_apply`,
  `Papers.arxiv_2608_31091.integral_sq_sub_weighted_indicatorVec_apply`: expectation and
  variance of weighted indicator sums over independent draws on `Fin n → Fin k`.
* `Papers.arxiv_2608_31091.empiricalDist`: empirical distribution on `Simplex k`, with unbiased
  expectation and $\ell_2^2$ risk bounds.
* `Papers.arxiv_2608_31091.intermediateEst`,
  `Papers.arxiv_2608_31091.lemma_upper_bound_uncombined`: unbiased debiased estimator
  $\hat{P}_{1,\mathrm{int}}$ and its exact variance / uncorrelatedness formula.
* `Papers.arxiv_2608_31091.linearCombine`,
  `Papers.arxiv_2608_31091.lemma_linear_combinations`,
  `Papers.arxiv_2608_31091.l2Sq_convexCombine_integral_le`: inverse-variance linear combination
  and $\ell_2^2$ convex-combination bound.
* `Papers.arxiv_2608_31091.simplexProj`: Euclidean projection onto `Simplex k`, shown to be
  distance-nonincreasing, 1-Lipschitz, continuous, and measurable.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Appendix B.1 and
  estimation tools for Theorems 2 and 3.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval InnerProductSpace

namespace Papers.arxiv_2608_31091

/-! ### Weighted indicator vectors and product-measure moments -/

section IndicatorMoments

/-- One-hot indicator vector $e_x \in \mathbb{R}^k$ taking value $1$ at coordinate $x$ and $0$
elsewhere. -/
def indicatorVec {k : ℕ} (x : Fin k) : Fin k → ℝ :=
  fun j ↦ if x = j then 1 else 0

/-- Unfolding formula for `indicatorVec`. -/
lemma indicatorVec_def {k : ℕ} (x : Fin k) :
    indicatorVec x = fun j ↦ if x = j then 1 else 0 := by rfl

/-- Pointwise evaluation of `indicatorVec`. -/
@[simp, grind =]
lemma indicatorVec_apply {k : ℕ} (x j : Fin k) :
    indicatorVec x j = if x = j then 1 else 0 := by rfl

/-- Diagonal evaluation of `indicatorVec`. -/
lemma indicatorVec_self {k : ℕ} (x : Fin k) : indicatorVec x x = 1 := by
  simp [indicatorVec_apply]

/-- Off-diagonal evaluation of `indicatorVec`. -/
lemma indicatorVec_ne {k : ℕ} {x j : Fin k} (h : x ≠ j) : indicatorVec x j = 0 := by
  simp [indicatorVec_apply, h]

/-- The coordinates of `indicatorVec x` sum to $1$. -/
lemma sum_indicatorVec {k : ℕ} (x : Fin k) : ∑ j : Fin k, indicatorVec x j = 1 := by
  simp [indicatorVec_apply]

/-- Every `indicatorVec x` is a finite probability distribution on `Fin k`. -/
lemma isProbDist_indicatorVec {k : ℕ} (x : Fin k) : IsProbDist (indicatorVec x) := by
  refine isProbDist_iff.mpr ⟨fun j ↦ ?_, sum_indicatorVec x⟩
  simp only [indicatorVec_apply]
  split_ifs <;> norm_num

/-- Expectation of `indicatorVec z j` under `p.toMeasure` equals `p.1 j`. -/
lemma integral_indicatorVec_apply {k : ℕ} (p : Simplex k) (j : Fin k) :
    ∫ z, indicatorVec z j ∂p.toMeasure = p.1 j := by
  rw [integral_fintype Integrable.of_finite]
  simp [Simplex.toMeasure_real_singleton, indicatorVec_apply]

/-- Coordinate variance of `indicatorVec z j` under `p.toMeasure` equals `p.1 j * (1 - p.1 j)`. -/
lemma integral_sq_sub_indicatorVec_apply {k : ℕ} (p : Simplex k) (j : Fin k) :
    ∫ z, (indicatorVec z j - p.1 j) ^ 2 ∂p.toMeasure = p.1 j * (1 - p.1 j) := by
  rw [integral_fintype Integrable.of_finite]
  have hterm : ∀ z : Fin k, p.1 z * (indicatorVec z j - p.1 j) ^ 2 =
      indicatorVec z j * (1 - 2 * p.1 j) * p.1 z + p.1 z * p.1 j ^ 2 := fun z ↦ by
    simp only [indicatorVec_apply]
    split_ifs <;> ring
  simp only [smul_eq_mul, Simplex.toMeasure_real_singleton]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hind : ∑ z : Fin k, indicatorVec z j * (1 - 2 * p.1 j) * p.1 z =
      (1 - 2 * p.1 j) * p.1 j := by
    have hsingle : ∀ z : Fin k,
        indicatorVec z j * (1 - 2 * p.1 j) * p.1 z =
          if z = j then (1 - 2 * p.1 j) * p.1 j else 0 := fun z ↦ by
      simp only [indicatorVec_apply]
      split_ifs with hz
      · rw [hz, one_mul]
      · simp
    simp_rw [hsingle]
    simp
  rw [hind, p.2.sum_eq_one]
  ring

/-- Expectation of a weighted sum of indicator vectors over independent product draws on
`Fin n → Fin k`. -/
lemma integral_weighted_indicatorVec_apply {k n : ℕ} (m : Fin n → Simplex k) (a : Fin n → ℝ)
    (j : Fin k) :
    ∫ X, (∑ r : Fin n, a r * indicatorVec (X r) j) ∂(Measure.pi fun r ↦ (m r).toMeasure) =
      ∑ r : Fin n, a r * (m r).1 j := by
  have hsum : ∫ X, (∑ r : Fin n, a r * indicatorVec (X r) j)
        ∂(Measure.pi fun r ↦ (m r).toMeasure) =
      ∑ r : Fin n, ∫ X, a r * indicatorVec (X r) j
        ∂(Measure.pi fun r ↦ (m r).toMeasure) :=
    integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul]
  have heval :
      ∫ X, indicatorVec (X r) j ∂(Measure.pi fun s ↦ (m s).toMeasure) =
        ∫ z, indicatorVec z j ∂(m r).toMeasure :=
    integral_comp_eval (μ := fun s ↦ (m s).toMeasure) (i := r) (f := fun z ↦ indicatorVec z j)
      (measurable_of_countable _).aestronglyMeasurable
  rw [heval, integral_indicatorVec_apply]

/-- Variance of a weighted sum of centered indicator vectors over independent product draws on
`Fin n → Fin k`. -/
lemma integral_sq_sub_weighted_indicatorVec_apply {k n : ℕ} (m : Fin n → Simplex k) (a : Fin n → ℝ)
    (j : Fin k) :
    ∫ X, (∑ r : Fin n, a r * (indicatorVec (X r) j - (m r).1 j)) ^ 2
        ∂(Measure.pi fun r ↦ (m r).toMeasure) =
      ∑ r : Fin n, a r ^ 2 * ((m r).1 j * (1 - (m r).1 j)) := by
  let Y : Fin n → (Fin n → Fin k) → ℝ :=
    fun r X ↦ a r * (indicatorVec (X r) j - (m r).1 j)
  have hindep : iIndepFun (fun (r : Fin n) (X : Fin n → Fin k) ↦ X r)
      (Measure.pi fun r ↦ (m r).toMeasure) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hYmean : ∀ r : Fin n, ∫ X, Y r X ∂(Measure.pi fun s ↦ (m s).toMeasure) = 0 := fun r ↦ by
    have heval :
        ∫ X, (indicatorVec (X r) j - (m r).1 j) ∂(Measure.pi fun s ↦ (m s).toMeasure) =
          ∫ z, (indicatorVec z j - (m r).1 j) ∂(m r).toMeasure :=
      integral_comp_eval (μ := fun s ↦ (m s).toMeasure) (i := r)
        (f := fun z ↦ indicatorVec z j - (m r).1 j)
        (measurable_of_countable _).aestronglyMeasurable
    dsimp [Y]
    rw [integral_const_mul, heval, integral_sub Integrable.of_finite (integrable_const _),
      integral_indicatorVec_apply, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self,
      mul_zero]
  have hsq : ∀ X : Fin n → Fin k,
      (∑ r : Fin n, Y r X) ^ 2 = ∑ r : Fin n, ∑ s : Fin n, Y r X * Y s X := fun X ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
  calc
    ∫ X, (∑ r : Fin n, a r * (indicatorVec (X r) j - (m r).1 j)) ^ 2
        ∂(Measure.pi fun r ↦ (m r).toMeasure)
      = ∫ X, (∑ r : Fin n, ∑ s : Fin n, Y r X * Y s X)
          ∂(Measure.pi fun r ↦ (m r).toMeasure) := by
          refine integral_congr_ae (ae_of_all _ hsq)
    _ = ∑ r : Fin n, ∫ X, (∑ s : Fin n, Y r X * Y s X)
          ∂(Measure.pi fun r ↦ (m r).toMeasure) :=
          integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
    _ = ∑ r : Fin n, ∑ s : Fin n, ∫ X, Y r X * Y s X
          ∂(Measure.pi fun r ↦ (m r).toMeasure) := by
          refine Finset.sum_congr rfl fun r _ ↦
            integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
    _ = ∑ r : Fin n, ∫ X, Y r X * Y r X ∂(Measure.pi fun r ↦ (m r).toMeasure) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          refine Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (fun hr ↦ absurd (Finset.mem_univ r) hr)
          have hrs : (fun X : Fin n → Fin k ↦ X r) ⟂ᵢ[Measure.pi fun r ↦ (m r).toMeasure]
              (fun X : Fin n → Fin k ↦ X s) :=
            hindep.indepFun hsr.symm
          have hmul :
              ∫ X, Y r X * Y s X ∂(Measure.pi fun r ↦ (m r).toMeasure) =
                (∫ X, Y r X ∂(Measure.pi fun r ↦ (m r).toMeasure)) *
                  (∫ X, Y s X ∂(Measure.pi fun r ↦ (m r).toMeasure)) := by
            change ∫ X, (fun z ↦ a r * (indicatorVec z j - (m r).1 j)) (X r) *
                (fun z ↦ a s * (indicatorVec z j - (m s).1 j)) (X s)
                ∂(Measure.pi fun r ↦ (m r).toMeasure) = _
            exact hrs.integral_fun_comp_mul_comp
              (measurable_pi_apply r).aemeasurable (measurable_pi_apply s).aemeasurable
              (measurable_of_countable
                (fun z : Fin k ↦ a r * (indicatorVec z j - (m r).1 j))).aestronglyMeasurable
              (measurable_of_countable
                (fun z : Fin k ↦ a s * (indicatorVec z j - (m s).1 j))).aestronglyMeasurable
          rw [hmul, hYmean r, zero_mul]
    _ = ∑ r : Fin n, a r ^ 2 * ((m r).1 j * (1 - (m r).1 j)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hdiag : ∀ X : Fin n → Fin k,
              Y r X * Y r X = a r ^ 2 * (indicatorVec (X r) j - (m r).1 j) ^ 2 := fun X ↦ by
            dsimp [Y]; ring
          have heval :
              ∫ X, (indicatorVec (X r) j - (m r).1 j) ^ 2
                  ∂(Measure.pi fun s ↦ (m s).toMeasure) =
                ∫ z, (indicatorVec z j - (m r).1 j) ^ 2 ∂(m r).toMeasure :=
            integral_comp_eval (μ := fun s ↦ (m s).toMeasure) (i := r)
              (f := fun z ↦ (indicatorVec z j - (m r).1 j) ^ 2)
              (measurable_of_countable _).aestronglyMeasurable
          simp_rw [hdiag, integral_const_mul, heval, integral_sq_sub_indicatorVec_apply]

end IndicatorMoments

/-! ### Empirical distribution on `Simplex k` -/

section EmpiricalDistribution

/-- Empirical probability distribution $\hat{p}_{\mathrm{emp}}(x)$ of a nonempty batch
`x : Fin n → Fin k`. -/
noncomputable def empiricalDist {k n : ℕ} (hn : 0 < n) (x : Fin n → Fin k) : Simplex k :=
  ⟨fun j ↦ ((Finset.univ.filter fun r : Fin n ↦ x r = j).card : ℝ) / (n : ℝ), by
    refine isProbDist_iff.mpr ⟨fun j ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← Finset.sum_div]
    have hcount : ∀ j : Fin k,
        ((Finset.univ.filter fun r : Fin n ↦ x r = j).card : ℝ) =
          ∑ r : Fin n, indicatorVec (x r) j := fun j ↦ by
      simp [indicatorVec_apply, Finset.sum_boole]
    simp_rw [hcount]
    rw [Finset.sum_comm]
    simp_rw [sum_indicatorVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, div_self hn0]⟩

/-- Unfolding formula for `empiricalDist`. -/
lemma empiricalDist_def {k n : ℕ} (hn : 0 < n) (x : Fin n → Fin k) :
    (empiricalDist hn x).1 =
      fun j ↦ ((Finset.univ.filter fun r : Fin n ↦ x r = j).card : ℝ) / (n : ℝ) := by rfl

/-- Coordinate formula for `empiricalDist` in terms of empirical counts. -/
@[simp, grind =]
lemma empiricalDist_apply {k n : ℕ} (hn : 0 < n) (x : Fin n → Fin k) (j : Fin k) :
    (empiricalDist hn x).1 j =
      ((Finset.univ.filter fun r : Fin n ↦ x r = j).card : ℝ) / (n : ℝ) := by rfl

/-- Coordinate formula for `empiricalDist` as an average of `indicatorVec`. -/
lemma empiricalDist_apply_eq_sum_indicatorVec {k n : ℕ} (hn : 0 < n) (x : Fin n → Fin k)
    (j : Fin k) :
    (empiricalDist hn x).1 j = (∑ r : Fin n, indicatorVec (x r) j) / (n : ℝ) := by
  simp [empiricalDist_apply, indicatorVec_apply, Finset.sum_boole]

/-- Measurability of `empiricalDist hn` on the finite discrete domain `Fin n → Fin k`. -/
@[fun_prop]
lemma measurable_empiricalDist {k n : ℕ} (hn : 0 < n) :
    Measurable (empiricalDist (k := k) hn) :=
  measurable_of_countable _

/-- The empirical distribution is unbiased for i.i.d. draws from `q`. -/
lemma integral_empiricalDist_apply {k n : ℕ} (hn : 0 < n) (q : Simplex k) (j : Fin k) :
    ∫ x, (empiricalDist hn x).1 j ∂(Measure.pi fun _ : Fin n ↦ q.toMeasure) = q.1 j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrewrite : ∀ x : Fin n → Fin k,
      (empiricalDist hn x).1 j = ∑ r : Fin n, (1 / (n : ℝ)) * indicatorVec (x r) j := fun x ↦ by
    rw [empiricalDist_apply_eq_sum_indicatorVec, ← Finset.mul_sum, div_eq_inv_mul, one_div]
  simp_rw [hrewrite, integral_weighted_indicatorVec_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Per-coordinate variance of `empiricalDist` under i.i.d. draws from `q`. -/
lemma integral_sq_sub_empiricalDist_apply {k n : ℕ} (hn : 0 < n) (q : Simplex k) (j : Fin k) :
    ∫ x, ((empiricalDist hn x).1 j - q.1 j) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ q.toMeasure) =
      q.1 j * (1 - q.1 j) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrewrite : ∀ x : Fin n → Fin k,
      (empiricalDist hn x).1 j - q.1 j =
        ∑ r : Fin n, (1 / (n : ℝ)) * (indicatorVec (x r) j - q.1 j) := fun x ↦ by
    rw [empiricalDist_apply_eq_sum_indicatorVec, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  simp_rw [hrewrite, integral_sq_sub_weighted_indicatorVec_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Exact expected $\ell_2^2$ risk of `empiricalDist` under i.i.d. draws from `q`. -/
lemma integral_l2Sq_empiricalDist_eq {k n : ℕ} (hn : 0 < n) (q : Simplex k) :
    ∫ x, l2Sq (empiricalDist hn x).1 q.1 ∂(Measure.pi fun _ : Fin n ↦ q.toMeasure) =
      (1 - ∑ j : Fin k, q.1 j ^ 2) / (n : ℝ) := by
  simp only [l2Sq_def]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_sq_sub_empiricalDist_apply]
  rw [← Finset.sum_div]
  congr 1
  have hid : ∑ j : Fin k, q.1 j * (1 - q.1 j) = ∑ j : Fin k, (q.1 j - q.1 j ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hid, Finset.sum_sub_distrib, q.2.sum_eq_one]

/-- Worst-case expected $\ell_2^2$ risk bound `(1 - 1 / k) / n` for `empiricalDist`. -/
lemma integral_l2Sq_empiricalDist_le {k n : ℕ} (hn : 0 < n) (q : Simplex k) :
    ∫ x, l2Sq (empiricalDist hn x).1 q.1 ∂(Measure.pi fun _ : Fin n ↦ q.toMeasure) ≤
      (1 - 1 / (k : ℝ)) / (n : ℝ) := by
  rw [integral_l2Sq_empiricalDist_eq hn q]
  have hkpos : 0 < k := Fin.pos_iff_nonempty.mpr q.2.nonempty
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hcs : 1 / (k : ℝ) ≤ ∑ j : Fin k, q.1 j ^ 2 := by
    have hnonneg : 0 ≤ ∑ j : Fin k, (q.1 j - 1 / (k : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ j : Fin k, (q.1 j - 1 / (k : ℝ)) ^ 2 =
        ∑ j : Fin k, q.1 j ^ 2 - 2 * (1 / (k : ℝ)) * ∑ j : Fin k, q.1 j +
          ∑ _j : Fin k, (1 / (k : ℝ)) ^ 2 := by
      have hid : ∀ j : Fin k, (q.1 j - 1 / (k : ℝ)) ^ 2 =
          q.1 j ^ 2 - 2 * (1 / (k : ℝ)) * q.1 j + (1 / (k : ℝ)) ^ 2 := fun j ↦ by ring
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, q.2.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      at hnonneg
    have hsimp : 2 * (1 / (k : ℝ)) * 1 - (k : ℝ) * (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) := by
      field_simp [hk0]; ring
    linarith
  exact div_le_div_of_nonneg_right (sub_le_sub_left hcs 1) (Nat.cast_nonneg n)

end EmpiricalDistribution

/-! ### Uncombined debiased intermediate estimator -/

section IntermediateEstimator

/-- Debiased intermediate estimator
$\hat{P}_{1, \mathrm{int}}(X^n) = \frac{1}{\alpha}(\hat{p}_{\mathrm{emp}}(X^n) -
(1 - \alpha)\hat{q})$. -/
noncomputable def intermediateEst {k n : ℕ} (hn : 0 < n) (α : unitInterval) (qhat : Simplex k)
    (x : Fin n → Fin k) : Fin k → ℝ :=
  fun j ↦ (1 / (α : ℝ)) * ((empiricalDist hn x).1 j - (1 - (α : ℝ)) * qhat.1 j)

/-- Unfolding formula for `intermediateEst`. -/
lemma intermediateEst_def {k n : ℕ} (hn : 0 < n) (α : unitInterval) (qhat : Simplex k)
    (x : Fin n → Fin k) :
    intermediateEst hn α qhat x =
      fun j ↦ (1 / (α : ℝ)) * ((empiricalDist hn x).1 j - (1 - (α : ℝ)) * qhat.1 j) := by rfl

/-- Pointwise evaluation of `intermediateEst`. -/
@[simp, grind =]
lemma intermediateEst_apply {k n : ℕ} (hn : 0 < n) (α : unitInterval) (qhat : Simplex k)
    (x : Fin n → Fin k) (j : Fin k) :
    intermediateEst hn α qhat x j =
      (1 / (α : ℝ)) * ((empiricalDist hn x).1 j - (1 - (α : ℝ)) * qhat.1 j) := by rfl

/-- Joint measurability of `intermediateEst` in `(qhat, x)`. -/
@[fun_prop]
lemma measurable_intermediateEst {k n : ℕ} (hn : 0 < n) (α : unitInterval) :
    Measurable (fun qx : Simplex k × (Fin n → Fin k) ↦ intermediateEst hn α qx.1 qx.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  have hemp : Measurable (fun qx : Simplex k × (Fin n → Fin k) ↦ (empiricalDist hn qx.2).1 j) :=
    (measurable_of_countable (fun x : Fin n → Fin k ↦ (empiricalDist hn x).1 j)).comp
      measurable_snd
  have hq : Measurable (fun qx : Simplex k × (Fin n → Fin k) ↦ qx.1.1 j) :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_fst)
  exact measurable_const.mul (hemp.sub (measurable_const.mul hq))

private lemma measurable_measure_of_fintype {Θ β : Type*} [MeasurableSpace Θ]
    [Finite β] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (μ : Θ → Measure β) (h : ∀ b : β, Measurable fun θ ↦ μ θ {b}) :
    Measurable μ := by
  have := Fintype.ofFinite β
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hsum : (fun θ ↦ μ θ s) = fun θ ↦
      ∑ b ∈ Finset.univ.filter (· ∈ s), μ θ {b} := by
    ext θ
    have hs : (↑(Finset.univ.filter (· ∈ s)) : Set β) = s := by ext b; simp
    have hsing := sum_measure_singleton (μ := μ θ) (s := Finset.univ.filter (· ∈ s))
    rw [hs] at hsing
    exact hsing.symm
  rw [hsum]
  exact Finset.measurable_sum _ fun b _ ↦ h b

/-- Measurability of the single-stage unassisted batch kernel in the previous estimate `qhat`. -/
@[fun_prop]
lemma measurable_unassistedBatchMeasure {k : ℕ} (n : ℕ) (p : Simplex k) (α : unitInterval) :
    Measurable (fun qhat : Simplex k ↦ unassistedBatchMeasure n p α qhat) := by
  refine measurable_measure_of_fintype _ fun x ↦ ?_
  simp only [unassistedBatchMeasure_singleton]
  refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
  have hq : Measurable (fun qhat : Simplex k ↦ qhat.1 (x r)) :=
    (measurable_pi_apply (x r)).comp measurable_subtype_coe
  exact ((measurable_const.mul hq).add measurable_const).ennreal_ofReal

/-- Conditional expectation of `intermediateEst` under `unassistedBatchMeasure n p α qhat` equals
`p.1 j`. -/
lemma integral_intermediateEst_apply {k n : ℕ} (hn : 0 < n) {α : unitInterval}
    (hα : 0 < (α : ℝ)) (p qhat : Simplex k) (j : Fin k) :
    ∫ X, intermediateEst hn α qhat X j ∂(unassistedBatchMeasure n p α qhat) = p.1 j := by
  let m : Simplex k := simplexMix α qhat p
  have hmeas : unassistedBatchMeasure n p α qhat = Measure.pi fun _ : Fin n ↦ m.toMeasure := by
    simp only [unassistedBatchMeasure_def, unassistedSingleSample_def, m]
  rw [hmeas]
  simp_rw [intermediateEst_apply]
  rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
    integral_empiricalDist_apply hn m j, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hm : m.1 j = (1 - (α : ℝ)) * qhat.1 j + (α : ℝ) * p.1 j := simplexMix_apply α qhat p j
  rw [hm]
  field_simp [hα.ne']
  ring

/-- Conditional coordinate variance of `intermediateEst` under
`unassistedBatchMeasure n p α qhat`. -/
lemma integral_sq_sub_intermediateEst_apply {k n : ℕ} (hn : 0 < n) {α : unitInterval}
    (hα : 0 < (α : ℝ)) (p qhat : Simplex k) (j : Fin k) :
    ∫ X, (intermediateEst hn α qhat X j - p.1 j) ^ 2 ∂(unassistedBatchMeasure n p α qhat) =
      ((α : ℝ) * p.1 j + (1 - (α : ℝ)) * qhat.1 j) *
        (1 - ((α : ℝ) * p.1 j + (1 - (α : ℝ)) * qhat.1 j)) / ((n : ℝ) * (α : ℝ) ^ 2) := by
  let m : Simplex k := simplexMix α qhat p
  have hm : m.1 j = (α : ℝ) * p.1 j + (1 - (α : ℝ)) * qhat.1 j := by
    rw [simplexMix_apply]; ring
  have hmeas : unassistedBatchMeasure n p α qhat = Measure.pi fun _ : Fin n ↦ m.toMeasure := by
    simp only [unassistedBatchMeasure_def, unassistedSingleSample_def, m]
  have hrew : ∀ X : Fin n → Fin k,
      (intermediateEst hn α qhat X j - p.1 j) ^ 2 =
        (1 / (α : ℝ) ^ 2) * ((empiricalDist hn X).1 j - m.1 j) ^ 2 := fun X ↦ by
    rw [intermediateEst_apply, hm]
    field_simp [hα.ne']
    ring
  rw [hmeas]
  simp_rw [hrew, integral_const_mul, integral_sq_sub_empiricalDist_apply hn m j, hm]
  field_simp [hα.ne']

/-- Conditional expected $\ell_2^2$ risk bound for `intermediateEst` under
`unassistedBatchMeasure n p α qhat`. -/
lemma integral_l2Sq_intermediateEst_le {k n : ℕ} (hn : 0 < n) {α : unitInterval}
    (hα : 0 < (α : ℝ)) (p qhat : Simplex k) :
    ∫ X, l2Sq (intermediateEst hn α qhat X) p.1 ∂(unassistedBatchMeasure n p α qhat) ≤
      (1 - 1 / (k : ℝ)) / ((n : ℝ) * (α : ℝ) ^ 2) := by
  let m : Simplex k := simplexMix α qhat p
  have hmeas : unassistedBatchMeasure n p α qhat = Measure.pi fun _ : Fin n ↦ m.toMeasure := by
    simp only [unassistedBatchMeasure_def, unassistedSingleSample_def, m]
  have hrew : ∀ X : Fin n → Fin k,
      l2Sq (intermediateEst hn α qhat X) p.1 =
        (1 / (α : ℝ) ^ 2) * l2Sq (empiricalDist hn X).1 m.1 := fun X ↦ by
    simp only [l2Sq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intermediateEst_apply, simplexMix_apply]
    field_simp [hα.ne']
    ring
  rw [hmeas]
  simp_rw [hrew, integral_const_mul]
  calc
    (1 / (α : ℝ) ^ 2) * ∫ X, l2Sq (empiricalDist hn X).1 m.1
        ∂(Measure.pi fun _ : Fin n ↦ m.toMeasure)
      ≤ (1 / (α : ℝ) ^ 2) * ((1 - 1 / (k : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_l2Sq_empiricalDist_le hn m)
            (div_nonneg zero_le_one (sq_nonneg _))
    _ = (1 - 1 / (k : ℝ)) / ((n : ℝ) * (α : ℝ) ^ 2) := by
          field_simp [hα.ne']

/-- Unbiasedness, component-wise uncorrelatedness with the previous estimate, and exact variance
identity for the uncombined recursive linear estimator `intermediateEst`. -/
theorem lemma_upper_bound_uncombined {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k n : ℕ} (p₀Est : Ω → Simplex k) (hp₀ : Measurable p₀Est)
    (p : Simplex k) (hn : 0 < n) {α : unitInterval} (hα : 0 < (α : ℝ)) (ηSq : Fin k → ℝ)
    (hunbiased : ∀ x, ∫ ω, (p₀Est ω).1 x ∂μ = p.1 x)
    (hvar : ∀ x, ∫ ω, ((p₀Est ω).1 x - p.1 x) ^ 2 ∂μ = ηSq x * (p.1 x * (1 - p.1 x))) :
    let joint : Measure (Ω × (Fin n → Fin k)) :=
      μ ⊗ₘ Kernel.mk (fun ω ↦ unassistedBatchMeasure n p α (p₀Est ω))
        ((measurable_unassistedBatchMeasure n p α).comp hp₀)
    (∀ x, ∫ ωX, intermediateEst hn α (p₀Est ωX.1) ωX.2 x ∂joint = p.1 x) ∧
    (∀ x, ∫ ωX, (intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x) *
        ((p₀Est ωX.1).1 x - p.1 x) ∂joint = 0) ∧
    (∀ x, ∫ ωX, (intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x) ^ 2 ∂joint =
        (p.1 x * (1 - p.1 x) / ((n : ℝ) * (α : ℝ) ^ 2)) *
          (1 - (1 - (α : ℝ)) ^ 2 * ηSq x)) := by
  intro joint
  let κ : Kernel Ω (Fin n → Fin k) :=
    Kernel.mk (fun ω ↦ unassistedBatchMeasure n p α (p₀Est ω))
      ((measurable_unassistedBatchMeasure n p α).comp hp₀)
  have hκ : IsMarkovKernel κ := ⟨fun ω ↦ by simp only [κ, Kernel.coe_mk]; infer_instance⟩
  have hjoint_prob : IsProbabilityMeasure joint := by
    change IsProbabilityMeasure (μ ⊗ₘ κ); infer_instance
  have hint_meas : ∀ x : Fin k,
      Measurable (fun ωX : Ω × (Fin n → Fin k) ↦
        intermediateEst hn α (p₀Est ωX.1) ωX.2 x) := fun x ↦
    (measurable_pi_apply x).comp ((measurable_intermediateEst hn α).comp
      ((hp₀.comp measurable_fst).prodMk measurable_snd))
  have hp0_meas : ∀ x : Fin k, Measurable (fun ω : Ω ↦ (p₀Est ω).1 x) := fun x ↦
    (measurable_pi_apply x).comp (measurable_subtype_coe.comp hp₀)
  have hint_bound : ∀ x : Fin k, ∀ ωX : Ω × (Fin n → Fin k),
      ‖intermediateEst hn α (p₀Est ωX.1) ωX.2 x‖ ≤ 2 / (α : ℝ) := fun x ωX ↦ by
    rw [intermediateEst_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hα)]
    have he := Set.mem_Icc.mp ((empiricalDist hn ωX.2).2.mem_Icc x)
    have hq := Set.mem_Icc.mp ((p₀Est ωX.1).2.mem_Icc x)
    have h1a : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (unitInterval.le_one α)
    have h1a_le : 1 - (α : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg α)
    have hprod_le : (1 - (α : ℝ)) * (p₀Est ωX.1).1 x ≤ 1 := by
      calc (1 - (α : ℝ)) * (p₀Est ωX.1).1 x ≤ 1 * 1 :=
            mul_le_mul h1a_le hq.2 hq.1 zero_le_one
        _ = 1 := one_mul 1
    have hprod_nonneg : 0 ≤ (1 - (α : ℝ)) * (p₀Est ωX.1).1 x := mul_nonneg h1a hq.1
    have hab : |(empiricalDist hn ωX.2).1 x - (1 - (α : ℝ)) * (p₀Est ωX.1).1 x| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (1 / (α : ℝ)) *
          |(empiricalDist hn ωX.2).1 x - (1 - (α : ℝ)) * (p₀Est ωX.1).1 x|
        ≤ (1 / (α : ℝ)) * 2 := mul_le_mul_of_nonneg_left hab (one_div_pos.mpr hα).le
      _ = 2 / (α : ℝ) := by ring
  have hp0_bound : ∀ x : Fin k, ∀ ω : Ω, ‖(p₀Est ω).1 x - p.1 x‖ ≤ 1 := fun x ω ↦ by
    rw [Real.norm_eq_abs]
    have h1 := Set.mem_Icc.mp ((p₀Est ω).2.mem_Icc x)
    have h2 := Set.mem_Icc.mp (p.2.mem_Icc x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hint_int : ∀ x : Fin k,
      Integrable (fun ωX ↦ intermediateEst hn α (p₀Est ωX.1) ωX.2 x) joint := fun x ↦
    Integrable.of_bound (hint_meas x).aestronglyMeasurable (2 / (α : ℝ))
      (ae_of_all _ (hint_bound x))
  have hp0_int : ∀ x : Fin k, Integrable (fun ω ↦ (p₀Est ω).1 x - p.1 x) μ := fun x ↦
    Integrable.of_bound ((hp0_meas x).sub measurable_const).aestronglyMeasurable 1
      (ae_of_all _ (hp0_bound x))
  have hp0_sq_int : ∀ x : Fin k, Integrable (fun ω ↦ ((p₀Est ω).1 x - p.1 x) ^ 2) μ := fun x ↦
    Integrable.of_bound (((hp0_meas x).sub measurable_const).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hbd : |(p₀Est ω).1 x - p.1 x| ≤ 1 := by
          simpa only [Real.norm_eq_abs] using hp0_bound x ω
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · change ∫ ωX, intermediateEst hn α (p₀Est ωX.1) ωX.2 x ∂(μ ⊗ₘ κ) = p.1 x
    rw [Measure.integral_compProd (hint_int x)]
    have hinner : ∀ ω : Ω,
        ∫ X, intermediateEst hn α (p₀Est ω) X x ∂κ ω = p.1 x := fun ω ↦ by
      simp only [κ, Kernel.coe_mk]
      exact integral_intermediateEst_apply hn hα p (p₀Est ω) x
    rw [integral_congr_ae (ae_of_all _ hinner), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  · have hcov_int : Integrable (fun ωX : Ω × (Fin n → Fin k) ↦
        (intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x) *
          ((p₀Est ωX.1).1 x - p.1 x)) joint := by
      refine Integrable.of_bound
        (((hint_meas x).sub measurable_const).mul
          (((hp0_meas x).comp measurable_fst).sub measurable_const)).aestronglyMeasurable
        (2 / (α : ℝ) + 1) (ae_of_all _ fun ωX ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x| ≤ 2 / (α : ℝ) + 1 := by
        have hp_bd : |p.1 x| ≤ 1 := by
          have hp := Set.mem_Icc.mp (p.2.mem_Icc x)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        calc |intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x|
            ≤ |intermediateEst hn α (p₀Est ωX.1) ωX.2 x| + |p.1 x| := abs_sub _ _
          _ ≤ 2 / (α : ℝ) + 1 := add_le_add (by simpa [Real.norm_eq_abs] using hint_bound x ωX)
              hp_bd
      have h2 : |(p₀Est ωX.1).1 x - p.1 x| ≤ 1 := by
        simpa [Real.norm_eq_abs] using hp0_bound x ωX.1
      calc |intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x| * |(p₀Est ωX.1).1 x - p.1 x|
          ≤ (2 / (α : ℝ) + 1) * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 / (α : ℝ) + 1 := mul_one _
    change ∫ ωX, (intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x) *
        ((p₀Est ωX.1).1 x - p.1 x) ∂(μ ⊗ₘ κ) = 0
    rw [Measure.integral_compProd hcov_int]
    have hinner : ∀ ω : Ω,
        ∫ X, (intermediateEst hn α (p₀Est ω) X x - p.1 x) * ((p₀Est ω).1 x - p.1 x) ∂κ ω =
          0 := fun ω ↦ by
      simp only [κ, Kernel.coe_mk]
      rw [integral_mul_const, integral_sub Integrable.of_finite (integrable_const _),
        integral_intermediateEst_apply hn hα p (p₀Est ω) x, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self, zero_mul]
    rw [integral_congr_ae (ae_of_all _ hinner), integral_zero]
  · have hvar_int : Integrable (fun ωX : Ω × (Fin n → Fin k) ↦
        (intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x) ^ 2) joint := by
      refine Integrable.of_bound
        (((hint_meas x).sub measurable_const).pow_const 2).aestronglyMeasurable
        ((2 / (α : ℝ) + 1) ^ 2) (ae_of_all _ fun ωX ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have hp_bd : |p.1 x| ≤ 1 := by
        have hp := Set.mem_Icc.mp (p.2.mem_Icc x)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x| ≤ 2 / (α : ℝ) + 1 :=
        (abs_sub _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hint_bound x ωX) hp_bd)
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    change ∫ ωX, (intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x) ^ 2 ∂(μ ⊗ₘ κ) = _
    rw [Measure.integral_compProd hvar_int]
    have hinner : ∀ ω : Ω,
        ∫ X, (intermediateEst hn α (p₀Est ω) X x - p.1 x) ^ 2 ∂κ ω =
          (p.1 x * (1 - p.1 x) +
            (1 - 2 * p.1 x) * (1 - (α : ℝ)) * ((p₀Est ω).1 x - p.1 x) -
            (1 - (α : ℝ)) ^ 2 * ((p₀Est ω).1 x - p.1 x) ^ 2) /
              ((n : ℝ) * (α : ℝ) ^ 2) := fun ω ↦ by
      simp only [κ, Kernel.coe_mk]
      rw [integral_sq_sub_intermediateEst_apply hn hα p (p₀Est ω) x]
      congr 1
      ring
    rw [integral_congr_ae (ae_of_all _ hinner), integral_div,
      integral_sub ((integrable_const _).fun_add ((hp0_int x).const_mul _))
        ((hp0_sq_int x).const_mul _),
      integral_add (integrable_const _) ((hp0_int x).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_sub (Integrable.of_bound (hp0_meas x).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          have h := Set.mem_Icc.mp ((p₀Est ω).2.mem_Icc x)
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, by linarith⟩)) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hunbiased x, sub_self, mul_zero,
      add_zero, hvar x]
    ring

/-- Upper-bound specialization of `lemma_upper_bound_uncombined`: for any unbiased measurable
prior estimate `p₀Est`, the intermediate estimate has per-coordinate MSE at most
`p[x](1 - p[x]) / (n * α^2)`. -/
lemma lemma_upper_bound_uncombined_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k n : ℕ} (p₀Est : Ω → Simplex k) (hp₀ : Measurable p₀Est)
    (p : Simplex k) (hn : 0 < n) {α : unitInterval} (hα : 0 < (α : ℝ))
    (hunbiased : ∀ x, ∫ ω, (p₀Est ω).1 x ∂μ = p.1 x) :
    let joint : Measure (Ω × (Fin n → Fin k)) :=
      μ ⊗ₘ Kernel.mk (fun ω ↦ unassistedBatchMeasure n p α (p₀Est ω))
        ((measurable_unassistedBatchMeasure n p α).comp hp₀)
    ∀ x, ∫ ωX, (intermediateEst hn α (p₀Est ωX.1) ωX.2 x - p.1 x) ^ 2 ∂joint ≤
      p.1 x * (1 - p.1 x) / ((n : ℝ) * (α : ℝ) ^ 2) := by
  classical
  intro joint x
  let ηSq : Fin k → ℝ := fun y ↦
    if p.1 y * (1 - p.1 y) = 0 then 0
    else (∫ ω, ((p₀Est ω).1 y - p.1 y) ^ 2 ∂μ) / (p.1 y * (1 - p.1 y))
  have hη_nonneg : 0 ≤ ηSq x := by
    dsimp [ηSq]
    split_ifs with h0
    · exact le_rfl
    · refine div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) ?_
      have hp := Set.mem_Icc.mp (p.2.mem_Icc x)
      exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hvar : ∀ y, ∫ ω, ((p₀Est ω).1 y - p.1 y) ^ 2 ∂μ = ηSq y * (p.1 y * (1 - p.1 y)) := by
    intro y
    dsimp [ηSq]
    split_ifs with h0
    · rw [h0, mul_zero]
      have hp0 : p.1 y = 0 ∨ p.1 y = 1 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      have hp0_int : Integrable (fun ω ↦ (p₀Est ω).1 y) μ :=
        Integrable.of_bound ((measurable_pi_apply y).comp
          (measurable_subtype_coe.comp hp₀)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            have h := Set.mem_Icc.mp ((p₀Est ω).2.mem_Icc y)
            rw [Real.norm_eq_abs]
            exact abs_le.mpr ⟨by linarith, by linarith⟩)
      rcases hp0 with hpy | hpy
      · have hzero : (fun ω ↦ (p₀Est ω).1 y) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ (p₀Est ω).2.nonneg y) hp0_int).mp
            (by rw [hunbiased y, hpy])
        have hsq_zero : (fun ω ↦ ((p₀Est ω).1 y - p.1 y) ^ 2) =ᵐ[μ] (fun _ ↦ 0) := by
          filter_upwards [hzero] with ω hω
          simp [hpy, hω]
        rw [integral_congr_ae hsq_zero, integral_zero]
      · have hone_int : Integrable (fun ω ↦ 1 - (p₀Est ω).1 y) μ :=
          (integrable_const 1).sub' hp0_int
        have hzero : (fun ω ↦ 1 - (p₀Est ω).1 y) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr ((p₀Est ω).2.le_one y))
            hone_int).mp (by rw [integral_sub (integrable_const 1) hp0_int, integral_const,
              probReal_univ, smul_eq_mul, one_mul, hunbiased y, hpy, sub_self])
        have hsq_zero : (fun ω ↦ ((p₀Est ω).1 y - p.1 y) ^ 2) =ᵐ[μ] (fun _ ↦ 0) := by
          filter_upwards [hzero] with ω hω
          have hval : (p₀Est ω).1 y = 1 := by linarith [show 1 - (p₀Est ω).1 y = 0 from hω]
          simp [hpy, hval]
        rw [integral_congr_ae hsq_zero, integral_zero]
    · exact (div_mul_cancel₀ _ h0).symm
  have hmain := (lemma_upper_bound_uncombined μ p₀Est hp₀ p hn hα ηSq hunbiased hvar).2.2 x
  rw [hmain]
  have hp_nonneg : 0 ≤ p.1 x * (1 - p.1 x) / ((n : ℝ) * (α : ℝ) ^ 2) := by
    have hp := Set.mem_Icc.mp (p.2.mem_Icc x)
    exact div_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
  have hfactor : 1 - (1 - (α : ℝ)) ^ 2 * ηSq x ≤ 1 := by
    linarith [mul_nonneg (sq_nonneg (1 - (α : ℝ))) hη_nonneg]
  calc
    (p.1 x * (1 - p.1 x) / ((n : ℝ) * (α : ℝ) ^ 2)) * (1 - (1 - (α : ℝ)) ^ 2 * ηSq x)
      ≤ (p.1 x * (1 - p.1 x) / ((n : ℝ) * (α : ℝ) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left hfactor hp_nonneg
    _ = p.1 x * (1 - p.1 x) / ((n : ℝ) * (α : ℝ) ^ 2) := mul_one _

end IntermediateEstimator

/-! ### Linear combinations and vector convex combinations -/

section LinearCombinations

/-- Inverse-variance weighted linear combination of two scalar estimators `θ₁` and `θ₂` with
variance upper bounds `σ₁Sq` and `σ₂Sq` (falling back to `θ₁` when `σ₁Sq + σ₂Sq = 0`). -/
noncomputable def linearCombine (σ₁Sq σ₂Sq θ₁ θ₂ : ℝ) : ℝ :=
  if σ₁Sq + σ₂Sq = 0 then θ₁
  else (σ₂Sq / (σ₁Sq + σ₂Sq)) * θ₁ + (σ₁Sq / (σ₁Sq + σ₂Sq)) * θ₂

/-- Unfolding formula for `linearCombine`. -/
lemma linearCombine_def (σ₁Sq σ₂Sq θ₁ θ₂ : ℝ) :
    linearCombine σ₁Sq σ₂Sq θ₁ θ₂ =
      if σ₁Sq + σ₂Sq = 0 then θ₁
      else (σ₂Sq / (σ₁Sq + σ₂Sq)) * θ₁ + (σ₁Sq / (σ₁Sq + σ₂Sq)) * θ₂ := by rfl

/-- Evaluation of `linearCombine` when `σ₁Sq + σ₂Sq ≠ 0`. -/
lemma linearCombine_of_add_ne_zero {σ₁Sq σ₂Sq : ℝ} (hne : σ₁Sq + σ₂Sq ≠ 0) (θ₁ θ₂ : ℝ) :
    linearCombine σ₁Sq σ₂Sq θ₁ θ₂ =
      (σ₂Sq / (σ₁Sq + σ₂Sq)) * θ₁ + (σ₁Sq / (σ₁Sq + σ₂Sq)) * θ₂ :=
  ite_eq_right hne

/-- Inverse-variance linear combination of two unbiased, uncorrelated scalar estimators with known
variance upper bounds is unbiased and achieves harmonic-mean variance bound
`1 / (1 / σ₁Sq + 1 / σ₂Sq)`. -/
theorem lemma_linear_combinations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θ : ℝ) (θ₁ θ₂ : Ω → ℝ)
    (hθ₁ : Integrable θ₁ μ) (hθ₂ : Integrable θ₂ μ)
    (hθ₁_sq : Integrable (fun ω ↦ (θ₁ ω - θ) ^ 2) μ)
    (hθ₂_sq : Integrable (fun ω ↦ (θ₂ ω - θ) ^ 2) μ)
    (hunbiased₁ : ∫ ω, θ₁ ω ∂μ = θ) (hunbiased₂ : ∫ ω, θ₂ ω ∂μ = θ)
    (huncorr : ∫ ω, (θ₁ ω - θ) * (θ₂ ω - θ) ∂μ = 0)
    {σ₁Sq σ₂Sq : ℝ} (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq)
    (hvar₁ : ∫ ω, (θ₁ ω - θ) ^ 2 ∂μ ≤ σ₁Sq)
    (hvar₂ : ∫ ω, (θ₂ ω - θ) ^ 2 ∂μ ≤ σ₂Sq) :
    Integrable (fun ω ↦ linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω)) μ ∧
    Integrable (fun ω ↦ (linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω) - θ) ^ 2) μ ∧
    ∫ ω, linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω) ∂μ = θ ∧
    ∫ ω, (linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω) - θ) ^ 2 ∂μ ≤
      1 / (1 / σ₁Sq + 1 / σ₂Sq) := by
  have hsum_pos : 0 < σ₁Sq + σ₂Sq := add_pos hσ₁ hσ₂
  let w₁ : ℝ := σ₂Sq / (σ₁Sq + σ₂Sq)
  let w₂ : ℝ := σ₁Sq / (σ₁Sq + σ₂Sq)
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp [hsum_pos.ne']
    ring
  have hcomb : ∀ ω : Ω,
      linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω) = w₁ * θ₁ ω + w₂ * θ₂ ω := fun ω ↦
    linearCombine_of_add_ne_zero hsum_pos.ne' (θ₁ ω) (θ₂ ω)
  have hcomb_int : Integrable (fun ω ↦ linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω)) μ := by
    simp_rw [hcomb]
    exact (hθ₁.const_mul w₁).fun_add (hθ₂.const_mul w₂)
  have hcross_int : Integrable (fun ω ↦ (θ₁ ω - θ) * (θ₂ ω - θ)) μ := by
    have hsm : AEStronglyMeasurable (fun ω ↦ (θ₁ ω - θ) * (θ₂ ω - θ)) μ :=
      (hθ₁.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
        (hθ₂.aestronglyMeasurable.sub aestronglyMeasurable_const)
    refine ((hθ₁_sq.fun_add hθ₂_sq).div_const 2).mono' hsm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hsq : 0 ≤ (|θ₁ ω - θ| - |θ₂ ω - θ|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (θ₁ ω - θ), sq_abs (θ₂ ω - θ)]
  have hdiff_sq : ∀ ω : Ω,
      (linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω) - θ) ^ 2 =
        w₁ ^ 2 * (θ₁ ω - θ) ^ 2 + 2 * w₁ * w₂ * ((θ₁ ω - θ) * (θ₂ ω - θ)) +
          w₂ ^ 2 * (θ₂ ω - θ) ^ 2 := fun ω ↦ by
    rw [hcomb ω]
    have hsub : w₁ * θ₁ ω + w₂ * θ₂ ω - θ = w₁ * (θ₁ ω - θ) + w₂ * (θ₂ ω - θ) := by
      calc w₁ * θ₁ ω + w₂ * θ₂ ω - θ = w₁ * θ₁ ω + w₂ * θ₂ ω - (w₁ + w₂) * θ := by
            rw [hw_sum, one_mul]
        _ = w₁ * (θ₁ ω - θ) + w₂ * (θ₂ ω - θ) := by ring
    rw [hsub]
    ring
  have hcomb_sq_int :
      Integrable (fun ω ↦ (linearCombine σ₁Sq σ₂Sq (θ₁ ω) (θ₂ ω) - θ) ^ 2) μ := by
    simp_rw [hdiff_sq]
    exact ((hθ₁_sq.const_mul _).fun_add (hcross_int.const_mul _)).fun_add (hθ₂_sq.const_mul _)
  refine ⟨hcomb_int, hcomb_sq_int, ?_, ?_⟩
  · simp_rw [hcomb]
    rw [integral_add (hθ₁.const_mul w₁) (hθ₂.const_mul w₂), integral_const_mul,
      integral_const_mul, hunbiased₁, hunbiased₂]
    calc w₁ * θ + w₂ * θ = (w₁ + w₂) * θ := by ring
      _ = θ := by rw [hw_sum, one_mul]
  · simp_rw [hdiff_sq]
    rw [integral_add ((hθ₁_sq.const_mul _).fun_add (hcross_int.const_mul _))
        (hθ₂_sq.const_mul _),
      integral_add (hθ₁_sq.const_mul _) (hcross_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, huncorr, mul_zero, add_zero]
    have hbound : w₁ ^ 2 * ∫ ω, (θ₁ ω - θ) ^ 2 ∂μ + w₂ ^ 2 * ∫ ω, (θ₂ ω - θ) ^ 2 ∂μ ≤
        w₁ ^ 2 * σ₁Sq + w₂ ^ 2 * σ₂Sq :=
      add_le_add (mul_le_mul_of_nonneg_left hvar₁ (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hvar₂ (sq_nonneg _))
    have hharm : w₁ ^ 2 * σ₁Sq + w₂ ^ 2 * σ₂Sq = 1 / (1 / σ₁Sq + 1 / σ₂Sq) := by
      dsimp [w₁, w₂]
      field_simp [hσ₁.ne', hσ₂.ne', hsum_pos.ne']
      ring
    linarith

/-- Integrability of the vector inner-product cross term from component-wise measurability and
integrability of squared $\ell_2$ errors. -/
lemma integrable_cross_of_integrable_l2Sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (f₁ f₂ : Ω → Fin k → ℝ) (p : Fin k → ℝ)
    (hf₁_meas : ∀ x, AEStronglyMeasurable (fun ω ↦ f₁ ω x) μ)
    (hf₂_meas : ∀ x, AEStronglyMeasurable (fun ω ↦ f₂ ω x) μ)
    (hf₁_int : Integrable (fun ω ↦ l2Sq (f₁ ω) p) μ)
    (hf₂_int : Integrable (fun ω ↦ l2Sq (f₂ ω) p) μ) :
    Integrable (fun ω ↦ ∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) μ := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun x _ ↦
      ((hf₁_meas x).sub aestronglyMeasurable_const).mul
        ((hf₂_meas x).sub aestronglyMeasurable_const)
  refine ((hf₁_int.fun_add hf₂_int).div_const 2).mono' hsm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hterm : ∀ x : Fin k,
      |(f₁ ω x - p x) * (f₂ ω x - p x)| ≤ ((f₁ ω x - p x) ^ 2 + (f₂ ω x - p x) ^ 2) / 2 :=
    fun x ↦ by
      rw [abs_mul]
      have hsq : 0 ≤ (|f₁ ω x - p x| - |f₂ ω x - p x|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (f₁ ω x - p x), sq_abs (f₂ ω x - p x)]
  calc |∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)|
      ≤ ∑ x : Fin k, |(f₁ ω x - p x) * (f₂ ω x - p x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin k, ((f₁ ω x - p x) ^ 2 + (f₂ ω x - p x) ^ 2) / 2 :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (l2Sq (f₁ ω) p + l2Sq (f₂ ω) p) / 2 := by
        simp only [l2Sq_def, ← Finset.sum_div, Finset.sum_add_distrib]

/-- Expected $\ell_2^2$ risk bound for a convex combination `w * f₁ + (1 - w) * f₂` when the
expected inner product cross term is nonpositive. -/
lemma l2Sq_convexCombine_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (f₁ f₂ : Ω → Fin k → ℝ) (p : Fin k → ℝ)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hf₁_int : Integrable (fun ω ↦ l2Sq (f₁ ω) p) μ)
    (hf₂_int : Integrable (fun ω ↦ l2Sq (f₂ ω) p) μ)
    (hcross_int : Integrable (fun ω ↦ ∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) μ)
    (hcross : ∫ ω, (∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) ∂μ ≤ 0) :
    Integrable (fun ω ↦ l2Sq (fun x ↦ w * f₁ ω x + (1 - w) * f₂ ω x) p) μ ∧
    ∫ ω, l2Sq (fun x ↦ w * f₁ ω x + (1 - w) * f₂ ω x) p ∂μ ≤
      w ^ 2 * ∫ ω, l2Sq (f₁ ω) p ∂μ + (1 - w) ^ 2 * ∫ ω, l2Sq (f₂ ω) p ∂μ := by
  have hexp : ∀ ω : Ω,
      l2Sq (fun x ↦ w * f₁ ω x + (1 - w) * f₂ ω x) p =
        w ^ 2 * l2Sq (f₁ ω) p +
          2 * w * (1 - w) * (∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) +
          (1 - w) ^ 2 * l2Sq (f₂ ω) p := fun ω ↦ by
    simp only [l2Sq_def, Finset.mul_sum]
    have hid : ∀ x : Fin k,
        (w * f₁ ω x + (1 - w) * f₂ ω x - p x) ^ 2 =
          w ^ 2 * (f₁ ω x - p x) ^ 2 + 2 * w * (1 - w) * ((f₁ ω x - p x) * (f₂ ω x - p x)) +
            (1 - w) ^ 2 * (f₂ ω x - p x) ^ 2 := fun x ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib]
  have hint : Integrable (fun ω ↦ l2Sq (fun x ↦ w * f₁ ω x + (1 - w) * f₂ ω x) p) μ := by
    simp_rw [hexp]
    exact ((hf₁_int.const_mul _).fun_add (hcross_int.const_mul _)).fun_add (hf₂_int.const_mul _)
  refine ⟨hint, ?_⟩
  simp_rw [hexp]
  rw [integral_add ((hf₁_int.const_mul _).fun_add (hcross_int.const_mul _)) (hf₂_int.const_mul _),
    integral_add (hf₁_int.const_mul _) (hcross_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h2w : 0 ≤ 2 * w * (1 - w) := mul_nonneg (mul_nonneg zero_le_two hw0) (sub_nonneg.mpr hw1)
  have hcross_le : 2 * w * (1 - w) * ∫ ω, (∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) ∂μ ≤
      0 :=
    mul_nonpos_of_nonneg_of_nonpos h2w hcross
  linarith

/-- Inverse-variance specialization of `l2Sq_convexCombine_integral_le` yielding risk bound
`(v₁ * v₂) / (v₁ + v₂)`. -/
lemma l2Sq_inverseVarCombine_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (f₁ f₂ : Ω → Fin k → ℝ) (p : Fin k → ℝ)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hvsum : 0 < v₁ + v₂)
    (hf₁_int : Integrable (fun ω ↦ l2Sq (f₁ ω) p) μ)
    (hf₂_int : Integrable (fun ω ↦ l2Sq (f₂ ω) p) μ)
    (hcross_int : Integrable (fun ω ↦ ∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) μ)
    (hf₁_le : ∫ ω, l2Sq (f₁ ω) p ∂μ ≤ v₁)
    (hf₂_le : ∫ ω, l2Sq (f₂ ω) p ∂μ ≤ v₂)
    (hcross : ∫ ω, (∑ x : Fin k, (f₁ ω x - p x) * (f₂ ω x - p x)) ∂μ ≤ 0) :
    let w : ℝ := v₂ / (v₁ + v₂)
    Integrable (fun ω ↦ l2Sq (fun x ↦ w * f₁ ω x + (1 - w) * f₂ ω x) p) μ ∧
    ∫ ω, l2Sq (fun x ↦ w * f₁ ω x + (1 - w) * f₂ ω x) p ∂μ ≤ (v₁ * v₂) / (v₁ + v₂) := by
  intro w
  have hw0 : 0 ≤ w := div_nonneg hv₂ hvsum.le
  have hw1 : w ≤ 1 := (div_le_one hvsum).mpr (by linarith)
  have hbase := l2Sq_convexCombine_integral_le μ f₁ f₂ p hw0 hw1 hf₁_int hf₂_int hcross_int hcross
  refine ⟨hbase.1, ?_⟩
  have hid : w ^ 2 * v₁ + (1 - w) ^ 2 * v₂ = (v₁ * v₂) / (v₁ + v₂) := by
    dsimp [w]
    field_simp [hvsum.ne']
    ring
  calc
    ∫ ω, l2Sq (fun x ↦ w * f₁ ω x + (1 - w) * f₂ ω x) p ∂μ
      ≤ w ^ 2 * ∫ ω, l2Sq (f₁ ω) p ∂μ + (1 - w) ^ 2 * ∫ ω, l2Sq (f₂ ω) p ∂μ := hbase.2
    _ ≤ w ^ 2 * v₁ + (1 - w) ^ 2 * v₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hf₁_le (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hf₂_le (sq_nonneg _))
    _ = (v₁ * v₂) / (v₁ + v₂) := hid

end LinearCombinations

/-! ### Euclidean projection onto `Simplex k` -/

section SimplexProjection

private def simplexSet (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {y | IsProbDist (WithLp.ofLp y)}

private lemma simplexSet_nonempty {k : ℕ} [NeZero k] : (simplexSet k).Nonempty := by
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  exact ⟨WithLp.toLp 2 (Pi.single i₀ (1 : ℝ)), isProbDist_pi_single i₀⟩

private lemma continuous_euclid_coord (k : ℕ) (i : Fin k) :
    Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) :=
  (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).continuous

private lemma isClosed_simplexSet (k : ℕ) : IsClosed (simplexSet k) := by
  have hset : simplexSet k =
      (⋂ i : Fin k, {y : EuclideanSpace ℝ (Fin k) | 0 ≤ y i}) ∩
        {y : EuclideanSpace ℝ (Fin k) | ∑ i : Fin k, y i = 1} := by
    ext y
    simp [simplexSet, isProbDist_iff]
  rw [hset]
  refine IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_euclid_coord k i))
    (isClosed_singleton.preimage (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_euclid_coord k i))

private lemma convex_simplexSet (k : ℕ) : Convex ℝ (simplexSet k) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  change IsProbDist (WithLp.ofLp (a • y₁ + b • y₂))
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hy₁.nonneg i)) (mul_nonneg hb (hy₂.nonneg i))
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs₁ : ∑ i : Fin k, WithLp.ofLp y₁ i = 1 := hy₁.sum_eq_one
    have hs₂ : ∑ i : Fin k, WithLp.ofLp y₂ i = 1 := hy₂.sum_eq_one
    rw [hs₁, hs₂]
    linarith

private noncomputable def simplexProjVec {k : ℕ} [NeZero k] (v : Fin k → ℝ) :
    {w : EuclideanSpace ℝ (Fin k) // w ∈ simplexSet k ∧
      ‖WithLp.toLp 2 v - w‖ = ⨅ z : simplexSet k, ‖WithLp.toLp 2 v - z‖} :=
  let h := exists_norm_eq_iInf_of_complete_convex (simplexSet_nonempty (k := k))
    (isClosed_simplexSet k).isComplete (convex_simplexSet k) (WithLp.toLp 2 v)
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Euclidean $\ell_2$-projection of a vector $v \in \mathbb{R}^k$ onto the probability simplex
$\Delta_k$. -/
noncomputable def simplexProj {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Simplex k :=
  ⟨WithLp.ofLp (simplexProjVec v).1, (simplexProjVec v).2.1⟩

private lemma euclidean_norm_sub_sq_eq_l2Sq {k : ℕ} (u w : Fin k → ℝ) :
    ‖WithLp.toLp 2 u - WithLp.toLp 2 w‖ ^ 2 = l2Sq u w := by
  rw [EuclideanSpace.real_norm_sq_eq, l2Sq_def]
  simp [PiLp.sub_apply]

private lemma simplexProj_inner_le_zero {k : ℕ} [NeZero k] (v : Fin k → ℝ) (p : Simplex k) :
    ⟪WithLp.toLp 2 v - WithLp.toLp 2 (simplexProj v).1,
      WithLp.toLp 2 p.1 - WithLp.toLp 2 (simplexProj v).1⟫_ℝ ≤ 0 := by
  have hmin : ‖WithLp.toLp 2 v - WithLp.toLp 2 (simplexProj v).1‖ =
      ⨅ z : simplexSet k, ‖WithLp.toLp 2 v - z‖ := (simplexProjVec v).2.2
  have hmem : WithLp.toLp 2 (simplexProj v).1 ∈ simplexSet k := (simplexProj v).2
  have hp_mem : WithLp.toLp 2 p.1 ∈ simplexSet k := p.2
  exact (norm_eq_iInf_iff_real_inner_le_zero (convex_simplexSet k) hmem).mp hmin
    (WithLp.toLp 2 p.1) hp_mem

/-- Pythagorean inequality for Euclidean simplex projection: projecting onto $\Delta_k$ strictly
decreases or preserves squared $\ell_2$ distance to every `p : Simplex k`. -/
lemma l2Sq_simplexProj_add_l2Sq_le {k : ℕ} [NeZero k] (v : Fin k → ℝ) (p : Simplex k) :
    l2Sq v (simplexProj v).1 + l2Sq (simplexProj v).1 p.1 ≤ l2Sq v p.1 := by
  let vE := WithLp.toLp 2 v
  let πE := WithLp.toLp 2 (simplexProj v).1
  let pE := WithLp.toLp 2 p.1
  have hinner := simplexProj_inner_le_zero v p
  have hsplit : vE - pE = (vE - πE) - (pE - πE) := by abel
  have hsq : ‖vE - pE‖ ^ 2 =
      ‖vE - πE‖ ^ 2 - 2 * ⟪vE - πE, pE - πE⟫_ℝ + ‖pE - πE‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real]
  have hle : ‖vE - πE‖ ^ 2 + ‖pE - πE‖ ^ 2 ≤ ‖vE - pE‖ ^ 2 := by linarith
  rw [euclidean_norm_sub_sq_eq_l2Sq, euclidean_norm_sub_sq_eq_l2Sq,
    euclidean_norm_sub_sq_eq_l2Sq, l2Sq_comm p.1 (simplexProj v).1] at hle
  exact hle

/-- Euclidean projection onto `Simplex k` decreases or preserves squared $\ell_2$ distance to every
distribution `p : Simplex k`. -/
lemma l2Sq_simplexProj_le {k : ℕ} [NeZero k] (v : Fin k → ℝ) (p : Simplex k) :
    l2Sq (simplexProj v).1 p.1 ≤ l2Sq v p.1 := by
  linarith [l2Sq_simplexProj_add_l2Sq_le v p, l2Sq_nonneg v (simplexProj v).1]

/-- Euclidean projection onto `Simplex k` is $1$-Lipschitz in the $\ell_2$ norm. -/
lemma l2Sq_simplexProj_sub_simplexProj_le {k : ℕ} [NeZero k] (u v : Fin k → ℝ) :
    l2Sq (simplexProj u).1 (simplexProj v).1 ≤ l2Sq u v := by
  let uE := WithLp.toLp 2 u
  let vE := WithLp.toLp 2 v
  let πuE := WithLp.toLp 2 (simplexProj u).1
  let πvE := WithLp.toLp 2 (simplexProj v).1
  have hu := simplexProj_inner_le_zero u (simplexProj v)
  have hv := simplexProj_inner_le_zero v (simplexProj u)
  have hv' : ⟪πvE - vE, πvE - πuE⟫_ℝ ≤ 0 := by
    rwa [show vE - πvE = -(πvE - vE) by abel, show πuE - πvE = -(πvE - πuE) by abel,
      inner_neg_left, inner_neg_right, neg_neg] at hv
  have hadd : ⟪(uE - πuE) + (πvE - vE), πvE - πuE⟫_ℝ ≤ 0 := by
    rw [inner_add_left]
    linarith
  have hdiff : (uE - πuE) + (πvE - vE) = (uE - vE) - (πuE - πvE) := by abel
  have hneg : πvE - πuE = -(πuE - πvE) := by abel
  rw [hdiff, hneg, inner_neg_right, inner_sub_left] at hadd
  have hnorm_sq : ‖πuE - πvE‖ ^ 2 ≤ ⟪uE - vE, πuE - πvE⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    linarith
  have hcs : ‖πuE - πvE‖ ^ 2 ≤ ‖uE - vE‖ * ‖πuE - πvE‖ :=
    hnorm_sq.trans (real_inner_le_norm _ _)
  have hnorm_le : ‖πuE - πvE‖ ≤ ‖uE - vE‖ := by
    by_cases h0 : ‖πuE - πvE‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖πuE - πvE‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [sq] at hcs
      exact le_of_mul_le_mul_right hcs hpos
  have hsq_le : ‖πuE - πvE‖ ^ 2 ≤ ‖uE - vE‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  dsimp only [πuE, πvE, uE, vE] at hsq_le
  simpa only [euclidean_norm_sub_sq_eq_l2Sq] using hsq_le

/-- Continuity of `simplexProj`. -/
@[fun_prop]
lemma continuous_simplexProj {k : ℕ} [NeZero k] : Continuous (simplexProj (k := k)) := by
  refine Continuous.subtype_mk ?_ _
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)
  let F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 (simplexProj (WithLp.ofLp x)).1
  have hF_lip : LipschitzWith 1 F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖F x - F y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hlip := l2Sq_simplexProj_sub_simplexProj_le (WithLp.ofLp x) (WithLp.ofLp y)
      simpa only [F, ← euclidean_norm_sub_sq_eq_l2Sq, WithLp.toLp_ofLp] using hlip
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  change Continuous (e ∘ F ∘ e.symm)
  exact e.continuous.comp (hF_lip.continuous.comp e.symm.continuous)

/-- Measurability of `simplexProj`. -/
@[fun_prop]
lemma measurable_simplexProj {k : ℕ} [NeZero k] : Measurable (simplexProj (k := k)) := by
  change Measurable (fun v : Fin k → ℝ ↦ (⟨(simplexProj v).1, (simplexProj v).2⟩ : Simplex k))
  exact (continuous_subtype_val.comp (continuous_simplexProj (k := k))).measurable.subtype_mk

/-- `simplexProj` acts as the identity on points already in `Simplex k`. -/
lemma simplexProj_eq_self {k : ℕ} [NeZero k] (p : Simplex k) : simplexProj p.1 = p := by
  have hle : l2Sq (simplexProj p.1).1 p.1 ≤ 0 := by
    simpa only [l2Sq_self] using l2Sq_simplexProj_le p.1 p
  have heq0 : ∑ x : Fin k, ((simplexProj p.1).1 x - p.1 x) ^ 2 = 0 :=
    le_antisymm (by simpa only [l2Sq_def] using hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcoord : ∀ x ∈ (Finset.univ : Finset (Fin k)),
      ((simplexProj p.1).1 x - p.1 x) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp heq0
  apply Subtype.ext
  ext x
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hcoord x (Finset.mem_univ x)))

end SimplexProjection

end Papers.arxiv_2608_31091
