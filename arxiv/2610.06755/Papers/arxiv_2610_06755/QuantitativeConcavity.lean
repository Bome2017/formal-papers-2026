module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_06755.SphereMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative Concavity of the Spherical Square-Root Objective

This module formalizes the strong concavity and quantitative quadratic upper bound for
$F_n(p) = \mathbb{E}_{x \sim \sigma_n}\bigl[\sqrt{\sum_{i=1}^n p_i x_i^2}\bigr]$ on the
probability simplex $\Delta_{n-1}$ from Section 4.2 of *The Grothendieck Game and Self-Testing
Continuous Groups* (`arXiv:2610.06755v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06755.sphereSqrtObj`:
  the spherical expectation
  $F_n(p) = \mathbb{E}_{x \sim \sigma_n}\bigl[\sqrt{\sum_i p_i x_i^2}\bigr]$.
* `Papers.arxiv_2610_06755.strongConcavityConst`:
  the strong concavity modulus $\mu_n = \frac{(n+4)^{3/2}}{2 \cdot 5^{3/2} n(n+2)}$.
* `Papers.arxiv_2610_06755.sphereSqrtObj_simplexCenter`:
  evaluation $F_n(p_\star) = 1 / \sqrt{n}$ at the uniform simplex center $p_\star$.
* `Papers.arxiv_2610_06755.continuous_sphereSqrtObj`:
  continuity of $F_n$ on $\mathbb{R}^n$.
* `Papers.arxiv_2610_06755.isStronglyConcaveOn_sphereSqrtObj`:
  $\mu_n$-strong concavity of $F_n$ on $\Delta_{n-1}$.
* `Papers.arxiv_2610_06755.sphereSqrtObj_le_sub_norm_sq`:
  quantitative upper bound
  $F_n(p) \le \frac{1}{\sqrt{n}} - \frac{\mu_n}{2} \|p - p_\star\|_2^2$ on $\Delta_{n-1}$.
* `Papers.arxiv_2610_06755.sphereSqrtObj_eq_one_div_sqrt_iff`:
  uniqueness of the maximizer $p_\star = (1/n, \dots, 1/n)$ on $\Delta_{n-1}$.

## Source correspondence

* Lemma 4.6 (, `main.tex` lines 334–407):
  `sphereSqrtObj`, `strongConcavityConst`, `sphereSqrtObj_simplexCenter`,
  `isStronglyConcaveOn_sphereSqrtObj`, `sphereSqrtObj_le_sub_norm_sq`,
  `sphereSqrtObj_eq_one_div_sqrt_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2610_06755

/-! ### Objective function and strong concavity constant -/

/-- The spherical square-root objective function
$F_n(p) = \mathbb{E}_{x \sim \sigma_n}\bigl[\sqrt{\sum_{i=1}^n p_i x_i^2}\bigr]$
on $\mathbb{R}^n$. -/
def sphereSqrtObj (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, Real.sqrt (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional expansion of `sphereSqrtObj`. -/
theorem sphereSqrtObj_def (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    sphereSqrtObj n p =
      ∫ x, Real.sqrt (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- The strong concavity constant
$\mu_n = \frac{(n+4)^{3/2}}{2 \cdot 5^{3/2} n(n+2)}$ of $F_n$ on $\Delta_{n-1}$. -/
def strongConcavityConst (n : ℕ) : ℝ :=
  ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) / (2 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2))

/-- Definitional expansion of `strongConcavityConst`. -/
theorem strongConcavityConst_def (n : ℕ) :
    strongConcavityConst n =
      ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
        (2 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2)) :=
  rfl

/-- For $n \ge 1$, the strong concavity constant $\mu_n$ is strictly positive. -/
theorem strongConcavityConst_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < strongConcavityConst n := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [strongConcavityConst_def]
  positivity

private theorem sum_sq_sphere_eq_one {n : ℕ}
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ i : Fin n, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 = 1 := by
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hsq := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin n))
  rw [hnorm, one_pow] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq.symm

/-- Value of $F_n$ at the uniform center $p_\star$: $F_n(p_\star) = 1/\sqrt{n}$ for $n \ge 1$. -/
theorem sphereSqrtObj_simplexCenter {n : ℕ} (hn : 1 ≤ n) :
    sphereSqrtObj n (simplexCenter n) = 1 / Real.sqrt n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  rw [sphereSqrtObj_def]
  have hfun : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      Real.sqrt (∑ i : Fin n, simplexCenter n i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)) =
      fun _ ↦ 1 / Real.sqrt n := by
    ext x
    simp only [simplexCenter_apply, ← Finset.mul_sum, sum_sq_sphere_eq_one x, mul_one,
      ← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- `sphereSqrtObj n` is continuous on $\mathbb{R}^n$. -/
theorem continuous_sphereSqrtObj (n : ℕ) : Continuous (sphereSqrtObj n) := by
  refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.sqrt (‖p₀‖ + 1)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun p ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hnorm_p : ‖p‖ ≤ ‖p₀‖ + 1 := by
      have hd : ‖p - p₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      linarith [norm_sub_norm_le p p₀]
    calc
      ∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 ≤
          ∑ i : Fin n, ‖p‖ * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (le_abs_self (p i)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i)
      _ ≤ (‖p₀‖ + 1) * ∑ i : Fin n, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right hnorm_p (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      _ ≤ ‖p₀‖ + 1 := by
        by_cases hn : n = 0
        · subst hn
          simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
          positivity
        · rw [sum_sq_sphere_eq_one x, mul_one]
  · exact ae_of_all _ fun x ↦ Continuous.continuousAt (by fun_prop)

/-! ### Directional derivatives of $F_n$ on the relative interior -/

private theorem exists_pos_radius_coord_ge {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : ∀ i, 0 < p i) (h : EuclideanSpace ℝ (Fin n)) :
    ∃ c > 0, ∃ δ > 0,
      (∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ i : Fin n, c / 2 ≤ (p + t • h) i) ∧
      (∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        c / 2 ≤ ∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i)
  have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp i
  let δ : ℝ := c / (2 * (‖h‖ + 1))
  have hδ : 0 < δ := by positivity
  have hcoord : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ i : Fin n, c / 2 ≤ (p + t • h) i := by
    intro t ht i
    have ht_lt : |t| < δ := by simpa [Metric.mem_ball] using ht
    have hci : c ≤ p i := Finset.inf'_le _ (Finset.mem_univ i)
    have hhi : |h i| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
    have hthi : |t * h i| ≤ c / 2 := by
      rw [abs_mul]
      calc
        |t| * |h i| ≤ δ * ‖h‖ := mul_le_mul ht_lt.le hhi (abs_nonneg _) hδ.le
        _ ≤ δ * (‖h‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = c / 2 := by
          dsimp [δ]
          have : ‖h‖ + 1 ≠ 0 := by positivity
          field_simp
    have hthi' : -(c / 2) ≤ t * h i := (abs_le.mp hthi).1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  refine ⟨c, hc, δ, hδ, hcoord, fun t ht x ↦ ?_⟩
  calc
    c / 2 = (c / 2) * ∑ i : Fin n, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 := by
      rw [sum_sq_sphere_eq_one x, mul_one]
    _ = ∑ i : Fin n, (c / 2) * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoord t ht i) (sq_nonneg _)

private theorem abs_sum_mul_sq_sphere_le {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2| ≤ ‖h‖ := by
  calc
    |∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2| ≤
        ∑ i : Fin n, |h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ‖h‖ * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg ((x : EuclideanSpace ℝ (Fin n)) i))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
    _ = ‖h‖ := by rw [← Finset.mul_sum, sum_sq_sphere_eq_one x, mul_one]

private theorem hasDerivAt_sum_line_sq {n : ℕ} (p h : EuclideanSpace ℝ (Fin n))
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ ∑ i : Fin n, (p + u • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)
      (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) t := by
  have heq : (fun u : ℝ ↦ ∑ i : Fin n, (p + u • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) =
      fun u : ℝ ↦ (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) +
        u * (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) := by
    ext u
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  rw [heq]
  simpa using ((hasDerivAt_id t).mul_const
    (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)).const_add
    (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)

private theorem hasDerivAt_sphereSqrtObj_of_pos {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : ∀ i, 0 < p i) (h : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ sphereSqrtObj n (p + t • h))
      (∫ x, (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) /
          (2 * Real.sqrt (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) 0 := by
  obtain ⟨c, hc, δ, hδ, _, hB_ge⟩ := exists_pos_radius_coord_ge hn hp h
  let F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun t x ↦ Real.sqrt (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)
  let F' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun t x ↦ (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) /
      (2 * Real.sqrt (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2))
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F')
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (s := Metric.ball (0 : ℝ) δ) (bound := fun _ ↦ ‖h‖ / (2 * Real.sqrt (c / 2)))
    (Metric.ball_mem_nhds 0 hδ)
    (Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (integrable_continuous_sphere (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x t ht ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos
        (Real.sqrt_pos.mpr (lt_of_lt_of_le (half_pos hc) (hB_ge t ht x))))]
      exact div_le_div₀ (norm_nonneg h) (abs_sum_mul_sq_sphere_le h x)
        (mul_pos two_pos (Real.sqrt_pos.mpr (half_pos hc)))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB_ge t ht x)) zero_le_two))
    (integrable_const _)
    (ae_of_all _ fun x t ht ↦ by
      have hB_pos : 0 < ∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 :=
        lt_of_lt_of_le (half_pos hc) (hB_ge t ht x)
      exact (hasDerivAt_sum_line_sq p h x t).sqrt hB_pos.ne')).2
  simpa [F, F', sphereSqrtObj_def] using hderiv

private theorem hasDerivAt_firstDeriv_sphereSqrtObj_of_pos {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : ∀ i, 0 < p i) (h : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x, (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) /
          (2 * Real.sqrt (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (∫ x, -((∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2 /
          (4 * (Real.sqrt (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)) ^ 3))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) 0 := by
  obtain ⟨c, hc, δ, hδ, _, hB_ge⟩ := exists_pos_radius_coord_ge hn hp h
  let G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun t x ↦ (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) /
      (2 * Real.sqrt (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2))
  let G' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun t x ↦ -((∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2 /
      (4 * (Real.sqrt (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)) ^ 3))
  have hG0_cont : Continuous (G 0) :=
    Continuous.div (by fun_prop) (by fun_prop) fun x ↦
      mul_ne_zero two_ne_zero
        (Real.sqrt_pos.mpr (lt_of_lt_of_le (half_pos hc) (hB_ge 0 (Metric.mem_ball_self hδ) x))).ne'
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G')
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (s := Metric.ball (0 : ℝ) δ) (bound := fun _ ↦ ‖h‖ ^ 2 / (4 * (Real.sqrt (c / 2)) ^ 3))
    (Metric.ball_mem_nhds 0 hδ)
    (Eventually.of_forall fun t ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrable_continuous_sphere hG0_cont)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x t ht ↦ by
      have hsqrt_pos : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.mpr (half_pos hc)
      have hsqrt_le : Real.sqrt (c / 2) ≤
          Real.sqrt (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) :=
        Real.sqrt_le_sqrt (hB_ge t ht x)
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (mul_pos (by norm_num) (pow_pos (lt_of_lt_of_le hsqrt_pos hsqrt_le) 3))]
      refine div_le_div₀ (sq_nonneg ‖h‖) ?_ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 3) (by norm_num))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_mul_sq_sphere_le h x) 2)
    (integrable_const _)
    (ae_of_all _ fun x t ht ↦ by
      have hB_pos : 0 < ∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 :=
        lt_of_lt_of_le (half_pos hc) (hB_ge t ht x)
      have hsqrt := ((hasDerivAt_sum_line_sq p h x t).sqrt hB_pos.ne').const_mul 2
      have hdenom_ne : 2 * Real.sqrt
          (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ≠ 0 :=
        mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hB_pos).ne'
      have hquot := (hasDerivAt_const t
        (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)).div hsqrt hdenom_ne
      convert hquot using 1
      dsimp [G']
      field_simp
      ring)).2
  simpa [G, G'] using hderiv

private theorem hasDerivAt_deriv_sphereSqrtObj_of_pos {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : ∀ i, 0 < p i) (h : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (deriv (fun t : ℝ ↦ sphereSqrtObj n (p + t • h)))
      (∫ x, -((∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2 /
          (4 * (Real.sqrt (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)) ^ 3))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) 0 := by
  obtain ⟨c, hc, δ, hδ, hcoord, _⟩ := exists_pos_radius_coord_ge hn hp h
  have hev : deriv (fun t : ℝ ↦ sphereSqrtObj n (p + t • h)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ ∫ x, (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) /
          (2 * Real.sqrt (∑ i : Fin n, (p + t • h) i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have hpt_pos : ∀ i : Fin n, 0 < (p + t • h) i :=
      fun i ↦ lt_of_lt_of_le (half_pos hc) (hcoord t ht i)
    have hd0 := hasDerivAt_sphereSqrtObj_of_pos hn hpt_pos h
    have hshift : (fun s : ℝ ↦ sphereSqrtObj n ((p + t • h) + s • h)) =
        fun s : ℝ ↦ sphereSqrtObj n (p + (s + t) • h) := by
      ext s
      simp only [add_assoc, ← add_smul, add_comm t s]
    rw [hshift, ← sub_self t] at hd0
    have hcomp := HasDerivAt.comp (h := fun u : ℝ ↦ u - t) t hd0 ((hasDerivAt_id t).sub_const t)
    simpa [Function.comp_def] using hcomp.deriv
  exact (hasDerivAt_firstDeriv_sphereSqrtObj_of_pos hn hp h).congr_of_eventuallyEq hev

/-! ### Strong concavity and quantitative quadratic upper bound on $\Delta_{n-1}$ -/

private theorem tangent_inv_cube_sqrt {b u₀ : ℝ} (hb : 0 < b) (hu₀ : 0 < u₀) :
    5 / (2 * (Real.sqrt u₀) ^ 3) - 3 * b / (2 * (Real.sqrt u₀) ^ 5) ≤
      1 / (Real.sqrt b) ^ 3 := by
  let sb : ℝ := Real.sqrt b
  let su : ℝ := Real.sqrt u₀
  have hsb : 0 < sb := Real.sqrt_pos.mpr hb
  have hsu : 0 < su := Real.sqrt_pos.mpr hu₀
  have hb_eq : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
  change 5 / (2 * su ^ 3) - 3 * b / (2 * su ^ 5) ≤ 1 / sb ^ 3
  rw [hb_eq]
  have hpoly :
      0 ≤ (sb - su) ^ 2 * (3 * sb ^ 3 + 6 * su * sb ^ 2 + 4 * su ^ 2 * sb + 2 * su ^ 3) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have hident : 1 / sb ^ 3 - (5 / (2 * su ^ 3) - 3 * sb ^ 2 / (2 * su ^ 5)) =
      ((sb - su) ^ 2 * (3 * sb ^ 3 + 6 * su * sb ^ 2 + 4 * su ^ 2 * sb + 2 * su ^ 3)) /
        (2 * su ^ 5 * sb ^ 3) := by
    field_simp
    ring
  have hnonneg : 0 ≤ 1 / sb ^ 3 - (5 / (2 * su ^ 3) - 3 * sb ^ 2 / (2 * su ^ 5)) := by
    rw [hident]
    exact div_nonneg hpoly (by positivity)
  linarith

/-- The function $F_n(p) = \mathbb{E}_{x \sim \sigma_n}\bigl[\sqrt{\sum_{i=1}^n p_i x_i^2}\bigr]$
is $\mu_n$-strongly concave on the probability simplex $\Delta_{n-1}$ with
$\mu_n = \frac{(n+4)^{3/2}}{2 \cdot 5^{3/2} n(n+2)}$. -/
theorem isStronglyConcaveOn_sphereSqrtObj {n : ℕ} (hn : 1 ≤ n) :
    IsStronglyConcaveOn (simplex n) (strongConcavityConst n) (sphereSqrtObj n) := by
  refine isStronglyConcaveOn_of_dirSecondDeriv_le (convex_simplex n)
    (continuous_sphereSqrtObj n).continuousOn ?_ ?_ ?_
  · intro p hp h _
    rw [relint_simplex] at hp
    exact (hasDerivAt_sphereSqrtObj_of_pos hn hp.2 h).differentiableAt
  · intro p hp h _
    rw [relint_simplex] at hp
    exact (hasDerivAt_deriv_sphereSqrtObj_of_pos hn hp.2 h).differentiableAt
  · intro p hp h hh
    rw [relint_simplex] at hp
    have hh_sum : ∑ i : Fin n, h i = 0 := sum_eq_zero_of_mem_span_sub_simplex hh
    have hd2 : dirSecondDeriv (sphereSqrtObj n) p h =
        -(1 / 4) * ∫ x, (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2 /
            (Real.sqrt (∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2)) ^ 3
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      rw [dirSecondDeriv_def]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_def,
        Function.comp_apply]
      rw [(hasDerivAt_deriv_sphereSqrtObj_of_pos hn hp.2 h).deriv, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      ring
    rw [hd2]
    let u₀ : ℝ := 5 / ((n : ℝ) + 4)
    have hu₀ : 0 < u₀ := by positivity
    let su : ℝ := Real.sqrt u₀
    have hsu : 0 < su := Real.sqrt_pos.mpr hu₀
    let A : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun x ↦ (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2) ^ 2
    let B : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
      fun x ↦ ∑ i : Fin n, p i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2
    obtain ⟨c, hc, δ, hδ, _, hB_ge⟩ := exists_pos_radius_coord_ge hn hp.2 0
    have hB_pos : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, 0 < B x := fun x ↦ by
      have hge := hB_ge 0 (Metric.mem_ball_self hδ) x
      simp only [zero_smul, add_zero] at hge
      exact lt_of_lt_of_le (half_pos hc) hge
    have hpt : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (5 / (2 * su ^ 3)) * A x - (3 / (2 * su ^ 5)) * (A x * B x) ≤
          A x / (Real.sqrt (B x)) ^ 3 := by
      intro x
      have htan := tangent_inv_cube_sqrt (hB_pos x) hu₀
      have hmul := mul_le_mul_of_nonneg_left htan (sq_nonneg
        (∑ i : Fin n, h i * (x : EuclideanSpace ℝ (Fin n)) i ^ 2))
      convert hmul using 1 <;> ring
    have hint_le :
        (5 / (2 * su ^ 3)) *
          (∫ x, A x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) -
        (3 / (2 * su ^ 5)) *
          (∫ x, A x * B x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ≤
        ∫ x, A x / (Real.sqrt (B x)) ^ 3
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      have hint1 : Integrable (fun x ↦ (5 / (2 * su ^ 3)) * A x)
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
        integrable_continuous_sphere (by fun_prop)
      have hint2 : Integrable (fun x ↦ (3 / (2 * su ^ 5)) * (A x * B x))
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
        integrable_continuous_sphere (by fun_prop)
      have hint3 : Integrable (fun x ↦ A x / (Real.sqrt (B x)) ^ 3)
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
        integrable_continuous_sphere (Continuous.div (by fun_prop) (by fun_prop)
          fun x ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (hB_pos x)).ne')
      have hmono := integral_mono_ae (hint1.sub hint2) hint3 (ae_of_all _ hpt)
      simpa [integral_sub hint1 hint2, integral_const_mul] using hmono
    have hA_int := integral_sq_sum_mul_sq_uniformSphereMeasure h hh_sum
    have hAB_le := integral_sq_sum_mul_sum_uniformSphereMeasure_le hp.1 h hh_sum
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hAB_u₀ :
        (∫ x, A x * B x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ≤
        u₀ * (∫ x, A x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
      dsimp [A, B, u₀] at hAB_le hA_int ⊢
      rw [hA_int]
      convert hAB_le using 1
      field_simp
      ring
    have hsu_sq : su ^ 2 = u₀ := Real.sq_sqrt hu₀.le
    have hsu5 : (3 / (2 * su ^ 5)) * u₀ = 3 / (2 * su ^ 3) := by
      rw [← hsu_sq]
      field_simp
    have hlower :
        (1 / su ^ 3) * (2 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖h‖ ^ 2) ≤
        ∫ x, A x / (Real.sqrt (B x)) ^ 3
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      have h1 : (1 / su ^ 3) *
          (∫ x, A x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ≤
          (5 / (2 * su ^ 3)) *
            (∫ x, A x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) -
          (3 / (2 * su ^ 5)) *
            (∫ x, A x * B x
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
        have hstep := mul_le_mul_of_nonneg_left hAB_u₀ (by positivity : 0 ≤ 3 / (2 * su ^ 5))
        rw [← mul_assoc, hsu5] at hstep
        have hdiff : (5 / (2 * su ^ 3)) *
            (∫ x, A x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) -
            (3 / (2 * su ^ 3)) *
            (∫ x, A x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
            (1 / su ^ 3) *
            (∫ x, A x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
          ring
        linarith
      rw [← hA_int]
      exact h1.trans hint_le
    have hrpow_eq : ∀ {x : ℝ}, 0 ≤ x → (Real.sqrt x) ^ 3 = x ^ ((3 : ℝ) / 2) := by
      intro x hx
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have hsu3_eq : 1 / su ^ 3 = ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) / (5 : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp [su, u₀]
      rw [Real.sqrt_div (by norm_num), div_pow, hrpow_eq (by positivity),
        hrpow_eq (by positivity)]
      field_simp
    have hconst_eq :
        -(1 / 4) * ((1 / su ^ 3) * (2 / ((n : ℝ) * ((n : ℝ) + 2)) * ‖h‖ ^ 2)) =
        -strongConcavityConst n * ‖h‖ ^ 2 := by
      rw [hsu3_eq, strongConcavityConst_def]
      field_simp
      ring
    linarith

private theorem sphereSqrtObj_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    sphereSqrtObj n (WithLp.toLp 2 (fun i ↦ p (π i))) = sphereSqrtObj n p := by
  let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
  let fs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map f (fun x hx ↦ by simpa using hx)
  have hfs : Measurable fs := f.continuous.measurable.subtype_map _
  have hmap := f.map_uniformSphereMeasure
  rw [sphereSqrtObj_def, sphereSqrtObj_def]
  conv_rhs => rw [← hmap]
  rw [integral_map hfs.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  congr 1
  have hsum : (∑ i : Fin n, p i * ((fs x : EuclideanSpace ℝ (Fin n)) i) ^ 2) =
      ∑ i : Fin n, p (π i) * (x : EuclideanSpace ℝ (Fin n)) i ^ 2 := by
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [fs, f, LinearIsometryEquiv.piLpCongrLeft_apply]
  exact hsum.symm

/-- Quantitative quadratic upper bound for $F_n$ on the probability simplex $\Delta_{n-1}$:
for $n \ge 1$ and all $p \in \Delta_{n-1}$,
$F_n(p) \le \frac{1}{\sqrt{n}} - \frac{(n+4)^{3/2}}{4 \cdot 5^{3/2} n(n+2)}\|p - p_\star\|_2^2$. -/
theorem sphereSqrtObj_le_sub_norm_sq {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ simplex n) :
    sphereSqrtObj n p ≤
      1 / Real.sqrt n -
        (((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
          (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2))) *
          ‖p - simplexCenter n‖ ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ sphereSqrtObj n x + (strongConcavityConst n / 2) * ‖x‖ ^ 2
  have hconc : ConcaveOn ℝ (simplex n) G :=
    isStronglyConcaveOn_iff_concaveOn_add_norm_sq.mp (isStronglyConcaveOn_sphereSqrtObj hn)
  let P : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ WithLp.toLp 2 (fun i ↦ p ((Equiv.addRight k) i))
  have hP_mem : ∀ k : Fin n, P k ∈ simplex n := by
    intro k
    rw [mem_simplex_iff]
    refine ⟨fun i ↦ hp.1 _, ?_⟩
    simpa [P, hp.2] using Equiv.sum_comp (Equiv.addRight k) (fun i ↦ p i)
  have hG_P : ∀ k : Fin n, G (P k) = G p := by
    intro k
    have hF_eq : sphereSqrtObj n (P k) = sphereSqrtObj n p :=
      sphereSqrtObj_perm (Equiv.addRight k) p
    have hnorm_eq : ‖P k‖ = ‖p‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simpa [P, Real.norm_eq_abs, sq_abs] using
        Equiv.sum_comp (Equiv.addRight k) (fun i ↦ p i ^ 2)
    dsimp only [G]
    rw [hF_eq, hnorm_eq]
  have havg : (∑ k : Fin n, (n : ℝ)⁻¹ • P k) = simplexCenter n := by
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, P,
      smul_eq_mul, ← Finset.mul_sum, simplexCenter_apply]
    have hsum : (∑ k : Fin n, p ((Equiv.addRight k) i)) = 1 := by
      have h1 : (∑ k : Fin n, p ((Equiv.addRight k) i)) =
          ∑ k : Fin n, p ((Equiv.addLeft i) k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      rw [h1, Equiv.sum_comp (Equiv.addLeft i), hp.2]
    rw [hsum, mul_one]
  have hjensen := hconc.le_map_sum (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (p := P) (fun _ _ ↦ by positivity) (by simp [hn_ne]) (fun k _ ↦ hP_mem k)
  rw [havg] at hjensen
  simp only [smul_eq_mul, hG_P, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_ne, one_mul] at hjensen
  dsimp [G] at hjensen
  rw [sphereSqrtObj_simplexCenter hn] at hjensen
  have hnorm_sub := norm_sub_simplexCenter_sq hn hp
  have hconst : strongConcavityConst n / 2 =
      ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
        (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2)) := by
    rw [strongConcavityConst_def]
    field_simp
    ring
  rw [hconst] at hjensen
  rw [hnorm_sub]
  linarith

/-- Unique maximizer theorem for $F_n$ on $\Delta_{n-1}$: for $n \ge 1$ and $p \in \Delta_{n-1}$,
$F_n(p) = 1/\sqrt{n}$ if and only if $p = p_\star$. -/
theorem sphereSqrtObj_eq_one_div_sqrt_iff {n : ℕ} (hn : 1 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ simplex n) :
    sphereSqrtObj n p = 1 / Real.sqrt n ↔ p = simplexCenter n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sphereSqrtObj_simplexCenter hn⟩
  have hle := sphereSqrtObj_le_sub_norm_sq hn hp
  rw [h] at hle
  have hpos : 0 < ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
      (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2)) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hnorm_le : ‖p - simplexCenter n‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm_eq : ‖p - simplexCenter n‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

end Papers.arxiv_2610_06755
