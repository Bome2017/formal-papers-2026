module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26038.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bosonic Gaussian Permanent Representation and Wick Covariance Matching

Proves the bosonic complex Gaussian integral representation of the matrix permanent, the
Gaussian polynomial covariance-matching (Wick–Isserlis) principle for complex affine-linear
Gaussian variables, first and second moments of centered affine Gaussian variables, and the
Fubini boson reduction for two-point permanental characteristic polynomials of Gaussian
random matrices.

## Main declarations

* `Papers.«arxiv-2608.26038».stdComplexGaussianMeasure`,
  `Papers.«arxiv-2608.26038».stdComplexCoord`: standard complex Gaussian law on `ℝ × ℝ` and
  coordinate map `z(x, y) = (x + i y) / √2`.
* `Papers.«arxiv-2608.26038».permanent_eq_integral_gaussian`: bosonic complex Gaussian integral
  representation `Per(A) = ∫ ∏_j z̄_j (A z)_j`.
* `Papers.«arxiv-2608.26038».affineGaussianVar`,
  `Papers.«arxiv-2608.26038».integral_prod_affineGaussian_eq_of_cov`: Gaussian
  covariance-matching principle for products of complex affine-linear Gaussian variables.
* `Papers.«arxiv-2608.26038».integrable_affineGaussianVar_sub`,
  `Papers.«arxiv-2608.26038».integral_affineGaussianVar`,
  `Papers.«arxiv-2608.26038».integrable_centered_affineGaussianVar_mul`,
  `Papers.«arxiv-2608.26038».integral_centered_affineGaussianVar_mul`: first and second moments of
  centered affine-linear Gaussian variables.
* `Papers.«arxiv-2608.26038».integral_permCharPoly_mul_eq_boson`: Fubini boson reduction of
  `∫ H, P_H(μ₁) P_H(μ₂) ∂(gaussianEnsembleLaw β N)` for `1 ≤ N`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`):
* Section 1 (lines 141–164): GOE (`β = 1`) and GUE (`β = 2`) entry normalizations.
* Section 2 (lines 389–410): bosonic permanent integral representation, Wick–Isserlis covariance
  matching, and Fubini expectation reduction for `P_H(μ₁) P_H(μ₂)`.

-/

public section

noncomputable section

open Complex Matrix MeasureTheory Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real Topology Nat

namespace Papers.arxiv_2608_26038

/-! ### Basic Gaussian integrability and calculus helpers -/

private lemma integrable_exp_abs_mul_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; simp only [Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * x)]

private lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
  have h1 := Real.pow_div_factorial_le_exp x hx k
  rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_comm] at h1

private lemma integrable_pow_lin_mul_exp_lin {ι : Type*} [Fintype ι] (k : ℕ) (B₀ D₀ : ℝ)
    (B D : ι → ℝ) (hB₀ : 0 ≤ B₀) (hB : ∀ i, 0 ≤ B i) :
    Integrable (fun g : ι → ℝ ↦
      (B₀ + ∑ i : ι, B i * |g i|) ^ k * Real.exp (D₀ + ∑ i : ι, D i * |g i|))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let C : ℝ := (k.factorial : ℝ) * Real.exp (B₀ + D₀)
  refine ((Integrable.fintype_prod (μ := fun _ : ι ↦ gaussianReal 0 1) fun i ↦
      integrable_exp_abs_mul_gaussianReal (B i + D i)).const_mul C).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun g ↦ ?_)
  have hy : 0 ≤ B₀ + ∑ i : ι, B i * |g i| :=
    add_nonneg hB₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hB i) (abs_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy k) (Real.exp_pos _).le)]
  have hsum : B₀ + ∑ i : ι, B i * |g i| + (D₀ + ∑ i : ι, D i * |g i|) =
      (B₀ + D₀) + ∑ i : ι, (B i + D i) * |g i| := by
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  calc (B₀ + ∑ i : ι, B i * |g i|) ^ k * Real.exp (D₀ + ∑ i : ι, D i * |g i|)
    _ ≤ ((k.factorial : ℝ) * Real.exp (B₀ + ∑ i : ι, B i * |g i|)) *
        Real.exp (D₀ + ∑ i : ι, D i * |g i|) := by gcongr; exact pow_le_factorial_mul_exp hy k
    _ = C * ∏ i : ι, Real.exp ((B i + D i) * |g i|) := by
        dsimp [C]; rw [mul_assoc, ← Real.exp_add, hsum, Real.exp_add, ← mul_assoc, Real.exp_sum]

private lemma hasDerivAt_ofReal_cexp_add (c d : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * c + d))
      (c * Complex.exp ((x : ℂ) * c + d)) x := by
  simpa [mul_comm] using (((hasDerivAt_id x).ofReal_comp.mul_const c).add_const d).cexp

/-! ### Bosonic complex Gaussian representation of the matrix permanent -/

/-- Standard complex Gaussian probability measure on `ℝ × ℝ` (`N(0, 1) × N(0, 1)`). -/
def stdComplexGaussianMeasure : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Definitional expansion of `stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_def :
    stdComplexGaussianMeasure = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
  stdComplexGaussianMeasure.eq_1

instance isProbabilityMeasure_stdComplexGaussianMeasure :
    IsProbabilityMeasure stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def]; infer_instance

/-- Standard complex Gaussian coordinate `z(x, y) = (x + i y) / √2`. -/
def stdComplexCoord (p : ℝ × ℝ) : ℂ := ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ)

/-- Evaluation of `stdComplexCoord`. -/
@[simp]
theorem stdComplexCoord_apply (p : ℝ × ℝ) :
    stdComplexCoord p = ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ) :=
  stdComplexCoord.eq_1 p

private lemma continuous_stdComplexCoord : Continuous stdComplexCoord := by
  rw [funext stdComplexCoord.eq_1]; continuity

private lemma norm_stdComplexCoord_le (p : ℝ × ℝ) : ‖stdComplexCoord p‖ ≤ |p.1| + |p.2| := by
  rw [stdComplexCoord_apply, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
    ((norm_add_le _ _).trans (by simp [Complex.norm_real]))

private lemma norm_stdComplexCoord_pow_cexp_le (k : ℕ) (a : ℝ) (p : ℝ × ℝ) :
    ‖stdComplexCoord p‖ ^ k * Real.exp (a * (|p.1| + |p.2|)) ≤
      (k.factorial : ℝ) * (Real.exp ((1 + a) * |p.1|) * Real.exp ((1 + a) * |p.2|)) := by
  calc ‖stdComplexCoord p‖ ^ k * Real.exp (a * (|p.1| + |p.2|))
    _ ≤ (|p.1| + |p.2|) ^ k * Real.exp (a * (|p.1| + |p.2|)) := by
        gcongr; exact norm_stdComplexCoord_le p
    _ ≤ ((k.factorial : ℝ) * Real.exp (|p.1| + |p.2|)) * Real.exp (a * (|p.1| + |p.2|)) := by
        gcongr; exact pow_le_factorial_mul_exp (by positivity) k
    _ = (k.factorial : ℝ) * (Real.exp ((1 + a) * |p.1|) * Real.exp ((1 + a) * |p.2|)) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma integrable_stdComplexCoord_pow_exp_bound (k : ℕ) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      (k.factorial : ℝ) * (Real.exp ((1 + a) * |p.1|) * Real.exp ((1 + a) * |p.2|)))
      stdComplexGaussianMeasure := by
  rw [stdComplexGaussianMeasure_def]
  exact ((integrable_exp_abs_mul_gaussianReal (1 + a)).mul_prod
    (integrable_exp_abs_mul_gaussianReal (1 + a))).const_mul (k.factorial : ℝ)

private lemma integrable_stdComplexCoord_mul_pow_cexp (c : ℕ) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ c) *
        Complex.exp ((t : ℂ) * stdComplexCoord p)) stdComplexGaussianMeasure := by
  have hc : Continuous (fun p : ℝ × ℝ ↦
      (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ c) *
        Complex.exp ((t : ℂ) * stdComplexCoord p)) :=
    ((Complex.continuous_conj.comp continuous_stdComplexCoord).mul
      (continuous_stdComplexCoord.pow c)).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_stdComplexCoord))
  refine (integrable_stdComplexCoord_pow_exp_bound (c + 1) |t|).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, ← pow_succ', Complex.norm_exp]
  have hre : ((t : ℂ) * stdComplexCoord p).re ≤ |t| * (|p.1| + |p.2|) :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_stdComplexCoord_le p) (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)).trans
    (norm_stdComplexCoord_pow_cexp_le (c + 1) |t| p)

private lemma integral_conj_stdComplexCoord_mul_pow (c : ℕ) :
    ∫ p, starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ c ∂stdComplexGaussianMeasure =
      if c = 1 then 1 else 0 := by
  have hmgf : ∀ s t : ℝ,
      ∫ p, Complex.exp ((s : ℂ) * starRingEnd ℂ (stdComplexCoord p) + (t : ℂ) * stdComplexCoord p)
        ∂stdComplexGaussianMeasure = Complex.exp ((s : ℂ) * (t : ℂ)) := fun s t ↦ by
    rw [stdComplexGaussianMeasure_def]
    have hrew : (fun p : ℝ × ℝ ↦ Complex.exp ((s : ℂ) * starRingEnd ℂ (stdComplexCoord p) +
        (t : ℂ) * stdComplexCoord p)) = fun p : ℝ × ℝ ↦
        Complex.exp (((((s + t) / Real.sqrt 2 : ℝ) : ℂ)) * (p.1 : ℂ)) *
        Complex.exp ((Complex.I * (((t - s) / Real.sqrt 2 : ℝ) : ℂ)) * (p.2 : ℂ)) :=
      funext fun p ↦ by
      rw [← Complex.exp_add]; congr 1
      simp only [stdComplexCoord_apply, map_div₀, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, neg_mul]
      push_cast; field_simp; ring
    rw [hrew, integral_prod_mul
      (fun x : ℝ ↦ Complex.exp (((((s + t) / Real.sqrt 2 : ℝ) : ℂ)) * (x : ℂ)))
      (fun y : ℝ ↦ Complex.exp ((Complex.I * (((t - s) / Real.sqrt 2 : ℝ) : ℂ)) * (y : ℂ)))]
    have hm1 := complexMGF_id_gaussianReal (μ := 0) (v := 1) (((s + t) / Real.sqrt 2 : ℝ) : ℂ)
    have hm2 := complexMGF_id_gaussianReal (μ := 0) (v := 1)
      (Complex.I * (((t - s) / Real.sqrt 2 : ℝ) : ℂ))
    simp only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, NNReal.coe_one,
      Complex.ofReal_one, one_mul, zero_add] at hm1 hm2
    rw [hm1, hm2, ← Complex.exp_add]; congr 1
    have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast; simp only [div_pow, mul_pow, Complex.I_sq]; rw [hsq2]; ring
  have h1t : ∀ t : ℝ,
      ∫ p, starRingEnd ℂ (stdComplexCoord p) * Complex.exp ((t : ℂ) * stdComplexCoord p)
        ∂stdComplexGaussianMeasure = (t : ℂ) := fun t ↦ by
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
      (s := Metric.ball (0 : ℝ) 1) (bound := fun p : ℝ × ℝ ↦ (1 : ℕ).factorial *
        (Real.exp ((1 + (1 + |t|)) * |p.1|) * Real.exp ((1 + (1 + |t|)) * |p.2|)))
      (F' := fun s p ↦ starRingEnd ℂ (stdComplexCoord p) *
        Complex.exp ((s : ℂ) * starRingEnd ℂ (stdComplexCoord p) + (t : ℂ) * stdComplexCoord p))
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (.of_forall fun s ↦ (by continuity : Continuous fun p ↦ Complex.exp ((s : ℂ) *
        starRingEnd ℂ (stdComplexCoord p) + (t : ℂ) * stdComplexCoord p)).aestronglyMeasurable)
      ((integrable_stdComplexCoord_pow_exp_bound 0 |t|).mono'
        (by continuity : Continuous fun p ↦ Complex.exp ((0 : ℂ) *
          starRingEnd ℂ (stdComplexCoord p) + (t : ℂ) * stdComplexCoord p)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [Complex.norm_exp, Nat.factorial_zero, Nat.cast_one, one_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
          simp only [Complex.ofReal_zero, zero_mul, zero_add, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have := norm_stdComplexCoord_le p
          nlinarith [abs_nonneg t, abs_nonneg p.1, abs_nonneg p.2]))
      (by continuity : Continuous fun p ↦ starRingEnd ℂ (stdComplexCoord p) *
        Complex.exp ((0 : ℂ) * starRingEnd ℂ (stdComplexCoord p) +
          (t : ℂ) * stdComplexCoord p)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p s hs ↦ by
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        rw [norm_mul, Complex.norm_conj, Complex.norm_exp, ← pow_one ‖stdComplexCoord p‖]
        have hre : ((s : ℂ) * starRingEnd ℂ (stdComplexCoord p) +
            (t : ℂ) * stdComplexCoord p).re ≤ (1 + |t|) * (|p.1| + |p.2|) :=
          (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
            have h1 : |s| * ‖stdComplexCoord p‖ ≤ 1 * (|p.1| + |p.2|) :=
              mul_le_mul hs.le (norm_stdComplexCoord_le p) (norm_nonneg _) zero_le_one
            nlinarith [norm_stdComplexCoord_le p, abs_nonneg t]))
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)).trans
          (norm_stdComplexCoord_pow_cexp_le 1 (1 + |t|) p))
      (integrable_stdComplexCoord_pow_exp_bound 1 (1 + |t|))
      (Filter.Eventually.of_forall fun p s _ ↦
        hasDerivAt_ofReal_cexp_add (starRingEnd ℂ (stdComplexCoord p))
          ((t : ℂ) * stdComplexCoord p) s)).2
    have hdL : HasDerivAt (fun s : ℝ ↦ ∫ p, Complex.exp ((s : ℂ) *
        starRingEnd ℂ (stdComplexCoord p) + (t : ℂ) * stdComplexCoord p)
        ∂stdComplexGaussianMeasure)
        (∫ p, starRingEnd ℂ (stdComplexCoord p) * Complex.exp ((t : ℂ) * stdComplexCoord p)
          ∂stdComplexGaussianMeasure) 0 := by simpa using hd
    rw [show (fun s : ℝ ↦ ∫ p, Complex.exp ((s : ℂ) * starRingEnd ℂ (stdComplexCoord p) +
        (t : ℂ) * stdComplexCoord p) ∂stdComplexGaussianMeasure) =
        fun s : ℝ ↦ Complex.exp ((s : ℂ) * (t : ℂ)) from funext fun s ↦ hmgf s t] at hdL
    exact hdL.unique (by simpa using hasDerivAt_ofReal_cexp_add (t : ℂ) 0 0)
  have hind : ∀ k : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      (∫ p, (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ k) *
        Complex.exp ((t : ℂ) * stdComplexCoord p) ∂stdComplexGaussianMeasure) =
      if k = 0 then (t : ℂ) else if k = 1 then 1 else 0 := by
    intro k; induction k with
    | zero => intro t _; simpa using h1t t
    | succ k ih =>
      intro t ht
      have hdL : HasDerivAt (fun s : ℝ ↦
          ∫ p, (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ k) *
            Complex.exp ((s : ℂ) * stdComplexCoord p) ∂stdComplexGaussianMeasure)
          (∫ p, (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ (k + 1)) *
            Complex.exp ((t : ℂ) * stdComplexCoord p) ∂stdComplexGaussianMeasure) t :=
        (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t)
          (s := Metric.ball (0 : ℝ) 1)
          (bound := fun p : ℝ × ℝ ↦ ((k + 2).factorial : ℝ) *
            (Real.exp ((1 + 1) * |p.1|) * Real.exp ((1 + 1) * |p.2|)))
          (F' := fun s p ↦ (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ (k + 1)) *
            Complex.exp ((s : ℂ) * stdComplexCoord p))
          (Metric.isOpen_ball.mem_nhds ht)
          (.of_forall fun s ↦ (by continuity : Continuous fun p ↦
            (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ k) *
              Complex.exp ((s : ℂ) * stdComplexCoord p)).aestronglyMeasurable)
          (integrable_stdComplexCoord_mul_pow_cexp k t)
          (by continuity : Continuous fun p ↦
            (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ (k + 1)) *
              Complex.exp ((t : ℂ) * stdComplexCoord p)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p s hs ↦ by
            simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
            rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, ← pow_succ', Complex.norm_exp]
            have hre : ((s : ℂ) * stdComplexCoord p).re ≤ 1 * (|p.1| + |p.2|) :=
              (Complex.re_le_norm _).trans (by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul hs.le (norm_stdComplexCoord_le p) (norm_nonneg _) zero_le_one)
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)).trans
              (norm_stdComplexCoord_pow_cexp_le (k + 2) 1 p))
          (integrable_stdComplexCoord_pow_exp_bound (k + 2) 1)
          (Filter.Eventually.of_forall fun p s _ ↦ by
            have hce := (hasDerivAt_ofReal_cexp_add (stdComplexCoord p) 0 s).const_mul
              (starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ k)
            simp only [add_zero] at hce; convert hce using 1; rw [pow_succ]; ring)).2
      have hdR : HasDerivAt (fun s : ℝ ↦ if k = 0 then (s : ℂ) else if k = 1 then 1 else 0)
          (if k + 1 = 0 then (t : ℂ) else if k + 1 = 1 then 1 else 0) t := by
        rcases k with _ | _ | k
        · simpa using (hasDerivAt_id t).ofReal_comp
        · simpa using hasDerivAt_const t (1 : ℂ)
        · simpa using hasDerivAt_const t (0 : ℂ)
      exact (hdL.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ ih s hs).symm).unique hdR
  have h0 := hind c 0 (Metric.mem_ball_self zero_lt_one)
  rcases c with _ | _ | c <;> simpa using h0

/-- Bosonic complex Gaussian integral representation of the permanent of any finite complex
matrix `A`: `Per(A) = ∫ ∏_j z̄_j (A z)_j` under i.i.d. standard complex Gaussians `z_j`. -/
theorem permanent_eq_integral_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    Matrix.permanent A =
      ∫ w : ι → ℝ × ℝ, ∏ j : ι,
        starRingEnd ℂ (stdComplexCoord (w j)) * ∑ k : ι, A j k * stdComplexCoord (w k)
          ∂(Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure) := by
  have hexp : ∀ w : ι → ℝ × ℝ,
      (∏ j : ι, starRingEnd ℂ (stdComplexCoord (w j)) * ∑ k : ι, A j k * stdComplexCoord (w k)) =
        ∑ f : ι → ι, (∏ j : ι, A j (f j)) * ∏ i : ι, (starRingEnd ℂ (stdComplexCoord (w i)) *
          stdComplexCoord (w i) ^ (Finset.univ.filter fun j ↦ f j = i).card) := fun w ↦ by
    rw [Finset.prod_mul_distrib, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← mul_assoc,
      mul_comm (∏ j : ι, starRingEnd ℂ (stdComplexCoord (w j))), mul_assoc]
    congr 1; rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := f)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc ∏ j ∈ Finset.univ.filter (fun j ↦ f j = i), stdComplexCoord (w (f j))
      _ = ∏ _j ∈ Finset.univ.filter (fun j ↦ f j = i), stdComplexCoord (w i) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      _ = stdComplexCoord (w i) ^ (Finset.univ.filter fun j ↦ f j = i).card := Finset.prod_const _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun f _ ↦
    (Integrable.fintype_prod (μ := fun _ : ι ↦ stdComplexGaussianMeasure)
      (f := fun i p ↦ starRingEnd ℂ (stdComplexCoord p) *
        stdComplexCoord p ^ (Finset.univ.filter fun j ↦ f j = i).card)
      fun i ↦ by simpa using integrable_stdComplexCoord_mul_pow_cexp _ 0).const_mul _]
  have hsum_eq : ∑ f : ι → ι, ∫ w : ι → ℝ × ℝ,
      (∏ j : ι, A j (f j)) * ∏ i : ι, (starRingEnd ℂ (stdComplexCoord (w i)) *
        stdComplexCoord (w i) ^ (Finset.univ.filter fun j ↦ f j = i).card)
      ∂(Measure.pi fun _ : ι ↦ stdComplexGaussianMeasure) =
      ∑ f : ι → ι, if Function.Bijective f then ∏ j : ι, A j (f j) else 0 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (μ := fun _ : ι ↦ stdComplexGaussianMeasure) (fun i p ↦ starRingEnd ℂ (stdComplexCoord p) *
        stdComplexCoord p ^ (Finset.univ.filter fun j ↦ f j = i).card)]
    by_cases hsurj : Function.Surjective f
    · have hf : Function.Bijective f := Finite.surjective_iff_bijective.mp hsurj
      simp only [hf, ↓reduceIte]
      have hprod1 : (∏ i : ι, ∫ p, starRingEnd ℂ (stdComplexCoord p) *
          stdComplexCoord p ^ (Finset.univ.filter fun j ↦ f j = i).card
            ∂stdComplexGaussianMeasure) = 1 := Finset.prod_eq_one fun i _ ↦ by
        obtain ⟨j₀, hj₀, huniq⟩ := hf.existsUnique i
        have hcard : (Finset.univ.filter fun j ↦ f j = i).card = 1 := by
          rw [Finset.card_eq_one]; refine ⟨j₀, ?_⟩; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ huniq j h, fun h ↦ h ▸ hj₀⟩
        rw [hcard, integral_conj_stdComplexCoord_mul_pow]; simp only [↓reduceIte]
      rw [hprod1, mul_one]
    · have hf : ¬ Function.Bijective f := fun h ↦ hsurj h.2
      simp only [hf, ↓reduceIte]
      rw [Function.Surjective, not_forall] at hsurj
      obtain ⟨i₀, hi₀⟩ := hsurj; rw [not_exists] at hi₀
      have hcard0 : (Finset.univ.filter fun j ↦ f j = i₀).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ ↦ hi₀ j
      have hzero : (∏ i : ι, ∫ p, starRingEnd ℂ (stdComplexCoord p) *
          stdComplexCoord p ^ (Finset.univ.filter fun j ↦ f j = i).card
            ∂stdComplexGaussianMeasure) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [hcard0, integral_conj_stdComplexCoord_mul_pow]; simp only [zero_ne_one, ↓reduceIte]
      rw [hzero, mul_zero]
  rw [hsum_eq, ← Finset.sum_filter, ← Matrix.permanent_transpose, Matrix.permanent]
  refine Finset.sum_bij (fun (σ : Equiv.Perm ι) _ ↦ (σ : ι → ι))
    (fun (σ : Equiv.Perm ι) _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun (σ₁ : Equiv.Perm ι) _ (σ₂ : Equiv.Perm ι) _ h ↦ DFunLike.coe_injective h)
    (fun (f : ι → ι) hf ↦
      ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)
    (fun (σ : Equiv.Perm ι) _ ↦ by simp [Matrix.transpose_apply])

/-! ### Gaussian polynomial covariance-matching (Wick–Isserlis) principle -/

/-- Complex affine-linear combination `μ₀ + ∑_i c_i g_i` of real Gaussian variables `g_i`. -/
def affineGaussianVar {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) (g : ι → ℝ) : ℂ :=
  μ₀ + ∑ i : ι, c i * (g i : ℂ)

/-- Evaluation of `affineGaussianVar`. -/
@[simp]
theorem affineGaussianVar_apply {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) (g : ι → ℝ) :
    affineGaussianVar μ₀ c g = μ₀ + ∑ i : ι, c i * (g i : ℂ) :=
  affineGaussianVar.eq_1 μ₀ c g

private lemma continuous_affineGaussianVar {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) :
    Continuous (affineGaussianVar μ₀ c) := by
  rw [funext (affineGaussianVar.eq_1 μ₀ c)]; continuity

private lemma norm_affineGaussianVar_le {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) (g : ι → ℝ) :
    ‖affineGaussianVar μ₀ c g‖ ≤ ‖μ₀‖ + ∑ i : ι, ‖c i‖ * |g i| := by
  rw [affineGaussianVar_apply]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma integral_cexp_sum_affineGaussian {γ κ : Type*} [Fintype γ] [Fintype κ]
    (m : κ → ℂ) (d : κ → γ → ℂ) (u : κ → ℂ) :
    ∫ g : γ → ℝ, Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g)
        ∂(Measure.pi fun _ : γ ↦ gaussianReal 0 1) =
      Complex.exp ((∑ b : κ, u b * m b) +
        (1 / 2 : ℂ) * ∑ a : κ, ∑ b : κ, u a * u b * ∑ i : γ, d a i * d b i) := by
  classical
  have hexp : ∀ g : γ → ℝ,
      Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g) =
        Complex.exp (∑ b : κ, u b * m b) *
          ∏ i : γ, Complex.exp ((∑ b : κ, u b * d b i) * (g i : ℂ)) := fun g ↦ by
    rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    simp_rw [affineGaussianVar_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
  simp_rw [hexp]; rw [integral_const_mul, integral_fintype_prod_eq_prod
    (μ := fun _ : γ ↦ gaussianReal 0 1)
    (fun i (y : ℝ) ↦ Complex.exp ((∑ b : κ, u b * d b i) * (y : ℂ)))]
  have hmgf : ∀ i : γ,
      (∫ y : ℝ, Complex.exp ((∑ b : κ, u b * d b i) * (y : ℂ)) ∂(gaussianReal 0 1)) =
        Complex.exp ((∑ b : κ, u b * d b i) ^ 2 / 2) := fun i ↦ by
    simpa [complexMGF] using complexMGF_id_gaussianReal (μ := 0) (v := 1) (∑ b : κ, u b * d b i)
  simp_rw [hmgf, ← Complex.exp_sum, ← Complex.exp_add]; congr 2
  have hsq : ∑ i : γ, (∑ b : κ, u b * d b i) ^ 2 =
      ∑ a : κ, ∑ b : κ, u a * u b * ∑ i : γ, d a i * d b i := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← Finset.sum_div, hsq]; ring

private lemma hasDerivAt_integral_prod_mul_cexp_affine {γ κ : Type*} [Fintype γ] [Fintype κ]
    [DecidableEq κ] (m : κ → ℂ) (d : κ → γ → ℂ) (s : Finset κ) (a₀ : κ) (ha₀ : a₀ ∉ s)
    (u : κ → ℂ) :
    HasDerivAt (fun v : ℝ ↦
      ∫ g : γ → ℝ, (∏ a ∈ s, affineGaussianVar (m a) (d a) g) *
        Complex.exp (∑ b : κ, (u b + if b = a₀ then (v : ℂ) else 0) *
          affineGaussianVar (m b) (d b) g) ∂(Measure.pi fun _ : γ ↦ gaussianReal 0 1))
      (∫ g : γ → ℝ, (∏ a ∈ insert a₀ s, affineGaussianVar (m a) (d a) g) *
        Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g)
          ∂(Measure.pi fun _ : γ ↦ gaussianReal 0 1)) 0 := by
  let B₀ : ℝ := ∑ a : κ, ‖m a‖
  let B : γ → ℝ := fun i ↦ ∑ a : κ, ‖d a i‖
  let D₀ : ℝ := ∑ b : κ, (‖u b‖ + 1) * ‖m b‖
  let D : γ → ℝ := fun i ↦ ∑ b : κ, (‖u b‖ + 1) * ‖d b i‖
  have hL_le : ∀ (a : κ) (g : γ → ℝ),
      ‖affineGaussianVar (m a) (d a) g‖ ≤ B₀ + ∑ i : γ, B i * |g i| := fun a g ↦
    (norm_affineGaussianVar_le (m a) (d a) g).trans (add_le_add
      (Finset.single_le_sum (fun b _ ↦ norm_nonneg (m b)) (Finset.mem_univ a))
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun b _ ↦ norm_nonneg (d b i)) (Finset.mem_univ a))
        (abs_nonneg _)))
  have hexp_le : ∀ (v : ℝ) (hv : |v| < 1) (g : γ → ℝ),
      ‖Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g) *
        Complex.exp ((v : ℂ) * affineGaussianVar (m a₀) (d a₀) g)‖ ≤
          Real.exp (D₀ + ∑ i : γ, D i * |g i|) := fun v hv g ↦ by
    rw [← Complex.exp_add, Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    have hre_eq : ((∑ b : κ, u b * affineGaussianVar (m b) (d b) g) +
        (v : ℂ) * affineGaussianVar (m a₀) (d a₀) g).re =
        (∑ b : κ, (u b + if b = a₀ then (v : ℂ) else 0) *
          affineGaussianVar (m b) (d b) g).re := by
      congr 1; simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hre_eq]
    calc (∑ b : κ, (u b + if b = a₀ then (v : ℂ) else 0) * affineGaussianVar (m b) (d b) g).re
      _ ≤ ∑ b : κ, (‖u b‖ + 1) * ‖affineGaussianVar (m b) (d b) g‖ :=
          (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ by
            rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
            split_ifs
            · simpa [Complex.norm_real] using hv.le
            · simp))
      _ ≤ ∑ b : κ, (‖u b‖ + 1) * (‖m b‖ + ∑ i : γ, ‖d b i‖ * |g i|) :=
          Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left (norm_affineGaussianVar_le _ _ _) (by positivity)
      _ = D₀ + ∑ i : γ, D i * |g i| := by
          dsimp [D₀, D]; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            ring)
  have hrew : ∀ (v : ℝ) (g : γ → ℝ), (∏ a ∈ s, affineGaussianVar (m a) (d a) g) *
      Complex.exp (∑ b : κ, (u b + if b = a₀ then (v : ℂ) else 0) *
        affineGaussianVar (m b) (d b) g) =
      ((∏ a ∈ s, affineGaussianVar (m a) (d a) g) *
        Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g)) *
          Complex.exp ((v : ℂ) * affineGaussianVar (m a₀) (d a₀) g) := fun v g ↦ by
    rw [mul_assoc, ← Complex.exp_add]; congr 2
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hcont : ∀ (t' : Finset κ) (v : ℝ), Continuous (fun g : γ → ℝ ↦
      ((∏ a ∈ t', affineGaussianVar (m a) (d a) g) *
        Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g)) *
          Complex.exp ((v : ℂ) * affineGaussianVar (m a₀) (d a₀) g)) := fun t' v ↦
    ((continuous_finsetProd _ fun a _ ↦ continuous_affineGaussianVar _ _).mul
      (Complex.continuous_exp.comp (continuous_finsetSum _ fun b _ ↦
        continuous_const.mul (continuous_affineGaussianVar _ _)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_affineGaussianVar _ _)))
  simp_rw [hrew]
  simpa using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1) (bound := fun g : γ → ℝ ↦
      (B₀ + ∑ i : γ, B i * |g i|) ^ (s.card + 1) * Real.exp (D₀ + ∑ i : γ, D i * |g i|))
    (F := fun (v : ℝ) (g : γ → ℝ) ↦ ((∏ a ∈ s, affineGaussianVar (m a) (d a) g) *
      Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g)) *
        Complex.exp ((v : ℂ) * affineGaussianVar (m a₀) (d a₀) g))
    (F' := fun (v : ℝ) (g : γ → ℝ) ↦ ((∏ a ∈ insert a₀ s, affineGaussianVar (m a) (d a) g) *
      Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g)) *
        Complex.exp ((v : ℂ) * affineGaussianVar (m a₀) (d a₀) g))
    (Metric.ball_mem_nhds 0 zero_lt_one) (.of_forall fun v ↦ (hcont s v).aestronglyMeasurable)
    ((integrable_pow_lin_mul_exp_lin s.card B₀ D₀ B D (by positivity)
        (fun _ ↦ by positivity)).mono' ((hcont s 0).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun g ↦ by
        rw [norm_mul, norm_mul, mul_assoc, ← norm_mul]
        refine mul_le_mul ((Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀
          (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hL_le a g).trans_eq (Finset.prod_const _)))
          (hexp_le 0 (by simp) g) (norm_nonneg _) (by positivity)))
    (hcont (insert a₀ s) 0).aestronglyMeasurable (Filter.Eventually.of_forall fun g v hv ↦ by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
      rw [Finset.prod_insert ha₀, mul_assoc _ (Complex.exp _) (Complex.exp _), norm_mul, norm_mul]
      refine mul_le_mul ?_ (hexp_le v hv g) (norm_nonneg _) (by positivity)
      calc ‖affineGaussianVar (m a₀) (d a₀) g‖ * ‖∏ a ∈ s, affineGaussianVar (m a) (d a) g‖
        _ ≤ (B₀ + ∑ i : γ, B i * |g i|) * (B₀ + ∑ i : γ, B i * |g i|) ^ s.card :=
            mul_le_mul (hL_le a₀ g) ((Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀
              (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hL_le a g).trans_eq (Finset.prod_const _)))
              (norm_nonneg _) (by positivity)
        _ = (B₀ + ∑ i : γ, B i * |g i|) ^ (s.card + 1) := (pow_succ' _ _).symm)
    (integrable_pow_lin_mul_exp_lin (s.card + 1) B₀ D₀ B D (by positivity)
      (fun _ ↦ by positivity))
    (Filter.Eventually.of_forall fun g v _ ↦ by
      have hce := (hasDerivAt_ofReal_cexp_add (affineGaussianVar (m a₀) (d a₀) g) 0 v).const_mul
        ((∏ a ∈ s, affineGaussianVar (m a) (d a) g) *
          Complex.exp (∑ b : κ, u b * affineGaussianVar (m b) (d b) g))
      simp only [add_zero] at hce; convert hce using 1; rw [Finset.prod_insert ha₀]; ring)).2

private lemma integral_prod_mul_cexp_affineGaussian_eq {ι ι' κ : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] {μ₀ μ₀' : κ → ℂ} {c : κ → ι → ℂ} {c' : κ → ι' → ℂ}
    (hmean : ∀ a, μ₀ a = μ₀' a)
    (hcov : ∀ a b, ∑ i : ι, c a i * c b i = ∑ i : ι', c' a i * c' b i)
    (s : Finset κ) (t : κ → ℂ) :
    ∫ g : ι → ℝ, (∏ a ∈ s, affineGaussianVar (μ₀ a) (c a) g) *
        Complex.exp (∑ b : κ, t b * affineGaussianVar (μ₀ b) (c b) g)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ g' : ι' → ℝ, (∏ a ∈ s, affineGaussianVar (μ₀' a) (c' a) g') *
        Complex.exp (∑ b : κ, t b * affineGaussianVar (μ₀' b) (c' b) g')
          ∂(Measure.pi fun _ : ι' ↦ gaussianReal 0 1) := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    rw [integral_cexp_sum_affineGaussian μ₀ c t, integral_cexp_sum_affineGaussian μ₀' c' t]
    simp_rw [hmean, hcov]
  | @insert a₀ s ha₀ ih =>
    have heq_fn : (fun u : ℝ ↦
        ∫ g : ι → ℝ, (∏ a ∈ s, affineGaussianVar (μ₀ a) (c a) g) *
          Complex.exp (∑ b : κ, (t b + if b = a₀ then (u : ℂ) else 0) *
            affineGaussianVar (μ₀ b) (c b) g) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) =
        fun u : ℝ ↦
        ∫ g' : ι' → ℝ, (∏ a ∈ s, affineGaussianVar (μ₀' a) (c' a) g') *
          Complex.exp (∑ b : κ, (t b + if b = a₀ then (u : ℂ) else 0) *
            affineGaussianVar (μ₀' b) (c' b) g') ∂(Measure.pi fun _ : ι' ↦ gaussianReal 0 1) :=
      funext fun u ↦ ih (fun b ↦ t b + if b = a₀ then (u : ℂ) else 0)
    calc _ = deriv (fun u : ℝ ↦
            ∫ g : ι → ℝ, (∏ a ∈ s, affineGaussianVar (μ₀ a) (c a) g) *
              Complex.exp (∑ b : κ, (t b + if b = a₀ then (u : ℂ) else 0) *
                affineGaussianVar (μ₀ b) (c b) g)
                  ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) 0 :=
          (hasDerivAt_integral_prod_mul_cexp_affine μ₀ c s a₀ ha₀ t).deriv.symm
      _ = deriv (fun u : ℝ ↦
            ∫ g' : ι' → ℝ, (∏ a ∈ s, affineGaussianVar (μ₀' a) (c' a) g') *
              Complex.exp (∑ b : κ, (t b + if b = a₀ then (u : ℂ) else 0) *
                affineGaussianVar (μ₀' b) (c' b) g')
                  ∂(Measure.pi fun _ : ι' ↦ gaussianReal 0 1)) 0 :=
          congrArg (deriv · 0) heq_fn
      _ = _ := (hasDerivAt_integral_prod_mul_cexp_affine μ₀' c' s a₀ ha₀ t).deriv

/-- Gaussian polynomial covariance-matching (Wick–Isserlis) principle: if two finite families of
complex affine-linear combinations of independent standard normal real variables have equal means
and equal bilinear covariances, then the expectations of their products coincide. -/
theorem integral_prod_affineGaussian_eq_of_cov {ι ι' κ : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] {μ₀ μ₀' : κ → ℂ} {c : κ → ι → ℂ} {c' : κ → ι' → ℂ}
    (hmean : ∀ a, μ₀ a = μ₀' a)
    (hcov : ∀ a b, ∑ i : ι, c a i * c b i = ∑ i : ι', c' a i * c' b i) :
    ∫ g : ι → ℝ, ∏ a : κ, affineGaussianVar (μ₀ a) (c a) g
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ g' : ι' → ℝ, ∏ a : κ, affineGaussianVar (μ₀' a) (c' a) g'
        ∂(Measure.pi fun _ : ι' ↦ gaussianReal 0 1) := by
  classical
  simpa using integral_prod_mul_cexp_affineGaussian_eq hmean hcov Finset.univ (fun _ ↦ 0)

/-! ### First and second moments of centered affine Gaussian variables -/

private lemma integrable_affineGaussian_linear_term {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (i : ι) :
    Integrable (fun g : ι → ℝ ↦ c i * (g i : ℂ)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simpa using (Complex.ofRealCLM.integrable_comp (integrable_comp_eval
    (μ := fun _ : ι ↦ gaussianReal 0 1) ((memLp_id_gaussianReal 1).integrable le_rfl))).const_mul
    (c i)

/-- Integrability of `affineGaussianVar μ₀ c - μ₀` under the standard Gaussian product law. -/
theorem integrable_affineGaussianVar_sub {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) :
    Integrable (fun g : ι → ℝ ↦ affineGaussianVar μ₀ c g - μ₀)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simp only [affineGaussianVar_apply, add_sub_cancel_left]
  exact integrable_finsetSum _ fun i _ ↦ integrable_affineGaussian_linear_term c i

/-- Expectation `𝔼[affineGaussianVar μ₀ c] = μ₀` under the standard Gaussian product law. -/
theorem integral_affineGaussianVar {ι : Type*} [Fintype ι] (μ₀ : ℂ) (c : ι → ℂ) :
    ∫ g : ι → ℝ, affineGaussianVar μ₀ c g ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = μ₀ := by
  have hy0 : (∫ y : ℝ, (y : ℂ) ∂(gaussianReal 0 1)) = 0 := by
    rw [integral_complex_ofReal, integral_id_gaussianReal, Complex.ofReal_zero]
  have hterm : ∀ i : ι,
      ∫ g : ι → ℝ, c i * (g i : ℂ) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := fun i ↦ by
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1)
      (f := fun y : ℝ ↦ (y : ℂ)) (by fun_prop), hy0, mul_zero]
  simp_rw [affineGaussianVar_apply]
  rw [integral_add (integrable_const _)
      (integrable_finsetSum _ fun i _ ↦ integrable_affineGaussian_linear_term c i),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ ↦ integrable_affineGaussian_linear_term c i]
  simp [hterm]

private lemma integrable_affineGaussian_term {ι : Type*} [Fintype ι]
    (c₁ c₂ : ι → ℂ) (p : ι × ι) :
    Integrable (fun g : ι → ℝ ↦ c₁ p.1 * c₂ p.2 * ((g p.1 : ℂ) * (g p.2 : ℂ)))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simpa [Function.comp_def, mul_assoc] using (Complex.ofRealCLM.integrable_comp
    (((memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) p.1)).integrable_mul
      ((memLp_id_gaussianReal 2).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) p.2))
      (p := 2) (q := 2))).const_mul (c₁ p.1 * c₂ p.2)

private lemma centered_affineGaussianVar_mul_eq {ι : Type*} [Fintype ι]
    (μ₁ μ₂ : ℂ) (c₁ c₂ : ι → ℂ) (g : ι → ℝ) :
    (affineGaussianVar μ₁ c₁ g - μ₁) * (affineGaussianVar μ₂ c₂ g - μ₂) =
      ∑ p : ι × ι, c₁ p.1 * c₂ p.2 * ((g p.1 : ℂ) * (g p.2 : ℂ)) := by
  rw [affineGaussianVar_apply, affineGaussianVar_apply, add_sub_cancel_left,
    add_sub_cancel_left, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Integrability of the product of two centered affine-linear Gaussian variables. -/
theorem integrable_centered_affineGaussianVar_mul {ι : Type*} [Fintype ι]
    (μ₁ μ₂ : ℂ) (c₁ c₂ : ι → ℂ) :
    Integrable (fun g : ι → ℝ ↦ (affineGaussianVar μ₁ c₁ g - μ₁) *
      (affineGaussianVar μ₂ c₂ g - μ₂)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simp_rw [centered_affineGaussianVar_mul_eq]
  exact integrable_finsetSum _ fun p _ ↦ integrable_affineGaussian_term c₁ c₂ p

/-- Covariance `𝔼[(X₁ - μ₁)(X₂ - μ₂)] = ∑_i c₁(i) c₂(i)` of two affine Gaussian variables. -/
theorem integral_centered_affineGaussianVar_mul {ι : Type*} [Fintype ι]
    (μ₁ μ₂ : ℂ) (c₁ c₂ : ι → ℂ) :
    ∫ g : ι → ℝ, (affineGaussianVar μ₁ c₁ g - μ₁) * (affineGaussianVar μ₂ c₂ g - μ₂)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = ∑ i : ι, c₁ i * c₂ i := by
  classical
  have hy0 : (∫ y : ℝ, (y : ℂ) ∂(gaussianReal 0 1)) = 0 := by
    rw [integral_complex_ofReal, integral_id_gaussianReal, Complex.ofReal_zero]
  have hy2 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  simp_rw [centered_affineGaussianVar_mul_eq]
  rw [integral_finsetSum _ fun p _ ↦ integrable_affineGaussian_term c₁ c₂ p,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
  · simp_rw [← sq, ← Complex.ofReal_pow, integral_const_mul]
    rw [integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (i := i)
      (f := fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ)) (by fun_prop), integral_complex_ofReal, hy2,
      Complex.ofReal_one, mul_one]
  · intro j _ hji
    have hprod : (fun g : ι → ℝ ↦ c₁ i * c₂ j * ((g i : ℂ) * (g j : ℂ))) =
        fun g : ι → ℝ ↦ ∏ k : ι,
          if k = i then c₁ i * c₂ j * (g k : ℂ) else if k = j then (g k : ℂ) else 1 :=
      funext fun g ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
      have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
          if k = i then c₁ i * c₂ j * (g k : ℂ) else if k = j then (g k : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          simp only [Finset.mem_erase] at hk; simp [hk.2.1, hk.1]
      simp only [↓reduceIte, hji, hrest, mul_one]; ring
    rw [hprod, integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ gaussianReal 0 1)
      (fun k (y : ℝ) ↦ if k = i then c₁ i * c₂ j * (y : ℂ) else if k = j then (y : ℂ) else 1)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [integral_const_mul, hy0])
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### Shared bounds and boson Fubini reduction for two-point permanental polynomials -/

private def bosonPairProd (β N : ℕ) (μ₁ μ₂ : ℂ) (g : Fin N × Fin N → ℝ)
    (w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) : ℂ :=
  ∏ p : Fin N × Fin 2,
    if p.2 = 0 then
      μ₁ * stdComplexCoord (w.1 p.1) -
        ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble β N g p.1 k * stdComplexCoord (w.1 k)
    else
      μ₂ * stdComplexCoord (w.2 p.1) -
        ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble β N g p.1 k * stdComplexCoord (w.2 k)

private lemma integrable_boson_ensemble_prod {β N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) :
    Integrable (fun x : (Fin N × Fin N → ℝ) × ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) ↦
      (∏ j : Fin N, starRingEnd ℂ (stdComplexCoord (x.2.1 j)) *
        starRingEnd ℂ (stdComplexCoord (x.2.2 j))) * bosonPairProd β N μ₁ μ₂ x.1 x.2)
      ((Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1).prod
        ((Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure).prod
          (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure))) := by
  let zB (w : Fin N → ℝ × ℝ) : ℝ := 1 + ∑ j : Fin N, (|(w j).1| + |(w j).2|)
  let hB (g : Fin N × Fin N → ℝ) : ℝ := 1 + ∑ p : Fin N × Fin N, 4 * |g p|
  let C : ℝ := 2 * (1 + ‖μ₁‖ + ‖μ₂‖)
  have hm_ens : ∀ j k : Fin N, Continuous
      (fun g : Fin N × Fin N → ℝ ↦ TauCeti.Probability.gaussianEnsemble β N g j k) := fun j k ↦ by
    simp_rw [TauCeti.Probability.gaussianEnsemble_apply]; split_ifs <;> continuity
  have hz1 : ∀ w, 1 ≤ zB w := fun w ↦ by
    have := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
      fun j _ ↦ add_nonneg (abs_nonneg (w j).1) (abs_nonneg (w j).2)
    dsimp [zB]; linarith
  have hzn : ∀ w j, ‖stdComplexCoord (w j)‖ ≤ zB w := fun w j ↦
    (norm_stdComplexCoord_le (w j)).trans ((Finset.single_le_sum
      (f := fun j ↦ |(w j).1| + |(w j).2|) (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans
      (by dsimp [zB]; linarith))
  have hh1 : ∀ g, 1 ≤ hB g := fun g ↦ by
    have := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N × Fin N)))
      fun p _ ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg (g p))
    dsimp [hB]; linarith
  have hrow_sum : ∀ g j,
      ∑ k : Fin N, ‖TauCeti.Probability.gaussianEnsemble β N g j k‖ ≤ hB g := fun g j ↦ by
    have hentry : ∀ k : Fin N,
        ‖TauCeti.Probability.gaussianEnsemble β N g j k‖ ≤ 2 * (|g (j, k)| + |g (k, j)|) :=
      fun k ↦ by
        rw [TauCeti.Probability.gaussianEnsemble_apply, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine (mul_le_of_le_one_left (norm_nonneg _)
          (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN)))).trans ?_
        have hsq2 : Real.sqrt 2 ≤ 2 :=
          (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans
            (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        split_ifs with hβ hjk hlt hjk' hlt'
        · subst hjk; simp only [Complex.norm_real, norm_mul, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
          nlinarith [abs_nonneg (g (j, j))]
        · simp only [Complex.norm_real, Real.norm_eq_abs]
          linarith [abs_nonneg (g (j, k)), abs_nonneg (g (k, j))]
        · simp only [Complex.norm_real, Real.norm_eq_abs]
          linarith [abs_nonneg (g (j, k)), abs_nonneg (g (k, j))]
        · subst hjk'; simp only [Complex.norm_real, Real.norm_eq_abs]
          linarith [abs_nonneg (g (j, j))]
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          refine (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
            ((norm_add_le _ _).trans ?_)
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
          linarith [abs_nonneg (g (j, k)), abs_nonneg (g (k, j))]
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          refine (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
            ((norm_sub_le _ _).trans ?_)
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
          linarith [abs_nonneg (g (k, j)), abs_nonneg (g (j, k))]
    have hrow : (∑ k : Fin N, 2 * |g (j, k)|) ≤ ∑ p : Fin N × Fin N, 2 * |g p| := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun r : Fin N ↦ ∑ c : Fin N, 2 * |g (r, c)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)
    have hcol : (∑ k : Fin N, 2 * |g (k, j)|) ≤ ∑ p : Fin N × Fin N, 2 * |g p| := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun c : Fin N ↦ ∑ r : Fin N, 2 * |g (r, c)|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)
    calc ∑ k : Fin N, ‖TauCeti.Probability.gaussianEnsemble β N g j k‖
      _ ≤ ∑ k : Fin N, (2 * |g (j, k)| + 2 * |g (k, j)|) :=
          Finset.sum_le_sum fun k _ ↦ (hentry k).trans_eq (by ring)
      _ = (∑ k : Fin N, 2 * |g (j, k)|) + ∑ k : Fin N, 2 * |g (k, j)| := Finset.sum_add_distrib
      _ ≤ (∑ p : Fin N × Fin N, 2 * |g p|) + ∑ p : Fin N × Fin N, 2 * |g p| :=
          add_le_add hrow hcol
      _ ≤ hB g := by
          have h4 : (∑ p : Fin N × Fin N, 2 * |g p|) + ∑ p : Fin N × Fin N, 2 * |g p| =
              ∑ p : Fin N × Fin N, 4 * |g p| := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          dsimp [hB]; linarith
  have hz_int : Integrable (fun w : Fin N → ℝ × ℝ ↦ zB w ^ (3 * N))
      (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure) := by
    have hcoord : Integrable (fun p : ℝ × ℝ ↦ Real.exp (1 * |p.1|) * Real.exp (1 * |p.2|))
        stdComplexGaussianMeasure := by
      rw [stdComplexGaussianMeasure_def]
      exact (integrable_exp_abs_mul_gaussianReal 1).mul_prod (integrable_exp_abs_mul_gaussianReal 1)
    refine ((Integrable.fintype_prod (μ := fun _ : Fin N ↦ stdComplexGaussianMeasure)
      fun _ ↦ hcoord).const_mul (((3 * N).factorial : ℝ) * Real.exp 1)).mono'
      (by dsimp [zB]; fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
    have hy : 0 ≤ zB w := zero_le_one.trans (hz1 w)
    rw [Real.norm_of_nonneg (pow_nonneg hy _)]
    calc zB w ^ (3 * N) ≤ ((3 * N).factorial : ℝ) * Real.exp (zB w) :=
          pow_le_factorial_mul_exp hy (3 * N)
      _ = ((3 * N).factorial : ℝ) * Real.exp 1 *
            ∏ j : Fin N, (Real.exp (1 * |(w j).1|) * Real.exp (1 * |(w j).2|)) := by
          dsimp [zB]; rw [Real.exp_add, ← mul_assoc, Real.exp_sum]
          congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.exp_add, one_mul, one_mul]
  have hh_int : Integrable (fun g : Fin N × Fin N → ℝ ↦ hB g ^ (2 * N))
      (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) := by
    simpa [hB] using integrable_pow_lin_mul_exp_lin (2 * N) 1 0 (fun _ ↦ 4) (fun _ ↦ 0)
      zero_le_one (fun _ ↦ by positivity)
  have hcont : Continuous (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × (Fin N × Fin N → ℝ) ↦
      ∏ j : Fin N, (starRingEnd ℂ (stdComplexCoord (p.1.1 j)) *
        starRingEnd ℂ (stdComplexCoord (p.1.2 j))) *
        ((μ₁ * stdComplexCoord (p.1.1 j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N p.2 j k * stdComplexCoord (p.1.1 k)) *
          (μ₂ * stdComplexCoord (p.1.2 j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N p.2 j k * stdComplexCoord (p.1.2 k)))) :=
    continuous_finsetProd _ fun j _ ↦
      ((Complex.continuous_conj.comp (continuous_stdComplexCoord.comp
          ((continuous_apply j).comp (continuous_fst.comp continuous_fst)))).mul
        (Complex.continuous_conj.comp (continuous_stdComplexCoord.comp
          ((continuous_apply j).comp (continuous_snd.comp continuous_fst))))).mul
        (((continuous_const.mul (continuous_stdComplexCoord.comp
            ((continuous_apply j).comp (continuous_fst.comp continuous_fst)))).sub
          (continuous_finsetSum _ fun k _ ↦ ((hm_ens j k).comp continuous_snd).mul
            (continuous_stdComplexCoord.comp
              ((continuous_apply k).comp (continuous_fst.comp continuous_fst))))).mul
          ((continuous_const.mul (continuous_stdComplexCoord.comp
              ((continuous_apply j).comp (continuous_snd.comp continuous_fst)))).sub
            (continuous_finsetSum _ fun k _ ↦ ((hm_ens j k).comp continuous_snd).mul
              (continuous_stdComplexCoord.comp
                ((continuous_apply k).comp (continuous_snd.comp continuous_fst))))))
  have hquad : Integrable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × (Fin N × Fin N → ℝ) ↦
      ∏ j : Fin N, (starRingEnd ℂ (stdComplexCoord (p.1.1 j)) *
        starRingEnd ℂ (stdComplexCoord (p.1.2 j))) *
        ((μ₁ * stdComplexCoord (p.1.1 j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N p.2 j k * stdComplexCoord (p.1.1 k)) *
          (μ₂ * stdComplexCoord (p.1.2 j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N p.2 j k * stdComplexCoord (p.1.2 k))))
      (((Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure).prod
        (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure)).prod
        (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)) := by
    refine (((hz_int.mul_prod hz_int).mul_prod hh_int).const_mul (C ^ (2 * N))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨⟨w₁, w₂⟩, g⟩ ↦ ?_)
    have hlin : ∀ (μ : ℂ) (hμ : ‖μ‖ ≤ 1 + ‖μ₁‖ + ‖μ₂‖) (w : Fin N → ℝ × ℝ) (j : Fin N),
        ‖μ * stdComplexCoord (w j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w k)‖ ≤
          C * hB g * zB w := fun μ hμ w j ↦ by
      have hSw : 0 ≤ zB w := zero_le_one.trans (hz1 w)
      have h1 : ‖μ * stdComplexCoord (w j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w k)‖ ≤
          (1 + ‖μ₁‖ + ‖μ₂‖) * zB w + hB g * zB w := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul hμ (hzn w j) (norm_nonneg _) (by positivity)
        · refine (norm_sum_le _ _).trans ?_
          calc ∑ k : Fin N,
              ‖TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w k)‖
            _ ≤ (∑ k : Fin N, ‖TauCeti.Probability.gaussianEnsemble β N g j k‖) * zB w := by
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hzn w k) (norm_nonneg _)
            _ ≤ hB g * zB w := mul_le_mul_of_nonneg_right (hrow_sum g j) hSw
      have hC1 : 1 ≤ 1 + ‖μ₁‖ + ‖μ₂‖ := by linarith [norm_nonneg μ₁, norm_nonneg μ₂]
      have hSH := hh1 g
      have h12 : (1 + ‖μ₁‖ + ‖μ₂‖) + hB g ≤ C * hB g := by dsimp [C]; nlinarith
      exact h1.trans (by nlinarith [hSw, h12])
    have hzw1 : 0 ≤ zB w₁ := zero_le_one.trans (hz1 w₁)
    have hzw2 : 0 ≤ zB w₂ := zero_le_one.trans (hz1 w₂)
    have hSH0 : 0 ≤ hB g := zero_le_one.trans (hh1 g)
    have hterm : ∀ j : Fin N,
        ‖(starRingEnd ℂ (stdComplexCoord (w₁ j)) * starRingEnd ℂ (stdComplexCoord (w₂ j))) *
          ((μ₁ * stdComplexCoord (w₁ j) - ∑ k : Fin N,
              TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w₁ k)) *
            (μ₂ * stdComplexCoord (w₂ j) - ∑ k : Fin N,
              TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w₂ k)))‖ ≤
        C ^ 2 * hB g ^ 2 * zB w₁ ^ 3 * zB w₂ ^ 3 := fun j ↦ by
      have h1 : ‖μ₁ * stdComplexCoord (w₁ j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w₁ k)‖ ≤
          C * hB g * zB w₁ * zB w₂ := by
        simpa [mul_one] using (mul_le_mul_of_nonneg_left (hz1 w₂)
          (show 0 ≤ C * hB g * zB w₁ by positivity)).trans'
          (by simpa [mul_one] using hlin μ₁ (by linarith [norm_nonneg μ₂]) w₁ j)
      have h2 : ‖μ₂ * stdComplexCoord (w₂ j) - ∑ k : Fin N,
            TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w₂ k)‖ ≤
          C * hB g * zB w₁ * zB w₂ := by
        have hm := hlin μ₂ (by linarith [norm_nonneg μ₁]) w₂ j
        calc _ ≤ C * hB g * zB w₂ * 1 := by rwa [mul_one]
          _ ≤ C * hB g * zB w₂ * zB w₁ := mul_le_mul_of_nonneg_left (hz1 w₁) (by positivity)
          _ = C * hB g * zB w₁ * zB w₂ := by ring
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have hzz1 := hzn w₁ j; have hzz2 := hzn w₂ j
      calc ‖stdComplexCoord (w₁ j)‖ * ‖stdComplexCoord (w₂ j)‖ * (‖_‖ * ‖_‖)
        _ ≤ (zB w₁ * zB w₂) * ((C * hB g * zB w₁ * zB w₂) *
              (C * hB g * zB w₁ * zB w₂)) := by gcongr
        _ = C ^ 2 * hB g ^ 2 * zB w₁ ^ 3 * zB w₂ ^ 3 := by ring
    calc ‖∏ j : Fin N, (starRingEnd ℂ (stdComplexCoord (w₁ j)) *
            starRingEnd ℂ (stdComplexCoord (w₂ j))) *
            ((μ₁ * stdComplexCoord (w₁ j) - ∑ k : Fin N,
                TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w₁ k)) *
              (μ₂ * stdComplexCoord (w₂ j) - ∑ k : Fin N,
                TauCeti.Probability.gaussianEnsemble β N g j k * stdComplexCoord (w₂ k)))‖
      _ ≤ (C ^ 2 * hB g ^ 2 * zB w₁ ^ 3 * zB w₂ ^ 3) ^ (Finset.univ : Finset (Fin N)).card :=
          (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun j _ ↦ hterm j).trans_eq (Finset.prod_const _))
      _ = C ^ (2 * N) * (zB w₁ ^ (3 * N) * zB w₂ ^ (3 * N) * hB g ^ (2 * N)) := by
          rw [Finset.card_univ, Fintype.card_fin]; simp_rw [mul_pow, pow_mul]; ring
  have hswap := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr hquad
  refine hswap.congr (Filter.Eventually.of_forall fun ⟨g, w₁, w₂⟩ ↦ ?_)
  dsimp only [Function.comp_apply, Prod.swap, bosonPairProd]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, ↓reduceIte, one_ne_zero,
    ← Finset.prod_mul_distrib]

/-- Shared Fubini boson representation of `𝔼[P_H(μ₁) P_H(μ₂)]` under `gaussianEnsembleLaw β N`
for any `1 ≤ N`. -/
theorem integral_permCharPoly_mul_eq_boson {β N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) :
    ∫ H, (permCharPoly H).eval μ₁ * (permCharPoly H).eval μ₂ ∂(gaussianEnsembleLaw β N) =
      ∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
        (∏ j : Fin N, starRingEnd ℂ (stdComplexCoord (w.1 j)) *
          starRingEnd ℂ (stdComplexCoord (w.2 j))) *
        (∫ g : Fin N × Fin N → ℝ,
          ∏ p : Fin N × Fin 2,
            if p.2 = 0 then
              μ₁ * stdComplexCoord (w.1 p.1) -
                ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble β N g p.1 k *
                  stdComplexCoord (w.1 k)
            else
              μ₂ * stdComplexCoord (w.2 p.1) -
                ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble β N g p.1 k *
                  stdComplexCoord (w.2 k)
          ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1))
        ∂((Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure).prod
          (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure)) := by
  let P_z := Measure.pi (fun _ : Fin N ↦ stdComplexGaussianMeasure)
  have hm_ens : Measurable (fun g : Fin N × Fin N → ℝ ↦
      TauCeti.Probability.gaussianEnsemble β N g) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
      simp_rw [TauCeti.Probability.gaussianEnsemble_apply]; fun_prop
  have hc_eval : Continuous (fun H : Matrix (Fin N) (Fin N) ℂ ↦
      (permCharPoly H).eval μ₁ * (permCharPoly H).eval μ₂) := by
    simp_rw [eval_permCharPoly, Matrix.permanent]
    exact (continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun i _ ↦
      (continuous_const.sub ((continuous_apply i).comp
        ((continuous_apply (σ i)).comp continuous_id)))).mul
      (continuous_finsetSum _ fun σ _ ↦ continuous_finsetProd _ fun i _ ↦
        (continuous_const.sub ((continuous_apply i).comp
          ((continuous_apply (σ i)).comp continuous_id))))
  rw [gaussianEnsembleLaw_def, integral_map hm_ens.aemeasurable hc_eval.aestronglyMeasurable]
  have hperm : ∀ g : Fin N × Fin N → ℝ,
      (permCharPoly (TauCeti.Probability.gaussianEnsemble β N g)).eval μ₁ *
        (permCharPoly (TauCeti.Probability.gaussianEnsemble β N g)).eval μ₂ =
      ∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
        (∏ j : Fin N, starRingEnd ℂ (stdComplexCoord (w.1 j)) *
          starRingEnd ℂ (stdComplexCoord (w.2 j))) *
          bosonPairProd β N μ₁ μ₂ g w ∂(P_z.prod P_z) := fun g ↦ by
    rw [eval_permCharPoly, eval_permCharPoly,
      permanent_eq_integral_gaussian (Matrix.scalar (Fin N) μ₁ -
        TauCeti.Probability.gaussianEnsemble β N g),
      permanent_eq_integral_gaussian (Matrix.scalar (Fin N) μ₂ -
        TauCeti.Probability.gaussianEnsemble β N g), ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨w₁, w₂⟩ ↦ ?_)
    simp only [bosonPairProd, Fintype.prod_prod_type, Fin.prod_univ_two, ↓reduceIte, one_ne_zero,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, ite_mul, zero_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  simp_rw [hperm]; rw [integral_integral_swap (integrable_boson_ensemble_prod hN μ₁ μ₂)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only [bosonPairProd]; rw [integral_const_mul]

end Papers.arxiv_2608_26038
