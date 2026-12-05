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

public import Papers.arxiv_2608_26038.GaussianWick

/-!
# Fyodorov Two-Point Permanental Duality for GUE

Proves Fyodorov's two-point permanental character polynomial duality for the Gaussian Unitary
Ensemble (`β = 2`):
`𝔼_{H ~ GUE_N}[P_H(μ₁) P_H(μ₂)] = ∫_{Herm_2(ℂ)} Per(diag(μ₁, μ₂) - q)^N dγ_{q, N}(q)`.

## Main declarations

* `Papers.«arxiv-2608.26038».herm2OfStd`: standardized coordinate map `(Fin 4 → ℝ) → Herm_2(ℂ)`
  pushing `N(0, I_4)` forward to `herm2Measure N`.
* `Papers.«arxiv-2608.26038».herm2Measure_eq_map_pi`: pushforward identity
  `herm2Measure N = (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1).map (herm2OfStd N)`.
* `Papers.«arxiv-2608.26038».permanent_two_by_two_diag_sub`: expansion of
  `Per(diag(μ₁, μ₂) - q)` for `2 × 2` complex matrices `q`.
* `Papers.«arxiv-2608.26038».integral_herm2Step_mul_Z_pow`: single-site complex Gaussian Wick
  evaluation for a `2 × 2` matrix `q`.
* `Papers.«arxiv-2608.26038».integral_permCharPoly_mul_gue`: Fyodorov's two-point GUE permanental
  duality (`\label{eq:GUE-per-duality}`).

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`):
* Section 1 (lines 141–164): GUE (`β = 2`) entry normalization.
* Section 2 (`\label{eq:GUE-per-duality}`, lines 389–397): `integral_permCharPoly_mul_gue`.

-/

public section

noncomputable section

open Complex Matrix MeasureTheory Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real Topology Nat

namespace Papers.arxiv_2608_26038

/-! ### Basic Gaussian integrability and complex Gaussian moment helpers -/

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

private lemma continuous_stdComplexCoord : Continuous stdComplexCoord := by
  rw [show stdComplexCoord = fun p : ℝ × ℝ ↦ ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ)
    from funext stdComplexCoord_apply]
  continuity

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

private lemma integrable_stdComplexCoord_mul_pow (c : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ c)
      stdComplexGaussianMeasure := by
  simpa using integrable_stdComplexCoord_mul_pow_cexp c 0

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

/-! ### Shared bounds and boson Fubini domination -/

private def zBound {N : ℕ} (w : Fin N → ℝ × ℝ) : ℝ :=
  1 + ∑ j : Fin N, (|(w j).1| + |(w j).2|)

private def qBound (y : Fin 4 → ℝ) : ℝ :=
  1 + ∑ i : Fin 4, 2 * |y i|

private lemma one_le_zBound {N : ℕ} (w : Fin N → ℝ × ℝ) : 1 ≤ zBound w := by
  have : 0 ≤ ∑ j : Fin N, (|(w j).1| + |(w j).2|) := Finset.sum_nonneg fun _ _ ↦ by positivity
  dsimp [zBound]; linarith

private lemma norm_stdComplexCoord_le_zBound {N : ℕ} (w : Fin N → ℝ × ℝ) (j : Fin N) :
    ‖stdComplexCoord (w j)‖ ≤ zBound w :=
  (norm_stdComplexCoord_le (w j)).trans ((Finset.single_le_sum
    (f := fun j ↦ |(w j).1| + |(w j).2|) (fun _ _ ↦ by positivity) (Finset.mem_univ j)).trans
    (by dsimp [zBound]; linarith))

private lemma integrable_zBound_pow (N m : ℕ) :
    Integrable (fun w : Fin N → ℝ × ℝ ↦ zBound w ^ m)
      (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure) := by
  let C : ℝ := (m.factorial : ℝ) * Real.exp 1
  have hcoord : Integrable (fun p : ℝ × ℝ ↦ Real.exp (1 * |p.1|) * Real.exp (1 * |p.2|))
      stdComplexGaussianMeasure := by
    rw [stdComplexGaussianMeasure_def]
    exact (integrable_exp_abs_mul_gaussianReal 1).mul_prod (integrable_exp_abs_mul_gaussianReal 1)
  refine ((Integrable.fintype_prod (μ := fun _ : Fin N ↦ stdComplexGaussianMeasure)
    fun _ ↦ hcoord).const_mul C).mono'
    (by dsimp [zBound]; fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  have hy : 0 ≤ zBound w := zero_le_one.trans (one_le_zBound w)
  rw [Real.norm_of_nonneg (pow_nonneg hy _)]
  calc zBound w ^ m ≤ (m.factorial : ℝ) * Real.exp (zBound w) := pow_le_factorial_mul_exp hy m
    _ = C * ∏ j : Fin N, (Real.exp (1 * |(w j).1|) * Real.exp (1 * |(w j).2|)) := by
        dsimp [C, zBound]; rw [Real.exp_add, ← mul_assoc, Real.exp_sum]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by rw [Real.exp_add, one_mul, one_mul]

private lemma one_le_qBound (y : Fin 4 → ℝ) : 1 ≤ qBound y := by
  have : 0 ≤ ∑ i : Fin 4, 2 * |y i| := Finset.sum_nonneg fun _ _ ↦ by positivity
  dsimp [qBound]; linarith

private lemma integrable_qBound_pow (m : ℕ) :
    Integrable (fun y : Fin 4 → ℝ ↦ qBound y ^ m)
      (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1) := by
  simpa [qBound] using integrable_pow_lin_mul_exp_lin m 1 0 (fun _ ↦ 2) (fun _ ↦ 0)
    zero_le_one (fun _ ↦ by positivity)

private lemma integrable_quad_boson_prod {Ω : Type*} [MeasurableSpace Ω] (P_aux : Measure Ω)
    (N : ℕ) (S_aux : Ω → ℝ) (C_aux : ℝ) (hC : 0 ≤ C_aux)
    (hS_nonneg : ∀ x, 0 ≤ S_aux x) (hS_aux : Integrable (fun x ↦ S_aux x ^ (2 * N)) P_aux)
    (L₁ L₂ : Ω → (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) → Fin N → ℂ)
    (hL_meas : ∀ j : Fin N, Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
      L₁ p.2 p.1 j * L₂ p.2 p.1 j))
    (hL_bound : ∀ x w₁ w₂ j,
      ‖L₁ x (w₁, w₂) j‖ ≤ C_aux * S_aux x * zBound w₁ * zBound w₂ ∧
      ‖L₂ x (w₁, w₂) j‖ ≤ C_aux * S_aux x * zBound w₁ * zBound w₂) :
    Integrable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
      ∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord (p.1.1 j)) * starRingEnd ℂ (stdComplexCoord (p.1.2 j))) *
          (L₁ p.2 p.1 j * L₂ p.2 p.1 j))
      (((Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure).prod
        (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure)).prod P_aux) := by
  have hmeas : Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
      ∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord (p.1.1 j)) * starRingEnd ℂ (stdComplexCoord (p.1.2 j))) *
          (L₁ p.2 p.1 j * L₂ p.2 p.1 j)) := by
    refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
    have hm1 : Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
        stdComplexCoord (p.1.1 j)) :=
      continuous_stdComplexCoord.measurable.comp
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
    have hm2 : Measurable (fun p : ((Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ)) × Ω ↦
        stdComplexCoord (p.1.2 j)) :=
      continuous_stdComplexCoord.measurable.comp
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
    exact ((Complex.continuous_conj.measurable.comp hm1).mul
      (Complex.continuous_conj.measurable.comp hm2)).mul (hL_meas j)
  refine ((((integrable_zBound_pow N (3 * N)).mul_prod
      (integrable_zBound_pow N (3 * N))).mul_prod hS_aux).const_mul
        (C_aux ^ (2 * N))).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨⟨w₁, w₂⟩, x⟩ ↦ ?_)
  have hterm : ∀ j : Fin N,
      ‖(starRingEnd ℂ (stdComplexCoord (w₁ j)) * starRingEnd ℂ (stdComplexCoord (w₂ j))) *
        (L₁ x (w₁, w₂) j * L₂ x (w₁, w₂) j)‖ ≤
      C_aux ^ 2 * S_aux x ^ 2 * zBound w₁ ^ 3 * zBound w₂ ^ 3 := by
    intro j; obtain ⟨h1, h2⟩ := hL_bound x w₁ w₂ j
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have hz1 := norm_stdComplexCoord_le_zBound w₁ j; have hz2 := norm_stdComplexCoord_le_zBound w₂ j
    have hSx := hS_nonneg x
    have hzw1 : 0 ≤ zBound w₁ := zero_le_one.trans (one_le_zBound w₁)
    have hzw2 : 0 ≤ zBound w₂ := zero_le_one.trans (one_le_zBound w₂)
    calc ‖stdComplexCoord (w₁ j)‖ * ‖stdComplexCoord (w₂ j)‖ *
          (‖L₁ x (w₁, w₂) j‖ * ‖L₂ x (w₁, w₂) j‖)
      _ ≤ (zBound w₁ * zBound w₂) *
            ((C_aux * S_aux x * zBound w₁ * zBound w₂) *
              (C_aux * S_aux x * zBound w₁ * zBound w₂)) := by gcongr
      _ = C_aux ^ 2 * S_aux x ^ 2 * zBound w₁ ^ 3 * zBound w₂ ^ 3 := by ring
  calc ‖∏ j : Fin N,
        (starRingEnd ℂ (stdComplexCoord (w₁ j)) * starRingEnd ℂ (stdComplexCoord (w₂ j))) *
          (L₁ x (w₁, w₂) j * L₂ x (w₁, w₂) j)‖
    _ ≤ (C_aux ^ 2 * S_aux x ^ 2 * zBound w₁ ^ 3 * zBound w₂ ^ 3) ^
          (Finset.univ : Finset (Fin N)).card :=
        (Finset.norm_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          fun j _ ↦ hterm j).trans_eq (Finset.prod_const _))
    _ = C_aux ^ (2 * N) * (zBound w₁ ^ (3 * N) * zBound w₂ ^ (3 * N) * S_aux x ^ (2 * N)) := by
        rw [Finset.card_univ, Fintype.card_fin]; simp_rw [mul_pow, pow_mul]; ring

/-! ### GUE entry coefficients and covariance matching -/

private def gueEntryCoeff (N : ℕ) (j k r s : Fin N) : ℂ :=
  ((Real.sqrt N)⁻¹ : ℂ) *
    if r = s then if j = r ∧ k = r then 1 else 0
    else if r < s then
      ((if j = r ∧ k = s then (1 : ℂ) else 0) + (if j = s ∧ k = r then 1 else 0)) /
        (Real.sqrt 2 : ℝ)
    else
      ((if j = s ∧ k = r then Complex.I else 0) + (if j = r ∧ k = s then -Complex.I else 0)) /
        (Real.sqrt 2 : ℝ)

private lemma gaussianEnsemble_two_eq_sum (N : ℕ) (g : Fin N × Fin N → ℝ) (j k : Fin N) :
    TauCeti.Probability.gaussianEnsemble 2 N g j k =
      ∑ p : Fin N × Fin N, gueEntryCoeff N j k p.1 p.2 * (g p : ℂ) := by
  have hsub : ∑ p : Fin N × Fin N, gueEntryCoeff N j k p.1 p.2 * (g p : ℂ) =
      ∑ p ∈ ({(j, k), (k, j)} : Finset (Fin N × Fin N)),
        gueEntryCoeff N j k p.1 p.2 * (g p : ℂ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or, not_and] at hp
    simp only [gueEntryCoeff]; split_ifs <;> simp_all
  rw [hsub]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_ne_one (g := g) (by norm_num) hjk,
      Finset.sum_pair (by simp [Prod.ext_iff, hjk.ne])]
    simp only [gueEntryCoeff, hjk.ne, hjk.ne', hjk, hjk.not_gt, ↓reduceIte, true_and, false_and,
      add_zero]; ring
  · rw [TauCeti.Probability.gaussianEnsemble_apply_self_of_ne_one (g := g) (by norm_num) j]
    simp [gueEntryCoeff]
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_ne_one (g := g) (by norm_num) hkj,
      Finset.sum_pair (by simp [Prod.ext_iff, hkj.ne'])]
    simp only [gueEntryCoeff, hkj.ne, hkj.ne', hkj, hkj.not_gt, ↓reduceIte, true_and, false_and,
      zero_add]; ring

private lemma gueEntryCoeff_cov {N : ℕ} (j k j' k' : Fin N) :
    ∑ p : Fin N × Fin N, gueEntryCoeff N j k p.1 p.2 * gueEntryCoeff N j' k' p.1 p.2 =
      if j = k' ∧ k = j' then ((N : ℝ)⁻¹ : ℂ) else 0 := by
  have hsqN : (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 = ((N : ℝ)⁻¹ : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsub : ∑ p : Fin N × Fin N, gueEntryCoeff N j k p.1 p.2 * gueEntryCoeff N j' k' p.1 p.2 =
      ∑ p ∈ ({(j, k), (k, j)} : Finset (Fin N × Fin N)),
        gueEntryCoeff N j k p.1 p.2 * gueEntryCoeff N j' k' p.1 p.2 := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, not_or, not_and] at hp
    simp only [gueEntryCoeff]; split_ifs <;> simp_all
  rw [hsub]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [Finset.sum_pair (by simp [Prod.ext_iff, hjk.ne])]
    by_cases h1 : j = k' ∧ k = j'
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [gueEntryCoeff, hjk.ne, hjk.ne', hjk, hjk.not_gt, ↓reduceIte, true_and, false_and,
        zero_add, add_zero]
      have hcalc : (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) *
          (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) +
          (((Real.sqrt N)⁻¹ : ℂ) * (Complex.I / (Real.sqrt 2 : ℝ))) *
          (((Real.sqrt N)⁻¹ : ℂ) * (-Complex.I / (Real.sqrt 2 : ℝ))) =
          (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 *
            ((1 - Complex.I ^ 2) / (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2) := by ring
      rw [hcalc, hsqN, hsq2, Complex.I_sq]; norm_num
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j = j' ∧ k = k'
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [gueEntryCoeff, hjk.ne, hjk.ne', hjk, hjk.not_gt, ↓reduceIte, true_and, false_and,
          add_zero]
        have hcalc : (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) *
            (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) +
            (((Real.sqrt N)⁻¹ : ℂ) * (Complex.I / (Real.sqrt 2 : ℝ))) *
            (((Real.sqrt N)⁻¹ : ℂ) * (Complex.I / (Real.sqrt 2 : ℝ))) =
            (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 *
              ((1 + Complex.I ^ 2) / (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2) := by ring
        rw [hcalc, hsq2, Complex.I_sq]; norm_num
      · simp only [gueEntryCoeff, hjk.ne, hjk.ne', hjk, hjk.not_gt, ↓reduceIte, true_and, false_and,
          add_zero]; split_ifs <;> simp_all
  · simp only [Finset.pair_eq_singleton, Finset.sum_singleton, gueEntryCoeff, ↓reduceIte, true_and]
    by_cases h1 : j = k' ∧ j = j'
    · rcases h1 with ⟨rfl, rfl⟩; simp [← sq, hsqN]
    · simp only [h1, ↓reduceIte]; split_ifs <;> simp_all
  · rw [Finset.sum_pair (by simp [Prod.ext_iff, hkj.ne'])]
    by_cases h1 : j = k' ∧ k = j'
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [gueEntryCoeff, hkj.ne, hkj.ne', hkj, hkj.not_gt, ↓reduceIte, true_and, false_and,
        zero_add, add_zero]
      have hcalc : (((Real.sqrt N)⁻¹ : ℂ) * (-Complex.I / (Real.sqrt 2 : ℝ))) *
          (((Real.sqrt N)⁻¹ : ℂ) * (Complex.I / (Real.sqrt 2 : ℝ))) +
          (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) *
          (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) =
          (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 *
            ((1 - Complex.I ^ 2) / (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2) := by ring
      rw [hcalc, hsqN, hsq2, Complex.I_sq]; norm_num
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j = j' ∧ k = k'
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [gueEntryCoeff, hkj.ne, hkj.ne', hkj, hkj.not_gt, ↓reduceIte, true_and, false_and,
          zero_add]
        have hcalc : (((Real.sqrt N)⁻¹ : ℂ) * (-Complex.I / (Real.sqrt 2 : ℝ))) *
            (((Real.sqrt N)⁻¹ : ℂ) * (-Complex.I / (Real.sqrt 2 : ℝ))) +
            (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) *
            (((Real.sqrt N)⁻¹ : ℂ) * (1 / (Real.sqrt 2 : ℝ))) =
            (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 *
              ((1 + Complex.I ^ 2) / (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2) := by ring
        rw [hcalc, hsq2, Complex.I_sq]; norm_num
      · simp only [gueEntryCoeff, hkj.ne, hkj.ne', hkj, hkj.not_gt, ↓reduceIte, true_and, false_and,
          zero_add]; split_ifs <;> simp_all

/-! ### Standardized `2 × 2` Hermitian Gaussian parameterization and single-site Wick step -/

/-- Standardized real-coordinate parameterization of a `2 × 2` complex Hermitian matrix
representing the auxiliary law `γ_{q, N}`. -/
def herm2OfStd (N : ℕ) (y : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  herm2OfCoords ((Real.sqrt N)⁻¹ * y 0, (Real.sqrt N)⁻¹ * y 1,
    (Real.sqrt (2 * N))⁻¹ * y 2, (Real.sqrt (2 * N))⁻¹ * y 3)

/-- Definitional expansion of `herm2OfStd`. -/
theorem herm2OfStd_def (N : ℕ) (y : Fin 4 → ℝ) :
    herm2OfStd N y =
      herm2OfCoords ((Real.sqrt N)⁻¹ * y 0, (Real.sqrt N)⁻¹ * y 1,
        (Real.sqrt (2 * N))⁻¹ * y 2, (Real.sqrt (2 * N))⁻¹ * y 3) :=
  herm2OfStd.eq_1 N y

/-- Entry `(0, 0)` of `herm2OfStd N y`. -/
@[simp]
theorem herm2OfStd_zero_zero (N : ℕ) (y : Fin 4 → ℝ) :
    herm2OfStd N y 0 0 = (((Real.sqrt N)⁻¹ * y 0 : ℝ) : ℂ) := by
  rw [herm2OfStd_def, herm2OfCoords_zero_zero]

/-- Entry `(1, 1)` of `herm2OfStd N y`. -/
@[simp]
theorem herm2OfStd_one_one (N : ℕ) (y : Fin 4 → ℝ) :
    herm2OfStd N y 1 1 = (((Real.sqrt N)⁻¹ * y 1 : ℝ) : ℂ) := by
  rw [herm2OfStd_def, herm2OfCoords_one_one]

/-- Entry `(0, 1)` of `herm2OfStd N y`. -/
@[simp]
theorem herm2OfStd_zero_one (N : ℕ) (y : Fin 4 → ℝ) :
    herm2OfStd N y 0 1 =
      (((Real.sqrt (2 * N))⁻¹ * y 2 : ℝ) : ℂ) +
        Complex.I * (((Real.sqrt (2 * N))⁻¹ * y 3 : ℝ) : ℂ) := by
  rw [herm2OfStd_def, herm2OfCoords_zero_one]

/-- Entry `(1, 0)` of `herm2OfStd N y`. -/
@[simp]
theorem herm2OfStd_one_zero (N : ℕ) (y : Fin 4 → ℝ) :
    herm2OfStd N y 1 0 =
      (((Real.sqrt (2 * N))⁻¹ * y 2 : ℝ) : ℂ) -
        Complex.I * (((Real.sqrt (2 * N))⁻¹ * y 3 : ℝ) : ℂ) := by
  rw [herm2OfStd_def, herm2OfCoords_one_zero]

/-- `herm2OfStd N` is continuous. -/
@[fun_prop]
theorem continuous_herm2OfStd (N : ℕ) : Continuous (herm2OfStd N) :=
  continuous_matrix fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, herm2OfStd_zero_zero, herm2OfStd_one_one,
        herm2OfStd_zero_one, herm2OfStd_one_zero] <;> continuity

/-- `herm2OfStd N` is measurable. -/
@[fun_prop]
theorem measurable_herm2OfStd (N : ℕ) : Measurable (herm2OfStd N) :=
  (continuous_herm2OfStd N).measurable

private lemma measure_pi_fin4 (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 4 ↦ μ).map (fun y : Fin 4 → ℝ ↦ (y 0, (y 1, (y 2, y 3)))) =
      μ.prod (μ.prod (μ.prod μ)) := by
  let e : (ℝ × (ℝ × (ℝ × ℝ))) ≃ᵐ (Fin 4 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun y ↦ (y 0, (y 1, (y 2, y 3)))
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      measurable_toFun := Measurable.of_eval fun i ↦ by
        fin_cases i <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Equiv.coe_fn_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have hmp : MeasurePreserving e (μ.prod (μ.prod (μ.prod μ))) (Measure.pi fun _ : Fin 4 ↦ μ) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ (s 2 ×ˢ s 3)) := by
      ext ⟨x₀, x₁, x₂, x₃⟩
      simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_pi,
        Set.mem_univ, forall_true_left, Set.mem_prod, Fin.forall_fin_succ, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.succ_zero_eq_one,
        IsEmpty.forall_iff, and_true]
      tauto
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    simp [mul_assoc]
  exact hmp.symm.map_eq

/-- The auxiliary Hermitian Gaussian law `γ_{q, N}` is the pushforward of `N(0, I_4)` under
`herm2OfStd N`. -/
theorem herm2Measure_eq_map_pi {N : ℕ} (hN : 1 ≤ N) :
    herm2Measure N = (Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1).map (herm2OfStd N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let vDiag : ℝ≥0 := NNReal.mk (N : ℝ)⁻¹ (by positivity)
  let vOff : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
  let s1 : ℝ → ℝ := ((Real.sqrt N)⁻¹ * ·)
  let s2 : ℝ → ℝ := ((Real.sqrt (2 * N))⁻¹ * ·)
  have hs1 : (gaussianReal 0 1).map s1 = gaussianReal 0 vDiag := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; dsimp [vDiag]; rw [inv_pow, Real.sq_sqrt hNpos.le, mul_one]
  have hs2 : (gaussianReal 0 1).map s2 = gaussianReal 0 vOff := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; dsimp [vOff]; rw [inv_pow, Real.sq_sqrt (by positivity), mul_one]
  have hmap := Measure.map_prod_map (by fun_prop : Measurable s1)
    ((by fun_prop : Measurable s1).prodMap
      ((by fun_prop : Measurable s2).prodMap (by fun_prop : Measurable s2)))
    (μa := gaussianReal 0 1)
    (μc := (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))
  rw [← Measure.map_prod_map (by fun_prop : Measurable s1)
      ((by fun_prop : Measurable s2).prodMap (by fun_prop : Measurable s2))
      (μa := gaussianReal 0 1) (μc := (gaussianReal 0 1).prod (gaussianReal 0 1)),
    ← Measure.map_prod_map (by fun_prop : Measurable s2) (by fun_prop : Measurable s2)
      (μa := gaussianReal 0 1) (μc := gaussianReal 0 1),
    hs1, hs2, ← measure_pi_fin4, Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  rw [herm2Measure_def]
  change ((gaussianReal 0 vDiag).prod ((gaussianReal 0 vDiag).prod
    ((gaussianReal 0 vOff).prod (gaussianReal 0 vOff)))).map herm2OfCoords = _
  rw [hmap, Measure.map_map measurable_herm2OfCoords (by fun_prop)]
  refine congrArg (fun f ↦ Measure.map f _) (funext fun y ↦ ?_)
  rw [herm2OfStd_def]; rfl

private lemma herm2OfStd_entry_le {N : ℕ} (hN : 1 ≤ N) (y : Fin 4 → ℝ) (a b : Fin 2) :
    ‖herm2OfStd N y a b‖ ≤ qBound y := by
  have hinvN : (Real.sqrt N)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN))
  have hinv2N : (Real.sqrt (2 * N))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ 2 * N)))
  have hi : ∀ i : Fin 4, |y i| ≤ ∑ k : Fin 4, 2 * |y k| := fun i ↦ by
    have h := Finset.single_le_sum (f := fun k : Fin 4 ↦ 2 * |y k|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    linarith [abs_nonneg (y i)]
  have hoff : (Real.sqrt (2 * N))⁻¹ * |y 2| + (Real.sqrt (2 * N))⁻¹ * |y 3| ≤ qBound y := by
    have h2 : (Real.sqrt (2 * N))⁻¹ * |y 2| ≤ |y 2| := mul_le_of_le_one_left (abs_nonneg _) hinv2N
    have h3 : (Real.sqrt (2 * N))⁻¹ * |y 3| ≤ |y 3| := mul_le_of_le_one_left (abs_nonneg _) hinv2N
    have h2' := Finset.single_le_sum (f := fun k : Fin 4 ↦ 2 * |y k|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ 2)
    have h3' := Finset.single_le_sum (f := fun k : Fin 4 ↦ 2 * |y k|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ 3)
    dsimp [qBound]; linarith
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, herm2OfStd_zero_zero, herm2OfStd_one_one,
      herm2OfStd_zero_one, herm2OfStd_one_zero]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have := (mul_le_of_le_one_left (abs_nonneg _) hinvN).trans (hi 0); dsimp [qBound]; linarith
  · refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact hoff
  · refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]; exact hoff
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have := (mul_le_of_le_one_left (abs_nonneg _) hinvN).trans (hi 1); dsimp [qBound]; linarith

private lemma norm_herm2QuadRow_le {N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) (y : Fin 4 → ℝ)
    (w₁ w₂ : Fin N → ℝ × ℝ) (j : Fin N) :
    ‖(μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w₁ j) -
        herm2OfStd N y 0 1 * stdComplexCoord (w₂ j)‖ ≤
      2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ ∧
    ‖-herm2OfStd N y 1 0 * stdComplexCoord (w₁ j) +
        (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w₂ j)‖ ≤
      2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ := by
  have hSq := one_le_qBound y; have hSw1 := one_le_zBound w₁; have hSw2 := one_le_zBound w₂
  have hz1 := norm_stdComplexCoord_le_zBound w₁ j; have hz2 := norm_stdComplexCoord_le_zBound w₂ j
  have hC1 : 1 ≤ 1 + ‖μ₁‖ + ‖μ₂‖ := by linarith [norm_nonneg μ₁, norm_nonneg μ₂]
  have hq : ∀ a b, ‖herm2OfStd N y a b‖ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y := fun a b ↦ by
    have := herm2OfStd_entry_le hN y a b; nlinarith [norm_nonneg μ₁, norm_nonneg μ₂]
  have hM : (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ +
      (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₂ ≤
      2 * (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ := by
    have hA1 : (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ ≤
        (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ :=
      le_mul_of_one_le_right (by positivity) hSw2
    have hA2 : (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₂ ≤
        (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ := by
      calc (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₂
        _ = (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * 1 * zBound w₂ := by ring
        _ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y * zBound w₁ * zBound w₂ := by gcongr
    linarith
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_add_le _ _).trans ?_⟩
  · rw [norm_mul, norm_mul]
    have ha : ‖μ₁ - herm2OfStd N y 0 0‖ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y :=
      (norm_sub_le _ _).trans
        (by have := herm2OfStd_entry_le hN y 0 0; nlinarith [norm_nonneg μ₁, norm_nonneg μ₂])
    have h1 := mul_le_mul ha hz1 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hq 0 1) hz2 (norm_nonneg _) (by positivity)
    linarith
  · rw [norm_mul, norm_neg, norm_mul]
    have hb : ‖μ₂ - herm2OfStd N y 1 1‖ ≤ (1 + ‖μ₁‖ + ‖μ₂‖) * qBound y :=
      (norm_sub_le _ _).trans
        (by have := herm2OfStd_entry_le hN y 1 1; nlinarith [norm_nonneg μ₁, norm_nonneg μ₂])
    have h1 := mul_le_mul (hq 1 0) hz1 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hb hz2 (norm_nonneg _) (by positivity)
    linarith

/-- Explicit `2 × 2` permanent expansion `Per(diag(μ₁, μ₂) - q)`. -/
theorem permanent_two_by_two_diag_sub (μ₁ μ₂ : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) =
      (μ₁ - q 0 0) * (μ₂ - q 1 1) + q 0 1 * q 1 0 := by
  rw [Matrix.permanent]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    generalize h0 : σ 0 = a; generalize h1 : σ 1 = b
    fin_cases a <;> fin_cases b
    · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [h0, h1]
    · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  rw [huniv, Finset.sum_pair (by decide), Fin.prod_univ_two, Fin.prod_univ_two]
  simp [Matrix.diagonal]; ring

private def herm2Coeff (N : ℕ) (z₁ z₂ : Fin N → ℂ) (p : Fin N × Fin 2) (i : Fin 4) : ℂ :=
  if p.2 = 0 then
    match i with
    | 0 => -((Real.sqrt N)⁻¹ : ℂ) * z₁ p.1
    | 1 => 0
    | 2 => -((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p.1
    | 3 => -((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p.1
  else
    match i with
    | 0 => 0
    | 1 => -((Real.sqrt N)⁻¹ : ℂ) * z₂ p.1
    | 2 => -((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p.1
    | 3 => ((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p.1

private lemma herm2Coeff_cov {N : ℕ} (z₁ z₂ : Fin N → ℂ) (p p' : Fin N × Fin 2) :
    ∑ i : Fin 4, herm2Coeff N z₁ z₂ p i * herm2Coeff N z₁ z₂ p' i =
      ((N : ℝ)⁻¹ : ℂ) *
        (if p.2 = 0 then z₁ p'.1 else z₂ p'.1) * (if p'.2 = 0 then z₁ p.1 else z₂ p.1) := by
  have hsqN : (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 = ((N : ℝ)⁻¹ : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hsq2N : (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 = (2 * (N : ℂ))⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (N : ℝ))]
    push_cast; rfl
  rw [Fin.sum_univ_four]
  generalize hp : p.2 = a; generalize hp' : p'.2 = b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, herm2Coeff, hp, hp', ↓reduceIte, one_ne_zero,
      zero_mul, mul_zero, add_zero, zero_add]
  · have hcalc : (-((Real.sqrt N)⁻¹ : ℂ) * z₁ p.1) * (-((Real.sqrt N)⁻¹ : ℂ) * z₁ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p.1) * (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p.1) *
          (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p'.1) =
        (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 * z₁ p'.1 * z₁ p.1 +
          (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 + Complex.I ^ 2) * z₂ p.1 * z₂ p'.1 := by ring
    rw [hcalc, hsqN, Complex.I_sq]; norm_num
  · have hcalc : (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p.1) *
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p.1) *
          (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p'.1) =
        (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 - Complex.I ^ 2) * z₁ p'.1 * z₂ p.1 := by ring
    rw [hcalc, hsq2N, Complex.I_sq]; push_cast; field_simp; ring
  · have hcalc : (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p.1) *
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₂ p'.1) +
        (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p.1) *
          (-((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₂ p'.1) =
        (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 - Complex.I ^ 2) * z₂ p'.1 * z₁ p.1 := by ring
    rw [hcalc, hsq2N, Complex.I_sq]; push_cast; field_simp; ring
  · have hcalc : (-((Real.sqrt N)⁻¹ : ℂ) * z₂ p.1) * (-((Real.sqrt N)⁻¹ : ℂ) * z₂ p'.1) +
        (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p.1) * (-((Real.sqrt (2 * N))⁻¹ : ℂ) * z₁ p'.1) +
        (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p.1) *
          (((Real.sqrt (2 * N))⁻¹ : ℂ) * Complex.I * z₁ p'.1) =
        (((Real.sqrt N)⁻¹ : ℂ)) ^ 2 * z₂ p'.1 * z₂ p.1 +
          (((Real.sqrt (2 * N))⁻¹ : ℂ)) ^ 2 * (1 + Complex.I ^ 2) * z₁ p.1 * z₁ p'.1 := by ring
    rw [hcalc, hsqN, Complex.I_sq]; norm_num

/-- Single-site complex Gaussian Wick evaluation of the `2 × 2` Hermitian quadratic form weighted
by `(z₁ z₂)^c`. -/
theorem integral_herm2Step_mul_Z_pow (μ₁ μ₂ : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) (c : ℕ) :
    ∫ u : (ℝ × ℝ) × (ℝ × ℝ),
      ((starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
        (((μ₁ - q 0 0) * stdComplexCoord u.1 - q 0 1 * stdComplexCoord u.2) *
         (-q 1 0 * stdComplexCoord u.1 + (μ₂ - q 1 1) * stdComplexCoord u.2))) *
      (stdComplexCoord u.1 * stdComplexCoord u.2) ^ c
      ∂(stdComplexGaussianMeasure.prod stdComplexGaussianMeasure) =
    if c = 0 then Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q) else 0 := by
  let f (k : ℕ) (p : ℝ × ℝ) : ℂ := starRingEnd ℂ (stdComplexCoord p) * stdComplexCoord p ^ k
  have hf_int : ∀ k, Integrable (f k) stdComplexGaussianMeasure :=
    integrable_stdComplexCoord_mul_pow
  have hexp : ∀ u : (ℝ × ℝ) × (ℝ × ℝ),
      ((starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
        (((μ₁ - q 0 0) * stdComplexCoord u.1 - q 0 1 * stdComplexCoord u.2) *
         (-q 1 0 * stdComplexCoord u.1 + (μ₂ - q 1 1) * stdComplexCoord u.2))) *
      (stdComplexCoord u.1 * stdComplexCoord u.2) ^ c =
      (-(μ₁ - q 0 0) * q 1 0) * (f (c + 2) u.1 * f c u.2) +
      ((μ₁ - q 0 0) * (μ₂ - q 1 1) + q 0 1 * q 1 0) * (f (c + 1) u.1 * f (c + 1) u.2) +
      (-q 0 1 * (μ₂ - q 1 1)) * (f c u.1 * f (c + 2) u.2) := fun u ↦ by dsimp [f]; ring
  have h1 : Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (-(μ₁ - q 0 0) * q 1 0) * (f (c + 2) u.1 * f c u.2))
      (stdComplexGaussianMeasure.prod stdComplexGaussianMeasure) :=
    ((hf_int (c + 2)).mul_prod (hf_int c)).const_mul _
  have h2 : Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
      ((μ₁ - q 0 0) * (μ₂ - q 1 1) + q 0 1 * q 1 0) * (f (c + 1) u.1 * f (c + 1) u.2))
      (stdComplexGaussianMeasure.prod stdComplexGaussianMeasure) :=
    ((hf_int (c + 1)).mul_prod (hf_int (c + 1))).const_mul _
  have h3 : Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (-q 0 1 * (μ₂ - q 1 1)) * (f c u.1 * f (c + 2) u.2))
      (stdComplexGaussianMeasure.prod stdComplexGaussianMeasure) :=
    ((hf_int c).mul_prod (hf_int (c + 2))).const_mul _
  have h12 : Integrable (fun u : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (-(μ₁ - q 0 0) * q 1 0) * (f (c + 2) u.1 * f c u.2) +
      ((μ₁ - q 0 0) * (μ₂ - q 1 1) + q 0 1 * q 1 0) * (f (c + 1) u.1 * f (c + 1) u.2))
      (stdComplexGaussianMeasure.prod stdComplexGaussianMeasure) := h1.add h2
  simp_rw [hexp]
  rw [integral_add h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (f (c + 2)) (f c), integral_prod_mul (f (c + 1)) (f (c + 1)),
    integral_prod_mul (f c) (f (c + 2)), permanent_two_by_two_diag_sub]
  dsimp [f]
  simp only [integral_conj_stdComplexCoord_mul_pow, show c + 2 ≠ 1 by omega, ↓reduceIte]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · simp [hc0]

/-! ### Proposition `\label{eq:GUE-per-duality}` -/

/-- Proposition `\label{eq:GUE-per-duality}`: Fyodorov's two-point permanental duality for GUE
(`β = 2`):
`𝔼_{H ~ GUE_N}[P_H(μ₁) P_H(μ₂)] = ∫_{Herm_2(ℂ)} Per(diag(μ₁, μ₂) - q)^N dγ_{q, N}(q)`. -/
theorem integral_permCharPoly_mul_gue {N : ℕ} (hN : 1 ≤ N) (μ₁ μ₂ : ℂ) :
    ∫ H, (permCharPoly H).eval μ₁ * (permCharPoly H).eval μ₂ ∂(gaussianEnsembleLaw 2 N) =
      ∫ q, (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ N ∂(herm2Measure N) := by
  let P_z := Measure.pi (fun _ : Fin N ↦ stdComplexGaussianMeasure)
  let P_q := Measure.pi (fun _ : Fin 4 ↦ gaussianReal 0 1)
  let quadStep (y : Fin 4 → ℝ) (u₁ u₂ : ℝ × ℝ) : ℂ :=
    ((μ₁ - herm2OfStd N y 0 0) * stdComplexCoord u₁ - herm2OfStd N y 0 1 * stdComplexCoord u₂) *
      (-herm2OfStd N y 1 0 * stdComplexCoord u₁ + (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord u₂)
  rw [integral_permCharPoly_mul_eq_boson hN μ₁ μ₂]
  have hmatch : ∀ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
      (∫ g : Fin N × Fin N → ℝ,
        ∏ p : Fin N × Fin 2,
          if p.2 = 0 then
            μ₁ * stdComplexCoord (w.1 p.1) -
              ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 2 N g p.1 k *
                stdComplexCoord (w.1 k)
          else
            μ₂ * stdComplexCoord (w.2 p.1) -
              ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 2 N g p.1 k *
                stdComplexCoord (w.2 k)
        ∂(Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1)) =
      ∫ y : Fin 4 → ℝ, ∏ j : Fin N, quadStep y (w.1 j) (w.2 j) ∂P_q := by
    intro ⟨w₁, w₂⟩
    let z₁ : Fin N → ℂ := fun j ↦ stdComplexCoord (w₁ j)
    let z₂ : Fin N → ℂ := fun j ↦ stdComplexCoord (w₂ j)
    let m₀ : Fin N × Fin 2 → ℂ := fun p ↦ if p.2 = 0 then μ₁ * z₁ p.1 else μ₂ * z₂ p.1
    let cGUE : (Fin N × Fin 2) → (Fin N × Fin N) → ℂ := fun p q ↦
      -∑ k : Fin N, gueEntryCoeff N p.1 k q.1 q.2 * (if p.2 = 0 then z₁ k else z₂ k)
    have hL1 : ∀ g : Fin N × Fin N → ℝ,
        (∏ p : Fin N × Fin 2,
          if p.2 = 0 then
            μ₁ * z₁ p.1 - ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 2 N g p.1 k * z₁ k
          else
            μ₂ * z₂ p.1 - ∑ k : Fin N, TauCeti.Probability.gaussianEnsemble 2 N g p.1 k * z₂ k) =
        ∏ p : Fin N × Fin 2, affineGaussianVar (m₀ p) (cGUE p) g := by
      intro g; refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp only [affineGaussianVar_apply, m₀, cGUE, gaussianEnsemble_two_eq_sum]
      have hsum_swap : ∀ (z : Fin N → ℂ),
          ∑ k : Fin N, (∑ q : Fin N × Fin N, gueEntryCoeff N p.1 k q.1 q.2 * (g q : ℂ)) * z k =
          ∑ q : Fin N × Fin N, (∑ k : Fin N, gueEntryCoeff N p.1 k q.1 q.2 * z k) * (g q : ℂ) :=
        fun z ↦ by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      split_ifs <;> simp only [hsum_swap, sub_eq_add_neg, neg_mul, Finset.sum_neg_distrib]
    have hL2 : ∀ y : Fin 4 → ℝ,
        (∏ j : Fin N, quadStep y (w₁ j) (w₂ j)) =
        ∏ p : Fin N × Fin 2, affineGaussianVar (m₀ p) (herm2Coeff N z₁ z₂ p) y := by
      intro y
      simp only [quadStep, Fintype.prod_prod_type, Fin.prod_univ_two, ↓reduceIte, one_ne_zero,
        affineGaussianVar_apply, m₀, herm2Coeff, herm2OfStd_zero_zero, herm2OfStd_one_one,
        herm2OfStd_zero_one, herm2OfStd_one_zero, Fin.sum_univ_four]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring
    rw [funext hL1, funext hL2]
    refine integral_prod_affineGaussian_eq_of_cov (fun _ ↦ rfl) fun p p' ↦ ?_
    rw [herm2Coeff_cov z₁ z₂ p p']
    dsimp [cGUE]; simp_rw [neg_mul, mul_neg, neg_neg, Finset.sum_mul, Finset.mul_sum]
    calc ∑ q : Fin N × Fin N, ∑ k : Fin N, ∑ k' : Fin N,
          (gueEntryCoeff N p.1 k q.1 q.2 * (if p.2 = 0 then z₁ k else z₂ k)) *
            (gueEntryCoeff N p'.1 k' q.1 q.2 * (if p'.2 = 0 then z₁ k' else z₂ k'))
      _ = ∑ k : Fin N, ∑ k' : Fin N,
            (∑ q : Fin N × Fin N, gueEntryCoeff N p.1 k q.1 q.2 * gueEntryCoeff N p'.1 k' q.1 q.2) *
              ((if p.2 = 0 then z₁ k else z₂ k) * (if p'.2 = 0 then z₁ k' else z₂ k')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k' _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ k : Fin N, ∑ k' : Fin N,
            (if p.1 = k' ∧ k = p'.1 then ((N : ℝ)⁻¹ : ℂ) else 0) *
              ((if p.2 = 0 then z₁ k else z₂ k) * (if p'.2 = 0 then z₁ k' else z₂ k')) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [gueEntryCoeff_cov p.1 k p'.1 k']
      _ = ((N : ℝ)⁻¹ : ℂ) *
            (if p.2 = 0 then z₁ p'.1 else z₂ p'.1) * (if p'.2 = 0 then z₁ p.1 else z₂ p.1) := by
          rw [Finset.sum_eq_single p'.1, Finset.sum_eq_single p.1]
          · simp [mul_assoc, mul_left_comm, mul_comm]
          · intro k' _ hk'; simp [Ne.symm hk']
          · intro hp'; exact (hp' (Finset.mem_univ _)).elim
          · intro k _ hk; simp [hk]
          · intro hp; exact (hp (Finset.mem_univ _)).elim
  simp_rw [hmatch]
  have hint_swap := integrable_quad_boson_prod P_q N qBound (2 * (1 + ‖μ₁‖ + ‖μ₂‖)) (by positivity)
    (fun y ↦ zero_le_one.trans (one_le_qBound y)) (integrable_qBound_pow (2 * N))
    (fun y w j ↦ (μ₁ - herm2OfStd N y 0 0) * stdComplexCoord (w.1 j) -
      herm2OfStd N y 0 1 * stdComplexCoord (w.2 j))
    (fun y w j ↦ -herm2OfStd N y 1 0 * stdComplexCoord (w.1 j) +
      (μ₂ - herm2OfStd N y 1 1) * stdComplexCoord (w.2 j))
    (fun j ↦ ((((continuous_const.sub (((continuous_apply 0).comp
        ((continuous_apply 0).comp (continuous_herm2OfStd N))).comp continuous_snd)).mul
        (continuous_stdComplexCoord.comp (by fun_prop))).sub
      ((((continuous_apply 1).comp
        ((continuous_apply 0).comp (continuous_herm2OfStd N))).comp continuous_snd).mul
        (continuous_stdComplexCoord.comp (by fun_prop)))).mul
      (((((continuous_apply 0).comp
        ((continuous_apply 1).comp (continuous_herm2OfStd N))).comp continuous_snd).neg.mul
        (continuous_stdComplexCoord.comp (by fun_prop))).add
      ((continuous_const.sub (((continuous_apply 1).comp
        ((continuous_apply 1).comp (continuous_herm2OfStd N))).comp continuous_snd)).mul
        (continuous_stdComplexCoord.comp (by fun_prop))))).measurable)
    (fun y w₁ w₂ j ↦ norm_herm2QuadRow_le hN μ₁ μ₂ y w₁ w₂ j)
  have hswap :
      (∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
        (∏ j : Fin N, starRingEnd ℂ (stdComplexCoord (w.1 j)) *
          starRingEnd ℂ (stdComplexCoord (w.2 j))) *
        (∫ y : Fin 4 → ℝ, ∏ j : Fin N, quadStep y (w.1 j) (w.2 j) ∂P_q) ∂(P_z.prod P_z)) =
      ∫ y : Fin 4 → ℝ,
        ∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
          ∏ j : Fin N,
            (starRingEnd ℂ (stdComplexCoord (w.1 j)) * starRingEnd ℂ (stdComplexCoord (w.2 j))) *
              quadStep y (w.1 j) (w.2 j) ∂(P_z.prod P_z) ∂P_q := by
    simp_rw [← integral_const_mul, ← Finset.prod_mul_distrib]
    exact integral_integral_swap hint_swap
  rw [hswap]
  have hfactor : ∀ y : Fin 4 → ℝ,
      (∫ w : (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ),
        ∏ j : Fin N,
          (starRingEnd ℂ (stdComplexCoord (w.1 j)) * starRingEnd ℂ (stdComplexCoord (w.2 j))) *
            quadStep y (w.1 j) (w.2 j) ∂(P_z.prod P_z)) =
      (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - herm2OfStd N y)) ^ N := by
    intro y
    have hmp := measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) (ℝ × ℝ) (Fin N)
      (fun _ ↦ stdComplexGaussianMeasure) (fun _ ↦ stdComplexGaussianMeasure)
    rw [← hmp.integral_comp']
    have hrew : (fun z : Fin N → (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∏ j : Fin N,
          (starRingEnd ℂ (stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
            (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).1 j)) *
           starRingEnd ℂ (stdComplexCoord ((MeasurableEquiv.arrowProdEquivProdArrow
            (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).2 j))) *
            quadStep y ((MeasurableEquiv.arrowProdEquivProdArrow
              (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).1 j) ((MeasurableEquiv.arrowProdEquivProdArrow
              (ℝ × ℝ) (ℝ × ℝ) (Fin N) z).2 j)) =
        fun z : Fin N → (ℝ × ℝ) × (ℝ × ℝ) ↦
          ∏ j : Fin N,
            ((starRingEnd ℂ (stdComplexCoord (z j).1) * starRingEnd ℂ (stdComplexCoord (z j).2)) *
              quadStep y (z j).1 (z j).2) *
              (stdComplexCoord (z j).1 * stdComplexCoord (z j).2) ^ 0 := by
      ext z; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [MeasurableEquiv.arrowProdEquivProdArrow]
    rw [hrew, integral_fintype_prod_eq_prod
        (μ := fun _ : Fin N ↦ stdComplexGaussianMeasure.prod stdComplexGaussianMeasure)
        (fun _ (u : (ℝ × ℝ) × (ℝ × ℝ)) ↦
          ((starRingEnd ℂ (stdComplexCoord u.1) * starRingEnd ℂ (stdComplexCoord u.2)) *
            quadStep y u.1 u.2) * (stdComplexCoord u.1 * stdComplexCoord u.2) ^ 0),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simpa only [quadStep, ↓reduceIte] using integral_herm2Step_mul_Z_pow μ₁ μ₂ (herm2OfStd N y) 0
  simp_rw [hfactor]
  rw [herm2Measure_eq_map_pi hN, integral_map (measurable_herm2OfStd N).aemeasurable (by
    have hc : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℂ ↦
        (Matrix.permanent (Matrix.diagonal ![μ₁, μ₂] - q)) ^ N) := by
      simp_rw [permanent_two_by_two_diag_sub]; fun_prop
    exact hc.aestronglyMeasurable)]

end Papers.arxiv_2608_26038
