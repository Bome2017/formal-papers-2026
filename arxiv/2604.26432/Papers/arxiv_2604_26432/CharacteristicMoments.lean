module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Exact formula for the
   2-marginal second moment function of the multidimensional symmetric Markov random flight",
   arXiv:2604.26432 (v1), https://arxiv.org/abs/2604.26432. Original paper copyright (c) 2026
   Alexander D. Kolesnik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.RandomFlight.Basic
public import PaperLib.Probability.RandomWalk.RandomFlight.Polynomials

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Mixed Moments and Characteristic Function Derivatives for Random Flights

Formalization of the mixed moment functional `\mu_{\mathbf{q}}(t)`, its representation via
iterated derivatives of the characteristic function at the origin,
Kolesnik's mixed fourth-order differential operator `\mathcal{A}`, its evaluation on even powers
of the Euclidean norm, and the
resulting shifted exponential-polynomial series expansions for the `1`-marginal and `2`-marginal
second moment functions from Alexander D. Kolesnik, *Exact formula for the
2-marginal second moment function of the multidimensional symmetric Markov random flight*
(`arXiv:2604.26432v1`).

## Main declarations

- **Mixed moments and characteristic-function differentiation**:
  - `Papers.arxiv_2604_26432.mixedMoment`: mixed moment `\mu_{\mathbf{q}}(t)` of order
    `q : Fin m → ℕ` under `ProbabilityTheory.randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c
    lam t`.
  - `Papers.arxiv_2604_26432.multiIndexBasisTuple`: basis-vector tuple of length `∑ j, q j`
    selecting `q j` copies of the `j`-th standard basis vector in `EuclideanSpace ℝ (Fin m)`.
  - `Papers.arxiv_2604_26432.mixedMoment_eq_iteratedFDeriv_charFun`: general derivative
    identity relating `mixedMoment m c lam t q` to `iteratedFDeriv ℝ (∑ j, q j) (charFun ...) 0`.
- **Second and mixed fourth partial differential operators at zero**:
  - `Papers.arxiv_2604_26432.secondPartialAtZero`,
    `Papers.arxiv_2604_26432.secondPartialAtZero_charFun_eq_neg_mixedMoment`,
    `Papers.arxiv_2604_26432.secondPartialAtZero_norm_pow`,
    `Papers.arxiv_2604_26432.mixedMoment_single_two_eq_tsum`: second-order coordinate derivative
    at zero and series expansion for the `1`-marginal second moment.
  - `Papers.arxiv_2604_26432.mixedFourthPartialAtZero`,
    `Papers.arxiv_2604_26432.mixedFourthPartialAtZero_charFun_eq_mixedMoment`,
    `Papers.arxiv_2604_26432.mixedFourthPartialAtZero_norm_pow`,
    `Papers.arxiv_2604_26432.mixedFourthPartialAtZero_charFun_eq_tsum`,
    `mixedMoment_pair_two_eq_tsum`: Kolesnik's operator `\mathcal{A}`, its action on `‖α‖^(2k)`,
    and its series expansion on
    `charFun`.

## Source correspondence

Coverage in `MarginalMomentFunction.tex`:
- Section 2 (`\label{eq01}`, lines 196–205):
  `Papers.arxiv_2604_26432.mixedMoment`,
  `Papers.arxiv_2604_26432.multiIndexBasisTuple`,
  `Papers.arxiv_2604_26432.mixedMoment_eq_iteratedFDeriv_charFun`.
- Section 5 (`\label{eq0191}`, lines 581–620):
  `Papers.arxiv_2604_26432.mixedFourthPartialAtZero`,
  `Papers.arxiv_2604_26432.mixedFourthPartialAtZero_charFun_eq_mixedMoment`,
  `Papers.arxiv_2604_26432.mixedFourthPartialAtZero_norm_pow`,
  `Papers.arxiv_2604_26432.mixedFourthPartialAtZero_charFun_eq_tsum`,
  `Papers.arxiv_2604_26432.mixedMoment_pair_two_eq_tsum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Metric Real Set
open scoped InnerProductSpace Nat Topology ENNReal

namespace Papers.arxiv_2604_26432

/-! ### Private Euclidean-space and calculus helpers -/

private lemma inner_euclideanSpace_single_one {m : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (j : Fin m) :
    ⟪y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = y j := by
  simp [EuclideanSpace.inner_single_right]

private lemma norm_euclideanSpace_single_one {m : ℕ} (j : Fin m) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_euclideanSpace_single_one]
  simp

private lemma inner_euclideanSpace_single_ne {m : ℕ} {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    ⟪EuclideanSpace.single j₁ (1 : ℝ), EuclideanSpace.single j₂ (1 : ℝ)⟫_ℝ = 0 := by
  rw [inner_euclideanSpace_single_one]
  simp [hj.symm]

private def sigmaFinEquiv {m : ℕ} (q : Fin m → ℕ) :
    (Σ j : Fin m, Fin (q j)) ≃ Fin (∑ j : Fin m, q j) :=
  (Fintype.equivFin (Σ j : Fin m, Fin (q j))).trans (finCongr (by simp))

private lemma hasDerivAt_ofReal_pow (n : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ n) (((n : ℕ) : ℂ) * (s : ℂ) ^ (n - 1)) s := by
  convert ((hasDerivAt_id s).ofReal_comp.pow n) using 1
  · ext x; simp
  · simp

private lemma hasDerivAt_real_pow (n : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ n) (((n : ℕ) : ℝ) * s ^ (n - 1)) s :=
  hasDerivAt_pow n s

private lemma hasDerivAt_complex_pow_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (f t) ^ n) (((n : ℕ) : ℂ) * (f x) ^ (n - 1) * f') x := by
  convert (hf.pow n) using 1

private lemma hasDerivAt_real_pow_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (f t) ^ n) (((n : ℕ) : ℝ) * (f x) ^ (n - 1) * f') x := by
  convert (hf.pow n) using 1

/-! ### Mixed moments and characteristic-function derivatives -/

/-- Mixed moment `\mu_{\mathbf{q}}(t) = \mathbb{E}[X_1^{q_1}(t) \cdots X_m^{q_m}(t)]` of the
`m`-dimensional symmetric Markov random flight with speed `c`, switching intensity `lam`, and
time `t`, corresponding to equation . -/
def mixedMoment (m : ℕ) (c lam t : ℝ) (q : Fin m → ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin m), ∏ j : Fin m, (x j) ^ (q j)
    ∂randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t

/-- Unfolding lemma for `mixedMoment`. -/
theorem mixedMoment_def (m : ℕ) (c lam t : ℝ) (q : Fin m → ℕ) :
    mixedMoment m c lam t q =
      ∫ x : EuclideanSpace ℝ (Fin m), ∏ j : Fin m, (x j) ^ (q j)
        ∂randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t := by
  rfl

/-- At time `t = 0`, `mixedMoment m c lam 0 q` evaluates to `1` when `q = 0` and `0` otherwise. -/
@[simp]
theorem mixedMoment_zero_time {m : ℕ} (hm : 1 ≤ m) (c lam : ℝ) (q : Fin m → ℕ) :
    mixedMoment m c lam 0 q = if ∀ j : Fin m, q j = 0 then 1 else 0 := by
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simpa [finrank_euclideanSpace_fin] using hm
  rw [mixedMoment, randomFlightMeasure_zero_time (EuclideanSpace ℝ (Fin m)) hd c lam,
    integral_dirac]
  by_cases hq : ∀ j : Fin m, q j = 0
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    push Not at hq
    rcases hq with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Tuple of `∑ j, q j` standard basis vectors in `EuclideanSpace ℝ (Fin m)` obtained by repeating
`EuclideanSpace.single j 1` with multiplicity `q j` for each coordinate `j : Fin m`. -/
def multiIndexBasisTuple {m : ℕ} (q : Fin m → ℕ) :
    Fin (∑ j : Fin m, q j) → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ EuclideanSpace.single ((sigmaFinEquiv q).symm i).1 1

private lemma prod_inner_multiIndexBasisTuple {m : ℕ} (q : Fin m → ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    (∏ i : Fin (∑ j : Fin m, q j), ⟪y, multiIndexBasisTuple q i⟫_ℝ) =
      ∏ j : Fin m, (y j) ^ (q j) := by
  calc
    (∏ i : Fin (∑ j : Fin m, q j), ⟪y, multiIndexBasisTuple q i⟫_ℝ) =
        ∏ p : Σ j : Fin m, Fin (q j), ⟪y, EuclideanSpace.single p.1 1⟫_ℝ := by
          refine Fintype.prod_equiv (sigmaFinEquiv q).symm _ _ fun i ↦ ?_
          simp [multiIndexBasisTuple]
    _ = ∏ j : Fin m, ∏ _ : Fin (q j), ⟪y, EuclideanSpace.single j 1⟫_ℝ :=
          Fintype.prod_sigma (fun p : Σ j : Fin m, Fin (q j) ↦ ⟪y, EuclideanSpace.single p.1 1⟫_ℝ)
    _ = ∏ j : Fin m, (y j) ^ (q j) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [inner_euclideanSpace_single_one]

private lemma flightTheta_neg_speed (d : ℕ) (c : ℝ) (n : ℕ) (r : ℝ) :
    flightTheta d (-c) n r = flightTheta d c n r := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [flightTheta_two_mul]
  · simp only [flightTheta_two_mul_add_one]
    congr 1
    rw [pow_mul, pow_mul]
    congr 1
    ring

private lemma flightGamma_neg_speed (d : ℕ) (c lam : ℝ) (n : ℕ) (r : ℝ) :
    flightGamma d (-c) lam n r = flightGamma d c lam n r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [flightGamma_of_two_le d (-c) lam (by omega), flightGamma_of_two_le d c lam (by omega),
        flightTheta_neg_speed]
      congr 2
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [ih (n + 2 - k) (by omega), flightTheta_neg_speed]

private lemma ae_norm_le_abs_randomFlightMeasure {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ y ∂randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t, ‖y‖ ≤ |c| * t := by
  let E := EuclideanSpace ℝ (Fin m)
  have hd : 1 ≤ Module.finrank ℝ E := by
    simpa [E, finrank_euclideanSpace_fin] using hm
  by_cases hc : 0 ≤ c
  · filter_upwards [ae_mem_closedBall_randomFlightMeasure E hd hc hlam ht] with y hy
    rw [Set.mem_ofPred_eq] at hy
    simpa [abs_of_nonneg hc] using hy
  · push Not at hc
    have hc_pos : 0 ≤ -c := by linarith
    have _ : IsProbabilityMeasure (randomFlightMeasure E (-c) lam t) :=
      isProbabilityMeasure_randomFlightMeasure E hd hlam ht (-c)
    have _ : IsProbabilityMeasure (randomFlightMeasure E c lam t) :=
      isProbabilityMeasure_randomFlightMeasure E hd hlam ht c
    have hmap : randomFlightMeasure E (-c) lam t =
        (randomFlightMeasure E c lam t).map (fun y : E ↦ -y) := by
      refine Measure.ext_of_charFun (funext fun α ↦ ?_)
      have h1 : charFun ((randomFlightMeasure E c lam t).map (fun y : E ↦ -y)) α =
          charFun (randomFlightMeasure E c lam t) (-α) := by
        rw [charFun_apply, charFun_apply,
          integral_map (continuous_neg.measurable.aemeasurable)
            (Continuous.aestronglyMeasurable (by fun_prop))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp
      rw [h1, charFun_randomFlightMeasure E hd (-c) hlam ht α,
        charFun_randomFlightMeasure E hd c hlam ht (-α), norm_neg]
      simp_rw [flightGamma_neg_speed]
    have hae_neg := ae_mem_closedBall_randomFlightMeasure E hd hc_pos hlam ht
    have hmeas_cb : MeasurableSet (closedBall (0 : E) (-c * t)) := measurableSet_closedBall
    rw [hmap] at hae_neg
    have hae_neg' := (ae_map_iff continuous_neg.measurable.aemeasurable hmeas_cb).mp hae_neg
    filter_upwards [hae_neg'] with y hy
    rw [Set.mem_ofPred_eq, dist_zero_right, norm_neg] at hy
    simpa [abs_of_neg hc] using hy

/-- **Equation  (characteristic-function derivative identity for mixed moments).**
For every positive dimension `m ≥ 1`, speed `c : ℝ`, switching rate `lam ≥ 0`, time `t ≥ 0`, and
multi-index `q : Fin m → ℕ`, the mixed moment `\mu_{\mathbf{q}}(t)` satisfies
`(\mu_{\mathbf{q}}(t) : ℂ) = (-i)^{∑ q_j} D^{∑ q_j} H(0, t)(e_1^{q_1}, ..., e_m^{q_m})`. -/
theorem mixedMoment_eq_iteratedFDeriv_charFun {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (q : Fin m → ℕ) :
    ((mixedMoment m c lam t q : ℝ) : ℂ) =
      (-Complex.I) ^ (∑ j : Fin m, q j) *
        iteratedFDeriv ℝ (∑ j : Fin m, q j)
          (charFun (randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t)) 0
          (multiIndexBasisTuple q) := by
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simpa [finrank_euclideanSpace_fin] using hm
  have _ : IsProbabilityMeasure (randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t) :=
    isProbabilityMeasure_randomFlightMeasure (EuclideanSpace ℝ (Fin m)) hd hlam ht c
  have hmem : MemLp (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      ((∑ j : Fin m, q j : ℕ) : ℝ≥0∞)
      (randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t) :=
    MemLp.of_bound aestronglyMeasurable_id (|c| * t)
      (ae_norm_le_abs_randomFlightMeasure hm c hlam ht)
  rw [iteratedFDeriv_charFun hmem (multiIndexBasisTuple q)]
  simp_rw [prod_inner_multiIndexBasisTuple q]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [← mul_assoc, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow, one_mul,
    mixedMoment, integral_complex_ofReal]

/-! ### Differentiation under the integral and series for coordinate slices -/

private lemma hasDerivAt_integral_mul_exp_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {R : ℝ} (hae : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (v w : E)
    (psi : E → ℂ) (hpsi_meas : AEStronglyMeasurable psi μ) {Bpsi : ℝ} (hBpsi : 0 ≤ Bpsi)
    (hpsi_bound : ∀ᵐ y ∂μ, ‖psi y‖ ≤ Bpsi) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ ∫ y, psi y * Complex.exp (((r * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ)
      (∫ y, (psi y * (((⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((s * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ)
      s := by
  let F : ℝ → E → ℂ :=
    fun r y ↦ psi y * Complex.exp (((r * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let F' : ℝ → E → ℂ :=
    fun r y ↦ (psi y * (((⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((r * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hexp_norm : ∀ (r : ℝ) (y : E),
      ‖Complex.exp (((r * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 := fun r y ↦ by
    rw [mul_comm, Complex.norm_exp_I_mul_ofReal]
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) μ := fun r ↦
    hpsi_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hF_int : Integrable (F s) μ := by
    refine Integrable.mono' (integrable_const Bpsi) (hF_meas s) ?_
    filter_upwards [hpsi_bound] with y hy
    simp only [F, norm_mul, hexp_norm, mul_one]
    exact hy
  have hF'_meas : AEStronglyMeasurable (F' s) μ :=
    (hpsi_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  have h_bound : ∀ᵐ y ∂μ, ∀ r ∈ (Set.univ : Set ℝ), ‖F' r y‖ ≤ Bpsi * (R * ‖v‖) := by
    filter_upwards [hae, hpsi_bound] with y hy hpsiy r _
    have hinner : |⟪y, v⟫_ℝ| ≤ R * ‖v‖ :=
      (abs_real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg v))
    simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      hexp_norm]
    exact mul_le_mul hpsiy hinner (abs_nonneg _) hBpsi
  have h_diff : ∀ᵐ y ∂μ, ∀ r ∈ (Set.univ : Set ℝ), HasDerivAt (F · y) (F' r y) r := by
    refine Filter.Eventually.of_forall fun y r _ ↦ ?_
    have hlin : HasDerivAt (fun x : ℝ ↦ ((x * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I)
        (((⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ) ⟪y, v⟫_ℝ r := by
        simpa using (hasDerivAt_id r |>.mul_const ⟪y, v⟫_ℝ).add_const ⟪y, w⟫_ℝ
      simpa using h1.ofReal_comp.mul_const Complex.I
    have hexp := hlin.cexp
    simpa [F, F', mul_assoc, mul_left_comm, mul_comm] using hexp.const_mul (psi y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (integrable_const _) h_diff).2

private lemma deriv_charFun_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {R : ℝ} (hae : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (v w : E) (s : ℝ) :
    deriv (fun r : ℝ ↦ charFun μ (r • v + w)) s =
      ∫ y, (((⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((s * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ := by
  have hfun : (fun r : ℝ ↦ charFun μ (r • v + w)) =
      fun r : ℝ ↦
        ∫ y, (1 : ℂ) * Complex.exp (((r * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ := by
    ext r
    rw [charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [one_mul, inner_add_right, real_inner_smul_right]
  rw [hfun]
  have hd := hasDerivAt_integral_mul_exp_inner hae v w (fun _ ↦ (1 : ℂ))
    aestronglyMeasurable_const zero_le_one (Filter.Eventually.of_forall fun _ ↦ by simp) s
  simpa only [one_mul] using hd.deriv

private lemma second_deriv_charFun_slice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 0 ≤ R) (hae : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (v w : E) (s : ℝ) :
    deriv (deriv (fun r : ℝ ↦ charFun μ (r • v + w))) s =
      ∫ y, (((⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) ^ 2 *
        Complex.exp (((s * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ := by
  have hfun : deriv (fun r : ℝ ↦ charFun μ (r • v + w)) =
      fun r : ℝ ↦ ∫ y, (((⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((r * ⟪y, v⟫_ℝ + ⟪y, w⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ :=
    funext (deriv_charFun_slice hae v w)
  rw [hfun]
  have hd := hasDerivAt_integral_mul_exp_inner hae v w
    (fun y ↦ ((⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I)
    (Continuous.aestronglyMeasurable (by fun_prop)) (Bpsi := R * ‖v‖) (by positivity)
    (hae.mono fun y hy ↦ by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact (abs_real_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg v)))
    s
  simpa only [sq] using hd.deriv

private lemma summable_exp_majorant (t A : ℝ) :
    Summable fun n : ℕ ↦ (|t| ^ n / (n.factorial : ℝ)) * ((n : ℝ) + 1) ^ 4 * A ^ n := by
  have hpoly : ∀ n : ℕ, ((n : ℝ) + 1) ^ 4 ≤ (16 : ℝ) ^ n := by
    intro n
    have hn1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    calc
      ((n : ℝ) + 1) ^ 4 ≤ ((2 : ℝ) ^ n) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hn1 4
      _ = ((2 : ℝ) ^ 4) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (16 : ℝ) ^ n := by norm_num
  by_cases hA : 0 ≤ A
  · refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((NormedSpace.expSeries_div_hasSum_exp (16 * |t| * A)).summable)
    calc
      (|t| ^ n / (n.factorial : ℝ)) * ((n : ℝ) + 1) ^ 4 * A ^ n ≤
          (|t| ^ n / (n.factorial : ℝ)) * (16 : ℝ) ^ n * A ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpoly n) (by positivity)) (by positivity)
      _ = (16 * |t| * A) ^ n / (n.factorial : ℝ) := by
        rw [mul_pow, mul_pow]
        ring
  · push Not at hA
    have hsum_abs : Summable fun n : ℕ ↦
        (|t| ^ n / (n.factorial : ℝ)) * ((n : ℝ) + 1) ^ 4 * |A| ^ n := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
        ((NormedSpace.expSeries_div_hasSum_exp (16 * |t| * |A|)).summable)
      calc
        (|t| ^ n / (n.factorial : ℝ)) * ((n : ℝ) + 1) ^ 4 * |A| ^ n ≤
            (|t| ^ n / (n.factorial : ℝ)) * (16 : ℝ) ^ n * |A| ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpoly n) (by positivity)) (by positivity)
        _ = (16 * |t| * |A|) ^ n / (n.factorial : ℝ) := by
          rw [mul_pow, mul_pow]
          ring
    exact Summable.of_norm_bounded hsum_abs fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]

private lemma second_deriv_ofReal_mul_tsum_at_zero
    {g g' g'' : ℕ → ℝ → ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hg1 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g n) (g' n s) s)
    (hg2 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g' n) (g'' n s) s)
    (hbnd1 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → ‖g' n s‖ ≤ u n)
    (hbnd2 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → ‖g'' n s‖ ≤ u n)
    (hsum0 : Summable fun n : ℕ ↦ g n 0) (C : ℝ) :
    deriv (deriv (fun s : ℝ ↦ ((C * ∑' n : ℕ, g n s : ℝ) : ℂ))) 0 =
      ((C * ∑' n : ℕ, g'' n 0 : ℝ) : ℂ) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum_g'0 : Summable fun n : ℕ ↦ g' n 0 :=
    Summable.of_norm_bounded hu fun n ↦ hbnd1 n 0 h0_mem
  have hd_tsum1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, g n x) (∑' n : ℕ, g' n s) s := fun s hs ↦
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg1 hbnd1 h0_mem hsum0 hs
  have hd_tsum2 : HasDerivAt (fun x : ℝ ↦ ∑' n : ℕ, g' n x) (∑' n : ℕ, g'' n 0) 0 :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg2 hbnd2 h0_mem hsum_g'0 h0_mem
  have hd1_ev : deriv (fun s : ℝ ↦ ((C * ∑' n : ℕ, g n s : ℝ) : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ ((C * ∑' n : ℕ, g' n s : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with s hs
    exact (((hd_tsum1 s hs).const_mul C).ofReal_comp).deriv
  rw [Filter.EventuallyEq.deriv_eq hd1_ev]
  exact ((hd_tsum2.const_mul C).ofReal_comp).deriv

/-! ### `1`-marginal second partial operator at zero -/

/-- Second partial derivative with respect to the `j`-th coordinate at the origin:
`\partial^2 f / \partial \alpha_j^2 |_{\alpha = 0}`. -/
def secondPartialAtZero (m : ℕ) (j : Fin m) (f : EuclideanSpace ℝ (Fin m) → ℂ) : ℂ :=
  deriv (deriv (fun s : ℝ ↦ f (s • EuclideanSpace.single j 1))) 0

/-- Evaluating `secondPartialAtZero m j` on the characteristic function of the random flight yields
`-(\mu_{(0,\dots,2,\dots,0)}(t) : ℂ)`. -/
theorem secondPartialAtZero_charFun_eq_neg_mixedMoment {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (j : Fin m) :
    secondPartialAtZero m j (charFun (randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t)) =
      -((mixedMoment m c lam t (Function.update 0 j 2) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hd : 1 ≤ Module.finrank ℝ E := by
    simpa [E, finrank_euclideanSpace_fin] using hm
  let μ := randomFlightMeasure E c lam t
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_randomFlightMeasure E hd hlam ht c
  have hae : ∀ᵐ y ∂μ, ‖y‖ ≤ |c| * t := ae_norm_le_abs_randomFlightMeasure hm c hlam ht
  have h2 := second_deriv_charFun_slice (by positivity : 0 ≤ |c| * t) hae
    (EuclideanSpace.single j 1) 0 0
  have hslice : (fun r : ℝ ↦ charFun μ (r • EuclideanSpace.single j 1)) =
      fun r : ℝ ↦ charFun μ (r • EuclideanSpace.single j 1 + 0) := by
    ext r; simp
  rw [secondPartialAtZero, hslice, h2]
  have hint : (∫ y : E, (((⟪y, EuclideanSpace.single j 1⟫_ℝ : ℝ) : ℂ) * Complex.I) ^ 2 *
      Complex.exp (((0 * ⟪y, EuclideanSpace.single j 1⟫_ℝ + ⟪y, 0⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ) =
      ∫ y : E, (((-((y j) ^ 2 : ℝ) : ℝ) : ℂ)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [inner_euclideanSpace_single_one]
    simp only [zero_mul, inner_zero_right, add_zero, Complex.ofReal_zero, Complex.exp_zero,
      mul_one, mul_pow, Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_neg]
    ring
  rw [hint, integral_complex_ofReal, integral_neg, Complex.ofReal_neg]
  congr 2
  rw [mixedMoment]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hprod : ∏ i : Fin m, (y i) ^ (Function.update (0 : Fin m → ℕ) j 2 i) = (y j) ^ 2 := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      simp [Function.update_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  dsimp only
  exact hprod.symm

/-- Action of `secondPartialAtZero m j` on even powers `‖α‖^(2k)` (`2` at `k = 1`,
`0` otherwise). -/
theorem secondPartialAtZero_norm_pow (m : ℕ) (j : Fin m) (k : ℕ) :
    secondPartialAtZero m j (fun α : EuclideanSpace ℝ (Fin m) ↦ ((‖α‖ ^ (2 * k) : ℝ) : ℂ)) =
      if k = 1 then 2 else 0 := by
  have hnorm : ∀ s : ℝ, ‖s • EuclideanSpace.single j (1 : ℝ)‖ ^ (2 * k) = s ^ (2 * k) := by
    intro s
    rw [norm_smul, norm_euclideanSpace_single_one, Real.norm_eq_abs, mul_one, pow_mul,
      sq_abs, ← pow_mul]
  have hfun : (fun s : ℝ ↦ ((‖s • EuclideanSpace.single j (1 : ℝ)‖ ^ (2 * k) : ℝ) : ℂ)) =
      fun s : ℝ ↦ ((s : ℂ) ^ (2 * k)) := by
    ext s
    rw [hnorm s, Complex.ofReal_pow]
  rw [secondPartialAtZero, hfun]
  rcases k with _ | _ | k
  · simp
  · have hd1 : deriv (fun s : ℝ ↦ (s : ℂ) ^ (2 * 1)) = fun s : ℝ ↦ 2 * (s : ℂ) := by
      ext s
      simpa using (hasDerivAt_ofReal_pow 2 s).deriv
    rw [hd1]
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 : ℂ))
    rw [hd2.deriv]
    simp
  · have hd1 : deriv (fun s : ℝ ↦ (s : ℂ) ^ (2 * (k + 2))) =
        fun s : ℝ ↦ ((2 * (k + 2) : ℕ) : ℂ) * (s : ℂ) ^ (2 * (k + 2) - 1) := by
      ext s
      exact (hasDerivAt_ofReal_pow (2 * (k + 2)) s).deriv
    rw [hd1]
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ ((2 * (k + 2) : ℕ) : ℂ) * (s : ℂ) ^ (2 * (k + 2) - 1))
        (((2 * (k + 2) : ℕ) : ℂ) * (((2 * (k + 2) - 1 : ℕ) : ℂ) *
          (0 : ℂ) ^ (2 * (k + 2) - 1 - 1))) (0 : ℝ) := by
      simpa using ((hasDerivAt_ofReal_pow (2 * (k + 2) - 1) 0).const_mul _)
    rw [hd2.deriv]
    have hpos : 2 * (k + 2) - 1 - 1 ≠ 0 := by omega
    simp [zero_pow hpos]

/-- Shifted series representation of the `1`-marginal second moment
`\mu_{(0,\dots,2,\dots,0)}(t)` in terms of the radial coefficients
`(flightGammaPoly m c lam (n + 3)).coeff 1`. -/
theorem mixedMoment_single_two_eq_tsum {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) (j : Fin m) :
    mixedMoment m c lam t (Function.update 0 j 2) =
      Real.exp (-(lam * t)) *
        ∑' n : ℕ, t ^ (n + 2) / ((n + 2).factorial : ℝ) *
          (-2 * (flightGammaPoly m c lam (n + 3)).coeff 1) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hd : 1 ≤ Module.finrank ℝ E := by
    simpa [E, finrank_euclideanSpace_fin] using hm
  have hdim : Module.finrank ℝ E = m := by simp [E]
  let coeff (n k : ℕ) : ℝ := (flightGammaPoly m c lam (n + 1)).coeff k
  let g (n : ℕ) (s : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1), coeff n k * s ^ (2 * k)
  let g' (n : ℕ) (s : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1), coeff n k * ((2 * k : ℕ) : ℝ) * s ^ (2 * k - 1)
  let g'' (n : ℕ) (s : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        coeff n k * ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * s ^ (2 * k - 2)
  let u (n : ℕ) : ℝ := (|t| ^ n / (n.factorial : ℝ)) * ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n
  have hu : Summable u := summable_exp_majorant t (|lam| + 2 * |c|)
  have hg1 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g n) (g' n s) s :=
    fun n s _ ↦ by
      dsimp only [g, g']
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
      simpa [mul_assoc] using ((hasDerivAt_real_pow (2 * k) s).const_mul (coeff n k))
  have hg2 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g' n) (g'' n s) s :=
    fun n s _ ↦ by
      dsimp only [g', g'']
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
      have hsub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
      have hp := (hasDerivAt_real_pow (2 * k - 1) s).const_mul (coeff n k * ((2 * k : ℕ) : ℝ))
      rw [hsub] at hp
      simpa [mul_assoc] using hp
  have hbnd : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 →
      ‖g' n s‖ ≤ u n ∧ ‖g'' n s‖ ≤ u n := by
    intro n s hs
    have hs1 : |s| ≤ 1 := le_of_lt (abs_lt.mpr hs)
    have hcoeff_sum := sum_abs_coeff_flightGammaPoly_mul_pow_le hm
      (by omega : 1 ≤ n + 1) c lam (by norm_num : (0 : ℝ) ≤ 2)
    have hsum1 :
        |∑ k ∈ Finset.range (n / 2 + 1), coeff n k * ((2 * k : ℕ) : ℝ) * s ^ (2 * k - 1)| ≤
          ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.range (n / 2 + 1), |coeff n k * ((2 * k : ℕ) : ℝ) * s ^ (2 * k - 1)| ≤
            ∑ k ∈ Finset.range (n / 2 + 1),
              ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hk2 : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k ≤ n + 1)
          have hpow_s : |s ^ (2 * k - 1)| ≤ (2 : ℝ) ^ (2 * k) := by
            rw [abs_pow]
            exact (pow_le_one₀ (abs_nonneg s) hs1).trans (one_le_pow₀ (by norm_num))
          rw [abs_mul, abs_mul, Nat.abs_cast]
          calc
            |coeff n k| * ((2 * k : ℕ) : ℝ) * |s ^ (2 * k - 1)| ≤
                |coeff n k| * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * k) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hpow_s
                (abs_nonneg _) (by positivity)
              calc
                ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) + 1 := hk2
                _ = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
                _ ≤ ((n : ℝ) + 1) ^ 4 :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
            _ = ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by ring
        _ = ((n : ℝ) + 1) ^ 4 *
              ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
          rw [← Finset.mul_sum]; congr 2
        _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
    have hsum2 :
        |∑ k ∈ Finset.range (n / 2 + 1),
            coeff n k * ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * s ^ (2 * k - 2)| ≤
          ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.range (n / 2 + 1),
            |coeff n k * ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * s ^ (2 * k - 2)| ≤
            ∑ k ∈ Finset.range (n / 2 + 1),
              ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hk1 : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k ≤ n + 1)
          have hk2 : ((2 * k - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast (by omega : 2 * k - 1 ≤ n + 1)
          have hpow_s : |s ^ (2 * k - 2)| ≤ (2 : ℝ) ^ (2 * k) := by
            rw [abs_pow]
            exact (pow_le_one₀ (abs_nonneg s) hs1).trans (one_le_pow₀ (by norm_num))
          rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
          calc
            |coeff n k| * ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * |s ^ (2 * k - 2)| ≤
                |coeff n k| * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * k) := by
              rw [mul_assoc (|coeff n k|)]
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hpow_s
                (abs_nonneg _) (by positivity)
              calc
                ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ) ≤
                    ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
                  mul_le_mul hk1 hk2 (Nat.cast_nonneg _) (by positivity)
                _ = ((n : ℝ) + 1) ^ 2 := by ring
                _ ≤ ((n : ℝ) + 1) ^ 4 :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
            _ = ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by ring
        _ = ((n : ℝ) + 1) ^ 4 *
              ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
          rw [← Finset.mul_sum]; congr 2
        _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
    refine ⟨?_, ?_⟩
    · dsimp only [g', u]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    · dsimp only [g'', u]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
  have hsum_g0 : Summable fun n : ℕ ↦ g n 0 := by
    refine Summable.of_norm_bounded hu fun n ↦ ?_
    have hcoeff_sum := sum_abs_coeff_flightGammaPoly_mul_pow_le hm
      (by omega : 1 ≤ n + 1) c lam (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [g, u]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Finset.range (n / 2 + 1), |coeff n k * (0 : ℝ) ^ (2 * k)| ≤
          ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_pow, abs_zero]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_refl 0) (by norm_num) (2 * k)) (abs_nonneg _)
      _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
        calc
          ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) ≤
              (|lam| + 2 * |c|) ^ n := by
            simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
          _ = 1 * (|lam| + 2 * |c|) ^ n := (one_mul _).symm
          _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n :=
            mul_le_mul_of_nonneg_right
              (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
  have hchar_slice : ∀ s : ℝ,
      charFun (randomFlightMeasure E c lam t) (s • EuclideanSpace.single j 1) =
        ((Real.exp (-(lam * t)) * ∑' n : ℕ, g n s : ℝ) : ℂ) := by
    intro s
    rw [charFun_randomFlightMeasure E hd c hlam ht (s • EuclideanSpace.single j 1), hdim]
    let r0 : ℝ := ‖s • EuclideanSpace.single j (1 : ℝ)‖
    have hnorm : r0 ^ 2 = s ^ 2 := by
      dsimp only [r0]
      rw [norm_smul, norm_euclideanSpace_single_one, Real.norm_eq_abs, mul_one, sq_abs]
    have hsumm_n : Summable fun n : ℕ ↦
        flightGamma m c lam (n + 1) r0 / (n.factorial : ℝ) * t ^ n := by
      refine Summable.of_norm_bounded
        ((NormedSpace.expSeries_div_hasSum_exp ((|lam| + |c| * |s|) * |t|)).summable) fun n ↦ ?_
      have hr0_eq : r0 = |s| := by
        dsimp only [r0]
        rw [norm_smul, norm_euclideanSpace_single_one, Real.norm_eq_abs, mul_one]
      rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow, hr0_eq]
      have hfg := abs_flightGamma_le hm (by omega : 1 ≤ n + 1) c lam |s|
      rw [abs_abs] at hfg
      calc
        |(flightGamma m c lam (n + 1) |s|)| / (n.factorial : ℝ) * |t| ^ n ≤
            (|lam| + |c| * |s|) ^ n / (n.factorial : ℝ) * |t| ^ n :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hfg (by positivity))
            (by positivity)
        _ = ((|lam| + |c| * |s|) * |t|) ^ n / (n.factorial : ℝ) := by
          rw [mul_pow]; ring
    have hfactor :
        (∑' N : ℕ, ((Real.exp (-(lam * t)) *
          (flightGamma m c lam (N + 1) r0 / (N.factorial : ℝ) * t ^ N) : ℝ) : ℂ)) =
        ((Real.exp (-(lam * t)) *
          ∑' n : ℕ, flightGamma m c lam (n + 1) r0 / (n.factorial : ℝ) * t ^ n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_tsum, tsum_mul_left]
    rw [hfactor]
    congr 2
    refine tsum_congr fun n ↦ ?_
    rw [flightGamma_eq_sum_coeff m c lam (by omega : 1 ≤ n + 1)]
    have hpow : ∀ k : ℕ, r0 ^ (2 * k) = s ^ (2 * k) := fun k ↦ by
      rw [pow_mul, hnorm, ← pow_mul]
    simp_rw [hpow]
    have hrange : (n + 1 - 1) / 2 + 1 = n / 2 + 1 := by omega
    dsimp only [g, coeff]
    rw [hrange]
    ring
  have hcomp_deriv :
      secondPartialAtZero m j (charFun (randomFlightMeasure E c lam t)) =
        ((Real.exp (-(lam * t)) * ∑' n : ℕ, g'' n 0 : ℝ) : ℂ) := by
    rw [secondPartialAtZero, funext hchar_slice]
    exact second_deriv_ofReal_mul_tsum_at_zero hu hg1 hg2
      (fun n s hs ↦ (hbnd n s hs).1) (fun n s hs ↦ (hbnd n s hs).2) hsum_g0 _
  have htsum_g''0 : (∑' n : ℕ, g'' n 0) =
      ∑' n : ℕ, t ^ (n + 2) / ((n + 2).factorial : ℝ) *
        (2 * (flightGammaPoly m c lam (n + 3)).coeff 1) := by
    have hsumm_g''0 : Summable fun n : ℕ ↦ g'' n 0 :=
      Summable.of_norm_bounded hu fun n ↦ (hbnd n 0 ⟨by norm_num, by norm_num⟩).2
    rw [← hsumm_g''0.sum_add_tsum_nat_add 2]
    have hinit : ∑ i ∈ Finset.range 2, g'' i 0 = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [g'']
    rw [hinit, zero_add]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g'', coeff]
    have hmem1 : 1 ∈ Finset.range ((n + 2) / 2 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one, pow_zero, mul_one]
      have hidx : n + 2 + 1 = n + 3 := by omega
      rw [hidx]
      ring
    · intro k _ hk1
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hpos : 2 * k - 2 ≠ 0 := by omega
        simp [zero_pow hpos]
    · intro hnot
      exact absurd hmem1 hnot
  have hcomplex := (secondPartialAtZero_charFun_eq_neg_mixedMoment hm c hlam ht j).symm.trans
    (hcomp_deriv.trans (by rw [htsum_g''0]))
  have hreal := congrArg Complex.re hcomplex
  simp only [Complex.neg_re, Complex.ofReal_re] at hreal
  have hshift :
      -(Real.exp (-(lam * t)) *
        ∑' n : ℕ, t ^ (n + 2) / ((n + 2).factorial : ℝ) *
          (2 * (flightGammaPoly m c lam (n + 3)).coeff 1)) =
      Real.exp (-(lam * t)) *
        ∑' n : ℕ, t ^ (n + 2) / ((n + 2).factorial : ℝ) *
          (-2 * (flightGammaPoly m c lam (n + 3)).coeff 1) := by
    rw [← mul_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun n ↦ by ring
  linarith

/-! ### Kolesnik's mixed fourth-order operator `\mathcal{A}` -/

/-- Kolesnik's mixed fourth-order partial differential operator `\mathcal{A}` at the origin,
defined as
`\partial^4 f / (\partial \alpha_{j_1}^2 \partial \alpha_{j_2}^2) |_{\alpha = 0}`. -/
def mixedFourthPartialAtZero (m : ℕ) (j₁ j₂ : Fin m) (f : EuclideanSpace ℝ (Fin m) → ℂ) : ℂ :=
  deriv (deriv (fun s : ℝ ↦
    deriv (deriv (fun u : ℝ ↦
      f (s • EuclideanSpace.single j₁ 1 + u • EuclideanSpace.single j₂ 1))) 0)) 0

/-- **Equation :** for distinct coordinates `j₁ ≠ j₂`, applying
`mixedFourthPartialAtZero m j₁ j₂` to the characteristic function of the random flight yields
`(\mu_{(0,\dots,2,\dots,2,\dots,0)}(t) : ℂ)`. -/
theorem mixedFourthPartialAtZero_charFun_eq_mixedMoment {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    mixedFourthPartialAtZero m j₁ j₂
        (charFun (randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t)) =
      ((mixedMoment m c lam t (Function.update (Function.update 0 j₁ 2) j₂ 2) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hd : 1 ≤ Module.finrank ℝ E := by
    simpa [E, finrank_euclideanSpace_fin] using hm
  let μ := randomFlightMeasure E c lam t
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_randomFlightMeasure E hd hlam ht c
  have hae : ∀ᵐ y ∂μ, ‖y‖ ≤ |c| * t := ae_norm_le_abs_randomFlightMeasure hm c hlam ht
  let e₁ : E := EuclideanSpace.single j₁ 1
  let e₂ : E := EuclideanSpace.single j₂ 1
  have hinner_u : ∀ (s : ℝ),
      deriv (deriv (fun u : ℝ ↦ charFun μ (s • e₁ + u • e₂))) 0 =
        ∫ y : E, (-((y j₂) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((s * ⟪y, e₁⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ := by
    intro s
    have hcomm : (fun u : ℝ ↦ charFun μ (s • e₁ + u • e₂)) =
        fun u : ℝ ↦ charFun μ (u • e₂ + s • e₁) := by
      ext u; rw [add_comm]
    rw [hcomm, second_deriv_charFun_slice (by positivity : 0 ≤ |c| * t) hae e₂ (s • e₁) 0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [e₂]
    rw [inner_euclideanSpace_single_one, real_inner_smul_right]
    push_cast
    simp only [zero_mul, zero_add]
    rw [mul_pow, Complex.I_sq]
    ring
  dsimp only [μ, e₁, e₂] at hinner_u
  rw [mixedFourthPartialAtZero, funext hinner_u]
  let B2 : ℝ := (|c| * t) ^ 2
  have hB2_nonneg : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hφ_bound : ∀ᵐ y ∂μ, ‖(-((y j₂) ^ 2 : ℝ) : ℂ)‖ ≤ B2 := by
    filter_upwards [hae] with y hy
    simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    have hyj : |y j₂| ≤ |c| * t := by
      rw [← inner_euclideanSpace_single_one y j₂]
      calc
        |⟪y, EuclideanSpace.single j₂ (1 : ℝ)⟫_ℝ| ≤
            ‖y‖ * ‖EuclideanSpace.single j₂ (1 : ℝ)‖ := abs_real_inner_le_norm _ _
        _ = ‖y‖ := by rw [norm_euclideanSpace_single_one, mul_one]
        _ ≤ |c| * t := hy
    dsimp only [B2]
    exact pow_le_pow_left₀ (abs_nonneg _) hyj 2
  have hd_s1 : deriv (fun s : ℝ ↦
      ∫ y : E, (-((y j₂) ^ 2 : ℝ) : ℂ) * Complex.exp (((s * ⟪y, e₁⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ) =
      fun s : ℝ ↦
        ∫ y : E, ((-((y j₂) ^ 2 : ℝ) : ℂ) * (((⟪y, e₁⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((s * ⟪y, e₁⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ := by
    ext s
    have hd := hasDerivAt_integral_mul_exp_inner hae e₁ 0
      (fun y : E ↦ (-((y j₂) ^ 2 : ℝ) : ℂ))
      (Continuous.aestronglyMeasurable (by dsimp only [E]; fun_prop))
      hB2_nonneg hφ_bound s
    simpa only [inner_zero_right, add_zero] using hd.deriv
  rw [hd_s1]
  have hd_s2 := hasDerivAt_integral_mul_exp_inner hae e₁ 0
    (fun y : E ↦ (-((y j₂) ^ 2 : ℝ) : ℂ) * (((⟪y, e₁⟫_ℝ : ℝ) : ℂ) * Complex.I))
    (Continuous.aestronglyMeasurable (by dsimp only [E]; fun_prop))
    (Bpsi := B2 * (|c| * t * ‖e₁‖)) (by positivity)
    ((hae.and hφ_bound).mono fun y ⟨hy, hφ⟩ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hinner : |⟪y, e₁⟫_ℝ| ≤ |c| * t * ‖e₁‖ :=
        (abs_real_inner_le_norm y e₁).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg e₁))
      exact mul_le_mul hφ hinner (abs_nonneg _) hB2_nonneg)
    0
  have hd_s2' : deriv (fun s : ℝ ↦
      ∫ y : E, ((-((y j₂) ^ 2 : ℝ) : ℂ) * (((⟪y, e₁⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((s * ⟪y, e₁⟫_ℝ : ℝ) : ℂ) * Complex.I) ∂μ) 0 =
      ∫ y : E, (((y j₁) ^ 2 * (y j₂) ^ 2 : ℝ) : ℂ) ∂μ := by
    have h0 := hd_s2.deriv
    simp only [inner_zero_right, add_zero] at h0
    rw [h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [e₁]
    rw [inner_euclideanSpace_single_one]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_mul,
      Complex.ofReal_pow]
    calc
      -((y j₂ : ℂ) ^ 2) * ((y j₁ : ℂ) * Complex.I) * ((y j₁ : ℂ) * Complex.I) =
          -((y j₂ : ℂ) ^ 2) * (y j₁ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (y j₁ : ℂ) ^ 2 * (y j₂ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [hd_s2', integral_complex_ofReal]
  congr 1
  rw [mixedMoment]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  let q : Fin m → ℕ := Function.update (Function.update 0 j₁ 2) j₂ 2
  have hprod : ∏ i : Fin m, (y i) ^ (q i) = (y j₁) ^ 2 * (y j₂) ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase j₁).erase j₂, (y i) ^ (q i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      simp [q, Function.update_of_ne hi.1, Function.update_of_ne hi.2.1]
    simp [q, Function.update_of_ne hj, hrest]
  exact hprod.symm

/-- **Equation :** for distinct coordinates `j₁ ≠ j₂`, applying Kolesnik's
operator `\mathcal{A}` (`mixedFourthPartialAtZero m j₁ j₂`) to `‖α‖^(2k)` evaluates to `8` when
`k = 2` and `0` for all `k ≠ 2`. -/
theorem mixedFourthPartialAtZero_norm_pow (m : ℕ) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) (k : ℕ) :
    mixedFourthPartialAtZero m j₁ j₂
        (fun α : EuclideanSpace ℝ (Fin m) ↦ ((‖α‖ ^ (2 * k) : ℝ) : ℂ)) =
      if k = 2 then 8 else 0 := by
  let e₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j₁ 1
  let e₂ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j₂ 1
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := inner_euclideanSpace_single_ne hj
  have hnorm_sq : ∀ (s u : ℝ), ‖s • e₁ + u • e₂‖ ^ 2 = s ^ 2 + u ^ 2 := by
    intro s u
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      horth, mul_zero, mul_zero, mul_zero, add_zero]
    dsimp only [e₁, e₂]
    rw [norm_euclideanSpace_single_one, norm_euclideanSpace_single_one, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  have hslice_u : ∀ (s u : ℝ),
      ((‖s • e₁ + u • e₂‖ ^ (2 * k) : ℝ) : ℂ) = ((s : ℂ) ^ 2 + (u : ℂ) ^ 2) ^ k := by
    intro s u
    rw [pow_mul, hnorm_sq s u]
    push_cast
    rfl
  have hdu2 : ∀ s : ℝ,
      deriv (deriv (fun u : ℝ ↦ ((‖s • e₁ + u • e₂‖ ^ (2 * k) : ℝ) : ℂ))) 0 =
        if k = 0 then 0 else 2 * (k : ℂ) * (s : ℂ) ^ (2 * (k - 1)) := by
    intro s
    have hf : (fun u : ℝ ↦ ((‖s • e₁ + u • e₂‖ ^ (2 * k) : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((s : ℂ) ^ 2 + (u : ℂ) ^ 2) ^ k := funext (hslice_u s)
    rw [hf]
    rcases k with _ | k
    · simp
    · have hd1 : deriv (fun u : ℝ ↦ ((s : ℂ) ^ 2 + (u : ℂ) ^ 2) ^ (k + 1)) =
          fun u : ℝ ↦ ((k + 1 : ℕ) : ℂ) * ((s : ℂ) ^ 2 + (u : ℂ) ^ 2) ^ k * (2 * (u : ℂ)) := by
        ext u
        have hu : HasDerivAt (fun x : ℝ ↦ (s : ℂ) ^ 2 + (x : ℂ) ^ 2) (2 * (u : ℂ)) u := by
          simpa using (hasDerivAt_ofReal_pow 2 u).const_add ((s : ℂ) ^ 2)
        simpa using (hasDerivAt_complex_pow_comp hu (k + 1)).deriv
      rw [hd1]
      have hd2 : HasDerivAt
          (fun u : ℝ ↦ ((k + 1 : ℕ) : ℂ) * ((s : ℂ) ^ 2 + (u : ℂ) ^ 2) ^ k * (2 * (u : ℂ)))
          (((k + 1 : ℕ) : ℂ) * ((s : ℂ) ^ 2 + (0 : ℂ) ^ 2) ^ k * 2) 0 := by
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (x : ℂ)) 2 (0 : ℝ) := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 : ℂ))
        have hu : HasDerivAt (fun x : ℝ ↦ (s : ℂ) ^ 2 + (x : ℂ) ^ 2) (2 * (0 : ℂ)) (0 : ℝ) := by
          simpa using (hasDerivAt_ofReal_pow 2 0).const_add ((s : ℂ) ^ 2)
        have hleft := (hasDerivAt_complex_pow_comp hu k).const_mul ((k + 1 : ℕ) : ℂ)
        convert hleft.mul hlin using 1
        simp
      rw [hd2.deriv]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Nat.add_sub_cancel, ← pow_mul]
      ring
  dsimp only [e₁, e₂] at hdu2
  rw [mixedFourthPartialAtZero]
  simp_rw [hdu2]
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp only [Nat.reduceAdd, Nat.reduceSub, Nat.mul_one, OfNat.ofNat_ne_zero, ↓reduceIte]
    have hd1 : deriv (fun s : ℝ ↦ 2 * ((2 : ℕ) : ℂ) * (s : ℂ) ^ 2) =
        fun s : ℝ ↦ 8 * (s : ℂ) := by
      ext s
      have h1 := (hasDerivAt_ofReal_pow 2 s).const_mul (2 * ((2 : ℕ) : ℂ))
      convert h1.deriv using 1
      norm_num
      ring
    rw [hd1]
    have hd2 : HasDerivAt (fun s : ℝ ↦ 8 * (s : ℂ)) 8 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (8 : ℂ))
    rw [hd2.deriv]
  · have hd1 : deriv (fun s : ℝ ↦
        if k + 3 = 0 then (0 : ℂ) else 2 * ((k + 3 : ℕ) : ℂ) * (s : ℂ) ^ (2 * (k + 3 - 1))) =
        fun s : ℝ ↦
          2 * ((k + 3 : ℕ) : ℂ) * ((2 * (k + 2) : ℕ) : ℂ) * (s : ℂ) ^ (2 * (k + 2) - 1) := by
      ext s
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      have h1 := (hasDerivAt_ofReal_pow (2 * (k + 2)) s).const_mul (2 * ((k + 3 : ℕ) : ℂ))
      simpa [mul_assoc] using h1.deriv
    rw [hd1]
    have hd2 : HasDerivAt
        (fun s : ℝ ↦
          2 * ((k + 3 : ℕ) : ℂ) * ((2 * (k + 2) : ℕ) : ℂ) * (s : ℂ) ^ (2 * (k + 2) - 1))
        (2 * ((k + 3 : ℕ) : ℂ) * ((2 * (k + 2) : ℕ) : ℂ) *
          (((2 * (k + 2) - 1 : ℕ) : ℂ) * (0 : ℂ) ^ (2 * (k + 2) - 1 - 1))) (0 : ℝ) := by
      simpa using ((hasDerivAt_ofReal_pow (2 * (k + 2) - 1) 0).const_mul _)
    rw [hd2.deriv]
    have hpos : 2 * (k + 2) - 1 - 1 ≠ 0 := by omega
    simp [zero_pow hpos]

/-- **Equation :** for distinct coordinates `j₁ ≠ j₂`, applying Kolesnik's
operator `\mathcal{A}` (`mixedFourthPartialAtZero m j₁ j₂`) to the characteristic function series
yields `exp(-(lam * t)) * ∑' n : ℕ, t^(n + 4) / (n + 4)! *
(8 * (flightGammaPoly m c lam (n + 5)).coeff 2)`. -/
theorem mixedFourthPartialAtZero_charFun_eq_tsum {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    mixedFourthPartialAtZero m j₁ j₂
        (charFun (randomFlightMeasure (EuclideanSpace ℝ (Fin m)) c lam t)) =
      ((Real.exp (-(lam * t)) *
        ∑' n : ℕ, t ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (8 * (flightGammaPoly m c lam (n + 5)).coeff 2) : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hd : 1 ≤ Module.finrank ℝ E := by
    simpa [E, finrank_euclideanSpace_fin] using hm
  have hdim : Module.finrank ℝ E = m := by simp [E]
  let e₁ : E := EuclideanSpace.single j₁ 1
  let e₂ : E := EuclideanSpace.single j₂ 1
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := inner_euclideanSpace_single_ne hj
  have hnorm_sq : ∀ (s u : ℝ), ‖s • e₁ + u • e₂‖ ^ 2 = s ^ 2 + u ^ 2 := by
    intro s u
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      horth, mul_zero, mul_zero, mul_zero, add_zero]
    dsimp only [e₁, e₂]
    rw [norm_euclideanSpace_single_one, norm_euclideanSpace_single_one, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  let coeff (n k : ℕ) : ℝ := (flightGammaPoly m c lam (n + 1)).coeff k
  let g_u (s : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1), coeff n k * (s ^ 2 + u ^ 2) ^ k
  let g_u' (s : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1), coeff n k * (k : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 1) * (2 * u)
  let g_u'' (s : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        coeff n k * (k : ℝ) *
          (((k - 1 : ℕ) : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 2) * (2 * u) ^ 2 +
            2 * (s ^ 2 + u ^ 2) ^ (k - 1))
  let M_bound (n : ℕ) : ℝ :=
    (|t| ^ n / (n.factorial : ℝ)) * ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n
  have hM : Summable M_bound := summable_exp_majorant t (|lam| + 2 * |c|)
  have hgu1 : ∀ (s : ℝ) (n : ℕ) (u : ℝ), u ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (g_u s n) (g_u' s n u) u := by
    intro s n u _
    dsimp only [g_u, g_u']
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
    have hq : HasDerivAt (fun x : ℝ ↦ s ^ 2 + x ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_real_pow 2 u).const_add (s ^ 2)
    simpa [mul_assoc] using ((hasDerivAt_real_pow_comp hq k).const_mul (coeff n k))
  have hgu2 : ∀ (s : ℝ) (n : ℕ) (u : ℝ), u ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (g_u' s n) (g_u'' s n u) u := by
    intro s n u _
    dsimp only [g_u', g_u'']
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
    have hq : HasDerivAt (fun x : ℝ ↦ s ^ 2 + x ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_real_pow 2 u).const_add (s ^ 2)
    have hsub : k - 1 - 1 = k - 2 := by omega
    have hleft := (hasDerivAt_real_pow_comp hq (k - 1)).const_mul (coeff n k * (k : ℝ))
    rw [hsub] at hleft
    have hright : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    convert hleft.mul hright using 1
    ring
  have hbnd_u : ∀ {s : ℝ}, s ∈ Set.Ioo (-1 : ℝ) 1 → ∀ (n : ℕ) (u : ℝ), u ∈ Set.Ioo (-1 : ℝ) 1 →
      ‖g_u' s n u‖ ≤ M_bound n ∧ ‖g_u'' s n u‖ ≤ M_bound n := by
    intro s hs n u hu
    have hs1 : |s| ≤ 1 := le_of_lt (abs_lt.mpr hs)
    have hu1 : |u| ≤ 1 := le_of_lt (abs_lt.mpr hu)
    have hq_le : |s ^ 2 + u ^ 2| ≤ 2 := by
      calc
        |s ^ 2 + u ^ 2| ≤ |s ^ 2| + |u ^ 2| := abs_add_le _ _
        _ = |s| ^ 2 + |u| ^ 2 := by simp [abs_pow]
        _ ≤ 1 ^ 2 + 1 ^ 2 := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hs1 2)
            (pow_le_pow_left₀ (abs_nonneg _) hu1 2)
        _ = 2 := by norm_num
    have hcoeff_sum := sum_abs_coeff_flightGammaPoly_mul_pow_le hm
      (by omega : 1 ≤ n + 1) c lam (by norm_num : (0 : ℝ) ≤ 2)
    have hsum1 :
        |∑ k ∈ Finset.range (n / 2 + 1),
            coeff n k * (k : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 1) * (2 * u)| ≤
          ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.range (n / 2 + 1),
            |coeff n k * (k : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 1) * (2 * u)| ≤
            ∑ k ∈ Finset.range (n / 2 + 1),
              ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hk2 : (2 * (k : ℝ)) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k ≤ n + 1)
          have hpow_q : |(s ^ 2 + u ^ 2) ^ (k - 1)| ≤ (2 : ℝ) ^ (2 * k) := by
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) hq_le _).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_mul, Nat.abs_ofNat]
          have hku : (k : ℝ) * (2 * |u|) ≤ (n : ℝ) + 1 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg u]
          have hku4 : (k : ℝ) * (2 * |u|) ≤ ((n : ℝ) + 1) ^ 4 := by
            calc
              (k : ℝ) * (2 * |u|) ≤ (n : ℝ) + 1 := hku
              _ = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
              _ ≤ ((n : ℝ) + 1) ^ 4 :=
                pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
          calc
            |coeff n k| * (k : ℝ) * |(s ^ 2 + u ^ 2) ^ (k - 1)| * (2 * |u|) =
                |coeff n k| * ((k : ℝ) * (2 * |u|)) * |(s ^ 2 + u ^ 2) ^ (k - 1)| := by ring
            _ ≤ |coeff n k| * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * k) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hku4 (abs_nonneg _)) hpow_q
                (abs_nonneg _) (by positivity)
            _ = ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by ring
        _ = ((n : ℝ) + 1) ^ 4 *
              ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
          rw [← Finset.mul_sum]; congr 2
        _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
    have hsum2 :
        |∑ k ∈ Finset.range (n / 2 + 1),
            coeff n k * (k : ℝ) *
              (((k - 1 : ℕ) : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 2) * (2 * u) ^ 2 +
                2 * (s ^ 2 + u ^ 2) ^ (k - 1))| ≤
          ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.range (n / 2 + 1),
            |coeff n k * (k : ℝ) *
              (((k - 1 : ℕ) : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 2) * (2 * u) ^ 2 +
                2 * (s ^ 2 + u ^ 2) ^ (k - 1))| ≤
            ∑ k ∈ Finset.range (n / 2 + 1),
              ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hpow1 : |(s ^ 2 + u ^ 2) ^ (k - 2)| ≤ (2 : ℝ) ^ (2 * k) := by
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) hq_le _).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have hpow2 : |(s ^ 2 + u ^ 2) ^ (k - 1)| ≤ (2 : ℝ) ^ (2 * k) := by
            rw [abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) hq_le _).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          have hu_sq : |(2 * u) ^ 2| ≤ 4 := by
            rw [abs_pow, abs_mul, Nat.abs_ofNat]
            nlinarith [abs_nonneg u]
          have hbr :
              |((k - 1 : ℕ) : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 2) * (2 * u) ^ 2 +
                2 * (s ^ 2 + u ^ 2) ^ (k - 1)| ≤
                (4 * (k : ℝ) + 2) * (2 : ℝ) ^ (2 * k) := by
            calc
              |((k - 1 : ℕ) : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 2) * (2 * u) ^ 2 +
                  2 * (s ^ 2 + u ^ 2) ^ (k - 1)| ≤
                  |((k - 1 : ℕ) : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 2) * (2 * u) ^ 2| +
                    |2 * (s ^ 2 + u ^ 2) ^ (k - 1)| := abs_add_le _ _
              _ = ((k - 1 : ℕ) : ℝ) * |(s ^ 2 + u ^ 2) ^ (k - 2)| * |(2 * u) ^ 2| +
                    2 * |(s ^ 2 + u ^ 2) ^ (k - 1)| := by
                  rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_ofNat]
              _ ≤ ((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * k) * 4 + 2 * (2 : ℝ) ^ (2 * k) := by
                  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hpow2 zero_le_two)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _))
                    hu_sq (abs_nonneg _) (by positivity)
              _ ≤ (4 * (k : ℝ) + 2) * (2 : ℝ) ^ (2 * k) := by
                  have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
                  nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (2 * k)]
          rw [abs_mul, abs_mul, Nat.abs_cast]
          have hk_quad : (k : ℝ) * (4 * (k : ℝ) + 2) ≤ ((n : ℝ) + 1) ^ 4 := by
            have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
            have h1 : (k : ℝ) * (4 * (k : ℝ) + 2) ≤ 4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
            have hpos : 0 ≤ (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by
              positivity
            linarith [show ((n : ℝ) + 1) ^ 4 =
              (n : ℝ) ^ 4 + 4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1 by ring]
          calc
            |coeff n k| * (k : ℝ) *
                |((k - 1 : ℕ) : ℝ) * (s ^ 2 + u ^ 2) ^ (k - 2) * (2 * u) ^ 2 +
                  2 * (s ^ 2 + u ^ 2) ^ (k - 1)| ≤
                (|coeff n k| * (k : ℝ)) * ((4 * (k : ℝ) + 2) * (2 : ℝ) ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left hbr (by positivity)
            _ = |coeff n k| * ((k : ℝ) * (4 * (k : ℝ) + 2)) * (2 : ℝ) ^ (2 * k) := by ring
            _ ≤ |coeff n k| * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * k) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk_quad (abs_nonneg _)) (by positivity)
            _ = ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by ring
        _ = ((n : ℝ) + 1) ^ 4 *
              ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
          rw [← Finset.mul_sum]; congr 2
        _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
    refine ⟨?_, ?_⟩
    · dsimp only [g_u', M_bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    · dsimp only [g_u'', M_bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
  have hchar_2d : ∀ (s u : ℝ),
      charFun (randomFlightMeasure E c lam t) (s • e₁ + u • e₂) =
        ((Real.exp (-(lam * t)) * ∑' n : ℕ, g_u s n u : ℝ) : ℂ) := by
    intro s u
    rw [charFun_randomFlightMeasure E hd c hlam ht (s • e₁ + u • e₂), hdim]
    let r2 : ℝ := ‖s • e₁ + u • e₂‖
    have hsumm_n : Summable fun n : ℕ ↦
        flightGamma m c lam (n + 1) r2 / (n.factorial : ℝ) * t ^ n := by
      refine Summable.of_norm_bounded
        ((NormedSpace.expSeries_div_hasSum_exp ((|lam| + |c| * r2) * |t|)).summable) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow]
      have hr2_nonneg : 0 ≤ r2 := norm_nonneg _
      have hfg := abs_flightGamma_le hm (by omega : 1 ≤ n + 1) c lam r2
      rw [abs_of_nonneg hr2_nonneg] at hfg
      calc
        |flightGamma m c lam (n + 1) r2| / (n.factorial : ℝ) * |t| ^ n ≤
            (|lam| + |c| * r2) ^ n / (n.factorial : ℝ) * |t| ^ n :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hfg (by positivity))
            (by positivity)
        _ = ((|lam| + |c| * r2) * |t|) ^ n / (n.factorial : ℝ) := by
          rw [mul_pow]; ring
    have hfactor :
        (∑' N : ℕ, ((Real.exp (-(lam * t)) *
          (flightGamma m c lam (N + 1) r2 / (N.factorial : ℝ) * t ^ N) : ℝ) : ℂ)) =
        ((Real.exp (-(lam * t)) *
          ∑' n : ℕ, flightGamma m c lam (n + 1) r2 / (n.factorial : ℝ) * t ^ n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_tsum, tsum_mul_left]
    rw [hfactor]
    congr 2
    refine tsum_congr fun n ↦ ?_
    rw [flightGamma_eq_sum_coeff m c lam (by omega : 1 ≤ n + 1)]
    have hpow : ∀ k : ℕ, r2 ^ (2 * k) = (s ^ 2 + u ^ 2) ^ k := fun k ↦ by
      rw [pow_mul, hnorm_sq s u]
    simp_rw [hpow]
    have hrange : (n + 1 - 1) / 2 + 1 = n / 2 + 1 := by omega
    dsimp only [g_u, coeff]
    rw [hrange]
    ring
  let g_s (n : ℕ) (s : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1), coeff n k * (2 * (k : ℝ)) * s ^ (2 * (k - 1))
  let g_s' (n : ℕ) (s : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        coeff n k * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) * s ^ (2 * (k - 1) - 1)
  let g_s'' (n : ℕ) (s : ℝ) : ℝ :=
    (t ^ n / (n.factorial : ℝ)) *
      ∑ k ∈ Finset.range (n / 2 + 1),
        coeff n k * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) *
          ((2 * (k - 1) - 1 : ℕ) : ℝ) * s ^ (2 * (k - 1) - 2)
  have hgu''_eq_gs : ∀ (n : ℕ) (s : ℝ), g_u'' s n 0 = g_s n s := by
    intro n s
    dsimp only [g_u'', g_s]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, zero_add, ← pow_mul]
      ring
  have hdu2_slice : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (deriv (fun u : ℝ ↦
        charFun (randomFlightMeasure E c lam t) (s • e₁ + u • e₂))) 0 =
        ((Real.exp (-(lam * t)) * ∑' n : ℕ, g_s n s : ℝ) : ℂ) := by
    intro s hs
    have hsum_gu0 : Summable fun n : ℕ ↦ g_u s n 0 := by
      refine Summable.of_norm_bounded hM fun n ↦ ?_
      have hcoeff_sum := sum_abs_coeff_flightGammaPoly_mul_pow_le hm
        (by omega : 1 ≤ n + 1) c lam (by norm_num : (0 : ℝ) ≤ 2)
      have hs1 : |s| ≤ 1 := le_of_lt (abs_lt.mpr hs)
      dsimp only [g_u, M_bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.range (n / 2 + 1), |coeff n k * (s ^ 2 + 0 ^ 2) ^ k| ≤
            ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_pow]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hs2 : |s ^ 2 + (0 : ℝ) ^ 2| ≤ (2 : ℝ) ^ 2 := by
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, abs_pow]
            exact (pow_le_one₀ (abs_nonneg s) hs1).trans (by norm_num)
          exact (pow_le_pow_left₀ (abs_nonneg _) hs2 k).trans (by rw [← pow_mul])
        _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
          calc
            ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) ≤
                (|lam| + 2 * |c|) ^ n := by
              simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
            _ = 1 * (|lam| + 2 * |c|) ^ n := (one_mul _).symm
            _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n :=
              mul_le_mul_of_nonneg_right
                (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
    rw [funext (hchar_2d s)]
    have hres := second_deriv_ofReal_mul_tsum_at_zero hM (hgu1 s) (hgu2 s)
      (fun n u hu ↦ (hbnd_u hs n u hu).1) (fun n u hu ↦ (hbnd_u hs n u hu).2) hsum_gu0
      (Real.exp (-(lam * t)))
    simp_rw [hgu''_eq_gs] at hres
    exact hres
  have hgs1 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g_s n) (g_s' n s) s :=
    fun n s _ ↦ by
      dsimp only [g_s, g_s']
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
      have hp := (hasDerivAt_real_pow (2 * (k - 1)) s).const_mul (coeff n k * (2 * (k : ℝ)))
      simpa [mul_assoc] using hp
  have hgs2 : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g_s' n) (g_s'' n s) s :=
    fun n s _ ↦ by
      dsimp only [g_s', g_s'']
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
      have hsub : 2 * (k - 1) - 1 - 1 = 2 * (k - 1) - 2 := by omega
      have hp := (hasDerivAt_real_pow (2 * (k - 1) - 1) s).const_mul
        (coeff n k * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ))
      rw [hsub] at hp
      simpa [mul_assoc] using hp
  have hbnd_s : ∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (-1 : ℝ) 1 →
      ‖g_s' n s‖ ≤ M_bound n ∧ ‖g_s'' n s‖ ≤ M_bound n := by
    intro n s hs
    have hs1 : |s| ≤ 1 := le_of_lt (abs_lt.mpr hs)
    have hcoeff_sum := sum_abs_coeff_flightGammaPoly_mul_pow_le hm
      (by omega : 1 ≤ n + 1) c lam (by norm_num : (0 : ℝ) ≤ 2)
    have hsum1 :
        |∑ k ∈ Finset.range (n / 2 + 1),
            coeff n k * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) * s ^ (2 * (k - 1) - 1)| ≤
          ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.range (n / 2 + 1),
            |coeff n k * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) * s ^ (2 * (k - 1) - 1)| ≤
            ∑ k ∈ Finset.range (n / 2 + 1),
              ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hk1 : 2 * (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k ≤ n + 1)
          have hk2 : ((2 * (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast (by omega : 2 * (k - 1) ≤ n + 1)
          have hpow_s : |s ^ (2 * (k - 1) - 1)| ≤ (2 : ℝ) ^ (2 * k) := by
            rw [abs_pow]
            exact (pow_le_one₀ (abs_nonneg s) hs1).trans (one_le_pow₀ (by norm_num))
          rw [abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, Nat.abs_cast, Nat.abs_cast]
          calc
            |coeff n k| * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) * |s ^ (2 * (k - 1) - 1)| ≤
                |coeff n k| * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * k) := by
              rw [mul_assoc (|coeff n k|)]
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hpow_s
                (abs_nonneg _) (by positivity)
              calc
                2 * (k : ℝ) * ((2 * (k - 1) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
                  mul_le_mul hk1 hk2 (Nat.cast_nonneg _) (by positivity)
                _ = ((n : ℝ) + 1) ^ 2 := by ring
                _ ≤ ((n : ℝ) + 1) ^ 4 :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
            _ = ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by ring
        _ = ((n : ℝ) + 1) ^ 4 *
              ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
          rw [← Finset.mul_sum]; congr 2
        _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
    have hsum2 :
        |∑ k ∈ Finset.range (n / 2 + 1),
            coeff n k * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) *
              ((2 * (k - 1) - 1 : ℕ) : ℝ) * s ^ (2 * (k - 1) - 2)| ≤
          ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ Finset.range (n / 2 + 1),
            |coeff n k * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) *
              ((2 * (k - 1) - 1 : ℕ) : ℝ) * s ^ (2 * (k - 1) - 2)| ≤
            ∑ k ∈ Finset.range (n / 2 + 1),
              ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hk1 : 2 * (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * k ≤ n + 1)
          have hk2 : ((2 * (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast (by omega : 2 * (k - 1) ≤ n + 1)
          have hk3 : ((2 * (k - 1) - 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            exact_mod_cast (by omega : 2 * (k - 1) - 1 ≤ n + 1)
          have hpow_s : |s ^ (2 * (k - 1) - 2)| ≤ (2 : ℝ) ^ (2 * k) := by
            rw [abs_pow]
            exact (pow_le_one₀ (abs_nonneg s) hs1).trans (one_le_pow₀ (by norm_num))
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_ofNat,
            Nat.abs_cast, Nat.abs_cast, Nat.abs_cast]
          calc
            |coeff n k| * (2 * (k : ℝ)) * ((2 * (k - 1) : ℕ) : ℝ) *
                ((2 * (k - 1) - 1 : ℕ) : ℝ) * |s ^ (2 * (k - 1) - 2)| ≤
                |coeff n k| * ((n : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * k) := by
              rw [mul_assoc (|coeff n k|), mul_assoc (|coeff n k|)]
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hpow_s
                (abs_nonneg _) (by positivity)
              calc
                2 * (k : ℝ) * ((2 * (k - 1) : ℕ) : ℝ) * ((2 * (k - 1) - 1 : ℕ) : ℝ) ≤
                    ((n : ℝ) + 1) * ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
                  mul_le_mul (mul_le_mul hk1 hk2 (Nat.cast_nonneg _) (by positivity))
                    hk3 (Nat.cast_nonneg _) (by positivity)
                _ = ((n : ℝ) + 1) ^ 3 := by ring
                _ ≤ ((n : ℝ) + 1) ^ 4 :=
                  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
            _ = ((n : ℝ) + 1) ^ 4 * (|coeff n k| * (2 : ℝ) ^ (2 * k)) := by ring
        _ = ((n : ℝ) + 1) ^ 4 *
              ∑ k ∈ Finset.range ((n + 1 - 1) / 2 + 1), |coeff n k| * (2 : ℝ) ^ (2 * k) := by
          rw [← Finset.mul_sum]; congr 2
        _ ≤ ((n : ℝ) + 1) ^ 4 * (|lam| + 2 * |c|) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [coeff, mul_comm (2 : ℝ) |c|] using hcoeff_sum
    refine ⟨?_, ?_⟩
    · dsimp only [g_s', M_bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
    · dsimp only [g_s'', M_bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
  have hsum_gs0 : Summable fun n : ℕ ↦ g_s n 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsumm_u'' : Summable fun n : ℕ ↦ g_u'' 0 n 0 :=
      Summable.of_norm_bounded hM fun n ↦ (hbnd_u h0_mem n 0 h0_mem).2
    simpa [hgu''_eq_gs] using hsumm_u''
  have houter :
      mixedFourthPartialAtZero m j₁ j₂ (charFun (randomFlightMeasure E c lam t)) =
        ((Real.exp (-(lam * t)) * ∑' n : ℕ, g_s'' n 0 : ℝ) : ℂ) := by
    rw [mixedFourthPartialAtZero]
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hev_outer :
        (fun s : ℝ ↦ deriv (deriv (fun u : ℝ ↦
          charFun (randomFlightMeasure E c lam t) (s • e₁ + u • e₂))) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ ((Real.exp (-(lam * t)) * ∑' n : ℕ, g_s n s : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with s hs
      exact hdu2_slice s hs
    have hev_deriv1 :
        deriv (fun s : ℝ ↦ deriv (deriv (fun u : ℝ ↦
          charFun (randomFlightMeasure E c lam t) (s • e₁ + u • e₂))) 0) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun s : ℝ ↦ ((Real.exp (-(lam * t)) * ∑' n : ℕ, g_s n s : ℝ) : ℂ)) :=
      hev_outer.deriv
    rw [Filter.EventuallyEq.deriv_eq hev_deriv1]
    exact second_deriv_ofReal_mul_tsum_at_zero hM hgs1 hgs2
      (fun n s hs ↦ (hbnd_s n s hs).1) (fun n s hs ↦ (hbnd_s n s hs).2) hsum_gs0
      (Real.exp (-(lam * t)))
  rw [houter]
  congr 2
  have hsumm_gs''0 : Summable fun n : ℕ ↦ g_s'' n 0 :=
    Summable.of_norm_bounded hM fun n ↦ (hbnd_s n 0 ⟨by norm_num, by norm_num⟩).2
  rw [← hsumm_gs''0.sum_add_tsum_nat_add 4]
  have hinit : ∑ i ∈ Finset.range 4, g_s'' i 0 = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [g_s'', Finset.sum_range_succ]
  rw [hinit, zero_add]
  refine tsum_congr fun n ↦ ?_
  dsimp only [g_s'', coeff]
  have hmem2 : 2 ∈ Finset.range ((n + 4) / 2 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 2]
  · simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one, pow_zero, mul_one]
    have hidx : n + 4 + 1 = n + 5 := by omega
    rw [hidx]
    ring
  · intro k _ hk2
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · exact absurd rfl hk2
    · simp only [Nat.add_sub_cancel]
      have hpos : 2 * (k + 2) - 2 ≠ 0 := by omega
      simp [zero_pow hpos]
  · intro hnot
    exact absurd hmem2 hnot

/-- Real-valued series identity for the `2`-marginal second moment
`\mu_{(0,\dots,2,\dots,2,\dots,0)}(t)` (`j₁ ≠ j₂`). -/
theorem mixedMoment_pair_two_eq_tsum {m : ℕ} (hm : 1 ≤ m) (c : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    mixedMoment m c lam t (Function.update (Function.update 0 j₁ 2) j₂ 2) =
      Real.exp (-(lam * t)) *
        ∑' n : ℕ, t ^ (n + 4) / ((n + 4).factorial : ℝ) *
          (8 * (flightGammaPoly m c lam (n + 5)).coeff 2) := by
  have hcomplex :=
    (mixedFourthPartialAtZero_charFun_eq_mixedMoment hm c hlam ht hj).symm.trans
      (mixedFourthPartialAtZero_charFun_eq_tsum hm c hlam ht hj)
  exact Complex.ofReal_injective hcomplex

end Papers.arxiv_2604_26432
