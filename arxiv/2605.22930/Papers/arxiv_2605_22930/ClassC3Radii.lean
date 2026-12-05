module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalini Rana, Naveen Kumar Jain, "Sharp
   Bohr-Type inequalities for certain classes of close-to-convex functions", arXiv:2605.22930,
   https://arxiv.org/abs/2605.22930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22930.ClassC3LowerAndDist
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp Bohr, Power-Bohr, and Bohr–Rogosinski Radii for $\mathcal{C}_3$

Formalizes the four main theorems of Section 4 of `arXiv:2605.22930` for the Silverman–Telage
subclass $\mathcal{C}_3$:

- `Papers.arxiv_2605_22930.bohr_radius_classC3`: Theorem 4.3,
  sharp functional Bohr inequality `|f(z)| + |f'(z)||z| + ∑_{n=2}^∞ |a_n z^n| ≤ d(f(0), ∂f(𝔻))`
  for `|z| ≤ r_{31}`.
- `bohr_power_radius_classC3`: Theorem 4.4, sharp $p$-power Bohr inequality `|z| + ∑_{n=2}^∞
  |a_n z^n| +
  ∑_{n=2}^∞ |a_n|^p |z|^{np} ≤ d(f(0), ∂f(𝔻))` for `|z| ≤ R_p` and `p ≥ 1`.
- `Papers.arxiv_2605_22930.rogosinski_radius_classC3`: Theorem 4.5, sharp
  Bohr–Rogosinski inequality `|f(z)| + ∑_{n=N}^∞ |a_n z^n| ≤ d(f(0), ∂f(𝔻))` for
  `|z| ≤ R_{1,N}` and integer `N ≥ 2`.
- `Papers.arxiv_2605_22930.bohr_rogosinski_sq_radius_classC3`: Theorem 4.6,
  sharp quadratic Bohr–Rogosinski inequality `|f(z)|^2 + ∑_{n=N}^∞ |a_n z^n| ≤ d(f(0), ∂f(𝔻))`
  for `|z| ≤ R_{2,N}` and integer `N ≥ 2`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

/-! ### Shared series, majorant monotonicity, and extremal evaluation helpers for $\mathcal{C}_3$ -/

section SharedHelpersC3

private lemma classC3_coeff_nonneg (n : ℕ) :
    0 ≤ 2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) := by positivity

private lemma classC3_coeff_le_one (n : ℕ) :
    2 / 3 + 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
  have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hdiv : 1 / (3 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma summable_inv_sq_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    Summable (fun n : ℕ ↦ r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  rcases Nat.eq_zero_or_pos (n + N) with h0 | hpos
  · simp [h0, pow_nonneg hr0 n]
  · have h1 : (1 : ℝ) ≤ 3 * ((n + N : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hpos
      nlinarith
    calc r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)
        ≤ r ^ (n + N) / 1 := div_le_div_of_nonneg_left (pow_nonneg hr0 _) zero_lt_one h1
      _ = r ^ (n + N) := div_one _
      _ ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right n N)

private lemma summable_classC3_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    Summable (fun n : ℕ ↦ (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ (n + N)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  have hc1 : 2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2) ≤ 1 := by
    rcases Nat.eq_zero_or_pos (n + N) with h0 | hpos
    · simp [h0]; norm_num
    · have h1 : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hpos
        nlinarith
      have hdiv : 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  calc (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ (n + N)
      ≤ 1 * r ^ (n + N) := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hr0 _)
    _ = r ^ (n + N) := one_mul _
    _ ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1.le (Nat.le_add_right n N)

private lemma summable_rpow_classC3_tail {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ))) := by
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) p) (Real.rpow_nonneg hr0 _))
    (fun n ↦ ?_) (summable_geometric_of_lt_one hr0 hr1)
  have hc1 : (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by linarith)
    have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      nlinarith
    have hdiv : 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hn_le : (n : ℝ) ≤ p * ((n + 2 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n 2
    nlinarith
  have hr_pow : r ^ (p * ((n + 2 : ℕ) : ℝ)) ≤ r ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' hr0 hr1.le (Nat.cast_nonneg n) hn_le
  calc (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ))
      ≤ 1 * r ^ n := mul_le_mul hc1 hr_pow (Real.rpow_nonneg hr0 _) zero_le_one
    _ = r ^ n := one_mul _

private lemma classC3_majorant_properties :
    ContinuousOn (fun r : ℝ ↦ 2 * r / (3 * (1 - r)) + negDilogReal r / 3) (Set.Ico 0 1) ∧
      StrictMonoOn (fun r : ℝ ↦ 2 * r / (3 * (1 - r)) + negDilogReal r / 3) (Set.Ico 0 1) ∧
      ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ 2 * r / (3 * (1 - r)) + negDilogReal r / 3 := by
  let M : ℝ → ℝ := fun r ↦ 2 * r / (3 * (1 - r)) + negDilogReal r / 3
  have hcont : ContinuousOn M (Set.Ico 0 1) := by
    refine ContinuousOn.add ?_ (continuousOn_negDilogReal.div_const 3)
    exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun _ hr ↦ mul_ne_zero three_ne_zero (sub_ne_zero.mpr hr.2.ne')
  have hmono : StrictMonoOn M (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun r hr ↦ ?_
    rw [interior_Ico] at hr
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s / (3 * (1 - s))) (2 / (3 * (1 - r) ^ 2)) r := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by
        simpa using (hasDerivAt_id' r).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s)) (-3) r := by
        have h := ((hasDerivAt_id' r).const_sub (1 : ℝ)).const_mul (3 : ℝ)
        refine h.congr_deriv ?_; simp
      have hd := hnum.div hden (mul_ne_zero three_ne_zero h1r)
      refine hd.congr_deriv ?_; field_simp [h1r]; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ negDilogReal s / 3)
        (-Real.log (1 - r) / (3 * r)) r := by
      have h := (hasDerivAt_negDilogReal hr.1 hr.2).div_const (3 : ℝ)
      refine h.congr_deriv ?_; ring
    have hdM : HasDerivAt M (2 / (3 * (1 - r) ^ 2) + -Real.log (1 - r) / (3 * r)) r := hd1.add hd2
    rw [hdM.deriv]
    have hr0 : 0 < r := hr.1
    have hlog_neg : Real.log (1 - r) < 0 := Real.log_neg h1r_pos (by linarith)
    have hpos1 : 0 < 2 / (3 * (1 - r) ^ 2) := by positivity
    have hpos2 : 0 < -Real.log (1 - r) / (3 * r) := div_pos (by linarith) (by positivity)
    linarith
  refine ⟨hcont, hmono, fun r hr ↦ ?_⟩
  have hM0 : M 0 = 0 := by simp [M, negDilogReal_zero]
  rw [← hM0]
  exact hmono.monotoneOn ⟨le_rfl, zero_lt_one⟩ hr hr.1

private lemma taylorCoeff_extremalC3_tail_term {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) :
    ‖Complex.taylorCoeffZero extremalC3 k * (r : ℂ) ^ k‖ =
      (2 / 3 + 1 / (3 * (k : ℝ) ^ 2)) * r ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
    taylorCoeffZero_extremalC3 k, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma classC3_tail_series_split {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ (n + N)) =
      2 * r ^ N / (3 * (1 - r)) +
        ∑' n : ℕ, r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hs1 : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) * r ^ (n + N)) (2 * r ^ N / (3 * (1 - r))) := by
    have h := (hasSum_pow_add_of_lt_one hr0 hr1 N).mul_left (2 / 3 : ℝ)
    have heq : (2 / 3 : ℝ) * (r ^ N / (1 - r)) = 2 * r ^ N / (3 * (1 - r)) := by field_simp [h1r]
    rwa [heq] at h
  have hs2 : HasSum (fun n : ℕ ↦ r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2))
      (∑' n : ℕ, r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)) :=
    (summable_inv_sq_tail hr0 hr1 N).hasSum
  have hadd :
      HasSum (fun n : ℕ ↦ (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ (n + N))
        (2 * r ^ N / (3 * (1 - r)) +
          ∑' n : ℕ, r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)) :=
    (hs1.add hs2).congr_fun fun n ↦ by ring
  exact hadd.tsum_eq

private lemma pi_sq_lt_ten : Real.pi ^ 2 < 10 := by
  have h1 : Real.pi < 3.15 := Real.pi_lt_d2
  have h0 : 0 ≤ Real.pi := Real.pi_nonneg
  nlinarith

end SharedHelpersC3

/-! ### Theorem 4.3:
Sharp functional Bohr radius for $\mathcal{C}_3$ -/

section Theorem43

/-- **Theorem 4.3:** there exists a unique root `r₃₁ ∈ (0, 1)` of
`2 * (2 - r ^ 2) * r / (3 * (1 - r) ^ 2) + negDilogReal r / 3 - Real.log (1 - r) / 3 +`
`∑' n : ℕ, r ^ (n + 2) / (3 * (n + 2) ^ 2) - (1 / 3 + Real.pi ^ 2 / 36) = 0`,
and for every `f ∈ IsClassC3` and `z ∈ Metric.closedBall (0 : ℂ) r₃₁`,
`‖f z‖ + ‖deriv f z‖ * ‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤`
`boundaryDistAtZero f`.
The radius `r₃₁` is sharp (attained by `extremalC3` at `r₃₁` and exceeded for every
`r ∈ (r₃₁, 1)`). -/
theorem bohr_radius_classC3 :
    ∃! r₃₁ ∈ Set.Ioo (0 : ℝ) 1,
      2 * (2 - r₃₁ ^ 2) * r₃₁ / (3 * (1 - r₃₁) ^ 2) + negDilogReal r₃₁ / 3 -
        Real.log (1 - r₃₁) / 3 +
        (∑' n : ℕ, r₃₁ ^ (n + 2) / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) -
        (1 / 3 + Real.pi ^ 2 / 36) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC3 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r₃₁,
        ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤
            boundaryDistAtZero f) ∧
      (‖extremalC3 (r₃₁ : ℂ)‖ + ‖deriv extremalC3 (r₃₁ : ℂ)‖ * r₃₁ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (r₃₁ : ℂ) ^ (n + 2)‖ =
          boundaryDistAtZero extremalC3) ∧
      (∀ r ∈ Set.Ioo r₃₁ 1,
        boundaryDistAtZero extremalC3 <
          ‖extremalC3 (r : ℂ)‖ + ‖deriv extremalC3 (r : ℂ)‖ * r +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (r : ℂ) ^ (n + 2)‖) := by
  let M : ℝ → ℝ := fun r ↦ 2 * r / (3 * (1 - r)) + negDilogReal r / 3
  let D : ℝ → ℝ := fun r ↦ 2 * r / (3 * (1 - r) ^ 2) - Real.log (1 - r) / 3
  let T : ℝ → ℝ := fun r ↦ ∑' n : ℕ, r ^ (n + 2) / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)
  let P : ℝ → ℝ := fun r ↦
    2 * (2 - r ^ 2) * r / (3 * (1 - r) ^ 2) + negDilogReal r / 3 - Real.log (1 - r) / 3 + T r -
      (1 / 3 + Real.pi ^ 2 / 36)
  have hT_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2))
    (e := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ))
    (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      simpa only [Real.rpow_natCast, one_div, inv_mul_eq_div] using summable_inv_sq_tail hb0 hb1 2)
  have hT_eq : ∀ r : ℝ,
      (∑' n : ℕ, 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2) * r ^ ((n + 2 : ℕ) : ℝ)) = T r := fun r ↦ by
    simp only [T, Real.rpow_natCast, one_div, inv_mul_eq_div]
  have hP_split : ∀ r : ℝ, 0 ≤ r → r < 1 →
      P r = M r + D r + 2 * r ^ 2 / (3 * (1 - r)) + T r - (1 / 3 + Real.pi ^ 2 / 36) := by
    intro r _ hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    dsimp [P, M, D]
    field_simp [h1r]
    ring
  have hD_cont : ContinuousOn D (Set.Ico 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2))
        fun _ hr ↦ mul_ne_zero three_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hr.2.ne'))
    · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun _ (hr : _ ∈ Set.Ico 0 1) ↦ sub_ne_zero.mpr hr.2.ne').div_const 3
  have hD_mono : StrictMonoOn D (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hD_cont fun r hr ↦ ?_
    rw [interior_Ico] at hr
    have hr0 : 0 < r := hr.1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s / (3 * (1 - s) ^ 2))
        (2 * (1 + r) / (3 * (1 - r) ^ 3)) r := by
      have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by
        simpa using (hasDerivAt_id' r).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s) ^ 2) (-6 * (1 - r)) r := by
        have h := (((hasDerivAt_id' r).const_sub (1 : ℝ)).pow 2).const_mul (3 : ℝ)
        refine h.congr_deriv ?_; simp; ring
      have hd := hnum.div hden (mul_ne_zero three_ne_zero (pow_ne_zero 2 h1r))
      refine hd.congr_deriv ?_; field_simp [h1r]; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s) / 3) (-1 / (3 * (1 - r))) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r := by
        simpa using (hasDerivAt_id' r).const_sub (1 : ℝ)
      have h2 := ((Real.hasDerivAt_log h1r).comp r h1).div_const (3 : ℝ)
      refine h2.congr_deriv ?_; field_simp [h1r]
    have hdD : HasDerivAt D (2 * (1 + r) / (3 * (1 - r) ^ 3) - -1 / (3 * (1 - r))) r :=
      hd1.sub hd2
    rw [hdD.deriv]
    have hpos1 : 0 < 2 * (1 + r) / (3 * (1 - r) ^ 3) := by positivity
    have hpos2 : 0 < -(-1 / (3 * (1 - r))) := by rw [neg_div, neg_neg]; positivity
    linarith
  have hD_nonneg : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ D r := fun r hr ↦ by
    have hD0 : D 0 = 0 := by simp [D]
    rw [← hD0]
    exact hD_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ hr hr.1
  let Q_rat : ℝ → ℝ := fun r ↦ 2 * r ^ 2 / (3 * (1 - r))
  have hQ_cont : ContinuousOn Q_rat (Set.Ico 0 1) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun _ hr ↦ mul_ne_zero three_ne_zero (sub_ne_zero.mpr hr.2.ne')
  have hQ_mono : StrictMonoOn Q_rat (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hQ_cont fun r hr ↦ ?_
    rw [interior_Ico] at hr
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * r) r := by
      have h := ((hasDerivAt_id' r).pow 2).const_mul (2 : ℝ)
      refine h.congr_deriv ?_; simp; ring
    have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s)) (-3) r := by
      have h := ((hasDerivAt_id' r).const_sub (1 : ℝ)).const_mul (3 : ℝ)
      refine h.congr_deriv ?_; simp
    have hd : HasDerivAt Q_rat ((4 * r * (3 * (1 - r)) - 2 * r ^ 2 * -3) / (3 * (1 - r)) ^ 2) r :=
      hnum.div hden (mul_ne_zero three_ne_zero h1r)
    have hdeq : (4 * r * (3 * (1 - r)) - 2 * r ^ 2 * -3) / (3 * (1 - r)) ^ 2 =
        2 * r * (2 - r) / (3 * (1 - r) ^ 2) := by field_simp [h1r]; ring
    rw [hd.deriv, hdeq]
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have h2r_pos : 0 < 2 - r := by linarith [hr.2]
    exact div_pos (mul_pos (mul_pos two_pos hr.1) h2r_pos)
      (mul_pos three_pos (sq_pos_of_pos h1r_pos))
  have hP_cont : ContinuousOn P (Set.Ico 0 1) := by
    refine ((((classC3_majorant_properties.1.add hD_cont).add hQ_cont).add
      (hT_props.1.congr fun r _ ↦ (hT_eq r).symm)).sub
        (continuousOn_const (c := 1 / 3 + Real.pi ^ 2 / 36))).congr fun r hr ↦ ?_
    have h := hP_split r hr.1 hr.2
    dsimp only [Pi.add_apply, Pi.sub_apply, Q_rat, M] at h ⊢
    exact h
  have hP_mono : StrictMonoOn P (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    rw [hP_split r₁ hr₁.1 hr₁.2, hP_split r₂ hr₂.1 hr₂.2]
    have hT_lt : T r₁ < T r₂ := by
      have h := hT_props.2 hr₁ hr₂ hlt
      simpa only [hT_eq] using h
    have hM_lt := classC3_majorant_properties.2.1 hr₁ hr₂ hlt
    have hD_lt := hD_mono hr₁ hr₂ hlt
    have hQ_lt := hQ_mono hr₁ hr₂ hlt
    dsimp only [M, Q_rat] at hM_lt hQ_lt ⊢
    linarith
  have hT0 : T 0 = 0 := by simp [T]
  have hP0 : P 0 < 0 := by
    dsimp [P]; rw [hT0, negDilogReal_zero, sub_zero, Real.log_one]; nlinarith [sq_nonneg Real.pi]
  have hP_half : 0 < P (1 / 2) := by
    have hT_pos : 0 < T (1 / 2) := by
      have h := hT_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num : (0 : ℝ) < 1 / 2)
      simp only [hT_eq, hT0] at h
      exact h
    have hnd_pos : 0 ≤ negDilogReal (1 / 2) / 3 :=
      div_nonneg ((hasSum_negDilogReal (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).nonneg
        fun _ ↦ by positivity) (by norm_num)
    have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi := pi_sq_lt_ten
    dsimp [P]
    rw [hlog_half]
    linarith
  obtain ⟨⟨r₃₁, ⟨hr₃₁_ioo, hPr₃₁⟩, hr₃₁_uniq⟩, hPr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hP_cont hP_mono hP0 hP_half
  have h_majorant_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖extremalC3 (r : ℂ)‖ + ‖deriv extremalC3 (r : ℂ)‖ * r +
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (r : ℂ) ^ (n + 2)‖) -
        (1 / 3 + Real.pi ^ 2 / 36) = P r := by
    intro r hr0 hr1
    obtain ⟨_, _, hval_norm, hd_norm⟩ := extremalC3_pos_eval hr0 hr1
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (r : ℂ) ^ (n + 2)‖) =
          2 * r ^ 2 / (3 * (1 - r)) + T r := by
      have h1 : (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (r : ℂ) ^ (n + 2)‖) =
          ∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) * r ^ (n + 2) :=
        tsum_congr fun n ↦ taylorCoeff_extremalC3_tail_term (by omega : 1 ≤ n + 2) hr0
      rw [h1, classC3_tail_series_split hr0 hr1 2]
    have hdk : negLogOneSubDivKernel r / 3 * r = -Real.log (1 - r) / 3 := by
      by_cases hr_zero : r = 0
      · subst hr_zero; simp
      · rw [negLogOneSubDivKernel_of_ne_zero hr_zero]
        field_simp [hr_zero]
    rw [hval_norm, hd_norm, htsum_eq, hP_split r hr0 hr1]
    dsimp [M, D]
    linarith [show (2 / (3 * (1 - r) ^ 2) + negLogOneSubDivKernel r / 3) * r =
        2 * r / (3 * (1 - r) ^ 2) + negLogOneSubDivKernel r / 3 * r by ring]
  refine ⟨r₃₁, ⟨hr₃₁_ioo, hPr₃₁, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hPr₂, _⟩ ↦ hr₃₁_uniq r₂ ⟨hr₂_ioo, hPr₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r₃₁ := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₃₁_ioo.2)
    have hgd := classC3_upper_growth_and_distortion hf hz_ball
    have hm1 := classC3_majorant_properties.2.1.monotoneOn
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz_ball⟩ ⟨hr₃₁_ioo.1.le, hr₃₁_ioo.2⟩ hz_norm
    have hd_mul_le : ‖deriv f z‖ * ‖z‖ ≤ D r₃₁ := by
      have hdk_z : (2 / (3 * (1 - ‖z‖) ^ 2) + negLogOneSubDivKernel ‖z‖ / 3) * ‖z‖ = D ‖z‖ := by
        by_cases hz0 : z = 0
        · subst hz0; simp [D]
        · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          dsimp only [D]
          rw [negLogOneSubDivKernel_of_ne_zero hnorm_pos.ne']
          field_simp [hnorm_pos.ne']; ring
      have hd1 : ‖deriv f z‖ * ‖z‖ ≤ D ‖z‖ := by
        rw [← hdk_z]
        exact mul_le_mul_of_nonneg_right hgd.2 (norm_nonneg z)
      exact hd1.trans (hD_mono.monotoneOn
        ⟨norm_nonneg z, mem_ball_zero_iff.mp hz_ball⟩ ⟨hr₃₁_ioo.1.le, hr₃₁_ioo.2⟩ hz_norm)
    have htail_le :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) ≤
          2 * r₃₁ ^ 2 / (3 * (1 - r₃₁)) + T r₃₁ := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤
          (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) * r₃₁ ^ (n + 2) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) (by positivity)
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_classC3_tail hr₃₁_ioo.1.le hr₃₁_ioo.2 2)
      exact (hsumm_lhs.tsum_le_tsum hterm_le
        (summable_classC3_tail hr₃₁_ioo.1.le hr₃₁_ioo.2 2)).trans_eq
        (classC3_tail_series_split hr₃₁_ioo.1.le hr₃₁_ioo.2 2)
    have hP_le0 := hPr_le r₃₁ hr₃₁_ioo hPr₃₁ r₃₁ ⟨hr₃₁_ioo.1.le, le_rfl⟩
    rw [hP_split r₃₁ hr₃₁_ioo.1.le hr₃₁_ioo.2] at hP_le0
    have hbd := one_third_add_pi_sq_div_36_le_boundaryDistAtZero_of_isClassC3 hf
    dsimp only [M] at hP_le0
    linarith [hgd.1]
  · rw [boundaryDistAtZero_extremalC3]
    have hme := h_majorant_eq r₃₁ hr₃₁_ioo.1.le hr₃₁_ioo.2
    rw [hPr₃₁, sub_eq_zero] at hme
    exact hme
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₃₁_ioo.1.trans hr.1, hr.2⟩
    rw [boundaryDistAtZero_extremalC3]
    have hPr_pos : 0 < P r := by
      rw [← hPr₃₁]
      exact hP_mono ⟨hr₃₁_ioo.1.le, hr₃₁_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    have hme := h_majorant_eq r hr_ioo.1.le hr_ioo.2
    linarith

end Theorem43

/-! ### Theorem 4.4:
Sharp $p$-power Bohr radius for $\mathcal{C}_3$ -/

section Theorem44

/-- **Theorem 4.4:** for every real `p ≥ 1`, there exists a
unique root `R_p ∈ (0, 1)` of
`(3 - r) * r / (3 * (1 - r)) + ∑' n : ℕ, r ^ (n + 2) / (3 * (n + 2) ^ 2) +`
`∑' n : ℕ, (2 / 3 + 1 / (3 * (n + 2) ^ 2)) ^ p * r ^ (p * (n + 2)) - (12 + Real.pi ^ 2) / 36 = 0`,
and for every `f ∈ IsClassC3` and `z ∈ Metric.closedBall (0 : ℂ) R_p`,
`‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ +`
`∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p * ‖z‖ ^ (p * (n + 2)) ≤ boundaryDistAtZero f`.
The radius `R_p` is sharp (attained by `extremalC3` at `R_p` and exceeded for every
`r ∈ (R_p, 1)`). -/
theorem bohr_power_radius_classC3 {p : ℝ} (hp : 1 ≤ p) :
    ∃! R_p ∈ Set.Ioo (0 : ℝ) 1,
      (3 - R_p) * R_p / (3 * (1 - R_p)) +
        (∑' n : ℕ, R_p ^ (n + 2) / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) +
        (∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p *
          R_p ^ (p * ((n + 2 : ℕ) : ℝ))) -
        (12 + Real.pi ^ 2) / 36 = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC3 f → ∀ z ∈ Metric.closedBall (0 : ℂ) R_p,
        ‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
            ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ)) ≤ boundaryDistAtZero f) ∧
      (R_p + ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (R_p : ℂ) ^ (n + 2)‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2)‖ ^ p *
          R_p ^ (p * ((n + 2 : ℕ) : ℝ)) = boundaryDistAtZero extremalC3) ∧
      (∀ r ∈ Set.Ioo R_p 1,
        boundaryDistAtZero extremalC3 <
          r + ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (r : ℂ) ^ (n + 2)‖ +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + 2)‖ ^ p *
              r ^ (p * ((n + 2 : ℕ) : ℝ))) := by
  let T : ℝ → ℝ := fun r ↦ ∑' n : ℕ, r ^ (n + 2) / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)
  let S_p : ℝ → ℝ := fun r ↦
    ∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ))
  let Q : ℝ → ℝ := fun r ↦
    (3 - r) * r / (3 * (1 - r)) + T r + S_p r - (12 + Real.pi ^ 2) / 36
  have hT_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2))
    (e := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ))
    (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      simpa only [Real.rpow_natCast, one_div, inv_mul_eq_div] using summable_inv_sq_tail hb0 hb1 2)
  have hT_eq : ∀ r : ℝ,
      (∑' n : ℕ, 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2) * r ^ ((n + 2 : ℕ) : ℝ)) = T r := fun r ↦ by
    simp only [T, Real.rpow_natCast, one_div, inv_mul_eq_div]
  have hSp_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p)
    (e := fun n : ℕ ↦ p * ((n + 2 : ℕ) : ℝ))
    (fun _ ↦ Real.rpow_pos_of_pos (by positivity) p)
    (fun _ ↦ by positivity)
    (fun b hb0 hb1 ↦ summable_rpow_classC3_tail hp hb0 hb1)
  let Q_rat : ℝ → ℝ := fun r ↦ (3 - r) * r / (3 * (1 - r))
  have hrat_cont : ContinuousOn Q_rat (Set.Ico 0 1) :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_id).div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun _ hr ↦ mul_ne_zero three_ne_zero (sub_ne_zero.mpr hr.2.ne')
  have hrat_mono : StrictMonoOn Q_rat (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hrat_cont fun r hr ↦ ?_
    rw [interior_Ico] at hr
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ (3 - s) * s) (3 - 2 * r) r := by
      have h := ((hasDerivAt_id' r).const_sub (3 : ℝ)).mul (hasDerivAt_id' r)
      refine h.congr_deriv ?_; simp; ring
    have hden : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s)) (-3) r := by
      have h := ((hasDerivAt_id' r).const_sub (1 : ℝ)).const_mul (3 : ℝ)
      refine h.congr_deriv ?_; simp
    have hd : HasDerivAt Q_rat
        (((3 - 2 * r) * (3 * (1 - r)) - (3 - r) * r * -3) / (3 * (1 - r)) ^ 2) r :=
      hnum.div hden (mul_ne_zero three_ne_zero h1r)
    have hdeq : ((3 - 2 * r) * (3 * (1 - r)) - (3 - r) * r * -3) / (3 * (1 - r)) ^ 2 =
        (3 - 2 * r + r ^ 2) / (3 * (1 - r) ^ 2) := by field_simp [h1r]; ring
    rw [hd.deriv, hdeq]
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hnum_pos : 0 < 3 - 2 * r + r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
    exact div_pos hnum_pos (mul_pos three_pos (sq_pos_of_pos h1r_pos))
  have hQ_cont : ContinuousOn Q (Set.Ico 0 1) :=
    ((hrat_cont.add (hT_props.1.congr fun r _ ↦ (hT_eq r).symm)).add hSp_props.1).sub
      continuousOn_const
  have hQ_mono : StrictMonoOn Q (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp [Q]
    have hT_lt : T r₁ < T r₂ := by
      have h := hT_props.2 hr₁ hr₂ hlt
      simpa only [hT_eq] using h
    have hrat_lt := hrat_mono hr₁ hr₂ hlt
    dsimp only [Q_rat] at hrat_lt
    linarith [hrat_lt, hSp_props.2 hr₁ hr₂ hlt]
  have hT0 : T 0 = 0 := by simp [T]
  have hSp0 : S_p 0 = 0 := by
    have h0 : ∀ n : ℕ,
        (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p * (0 : ℝ) ^ (p * ((n + 2 : ℕ) : ℝ)) = 0 :=
      fun n ↦ by rw [Real.zero_rpow (by positivity), mul_zero]
    dsimp [S_p]; simp_rw [h0, tsum_zero]
  have hQ0 : Q 0 < 0 := by
    dsimp [Q]; rw [hT0, hSp0]; norm_num; positivity
  have hQ_half : 0 < Q (1 / 2) := by
    have hT_pos : 0 < T (1 / 2) := by
      have h := hT_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num : (0 : ℝ) < 1 / 2)
      simp only [hT_eq, hT0] at h
      exact h
    have hSp_pos : 0 < S_p (1 / 2) := by
      have h := hSp_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hpi := pi_sq_lt_ten
    dsimp [Q]
    linarith
  obtain ⟨⟨R_p, ⟨hRp_ioo, hQRp⟩, hRp_uniq⟩, hQr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hQ_cont hQ_mono hQ0 hQ_half
  have h_series_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
      r + (∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) * r ^ (n + 2)) + S_p r -
        (1 / 3 + Real.pi ^ 2 / 36) = Q r := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    rw [classC3_tail_series_split hr0 hr1 2]
    dsimp [Q, T]
    have hid : r + 2 * r ^ 2 / (3 * (1 - r)) - (1 / 3 + Real.pi ^ 2 / 36) =
        (3 - r) * r / (3 * (1 - r)) - (12 + Real.pi ^ 2) / 36 := by
      field_simp [h1r]; ring
    linarith
  refine ⟨R_p, ⟨hRp_ioo, hQRp, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hQR₂, _⟩ ↦ hRp_uniq r₂ ⟨hr₂_ioo, hQR₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ R_p := mem_closedBall_zero_iff.mp hz_cb
    have hz_lt : ‖z‖ < 1 := hz_norm.trans_lt hRp_ioo.2
    have htail1 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) ≤
          ∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) * R_p ^ (n + 2) := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤
          (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) * R_p ^ (n + 2) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) (by positivity)
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_classC3_tail hRp_ioo.1.le hRp_ioo.2 2)
      exact hsumm_lhs.tsum_le_tsum hterm_le (summable_classC3_tail hRp_ioo.1.le hRp_ioo.2 2)
    have htail2 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
          ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ))) ≤ S_p R_p := by
      have hsumm_z : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
          ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ))) := by
        refine Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
            (Real.rpow_nonneg (norm_nonneg _) _))
          (fun n ↦ ?_) (summable_rpow_classC3_tail hp (norm_nonneg z) hz_lt)
        have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hc (by linarith))
          (Real.rpow_nonneg (norm_nonneg z) _)
      refine hsumm_z.tsum_le_tsum (fun n ↦ ?_)
        (summable_rpow_classC3_tail hp hRp_ioo.1.le hRp_ioo.2)
      have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
      exact mul_le_mul
        (Real.rpow_le_rpow (norm_nonneg _) hc (by linarith))
        (Real.rpow_le_rpow (norm_nonneg z) hz_norm (by positivity))
        (Real.rpow_nonneg (norm_nonneg z) _)
        (Real.rpow_nonneg (by positivity) p)
    have hQ_le0 := hQr_le R_p hRp_ioo hQRp R_p ⟨hRp_ioo.1.le, le_rfl⟩
    have hse := h_series_eq R_p hRp_ioo.1.le hRp_ioo.2
    have hbd := one_third_add_pi_sq_div_36_le_boundaryDistAtZero_of_isClassC3 hf
    linarith
  · have hterm1 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (R_p : ℂ) ^ (n + 2)‖ =
          (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) * R_p ^ (n + 2) := fun n ↦
      taylorCoeff_extremalC3_tail_term (by omega : 1 ≤ n + 2) hRp_ioo.1.le
    have hterm2 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC3 (n + 2)‖ ^ p * R_p ^ (p * ((n + 2 : ℕ) : ℝ)) =
          (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p *
            R_p ^ (p * ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
      have hne : n + 2 ≠ 0 := by omega
      rw [taylorCoeffZero_extremalC3 (n + 2), ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hterm1, hterm2]
    rw [boundaryDistAtZero_extremalC3]
    have hse := h_series_eq R_p hRp_ioo.1.le hRp_ioo.2
    rw [hQRp, sub_eq_zero] at hse
    exact hse
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hRp_ioo.1.trans hr.1, hr.2⟩
    have hterm1 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC3 (n + 2) * (r : ℂ) ^ (n + 2)‖ =
          (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) * r ^ (n + 2) := fun n ↦
      taylorCoeff_extremalC3_tail_term (by omega : 1 ≤ n + 2) hr_ioo.1.le
    have hterm2 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC3 (n + 2)‖ ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ)) =
          (2 / 3 + 1 / (3 * ((n + 2 : ℕ) : ℝ) ^ 2)) ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
      have hne : n + 2 ≠ 0 := by omega
      rw [taylorCoeffZero_extremalC3 (n + 2), ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp_rw [hterm1, hterm2]
    rw [boundaryDistAtZero_extremalC3]
    have hQr_pos : 0 < Q r := by
      rw [← hQRp]
      exact hQ_mono ⟨hRp_ioo.1.le, hRp_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    have hse := h_series_eq r hr_ioo.1.le hr_ioo.2
    linarith

end Theorem44

/-! ### Theorems 4.5 and 4.6: Sharp Bohr–Rogosinski radii for $\mathcal{C}_3$ -/

section Theorems45And46

/-- **Theorem 4.5:** for every integer `N ≥ 2`, there exists a unique root
`R_{1,N} ∈ (0, 1)` of
`∑' n : ℕ, r ^ (n + N) / (3 * (n + N) ^ 2) + negDilogReal r / 3 -`
`(12 + Real.pi ^ 2 - 36 * r - Real.pi ^ 2 * r - 24 * r ^ N) / (36 * (1 - r)) = 0`,
and for every `f ∈ IsClassC3` and `z ∈ Metric.closedBall (0 : ℂ) R_{1,N}`,
`‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ boundaryDistAtZero f`.
The radius `R_{1,N}` is sharp (attained by `extremalC3` at `R_{1,N}` and exceeded for every
`r ∈ (R_{1,N}, 1)`). -/
theorem rogosinski_radius_classC3 {N : ℕ} (hN : 2 ≤ N) :
    ∃! R₁N ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, R₁N ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)) + negDilogReal R₁N / 3 -
        (12 + Real.pi ^ 2 - 36 * R₁N - Real.pi ^ 2 * R₁N - 24 * R₁N ^ N) /
          (36 * (1 - R₁N)) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC3 f → ∀ z ∈ Metric.closedBall (0 : ℂ) R₁N,
        ‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          boundaryDistAtZero f) ∧
      (‖extremalC3 (R₁N : ℂ)‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (R₁N : ℂ) ^ (n + N)‖ =
          boundaryDistAtZero extremalC3) ∧
      (∀ r ∈ Set.Ioo R₁N 1,
        boundaryDistAtZero extremalC3 <
          ‖extremalC3 (r : ℂ)‖ +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (r : ℂ) ^ (n + N)‖) := by
  let M : ℝ → ℝ := fun r ↦ 2 * r / (3 * (1 - r)) + negDilogReal r / 3
  let T_N : ℝ → ℝ := fun r ↦
    ∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ (n + N)
  let R : ℝ → ℝ := fun r ↦
    (∑' n : ℕ, r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)) + negDilogReal r / 3 -
      (12 + Real.pi ^ 2 - 36 * r - Real.pi ^ 2 * r - 24 * r ^ N) / (36 * (1 - r))
  have hTN_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ 2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2))
    (e := fun n : ℕ ↦ ((n + N : ℕ) : ℝ))
    (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      simpa only [Real.rpow_natCast] using summable_classC3_tail hb0 hb1 N)
  have hTN_eq : ∀ r : ℝ,
      (∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ ((n + N : ℕ) : ℝ)) = T_N r :=
    fun r ↦ by simp only [T_N, Real.rpow_natCast]
  have hR_split : ∀ r : ℝ, 0 ≤ r → r < 1 →
      R r = M r + T_N r - (1 / 3 + Real.pi ^ 2 / 36) := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    dsimp [R, M, T_N]
    rw [classC3_tail_series_split hr0 hr1 N]
    have hid : 2 * r / (3 * (1 - r)) + 2 * r ^ N / (3 * (1 - r)) - (1 / 3 + Real.pi ^ 2 / 36) =
        -((12 + Real.pi ^ 2 - 36 * r - Real.pi ^ 2 * r - 24 * r ^ N) / (36 * (1 - r))) := by
      field_simp [h1r]; ring
    linarith
  have hR_cont : ContinuousOn R (Set.Ico 0 1) := by
    refine ((classC3_majorant_properties.1.add
      (hTN_props.1.congr fun r _ ↦ (hTN_eq r).symm)).sub
        (continuousOn_const (c := 1 / 3 + Real.pi ^ 2 / 36))).congr fun r hr ↦ ?_
    have h := hR_split r hr.1 hr.2
    dsimp only [Pi.add_apply, Pi.sub_apply, M] at h ⊢
    exact h
  have hR_mono : StrictMonoOn R (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    rw [hR_split r₁ hr₁.1 hr₁.2, hR_split r₂ hr₂.1 hr₂.2]
    have hlt' : T_N r₁ < T_N r₂ := by
      have h := hTN_props.2 hr₁ hr₂ hlt
      simpa only [hTN_eq] using h
    have hM_lt := classC3_majorant_properties.2.1 hr₁ hr₂ hlt
    dsimp only [M] at hM_lt ⊢
    linarith
  have hR0 : R 0 < 0 := by
    dsimp [R]
    have h0 : ∀ n : ℕ, (0 : ℝ) ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2) = 0 := fun n ↦ by
      rw [zero_pow (by omega), zero_div]
    simp_rw [h0, tsum_zero, negDilogReal_zero, zero_pow (by omega : N ≠ 0)]
    nlinarith [sq_nonneg Real.pi]
  have hR_half : 0 < R (1 / 2) := by
    rw [hR_split (1 / 2) (by norm_num) (by norm_num)]
    have hTN0 : T_N 0 = 0 := by
      have h0 : ∀ n : ℕ,
          (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * (0 : ℝ) ^ (n + N) = 0 := fun n ↦ by
        rw [zero_pow (by omega), mul_zero]
      dsimp [T_N]; simp_rw [h0, tsum_zero]
    have hTN_pos : 0 < T_N (1 / 2) := by
      have h := hTN_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num : (0 : ℝ) < 1 / 2)
      simp only [hTN_eq, hTN0] at h
      exact h
    have hnd_nn : 0 ≤ negDilogReal (1 / 2) / 3 :=
      div_nonneg ((hasSum_negDilogReal (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).nonneg
        fun _ ↦ by positivity) (by norm_num)
    have hpi := pi_sq_lt_ten
    dsimp [M]
    linarith
  obtain ⟨⟨R₁N, ⟨hR₁N_ioo, hRR₁N⟩, hR₁N_uniq⟩, hRr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hR_cont hR_mono hR0 hR_half
  refine ⟨R₁N, ⟨hR₁N_ioo, hRR₁N, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hRR₂, _⟩ ↦ hR₁N_uniq r₂ ⟨hr₂_ioo, hRR₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ R₁N := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hR₁N_ioo.2)
    have hgd := classC3_upper_growth_and_distortion hf hz_ball
    have hm1 := classC3_majorant_properties.2.1.monotoneOn
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz_ball⟩ ⟨hR₁N_ioo.1.le, hR₁N_ioo.2⟩ hz_norm
    have htail_le :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) ≤ T_N R₁N := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * R₁N ^ (n + N) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + N)
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) (by positivity)
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_classC3_tail hR₁N_ioo.1.le hR₁N_ioo.2 N)
      exact hsumm_lhs.tsum_le_tsum hterm_le (summable_classC3_tail hR₁N_ioo.1.le hR₁N_ioo.2 N)
    have hR_le0 := hRr_le R₁N hR₁N_ioo hRR₁N R₁N ⟨hR₁N_ioo.1.le, le_rfl⟩
    rw [hR_split R₁N hR₁N_ioo.1.le hR₁N_ioo.2] at hR_le0
    have hbd := one_third_add_pi_sq_div_36_le_boundaryDistAtZero_of_isClassC3 hf
    dsimp only [M] at hR_le0
    linarith [hgd.1]
  · obtain ⟨_, _, hf_eq, _⟩ := extremalC3_pos_eval hR₁N_ioo.1.le hR₁N_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (R₁N : ℂ) ^ (n + N)‖) =
          T_N R₁N :=
      tsum_congr fun n ↦ taylorCoeff_extremalC3_tail_term (by omega : 1 ≤ n + N) hR₁N_ioo.1.le
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC3]
    have hsp := hR_split R₁N hR₁N_ioo.1.le hR₁N_ioo.2
    rw [hRR₁N] at hsp
    dsimp [M] at hsp
    linarith
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hR₁N_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, _, hf_eq, _⟩ := extremalC3_pos_eval hr_ioo.1.le hr_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (r : ℂ) ^ (n + N)‖) =
          T_N r :=
      tsum_congr fun n ↦ taylorCoeff_extremalC3_tail_term (by omega : 1 ≤ n + N) hr_ioo.1.le
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC3]
    have hRr_pos : 0 < R r := by
      rw [← hRR₁N]
      exact hR_mono ⟨hR₁N_ioo.1.le, hR₁N_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    rw [hR_split r hr_ioo.1.le hr_ioo.2] at hRr_pos
    dsimp [M] at hRr_pos
    linarith

/-- **Theorem 4.6:** for every integer `N ≥ 2`, there exists a unique root
`R_{2,N} ∈ (0, 1)` of
`(2 * r / (3 * (1 - r)) + negDilogReal r / 3) ^ 2 +`
`∑' n : ℕ, r ^ (n + N) / (3 * (n + N) ^ 2) +`
`(24 * r ^ N + (12 + Real.pi ^ 2) * r - 12 - Real.pi ^ 2) / (36 * (1 - r)) = 0`,
and for every `f ∈ IsClassC3` and `z ∈ Metric.closedBall (0 : ℂ) R_{2,N}`,
`‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ boundaryDistAtZero f`.
The radius `R_{2,N}` is sharp (attained by `extremalC3` at `R_{2,N}` and exceeded for every
`r ∈ (R_{2,N}, 1)`). -/
theorem bohr_rogosinski_sq_radius_classC3 {N : ℕ} (hN : 2 ≤ N) :
    ∃! R₂N ∈ Set.Ioo (0 : ℝ) 1,
      (2 * R₂N / (3 * (1 - R₂N)) + negDilogReal R₂N / 3) ^ 2 +
        (∑' n : ℕ, R₂N ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)) +
        (24 * R₂N ^ N + (12 + Real.pi ^ 2) * R₂N - 12 - Real.pi ^ 2) /
          (36 * (1 - R₂N)) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC3 f → ∀ z ∈ Metric.closedBall (0 : ℂ) R₂N,
        ‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          boundaryDistAtZero f) ∧
      (‖extremalC3 (R₂N : ℂ)‖ ^ 2 +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (R₂N : ℂ) ^ (n + N)‖ =
          boundaryDistAtZero extremalC3) ∧
      (∀ r ∈ Set.Ioo R₂N 1,
        boundaryDistAtZero extremalC3 <
          ‖extremalC3 (r : ℂ)‖ ^ 2 +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (r : ℂ) ^ (n + N)‖) := by
  let M : ℝ → ℝ := fun r ↦ 2 * r / (3 * (1 - r)) + negDilogReal r / 3
  let T_N : ℝ → ℝ := fun r ↦
    ∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ (n + N)
  let S : ℝ → ℝ := fun r ↦
    M r ^ 2 + (∑' n : ℕ, r ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2)) +
      (24 * r ^ N + (12 + Real.pi ^ 2) * r - 12 - Real.pi ^ 2) / (36 * (1 - r))
  have hTN_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ 2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2))
    (e := fun n : ℕ ↦ ((n + N : ℕ) : ℝ))
    (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      simpa only [Real.rpow_natCast] using summable_classC3_tail hb0 hb1 N)
  have hTN_eq : ∀ r : ℝ,
      (∑' n : ℕ, (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * r ^ ((n + N : ℕ) : ℝ)) = T_N r :=
    fun r ↦ by simp only [T_N, Real.rpow_natCast]
  have hS_split : ∀ r : ℝ, 0 ≤ r → r < 1 →
      S r = M r ^ 2 + T_N r - (1 / 3 + Real.pi ^ 2 / 36) := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    dsimp [S, T_N]
    rw [classC3_tail_series_split hr0 hr1 N]
    have hid : 2 * r ^ N / (3 * (1 - r)) - (1 / 3 + Real.pi ^ 2 / 36) =
        (24 * r ^ N + (12 + Real.pi ^ 2) * r - 12 - Real.pi ^ 2) / (36 * (1 - r)) := by
      field_simp [h1r]; ring
    linarith
  have hM_sq_mono : StrictMonoOn (fun r : ℝ ↦ M r ^ 2) (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hm1 := classC3_majorant_properties.2.2 r₁ hr₁
    have hlt_m := classC3_majorant_properties.2.1 hr₁ hr₂ hlt
    dsimp only [M] at hm1 hlt_m ⊢
    nlinarith
  have hS_cont : ContinuousOn S (Set.Ico 0 1) := by
    refine (((classC3_majorant_properties.1.pow 2).add
      (hTN_props.1.congr fun r _ ↦ (hTN_eq r).symm)).sub
        (continuousOn_const (c := 1 / 3 + Real.pi ^ 2 / 36))).congr fun r hr ↦ ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    have h := hS_split r hr.1 hr.2
    dsimp only [M] at h
    exact h
  have hS_mono : StrictMonoOn S (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    rw [hS_split r₁ hr₁.1 hr₁.2, hS_split r₂ hr₂.1 hr₂.2]
    have hlt' : T_N r₁ < T_N r₂ := by
      have h := hTN_props.2 hr₁ hr₂ hlt
      simpa only [hTN_eq] using h
    linarith [hM_sq_mono hr₁ hr₂ hlt]
  have hS0 : S 0 < 0 := by
    dsimp [S, M]
    have h0 : ∀ n : ℕ, (0 : ℝ) ^ (n + N) / (3 * ((n + N : ℕ) : ℝ) ^ 2) = 0 := fun n ↦ by
      rw [zero_pow (by omega), zero_div]
    simp_rw [h0, tsum_zero, negDilogReal_zero, zero_pow (by omega : N ≠ 0)]
    nlinarith [sq_nonneg Real.pi]
  have hS_half : 0 < S (1 / 2) := by
    rw [hS_split (1 / 2) (by norm_num) (by norm_num)]
    have hTN0 : T_N 0 = 0 := by
      have h0 : ∀ n : ℕ,
          (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * (0 : ℝ) ^ (n + N) = 0 := fun n ↦ by
        rw [zero_pow (by omega), mul_zero]
      dsimp [T_N]; simp_rw [h0, tsum_zero]
    have hTN_pos : 0 < T_N (1 / 2) := by
      have h := hTN_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num : (0 : ℝ) < 1 / 2)
      simp only [hTN_eq, hTN0] at h
      exact h
    have hnd_lb : 9 / 16 ≤ negDilogReal (1 / 2) := by
      have hs := hasSum_negDilogReal (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h2 := sum_le_hasSum (Finset.range 2) (fun _ _ ↦ by positivity) hs
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h2
      norm_num at h2
      exact h2
    have hM_lb : 41 / 48 ≤ M (1 / 2) := by
      dsimp [M]; linarith
    have hM_sq_lb : (41 / 48 : ℝ) ^ 2 ≤ M (1 / 2) ^ 2 := by nlinarith
    have hpi := pi_sq_lt_ten
    linarith
  obtain ⟨⟨R₂N, ⟨hR₂N_ioo, hSR₂N⟩, hR₂N_uniq⟩, hSr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hS_cont hS_mono hS0 hS_half
  refine ⟨R₂N, ⟨hR₂N_ioo, hSR₂N, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hSR₂, _⟩ ↦ hR₂N_uniq r₂ ⟨hr₂_ioo, hSR₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ R₂N := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hR₂N_ioo.2)
    have hgd := classC3_upper_growth_and_distortion hf hz_ball
    have hm1 := classC3_majorant_properties.2.1.monotoneOn
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz_ball⟩ ⟨hR₂N_ioo.1.le, hR₂N_ioo.2⟩ hz_norm
    have hfsq_le : ‖f z‖ ^ 2 ≤ M R₂N ^ 2 := by
      have hf_nn : 0 ≤ ‖f z‖ := norm_nonneg _
      have hmr_nn : 0 ≤ M R₂N := classC3_majorant_properties.2.2 R₂N ⟨hR₂N_ioo.1.le, hR₂N_ioo.2⟩
      have h1 : ‖f z‖ ≤ M R₂N := hgd.1.trans hm1
      nlinarith
    have htail_le :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) ≤ T_N R₂N := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          (2 / 3 + 1 / (3 * ((n + N : ℕ) : ℝ) ^ 2)) * R₂N ^ (n + N) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC3_taylorCoeff_bound hf (by omega : 1 ≤ n + N)
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) (by positivity)
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_classC3_tail hR₂N_ioo.1.le hR₂N_ioo.2 N)
      exact hsumm_lhs.tsum_le_tsum hterm_le (summable_classC3_tail hR₂N_ioo.1.le hR₂N_ioo.2 N)
    have hS_le0 := hSr_le R₂N hR₂N_ioo hSR₂N R₂N ⟨hR₂N_ioo.1.le, le_rfl⟩
    rw [hS_split R₂N hR₂N_ioo.1.le hR₂N_ioo.2] at hS_le0
    have hbd := one_third_add_pi_sq_div_36_le_boundaryDistAtZero_of_isClassC3 hf
    linarith
  · obtain ⟨_, _, hf_eq, _⟩ := extremalC3_pos_eval hR₂N_ioo.1.le hR₂N_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (R₂N : ℂ) ^ (n + N)‖) =
          T_N R₂N :=
      tsum_congr fun n ↦ taylorCoeff_extremalC3_tail_term (by omega : 1 ≤ n + N) hR₂N_ioo.1.le
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC3]
    have hsp := hS_split R₂N hR₂N_ioo.1.le hR₂N_ioo.2
    rw [hSR₂N] at hsp
    dsimp [M] at hsp
    linarith
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hR₂N_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, _, hf_eq, _⟩ := extremalC3_pos_eval hr_ioo.1.le hr_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC3 (n + N) * (r : ℂ) ^ (n + N)‖) =
          T_N r :=
      tsum_congr fun n ↦ taylorCoeff_extremalC3_tail_term (by omega : 1 ≤ n + N) hr_ioo.1.le
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC3]
    have hSr_pos : 0 < S r := by
      rw [← hSR₂N]
      exact hS_mono ⟨hR₂N_ioo.1.le, hR₂N_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    rw [hS_split r hr_ioo.1.le hr_ioo.2] at hSr_pos
    dsimp [M] at hSr_pos
    linarith

end Theorems45And46

/-! ### Source erratum counterexample (`main.tex`, Section 1, line 122) -/

section SourceErratum

/-- **Source erratum counterexample (`main.tex`, Section 1, line 122):** when the outer factor
`z` is placed outside the derivative as `z * ((z * f')')' / (z * g')'`, evaluating at
`z = 0 ∈ Metric.ball (0 : ℂ) 1` gives real part `0` for every pair `(f, g)` (in particular for
the extremal pair `(extremalC3, extremalC2)`), so the literal inequality fails at `z = 0`. -/
theorem literal_classC3_condition_false_at_zero (f g : ℂ → ℂ) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (z * deriv (fun w ↦ w * deriv (fun u ↦ u * deriv f u) w) z /
        deriv (fun w ↦ w * deriv g w) z).re := by
  intro h
  have h0 := h 0 (mem_ball_self one_pos)
  simp at h0

end SourceErratum

end Papers.arxiv_2605_22930
