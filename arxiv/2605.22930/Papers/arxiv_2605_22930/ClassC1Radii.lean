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

public import Papers.arxiv_2605_22930.ClassC1Bounds

/-!
# Sharp Bohr, Power-Bohr, and Bohr–Rogosinski Radii for $\mathcal{C}_1$

Formalizes the four main theorems of Section 2 of `arXiv:2605.22930` for the Silverman–Telage
subclass $\mathcal{C}_1$:

- `Papers.arxiv_2605_22930.bohr_radius_classC1`: Theorem 2.3, sharp functional
  Bohr inequality `|f(z)| + |f'(z)||z| + ∑_{n=2}^∞ |a_n z^n| ≤ d(f(0), ∂f(𝔻))` for `|z| ≤ r₁₁`.
- `Papers.arxiv_2605_22930.bohr_power_radius_classC1`: Theorem 2.4, sharp
  $p$-power Bohr inequality `|z| + ∑_{n=2}^∞ |a_n z^n| + ∑_{n=2}^∞ |a_n|^p |z|^{np} ≤
  d(f(0), ∂f(𝔻))` for `|z| ≤ r_p` and `p ≥ 1`.
- `rogosinski_radius_classC1`: Theorem 2.5, sharp Bohr–Rogosinski inequality `|f(z)| + ∑_{n=N}^∞
  |a_n z^n| ≤
  d(f(0), ∂f(𝔻))` for `|z| ≤ r_{1,N}` and integer `N ≥ 2`.
- `bohr_rogosinski_sq_radius_classC1`: Theorem 2.6, sharp quadratic Bohr–Rogosinski inequality
  `|f(z)|^2 + ∑_{n=N}^∞ |a_n z^n| ≤
  d(f(0), ∂f(𝔻))` for `|z| ≤ r_{2,N}` and integer `N ≥ 2`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Papers.arxiv_2605_22930

/-! ### Shared series monotonicity/continuity and $\mathcal{C}_1$ distance lower bound -/

section SharedHelpers

/-- Continuity and strict monotonicity on `[0, 1)` for a non-negative series
`r ↦ ∑' n : ℕ, c n * r ^ e n` with `0 < c n` and `0 < e n`. -/
theorem series_rpow_continuousOn_strictMonoOn {c e : ℕ → ℝ}
    (hc_pos : ∀ n : ℕ, 0 < c n) (he_pos : ∀ n : ℕ, 0 < e n)
    (hsumm : ∀ b : ℝ, 0 ≤ b → b < 1 → Summable (fun n : ℕ ↦ c n * b ^ e n)) :
    ContinuousOn (fun r : ℝ ↦ ∑' n : ℕ, c n * r ^ e n) (Set.Ico 0 1) ∧
      StrictMonoOn (fun r : ℝ ↦ ∑' n : ℕ, c n * r ^ e n) (Set.Ico 0 1) := by
  refine ⟨fun r₀ hr₀ ↦ ?_, fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_⟩
  · let b : ℝ := (r₀ + 1) / 2
    have hb0 : 0 ≤ b := by dsimp [b]; linarith [hr₀.1]
    have hb1 : b < 1 := by dsimp [b]; linarith [hr₀.2]
    have hr₀_b : r₀ < b := by dsimp [b]; linarith [hr₀.2]
    have hcont_b : ContinuousOn (fun r : ℝ ↦ ∑' n : ℕ, c n * r ^ e n) (Set.Icc 0 b) := by
      refine continuousOn_tsum (u := fun n : ℕ ↦ c n * b ^ e n)
        (fun n ↦ continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (he_pos n).le))
        (hsumm b hb0 hb1) (fun n r hr ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (hc_pos n).le (Real.rpow_nonneg hr.1 _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr.1 hr.2 (he_pos n).le) (hc_pos n).le
    have hnhds' : Set.Icc (0 : ℝ) b ∈ 𝓝[Set.Ico (0 : ℝ) 1] r₀ := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio b, isOpen_Iio, hr₀_b, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩
    exact (hcont_b r₀ ⟨hr₀.1, hr₀_b.le⟩).mono_of_mem_nhdsWithin hnhds'
  · exact (hsumm r₁ hr₁.1 hr₁.2).tsum_lt_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr₁.1 hlt.le (he_pos n).le) (hc_pos n).le)
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr₁.1 hlt (he_pos 0)) (hc_pos 0))
      (hsumm r₂ hr₂.1 hr₂.2)

/-- Lower bound `1 - Real.log 2 ≤ boundaryDistAtZero f` for every `f ∈ IsClassC1`
(equation `\eqref{eq1}`). -/
theorem one_sub_log_two_le_boundaryDistAtZero_of_isClassC1 {f : ℂ → ℂ} (hf : IsClassC1 f) :
    1 - Real.log 2 ≤ boundaryDistAtZero f := by
  refine le_boundaryDistAtZero_of_radial_lower_bound
    (m := fun t : ℝ ↦ 2 * t / (1 + t) - Real.log (1 + t)) hf.isSchlicht
    (fun z hz ↦ (classC1_growth_and_distortion hf hz).1.1) ?_
  have h1 : Tendsto (fun t : ℝ ↦ 2 * t / (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (2 * 1 / (1 + 1))) :=
    ((tendsto_const_nhds.mul tendsto_id).div
      (tendsto_const_nhds.add tendsto_id) (by norm_num)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.log (1 + 1))) :=
    ((Real.continuousAt_log (by norm_num : (1 + (1 : ℝ)) ≠ 0)).tendsto.comp
      (tendsto_const_nhds.add tendsto_id)).mono_left nhdsWithin_le_nhds
  convert h1.sub h2 using 1
  norm_num

/-- Helper: `0 < 1 - Real.log 2`. -/
lemma zero_lt_one_sub_log_two : 0 < 1 - Real.log 2 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one, sq] at hsum
    norm_num at hsum
    linarith
  have hlog_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) hexp
  linarith

/-- Helper: `r ↦ 2 * r / (1 - r) + Real.log (1 - r)` is continuous, non-negative, and strictly
increasing on `Set.Ico (0 : ℝ) 1`. -/
lemma classC1_majorant_properties :
    ContinuousOn (fun r : ℝ ↦ 2 * r / (1 - r) + Real.log (1 - r)) (Set.Ico 0 1) ∧
      StrictMonoOn (fun r : ℝ ↦ 2 * r / (1 - r) + Real.log (1 - r)) (Set.Ico 0 1) ∧
      ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ 2 * r / (1 - r) + Real.log (1 - r) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ 2 * r / (1 - r) + Real.log (1 - r)) (Set.Ico 0 1) := by
    refine ContinuousOn.add
      ((continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ sub_ne_zero.mpr hr.2.ne')
      (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ sub_ne_zero.mpr hr.2.ne')
  have hmono : StrictMonoOn (fun r : ℝ ↦ 2 * r / (1 - r) + Real.log (1 - r)) (Set.Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont fun r hr ↦ ?_
    rw [interior_Ico] at hr
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 - s)) (2 / (1 - r) ^ 2) r := by
      have h := ((hasDerivAt_id' r).const_mul (2 : ℝ)).div ((hasDerivAt_id' r).const_sub 1) h1r
      refine h.congr_deriv ?_
      field_simp [h1r]
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - r)) r := by
      have h := ((hasDerivAt_id' r).const_sub (1 : ℝ)).log h1r
      refine h.congr_deriv ?_
      ring
    rw [(hd1.fun_add hd2).deriv]
    have hpos : 0 < (1 + r) / (1 - r) ^ 2 := div_pos (by linarith [hr.1]) (sq_pos_of_pos h1r_pos)
    have heq : 2 / (1 - r) ^ 2 + -1 / (1 - r) = (1 + r) / (1 - r) ^ 2 := by
      field_simp [h1r]
      ring
    linarith
  refine ⟨hcont, hmono, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · norm_num
  · have h0 := hmono ⟨le_rfl, zero_lt_one⟩ hr hpos
    norm_num at h0
    exact h0.le

/-- Exact evaluation of the Bohr sum for `extremalC1` at `z = -((r : ℝ) : ℂ)` for `0 ≤ r < 1`. -/
lemma extremalC1_neg_eval {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let z : ℂ := -((r : ℝ) : ℂ)
    z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖extremalC1 z‖ = 2 * r / (1 - r) + Real.log (1 - r) ∧
      ‖deriv extremalC1 z‖ * ‖z‖ = r * (1 + r) / (1 - r) ^ 2 ∧
      ∀ n : ℕ, 1 ≤ n → ‖Complex.taylorCoeffZero extremalC1 n * z ^ n‖ =
        (2 - 1 / (n : ℝ)) * r ^ n := by
  intro z
  have hz_norm : ‖z‖ = r := by
    simp [z, Real.norm_of_nonneg hr0]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hf_eq : extremalC1 z = -(((2 * r / (1 - r) + Real.log (1 - r) : ℝ)) : ℂ) := by
    dsimp only [z]
    rw [extremalC1_apply]
    have h1 : 1 + -((r : ℝ) : ℂ) = (((1 - r : ℝ)) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_log h1r_pos.le]
    push_cast
    ring
  have hnorm_f : ‖extremalC1 z‖ = 2 * r / (1 - r) + Real.log (1 - r) := by
    rw [hf_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg
      (classC1_majorant_properties.2.2 r ⟨hr0, hr1⟩)]
  have hnorm_df : ‖deriv extremalC1 z‖ * ‖z‖ = r * (1 + r) / (1 - r) ^ 2 := by
    rw [deriv_extremalC1 hz_ball, hz_norm]
    dsimp [z]
    have hnum : 1 - -((r : ℝ) : ℂ) = (((1 + r : ℝ)) : ℂ) := by push_cast; ring
    have hden : 1 + -((r : ℝ) : ℂ) = (((1 - r : ℝ)) : ℂ) := by push_cast; ring
    rw [hnum, hden, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h1r_pos.le]
    ring
  refine ⟨hz_ball, hnorm_f, hnorm_df, fun n hn ↦ ?_⟩
  rw [norm_mul, norm_pow, hz_norm, taylorCoeffZero_extremalC1 hn, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  have hdiv : 1 / (n : ℂ) = (((1 / (n : ℝ) : ℝ)) : ℂ) := by push_cast; rfl
  have h2 : (2 : ℂ) - (((1 / (n : ℝ) : ℝ)) : ℂ) = (((2 - 1 / (n : ℝ) : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hdiv, h2, Complex.norm_real, Real.norm_of_nonneg]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
  linarith

end SharedHelpers

/-! ### Theorem 2.3: Sharp functional Bohr radius for $\mathcal{C}_1$ -/

section Theorem23

/-- **Theorem 2.3:** there exists a unique root `r₁₁ ∈ (0, 1)` of
`Real.log 2 - 1 - r * (-6 + r * (2 + r - Real.log 2) + Real.log 4) +`
`2 * (1 - r) ^ 2 * Real.log (1 - r) = 0`,
and for every `f ∈ IsClassC1` and `z ∈ Metric.closedBall (0 : ℂ) r₁₁`,
`‖f z‖ + ‖deriv f z‖ * ‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤`
`boundaryDistAtZero f`.
The radius `r₁₁` is sharp (attained by `extremalC1` at `-r₁₁` and exceeded for every
`r ∈ (r₁₁, 1)`). -/
theorem bohr_radius_classC1 :
    ∃! r₁₁ ∈ Set.Ioo (0 : ℝ) 1,
      Real.log 2 - 1 - r₁₁ * (-6 + r₁₁ * (2 + r₁₁ - Real.log 2) + Real.log 4) +
        2 * (1 - r₁₁) ^ 2 * Real.log (1 - r₁₁) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC1 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r₁₁,
        ‖f z‖ + ‖deriv f z‖ * ‖z‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤
            boundaryDistAtZero f) ∧
      (‖extremalC1 (-((r₁₁ : ℝ) : ℂ))‖ + ‖deriv extremalC1 (-((r₁₁ : ℝ) : ℂ))‖ * r₁₁ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + 2) * (-((r₁₁ : ℝ) : ℂ)) ^ (n + 2)‖ =
          boundaryDistAtZero extremalC1) ∧
      (∀ r ∈ Set.Ioo r₁₁ 1,
        boundaryDistAtZero extremalC1 <
          ‖extremalC1 (-((r : ℝ) : ℂ))‖ + ‖deriv extremalC1 (-((r : ℝ) : ℂ))‖ * r +
            ∑' n : ℕ,
              ‖Complex.taylorCoeffZero extremalC1 (n + 2) * (-((r : ℝ) : ℂ)) ^ (n + 2)‖) := by
  let P : ℝ → ℝ := fun r ↦
    Real.log 2 - 1 - r * (-6 + r * (2 + r - Real.log 2) + Real.log 4) +
      2 * (1 - r) ^ 2 * Real.log (1 - r)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hP_cont : ContinuousOn P (Set.Ico 0 1) := by
    refine ContinuousOn.add ?_ ?_
    · exact (by fun_prop : Continuous fun r : ℝ ↦
        Real.log 2 - 1 - r * (-6 + r * (2 + r - Real.log 2) + Real.log 4)).continuousOn
    · exact (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).mul
        (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun r hr ↦ sub_ne_zero.mpr hr.2.ne')
  have hP_mono_half : StrictMonoOn P (Set.Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      (hP_cont.mono (Set.Icc_subset_Ico_right (by norm_num))) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    have h1r : 1 - r ≠ 0 := by linarith [hr.2]
    have h1r_pos : 0 < 1 - r := by linarith [hr.2]
    have hP_poly : ∀ s : ℝ,
        P s = Real.log 2 - 1 + (6 - 2 * Real.log 2) * s + (Real.log 2 - 2) * s ^ 2 - s ^ 3 +
          2 * (1 - s) ^ 2 * Real.log (1 - s) := fun s ↦ by
      dsimp [P]; rw [hlog4]; ring
    have hd_log : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) ^ 2 * Real.log (1 - s))
        (-4 * (1 - r) * Real.log (1 - r) - 2 * (1 - r)) r := by
      have hsq : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s) ^ 2) (-4 * (1 - r)) r := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - r) * (-1)) r := by
          simpa using ((hasDerivAt_id' r).const_sub (1 : ℝ)).fun_pow 2
        refine (h1.const_mul (2 : ℝ)).congr_deriv ?_
        ring
      have hlg : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - r)) r := by
        have h := ((hasDerivAt_id' r).const_sub (1 : ℝ)).log h1r
        refine h.congr_deriv ?_
        ring
      refine (hsq.fun_mul hlg).congr_deriv ?_
      field_simp [h1r]
      ring
    have hd_poly : HasDerivAt
        (fun s : ℝ ↦ Real.log 2 - 1 + (6 - 2 * Real.log 2) * s + (Real.log 2 - 2) * s ^ 2 - s ^ 3)
        ((6 - 2 * Real.log 2) + 2 * (Real.log 2 - 2) * r - 3 * r ^ 2) r := by
      have h1 := ((hasDerivAt_const r (Real.log 2 - 1)).fun_add
        ((hasDerivAt_id' r).const_mul (6 - 2 * Real.log 2))).fun_add
        (((hasDerivAt_id' r).fun_pow 2).const_mul (Real.log 2 - 2))
      have h2 := h1.fun_sub ((hasDerivAt_id' r).fun_pow 3)
      refine h2.congr_deriv ?_
      ring
    have hd_tot : HasDerivAt P
        ((6 - 2 * Real.log 2) + 2 * (Real.log 2 - 2) * r - 3 * r ^ 2 +
          (-4 * (1 - r) * Real.log (1 - r) - 2 * (1 - r))) r :=
      (hd_poly.fun_add hd_log).congr_of_eventuallyEq (Eventually.of_forall hP_poly)
    rw [hd_tot.deriv]
    have hlog_neg : Real.log (1 - r) < 0 := Real.log_neg h1r_pos (by linarith [hr.1])
    have hlog2_lt : Real.log 2 < 1 := by linarith [zero_lt_one_sub_log_two]
    have h1 : 0 < -4 * (1 - r) * Real.log (1 - r) := by nlinarith
    have h2 : 2 * (1 - r) * Real.log 2 < 2 * (1 - r) := by nlinarith
    have h3 : 3 * r ^ 2 < 3 / 4 := by nlinarith [hr.1, hr.2]
    have hlin : (6 - 2 * Real.log 2) + 2 * (Real.log 2 - 2) * r - 3 * r ^ 2 +
        (-4 * (1 - r) * Real.log (1 - r) - 2 * (1 - r)) =
        4 - 2 * (1 - r) * Real.log 2 - 2 * r - 3 * r ^ 2 +
          (-4 * (1 - r) * Real.log (1 - r)) := by ring
    linarith
  have hP0 : P 0 < 0 := by
    dsimp [P]; norm_num; linarith [zero_lt_one_sub_log_two]
  have hP_half : 0 < P (1 / 2) := by
    dsimp [P]; rw [hlog4]
    have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlog_half]
    have hlog2_lt : Real.log 2 < 1 := by linarith [zero_lt_one_sub_log_two]
    linarith
  have hP_ge_half_pos : ∀ r ∈ Set.Ico (1 / 2 : ℝ) 1, 0 < P r := by
    intro r hr
    set t : ℝ := 1 - r
    have ht_pos : 0 < t := sub_pos.mpr hr.2
    have ht_le : t ≤ 1 / 2 := by dsimp [t]; linarith [hr.1]
    have hlog_inv_bound : -Real.log t ≤ t⁻¹ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)).trans (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hP_t : P r = 2 + t - (5 - Real.log 2) * t ^ 2 + t ^ 3 + 2 * t ^ 2 * Real.log t := by
      have hr_eq : r = 1 - t := by dsimp [t]; ring
      dsimp [P]
      rw [hlog4, hr_eq]
      have h1r : 1 - (1 - t) = t := by ring
      rw [h1r]
      ring
    rw [hP_t]
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
    have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
    have hlog_term : -2 * t ≤ 2 * t ^ 2 * Real.log t := by
      have hmul := mul_le_mul_of_nonneg_left hlog_inv_bound (show 0 ≤ 2 * t ^ 2 by positivity)
      have hsimp : 2 * t ^ 2 * t⁻¹ = 2 * t := by field_simp [ht_pos.ne']
      linarith
    have hquad_term : (5 - Real.log 2) * t ^ 2 ≤ 5 * t ^ 2 := by nlinarith
    linarith
  have hP_cont_half : ContinuousOn P (Set.Icc 0 (1 / 2)) :=
    hP_cont.mono (Set.Icc_subset_Ico_right (by norm_num))
  obtain ⟨r₁₁, hr₁₁_icc, hPr₁₁⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hP_cont_half ⟨hP0.le, hP_half.le⟩
  have hr₁₁_ne0 : r₁₁ ≠ 0 := fun h ↦ by rw [h] at hPr₁₁; linarith
  have hr₁₁_ne_half : r₁₁ ≠ 1 / 2 := fun h ↦ by rw [h] at hPr₁₁; linarith
  have hr₁₁_half : r₁₁ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_of_le_of_ne hr₁₁_icc.1 hr₁₁_ne0.symm, lt_of_le_of_ne hr₁₁_icc.2 hr₁₁_ne_half⟩
  have hr₁₁_uniq_half : ∀ r₂ : ℝ, r₂ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ P r₂ = 0 → r₂ = r₁₁ :=
    fun r₂ ⟨hr₂, hPr₂⟩ ↦ hP_mono_half.injOn ⟨hr₂.1.le, hr₂.2.le⟩ hr₁₁_icc (hPr₂.trans hPr₁₁.symm)
  have hPr_le_half : ∀ r₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), P r₀ = 0 →
      ∀ r ∈ Set.Icc (0 : ℝ) r₀, P r ≤ 0 := fun r₀ hr₀ hPr₀ r hr ↦ by
    rw [← hPr₀]
    exact hP_mono_half.monotoneOn ⟨hr.1, hr.2.trans hr₀.2.le⟩ ⟨hr₀.1.le, hr₀.2.le⟩ hr.2
  have hr₁₁_ioo : r₁₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁₁_half.1, hr₁₁_half.2.trans (by norm_num)⟩
  have h_ident : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (2 * r / (1 - r) + Real.log (1 - r)) + r * (1 + r) / (1 - r) ^ 2 +
        (∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2)) - (1 - Real.log 2) =
      P r / (1 - r) ^ 2 := by
    intro r hr0 hr1
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hfull := hasSum_two_sub_inv_mul_pow hr0 hr1
    have hshift := (hasSum_nat_add_iff' 1).mpr hfull
    simp only [Finset.sum_range_one, zero_add, Nat.cast_one, div_one, pow_one] at hshift
    have htail : (∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2)) =
        2 * r / (1 - r) + Real.log (1 - r) - (2 - 1) * r := by
      have heq : (fun n : ℕ ↦ (2 - 1 / ((n + 1 + 1 : ℕ) : ℝ)) * r ^ (n + 1 + 1)) =
          (fun n : ℕ ↦ (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2)) := rfl
      rw [← heq, hshift.tsum_eq]
    rw [htail]
    dsimp [P]
    rw [hlog4]
    field_simp [h1r]
    ring
  refine ⟨r₁₁, ⟨hr₁₁_ioo, hPr₁₁, ?_, ?_, ?_⟩, fun r₂ ⟨hr₂_ioo, hPr₂, _⟩ ↦ ?_⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r₁₁ := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₁₁_ioo.2)
    have hgd := classC1_growth_and_distortion hf hz_ball
    have hm1 := classC1_majorant_properties.2.1.monotoneOn
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz_ball⟩ ⟨hr₁₁_ioo.1.le, hr₁₁_ioo.2⟩ hz_norm
    have h1r_pos : 0 < 1 - r₁₁ := sub_pos.mpr hr₁₁_ioo.2
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz_ball)
    have hdist_le : ‖deriv f z‖ * ‖z‖ ≤ r₁₁ * (1 + r₁₁) / (1 - r₁₁) ^ 2 := by
      calc ‖deriv f z‖ * ‖z‖
          ≤ ((1 + ‖z‖) / (1 - ‖z‖) ^ 2) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hgd.2.2 (norm_nonneg z)
        _ ≤ ((1 + r₁₁) / (1 - r₁₁) ^ 2) * r₁₁ := by
            have hquot_nn : 0 ≤ (1 + r₁₁) / (1 - r₁₁) ^ 2 :=
              div_nonneg (by linarith [hr₁₁_ioo.1]) (sq_nonneg _)
            refine mul_le_mul ?_ hz_norm (norm_nonneg z) hquot_nn
            exact div_le_div₀ (by linarith [hr₁₁_ioo.1]) (by linarith)
              (sq_pos_of_pos h1r_pos) (pow_le_pow_left₀ h1r_pos.le (by linarith) 2)
        _ = r₁₁ * (1 + r₁₁) / (1 - r₁₁) ^ 2 := by ring
    have htail_le :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) ≤
          ∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r₁₁ ^ (n + 2) := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤
          (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r₁₁ ^ (n + 2) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC1_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
        have hb_nn : 0 ≤ 2 - 1 / ((n + 2 : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
          have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) hb_nn
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_two_sub_inv_tail hr₁₁_ioo.1.le hr₁₁_ioo.2 2)
      exact hsumm_lhs.tsum_le_tsum hterm_le
        (summable_two_sub_inv_tail hr₁₁_ioo.1.le hr₁₁_ioo.2 2)
    have hP_le0 := hPr_le_half r₁₁ hr₁₁_half hPr₁₁ r₁₁ ⟨hr₁₁_half.1.le, le_rfl⟩
    have hid := h_ident r₁₁ hr₁₁_ioo.1.le hr₁₁_ioo.2
    have hdiv_le0 : P r₁₁ / (1 - r₁₁) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hP_le0 (sq_nonneg _)
    have hbd := one_sub_log_two_le_boundaryDistAtZero_of_isClassC1 hf
    linarith [hgd.1.2]
  · obtain ⟨_, hf_eq, hdf_eq, hcoeff_eq⟩ := extremalC1_neg_eval hr₁₁_ioo.1.le hr₁₁_ioo.2
    have hnorm_r : ‖-((r₁₁ : ℝ) : ℂ)‖ = r₁₁ := by simp [Real.norm_of_nonneg hr₁₁_ioo.1.le]
    rw [hnorm_r] at hdf_eq
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + 2) * (-((r₁₁ : ℝ) : ℂ)) ^ (n + 2)‖) =
          ∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r₁₁ ^ (n + 2) :=
      tsum_congr fun n ↦ hcoeff_eq (n + 2) (by omega)
    rw [hf_eq, hdf_eq, htsum_eq, boundaryDistAtZero_extremalC1]
    have hid := h_ident r₁₁ hr₁₁_ioo.1.le hr₁₁_ioo.2
    rw [hPr₁₁, zero_div, sub_eq_zero] at hid
    exact hid
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁₁_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, hf_eq, hdf_eq, hcoeff_eq⟩ := extremalC1_neg_eval hr_ioo.1.le hr_ioo.2
    have hnorm_r : ‖-((r : ℝ) : ℂ)‖ = r := by simp [Real.norm_of_nonneg hr_ioo.1.le]
    rw [hnorm_r] at hdf_eq
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + 2) * (-((r : ℝ) : ℂ)) ^ (n + 2)‖) =
          ∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2) :=
      tsum_congr fun n ↦ hcoeff_eq (n + 2) (by omega)
    rw [hf_eq, hdf_eq, htsum_eq, boundaryDistAtZero_extremalC1]
    have hPr_pos : 0 < P r := by
      by_cases hr_lt : r < 1 / 2
      · rw [← hPr₁₁]
        exact hP_mono_half ⟨hr₁₁_half.1.le, hr₁₁_half.2.le⟩ ⟨hr_ioo.1.le, hr_lt.le⟩ hr.1
      · exact hP_ge_half_pos r ⟨not_lt.mp hr_lt, hr.2⟩
    have hid := h_ident r hr_ioo.1.le hr_ioo.2
    have hdiv_pos : 0 < P r / (1 - r) ^ 2 :=
      div_pos hPr_pos (sq_pos_of_pos (sub_pos.mpr hr_ioo.2))
    linarith
  · by_cases hr₂_lt : r₂ < 1 / 2
    · exact hr₁₁_uniq_half r₂ ⟨⟨hr₂_ioo.1, hr₂_lt⟩, hPr₂⟩
    · exfalso
      have hpos := hP_ge_half_pos r₂ ⟨not_lt.mp hr₂_lt, hr₂_ioo.2⟩
      linarith

end Theorem23

/-! ### Theorem 2.4: Sharp $p$-power Bohr radius for $\mathcal{C}_1$ -/

section Theorem24

private lemma summable_rpow_two_sub_inv_tail {p r : ℝ} (hp : 1 ≤ p) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ))) := by
  have hrp_lt : r ^ p < 1 := Real.rpow_lt_one hr0 hr1 (by linarith)
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (Real.rpow_nonneg hr0 p) hrp_lt).mul_left ((2 : ℝ) ^ p))
  · have hbase : 0 ≤ 2 - 1 / ((n + 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    exact mul_nonneg (Real.rpow_nonneg hbase p) (Real.rpow_nonneg hr0 _)
  · have hbase_le : 2 - 1 / ((n + 2 : ℕ) : ℝ) ≤ 2 := by
      have : 0 ≤ 1 / ((n + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hbase_nn : 0 ≤ 2 - 1 / ((n + 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have hrpow_eq : r ^ (p * ((n + 2 : ℕ) : ℝ)) = (r ^ p) ^ (n + 2) := by
      rw [Real.rpow_mul hr0, Real.rpow_natCast]
    rw [hrpow_eq]
    calc (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p * (r ^ p) ^ (n + 2)
        ≤ (2 : ℝ) ^ p * (r ^ p) ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase_nn hbase_le (by linarith))
            (pow_nonneg (Real.rpow_nonneg hr0 p) _)
      _ ≤ (2 : ℝ) ^ p * (r ^ p) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (Real.rpow_nonneg hr0 p) hrp_lt.le (by omega))
            (Real.rpow_nonneg (by norm_num) p)

/-- **Theorem 2.4:** for every real `p ≥ 1`, there exists a unique root
`r_p ∈ (0, 1)` of
`(1 - r) * ∑' n : ℕ, (2 - 1 / (n + 2)) ^ p * r ^ (p * (n + 2)) -`
`(1 - 3 * r + r * Real.log 2 - Real.log (2 - 2 * r) + r * Real.log (1 - r)) = 0`,
and for every `f ∈ IsClassC1` and `z ∈ Metric.closedBall (0 : ℂ) r_p`,
`‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ +`
`∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p * ‖z‖ ^ (p * (n + 2)) ≤ boundaryDistAtZero f`.
The radius `r_p` is sharp (attained by `extremalC1` at `r_p` and exceeded for every
`r ∈ (r_p, 1)`). -/
theorem bohr_power_radius_classC1 {p : ℝ} (hp : 1 ≤ p) :
    ∃! r_p ∈ Set.Ioo (0 : ℝ) 1,
      (1 - r_p) *
          (∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p * r_p ^ (p * ((n + 2 : ℕ) : ℝ))) -
        (1 - 3 * r_p + r_p * Real.log 2 - Real.log (2 - 2 * r_p) +
          r_p * Real.log (1 - r_p)) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC1 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r_p,
        ‖z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ +
          ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
            ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ)) ≤ boundaryDistAtZero f) ∧
      (r_p + ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + 2) * ((r_p : ℝ) : ℂ) ^ (n + 2)‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + 2)‖ ^ p *
          r_p ^ (p * ((n + 2 : ℕ) : ℝ)) = boundaryDistAtZero extremalC1) ∧
      (∀ r ∈ Set.Ioo r_p 1,
        boundaryDistAtZero extremalC1 <
          r + ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + 2) * ((r : ℝ) : ℂ) ^ (n + 2)‖ +
            ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + 2)‖ ^ p *
              r ^ (p * ((n + 2 : ℕ) : ℝ))) := by
  let S_p : ℝ → ℝ := fun r ↦
    ∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ))
  let Q : ℝ → ℝ := fun r ↦ (2 * r / (1 - r) + Real.log (1 - r)) + S_p r - (1 - Real.log 2)
  have hSp_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p)
    (e := fun n : ℕ ↦ p * ((n + 2 : ℕ) : ℝ))
    (fun n ↦ Real.rpow_pos_of_pos (by
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith) p)
    (fun n ↦ by positivity)
    (fun b hb0 hb1 ↦ summable_rpow_two_sub_inv_tail hp hb0 hb1)
  have hQ_cont : ContinuousOn Q (Set.Ico 0 1) :=
    (classC1_majorant_properties.1.add hSp_props.1).sub continuousOn_const
  have hQ_mono : StrictMonoOn Q (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp [Q]
    linarith [classC1_majorant_properties.2.1 hr₁ hr₂ hlt, hSp_props.2 hr₁ hr₂ hlt]
  have hSp0 : S_p 0 = 0 := by
    have h0 : ∀ n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p * (0 : ℝ) ^ (p * ((n + 2 : ℕ) : ℝ)) = 0 :=
      fun n ↦ by rw [Real.zero_rpow (by positivity), mul_zero]
    dsimp [S_p]
    simp_rw [h0, tsum_zero]
  have hQ0 : Q 0 < 0 := by
    dsimp [Q]; rw [hSp0]; norm_num; linarith [zero_lt_one_sub_log_two]
  have hQ_half : 0 < Q (1 / 2) := by
    have hSp_pos : 0 < S_p (1 / 2) := by
      have h0 := hSp_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    dsimp [Q]
    have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num [hlog_half] at *
    linarith
  obtain ⟨⟨r_p, ⟨hrp_ioo, hQrp⟩, hrp_uniq⟩, hQr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hQ_cont hQ_mono hQ0 hQ_half
  have h_eq_iff : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ((1 - r) * S_p r -
        (1 - 3 * r + r * Real.log 2 - Real.log (2 - 2 * r) + r * Real.log (1 - r)) = 0 ↔
        Q r = 0) := by
    intro r hr0 hr1
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
    have hlog2r : Real.log (2 - 2 * r) = Real.log 2 + Real.log (1 - r) := by
      rw [show 2 - 2 * r = 2 * (1 - r) by ring, Real.log_mul (by norm_num) h1r_pos.ne']
    have hid : (1 - r) * S_p r -
        (1 - 3 * r + r * Real.log 2 - Real.log (2 - 2 * r) + r * Real.log (1 - r)) =
        (1 - r) * Q r := by
      dsimp [Q]
      rw [hlog2r]
      field_simp [h1r_pos.ne']
      ring
    rw [hid, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left h1r_pos.ne', fun h ↦ Or.inr h⟩
  have h_series_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
      r + (∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2)) + S_p r - (1 - Real.log 2) =
        Q r := by
    intro r hr0 hr1
    have hfull := hasSum_two_sub_inv_mul_pow hr0 hr1
    have hshift := (hasSum_nat_add_iff' 1).mpr hfull
    simp only [Finset.sum_range_one, zero_add, Nat.cast_one, div_one, pow_one] at hshift
    have htail : (∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2)) =
        2 * r / (1 - r) + Real.log (1 - r) - (2 - 1) * r := by
      have heq : (fun n : ℕ ↦ (2 - 1 / ((n + 1 + 1 : ℕ) : ℝ)) * r ^ (n + 1 + 1)) =
          (fun n : ℕ ↦ (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2)) := rfl
      rw [← heq, hshift.tsum_eq]
    rw [htail]
    dsimp [Q]
    ring
  refine ⟨r_p, ⟨hrp_ioo, (h_eq_iff r_p hrp_ioo.1.le hrp_ioo.2).mpr hQrp, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hEq₂, _⟩ ↦ hrp_uniq r₂
      ⟨hr₂_ioo, (h_eq_iff r₂ hr₂_ioo.1.le hr₂_ioo.2).mp hEq₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r_p := mem_closedBall_zero_iff.mp hz_cb
    have hz_lt : ‖z‖ < 1 := hz_norm.trans_lt hrp_ioo.2
    have htail1 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) ≤
          ∑' n : ℕ, (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r_p ^ (n + 2) := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖ ≤
          (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r_p ^ (n + 2) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC1_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
        have hb_nn : 0 ≤ 2 - 1 / ((n + 2 : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
          have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) hb_nn
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2) * z ^ (n + 2)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_two_sub_inv_tail hrp_ioo.1.le hrp_ioo.2 2)
      exact hsumm_lhs.tsum_le_tsum hterm_le
        (summable_two_sub_inv_tail hrp_ioo.1.le hrp_ioo.2 2)
    have htail2 :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
          ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ))) ≤ S_p r_p := by
      have hsumm_z : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + 2)‖ ^ p *
          ‖z‖ ^ (p * ((n + 2 : ℕ) : ℝ))) := by
        refine Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
            (Real.rpow_nonneg (norm_nonneg _) _))
          (fun n ↦ ?_) (summable_rpow_two_sub_inv_tail hp (norm_nonneg z) hz_lt)
        have hc := classC1_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hc (by linarith))
          (Real.rpow_nonneg (norm_nonneg z) _)
      refine hsumm_z.tsum_le_tsum (fun n ↦ ?_)
        (summable_rpow_two_sub_inv_tail hp hrp_ioo.1.le hrp_ioo.2)
      have hc := classC1_taylorCoeff_bound hf (by omega : 1 ≤ n + 2)
      exact mul_le_mul
        (Real.rpow_le_rpow (norm_nonneg _) hc (by linarith))
        (Real.rpow_le_rpow (norm_nonneg z) hz_norm (by positivity))
        (Real.rpow_nonneg (norm_nonneg z) _)
        (Real.rpow_nonneg (by
          have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
          have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith) p)
    have hQ_le0 := hQr_le r_p hrp_ioo hQrp r_p ⟨hrp_ioo.1.le, le_rfl⟩
    have hse := h_series_eq r_p hrp_ioo.1.le hrp_ioo.2
    have hbd := one_sub_log_two_le_boundaryDistAtZero_of_isClassC1 hf
    linarith
  · have hterm1 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC1 (n + 2) * ((r_p : ℝ) : ℂ) ^ (n + 2)‖ =
          (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r_p ^ (n + 2) := fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrp_ioo.1.le,
        taylorCoeffZero_extremalC1 (by omega : 1 ≤ n + 2), norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      have hdiv : 1 / ((n + 2 : ℕ) : ℂ) = (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have h2 : (2 : ℂ) - (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) =
          (((2 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_ofNat]
      rw [hdiv, h2, Complex.norm_real, Real.norm_of_nonneg]
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have hterm2 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC1 (n + 2)‖ ^ p * r_p ^ (p * ((n + 2 : ℕ) : ℝ)) =
          (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p * r_p ^ (p * ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
      rw [taylorCoeffZero_extremalC1 (by omega : 1 ≤ n + 2), norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      have hdiv : 1 / ((n + 2 : ℕ) : ℂ) = (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have h2 : (2 : ℂ) - (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) =
          (((2 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_ofNat]
      rw [hdiv, h2, Complex.norm_real, Real.norm_of_nonneg]
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    simp_rw [hterm1, hterm2]
    rw [boundaryDistAtZero_extremalC1]
    have hse := h_series_eq r_p hrp_ioo.1.le hrp_ioo.2
    rw [hQrp, sub_eq_zero] at hse
    exact hse
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hrp_ioo.1.trans hr.1, hr.2⟩
    have hterm1 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC1 (n + 2) * ((r : ℝ) : ℂ) ^ (n + 2)‖ =
          (2 - 1 / ((n + 2 : ℕ) : ℝ)) * r ^ (n + 2) := fun n ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_ioo.1.le,
        taylorCoeffZero_extremalC1 (by omega : 1 ≤ n + 2), norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      have hdiv : 1 / ((n + 2 : ℕ) : ℂ) = (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have h2 : (2 : ℂ) - (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) =
          (((2 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_ofNat]
      rw [hdiv, h2, Complex.norm_real, Real.norm_of_nonneg]
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have hterm2 : ∀ n : ℕ,
        ‖Complex.taylorCoeffZero extremalC1 (n + 2)‖ ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ)) =
          (2 - 1 / ((n + 2 : ℕ) : ℝ)) ^ p * r ^ (p * ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
      rw [taylorCoeffZero_extremalC1 (by omega : 1 ≤ n + 2), norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      have hdiv : 1 / ((n + 2 : ℕ) : ℂ) = (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      have h2 : (2 : ℂ) - (((1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) =
          (((2 - 1 / ((n + 2 : ℕ) : ℝ) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_ofNat]
      rw [hdiv, h2, Complex.norm_real, Real.norm_of_nonneg]
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    simp_rw [hterm1, hterm2]
    rw [boundaryDistAtZero_extremalC1]
    have hQr_pos : 0 < Q r := by
      rw [← hQrp]
      exact hQ_mono ⟨hrp_ioo.1.le, hrp_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    have hse := h_series_eq r hr_ioo.1.le hr_ioo.2
    linarith

end Theorem24

/-! ### Theorems 2.5 and 2.6: Sharp Bohr–Rogosinski radii for $\mathcal{C}_1$ -/

section Theorems25And26

/-- **Theorem 2.5:** for every integer `N ≥ 2`, there exists a
unique root `r_{1,N} ∈ (0, 1)` of
`2 * r / (1 - r) + Real.log (1 - r) + ∑' n : ℕ, (2 - 1 / (n + N)) * r ^ (n + N) -`
`(1 - Real.log 2) = 0`,
and for every `f ∈ IsClassC1` and `z ∈ Metric.closedBall (0 : ℂ) r_{1,N}`,
`‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ boundaryDistAtZero f`.
The radius `r_{1,N}` is sharp (attained by `extremalC1` at `-r_{1,N}` and exceeded for every
`r ∈ (r_{1,N}, 1)`). -/
theorem rogosinski_radius_classC1 {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₁N ∈ Set.Ioo (0 : ℝ) 1,
      2 * r₁N / (1 - r₁N) + Real.log (1 - r₁N) +
        (∑' n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * r₁N ^ (n + N)) - (1 - Real.log 2) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC1 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r₁N,
        ‖f z‖ + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          boundaryDistAtZero f) ∧
      (‖extremalC1 (-((r₁N : ℝ) : ℂ))‖ +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r₁N : ℝ) : ℂ)) ^ (n + N)‖ =
          boundaryDistAtZero extremalC1) ∧
      (∀ r ∈ Set.Ioo r₁N 1,
        boundaryDistAtZero extremalC1 <
          ‖extremalC1 (-((r : ℝ) : ℂ))‖ +
            ∑' n : ℕ,
              ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r : ℝ) : ℂ)) ^ (n + N)‖) := by
  let T_N : ℝ → ℝ := fun r ↦ ∑' n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * r ^ (n + N)
  let R : ℝ → ℝ := fun r ↦ (2 * r / (1 - r) + Real.log (1 - r)) + T_N r - (1 - Real.log 2)
  have hTN_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ 2 - 1 / ((n + N : ℕ) : ℝ))
    (e := fun n : ℕ ↦ ((n + N : ℕ) : ℝ))
    (fun n ↦ by
      have h1 : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + N)
      have : 1 / ((n + N : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith)
    (fun n ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      simpa only [Real.rpow_natCast] using summable_two_sub_inv_tail hb0 hb1 N)
  have hTN_eq : ∀ r : ℝ,
      (∑' n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * r ^ ((n + N : ℕ) : ℝ)) = T_N r := fun r ↦ by
    simp only [T_N, Real.rpow_natCast]
  have hTN0 : T_N 0 = 0 := by
    have h0 : ∀ n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * (0 : ℝ) ^ (n + N) = 0 := fun n ↦ by
      rw [zero_pow (by omega), mul_zero]
    dsimp [T_N]
    simp_rw [h0, tsum_zero]
  have hR_cont : ContinuousOn R (Set.Ico 0 1) :=
    (classC1_majorant_properties.1.add (hTN_props.1.congr fun r _ ↦ (hTN_eq r).symm)).sub
      continuousOn_const
  have hR_mono : StrictMonoOn R (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp [R]
    have hlt' : T_N r₁ < T_N r₂ := by
      have h := hTN_props.2 hr₁ hr₂ hlt
      simpa only [hTN_eq] using h
    linarith [classC1_majorant_properties.2.1 hr₁ hr₂ hlt]
  have hR0 : R 0 < 0 := by
    dsimp [R]; rw [hTN0]; norm_num; linarith [zero_lt_one_sub_log_two]
  have hR_half : 0 < R (1 / 2) := by
    have hTN_pos : 0 < T_N (1 / 2) := by
      have h0 : T_N 0 < T_N (1 / 2) := by
        have h := hTN_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
          (by norm_num : (0 : ℝ) < 1 / 2)
        simpa only [hTN_eq] using h
      linarith
    dsimp [R]
    have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    norm_num [hlog_half] at *
    linarith
  obtain ⟨⟨r₁N, ⟨hr₁N_ioo, hRr₁N⟩, hr₁N_uniq⟩, hRr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hR_cont hR_mono hR0 hR_half
  refine ⟨r₁N, ⟨hr₁N_ioo, hRr₁N, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hRr₂, _⟩ ↦ hr₁N_uniq r₂ ⟨hr₂_ioo, hRr₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r₁N := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₁N_ioo.2)
    have hgd := classC1_growth_and_distortion hf hz_ball
    have hm1 := classC1_majorant_properties.2.1.monotoneOn
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz_ball⟩ ⟨hr₁N_ioo.1.le, hr₁N_ioo.2⟩ hz_norm
    have htail_le :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) ≤ T_N r₁N := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          (2 - 1 / ((n + N : ℕ) : ℝ)) * r₁N ^ (n + N) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC1_taylorCoeff_bound hf (by omega : 1 ≤ n + N)
        have hb_nn : 0 ≤ 2 - 1 / ((n + N : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + N)
          have : 1 / ((n + N : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) hb_nn
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_two_sub_inv_tail hr₁N_ioo.1.le hr₁N_ioo.2 N)
      exact hsumm_lhs.tsum_le_tsum hterm_le
        (summable_two_sub_inv_tail hr₁N_ioo.1.le hr₁N_ioo.2 N)
    have hR_le0 := hRr_le r₁N hr₁N_ioo hRr₁N r₁N ⟨hr₁N_ioo.1.le, le_rfl⟩
    have hbd := one_sub_log_two_le_boundaryDistAtZero_of_isClassC1 hf
    dsimp [R] at hR_le0
    linarith [hgd.1.2]
  · obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC1_neg_eval hr₁N_ioo.1.le hr₁N_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r₁N : ℝ) : ℂ)) ^ (n + N)‖) =
          T_N r₁N :=
      tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC1]
    dsimp [R] at hRr₁N
    linarith
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁N_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC1_neg_eval hr_ioo.1.le hr_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r : ℝ) : ℂ)) ^ (n + N)‖) =
          T_N r :=
      tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC1]
    have hRr_pos : 0 < R r := by
      rw [← hRr₁N]
      exact hR_mono ⟨hr₁N_ioo.1.le, hr₁N_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    dsimp [R] at hRr_pos
    linarith

/-- **Theorem 2.6:** for every integer `N ≥ 2`, there exists a
unique root `r_{2,N} ∈ (0, 1)` of
`(2 * r / (1 - r) + Real.log (1 - r)) ^ 2 + ∑' n : ℕ, (2 - 1 / (n + N)) * r ^ (n + N) -`
`(1 - Real.log 2) = 0`,
and for every `f ∈ IsClassC1` and `z ∈ Metric.closedBall (0 : ℂ) r_{2,N}`,
`‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤ boundaryDistAtZero f`.
The radius `r_{2,N}` is sharp (attained by `extremalC1` at `-r_{2,N}` and exceeded for every
`r ∈ (r_{2,N}, 1)`). -/
theorem bohr_rogosinski_sq_radius_classC1 {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₂N ∈ Set.Ioo (0 : ℝ) 1,
      (2 * r₂N / (1 - r₂N) + Real.log (1 - r₂N)) ^ 2 +
        (∑' n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * r₂N ^ (n + N)) - (1 - Real.log 2) = 0 ∧
      (∀ (f : ℂ → ℂ), IsClassC1 f → ∀ z ∈ Metric.closedBall (0 : ℂ) r₂N,
        ‖f z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          boundaryDistAtZero f) ∧
      (‖extremalC1 (-((r₂N : ℝ) : ℂ))‖ ^ 2 +
        ∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r₂N : ℝ) : ℂ)) ^ (n + N)‖ =
          boundaryDistAtZero extremalC1) ∧
      (∀ r ∈ Set.Ioo r₂N 1,
        boundaryDistAtZero extremalC1 <
          ‖extremalC1 (-((r : ℝ) : ℂ))‖ ^ 2 +
            ∑' n : ℕ,
              ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r : ℝ) : ℂ)) ^ (n + N)‖) := by
  let M : ℝ → ℝ := fun r ↦ 2 * r / (1 - r) + Real.log (1 - r)
  let T_N : ℝ → ℝ := fun r ↦ ∑' n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * r ^ (n + N)
  let S : ℝ → ℝ := fun r ↦ M r ^ 2 + T_N r - (1 - Real.log 2)
  have hTN_props := series_rpow_continuousOn_strictMonoOn
    (c := fun n : ℕ ↦ 2 - 1 / ((n + N : ℕ) : ℝ))
    (e := fun n : ℕ ↦ ((n + N : ℕ) : ℝ))
    (fun n ↦ by
      have h1 : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + N)
      have : 1 / ((n + N : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith)
    (fun n ↦ by positivity)
    (fun b hb0 hb1 ↦ by
      simpa only [Real.rpow_natCast] using summable_two_sub_inv_tail hb0 hb1 N)
  have hTN_eq : ∀ r : ℝ,
      (∑' n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * r ^ ((n + N : ℕ) : ℝ)) = T_N r := fun r ↦ by
    simp only [T_N, Real.rpow_natCast]
  have hTN0 : T_N 0 = 0 := by
    have h0 : ∀ n : ℕ, (2 - 1 / ((n + N : ℕ) : ℝ)) * (0 : ℝ) ^ (n + N) = 0 := fun n ↦ by
      rw [zero_pow (by omega), mul_zero]
    dsimp [T_N]
    simp_rw [h0, tsum_zero]
  have hM_sq_mono : StrictMonoOn (fun r : ℝ ↦ M r ^ 2) (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hm1 := classC1_majorant_properties.2.2 r₁ hr₁
    have hlt_m := classC1_majorant_properties.2.1 hr₁ hr₂ hlt
    nlinarith
  have hS_cont : ContinuousOn S (Set.Ico 0 1) :=
    ((classC1_majorant_properties.1.pow 2).add (hTN_props.1.congr fun r _ ↦ (hTN_eq r).symm)).sub
      continuousOn_const
  have hS_mono : StrictMonoOn S (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp [S]
    have hlt' : T_N r₁ < T_N r₂ := by
      have h := hTN_props.2 hr₁ hr₂ hlt
      simpa only [hTN_eq] using h
    linarith [hM_sq_mono hr₁ hr₂ hlt]
  have hS0 : S 0 < 0 := by
    dsimp [S, M]; rw [hTN0]; norm_num; linarith [zero_lt_one_sub_log_two]
  have hS_half : 0 < S (1 / 2) := by
    have hTN_pos : 0 < T_N (1 / 2) := by
      have h0 : T_N 0 < T_N (1 / 2) := by
        have h := hTN_props.2 ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩
          (by norm_num : (0 : ℝ) < 1 / 2)
        simpa only [hTN_eq] using h
      linarith
    dsimp [S, M]
    have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog2_lt : Real.log 2 < 1 := by linarith [zero_lt_one_sub_log_two]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num [hlog_half] at *
    nlinarith
  obtain ⟨⟨r₂N, ⟨hr₂N_ioo, hSr₂N⟩, hr₂N_uniq⟩, hSr_le⟩ :=
    existsUnique_root_Ioo_of_strictMonoOn (by norm_num) (by norm_num) hS_cont hS_mono hS0 hS_half
  refine ⟨r₂N, ⟨hr₂N_ioo, hSr₂N, ?_, ?_, ?_⟩,
    fun r₂ ⟨hr₂_ioo, hSr₂, _⟩ ↦ hr₂N_uniq r₂ ⟨hr₂_ioo, hSr₂⟩⟩
  · intro f hf z hz_cb
    have hz_norm : ‖z‖ ≤ r₂N := mem_closedBall_zero_iff.mp hz_cb
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₂N_ioo.2)
    have hgd := classC1_growth_and_distortion hf hz_ball
    have hm1 := classC1_majorant_properties.2.1.monotoneOn
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz_ball⟩ ⟨hr₂N_ioo.1.le, hr₂N_ioo.2⟩ hz_norm
    have hfsq_le : ‖f z‖ ^ 2 ≤ M r₂N ^ 2 := by
      have hf_nn : 0 ≤ ‖f z‖ := norm_nonneg _
      have hmr_nn : 0 ≤ M r₂N := classC1_majorant_properties.2.2 r₂N ⟨hr₂N_ioo.1.le, hr₂N_ioo.2⟩
      have h1 : ‖f z‖ ≤ M r₂N := (hgd.1.2).trans hm1
      nlinarith
    have htail_le :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) ≤ T_N r₂N := by
      have hterm_le : ∀ n : ℕ, ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖ ≤
          (2 - 1 / ((n + N : ℕ) : ℝ)) * r₂N ^ (n + N) := fun n ↦ by
        rw [norm_mul, norm_pow]
        have hc := classC1_taylorCoeff_bound hf (by omega : 1 ≤ n + N)
        have hb_nn : 0 ≤ 2 - 1 / ((n + N : ℕ) : ℝ) := by
          have h1 : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + N)
          have : 1 / ((n + N : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          linarith
        exact mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg z) hz_norm _)
          (pow_nonneg (norm_nonneg z) _) hb_nn
      have hsumm_lhs : Summable (fun n : ℕ ↦ ‖Complex.taylorCoeffZero f (n + N) * z ^ (n + N)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (summable_two_sub_inv_tail hr₂N_ioo.1.le hr₂N_ioo.2 N)
      exact hsumm_lhs.tsum_le_tsum hterm_le
        (summable_two_sub_inv_tail hr₂N_ioo.1.le hr₂N_ioo.2 N)
    have hS_le0 := hSr_le r₂N hr₂N_ioo hSr₂N r₂N ⟨hr₂N_ioo.1.le, le_rfl⟩
    have hbd := one_sub_log_two_le_boundaryDistAtZero_of_isClassC1 hf
    dsimp [S] at hS_le0
    linarith
  · obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC1_neg_eval hr₂N_ioo.1.le hr₂N_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r₂N : ℝ) : ℂ)) ^ (n + N)‖) =
          T_N r₂N :=
      tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC1]
    dsimp [S, M] at hSr₂N
    linarith
  · intro r hr
    have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₂N_ioo.1.trans hr.1, hr.2⟩
    obtain ⟨_, hf_eq, _, hcoeff_eq⟩ := extremalC1_neg_eval hr_ioo.1.le hr_ioo.2
    have htsum_eq :
        (∑' n : ℕ, ‖Complex.taylorCoeffZero extremalC1 (n + N) * (-((r : ℝ) : ℂ)) ^ (n + N)‖) =
          T_N r :=
      tsum_congr fun n ↦ hcoeff_eq (n + N) (by omega)
    rw [hf_eq, htsum_eq, boundaryDistAtZero_extremalC1]
    have hSr_pos : 0 < S r := by
      rw [← hSr₂N]
      exact hS_mono ⟨hr₂N_ioo.1.le, hr₂N_ioo.2⟩ ⟨hr_ioo.1.le, hr_ioo.2⟩ hr.1
    dsimp [S, M] at hSr_pos
    linarith

end Theorems25And26

end Papers.arxiv_2605_22930
