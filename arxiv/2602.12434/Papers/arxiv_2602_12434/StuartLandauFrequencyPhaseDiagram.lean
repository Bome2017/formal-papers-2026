module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauFrequencyBifurcations

/-!
# Stuart-Landau Frequency Phase Diagram: Proposition 1(3)--(4) and Erratum

Formalizes Proposition 1(3)--(4), Appendix B(3)--(4), `stuartLandauFreqEllipseSigmaSq` branch
monotonicity, and the Proposition 1(4) erratum (`arXiv:2602.12434v1`, Section 4.1.2, Appendix B)
under standard Lean axioms; Section 4.1.3 crossings live in `StuartLandauFrequencyCrossings`.

## Main declarations

* `stuartLandauFreqTraceEllipse`, `stuartLandauFreqEllipseSigmaSq`,
  `stuartLandauFreqCritCurve_ellipse_diff_eq`, `stuartLandauFreqCritCurve_ellipse_comparison`,
  `stuartLandauFreqTraceEllipse_le_ray_iff`, `stuartLandauFreq_unique_eq_of_le_critMu`,
  `stuartLandauFreqEllipseSigmaSq_branch_monotonicity`,
  `stuartLandauFreq_three_roots_iff_of_gt_critMu`, `stuartLandauFreqStableRegion`,
  `stuartLandauFreq_phaseLocked_region_iff`, `stuartLandauFreq_three_equilibria_subregions`,
  `stuartLandauFreq_prop1_4_centralCap_counterexample`.

## Source correspondence & errata

- `main.tex`: Section 4.1.2 (lines 581--602, 620) and Appendix B
  (lines 1365--1450: `\eqref{eq:ellipse}`, `\eqref{eq:det_bdry}`, `\eqref{eq:dash-dot}`).
- `Source discrepancies`: Proposition 1(4) (`main.tex:601`) overlooks the `|\tilde{\sigma}| \le 1`
  central cap (`stuartLandauFreq_prop1_4_centralCap_counterexample`).
-/

public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Ellipse/Fold Intersection & Monotonicity of `1/x - μ̃^2 (1 - x)^2` -/

section EllipseFoldAndMonotonicity

/-- Trace-zero ellipse `μ̃^2 / 8 + σ̃^2 / 2 = 1` (`|v|^2 = 1/2`). -/
@[expose] def stuartLandauFreqTraceEllipse (muTilde sigmaTilde : ℝ) : Prop :=
  muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 = 1

theorem stuartLandauFreqTraceEllipse_def :
    stuartLandauFreqTraceEllipse = fun muTilde sigmaTilde : ℝ ↦
      muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 = 1 := rfl

@[simp, grind =]
theorem stuartLandauFreqTraceEllipse_iff (muTilde sigmaTilde : ℝ) :
    stuartLandauFreqTraceEllipse muTilde sigmaTilde ↔
      muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 = 1 := Iff.rfl

/-- Squared-detuning function `g(x) = 1/x - μ̃^2 (1 - x)^2` along fixed `μ̃`. -/
@[expose] noncomputable def stuartLandauFreqEllipseSigmaSq (muTilde x : ℝ) : ℝ :=
  1 / x - muTilde ^ 2 * (1 - x) ^ 2

theorem stuartLandauFreqEllipseSigmaSq_def :
    stuartLandauFreqEllipseSigmaSq = fun muTilde x : ℝ ↦
      1 / x - muTilde ^ 2 * (1 - x) ^ 2 := rfl

@[simp, grind =]
theorem stuartLandauFreqEllipseSigmaSq_apply (muTilde x : ℝ) :
    stuartLandauFreqEllipseSigmaSq muTilde x = 1 / x - muTilde ^ 2 * (1 - x) ^ 2 := rfl

private lemma sq_four_sqrt_two_div_three : (4 * Real.sqrt 2 / 3) ^ 2 = (32 : ℝ) / 9 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sq_tip_mu : (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) ^ 2 = (27 : ℝ) / 8 := by
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

private lemma tip_lt_four_sqrt_two_div_three :
    3 * Real.sqrt 3 / (2 * Real.sqrt 2) < 4 * Real.sqrt 2 / 3 :=
  (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
    rw [sq_tip_mu, sq_four_sqrt_two_div_three]; norm_num

private lemma four_sqrt_two_div_three_lt_two : 4 * Real.sqrt 2 / 3 < 2 :=
  (sq_lt_sq₀ (by positivity) (by norm_num)).mp <| by
    rw [sq_four_sqrt_two_div_three]; norm_num

/-- For `0 < μ̃`, the trace of `stuartLandauFreqJacobian μ̃ σ̃ p.1 p.2` is negative iff
`1 / 2 < p.1 ^ 2 + p.2 ^ 2`. -/
theorem stuartLandauFreqTrace_neg_iff {muTilde : ℝ} (hmu : 0 < muTilde) (sigmaTilde : ℝ)
    (p : ℝ × ℝ) :
    (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ↔
      1 / 2 < p.1 ^ 2 + p.2 ^ 2 := by
  rw [stuartLandauFreqJacobian_trace]
  exact ⟨fun h ↦ (mul_neg_iff.mp h).elim (fun ⟨_, h2⟩ ↦ by linarith)
      fun ⟨h1, _⟩ ↦ absurd h1 (by linarith),
    fun h ↦ mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩

private lemma exists_mem_Ioo_sign {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h : (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0)) :
    ∃ x ∈ Ioo a b, f x = 0 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hab.le hf ⟨ha.le, hb.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ha.ne (h ▸ hx0),
      lt_of_le_of_ne hx.2 fun h ↦ hb.ne' (h ▸ hx0)⟩, hx0⟩
  · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hab.le hf ⟨hb.le, ha.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ha.ne' (h ▸ hx0),
      lt_of_le_of_ne hx.2 fun h ↦ hb.ne (h ▸ hx0)⟩, hx0⟩

/-- Algebraic difference between the parametric fold curve and the trace-zero ellipse on
`[1/3, 1)`. -/
theorem stuartLandauFreqCritCurve_ellipse_diff_eq {x : ℝ} (hx : x ∈ Ico (1 / 3 : ℝ) 1) :
    (stuartLandauFreqCritSigma x) ^ 2 / 2 + (stuartLandauFreqCritMu x) ^ 2 / 8 - 1 =
      (2 * x - 1) ^ 2 * (4 * x - 3) / (16 * x ^ 2 * (1 - x)) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  rw [stuartLandauFreqCritSigma_def, stuartLandauFreqCritMu_def,
    Real.sq_sqrt (div_nonneg (by linarith [hx.1]) (by positivity)),
    div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith [hx.2])]
  field_simp [hx0.ne', (sub_pos.mpr hx.2).ne']; ring

/-- Relative position of `(±critSigma x, critMu x)` and the trace-zero ellipse on `[1/3, 1)`. -/
theorem stuartLandauFreqCritCurve_ellipse_comparison :
    (∀ x ∈ Ico (1 / 3 : ℝ) (3 / 4), x ≠ 1 / 2 →
      (stuartLandauFreqCritMu x) ^ 2 / 8 + (stuartLandauFreqCritSigma x) ^ 2 / 2 < 1) ∧
    (stuartLandauFreqTraceEllipse (stuartLandauFreqCritMu (1 / 2))
        (stuartLandauFreqCritSigma (1 / 2)) ∧
      4 * Real.sqrt 2 / 3 < stuartLandauFreqCritMu (1 / 2)) ∧
    (stuartLandauFreqTraceEllipse (stuartLandauFreqCritMu (3 / 4))
        (stuartLandauFreqCritSigma (3 / 4)) ∧
      stuartLandauFreqCritMu (3 / 4) =
        (4 / Real.sqrt 5) * |stuartLandauFreqCritSigma (3 / 4)|) ∧
    (∀ x ∈ Ioo (3 / 4 : ℝ) 1,
      1 < (stuartLandauFreqCritMu x) ^ 2 / 8 + (stuartLandauFreqCritSigma x) ^ 2 / 2) := by
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hden : ∀ x ∈ Ico (1 / 3 : ℝ) 1, 0 < 16 * x ^ 2 * (1 - x) := fun x hx ↦
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hx.1]))) (by linarith [hx.2])
  refine ⟨fun x hx hne ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · have hd := stuartLandauFreqCritCurve_ellipse_diff_eq ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hnum := mul_neg_of_pos_of_neg
      (sq_pos_of_ne_zero (fun h : 2 * x - 1 = 0 ↦ hne (by linarith)))
      (by linarith [hx.2] : 4 * x - 3 < 0)
    linarith [div_neg_of_neg_of_pos hnum (hden x ⟨hx.1, hx.2.trans (by norm_num)⟩)]
  · rw [stuartLandauFreqTraceEllipse_iff, stuartLandauFreqCritCurve_at_one_half.1,
      stuartLandauFreqCritCurve_at_one_half.2]; norm_num
  · rw [stuartLandauFreqCritCurve_at_one_half.2]; exact four_sqrt_two_div_three_lt_two
  · rw [stuartLandauFreqTraceEllipse_iff, stuartLandauFreqCritCurve_at_three_fourths.1,
      stuartLandauFreqCritCurve_at_three_fourths.2, sq_four_sqrt_two_div_three, div_pow, h10sq]
    norm_num
  · rw [stuartLandauFreqCritCurve_at_three_fourths.1, stuartLandauFreqCritCurve_at_three_fourths.2,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 10 / 3),
      show Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
  · have hd := stuartLandauFreqCritCurve_ellipse_diff_eq ⟨by linarith [hx.1], hx.2⟩
    have hnum := mul_pos (sq_pos_of_ne_zero fun h ↦ by linarith [hx.1] : 0 < (2 * x - 1) ^ 2)
      (by linarith [hx.1] : 0 < 4 * x - 3)
    linarith [div_pos hnum (hden x ⟨by linarith [hx.1], hx.2⟩)]

/-- On `μ̃ > 0`, `μ̃^2/8 + σ̃^2/2 = 1`: `μ̃ ≤ (4/√5)|σ̃| ↔ μ̃ ≤ 4√2/3 ↔ √10/3 ≤ |σ̃|`. -/
theorem stuartLandauFreqTraceEllipse_le_ray_iff {muTilde sigmaTilde : ℝ} (hmu : 0 < muTilde)
    (hell : stuartLandauFreqTraceEllipse muTilde sigmaTilde) :
    (muTilde ≤ (4 / Real.sqrt 5) * |sigmaTilde| ↔ muTilde ≤ 4 * Real.sqrt 2 / 3) ∧
      (muTilde ≤ 4 * Real.sqrt 2 / 3 ↔ Real.sqrt 10 / 3 ≤ |sigmaTilde|) := by
  rw [stuartLandauFreqTraceEllipse_iff] at hell
  have hs2 : sigmaTilde ^ 2 = 2 - muTilde ^ 2 / 4 := by linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← sq_le_sq₀ hmu.le (by positivity : 0 ≤ (4 / Real.sqrt 5) * |sigmaTilde|),
      ← sq_le_sq₀ hmu.le (by positivity : 0 ≤ 4 * Real.sqrt 2 / 3),
      mul_pow, div_pow, h5, sq_abs, hs2, sq_four_sqrt_two_div_three]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [← sq_le_sq₀ hmu.le (by positivity : 0 ≤ 4 * Real.sqrt 2 / 3),
      ← sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt 10 / 3) (abs_nonneg _),
      sq_four_sqrt_two_div_three, div_pow, h10, sq_abs, hs2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `|σ̃| ≤ 1`, any equilibrium amplitude `x ∈ (1/2, 1)` forces `1 - 2 μ̃^2 x^2 (1 - x) < 0`.
-/
theorem stuartLandauFreq_det_neg_of_abs_le_one_of_Ioo_half_one {muTilde sigmaTilde x : ℝ}
    (hsigma : |sigmaTilde| ≤ 1) (hx : x ∈ Ioo (1 / 2 : ℝ) 1)
    (hroot : x * (muTilde ^ 2 * (1 - x) ^ 2 + sigmaTilde ^ 2) = 1) :
    1 - 2 * muTilde ^ 2 * x ^ 2 * (1 - x) < 0 := by
  have hle : 1 - x ≤ x * (muTilde ^ 2 * (1 - x) ^ 2) := by
    nlinarith [mul_le_of_le_one_right (by linarith [hx.1] : 0 ≤ x)
      ((sq_le_one_iff_abs_le_one _).mpr hsigma)]
  have hge1 : 1 ≤ x * muTilde ^ 2 * (1 - x) := by
    by_contra hlt
    have hmul := mul_lt_mul_of_pos_right (not_le.mp hlt) (sub_pos.mpr hx.2)
    linarith [show x * (muTilde ^ 2 * (1 - x) ^ 2) = (x * muTilde ^ 2 * (1 - x)) * (1 - x) by ring]
  nlinarith [hx.1, show 2 * muTilde ^ 2 * x ^ 2 * (1 - x) = 2 * x * (x * muTilde ^ 2 * (1 - x)) by
    ring]

/-- Derivative of `stuartLandauFreqEllipseSigmaSq μ̃` for `x ≠ 0`. -/
theorem hasDerivAt_stuartLandauFreqEllipseSigmaSq (muTilde : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (stuartLandauFreqEllipseSigmaSq muTilde)
      ((stuartLandauFreqCritCubic x * muTilde ^ 2 - 1) / x ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x := by
    simpa only [one_div] using (hasDerivAt_inv hx).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ muTilde ^ 2 * (1 - t) ^ 2) (-2 * muTilde ^ 2 * (1 - x)) x :=
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 2).const_mul
      (muTilde ^ 2)).congr_deriv (by simp; ring)
  rw [stuartLandauFreqEllipseSigmaSq_def]; refine (h1.sub h2).congr_deriv ?_
  rw [stuartLandauFreqCritCubic_def]; field_simp [hx]; ring

/-- For `0 < x`, `x * (μ̃ ^ 2 * (1 - x) ^ 2 + s) = 1` iff
`stuartLandauFreqEllipseSigmaSq μ̃ x = s`. -/
theorem stuartLandauFreqEllipseSigmaSq_eq_iff (muTilde s : ℝ) {x : ℝ} (hx : 0 < x) :
    x * (muTilde ^ 2 * (1 - x) ^ 2 + s) = 1 ↔ stuartLandauFreqEllipseSigmaSq muTilde x = s := by
  rw [stuartLandauFreqEllipseSigmaSq_apply]
  exact ⟨fun h ↦ by field_simp [hx.ne']; linarith, fun h ↦ by
    have : muTilde ^ 2 * (1 - x) ^ 2 + s = 1 / x := by linarith
    rw [this]; field_simp [hx.ne']⟩

private lemma ellipseSigmaSq_contOn_Ioi (muTilde : ℝ) :
    ContinuousOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioi 0) := by
  rw [stuartLandauFreqEllipseSigmaSq_def]
  exact ContinuousOn.sub (continuousOn_const.div continuousOn_id fun _ hx ↦ hx.ne') (by fun_prop)

/-- At any planar equilibrium `p`, `0 < p.1 ^ 2 + p.2 ^ 2` and the Jacobian determinant equals
`(1 - stuartLandauFreqCritCubic (p.1 ^ 2 + p.2 ^ 2) * μ̃ ^ 2) / (p.1 ^ 2 + p.2 ^ 2)`. -/
theorem stuartLandauFreqJacobian_det_on_eq_critCubic {muTilde sigmaTilde : ℝ} {p : ℝ × ℝ}
    (heq : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0) :
    0 < p.1 ^ 2 + p.2 ^ 2 ∧
      (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det =
        (1 - stuartLandauFreqCritCubic (p.1 ^ 2 + p.2 ^ 2) * muTilde ^ 2) /
          (p.1 ^ 2 + p.2 ^ 2) := by
  obtain ⟨hx_eq, _⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp heq
  exact ⟨witchRoot_pos hx_eq, by
    rw [stuartLandauFreqJacobian_det_on_eq heq, stuartLandauFreqCritCubic_def]; ring_nf⟩

private lemma exists_small_gt_sigmaSq {muTilde : ℝ} (u : ℝ) (hu : 0 < u) (s : ℝ) :
    ∃ a ∈ Ioo (0 : ℝ) u, s < stuartLandauFreqEllipseSigmaSq muTilde a := by
  let M : ℝ := max s 0 + muTilde ^ 2 + 2
  let a : ℝ := min (u / 2) (1 / M)
  have hM : 1 < M := by dsimp [M]; linarith [le_max_right s 0, sq_nonneg muTilde]
  have ha : 0 < a := lt_min (half_pos hu) (by positivity)
  have h1a : M ≤ 1 / a := (le_one_div (by positivity) ha).mpr (min_le_right _ _)
  have ha1 : a < 1 :=
    (min_le_right _ _).trans_lt ((one_div_lt_one_div_of_lt one_pos hM).trans_eq one_div_one)
  refine ⟨a, ⟨ha, (min_le_left _ _).trans_lt (half_lt_self hu)⟩, ?_⟩
  rw [stuartLandauFreqEllipseSigmaSq_apply]
  have hsq : (1 - a) ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  linarith [mul_le_of_le_one_right (sq_nonneg muTilde) hsq, le_max_left s 0]

private lemma exists_large_lt_sigmaSq {muTilde : ℝ} (hmu : 0 < muTilde) (u s : ℝ) :
    ∃ b : ℝ, max 1 u < b ∧ stuartLandauFreqEllipseSigmaSq muTilde b < s := by
  let b : ℝ := max 2 (u + 1) + (|s| + 1) / muTilde
  have hb2 : 2 ≤ b := le_trans (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
  have hmul : |s| + 1 ≤ muTilde * (b - 1) := by
    have : (|s| + 1) / muTilde ≤ b - 1 := by dsimp [b]; linarith [le_max_left (2 : ℝ) (u + 1)]
    calc |s| + 1 = muTilde * ((|s| + 1) / muTilde) := by field_simp [hmu.ne']
      _ ≤ muTilde * (b - 1) := mul_le_mul_of_nonneg_left this hmu.le
  have hsq : (|s| + 1) ^ 2 ≤ muTilde ^ 2 * (1 - b) ^ 2 := by
    have h := (sq_le_sq₀ (by positivity) (mul_nonneg hmu.le (by linarith))).mpr hmul
    rwa [mul_pow, show (b - 1) ^ 2 = (1 - b) ^ 2 by ring] at h
  have h1b : 1 / b ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hb2
  refine ⟨b, lt_of_le_of_lt (max_le (by linarith [le_max_left (2 : ℝ) (u + 1)])
    (by linarith [le_max_right (2 : ℝ) (u + 1)])) (lt_add_of_pos_right _ (by positivity)), ?_⟩
  rw [stuartLandauFreqEllipseSigmaSq_apply]; nlinarith [neg_abs_le s, abs_nonneg s]

private lemma g_antiOn_Icc {muTilde a b : ℝ} (ha : 0 ≤ a)
    (hlt : ∀ x ∈ Ioo a b, stuartLandauFreqCritCubic x * muTilde ^ 2 < 1) :
    StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Icc a b ∩ Ioi 0) := by
  refine strictAntiOn_of_deriv_neg ((convex_Icc a b).inter (convex_Ioi 0))
    ((ellipseSigmaSq_contOn_Ioi muTilde).mono inter_subset_right) fun x hx ↦ ?_
  rw [interior_inter, interior_Icc, interior_Ioi] at hx
  have hx0 : x ≠ 0 := (lt_of_le_of_lt ha hx.1.1).ne'
  rw [(hasDerivAt_stuartLandauFreqEllipseSigmaSq muTilde hx0).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (hlt x hx.1)) (sq_pos_of_ne_zero hx0)

private lemma critCubic_mul_sq_lt_on_le_tip {muTilde : ℝ} (hmu : 0 < muTilde)
    (hle : muTilde ≤ 3 * Real.sqrt 3 / (2 * Real.sqrt 2)) {x : ℝ} (hx0 : 0 < x)
    (hne : ¬(muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧ x = 2 / 3)) :
    stuartLandauFreqCritCubic x * muTilde ^ 2 < 1 := by
  by_cases hx1 : x < 1
  · have hm : muTilde ^ 2 ≤ 27 / 8 := sq_tip_mu ▸ (sq_le_sq₀ hmu.le (by positivity)).mpr hle
    have hmax := stuartLandauFreqCritCubic_le_max.2 x ⟨hx0.le, hx1.le⟩
    rcases lt_or_eq_of_le hle with hlt | hm_eq
    · exact (lt_div_iff₀ (sq_pos_of_pos hmu)).mp
        (stuartLandauFreqCritCubic_lt_of_lt_critMu hmu hlt x ⟨hx0, hx1⟩)
    · have hc := lt_of_le_of_ne hmax.1 fun h ↦ hne ⟨hm_eq, hmax.2.mp h⟩
      rcases le_or_gt (stuartLandauFreqCritCubic x) 0 with h0 | _
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 (sq_nonneg _)).trans_lt one_pos
      · nlinarith
  · have hle0 : stuartLandauFreqCritCubic x ≤ 0 := by
      rw [stuartLandauFreqCritCubic_def]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.mp hx1])
    exact (mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg _)).trans_lt one_pos

/-- Sign of `stuartLandauFreqCritCubic x * μ̃ ^ 2 - 1` relative to the two roots `x₁ < 2/3 < x₂`
when `3√3 / (2√2) < μ̃`. -/
theorem stuartLandauFreqCritCubic_mul_sq_lt_outside_roots {muTilde x₁ x₂ : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2)
    (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2) :
    (∀ x ∈ Ioo (0 : ℝ) x₁, stuartLandauFreqCritCubic x * muTilde ^ 2 < 1) ∧
    (∀ x ∈ Ioo x₁ x₂, 1 < stuartLandauFreqCritCubic x * muTilde ^ 2) ∧
    (∀ x ∈ Ioi x₂, stuartLandauFreqCritCubic x * muTilde ^ 2 < 1) := by
  have hmu : 0 < muTilde := lt_trans (by positivity) hgt
  refine ⟨fun x hx ↦ (lt_div_iff₀ (sq_pos_of_pos hmu)).mp ?_, fun x hx ↦ ?_,
    fun x hx ↦ (lt_div_iff₀ (sq_pos_of_pos hmu)).mp ?_⟩
  · rw [← hx₁_eq]; exact stuartLandauFreqCritCubic_strictMonoOn
      ⟨hx.1.le, hx.2.le.trans hx₁.2.le⟩ ⟨hx₁.1.le, hx₁.2.le⟩ hx.2
  · refine (div_lt_iff₀ (sq_pos_of_pos hmu)).mp ?_
    rcases le_or_gt x (2 / 3) with hx23 | hx23
    · rw [← hx₁_eq]; exact stuartLandauFreqCritCubic_strictMonoOn ⟨hx₁.1.le, hx₁.2.le⟩
        ⟨(hx₁.1.trans hx.1).le, hx23⟩ hx.1
    · rw [← hx₂_eq]; exact stuartLandauFreqCritCubic_strictAntiOn
        ⟨hx23.le, (hx.2.trans hx₂.2).le⟩ ⟨hx₂.1.le, hx₂.2.le⟩ hx.2
  · by_cases hx1 : x < 1
    · rw [← hx₂_eq]; exact stuartLandauFreqCritCubic_strictAntiOn ⟨hx₂.1.le, hx₂.2.le⟩
        ⟨(hx₂.1.trans hx).le, hx1.le⟩ hx
    · have hle0 : stuartLandauFreqCritCubic x ≤ 0 := by
        rw [stuartLandauFreqCritCubic_def]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.mp hx1])
      exact hle0.trans_lt (one_div_pos.mpr (sq_pos_of_pos hmu))

/-- Appendix B(3)--(4) unique-equilibrium regime (`0 < μ̃ ≤ 3√3 / (2√2)`). -/
theorem stuartLandauFreq_unique_eq_of_le_critMu {muTilde : ℝ} (hmu : 0 < muTilde)
    (hle : muTilde ≤ 3 * Real.sqrt 3 / (2 * Real.sqrt 2)) (sigmaTilde : ℝ) :
    StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioi 0) ∧
      (∃! p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0) ∧
      ∀ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 →
        ((0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det ↔
            ¬(muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧ sigmaTilde ^ 2 = 9 / 8)) ∧
          (muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧ sigmaTilde ^ 2 = 9 / 8 →
            p.1 ^ 2 + p.2 ^ 2 = 2 / 3 ∧
              (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det = 0) ∧
          ((stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ↔
            muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1)) := by
  have hanti1 : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioc 0 (2 / 3)) :=
    (g_antiOn_Icc le_rfl fun x hx ↦
      critCubic_mul_sq_lt_on_le_tip hmu hle hx.1 fun ⟨_, h⟩ ↦ hx.2.ne h).mono
      fun _ hy ↦ ⟨⟨hy.1.le, hy.2⟩, hy.1⟩
  have hanti2 : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ici (2 / 3)) :=
    fun a ha b _ hab ↦ (g_antiOn_Icc (by norm_num : (0 : ℝ) ≤ 2 / 3) (b := b) fun x hx ↦
      critCubic_mul_sq_lt_on_le_tip hmu hle (lt_trans (by norm_num) hx.1) fun ⟨_, h⟩ ↦ hx.1.ne' h)
      ⟨⟨ha, hab.le⟩, lt_of_lt_of_le (by norm_num) ha⟩
      ⟨⟨ha.trans hab.le, le_rfl⟩, lt_of_lt_of_le (by norm_num) (ha.trans hab.le)⟩ hab
  have hanti : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioi 0) :=
    fun a ha b _ hab ↦ by
      rcases le_or_gt b (2 / 3) with hb23 | hb23
      · exact hanti1 ⟨ha, hab.le.trans hb23⟩ ⟨ha.trans hab, hb23⟩ hab
      · rcases le_or_gt (2 / 3) a with ha23 | ha23
        · exact hanti2 ha23 (ha23.trans hab.le) hab
        · exact (hanti2 le_rfl hb23.le hb23).trans (hanti1 ⟨ha, ha23.le⟩ ⟨by norm_num, le_rfl⟩ ha23)
  obtain ⟨a, ha, hga⟩ := exists_small_gt_sigmaSq (muTilde := muTilde) 1 one_pos (sigmaTilde ^ 2)
  obtain ⟨b, hb, hgb⟩ := exists_large_lt_sigmaSq hmu a (sigmaTilde ^ 2)
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := exists_mem_Ioo_sign (lt_of_le_of_lt (le_max_right 1 a) hb)
    (((ellipseSigmaSq_contOn_Ioi muTilde).mono fun _ (hy : _ ∈ Icc a b) ↦
      ha.1.trans_le hy.1).sub continuousOn_const) (Or.inr ⟨sub_pos.mpr hga, sub_neg.mpr hgb⟩)
  have hx₀_pos : 0 < x₀ := ha.1.trans hx₀_mem.1
  have hx₀_val : stuartLandauFreqEllipseSigmaSq muTilde x₀ = sigmaTilde ^ 2 := sub_eq_zero.mp hx₀_eq
  obtain ⟨hp₀_eq, _⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
    ((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hx₀_pos).mpr hx₀_val)
  refine ⟨hanti, ⟨_, hp₀_eq, fun q hq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · obtain ⟨hq_r, hq_p⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde q).mp hq
    rwa [hanti.injOn (witchRoot_pos hq_r) hx₀_pos
      (((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2)
        (witchRoot_pos hq_r)).mp hq_r).trans hx₀_val.symm)] at hq_p
  · obtain ⟨hx_root, _⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp hp
    have hx_pos := witchRoot_pos hx_root
    have hg_eq :=
      (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hx_pos).mp hx_root
    have hdet_eq := (stuartLandauFreqJacobian_det_on_eq_critCubic hp).2
    have hcusp : ∀ hm : muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2),
        stuartLandauFreqEllipseSigmaSq muTilde (2 / 3) = 9 / 8 := fun hm ↦ by
      rw [stuartLandauFreqEllipseSigmaSq_apply, hm, sq_tip_mu]; norm_num
    have hdet0 : ∀ hm : muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2),
        (1 - stuartLandauFreqCritCubic (2 / 3) * muTilde ^ 2) / (2 / 3 : ℝ) = 0 := fun hm ↦ by
      rw [hm, stuartLandauFreqCritCubic_le_max.1, sq_tip_mu]; norm_num
    refine ⟨⟨fun hdet ⟨hm, hs⟩ ↦ ?_, fun hne ↦ ?_⟩, fun ⟨hm, hs⟩ ↦ ?_, ?_⟩
    · have h23 := hanti.injOn hx_pos (by norm_num) (hg_eq.trans (hs.symm ▸ (hcusp hm).symm))
      rw [hdet_eq, h23, hdet0 hm] at hdet; exact lt_irrefl 0 hdet
    · rw [hdet_eq]; exact div_pos (sub_pos.mpr (critCubic_mul_sq_lt_on_le_tip hmu hle hx_pos
        fun ⟨hm, h23⟩ ↦ hne ⟨hm, by rw [← hg_eq, h23, hcusp hm]⟩)) hx_pos
    · have h23 := hanti.injOn hx_pos (by norm_num) (hg_eq.trans (hs.symm ▸ (hcusp hm).symm))
      exact ⟨h23, by rw [hdet_eq, h23, hdet0 hm]⟩
    · have h12 := (hanti.lt_iff_gt hx_pos (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0)).symm
      rw [stuartLandauFreqTrace_neg_iff hmu, h12, hg_eq, stuartLandauFreqEllipseSigmaSq_apply]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Branch monotonicity of `stuartLandauFreqEllipseSigmaSq μ̃` on `(0, x₁]`, `[x₁, x₂]`, and
`[x₂, ∞)` when `3√3 / (2√2) < μ̃`. -/
theorem stuartLandauFreqGtTip_branch_mono {muTilde x₁ x₂ : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2)
    (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2) :
    StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioc 0 x₁) ∧
    StrictMonoOn (stuartLandauFreqEllipseSigmaSq muTilde) (Icc x₁ x₂) ∧
    StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ici x₂) ∧
    stuartLandauFreqEllipseSigmaSq muTilde x₁ < stuartLandauFreqEllipseSigmaSq muTilde x₂ ∧
    1 < stuartLandauFreqEllipseSigmaSq muTilde x₂ := by
  obtain ⟨hlt1, hgt12, hlt2⟩ :=
    stuartLandauFreqCritCubic_mul_sq_lt_outside_roots hgt hx₁ hx₂ hx₁_eq hx₂_eq
  have hanti1 : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioc 0 x₁) :=
    (g_antiOn_Icc le_rfl hlt1).mono fun _ hy ↦ ⟨⟨hy.1.le, hy.2⟩, hy.1⟩
  have hmono12 : StrictMonoOn (stuartLandauFreqEllipseSigmaSq muTilde) (Icc x₁ x₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₁ x₂)
      ((ellipseSigmaSq_contOn_Ioi muTilde).mono fun _ hy ↦ hx₁.1.trans_le hy.1) fun x hx ↦ ?_
    rw [interior_Icc] at hx; have hx0 : x ≠ 0 := (hx₁.1.trans hx.1).ne'
    rw [(hasDerivAt_stuartLandauFreqEllipseSigmaSq muTilde hx0).deriv]
    exact div_pos (sub_pos.mpr (hgt12 x hx)) (sq_pos_of_ne_zero hx0)
  have hx₂_pos : 0 < x₂ := hx₁.1.trans (hx₁.2.trans hx₂.1)
  have hanti2 : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ici x₂) :=
    fun a ha b _ hab ↦ (g_antiOn_Icc hx₂_pos.le (b := b) fun x hx ↦ hlt2 x hx.1)
      ⟨⟨ha, hab.le⟩, hx₂_pos.trans_le ha⟩
      ⟨⟨ha.trans hab.le, le_rfl⟩, hx₂_pos.trans_le (ha.trans hab.le)⟩ hab
  have hg12 := hmono12 ⟨le_rfl, (hx₁.2.trans hx₂.1).le⟩ ⟨(hx₁.2.trans hx₂.1).le, le_rfl⟩
    (hx₁.2.trans hx₂.1)
  have hg2_gt1 : 1 < stuartLandauFreqEllipseSigmaSq muTilde x₂ := by
    rw [show (1 : ℝ) = stuartLandauFreqEllipseSigmaSq muTilde 1 by
      rw [stuartLandauFreqEllipseSigmaSq_apply]; norm_num]
    exact hanti2 le_rfl hx₂.2.le hx₂.2
  exact ⟨hanti1, hmono12, hanti2, hg12, hg2_gt1⟩

/-- Branch monotonicity of `g(x) = 1/x - μ̃^2 (1 - x)^2` for `3√3 / (2√2) < μ̃`. -/
theorem stuartLandauFreqEllipseSigmaSq_branch_monotonicity {muTilde : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < 2 / 3 ∧ 2 / 3 < x₂ ∧ x₂ < 1 ∧
      stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2 ∧
      stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2 ∧
      StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioc 0 x₁) ∧
      StrictMonoOn (stuartLandauFreqEllipseSigmaSq muTilde) (Icc x₁ x₂) ∧
      StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ici x₂) ∧
      stuartLandauFreqEllipseSigmaSq muTilde x₁ < stuartLandauFreqEllipseSigmaSq muTilde x₂ ∧
      1 < stuartLandauFreqEllipseSigmaSq muTilde x₂ ∧
      (0 < stuartLandauFreqEllipseSigmaSq muTilde x₁ ↔ muTilde < 3 * Real.sqrt 3 / 2) ∧
      (stuartLandauFreqEllipseSigmaSq muTilde x₁ = 0 ↔ muTilde = 3 * Real.sqrt 3 / 2) ∧
      (stuartLandauFreqEllipseSigmaSq muTilde x₁ < 0 ↔ 3 * Real.sqrt 3 / 2 < muTilde) := by
  have hmu : 0 < muTilde := lt_trans (by positivity) hgt
  obtain ⟨x₁, x₂, hx₁0, hx₁23, hx₂23, hx₂1, hx₁_eq, hx₂_eq, _⟩ :=
    stuartLandauFreqCritCubic_two_roots_of_gt_critMu hgt
  obtain ⟨hanti1, hmono12, hanti2, hg12, hg2_gt1⟩ :=
    stuartLandauFreqGtTip_branch_mono hgt ⟨hx₁0, hx₁23⟩ ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq
  have hg1_eq : stuartLandauFreqEllipseSigmaSq muTilde x₁ = (3 * x₁ - 1) / (2 * x₁ ^ 2) := by
    have hm2 : muTilde ^ 2 = 1 / (2 * x₁ ^ 2 * (1 - x₁)) := by
      have hc : 2 * x₁ ^ 2 * (1 - x₁) = 1 / muTilde ^ 2 := by
        simpa [stuartLandauFreqCritCubic_def] using hx₁_eq
      rw [← one_div_one_div (muTilde ^ 2), ← hc]
    rw [stuartLandauFreqEllipseSigmaSq_apply, hm2]
    field_simp [hx₁0.ne', (by linarith [hx₁23] : 0 < 1 - x₁).ne']; ring
  have hcmp := (stuartLandauFreqCritCubic_root_one_comparisons hmu ⟨hx₁0, hx₁23⟩ hx₁_eq).1
  have hden : 0 < 2 * x₁ ^ 2 := by positivity
  refine ⟨x₁, x₂, hx₁0, hx₁23, hx₂23, hx₂1, hx₁_eq, hx₂_eq, hanti1, hmono12, hanti2, hg12,
    hg2_gt1, ?_, ?_, ?_⟩
  · rw [hg1_eq, div_pos_iff_of_pos_right hden, ← hcmp.2.2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hg1_eq, div_eq_zero_iff, or_iff_left hden.ne', ← hcmp.2.1]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [hg1_eq, div_neg_iff, ← hcmp.1]
    exact ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith,
      fun h ↦ Or.inr ⟨by linarith, hden⟩⟩

/-- Unique-root existence and non-existence along each of the three monotone branches `(0, x₁)`,
`(x₁, x₂)`, and `(x₂, ∞)` of `stuartLandauFreqEllipseSigmaSq μ̃`. -/
theorem stuartLandauFreqEllipseSigmaSq_unique_on_branches {muTilde x₁ x₂ : ℝ} (s : ℝ)
    (hmu : 0 < muTilde) (hx₁0 : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hanti1 : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioc 0 x₁))
    (hmono12 : StrictMonoOn (stuartLandauFreqEllipseSigmaSq muTilde) (Icc x₁ x₂))
    (hanti2 : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ici x₂)) :
    ((stuartLandauFreqEllipseSigmaSq muTilde x₁ < s →
        ∃! r₁ ∈ Ioo 0 x₁, stuartLandauFreqEllipseSigmaSq muTilde r₁ = s) ∧
      (s < stuartLandauFreqEllipseSigmaSq muTilde x₁ →
        ∀ r ∈ Ioc 0 x₁, stuartLandauFreqEllipseSigmaSq muTilde r ≠ s)) ∧
    ((stuartLandauFreqEllipseSigmaSq muTilde x₁ < s ∧
        s < stuartLandauFreqEllipseSigmaSq muTilde x₂ →
        ∃! r₂ ∈ Ioo x₁ x₂, stuartLandauFreqEllipseSigmaSq muTilde r₂ = s) ∧
      ((s ≤ stuartLandauFreqEllipseSigmaSq muTilde x₁ ∨
          stuartLandauFreqEllipseSigmaSq muTilde x₂ ≤ s) →
        ∀ r ∈ Ioo x₁ x₂, stuartLandauFreqEllipseSigmaSq muTilde r ≠ s)) ∧
    ((s < stuartLandauFreqEllipseSigmaSq muTilde x₂ →
        ∃! r₃ ∈ Ioi x₂, stuartLandauFreqEllipseSigmaSq muTilde r₃ = s) ∧
      (stuartLandauFreqEllipseSigmaSq muTilde x₂ < s →
        ∀ r ∈ Ici x₂, stuartLandauFreqEllipseSigmaSq muTilde r ≠ s)) := by
  have hcont : ∀ a b : ℝ, 0 < a →
      ContinuousOn (fun y ↦ stuartLandauFreqEllipseSigmaSq muTilde y - s) (Icc a b) := fun a b ha ↦
    ((ellipseSigmaSq_contOn_Ioi muTilde).mono fun _ (hy : _ ∈ Icc a b) ↦
      ha.trans_le hy.1).sub continuousOn_const
  refine ⟨⟨fun hlt ↦ ?_, fun hlt r hr heq ↦ ?_⟩, ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h r hr heq ↦ ?_⟩,
    ⟨fun hlt ↦ ?_, fun hlt r hr heq ↦ ?_⟩⟩
  · obtain ⟨a, ha, hga⟩ := exists_small_gt_sigmaSq (muTilde := muTilde) x₁ hx₁0 s
    obtain ⟨r₁, hr₁, hreq⟩ := exists_mem_Ioo_sign ha.2 (hcont a x₁ ha.1)
      (Or.inr ⟨sub_pos.mpr hga, sub_neg.mpr hlt⟩)
    exact ⟨r₁, ⟨⟨ha.1.trans hr₁.1, hr₁.2⟩, sub_eq_zero.mp hreq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦
      hanti1.injOn ⟨hy_mem.1, hy_mem.2.le⟩ ⟨ha.1.trans hr₁.1, hr₁.2.le⟩
        (hy_eq.trans (sub_eq_zero.mp hreq).symm)⟩
  · have := hanti1.antitoneOn hr ⟨hx₁0, le_rfl⟩ hr.2; linarith
  · obtain ⟨r₂, hr₂, hreq⟩ := exists_mem_Ioo_sign hx₁₂ (hcont x₁ x₂ hx₁0)
      (Or.inl ⟨sub_neg.mpr h1, sub_pos.mpr h2⟩)
    exact ⟨r₂, ⟨hr₂, sub_eq_zero.mp hreq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦
      hmono12.injOn (Ioo_subset_Icc_self hy_mem) (Ioo_subset_Icc_self hr₂)
        (hy_eq.trans (sub_eq_zero.mp hreq).symm)⟩
  · rcases h with hle | hle
    · have := hmono12 ⟨le_rfl, hx₁₂.le⟩ (Ioo_subset_Icc_self hr) hr.1; linarith
    · have := hmono12 (Ioo_subset_Icc_self hr) ⟨hx₁₂.le, le_rfl⟩ hr.2; linarith
  · obtain ⟨b, hb, hgb⟩ := exists_large_lt_sigmaSq hmu x₂ s
    obtain ⟨r₃, hr₃, hreq⟩ := exists_mem_Ioo_sign (lt_of_le_of_lt (le_max_right 1 x₂) hb)
      (hcont x₂ b (hx₁0.trans hx₁₂)) (Or.inr ⟨sub_pos.mpr hlt, sub_neg.mpr hgb⟩)
    exact ⟨r₃, ⟨hr₃.1, sub_eq_zero.mp hreq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦
      hanti2.injOn hy_mem.le hr₃.1.le (hy_eq.trans (sub_eq_zero.mp hreq).symm)⟩
  · have := hanti2.antitoneOn le_rfl hr hr; linarith

private lemma eq_partition_of_gt_tip {muTilde sigmaTilde x₁ x₂ : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2)
    (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2)
    (h1 : stuartLandauFreqEllipseSigmaSq muTilde x₁ < sigmaTilde ^ 2)
    (h2 : sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂) :
    ∃ p₁ p₂ p₃ : ℝ × ℝ, p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
      (∀ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ↔
        p = p₁ ∨ p = p₂ ∨ p = p₃) ∧
      p₁.1 ^ 2 + p₁.2 ^ 2 < x₁ ∧ x₁ < p₂.1 ^ 2 + p₂.2 ^ 2 ∧
      p₂.1 ^ 2 + p₂.2 ^ 2 < x₂ ∧ x₂ < p₃.1 ^ 2 + p₃.2 ^ 2 := by
  have hmu : 0 < muTilde := lt_trans (by positivity) hgt
  obtain ⟨hanti1, hmono12, hanti2, _⟩ :=
    stuartLandauFreqGtTip_branch_mono hgt hx₁ hx₂ hx₁_eq hx₂_eq
  have hbr := stuartLandauFreqEllipseSigmaSq_unique_on_branches (sigmaTilde ^ 2) hmu hx₁.1
    (hx₁.2.trans hx₂.1) hanti1 hmono12 hanti2
  obtain ⟨r₁, hr₁, hr₁_u⟩ := hbr.1.1 h1
  obtain ⟨r₂, hr₂, hr₂_u⟩ := hbr.2.1.1 ⟨h1, h2⟩
  obtain ⟨r₃, hr₃, hr₃_u⟩ := hbr.2.2.1 h2
  obtain ⟨hp₁, hn₁⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
    ((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hr₁.1.1).mpr hr₁.2)
  obtain ⟨hp₂, hn₂⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
    ((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2)
      (hx₁.1.trans hr₂.1.1)).mpr hr₂.2)
  obtain ⟨hp₃, hn₃⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
    ((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2)
      ((hx₁.1.trans (hx₁.2.trans hx₂.1)).trans hr₃.1)).mpr hr₃.2)
  have hne : ∀ a b : ℝ, a < b → ∀ pa pb : ℝ × ℝ,
      pa.1 ^ 2 + pa.2 ^ 2 = a → pb.1 ^ 2 + pb.2 ^ 2 = b → pa ≠ pb :=
    fun _ _ hab _ pb ha hb h ↦ by subst h; linarith
  refine ⟨_, _, _, hne r₁ r₂ (hr₁.1.2.trans hr₂.1.1) _ _ hn₁ hn₂,
    hne r₂ r₃ (hr₂.1.2.trans hr₃.1) _ _ hn₂ hn₃,
    hne r₁ r₃ (hr₁.1.2.trans (hx₁.2.trans (hx₂.1.trans hr₃.1))) _ _ hn₁ hn₃,
    fun p ↦ ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hp₁) (fun h ↦ h.elim (fun e ↦ e ▸ hp₂)
      (fun e ↦ e ▸ hp₃))⟩, by rw [hn₁, hn₂, hn₃]; exact ⟨hr₁.1.2, hr₂.1.1, hr₂.1.2, hr₃.1⟩⟩
  obtain ⟨hr, hparam⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp hp
  set r := p.1 ^ 2 + p.2 ^ 2
  have hgr :=
    (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) (witchRoot_pos hr)).mp hr
  rcases lt_trichotomy r x₁ with hlt | rfl | hgt1
  · left; rw [hparam, hr₁_u r ⟨⟨witchRoot_pos hr, hlt⟩, hgr⟩]
  · linarith
  · rcases lt_trichotomy r x₂ with hlt2 | rfl | hgt2
    · right; left; rw [hparam, hr₂_u r ⟨⟨hgt1, hlt2⟩, hgr⟩]
    · linarith
    · right; right; rw [hparam, hr₃_u r ⟨hgt2, hgr⟩]

/-- Exact three-root characterization for `3√3 / (2√2) < μ̃`: `x * (μ̃^2 (1-x)^2 + σ̃^2) = 1` has 3
distinct real roots iff `g(x₁) < σ̃^2 < g(x₂)`. -/
theorem stuartLandauFreq_three_roots_iff_of_gt_critMu {muTilde sigmaTilde : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2)
    (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2) :
    (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
        r₁ * (muTilde ^ 2 * (1 - r₁) ^ 2 + sigmaTilde ^ 2) = 1 ∧
        r₂ * (muTilde ^ 2 * (1 - r₂) ^ 2 + sigmaTilde ^ 2) = 1 ∧
        r₃ * (muTilde ^ 2 * (1 - r₃) ^ 2 + sigmaTilde ^ 2) = 1) ↔
      (stuartLandauFreqEllipseSigmaSq muTilde x₁ < sigmaTilde ^ 2 ∧
        sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂) := by
  obtain ⟨hanti1, hmono12, hanti2, _⟩ :=
    stuartLandauFreqGtTip_branch_mono hgt hx₁ hx₂ hx₁_eq hx₂_eq
  constructor
  · rintro ⟨r₁, r₂, r₃, h12, h23, hr₁, hr₂, hr₃⟩
    have hg₁ := (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2)
      (witchRoot_pos hr₁)).mp hr₁
    have hg₂ := (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2)
      (witchRoot_pos hr₂)).mp hr₂
    have hg₃ := (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2)
      (witchRoot_pos hr₃)).mp hr₃
    have hr₂_gt : x₁ < r₂ := by
      by_contra hnot
      exact h12.ne (hanti1.injOn ⟨witchRoot_pos hr₁, h12.le.trans (not_lt.mp hnot)⟩
        ⟨witchRoot_pos hr₂, not_lt.mp hnot⟩ (hg₁.trans hg₂.symm))
    have hr₂_lt : r₂ < x₂ := by
      by_contra hnot
      exact h23.ne (hanti2.injOn (not_lt.mp hnot) ((not_lt.mp hnot).trans h23.le)
        (hg₂.trans hg₃.symm))
    rw [← hg₂]
    exact ⟨hmono12 ⟨le_rfl, (hx₁.2.trans hx₂.1).le⟩ ⟨hr₂_gt.le, hr₂_lt.le⟩ hr₂_gt,
      hmono12 ⟨hr₂_gt.le, hr₂_lt.le⟩ ⟨(hx₁.2.trans hx₂.1).le, le_rfl⟩ hr₂_lt⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨p₁, p₂, p₃, _, _, _, hall, h1p, h2a, h2b, h3p⟩ :=
      eq_partition_of_gt_tip hgt hx₁ hx₂ hx₁_eq hx₂_eq h1 h2
    exact ⟨_, _, _, h1p.trans h2a, h2b.trans h3p,
      ((stuartLandauFreqPlanarField_eq_zero_iff _ _ _).mp ((hall p₁).mpr (Or.inl rfl))).1,
      ((stuartLandauFreqPlanarField_eq_zero_iff _ _ _).mp
        ((hall p₂).mpr (Or.inr (Or.inl rfl)))).1,
      ((stuartLandauFreqPlanarField_eq_zero_iff _ _ _).mp
        ((hall p₃).mpr (Or.inr (Or.inr rfl)))).1⟩

end EllipseFoldAndMonotonicity

/-! ### 2. Proposition 1(3)--(4), Four Subregions, and `Prop 1(4)` Erratum -/

section PhaseDiagramAndErratum

/-- Open phase-locked stability region (`0 < μ̃`) where an asymptotically stable equilibrium exists
away from the cusp `(±3/(2√2), 3√3/(2√2))`. -/
@[expose] def stuartLandauFreqStableRegion (muTilde sigmaTilde : ℝ) : Prop :=
  0 < muTilde ∧
    ((muTilde ≤ 4 * Real.sqrt 2 / 3 ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ∨
      (4 * Real.sqrt 2 / 3 < muTilde ∧ ∃ x₂ ∈ Ioo (3 / 4 : ℝ) 1,
        stuartLandauFreqCritMu x₂ = muTilde ∧ |sigmaTilde| < stuartLandauFreqCritSigma x₂))

theorem stuartLandauFreqStableRegion_def :
    stuartLandauFreqStableRegion = fun muTilde sigmaTilde : ℝ ↦
      0 < muTilde ∧
        ((muTilde ≤ 4 * Real.sqrt 2 / 3 ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ∨
          (4 * Real.sqrt 2 / 3 < muTilde ∧ ∃ x₂ ∈ Ioo (3 / 4 : ℝ) 1,
            stuartLandauFreqCritMu x₂ = muTilde ∧
              |sigmaTilde| < stuartLandauFreqCritSigma x₂)) := rfl

@[simp, grind =]
theorem stuartLandauFreqStableRegion_iff (muTilde sigmaTilde : ℝ) :
    stuartLandauFreqStableRegion muTilde sigmaTilde ↔
      0 < muTilde ∧
        ((muTilde ≤ 4 * Real.sqrt 2 / 3 ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ∨
          (4 * Real.sqrt 2 / 3 < muTilde ∧ ∃ x₂ ∈ Ioo (3 / 4 : ℝ) 1,
            stuartLandauFreqCritMu x₂ = muTilde ∧
              |sigmaTilde| < stuartLandauFreqCritSigma x₂)) := Iff.rfl

/-- For `0 < μ̃` and `x ∈ (0, 1)`, `stuartLandauFreqCritMu x = μ̃` iff
`stuartLandauFreqCritCubic x = 1 / μ̃ ^ 2`. -/
theorem stuartLandauFreqCritMu_eq_iff_critCubic {muTilde x : ℝ} (hmu : 0 < muTilde) (hx0 : 0 < x)
    (hx1 : x < 1) :
    stuartLandauFreqCritMu x = muTilde ↔ stuartLandauFreqCritCubic x = 1 / muTilde ^ 2 := by
  rw [stuartLandauFreqCritMu_def, stuartLandauFreqCritCubic_def]
  have hden : 0 < x * Real.sqrt (2 * (1 - x)) := mul_pos hx0 (Real.sqrt_pos.mpr (by linarith))
  have hsq_pos : 0 < 2 * x ^ 2 * (1 - x) := mul_pos (by positivity) (sub_pos.mpr hx1)
  constructor <;> intro h
  · have hsq := congrArg (· ^ 2) h
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith),
      show x ^ 2 * (2 * (1 - x)) = 2 * x ^ 2 * (1 - x) by ring, div_eq_iff hsq_pos.ne'] at hsq
    exact eq_div_of_mul_eq (sq_pos_of_pos hmu).ne' (by linarith)
  · exact (sq_eq_sq₀ (one_div_pos.mpr hden).le hmu.le).mp <| by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith),
        show x ^ 2 * (2 * (1 - x)) = 2 * x ^ 2 * (1 - x) by ring, h, one_div_one_div]

/-- On the fold curve (`x ∈ (1/3, 1)`, `stuartLandauFreqCritMu x = μ̃`),
`stuartLandauFreqCritSigma x ^ 2 = stuartLandauFreqEllipseSigmaSq μ̃ x`. -/
theorem stuartLandauFreqCritSigma_sq_eq_ellipseSigmaSq {muTilde x : ℝ}
    (hx : x ∈ Ioo (1 / 3 : ℝ) 1) (hmu : stuartLandauFreqCritMu x = muTilde) :
    (stuartLandauFreqCritSigma x) ^ 2 = stuartLandauFreqEllipseSigmaSq muTilde x := by
  have hx0 : 0 < x := lt_trans (by norm_num) hx.1
  have hmu_pos : 0 < muTilde := by
    rw [← hmu, stuartLandauFreqCritMu_def]
    exact one_div_pos.mpr (mul_pos hx0 (Real.sqrt_pos.mpr (by linarith [hx.2])))
  have hc := (stuartLandauFreqCritMu_eq_iff_critCubic hmu_pos hx0 hx.2).mp hmu
  rw [stuartLandauFreqCritSigma_def, Real.sq_sqrt (div_nonneg (by linarith [hx.1]) (by positivity)),
    stuartLandauFreqEllipseSigmaSq_apply]
  have hm2 : muTilde ^ 2 = 1 / (2 * x ^ 2 * (1 - x)) := by
    rw [stuartLandauFreqCritCubic_def] at hc; rw [← one_div_one_div (muTilde ^ 2), ← hc]
  rw [hm2]; field_simp [hx0.ne', (sub_pos.mpr hx.2).ne']; ring

/-- Comparison between `stuartLandauFreqEllipseSigmaSq μ̃ x₂` and the trace-zero ellipse value
`2 - μ̃ ^ 2 / 4` relative to `x₂ = 3 / 4` for `x₂ ∈ (2/3, 1)`. -/
theorem stuartLandauFreqEllipseSigmaSq_x₂_vs_half {muTilde x₂ : ℝ} (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hmu : stuartLandauFreqCritMu x₂ = muTilde) :
    (stuartLandauFreqEllipseSigmaSq muTilde x₂ < 2 - muTilde ^ 2 / 4 ↔ x₂ < 3 / 4) ∧
      (stuartLandauFreqEllipseSigmaSq muTilde x₂ = 2 - muTilde ^ 2 / 4 ↔ x₂ = 3 / 4) ∧
      (2 - muTilde ^ 2 / 4 < stuartLandauFreqEllipseSigmaSq muTilde x₂ ↔ 3 / 4 < x₂) := by
  have hd := stuartLandauFreqCritCurve_ellipse_diff_eq ⟨by linarith [hx₂.1], hx₂.2⟩
  rw [hmu, stuartLandauFreqCritSigma_sq_eq_ellipseSigmaSq ⟨by linarith [hx₂.1], hx₂.2⟩ hmu]
    at hd
  have hx₂0 : 0 < x₂ := by linarith [hx₂.1]
  have h1x : 0 < 1 - x₂ := by linarith [hx₂.2]
  have h2x : 0 < (2 * x₂ - 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hx₂.1])
  set c : ℝ := 2 * (2 * x₂ - 1) ^ 2 / (16 * x₂ ^ 2 * (1 - x₂))
  have hc : 0 < c := by positivity
  have hdiff : stuartLandauFreqEllipseSigmaSq muTilde x₂ - (2 - muTilde ^ 2 / 4) =
      c * (4 * x₂ - 3) := by
    have : c * (4 * x₂ - 3) =
        2 * ((2 * x₂ - 1) ^ 2 * (4 * x₂ - 3) / (16 * x₂ ^ 2 * (1 - x₂))) := by dsimp [c]; ring
    rw [this]; linarith
  refine ⟨⟨fun h ↦ by rw [← sub_neg, hdiff] at h; by_contra hle; nlinarith [not_lt.mp hle],
      fun h ↦ by rw [← sub_neg, hdiff]; nlinarith⟩,
    ⟨fun h ↦ by rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hc.ne'] at h; linarith,
      fun h ↦ by subst h; rw [← sub_eq_zero, hdiff]; ring⟩,
    ⟨fun h ↦ by rw [← sub_pos, hdiff] at h; by_contra hle; nlinarith [not_lt.mp hle],
      fun h ↦ by rw [← sub_pos, hdiff]; nlinarith⟩⟩

/-- When `0 < μ̃ ≤ 4√2 / 3` and `x₂ ∈ (2/3, 1)` satisfies `stuartLandauFreqCritCubic x₂ = 1 / μ̃^2`,
`stuartLandauFreqEllipseSigmaSq μ̃ x₂ ≤ 2 - μ̃ ^ 2 / 4`. -/
theorem stuartLandauFreqEllipseSigmaSq_x₂_le_half_of_le_four {muTilde x₂ : ℝ} (hmu : 0 < muTilde)
    (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1) (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2)
    (hle4 : muTilde ≤ 4 * Real.sqrt 2 / 3) :
    stuartLandauFreqEllipseSigmaSq muTilde x₂ ≤ 2 - muTilde ^ 2 / 4 := by
  have hcmp2 := stuartLandauFreqCritCubic_root_two_comparisons hmu hx₂ hx₂_eq
  have hgx₂ := stuartLandauFreqEllipseSigmaSq_x₂_vs_half hx₂
    ((stuartLandauFreqCritMu_eq_iff_critCubic hmu (by linarith [hx₂.1]) hx₂.2).mpr hx₂_eq)
  have hx₂_le : x₂ ≤ 3 / 4 :=
    hle4.eq_or_lt.elim (fun h ↦ (hcmp2.2.1.mpr h).le) (fun h ↦ (hcmp2.2.2.mpr h).le)
  exact hx₂_le.eq_or_lt.elim (fun h ↦ (hgx₂.2.1.mpr h).le) (fun h ↦ (hgx₂.1.mpr h).le)

/-- When `3√3 / (2√2) < μ̃` and `σ̃ ^ 2 < stuartLandauFreqEllipseSigmaSq μ̃ x₂`, there exists a
locally asymptotically stable equilibrium `p` with `x₂ < p.1 ^ 2 + p.2 ^ 2`, `det J > 0`, and
`tr J < 0`. -/
theorem stuartLandauFreqLargeBranch_las_of_lt_g_x2 {muTilde sigmaTilde x₁ x₂ : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2)
    (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2)
    (hlt2 : sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂) :
    ∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
      x₂ < p.1 ^ 2 + p.2 ^ 2 ∧
      0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det ∧
      (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 ∧
      IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p := by
  have hmu : 0 < muTilde := lt_trans (by positivity) hgt
  obtain ⟨hanti1, hmono12, hanti2, _⟩ :=
    stuartLandauFreqGtTip_branch_mono hgt hx₁ hx₂ hx₁_eq hx₂_eq
  have hbr := stuartLandauFreqEllipseSigmaSq_unique_on_branches (sigmaTilde ^ 2) hmu hx₁.1
    (hx₁.2.trans hx₂.1) hanti1 hmono12 hanti2
  have hlt1 := stuartLandauFreqCritCubic_mul_sq_lt_outside_roots hgt hx₁ hx₂ hx₁_eq hx₂_eq
  obtain ⟨r₃, hr₃, _⟩ := hbr.2.2.1 hlt2
  have hr₃_pos : 0 < r₃ := lt_trans (by linarith [hx₂.1]) hr₃.1
  let p := stuartLandauFreqEqParam muTilde sigmaTilde r₃
  obtain ⟨hp_eq, hp_norm⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
    ((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hr₃_pos).mpr hr₃.2)
  have hdet : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det := by
    rw [(stuartLandauFreqJacobian_det_on_eq_critCubic hp_eq).2, hp_norm]
    exact div_pos (sub_pos.mpr (hlt1.2.2 r₃ hr₃.1)) hr₃_pos
  have htr : (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 := by
    rw [stuartLandauFreqTrace_neg_iff hmu, hp_norm]; linarith [hx₂.1, mem_Ioi.mp hr₃.1]
  exact ⟨p, hp_eq, by rw [hp_norm]; exact hr₃.1, hdet, htr,
    isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg hp_eq hdet htr⟩

private lemma branch1_prop_of_lt_x1 {muTilde sigmaTilde x₁ : ℝ} (hmu : 0 < muTilde)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2)
    (hanti1 : StrictAntiOn (stuartLandauFreqEllipseSigmaSq muTilde) (Ioc 0 x₁)) {p : ℝ × ℝ}
    (hp : stuartLandauFreqPlanarField muTilde sigmaTilde p = 0)
    (hr_lt : p.1 ^ 2 + p.2 ^ 2 < x₁)
    (hdet : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det) :
    (((1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ↔
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0) ∧
      (1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1 → muTilde < 2) ∧
      ((|sigmaTilde| ≤ 1 ∨ 1 < muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2) →
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace ∧
        ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p) ∧
      (1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 = 1 →
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace = 0)) := by
  have hroot := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp hp
  have hr_pos := witchRoot_pos hroot.1
  have hg₁ := (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hr_pos).mp hroot.1
  have hcmp1 := (stuartLandauFreqCritCubic_root_one_comparisons hmu hx₁ hx₁_eq).2
  have hlt2_of : 1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 ≤ 1 → muTilde < 2 := by
    rintro ⟨hs1, hlt⟩
    have : 1 < sigmaTilde ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg sigmaTilde]
    nlinarith [sq_nonneg muTilde]
  have htr_iff : (1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ↔
      (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0 := by
    rw [stuartLandauFreqTrace_neg_iff hmu]; constructor
    · rintro ⟨hs1, hell⟩
      have h12 := hcmp1.2.2.mpr (hlt2_of ⟨hs1, hell.le⟩)
      have hg_lt : stuartLandauFreqEllipseSigmaSq muTilde (p.1 ^ 2 + p.2 ^ 2) <
          stuartLandauFreqEllipseSigmaSq muTilde (1 / 2) := by
        rw [hg₁, stuartLandauFreqEllipseSigmaSq_apply]; linarith
      exact (hanti1.lt_iff_gt ⟨hr_pos, hr_lt.le⟩ ⟨by norm_num, h12.le⟩).mp hg_lt
    · intro hr_gt
      have hg_lt := hanti1 ⟨by norm_num, (hr_gt.trans hr_lt).le⟩ ⟨hr_pos, hr_lt.le⟩ hr_gt
      rw [hg₁, stuartLandauFreqEllipseSigmaSq_apply] at hg_lt
      refine ⟨?_, by linarith⟩
      by_contra hle1
      have hneg := stuartLandauFreq_det_neg_of_abs_le_one_of_Ioo_half_one (not_lt.mp hle1)
        ⟨hr_gt, hr_lt.trans (hx₁.2.trans (by norm_num))⟩ hroot.1
      rw [stuartLandauFreqJacobian_det_on_eq hp] at hdet
      linarith [div_neg_of_neg_of_pos hneg hr_pos]
  refine ⟨htr_iff, fun h ↦ hlt2_of ⟨h.1, h.2.le⟩, fun hcase ↦ ?_, fun ⟨hs1, hell⟩ ↦ ?_⟩
  · have hr_le : p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 2 := by
      by_contra hlt
      have hpink := htr_iff.mpr ((stuartLandauFreqTrace_neg_iff hmu sigmaTilde p).mpr
        (not_le.mp hlt))
      rcases hcase with h1 | h2 <;> linarith [hpink.1, hpink.2]
    have hr_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 1 / 2 := fun heq ↦ by
      have hell : muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 = 1 := by
        rw [← hg₁, heq, stuartLandauFreqEllipseSigmaSq_apply]; ring
      rcases hcase with h1 | h2
      · have hs2 : sigmaTilde ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr h1
        have hmu_ge : 2 ≤ muTilde := by nlinarith [sq_nonneg muTilde]
        have hx₁_le : x₁ ≤ 1 / 2 :=
          hmu_ge.eq_or_lt.elim (fun h ↦ (hcmp1.2.1.mpr h.symm).le) (fun h ↦ (hcmp1.1.mpr h).le)
        linarith
      · linarith
    have htr_pos : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace := by
      rw [stuartLandauFreqJacobian_trace]
      exact mul_pos (by linarith) (by linarith [lt_of_le_of_ne hr_le hr_ne])
    exact ⟨htr_pos, not_isLyapunovStable_stuartLandauFreq_of_source hp htr_pos hdet⟩
  · have h12 := hcmp1.2.2.mpr (hlt2_of ⟨hs1, hell.le⟩)
    have hr_eq : p.1 ^ 2 + p.2 ^ 2 = 1 / 2 := hanti1.injOn ⟨hr_pos, hr_lt.le⟩ ⟨by norm_num, h12.le⟩
      (by rw [hg₁, stuartLandauFreqEllipseSigmaSq_apply]; linarith)
    rw [stuartLandauFreqJacobian_trace, hr_eq]; ring

private lemma eq_det_pos_trace_neg_iff_of_gt_tip {muTilde sigmaTilde : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde) :
    (∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0) ↔
      ((muTilde ≤ 4 * Real.sqrt 2 / 3 ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ∨
        (4 * Real.sqrt 2 / 3 < muTilde ∧
          ∃ x₂ ∈ Ioo (3 / 4 : ℝ) 1, stuartLandauFreqCritMu x₂ = muTilde ∧
            |sigmaTilde| < stuartLandauFreqCritSigma x₂)) := by
  have hmu : 0 < muTilde := lt_trans (by positivity) hgt
  obtain ⟨x₁, x₂, hx₁0, hx₁23, hx₂23, hx₂1, hx₁_eq, hx₂_eq, _⟩ :=
    stuartLandauFreqCritCubic_two_roots_of_gt_critMu hgt
  obtain ⟨hanti1, hmono12, hanti2, hg12, _⟩ :=
    stuartLandauFreqGtTip_branch_mono hgt ⟨hx₁0, hx₁23⟩ ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq
  have hmu_x₂ := (stuartLandauFreqCritMu_eq_iff_critCubic hmu (by linarith) hx₂1).mpr hx₂_eq
  have hg2_sig := stuartLandauFreqCritSigma_sq_eq_ellipseSigmaSq ⟨by linarith, hx₂1⟩ hmu_x₂
  have hsig_pos : 0 < stuartLandauFreqCritSigma x₂ := by
    rw [stuartLandauFreqCritSigma_def]
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
  have hcmp2 := stuartLandauFreqCritCubic_root_two_comparisons hmu ⟨hx₂23, hx₂1⟩ hx₂_eq
  have hcmp1 := (stuartLandauFreqCritCubic_root_one_comparisons hmu ⟨hx₁0, hx₁23⟩ hx₁_eq).2
  have hlt1 := stuartLandauFreqCritCubic_mul_sq_lt_outside_roots hgt ⟨hx₁0, hx₁23⟩
    ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq
  have hbr := stuartLandauFreqEllipseSigmaSq_unique_on_branches (sigmaTilde ^ 2) hmu hx₁0
    (hx₁23.trans hx₂23) hanti1 hmono12 hanti2
  have hgx₂_cmp := stuartLandauFreqEllipseSigmaSq_x₂_vs_half ⟨hx₂23, hx₂1⟩ hmu_x₂
  constructor
  · rintro ⟨p, hp_eq, hdet, htr⟩
    obtain ⟨hx_root, _⟩ := (stuartLandauFreqPlanarField_eq_zero_iff muTilde sigmaTilde p).mp hp_eq
    set x := p.1 ^ 2 + p.2 ^ 2
    have hx_pos := witchRoot_pos hx_root
    have hc_lt : stuartLandauFreqCritCubic x * muTilde ^ 2 < 1 := by
      rw [(stuartLandauFreqJacobian_det_on_eq_critCubic hp_eq).2,
        div_pos_iff_of_pos_right hx_pos, sub_pos] at hdet
      exact hdet
    have hg_eq :=
      (stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hx_pos).mp hx_root
    have hsplit : x < x₁ ∨ x₂ < x := by
      rcases lt_trichotomy x x₁ with h | rfl | h
      · exact Or.inl h
      · rw [hx₁_eq, one_div_mul_cancel (sq_pos_of_pos hmu).ne'] at hc_lt
        exact absurd hc_lt (by norm_num)
      · rcases lt_trichotomy x x₂ with h2 | rfl | h2
        · linarith [hlt1.2.1 x ⟨h, h2⟩]
        · rw [hx₂_eq, one_div_mul_cancel (sq_pos_of_pos hmu).ne'] at hc_lt
          exact absurd hc_lt (by norm_num)
        · exact Or.inr h2
    have hsig_lt : sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂ ∨
        (muTilde < 2 ∧ sigmaTilde ^ 2 < 2 - muTilde ^ 2 / 4) := by
      rcases hsplit with hx_lt1 | hx_gt2
      · have hb1 := branch1_prop_of_lt_x1 hmu ⟨hx₁0, hx₁23⟩ hx₁_eq hanti1 hp_eq hx_lt1 hdet
        exact Or.inr ⟨hb1.2.1 (hb1.1.mpr htr), by linarith [(hb1.1.mpr htr).2]⟩
      · left; rw [← hg_eq]; exact hanti2 le_rfl hx_gt2.le hx_gt2
    rcases le_or_gt muTilde (4 * Real.sqrt 2 / 3) with hle4 | hgt4
    · have hle_half := stuartLandauFreqEllipseSigmaSq_x₂_le_half_of_le_four
        hmu ⟨hx₂23, hx₂1⟩ hx₂_eq hle4
      left; exact ⟨hle4, hsig_lt.elim (fun h ↦ by linarith) (fun ⟨_, h⟩ ↦ by linarith)⟩
    · right; refine ⟨hgt4, x₂, ⟨hcmp2.1.mpr hgt4, hx₂1⟩, hmu_x₂, ?_⟩
      have hlt_sq : sigmaTilde ^ 2 < (stuartLandauFreqCritSigma x₂) ^ 2 := by
        rw [hg2_sig]
        exact hsig_lt.elim id (fun ⟨_, h⟩ ↦ h.trans (hgx₂_cmp.2.2.mpr (hcmp2.1.mpr hgt4)))
      rw [← sq_abs] at hlt_sq; exact (sq_lt_sq₀ (abs_nonneg _) hsig_pos.le).mp hlt_sq
  · rintro (⟨hle4, hell⟩ | ⟨hgt4, y₂, hy₂, hy₂_mu, hsig_lt⟩)
    · rcases lt_or_ge (sigmaTilde ^ 2) (stuartLandauFreqEllipseSigmaSq muTilde x₂) with hlt2 | hge2
      · obtain ⟨p, hp, _, hdet, htr, _⟩ := stuartLandauFreqLargeBranch_las_of_lt_g_x2
          hgt ⟨hx₁0, hx₁23⟩ ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq hlt2
        exact ⟨p, hp, hdet, htr⟩
      · have h12 := hcmp1.2.2.mpr (hle4.trans_lt four_sqrt_two_div_three_lt_two)
        obtain ⟨r₁, hr₁, _⟩ := hbr.1.1 (hg12.trans_le hge2)
        have hg_half : stuartLandauFreqEllipseSigmaSq muTilde r₁ <
            stuartLandauFreqEllipseSigmaSq muTilde (1 / 2) := by
          rw [hr₁.2, stuartLandauFreqEllipseSigmaSq_apply]; linarith
        have hr₁_gt :=
          (hanti1.lt_iff_gt (Ioo_subset_Ioc_self hr₁.1) ⟨by norm_num, h12.le⟩).mp hg_half
        obtain ⟨hp_eq, hp_norm⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
          ((stuartLandauFreqEllipseSigmaSq_eq_iff muTilde (sigmaTilde ^ 2) hr₁.1.1).mpr hr₁.2)
        refine ⟨_, hp_eq, ?_, ?_⟩
        · rw [(stuartLandauFreqJacobian_det_on_eq_critCubic hp_eq).2, hp_norm]
          exact div_pos (sub_pos.mpr (hlt1.1 r₁ hr₁.1)) hr₁.1.1
        · rw [stuartLandauFreqTrace_neg_iff hmu, hp_norm]; exact hr₁_gt
    · have hy₂_eq : y₂ = x₂ := stuartLandauFreqCritMu_strictMonoOn.injOn
        ⟨by linarith [hy₂.1], hy₂.2⟩ ⟨hx₂23.le, hx₂1⟩ (hy₂_mu.trans hmu_x₂.symm)
      have hlt2 : sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂ := by
        rw [← hg2_sig, ← sq_abs sigmaTilde]
        exact (sq_lt_sq₀ (abs_nonneg _) hsig_pos.le).mpr (hy₂_eq ▸ hsig_lt)
      obtain ⟨p, hp, _, hdet, htr, _⟩ := stuartLandauFreqLargeBranch_las_of_lt_g_x2
        hgt ⟨hx₁0, hx₁23⟩ ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq hlt2
      exact ⟨p, hp, hdet, htr⟩

private lemma stableRegion_realizes_amp_sq {x : ℝ} (hx : 1 / 2 < x) :
    ∃ mu σ : ℝ, stuartLandauFreqStableRegion mu σ ∧
      ¬(mu = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧ |σ| = 3 / (2 * Real.sqrt 2)) ∧
      ∃ p : ℝ × ℝ, stuartLandauFreqPlanarField mu σ p = 0 ∧ p.1 ^ 2 + p.2 ^ 2 = x ∧
        IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField mu σ) p := by
  have hx0 : 0 < x := by linarith
  have h1x : 1 / (2 * x) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let m : ℝ := min 1 (min (1 / (2 * x * (1 - x) ^ 2 + 1)) (4 * (1 - 1 / (2 * x))))
  have hm_pos : 0 < m := lt_min one_pos (lt_min (by positivity) (by linarith))
  let mu : ℝ := Real.sqrt m
  have hmu_pos : 0 < mu := Real.sqrt_pos.mpr hm_pos
  have hm2 : mu ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hmu_le1 : mu ≤ 1 := (sq_le_sq₀ hmu_pos.le zero_le_one).mp <| by
    rw [hm2, one_pow]; exact min_le_left _ _
  have htip1 : (1 : ℝ) < 3 * Real.sqrt 3 / (2 * Real.sqrt 2) :=
    (sq_lt_sq₀ zero_le_one (by positivity)).mp (by rw [one_pow, sq_tip_mu]; norm_num)
  have hle_tip : mu ≤ 3 * Real.sqrt 3 / (2 * Real.sqrt 2) := hmu_le1.trans htip1.le
  have hs_pos : 0 < 1 / x - mu ^ 2 * (1 - x) ^ 2 := by
    have hm_a2 : mu ^ 2 ≤ 1 / (2 * x * (1 - x) ^ 2 + 1) :=
      hm2.symm ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hmul : mu ^ 2 * (x * (1 - x) ^ 2) ≤ (x * (1 - x) ^ 2) / (2 * x * (1 - x) ^ 2 + 1) :=
      calc mu ^ 2 * (x * (1 - x) ^ 2)
          ≤ (1 / (2 * x * (1 - x) ^ 2 + 1)) * (x * (1 - x) ^ 2) :=
            mul_le_mul_of_nonneg_right hm_a2 (by positivity)
        _ = (x * (1 - x) ^ 2) / (2 * x * (1 - x) ^ 2 + 1) := by ring
    have hlt1 : (x * (1 - x) ^ 2) / (2 * x * (1 - x) ^ 2 + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [show 0 ≤ x * (1 - x) ^ 2 by positivity])
    exact sub_pos.mpr ((lt_div_iff₀ hx0).mpr (by linarith))
  let σ : ℝ := Real.sqrt (1 / x - mu ^ 2 * (1 - x) ^ 2)
  have hσ2 : σ ^ 2 = 1 / x - mu ^ 2 * (1 - x) ^ 2 := Real.sq_sqrt hs_pos.le
  have hell_lt : mu ^ 2 / 8 + σ ^ 2 / 2 < 1 := by
    have h4x : 1 / (4 * x) < 1 / 2 := (div_lt_div_iff₀ (by linarith) two_pos).mpr (by linarith)
    have hm_a3 : mu ^ 2 ≤ 4 * (1 - 1 / (2 * x)) :=
      hm2.symm ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hσ_le : σ ^ 2 ≤ 1 / x := by linarith [mul_nonneg (sq_nonneg mu) (sq_nonneg (1 - x))]
    linarith [show 4 * (1 - 1 / (2 * x)) / 8 + (1 / x) / 2 = 1 / 2 + 1 / (4 * x) by ring]
  obtain ⟨hp_eq, hp_norm⟩ := stuartLandauFreqEqParam_is_eq_of_ellipse
    ((stuartLandauFreqEllipseSigmaSq_eq_iff mu (σ ^ 2) hx0).mpr
      (by rw [stuartLandauFreqEllipseSigmaSq_apply, hσ2]))
  obtain ⟨_, _, hprop⟩ := stuartLandauFreq_unique_eq_of_le_critMu hmu_pos hle_tip σ
  exact ⟨mu, σ, ⟨hmu_pos, Or.inl ⟨hle_tip.trans tip_lt_four_sqrt_two_div_three.le, hell_lt⟩⟩,
    fun ⟨hm, _⟩ ↦ by linarith, _, hp_eq, hp_norm,
    isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg hp_eq
      ((hprop _ hp_eq).1.mpr (fun ⟨hm, _⟩ ↦ by linarith)) ((hprop _ hp_eq).2.2.mpr hell_lt)⟩

/-- **Proposition 1(3)**: exact characterization of the open phase-locked region (`det J > 0`,
`tr J < 0`, local asymptotic stability, `|v|^2 > 1/2`), boundary curves, and amplitude range
`(1/2, ∞)`. -/
theorem stuartLandauFreq_phaseLocked_region_iff {muTilde : ℝ} (hmu : 0 < muTilde)
    (sigmaTilde : ℝ) :
    ((∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0) ↔
      stuartLandauFreqStableRegion muTilde sigmaTilde ∧
        ¬(muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
          |sigmaTilde| = 3 / (2 * Real.sqrt 2))) ∧
    (stuartLandauFreqStableRegion muTilde sigmaTilde ∧
        ¬(muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
          |sigmaTilde| = 3 / (2 * Real.sqrt 2)) →
      ∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
        1 / 2 < p.1 ^ 2 + p.2 ^ 2 ∧
        IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p) ∧
    (muTilde ≤ 4 * Real.sqrt 2 / 3 → stuartLandauFreqTraceEllipse muTilde sigmaTilde →
      ∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
        p.1 ^ 2 + p.2 ^ 2 = 1 / 2 ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace = 0 ∧
        (muTilde < 4 * Real.sqrt 2 / 3 →
          0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det)) ∧
    (∀ x ∈ Ico (3 / 4 : ℝ) 1,
      muTilde = stuartLandauFreqCritMu x → |sigmaTilde| = stuartLandauFreqCritSigma x →
      ∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
        p.1 ^ 2 + p.2 ^ 2 = x ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det = 0) ∧
    (∀ x ∈ Ioi (1 / 2 : ℝ), ∃ mu σ : ℝ,
      stuartLandauFreqStableRegion mu σ ∧
      ¬(mu = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧ |σ| = 3 / (2 * Real.sqrt 2)) ∧
      ∃ p : ℝ × ℝ, stuartLandauFreqPlanarField mu σ p = 0 ∧ p.1 ^ 2 + p.2 ^ 2 = x ∧
        IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField mu σ) p) := by
  have hiff : (∃ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ∧
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).det ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p.1 p.2).trace < 0) ↔
      stuartLandauFreqStableRegion muTilde sigmaTilde ∧
        ¬(muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
          |sigmaTilde| = 3 / (2 * Real.sqrt 2)) := by
    rw [stuartLandauFreqStableRegion_iff]
    rcases le_or_gt muTilde (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) with hle | hgt
    · obtain ⟨_, ⟨p₀, hp₀, hp₀_u⟩, hprop⟩ :=
        stuartLandauFreq_unique_eq_of_le_critMu hmu hle sigmaTilde
      have hcusp : (muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧ sigmaTilde ^ 2 = 9 / 8) ↔
          (muTilde = 3 * Real.sqrt 3 / (2 * Real.sqrt 2) ∧
            |sigmaTilde| = 3 / (2 * Real.sqrt 2)) := by
        have h98 : (3 / (2 * Real.sqrt 2)) ^ 2 = (9 : ℝ) / 8 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [← sq_abs sigmaTilde, ← h98, sq_eq_sq₀ (abs_nonneg _) (by positivity)]
      have hdet_tr := hprop p₀ hp₀
      refine ⟨fun ⟨p, hp, hdet, htr⟩ ↦ ?_, fun ⟨⟨_, hreg⟩, hne⟩ ↦ ?_⟩
      · obtain rfl := hp₀_u p hp
        exact ⟨⟨hmu, Or.inl ⟨hle.trans tip_lt_four_sqrt_two_div_three.le, hdet_tr.2.2.mp htr⟩⟩,
          fun h ↦ hdet_tr.1.mp hdet (hcusp.mpr h)⟩
      · rcases hreg with ⟨_, hell⟩ | ⟨hgt4, _⟩
        · exact ⟨p₀, hp₀, hdet_tr.1.mpr (fun h ↦ hne (hcusp.mp h)), hdet_tr.2.2.mpr hell⟩
        · exact absurd (hle.trans_lt tip_lt_four_sqrt_two_div_three) (not_lt.mpr hgt4.le)
    · rw [eq_det_pos_trace_neg_iff_of_gt_tip hgt]
      exact ⟨fun h ↦ ⟨⟨hmu, h⟩, fun ⟨hm, _⟩ ↦ hgt.ne' hm⟩, fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
  refine ⟨hiff, fun h ↦ ?_, fun hle4 hell ↦ ?_, fun x hx hm hs ↦ ?_,
    fun _ hx ↦ stableRegion_realizes_amp_sq hx⟩
  · obtain ⟨p, hp, hdet, htr⟩ := hiff.mpr h
    exact ⟨p, hp, (stuartLandauFreqTrace_neg_iff hmu sigmaTilde p).mp htr,
      isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg hp hdet htr⟩
  · have h_ell : sigmaTilde ^ 2 / 2 + muTilde ^ 2 / 8 = 1 := by
      rw [stuartLandauFreqTraceEllipse_iff] at hell; linarith
    have hp := stuartLandauFreqEqParam_is_eq_of_ellipse (muTilde := muTilde)
      (sigmaTilde := sigmaTilde) (x := 1 / 2) (by linarith)
    refine ⟨_, hp.1, hp.2, ((stuartLandauFreqTraceZero_ellipse_iff hmu.ne' sigmaTilde _).mpr
      ⟨hp.2, h_ell, rfl⟩).2, fun hlt4 ↦ ?_⟩
    have h42 : muTilde ^ 2 < 32 / 9 :=
      sq_four_sqrt_two_div_three ▸ (sq_lt_sq₀ hmu.le (by positivity)).mpr hlt4
    rw [stuartLandauFreqJacobian_det_on_eq hp.1, hp.2]; exact div_pos (by linarith) (by norm_num)
  · have hpm := abs_eq (by rw [stuartLandauFreqCritSigma_def]; positivity) |>.mp hs
    have hcr := stuartLandauFreqCritCurve_eq_det_zero_trace ⟨by linarith [hx.1], hx.2⟩ hpm
    rw [← hm] at hcr; exact ⟨_, hcr.2.1, hcr.2.2.1, hcr.2.2.2.2.2.1⟩

/-- **Proposition 1(4) & 3-subregion classification**: for `3√3/(2√2) < μ̃`, the 3-equilibria
region (`g(x₁) < σ̃^2 < g(x₂)`) splits into the 2-LAS pink subregions (`1 < |σ̃| ∧ μ̃^2/8 + σ̃^2/2
< 1`), the 1-LAS + 1-saddle + 1-source open green subregion (`|σ̃| ≤ 1 ∨ 1 < μ̃^2/8 + σ̃^2/2`), and
the Hopf boundary (`1 < |σ̃| ∧ μ̃^2/8 + σ̃^2/2 = 1`). -/
theorem stuartLandauFreq_three_equilibria_subregions {muTilde sigmaTilde : ℝ}
    (hgt : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (0 : ℝ) (2 / 3)) (hx₂ : x₂ ∈ Ioo (2 / 3 : ℝ) 1)
    (hx₁_eq : stuartLandauFreqCritCubic x₁ = 1 / muTilde ^ 2)
    (hx₂_eq : stuartLandauFreqCritCubic x₂ = 1 / muTilde ^ 2) :
    ((stuartLandauFreqEllipseSigmaSq muTilde x₁ < sigmaTilde ^ 2 ∧
        sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂) ↔
      ∃ p₁ p₂ p₃ : ℝ × ℝ, p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
        (∀ p : ℝ × ℝ, stuartLandauFreqPlanarField muTilde sigmaTilde p = 0 ↔
          p = p₁ ∨ p = p₂ ∨ p = p₃) ∧
        p₁.1 ^ 2 + p₁.2 ^ 2 < x₁ ∧ x₁ < p₂.1 ^ 2 + p₂.2 ^ 2 ∧
        p₂.1 ^ 2 + p₂.2 ^ 2 < x₂ ∧ x₂ < p₃.1 ^ 2 + p₃.2 ^ 2) ∧
    ∀ p₁ p₂ p₃ : ℝ × ℝ,
      stuartLandauFreqPlanarField muTilde sigmaTilde p₁ = 0 →
      stuartLandauFreqPlanarField muTilde sigmaTilde p₂ = 0 →
      stuartLandauFreqPlanarField muTilde sigmaTilde p₃ = 0 →
      p₁.1 ^ 2 + p₁.2 ^ 2 < x₁ → x₁ < p₂.1 ^ 2 + p₂.2 ^ 2 →
      p₂.1 ^ 2 + p₂.2 ^ 2 < x₂ → x₂ < p₃.1 ^ 2 + p₃.2 ^ 2 →
      (0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₃.1 p₃.2).det ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p₃.1 p₃.2).trace < 0 ∧
        IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p₃) ∧
      ((stuartLandauFreqJacobian muTilde sigmaTilde p₂.1 p₂.2).det < 0 ∧
        ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p₂) ∧
      0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₁.1 p₁.2).det ∧
      (((1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1) ↔
          (stuartLandauFreqJacobian muTilde sigmaTilde p₁.1 p₁.2).trace < 0) ∧
        (1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1 →
          muTilde < 2 ∧
          IsLocallyAsymptoticallyStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p₁) ∧
        ((|sigmaTilde| ≤ 1 ∨ 1 < muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2) →
          0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₁.1 p₁.2).trace ∧
          ¬ IsLyapunovStable (stuartLandauFreqPlanarField muTilde sigmaTilde) p₁) ∧
        (1 < |sigmaTilde| ∧ muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 = 1 →
          (stuartLandauFreqJacobian muTilde sigmaTilde p₁.1 p₁.2).trace = 0)) := by
  have hmu : 0 < muTilde := lt_trans (by positivity) hgt
  obtain ⟨hanti1, _⟩ := stuartLandauFreqGtTip_branch_mono hgt hx₁ hx₂ hx₁_eq hx₂_eq
  have hlt1 := stuartLandauFreqCritCubic_mul_sq_lt_outside_roots hgt hx₁ hx₂ hx₁_eq hx₂_eq
  refine ⟨⟨fun ⟨h1, h2⟩ ↦ eq_partition_of_gt_tip hgt hx₁ hx₂ hx₁_eq hx₂_eq h1 h2, ?_⟩,
    fun p₁ p₂ p₃ hp₁ hp₂ hp₃ hr₁_lt hr₂_gt hr₂_lt hr₃_gt ↦ ?_⟩
  · rintro ⟨p₁, p₂, p₃, _, _, _, hall, h1, h2a, h2b, h3⟩
    refine (stuartLandauFreq_three_roots_iff_of_gt_critMu hgt hx₁ hx₂ hx₁_eq hx₂_eq).mp ?_
    exact ⟨_, _, _, h1.trans h2a, h2b.trans h3,
      ((stuartLandauFreqPlanarField_eq_zero_iff _ _ _).mp ((hall p₁).mpr (Or.inl rfl))).1,
      ((stuartLandauFreqPlanarField_eq_zero_iff _ _ _).mp
        ((hall p₂).mpr (Or.inr (Or.inl rfl)))).1,
      ((stuartLandauFreqPlanarField_eq_zero_iff _ _ _).mp
        ((hall p₃).mpr (Or.inr (Or.inr rfl)))).1⟩
  · obtain ⟨hr₁_pos, hdet₁_eq⟩ := stuartLandauFreqJacobian_det_on_eq_critCubic hp₁
    obtain ⟨hr₂_pos, hdet₂_eq⟩ := stuartLandauFreqJacobian_det_on_eq_critCubic hp₂
    obtain ⟨hr₃_pos, hdet₃_eq⟩ := stuartLandauFreqJacobian_det_on_eq_critCubic hp₃
    have hdet₃ : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₃.1 p₃.2).det := by
      rw [hdet₃_eq]; exact div_pos (sub_pos.mpr (hlt1.2.2 _ hr₃_gt)) hr₃_pos
    have htr₃ : (stuartLandauFreqJacobian muTilde sigmaTilde p₃.1 p₃.2).trace < 0 :=
      (stuartLandauFreqTrace_neg_iff hmu sigmaTilde p₃).mpr (by linarith [hx₂.1])
    have hdet₂ : (stuartLandauFreqJacobian muTilde sigmaTilde p₂.1 p₂.2).det < 0 := by
      rw [hdet₂_eq]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (hlt1.2.1 _ ⟨hr₂_gt, hr₂_lt⟩)) hr₂_pos
    have hdet₁ : 0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₁.1 p₁.2).det := by
      rw [hdet₁_eq]; exact div_pos (sub_pos.mpr (hlt1.1 _ ⟨hr₁_pos, hr₁_lt⟩)) hr₁_pos
    have hb1 := branch1_prop_of_lt_x1 hmu hx₁ hx₁_eq hanti1 hp₁ hr₁_lt hdet₁
    exact ⟨⟨hdet₃, htr₃, isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg
        hp₃ hdet₃ htr₃⟩,
      ⟨hdet₂, not_isLyapunovStable_stuartLandauFreq_of_det_neg hp₂ hdet₂⟩, hdet₁,
      hb1.1, fun h ↦ ⟨hb1.2.1 h,
        isLocallyAsymptoticallyStable_stuartLandauFreq_of_det_pos_trace_neg hp₁ hdet₁ (hb1.1.mp h)⟩,
      hb1.2.2.1, hb1.2.2.2⟩

/-- **Proposition 1(4) erratum witness**: at `(σ̃, μ̃) = (0, 11/4)`, the system lies strictly
above `\eqref{eq:dash-dot}` and inside the trace-zero ellipse with 3 distinct equilibria, yet only
ONE is locally asymptotically stable while `p₁` is a source (`|p₁|^2 < 1/3`) and `p₂` is a saddle.
-/
theorem stuartLandauFreq_prop1_4_centralCap_counterexample :
    let muTilde : ℝ := 11 / 4
    let sigmaTilde : ℝ := 0
    let f := stuartLandauFreqPlanarField muTilde sigmaTilde
    3 * Real.sqrt 3 / 2 < muTilde ∧
      muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1 ∧
      ∃ p₁ p₂ p₃ : ℝ × ℝ, p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
        (∀ p : ℝ × ℝ, f p = 0 ↔ p = p₁ ∨ p = p₂ ∨ p = p₃) ∧
        IsLocallyAsymptoticallyStable f p₃ ∧
        p₁.1 ^ 2 + p₁.2 ^ 2 < 1 / 3 ∧
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₁.1 p₁.2).det ∧
        0 < (stuartLandauFreqJacobian muTilde sigmaTilde p₁.1 p₁.2).trace ∧
        ¬ IsLyapunovStable f p₁ ∧
        (stuartLandauFreqJacobian muTilde sigmaTilde p₂.1 p₂.2).det < 0 ∧
        ¬ IsLyapunovStable f p₂ ∧
        ¬ ∃ p q : ℝ × ℝ, p ≠ q ∧
          IsLocallyAsymptoticallyStable f p ∧ IsLocallyAsymptoticallyStable f q := by
  intro muTilde sigmaTilde f
  have hgt_dash : 3 * Real.sqrt 3 / 2 < muTilde :=
    (sq_lt_sq₀ (by positivity) (by norm_num)).mp (by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; dsimp [muTilde]; norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 2)).mp
    (by rw [one_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hgt_tip : 3 * Real.sqrt 3 / (2 * Real.sqrt 2) < muTilde :=
    ((div_lt_div_iff_of_pos_left (by positivity) (by positivity) (by positivity)).mpr
      (by linarith)).trans hgt_dash
  have hell : muTilde ^ 2 / 8 + sigmaTilde ^ 2 / 2 < 1 := by dsimp [muTilde, sigmaTilde]; norm_num
  obtain ⟨x₁, x₂, hx₁0, hx₁23, hx₂23, hx₂1, hx₁_eq, hx₂_eq, _, _, _, _, hg2_gt1, _, _, hg1_neg⟩ :=
    stuartLandauFreqEllipseSigmaSq_branch_monotonicity hgt_tip
  have hsub := stuartLandauFreq_three_equilibria_subregions (sigmaTilde := sigmaTilde)
    hgt_tip ⟨hx₁0, hx₁23⟩ ⟨hx₂23, hx₂1⟩ hx₁_eq hx₂_eq
  have hlt1 := (hg1_neg.mpr hgt_dash).trans_le (sq_nonneg sigmaTilde)
  have hlt2 : sigmaTilde ^ 2 < stuartLandauFreqEllipseSigmaSq muTilde x₂ := by
    dsimp [sigmaTilde]; rw [zero_pow two_ne_zero]; exact zero_lt_one.trans hg2_gt1
  obtain ⟨p₁, p₂, p₃, h12, h23, h13, hall, hp₁_lt, hp₂_gt, hp₂_lt, hp₃_gt⟩ :=
    hsub.1.mp ⟨hlt1, hlt2⟩
  have hcls := hsub.2 p₁ p₂ p₃ ((hall p₁).mpr (Or.inl rfl))
    ((hall p₂).mpr (Or.inr (Or.inl rfl))) ((hall p₃).mpr (Or.inr (Or.inr rfl)))
    hp₁_lt hp₂_gt hp₂_lt hp₃_gt
  have hx₁_lt_third := (stuartLandauFreqCritCubic_root_one_comparisons (by norm_num : 0 < muTilde)
    ⟨hx₁0, hx₁23⟩ hx₁_eq).1.1.mpr hgt_dash
  have hgreen := hcls.2.2.2.2.2.1 (Or.inl (by dsimp [sigmaTilde]; norm_num))
  refine ⟨hgt_dash, hell, p₁, p₂, p₃, h12, h23, h13, hall, hcls.1.2.2,
    hp₁_lt.trans hx₁_lt_third, hcls.2.2.1, hgreen.1, hgreen.2, hcls.2.1.1, hcls.2.1.2, ?_⟩
  rintro ⟨p, q, hpq, hp_las, hq_las⟩
  have only_p3 : ∀ r, IsLocallyAsymptoticallyStable f r → r = p₃ := fun r hr ↦ by
    rcases (hall r).mp hr.apply_eq_zero with rfl | rfl | rfl
    · exact absurd hr.isLyapunovStable hgreen.2
    · exact absurd hr.isLyapunovStable hcls.2.1.2
    · rfl
  exact hpq ((only_p3 p hp_las).trans (only_p3 q hq_las).symm)

end PhaseDiagramAndErratum

end Papers.arxiv_2602_12434

end
