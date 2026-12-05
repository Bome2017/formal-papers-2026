module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29605.Consistency
public import Papers.arxiv_2609_29605.OptimalityAmbiguity
public import Papers.arxiv_2609_29605.RGFlow

/-!
# Main Theorem, Rate Thresholds, and Joint Non-Vacuity (`arXiv:2609.29605v1`)

Final integration module for Puyu Zeng, *"A summation rule for the four-coupling beta function of
four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds,
and a domain on which the summed beta function is well defined"* (`arXiv:2609.29605v1`), under
standard Lean axioms:

- **Admissibility rate thresholds & pole shape (`\label{rem:ratelimit}`, `\label{rem:notoptimal}`,
  `\label{rem:poleshape}`, Remark L330)**: `rateLimitThetaSup`, `rateLimitSup`, convergence
  `rateLimitSup_tendsto_one`, four-decimal bounds for $k \in \{1, 2, 4, 8, 64\}$
  (`rem_ratelimit_numerical`), sharpened `(100/73)^(1/(2k))` Remark `rem:notoptimal` thresholds
  (`sharpRateLimitThetaSup`, `sharpRateLimitSup`, `rem_notoptimal_admissibility`,
  `rem_notoptimal_numerical`), unconditional validity of parts (i)–(iii), coefficientwise pole
  characterization `isAdmissibleCoeff_iff_borel_coeff`, and order-$4$ diagonal pole
  `borelTransform_extremalBeta_diag`.
- **Combined perturbative non-amplification (`\label{cor:amplify}`)**:
  `rgFlow_param_indep_non_amplification_general` covering arbitrary parameter pairs and distinct
  constants $C \le C'$ over perturbative RG times.
- **Unified main theorem (`\label{thm:main}`)**: `main_theorem` bundling domain properties and parts
  (i)–(vi).
- **Joint non-vacuity witnesses**: `main_theorem_joint_witness` and `rgFlow_joint_witness` verifying
  all hypotheses on explicit non-degenerate admissible series and coupling vectors.

Source discrepancies: `None.`
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped Manifold NNReal

namespace Papers.arxiv_2609_29605

/-! ### Rate Thresholds and Unconditional Real Parts (`rem:ratelimit`, Remark L330) -/

section RateThresholds

/-- Upper admissibility threshold $\big[(1 + \frac{1}{32k}) 2^{1/(2k)}\big]^{-1}$ on
$\vartheta$. -/
noncomputable def rateLimitThetaSup (k : ℕ) : ℝ :=
  ((1 + 1 / (32 * (k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹

/-- Definitional unfolding of `rateLimitThetaSup`. -/
theorem rateLimitThetaSup_def (k : ℕ) :
    rateLimitThetaSup k = ((1 + 1 / (32 * (k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹ := by
  rfl

/-- Upper supremum $\frac{2^{-3/(2k)}}{1 + 1/(32k)}$ on $\vartheta_k = \vartheta 4^{-1/(2k)}$
among admissible pairs at order $k$. -/
noncomputable def rateLimitSup (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) / (1 + 1 / (32 * (k : ℝ)))

/-- Definitional unfolding of `rateLimitSup`. -/
theorem rateLimitSup_def (k : ℕ) :
    rateLimitSup k = (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) / (1 + 1 / (32 * (k : ℝ))) := by
  rfl

/-- Positivity of `rateLimitThetaSup k` for $k \ge 1$. -/
theorem rateLimitThetaSup_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rateLimitThetaSup k := by
  rw [rateLimitThetaSup_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

/-- Positivity of `rateLimitSup k` for $k \ge 1$. -/
theorem rateLimitSup_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rateLimitSup k := by
  rw [rateLimitSup_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

/-- Upper bound `rateLimitThetaSup k < 1` for $k \ge 1$. -/
theorem rateLimitThetaSup_lt_one {k : ℕ} (hk : 1 ≤ k) : rateLimitThetaSup k < 1 := by
  rw [rateLimitThetaSup_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (1 : ℝ) < 1 + 1 / (32 * (k : ℝ)) := lt_add_of_pos_right 1 (by positivity)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (2 * (k : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-- Algebraic relation `rateLimitSup k = rateLimitThetaSup k * 4 ^ (-1 / (2 * k))` for
$k \ge 1$. -/
theorem rateLimitSup_eq_rateLimitThetaSup_mul {k : ℕ} (hk : 1 ≤ k) :
    rateLimitSup k = rateLimitThetaSup k * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr4 : (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) = (2 : ℝ) ^ (-(2 : ℝ) / (2 * (k : ℝ))) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
    congr 1; push_cast; ring
  have hpow : (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) =
      ((2 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹ * (2 : ℝ) ^ (-(2 : ℝ) / (2 * (k : ℝ))) := by
    rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [rateLimitSup_def, rateLimitThetaSup_def, hr4, hpow, mul_inv]
  ring

/-- Any $\vartheta < \text{`rateLimitThetaSup k`}$ ($k \ge 1$) satisfies $\vartheta < 1$ and the
complex-analytic admissibility inequality. -/
theorem admissible_of_lt_rateLimitThetaSup {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ < rateLimitThetaSup k) :
    θ < 1 ∧ (1 + 1 / (32 * (k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1 := by
  refine ⟨hθ.trans (rateLimitThetaSup_lt_one hk), ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : 0 < (1 + 1 / (32 * (k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (k : ℝ))) := by positivity
  rw [rateLimitThetaSup_def, ← one_div] at hθ
  rw [mul_comm]
  exact (lt_div_iff₀ hm_pos).mp hθ

/-- Every positive $\vartheta < \text{`rateLimitThetaSup k`}$ ($k \ge 1$) forms an admissible
parameter pair `(k, θ)`. -/
theorem exists_admissibleParams_of_lt_rateLimitThetaSup {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ : θ < rateLimitThetaSup k) :
    ∃ p : AdmissibleParams, p.k = k ∧ p.θ = θ := by
  obtain ⟨hθ₁, hadm⟩ := admissible_of_lt_rateLimitThetaSup hk hθ
  exact ⟨⟨k, θ, hk, hθ₀, hθ₁, hadm⟩, rfl, rfl⟩

/-- Every effective rate $\eta < \text{`rateLimitSup k`}$ ($k \ge 1$) is exceeded by `p.thetaK`
for an admissible pair `p` with `p.k = k`. -/
theorem exists_admissibleParams_lt_rateLimitSup {k : ℕ} (hk : 1 ≤ k) {η : ℝ}
    (hη : η < rateLimitSup k) :
    ∃ p : AdmissibleParams, p.k = k ∧ η < p.thetaK := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr4_pos : 0 < (4 : ℝ) ^ (1 / (2 * (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hprod4 : (4 : ℝ) ^ (1 / (2 * (k : ℝ))) * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) = 1 := by
    rw [← Real.rpow_add (by norm_num),
      show 1 / (2 * (k : ℝ)) + -(1 : ℝ) / (2 * (k : ℝ)) = 0 by ring, Real.rpow_zero]
  let a : ℝ := max (η * (4 : ℝ) ^ (1 / (2 * (k : ℝ)))) 0
  have ha_nn : 0 ≤ a := le_max_right _ _
  have ha_lt : a < rateLimitThetaSup k := by
    refine max_lt ?_ (rateLimitThetaSup_pos hk)
    have hmul := mul_lt_mul_of_pos_right hη hr4_pos
    rw [rateLimitSup_eq_rateLimitThetaSup_mul hk, mul_assoc,
      show (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) * (4 : ℝ) ^ (1 / (2 * (k : ℝ))) = 1 by
        rw [mul_comm, hprod4], mul_one] at hmul
    exact hmul
  let θ : ℝ := (a + rateLimitThetaSup k) / 2
  have hθ₀ : 0 < θ := by dsimp [θ]; linarith
  have hθ_sup : θ < rateLimitThetaSup k := by dsimp [θ]; linarith
  obtain ⟨hθ₁, hadm⟩ := admissible_of_lt_rateLimitThetaSup hk hθ_sup
  refine ⟨⟨k, θ, hk, hθ₀, hθ₁, hadm⟩, rfl, ?_⟩
  rw [AdmissibleParams.thetaK_def]
  have ha_lt_θ : a < θ := by dsimp [θ]; linarith
  have hη_lt_θ : η * (4 : ℝ) ^ (1 / (2 * (k : ℝ))) < θ :=
    (le_max_left (η * (4 : ℝ) ^ (1 / (2 * (k : ℝ)))) 0).trans_lt ha_lt_θ
  have hmul := mul_lt_mul_of_pos_right hη_lt_θ (Real.rpow_pos_of_pos (by norm_num) _ :
    0 < (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
  rwa [mul_assoc, hprod4, mul_one] at hmul

/-- Sharpness of `rateLimitSup k` for admissible parameters at order $k$. -/
theorem thetaK_lt_rateLimitSup (p : AdmissibleParams) : p.thetaK < rateLimitSup p.k := by
  have hk_pos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.hk
  have hm_pos : 0 < (1 + 1 / (32 * (p.k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (p.k : ℝ))) := by
    positivity
  have hθ_lt : p.θ < rateLimitThetaSup p.k := by
    rw [rateLimitThetaSup_def, ← one_div, lt_div_iff₀ hm_pos, mul_comm]
    exact p.hadm
  rw [AdmissibleParams.thetaK_def, rateLimitSup_eq_rateLimitThetaSup_mul p.hk]
  exact mul_lt_mul_of_pos_right hθ_lt (Real.rpow_pos_of_pos (by norm_num) _)

/-- Limit $\lim_{k \to \infty} \frac{2^{-3/(2k)}}{1 + 1/(32k)} = 1$. -/
theorem rateLimitSup_tendsto_one : Tendsto rateLimitSup atTop (𝓝 1) := by
  have hinv2 : Tendsto (fun k : ℕ ↦ -(3 : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hinv32 : Tendsto (fun k : ℕ ↦ 1 + 1 / (32 * (k : ℝ))) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 32)))
  have hnum : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hinv2
  have hrate : rateLimitSup = fun k : ℕ ↦
      (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) / (1 + 1 / (32 * (k : ℝ))) :=
    funext rateLimitSup_def
  rw [hrate]
  have hdiv := hnum.div hinv32 one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun _ ↦ rfl

private lemma rpow_neg_three_div_two_mul_lt {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : 0 < q)
    (hpow : (1 / 8 : ℝ) < q ^ (2 * k)) :
    (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) < q := by
  have hpos_rpow : 0 < (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow_pow : ((2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ)))) ^ (2 * k) = 1 / 8 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have heq : (-(3 : ℝ) / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = -3 := by
      push_cast; field_simp [hk_ne]
    rw [heq, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [← pow_lt_pow_iff_left₀ hpos_rpow.le hq.le (by omega : 2 * k ≠ 0), hrpow_pow]
  exact hpow

private lemma lt_rpow_neg_three_div_two_mul {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : 0 ≤ q)
    (hpow : q ^ (2 * k) < (1 / 8 : ℝ)) :
    q < (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) := by
  have hpos_rpow : 0 < (2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hrpow_pow : ((2 : ℝ) ^ (-(3 : ℝ) / (2 * (k : ℝ)))) ^ (2 * k) = 1 / 8 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have heq : (-(3 : ℝ) / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = -3 := by
      push_cast; field_simp [hk_ne]
    rw [heq, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [← pow_lt_pow_iff_left₀ hq hpos_rpow.le (by omega : 2 * k ≠ 0), hrpow_pow]
  exact hpow

private lemma rateLimitSup_between {k : ℕ} (hk : 1 ≤ k) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 < hi)
    (h1 : (lo * (1 + 1 / (32 * (k : ℝ)))) ^ (2 * k) < (1 / 8 : ℝ))
    (h2 : (1 / 8 : ℝ) < (hi * (1 + 1 / (32 * (k : ℝ)))) ^ (2 * k)) :
    lo < rateLimitSup k ∧ rateLimitSup k < hi := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd_pos : 0 < 1 + 1 / (32 * (k : ℝ)) := by positivity
  rw [rateLimitSup_def]
  refine ⟨(lt_div_iff₀ hd_pos).mpr ?_, (div_lt_iff₀ hd_pos).mpr ?_⟩
  · exact lt_rpow_neg_three_div_two_mul hk (mul_nonneg hlo hd_pos.le) h1
  · exact rpow_neg_three_div_two_mul_lt hk (mul_pos hhi hd_pos) h2

/-- Remark four-decimal values of `rateLimitSup k` for $k \in \{1, 2, 4, 8, 64\}$:
$0.3428$, $0.5855$, $0.7651$, $0.8747$, and $0.9834$. -/
theorem rem_ratelimit_numerical :
    |rateLimitSup 1 - 0.3428| < 5e-5 ∧
      |rateLimitSup 2 - 0.5855| < 5e-5 ∧
      |rateLimitSup 4 - 0.7651| < 5e-5 ∧
      |rateLimitSup 8 - 0.8747| < 5e-5 ∧
      |rateLimitSup 64 - 0.9834| < 5e-5 := by
  have h1 := rateLimitSup_between (k := 1) (by decide) (lo := 0.3428) (hi := 0.342845)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := rateLimitSup_between (k := 2) (by decide) (lo := 0.585455) (hi := 0.5855)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rateLimitSup_between (k := 4) (by decide) (lo := 0.7651) (hi := 0.765145)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rateLimitSup_between (k := 8) (by decide) (lo := 0.8747) (hi := 0.874745)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h64 := rateLimitSup_between (k := 64) (by decide) (lo := 0.9834) (hi := 0.983445)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Sharpened admissibility threshold
$\big[(1 + \frac{1}{32k})(100/73)^{1/(2k)}\big]^{-1}$ on $\vartheta$ from Remark
`rem:notoptimal`. -/
noncomputable def sharpRateLimitThetaSup (k : ℕ) : ℝ :=
  ((1 + 1 / (32 * (k : ℝ))) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹

/-- Definitional unfolding of `sharpRateLimitThetaSup`. -/
theorem sharpRateLimitThetaSup_def (k : ℕ) :
    sharpRateLimitThetaSup k =
      ((1 + 1 / (32 * (k : ℝ))) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))))⁻¹ := by
  rfl

/-- Sharpened supremum on $\vartheta_k = \vartheta 4^{-1/(2k)}$ from Remark `rem:notoptimal`. -/
noncomputable def sharpRateLimitSup (k : ℕ) : ℝ :=
  sharpRateLimitThetaSup k * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))

/-- Definitional unfolding of `sharpRateLimitSup`. -/
theorem sharpRateLimitSup_def (k : ℕ) :
    sharpRateLimitSup k = sharpRateLimitThetaSup k * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by
  rfl

/-- Strict improvement of `sharpRateLimitThetaSup k` over `rateLimitThetaSup k` for $k \ge 1$. -/
theorem rateLimitThetaSup_lt_sharpRateLimitThetaSup {k : ℕ} (hk : 1 ≤ k) :
    rateLimitThetaSup k < sharpRateLimitThetaSup k := by
  rw [rateLimitThetaSup_def, sharpRateLimitThetaSup_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrpow : (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) < (2 : ℝ) ^ (1 / (2 * (k : ℝ))) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by positivity)
  have hc_pos : 0 < 1 + 1 / (32 * (k : ℝ)) := by positivity
  have hmul : (1 + 1 / (32 * (k : ℝ))) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) <
      (1 + 1 / (32 * (k : ℝ))) * (2 : ℝ) ^ (1 / (2 * (k : ℝ))) :=
    mul_lt_mul_of_pos_left hrpow hc_pos
  exact inv_strictAnti₀ (by positivity) hmul

/-- Strict improvement of `sharpRateLimitSup k` over `rateLimitSup k` for $k \ge 1$. -/
theorem rateLimitSup_lt_sharpRateLimitSup {k : ℕ} (hk : 1 ≤ k) :
    rateLimitSup k < sharpRateLimitSup k := by
  rw [rateLimitSup_eq_rateLimitThetaSup_mul hk, sharpRateLimitSup_def]
  exact mul_lt_mul_of_pos_right (rateLimitThetaSup_lt_sharpRateLimitThetaSup hk)
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- Remark `rem:notoptimal` (admissibility and analyticity under the sharpened threshold):
for $0 < \vartheta < \text{`sharpRateLimitThetaSup k`}$, the bound
$C \|\mathbf{z}\|_\infty \|T(\mathbf{z})\| \le (1 + \delta_k)(100/73)^{1/(2k)} \vartheta < 1$
holds on every complexified polydisc $\Delta_0$, `complexSummationRule` is holomorphic on
$\mathrm{int}\,\Delta_0$, and `summationRule` is real-analytic on $\mathbb{R}^4 \setminus \{0\}$. -/
theorem rem_notoptimal_admissibility {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < sharpRateLimitThetaSup k)
    {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1 ∧
      (∀ {c₀ : Fin 4 → ℝ}, c₀ ≠ 0 →
        (∀ z ∈ complexPolydisc k c₀,
          C * ‖z‖ * ‖complexCutHeight C k θ z‖ ≤
              (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ ∧
            C * ‖z‖ * ‖complexCutHeight C k θ z‖ < 1) ∧
        AnalyticOnNhd ℂ (complexSummationRule C k θ β) (interior (complexPolydisc k c₀))) ∧
      AnalyticOnNhd ℝ (summationRule C k θ β) ({(0 : Fin 4 → ℝ)}ᶜ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : 0 < (1 + 1 / (32 * (k : ℝ))) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) := by
    positivity
  have hadm : (1 + deltaK k) * (100 / 73 : ℝ) ^ (1 / (2 * (k : ℝ))) * θ < 1 := by
    rw [sharpRateLimitThetaSup_def, ← one_div, lt_div_iff₀ hm_pos, mul_comm] at hθ
    rwa [deltaK_def]
  exact ⟨hadm, fun hc₀ ↦ ⟨fun z hz ↦
      mul_norm_mul_norm_complexCutHeight_le_sharp hC hk hθ₀.le hadm hc₀ hz,
      analyticOnNhd_complexSummationRule_interior_sharp hC hk hθ₀ hadm hβ hc₀⟩,
    summationRule_analyticOnNhd_sharp hC hk hθ₀ hadm hβ⟩

/-- Remark `rem:notoptimal` (numerical comparison at $k = 1$): replacing $2^{1/(2k)}$ with
$(100/73)^{1/(2k)}$ raises the admissible $\vartheta$ threshold from $0.6857$ to $0.8285$ and
the $\vartheta_k$ supremum from $0.3428$ to $0.4143$. -/
theorem rem_notoptimal_numerical :
    |rateLimitThetaSup 1 - 0.6857| < 5e-5 ∧
      |sharpRateLimitThetaSup 1 - 0.8285| < 5e-5 ∧
      |rateLimitSup 1 - 0.3428| < 5e-5 ∧
      |sharpRateLimitSup 1 - 0.4143| < 5e-5 ∧
      rateLimitThetaSup 1 < sharpRateLimitThetaSup 1 ∧
      rateLimitSup 1 < sharpRateLimitSup 1 := by
  have h2pow : ((2 : ℝ) ^ (1 / (2 * ((1 : ℕ) : ℝ)))) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsq_rt : rateLimitThetaSup 1 ^ 2 = 512 / 1089 := by
    rw [rateLimitThetaSup_def, inv_pow, mul_pow, h2pow]
    norm_num
  have hrt_pos : 0 < rateLimitThetaSup 1 := rateLimitThetaSup_pos (by decide)
  have hrt_lo : (0.68566 : ℝ) < rateLimitThetaSup 1 := by
    nlinarith [sq_nonneg (rateLimitThetaSup 1 - 0.68566)]
  have hrt_hi : rateLimitThetaSup 1 < 0.6857 := by
    nlinarith [sq_nonneg (rateLimitThetaSup 1 - 0.6857)]
  have h73pow : ((100 / 73 : ℝ) ^ (1 / (2 * ((1 : ℕ) : ℝ)))) ^ 2 = 100 / 73 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsq_srt : sharpRateLimitThetaSup 1 ^ 2 = 18688 / 27225 := by
    rw [sharpRateLimitThetaSup_def, inv_pow, mul_pow, h73pow]
    norm_num
  have hsrt_pos : 0 < sharpRateLimitThetaSup 1 := by
    rw [sharpRateLimitThetaSup_def]; positivity
  have hsrt_lo : (0.828502 : ℝ) < sharpRateLimitThetaSup 1 := by
    nlinarith [sq_nonneg (sharpRateLimitThetaSup 1 - 0.828502)]
  have hsrt_hi : sharpRateLimitThetaSup 1 < 0.828545 := by
    nlinarith [sq_nonneg (sharpRateLimitThetaSup 1 - 0.828545)]
  have hsr_eq : sharpRateLimitSup 1 = sharpRateLimitThetaSup 1 / 2 := by
    have h4 : (4 : ℝ) ^ (-(1 : ℝ) / (2 * ((1 : ℕ) : ℝ))) = 1 / 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
      norm_num
    rw [sharpRateLimitSup_def, h4]; ring
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    rem_ratelimit_numerical.1,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    rateLimitThetaSup_lt_sharpRateLimitThetaSup (by decide),
    rateLimitSup_lt_sharpRateLimitSup (by decide)⟩

/-- Unconditional summary of parts (i)–(iii) for arbitrary $k \ge 1$ and $\vartheta \in (0, 1)$,
without invoking the complex-analytic admissibility inequality. -/
theorem summationRule_real_parts_unconditional {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β) :
    (∀ c : Fin 4 → ℝ,
      |summationRule C k θ β c| ≤ 10 * lambdaMajorant θ * C * ‖c‖ ^ 2 ∧
      HasSum (fun p : {p : ℕ // 2 ≤ p} ↦
        poissonTailWeight C k θ c p.1 * homogPartReal β p.1 c) (summationRule C k θ β c)) ∧
    (∀ {c : Fin 4 → ℝ}, c ≠ 0 → ∀ {N : ℕ}, 1 ≤ N → (N : ℝ) ≤ cutHeight C k θ c + 1 →
      |summationRule C k θ β c - ∑ p ∈ Finset.Icc 2 N, homogPartReal β p c| ≤
        (lambdaMajorant θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
          (C * ‖c‖) ^ (N + 1) +
        (if N = 1 then 0 else
          (gMajorant θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C k θ c))) ∧
    (∀ {c : Fin 4 → ℝ}, 0 < C * ‖c‖ →
      C * ‖c‖ ≤ min (θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) (1 - θ) →
      |summationRule C k θ β c -
          ∑ p ∈ Finset.Icc 2 (optimalOrder C k θ c), homogPartReal β p c| ≤
        ((gMajorant θ + 139 * lambdaMajorant θ * (C * ‖c‖) ^ (-(5 : ℝ) / 2)) / C) *
          Real.exp (-(θ * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) / (C * ‖c‖))) :=
  ⟨fun c ↦ ⟨abs_summationRule_le hC hk hθ₀ hθ₁ hβ c,
      hasSum_summationRule_poissonTailWeight hC hk hθ₀ hθ₁ hβ c⟩,
    fun hc _ hN hNT ↦ master_error_bound hC hk hθ₀ hθ₁ hβ hc hN hNT,
    fun hx0 hx ↦ optimal_truncation_bound hC hk hθ₀ hθ₁ hβ hx0 hx⟩

end RateThresholds

/-! ### Pole Shape of the Borel Transform (`rem:poleshape`) -/

section PoleShape

/-- Exact coefficientwise characterization of admissibility: `IsAdmissibleCoeff C β` holds iff
the Borel-transform coefficients $\beta(\mathbf{m}) / (|\mathbf{m}| - 1)!$ are dominated term by
term by $C^{|\mathbf{m}| - 1}$. -/
theorem isAdmissibleCoeff_iff_borel_coeff (C : ℝ) (β : MultiIndex 4 → ℝ) :
    IsAdmissibleCoeff C β ↔ ∀ m : MultiIndex 4, 2 ≤ m.degree →
      |β m / ((m.degree - 1).factorial : ℝ)| ≤ C ^ (m.degree - 1) := by
  rw [isAdmissibleCoeff_iff]
  refine forall₂_congr fun m _ ↦ ?_
  have hfac : (0 : ℝ) < ((m.degree - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [abs_div, abs_of_pos hfac, div_le_iff₀ hfac, mul_comm]

/-- Diagonal radial Borel transform of the extremal family `extremalBeta C` along
$\mathbf{c} = (\mu, \mu, \mu, \mu)$:
$$\widehat{B}(\tau \mathbf{c}) = \frac{1}{C} \left[(1 - C \mu \tau)^{-4} - 1 -
4 C \mu \tau\right],$$
exhibiting a pole of order $4$ when $\mu \neq 0$. -/
theorem borelTransform_extremalBeta_diag {C : ℝ} (hC : 0 < C) (μ : ℝ) {τ : ℂ}
    (hτ : C * |μ| * ‖τ‖ < 1) :
    borelTransform (extremalBeta C) (τ • ofRealPi (fun _ : Fin 4 ↦ μ)) =
      (1 / (C : ℂ)) *
        (1 / (1 - (C : ℂ) * (μ : ℂ) * τ) ^ 4 - 1 - 4 * (C : ℂ) * (μ : ℂ) * τ) := by
  let c : Fin 4 → ℝ := fun _ ↦ μ
  let z : Fin 4 → ℂ := τ • ofRealPi c
  let w : ℂ := (C : ℂ) * (μ : ℂ) * τ
  have hw : ‖w‖ < 1 := by
    simpa [w, Complex.norm_real, Real.norm_of_nonneg hC.le, mul_assoc] using hτ
  have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one 3 hw
  have hhead : ∑ i ∈ Finset.range 2, ((Nat.choose (i + 3) 3 : ℕ) : ℂ) * w ^ i = 1 + 4 * w := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [show Nat.choose 3 3 = 1 by decide, show Nat.choose 4 3 = 4 by decide]
  have hgeom' : HasSum (fun n : ℕ ↦ ((Nat.choose (n + 3) 3 : ℕ) : ℂ) * w ^ n)
      ((1 / (1 - w) ^ 4 - 1 - 4 * w) +
        ∑ i ∈ Finset.range 2, ((Nat.choose (i + 3) 3 : ℕ) : ℂ) * w ^ i) := by
    rw [hhead, show (1 / (1 - w) ^ 4 - 1 - 4 * w) + (1 + 4 * w) =
      1 / (1 - w) ^ (3 + 1) by norm_num]
    exact hgeom
  have htail : HasSum (fun q : ℕ ↦ ((Nat.choose (q + 5) 3 : ℕ) : ℂ) * w ^ (q + 2))
      (1 / (1 - w) ^ 4 - 1 - 4 * w) := by
    have hs := (hasSum_nat_add_iff 2 (f := fun n : ℕ ↦
      ((Nat.choose (n + 3) 3 : ℕ) : ℂ) * w ^ n)).mpr hgeom'
    refine hs.congr_fun fun q ↦ ?_
    simp [add_assoc]
  have hscaled := htail.mul_left (1 / (C : ℂ))
  let e : ℕ ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun q ↦ ⟨q + 2, by omega⟩, invFun := fun p ↦ p.1 - 2
      left_inv := fun q ↦ by dsimp; omega, right_inv := fun p ↦ Subtype.ext (by dsimp; omega) }
  have hcoord (i : Fin 4) : z i = (μ : ℂ) * τ := by simp [z, c, mul_comm]
  have hmonom {p : ℕ} {m : MultiIndex 4} (hm : m ∈ multiIndexDegFinset p) :
      MultiIndex.monomial z m = ((μ : ℂ) * τ) ^ p := by
    rw [MultiIndex.monomial_def]
    calc
      ∏ i : Fin 4, z i ^ m i = ∏ i : Fin 4, ((μ : ℂ) * τ) ^ m i :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hcoord i]
      _ = ((μ : ℂ) * τ) ^ (∑ i : Fin 4, m i) := by rw [← Finset.prod_pow_eq_pow_sum]
      _ = ((μ : ℂ) * τ) ^ p := by rw [← MultiIndex.degree_def, mem_multiIndexDegFinset_iff.mp hm]
  have hterm (q : ℕ) :
      homogPart (extremalBeta C) (q + 2) z / (((q + 2) - 1).factorial : ℂ) =
        (1 / (C : ℂ)) * (((Nat.choose (q + 5) 3 : ℕ) : ℂ) * w ^ (q + 2)) := by
    rw [homogPart_def, Finset.sum_div]
    have hfac_ne : ((q + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
    have hsum : (∑ m ∈ multiIndexDegFinset (q + 2),
        ((extremalBeta C m : ℂ) * MultiIndex.monomial z m) / (((q + 2) - 1).factorial : ℂ)) =
        ∑ _m ∈ multiIndexDegFinset (q + 2), (C : ℂ) ^ (q + 1) * ((μ : ℂ) * τ) ^ (q + 2) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_deg : m.degree = q + 2 := mem_multiIndexDegFinset_iff.mp hm
      rw [extremalBeta_def, hm_deg, hmonom hm]
      push_cast
      field_simp [hfac_ne]
    rw [hsum, Finset.sum_const, card_multiIndexDegFinset, nsmul_eq_mul,
      show q + 2 + 3 = q + 5 by omega,
      show w ^ (q + 2) = (C : ℂ) ^ (q + 2) * ((μ : ℂ) * τ) ^ (q + 2) by
        dsimp [w]; rw [mul_assoc, mul_pow],
      pow_succ' (C : ℂ) (q + 1)]
    field_simp [hC_ne]
  rw [borelTransform_def, ← e.tsum_eq]
  have hgoal : (1 / (C : ℂ)) * (1 / (1 - w) ^ 4 - 1 - 4 * w) =
      (1 / (C : ℂ)) * (1 / (1 - (C : ℂ) * (μ : ℂ) * τ) ^ 4 - 1 - 4 * (C : ℂ) * (μ : ℂ) * τ) := by
    dsimp [w]; ring
  rw [← hgoal, ← hscaled.tsum_eq]
  exact tsum_congr fun q ↦ by dsimp only [e, Function.comp_def]; exact hterm q

end PoleShape

/-! ### Extended Perturbative Non-Amplification (`cor:amplify`) -/

section FlowAmplifyExt

private lemma rpow_mul_exp_neg_le_self_main {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    u ^ a * Real.exp (-b * u) ≤ (a / (Real.exp 1 * b)) ^ a := by
  have hlog : Real.log (b * u / a) ≤ b * u / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hmul : a * Real.log (b * u / a) ≤ b * u - a := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha.le
    have h2 : a * (b * u / a - 1) = b * u - a := by field_simp [ha.ne']
    linarith
  have hbase_pos : 0 < a / (Real.exp 1 * b) := by positivity
  have hexp_ineq : a * Real.log u - b * u ≤ a * Real.log (a / (Real.exp 1 * b)) := by
    have hlog1 : Real.log (b * u / a) = Real.log b + Real.log u - Real.log a := by
      rw [Real.log_div (mul_pos hb hu).ne' ha.ne', Real.log_mul hb.ne' hu.ne']
    have hlog2 : Real.log (a / (Real.exp 1 * b)) = Real.log a - 1 - Real.log b := by
      rw [Real.log_div ha.ne' (mul_pos (Real.exp_pos 1) hb).ne',
        Real.log_mul (Real.exp_pos 1).ne' hb.ne', Real.log_exp]
      ring
    rw [hlog1] at hmul; rw [hlog2]; linarith
  have hexp := Real.exp_le_exp.mpr hexp_ineq
  have hlhs : Real.exp (a * Real.log u - b * u) = u ^ a * Real.exp (-b * u) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm a (Real.log u), ← Real.rpow_def_of_pos hu, neg_mul]
  have hrhs : Real.exp (a * Real.log (a / (Real.exp 1 * b))) = (a / (Real.exp 1 * b)) ^ a := by
    rw [mul_comm a, ← Real.rpow_def_of_pos hbase_pos]
  rwa [hlhs, hrhs] at hexp

/-- General two-parameter, two-constant ($0 < C \le C'$) non-amplification of RG trajectories
over perturbative RG times $|t| \le (10 \Lambda(\vartheta) C r)^{-1}$ at any exponential rate
$0 \le \eta < \min\{\vartheta_k, \vartheta'_{k'}\}$. -/
theorem rgFlow_param_indep_non_amplification_general (p : AdmissibleParams)
    {C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C') {k' : ℕ} (hk' : 1 ≤ k')
    {θ' : ℝ} (hθ'₀ : 0 < θ') (hθ'₁ : θ' < 1)
    {B : Fin 4 → MultiIndex 4 → ℝ} (hB : IsAdmissibleBetaVec C B)
    {η r : ℝ} (hη₀ : 0 ≤ η)
    (hη : η < min p.thetaK (θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ)))))
    (hr : 0 < r)
    (hC'r : C' * r ≤
      min (min p.thetaK (θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ))))) (1 - max p.θ θ'))
    {t : ℝ} (ht : |t| ≤ 1 / (10 * lambdaMajorant p.θ * C * r))
    {c c' : ℝ → Fin 4 → ℝ} (h0 : c 0 = c' 0)
    (hc : ∀ s ∈ Set.uIcc 0 t, HasDerivAt c (summationRuleVec C p.k p.θ B (c s)) s)
    (hc' : ∀ s ∈ Set.uIcc 0 t, HasDerivAt c' (summationRuleVec C' k' θ' B (c' s)) s)
    (hball : ∀ s ∈ Set.uIcc 0 t, ‖c s‖ ≤ r ∧ ‖c' s‖ ≤ r) :
    let θmin := min p.thetaK (θ' * (4 : ℝ) ^ (-(1 : ℝ) / (2 * (k' : ℝ))))
    let θmax := max p.θ θ'
    let Δ := (2 * (gMajorant θmax + 139 * lambdaMajorant θmax *
        (5 / (2 * Real.exp 1 * (θmin - η))) ^ ((5 : ℝ) / 2)) / C') * Real.exp (-η / (C' * r))
    ‖c t - c' t‖ ≤
      (Δ / (fieldLipschitzConst p * C * r)) *
        (Real.exp (fieldLipschitzConst p / (10 * lambdaMajorant p.θ)) - 1) := by
  intro θmin θmax Δ
  have hC' : 0 < C' := hC.trans_le hCC'
  have hθmax₀ : 0 < θmax := p.hθ₀.trans_le (le_max_left _ _)
  have hθmax₁ : θmax < 1 := max_lt p.hθ₁ hθ'₁
  have hg_nn : 0 ≤ gMajorant θmax := gMajorant_nonneg hθmax₀.le hθmax₁
  have hlam_nn : 0 ≤ lambdaMajorant θmax := lambdaMajorant_nonneg hθmax₀.le hθmax₁
  have hsub_pos : 0 < θmin - η := sub_pos.mpr hη
  have hΔ : ∀ x : Fin 4 → ℝ, ‖x‖ ≤ r →
      ‖summationRuleVec C p.k p.θ B x - summationRuleVec C' k' θ' B x‖ ≤ Δ := by
    intro x hx
    refine (pi_norm_le_iff_of_nonneg (by dsimp [Δ]; positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, summationRuleVec_apply, summationRuleVec_apply, Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · subst hx0; simp only [summationRule_zero, sub_self, abs_zero]; dsimp [Δ]; positivity
    · set y : ℝ := C' * ‖x‖
      have hy0 : 0 < y := mul_pos hC' (norm_pos_iff.mpr hx0)
      have hyr : y ≤ C' * r := mul_le_mul_of_nonneg_left hx hC'.le
      have hpar := summationRule_param_indep_le hC hCC' p.hk hk' p.hθ₀ p.hθ₁ hθ'₀ hθ'₁
        ((isAdmissibleBetaVec_iff C B).mp hB i) hy0 (by
          rw [← AdmissibleParams.thetaK_def p]
          exact hyr.trans hC'r)
      rw [← AdmissibleParams.thetaK_def p] at hpar
      have hexp_split : Real.exp (-θmin / y) =
          Real.exp (-(θmin - η) / y) * Real.exp (-η / y) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_yr : Real.exp (-η / y) ≤ Real.exp (-η / (C' * r)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hη₀ hy0 hyr
      have hexp_θmin : Real.exp (-θmin / y) ≤ Real.exp (-η / (C' * r)) :=
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hη.le) hy0.le)).trans
          hexp_yr
      have hrpow_le : y ^ (-(5 : ℝ) / 2) * Real.exp (-(θmin - η) / y) ≤
          (5 / (2 * Real.exp 1 * (θmin - η))) ^ ((5 : ℝ) / 2) := by
        have hsup := rpow_mul_exp_neg_le_self_main (a := (5 : ℝ) / 2) (b := θmin - η) (u := y⁻¹)
          (by norm_num) hsub_pos (inv_pos.mpr hy0)
        have hu : (y⁻¹) ^ ((5 : ℝ) / 2) = y ^ (-(5 : ℝ) / 2) := by
          rw [Real.inv_rpow hy0.le, neg_div, Real.rpow_neg hy0.le]
        have hbase : ((5 : ℝ) / 2) / (Real.exp 1 * (θmin - η)) =
            5 / (2 * Real.exp 1 * (θmin - η)) := by rw [div_div]; ring
        rwa [hu, show -(θmin - η) * y⁻¹ = -(θmin - η) / y by ring, hbase] at hsup
      calc
        |summationRule C p.k p.θ (B i) x - summationRule C' k' θ' (B i) x|
            ≤ (2 * (gMajorant θmax + 139 * lambdaMajorant θmax * y ^ (-(5 : ℝ) / 2)) / C') *
                Real.exp (-θmin / y) := hpar
        _ = (2 * gMajorant θmax / C') * Real.exp (-θmin / y) +
              (2 * 139 * lambdaMajorant θmax / C') *
                (y ^ (-(5 : ℝ) / 2) * Real.exp (-(θmin - η) / y)) * Real.exp (-η / y) := by
              rw [hexp_split]; ring
        _ ≤ (2 * gMajorant θmax / C') * Real.exp (-η / (C' * r)) +
              (2 * 139 * lambdaMajorant θmax / C') *
                (5 / (2 * Real.exp 1 * (θmin - η))) ^ ((5 : ℝ) / 2) *
                  Real.exp (-η / (C' * r)) := by gcongr
        _ = Δ := by dsimp [Δ]; ring
  have hgron := rgFlow_non_amplification p hC hB hr hΔ h0 hc hc' hball
  have hfac := rgFlow_amplification_factor_le p hC hr ht
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hL_pos : 0 < fieldLipschitzConst p := fieldLipschitzConst_pos p
  exact hgron.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hfac 1) (by positivity))

end FlowAmplifyExt

/-! ### Unified Main Theorem (`thm:main`) -/

section UnifiedMainTheorem

/-- **Main Theorem**: unified collection of the domain properties and parts (i)–(vi) for any
$C > 0$ and admissible parameter pair $p = (k, \vartheta)$. -/
theorem main_theorem (p : AdmissibleParams) {C : ℝ} (hC : 0 < C) :
    -- Domain $\mathcal{D}$
    ((domain C p.k p.θ).Nonempty ∧ IsOpen (domain C p.k p.θ) ∧
      Bornology.IsBounded (domain C p.k p.θ) ∧
      StarConvex ℝ (0 : Fin 4 → ℝ) (domain C p.k p.θ) ∧
      domain C p.k p.θ ∈ 𝓝 (0 : Fin 4 → ℝ) ∧
      {c : Fin 4 → ℝ | l1Norm c < p.θ / C} ⊆ domain C p.k p.θ ∧
      domain C p.k p.θ ⊆ {c : Fin 4 → ℝ | ‖c‖ < p.θ / C}) ∧
    -- (i) Well-definedness, linearity, reality, and global bound
    (∀ {β : MultiIndex 4 → ℝ}, IsAdmissibleCoeff C β →
      (∀ c : Fin 4 → ℝ,
        IntervalIntegrable (borelIntegrand β c) volume 0 (cutHeight C p.k p.θ c) ∧
        HasSum (fun q : {q : ℕ // 2 ≤ q} ↦
          poissonTailWeight C p.k p.θ c q.1 * homogPartReal β q.1 c)
          (summationRule C p.k p.θ β c) ∧
        |summationRule C p.k p.θ β c| ≤ 10 * lambdaMajorant p.θ * C * ‖c‖ ^ 2) ∧
      (∀ {c : Fin 4 → ℝ}, c ≠ 0 →
        summationRule C p.k p.θ β c =
          ∫ K : ℕ, (∑ q ∈ Finset.Icc 2 K, homogPartReal β q c)
            ∂(ProbabilityTheory.poissonMeasure (Real.toNNReal (cutHeight C p.k p.θ c)))) ∧
      (∀ {β₂ : MultiIndex 4 → ℝ}, IsAdmissibleCoeff C β₂ → ∀ c : Fin 4 → ℝ,
        summationRule C p.k p.θ (β + β₂) c =
          summationRule C p.k p.θ β c + summationRule C p.k p.θ β₂ c) ∧
      (∀ (a : ℝ) (c : Fin 4 → ℝ),
        summationRule C p.k p.θ (a • β) c = a * summationRule C p.k p.θ β c)) ∧
    -- (ii) Faithfulness and Gevrey-1 asymptotics
    (∀ {β : MultiIndex 4 → ℝ}, IsAdmissibleCoeff C β →
      (∀ {c : Fin 4 → ℝ}, c ≠ 0 → ∀ {N : ℕ}, 1 ≤ N → (N : ℝ) ≤ cutHeight C p.k p.θ c + 1 →
        |summationRule C p.k p.θ β c - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c| ≤
          (lambdaMajorant p.θ / C) * (Nat.choose (N + 4) 3 : ℝ) * (N.factorial : ℝ) *
            (C * ‖c‖) ^ (N + 1) +
          (if N = 1 then 0 else
            (gMajorant p.θ / C) * (C * ‖c‖) * Real.exp (-cutHeight C p.k p.θ c))) ∧
      (∀ N : ℕ,
        (fun c : Fin 4 → ℝ ↦
            summationRule C p.k p.θ β c - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c) =o[𝓝 0]
          (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N)) ∧
      ((fun c : Fin 4 → ℝ ↦ summationRule C p.k p.θ β c - homogPartReal β 2 c) =O[𝓝 0]
        (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ 3))) ∧
    -- (iii) Optimal truncation
    (∀ {β : MultiIndex 4 → ℝ}, IsAdmissibleCoeff C β →
      ∀ {c : Fin 4 → ℝ}, 0 < C * ‖c‖ → C * ‖c‖ ≤ min p.thetaK (1 - p.θ) →
        |summationRule C p.k p.θ β c -
            ∑ q ∈ Finset.Icc 2 (optimalOrder C p.k p.θ c), homogPartReal β q c| ≤
          ((gMajorant p.θ + 139 * lambdaMajorant p.θ * (C * ‖c‖) ^ (-(5 : ℝ) / 2)) / C) *
            Real.exp (-p.thetaK / (C * ‖c‖)) ∧
        ∀ {η : ℝ}, η < p.thetaK →
          |summationRule C p.k p.θ β c -
              ∑ q ∈ Finset.Icc 2 (optimalOrder C p.k p.θ c), homogPartReal β q c| ≤
            ((gMajorant p.θ + 139 * lambdaMajorant p.θ *
                (5 / (2 * Real.exp 1 * (p.thetaK - η))) ^ ((5 : ℝ) / 2)) / C) *
              Real.exp (-η / (C * ‖c‖))) ∧
    -- (iv) Regularity and non-analyticity on divergent input
    (∀ {β : MultiIndex 4 → ℝ}, IsAdmissibleCoeff C β →
      ContDiff ℝ (⊤ : ℕ∞) (summationRule C p.k p.θ β) ∧
      AnalyticOnNhd ℝ (summationRule C p.k p.θ β) ({(0 : Fin 4 → ℝ)}ᶜ) ∧
      (∀ α : MultiIndex 4,
        partialDerivVec ℝ α (summationRule C p.k p.θ β) 0 =
          if 2 ≤ α.degree then (α.factorial : ℝ) * β α else 0) ∧
      ((¬ ∃ r : ℝ, 0 < r ∧ ∀ c : Fin 4 → ℝ, ‖c‖ < r →
          Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal β q.1 c)) →
        ¬ AnalyticAt ℝ (summationRule C p.k p.θ β) 0 ∧
        ∀ f : (Fin 4 → ℝ) → ℝ,
          (∀ N : ℕ, (fun c : Fin 4 → ℝ ↦
            f c - ∑ q ∈ Finset.Icc 2 N, homogPartReal β q c) =o[𝓝[≠] 0]
              (fun c : Fin 4 → ℝ ↦ ‖c‖ ^ N)) →
          ¬ AnalyticAt ℝ f 0)) ∧
    -- (v) Consistency (Borel-summable and convergent) and non-regularity
    ((∀ {β : MultiIndex 4 → ℝ} {c : Fin 4 → ℝ}, c ≠ 0 →
      ∀ {σ K₀ : ℝ}, 0 < σ → σ < 1 →
      ∀ {U : Set ℂ}, IsOpen U → (fun τ : ℝ ↦ (τ : ℂ)) '' Set.Ici 0 ⊆ U →
      ∀ {H : ℂ → ℂ}, DifferentiableOn ℂ H U →
      (∀ z ∈ U ∩ Metric.ball 0 (1 / (C * ‖c‖)),
        H z = borelTransform β (z • ofRealPi c)) →
      (∀ τ : ℝ, 0 ≤ τ → ‖H τ‖ ≤ K₀ * σ * τ * Real.exp (σ * τ)) →
      IntegrableOn (fun τ : ℝ ↦ Complex.exp (-τ) * H τ / τ) (Set.Ioi 0) volume ∧
      |summationRule C p.k p.θ β c - classicalBorelSum H| ≤
        (K₀ * σ / (1 - σ)) * Real.exp (-(1 - σ) * cutHeight C p.k p.θ c)) ∧
     (∀ {β : MultiIndex 4 → ℝ} {c : Fin 4 → ℝ}, c ≠ 0 →
      ∀ {σ K₀ : ℝ}, 0 < σ → σ < 1 →
      (∀ q : ℕ, 2 ≤ q → |homogPartReal β q c| ≤ K₀ * σ ^ q) →
      Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal β q.1 c) ∧
      |summationRule C p.k p.θ β c - formalBetaSum β c| ≤
        (K₀ * σ / (1 - σ)) * Real.exp (-(1 - σ) * cutHeight C p.k p.θ c)) ∧
     (∀ {c : Fin 4 → ℝ}, c 0 ≠ 0 →
      summationRule C p.k p.θ (singleMonomialBeta C) c ≠
        formalBetaSum (singleMonomialBeta C) c) ∧
     (∀ {c : Fin 4 → ℝ}, c ≠ 0 → ∀ w : ℕ → ℝ,
      ¬ ((∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
            Summable (fun q : {q : ℕ // 2 ≤ q} ↦ |w q.1 * homogPartReal β q.1 c|)) ∧
          (∀ β : MultiIndex 4 → ℝ, IsAdmissibleCoeff C β →
            Summable (fun q : {q : ℕ // 2 ≤ q} ↦ |homogPartReal β q.1 c|) →
            weightedRule w β c = ∑' q : {q : ℕ // 2 ≤ q}, homogPartReal β q.1 c)))) ∧
    -- (vi) Optimality of the exponent
    (IsAdmissibleCoeff C (singleAxisPoleBeta C) ∧
      ∃ g₀ g₁ : ℝ → ℝ,
        (∀ c₁ : ℝ, 0 < c₁ →
          g₁ c₁ - g₀ c₁ =
            (2 * Real.pi / C) *
              Real.exp (-1 / (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖))) ∧
        (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
          |g₀ c₁ - ∑ q ∈ Finset.Icc 2 N,
              homogPartReal (singleAxisPoleBeta C) q (c₁ • Pi.single 0 (1 : ℝ))| ≤
            ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
              (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) ∧
        (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
          |g₁ c₁ - ∑ q ∈ Finset.Icc 2 N,
              homogPartReal (singleAxisPoleBeta C) q (c₁ • Pi.single 0 (1 : ℝ))| ≤
            ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
              (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) ∧
        (∀ S' : (MultiIndex 4 → ℝ) → (Fin 4 → ℝ) → ℝ, ∀ c₁ : ℝ, 0 < c₁ →
          Real.pi / C * Real.exp (-1 / (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖)) ≤
            max |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - g₀ c₁|
                |S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - g₁ c₁|) ∧
        (¬ ∃ S' : (MultiIndex 4 → ℝ) → (Fin 4 → ℝ) → ℝ,
          ∀ f : ℝ → ℝ,
            (∀ c₁ : ℝ, 0 < c₁ → ∀ N : ℕ, 1 ≤ N →
              |f c₁ - ∑ q ∈ Finset.Icc 2 N,
                  homogPartReal (singleAxisPoleBeta C) q (c₁ • Pi.single 0 (1 : ℝ))| ≤
                ((Real.exp 1 + 2 * Real.pi) / C) * ((N + 1).factorial : ℝ) *
                  (C * ‖(c₁ • Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖) ^ (N + 1)) →
            (fun c₁ : ℝ ↦ S' (singleAxisPoleBeta C) (c₁ • Pi.single 0 (1 : ℝ)) - f c₁)
              =o[𝓝[>] 0] (fun c₁ : ℝ ↦ Real.exp (-1 / (C * c₁)))) ∧
        (∀ η : ℝ, η < 1 →
          ∃ p' : AdmissibleParams, η < p'.thetaK ∧ p'.thetaK < 1 ∧
            ∀ (β : MultiIndex 4 → ℝ), IsAdmissibleCoeff C β →
              ∀ c : Fin 4 → ℝ, 0 < C * ‖c‖ → C * ‖c‖ ≤ min p'.thetaK (1 - p'.θ) →
                |summationRule C p'.k p'.θ β c -
                    ∑ q ∈ Finset.Icc 2 (optimalOrder C p'.k p'.θ c), homogPartReal β q c| ≤
                  ((gMajorant p'.θ + 139 * lambdaMajorant p'.θ *
                      (5 / (2 * Real.exp 1 * (p'.thetaK - η))) ^ ((5 : ℝ) / 2)) / C) *
                    Real.exp (-η / (C * ‖c‖)))) := by
  refine ⟨⟨domain_nonempty C p.hk p.hθ₀, isOpen_domain C p.hk p.θ,
      isBounded_domain hC p.hk p.θ, starConvex_domain hC.le p.hk p.hθ₀,
      domain_mem_nhds_zero C p.hk p.hθ₀, l1Ball_subset_domain hC p.hk p.θ,
      domain_subset_ball hC p.hk p.θ⟩,
    ?_, ?_, ?_, ?_, ?_, sharp_ambiguity hC⟩
  · intro β hβ
    refine ⟨fun c ↦ ⟨intervalIntegrable_borelIntegrand hC p.hk p.hθ₀ p.hθ₁ hβ c,
        hasSum_summationRule_poissonTailWeight hC p.hk p.hθ₀ p.hθ₁ hβ c,
        abs_summationRule_le hC p.hk p.hθ₀ p.hθ₁ hβ c⟩,
      fun hc ↦ summationRule_eq_poisson_expectation hC p.hk p.hθ₀ p.hθ₁ hβ hc,
      fun hβ₂ c ↦ summationRule_add hC p.hk p.hθ₀ p.hθ₁ hβ hβ₂ c,
      fun a c ↦ summationRule_smul hC p.hk p.hθ₀ p.hθ₁ a hβ c⟩
  · intro β hβ
    refine ⟨fun hc _ hN hNT ↦ master_error_bound hC p.hk p.hθ₀ p.hθ₁ hβ hc hN hNT,
      fun N ↦ summationRule_isLittleO_pow hC p.hk p.hθ₀ p.hθ₁ hβ N,
      one_loop_remainder_isBigO hC p.hk p.hθ₀ p.hθ₁ hβ⟩
  · intro β hβ c hx0 hx
    exact ⟨optimal_truncation_bound_admissible hC p hβ hx0 hx,
      fun hη ↦ optimal_truncation_bound_exp_admissible hC p hβ hη hx0 hx⟩
  · intro β hβ
    refine ⟨summationRule_contDiff p hC hβ, summationRule_analyticOnNhd p hC hβ,
      fun α ↦ partialDerivVec_summationRule_zero p hC hβ α,
      fun hdiv ↦ ⟨not_analyticAt_summationRule_zero p hC hβ hdiv,
        fun _ hasy ↦ not_analyticAt_of_divergent_formalBetaSum hdiv hasy⟩⟩
  · refine ⟨fun hc _ _ hσ₀ hσ₁ _ hU hIci _ hH hagree hbound ↦ ?_,
      fun hc _ _ hσ₀ hσ₁ hb ↦ ?_,
      fun hc0 ↦ summationRule_ne_formalBetaSum_singleMonomialBeta hC p.hk p.hθ₀ p.hθ₁ hc0,
      fun hc w ↦ dichotomy_mutually_exclusive hC hc w⟩
    · obtain ⟨hfc, _, _, hbd⟩ :=
        consistent_borel_summable hC p.hk p.hθ₀ p.hθ₁ hc hσ₀ hσ₁ hU hIci hH hagree hbound
      exact ⟨hfc, hbd⟩
    · obtain ⟨_, hsum, hbd⟩ :=
        consistent_convergent hC p.hk p.hθ₀ p.hθ₁ hc hσ₀ hσ₁ hb
      exact ⟨hsum, hbd⟩

end UnifiedMainTheorem

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma thetaK_default_gt : (1 / 8 : ℝ) < AdmissibleParams.default.thetaK := by
  rw [AdmissibleParams.thetaK_def, AdmissibleParams.default_k, AdmissibleParams.default_θ]
  norm_num

/-- Joint non-vacuity witness for `main_theorem`: with $C = 1$,
`p = AdmissibleParams.default` ($k = 1$, $\vartheta = 1/2$), and nonzero coupling vector
$\mathbf{c}_0 = (1/8, 0, 0, 0)$, the hypotheses of `main_theorem` are jointly satisfied on the
divergent admissible series `singleAxisPoleBeta 1` (and `extremalBeta 1`) as well as on the
convergent admissible polynomial `singleMonomialBeta 1`. -/
theorem main_theorem_joint_witness :
    let p : AdmissibleParams := AdmissibleParams.default
    let c₀ : Fin 4 → ℝ := (1 / 8 : ℝ) • Pi.single 0 (1 : ℝ)
    c₀ ≠ 0 ∧ c₀ ∈ domain 1 p.k p.θ ∧
      0 < (1 : ℝ) * ‖c₀‖ ∧ (1 : ℝ) * ‖c₀‖ ≤ min p.thetaK (1 - p.θ) ∧
      IsAdmissibleCoeff 1 (singleAxisPoleBeta 1) ∧
      IsAdmissibleCoeff 1 (extremalBeta 1) ∧
      (¬ ∃ r : ℝ, 0 < r ∧ ∀ c : Fin 4 → ℝ, ‖c‖ < r →
        Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal (extremalBeta 1) q.1 c)) ∧
      IsAdmissibleCoeff 1 (singleMonomialBeta 1) ∧
      summationRule 1 p.k p.θ (singleMonomialBeta 1) c₀ ≠
        formalBetaSum (singleMonomialBeta 1) c₀ := by
  intro p c₀
  have hnorm : ‖c₀‖ = 1 / 8 := by
    dsimp [c₀]; rw [norm_smul_single_zero]; norm_num
  have hc₀ : c₀ ≠ 0 := by rw [← norm_ne_zero_iff, hnorm]; norm_num
  have hc₀0 : c₀ 0 ≠ 0 := by simp [c₀]
  have hdom : c₀ ∈ domain 1 p.k p.θ := by
    refine l1Ball_subset_domain zero_lt_one p.hk p.θ ?_
    rw [Set.mem_ofPred_eq, l1Norm_def, AdmissibleParams.default_θ, div_one]
    have hsum : (∑ i : Fin 4, ‖c₀ i‖) = 1 / 8 := by
      simp [c₀, Fin.sum_univ_four]
    linarith
  have hmin : (1 : ℝ) * ‖c₀‖ ≤ min p.thetaK (1 - p.θ) := by
    rw [hnorm, one_mul]
    exact le_min thetaK_default_gt.le (by rw [AdmissibleParams.default_θ]; norm_num)
  have hdiv : ¬ ∃ r : ℝ, 0 < r ∧ ∀ c : Fin 4 → ℝ, ‖c‖ < r →
      Summable (fun q : {q : ℕ // 2 ≤ q} ↦ homogPartReal (extremalBeta 1) q.1 c) := by
    rintro ⟨r, hr, hsum⟩
    let c : Fin 4 → ℝ := (r / 2 : ℝ) • Pi.single 0 (1 : ℝ)
    have hcnorm : ‖c‖ = r / 2 := by
      dsimp [c]; rw [norm_smul_single_zero, abs_of_pos (half_pos hr)]
    have hc_ne : c ≠ 0 := by rw [← norm_ne_zero_iff, hcnorm]; positivity
    exact ((extremalBeta_diverges_everywhere (C := 1) zero_lt_one).2.2 c hc_ne).2
      (hsum c (by rw [hcnorm]; linarith))
  exact ⟨hc₀, hdom, by rw [hnorm]; positivity, hmin,
    isAdmissibleCoeff_singleAxisPoleBeta zero_le_one,
    isAdmissibleCoeff_extremalBeta zero_le_one, hdiv,
    isAdmissibleCoeff_singleMonomialBeta zero_le_one,
    summationRule_ne_formalBetaSum_singleMonomialBeta zero_lt_one p.hk p.hθ₀ p.hθ₁ hc₀0⟩

/-- Joint non-vacuity witness for Section 10 RG-flow theorems (`rgFlow_wellPosed`,
`rgFlowOf_stays_in_domain_on_Ioo`, and `rgFlow_no_fixed_point_on_cone_sInf`): with $C = 1$,
$p = \text{`AdmissibleParams.default`}$, $\mathbf{B} = (B_1, \dots, B_4)$ with each $B_i =
\text{`singleAxisPoleBeta 1`}$, and unit set $\mathcal{K} = \{e_0\}$, the vector field is
admissible, $\kappa := \inf_{\mathbf{u} \in \mathcal{K}} \|\mathbf{b}_2(\mathbf{u})\|_\infty =
1 > 0$, and there exist $r > 0$ and $\mathbf{c}_0 = r e_0$ simultaneously satisfying flow
confinement in $\mathcal{D}$ and absence of fixed points on the cone. -/
theorem rgFlow_joint_witness :
    let p : AdmissibleParams := AdmissibleParams.default
    let B : Fin 4 → MultiIndex 4 → ℝ := fun _ ↦ singleAxisPoleBeta 1
    let K : Set (Fin 4 → ℝ) := {Pi.single 0 (1 : ℝ)}
    IsAdmissibleBetaVec 1 B ∧
      K ⊆ {u : Fin 4 → ℝ | ‖u‖ = 1} ∧
      sInf ((fun u : Fin 4 → ℝ ↦ ‖homogPartVec B 2 u‖) '' K) = 1 ∧
      ∃ r : ℝ, 0 < r ∧
        let c₀ : Fin 4 → ℝ := r • Pi.single 0 (1 : ℝ)
        c₀ ≠ 0 ∧ ‖c₀‖ < p.thetaK / 1 ∧
        (∀ t ∈ Set.Ioo
            (-((1 / (10 * lambdaMajorant p.θ * 1)) * (1 / ‖c₀‖ - 1 / p.thetaK)))
            ((1 / (10 * lambdaMajorant p.θ * 1)) * (1 / ‖c₀‖ - 1 / p.thetaK)),
          TauCeti.flowOf (I := 𝓘(ℝ, Fin 4 → ℝ)) (summationRuleVec 1 p.k p.θ B) t c₀ ∈
            domain 1 p.k p.θ) ∧
        (1 / 2 : ℝ) * ‖c₀‖ ^ 2 ≤ ‖summationRuleVec 1 p.k p.θ B c₀‖ ∧
        summationRuleVec 1 p.k p.θ B c₀ ≠ 0 := by
  intro p B K
  have hB : IsAdmissibleBetaVec 1 B :=
    (isAdmissibleBetaVec_iff 1 B).mpr fun _ ↦ isAdmissibleCoeff_singleAxisPoleBeta zero_le_one
  have he0_norm : ‖(Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)‖ = 1 := by
    simpa using norm_smul_single_zero 1
  have hK : K ⊆ {u : Fin 4 → ℝ | ‖u‖ = 1} := by
    rintro u rfl; exact he0_norm
  have hb2_e0 : ‖homogPartVec B 2 (Pi.single 0 (1 : ℝ))‖ = 1 := by
    have hcomp : ∀ i : Fin 4, homogPartVec B 2 (Pi.single 0 (1 : ℝ)) i = 1 := fun i ↦ by
      simp [B]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [hcomp i, norm_one]) ?_
    have h0 := norm_le_pi_norm (homogPartVec B 2 (Pi.single 0 (1 : ℝ))) 0
    rwa [hcomp 0, norm_one] at h0
  have hsInf : sInf ((fun u : Fin 4 → ℝ ↦ ‖homogPartVec B 2 u‖) '' K) = 1 := by
    simp [K, hb2_e0]
  set r₀ : ℝ := min (1 / (2 * coneNoZeroConst p)) (p.thetaK / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by have := coneNoZeroConst_pos p; positivity)
    (half_pos p.thetaK_pos)
  let c₀ : Fin 4 → ℝ := r₀ • Pi.single 0 (1 : ℝ)
  have hc₀_norm : ‖c₀‖ = r₀ := by
    dsimp [c₀]; rw [norm_smul_single_zero, abs_of_pos hr₀_pos]
  have hc₀_ne : c₀ ≠ 0 := by rw [← norm_ne_zero_iff, hc₀_norm]; exact hr₀_pos.ne'
  have hc₀_lt : ‖c₀‖ < p.thetaK / 1 := by
    rw [hc₀_norm, div_one]; exact (min_le_right _ _).trans_lt (half_lt_self p.thetaK_pos)
  have hc₀_cone : ∃ r : ℝ, 0 < r ∧ ∃ u ∈ K, c₀ = r • u :=
    ⟨r₀, hr₀_pos, Pi.single 0 (1 : ℝ), Set.mem_singleton _, rfl⟩
  have hc₀_le : ‖c₀‖ ≤ min (1 / (2 * coneNoZeroConst p * 1 ^ 2)) (p.thetaK / 1) := by
    rw [hc₀_norm, div_one, one_pow, mul_one]
    exact min_le_min le_rfl ((half_lt_self p.thetaK_pos).le)
  have hstay := (rgFlowOf_stays_in_domain_on_Ioo p zero_lt_one hB hc₀_ne hc₀_lt).2
  have hno0 := rgFlow_no_fixed_point_on_cone_sInf p zero_lt_one hB hK
    (by rw [hsInf]; exact zero_lt_one) hc₀_cone (by rw [hsInf]; exact hc₀_le)
  rw [hsInf] at hno0
  exact ⟨hB, hK, hsInf, r₀, hr₀_pos, hc₀_ne, hc₀_lt, fun t ht ↦ (hstay t ht).2.2,
    hno0.1, hno0.2⟩

end NonVacuity

end Papers.arxiv_2609_29605
