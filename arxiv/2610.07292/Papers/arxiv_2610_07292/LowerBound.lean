module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07292.RegimeLowerBounds
public import Papers.arxiv_2610_07292.UpperBound

/-!
# Master Three-Regime Minimax Lower Bound and Minimax Rate Optimality

Unified three-regime missingness minimax risk lower bound, the master homogeneous-MCAR minimax
lower bound combining exponential-$R$ and missingness penalties across all three regimes of
$(R\mu, \sqrt{q}, 1)$, two-sided minimax rate optimality of projected stochastic approximation, and
concrete intended-domain joint non-vacuity across all three regimes, proved under standard Lean
axioms (`arXiv:2610.07292v1`, Sections 2.3 and 4):

- Unified three-regime missingness lower bound (`regimeLowerExponent`,
  `regimeDependent_minimaxRiskHomog_ge`, `exists_regime_dependent_lower_bound`).
- Master minimax lower bound combining baseline large-$R$ and missingness penalties
  (`minimaxLowerSampleBound`, `minimaxRiskHomog_ge_three_regimes`,
  `exists_minimaxRiskHomog_lower_bound`).
- Two-sided minimax rate optimality (`exists_minimaxRiskHomog_two_sided_rate`) and intended-domain
  joint non-vacuity in dimension $d = 4$ across all three regimes
  (`exists_nondegenerate_witness_regime_I`, `exists_nondegenerate_witness_regime_II`,
  `exists_nondegenerate_witness_regime_III`).

## Main declarations

- `Papers.arxiv_2610_07292.regimeLowerExponent`,
  `Papers.arxiv_2610_07292.regimeDependent_minimaxRiskHomog_ge`,
  `Papers.arxiv_2610_07292.exists_regime_dependent_lower_bound`
- `Papers.arxiv_2610_07292.minimaxLowerSampleBound`,
  `Papers.arxiv_2610_07292.minimaxRiskHomog_ge_three_regimes`,
  `Papers.arxiv_2610_07292.exists_minimaxRiskHomog_lower_bound`,
  `Papers.arxiv_2610_07292.exists_minimaxRiskHomog_two_sided_rate`
- `Papers.arxiv_2610_07292.exists_nondegenerate_witness_regime_I`,
  `Papers.arxiv_2610_07292.exists_nondegenerate_witness_regime_II`,
  `Papers.arxiv_2610_07292.exists_nondegenerate_witness_regime_III`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`), Sections 2.3 and 4:
  - : `regimeLowerExponent`,
    `regimeDependent_minimaxRiskHomog_ge`, `exists_regime_dependent_lower_bound`.
  - , ,
    , ,
    : `minimaxLowerSampleBound`,
    `minimaxRiskHomog_ge_three_regimes`, `exists_minimaxRiskHomog_lower_bound`,
    `exists_minimaxRiskHomog_two_sided_rate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### Unified regime-dependent minimax lower bound -/

section RegimeDependent

/-- Three-regime missingness exponent in the regime-dependent minimax lower bound:
$c R / \sqrt{q}$ when $R\mu \le \sqrt{q}$, $(c / \mu) \log(1 + \frac{1 - q}{q} R^2 \mu^2)$ when
$\sqrt{q} < R\mu \le 1$, and $(c / \mu) \log(1 / q)$ when $R\mu > 1$. -/
noncomputable def regimeLowerExponent (c R μ q : ℝ) : ℝ :=
  if R * μ ≤ Real.sqrt q then c * (R / Real.sqrt q)
  else if R * μ ≤ 1 then (c / μ) * Real.log (1 + (1 - q) / q * R ^ 2 * μ ^ 2)
  else (c / μ) * Real.log (1 / q)

lemma regimeLowerExponent_def (c R μ q : ℝ) :
    regimeLowerExponent c R μ q =
      if R * μ ≤ Real.sqrt q then c * (R / Real.sqrt q)
      else if R * μ ≤ 1 then (c / μ) * Real.log (1 + (1 - q) / q * R ^ 2 * μ ^ 2)
      else (c / μ) * Real.log (1 / q) := rfl

/-- Nonnegativity of `regimeLowerExponent` for nonnegative `c`, `R`, positive `μ`, and
$q \in (0, 1]$. -/
lemma regimeLowerExponent_nonneg {c R μ q : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hμ : 0 < μ)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ regimeLowerExponent c R μ q := by
  rw [regimeLowerExponent_def]
  split_ifs
  · exact mul_nonneg hc (div_nonneg hR (Real.sqrt_nonneg q))
  · have hγ : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq.2) hq.1.le
    exact mul_nonneg (div_nonneg hc hμ.le)
      (Real.log_nonneg (by nlinarith [mul_nonneg (mul_nonneg hγ (sq_nonneg R)) (sq_nonneg μ)]))
  · exact mul_nonneg (div_nonneg hc hμ.le) (Real.log_nonneg ((one_le_div hq.1).mpr hq.2))

/-- Universal sample-size constant $C = 3600 > 0$ in the regime-dependent minimax lower bound. -/
def regimeLowerSampleConst : ℝ := 3600

lemma regimeLowerSampleConst_def : regimeLowerSampleConst = 3600 := rfl

/-- Strict positivity of `regimeLowerSampleConst`. -/
theorem regimeLowerSampleConst_pos : 0 < regimeLowerSampleConst := by
  norm_num [regimeLowerSampleConst_def]

/-- Universal minimax risk constant $c > 0$ in the regime-dependent minimax lower bound. -/
noncomputable def regimeLowerRiskConst : ℝ :=
  min regimeIRiskConst (min regimesIIAndIIIRiskConst0 regimesIIAndIIIRiskConst1)

lemma regimeLowerRiskConst_def :
    regimeLowerRiskConst =
      min regimeIRiskConst (min regimesIIAndIIIRiskConst0 regimesIIAndIIIRiskConst1) := rfl

/-- Strict positivity of `regimeLowerRiskConst`. -/
theorem regimeLowerRiskConst_pos : 0 < regimeLowerRiskConst :=
  lt_min regimeIRiskConst_pos (lt_min regimesIIAndIIIRiskConst0_pos regimesIIAndIIIRiskConst1_pos)

private lemma regimesIIAndIII_sample_from_regimeLower {n : ℕ} {R μ q : ℝ} (hμ_pos : 0 < μ)
    (hL : 1 ≤ Real.log (Real.exp 1 / q))
    (hmin_eq : min (R / Real.sqrt q) (1 / μ) = 1 / μ)
    (hn_right : (regimeLowerSampleConst / μ ^ 2) *
      Real.exp (regimeLowerSampleConst * min (R / Real.sqrt q) (1 / μ) *
        Real.log (Real.exp 1 / q)) ≤ (n : ℝ)) :
    (regimesIIAndIIISampleConst0 / μ ^ 2) *
      Real.exp ((regimesIIAndIIISampleConst1 / μ) * Real.log (Real.exp 1 / q)) ≤ (n : ℝ) := by
  refine le_trans ?_ hn_right
  rw [hmin_eq, regimesIIAndIIISampleConst0_def, regimesIIAndIIISampleConst1_def,
    regimeLowerSampleConst_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [show (3600 : ℝ) * (1 / μ) = 3600 / μ by ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) hμ_pos.le) (by linarith)

/-- Unified three-regime missingness minimax risk lower bound across all regimes of
$(R\mu, \sqrt{q}, 1)$. -/
theorem regimeDependent_minimaxRiskHomog_ge {n : ℕ} {R μ q : ℝ}
    (hR : 0 < R) (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hn : (regimeLowerSampleConst / μ ^ 2) *
        max (1 / (q * R ^ 2))
          (Real.exp (regimeLowerSampleConst * min (R / Real.sqrt q) (1 / μ) *
            Real.log (Real.exp 1 / q))) ≤ (n : ℝ)) :
    (regimeLowerRiskConst / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp (regimeLowerExponent regimeLowerRiskConst R μ q) ≤
      minimaxRiskHomog n R μ q := by
  have hμ_pos : 0 < μ := hμ.1
  have hq_pos : 0 < q := hq.1
  have hsqrt_q_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hL_ge1 : 1 ≤ Real.log (Real.exp 1 / q) := by
    rw [Real.log_div (Real.exp_ne_zero 1) hq_pos.ne', Real.log_exp]
    have hlog_np : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq.2
    linarith only [hlog_np]
  have hn_left : (regimeLowerSampleConst / μ ^ 2) * (1 / (q * R ^ 2)) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by rw [regimeLowerSampleConst_def]; positivity)).trans hn
  have hn_right : (regimeLowerSampleConst / μ ^ 2) *
      Real.exp (regimeLowerSampleConst * min (R / Real.sqrt q) (1 / μ) *
        Real.log (Real.exp 1 / q)) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by rw [regimeLowerSampleConst_def]; positivity)).trans hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le
    (by rw [regimeLowerSampleConst_def]; positivity) hn_left
  rw [regimeLowerExponent_def]
  split_ifs with hreg1 hreg2
  · have hmin_eq : min (R / Real.sqrt q) (1 / μ) = R / Real.sqrt q :=
      min_eq_left ((div_le_div_iff₀ hsqrt_q_pos hμ_pos).mpr (by linarith only [hreg1]))
    have hn_I : max (regimeISampleConst0 / (q * μ ^ 2 * R ^ 2))
        ((regimeISampleConst1 / μ ^ 2) *
          Real.exp (regimeISampleConst2 * (R / Real.sqrt q) *
            Real.log (Real.exp 1 / q))) ≤ (n : ℝ) := by
      refine max_le ?_ ?_
      · refine le_trans ?_ hn_left
        rw [regimeISampleConst0_def, regimeLowerSampleConst_def,
          show (3600 / μ ^ 2) * (1 / (q * R ^ 2)) = 3600 / (q * μ ^ 2 * R ^ 2) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      · refine le_trans ?_ hn_right
        rw [hmin_eq, regimeISampleConst1_def, regimeISampleConst2_def, regimeLowerSampleConst_def]
        refine mul_le_mul (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ))
          (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by linarith)
    have hI := regimeI_minimaxRiskHomog_ge hR hμ hq hreg1 hn_I
    have hc_le : regimeLowerRiskConst ≤ regimeIRiskConst := min_le_left _ _
    refine le_trans ?_ hI
    exact mul_le_mul (div_le_div_of_nonneg_right hc_le (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc_le (by positivity)))
      (by positivity) (div_nonneg regimeIRiskConst_pos.le (by positivity))
  · have hgt : Real.sqrt q < R * μ := not_le.mp hreg1
    have hmin_eq : min (R / Real.sqrt q) (1 / μ) = 1 / μ :=
      min_eq_right ((div_le_div_iff₀ hμ_pos hsqrt_q_pos).mpr (by linarith))
    have hn_II := regimesIIAndIII_sample_from_regimeLower hμ_pos hL_ge1 hmin_eq hn_right
    have hII := regimesIIAndIII_minimaxRiskHomog_ge hR hμ hq hgt hn_II
    have hmin_sq : min (R ^ 2 * μ ^ 2) 1 = R ^ 2 * μ ^ 2 :=
      min_eq_left (by nlinarith [mul_pos hR hμ_pos, hreg2])
    rw [hmin_sq, show (1 - q) / q * (R ^ 2 * μ ^ 2) = (1 - q) / q * R ^ 2 * μ ^ 2 by ring] at hII
    have hc0_le : regimeLowerRiskConst ≤ regimesIIAndIIIRiskConst0 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hc1_le : regimeLowerRiskConst ≤ regimesIIAndIIIRiskConst1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlog_nn : 0 ≤ Real.log (1 + (1 - q) / q * R ^ 2 * μ ^ 2) := by
      have hγ : 0 ≤ (1 - q) / q := div_nonneg (sub_nonneg.mpr hq.2) hq_pos.le
      exact Real.log_nonneg (by nlinarith [mul_nonneg (mul_nonneg hγ (sq_nonneg R)) (sq_nonneg μ)])
    refine le_trans ?_ hII
    exact mul_le_mul (div_le_div_of_nonneg_right hc0_le (by positivity))
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1_le hμ_pos.le) hlog_nn))
      (by positivity) (div_nonneg regimesIIAndIIIRiskConst0_pos.le (by positivity))
  · have hgt : Real.sqrt q < R * μ := not_le.mp hreg1
    have hgt1 : 1 < R * μ := not_le.mp hreg2
    have hmin_eq : min (R / Real.sqrt q) (1 / μ) = 1 / μ :=
      min_eq_right ((div_le_div_iff₀ hμ_pos hsqrt_q_pos).mpr (by linarith))
    have hn_III := regimesIIAndIII_sample_from_regimeLower hμ_pos hL_ge1 hmin_eq hn_right
    have hIII := regimesIIAndIII_minimaxRiskHomog_ge hR hμ hq hgt hn_III
    have hmin_sq : min (R ^ 2 * μ ^ 2) 1 = 1 := min_eq_right (by nlinarith)
    have harg : 1 + (1 - q) / q * 1 = 1 / q := by field_simp [hq_pos.ne']; ring
    rw [hmin_sq, harg] at hIII
    have hc0_le : regimeLowerRiskConst ≤ regimesIIAndIIIRiskConst0 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hc1_le : regimeLowerRiskConst ≤ regimesIIAndIIIRiskConst1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlog_nn : 0 ≤ Real.log (1 / q) := Real.log_nonneg ((one_le_div hq_pos).mpr hq.2)
    refine le_trans ?_ hIII
    exact mul_le_mul (div_le_div_of_nonneg_right hc0_le (by positivity))
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1_le hμ_pos.le) hlog_nn))
      (by positivity) (div_nonneg regimesIIAndIIIRiskConst0_pos.le (by positivity))

/-- Existential formulation of the unified three-regime missingness minimax risk lower bound. -/
theorem exists_regime_dependent_lower_bound :
    ∃ c > 0, ∃ C > 0, ∀ {n : ℕ} {R μ q : ℝ},
      0 < R → μ ∈ Set.Ioc (0 : ℝ) (1 / 3) → q ∈ Set.Ioc (0 : ℝ) 1 →
      (C / μ ^ 2) * max (1 / (q * R ^ 2))
        (Real.exp (C * min (R / Real.sqrt q) (1 / μ) * Real.log (Real.exp 1 / q))) ≤ (n : ℝ) →
      (c / ((n : ℝ) * q * μ ^ 2)) * Real.exp (regimeLowerExponent c R μ q) ≤
        minimaxRiskHomog n R μ q :=
  ⟨regimeLowerRiskConst, regimeLowerRiskConst_pos,
   regimeLowerSampleConst, regimeLowerSampleConst_pos,
   fun hR hμ hq hn ↦ regimeDependent_minimaxRiskHomog_ge hR hμ hq hn⟩

end RegimeDependent

/-! ### Master minimax lower bound and two-sided minimax rate optimality -/

section MasterLowerBound

/-- Sample-size threshold function
$\frac{C_0}{\mu^2}\max\bigl\{\frac{\exp(2 c_1 R)}{q R^2},
\exp\bigl(C_1 \min\{\frac{R}{\sqrt{q}}, \frac{1}{\mu}\}\log(e / q)\bigr)\bigr\}$
in the main minimax lower bound. -/
noncomputable def minimaxLowerSampleBound (C₀ C₁ c₁ R μ q : ℝ) : ℝ :=
  (C₀ / μ ^ 2) * max (Real.exp (2 * c₁ * R) / (q * R ^ 2))
    (Real.exp (C₁ * min (R / Real.sqrt q) (1 / μ) * Real.log (Real.exp 1 / q)))

lemma minimaxLowerSampleBound_def (C₀ C₁ c₁ R μ q : ℝ) :
    minimaxLowerSampleBound C₀ C₁ c₁ R μ q =
      (C₀ / μ ^ 2) * max (Real.exp (2 * c₁ * R) / (q * R ^ 2))
        (Real.exp (C₁ * min (R / Real.sqrt q) (1 / μ) * Real.log (Real.exp 1 / q))) := rfl

/-- Universal prefactor sample-size constant $C_0 = 3600 > 0$ in the master minimax lower bound. -/
def minimaxLowerSampleConst0 : ℝ := 3600

lemma minimaxLowerSampleConst0_def : minimaxLowerSampleConst0 = 3600 := rfl

/-- Strict positivity of `minimaxLowerSampleConst0`. -/
theorem minimaxLowerSampleConst0_pos : 0 < minimaxLowerSampleConst0 := by
  norm_num [minimaxLowerSampleConst0_def]

/-- Universal exponential sample-size constant $C_1 = 3600 > 0$ in the master minimax lower
bound. -/
def minimaxLowerSampleConst1 : ℝ := 3600

lemma minimaxLowerSampleConst1_def : minimaxLowerSampleConst1 = 3600 := rfl

/-- Strict positivity of `minimaxLowerSampleConst1`. -/
theorem minimaxLowerSampleConst1_pos : 0 < minimaxLowerSampleConst1 := by
  norm_num [minimaxLowerSampleConst1_def]

/-- Universal prefactor risk constant $c_0 > 0$ in the master minimax lower bound. -/
noncomputable def minimaxLowerConst0 : ℝ := min baselineAssouadConst regimeLowerRiskConst

lemma minimaxLowerConst0_def :
    minimaxLowerConst0 = min baselineAssouadConst regimeLowerRiskConst := rfl

/-- Strict positivity of `minimaxLowerConst0`. -/
theorem minimaxLowerConst0_pos : 0 < minimaxLowerConst0 :=
  lt_min baselineAssouadConst_pos regimeLowerRiskConst_pos

/-- Universal exponent risk constant $c_1 > 0$ in the master minimax lower bound. -/
noncomputable def minimaxLowerConst1 : ℝ := min (1 / 16) (regimeLowerRiskConst / 2)

lemma minimaxLowerConst1_def :
    minimaxLowerConst1 = min (1 / 16) (regimeLowerRiskConst / 2) := rfl

/-- Strict positivity of `minimaxLowerConst1`. -/
theorem minimaxLowerConst1_pos : 0 < minimaxLowerConst1 :=
  lt_min (by norm_num) (half_pos regimeLowerRiskConst_pos)

private lemma simplifiedRegimeExponent_le_regimeLowerExponent {c R μ q : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    simplifiedRegimeExponent c R μ q ≤ regimeLowerExponent c R μ q := by
  rw [simplifiedRegimeExponent_def, regimeLowerExponent_def]
  split_ifs
  · have hlog_le_one : Real.log (2 - q) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by linarith [hq.2] : 0 < 2 - q)
      linarith [hq.1]
    calc c * (R / Real.sqrt q) * Real.log (2 - q)
        ≤ c * (R / Real.sqrt q) * 1 :=
          mul_le_mul_of_nonneg_left hlog_le_one
            (mul_nonneg hc (div_nonneg hR (Real.sqrt_nonneg q)))
      _ = c * (R / Real.sqrt q) := mul_one _
  · exact le_rfl
  · exact le_rfl

private lemma simplifiedRegimeExponent_mul_left (a b R μ q : ℝ) :
    simplifiedRegimeExponent (a * b) R μ q = a * simplifiedRegimeExponent b R μ q := by
  rw [simplifiedRegimeExponent_def, simplifiedRegimeExponent_def]
  split_ifs <;> ring

/-- Master homogeneous-MCAR minimax risk lower bound across all three regimes of
$(R\mu, \sqrt{q}, 1)$ with explicit universal constants: for $R > 0$, $\mu \in (0, 1 / 3]$, and
$q \in (0, 1]$, whenever $n$ satisfies `minimaxLowerSampleBound`,
$$\mathfrak{R}_n(R, \mu, q) \ge \frac{c_0 e^{c_1 R}}{n q \mu^2}
  \exp(\mathrm{simplifiedRegimeExponent}(c_1, R, \mu, q)).$$ -/
theorem minimaxRiskHomog_ge_three_regimes {n : ℕ} {R μ q : ℝ}
    (hR : 0 < R) (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hn : minimaxLowerSampleBound minimaxLowerSampleConst0 minimaxLowerSampleConst1
        minimaxLowerConst1 R μ q ≤ (n : ℝ)) :
    (minimaxLowerConst0 * Real.exp (minimaxLowerConst1 * R) / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp (simplifiedRegimeExponent minimaxLowerConst1 R μ q) ≤
      minimaxRiskHomog n R μ q := by
  have hμ_pos : 0 < μ := hμ.1
  have hq_pos : 0 < q := hq.1
  have hc0_pos := minimaxLowerConst0_pos
  have hc1_pos := minimaxLowerConst1_pos
  rw [minimaxLowerSampleBound_def] at hn
  have hn_left : (minimaxLowerSampleConst0 / μ ^ 2) *
      (Real.exp (2 * minimaxLowerConst1 * R) / (q * R ^ 2)) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by rw [minimaxLowerSampleConst0_def]; positivity)).trans hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le
    (by rw [minimaxLowerSampleConst0_def]; positivity) hn_left
  have hbase_final : (minimaxLowerConst0 / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp (2 * minimaxLowerConst1 * R) ≤ minimaxRiskHomog n R μ q := by
    have hbase := baselineAssouad_minimaxRiskHomog_ge
      (Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)) hR hμ hq
    have h2c1_le_quarter : 2 * minimaxLowerConst1 * R ≤ R / 4 := by
      have hc1_le : minimaxLowerConst1 ≤ 1 / 16 := min_le_left _ _
      nlinarith only [hc1_le, hR]
    have hexp_le_R2 : Real.exp (2 * minimaxLowerConst1 * R) / ((n : ℝ) * q * μ ^ 2) ≤ R ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : 0 < q * R ^ 2)).mp
        (show Real.exp (2 * minimaxLowerConst1 * R) / (q * R ^ 2) ≤ (n : ℝ) * μ ^ 2 from by
          have h1 := (div_le_iff₀ (sq_pos_of_pos hμ_pos)).mp
            (show minimaxLowerSampleConst0 *
                (Real.exp (2 * minimaxLowerConst1 * R) / (q * R ^ 2)) / μ ^ 2 ≤ (n : ℝ) by
              simpa [div_mul_eq_mul_div] using hn_left)
          rw [minimaxLowerSampleConst0_def] at h1
          nlinarith [Real.exp_pos (2 * minimaxLowerConst1 * R), hq_pos, hR])
      linarith
    have hexp_le_quarter : Real.exp (2 * minimaxLowerConst1 * R) / ((n : ℝ) * q * μ ^ 2) ≤
        Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h2c1_le_quarter) (by positivity)
    have hc0_le : minimaxLowerConst0 ≤ baselineAssouadConst := min_le_left _ _
    refine le_trans ?_ hbase
    rw [show (minimaxLowerConst0 / ((n : ℝ) * q * μ ^ 2)) *
        Real.exp (2 * minimaxLowerConst1 * R) =
      minimaxLowerConst0 * (Real.exp (2 * minimaxLowerConst1 * R) / ((n : ℝ) * q * μ ^ 2)) by ring]
    exact mul_le_mul hc0_le (le_min hexp_le_R2 hexp_le_quarter)
      (by positivity) baselineAssouadConst_pos.le
  have hn_prop : (regimeLowerSampleConst / μ ^ 2) *
      max (1 / (q * R ^ 2))
        (Real.exp (regimeLowerSampleConst * min (R / Real.sqrt q) (1 / μ) *
          Real.log (Real.exp 1 / q))) ≤ (n : ℝ) := by
    refine le_trans ?_ hn
    rw [regimeLowerSampleConst_def, minimaxLowerSampleConst0_def, minimaxLowerSampleConst1_def]
    refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by positivity)
    exact div_le_div_of_nonneg_right (Real.one_le_exp (by positivity)) (by positivity)
  have hreg_final : (minimaxLowerConst0 / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp (2 * simplifiedRegimeExponent minimaxLowerConst1 R μ q) ≤
      minimaxRiskHomog n R μ q := by
    have hprop := regimeDependent_minimaxRiskHomog_ge hR hμ hq hn_prop
    have hc0_le : minimaxLowerConst0 ≤ regimeLowerRiskConst := min_le_right _ _
    have h2c1_le : 2 * minimaxLowerConst1 ≤ regimeLowerRiskConst := by
      have h := min_le_right (1 / 16 : ℝ) (regimeLowerRiskConst / 2)
      rw [← minimaxLowerConst1_def] at h
      linarith
    have hexp_arg : 2 * simplifiedRegimeExponent minimaxLowerConst1 R μ q ≤
        regimeLowerExponent regimeLowerRiskConst R μ q := by
      rw [← simplifiedRegimeExponent_mul_left 2 minimaxLowerConst1 R μ q]
      have h1 : simplifiedRegimeExponent (2 * minimaxLowerConst1) R μ q ≤
          simplifiedRegimeExponent regimeLowerRiskConst R μ q := by
        have hmul1 := simplifiedRegimeExponent_mul_left (2 * minimaxLowerConst1) 1 R μ q
        have hmul2 := simplifiedRegimeExponent_mul_left regimeLowerRiskConst 1 R μ q
        rw [mul_one] at hmul1 hmul2
        rw [hmul1, hmul2]
        exact mul_le_mul_of_nonneg_right h2c1_le
          (simplifiedRegimeExponent_nonneg zero_le_one hR.le hμ_pos hq)
      exact h1.trans
        (simplifiedRegimeExponent_le_regimeLowerExponent regimeLowerRiskConst_pos.le hR.le hq)
    refine le_trans ?_ hprop
    exact mul_le_mul (div_le_div_of_nonneg_right hc0_le (by positivity))
      (Real.exp_le_exp.mpr hexp_arg) (by positivity)
      (div_nonneg regimeLowerRiskConst_pos.le (by positivity))
  set lhs := (minimaxLowerConst0 * Real.exp (minimaxLowerConst1 * R) / ((n : ℝ) * q * μ ^ 2)) *
    Real.exp (simplifiedRegimeExponent minimaxLowerConst1 R μ q)
  have hlhs_nn : 0 ≤ lhs := by dsimp [lhs]; positivity
  have hrhs_nn : 0 ≤ minimaxRiskHomog n R μ q := minimaxRiskHomog_nonneg n R μ q
  have hsq : lhs ^ 2 ≤ (minimaxRiskHomog n R μ q) ^ 2 := by
    have hprod_eq : lhs ^ 2 =
        ((minimaxLowerConst0 / ((n : ℝ) * q * μ ^ 2)) *
          Real.exp (2 * minimaxLowerConst1 * R)) *
        ((minimaxLowerConst0 / ((n : ℝ) * q * μ ^ 2)) *
          Real.exp (2 * simplifiedRegimeExponent minimaxLowerConst1 R μ q)) := by
      dsimp [lhs]
      have he1 : Real.exp (2 * minimaxLowerConst1 * R) =
          Real.exp (minimaxLowerConst1 * R) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (2 * simplifiedRegimeExponent minimaxLowerConst1 R μ q) =
          Real.exp (simplifiedRegimeExponent minimaxLowerConst1 R μ q) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [he1, he2]; ring
    rw [hprod_eq, sq (minimaxRiskHomog n R μ q)]
    exact mul_le_mul hbase_final hreg_final (by positivity) hrhs_nn
  nlinarith

/-- Existential master minimax risk lower bound across all three regimes of $(R\mu, \sqrt{q}, 1)$
under homogeneous MCAR covariates. -/
theorem exists_minimaxRiskHomog_lower_bound :
    ∃ c₀ > 0, ∃ c₁ > 0, ∃ C₀ > 0, ∃ C₁ > 0, ∀ {n : ℕ} {R μ q : ℝ},
      0 < R → μ ∈ Set.Ioc (0 : ℝ) (1 / 3) → q ∈ Set.Ioc (0 : ℝ) 1 →
      (C₀ / μ ^ 2) * max (Real.exp (2 * c₁ * R) / (q * R ^ 2))
        (Real.exp (C₁ * min (R / Real.sqrt q) (1 / μ) * Real.log (Real.exp 1 / q))) ≤ (n : ℝ) →
      (c₀ * Real.exp (c₁ * R) / ((n : ℝ) * q * μ ^ 2)) *
        Real.exp (simplifiedRegimeExponent c₁ R μ q) ≤
        minimaxRiskHomog n R μ q :=
  ⟨minimaxLowerConst0, minimaxLowerConst0_pos,
   minimaxLowerConst1, minimaxLowerConst1_pos,
   minimaxLowerSampleConst0, minimaxLowerSampleConst0_pos,
   minimaxLowerSampleConst1, minimaxLowerSampleConst1_pos,
   fun hR hμ hq hn ↦ minimaxRiskHomog_ge_three_regimes hR hμ hq hn⟩

/-- Two-sided minimax rate optimality: up to universal positive constants in the exponents and
prefactors, zero-initialized projected stochastic approximation achieves the minimax risk
$\mathfrak{R}_n(R, \mu, q)$ across all three regimes of $(R\mu, \sqrt{q}, 1)$. -/
theorem exists_minimaxRiskHomog_two_sided_rate :
    ∃ c₀ > 0, ∃ c₁ > 0, ∃ C > 0, ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ {n : ℕ} {R μ q : ℝ},
        0 < R → μ ∈ Set.Ioc (0 : ℝ) (1 / 3) → q ∈ Set.Ioc (0 : ℝ) 1 →
        minimaxLowerSampleBound C₀ C₁ c₁ R μ q ≤ (n : ℝ) →
        (c₀ * Real.exp (c₁ * R) / ((n : ℝ) * q * μ ^ 2)) *
          Real.exp (simplifiedRegimeExponent c₁ R μ q) ≤
          minimaxRiskHomog n R μ q ∧
        minimaxRiskHomog n R μ q ≤
          (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
            Real.exp (simplifiedRegimeExponent C R μ q) ∧
        ∀ {d : ℕ}, 1 ≤ d → ∀ m : ModelIndex d R μ,
          (∫ samples, ‖projSAIterate R μ (fun _ ↦ q) 0 n samples - m.1.2‖ ^ 2
            ∂(iidObservedLaw n m.1.1 m.1.2 (fun _ ↦ q))) ≤
            (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
              Real.exp (simplifiedRegimeExponent C R μ q) := by
  obtain ⟨C, hC_pos, hC_mse⟩ := exists_projSAIterate_mse_homog_simplified
  refine ⟨minimaxLowerConst0, minimaxLowerConst0_pos,
    minimaxLowerConst1, minimaxLowerConst1_pos,
    C, hC_pos,
    minimaxLowerSampleConst0, minimaxLowerSampleConst0_pos,
    minimaxLowerSampleConst1, minimaxLowerSampleConst1_pos, ?_⟩
  intro n R μ q hR hμ hq hn
  have hμ_pos : 0 < μ := hμ.1
  have hq_pos : 0 < q := hq.1
  have hn_left : (minimaxLowerSampleConst0 / μ ^ 2) *
      (Real.exp (2 * minimaxLowerConst1 * R) / (q * R ^ 2)) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (by rw [minimaxLowerSampleConst0_def]; positivity)).trans hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le
    (by rw [minimaxLowerSampleConst0_def]; positivity) hn_left
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hlb := minimaxRiskHomog_ge_three_regimes hR hμ hq hn
  have hmse : ∀ {d : ℕ}, 1 ≤ d → ∀ m : ModelIndex d R μ,
      (∫ samples, ‖projSAIterate R μ (fun _ ↦ q) 0 n samples - m.1.2‖ ^ 2
        ∂(iidObservedLaw n m.1.1 m.1.2 (fun _ ↦ q))) ≤
        (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
          Real.exp (simplifiedRegimeExponent C R μ q) :=
    fun hd m ↦ hC_mse hd hn1 hμ.1 hq m.2.1 m.2.2 (Metric.mem_closedBall_self hR.le)
  have hub : minimaxRiskHomog n R μ q ≤
      (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
        Real.exp (simplifiedRegimeExponent C R μ q) := by
    let B := (4 * Real.exp (2 * R) / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp (simplifiedRegimeExponent C R μ q)
    have hB_nn : 0 ≤ B := by dsimp [B]; have := hq.1; positivity
    refine minimaxRiskHomog_le_of_deterministic_family n R μ q hB_nn
      (fun d ↦ projSAIterate R μ (fun _ ↦ q) 0 n)
      (fun d ↦ measurable_projSAIterate R μ (fun _ ↦ q) 0 n)
      (fun d _ m ↦ ?_) (fun d hd m ↦ hmse hd m)
    let _ := m.2.1.isProb
    exact integrable_norm_projSAIterate_sub_sq hR.le m.1.2 (Metric.mem_closedBall_self hR.le) n
  exact ⟨hlb, hub, hmse⟩

end MasterLowerBound

/-! ### Joint intended-domain non-vacuity across all three regimes -/

section NonVacuity

private lemma exists_witness_of_params {R μ q : ℝ} (hR : 0 < R)
    (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 3)) (hdμ : 4 * μ ≤ 1)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ (n : ℕ) (m : ModelIndex 4 R μ),
      ‖m.1.2‖ = R ∧
      minimaxLowerSampleBound minimaxLowerSampleConst0 minimaxLowerSampleConst1
        minimaxLowerConst1 R μ q ≤ (n : ℝ) ∧
      0 < minimaxRiskHomog n R μ q := by
  obtain ⟨P_X, hP_X⟩ := exists_isCovariateLaw_of_dim_mul_mu_le_one (by decide : 1 ≤ 4)
    (by simpa using hdμ)
  let θStar : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 R
  have hnorm : ‖θStar‖ = R := by simp [θStar, abs_of_pos hR]
  have hmem : θStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) R := by
    simp [Metric.mem_closedBall, dist_zero_right, hnorm]
  let m : ModelIndex 4 R μ := ⟨(P_X, θStar), hP_X, hmem⟩
  let B := minimaxLowerSampleBound minimaxLowerSampleConst0 minimaxLowerSampleConst1
    minimaxLowerConst1 R μ q
  let n : ℕ := Nat.ceil B + 1
  have hn : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ _)
  have hlb := minimaxRiskHomog_ge_three_regimes hR hμ hq hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.succ_pos _
  have hpos_lb : 0 < (minimaxLowerConst0 * Real.exp (minimaxLowerConst1 * R) /
      ((n : ℝ) * q * μ ^ 2)) * Real.exp (simplifiedRegimeExponent minimaxLowerConst1 R μ q) := by
    have := minimaxLowerConst0_pos
    have hμ_pos := hμ.1
    have hq_pos := hq.1
    positivity
  exact ⟨n, m, hnorm, hn, hpos_lb.trans_le hlb⟩

/-- Concrete non-degenerate joint witness in dimension $d = 4$ with strict missingness
$q \in (0, 1)$ and boundary signal $\|\theta^\star\|_2 = R > 0$ satisfying all hypotheses of the
master minimax lower bound and projected SA upper bound in Regime I ($R\mu \le \sqrt{q}$). -/
theorem exists_nondegenerate_witness_regime_I :
    ∃ (n : ℕ) (R μ q : ℝ) (m : ModelIndex 4 R μ),
      0 < R ∧ μ ∈ Set.Ioc (0 : ℝ) (1 / 3) ∧ q ∈ Set.Ioc (0 : ℝ) 1 ∧ q < 1 ∧
      R * μ ≤ Real.sqrt q ∧ ‖m.1.2‖ = R ∧
      minimaxLowerSampleBound minimaxLowerSampleConst0 minimaxLowerSampleConst1
        minimaxLowerConst1 R μ q ≤ (n : ℝ) ∧
      0 < minimaxRiskHomog n R μ q := by
  have hreg : (1 : ℝ) * (1 / 4 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 * (1 / 4))]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨n, m, hm, hn, hpos⟩ := exists_witness_of_params
    (R := 1) (μ := 1 / 4) (q := 1 / 2)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨n, 1, 1 / 4, 1 / 2, m, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, hreg, hm, hn, hpos⟩

/-- Concrete non-degenerate joint witness in dimension $d = 4$ with strict missingness
$q \in (0, 1)$ and boundary signal $\|\theta^\star\|_2 = R > 0$ satisfying all hypotheses of the
master minimax lower bound and projected SA upper bound in Regime II ($\sqrt{q} < R\mu \le 1$). -/
theorem exists_nondegenerate_witness_regime_II :
    ∃ (n : ℕ) (R μ q : ℝ) (m : ModelIndex 4 R μ),
      0 < R ∧ μ ∈ Set.Ioc (0 : ℝ) (1 / 3) ∧ q ∈ Set.Ioc (0 : ℝ) 1 ∧ q < 1 ∧
      Real.sqrt q < R * μ ∧ R * μ ≤ 1 ∧ ‖m.1.2‖ = R ∧
      minimaxLowerSampleBound minimaxLowerSampleConst0 minimaxLowerSampleConst1
        minimaxLowerConst1 R μ q ≤ (n : ℝ) ∧
      0 < minimaxRiskHomog n R μ q := by
  have hreg_lo : Real.sqrt (1 / 16 : ℝ) < (2 : ℝ) * (1 / 4 : ℝ) := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨n, m, hm, hn, hpos⟩ := exists_witness_of_params
    (R := 2) (μ := 1 / 4) (q := 1 / 16)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨n, 2, 1 / 4, 1 / 16, m, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, hreg_lo, by norm_num, hm, hn, hpos⟩

/-- Concrete non-degenerate joint witness in dimension $d = 4$ with strict missingness
$q \in (0, 1)$ and boundary signal $\|\theta^\star\|_2 = R > 0$ satisfying all hypotheses of the
master minimax lower bound and projected SA upper bound in Regime III ($R\mu > 1$). -/
theorem exists_nondegenerate_witness_regime_III :
    ∃ (n : ℕ) (R μ q : ℝ) (m : ModelIndex 4 R μ),
      0 < R ∧ μ ∈ Set.Ioc (0 : ℝ) (1 / 3) ∧ q ∈ Set.Ioc (0 : ℝ) 1 ∧ q < 1 ∧
      1 < R * μ ∧ ‖m.1.2‖ = R ∧
      minimaxLowerSampleBound minimaxLowerSampleConst0 minimaxLowerSampleConst1
        minimaxLowerConst1 R μ q ≤ (n : ℝ) ∧
      0 < minimaxRiskHomog n R μ q := by
  obtain ⟨n, m, hm, hn, hpos⟩ := exists_witness_of_params
    (R := 8) (μ := 1 / 4) (q := 1 / 2)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩
  exact ⟨n, 8, 1 / 4, 1 / 2, m, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hm, hn, hpos⟩

end NonVacuity

end Papers.arxiv_2610_07292
