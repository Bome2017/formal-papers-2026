module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Birthday Estimators Are
   Uniformly Optimal for Renyi Entropy", arXiv:2610.28581 (v1),
   https://arxiv.org/abs/2610.28581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import Papers.arxiv_2610_28581.BirthdayEstimator

/-!
# One-Sided Sub-Gamma Moment Bound and Collision Count Deletion Sensitivity

Formalization of Section 4.1.1 (Lemma 6 `\label{thm:subg_1side_moment}` and its centering remark)
and Section 4.1.2 (the smoothed collision root $F = (\widehat{C}_d + 4^d)^{1/d}$, leave-one-out
deletion sensitivity $\Delta_i = \widehat{C}_d - \widehat{C}_d^{(-i)}$, and local and total
sensitivity bounds) of Maciej Skórski,
*Birthday Estimators Are Uniformly Optimal for Rényi Entropy* (`arXiv:2610.28581v1`).

## Main declarations

- Section 4.1.1 (One-sided sub-gamma moment bound and remark):
  - `Papers.arxiv_2610_28581.integrable_of_subg_mgf`: exponential integrability on $[0, 1/c)$ for
    $W \ge 0$ guarantees Bochner integrability of $W$ and $W^q$ for all $q \ge 1$.
  - `Papers.arxiv_2610_28581.subg_one_side_moment_bound` and
    `Papers.arxiv_2610_28581.HasSubGammaMGF.rpow_integral_rpow_le`: one-sided sub-gamma $L^q$
    moment bound $\|W\|_q \le (\mu + c q + \sqrt{(\mu - c q)^2 + 2 v q}) / 2$ for nonnegative
    random variables $W \ge 0$ with mean $\mu = \mathbb{E}[W]$.
  - `Papers.arxiv_2610_28581.subg_one_side_moment_bound_add_div` and
    `Papers.arxiv_2610_28581.HasSubGammaMGF.rpow_integral_rpow_le_add_div`: remark bound
    $\|W\|_q \le \mu + \frac{v q}{2(\mu - c q)}$ when $\mu > c q$.
- Section 4.1.2 (Smoothed collision root and deletion sensitivity):
  - `Papers.arxiv_2610_28581.smoothedCollisionRoot`: smoothed collision root
    $F(X) = (\widehat{C}_d(X) + 4^d)^{1/d}$, together with
    `four_le_smoothedCollisionRoot`, `smoothedCollisionRoot_le_add_four`,
    `sampleCollisionCount_rpow_le_smoothedCollisionRoot`, and
    `smoothedCollisionRoot_sub_four_le_sampleCollisionCount_rpow`.
  - `Papers.arxiv_2610_28581.symbolCountLOO`,
    `Papers.arxiv_2610_28581.sampleCollisionCountLOO`,
    `Papers.arxiv_2610_28581.smoothedCollisionRootLOO`, and
    `Papers.arxiv_2610_28581.deletionSensitivity`: leave-one-out counts, collision statistics,
    smoothed roots, and deletion sensitivity $\Delta_i = \widehat{C}_d - \widehat{C}_d^{(-i)}$.
  - `Papers.arxiv_2610_28581.deletionSensitivity_eq_choose_pred`,
    `Papers.arxiv_2610_28581.deletionSensitivity_le_half_add_four_pow`,
    `Papers.arxiv_2610_28581.deletionSensitivity_pow_le`,
    `Papers.arxiv_2610_28581.deletionSensitivity_le_exp_mul_rpow`,
    `Papers.arxiv_2610_28581.deletionSensitivity_le_exp_mul_smoothedCollisionRoot_pow`, and
    `Papers.arxiv_2610_28581.sum_deletionSensitivity_eq`: exact combinatorial formula, low/high
    count bound, local sensitivity bounds, and total sensitivity identity
    $\sum_i \Delta_i = d \widehat{C}_d$.
  - `Papers.arxiv_2610_28581.smoothedCollisionRoot_sub_loo_nonneg`,
    `Papers.arxiv_2610_28581.smoothedCollisionRoot_sub_loo_le_div`,
    `Papers.arxiv_2610_28581.smoothedCollisionRoot_sub_loo_le`, and
    `Papers.arxiv_2610_28581.sum_smoothedCollisionRoot_sub_loo_le`: local and total sensitivity
    bounds for the smoothed root $F$.

## Source correspondence

In `main.tex`:
- Lemma 6 (`\label{thm:subg_1side_moment}`, lines 301–323) and Remark (lines 325–329):
  `integrable_of_subg_mgf`, `subg_one_side_moment_bound`,
  `HasSubGammaMGF.rpow_integral_rpow_le`, `subg_one_side_moment_bound_add_div`,
  `HasSubGammaMGF.rpow_integral_rpow_le_add_div`.
- Section 4.1 sensitivity analysis (lines 338–388):
  `smoothedCollisionRoot`, `symbolCountLOO`, `sampleCollisionCountLOO`,
  `smoothedCollisionRootLOO`, `deletionSensitivity`, `deletionSensitivity_eq_choose_pred`,
  `deletionSensitivity_le_half_add_four_pow`, `deletionSensitivity_pow_le`,
  `deletionSensitivity_le_exp_mul_rpow`,
  `deletionSensitivity_le_exp_mul_smoothedCollisionRoot_pow`, `sum_deletionSensitivity_eq`,
  `smoothedCollisionRoot_sub_loo_le_div`, `smoothedCollisionRoot_sub_loo_le`,
  `sum_smoothedCollisionRoot_sub_loo_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_28581

variable {α : Type*}

/-! ### Section 4.1.1: One-sided sub-gamma moment bound -/

private lemma rpow_le_mul_exp_of_nonneg {x B q : ℝ} (hx : 0 ≤ x) (hB : 0 < B) (hq : 0 ≤ q) :
    x ^ q ≤ B ^ q * Real.exp (-q) * Real.exp ((q / B) * x) := by
  have hu_nn : 0 ≤ x / B := div_nonneg hx hB.le
  have hu_le : x / B ≤ Real.exp (x / B - 1) := by linarith [Real.add_one_le_exp (x / B - 1)]
  have hrpow : (x / B) ^ q ≤ (Real.exp (x / B - 1)) ^ q := Real.rpow_le_rpow hu_nn hu_le hq
  have hexp_rpow : (Real.exp (x / B - 1)) ^ q = Real.exp (-q) * Real.exp ((q / B) * x) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    congr 1; ring
  have hx_eq : x ^ q = B ^ q * (x / B) ^ q := by
    rw [← Real.mul_rpow hB.le hu_nn, mul_div_cancel₀ _ hB.ne']
  rw [hx_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hrpow.trans_eq hexp_rpow) (Real.rpow_nonneg hB.le q)

private lemma aemeasurable_of_integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} {lam μ : ℝ} (hlam : 0 < lam)
    (hint : Integrable (fun ω ↦ Real.exp (lam * (W ω - μ))) P) :
    AEMeasurable W P := by
  have heq : W = fun ω ↦ Real.log (Real.exp (lam * (W ω - μ))) / lam + μ := by
    ext ω
    rw [Real.log_exp, mul_div_cancel_left₀ _ hlam.ne', sub_add_cancel]
  rw [heq]
  exact ((Real.measurable_log.div_const lam).add_const μ).comp_aemeasurable
    hint.aemeasurable

/-- If $W \ge 0$ has finite exponential moments near $0$, then $W$ is Bochner integrable. -/
theorem integrable_of_subg_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {c : ℝ} (hW_nn : ∀ ω, 0 ≤ W ω) (hc : 0 < c)
    (hexp_int : ∀ lam : ℝ, 0 ≤ lam → lam < 1 / c →
      Integrable (fun ω ↦ Real.exp (lam * (W ω - ∫ y, W y ∂P))) P) :
    Integrable W P := by
  set μ : ℝ := ∫ y, W y ∂P
  set lam₀ : ℝ := 1 / (2 * c)
  have hlam₀_pos : 0 < lam₀ := by positivity
  have hlam₀_lt : lam₀ < 1 / c := by
    rw [div_lt_div_iff₀ (by positivity) hc]; nlinarith
  have hint_c := hexp_int lam₀ hlam₀_pos.le hlam₀_lt
  have hW_meas : AEStronglyMeasurable W P :=
    (aemeasurable_of_integrable_exp_mul hlam₀_pos hint_c).aestronglyMeasurable
  have hshift : (fun ω ↦ Real.exp (lam₀ * W ω)) =
      fun ω ↦ Real.exp (lam₀ * μ) * Real.exp (lam₀ * (W ω - μ)) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  have hint_W : Integrable (fun ω ↦ Real.exp (lam₀ * W ω)) P := by
    rw [hshift]; exact hint_c.const_mul _
  refine (hint_W.const_mul lam₀⁻¹).mono' hW_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hW_nn ω)]
  have h1 : lam₀ * W ω ≤ Real.exp (lam₀ * W ω) := by linarith [Real.add_one_le_exp (lam₀ * W ω)]
  calc
    W ω = lam₀⁻¹ * (lam₀ * W ω) := by field_simp [hlam₀_pos.ne']
    _ ≤ lam₀⁻¹ * Real.exp (lam₀ * W ω) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **One-sided sub-gamma moment bound**: if $W \ge 0$ on a probability space $(\Omega, P)$ with
$\mu = \mathbb{E}[W]$ and parameters $v, c > 0$ satisfies
$\log \mathbb{E}[e^{\lambda (W - \mu)}] \le \frac{v \lambda^2}{2(1 - c \lambda)}$ for all
$0 \le \lambda < 1 / c$, then for every $q \ge 1$,
$(\mathbb{E}[W^q])^{1/q} \le \frac{\mu + c q + \sqrt{(\mu - c q)^2 + 2 v q}}{2}$. -/
theorem subg_one_side_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {v c q : ℝ}
    (hW_nn : ∀ ω, 0 ≤ W ω) (hv : 0 < v) (hc : 0 < c) (hq : 1 ≤ q)
    (hexp_int : ∀ lam : ℝ, 0 ≤ lam → lam < 1 / c →
      Integrable (fun ω ↦ Real.exp (lam * (W ω - ∫ y, W y ∂P))) P)
    (hcgf : ∀ lam : ℝ, 0 ≤ lam → lam < 1 / c →
      Real.log (∫ ω, Real.exp (lam * (W ω - ∫ y, W y ∂P)) ∂P) ≤
        v * lam ^ 2 / (2 * (1 - c * lam))) :
    (∫ ω, (W ω) ^ q ∂P) ^ (1 / q) ≤
      ((∫ y, W y ∂P) + c * q + √(((∫ y, W y ∂P) - c * q) ^ 2 + 2 * v * q)) / 2 := by
  set μ : ℝ := ∫ y, W y ∂P
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  set S : ℝ := √((μ - c * q) ^ 2 + 2 * v * q)
  set B : ℝ := (μ + c * q + S) / 2
  have hrad_pos : 0 < (μ - c * q) ^ 2 + 2 * v * q := by positivity
  have hS_sq : S ^ 2 = (μ - c * q) ^ 2 + 2 * v * q := Real.sq_sqrt hrad_pos.le
  have hcq_sub_lt_S : c * q - μ < S := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    rw [hS_sq]
    have : 0 < 2 * v * q := by positivity
    linarith
  have hcq_lt_B : c * q < B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := (mul_pos hc hq_pos).trans hcq_lt_B
  have hB_quad : (B - μ) * (B - c * q) = v * q / 2 := by
    have h1 : B - μ = (S - (μ - c * q)) / 2 := by dsimp only [B]; ring
    have h2 : B - c * q = (S + (μ - c * q)) / 2 := by dsimp only [B]; ring
    rw [h1, h2]
    calc ((S - (μ - c * q)) / 2) * ((S + (μ - c * q)) / 2)
        = (S ^ 2 - (μ - c * q) ^ 2) / 4 := by ring
      _ = v * q / 2 := by rw [hS_sq]; ring
  set lam : ℝ := q / B
  have hlam_pos : 0 < lam := div_pos hq_pos hB_pos
  have hlam_lt : lam < 1 / c := by
    rw [div_lt_div_iff₀ hB_pos hc, one_mul, mul_comm]; exact hcq_lt_B
  have h1_sub : 1 - c * lam = (B - c * q) / B := by dsimp only [lam]; field_simp [hB_pos.ne']
  have hBcq_pos : 0 < B - c * q := sub_pos.mpr hcq_lt_B
  have hint_c : Integrable (fun ω ↦ Real.exp (lam * (W ω - μ))) P :=
    hexp_int lam hlam_pos.le hlam_lt
  have hE_pos : 0 < ∫ ω, Real.exp (lam * (W ω - μ)) ∂P := integral_exp_pos hint_c
  have hE_le : ∫ ω, Real.exp (lam * (W ω - μ)) ∂P ≤
      Real.exp (v * lam ^ 2 / (2 * (1 - c * lam))) := by
    rw [← Real.exp_log hE_pos]
    exact Real.exp_le_exp.mpr (hcgf lam hlam_pos.le hlam_lt)
  have hshift : (fun ω ↦ Real.exp (lam * W ω)) =
      fun ω ↦ Real.exp (lam * μ) * Real.exp (lam * (W ω - μ)) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  have hint_W : Integrable (fun ω ↦ Real.exp (lam * W ω)) P := by
    rw [hshift]; exact hint_c.const_mul _
  have hWq_int : Integrable (fun ω ↦ (W ω) ^ q) P := by
    have hW_aem : AEMeasurable W P := aemeasurable_of_integrable_exp_mul hlam_pos hint_c
    have hWq_aesm : AEStronglyMeasurable (fun ω ↦ (W ω) ^ q) P :=
      (hW_aem.pow_const q).aestronglyMeasurable
    refine (hint_W.const_mul (B ^ q * Real.exp (-q))).mono' hWq_aesm
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW_nn ω) q)]
    exact rpow_le_mul_exp_of_nonneg (hW_nn ω) hB_pos hq_pos.le
  have hterm : v * lam ^ 2 / (2 * (1 - c * lam)) = q - lam * μ := by
    have hden_pos : 0 < 2 * (1 - c * lam) := by rw [h1_sub]; positivity
    rw [div_eq_iff hden_pos.ne', h1_sub]
    dsimp only [lam]
    have h1 : (q - q / B * μ) * (2 * ((B - c * q) / B)) =
        (2 * q / B ^ 2) * ((B - μ) * (B - c * q)) := by
      field_simp [hB_pos.ne']
    rw [h1, hB_quad]
    field_simp [hB_pos.ne']
  have hEW_le : ∫ ω, Real.exp (lam * W ω) ∂P ≤ Real.exp q := by
    rw [hshift, integral_const_mul]
    calc Real.exp (lam * μ) * ∫ ω, Real.exp (lam * (W ω - μ)) ∂P
        ≤ Real.exp (lam * μ) * Real.exp (v * lam ^ 2 / (2 * (1 - c * lam))) :=
          mul_le_mul_of_nonneg_left hE_le (Real.exp_nonneg _)
      _ = Real.exp q := by rw [← Real.exp_add, hterm, add_sub_cancel]
  have hWq_le : ∫ ω, (W ω) ^ q ∂P ≤ B ^ q := by
    have hmono := integral_mono hWq_int (hint_W.const_mul (B ^ q * Real.exp (-q)))
      fun ω ↦ rpow_le_mul_exp_of_nonneg (hW_nn ω) hB_pos hq_pos.le
    rw [integral_const_mul] at hmono
    refine hmono.trans ?_
    calc B ^ q * Real.exp (-q) * ∫ ω, Real.exp (lam * W ω) ∂P
        ≤ B ^ q * Real.exp (-q) * Real.exp q :=
          mul_le_mul_of_nonneg_left hEW_le (by positivity)
      _ = B ^ q := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hrpow := Real.rpow_le_rpow (z := 1 / q)
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hW_nn ω) q)
    hWq_le (one_div_nonneg.mpr hq_pos.le)
  rwa [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow

/-- `HasSubGammaMGF` wrapper for `subg_one_side_moment_bound`. -/
theorem HasSubGammaMGF.rpow_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {v c : ℝ≥0} {q : ℝ}
    (hsg : HasSubGammaMGF (fun ω ↦ W ω - ∫ y, W y ∂P) v c P)
    (hW_nn : ∀ ω, 0 ≤ W ω) (hv : 0 < v) (hc : 0 < c) (hq : 1 ≤ q) :
    (∫ ω, (W ω) ^ q ∂P) ^ (1 / q) ≤
      ((∫ y, W y ∂P) + (c : ℝ) * q +
        √(((∫ y, W y ∂P) - (c : ℝ) * q) ^ 2 + 2 * (v : ℝ) * q)) / 2 := by
  have hv' : (0 : ℝ) < (v : ℝ) := hv
  have hc' : (0 : ℝ) < (c : ℝ) := hc
  refine subg_one_side_moment_bound hW_nn hv' hc' hq
    (fun lam hlam hlt ↦ hsg.integrable_exp_mul hlam ((lt_div_iff₀' hc').mp hlt))
    (fun lam hlam hlt ↦ hsg.cgf_le hlam ((lt_div_iff₀' hc').mp hlt))

/-- **Centering remark for the one-sided sub-gamma moment bound**: when $\mu > c q$,
$(\mathbb{E}[W^q])^{1/q} \le \mu + \frac{v q}{2(\mu - c q)}$. -/
theorem subg_one_side_moment_bound_add_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {v c q : ℝ}
    (hW_nn : ∀ ω, 0 ≤ W ω) (hv : 0 < v) (hc : 0 < c) (hq : 1 ≤ q)
    (hμ : c * q < ∫ y, W y ∂P)
    (hexp_int : ∀ lam : ℝ, 0 ≤ lam → lam < 1 / c →
      Integrable (fun ω ↦ Real.exp (lam * (W ω - ∫ y, W y ∂P))) P)
    (hcgf : ∀ lam : ℝ, 0 ≤ lam → lam < 1 / c →
      Real.log (∫ ω, Real.exp (lam * (W ω - ∫ y, W y ∂P)) ∂P) ≤
        v * lam ^ 2 / (2 * (1 - c * lam))) :
    (∫ ω, (W ω) ^ q ∂P) ^ (1 / q) ≤
      (∫ y, W y ∂P) + v * q / (2 * ((∫ y, W y ∂P) - c * q)) := by
  have hmom := subg_one_side_moment_bound hW_nn hv hc hq hexp_int hcgf
  set μ : ℝ := ∫ y, W y ∂P
  have hd : 0 < μ - c * q := sub_pos.mpr hμ
  have hsqrt : √((μ - c * q) ^ 2 + 2 * v * q) ≤ (μ - c * q) + v * q / (μ - c * q) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hcross : 2 * (μ - c * q) * (v * q / (μ - c * q)) = 2 * v * q := by
      field_simp [hd.ne']
    nlinarith [sq_nonneg (v * q / (μ - c * q))]
  refine hmom.trans ?_
  calc
    (μ + c * q + √((μ - c * q) ^ 2 + 2 * v * q)) / 2
      ≤ (μ + c * q + ((μ - c * q) + v * q / (μ - c * q))) / 2 := by linarith
    _ = μ + v * q / (2 * (μ - c * q)) := by field_simp [hd.ne']; ring

/-- `HasSubGammaMGF` wrapper for `subg_one_side_moment_bound_add_div`. -/
theorem HasSubGammaMGF.rpow_integral_rpow_le_add_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {v c : ℝ≥0} {q : ℝ}
    (hsg : HasSubGammaMGF (fun ω ↦ W ω - ∫ y, W y ∂P) v c P)
    (hW_nn : ∀ ω, 0 ≤ W ω) (hv : 0 < v) (hc : 0 < c) (hq : 1 ≤ q)
    (hμ : (c : ℝ) * q < ∫ y, W y ∂P) :
    (∫ ω, (W ω) ^ q ∂P) ^ (1 / q) ≤
      (∫ y, W y ∂P) + (v : ℝ) * q / (2 * ((∫ y, W y ∂P) - (c : ℝ) * q)) := by
  have hv' : (0 : ℝ) < (v : ℝ) := hv
  have hc' : (0 : ℝ) < (c : ℝ) := hc
  exact subg_one_side_moment_bound_add_div hW_nn hv' hc' hq hμ
    (fun lam hlam hlt ↦ hsg.integrable_exp_mul hlam ((lt_div_iff₀' hc').mp hlt))
    (fun lam hlam hlt ↦ hsg.cgf_le hlam ((lt_div_iff₀' hc').mp hlt))

/-! ### Section 4.1.2: Smoothed collision root and deletion sensitivity -/

private lemma add_pow_le_pow_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {d : ℕ} (hd : 1 ≤ d) :
    u ^ d + v ^ d ≤ (u + v) ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hstep := mul_le_mul_of_nonneg_left (ih hm1) (add_nonneg hu hv)
    have hcross : 0 ≤ u * v ^ (m + 1) + v * u ^ (m + 1) := by positivity
    calc u ^ (m + 1 + 1) + v ^ (m + 1 + 1)
        ≤ (u + v) * (u ^ (m + 1) + v ^ (m + 1)) := by
          rw [pow_succ' u (m + 1), pow_succ' v (m + 1)]; linarith
      _ ≤ (u + v) * (u + v) ^ (m + 1) := hstep
      _ = (u + v) ^ (m + 1 + 1) := (pow_succ' (u + v) (m + 1)).symm

/-- Subadditivity of $t \mapsto t^{1/d}$ on $[0, \infty)$ for integer $d \ge 1$. -/
lemma rpow_one_div_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {d : ℕ} (hd : 1 ≤ d) :
    (a + b) ^ (1 / (d : ℝ)) ≤ a ^ (1 / (d : ℝ)) + b ^ (1 / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u : ℝ := a ^ (1 / (d : ℝ))
  set v : ℝ := b ^ (1 / (d : ℝ))
  have hu : 0 ≤ u := Real.rpow_nonneg ha _
  have hv : 0 ≤ v := Real.rpow_nonneg hb _
  have hud : u ^ d = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, one_div_mul_cancel hd0, Real.rpow_one]
  have hvd : v ^ d = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, one_div_mul_cancel hd0, Real.rpow_one]
  have hpow : a + b ≤ (u + v) ^ d := by rw [← hud, ← hvd]; exact add_pow_le_pow_add hu hv hd
  have hrpow := Real.rpow_le_rpow (z := 1 / (d : ℝ)) (add_nonneg ha hb) hpow (by positivity)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg hu hv), mul_one_div_cancel hd0,
    Real.rpow_one] at hrpow

/-- Smoothed collision root $F(X) = (\widehat{C}_d(X) + 4^d)^{1/d}$. -/
def smoothedCollisionRoot [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ)
    (X : Fin n → α) : ℝ :=
  (sampleCollisionCount d X + (4 : ℝ) ^ d) ^ (1 / (d : ℝ))

/-- Definitional unfolding of `smoothedCollisionRoot d X`. -/
lemma smoothedCollisionRoot_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    smoothedCollisionRoot d X = (sampleCollisionCount d X + (4 : ℝ) ^ d) ^ (1 / (d : ℝ)) := by rfl

/-- The smoothed collision root $F(X)$ is nonnegative. -/
lemma smoothedCollisionRoot_nonneg [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    0 ≤ smoothedCollisionRoot d X :=
  Real.rpow_nonneg (add_nonneg (sampleCollisionCount_nonneg d X) (by positivity)) _

/-- The smoothed collision root $F(X)$ is strictly positive. -/
lemma smoothedCollisionRoot_pos [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (X : Fin n → α) :
    0 < smoothedCollisionRoot d X :=
  Real.rpow_pos_of_pos
    (add_pos_of_nonneg_of_pos (sampleCollisionCount_nonneg d X) (by positivity)) _

/-- For $d \ge 1$, $F(X)^d = \widehat{C}_d(X) + 4^d$ in real powers. -/
lemma smoothedCollisionRoot_rpow_natCast [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → α) :
    (smoothedCollisionRoot d X) ^ (d : ℝ) = sampleCollisionCount d X + (4 : ℝ) ^ d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smoothedCollisionRoot_def,
    ← Real.rpow_mul (add_nonneg (sampleCollisionCount_nonneg d X) (by positivity)),
    one_div_mul_cancel hd0, Real.rpow_one]

/-- For $d \ge 1$, $F(X)^d = \widehat{C}_d(X) + 4^d$ in natural powers. -/
@[simp, grind =]
lemma smoothedCollisionRoot_pow [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → α) :
    (smoothedCollisionRoot d X) ^ d = sampleCollisionCount d X + (4 : ℝ) ^ d := by
  rw [← Real.rpow_natCast, smoothedCollisionRoot_rpow_natCast hd]

/-- For $d \ge 1$, the smoothed collision root satisfies $4 \le F(X)$. -/
theorem four_le_smoothedCollisionRoot [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → α) : (4 : ℝ) ≤ smoothedCollisionRoot d X := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4 : (4 : ℝ) = ((4 : ℝ) ^ d) ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hd0,
      Real.rpow_one]
  rw [h4, smoothedCollisionRoot_def]
  exact Real.rpow_le_rpow (by positivity)
    (le_add_of_nonneg_left (sampleCollisionCount_nonneg d X)) (by positivity)

/-- Upper sandwich $\widehat{C}_d(X)^{1/d} \le F(X)$. -/
theorem sampleCollisionCount_rpow_le_smoothedCollisionRoot [DecidableEq α] [Fintype α] {n : ℕ}
    (d : ℕ) (X : Fin n → α) :
    (sampleCollisionCount d X) ^ (1 / (d : ℝ)) ≤ smoothedCollisionRoot d X := by
  rw [smoothedCollisionRoot_def]
  exact Real.rpow_le_rpow (sampleCollisionCount_nonneg d X)
    (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Lower sandwich $F(X) - 4 \le \widehat{C}_d(X)^{1/d}$ for $d \ge 1$. -/
theorem smoothedCollisionRoot_sub_four_le_sampleCollisionCount_rpow [DecidableEq α] [Fintype α]
    {n d : ℕ} (hd : 1 ≤ d) (X : Fin n → α) :
    smoothedCollisionRoot d X - 4 ≤ (sampleCollisionCount d X) ^ (1 / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle := rpow_one_div_add_le (sampleCollisionCount_nonneg d X)
    (show 0 ≤ (4 : ℝ) ^ d by positivity) hd
  have h4 : ((4 : ℝ) ^ d) ^ (1 / (d : ℝ)) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hd0,
      Real.rpow_one]
  rw [← smoothedCollisionRoot_def, h4] at hle
  linarith

/-- Deterministic sample-size upper bound $F(X) \le n + 4$ for $d \ge 1$. -/
theorem smoothedCollisionRoot_le_add_four [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → α) :
    smoothedCollisionRoot d X ≤ (n : ℝ) + 4 := by
  have hC_le : sampleCollisionCount d X ≤ (n : ℝ) ^ d := by
    calc sampleCollisionCount d X
        = ∑ x : α, ((symbolCount x X).choose d : ℝ) := by rw [sampleCollisionCount_def]
      _ ≤ ∑ x : α, ((symbolCount x X : ℝ) * (n : ℝ) ^ (d - 1)) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rcases Nat.eq_zero_or_pos (symbolCount x X) with h0 | hpos
        · rw [h0, Nat.choose_eq_zero_of_lt hd, Nat.cast_zero, zero_mul]
        · have h1 : ((symbolCount x X).choose d : ℝ) ≤
              (symbolCount x X : ℝ) * ((symbolCount x X - 1).choose (d - 1) : ℝ) := by
            have hmul : (symbolCount x X : ℝ) * ((symbolCount x X - 1).choose (d - 1) : ℝ) =
                (d : ℝ) * ((symbolCount x X).choose d : ℝ) := by
              exact_mod_cast mul_choose_pred_eq_mul_choose hd hpos
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            nlinarith [(Nat.cast_nonneg ((symbolCount x X).choose d) : (0 : ℝ) ≤ _)]
          have h2 := choose_pred_le_pow_div_factorial (symbolCount x X) d
          have hfac : (1 : ℝ) ≤ ((d - 1).factorial : ℝ) :=
            by exact_mod_cast Nat.factorial_pos (d - 1)
          have h3 : (symbolCount x X : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤
              (symbolCount x X : ℝ) ^ (d - 1) :=
            div_le_self (by positivity) hfac
          have h4 : (symbolCount x X : ℝ) ^ (d - 1) ≤ (n : ℝ) ^ (d - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast symbolCount_le x X) _
          exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) (Nat.cast_nonneg _))
      _ = (n : ℝ) ^ d := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_symbolCount_eq,
          ← pow_succ', Nat.sub_add_cancel hd]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow := Real.rpow_le_rpow (z := 1 / (d : ℝ))
    (sampleCollisionCount_nonneg d X) hC_le (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hd0,
    Real.rpow_one] at hrpow
  linarith [smoothedCollisionRoot_sub_four_le_sampleCollisionCount_rpow hd X]

/-- Leave-one-out empirical symbol count
$N_x^{(-i)}(X) = |\{j \in [n] \setminus \{i\} : X_j = x\}|$. -/
def symbolCountLOO [DecidableEq α] {n : ℕ} (i : Fin n) (x : α) (X : Fin n → α) : ℕ :=
  ((Finset.univ.erase i).filter (fun j : Fin n ↦ X j = x)).card

/-- Definitional unfolding of `symbolCountLOO i x X`. -/
lemma symbolCountLOO_def [DecidableEq α] {n : ℕ} (i : Fin n) (x : α) (X : Fin n → α) :
    symbolCountLOO i x X = ((Finset.univ.erase i).filter (fun j : Fin n ↦ X j = x)).card := by
  rfl

/-- Updating coordinate $i$ leaves `symbolCountLOO i x` unchanged. -/
@[simp, grind =]
lemma symbolCountLOO_update [DecidableEq α] {n : ℕ} (i : Fin n) (x : α) (X : Fin n → α) (y : α) :
    symbolCountLOO i x (Function.update X i y) = symbolCountLOO i x X := by
  rw [symbolCountLOO_def, symbolCountLOO_def]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_erase, and_congr_right_iff]
  intro hj; rw [Function.update_of_ne hj.1]

private lemma symbolCount_eq_symbolCountLOO_add_ite [DecidableEq α] {n : ℕ} (i : Fin n) (x : α)
    (X : Fin n → α) :
    symbolCount x X = symbolCountLOO i x X + if X i = x then 1 else 0 := by
  rw [symbolCount_def, symbolCountLOO_def]
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
  rw [Finset.filter_insert]
  split_ifs with hxi
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

private lemma one_le_symbolCount_self [DecidableEq α] {n : ℕ} (i : Fin n) (X : Fin n → α) :
    1 ≤ symbolCount (X i) X := by
  have h := symbolCount_eq_symbolCountLOO_add_ite i (X i) X
  simp only [↓reduceIte] at h
  omega

/-- Leave-one-out sample collision count
$\widehat{C}_d^{(-i)}(X) = \sum_{x \in \alpha} \binom{N_x^{(-i)}(X)}{d}$. -/
def sampleCollisionCountLOO [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) : ℝ :=
  ∑ x : α, ((symbolCountLOO i x X).choose d : ℝ)

/-- Definitional unfolding of `sampleCollisionCountLOO d i X`. -/
lemma sampleCollisionCountLOO_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) :
    sampleCollisionCountLOO d i X = ∑ x : α, ((symbolCountLOO i x X).choose d : ℝ) := by rfl

/-- Updating coordinate $i$ leaves `sampleCollisionCountLOO d i` unchanged. -/
@[simp, grind =]
lemma sampleCollisionCountLOO_update [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) (y : α) :
    sampleCollisionCountLOO d i (Function.update X i y) = sampleCollisionCountLOO d i X := by
  simp [sampleCollisionCountLOO_def]

/-- The leave-one-out collision count $\widehat{C}_d^{(-i)}(X)$ is nonnegative. -/
lemma sampleCollisionCountLOO_nonneg [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) : 0 ≤ sampleCollisionCountLOO d i X :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Leave-one-out smoothed collision root $F^{(-i)}(X) = (\widehat{C}_d^{(-i)}(X) + 4^d)^{1/d}$. -/
def smoothedCollisionRootLOO [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) : ℝ :=
  (sampleCollisionCountLOO d i X + (4 : ℝ) ^ d) ^ (1 / (d : ℝ))

/-- Definitional unfolding of `smoothedCollisionRootLOO d i X`. -/
lemma smoothedCollisionRootLOO_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) :
    smoothedCollisionRootLOO d i X =
      (sampleCollisionCountLOO d i X + (4 : ℝ) ^ d) ^ (1 / (d : ℝ)) := by rfl

/-- Updating coordinate $i$ leaves `smoothedCollisionRootLOO d i` unchanged. -/
@[simp, grind =]
lemma smoothedCollisionRootLOO_update [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) (y : α) :
    smoothedCollisionRootLOO d i (Function.update X i y) = smoothedCollisionRootLOO d i X := by
  simp [smoothedCollisionRootLOO_def]

/-- The leave-one-out smoothed collision root $F^{(-i)}(X)$ is strictly positive. -/
lemma smoothedCollisionRootLOO_pos [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) : 0 < smoothedCollisionRootLOO d i X :=
  Real.rpow_pos_of_pos
    (add_pos_of_nonneg_of_pos (sampleCollisionCountLOO_nonneg d i X) (by positivity)) _

/-- For $d \ge 1$, $F^{(-i)}(X)^d = \widehat{C}_d^{(-i)}(X) + 4^d$ in natural powers. -/
@[simp, grind =]
lemma smoothedCollisionRootLOO_pow [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) :
    (smoothedCollisionRootLOO d i X) ^ d = sampleCollisionCountLOO d i X + (4 : ℝ) ^ d := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [smoothedCollisionRootLOO_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (add_nonneg (sampleCollisionCountLOO_nonneg d i X) (by positivity)),
    one_div_mul_cancel hd0, Real.rpow_one]

/-- Deletion sensitivity $\Delta_i(X) = \widehat{C}_d(X) - \widehat{C}_d^{(-i)}(X)$ of the sample
collision count with respect to the $i$-th observation. -/
def deletionSensitivity [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) : ℝ :=
  sampleCollisionCount d X - sampleCollisionCountLOO d i X

/-- Definitional unfolding of `deletionSensitivity d i X`. -/
lemma deletionSensitivity_def [DecidableEq α] [Fintype α] {n : ℕ} (d : ℕ) (i : Fin n)
    (X : Fin n → α) :
    deletionSensitivity d i X = sampleCollisionCount d X - sampleCollisionCountLOO d i X := by rfl

/-- Exact combinatorial formula for the deletion sensitivity: for $d \ge 1$,
$\Delta_i(X) = \binom{N_{X_i}(X) - 1}{d - 1}$. -/
@[simp, grind =]
theorem deletionSensitivity_eq_choose_pred [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) :
    deletionSensitivity d i X = ((symbolCount (X i) X - 1).choose (d - 1) : ℝ) := by
  rw [deletionSensitivity_def, sampleCollisionCount_def, sampleCollisionCountLOO_def,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single (X i)]
  · have hN : symbolCount (X i) X = symbolCountLOO i (X i) X + 1 := by
      simpa using symbolCount_eq_symbolCountLOO_add_ite i (X i) X
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hd
    rw [hN, hk, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast; ring
  · intro x _ hne
    have hN : symbolCount x X = symbolCountLOO i x X := by
      simpa [hne.symm] using symbolCount_eq_symbolCountLOO_add_ite i x X
    rw [hN, sub_self]
  · intro hmem; exact (hmem (Finset.mem_univ (X i))).elim

/-- For $d \ge 1$, the deletion sensitivity $\Delta_i(X)$ is nonnegative. -/
lemma deletionSensitivity_nonneg [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) : 0 ≤ deletionSensitivity d i X := by
  rw [deletionSensitivity_eq_choose_pred hd]; exact Nat.cast_nonneg _

/-- The deletion sensitivity satisfies $\Delta_i(X) \le \widehat{C}_d(X)$. -/
lemma deletionSensitivity_le_sampleCollisionCount [DecidableEq α] [Fintype α] {n d : ℕ}
    (i : Fin n) (X : Fin n → α) :
    deletionSensitivity d i X ≤ sampleCollisionCount d X := by
  rw [deletionSensitivity_def]; linarith [sampleCollisionCountLOO_nonneg d i X]

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hkn : k < n + 1
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hkn)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Combined low-count ($N_{X_i} < 2 d$) and high-count ($N_{X_i} \ge 2 d$) deletion sensitivity
bound: for $d \ge 1$, $\Delta_i(X) \le (\widehat{C}_d(X) + 4^d) / 2$. -/
theorem deletionSensitivity_le_half_add_four_pow [DecidableEq α] [Fintype α] {n d : ℕ}
    (hd : 1 ≤ d) (i : Fin n) (X : Fin n → α) :
    deletionSensitivity d i X ≤ (sampleCollisionCount d X + (4 : ℝ) ^ d) / 2 := by
  rw [deletionSensitivity_eq_choose_pred hd]
  set N : ℕ := symbolCount (X i) X
  by_cases hN : N < 2 * d
  · have hchoose_le : (N - 1).choose (d - 1) ≤ 2 ^ (2 * d - 1) :=
      (choose_le_two_pow (N - 1) (d - 1)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hreal : ((N - 1).choose (d - 1) : ℝ) ≤ (2 : ℝ) ^ (2 * d - 1) := by
      exact_mod_cast hchoose_le
    have hpow_eq : (2 : ℝ) ^ (2 * d - 1) = (4 : ℝ) ^ d / 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        eq_div_iff (two_ne_zero' ℝ), ← pow_succ, Nat.sub_add_cancel (by omega)]
    linarith [sampleCollisionCount_nonneg d X]
  · push Not at hN
    have hhigh := choose_pred_le_half_choose hd hN
    have hsingle : (N.choose d : ℝ) ≤ sampleCollisionCount d X := by
      rw [sampleCollisionCount_def]
      exact Finset.single_le_sum (f := fun x : α ↦ ((symbolCount x X).choose d : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (X i))
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
    linarith

/-- Local sensitivity power bound: for $d \ge 1$,
$\Delta_i(X)^d \le e^d \widehat{C}_d(X)^{d - 1}$. -/
theorem deletionSensitivity_pow_le [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) :
    (deletionSensitivity d i X) ^ d ≤
      (Real.exp 1) ^ d * (sampleCollisionCount d X) ^ (d - 1) := by
  set N : ℕ := symbolCount (X i) X
  have hN1 : 1 ≤ N := one_le_symbolCount_self i X
  set Δ : ℝ := deletionSensitivity d i X
  have hΔ_eq : Δ = ((N - 1).choose (d - 1) : ℝ) := deletionSensitivity_eq_choose_pred hd i X
  have hΔ_nn : 0 ≤ Δ := deletionSensitivity_nonneg hd i X
  have hNΔ : (N : ℝ) * Δ = (d : ℝ) * (N.choose d : ℝ) := by
    rw [hΔ_eq]; exact_mod_cast mul_choose_pred_eq_mul_choose hd hN1
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_le : Δ ≤ (N : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
    rw [hΔ_eq]; exact choose_pred_le_pow_div_factorial N d
  have hfac_ratio : (d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤ (Real.exp 1) ^ d := by
    have hfac_mul : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
    have hpow_d : (d : ℝ) ^ d = (d : ℝ) * (d : ℝ) ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hdiv_eq : (d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) =
        (d : ℝ) ^ d / (d.factorial : ℝ) := by
      rw [hpow_d, hfac_mul, mul_div_mul_left _ _ hd_pos.ne']
    rw [hdiv_eq, div_le_iff₀ hfac_pos]
    have hstirling := div_exp_pow_le_factorial d
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) d)] at hstirling
    linarith
  have hsingle : (N.choose d : ℝ) ≤ sampleCollisionCount d X := by
    rw [sampleCollisionCount_def]
    exact Finset.single_le_sum (f := fun x : α ↦ ((symbolCount x X).choose d : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (X i))
  calc Δ ^ d = Δ * Δ ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    _ ≤ ((N : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) * Δ ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hΔ_le (pow_nonneg hΔ_nn _)
    _ = ((N : ℝ) * Δ) ^ (d - 1) / ((d - 1).factorial : ℝ) := by
      rw [mul_pow, div_mul_eq_mul_div]
    _ = ((d : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) * (N.choose d : ℝ) ^ (d - 1) := by
      rw [hNΔ, mul_pow, div_mul_eq_mul_div]
    _ ≤ (Real.exp 1) ^ d * (sampleCollisionCount d X) ^ (d - 1) :=
      mul_le_mul hfac_ratio (pow_le_pow_left₀ (Nat.cast_nonneg _) hsingle (d - 1))
        (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Real.exp_nonneg 1) d)

/-- Local sensitivity root bound: for $d \ge 1$,
$\Delta_i(X) \le e \widehat{C}_d(X)^{(d - 1) / d}$. -/
theorem deletionSensitivity_le_exp_mul_rpow [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) :
    deletionSensitivity d i X ≤
      Real.exp 1 * (sampleCollisionCount d X) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΔ_nn : 0 ≤ deletionSensitivity d i X := deletionSensitivity_nonneg hd i X
  have hC_nn : 0 ≤ sampleCollisionCount d X := sampleCollisionCount_nonneg d X
  have hrpow := Real.rpow_le_rpow (z := 1 / (d : ℝ)) (pow_nonneg hΔ_nn d)
    (deletionSensitivity_pow_le hd i X) (by positivity)
  have hlhs : ((deletionSensitivity d i X) ^ d) ^ (1 / (d : ℝ)) = deletionSensitivity d i X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_nn, mul_one_div_cancel hd0, Real.rpow_one]
  have hrhs : ((Real.exp 1) ^ d * (sampleCollisionCount d X) ^ (d - 1)) ^ (1 / (d : ℝ)) =
      Real.exp 1 * (sampleCollisionCount d X) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (pow_nonneg hC_nn _), ← Real.rpow_natCast (Real.exp 1),
      ← Real.rpow_mul (Real.exp_nonneg 1), mul_one_div_cancel hd0, Real.rpow_one,
      ← Real.rpow_natCast (sampleCollisionCount d X), ← Real.rpow_mul hC_nn,
      Nat.cast_sub hd, Nat.cast_one, mul_one_div]
  rwa [hlhs, hrhs] at hrpow

/-- Local sensitivity smoothed-root bound: for $d \ge 1$,
$\Delta_i(X) \le e F(X)^{d - 1}$. -/
theorem deletionSensitivity_le_exp_mul_smoothedCollisionRoot_pow [DecidableEq α] [Fintype α]
    {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) (X : Fin n → α) :
    deletionSensitivity d i X ≤ Real.exp 1 * (smoothedCollisionRoot d X) ^ (d - 1) := by
  have hC_le : sampleCollisionCount d X ≤ (smoothedCollisionRoot d X) ^ d := by
    rw [smoothedCollisionRoot_pow hd]; exact le_add_of_nonneg_right (by positivity)
  have hpow : (deletionSensitivity d i X) ^ d ≤
      (Real.exp 1 * (smoothedCollisionRoot d X) ^ (d - 1)) ^ d := by
    calc (deletionSensitivity d i X) ^ d
        ≤ (Real.exp 1) ^ d * (sampleCollisionCount d X) ^ (d - 1) :=
          deletionSensitivity_pow_le hd i X
      _ ≤ (Real.exp 1) ^ d * ((smoothedCollisionRoot d X) ^ d) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sampleCollisionCount_nonneg d X) hC_le (d - 1)) (by positivity)
      _ = (Real.exp 1 * (smoothedCollisionRoot d X) ^ (d - 1)) ^ d := by
          rw [mul_pow, ← pow_mul, mul_comm d (d - 1), pow_mul]
  exact le_of_pow_le_pow_left₀ (n := d) (by omega)
    (mul_nonneg (Real.exp_nonneg 1) (pow_nonneg (smoothedCollisionRoot_nonneg d X) _)) hpow

/-- Total deletion sensitivity identity: for $d \ge 1$,
$\sum_{i \in [n]} \Delta_i(X) = d \widehat{C}_d(X)$. -/
theorem sum_deletionSensitivity_eq [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → α) :
    ∑ i : Fin n, deletionSensitivity d i X = (d : ℝ) * sampleCollisionCount d X := by
  simp_rw [deletionSensitivity_eq_choose_pred hd]
  have hfiber : ∀ g : α → ℝ, ∑ i : Fin n, g (X i) =
      ∑ x : α, (symbolCount x X : ℝ) * g x := fun g ↦ by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := X)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ X i = x), g (X i) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ X i = x), g x :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← symbolCount_def]
  rw [hfiber (fun x ↦ ((symbolCount x X - 1).choose (d - 1) : ℝ)), sampleCollisionCount_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases Nat.eq_zero_or_pos (symbolCount x X) with h0 | hpos
  · rw [h0, Nat.choose_eq_zero_of_lt hd, Nat.cast_zero, zero_mul, mul_zero]
  · exact_mod_cast mul_choose_pred_eq_mul_choose hd hpos

private lemma mul_pow_pred_sub_le_pow_sub_pow {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * v ^ (d - 1) * (u - v) ≤ u ^ d - v ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hrec := ih hm1
    simp only [Nat.add_sub_cancel] at hrec ⊢
    have huv_pow : 0 ≤ u ^ (m + 1) - v ^ (m + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ hv hvu (m + 1))
    have h1 : v * (u ^ (m + 1) - v ^ (m + 1)) ≤ u * (u ^ (m + 1) - v ^ (m + 1)) :=
      mul_le_mul_of_nonneg_right hvu huv_pow
    have h2 : v * (((m + 1 : ℕ) : ℝ) * v ^ m * (u - v)) ≤ v * (u ^ (m + 1) - v ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hrec hv
    calc ((m + 1 + 1 : ℕ) : ℝ) * v ^ (m + 1) * (u - v)
        = v * (((m + 1 : ℕ) : ℝ) * v ^ m * (u - v)) + v ^ (m + 1) * (u - v) := by
          push_cast; rw [pow_succ' v m]; ring
      _ ≤ u * (u ^ (m + 1) - v ^ (m + 1)) + v ^ (m + 1) * (u - v) := by linarith
      _ = u ^ (m + 1 + 1) - v ^ (m + 1 + 1) := by
          rw [pow_succ' u (m + 1), pow_succ' v (m + 1)]; ring

/-- For $d \ge 1$, the smoothed collision root satisfies $0 \le F(X) - F^{(-i)}(X)$. -/
theorem smoothedCollisionRoot_sub_loo_nonneg [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) :
    0 ≤ smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X := by
  rw [sub_nonneg, smoothedCollisionRoot_def, smoothedCollisionRootLOO_def]
  have hle : sampleCollisionCountLOO d i X ≤ sampleCollisionCount d X := by
    have := deletionSensitivity_nonneg hd i X
    rw [deletionSensitivity_def] at this; linarith
  exact Real.rpow_le_rpow
    (add_nonneg (sampleCollisionCountLOO_nonneg d i X) (by positivity))
    (add_le_add_left hle _) (by positivity)

/-- Pointwise smoothed root sensitivity bound: for $d \ge 1$,
$F(X) - F^{(-i)}(X) \le \frac{2 \Delta_i(X)}{d F(X)^{d - 1}}$. -/
theorem smoothedCollisionRoot_sub_loo_le_div [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) :
    smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X ≤
      2 * deletionSensitivity d i X / ((d : ℝ) * (smoothedCollisionRoot d X) ^ (d - 1)) := by
  set u : ℝ := smoothedCollisionRoot d X
  set v : ℝ := smoothedCollisionRootLOO d i X
  set Δ : ℝ := deletionSensitivity d i X
  have hu_pos : 0 < u := smoothedCollisionRoot_pos d X
  have hv_pos : 0 < v := smoothedCollisionRootLOO_pos d i X
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvu : v ≤ u := sub_nonneg.mp (smoothedCollisionRoot_sub_loo_nonneg hd i X)
  have hud_sub_vd : u ^ d - v ^ d = Δ := by
    dsimp only [u, v, Δ]
    rw [smoothedCollisionRoot_pow hd, smoothedCollisionRootLOO_pow hd, deletionSensitivity_def]
    ring
  have hΔ_half : Δ ≤ u ^ d / 2 := by
    dsimp only [u, Δ]
    rw [smoothedCollisionRoot_pow hd]
    exact deletionSensitivity_le_half_add_four_pow hd i X
  have hud_le : u ^ d ≤ 2 * v ^ d := by linarith
  have hud_eq : u ^ d = u ^ (d - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hvd_eq : v ^ d = v ^ (d - 1) * v := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hupow_le : u ^ (d - 1) ≤ 2 * v ^ (d - 1) := by
    have hmul : u ^ (d - 1) * v ≤ (2 * v ^ (d - 1)) * v := by
      calc u ^ (d - 1) * v
          ≤ u ^ (d - 1) * u := mul_le_mul_of_nonneg_left hvu (pow_nonneg hu_pos.le _)
        _ = u ^ d := hud_eq.symm
        _ ≤ 2 * v ^ d := hud_le
        _ = (2 * v ^ (d - 1)) * v := by rw [hvd_eq]; ring
    exact le_of_mul_le_mul_right hmul hv_pos
  have hconc := mul_pow_pred_sub_le_pow_sub_pow hv_pos.le hvu hd
  rw [hud_sub_vd] at hconc
  rw [le_div_iff₀ (mul_pos hd_pos (pow_pos hu_pos _))]
  calc (u - v) * ((d : ℝ) * u ^ (d - 1))
      = (d : ℝ) * u ^ (d - 1) * (u - v) := by ring
    _ ≤ (d : ℝ) * (2 * v ^ (d - 1)) * (u - v) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hupow_le hd_pos.le) (sub_nonneg.mpr hvu)
    _ = 2 * ((d : ℝ) * v ^ (d - 1) * (u - v)) := by ring
    _ ≤ 2 * Δ := mul_le_mul_of_nonneg_left hconc zero_le_two

/-- Uniform local sensitivity bound for the smoothed collision root: for $d \ge 1$,
$F(X) - F^{(-i)}(X) \le 2 e / d$. -/
theorem smoothedCollisionRoot_sub_loo_le [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (i : Fin n) (X : Fin n → α) :
    smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X ≤ 2 * Real.exp 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF_pos : 0 < (smoothedCollisionRoot d X) ^ (d - 1) :=
    pow_pos (smoothedCollisionRoot_pos d X) (d - 1)
  refine (smoothedCollisionRoot_sub_loo_le_div hd i X).trans ?_
  calc 2 * deletionSensitivity d i X / ((d : ℝ) * (smoothedCollisionRoot d X) ^ (d - 1))
      ≤ 2 * (Real.exp 1 * (smoothedCollisionRoot d X) ^ (d - 1)) /
          ((d : ℝ) * (smoothedCollisionRoot d X) ^ (d - 1)) := by
        gcongr
        exact deletionSensitivity_le_exp_mul_smoothedCollisionRoot_pow hd i X
    _ = 2 * Real.exp 1 / (d : ℝ) := by field_simp [hd_pos.ne', hF_pos.ne']

/-- Total sensitivity bound for the smoothed collision root: for $d \ge 1$,
$\sum_{i \in [n]} (F(X) - F^{(-i)}(X)) \le 2 F(X)$. -/
theorem sum_smoothedCollisionRoot_sub_loo_le [DecidableEq α] [Fintype α] {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → α) :
    ∑ i : Fin n, (smoothedCollisionRoot d X - smoothedCollisionRootLOO d i X) ≤
      2 * smoothedCollisionRoot d X := by
  set F : ℝ := smoothedCollisionRoot d X
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF_pos : 0 < F := smoothedCollisionRoot_pos d X
  have hFpow_pos : 0 < F ^ (d - 1) := pow_pos hF_pos (d - 1)
  have hC_le : sampleCollisionCount d X ≤ F ^ d := by
    dsimp only [F]; rw [smoothedCollisionRoot_pow hd]; exact le_add_of_nonneg_right (by positivity)
  have hFd : F ^ d = F * F ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  calc ∑ i : Fin n, (F - smoothedCollisionRootLOO d i X)
      ≤ ∑ i : Fin n, (2 * deletionSensitivity d i X / ((d : ℝ) * F ^ (d - 1))) :=
        Finset.sum_le_sum fun i _ ↦ smoothedCollisionRoot_sub_loo_le_div hd i X
    _ = (2 * ∑ i : Fin n, deletionSensitivity d i X) / ((d : ℝ) * F ^ (d - 1)) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = (2 * ((d : ℝ) * sampleCollisionCount d X)) / ((d : ℝ) * F ^ (d - 1)) := by
        rw [sum_deletionSensitivity_eq hd]
    _ ≤ (2 * ((d : ℝ) * (F * F ^ (d - 1)))) / ((d : ℝ) * F ^ (d - 1)) := by
        gcongr; rw [← hFd]; exact hC_le
    _ = 2 * F := by field_simp [hd_pos.ne', hFpow_pos.ne']

end Papers.arxiv_2610_28581

end
