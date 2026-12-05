module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "On the Constant and Extremal
   Function for Weighted Hardy Inequality in $L_p$", arXiv:2606.09067,
   https://arxiv.org/abs/2606.09067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2606_09067.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Upper Bound Estimates and Lemma 2.1 for Weighted Hardy Inequalities

Formalization of Section 2 (equations `\eqref{eq200}`–`\eqref{eqI35}`) and Lemma 2.1 from Ivan
Gadjev, *On the Constant and
Extremal Function for Weighted Hardy Inequality in $L_p$* (`arXiv:2606.09067`).

## Main declarations

- `Papers.arxiv_2606_09067.rpow_one_add_lt_div`,
  `Papers.arxiv_2606_09067.rpow_one_add_le_div`: the elementary power-rational inequality
  $(1 + x)^\gamma < \frac{1 + x}{1 + x - \gamma x}$ (`\eqref{eql33}`).
- `Papers.arxiv_2606_09067.upperTestFun_pos`,
  `Papers.arxiv_2606_09067.upperTestFun_pos_of_two_le`,
  `Papers.arxiv_2606_09067.upperTestFun_continuousOn`: positivity and continuity of the auxiliary
  weight $g(x)$ on $[1, b]$.
- `Papers.arxiv_2606_09067.integral_upperTestFun_rpow_q`,
  `Papers.arxiv_2606_09067.integral_upperTestFun_rpow_q_lt`: exact evaluation and upper bound for
  $\int_1^x g(u)^q\,du$.
- `Papers.arxiv_2606_09067.hasDerivAt_weighted_upperTestFun`,
  `Papers.arxiv_2606_09067.hasDerivAt_weighted_upperTestFun_of_two_lt`: differentiation formula
  for $x^\epsilon g(x)^p$.
- `Papers.arxiv_2606_09067.lemma_2_1`, `Papers.arxiv_2606_09067.lemma_2_1_of_two_le`:
  Lemma 2.1 for $p > 2$ and its extension to $p \ge 2$.
- `Papers.arxiv_2606_09067.upperKernel_upperTestFun_le`: pointwise upper bound for the weighted
  Hardy kernel $M(g, t)$ on $(1, b)$.

## Source correspondence

- Equation `\eqref{eql33}`: `rpow_one_add_lt_div`, `rpow_one_add_le_div`.
- Equations `\eqref{eq200}`–`\eqref{eqI35}`: `upperTestFun_pos`, `upperTestFun_continuousOn`,
  `integral_upperTestFun_rpow_q`, `integral_upperTestFun_rpow_q_lt`,
  `upperKernel_upperTestFun_le`.
- Lemma 2.1: `hasDerivAt_weighted_upperTestFun`, `lemma_2_1`,
  `lemma_2_1_of_two_le`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_09067

open MeasureTheory Set Real

public section

/-- Elementary power-rational inequality `\eqref{eql33}`: for $\gamma > 1$ and
$-1 < x < \frac{1}{\gamma - 1}$ with $x \ne 0$, $(1 + x)^\gamma < \frac{1 + x}{1 + x - \gamma x}$.
-/
theorem rpow_one_add_lt_div {x γ : ℝ} (hγ : 1 < γ) (hx1 : -1 < x) (hx2 : x < 1 / (γ - 1))
    (hx0 : x ≠ 0) :
    (1 + x) ^ γ < (1 + x) / (1 + x - γ * x) := by
  have h1x : 0 < 1 + x := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hden : 0 < 1 + x - γ * x := by
    have hlt : x * (γ - 1) < 1 := (lt_div_iff₀ hγ1).mp hx2
    linarith
  set s : ℝ := -x / (1 + x)
  have h1s : 1 + s = (1 + x)⁻¹ := by
    simp only [s]
    field_simp [h1x.ne']
    ring
  have hs1 : -1 ≤ s := by
    have : 0 < 1 + s := by rw [h1s]; positivity
    linarith
  have hs0 : s ≠ 0 := by
    simp only [s, ne_eq, div_eq_zero_iff, neg_eq_zero]
    push Not
    exact ⟨hx0, h1x.ne'⟩
  have hbern := one_add_mul_self_lt_rpow_one_add hs1 hs0 hγ
  have h1γs : 1 + γ * s = (1 + x - γ * x) / (1 + x) := by
    simp only [s]
    field_simp [h1x.ne']
    ring
  have hpow : (1 + s) ^ γ = ((1 + x) ^ γ)⁻¹ := by
    rw [h1s, Real.inv_rpow h1x.le]
  rw [h1γs, hpow] at hbern
  have hpos_lhs : 0 < (1 + x - γ * x) / (1 + x) := div_pos hden h1x
  have hinv := inv_strictAnti₀ hpos_lhs hbern
  rw [inv_div, inv_inv] at hinv
  exact hinv

/-- Non-strict version of `\eqref{eql33}` allowing $x = 0$: for $\gamma > 1$ and
$-1 < x < \frac{1}{\gamma - 1}$, $(1 + x)^\gamma \le \frac{1 + x}{1 + x - \gamma x}$. -/
theorem rpow_one_add_le_div {x γ : ℝ} (hγ : 1 < γ) (hx1 : -1 < x) (hx2 : x < 1 / (γ - 1)) :
    (1 + x) ^ γ ≤ (1 + x) / (1 + x - γ * x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · exact le_of_lt (rpow_one_add_lt_div hγ hx1 hx2 hx0)

private lemma etaParam_pos {b p : ℝ} (hb : 1 < b) (hp : 2 ≤ p) : 0 < etaParam b p := by
  rw [etaParam_def]
  exact div_pos (upperAngle_pos hp) (Real.log_pos hb)

private lemma etaParam_mul_log_mem_Icc {b p x : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    etaParam b p * Real.log x ∈ Icc 0 (Real.pi / 2) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hη : 0 < etaParam b p := etaParam_pos hb hp
  refine ⟨mul_nonneg hη.le (Real.log_nonneg hx1), ?_⟩
  calc
    etaParam b p * Real.log x ≤ etaParam b p * Real.log b :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hxb) hη.le
    _ = upperAngle p := by
      rw [etaParam_def, div_mul_cancel₀ _ hlogb.ne']
    _ ≤ Real.pi / 2 := upperAngle_le_pi_div_two p

private lemma etaParam_mul_log_lt_pi_div_two {b p x : ℝ} (hb : 1 < b) (hp : 2 < p)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    etaParam b p * Real.log x < Real.pi / 2 := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hη : 0 < etaParam b p := etaParam_pos hb hp.le
  calc
    etaParam b p * Real.log x ≤ etaParam b p * Real.log b :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hxb) hη.le
    _ = upperAngle p := by
      rw [etaParam_def, div_mul_cancel₀ _ hlogb.ne']
    _ = Real.arctan (1 / Real.sqrt (2 * (p - 2))) := upperAngle_of_two_lt hp
    _ < Real.pi / 2 := Real.arctan_lt_pi_div_two _

private lemma etaParam_mul_log_lt_pi_div_two_of_two_le {b p x : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxb : x < b) :
    etaParam b p * Real.log x < Real.pi / 2 := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hη : 0 < etaParam b p := etaParam_pos hb hp
  calc
    etaParam b p * Real.log x < etaParam b p * Real.log b :=
      mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) hxb) hη
    _ = upperAngle p := by
      rw [etaParam_def, div_mul_cancel₀ _ hlogb.ne']
    _ ≤ Real.pi / 2 := upperAngle_le_pi_div_two p

private lemma cos_etaParam_mul_log_pos {b p x : ℝ} (hb : 1 < b) (hp : 2 < p)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    0 < Real.cos (etaParam b p * Real.log x) := by
  have hmem := etaParam_mul_log_mem_Icc hb hp.le hx1 hxb
  have hlt := etaParam_mul_log_lt_pi_div_two hb hp hx1 hxb
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.1], hlt⟩

private lemma cos_etaParam_mul_log_pos_of_two_le {b p x : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxb : x < b) :
    0 < Real.cos (etaParam b p * Real.log x) := by
  have hmem := etaParam_mul_log_mem_Icc hb hp hx1 hxb.le
  have hlt := etaParam_mul_log_lt_pi_div_two_of_two_le hb hp hx1 hxb
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hmem.1], hlt⟩

private lemma cos_etaParam_mul_log_nonneg {b p x : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    0 ≤ Real.cos (etaParam b p * Real.log x) := by
  have hmem := etaParam_mul_log_mem_Icc hb hp hx1 hxb
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩

/-- Positivity of $g(x)$ on $[1, b]$ for $p > 2$. -/
theorem upperTestFun_pos {b p ε x : ℝ} (hb : 1 < b) (hp : 2 < p) (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    0 < upperTestFun b p ε x := by
  rw [upperTestFun_def]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (cos_etaParam_mul_log_pos hb hp hx1 hxb) _)

/-- Positivity of $g(x)$ on $[1, b)$ for all $p \ge 2$ (including $p = 2$, where $g(b) = 0$). -/
theorem upperTestFun_pos_of_two_le {b p ε x : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxb : x < b) :
    0 < upperTestFun b p ε x := by
  rw [upperTestFun_def]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (cos_etaParam_mul_log_pos_of_two_le hb hp hx1 hxb) _)

private lemma upperTestFun_nonneg {b p ε x : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    0 ≤ upperTestFun b p ε x := by
  rw [upperTestFun_def]
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (cos_etaParam_mul_log_nonneg hb hp hx1 hxb) _)

/-- Continuity of $g(x)$ on $[1, b]$ for all $p \ge 2$. -/
theorem upperTestFun_continuousOn {b p ε : ℝ} (hp : 2 ≤ p) :
    ContinuousOn (upperTestFun b p ε) (Icc 1 b) := by
  have hq : 0 ≤ (p - 1) / p := div_nonneg (by linarith) (by linarith)
  have hlog : ContinuousOn (fun x => Real.cos (etaParam b p * Real.log x)) (Icc 1 b) := by
    refine Real.continuous_cos.comp_continuousOn (continuousOn_const.mul ?_)
    exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (by linarith [hx.1]))
  have h1 : ContinuousOn (fun x => x ^ (-(1 + ε) / (p * (p / (p - 1))))) (Icc 1 b) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (by dsimp; linarith [hx.1])))
  have h2 : ContinuousOn (fun x => (Real.cos (etaParam b p * Real.log x)) ^ ((p - 1) / p))
      (Icc 1 b) :=
    hlog.rpow_const (fun _ _ => Or.inr hq)
  have heq : upperTestFun b p ε =
      fun x => x ^ (-(1 + ε) / (p * (p / (p - 1)))) *
        (Real.cos (etaParam b p * Real.log x)) ^ ((p - 1) / p) :=
    funext (upperTestFun_def b p ε)
  rw [heq]
  exact h1.mul h2

private lemma upperTestFun_rpow_q_eq {b p ε u : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ u) (hxb : u ≤ b) :
    (upperTestFun b p ε u) ^ (p / (p - 1)) =
      u ^ ((betaParam p ε)⁻¹ - 1) * Real.cos (etaParam b p * Real.log u) := by
  have hu : 0 < u := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hcos : 0 ≤ Real.cos (etaParam b p * Real.log u) :=
    cos_etaParam_mul_log_nonneg hb hp hx1 hxb
  rw [upperTestFun_def, Real.mul_rpow (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hcos _),
    ← Real.rpow_mul hu.le, ← Real.rpow_mul hcos]
  have hexp1 : -(1 + ε) / (p * (p / (p - 1))) * (p / (p - 1)) = (betaParam p ε)⁻¹ - 1 := by
    rw [inv_betaParam hp0]
    field_simp [hp0, hp1]
    ring
  have hexp2 : (p - 1) / p * (p / (p - 1)) = 1 := by
    field_simp [hp0, hp1]
  rw [hexp1, hexp2, Real.rpow_one]

private lemma hasDerivAt_upperTestFun_primitive {b p ε u : ℝ} (hp : 1 < p) (hε : ε < p - 1)
    (hu : 0 < u) :
    HasDerivAt
      (fun t => (betaParam p ε / (1 + etaParam b p ^ 2 * betaParam p ε ^ 2)) *
        (t ^ ((betaParam p ε)⁻¹) *
          (Real.cos (etaParam b p * Real.log t) +
            etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log t)) - 1))
      (u ^ ((betaParam p ε)⁻¹ - 1) * Real.cos (etaParam b p * Real.log u)) u := by
  set β := betaParam p ε
  set η := etaParam b p
  have hβ : 0 < β := betaParam_pos hp hε
  have hden : 1 + η ^ 2 * β ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ β⁻¹) (β⁻¹ * u ^ (β⁻¹ - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hlog : HasDerivAt (fun t : ℝ => η * Real.log t) (η * u⁻¹) u :=
    (Real.hasDerivAt_log hu.ne').const_mul η
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (η * Real.log t))
      (-Real.sin (η * Real.log u) * (η * u⁻¹)) u :=
    hlog.cos
  have hsin : HasDerivAt (fun t : ℝ => η * β * Real.sin (η * Real.log t))
      (η * β * (Real.cos (η * Real.log u) * (η * u⁻¹))) u :=
    hlog.sin.const_mul (η * β)
  have htrig := hcos.add hsin
  have hprod := (h1.mul htrig).sub_const (1 : ℝ)
  have hall := hprod.const_mul (β / (1 + η ^ 2 * β ^ 2))
  convert hall using 1
  have hu_pow : u ^ β⁻¹ * u⁻¹ = u ^ (β⁻¹ - 1) := by
    rw [← Real.rpow_neg_one u, ← Real.rpow_add hu, sub_eq_add_neg]
  calc
    u ^ (β⁻¹ - 1) * Real.cos (η * Real.log u)
      = (β / (1 + η ^ 2 * β ^ 2)) *
          (u ^ (β⁻¹ - 1) * ((1 + η ^ 2 * β ^ 2) / β * Real.cos (η * Real.log u))) := by
          field_simp [hβ.ne', hden]
    _ = (β / (1 + η ^ 2 * β ^ 2)) *
          (β⁻¹ * u ^ (β⁻¹ - 1) * (Real.cos (η * Real.log u) + η * β * Real.sin (η * Real.log u)) +
            u ^ β⁻¹ * u⁻¹ *
              (-Real.sin (η * Real.log u) * η + η * β * (Real.cos (η * Real.log u) * η))) := by
          rw [hu_pow]
          congr 1
          field_simp [hβ.ne']
          ring
    _ = (β / (1 + η ^ 2 * β ^ 2)) *
          (β⁻¹ * u ^ (β⁻¹ - 1) * (Real.cos (η * Real.log u) + η * β * Real.sin (η * Real.log u)) +
            u ^ β⁻¹ * (-Real.sin (η * Real.log u) * (η * u⁻¹) +
              η * β * (Real.cos (η * Real.log u) * (η * u⁻¹)))) := by
          congr 1
          ring

/-- Exact evaluation of $\int_1^x g(u)^q\,du$ from Section 2 (line 357). -/
theorem integral_upperTestFun_rpow_q {b p ε x : ℝ} (hb : 1 < b) (hp : 2 ≤ p) (hε : ε < p - 1)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    ∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1)) =
      (betaParam p ε / (1 + etaParam b p ^ 2 * betaParam p ε ^ 2)) *
        (x ^ ((betaParam p ε)⁻¹) *
          (Real.cos (etaParam b p * Real.log x) +
            etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log x)) - 1) := by
  let F : ℝ → ℝ := fun t =>
    (betaParam p ε / (1 + etaParam b p ^ 2 * betaParam p ε ^ 2)) *
      (t ^ ((betaParam p ε)⁻¹) *
        (Real.cos (etaParam b p * Real.log t) +
          etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log t)) - 1)
  have hF_cont : ContinuousOn F (Icc 1 x) := by
    have h1 : ContinuousOn (fun t : ℝ => t ^ ((betaParam p ε)⁻¹)) (Icc 1 x) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (by dsimp; linarith [ht.1])))
    have hlog : ContinuousOn (fun t : ℝ => etaParam b p * Real.log t) (Icc 1 x) :=
      continuousOn_const.mul
        (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1])))
    have htrig : ContinuousOn
        (fun t : ℝ => Real.cos (etaParam b p * Real.log t) +
          etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log t)) (Icc 1 x) :=
      (Real.continuous_cos.comp_continuousOn hlog).add
        (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hlog))
    exact continuousOn_const.mul ((h1.mul htrig).sub continuousOn_const)
  have hg_cont : ContinuousOn (fun u => (upperTestFun b p ε u) ^ (p / (p - 1))) (Icc 1 x) :=
    ((upperTestFun_continuousOn hp).mono (Icc_subset_Icc_right hxb)).rpow_const
      (fun _ _ => Or.inr (div_nonneg (by linarith) (by linarith)))
  have hderiv : ∀ u ∈ Ioo 1 x, HasDerivAt F ((upperTestFun b p ε u) ^ (p / (p - 1))) u := by
    intro u hu
    rw [upperTestFun_rpow_q_eq hb hp hu.1.le (hu.2.le.trans hxb)]
    exact hasDerivAt_upperTestFun_primitive (by linarith) hε (by linarith [hu.1])
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1 hF_cont hderiv
      (hg_cont.intervalIntegrable_of_Icc hx1)]
  have hF1 : F 1 = 0 := by
    simp [F, Real.log_one, Real.cos_zero, Real.sin_zero]
  rw [hF1, sub_zero]

/-- Strict upper bound on $\int_1^x g(u)^q\,du$ for $1 < x \le b$ from Section 2 (line 358). -/
theorem integral_upperTestFun_rpow_q_lt {b p ε x : ℝ} (hb : 1 < b) (hp : 2 ≤ p) (hε : ε < p - 1)
    (hx1 : 1 < x) (hxb : x ≤ b) :
    ∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1)) <
      (betaParam p ε / (1 + etaParam b p ^ 2 * betaParam p ε ^ 2)) *
        (x ^ ((betaParam p ε)⁻¹) *
          (Real.cos (etaParam b p * Real.log x) +
            etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log x))) := by
  rw [integral_upperTestFun_rpow_q hb hp hε hx1.le hxb, mul_sub_one]
  have hβ : 0 < betaParam p ε := betaParam_pos (by linarith) hε
  have hpref : 0 < betaParam p ε / (1 + etaParam b p ^ 2 * betaParam p ε ^ 2) := by positivity
  linarith

private lemma hasDerivAt_weighted_upperTestFun_of_cos_pos {b p ε x : ℝ} (hp : 2 ≤ p)
    (hx : 0 < x) (hcos_pos : 0 < Real.cos (etaParam b p * Real.log x)) :
    HasDerivAt (fun t => t ^ ε * (upperTestFun b p ε t) ^ p)
      (-((Real.cos (etaParam b p * Real.log x)) ^ (p - 2) / x ^ (1 + (betaParam p ε)⁻¹)) *
        (etaParam b p * (p - 1) * Real.sin (etaParam b p * Real.log x) +
          (betaParam p ε)⁻¹ * Real.cos (etaParam b p * Real.log x))) x := by
  set β := betaParam p ε
  set η := etaParam b p
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hcont_cos : ContinuousAt (fun t => Real.cos (η * Real.log t)) x :=
    (Real.continuous_cos.continuousAt).comp
      (continuousAt_const.mul (Real.continuousAt_log hx.ne'))
  have hev : (fun t => t ^ ε * (upperTestFun b p ε t) ^ p) =ᶠ[nhds x]
      (fun t => t ^ (-β⁻¹) * (Real.cos (η * Real.log t)) ^ (p - 1)) := by
    have hnhds : ∀ᶠ t in nhds x, 0 < t ∧ 0 < Real.cos (η * Real.log t) :=
      (eventually_gt_nhds hx).and (hcont_cos.eventually (eventually_gt_nhds hcos_pos))
    filter_upwards [hnhds] with t ⟨ht, hct⟩
    rw [upperTestFun_def, Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hct.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul hct.le, ← mul_assoc, ← Real.rpow_add ht]
    have hexp1 : ε + -(1 + ε) / (p * (p / (p - 1))) * p = -β⁻¹ := by
      simp only [β]
      rw [inv_betaParam hp0]
      field_simp [hp0, hp1]
      ring
    have hexp2 : (p - 1) / p * p = p - 1 := div_mul_cancel₀ _ hp0
    rw [hexp1, hexp2]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-β⁻¹)) ((-β⁻¹) * x ^ (-β⁻¹ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hlog : HasDerivAt (fun t : ℝ => η * Real.log t) (η * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul η
  have hcos_d : HasDerivAt (fun t : ℝ => Real.cos (η * Real.log t))
      (-Real.sin (η * Real.log x) * (η * x⁻¹)) x :=
    hlog.cos
  have h2 : HasDerivAt (fun t : ℝ => (Real.cos (η * Real.log t)) ^ (p - 1))
      (-Real.sin (η * Real.log x) * (η * x⁻¹) * (p - 1) *
        (Real.cos (η * Real.log x)) ^ (p - 1 - 1)) x :=
    hcos_d.rpow_const (Or.inl hcos_pos.ne')
  convert h1.mul h2 using 1
  have hx_pow : x ^ (-β⁻¹ - 1) = (x ^ (1 + β⁻¹))⁻¹ := by
    rw [← Real.rpow_neg hx.le]
    congr 1
    ring
  have hx_pow2 : x ^ (-β⁻¹) * x⁻¹ = (x ^ (1 + β⁻¹))⁻¹ := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, ← Real.rpow_neg hx.le]
    congr 1
    ring
  have hcos_pow : (Real.cos (η * Real.log x)) ^ (p - 1) =
      (Real.cos (η * Real.log x)) ^ (p - 2) * Real.cos (η * Real.log x) := by
    have : p - 1 = (p - 2) + 1 := by ring
    rw [this, Real.rpow_add_one hcos_pos.ne']
  have hp12 : p - 1 - 1 = p - 2 := by ring
  rw [hx_pow, hcos_pow, hp12]
  calc
    -((Real.cos (η * Real.log x)) ^ (p - 2) / x ^ (1 + β⁻¹)) *
        (η * (p - 1) * Real.sin (η * Real.log x) + β⁻¹ * Real.cos (η * Real.log x))
      = (-β⁻¹) * (x ^ (1 + β⁻¹))⁻¹ *
          ((Real.cos (η * Real.log x)) ^ (p - 2) * Real.cos (η * Real.log x)) +
        (x ^ (1 + β⁻¹))⁻¹ * ((p - 1) * (Real.cos (η * Real.log x)) ^ (p - 2) *
          (-Real.sin (η * Real.log x) * η)) := by
          rw [div_eq_mul_inv]
          ring
    _ = (-β⁻¹) * (x ^ (1 + β⁻¹))⁻¹ *
          ((Real.cos (η * Real.log x)) ^ (p - 2) * Real.cos (η * Real.log x)) +
        x ^ (-β⁻¹) * (-Real.sin (η * Real.log x) * (η * x⁻¹) * (p - 1) *
          (Real.cos (η * Real.log x)) ^ (p - 2)) := by
          rw [← hx_pow2]
          ring

/-- Differentiation formula for $x^\epsilon g(x)^p$ on $[1, b)$ for all $p \ge 2$ (line 428). -/
theorem hasDerivAt_weighted_upperTestFun {b p ε x : ℝ} (hb : 1 < b) (hp : 2 ≤ p)
    (hx1 : 1 ≤ x) (hxb : x < b) :
    HasDerivAt (fun t => t ^ ε * (upperTestFun b p ε t) ^ p)
      (-((Real.cos (etaParam b p * Real.log x)) ^ (p - 2) / x ^ (1 + (betaParam p ε)⁻¹)) *
        (etaParam b p * (p - 1) * Real.sin (etaParam b p * Real.log x) +
          (betaParam p ε)⁻¹ * Real.cos (etaParam b p * Real.log x))) x :=
  hasDerivAt_weighted_upperTestFun_of_cos_pos hp (by linarith)
    (cos_etaParam_mul_log_pos_of_two_le hb hp hx1 hxb)

/-- Differentiation formula for $x^\epsilon g(x)^p$ on all of $[1, b]$ when $p > 2$. -/
theorem hasDerivAt_weighted_upperTestFun_of_two_lt {b p ε x : ℝ} (hb : 1 < b) (hp : 2 < p)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    HasDerivAt (fun t => t ^ ε * (upperTestFun b p ε t) ^ p)
      (-((Real.cos (etaParam b p * Real.log x)) ^ (p - 2) / x ^ (1 + (betaParam p ε)⁻¹)) *
        (etaParam b p * (p - 1) * Real.sin (etaParam b p * Real.log x) +
          (betaParam p ε)⁻¹ * Real.cos (etaParam b p * Real.log x))) x :=
  hasDerivAt_weighted_upperTestFun_of_cos_pos hp.le (by linarith)
    (cos_etaParam_mul_log_pos hb hp hx1 hxb)

/-- Lemma 2.1: for $b > 1$, $p > 2$, $\epsilon < p - 1$,
$1 \le x \le b$, and $c = \frac{p - 1}{2}\beta^2$, the pointwise kernel differential inequality
`\eqref{eqI32}` holds. -/
theorem lemma_2_1 {b p ε x : ℝ} (hb : 1 < b) (hp : 2 < p) (hε : ε < p - 1)
    (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    let c := ((p - 1) / 2) * betaParam p ε ^ 2
    ((Real.cos (etaParam b p * Real.log x) +
        etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log x)) /
      (1 + etaParam b p ^ 2 * betaParam p ε ^ 2)) ^ (p - 1) ≤
    -betaParam p ε * (1 + c * etaParam b p ^ 2)⁻¹ * x ^ (1 + (betaParam p ε)⁻¹) *
      (-((Real.cos (etaParam b p * Real.log x)) ^ (p - 2) / x ^ (1 + (betaParam p ε)⁻¹)) *
        (etaParam b p * (p - 1) * Real.sin (etaParam b p * Real.log x) +
          (betaParam p ε)⁻¹ * Real.cos (etaParam b p * Real.log x))) := by
  intro c
  set β := betaParam p ε
  set η := etaParam b p
  set θ := η * Real.log x
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hβ : 0 < β := betaParam_pos (by linarith) hε
  have hη : 0 < η := etaParam_pos hb hp.le
  have hx : 0 < x := by linarith
  have hxp : 0 < x ^ (1 + β⁻¹) := Real.rpow_pos_of_pos hx _
  have hθ_nonneg : 0 ≤ θ := by
    change 0 ≤ etaParam b p * Real.log x
    exact (etaParam_mul_log_mem_Icc hb hp.le hx1 hxb).1
  have hcos : 0 < Real.cos θ := cos_etaParam_mul_log_pos hb hp hx1 hxb
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_mem_Icc ⟨(etaParam_mul_log_mem_Icc hb hp.le hx1 hxb).1,
      by linarith [Real.pi_pos, (etaParam_mul_log_mem_Icc hb hp.le hx1 hxb).2]⟩
  set y : ℝ := Real.tan θ
  have hy_nonneg : 0 ≤ y := by
    change 0 ≤ Real.tan θ
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin hcos.le
  have hy_le : y ≤ 1 / Real.sqrt (2 * (p - 2)) := by
    have hlogb : 0 < Real.log b := Real.log_pos hb
    have hθ_le : θ ≤ Real.arctan (1 / Real.sqrt (2 * (p - 2))) := by
      calc
        θ = η * Real.log x := rfl
        _ ≤ η * Real.log b := mul_le_mul_of_nonneg_left (Real.log_le_log hx hxb) hη.le
        _ = upperAngle p := by
          dsimp only [η]
          rw [etaParam_def, div_mul_cancel₀ _ hlogb.ne']
        _ = Real.arctan (1 / Real.sqrt (2 * (p - 2))) := upperAngle_of_two_lt hp
    have htan_le : Real.tan θ ≤ Real.tan (Real.arctan (1 / Real.sqrt (2 * (p - 2)))) := by
      rcases eq_or_lt_of_le hθ_le with h_eq | h_lt
      · rw [h_eq]
      · exact le_of_lt
          (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ_nonneg (Real.arctan_lt_pi_div_two _) h_lt)
    change Real.tan θ ≤ _
    rwa [Real.tan_arctan] at htan_le
  have hy_lt_bound : y < (1 + (p - 1) * η ^ 2 * β ^ 2) / ((p - 2) * η * β) := by
    have hsq : 0 < Real.sqrt (2 * (p - 2)) := Real.sqrt_pos.mpr (by positivity)
    have hstep1 : 1 / Real.sqrt (2 * (p - 2)) < 2 * Real.sqrt (p - 1) / (p - 2) := by
      have hrhs : 0 < 2 * Real.sqrt (p - 1) / (p - 2) := by positivity
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt (2 * (p - 2))),
        ← Real.sqrt_sq hrhs.le]
      apply Real.sqrt_lt_sqrt (by positivity)
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow,
        Real.sq_sqrt (by linarith)]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hstep2 : 2 * Real.sqrt (p - 1) / (p - 2) ≤
        (1 + (p - 1) * η ^ 2 * β ^ 2) / ((p - 2) * η * β) := by
      have hden_pos : 0 < (p - 2) * η * β := by positivity
      rw [div_le_div_iff₀ hp2 hden_pos]
      have hamgm : 0 ≤ (1 - η * β * Real.sqrt (p - 1)) ^ 2 := sq_nonneg _
      have hexp : (1 - η * β * Real.sqrt (p - 1)) ^ 2 =
          1 - 2 * Real.sqrt (p - 1) * (η * β) + Real.sqrt (p - 1) ^ 2 * η ^ 2 * β ^ 2 := by ring
      have hsq1 : Real.sqrt (p - 1) ^ 2 = p - 1 := Real.sq_sqrt (by linarith)
      rw [hexp, hsq1] at hamgm
      have hbound : 2 * Real.sqrt (p - 1) * (η * β) ≤ 1 + (p - 1) * η ^ 2 * β ^ 2 := by linarith
      calc
        2 * Real.sqrt (p - 1) * ((p - 2) * η * β)
          = (2 * Real.sqrt (p - 1) * (η * β)) * (p - 2) := by ring
        _ ≤ (1 + (p - 1) * η ^ 2 * β ^ 2) * (p - 2) :=
          mul_le_mul_of_nonneg_right hbound hp2.le
    exact lt_of_le_of_lt hy_le (lt_of_lt_of_le hstep1 hstep2)
  set w : ℝ := η * β * (y - η * β) / (1 + η ^ 2 * β ^ 2)
  have hden0 : 0 < 1 + η ^ 2 * β ^ 2 := by positivity
  have h1w : 1 + w = (1 + η * β * y) / (1 + η ^ 2 * β ^ 2) := by
    simp only [w]
    field_simp [hden0.ne']
    ring
  have hw1 : -1 < w := by
    have : 0 < 1 + w := by rw [h1w]; positivity
    linarith
  have hp11 : (p - 1) - 1 = p - 2 := by ring
  have hw2 : w < 1 / ((p - 1) - 1) := by
    rw [hp11]
    have hden_pos : 0 < (p - 2) * η * β := by positivity
    have hmult : y * ((p - 2) * η * β) < 1 + (p - 1) * η ^ 2 * β ^ 2 :=
      (lt_div_iff₀ hden_pos).mp hy_lt_bound
    simp only [w]
    rw [div_lt_div_iff₀ hden0 hp2]
    nlinarith
  have hrpow := rpow_one_add_le_div (by linarith : 1 < p - 1) hw1 hw2
  have h1w_sub : 1 + w - (p - 1) * w =
      (1 - (p - 2) * η * β * y + (p - 1) * η ^ 2 * β ^ 2) / (1 + η ^ 2 * β ^ 2) := by
    simp only [w]
    field_simp [hden0.ne']
    ring
  have hD1 : 0 < 1 - (p - 2) * η * β * y + (p - 1) * η ^ 2 * β ^ 2 := by
    have : 0 < 1 + w - (p - 1) * w := by
      have hw2' : w < 1 / (p - 2) := by rwa [hp11] at hw2
      have hpos_prod : 0 < (p - 2) * (1 / (p - 2) - w) := mul_pos hp2 (sub_pos.mpr hw2')
      have hsimp : (p - 2) * (1 / (p - 2) - w) = 1 + w - (p - 1) * w := by
        field_simp [hp2.ne']
        ring
      linarith
    rw [h1w_sub] at this
    exact (div_pos_iff_of_pos_right hden0).mp this
  have hrat : (1 + w) / (1 + w - (p - 1) * w) =
      (1 + η * β * y) / (1 - (p - 2) * η * β * y + (p - 1) * η ^ 2 * β ^ 2) := by
    rw [h1w_sub, h1w, div_div_div_cancel_right₀ hden0.ne']
  rw [hrat, h1w] at hrpow
  have hc_nonneg : 0 ≤ c := mul_nonneg (by linarith) (sq_nonneg _)
  have hD2 : 0 < 1 + c * η ^ 2 := by positivity
  have hpoly : (1 + η * β * y) / (1 - (p - 2) * η * β * y + (p - 1) * η ^ 2 * β ^ 2) ≤
      (1 + η * β * (p - 1) * y) / (1 + c * η ^ 2) := by
    rw [div_le_div_iff₀ hD1 hD2]
    have hy2 : y ^ 2 ≤ 1 / (2 * (p - 2)) := by
      calc
        y ^ 2 ≤ (1 / Real.sqrt (2 * (p - 2))) ^ 2 :=
          pow_le_pow_left₀ hy_nonneg hy_le 2
        _ = 1 / (2 * (p - 2)) := by
          rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have hquad : (p - 1) * (p - 2) * β ^ 2 * y ^ 2 ≤ ((p - 1) / 2) * β ^ 2 := by
      have h1 : (p - 1) * (p - 2) * β ^ 2 * y ^ 2 ≤
          (p - 1) * (p - 2) * β ^ 2 * (1 / (2 * (p - 2))) :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      have h2 : (p - 1) * (p - 2) * β ^ 2 * (1 / (2 * (p - 2))) = ((p - 1) / 2) * β ^ 2 := by
        field_simp [hp2.ne']
      linarith
    have hcoeff1 : 0 ≤ (p - 1) * β ^ 2 - c - (p - 1) * (p - 2) * β ^ 2 * y ^ 2 := by
      simp only [c]
      linarith
    have hcoeff2 : 0 ≤ (p - 1) ^ 2 * β ^ 2 - c := by
      have hp32 : 0 < p - 3 / 2 := by linarith
      have hfac : (p - 1) ^ 2 * β ^ 2 - c = (p - 1) * (p - 3 / 2) * β ^ 2 := by
        simp only [c]
        ring
      rw [hfac]
      positivity
    have hid :
        (1 + η * β * (p - 1) * y) * (1 - (p - 2) * η * β * y + (p - 1) * η ^ 2 * β ^ 2) -
          (1 + η * β * y) * (1 + c * η ^ 2) =
        η ^ 2 * (((p - 1) * β ^ 2 - c - (p - 1) * (p - 2) * β ^ 2 * y ^ 2) +
          ((p - 1) ^ 2 * β ^ 2 - c) * η * β * y) := by ring
    have hnonneg : 0 ≤ η ^ 2 * (((p - 1) * β ^ 2 - c - (p - 1) * (p - 2) * β ^ 2 * y ^ 2) +
        ((p - 1) ^ 2 * β ^ 2 - c) * η * β * y) := by
      have hterm2 : 0 ≤ ((p - 1) ^ 2 * β ^ 2 - c) * η * β * y := by positivity
      exact mul_nonneg (sq_nonneg η) (add_nonneg hcoeff1 hterm2)
    linarith
  have hchain : ((1 + η * β * y) / (1 + η ^ 2 * β ^ 2)) ^ (p - 1) ≤
      (1 + c * η ^ 2)⁻¹ * (1 + η * β * (p - 1) * y) := by
    calc
      ((1 + η * β * y) / (1 + η ^ 2 * β ^ 2)) ^ (p - 1)
        ≤ (1 + η * β * (p - 1) * y) / (1 + c * η ^ 2) := hrpow.trans hpoly
      _ = (1 + c * η ^ 2)⁻¹ * (1 + η * β * (p - 1) * y) := by rw [div_eq_inv_mul]
  have hsin_eq : Real.sin θ = y * Real.cos θ := by
    simp only [y, Real.tan_eq_sin_div_cos]
    exact (div_mul_cancel₀ _ hcos.ne').symm
  have hlhs_eq : ((Real.cos θ + η * β * Real.sin θ) / (1 + η ^ 2 * β ^ 2)) ^ (p - 1) =
      (Real.cos θ) ^ (p - 1) * ((1 + η * β * y) / (1 + η ^ 2 * β ^ 2)) ^ (p - 1) := by
    have hnum : (Real.cos θ + η * β * Real.sin θ) / (1 + η ^ 2 * β ^ 2) =
        Real.cos θ * ((1 + η * β * y) / (1 + η ^ 2 * β ^ 2)) := by
      rw [hsin_eq]
      ring
    rw [hnum, Real.mul_rpow hcos.le (by positivity)]
  have hrhs_eq :
      -β * (1 + c * η ^ 2)⁻¹ * x ^ (1 + β⁻¹) *
        (-((Real.cos θ) ^ (p - 2) / x ^ (1 + β⁻¹)) *
          (η * (p - 1) * Real.sin θ + β⁻¹ * Real.cos θ)) =
      (Real.cos θ) ^ (p - 1) * ((1 + c * η ^ 2)⁻¹ * (1 + η * β * (p - 1) * y)) := by
    have hcos_pow : (Real.cos θ) ^ (p - 1) = (Real.cos θ) ^ (p - 2) * Real.cos θ := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add_one hcos.ne']
    rw [hsin_eq, hcos_pow]
    field_simp [hβ.ne', hxp.ne']
    ring
  rw [hlhs_eq, hrhs_eq]
  exact mul_le_mul_of_nonneg_left hchain (Real.rpow_nonneg hcos.le _)

/-- Extension of Lemma 2.1 to all $p \ge 2$ on $[1, b)$. -/
theorem lemma_2_1_of_two_le {b p ε x : ℝ} (hb : 1 < b) (hp : 2 ≤ p) (hε : ε < p - 1)
    (hx1 : 1 ≤ x) (hxb : x < b) :
    let c := ((p - 1) / 2) * betaParam p ε ^ 2
    ((Real.cos (etaParam b p * Real.log x) +
        etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log x)) /
      (1 + etaParam b p ^ 2 * betaParam p ε ^ 2)) ^ (p - 1) ≤
    -betaParam p ε * (1 + c * etaParam b p ^ 2)⁻¹ * x ^ (1 + (betaParam p ε)⁻¹) *
      (-((Real.cos (etaParam b p * Real.log x)) ^ (p - 2) / x ^ (1 + (betaParam p ε)⁻¹)) *
        (etaParam b p * (p - 1) * Real.sin (etaParam b p * Real.log x) +
          (betaParam p ε)⁻¹ * Real.cos (etaParam b p * Real.log x))) := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · intro c
    set β := betaParam 2 ε
    set η := etaParam b 2
    set θ := η * Real.log x
    have hβ : 0 < β := betaParam_pos (by norm_num) hε
    have hη : 0 < η := etaParam_pos hb le_rfl
    have hx : 0 < x := by linarith
    have hxp : 0 < x ^ (1 + β⁻¹) := Real.rpow_pos_of_pos hx _
    have hcos : 0 < Real.cos θ := cos_etaParam_mul_log_pos_of_two_le hb le_rfl hx1 hxb
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨(etaParam_mul_log_mem_Icc hb le_rfl hx1 hxb.le).1,
        by linarith [Real.pi_pos, (etaParam_mul_log_mem_Icc hb le_rfl hx1 hxb.le).2]⟩
    have hnum_pos : 0 < Real.cos θ + η * β * Real.sin θ := by positivity
    have hc_nonneg : 0 ≤ c := by simp only [c]; positivity
    have hden1 : 0 < 1 + c * η ^ 2 := by positivity
    have hden_le : 1 + c * η ^ 2 ≤ 1 + η ^ 2 * β ^ 2 := by
      simp only [c]
      nlinarith [sq_nonneg η, sq_nonneg β]
    have hinv_le : (1 + η ^ 2 * β ^ 2)⁻¹ ≤ (1 + c * η ^ 2)⁻¹ :=
      (inv_le_inv₀ (by linarith) hden1).mpr hden_le
    have hlhs : ((Real.cos θ + η * β * Real.sin θ) / (1 + η ^ 2 * β ^ 2)) ^ ((2 : ℝ) - 1) =
        (1 + η ^ 2 * β ^ 2)⁻¹ * (Real.cos θ + η * β * Real.sin θ) := by
      have : (2 : ℝ) - 1 = 1 := by norm_num
      rw [this, Real.rpow_one, div_eq_inv_mul]
    have hrhs :
        -β * (1 + c * η ^ 2)⁻¹ * x ^ (1 + β⁻¹) *
          (-((Real.cos θ) ^ ((2 : ℝ) - 2) / x ^ (1 + β⁻¹)) *
            (η * ((2 : ℝ) - 1) * Real.sin θ + β⁻¹ * Real.cos θ)) =
        (1 + c * η ^ 2)⁻¹ * (Real.cos θ + η * β * Real.sin θ) := by
      have h0 : (2 : ℝ) - 2 = 0 := by norm_num
      rw [h0, Real.rpow_zero]
      field_simp [hβ.ne', hxp.ne']
      ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hinv_le hnum_pos.le
  · exact lemma_2_1 hb hgt hε hx1 hxb.le

/-- Pointwise upper bound on the weighted Hardy kernel $M(g, t)$ for $t \in (1, b)$ (lines 380–399).
-/
theorem upperKernel_upperTestFun_le {b p ε t : ℝ} (hb : 1 < b) (hp : 2 ≤ p) (hε : ε < p - 1)
    (ht : t ∈ Ioo 1 b) :
    ((upperTestFun b p ε t) ^ p * t ^ ε)⁻¹ *
      (∫ x in Ioo t b,
        (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p)) ≤
      betaParam p ε ^ p * (1 + upperRateConst p ε / Real.log b ^ 2)⁻¹ := by
  set β := betaParam p ε
  set η := etaParam b p
  set c := ((p - 1) / 2) * β ^ 2
  have hβ : 0 < β := betaParam_pos (by linarith) hε
  have hη : 0 < η := etaParam_pos hb hp
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hc_nonneg : 0 ≤ c := mul_nonneg (by linarith) (sq_nonneg _)
  have hcη : c * η ^ 2 = upperRateConst p ε / Real.log b ^ 2 := by
    simp only [c, β, η, upperRateConst_def, etaParam_def]
    ring
  have hden_pos : 0 < 1 + c * η ^ 2 := by positivity
  let D : ℝ → ℝ := fun x =>
    -((Real.cos (η * Real.log x)) ^ (p - 2) / x ^ (1 + β⁻¹)) *
      (η * (p - 1) * Real.sin (η * Real.log x) + β⁻¹ * Real.cos (η * Real.log x))
  have hD_cont : ContinuousOn D (Icc t b) := by
    have hlog : ContinuousOn (fun x => η * Real.log x) (Icc t b) :=
      continuousOn_const.mul
        (Real.continuousOn_log.mono (fun x hx => ne_of_gt (by linarith [ht.1, hx.1])))
    have hcos_c : ContinuousOn (fun x => Real.cos (η * Real.log x)) (Icc t b) :=
      Real.continuous_cos.comp_continuousOn hlog
    have hsin_c : ContinuousOn (fun x => Real.sin (η * Real.log x)) (Icc t b) :=
      Real.continuous_sin.comp_continuousOn hlog
    have hcos_pow : ContinuousOn (fun x => (Real.cos (η * Real.log x)) ^ (p - 2)) (Icc t b) := by
      rcases eq_or_lt_of_le hp with rfl | hgt
      · simp only [sub_self, Real.rpow_zero]
        exact continuousOn_const
      · exact hcos_c.rpow_const (fun _ _ => Or.inr (by linarith))
    have hx_pow : ContinuousOn (fun x => x ^ (1 + β⁻¹)) (Icc t b) :=
      continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (by dsimp; linarith [ht.1, hx.1])))
    have hx_ne : ∀ x ∈ Icc t b, x ^ (1 + β⁻¹) ≠ 0 :=
      fun x hx => ne_of_gt (Real.rpow_pos_of_pos (by linarith [ht.1, hx.1]) _)
    exact ((hcos_pow.div hx_pow hx_ne).neg).mul
      ((continuousOn_const.mul hsin_c).add (continuousOn_const.mul hcos_c))
  let F : ℝ → ℝ := fun x =>
    (β / (1 + η ^ 2 * β ^ 2)) *
      (x ^ β⁻¹ * (Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) - 1)
  have hF_eq : ∀ x ∈ Icc t b,
      ∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1)) = F x :=
    fun x hx => integral_upperTestFun_rpow_q hb hp hε (by linarith [ht.1, hx.1]) hx.2
  have hF_nonneg : ∀ x ∈ Icc t b, 0 ≤ F x := by
    intro x hx
    rw [← hF_eq x hx]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu =>
      Real.rpow_nonneg (upperTestFun_nonneg hb hp hu.1.le (hu.2.le.trans hx.2)) _
  have hF_cont : ContinuousOn F (Icc t b) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ β⁻¹) (Icc t b) :=
      continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (by dsimp; linarith [ht.1, hx.1])))
    have hlog : ContinuousOn (fun x : ℝ => η * Real.log x) (Icc t b) :=
      continuousOn_const.mul
        (Real.continuousOn_log.mono (fun x hx => ne_of_gt (by linarith [ht.1, hx.1])))
    have htrig : ContinuousOn
        (fun x : ℝ => Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) (Icc t b) :=
      (Real.continuous_cos.comp_continuousOn hlog).add
        (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hlog))
    exact continuousOn_const.mul ((h1.mul htrig).sub continuousOn_const)
  have hlhs_int : IntervalIntegrable
      (fun x => (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p))
      volume t b := by
    have hcont : ContinuousOn (fun x => F x ^ (p - 1) * x ^ (ε - p)) (Icc t b) :=
      (hF_cont.rpow_const (fun _ _ => Or.inr (by linarith))).mul
        (continuousOn_id.rpow_const
          (fun x hx => Or.inl (ne_of_gt (by dsimp; linarith [ht.1, hx.1]))))
    refine (hcont.intervalIntegrable_of_Icc ht.2.le).congr ?_
    rw [uIoc_of_le ht.2.le]
    intro x hx
    have hx' : x ∈ Icc t b := Ioc_subset_Icc_self hx
    dsimp only
    rw [hF_eq x hx']
  have hrhs_int : IntervalIntegrable (fun x => -β ^ p * (1 + c * η ^ 2)⁻¹ * D x) volume t b :=
    (hD_cont.intervalIntegrable_of_Icc ht.2.le).const_mul _
  have hpt : ∀ x ∈ Ioo t b,
      (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p) ≤
        -β ^ p * (1 + c * η ^ 2)⁻¹ * D x := by
    intro x hx
    have hx1 : 1 < x := lt_trans ht.1 hx.1
    have hxb : x < b := hx.2
    have hI_nonneg : 0 ≤ ∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1)) := by
      rw [hF_eq x (Ioo_subset_Icc_self hx)]
      exact hF_nonneg x (Ioo_subset_Icc_self hx)
    have hI_lt := integral_upperTestFun_rpow_q_lt hb hp hε hx1 hxb.le
    have hI_le : ∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1)) ≤
        (β * x ^ β⁻¹) *
          ((Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
            (1 + η ^ 2 * β ^ 2)) := by
      have : (betaParam p ε / (1 + etaParam b p ^ 2 * betaParam p ε ^ 2)) *
          (x ^ ((betaParam p ε)⁻¹) *
            (Real.cos (etaParam b p * Real.log x) +
              etaParam b p * betaParam p ε * Real.sin (etaParam b p * Real.log x))) =
          (β * x ^ β⁻¹) *
            ((Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
              (1 + η ^ 2 * β ^ 2)) := by ring
      linarith
    have htrig_nonneg : 0 ≤ (Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
        (1 + η ^ 2 * β ^ 2) := by
      have hmem : η * Real.log x ∈ Icc 0 (Real.pi / 2) :=
        etaParam_mul_log_mem_Icc hb hp hx1.le hxb.le
      have hcos_n : 0 ≤ Real.cos (η * Real.log x) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
      have hsin_n : 0 ≤ Real.sin (η * Real.log x) :=
        Real.sin_nonneg_of_mem_Icc ⟨hmem.1, by linarith [Real.pi_pos, hmem.2]⟩
      positivity
    have hpow_le :
        (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) ≤
          β ^ (p - 1) * (x ^ β⁻¹) ^ (p - 1) *
            ((Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
              (1 + η ^ 2 * β ^ 2)) ^ (p - 1) := by
      calc
        (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1)
          ≤ ((β * x ^ β⁻¹) *
              ((Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
                (1 + η ^ 2 * β ^ 2))) ^ (p - 1) :=
            Real.rpow_le_rpow hI_nonneg hI_le (by linarith)
        _ = β ^ (p - 1) * (x ^ β⁻¹) ^ (p - 1) *
              ((Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
                (1 + η ^ 2 * β ^ 2)) ^ (p - 1) := by
            rw [Real.mul_rpow (by positivity) htrig_nonneg,
              Real.mul_rpow hβ.le (Real.rpow_nonneg (by linarith) _)]
    have hx_comb : (x ^ β⁻¹) ^ (p - 1) * x ^ (ε - p) = (x ^ (1 + β⁻¹))⁻¹ := by
      have hx0 : 0 < x := by linarith
      have hp0 : p ≠ 0 := by linarith
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
      congr 1
      simp only [β]
      rw [inv_betaParam hp0]
      field_simp [hp0]
      ring
    have hlem := lemma_2_1_of_two_le hb hp hε hx1.le hxb
    calc
      (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p)
        ≤ β ^ (p - 1) * (x ^ β⁻¹) ^ (p - 1) *
            ((Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
              (1 + η ^ 2 * β ^ 2)) ^ (p - 1) * x ^ (ε - p) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (by linarith) _)
      _ = β ^ (p - 1) * (x ^ (1 + β⁻¹))⁻¹ *
            ((Real.cos (η * Real.log x) + η * β * Real.sin (η * Real.log x)) /
              (1 + η ^ 2 * β ^ 2)) ^ (p - 1) := by
          rw [← hx_comb]
          ring
      _ ≤ β ^ (p - 1) * (x ^ (1 + β⁻¹))⁻¹ *
            (-β * (1 + c * η ^ 2)⁻¹ * x ^ (1 + β⁻¹) * D x) :=
          mul_le_mul_of_nonneg_left hlem (by positivity)
      _ = -β ^ p * (1 + c * η ^ 2)⁻¹ * D x := by
          have hx_ne : x ^ (1 + β⁻¹) ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)
          have hβp : β ^ (p - 1) * β = β ^ p := by
            have : p = (p - 1) + 1 := by ring
            conv_rhs => rw [this, Real.rpow_add_one hβ.ne']
          rw [← hβp]
          field_simp [hx_ne]
  have hint_mono :
      ∫ x in Ioo t b,
        (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p) ≤
      ∫ x in t..b, (-β ^ p * (1 + c * η ^ 2)⁻¹ * D x) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le]
    exact intervalIntegral.integral_mono_on_of_le_Ioo ht.2.le hlhs_int hrhs_int hpt
  have hftc : ∫ x in t..b, D x =
      b ^ ε * (upperTestFun b p ε b) ^ p - t ^ ε * (upperTestFun b p ε t) ^ p := by
    have hcont_w : ContinuousOn (fun s => s ^ ε * (upperTestFun b p ε s) ^ p) (Icc t b) :=
      (continuousOn_id.rpow_const
        (fun s hs => Or.inl (ne_of_gt (by dsimp; linarith [ht.1, hs.1])))).mul
        (((upperTestFun_continuousOn hp).mono (Icc_subset_Icc_left ht.1.le)).rpow_const
          (fun _ _ => Or.inr (by linarith)))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le hcont_w ?_
      (hD_cont.intervalIntegrable_of_Icc ht.2.le)
    intro x hx
    exact hasDerivAt_weighted_upperTestFun hb hp (by linarith [ht.1, hx.1]) hx.2
  have hb_nonneg : 0 ≤ b ^ ε * (upperTestFun b p ε b) ^ p :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (upperTestFun_nonneg hb hp hb.le le_rfl) _)
  have hint_bound :
      ∫ x in Ioo t b,
        (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p) ≤
      β ^ p * (1 + c * η ^ 2)⁻¹ * (t ^ ε * (upperTestFun b p ε t) ^ p) := by
    calc
      ∫ x in Ioo t b,
          (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p)
        ≤ ∫ x in t..b, (-β ^ p * (1 + c * η ^ 2)⁻¹ * D x) := hint_mono
      _ = (-β ^ p * (1 + c * η ^ 2)⁻¹) * ∫ x in t..b, D x :=
          intervalIntegral.integral_const_mul _ _
      _ = (-β ^ p * (1 + c * η ^ 2)⁻¹) *
            (b ^ ε * (upperTestFun b p ε b) ^ p - t ^ ε * (upperTestFun b p ε t) ^ p) := by
          rw [hftc]
      _ = β ^ p * (1 + c * η ^ 2)⁻¹ *
            (t ^ ε * (upperTestFun b p ε t) ^ p - b ^ ε * (upperTestFun b p ε b) ^ p) := by ring
      _ ≤ β ^ p * (1 + c * η ^ 2)⁻¹ * (t ^ ε * (upperTestFun b p ε t) ^ p) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hwt_pos : 0 < (upperTestFun b p ε t) ^ p * t ^ ε :=
    mul_pos (Real.rpow_pos_of_pos (upperTestFun_pos_of_two_le hb hp ht.1.le ht.2) _)
      (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
  calc
    ((upperTestFun b p ε t) ^ p * t ^ ε)⁻¹ *
        (∫ x in Ioo t b,
          (∫ u in Ioo 1 x, (upperTestFun b p ε u) ^ (p / (p - 1))) ^ (p - 1) * x ^ (ε - p))
      ≤ ((upperTestFun b p ε t) ^ p * t ^ ε)⁻¹ *
          (β ^ p * (1 + c * η ^ 2)⁻¹ * (t ^ ε * (upperTestFun b p ε t) ^ p)) :=
        mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr hwt_pos.le)
    _ = β ^ p * (1 + upperRateConst p ε / Real.log b ^ 2)⁻¹ := by
        rw [← hcη]
        have hcancel : ((upperTestFun b p ε t) ^ p * t ^ ε)⁻¹ *
            (t ^ ε * (upperTestFun b p ε t) ^ p) = 1 := by
          rw [mul_comm (t ^ ε) _, inv_mul_cancel₀ hwt_pos.ne']
        calc
          ((upperTestFun b p ε t) ^ p * t ^ ε)⁻¹ *
              (β ^ p * (1 + c * η ^ 2)⁻¹ * (t ^ ε * (upperTestFun b p ε t) ^ p))
            = (((upperTestFun b p ε t) ^ p * t ^ ε)⁻¹ * (t ^ ε * (upperTestFun b p ε t) ^ p)) *
                (β ^ p * (1 + c * η ^ 2)⁻¹) := by ring
          _ = β ^ p * (1 + c * η ^ 2)⁻¹ := by rw [hcancel, one_mul]

end

end Papers.arxiv_2606_09067
