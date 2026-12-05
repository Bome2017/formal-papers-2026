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

public import Papers.arxiv_2610_07292.ModerateCurvature
public import Papers.arxiv_2610_07292.MultidimAssouad

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Three-Regime Parameter Choices for Missing-Covariate Minimax Lower Bounds

Parameter choices in the multidimensional Boolean Assouad hypercube construction yielding the
minimax risk lower bounds in Regime I ($R\mu \le \sqrt{q}$) and Regimes II–III ($R\mu > \sqrt{q}$),
proved under standard Lean axioms (`arXiv:2610.07292v1`, Section 4.2.3):

- Strict monotonicity and quadratic identity $\beta(t)^2 = t\{1 + \beta(t)\}$ of `betaRate`
  (`strictMonoOn_Ici_betaRate`, `betaRate_sq_eq`, `inv_betaRate_mul_add_one`).
- Regime I ($R\mu \le \sqrt{q}$) minimax risk lower bound combining the baseline Assouad bound for
  bounded $R / \sqrt{q}$ with the Boolean multidimensional Assouad reduction at
  $\lambda = 2\sqrt{q}$, $p = \lfloor c'' / \mu \rfloor$, and $m \asymp R / \sqrt{q}$
  (`regimeI_minimaxRiskHomog_ge`, `exists_lower_bound_regime_I`).
- Regimes II–III ($R\mu > \sqrt{q}$) minimax risk lower bound combining the Boolean
  multidimensional Assouad reduction for $\mu \in (0, \mu_{\mathrm{crit}}]$ at
  $\lambda = 2\min\{R\mu, 1\}$ with the two-dimensional patch bound for
  $\mu \in (\mu_{\mathrm{crit}}, 1 / 3]$ (`regimesIIAndIII_minimaxRiskHomog_ge`,
  `exists_lower_bound_regimes_II_III`).

## Main declarations

- `Papers.arxiv_2610_07292.strictMonoOn_Ici_betaRate`,
  `Papers.arxiv_2610_07292.betaRate_sq_eq`,
  `Papers.arxiv_2610_07292.inv_betaRate_mul_add_one`
- `Papers.arxiv_2610_07292.regimeI_minimaxRiskHomog_ge`,
  `Papers.arxiv_2610_07292.exists_lower_bound_regime_I`
- `Papers.arxiv_2610_07292.regimesIIAndIII_minimaxRiskHomog_ge`,
  `Papers.arxiv_2610_07292.exists_lower_bound_regimes_II_III`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`), Section 4.2.3:
  - : `betaRate_sq_eq`, `inv_betaRate_mul_add_one`.
  - , ,
    , , ,
    , ,
    , ,
    : `regimeI_minimaxRiskHomog_ge`,
    `exists_lower_bound_regime_I`.
  - , ,
    , ,
    , ,
    , ,
    : `regimesIIAndIII_minimaxRiskHomog_ge`,
    `exists_lower_bound_regimes_II_III`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace

/-! ### Analytical properties of `betaRate` and hyperbolic/discretization helpers -/

/-- Strict monotonicity of the auxiliary missingness rate function $\beta(t) =
\frac{t + \sqrt{t^2 + 4t}}{2}$ on $[0, \infty)$. -/
theorem strictMonoOn_Ici_betaRate : StrictMonoOn betaRate (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ _ hlt
  have ht₁_nn : 0 ≤ t₁ := ht₁
  have hrad : t₁ ^ 2 + 4 * t₁ < t₂ ^ 2 + 4 * t₂ := by nlinarith only [ht₁_nn, hlt]
  have hsqrt : Real.sqrt (t₁ ^ 2 + 4 * t₁) < Real.sqrt (t₂ ^ 2 + 4 * t₂) :=
    Real.sqrt_lt_sqrt (by positivity) hrad
  rw [betaRate_def, betaRate_def]
  linarith only [hlt, hsqrt]

/-- Monotonicity of `betaRate` on $[0, \infty)$. -/
theorem monotoneOn_Ici_betaRate : MonotoneOn betaRate (Set.Ici (0 : ℝ)) :=
  strictMonoOn_Ici_betaRate.monotoneOn

/-- Quadratic identity $\beta(t)^2 = t\{1 + \beta(t)\}$ for all $t \ge 0$. -/
theorem betaRate_sq_eq {t : ℝ} (ht : 0 ≤ t) : betaRate t ^ 2 = t * (1 + betaRate t) := by
  rw [betaRate_def]
  set u := Real.sqrt (t ^ 2 + 4 * t)
  have hu : u ^ 2 = t ^ 2 + 4 * t := Real.sq_sqrt (by positivity)
  nlinarith only [hu]

/-- Reciprocal quadratic identity $z(z + 1) = 1 / t$ for $z = 1 / \beta(t)$ and $t > 0$. -/
theorem inv_betaRate_mul_add_one {t : ℝ} (ht : 0 < t) :
    (1 / betaRate t) * (1 / betaRate t + 1) = 1 / t := by
  have hb : betaRate t ≠ 0 := (betaRate_pos ht).ne'
  have hsq := betaRate_sq_eq ht.le
  field_simp [hb, ht.ne']
  linarith only [hsq]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hneg : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hp : Real.exp (-(1 / 6 : ℝ)) * Real.exp (1 / 6 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by nlinarith only [hneg, hp, Real.exp_pos (1 / 6 : ℝ)]
  rw [show (1 : ℝ) = (6 : ℕ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) h16 6).trans_lt (by norm_num)

private lemma seven_lt_exp_two_and_cosh_two_lt_five :
    (7 : ℝ) < Real.exp 2 ∧ Real.cosh 2 < 5 := by
  have he2_lt : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith only [exp_one_lt_three, Real.exp_pos 1]
  have h20 : (21 / 20 : ℝ) ≤ Real.exp (1 / 20 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
  have he2_gt : (7 : ℝ) < Real.exp 2 := (by norm_num : (7 : ℝ) < (21 / 20 : ℝ) ^ 40).trans_le <| by
    rw [show (2 : ℝ) = (40 : ℕ) * (1 / 20 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h20 40
  have hem2_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨he2_gt, ?_⟩
  rw [Real.cosh_eq]
  linarith only [he2_lt, hem2_lt]

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  let g : ℝ → ℝ := fun u ↦ Real.sinh u - u
  have hd (u : ℝ) : HasDerivAt g (Real.cosh u - 1) u :=
    (Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)
  have h0 : g 0 ≤ g x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ by rw [(hd u).deriv]; linarith [Real.one_le_cosh u])
    (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [g] at h0
  linarith [Real.sinh_zero]

private lemma cosh_le_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (Real.hasDerivAt_cosh u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (Real.hasDerivAt_cosh u).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ ?_) hx (hx.trans hxy) hxy
  rw [(Real.hasDerivAt_cosh u).deriv]
  exact Real.sinh_nonneg_iff.mpr (interior_subset hu)

private lemma sinh_le_mul_cosh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  let f : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
  have hd (u : ℝ) : HasDerivAt f (u * Real.sinh u) u := by
    convert ((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u) using 1
    ring
  have h0 : f 0 ≤ f x := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [(hd u).deriv]
      have hu0 : 0 ≤ u := interior_subset hu
      exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0))
    (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [f] at h0
  linarith [Real.sinh_zero]

private lemma monotoneOn_Ioi_sinh_div_self :
    MonotoneOn (fun x : ℝ ↦ Real.sinh x / x) (Set.Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ Real.sinh u / u
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt g ((u * Real.cosh u - Real.sinh u) / u ^ 2) u := by
    intro u hu
    convert (Real.hasDerivAt_sinh u).div (hasDerivAt_id' u) hu.ne' using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ ?_)
  have hu_pos : 0 < u := interior_subset hu
  rw [(hd u hu_pos).deriv]
  exact div_nonneg (sub_nonneg.mpr (sinh_le_mul_cosh_of_nonneg hu_pos.le)) (sq_nonneg u)

private lemma sinh_le_three_mul_of_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.sinh x ≤ 3 * x := by
  have hexp : Real.exp (x ^ 2 / 6) ≤ 3 :=
    (Real.exp_le_exp.mpr (by nlinarith only [hx0, hx2] : x ^ 2 / 6 ≤ 1)).trans exp_one_lt_three.le
  exact (Real.sinh_le_mul_exp_sq_div_six hx0).trans (by nlinarith only [hx0, hexp])

private lemma floor_bounds_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ Nat.floor x ∧ x / 2 ≤ (Nat.floor x : ℝ) ∧ (Nat.floor x : ℝ) ≤ x := by
  refine ⟨Nat.le_floor (by norm_num; linarith only [hx]), ?_, Nat.floor_le (by linarith only [hx])⟩
  have hsub := Nat.sub_one_lt_floor x
  linarith only [hx, hsub]

private lemma odd_param_bounds_of_six_le {x : ℝ} (hx : 6 ≤ x) :
    2 ≤ Nat.floor ((x - 1) / 2) ∧
      (2 / 3 : ℝ) * x ≤ 2 * (Nat.floor ((x - 1) / 2) : ℝ) + 1 ∧
      2 * (Nat.floor ((x - 1) / 2) : ℝ) + 1 ≤ x := by
  refine ⟨Nat.le_floor (by norm_num; linarith only [hx]), ?_, ?_⟩
  · have hsub := Nat.sub_one_lt_floor ((x - 1) / 2)
    linarith only [hx, hsub]
  · have hle := Nat.floor_le (show 0 ≤ (x - 1) / 2 by linarith only [hx])
    linarith only [hle]

private lemma one_le_log_exp_one_div {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    1 ≤ Real.log (Real.exp 1 / q) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hq.1.ne', Real.log_exp]
  have hlog_np : Real.log q ≤ 0 := Real.log_nonpos hq.1.le hq.2
  linarith only [hlog_np]

private lemma seven_div_sq_le_exp_two_mul_log {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    7 / q ^ 2 ≤ Real.exp (2 * Real.log (Real.exp 1 / q)) := by
  have hpos : 0 < Real.exp 1 / q := div_pos (Real.exp_pos 1) hq.1
  rw [show 2 * Real.log (Real.exp 1 / q) = ((2 : ℕ) : ℝ) * Real.log (Real.exp 1 / q) by norm_num,
    Real.exp_nat_mul, Real.exp_log hpos, div_pow, ← Real.exp_nat_mul]
  have he2 : (7 : ℝ) ≤ Real.exp ((2 : ℕ) * 1) := by
    simpa using seven_lt_exp_two_and_cosh_two_lt_five.1.le
  exact div_le_div_of_nonneg_right he2 (sq_nonneg q)

private lemma witnessFactorG_le_exp_two_mul_log {lam q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hlam : 2 * Real.sqrt q ≤ lam) :
    witnessFactorG lam ≤ Real.exp (2 * Real.log (Real.exp 1 / q)) := by
  have hq_pos : 0 < q := hq.1
  have hlam_nn : 0 ≤ lam := le_trans (by positivity) hlam
  have hsinh_ge : 2 * Real.sqrt q ≤ Real.sinh lam :=
    hlam.trans (self_le_sinh_of_nonneg hlam_nn)
  have hsinh_sq : 4 * q ≤ Real.sinh lam ^ 2 := by
    calc 4 * q = (2 * Real.sqrt q) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_pos.le]; norm_num
      _ ≤ Real.sinh lam ^ 2 := pow_le_pow_left₀ (by positivity) hsinh_ge 2
  have hG_le : witnessFactorG lam ≤ 3 / q := by
    rw [witnessFactorG_def]
    have hinv : 1 / Real.sinh lam ^ 2 ≤ 1 / (4 * q) :=
      one_div_le_one_div_of_le (by positivity) hsinh_sq
    have h2 : (2 : ℝ) ≤ 2 / q := (le_div_iff₀ hq_pos).mpr (by linarith only [hq.2])
    have hsum : (2 : ℝ) / q + 1 / (4 * q) ≤ 3 / q := by
      have heq : (2 : ℝ) / q + 1 / (4 * q) = (9 / 4 : ℝ) / q := by
        field_simp [hq_pos.ne']
        norm_num
      rw [heq]
      exact div_le_div_of_nonneg_right (by norm_num) hq_pos.le
    linarith only [hinv, h2, hsum]
  have h3_le_7 : 3 / q ≤ 7 / q ^ 2 := by
    rw [div_le_div_iff₀ hq_pos (sq_pos_of_pos hq_pos)]
    nlinarith only [hq.2, hq_pos]
  exact (hG_le.trans h3_le_7).trans (seven_div_sq_le_exp_two_mul_log hq)

private lemma quarter_le_log_four_thirds : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith only [h, hinv]

/-! ### Regime I minimax lower bound ($R\mu \le \sqrt{q}$) -/

section RegimeI

/-- First universal sample-size constant $C_0 = 1$ in the Regime I minimax lower bound. -/
def regimeISampleConst0 : ℝ := 1

lemma regimeISampleConst0_def : regimeISampleConst0 = 1 := rfl

/-- Strict positivity of `regimeISampleConst0`. -/
theorem regimeISampleConst0_pos : 0 < regimeISampleConst0 := by norm_num [regimeISampleConst0_def]

/-- Second universal sample-size constant $C_1 = 52$ in the Regime I minimax lower bound. -/
def regimeISampleConst1 : ℝ := 52

lemma regimeISampleConst1_def : regimeISampleConst1 = 52 := rfl

/-- Strict positivity of `regimeISampleConst1`. -/
theorem regimeISampleConst1_pos : 0 < regimeISampleConst1 := by norm_num [regimeISampleConst1_def]

/-- Exponential sample-size constant $C_2 = 3$ in the Regime I minimax lower bound. -/
def regimeISampleConst2 : ℝ := 3

lemma regimeISampleConst2_def : regimeISampleConst2 = 3 := rfl

/-- Strict positivity of `regimeISampleConst2`. -/
theorem regimeISampleConst2_pos : 0 < regimeISampleConst2 := by norm_num [regimeISampleConst2_def]

/-- Universal minimax risk constant $c = 1 / 55296 > 0$ in the Regime I minimax lower bound. -/
noncomputable def regimeIRiskConst : ℝ := 1 / 55296

lemma regimeIRiskConst_def : regimeIRiskConst = 1 / 55296 := rfl

/-- Strict positivity of `regimeIRiskConst`. -/
theorem regimeIRiskConst_pos : 0 < regimeIRiskConst := by norm_num [regimeIRiskConst_def]

private lemma betaRate_regimeI_bounds {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    let t := q / Real.sinh (2 * Real.sqrt q) ^ 2
    (1 / 5 : ℝ) ≤ betaRate t ∧ betaRate t ≤ 3 / 4 := by
  dsimp only
  have hq_pos : 0 < q := hq.1
  have hsq_pos : 0 < 2 * Real.sqrt q := by positivity
  have hsq_le_two : 2 * Real.sqrt q ≤ 2 := by
    have hs1 := Real.sqrt_le_one.mpr hq.2
    linarith only [hs1]
  set t := q / Real.sinh (2 * Real.sqrt q) ^ 2
  have hsinh_pos : 0 < Real.sinh (2 * Real.sqrt q) := Real.sinh_pos_iff.mpr hsq_pos
  have ht_pos : 0 < t := div_pos hq_pos (sq_pos_of_pos hsinh_pos)
  have ht_le : t ≤ 1 / 4 := by
    have hge := self_le_sinh_of_nonneg hsq_pos.le
    have hsq_ge : 4 * q ≤ Real.sinh (2 * Real.sqrt q) ^ 2 := by
      calc 4 * q = (2 * Real.sqrt q) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_pos.le]; norm_num
        _ ≤ Real.sinh (2 * Real.sqrt q) ^ 2 := pow_le_pow_left₀ hsq_pos.le hge 2
    dsimp [t]
    rw [div_le_div_iff₀ (sq_pos_of_pos hsinh_pos) (by norm_num)]
    linarith only [hsq_ge]
  have ht_ge : 1 / 25 ≤ t := by
    have hmono := monotoneOn_Ioi_sinh_div_self hsq_pos (by norm_num : (0 : ℝ) < 2) hsq_le_two
    have hsinh2_pos : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
    have hsinh2_lt5 : Real.sinh 2 < 5 := by
      have hsc : Real.sinh 2 < Real.cosh 2 := by
        rw [Real.sinh_eq, Real.cosh_eq]
        linarith [Real.exp_pos (-2 : ℝ)]
      exact hsc.trans seven_lt_exp_two_and_cosh_two_lt_five.2
    have hsinh_le : Real.sinh (2 * Real.sqrt q) ≤ Real.sqrt q * Real.sinh 2 := by
      have hdiv := (div_le_div_iff₀ hsq_pos (by norm_num : (0 : ℝ) < 2)).mp hmono
      linarith only [hdiv]
    have hsq_ub : Real.sinh (2 * Real.sqrt q) ^ 2 ≤ 25 * q := by
      calc Real.sinh (2 * Real.sqrt q) ^ 2
          ≤ (Real.sqrt q * Real.sinh 2) ^ 2 := pow_le_pow_left₀ hsinh_pos.le hsinh_le 2
        _ = q * Real.sinh 2 ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_pos.le]
        _ ≤ q * 25 := mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ hsinh2_pos.le hsinh2_lt5.le 2).trans_eq (by norm_num)) hq_pos.le
        _ = 25 * q := mul_comm _ _
    dsimp [t]
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hsinh_pos)]
    linarith only [hsq_ub]
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (monotoneOn_Ici_betaRate (by norm_num : (0 : ℝ) ≤ 1 / 25) ht_pos.le ht_ge)
    rw [betaRate_def]
    have hsqrt_ge : (2 / 5 : ℝ) ≤ Real.sqrt ((1 / 25 : ℝ) ^ 2 + 4 * (1 / 25 : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [hsqrt_ge]
  · refine (monotoneOn_Ici_betaRate ht_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 4) ht_le).trans ?_
    rw [betaRate_def]
    have hsqrt_le : Real.sqrt ((1 / 4 : ℝ) ^ 2 + 4 * (1 / 4 : ℝ)) ≤ 5 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [hsqrt_le]

/-- Minimax risk lower bound in Regime I ($R\mu \le \sqrt{q}$): for $R > 0$,
$\mu \in (0, 1 / 3]$, and $q \in (0, 1]$, under the two-branch sample-size condition,
$\mathfrak{R}_n(R, \mu, q) \ge \frac{c}{n q \mu^2} \exp\bigl(c \frac{R}{\sqrt{q}}\bigr)$. -/
theorem regimeI_minimaxRiskHomog_ge {n : ℕ} {R μ q : ℝ}
    (hR : 0 < R) (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hRμ : R * μ ≤ Real.sqrt q)
    (hn : max (regimeISampleConst0 / (q * μ ^ 2 * R ^ 2))
        ((regimeISampleConst1 / μ ^ 2) *
          Real.exp (regimeISampleConst2 * (R / Real.sqrt q) *
            Real.log (Real.exp 1 / q))) ≤ (n : ℝ)) :
    (regimeIRiskConst / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp (regimeIRiskConst * (R / Real.sqrt q)) ≤
      minimaxRiskHomog n R μ q := by
  have hμ_pos : 0 < μ := hμ.1
  have hq_pos : 0 < q := hq.1
  have hsqrt_q_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  let u : ℝ := R / Real.sqrt q
  have hu_pos : 0 < u := div_pos hR hsqrt_q_pos
  have hu_le_inv_mu : u ≤ 1 / μ := (div_le_div_iff₀ hsqrt_q_pos hμ_pos).mpr (by linarith only [hRμ])
  have hn1 : regimeISampleConst0 / (q * μ ^ 2 * R ^ 2) ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by rw [regimeISampleConst0_def]; positivity) hn1
  by_cases hu_small : u ≤ 300
  · have hbase := baselineAssouad_minimaxRiskHomog_ge
      (Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)) hR hμ hq
    have h1_le_R2 : 1 / ((n : ℝ) * q * μ ^ 2) ≤ R ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : 0 < q * μ ^ 2 * R ^ 2)).mp hn1
      rw [regimeISampleConst0_def] at hmul
      linarith only [hmul]
    have h1_le_exp : 1 / ((n : ℝ) * q * μ ^ 2) ≤ Real.exp (R / 4) / ((n : ℝ) * q * μ ^ 2) :=
      div_le_div_of_nonneg_right (Real.one_le_exp (by positivity)) (by positivity)
    have hexp_cu : Real.exp (regimeIRiskConst * u) ≤ 3 := by
      have hcu : regimeIRiskConst * u ≤ 1 := by
        rw [regimeIRiskConst_def]
        linarith only [hu_small]
      exact (Real.exp_le_exp.mpr hcu).trans exp_one_lt_three.le
    have hcoef : regimeIRiskConst * Real.exp (regimeIRiskConst * u) ≤ baselineAssouadConst := by
      calc regimeIRiskConst * Real.exp (regimeIRiskConst * u)
          ≤ (1 / 55296 : ℝ) * 3 :=
            mul_le_mul (by rw [regimeIRiskConst_def]) hexp_cu (Real.exp_nonneg _) (by norm_num)
        _ = baselineAssouadConst := by
            rw [show baselineAssouadConst = 1 / 18432 from rfl]
            norm_num
    refine le_trans ?_ hbase
    rw [show (regimeIRiskConst / ((n : ℝ) * q * μ ^ 2)) * Real.exp (regimeIRiskConst * u) =
        (regimeIRiskConst * Real.exp (regimeIRiskConst * u)) * (1 / ((n : ℝ) * q * μ ^ 2)) by ring]
    exact mul_le_mul hcoef (le_min h1_le_R2 h1_le_exp) (by positivity) baselineAssouadConst_pos.le
  · have hu_gt : 300 < u := not_le.mp hu_small
    let lam : ℝ := 2 * Real.sqrt q
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hlam_le_two : lam ≤ 2 := by
      dsimp [lam]
      have hs1 := Real.sqrt_le_one.mpr hq.2
      linarith only [hs1]
    have hc1u_ge : 6 ≤ regimeAuxConst1 * u := by
      rw [regimeAuxConst1_def]
      linarith only [hu_gt]
    let r : ℕ := Nat.floor ((regimeAuxConst1 * u - 1) / 2)
    obtain ⟨hr, hm_lo, hm_hi⟩ := odd_param_bounds_of_six_le hc1u_ge
    have hm_lo_r : (2 / 3 : ℝ) * (regimeAuxConst1 * u) ≤ 2 * (r : ℝ) + 1 := hm_lo
    have hm_hi_r : 2 * (r : ℝ) + 1 ≤ regimeAuxConst1 * u := hm_hi
    have hc2_ge : 2 ≤ regimeAuxConst2 / μ := by
      have h1 : 300 ≤ 1 / μ := hu_gt.le.trans hu_le_inv_mu
      calc (2 : ℝ) ≤ (1 / 2 : ℝ) * 300 := by norm_num
        _ ≤ (1 / 2 : ℝ) * (1 / μ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = regimeAuxConst2 / μ := by rw [regimeAuxConst2_def]; ring
    let p : ℕ := Nat.floor (regimeAuxConst2 / μ)
    obtain ⟨hp, hp_lo, hp_hi⟩ := floor_bounds_of_two_le hc2_ge
    have hp_lo_p : (regimeAuxConst2 / μ) / 2 ≤ (p : ℝ) := hp_lo
    have hp_hi_p : (p : ℝ) ≤ regimeAuxConst2 / μ := hp_hi
    have hc1_pos := regimeAuxConst1_pos
    have hm_lam : (2 * (r : ℝ) + 1) * lam ≤ R / (4 * Real.sqrt 2) := by
      have hprod : (2 * (r : ℝ) + 1) * lam ≤ 2 * regimeAuxConst1 * R := by
        calc (2 * (r : ℝ) + 1) * lam
            ≤ (regimeAuxConst1 * u) * (2 * Real.sqrt q) :=
              mul_le_mul hm_hi_r le_rfl hlam_pos.le (by positivity)
          _ = 2 * regimeAuxConst1 * R := by dsimp [u]; field_simp [hsqrt_q_pos.ne']
      exact hprod.trans <| by
        calc 2 * regimeAuxConst1 * R
            ≤ 2 * (1 / (8 * Real.sqrt 2)) * R :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left regimeAuxConst1_le_inv_eight_mul_sqrt_two zero_le_two)
                hR.le
          _ = R / (4 * Real.sqrt 2) := by ring
    have hμ_det : μ ≤ (1 / 2) *
        min (1 / ((2 * (r : ℝ) + 1) * Real.cosh lam ^ 2)) (1 / (p : ℝ)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ?_ ?_
      · have hcosh_pos := Real.cosh_pos lam
        have hcosh_le : Real.cosh lam ^ 2 ≤ Real.cosh 2 ^ 2 :=
          pow_le_pow_left₀ hcosh_pos.le (cosh_le_cosh_of_nonneg hlam_pos.le hlam_le_two) 2
        have hm_mu : 2 * (r : ℝ) + 1 ≤ regimeAuxConst1 / μ := by
          calc 2 * (r : ℝ) + 1 ≤ regimeAuxConst1 * u := hm_hi_r
            _ ≤ regimeAuxConst1 * (1 / μ) := mul_le_mul_of_nonneg_left hu_le_inv_mu hc1_pos.le
            _ = regimeAuxConst1 / μ := mul_one_div _ _
        have hprod_le : (2 * (r : ℝ) + 1) * Real.cosh lam ^ 2 ≤ 1 / (2 * μ) := by
          calc (2 * (r : ℝ) + 1) * Real.cosh lam ^ 2
              ≤ (regimeAuxConst1 / μ) * Real.cosh 2 ^ 2 :=
                mul_le_mul hm_mu hcosh_le (sq_nonneg _) (by positivity)
            _ ≤ ((1 / (2 * Real.cosh 2 ^ 2)) / μ) * Real.cosh 2 ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right regimeAuxConst1_le_inv_two_mul_cosh_two_sq hμ_pos.le)
                  (sq_nonneg _)
            _ = 1 / (2 * μ) := by
                have hc2_ne : Real.cosh 2 ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos 2).ne'
                field_simp [hc2_ne, hμ_pos.ne']
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hprod_le
        rw [one_div_mul_one_div_rev, le_div_iff₀ (by positivity)]
        linarith only [hmul]
      · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        have hp_le_inv : (p : ℝ) ≤ 1 / (2 * μ) :=
          hp_hi_p.trans_eq (by rw [regimeAuxConst2_def]; ring)
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hp_le_inv
        rw [one_div_mul_one_div_rev, le_div_iff₀ (by positivity)]
        linarith only [hmul]
    obtain ⟨hβ_lo, hβ_hi⟩ := betaRate_regimeI_bounds hq
    let L : ℝ := Real.log (Real.exp 1 / q)
    have hL_ge1 : 1 ≤ L := one_le_log_exp_one_div hq
    have hL_nn : 0 ≤ L := zero_le_one.trans hL_ge1
    have huL_ge_L : L ≤ u * L := by
      have h1 : 1 * L ≤ u * L := mul_le_mul_of_nonneg_right (by linarith only [hu_gt]) hL_nn
      linarith only [h1]
    have hm_25 : ((2 * r + 1 : ℕ) : ℝ) * 2 ≤ (1 / 25 : ℝ) * u := by
      push_cast
      calc (2 * (r : ℝ) + 1) * 2 ≤ (regimeAuxConst1 * u) * 2 :=
            mul_le_mul_of_nonneg_right hm_hi_r zero_le_two
        _ = (1 / 25 : ℝ) * u := by rw [regimeAuxConst1_def]; ring
    have hinv_B_lo : Real.exp ((1 / 300 : ℝ) * u) ≤ 1 / missingMomentBoundB r lam q := by
      have hbeta_pos : 0 < betaRate (q / Real.sinh lam ^ 2) :=
        lt_of_lt_of_le (by norm_num) hβ_lo
      have hinv_ge : (4 / 3 : ℝ) ≤ 1 / betaRate (q / Real.sinh lam ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) hbeta_pos]
        linarith only [hβ_hi]
      have hpow_ge : ((4 / 3 : ℝ) ^ (2 * r + 1)) ≤ 1 / missingMomentBoundB r lam q := by
        rw [missingMomentBoundB_def, ← one_div_pow]
        exact pow_le_pow_left₀ (by norm_num) hinv_ge (2 * r + 1)
      refine le_trans ?_ hpow_ge
      rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 4 / 3) (2 * r + 1)), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hlog43 := quarter_le_log_four_thirds
      have hm_u : (1 / 75 : ℝ) * u ≤ 2 * (r : ℝ) + 1 := by
        calc (1 / 75 : ℝ) * u = (2 / 3 : ℝ) * (regimeAuxConst1 * u) := by
              rw [regimeAuxConst1_def]; ring
          _ ≤ 2 * (r : ℝ) + 1 := hm_lo_r
      push_cast
      calc (1 / 300 : ℝ) * u = ((1 / 75 : ℝ) * u) * (1 / 4 : ℝ) := by ring
        _ ≤ (2 * (r : ℝ) + 1) * Real.log (4 / 3 : ℝ) :=
            mul_le_mul hm_u hlog43 (by norm_num) (by positivity)
    have hinv_B_hi : 1 / missingMomentBoundB r lam q ≤ Real.exp ((1 / 25 : ℝ) * u * L) := by
      rw [missingMomentBoundB_def, ← one_div_pow]
      have hbeta_pos : 0 < betaRate (q / Real.sinh lam ^ 2) :=
        lt_of_lt_of_le (by norm_num) hβ_lo
      have hinv_le5 : 1 / betaRate (q / Real.sinh lam ^ 2) ≤ 5 := by
        rw [div_le_iff₀ hbeta_pos]
        linarith only [hβ_lo]
      have h5_le_exp : (5 : ℝ) ≤ Real.exp (2 * L) := by
        have h7 : (7 : ℝ) ≤ Real.exp 2 := seven_lt_exp_two_and_cosh_two_lt_five.1.le
        exact (by norm_num : (5 : ℝ) ≤ 7).trans
          (h7.trans (Real.exp_le_exp.mpr (by linarith only [hL_ge1])))
      calc (1 / betaRate (q / Real.sinh lam ^ 2)) ^ (2 * r + 1)
          ≤ (Real.exp (2 * L)) ^ (2 * r + 1) :=
            pow_le_pow_left₀ (by positivity) (hinv_le5.trans h5_le_exp) (2 * r + 1)
        _ = Real.exp (((2 * r + 1 : ℕ) : ℝ) * (2 * L)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp ((1 / 25 : ℝ) * u * L) := by
            refine Real.exp_le_exp.mpr ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hm_25 hL_nn
    have hn_ga : (genericAssouadSampleConst / missingMomentBoundB r lam q) *
        max ((p : ℝ) / q ^ 2)
          (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
            ((p : ℝ) ^ 2 / (q * R ^ 2))) ≤ (n : ℝ) := by
      have hn2 : (regimeISampleConst1 / μ ^ 2) *
          Real.exp (regimeISampleConst2 * u * L) ≤ (n : ℝ) := (le_max_right _ _).trans hn
      refine le_trans ?_ hn2
      have hp_le_inv_mu2 : (p : ℝ) ≤ 1 / μ ^ 2 := by
        have h1 : (p : ℝ) ≤ 1 / (2 * μ) := hp_hi_p.trans_eq (by rw [regimeAuxConst2_def]; ring)
        refine h1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hμ_pos)]
        have hmu3 := hμ.2
        nlinarith only [hmu3, hμ_pos]
      have hp2_le_inv_mu2 : (p : ℝ) ^ 2 ≤ 1 / μ ^ 2 := by
        have h1 : (p : ℝ) ≤ 1 / μ :=
          hp_hi_p.trans (div_le_div_of_nonneg_right (by rw [regimeAuxConst2_def]; norm_num)
            hμ_pos.le)
        exact (pow_le_pow_left₀ (Nat.cast_nonneg p) h1 2).trans_eq (one_div_pow μ 2)
      have hinv_q2 : 1 / q ^ 2 ≤ Real.exp (2 * u * L) := by
        have h1 : 1 / q ^ 2 ≤ 7 / q ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg q)
        exact (h1.trans (seven_div_sq_le_exp_two_mul_log hq)).trans
          (Real.exp_le_exp.mpr (by linarith only [huL_ge_L]))
      have hinv_q : 1 / q ≤ Real.exp (2 * u * L) := by
        have h1 : 1 / q ≤ 1 / q ^ 2 := by
          rw [div_le_div_iff₀ hq_pos (sq_pos_of_pos hq_pos)]
          have hq1 := hq.2
          nlinarith only [hq1, hq_pos]
        exact h1.trans hinv_q2
      have hG_pos := witnessFactorG_pos lam
      have hG_pow : (witnessFactorG lam) ^ (2 * r + 1) ≤ Real.exp ((1 / 25 : ℝ) * u * L) := by
        have hG := witnessFactorG_le_exp_two_mul_log hq (le_rfl : 2 * Real.sqrt q ≤ lam)
        calc (witnessFactorG lam) ^ (2 * r + 1)
            ≤ (Real.exp (2 * L)) ^ (2 * r + 1) :=
              pow_le_pow_left₀ hG_pos.le hG (2 * r + 1)
          _ = Real.exp (((2 * r + 1 : ℕ) : ℝ) * (2 * L)) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp ((1 / 25 : ℝ) * u * L) := by
              refine Real.exp_le_exp.mpr ?_
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hm_25 hL_nn
      have huL_nn : 0 ≤ u * L := mul_nonneg hu_pos.le hL_nn
      have h2_le_51 : 2 * u * L ≤ (51 / 25 : ℝ) * u * L := by linarith only [huL_nn]
      have hterm1 : (p : ℝ) / q ^ 2 ≤ (1 / μ ^ 2) * Real.exp ((51 / 25 : ℝ) * u * L) := by
        rw [div_eq_mul_one_div]
        refine (mul_le_mul hp_le_inv_mu2 hinv_q2 (by positivity) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2_le_51) (by positivity)
      have hterm2 : (p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1) ≤
          (1 / μ ^ 2) * Real.exp ((51 / 25 : ℝ) * u * L) := by
        rw [div_eq_mul_one_div, mul_assoc]
        refine (mul_le_mul hp_le_inv_mu2
          (mul_le_mul hinv_q hG_pow (by positivity) (by positivity))
          (by positivity) (by positivity)).trans ?_
        rw [← Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [huL_nn])) (by positivity)
      have hterm3 : (p : ℝ) ^ 2 / (q * R ^ 2) ≤
          (1 / μ ^ 2) * Real.exp ((51 / 25 : ℝ) * u * L) := by
        have hR2_ge_q : q ≤ R ^ 2 := by
          have h1 : 1 ≤ u := by linarith only [hu_gt]
          have hu2 : 1 ≤ u ^ 2 := by nlinarith only [h1]
          have hR2 : R ^ 2 = u ^ 2 * q := by
            dsimp [u]
            rw [div_pow, Real.sq_sqrt hq_pos.le, div_mul_cancel₀ _ hq_pos.ne']
          rw [hR2]
          exact le_mul_of_one_le_left hq_pos.le hu2
        have hinv_qR2 : 1 / (q * R ^ 2) ≤ 1 / q ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hq_pos)
            (by rw [sq]; exact mul_le_mul_of_nonneg_left hR2_ge_q hq_pos.le)
        rw [div_eq_mul_one_div]
        refine (mul_le_mul hp2_le_inv_mu2 (hinv_qR2.trans hinv_q2)
          (by positivity) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2_le_51) (by positivity)
      have hmax_le : max ((p : ℝ) / q ^ 2)
          (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
            ((p : ℝ) ^ 2 / (q * R ^ 2))) ≤
          (1 / μ ^ 2) * Real.exp ((51 / 25 : ℝ) * u * L) :=
        max_le hterm1 (max_le hterm2 hterm3)
      have hCB : genericAssouadSampleConst / missingMomentBoundB r lam q ≤
          52 * Real.exp ((1 / 25 : ℝ) * u * L) := by
        rw [show genericAssouadSampleConst = 52 from rfl, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv_B_hi (by norm_num)
      have hmax_nn : 0 ≤ max ((p : ℝ) / q ^ 2)
          (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
            ((p : ℝ) ^ 2 / (q * R ^ 2))) := le_trans (by positivity) (le_max_left _ _)
      refine (mul_le_mul hCB hmax_le hmax_nn (by positivity)).trans ?_
      rw [show (52 : ℝ) * Real.exp ((1 / 25 : ℝ) * u * L) *
            ((1 / μ ^ 2) * Real.exp ((51 / 25 : ℝ) * u * L)) =
          (52 / μ ^ 2) * (Real.exp ((1 / 25 : ℝ) * u * L) * Real.exp ((51 / 25 : ℝ) * u * L)) by
          ring,
        ← Real.exp_add, regimeISampleConst1_def, regimeISampleConst2_def]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [huL_nn])) (by positivity)
    have hga := genericAssouad_minimaxRiskHomog_ge hr hlam_pos hp hq hm_lam hμ_det hn_ga
    refine le_trans ?_ hga
    have hp_sq_ge : 1 / (16 * μ ^ 2) ≤ (p : ℝ) ^ 2 := by
      have hp_ge_quarter : 1 / (4 * μ) ≤ (p : ℝ) := by
        calc 1 / (4 * μ) = (regimeAuxConst2 / μ) / 2 := by rw [regimeAuxConst2_def]; ring
          _ ≤ (p : ℝ) := hp_lo_p
      calc 1 / (16 * μ ^ 2) = (1 / (4 * μ)) ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp_ge_quarter 2
    have hexp_cmp : Real.exp (regimeIRiskConst * u) ≤ 1 / missingMomentBoundB r lam q := by
      refine (Real.exp_le_exp.mpr ?_).trans hinv_B_lo
      rw [regimeIRiskConst_def]
      linarith only [hu_pos]
    have hconst_cmp : regimeIRiskConst ≤ genericAssouadRiskConst / 16 := by
      rw [regimeIRiskConst_def, show genericAssouadRiskConst = 1 / 416 from rfl]
      norm_num
    have hB_pos := missingMomentBoundB_pos r hlam_pos hq_pos
    have hga_pos := genericAssouadRiskConst_pos
    calc (regimeIRiskConst / ((n : ℝ) * q * μ ^ 2)) * Real.exp (regimeIRiskConst * u)
        ≤ ((genericAssouadRiskConst / 16) / ((n : ℝ) * q * μ ^ 2)) *
            (1 / missingMomentBoundB r lam q) :=
          mul_le_mul (div_le_div_of_nonneg_right hconst_cmp (by positivity)) hexp_cmp
            (by positivity) (by positivity)
      _ = genericAssouadRiskConst * (1 / (16 * μ ^ 2)) *
            (1 / ((n : ℝ) * q * missingMomentBoundB r lam q)) := by ring
      _ ≤ genericAssouadRiskConst * (p : ℝ) ^ 2 *
            (1 / ((n : ℝ) * q * missingMomentBoundB r lam q)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp_sq_ge hga_pos.le) (by positivity)
      _ = genericAssouadRiskConst *
            ((p : ℝ) ^ 2 / ((n : ℝ) * q * missingMomentBoundB r lam q)) := by ring

/-- Existential formulation of the Regime I minimax risk lower bound ($R\mu \le \sqrt{q}$). -/
theorem exists_lower_bound_regime_I :
    ∃ c > 0, ∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ} {R μ q : ℝ},
      0 < R → μ ∈ Set.Ioc (0 : ℝ) (1 / 3) → q ∈ Set.Ioc (0 : ℝ) 1 →
      R * μ ≤ Real.sqrt q →
      max (C₀ / (q * μ ^ 2 * R ^ 2))
          ((C₁ / μ ^ 2) *
            Real.exp (C₂ * (R / Real.sqrt q) * Real.log (Real.exp 1 / q))) ≤ (n : ℝ) →
      (c / ((n : ℝ) * q * μ ^ 2)) * Real.exp (c * (R / Real.sqrt q)) ≤
        minimaxRiskHomog n R μ q :=
  ⟨regimeIRiskConst, regimeIRiskConst_pos,
   regimeISampleConst0, regimeISampleConst0_pos,
   regimeISampleConst1, regimeISampleConst1_pos,
   regimeISampleConst2, regimeISampleConst2_pos,
   fun hR hμ hq hRμ hn ↦ regimeI_minimaxRiskHomog_ge hR hμ hq hRμ hn⟩

end RegimeI

/-! ### Regimes II–III minimax lower bound ($R\mu > \sqrt{q}$) -/

section RegimesIIAndIII

/-- Universal prefactor sample-size constant $C_0 = 3600$ in Regimes II–III. -/
def regimesIIAndIIISampleConst0 : ℝ := 3600

lemma regimesIIAndIIISampleConst0_def : regimesIIAndIIISampleConst0 = 3600 := rfl

/-- Strict positivity of `regimesIIAndIIISampleConst0`. -/
theorem regimesIIAndIIISampleConst0_pos : 0 < regimesIIAndIIISampleConst0 := by
  norm_num [regimesIIAndIIISampleConst0_def]

/-- Universal exponential sample-size constant $C_1 = 3$ in Regimes II–III. -/
def regimesIIAndIIISampleConst1 : ℝ := 3

lemma regimesIIAndIIISampleConst1_def : regimesIIAndIIISampleConst1 = 3 := rfl

/-- Strict positivity of `regimesIIAndIIISampleConst1`. -/
theorem regimesIIAndIIISampleConst1_pos : 0 < regimesIIAndIIISampleConst1 := by
  norm_num [regimesIIAndIIISampleConst1_def]

/-- Universal prefactor risk constant $c_0 > 0$ in Regimes II–III. -/
noncomputable def regimesIIAndIIIRiskConst0 : ℝ :=
  min (genericAssouadRiskConst / 16) moderateMuRiskConst0

lemma regimesIIAndIIIRiskConst0_def :
    regimesIIAndIIIRiskConst0 = min (genericAssouadRiskConst / 16) moderateMuRiskConst0 := rfl

/-- Strict positivity of `regimesIIAndIIIRiskConst0`. -/
theorem regimesIIAndIIIRiskConst0_pos : 0 < regimesIIAndIIIRiskConst0 :=
  lt_min (div_pos genericAssouadRiskConst_pos (by norm_num)) moderateMuRiskConst0_pos

/-- Universal exponent risk constant $c_1 > 0$ in Regimes II–III. -/
noncomputable def regimesIIAndIIIRiskConst1 : ℝ :=
  min (regimeAuxConst1 / 3) moderateMuRiskConst1

lemma regimesIIAndIIIRiskConst1_def :
    regimesIIAndIIIRiskConst1 = min (regimeAuxConst1 / 3) moderateMuRiskConst1 := rfl

/-- Strict positivity of `regimesIIAndIIIRiskConst1`. -/
theorem regimesIIAndIIIRiskConst1_pos : 0 < regimesIIAndIIIRiskConst1 :=
  lt_min (div_pos regimeAuxConst1_pos (by norm_num)) moderateMuRiskConst1_pos

/-- Minimax risk lower bound across Regimes II and III ($R\mu > \sqrt{q}$): for $R > 0$,
$\mu \in (0, 1 / 3]$, and $q \in (0, 1]$, under the sample-size condition
$n \ge \frac{C_0}{\mu^2} \exp\bigl(\frac{C_1}{\mu} \log(e / q)\bigr)$,
$$\mathfrak{R}_n(R, \mu, q) \ge \frac{c_0}{n q \mu^2}
  \exp\Bigl\{\frac{c_1}{\mu} \log\Bigl(1 + \frac{1 - q}{q}\min\{R^2\mu^2, 1\}\Bigr)\Bigr\}.$$ -/
theorem regimesIIAndIII_minimaxRiskHomog_ge {n : ℕ} {R μ q : ℝ}
    (hR : 0 < R) (hμ : μ ∈ Set.Ioc (0 : ℝ) (1 / 3)) (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hRμ : Real.sqrt q < R * μ)
    (hn : (regimesIIAndIIISampleConst0 / μ ^ 2) *
        Real.exp ((regimesIIAndIIISampleConst1 / μ) * Real.log (Real.exp 1 / q)) ≤ (n : ℝ)) :
    (regimesIIAndIIIRiskConst0 / ((n : ℝ) * q * μ ^ 2)) *
      Real.exp ((regimesIIAndIIIRiskConst1 / μ) *
        Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1)) ≤
      minimaxRiskHomog n R μ q := by
  have hμ_pos : 0 < μ := hμ.1
  have hq_pos : 0 < q := hq.1
  let h : ℝ := min (R * μ) 1
  have hsqrt_le_h : Real.sqrt q ≤ h := le_min hRμ.le (Real.sqrt_le_one.mpr hq.2)
  have hh_pos : 0 < h := lt_of_lt_of_le (Real.sqrt_pos.mpr hq_pos) hsqrt_le_h
  have hh_le_one : h ≤ 1 := min_le_right _ _
  have hh_le_Rμ : h ≤ R * μ := min_le_left _ _
  have hh_sq : h ^ 2 = min (R ^ 2 * μ ^ 2) 1 := by
    dsimp [h]
    rcases le_total (R * μ) 1 with hle | hle
    · have hprod_pos : 0 < R * μ := mul_pos hR hμ_pos
      rw [min_eq_left hle, min_eq_left (by nlinarith only [hprod_pos, hle])]
      ring
    · rw [min_eq_right hle, min_eq_right (by nlinarith only [hle] : 1 ≤ R ^ 2 * μ ^ 2), one_pow]
  have harg_ge1 : 1 ≤ 1 + (1 - q) / q * h ^ 2 := by
    have hnn : 0 ≤ (1 - q) / q * h ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hq.2) hq_pos.le) (sq_nonneg h)
    linarith only [hnn]
  have hlog_arg_nn : 0 ≤ Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1) := by
    rw [← hh_sq]
    exact Real.log_nonneg harg_ge1
  let L : ℝ := Real.log (Real.exp 1 / q)
  have hL_ge1 : 1 ≤ L := one_le_log_exp_one_div hq
  have hL_nn : 0 ≤ L := zero_le_one.trans hL_ge1
  by_cases hμ_crit : μ ≤ muCrit
  · let lam : ℝ := 2 * h
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hlam_le_two : lam ≤ 2 := by dsimp [lam]; linarith only [hh_le_one]
    have hlam_ge_sqrt : 2 * Real.sqrt q ≤ lam := by dsimp [lam]; linarith only [hsqrt_le_h]
    have hc1_mu_ge : 6 ≤ regimeAuxConst1 / μ := by
      have h1 := muCrit_le_regimeAuxConst1_div_six
      exact (le_div_iff₀ hμ_pos).mpr (by linarith only [hμ_crit, h1])
    let r : ℕ := Nat.floor ((regimeAuxConst1 / μ - 1) / 2)
    obtain ⟨hr, hm_lo, hm_hi⟩ := odd_param_bounds_of_six_le hc1_mu_ge
    have hm_lo_r : (2 / 3 : ℝ) * (regimeAuxConst1 / μ) ≤ 2 * (r : ℝ) + 1 := hm_lo
    have hm_hi_r : 2 * (r : ℝ) + 1 ≤ regimeAuxConst1 / μ := hm_hi
    have hc2_mu_ge : 2 ≤ regimeAuxConst2 / μ := by
      have h1 := muCrit_le_regimeAuxConst2_div_two
      exact (le_div_iff₀ hμ_pos).mpr (by linarith only [hμ_crit, h1])
    let p : ℕ := Nat.floor (regimeAuxConst2 / μ)
    obtain ⟨hp, hp_lo, hp_hi⟩ := floor_bounds_of_two_le hc2_mu_ge
    have hp_lo_p : (regimeAuxConst2 / μ) / 2 ≤ (p : ℝ) := hp_lo
    have hp_hi_p : (p : ℝ) ≤ regimeAuxConst2 / μ := hp_hi
    have hc1_pos := regimeAuxConst1_pos
    have hm_lam : (2 * (r : ℝ) + 1) * lam ≤ R / (4 * Real.sqrt 2) := by
      have hprod : (2 * (r : ℝ) + 1) * lam ≤ 2 * regimeAuxConst1 * R := by
        calc (2 * (r : ℝ) + 1) * lam
            ≤ (regimeAuxConst1 / μ) * (2 * (R * μ)) :=
              mul_le_mul hm_hi_r (by dsimp [lam]; linarith only [hh_le_Rμ])
                hlam_pos.le (by positivity)
          _ = 2 * regimeAuxConst1 * R := by field_simp [hμ_pos.ne']
      exact hprod.trans <| by
        calc 2 * regimeAuxConst1 * R
            ≤ 2 * (1 / (8 * Real.sqrt 2)) * R :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left regimeAuxConst1_le_inv_eight_mul_sqrt_two zero_le_two)
                hR.le
          _ = R / (4 * Real.sqrt 2) := by ring
    have hμ_det : μ ≤ (1 / 2) *
        min (1 / ((2 * (r : ℝ) + 1) * Real.cosh lam ^ 2)) (1 / (p : ℝ)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ?_ ?_
      · have hcosh_pos := Real.cosh_pos lam
        have hcosh_le : Real.cosh lam ^ 2 ≤ Real.cosh 2 ^ 2 :=
          pow_le_pow_left₀ hcosh_pos.le (cosh_le_cosh_of_nonneg hlam_pos.le hlam_le_two) 2
        have hprod_le : (2 * (r : ℝ) + 1) * Real.cosh lam ^ 2 ≤ 1 / (2 * μ) := by
          calc (2 * (r : ℝ) + 1) * Real.cosh lam ^ 2
              ≤ (regimeAuxConst1 / μ) * Real.cosh 2 ^ 2 :=
                mul_le_mul hm_hi_r hcosh_le (sq_nonneg _) (by positivity)
            _ ≤ ((1 / (2 * Real.cosh 2 ^ 2)) / μ) * Real.cosh 2 ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right regimeAuxConst1_le_inv_two_mul_cosh_two_sq hμ_pos.le)
                  (sq_nonneg _)
            _ = 1 / (2 * μ) := by
                have hc2_ne : Real.cosh 2 ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos 2).ne'
                field_simp [hc2_ne, hμ_pos.ne']
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hprod_le
        rw [one_div_mul_one_div_rev, le_div_iff₀ (by positivity)]
        linarith only [hmul]
      · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        have hp_le_inv : (p : ℝ) ≤ 1 / (2 * μ) :=
          hp_hi_p.trans_eq (by rw [regimeAuxConst2_def]; ring)
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hp_le_inv
        rw [one_div_mul_one_div_rev, le_div_iff₀ (by positivity)]
        linarith only [hmul]
    let t : ℝ := q / Real.sinh lam ^ 2
    have hsinh_lam_pos : 0 < Real.sinh lam := Real.sinh_pos_iff.mpr hlam_pos
    have ht_pos : 0 < t := div_pos hq_pos (sq_pos_of_pos hsinh_lam_pos)
    let z : ℝ := 1 / betaRate t
    have hz_pos : 0 < z := div_pos zero_lt_one (betaRate_pos ht_pos)
    have hzz1 : z * (z + 1) = Real.sinh lam ^ 2 / q := by
      dsimp [z, t]
      rw [inv_betaRate_mul_add_one ht_pos, one_div_div]
    have hsinh_ge_lam : lam ≤ Real.sinh lam := self_le_sinh_of_nonneg hlam_pos.le
    have h4h2_le : 4 * h ^ 2 / q ≤ z * (z + 1) := by
      rw [hzz1]
      refine div_le_div_of_nonneg_right ?_ hq_pos.le
      calc 4 * h ^ 2 = lam ^ 2 := by dsimp [lam]; ring
        _ ≤ Real.sinh lam ^ 2 := pow_le_pow_left₀ hlam_pos.le hsinh_ge_lam 2
    have hzz1_ge4 : 4 ≤ z * (z + 1) := by
      have hq_le_h2 : q ≤ h ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg q) hsqrt_le_h 2
        rwa [Real.sq_sqrt hq_pos.le] at hsq
      exact ((le_div_iff₀ hq_pos).mpr (by linarith only [hq_le_h2])).trans h4h2_le
    have hz_ge_43 : (4 / 3 : ℝ) ≤ z := by nlinarith only [hz_pos, hzz1_ge4]
    have hz_sq_ge : 1 + (1 - q) / q * h ^ 2 ≤ z ^ 2 := by
      have h1 : (1 - q) / q * h ^ 2 ≤ h ^ 2 / q := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [hq_pos, sq_nonneg h]) hq_pos.le
      have h2 : h ^ 2 / q ≤ z * (z + 1) / 4 := by
        have h4 : 4 * (h ^ 2 / q) ≤ z * (z + 1) := by
          rwa [show 4 * (h ^ 2 / q) = 4 * h ^ 2 / q by ring]
        linarith only [h4]
      have h3 : 1 + z * (z + 1) / 4 ≤ z ^ 2 := by nlinarith only [hz_ge_43]
      linarith only [h1, h2, h3]
    have hm_25_mu : ((2 * r + 1 : ℕ) : ℝ) * 2 ≤ (1 / 25 : ℝ) / μ := by
      push_cast
      calc (2 * (r : ℝ) + 1) * 2 ≤ (regimeAuxConst1 / μ) * 2 :=
            mul_le_mul_of_nonneg_right hm_hi_r zero_le_two
        _ = (1 / 25 : ℝ) / μ := by rw [regimeAuxConst1_def]; ring
    have hinv_B_lo :
        Real.exp (((regimeAuxConst1 / 3) / μ) *
          Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1)) ≤
          1 / missingMomentBoundB r lam q := by
      rw [missingMomentBoundB_def, ← one_div_pow, ← hh_sq]
      change _ ≤ z ^ (2 * r + 1)
      have harg_pos : 0 < 1 + (1 - q) / q * h ^ 2 := lt_of_lt_of_le zero_lt_one harg_ge1
      have hlog_z : (1 / 2 : ℝ) * Real.log (1 + (1 - q) / q * h ^ 2) ≤ Real.log z := by
        have hlog2 := Real.log_le_log harg_pos hz_sq_ge
        rw [Real.log_pow] at hlog2
        push_cast at hlog2
        linarith only [hlog2]
      rw [← Real.exp_log (pow_pos hz_pos (2 * r + 1)), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hhalf_log_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + (1 - q) / q * h ^ 2) :=
        mul_nonneg (by norm_num) (Real.log_nonneg harg_ge1)
      calc ((regimeAuxConst1 / 3) / μ) * Real.log (1 + (1 - q) / q * h ^ 2)
          = ((2 / 3 : ℝ) * (regimeAuxConst1 / μ)) *
              ((1 / 2 : ℝ) * Real.log (1 + (1 - q) / q * h ^ 2)) := by ring
        _ ≤ ((2 * r + 1 : ℕ) : ℝ) * Real.log z := by
            push_cast
            exact mul_le_mul hm_lo_r hlog_z hhalf_log_nn (by positivity)
    have hinv_B_hi :
        1 / missingMomentBoundB r lam q ≤ Real.exp (((1 / 25 : ℝ) / μ) * L) := by
      rw [missingMomentBoundB_def, ← one_div_pow]
      change z ^ (2 * r + 1) ≤ _
      have hsinh_le6 : Real.sinh lam ≤ 6 :=
        (sinh_le_three_mul_of_le_two hlam_pos.le hlam_le_two).trans (by linarith only [hlam_le_two])
      have hz2_le : z ^ 2 ≤ 36 / q ^ 2 := by
        have h1 : z ^ 2 ≤ z * (z + 1) := by nlinarith only [hz_pos]
        rw [hzz1] at h1
        refine h1.trans ?_
        have hnum : Real.sinh lam ^ 2 ≤ 36 :=
          (pow_le_pow_left₀ hsinh_lam_pos.le hsinh_le6 2).trans_eq (by norm_num)
        have hq1 := hq.2
        have hq2 : q ^ 2 ≤ q := by nlinarith only [hq1, hq_pos]
        exact (div_le_div_of_nonneg_right hnum hq_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hq_pos) hq2)
      have hz_le_6q : z ≤ 6 / q := by
        have h6q_pos : 0 < 6 / q := by positivity
        have hsq : z ^ 2 ≤ (6 / q) ^ 2 := hz2_le.trans_eq (by ring)
        nlinarith only [hz_pos, h6q_pos, hsq]
      have hz_le_exp : z ≤ Real.exp (2 * L) := by
        have hq1 := hq.2
        have h6_le_7 : 6 / q ≤ 7 / q ^ 2 := by
          rw [div_le_div_iff₀ hq_pos (sq_pos_of_pos hq_pos)]
          nlinarith only [hq1, hq_pos]
        exact (hz_le_6q.trans h6_le_7).trans (seven_div_sq_le_exp_two_mul_log hq)
      calc z ^ (2 * r + 1)
          ≤ (Real.exp (2 * L)) ^ (2 * r + 1) := pow_le_pow_left₀ hz_pos.le hz_le_exp (2 * r + 1)
        _ = Real.exp (((2 * r + 1 : ℕ) : ℝ) * (2 * L)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (((1 / 25 : ℝ) / μ) * L) := by
            refine Real.exp_le_exp.mpr ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hm_25_mu hL_nn
    have hn_ga : (genericAssouadSampleConst / missingMomentBoundB r lam q) *
        max ((p : ℝ) / q ^ 2)
          (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
            ((p : ℝ) ^ 2 / (q * R ^ 2))) ≤ (n : ℝ) := by
      refine le_trans ?_ hn
      have h1_le_inv_mu : 1 ≤ 1 / μ := (one_le_div hμ_pos).mpr (by linarith only [hμ.2])
      have hp_le_inv_mu2 : (p : ℝ) ≤ 1 / μ ^ 2 := by
        have h1 : (p : ℝ) ≤ 1 / (2 * μ) := hp_hi_p.trans_eq (by rw [regimeAuxConst2_def]; ring)
        refine h1.trans ?_
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hμ_pos)]
        have hmu3 := hμ.2
        nlinarith only [hmu3, hμ_pos]
      have hinv_q2 : 1 / q ^ 2 ≤ Real.exp ((2 / μ) * L) := by
        have h1 : 1 / q ^ 2 ≤ 7 / q ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg q)
        have h2_le : 2 * L ≤ (2 / μ) * L := by
          rw [show (2 / μ : ℝ) = 2 * (1 / μ) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [h1_le_inv_mu]) hL_nn
        exact (h1.trans (seven_div_sq_le_exp_two_mul_log hq)).trans (Real.exp_le_exp.mpr h2_le)
      have hinv_q : 1 / q ≤ Real.exp ((2 / μ) * L) := by
        have hq1 := hq.2
        have h1 : 1 / q ≤ 1 / q ^ 2 := by
          rw [div_le_div_iff₀ hq_pos (sq_pos_of_pos hq_pos)]
          nlinarith only [hq1, hq_pos]
        exact h1.trans hinv_q2
      have hG_pos := witnessFactorG_pos lam
      have hG_pow : (witnessFactorG lam) ^ (2 * r + 1) ≤ Real.exp (((1 / 25 : ℝ) / μ) * L) := by
        have hG := witnessFactorG_le_exp_two_mul_log hq hlam_ge_sqrt
        calc (witnessFactorG lam) ^ (2 * r + 1)
            ≤ (Real.exp (2 * L)) ^ (2 * r + 1) :=
              pow_le_pow_left₀ hG_pos.le hG (2 * r + 1)
          _ = Real.exp (((2 * r + 1 : ℕ) : ℝ) * (2 * L)) := (Real.exp_nat_mul _ _).symm
          _ ≤ Real.exp (((1 / 25 : ℝ) / μ) * L) := by
              refine Real.exp_le_exp.mpr ?_
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hm_25_mu hL_nn
      have h2_le_51 : (2 / μ) * L ≤ ((51 / 25 : ℝ) / μ) * L :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ_pos.le) hL_nn
      have hterm1 : (p : ℝ) / q ^ 2 ≤ (1 / μ ^ 2) * Real.exp (((51 / 25 : ℝ) / μ) * L) := by
        rw [div_eq_mul_one_div]
        refine (mul_le_mul hp_le_inv_mu2 hinv_q2 (by positivity) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2_le_51) (by positivity)
      have hterm2 : (p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1) ≤
          (1 / μ ^ 2) * Real.exp (((51 / 25 : ℝ) / μ) * L) := by
        rw [div_eq_mul_one_div, mul_assoc]
        refine (mul_le_mul hp_le_inv_mu2
          (mul_le_mul hinv_q hG_pow (by positivity) (by positivity))
          (by positivity) (by positivity)).trans ?_
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [← add_mul, ← add_div]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ_pos.le) hL_nn
      have hterm3 : (p : ℝ) ^ 2 / (q * R ^ 2) ≤
          (1 / μ ^ 2) * Real.exp (((51 / 25 : ℝ) / μ) * L) := by
        have hq_lt_R2mu2 : q < R ^ 2 * μ ^ 2 := by
          have hsq := pow_lt_pow_left₀ hRμ (Real.sqrt_nonneg q) two_ne_zero
          rwa [Real.sq_sqrt hq_pos.le, mul_pow] at hsq
        have hp2_le : (p : ℝ) ^ 2 ≤ 1 / (4 * μ ^ 2) := by
          have h1 : (p : ℝ) ≤ 1 / (2 * μ) := hp_hi_p.trans_eq (by rw [regimeAuxConst2_def]; ring)
          exact (pow_le_pow_left₀ (Nat.cast_nonneg p) h1 2).trans_eq (by ring)
        have hden_ge : q ^ 2 / μ ^ 2 ≤ q * R ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hμ_pos)]
          nlinarith only [hq_pos, hq_lt_R2mu2]
        have hquot_le : (p : ℝ) ^ 2 / (q * R ^ 2) ≤ 1 / q ^ 2 := by
          calc (p : ℝ) ^ 2 / (q * R ^ 2)
              ≤ (1 / (4 * μ ^ 2)) / (q ^ 2 / μ ^ 2) :=
                div_le_div₀ (by positivity) hp2_le (by positivity) hden_ge
            _ = (1 / 4 : ℝ) * (1 / q ^ 2) := by field_simp [hq_pos.ne', hμ_pos.ne']
            _ ≤ 1 / q ^ 2 := by
                have hnn : 0 ≤ 1 / q ^ 2 := by positivity
                linarith only [hnn]
        have hmu3 := hμ.2
        have h1_le_inv_mu2 : (1 : ℝ) ≤ 1 / μ ^ 2 :=
          (one_le_div (sq_pos_of_pos hμ_pos)).mpr (by nlinarith only [hmu3, hμ_pos])
        calc (p : ℝ) ^ 2 / (q * R ^ 2)
            ≤ 1 * (1 / q ^ 2) := by rw [one_mul]; exact hquot_le
          _ ≤ (1 / μ ^ 2) * Real.exp ((2 / μ) * L) :=
              mul_le_mul h1_le_inv_mu2 hinv_q2 (by positivity) (by positivity)
          _ ≤ (1 / μ ^ 2) * Real.exp (((51 / 25 : ℝ) / μ) * L) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2_le_51) (by positivity)
      have hmax_le : max ((p : ℝ) / q ^ 2)
          (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
            ((p : ℝ) ^ 2 / (q * R ^ 2))) ≤
          (1 / μ ^ 2) * Real.exp (((51 / 25 : ℝ) / μ) * L) :=
        max_le hterm1 (max_le hterm2 hterm3)
      have hCB : genericAssouadSampleConst / missingMomentBoundB r lam q ≤
          52 * Real.exp (((1 / 25 : ℝ) / μ) * L) := by
        rw [show genericAssouadSampleConst = 52 from rfl, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv_B_hi (by norm_num)
      have hmax_nn : 0 ≤ max ((p : ℝ) / q ^ 2)
          (max ((p : ℝ) / q * (witnessFactorG lam) ^ (2 * r + 1))
            ((p : ℝ) ^ 2 / (q * R ^ 2))) := le_trans (by positivity) (le_max_left _ _)
      refine (mul_le_mul hCB hmax_le hmax_nn (by positivity)).trans ?_
      rw [show (52 : ℝ) * Real.exp (((1 / 25 : ℝ) / μ) * L) *
            ((1 / μ ^ 2) * Real.exp (((51 / 25 : ℝ) / μ) * L)) =
          (52 / μ ^ 2) *
            (Real.exp (((1 / 25 : ℝ) / μ) * L) * Real.exp (((51 / 25 : ℝ) / μ) * L)) by ring,
        ← Real.exp_add, regimesIIAndIIISampleConst0_def, regimesIIAndIIISampleConst1_def]
      refine mul_le_mul (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg μ))
        (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
      rw [← add_mul, ← add_div]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hμ_pos.le) hL_nn
    have hga := genericAssouad_minimaxRiskHomog_ge hr hlam_pos hp hq hm_lam hμ_det hn_ga
    refine le_trans ?_ hga
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le
      (by rw [regimesIIAndIIISampleConst0_def]; positivity) hn
    have hp_sq_ge : 1 / (16 * μ ^ 2) ≤ (p : ℝ) ^ 2 := by
      have hp_ge_quarter : 1 / (4 * μ) ≤ (p : ℝ) := by
        calc 1 / (4 * μ) = (regimeAuxConst2 / μ) / 2 := by rw [regimeAuxConst2_def]; ring
          _ ≤ (p : ℝ) := hp_lo_p
      calc 1 / (16 * μ ^ 2) = (1 / (4 * μ)) ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hp_ge_quarter 2
    have hc0_le : regimesIIAndIIIRiskConst0 ≤ genericAssouadRiskConst / 16 := min_le_left _ _
    have hc1_le : regimesIIAndIIIRiskConst1 ≤ regimeAuxConst1 / 3 := min_le_left _ _
    have hexp_cmp :
        Real.exp ((regimesIIAndIIIRiskConst1 / μ) *
          Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1)) ≤
        1 / missingMomentBoundB r lam q :=
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1_le hμ_pos.le)
          hlog_arg_nn)).trans hinv_B_lo
    have hga_pos := genericAssouadRiskConst_pos
    have hB_pos := missingMomentBoundB_pos r hlam_pos hq_pos
    calc (regimesIIAndIIIRiskConst0 / ((n : ℝ) * q * μ ^ 2)) *
          Real.exp ((regimesIIAndIIIRiskConst1 / μ) *
            Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1))
        ≤ ((genericAssouadRiskConst / 16) / ((n : ℝ) * q * μ ^ 2)) *
            (1 / missingMomentBoundB r lam q) :=
          mul_le_mul (div_le_div_of_nonneg_right hc0_le (by positivity)) hexp_cmp
            (by positivity) (by positivity)
      _ = genericAssouadRiskConst * (1 / (16 * μ ^ 2)) *
            (1 / ((n : ℝ) * q * missingMomentBoundB r lam q)) := by ring
      _ ≤ genericAssouadRiskConst * (p : ℝ) ^ 2 *
            (1 / ((n : ℝ) * q * missingMomentBoundB r lam q)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp_sq_ge hga_pos.le) (by positivity)
      _ = genericAssouadRiskConst *
            ((p : ℝ) ^ 2 / ((n : ℝ) * q * missingMomentBoundB r lam q)) := by ring
  · have hμ_gt : muCrit < μ := not_le.mp hμ_crit
    have hn_mod : moderateMuSampleConst / q ^ 3 ≤ (n : ℝ) := by
      refine le_trans ?_ hn
      have hmu3 := hμ.2
      have h1_le_inv_mu2 : (1 : ℝ) ≤ 1 / μ ^ 2 :=
        (one_le_div (sq_pos_of_pos hμ_pos)).mpr (by nlinarith only [hmu3, hμ_pos])
      have hpref : moderateMuSampleConst ≤ regimesIIAndIIISampleConst0 / μ ^ 2 := by
        rw [moderateMuSampleConst_def, regimesIIAndIIISampleConst0_def, div_eq_mul_one_div]
        linarith only [h1_le_inv_mu2]
      have h1_le_inv_mu : (1 : ℝ) ≤ 1 / μ := (one_le_div hμ_pos).mpr (by linarith only [hmu3])
      have hlog_inv_le_L : Real.log (1 / q) ≤ L := by
        dsimp [L]
        rw [Real.log_div (Real.exp_ne_zero 1) hq_pos.ne', Real.log_exp, one_div, Real.log_inv]
        linarith
      have hlog_nn : 0 ≤ Real.log (1 / q) := Real.log_nonneg ((one_le_div hq_pos).mpr hq.2)
      have hexp_ge : 1 / q ^ 3 ≤ Real.exp ((regimesIIAndIIISampleConst1 / μ) * L) := by
        rw [← one_div_pow, ← Real.exp_log (pow_pos (div_pos zero_lt_one hq_pos) 3),
          Real.log_pow, regimesIIAndIIISampleConst1_def]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have h3_le : (3 : ℝ) ≤ 3 / μ := by
          rw [div_eq_mul_one_div]
          linarith only [h1_le_inv_mu]
        exact mul_le_mul h3_le hlog_inv_le_L hlog_nn (by positivity)
      have hsc0_pos := regimesIIAndIIISampleConst0_pos
      rw [div_eq_mul_one_div moderateMuSampleConst]
      exact mul_le_mul hpref hexp_ge (by positivity) (by positivity)
    have hmod := moderateMu_minimaxRiskHomog_ge ⟨hμ_gt, hμ.2⟩ hq hRμ hn_mod
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le
      (by rw [moderateMuSampleConst_def]; positivity) hn_mod
    have hc0_le : regimesIIAndIIIRiskConst0 ≤ moderateMuRiskConst0 := min_le_right _ _
    have hc1_le : regimesIIAndIIIRiskConst1 ≤ moderateMuRiskConst1 := min_le_right _ _
    have hmod0_pos := moderateMuRiskConst0_pos
    refine le_trans ?_ hmod
    exact mul_le_mul (div_le_div_of_nonneg_right hc0_le (by positivity))
      (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1_le hμ_pos.le) hlog_arg_nn))
      (by positivity) (by positivity)

/-- Existential formulation of the Regimes II–III minimax risk lower bound ($R\mu > \sqrt{q}$). -/
theorem exists_lower_bound_regimes_II_III :
    ∃ c₀ > 0, ∃ c₁ > 0, ∃ C₀ > 0, ∃ C₁ > 0, ∀ {n : ℕ} {R μ q : ℝ},
      0 < R → μ ∈ Set.Ioc (0 : ℝ) (1 / 3) → q ∈ Set.Ioc (0 : ℝ) 1 →
      Real.sqrt q < R * μ →
      (C₀ / μ ^ 2) * Real.exp ((C₁ / μ) * Real.log (Real.exp 1 / q)) ≤ (n : ℝ) →
      (c₀ / ((n : ℝ) * q * μ ^ 2)) *
        Real.exp ((c₁ / μ) *
          Real.log (1 + (1 - q) / q * min (R ^ 2 * μ ^ 2) 1)) ≤
        minimaxRiskHomog n R μ q :=
  ⟨regimesIIAndIIIRiskConst0, regimesIIAndIIIRiskConst0_pos,
   regimesIIAndIIIRiskConst1, regimesIIAndIIIRiskConst1_pos,
   regimesIIAndIIISampleConst0, regimesIIAndIIISampleConst0_pos,
   regimesIIAndIIISampleConst1, regimesIIAndIIISampleConst1_pos,
   fun hR hμ hq hRμ hn ↦ regimesIIAndIII_minimaxRiskHomog_ge hR hμ hq hRμ hn⟩

end RegimesIIAndIII

end Papers.arxiv_2610_07292
