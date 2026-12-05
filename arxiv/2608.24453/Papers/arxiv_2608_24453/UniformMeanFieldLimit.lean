module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24453.FiniteSynchronization
public import Papers.arxiv_2608_24453.ReducedDynamicsEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform-in-Time Mean-Field Limit and Convergence Rates

This module formalizes the culminating results of `MFL_CL_connection.tex` in Kuehn and Landi,
*Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold*
(`arXiv:2608.24453`), proved under standard Lean axioms.

## Main declarations

- `trajWassersteinErr`, `trajWassersteinErr_nonneg`, `trajWassersteinErr_le_pi`:
  real-valued $p$-Wasserstein error between the finite-$N$ empirical trajectory
  $\mu^N(\theta^N(t))$ and the Ott–Antonsen limit $f_{\alpha_0, \beta(t)}$.
- `trajWassersteinErr_rpow_le_regimeI`, `trajWassersteinErr_rpow_le_regimeII_gt_one`,
  `trajWassersteinErr_le_regimeII_one`: explicit splitting-time master bounds on $[0, \tau_N]$
  and $[\tau_N, +\infty)$ for $p > 1$ and $p = 1$.
- `unif_MFL_pos`, `unif_MFL_pos_uniform`, `reduced3DSolution_beta_le_mul_exp`, `unif_MFL_zero`:
  Theorem `\label{unif_MFL}` for both $\beta(0) \in (0, 1)$ (`\eqref{uniform_MFL_eq}`) and
  $\beta(0) = 0$ (`\eqref{long-time_behaviour}`).
- `unif_MFL_rate_gt_one`, `unif_MFL_rate_one`, `unif_MFL_rate_beta_zero`:
  the Corollary giving quantitative uniform-in-time rates $O(N^{-p/(1+9p)})$ for $p > 1$,
  $O(N^{-1/10}(\ln N)^{9/10})$ for $p = 1$, and $O(N^{-1})$ when $\beta(0) = \beta_N(0) = 0$.
- `log_le_rpow_div_exp_mul`, `unif_MFL_rate_one_eps`, `trajWassersteinErr_mono_of_le`,
  `trajWassersteinErr_le_pi_mul_rpow_of_le`: closing elementary log-power and Wasserstein
  exponent-comparison inequalities.
- `unif_MFL_nonvacuity_witness`: joint intended-domain non-vacuity witness satisfying all
  hypotheses of the main theorems simultaneously.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24453

/-- Positivity of `2 * π` for the circle `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosUnifMFL : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Trajectory Wasserstein Error and Elementary Inequalities -/

section TrajectoryErrorAndHelpers

/-- Pointwise $p$-Wasserstein error between the finite-$N$ empirical trajectory
$\mu^N(\theta(\alpha_N(t), \beta_N(t), A_N(t)))$ and the Ott–Antonsen limit
$f_{\alpha_0, \beta(t)}$. -/
noncomputable def trajWassersteinErr (p K : ℝ) (N : ℕ) [NeZero N]
    (α_N β_N A_N : ℝ → ℝ) (α₀ β₀ t : ℝ) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
    (oaMeasure α₀ (oaBeta K β₀ t))).toReal

theorem trajWassersteinErr_def (p K : ℝ) (N : ℕ) [NeZero N]
    (α_N β_N A_N : ℝ → ℝ) (α₀ β₀ t : ℝ) :
    trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
        (oaMeasure α₀ (oaBeta K β₀ t))).toReal := by rfl

theorem trajWassersteinErr_nonneg (p K : ℝ) (N : ℕ) [NeZero N]
    (α_N β_N A_N : ℝ → ℝ) (α₀ β₀ t : ℝ) :
    0 ≤ trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t :=
  ENNReal.toReal_nonneg

private lemma wassersteinEDist_toReal_le_pi (μ ν : Measure (AddCircle (2 * Real.pi)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤ Real.pi := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hW := TauCeti.wassersteinEDist_rpow_le_lintegral (X := AddCircle (2 * Real.pi))
    measurable_edist (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top hcoup
  rw [ENNReal.toReal_ofReal hp_pos.le] at hW
  have hint : ∫⁻ z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
      edist z.1 z.2 ^ p ∂(μ.prod ν) ≤ (ENNReal.ofReal Real.pi) ^ p := by
    have hle : ∫⁻ z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        edist z.1 z.2 ^ p ∂(μ.prod ν) ≤
        ∫⁻ _ : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
          (ENNReal.ofReal Real.pi) ^ p ∂(μ.prod ν) :=
      lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
        (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (dist_addCircle_le_pi z.1 z.2))
        hp_pos.le
    refine hle.trans_eq ?_
    rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ,
      mul_one, mul_one]
  have hpow : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤ Real.pi ^ p := by
    rw [ENNReal.toReal_rpow]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((hW.trans hint).trans_eq (ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le hp_pos.le))
  have hroot := Real.rpow_le_rpow (by positivity) hpow (one_div_nonneg.mpr hp_pos.le)
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul Real.pi_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot

private lemma isProb_empirical_ansatz (N : ℕ) [NeZero N] (α β A : ℝ) :
    IsProbabilityMeasure (empiricalCircleMeasure (torusProj (ansatzPhiVec N α β A))) :=
  isProbabilityMeasure_empiricalCircleMeasure _

private lemma isProb_oa_t {K β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) (α₀ t : ℝ) :
    IsProbabilityMeasure (oaMeasure α₀ (oaBeta K β₀ t)) :=
  isProbabilityMeasure_oaMeasure α₀ (oaBeta_nonneg hβ₀0 t) (oaBeta_lt_one hβ₀0 hβ₀1 t)

theorem trajWassersteinErr_le_pi {p K : ℝ} (hp : 1 ≤ p) (N : ℕ) [NeZero N]
    (α_N β_N A_N : ℝ → ℝ) (α₀ : ℝ) {β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) (t : ℝ) :
    trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ≤ Real.pi := by
  have := isProb_empirical_ansatz N (α_N t) (β_N t) (A_N t)
  have := isProb_oa_t (K := K) hβ₀0 hβ₀1 α₀ t
  exact wassersteinEDist_toReal_le_pi _ _ hp

theorem trajWassersteinErr_bddAbove {p K : ℝ} (hp : 1 ≤ p) (N : ℕ) [NeZero N]
    (α_N β_N A_N : ℝ → ℝ) (α₀ : ℝ) {β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) (s : Set ℝ) :
    BddAbove ((fun t ↦ trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t) '' s) :=
  ⟨Real.pi, by rintro _ ⟨t, _, rfl⟩; exact trajWassersteinErr_le_pi hp N α_N β_N A_N α₀ hβ₀0 hβ₀1 t⟩

theorem trajWassersteinErr_rpow_bddAbove {p K : ℝ} (hp : 1 ≤ p) (N : ℕ) [NeZero N]
    (α_N β_N A_N : ℝ → ℝ) (α₀ : ℝ) {β₀ : ℝ} (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) (s : Set ℝ) :
    BddAbove ((fun t ↦ trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ^ p) '' s) :=
  ⟨Real.pi ^ p, by
    rintro _ ⟨t, _, rfl⟩
    exact Real.rpow_le_rpow (trajWassersteinErr_nonneg _ _ _ _ _ _ _ _ _)
      (trajWassersteinErr_le_pi hp N α_N β_N A_N α₀ hβ₀0 hβ₀1 t) (by linarith)⟩

/-- Elementary logarithmic growth bound `\ln x \le x^\varepsilon / (e \varepsilon)` for all
`\varepsilon > 0` and `x > 0`. -/
theorem log_le_rpow_div_exp_mul {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Real.log x ≤ x ^ ε / (Real.exp 1 * ε) := by
  have hy : 0 < x ^ ε / Real.exp 1 := div_pos (Real.rpow_pos_of_pos hx ε) (Real.exp_pos 1)
  have hlog := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (Real.rpow_pos_of_pos hx ε).ne' (Real.exp_pos 1).ne',
    Real.log_rpow hx, Real.log_exp] at hlog
  have h1 : ε * Real.log x ≤ x ^ ε / Real.exp 1 := by linarith
  have h2 := (le_div_iff₀' hε).mpr h1
  rwa [div_div] at h2

private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h1
  have h2 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma add3_rpow_le_three_rpow_mul {p a b c : ℝ} (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ p ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
  set m := max (max a b) c
  have hsum : a + b + c ≤ 3 * m := by
    linarith [le_trans (le_max_left a b) (le_max_left (max a b) c),
      le_trans (le_max_right a b) (le_max_left (max a b) c), le_max_right (max a b) c]
  have hm_nn : 0 ≤ m := le_trans ha (le_trans (le_max_left a b) (le_max_left (max a b) c))
  have h1 : (a + b + c) ^ p ≤ (3 * m) ^ p :=
    Real.rpow_le_rpow (by linarith) hsum hp
  rw [Real.mul_rpow (by norm_num) hm_nn] at h1
  have h2 : m ^ p ≤ a ^ p + b ^ p + c ^ p := by
    rcases le_total (max a b) c with h1' | h1'
    · rw [show m = c from max_eq_right h1']
      linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hb p]
    · rw [show m = max a b from max_eq_left h1']
      rcases le_total a b with h2' | h2'
      · rw [max_eq_right h2']; linarith [Real.rpow_nonneg ha p, Real.rpow_nonneg hc p]
      · rw [max_eq_left h2']; linarith [Real.rpow_nonneg hb p, Real.rpow_nonneg hc p]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma wassersteinEDist_toReal_triangle {p : ℝ} (hp : 1 ≤ p)
    (μ ν ρ : Measure (AddCircle (2 * Real.pi)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ρ).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal +
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) ν ρ).toReal := by
  have hp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp
  have hfin₁ : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_boundedSpace μ)).mp (TauCeti.hasFiniteMoment_of_boundedSpace ν)
  have hfin₂ : TauCeti.wassersteinEDist (ENNReal.ofReal p) ν ρ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_boundedSpace ν)).mp (TauCeti.hasFiniteMoment_of_boundedSpace ρ)
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist hp_ge μ ν ρ
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) htri).trans_eq
    (ENNReal.toReal_add hfin₁ hfin₂)

private lemma wassersteinEDist_dirac_dirac_toReal {p : ℝ} (hp : 1 ≤ p) (x y : ℝ) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (Measure.dirac (-x : AddCircle (2 * Real.pi)))
      (Measure.dirac (-y : AddCircle (2 * Real.pi)))).toReal ≤ |x - y| := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [TauCeti.wassersteinEDist_dirac_dirac (ENNReal.ofReal_ne_zero_iff.mpr hp_pos),
    edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_eq_norm]
  have hsub : (-x : AddCircle (2 * Real.pi)) - (-y : AddCircle (2 * Real.pi)) =
      ((y - x : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]; rfl
  rw [hsub]
  have hnorm : ‖((y - x : ℝ) : AddCircle (2 * Real.pi))‖ ≤ ‖y - x‖ :=
    QuotientAddGroup.norm_mk_le_norm
  simpa only [Real.norm_eq_abs, abs_sub_comm] using hnorm

private lemma one_sub_pow_sub_two_le_exp {N : ℕ} (hN : 3 ≤ N) {δ : ℝ} (hδ1 : δ < 1) :
    (1 - δ) ^ (N - 2) ≤ Real.exp 2 * Real.exp (-(δ * N)) := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hpow : (1 - δ) ^ (N - 2) ≤ Real.exp (-δ) ^ (N - 2) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ1.le) h1 (N - 2)
  rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at hpow
  refine hpow.trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma one_sub_one_sub_pow_ge_half {N : ℕ} {δ : ℝ} (hδ1 : δ < 1) (hδN : 1 ≤ δ * N) :
    (1 : ℝ) / 2 ≤ 1 - (1 - δ) ^ N := by
  have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hpow : (1 - δ) ^ N ≤ Real.exp (-δ) ^ N :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ1.le) h1 N
  rw [← Real.exp_nat_mul] at hpow
  have hexp_le : Real.exp ((N : ℝ) * (-δ)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he_ge
  linarith

private lemma hitTimeLog_anti_left {β₁ β₂ βtilde : ℝ} (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂)
    (hlt : β₂ < βtilde) (hβt : βtilde < 1) :
    hitTimeLog β₂ βtilde ≤ hitTimeLog β₁ βtilde := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hle
  have hβt0 : 0 < βtilde := hβ₂.trans hlt
  have hβ₂1 : β₂ < 1 := hlt.trans hβt
  have hβ₁1 : β₁ < 1 := hle.trans_lt hβ₂1
  rw [hitTimeLog_def, hitTimeLog_def]
  refine Real.log_le_log (div_pos (mul_pos (sq_pos_of_pos hβt0) (by nlinarith))
      (mul_pos (sq_pos_of_pos hβ₂) (by nlinarith))) ?_
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hβ₂) (by nlinarith))
    (mul_pos (sq_pos_of_pos hβ₁) (by nlinarith))]
  have hsq : β₁ ^ 2 ≤ β₂ ^ 2 := sq_le_sq' (by linarith) hle
  have hfac : 0 ≤ βtilde ^ 2 * (1 - βtilde ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith

end TrajectoryErrorAndHelpers

/-! ### 2. Explicit Splitting-Time Master Estimates (`\beta(0) \in (0, 1)`) -/

section MasterEstimates

private lemma regimeI_param_sum_le {K β₀ : ℝ} (hK : 0 < K) (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1)
    {N : ℕ} (hN : 3 ≤ N) (α₀ : ℝ) {α_N β_N A_N : ℝ → ℝ}
    (hsol : IsReduced3DSolution K N α_N β_N A_N) (hβN0 : 0 < β_N 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hmax : max β₀ (β_N 0) < 1 - δ) (hδN : 1 ≤ δ * N)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (splittingTime K β₀ β_N (1 - δ))) :
    |α_N t - α₀| + |β_N t - oaBeta K β₀ t| ≤
      |α_N 0 - α₀| + |β_N 0 - β₀| / (β₀ * Real.sqrt δ) +
        ((8 + 16 * Real.sqrt 3 / 9) * Real.exp 2 / β₀) * (Real.exp (-(δ * N)) / Real.sqrt δ) := by
  set βtilde : ℝ := 1 - δ
  have hβt1 : βtilde < 1 := by dsimp [βtilde]; linarith
  have hβ₀lt : β₀ < βtilde := lt_of_le_of_lt (le_max_left _ _) hmax
  have hβN0lt : β_N 0 < βtilde := lt_of_le_of_lt (le_max_right _ _) hmax
  have hβt0 : 0 ≤ βtilde := hβ₀0.le.trans hβ₀lt.le
  obtain ⟨hτ_pos, hbd, hboth, _, _⟩ :=
    splittingTime_bounds hK hN hβt1 hβ₀0.le hβ₀lt hsol hβN0lt (Or.inl hβ₀0)
  obtain ⟨_, _, hτ_le_min, hexp_le⟩ := hboth hβ₀0 hβN0
  set τ : ℝ := splittingTime K β₀ β_N βtilde
  have h1m_ge : δ ≤ 1 - βtilde ^ 2 := by dsimp [βtilde]; nlinarith
  have hratio_le : (βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2)) ≤
      1 / (β₀ ^ 2 * δ) := by
    have hnum : βtilde ^ 2 * (1 - β₀ ^ 2) ≤ 1 := by
      have h1 : βtilde ^ 2 ≤ 1 := by nlinarith [hβt0, hβt1]
      have h2 : 1 - β₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact div_le_div₀ zero_le_one hnum (mul_pos (sq_pos_of_pos hβ₀0) hδ0)
      (mul_le_mul_of_nonneg_left h1m_ge (sq_nonneg β₀))
  have hexp_bd : Real.exp ((K / 2) * τ) ≤ 1 / (β₀ * Real.sqrt δ) := by
    refine hexp_le.trans ((Real.sqrt_le_sqrt hratio_le).trans_eq ?_)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (sq_nonneg β₀),
      Real.sqrt_sq hβ₀0.le]
  have hKτ_bd : K * τ ≤ 2 / (β₀ * Real.sqrt δ) := by
    have hτ_le : τ ≤ hitTimeLog β₀ βtilde / K :=
      hτ_le_min.trans (div_le_div_of_nonneg_right (min_le_left _ _) hK.le)
    have h1 : K * τ ≤ hitTimeLog β₀ βtilde := by
      have := mul_le_mul_of_nonneg_left hτ_le hK.le
      rwa [mul_div_cancel₀ _ hK.ne'] at this
    have harg_pos : 0 < (βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2)) :=
      div_pos (mul_pos (sq_pos_of_pos (hβ₀0.trans hβ₀lt)) (by nlinarith))
        (mul_pos (sq_pos_of_pos hβ₀0) (by nlinarith))
    have h2 : hitTimeLog β₀ βtilde ≤ Real.log (1 / (β₀ ^ 2 * δ)) := by
      rw [hitTimeLog_def]; exact Real.log_le_log harg_pos hratio_le
    have h3 : 1 / (β₀ ^ 2 * δ) = (1 / (β₀ * Real.sqrt δ)) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hδ0.le]
    have h4 : Real.log ((1 / (β₀ * Real.sqrt δ)) ^ 2) = 2 * Real.log (1 / (β₀ * Real.sqrt δ)) := by
      rw [Real.log_pow]; norm_num
    have h5 : Real.log (1 / (β₀ * Real.sqrt δ)) ≤ 1 / (β₀ * Real.sqrt δ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [h3, h4] at h2
    have h6 : 2 * Real.log (1 / (β₀ * Real.sqrt δ)) ≤ 2 / (β₀ * Real.sqrt δ) := by
      have := mul_le_mul_of_nonneg_left h5 zero_le_two
      refine this.trans_eq ?_; ring
    exact h1.trans (h2.trans h6)
  set E : ℝ := βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2
  have hE_nn : 0 ≤ E := div_nonneg (pow_nonneg hβt0 _) (sq_nonneg _)
  have hE_bd : E ≤ 4 * Real.exp 2 * Real.exp (-(δ * N)) := by
    have hnum := one_sub_pow_sub_two_le_exp hN hδ1
    have hden_half := one_sub_one_sub_pow_ge_half (N := N) hδ1 hδN
    have hden_sq : (1 / 4 : ℝ) ≤ (1 - βtilde ^ N) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hden_half 2
      norm_num at hsq; exact hsq
    exact (div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 4) hden_sq).trans_eq
      (by ring)
  have hβ_err := estimate_finite_dim_parameters_beta hK hN hβt0 hβt1 hβ₀0.le hβ₀1 hsol
    hτ_pos.le hbd ht
  have hα_err := estimate_finite_dim_parameters_alpha hK hN hβt0 hβt1 α₀ hsol
    hτ_pos.le (fun s hs ↦ (hbd s hs).2) ht
  have hexp_mono : Real.exp ((K / 2) * t) ≤ 1 / (β₀ * Real.sqrt δ) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))).trans hexp_bd
  have hKt_le : K * t ≤ 2 / (β₀ * Real.sqrt δ) :=
    (mul_le_mul_of_nonneg_left ht.2 hK.le).trans hKτ_bd
  have hβ_bd : |β_N t - oaBeta K β₀ t| ≤
      |β_N 0 - β₀| / (β₀ * Real.sqrt δ) +
        (4 * Real.sqrt 3 / 9) * (1 / (β₀ * Real.sqrt δ)) * E := by
    have h1 : |β_N 0 - β₀| * Real.exp ((K / 2) * t) ≤ |β_N 0 - β₀| * (1 / (β₀ * Real.sqrt δ)) :=
      mul_le_mul_of_nonneg_left hexp_mono (abs_nonneg _)
    have h2 : (4 * Real.sqrt 3 / 9) * (Real.exp ((K / 2) * t) - 1) * E ≤
        (4 * Real.sqrt 3 / 9) * (1 / (β₀ * Real.sqrt δ)) * E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hE_nn
    linarith [hβ_err, show |β_N 0 - β₀| * (1 / (β₀ * Real.sqrt δ)) =
      |β_N 0 - β₀| / (β₀ * Real.sqrt δ) by ring]
  have hα_bd : |α_N t - α₀| ≤ |α_N 0 - α₀| + (2 / (β₀ * Real.sqrt δ)) * E := by
    have h1 : K * t * E ≤ (2 / (β₀ * Real.sqrt δ)) * E :=
      mul_le_mul_of_nonneg_right hKt_le hE_nn
    linarith [hα_err]
  have hE_term : (2 / (β₀ * Real.sqrt δ) + (4 * Real.sqrt 3 / 9) * (1 / (β₀ * Real.sqrt δ))) * E ≤
      ((8 + 16 * Real.sqrt 3 / 9) * Real.exp 2 / β₀) * (Real.exp (-(δ * N)) / Real.sqrt δ) := by
    have hcoeff : 2 / (β₀ * Real.sqrt δ) + (4 * Real.sqrt 3 / 9) * (1 / (β₀ * Real.sqrt δ)) =
        (2 + 4 * Real.sqrt 3 / 9) / (β₀ * Real.sqrt δ) := by ring
    rw [hcoeff]
    exact (mul_le_mul_of_nonneg_left hE_bd (by positivity)).trans_eq (by ring)
  linarith [hα_bd, hβ_bd, hE_term]

/-- Regime I ($t \in [0, \tau_N]$) explicit master bound for the $p$-Wasserstein error when
$\beta_0 \in (0, 1)$ and $\delta N \ge 1$. -/
theorem trajWassersteinErr_rpow_le_regimeI {K p β₀ : ℝ} (hK : 0 < K) (hp : 1 ≤ p)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) :
    ∃ C_I > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ (α₀ : ℝ) {α_N β_N A_N : ℝ → ℝ},
      IsReduced3DSolution K N α_N β_N A_N → 0 < β_N 0 →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → max β₀ (β_N 0) < 1 - δ → 1 ≤ δ * N →
      ∀ {t : ℝ}, t ∈ Set.Icc 0 (splittingTime K β₀ β_N (1 - δ)) →
        trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ^ p ≤
          C_I * (1 / (δ * N) ^ p + Real.exp (-(δ * N)) / δ ^ (5 / 2 : ℝ) +
            |β_N 0 - β₀| / δ ^ (5 / 2 : ℝ) + |α_N 0 - α₀| / δ ^ 2) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let A₁ : ℝ := 2 ^ p * (2 * Real.pi) ^ p
  let A₂ : ℝ := 2 ^ p * Real.pi ^ p * ((8 + 16 * Real.sqrt 3 / 9) * Real.exp 2 / β₀)
  let A₃ : ℝ := 2 ^ p * Real.pi ^ p / β₀
  let A₄ : ℝ := 2 ^ p * Real.pi ^ p
  let C_I : ℝ := max (max A₁ A₂) (max A₃ A₄)
  have hCI_pos : 0 < C_I := lt_of_lt_of_le (by positivity : 0 < A₁)
    (le_trans (le_max_left A₁ A₂) (le_max_left _ _))
  refine ⟨C_I, hCI_pos, ?_⟩
  intro N _ hN α₀ α_N β_N A_N hsol hβN0 δ hδ0 hδ1 hmax hδN t ht
  have hβmem := (isReduced3DSolution_iff.mp hsol).1
  set βtilde : ℝ := 1 - δ
  have hβt1 : βtilde < 1 := by dsimp [βtilde]; linarith
  have hβ₀lt : β₀ < βtilde := lt_of_le_of_lt (le_max_left _ _) hmax
  have hβN0lt : β_N 0 < βtilde := lt_of_le_of_lt (le_max_right _ _) hmax
  obtain ⟨_, hbd, _, _, _⟩ :=
    splittingTime_bounds hK hN hβt1 hβ₀0.le hβ₀lt hsol hβN0lt (Or.inl hβ₀0)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure
      (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t)))) :=
    isProbabilityMeasure_empiricalCircleMeasure _
  have : IsProbabilityMeasure (oaMeasure (α_N t) (β_N t)) :=
    isProbabilityMeasure_oaMeasure (α_N t) (hβmem t).1 (hβmem t).2
  have : IsProbabilityMeasure (oaMeasure α₀ (oaBeta K β₀ t)) :=
    isProbabilityMeasure_oaMeasure α₀ (oaBeta_nonneg hβ₀0.le t) (oaBeta_lt_one hβ₀0.le hβ₀1 t)
  set w₁ : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
    (oaMeasure (α_N t) (β_N t))).toReal
  set w₂ : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (oaMeasure (α_N t) (β_N t)) (oaMeasure α₀ (oaBeta K β₀ t))).toReal
  have htri : trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ≤ w₁ + w₂ :=
    wassersteinEDist_toReal_triangle hp _ _ _
  have hrpow_tri : trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ^ p ≤
      (2 : ℝ) ^ p * (w₁ ^ p + w₂ ^ p) :=
    (Real.rpow_le_rpow (trajWassersteinErr_nonneg _ _ _ _ _ _ _ _ _) htri hp_pos.le).trans
      (add_rpow_le_two_rpow_mul hp_pos.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hw₁ : w₁ ≤ 2 * Real.pi / (δ * N) := by
    have h1 := wassersteinEDist_empirical_ansatzPhiVec_le p (N := N) (α_N t) (A_N t)
      (hβmem t).1 (hβmem t).2
    have hβt_le : β_N t ≤ βtilde := (hbd t ht).2
    have hden : δ ≤ 1 - β_N t := by dsimp [βtilde] at hβt_le; linarith
    have hnum : Real.pi * (1 + β_N t) ≤ 2 * Real.pi := by nlinarith [(hβmem t).2, Real.pi_pos]
    calc w₁ ≤ (Real.pi * (1 + β_N t) / (1 - β_N t)) / N := h1
      _ ≤ (2 * Real.pi / δ) / N :=
          div_le_div_of_nonneg_right (div_le_div₀ (by positivity) hnum hδ0 hden) hNpos.le
      _ = 2 * Real.pi / (δ * N) := by rw [div_div]
  have hw₁p : w₁ ^ p ≤ (2 * Real.pi) ^ p * (1 / (δ * N) ^ p) := by
    have h1 := Real.rpow_le_rpow ENNReal.toReal_nonneg hw₁ hp_pos.le
    rw [Real.div_rpow (by positivity) (by positivity)] at h1
    simpa [div_eq_mul_inv] using h1
  have hw₂p : w₂ ^ p ≤ (Real.pi ^ p / δ ^ 2) * (|α_N t - α₀| + |β_N t - oaBeta K β₀ t|) := by
    have hlip := oaMeasure_lipschitz_wasserstein_explicit hp hβt1 (α_N t) α₀
      ⟨(hβmem t).1, (hbd t ht).2⟩ ⟨oaBeta_nonneg hβ₀0.le t, (hbd t ht).1⟩
    have h1 : 1 - βtilde = δ := by dsimp [βtilde]; ring
    have h2 : Real.pi ^ (p + 1) / (Real.pi * (1 - βtilde) ^ 2) = Real.pi ^ p / δ ^ 2 := by
      rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one]
      field_simp [Real.pi_pos.ne', hδ0.ne']
    rw [h2, abs_sub_comm α₀ (α_N t), abs_sub_comm (oaBeta K β₀ t) (β_N t)] at hlip
    exact hlip
  have hsum_param := regimeI_param_sum_le hK hβ₀0 hβ₀1 hN α₀ hsol hβN0 hδ0 hδ1 hmax hδN ht
  have hδ52 : δ ^ 2 * Real.sqrt δ = δ ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hδ0]
    norm_num
  have hw₂p_bd : w₂ ^ p ≤
      Real.pi ^ p * (|α_N 0 - α₀| / δ ^ 2) +
      (Real.pi ^ p / β₀) * (|β_N 0 - β₀| / δ ^ (5 / 2 : ℝ)) +
      (Real.pi ^ p * ((8 + 16 * Real.sqrt 3 / 9) * Real.exp 2 / β₀)) *
        (Real.exp (-(δ * N)) / δ ^ (5 / 2 : ℝ)) := by
    refine hw₂p.trans ((mul_le_mul_of_nonneg_left hsum_param (by positivity)).trans_eq ?_)
    rw [← hδ52]; field_simp [hδ0.ne', (Real.sqrt_pos.mpr hδ0).ne', hβ₀0.ne']
  have hA1 : A₁ ≤ C_I := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA2 : A₂ ≤ C_I := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA3 : A₃ ≤ C_I := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA4 : A₄ ≤ C_I := le_trans (le_max_right _ _) (le_max_right _ _)
  have hstep : (2 : ℝ) ^ p * (w₁ ^ p + w₂ ^ p) ≤
      A₁ * (1 / (δ * N) ^ p) +
      A₂ * (Real.exp (-(δ * N)) / δ ^ (5 / 2 : ℝ)) +
      A₃ * (|β_N 0 - β₀| / δ ^ (5 / 2 : ℝ)) +
      A₄ * (|α_N 0 - α₀| / δ ^ 2) := by
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add hw₁p hw₂p_bd)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p)
    refine hcomb.trans_eq ?_; dsimp [A₁, A₂, A₃, A₄]; ring
  refine hrpow_tri.trans (hstep.trans ?_)
  have ht1 : A₁ * (1 / (δ * N) ^ p) ≤ C_I * (1 / (δ * N) ^ p) :=
    mul_le_mul_of_nonneg_right hA1 (by positivity)
  have ht2 : A₂ * (Real.exp (-(δ * N)) / δ ^ (5 / 2 : ℝ)) ≤
      C_I * (Real.exp (-(δ * N)) / δ ^ (5 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hA2 (by positivity)
  have ht3 : A₃ * (|β_N 0 - β₀| / δ ^ (5 / 2 : ℝ)) ≤ C_I * (|β_N 0 - β₀| / δ ^ (5 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hA3 (by positivity)
  have ht4 : A₄ * (|α_N 0 - α₀| / δ ^ 2) ≤ C_I * (|α_N 0 - α₀| / δ ^ 2) :=
    mul_le_mul_of_nonneg_right hA4 (by positivity)
  linarith

private lemma exp_neg_splittingTime_le {K β₀ : ℝ} (hK : 0 < K) (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1)
    {N : ℕ} (hN : 3 ≤ N) {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    (hβN_lo : β₀ / 2 ≤ β_N 0) (hβN_hi : β_N 0 ≤ (1 + β₀) / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ (1 - β₀) / 4) :
    let B : ℝ := 8 / ((1 - ((1 + β₀) / 2) ^ 2) * (1 + β₀) ^ 2)
    0 < B ∧
      Real.exp (-K * splittingTime K β₀ β_N (1 - δ)) ≤ B ^ (3 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) ∧
      Real.exp (-(K / 3) * splittingTime K β₀ β_N (1 - δ)) ≤ B ^ (1 / 4 : ℝ) * δ ^ (1 / 4 : ℝ) := by
  set M : ℝ := (1 + β₀) / 2
  set B : ℝ := 8 / ((1 - M ^ 2) * (1 + β₀) ^ 2)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hM_lt : M < 1 := by dsimp [M]; linarith
  have h1mM : 0 < 1 - M ^ 2 := by nlinarith
  have hB_pos : 0 < B := div_pos (by norm_num) (mul_pos h1mM (by positivity))
  set βtilde : ℝ := 1 - δ
  have hβt1 : βtilde < 1 := by dsimp [βtilde]; linarith
  have hM_lt_βt : M < βtilde := by dsimp [M, βtilde]; linarith
  have hβ₀lt : β₀ < βtilde := lt_of_le_of_lt (by dsimp [M]; linarith) hM_lt_βt
  have hβN0 : 0 < β_N 0 := by linarith
  have hβN0lt : β_N 0 < βtilde := lt_of_le_of_lt hβN_hi hM_lt_βt
  obtain ⟨_, _, hboth, _, _⟩ :=
    splittingTime_bounds hK hN hβt1 hβ₀0.le hβ₀lt hsol hβN0lt (Or.inl hβ₀0)
  obtain ⟨hτ_ge, _, _, _⟩ := hboth hβ₀0 hβN0
  set m : ℝ := max β₀ (β_N 0)
  have hm_pos : 0 < m := lt_of_lt_of_le hβ₀0 (le_max_left _ _)
  have hm_le_M : m ≤ M := max_le (by dsimp [M]; linarith) hβN_hi
  have hm_lt : m < βtilde := lt_of_le_of_lt hm_le_M hM_lt_βt
  have hLm_pos : 0 < hitTimeLog m βtilde := hitTimeLog_pos hm_pos hm_lt hβt1
  have hL1 : hitTimeLog m βtilde ≤ hitTimeLog β₀ βtilde :=
    hitTimeLog_anti_left hβ₀0 (le_max_left _ _) hm_lt hβt1
  have hL2 : hitTimeLog m βtilde ≤ hitTimeLog (β_N 0) βtilde :=
    hitTimeLog_anti_left hβN0 (le_max_right _ _) hm_lt hβt1
  have hmin_ge : (3 / 4) * hitTimeLog m βtilde ≤
      min (hitTimeLog β₀ βtilde) ((3 / 4) * hitTimeLog (β_N 0) βtilde) :=
    le_min (by linarith) (mul_le_mul_of_nonneg_left hL2 (by norm_num))
  have hKτ_ge : (3 / 4) * hitTimeLog m βtilde ≤ K * splittingTime K β₀ β_N βtilde := by
    have h1 := (div_le_div_of_nonneg_right hmin_ge hK.le).trans hτ_ge
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at h2
  -- Ratio bound: X⁻¹ = m² (1 - βtilde²) / (βtilde² (1 - m²)) ≤ B * δ
  set X : ℝ := (βtilde ^ 2 * (1 - m ^ 2)) / (m ^ 2 * (1 - βtilde ^ 2))
  have hX_pos : 0 < X :=
    div_pos (mul_pos (sq_pos_of_pos (hm_pos.trans hm_lt)) (by nlinarith [hm_lt.trans hβt1]))
      (mul_pos (sq_pos_of_pos hm_pos) (by nlinarith))
  have hXinv_le : X⁻¹ ≤ B * δ := by
    rw [inv_div]
    have hnum : m ^ 2 * (1 - βtilde ^ 2) ≤ 2 * δ := by
      have hm1 : m ^ 2 ≤ 1 := by nlinarith [hm_pos, hm_lt.trans hβt1]
      have h1mb : 1 - βtilde ^ 2 = δ * (2 - δ) := by dsimp [βtilde]; ring
      rw [h1mb]
      have h2d : δ * (2 - δ) ≤ 2 * δ := by nlinarith
      exact (mul_le_mul hm1 h2d (by nlinarith) zero_le_one).trans_eq (one_mul _)
    have hden_ge : M ^ 2 * (1 - M ^ 2) ≤ βtilde ^ 2 * (1 - m ^ 2) := by
      have h1 : M ^ 2 ≤ βtilde ^ 2 := sq_le_sq' (by linarith) hM_lt_βt.le
      have h2 : 1 - M ^ 2 ≤ 1 - m ^ 2 := by nlinarith [hm_pos, hm_le_M]
      exact mul_le_mul h1 h2 h1mM.le (sq_nonneg _)
    have hdiv := div_le_div₀ (by positivity) hnum (mul_pos (sq_pos_of_pos hM_pos) h1mM) hden_ge
    refine hdiv.trans_eq ?_
    dsimp [B, M]; field_simp [h1mM.ne', (by linarith : (1 + β₀ : ℝ) ≠ 0)]; ring
  have hexp_L : ∀ {c : ℝ}, 0 ≤ c →
      Real.exp (-(c * hitTimeLog m βtilde)) ≤ B ^ c * δ ^ c := by
    intro c hc
    rw [hitTimeLog_def, show -(c * Real.log X) = Real.log (X⁻¹) * c by
      rw [Real.log_inv]; ring, ← Real.rpow_def_of_pos (inv_pos.mpr hX_pos)]
    exact (Real.rpow_le_rpow (inv_nonneg.mpr hX_pos.le) hXinv_le hc).trans_eq
      (Real.mul_rpow hB_pos.le hδ0.le)
  have h1 : Real.exp (-K * splittingTime K β₀ β_N βtilde) ≤ B ^ (3 / 4 : ℝ) * δ ^ (3 / 4 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hexp_L (by norm_num))
  have h2 : Real.exp (-(K / 3) * splittingTime K β₀ β_N βtilde) ≤
      B ^ (1 / 4 : ℝ) * δ ^ (1 / 4 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hexp_L (by norm_num))
  exact ⟨hB_pos, h1, h2⟩

/-- Regime II ($t \ge \tau_N$) explicit master bound for $p > 1$ when $\beta_0 \in (0, 1)$. -/
theorem trajWassersteinErr_rpow_le_regimeII_gt_one {K p β₀ : ℝ} (hK : 0 < K) (hp : 1 < p)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) :
    ∃ C_II > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ (α₀ : ℝ) {α_N β_N A_N : ℝ → ℝ},
      IsReduced3DSolution K N α_N β_N A_N →
      β₀ / 2 ≤ β_N 0 → β_N 0 ≤ (1 + β₀) / 2 →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ (1 - β₀) / 4 →
      ∀ {t : ℝ}, splittingTime K β₀ β_N (1 - δ) ≤ t →
        trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ^ p ≤
          C_II * (1 / (N : ℝ) + |α_N 0 - α₀| ^ p + δ ^ (1 / 4 : ℝ)) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp.le
  obtain ⟨D_p, hDp, hfin⟩ := conv_rate_synchro_finite_gt_one hK hp
  obtain ⟨C_p, hCp, hoa⟩ := conv_rate_synchro_oa_gt_one (K := K) hp
  set B : ℝ := 8 / ((1 - ((1 + β₀) / 2) ^ 2) * (1 + β₀) ^ 2)
  have hB_pos : 0 < B := div_pos (by norm_num)
    (mul_pos (by nlinarith) (by positivity))
  let R₀ : ℝ := (1 - (β₀ / 2) ^ 2) / (β₀ / 2) ^ 2
  have hR₀_pos : 0 < R₀ := div_pos (by nlinarith) (sq_pos_of_pos (by positivity))
  let K₁ : ℝ := 3 ^ p * (D_p + (2 * Real.pi) ^ p)
  let K₂ : ℝ := 3 ^ p * 2 ^ p
  let K₃ : ℝ := 3 ^ p * (D_p * R₀ * B ^ (1 / 4 : ℝ) + C_p * R₀ * B ^ (3 / 4 : ℝ))
  let C_II : ℝ := max (max K₁ K₂) K₃
  have hCII_pos : 0 < C_II := lt_of_lt_of_le (by positivity : 0 < K₁)
    (le_trans (le_max_left K₁ K₂) (le_max_left _ _))
  refine ⟨C_II, hCII_pos, ?_⟩
  intro N _ hN α₀ α_N β_N A_N hsol hβN_lo hβN_hi δ hδ0 hδ_hi t ht
  have hβmem := (isReduced3DSolution_iff.mp hsol).1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hδ1 : δ < 1 := by linarith
  have hβN0 : 0 < β_N 0 := by linarith
  have hβ₀lt : β₀ < 1 - δ := by linarith
  have hβN0lt : β_N 0 < 1 - δ := by linarith
  obtain ⟨hτ_pos, _, _, _, _⟩ :=
    splittingTime_bounds hK hN (by linarith) hβ₀0.le hβ₀lt hsol hβN0lt (Or.inl hβ₀0)
  have ht0 : 0 ≤ t := hτ_pos.le.trans ht
  obtain ⟨_, hexp1, hexp3⟩ :=
    exp_neg_splittingTime_le hK hβ₀0 hβ₀1 hN hsol hβN_lo hβN_hi hδ0 hδ_hi
  -- Three-term triangle inequality through δ_{-α_N t} and δ_{-α₀}
  have : IsProbabilityMeasure
      (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t)))) :=
    isProbabilityMeasure_empiricalCircleMeasure _
  have : IsProbabilityMeasure (oaMeasure α₀ (oaBeta K β₀ t)) :=
    isProbabilityMeasure_oaMeasure α₀ (oaBeta_nonneg hβ₀0.le t) (oaBeta_lt_one hβ₀0.le hβ₀1 t)
  set w₁ : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
    (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))).toReal
  set w₂ : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))
    (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))).toReal
  set w₃ : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (oaMeasure α₀ (oaBeta K β₀ t))
    (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))).toReal
  have htri : trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ≤ w₁ + w₂ + w₃ := by
    have h1 := wassersteinEDist_toReal_triangle hp.le
      (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
      (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))
      (oaMeasure α₀ (oaBeta K β₀ t))
    have h2 := wassersteinEDist_toReal_triangle hp.le
      (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))
      (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))
      (oaMeasure α₀ (oaBeta K β₀ t))
    have hcomm : (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))
        (oaMeasure α₀ (oaBeta K β₀ t))).toReal = w₃ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
    rw [trajWassersteinErr_def]; linarith
  have hrpow : trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ^ p ≤
      (3 : ℝ) ^ p * (w₁ ^ p + w₂ ^ p + w₃ ^ p) :=
    (Real.rpow_le_rpow (trajWassersteinErr_nonneg _ _ _ _ _ _ _ _ _) htri hp_pos.le).trans
      (add3_rpow_le_three_rpow_mul hp_pos.le ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg)
  have hrat_N : (1 - β_N 0 ^ 2) / β_N 0 ^ 2 ≤ R₀ := by
    have hsq : (β₀ / 2) ^ 2 ≤ β_N 0 ^ 2 := sq_le_sq' (by linarith) hβN_lo
    exact div_le_div₀ (by nlinarith) (by linarith) (sq_pos_of_pos (by positivity)) hsq
  have hrat_0 : (1 - β₀ ^ 2) / β₀ ^ 2 ≤ R₀ := by
    have hsq : (β₀ / 2) ^ 2 ≤ β₀ ^ 2 := sq_le_sq' (by linarith) (by linarith)
    exact div_le_div₀ (by nlinarith) (by linarith) (sq_pos_of_pos (by positivity)) hsq
  have hw₁p : w₁ ^ p ≤ D_p * (1 / (N : ℝ) + R₀ * (B ^ (1 / 4 : ℝ) * δ ^ (1 / 4 : ℝ))) :=
    (hfin hN hsol hβN0 ht0).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul hrat_N ((Real.exp_le_exp.mpr (by nlinarith)).trans hexp3)
        (Real.exp_pos _).le hR₀_pos.le)) hDp.le)
  have hw₂p : w₂ ^ p ≤ (2 * Real.pi) ^ p * (1 / (N : ℝ)) + 2 ^ p * |α_N 0 - α₀| ^ p := by
    have hd : w₂ ≤ Real.pi / N + |α_N 0 - α₀| :=
      (wassersteinEDist_dirac_dirac_toReal hp.le (α_N t) α₀).trans
        ((abs_sub_le (α_N t) (α_N 0) α₀).trans
          (add_le_add (reduced3DSolution_alpha_sub_le K hN hsol 0 t) le_rfl))
    have h1 := (Real.rpow_le_rpow ENNReal.toReal_nonneg hd hp_pos.le).trans
      (add_rpow_le_two_rpow_mul hp_pos.le (by positivity) (abs_nonneg _))
    have hNpow : (1 / (N : ℝ)) ^ p ≤ 1 / (N : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / N)
          (div_le_one_of_le₀ hN1 hNpos.le) hp.le
    have hpiN : (Real.pi / N) ^ p ≤ Real.pi ^ p * (1 / (N : ℝ)) := by
      rw [div_eq_mul_one_div, Real.mul_rpow Real.pi_pos.le (by positivity)]
      exact mul_le_mul_of_nonneg_left hNpow (by positivity)
    refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hpiN le_rfl) (by positivity)).trans_eq
      (by rw [Real.mul_rpow zero_le_two Real.pi_pos.le]; ring))
  have hw₃p : w₃ ^ p ≤ C_p * R₀ * B ^ (3 / 4 : ℝ) * δ ^ (1 / 4 : ℝ) := by
    have hδ34 : δ ^ (3 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by norm_num)
    have hexp_t : Real.exp (-K * t) ≤ B ^ (3 / 4 : ℝ) * δ ^ (1 / 4 : ℝ) :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans
        (hexp1.trans (mul_le_mul_of_nonneg_left hδ34 (by positivity)))
    exact (hoa α₀ hβ₀0 hβ₀1 t).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hrat_0 hCp.le) hexp_t (Real.exp_pos _).le
        (by positivity)).trans_eq (by ring))
  have hstep : (3 : ℝ) ^ p * (w₁ ^ p + w₂ ^ p + w₃ ^ p) ≤
      K₁ * (1 / (N : ℝ)) + K₂ * |α_N 0 - α₀| ^ p + K₃ * δ ^ (1 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hw₁p hw₂p) hw₃p)
      (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ p)).trans_eq (by dsimp [K₁, K₂, K₃]; ring)
  refine hrpow.trans (hstep.trans ?_)
  have ht1 : K₁ * (1 / (N : ℝ)) ≤ C_II * (1 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)
  have ht2 : K₂ * |α_N 0 - α₀| ^ p ≤ C_II * |α_N 0 - α₀| ^ p :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)
  have ht3 : K₃ * δ ^ (1 / 4 : ℝ) ≤ C_II * δ ^ (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

private lemma mul_rpow_one_add_abs_log_le {c δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (c * δ ^ (1 / 4 : ℝ)) * (1 + |Real.log (c * δ ^ (1 / 4 : ℝ))|) ≤
      (c * (1 + |Real.log c| + 9 / (5 * Real.exp 1))) * δ ^ (1 / 9 : ℝ) := by
  have habs_log : |Real.log (c * δ ^ (1 / 4 : ℝ))| ≤
      |Real.log c| + (1 / 4 : ℝ) * Real.log (δ⁻¹) := by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hδ0 _).ne', Real.log_rpow hδ0]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_nonpos (Real.log_nonpos hδ0.le hδ1), ← Real.log_inv]
  have hprod_log : δ ^ (1 / 4 : ℝ) * ((1 / 4 : ℝ) * Real.log (δ⁻¹)) ≤
      (9 / (5 * Real.exp 1)) * δ ^ (1 / 9 : ℝ) := by
    have hlog_inv := log_le_rpow_div_exp_mul (by norm_num : (0 : ℝ) < 5 / 36) (inv_pos.mpr hδ0)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_inv (by norm_num))
      (by positivity)).trans_eq ?_
    rw [Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le]
    have hexp : δ ^ (1 / 4 : ℝ) * δ ^ (-(5 / 36 : ℝ)) = δ ^ (1 / 9 : ℝ) := by
      rw [← Real.rpow_add hδ0]; norm_num
    calc δ ^ (1 / 4 : ℝ) * ((1 / 4 : ℝ) * (δ ^ (-(5 / 36 : ℝ)) / (Real.exp 1 * (5 / 36))))
        = ((1 / 4 : ℝ) / (Real.exp 1 * (5 / 36))) * (δ ^ (1 / 4 : ℝ) * δ ^ (-(5 / 36 : ℝ))) := by
          ring
      _ = (9 / (5 * Real.exp 1)) * δ ^ (1 / 9 : ℝ) := by
          rw [hexp]; field_simp [(Real.exp_pos 1).ne']; ring
  have hδ14 : δ ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num)
  have hstep1 := (mul_le_mul_of_nonneg_left (by linarith : 1 + |Real.log (c * δ ^ (1 / 4 : ℝ))| ≤
    1 + |Real.log c| + (1 / 4 : ℝ) * Real.log (δ⁻¹))
      (by positivity : 0 ≤ c * δ ^ (1 / 4 : ℝ))).trans_eq
    (show c * δ ^ (1 / 4 : ℝ) * (1 + |Real.log c| + (1 / 4 : ℝ) * Real.log (δ⁻¹)) =
      c * ((1 + |Real.log c|) * δ ^ (1 / 4 : ℝ) +
        δ ^ (1 / 4 : ℝ) * ((1 / 4 : ℝ) * Real.log (δ⁻¹))) by ring)
  have hstep2 : (1 + |Real.log c|) * δ ^ (1 / 4 : ℝ) +
      δ ^ (1 / 4 : ℝ) * ((1 / 4 : ℝ) * Real.log (δ⁻¹)) ≤
      (1 + |Real.log c| + 9 / (5 * Real.exp 1)) * δ ^ (1 / 9 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hδ14 (by positivity : 0 ≤ 1 + |Real.log c|); linarith
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 hc.le).trans_eq (by ring))

/-- Regime II ($t \ge \tau_N$) explicit master bound for $p = 1$ when $\beta_0 \in (0, 1)$. -/
theorem trajWassersteinErr_le_regimeII_one {K β₀ : ℝ} (hK : 0 < K)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) :
    ∃ C_II > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ (α₀ : ℝ) {α_N β_N A_N : ℝ → ℝ},
      IsReduced3DSolution K N α_N β_N A_N →
      β₀ / 2 ≤ β_N 0 → β_N 0 ≤ (1 + β₀) / 2 →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ (1 - β₀) / 4 →
      ∀ {t : ℝ}, splittingTime K β₀ β_N (1 - δ) ≤ t →
        trajWassersteinErr 1 K N α_N β_N A_N α₀ β₀ t ≤
          C_II * (1 / (N : ℝ) + |α_N 0 - α₀| + δ ^ (1 / 9 : ℝ)) := by
  obtain ⟨D_1, hD1, hfin⟩ := wassersteinEDist_empirical_ansatzPhiVec_dirac_neg_one_le
  obtain ⟨C_1, hC1, hoa⟩ := oaMeasure_dirac_le_one
  set B : ℝ := 8 / ((1 - ((1 + β₀) / 2) ^ 2) * (1 + β₀) ^ 2)
  have hB_pos : 0 < B := div_pos (by norm_num) (mul_pos (by nlinarith) (by positivity))
  let R₀ : ℝ := (1 - (β₀ / 2) ^ 2) / (β₀ / 2) ^ 2
  have hR₀_pos : 0 < R₀ := div_pos (by nlinarith) (sq_pos_of_pos (by positivity))
  let c₁ : ℝ := R₀ * B ^ (1 / 4 : ℝ)
  let c₃ : ℝ := R₀ * B ^ (3 / 4 : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₃_pos : 0 < c₃ := by positivity
  let K₁ : ℝ := D_1 + Real.pi
  let K₂ : ℝ := 1
  let K₃ : ℝ := D_1 * (c₁ * (1 + |Real.log c₁| + 9 / (5 * Real.exp 1))) +
    C_1 * (c₃ * (1 + |Real.log c₃| + 9 / (5 * Real.exp 1)))
  let C_II : ℝ := max (max K₁ K₂) K₃
  refine ⟨C_II, lt_of_lt_of_le (by positivity : 0 < K₁)
    (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N _ hN α₀ α_N β_N A_N hsol hβN_lo hβN_hi δ hδ0 hδ_hi t ht
  have hβmem := (isReduced3DSolution_iff.mp hsol).1
  have hδ1 : δ < 1 := by linarith
  have hβN0 : 0 < β_N 0 := by linarith
  obtain ⟨hτ_pos, _, _, _, _⟩ := splittingTime_bounds (βtilde := 1 - δ) hK hN (by linarith)
    hβ₀0.le (by linarith) hsol (by linarith) (Or.inl hβ₀0)
  have ht0 : 0 ≤ t := hτ_pos.le.trans ht
  obtain ⟨_, hexp1, hexp3⟩ :=
    exp_neg_splittingTime_le hK hβ₀0 hβ₀1 hN hsol hβN_lo hβN_hi hδ0 hδ_hi
  have : IsProbabilityMeasure
      (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t)))) :=
    isProbabilityMeasure_empiricalCircleMeasure _
  have : IsProbabilityMeasure (oaMeasure α₀ (oaBeta K β₀ t)) :=
    isProbabilityMeasure_oaMeasure α₀ (oaBeta_nonneg hβ₀0.le t) (oaBeta_lt_one hβ₀0.le hβ₀1 t)
  set w₁ : ℝ := (TauCeti.wassersteinEDist 1
    (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
    (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))).toReal
  set w₂ : ℝ := (TauCeti.wassersteinEDist 1
    (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))
    (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))).toReal
  set w₃ : ℝ := (TauCeti.wassersteinEDist 1
    (oaMeasure α₀ (oaBeta K β₀ t))
    (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))).toReal
  have htri : trajWassersteinErr 1 K N α_N β_N A_N α₀ β₀ t ≤ w₁ + w₂ + w₃ := by
    have h1 := wassersteinEDist_toReal_triangle le_rfl
      (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N t) (β_N t) (A_N t))))
      (Measure.dirac (-α_N t : AddCircle (2 * Real.pi))) (oaMeasure α₀ (oaBeta K β₀ t))
    have h2 := wassersteinEDist_toReal_triangle le_rfl
      (Measure.dirac (-α_N t : AddCircle (2 * Real.pi)))
      (Measure.dirac (-α₀ : AddCircle (2 * Real.pi))) (oaMeasure α₀ (oaBeta K β₀ t))
    simp only [ENNReal.ofReal_one] at h1 h2
    have hcomm : (TauCeti.wassersteinEDist 1 (Measure.dirac (-α₀ : AddCircle (2 * Real.pi)))
        (oaMeasure α₀ (oaBeta K β₀ t))).toReal = w₃ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
    rw [trajWassersteinErr_def, ENNReal.ofReal_one]; linarith
  have hrat_N : (1 - β_N 0 ^ 2) / β_N 0 ^ 2 ≤ R₀ :=
    div_le_div₀ (by nlinarith) (by nlinarith [sq_le_sq' (by linarith) hβN_lo])
      (sq_pos_of_pos (by positivity)) (sq_le_sq' (by linarith) hβN_lo)
  have hrat_0 : (1 - β₀ ^ 2) / β₀ ^ 2 ≤ R₀ :=
    div_le_div₀ (by nlinarith)
      (by nlinarith [sq_le_sq' (by linarith) (by linarith : β₀ / 2 ≤ β₀)])
      (sq_pos_of_pos (by positivity)) (sq_le_sq' (by linarith) (by linarith : β₀ / 2 ≤ β₀))
  have hw₁ : w₁ ≤ D_1 * (1 / (N : ℝ) +
      (c₁ * (1 + |Real.log c₁| + 9 / (5 * Real.exp 1))) * δ ^ (1 / 9 : ℝ)) := by
    have h1mb : 1 - β_N t ≤ c₁ * δ ^ (1 / 4 : ℝ) :=
      (reduced3DSolution_one_sub_beta_le_at_nonneg hK hN hsol hβN0 ht0).trans
        ((mul_le_mul hrat_N ((Real.exp_le_exp.mpr (by nlinarith)).trans hexp3)
          (Real.exp_pos _).le hR₀_pos.le).trans_eq (by dsimp [c₁]; ring))
    have hmono := monotoneOn_mul_one_add_abs_log (sub_pos.mpr (hβmem t).2)
      (mul_pos hc₁_pos (Real.rpow_pos_of_pos hδ0 _)) h1mb
    exact (hfin (N := N) (α_N t) (hβmem t).1 (hβmem t).2 (A_N t)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (hmono.trans (mul_rpow_one_add_abs_log_le hc₁_pos hδ0 hδ1.le))) hD1.le)
  have hw₂ : w₂ ≤ Real.pi * (1 / (N : ℝ)) + |α_N 0 - α₀| := by
    have hd := wassersteinEDist_dirac_dirac_toReal le_rfl (α_N t) α₀
    simp only [ENNReal.ofReal_one] at hd
    have hα := reduced3DSolution_alpha_sub_le K hN hsol 0 t
    rw [div_eq_mul_one_div] at hα
    exact hd.trans ((abs_sub_le (α_N t) (α_N 0) α₀).trans (by linarith))
  have hw₃ : w₃ ≤ C_1 * ((c₃ * (1 + |Real.log c₃| + 9 / (5 * Real.exp 1))) * δ ^ (1 / 9 : ℝ)) := by
    have hstat := hoa α₀ (oaBeta_nonneg (K := K) hβ₀0.le t) (oaBeta_lt_one (K := K) hβ₀0.le hβ₀1 t)
    rw [mul_assoc] at hstat
    have hδ34 : δ ^ (3 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by norm_num)
    have h1mb : 1 - oaBeta K β₀ t ≤ c₃ * δ ^ (1 / 4 : ℝ) :=
      (one_sub_oaBeta_le (K := K) hβ₀0 hβ₀1 t).trans
        ((mul_le_mul hrat_0 ((Real.exp_le_exp.mpr (by nlinarith)).trans
          (hexp1.trans (mul_le_mul_of_nonneg_left hδ34 (by positivity))))
          (Real.exp_pos _).le hR₀_pos.le).trans_eq (by dsimp [c₃]; ring))
    have hmono := monotoneOn_mul_one_add_abs_log
      (sub_pos.mpr (oaBeta_lt_one (K := K) hβ₀0.le hβ₀1 t))
      (mul_pos hc₃_pos (Real.rpow_pos_of_pos hδ0 _)) h1mb
    exact hstat.trans (mul_le_mul_of_nonneg_left
      (hmono.trans (mul_rpow_one_add_abs_log_le hc₃_pos hδ0 hδ1.le)) hC1.le)
  have hstep : w₁ + w₂ + w₃ ≤
      K₁ * (1 / (N : ℝ)) + K₂ * |α_N 0 - α₀| + K₃ * δ ^ (1 / 9 : ℝ) :=
    (add_le_add (add_le_add hw₁ hw₂) hw₃).trans_eq (by dsimp [K₁, K₂, K₃]; ring)
  refine htri.trans (hstep.trans ?_)
  have ht1 : K₁ * (1 / (N : ℝ)) ≤ C_II * (1 / (N : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity)
  have ht2 : K₂ * |α_N 0 - α₀| ≤ C_II * |α_N 0 - α₀| :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (abs_nonneg _)
  have ht3 : K₃ * δ ^ (1 / 9 : ℝ) ≤ C_II * δ ^ (1 / 9 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

private lemma trajWassersteinErr_rpow_le_regimeII_unif {K p β₀ : ℝ} (hK : 0 < K) (hp : 1 ≤ p)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) :
    ∃ C_II > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ (α₀ : ℝ) {α_N β_N A_N : ℝ → ℝ},
      IsReduced3DSolution K N α_N β_N A_N →
      β₀ / 2 ≤ β_N 0 → β_N 0 ≤ (1 + β₀) / 2 →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ (1 - β₀) / 4 →
      ∀ {t : ℝ}, splittingTime K β₀ β_N (1 - δ) ≤ t →
        trajWassersteinErr p K N α_N β_N A_N α₀ β₀ t ^ p ≤
          C_II * (1 / (N : ℝ) + |α_N 0 - α₀| ^ p + δ ^ (1 / 9 : ℝ)) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · obtain ⟨C_II, hCII, hII⟩ := trajWassersteinErr_le_regimeII_one hK hβ₀0 hβ₀1
    exact ⟨C_II, hCII, fun {N} _ hN α₀ _ _ _ hsol hlo hhi {δ} hδ0 hδc {t} ht ↦ by
      simpa only [Real.rpow_one] using hII hN α₀ hsol hlo hhi hδ0 hδc ht⟩
  · obtain ⟨C_II, hCII, hII⟩ := trajWassersteinErr_rpow_le_regimeII_gt_one hK hp1 hβ₀0 hβ₀1
    refine ⟨C_II, hCII, fun {N} _ hN α₀ _ _ _ hsol hlo hhi {δ} hδ0 hδc {t} ht ↦ ?_⟩
    have hδ14 : δ ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith) (by norm_num)
    exact (hII hN α₀ hsol hlo hhi hδ0 hδc ht).trans
      (mul_le_mul_of_nonneg_left (by linarith) hCII.le)

end MasterEstimates

/-! ### 3. Theorem `\label{unif_MFL}`: Uniform-in-Time and Long-Time Mean-Field Limits -/

section UniformMeanFieldTheorem

private lemma tendsto_abs_sub_zero_of_tendsto {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) : Tendsto (fun N ↦ |f N - a|) atTop (𝓝 0) := by
  simpa only [sub_self, abs_zero] using (hf.sub (tendsto_const_nhds (x := a))).abs

private lemma tendsto_one_div_nat_zero : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Uniform $\varepsilon$–$N_0$ form of Theorem `\label{unif_MFL}` (`\eqref{uniform_MFL_eq}`) for
$\beta_0 \in (0, 1)$ and every $p \ge 1$. -/
theorem unif_MFL_pos_uniform {K p α₀ β₀ : ℝ} (hK : 0 < K) (hp : 1 ≤ p)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) {α_N β_N A_N : ℕ → ℝ → ℝ}
    (hsol : ∀ N ≥ 3, IsReduced3DSolution K N (α_N N) (β_N N) (A_N N))
    (hα : Tendsto (fun N ↦ α_N N 0) atTop (𝓝 α₀))
    (hβ : Tendsto (fun N ↦ β_N N 0) atTop (𝓝 β₀)) :
    ∀ ε > 0, ∃ N₀ ≥ 3, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ t ≥ 0,
      trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ β₀ t < ε := by
  intro ε hε
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨C_I, hCI, hregI⟩ := trajWassersteinErr_rpow_le_regimeI hK hp hβ₀0 hβ₀1
  obtain ⟨C_II, hCII, hregII⟩ := trajWassersteinErr_rpow_le_regimeII_unif hK hp hβ₀0 hβ₀1
  have hα_abs := tendsto_abs_sub_zero_of_tendsto hα
  have hβ_abs := tendsto_abs_sub_zero_of_tendsto hβ
  let η : ℝ := ε ^ p
  have hη : 0 < η := Real.rpow_pos_of_pos hε p
  let δ : ℝ := min ((1 - β₀) / 4) ((min 1 (η / (3 * C_II))) ^ 9)
  have hδ0 : 0 < δ := lt_min (by linarith) (pow_pos (lt_min zero_lt_one (by positivity)) 9)
  have hδ_hi : δ ≤ (1 - β₀) / 4 := min_le_left _ _
  have hδ1 : δ < 1 := by linarith
  have hδ9 : δ ^ (1 / 9 : ℝ) ≤ η / (3 * C_II) := by
    have hle : δ ≤ (min 1 (η / (3 * C_II))) ^ 9 := min_le_right _ _
    have hm_nn : 0 ≤ min 1 (η / (3 * C_II)) := le_min zero_le_one (by positivity)
    calc δ ^ (1 / 9 : ℝ) ≤ ((min 1 (η / (3 * C_II))) ^ 9) ^ (1 / 9 : ℝ) :=
          Real.rpow_le_rpow hδ0.le hle (by norm_num)
      _ = min 1 (η / (3 * C_II)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_nn]; norm_num
      _ ≤ η / (3 * C_II) := min_le_right _ _
  have hδN_top : Tendsto (fun N : ℕ ↦ δ * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hδ0
  have hβ_ev : ∀ᶠ N : ℕ in atTop, β₀ / 2 ≤ β_N N 0 ∧ β_N N 0 ≤ (1 + β₀) / 2 :=
    (hβ.eventually (Ici_mem_nhds (by linarith : β₀ / 2 < β₀))).and
      (hβ.eventually (Iic_mem_nhds (by linarith : β₀ < (1 + β₀) / 2)))
  have hI_ev : ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧ 1 ≤ δ * (N : ℝ) ∧ 1 / (δ * (N : ℝ)) ^ p < η / (4 * C_I) ∧
      Real.exp (-(δ * (N : ℝ))) / δ ^ (5 / 2 : ℝ) < η / (4 * C_I) ∧
      |β_N N 0 - β₀| / δ ^ (5 / 2 : ℝ) < η / (4 * C_I) ∧
      |α_N N 0 - α₀| / δ ^ 2 < η / (4 * C_I) := by
    have hηI : 0 < η / (4 * C_I) := by positivity
    have ht3 : Tendsto (fun N : ℕ ↦ 1 / (δ * (N : ℝ)) ^ p) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp_pos)).comp hδN_top
    have ht4 : Tendsto (fun N : ℕ ↦ Real.exp (-(δ * (N : ℝ))) / δ ^ (5 / 2 : ℝ)) atTop (𝓝 0) := by
      have he : Tendsto (fun N : ℕ ↦ Real.exp (-(δ * (N : ℝ)))) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hδN_top
      simpa only [zero_div] using he.div_const (δ ^ (5 / 2 : ℝ))
    have ht5 : Tendsto (fun N : ℕ ↦ |β_N N 0 - β₀| / δ ^ (5 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_div] using hβ_abs.div_const (δ ^ (5 / 2 : ℝ))
    have ht6 : Tendsto (fun N : ℕ ↦ |α_N N 0 - α₀| / δ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hα_abs.div_const (δ ^ 2)
    filter_upwards [eventually_ge_atTop 3, hδN_top.eventually (eventually_ge_atTop 1),
      ht3.eventually (gt_mem_nhds hηI), ht4.eventually (gt_mem_nhds hηI),
      ht5.eventually (gt_mem_nhds hηI), ht6.eventually (gt_mem_nhds hηI)]
      with N h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hII_ev : ∀ᶠ N : ℕ in atTop,
      1 / (N : ℝ) < η / (4 * C_II) ∧ |α_N N 0 - α₀| ^ p < η / (4 * C_II) := by
    have hηII : 0 < η / (4 * C_II) := by positivity
    have h1 := tendsto_one_div_nat_zero.eventually (gt_mem_nhds hηII)
    have h2 : ∀ᶠ N : ℕ in atTop, |α_N N 0 - α₀| ^ p < η / (4 * C_II) :=
      (by simpa only [Real.zero_rpow hp_pos.ne', Function.comp_def] using
        ((Real.continuous_rpow_const hp_pos.le).tendsto 0).comp hα_abs :
        Tendsto (fun N : ℕ ↦ |α_N N 0 - α₀| ^ p) atTop (𝓝 0)).eventually (gt_mem_nhds hηII)
    exact h1.and h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hβ_ev.and hI_ev).and hII_ev)
  refine ⟨max N₀ 3, le_max_right _ _, fun N _ hNle t ht0 ↦ ?_⟩
  obtain ⟨⟨⟨hβlo, hβhi⟩, ⟨hN3, hδN, hI1, hI2, hI3, hI4⟩⟩, ⟨hII1, hII2⟩⟩ :=
    hN₀ N ((le_max_left _ _).trans hNle)
  have hmax : max β₀ (β_N N 0) < 1 - δ := max_lt (by linarith) (by linarith)
  have hpow_lt : trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ^ p < ε ^ p := by
    rcases le_or_gt t (splittingTime K β₀ (β_N N) (1 - δ)) with hle | hgt
    · have hbd := hregI hN3 α₀ (hsol N hN3) (by linarith) hδ0 hδ1 hmax hδN ⟨ht0, hle⟩
      have h4 : 4 * (η / (4 * C_I)) = η / C_I := by field_simp [hCI.ne']
      have hsum : 1 / (δ * (N : ℝ)) ^ p + Real.exp (-(δ * (N : ℝ))) / δ ^ (5 / 2 : ℝ) +
          |β_N N 0 - β₀| / δ ^ (5 / 2 : ℝ) + |α_N N 0 - α₀| / δ ^ 2 < η / C_I := by linarith
      exact hbd.trans_lt ((mul_lt_mul_of_pos_left hsum hCI).trans_eq (mul_div_cancel₀ η hCI.ne'))
    · have hbd := hregII hN3 α₀ (hsol N hN3) hβlo hβhi hδ0 hδ_hi hgt.le
      have hsum : 1 / (N : ℝ) + |α_N N 0 - α₀| ^ p + δ ^ (1 / 9 : ℝ) < η / C_II := by
        have h1 : η / (4 * C_II) + η / (4 * C_II) + η / (3 * C_II) = (5 / 6) * (η / C_II) := by
          field_simp [hCII.ne']; ring
        have : 0 < η / C_II := div_pos hη hCII
        linarith
      exact hbd.trans_lt ((mul_lt_mul_of_pos_left hsum hCII).trans_eq (mul_div_cancel₀ η hCII.ne'))
  by_contra hge
  push Not at hge
  have := Real.rpow_le_rpow hε.le hge hp_pos.le
  linarith

/-- Theorem `\label{unif_MFL}` (`\eqref{uniform_MFL_eq}`): uniform-in-time $W_p$ mean-field limit
for $\beta_0 \in (0, 1)$ and $p \ge 1$. -/
theorem unif_MFL_pos {K p α₀ β₀ : ℝ} (hK : 0 < K) (hp : 1 ≤ p)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) {α_N β_N A_N : ℕ → ℝ → ℝ}
    (hsol : ∀ N ≥ 3, IsReduced3DSolution K N (α_N N) (β_N N) (A_N N))
    (hα : Tendsto (fun N ↦ α_N N 0) atTop (𝓝 α₀))
    (hβ : Tendsto (fun N ↦ β_N N 0) atTop (𝓝 β₀)) :
    Tendsto (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
        trajWassersteinErr p K (n + 3) (α_N (n + 3)) (β_N (n + 3)) (A_N (n + 3)) α₀ β₀ t) ''
          Set.Ici 0)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, _, hN₀⟩ := unif_MFL_pos_uniform hK hp hβ₀0 hβ₀1 hsol hα hβ (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hbdd := trajWassersteinErr_bddAbove (K := K) hp (n + 3) (α_N (n + 3)) (β_N (n + 3))
    (A_N (n + 3)) α₀ hβ₀0.le hβ₀1 (Set.Ici 0)
  have hnn :=
    (trajWassersteinErr_nonneg p K (n + 3) (α_N (n + 3)) (β_N (n + 3)) (A_N (n + 3)) α₀ β₀ 0).trans
      (le_csSup hbdd ⟨0, le_rfl, rfl⟩)
  have hle : sSup ((fun t : ℝ ↦ trajWassersteinErr p K (n + 3) (α_N (n + 3)) (β_N (n + 3))
      (A_N (n + 3)) α₀ β₀ t) '' Set.Ici 0) ≤ ε / 2 :=
    csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ (hN₀ (n + 3) (by omega) t ht).le
  rw [abs_of_nonneg hnn]; linarith

/-- Gronwall upper bound `\beta_N(t) \le \beta_N(0) e^{K t}` for every solution of the reduced 3D
system (`MFL_CL_connection.tex`, line 365). -/
theorem reduced3DSolution_beta_le_mul_exp {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) {t : ℝ} (ht : 0 ≤ t) :
    β_N t ≤ β_N 0 * Real.exp (K * t) := by
  obtain ⟨hβmem, hβd, _, _⟩ := isReduced3DSolution_iff.mp hsol
  let f : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * β_N s
  have hf_d : ∀ s, HasDerivAt f
      (Real.exp (-K * s) * ((K / 2) * β_N s * (1 - β_N s ^ 2) * kuramotoBN N (A_N s) (β_N s) -
        K * β_N s)) s := fun s ↦ by
    refine (((hasDerivAt_id s).const_mul (-K)).exp.fun_mul (hβd s)).congr_deriv ?_
    simp only [mul_one, id_eq]; ring
  have hanti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ ↦ (hf_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf_d s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
        rw [(hf_d s).deriv]
        have hβ0 : 0 ≤ β_N s := (hβmem s).1; have hβ1 : β_N s < 1 := (hβmem s).2
        have hBN : kuramotoBN N (A_N s) (β_N s) ≤ 2 :=
          (kuramotoBN_upper_bound hN hβ0 hβ1 (A_N s)).2.2.trans (by norm_num)
        have h1 : (K / 2) * β_N s * (1 - β_N s ^ 2) * kuramotoBN N (A_N s) (β_N s) ≤ K * β_N s :=
          (mul_le_mul_of_nonneg_left hBN (mul_nonneg (by positivity) (by nlinarith))).trans
            ((show (K / 2) * β_N s * (1 - β_N s ^ 2) * 2 = K * β_N s * (1 - β_N s ^ 2) by ring) ▸
              (mul_le_mul_of_nonneg_left (by nlinarith : 1 - β_N s ^ 2 ≤ 1)
                (by positivity)).trans_eq (mul_one _))
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hft : Real.exp (-K * t) * β_N t ≤ β_N 0 := by
    simpa only [f, mul_zero, Real.exp_zero, one_mul] using hanti le_rfl ht ht
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hft (Real.exp_pos (K * t)).le)
  rw [mul_right_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- Theorem `\label{unif_MFL}` (`\eqref{long-time_behaviour}`): long-time $W_p$ mean-field limit
on $[0, T_N]$ when $\beta_0 = 0$, $T_N \to +\infty$, and $\beta_N(0) e^{K T_N} \to 0$. -/
theorem unif_MFL_zero {K p α₀ : ℝ} (hK : 0 < K) (hp : 1 ≤ p) {α_N β_N A_N : ℕ → ℝ → ℝ}
    (hsol : ∀ N ≥ 3, IsReduced3DSolution K N (α_N N) (β_N N) (A_N N))
    (hα : Tendsto (fun N ↦ α_N N 0) atTop (𝓝 α₀))
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hβT : Tendsto (fun N ↦ β_N N 0 * Real.exp (K * T N)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
        trajWassersteinErr p K (n + 3) (α_N (n + 3)) (β_N (n + 3)) (A_N (n + 3)) α₀ 0 t) ''
          Set.Icc 0 (T (n + 3)))) atTop (𝓝 0) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hT_ev : ∀ᶠ N : ℕ in atTop, 0 ≤ T N := hT.eventually (eventually_ge_atTop 0)
  have hβ_half : ∀ᶠ N : ℕ in atTop, β_N N 0 * Real.exp (K * T N) ≤ 1 / 2 :=
    hβT.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hw1_ev : ∀ᶠ N : ℕ in atTop, 3 * Real.pi / (N : ℝ) < ε / 4 := by
    have ht : Tendsto (fun N : ℕ ↦ 3 * Real.pi * (1 / (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_nat_zero.const_mul (3 * Real.pi)
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with N hN
    rwa [mul_one_div] at hN
  have hw2_ev : ∀ᶠ N : ℕ in atTop,
      4 * Real.pi ^ p * (Real.pi / (N : ℝ) + |α_N N 0 - α₀| +
        β_N N 0 * Real.exp (K * T N)) < (ε / 4) ^ p := by
    have ht1 : Tendsto (fun N : ℕ ↦ Real.pi * (1 / (N : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_nat_zero.const_mul Real.pi
    have ht2 := tendsto_abs_sub_zero_of_tendsto hα
    have hsum := ((ht1.add ht2).add hβT).const_mul (4 * Real.pi ^ p)
    simp only [add_zero, mul_zero] at hsum
    filter_upwards
      [hsum.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (by positivity : 0 < ε / 4) p))] with N hN
    rwa [mul_one_div] at hN
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hT_ev.and hβ_half).and (hw1_ev.and hw2_ev))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set N : ℕ := n + 3
  have hN3 : 3 ≤ N := by omega
  obtain ⟨⟨hTN, hβle_half⟩, ⟨hw1_lt, hw2_lt⟩⟩ := hN₀ N (by omega)
  have hβmem := (isReduced3DSolution_iff.mp (hsol N hN3)).1
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (T N),
      trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ 0 t ≤ ε / 2 := by
    intro t ht
    have hβt_le : β_N N t ≤ β_N N 0 * Real.exp (K * T N) := by
      refine (reduced3DSolution_beta_le_mul_exp hK hN3 (hsol N hN3) ht.1).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le))
        (hβmem 0).1
    have hβt_half : β_N N t ≤ 1 / 2 := hβt_le.trans hβle_half
    have : IsProbabilityMeasure
        (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N N t) (β_N N t) (A_N N t)))) :=
      isProbabilityMeasure_empiricalCircleMeasure _
    have : IsProbabilityMeasure (oaMeasure (α_N N t) (β_N N t)) :=
      isProbabilityMeasure_oaMeasure _ (hβmem t).1 (hβmem t).2
    have : IsProbabilityMeasure (oaMeasure α₀ (oaBeta K 0 t)) :=
      isProbabilityMeasure_oaMeasure _ (oaBeta_nonneg le_rfl t) (oaBeta_lt_one le_rfl zero_lt_one t)
    set w₁ : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (empiricalCircleMeasure (torusProj (ansatzPhiVec N (α_N N t) (β_N N t) (A_N N t))))
      (oaMeasure (α_N N t) (β_N N t))).toReal
    set w₂ : ℝ := (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (oaMeasure (α_N N t) (β_N N t)) (oaMeasure α₀ (oaBeta K 0 t))).toReal
    have htri : trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ 0 t ≤ w₁ + w₂ :=
      wassersteinEDist_toReal_triangle hp _ _ _
    have hw₁ : w₁ ≤ 3 * Real.pi / (N : ℝ) := by
      have h1 := wassersteinEDist_empirical_ansatzPhiVec_le p (N := N) (α_N N t) (A_N N t)
        (hβmem t).1 (hβmem t).2
      have hnum : Real.pi * (1 + β_N N t) ≤ (3 / 2) * Real.pi := by nlinarith [Real.pi_pos]
      have hden : (1 / 2 : ℝ) ≤ 1 - β_N N t := by linarith
      have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 2) hden
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      refine h1.trans ((div_le_div_of_nonneg_right hdiv hNpos.le).trans_eq ?_); ring
    have hw₂p : w₂ ^ p < (ε / 4) ^ p := by
      have hlip := oaMeasure_lipschitz_wasserstein_explicit hp (by norm_num : (1 / 2 : ℝ) < 1)
        (α_N N t) α₀ ⟨(hβmem t).1, hβt_half⟩ ⟨le_rfl, by norm_num⟩
      have hpi : Real.pi ^ (p + 1) / (Real.pi * (1 - (1 / 2 : ℝ)) ^ 2) = 4 * Real.pi ^ p := by
        rw [Real.rpow_add Real.pi_pos, Real.rpow_one]
        field_simp [Real.pi_pos.ne']; ring
      rw [hpi, zero_sub, abs_neg, abs_of_nonneg (hβmem t).1, abs_sub_comm α₀ (α_N N t)] at hlip
      have hw₂_eq : w₂ = (TauCeti.wassersteinEDist (ENNReal.ofReal p)
          (oaMeasure (α_N N t) (β_N N t)) (oaMeasure α₀ 0)).toReal := by
        dsimp [w₂]; rw [oaBeta_beta_zero]
      rw [← hw₂_eq] at hlip
      have hα_bd : |α_N N t - α₀| ≤ Real.pi / (N : ℝ) + |α_N N 0 - α₀| :=
        (abs_sub_le (α_N N t) (α_N N 0) α₀).trans
          (add_le_add (reduced3DSolution_alpha_sub_le K hN3 (hsol N hN3) 0 t) le_rfl)
      have hsum : |α_N N t - α₀| + β_N N t ≤
          Real.pi / (N : ℝ) + |α_N N 0 - α₀| + β_N N 0 * Real.exp (K * T N) := by linarith
      exact (hlip.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_lt hw2_lt
    have hw₂ : w₂ ≤ ε / 4 := by
      by_contra hgt; push Not at hgt
      have := Real.rpow_le_rpow (by positivity) hgt.le hp_pos.le
      linarith
    linarith
  rw [Real.dist_eq, sub_zero]
  have hne : ((fun t : ℝ ↦ trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ 0 t) ''
      Set.Icc 0 (T N)).Nonempty := ⟨_, ⟨0, ⟨le_rfl, hTN⟩, rfl⟩⟩
  have hbdd := trajWassersteinErr_bddAbove (K := K) hp N (α_N N) (β_N N) (A_N N) α₀ le_rfl
    zero_lt_one (Set.Icc 0 (T N))
  have hnn : 0 ≤ sSup ((fun t : ℝ ↦ trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ 0 t) ''
      Set.Icc 0 (T N)) :=
    (trajWassersteinErr_nonneg _ _ _ _ _ _ _ _ 0).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hTN⟩, rfl⟩)
  have hle : sSup ((fun t : ℝ ↦ trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ 0 t) ''
      Set.Icc 0 (T N)) ≤ ε / 2 :=
    csSup_le hne fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hpt t ht
  rw [abs_of_nonneg hnn]
  linarith

end UniformMeanFieldTheorem

/-! ### 4. Corollary: Quantitative Uniform-in-Time Convergence Rates -/

section QuantitativeRates

private lemma exp_neg_mul_div_rpow_le {c p N : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (hN : 1 ≤ N) :
    let m : ℕ := Nat.ceil (25 * p)
    Real.exp (-(c * N ^ (1 / (1 + 9 * p)))) /
        (c * N ^ (-(9 * p / (1 + 9 * p)))) ^ (5 / 2 : ℝ) ≤
      ((Nat.factorial m : ℝ) / c ^ ((m : ℝ) + 5 / 2)) * N ^ (-(p / (1 + 9 * p))) := by
  intro m
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hden_pos : 0 < 1 + 9 * p := by linarith
  set x : ℝ := c * N ^ (1 / (1 + 9 * p))
  have hx_pos : 0 < x := mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  have hfac : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le m
  have hexp_le : Real.exp (-x) ≤ (Nat.factorial m : ℝ) / x ^ m := by
    have h1 : x ^ m ≤ Real.exp x * (Nat.factorial m : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hfac
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos m), inv_mul_le_iff₀ (Real.exp_pos x)]
    exact h1
  have hm_ge : 25 * p ≤ (m : ℝ) := Nat.le_ceil (25 * p)
  have hdiv_le : Real.exp (-x) / (c * N ^ (-(9 * p / (1 + 9 * p)))) ^ (5 / 2 : ℝ) ≤
      ((Nat.factorial m : ℝ) / c ^ ((m : ℝ) + 5 / 2)) *
        N ^ (((45 / 2) * p - (m : ℝ)) / (1 + 9 * p)) := by
    refine (div_le_div_of_nonneg_right hexp_le (by positivity)).trans_eq ?_
    rw [div_div, ← Real.rpow_natCast x m,
      show x = c * N ^ (1 / (1 + 9 * p)) from rfl,
      Real.mul_rpow hc.le (Real.rpow_nonneg hNpos.le _),
      Real.mul_rpow hc.le (Real.rpow_nonneg hNpos.le _),
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
    have hc_mul : c ^ (m : ℝ) * c ^ (5 / 2 : ℝ) = c ^ ((m : ℝ) + 5 / 2) := by
      rw [← Real.rpow_add hc]
    have hN_mul : N ^ (1 / (1 + 9 * p) * (m : ℝ)) * N ^ (-(9 * p / (1 + 9 * p)) * (5 / 2 : ℝ)) =
        N ^ (-(((45 / 2) * p - (m : ℝ)) / (1 + 9 * p))) := by
      rw [← Real.rpow_add hNpos]; congr 1; field_simp [hden_pos.ne']; ring
    rw [mul_mul_mul_comm, hc_mul, hN_mul, Real.rpow_neg hNpos.le, div_mul_eq_div_div,
      div_inv_eq_mul]
  have hexp_ord : ((45 / 2) * p - (m : ℝ)) / (1 + 9 * p) ≤ -(p / (1 + 9 * p)) := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  exact hdiv_le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN hexp_ord) (by positivity))

private lemma unif_MFL_rate_rpow {K p α₀ β₀ C_α C_β : ℝ} (hK : 0 < K) (hp : 1 ≤ p)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) {α_N β_N A_N : ℕ → ℝ → ℝ}
    (hsol : ∀ N ≥ 3, IsReduced3DSolution K N (α_N N) (β_N N) (A_N N))
    (hα : ∀ N ≥ 3, |α_N N 0 - α₀| ≤ C_α * (N : ℝ) ^ (-(19 * p / (1 + 9 * p))))
    (hβ : ∀ N ≥ 3, |β_N N 0 - β₀| ≤ C_β * (N : ℝ) ^ (-(47 * p / (2 + 18 * p)))) :
    ∃ C_p > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ t ≥ 0,
      trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ^ p ≤
        C_p * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hden_pos : 0 < 1 + 9 * p := by linarith
  set c : ℝ := (1 - β₀) / 4
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_lt1 : c < 1 := by dsimp [c]; linarith
  set Cα' : ℝ := max 0 C_α
  set Cβ' : ℝ := max 0 C_β
  have hCα'_nn : 0 ≤ Cα' := le_max_left _ _
  have hCβ'_nn : 0 ≤ Cβ' := le_max_left _ _
  obtain ⟨C_I, hCI, hregI⟩ := trajWassersteinErr_rpow_le_regimeI hK hp hβ₀0 hβ₀1
  obtain ⟨C_II, hCII, hregII⟩ := trajWassersteinErr_rpow_le_regimeII_unif hK hp hβ₀0 hβ₀1
  have hβ_ev : ∀ᶠ N : ℕ in atTop, β₀ / 2 ≤ β_N N 0 ∧ β_N N 0 ≤ (1 + β₀) / 2 := by
    have hlim : Tendsto (fun N : ℕ ↦ Cβ' * (N : ℝ) ^ (-(47 * p / (2 + 18 * p)))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_rpow_neg_atTop (by positivity : 0 < 47 * p / (2 + 18 * p))).comp
          tendsto_natCast_atTop_atTop).const_mul Cβ'
    have hmin_pos : 0 < min (β₀ / 2) ((1 - β₀) / 2) := lt_min (by linarith) (by linarith)
    filter_upwards [eventually_ge_atTop 3, hlim.eventually (gt_mem_nhds hmin_pos)] with N hN3 hlt
    have hbd : |β_N N 0 - β₀| ≤ Cβ' * (N : ℝ) ^ (-(47 * p / (2 + 18 * p))) :=
      (hβ N hN3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have habs : |β_N N 0 - β₀| < min (β₀ / 2) ((1 - β₀) / 2) := hbd.trans_lt hlt
    exact ⟨by linarith [(abs_lt.mp habs).1, min_le_left (β₀ / 2) ((1 - β₀) / 2)],
      by linarith [(abs_lt.mp habs).2, min_le_right (β₀ / 2) ((1 - β₀) / 2)]⟩
  have hδN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ c * (N : ℝ) ^ (1 / (1 + 9 * p)) := by
    have ht : Tendsto (fun N : ℕ ↦ c * (N : ℝ) ^ (1 / (1 + 9 * p))) atTop atTop := by
      simpa only [Function.comp_def] using
        ((tendsto_rpow_atTop (by positivity : 0 < 1 / (1 + 9 * p))).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos
    exact ht.eventually (eventually_ge_atTop 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hβ_ev.and hδN_ev)
  set m : ℕ := Nat.ceil (25 * p)
  set K_I : ℝ := C_I * (c ^ (-p) + (Nat.factorial m : ℝ) / c ^ ((m : ℝ) + 5 / 2) +
    Cβ' / c ^ (5 / 2 : ℝ) + Cα' / c ^ 2)
  set K_II : ℝ := C_II * (1 + Cα' ^ p + c ^ (1 / 9 : ℝ))
  set K_fin : ℝ := Real.pi ^ p * ((max N₁ 3 : ℕ) : ℝ) ^ (p / (1 + 9 * p))
  refine ⟨max (max K_I K_II) K_fin, lt_of_lt_of_le (by positivity : 0 < K_II)
    (le_trans (le_max_right K_I K_II) (le_max_left _ _)), fun N _ hN3 t ht0 ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  by_cases hbig : N₁ ≤ N
  · obtain ⟨⟨hβlo, hβhi⟩, hδN_ge⟩ := hN₁ N hbig
    set δ : ℝ := c * (N : ℝ) ^ (-(9 * p / (1 + 9 * p)))
    have hδ0 : 0 < δ := mul_pos hc_pos (Real.rpow_pos_of_pos hNpos _)
    have hδc : δ ≤ c :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hN1
        (neg_nonpos.mpr (by positivity))) hc_pos.le).trans_eq (mul_one c)
    have hδ1 : δ < 1 := hδc.trans_lt hc_lt1
    have hδN_eq : δ * (N : ℝ) = c * (N : ℝ) ^ (1 / (1 + 9 * p)) := by
      dsimp [δ]; rw [mul_assoc, ← Real.rpow_add_one hNpos.ne']
      congr 2; field_simp [hden_pos.ne']; ring
    have hδN : 1 ≤ δ * (N : ℝ) := hδN_eq ▸ hδN_ge
    have hδ_hi : δ ≤ (1 - β₀) / 4 := hδc
    have hmax : max β₀ (β_N N 0) < 1 - δ := max_lt (by linarith) (by linarith)
    rcases le_or_gt t (splittingTime K β₀ (β_N N) (1 - δ)) with hle | hgt
    · have hbd := hregI hN3 α₀ (hsol N hN3) (by linarith) hδ0 hδ1 hmax hδN ⟨ht0, hle⟩
      have ht1 : 1 / (δ * (N : ℝ)) ^ p = c ^ (-p) * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        rw [hδN_eq, Real.mul_rpow hc_pos.le (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le,
          one_div, mul_inv, ← Real.rpow_neg hc_pos.le, ← Real.rpow_neg hNpos.le]
        congr 2; ring
      have ht2 : Real.exp (-(δ * (N : ℝ))) / δ ^ (5 / 2 : ℝ) ≤
          ((Nat.factorial m : ℝ) / c ^ ((m : ℝ) + 5 / 2)) * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        rw [hδN_eq]; exact exp_neg_mul_div_rpow_le hc_pos hp hN1
      have ht3 : |β_N N 0 - β₀| / δ ^ (5 / 2 : ℝ) ≤
          (Cβ' / c ^ (5 / 2 : ℝ)) * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        have h1 : |β_N N 0 - β₀| ≤ Cβ' * (N : ℝ) ^ (-(47 * p / (2 + 18 * p))) :=
          (hβ N hN3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
        dsimp [δ]; rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul hNpos.le, mul_div_mul_comm, ← Real.rpow_sub hNpos]
        congr 2; field_simp [hden_pos.ne']; ring
      have ht4 : |α_N N 0 - α₀| / δ ^ 2 ≤
          (Cα' / c ^ 2) * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        have h1 : |α_N N 0 - α₀| ≤ Cα' * (N : ℝ) ^ (-(19 * p / (1 + 9 * p))) :=
          (hα N hN3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
        have hsq : ((N : ℝ) ^ (-(9 * p / (1 + 9 * p)))) ^ (2 : ℕ) =
            (N : ℝ) ^ (-(18 * p / (1 + 9 * p))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
        dsimp [δ]; rw [mul_pow, hsq, mul_div_mul_comm, ← Real.rpow_sub hNpos]
        congr 2; field_simp [hden_pos.ne']; ring
      have hsum : C_I * (1 / (δ * (N : ℝ)) ^ p + Real.exp (-(δ * (N : ℝ))) / δ ^ (5 / 2 : ℝ) +
          |β_N N 0 - β₀| / δ ^ (5 / 2 : ℝ) + |α_N N 0 - α₀| / δ ^ 2) ≤
          K_I * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        have hinner := add_le_add (add_le_add (add_le_add ht1.le ht2) ht3) ht4
        exact (mul_le_mul_of_nonneg_left hinner hCI.le).trans_eq (by dsimp [K_I]; ring)
      exact hbd.trans (hsum.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left K_I K_II) (le_max_left _ _)) (by positivity)))
    · have hbd := hregII hN3 α₀ (hsol N hN3) hβlo hβhi hδ0 hδ_hi hgt.le
      have ht1 : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        rw [one_div, ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        rw [neg_le_neg_iff, div_le_one hden_pos]; linarith
      have ht2 : |α_N N 0 - α₀| ^ p ≤ Cα' ^ p * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        have h1 : |α_N N 0 - α₀| ≤ Cα' * (N : ℝ) ^ (-(19 * p / (1 + 9 * p))) :=
          (hα N hN3).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hp_pos.le
        rw [Real.mul_rpow hCα'_nn (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le] at h2
        refine h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
          (by positivity))
        rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
      have ht3 : δ ^ (1 / 9 : ℝ) = c ^ (1 / 9 : ℝ) * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        dsimp [δ]; rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul hNpos.le]
        congr 2; field_simp [hden_pos.ne']
      have hsum : C_II * (1 / (N : ℝ) + |α_N N 0 - α₀| ^ p + δ ^ (1 / 9 : ℝ)) ≤
          K_II * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
        have hinner := add_le_add (add_le_add ht1 ht2) ht3.le
        exact (mul_le_mul_of_nonneg_left hinner hCII.le).trans_eq (by dsimp [K_II]; ring)
      exact hbd.trans (hsum.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right K_I K_II) (le_max_left _ _)) (by positivity)))
  · have hlt : (N : ℝ) ≤ (max N₁ 3 : ℕ) := by exact_mod_cast (by omega : N ≤ max N₁ 3)
    have hpi : trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ^ p ≤ Real.pi ^ p :=
      Real.rpow_le_rpow (trajWassersteinErr_nonneg _ _ _ _ _ _ _ _ _)
        (trajWassersteinErr_le_pi hp N _ _ _ α₀ hβ₀0.le hβ₀1 t) hp_pos.le
    have h1 : Real.pi ^ p ≤ K_fin * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
      have hpow : (N : ℝ) ^ (p / (1 + 9 * p)) ≤ ((max N₁ 3 : ℕ) : ℝ) ^ (p / (1 + 9 * p)) :=
        Real.rpow_le_rpow hNpos.le hlt (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg Real.pi_pos.le p)
      have h2 := mul_le_mul_of_nonneg_right hmul
        (Real.rpow_nonneg hNpos.le (-(p / (1 + 9 * p))))
      rw [mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one] at h2
      exact h2
    exact hpi.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Corollary (`\eqref{W_p_rate}`): quantitative uniform-in-time $W_p$ convergence rate
$O(N^{-p/(1+9p)})$ for $p > 1$ and $\beta_0 \in (0, 1)$. -/
theorem unif_MFL_rate_gt_one {K p α₀ β₀ C_α C_β : ℝ} (hK : 0 < K) (hp : 1 < p)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) {α_N β_N A_N : ℕ → ℝ → ℝ}
    (hsol : ∀ N ≥ 3, IsReduced3DSolution K N (α_N N) (β_N N) (A_N N))
    (hα : ∀ N ≥ 3, |α_N N 0 - α₀| ≤ C_α * (N : ℝ) ^ (-(19 * p / (1 + 9 * p))))
    (hβ : ∀ N ≥ 3, |β_N N 0 - β₀| ≤ C_β * (N : ℝ) ^ (-(47 * p / (2 + 18 * p)))) :
    ∃ C_p > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      (∀ t ≥ 0, trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ^ p ≤
        C_p * (N : ℝ) ^ (-(p / (1 + 9 * p)))) ∧
      sSup ((fun t : ℝ ↦ trajWassersteinErr p K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ^ p) ''
        Set.Ici 0) ≤ C_p * (N : ℝ) ^ (-(p / (1 + 9 * p))) := by
  obtain ⟨C_p, hCp, hbd⟩ := unif_MFL_rate_rpow hK hp.le hβ₀0 hβ₀1 hsol hα hβ
  refine ⟨C_p, hCp, fun N _ hN ↦ ⟨hbd N hN, csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩; exact hbd N hN t ht

/-- Corollary (`\eqref{W_1_rate}`): quantitative uniform-in-time $W_1$ convergence rate
$O(N^{-1/10} (\ln N)^{9/10})$ for $\beta_0 \in (0, 1)$. -/
theorem unif_MFL_rate_one {K α₀ β₀ C_α C_β : ℝ} (hK : 0 < K)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) {α_N β_N A_N : ℕ → ℝ → ℝ}
    (hsol : ∀ N ≥ 3, IsReduced3DSolution K N (α_N N) (β_N N) (A_N N))
    (hα : ∀ N ≥ 3, |α_N N 0 - α₀| ≤ C_α * (N : ℝ) ^ (-(19 / 10 : ℝ)))
    (hβ : ∀ N ≥ 3, |β_N N 0 - β₀| ≤ C_β * (N : ℝ) ^ (-(47 / 20 : ℝ))) :
    ∃ C_1 > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      (∀ t ≥ 0, trajWassersteinErr 1 K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ≤
        C_1 * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (Real.log N) ^ (9 / 10 : ℝ)) ∧
      sSup ((fun t : ℝ ↦ trajWassersteinErr 1 K N (α_N N) (β_N N) (A_N N) α₀ β₀ t) ''
        Set.Ici 0) ≤ C_1 * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (Real.log N) ^ (9 / 10 : ℝ) := by
  have hα' : ∀ N ≥ 3, |α_N N 0 - α₀| ≤ C_α * (N : ℝ) ^ (-(19 * (1 : ℝ) / (1 + 9 * 1))) := by
    intro N hN; convert hα N hN using 2; norm_num
  have hβ' : ∀ N ≥ 3, |β_N N 0 - β₀| ≤ C_β * (N : ℝ) ^ (-(47 * (1 : ℝ) / (2 + 18 * 1))) := by
    intro N hN; convert hβ N hN using 2; norm_num
  obtain ⟨C_1, hC1, hbd⟩ := unif_MFL_rate_rpow hK le_rfl hβ₀0 hβ₀1 hsol hα' hβ'
  refine ⟨C_1, hC1, fun N _ hN ↦ ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog_ge : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)).le
  have hlog_rpow : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (9 / 10 : ℝ) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow zero_le_one hlog_ge (by norm_num : (0 : ℝ) ≤ 9 / 10)
  have hpt : ∀ t ≥ 0, trajWassersteinErr 1 K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ≤
      C_1 * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (Real.log N) ^ (9 / 10 : ℝ) := fun t ht ↦ by
    have h1 := hbd N hN t ht
    rw [Real.rpow_one, show -(1 / (1 + 9 * (1 : ℝ))) = -(1 / 10 : ℝ) by norm_num] at h1
    exact h1.trans (le_mul_of_one_le_right (by positivity) hlog_rpow)
  exact ⟨hpt, csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hpt t ht⟩

/-- Corollary ($\beta(0) = \beta_N(0) = 0$): uniform-in-time $O(N^{-1})$ $W_p$ convergence rate
when both finite-$N$ and limiting initial order parameters vanish. -/
theorem unif_MFL_rate_beta_zero {K p α₀ : ℝ} {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) (hβN0 : β_N 0 = 0) :
    (∀ t : ℝ, trajWassersteinErr p K N α_N β_N A_N α₀ 0 t ≤ Real.pi / N) ∧
    sSup ((fun t : ℝ ↦ trajWassersteinErr p K N α_N β_N A_N α₀ 0 t) '' Set.Ici 0) ≤
      Real.pi / N := by
  obtain ⟨_, hβz, _⟩ := reduced3DSolution_eq_const_of_beta_zero hN hsol hβN0
  have hpt : ∀ t : ℝ, trajWassersteinErr p K N α_N β_N A_N α₀ 0 t ≤ Real.pi / N := fun t ↦ by
    rw [trajWassersteinErr_def, hβz t, oaBeta_beta_zero, oaMeasure_beta_zero,
      ← oaMeasure_beta_zero (α_N t)]
    have h1 := wassersteinEDist_empirical_ansatzPhiVec_le p (N := N) (α_N t) (A_N t)
      le_rfl zero_lt_one
    simpa only [add_zero, mul_one, sub_zero, div_one] using h1
  exact ⟨hpt, csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ fun _ ⟨t, _, hy⟩ ↦ hy ▸ hpt t⟩

end QuantitativeRates

/-! ### 5. Closing Inequalities and Joint Intended-Domain Non-Vacuity -/

section ClosingInequalitiesAndNonVacuity

/-- Closing log-power consequence: for every $\varepsilon > 0$, the $W_1$ rate yields
$O(N^{-1/10 + \varepsilon})$ uniformly in time. -/
theorem unif_MFL_rate_one_eps {K α₀ β₀ C_α C_β ε : ℝ} (hK : 0 < K)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) (hε : 0 < ε) {α_N β_N A_N : ℕ → ℝ → ℝ}
    (hsol : ∀ N ≥ 3, IsReduced3DSolution K N (α_N N) (β_N N) (A_N N))
    (hα : ∀ N ≥ 3, |α_N N 0 - α₀| ≤ C_α * (N : ℝ) ^ (-(19 / 10 : ℝ)))
    (hβ : ∀ N ≥ 3, |β_N N 0 - β₀| ≤ C_β * (N : ℝ) ^ (-(47 / 20 : ℝ))) :
    ∃ C_ε > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      (∀ t ≥ 0, trajWassersteinErr 1 K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ≤
        C_ε * (N : ℝ) ^ (-(1 / 10 : ℝ) + ε)) ∧
      sSup ((fun t : ℝ ↦ trajWassersteinErr 1 K N (α_N N) (β_N N) (A_N N) α₀ β₀ t) ''
        Set.Ici 0) ≤ C_ε * (N : ℝ) ^ (-(1 / 10 : ℝ) + ε) := by
  obtain ⟨C_1, hC1, hbd⟩ := unif_MFL_rate_one hK hβ₀0 hβ₀1 hsol hα hβ
  set ε' : ℝ := (10 / 9) * ε
  have hε' : 0 < ε' := by positivity
  set C_ε : ℝ := C_1 * (Real.exp 1 * ε') ^ (-(9 / 10 : ℝ))
  refine ⟨C_ε, by positivity, fun N _ hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ ε' / (Real.exp 1 * ε') :=
    log_le_rpow_div_exp_mul hε' hNpos
  have hlog_rpow : (Real.log (N : ℝ)) ^ (9 / 10 : ℝ) ≤
      (Real.exp 1 * ε') ^ (-(9 / 10 : ℝ)) * (N : ℝ) ^ ε := by
    calc (Real.log (N : ℝ)) ^ (9 / 10 : ℝ)
        ≤ ((N : ℝ) ^ ε' / (Real.exp 1 * ε')) ^ (9 / 10 : ℝ) :=
          Real.rpow_le_rpow hlog_nn hlog_le (by norm_num)
      _ = ((N : ℝ) ^ ε') ^ (9 / 10 : ℝ) / (Real.exp 1 * ε') ^ (9 / 10 : ℝ) :=
          Real.div_rpow (Real.rpow_nonneg hNpos.le _) (by positivity) _
      _ = (Real.exp 1 * ε') ^ (-(9 / 10 : ℝ)) * (N : ℝ) ^ ε := by
          rw [← Real.rpow_mul hNpos.le, show ε' * (9 / 10 : ℝ) = ε by dsimp [ε']; ring,
            Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
  have hpt : ∀ t ≥ 0, trajWassersteinErr 1 K N (α_N N) (β_N N) (A_N N) α₀ β₀ t ≤
      C_ε * (N : ℝ) ^ (-(1 / 10 : ℝ) + ε) := fun t ht ↦ by
    have h1 := (hbd N hN).1 t ht
    have h2 := mul_le_mul_of_nonneg_left hlog_rpow
      (by positivity : 0 ≤ C_1 * (N : ℝ) ^ (-(1 / 10 : ℝ)))
    refine h1.trans (h2.trans_eq ?_)
    rw [Real.rpow_add hNpos]; dsimp [C_ε]; ring
  exact ⟨hpt, csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hpt t ht⟩

/-- Exponent monotonicity `W_{p₁} ≤ W_{p₂}` for the trajectory Wasserstein error. -/
theorem trajWassersteinErr_mono_of_le {K p₁ p₂ α₀ β₀ : ℝ} (hp₁₂ : p₁ ≤ p₂)
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) {N : ℕ} [NeZero N] {α_N β_N A_N : ℝ → ℝ} (t : ℝ) :
    trajWassersteinErr p₁ K N α_N β_N A_N α₀ β₀ t ≤
      trajWassersteinErr p₂ K N α_N β_N A_N α₀ β₀ t := by
  have := isProb_empirical_ansatz N (α_N t) (β_N t) (A_N t)
  have := isProb_oa_t (K := K) hβ₀0 hβ₀1 α₀ t
  exact wassersteinEDist_mono_of_le hp₁₂

/-- Reverse Wasserstein equivalence `W_{p₁} ≤ π^{1 - p₂/p₁} W_{p₂}^{p₂/p₁}` on $\mathbb{T}$. -/
theorem trajWassersteinErr_le_pi_mul_rpow_of_le {K p₁ p₂ α₀ β₀ : ℝ} (hp₂ : 1 ≤ p₂) (hp₂₁ : p₂ ≤ p₁)
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1) {N : ℕ} [NeZero N] {α_N β_N A_N : ℝ → ℝ} (t : ℝ) :
    trajWassersteinErr p₁ K N α_N β_N A_N α₀ β₀ t ≤
      Real.pi ^ (1 - p₂ / p₁) * trajWassersteinErr p₂ K N α_N β_N A_N α₀ β₀ t ^ (p₂ / p₁) := by
  have := isProb_empirical_ansatz N (α_N t) (β_N t) (A_N t)
  have := isProb_oa_t (K := K) hβ₀0 hβ₀1 α₀ t
  exact wassersteinEDist_le_pi_mul_rpow_of_le hp₂ hp₂₁

/-- Joint intended-domain non-vacuity witness: concrete non-degenerate trajectories
($K = 1$, $\alpha_0 = 1/3$, $\beta_0 = 1/2$, $q = 0$, $N \ge 3$) simultaneously satisfying
`kuramotoUnstableSet_eq_unstableParamSet`, `conv_manifolds`, `unif_MFL_pos`,
`unif_MFL_rate_gt_one` ($p = 2$), and `unif_MFL_rate_one` ($p = 1$). -/
theorem unif_MFL_nonvacuity_witness :
    ∃ (α_N β_N A_N : ℕ → ℝ → ℝ),
      (∀ N ≥ 3, IsReduced3DSolution 1 N (α_N N) (β_N N) (A_N N) ∧
        α_N N 0 = 1 / 3 ∧ β_N N 0 = 1 / 2 ∧ A_N N 0 = 0) ∧
      (∀ N ≥ 3, kuramotoUnstableSet 1 N (torusProj (incoherentEquilibrium N 0)) =
        unstableParamSet N (0 : AddCircle (2 * Real.pi))) ∧
      (∃ C_p > 0, ∃ C > 0, ∀ (N : ℕ) (hN : 3 ≤ N),
        have : NeZero N := ⟨by omega⟩
        Metric.hausdorffDist
            (empiricalWasserstein 2 ''
              unstableParamSetRestricted N (0 : AddCircle (2 * Real.pi)) (1 / 2))
            (oaManifold 2 (1 / 2) (by norm_num)) ≤ C_p / N ∧
        Metric.hausdorffDist
            (stepLiftLp (by omega : 1 ≤ N) '' unstableRealSetRestricted N 0 (1 / 2))
            (clUnstableManifold 0 (1 / 2) (by norm_num)) ≤ C / N) ∧
      Tendsto (fun n : ℕ ↦ sSup ((fun t : ℝ ↦
        trajWassersteinErr 2 1 (n + 3) (α_N (n + 3)) (β_N (n + 3)) (A_N (n + 3))
          (1 / 3) (1 / 2) t) '' Set.Ici 0)) atTop (𝓝 0) ∧
      (∃ C₂ > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ t ≥ 0,
        trajWassersteinErr 2 1 N (α_N N) (β_N N) (A_N N) (1 / 3) (1 / 2) t ^ (2 : ℝ) ≤
          C₂ * (N : ℝ) ^ (-(2 / (1 + 9 * (2 : ℝ))))) ∧
      (∃ C₁ > 0, ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ t ≥ 0,
        trajWassersteinErr 1 1 N (α_N N) (β_N N) (A_N N) (1 / 3) (1 / 2) t ≤
          C₁ * (N : ℝ) ^ (-(1 / 10 : ℝ)) * (Real.log N) ^ (9 / 10 : ℝ)) := by
  classical
  have hsol_ex : ∀ N : ℕ, 3 ≤ N →
      ∃ α β A : ℝ → ℝ, IsReduced3DSolution 1 N α β A ∧ α 0 = 1 / 3 ∧ β 0 = 1 / 2 ∧ A 0 = 0 :=
    fun N hN ↦ exists_isReduced3DSolution 1 hN (1 / 3) ⟨by norm_num, by norm_num⟩ 0
  let α_N : ℕ → ℝ → ℝ := fun N ↦
    if h : 3 ≤ N then Classical.choose (hsol_ex N h) else fun _ ↦ 1 / 3
  let β_N : ℕ → ℝ → ℝ := fun N ↦
    if h : 3 ≤ N then Classical.choose (Classical.choose_spec (hsol_ex N h)) else fun _ ↦ 1 / 2
  let A_N : ℕ → ℝ → ℝ := fun N ↦
    if h : 3 ≤ N then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hsol_ex N h)))
    else fun _ ↦ 0
  have hprops : ∀ N ≥ 3, IsReduced3DSolution 1 N (α_N N) (β_N N) (A_N N) ∧
      α_N N 0 = 1 / 3 ∧ β_N N 0 = 1 / 2 ∧ A_N N 0 = 0 := fun N hN ↦ by
    dsimp [α_N, β_N, A_N]; simp only [hN, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsol_ex N hN)))
  have hα_lim : Tendsto (fun N ↦ α_N N 0) atTop (𝓝 (1 / 3)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 3] with N hN; exact (hprops N hN).2.1.symm)
  have hβ_lim : Tendsto (fun N ↦ β_N N 0) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 3] with N hN; exact (hprops N hN).2.2.1.symm)
  have hcm : ∃ C_p > 0, ∃ C > 0, ∀ (N : ℕ) (hN : 3 ≤ N),
      have : NeZero N := ⟨by omega⟩
      Metric.hausdorffDist
          (empiricalWasserstein 2 ''
            unstableParamSetRestricted N (0 : AddCircle (2 * Real.pi)) (1 / 2))
          (oaManifold 2 (1 / 2) (by norm_num)) ≤ C_p / N ∧
      Metric.hausdorffDist
          (stepLiftLp (by omega : 1 ≤ N) '' unstableRealSetRestricted N 0 (1 / 2))
          (clUnstableManifold 0 (1 / 2) (by norm_num)) ≤ C / N := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    obtain ⟨C_p, hCp, C, hC, h⟩ := conv_manifolds (βtilde := 1 / 2) (by norm_num) (by norm_num) 2
    exact ⟨C_p, hCp, C, hC, fun N hN ↦ by simpa using h N hN 0⟩
  have hrate2 := unif_MFL_rate_gt_one (K := 1) (p := 2) (α₀ := 1 / 3) (β₀ := 1 / 2)
    (C_α := 1) (C_β := 1) zero_lt_one one_lt_two (by norm_num) (by norm_num)
    (fun N hN ↦ (hprops N hN).1)
    (fun N hN ↦ by rw [(hprops N hN).2.1, sub_self, abs_zero]; positivity)
    (fun N hN ↦ by rw [(hprops N hN).2.2.1, sub_self, abs_zero]; positivity)
  have hrate1 := unif_MFL_rate_one (K := 1) (α₀ := 1 / 3) (β₀ := 1 / 2)
    (C_α := 1) (C_β := 1) zero_lt_one (by norm_num) (by norm_num)
    (fun N hN ↦ (hprops N hN).1)
    (fun N hN ↦ by rw [(hprops N hN).2.1, sub_self, abs_zero]; positivity)
    (fun N hN ↦ by rw [(hprops N hN).2.2.1, sub_self, abs_zero]; positivity)
  refine ⟨α_N, β_N, A_N, hprops,
    fun N hN ↦ kuramotoUnstableSet_eq_unstableParamSet zero_lt_one hN 0,
    hcm,
    unif_MFL_pos zero_lt_one one_le_two (by norm_num) (by norm_num)
      (fun N hN ↦ (hprops N hN).1) hα_lim hβ_lim,
    ?_, ?_⟩
  · obtain ⟨C₂, hC2, h⟩ := hrate2; exact ⟨C₂, hC2, fun N _ hN ↦ (h N hN).1⟩
  · obtain ⟨C₁, hC1, h⟩ := hrate1; exact ⟨C₁, hC1, fun N _ hN ↦ (h N hN).1⟩

end ClosingInequalitiesAndNonVacuity

end Papers.arxiv_2608_24453
