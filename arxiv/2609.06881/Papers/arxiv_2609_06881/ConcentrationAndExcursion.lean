module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2609_06881.Defs

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Concentration Inequalities, Excursion Bounds, and Poisson Median

Algorithmic parameter sequences, $M/M/1$ busy-period excursion probabilities, non-independent
Bernoulli tail bounds, Ville supermartingale maximal inequalities with exponential ratio
concentration algebra, and the integer Poisson median bound from `arXiv:2609.06881v1`, verified
under standard Lean axioms.

## Main declarations

`rMinParam`, `rMaxParam`, `alphaThresh`, `log_add_one_pow_four_sub_lt_six`,
`alphaThresh_sub_le_six`, `safetyRadius`, `tendsto_safetyRadius_atTop`, `mm1ReachProb`,
`mm1ReachProb_antitone`, `mm1ReachProb_ge`, `mm1Scale`, `mm1Scale_harmonic`, `vStar`,
`vStar_pos`, `vStar_lt_two_fifths`, `vStar_lt_one`, `nine_le_of_alphaThresh_le`,
`three_mul_sub_pow_four_div_512_lt_17`, `lem_copulas`, `ville_supermartingale_exists_ge`,
`log_one_add_sub_div_ge`, `div_one_sub_add_log_ge`, `abs_div_sub_rStar_ge_imp`,
`poissonMeasure_real_Ici_self_ge_half`.

## Source correspondence

* `\label{eq:def_alpha_k}`, `\label{eq:def_M_k}` (`RegretBound.tex`, `ProofOutline.tex`,
  `Appendix.tex`): `rMinParam`, `rMaxParam`, `alphaThresh`, `log_add_one_pow_four_sub_lt_six`,
  `alphaThresh_sub_le_six`, `safetyRadius`, `tendsto_safetyRadius_atTop`.
* `\label{eq:def_vr}`, `\label{eq:f_bnd}` (`ProofOutline.tex`,
  `Appendix.tex`): `mm1ReachProb`, `mm1Scale`, `mm1Scale_harmonic`, `vStar`,
  `nine_le_of_alphaThresh_le`, `three_mul_sub_pow_four_div_512_lt_17`.
* `\label{lem:copulas}` (`ProofOutline.tex`, `Appendix.tex`): `lem_copulas`.
* `\label{eq:ville}`–`\label{eq:r_mu_inclusion}` (`Appendix.tex`):
  `ville_supermartingale_exists_ge`, `log_one_add_sub_div_ge`, `div_one_sub_add_log_ge`,
  `abs_div_sub_rStar_ge_imp`.
* `\label{eq:p_bnd_t0}` (`Appendix.tex`): `poissonMeasure_real_Ici_self_ge_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal ENNReal

/-! ### Algorithmic threshold and safety-radius sequences -/

/-- Lower admissible ratio bound $r_{\min} = \mu_{\min} / \mu_{\max}$ for LASED clipping. -/
noncomputable def rMinParam (μMin μMax : ℝ) : ℝ := μMin / μMax

lemma rMinParam_def (μMin μMax : ℝ) : rMinParam μMin μMax = μMin / μMax := by rfl

@[simp, grind =]
lemma rMinParam_apply (μMin μMax : ℝ) : rMinParam μMin μMax = μMin / μMax := by rfl

/-- Positivity of $r_{\min}$ when $\mu_{\min}, \mu_{\max} > 0$. -/
lemma rMinParam_pos {μMin μMax : ℝ} (hMin : 0 < μMin) (hMax : 0 < μMax) :
    0 < rMinParam μMin μMax :=
  div_pos hMin hMax

/-- Upper admissible ratio bound $r_{\max} = \mu_{\max} / \mu_{\min}$ for LASED clipping. -/
noncomputable def rMaxParam (μMin μMax : ℝ) : ℝ := μMax / μMin

lemma rMaxParam_def (μMin μMax : ℝ) : rMaxParam μMin μMax = μMax / μMin := by rfl

@[simp, grind =]
lemma rMaxParam_apply (μMin μMax : ℝ) : rMaxParam μMin μMax = μMax / μMin := by rfl

/-- Positivity of $r_{\max}$ when $\mu_{\min}, \mu_{\max} > 0$. -/
lemma rMaxParam_pos {μMin μMax : ℝ} (hMin : 0 < μMin) (hMax : 0 < μMax) :
    0 < rMaxParam μMin μMax :=
  div_pos hMax hMin

/-- Strict interior containment $r_{\min} < r^* < r_{\max}$ when $\mu_1, \mu_2 \in
(\mu_{\min}, \mu_{\max})$ and $\mu_{\min} > 0$. -/
lemma rMinParam_lt_rStar_and_rStar_lt_rMaxParam {μMin μMax μ₁ μ₂ : ℝ} (hMin : 0 < μMin)
    (h₁Min : μMin < μ₁) (h₁Max : μ₁ < μMax) (h₂Min : μMin < μ₂) (h₂Max : μ₂ < μMax) :
    rMinParam μMin μMax < rStar μ₁ μ₂ ∧ rStar μ₁ μ₂ < rMaxParam μMin μMax := by
  have hMax : 0 < μMax := by linarith
  have hμ₁ : 0 < μ₁ := by linarith
  rw [rMinParam_apply, rMaxParam_apply, rStar_apply, div_lt_div_iff₀ hMax hμ₁,
    div_lt_div_iff₀ hμ₁ hMin]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exploration sample threshold $\alpha(k) = \lceil \ln(k + 1)^4 \rceil$. -/
noncomputable def alphaThresh (k : ℕ) : ℕ := ⌈Real.log ((k : ℝ) + 1) ^ 4⌉₊

lemma alphaThresh_def (k : ℕ) : alphaThresh k = ⌈Real.log ((k : ℝ) + 1) ^ 4⌉₊ := by rfl

/-- Real lower bound $\ln(k + 1)^4 \le \alpha(k)$. -/
lemma le_alphaThresh (k : ℕ) : Real.log ((k : ℝ) + 1) ^ 4 ≤ (alphaThresh k : ℝ) :=
  Nat.le_ceil _

/-- For every episode index $k \ge 1$, the exploration threshold satisfies $\alpha(k) \ge 1$. -/
lemma alphaThresh_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ alphaThresh k := by
  rw [alphaThresh_def, Nat.one_le_iff_ne_zero]
  refine (Nat.ceil_pos.mpr ?_).ne'
  have hlog : 0 < Real.log ((k : ℝ) + 1) := by
    refine Real.log_pos ?_
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  positivity

/-- Monotonicity of the exploration threshold sequence $k \mapsto \alpha(k)$. -/
lemma alphaThresh_mono : Monotone alphaThresh := by
  intro a b hab
  rw [alphaThresh_def, alphaThresh_def]
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  refine Nat.ceil_mono (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) ?_ 4)
  exact Real.log_le_log (by linarith) (by linarith)

private lemma four_mul_cube_lt_six_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    4 * u ^ 3 < 6 * Real.exp u := by
  set t : ℝ := u / 3
  have ht : 0 ≤ t := by positivity
  have hsum : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    norm_num [Nat.factorial] at h
    linarith
  have hlin : 21 / 8 * t < 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    nlinarith [mul_nonneg ht (sq_nonneg (t - 1)), sq_nonneg (40 * t - 43)]
  have hpow : (21 / 8 * t) ^ 3 < (Real.exp t) ^ 3 :=
    (pow_lt_pow_left₀ hlin (by positivity) (by norm_num)).trans_le
      (pow_le_pow_left₀ (by positivity) hsum 3)
  have hexp : (Real.exp t) ^ 3 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [t]
    ring
  have hu_eq : u = 3 * t := by dsimp [t]; ring
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have h1 : (21 / 8 * t) ^ 3 = 9261 / 512 * t ^ 3 := by ring
  have h2 : 4 * u ^ 3 = 108 * t ^ 3 := by rw [hu_eq]; ring
  rw [hexp, h1] at hpow
  linarith

/-- Increment bound $\ln(m + 1)^4 - \ln(m)^4 < 6$ for every integer $m \ge 1$. -/
theorem log_add_one_pow_four_sub_lt_six {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m : ℝ) + 1) ^ 4 - Real.log (m : ℝ) ^ 4 < 6 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let f : ℝ → ℝ := fun x ↦ Real.log x ^ 4
  let f' : ℝ → ℝ := fun x ↦ ↑(4 : ℕ) * Real.log x ^ (4 - 1) * x⁻¹
  have hderiv : ∀ x ∈ Icc (m : ℝ) ((m : ℝ) + 1), HasDerivAt f (f' x) x := fun x hx ↦
    (Real.hasDerivAt_log (hm_pos.trans_le hx.1).ne').pow 4
  have hcont : ContinuousOn f (Icc (m : ℝ) ((m : ℝ) + 1)) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : (m : ℝ) < (m : ℝ) + 1)
    hcont (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hc_pos : 0 < c := hm_pos.trans hc.1
  have hu : 0 ≤ Real.log c := Real.log_nonneg (hm1.trans hc.1.le)
  have hbound := four_mul_cube_lt_six_mul_exp hu
  rw [Real.exp_log hc_pos] at hbound
  have hf'c : f' c < 6 := by
    dsimp [f']
    rw [← div_eq_mul_inv, div_lt_iff₀ hc_pos]
    simpa using hbound
  have hslope : (f ((m : ℝ) + 1) - f (m : ℝ)) / (((m : ℝ) + 1) - (m : ℝ)) =
      Real.log ((m : ℝ) + 1) ^ 4 - Real.log (m : ℝ) ^ 4 := by
    dsimp [f]
    ring
  linarith

/-- Stepwise ceiling difference bound $\alpha(k) - \alpha(k - 1)\mathbf{1}_{k \ge 2} \le 6$. -/
theorem alphaThresh_sub_le_six (k : ℕ) :
    (alphaThresh k : ℝ) - (if 2 ≤ k then (alphaThresh (k - 1) : ℝ) else 0) ≤ 6 := by
  split_ifs with hk2
  · have hk1 : 1 ≤ k := by omega
    have hprev : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
    have hlt := log_add_one_pow_four_sub_lt_six hk1
    have hle_prev : Real.log (k : ℝ) ^ 4 ≤ (alphaThresh (k - 1) : ℝ) := by
      simpa only [alphaThresh_def, hprev] using le_alphaThresh (k - 1)
    have hceil : alphaThresh k ≤ alphaThresh (k - 1) + 6 := by
      rw [alphaThresh_def, Nat.ceil_le]
      push_cast
      linarith
    have hceil' : (alphaThresh k : ℝ) ≤ (alphaThresh (k - 1) : ℝ) + 6 := by exact_mod_cast hceil
    linarith
  · interval_cases k
    · simp [alphaThresh_def]
    · have hlog2 : Real.log 2 ≤ 1 := by
        have hlt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact (Real.log_lt_log (by norm_num) hlt).le.trans_eq (Real.log_exp 1)
      have hceil : alphaThresh 1 ≤ 1 := by
        rw [alphaThresh_def, Nat.ceil_le]
        norm_num
        exact pow_le_one₀ (Real.log_nonneg (by norm_num)) hlog2
      have hceil' : (alphaThresh 1 : ℝ) ≤ 1 := by exact_mod_cast hceil
      linarith

/-- Logarithmic queue-length safety radius $m(k) = \lfloor c_1 \ln k \rfloor$. -/
noncomputable def safetyRadius (c₁ : ℝ) (k : ℕ) : ℕ := ⌊c₁ * Real.log (k : ℝ)⌋₊

lemma safetyRadius_def (c₁ : ℝ) (k : ℕ) : safetyRadius c₁ k = ⌊c₁ * Real.log (k : ℝ)⌋₊ := by rfl

/-- Positivity $m(k) \ge 1$ whenever $c_1 > 0$ and $k \ge \exp(1 / c_1)$. -/
lemma safetyRadius_pos {c₁ : ℝ} (hc₁ : 0 < c₁) {k : ℕ} (hk : Real.exp (1 / c₁) ≤ (k : ℝ)) :
    1 ≤ safetyRadius c₁ k := by
  rw [safetyRadius_def, Nat.one_le_floor_iff]
  have hlog : 1 / c₁ ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp (1 / c₁)]
    exact Real.log_le_log (Real.exp_pos _) hk
  exact (div_le_iff₀' hc₁).mp hlog

/-- Monotonicity of $k \mapsto m(k)$ when $c_1 \ge 0$. -/
lemma safetyRadius_mono {c₁ : ℝ} (hc₁ : 0 ≤ c₁) : Monotone (safetyRadius c₁) := by
  intro a b hab
  rw [safetyRadius_def, safetyRadius_def]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ hc₁)
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) (by exact_mod_cast hab)

/-- Divergence $m(k) \to \infty$ as $k \to \infty$ for every $c_1 > 0$. -/
theorem tendsto_safetyRadius_atTop {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Tendsto (safetyRadius c₁) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⌈Real.exp ((b : ℝ) / c₁)⌉₊, fun k hk ↦ ?_⟩
  rw [safetyRadius_def]
  refine Nat.le_floor ?_
  have hk_real : Real.exp ((b : ℝ) / c₁) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hlog : (b : ℝ) / c₁ ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp ((b : ℝ) / c₁)]
    exact Real.log_le_log (Real.exp_pos _) hk_real
  exact (div_le_iff₀' hc₁).mp hlog

/-! ### $M/M/1$ excursion probability, harmonic scale, and good-episode constant $v^*$ -/

/-- Probability $f(\rho, h) = \rho^{h - 1} / \sum_{m = 0}^{h - 1} \rho^m$ that an $M/M/1$ queue of
traffic intensity $\rho$ reaches level $h \ge 1$ during a single busy period. -/
noncomputable def mm1ReachProb (ρ : ℝ) (h : ℕ) : ℝ :=
  ρ ^ (h - 1) / ∑ m ∈ Finset.range h, ρ ^ m

lemma mm1ReachProb_def (ρ : ℝ) (h : ℕ) :
    mm1ReachProb ρ h = ρ ^ (h - 1) / ∑ m ∈ Finset.range h, ρ ^ m := by rfl

/-- At height $h = 1$, the busy-period excursion probability equals $1$. -/
@[simp, grind =]
lemma mm1ReachProb_one (ρ : ℝ) : mm1ReachProb ρ 1 = 1 := by
  simp [mm1ReachProb_def]

private lemma mm1ReachProb_eq_inv_sum {ρ : ℝ} (hρ : 0 < ρ) {h : ℕ} (hh : 1 ≤ h) :
    mm1ReachProb ρ h = (∑ j ∈ Finset.range h, (ρ⁻¹) ^ j)⁻¹ := by
  have hprod : (∑ j ∈ Finset.range h, (ρ⁻¹) ^ j) * ρ ^ (h - 1) = ∑ m ∈ Finset.range h, ρ ^ m := by
    rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun m ↦ ρ ^ m) h]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < h := Finset.mem_range.mp hj
    conv_lhs => rw [show h - 1 = (h - 1 - j) + j by omega, pow_add, inv_pow]
    rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero j hρ.ne'), mul_one]
  rw [mm1ReachProb_def, ← hprod, mul_comm, ← div_div, div_self (pow_ne_zero (h - 1) hρ.ne'),
    one_div]

/-- Positivity of `mm1ReachProb ρ h` for $\rho > 0$ and $h \ge 1$. -/
lemma mm1ReachProb_pos {ρ : ℝ} (hρ : 0 < ρ) {h : ℕ} (hh : 1 ≤ h) : 0 < mm1ReachProb ρ h := by
  rw [mm1ReachProb_eq_inv_sum hρ hh, inv_pos]
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hh, by simp⟩

/-- The excursion probability `mm1ReachProb ρ h` is non-increasing in $h \ge 1$ for $\rho > 0$. -/
theorem mm1ReachProb_antitone {ρ : ℝ} (hρ : 0 < ρ) :
    AntitoneOn (mm1ReachProb ρ) (Ici 1) := by
  intro a ha b hb hab
  rw [mm1ReachProb_eq_inv_sum hρ ha, mm1ReachProb_eq_inv_sum hρ hb]
  refine inv_anti₀ ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    fun _ _ _ ↦ by positivity)
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr ha, by simp⟩

/-- Elementary lower bound $f(\rho, h) \ge \frac{1}{h} (\rho \wedge 1)^{h - 1}$ for $\rho > 0$ and
$h \ge 1$. -/
theorem mm1ReachProb_ge {ρ : ℝ} (hρ : 0 < ρ) {h : ℕ} (hh : 1 ≤ h) :
    (1 / (h : ℝ)) * (min ρ 1) ^ (h - 1) ≤ mm1ReachProb ρ h := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hsum_pos : 0 < ∑ m ∈ Finset.range h, ρ ^ m :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hh, by simp⟩
  rw [mm1ReachProb_def]
  rcases le_total ρ 1 with hle | hge
  · rw [min_eq_left hle, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_left (by positivity) hsum_pos ?_
    calc
      ∑ m ∈ Finset.range h, ρ ^ m ≤ ∑ _m ∈ Finset.range h, (1 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ pow_le_one₀ hρ.le hle
      _ = (h : ℝ) := by simp
  · rw [min_eq_right hge, one_pow, mul_one, div_le_div_iff₀ hh_pos hsum_pos, one_mul]
    calc
      ∑ m ∈ Finset.range h, ρ ^ m ≤ ∑ _m ∈ Finset.range h, ρ ^ (h - 1) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hm_lt : m < h := Finset.mem_range.mp hm
          exact pow_le_pow_right₀ hge (by omega : m ≤ h - 1)
      _ = ρ ^ (h - 1) * (h : ℝ) := by simp [mul_comm]

/-- Harmonic scale function $g(j) = \bigl(\sum_{m < j \wedge H} (\mu/\lambda)^m\bigr) /
\bigl(\sum_{m < H} (\mu/\lambda)^m\bigr)$ solving the birth-death hitting problem on
$\{0,\dots,H\}$. -/
noncomputable def mm1Scale (lam μ : ℝ) (H j : ℕ) : ℝ :=
  (∑ m ∈ Finset.range (min j H), (μ / lam) ^ m) / ∑ m ∈ Finset.range H, (μ / lam) ^ m

lemma mm1Scale_def (lam μ : ℝ) (H j : ℕ) :
    mm1Scale lam μ H j =
      (∑ m ∈ Finset.range (min j H), (μ / lam) ^ m) / ∑ m ∈ Finset.range H, (μ / lam) ^ m := by
  rfl

@[simp, grind =]
lemma mm1Scale_zero (lam μ : ℝ) (H : ℕ) : mm1Scale lam μ H 0 = 0 := by
  simp [mm1Scale_def]

/-- Above or at level $H \ge 1$, the harmonic scale function `mm1Scale lam μ H j` equals $1$. -/
lemma mm1Scale_of_ge {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {H j : ℕ} (hH : 1 ≤ H)
    (hj : H ≤ j) : mm1Scale lam μ H j = 1 := by
  have hpos : 0 < ∑ m ∈ Finset.range H, (μ / lam) ^ m :=
    Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hH, by simp⟩
  rw [mm1Scale_def, min_eq_right hj, div_self hpos.ne']

/-- Evaluation `mm1Scale lam μ H H = 1` at the upper boundary $H \ge 1$. -/
lemma mm1Scale_self {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {H : ℕ} (hH : 1 ≤ H) :
    mm1Scale lam μ H H = 1 :=
  mm1Scale_of_ge hlam hμ hH le_rfl

/-- At state $j = 1$, `mm1Scale lam μ H 1` equals the excursion probability
`mm1ReachProb (lam / μ) H`. -/
lemma mm1Scale_one_eq_mm1ReachProb {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {H : ℕ}
    (hH : 1 ≤ H) : mm1Scale lam μ H 1 = mm1ReachProb (lam / μ) H := by
  rw [mm1Scale_def, min_eq_left hH, mm1ReachProb_eq_inv_sum (div_pos hlam hμ) hH]
  simp [inv_div]

/-- Nonnegativity and unit upper bound $0 \le g(j) \le 1$ of `mm1Scale` for $\lambda, \mu > 0$. -/
lemma mm1Scale_bounds {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (H j : ℕ) :
    0 ≤ mm1Scale lam μ H j ∧ mm1Scale lam μ H j ≤ 1 := by
  rcases eq_or_ne H 0 with rfl | hH0
  · simp [mm1Scale_def]
  · have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hH0
    have hden : 0 < ∑ m ∈ Finset.range H, (μ / lam) ^ m :=
      Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hH, by simp⟩
    have hnum_nonneg : 0 ≤ ∑ m ∈ Finset.range (min j H), (μ / lam) ^ m :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hle : ∑ m ∈ Finset.range (min j H), (μ / lam) ^ m ≤ ∑ m ∈ Finset.range H, (μ / lam) ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right j H))
        fun _ _ _ ↦ by positivity
    rw [mm1Scale_def]
    exact ⟨div_nonneg hnum_nonneg hden.le, (div_le_one hden).mpr hle⟩

/-- Three-term harmonic identity for $M/M/1$ excursion probabilities on $1 \le j < H$:
$\frac{\lambda}{\lambda + \mu} g(j + 1) + \frac{\mu}{\lambda + \mu} g(j - 1) = g(j)$. -/
theorem mm1Scale_harmonic {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) {H j : ℕ}
    (hj1 : 1 ≤ j) (hjH : j < H) :
    (lam / (lam + μ)) * mm1Scale lam μ H (j + 1) +
      (μ / (lam + μ)) * mm1Scale lam μ H (j - 1) = mm1Scale lam μ H j := by
  have hsum : 0 < lam + μ := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  simp only [mm1Scale_def, min_eq_left (Nat.succ_le_of_lt hjH), min_eq_left (by omega : m ≤ H),
    min_eq_left hjH.le, Nat.add_sub_cancel]
  set S : ℝ := ∑ i ∈ Finset.range m, (μ / lam) ^ i
  have hm1 : ∑ i ∈ Finset.range (m + 1), (μ / lam) ^ i = S + (μ / lam) ^ m :=
    Finset.sum_range_succ _ m
  have hm2 : ∑ i ∈ Finset.range (m + 1 + 1), (μ / lam) ^ i =
      S + (μ / lam) ^ m + (μ / lam) ^ (m + 1) := by
    rw [Finset.sum_range_succ, hm1]
  rw [hm2, hm1]
  set D : ℝ := ∑ i ∈ Finset.range H, (μ / lam) ^ i
  rw [pow_succ]
  field_simp [hlam.ne', hsum.ne']
  ring

/-- Uniform good-episode probability lower-bound constant $v^* \in (0, 1)$. -/
noncomputable def vStar (lam μ₁ μ₂ : ℝ) : ℝ :=
  min ((lam / (lam + μ₁)) * (rStar μ₁ μ₂ / (rStar μ₁ μ₂ + 2)) *
      (min (lam / μ₁) 1) ^ (2 / rStar μ₁ μ₂))
    ((lam / (lam + μ₂)) * (2 / (3 * rStar μ₁ μ₂ + 2)) *
      (min (lam / μ₂) 1) ^ (3 * rStar μ₁ μ₂ / 2))

lemma vStar_def (lam μ₁ μ₂ : ℝ) :
    vStar lam μ₁ μ₂ =
      min ((lam / (lam + μ₁)) * (rStar μ₁ μ₂ / (rStar μ₁ μ₂ + 2)) *
          (min (lam / μ₁) 1) ^ (2 / rStar μ₁ μ₂))
        ((lam / (lam + μ₂)) * (2 / (3 * rStar μ₁ μ₂ + 2)) *
          (min (lam / μ₂) 1) ^ (3 * rStar μ₁ μ₂ / 2)) := by rfl

/-- Strict positivity $v^* > 0$ for $\lambda, \mu_1, \mu_2 > 0$. -/
lemma vStar_pos {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 < vStar lam μ₁ μ₂ := by
  have hr : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
  have hm1 : 0 < min (lam / μ₁) 1 := lt_min (div_pos hlam hμ₁) zero_lt_one
  have hm2 : 0 < min (lam / μ₂) 1 := lt_min (div_pos hlam hμ₂) zero_lt_one
  rw [vStar_def, lt_min_iff]
  exact ⟨mul_pos (mul_pos (div_pos hlam (by linarith)) (div_pos hr (by linarith)))
      (Real.rpow_pos_of_pos hm1 _),
    mul_pos (mul_pos (div_pos hlam (by linarith)) (div_pos zero_lt_two (by linarith)))
      (Real.rpow_pos_of_pos hm2 _)⟩

/-- Strict upper bound $v^* < 2 / 5$ for $\lambda, \mu_1, \mu_2 > 0$. -/
lemma vStar_lt_two_fifths {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    vStar lam μ₁ μ₂ < 2 / 5 := by
  have hr : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
  rw [vStar_def]
  rcases le_or_gt (rStar μ₁ μ₂) 1 with hle | hgt
  · refine (min_le_left _ _).trans_lt ?_
    have h1 : lam / (lam + μ₁) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h2 : rStar μ₁ μ₂ / (rStar μ₁ μ₂ + 2) < 2 / 5 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have h3 : (min (lam / μ₁) 1) ^ (2 / rStar μ₁ μ₂) ≤ 1 :=
      Real.rpow_le_one (le_min (by positivity) zero_le_one) (min_le_right _ _) (by positivity)
    have hprod : (lam / (lam + μ₁)) * (rStar μ₁ μ₂ / (rStar μ₁ μ₂ + 2)) < 2 / 5 :=
      (mul_le_of_le_one_left (by positivity) h1).trans_lt h2
    exact (mul_le_of_le_one_right (by positivity) h3).trans_lt hprod
  · refine (min_le_right _ _).trans_lt ?_
    have h1 : lam / (lam + μ₂) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h2 : 2 / (3 * rStar μ₁ μ₂ + 2) < 2 / 5 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have h3 : (min (lam / μ₂) 1) ^ (3 * rStar μ₁ μ₂ / 2) ≤ 1 :=
      Real.rpow_le_one (le_min (by positivity) zero_le_one) (min_le_right _ _) (by positivity)
    have hprod : (lam / (lam + μ₂)) * (2 / (3 * rStar μ₁ μ₂ + 2)) < 2 / 5 :=
      (mul_le_of_le_one_left (by positivity) h1).trans_lt h2
    exact (mul_le_of_le_one_right (by positivity) h3).trans_lt hprod

/-- Strict upper bound $v^* < 1$ for $\lambda, \mu_1, \mu_2 > 0$. -/
lemma vStar_lt_one {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    vStar lam μ₁ μ₂ < 1 :=
  (vStar_lt_two_fifths hlam hμ₁ hμ₂).trans (by norm_num)

/-- Lower bound $\frac{\lambda}{\lambda + \mu_2} f_2(\lceil \bar{r} \rceil) \ge v^*$ on the branch
$\bar{r} > 1$ when $|\bar{r} - r^*| < r^* / 2$. -/
lemma vStar_le_excursion_gt_one {lam μ₁ μ₂ rBar : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hrBar1 : 1 < rBar) (hclose : |rBar - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2) :
    vStar lam μ₁ μ₂ ≤ (lam / (lam + μ₂)) * mm1ReachProb (lam / μ₂) ⌈rBar⌉₊ := by
  have hr : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
  have hrBar_ub : rBar < 3 * rStar μ₁ μ₂ / 2 := by linarith [(abs_lt.mp hclose).2]
  have hceil_pos : 1 ≤ ⌈rBar⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hceil_lt : (⌈rBar⌉₊ : ℝ) < rBar + 1 := Nat.ceil_lt_add_one (by linarith)
  have hinv : 2 / (3 * rStar μ₁ μ₂ + 2) ≤ 1 / (⌈rBar⌉₊ : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast hceil_pos)]
    linarith
  have hpow : (min (lam / μ₂) 1) ^ (3 * rStar μ₁ μ₂ / 2) ≤
      (min (lam / μ₂) 1) ^ (⌈rBar⌉₊ - 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge (lt_min (div_pos hlam hμ₂) zero_lt_one)
      (min_le_right _ _) ?_
    have hsub : ((⌈rBar⌉₊ - 1 : ℕ) : ℝ) = (⌈rBar⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith
  refine (min_le_right _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul hinv hpow (by positivity) (by positivity)).trans
    (mm1ReachProb_ge (div_pos hlam hμ₂) hceil_pos)

/-- Lower bound $\frac{\lambda}{\lambda + \mu_1} f_1(\lceil 1 / \bar{r} \rceil) \ge v^*$ when
$|\bar{r} - r^*| < r^* / 2$ (used on the branch $\bar{r} \le 1$). -/
lemma vStar_le_excursion_le_one {lam μ₁ μ₂ rBar : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hclose : |rBar - rStar μ₁ μ₂| < rStar μ₁ μ₂ / 2) :
    vStar lam μ₁ μ₂ ≤ (lam / (lam + μ₁)) * mm1ReachProb (lam / μ₁) ⌈1 / rBar⌉₊ := by
  have hr : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
  have hrBar_lb : rStar μ₁ μ₂ / 2 < rBar := by linarith [(abs_lt.mp hclose).1]
  have hrBar_pos : 0 < rBar := by linarith
  have hinv_ub : 1 / rBar < 2 / rStar μ₁ μ₂ := by
    rw [div_lt_div_iff₀ hrBar_pos hr]
    linarith
  have hceil_pos : 1 ≤ ⌈1 / rBar⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (one_div_pos.mpr hrBar_pos)).ne'
  have hceil_lt : (⌈1 / rBar⌉₊ : ℝ) < 1 / rBar + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : rStar μ₁ μ₂ / (rStar μ₁ μ₂ + 2) ≤ 1 / (⌈1 / rBar⌉₊ : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by exact_mod_cast hceil_pos), mul_comm, one_mul]
    have hlt' : (⌈1 / rBar⌉₊ : ℝ) < (rStar μ₁ μ₂ + 2) / rStar μ₁ μ₂ := by
      have heq : 2 / rStar μ₁ μ₂ + 1 = (rStar μ₁ μ₂ + 2) / rStar μ₁ μ₂ := by
        field_simp [hr.ne']
        ring
      linarith
    exact ((lt_div_iff₀ hr).mp hlt').le
  have hpow : (min (lam / μ₁) 1) ^ (2 / rStar μ₁ μ₂) ≤
      (min (lam / μ₁) 1) ^ (⌈1 / rBar⌉₊ - 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge (lt_min (div_pos hlam hμ₁) zero_lt_one)
      (min_le_right _ _) ?_
    have hsub : ((⌈1 / rBar⌉₊ - 1 : ℕ) : ℝ) = (⌈1 / rBar⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    linarith
  refine (min_le_left _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul hinv hpow (by positivity) (by positivity)).trans
    (mm1ReachProb_ge (div_pos hlam hμ₁) hceil_pos)

/-- Whenever $k \ge 1$ satisfies $4\alpha(k) / v^* + 1 \le k$, one necessarily has $k \ge 9$. -/
theorem nine_le_of_alphaThresh_le {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 4 * (alphaThresh k : ℝ) / vStar lam μ₁ μ₂ + 1 ≤ (k : ℝ)) : 9 ≤ k := by
  have hv_pos : 0 < vStar lam μ₁ μ₂ := vStar_pos hlam hμ₁ hμ₂
  have hv_lt : vStar lam μ₁ μ₂ < 2 / 5 := vStar_lt_two_fifths hlam hμ₁ hμ₂
  have hα : (1 : ℝ) ≤ (alphaThresh k : ℝ) := by exact_mod_cast alphaThresh_pos hk1
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hmul : 4 * (alphaThresh k : ℝ) ≤ ((k : ℝ) - 1) * vStar lam μ₁ μ₂ :=
    (div_le_iff₀ hv_pos).mp (by linarith)
  have hk11 : (11 : ℝ) ≤ (k : ℝ) := by nlinarith
  have hk9 : (9 : ℝ) ≤ (k : ℝ) := by linarith
  exact_mod_cast hk9

/-- Global quartic bound $3x - x^4 / 512 < 17$ for all $x \in \mathbb{R}$. -/
theorem three_mul_sub_pow_four_div_512_lt_17 (x : ℝ) : 3 * x - x ^ 4 / 512 < 17 := by
  nlinarith [sq_nonneg (x ^ 2 - 44), sq_nonneg (11 * x - 96)]

/-! ### Tail bound for sums of non-independent Bernoulli variables -/

private lemma mul_pow_le_succ_mul_pow_sub {a : ℝ} (ha : 0 ≤ a) (p : ℕ) :
    (p : ℝ) * a ^ p ≤ (a + 1) * ((a + 1) ^ p - a ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hpow : a ^ (p + 1) ≤ (a + 1) ^ (p + 1) := pow_le_pow_left₀ ha (by linarith) (p + 1)
    have hmul : a * ((p : ℝ) * a ^ p) ≤ a * ((a + 1) * ((a + 1) ^ p - a ^ p)) :=
      mul_le_mul_of_nonneg_left ih ha
    push_cast
    nlinarith [show a * ((a + 1) * ((a + 1) ^ p - a ^ p)) + (a + 1) ^ (p + 1) =
      (a + 1) * ((a + 1) ^ (p + 1) - a ^ (p + 1)) by ring,
      show a * ((p : ℝ) * a ^ p) + a ^ (p + 1) = ((p : ℝ) + 1) * a ^ (p + 1) by ring]

private lemma sum_Icc_rpow_neg_le {d ℓ k : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) :
    ∑ m ∈ Finset.Icc (ℓ + 1) k, (m : ℝ) ^ (-(d : ℝ)) ≤
      1 / (((d : ℝ) - 1) * (ℓ : ℝ) ^ (d - 1)) := by
  set p : ℕ := d - 1
  have hp1 : 1 ≤ p := by omega
  have hd_eq : d = p + 1 := by omega
  have hp_real : (p : ℝ) = (d : ℝ) - 1 := by
    rw [hd_eq]
    push_cast
    ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  rcases lt_or_ge k (ℓ + 1) with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [← hp_real]
    positivity
  · suffices htele : ∑ m ∈ Finset.Icc (ℓ + 1) k, (m : ℝ) ^ (-(d : ℝ)) ≤
        (1 / (p : ℝ)) * (1 / (ℓ : ℝ) ^ p - 1 / (k : ℝ) ^ p) by
      refine htele.trans ?_
      rw [← hp_real]
      have hk_nonneg : 0 ≤ (1 / (p : ℝ)) * (1 / (k : ℝ) ^ p) := by positivity
      have hrhs : (1 / (p : ℝ)) * (1 / (ℓ : ℝ) ^ p - 1 / (k : ℝ) ^ p) =
          1 / ((p : ℝ) * (ℓ : ℝ) ^ p) - (1 / (p : ℝ)) * (1 / (k : ℝ) ^ p) := by ring
      linarith
    refine Nat.le_induction ?_ ?_ k (by omega : ℓ ≤ k)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self, mul_zero]
    · intro n hn ih
      rw [Finset.sum_Icc_succ_top (by omega : ℓ + 1 ≤ n + 1)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hℓ.trans hn)
      have hstep : ((n + 1 : ℕ) : ℝ) ^ (-(d : ℝ)) ≤
          (1 / (p : ℝ)) * (1 / (n : ℝ) ^ p - 1 / ((n + 1 : ℕ) : ℝ) ^ p) := by
        set a : ℝ := (n : ℝ)
        have ha_pos : 0 < a := hn_pos
        have hcast : ((n + 1 : ℕ) : ℝ) = a + 1 := by simp [a]
        have hd_cast : (d : ℝ) = ((p + 1 : ℕ) : ℝ) := by rw [hd_eq]
        rw [hcast, hd_cast, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hstep_mul := mul_pow_le_succ_mul_pow_sub ha_pos.le p
        have hden : 0 < (p : ℝ) * a ^ p * (a + 1) ^ (p + 1) := by positivity
        have hlhs_eq : ((p : ℝ) * a ^ p) / ((p : ℝ) * a ^ p * (a + 1) ^ (p + 1)) =
            ((a + 1) ^ (p + 1))⁻¹ := by
          rw [← div_div, div_self (by positivity), one_div]
        have hrhs_eq : (1 / (p : ℝ)) * (1 / a ^ p - 1 / (a + 1) ^ p) =
            ((a + 1) * ((a + 1) ^ p - a ^ p)) / ((p : ℝ) * a ^ p * (a + 1) ^ (p + 1)) := by
          field_simp [hp_pos.ne', ha_pos.ne', (by positivity : 0 < a + 1).ne']
          ring
        rw [← hlhs_eq, hrhs_eq]
        exact div_le_div_of_nonneg_right hstep_mul hden.le
      linarith

/-- Concentration bound for the sum of $k \ge 8$ (not necessarily independent) $\{0, 1\}$-valued
random variables $I_1, \dots, I_k$ satisfying $\mathbb{P}(I_m = 1) \ge 1 - c m^{-d}$ ($d \ge 2$). -/
theorem lem_copulas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℝ} (hc : 0 < c) {d k : ℕ} (hd : 2 ≤ d) (hk : 8 ≤ k) {I : ℕ → Ω → ℝ}
    (hIm : ∀ m ∈ Finset.Icc 1 k, Measurable (I m))
    (hI01 : ∀ m ∈ Finset.Icc 1 k, ∀ ω, I m ω = 0 ∨ I m ω = 1)
    (hprob : ∀ m ∈ Finset.Icc 1 k, 1 - c * (m : ℝ) ^ (-(d : ℝ)) ≤ P.real {ω | I m ω = 1}) :
    P.real {ω | ∑ m ∈ Finset.Icc 1 k, I m ω < (k : ℝ) / 2} ≤
      (2 : ℝ) ^ (3 * d - 1) * c / (((d : ℝ) - 1) * (k : ℝ) ^ d) := by
  let Ibar : ℕ → Ω → ℝ := fun m ω ↦ 1 - I m ω
  let ℓ : ℕ := k / 4
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓk : ℓ ≤ k := Nat.div_le_self k 4
  have hIbar_nonneg : ∀ m ∈ Finset.Icc 1 k, ∀ ω, 0 ≤ Ibar m ω := fun m hm ω ↦ by
    rcases hI01 m hm ω with h0 | h1
    · simp [Ibar, h0]
    · simp [Ibar, h1]
  have hIbar_le_one : ∀ m ∈ Finset.Icc 1 k, ∀ ω, Ibar m ω ≤ 1 := fun m hm ω ↦ by
    rcases hI01 m hm ω with h0 | h1
    · simp [Ibar, h0]
    · simp [Ibar, h1]
  have hIbar_int : ∀ m ∈ Finset.Icc 1 k, Integrable (Ibar m) P := fun m hm ↦ by
    refine Integrable.of_bound (measurable_const.sub (hIm m hm)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hIbar_nonneg m hm ω)]
    exact hIbar_le_one m hm ω
  have hIbar_exp : ∀ m ∈ Finset.Icc 1 k, ∫ ω, Ibar m ω ∂P ≤ c * (m : ℝ) ^ (-(d : ℝ)) := by
    intro m hm
    have hind : Ibar m = ({ω | I m ω = 1}ᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      rcases hI01 m hm ω with h0 | h1
      · simp [Ibar, h0]
      · simp [Ibar, h1]
    have hmeas1 : MeasurableSet {ω | I m ω = 1} := hIm m hm (measurableSet_singleton 1)
    rw [hind, integral_indicator_const 1 hmeas1.compl, smul_eq_mul, mul_one,
      probReal_compl_eq_one_sub hmeas1]
    linarith [hprob m hm]
  let S : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.Icc (ℓ + 1) k, Ibar m ω
  have hsub_tail : ∀ m ∈ Finset.Icc (ℓ + 1) k, m ∈ Finset.Icc 1 k := fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  have hsub_event : {ω | ∑ m ∈ Finset.Icc 1 k, I m ω < (k : ℝ) / 2} ⊆
      {ω | (k : ℝ) / 4 ≤ S ω} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have htot : ∑ m ∈ Finset.Icc 1 k, I m ω + ∑ m ∈ Finset.Icc 1 k, Ibar m ω = (k : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hcard : (Finset.Icc 1 k).card = k := by simp
      simp [Ibar, hcard]
    have hsplit : Finset.Icc 1 k = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) k := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) k) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2
      omega
    have hhead : ∑ m ∈ Finset.Icc 1 ℓ, Ibar m ω ≤ (k : ℝ) / 4 := by
      have h1 : ∑ m ∈ Finset.Icc 1 ℓ, Ibar m ω ≤ ∑ _m ∈ Finset.Icc 1 ℓ, (1 : ℝ) :=
        Finset.sum_le_sum fun m hm ↦ hIbar_le_one m
          (by simp only [Finset.mem_Icc] at hm ⊢; omega) ω
      have hcard : (Finset.Icc 1 ℓ).card = ℓ := by simp
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h1
      have h4 : 4 * ℓ ≤ k := Nat.mul_div_le k 4
      have h4' : (4 : ℝ) * (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h4
      linarith
    have hsplit_Ibar : ∑ m ∈ Finset.Icc 1 k, Ibar m ω =
        ∑ m ∈ Finset.Icc 1 ℓ, Ibar m ω + S ω := by
      dsimp [S]
      rw [hsplit, Finset.sum_union hdisj]
    linarith
  have hS_int : Integrable S P :=
    integrable_finsetSum _ fun m hm ↦ hIbar_int m (hsub_tail m hm)
  have hS_nonneg : 0 ≤ᵐ[P] S := Filter.Eventually.of_forall fun ω ↦
    Finset.sum_nonneg fun m hm ↦ hIbar_nonneg m (hsub_tail m hm) ω
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hS_nonneg hS_int ((k : ℝ) / 4)
  have hint_S : ∫ ω, S ω ∂P ≤ c / (((d : ℝ) - 1) * (ℓ : ℝ) ^ (d - 1)) := by
    rw [integral_finsetSum _ fun m hm ↦ hIbar_int m (hsub_tail m hm)]
    calc
      ∑ m ∈ Finset.Icc (ℓ + 1) k, ∫ ω, Ibar m ω ∂P
          ≤ ∑ m ∈ Finset.Icc (ℓ + 1) k, c * (m : ℝ) ^ (-(d : ℝ)) :=
        Finset.sum_le_sum fun m hm ↦ hIbar_exp m (hsub_tail m hm)
      _ = c * ∑ m ∈ Finset.Icc (ℓ + 1) k, (m : ℝ) ^ (-(d : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ c * (1 / (((d : ℝ) - 1) * (ℓ : ℝ) ^ (d - 1))) :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hd hℓ1) hc.le
      _ = c / (((d : ℝ) - 1) * (ℓ : ℝ) ^ (d - 1)) := mul_one_div _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hℓ_ge : (k : ℝ) / 8 ≤ (ℓ : ℝ) := by
    have h8 : k ≤ 8 * ℓ := by omega
    have h8' : (k : ℝ) ≤ 8 * (ℓ : ℝ) := by exact_mod_cast h8
    linarith
  have hpow_ℓ : ((k : ℝ) / 8) ^ (d - 1) ≤ (ℓ : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) hℓ_ge (d - 1)
  have htail_bnd : c / (((d : ℝ) - 1) * (ℓ : ℝ) ^ (d - 1)) ≤
      (2 : ℝ) ^ (3 * (d - 1)) * c / (((d : ℝ) - 1) * (k : ℝ) ^ (d - 1)) := by
    have h1 : c / (((d : ℝ) - 1) * (ℓ : ℝ) ^ (d - 1)) ≤
        c / (((d : ℝ) - 1) * ((k : ℝ) / 8) ^ (d - 1)) :=
      div_le_div_of_nonneg_left hc.le (by positivity)
        (mul_le_mul_of_nonneg_left hpow_ℓ hd1_pos.le)
    refine h1.trans_eq ?_
    rw [div_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    field_simp [hd1_pos.ne', hk_pos.ne']
  have hprob_mono : P.real {ω | ∑ m ∈ Finset.Icc 1 k, I m ω < (k : ℝ) / 2} ≤
      P.real {ω | (k : ℝ) / 4 ≤ S ω} :=
    measureReal_mono hsub_event
  have hfinal_alg : (4 / (k : ℝ)) *
      ((2 : ℝ) ^ (3 * (d - 1)) * c / (((d : ℝ) - 1) * (k : ℝ) ^ (d - 1))) =
      (2 : ℝ) ^ (3 * d - 1) * c / (((d : ℝ) - 1) * (k : ℝ) ^ d) := by
    have hexp_2 : (4 : ℝ) * (2 : ℝ) ^ (3 * (d - 1)) = (2 : ℝ) ^ (3 * d - 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
      congr 1
      omega
    have hexp_k : (k : ℝ) * (k : ℝ) ^ (d - 1) = (k : ℝ) ^ d := by
      conv_rhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    field_simp [hd1_pos.ne', hk_pos.ne']
    rw [hexp_2, hexp_k]
    ring
  have hdiv : P.real {ω | (k : ℝ) / 4 ≤ S ω} ≤ (4 / (k : ℝ)) * (∫ ω, S ω ∂P) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hk_pos]
    linarith
  exact hprob_mono.trans <| hdiv.trans <|
    (mul_le_mul_of_nonneg_left (hint_S.trans htail_bnd) (by positivity)).trans_eq hfinal_alg

/-! ### Ville's supermartingale maximal inequality and exponential ratio algebra -/

/-- Ville's maximal inequality for nonnegative discrete-time supermartingales: for every $c > 0$,
$\mathbb{P}(\exists n \in \mathbb{N},\, V_n \ge c) \le \mathbb{E}[V_0] / c$. -/
theorem ville_supermartingale_exists_ge {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {V : ℕ → Ω → ℝ}
    (hV : Supermartingale V ℱ P) (hnonneg : ∀ n ω, 0 ≤ V n ω) {c : ℝ} (hc : 0 < c) :
    P.real {ω | ∃ n : ℕ, c ≤ V n ω} ≤ (∫ ω, V 0 ω ∂P) / c :=
  hV.measureReal_exists_ge_le_div (fun n ↦ Filter.Eventually.of_forall (hnonneg n)) hc

/-- Nonnegativity $\ln(1 + \delta) - \delta / (1 + \delta) \ge 0$ for all $\delta \ge 0$. -/
lemma log_one_add_sub_div_nonneg {δ : ℝ} (h0 : 0 ≤ δ) :
    0 ≤ Real.log (1 + δ) - δ / (1 + δ) := by
  have h1 : 0 < 1 + δ := by linarith
  have hlog : 1 - (1 + δ)⁻¹ ≤ Real.log (1 + δ) := Real.one_sub_inv_le_log_of_pos h1
  have hrew : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp [h1.ne']; ring
  linarith

/-- Quadratic lower bound $\ln(1 + \delta) - \delta / (1 + \delta) \ge \delta^2 / 8$ for
$\delta \in [0, 1]$. -/
theorem log_one_add_sub_div_ge {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    δ ^ 2 / 8 ≤ Real.log (1 + δ) - δ / (1 + δ) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x / (1 + x) - x ^ 2 / 8
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (x * (4 - (1 + x) ^ 2) / (4 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t / (1 + t))
        ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
      (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) hx1
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 8) (2 * x / 8) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 8)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    field_simp [hx1]
    ring
  have hcont : ContinuousOn g (Icc 0 1) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
    refine div_nonneg (mul_nonneg hx.1.le ?_) (by positivity)
    nlinarith [hx.1, hx.2]
  have h0_val : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  rw [h0_val] at hle
  dsimp [g] at hle
  linarith

/-- Quadratic lower bound $\delta / (1 - \delta) + \ln(1 - \delta) \ge \delta^2 / 8$ for
$\delta \in [0, 1)$. -/
theorem div_one_sub_add_log_ge {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    δ ^ 2 / 8 ≤ δ / (1 - δ) + Real.log (1 - δ) := by
  let g : ℝ → ℝ := fun x ↦ x / (1 - x) + Real.log (1 - x) - x ^ 2 / 8
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivAt g (x * (4 - (1 - x) ^ 2) / (4 * (1 - x) ^ 2)) x := by
    intro x hx
    have hx1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun t : ℝ ↦ t / (1 - t))
        ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
      (hasDerivAt_id x).div hd_sub hx1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hx1).comp x hd_sub
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 8) (2 * x / 8) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 8)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    field_simp [hx1]
    ring
  have hcont : ContinuousOn g (Ico 0 1) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
    refine div_nonneg (mul_nonneg hx.1.le ?_) (by positivity)
    nlinarith [hx.1, hx.2]
  have h0_val : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨h0, h1⟩ h0
  rw [h0_val] at hle
  dsimp [g] at hle
  linarith

/-- Event-inclusion implication: if $0 < \varepsilon < 2 r^*$ and
$|\hat{\mu}_2 / \hat{\mu}_1 - r^*| \ge \varepsilon$, then at least one relative rate error
$|\hat{\mu}_i / \mu_i - 1|$ is at least $\varepsilon / (4 r^*)$. -/
theorem abs_div_sub_rStar_ge_imp {μ₁ μ₂ μHat₁ μHat₂ ε : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hε0 : 0 < ε) (hε : ε < 2 * rStar μ₁ μ₂) (hdiff : ε ≤ |μHat₂ / μHat₁ - rStar μ₁ μ₂|) :
    ε / (4 * rStar μ₁ μ₂) ≤ |μHat₁ / μ₁ - 1| ∨ ε / (4 * rStar μ₁ μ₂) ≤ |μHat₂ / μ₂ - 1| := by
  by_contra! h
  rcases h with ⟨h1, h2⟩
  set r : ℝ := rStar μ₁ μ₂
  have hr : 0 < r := rStar_pos hμ₁ hμ₂
  set δ : ℝ := ε / (4 * r)
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ < 1 / 2 := by
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set u₁ : ℝ := μHat₁ / μ₁
  set u₂ : ℝ := μHat₂ / μ₂
  have hu₁_lb : 1 / 2 < u₁ := by linarith [(abs_lt.mp h1).1]
  have hu₁_pos : 0 < u₁ := by linarith
  have hμHat₁_ne : μHat₁ ≠ 0 := fun h0 ↦ by
    simp [u₁, h0] at hu₁_pos
  have hrat : μHat₂ / μHat₁ - r = r * (u₂ - u₁) / u₁ := by
    have hr_def : r = μ₂ / μ₁ := rStar_apply μ₁ μ₂
    dsimp [u₁, u₂]
    rw [hr_def]
    field_simp [hμ₁.ne', hμ₂.ne', hμHat₁_ne]
  have hdiff_u : |u₂ - u₁| < 2 * δ := by
    calc
      |u₂ - u₁| = |(u₂ - 1) - (u₁ - 1)| := by ring_nf
      _ ≤ |u₂ - 1| + |u₁ - 1| := abs_sub _ _
      _ < δ + δ := add_lt_add h2 h1
      _ = 2 * δ := by ring
  have habs : |μHat₂ / μHat₁ - r| < ε := by
    rw [hrat, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hu₁_pos, div_lt_iff₀ hu₁_pos]
    have hmul1 : r * |u₂ - u₁| < r * (2 * δ) := mul_lt_mul_of_pos_left hdiff_u hr
    have hmul2 : r * (2 * δ) = ε / 2 := by
      dsimp [δ]
      field_simp [hr.ne']
      ring
    nlinarith
  linarith

/-! ### Integer median of the Poisson distribution -/

private noncomputable def psiPlus (x : ℝ) : ℝ := x - Real.log (1 + x)

private noncomputable def psiMinus (y : ℝ) : ℝ := -y - Real.log (1 - y)

private lemma hasDerivAt_psiPlus {x : ℝ} (hx : -1 < x) :
    HasDerivAt psiPlus (x / (1 + x)) x := by
  have hx1 : (1 : ℝ) + x ≠ 0 := by linarith
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
    (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)
  refine ((hasDerivAt_id x).sub hlog).congr_deriv ?_
  field_simp [hx1]
  ring

private lemma hasDerivAt_psiMinus {y : ℝ} (hy : y < 1) :
    HasDerivAt psiMinus (y / (1 - y)) y := by
  have hy1 : (1 : ℝ) - y ≠ 0 := by linarith
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
    ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - y)⁻¹ * (-1)) y :=
    (Real.hasDerivAt_log hy1).comp y hsub
  refine ((hasDerivAt_id y).neg.sub hlog).congr_deriv ?_
  field_simp [hy1]
  ring

private lemma strictMonoOn_psiPlus : StrictMonoOn psiPlus (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x hx ↦
      (hasDerivAt_psiPlus (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_psiPlus (by linarith [Set.mem_Ioi.mp hx])).deriv]
  exact div_pos hx (by linarith [Set.mem_Ioi.mp hx])

private lemma strictMonoOn_psiMinus : StrictMonoOn psiMinus (Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) (fun y hy ↦
      (hasDerivAt_psiMinus hy.2).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ico] at hy
  rw [(hasDerivAt_psiMinus hy.2).deriv]
  exact div_pos hy.1 (by linarith [hy.2])

private lemma psiPlus_lt_psiMinus {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    psiPlus t < psiMinus t := by
  let d : ℝ → ℝ := fun u ↦ psiMinus u - psiPlus u
  have hd_deriv : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt d (2 * u ^ 2 / ((1 - u) * (1 + u))) u := by
    intro u hu
    refine ((hasDerivAt_psiMinus hu.2).sub (hasDerivAt_psiPlus (by linarith [hu.1]))).congr_deriv ?_
    have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    have h2 : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    field_simp [h1, h2]
    ring
  have hstrict : StrictMonoOn d (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun u hu ↦ (hd_deriv u hu).continuousAt.continuousWithinAt) ?_
    intro u hu
    rw [interior_Ico] at hu
    rw [(hd_deriv u ⟨hu.1.le, hu.2⟩).deriv]
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hu2 : 0 < 1 + u := by linarith [hu.1]
    exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos hu.1)) (mul_pos hu1 hu2)
  have hd0 : d 0 = 0 := by simp [d, psiPlus, psiMinus]
  have hlt := hstrict ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0
  rw [hd0] at hlt
  dsimp [d] at hlt
  linarith

private lemma image_psiMinus_Ico : psiMinus '' Ico 0 1 = Ici 0 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    have h0 : psiMinus 0 = 0 := by simp [psiMinus]
    have hle := strictMonoOn_psiMinus.monotoneOn ⟨le_rfl, zero_lt_one⟩ ⟨hy0, hy1⟩ hy0
    rwa [h0] at hle
  · intro hu
    let b : ℝ := 1 - Real.exp (-(u + 1))
    have hexp_pos : 0 < Real.exp (-(u + 1)) := Real.exp_pos _
    have hexp_lt : Real.exp (-(u + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hb1 : b < 1 := by dsimp [b]; linarith
    have hpsi_b : u ≤ psiMinus b := by
      have h1mb : 1 - b = Real.exp (-(u + 1)) := by dsimp [b]; ring
      rw [psiMinus, h1mb, Real.log_exp]
      dsimp [b]
      linarith
    have hcont : ContinuousOn psiMinus (Icc 0 b) := fun y hy ↦
      (hasDerivAt_psiMinus (hy.2.trans_lt hb1)).continuousAt.continuousWithinAt
    have h0 : psiMinus 0 ≤ u := by simp [psiMinus, hu]
    obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc hb0 hcont ⟨h0, hpsi_b⟩
    exact ⟨y, ⟨hy.1, hy.2.trans_lt hb1⟩, hy_eq⟩

private noncomputable def psiMinusOrderIso : Ico (0 : ℝ) 1 ≃o Ici (0 : ℝ) :=
  (strictMonoOn_psiMinus.orderIso psiMinus (Ico 0 1)).trans
    (Set.orderIsoOfEq _ _ image_psiMinus_Ico)

private noncomputable def psiMinusInv (u : ℝ) : ℝ :=
  if hu : 0 ≤ u then (psiMinusOrderIso.symm ⟨u, hu⟩ : ℝ) else 0

private lemma psiMinusOrderIso_apply (y : Ico (0 : ℝ) 1) :
    (psiMinusOrderIso y : ℝ) = psiMinus y := rfl

private lemma psiMinus_psiMinusInv {u : ℝ} (hu : 0 ≤ u) :
    psiMinus (psiMinusInv u) = u := by
  simp only [psiMinusInv, hu, ↓reduceDIte]
  exact congrArg Subtype.val (psiMinusOrderIso.apply_symm_apply ⟨u, hu⟩)

private lemma psiMinusInv_mem_Ico {u : ℝ} (hu : 0 ≤ u) :
    psiMinusInv u ∈ Ico (0 : ℝ) 1 := by
  simp only [psiMinusInv, hu, ↓reduceDIte]
  exact (psiMinusOrderIso.symm ⟨u, hu⟩).2

private lemma psiMinusInv_zero : psiMinusInv 0 = 0 := by
  have hmem := psiMinusInv_mem_Ico le_rfl
  have heq : psiMinus (psiMinusInv 0) = psiMinus 0 := by
    rw [psiMinus_psiMinusInv le_rfl]
    simp [psiMinus]
  exact strictMonoOn_psiMinus.injOn hmem ⟨le_rfl, zero_lt_one⟩ heq

private lemma psiMinusInv_pos {u : ℝ} (hu : 0 < u) : 0 < psiMinusInv u := by
  have hmem := psiMinusInv_mem_Ico hu.le
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · exfalso
    have heq := psiMinus_psiMinusInv hu.le
    rw [← h0] at heq
    simp [psiMinus] at heq
    linarith
  · exact hpos

private lemma continuousOn_psiMinusInv : ContinuousOn psiMinusInv (Ici 0) := by
  have hcont : Continuous (fun x : Ici (0 : ℝ) ↦ (psiMinusOrderIso.symm x : ℝ)) :=
    continuous_subtype_val.comp psiMinusOrderIso.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont.congr fun ⟨u, hu⟩ ↦ ?_
  have hu0 : 0 ≤ u := Set.mem_Ici.mp hu
  simp [psiMinusInv, hu0]

private lemma hasDerivAt_psiMinusInv {u : ℝ} (hu : 0 < u) :
    HasDerivAt psiMinusInv ((psiMinusInv u / (1 - psiMinusInv u))⁻¹) u := by
  have hcont_at : ContinuousAt psiMinusInv u :=
    continuousOn_psiMinusInv.continuousAt (Ici_mem_nhds hu)
  have hmem := psiMinusInv_mem_Ico hu.le
  have hy_pos : 0 < psiMinusInv u := psiMinusInv_pos hu
  have hf : HasDerivAt psiMinus (psiMinusInv u / (1 - psiMinusInv u)) (psiMinusInv u) :=
    hasDerivAt_psiMinus hmem.2
  have hf_ne : psiMinusInv u / (1 - psiMinusInv u) ≠ 0 :=
    (div_pos hy_pos (by linarith [hmem.2])).ne'
  refine HasDerivAt.of_local_left_inverse hcont_at hf hf_ne ?_
  filter_upwards [Ici_mem_nhds hu] with v hv
  exact psiMinus_psiMinusInv hv

private lemma half_le_regularizedGamma_self {s : ℝ} (hs : 0 < s) :
    (1 : ℝ) / 2 ≤ TauCeti.regularizedGamma s s := by
  let h : ℝ → ℝ := fun x ↦ psiMinusInv (psiPlus (max x 0))
  have hpsi_nonneg : ∀ x : ℝ, 0 ≤ psiPlus (max x 0) := fun x ↦ by
    have h0 : psiPlus 0 = 0 := by simp [psiPlus]
    have hle := strictMonoOn_psiPlus.monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (le_max_right x 0)) (le_max_right x 0)
    rwa [h0] at hle
  have hh_cont : ContinuousOn h (Ici 0) := by
    refine continuousOn_psiMinusInv.comp ?_ (fun x _ ↦ Set.mem_Ici.mpr (hpsi_nonneg x))
    refine Continuous.continuousOn ?_
    have hmax_pos : ∀ x : ℝ, 1 + max x 0 ≠ 0 := fun x ↦ by positivity
    exact (continuous_id.max continuous_const).sub
      (Continuous.log (continuous_const.add (continuous_id.max continuous_const)) hmax_pos)
  have hh0 : h 0 = 0 := by simp [h, psiPlus, psiMinusInv_zero]
  let D : ℝ → ℝ := fun x ↦
    (TauCeti.lowerIncompleteGamma s s - TauCeti.lowerIncompleteGamma s (s * (1 - h x))) -
      (TauCeti.lowerIncompleteGamma s (s * (1 + x)) - TauCeti.lowerIncompleteGamma s s)
  have hD_cont : ContinuousOn D (Ici 0) := by
    have hc := TauCeti.continuous_lowerIncompleteGamma s
    refine ((continuousOn_const.sub ?_).sub ?_)
    · exact hc.continuousOn.comp (continuousOn_const.mul (continuousOn_const.sub hh_cont))
        fun _ _ ↦ mem_univ _
    · exact (hc.comp (continuous_const.mul (continuous_const.add continuous_id))).continuousOn.sub
        continuousOn_const
  have hD_deriv : ∀ x ∈ Ioi (0 : ℝ),
      ∃ d ≥ 0, HasDerivAt D d x := by
    intro x (hx : 0 < x)
    have hu_pos : 0 < psiPlus x := by
      have h0 : psiPlus 0 = 0 := by simp [psiPlus]
      have hlt := strictMonoOn_psiPlus (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
      rwa [h0] at hlt
    have hh_eq : ∀ᶠ z in 𝓝 x, h z = psiMinusInv (psiPlus z) := by
      filter_upwards [Ioi_mem_nhds hx] with z (hz : 0 < z)
      simp [h, max_eq_left hz.le]
    have hy_eq : h x = psiMinusInv (psiPlus x) := by simp [h, max_eq_left hx.le]
    have hy_pos : 0 < h x := by rw [hy_eq]; exact psiMinusInv_pos hu_pos
    have hy_lt1 : h x < 1 := by rw [hy_eq]; exact (psiMinusInv_mem_Ico hu_pos.le).2
    have hpsi_eq : psiMinus (h x) = psiPlus x := by
      rw [hy_eq]; exact psiMinus_psiMinusInv hu_pos.le
    have hy_lt_x : h x < x := by
      rcases le_or_gt 1 x with hx1 | hx1
      · linarith
      · have hlt := psiPlus_lt_psiMinus hx hx1
        rw [← hpsi_eq] at hlt
        exact (strictMonoOn_psiMinus.lt_iff_lt ⟨hy_pos.le, hy_lt1⟩ ⟨hx.le, hx1⟩).mp hlt
    have hh_deriv : HasDerivAt h ((h x / (1 - h x))⁻¹ * (x / (1 + x))) x := by
      have hcomp := (hasDerivAt_psiMinusInv hu_pos).comp x (hasDerivAt_psiPlus (by linarith))
      rw [← hy_eq] at hcomp
      exact hcomp.congr_of_eventuallyEq hh_eq
    have hs_sub_pos : 0 < s * (1 - h x) := mul_pos hs (by linarith)
    have hs_add_pos : 0 < s * (1 + x) := mul_pos hs (by linarith)
    have hF_deriv : HasDerivAt
        (fun z ↦ TauCeti.lowerIncompleteGamma s s -
          TauCeti.lowerIncompleteGamma s (s * (1 - h z)))
        ((s * (1 - h x)) ^ (s - 1) * Real.exp (-(s * (1 - h x))) *
          (s * ((h x / (1 - h x))⁻¹ * (x / (1 + x))))) x := by
      have inner : HasDerivAt (fun z ↦ s * (1 - h z))
          (s * -((h x / (1 - h x))⁻¹ * (x / (1 + x)))) x := by
        simpa using ((hasDerivAt_const x (1 : ℝ)).sub hh_deriv).const_mul s
      have outer := (TauCeti.hasDerivAt_lowerIncompleteGamma hs hs_sub_pos).comp x inner
      refine ((hasDerivAt_const x (TauCeti.lowerIncompleteGamma s s)).sub outer).congr_deriv ?_
      ring
    have hG_deriv : HasDerivAt
        (fun z ↦ TauCeti.lowerIncompleteGamma s (s * (1 + z)) -
          TauCeti.lowerIncompleteGamma s s)
        ((s * (1 + x)) ^ (s - 1) * Real.exp (-(s * (1 + x))) * s) x := by
      have inner : HasDerivAt (fun z ↦ s * (1 + z)) s x := by
        simpa using ((hasDerivAt_id x).const_add 1).const_mul s
      have outer := (TauCeti.hasDerivAt_lowerIncompleteGamma hs hs_add_pos).comp x inner
      exact (outer.sub (hasDerivAt_const x (TauCeti.lowerIncompleteGamma s s))).congr_deriv
        (sub_zero _)
    have hkey : (s * (1 - h x)) ^ (s - 1) * Real.exp (-(s * (1 - h x))) *
          (s * ((h x / (1 - h x))⁻¹ * (x / (1 + x)))) =
        (x / h x) * ((s * (1 + x)) ^ (s - 1) * Real.exp (-(s * (1 + x))) * s) := by
      have h1my : 0 < 1 - h x := by linarith
      have h1px : 0 < 1 + x := by linarith
      have hexp_eq : (1 - h x) ^ s * Real.exp (s * h x) =
          (1 + x) ^ s * Real.exp (-(s * x)) := by
        rw [Real.rpow_def_of_pos h1my, Real.rpow_def_of_pos h1px, ← Real.exp_add, ← Real.exp_add]
        congr 1
        have h1 : Real.log (1 - h x) * s + s * h x = -s * psiMinus (h x) := by
          dsimp [psiMinus]; ring
        have h2 : Real.log (1 + x) * s + -(s * x) = -s * psiPlus x := by
          dsimp [psiPlus]; ring
        rw [h1, h2, hpsi_eq]
      have hrpow1 : (s * (1 - h x)) ^ (s - 1) * (1 - h x) = s ^ (s - 1) * (1 - h x) ^ s := by
        rw [Real.mul_rpow hs.le h1my.le, mul_assoc, ← Real.rpow_add_one h1my.ne', sub_add_cancel]
      have hrpow2 : (s * (1 + x)) ^ (s - 1) * (1 + x) = s ^ (s - 1) * (1 + x) ^ s := by
        rw [Real.mul_rpow hs.le h1px.le, mul_assoc, ← Real.rpow_add_one h1px.ne', sub_add_cancel]
      have hexp1 : Real.exp (-(s * (1 - h x))) = Real.exp (-s) * Real.exp (s * h x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-(s * (1 + x))) = Real.exp (-s) * Real.exp (-(s * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [inv_div, hexp1, hexp2]
      have hmul_eq : (s * (1 - h x)) ^ (s - 1) * (Real.exp (-s) * Real.exp (s * h x)) *
            (s * ((1 - h x) / h x * (x / (1 + x)))) =
          (x / (h x * (1 + x))) * s * Real.exp (-s) *
            (((s * (1 - h x)) ^ (s - 1) * (1 - h x)) * Real.exp (s * h x)) := by
        field_simp [hy_pos.ne', h1px.ne']
      rw [hmul_eq, hrpow1, mul_assoc (s ^ (s - 1)), hexp_eq, ← mul_assoc (s ^ (s - 1)), ← hrpow2]
      field_simp [hy_pos.ne', h1px.ne']
    refine ⟨((x / h x) - 1) * ((s * (1 + x)) ^ (s - 1) * Real.exp (-(s * (1 + x))) * s), ?_, ?_⟩
    · refine mul_nonneg ?_ (by positivity)
      rw [sub_nonneg, one_le_div hy_pos]
      exact hy_lt_x.le
    · refine (hF_deriv.sub hG_deriv).congr_deriv ?_
      rw [hkey]
      ring
  have hD_mono : MonotoneOn D (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hD_cont ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨d, -, hd⟩ := hD_deriv x hx
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨d, hd0, hd⟩ := hD_deriv x hx
      rwa [hd.deriv]
  have hD0 : D 0 = 0 := by simp [D, hh0]
  have hbound : ∀ x : ℝ, 0 ≤ x →
      TauCeti.lowerIncompleteGamma s (s * (1 + x)) ≤ 2 * TauCeti.lowerIncompleteGamma s s := by
    intro x hx
    have hDx := hD_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    rw [hD0] at hDx
    have hnonneg := TauCeti.lowerIncompleteGamma_nonneg s (s * (1 - h x))
    dsimp [D] at hDx
    linarith
  have htend_arg : Tendsto (fun x : ℝ ↦ s * (1 + x)) atTop atTop :=
    Tendsto.const_mul_atTop hs (tendsto_const_nhds.add_atTop tendsto_id)
  have htend : Tendsto (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma s (s * (1 + x)))
      atTop (𝓝 (Real.Gamma s)) :=
    (TauCeti.tendsto_lowerIncompleteGamma_atTop hs).comp htend_arg
  have hGamma_le : Real.Gamma s ≤ 2 * TauCeti.lowerIncompleteGamma s s :=
    le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, hbound⟩)
  rw [TauCeti.regularizedGamma_eq_div, div_le_div_iff₀ zero_lt_two (Real.Gamma_pos_of_pos hs)]
  linarith

/-- For every $n \in \mathbb{N}$, a $\mathrm{Poisson}(n)$ random variable is at least $n$ with
probability at least $1 / 2$. -/
theorem poissonMeasure_real_Ici_self_ge_half (n : ℕ) :
    (1 : ℝ) / 2 ≤ (poissonMeasure (n : ℝ≥0)).real (Ici n) := by
  rcases n with _ | m
  · have huniv : (Ici 0 : Set ℕ) = univ := by ext k; simp
    rw [huniv, probReal_univ]
    norm_num
  · have hset : (Ici (m + 1) : Set ℕ) = {k : ℕ | m < k} := by
      ext k
      simp only [Set.mem_Ici, Set.mem_ofPred_eq]
      omega
    rw [hset, TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
    have hcast : (((m + 1 : ℕ) : ℝ≥0) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    exact half_le_regularizedGamma_self (by positivity)

/-- Monotone tail corollary: for $m \le n$, a $\mathrm{Poisson}(n)$ random variable is at least $m$
with probability at least $1 / 2$. -/
lemma poissonMeasure_real_Ici_ge_half_of_le {m n : ℕ} (hmn : m ≤ n) :
    (1 : ℝ) / 2 ≤ (poissonMeasure (n : ℝ≥0)).real (Ici m) :=
  (poissonMeasure_real_Ici_self_ge_half n).trans (measureReal_mono (Ici_subset_Ici.mpr hmn))

end Papers.arxiv_2609_06881
