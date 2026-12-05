module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_07198.ArithAppTools
public import Papers.arxiv_2608_07198.FractionalDivisor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Analytic Kernel, Moment, Perturbation, and Singular-Series Tools

Formalizes Section 2.7 of Nicolas Robles, "Heath-Brown identities
for fractional powers of $\zeta$" (`arXiv:2608.07198`): generalized binomial and Taylor remainder
bounds (`lem:taylor`), logarithmic integral bounds (`lem:log-integral`), oscillatory kernels $W_w$,
$\Phi_w$, and $K_0$ (`eq:Phi-def`, `eq:K0`, `lem:Wj-bounds`, `lem:kernel-approx`), $L^s$ moments
and tails of $K_0$ (`lem:kernel-moments`), modulus perturbation bounds (`lem:perturbation`), and
the singular series $\mathfrak{G}_s(z)$ (`lem:singular-series`).
-/

public section

namespace Papers.arxiv_2608_07198

open Finset Filter MeasureTheory Set
open scoped Topology

/-! ### Generalized binomial bounds and Taylor remainder: Lemma `lem:taylor` -/

/-- Generalized real binomial coefficient $\binom{w}{i} = \prod_{l=0}^{i-1} (w - l) / i!$. -/
noncomputable def realChoose (w : ℝ) (i : ℕ) : ℝ :=
  (∏ l ∈ Finset.range i, (w - (l : ℝ))) / (i.factorial : ℝ)

/-- Definitional equality for `realChoose`. -/
theorem realChoose_def (w : ℝ) (i : ℕ) :
    realChoose w i = (∏ l ∈ Finset.range i, (w - (l : ℝ))) / (i.factorial : ℝ) := by rfl

/-- Sign-reversal identity $\binom{w}{i}(-1)^i = g_i(-w)$. -/
theorem realChoose_mul_neg_one_pow (w : ℝ) (i : ℕ) :
    realChoose w i * (-1 : ℝ) ^ i = binomCoeff i (-w) := by
  rw [binomCoeff_eq_choose_neg, realChoose_def, neg_neg, mul_comm]

private lemma factorial_eq_prod_range_add_one (i : ℕ) :
    (i.factorial : ℝ) = ∏ l ∈ Finset.range i, ((l : ℝ) + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast; ring

/-- Growth bound $|\binom{w}{i}| \le (e(i + 1))^{|w|}$ (`lem:taylor`). -/
theorem abs_realChoose_le (w : ℝ) (i : ℕ) :
    |realChoose w i| ≤ (Real.exp 1 * ((i : ℝ) + 1)) ^ |w| := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [realChoose_def, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero,
      Nat.cast_one, div_one, abs_one, Nat.cast_zero, zero_add, mul_one]
    exact Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ)]) (abs_nonneg w)
  · have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
    rw [realChoose_def, factorial_eq_prod_range_add_one, ← Finset.prod_div_distrib,
      Finset.abs_prod]
    have hterm : ∀ l ∈ Finset.range i,
        |(w - (l : ℝ)) / ((l : ℝ) + 1)| ≤ Real.exp (|w| / ((l : ℝ) + 1)) := by
      intro l _
      have hden : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hden]
      calc
        |w - (l : ℝ)| / ((l : ℝ) + 1) ≤ (|w| + (l : ℝ)) / ((l : ℝ) + 1) :=
          div_le_div_of_nonneg_right
            (by simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)] using abs_sub w (l : ℝ)) hden.le
        _ ≤ |w| / ((l : ℝ) + 1) + 1 := by
          rw [add_div]; exact add_le_add_right ((div_le_one hden).mpr (by linarith)) _
        _ ≤ Real.exp (|w| / ((l : ℝ) + 1)) := Real.add_one_le_exp _
    have hharm : (∑ l ∈ Finset.range i, ((l : ℝ) + 1)⁻¹) ≤ 1 + Real.log (i : ℝ) := by
      simpa [harmonic, Rat.cast_sum] using harmonic_le_one_add_log i
    calc
      (∏ l ∈ Finset.range i, |(w - (l : ℝ)) / ((l : ℝ) + 1)|)
          ≤ ∏ l ∈ Finset.range i, Real.exp (|w| / ((l : ℝ) + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
      _ = Real.exp (|w| * ∑ l ∈ Finset.range i, ((l : ℝ) + 1)⁻¹) := by
        rw [← Real.exp_sum]; simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      _ ≤ Real.exp (|w| * (1 + Real.log ((i : ℝ) + 1))) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (hharm.trans (add_le_add_right (Real.log_le_log hi_pos (by linarith)) 1)) (abs_nonneg w))
      _ = (Real.exp 1 * ((i : ℝ) + 1)) ^ |w| := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (Real.exp_pos 1).ne' (by positivity),
          Real.log_exp, mul_comm]

private lemma summable_add_one_rpow_mul_half_pow (a : ℝ) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ a * (2 : ℝ)⁻¹ ^ m) := by
  let K : ℕ := ⌊a⌋₊ + 1
  have haK : a ≤ (K : ℝ) := by push_cast [K]; exact (Nat.lt_floor_add_one a).le
  let c : ℝ := Real.log (4 / 3)
  have hc : 0 < c := Real.log_pos (by norm_num)
  refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left
    ((4 / 3 : ℝ) * (K.factorial : ℝ) / c ^ K)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpow_le : ((m : ℝ) + 1) ^ a ≤ ((m : ℝ) + 1) ^ K := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 haK
  have hexp := Real.pow_div_factorial_le_exp (c * ((m : ℝ) + 1)) (by positivity) K
  have hexp_eq : Real.exp (c * ((m : ℝ) + 1)) = (4 / 3 : ℝ) * (4 / 3 : ℝ) ^ m := by
    rw [show c * ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) * c by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ']
  rw [hexp_eq, mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos K))] at hexp
  have hmK : ((m : ℝ) + 1) ^ K ≤ ((4 / 3 : ℝ) * (K.factorial : ℝ) / c ^ K) * (4 / 3 : ℝ) ^ m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc K)]; linarith
  calc
    ((m : ℝ) + 1) ^ a * (2 : ℝ)⁻¹ ^ m ≤ ((m : ℝ) + 1) ^ K * (2 : ℝ)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ ≤ (((4 / 3 : ℝ) * (K.factorial : ℝ) / c ^ K) * (4 / 3 : ℝ) ^ m) * (2 : ℝ)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right hmK (by positivity)
    _ = ((4 / 3 : ℝ) * (K.factorial : ℝ) / c ^ K) * (2 / 3 : ℝ) ^ m := by
      rw [mul_assoc, ← mul_pow]; norm_num

/-- Taylor truncation bound for $(1 - u)^w$ on $0 \le u \le 1/2$ (`lem:taylor`). -/
theorem exists_rpow_one_sub_taylor_bound (w : ℝ) {I : ℕ} (hI : 1 ≤ I) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 →
      |(1 - u) ^ w - ∑ i ∈ Finset.range I, realChoose w i * (-u) ^ i| ≤ C₂ * u ^ I := by
  let g : ℕ → ℝ := fun m ↦ (Real.exp 1 * ((I + m + 1 : ℕ) : ℝ)) ^ |w| * (2 : ℝ)⁻¹ ^ m
  have hg_sum : Summable g := by
    refine ((summable_add_one_rpow_mul_half_pow |w|).mul_left
      ((Real.exp 1 * ((I + 1 : ℕ) : ℝ)) ^ |w|)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    dsimp [g]
    have hmul_le : ((I + m + 1 : ℕ) : ℝ) ≤ ((I + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) := by
      push_cast; nlinarith
    have h1 : (Real.exp 1 * ((I + m + 1 : ℕ) : ℝ)) ^ |w| ≤
        (Real.exp 1 * ((I + 1 : ℕ) : ℝ)) ^ |w| * ((m : ℝ) + 1) ^ |w| := by
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos 1).le) (abs_nonneg w)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  refine ⟨∑' m : ℕ, g m, lt_of_lt_of_le (by dsimp [g]; positivity)
    (hg_sum.le_tsum 0 (fun _ _ ↦ by dsimp [g]; positivity)), fun u hu0 hu1 ↦ ?_⟩
  have hu_norm : ‖(u : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hu0]; linarith
  have hre := Complex.reCLM.hasSum (hasSum_binomSeriesFun (-w) hu_norm)
  have hval : (binomSeriesFun (-w) (u : ℂ)).re = (1 - u) ^ w := by
    rw [binomSeriesFun_def, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log (by linarith), Complex.ofReal_neg, neg_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.ofReal_re, Real.rpow_def_of_pos (by linarith)]
    ring_nf
  have hhas : HasSum (fun i : ℕ ↦ realChoose w i * (-u) ^ i) ((1 - u) ^ w) := by
    change HasSum (fun b ↦ ((binomCoeff b (-w) : ℂ) * (u : ℂ) ^ b).re)
      (binomSeriesFun (-w) (u : ℂ)).re at hre
    rw [hval] at hre
    exact hre.congr_fun fun i ↦ by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← realChoose_mul_neg_one_pow, mul_assoc, ← mul_pow, neg_one_mul]
  have hsplit := hhas.summable.sum_add_tsum_nat_add I
  rw [hhas.tsum_eq] at hsplit
  rw [show (1 - u) ^ w - ∑ i ∈ Finset.range I, realChoose w i * (-u) ^ i =
    ∑' m : ℕ, realChoose w (m + I) * (-u) ^ (m + I) by linarith]
  have hterm : ∀ m : ℕ, |realChoose w (m + I) * (-u) ^ (m + I)| ≤ u ^ I * g m := fun m ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hu0, pow_add, mul_comm (u ^ m) (u ^ I)]
    have hc := abs_realChoose_le w (m + I)
    rw [show ((m + I : ℕ) : ℝ) + 1 = ((I + m + 1 : ℕ) : ℝ) by push_cast; ring] at hc
    have hpow : u ^ m ≤ (2 : ℝ)⁻¹ ^ m := pow_le_pow_left₀ hu0 (by linarith) m
    exact (mul_le_mul hc (mul_le_mul_of_nonneg_left hpow (pow_nonneg hu0 I))
      (by positivity) (by positivity)).trans_eq (by dsimp [g]; ring)
  have hns : Summable (fun m : ℕ ↦ ‖realChoose w (m + I) * (-u) ^ (m + I)‖) :=
    (hg_sum.mul_left (u ^ I)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by rw [Real.norm_eq_abs]; exact hterm m)
  calc
    |∑' m : ℕ, realChoose w (m + I) * (-u) ^ (m + I)|
        ≤ ∑' m : ℕ, ‖realChoose w (m + I) * (-u) ^ (m + I)‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
    _ ≤ ∑' m : ℕ, u ^ I * g m := Summable.tsum_le_tsum
      (fun m ↦ by rw [Real.norm_eq_abs]; exact hterm m) hns (hg_sum.mul_left (u ^ I))
    _ = (∑' m : ℕ, g m) * u ^ I := by rw [tsum_mul_left, mul_comm]

/-! ### Logarithmic integral estimate: Lemma `lem:log-integral` -/

private lemma continuousOn_log_rpow {w a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ (Real.log t) ^ w) (Set.uIcc a b) := fun t ht ↦ by
  rw [Set.uIcc_of_le hab] at ht
  exact ((Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)).rpow_const
    (Or.inl (Real.log_pos (by linarith [ht.1])).ne')).continuousWithinAt

private lemma integral_log_rpow_le_of_four_le {w : ℝ} (hw : w ≤ 0) {x : ℝ} (hx : 4 ≤ x) :
    ∫ t in (2 : ℝ)..x, (Real.log t) ^ w ≤
      (2 : ℝ) ^ |w| * x * (Real.log x) ^ w + (Real.log 2) ^ w * Real.sqrt x := by
  have hsq_ge : 2 ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsq_le : Real.sqrt x ≤ x := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ w) volume 2 (Real.sqrt x) :=
    (continuousOn_log_rpow (by norm_num : (1 : ℝ) < 2) hsq_ge).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ w) volume (Real.sqrt x) x :=
    (continuousOn_log_rpow (by linarith : (1 : ℝ) < Real.sqrt x) hsq_le).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hle1 := intervalIntegral.integral_mono_on hsq_ge hi1
    (intervalIntegrable_const (c := (Real.log 2) ^ w)) fun t ht ↦
      Real.rpow_le_rpow_of_nonpos (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) ht.1) hw
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle1
  have hpart1 : ∫ t in (2 : ℝ)..(Real.sqrt x), (Real.log t) ^ w ≤ (Real.log 2) ^ w * Real.sqrt x :=
    by nlinarith [Real.rpow_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le w]
  have hval : (Real.log (Real.sqrt x)) ^ w = (2 : ℝ) ^ |w| * (Real.log x) ^ w := by
    rw [Real.log_sqrt (by linarith), show Real.log x / 2 = (1 / 2 : ℝ) * Real.log x by ring,
      Real.mul_rpow (by norm_num) (Real.log_pos (by linarith)).le,
      one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, abs_of_nonpos hw]
  have hle2 := intervalIntegral.integral_mono_on hsq_le hi2
    (intervalIntegrable_const (c := (Real.log (Real.sqrt x)) ^ w)) fun t ht ↦
      Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) ht.1) hw
  rw [intervalIntegral.integral_const, smul_eq_mul, hval] at hle2
  have hpos : 0 ≤ (2 : ℝ) ^ |w| * (Real.log x) ^ w := mul_nonneg
    (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (Real.log_pos (by linarith)).le w)
  nlinarith [Real.sqrt_nonneg x]

/-- Logarithmic integral bound $\int_2^x (\log t)^w\,dt \le 2^{|w|} x (\log x)^w +
(\log 2)^w \sqrt{x}$ for $w \le 0$ and $x \ge 9$ (`lem:log-integral`). -/
theorem integral_log_rpow_le {w : ℝ} (hw : w ≤ 0) {x : ℝ} (hx : 9 ≤ x) :
    ∫ t in (2 : ℝ)..x, (Real.log t) ^ w ≤
      (2 : ℝ) ^ |w| * x * (Real.log x) ^ w + (Real.log 2) ^ w * Real.sqrt x :=
  integral_log_rpow_le_of_four_le hw (by linarith)

/-! ### Oscillatory kernels $W_w$, $\Phi_w$, and $K_0$ -/

/-- Major-arc oscillatory integral $W_w(X, \beta) = \int_2^X (\log t)^w e(\beta t)\,dt$. -/
noncomputable def logOscIntegral (w X β : ℝ) : ℂ :=
  ∫ t in (2 : ℝ)..X, ((Real.log t) ^ w : ℝ) * CircleMethod.stdExp (β * t)

/-- Definitional equality for `logOscIntegral`. -/
theorem logOscIntegral_def (w X β : ℝ) : logOscIntegral w X β =
    ∫ t in (2 : ℝ)..X, ((Real.log t) ^ w : ℝ) * CircleMethod.stdExp (β * t) := by rfl

/-- Rescaled major-arc kernel $\Phi_w(u) = \int_{2/X}^1 (1 + \log v / \log X)^w e(uv)\,dv$
(`eq:Phi-def`). -/
noncomputable def scaledKernel (w X u : ℝ) : ℂ :=
  ∫ v in (2 / X)..(1 : ℝ), ((1 + Real.log v / Real.log X) ^ w : ℝ) * CircleMethod.stdExp (u * v)

/-- Model kernel $K_0(u) = \int_0^1 e(uv)\,dv$ (`eq:K0`). -/
noncomputable def modelKernel (u : ℝ) : ℂ :=
  ∫ v in (0 : ℝ)..(1 : ℝ), CircleMethod.stdExp (u * v)

/-- Rescaling identity $W_w(X, \beta) = X (\log X)^w \Phi_w(\beta X)$. -/
theorem logOscIntegral_eq_mul_scaledKernel {w X β : ℝ} (hX : 2 ≤ X) :
    logOscIntegral w X β = (X : ℂ) * ((Real.log X) ^ w : ℝ) * scaledKernel w X (β * X) := by
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  unfold logOscIntegral scaledKernel
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ ((Real.log t) ^ w : ℝ) * CircleMethod.stdExp (β * t)) (a := 2 / X) (b := 1)
    hXpos.ne'
  rw [mul_div_cancel₀ _ hXpos.ne', mul_one, Complex.real_smul, Complex.ofReal_inv] at hsub
  have heq : (X : ℂ) * ∫ v in (2 / X)..(1 : ℝ),
      ((Real.log (X * v)) ^ w : ℝ) * CircleMethod.stdExp (β * (X * v)) =
      ∫ t in (2 : ℝ)..X, ((Real.log t) ^ w : ℝ) * CircleMethod.stdExp (β * t) := by
    simpa [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hXpos.ne')] using
      congrArg ((X : ℂ) * ·) hsub
  rw [← heq, mul_assoc]
  refine congrArg ((X : ℂ) * ·) ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le ((div_le_one hXpos).mpr hX)] at hv
  have hv_pos : 0 < v := lt_of_lt_of_le (div_pos zero_lt_two hXpos) hv.1
  have hXv_ge : 2 ≤ X * v := (div_le_iff₀' hXpos).mp hv.1
  have hbase_eq : Real.log (X * v) = Real.log X * (1 + Real.log v / Real.log X) := by
    rw [Real.log_mul hXpos.ne' hv_pos.ne']; field_simp [hlogX.ne']
  have hbase_pos : 0 < 1 + Real.log v / Real.log X := pos_of_mul_pos_right
    (hbase_eq ▸ Real.log_pos (by linarith)) hlogX.le
  rw [hbase_eq, Real.mul_rpow hlogX.le hbase_pos.le, Complex.ofReal_mul,
    show β * (X * v) = β * X * v by ring]
  ring

private lemma hasDerivAt_stdExp_const_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ CircleMethod.stdExp (a * s))
      (2 * Real.pi * Complex.I * (a : ℂ) * CircleMethod.stdExp (a * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (s : ℂ))
      (2 * Real.pi * Complex.I * (a : ℂ) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ))
  have hfun : (fun s : ℝ ↦ CircleMethod.stdExp (a * s)) =
      fun s : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (s : ℂ)) :=
    funext fun s ↦ by rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring
  rw [hfun, CircleMethod.stdExp_def, show 2 * (Real.pi : ℂ) * Complex.I * ↑(a * t) =
    2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (t : ℂ) by push_cast; ring]
  exact h1.cexp.congr_deriv (by ring)

@[simp]
theorem modelKernel_zero : modelKernel 0 = 1 := by simp [modelKernel]

/-- Closed form $K_0(u) = (e(u) - 1) / (2\pi i u)$ for $u \ne 0$ (`eq:K0`). -/
theorem modelKernel_eq_div {u : ℝ} (hu : u ≠ 0) :
    modelKernel u = (CircleMethod.stdExp u - 1) / (2 * Real.pi * Complex.I * (u : ℂ)) := by
  let c : ℂ := 2 * Real.pi * Complex.I * (u : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hu)
  have hfun : (fun v : ℝ ↦ CircleMethod.stdExp (u * v)) = fun v : ℝ ↦ Complex.exp (c * (v : ℂ)) :=
    funext fun v ↦ by rw [CircleMethod.stdExp_def]; congr 1; dsimp [c]; push_cast; ring
  rw [modelKernel, hfun, integral_exp_mul_complex hc]; simp [c, CircleMethod.stdExp_def]

/-- Modulus formula $|K_0(u)| = |\sin(\pi u) / (\pi u)|$ for $u \ne 0$ (`eq:K0`). -/
theorem norm_modelKernel_eq {u : ℝ} (hu : u ≠ 0) :
    ‖modelKernel u‖ = |Real.sin (Real.pi * u) / (Real.pi * u)| := by
  rw [modelKernel_eq_div hu, norm_div, show CircleMethod.stdExp u =
    Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) by
      rw [CircleMethod.stdExp_def]; push_cast; ring_nf,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * u / 2 = Real.pi * u by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hden : ‖(2 : ℂ) * Real.pi * Complex.I * (u : ℂ)‖ = 2 * |Real.pi * u| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_assoc]
  rw [hden, mul_div_mul_left _ _ two_ne_zero, abs_div]

/-- Unit upper bound $|K_0(u)| \le 1$. -/
theorem norm_modelKernel_le_one (u : ℝ) : ‖modelKernel u‖ ≤ 1 := by
  simpa [modelKernel] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 1) (C := 1) (f := fun v ↦ CircleMethod.stdExp (u * v))
    (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)

/-- Decay bound $|K_0(u)| \le 1 / |u|$ for $u \ne 0$. -/
theorem norm_modelKernel_le_inv {u : ℝ} (hu : u ≠ 0) : ‖modelKernel u‖ ≤ 1 / |u| := by
  rw [norm_modelKernel_eq hu, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
    (one_div_le_one_div_of_le hu_pos (by nlinarith))

/-! ### Oscillatory integral bounds: Lemma `lem:Wj-bounds` -/

private lemma exists_log_rpow_le_mul_rpow {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (Real.log X) ^ a ≤ C * X ^ α := by
  let k : ℕ := ⌊a⌋₊ + 1
  have hak : a ≤ (k : ℝ) := by push_cast [k]; exact (Nat.lt_floor_add_one a).le
  refine ⟨max 1 ((k.factorial : ℝ) / α ^ k), by positivity, fun X hX ↦ ?_⟩
  have hXα : 1 ≤ X ^ α := Real.one_le_rpow hX hα.le
  by_cases h1 : Real.log X ≤ 1
  · exact (Real.rpow_le_rpow (Real.log_nonneg hX) h1 ha).trans
      ((Real.one_rpow a).trans_le (by nlinarith [le_max_left (1 : ℝ) ((k.factorial : ℝ) / α ^ k)]))
  · push Not at h1
    have hexp := Real.pow_div_factorial_le_exp (α * Real.log X) (by positivity) k
    rw [show Real.exp (α * Real.log X) = X ^ α by rw [Real.rpow_def_of_pos (by linarith), mul_comm],
      mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hexp
    have hlogk : (Real.log X) ^ k ≤ ((k.factorial : ℝ) / α ^ k) * X ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα k)]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le h1.le hak).trans
      ((Real.rpow_natCast _ _).trans_le
        (hlogk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))

/-- Uniform bound $\|W_w(X, \beta)\| \ll_w X (\log X)^w$ valid for all $\beta \in \mathbb{R}$. -/
theorem exists_norm_logOscIntegral_le_all {w : ℝ} (hw : w < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 4 ≤ X → ∀ (β : ℝ),
      ‖logOscIntegral w X β‖ ≤ C * X * (Real.log X) ^ w := by
  obtain ⟨C₁, hC₁, hlog⟩ := exists_log_rpow_le_mul_rpow (a := -w) (α := 1 / 2) (by linarith)
    (by norm_num)
  refine ⟨(2 : ℝ) ^ |w| + (Real.log 2) ^ w * C₁, by positivity, fun X hX β ↦ ?_⟩
  have hnorm : ‖logOscIntegral w X β‖ ≤ ∫ t in (2 : ℝ)..X, (Real.log t) ^ w := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
      (intervalIntegral.integral_congr fun t ht ↦ ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_pos (by linarith [ht.1])).le _)]
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsq : Real.sqrt X ≤ C₁ * X * (Real.log X) ^ w := by
    have h1 := hlog X (by linarith); rw [← Real.sqrt_eq_rpow] at h1
    have hmul' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg X))
      (Real.rpow_nonneg hlogX.le w)
    have hcancel : (Real.log X) ^ (-w) * (Real.log X) ^ w = 1 := by
      rw [← Real.rpow_add hlogX, neg_add_cancel, Real.rpow_zero]
    calc
      Real.sqrt X = Real.sqrt X * (Real.log X) ^ (-w) * (Real.log X) ^ w := by
        rw [mul_assoc, hcancel, mul_one]
      _ ≤ Real.sqrt X * (C₁ * Real.sqrt X) * (Real.log X) ^ w := hmul'
      _ = C₁ * X * (Real.log X) ^ w := by
        rw [show Real.sqrt X * (C₁ * Real.sqrt X) = C₁ * (Real.sqrt X * Real.sqrt X) by ring,
          Real.mul_self_sqrt (by linarith)]
  calc
    ‖logOscIntegral w X β‖
        ≤ (2 : ℝ) ^ |w| * X * (Real.log X) ^ w + (Real.log 2) ^ w * Real.sqrt X :=
      hnorm.trans (integral_log_rpow_le_of_four_le hw.le hX)
    _ ≤ (2 : ℝ) ^ |w| * X * (Real.log X) ^ w + (Real.log 2) ^ w * (C₁ * X * (Real.log X) ^ w) := by
      gcongr
    _ = ((2 : ℝ) ^ |w| + (Real.log 2) ^ w * C₁) * X * (Real.log X) ^ w := by ring

/-- Oscillatory integral bound (`lem:Wj-bounds`, `eq:Wj-bounds`). -/
theorem exists_norm_logOscIntegral_le {w : ℝ} (hw : w < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 4 ≤ X → ∀ (β : ℝ), β ≠ 0 →
      ‖logOscIntegral w X β‖ ≤ C * min (X * (Real.log X) ^ w) (1 / |β|) := by
  obtain ⟨C₁, hC₁, hall⟩ := exists_norm_logOscIntegral_le_all hw
  let C₂ : ℝ := 3 * (Real.log 2) ^ w / (2 * Real.pi)
  have hC₂ : 0 < C₂ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun X hX β hβ ↦ ?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · calc
      ‖logOscIntegral w X β‖ ≤ C₁ * X * (Real.log X) ^ w := hall X hX β
      _ ≤ max C₁ C₂ * (X * (Real.log X) ^ w) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (by linarith) (Real.rpow_nonneg (Real.log_pos (by linarith)).le _))
  · let c : ℂ := 2 * Real.pi * Complex.I * (β : ℂ)
    have hcnorm : ‖c‖ = 2 * Real.pi * |β| := by simp [c, abs_of_pos Real.pi_pos, mul_assoc]
    let u : ℝ → ℂ := fun t ↦ ((Real.log t) ^ w : ℝ)
    let u' : ℝ → ℂ := fun t ↦ ((w * (Real.log t) ^ (w - 1) * t⁻¹ : ℝ) : ℂ)
    let v : ℝ → ℂ := fun t ↦ CircleMethod.stdExp (β * t) / c
    have hu : ∀ t ∈ Set.uIcc (2 : ℝ) X, HasDerivAt u (u' t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact (((Real.hasDerivAt_log (by linarith [ht.1])).rpow_const
        (Or.inl (Real.log_pos (by linarith [ht.1])).ne')).congr_deriv (by ring)).ofReal_comp
    have hv : ∀ t ∈ Set.uIcc (2 : ℝ) X, HasDerivAt v (CircleMethod.stdExp (β * t)) t := by
      intro t _
      have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hβ)
      simpa [v, c, mul_div_cancel_left₀ _ hc] using (hasDerivAt_stdExp_const_mul β t).div_const c
    have hu'_int : IntervalIntegrable u' volume 2 X := ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hcr : ContinuousAt (fun s : ℝ ↦ w * (Real.log s) ^ (w - 1) * s⁻¹) t :=
        (continuousAt_const.mul ((Real.continuousAt_log (by linarith [ht.1])).rpow_const
          (Or.inl (Real.log_pos (by linarith [ht.1])).ne'))).mul
          (continuousAt_inv₀ (by linarith [ht.1]))
      exact (Complex.continuous_ofReal.continuousAt.comp hcr).continuousWithinAt
    have hv'_int : IntervalIntegrable (fun t : ℝ ↦ CircleMethod.stdExp (β * t)) volume 2 X :=
      (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).intervalIntegrable
        2 X
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX_bd : ‖u X * v X‖ ≤ (Real.log 2) ^ w / (2 * Real.pi * |β|) := by
      rw [norm_mul, norm_div, CircleMethod.norm_stdExp, hcnorm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_pos (by linarith)).le _), mul_one_div]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hlog2_pos (Real.log_le_log (by norm_num) (by linarith)) hw.le)
        (by positivity)
    have h2_bd : ‖u 2 * v 2‖ ≤ (Real.log 2) ^ w / (2 * Real.pi * |β|) := by
      rw [norm_mul, norm_div, CircleMethod.norm_stdExp, hcnorm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hlog2_pos.le _), mul_one_div]
    have hint_bd : ‖∫ t in (2 : ℝ)..X, u' t * v t‖ ≤ (Real.log 2) ^ w / (2 * Real.pi * |β|) := by
      have hftc : ∫ t in (2 : ℝ)..X, (-w) * (Real.log t) ^ (w - 1) * t⁻¹ =
          (Real.log 2) ^ w - (Real.log X) ^ w := by
        have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) X,
            HasDerivAt (fun s : ℝ ↦ -(Real.log s) ^ w) ((-w) * (Real.log t) ^ (w - 1) * t⁻¹) t :=
          fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith)] at ht
            exact (((Real.hasDerivAt_log (by linarith [ht.1])).rpow_const
              (Or.inl (Real.log_pos (by linarith [ht.1])).ne')).neg).congr_deriv (by ring)
        have hint : IntervalIntegrable
            (fun t : ℝ ↦ (-w) * (Real.log t) ^ (w - 1) * t⁻¹) volume 2 X :=
          ContinuousOn.intervalIntegrable fun t ht ↦ by
            rw [Set.uIcc_of_le (by linarith)] at ht
            exact ((continuousAt_const.mul ((Real.continuousAt_log (by linarith [ht.1])).rpow_const
              (Or.inl (Real.log_pos (by linarith [ht.1])).ne'))).mul
              (continuousAt_inv₀ (by linarith [ht.1]))).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
      calc
        ‖∫ t in (2 : ℝ)..X, u' t * v t‖ ≤ ∫ t in (2 : ℝ)..X, ‖u' t * v t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = (2 * Real.pi * |β|)⁻¹ * ∫ t in (2 : ℝ)..X, (-w) * (Real.log t) ^ (w - 1) * t⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le (by linarith)] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          rw [norm_mul, norm_div, CircleMethod.norm_stdExp, hcnorm, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg hw,
            abs_of_nonneg (Real.rpow_nonneg (Real.log_pos (by linarith [ht.1])).le _),
            abs_of_pos (inv_pos.mpr ht_pos)]
          ring
        _ = ((Real.log 2) ^ w - (Real.log X) ^ w) / (2 * Real.pi * |β|) := by
          rw [hftc, inv_mul_eq_div]
        _ ≤ (Real.log 2) ^ w / (2 * Real.pi * |β|) := div_le_div_of_nonneg_right
          (sub_le_self _ (Real.rpow_nonneg (Real.log_pos (by linarith : (1 : ℝ) < X)).le w))
          (by positivity)
    have htot : ‖logOscIntegral w X β‖ ≤ C₂ * (1 / |β|) := by
      have heq : logOscIntegral w X β = u X * v X - u 2 * v 2 - ∫ t in (2 : ℝ)..X, u' t * v t :=
        hibp
      rw [heq]
      calc
        ‖u X * v X - u 2 * v 2 - ∫ t in (2 : ℝ)..X, u' t * v t‖
            ≤ ‖u X * v X‖ + ‖u 2 * v 2‖ + ‖∫ t in (2 : ℝ)..X, u' t * v t‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ (Real.log 2) ^ w / (2 * Real.pi * |β|) + (Real.log 2) ^ w / (2 * Real.pi * |β|) +
              (Real.log 2) ^ w / (2 * Real.pi * |β|) :=
          add_le_add (add_le_add hX_bd h2_bd) hint_bd
        _ = C₂ * (1 / |β|) := by dsimp [C₂]; ring
    exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

/-! ### Comparison of $\Phi_w$ with $K_0$: Lemma `lem:kernel-approx` -/

private lemma integral_neg_log_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ v in a..b, (-Real.log v) ≤ b - b * Real.log b := by
  have hderiv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ t - t * Real.log t) (-Real.log v) v := by
    intro v hv
    rw [Set.uIcc_of_le hab] at hv
    have hv_pos : 0 < v := lt_of_lt_of_le ha hv.1
    have hmul := (hasDerivAt_id v).mul (Real.hasDerivAt_log hv_pos.ne')
    refine ((hasDerivAt_id v).sub hmul).congr_deriv ?_
    simp [mul_inv_cancel₀ hv_pos.ne']
  have hint : IntervalIntegrable (fun v : ℝ ↦ -Real.log v) volume a b := by
    refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
    rw [Set.uIcc_of_le hab] at hv
    exact (Real.continuousAt_log (lt_of_lt_of_le ha hv.1).ne').neg.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha_log : Real.log a ≤ 0 := Real.log_nonpos ha.le (hab.trans hb)
  nlinarith

private lemma abs_one_add_rpow_sub_one_le {w h : ℝ} (hw : w < 0) (hh0 : -(1 / 2 : ℝ) ≤ h)
    (hh1 : h ≤ 0) :
    |(1 + h) ^ w - 1| ≤ (-w) * (1 / 2 : ℝ) ^ (w - 1) * (-h) := by
  rcases eq_or_lt_of_le hh1 with rfl | hh_lt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ w) (Set.Icc h 0) := fun t ht ↦
      (((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by linarith [ht.1] : 1 + t ≠ 0)))).continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo h 0,
        HasDerivAt (fun s : ℝ ↦ (1 + s) ^ w) (w * (1 + t) ^ (w - 1)) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.rpow_const (p := w) (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (1 + t) ^ w) _ hh_lt hcont hdiff
    have hdiff_eq : (1 + h) ^ w - 1 = w * (1 + c) ^ (w - 1) * h := by
      have h0 : (1 + (0 : ℝ)) ^ w = 1 := by simp
      rw [h0] at hslope
      have hne : (0 : ℝ) - h ≠ 0 := by linarith
      have h1 := (eq_div_iff hne).mp hslope
      linarith
    rw [hdiff_eq, abs_mul, abs_mul, abs_of_neg hw,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hc.1]) _), abs_of_neg hh_lt]
    have hpow : (1 + c) ^ (w - 1) ≤ (1 / 2 : ℝ) ^ (w - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hc.1]) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (by linarith)

private lemma scaledKernel_base_pos {X v : ℝ} (hX : 4 ≤ X) (hv : v ∈ Set.Icc (2 / X) 1) :
    0 < 1 + Real.log v / Real.log X := by
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have ha_pos : 0 < 2 / X := by positivity
  have hlv : Real.log (2 / X) ≤ Real.log v := Real.log_le_log ha_pos hv.1
  rw [Real.log_div two_ne_zero hXpos.ne'] at hlv
  have h1 : Real.log 2 / Real.log X ≤ 1 + Real.log v / Real.log X := by
    rw [div_le_iff₀ hLpos]; nlinarith [mul_div_cancel₀ (Real.log v) hLpos.ne']
  exact lt_of_lt_of_le (div_pos (Real.log_pos (by norm_num)) hLpos) h1

private lemma continuousOn_scaledKernel_diff {w X : ℝ} (hX : 4 ≤ X) :
    ContinuousOn (fun v : ℝ ↦ (1 + Real.log v / Real.log X) ^ w - 1) (Set.Icc (2 / X) 1) := by
  intro v hv
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity : 0 < 2 / X) hv.1
  exact (((continuousAt_const.add ((Real.continuousAt_log hv_pos.ne').div_const _)).rpow_const
    (Or.inl (scaledKernel_base_pos hX hv).ne')).sub continuousAt_const).continuousWithinAt

private lemma intervalIntegrable_scaledKernel_diff {w X u c d : ℝ} (hX : 4 ≤ X)
    (hc : 2 / X ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    IntervalIntegrable (fun v : ℝ ↦
      (((1 + Real.log v / Real.log X) ^ w - 1 : ℝ) : ℂ) * CircleMethod.stdExp (u * v))
      volume c d := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hcd]
  exact (Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_scaledKernel_diff (w := w) hX).mono (Set.Icc_subset_Icc hc hd))).mul
    (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma scaledKernel_sub_modelKernel_eq {w X u : ℝ} (hX : 4 ≤ X) :
    scaledKernel w X u - modelKernel u =
      (∫ v in (2 / X)..(1 : ℝ),
        (((1 + Real.log v / Real.log X) ^ w - 1 : ℝ) : ℂ) * CircleMethod.stdExp (u * v)) -
        ∫ v in (0 : ℝ)..(2 / X), CircleMethod.stdExp (u * v) := by
  unfold scaledKernel modelKernel
  have ha1 : 2 / X ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hce : Continuous (fun v : ℝ ↦ CircleMethod.stdExp (u * v)) :=
    CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hce.intervalIntegrable (μ := volume) 0 (2 / X))
    (hce.intervalIntegrable (μ := volume) (2 / X) 1)).symm
  rw [hsplit]
  have hint_phi : IntervalIntegrable (fun v : ℝ ↦
      ((1 + Real.log v / Real.log X) ^ w : ℝ) * CircleMethod.stdExp (u * v)) volume (2 / X) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha1]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (((continuousOn_scaledKernel_diff (w := w) hX).add
        (continuousOn_const (c := (1 : ℝ)))).congr
        fun v _ ↦ by dsimp; ring)).mul hce.continuousOn
  have hsub_int : (∫ v in (2 / X)..(1 : ℝ), ((1 + Real.log v / Real.log X) ^ w : ℝ) *
      CircleMethod.stdExp (u * v)) - ∫ v in (2 / X)..(1 : ℝ), CircleMethod.stdExp (u * v) =
      ∫ v in (2 / X)..(1 : ℝ),
        (((1 + Real.log v / Real.log X) ^ w - 1 : ℝ) : ℂ) * CircleMethod.stdExp (u * v) := by
    rw [← intervalIntegral.integral_sub hint_phi (hce.intervalIntegrable (μ := volume) _ _)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  linear_combination hsub_int

private lemma norm_integral_scaledKernel_small_le {w X u b : ℝ} (hw : w < 0) (hX : 4 ≤ X)
    (hab : 2 / X ≤ b) (hb1 : b ≤ 1) :
    ‖∫ v in (2 / X)..b,
      (((1 + Real.log v / Real.log X) ^ w - 1 : ℝ) : ℂ) * CircleMethod.stdExp (u * v)‖ ≤
      (Real.log 2) ^ w * (Real.log X) ^ (-w) * b := by
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have ha_pos : 0 < 2 / X := by positivity
  have hpt : ∀ v ∈ Set.uIoc (2 / X) b,
      ‖(((1 + Real.log v / Real.log X) ^ w - 1 : ℝ) : ℂ) * CircleMethod.stdExp (u * v)‖ ≤
        (Real.log 2) ^ w * (Real.log X) ^ (-w) := by
    intro v hv
    rw [Set.uIoc_of_le hab] at hv
    have hv_mem : v ∈ Set.Icc (2 / X) 1 := ⟨hv.1.le, hv.2.trans hb1⟩
    have hlv : Real.log 2 / Real.log X ≤ 1 + Real.log v / Real.log X := by
      have h := Real.log_le_log ha_pos hv.1.le
      rw [Real.log_div two_ne_zero hXpos.ne'] at h
      rw [div_le_iff₀ hLpos]; nlinarith [mul_div_cancel₀ (Real.log v) hLpos.ne']
    have hle1 : 1 + Real.log v / Real.log X ≤ 1 := by
      linarith [div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (lt_of_lt_of_le ha_pos hv.1.le).le hv_mem.2) hLpos.le]
    have hg_ge : 0 ≤ (1 + Real.log v / Real.log X) ^ w - 1 := by
      linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (scaledKernel_base_pos hX hv_mem) hle1 hw.le]
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_of_nonneg hg_ge]
    have h1 : (1 + Real.log v / Real.log X) ^ w ≤ (Real.log 2 / Real.log X) ^ w :=
      Real.rpow_le_rpow_of_nonpos (div_pos (Real.log_pos (by norm_num)) hLpos) hlv hw.le
    have h2 : (Real.log 2 / Real.log X) ^ w = (Real.log 2) ^ w * (Real.log X) ^ (-w) := by
      rw [Real.div_rpow (Real.log_pos (by norm_num)).le hLpos.le, div_eq_mul_inv,
        Real.rpow_neg hLpos.le]
    exact (sub_le_self _ zero_le_one).trans (h1.trans_eq h2)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith : b - 2 / X ≤ b)
    (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity))

private lemma abs_scaledKernel_diff_le {w X v : ℝ} (hw : w < 0) (hX : 4 ≤ X)
    (hv : v ∈ Set.Icc (X ^ (-(1 / 2 : ℝ))) 1) :
    |(1 + Real.log v / Real.log X) ^ w - 1| ≤
      ((-w) * (1 / 2 : ℝ) ^ (w - 1)) * (-Real.log v) / Real.log X := by
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hb_pos : 0 < X ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hXpos _
  have hv_pos : 0 < v := lt_of_lt_of_le hb_pos hv.1
  have hlb : Real.log (X ^ (-(1 / 2 : ℝ))) = -(1 / 2 : ℝ) * Real.log X := Real.log_rpow hXpos _
  have hh0 : -(1 / 2 : ℝ) ≤ Real.log v / Real.log X := by
    rw [le_div_iff₀ hLpos]; linarith [Real.log_le_log hb_pos hv.1]
  have hh1 : Real.log v / Real.log X ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hv_pos.le hv.2) hLpos.le
  simpa [neg_div, mul_div_assoc] using abs_one_add_rpow_sub_one_le hw hh0 hh1

private lemma two_div_le_rpow_neg_half {X : ℝ} (hX : 4 ≤ X) : 2 / X ≤ X ^ (-(1 / 2 : ℝ)) := by
  have hXpos : 0 < X := by linarith
  have hsq : X / Real.sqrt X = Real.sqrt X :=
    (div_eq_iff (Real.sqrt_pos.mpr hXpos).ne').mpr (Real.mul_self_sqrt hXpos.le).symm
  rw [Real.rpow_neg hXpos.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hXpos,
    inv_mul_eq_div, hsq, Real.le_sqrt (by norm_num) hXpos.le]
  linarith

/-- Uniform kernel comparison bound $|\Phi_w(u) - K_0(u)| \ll_w 1/\log X$ valid for all
$u \in \mathbb{R}$, with threshold and implied constant depending only on $w < 0$
(`lem:kernel-approx`). -/
theorem exists_scaledKernel_approx_uniform {w : ℝ} (hw : w < 0) :
    ∃ X_u C_u : ℝ, 4 ≤ X_u ∧ 0 < C_u ∧
      ∀ X : ℝ, X_u ≤ X → ∀ u : ℝ,
        ‖scaledKernel w X u - modelKernel u‖ ≤ C_u / Real.log X := by
  let X_u : ℝ := Real.exp 4
  have hXu : 4 ≤ X_u := by linarith [Real.add_one_le_exp (4 : ℝ)]
  let M : ℝ := (-w) * (1 / 2 : ℝ) ^ (w - 1)
  have hM_pos : 0 < M := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨K₁, hK₁, hlog₁⟩ :=
    exists_log_rpow_le_mul_rpow (a := -w + 1) (α := 1 / 2) (by linarith) (by norm_num)
  let C_u : ℝ := 2 + (Real.log 2) ^ w * K₁ + M
  have hCu_pos : 0 < C_u := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  refine ⟨X_u, C_u, hXu, hCu_pos, fun X hX u ↦ ?_⟩
  have hX4 : 4 ≤ X := hXu.trans hX
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  let a : ℝ := 2 / X
  let b : ℝ := X ^ (-(1 / 2 : ℝ))
  have hab : a ≤ b := two_div_le_rpow_neg_half hX4
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  let g : ℝ → ℝ := fun v ↦ (1 + Real.log v / Real.log X) ^ w - 1
  have hbd0 : ‖∫ v in (0 : ℝ)..a, CircleMethod.stdExp (u * v)‖ ≤ 2 / Real.log X := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a)
      (C := 1) (f := fun v ↦ CircleMethod.stdExp (u * v))
      (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
    rw [sub_zero, abs_of_pos (by positivity : 0 < a), one_mul] at h1
    exact h1.trans (div_le_div_of_nonneg_left zero_le_two hLpos (Real.log_le_self hXpos.le))
  have hbd1 : ‖∫ v in a..b, (g v : ℂ) * CircleMethod.stdExp (u * v)‖ ≤
      (Real.log 2) ^ w * K₁ / Real.log X := by
    have hdiv : (Real.log X) ^ (-w + 1) / X ^ (1 / 2 : ℝ) ≤ K₁ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)).mpr (hlog₁ X (by linarith))
    calc
      ‖∫ v in a..b, (g v : ℂ) * CircleMethod.stdExp (u * v)‖
          ≤ (Real.log 2) ^ w * (Real.log X) ^ (-w) * b :=
        norm_integral_scaledKernel_small_le (u := u) hw hX4 hab hb1
      _ = (Real.log 2) ^ w * ((Real.log X) ^ (-w + 1) / X ^ (1 / 2 : ℝ)) / Real.log X := by
        rw [show b = (X ^ (1 / 2 : ℝ))⁻¹ from Real.rpow_neg hXpos.le _, Real.rpow_add hLpos,
          Real.rpow_one]
        field_simp [hLpos.ne', (Real.rpow_pos_of_pos hXpos _).ne']
      _ ≤ (Real.log 2) ^ w * K₁ / Real.log X := by gcongr
  have hbd2 : ‖∫ v in b..(1 : ℝ), (g v : ℂ) * CircleMethod.stdExp (u * v)‖ ≤ M / Real.log X := by
    have hint_g2 := intervalIntegrable_scaledKernel_diff (w := w) (u := u) hX4 hab hb1 le_rfl
    calc
      ‖∫ v in b..(1 : ℝ), (g v : ℂ) * CircleMethod.stdExp (u * v)‖
          ≤ ∫ v in b..(1 : ℝ), ‖(g v : ℂ) * CircleMethod.stdExp (u * v)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hb1
      _ ≤ ∫ v in b..(1 : ℝ), (M / Real.log X) * (-Real.log v) := by
        refine intervalIntegral.integral_mono_on hb1 hint_g2.norm
          ((ContinuousOn.intervalIntegrable fun v hv ↦ by
            rw [Set.uIcc_of_le hb1] at hv
            exact (Real.continuousAt_log (lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _)
              hv.1).ne').neg.continuousWithinAt).const_mul _) fun v hv ↦ ?_
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_scaledKernel_diff_le hw hX4 hv).trans_eq (by dsimp [M]; ring)
      _ = (M / Real.log X) * ∫ v in b..(1 : ℝ), (-Real.log v) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (M / Real.log X) * 1 := mul_le_mul_of_nonneg_left (by
          have hil := integral_neg_log_le (Real.rpow_pos_of_pos hXpos _) hb1 le_rfl
          rwa [Real.log_one, mul_zero, sub_zero] at hil) (by positivity)
      _ = M / Real.log X := mul_one _
  rw [scaledKernel_sub_modelKernel_eq hX4,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_scaledKernel_diff (w := w) (u := u) hX4 le_rfl hab hb1)
      (intervalIntegrable_scaledKernel_diff (w := w) (u := u) hX4 hab hb1 le_rfl)]
  calc
    ‖_ + _ - _‖ ≤ ‖∫ v in a..b, (g v : ℂ) * CircleMethod.stdExp (u * v)‖ +
        ‖∫ v in b..(1 : ℝ), (g v : ℂ) * CircleMethod.stdExp (u * v)‖ +
        ‖∫ v in (0 : ℝ)..a, CircleMethod.stdExp (u * v)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (Real.log 2) ^ w * K₁ / Real.log X + M / Real.log X + 2 / Real.log X :=
      add_le_add (add_le_add hbd1 hbd2) hbd0
    _ = C_u / Real.log X := by dsimp [C_u]; ring

/-- Comparison between $\Phi_w$ and $K_0$ (`lem:kernel-approx`, `eq:kernel-approx`): the uniform
bound $|\Phi_w(u) - K_0(u)| \ll_w 1/\log X$ holds with an $A$-independent constant $C_u(w)$
for all $u \in \mathbb{R}$, while on $0 < |u| \le (\log X)^A$ the decaying bound holds for
$X \ge X_0(w, A)$ with constant $C(w, A)$. -/
theorem exists_scaledKernel_approx {w : ℝ} (hw : w < 0) :
    ∃ X_u C_u : ℝ, 4 ≤ X_u ∧ 0 < C_u ∧
      (∀ X : ℝ, X_u ≤ X → ∀ u : ℝ,
        ‖scaledKernel w X u - modelKernel u‖ ≤ C_u / Real.log X) ∧
      ∀ {A : ℝ}, 0 < A →
        ∃ X₀ C : ℝ, X_u ≤ X₀ ∧ 0 < C ∧
          (∀ X : ℝ, X₀ ≤ X → ∀ u : ℝ, 0 < |u| → |u| ≤ (Real.log X) ^ A →
            ‖scaledKernel w X u - modelKernel u‖ ≤
              C * min (1 / Real.log X) (1 / (|u| * Real.sqrt (Real.log X)))) ∧
          (∀ X : ℝ, X₀ ≤ X → ∀ u : ℝ,
            ‖scaledKernel w X u - modelKernel u‖ ≤ C_u / Real.log X) := by
  obtain ⟨X_u, C_u, hXu4, hCu_pos, hunif⟩ := exists_scaledKernel_approx_uniform hw
  refine ⟨X_u, C_u, hXu4, hCu_pos, hunif, fun {A} hA ↦ ?_⟩
  let X₀ : ℝ := max X_u (Real.exp 4)
  let M : ℝ := (-w) * (1 / 2 : ℝ) ^ (w - 1)
  have hM_pos : 0 < M := mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨K₂, hK₂, hlog₂⟩ :=
    exists_log_rpow_le_mul_rpow (a := A + 1 / 2) (α := 1) (by linarith) zero_lt_one
  obtain ⟨K₃, hK₃, hlog₃⟩ :=
    exists_log_rpow_le_mul_rpow (a := -w + A + 1 / 2) (α := 1 / 2) (by linarith) (by norm_num)
  let kA : ℕ := ⌊2 * A⌋₊ + 1
  let Cd : ℝ := 2 * K₂ + (Real.log 2) ^ w * K₃ + 2 * M * (kA.factorial : ℝ) + M / Real.pi
  let C : ℝ := max C_u Cd
  have hC_pos : 0 < C := lt_of_lt_of_le hCu_pos (le_max_left _ _)
  refine ⟨X₀, C, le_max_left _ _, hC_pos, fun X hX u hu0 huA ↦ ?_,
    fun X hX u ↦ hunif X ((le_max_left _ _).trans hX) u⟩
  rw [mul_min_of_nonneg _ _ hC_pos.le]
  have hL4 : 4 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 4) ((le_max_right _ _).trans hX)
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log X := by linarith
  refine le_min ?_ ?_
  · exact (hunif X ((le_max_left _ _).trans hX) u).trans <| by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left C_u Cd) hLpos.le
  · have hX4 : 4 ≤ X := hXu4.trans ((le_max_left _ _).trans hX)
    have hXpos : 0 < X := by linarith
    have hsqrtL_ge : 2 ≤ Real.sqrt (Real.log X) := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    have hsq_sq : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
      Real.mul_self_sqrt hLpos.le
    let a : ℝ := 2 / X
    let b : ℝ := X ^ (-(1 / 2 : ℝ))
    let v₁ : ℝ := Real.exp (-Real.sqrt (Real.log X))
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hXpos _
    have hv₁_pos : 0 < v₁ := Real.exp_pos _
    have hab : a ≤ b := two_div_le_rpow_neg_half hX4
    have hbv₁ : b ≤ v₁ := by
      dsimp [b, v₁]; rw [Real.rpow_def_of_pos hXpos]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hv₁1 : v₁ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    let g : ℝ → ℝ := fun v ↦ (1 + Real.log v / Real.log X) ^ w - 1
    have hden_pos : 0 < |u| * Real.sqrt (Real.log X) := by positivity
    have hu_sqrt : |u| * Real.sqrt (Real.log X) ≤ (Real.log X) ^ (A + 1 / 2) := by
      rw [Real.rpow_add hLpos, ← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right huA (Real.sqrt_nonneg _)
    have hbd0 : ‖∫ v in (0 : ℝ)..a, CircleMethod.stdExp (u * v)‖ ≤
        2 * K₂ / (|u| * Real.sqrt (Real.log X)) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a)
        (C := 1) (f := fun v ↦ CircleMethod.stdExp (u * v))
        (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
      rw [sub_zero, abs_of_pos ha_pos, one_mul] at h1
      refine h1.trans ((le_div_iff₀ hden_pos).mpr ?_)
      have h2 := hlog₂ X (by linarith); rw [Real.rpow_one] at h2
      calc
        a * (|u| * Real.sqrt (Real.log X)) ≤ (2 / X) * (Real.log X) ^ (A + 1 / 2) :=
          mul_le_mul_of_nonneg_left hu_sqrt ha_pos.le
        _ ≤ (2 / X) * (K₂ * X) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * K₂ := by field_simp [hXpos.ne']
    have hbd1 : ‖∫ v in a..b, (g v : ℂ) * CircleMethod.stdExp (u * v)‖ ≤
        (Real.log 2) ^ w * K₃ / (|u| * Real.sqrt (Real.log X)) := by
      refine (norm_integral_scaledKernel_small_le (u := u) hw hX4 hab (hbv₁.trans hv₁1)).trans ?_
      rw [le_div_iff₀ hden_pos]
      have hdiv : (Real.log X) ^ (-w + A + 1 / 2) / X ^ (1 / 2 : ℝ) ≤ K₃ :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)).mpr (hlog₃ X (by linarith))
      calc
        (Real.log 2) ^ w * (Real.log X) ^ (-w) * b * (|u| * Real.sqrt (Real.log X))
            ≤ (Real.log 2) ^ w * (Real.log X) ^ (-w) * b * (Real.log X) ^ (A + 1 / 2) :=
          mul_le_mul_of_nonneg_left hu_sqrt (by positivity)
        _ = (Real.log 2) ^ w * ((Real.log X) ^ (-w + A + 1 / 2) / X ^ (1 / 2 : ℝ)) := by
          rw [show b = (X ^ (1 / 2 : ℝ))⁻¹ from Real.rpow_neg hXpos.le _,
            show (Real.log X) ^ (-w + A + 1 / 2) = (Real.log X) ^ (-w) * (Real.log X) ^ (A + 1 / 2)
              by rw [← Real.rpow_add hLpos]; congr 1; ring]; ring
        _ ≤ (Real.log 2) ^ w * K₃ := by gcongr
    have hint_ab := intervalIntegrable_scaledKernel_diff (w := w) (u := u) hX4 le_rfl hab
      (hbv₁.trans hv₁1)
    have hint_bv₁ := intervalIntegrable_scaledKernel_diff (w := w) (u := u) hX4 hab hbv₁ hv₁1
    have hint_v₁1 := intervalIntegrable_scaledKernel_diff (w := w) (u := u) hX4 (hab.trans hbv₁)
      hv₁1 le_rfl
    have hbd2 : ‖∫ v in b..v₁, (g v : ℂ) * CircleMethod.stdExp (u * v)‖ ≤
        2 * M * (kA.factorial : ℝ) / (|u| * Real.sqrt (Real.log X)) := by
      have h1 : ‖∫ v in b..v₁, (g v : ℂ) * CircleMethod.stdExp (u * v)‖ ≤
          (M / Real.log X) * (v₁ * (1 + Real.sqrt (Real.log X))) := by
        have hint_log : IntervalIntegrable (fun v : ℝ ↦ (M / Real.log X) * (-Real.log v))
            volume b v₁ := (ContinuousOn.intervalIntegrable fun v hv ↦ by
          rw [Set.uIcc_of_le hbv₁] at hv
          exact (Real.continuousAt_log
            (lt_of_lt_of_le hb_pos hv.1).ne').neg.continuousWithinAt).const_mul _
        calc
          ‖∫ v in b..v₁, (g v : ℂ) * CircleMethod.stdExp (u * v)‖
              ≤ ∫ v in b..v₁, ‖(g v : ℂ) * CircleMethod.stdExp (u * v)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hbv₁
          _ ≤ ∫ v in b..v₁, (M / Real.log X) * (-Real.log v) := by
            refine intervalIntegral.integral_mono_on hbv₁ hint_bv₁.norm hint_log fun v hv ↦ ?_
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact (abs_scaledKernel_diff_le hw hX4 ⟨hv.1, hv.2.trans hv₁1⟩).trans_eq
              (by dsimp [M]; ring)
          _ = (M / Real.log X) * ∫ v in b..v₁, (-Real.log v) :=
            intervalIntegral.integral_const_mul _ _
          _ ≤ (M / Real.log X) * (v₁ - v₁ * Real.log v₁) :=
            mul_le_mul_of_nonneg_left (integral_neg_log_le hb_pos hbv₁ hv₁1) (by positivity)
          _ = (M / Real.log X) * (v₁ * (1 + Real.sqrt (Real.log X))) := by
            dsimp [v₁]; rw [Real.log_exp]; ring
      refine h1.trans ((le_div_iff₀ hden_pos).mpr ?_)
      have hy_ge : 1 ≤ Real.sqrt (Real.log X) := by linarith
      have hexp := Real.pow_div_factorial_le_exp (Real.sqrt (Real.log X)) (by positivity) kA
      have hkA_ge : 2 * A ≤ (kA : ℝ) := by push_cast [kA]; exact (Nat.lt_floor_add_one (2 * A)).le
      have hLA : (Real.log X) ^ A ≤ (kA.factorial : ℝ) * Real.exp (Real.sqrt (Real.log X)) := by
        have hsq : (Real.log X) ^ A = (Real.sqrt (Real.log X)) ^ (2 * A) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
        rw [hsq]
        calc
          (Real.sqrt (Real.log X)) ^ (2 * A) ≤ (Real.sqrt (Real.log X)) ^ (kA : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy_ge hkA_ge
          _ = (Real.sqrt (Real.log X)) ^ kA := Real.rpow_natCast _ _
          _ ≤ (kA.factorial : ℝ) * Real.exp (Real.sqrt (Real.log X)) :=
            ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos kA))).mp hexp).trans_eq
              (mul_comm _ _)
      have hv1_cancel : v₁ * Real.exp (Real.sqrt (Real.log X)) = 1 := by
        dsimp [v₁]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1plus : 1 + Real.sqrt (Real.log X) ≤ 2 * Real.sqrt (Real.log X) := by linarith
      calc
        (M / Real.log X) * (v₁ * (1 + Real.sqrt (Real.log X))) * (|u| * Real.sqrt (Real.log X))
            ≤ (M / Real.log X) * (v₁ * (2 * Real.sqrt (Real.log X))) *
                ((Real.log X) ^ A * Real.sqrt (Real.log X)) := by gcongr
        _ = 2 * M * (v₁ * (Real.log X) ^ A) *
              (Real.sqrt (Real.log X) * Real.sqrt (Real.log X) / Real.log X) := by ring
        _ = 2 * M * (v₁ * (Real.log X) ^ A) := by rw [hsq_sq, div_self hLpos.ne', mul_one]
        _ ≤ 2 * M * (v₁ * ((kA.factorial : ℝ) * Real.exp (Real.sqrt (Real.log X)))) := by gcongr
        _ = 2 * M * (kA.factorial : ℝ) * (v₁ * Real.exp (Real.sqrt (Real.log X))) := by ring
        _ = 2 * M * (kA.factorial : ℝ) := by rw [hv1_cancel, mul_one]
    have hbd3 : ‖∫ v in v₁..(1 : ℝ), (g v : ℂ) * CircleMethod.stdExp (u * v)‖ ≤
        (M / Real.pi) / (|u| * Real.sqrt (Real.log X)) := by
      have hu_ne : u ≠ 0 := abs_pos.mp hu0
      let c : ℂ := 2 * Real.pi * Complex.I * (u : ℂ)
      have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hu_ne)
      have hcnorm : ‖c‖ = 2 * Real.pi * |u| := by simp [c, abs_of_pos Real.pi_pos, mul_assoc]
      let ug : ℝ → ℂ := fun v ↦ (g v : ℂ)
      let ug' : ℝ → ℂ := fun v ↦
        ((w * (1 + Real.log v / Real.log X) ^ (w - 1) * (v * Real.log X)⁻¹ : ℝ) : ℂ)
      let ev : ℝ → ℂ := fun v ↦ CircleMethod.stdExp (u * v) / c
      have hug : ∀ v ∈ Set.uIcc v₁ 1, HasDerivAt ug (ug' v) v := fun v hv ↦ by
        rw [Set.uIcc_of_le hv₁1] at hv
        have hv_pos : 0 < v := lt_of_lt_of_le hv₁_pos hv.1
        have hbp := scaledKernel_base_pos hX4 ⟨(hab.trans hbv₁).trans hv.1, hv.2⟩
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.log t / Real.log X) (v⁻¹ / Real.log X) v :=
          ((Real.hasDerivAt_log hv_pos.ne').div_const (Real.log X)).const_add 1
        exact (((h1.rpow_const (p := w) (Or.inl hbp.ne')).sub_const 1).congr_deriv
          (by field_simp [hv_pos.ne', hLpos.ne'])).ofReal_comp
      have hev : ∀ v ∈ Set.uIcc v₁ 1, HasDerivAt ev (CircleMethod.stdExp (u * v)) v := fun v _ ↦ by
        simpa [ev, c, mul_div_cancel_left₀ _ hc] using (hasDerivAt_stdExp_const_mul u v).div_const c
      have hug'_int : IntervalIntegrable ug' volume v₁ 1 :=
        ContinuousOn.intervalIntegrable fun v hv ↦ by
          rw [Set.uIcc_of_le hv₁1] at hv
          have hv_pos : 0 < v := lt_of_lt_of_le hv₁_pos hv.1
          have hbp := scaledKernel_base_pos hX4 ⟨(hab.trans hbv₁).trans hv.1, hv.2⟩
          have hcr : ContinuousAt
              (fun t : ℝ ↦ w * (1 + Real.log t / Real.log X) ^ (w - 1) * (t * Real.log X)⁻¹) v :=
            (continuousAt_const.mul ((continuousAt_const.add
              ((Real.continuousAt_log hv_pos.ne').div_const _)).rpow_const (Or.inl hbp.ne'))).mul
              ((continuousAt_id.mul continuousAt_const).inv₀ (mul_ne_zero hv_pos.ne' hLpos.ne'))
          exact (Complex.continuous_ofReal.continuousAt.comp hcr).continuousWithinAt
      have hev_int : IntervalIntegrable (fun v : ℝ ↦ CircleMethod.stdExp (u * v)) volume v₁ 1 :=
        (CircleMethod.continuous_stdExp.comp
          (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hug hev hug'_int hev_int
      have hg1 : ug 1 = 0 := by simp [ug, g]
      rw [hg1, zero_mul, zero_sub] at hibp
      have hgv₁ : |g v₁| ≤ M / Real.sqrt (Real.log X) := by
        have h1 := abs_scaledKernel_diff_le hw hX4 ⟨hbv₁, hv₁1⟩
        have hlv₁ : -Real.log v₁ = Real.sqrt (Real.log X) := by
          dsimp [v₁]; rw [Real.log_exp, neg_neg]
        rw [hlv₁] at h1
        refine h1.trans_eq ((eq_div_iff (Real.sqrt_pos.mpr hLpos).ne').mpr ?_)
        rw [div_mul_eq_mul_div, div_eq_iff hLpos.ne', mul_assoc, hsq_sq]
      have hterm1 : ‖-(ug v₁ * ev v₁)‖ ≤ (M / (2 * Real.pi)) / (|u| * Real.sqrt (Real.log X)) := by
        rw [norm_neg, norm_mul, norm_div, CircleMethod.norm_stdExp, hcnorm, Complex.norm_real,
          Real.norm_eq_abs, mul_one_div]
        calc
          |g v₁| / (2 * Real.pi * |u|) ≤ (M / Real.sqrt (Real.log X)) / (2 * Real.pi * |u|) :=
            div_le_div_of_nonneg_right hgv₁ (by positivity)
          _ = (M / (2 * Real.pi)) / (|u| * Real.sqrt (Real.log X)) := by ring
      have hterm2 : ‖∫ v in v₁..(1 : ℝ), ug' v * ev v‖ ≤
          (M / (2 * Real.pi)) / (|u| * Real.sqrt (Real.log X)) := by
        have hlog_int : ∫ v in v₁..(1 : ℝ), v⁻¹ = Real.sqrt (Real.log X) := by
          rw [integral_inv_of_pos hv₁_pos zero_lt_one, Real.log_div one_ne_zero hv₁_pos.ne',
            Real.log_one, zero_sub]; dsimp [v₁]; rw [Real.log_exp]; ring
        have hint_inv : IntervalIntegrable
            (fun v : ℝ ↦ (M / (2 * Real.pi * |u| * Real.log X)) * v⁻¹) volume v₁ 1 :=
          (ContinuousOn.intervalIntegrable fun v hv ↦ by
            rw [Set.uIcc_of_le hv₁1] at hv
            exact (continuousAt_inv₀ (lt_of_lt_of_le hv₁_pos hv.1).ne').continuousWithinAt
          ).const_mul _
        calc
          ‖∫ v in v₁..(1 : ℝ), ug' v * ev v‖
              ≤ ∫ v in v₁..(1 : ℝ), ‖ug' v * ev v‖ :=
            intervalIntegral.norm_integral_le_integral_norm hv₁1
          _ ≤ ∫ v in v₁..(1 : ℝ), (M / (2 * Real.pi * |u| * Real.log X)) * v⁻¹ := by
            refine intervalIntegral.integral_mono_on hv₁1
              (hug'_int.mul_continuousOn ((CircleMethod.continuous_stdExp.comp
                (continuous_const.mul continuous_id)).div_const c).continuousOn).norm
              hint_inv fun v hv ↦ ?_
            have hv_pos : 0 < v := lt_of_lt_of_le hv₁_pos hv.1
            have hbp_ge : (1 / 2 : ℝ) ≤ 1 + Real.log v / Real.log X := by
              have hlv : -Real.sqrt (Real.log X) ≤ Real.log v := by
                have := Real.log_le_log hv₁_pos hv.1; rwa [Real.log_exp] at this
              have hsq : Real.sqrt (Real.log X) / Real.log X ≤ 1 / 2 := by
                rw [div_le_iff₀ hLpos]; nlinarith [hsq_sq]
              have : -Real.sqrt (Real.log X) / Real.log X ≤ Real.log v / Real.log X :=
                div_le_div_of_nonneg_right hlv hLpos.le
              linarith [neg_div (Real.log X) (Real.sqrt (Real.log X))]
            have hpow_le : (1 + Real.log v / Real.log X) ^ (w - 1) ≤ (1 / 2 : ℝ) ^ (w - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hbp_ge (by linarith)
            rw [norm_mul, norm_div, CircleMethod.norm_stdExp, hcnorm, Complex.norm_real,
              Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg hw,
              abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
              abs_of_pos (inv_pos.mpr (mul_pos hv_pos hLpos)), mul_inv]
            calc
              (-w) * (1 + Real.log v / Real.log X) ^ (w - 1) * (v⁻¹ * (Real.log X)⁻¹) *
                  (1 / (2 * Real.pi * |u|))
                  ≤ (-w) * (1 / 2 : ℝ) ^ (w - 1) * (v⁻¹ * (Real.log X)⁻¹) *
                      (1 / (2 * Real.pi * |u|)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_le (by linarith)) (by positivity))
                  (by positivity)
              _ = (M / (2 * Real.pi * |u| * Real.log X)) * v⁻¹ := by dsimp [M]; ring
          _ = (M / (2 * Real.pi * |u| * Real.log X)) * Real.sqrt (Real.log X) := by
            rw [intervalIntegral.integral_const_mul, hlog_int]
          _ = (M / (2 * Real.pi)) / (|u| * Real.sqrt (Real.log X)) := by
            refine (eq_div_iff hden_pos.ne').mpr ?_
            have hne : (2 : ℝ) * Real.pi * |u| * Real.log X ≠ 0 := by positivity
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne]
            calc
              M * Real.sqrt (Real.log X) * (|u| * Real.sqrt (Real.log X))
                  = M * |u| * (Real.sqrt (Real.log X) * Real.sqrt (Real.log X)) := by ring
              _ = M * |u| * Real.log X := by rw [hsq_sq]
              _ = M / (2 * Real.pi) * (2 * Real.pi * |u| * Real.log X) := by
                field_simp [Real.pi_pos.ne']
      rw [hibp]
      calc
        ‖-(ug v₁ * ev v₁) - ∫ v in v₁..(1 : ℝ), ug' v * ev v‖
            ≤ ‖-(ug v₁ * ev v₁)‖ + ‖∫ v in v₁..(1 : ℝ), ug' v * ev v‖ := norm_sub_le _ _
        _ ≤ (M / (2 * Real.pi)) / (|u| * Real.sqrt (Real.log X)) +
              (M / (2 * Real.pi)) / (|u| * Real.sqrt (Real.log X)) := add_le_add hterm1 hterm2
        _ = (M / Real.pi) / (|u| * Real.sqrt (Real.log X)) := by ring
    have hsplit_all : ∫ v in a..(1 : ℝ), (g v : ℂ) * CircleMethod.stdExp (u * v) =
        (∫ v in a..b, (g v : ℂ) * CircleMethod.stdExp (u * v)) +
          ((∫ v in b..v₁, (g v : ℂ) * CircleMethod.stdExp (u * v)) +
            ∫ v in v₁..(1 : ℝ), (g v : ℂ) * CircleMethod.stdExp (u * v)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint_bv₁ hint_v₁1,
        intervalIntegral.integral_add_adjacent_intervals hint_ab (hint_bv₁.trans hint_v₁1)]
    rw [scaledKernel_sub_modelKernel_eq hX4, hsplit_all]
    calc
      ‖_ - _‖ ≤ ‖∫ v in a..b, (g v : ℂ) * CircleMethod.stdExp (u * v)‖ +
          (‖∫ v in b..v₁, (g v : ℂ) * CircleMethod.stdExp (u * v)‖ +
            ‖∫ v in v₁..(1 : ℝ), (g v : ℂ) * CircleMethod.stdExp (u * v)‖) +
          ‖∫ v in (0 : ℝ)..a, CircleMethod.stdExp (u * v)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
      _ ≤ (Real.log 2) ^ w * K₃ / (|u| * Real.sqrt (Real.log X)) +
          (2 * M * (kA.factorial : ℝ) / (|u| * Real.sqrt (Real.log X)) +
            (M / Real.pi) / (|u| * Real.sqrt (Real.log X))) +
          2 * K₂ / (|u| * Real.sqrt (Real.log X)) :=
        add_le_add (add_le_add hbd1 (add_le_add hbd2 hbd3)) hbd0
      _ = Cd / (|u| * Real.sqrt (Real.log X)) := by dsimp [Cd]; ring
      _ ≤ C * (1 / (|u| * Real.sqrt (Real.log X))) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_right C_u Cd) hden_pos.le

/-! ### Moments and tails of $K_0$: Lemma `lem:kernel-moments` -/

/-- The kernel moment constant $A_s = \frac{2}{\pi} \int_0^\infty |\sin t|^s / t^s\,dt$
(`lem:kernel-moments`). -/
noncomputable def kernelMomentConst (s : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), |Real.sin t| ^ s / t ^ s

private lemma norm_modelKernel_neg (u : ℝ) : ‖modelKernel (-u)‖ = ‖modelKernel u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [norm_modelKernel_eq (neg_ne_zero.mpr hu), norm_modelKernel_eq hu, mul_neg, Real.sin_neg,
      neg_div_neg_eq]

private lemma aestronglyMeasurable_norm_modelKernel_rpow (s : ℝ) :
    AEStronglyMeasurable (fun u : ℝ ↦ ‖modelKernel u‖ ^ s) volume := by
  have hm : Measurable (fun u : ℝ ↦ |Real.sin (Real.pi * u) / (Real.pi * u)| ^ s) :=
    (continuous_abs.measurable.comp ((Real.continuous_sin.measurable.comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))).pow_const s
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
  rw [norm_modelKernel_eq hu]

private lemma integrableOn_Ioi_norm_modelKernel_rpow {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun u : ℝ ↦ ‖modelKernel u‖ ^ s) (Set.Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ ‖modelKernel u‖ ^ s) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (aestronglyMeasurable_norm_modelKernel_rpow s).restrict ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
    exact Real.rpow_le_one (norm_nonneg _) (norm_modelKernel_le_one u) (by linarith)
  have h2 : IntegrableOn (fun u : ℝ ↦ ‖modelKernel u‖ ^ s) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -s) (c := 1) (by linarith) zero_lt_one).mono'
      (aestronglyMeasurable_norm_modelKernel_rpow s).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s), Real.rpow_neg hu_pos.le,
      ← Real.inv_rpow hu_pos.le, ← one_div]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (by simpa [abs_of_pos hu_pos] using norm_modelKernel_le_inv hu_pos.ne') (by linarith)
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact h1.union h2

/-- Integrability of $|K_0(u)|^s$ on $\mathbb{R}$ for $s > 1$ (`lem:kernel-moments`). -/
theorem integrable_norm_modelKernel_rpow {s : ℝ} (hs : 1 < s) :
    Integrable (fun u : ℝ ↦ ‖modelKernel u‖ ^ s) := by
  have hpos := integrableOn_Ioi_norm_modelKernel_rpow hs
  have hneg : IntegrableOn (fun u : ℝ ↦ ‖modelKernel u‖ ^ s) (Set.Iio (0 : ℝ)) := by
    have hcomp := hpos.comp_neg
    simp only [norm_modelKernel_neg, neg_Ioi, neg_zero] at hcomp
    exact hcomp
  have hunion : IntegrableOn (fun u : ℝ ↦ ‖modelKernel u‖ ^ s)
      (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) := hneg.union hpos
  have hset_eq : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
      Set.mem_singleton_iff, ← lt_or_lt_iff_ne]
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
    rw [hset_eq]
    exact ae_eq_univ.mpr (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
  exact integrableOn_univ.mp (hunion.congr_set_ae hae.symm)

/-- Moment evaluation $\int_{\mathbb{R}} |K_0(u)|^s\,du = A_s$ for $s > 1$
(`lem:kernel-moments`). -/
theorem integral_norm_modelKernel_rpow {s : ℝ} (hs : 1 < s) :
    ∫ u : ℝ, ‖modelKernel u‖ ^ s = kernelMomentConst s := by
  have hint := integrable_norm_modelKernel_rpow hs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hint.integrableOn hint.integrableOn
  have hIic : ∫ u in Set.Iic (0 : ℝ), ‖modelKernel u‖ ^ s =
      ∫ u in Set.Ioi (0 : ℝ), ‖modelKernel u‖ ^ s := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun u : ℝ ↦ ‖modelKernel u‖ ^ s)
    simpa [norm_modelKernel_neg] using h.symm
  rw [← hsplit, hIic, ← two_mul]
  have heq : ∫ u in Set.Ioi (0 : ℝ), ‖modelKernel u‖ ^ s =
      ∫ u in Set.Ioi (0 : ℝ), |Real.sin (Real.pi * u)| ^ s / (Real.pi * u) ^ s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    rw [norm_modelKernel_eq hu_pos.ne', abs_div, abs_of_pos (mul_pos Real.pi_pos hu_pos),
      Real.div_rpow (abs_nonneg _) (mul_pos Real.pi_pos hu_pos).le]
  rw [heq, integral_comp_mul_left_Ioi (fun t : ℝ ↦ |Real.sin t| ^ s / t ^ s) (0 : ℝ) Real.pi_pos,
    mul_zero, smul_eq_mul, kernelMomentConst]
  ring

/-- Positivity $A_s > 0$ for every $s > 1$ (`lem:kernel-moments`). -/
theorem kernelMomentConst_pos {s : ℝ} (hs : 1 < s) : 0 < kernelMomentConst s := by
  rw [← integral_norm_modelKernel_rpow hs]
  have hint := integrable_norm_modelKernel_rpow hs
  have hIcc_pos : 0 < ∫ u in Set.Icc (1 / 6 : ℝ) (1 / 2 : ℝ), ‖modelKernel u‖ ^ s := by
    have hlow : ∀ u ∈ Set.Icc (1 / 6 : ℝ) (1 / 2 : ℝ), (1 / Real.pi) ^ s ≤ ‖modelKernel u‖ ^ s := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      rw [norm_modelKernel_eq hu_pos.ne', abs_div, abs_of_pos (mul_pos Real.pi_pos hu_pos)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      have h1 : Real.pi / 6 ≤ Real.pi * u := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hu.1 Real.pi_pos.le
      have h2 : Real.pi * u ≤ Real.pi / 2 := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hu.2 Real.pi_pos.le
      have hsin_ge : 1 / 2 ≤ Real.sin (Real.pi * u) := by
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h1
        rwa [Real.sin_pi_div_six] at this
      have hsin_abs : 1 / 2 ≤ |Real.sin (Real.pi * u)| := hsin_ge.trans (le_abs_self _)
      calc
        1 / Real.pi = (1 / 2) / (Real.pi / 2) := by ring
        _ ≤ |Real.sin (Real.pi * u)| / (Real.pi * u) :=
          div_le_div₀ (by positivity) hsin_abs (mul_pos Real.pi_pos hu_pos) h2
    have hconst : ∫ _u in Set.Icc (1 / 6 : ℝ) (1 / 2 : ℝ), (1 / Real.pi) ^ s =
        (1 / 3 : ℝ) * (1 / Real.pi) ^ s := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num
    have hle : ∫ _u in Set.Icc (1 / 6 : ℝ) (1 / 2 : ℝ), (1 / Real.pi) ^ s ≤
        ∫ u in Set.Icc (1 / 6 : ℝ) (1 / 2 : ℝ), ‖modelKernel u‖ ^ s :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint.integrableOn
        measurableSet_Icc hlow
    have hc_pos : 0 < (1 / 3 : ℝ) * (1 / Real.pi) ^ s := by
      have : 0 < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
      positivity
    linarith
  exact hIcc_pos.trans_le (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) s))

/-- Tail bound $\int_{|u| > T} |K_0(u)|^s\,du \ll_s T^{1 - s}$ for $s > 1$ and $T \ge 1$
(`lem:kernel-moments`). -/
theorem exists_integral_norm_modelKernel_tail_le {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ∫ u in {u : ℝ | T < |u|}, ‖modelKernel u‖ ^ s ≤ C * T ^ (1 - s) := by
  refine ⟨2 / (s - 1), by positivity, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := by linarith
  have hset : {u : ℝ | T < |u|} = Set.Iio (-T) ∪ Set.Ioi T := by
    ext u
    change T < |u| ↔ u < -T ∨ T < u
    rw [lt_abs]
    constructor <;> rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) := Set.disjoint_left.mpr fun u h1 h2 ↦ by
    change u < -T at h1; change T < u at h2; linarith
  have hint := integrable_norm_modelKernel_rpow hs
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hneg : ∫ u in Set.Iio (-T), ‖modelKernel u‖ ^ s = ∫ u in Set.Ioi T, ‖modelKernel u‖ ^ s := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    have h := integral_comp_neg_Ioi T (fun u : ℝ ↦ ‖modelKernel u‖ ^ s)
    simpa [norm_modelKernel_neg] using h.symm
  rw [hneg, ← two_mul]
  have hIoi : ∫ u in Set.Ioi T, ‖modelKernel u‖ ^ s ≤ T ^ (1 - s) / (s - 1) := by
    calc
      ∫ u in Set.Ioi T, ‖modelKernel u‖ ^ s ≤ ∫ u in Set.Ioi T, u ^ (-s) := by
        refine setIntegral_mono_on hint.integrableOn
          (integrableOn_Ioi_rpow_of_lt (by linarith) hTpos) measurableSet_Ioi fun u hu ↦ ?_
        have hu_pos : 0 < u := lt_trans hTpos hu
        rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le, ← one_div]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (by simpa [abs_of_pos hu_pos] using norm_modelKernel_le_inv hu_pos.ne') (by linarith)
      _ = -T ^ (-s + 1) / (-s + 1) := integral_Ioi_rpow_of_lt (a := -s) (by linarith) hTpos
      _ = T ^ (1 - s) / (s - 1) := by
        rw [show -s + 1 = 1 - s by ring]
        field_simp [(by linarith : 1 - s ≠ 0), (by linarith : s - 1 ≠ 0)]
        ring
  linarith [mul_le_mul_of_nonneg_left hIoi zero_le_two,
    show 2 * (T ^ (1 - s) / (s - 1)) = (2 / (s - 1)) * T ^ (1 - s) by ring]

/-! ### Perturbation of $L^s$ powers: Lemma `lem:perturbation` -/

private lemma abs_rpow_sub_rpow_le {s a b : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ s - b ^ s| ≤ s * (a + b) ^ (s - 1) * |a - b| := by
  have hlt : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ^ s - x ^ s ≤ s * (x + y) ^ (s - 1) * (y - x) := by
    intro x y hx hxy
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ s) (Set.Icc x y) := fun t _ ↦
      (Real.continuousAt_rpow_const t s (Or.inr (by linarith))).continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun u : ℝ ↦ u ^ s) (s * t ^ (s - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hx ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ s) _ hxy hcont hdiff
    have hdiff_eq : y ^ s - x ^ s = s * c ^ (s - 1) * (y - x) :=
      ((eq_div_iff (sub_pos.mpr hxy).ne').mp hslope).symm
    have hc_le : c ^ (s - 1) ≤ (x + y) ^ (s - 1) :=
      Real.rpow_le_rpow (lt_of_le_of_lt hx hc.1).le (by linarith [hc.2]) (by linarith)
    rw [hdiff_eq]; gcongr
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hab.le (by linarith))),
      abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
    exact hlt ha hab
  · simp
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba.le (by linarith))),
      abs_of_pos (sub_pos.mpr hba), add_comm a b]
    exact hlt hb hba

/-- Perturbation bound $\big||w_1|^s - |w_2|^s\big| \le s(|w_1| + |w_2|)^{s-1} |w_1 - w_2|$
(`lem:perturbation`, `eq:perturbation`). -/
theorem abs_norm_rpow_sub_norm_rpow_le {s : ℝ} (hs : 1 ≤ s) (w₁ w₂ : ℂ) :
    |‖w₁‖ ^ s - ‖w₂‖ ^ s| ≤ s * (‖w₁‖ + ‖w₂‖) ^ (s - 1) * ‖w₁ - w₂‖ :=
  (abs_rpow_sub_rpow_le hs (norm_nonneg w₁) (norm_nonneg w₂)).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le w₁ w₂)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)))

/-- Alternative perturbation bound for $s > 1$ (`lem:perturbation`). -/
theorem exists_abs_norm_rpow_sub_norm_rpow_le_alt {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ w₁ w₂ : ℂ,
      |‖w₁‖ ^ s - ‖w₂‖ ^ s| ≤ C * (‖w₂‖ ^ (s - 1) + ‖w₁ - w₂‖ ^ (s - 1)) * ‖w₁ - w₂‖ := by
  refine ⟨s * (4 : ℝ) ^ (s - 1), by positivity, fun w₁ w₂ ↦ ?_⟩
  have h1 : ‖w₁‖ ≤ ‖w₂‖ + ‖w₁ - w₂‖ := by
    simpa [add_sub_cancel] using norm_add_le w₂ (w₁ - w₂)
  have hmax0 : 0 ≤ max ‖w₂‖ ‖w₁ - w₂‖ := le_trans (norm_nonneg w₂) (le_max_left ‖w₂‖ ‖w₁ - w₂‖)
  have htri4 : ‖w₁‖ + ‖w₂‖ ≤ 4 * max ‖w₂‖ ‖w₁ - w₂‖ := by
    linarith [le_max_left ‖w₂‖ ‖w₁ - w₂‖, le_max_right ‖w₂‖ ‖w₁ - w₂‖]
  have hmax : (max ‖w₂‖ ‖w₁ - w₂‖) ^ (s - 1) ≤ ‖w₂‖ ^ (s - 1) + ‖w₁ - w₂‖ ^ (s - 1) := by
    rcases le_total ‖w₂‖ ‖w₁ - w₂‖ with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg w₂) (s - 1)]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg (w₁ - w₂)) (s - 1)]
  have hpow : (‖w₁‖ + ‖w₂‖) ^ (s - 1) ≤
      (4 : ℝ) ^ (s - 1) * (‖w₂‖ ^ (s - 1) + ‖w₁ - w₂‖ ^ (s - 1)) := by
    calc
      (‖w₁‖ + ‖w₂‖) ^ (s - 1) ≤ (4 * max ‖w₂‖ ‖w₁ - w₂‖) ^ (s - 1) :=
        Real.rpow_le_rpow (by positivity) htri4 (by linarith)
      _ = (4 : ℝ) ^ (s - 1) * (max ‖w₂‖ ‖w₁ - w₂‖) ^ (s - 1) := Real.mul_rpow (by norm_num) hmax0
      _ ≤ (4 : ℝ) ^ (s - 1) * (‖w₂‖ ^ (s - 1) + ‖w₁ - w₂‖ ^ (s - 1)) := by gcongr
  calc
    |‖w₁‖ ^ s - ‖w₂‖ ^ s| ≤ s * (‖w₁‖ + ‖w₂‖) ^ (s - 1) * ‖w₁ - w₂‖ :=
      abs_norm_rpow_sub_norm_rpow_le hs.le w₁ w₂
    _ ≤ s * ((4 : ℝ) ^ (s - 1) * (‖w₂‖ ^ (s - 1) + ‖w₁ - w₂‖ ^ (s - 1))) * ‖w₁ - w₂‖ := by gcongr
    _ = s * (4 : ℝ) ^ (s - 1) * (‖w₂‖ ^ (s - 1) + ‖w₁ - w₂‖ ^ (s - 1)) * ‖w₁ - w₂‖ := by ring

/-! ### Singular series: Lemma `lem:singular-series` -/

/-- The singular series $\mathfrak{G}_s(z) = \sum_{q \ge 1} \varphi(q)\,|g_z(q)|^s$
(`lem:singular-series`). -/
noncomputable def singularSeries (s z : ℝ) : ℝ :=
  ∑' q : {q : ℕ // 1 ≤ q}, (q.1.totient : ℝ) * |localFactor z q.1| ^ s

private lemma summable_nat_rpow_neg_of_one_lt {α : ℝ} (hα : 1 < α) :
    Summable (fun q : {q : ℕ // 1 ≤ q} ↦ (q.1 : ℝ) ^ (-α)) := by
  have h := Real.summable_nat_rpow_inv.mpr hα
  refine (h.comp_injective Subtype.val_injective).congr fun q ↦ ?_
  rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]

/-- Convergence of the singular series $\mathfrak{G}_s(z)$ for $|z| \le 1$ and $s > 2$
(`lem:singular-series`). -/
theorem singularSeries_summable {z s : ℝ} (hz : |z| ≤ 1) (hs : 2 < s) :
    Summable (fun q : {q : ℕ // 1 ≤ q} ↦ (q.1.totient : ℝ) * |localFactor z q.1| ^ s) := by
  let ε : ℝ := (s - 2) / (4 * s)
  have hε0 : 0 < ε := by positivity
  obtain ⟨K, hK, hbd⟩ := exists_abs_localFactor_le hz hε0
  have hexp : 1 < -(1 + (-1 + ε) * s) := by
    have hεs : ε * s = (s - 2) / 4 := by dsimp [ε]; field_simp [(by linarith : s ≠ 0)]
    linarith
  refine ((summable_nat_rpow_neg_of_one_lt hexp).mul_left (K ^ s)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun q ↦ ?_
  have hq_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
  have hphi : (q.1.totient : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.1.totient_le
  have hpow : |localFactor z q.1| ^ s ≤ K ^ s * (q.1 : ℝ) ^ ((-1 + ε) * s) := by
    calc
      |localFactor z q.1| ^ s ≤ (K * (q.1 : ℝ) ^ (-1 + ε)) ^ s :=
        Real.rpow_le_rpow (abs_nonneg _) (hbd q.1 q.2) (by linarith)
      _ = K ^ s * (q.1 : ℝ) ^ ((-1 + ε) * s) := by
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
  calc
    (q.1.totient : ℝ) * |localFactor z q.1| ^ s
        ≤ (q.1 : ℝ) * (K ^ s * (q.1 : ℝ) ^ ((-1 + ε) * s)) :=
      mul_le_mul hphi hpow (by positivity) hq_pos.le
    _ = K ^ s * (q.1 : ℝ) ^ (-(-(1 + (-1 + ε) * s))) := by
      rw [neg_neg, Real.rpow_add hq_pos, Real.rpow_one]; ring

/-- Lower bound $\mathfrak{G}_s(z) \ge 1$ (`lem:singular-series`). -/
theorem one_le_singularSeries {z s : ℝ} (hz : |z| ≤ 1) (hs : 2 < s) :
    1 ≤ singularSeries s z := by
  have h1 := (singularSeries_summable hz hs).le_tsum ⟨1, le_rfl⟩ (fun _ _ ↦ by positivity)
  simpa [singularSeries, localFactor_one] using h1

private lemma tsum_nat_add_rpow_neg_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    ∑' m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-(1 + δ)) ≤ (N : ℝ) ^ (-δ) / δ := by
  have hsum : Summable (fun m : ℕ ↦ ((N + 1 + m : ℕ) : ℝ) ^ (-(1 + δ))) := by
    have h1 := (summable_nat_add_iff (N + 1)).mpr
      (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ))
    exact h1.congr fun m ↦ by rw [← Real.rpow_neg (Nat.cast_nonneg _), add_comm m (N + 1)]
  have hint_rpow : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 + δ))) volume a b := fun {a b} ha hab ↦
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      exact (Real.continuousAt_rpow_const t _
        (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun M ↦ ?_)
  have hstep : ∀ m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-(1 + δ)) ≤
      ∫ t in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ), t ^ (-(1 + δ)) := fun m ↦ by
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + m)
    have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hint_rpow hpos hle) fun t ht ↦
        Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hpos ht.1) ht.2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((N + m + 1 : ℕ) : ℝ) - ((N + m : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hmono
    simpa only [show N + 1 + m = N + m + 1 by omega] using hmono
  have hsum_int : ∑ m ∈ Finset.range M,
      ∫ t in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ), t ^ (-(1 + δ)) =
      ∫ t in (N : ℝ)..((N + M : ℕ) : ℝ), t ^ (-(1 + δ)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hint_rpow (by exact_mod_cast hN) (by exact_mod_cast Nat.le_add_right N M))
        (hint_rpow (by exact_mod_cast (by omega : 0 < N + M)) (by exact_mod_cast Nat.le_succ _))
  have heval : ∫ t in (N : ℝ)..((N + M : ℕ) : ℝ), t ^ (-(1 + δ)) =
      ((N : ℝ) ^ (-δ) - ((N + M : ℕ) : ℝ) ^ (-δ)) / δ := by
    rw [integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt (by exact_mod_cast hN)
      (by exact_mod_cast (by omega : 0 < N + M))⟩), show -(1 + δ) + 1 = -δ by ring]
    ring
  calc
    ∑ m ∈ Finset.range M, ((N + 1 + m : ℕ) : ℝ) ^ (-(1 + δ))
        ≤ ∑ m ∈ Finset.range M, ∫ t in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ), t ^ (-(1 + δ)) :=
      Finset.sum_le_sum fun m _ ↦ hstep m
    _ = ((N : ℝ) ^ (-δ) - ((N + M : ℕ) : ℝ) ^ (-δ)) / δ := by rw [hsum_int, heval]
    _ ≤ (N : ℝ) ^ (-δ) / δ := div_le_div_of_nonneg_right
      (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (N + M)) (-δ)]) hδ.le

/-- Truncation error bound for the singular series (`lem:singular-series`,
`eq:singular-series`), uniform in $B \ge 2/(s - 2)$. -/
theorem exists_singularSeries_trunc_approx {z s ε : ℝ} (hz0 : 0 < |z|) (hz1 : |z| < 1)
    (hs : 2 < s) (hε0 : 0 < ε) (hε1 : ε < (s - 2) / (2 * s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 / (s - 2) ≤ B → ∀ X : ℝ, 3 ≤ X →
      let L := Real.log X
      let P := L ^ B
      |∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * |localFactor z q / Real.Gamma z| ^ s -
          singularSeries s z / |Real.Gamma z| ^ s| ≤ C / L := by
  have hΓ_ne : Real.Gamma z ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ by
    rcases m with _ | m
    · simp only [Nat.cast_zero, neg_zero] at hm; exact hz0.ne' (by simp [hm])
    · have := (abs_lt.mp hz1).1; push_cast at hm; linarith
  have hΓ_pos : 0 < |Real.Gamma z| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hΓ_ne) s
  obtain ⟨K, hK, hbd⟩ := exists_abs_localFactor_le hz1.le hε0
  let δ : ℝ := (s - 2) / 2
  have hδ : 0 < δ := by positivity
  have hexp_le : 1 + (-1 + ε) * s ≤ -(1 + δ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mp hε1
    dsimp [δ]; linarith
  have hpser : Summable (fun q : ℕ ↦ (q : ℝ) ^ (-(1 + δ))) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)
  let C₁ : ℝ := (K ^ s / |Real.Gamma z| ^ s) * ((2 : ℝ) ^ δ / δ)
  refine ⟨C₁, by positivity, fun B hB X hX ↦ ?_⟩
  dsimp only
  set L := Real.log X
  set P := L ^ B
  have hL1 : 1 < L := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log X := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hN1 : 1 ≤ ⌊P⌋₊ := (Nat.one_le_floor_iff P).mpr (Real.one_lt_rpow hL1 hBpos).le
  have hsum_g := singularSeries_summable hz1.le hs
  let f : ℕ → ℝ := fun q ↦ if q = 0 then 0 else (q.totient : ℝ) * |localFactor z q| ^ s
  let eqv : ℕ ≃ {q : ℕ // 1 ≤ q} :=
    ⟨fun m ↦ ⟨m + 1, by omega⟩, fun q ↦ q.1 - 1, fun m ↦ Nat.add_sub_cancel m 1,
      fun q ↦ Subtype.ext (by have := q.2; dsimp; omega)⟩
  have hf_sum : Summable f := (summable_nat_add_iff 1).mp <|
    ((eqv.summable_iff (f := fun q : {q : ℕ // 1 ≤ q} ↦ f q.1)).mpr (hsum_g.congr fun q ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (by have := q.2; omega)).symm)).congr fun _ ↦ rfl
  have hf_tsum : ∑' q : ℕ, f q = singularSeries s z := by
    have h0 := hf_sum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, show f 0 = 0 from rfl, zero_add] at h0
    rw [← h0, singularSeries, ← eqv.tsum_eq]
    exact tsum_congr fun m ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)
  have hsplit := hf_sum.sum_add_tsum_nat_add (⌊P⌋₊ + 1)
  rw [hf_tsum] at hsplit
  have hfin : ∑ q ∈ Finset.range (⌊P⌋₊ + 1), f q =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * |localFactor z q| ^ s := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), show f 0 = 0 from rfl, zero_add,
      Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_congr rfl fun q hq ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := (Finset.mem_Icc.mp hq).1; omega
  have hdiff : ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * |localFactor z q / Real.Gamma z| ^ s -
      singularSeries s z / |Real.Gamma z| ^ s =
      -(∑' m : ℕ, f (m + (⌊P⌋₊ + 1))) / |Real.Gamma z| ^ s := by
    have hfac : ∑ q ∈ Finset.Icc 1 ⌊P⌋₊,
        (q.totient : ℝ) * |localFactor z q / Real.Gamma z| ^ s =
        (∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * |localFactor z q| ^ s) /
          |Real.Gamma z| ^ s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ ↦ by
        rw [abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _), mul_div_assoc]
    rw [hfac, ← sub_div, ← hsplit, hfin]; ring
  have hf_nonneg : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by
    dsimp [f]; split_ifs <;> positivity
  rw [hdiff, abs_div, abs_neg, abs_of_pos hΓ_pos, abs_of_nonneg (tsum_nonneg fun _ ↦ hf_nonneg _)]
  have hterm_le : ∀ m : ℕ,
      f (m + (⌊P⌋₊ + 1)) ≤ K ^ s * ((⌊P⌋₊ + 1 + m : ℕ) : ℝ) ^ (-(1 + δ)) := fun m ↦ by
    let q := m + (⌊P⌋₊ + 1)
    have hq1 : 1 ≤ q := by dsimp [q]; omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hfq : f q = (q.totient : ℝ) * |localFactor z q| ^ s :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    change f q ≤ _; rw [hfq]
    have hloc : |localFactor z q| ^ s ≤ K ^ s * (q : ℝ) ^ ((-1 + ε) * s) :=
      (Real.rpow_le_rpow (abs_nonneg _) (hbd q hq1) (by linarith)).trans_eq <| by
        rw [Real.mul_rpow hK.le (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
    calc
      (q.totient : ℝ) * |localFactor z q| ^ s
          ≤ (q : ℝ) * (K ^ s * (q : ℝ) ^ ((-1 + ε) * s)) :=
        mul_le_mul (by exact_mod_cast q.totient_le) hloc (by positivity) hq_pos.le
      _ = K ^ s * (q : ℝ) ^ (1 + (-1 + ε) * s) := by rw [Real.rpow_add hq_pos, Real.rpow_one]; ring
      _ ≤ K ^ s * (q : ℝ) ^ (-(1 + δ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) hexp_le) (by positivity)
      _ = K ^ s * ((⌊P⌋₊ + 1 + m : ℕ) : ℝ) ^ (-(1 + δ)) := by
        rw [show q = ⌊P⌋₊ + 1 + m by dsimp [q]; omega]
  have htail_sum : Summable (fun m : ℕ ↦ K ^ s * ((⌊P⌋₊ + 1 + m : ℕ) : ℝ) ^ (-(1 + δ))) :=
    (((summable_nat_add_iff (⌊P⌋₊ + 1)).mpr hpser).congr
      fun m ↦ by rw [add_comm m (⌊P⌋₊ + 1)]).mul_left _
  have hN_pow : (⌊P⌋₊ : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ δ / L := by
    have hN_ge : P / 2 ≤ (⌊P⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one P, (by exact_mod_cast hN1 : (1 : ℝ) ≤ (⌊P⌋₊ : ℝ))]
    have hPδ : P ^ (-δ) ≤ 1 / L := by
      dsimp [P]; rw [← Real.rpow_mul (by linarith), one_div, ← Real.rpow_neg_one L]
      refine Real.rpow_le_rpow_of_exponent_le hL1.le ?_
      have h2 : 2 / (s - 2) * δ = 1 := by dsimp [δ]; field_simp [(by linarith : s - 2 ≠ 0)]
      nlinarith [mul_le_mul_of_nonneg_right hB hδ.le]
    calc
      (⌊P⌋₊ : ℝ) ^ (-δ) ≤ (P / 2) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge (by linarith)
      _ = (2 : ℝ) ^ δ * P ^ (-δ) := by
        rw [Real.div_rpow (by positivity) zero_le_two, div_eq_mul_inv,
          Real.rpow_neg zero_le_two, inv_inv, mul_comm]
      _ ≤ (2 : ℝ) ^ δ * (1 / L) := mul_le_mul_of_nonneg_left hPδ (by positivity)
      _ = (2 : ℝ) ^ δ / L := by ring
  calc
    (∑' m : ℕ, f (m + (⌊P⌋₊ + 1))) / |Real.Gamma z| ^ s
        ≤ (∑' m : ℕ, K ^ s * ((⌊P⌋₊ + 1 + m : ℕ) : ℝ) ^ (-(1 + δ))) / |Real.Gamma z| ^ s :=
      div_le_div_of_nonneg_right
        (Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff (⌊P⌋₊ + 1)).mpr hf_sum) htail_sum)
        hΓ_pos.le
    _ = (K ^ s / |Real.Gamma z| ^ s) * ∑' m : ℕ, ((⌊P⌋₊ + 1 + m : ℕ) : ℝ) ^ (-(1 + δ)) := by
      rw [tsum_mul_left]; ring
    _ ≤ (K ^ s / |Real.Gamma z| ^ s) * ((⌊P⌋₊ : ℝ) ^ (-δ) / δ) :=
      mul_le_mul_of_nonneg_left (tsum_nat_add_rpow_neg_le hδ hN1) (by positivity)
    _ ≤ (K ^ s / |Real.Gamma z| ^ s) * (((2 : ℝ) ^ δ / L) / δ) := by gcongr
    _ = C₁ / L := by dsimp [C₁]; ring

/-- Uniform bound $\sum_{q \le P} \varphi(q)\,q^{(-1 + \varepsilon) s} \ll_s 1$
(`lem:singular-series`, `eq:singular-series`), with implied constant depending only on $s > 2$. -/
theorem exists_sum_totient_mul_rpow_le {s : ℝ} (hs : 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < (s - 2) / (2 * s) → ∀ P : ℝ,
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * s) ≤ C := by
  let δ : ℝ := (s - 2) / 2
  have hpser : Summable (fun q : ℕ ↦ (q : ℝ) ^ (-(1 + δ))) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using
      Real.summable_nat_rpow_inv.mpr (by dsimp [δ]; linarith : 1 < 1 + δ)
  have hCpos : 0 < ∑' q : ℕ, (q : ℝ) ^ (-(1 + δ)) := by
    have h1 := hpser.le_tsum 1 (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simp only [Nat.cast_one, Real.one_rpow] at h1; linarith
  refine ⟨∑' q : ℕ, (q : ℝ) ^ (-(1 + δ)), hCpos, fun ε _ hε1 P ↦ ?_⟩
  have hexp_le : 1 + (-1 + ε) * s ≤ -(1 + δ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)).mp hε1; dsimp [δ]; linarith
  refine (Finset.sum_le_sum fun q hq ↦ ?_).trans
    (hpser.sum_le_tsum _ (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  calc
    (q.totient : ℝ) * (q : ℝ) ^ ((-1 + ε) * s)
        ≤ (q : ℝ) * (q : ℝ) ^ ((-1 + ε) * s) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast q.totient_le) (by positivity)
    _ = (q : ℝ) ^ (1 + (-1 + ε) * s) := by rw [Real.rpow_add hq_pos, Real.rpow_one]
    _ ≤ (q : ℝ) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) hexp_le

end Papers.arxiv_2608_07198
