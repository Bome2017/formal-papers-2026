module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "Asymptotically sharp
   Hardy-Rellich inequalities on lattices", arXiv:2607.23057, https://arxiv.org/abs/2607.23057.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23057.ProbabilisticTools

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Degenerate-Weight Concentration Estimates on the Flat Torus

Small-ball probability estimates and integrability / vanishing of the degenerate-weight remainder
sequence $\delta_d = \int_{\mathbb{T}^d} (1 - \rho^{-\gamma/2})^2\,d\mu \to 0$ as $d \to \infty$
from Section 3.1 of Huang and Ye (`arXiv:2607.23057v1`).

## Main declarations

* `Papers.arxiv_2607_23057.normTorusWeight_ge_euclid_sq`: quadratic lower bound
  $\frac{2}{\pi^2 d}|x|^2 \le \rho(x)$ on $[-\pi, \pi]^d$.
* `Papers.arxiv_2607_23057.torusProbMeasure_normTorusWeight_le`: uniform small-ball measure
  bound $\mu(\{\rho \le r\}) \le (C_0 r)^{d/2}$.
* `Papers.arxiv_2607_23057.deltaSeq`, `deltaSeq_def`, `deltaSeq_apply`, `deltaSeq_nonneg`:
  the remainder sequence $\delta_d = \int_{\mathbb{T}^d} (1 - \rho^{-\gamma/2})^2\,d\mu$.
* `Papers.arxiv_2607_23057.tendsto_deltaSeq_zero`: $\lim_{d \to \infty} \delta_d = 0$ for
  every $\gamma \ge 1$.
* `Papers.arxiv_2607_23057.sq_integral_le_deltaSeq_mul`: mean-square bound
  $\big(\int_{\mathbb{T}^d} \rho^{\gamma/2}\varphi\,d\mu\big)^2 \le
  \delta_d \int_{\mathbb{T}^d} (\rho^{\gamma/2}\varphi)^2\,d\mu$ for
  $\varphi \in \dot{C}^1(\mathbb{T}^d)$.

## Source correspondence

* Quadratic lower bound on $\rho$, Euclidean small-ball bound, and $\delta_d \to 0$
  (`\eqref{vbar}`, `\eqref{new12}`): `Huang-Ye.tex` lines 424–459.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2607_23057

section SmallBall

private lemma integrable_torusProbMeasure_of_continuous {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable g (torusProbMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_torusCube_torusProbMeasure d] with x hx
  exact hC x hx

/-- **Quadratic lower bound on $\rho(x)$** (`Huang-Ye.tex` line 443): for $d \ge 1$ and
$x \in [-\pi, \pi]^d$, $\frac{2}{\pi^2 d} |x|^2 \le \rho(x)$. -/
theorem normTorusWeight_ge_euclid_sq {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ torusCube d) :
    (2 / (Real.pi ^ 2 * (d : ℝ))) * ‖x‖ ^ 2 ≤ normTorusWeight d x := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcoord : ∀ j : Fin d, (x.ofLp j) ^ 2 / Real.pi ^ 2 ≤ (Real.sin (x.ofLp j / 2)) ^ 2 := by
    intro j
    have hj : |x.ofLp j / 2| ≤ Real.pi / 2 := by
      rw [abs_div, Nat.abs_ofNat, div_le_div_iff_of_pos_right two_pos]
      exact abs_le.mpr (hx j)
    have hjord := Real.mul_abs_le_abs_sin hj
    have hrew : 2 / Real.pi * |x.ofLp j / 2| = |x.ofLp j| / Real.pi := by
      rw [abs_div, Nat.abs_ofNat]
      ring
    rw [hrew] at hjord
    have hsq := pow_le_pow_left₀ (by positivity) hjord 2
    rw [div_pow, sq_abs, sq_abs] at hsq
    exact hsq
  have hsum : ‖x‖ ^ 2 / Real.pi ^ 2 ≤ torusWeight d x := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div, torusWeight_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact hcoord j
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 / (d : ℝ) by positivity)
  rw [normTorusWeight_apply]
  refine le_trans ?_ hmul
  ring_nf
  exact le_rfl

private lemma rpow_half_le_gamma_add_one {x : ℝ} (hx : 1 / 2 ≤ x) :
    x ^ x ≤ (4 * Real.exp 2) ^ x * Real.Gamma (x + 1) := by
  have hx_pos : 0 < x := by linarith
  have hgamma : Real.Gamma (x + 1) = ∫ t in Set.Ioi (0 : ℝ), t ^ x * Real.exp (-t) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ x * Real.exp (-t)) (Set.Ioi 0) := by
    have h0 := Real.GammaIntegral_convergent (s := x + 1) (by linarith)
    refine h0.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hsub : Set.Ioc x (2 * x) ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_trans hx_pos ht.1
  have hmono_int :
      ∫ t in Set.Ioc x (2 * x), (x ^ x * Real.exp (-2 * x)) ≤
        ∫ t in Set.Ioi (0 : ℝ), t ^ x * Real.exp (-t) := by
    calc
      ∫ t in Set.Ioc x (2 * x), (x ^ x * Real.exp (-2 * x))
        ≤ ∫ t in Set.Ioc x (2 * x), t ^ x * Real.exp (-t) := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hint_Ioi.mono_set hsub) measurableSet_Ioc fun t ht ↦ ?_
          have h1 : x ^ x ≤ t ^ x := Real.rpow_le_rpow hx_pos.le ht.1.le hx_pos.le
          have h2 : Real.exp (-2 * x) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg (hx_pos.trans ht.1).le _)
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), t ^ x * Real.exp (-t) :=
          setIntegral_mono_set hint_Ioi
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
              mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
            (Eventually.of_forall hsub)
  have hconst_int :
      ∫ t in Set.Ioc x (2 * x), (x ^ x * Real.exp (-2 * x)) = x * (x ^ x * Real.exp (-2 * x)) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * x - x), smul_eq_mul]
    ring
  rw [hconst_int, ← hgamma] at hmono_int
  have hquarter : (1 / 4 : ℝ) ^ x ≤ x := by
    have h1 : (1 / 4 : ℝ) ^ x ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hx
    have h2 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have h4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    linarith
  have hpos_factor : 0 < x ^ x * Real.exp (-2 * x) :=
    mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.exp_pos _)
  have hmul_le : (1 / 4 : ℝ) ^ x * (x ^ x * Real.exp (-2 * x)) ≤ Real.Gamma (x + 1) :=
    (mul_le_mul_of_nonneg_right hquarter hpos_factor.le).trans hmono_int
  have hscale := mul_le_mul_of_nonneg_left hmul_le
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2) x)
  have hcancel :
      (4 * Real.exp 2) ^ x * ((1 / 4 : ℝ) ^ x * (x ^ x * Real.exp (-2 * x))) = x ^ x := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    calc
      (4 : ℝ) ^ x * Real.exp (2 * x) * ((1 / 4 : ℝ) ^ x * (x ^ x * Real.exp (-2 * x)))
        = ((4 : ℝ) * (1 / 4 : ℝ)) ^ x * (Real.exp (2 * x) * Real.exp (-2 * x)) * x ^ x := by
            rw [Real.mul_rpow (by norm_num) (by norm_num)]; ring
      _ = 1 ^ x * Real.exp (2 * x + -2 * x) * x ^ x := by rw [← Real.exp_add]; norm_num
      _ = x ^ x := by simp
  rwa [hcancel] at hscale

/-- **Small-ball probability bound for $\rho(x)$** (`Huang-Ye.tex` line 449): there exists
$C_0 > 0$ such that for all $d \ge 1$ and $r > 0$,
$\mu(\{x \in \mathbb{T}^d : \rho(x) \le r\}) \le (C_0 r)^{d / 2}$. -/
theorem torusProbMeasure_normTorusWeight_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (r : ℝ), 0 < r →
      (torusProbMeasure d).real {x | normTorusWeight d x ≤ r} ≤ (C₀ * r) ^ ((d : ℝ) / 2) := by
  refine ⟨Real.pi * Real.exp 2, by positivity, fun d hd r hr ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let R : ℝ := √((Real.pi ^ 2 * (d : ℝ) / 2) * r)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsub : {x : EuclideanSpace ℝ (Fin d) | normTorusWeight d x ≤ r} ∩ torusCube d ⊆
      Metric.closedBall 0 R := by
    intro x ⟨hxρ, hxc⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hquad := normTorusWeight_ge_euclid_sq hd hxc
    have hnorm_sq : ‖x‖ ^ 2 ≤ (Real.pi ^ 2 * (d : ℝ) / 2) * r := by
      have hmul := mul_le_mul_of_nonneg_left (hquad.trans hxρ)
        (show (0 : ℝ) ≤ Real.pi ^ 2 * (d : ℝ) / 2 by positivity)
      have hcancel : (Real.pi ^ 2 * (d : ℝ) / 2) * (2 / (Real.pi ^ 2 * (d : ℝ))) = 1 := by
        field_simp [Real.pi_ne_zero, hd_ne]
      linarith [show (Real.pi ^ 2 * (d : ℝ) / 2) * ((2 / (Real.pi ^ 2 * (d : ℝ))) * ‖x‖ ^ 2) =
          ‖x‖ ^ 2 by rw [← mul_assoc, hcancel, one_mul]]
    have hR_sq : R ^ 2 = (Real.pi ^ 2 * (d : ℝ) / 2) * r := Real.sq_sqrt (by positivity)
    nlinarith [norm_nonneg x, hR_pos]
  have hmeas_eq :
      (torusProbMeasure d).real {x | normTorusWeight d x ≤ r} =
        (2 * Real.pi)⁻¹ ^ d *
          volume.real ({x | normTorusWeight d x ≤ r} ∩ torusCube d) := by
    rw [torusProbMeasure_eq_smul_restrict, Measure.real, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ d),
      Measure.restrict_apply' (measurableSet_torusCube d)]
    rfl
  have hball_vol :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) =
        R ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg hR_pos.le _),
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (Real.Gamma_pos_of_pos (by positivity)).le)]
  have hmono_vol :
      volume.real ({x | normTorusWeight d x ≤ r} ∩ torusCube d) ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    measureReal_mono hsub (measure_closedBall_lt_top.ne)
  have hbound1 :
      (torusProbMeasure d).real {x | normTorusWeight d x ≤ r} ≤
        (2 * Real.pi)⁻¹ ^ d * (R ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
    rw [hmeas_eq, ← hball_vol]
    exact mul_le_mul_of_nonneg_left hmono_vol (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ d)
  have hgam := rpow_half_le_gamma_add_one (x := (d : ℝ) / 2) (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith)
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hexp_simp :
      (2 * Real.pi)⁻¹ ^ d * (R ^ d * √Real.pi ^ d) =
        ((Real.pi / 4) * r) ^ ((d : ℝ) / 2) * ((d : ℝ) / 2) ^ ((d : ℝ) / 2) := by
    have hpow_nat (y : ℝ) (hy : 0 ≤ y) : y ^ d = (y ^ 2) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast y d, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy]
      congr 1; ring
    rw [hpow_nat (2 * Real.pi)⁻¹ (by positivity), hpow_nat R hR_pos.le,
      hpow_nat √Real.pi (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      Real.sq_sqrt Real.pi_pos.le]
    have hbase1 : ((2 * Real.pi)⁻¹ ^ 2) * ((Real.pi ^ 2 * (d : ℝ) / 2) * r) * Real.pi =
        ((Real.pi / 4) * r) * ((d : ℝ) / 2) := by
      field_simp [Real.pi_ne_zero]; ring
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity), hbase1,
      Real.mul_rpow (by positivity) (by positivity)]
  calc
    (torusProbMeasure d).real {x | normTorusWeight d x ≤ r}
      ≤ (2 * Real.pi)⁻¹ ^ d * (R ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) :=
        hbound1
    _ = ((2 * Real.pi)⁻¹ ^ d * (R ^ d * √Real.pi ^ d)) / Real.Gamma ((d : ℝ) / 2 + 1) := by ring
    _ = (((Real.pi / 4) * r) ^ ((d : ℝ) / 2) * ((d : ℝ) / 2) ^ ((d : ℝ) / 2)) /
          Real.Gamma ((d : ℝ) / 2 + 1) := by rw [hexp_simp]
    _ ≤ (((Real.pi / 4) * r) ^ ((d : ℝ) / 2) *
          ((4 * Real.exp 2) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1))) /
          Real.Gamma ((d : ℝ) / 2 + 1) := by gcongr
    _ = ((Real.pi * Real.exp 2) * r) ^ ((d : ℝ) / 2) := by
        have hnum : ((Real.pi / 4) * r) ^ ((d : ℝ) / 2) *
              ((4 * Real.exp 2) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) =
            (((Real.pi / 4) * r) ^ ((d : ℝ) / 2) * (4 * Real.exp 2) ^ ((d : ℝ) / 2)) *
              Real.Gamma ((d : ℝ) / 2 + 1) := by ring
        rw [hnum, mul_div_cancel_right₀ _ hgam_pos.ne',
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring

end SmallBall

section DeltaSeq

/-- The sequence $\delta_d = \int_{\mathbb{T}^d} (1 - \rho^{-\gamma / 2})^2\,d\mu$ from
`\eqref{new12}` (`Huang-Ye.tex` line 432). -/
@[expose] noncomputable def deltaSeq (γ d : ℕ) : ℝ :=
  ∫ x, (1 - (normTorusWeight d x) ^ (-((γ : ℝ) / 2))) ^ 2 ∂torusProbMeasure d

/-- Definitional unfolding of `deltaSeq`. -/
theorem deltaSeq_def (γ d : ℕ) :
    deltaSeq γ d =
      ∫ x, (1 - (normTorusWeight d x) ^ (-((γ : ℝ) / 2))) ^ 2 ∂torusProbMeasure d :=
  rfl

/-- Pointwise evaluation of `deltaSeq`. -/
@[simp]
theorem deltaSeq_apply (γ d : ℕ) :
    deltaSeq γ d =
      ∫ x, (1 - (normTorusWeight d x) ^ (-((γ : ℝ) / 2))) ^ 2 ∂torusProbMeasure d :=
  rfl

/-- `deltaSeq γ d` is nonnegative for all `γ, d : ℕ`. -/
theorem deltaSeq_nonneg (γ d : ℕ) : 0 ≤ deltaSeq γ d :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma one_sub_rpow_neg_sq_le_of_half_le {β t : ℝ} (hβ : 0 < β) (ht : 1 / 2 ≤ t) :
    (1 - t ^ (-β)) ^ 2 ≤ (β * 2 ^ (β + 1)) ^ 2 * (1 - t) ^ 2 := by
  have hderiv : ∀ u ∈ Set.Ici (1 / 2 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ s ^ (-β)) (-β * u ^ (-β - 1)) (Set.Ici (1 / 2 : ℝ)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
    exact (Real.hasDerivAt_rpow_const (p := -β) (Or.inl hu_pos.ne')).hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ici (1 / 2 : ℝ), ‖-β * u ^ (-β - 1)‖ ≤ β * 2 ^ (β + 1) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hβ,
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    have heq : -β - 1 = -(β + 1) := by ring
    have hpow : u ^ (-β - 1) ≤ (1 / 2 : ℝ) ^ (-β - 1) := by
      rw [heq, Real.rpow_neg hu_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hu (by positivity))
    refine hpow.trans_eq ?_
    rw [heq, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by positivity), inv_inv]
  have hmvt := (convex_Ici (1 / 2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (show (1 : ℝ) ∈ Set.Ici (1 / 2 : ℝ) by norm_num) ht
  simp only [Real.one_rpow, Real.norm_eq_abs] at hmvt
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hmvt 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  linarith [show (1 - t ^ (-β)) ^ 2 = (t ^ (-β) - 1) ^ 2 by ring,
    show (1 - t) ^ 2 = (t - 1) ^ 2 by ring]

private lemma integral_one_sub_normTorusWeight_sq_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ x, (1 - normTorusWeight d x) ^ 2 ∂torusProbMeasure d ≤ (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let Y : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ -Real.cos (x.ofLp j)
  have hindep := iIndepFun_neg_cos_torusProbMeasure d
  have hmeas : ∀ j, AEMeasurable (Y j) (torusProbMeasure d) := fun j ↦
    (Real.continuous_cos.neg.comp (EuclideanSpace.proj j).continuous).measurable.aemeasurable
  have hzero : ∀ j, ∫ x, Y j x ∂torusProbMeasure d = 0 :=
    integral_neg_cos_coord_torusProbMeasure d
  have hint_prod : ∀ i j : Fin d,
      Integrable (fun x ↦ Y i x * Y j x) (torusProbMeasure d) := fun i j ↦
    integrable_torusProbMeasure_of_continuous
      ((Real.continuous_cos.neg.comp (EuclideanSpace.proj i).continuous).mul
        (Real.continuous_cos.neg.comp (EuclideanSpace.proj j).continuous))
  have hdiag : ∀ i : Fin d, ∫ x, Y i x * Y i x ∂torusProbMeasure d ≤ 1 := by
    intro i
    calc
      ∫ x, Y i x * Y i x ∂torusProbMeasure d ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ)
          ∂torusProbMeasure d := by
        refine integral_mono (hint_prod i i) (integrable_const 1) fun x ↦ ?_
        have hcos : Real.cos (x.ofLp i) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        dsimp only [Y]; nlinarith
      _ = 1 := by simp
  have hoff : ∀ i j : Fin d, i ≠ j → ∫ x, Y i x * Y j x ∂torusProbMeasure d = 0 := by
    intro i j hij
    have hij_ind : ProbabilityTheory.IndepFun (Y i) (Y j) (torusProbMeasure d) :=
      hindep.indepFun hij
    rw [hij_ind.integral_fun_mul_eq_mul_integral
      (hmeas i).aestronglyMeasurable (hmeas j).aestronglyMeasurable, hzero i, zero_mul]
  have hexp :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - normTorusWeight d x) ^ 2) =
        fun x ↦ ((d : ℝ)⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, Y i x * Y j x := by
    ext x
    have hsub : 1 - normTorusWeight d x = -((d : ℝ)⁻¹ * ∑ j : Fin d, Y j x) := by
      have havg := normTorusWeight_sub_one_eq_avg hd x
      dsimp only [Y]
      linarith
    rw [hsub, neg_sq, mul_pow, sq (∑ j : Fin d, Y j x), Finset.sum_mul_sum]
  rw [hexp, integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j)]
  simp_rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hint_prod _ j)]
  have hsum_le :
      (∑ i : Fin d, ∑ j : Fin d, ∫ x, Y i x * Y j x ∂torusProbMeasure d) ≤ (d : ℝ) := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, ∫ x, Y i x * Y j x ∂torusProbMeasure d)
        = ∑ i : Fin d, ∫ x, Y i x * Y i x ∂torusProbMeasure d := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji; exact hoff i j hji.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
      _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (d : ℝ) := by simp
  calc
    ((d : ℝ)⁻¹) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ∫ x, Y i x * Y j x ∂torusProbMeasure d
      ≤ ((d : ℝ)⁻¹) ^ 2 * (d : ℝ) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (d : ℝ)⁻¹ := by field_simp [hd_ne]

private lemma ae_pos_normTorusWeight {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂torusProbMeasure d, 0 < normTorusWeight d x := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hzero_meas : torusProbMeasure d ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [torusProbMeasure_eq_smul_restrict, smul_apply, smul_eq_mul,
      Measure.restrict_apply' (measurableSet_torusCube d)]
    have hsub : ({0} : Set (EuclideanSpace ℝ (Fin d))) ∩ torusCube d ⊆
        Metric.closedBall 0 0 := fun x hx ↦ by
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at hx
      simp [hx.1]
    have hvol0 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 0) = 0 := by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
      simp [Nat.ne_of_gt hd]
    rw [measure_mono_null hsub hvol0, mul_zero]
  filter_upwards [ae_mem_torusCube_torusProbMeasure d, compl_mem_ae_iff.mpr hzero_meas]
    with x hxc hx0
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hpos_coeff : 0 < 2 / (Real.pi ^ 2 * (d : ℝ)) := by positivity
  exact lt_of_lt_of_le (mul_pos hpos_coeff (sq_pos_of_pos hnorm_pos))
    (normTorusWeight_ge_euclid_sq hd hxc)

private lemma torusProbMeasure_normTorusWeight_lt_half_le {d : ℕ} (hd : 1 ≤ d) :
    (torusProbMeasure d).real {x | normTorusWeight d x < 1 / 2} ≤
      2 * Real.exp (-(d : ℝ) / 8) := by
  let Y : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ -Real.cos (x.ofLp j)
  have h_meas : ∀ j, AEMeasurable (Y j) (torusProbMeasure d) := fun j ↦
    (Real.continuous_cos.neg.comp (EuclideanSpace.proj j).continuous).measurable.aemeasurable
  have h_zero : ∀ j, ∫ x, Y j x ∂torusProbMeasure d = 0 :=
    integral_neg_cos_coord_torusProbMeasure d
  have h_bdd : ∀ j, ∀ᵐ x ∂torusProbMeasure d, Y j x ∈ Set.Icc (-1) 1 := fun j ↦
    .of_forall fun x ↦
      ⟨neg_le_neg (Real.cos_le_one _), by linarith [Real.neg_one_le_cos (x.ofLp j)]⟩
  have htail := hoeffding_tail_avg hd (by norm_num : (-1 : ℝ) < 1)
    (iIndepFun_neg_cos_torusProbMeasure d) h_meas h_zero h_bdd (by norm_num : (0 : ℝ) < 1 / 2)
  have hexp_eq : -2 * (d : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - -1) ^ 2 = -(d : ℝ) / 8 := by ring
  rw [hexp_eq] at htail
  refine (measureReal_mono fun x hx ↦ ?_).trans htail
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [← normTorusWeight_sub_one_eq_avg hd x, le_abs]
  right; linarith

private def dyadicShell (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (1 / 2 : ℝ) ^ (k + 2) ≤ normTorusWeight d x ∧
    normTorusWeight d x < (1 / 2 : ℝ) ^ (k + 1)}

private lemma measurableSet_dyadicShell (d k : ℕ) : MeasurableSet (dyadicShell d k) :=
  (measurableSet_Ici.preimage (contDiff_normTorusWeight d 0).continuous.measurable).inter
    (measurableSet_Iio.preimage (contDiff_normTorusWeight d 0).continuous.measurable)

private lemma pairwise_disjoint_dyadicShell (d : ℕ) :
    Pairwise fun k₁ k₂ ↦ Disjoint (dyadicShell d k₁) (dyadicShell d k₂) := by
  intro k₁ k₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have hpow : (1 / 2 : ℝ) ^ (k₂ + 1) ≤ (1 / 2 : ℝ) ^ (k₁ + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hx1.1, hx2.2]
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    have hpow : (1 / 2 : ℝ) ^ (k₁ + 1) ≤ (1 / 2 : ℝ) ^ (k₂ + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hx2.1, hx1.2]

private lemma iUnion_dyadicShell (d : ℕ) :
    (⋃ k : ℕ, dyadicShell d k) =
      {x : EuclideanSpace ℝ (Fin d) | 0 < normTorusWeight d x ∧ normTorusWeight d x < 1 / 2} := by
  ext x
  simp only [Set.mem_iUnion, dyadicShell, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hlo, hhi⟩
    have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pow_succ']
      linarith
    exact ⟨lt_of_lt_of_le (by positivity) hlo, lt_of_lt_of_le hhi hle⟩
  · rintro ⟨hpos, hlt⟩
    have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 2) ≤ normTorusWeight d x := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.1 ht).2 (normTorusWeight d x) hpos)
      exact ⟨N, (hN (N + 2) (by omega)).le⟩
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hfind : Nat.find hex with
    | zero => simpa using hlt
    | succ m =>
      have hlt_find : m < Nat.find hex := by omega
      have hnot := Nat.find_min hex hlt_find
      push Not at hnot
      exact hnot

private lemma integrand_le_dyadicShell {γ d k : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ dyadicShell d k) :
    (1 - (normTorusWeight d x) ^ (-((γ : ℝ) / 2))) ^ 2 ≤ ((2 : ℝ) ^ γ) ^ (k + 2) := by
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · simp [one_pow]
  · let β : ℝ := (γ : ℝ) / 2
    have hβ : 0 < β := by dsimp only [β]; positivity
    have hx_pos : 0 < normTorusWeight d x := lt_of_lt_of_le (by positivity) hx.1
    have hx_le_one : normTorusWeight d x ≤ 1 := by
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith [hx.2]
    have hrpow_ge_one : 1 ≤ (normTorusWeight d x) ^ (-β) := by
      rw [Real.rpow_neg hx_pos.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hx_pos _)).mpr
        (Real.rpow_le_one hx_pos.le hx_le_one hβ.le)
    have hrpow_le : (normTorusWeight d x) ^ (-β) ≤ ((1 / 2 : ℝ) ^ (k + 2)) ^ (-β) := by
      rw [Real.rpow_neg hx_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hx.1 hβ.le)
    have hbase_eq : (((1 / 2 : ℝ) ^ (k + 2)) ^ (-β)) ^ 2 = ((2 : ℝ) ^ γ) ^ (k + 2) := by
      have h1 : (1 / 2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) := by
        rw [one_div, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
      rw [h1, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num),
        show -((k + 2 : ℕ) : ℝ) * (-β) * (2 : ℕ) = (γ : ℝ) * ((k + 2 : ℕ) : ℝ) by
          dsimp only [β]; ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
    have habs_le : |1 - (normTorusWeight d x) ^ (-β)| ≤ ((1 / 2 : ℝ) ^ (k + 2)) ^ (-β) := by
      rw [abs_of_nonpos (by linarith), neg_sub]
      linarith
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans_eq hbase_eq

private lemma tail_dyadicShell_bound {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hball : ∀ (d : ℕ), 1 ≤ d → ∀ (r : ℝ), 0 < r →
      (torusProbMeasure d).real {x | normTorusWeight d x ≤ r} ≤ (C₀ * r) ^ ((d : ℝ) / 2))
    {M γ d : ℕ} (hM : C₀ * (1 / 2 : ℝ) ^ (M + 1) ≤ 1 / 2) (hd : 2 * γ + 1 ≤ d) (m : ℕ) :
    ((2 : ℝ) ^ γ) ^ (m + M + 2) * (torusProbMeasure d).real (dyadicShell d (m + M)) ≤
      (((2 : ℝ) ^ γ) ^ (M + 2) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ m) *
        (1 / 2 : ℝ) ^ ((d : ℝ) / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hmeas_le :
      (torusProbMeasure d).real (dyadicShell d (m + M)) ≤
        (C₀ * (1 / 2 : ℝ) ^ (m + M + 1)) ^ ((d : ℝ) / 2) :=
    (measureReal_mono fun _ (hx : _ ∈ dyadicShell d _) ↦ hx.2.le).trans
      (hball d hd1 _ (by positivity))
  have hbase_le : C₀ * (1 / 2 : ℝ) ^ (m + M + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    have hsplit : C₀ * (1 / 2 : ℝ) ^ (m + M + 1) =
        (C₀ * (1 / 2 : ℝ) ^ (M + 1)) * (1 / 2 : ℝ) ^ m := by
      rw [show m + M + 1 = (M + 1) + m by omega, pow_add]; ring
    have hrhs : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [show m + 1 = 1 + m by omega, pow_add, pow_one]
    rw [hsplit, hrhs]
    exact mul_le_mul_of_nonneg_right hM (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m)
  have hC0_pos : 0 ≤ C₀ * (1 / 2 : ℝ) ^ (m + M + 1) :=
    mul_nonneg hC₀ (pow_nonneg (by norm_num) _)
  have hd_half : (γ : ℝ) + 1 / 2 ≤ (d : ℝ) / 2 := by
    have : (2 * (γ : ℝ) + 1) ≤ d := by exact_mod_cast hd
    linarith
  have hrpow_le :
      (C₀ * (1 / 2 : ℝ) ^ (m + M + 1)) ^ ((d : ℝ) / 2) ≤
        (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * ((1 / 2 : ℝ) ^ ((γ : ℝ) + 1 / 2)) ^ m := by
    calc
      (C₀ * (1 / 2 : ℝ) ^ (m + M + 1)) ^ ((d : ℝ) / 2)
        ≤ ((1 / 2 : ℝ) ^ (m + 1)) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow hC0_pos hbase_le (by positivity)
      _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) ^ ((d : ℝ) / 2) := by rw [pow_succ']
      _ = (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * ((1 / 2 : ℝ) ^ m) ^ ((d : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) m)
      _ ≤ (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * ((1 / 2 : ℝ) ^ m) ^ ((γ : ℝ) + 1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
          exact Real.rpow_le_rpow_of_exponent_ge (pow_pos (by norm_num) m)
            (pow_le_one₀ (by norm_num) (by norm_num)) hd_half
      _ = (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * ((1 / 2 : ℝ) ^ ((γ : ℝ) + 1 / 2)) ^ m := by
          congr 1
          rw [← Real.rpow_natCast (1 / 2 : ℝ) m, ← Real.rpow_mul (by norm_num),
            mul_comm (m : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hgeom_eq :
      ((2 : ℝ) ^ γ) ^ m * ((1 / 2 : ℝ) ^ ((γ : ℝ) + 1 / 2)) ^ m =
        ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ m := by
    rw [← mul_pow]
    congr 1
    have h12 : (1 / 2 : ℝ) ^ ((γ : ℝ) + 1 / 2) = (2 : ℝ) ^ (-((γ : ℝ) + 1 / 2)) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    have h12b : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    rw [h12, h12b, ← Real.rpow_natCast (2 : ℝ) γ, ← Real.rpow_add two_pos]
    congr 1; ring
  calc
    ((2 : ℝ) ^ γ) ^ (m + M + 2) * (torusProbMeasure d).real (dyadicShell d (m + M))
      ≤ ((2 : ℝ) ^ γ) ^ (m + M + 2) *
          ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) * ((1 / 2 : ℝ) ^ ((γ : ℝ) + 1 / 2)) ^ m) :=
        mul_le_mul_of_nonneg_left (hmeas_le.trans hrpow_le) (by positivity)
    _ = ((2 : ℝ) ^ γ) ^ (M + 2) *
          (((2 : ℝ) ^ γ) ^ m * ((1 / 2 : ℝ) ^ ((γ : ℝ) + 1 / 2)) ^ m) *
          (1 / 2 : ℝ) ^ ((d : ℝ) / 2) := by
        rw [show m + M + 2 = (M + 2) + m by omega, pow_add]; ring
    _ = (((2 : ℝ) ^ γ) ^ (M + 2) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ m) *
          (1 / 2 : ℝ) ^ ((d : ℝ) / 2) := by
        rw [hgeom_eq]

private lemma integrable_and_deltaSeq_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hball : ∀ (d : ℕ), 1 ≤ d → ∀ (r : ℝ), 0 < r →
      (torusProbMeasure d).real {x | normTorusWeight d x ≤ r} ≤ (C₀ * r) ^ ((d : ℝ) / 2))
    {M : ℕ} (hM : C₀ * (1 / 2 : ℝ) ^ (M + 1) ≤ 1 / 2)
    {γ d : ℕ} (hγ : 1 ≤ γ) (hd : 2 * γ + 1 ≤ d) :
    Integrable (fun x ↦ (1 - (normTorusWeight d x) ^ (-((γ : ℝ) / 2))) ^ 2)
      (torusProbMeasure d) ∧
    deltaSeq γ d ≤
      (((γ : ℝ) / 2) * 2 ^ ((γ : ℝ) / 2 + 1)) ^ 2 * (d : ℝ)⁻¹ +
        ((∑ k ∈ Finset.range M, ((2 : ℝ) ^ γ) ^ (k + 2)) * 2) * Real.exp (-(d : ℝ) / 8) +
        (((2 : ℝ) ^ γ) ^ (M + 2) * (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹) *
          (1 / 2 : ℝ) ^ ((d : ℝ) / 2) := by
  have hd1 : 1 ≤ d := by omega
  let β : ℝ := (γ : ℝ) / 2
  have hβ : 0 < β := by dsimp only [β]; positivity
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 - (normTorusWeight d x) ^ (-β)) ^ 2
  have hf_meas : Measurable f :=
    (measurable_const.sub ((contDiff_normTorusWeight d 0).continuous.measurable.pow_const
      (-β))).pow_const 2
  let S_hi : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 / 2 ≤ normTorusWeight d x}
  have hS_hi_meas : MeasurableSet S_hi :=
    measurableSet_Ici.preimage (contDiff_normTorusWeight d 0).continuous.measurable
  have hdisj_hi : Disjoint S_hi (⋃ k : ℕ, dyadicShell d k) := by
    rw [iUnion_dyadicShell, Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt.mpr hx1 hx2.2
  have hae_cover : ∀ᵐ x ∂torusProbMeasure d, x ∈ S_hi ∪ ⋃ k : ℕ, dyadicShell d k := by
    filter_upwards [ae_pos_normTorusWeight hd1] with x hx
    rw [Set.mem_union, iUnion_dyadicShell]
    rcases le_or_gt (1 / 2 : ℝ) (normTorusWeight d x) with hge | hlt
    · exact Or.inl hge
    · exact Or.inr ⟨hx, hlt⟩
  have hlint_split :
      ∫⁻ x, ENNReal.ofReal (f x) ∂torusProbMeasure d =
        (∫⁻ x in S_hi, ENNReal.ofReal (f x) ∂torusProbMeasure d) +
          ∑' k : ℕ, ∫⁻ x in dyadicShell d k, ENNReal.ofReal (f x) ∂torusProbMeasure d := by
    have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂torusProbMeasure d =
        ∫⁻ x in S_hi ∪ ⋃ k : ℕ, dyadicShell d k, ENNReal.ofReal (f x) ∂torusProbMeasure d := by
      rw [← setLIntegral_univ]
      exact (setLIntegral_congr (ae_eq_univ.mpr hae_cover)).symm
    rw [h1, lintegral_union (MeasurableSet.iUnion (measurableSet_dyadicShell d)) hdisj_hi,
      lintegral_iUnion (measurableSet_dyadicShell d) (pairwise_disjoint_dyadicShell d)]
  let K_hi : ℝ := (β * 2 ^ (β + 1)) ^ 2
  have hhi_bound :
      ∫⁻ x in S_hi, ENNReal.ofReal (f x) ∂torusProbMeasure d ≤
        ENNReal.ofReal (K_hi * (d : ℝ)⁻¹) := by
    have hint_quad : Integrable (fun x ↦ K_hi * (1 - normTorusWeight d x) ^ 2)
        (torusProbMeasure d) :=
      integrable_torusProbMeasure_of_continuous
        (((continuous_const.sub (contDiff_normTorusWeight d 0).continuous).pow 2).const_mul K_hi)
    calc
      ∫⁻ x in S_hi, ENNReal.ofReal (f x) ∂torusProbMeasure d
        ≤ ∫⁻ x in S_hi, ENNReal.ofReal (K_hi * (1 - normTorusWeight d x) ^ 2)
            ∂torusProbMeasure d :=
          setLIntegral_mono' hS_hi_meas fun _ hx ↦
            ENNReal.ofReal_le_ofReal (one_sub_rpow_neg_sq_le_of_half_le hβ hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (K_hi * (1 - normTorusWeight d x) ^ 2)
            ∂torusProbMeasure d :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ x, K_hi * (1 - normTorusWeight d x) ^ 2 ∂torusProbMeasure d) :=
          (ofReal_integral_eq_lintegral_ofReal hint_quad
            (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal (K_hi * (d : ℝ)⁻¹) := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (integral_one_sub_normTorusWeight_sq_le hd1) (sq_nonneg _))
  have hEk_lint : ∀ k : ℕ,
      ∫⁻ x in dyadicShell d k, ENNReal.ofReal (f x) ∂torusProbMeasure d ≤
        ENNReal.ofReal (((2 : ℝ) ^ γ) ^ (k + 2) * (torusProbMeasure d).real (dyadicShell d k)) := by
    intro k
    calc
      ∫⁻ x in dyadicShell d k, ENNReal.ofReal (f x) ∂torusProbMeasure d
        ≤ ∫⁻ _ in dyadicShell d k, ENNReal.ofReal (((2 : ℝ) ^ γ) ^ (k + 2))
            ∂torusProbMeasure d :=
          setLIntegral_mono' (measurableSet_dyadicShell d k) fun _ hx ↦
            ENNReal.ofReal_le_ofReal (integrand_le_dyadicShell hx)
      _ = ENNReal.ofReal (((2 : ℝ) ^ γ) ^ (k + 2)) * torusProbMeasure d (dyadicShell d k) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal
            (((2 : ℝ) ^ γ) ^ (k + 2) * (torusProbMeasure d).real (dyadicShell d k)) := by
          rw [ENNReal.ofReal_mul (by positivity), Measure.real,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let r₀ : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hr₀_nn : 0 ≤ r₀ := Real.rpow_nonneg (by norm_num) _
  have hr₀_lt : r₀ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let K_fin : ℝ := (∑ k ∈ Finset.range M, ((2 : ℝ) ^ γ) ^ (k + 2)) * 2
  let K_tail : ℝ := ((2 : ℝ) ^ γ) ^ (M + 2) * (1 - r₀)⁻¹
  let bR : ℕ → ℝ := fun k ↦ ((2 : ℝ) ^ γ) ^ (k + 2) * (torusProbMeasure d).real (dyadicShell d k)
  let uR : ℕ → ℝ := fun k ↦
    if k < M then ((2 : ℝ) ^ γ) ^ (k + 2) * (2 * Real.exp (-(d : ℝ) / 8))
    else (((2 : ℝ) ^ γ) ^ (M + 2) * r₀ ^ (k - M)) * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)
  have hb_nn : ∀ k, 0 ≤ bR k := fun k ↦ mul_nonneg (by positivity) measureReal_nonneg
  have hbu : ∀ k : ℕ, bR k ≤ uR k := by
    intro k
    by_cases hk : k < M
    · have hle : uR k = ((2 : ℝ) ^ γ) ^ (k + 2) * (2 * Real.exp (-(d : ℝ) / 8)) := by
        simp [uR, hk]
      rw [hle]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : dyadicShell d k ⊆ {x | normTorusWeight d x < 1 / 2} := fun x hx ↦ by
        have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
          rw [pow_succ']
          have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)
          linarith
        exact lt_of_lt_of_le hx.2 hpow
      exact (measureReal_mono hsub).trans (torusProbMeasure_normTorusWeight_lt_half_le hd1)
    · have hle : uR k =
          (((2 : ℝ) ^ γ) ^ (M + 2) * r₀ ^ (k - M)) * (1 / 2 : ℝ) ^ ((d : ℝ) / 2) := by
        simp [uR, hk]
      rw [hle]
      have hkm : k = (k - M) + M := (Nat.sub_add_cancel (Nat.le_of_not_lt hk)).symm
      have ht := tail_dyadicShell_bound hC₀ hball hM hd (k - M)
      simpa only [← hkm] using ht
  have hu_summ_tail : Summable (fun m : ℕ ↦ uR (m + M)) := by
    have hEq : (fun m : ℕ ↦ uR (m + M)) =
        fun m : ℕ ↦ (((2 : ℝ) ^ γ) ^ (M + 2) * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)) * r₀ ^ m := by
      ext m
      have hnot : ¬ (m + M < M) := by omega
      simp [uR, hnot]
      ring
    rw [hEq]
    exact (summable_geometric_of_lt_one hr₀_nn hr₀_lt).mul_left _
  have hu_summ : Summable uR := (summable_nat_add_iff M).mp hu_summ_tail
  have hb_summ : Summable bR := hu_summ.of_nonneg_of_le hb_nn hbu
  have hsum_Ek :
      (∑' k : ℕ, ∫⁻ x in dyadicShell d k, ENNReal.ofReal (f x) ∂torusProbMeasure d) ≤
        ENNReal.ofReal (K_fin * Real.exp (-(d : ℝ) / 8) +
          K_tail * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)) := by
    let b : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (bR k)
    have hb_nnreal : Summable b := hb_summ.toNNReal
    have h1 : (∑' k : ℕ, ∫⁻ x in dyadicShell d k, ENNReal.ofReal (f x) ∂torusProbMeasure d) ≤
        ∑' k : ℕ, (b k : ℝ≥0∞) := by
      refine tsum_le_tsum (fun k ↦ (hEk_lint k).trans_eq ?_)
      change ENNReal.ofReal (bR k) = ((b k : ℝ≥0) : ℝ≥0∞)
      rw [ENNReal.ofReal_eq_coe_nnreal (hb_nn k)]
      congr 1
      apply NNReal.coe_injective
      exact (Real.coe_toNNReal (bR k) (hb_nn k)).symm
    have h2 : (∑' k : ℕ, (b k : ℝ≥0∞)) = ((∑' k : ℕ, b k : ℝ≥0) : ℝ≥0∞) :=
      (ENNReal.coe_tsum hb_nnreal).symm
    have h3 : ((∑' k : ℕ, b k : ℝ≥0) : ℝ) ≤ ∑' k : ℕ, uR k := by
      have hcoe : ((∑' k : ℕ, b k : ℝ≥0) : ℝ) = ∑' k : ℕ, bR k := by
        rw [NNReal.coe_tsum]
        exact tsum_congr fun k ↦ Real.coe_toNNReal (bR k) (hb_nn k)
      rw [hcoe]
      exact hb_summ.tsum_le_tsum hbu hu_summ
    have h4 : (∑' k : ℕ, uR k) =
        K_fin * Real.exp (-(d : ℝ) / 8) + K_tail * (1 / 2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← hu_summ.sum_add_tsum_nat_add M]
      congr 1
      · have hfin_eq : ∀ k ∈ Finset.range M,
            uR k = ((2 : ℝ) ^ γ) ^ (k + 2) * (2 * Real.exp (-(d : ℝ) / 8)) := by
          intro k hk
          have hlt := Finset.mem_range.mp hk
          simp [uR, hlt]
        rw [Finset.sum_congr rfl hfin_eq, ← Finset.sum_mul]
        dsimp only [K_fin]; ring
      · have htail_eq : (fun m : ℕ ↦ uR (m + M)) =
            fun m : ℕ ↦ (((2 : ℝ) ^ γ) ^ (M + 2) * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)) * r₀ ^ m := by
          ext m
          have hnot : ¬ (m + M < M) := by omega
          simp [uR, hnot]
          ring
        rw [htail_eq, tsum_mul_left, tsum_geometric_of_lt_one hr₀_nn hr₀_lt]
        dsimp only [K_tail]; ring
    calc
      (∑' k : ℕ, ∫⁻ x in dyadicShell d k, ENNReal.ofReal (f x) ∂torusProbMeasure d)
        ≤ ((∑' k : ℕ, b k : ℝ≥0) : ℝ≥0∞) := h1.trans_eq h2
      _ = ENNReal.ofReal ((∑' k : ℕ, b k : ℝ≥0) : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (∑' k : ℕ, uR k) := ENNReal.ofReal_le_ofReal h3
      _ = ENNReal.ofReal (K_fin * Real.exp (-(d : ℝ) / 8) +
            K_tail * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)) := by rw [h4]
  have hlint_total :
      ∫⁻ x, ENNReal.ofReal (f x) ∂torusProbMeasure d ≤
        ENNReal.ofReal (K_hi * (d : ℝ)⁻¹ + K_fin * Real.exp (-(d : ℝ) / 8) +
          K_tail * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)) := by
    rw [hlint_split, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hhi_bound hsum_Ek
  have hf_int : Integrable f (torusProbMeasure d) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    have henorm : (fun x ↦ (‖f x‖ₑ : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (f x) := by
      ext x; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [hasFiniteIntegral_def, henorm]
    exact lt_of_le_of_lt hlint_total ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  have hreal_eq : ENNReal.ofReal (deltaSeq γ d) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂torusProbMeasure d :=
    ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun _ ↦ sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hreal_eq]
  exact hlint_total

private lemma exists_C0_and_M :
    ∃ (C₀ : ℝ) (M : ℕ), 0 ≤ C₀ ∧
      (∀ (d : ℕ), 1 ≤ d → ∀ (r : ℝ), 0 < r →
        (torusProbMeasure d).real {x | normTorusWeight d x ≤ r} ≤ (C₀ * r) ^ ((d : ℝ) / 2)) ∧
      C₀ * (1 / 2 : ℝ) ^ (M + 1) ≤ 1 / 2 := by
  obtain ⟨C₀, hC₀, hball⟩ := torusProbMeasure_normTorusWeight_le
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 (ht.const_mul C₀)).2 (1 / 2) (by norm_num))
  exact ⟨C₀, N, hC₀.le, hball, (hN (N + 1) (by omega)).le⟩

/-- **Convergence $\delta_d \to 0$** (`\eqref{vbar}`, `Huang-Ye.tex` lines 425–459): for every
$\gamma \ge 1$, $\lim_{d \to \infty} \delta_d = 0$. -/
theorem tendsto_deltaSeq_zero (γ : ℕ) (hγ : 1 ≤ γ) :
    Tendsto (deltaSeq γ) atTop (𝓝 0) := by
  obtain ⟨C₀, M, hC₀, hball, hM⟩ := exists_C0_and_M
  let K₁ : ℝ := (((γ : ℝ) / 2) * 2 ^ ((γ : ℝ) / 2 + 1)) ^ 2
  let K₂ : ℝ := (∑ k ∈ Finset.range M, ((2 : ℝ) ^ γ) ^ (k + 2)) * 2
  let K₃ : ℝ := ((2 : ℝ) ^ γ) ^ (M + 2) * (1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹
  have hlim1 : Tendsto (fun d : ℕ ↦ K₁ * (d : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul K₁
  have hlim2 : Tendsto (fun d : ℕ ↦ K₂ * Real.exp (-(d : ℝ) / 8)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun d : ℕ ↦ -(d : ℝ) / 8) atTop atBot :=
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul K₂
  have hlim3 : Tendsto (fun d : ℕ ↦ K₃ * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
    have hrew : (fun d : ℕ ↦ K₃ * (1 / 2 : ℝ) ^ ((d : ℝ) / 2)) =
        fun d : ℕ ↦ K₃ * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ d := by
      ext d
      congr 1
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))).const_mul K₃
  have hlim_sum :
      Tendsto (fun d : ℕ ↦
        K₁ * (d : ℝ)⁻¹ + K₂ * Real.exp (-(d : ℝ) / 8) + K₃ * (1 / 2 : ℝ) ^ ((d : ℝ) / 2))
        atTop (𝓝 0) := by
    simpa using (hlim1.add hlim2).add hlim3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (.of_forall fun d ↦ deltaSeq_nonneg γ d) ?_
  rw [eventually_atTop]
  exact ⟨2 * γ + 1, fun d hd ↦ (integrable_and_deltaSeq_le hC₀ hball hM hγ hd).2⟩

private lemma sq_integral_mul_le_mul_sq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hA2 : Integrable (fun x ↦ A x ^ 2) μ)
    (hB2 : Integrable (fun x ↦ B x ^ 2) μ) (hAB : Integrable (fun x ↦ A x * B x) μ) :
    (∫ x, A x * B x ∂μ) ^ 2 ≤ (∫ x, A x ^ 2 ∂μ) * (∫ x, B x ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * (∫ x, A x ^ 2 ∂μ) + 2 * t * (∫ x, A x * B x ∂μ) + (∫ x, B x ^ 2 ∂μ) := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * A x + B x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hint1 : ∫ x, (t * A x + B x) ^ 2 ∂μ =
        t ^ 2 * ∫ x, A x ^ 2 ∂μ + 2 * t * ∫ x, A x * B x ∂μ + ∫ x, B x ^ 2 ∂μ := by
      calc
        ∫ x, (t * A x + B x) ^ 2 ∂μ
          = ∫ x, (t ^ 2 * A x ^ 2 + (2 * t * (A x * B x) + B x ^ 2)) ∂μ := by
              congr 1; ext x; ring
        _ = (∫ x, t ^ 2 * A x ^ 2 ∂μ) + ∫ x, (2 * t * (A x * B x) + B x ^ 2) ∂μ :=
              integral_add (hA2.const_mul _) ((hAB.const_mul _).add hB2)
        _ = t ^ 2 * (∫ x, A x ^ 2 ∂μ) +
              ((∫ x, 2 * t * (A x * B x) ∂μ) + ∫ x, B x ^ 2 ∂μ) := by
              rw [integral_const_mul, integral_add (hAB.const_mul _) hB2]
        _ = t ^ 2 * (∫ x, A x ^ 2 ∂μ) + 2 * t * (∫ x, A x * B x ∂μ) + ∫ x, B x ^ 2 ∂μ := by
              rw [integral_const_mul]; ring
    linarith
  have ha_nn : 0 ≤ ∫ x, A x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [← ha0, zero_mul]
    by_contra hlt
    push Not at hlt
    have h1 := hquad (-(∫ x, B x ^ 2 ∂μ + 1) / (2 * ∫ x, A x * B x ∂μ))
    rw [← ha0, mul_zero, zero_add] at h1
    have hne : ∫ x, A x * B x ∂μ ≠ 0 := by
      intro h0; rw [h0] at hlt; simp at hlt
    have hcancel :
        2 * (-(∫ x, B x ^ 2 ∂μ + 1) / (2 * ∫ x, A x * B x ∂μ)) * (∫ x, A x * B x ∂μ) =
          -(∫ x, B x ^ 2 ∂μ + 1) := by
      field_simp [hne]
    linarith
  · have hdisc := hquad (-(∫ x, A x * B x ∂μ) / (∫ x, A x ^ 2 ∂μ))
    have hsimp :
        (-(∫ x, A x * B x ∂μ) / (∫ x, A x ^ 2 ∂μ)) ^ 2 * (∫ x, A x ^ 2 ∂μ) +
          2 * (-(∫ x, A x * B x ∂μ) / (∫ x, A x ^ 2 ∂μ)) * (∫ x, A x * B x ∂μ) +
          (∫ x, B x ^ 2 ∂μ) =
        ((∫ x, A x ^ 2 ∂μ) * (∫ x, B x ^ 2 ∂μ) - (∫ x, A x * B x ∂μ) ^ 2) /
          (∫ x, A x ^ 2 ∂μ) := by
      field_simp [ha_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hdisc
    rcases hdisc with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- **Mean-square bound via $\delta_d$** (`\eqref{vbar}`, `\eqref{new12}`, `Huang-Ye.tex`
lines 426–433): for $\gamma \ge 1$, $d \ge 2\gamma + 1$, and $\varphi \in \dot{C}^1(\mathbb{T}^d)$,
letting $v = \rho^{\gamma/2} \varphi$,
$\big(\int_{\mathbb{T}^d} v\,d\mu\big)^2 \le \delta_d \int_{\mathbb{T}^d} v^2\,d\mu$. -/
theorem sq_integral_le_deltaSeq_mul {γ d : ℕ} (hγ : 1 ≤ γ) (hd : 2 * γ + 1 ≤ d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsZeroMeanTorusSmooth d 1 φ) :
    (∫ x, (normTorusWeight d x) ^ ((γ : ℝ) / 2) * φ x ∂torusProbMeasure d) ^ 2 ≤
      deltaSeq γ d *
        ∫ x, ((normTorusWeight d x) ^ ((γ : ℝ) / 2) * φ x) ^ 2 ∂torusProbMeasure d := by
  have hd1 : 1 ≤ d := by omega
  let β : ℝ := (γ : ℝ) / 2
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨_, _, hC₀, hball, hM⟩ := exists_C0_and_M
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 - (normTorusWeight d x) ^ (-β)
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (normTorusWeight d x) ^ β * φ x
  have hA2 : Integrable (fun x ↦ A x ^ 2) (torusProbMeasure d) :=
    (integrable_and_deltaSeq_le hC₀ hball hM hγ hd).1
  have hv_cont : Continuous v :=
    ((contDiff_normTorusWeight d 0).continuous.rpow_const fun _ ↦ Or.inr hβ.le).mul
      hφ.1.1.continuous
  have hv_int : Integrable v (torusProbMeasure d) :=
    integrable_torusProbMeasure_of_continuous hv_cont
  have hv2 : Integrable (fun x ↦ v x ^ 2) (torusProbMeasure d) :=
    integrable_torusProbMeasure_of_continuous (hv_cont.pow 2)
  obtain ⟨Mv, hMv⟩ := (isCompact_torusCube d).exists_bound_of_continuousOn hv_cont.continuousOn
  have hA_meas : Measurable A :=
    measurable_const.sub ((contDiff_normTorusWeight d 0).continuous.measurable.pow_const (-β))
  have hAv : Integrable (fun x ↦ A x * v x) (torusProbMeasure d) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ A x * v x) (torusProbMeasure d) :=
      hA_meas.aestronglyMeasurable.mul hv_int.aestronglyMeasurable
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hA2 |>.const_mul Mv) hmeas ?_
    filter_upwards [ae_mem_torusCube_torusProbMeasure d] with x hx
    rw [Real.norm_eq_abs, abs_mul, mul_comm |A x|]
    have hvx : |v x| ≤ Mv := by simpa [Real.norm_eq_abs] using hMv x hx
    have hAx : |A x| ≤ 1 + A x ^ 2 := by nlinarith [sq_abs (A x)]
    exact mul_le_mul hvx hAx (abs_nonneg _) ((abs_nonneg _).trans hvx)
  have hae_id : (fun x ↦ A x * v x) =ᵐ[torusProbMeasure d] fun x ↦ v x - φ x := by
    filter_upwards [ae_pos_normTorusWeight hd1] with x hx
    dsimp only [A, v]
    have hrpow : (normTorusWeight d x) ^ (-β) * (normTorusWeight d x) ^ β = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    calc
      (1 - (normTorusWeight d x) ^ (-β)) * ((normTorusWeight d x) ^ β * φ x)
        = ((normTorusWeight d x) ^ β -
            (normTorusWeight d x) ^ (-β) * (normTorusWeight d x) ^ β) * φ x := by ring
      _ = (normTorusWeight d x) ^ β * φ x - φ x := by rw [hrpow]; ring
  have hφ_int : Integrable φ (torusProbMeasure d) :=
    integrable_torusProbMeasure_of_continuous hφ.1.1.continuous
  have hφ_mean : ∫ x, φ x ∂torusProbMeasure d = 0 := by
    rw [integral_torusProbMeasure, hφ.2, mul_zero]
  have hint_eq : ∫ x, v x ∂torusProbMeasure d = ∫ x, A x * v x ∂torusProbMeasure d := by
    rw [integral_congr_ae hae_id, integral_sub hv_int hφ_int, hφ_mean, sub_zero]
  rw [hint_eq]
  exact sq_integral_mul_le_mul_sq_integral hA2 hv2 hAv

end DeltaSeq

end Papers.arxiv_2607_23057
