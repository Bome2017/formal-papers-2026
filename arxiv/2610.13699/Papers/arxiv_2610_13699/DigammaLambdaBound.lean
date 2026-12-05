module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, Jing-Feng Tian, "The second
   type of power mean bounds for the hypergeometric mean", arXiv:2610.13699,
   https://arxiv.org/abs/2610.13699. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2610_13699.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Digamma Divided-Difference Monotonicity and Positivity of $\lambda_1(p_0^\ast)$

This module establishes the Laplace-type integral representation and strict monotonicity of the
rescaled digamma divided difference $t \mapsto t (\psi(t + a) - \psi(t)) / a$ (continuously
extended by $t \psi'(t)$ at $a = 0$) on $(-\min(0, a), \infty)$ for $a < 1$, and proves the strict
positivity $\lambda_1(p_0^\ast) > 0$ at the second-type hypergeometric endpoint order
$p_0^\ast = \mathrm{hypergeomSecondOrder}(a, b, c)$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_13699.digammaDivDiff`: unified divided difference of the real digamma
  function, equal to $(\psi(t + a) - \psi(t)) / a$ for $a \ne 0$ and $\psi^{(1)}(t)$ at $a = 0$,
  together with `digammaDivDiff_def`, `digammaDivDiff_apply`, `digammaDivDiff_zero`, and
  `digammaDivDiff_of_ne_zero`.
* `Papers.arxiv_2610_13699.digammaDivDiff_eq_integral`,
  `Papers.arxiv_2610_13699.mul_digammaDivDiff_eq_integral`: integral representations of
  `digammaDivDiff a t` and `t * digammaDivDiff a t` on $t > -\min(0, a)$ in terms of
  `Real.expDivSubOne`.
* `Papers.arxiv_2610_13699.strictAntiOn_mul_digammaDivDiff`: strict decrease of
  $t \mapsto t \cdot \mathrm{digammaDivDiff}(a, t)$ on $(-\min(0, a), \infty)$ for $a < 1$
  (specializing Tian–Yang, *RACSAM* **115** (2021), Corollary 1).
* `Papers.arxiv_2610_13699.coeffLambda_one_hypergeomSecondOrder_pos`,
  `Papers.arxiv_2610_13699.coeffLambda_one_pos_of_hypergeomSecondOrder`: evaluation and strict
  positivity of $\lambda_1(p_0^\ast)$ for $a < 1$, $b > 0$, and $c > \max(b, b - a)$ via the
  auxiliary chain $\mu_2(c) < 0 \implies \mu_1(b) < 0 \implies \mu(b) < 0$.

## Source correspondence

* Main source file `The_second_type_of_power_mean_bounds_for_the_hypergeometric_mean.tex`
  in `arXiv:2610.13699`:
  - Cited divided-difference digamma monotonicity (lines 1028–1039):
    `digammaDivDiff`, `digammaDivDiff_eq_integral`, `mul_digammaDivDiff_eq_integral`,
    `strictAntiOn_mul_digammaDivDiff`.
  - Lemma 5 (`\label{L-l1p0*>0}`, lines 1004–1068):
    `coeffLambda_one_hypergeomSecondOrder_pos`, `coeffLambda_one_pos_of_hypergeomSecondOrder`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_13699

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Unified Divided Difference of Digamma and Integral Representation -/

/-- Unified divided difference of the real digamma function, defined by
$(\psi(t + a) - \psi(t)) / a$ for $a \ne 0$ and continuously extended by the trigamma function
$\psi^{(1)}(t) = \psi'(t)$ at $a = 0$. -/
def digammaDivDiff (a t : ℝ) : ℝ :=
  if a = 0 then Real.polygamma 1 t else (Real.digamma (t + a) - Real.digamma t) / a

/-- Unapplied definitional unfolding of `digammaDivDiff`. -/
theorem digammaDivDiff_def :
    digammaDivDiff = fun a t ↦
      if a = 0 then Real.polygamma 1 t else (Real.digamma (t + a) - Real.digamma t) / a := by
  rfl

/-- Pointwise evaluation of `digammaDivDiff`. -/
theorem digammaDivDiff_apply (a t : ℝ) :
    digammaDivDiff a t =
      if a = 0 then Real.polygamma 1 t else (Real.digamma (t + a) - Real.digamma t) / a := by
  rfl

/-- At $a = 0$, `digammaDivDiff 0 t` evaluates to the trigamma value `Real.polygamma 1 t`. -/
@[simp, grind =]
theorem digammaDivDiff_zero (t : ℝ) : digammaDivDiff 0 t = Real.polygamma 1 t := by
  simp [digammaDivDiff_apply]

/-- For $a \ne 0$, `digammaDivDiff a t` equals `(Real.digamma (t + a) - Real.digamma t) / a`. -/
theorem digammaDivDiff_of_ne_zero {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    digammaDivDiff a t = (Real.digamma (t + a) - Real.digamma t) / a := by
  simp [digammaDivDiff_apply, ha]

private lemma neg_min_zero_lt_iff {a t : ℝ} : -min 0 a < t ↔ 0 < t ∧ 0 < t + a := by
  rcases le_total 0 a with ha | ha
  · rw [min_eq_left ha, neg_zero]; exact ⟨fun ht ↦ ⟨ht, by linarith⟩, fun h ↦ h.1⟩
  · rw [min_eq_right ha]; exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩

private def divDiffKernel (a u : ℝ) : ℝ :=
  Real.expDivSubOne (-a * u) / Real.expDivSubOne (-u)

private lemma divDiffKernel_pos (a u : ℝ) : 0 < divDiffKernel a u :=
  div_pos (Real.expDivSubOne_pos (-a * u)) (Real.expDivSubOne_pos (-u))

private lemma exp_mul_divDiffKernel_zero_eq {t u : ℝ} (hu : 0 < u) :
    u ^ 1 * Real.exp (-t * u) / (1 - Real.exp (-u)) =
      Real.exp (-t * u) * divDiffKernel 0 u := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hE_ne : Real.expDivSubOne (-u) ≠ 0 := Real.expDivSubOne_ne_zero (-u)
  have hden : 1 - Real.exp (-u) = u * Real.expDivSubOne (-u) := by
    linarith [Real.mul_expDivSubOne (-u)]
  rw [pow_one, hden, divDiffKernel, neg_zero, zero_mul, Real.expDivSubOne_zero]
  field_simp [hu_ne, hE_ne]

private lemma exp_mul_divDiffKernel_ne_zero_eq {a t u : ℝ} (ha : a ≠ 0) (hu : 0 < u) :
    ((Real.exp (-t * u) - Real.exp (-(t + a) * u)) / (1 - Real.exp (-u))) / a =
      Real.exp (-t * u) * divDiffKernel a u := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hE_ne : Real.expDivSubOne (-u) ≠ 0 := Real.expDivSubOne_ne_zero (-u)
  have hden : 1 - Real.exp (-u) = u * Real.expDivSubOne (-u) := by
    linarith [Real.mul_expDivSubOne (-u)]
  have hnum : 1 - Real.exp (-a * u) = a * u * Real.expDivSubOne (-a * u) := by
    linarith [Real.mul_expDivSubOne (-a * u)]
  have hexp : Real.exp (-t * u) - Real.exp (-(t + a) * u) =
      Real.exp (-t * u) * (1 - Real.exp (-a * u)) := by
    rw [show -(t + a) * u = -t * u + -a * u by ring, Real.exp_add]
    ring
  rw [hexp, hnum, hden, divDiffKernel]
  field_simp [hu_ne, ha, hE_ne]

private lemma integrableOn_exp_mul_divDiffKernel {a t : ℝ} (ht : -min 0 a < t) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-t * u) * divDiffKernel a u) (Ioi 0) := by
  obtain ⟨ht0, hta⟩ := neg_min_zero_lt_iff.mp ht
  by_cases ha : a = 0
  · subst ha
    exact (Real.integrableOn_pow_mul_exp_div_one_sub_exp_Ioi le_rfl ht0).congr_fun
      (fun u hu ↦ exp_mul_divDiffKernel_zero_eq hu) measurableSet_Ioi
  · exact IntegrableOn.congr_fun
      ((Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi ht0 hta).div_const a)
      (fun u hu ↦ exp_mul_divDiffKernel_ne_zero_eq ha hu) measurableSet_Ioi

/-- **Integral representation of `digammaDivDiff`**: for $t > -\min(0, a)$ (equivalently $t > 0$
and $t + a > 0$),
$\mathrm{digammaDivDiff}(a, t) = \int_0^\infty e^{-t u}
\frac{\mathrm{expDivSubOne}(-a u)}{\mathrm{expDivSubOne}(-u)} \, du$. -/
theorem digammaDivDiff_eq_integral {a t : ℝ} (ht : -min 0 a < t) :
    digammaDivDiff a t =
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-t * u) * (Real.expDivSubOne (-a * u) / Real.expDivSubOne (-u)) := by
  obtain ⟨ht0, hta⟩ := neg_min_zero_lt_iff.mp ht
  by_cases ha : a = 0
  · subst ha
    have hp := Real.neg_one_pow_mul_polygamma_eq_integral (m := 1) le_rfl ht0
    have hp1 : Real.polygamma 1 t =
        ∫ u in Ioi (0 : ℝ), u ^ 1 * Real.exp (-t * u) / (1 - Real.exp (-u)) := by
      linarith [show (-1 : ℝ) ^ (1 + 1) * Real.polygamma 1 t = Real.polygamma 1 t by ring]
    rw [digammaDivDiff_zero, hp1]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ exp_mul_divDiffKernel_zero_eq hu
  · rw [digammaDivDiff_of_ne_zero ha, Real.digamma_sub_digamma_eq_integral ht0 hta,
      ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      exp_mul_divDiffKernel_ne_zero_eq ha hu

private lemma integrableOn_rescaled_divDiffKernel {a t : ℝ} (ht : -min 0 a < t) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-v) * divDiffKernel a (v / t)) (Ioi 0) := by
  obtain ⟨ht0, _⟩ := neg_min_zero_lt_iff.mp ht
  let g : ℝ → ℝ := fun v ↦ Real.exp (-v) * divDiffKernel a (v / t)
  have hcomp : IntegrableOn (fun u : ℝ ↦ g (t * u)) (Ioi 0) := by
    refine (integrableOn_exp_mul_divDiffKernel ht).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [neg_mul, mul_div_cancel_left₀ u ht0.ne']
  simpa only [g, mul_zero] using (integrableOn_Ioi_comp_mul_left_iff g 0 ht0).mp hcomp

/-- **Rescaled integral representation of $t \cdot \mathrm{digammaDivDiff}(a, t)$**: for
$t > -\min(0, a)$, substituting $v = t u$ yields
$t \cdot \mathrm{digammaDivDiff}(a, t) = \int_0^\infty e^{-v}
\frac{\mathrm{expDivSubOne}(-a (v / t))}{\mathrm{expDivSubOne}(-v / t)} \, dv$. -/
theorem mul_digammaDivDiff_eq_integral {a t : ℝ} (ht : -min 0 a < t) :
    t * digammaDivDiff a t =
      ∫ v in Set.Ioi (0 : ℝ),
        Real.exp (-v) * (Real.expDivSubOne (-a * (v / t)) / Real.expDivSubOne (-(v / t))) := by
  obtain ⟨ht0, _⟩ := neg_min_zero_lt_iff.mp ht
  let g : ℝ → ℝ := fun v ↦ Real.exp (-v) * divDiffKernel a (v / t)
  rw [digammaDivDiff_eq_integral ht]
  have hcongr : (∫ u in Ioi (0 : ℝ),
      Real.exp (-t * u) * (Real.expDivSubOne (-a * u) / Real.expDivSubOne (-u))) =
      ∫ u in Ioi (0 : ℝ), g (t * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [g, divDiffKernel]
    rw [neg_mul, mul_div_cancel_left₀ u ht0.ne']
  rw [hcongr]
  simpa only [g, divDiffKernel, smul_eq_mul, mul_zero] using
    integral_comp_mul_left_Ioi' g 0 ht0

/-! ### 2. Kernel Monotonicity and Tian–Yang Monotonicity of $t \cdot \mathrm{digammaDivDiff}$ -/

private lemma hasDerivAt_divDiffKernel (a u : ℝ) :
    HasDerivAt (divDiffKernel a)
      (((-a * deriv Real.expDivSubOne (-a * u)) * Real.expDivSubOne (-u) -
        Real.expDivSubOne (-a * u) * (-deriv Real.expDivSubOne (-u))) /
        Real.expDivSubOne (-u) ^ 2) u := by
  have hd1 : HasDerivAt (fun x ↦ Real.expDivSubOne (-a * x))
      (-a * deriv Real.expDivSubOne (-a * u)) u := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) u := by
      simpa using (hasDerivAt_id' u).const_mul (-a)
    exact ((Real.differentiable_expDivSubOne (-a * u)).hasDerivAt.comp u hlin).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun x ↦ Real.expDivSubOne (-x))
      (-deriv Real.expDivSubOne (-u)) u := by
    exact ((Real.differentiable_expDivSubOne (-u)).hasDerivAt.comp u
      (hasDerivAt_id' u).neg).congr_deriv (by ring)
  exact hd1.div hd2 (Real.expDivSubOne_ne_zero (-u))

private lemma strictMonoOn_divDiffKernel {a : ℝ} (ha : a < 1) :
    StrictMonoOn (divDiffKernel a) (Ioi 0) := by
  have hcont : ContinuousOn (divDiffKernel a) (Ioi 0) :=
    fun u _ ↦ (hasDerivAt_divDiffKernel a u).differentiableAt.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun u hu ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hu
  rw [(hasDerivAt_divDiffKernel a u).deriv]
  set N : ℝ := (-a * deriv Real.expDivSubOne (-a * u)) * Real.expDivSubOne (-u) -
    Real.expDivSubOne (-a * u) * (-deriv Real.expDivSubOne (-u))
  have hrel1 : (-a * u) * deriv Real.expDivSubOne (-a * u) =
      Real.exp (-a * u) - Real.expDivSubOne (-a * u) := by
    linarith [Real.mul_deriv_expDivSubOne_add_expDivSubOne (-a * u)]
  have hrel2 : (-u) * deriv Real.expDivSubOne (-u) =
      Real.exp (-u) - Real.expDivSubOne (-u) := by
    linarith [Real.mul_deriv_expDivSubOne_add_expDivSubOne (-u)]
  have hneg1 : Real.expDivSubOne (-a * u) = Real.exp (-a * u) * Real.expDivSubOne (a * u) := by
    simpa [neg_mul] using Real.expDivSubOne_neg (a * u)
  have hneg2 : Real.expDivSubOne (-u) = Real.exp (-u) * Real.expDivSubOne u :=
    Real.expDivSubOne_neg u
  have huN : u * N = Real.exp (-a * u) * Real.exp (-u) *
      (Real.expDivSubOne u - Real.expDivSubOne (a * u)) := by
    calc u * N
        = ((-a * u) * deriv Real.expDivSubOne (-a * u)) * Real.expDivSubOne (-u) -
            Real.expDivSubOne (-a * u) * ((-u) * deriv Real.expDivSubOne (-u)) := by
            dsimp only [N]; ring
      _ = (Real.exp (-a * u) - Real.expDivSubOne (-a * u)) * Real.expDivSubOne (-u) -
            Real.expDivSubOne (-a * u) * (Real.exp (-u) - Real.expDivSubOne (-u)) := by
            rw [hrel1, hrel2]
      _ = Real.exp (-a * u) * Real.expDivSubOne (-u) -
            Real.exp (-u) * Real.expDivSubOne (-a * u) := by ring
      _ = Real.exp (-a * u) * Real.exp (-u) *
            (Real.expDivSubOne u - Real.expDivSubOne (a * u)) := by
            rw [hneg1, hneg2]; ring
  have hdiff_pos : 0 < Real.expDivSubOne u - Real.expDivSubOne (a * u) :=
    sub_pos.mpr (Real.strictMono_expDivSubOne (by nlinarith : a * u < u))
  have huN_pos : 0 < u * N := by
    rw [huN]
    positivity
  have hN_pos : 0 < N := pos_of_mul_pos_right huN_pos hu.le
  have hden_pos : 0 < Real.expDivSubOne (-u) ^ 2 :=
    sq_pos_of_pos (Real.expDivSubOne_pos (-u))
  exact div_pos hN_pos hden_pos

private lemma setIntegral_lt_of_forall_lt_Ioi {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hlt : ∀ v ∈ Ioi (0 : ℝ), f v < g v) :
    ∫ v in Ioi (0 : ℝ), f v < ∫ v in Ioi (0 : ℝ), g v := by
  have hsub : IntegrableOn (fun v ↦ g v - f v) (Ioi 0) := hg.sub hf
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun v ↦ g v - f v :=
    (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ (sub_pos.mpr (hlt v hv)).le
  have hsupp : Function.support (fun v ↦ g v - f v) ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v
    simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, and_iff_right_iff_imp]
    intro hv
    exact (sub_pos.mpr (hlt v hv)).ne'
  have hpos : 0 < ∫ v in Ioi (0 : ℝ), (g v - f v) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hsub, hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hg hf] at hpos
  exact sub_pos.mp hpos

/-- **Tian–Yang monotonicity of the rescaled digamma divided difference**: for $a < 1$, the
function $t \mapsto t \cdot \mathrm{digammaDivDiff}(a, t)$ is strictly decreasing on
$(-\min(0, a), \infty)$. -/
theorem strictAntiOn_mul_digammaDivDiff {a : ℝ} (ha : a < 1) :
    StrictAntiOn (fun t ↦ t * digammaDivDiff a t) (Set.Ioi (-min 0 a)) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  dsimp only
  obtain ⟨ht₁0, _⟩ := neg_min_zero_lt_iff.mp ht₁
  obtain ⟨ht₂0, _⟩ := neg_min_zero_lt_iff.mp ht₂
  rw [mul_digammaDivDiff_eq_integral ht₁, mul_digammaDivDiff_eq_integral ht₂]
  refine setIntegral_lt_of_forall_lt_Ioi (integrableOn_rescaled_divDiffKernel ht₂)
    (integrableOn_rescaled_divDiffKernel ht₁) fun v hv ↦ ?_
  rw [mem_Ioi] at hv
  have hv_lt : v / t₂ < v / t₁ := div_lt_div_of_pos_left hv ht₁0 ht₁₂
  have hk_lt := strictMonoOn_divDiffKernel ha (div_pos hv ht₂0) (div_pos hv ht₁0) hv_lt
  simpa only [divDiffKernel] using mul_lt_mul_of_pos_left hk_lt (Real.exp_pos (-v))

/-! ### 3. Auxiliary Functions $\mu_2$, $\mu_1$, $\mu$ and Positivity of $\lambda_1(p_0^\ast)$ -/

private lemma digammaDivDiff_nonneg {a t : ℝ} (ht : -min 0 a < t) :
    0 ≤ digammaDivDiff a t := by
  rw [digammaDivDiff_eq_integral ht]
  refine setIntegral_nonneg measurableSet_Ioi fun u _ ↦ ?_
  exact mul_nonneg (Real.exp_pos _).le (divDiffKernel_pos a u).le

private lemma tendsto_digammaDivDiff_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (digammaDivDiff a) atTop (𝓝 0) := by
  let x₀ : ℝ := -min 0 a + 1
  have hx₀_mem : x₀ ∈ Ioi (-min 0 a) := by
    rw [mem_Ioi]; dsimp only [x₀]; linarith
  have hx₀_pos : 0 < x₀ := (neg_min_zero_lt_iff.mp hx₀_mem).1
  let M : ℝ := x₀ * digammaDivDiff a x₀
  have hupper : Tendsto (fun x : ℝ ↦ M * x⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop x₀] with x hx
    exact digammaDivDiff_nonneg (hx₀_mem.trans_le hx)
  · filter_upwards [eventually_ge_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀_pos.trans_le hx
    have hanti := (strictAntiOn_mul_digammaDivDiff ha).antitoneOn hx₀_mem
      (hx₀_mem.trans_le hx) hx
    calc digammaDivDiff a x
        = (x * digammaDivDiff a x) * x⁻¹ := by field_simp [hx_pos.ne']
      _ ≤ M * x⁻¹ := mul_le_mul_of_nonneg_right hanti (inv_nonneg.mpr hx_pos.le)

private def auxMu2 (a c : ℝ) : ℝ :=
  -digammaDivDiff a c + (3 + c) / (c * (a + 2 * c + 2))

private lemma digammaDivDiff_add_one_sub {a c : ℝ} (hc : 0 < c) (hac : 0 < a + c) :
    digammaDivDiff a (c + 1) - digammaDivDiff a c = -1 / (c * (a + c)) := by
  by_cases ha : a = 0
  · subst ha
    rw [digammaDivDiff_zero, digammaDivDiff_zero, Real.polygamma_add_one_of_pos le_rfl hc]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, zero_add]
    field_simp [hc.ne']; ring
  · have hc_ne : ∀ m : ℕ, c ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hca_ne : ∀ m : ℕ, c + a ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [digammaDivDiff_of_ne_zero ha, digammaDivDiff_of_ne_zero ha,
      show c + 1 + a = (c + a) + 1 by ring, Real.digamma_apply_add_one hc_ne,
      Real.digamma_apply_add_one hca_ne]
    have hca_ne0 : c + a ≠ 0 := by linarith
    field_simp [ha, hc.ne', hac.ne', hca_ne0]; ring

private lemma auxMu2_add_one_sub {a c : ℝ} (hc : -min 0 a < c) :
    auxMu2 a (c + 1) - auxMu2 a c =
      (2 * (c ^ 2 + 1 - a) * (a + c) + 2 * c ^ 2 + (a ^ 2 + 1) * c +
        (1 - a) * (5 * c + 8)) /
        (c * (c + 1) * (a + c) * (a + 2 * c + 2) * (a + 2 * c + 4)) := by
  obtain ⟨hc0, hca⟩ := neg_min_zero_lt_iff.mp hc
  have hac : 0 < a + c := by linarith
  have hc1 : 0 < c + 1 := by linarith
  have ha2c2 : 0 < a + 2 * c + 2 := by linarith
  have ha2c4 : 0 < a + 2 * c + 4 := by linarith
  have hdiff : -digammaDivDiff a (c + 1) + digammaDivDiff a c = 1 / (c * (a + c)) := by
    have h := digammaDivDiff_add_one_sub hc0 hac; rw [neg_div] at h; linarith
  calc auxMu2 a (c + 1) - auxMu2 a c
      = (-digammaDivDiff a (c + 1) + digammaDivDiff a c) +
          (3 + (c + 1)) / ((c + 1) * (a + 2 * (c + 1) + 2)) -
          (3 + c) / (c * (a + 2 * c + 2)) := by dsimp only [auxMu2]; ring
    _ = 1 / (c * (a + c)) + (4 + c) / ((c + 1) * (a + 2 * c + 4)) -
          (3 + c) / (c * (a + 2 * c + 2)) := by
          rw [hdiff, show (3 : ℝ) + (c + 1) = 4 + c by ring,
            show a + 2 * (c + 1) + 2 = a + 2 * c + 4 by ring]
    _ = (2 * (c ^ 2 + 1 - a) * (a + c) + 2 * c ^ 2 + (a ^ 2 + 1) * c +
          (1 - a) * (5 * c + 8)) /
          (c * (c + 1) * (a + c) * (a + 2 * c + 2) * (a + 2 * c + 4)) := by
          rw [div_add_div _ _ (by positivity) (by positivity),
            div_sub_div _ _ (by positivity) (by positivity),
            div_eq_div_iff (by positivity) (by positivity)]
          ring

private lemma auxMu2_lt_add_one {a c : ℝ} (ha : a < 1) (hc : -min 0 a < c) :
    auxMu2 a c < auxMu2 a (c + 1) := by
  obtain ⟨hc0, hca⟩ := neg_min_zero_lt_iff.mp hc
  have hac : 0 < a + c := by linarith
  have ha2c2 : 0 < a + 2 * c + 2 := by linarith
  have ha2c4 : 0 < a + 2 * c + 4 := by linarith
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  have hc2a : 0 < c ^ 2 + 1 - a := by nlinarith
  have hpos : 0 < auxMu2 a (c + 1) - auxMu2 a c := by rw [auxMu2_add_one_sub hc]; positivity
  linarith

private lemma tendsto_auxMu2_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (auxMu2 a) atTop (𝓝 0) := by
  have hrat : Tendsto (fun x : ℝ ↦ (3 + x) / (x * (a + 2 * x + 2))) atTop (𝓝 0) := by
    let B : ℝ := max 3 |a|
    have hbd : ∀ x ≥ B, 0 ≤ (3 + x) / (x * (a + 2 * x + 2)) ∧
        (3 + x) / (x * (a + 2 * x + 2)) ≤ 2 * x⁻¹ := fun x hx ↦ by
      have hx3 : 3 ≤ x := (le_max_left 3 |a|).trans hx
      have ha_lo : -x ≤ a := (neg_le_neg ((le_max_right 3 |a|).trans hx)).trans (neg_abs_le a)
      have hx_pos : 0 < x := by linarith
      have hden_pos : 0 < x * (a + 2 * x + 2) := mul_pos hx_pos (by linarith)
      refine ⟨div_nonneg (by linarith) hden_pos.le, ?_⟩
      calc (3 + x) / (x * (a + 2 * x + 2))
          ≤ (2 * x) / (x * (a + 2 * x + 2)) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
        _ ≤ (2 * x) / (x * x) := div_le_div_of_nonneg_left (by positivity)
            (mul_pos hx_pos hx_pos) (mul_le_mul_of_nonneg_left (by linarith) hx_pos.le)
        _ = 2 * x⁻¹ := by field_simp [hx_pos.ne']
    have hup : Tendsto (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop B] with x hx using (hbd x hx).1
    · filter_upwards [eventually_ge_atTop B] with x hx using (hbd x hx).2
  have hsum := (tendsto_digammaDivDiff_atTop ha).neg.add hrat
  rwa [neg_zero, zero_add] at hsum

private lemma auxMu2_neg {a c : ℝ} (ha : a < 1) (hc : -min 0 a < c) : auxMu2 a c < 0 := by
  have hmono : StrictMono (fun n : ℕ ↦ auxMu2 a (c + n)) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      have hcn : -min 0 a < c + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using auxMu2_lt_add_one ha hcn
  have hlim : Tendsto (fun n : ℕ ↦ auxMu2 a (c + n)) atTop (𝓝 0) :=
    (tendsto_auxMu2_atTop ha).comp
      (tendsto_atTop_add_const_left atTop c tendsto_natCast_atTop_atTop)
  have hle1 : auxMu2 a (c + (1 : ℕ)) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using hmono.monotone hn
  simpa using (hmono Nat.zero_lt_one).trans_le hle1

private def auxMu1 (a c b : ℝ) : ℝ :=
  -(c - b) * digammaDivDiff a (c - b) + (3 + c) / (a + 2 * c + 2)

private lemma strictAntiOn_auxMu1 {a c : ℝ} (ha : a < 1) :
    StrictAntiOn (auxMu1 a c) (Iio (min c (c + a))) := by
  intro b₁ hb₁ b₂ hb₂ hb₁₂
  dsimp only [auxMu1]
  rw [mem_Iio, lt_min_iff] at hb₁ hb₂
  have ht₁ : -min 0 a < c - b₁ := neg_min_zero_lt_iff.mpr ⟨by linarith, by linarith⟩
  have ht₂ : -min 0 a < c - b₂ := neg_min_zero_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith [strictAntiOn_mul_digammaDivDiff ha ht₂ ht₁ (by linarith : c - b₂ < c - b₁)]

private lemma auxMu1_neg {a c b : ℝ} (ha : a < 1) (hc : -min 0 a < c)
    (hb : b ∈ Ioo 0 (min c (c + a))) : auxMu1 a c b < 0 := by
  obtain ⟨hc0, hca⟩ := neg_min_zero_lt_iff.mp hc
  have h0_mem : (0 : ℝ) ∈ Iio (min c (c + a)) := lt_min_iff.mpr ⟨hc0, hca⟩
  have hlt : auxMu1 a c b < auxMu1 a c 0 := strictAntiOn_auxMu1 ha h0_mem hb.2 hb.1
  have h0_eq : auxMu1 a c 0 = c * auxMu2 a c := by
    dsimp only [auxMu1, auxMu2]; rw [sub_zero]; field_simp [hc0.ne']
  exact hlt.trans (h0_eq ▸ mul_neg_of_pos_of_neg hc0 (auxMu2_neg ha hc))

private def auxSlope (a b c : ℝ) : ℝ :=
  if a = 0 then Real.digamma (c - b) - Real.digamma c
  else Real.log (Real.Gamma c * Real.Gamma (c + a - b) /
    (Real.Gamma (c + a) * Real.Gamma (c - b))) / a

private def auxMu (a c b : ℝ) : ℝ :=
  auxSlope a b c - (3 + c) / (a + 2 * c + 2) * Real.log (1 - b / c)

private lemma auxMu_zero {a c : ℝ} (hc : -min 0 a < c) : auxMu a c 0 = 0 := by
  obtain ⟨hc0, hca⟩ := neg_min_zero_lt_iff.mp hc
  dsimp only [auxMu, auxSlope]
  simp only [zero_div, sub_zero, Real.log_one, mul_zero, sub_self]
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc0).ne'
    have hGca : Real.Gamma (c + a) ≠ 0 := (Real.Gamma_pos_of_pos hca).ne'
    rw [show Real.Gamma c * Real.Gamma (c + a) / (Real.Gamma (c + a) * Real.Gamma c) = 1 by
      field_simp [hGc, hGca], Real.log_one, zero_div]

private lemma hasDerivAt_digamma_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
  have hp := (Real.differentiableAt_polygamma 0 fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
  rwa [funext Real.polygamma_zero, ← Real.polygamma_one] at hp

private lemma hasDerivAt_auxSlope {a c x : ℝ} (hc : -min 0 a < c)
    (hx : x ∈ Iio (min c (c + a))) :
    HasDerivAt (fun y ↦ auxSlope a y c) (-digammaDivDiff a (c - x)) x := by
  obtain ⟨hc0, hca⟩ := neg_min_zero_lt_iff.mp hc
  rw [mem_Iio, lt_min_iff] at hx
  have hcx : 0 < c - x := sub_pos.mpr hx.1
  by_cases ha : a = 0
  · subst ha
    have hd : HasDerivAt (fun y ↦ Real.digamma (c - y) - Real.digamma c)
        (-Real.polygamma 1 (c - x)) x :=
      (((hasDerivAt_digamma_pos hcx).comp x
        ((hasDerivAt_id' x).const_sub c)).sub_const (Real.digamma c)).congr_deriv (by ring)
    simpa only [auxSlope, ↓reduceIte, digammaDivDiff_zero] using hd
  · have hcx_ne : ∀ m : ℕ, c - x ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcax_ne : ∀ m : ℕ, c + a - x ≠ -(m : ℝ) := fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd1 : HasDerivAt (fun y ↦ Real.log (Real.Gamma (c + a - y)))
        (-Real.digamma (c + a - x)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log_Gamma hcax_ne).comp x ((hasDerivAt_id' x).const_sub (c + a))
    have hd2 : HasDerivAt (fun y ↦ Real.log (Real.Gamma (c - y)))
        (-Real.digamma (c - x)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log_Gamma hcx_ne).comp x ((hasDerivAt_id' x).const_sub c)
    have hd_sum := (((hasDerivAt_const x (Real.log (Real.Gamma c))).add hd1).sub_const
      (Real.log (Real.Gamma (c + a)))).sub hd2 |>.div_const a
    have hev : (fun y ↦ auxSlope a y c) =ᶠ[𝓝 x] fun y ↦
        (Real.log (Real.Gamma c) + Real.log (Real.Gamma (c + a - y)) -
          Real.log (Real.Gamma (c + a)) - Real.log (Real.Gamma (c - y))) / a := by
      filter_upwards [isOpen_Iio.mem_nhds (lt_min_iff.mpr hx)] with y hy
      rw [mem_Iio, lt_min_iff] at hy
      have hGc := Real.Gamma_pos_of_pos hc0; have hGca := Real.Gamma_pos_of_pos hca
      have hGcy := Real.Gamma_pos_of_pos (sub_pos.mpr hy.1)
      have hGcay := Real.Gamma_pos_of_pos (sub_pos.mpr hy.2)
      simp only [auxSlope, ha, ↓reduceIte]
      rw [Real.log_div (mul_pos hGc hGcay).ne' (mul_pos hGca hGcy).ne',
        Real.log_mul hGc.ne' hGcay.ne', Real.log_mul hGca.ne' hGcy.ne']; ring
    refine (hd_sum.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [digammaDivDiff_of_ne_zero ha, show c - x + a = c + a - x by ring]; ring

private lemma hasDerivAt_auxMu {a c x : ℝ} (hc : -min 0 a < c)
    (hx : x ∈ Iio (min c (c + a))) :
    HasDerivAt (auxMu a c) (auxMu1 a c x / (c - x)) x := by
  obtain ⟨hc0, _⟩ := neg_min_zero_lt_iff.mp hc
  have hcx : 0 < c - x := sub_pos.mpr (lt_min_iff.mp hx).1
  have h1xc : 0 < 1 - x / c := by
    rw [show 1 - x / c = (c - x) / c by field_simp [hc0.ne']]; exact div_pos hcx hc0
  have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y / c)) (-1 / (c - x)) x :=
    ((((hasDerivAt_id' x).div_const c).const_sub 1).log h1xc.ne').congr_deriv
      (by field_simp [hc0.ne', hcx.ne', h1xc.ne'])
  refine ((hasDerivAt_auxSlope hc hx).sub
    (hd_log.const_mul ((3 + c) / (a + 2 * c + 2)))).congr_deriv ?_
  dsimp only [auxMu1]; field_simp [hcx.ne']; ring

private lemma auxMu_neg {a b c : ℝ} (ha : a < 1) (hb : 0 < b) (hc : max b (b - a) < c) :
    auxMu a c b < 0 := by
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hbac : b < c + a := by linarith [(le_max_right b (b - a)).trans_lt hc]
  have hc_min : -min 0 a < c := neg_min_zero_lt_iff.mpr ⟨hb.trans hbc, hb.trans hbac⟩
  have hsub : Icc 0 b ⊆ Iio (min c (c + a)) := fun x hx ↦
    lt_min_iff.mpr ⟨hx.2.trans_lt hbc, hx.2.trans_lt hbac⟩
  have hcont : ContinuousOn (auxMu a c) (Icc 0 b) := fun x hx ↦
    (hasDerivAt_auxMu hc_min (hsub hx)).differentiableAt.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (auxMu a c) (Icc 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 b) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_mem : x ∈ Ioo 0 (min c (c + a)) :=
      ⟨hx.1, lt_min_iff.mpr ⟨hx.2.trans hbc, hx.2.trans hbac⟩⟩
    rw [(hasDerivAt_auxMu hc_min hx_mem.2).deriv]
    exact div_neg_of_neg_of_pos (auxMu1_neg ha hc_min hx_mem) (sub_pos.mpr (hx.2.trans hbc))
  simpa only [auxMu_zero hc_min] using hanti ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb

private lemma auxSlope_neg_and_hypergeomSecondOrder_eq {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c) :
    auxSlope a b c < 0 ∧
      Real.hypergeomSecondOrder a b c = Real.log (1 - b / c) / auxSlope a b c := by
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  by_cases ha0 : a = 0
  · subst ha0
    simp only [auxSlope, ↓reduceIte, Real.hypergeomSecondOrder_zero, and_true]
    exact sub_neg.mpr (Real.strictMonoOn_digamma_Ioi (sub_pos.mpr hbc) (hb.trans hbc)
      (by linarith))
  · simp only [auxSlope, ha0, ↓reduceIte]
    obtain ⟨h1, h2⟩ := Real.log_gamma_ratio_div_lt_log_one_sub ha ha0 hb hc
    refine ⟨h1.trans h2, ?_⟩
    rw [Real.hypergeomSecondOrder_of_ne_zero ha0]; field_simp [ha0]

/-- Evaluation and strict positivity of the initial shifted recurrence multiplier
$\lambda_1(p_0^\ast) = \frac{a + 2c + 2 - (3 + c) p_0^\ast}{2(c + 2)} > 0$ at
$p_0^\ast = \mathrm{hypergeomSecondOrder}(a, b, c)$ whenever $a < 1$, $b > 0$, and
$c > \max(b, b - a)$. -/
theorem coeffLambda_one_hypergeomSecondOrder_pos {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c) :
    coeffLambda a c (Real.hypergeomSecondOrder a b c) 1 =
        (a + 2 * c + 2 - (3 + c) * Real.hypergeomSecondOrder a b c) / (2 * (c + 2)) ∧
      0 < coeffLambda a c (Real.hypergeomSecondOrder a b c) 1 := by
  have hbc : b < c := (le_max_left b (b - a)).trans_lt hc
  have hbac : b < c + a := by linarith [(le_max_right b (b - a)).trans_lt hc]
  have hc0 : 0 < c := hb.trans hbc
  have ha2c2 : 0 < a + 2 * c + 2 := by linarith [hb.trans hbac]
  have heval := coeffLambda_one a c (Real.hypergeomSecondOrder a b c)
  refine ⟨heval, ?_⟩
  rw [heval]
  obtain ⟨hS_neg, hp_eq⟩ := auxSlope_neg_and_hypergeomSecondOrder_eq ha hb hc
  have hL_eq : Real.log (1 - b / c) = Real.hypergeomSecondOrder a b c * auxSlope a b c :=
    (div_eq_iff hS_neg.ne).mp hp_eq.symm
  have hmu := auxMu_neg ha hb hc
  dsimp only [auxMu] at hmu; rw [hL_eq] at hmu
  have hdiv : (3 + c) / (a + 2 * c + 2) * Real.hypergeomSecondOrder a b c < 1 := by nlinarith
  have hnum_pos : 0 < a + 2 * c + 2 - (3 + c) * Real.hypergeomSecondOrder a b c := by
    have hmul := mul_lt_mul_of_pos_left hdiv ha2c2
    have hsimp : (a + 2 * c + 2) *
        ((3 + c) / (a + 2 * c + 2) * Real.hypergeomSecondOrder a b c) =
        (3 + c) * Real.hypergeomSecondOrder a b c := by field_simp [ha2c2.ne']
    linarith
  exact div_pos hnum_pos (by positivity)

/-- Strict positivity $\lambda_1(\mathrm{hypergeomSecondOrder}(a, b, c)) > 0$ for $a < 1$,
$b > 0$, and $c > \max(b, b - a)$. -/
theorem coeffLambda_one_pos_of_hypergeomSecondOrder {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c) :
    0 < coeffLambda a c (Real.hypergeomSecondOrder a b c) 1 :=
  (coeffLambda_one_hypergeomSecondOrder_pos ha hb hc).2

end Papers.arxiv_2610_13699

end
