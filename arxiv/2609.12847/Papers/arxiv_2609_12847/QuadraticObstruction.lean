module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12847.Basic
public import Papers.arxiv_2609_12847.BoundaryHardy
public import Papers.arxiv_2609_12847.HardyMajorization
public import Papers.arxiv_2609_12847.OuterFactor

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Quadratic Obstruction and Projective Coefficient Identity for `2 < λ ≤ 3`

Establishes the second-moment quadratic obstruction (Theorem 4.1) for the scalar outer factor of
a Wronskian-normalized spinor solution `Y ∈ A^∞(𝔻; ℂ²)` of the nonlinear Robin boundary problem
on the unit disk in the range `2 < λ ≤ 3` (`1 < a ≤ 2` with `a = λ - 1`), and deduces the
projective coefficient identity and nonvanishing (Proposition 4.2).

## Main declarations

- `Papers.arxiv_2609_12847.summable_quadratic_tail`:
  summability of the second-moment tail series `n² ((n - 1)² - a²) |b_n|²` for `n ≥ 3`.
- `Papers.arxiv_2609_12847.quadratic_obstruction_spinorOuterFactor`,
  `Papers.arxiv_2609_12847.quadratic_obstruction`:
  Theorem 4.1 (`\label{quadratic-obstruction}`, `\eqref{tail-general}`) for `spinorOuterFactor Y`
  and for any normalized scalar outer factor `g ∈ A^∞(𝔻)`.
- `Papers.arxiv_2609_12847.projCoeff_zero_eq`,
  `Papers.arxiv_2609_12847.projCoeff_zero_ne_zero_of_not_affine`:
  Proposition 4.2 (`\label{prop-q0-b2}`, `\eqref{eq-q0-nonzero}`):
  `det(Y'(0), Y''(0)) = 2 (λ - 1) (b₂ / b₀)` and its nonvanishing for non-affine lifts.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

namespace Papers.arxiv_2609_12847

/-! ### 1. Disk calculus helpers and second-moment tail summability -/

private lemma eqOn_closedBall_of_eqOn_ball {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (h : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    Set.EqOn f g (Metric.closedBall (0 : ℂ) 1) :=
  h.of_subset_closure hf hg Metric.ball_subset_closedBall
    (by rw [closure_ball (0 : ℂ) one_ne_zero])

private lemma iteratedDeriv_two_eq (f : ℂ → ℂ) (z : ℂ) :
    iteratedDeriv 2 f z = deriv (deriv f) z := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_two_fun (f : ℂ → ℂ) :
    iteratedDeriv 2 f = deriv (deriv f) :=
  funext (iteratedDeriv_two_eq f)

private lemma isZero_on_ball_of_sq_mul_eq_zero {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ^ 2 * f z = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z = 0 := fun z hz h0 ↦
    (mul_eq_zero.mp (hsq z hz)).resolve_left (pow_ne_zero 2 h0)
  intro z hz
  by_cases h0 : z = 0
  · subst h0
    let seq : ℕ → ℂ := fun n ↦ ((1 / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ)
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
    have htend : Tendsto seq atTop (𝓝 (0 : ℂ)) := by
      simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hlim : Tendsto (fun n : ℕ ↦ f (seq n)) atTop (𝓝 (f 0)) :=
      (hf.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self zero_lt_one))).tendsto.comp htend
    have hzero : (fun n : ℕ ↦ f (seq n)) = fun _ ↦ 0 := funext fun n ↦ by
      refine hne (seq n) ?_ (Complex.ofReal_ne_zero.mpr (by positivity))
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
      exact_mod_cast (show 1 < n + 2 by omega)
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · exact hne z hz h0

private lemma isConst_on_ball_of_deriv_eq_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = f 0 := by
  have hfd : ∀ z ∈ Metric.ball (0 : ℂ) 1, fderivWithin ℂ f (Metric.ball (0 : ℂ) 1) z = 0 := by
    intro z hz
    have hdz := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, hdz.hasDerivAt.hasFDerivAt.fderiv, hd z hz]
    ext; simp
  exact fun z hz ↦ (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hf hfd hz
    (Metric.mem_ball_self zero_lt_one)

private lemma taylorCoeff_pow_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) (k n : ℕ) :
    taylorCoeff (fun z ↦ z ^ k * f z) n = if k ≤ n then taylorCoeff f (n - k) else 0 := by
  have hpk : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ k) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_id.pow k
  rw [taylorCoeff_mul hpk hf n]
  have hpow : ∀ m : ℕ, taylorCoeff (fun z : ℂ ↦ z ^ k) m = if m = k then 1 else 0 := fun m ↦ by
    rw [taylorCoeff_def, iteratedDeriv_fun_pow_zero]
    split_ifs with hm
    · subst hm; simp [Nat.factorial_ne_zero]
    · simp
  simp_rw [hpow]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm])
      (fun hk ↦ absurd (Finset.mem_range.mpr (by omega)) hk)]
    simp
  · exact Finset.sum_eq_zero fun m hm ↦ by
      have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
      simp [hmk]

private lemma summable_weight_two_of_isAInfty {f : ℂ → ℂ} (hf : IsAInfty f) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ‖taylorCoeff f n‖ ^ 2) :=
  (((summable_pow_mul_norm_taylorCoeff_sq hf.differentiableOn hf.contDiffOn 4).sub
    ((summable_pow_mul_norm_taylorCoeff_sq hf.differentiableOn hf.contDiffOn 3).mul_left 2)).add
    (summable_pow_mul_norm_taylorCoeff_sq hf.differentiableOn hf.contDiffOn 2)).congr fun _ ↦ by
      ring

private lemma summable_quadratic_weight_of_isAInfty {f : ℂ → ℂ} (hf : IsAInfty f) (a : ℝ) :
    Summable (fun n : ℕ ↦
      (n : ℝ) ^ 2 * (((n : ℝ) - 1) ^ 2 - a ^ 2) * ‖taylorCoeff f n‖ ^ 2) :=
  ((summable_weight_two_of_isAInfty hf).sub
    ((summable_pow_mul_norm_taylorCoeff_sq hf.differentiableOn hf.contDiffOn 2).mul_left
      (a ^ 2))).congr fun _ ↦ by ring

/-- Summability of the second-moment tail series
`∑' n, (n + 3)² ((n + 2)² - a²) ‖b_{n + 3}‖²` for the scalar outer factor
`g = spinorOuterFactor Y` of any Wronskian-normalized spinor `Y ∈ A^∞(𝔻; ℂ²)`. -/
theorem summable_quadratic_tail {Y : ℂ → Fin 2 → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (a : ℝ) :
    Summable (fun n : ℕ ↦
      ((n + 3 : ℕ) : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) *
        ‖taylorCoeff (spinorOuterFactor Y) (n + 3)‖ ^ 2) := by
  have hbase := (summable_nat_add_iff 3).mpr
    (summable_quadratic_weight_of_isAInfty (isAInfty_spinorOuterFactor hY hW) a)
  exact hbase.congr fun n ↦ by
    rw [show (((n + 3 : ℕ) : ℝ) - 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]

private lemma quadratic_tail_bound_spinorOuterFactor {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hlam : lam ≠ 1) (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2) :
    ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - (lam - 1) ^ 2) *
        ‖taylorCoeff (spinorOuterFactor Y) (n + 3)‖ ^ 2 ≤
      4 * ((lam - 1) ^ 2 - 1) * ‖taylorCoeff (spinorOuterFactor Y) 2‖ ^ 2 := by
  let a : ℝ := lam - 1
  let g : ℂ → ℂ := spinorOuterFactor Y
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2
  have hg : IsAInfty g := isAInfty_spinorOuterFactor hY hW
  have hw_mono : Monotone w := fun m n hmn ↦ by
    rcases m with _ | m
    · simp only [w, Nat.cast_zero, zero_pow two_ne_zero, zero_mul]; positivity
    · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hle : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 ≤ (n : ℝ) - 1 := by linarith
      have hsub0 : 0 ≤ ((m + 1 : ℕ) : ℝ) - 1 := by linarith
      dsimp only [w]; gcongr
  have hA_sum : Summable (fun n : ℕ ↦
      w n * ∑ j : Fin 2, ‖taylorCoeff (fun z ↦ Y z j) n‖ ^ 2) := by
    simpa only [Finset.mul_sum] using
      summable_sum fun j _ ↦ summable_weight_two_of_isAInfty (hY.eval j)
  have hb_sum : Summable (fun n : ℕ ↦ w n * ‖taylorCoeff g n‖ ^ 2) :=
    summable_weight_two_of_isAInfty hg
  have h2_sum : Summable (fun n : ℕ ↦ a ^ 2 * ((n : ℝ) ^ 2 * ‖taylorCoeff g n‖ ^ 2)) :=
    (summable_pow_mul_norm_taylorCoeff_sq hg.differentiableOn hg.contDiffOn 2).mul_left (a ^ 2)
  have hineq : ∑' n : ℕ, w n * ‖taylorCoeff g n‖ ^ 2 ≤
      ∑' n : ℕ, a ^ 2 * ((n : ℝ) ^ 2 * ‖taylorCoeff g n‖ ^ 2) := by
    rw [tsum_mul_left]
    exact (spinor_spectral_majorization_weighted hY hW (fun n ↦ by dsimp only [w]; positivity)
      hw_mono hA_sum hb_sum).trans (spinor_second_moment_identity hY hW hbdry).le
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * (((n : ℝ) - 1) ^ 2 - a ^ 2) * ‖taylorCoeff g n‖ ^ 2
  have hf_tsum_le : ∑' n : ℕ, f n ≤ 0 := by
    have hsub_eq : ∑' n : ℕ, f n = (∑' n : ℕ, w n * ‖taylorCoeff g n‖ ^ 2) -
        ∑' n : ℕ, a ^ 2 * ((n : ℝ) ^ 2 * ‖taylorCoeff g n‖ ^ 2) := by
      rw [← hb_sum.tsum_sub h2_sum]; exact tsum_congr fun _ ↦ by dsimp only [f, w]; ring
    linarith
  have hsplit := (summable_quadratic_weight_of_isAInfty hg a).sum_add_tsum_nat_add 3
  have hb1 : taylorCoeff g 1 = 0 := taylorCoeff_one_spinorOuterFactor_eq_zero hY hW hbdry hlam
  have hhead : ∑ i ∈ Finset.range 3, f i = 4 * (1 - a ^ 2) * ‖taylorCoeff g 2‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [f, hb1, norm_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring
  have htail_eq : (∑' n : ℕ, f (n + 3)) =
      ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) *
        ‖taylorCoeff g (n + 3)‖ ^ 2 := tsum_congr fun n ↦ by
    dsimp only [f]; rw [show (((n + 3 : ℕ) : ℝ) - 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  rw [hhead, htail_eq] at hsplit
  linarith

private lemma affine_of_const_spinorOuterFactor {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (hconst : ∃ c : ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, spinorOuterFactor Y z = c) :
    ∃ A₀ A₁ : Fin 2 → ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁ := by
  obtain ⟨c, hc⟩ := hconst
  refine ⟨Y 0, deriv Y 0, fun z hz ↦ ?_⟩
  ext j
  have hYj : IsAInfty (fun w ↦ Y w j) := hY.eval j
  have hdg : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv (spinorOuterFactor Y) w = 0 := fun w hw ↦ by
    have hev : spinorOuterFactor Y =ᶠ[𝓝 w] fun _ ↦ c := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with ζ hζ
      exact hc ζ (Metric.ball_subset_closedBall hζ)
    rw [hev.deriv_eq, deriv_const]
  have hd2_sq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      w ^ 2 * deriv (deriv (fun ζ ↦ Y ζ j)) w = 0 := fun w hw ↦ by
    have hex := exact_hardy_eq_component hY hW hbdry hw j
    have hfun : (fun ζ ↦ spinorOuterFactor Y ζ * spinorInnerFactor Y ζ j) = fun ζ ↦ Y ζ j :=
      funext fun ζ ↦ spinorOuterFactor_mul_spinorInnerFactor_apply Y ζ j
    rw [hfun, iteratedDeriv_two_eq, hdg w hw, mul_zero, zero_mul] at hex
    exact hex
  have hd1_const : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun ζ ↦ Y ζ j) w = deriv (fun ζ ↦ Y ζ j) 0 :=
    isConst_on_ball_of_deriv_eq_zero (hYj.differentiableOn.deriv Metric.isOpen_ball)
      (isZero_on_ball_of_sq_mul_eq_zero
        ((hYj.differentiableOn.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball).continuousOn
        hd2_sq)
  let r : ℂ → ℂ := fun w ↦ Y w j - (Y 0 j + w * deriv (fun ζ ↦ Y ζ j) 0)
  have hr_holo : DifferentiableOn ℂ r (Metric.ball (0 : ℂ) 1) :=
    hYj.differentiableOn.sub ((differentiableOn_const _).add
      (differentiableOn_id.mul (differentiableOn_const _)))
  have hr_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv r w = 0 := fun w hw ↦ by
    have h1 := (hYj.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have h2 : HasDerivAt (fun ζ ↦ Y 0 j + ζ * deriv (fun ζ ↦ Y ζ j) 0)
        (deriv (fun ζ ↦ Y ζ j) 0) w := by
      simpa using ((hasDerivAt_id' w).mul_const (deriv (fun ζ ↦ Y ζ j) 0)).const_add (Y 0 j)
    rw [(h1.fun_sub h2).deriv, hd1_const w hw, sub_self]
  have hball : Set.EqOn (fun w ↦ Y w j) (fun w ↦ Y 0 j + w * deriv Y 0 j)
      (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hrw := isConst_on_ball_of_deriv_eq_zero hr_holo hr_deriv w hw
    simp only [r, zero_mul, add_zero, sub_self] at hrw
    rw [deriv_apply_eq_deriv_comp hY.differentiableOn (Metric.mem_ball_self zero_lt_one) j]
    exact sub_eq_zero.mp hrw
  have hcont_rhs : ContinuousOn (fun w ↦ Y 0 j + w * deriv Y 0 j) (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    eqOn_closedBall_of_eqOn_ball hYj.continuousOn hcont_rhs hball hz

/-! ### 2. Endpoint cubic rigidity at `a = 2` (`λ = 3`) -/

private lemma norm_neg_div_lt_one_of_cubic_ne_zero {b₀ b₃ : ℂ} (hb0 : b₀ ≠ 0)
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, b₀ + b₃ * z ^ 3 ≠ 0) :
    ‖-b₃ / b₀‖ < 1 := by
  by_contra hge
  push Not at hge
  rw [norm_div, norm_neg, one_le_div (norm_pos_iff.mpr hb0)] at hge
  have hb3_ne : b₃ ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hb0).trans_le hge)
  let w : ℂ := -b₀ / b₃
  have hw_le : ‖w‖ ≤ 1 := by
    rw [norm_div, norm_neg, div_le_one (norm_pos_iff.mpr hb3_ne)]; exact hge
  let ρ : ℝ := ‖w‖ ^ ((1 : ℝ) / 3)
  let z₀ : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * ((w.arg / 3 : ℝ) : ℂ))
  have hz₀_mem : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.rpow_le_one (norm_nonneg w) hw_le (by norm_num)
  have hz₀_cube : z₀ ^ 3 = w := by
    have hρ3 : ρ ^ 3 = ‖w‖ := by
      dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]; norm_num
    have hexp3 : Complex.exp (Complex.I * ((w.arg / 3 : ℝ) : ℂ)) ^ 3 =
        Complex.exp ((w.arg : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    dsimp only [z₀]; rw [mul_pow, ← Complex.ofReal_pow, hρ3, hexp3]
    exact Complex.norm_mul_exp_arg_mul_I w
  exact hne z₀ hz₀_mem (by rw [hz₀_cube]; dsimp only [w]; field_simp [hb3_ne]; ring)

private def cubeRootUnity : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma cubeRootUnity_pow_three : cubeRootUnity ^ 3 = 1 := by
  dsimp only [cubeRootUnity]
  rw [← Complex.exp_nat_mul,
    show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I]

private lemma norm_cubeRootUnity : ‖cubeRootUnity‖ = 1 := by
  dsimp only [cubeRootUnity]
  rw [show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma one_add_cubeRootUnity_add_sq : 1 + cubeRootUnity + cubeRootUnity ^ 2 = 0 := by
  have hne : cubeRootUnity - 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    dsimp only [cubeRootUnity] at him
    rw [show 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hprod : (cubeRootUnity - 1) * (1 + cubeRootUnity + cubeRootUnity ^ 2) = 0 := by
    calc (cubeRootUnity - 1) * (1 + cubeRootUnity + cubeRootUnity ^ 2)
        = cubeRootUnity ^ 3 - 1 := by ring
      _ = 0 := by rw [cubeRootUnity_pow_three, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_left hne

private def endpointCoeff (b₀ b₃ : ℂ) (k : ℕ) : ℂ :=
  (b₀ ^ 2)⁻¹ * (((k + 1 : ℕ) : ℂ) / ((3 * k + 1 : ℕ) : ℂ)) * (-b₃ / b₀) ^ k

private def endpointSeries (b₀ b₃ : ℂ) (n : ℕ) : ℂ :=
  if n % 3 = 1 then endpointCoeff b₀ b₃ (n / 3) else 0

private lemma endpoint_antideriv_props {b₀ b₃ : ℂ} (hb0 : b₀ ≠ 0) (hr : ‖-b₃ / b₀‖ < 1) :
    let H : ℂ → ℂ := powerSeriesSum (endpointSeries b₀ b₃)
    IsAInfty H ∧ H 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv H z = ((b₀ + b₃ * z ^ 3) ^ 2)⁻¹) ∧
      (∀ z : ℂ, H (cubeRootUnity * z) = cubeRootUnity * H z) ∧
      (∀ n : ℕ, taylorCoeff H n = endpointSeries b₀ b₃ n) := by
  intro H
  let r : ℂ := -b₃ / b₀
  let aH : ℕ → ℂ := endpointSeries b₀ b₃
  have hstride : ∀ k : ℕ, aH (3 * k + 1) = endpointCoeff b₀ b₃ k := fun k ↦ by
    simp only [aH, endpointSeries, show (3 * k + 1) % 3 = 1 by omega, ↓reduceIte,
      show (3 * k + 1) / 3 = k by omega]
  have hinj : Function.Injective (fun k : ℕ ↦ 3 * k + 1) := fun k₁ k₂ h ↦ by
    dsimp only at h; omega
  have hrange : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 3 * k + 1) → aH n = 0 := fun n hn ↦ by
    have hne1 : n % 3 ≠ 1 := fun h1 ↦ hn ⟨n / 3, by dsimp only; omega⟩
    simp [aH, endpointSeries, hne1]
  have haH_rd : RapidDecay aH := by
    rw [rapidDecay_iff]
    intro m
    rw [← hinj.summable_iff (f := fun n : ℕ ↦ ‖aH n‖ * (n : ℝ) ^ m) fun n hn ↦ by
      simp [hrange n hn], ← summable_nat_add_iff 1]
    have hr_norm : ‖‖r‖‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg r)]; exact hr
    have hgeom : Summable (fun k : ℕ ↦
        (‖(b₀ ^ 2)⁻¹‖ * (4 : ℝ) ^ m) * (((k + 1 : ℕ) : ℝ) ^ m * ‖r‖ ^ (k + 1))) :=
      ((summable_nat_add_iff 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m hr_norm)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ by dsimp only [Function.comp_def]; positivity)
      (fun k ↦ ?_) hgeom
    dsimp only [Function.comp_def]
    rw [hstride (k + 1), endpointCoeff, norm_mul, norm_mul, norm_div, Complex.norm_natCast,
      Complex.norm_natCast, norm_pow]
    have hfrac : (((k + 1) + 1 : ℕ) : ℝ) / ((3 * (k + 1) + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (show (k + 1) + 1 ≤ 3 * (k + 1) + 1 by omega)
    have hpow : ((3 * (k + 1) + 1 : ℕ) : ℝ) ^ m ≤ (4 : ℝ) ^ m * ((k + 1 : ℕ) : ℝ) ^ m := by
      rw [← mul_pow]; gcongr; exact_mod_cast (show 3 * (k + 1) + 1 ≤ 4 * (k + 1) by omega)
    calc ‖(b₀ ^ 2)⁻¹‖ * ((((k + 1) + 1 : ℕ) : ℝ) / ((3 * (k + 1) + 1 : ℕ) : ℝ)) *
            ‖r‖ ^ (k + 1) * ((3 * (k + 1) + 1 : ℕ) : ℝ) ^ m
        ≤ ‖(b₀ ^ 2)⁻¹‖ * 1 * ‖r‖ ^ (k + 1) * ((4 : ℝ) ^ m * ((k + 1 : ℕ) : ℝ) ^ m) := by gcongr
      _ = (‖(b₀ ^ 2)⁻¹‖ * (4 : ℝ) ^ m) * (((k + 1 : ℕ) : ℝ) ^ m * ‖r‖ ^ (k + 1)) := by ring
  have hH_cd : ContDiffOn ℂ ∞ H (Metric.closedBall (0 : ℂ) 1) := haH_rd.contDiffOn_powerSeriesSum
  have hH_ainf : IsAInfty H := by
    rw [isAInfty_iff]
    exact ⟨(hH_cd.differentiableOn (by simp)).mono Metric.ball_subset_closedBall,
      hH_cd.restrict_scalars ℝ⟩
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [powerSeriesSum_zero]; simp [endpointSeries]
  have hH_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv H z = ((b₀ + b₃ * z ^ 3) ^ 2)⁻¹ := by
    intro z hz
    have hterm : HasDerivAt H (∑' n : ℕ, aH n * ((n : ℂ) * z ^ (n - 1))) z := by
      rw [show H = fun w ↦ ∑' n : ℕ, aH n * w ^ n from funext (powerSeriesSum_def aH)]
      refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ ↦ ‖aH n‖ * (n : ℝ) ^ 1)
        ((rapidDecay_iff.mp haH_rd) 1) Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (aH n))
        (fun n y hy ↦ ?_) (Metric.mem_ball_self zero_lt_one)
        (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          simp [zero_pow (show n ≠ 0 by simpa using hn)]) hz
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, pow_one]
      have hy1 : ‖y‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le
      calc ‖aH n‖ * ((n : ℝ) * ‖y‖ ^ (n - 1)) ≤ ‖aH n‖ * ((n : ℝ) * 1) := by gcongr
        _ = ‖aH n‖ * (n : ℝ) := by ring
    rw [hterm.deriv, ← hinj.tsum_eq (fun n hn ↦ by by_contra h; exact hn (by simp [hrange n h]))]
    have hrew : (fun k : ℕ ↦ aH (3 * k + 1) * (((3 * k + 1 : ℕ) : ℂ) * z ^ (3 * k + 1 - 1))) =
        fun k : ℕ ↦ (b₀ ^ 2)⁻¹ * (((k + 1).choose 1 : ℂ) * (r * z ^ 3) ^ k) := funext fun k ↦ by
      rw [hstride k, endpointCoeff, Nat.add_sub_cancel, Nat.choose_one_right, mul_pow, ← pow_mul]
      have hne : ((3 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (3 * k)
      dsimp only [r]; field_simp [hne]
    have hrz : ‖r * z ^ 3‖ < 1 := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [norm_mul, norm_pow]
      calc ‖r‖ * ‖z‖ ^ 3 ≤ ‖r‖ * 1 ^ 3 := by gcongr
        _ = ‖r‖ := by ring
        _ < 1 := hr
    rw [hrew, tsum_mul_left, (hasSum_choose_mul_geometric_of_norm_lt_one (1 : ℕ) hrz).tsum_eq,
      show (1 : ℕ) + 1 = 2 from rfl, one_div, ← mul_inv, mul_comm]
    congr 1
    rw [← mul_pow, mul_comm, show b₀ * (1 - r * z ^ 3) = b₀ + b₃ * z ^ 3 by
      dsimp only [r]; field_simp [hb0]; ring]
  have hH_sym : ∀ z : ℂ, H (cubeRootUnity * z) = cubeRootUnity * H z := fun z ↦ by
    dsimp only [H]
    rw [powerSeriesSum_def, powerSeriesSum_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n % 3 = 1
    · have hpow : cubeRootUnity ^ n = cubeRootUnity := by
        conv_lhs =>
          rw [show n = 3 * (n / 3) + 1 by omega, pow_add, pow_mul, cubeRootUnity_pow_three,
            one_pow, one_mul, pow_one]
      rw [mul_pow, hpow]; ring
    · simp [endpointSeries, hn]
  have hH_tc : ∀ n : ℕ, taylorCoeff H n = aH n := by
    let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ aH
    have hrad : (1 : ℝ≥0∞) ≤ p.radius :=
      FormalMultilinearSeries.le_radius_of_summable_norm p (r := 1) (by
        simpa [p, FormalMultilinearSeries.ofScalars_norm] using (rapidDecay_iff.mp haH_rd) 0)
    have hpsum : p.sum = H := funext fun z ↦ by
      dsimp only [H]; rw [powerSeriesSum_def, FormalMultilinearSeries.sum]
      exact tsum_congr fun _ ↦ by simp [p, aH, mul_comm]
    have hps : HasFPowerSeriesOnBall H p 0 p.radius := by
      rw [← hpsum]; exact p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)
    intro n
    have hfact := hps.factorial_smul (1 : ℂ) n
    rw [show p n (fun _ ↦ (1 : ℂ)) = aH n by simp [p], nsmul_eq_mul,
      ← iteratedDeriv_eq_iteratedFDeriv] at hfact
    rw [taylorCoeff_def, div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero n), mul_comm]
    exact hfact.symm
  exact ⟨hH_ainf, hH0, hH_deriv, hH_sym, hH_tc⟩

private lemma endpoint_inner_eq_affine_H {Y : ℂ → Fin 2 → ℂ} {b₀ b₃ : ℂ} {H : ℂ → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = 3 * vecNormSq (Y z) - 2)
    (hg_cubic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, spinorOuterFactor Y z = b₀ + b₃ * z ^ 3)
    (hH_ainf : IsAInfty H) (hH0 : H 0 = 0)
    (hH_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv H z = ((b₀ + b₃ * z ^ 3) ^ 2)⁻¹) :
    ∃ U V : Fin 2 → ℂ, V ≠ 0 ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, spinorInnerFactor Y z = U + H z • V := by
  let g : ℂ → ℂ := spinorOuterFactor Y
  let X : ℂ → Fin 2 → ℂ := spinorInnerFactor Y
  have hg : IsAInfty g := isAInfty_spinorOuterFactor hY hW
  have hX : IsAInfty X := isAInfty_spinorInnerFactor hY hW
  have hg_d1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = 3 * b₃ * z ^ 2 := fun z hz ↦ by
    have hev : g =ᶠ[𝓝 z] fun w ↦ b₀ + b₃ * w ^ 3 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1,
        Metric.isOpen_ball.mem_nhds hz, fun w hw ↦ hg_cubic w (Metric.ball_subset_closedBall hw)⟩
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun w ↦ b₀ + b₃ * w ^ 3) (3 * b₃ * z ^ 2) z := by
      convert ((hasDerivAt_pow 3 z).const_mul b₃).const_add b₀ using 1; push_cast; ring
    exact hd.deriv
  have hg_d2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 g z = 6 * b₃ * z := fun z hz ↦ by
    rw [iteratedDeriv_two_eq]
    have hev : deriv g =ᶠ[𝓝 z] fun w ↦ 3 * b₃ * w ^ 2 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1,
        Metric.isOpen_ball.mem_nhds hz, hg_d1⟩
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun w ↦ 3 * b₃ * w ^ 2) (6 * b₃ * z) z := by
      convert (hasDerivAt_pow 2 z).const_mul (3 * b₃) using 1; push_cast; ring
    exact hd.deriv
  let U : Fin 2 → ℂ := X 0
  let V : Fin 2 → ℂ := fun j ↦ g 0 ^ 2 * deriv (fun w ↦ X w j) 0
  have hX_comp : ∀ j : Fin 2, ∀ z ∈ Metric.ball (0 : ℂ) 1, X z j = U j + H z * V j := by
    intro j
    let xj : ℂ → ℂ := fun w ↦ X w j
    have hxj : IsAInfty xj := hX.eval j
    have hconst_prod : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ^ 2 * deriv xj z = V j := by
      have hd2_diff_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          z ^ 2 * (iteratedDeriv 2 (fun w ↦ g w * xj w) z - iteratedDeriv 2 g z * xj z) = 0 := by
        intro z hz
        have hex := exact_hardy_eq_component hY hW hbdry hz j
        rw [show ((3 - 1 : ℝ) : ℂ) = 2 by norm_num] at hex
        rw [mul_sub, hex, hg_d1 z hz, hg_d2 z hz]; ring
      have hcont_diff : ContinuousOn
          (fun z ↦ iteratedDeriv 2 (fun w ↦ g w * xj w) z - iteratedDeriv 2 g z * xj z)
          (Metric.ball (0 : ℂ) 1) := by
        have hgx : DifferentiableOn ℂ (fun w ↦ g w * xj w) (Metric.ball (0 : ℂ) 1) :=
          hg.differentiableOn.mul hxj.differentiableOn
        have h1 : ContinuousOn (iteratedDeriv 2 (fun w ↦ g w * xj w))
            (Metric.ball (0 : ℂ) 1) := by
          rw [iteratedDeriv_two_fun]
          exact ((hgx.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball).continuousOn
        have h2 : ContinuousOn (iteratedDeriv 2 g) (Metric.ball (0 : ℂ) 1) := by
          rw [iteratedDeriv_two_fun]
          exact ((hg.differentiableOn.deriv Metric.isOpen_ball).deriv
            Metric.isOpen_ball).continuousOn
        exact h1.sub (h2.mul hxj.differentiableOn.continuousOn)
      refine isConst_on_ball_of_deriv_eq_zero
        ((hg.differentiableOn.pow 2).mul (hxj.differentiableOn.deriv Metric.isOpen_ball)) ?_
      intro z hz
      have hnhds := Metric.isOpen_ball.mem_nhds hz
      have hdg1 := (hg.differentiableOn.differentiableAt hnhds).hasDerivAt
      have hdx1 := (hxj.differentiableOn.differentiableAt hnhds).hasDerivAt
      have hdg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g z) z := by
        rw [iteratedDeriv_two_eq]
        exact ((hg.differentiableOn.deriv Metric.isOpen_ball).differentiableAt hnhds).hasDerivAt
      have hdx2 : HasDerivAt (deriv xj) (iteratedDeriv 2 xj z) z := by
        rw [iteratedDeriv_two_eq]
        exact ((hxj.differentiableOn.deriv Metric.isOpen_ball).differentiableAt hnhds).hasDerivAt
      have hev : deriv (fun w ↦ g w * xj w) =ᶠ[𝓝 z]
          fun w ↦ deriv g w * xj w + g w * deriv xj w := by
        filter_upwards [hnhds] with w hw
        have hw_n := Metric.isOpen_ball.mem_nhds hw
        exact ((hg.differentiableOn.differentiableAt hw_n).hasDerivAt.fun_mul
          (hxj.differentiableOn.differentiableAt hw_n).hasDerivAt).deriv
      have hd_sq : HasDerivAt (fun w ↦ g w ^ 2) (2 * g z * deriv g z) z := by
        convert hdg1.pow 2 using 1; norm_num
      have hzero := isZero_on_ball_of_sq_mul_eq_zero hcont_diff hd2_diff_sq z hz
      rw [iteratedDeriv_two_eq, hev.deriv_eq,
        ((hdg2.fun_mul hdx1).fun_add (hdg1.fun_mul hdx2)).deriv] at hzero
      rw [(hd_sq.fun_mul hdx2).deriv]
      linear_combination g z * hzero
    have hdiff_holo : DifferentiableOn ℂ (fun w ↦ xj w - H w * V j) (Metric.ball (0 : ℂ) 1) :=
      hxj.differentiableOn.sub (hH_ainf.differentiableOn.mul (differentiableOn_const (V j)))
    have hdiff_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv (fun w ↦ xj w - H w * V j) z = 0 := fun z hz ↦ by
      have hnhds := Metric.isOpen_ball.mem_nhds hz
      have hdx := (hxj.differentiableOn.differentiableAt hnhds).hasDerivAt
      have hdH := (hH_ainf.differentiableOn.differentiableAt hnhds).hasDerivAt
      rw [(hdx.fun_sub (hdH.mul_const (V j))).deriv, hH_deriv z hz,
        ← hg_cubic z (Metric.ball_subset_closedBall hz), ← hconst_prod z hz,
        inv_mul_cancel_left₀
          (pow_ne_zero 2 (spinorOuterFactor_ne_zero Y z (Metric.ball_subset_closedBall hz))),
        sub_self]
    intro z hz
    have h := isConst_on_ball_of_deriv_eq_zero hdiff_holo hdiff_zero z hz
    rw [hH0, zero_mul, sub_zero] at h
    exact sub_eq_iff_eq_add.mp h
  have hX_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, X z = U + H z • V := fun z hz ↦ by
    ext j
    have hcont_rhs : ContinuousOn (fun w ↦ U j + H w * V j) (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_const.add (hH_ainf.continuousOn.mul continuousOn_const)
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      eqOn_closedBall_of_eqOn_ball (hX.eval j).continuousOn hcont_rhs (hX_comp j) hz
  have hV_ne : V ≠ 0 := by
    have hV_eq : V = g 0 ^ 2 • deriv X 0 := by
      ext j; simp only [V, Pi.smul_apply, smul_eq_mul]
      rw [deriv_apply_eq_deriv_comp hX.differentiableOn (Metric.mem_ball_self zero_lt_one) j]
    have hdet : wronskianDet V U = 1 := by
      have hg0_ne : g 0 ^ 2 ≠ 0 :=
        pow_ne_zero 2 (spinorOuterFactor_ne_zero Y 0 (Metric.mem_closedBall_self zero_le_one))
      have hw0 := wronskianDet_spinorInnerFactor hY hW (Metric.mem_ball_self zero_lt_one)
      rw [hV_eq, wronskianDet_def]; simp only [Pi.smul_apply, smul_eq_mul]
      calc g 0 ^ 2 * deriv X 0 0 * U 1 - g 0 ^ 2 * deriv X 0 1 * U 0
          = g 0 ^ 2 * wronskianDet (deriv X 0) (X 0) := by rw [wronskianDet_def]; ring
        _ = g 0 ^ 2 * (g 0 ^ 2)⁻¹ := by rw [hw0]
        _ = 1 := mul_inv_cancel₀ hg0_ne
    intro hV0; rw [hV0, wronskianDet_def] at hdet; simp at hdet
  exact ⟨U, V, hV_ne, hX_cb⟩

private lemma vecNormSq_add_smul (U V : Fin 2 → ℂ) (α : ℂ) :
    vecNormSq (U + α • V) =
      vecNormSq U + 2 * (α * hermInner V U).re + ‖α‖ ^ 2 * vecNormSq V := by
  have h : (vecNormSq (U + α • V) : ℂ) =
      (vecNormSq U : ℂ) + (α * hermInner V U + star (α * hermInner V U)) +
        ((‖α‖ ^ 2 * vecNormSq V : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj' α,
      ← hermInner_self, ← hermInner_self, ← hermInner_self]
    simp only [hermInner_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul,
      Complex.star_def, starRingEnd_self_apply]
    ring
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
  linarith

private lemma endpoint_norm_sq_H_const {Y : ℂ → Fin 2 → ℂ} {U V : Fin 2 → ℂ} {H : ℂ → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hV_ne : V ≠ 0)
    (hX_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, spinorInnerFactor Y z = U + H z • V)
    (hH_sym : ∀ z : ℂ, H (cubeRootUnity * z) = cubeRootUnity * H z) :
    ∃ C : ℝ, ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖H z‖ ^ 2 = C := by
  have hV_pos : 0 < vecNormSq V := vecNormSq_pos_iff.mpr hV_ne
  refine ⟨(1 - vecNormSq U) / vecNormSq V, fun z hz ↦ ?_⟩
  have hωk_sp : ∀ k : ℕ, cubeRootUnity ^ k * z ∈ Metric.sphere (0 : ℂ) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_pow, norm_cubeRootUnity, one_pow,
      one_mul, mem_sphere_zero_iff_norm.mp hz]
  have hHk : ∀ k : ℕ, H (cubeRootUnity ^ k * z) = cubeRootUnity ^ k * H z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, hH_sym, ih]; ring
  have h1 : ∀ k : ℕ, 1 = vecNormSq U + 2 * (cubeRootUnity ^ k * (H z * hermInner V U)).re +
      ‖H z‖ ^ 2 * vecNormSq V := fun k ↦ by
    have hsp := vecNormSq_spinorInnerFactor_on_sphere hY hW (hωk_sp k)
    rw [hX_eq _ (Metric.sphere_subset_closedBall (hωk_sp k)), hHk k, vecNormSq_add_smul,
      norm_mul, norm_pow, norm_cubeRootUnity, one_pow, one_mul, mul_assoc] at hsp
    exact hsp.symm
  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) (h1 0) (h1 1)) (h1 2)
  have hcross : (cubeRootUnity ^ 0 * (H z * hermInner V U)).re +
      (cubeRootUnity ^ 1 * (H z * hermInner V U)).re +
      (cubeRootUnity ^ 2 * (H z * hermInner V U)).re = 0 := by
    rw [← Complex.add_re, ← Complex.add_re,
      show cubeRootUnity ^ 0 * (H z * hermInner V U) + cubeRootUnity ^ 1 * (H z * hermInner V U) +
        cubeRootUnity ^ 2 * (H z * hermInner V U) =
        (1 + cubeRootUnity + cubeRootUnity ^ 2) * (H z * hermInner V U) by ring,
      one_add_cubeRootUnity_add_sq, zero_mul, Complex.zero_re]
  rw [eq_div_iff hV_pos.ne']
  linarith

private lemma endpoint_cubic_forces_b3_zero {Y : ℂ → Fin 2 → ℂ} {b₃ : ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = 3 * vecNormSq (Y z) - 2)
    (hg_cubic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      spinorOuterFactor Y z = spinorOuterFactor Y 0 + b₃ * z ^ 3) :
    b₃ = 0 := by
  let b₀ : ℂ := spinorOuterFactor Y 0
  have hb0_re : 0 < b₀.re := spinorOuterFactor_zero_re_pos Y
  have hb0_ne : b₀ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hb0_re; exact lt_irrefl 0 hb0_re
  have hb0_conj : starRingEnd ℂ b₀ = b₀ :=
    Complex.ext (by simp) (by simp [b₀, spinorOuterFactor_zero_im Y])
  have hr_lt : ‖-b₃ / b₀‖ < 1 :=
    norm_neg_div_lt_one_of_cubic_ne_zero hb0_ne fun z hz ↦ by
      rw [← hg_cubic z hz]; exact spinorOuterFactor_ne_zero Y z hz
  let r : ℂ := -b₃ / b₀
  let H : ℂ → ℂ := powerSeriesSum (endpointSeries b₀ b₃)
  obtain ⟨hH_ainf, hH0, hH_deriv, hH_sym, hH_tc⟩ := endpoint_antideriv_props hb0_ne hr_lt
  obtain ⟨U, V, hV_ne, hX_eq⟩ :=
    endpoint_inner_eq_affine_H hY hW hbdry hg_cubic hH_ainf hH0 hH_deriv
  obtain ⟨C, hH_norm⟩ := endpoint_norm_sq_H_const hY hW hV_ne hX_eq hH_sym
  let μ := AddCircle.haarAddCircle (T := 1)
  let f₁ : TauCeti.HardySpace :=
    hardyOfDiskCont H hH_ainf.differentiableOn hH_ainf.continuousOn
  let f₂ : TauCeti.HardySpace :=
    hardyOfDiskCont (fun z ↦ z ^ 3 * H z)
      ((differentiableOn_id.pow 3).mul hH_ainf.differentiableOn)
      ((continuousOn_id.pow 3).mul hH_ainf.continuousOn)
  let e₀ : TauCeti.HardySpace :=
    hardyOfDiskCont (fun _ ↦ (1 : ℂ)) (differentiableOn_const 1) continuousOn_const
  let e₃ : TauCeti.HardySpace :=
    hardyOfDiskCont (fun z ↦ z ^ 3) (differentiableOn_id.pow 3) (continuousOn_id.pow 3)
  have hcoe : ∀ (f : ℂ → ℂ) (hh : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
      (hc : ContinuousOn f (Metric.closedBall (0 : ℂ) 1)),
      (hardyOfDiskCont f hh hc : Lp ℂ 2 μ) =ᵐ[μ] fun t ↦ f (AddCircle.toCircle t) :=
    fun f hh hc ↦ by rw [hardyOfDiskCont_def]; exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ _
  have hinner_zero : inner ℂ f₁ f₂ = 0 := by
    have hf_eq : inner ℂ f₁ f₂ = (C : ℂ) * inner ℂ e₀ e₃ := by
      rw [← TauCeti.hardySubmodule.subtypeₗᵢ.inner_map_map f₁ f₂,
        ← TauCeti.hardySubmodule.subtypeₗᵢ.inner_map_map e₀ e₃,
        Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, Submodule.subtype_apply,
        Submodule.subtype_apply, Submodule.subtype_apply,
        L2.inner_def, L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hcoe H _ _, hcoe (fun z ↦ z ^ 3 * H z) _ _, hcoe (fun _ ↦ 1) _ _,
        hcoe (fun z ↦ z ^ 3) _ _] with t ht1 ht2 ht0 ht3
      rw [ht1, ht2, ht0, ht3, RCLike.inner_apply, RCLike.inner_apply, map_one]
      have hz_sp : (AddCircle.toCircle t : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
      have hnorm : starRingEnd ℂ (H (AddCircle.toCircle t)) * H (AddCircle.toCircle t) =
          (C : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, hH_norm (AddCircle.toCircle t) hz_sp]
      calc (AddCircle.toCircle t : ℂ) ^ 3 * H (AddCircle.toCircle t) *
              starRingEnd ℂ (H (AddCircle.toCircle t))
          = (starRingEnd ℂ (H (AddCircle.toCircle t)) * H (AddCircle.toCircle t)) *
              (AddCircle.toCircle t : ℂ) ^ 3 := by ring
        _ = (C : ℂ) * ((AddCircle.toCircle t : ℂ) ^ 3 * 1) := by rw [hnorm]; ring
    have he_zero : inner ℂ e₀ e₃ = 0 := by
      rw [inner_eq_tsum_hardyBasis_repr]
      have hz : (fun n : ℕ ↦ starRingEnd ℂ (TauCeti.hardyBasis.repr e₀ n) *
          TauCeti.hardyBasis.repr e₃ n) = fun _ ↦ 0 := funext fun n ↦ by
        dsimp only [e₀, e₃]
        rw [hardyBasis_repr_hardyOfDiskCont, hardyBasis_repr_hardyOfDiskCont]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [taylorCoeff_zero]
        · simp [taylorCoeff_def, iteratedDeriv_const, hn]
      rw [hz, tsum_zero]
    rw [hf_eq, he_zero, mul_zero]
  have hparseval : inner ℂ f₁ f₂ =
      ∑' k : ℕ, starRingEnd ℂ (endpointCoeff b₀ b₃ (k + 1)) * endpointCoeff b₀ b₃ k := by
    rw [inner_eq_tsum_hardyBasis_repr]
    dsimp only [f₁, f₂, H]
    simp_rw [hardyBasis_repr_hardyOfDiskCont,
      taylorCoeff_pow_mul hH_ainf.differentiableOn 3, hH_tc]
    have hinj : Function.Injective (fun k : ℕ ↦ 3 * k + 4) := fun k₁ k₂ h ↦ by
      dsimp only at h; omega
    have hsupp : Function.support (fun n : ℕ ↦ starRingEnd ℂ (endpointSeries b₀ b₃ n) *
        if 3 ≤ n then endpointSeries b₀ b₃ (n - 3) else 0) ⊆
        Set.range (fun k : ℕ ↦ 3 * k + 4) := fun n hn ↦ by
      by_contra hnot; apply hn
      by_cases h3 : 3 ≤ n
      · have hmod : n % 3 ≠ 1 := fun h1 ↦ hnot ⟨(n - 4) / 3, by dsimp only; omega⟩
        simp [endpointSeries, hmod]
      · simp [h3]
    rw [← hinj.tsum_eq hsupp]
    exact tsum_congr fun k ↦ by
      simp only [endpointSeries, show (3 * k + 4) % 3 = 1 by omega,
        show (3 * k + 4) / 3 = k + 1 by omega, show 3 ≤ 3 * k + 4 by omega,
        show (3 * k + 4 - 3) % 3 = 1 by omega, show (3 * k + 4 - 3) / 3 = k by omega, ↓reduceIte]
  let q : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) /
      (((3 * k + 4 : ℕ) : ℝ) * ((3 * k + 1 : ℕ) : ℝ)) * (‖r‖ ^ 2) ^ k
  have hq_nonneg : ∀ k : ℕ, 0 ≤ q k := fun k ↦ by dsimp only [q]; positivity
  have hq_sum : Summable q := by
    refine Summable.of_nonneg_of_le hq_nonneg (fun k ↦ ?_)
      (summable_geometric_of_lt_one (sq_nonneg ‖r‖) (by nlinarith [norm_nonneg r, hr_lt]))
    have hfrac : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) /
        (((3 * k + 4 : ℕ) : ℝ) * ((3 * k + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : ((k + 2 : ℕ) : ℝ) ≤ ((3 * k + 4 : ℕ) : ℝ) := by
        exact_mod_cast (show k + 2 ≤ 3 * k + 4 by omega)
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((3 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k + 1 ≤ 3 * k + 1 by omega)
      nlinarith
    simpa only [q, one_mul] using
      mul_le_mul_of_nonneg_right hfrac (by positivity : 0 ≤ (‖r‖ ^ 2) ^ k)
  have hterm : ∀ k : ℕ, starRingEnd ℂ (endpointCoeff b₀ b₃ (k + 1)) * endpointCoeff b₀ b₃ k =
      (starRingEnd ℂ r * (b₀ ^ 4)⁻¹) * (q k : ℂ) := fun k ↦ by
    dsimp only [endpointCoeff, q, r]
    have hpow_r : starRingEnd ℂ ((-b₃ / b₀) ^ (k + 1)) * (-b₃ / b₀) ^ k =
        starRingEnd ℂ (-b₃ / b₀) * (((‖-b₃ / b₀‖ : ℂ) ^ 2) ^ k) := by
      rw [pow_succ', map_mul, mul_assoc, map_pow, ← mul_pow, Complex.conj_mul']
    have hb0_inv : starRingEnd ℂ ((b₀ ^ 2)⁻¹) * (b₀ ^ 2)⁻¹ = (b₀ ^ 4)⁻¹ := by
      rw [map_inv₀, map_pow, hb0_conj, ← mul_inv]; congr 1; ring
    have h1 : (((k + 1) + 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) := rfl
    have h2 : ((3 * (k + 1) + 1 : ℕ) : ℂ) = ((3 * k + 4 : ℕ) : ℂ) := rfl
    rw [map_mul, map_mul, map_div₀, Complex.conj_natCast, Complex.conj_natCast, h1, h2]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    calc _ = (starRingEnd ℂ ((b₀ ^ 2)⁻¹) * (b₀ ^ 2)⁻¹) *
            (starRingEnd ℂ ((-b₃ / b₀) ^ (k + 1)) * (-b₃ / b₀) ^ k) *
            ((((k + 2 : ℕ) : ℂ) / ((3 * k + 4 : ℕ) : ℂ)) *
              (((k + 1 : ℕ) : ℂ) / ((3 * k + 1 : ℕ) : ℂ))) := by ring
      _ = _ := by rw [hb0_inv, hpow_r, div_mul_div_comm]; ring
  have hprod_zero : (starRingEnd ℂ r * (b₀ ^ 4)⁻¹) * ((∑' k : ℕ, q k : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    simpa only [hterm] using hparseval.symm.trans hinner_zero
  have hq_pos : 0 < ∑' k : ℕ, q k :=
    (show (0 : ℝ) < q 0 by dsimp only [q]; norm_num).trans_le
      (hq_sum.le_tsum 0 fun k _ ↦ hq_nonneg k)
  have hr_conj_zero : starRingEnd ℂ r = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod_zero).resolve_right
      (Complex.ofReal_ne_zero.mpr hq_pos.ne'))).resolve_right (inv_ne_zero (pow_ne_zero 4 hb0_ne))
  have hr_zero : r = 0 := by simpa using congrArg (starRingEnd ℂ) hr_conj_zero
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp hr_zero).resolve_right hb0_ne)

/-! ### 3. Theorem 4.1: Quadratic obstruction for `2 < λ ≤ 3` -/

/-- Second-moment quadratic obstruction for the canonical scalar outer factor: for `2 < λ ≤ 3`
(equivalently `1 < a ≤ 2` where `a = λ - 1`), the scalar outer factor `g = spinorOuterFactor Y`
of a Wronskian-normalized spinor solution `Y ∈ A^∞(𝔻; ℂ²)` satisfies `b₁ = 0`, and either `g` is
constant (forcing `Y` to be affine) or `b₂ ≠ 0` and the second-moment tail bound
`∑' n, (n + 3)² ((n + 2)² - a²) ‖b_{n + 3}‖² ≤ 4 (a² - 1) ‖b₂‖²` holds. -/
theorem quadratic_obstruction_spinorOuterFactor {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hlam2 : 2 < lam) (hlam3 : lam ≤ 3)
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2) :
    let a : ℝ := lam - 1
    taylorCoeff (spinorOuterFactor Y) 1 = 0 ∧
      Xor
        ((∃ c : ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, spinorOuterFactor Y z = c) ∧
          ∃ A₀ A₁ : Fin 2 → ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁)
        (taylorCoeff (spinorOuterFactor Y) 2 ≠ 0 ∧
          Summable (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) *
            ‖taylorCoeff (spinorOuterFactor Y) (n + 3)‖ ^ 2) ∧
          ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) *
              ‖taylorCoeff (spinorOuterFactor Y) (n + 3)‖ ^ 2 ≤
            4 * (a ^ 2 - 1) * ‖taylorCoeff (spinorOuterFactor Y) 2‖ ^ 2) := by
  dsimp only
  let a : ℝ := lam - 1
  let g : ℂ → ℂ := spinorOuterFactor Y
  have hlam1 : lam ≠ 1 := by linarith
  have hb1 : taylorCoeff g 1 = 0 := taylorCoeff_one_spinorOuterFactor_eq_zero hY hW hbdry hlam1
  refine ⟨hb1, ?_⟩
  by_cases hconst : ∃ c : ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = c
  · left
    refine ⟨⟨hconst, affine_of_const_spinorOuterFactor hY hW hbdry hconst⟩, fun hq ↦ hq.1 ?_⟩
    obtain ⟨c, hc⟩ := hconst
    have heq : Set.EqOn g (fun _ ↦ c) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      hc z (Metric.ball_subset_closedBall hz)
    rw [taylorCoeff_def,
      heq.iteratedDeriv_of_isOpen Metric.isOpen_ball 2 (Metric.mem_ball_self zero_lt_one)]
    simp [iteratedDeriv_const]
  · right
    have hsum := summable_quadratic_tail hY hW a
    have htail := quadratic_tail_bound_spinorOuterFactor hlam1 hY hW hbdry
    refine ⟨⟨?_, hsum, htail⟩, fun hp ↦ hconst hp.1⟩
    intro hb2
    change taylorCoeff g 2 = 0 at hb2
    rw [hb2, norm_zero, zero_pow two_ne_zero, mul_zero] at htail
    have hg : IsAInfty g := isAInfty_spinorOuterFactor hY hW
    have ha_le : a ≤ 2 := by dsimp only [a]; linarith
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ ((n + 3 : ℕ) : ℝ) ^ 2 *
        (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) * ‖taylorCoeff g (n + 3)‖ ^ 2 := fun n ↦ by
      have h2le : a ≤ ((n + 2 : ℕ) : ℝ) := ha_le.trans (by exact_mod_cast (by omega : 2 ≤ n + 2))
      have hsq : 0 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2 := by nlinarith
      positivity
    have hterm_zero : ∀ n : ℕ, ((n + 3 : ℕ) : ℝ) ^ 2 *
        (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) * ‖taylorCoeff g (n + 3)‖ ^ 2 = 0 := fun n ↦
      le_antisymm ((hsum.le_tsum n fun k _ ↦ hterm_nonneg k).trans htail) (hterm_nonneg n)
    have hbn_zero_ge4 : ∀ m : ℕ, taylorCoeff g (m + 4) = 0 := fun m ↦ by
      have h3le : (3 : ℝ) ≤ ((m + 1 + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 3 ≤ m + 1 + 2 by omega)
      have hsq : 0 < ((m + 1 + 2 : ℕ) : ℝ) ^ 2 - a ^ 2 := by nlinarith
      have hpos : 0 < ((m + 1 + 3 : ℕ) : ℝ) ^ 2 * (((m + 1 + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) := by
        positivity
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp (hterm_zero (m + 1))).resolve_left hpos.ne'))
    have hg_cubic : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = g 0 + taylorCoeff g 3 * z ^ 3 := by
      refine eqOn_closedBall_of_eqOn_ball hg.continuousOn
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 3))) fun z hz ↦ ?_
      rw [← (hasSum_taylorCoeff_mul_pow hg.differentiableOn hz).tsum_eq,
        tsum_eq_sum (s := Finset.range 4) fun n hn ↦ ?_]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [taylorCoeff_zero, hb1, hb2, pow_zero, mul_one, zero_mul, add_zero]
      · simp only [Finset.mem_range, not_lt] at hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp [hbn_zero_ge4 m]
    have hb3_zero : taylorCoeff g 3 = 0 := by
      rcases lt_or_eq_of_le hlam3 with hlam_lt | rfl
      · have ha_lt : a < 2 := by dsimp only [a]; linarith
        have hsq : 0 < ((0 + 2 : ℕ) : ℝ) ^ 2 - a ^ 2 := by norm_num; nlinarith
        have hpos : 0 < ((0 + 3 : ℕ) : ℝ) ^ 2 * (((0 + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) := by positivity
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((mul_eq_zero.mp (hterm_zero 0)).resolve_left hpos.ne'))
      · exact endpoint_cubic_forces_b3_zero hY hW hbdry hg_cubic
    exact hconst ⟨g 0, fun z hz ↦ by rw [hg_cubic z hz, hb3_zero, zero_mul, add_zero]⟩

/-- For `2 < λ ≤ 3` (equivalently `1 < a ≤ 2` with `a = λ - 1`), any normalized scalar outer factor
`g ∈ A^∞(𝔻)` satisfying `g(0) > 0`, `g ≠ 0` on `\overline{𝔻}`, and `|g|² = |Y|²` on `S¹` has
`b₁ = 0`, and satisfies the strict dichotomy: either `g` is constant on `\overline{𝔻}` and `Y` is
affine, or `b₂ ≠ 0` and
`∑' n, (n + 3)² ((n + 2)² - a²) ‖b_{n + 3}‖² ≤ 4 (a² - 1) ‖b₂‖²`. -/
theorem quadratic_obstruction {lam : ℝ} {Y : ℂ → Fin 2 → ℂ} {g : ℂ → ℂ}
    (hlam2 : 2 < lam) (hlam3 : lam ≤ 3)
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (hg : IsAInfty g)
    (hg0_re : 0 < (g 0).re) (hg0_im : (g 0).im = 0)
    (hg_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0)
    (hg_norm : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖g z‖ ^ 2 = vecNormSq (Y z)) :
    let a : ℝ := lam - 1
    taylorCoeff g 1 = 0 ∧
      Xor
        ((∃ c : ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = c) ∧
          ∃ A₀ A₁ : Fin 2 → ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁)
        (taylorCoeff g 2 ≠ 0 ∧
          Summable (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) *
            ‖taylorCoeff g (n + 3)‖ ^ 2) ∧
          ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) ^ 2 * (((n + 2 : ℕ) : ℝ) ^ 2 - a ^ 2) *
              ‖taylorCoeff g (n + 3)‖ ^ 2 ≤
            4 * (a ^ 2 - 1) * ‖taylorCoeff g 2‖ ^ 2) := by
  have heq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = spinorOuterFactor Y z := fun z hz ↦
    outerFactor_unique hg.differentiableOn hg.continuousOn hg_ne hg0_im hg0_re
      (isAInfty_spinorOuterFactor hY hW).differentiableOn
      (isAInfty_spinorOuterFactor hY hW).continuousOn
      (spinorOuterFactor_ne_zero Y) (spinorOuterFactor_zero_im Y)
      (spinorOuterFactor_zero_re_pos Y)
      (fun w hw ↦ ⟨hg_norm w hw, norm_sq_spinorOuterFactor_on_sphere hY hW hw⟩) hz
  have htc : ∀ n : ℕ, taylorCoeff g n = taylorCoeff (spinorOuterFactor Y) n := fun n ↦ by
    have hball : Set.EqOn g (spinorOuterFactor Y) (Metric.ball (0 : ℂ) 1) := fun z hz ↦
      heq z (Metric.ball_subset_closedBall hz)
    rw [taylorCoeff_def, taylorCoeff_def,
      hball.iteratedDeriv_of_isOpen Metric.isOpen_ball n (Metric.mem_ball_self zero_lt_one)]
  have hconst_iff : (∃ c : ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = c) ↔
      (∃ c : ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, spinorOuterFactor Y z = c) :=
    exists_congr fun c ↦ forall₂_congr fun z hz ↦ by rw [heq z hz]
  have hmain := quadratic_obstruction_spinorOuterFactor hlam2 hlam3 hY hW hbdry
  dsimp only at hmain ⊢
  simp_rw [htc, hconst_iff]
  exact hmain

/-! ### 4. Proposition 4.2: Projective coefficient identity and nonvanishing -/

/-- For any `λ ∈ ℝ` and any Wronskian-normalized spinor solution `Y ∈ A^∞(𝔻; ℂ²)` of the nonlinear
Robin boundary equation, the projective coefficient at the origin satisfies
`q(0) = det(Y'(0), Y''(0)) = 2 (λ - 1) (b₂ / b₀)` where `b_n = taylorCoeff (spinorOuterFactor Y) n`.
-/
theorem projCoeff_zero_eq {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2) :
    wronskianDet (holoDerivWithin Y 0) (holoDerivWithin (holoDerivWithin Y) 0) =
      2 * ((lam - 1 : ℝ) : ℂ) *
        (taylorCoeff (spinorOuterFactor Y) 2 / taylorCoeff (spinorOuterFactor Y) 0) := by
  let h : ℂ → ℂ := spinorOuterLog Y
  let g : ℂ → ℂ := spinorOuterFactor Y
  have hh : IsAInfty h := isAInfty_spinorOuterLog hY hW
  have hg : IsAInfty g := isAInfty_spinorOuterFactor hY hW
  have hphi_eq : Set.EqOn (eulerPhi Y)
      (fun z ↦ ((lam - 1 : ℝ) : ℂ) * (z ^ 1 * deriv h z)) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only
    rw [eulerPhi_eq_mul_eulerDeriv_spinorOuterLog hY hW hbdry (Metric.ball_subset_closedBall hz),
      eulerDeriv_eq_smul_deriv_of_mem_ball hh.differentiableOn hz, smul_eq_mul, pow_one]
  have hq0_h2 :
      wronskianDet (holoDerivWithin Y 0) (holoDerivWithin (holoDerivWithin Y) 0) =
        2 * ((lam - 1 : ℝ) : ℂ) * taylorCoeff h 2 := by
    rw [← taylorCoeff_two_eulerPhi hY, taylorCoeff_def,
      hphi_eq.iteratedDeriv_of_isOpen Metric.isOpen_ball 2 (Metric.mem_ball_self zero_lt_one),
      iteratedDeriv_const_mul_field, mul_div_assoc, ← taylorCoeff_def,
      taylorCoeff_pow_mul (hh.differentiableOn.deriv Metric.isOpen_ball) 1 2,
      ite_eq_left (by omega : 1 ≤ 2), show (2 : ℕ) - 1 = 1 from rfl, taylorCoeff_one,
      taylorCoeff_def, iteratedDeriv_two_eq, Nat.factorial_two]
    push_cast; ring
  by_cases hlam : lam = 1
  · subst hlam; simp [hq0_h2]
  · have hnhds0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    have hdg_eq : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ g z * deriv h z := by
      filter_upwards [hnhds0] with z hz
      have hdh := (hh.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      rw [show g = fun w ↦ Complex.exp (h w) from
        funext (spinorOuterFactor_eq_cexp_spinorOuterLog Y)]
      exact ((Complex.hasDerivAt_exp (h z)).comp z hdh).deriv
    have hdg0 := (hg.differentiableOn.differentiableAt hnhds0).hasDerivAt
    have hdh2 := ((hh.differentiableOn.deriv Metric.isOpen_ball).differentiableAt hnhds0).hasDerivAt
    have hd2g : iteratedDeriv 2 g 0 = g 0 * iteratedDeriv 2 h 0 := by
      have hh1 : deriv h 0 = 0 := by
        simpa only [taylorCoeff_one] using taylorCoeff_one_spinorOuterLog_eq_zero hY hW hbdry hlam
      rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq, hdg_eq.deriv_eq,
        (hdg0.fun_mul hdh2).deriv, hh1, mul_zero, zero_add]
    have hb0_ne : taylorCoeff g 0 ≠ 0 := by
      rw [taylorCoeff_zero]
      exact spinorOuterFactor_ne_zero Y 0 (Metric.mem_closedBall_self zero_le_one)
    have hb2_eq : taylorCoeff g 2 = taylorCoeff g 0 * taylorCoeff h 2 := by
      rw [taylorCoeff_zero, taylorCoeff_def, taylorCoeff_def, hd2g, mul_div_assoc]
    rw [hq0_h2, hb2_eq, mul_div_cancel_left₀ _ hb0_ne]

/-- For `2 < λ ≤ 3`, every non-affine Wronskian-normalized spinor solution `Y ∈ A^∞(𝔻; ℂ²)` of the
nonlinear Robin boundary equation satisfies `q(0) = det(Y'(0), Y''(0)) ≠ 0`. -/
theorem projCoeff_zero_ne_zero_of_not_affine {lam : ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hlam2 : 2 < lam) (hlam3 : lam ≤ 3)
    (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hbdry : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2)
    (hna : ¬ ∃ A₀ A₁ : Fin 2 → ℂ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Y z = A₀ + z • A₁) :
    wronskianDet (holoDerivWithin Y 0) (holoDerivWithin (holoDerivWithin Y) 0) ≠ 0 := by
  have hobs := (quadratic_obstruction_spinorOuterFactor hlam2 hlam3 hY hW hbdry).2
  have hb2 : taylorCoeff (spinorOuterFactor Y) 2 ≠ 0 := by
    rcases hobs with ⟨⟨_, haff⟩, _⟩ | ⟨⟨hb2, _⟩, _⟩
    · exact absurd haff hna
    · exact hb2
  have hb0 : taylorCoeff (spinorOuterFactor Y) 0 ≠ 0 := by
    rw [taylorCoeff_zero]
    exact spinorOuterFactor_ne_zero Y 0 (Metric.mem_closedBall_self zero_le_one)
  have ha : ((lam - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [projCoeff_zero_eq hY hW hbdry]
  exact mul_ne_zero (mul_ne_zero two_ne_zero ha) (div_ne_zero hb2 hb0)

end Papers.arxiv_2609_12847

end

end
