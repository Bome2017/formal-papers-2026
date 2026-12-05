module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, Kawsar Ali, Sujoy Majumder,
   Dilip Chandra Pramanik, "Bohr-type inequalities for certain integral transforms of
   operator-valued analytic functions on shifted disc", arXiv:2610.05194,
   https://arxiv.org/abs/2610.05194. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05194.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Extremal Möbius Families, Asymptotic Sharpness, and Non-Unitary Counterexamples

This module formalizes the extremal Möbius family $\chi_\gamma$, the asymptotic sharpness
estimates as $a \to 1^-$, and operator-valued counterexamples showing the necessity of unitarity
for the Volterra Bohr inequality from Goutam Haldar, Kawsar Ali, Sujoy Majumder, and Dilip Chandra
Pramanik, *Bohr-type inequalities for certain integral transforms of operator-valued analytic
functions on shifted disc* (`arXiv:2610.05194`):

1. **Extremal Möbius family $\chi_\gamma$**:
   - `extremalScalar γ a z` and `extremalOp H γ a z`
     ($z \mapsto \chi_{\gamma, a}(z) I_{\mathcal{H}}$) for $0 \le \gamma < 1$ and $0 < a < 1$.
   - Denominator nonvanishing (`extremalScalar_denom_ne_zero`), complex differentiability
     (`differentiableOn_extremalScalar`, `differentiableOn_extremalOp`), and unit sup-norm bounds
     (`norm_extremalScalar_le_one`, `norm_extremalOp_le_one`) on `shiftedDisk γ`.
   - Exact geometric series representation on `Metric.ball 0 1` (`extremalScalar_eq_tsum`), exact
     Taylor coefficients (`taylorCoeff_extremalScalar_zero`, `taylorCoeff_extremalScalar_succ`,
     `taylorCoeff_extremalOp_zero`, `taylorCoeff_extremalOp_succ`), and Taylor coefficient norms
     (`norm_taylorCoeff_extremalOp_zero`, `norm_taylorCoeff_extremalOp_succ`).

2. **Asymptotic sharpness as $a \to 1^-$**:
   - Ratio convergence `tendsto_extremalRatio_nhdsWithin_one` and unit-interval bounds
     `extremalRatio_mem_Ioo`.
   - Dominated-convergence sharpness witnesses `exists_extremalOp_betaCesaroMajorant_gt`
     (and scalar `exists_extremalScalar_betaCesaroMajorant_gt`),
     `exists_extremalOp_cesaroMajorant_gt`, and `exists_extremalOp_volterraMajorant_gt`
     (and scalar `exists_extremalScalar_volterraMajorant_gt`) choosing $a \in (\gamma, 1)$.
   - Proof of `volterraRadius_nine_tenths_lt` ($R_{9/10} < 9/10$), demonstrating why the parameter
     range $a \in (0, R_\gamma)$ in the source proof requires $a \in (\gamma, 1)$ instead when
     $\gamma > R_\gamma$.

3. **Counterexamples without unitarity of $U$**:
   - `counterexample_volterra_shift`: on $\ell^2(\mathbb{N})$ with $\gamma = 0$ and the unilateral
     right shift isometry $U$ ($U^* U = I$, $\|U\| = 1$, non-normal), constructing a bounded
     holomorphic map with $A_0 = a_0 U$, $|a_0| < 1$, violating $M_V^f(R_0) \le R_0$.
   - `counterexample_volterra_normal_proj`: on $\mathbb{C}^2$ with $\gamma = 0$ and a rank-one
     orthogonal projection $U$ ($U$ normal and self-adjoint, $\|U\| = 1$), constructing a diagonal
     bounded holomorphic map violating $M_V^f(R_0) \le R_0$.
-/

public section
namespace Papers.arxiv_2610_05194
noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ### Private Taylor Coefficient and Asymptotic Helpers -/

private lemma taylorCoeff_eq_of_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {c : ℕ → E} (M : ℝ) (hM : ∀ n : ℕ, ‖c n‖ ≤ M)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • c n) (f z)) :
    ∀ n : ℕ, taylorCoeff f n = c n := by
  let p : FormalMultilinearSeries ℂ ℂ E :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound M (r := 1) fun n ↦ ?_
    dsimp only [p]
    rw [ContinuousMultilinearMap.norm_mkPiRing]
    simpa using hM n
  have hp : HasFPowerSeriesOnBall f p 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        have hy_ball : y ∈ Metric.ball (0 : ℂ) 1 := by
          rw [← NNReal.coe_one, ← Metric.eball_coe]
          exact hy
        rw [zero_add]
        refine (hsum y hy_ball).congr_fun fun n ↦ ?_
        simp [p] }
  intro n
  rw [taylorCoeff_def, iteratedDeriv_eq_iteratedFDeriv,
    hp.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n ↦ (1 : ℂ))]
  have hp_val : p n (fun _ : Fin n ↦ (1 : ℂ)) = c n := by simp [p]
  simp only [hp_val, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (c n)

private lemma taylorCoeff_smul_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) (v : F) (n : ℕ) :
    taylorCoeff (fun z : ℂ ↦ g z • v) n = taylorCoeff g n • v := by
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1) :=
    hg.analyticOnNhd Metric.isOpen_ball
  have hiter_an : ∀ m : ℕ, AnalyticOnNhd ℂ (iteratedDeriv m g) (Metric.ball (0 : ℂ) 1) := by
    intro m
    induction m with
    | zero => simpa using hg_an
    | succ m ih =>
      simp_rw [iteratedDeriv_succ]
      exact ih.deriv
  have hiter : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv m (fun w : ℂ ↦ g w • v) z = iteratedDeriv m g z • v := by
    intro m
    induction m with
    | zero =>
      intro z _
      simp
    | succ m ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun w : ℂ ↦ g w • v) =ᶠ[nhds z]
          fun w : ℂ ↦ iteratedDeriv m g w • v :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ ih w hw
      rw [heq.deriv_eq]
      have hdz : DifferentiableAt ℂ (iteratedDeriv m g) z := (hiter_an m z hz).differentiableAt
      exact (hdz.hasDerivAt.smul_const v).deriv
  rw [taylorCoeff_def, taylorCoeff_def, hiter n 0 (Metric.mem_ball_self zero_lt_one), smul_assoc]

private lemma sum_range_succ_eq_zero_add_Icc (g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), g k) = g 0 + ∑ k ∈ Finset.Icc 1 n, g k := by
  rw [Finset.sum_range_eq_add_Ico g (Nat.succ_pos n)]
  have hIco : Finset.Ico 1 n.succ = Finset.Icc 1 n := by
    ext k
    simp
  rw [hIco]

private lemma tendsto_extremalBracket_nhdsWithin_one {γ M₀ M₁ : ℝ} (hγ1 : γ < 1)
    {S₁ : ℝ → ℝ} (hS₁ : Filter.Tendsto S₁ (nhdsWithin 1 (Set.Iio 1)) (nhds M₁)) :
    Filter.Tendsto
      (fun a : ℝ ↦ -((1 + γ) / (1 - a * γ)) * M₀ + ((1 + a) / (a * (1 - a * γ))) * S₁ a)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (-((1 + γ) / (1 - γ)) * M₀ + (2 / (1 - γ)) * M₁)) := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hc1 : Filter.Tendsto (fun a : ℝ ↦ -((1 + γ) / (1 - a * γ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (-((1 + γ) / (1 - γ)))) := by
    have hcont : ContinuousAt (fun a : ℝ ↦ -((1 + γ) / (1 - a * γ))) 1 :=
      (continuousAt_const.div (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
        (by simpa using h1γ_pos.ne')).neg
    have ht : Filter.Tendsto (fun a : ℝ ↦ -((1 + γ) / (1 - a * γ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (-((1 + γ) / (1 - 1 * γ)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [one_mul] at ht
  have hc2 : Filter.Tendsto (fun a : ℝ ↦ (1 + a) / (a * (1 - a * γ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (2 / (1 - γ))) := by
    have hcont : ContinuousAt (fun a : ℝ ↦ (1 + a) / (a * (1 - a * γ))) 1 :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_id.mul (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
        (by simpa using h1γ_pos.ne')
    have ht : Filter.Tendsto (fun a : ℝ ↦ (1 + a) / (a * (1 - a * γ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 + (1 : ℝ)) / (1 * (1 - 1 * γ)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rwa [show (1 + (1 : ℝ)) / (1 * (1 - 1 * γ)) = 2 / (1 - γ) by ring] at ht
  exact (hc1.mul tendsto_const_nhds).add (hc2.mul hS₁)

private lemma exists_extremalParam_of_dominated {γ M₀ L : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (term1 : ℝ → ℕ → ℝ) (bound1 : ℕ → ℝ) (hsum1 : Summable bound1)
    (hterm1_nn : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 0 ≤ term1 a n)
    (hterm1_le : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, term1 a n ≤ bound1 n)
    (h_ptw : ∀ n : ℕ,
      Filter.Tendsto (fun a : ℝ ↦ term1 a n) (nhdsWithin 1 (Set.Iio 1)) (nhds (bound1 n)))
    (hlim_eq : -((1 + γ) / (1 - γ)) * M₀ + (2 / (1 - γ)) * (∑' n : ℕ, bound1 n) = L)
    (hL : 0 < L) :
    ∃ a ∈ Set.Ioo γ 1, 0 < a ∧ a < 1 ∧ 0 < 1 - a * γ ∧ Summable (term1 a) ∧
      0 < -((1 + γ) / (1 - a * γ)) * M₀ +
        ((1 + a) / (a * (1 - a * γ))) * (∑' n : ℕ, term1 a n) := by
  have h_dom : ∀ᶠ a in nhdsWithin 1 (Set.Iio 1), ∀ n : ℕ, ‖term1 a n‖ ≤ bound1 n := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha n
    rw [Real.norm_of_nonneg (hterm1_nn a ha n)]
    exact hterm1_le a ha n
  have htend_S₁ : Filter.Tendsto (fun a : ℝ ↦ ∑' n : ℕ, term1 a n)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∑' n : ℕ, bound1 n)) :=
    tendsto_tsum_of_dominated_convergence hsum1 h_ptw h_dom
  have hlim_bracket := tendsto_extremalBracket_nhdsWithin_one (M₀ := M₀) hγ1 htend_S₁
  rw [hlim_eq] at hlim_bracket
  have hmem : ∀ᶠ a in nhdsWithin 1 (Set.Iio 1), a ∈ Set.Ioo γ 1 := Ioo_mem_nhdsLT hγ1
  have hev : ∀ᶠ y in nhds L, 0 < y := eventually_gt_nhds hL
  obtain ⟨a, ha_Ioo, ha_pos⟩ := (hmem.and (hlim_bracket.eventually hev)).exists
  have ha0 : 0 < a := hγ0.trans_lt ha_Ioo.1
  have ha1 : a < 1 := ha_Ioo.2
  have haγ_pos : 0 < 1 - a * γ := sub_pos.mpr (by nlinarith)
  have hsum1_a : Summable (term1 a) :=
    Summable.of_nonneg_of_le (hterm1_nn a ⟨ha0, ha1⟩) (hterm1_le a ⟨ha0, ha1⟩) hsum1
  exact ⟨a, ha_Ioo, ha0, ha1, haγ_pos, hsum1_a, ha_pos⟩

private lemma extremalBracket_sub {γ a M₀ S₁ : ℝ} (ha0 : a ≠ 0) (haγ : 1 - a * γ ≠ 0) :
    ((a - γ) / (1 - a * γ)) * M₀ + ((1 - a ^ 2) / (a * (1 - a * γ))) * S₁ - M₀ =
      (1 - a) * (-((1 + γ) / (1 - a * γ)) * M₀ + ((1 + a) / (a * (1 - a * γ))) * S₁) := by
  field_simp [ha0, haγ]
  ring

/-! ### Part 1: Extremal Möbius Family $\chi_\gamma$ -/

/-- The scalar extremal Möbius function
$\chi_{\gamma, a}(z) = \frac{(a - \gamma) - (1 - \gamma)z}{(1 - a\gamma) - a(1 - \gamma)z}$
mapping the shifted disk $\Omega_\gamma$ onto $\mathbb{D}$ for $0 \le \gamma < 1$ and
$0 < a < 1$. -/
@[expose] def extremalScalar (γ a : ℝ) (z : ℂ) : ℂ :=
  (((a - γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * z) /
    (((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z)

/-- Definitional formula for `extremalScalar`. -/
theorem extremalScalar_def (γ a : ℝ) (z : ℂ) :
    extremalScalar γ a z =
      (((a - γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * z) /
        (((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z) := rfl

/-- The scalar-multiple extremal operator family
$\chi_\gamma(z) = \chi_{\gamma, a}(z) I_{\mathcal{H}}$ on a complex Hilbert space
$\mathcal{H}$. -/
@[expose] def extremalOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ a : ℝ) (z : ℂ) : H →L[ℂ] H :=
  extremalScalar γ a z • (1 : H →L[ℂ] H)

/-- Definitional formula for `extremalOp`. -/
theorem extremalOp_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ a : ℝ) (z : ℂ) :
    extremalOp H γ a z = extremalScalar γ a z • (1 : H →L[ℂ] H) := rfl

private lemma extremalScalar_eq_mobius (γ a : ℝ) (z : ℂ) :
    extremalScalar γ a z =
      ((a : ℂ) - shiftedDiskToBall γ z) / (1 - (a : ℂ) * shiftedDiskToBall γ z) := by
  rw [extremalScalar_def, shiftedDiskToBall_def]
  push_cast
  ring

private lemma normSq_mobius_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.normSq ((a : ℂ) - w) < Complex.normSq (1 - (a : ℂ) * w) := by
  have hid : Complex.normSq (1 - (a : ℂ) * w) - Complex.normSq ((a : ℂ) - w) =
      (1 - a ^ 2) * (1 - Complex.normSq w) := by
    simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
      one_re, one_im]
    ring
  have ha_sq : 0 < 1 - a ^ 2 := by nlinarith
  have hw_sq : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  linarith [mul_pos ha_sq (sub_pos.mpr hw_sq)]

/-- The denominator of `extremalScalar γ a z` is nonzero on `shiftedDisk γ` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem extremalScalar_denom_ne_zero {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    (((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z) ≠ 0 := by
  have haγ : a * γ < 1 := by nlinarith
  have hw_ball : shiftedDiskToBall γ z ∈ Metric.ball (0 : ℂ) 1 :=
    mapsTo_shiftedDiskToBall hγ1 hz
  rw [Metric.mem_ball, dist_zero_right] at hw_ball
  have hlt := normSq_mobius_lt ha0 ha1 hw_ball
  have hpos : 0 < Complex.normSq (1 - (a : ℂ) * shiftedDiskToBall γ z) :=
    (Complex.normSq_nonneg _).trans_lt hlt
  have hne : 1 - (a : ℂ) * shiftedDiskToBall γ z ≠ 0 := fun h ↦ by
    rw [h, Complex.normSq_zero] at hpos
    exact lt_irrefl 0 hpos
  have hid : (((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z) =
      1 - (a : ℂ) * shiftedDiskToBall γ z := by
    rw [shiftedDiskToBall_def]
    push_cast
    ring
  rwa [hid]

/-- `extremalScalar γ a` is complex differentiable on `shiftedDisk γ` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem differentiableOn_extremalScalar {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    DifferentiableOn ℂ (extremalScalar γ a) (shiftedDisk γ) := by
  have hnum : Differentiable ℂ (fun z : ℂ ↦ (((a - γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * z)) :=
    (differentiable_const _).sub ((differentiable_const _).mul differentiable_id)
  have hden : Differentiable ℂ
      (fun z : ℂ ↦ (((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z)) :=
    (differentiable_const _).sub ((differentiable_const _).mul differentiable_id)
  exact hnum.differentiableOn.div hden.differentiableOn
    fun z hz ↦ extremalScalar_denom_ne_zero hγ0 hγ1 ha0 ha1 hz

/-- `extremalOp H γ a` is complex differentiable on `shiftedDisk γ` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem differentiableOn_extremalOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    DifferentiableOn ℂ (extremalOp H γ a) (shiftedDisk γ) :=
  (differentiableOn_extremalScalar hγ0 hγ1 ha0 ha1).smul_const (1 : H →L[ℂ] H)

/-- Strict sup-norm bound `‖extremalScalar γ a z‖ < 1` on `shiftedDisk γ` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem norm_extremalScalar_lt_one {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    ‖extremalScalar γ a z‖ < 1 := by
  have haγ : a * γ < 1 := by nlinarith
  have hw_ball : shiftedDiskToBall γ z ∈ Metric.ball (0 : ℂ) 1 :=
    mapsTo_shiftedDiskToBall hγ1 hz
  rw [Metric.mem_ball, dist_zero_right] at hw_ball
  have hlt := normSq_mobius_lt ha0 ha1 hw_ball
  have hpos : 0 < Complex.normSq (1 - (a : ℂ) * shiftedDiskToBall γ z) :=
    (Complex.normSq_nonneg _).trans_lt hlt
  have hsq : ‖extremalScalar γ a z‖ ^ 2 < 1 := by
    rw [extremalScalar_eq_mobius, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    exact (div_lt_one hpos).mpr hlt
  nlinarith [norm_nonneg (extremalScalar γ a z)]

/-- Unit sup-norm bound `‖extremalScalar γ a z‖ ≤ 1` on `shiftedDisk γ` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem norm_extremalScalar_le_one {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    ‖extremalScalar γ a z‖ ≤ 1 :=
  (norm_extremalScalar_lt_one hγ0 hγ1 ha0 ha1 hz).le

/-- Unit sup-norm bound `‖extremalOp H γ a z‖ ≤ 1` on `shiftedDisk γ` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem norm_extremalOp_le_one (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha0 : 0 < a) (ha1 : a < 1)
    {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    ‖extremalOp H γ a z‖ ≤ 1 := by
  rw [extremalOp_def, norm_smul]
  calc
    ‖extremalScalar γ a z‖ * ‖(1 : H →L[ℂ] H)‖
      ≤ 1 * 1 := mul_le_mul (norm_extremalScalar_le_one hγ0 hγ1 ha0 ha1 hz)
        ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Value of `extremalScalar γ a` at the origin `0`. -/
@[simp]
theorem extremalScalar_zero (γ a : ℝ) :
    extremalScalar γ a 0 = (((a - γ) / (1 - a * γ) : ℝ) : ℂ) := by
  rw [extremalScalar_def]
  push_cast
  simp

/-- Value of `extremalOp H γ a` at the origin `0`. -/
@[simp]
theorem extremalOp_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (γ a : ℝ) :
    extremalOp H γ a 0 = (((a - γ) / (1 - a * γ) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  rw [extremalOp_def, extremalScalar_zero]

/-- Positivity and strict upper bound `< 1` for the Möbius ratio `a * (1 - γ) / (1 - a * γ)`
when `0 ≤ γ < 1` and `0 < a < 1`. -/
theorem extremalRatio_mem_Ioo {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) :
    a * (1 - γ) / (1 - a * γ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have haγ : a * γ < 1 := by nlinarith
  have hden : 0 < 1 - a * γ := sub_pos.mpr haγ
  have hnum : 0 < a * (1 - γ) := mul_pos ha0 (sub_pos.mpr hγ1)
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  linarith

/-- Limit of the Möbius ratio `a * (1 - γ) / (1 - a * γ)` as `a → 1⁻`. -/
theorem tendsto_extremalRatio_nhdsWithin_one {γ : ℝ} (hγ1 : γ < 1) :
    Filter.Tendsto (fun a : ℝ ↦ a * (1 - γ) / (1 - a * γ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  have hcont : ContinuousAt (fun a : ℝ ↦ a * (1 - γ) / (1 - a * γ)) 1 :=
    (continuousAt_id.mul continuousAt_const).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
      (by simpa using h1γ)
  have hval : (1 : ℝ) * (1 - γ) / (1 - 1 * γ) = 1 := by
    field_simp [h1γ]
  exact (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).trans_eq
    (by rw [hval])

private def extremalCoeff (γ a : ℝ) : ℕ → ℂ
  | 0 => (((a - γ) / (1 - a * γ) : ℝ) : ℂ)
  | k + 1 => -(((1 - a ^ 2) / (a * (1 - a * γ)) *
      (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) : ℝ) : ℂ)

private lemma extremalScalar_hasSum {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ z ^ n • extremalCoeff γ a n) (extremalScalar γ a z) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  let q : ℝ := a * (1 - γ) / (1 - a * γ)
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := extremalRatio_mem_Ioo hγ0 hγ1 ha0 ha1
  have hqz_norm : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1]
    calc
      q * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hq.2.le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  have hgeom := hasSum_geometric_of_norm_lt_one hqz_norm
  let c : ℂ := -(((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ) * z
  have htail := hgeom.mul_left c
  have h1aγ : (1 - a * γ : ℝ) ≠ 0 := (sub_pos.mpr (by nlinarith)).ne'
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have h1 : (1 : ℂ) - ↑a * ↑γ ≠ 0 := by exact_mod_cast h1aγ
  have hqz_ne : 1 - (q : ℂ) * z ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hqz_norm
    exact lt_irrefl 1 hqz_norm
  have hden : (1 : ℂ) - ↑a * ↑γ - ↑a * (1 - ↑γ) * z ≠ 0 := by
    intro h
    apply hqz_ne
    dsimp only [q]
    push_cast
    rw [mul_comm _ z, mul_div_assoc', one_sub_div h1]
    have h' : (1 : ℂ) - ↑a * ↑γ - z * (↑a * (1 - ↑γ)) = 0 := by linear_combination h
    rw [h', zero_div]
  have hqz_eq : 1 - (q : ℂ) * z =
      (((1 - a * γ : ℝ) : ℂ) - ((a * (1 - γ) : ℝ) : ℂ) * z) / ((1 - a * γ : ℝ) : ℂ) := by
    dsimp only [q]
    push_cast
    rw [mul_comm _ z, mul_div_assoc', one_sub_div h1]
    ring
  have hsum_eq : extremalCoeff γ a 0 + c * (1 - (q : ℂ) * z)⁻¹ = extremalScalar γ a z := by
    rw [extremalScalar_def, hqz_eq, inv_div]
    dsimp only [extremalCoeff, c]
    push_cast
    field_simp [h1, hden]
    ring
  have hfull : HasSum (fun n : ℕ ↦ z ^ n • extremalCoeff γ a n)
      (extremalCoeff γ a 0 + c * (1 - (q : ℂ) * z)⁻¹) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, one_smul]
    have hcq : -(((1 - a ^ 2) / (a * (1 - a * γ)) : ℝ) : ℂ) * (q : ℂ) =
        -(((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ) := by
      dsimp only [q]
      push_cast
      field_simp [ha_c, h1]
    have htail' : HasSum (fun k : ℕ ↦ z ^ (k + 1) • extremalCoeff γ a (k + 1))
        (c * (1 - (q : ℂ) * z)⁻¹) := by
      refine htail.congr_fun fun k ↦ ?_
      dsimp only [c, extremalCoeff]
      change z ^ (k + 1) * (-(((1 - a ^ 2) / (a * (1 - a * γ)) * q ^ (k + 1) : ℝ) : ℂ)) =
        (-(((1 - a ^ 2) * (1 - γ) / (1 - a * γ) ^ 2 : ℝ) : ℂ) * z) * ((q : ℂ) * z) ^ k
      rw [← hcq, pow_succ, pow_succ, mul_pow]
      push_cast
      ring
    simpa [add_sub_cancel_left] using htail'
  rwa [hsum_eq] at hfull

/-- Geometric series expansion of `extremalScalar γ a` on `Metric.ball 0 1` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem extremalScalar_eq_tsum {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    extremalScalar γ a z = (((a - γ) / (1 - a * γ) : ℝ) : ℂ) -
      ∑' k : ℕ, (((1 - a ^ 2) / (a * (1 - a * γ)) *
        (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) : ℝ) : ℂ) * z ^ (k + 1) := by
  have h := (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ z ^ n • extremalCoeff γ a n) 1).mpr
    (extremalScalar_hasSum hγ0 hγ1 ha0 ha1 hz)
  simp only [Finset.sum_range_one, pow_zero, one_smul] at h
  have hsum_tail : (∑' k : ℕ, z ^ (k + 1) • extremalCoeff γ a (k + 1)) =
      extremalScalar γ a z - extremalCoeff γ a 0 := h.tsum_eq
  have htsum : (∑' k : ℕ, (((1 - a ^ 2) / (a * (1 - a * γ)) *
      (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) : ℝ) : ℂ) * z ^ (k + 1)) =
      -(extremalScalar γ a z - extremalCoeff γ a 0) := by
    rw [← hsum_tail, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    dsimp only [extremalCoeff]
    rw [smul_eq_mul]
    ring
  rw [htsum]
  dsimp only [extremalCoeff]
  ring

/-- The `0`-th Taylor coefficient of `extremalScalar γ a`. -/
theorem taylorCoeff_extremalScalar_zero (γ a : ℝ) :
    taylorCoeff (extremalScalar γ a) 0 = (((a - γ) / (1 - a * γ) : ℝ) : ℂ) := by
  rw [taylorCoeff_zero, extremalScalar_zero]

/-- The `(k + 1)`-th Taylor coefficient of `extremalScalar γ a` for `0 ≤ γ < 1` and
`0 < a < 1`. -/
theorem taylorCoeff_extremalScalar_succ {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    taylorCoeff (extremalScalar γ a) (k + 1) =
      -(((1 - a ^ 2) / (a * (1 - a * γ)) *
        (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) : ℝ) : ℂ) := by
  let q : ℝ := a * (1 - γ) / (1 - a * γ)
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := extremalRatio_mem_Ioo hγ0 hγ1 ha0 ha1
  let M : ℝ := |(a - γ) / (1 - a * γ)| + |(1 - a ^ 2) / (a * (1 - a * γ))|
  have hM : ∀ n : ℕ, ‖extremalCoeff γ a n‖ ≤ M := by
    intro n
    rcases n with _ | m
    · dsimp only [extremalCoeff, M]
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · dsimp only [extremalCoeff, M]
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos hq.1]
      have hpow : q ^ (m + 1) ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
      calc
        |(1 - a ^ 2) / (a * (1 - a * γ))| * q ^ (m + 1)
          ≤ |(1 - a ^ 2) / (a * (1 - a * γ))| * 1 :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = |(1 - a ^ 2) / (a * (1 - a * γ))| := mul_one _
        _ ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  exact taylorCoeff_eq_of_hasSum M hM
    (fun z hz ↦ extremalScalar_hasSum hγ0 hγ1 ha0 ha1 hz) (k + 1)

/-- The `0`-th Taylor coefficient of `extremalOp H γ a`. -/
theorem taylorCoeff_extremalOp_zero (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (γ a : ℝ) :
    taylorCoeff (extremalOp H γ a) 0 =
      (((a - γ) / (1 - a * γ) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  rw [taylorCoeff_zero, extremalOp_zero]

/-- The `(k + 1)`-th Taylor coefficient of `extremalOp H γ a` for `0 ≤ γ < 1` and `0 < a < 1`. -/
theorem taylorCoeff_extremalOp_succ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    taylorCoeff (extremalOp H γ a) (k + 1) =
      -(((1 - a ^ 2) / (a * (1 - a * γ)) *
        (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hf_ball : DifferentiableOn ℂ (extremalScalar γ a) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_extremalScalar hγ0 hγ1 ha0 ha1).mono (ball_subset_shiftedDisk hγ0 hγ1)
  change taylorCoeff (fun z : ℂ ↦ extremalScalar γ a z • (1 : H →L[ℂ] H)) (k + 1) = _
  rw [taylorCoeff_smul_const hf_ball, taylorCoeff_extremalScalar_succ hγ0 hγ1 ha0 ha1 k]

private lemma norm_one_clm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] : ‖(1 : H →L[ℂ] H)‖ = 1 :=
  ContinuousLinearMap.norm_id

/-- Norm of the `0`-th Taylor coefficient of `extremalOp H γ a` for `[Nontrivial H]` and
`0 ≤ γ ≤ a < 1`. -/
theorem norm_taylorCoeff_extremalOp_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {γ a : ℝ}
    (hγ0 : 0 ≤ γ) (hγa : γ ≤ a) (ha1 : a < 1) :
    ‖taylorCoeff (extremalOp H γ a) 0‖ = (a - γ) / (1 - a * γ) := by
  have ha0 : 0 ≤ a := hγ0.trans hγa
  have haγ : a * γ < 1 := by nlinarith
  have hnonneg : 0 ≤ (a - γ) / (1 - a * γ) :=
    div_nonneg (sub_nonneg.mpr hγa) (sub_pos.mpr haγ).le
  rw [taylorCoeff_extremalOp_zero, norm_smul, norm_one_clm H, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]

/-- Norm of the `(k + 1)`-th Taylor coefficient of `extremalOp H γ a` for `[Nontrivial H]`,
`0 ≤ γ < 1`, and `0 < a < 1`. -/
theorem norm_taylorCoeff_extremalOp_succ (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {γ a : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    ‖taylorCoeff (extremalOp H γ a) (k + 1)‖ =
      ((1 - a ^ 2) / (a * (1 - a * γ))) * (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) := by
  have haγ : a * γ < 1 := by nlinarith
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
  have h1aγ : 0 < 1 - a * γ := sub_pos.mpr haγ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpos : 0 < ((1 - a ^ 2) / (a * (1 - a * γ))) * (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) := by
    positivity
  rw [taylorCoeff_extremalOp_succ H hγ0 hγ1 ha0 ha1 k, norm_smul, norm_one_clm H,
    mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

private lemma norm_taylorCoeff_extremalScalar_zero {γ a : ℝ}
    (hγ0 : 0 ≤ γ) (hγa : γ ≤ a) (ha1 : a < 1) :
    ‖taylorCoeff (extremalScalar γ a) 0‖ = (a - γ) / (1 - a * γ) := by
  have h := norm_taylorCoeff_extremalOp_zero ℂ hγ0 hγa ha1
  rw [taylorCoeff_extremalOp_zero, norm_smul, norm_one_clm ℂ, mul_one] at h
  simpa [taylorCoeff_extremalScalar_zero] using h

private lemma norm_taylorCoeff_extremalScalar_succ {γ a : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    ‖taylorCoeff (extremalScalar γ a) (k + 1)‖ =
      ((1 - a ^ 2) / (a * (1 - a * γ))) * (a * (1 - γ) / (1 - a * γ)) ^ (k + 1) := by
  have h := norm_taylorCoeff_extremalOp_succ ℂ hγ0 hγ1 ha0 ha1 k
  rw [taylorCoeff_extremalOp_succ ℂ hγ0 hγ1 ha0 ha1 k, norm_smul, norm_one_clm ℂ,
    mul_one] at h
  simpa [taylorCoeff_extremalScalar_succ hγ0 hγ1 ha0 ha1 k] using h

private lemma norm_taylorCoeff_extremalOp_eq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    ‖taylorCoeff (extremalOp H γ a) k‖ = ‖taylorCoeff (extremalScalar γ a) k‖ := by
  rcases k with _ | m
  · rw [taylorCoeff_extremalOp_zero, taylorCoeff_extremalScalar_zero, norm_smul,
      norm_one_clm H, mul_one]
  · rw [taylorCoeff_extremalOp_succ H hγ0 hγ1 ha0 ha1 m,
      taylorCoeff_extremalScalar_succ hγ0 hγ1 ha0 ha1 m, norm_smul,
      norm_one_clm H, mul_one]

/-! ### Part 2: Asymptotic Sharpness as $a \to 1^-$ -/

private lemma betaCesaro_extremalScalar_decomp {γ β r a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ0 : 0 < β) (ha0 : 0 < a) (hγa : γ ≤ a) (ha1 : a < 1) (hr0 : 0 < r) (n : ℕ) :
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        betaWeight β (n - k) * ‖taylorCoeff (extremalScalar γ a) k‖) * r ^ n =
      ((a - γ) / (1 - a * γ)) * ((betaWeight β n / (n + 1 : ℝ)) * r ^ n) +
      ((1 - a ^ 2) / (a * (1 - a * γ))) * (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        betaWeight β (n - k) * (a * (1 - γ) / (1 - a * γ)) ^ k) * r ^ n) := by
  rw [sum_range_succ_eq_zero_add_Icc _ n, Nat.sub_zero,
    norm_taylorCoeff_extremalScalar_zero hγ0 hγa ha1]
  have hIcc : (∑ k ∈ Finset.Icc 1 n,
      betaWeight β (n - k) * ‖taylorCoeff (extremalScalar γ a) k‖) =
      ((1 - a ^ 2) / (a * (1 - a * γ))) * ∑ k ∈ Finset.Icc 1 n,
        betaWeight β (n - k) * (a * (1 - γ) / (1 - a * γ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [norm_taylorCoeff_extremalScalar_succ hγ0 hγ1 ha0 ha1 m]
    ring
  have hbw : 0 ≤ betaWeight β n := (betaWeight_pos β hβ0 n).le
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
  rw [hIcc]
  ring

/-- Asymptotic sharpness of the $\beta$-Cesàro majorant for `extremalScalar γ a` as `a → 1⁻`
when `betaCesaroRadius γ β < r < 1`. -/
theorem exists_extremalScalar_betaCesaroMajorant_gt {γ β r : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    (hrR : betaCesaroRadius γ β < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ioo γ 1,
      Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        betaWeight β (n - k) * ‖taylorCoeff (extremalScalar γ a) k‖) * r ^ n) ∧
      ((1 - (1 - r) ^ (1 - β)) / (1 - β)) / r <
        betaCesaroMajorant β (extremalScalar γ a) r := by
  have hr0 : 0 < r := (betaCesaroRadius_mem_Ioo hγ0 hγ1 hβ0 hβ1).1.trans hrR
  let q : ℝ → ℝ := fun a ↦ a * (1 - γ) / (1 - a * γ)
  let M₀ : ℝ := ((1 - (1 - r) ^ (1 - β)) / (1 - β)) / r
  let M₁ : ℝ := (((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β)) / r
  let term0 : ℕ → ℝ := fun n ↦ (betaWeight β n / (n + 1 : ℝ)) * r ^ n
  let term1 : ℝ → ℕ → ℝ := fun a n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k) * (q a) ^ k) * r ^ n
  let bound1 : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k)) * r ^ n
  have hsum0 : HasSum term0 M₀ := by
    simpa [term0, M₀, div_div, mul_comm] using
      hasSum_betaWeight_div_succ_mul_pow hr0 hr1 hβ0 hβ1
  have hsum1 : HasSum bound1 M₁ := hasSum_sum_betaWeight_div_succ_mul_pow hr0 hr1 hβ0 hβ1
  have hterm1_nn : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 0 ≤ term1 a n := fun a ha n ↦ by
    have hq := extremalRatio_mem_Ioo hγ0 hγ1 ha.1 ha.2
    refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (betaWeight_pos β hβ0 (n - k)).le (pow_nonneg hq.1.le k)))
      (pow_nonneg hr0.le n)
  have hterm1_le : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, term1 a n ≤ bound1 n := fun a ha n ↦ by
    have hq := extremalRatio_mem_Ioo hγ0 hγ1 ha.1 ha.2
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ by
        have hpow : (q a) ^ k ≤ 1 := pow_le_one₀ hq.1.le hq.2.le
        exact mul_le_of_le_one_right (betaWeight_pos β hβ0 (n - k)).le hpow)
      (by positivity)) (pow_nonneg hr0.le n)
  have h_ptw : ∀ n : ℕ,
      Filter.Tendsto (fun a : ℝ ↦ term1 a n) (nhdsWithin 1 (Set.Iio 1)) (nhds (bound1 n)) := by
    intro n
    have hq_lim := tendsto_extremalRatio_nhdsWithin_one hγ1
    have hsum_lim : Filter.Tendsto
        (fun a : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k) * (q a) ^ k)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k))) := by
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      simpa using tendsto_const_nhds.mul (hq_lim.pow k)
    exact (tendsto_const_nhds.mul hsum_lim).mul tendsto_const_nhds
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlim_eq : -((1 + γ) / (1 - γ)) * M₀ + (2 / (1 - γ)) * (∑' n : ℕ, bound1 n) =
      (-betaCesaroEq γ β r) / (r * (1 - γ)) := by
    rw [hsum1.tsum_eq]
    dsimp only [M₀, M₁]
    rw [betaCesaroEq_def]
    have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
    field_simp [hr0.ne', h1γ_pos.ne', hβ0.ne', h1β]
    ring
  have hlim_pos : 0 < (-betaCesaroEq γ β r) / (r * (1 - γ)) :=
    div_pos (neg_pos.mpr (betaCesaroEq_neg_of_gt hγ0 hγ1 hβ0 hβ1 hrR hr1))
      (mul_pos hr0 h1γ_pos)
  obtain ⟨a, ha_Ioo, ha0, ha1, haγ_pos, hsum1_a, ha_pos⟩ :=
    exists_extremalParam_of_dominated hγ0 hγ1 term1 bound1 hsum1.summable hterm1_nn hterm1_le
      h_ptw hlim_eq hlim_pos
  have hdecomp : ∀ n : ℕ,
      ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          betaWeight β (n - k) * ‖taylorCoeff (extremalScalar γ a) k‖) * r ^ n =
        ((a - γ) / (1 - a * γ)) * term0 n + ((1 - a ^ 2) / (a * (1 - a * γ))) * term1 a n :=
    fun n ↦ betaCesaro_extremalScalar_decomp hγ0 hγ1 hβ0 ha0 ha_Ioo.1.le ha1 hr0 n
  have hsum_full : Summable (fun n : ℕ ↦
      ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        betaWeight β (n - k) * ‖taylorCoeff (extremalScalar γ a) k‖) * r ^ n) := by
    simp_rw [hdecomp]
    exact (hsum0.summable.mul_left _).add (hsum1_a.mul_left _)
  refine ⟨a, ha_Ioo, hsum_full, ?_⟩
  rw [betaCesaroMajorant_def]
  simp_rw [hdecomp]
  rw [Summable.tsum_add (hsum0.summable.mul_left _) (hsum1_a.mul_left _), tsum_mul_left,
    tsum_mul_left, hsum0.tsum_eq]
  have hdiff := extremalBracket_sub (M₀ := M₀) (S₁ := ∑' n : ℕ, term1 a n) ha0.ne' haγ_pos.ne'
  have hgt0 := mul_pos (sub_pos.mpr ha1) ha_pos
  linarith

/-- Asymptotic sharpness of the $\beta$-Cesàro majorant for `extremalOp H γ a` as `a → 1⁻`
when `betaCesaroRadius γ β < r < 1`. -/
theorem exists_extremalOp_betaCesaroMajorant_gt
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {γ β r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    (hrR : betaCesaroRadius γ β < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ioo γ 1,
      Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        betaWeight β (n - k) * ‖taylorCoeff (extremalOp H γ a) k‖) * r ^ n) ∧
      ((1 - (1 - r) ^ (1 - β)) / (1 - β)) / r <
        betaCesaroMajorant β (extremalOp H γ a) r := by
  obtain ⟨a, ha, hsum, hgt⟩ :=
    exists_extremalScalar_betaCesaroMajorant_gt hγ0 hγ1 hβ0 hβ1 hrR hr1
  have ha0 : 0 < a := hγ0.trans_lt ha.1
  have hnorm : ∀ k : ℕ,
      ‖taylorCoeff (extremalOp H γ a) k‖ = ‖taylorCoeff (extremalScalar γ a) k‖ :=
    norm_taylorCoeff_extremalOp_eq H hγ0 hγ1 ha0 ha.2
  refine ⟨a, ha, ?_, ?_⟩
  · simpa only [hnorm] using hsum
  · rw [betaCesaroMajorant_def] at hgt ⊢
    simpa only [hnorm] using hgt

private lemma cesaro_extremalScalar_decomp {γ r a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ha0 : 0 < a) (hγa : γ ≤ a) (ha1 : a < 1) (hr0 : 0 < r) (n : ℕ) :
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        ‖taylorCoeff (extremalScalar γ a) k‖) * r ^ n =
      ((a - γ) / (1 - a * γ)) * ((n + 1 : ℝ)⁻¹ * r ^ n) +
      ((1 - a ^ 2) / (a * (1 - a * γ))) * (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n,
        (a * (1 - γ) / (1 - a * γ)) ^ k) * r ^ n) := by
  rw [sum_range_succ_eq_zero_add_Icc _ n, norm_taylorCoeff_extremalScalar_zero hγ0 hγa ha1]
  have hIcc : (∑ k ∈ Finset.Icc 1 n, ‖taylorCoeff (extremalScalar γ a) k‖) =
      ((1 - a ^ 2) / (a * (1 - a * γ))) * ∑ k ∈ Finset.Icc 1 n,
        (a * (1 - γ) / (1 - a * γ)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    exact norm_taylorCoeff_extremalScalar_succ hγ0 hγ1 ha0 ha1 m
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
  rw [hIcc]
  ring

/-- Asymptotic sharpness of the classical Cesàro majorant for `extremalScalar γ a` as `a → 1⁻`
when `cesaroRadius γ < r < 1`. -/
theorem exists_extremalScalar_cesaroMajorant_gt {γ r : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hrR : cesaroRadius γ < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ioo γ 1,
      (-Real.log (1 - r)) / r < cesaroMajorant (extremalScalar γ a) r := by
  have hr0 : 0 < r := (cesaroRadius_mem_Ioo hγ0 hγ1).1.trans hrR
  let q : ℝ → ℝ := fun a ↦ a * (1 - γ) / (1 - a * γ)
  let M₀ : ℝ := (-Real.log (1 - r)) / r
  let M₁ : ℝ := 1 / (1 - r) - (-Real.log (1 - r) / r)
  let term0 : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹ * r ^ n
  let term1 : ℝ → ℕ → ℝ := fun a n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (q a) ^ k) * r ^ n
  let bound1 : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) * r ^ n
  have hsum0 : HasSum term0 M₀ := hasSum_inv_succ_mul_pow hr0 hr1
  have hsum1 : HasSum bound1 M₁ := hasSum_nat_div_succ_mul_pow hr0 hr1
  have hterm1_nn : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, 0 ≤ term1 a n := fun a ha n ↦ by
    have hq := extremalRatio_mem_Ioo hγ0 hγ1 ha.1 ha.2
    refine mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ pow_nonneg hq.1.le k)) (pow_nonneg hr0.le n)
  have hterm1_le : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, term1 a n ≤ bound1 n := fun a ha n ↦ by
    have hq := extremalRatio_mem_Ioo hγ0 hγ1 ha.1 ha.2
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hq.1.le hq.2.le)
      (by positivity)) (pow_nonneg hr0.le n)
  have h_ptw : ∀ n : ℕ,
      Filter.Tendsto (fun a : ℝ ↦ term1 a n) (nhdsWithin 1 (Set.Iio 1)) (nhds (bound1 n)) := by
    intro n
    have hq_lim := tendsto_extremalRatio_nhdsWithin_one hγ1
    have hsum_lim : Filter.Tendsto
        (fun a : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (q a) ^ k)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (∑ _k ∈ Finset.Icc 1 n, (1 : ℝ))) := by
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      simpa using hq_lim.pow k
    exact (tendsto_const_nhds.mul hsum_lim).mul tendsto_const_nhds
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hlim_eq : -((1 + γ) / (1 - γ)) * M₀ + (2 / (1 - γ)) * (∑' n : ℕ, bound1 n) =
      (-cesaroEq γ r) / (r * (1 - γ)) := by
    rw [hsum1.tsum_eq]
    dsimp only [M₀, M₁]
    rw [cesaroEq_def]
    field_simp [hr0.ne', h1γ_pos.ne', h1r_pos.ne']
    ring
  have hlim_pos : 0 < (-cesaroEq γ r) / (r * (1 - γ)) :=
    div_pos (neg_pos.mpr (cesaroEq_neg_of_gt hγ0 hγ1 hrR hr1)) (mul_pos hr0 h1γ_pos)
  obtain ⟨a, ha_Ioo, ha0, ha1, haγ_pos, hsum1_a, ha_pos⟩ :=
    exists_extremalParam_of_dominated hγ0 hγ1 term1 bound1 hsum1.summable hterm1_nn hterm1_le
      h_ptw hlim_eq hlim_pos
  have hdecomp : ∀ n : ℕ,
      ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          ‖taylorCoeff (extremalScalar γ a) k‖) * r ^ n =
        ((a - γ) / (1 - a * γ)) * term0 n + ((1 - a ^ 2) / (a * (1 - a * γ))) * term1 a n :=
    fun n ↦ cesaro_extremalScalar_decomp hγ0 hγ1 ha0 ha_Ioo.1.le ha1 hr0 n
  refine ⟨a, ha_Ioo, ?_⟩
  rw [cesaroMajorant_def]
  simp_rw [hdecomp]
  rw [Summable.tsum_add (hsum0.summable.mul_left _) (hsum1_a.mul_left _), tsum_mul_left,
    tsum_mul_left, hsum0.tsum_eq]
  have hdiff := extremalBracket_sub (M₀ := M₀) (S₁ := ∑' n : ℕ, term1 a n) ha0.ne' haγ_pos.ne'
  have hgt0 := mul_pos (sub_pos.mpr ha1) ha_pos
  linarith

/-- Asymptotic sharpness of the classical Cesàro majorant for `extremalOp H γ a` as `a → 1⁻`
when `cesaroRadius γ < r < 1`. -/
theorem exists_extremalOp_cesaroMajorant_gt
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrR : cesaroRadius γ < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ioo γ 1,
      (-Real.log (1 - r)) / r < cesaroMajorant (extremalOp H γ a) r := by
  obtain ⟨a, ha, hgt⟩ := exists_extremalScalar_cesaroMajorant_gt hγ0 hγ1 hrR hr1
  have ha0 : 0 < a := hγ0.trans_lt ha.1
  have hnorm : ∀ k : ℕ,
      ‖taylorCoeff (extremalOp H γ a) k‖ = ‖taylorCoeff (extremalScalar γ a) k‖ :=
    norm_taylorCoeff_extremalOp_eq H hγ0 hγ1 ha0 ha.2
  refine ⟨a, ha, ?_⟩
  rw [cesaroMajorant_def] at hgt ⊢
  simpa only [hnorm] using hgt

/-- Asymptotic sharpness of the Volterra majorant for `extremalScalar γ a` as `a → 1⁻`
when `volterraRadius γ < r < 1`. -/
theorem exists_extremalScalar_volterraMajorant_gt {γ r : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hrR : volterraRadius γ < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ioo γ 1,
      r < volterraMajorant (extremalScalar γ a) r := by
  have hr0 : 0 < r := (volterraRadius_mem_Ioo hγ0 hγ1).1.trans hrR
  let q : ℝ → ℝ := fun a ↦ a * (1 - γ) / (1 - a * γ)
  let M₁ : ℝ := -Real.log (1 - r) - r
  let term1 : ℝ → ℕ → ℝ := fun a k ↦ ((q a) ^ (k + 1) / (k + 2 : ℝ)) * r ^ (k + 2)
  let bound1 : ℕ → ℝ := fun k ↦ (r ^ (k + 2)) / (k + 2 : ℝ)
  have hsum1 : HasSum bound1 M₁ :=
    hasSum_pow_div_succ_tail (by rw [abs_of_pos hr0]; exact hr1)
  have hterm1_nn : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, 0 ≤ term1 a k := fun a ha k ↦ by
    have hq := extremalRatio_mem_Ioo hγ0 hγ1 ha.1 ha.2
    exact mul_nonneg (div_nonneg (pow_nonneg hq.1.le _) (by positivity)) (pow_nonneg hr0.le _)
  have hterm1_le : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, term1 a k ≤ bound1 k := fun a ha k ↦ by
    have hq := extremalRatio_mem_Ioo hγ0 hγ1 ha.1 ha.2
    dsimp only [term1, bound1]
    rw [div_mul_eq_mul_div, mul_comm ((q a) ^ (k + 1)) (r ^ (k + 2))]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg hr0.le (k + 2)) (pow_le_one₀ hq.1.le hq.2.le))
      (by positivity)
  have h_ptw : ∀ k : ℕ,
      Filter.Tendsto (fun a : ℝ ↦ term1 a k) (nhdsWithin 1 (Set.Iio 1)) (nhds (bound1 k)) := by
    intro k
    have hq_lim := tendsto_extremalRatio_nhdsWithin_one hγ1
    have hlim : Filter.Tendsto (fun a : ℝ ↦ ((q a) ^ (k + 1) / (k + 2 : ℝ)) * r ^ (k + 2))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (((1 : ℝ) ^ (k + 1) / (k + 2 : ℝ)) * r ^ (k + 2))) :=
      ((hq_lim.pow (k + 1)).div_const _).mul tendsto_const_nhds
    have heq : ((1 : ℝ) ^ (k + 1) / (k + 2 : ℝ)) * r ^ (k + 2) = bound1 k := by
      dsimp only [bound1]
      ring
    rwa [heq] at hlim
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlim_eq : -((1 + γ) / (1 - γ)) * r + (2 / (1 - γ)) * (∑' k : ℕ, bound1 k) =
      (-volterraEq γ r) / (1 - γ) := by
    rw [hsum1.tsum_eq]
    dsimp only [M₁]
    rw [volterraEq_def]
    field_simp [h1γ_pos.ne']
    ring
  have hlim_pos : 0 < (-volterraEq γ r) / (1 - γ) :=
    div_pos (neg_pos.mpr (volterraEq_neg_of_gt hγ0 hγ1 hrR hr1)) h1γ_pos
  obtain ⟨a, ha_Ioo, ha0, ha1, haγ_pos, hsum1_a, ha_pos⟩ :=
    exists_extremalParam_of_dominated hγ0 hγ1 term1 bound1 hsum1.summable hterm1_nn hterm1_le
      h_ptw hlim_eq hlim_pos
  let Vterm : ℕ → ℝ := fun n ↦
    (‖taylorCoeff (extremalScalar γ a) n‖ / (n + 1 : ℝ)) * r ^ (n + 1)
  have hVterm_succ : ∀ k : ℕ,
      Vterm (k + 1) = ((1 - a ^ 2) / (a * (1 - a * γ))) * term1 a k := fun k ↦ by
    dsimp only [Vterm, term1, q]
    rw [norm_taylorCoeff_extremalScalar_succ hγ0 hγ1 ha0 ha1 k]
    push_cast
    ring
  have hsum_shift : Summable (fun k : ℕ ↦ Vterm (k + 1)) := by
    simp_rw [hVterm_succ]
    exact hsum1_a.mul_left _
  have hsum_V : Summable Vterm := by
    rw [← summable_nat_add_iff 1]
    exact hsum_shift
  refine ⟨a, ha_Ioo, ?_⟩
  rw [volterraMajorant_def]
  change r < ∑' n : ℕ, Vterm n
  rw [hsum_V.tsum_eq_zero_add]
  simp_rw [hVterm_succ, tsum_mul_left]
  have hV0 : Vterm 0 = ((a - γ) / (1 - a * γ)) * r := by
    dsimp only [Vterm]
    rw [norm_taylorCoeff_extremalScalar_zero hγ0 ha_Ioo.1.le ha1]
    simp
  rw [hV0]
  have hdiff := extremalBracket_sub (M₀ := r) (S₁ := ∑' k : ℕ, term1 a k) ha0.ne' haγ_pos.ne'
  have hgt0 := mul_pos (sub_pos.mpr ha1) ha_pos
  linarith

/-- Asymptotic sharpness of the Volterra majorant for `extremalOp H γ a` as `a → 1⁻`
when `volterraRadius γ < r < 1`. -/
theorem exists_extremalOp_volterraMajorant_gt
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrR : volterraRadius γ < r) (hr1 : r < 1) :
    ∃ a ∈ Set.Ioo γ 1,
      r < volterraMajorant (extremalOp H γ a) r := by
  obtain ⟨a, ha, hgt⟩ := exists_extremalScalar_volterraMajorant_gt hγ0 hγ1 hrR hr1
  have ha0 : 0 < a := hγ0.trans_lt ha.1
  have hnorm : ∀ k : ℕ,
      ‖taylorCoeff (extremalOp H γ a) k‖ = ‖taylorCoeff (extremalScalar γ a) k‖ :=
    norm_taylorCoeff_extremalOp_eq H hγ0 hγ1 ha0 ha.2
  refine ⟨a, ha, ?_⟩
  rw [volterraMajorant_def] at hgt ⊢
  simpa only [hnorm] using hgt

/-- Numerical inequality `volterraRadius (9 / 10) < 9 / 10`, showing that `γ` can exceed
`volterraRadius γ`. -/
theorem volterraRadius_nine_tenths_lt : volterraRadius (9 / 10) < (9 / 10 : ℝ) := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp 2 < 10 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog10 : (2 : ℝ) < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have hlog_inv : Real.log (1 - (9 / 10 : ℝ)) = -Real.log 10 := by
    rw [show (1 - (9 / 10 : ℝ)) = (10 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hval : volterraEq (9 / 10) (9 / 10) < 0 := by
    rw [volterraEq_def, hlog_inv]
    linarith
  by_contra hle
  push Not at hle
  exact (volterraEq_nonneg_of_le (by norm_num) (by norm_num) (by norm_num) hle).not_gt hval

/-! ### Part 3: Counterexamples Without Unitarity of $U$ -/

private lemma taylorCoeff_linear_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E) : taylorCoeff (fun z : ℂ ↦ A + z • B) 0 = A := by
  simp

private lemma taylorCoeff_linear_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A B : E) (n : ℕ) :
    taylorCoeff (fun z : ℂ ↦ A + z • B) n = if n = 0 then A else if n = 1 then B else 0 := by
  let c : ℕ → E := fun k ↦ if k = 0 then A else if k = 1 then B else 0
  let M : ℝ := ‖A‖ + ‖B‖
  have hM : ∀ k : ℕ, ‖c k‖ ≤ M := fun k ↦ by
    rcases k with _ | _ | m
    · simp [c, M]
    · simp [c, M]
    · simp [c, M, add_nonneg (norm_nonneg A) (norm_nonneg B)]
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ z ^ k • c k) (A + z • B) := fun z _ ↦ by
    have hfin : (∑ k ∈ Finset.range 2, z ^ k • c k) = A + z • B := by
      simp [Finset.sum_range_succ, c]
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_range, not_lt] at hk
      exact hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    simp [c]
  exact taylorCoeff_eq_of_hasSum M hM hsum n

private lemma volterraMajorant_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A B : E) (r : ℝ) :
    volterraMajorant (fun z : ℂ ↦ A + z • B) r = ‖A‖ * r + (‖B‖ / 2) * r ^ 2 := by
  rw [volterraMajorant_def]
  have hzero : ∀ n ∉ Finset.range 2,
      (‖taylorCoeff (fun z : ℂ ↦ A + z • B) n‖ / (n + 1 : ℝ)) * r ^ (n + 1) = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn
      exact hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    rw [taylorCoeff_linear_eq A B (k + 2)]
    simp
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one,
    taylorCoeff_linear_eq A B 0, taylorCoeff_linear_eq A B 1]
  norm_num

private def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : H) :
    H →L[ℂ] H :=
  ContinuousLinearMap.smulRight (innerSL ℂ e) e

private lemma rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e x : H) : rankOneOp e x = ⟪e, x⟫_ℂ • e := rfl

private lemma norm_rankOneOp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ‖e‖ = 1) (x : H) : ‖rankOneOp e x‖ ≤ ‖x‖ := by
  rw [rankOneOp_apply, norm_smul, he, mul_one]
  simpa [he] using norm_inner_le_norm (𝕜 := ℂ) e x

private lemma norm_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ‖e‖ = 1) : ‖rankOneOp e‖ = 1 := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact norm_rankOneOp_le he x) ?_
  have h1 : ‖rankOneOp e e‖ ≤ ‖rankOneOp e‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
  have hee : rankOneOp e e = e := by
    rw [rankOneOp_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he]
    simp
  rw [hee, he, mul_one] at h1
  exact h1

private lemma isSelfAdjoint_rankOneOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) :
    IsSelfAdjoint (rankOneOp e) := by
  rw [isSelfAdjoint_iff, eq_comm]
  change rankOneOp e = ContinuousLinearMap.adjoint (rankOneOp e)
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [rankOneOp_apply, rankOneOp_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
    mul_comm]

private def shiftSeq (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

private lemma memℓp_shiftSeq (x : lp (fun _ : ℕ ↦ ℂ) 2) : Memℓp (shiftSeq x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (summable_nat_add_iff 1).mp ?_
  simpa [shiftSeq] using (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private def rightShiftL2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨shiftSeq x, memℓp_shiftSeq x⟩
      map_add' := fun x y ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply]
        rcases n with _ | m <;> simp [shiftSeq]
      map_smul' := fun c x ↦ by
        ext n
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        rcases n with _ | m <;> simp [shiftSeq] }
    1
    (fun x ↦ by
      rw [one_mul]
      let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨shiftSeq x, memℓp_shiftSeq x⟩
      have hsq : ‖y‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
        have hsum : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal) :=
          (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        rw [hsum.tsum_eq_zero_add]
        simp [y, shiftSeq]
      have hsq2 : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        simpa using hsq
      change ‖y‖ ≤ ‖x‖
      nlinarith [norm_nonneg x, norm_nonneg y])

private lemma rightShiftL2_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    rightShiftL2 x 0 = 0 := rfl

private lemma rightShiftL2_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    rightShiftL2 x (n + 1) = x n := rfl

private lemma rightShiftL2_inner (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪rightShiftL2 x, rightShiftL2 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ ↦ ⟪rightShiftL2 x n, rightShiftL2 y n⟫_ℂ) :=
    lp.summable_inner (rightShiftL2 x) (rightShiftL2 y)
  rw [hsum.tsum_eq_zero_add]
  simp [rightShiftL2_apply_zero, rightShiftL2_apply_succ]

private lemma norm_rightShiftL2_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖rightShiftL2 x‖ = ‖x‖ := by
  have h1 : ‖rightShiftL2 x‖ ^ 2 = RCLike.re ⟪rightShiftL2 x, rightShiftL2 x⟫_ℂ :=
    norm_sq_eq_re_inner (rightShiftL2 x)
  have h2 : ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫_ℂ := norm_sq_eq_re_inner x
  rw [rightShiftL2_inner] at h1
  nlinarith [norm_nonneg (rightShiftL2 x), norm_nonneg x]

/-- Counterexample to the literal operator-valued Volterra Bohr inequality on
$\Omega_0 = \mathbb{D}$ when $U$ is a non-unitary isometry ($U^* U = I$, $\|U\| = 1$, $U$ not
normal) on $\ell^2(\mathbb{N})$. -/
theorem counterexample_volterra_shift :
    ∃ (U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (a₀ : ℂ)
      (f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      star U * U = 1 ∧ ‖U‖ = 1 ∧
      DifferentiableOn ℂ f (shiftedDisk 0) ∧
      (∀ z ∈ shiftedDisk 0, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • U ∧
      ‖a₀‖ < 1 ∧
      volterraRadius 0 < volterraMajorant f (volterraRadius 0) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let r : ℝ := volterraRadius 0
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := volterraRadius_mem_Ioo le_rfl zero_lt_one
  let U : H →L[ℂ] H := rightShiftL2
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) 0 (1 : ℂ), norm_one]
  let R₀ : H →L[ℂ] H := rankOneOp e₀
  let a₀ : ℂ := ((Real.sqrt (1 - r ^ 2 / 4) : ℝ) : ℂ)
  let B : H →L[ℂ] H := ((r / 2 : ℝ) : ℂ) • R₀
  let f : ℂ → H →L[ℂ] H := fun z ↦ a₀ • U + z • B
  have hstarU : star U * U = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change (ContinuousLinearMap.adjoint U) (U x) = x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact rightShiftL2_inner x y
  have hU_norm : ‖U‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      by rw [one_mul, norm_rightShiftL2_apply]) ?_
    have h1 : ‖U e₀‖ ≤ ‖U‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm U e₀
    rwa [norm_rightShiftL2_apply, he₀_norm, mul_one] at h1
  have hdiff : DifferentiableOn ℂ f (shiftedDisk 0) :=
    ((differentiable_const (a₀ • U)).add (differentiable_id.smul_const B)).differentiableOn
  have horth : ∀ x y : H, ⟪U x, R₀ y⟫_ℂ = 0 := by
    intro x y
    rw [lp.inner_eq_tsum]
    have hterm : ∀ n : ℕ, ⟪U x n, R₀ y n⟫_ℂ = 0 := fun n ↦ by
      rcases n with _ | m
      · have hx0 : U x 0 = 0 := rightShiftL2_apply_zero x
        rw [hx0, inner_zero_left]
      · have hy1 : R₀ y (m + 1) = 0 := by
          change (⟪e₀, y⟫_ℂ • e₀) (m + 1) = 0
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          have he0_succ : e₀ (m + 1) = 0 :=
            lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) (Nat.succ_ne_zero m)
          rw [he0_succ, mul_zero]
        rw [hy1, inner_zero_right]
    simp_rw [hterm, tsum_zero]
  have h1r2 : 0 ≤ 1 - r ^ 2 / 4 := by nlinarith [hr.1, hr.2]
  have ha₀_sq : ‖a₀‖ ^ 2 = 1 - r ^ 2 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1r2]
  have ha₀_lt : ‖a₀‖ < 1 := by
    have ha₀_sq_lt : ‖a₀‖ ^ 2 < 1 := by
      rw [ha₀_sq]
      nlinarith [hr.1]
    nlinarith [norm_nonneg a₀]
  have hbound : ∀ z ∈ shiftedDisk 0, ‖f z‖ ≤ 1 := by
    intro z hz
    rw [mem_shiftedDisk_iff, show ((0 / (1 - (0 : ℝ)) : ℝ) : ℂ) = 0 by simp, add_zero,
      show (1 / (1 - (0 : ℝ)) : ℝ) = 1 by norm_num] at hz
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hinner0 : ⟪a₀ • U x, z • B x⟫_ℂ = 0 := by
      simp only [B, FunLike.coe_smul, Pi.smul_apply, smul_smul, inner_smul_left,
        inner_smul_right, horth x x, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a₀ • U x) (z • B x) hinner0
    have hterm1 : ‖a₀ • U x‖ ^ 2 = (1 - r ^ 2 / 4) * ‖x‖ ^ 2 := by
      rw [norm_smul, mul_pow, ha₀_sq, norm_rightShiftL2_apply]
    have hterm2 : ‖z • B x‖ ^ 2 ≤ (r ^ 2 / 4) * ‖x‖ ^ 2 := by
      have hzB : ‖z • B x‖ ≤ (r / 2) * ‖x‖ := by
        calc
          ‖z • B x‖ = ‖z‖ * (‖((r / 2 : ℝ) : ℂ)‖ * ‖R₀ x‖) := by
            rw [norm_smul]
            simp only [B, FunLike.coe_smul, Pi.smul_apply, norm_smul]
          _ ≤ 1 * ((r / 2) * ‖x‖) := by
            have hr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1])]
            rw [hr2]
            exact mul_le_mul hz.le
              (mul_le_mul_of_nonneg_left (norm_rankOneOp_le he₀_norm x) (by linarith [hr.1]))
              (mul_nonneg (by linarith [hr.1]) (norm_nonneg (R₀ x))) zero_le_one
          _ = (r / 2) * ‖x‖ := one_mul _
      have hsq : ‖z • B x‖ ^ 2 ≤ ((r / 2) * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hzB 2
      linarith [show ((r / 2) * ‖x‖) ^ 2 = (r ^ 2 / 4) * ‖x‖ ^ 2 by ring]
    have htot : ‖f z x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      change ‖a₀ • U x + z • B x‖ ^ 2 ≤ ‖x‖ ^ 2
      linarith
    nlinarith [norm_nonneg (f z x), norm_nonneg x]
  have ht0 : taylorCoeff f 0 = a₀ • U := taylorCoeff_linear_zero (a₀ • U) B
  have hmaj : r < volterraMajorant f r := by
    rw [volterraMajorant_linear (a₀ • U) B r]
    have hA_norm : ‖a₀ • U‖ = Real.sqrt (1 - r ^ 2 / 4) := by
      rw [norm_smul, hU_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have hB_norm : ‖B‖ = r / 2 := by
      dsimp only [B]
      rw [norm_smul, norm_rankOneOp he₀_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hr.1])]
    rw [hA_norm, hB_norm]
    have hsqrt : 1 - r ^ 2 / 4 < Real.sqrt (1 - r ^ 2 / 4) := by
      let u : ℝ := r ^ 2 / 4
      have hu0 : 0 < u := div_pos (sq_pos_of_pos hr.1) (by norm_num)
      have hu1 : u < 1 := by
        dsimp only [u]
        nlinarith [hr.1, hr.2]
      have hsq : (1 - u) ^ 2 < 1 - u := by nlinarith
      exact Real.lt_sqrt_of_sq_lt hsq
    have hfactor : 1 < Real.sqrt (1 - r ^ 2 / 4) + r ^ 2 / 4 := by linarith
    calc
      r = r * 1 := (mul_one r).symm
      _ < r * (Real.sqrt (1 - r ^ 2 / 4) + r ^ 2 / 4) := mul_lt_mul_of_pos_left hfactor hr.1
      _ = Real.sqrt (1 - r ^ 2 / 4) * r + (r / 2 / 2) * r ^ 2 := by ring
  exact ⟨U, a₀, f, hstarU, hU_norm, hdiff, hbound, ht0, ha₀_lt, hmaj⟩

/-- Counterexample to the literal operator-valued Volterra Bohr inequality on
$\Omega_0 = \mathbb{D}$ when $U$ is a self-adjoint (hence normal) rank-one projection
($\|U\| = 1$, $U$ not unitary) on $\mathbb{C}^2$. -/
theorem counterexample_volterra_normal_proj :
    ∃ (U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (a₀ : ℂ)
      (f : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsStarNormal U ∧ ‖U‖ = 1 ∧
      DifferentiableOn ℂ f (shiftedDisk 0) ∧
      (∀ z ∈ shiftedDisk 0, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • U ∧
      ‖a₀‖ < 1 ∧
      volterraRadius 0 < volterraMajorant f (volterraRadius 0) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let r : ℝ := volterraRadius 0
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := volterraRadius_mem_Ioo le_rfl zero_lt_one
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : H := EuclideanSpace.single 1 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have he₁_norm : ‖e₁‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
  let U : H →L[ℂ] H := rankOneOp e₀
  let V₁ : H →L[ℂ] H := rankOneOp e₁
  let a₀ : ℂ := (99 / 100 : ℂ)
  let f : ℂ → H →L[ℂ] H := fun z ↦ a₀ • U + z • V₁
  have hnormU : IsStarNormal U := (isSelfAdjoint_rankOneOp e₀).isStarNormal
  have hU_norm : ‖U‖ = 1 := norm_rankOneOp he₀_norm
  have hV₁_norm : ‖V₁‖ = 1 := norm_rankOneOp he₁_norm
  have hdiff : DifferentiableOn ℂ f (shiftedDisk 0) :=
    ((differentiable_const (a₀ • U)).add (differentiable_id.smul_const V₁)).differentiableOn
  have ha₀_norm : ‖a₀‖ = 99 / 100 := by norm_num [a₀]
  have ha₀_lt : ‖a₀‖ < 1 := by rw [ha₀_norm]; norm_num
  have hbound : ∀ z ∈ shiftedDisk 0, ‖f z‖ ≤ 1 := by
    intro z hz
    rw [mem_shiftedDisk_iff, show ((0 / (1 - (0 : ℝ)) : ℝ) : ℂ) = 0 by simp, add_zero,
      show (1 / (1 - (0 : ℝ)) : ℝ) = 1 by norm_num] at hz
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hinner0 : ⟪a₀ • U x, z • V₁ x⟫_ℂ = 0 := by
      simp only [U, V₁, rankOneOp_apply, inner_smul_left, inner_smul_right, he₀₁, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a₀ • U x) (z • V₁ x) hinner0
    have hUx : ‖U x‖ = ‖x 0‖ := by
      dsimp only [U, rankOneOp_apply, e₀]
      rw [norm_smul, he₀_norm, mul_one, EuclideanSpace.inner_single_left, map_one, one_mul]
    have hVx : ‖V₁ x‖ = ‖x 1‖ := by
      dsimp only [V₁, rankOneOp_apply, e₁]
      rw [norm_smul, he₁_norm, mul_one, EuclideanSpace.inner_single_left, map_one, one_mul]
    have horth_proj : ‖U x‖ ^ 2 + ‖V₁ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hUx, hVx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hterm1 : ‖a₀ • U x‖ ^ 2 ≤ ‖U x‖ ^ 2 := by
      rw [norm_smul, mul_pow, ha₀_norm]
      nlinarith [sq_nonneg ‖U x‖]
    have hterm2 : ‖z • V₁ x‖ ^ 2 ≤ ‖V₁ x‖ ^ 2 := by
      rw [norm_smul, mul_pow]
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖V₁ x‖]
    have htot : ‖f z x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      change ‖a₀ • U x + z • V₁ x‖ ^ 2 ≤ ‖x‖ ^ 2
      linarith
    nlinarith [norm_nonneg (f z x), norm_nonneg x]
  have ht0 : taylorCoeff f 0 = a₀ • U := taylorCoeff_linear_zero (a₀ • U) V₁
  have hmaj : r < volterraMajorant f r := by
    rw [volterraMajorant_linear (a₀ • U) V₁ r]
    have hA_norm : ‖a₀ • U‖ = 99 / 100 := by rw [norm_smul, ha₀_norm, hU_norm, mul_one]
    rw [hA_norm, hV₁_norm]
    have hr_gt : (0.5828 : ℝ) < r := volterraRadius_zero_gt
    have hfactor : 1 < (99 / 100 : ℝ) + r / 2 := by linarith
    calc
      r = r * 1 := (mul_one r).symm
      _ < r * ((99 / 100 : ℝ) + r / 2) := mul_lt_mul_of_pos_left hfactor hr.1
      _ = (99 / 100 : ℝ) * r + (1 / 2) * r ^ 2 := by ring
  exact ⟨U, a₀, f, hnormU, hU_norm, hdiff, hbound, ht0, ha₀_lt, hmaj⟩

end
end Papers.arxiv_2610_05194
end
