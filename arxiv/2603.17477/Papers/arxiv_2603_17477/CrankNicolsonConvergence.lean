module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17477.CrankNicolsonRemark

/-!
# Repaired `H^1_h` Stability and CFL Convergence of Trapezoidal Crank–Nicolson

Formalization of the discrete-`H^1_h` one-step stability bound
(`trapezoidalCN_oneStep_h1_bound_of_cfl`) and multi-step bootstrap `O(dt^2 + h^2)` convergence
(`trapezoidalCN_convergence_h1_l2_of_cfl`, `trapezoidalCN_convergence_l2_zero_init_of_cfl`) for
the 1D periodic trapezoidal Crank–Nicolson scheme for the undamped Landau–Lifshitz–Gilbert
equation (`arXiv:2603.17477v1`), discharging the a priori `L^∞_h` and discrete Laplacian bounds
inductively under `Δt ≤ c_cfl * h^2` via discrete Sobolev embedding and Cramer non-expansiveness,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_17477.trapezoidalCN_oneStep_h1_bound_of_cfl`,
  `trapezoidalCN_convergence_h1_l2_of_cfl`, `trapezoidalCN_convergence_l2_zero_init_of_cfl`,
  `trapezoidalCN_convergence_nonvacuity`.

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`), Section 3,
  Remark 2 (lines 781–808): repaired CFL convergence analysis replacing the non-uniform one-step
  `L^2_h` claim at line 793 with a discrete-`H^1_h` Gronwall and a priori bootstrap argument.

## Formalization Notes

* Repairs the non-uniform one-step `L^2_h` inequality in Remark 2 (line 793; refuted in
  `CrankNicolsonRemark`) by establishing `O(dt^2 + h^2)` convergence under `Δt ≤ c_cfl * h^2`.
-/

public section

namespace Papers.arxiv_2603_17477

open scoped BigOperators InnerProductSpace

/-! ### Part 1: Modular Discrete `H^1_h` One-Step Energy Estimates -/

private lemma inner_magCross_swap_sub (a b c d : MagVec) :
    ⟪a, magCross b c⟫_ℝ + ⟪c, magCross d a⟫_ℝ = ⟪a, magCross (b - d) c⟫_ℝ := by
  simp only [inner_magVec, magCross_apply_zero, magCross_apply_one, magCross_apply_two,
    PiLp.sub_apply]; ring

private lemma periodicMagLap1D_l2Norm_le_grad {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (u : ZMod N → MagVec) :
    periodicMagL2Norm N h (periodicMagLap1D N h u) ≤
      (2 / h) * Real.sqrt (discreteDirichletEnergy1D N h u) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (discreteDirichletEnergy1D_nonneg N hh.le u)]
  exact (periodicMagL2Sq_grad_le_inv_sq N hh u).trans_eq (by ring)

private lemma magCross_periodicMagLap1D_l2Norm_le {N : ℕ} [NeZero N] {h B_num : ℝ}
    (hh : 0 < h) (hBnum : 0 ≤ B_num) (m u : ZMod N → MagVec) (hm : ∀ i, ‖m i‖ ≤ B_num) :
    periodicMagL2Norm N h (fun i ↦ magCross (m i) (periodicMagLap1D N h u i)) ≤
      (2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h u) := by
  have hsq : periodicMagL2Sq N h (fun i ↦ magCross (m i) (periodicMagLap1D N h u i)) ≤
      B_num ^ 2 * periodicMagL2Sq N h (periodicMagLap1D N h u) := by
    rw [periodicMagL2Sq_def, periodicMagL2Sq_def, mul_left_comm (B_num ^ 2) h _]
    refine mul_le_mul_of_nonneg_left (by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := (norm_magCross_le (m i) (periodicMagLap1D N h u i)).trans
        (mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _))
      have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hBnum (norm_nonneg _))).mpr hb
      rwa [mul_pow] at h1) hh.le
  refine (Real.sqrt_le_sqrt hsq).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hBnum, ← periodicMagL2Norm_def]
  exact (mul_le_mul_of_nonneg_left (periodicMagLap1D_l2Norm_le_grad hh u) hBnum).trans_eq (by ring)

private lemma magCross_bound_l2Norm_le {N : ℕ} [NeZero N] {h B_lap : ℝ} (hh : 0 ≤ h)
    (hBlap : 0 ≤ B_lap) (u v : ZMod N → MagVec) (hv : ∀ i, ‖v i‖ ≤ B_lap) :
    periodicMagL2Norm N h (fun i ↦ magCross (u i) (v i)) ≤ B_lap * periodicMagL2Norm N h u := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hBlap (periodicMagL2Norm_nonneg _ _ _), ?_⟩
  rw [mul_pow, periodicMagL2Norm_def, Real.sq_sqrt (periodicMagL2Sq_nonneg N hh u),
    periodicMagL2Sq_def, periodicMagL2Sq_def, mul_left_comm (B_lap ^ 2) h _]
  refine mul_le_mul_of_nonneg_left (by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb : ‖magCross (u i) (v i)‖ ≤ B_lap * ‖u i‖ := by
      rw [mul_comm]
      exact (norm_magCross_le _ _).trans (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
    have h1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hBlap (norm_nonneg _))).mpr hb
    rwa [mul_pow] at h1) hh

private lemma abs_sum_inner_err_self_cross_le {N : ℕ} [NeZero N] {h B_grad : ℝ}
    (hh : 0 < h) (hBgrad : 0 ≤ B_grad) (m mEx : ZMod N → MagVec)
    (hg : ∀ i, ‖(1 / h) • (mEx (i + 1) - mEx i)‖ ≤ B_grad) :
    |h * ∑ i : ZMod N, ⟪(m - mEx) i, magCross (m i) (periodicMagLap1D N h (m - mEx) i)⟫_ℝ| ≤
      B_grad * (periodicMagL2Norm N h (m - mEx) *
        Real.sqrt (discreteDirichletEnergy1D N h (m - mEx))) := by
  let u := m - mEx
  have heq : ∑ i : ZMod N, ⟪u i, magCross (m i) (periodicMagLap1D N h u i)⟫_ℝ =
      ∑ i : ZMod N, ⟪u i, magCross (mEx i) (periodicMagLap1D N h u i)⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show m i = u i + mEx i by simp [u], magCross_add_left, inner_add_right,
      inner_self_magCross_left, zero_add]
  change |h * ∑ i : ZMod N, ⟪u i, magCross (m i) (periodicMagLap1D N h u i)⟫_ℝ| ≤ _
  rw [heq, sum_inner_magCross_lap_eq_grad]
  have h1 : |h * ∑ i : ZMod N, ⟪u i, magCross ((1 / h) • (mEx i - mEx (i + 1)))
        ((1 / h) • (u (i + 1) - u i))⟫_ℝ| ≤
      h * ∑ i : ZMod N, ‖u i‖ * (B_grad * ‖(1 / h) • (u (i + 1) - u i)‖) := by
    rw [abs_mul, abs_of_nonneg hh.le]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (abs_real_inner_le_norm _ _).trans ?_)) hh.le
    refine mul_le_mul_of_nonneg_left ((norm_magCross_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (norm_nonneg _)
    rw [show mEx i - mEx (i + 1) = -(mEx (i + 1) - mEx i) by abel, smul_neg, norm_neg]
    exact hg i
  have hcs : (h * ∑ i : ZMod N, ‖u i‖ * ‖(1 / h) • (u (i + 1) - u i)‖) ^ 2 ≤
      periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u := by
    rw [mul_pow, periodicMagL2Sq_def, discreteDirichletEnergy1D_def]
    have hsc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
      (fun i ↦ ‖u i‖) (fun i ↦ ‖(1 / h) • (u (i + 1) - u i)‖)
    have hdu : ∑ i : ZMod N, ‖(1 / h) • (u (i + 1) - u i)‖ ^ 2 =
        (1 / h ^ 2) * ∑ i : ZMod N, ‖u (i + 1) - u i‖ ^ 2 := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]; ring
    exact (mul_le_mul_of_nonneg_left (hsc.trans_eq (by rw [hdu])) (sq_nonneg h)).trans_eq
      (by field_simp [hh.ne'])
  have h2 : h * ∑ i : ZMod N, ‖u i‖ * (B_grad * ‖(1 / h) • (u (i + 1) - u i)‖) =
      B_grad * (h * ∑ i : ZMod N, ‖u i‖ * ‖(1 / h) • (u (i + 1) - u i)‖) := by
    simp_rw [← mul_assoc, mul_comm _ B_grad, mul_assoc, ← Finset.mul_sum]; ring
  rw [h2] at h1; refine h1.trans (mul_le_mul_of_nonneg_left ?_ hBgrad)
  rw [periodicMagL2Norm_def, ← Real.sqrt_mul (periodicMagL2Sq_nonneg N hh.le u)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma abs_sum_inner_err_self_cross_le_h1 {N : ℕ} [NeZero N] {h B_grad : ℝ}
    (hh : 0 < h) (hBgrad : 0 ≤ B_grad) (m mEx : ZMod N → MagVec)
    (hg : ∀ i, ‖(1 / h) • (mEx (i + 1) - mEx i)‖ ≤ B_grad) :
    |h * ∑ i : ZMod N, ⟪(m - mEx) i, magCross (m i) (periodicMagLap1D N h (m - mEx) i)⟫_ℝ| ≤
      (B_grad / 2) * periodicMagH1Sq N h (m - mEx) := by
  let u := m - mEx
  have ham : periodicMagL2Norm N h u * Real.sqrt (discreteDirichletEnergy1D N h u) ≤
      (1 / 2 : ℝ) * periodicMagH1Sq N h u := by
    rw [periodicMagH1Sq_def]
    nlinarith [sq_nonneg (periodicMagL2Norm N h u - Real.sqrt (discreteDirichletEnergy1D N h u)),
      Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le u),
      Real.sq_sqrt (discreteDirichletEnergy1D_nonneg N hh.le u),
      show periodicMagL2Norm N h u ^ 2 = periodicMagL2Sq N h u from
        Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le u)]
  exact (abs_sum_inner_err_self_cross_le hh hBgrad m mEx hg).trans
    ((mul_le_mul_of_nonneg_left ham hBgrad).trans_eq (by ring))

private lemma oneStep_h1_cross_l2_le {N : ℕ} [NeZero N] {h dt B_num B_lap c_cfl : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hdt : 0 < dt) (hBnum : 0 ≤ B_num) (hBlap : 0 ≤ B_lap)
    (hc_nn : 0 ≤ c_cfl) (hcfl : dt ≤ c_cfl * h ^ 2)
    {eCurr eNext f0 f1 g0 g1 τDiv : ZMod N → MagVec}
    (hdiff : eCurr - eNext = (dt / 2) • ((f1 + g1) + (f0 + g0)) + dt • τDiv)
    (hf1 : periodicMagL2Norm N h f1 ≤
      (2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eNext))
    (hf0 : periodicMagL2Norm N h f0 ≤
      (2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr))
    (hg1 : periodicMagL2Norm N h g1 ≤ B_lap * periodicMagL2Norm N h eNext)
    (hg0 : periodicMagL2Norm N h g0 ≤ B_lap * periodicMagL2Norm N h eCurr) :
    (dt / 2) * |h * ∑ i : ZMod N, ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ| ≤
      (4 * B_num ^ 2 * c_cfl + 2 * B_num * B_lap * c_cfl + 4 * (B_num * c_cfl) ^ 2) * dt *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) +
      (1 / 4) * dt * periodicMagL2Sq N h τDiv := by
  have hdt_h2 : dt / h ^ 2 ≤ c_cfl := (div_le_iff₀ (pow_pos hh 2)).mpr hcfl
  have hdt_h : dt / h ≤ c_cfl := by
    have h1 : dt / h = (dt / h ^ 2) * h := by field_simp [hh.ne']
    nlinarith
  let SG := Real.sqrt (discreteDirichletEnergy1D N h eNext) +
    Real.sqrt (discreteDirichletEnergy1D N h eCurr)
  let SL := periodicMagL2Norm N h eNext + periodicMagL2Norm N h eCurr
  let RL := periodicMagL2Norm N h τDiv
  have hSG : 0 ≤ SG := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSL : 0 ≤ SL := add_nonneg (periodicMagL2Norm_nonneg _ _ _) (periodicMagL2Norm_nonneg _ _ _)
  have hRL : 0 ≤ RL := periodicMagL2Norm_nonneg _ _ _
  have hG_sq : ∀ u : ZMod N → MagVec, Real.sqrt (discreteDirichletEnergy1D N h u) ^ 2 =
      discreteDirichletEnergy1D N h u :=
    fun u ↦ Real.sq_sqrt (discreteDirichletEnergy1D_nonneg N hh.le u)
  have hL2_sq : ∀ u : ZMod N → MagVec, periodicMagL2Norm N h u ^ 2 = periodicMagL2Sq N h u :=
    fun u ↦ Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le u)
  have hSG_sq : SG ^ 2 ≤
      2 * (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) := by
    nlinarith [sq_nonneg (Real.sqrt (discreteDirichletEnergy1D N h eNext) -
      Real.sqrt (discreteDirichletEnergy1D N h eCurr)), hG_sq eNext, hG_sq eCurr]
  have hSL_sq : SL ^ 2 ≤ 2 * (periodicMagL2Sq N h eNext + periodicMagL2Sq N h eCurr) := by
    nlinarith [sq_nonneg (periodicMagL2Norm N h eNext - periodicMagL2Norm N h eCurr),
      hL2_sq eNext, hL2_sq eCurr]
  have hdiff_l2 : periodicMagL2Norm N h (eCurr - eNext) ≤
      (dt / 2) * ((2 * B_num / h) * SG + B_lap * SL) + dt * RL := by
    have h1 : periodicMagL2Norm N h (eCurr - eNext) ≤
        (dt / 2) * (periodicMagL2Norm N h (f1 + g1) + periodicMagL2Norm N h (f0 + g0)) +
          dt * RL := by
      rw [hdiff]
      refine (periodicMagL2Norm_add_le N hh.le _ _).trans ?_
      rw [periodicMagL2Norm_smul, periodicMagL2Norm_smul, abs_of_pos (half_pos hdt), abs_of_pos hdt]
      exact add_le_add (mul_le_mul_of_nonneg_left (periodicMagL2Norm_add_le N hh.le _ _)
        (half_pos hdt).le) le_rfl
    have hA1 := (periodicMagL2Norm_add_le N hh.le f1 g1).trans (add_le_add hf1 hg1)
    have hA0 := (periodicMagL2Norm_add_le N hh.le f0 g0).trans (add_le_add hf0 hg0)
    have hsum : periodicMagL2Norm N h (f1 + g1) + periodicMagL2Norm N h (f0 + g0) ≤
        (2 * B_num / h) * SG + B_lap * SL := by dsimp only [SG, SL]; linarith
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hsum (half_pos hdt).le) le_rfl)
  have hf10 : periodicMagL2Norm N h (f1 - f0) ≤ (2 * B_num / h) * SG := by
    rw [sub_eq_add_neg]
    have hn : periodicMagL2Norm N h (-f0) = periodicMagL2Norm N h f0 := by
      rw [show -f0 = (-1 : ℝ) • f0 by ext i c; simp, periodicMagL2Norm_smul, abs_neg, abs_one,
        one_mul]
    exact (periodicMagL2Norm_add_le N hh.le f1 (-f0)).trans (by rw [hn]; dsimp only [SG]; linarith)
  have hcs1 : |h * ∑ i : ZMod N, ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ| ≤
      ((dt / 2) * ((2 * B_num / h) * SG + B_lap * SL) + dt * RL) * ((2 * B_num / h) * SG) := by
    have h0 : |h * ∑ i : ZMod N, ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ| ≤
        periodicMagL2Norm N h (eCurr - eNext) * periodicMagL2Norm N h (f1 - f0) := by
      simpa [Pi.sub_apply] using abs_sum_inner_le_l2 N hh.le (eCurr - eNext) (f1 - f0)
    exact h0.trans (mul_le_mul hdiff_l2 hf10 (periodicMagL2Norm_nonneg _ _ _) (by positivity))
  have hexp : ((dt / 2) * ((2 * B_num / h) * SG + B_lap * SL) + dt * RL) *
        ((2 * B_num / h) * SG) =
      (2 * B_num ^ 2 * (dt / h ^ 2)) * SG ^ 2 +
        (B_num * B_lap * (dt / h)) * (SL * SG) + (2 * B_num * (dt / h)) * (RL * SG) := by
    field_simp [hh.ne']
  have hb1 : (2 * B_num ^ 2 * (dt / h ^ 2)) * SG ^ 2 ≤
      4 * B_num ^ 2 * c_cfl *
        (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hdt_h2 (by positivity)) hSG_sq (by positivity)
      (by positivity)).trans_eq (by ring)
  have hb2 : (B_num * B_lap * (dt / h)) * (SL * SG) ≤
      2 * B_num * B_lap * c_cfl * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) := by
    have hSLG : SL * SG ≤ periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr := by
      rw [periodicMagH1Sq_def, periodicMagH1Sq_def]
      nlinarith [sq_nonneg (SL - SG), hSG_sq, hSL_sq]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hdt_h (mul_nonneg hBnum hBlap))
      hSLG (by positivity) (by positivity)
    have hnn : 0 ≤ B_num * B_lap * c_cfl *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) :=
      mul_nonneg (by positivity) (add_nonneg (periodicMagH1Sq_nonneg N hh.le eNext)
        (periodicMagH1Sq_nonneg N hh.le eCurr))
    linarith
  have hb3 : (2 * B_num * (dt / h)) * (RL * SG) ≤
      (1 / 2) * periodicMagL2Sq N h τDiv + 4 * (B_num * c_cfl) ^ 2 *
        (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) := by
    have h3a : (2 * B_num * (dt / h)) * (RL * SG) ≤ (2 * B_num * c_cfl) * (RL * SG) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_h (by positivity)) (by positivity)
    have h3b : (2 * B_num * c_cfl) * (RL * SG) ≤
        (1 / 2) * RL ^ 2 + 2 * (B_num * c_cfl) ^ 2 * SG ^ 2 := by
      have h0 : 0 ≤ (RL - 2 * B_num * c_cfl * SG) ^ 2 := sq_nonneg _
      linarith [show (RL - 2 * B_num * c_cfl * SG) ^ 2 =
        RL ^ 2 - 4 * (B_num * c_cfl) * (RL * SG) + 4 * (B_num * c_cfl) ^ 2 * SG ^ 2 by ring]
    have h3c : 2 * (B_num * c_cfl) ^ 2 * SG ^ 2 ≤
        4 * (B_num * c_cfl) ^ 2 *
          (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) :=
      (mul_le_mul_of_nonneg_left hSG_sq (by positivity)).trans_eq (by ring)
    rw [show RL ^ 2 = periodicMagL2Sq N h τDiv from hL2_sq τDiv] at h3b; linarith
  have hH1_ge : discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr ≤
      periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr := by
    rw [periodicMagH1Sq_def, periodicMagH1Sq_def]
    linarith [periodicMagL2Sq_nonneg N hh.le eNext, periodicMagL2Sq_nonneg N hh.le eCurr]
  have hsub := mul_le_mul_of_nonneg_left hH1_ge
    (by positivity : 0 ≤ 4 * B_num ^ 2 * c_cfl + 4 * (B_num * c_cfl) ^ 2)
  have hfin : |h * ∑ i : ZMod N, ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ| ≤
      (4 * B_num ^ 2 * c_cfl + 2 * B_num * B_lap * c_cfl + 4 * (B_num * c_cfl) ^ 2) *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) +
      (1 / 2) * periodicMagL2Sq N h τDiv := by
    have h0 := hcs1.trans_eq hexp; linarith
  have hhalf := mul_le_mul_of_nonneg_left hfin (half_pos hdt).le
  have hpad : 0 ≤ (2 * B_num ^ 2 * c_cfl + B_num * B_lap * c_cfl + 2 * (B_num * c_cfl) ^ 2) * dt *
      (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) :=
    mul_nonneg (by positivity) (add_nonneg (periodicMagH1Sq_nonneg N hh.le eNext)
      (periodicMagH1Sq_nonneg N hh.le eCurr))
  linarith

private lemma oneStep_h1_l2_diff_le {N : ℕ} [NeZero N]
    {h dt B_num B_grad B_lap c_cfl : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hdt : 0 < dt) (hc_nn : 0 ≤ c_cfl)
    {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext)
    (hmC : ∀ i, ‖mCurr i‖ ≤ B_num) (hmN : ∀ i, ‖mNext i‖ ≤ B_num)
    (hgExC : ∀ i, ‖(1 / h) • (mExCurr (i + 1) - mExCurr i)‖ ≤ B_grad)
    (hgExN : ∀ i, ‖(1 / h) • (mExNext (i + 1) - mExNext i)‖ ≤ B_grad)
    (hlExC : ∀ i, ‖periodicMagLap1D N h mExCurr i‖ ≤ B_lap)
    (hlExN : ∀ i, ‖periodicMagLap1D N h mExNext i‖ ≤ B_lap)
    (hcfl : dt ≤ c_cfl * h ^ 2) :
    let eCurr := mCurr - mExCurr; let eNext := mNext - mExNext
    let τDiv : ZMod N → MagVec :=
      fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i
    periodicMagL2Sq N h eNext - periodicMagL2Sq N h eCurr ≤
      (2 * B_lap + B_grad + 4 * B_num ^ 2 * c_cfl + 2 * B_num * B_lap * c_cfl +
        4 * (B_num * c_cfl) ^ 2 + 1) * dt *
          (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) +
        dt * periodicMagL2Sq N h τDiv := by
  intro eCurr eNext τDiv
  have hBnum : 0 ≤ B_num := le_trans (norm_nonneg _) (hmC 0)
  have hBgrad : 0 ≤ B_grad := le_trans (norm_nonneg _) (hgExC 0)
  have hBlap : 0 ≤ B_lap := le_trans (norm_nonneg _) (hlExC 0)
  let f1 : ZMod N → MagVec := fun i ↦ magCross (mNext i) (periodicMagLap1D N h eNext i)
  let f0 : ZMod N → MagVec := fun i ↦ magCross (mCurr i) (periodicMagLap1D N h eCurr i)
  let g1 : ZMod N → MagVec := fun i ↦ magCross (eNext i) (periodicMagLap1D N h mExNext i)
  let g0 : ZMod N → MagVec := fun i ↦ magCross (eCurr i) (periodicMagLap1D N h mExCurr i)
  have hrel : ∀ i : ZMod N,
      eNext i - eCurr i = -(dt / 2) • ((f1 i + g1 i) + (f0 i + g0 i)) - dt • τDiv i := fun i ↦ by
    have h1 := trapezoidalCN_error_eq (mExCurr := mExCurr) (mExNext := mExNext) hstep i
    ext c; have hc := congrArg (fun v : MagVec ↦ v c) h1
    simp only [Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      f1, f0, g1, g0, τDiv, eCurr, eNext] at hc ⊢; field_simp [hdt.ne'] at hc ⊢; linarith
  have hdiff : eCurr - eNext = (dt / 2) • ((f1 + g1) + (f0 + g0)) + dt • τDiv := by
    ext i c; have hc := congrArg (fun v : MagVec ↦ v c) (hrel i)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at hc ⊢; linarith
  have hexp : periodicMagL2Sq N h eNext - periodicMagL2Sq N h eCurr =
      -(dt / 2) * (h * ∑ i : ZMod N, ⟪eNext i + eCurr i, g1 i + g0 i⟫_ℝ) -
        (dt / 2) * (h * ∑ i : ZMod N, ⟪eNext i + eCurr i, f1 i + f0 i⟫_ℝ) -
        dt * (h * ∑ i : ZMod N, ⟪eNext i + eCurr i, τDiv i⟫_ℝ) := by
    simp only [periodicMagL2Sq_def, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : ZMod N, ‖eNext i‖ ^ 2 - ‖eCurr i‖ ^ 2 =
        -(dt / 2) * ⟪eNext i + eCurr i, g1 i + g0 i⟫_ℝ -
          (dt / 2) * ⟪eNext i + eCurr i, f1 i + f0 i⟫_ℝ - dt * ⟪eNext i + eCurr i, τDiv i⟫_ℝ :=
      fun i ↦ by
        have hs := congrArg (fun v : MagVec ↦ ⟪eNext i + eCurr i, v⟫_ℝ) (hrel i)
        have hid : ⟪eNext i + eCurr i, eNext i - eCurr i⟫_ℝ = ‖eNext i‖ ^ 2 - ‖eCurr i‖ ^ 2 := by
          rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, real_inner_comm (eCurr i) (eNext i)]; ring
        rw [hid, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          show (f1 i + g1 i) + (f0 i + g0 i) = (f1 i + f0 i) + (g1 i + g0 i) by abel,
          inner_add_right] at hs; linarith
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hL2_sq : ∀ u : ZMod N → MagVec, periodicMagL2Norm N h u ^ 2 = periodicMagL2Sq N h u :=
    fun u ↦ Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le u)
  have hg1 := magCross_bound_l2Norm_le hh.le hBlap eNext _ hlExN
  have hg0 := magCross_bound_l2Norm_le hh.le hBlap eCurr _ hlExC
  have h1g : |h * ∑ i : ZMod N, ⟪eNext i + eCurr i, g1 i + g0 i⟫_ℝ| ≤
      4 * B_lap * (periodicMagL2Sq N h eNext + periodicMagL2Sq N h eCurr) := by
    have hcs := (abs_sum_inner_le_l2 N hh.le (eNext + eCurr) (g1 + g0)).trans
      (mul_le_mul (periodicMagL2Norm_add_le N hh.le eNext eCurr)
        ((periodicMagL2Norm_add_le N hh.le g1 g0).trans (add_le_add hg1 hg0))
        (periodicMagL2Norm_nonneg _ _ _)
        (add_nonneg (periodicMagL2Norm_nonneg _ _ _) (periodicMagL2Norm_nonneg _ _ _)))
    change |h * ∑ i : ZMod N, ⟪eNext i + eCurr i, g1 i + g0 i⟫_ℝ| ≤ _ at hcs
    have hsq : (periodicMagL2Norm N h eNext + periodicMagL2Norm N h eCurr) *
          (B_lap * periodicMagL2Norm N h eNext + B_lap * periodicMagL2Norm N h eCurr) ≤
        2 * B_lap * (periodicMagL2Sq N h eNext + periodicMagL2Sq N h eCurr) := by
      have h0 : 0 ≤ B_lap * (periodicMagL2Norm N h eNext - periodicMagL2Norm N h eCurr) ^ 2 :=
        mul_nonneg hBlap (sq_nonneg _)
      rw [← hL2_sq eNext, ← hL2_sq eCurr]; linarith [show
        B_lap * (periodicMagL2Norm N h eNext - periodicMagL2Norm N h eCurr) ^ 2 =
        2 * B_lap * (periodicMagL2Norm N h eNext ^ 2 + periodicMagL2Norm N h eCurr ^ 2) -
        (periodicMagL2Norm N h eNext + periodicMagL2Norm N h eCurr) *
          (B_lap * periodicMagL2Norm N h eNext + B_lap * periodicMagL2Norm N h eCurr) by ring]
    linarith [periodicMagL2Sq_nonneg N hh.le eNext, periodicMagL2Sq_nonneg N hh.le eCurr,
      mul_nonneg hBlap (add_nonneg (periodicMagL2Sq_nonneg N hh.le eNext)
        (periodicMagL2Sq_nonneg N hh.le eCurr))]
  have hcross_id : h * ∑ i : ZMod N, ⟪eNext i + eCurr i, f1 i + f0 i⟫_ℝ =
      2 * (h * ∑ i : ZMod N, ⟪eNext i, f1 i⟫_ℝ) + 2 * (h * ∑ i : ZMod N, ⟪eCurr i, f0 i⟫_ℝ) +
        h * ∑ i : ZMod N, ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ := by
    have ht : ∀ i : ZMod N, ⟪eNext i + eCurr i, f1 i + f0 i⟫_ℝ =
        2 * ⟪eNext i, f1 i⟫_ℝ + 2 * ⟪eCurr i, f0 i⟫_ℝ + ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ :=
      fun i ↦ by rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
        inner_sub_right, inner_sub_right]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hcf := oneStep_h1_cross_l2_le hh hh1 hdt hBnum hBlap hc_nn hcfl hdiff
    (magCross_periodicMagLap1D_l2Norm_le hh hBnum mNext eNext hmN)
    (magCross_periodicMagLap1D_l2Norm_le hh hBnum mCurr eCurr hmC) hg1 hg0
  have hs1 := abs_sum_inner_err_self_cross_le_h1 hh hBgrad mNext mExNext hgExN
  have hs0 := abs_sum_inner_err_self_cross_le_h1 hh hBgrad mCurr mExCurr hgExC
  change |h * ∑ i : ZMod N, ⟪eNext i, f1 i⟫_ℝ| ≤
    (B_grad / 2) * periodicMagH1Sq N h eNext at hs1
  change |h * ∑ i : ZMod N, ⟪eCurr i, f0 i⟫_ℝ| ≤
    (B_grad / 2) * periodicMagH1Sq N h eCurr at hs0
  have htau_in : |h * ∑ i : ZMod N, ⟪eNext i + eCurr i, τDiv i⟫_ℝ| ≤
      (2 / 3) * (periodicMagL2Sq N h eNext + periodicMagL2Sq N h eCurr) +
        (3 / 4) * periodicMagL2Sq N h τDiv := by
    have hcs := (abs_sum_inner_le_l2 N hh.le (eNext + eCurr) τDiv).trans
      (mul_le_mul_of_nonneg_right (periodicMagL2Norm_add_le N hh.le eNext eCurr)
        (periodicMagL2Norm_nonneg _ _ _))
    change |h * ∑ i : ZMod N, ⟪eNext i + eCurr i, τDiv i⟫_ℝ| ≤ _ at hcs
    have h0 : 0 ≤ (1 / 3 : ℝ) * (periodicMagL2Norm N h eNext - periodicMagL2Norm N h eCurr) ^ 2 +
        (1 / 12 : ℝ) * (2 * (periodicMagL2Norm N h eNext + periodicMagL2Norm N h eCurr) -
          3 * periodicMagL2Norm N h τDiv) ^ 2 := by positivity
    rw [← hL2_sq eNext, ← hL2_sq eCurr, ← hL2_sq τDiv]
    linarith [show (1 / 3 : ℝ) * (periodicMagL2Norm N h eNext - periodicMagL2Norm N h eCurr) ^ 2 +
        (1 / 12 : ℝ) * (2 * (periodicMagL2Norm N h eNext + periodicMagL2Norm N h eCurr) -
          3 * periodicMagL2Norm N h τDiv) ^ 2 =
        (2 / 3) * (periodicMagL2Norm N h eNext ^ 2 + periodicMagL2Norm N h eCurr ^ 2) +
          (3 / 4) * periodicMagL2Norm N h τDiv ^ 2 -
          (periodicMagL2Norm N h eNext + periodicMagL2Norm N h eCurr) *
            periodicMagL2Norm N h τDiv by ring]
  have hL2_le : periodicMagL2Sq N h eNext + periodicMagL2Sq N h eCurr ≤
      periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr := by
    rw [periodicMagH1Sq_def, periodicMagH1Sq_def]
    linarith [discreteDirichletEnergy1D_nonneg N hh.le eNext,
      discreteDirichletEnergy1D_nonneg N hh.le eCurr]
  have hg_l := mul_le_mul_of_nonneg_left (abs_le.mp h1g).1 (half_pos hdt).le
  have hs1_l := mul_le_mul_of_nonneg_left (abs_le.mp hs1).1 hdt.le
  have hs0_l := mul_le_mul_of_nonneg_left (abs_le.mp hs0).1 hdt.le
  have hcf_r : -(dt / 2) * (h * ∑ i : ZMod N, ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ) ≤
      (4 * B_num ^ 2 * c_cfl + 2 * B_num * B_lap * c_cfl + 4 * (B_num * c_cfl) ^ 2) * dt *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) +
      (1 / 4) * dt * periodicMagL2Sq N h τDiv := by
    have hneg := mul_le_mul_of_nonneg_left
      (neg_le_abs (h * ∑ i : ZMod N, ⟪eCurr i - eNext i, f1 i - f0 i⟫_ℝ)) (half_pos hdt).le
    linarith only [hcf, hneg]
  have htau_l := mul_le_mul_of_nonneg_left (abs_le.mp htau_in).1 hdt.le
  have hL2_m := mul_le_mul_of_nonneg_left hL2_le
    (mul_nonneg hdt.le (by positivity : 0 ≤ 2 * B_lap + 2 / 3))
  have hH_nn : 0 ≤ periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr :=
    add_nonneg (periodicMagH1Sq_nonneg N hh.le eNext) (periodicMagH1Sq_nonneg N hh.le eCurr)
  have hpad1 : 0 ≤ (1 / 3 : ℝ) * dt * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) :=
    mul_nonneg (by positivity) hH_nn
  have hpad2 : 0 ≤ (B_grad / 2) * dt * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) :=
    mul_nonneg (by positivity) hH_nn
  rw [hexp, hcross_id]; linarith

private lemma sum_inner_neg_lap_bound {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h)
    (w z : ZMod N → MagVec) :
    |h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h w i, z i⟫_ℝ| ≤
      Real.sqrt (discreteDirichletEnergy1D N h w) *
        Real.sqrt (discreteDirichletEnergy1D N h z) := by
  rw [sum_inner_sub_periodicMagLap1D_eq_grad]
  have h1 := abs_sum_inner_le_l2 N hh.le
    (fun i ↦ (1 / h) • (w (i + 1) - w i)) (fun i ↦ (1 / h) • (z (i + 1) - z i))
  have hd : ∀ u : ZMod N → MagVec,
      periodicMagL2Sq N h (fun i ↦ (1 / h) • (u (i + 1) - u i)) =
        discreteDirichletEnergy1D N h u := fun u ↦ by
    rw [periodicMagL2Sq_def, discreteDirichletEnergy1D_def]
    have hh_ne : h ≠ 0 := hh.ne'
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]; field_simp
  rwa [periodicMagL2Norm_def, periodicMagL2Norm_def, hd, hd] at h1

private lemma oneStep_h1_grad_f_term_le {N : ℕ} [NeZero N] {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    (mCurr mNext eCurr eNext : ZMod N → MagVec) (hdiff : ∀ i, ‖mNext i - mCurr i‖ ≤ δ) :
    |h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i,
        magCross (mNext i) (periodicMagLap1D N h eNext i) +
          magCross (mCurr i) (periodicMagLap1D N h eCurr i)⟫_ℝ| ≤
      (2 * δ / h ^ 2) *
        (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) := by
  have hlap_add : ∀ i : ZMod N, -periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i =
      -(periodicMagLap1D N h eNext i + periodicMagLap1D N h eCurr i) := fun i ↦ by
    rw [show (fun j ↦ eNext j + eCurr j) = eNext + eCurr from rfl, periodicMagLap1D_add]
  have hid : ∀ i : ZMod N, ⟪-(periodicMagLap1D N h eNext i + periodicMagLap1D N h eCurr i),
        magCross (mNext i) (periodicMagLap1D N h eNext i) +
          magCross (mCurr i) (periodicMagLap1D N h eCurr i)⟫_ℝ =
      -⟪periodicMagLap1D N h eCurr i,
        magCross (mNext i - mCurr i) (periodicMagLap1D N h eNext i)⟫_ℝ := fun i ↦ by
    rw [inner_neg_left, inner_add_left, inner_add_right, inner_add_right]
    have hz1 : ⟪periodicMagLap1D N h eNext i,
        magCross (mNext i) (periodicMagLap1D N h eNext i)⟫_ℝ = 0 := inner_self_magCross_right _ _
    have hz0 : ⟪periodicMagLap1D N h eCurr i,
        magCross (mCurr i) (periodicMagLap1D N h eCurr i)⟫_ℝ = 0 := inner_self_magCross_right _ _
    have hsw := inner_magCross_swap_sub (periodicMagLap1D N h eCurr i) (mNext i)
      (periodicMagLap1D N h eNext i) (mCurr i)
    linarith
  simp_rw [hlap_add, hid]
  have h1 : |h * ∑ i : ZMod N, -⟪periodicMagLap1D N h eCurr i,
          magCross (mNext i - mCurr i) (periodicMagLap1D N h eNext i)⟫_ℝ| ≤
      δ * (periodicMagL2Norm N h (periodicMagLap1D N h eCurr) *
        periodicMagL2Norm N h (periodicMagLap1D N h eNext)) := by
    have habs : |h * ∑ i : ZMod N, -⟪periodicMagLap1D N h eCurr i,
            magCross (mNext i - mCurr i) (periodicMagLap1D N h eNext i)⟫_ℝ| ≤
        h * ∑ i : ZMod N, ‖periodicMagLap1D N h eCurr i‖ *
          (δ * ‖periodicMagLap1D N h eNext i‖) := by
      rw [Finset.sum_neg_distrib, mul_neg, abs_neg, abs_mul, abs_of_nonneg hh.le]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans
        (Finset.sum_le_sum fun i _ ↦ (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_magCross_le _ _).trans
            (mul_le_mul_of_nonneg_right (hdiff i) (norm_nonneg _))) (norm_nonneg _)))) hh.le
    have hsc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
      (fun i ↦ ‖periodicMagLap1D N h eCurr i‖) (fun i ↦ ‖periodicMagLap1D N h eNext i‖)
    have hcs : h * ∑ i : ZMod N,
          ‖periodicMagLap1D N h eCurr i‖ * ‖periodicMagLap1D N h eNext i‖ ≤
        periodicMagL2Norm N h (periodicMagLap1D N h eCurr) *
          periodicMagL2Norm N h (periodicMagLap1D N h eNext) := by
      rw [periodicMagL2Norm_def, periodicMagL2Norm_def,
        ← Real.sqrt_mul (periodicMagL2Sq_nonneg N hh.le _)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, periodicMagL2Sq_def, periodicMagL2Sq_def]
      exact (mul_le_mul_of_nonneg_left hsc (sq_nonneg h)).trans_eq (by ring)
    have hre : h * ∑ i : ZMod N, ‖periodicMagLap1D N h eCurr i‖ *
          (δ * ‖periodicMagLap1D N h eNext i‖) =
        δ * (h * ∑ i : ZMod N, ‖periodicMagLap1D N h eCurr i‖ *
          ‖periodicMagLap1D N h eNext i‖) := by
      simp_rw [← mul_assoc, mul_comm _ δ, mul_assoc, ← Finset.mul_sum]; ring
    exact habs.trans (hre ▸ mul_le_mul_of_nonneg_left hcs hδ)
  have hmul := (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (periodicMagLap1D_l2Norm_le_grad hh eCurr) (periodicMagLap1D_l2Norm_le_grad hh eNext)
    (Real.sqrt_nonneg _) (by positivity)) hδ)).trans_eq (by ring :
      δ * ((2 / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr) *
        ((2 / h) * Real.sqrt (discreteDirichletEnergy1D N h eNext))) =
      (4 * δ / h ^ 2) * (Real.sqrt (discreteDirichletEnergy1D N h eCurr) *
        Real.sqrt (discreteDirichletEnergy1D N h eNext)))
  have hgeo : Real.sqrt (discreteDirichletEnergy1D N h eCurr) *
        Real.sqrt (discreteDirichletEnergy1D N h eNext) ≤
      (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) / 2 := by
    nlinarith only [sq_nonneg (Real.sqrt (discreteDirichletEnergy1D N h eCurr) -
        Real.sqrt (discreteDirichletEnergy1D N h eNext)),
      Real.sq_sqrt (discreteDirichletEnergy1D_nonneg N hh.le eCurr),
      Real.sq_sqrt (discreteDirichletEnergy1D_nonneg N hh.le eNext)]
  have hmul2 := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 4 * δ / h ^ 2)
  exact hmul.trans (hmul2.trans_eq (by ring))

private lemma oneStep_h1_grad_diff_le {N : ℕ} [NeZero N] {h dt B_lap B_glap δ : ℝ}
    (hh : 0 < h) (hdt : 0 < dt) (hδ : 0 ≤ δ)
    {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext)
    (hlExC : ∀ i, ‖periodicMagLap1D N h mExCurr i‖ ≤ B_lap)
    (hlExN : ∀ i, ‖periodicMagLap1D N h mExNext i‖ ≤ B_lap)
    (hglExC : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExCurr (i + 1) - periodicMagLap1D N h mExCurr i)‖ ≤ B_glap)
    (hglExN : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExNext (i + 1) - periodicMagLap1D N h mExNext i)‖ ≤ B_glap)
    (hdiff : ∀ i, ‖mNext i - mCurr i‖ ≤ δ) :
    let eCurr := mCurr - mExCurr; let eNext := mNext - mExNext
    let τDiv : ZMod N → MagVec :=
      fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i
    discreteDirichletEnergy1D N h eNext - discreteDirichletEnergy1D N h eCurr ≤
      (2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) + 1 / 2) * dt *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) +
      (dt * δ / h ^ 2) *
        (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) +
      dt * discreteDirichletEnergy1D N h τDiv := by
  intro eCurr eNext τDiv
  have hBlap : 0 ≤ B_lap := le_trans (norm_nonneg _) (hlExC 0)
  have hBglap : 0 ≤ B_glap := le_trans (norm_nonneg _) (hglExC 0)
  let f1 : ZMod N → MagVec := fun i ↦ magCross (mNext i) (periodicMagLap1D N h eNext i)
  let f0 : ZMod N → MagVec := fun i ↦ magCross (mCurr i) (periodicMagLap1D N h eCurr i)
  let g1 : ZMod N → MagVec := fun i ↦ magCross (eNext i) (periodicMagLap1D N h mExNext i)
  let g0 : ZMod N → MagVec := fun i ↦ magCross (eCurr i) (periodicMagLap1D N h mExCurr i)
  have hrel : ∀ i : ZMod N,
      eNext i - eCurr i = -(dt / 2) • ((f1 i + g1 i) + (f0 i + g0 i)) - dt • τDiv i := fun i ↦ by
    have h1 := trapezoidalCN_error_eq (mExCurr := mExCurr) (mExNext := mExNext) hstep i
    ext c; have hc := congrArg (fun v : MagVec ↦ v c) h1
    simp only [Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      f1, f0, g1, g0, τDiv, eCurr, eNext] at hc ⊢; field_simp [hdt.ne'] at hc ⊢; linarith
  have hG_lhs : h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i,
        eNext i - eCurr i⟫_ℝ =
      discreteDirichletEnergy1D N h eNext - discreteDirichletEnergy1D N h eCurr := by
    rw [sum_inner_sub_periodicMagLap1D_eq_grad, discreteDirichletEnergy1D_def,
      discreteDirichletEnergy1D_def]
    have hab : ∀ x y : MagVec, ⟪(1 / h) • (x + y), (1 / h) • (x - y)⟫_ℝ =
        (1 / h ^ 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := fun x y ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm y x]; ring
    have ht : ∀ i : ZMod N, ⟪(1 / h) • ((eNext (i + 1) + eCurr (i + 1)) - (eNext i + eCurr i)),
          (1 / h) • ((eNext (i + 1) - eCurr (i + 1)) - (eNext i - eCurr i))⟫_ℝ =
        (1 / h ^ 2) * (‖eNext (i + 1) - eNext i‖ ^ 2 - ‖eCurr (i + 1) - eCurr i‖ ^ 2) :=
      fun i ↦ by
        rw [show (eNext (i + 1) + eCurr (i + 1)) - (eNext i + eCurr i) =
            (eNext (i + 1) - eNext i) + (eCurr (i + 1) - eCurr i) by abel,
          show (eNext (i + 1) - eCurr (i + 1)) - (eNext i - eCurr i) =
            (eNext (i + 1) - eNext i) - (eCurr (i + 1) - eCurr i) by abel]
        exact hab _ _
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
    have hh_ne : h ≠ 0 := hh.ne'; field_simp
  have hexpG : discreteDirichletEnergy1D N h eNext - discreteDirichletEnergy1D N h eCurr =
      -(dt / 2) * (h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i,
          g1 i + g0 i⟫_ℝ) -
        (dt / 2) * (h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i,
          f1 i + f0 i⟫_ℝ) -
        dt * (h * ∑ i : ZMod N,
          ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, τDiv i⟫_ℝ) := by
    rw [← hG_lhs]
    have hterm : ∀ i : ZMod N, ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i,
          eNext i - eCurr i⟫_ℝ =
        -(dt / 2) * ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, g1 i + g0 i⟫_ℝ -
          (dt / 2) * ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, f1 i + f0 i⟫_ℝ -
          dt * ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, τDiv i⟫_ℝ := fun i ↦ by
      have hs := congrArg (fun v : MagVec ↦
        ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, v⟫_ℝ) (hrel i)
      rw [hs, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        show (f1 i + g1 i) + (f0 i + g0 i) = (f1 i + f0 i) + (g1 i + g0 i) by abel,
        inner_add_right]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hg_term : |h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i,
        g1 i + g0 i⟫_ℝ| ≤
      4 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) := by
    have hgN : discreteDirichletEnergy1D N h g1 ≤
        (2 * B_lap ^ 2 + 2 * B_glap ^ 2) * periodicMagH1Sq N h eNext := by
      have h0 := discreteDirichletEnergy1D_magCross_le N hh eNext (periodicMagLap1D N h mExNext)
        hlExN hglExN
      rw [periodicMagH1Sq_def]
      nlinarith [periodicMagL2Sq_nonneg N hh.le eNext,
        discreteDirichletEnergy1D_nonneg N hh.le eNext, sq_nonneg B_lap, sq_nonneg B_glap]
    have hgC : discreteDirichletEnergy1D N h g0 ≤
        (2 * B_lap ^ 2 + 2 * B_glap ^ 2) * periodicMagH1Sq N h eCurr := by
      have h0 := discreteDirichletEnergy1D_magCross_le N hh eCurr (periodicMagLap1D N h mExCurr)
        hlExC hglExC
      rw [periodicMagH1Sq_def]
      nlinarith [periodicMagL2Sq_nonneg N hh.le eCurr,
        discreteDirichletEnergy1D_nonneg N hh.le eCurr, sq_nonneg B_lap, sq_nonneg B_glap]
    have hprod := (sum_inner_neg_lap_bound hh (fun j ↦ eNext j + eCurr j) (g1 + g0)).trans
      (mul_le_mul (Real.sqrt_le_sqrt (discreteDirichletEnergy1D_add_le N hh.le eNext eCurr))
        (Real.sqrt_le_sqrt (discreteDirichletEnergy1D_add_le N hh.le g1 g0))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hR1 : Real.sqrt
          (2 * (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr)) ≤
        Real.sqrt (2 * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr)) :=
      Real.sqrt_le_sqrt (by
        rw [periodicMagH1Sq_def, periodicMagH1Sq_def]
        linarith [periodicMagL2Sq_nonneg N hh.le eNext, periodicMagL2Sq_nonneg N hh.le eCurr])
    have hR2 : Real.sqrt
          (2 * (discreteDirichletEnergy1D N h g1 + discreteDirichletEnergy1D N h g0)) ≤
        Real.sqrt (2 * (2 * B_lap ^ 2 + 2 * B_glap ^ 2)) *
          Real.sqrt (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsqH := Real.sq_sqrt (add_nonneg (periodicMagH1Sq_nonneg N hh.le eNext)
      (periodicMagH1Sq_nonneg N hh.le eCurr))
    calc |h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, g1 i + g0 i⟫_ℝ|
        ≤ Real.sqrt (2 * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr)) *
            (Real.sqrt (2 * (2 * B_lap ^ 2 + 2 * B_glap ^ 2)) *
              Real.sqrt (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr)) :=
          hprod.trans (mul_le_mul hR1 hR2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ _ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
          have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hH_nn : 0 ≤ periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr :=
            add_nonneg (periodicMagH1Sq_nonneg N hh.le eNext) (periodicMagH1Sq_nonneg N hh.le eCurr)
          have heq : (Real.sqrt 2 * Real.sqrt (periodicMagH1Sq N h eNext +
                periodicMagH1Sq N h eCurr)) *
              (Real.sqrt 2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) *
                Real.sqrt (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr)) =
              2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) *
                (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) := by
            calc _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) *
                    (Real.sqrt (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) *
                      Real.sqrt (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr)) := by
                  ring
              _ = 2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) *
                    (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) := by
                  rw [h2sq, Real.mul_self_sqrt hH_nn]
          rw [heq]
          nlinarith only [mul_nonneg (Real.sqrt_nonneg (2 * B_lap ^ 2 + 2 * B_glap ^ 2)) hH_nn]
  have hf_term := oneStep_h1_grad_f_term_le hh hδ mCurr mNext eCurr eNext hdiff
  change |h * ∑ i : ZMod N,
    ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, f1 i + f0 i⟫_ℝ| ≤ _ at hf_term
  have htau_g : |h * ∑ i : ZMod N,
        ⟪-periodicMagLap1D N h (fun j ↦ eNext j + eCurr j) i, τDiv i⟫_ℝ| ≤
      (1 / 2) * (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) +
        discreteDirichletEnergy1D N h τDiv := by
    have h1 := (sum_inner_neg_lap_bound hh (fun j ↦ eNext j + eCurr j) τDiv).trans
      (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (discreteDirichletEnergy1D_add_le N hh.le eNext eCurr))
        (Real.sqrt_nonneg _))
    have hsq1 : Real.sqrt (2 * (discreteDirichletEnergy1D N h eNext +
          discreteDirichletEnergy1D N h eCurr)) ^ 2 =
        2 * (discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr) :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (add_nonneg
        (discreteDirichletEnergy1D_nonneg N hh.le eNext)
        (discreteDirichletEnergy1D_nonneg N hh.le eCurr)))
    have hsq2 : Real.sqrt (discreteDirichletEnergy1D N h τDiv) ^ 2 =
        discreteDirichletEnergy1D N h τDiv :=
      Real.sq_sqrt (discreteDirichletEnergy1D_nonneg N hh.le τDiv)
    nlinarith [sq_nonneg (Real.sqrt (2 * (discreteDirichletEnergy1D N h eNext +
          discreteDirichletEnergy1D N h eCurr)) / 2 -
        Real.sqrt (discreteDirichletEnergy1D N h τDiv))]
  have hG_le : discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr ≤
      periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr := by
    rw [periodicMagH1Sq_def, periodicMagH1Sq_def]
    linarith [periodicMagL2Sq_nonneg N hh.le eNext, periodicMagL2Sq_nonneg N hh.le eCurr]
  rw [hexpG]
  have hg1 := mul_le_mul_of_nonneg_left (abs_le.mp hg_term).1 (half_pos hdt).le
  have hf1 := mul_le_mul_of_nonneg_left (abs_le.mp hf_term).1 (half_pos hdt).le
  have htau1 := mul_le_mul_of_nonneg_left (abs_le.mp htau_g).1 hdt.le
  have hG1 := mul_le_mul_of_nonneg_left hG_le (mul_nonneg hdt.le (by norm_num : (0 : ℝ) ≤ 1 / 2))
  ring_nf at hg1 hf1 htau1 hG1 ⊢; linarith only [hg1, hf1, htau1, hG1]

private lemma oneStep_h1_diff_bound {N : ℕ} [NeZero N] {h dt B_num B_grad B_lap B_glap δ c_cfl : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hdt : 0 < dt) (hδ : 0 ≤ δ) (hc_nn : 0 ≤ c_cfl)
    {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext)
    (hmC : ∀ i, ‖mCurr i‖ ≤ B_num) (hmN : ∀ i, ‖mNext i‖ ≤ B_num)
    (hgExC : ∀ i, ‖(1 / h) • (mExCurr (i + 1) - mExCurr i)‖ ≤ B_grad)
    (hgExN : ∀ i, ‖(1 / h) • (mExNext (i + 1) - mExNext i)‖ ≤ B_grad)
    (hlExC : ∀ i, ‖periodicMagLap1D N h mExCurr i‖ ≤ B_lap)
    (hlExN : ∀ i, ‖periodicMagLap1D N h mExNext i‖ ≤ B_lap)
    (hglExC : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExCurr (i + 1) - periodicMagLap1D N h mExCurr i)‖ ≤ B_glap)
    (hglExN : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExNext (i + 1) - periodicMagLap1D N h mExNext i)‖ ≤ B_glap)
    (hdiff : ∀ i, ‖mNext i - mCurr i‖ ≤ δ) (hcfl : dt ≤ c_cfl * h ^ 2) :
    let eCurr := mCurr - mExCurr; let eNext := mNext - mExNext
    let τDiv : ZMod N → MagVec :=
      fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i
    let C_fixed := 2 * B_lap + B_grad + 2 + 4 * B_num ^ 2 * c_cfl +
      2 * B_num * B_lap * c_cfl + 4 * (B_num * c_cfl) ^ 2 +
      2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2)
    periodicMagH1Sq N h eNext - periodicMagH1Sq N h eCurr ≤
      C_fixed * dt * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) +
        (dt * δ / h ^ 2) * (discreteDirichletEnergy1D N h eNext +
          discreteDirichletEnergy1D N h eCurr) +
        dt * periodicMagH1Sq N h τDiv := by
  have hl := oneStep_h1_l2_diff_le hh hh1 hdt hc_nn hstep hmC hmN hgExC hgExN hlExC hlExN hcfl
  have hg := oneStep_h1_grad_diff_le hh hdt hδ hstep hlExC hlExN hglExC hglExN hdiff
  have hH_nn : 0 ≤ periodicMagH1Sq N h (mNext - mExNext) +
      periodicMagH1Sq N h (mCurr - mExCurr) :=
    add_nonneg (periodicMagH1Sq_nonneg N hh.le _) (periodicMagH1Sq_nonneg N hh.le _)
  have hpad : (1 / 2 : ℝ) * dt * (periodicMagH1Sq N h (mNext - mExNext) +
      periodicMagH1Sq N h (mCurr - mExCurr)) ≤
      1 * dt * (periodicMagH1Sq N h (mNext - mExNext) + periodicMagH1Sq N h (mCurr - mExCurr)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hdt]) hH_nn
  dsimp only at hl hg hpad ⊢
  simp only [periodicMagH1Sq_def] at hl hg hpad ⊢
  linarith

/-- Repaired one-step discrete-`H^1_h` error bound for the 1D periodic trapezoidal Crank–Nicolson
scheme with an `h`-independent constant `K_h1` under `‖m^{n+1} - m^n‖_∞ ≤ B_step * dt` and
parabolic time-step ratio `dt ≤ c_cfl * h ^ 2` (`h ≤ 1`). -/
theorem trapezoidalCN_oneStep_h1_bound_of_cfl {N : ℕ} [NeZero N]
    {h dt B_num B_grad B_lap B_glap B_step c_cfl : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hdt : 0 < dt) (hc_nn : 0 ≤ c_cfl)
    {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext)
    (hmC : ∀ i, ‖mCurr i‖ ≤ B_num) (hmN : ∀ i, ‖mNext i‖ ≤ B_num)
    (hgExC : ∀ i, ‖(1 / h) • (mExCurr (i + 1) - mExCurr i)‖ ≤ B_grad)
    (hgExN : ∀ i, ‖(1 / h) • (mExNext (i + 1) - mExNext i)‖ ≤ B_grad)
    (hlExC : ∀ i, ‖periodicMagLap1D N h mExCurr i‖ ≤ B_lap)
    (hlExN : ∀ i, ‖periodicMagLap1D N h mExNext i‖ ≤ B_lap)
    (hglExC : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExCurr (i + 1) - periodicMagLap1D N h mExCurr i)‖ ≤ B_glap)
    (hglExN : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExNext (i + 1) - periodicMagLap1D N h mExNext i)‖ ≤ B_glap)
    (hBstep : 0 ≤ B_step) (hdiff : ∀ i, ‖mNext i - mCurr i‖ ≤ B_step * dt)
    (hcfl : dt ≤ c_cfl * h ^ 2)
    (hdt_small : dt * (2 * B_lap + B_grad + 2 + 4 * B_num ^ 2 * c_cfl +
      2 * B_num * B_lap * c_cfl + 4 * (B_num * c_cfl) ^ 2 +
      2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) + B_step * c_cfl) ≤ 1 / 2) :
    let K_h1 := 2 * B_lap + B_grad + 2 + 4 * B_num ^ 2 * c_cfl +
      2 * B_num * B_lap * c_cfl + 4 * (B_num * c_cfl) ^ 2 +
      2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) + B_step * c_cfl
    let eCurr := mCurr - mExCurr; let eNext := mNext - mExNext
    let τDiv : ZMod N → MagVec :=
      fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i
    periodicMagH1Sq N h eNext ≤
      (1 + 4 * K_h1 * dt) * periodicMagH1Sq N h eCurr + 2 * dt * periodicMagH1Sq N h τDiv := by
  intro K_h1 eCurr eNext τDiv
  have h1 := oneStep_h1_diff_bound hh hh1 hdt (mul_nonneg hBstep hdt.le) hc_nn hstep hmC hmN
    hgExC hgExN hlExC hlExN hglExC hglExN hdiff hcfl
  have hdt_h2 : dt / h ^ 2 ≤ c_cfl := (div_le_iff₀ (pow_pos hh 2)).mpr hcfl
  have hdt_step : dt * (B_step * dt) / h ^ 2 ≤ (B_step * c_cfl) * dt := by
    rw [show dt * (B_step * dt) / h ^ 2 = (B_step * (dt / h ^ 2)) * dt by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_h2 hBstep) hdt.le
  have hG_le : discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr ≤
      periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr := by
    rw [periodicMagH1Sq_def, periodicMagH1Sq_def]
    linarith [periodicMagL2Sq_nonneg N hh.le eNext, periodicMagL2Sq_nonneg N hh.le eCurr]
  have hcomb : periodicMagH1Sq N h eNext - periodicMagH1Sq N h eCurr ≤
      K_h1 * dt * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) +
        dt * periodicMagH1Sq N h τDiv := by
    have hm := mul_le_mul_of_nonneg_right hdt_step (add_nonneg
      (discreteDirichletEnergy1D_nonneg N hh.le eNext)
      (discreteDirichletEnergy1D_nonneg N hh.le eCurr))
    have hm2 := mul_le_mul_of_nonneg_left hG_le (mul_nonneg (mul_nonneg hBstep hc_nn) hdt.le)
    nlinarith
  have hraw : (1 - K_h1 * dt) * periodicMagH1Sq N h eNext ≤
      (1 + K_h1 * dt) * periodicMagH1Sq N h eCurr + dt * periodicMagH1Sq N h τDiv := by linarith
  have hK_nn : 0 ≤ K_h1 := by
    have hBm : 0 ≤ B_num := le_trans (norm_nonneg _) (hmC 0)
    have hBl : 0 ≤ B_lap := le_trans (norm_nonneg _) (hlExC 0)
    have hBg : 0 ≤ B_grad := le_trans (norm_nonneg _) (hgExC 0)
    dsimp only [K_h1]; positivity
  have hx : K_h1 * dt ≤ 1 / 2 := by nlinarith
  have hx_nn : 0 ≤ K_h1 * dt := mul_nonneg hK_nn hdt.le
  have hpos : 0 < 1 - K_h1 * dt := by linarith
  have ha : 1 + K_h1 * dt ≤ (1 + 4 * K_h1 * dt) * (1 - K_h1 * dt) := by nlinarith
  have hb : dt ≤ (2 * dt) * (1 - K_h1 * dt) := by nlinarith
  exact (mul_le_mul_iff_right₀ hpos).mp (hraw.trans (by
    linarith [mul_le_mul_of_nonneg_right ha (periodicMagH1Sq_nonneg N hh.le eCurr),
      mul_le_mul_of_nonneg_right hb (periodicMagH1Sq_nonneg N hh.le τDiv)]))

/-! ### Part 2: A Priori Bootstrap & Multi-Step `O(dt^2 + h^2)` CFL Convergence -/

private lemma linf_sq_le_of_sobolev {N : ℕ} [NeZero N] {h L_dom : ℝ}
    (hh : 0 < h) (hL : 0 < L_dom) (hN : L_dom ≤ (N : ℝ) * h) (u : ZMod N → MagVec) (j : ZMod N) :
    ‖u j‖ ^ 2 ≤ (1 / L_dom) * periodicMagL2Sq N h u +
      2 * Real.sqrt (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u) := by
  have hsob := discrete_sobolev_linf_sq_le N hh u j
  have hNh : 0 < (N : ℝ) * h := lt_of_lt_of_le hL hN
  have hdiv : ‖u j‖ ^ 2 ≤ (periodicMagL2Sq N h u +
      2 * ((N : ℝ) * h) * Real.sqrt (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u)) /
      ((N : ℝ) * h) :=
    (le_div_iff₀' hNh).mpr hsob
  have h1 : periodicMagL2Sq N h u / ((N : ℝ) * h) ≤ periodicMagL2Sq N h u / L_dom :=
    div_le_div_of_nonneg_left (periodicMagL2Sq_nonneg N hh.le u) hL hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [add_div, show 2 * ((N : ℝ) * h) * Real.sqrt
      (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u) / ((N : ℝ) * h) =
      2 * Real.sqrt (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u) by
      field_simp [hNh.ne', hN_ne]] at hdiv
  linarith [show periodicMagL2Sq N h u / L_dom = (1 / L_dom) * periodicMagL2Sq N h u by ring]

private lemma linf_sq_le_h1 {N : ℕ} [NeZero N] {h L_dom : ℝ}
    (hh : 0 < h) (hL : 0 < L_dom) (hN : L_dom ≤ (N : ℝ) * h) (u : ZMod N → MagVec) (j : ZMod N) :
    ‖u j‖ ^ 2 ≤ (1 / L_dom + 1) * periodicMagH1Sq N h u := by
  have h0 := linf_sq_le_of_sobolev hh hL hN u j
  have ham : 2 * Real.sqrt (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u) ≤
      periodicMagL2Sq N h u + discreteDirichletEnergy1D N h u := by
    rw [Real.sqrt_mul (periodicMagL2Sq_nonneg N hh.le u)]
    nlinarith only [sq_nonneg (Real.sqrt (periodicMagL2Sq N h u) -
        Real.sqrt (discreteDirichletEnergy1D N h u)),
      Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le u),
      Real.sq_sqrt (discreteDirichletEnergy1D_nonneg N hh.le u)]
  rw [periodicMagH1Sq_def]
  linarith [mul_le_mul_of_nonneg_left (discreteDirichletEnergy1D_nonneg N hh.le u)
    (one_div_nonneg.mpr hL.le)]

private lemma oneStep_l2_pass1 {N : ℕ} [NeZero N]
    {h dt B_num B_grad B_lap c_cfl : ℝ}
    (hh : 0 < h) (hdt : 0 < dt) (hBnum : 0 ≤ B_num) (hBgrad : 0 ≤ B_grad) (hBlap : 0 ≤ B_lap)
    (_hc_nn : 0 ≤ c_cfl) {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext)
    (hmC : ∀ i, ‖mCurr i‖ ≤ B_num)
    (hgExN : ∀ i, ‖(1 / h) • (mExNext (i + 1) - mExNext i)‖ ≤ B_grad)
    (hlExC : ∀ i, ‖periodicMagLap1D N h mExCurr i‖ ≤ B_lap)
    (hcfl : dt ≤ c_cfl * h ^ 2) (hBg_small : B_grad * c_cfl * h ≤ 1 / 4) :
    let eCurr := mCurr - mExCurr; let eNext := mNext - mExNext
    let τDiv : ZMod N → MagVec :=
      fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i
    periodicMagL2Norm N h eNext ≤ 2 * (periodicMagL2Norm N h eCurr +
      (dt / 2) * ((2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr) +
        B_lap * periodicMagL2Norm N h eCurr) +
      dt * periodicMagL2Norm N h τDiv) := by
  intro eCurr eNext τDiv
  let A0 : ZMod N → MagVec := fun i ↦ magCross (mCurr i) (periodicMagLap1D N h eCurr i) +
    magCross (eCurr i) (periodicMagLap1D N h mExCurr i)
  have hrel : ∀ i : ZMod N,
      eNext i + (dt / 2) • (magCross (mNext i) (periodicMagLap1D N h eNext i) +
        magCross (eNext i) (periodicMagLap1D N h mExNext i)) =
      eCurr i - (dt / 2) • A0 i - dt • τDiv i := fun i ↦ by
    have h1 := trapezoidalCN_error_eq (mExCurr := mExCurr) (mExNext := mExNext) hstep i
    ext c; have hc := congrArg (fun v : MagVec ↦ v c) h1
    simp only [Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      A0, τDiv, eCurr, eNext] at hc ⊢; field_simp [hdt.ne'] at hc ⊢; linarith
  have hnorm_eNext : periodicMagL2Sq N h eNext = h * ∑ i : ZMod N, ⟪eNext i, eNext i⟫_ℝ := by
    rw [periodicMagL2Sq_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦
      (real_inner_self_eq_norm_sq _).symm
  have hlhs_cross : |h * ∑ i : ZMod N, ⟪eNext i, magCross (mNext i) (periodicMagLap1D N h eNext i) +
        magCross (eNext i) (periodicMagLap1D N h mExNext i)⟫_ℝ| ≤
      (2 * B_grad / h) * periodicMagL2Sq N h eNext := by
    have hpt : ∀ i : ZMod N, ⟪eNext i, magCross (mNext i) (periodicMagLap1D N h eNext i) +
          magCross (eNext i) (periodicMagLap1D N h mExNext i)⟫_ℝ =
        ⟪eNext i, magCross (mNext i) (periodicMagLap1D N h eNext i)⟫_ℝ := fun i ↦ by
      rw [inner_add_right, inner_self_magCross_left, add_zero]
    simp_rw [hpt]
    have h1 := abs_sum_inner_err_self_cross_le hh hBgrad mNext mExNext hgExN
    change |h * ∑ i : ZMod N, ⟪eNext i, magCross (mNext i) (periodicMagLap1D N h eNext i)⟫_ℝ| ≤
      B_grad *
        (periodicMagL2Norm N h eNext * Real.sqrt (discreteDirichletEnergy1D N h eNext)) at h1
    have hinv : Real.sqrt (discreteDirichletEnergy1D N h eNext) ≤
        (2 / h) * periodicMagL2Norm N h eNext := by
      refine Real.sqrt_le_iff.mpr
        ⟨mul_nonneg (div_nonneg (by norm_num) hh.le) (periodicMagL2Norm_nonneg _ _ _), ?_⟩
      rw [mul_pow, periodicMagL2Norm_def, Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le eNext)]
      exact (discreteDirichletEnergy1D_le_inv_sq_l2 N hh eNext).trans_eq (by ring)
    have hL2_sq : periodicMagL2Norm N h eNext ^ 2 = periodicMagL2Sq N h eNext :=
      Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le eNext)
    calc _ ≤ B_grad * (periodicMagL2Norm N h eNext * ((2 / h) * periodicMagL2Norm N h eNext)) :=
          h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv
            (periodicMagL2Norm_nonneg _ _ _)) hBgrad)
      _ = (2 * B_grad / h) * periodicMagL2Sq N h eNext := by rw [← hL2_sq]; ring
  have hdt_h : (dt / 2) * (2 * B_grad / h) ≤ 1 / 4 := by
    have h1 : (dt / 2) * (2 * B_grad / h) = B_grad * (dt / h ^ 2) * h := by
      field_simp [hh.ne']
    have h2 : dt / h ^ 2 ≤ c_cfl := (div_le_iff₀ (pow_pos hh 2)).mpr hcfl
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hBgrad) hh.le]
  have hrhs_in : |h * ∑ i : ZMod N, ⟪eNext i, eCurr i - (dt / 2) • A0 i - dt • τDiv i⟫_ℝ| ≤
      periodicMagL2Norm N h eNext * (periodicMagL2Norm N h eCurr +
        (dt / 2) * ((2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr) +
          B_lap * periodicMagL2Norm N h eCurr) +
        dt * periodicMagL2Norm N h τDiv) := by
    have hcs := abs_sum_inner_le_l2 N hh.le eNext (eCurr - (dt / 2) • A0 - dt • τDiv)
    have hA0 : periodicMagL2Norm N h A0 ≤
        (2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr) +
          B_lap * periodicMagL2Norm N h eCurr := by
      change periodicMagL2Norm N h (fun i ↦ magCross (mCurr i) (periodicMagLap1D N h eCurr i) +
        magCross (eCurr i) (periodicMagLap1D N h mExCurr i)) ≤ _
      exact (periodicMagL2Norm_add_le N hh.le _ _).trans (add_le_add
        (magCross_periodicMagLap1D_l2Norm_le hh hBnum mCurr eCurr hmC)
        (magCross_bound_l2Norm_le hh.le hBlap eCurr _ hlExC))
    have htri : periodicMagL2Norm N h (eCurr - (dt / 2) • A0 - dt • τDiv) ≤
        periodicMagL2Norm N h eCurr + (dt / 2) * periodicMagL2Norm N h A0 +
          dt * periodicMagL2Norm N h τDiv := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have h1 := periodicMagL2Norm_add_le N hh.le (eCurr + -((dt / 2) • A0)) (-(dt • τDiv))
      have h2 := periodicMagL2Norm_add_le N hh.le eCurr (-((dt / 2) • A0))
      have hn1 :
          periodicMagL2Norm N h (-((dt / 2) • A0)) = (dt / 2) * periodicMagL2Norm N h A0 := by
        rw [show -((dt / 2) • A0) = (-(dt / 2)) • A0 by ext i c; simp,
          periodicMagL2Norm_smul, abs_neg, abs_of_pos (half_pos hdt)]
      have hn2 : periodicMagL2Norm N h (-(dt • τDiv)) = dt * periodicMagL2Norm N h τDiv := by
        rw [show -(dt • τDiv) = (-dt) • τDiv by ext i c; simp,
          periodicMagL2Norm_smul, abs_neg, abs_of_pos hdt]
      linarith
    exact hcs.trans (mul_le_mul_of_nonneg_left (htri.trans (by
      linarith [mul_le_mul_of_nonneg_left hA0 (half_pos hdt).le])) (periodicMagL2Norm_nonneg _ _ _))
  have hid_sum : periodicMagL2Sq N h eNext +
      (dt / 2) * (h * ∑ i : ZMod N, ⟪eNext i, magCross (mNext i) (periodicMagLap1D N h eNext i) +
        magCross (eNext i) (periodicMagLap1D N h mExNext i)⟫_ℝ) =
      h * ∑ i : ZMod N, ⟪eNext i, eCurr i - (dt / 2) • A0 i - dt • τDiv i⟫_ℝ := by
    have hpull : (dt / 2) * (h * ∑ i : ZMod N,
          ⟪eNext i, magCross (mNext i) (periodicMagLap1D N h eNext i) +
            magCross (eNext i) (periodicMagLap1D N h mExNext i)⟫_ℝ) =
        h * ∑ i : ZMod N, (dt / 2) *
          ⟪eNext i, magCross (mNext i) (periodicMagLap1D N h eNext i) +
            magCross (eNext i) (periodicMagLap1D N h mExNext i)⟫_ℝ := by
      rw [← mul_assoc, mul_comm (dt / 2) h, mul_assoc, Finset.mul_sum]
    rw [hnorm_eNext, hpull, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_smul_right, ← inner_add_right, hrel i]
  have hsq_le : (3 / 4) * periodicMagL2Norm N h eNext ^ 2 ≤
      periodicMagL2Norm N h eNext * (periodicMagL2Norm N h eCurr +
        (dt / 2) * ((2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr) +
          B_lap * periodicMagL2Norm N h eCurr) +
        dt * periodicMagL2Norm N h τDiv) := by
    have hL2_sq : periodicMagL2Norm N h eNext ^ 2 = periodicMagL2Sq N h eNext :=
      Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le eNext)
    have hmul := mul_le_mul_of_nonneg_left hlhs_cross (half_pos hdt).le
    have hmul2 := mul_le_mul_of_nonneg_right hdt_h (periodicMagL2Sq_nonneg N hh.le eNext)
    have hm_abs := hmul.trans (hmul2.trans_eq' (by ring))
    rw [← abs_of_nonneg (half_pos hdt).le, ← abs_mul] at hm_abs
    have hm1 := (abs_le.mp hm_abs).1
    have hr2 := (abs_le.mp hrhs_in).2
    rw [hL2_sq]; linarith [hid_sum, hm1, hr2]
  by_cases hz : periodicMagL2Norm N h eNext = 0
  · rw [hz]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (periodicMagL2Norm_nonneg _ _ _)
      (mul_nonneg (half_pos hdt).le (add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
        hBnum) hh.le) (Real.sqrt_nonneg _)) (mul_nonneg hBlap (periodicMagL2Norm_nonneg _ _ _)))))
      (mul_nonneg hdt.le (periodicMagL2Norm_nonneg _ _ _)))
  · have hpos : 0 < periodicMagL2Norm N h eNext :=
      lt_of_le_of_ne (periodicMagL2Norm_nonneg _ _ _) (Ne.symm hz)
    rw [sq, ← mul_assoc, mul_comm (periodicMagL2Norm N h eNext) _] at hsq_le
    linarith [le_of_mul_le_mul_right hsq_le hpos]

private lemma oneStep_pass1_apriori {N : ℕ} [NeZero N]
    {L_dom h dt B_m B_grad B_lap B_glap B_mt c_cfl C_G M_tau α C_L2 C_base : ℝ}
    (hL : 0 < L_dom) (hh : 0 < h) (hh1 : h ≤ 1) (hdt : 0 < dt)
    (hcfl_pos : 0 < c_cfl) (hBm : 0 ≤ B_m) (hBg : 0 ≤ B_grad) (hBl : 0 ≤ B_lap)
    (hBmt : 0 ≤ B_mt) (hCG : 0 ≤ C_G) (hMtau : 0 ≤ M_tau)
    (hα_eq : α = c_cfl ^ 2 + 1)
    (hCL2_eq : C_L2 = 2 * (C_G * α + c_cfl * (B_m + 1) * C_G * α +
      c_cfl * (B_lap / 2) * C_G * α + c_cfl * M_tau * α))
    (hCbase_eq : C_base = 2 * B_lap + B_grad + 2 + 4 * (B_m + 1) ^ 2 * c_cfl +
      2 * (B_m + 1) * B_lap * c_cfl + 4 * ((B_m + 1) * c_cfl) ^ 2 +
      2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2))
    (hN : L_dom ≤ (N : ℝ) * h) (hcfl : dt ≤ c_cfl * h ^ 2)
    {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext)
    (hmExC : ∀ i, ‖mExCurr i‖ ≤ B_m)
    (hgExC : ∀ i, ‖(1 / h) • (mExCurr (i + 1) - mExCurr i)‖ ≤ B_grad)
    (hgExN : ∀ i, ‖(1 / h) • (mExNext (i + 1) - mExNext i)‖ ≤ B_grad)
    (hlExC : ∀ i, ‖periodicMagLap1D N h mExCurr i‖ ≤ B_lap)
    (hlExN : ∀ i, ‖periodicMagLap1D N h mExNext i‖ ≤ B_lap)
    (hglExC : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExCurr (i + 1) - periodicMagLap1D N h mExCurr i)‖ ≤ B_glap)
    (hglExN : ∀ i,
      ‖(1 / h) • (periodicMagLap1D N h mExNext (i + 1) - periodicMagLap1D N h mExNext i)‖ ≤ B_glap)
    (hmt : ∀ i, ‖mExNext i - mExCurr i‖ ≤ B_mt * dt)
    (hH0 : periodicMagH1Sq N h (mCurr - mExCurr) ≤ (C_G * (dt ^ 2 + h ^ 2)) ^ 2)
    (htau : periodicMagH1Sq N h (fun i ↦
      (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i) ≤ (M_tau * (dt ^ 2 + h ^ 2)) ^ 2)
    (hs1 : (1 / L_dom + 1) * (C_G * α) ^ 2 * h ^ 4 ≤ 1 / 4)
    (hs2 : (C_G * α) ^ 2 * h ≤ 1)
    (hs3 : (B_m + 1 / 2) * c_cfl * h ^ 2 * (B_lap + 2) ≤ 1)
    (hs4 : B_grad * c_cfl * h ≤ 1 / 4)
    (hs5 : c_cfl ^ 2 * (C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3 ≤ (1 / 8) ^ 2)
    (hs6 : c_cfl ^ 2 * (1 / L_dom + 1) * (C_G * α) ^ 2 * h ^ 4 ≤ (1 / 8) ^ 2)
    (hs7 : dt * (C_base + B_mt * c_cfl) ≤ 1 / 4)
    (hs8 : (12 * (C_G * α) ^ 2 + 8 * c_cfl * (M_tau * α) ^ 2 * h ^ 2) * h ≤ 4) :
    (∀ i, ‖mCurr i‖ ≤ B_m + 1) ∧ (∀ i, ‖mNext i‖ ≤ B_m + 1) ∧
      (∀ i, ‖mNext i - mCurr i‖ ≤ (B_m + 1) * (B_lap + 2) * dt) := by
  let B_num := B_m + 1
  let eCurr := mCurr - mExCurr; let eNext := mNext - mExNext
  let τDiv : ZMod N → MagVec := fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i
  have hα : 0 < α := by rw [hα_eq]; positivity
  have hCL2_nn : 0 ≤ C_L2 := by rw [hCL2_eq]; positivity
  have hdth : dt ^ 2 + h ^ 2 ≤ α * h ^ 2 := by
    have hdt2 : dt ^ 2 ≤ (c_cfl * h ^ 2) ^ 2 := pow_le_pow_left₀ hdt.le hcfl 2
    have hh2_1 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh2_1 (sq_nonneg c_cfl)) (sq_nonneg h)
    calc dt ^ 2 + h ^ 2 ≤ c_cfl ^ 2 * h ^ 2 * h ^ 2 + h ^ 2 := by
          linarith [hdt2, show (c_cfl * h ^ 2) ^ 2 = c_cfl ^ 2 * h ^ 2 * h ^ 2 by ring]
      _ ≤ c_cfl ^ 2 * 1 * h ^ 2 + h ^ 2 := by linarith
      _ = α * h ^ 2 := by rw [hα_eq]; ring
  have hH0_h4 : periodicMagH1Sq N h eCurr ≤ (C_G * α) ^ 2 * h ^ 4 :=
    hH0.trans ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdth hCG) 2).trans_eq
      (by ring))
  have htau_h4 : periodicMagH1Sq N h τDiv ≤ (M_tau * α) ^ 2 * h ^ 4 :=
    htau.trans ((pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hdth hMtau) 2).trans_eq (by ring))
  have heC_inf : ∀ i, ‖eCurr i‖ ≤ 1 / 2 := fun i ↦ by
    have hsq := (linf_sq_le_h1 hh hL hN eCurr i).trans
      (mul_le_mul_of_nonneg_left hH0_h4 (by positivity : 0 ≤ 1 / L_dom + 1))
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hsq.trans (by linarith only [hs1]))
  have hmC_half : ∀ i, ‖mCurr i‖ ≤ B_m + 1 / 2 := fun i ↦ by
    rw [show mCurr i = eCurr i + mExCurr i by simp [eCurr]]
    exact (norm_add_le _ _).trans ((add_le_add (heC_inf i) (hmExC i)).trans_eq (add_comm _ _))
  have hmC : ∀ i, ‖mCurr i‖ ≤ B_num := fun i ↦ (hmC_half i).trans (by linarith)
  have hlap_eC : ∀ i, ‖periodicMagLap1D N h eCurr i‖ ≤ 2 := fun i ↦ by
    have hterm : h * ‖periodicMagLap1D N h eCurr i‖ ^ 2 ≤
        periodicMagL2Sq N h (periodicMagLap1D N h eCurr) := by
      rw [periodicMagL2Sq_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖periodicMagLap1D N h eCurr j‖)
          (Finset.mem_univ i)) hh.le
    have hH_ge : discreteDirichletEnergy1D N h eCurr ≤ periodicMagH1Sq N h eCurr := by
      rw [periodicMagH1Sq_def]; linarith [periodicMagL2Sq_nonneg N hh.le eCurr]
    have hle := hterm.trans ((periodicMagL2Sq_grad_le_inv_sq N hh eCurr).trans
      (mul_le_mul_of_nonneg_left hH_ge (by positivity : 0 ≤ 4 / h ^ 2)))
    have h1 := hle.trans (mul_le_mul_of_nonneg_left hH0_h4 (by positivity : 0 ≤ 4 / h ^ 2))
    have hdiv : ‖periodicMagLap1D N h eCurr i‖ ^ 2 ≤ 4 * ((C_G * α) ^ 2 * h) :=
      ((le_div_iff₀' hh).mpr h1).trans_eq (by field_simp [hh.ne'])
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hdiv.trans (by linarith only [hs2]))
  have hlap_mC : ∀ i, ‖periodicMagLap1D N h mCurr i‖ ≤ B_lap + 2 := fun i ↦ by
    rw [show mCurr = eCurr + mExCurr by ext j c; simp [eCurr], periodicMagLap1D_add]
    exact (norm_add_le _ _).trans ((add_le_add (hlap_eC i) (hlExC i)).trans_eq (add_comm _ _))
  have hmN : ∀ i, ‖mNext i‖ ≤ B_num := fun i ↦ by
    have hcr := (isTrapezoidalCNStep1D_iff_cramerSolve N h dt mCurr mNext).mp hstep i
    have hn := norm_toLp_cramerSolve_le
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 0) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 1) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 2) i)
      (WithLp.ofLp (mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i)))
    have heq := congrArg (WithLp.toLp 2) hcr
    rw [WithLp.toLp_ofLp] at heq; rw [← heq, WithLp.toLp_ofLp] at hn
    have hcr_norm : ‖mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i)‖ ≤
        (B_m + 1 / 2) + (B_m + 1 / 2) * (dt / 2) * (B_lap + 2) := by
      refine (norm_sub_le _ _).trans (add_le_add (hmC_half i) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hdt)]
      have h1 := (norm_magCross_le (mCurr i) (periodicMagLap1D N h mCurr i)).trans
        (mul_le_mul (hmC_half i) (hlap_mC i) (norm_nonneg _) (by positivity))
      exact (mul_le_mul_of_nonneg_left h1 (half_pos hdt).le).trans_eq (by ring)
    have hdt_b : (B_m + 1 / 2) * (dt / 2) * (B_lap + 2) ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcfl (by positivity : 0 ≤ B_lap + 2))
        (by positivity : 0 ≤ (B_m + 1 / 2) / 2)
      linarith only [h1, hs3, show (B_m + 1 / 2) * (dt / 2) * (B_lap + 2) =
        (B_m + 1 / 2) / 2 * (dt * (B_lap + 2)) by ring,
        show (B_m + 1 / 2) / 2 * (c_cfl * h ^ 2 * (B_lap + 2)) =
          ((B_m + 1 / 2) * c_cfl * h ^ 2 * (B_lap + 2)) / 2 by ring]
    linarith only [hn.trans hcr_norm, hdt_b]
  have heN_l2 : periodicMagL2Norm N h eNext ≤ C_L2 * h ^ 2 := by
    have hp1 := oneStep_l2_pass1 hh hdt (by positivity) hBg hBl hcfl_pos.le hstep hmC hgExN hlExC
      hcfl hs4
    have hsq_ca : (C_G * α * h ^ 2) ^ 2 = (C_G * α) ^ 2 * h ^ 4 := by ring
    have hsq_mt : (M_tau * α * h ^ 2) ^ 2 = (M_tau * α) ^ 2 * h ^ 4 := by ring
    have hL2_C : periodicMagL2Norm N h eCurr ≤ C_G * α * h ^ 2 := by
      rw [periodicMagL2Norm_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [hsq_ca]; exact (periodicMagL2Sq_le_periodicMagH1Sq N hh.le eCurr).trans hH0_h4
    have hG_C : Real.sqrt (discreteDirichletEnergy1D N h eCurr) ≤ C_G * α * h ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [hsq_ca]; rw [periodicMagH1Sq_def] at hH0_h4
      linarith [periodicMagL2Sq_nonneg N hh.le eCurr]
    have htau_L2 : periodicMagL2Norm N h τDiv ≤ M_tau * α * h ^ 2 := by
      rw [periodicMagL2Norm_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [hsq_mt]; exact (periodicMagL2Sq_le_periodicMagH1Sq N hh.le τDiv).trans htau_h4
    have hdt_h : dt / h ≤ c_cfl * h :=
      (div_le_div_of_nonneg_right hcfl hh.le).trans_eq (by field_simp [hh.ne'])
    have hh2_1 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    have ht1 : (dt / 2) * ((2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr)) ≤
        c_cfl * B_num * C_G * α * h ^ 2 := by
      have h2 : (dt / 2) * ((2 * B_num / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr)) =
          B_num * (dt / h) * Real.sqrt (discreteDirichletEnergy1D N h eCurr) := by
        field_simp [hh.ne']
      rw [h2]; refine (mul_le_mul (mul_le_mul_of_nonneg_left hdt_h (by positivity)) hG_C
        (Real.sqrt_nonneg _) (by positivity)).trans ?_
      exact (mul_le_of_le_one_right (by positivity) hh1).trans_eq' (by ring)
    have ht2 : (dt / 2) * (B_lap * periodicMagL2Norm N h eCurr) ≤
        c_cfl * (B_lap / 2) * C_G * α * h ^ 2 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcfl (by norm_num : (0 : ℝ) ≤ 1 / 2)) hBl)
        hL2_C (periodicMagL2Norm_nonneg _ _ _) (by positivity)
      exact (h1.trans_eq' (by ring)).trans
        ((mul_le_of_le_one_right (by positivity) hh2_1).trans_eq' (by ring))
    have ht3 : dt * periodicMagL2Norm N h τDiv ≤ c_cfl * M_tau * α * h ^ 2 := by
      have h1 := mul_le_mul hcfl htau_L2 (periodicMagL2Norm_nonneg _ _ _) (by positivity)
      exact h1.trans ((mul_le_of_le_one_right (by positivity) hh2_1).trans_eq' (by ring))
    have hsum : 2 * (C_G * α * h ^ 2 + (c_cfl * B_num * C_G * α * h ^ 2 +
        c_cfl * (B_lap / 2) * C_G * α * h ^ 2) + c_cfl * M_tau * α * h ^ 2) = C_L2 * h ^ 2 := by
      rw [hCL2_eq]; dsimp only [B_num]; ring
    linarith only [hp1, hL2_C, ht1, ht2, ht3, hsum]
  have heN_inf : ∀ i, ‖eNext i‖ ^ 2 ≤ (C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3 := fun i ↦ by
    have hL2_sq : periodicMagL2Sq N h eNext ≤ C_L2 ^ 2 * h ^ 4 := by
      rw [← Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le eNext), ← periodicMagL2Norm_def]
      exact (pow_le_pow_left₀ (periodicMagL2Norm_nonneg _ _ _) heN_l2 2).trans_eq (by ring)
    have hG_sq : discreteDirichletEnergy1D N h eNext ≤ 4 * C_L2 ^ 2 * h ^ 2 := by
      refine (discreteDirichletEnergy1D_le_inv_sq_l2 N hh eNext).trans
        ((mul_le_mul_of_nonneg_left hL2_sq (by positivity : 0 ≤ 4 / h ^ 2)).trans_eq
          (by field_simp [hh.ne']))
    have hprod_sqrt : Real.sqrt (periodicMagL2Sq N h eNext * discreteDirichletEnergy1D N h eNext) ≤
        2 * C_L2 ^ 2 * h ^ 3 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      exact (mul_le_mul hL2_sq hG_sq (discreteDirichletEnergy1D_nonneg N hh.le _)
        (by positivity)).trans_eq (by ring)
    have hsob := (linf_sq_le_of_sobolev hh hL hN eNext i).trans
      (add_le_add (mul_le_mul_of_nonneg_left hL2_sq (one_div_nonneg.mpr hL.le))
        (mul_le_mul_of_nonneg_left hprod_sqrt (by norm_num : (0 : ℝ) ≤ 2)))
    have h4 : (1 / L_dom) * (C_L2 ^ 2 * h ^ 4) + 2 * (2 * C_L2 ^ 2 * h ^ 3) ≤
        (C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ (C_L2 ^ 2 / L_dom) * h ^ 3)
      linarith only [hm, show (1 / L_dom) * (C_L2 ^ 2 * h ^ 4) =
        ((C_L2 ^ 2 / L_dom) * h ^ 3) * h by ring]
    exact hsob.trans h4
  let δ := Real.sqrt ((C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3) +
    Real.sqrt ((1 / L_dom + 1) * (C_G * α) ^ 2 * h ^ 4) + B_mt * dt
  have hdiff_δ : ∀ i, ‖mNext i - mCurr i‖ ≤ δ := fun i ↦ by
    have heq : mNext i - mCurr i = eNext i - eCurr i + (mExNext i - mExCurr i) := by
      simp [eNext, eCurr]; abel
    have h1 : ‖eNext i‖ ≤ Real.sqrt ((C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3) :=
      Real.le_sqrt_of_sq_le (heN_inf i)
    have h2 : ‖eCurr i‖ ≤ Real.sqrt ((1 / L_dom + 1) * (C_G * α) ^ 2 * h ^ 4) :=
      Real.le_sqrt_of_sq_le (((linf_sq_le_h1 hh hL hN eCurr i).trans
        (mul_le_mul_of_nonneg_left hH0_h4 (by positivity : 0 ≤ 1 / L_dom + 1))).trans_eq
        (by ring))
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) (hmt i))
  have hdt_δ : dt * δ / h ^ 2 ≤ 1 / 4 + B_mt * c_cfl * dt := by
    have hdth2 : dt / h ^ 2 ≤ c_cfl := (div_le_iff₀ (pow_pos hh 2)).mpr hcfl
    have ha : (dt / h ^ 2) * Real.sqrt ((C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3) ≤ 1 / 8 := by
      refine (mul_le_mul_of_nonneg_right hdth2 (Real.sqrt_nonneg _)).trans
        ((sq_le_sq₀ (by positivity) (by norm_num)).mp ?_)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [hs5, show c_cfl ^ 2 * ((C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3) =
        c_cfl ^ 2 * (C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2) * h ^ 3 by ring]
    have hb : (dt / h ^ 2) * Real.sqrt ((1 / L_dom + 1) * (C_G * α) ^ 2 * h ^ 4) ≤ 1 / 8 := by
      refine (mul_le_mul_of_nonneg_right hdth2 (Real.sqrt_nonneg _)).trans
        ((sq_le_sq₀ (by positivity) (by norm_num)).mp ?_)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith only [hs6, show c_cfl ^ 2 * ((1 / L_dom + 1) * (C_G * α) ^ 2 * h ^ 4) =
        c_cfl ^ 2 * (1 / L_dom + 1) * (C_G * α) ^ 2 * h ^ 4 by ring]
    have hc : (dt / h ^ 2) * (B_mt * dt) ≤ B_mt * c_cfl * dt := by
      rw [show (dt / h ^ 2) * (B_mt * dt) = B_mt * (dt / h ^ 2) * dt by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdth2 hBmt) hdt.le
    rw [show dt * δ / h ^ 2 = (dt / h ^ 2) * δ by ring]; dsimp only [δ]; linarith only [ha, hb, hc]
  have hH1_p1 := oneStep_h1_diff_bound hh hh1 hdt (by positivity : 0 ≤ δ) hcfl_pos.le
    hstep hmC hmN hgExC hgExN hlExC hlExN hglExC hglExN hdiff_δ hcfl
  have hG_le : discreteDirichletEnergy1D N h eNext + discreteDirichletEnergy1D N h eCurr ≤
      periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr := by
    rw [periodicMagH1Sq_def, periodicMagH1Sq_def]
    linarith [periodicMagL2Sq_nonneg N hh.le eNext, periodicMagL2Sq_nonneg N hh.le eCurr]
  have hH1_N_le : periodicMagH1Sq N h eNext ≤ 3 * periodicMagH1Sq N h eCurr +
      2 * dt * periodicMagH1Sq N h τDiv := by
    have hH_nn : 0 ≤ periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr :=
      add_nonneg (periodicMagH1Sq_nonneg N hh.le eNext) (periodicMagH1Sq_nonneg N hh.le eCurr)
    have hmul := mul_le_mul_of_nonneg_right hdt_δ (add_nonneg
      (discreteDirichletEnergy1D_nonneg N hh.le eNext)
      (discreteDirichletEnergy1D_nonneg N hh.le eCurr))
    have hmul2 := mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ 1 / 4 + B_mt * c_cfl * dt)
    have hG_m := mul_le_mul_of_nonneg_right hs7 hH_nn
    dsimp only at hH1_p1
    rw [show 2 * B_lap + B_grad + 2 + 4 * B_num ^ 2 * c_cfl + 2 * B_num * B_lap * c_cfl +
        4 * (B_num * c_cfl) ^ 2 + 2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) = C_base by
      dsimp only [B_num]; rw [hCbase_eq]] at hH1_p1
    have hdt_c : (dt * C_base + (1 / 4 + B_mt * c_cfl * dt)) *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) ≤
        (1 / 2) * (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) := by
      linarith only [hG_m, show (dt * C_base + (1 / 4 + B_mt * c_cfl * dt)) *
        (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) =
        (dt * (C_base + B_mt * c_cfl) + 1 / 4) *
          (periodicMagH1Sq N h eNext + periodicMagH1Sq N h eCurr) by ring]
    linarith only [hH1_p1, hmul, hmul2, hdt_c]
  have hlap_eN : ∀ i, ‖periodicMagLap1D N h eNext i‖ ≤ 2 := fun i ↦ by
    have hterm : h * ‖periodicMagLap1D N h eNext i‖ ^ 2 ≤
        periodicMagL2Sq N h (periodicMagLap1D N h eNext) := by
      rw [periodicMagL2Sq_def]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖periodicMagLap1D N h eNext j‖)
          (Finset.mem_univ i)) hh.le
    have hH_ge : discreteDirichletEnergy1D N h eNext ≤ periodicMagH1Sq N h eNext := by
      rw [periodicMagH1Sq_def]; linarith [periodicMagL2Sq_nonneg N hh.le eNext]
    have hle := hterm.trans ((periodicMagL2Sq_grad_le_inv_sq N hh eNext).trans
      (mul_le_mul_of_nonneg_left hH_ge (by positivity : 0 ≤ 4 / h ^ 2)))
    have hdt2_le : 2 * dt ≤ 2 * (c_cfl * h ^ 2) := mul_le_mul_of_nonneg_left hcfl (by norm_num)
    have hH1_b : periodicMagH1Sq N h eNext ≤
        (3 * (C_G * α) ^ 2 + 2 * c_cfl * (M_tau * α) ^ 2 * h ^ 2) * h ^ 4 := by
      have h1 := mul_le_mul hdt2_le htau_h4 (periodicMagH1Sq_nonneg N hh.le _) (by positivity)
      linarith only [hH1_N_le, hH0_h4, h1, show (2 * (c_cfl * h ^ 2)) * ((M_tau * α) ^ 2 * h ^ 4) =
        (2 * c_cfl * (M_tau * α) ^ 2 * h ^ 2) * h ^ 4 by ring]
    have hdiv : ‖periodicMagLap1D N h eNext i‖ ^ 2 ≤
        (12 * (C_G * α) ^ 2 + 8 * c_cfl * (M_tau * α) ^ 2 * h ^ 2) * h := by
      have h1 := hle.trans (mul_le_mul_of_nonneg_left hH1_b (by positivity : 0 ≤ 4 / h ^ 2))
      exact ((le_div_iff₀' hh).mpr h1).trans_eq (by field_simp [hh.ne']; ring)
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hdiv.trans (hs8.trans (by norm_num)))
  have hlap_mN : ∀ i, ‖periodicMagLap1D N h mNext i‖ ≤ B_lap + 2 := fun i ↦ by
    rw [show mNext = eNext + mExNext by ext j c; simp [eNext], periodicMagLap1D_add]
    exact (norm_add_le _ _).trans ((add_le_add (hlap_eN i) (hlExN i)).trans_eq (add_comm _ _))
  have hstep_diff : ∀ i, ‖mNext i - mCurr i‖ ≤ B_num * (B_lap + 2) * dt := fun i ↦ by
    have heq : mNext i - mCurr i = -(dt / 2) • (magCross (mNext i) (periodicMagLap1D N h mNext i) +
        magCross (mCurr i) (periodicMagLap1D N h mCurr i)) := by
      have hc := hstep i; ext c; have h1 := congrArg (fun v : MagVec ↦ v c) hc
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢; linarith
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hdt)]
    have hn1 := (norm_magCross_le (mNext i) (periodicMagLap1D N h mNext i)).trans
      (mul_le_mul (hmN i) (hlap_mN i) (norm_nonneg _) (by positivity))
    have hn0 := (norm_magCross_le (mCurr i) (periodicMagLap1D N h mCurr i)).trans
      (mul_le_mul (hmC i) (hlap_mC i) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hn1 hn0))
      (half_pos hdt).le).trans_eq (by ring)
  exact ⟨hmC, hmN, hstep_diff⟩

/-- Uniform `O(dt^2 + h^2)` discrete-`H^1_h` and discrete-`L^2_h` convergence of the 1D periodic
trapezoidal Crank–Nicolson scheme under parabolic time-step restriction `dt ≤ c_cfl * h ^ 2`
for smooth exact solutions. -/
theorem trapezoidalCN_convergence_h1_l2_of_cfl
    {L_dom T c_cfl B_m B_grad B_lap B_glap B_mt M_0 M_tau : ℝ}
    (hL : 0 < L_dom) (hT : 0 ≤ T) (hcfl_pos : 0 < c_cfl)
    (hBm : 0 ≤ B_m) (hBg : 0 ≤ B_grad) (hBl : 0 ≤ B_lap)
    (hBmt : 0 ≤ B_mt) (hM0 : 0 ≤ M_0) (hMtau : 0 ≤ M_tau) :
    ∃ h_0 > 0, ∃ C_conv ≥ 0,
      ∀ (N : ℕ) [NeZero N] (h dt : ℝ) (n : ℕ) (m mEx : ℕ → ZMod N → MagVec),
        0 < h → h ≤ h_0 → 0 < dt → dt ≤ c_cfl * h ^ 2 →
        L_dom ≤ (N : ℝ) * h → (n : ℝ) * dt ≤ T →
        (∀ k < n, IsTrapezoidalCNStep1D N h dt (m k) (m (k + 1))) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖mEx k i‖ ≤ B_m) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (mEx k (i + 1) - mEx k i)‖ ≤ B_grad) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖periodicMagLap1D N h (mEx k) i‖ ≤ B_lap) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (periodicMagLap1D N h (mEx k) (i + 1) -
          periodicMagLap1D N h (mEx k) i)‖ ≤ B_glap) →
        (∀ k < n, ∀ i : ZMod N, ‖mEx (k + 1) i - mEx k i‖ ≤ B_mt * dt) →
        periodicMagH1Sq N h (m 0 - mEx 0) ≤ (M_0 * (dt ^ 2 + h ^ 2)) ^ 2 →
        (∀ k < n, periodicMagH1Sq N h (fun i ↦
          (1 / dt) • trapezoidalCNResidual1D N h dt (mEx k) (mEx (k + 1)) i) ≤
            (M_tau * (dt ^ 2 + h ^ 2)) ^ 2) →
        Real.sqrt (periodicMagH1Sq N h (m n - mEx n)) ≤ C_conv * (dt ^ 2 + h ^ 2) ∧
          periodicMagL2Norm N h (m n - mEx n) ≤ C_conv * (dt ^ 2 + h ^ 2) := by
  obtain ⟨C_base, hCbase_eq⟩ : ∃ x : ℝ, x = 2 * B_lap + B_grad + 2 + 4 * (B_m + 1) ^ 2 * c_cfl +
      2 * (B_m + 1) * B_lap * c_cfl + 4 * ((B_m + 1) * c_cfl) ^ 2 +
      2 * Real.sqrt (2 * B_lap ^ 2 + 2 * B_glap ^ 2) := ⟨_, rfl⟩
  obtain ⟨K_h1, hKh1_eq⟩ : ∃ x : ℝ, x = C_base + (B_m + 1) * (B_lap + 2) * c_cfl := ⟨_, rfl⟩
  obtain ⟨C_G, hCG_eq⟩ : ∃ x : ℝ,
      x = Real.exp (2 * K_h1 * T) * (M_0 + Real.sqrt (2 * T) * M_tau) := ⟨_, rfl⟩
  obtain ⟨α, hα_eq⟩ : ∃ x : ℝ, x = c_cfl ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨C_L2, hCL2_eq⟩ : ∃ x : ℝ, x = 2 * (C_G * α + c_cfl * (B_m + 1) * C_G * α +
      c_cfl * (B_lap / 2) * C_G * α + c_cfl * M_tau * α) := ⟨_, rfl⟩
  have hCbase_nn : 0 ≤ C_base := by rw [hCbase_eq]; positivity
  have hKh1_nn : 0 ≤ K_h1 := by rw [hKh1_eq]; positivity
  have hCG_nn : 0 ≤ C_G := by rw [hCG_eq]; positivity
  have hα_nn : 0 ≤ α := by rw [hα_eq]; positivity
  have hCL2_nn : 0 ≤ C_L2 := by rw [hCL2_eq]; positivity
  let T1 := (1 / L_dom + 1) * (C_G * α) ^ 2; let T2 := (C_G * α) ^ 2
  let T3 := (B_m + 1 / 2) * c_cfl * (B_lap + 2); let T4 := B_grad * c_cfl
  let T5 := c_cfl ^ 2 * (C_L2 ^ 2 / L_dom + 4 * C_L2 ^ 2)
  let T6 := c_cfl ^ 2 * (1 / L_dom + 1) * (C_G * α) ^ 2
  let T7 := c_cfl * (C_base + B_mt * c_cfl); let T9 := c_cfl * K_h1
  let T8 := 12 * (C_G * α) ^ 2 + 8 * c_cfl * (M_tau * α) ^ 2
  let D := max 1 (max (max T1 T2) (max (max T3 T4) (max (max T5 T6) (max T7 (max T8 T9)))))
  let h_0 := min 1 (1 / (64 * D)); have hD_pos : 1 ≤ D := le_max_left _ _
  refine ⟨h_0, lt_min one_pos (div_pos one_pos (by linarith only [hD_pos])), C_G, hCG_nn, ?_⟩
  intro N hN h dt n m mEx hh hh0 hdt hcfl hN_len hT hscheme hmEx hgEx hlEx hglEx hmt h0 htau
  have hh1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have h64 : h ≤ 1 / (64 * D) := hh0.trans (min_le_right _ _)
  have hDh : D * h ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_left h64 (by linarith only [hD_pos])).trans_eq
      (by field_simp [(by linarith only [hD_pos] : D ≠ 0)])
  have hDh_term : ∀ X : ℝ, 0 ≤ X → X ≤ D → X * h ≤ 1 / 64 := fun X _ hXD ↦
    (mul_le_mul_of_nonneg_right hXD hh.le).trans hDh
  have hh_sq : h ^ 2 ≤ h := by rw [sq]; exact mul_le_of_le_one_left hh.le hh1
  have hh_cub : h ^ 3 ≤ h :=
    (show h ^ 3 = h ^ 2 * h by ring).symm ▸ (mul_le_of_le_one_left hh.le (pow_le_one₀ hh.le hh1))
  have hh_q : h ^ 4 ≤ h :=
    (show h ^ 4 = h ^ 2 * h ^ 2 by ring).symm ▸
      (mul_le_of_le_one_left (sq_nonneg h) (pow_le_one₀ hh.le hh1)).trans hh_sq
  have hdt_h : dt ≤ c_cfl * h := hcfl.trans (mul_le_mul_of_nonneg_left hh_sq hcfl_pos.le)
  have hT12 : max T1 T2 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hT34 : max T3 T4 ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT56 : max T5 T6 ≤ D := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hT79 : max T7 (max T8 T9) ≤ D := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hs1 : T1 * h ^ 4 ≤ 1 / 4 := ((mul_le_mul_of_nonneg_left hh_q (by positivity)).trans
    (hDh_term _ (by positivity) ((le_max_left _ _).trans hT12))).trans (by norm_num)
  have hs2 : T2 * h ≤ 1 :=
    (hDh_term _ (by positivity) ((le_max_right _ _).trans hT12)).trans (by norm_num)
  have hs3 : (B_m + 1 / 2) * c_cfl * h ^ 2 * (B_lap + 2) ≤ 1 :=
    (((mul_le_mul_of_nonneg_left hh_sq (by positivity : 0 ≤ T3)).trans
      (hDh_term _ (by positivity) ((le_max_left _ _).trans hT34))).trans
      (by norm_num)).trans_eq' (by dsimp only [T3]; ring)
  have hs4 : T4 * h ≤ 1 / 4 :=
    (hDh_term _ (by positivity) ((le_max_right _ _).trans hT34)).trans (by norm_num)
  have hs5 : T5 * h ^ 3 ≤ (1 / 8) ^ 2 := ((mul_le_mul_of_nonneg_left hh_cub (by positivity)).trans
    (hDh_term _ (by positivity) ((le_max_left _ _).trans hT56))).trans (by norm_num)
  have hs6 : T6 * h ^ 4 ≤ (1 / 8) ^ 2 := ((mul_le_mul_of_nonneg_left hh_q (by positivity)).trans
    (hDh_term _ (by positivity) ((le_max_right _ _).trans hT56))).trans (by norm_num)
  have hs7 : dt * (C_base + B_mt * c_cfl) ≤ 1 / 4 :=
    ((mul_le_mul_of_nonneg_right hdt_h (by positivity : 0 ≤ C_base + B_mt * c_cfl)).trans_eq
      (by dsimp only [T7]; ring)).trans
      ((hDh_term _ (by positivity) ((le_max_left _ _).trans hT79)).trans (by norm_num))
  have hs8 : (12 * (C_G * α) ^ 2 + 8 * c_cfl * (M_tau * α) ^ 2 * h ^ 2) * h ≤ 4 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hh.le hh1)
      (by positivity : 0 ≤ 8 * c_cfl * (M_tau * α) ^ 2)
    have h2 : (12 * (C_G * α) ^ 2 + 8 * c_cfl * (M_tau * α) ^ 2 * h ^ 2) * h ≤ T8 * h :=
      mul_le_mul_of_nonneg_right (by dsimp only [T8]; linarith only [hm]) hh.le
    exact (h2.trans (hDh_term _ (by positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hT79)))).trans (by norm_num)
  have hdt_small : dt * K_h1 ≤ 1 / 2 :=
    ((mul_le_mul_of_nonneg_right hdt_h hKh1_nn).trans_eq (by dsimp only [T9]; ring)).trans
      ((hDh_term _ (by positivity)
        ((le_max_right _ _).trans ((le_max_right _ _).trans hT79))).trans (by norm_num))
  have hE0_le : periodicMagH1Sq N h (m 0 - mEx 0) ≤ (M_0 * (dt ^ 2 + h ^ 2)) ^ 2 := h0
  have hind : ∀ j ≤ n,
      (∀ k < j, periodicMagH1Sq N h (m (k + 1) - mEx (k + 1)) ≤
        (1 + 4 * K_h1 * dt) * periodicMagH1Sq N h (m k - mEx k) +
          2 * dt * (M_tau * (dt ^ 2 + h ^ 2)) ^ 2) ∧
      periodicMagH1Sq N h (m j - mEx j) ≤ (C_G * (dt ^ 2 + h ^ 2)) ^ 2 := by
    intro j; induction j with
    | zero =>
      intro _
      refine ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), ?_⟩
      have hM0_le : M_0 ≤ C_G := by
        rw [hCG_eq]
        exact le_trans (by linarith only [show 0 ≤ Real.sqrt (2 * T) * M_tau by positivity])
          (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity)))
      exact hE0_le.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hM0_le (by positivity)) 2)
    | succ j ih =>
      intro hj_le
      obtain ⟨ih_rec, ih_b⟩ := ih (Nat.le_of_succ_le hj_le)
      have hj_lt : j < n := hj_le
      obtain ⟨hmC, hmN, hstep_diff⟩ := oneStep_pass1_apriori hL hh hh1 hdt hcfl_pos hBm hBg hBl
        hBmt hCG_nn hMtau hα_eq hCL2_eq hCbase_eq hN_len hcfl (hscheme j hj_lt)
        (hmEx j (Nat.le_of_succ_le hj_le))
        (hgEx j (Nat.le_of_succ_le hj_le)) (hgEx (j + 1) hj_le)
        (hlEx j (Nat.le_of_succ_le hj_le)) (hlEx (j + 1) hj_le)
        (hglEx j (Nat.le_of_succ_le hj_le)) (hglEx (j + 1) hj_le)
        (hmt j hj_lt) ih_b (htau j hj_lt) hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
      have h1s := trapezoidalCN_oneStep_h1_bound_of_cfl hh hh1 hdt hcfl_pos.le (hscheme j hj_lt)
        hmC hmN (hgEx j (Nat.le_of_succ_le hj_le)) (hgEx (j + 1) hj_le)
        (hlEx j (Nat.le_of_succ_le hj_le)) (hlEx (j + 1) hj_le)
        (hglEx j (Nat.le_of_succ_le hj_le)) (hglEx (j + 1) hj_le)
        (by positivity : 0 ≤ (B_m + 1) * (B_lap + 2)) hstep_diff hcfl
        (by rw [← hCbase_eq, ← hKh1_eq]; exact hdt_small)
      have hstep_j : periodicMagH1Sq N h (m (j + 1) - mEx (j + 1)) ≤
          (1 + 4 * K_h1 * dt) * periodicMagH1Sq N h (m j - mEx j) +
            2 * dt * (M_tau * (dt ^ 2 + h ^ 2)) ^ 2 := by
        dsimp only at h1s; rw [← hCbase_eq, ← hKh1_eq] at h1s
        linarith only [h1s,
          mul_le_mul_of_nonneg_left (htau j hj_lt) (by positivity : 0 ≤ 2 * dt)]
      have hrec_j1 : ∀ k < j + 1, periodicMagH1Sq N h (m (k + 1) - mEx (k + 1)) ≤
          (1 + 4 * K_h1 * dt) * periodicMagH1Sq N h (m k - mEx k) +
            2 * dt * (M_tau * (dt ^ 2 + h ^ 2)) ^ 2 := fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact ih_rec k hlt
        · exact hstep_j
      have hTj1 : ((j + 1 : ℕ) : ℝ) * dt ≤ T := by
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le
        exact (mul_le_mul_of_nonneg_right hcast hdt.le).trans hT
      have hgr := discrete_gronwall_sq (E := fun k ↦ periodicMagH1Sq N h (m k - mEx k))
        (periodicMagH1Sq_nonneg N hh.le _) (by positivity : 0 ≤ 4 * K_h1)
        (by positivity : 0 ≤ 2 * (M_tau * (dt ^ 2 + h ^ 2)) ^ 2) hdt.le (j + 1) hTj1
        (fun k hk ↦ (hrec_j1 k hk).trans_eq (by ring))
      have hgr_b :
          periodicMagH1Sq N h (m (j + 1) - mEx (j + 1)) ≤ (C_G * (dt ^ 2 + h ^ 2)) ^ 2 := by
        have hsqrt_t : (Real.sqrt (2 * T) * M_tau) ^ 2 = 2 * T * M_tau ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hexp2 : Real.exp (2 * K_h1 * T) ^ 2 = Real.exp (4 * K_h1 * T) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hm01 : M_0 ^ 2 + 2 * T * M_tau ^ 2 ≤ (M_0 + Real.sqrt (2 * T) * M_tau) ^ 2 := by
          rw [add_sq, hsqrt_t]; linarith only [show 0 ≤ 2 * M_0 * (Real.sqrt (2 * T) * M_tau) by
            positivity]
        have hE0T : periodicMagH1Sq N h (m 0 - mEx 0) +
            T * (2 * (M_tau * (dt ^ 2 + h ^ 2)) ^ 2) ≤
            (M_0 + Real.sqrt (2 * T) * M_tau) ^ 2 * (dt ^ 2 + h ^ 2) ^ 2 := by
          have h1 : (M_0 * (dt ^ 2 + h ^ 2)) ^ 2 + T * (2 * (M_tau * (dt ^ 2 + h ^ 2)) ^ 2) =
              (M_0 ^ 2 + 2 * T * M_tau ^ 2) * (dt ^ 2 + h ^ 2) ^ 2 := by ring
          linarith only [hE0_le, h1, mul_le_mul_of_nonneg_right hm01 (sq_nonneg (dt ^ 2 + h ^ 2))]
        exact hgr.trans ((mul_le_mul_of_nonneg_left hE0T (Real.exp_pos _).le).trans_eq (by
          rw [hCG_eq, mul_pow, mul_pow, hexp2]; ring))
      exact ⟨hrec_j1, hgr_b⟩
  have hHn := (hind n le_rfl).2
  have hsqrt : Real.sqrt (periodicMagH1Sq N h (m n - mEx n)) ≤ C_G * (dt ^ 2 + h ^ 2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hHn⟩
  have hl2 : periodicMagL2Norm N h (m n - mEx n) ≤ C_G * (dt ^ 2 + h ^ 2) := by
    rw [periodicMagL2Norm_def]
    exact (Real.sqrt_le_sqrt (periodicMagL2Sq_le_periodicMagH1Sq N hh.le _)).trans hsqrt
  exact ⟨hsqrt, hl2⟩

/-- Uniform `O(dt^2 + h^2)` discrete-`L^2_h` convergence for exact initial data `m 0 = mEx 0` under
parabolic time-step ratio `dt ≤ c_cfl * h ^ 2`. -/
theorem trapezoidalCN_convergence_l2_zero_init_of_cfl
    {L_dom T c_cfl B_m B_grad B_lap B_glap B_mt M_tau : ℝ}
    (hL : 0 < L_dom) (hT : 0 ≤ T) (hcfl_pos : 0 < c_cfl)
    (hBm : 0 ≤ B_m) (hBg : 0 ≤ B_grad) (hBl : 0 ≤ B_lap)
    (hBmt : 0 ≤ B_mt) (hMtau : 0 ≤ M_tau) :
    ∃ h_0 > 0, ∃ C_conv ≥ 0,
      ∀ (N : ℕ) [NeZero N] (h dt : ℝ) (n : ℕ) (m mEx : ℕ → ZMod N → MagVec),
        0 < h → h ≤ h_0 → 0 < dt → dt ≤ c_cfl * h ^ 2 →
        L_dom ≤ (N : ℝ) * h → (n : ℝ) * dt ≤ T →
        m 0 = mEx 0 →
        (∀ k < n, IsTrapezoidalCNStep1D N h dt (m k) (m (k + 1))) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖mEx k i‖ ≤ B_m) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (mEx k (i + 1) - mEx k i)‖ ≤ B_grad) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖periodicMagLap1D N h (mEx k) i‖ ≤ B_lap) →
        (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (periodicMagLap1D N h (mEx k) (i + 1) -
          periodicMagLap1D N h (mEx k) i)‖ ≤ B_glap) →
        (∀ k < n, ∀ i : ZMod N, ‖mEx (k + 1) i - mEx k i‖ ≤ B_mt * dt) →
        (∀ k < n, periodicMagH1Sq N h (fun i ↦
          (1 / dt) • trapezoidalCNResidual1D N h dt (mEx k) (mEx (k + 1)) i) ≤
            (M_tau * (dt ^ 2 + h ^ 2)) ^ 2) →
        periodicMagL2Norm N h (m n - mEx n) ≤ C_conv * (dt ^ 2 + h ^ 2) := by
  obtain ⟨h_0, hh0, C_conv, hC, hconv⟩ := trapezoidalCN_convergence_h1_l2_of_cfl
    hL hT hcfl_pos hBm hBg hBl hBmt (le_refl 0) hMtau
  refine ⟨h_0, hh0, C_conv, hC, fun N _ h dt n m mEx hh hh_le hdt hcfl hN_len hT_le hm0
      hstep hmEx hgEx hlEx hglEx hmt htau ↦ ?_⟩
  have h0_zero : periodicMagH1Sq N h (m 0 - mEx 0) ≤ (0 * (dt ^ 2 + h ^ 2)) ^ 2 := by
    have hz : m 0 - mEx 0 = 0 := sub_eq_zero.mpr hm0
    rw [hz, periodicMagH1Sq_def, periodicMagL2Sq_def, discreteDirichletEnergy1D_def]
    simp
  exact (hconv N h dt n m mEx hh hh_le hdt hcfl hN_len hT_le hstep hmEx hgEx hlEx hglEx hmt
    h0_zero htau).2

/-- Concrete non-vacuity check: for any `L_dom > 0`, `T > 0`, and `c_cfl > 0`, the hypotheses of
`trapezoidalCN_convergence_h1_l2_of_cfl` are jointly satisfied on a refined periodic grid with
`n = 1` non-trivial Crank–Nicolson step by the stationary unit spin state `magVecOf 0 0 1`. -/
theorem trapezoidalCN_convergence_nonvacuity (L_dom T c_cfl : ℝ)
    (hL : 0 < L_dom) (hT : 0 < T) (hcfl_pos : 0 < c_cfl) :
    ∃ h_0 > 0, ∃ C_conv ≥ 0, ∃ (N : ℕ) (_ : NeZero N) (h dt : ℝ) (n : ℕ)
      (m mEx : ℕ → ZMod N → MagVec),
      1 ≤ n ∧ 0 < h ∧ h ≤ h_0 ∧ 0 < dt ∧ dt ≤ c_cfl * h ^ 2 ∧
      L_dom ≤ (N : ℝ) * h ∧ (n : ℝ) * dt ≤ T ∧
      (∀ k < n, IsTrapezoidalCNStep1D N h dt (m k) (m (k + 1))) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖mEx k i‖ ≤ 1) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (mEx k (i + 1) - mEx k i)‖ ≤ 0) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖periodicMagLap1D N h (mEx k) i‖ ≤ 0) ∧
      (∀ k ≤ n, ∀ i : ZMod N, ‖(1 / h) • (periodicMagLap1D N h (mEx k) (i + 1) -
        periodicMagLap1D N h (mEx k) i)‖ ≤ 0) ∧
      (∀ k < n, ∀ i : ZMod N, ‖mEx (k + 1) i - mEx k i‖ ≤ 0 * dt) ∧
      periodicMagH1Sq N h (m 0 - mEx 0) ≤ (0 * (dt ^ 2 + h ^ 2)) ^ 2 ∧
      (∀ k < n, periodicMagH1Sq N h (fun i ↦
        (1 / dt) • trapezoidalCNResidual1D N h dt (mEx k) (mEx (k + 1)) i) ≤
          (0 * (dt ^ 2 + h ^ 2)) ^ 2) ∧
      Real.sqrt (periodicMagH1Sq N h (m n - mEx n)) ≤ C_conv * (dt ^ 2 + h ^ 2) ∧
      periodicMagL2Norm N h (m n - mEx n) ≤ C_conv * (dt ^ 2 + h ^ 2) := by
  obtain ⟨h_0, hh0, C_conv, hC, hconv⟩ := trapezoidalCN_convergence_h1_l2_of_cfl
    hL hT.le hcfl_pos (by norm_num : (0 : ℝ) ≤ 1) (le_refl 0) (le_refl 0)
    (le_refl 0) (le_refl 0) (le_refl 0)
  let h_cap := min h_0 (Real.sqrt (T / c_cfl))
  have hh_cap : 0 < h_cap := lt_min hh0 (Real.sqrt_pos.mpr (div_pos hT hcfl_pos))
  obtain ⟨K, hK⟩ := exists_nat_gt (L_dom / h_cap)
  let N : ℕ := K + 1; have hN : NeZero N := ⟨by omega⟩
  let h : ℝ := L_dom / (N : ℝ); let dt : ℝ := c_cfl * h ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : 0 < h := div_pos hL hN_pos
  have hh_cap_le : h ≤ h_cap := by
    have hK_lt : L_dom / h_cap < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    exact (div_le_iff₀ hN_pos).mpr (((div_lt_iff₀ hh_cap).mp hK_lt).le.trans_eq (mul_comm _ _))
  have hh_le : h ≤ h_0 := hh_cap_le.trans (min_le_left _ _)
  have hh_sq_T : h ^ 2 ≤ T / c_cfl := by
    have h1 := pow_le_pow_left₀ hh_pos.le (hh_cap_le.trans (min_le_right _ _)) 2
    rwa [Real.sq_sqrt (div_pos hT hcfl_pos).le] at h1
  have hdt_pos : 0 < dt := mul_pos hcfl_pos (pow_pos hh_pos 2)
  have h1_dt : ((1 : ℕ) : ℝ) * dt ≤ T := by
    simpa [dt] using (mul_le_mul_of_nonneg_left hh_sq_T hcfl_pos.le).trans_eq
      (mul_div_cancel₀ T hcfl_pos.ne')
  have hNh : L_dom ≤ (N : ℝ) * h := by dsimp only [h]; field_simp [hN_pos.ne']; rfl
  let m : ℕ → ZMod N → MagVec := fun _ _ ↦ magVecOf 0 0 1
  have hl_z : ∀ k i, periodicMagLap1D N h (m k) i = 0 := fun k i ↦
    periodicMagLap1D_const N h (magVecOf 0 0 1) i
  have hnorm : ∀ k i, ‖m k i‖ ≤ 1 := fun k i ↦ by
    have hsq : ‖m k i‖ ^ 2 = 1 := by simp [m, norm_sq_magVecOf]
    nlinarith [norm_nonneg (m k i)]
  have hstep : ∀ k < 1, IsTrapezoidalCNStep1D N h dt (m k) (m (k + 1)) := fun k _ i ↦ by
    rw [hl_z k i, magCross_zero_right]; dsimp only [m]; simp
  have hg : ∀ k ≤ 1, ∀ i : ZMod N, ‖(1 / h) • (m k (i + 1) - m k i)‖ ≤ 0 := fun _ _ _ ↦ by simp [m]
  have hl : ∀ k ≤ 1, ∀ i : ZMod N, ‖periodicMagLap1D N h (m k) i‖ ≤ 0 := fun k _ i ↦ by
    rw [hl_z k i]; simp
  have hgl : ∀ k ≤ 1, ∀ i : ZMod N, ‖(1 / h) • (periodicMagLap1D N h (m k) (i + 1) -
      periodicMagLap1D N h (m k) i)‖ ≤ 0 := fun k _ i ↦ by rw [hl_z k (i + 1), hl_z k i]; simp
  have hmt : ∀ k < 1, ∀ i : ZMod N, ‖m (k + 1) i - m k i‖ ≤ 0 * dt := fun _ _ _ ↦ by simp [m]
  have h0 : periodicMagH1Sq N h (m 0 - m 0) ≤ (0 * (dt ^ 2 + h ^ 2)) ^ 2 := by
    rw [sub_self, periodicMagH1Sq_def, periodicMagL2Sq_def, discreteDirichletEnergy1D_def]; simp
  have htau : ∀ k < 1, periodicMagH1Sq N h (fun i ↦
      (1 / dt) • trapezoidalCNResidual1D N h dt (m k) (m (k + 1)) i) ≤
        (0 * (dt ^ 2 + h ^ 2)) ^ 2 := fun k _ ↦ by
    have hres_z :
        (fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt (m k) (m (k + 1)) i) = 0 := by
      ext i c; rw [trapezoidalCNResidual1D_def, hl_z k i, magCross_zero_right]
      dsimp only [m]; simp
    rw [hres_z, periodicMagH1Sq_def, periodicMagL2Sq_def, discreteDirichletEnergy1D_def]; simp
  have hres := hconv N h dt 1 m m hh_pos hh_le hdt_pos le_rfl hNh h1_dt
    hstep (fun k _ ↦ hnorm k) hg hl hgl hmt h0 htau
  exact ⟨h_0, hh0, C_conv, hC, N, hN, h, dt, 1, m, m, le_rfl, hh_pos, hh_le, hdt_pos, le_rfl,
    hNh, h1_dt, hstep, fun k _ ↦ hnorm k, hg, hl, hgl, hmt, h0, htau, hres.1, hres.2⟩

end Papers.arxiv_2603_17477
