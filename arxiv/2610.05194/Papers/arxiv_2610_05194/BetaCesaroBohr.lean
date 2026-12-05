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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2610_05194.Preliminaries

import PaperLib.Analysis.Complex.OperatorSchwarzPick.AndersonRovnyak
import PaperLib.Analysis.Complex.OperatorSchwarzPick.DefectMobius
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2610_05194.ExtremalFunctions

/-!
# Operator-Valued $\beta$-Cesàro Bohr Inequality on Shifted Disks

This module formalizes the operator-valued $\beta$-Cesàro Bohr inequality, its sharpness via the
extremal Möbius family, its $\beta \to 1$ limit yielding the classical Cesàro Bohr theorem, the
scalar specialization, and a concrete non-degenerate $\ell^2(\mathbb{N})$ witness from Sections 3--5
of Goutam Haldar, Kawsar Ali, Sujoy Majumder, and Dilip Chandra Pramanik, *Bohr-type inequalities
for certain integral transforms of operator-valued analytic functions on shifted disc*
(`arXiv:2610.05194`).

## Main declarations

1. **Power-series uniqueness and operator Schwarz–Pick coefficient bounds**:
   - `taylorCoeff_eq_of_hasSum_ball`, `taylorCoeff_eq_of_hasSum_shiftedDisk`:
     uniqueness of Taylor coefficients `taylorCoeff f n` for convergent power series on the unit
     disk.
   - `norm_iteratedDeriv_div_factorial_ball_le`:
     the Anderson–Rovnyak higher-order Schwarz–Pick estimate on `Metric.ball (0 : ℂ) 1`.
   - `norm_taylorCoeff_shiftedDisk_le`, `norm_taylorCoeff_shiftedDisk_le_of_scalar`:
     the Allu–Halder shifted-disk Taylor coefficient bound for normal and scalar constant terms.

2. **Operator-valued $\beta$-Cesàro Bohr inequality and sharpness**:
   - `betaCesaroBohr_le`, `betaCesaroBohr_le_of_nonneg`, `forall_radius_le_betaCesaroRadius`:
     summability and upper bound of `betaCesaroMajorant β f r` for $0 < r \le R_\beta$ (and
     $0 \le r \le R_\beta$).
   - `betaCesaroBohr_sharp`, `betaCesaroRadius_le_of_forall`, `theorem_betaCesaroBohr`:
     sharpness for $R_\beta < r < 1$ via `extremalOp` and combined main theorem.

3. **Limit as $\beta \to 1$ and classical Cesàro Bohr theorem on $\Omega_\gamma$**:
   - `tendsto_betaCesaroBound_nhdsWithin_one`, `tendsto_betaCesaroMajorant_nhdsWithin_one`:
     convergence of the upper bound and majorant series as $\beta \to 1$ ($\beta \neq 1$).
   - `cesaroEq_iff_paper_form`, `cesaroBohr_le`, `cesaroBohr_le_of_nonneg`, `cesaroBohr_sharp`,
     `application_cesaroBohr`:
     characteristic equation equivalence, upper bound, and sharpness for `cesaroMajorant f r`.

4. **Scalar specialization, unit-disk reduction, and non-degenerate witness**:
   - `corollary_scalar_betaCesaroBohr`, `remark_unitDisc_betaCesaroEq`,
     `corollary_unitDisc_scalar_betaCesaroBohr`:
     scalar $\beta$-Cesàro Bohr inequality and sharpness on $\Omega_\gamma$ and $\mathbb{D}$.
   - `exists_nondegenerate_betaCesaroBohr_witness`:
     explicit non-scalar operator witness on $\ell^2(\mathbb{N})$ at $\gamma = 1/2$, $\beta = 2$,
     $a_0 = 1/4$, and $r = 1/4$.

## Source correspondence

- Section 4, Lemma 4.2 (Anderson–Rovnyak): `norm_iteratedDeriv_div_factorial_ball_le`.
- Section 4, Lemma 4.1 (Allu–Halder): `norm_taylorCoeff_shiftedDisk_le`,
  `norm_taylorCoeff_shiftedDisk_le_of_scalar`.
- Section 3 & Section 5, Theorem 3.1: `betaCesaroBohr_le`, `betaCesaroBohr_le_of_nonneg`,
  `betaCesaroBohr_sharp`, `forall_radius_le_betaCesaroRadius`, `theorem_betaCesaroBohr`.
- Section 3, Application 1: `tendsto_betaCesaroBound_nhdsWithin_one`,
  `tendsto_betaCesaroMajorant_nhdsWithin_one`, `cesaroEq_iff_paper_form`, `cesaroBohr_le`,
  `cesaroBohr_le_of_nonneg`, `cesaroBohr_sharp`, `application_cesaroBohr`.
- Section 3, Corollary 3.1 & Remark 3.1: `corollary_scalar_betaCesaroBohr`,
  `remark_unitDisc_betaCesaroEq`, `corollary_unitDisc_scalar_betaCesaroBohr`.
-/

public section
namespace Papers.arxiv_2610_05194
noncomputable section

open Complex Filter Finset Metric Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Real Topology

/-! ### Private Helpers -/

private lemma sum_range_succ_eq_zero_add_Icc (g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), g k) = g 0 + ∑ k ∈ Finset.Icc 1 n, g k := by
  rw [Finset.sum_range_eq_add_Ico g (Nat.succ_pos n)]
  have hIco : Finset.Ico 1 n.succ = Finset.Icc 1 n := by
    ext k
    simp
  rw [hIco]

private lemma betaWeight_le_succ {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) (m : ℕ) :
    betaWeight β m ≤ (m : ℝ) + 1 := by
  induction m with
  | zero =>
    have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
    rw [betaWeight_def]
    simp [hG]
  | succ m ih =>
    have hmβ : (m : ℝ) + β ≠ 0 := by positivity
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hG1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGb : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
    have hstep : betaWeight β (m + 1) = ((m + β) / (m + 1 : ℝ)) * betaWeight β m := by
      rw [betaWeight_def, betaWeight_def]
      have h1 : ((m + 1 : ℕ) : ℝ) + β = (m + β) + 1 := by push_cast; ring
      have h2 : ((m + 1 : ℕ) : ℝ) + 1 = (m + 1 : ℝ) + 1 := by push_cast; ring
      rw [h1, h2, Real.Gamma_add_one hmβ, Real.Gamma_add_one hm1]
      field_simp [hmβ, hm1, hG1, hGb]
    rw [hstep]
    have hfrac : (m + β) / (m + 1 : ℝ) ≤ ((m + 2 : ℝ) / (m + 1 : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc
      ((m + β) / (m + 1 : ℝ)) * betaWeight β m
        ≤ ((m + 2 : ℝ) / (m + 1 : ℝ)) * ((m : ℝ) + 1) :=
          mul_le_mul hfrac ih (betaWeight_pos β hβ0 m).le (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) + 1 := by
          push_cast
          field_simp [hm1]
          ring

private lemma norm_taylorCoeff_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) (k : ℕ) :
    ‖taylorCoeff f k‖ ≤ 1 := by
  have hball_bound : ∀ R : ℝ, 0 < R → R < 1 → ‖taylorCoeff f k‖ ≤ (R ^ k)⁻¹ := by
    intro R hR0 hR1
    have hR_sub : Metric.closedBall (0 : ℂ) R ⊆ shiftedDisk γ :=
      (Metric.closedBall_subset_ball hR1).trans (ball_subset_shiftedDisk hγ0 hγ1)
    have hci := (hf.mono hR_sub).circleIntegral_one_div_sub_center_pow_smul hR0 k
    have hrhs_eq : (2 * ↑Real.pi * Complex.I / (k.factorial : ℂ)) • iteratedDeriv k f 0 =
        (2 * ↑Real.pi * Complex.I) • taylorCoeff f k := by
      rw [taylorCoeff_def, smul_smul, div_eq_mul_inv]
    have hrhs_norm : ‖(2 * ↑Real.pi * Complex.I) • taylorCoeff f k‖ =
        2 * Real.pi * ‖taylorCoeff f k‖ := by
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ‖(1 / (z - 0) ^ (k + 1)) • f z‖ ≤ (R ^ (k + 1))⁻¹ := by
      intro z hz
      have hz_mem : z ∈ shiftedDisk γ := hR_sub (Metric.sphere_subset_closedBall hz)
      rw [Metric.mem_sphere, dist_zero_right] at hz
      rw [sub_zero, norm_smul, one_div, norm_inv, norm_pow, hz]
      exact mul_le_of_le_one_right (by positivity) (hf_norm z hz_mem)
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hR0.le hpt
    rw [hci, hrhs_eq, hrhs_norm] at hint_le
    have h2pi_le : 2 * Real.pi * ‖taylorCoeff f k‖ ≤ 2 * Real.pi * (R ^ k)⁻¹ := by
      have hid : 2 * Real.pi * R * (R ^ (k + 1))⁻¹ = 2 * Real.pi * (R ^ k)⁻¹ := by
        rw [pow_succ', mul_inv]
        field_simp [hR0.ne']
      linarith
    exact le_of_mul_le_mul_left h2pi_le Real.two_pi_pos
  let R : ℕ → ℝ := fun m ↦ 1 - (m + 2 : ℝ)⁻¹
  have hle : ∀ m : ℕ, ‖taylorCoeff f k‖ ≤ ((R m) ^ k)⁻¹ := by
    intro m
    have hm_ge : (2 : ℝ) ≤ (m + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv_pos : 0 < (m + 2 : ℝ)⁻¹ := by positivity
    have hinv_lt : (m + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact hball_bound (R m) (by dsimp [R]; linarith) (by dsimp [R]; linarith)
  have htend_R : Filter.Tendsto R Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (m + 2 : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [R] using tendsto_const_nhds.sub hinv
  have htend : Filter.Tendsto (fun m : ℕ ↦ ((R m) ^ k)⁻¹) Filter.atTop (nhds 1) := by
    have hone : (((1 : ℝ) ^ k)⁻¹) = 1 := by simp
    simpa [hone] using (htend_R.pow k).inv₀ (pow_ne_zero k one_ne_zero)
  exact ge_of_tendsto' htend hle

private lemma taylorCoeff_smul_const_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (T : H →L[ℂ] H) (n : ℕ) :
    taylorCoeff (fun z : ℂ ↦ g z • T) n = taylorCoeff g n • T := by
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
      iteratedDeriv m (fun w : ℂ ↦ g w • T) z = iteratedDeriv m g z • T := by
    intro m
    induction m with
    | zero =>
      intro z _
      simp
    | succ m ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun w : ℂ ↦ g w • T) =ᶠ[nhds z]
          fun w : ℂ ↦ iteratedDeriv m g w • T :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ ih w hw
      rw [heq.deriv_eq]
      have hdz : DifferentiableAt ℂ (iteratedDeriv m g) z := (hiter_an m z hz).differentiableAt
      exact (hdz.hasDerivAt.smul_const T).deriv
  rw [taylorCoeff_def, taylorCoeff_def, hiter n 0 (Metric.mem_ball_self zero_lt_one), smul_assoc]

private def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : H) :
    H →L[ℂ] H :=
  ContinuousLinearMap.smulRight (innerSL ℂ e) e

private lemma rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e x : H) : rankOneOp e x = ⟪e, x⟫_ℂ • e := rfl

private lemma norm_rankOneOp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ‖e‖ = 1) (x : H) : ‖rankOneOp e x‖ ≤ ‖x‖ := by
  rw [rankOneOp_apply, norm_smul, he, mul_one]
  simpa [he] using norm_inner_le_norm (𝕜 := ℂ) e x

/-! ### Part 1: Power-Series Uniqueness and Operator Schwarz–Pick Wrappers -/

/-- Uniqueness of Taylor coefficients: if `f : ℂ → E` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and represented by `f z = ∑' n, z ^ n • A n` thereon, then
`taylorCoeff f n = A n` for every `n : ℕ`. -/
theorem taylorCoeff_eq_of_hasSum_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {A : ℕ → E}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • A n) (f z)) :
    ∀ n : ℕ, taylorCoeff f n = A n := by
  let z₀ : ℂ := 1 / 2
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num [z₀]
  have hsum₀ := (hsum z₀ hz₀).summable
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum₀.tendsto_atTop_zero 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, ‖z₀ ^ k • A k‖
  have hM : ∀ n : ℕ, ‖z₀ ^ n • A n‖ ≤ M := by
    intro n
    rcases lt_or_ge n N with hnN | hNn
    · exact (Finset.single_le_sum (f := fun k ↦ ‖z₀ ^ k • A k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hnN)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have hlt : ‖z₀ ^ n • A n‖ < 1 := by simpa [dist_zero_right] using hN n hNn
      exact hlt.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let p : FormalMultilinearSeries ℂ ℂ E :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (A n)
  let r₀ : ℝ≥0 := (2 : ℝ≥0)⁻¹
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_coe : (r₀ : ℝ) = 1 / 2 := by norm_num [r₀]
  have hrad : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound M (r := r₀) fun n ↦ ?_
    dsimp only [p]
    rw [ContinuousMultilinearMap.norm_mkPiRing, hr₀_coe]
    have hz₀_norm : ‖z₀‖ = 1 / 2 := by norm_num [z₀]
    have hnorm_eq : ‖A n‖ * (1 / 2 : ℝ) ^ n = ‖z₀ ^ n • A n‖ := by
      rw [norm_smul, norm_pow, hz₀_norm, mul_comm]
    rw [hnorm_eq]
    exact hM n
  have hp : HasFPowerSeriesOnBall f p 0 r₀ :=
    { r_le := hrad
      r_pos := ENNReal.coe_pos.mpr hr₀_pos
      hasSum := fun {y} hy ↦ by
        have hy_ball : y ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, hr₀_coe] at hy
          rw [Metric.mem_ball, dist_zero_right]
          exact hy.trans (by norm_num)
        rw [zero_add]
        refine (hsum y hy_ball).congr_fun fun n ↦ ?_
        simp [p] }
  have hp_cauchy : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 r₀) 0 r₀ :=
    (hf.mono (Metric.closedBall_subset_ball (by rw [hr₀_coe]; norm_num))).hasFPowerSeriesOnBall
      hr₀_pos
  have hseries_eq : cauchyPowerSeries f 0 r₀ = p :=
    hp_cauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  intro n
  rw [taylorCoeff_def, iteratedDeriv_eq_iteratedFDeriv,
    hp_cauchy.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n ↦ (1 : ℂ)), hseries_eq]
  have hp_val : p n (fun _ : Fin n ↦ (1 : ℂ)) = A n := by simp [p]
  simp only [hp_val, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (A n)

/-- Uniqueness of Taylor coefficients for functions holomorphic on `shiftedDisk γ`
($0 \le \gamma < 1$) represented by a power series on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeff_eq_of_hasSum_shiftedDisk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E} {A : ℕ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n • A n) (f z)) :
    ∀ n : ℕ, taylorCoeff f n = A n :=
  taylorCoeff_eq_of_hasSum_ball (hf.mono (ball_subset_shiftedDisk hγ0 hγ1)) hsum

/-- Higher-order operator Schwarz–Pick inequality on `Metric.ball (0 : ℂ) 1`: for holomorphic
contractions `B : ℂ → H →L[ℂ] H`, `a ∈ Metric.ball (0 : ℂ) 1`, and `1 ≤ n`,
`(1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
  (√‖1 - star (B a) * B a‖ * √‖1 - B a * star (B a)‖) / (1 - ‖a‖ ^ 2)`. -/
theorem norm_iteratedDeriv_div_factorial_ball_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : ℂ → H →L[ℂ] H} (hB : DifferentiableOn ℂ B (Metric.ball (0 : ℂ) 1))
    (hB_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖B z‖ ≤ 1)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - ‖a‖) ^ (n - 1) * ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n B a‖ ≤
      (√‖1 - star (B a) * B a‖ * √‖1 - B a * star (B a)‖) / (1 - ‖a‖ ^ 2) := by
  have h := ContinuousLinearMap.norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball
    hB hB_norm ha hn
  rw [ContinuousLinearMap.norm_codefectOp_eq (hB_norm a ha),
    ContinuousLinearMap.norm_rightDefectOp_eq (hB_norm a ha),
    mul_comm (√‖1 - B a * star (B a)‖)] at h
  exact h

/-- Shifted-disk Taylor coefficient bound for holomorphic operator contractions on `shiftedDisk γ`
($0 \le \gamma < 1$) with normal constant term `IsStarNormal (taylorCoeff f 0)`. -/
theorem norm_taylorCoeff_shiftedDisk_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → H →L[ℂ] H}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    (hnormal : IsStarNormal (taylorCoeff f 0)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeff f n‖ ≤ ‖1 - star (taylorCoeff f 0) * taylorCoeff f 0‖ / (1 + γ) := by
  rw [shiftedDisk_eq_ball] at hf hf_norm
  rw [taylorCoeff_zero] at hnormal
  rw [taylorCoeff_def, taylorCoeff_zero]
  exact ContinuousLinearMap.norm_iteratedDeriv_div_factorial_shiftedDisk_le
    hγ0 hγ1 hf hf_norm hnormal hn

/-- Specialization of the shifted-disk Taylor coefficient bound when
`taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)` with `‖a₀‖ ≤ 1`. -/
theorem norm_taylorCoeff_shiftedDisk_le_of_scalar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → H →L[ℂ] H}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_le : ‖a₀‖ ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeff f n‖ ≤ (1 - ‖a₀‖ ^ 2) / (1 + γ) := by
  have hnormal : IsStarNormal (taylorCoeff f 0) := by
    rw [ha₀_eq]
    refine ⟨?_⟩
    change star (a₀ • (1 : H →L[ℂ] H)) * (a₀ • (1 : H →L[ℂ] H)) =
      (a₀ • (1 : H →L[ℂ] H)) * star (a₀ • (1 : H →L[ℂ] H))
    rw [star_smul, star_one, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (star a₀) a₀]
  have hbase := norm_taylorCoeff_shiftedDisk_le hγ0 hγ1 hf hf_norm hnormal hn
  have h1a2 : 0 ≤ 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
  have hid_eq : (1 : H →L[ℂ] H) - star (taylorCoeff f 0) * taylorCoeff f 0 =
      ((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [ha₀_eq, star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, sub_smul,
      one_smul]
  have hnorm_le : ‖(1 : H →L[ℂ] H) - star (taylorCoeff f 0) * taylorCoeff f 0‖ ≤
      1 - ‖a₀‖ ^ 2 := by
    rw [hid_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg h1a2]
    exact mul_le_of_le_one_right h1a2 ContinuousLinearMap.norm_id_le
  exact hbase.trans (div_le_div_of_nonneg_right hnorm_le (by linarith))

/-! ### Part 2: Operator-Valued $\beta$-Cesàro Bohr Inequality and Sharpness -/

private lemma betaCesaroBohr_le_of_norm_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ β r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_le : ‖a₀‖ ≤ 1)
    (hr0 : 0 < r) (hrR : r ≤ betaCesaroRadius γ β) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n) ∧
    betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) := by
  have hr1 : r < 1 := hrR.trans_lt (betaCesaroRadius_mem_Ioo hγ0 hγ1 hβ0 hβ1).2
  set t : ℝ := ‖a₀‖
  have ht0 : 0 ≤ t := norm_nonneg a₀
  have ht1 : t ≤ 1 := ha₀_le
  have htaylor0 : ‖taylorCoeff f 0‖ ≤ t := by
    rw [ha₀_eq, norm_smul]
    exact mul_le_of_le_one_right ht0 ContinuousLinearMap.norm_id_le
  have htaylor_succ : ∀ {k : ℕ}, 1 ≤ k → ‖taylorCoeff f k‖ ≤ (1 - t ^ 2) / (1 + γ) :=
    fun hk ↦ norm_taylorCoeff_shiftedDisk_le_of_scalar hγ0 hγ1 hf hf_norm ha₀_eq ha₀_le hk
  let term0 : ℕ → ℝ := fun n ↦ (betaWeight β n / (n + 1 : ℝ)) * r ^ n
  let term1 : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k)) * r ^ n
  let S₀ : ℝ := (1 - (1 - r) ^ (1 - β)) / (r * (1 - β))
  let S₁ : ℝ := (((1 - r) ^ (-β) - 1) / β - (1 - (1 - r) ^ (1 - β)) / (1 - β)) / r
  have hsum0 : HasSum term0 S₀ := hasSum_betaWeight_div_succ_mul_pow hr0 hr1 hβ0 hβ1
  have hsum1 : HasSum term1 S₁ := hasSum_sum_betaWeight_div_succ_mul_pow hr0 hr1 hβ0 hβ1
  let g : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n
  let rhs : ℕ → ℝ := fun n ↦ t * term0 n + ((1 - t ^ 2) / (1 + γ)) * term1 n
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (betaWeight_pos β hβ0 (n - k)).le (norm_nonneg _))) (pow_nonneg hr0.le n)
  have hg_le : ∀ n : ℕ, g n ≤ rhs n := by
    intro n
    have hsplit : (∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖) =
        betaWeight β n * ‖taylorCoeff f 0‖ +
          ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k) * ‖taylorCoeff f k‖ := by
      simpa using sum_range_succ_eq_zero_add_Icc
        (fun k ↦ betaWeight β (n - k) * ‖taylorCoeff f k‖) n
    have hhead : betaWeight β n * ‖taylorCoeff f 0‖ ≤ t * betaWeight β n := by
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left htaylor0 (betaWeight_pos β hβ0 n).le
    have htail : (∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k) * ‖taylorCoeff f k‖) ≤
        ((1 - t ^ 2) / (1 + γ)) * ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_comm ((1 - t ^ 2) / (1 + γ))]
      exact mul_le_mul_of_nonneg_left (htaylor_succ (Finset.mem_Icc.mp hk).1)
        (betaWeight_pos β hβ0 (n - k)).le
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0.le n
    have hn1 : 0 ≤ (n + 1 : ℝ)⁻¹ := by positivity
    have hsum_le : (∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖) ≤
        t * betaWeight β n +
          ((1 - t ^ 2) / (1 + γ)) * ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k) := by
      linarith
    calc
      g n = ((n + 1 : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n := rfl
      _ ≤ ((n + 1 : ℝ)⁻¹ * (t * betaWeight β n +
          ((1 - t ^ 2) / (1 + γ)) * ∑ k ∈ Finset.Icc 1 n, betaWeight β (n - k))) * r ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hn1) hrn
      _ = rhs n := by
          dsimp only [rhs, term0, term1]
          ring
  have hsum_rhs : Summable rhs :=
    (hsum0.summable.mul_left t).add (hsum1.summable.mul_left ((1 - t ^ 2) / (1 + γ)))
  have hsum_g : Summable g := Summable.of_nonneg_of_le hg_nn hg_le hsum_rhs
  refine ⟨hsum_g, ?_⟩
  have hmaj_le : betaCesaroMajorant β f r ≤ t * S₀ + ((1 - t ^ 2) / (1 + γ)) * S₁ := by
    rw [betaCesaroMajorant_def]
    calc
      ∑' n : ℕ, g n ≤ ∑' n : ℕ, rhs n := hsum_g.tsum_le_tsum hg_le hsum_rhs
      _ = t * S₀ + ((1 - t ^ 2) / (1 + γ)) * S₁ := by
          dsimp only [rhs]
          rw [Summable.tsum_add (hsum0.summable.mul_left t)
            (hsum1.summable.mul_left ((1 - t ^ 2) / (1 + γ))),
            tsum_mul_left, tsum_mul_left, hsum0.tsum_eq, hsum1.tsum_eq]
  have hS₁_nn : 0 ≤ S₁ := hsum1.nonneg fun n ↦
    mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ (betaWeight_pos β hβ0 (n - k)).le)) (pow_nonneg hr0.le n)
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.symm
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hS_eq : (1 + γ) * S₀ - 2 * S₁ = betaCesaroEq γ β r / r := by
    dsimp only [S₀, S₁]
    rw [betaCesaroEq_def]
    field_simp [hr0.ne', hβ0.ne', h1β]
    ring
  have hbracket : 0 ≤ (1 + γ) * S₀ - (1 + t) * S₁ := by
    have heq_nn : 0 ≤ betaCesaroEq γ β r / r :=
      div_nonneg (betaCesaroEq_nonneg_of_le hγ0 hγ1 hβ0 hβ1 hr0.le hrR) hr0.le
    have ht2 : (1 + t) * S₁ ≤ 2 * S₁ := mul_le_mul_of_nonneg_right (by linarith) hS₁_nn
    linarith
  have hdiff_id : S₀ - (t * S₀ + ((1 - t ^ 2) / (1 + γ)) * S₁) =
      ((1 - t) / (1 + γ)) * ((1 + γ) * S₀ - (1 + t) * S₁) := by
    field_simp [h1γ_pos.ne']
    ring
  have hdiff_nn : 0 ≤ S₀ - (t * S₀ + ((1 - t ^ 2) / (1 + γ)) * S₁) := by
    rw [hdiff_id]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht1) h1γ_pos.le) hbracket
  linarith

/-- **Operator-valued $\beta$-Cesàro Bohr inequality on $\Omega_\gamma$**: for $0 \le \gamma < 1$,
$0 < \beta \neq 1$, $f : \mathbb{C} \to \mathcal{B}(\mathcal{H})$ holomorphic on `shiftedDisk γ`
with $\|f(z)\| \le 1$, `taylorCoeff f 0 = a₀ • 1` ($\|a_0\| < 1$), and
$0 < r \le \mathrm{betaCesaroRadius}(\gamma, \beta)$, the $\beta$-Cesàro majorant series
converges and satisfies
$\mathrm{betaCesaroMajorant}(\beta, f, r) \le \frac{1 - (1 - r)^{1 - \beta}}{r(1 - \beta)}$. -/
theorem betaCesaroBohr_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ β r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_lt : ‖a₀‖ < 1)
    (hr0 : 0 < r) (hrR : r ≤ betaCesaroRadius γ β) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n) ∧
    betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) :=
  betaCesaroBohr_le_of_norm_le_one hγ0 hγ1 hβ0 hβ1 hf hf_norm ha₀_eq ha₀_lt.le hr0 hrR

/-- Extension of `betaCesaroBohr_le` to $0 \le r \le \mathrm{betaCesaroRadius}(\gamma, \beta)$
guarding the removable singularity at $r = 0$. -/
theorem betaCesaroBohr_le_of_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ β r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_lt : ‖a₀‖ < 1)
    (hr0 : 0 ≤ r) (hrR : r ≤ betaCesaroRadius γ β) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n) ∧
    betaCesaroMajorant β f r ≤
      if r = 0 then 1 else (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [↓reduceIte]
    have hzero : ∀ n ∉ Finset.range 1,
        ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          betaWeight β (n - k) * ‖taylorCoeff f k‖) * (0 : ℝ) ^ n = 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hn0]
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [betaCesaroMajorant_def, tsum_eq_sum hzero]
    have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ0).ne'
    have hbw0 : betaWeight β 0 = 1 := by
      rw [betaWeight_def]
      simp [hG]
    have ht0 : ‖taylorCoeff f 0‖ ≤ 1 := by
      rw [ha₀_eq, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg a₀) ContinuousLinearMap.norm_id_le).trans ha₀_lt.le
    simpa [hbw0] using ht0
  · simp only [hr_pos.ne']
    exact betaCesaroBohr_le hγ0 hγ1 hβ0 hβ1 hf hf_norm ha₀_eq ha₀_lt hr_pos hrR

/-- **Sharpness of the operator-valued $\beta$-Cesàro Bohr radius**: for `[Nontrivial H]`,
$0 \le \gamma < 1$, $0 < \beta \neq 1$, and $\mathrm{betaCesaroRadius}(\gamma, \beta) < r < 1$,
there exist $a_0 \in \mathbb{C}$ with $\|a_0\| < 1$ and
$f : \mathbb{C} \to \mathcal{B}(\mathcal{H})$ holomorphic on `shiftedDisk γ` with
$\|f(z)\| \le 1$ and `taylorCoeff f 0 = a₀ • 1` whose $\beta$-Cesàro majorant strictly exceeds
$\frac{1 - (1 - r)^{1 - \beta}}{r(1 - \beta)}$. -/
theorem betaCesaroBohr_sharp
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {γ β r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    (hrR : betaCesaroRadius γ β < r) (hr1 : r < 1) :
    ∃ (a₀ : ℂ) (f : ℂ → H →L[ℂ] H),
      ‖a₀‖ < 1 ∧
      DifferentiableOn ℂ f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) < betaCesaroMajorant β f r := by
  obtain ⟨a, ha, _, hgt⟩ := exists_extremalOp_betaCesaroMajorant_gt H hγ0 hγ1 hβ0 hβ1 hrR hr1
  have ha0 : 0 < a := hγ0.trans_lt ha.1
  have ha1 : a < 1 := ha.2
  let a₀ : ℂ := (((a - γ) / (1 - a * γ) : ℝ) : ℂ)
  refine ⟨a₀, extremalOp H γ a, ?_, differentiableOn_extremalOp H hγ0 hγ1 ha0 ha1,
    fun z hz ↦ norm_extremalOp_le_one H hγ0 hγ1 ha0 ha1 hz,
    taylorCoeff_extremalOp_zero H γ a, ?_⟩
  · have hlt := norm_extremalScalar_lt_one hγ0 hγ1 ha0 ha1 (zero_mem_shiftedDisk hγ0 hγ1)
    simpa [a₀, extremalScalar_zero] using hlt
  · rwa [div_div, mul_comm (1 - β) r] at hgt

/-- Universal radius quantification for the operator-valued $\beta$-Cesàro Bohr inequality on
`shiftedDisk γ`. -/
theorem forall_radius_le_betaCesaroRadius
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_lt : ‖a₀‖ < 1) :
    ∀ r : ℝ, 0 < r → r ≤ betaCesaroRadius γ β →
      Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n) ∧
      betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) :=
  fun _ hr0 hrR ↦ betaCesaroBohr_le hγ0 hγ1 hβ0 hβ1 hf hf_norm ha₀_eq ha₀_lt hr0 hrR

/-- Maximality of `betaCesaroRadius γ β` among radii $R < 1$ satisfying the operator-valued
$\beta$-Cesàro Bohr inequality. -/
theorem betaCesaroRadius_le_of_forall
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {γ β R : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1) (hR1 : R < 1)
    (hbound : ∀ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      DifferentiableOn ℂ f (shiftedDisk γ) →
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) →
      taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H) →
      ‖a₀‖ < 1 →
      ∀ r : ℝ, 0 < r → r ≤ R →
        betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β))) :
    R ≤ betaCesaroRadius γ β := by
  by_contra hlt
  push Not at hlt
  have hR0 : 0 < R := (betaCesaroRadius_mem_Ioo hγ0 hγ1 hβ0 hβ1).1.trans hlt
  obtain ⟨a₀, f, ha₀_lt, hf, hf_norm, ha₀_eq, hgt⟩ :=
    betaCesaroBohr_sharp H hγ0 hγ1 hβ0 hβ1 hlt hR1
  exact hgt.not_ge (hbound f a₀ hf hf_norm ha₀_eq ha₀_lt R hR0 le_rfl)

/-- Combined main theorem for the operator-valued $\beta$-Cesàro Bohr inequality on
$\Omega_\gamma$: existence of the unique root `betaCesaroRadius γ β ∈ (0, 1)`, majorant bound for
$0 < r \le \mathrm{betaCesaroRadius}(\gamma, \beta)$, and sharpness for
$\mathrm{betaCesaroRadius}(\gamma, \beta) < r < 1$. -/
theorem theorem_betaCesaroBohr
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    (betaCesaroRadius γ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      betaCesaroEq γ β (betaCesaroRadius γ β) = 0) ∧
    (∀ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      DifferentiableOn ℂ f (shiftedDisk γ) →
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) →
      taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H) →
      ‖a₀‖ < 1 →
      ∀ r : ℝ, 0 < r → r ≤ betaCesaroRadius γ β →
        Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n) ∧
        betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β))) ∧
    (∀ r : ℝ, betaCesaroRadius γ β < r → r < 1 →
      ∃ (a₀ : ℂ) (f : ℂ → H →L[ℂ] H),
        ‖a₀‖ < 1 ∧
        DifferentiableOn ℂ f (shiftedDisk γ) ∧
        (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
        taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
        (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) < betaCesaroMajorant β f r) :=
  ⟨⟨betaCesaroRadius_mem_Ioo hγ0 hγ1 hβ0 hβ1, betaCesaroEq_betaCesaroRadius hγ0 hγ1 hβ0 hβ1⟩,
   fun _ _ hf hf_norm ha₀_eq ha₀_lt ↦
     forall_radius_le_betaCesaroRadius hγ0 hγ1 hβ0 hβ1 hf hf_norm ha₀_eq ha₀_lt,
   fun _ hrR hr1 ↦ betaCesaroBohr_sharp H hγ0 hγ1 hβ0 hβ1 hrR hr1⟩

/-! ### Part 3: Limit as $\beta \to 1$ and Classical Cesàro Bohr Theorem on $\Omega_\gamma$ -/

private lemma betaWeight_two (n : ℕ) : betaWeight 2 n = (n : ℝ) + 1 := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hGn : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  rw [betaWeight_def]
  have h2 : (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 := by ring
  rw [h2, Real.Gamma_add_one hn1, hG2]
  field_simp [hGn]

/-- Limit of the $\beta$-Cesàro Bohr bound as $\beta \to 1$ ($\beta \neq 1$) for $0 < r < 1$:
$$\lim_{\beta \to 1} \frac{1 - (1 - r)^{1 - \beta}}{r(1 - \beta)} = \frac{-\ln(1 - r)}{r}.$$ -/
theorem tendsto_betaCesaroBound_nhdsWithin_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto (fun β : ℝ ↦ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)))
      (nhdsWithin 1 {1}ᶜ) (nhds ((-Real.log (1 - r)) / r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let c : ℝ := Real.log (1 - r)
  let φ : ℝ → ℝ := fun β ↦ Real.exp (c * (1 - β))
  have hφ_deriv : HasDerivAt φ (-c) 1 := by
    have hd : HasDerivAt (fun β : ℝ ↦ c * (1 - β)) (-c) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul c
    simpa [φ] using hd.exp
  have hslope : Filter.Tendsto (fun β : ℝ ↦ (1 - (1 - r) ^ (1 - β)) / (1 - β))
      (nhdsWithin 1 {1}ᶜ) (nhds (-c)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
    have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
    rw [slope_def_field, Real.rpow_def_of_pos h1r]
    simp only [φ, sub_self, mul_zero, Real.exp_zero]
    dsimp only [c]
    field_simp [hβ1, h1β]
    ring
  refine (hslope.div_const r).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  field_simp [hr0.ne', h1β]

/-- Convergence of `betaCesaroMajorant β f r` to `cesaroMajorant f r` as $\beta \to 1$
($\beta \neq 1$) for functions holomorphic and bounded by `1` on `shiftedDisk γ`
($0 \le \gamma < 1$) and $0 \le r < 1$. -/
theorem tendsto_betaCesaroMajorant_nhdsWithin_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun β : ℝ ↦ betaCesaroMajorant β f r)
      (nhdsWithin 1 {1}ᶜ) (nhds (cesaroMajorant f r)) := by
  let term : ℝ → ℕ → ℝ := fun β n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n
  let lim : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖) * r ^ n
  let bound : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * r ^ n
  have hbound_sum : Summable bound := by
    have htwo := hasSum_betaWeight_mul_pow (by rw [abs_of_nonneg hr0]; exact hr1) zero_lt_two
    refine htwo.summable.congr fun n ↦ ?_
    rw [betaWeight_two n]
  have h_ptw : ∀ n : ℕ,
      Filter.Tendsto (fun β : ℝ ↦ term β n) (nhdsWithin 1 {1}ᶜ) (nhds (lim n)) := by
    intro n
    have hsum_lim : Filter.Tendsto
        (fun β : ℝ ↦ ∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖)
        (nhdsWithin 1 {1}ᶜ)
        (nhds (∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖)) := by
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have hbw := (tendsto_betaWeight_nhds_one (n - k)).mono_left
        (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      simpa using hbw.mul tendsto_const_nhds
    exact (tendsto_const_nhds.mul hsum_lim).mul tendsto_const_nhds
  have h_dom : ∀ᶠ β in nhdsWithin 1 {1}ᶜ, ∀ n : ℕ, ‖term β n‖ ≤ bound n := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one one_lt_two)] with β hβ n
    have hβ0 : 0 < β := hβ.1
    have hβ2 : β ≤ 2 := hβ.2.le
    have hterm_nn : 0 ≤ term β n :=
      mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (betaWeight_pos β hβ0 (n - k)).le (norm_nonneg _))) (pow_nonneg hr0 n)
    rw [Real.norm_of_nonneg hterm_nn]
    have hsum_le : (∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖) ≤
        (n + 1 : ℝ) * (n + 1 : ℝ) := by
      calc
        ∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖
          ≤ ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) + 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hbw_le : betaWeight β (n - k) ≤ (n : ℝ) + 1 := by
              have h1 := betaWeight_le_succ hβ0 hβ2 (n - k)
              have h2 : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n k)
              linarith
            have hcoeff_le : ‖taylorCoeff f k‖ ≤ 1 :=
              norm_taylorCoeff_le_one hγ0 hγ1 hf hf_norm k
            calc
              betaWeight β (n - k) * ‖taylorCoeff f k‖
                ≤ ((n : ℝ) + 1) * 1 :=
                  mul_le_mul hbw_le hcoeff_le (norm_nonneg _) (by positivity)
              _ = (n : ℝ) + 1 := mul_one _
        _ = (n + 1 : ℝ) * (n + 1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    calc
      term β n = ((n + 1 : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (n + 1), betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n := rfl
      _ ≤ ((n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * (n + 1 : ℝ))) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1_pos.le)) (pow_nonneg hr0 n)
      _ = bound n := by
          dsimp only [bound]
          field_simp [hn1_pos.ne']
  have htend := tendsto_tsum_of_dominated_convergence hbound_sum h_ptw h_dom
  simp_rw [betaCesaroMajorant_def]
  rw [cesaroMajorant_def]
  exact htend

/-- Algebraic equivalence between `cesaroEq γ x = 0` and the logarithmic form
$2x = (3 + \gamma)(1 - x)\ln\left(\frac{1}{1 - x}\right)$ for $x < 1$. -/
theorem cesaroEq_iff_paper_form {γ x : ℝ} (hx : x < 1) :
    cesaroEq γ x = 0 ↔ 2 * x = (3 + γ) * (1 - x) * Real.log (1 / (1 - x)) := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  rw [cesaroEq_def, one_div, Real.log_inv, sub_eq_zero, eq_comm, div_eq_iff h1x, eq_comm]
  constructor <;> intro h <;> linarith

private lemma cesaroBohr_le_of_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_lt : ‖a₀‖ < 1)
    (hr0 : 0 < r) (hrR : r < cesaroRadius γ) :
    cesaroMajorant f r ≤ (-Real.log (1 - r)) / r := by
  have hr1 : r < 1 := hrR.trans (cesaroRadius_mem_Ioo hγ0 hγ1).2
  have htend_R := tendsto_betaCesaroRadius_nhdsWithin_one hγ0 hγ1
  have hev_R : ∀ᶠ β : ℝ in nhdsWithin 1 {1}ᶜ, r < betaCesaroRadius γ β :=
    htend_R.eventually (eventually_gt_nhds hrR)
  have hev_pos : ∀ᶠ β : ℝ in nhdsWithin 1 {1}ᶜ, 0 < β :=
    nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hev_ne : ∀ᶠ β : ℝ in nhdsWithin 1 {1}ᶜ, β ≠ 1 := self_mem_nhdsWithin
  have hev_le : ∀ᶠ β : ℝ in nhdsWithin 1 {1}ᶜ,
      betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) := by
    filter_upwards [hev_R, hev_pos, hev_ne] with β hβR hβ0 hβ1
    exact (betaCesaroBohr_le hγ0 hγ1 hβ0 hβ1 hf hf_norm ha₀_eq ha₀_lt hr0 hβR.le).2
  exact le_of_tendsto_of_tendsto
    (tendsto_betaCesaroMajorant_nhdsWithin_one hγ0 hγ1 hf hf_norm hr0.le hr1)
    (tendsto_betaCesaroBound_nhdsWithin_one hr0 hr1)
    hev_le

private lemma summable_cesaroMajorant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → E}
    (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      ‖taylorCoeff f k‖) * r ^ n) := by
  have hsum_geom : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * r ^ n) := by
    have htwo := hasSum_betaWeight_mul_pow (by rw [abs_of_nonneg hr0]; exact hr1) zero_lt_two
    refine htwo.summable.congr fun n ↦ ?_
    rw [betaWeight_two n]
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum_geom
  · exact mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (pow_nonneg hr0 n)
  · have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hsum_le : (∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖) ≤ (n + 1 : ℝ) * 1 := by
      calc
        ∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖
          ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ norm_taylorCoeff_le_one hγ0 hγ1 hf hf_norm k
        _ = (n + 1 : ℝ) * 1 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖) * r ^ n
        ≤ ((n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * 1)) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1.le)) (pow_nonneg hr0 n)
      _ ≤ (n + 1 : ℝ) * r ^ n := by
          have h1 : (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) * 1) = 1 := by field_simp [hn1.ne']
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 n)

/-- **Classical Cesàro Bohr inequality on $\Omega_\gamma$** (deduced as $\beta \to 1$): for
$0 \le \gamma < 1$, $f : \mathbb{C} \to \mathcal{B}(\mathcal{H})$ holomorphic on `shiftedDisk γ`
with $\|f(z)\| \le 1$, `taylorCoeff f 0 = a₀ • 1` ($\|a_0\| < 1$), and
$0 < r \le \mathrm{cesaroRadius}(\gamma)$, the Cesàro majorant series converges and satisfies
$\mathrm{cesaroMajorant}(f, r) \le \frac{-\ln(1 - r)}{r}$. -/
theorem cesaroBohr_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_lt : ‖a₀‖ < 1)
    (hr0 : 0 < r) (hrR : r ≤ cesaroRadius γ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      ‖taylorCoeff f k‖) * r ^ n) ∧
    cesaroMajorant f r ≤ (-Real.log (1 - r)) / r := by
  have hR_Ioo := cesaroRadius_mem_Ioo hγ0 hγ1
  have hr1 : r < 1 := hrR.trans_lt hR_Ioo.2
  refine ⟨summable_cesaroMajorant hγ0 hγ1 hf hf_norm hr0.le hr1, ?_⟩
  rcases lt_or_eq_of_le hrR with hr_lt | rfl
  · exact cesaroBohr_le_of_lt hγ0 hγ1 hf hf_norm ha₀_eq ha₀_lt hr0 hr_lt
  · set R : ℝ := cesaroRadius γ
    let c : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖
    have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hbound_sum : Summable (fun n : ℕ ↦ c n * R ^ n) :=
      summable_cesaroMajorant hγ0 hγ1 hf hf_norm hR_Ioo.1.le hR_Ioo.2
    have h_ptw : ∀ n : ℕ,
        Filter.Tendsto (fun t : ℝ ↦ c n * t ^ n) (nhdsWithin R (Set.Iio R))
          (nhds (c n * R ^ n)) := fun n ↦
      (tendsto_const_nhds.mul ((continuous_pow n).tendsto R)).mono_left nhdsWithin_le_nhds
    have h_dom : ∀ᶠ t in nhdsWithin R (Set.Iio R), ∀ n : ℕ, ‖c n * t ^ n‖ ≤ c n * R ^ n := by
      filter_upwards [Ioo_mem_nhdsLT hR_Ioo.1] with t ht n
      have hterm_nn : 0 ≤ c n * t ^ n := mul_nonneg (hc_nn n) (pow_nonneg ht.1.le n)
      rw [Real.norm_of_nonneg hterm_nn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le n) (hc_nn n)
    have htend_lhs : Filter.Tendsto (fun t : ℝ ↦ cesaroMajorant f t)
        (nhdsWithin R (Set.Iio R)) (nhds (cesaroMajorant f R)) := by
      simpa [cesaroMajorant_def, c] using
        tendsto_tsum_of_dominated_convergence hbound_sum h_ptw h_dom
    have htend_rhs : Filter.Tendsto (fun t : ℝ ↦ (-Real.log (1 - t)) / t)
        (nhdsWithin R (Set.Iio R)) (nhds ((-Real.log (1 - R)) / R)) := by
      have h1R : 1 - R ≠ 0 := (sub_pos.mpr hR_Ioo.2).ne'
      have hcont : ContinuousAt (fun t : ℝ ↦ (-Real.log (1 - t)) / t) R :=
        ((continuousAt_const.sub continuousAt_id).log h1R).neg.div continuousAt_id hR_Ioo.1.ne'
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev_le : ∀ᶠ t in nhdsWithin R (Set.Iio R),
        cesaroMajorant f t ≤ (-Real.log (1 - t)) / t := by
      filter_upwards [Ioo_mem_nhdsLT hR_Ioo.1] with t ht
      exact cesaroBohr_le_of_lt hγ0 hγ1 hf hf_norm ha₀_eq ha₀_lt ht.1 ht.2
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_le

/-- Extension of `cesaroBohr_le` to $0 \le r \le \mathrm{cesaroRadius}(\gamma)$ guarding the
removable singularity at $r = 0$. -/
theorem cesaroBohr_le_of_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : DifferentiableOn ℂ f (shiftedDisk γ))
    (hf_norm : ∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1)
    {a₀ : ℂ} (ha₀_eq : taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (ha₀_lt : ‖a₀‖ < 1)
    (hr0 : 0 ≤ r) (hrR : r ≤ cesaroRadius γ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
      ‖taylorCoeff f k‖) * r ^ n) ∧
    cesaroMajorant f r ≤ if r = 0 then 1 else (-Real.log (1 - r)) / r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp only [↓reduceIte]
    have hzero : ∀ n ∉ Finset.range 1,
        ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖taylorCoeff f k‖) * (0 : ℝ) ^ n = 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hn0]
    refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
    rw [cesaroMajorant_def, tsum_eq_sum hzero]
    have ht0 : ‖taylorCoeff f 0‖ ≤ 1 := by
      rw [ha₀_eq, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg a₀) ContinuousLinearMap.norm_id_le).trans ha₀_lt.le
    simpa using ht0
  · simp only [hr_pos.ne']
    exact cesaroBohr_le hγ0 hγ1 hf hf_norm ha₀_eq ha₀_lt hr_pos hrR

/-- **Sharpness of the classical Cesàro Bohr radius**: for `[Nontrivial H]`, $0 \le \gamma < 1$,
and $\mathrm{cesaroRadius}(\gamma) < r < 1$, there exist $a_0 \in \mathbb{C}$ with $\|a_0\| < 1$
and $f : \mathbb{C} \to \mathcal{B}(\mathcal{H})$ holomorphic on `shiftedDisk γ` with
$\|f(z)\| \le 1$ and `taylorCoeff f 0 = a₀ • 1` whose Cesàro majorant strictly exceeds
$\frac{-\ln(1 - r)}{r}$. -/
theorem cesaroBohr_sharp
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrR : cesaroRadius γ < r) (hr1 : r < 1) :
    ∃ (a₀ : ℂ) (f : ℂ → H →L[ℂ] H),
      ‖a₀‖ < 1 ∧
      DifferentiableOn ℂ f (shiftedDisk γ) ∧
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      (-Real.log (1 - r)) / r < cesaroMajorant f r := by
  obtain ⟨a, ha, hgt⟩ := exists_extremalOp_cesaroMajorant_gt H hγ0 hγ1 hrR hr1
  have ha0 : 0 < a := hγ0.trans_lt ha.1
  have ha1 : a < 1 := ha.2
  let a₀ : ℂ := (((a - γ) / (1 - a * γ) : ℝ) : ℂ)
  refine ⟨a₀, extremalOp H γ a, ?_, differentiableOn_extremalOp H hγ0 hγ1 ha0 ha1,
    fun z hz ↦ norm_extremalOp_le_one H hγ0 hγ1 ha0 ha1 hz,
    taylorCoeff_extremalOp_zero H γ a, hgt⟩
  have hlt := norm_extremalScalar_lt_one hγ0 hγ1 ha0 ha1 (zero_mem_shiftedDisk hγ0 hγ1)
  simpa [a₀, extremalScalar_zero] using hlt

/-- Combined classical Cesàro Bohr theorem on $\Omega_\gamma$ (Application 1): unique root
`cesaroRadius γ ∈ (0, 1)`, majorant bound for $0 < r \le \mathrm{cesaroRadius}(\gamma)$, and
sharpness for $\mathrm{cesaroRadius}(\gamma) < r < 1$. -/
theorem application_cesaroBohr
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (cesaroRadius γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      cesaroEq γ (cesaroRadius γ) = 0) ∧
    (∀ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      DifferentiableOn ℂ f (shiftedDisk γ) →
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) →
      taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H) →
      ‖a₀‖ < 1 →
      ∀ r : ℝ, 0 < r → r ≤ cesaroRadius γ →
        Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          ‖taylorCoeff f k‖) * r ^ n) ∧
        cesaroMajorant f r ≤ (-Real.log (1 - r)) / r) ∧
    (∀ r : ℝ, cesaroRadius γ < r → r < 1 →
      ∃ (a₀ : ℂ) (f : ℂ → H →L[ℂ] H),
        ‖a₀‖ < 1 ∧
        DifferentiableOn ℂ f (shiftedDisk γ) ∧
        (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
        taylorCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
        (-Real.log (1 - r)) / r < cesaroMajorant f r) :=
  ⟨⟨cesaroRadius_mem_Ioo hγ0 hγ1, cesaroEq_cesaroRadius hγ0 hγ1⟩,
   fun _ _ hf hf_norm ha₀_eq ha₀_lt _ hr0 hrR ↦
     cesaroBohr_le hγ0 hγ1 hf hf_norm ha₀_eq ha₀_lt hr0 hrR,
   fun _ hrR hr1 ↦ cesaroBohr_sharp H hγ0 hγ1 hrR hr1⟩

/-! ### Part 4: Scalar Specialization, Unit-Disk Reduction, and Non-Degenerate Witness -/

/-- **Scalar $\beta$-Cesàro Bohr inequality and sharpness on $\Omega_\gamma$**: for
$0 \le \gamma < 1$, $0 < \beta \neq 1$, and any holomorphic $f : \Omega_\gamma \to \mathbb{C}$ with
$|f(z)| \le 1$ on $\Omega_\gamma$ (including boundary constant functions $|f(0)| = 1$), the
$\beta$-Cesàro majorant satisfies
$\mathrm{betaCesaroMajorant}(\beta, f, r) \le \frac{1 - (1 - r)^{1 - \beta}}{r(1 - \beta)}$ for
$0 < r \le \mathrm{betaCesaroRadius}(\gamma, \beta)$, and this radius is sharp for
$\mathrm{betaCesaroRadius}(\gamma, \beta) < r < 1$. -/
theorem corollary_scalar_betaCesaroBohr
    {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    (∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (shiftedDisk γ) →
      (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) →
      ∀ r : ℝ, 0 < r → r ≤ betaCesaroRadius γ β →
        Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n) ∧
        betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β))) ∧
    (∀ r : ℝ, betaCesaroRadius γ β < r → r < 1 →
      ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (shiftedDisk γ) ∧
        (∀ z ∈ shiftedDisk γ, ‖f z‖ ≤ 1) ∧
        (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) < betaCesaroMajorant β f r) := by
  refine ⟨?_, ?_⟩
  · intro f hf hf_norm r hr0 hrR
    let F : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ f z • (1 : ℂ →L[ℂ] ℂ)
    have hF : DifferentiableOn ℂ F (shiftedDisk γ) := hf.smul_const (1 : ℂ →L[ℂ] ℂ)
    have hnorm1 : ‖(1 : ℂ →L[ℂ] ℂ)‖ = 1 := ContinuousLinearMap.norm_id
    have hF_norm : ∀ z ∈ shiftedDisk γ, ‖F z‖ ≤ 1 := fun z hz ↦ by
      dsimp only [F]
      rw [norm_smul, hnorm1, mul_one]
      exact hf_norm z hz
    have hF0 : taylorCoeff F 0 = f 0 • (1 : ℂ →L[ℂ] ℂ) := by simp [F]
    have hf0_le : ‖f 0‖ ≤ 1 := hf_norm 0 (zero_mem_shiftedDisk hγ0 hγ1)
    have hcoeff_norm : ∀ k : ℕ, ‖taylorCoeff F k‖ = ‖taylorCoeff f k‖ := by
      intro k
      dsimp only [F]
      rw [taylorCoeff_smul_const_clm (hf.mono (ball_subset_shiftedDisk hγ0 hγ1))
        (1 : ℂ →L[ℂ] ℂ) k, norm_smul, hnorm1, mul_one]
    obtain ⟨hsum, hle⟩ :=
      betaCesaroBohr_le_of_norm_le_one hγ0 hγ1 hβ0 hβ1 hF hF_norm hF0 hf0_le hr0 hrR
    refine ⟨?_, ?_⟩
    · simpa only [hcoeff_norm] using hsum
    · rw [betaCesaroMajorant_def] at hle ⊢
      simpa only [hcoeff_norm] using hle
  · intro r hrR hr1
    obtain ⟨a, ha, _, hgt⟩ := exists_extremalScalar_betaCesaroMajorant_gt hγ0 hγ1 hβ0 hβ1 hrR hr1
    have ha0 : 0 < a := hγ0.trans_lt ha.1
    have ha1 : a < 1 := ha.2
    refine ⟨extremalScalar γ a, differentiableOn_extremalScalar hγ0 hγ1 ha0 ha1,
      fun z hz ↦ norm_extremalScalar_le_one hγ0 hγ1 ha0 ha1 hz, ?_⟩
    rwa [div_div, mul_comm (1 - β) r] at hgt

/-- Unit-disk specialization at $\gamma = 0$: `shiftedDisk 0 = Metric.ball (0 : ℂ) 1` and
`betaCesaroEq 0 β x = 3 * ((1 - (1 - x) ^ (1 - β)) / (1 - β)) - 2 * (((1 - x) ^ (-β) - 1) / β)`.
-/
theorem remark_unitDisc_betaCesaroEq (β x : ℝ) :
    shiftedDisk 0 = Metric.ball (0 : ℂ) 1 ∧
    betaCesaroEq 0 β x =
      3 * ((1 - (1 - x) ^ (1 - β)) / (1 - β)) - 2 * (((1 - x) ^ (-β) - 1) / β) := by
  rw [shiftedDisk_eq_ball, betaCesaroEq_def]
  simp

/-- Unit-disk scalar $\beta$-Cesàro Bohr inequality and sharpness on `Metric.ball (0 : ℂ) 1`. -/
theorem corollary_unitDisc_scalar_betaCesaroBohr
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    (∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ∀ r : ℝ, 0 < r → r ≤ betaCesaroRadius 0 β →
        Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          betaWeight β (n - k) * ‖taylorCoeff f k‖) * r ^ n) ∧
        betaCesaroMajorant β f r ≤ (1 - (1 - r) ^ (1 - β)) / (r * (1 - β))) ∧
    (∀ r : ℝ, betaCesaroRadius 0 β < r → r < 1 →
      ∃ f : ℂ → ℂ,
        DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
        (1 - (1 - r) ^ (1 - β)) / (r * (1 - β)) < betaCesaroMajorant β f r) := by
  have h := corollary_scalar_betaCesaroBohr le_rfl zero_lt_one hβ0 hβ1
  rwa [(remark_unitDisc_betaCesaroEq β 0).1] at h

/-- Concrete non-degenerate witness on $\mathcal{H} = \ell^2(\mathbb{N})$ with $\gamma = 1/2$,
$\beta = 2$, $a_0 = 1/4$, $r = 1/4$, and non-scalar holomorphic map
$f(z) = \frac{1}{4} I + \frac{z}{4} (e_0 \otimes e_0^*)$, establishing joint satisfiability of all
hypotheses and conclusion of the operator-valued $\beta$-Cesàro Bohr theorem. -/
theorem exists_nondegenerate_betaCesaroBohr_witness :
    ∃ f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      DifferentiableOn ℂ f (shiftedDisk (1 / 2)) ∧
      (∀ z ∈ shiftedDisk (1 / 2), ‖f z‖ ≤ 1) ∧
      taylorCoeff f 0 =
        (1 / 4 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ‖(1 / 4 : ℂ)‖ < 1 ∧
      (∀ c : ℂ,
        f 1 ≠ c • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ betaCesaroRadius (1 / 2) 2 ∧
      Summable (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        betaWeight 2 (n - k) * ‖taylorCoeff f k‖) * (1 / 4 : ℝ) ^ n) ∧
      betaCesaroMajorant 2 f (1 / 4) ≤
        (1 - (1 - (1 / 4 : ℝ)) ^ (1 - (2 : ℝ))) / ((1 / 4 : ℝ) * (1 - (2 : ℝ))) := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  let e₁ : H := lp.single 2 1 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) 0 (1 : ℂ), norm_one]
  let P₀ : H →L[ℂ] H := rankOneOp e₀
  let f : ℂ → H →L[ℂ] H := fun z ↦ (1 / 4 : ℂ) • (1 : H →L[ℂ] H) + ((1 / 4 : ℂ) * z) • P₀
  have hdiff : DifferentiableOn ℂ f (shiftedDisk (1 / 2)) :=
    ((differentiable_const ((1 / 4 : ℂ) • (1 : H →L[ℂ] H))).add
      ((differentiable_id.const_mul (1 / 4 : ℂ)).smul_const P₀)).differentiableOn
  have hbound : ∀ z ∈ shiftedDisk (1 / 2), ‖f z‖ ≤ 1 := by
    intro z hz
    rw [mem_shiftedDisk_iff] at hz
    have hshift : (((1 / 2 : ℝ) / (1 - 1 / 2) : ℝ) : ℂ) = 1 := by norm_num
    have hrad : (1 / (1 - (1 / 2 : ℝ)) : ℝ) = 2 := by norm_num
    rw [hshift, hrad] at hz
    have hz_norm : ‖z‖ < 3 := by
      calc
        ‖z‖ = ‖(z + 1) - 1‖ := by ring_nf
        _ ≤ ‖z + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ < 2 + 1 := by rw [norm_one]; linarith
        _ = 3 := by norm_num
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hq_norm : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    calc
      ‖f z x‖ = ‖(1 / 4 : ℂ) • x + ((1 / 4 : ℂ) * z) • P₀ x‖ := rfl
      _ ≤ ‖(1 / 4 : ℂ) • x‖ + ‖((1 / 4 : ℂ) * z) • P₀ x‖ := norm_add_le _ _
      _ = (1 / 4 : ℝ) * ‖x‖ + ((1 / 4 : ℝ) * ‖z‖) * ‖P₀ x‖ := by
          rw [norm_smul, norm_smul, norm_mul, hq_norm]
      _ ≤ (1 / 4 : ℝ) * ‖x‖ + ((1 / 4 : ℝ) * 3) * ‖x‖ := by
          have h1 : ((1 / 4 : ℝ) * ‖z‖) * ‖P₀ x‖ ≤ ((1 / 4 : ℝ) * 3) * ‖x‖ :=
            mul_le_mul (by linarith) (norm_rankOneOp_le he₀_norm x)
              (norm_nonneg (P₀ x)) (by norm_num)
          linarith
      _ = ‖x‖ := by ring
  have hf0 : taylorCoeff f 0 = (1 / 4 : ℂ) • (1 : H →L[ℂ] H) := by
    rw [taylorCoeff_zero]
    ext x
    simp [f]
  have ha₀_lt : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hnonscalar : ∀ c : ℂ, f 1 ≠ c • (1 : H →L[ℂ] H) := by
    intro c hc
    have hinner0 : ⟪e₀, e₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he₀_norm]
      simp
    have hinner1 : ⟪e₀, e₁⟫_ℂ = 0 := by
      rw [lp.inner_eq_tsum]
      have hterm : ∀ n : ℕ, ⟪e₀ n, e₁ n⟫_ℂ = 0 := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · have he10 : e₁ 0 = 0 :=
            lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) (by decide : (0 : ℕ) ≠ 1)
          simp [he10]
        · have he0n : e₀ n = 0 :=
            lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) hn0
          simp [he0n]
      simp_rw [hterm, tsum_zero]
    have hf1_e0 : f 1 e₀ = (1 / 2 : ℂ) • e₀ := by
      change (1 / 4 : ℂ) • e₀ + ((1 / 4 : ℂ) * 1) • (⟪e₀, e₀⟫_ℂ • e₀) = (1 / 2 : ℂ) • e₀
      rw [hinner0, one_smul, mul_one, ← add_smul]
      norm_num
    have hf1_e1 : f 1 e₁ = (1 / 4 : ℂ) • e₁ := by
      change (1 / 4 : ℂ) • e₁ + ((1 / 4 : ℂ) * 1) • (⟪e₀, e₁⟫_ℂ • e₀) = (1 / 4 : ℂ) • e₁
      rw [hinner1, zero_smul, smul_zero, add_zero]
    have hc0 : (1 / 2 : ℂ) = c := by
      have h0 := congrArg (fun x : H ↦ x 0) (DFunLike.congr_fun hc e₀)
      rw [hf1_e0] at h0
      have he00 : e₀ 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
      change ((1 / 2 : ℂ) • e₀) 0 = (c • e₀) 0 at h0
      rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        he00, mul_one, mul_one] at h0
      exact h0
    have hc1 : (1 / 4 : ℂ) = c := by
      have h1 := congrArg (fun x : H ↦ x 1) (DFunLike.congr_fun hc e₁)
      rw [hf1_e1] at h1
      have he11 : e₁ 1 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)
      change ((1 / 4 : ℂ) • e₁) 1 = (c • e₁) 1 at h1
      rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        he11, mul_one, mul_one] at h1
      exact h1
    have hcontr : (1 / 2 : ℂ) = (1 / 4 : ℂ) := hc0.trans hc1.symm
    norm_num at hcontr
  have hr_le : (1 / 4 : ℝ) ≤ betaCesaroRadius (1 / 2) 2 := by
    have heq_pos : 0 < betaCesaroEq (1 / 2) 2 (1 / 4) := by
      rw [betaCesaroEq_def]
      norm_num
    by_contra hlt
    push Not at hlt
    exact (betaCesaroEq_neg_of_gt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlt (by norm_num)).not_gt heq_pos
  obtain ⟨hsum, hmaj⟩ := betaCesaroBohr_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hdiff hbound hf0 ha₀_lt (by norm_num) hr_le
  exact ⟨f, hdiff, hbound, hf0, ha₀_lt, hnonscalar, by norm_num, hr_le, hsum, hmaj⟩

end
end Papers.arxiv_2610_05194
end
