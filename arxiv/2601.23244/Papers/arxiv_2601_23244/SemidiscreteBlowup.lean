module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Laura Zinnel,
   "A Primal-Dual Level Set Method for Computing Geodesic Distances",
   arXiv:2601.23244 (v1), https://arxiv.org/abs/2601.23244.
   Original paper copyright (c) 2026 Hailiang Liu, Laura Zinnel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23244.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case-2 Refutation of Semi-Discrete Convergence (Theorem 7) and Band-Limited Convergence

Formal counterexample and sharp band-limited positive counterpart for Theorem 7 of Liu and Zinnel
(`arXiv:2601.23244v1`, Section 3.4, `ll. 694–700`).

## Main declarations

- `Papers.arxiv_2601_23244.theorem7_semidiscrete_blowup`: disproof of Theorem 7 on the horizontal
  plane $\varphi(x) = \langle e_2, x\rangle$ with endpoints $p = e_0$, $q = e_1$ and real-analytic
  initial curve $\gamma_0(t) = (1 - t)e_0 + t e_1 + (\sum_{n=1}^\infty 2^{-n}\sin(n\pi t))e_0$.
  All standing and local hypotheses of Theorems 3, 5, and 7 hold, while for every $S > 0$ and
  $M > 0$, both the uniform and $L^2([0, 1])$ errors of the semi-discrete explicit forward-Euler
  PDHG iterates exceed $M$ for all sufficiently small $\tau > 0$.
- `Papers.arxiv_2601_23244.theorem7_standing_hypotheses_nonvacuous`: unconditional non-vacuity
  witness instantiating the standing hypotheses at $\varepsilon = 1, \omega = 1, S = 1, \alpha =
  3/4$.
- `Papers.arxiv_2601_23244.bandLimited_planar_semidiscrete_convergence`: sharp positive
  counterpart showing uniform convergence
  $\max_{0 \le k \le S/\tau}\sup_{t \in [0, 1]} \|\gamma_k(t) - \gamma(k\tau, t)\| \to 0$
  as $\tau \to 0^+$ when the initial perturbation is band-limited to a single spatial Fourier mode.

## Source correspondence

- Section 3.4, Theorem 7 (`ll. 694–700`): refuted by
  `Papers.arxiv_2601_23244.theorem7_semidiscrete_blowup`, witnessed non-vacuous by
  `Papers.arxiv_2601_23244.theorem7_standing_hypotheses_nonvacuous`, and sharply repaired for
  band-limited data by `Papers.arxiv_2601_23244.bandLimited_planar_semidiscrete_convergence`.

## Formalization Notes

- Theorem 7 (`Geodesic_Approximation_Final.tex`, `ll. 694–700`, `arXiv:2601.23244v1`) is false as
  stated without a CFL restriction or spatial band-limit: the explicit forward-Euler spatial
  second-derivative step $\gamma_{k+1} = \gamma_k + \tau \ddot{\gamma}_k + \cdots$ amplifies
  Fourier modes $n \gtrsim (\pi\sqrt{\tau})^{-1}$ by $|1 - \tau(n\pi)^2|^k \ge 3^k$, causing
  unbounded blowup as $\tau \to 0^+$ on any fixed time horizon $[0, S]$.
-/

public section

namespace Papers.arxiv_2601_23244

open EuclideanGeometry Filter MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Horizontal plane geometry and curve-acceleration congruence -/

private noncomputable def planePhi (x : ℝ³) : ℝ := ⟪stdBasisVec 2, x⟫_ℝ

private lemma hasGradientAt_planePhi (x : ℝ³) : HasGradientAt planePhi (stdBasisVec 2) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show InnerProductSpace.toDual ℝ ℝ³ (stdBasisVec 2) = innerSL ℝ (stdBasisVec 2) by ext v; simp]
  exact (innerSL ℝ (stdBasisVec 2)).hasFDerivAt

private lemma gradient_planePhi (x : ℝ³) : gradient planePhi x = stdBasisVec 2 :=
  (hasGradientAt_planePhi x).gradient

private lemma contDiff_planePhi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) planePhi :=
  (innerSL ℝ (stdBasisVec 2)).contDiff

private lemma lipschitzWith_gradient_planePhi : LipschitzWith 0 (gradient planePhi) := by
  rw [show gradient planePhi = fun _ ↦ stdBasisVec 2 from funext gradient_planePhi]
  exact LipschitzWith.const _

private lemma euclideanHessian_planePhi (x : ℝ³) : euclideanHessian planePhi x = 0 := by
  ext i j; simp [euclideanHessian_apply, gradient_planePhi]

private lemma isLevelSetTubeRegular_planePhi : IsLevelSetTubeRegular planePhi 1 1 := by
  refine isLevelSetTubeRegular_iff.mpr
    ⟨zero_lt_one, zero_lt_one, (contDiff_planePhi.of_le (by simp)).contDiffOn, fun x _ ↦ ?_⟩
  simp [gradient_planePhi, euclideanHessian_planePhi]

private lemma planePhi_stdBasisVec_zero : planePhi (stdBasisVec 0) = 0 := by simp [planePhi]
private lemma planePhi_stdBasisVec_one : planePhi (stdBasisVec 1) = 0 := by simp [planePhi]

private lemma planePhi_chord_add_e0 (t a : ℝ) :
    planePhi ((1 - t) • stdBasisVec 0 + t • stdBasisVec 1 + a • stdBasisVec 0) = 0 := by
  simp [planePhi, inner_add_right]

private lemma curveVel_congr_Icc {f g : ℝ → ℝ³} (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : curveVel f t = curveVel g t :=
  derivWithin_congr hfg (hfg t ht)

private lemma curveAccel_congr_Icc {f g : ℝ → ℝ³} (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : curveAccel f t = curveAccel g t :=
  derivWithin_congr (fun _ ↦ curveVel_congr_Icc hfg) (curveVel_congr_Icc hfg ht)

/-! ### Trigonometric calculus, Fourier orthogonality, and uniform series bounds -/

private lemma hasDerivAt_sin_freq (ω t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (ω * x)) (ω * Real.cos (ω * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (ω * t)).comp t h1

private lemma hasDerivAt_cos_freq (ω t : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (ω * x)) (-ω * Real.sin (ω * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  simpa only [Function.comp_def, mul_comm, mul_neg, neg_mul] using
    (Real.hasDerivAt_cos (ω * t)).comp t h1

private lemma integral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * t) = 0 := by
  let ω : ℝ := (k : ℝ) * Real.pi
  have hω : ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := fun t _ ↦ by
    convert (hasDerivAt_sin_freq ω t).div_const ω using 1; field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp [ω, Real.sin_int_mul_pi]

private lemma integral_sin_mode_mul_sin_mode (j n : ℕ) :
    ∫ t in (0 : ℝ)..1,
      Real.sin ((j + 1 : ℝ) * Real.pi * t) * Real.sin ((n + 1 : ℝ) * Real.pi * t) =
      if j = n then 1 / 2 else 0 := by
  have htrig : ∀ t : ℝ,
      Real.sin ((j + 1 : ℝ) * Real.pi * t) * Real.sin ((n + 1 : ℝ) * Real.pi * t) =
        (1 / 2 : ℝ) * Real.cos (((j : ℤ) - (n : ℤ) : ℤ) * Real.pi * t) -
          (1 / 2 : ℝ) * Real.cos (((j + n + 2 : ℕ) : ℤ) * Real.pi * t) := fun t ↦ by
    have hc1 := Real.cos_sub ((j + 1 : ℝ) * Real.pi * t) ((n + 1 : ℝ) * Real.pi * t)
    have hc2 := Real.cos_add ((j + 1 : ℝ) * Real.pi * t) ((n + 1 : ℝ) * Real.pi * t)
    have hsub : (j + 1 : ℝ) * Real.pi * t - (n + 1 : ℝ) * Real.pi * t =
        (((j : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    have hadd : (j + 1 : ℝ) * Real.pi * t + (n + 1 : ℝ) * Real.pi * t =
        (((j + n + 2 : ℕ) : ℤ) : ℝ) * Real.pi * t := by push_cast; ring
    rw [← hsub, ← hadd]; linarith
  simp_rw [htrig]
  have hint1 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * t)) volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * Real.cos ((((j + n + 2 : ℕ) : ℤ) : ℝ) * Real.pi * t)) volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_int_mul_pi (by omega : ((j + n + 2 : ℕ) : ℤ) ≠ 0)]
  split_ifs with hjn
  · subst hjn; simp
  · rw [integral_cos_int_mul_pi (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hjn))]; ring

private lemma summable_half_pow_mul_nat_pow (m : ℕ) :
    Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ m)) :=
  ((summable_pow_mul_geometric_of_norm_lt_one m (r := (2⁻¹ : ℝ))
    (by norm_num)).comp_injective Nat.succ_injective).congr fun n ↦ by simp [mul_comm]

private def PolyBound (a : ℕ → ℝ) : Prop :=
  ∃ C ≥ 0, ∃ m : ℕ, ∀ n : ℕ, |a n| ≤ C * ((2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ m))

private lemma polyBound_summable {a : ℕ → ℝ} (ha : PolyBound a) : Summable (fun n ↦ |a n|) := by
  obtain ⟨C, _, m, hC⟩ := ha
  exact ((summable_half_pow_mul_nat_pow m).const_smul C).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) hC

private lemma polyBound_mul_freq {a : ℕ → ℝ} (ha : PolyBound a) :
    PolyBound (fun n ↦ a n * ((n + 1 : ℝ) * Real.pi)) := by
  obtain ⟨C, hC0, m, hC⟩ := ha
  refine ⟨C * Real.pi, mul_nonneg hC0 Real.pi_pos.le, m + 1, fun n ↦ ?_⟩
  rw [abs_mul, abs_of_pos (mul_pos (Nat.cast_add_one_pos n) Real.pi_pos)]
  calc |a n| * ((n + 1 : ℝ) * Real.pi)
      ≤ C * ((2⁻¹ : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ m) * ((n + 1 : ℝ) * Real.pi) :=
        mul_le_mul_of_nonneg_right (hC n)
          (mul_nonneg (Nat.cast_add_one_pos n).le Real.pi_pos.le)
    _ = C * Real.pi * ((2⁻¹ : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring

private noncomputable def fourierSineSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, a n * Real.sin ((n + 1 : ℝ) * Real.pi * t)

private noncomputable def fourierCosSum (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, a n * Real.cos ((n + 1 : ℝ) * Real.pi * t)

private lemma hasDerivAt_fourierSineSum {a : ℕ → ℝ} (ha : PolyBound a) (t : ℝ) :
    HasDerivAt (fourierSineSum a)
      (fourierCosSum (fun n ↦ a n * ((n + 1 : ℝ) * Real.pi)) t) t := by
  have hg : ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ a n * Real.sin ((n + 1 : ℝ) * Real.pi * z))
        (a n * ((n + 1 : ℝ) * Real.pi) * Real.cos ((n + 1 : ℝ) * Real.pi * y)) y := fun n y ↦ by
    convert (hasDerivAt_sin_freq ((n + 1 : ℝ) * Real.pi) y).const_mul (a n) using 1; ring
  have hg' : ∀ (n : ℕ) (y : ℝ),
      ‖a n * ((n + 1 : ℝ) * Real.pi) * Real.cos ((n + 1 : ℝ) * Real.pi * y)‖ ≤
        |a n * ((n + 1 : ℝ) * Real.pi)| := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hg0 : Summable (fun n : ℕ ↦ a n * Real.sin ((n + 1 : ℝ) * Real.pi * 0)) := by simp
  exact hasDerivAt_tsum (polyBound_summable (polyBound_mul_freq ha)) hg hg' hg0 t

private lemma hasDerivAt_fourierCosSum {a : ℕ → ℝ} (ha : PolyBound a) (t : ℝ) :
    HasDerivAt (fourierCosSum a)
      (fourierSineSum (fun n ↦ -(a n * ((n + 1 : ℝ) * Real.pi))) t) t := by
  have hu : Summable (fun n : ℕ ↦ |-(a n * ((n + 1 : ℝ) * Real.pi))|) :=
    (polyBound_summable (polyBound_mul_freq ha)).congr fun n ↦ (abs_neg _).symm
  have hg : ∀ (n : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ a n * Real.cos ((n + 1 : ℝ) * Real.pi * z))
        (-(a n * ((n + 1 : ℝ) * Real.pi)) * Real.sin ((n + 1 : ℝ) * Real.pi * y)) y := fun n y ↦ by
    convert (hasDerivAt_cos_freq ((n + 1 : ℝ) * Real.pi) y).const_mul (a n) using 1; ring
  have hg' : ∀ (n : ℕ) (y : ℝ),
      ‖-(a n * ((n + 1 : ℝ) * Real.pi)) * Real.sin ((n + 1 : ℝ) * Real.pi * y)‖ ≤
        |-(a n * ((n + 1 : ℝ) * Real.pi))| := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hg0 : Summable (fun n : ℕ ↦ a n * Real.cos ((n + 1 : ℝ) * Real.pi * 0)) :=
    (polyBound_summable ha).of_norm_bounded fun n ↦ by simp
  exact hasDerivAt_tsum hu hg hg' hg0 t

private lemma contDiff_two_fourierSineSum {a : ℕ → ℝ} (ha : PolyBound a) :
    ContDiff ℝ 2 (fourierSineSum a) := by
  let b : ℕ → ℝ := fun n ↦ a n * ((n + 1 : ℝ) * Real.pi)
  let c : ℕ → ℝ := fun n ↦ -(b n * ((n + 1 : ℝ) * Real.pi))
  have hb : PolyBound b := polyBound_mul_freq ha
  have hc : PolyBound c := by
    obtain ⟨C, hC0, m, hC⟩ := polyBound_mul_freq hb
    exact ⟨C, hC0, m, fun n ↦ by simpa [c, abs_neg] using hC n⟩
  have hd1 : deriv (fourierSineSum a) = fourierCosSum b :=
    funext fun t ↦ (hasDerivAt_fourierSineSum ha t).deriv
  have hd2 : deriv (fourierCosSum b) = fourierSineSum c :=
    funext fun t ↦ (hasDerivAt_fourierCosSum hb t).deriv
  have hcont_c : Continuous (fourierSineSum c) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_fourierSineSum hc t).continuousAt
  have hC1_cos : ContDiff ℝ 1 (fourierCosSum b) :=
    contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hasDerivAt_fourierCosSum hb t).differentiableAt, hd2 ▸ hcont_c⟩
  exact contDiff_succ_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_fourierSineSum ha t).differentiableAt, by simp, hd1 ▸ hC1_cos⟩

private lemma deriv_deriv_fourierSineSum {a : ℕ → ℝ} (ha : PolyBound a) (t : ℝ) :
    deriv (deriv (fourierSineSum a)) t =
      fourierSineSum (fun n ↦ -(a n * ((n + 1 : ℝ) * Real.pi) ^ 2)) t := by
  have hd1 : deriv (fourierSineSum a) =
      fourierCosSum (fun n ↦ a n * ((n + 1 : ℝ) * Real.pi)) :=
    funext fun x ↦ (hasDerivAt_fourierSineSum ha x).deriv
  rw [hd1, (hasDerivAt_fourierCosSum (polyBound_mul_freq ha) t).deriv]
  exact tsum_congr fun n ↦ by ring

private lemma integral_fourierSineSum_mul_sin {a : ℕ → ℝ} (ha : PolyBound a) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, fourierSineSum a t * Real.sin ((n + 1 : ℝ) * Real.pi * t) =
      (1 / 2 : ℝ) * a n := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun j t ↦
    a j * Real.sin ((j + 1 : ℝ) * Real.pi * t) * Real.sin ((n + 1 : ℝ) * Real.pi * t)
  have hF_int : ∀ j : ℕ, Integrable (F j) μ := fun j ↦
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
  have hF_norm : ∀ j : ℕ, ∫ t, ‖F j t‖ ∂μ ≤ |a j| := fun j ↦ by
    calc ∫ t, ‖F j t‖ ∂μ ≤ ∫ _, |a j| ∂μ :=
          integral_mono (hF_int j).norm (integrableOn_const (by simp)) fun t ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            calc |a j| * |Real.sin ((j + 1 : ℝ) * Real.pi * t)| *
                    |Real.sin ((n + 1 : ℝ) * Real.pi * t)|
                ≤ |a j| * 1 * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
                    (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
              _ = |a j| := by ring
      _ = |a j| := by simp [μ]
  have hF_sum : Summable (fun j : ℕ ↦ ∫ t, ‖F j t‖ ∂μ) :=
    (polyBound_summable ha).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
  rw [intervalIntegral.integral_of_le zero_le_one,
    show (fun t ↦ fourierSineSum a t * Real.sin ((n + 1 : ℝ) * Real.pi * t)) =
      fun t ↦ ∑' j : ℕ, F j t by ext t; simp [fourierSineSum, F, tsum_mul_right],
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single n]
  · have h0 := integral_sin_mode_mul_sin_mode n n
    rw [intervalIntegral.integral_of_le zero_le_one] at h0
    simp only [↓reduceIte] at h0
    have hFn : (fun t ↦ F n t) =
        fun t ↦ a n * (Real.sin ((n + 1 : ℝ) * Real.pi * t) *
          Real.sin ((n + 1 : ℝ) * Real.pi * t)) :=
      funext fun t ↦ by dsimp only [F]; ring
    rw [hFn, integral_const_mul, h0]; ring
  · intro j hjn
    have h0 := integral_sin_mode_mul_sin_mode j n
    rw [intervalIntegral.integral_of_le zero_le_one,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hjn h))] at h0
    have hFj : (fun t ↦ F j t) =
        fun t ↦ a j * (Real.sin ((j + 1 : ℝ) * Real.pi * t) *
          Real.sin ((n + 1 : ℝ) * Real.pi * t)) :=
      funext fun t ↦ by dsimp only [F]; ring
    rw [hFj, integral_const_mul, h0, mul_zero]

/-! ### Exact PDE solution, unified semi-discrete iteration, and Lyapunov bound -/

private noncomputable def pdeCoeff (s : ℝ) (n : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * s)

private noncomputable def discCoeff (τ : ℝ) (k n : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ (n + 1) * (1 - τ * ((n + 1 : ℝ) * Real.pi) ^ 2) ^ k

private noncomputable def chordPerturb (f : ℝ → ℝ) (t : ℝ) : ℝ³ :=
  (1 - t) • (stdBasisVec 0 : ℝ³) + t • (stdBasisVec 1 : ℝ³) + f t • (stdBasisVec 0 : ℝ³)

private noncomputable def blowupCurve (s : ℝ) : ℝ → ℝ³ :=
  chordPerturb (fourierSineSum (pdeCoeff s))

private noncomputable def discCurve (τ : ℝ) (k : ℕ) : ℝ → ℝ³ :=
  chordPerturb (fourierSineSum (discCoeff τ k))

private lemma polyBound_pdeCoeff {s : ℝ} (hs : 0 ≤ s) : PolyBound (pdeCoeff s) := by
  refine ⟨1, zero_le_one, 0, fun n ↦ ?_⟩
  have hexp_le : Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hs)
  simp only [pdeCoeff, pow_zero, mul_one, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hexp_le

private lemma polyBound_discCoeff (τ : ℝ) (k : ℕ) : PolyBound (discCoeff τ k) := by
  let B : ℝ := 1 + |τ| * Real.pi ^ 2
  refine ⟨B ^ k, pow_nonneg (by positivity) k, 2 * k, fun n ↦ ?_⟩
  have hn2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbase : |1 - τ * ((n + 1 : ℝ) * Real.pi) ^ 2| ≤ B * (n + 1 : ℝ) ^ 2 := by
    calc |1 - τ * ((n + 1 : ℝ) * Real.pi) ^ 2|
        ≤ |(1 : ℝ)| + |τ * ((n + 1 : ℝ) * Real.pi) ^ 2| := abs_sub _ _
      _ = 1 + |τ| * Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 := by
          rw [abs_one, abs_mul, abs_sq, mul_pow]; ring
      _ ≤ 1 * (n + 1 : ℝ) ^ 2 + |τ| * Real.pi ^ 2 * (n + 1 : ℝ) ^ 2 := by nlinarith
      _ = B * (n + 1 : ℝ) ^ 2 := by ring
  simp only [discCoeff, abs_mul, abs_pow]
  rw [abs_of_pos (by positivity)]
  calc (2⁻¹ : ℝ) ^ (n + 1) * |1 - τ * ((n + 1 : ℝ) * Real.pi) ^ 2| ^ k
      ≤ (2⁻¹ : ℝ) ^ (n + 1) * (B * (n + 1 : ℝ) ^ 2) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hbase k) (by positivity)
    _ = B ^ k * ((2⁻¹ : ℝ) ^ (n + 1) * (n + 1 : ℝ) ^ (2 * k)) := by rw [mul_pow, ← pow_mul]; ring

private lemma contDiff_two_chordPerturb {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (chordPerturb f) :=
  (((contDiff_const.sub contDiff_id).smul (contDiff_const (c := (stdBasisVec 0 : ℝ³)))).add
    (contDiff_id.smul (contDiff_const (c := (stdBasisVec 1 : ℝ³))))).add
    (hf.smul (contDiff_const (c := (stdBasisVec 0 : ℝ³))))

private lemma curveAccel_chordPerturb {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curveAccel (chordPerturb f) t = deriv (deriv f) t • (stdBasisVec 0 : ℝ³) := by
  rw [curveAccel_eq_deriv_deriv_of_contDiff ht (contDiff_two_chordPerturb hf)]
  have h1 : deriv (chordPerturb f) =
      fun x : ℝ ↦ (-1 : ℝ) • (stdBasisVec 0 : ℝ³) + (stdBasisVec 1 : ℝ³) +
        deriv f x • (stdBasisVec 0 : ℝ³) := by
    refine funext fun x ↦ ?_
    have hf_d : HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt
    have ha : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    exact (((ha.smul_const (stdBasisVec 0 : ℝ³)).add
      (by simpa using (hasDerivAt_id' x).smul_const (stdBasisVec 1 : ℝ³))).add
      (hf_d.smul_const (stdBasisVec 0 : ℝ³))).deriv
  rw [h1]
  have hf'_d : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((contDiff_succ_iff_deriv.mp hf).2.2.differentiable one_ne_zero t).hasDerivAt
  simpa using ((hf'_d.smul_const (stdBasisVec 0 : ℝ³)).const_add
    ((-1 : ℝ) • (stdBasisVec 0 : ℝ³) + (stdBasisVec 1 : ℝ³))).deriv

private lemma hasDerivAt_pdeCoeff_mul_sin (n : ℕ) (t y : ℝ) :
    HasDerivAt (fun z ↦ pdeCoeff z n * Real.sin ((n + 1 : ℝ) * Real.pi * t))
      (-(((n + 1 : ℝ) * Real.pi) ^ 2) * pdeCoeff y n *
        Real.sin ((n + 1 : ℝ) * Real.pi * t)) y := by
  have h1 : HasDerivAt (fun w : ℝ ↦ -(((n + 1 : ℝ) * Real.pi) ^ 2) * w)
      (-(((n + 1 : ℝ) * Real.pi) ^ 2)) y := by
    simpa using (hasDerivAt_id' y).const_mul (-(((n + 1 : ℝ) * Real.pi) ^ 2))
  have h2 := (h1.exp.const_mul ((2⁻¹ : ℝ) ^ (n + 1))).mul_const
    (Real.sin ((n + 1 : ℝ) * Real.pi * t))
  have hval : (2⁻¹ : ℝ) ^ (n + 1) *
      (Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * y) * -(((n + 1 : ℝ) * Real.pi) ^ 2)) *
      Real.sin ((n + 1 : ℝ) * Real.pi * t) =
      -(((n + 1 : ℝ) * Real.pi) ^ 2) * pdeCoeff y n *
        Real.sin ((n + 1 : ℝ) * Real.pi * t) := by
    dsimp only [pdeCoeff]; ring
  exact hval ▸ h2

private lemma hasDerivWithinAt_fourierSineSum_pdeCoeff (t : ℝ) {s : ℝ} (hs : s ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s' ↦ fourierSineSum (pdeCoeff s') t)
      (fourierSineSum (fun n ↦ -(((n + 1 : ℝ) * Real.pi) ^ 2) * pdeCoeff s n) t)
      (Set.Ici 0) s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [hasDerivWithinAt_iff_tendsto_slope,
      show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext x; simp [lt_iff_le_and_ne, ne_comm]]
    let g : ℝ → ℕ → ℝ := fun s' n ↦
      slope (fun u ↦ pdeCoeff u n * Real.sin ((n + 1 : ℝ) * Real.pi * t)) 0 s'
    let bound : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) * Real.pi) ^ 2
    have hsum_bound : Summable bound :=
      ((summable_half_pow_mul_nat_pow 2).const_smul (Real.pi ^ 2)).congr fun n ↦ by
        dsimp only [bound]; ring
    have hdom : ∀ᶠ s' in 𝓝[>] (0 : ℝ), ∀ n : ℕ, ‖g s' n‖ ≤ bound n := by
      filter_upwards [self_mem_nhdsWithin] with s' (hs' : 0 < s') n
      let c : ℝ := ((n + 1 : ℝ) * Real.pi) ^ 2
      have hexp_ge : Real.exp (-c * s') ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hs'.le)
      have hexp_le : 1 - c * s' ≤ Real.exp (-c * s') := by linarith [Real.add_one_le_exp (-c * s')]
      have hsl : |(Real.exp (-c * s') - 1) / s'| ≤ c := by
        rw [abs_div, abs_of_pos hs', div_le_iff₀ hs', abs_of_nonpos (sub_nonpos.mpr hexp_ge)]
        linarith
      have hg_eq : g s' n = (2⁻¹ : ℝ) ^ (n + 1) *
          ((Real.exp (-c * s') - 1) / s') * Real.sin ((n + 1 : ℝ) * Real.pi * t) := by
        simp [g, slope_def_field, pdeCoeff, c]; ring
      rw [Real.norm_eq_abs, hg_eq, abs_mul, abs_mul, abs_of_pos (by positivity)]
      calc (2⁻¹ : ℝ) ^ (n + 1) * |(Real.exp (-c * s') - 1) / s'| *
              |Real.sin ((n + 1 : ℝ) * Real.pi * t)|
          ≤ (2⁻¹ : ℝ) ^ (n + 1) * c * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsl (by positivity))
              (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = bound n := by dsimp only [bound, c]; ring
    have hlim : ∀ n : ℕ, Tendsto (fun s' ↦ g s' n) (𝓝[>] 0)
        (𝓝 (-(((n + 1 : ℝ) * Real.pi) ^ 2) * pdeCoeff 0 n *
          Real.sin ((n + 1 : ℝ) * Real.pi * t))) := fun n ↦
      (hasDerivAt_pdeCoeff_mul_sin n t 0).tendsto_slope.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ (hx : 0 < _) ↦ hx.ne')
    have hslope_eq : ∀ᶠ s' in 𝓝[>] (0 : ℝ),
        slope (fun u ↦ fourierSineSum (pdeCoeff u) t) 0 s' = ∑' n : ℕ, g s' n := by
      filter_upwards [self_mem_nhdsWithin] with s' (hs' : 0 < s')
      have hs1 := (polyBound_summable (polyBound_pdeCoeff hs'.le)).of_norm_bounded fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((n +
          1 : ℝ) * Real.pi * t))
      have hs0 := (polyBound_summable (polyBound_pdeCoeff le_rfl)).of_norm_bounded fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((n +
          1 : ℝ) * Real.pi * t))
      rw [slope_def_field, sub_zero, fourierSineSum, fourierSineSum,
        ← hs1.tsum_sub hs0, ← tsum_div_const]
      exact tsum_congr fun n ↦ by simp [g, slope_def_field]
    refine (tendsto_tsum_of_dominated_convergence hsum_bound hlim hdom).congr' ?_
    filter_upwards [hslope_eq] with s' hs'; exact hs'.symm
  · obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ > 0, δ < s := ⟨s / 2, half_pos hs_pos, half_lt_self hs_pos⟩
    let u : ℕ → ℝ := fun n ↦
      (2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) * Real.pi) ^ 2 *
        Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * δ)
    have hu : Summable u :=
      (((summable_half_pow_mul_nat_pow 2).const_smul (Real.pi ^ 2)).congr
        fun n ↦ by ring).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
        mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hδ_pos.le))
    have hg' : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioi δ →
        ‖-(((n + 1 : ℝ) * Real.pi) ^ 2) * pdeCoeff y n *
            Real.sin ((n + 1 : ℝ) * Real.pi * t)‖ ≤ u n := fun n y (hy : δ < y) ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (sq_pos_of_pos (mul_pos (Nat.cast_add_one_pos n) Real.pi_pos))]
      simp only [pdeCoeff, abs_mul, abs_of_pos (by positivity : 0 < (2⁻¹ : ℝ) ^ (n + 1)),
        abs_of_pos (Real.exp_pos _), u]
      have hexp : Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * y) ≤
          Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * δ) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((n + 1 : ℝ) * Real.pi)])
      calc ((n + 1 : ℝ) * Real.pi) ^ 2 *
              ((2⁻¹ : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * y)) *
              |Real.sin ((n + 1 : ℝ) * Real.pi * t)|
          ≤ ((n + 1 : ℝ) * Real.pi) ^ 2 *
              ((2⁻¹ : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * δ)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity))
              (sq_nonneg _)) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = u n := by simp [u]; ring
    have hg0 : Summable (fun n : ℕ ↦ pdeCoeff s n * Real.sin ((n + 1 : ℝ) * Real.pi * t)) :=
      (polyBound_summable (polyBound_pdeCoeff hs_pos.le)).of_norm_bounded fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((n +
          1 : ℝ) * Real.pi * t))
    exact (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
      (fun n y _ ↦ hasDerivAt_pdeCoeff_mul_sin n t y) hg' hδ_lt hg0 hδ_lt).hasDerivWithinAt

private lemma blowupCurve_isPdhgPdeSolution (ε α : ℝ) :
    IsPdhgPdeSolution planePhi ε α (stdBasisVec 0) (stdBasisVec 1)
      (Set.Ici 0) (fun _ _ ↦ 0) blowupCurve := by
  refine isPdhgPdeSolution_iff.mpr ⟨fun s _ ↦ ?_, fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
  · constructor
    · simp [blowupCurve, chordPerturb, fourierSineSum]
    · have hsin : ∀ n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi) = 0 := fun n ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)
      simp [blowupCurve, chordPerturb, fourierSineSum, hsin]
  · exact ⟨continuousOn_const, (contDiff_two_chordPerturb
      (contDiff_two_fourierSineSum (polyBound_pdeCoeff hs))).contDiffOn⟩
  · have hφ0 : planePhi (blowupCurve s t) = 0 := planePhi_chord_add_e0 t _
    refine ⟨by simpa [hφ0] using hasDerivWithinAt_const s (Set.Ici (0 : ℝ)) (0 : ℝ), ?_⟩
    rw [hφ0, blowupCurve,
      curveAccel_chordPerturb (contDiff_two_fourierSineSum (polyBound_pdeCoeff hs)) ht,
      deriv_deriv_fourierSineSum (polyBound_pdeCoeff hs) t]
    simp only [mul_zero, add_zero, zero_smul, sub_zero]
    have hd_s := ((hasDerivWithinAt_fourierSineSum_pdeCoeff t hs).smul_const
      (stdBasisVec 0 : ℝ³)).const_add ((1 - t) • (stdBasisVec 0 : ℝ³) + t • (stdBasisVec 1 : ℝ³))
    have hval : fourierSineSum (fun n ↦ -(((n + 1 : ℝ) * Real.pi) ^ 2) * pdeCoeff s n) t •
        (stdBasisVec 0 : ℝ³) =
        fourierSineSum (fun n ↦ -(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2)) t •
          (stdBasisVec 0 : ℝ³) :=
      congrArg (· • (stdBasisVec 0 : ℝ³)) (tsum_congr fun n ↦ by ring)
    exact hval ▸ hd_s

private lemma norm_fourierSineSum_pdeCoeff_accel_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    |fourierSineSum (fun n ↦ -(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2)) t| ≤
      Real.pi ^ 2 * (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ 2)) *
        Real.exp (-Real.pi ^ 2 * s) := by
  let A : ℝ := ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ 2)
  have hA_sum : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ 2)) :=
    summable_half_pow_mul_nat_pow 2
  have hp : PolyBound (fun n ↦ -(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2)) := by
    obtain ⟨C, hC0, m, hC⟩ := polyBound_mul_freq (polyBound_mul_freq (polyBound_pdeCoeff hs))
    refine ⟨C, hC0, m, fun n ↦ ?_⟩
    have hn := hC n; dsimp only at hn; rwa [abs_neg, sq, ← mul_assoc (pdeCoeff s n)]
  have hterm_sum : Summable
      (fun n : ℕ ↦ ‖-(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * t)‖) :=
    (polyBound_summable hp).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * t))
  have hdom : ∀ n : ℕ,
      ‖-(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * t)‖ ≤
        Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s) *
          ((2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ 2)) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp : Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * s) ≤ Real.exp (-Real.pi ^ 2 * s) := by
      refine Real.exp_le_exp.mpr ?_
      have hps : 0 ≤ Real.pi ^ 2 * s := mul_nonneg (sq_nonneg Real.pi) hs
      rw [mul_pow, neg_mul]; nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg ((n + 1 : ℝ) * Real.pi)), pdeCoeff, abs_mul,
      abs_of_pos (by positivity : 0 < (2⁻¹ : ℝ) ^ (n + 1)), abs_of_pos (Real.exp_pos _)]
    calc (2⁻¹ : ℝ) ^ (n + 1) * Real.exp (-(((n + 1 : ℝ) * Real.pi) ^ 2) * s) *
            ((n + 1 : ℝ) * Real.pi) ^ 2 * |Real.sin ((n + 1 : ℝ) * Real.pi * t)|
        ≤ (2⁻¹ : ℝ) ^ (n + 1) * Real.exp (-Real.pi ^ 2 * s) *
            ((n + 1 : ℝ) * Real.pi) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
            (sq_nonneg _)) (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s) *
            ((2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ 2)) := by ring
  calc |fourierSineSum (fun n ↦ -(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2)) t|
      ≤ ∑' n : ℕ, ‖-(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2) *
          Real.sin ((n + 1 : ℝ) * Real.pi * t)‖ := norm_tsum_le_tsum_norm hterm_sum
    _ ≤ ∑' n : ℕ, Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s) *
          ((2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ 2)) :=
        hterm_sum.tsum_le_tsum hdom (hA_sum.const_smul (Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * s)))
    _ = Real.pi ^ 2 * A * Real.exp (-Real.pi ^ 2 * s) := by rw [tsum_mul_left]; ring

private lemma blowupCurve_lyapunov_decay (ε α : ℝ) :
    ∃ C ≥ 0, ∀ μ ≥ 0, ∀ s ≥ 0,
      pdhgLyapunov planePhi ε α μ (fun _ ↦ 0) (blowupCurve s) ≤
        μ * C * Real.exp (-2 * Real.pi ^ 2 * s) := by
  let A : ℝ := ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ((n + 1 : ℝ) ^ 2)
  refine ⟨(Real.pi ^ 2 * A) ^ 2, sq_nonneg _, fun μ hμ s hs ↦ ?_⟩
  rw [pdhgLyapunov_def]
  have h1 : (∫ t in (0 : ℝ)..1, (-ε * 0 + planePhi (blowupCurve s t)) ^ 2) = 0 := by
    simp [blowupCurve, chordPerturb, planePhi_chord_add_e0]
  rw [h1, zero_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖curveAccel (blowupCurve s) t -
        ((1 - α * ε) * 0 + α * planePhi (blowupCurve s t)) •
          gradient planePhi (blowupCurve s t)‖ ^ 2 ≤
        (Real.pi ^ 2 * A) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * s) := fun t ht ↦ by
    have hφ0 : planePhi (blowupCurve s t) = 0 := planePhi_chord_add_e0 t _
    simp only [hφ0, mul_zero, add_zero, zero_smul, sub_zero]
    rw [blowupCurve,
      curveAccel_chordPerturb (contDiff_two_fourierSineSum (polyBound_pdeCoeff hs)) ht,
      deriv_deriv_fourierSineSum (polyBound_pdeCoeff hs) t, norm_smul, norm_stdBasisVec, mul_one,
      Real.norm_eq_abs]
    calc |fourierSineSum (fun n ↦ -(pdeCoeff s n * ((n + 1 : ℝ) * Real.pi) ^ 2)) t| ^ 2
        ≤ (Real.pi ^ 2 * A * Real.exp (-Real.pi ^ 2 * s)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (norm_fourierSineSum_pdeCoeff_accel_le hs t) 2
      _ = (Real.pi ^ 2 * A) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * s) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hcont : ContinuousOn (fun t : ℝ ↦
      ‖curveAccel (blowupCurve s) t -
        ((1 - α * ε) * 0 + α * planePhi (blowupCurve s t)) •
          gradient planePhi (blowupCurve s t)‖ ^ 2) (Set.Icc 0 1) :=
    ((continuousOn_curveAccel
      (contDiff_two_chordPerturb
        (contDiff_two_fourierSineSum (polyBound_pdeCoeff hs))).contDiffOn).sub
      (continuousOn_const (c := (0 : ℝ³)).congr fun t _ ↦ by
        have hφ0 : planePhi (blowupCurve s t) = 0 := planePhi_chord_add_e0 t _
        simp [hφ0])).norm.pow 2
  calc ∫ t in (0 : ℝ)..1,
        ‖curveAccel (blowupCurve s) t -
          ((1 - α * ε) * 0 + α * planePhi (blowupCurve s t)) •
            gradient planePhi (blowupCurve s t)‖ ^ 2
      ≤ ∫ _ in (0 : ℝ)..1, (Real.pi ^ 2 * A) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * s) :=
        intervalIntegral.integral_mono_on zero_le_one
          (hcont.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const hbound
    _ = (Real.pi ^ 2 * A) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * s) := by simp

private lemma pdhgIter_chordPerturb_eq (ε τLam τ ω : ℝ) (f : ℕ → ℝ → ℝ)
    (hfC2 : ∀ k, ContDiff ℝ 2 (f k))
    (hfStep : ∀ k t, f (k + 1) t = f k t + τ * deriv (deriv (f k)) t) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (pdhgIter planePhi ε τLam τ ω (fun _ ↦ 0, chordPerturb (f 0)) k).1 t = 0 ∧
        (pdhgIter planePhi ε τLam τ ω (fun _ ↦ 0, chordPerturb (f 0)) k).2 t =
          chordPerturb (f k) t := by
  induction k with
  | zero => intro t _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro t ht
    have hlam_k : (pdhgIter planePhi ε τLam τ ω (fun _ ↦ 0, chordPerturb (f 0)) k).1 t = 0 :=
      (ih t ht).1
    have hgam_k : (pdhgIter planePhi ε τLam τ ω (fun _ ↦ 0, chordPerturb (f 0)) k).2 t =
        chordPerturb (f k) t := (ih t ht).2
    have hφ_k : planePhi
        ((pdhgIter planePhi ε τLam τ ω (fun _ ↦ 0, chordPerturb (f 0)) k).2 t) = 0 := by
      rw [hgam_k]; exact planePhi_chord_add_e0 t _
    refine ⟨by simp [pdhgIter_succ, regDualStep_apply, hlam_k, hφ_k], ?_⟩
    simp only [pdhgIter_succ, pdhgStep_def, pdhgPrimalStep_apply, pdhgExtrapolatedDual_apply,
      extrapolatedDual_apply, regDualStep_apply, hlam_k, hφ_k]
    rw [hgam_k, curveAccel_congr_Icc (fun s hs ↦ (ih s hs).2) ht,
      curveAccel_chordPerturb (hfC2 k) ht]
    simp only [mul_zero, add_zero, sub_zero, zero_smul, chordPerturb, hfStep]
    rw [smul_neg, sub_neg_eq_add, smul_smul, add_assoc, add_right_inj, ← add_smul]

private lemma pdhgIter_blowupCurve_eq (ε τLam τ ω : ℝ) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (pdhgIter planePhi ε τLam τ ω (fun _ ↦ 0, blowupCurve 0) k).1 t = 0 ∧
        (pdhgIter planePhi ε τLam τ ω (fun _ ↦ 0, blowupCurve 0) k).2 t = discCurve τ k t := by
  have h0 : blowupCurve 0 = chordPerturb (fourierSineSum (discCoeff τ 0)) := by
    ext t; simp [blowupCurve, chordPerturb, fourierSineSum, pdeCoeff, discCoeff]
  rw [h0]
  refine pdhgIter_chordPerturb_eq ε τLam τ ω (fun j ↦ fourierSineSum (discCoeff τ j))
    (fun j ↦ contDiff_two_fourierSineSum (polyBound_discCoeff τ j)) (fun j t ↦ ?_) k
  rw [deriv_deriv_fourierSineSum (polyBound_discCoeff τ j) t, fourierSineSum, fourierSineSum,
    fourierSineSum, ← tsum_mul_left]
  have hs1 := (polyBound_summable (polyBound_discCoeff τ j)).of_norm_bounded fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * t))
  have hp2 : PolyBound (fun n ↦ τ * -(discCoeff τ j n * ((n + 1 : ℝ) * Real.pi) ^ 2)) := by
    obtain ⟨C, hC0, m, hC⟩ := polyBound_mul_freq (polyBound_mul_freq (polyBound_discCoeff τ j))
    refine ⟨|τ| * C, mul_nonneg (abs_nonneg _) hC0, m, fun n ↦ ?_⟩
    have hn := hC n; dsimp only at hn
    rw [abs_mul, abs_neg, sq, ← mul_assoc (discCoeff τ j n), mul_assoc |τ| C]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg τ)
  have hs2 : Summable (fun n : ℕ ↦
      ‖τ * -(discCoeff τ j n * ((n + 1 : ℝ) * Real.pi) ^ 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * t)‖) :=
    (polyBound_summable hp2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * t))
  simp_rw [← mul_assoc τ]
  rw [← hs1.tsum_add hs2.of_norm]
  exact tsum_congr fun n ↦ by simp only [discCoeff, pow_succ]; ring

/-! ### Elementary growth estimates, Fourier norm lower bounds, and main theorems -/

private lemma four_pow_ge_two_mul_add_one (n : ℕ) : 2 * n + 1 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    rw [pow_succ']; omega

private lemma blowup_mode_lower_bound {S M τ : ℝ} (hS : 0 < S) (hM : 0 < M)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hτS : Real.sqrt τ ≤ S / 6)
    (hτM : Real.pi * Real.sqrt τ < 1 / (M + 1)) :
    let k : ℕ := ⌊S / τ⌋₊
    let n : ℕ := ⌈2 / (Real.pi * Real.sqrt τ)⌉₊ + 1
    (k : ℝ) * τ ≤ S ∧
      M < (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ n *
        |(1 - τ * ((n : ℝ) * Real.pi) ^ 2) ^ k -
          Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * ((k : ℝ) * τ))| := by
  intro k n
  refine ⟨(le_div_iff₀ hτ0).mp (Nat.floor_le (div_nonneg hS.le hτ0.le)), ?_⟩
  have hsq_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have hsq_le_one : Real.sqrt τ ≤ 1 := by simpa using Real.sqrt_le_sqrt hτ1
  have hn_cast : (n : ℝ) = (⌈2 / (Real.pi * Real.sqrt τ)⌉₊ : ℝ) + 1 := by simp [n]
  have hn_gt : 2 / (Real.pi * Real.sqrt τ) < (n : ℝ) := by
    linarith [Nat.le_ceil (2 / (Real.pi * Real.sqrt τ))]
  have hn_le : (n : ℝ) ≤ 3 / Real.sqrt τ := by
    have hm_lt : (⌈2 / (Real.pi * Real.sqrt τ)⌉₊ : ℝ) < 2 / (Real.pi * Real.sqrt τ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hdiv : 2 / (Real.pi * Real.sqrt τ) ≤ 1 / Real.sqrt τ := by
      rw [div_le_div_iff₀ (mul_pos Real.pi_pos hsq_pos) hsq_pos]; nlinarith
    have hone : (1 : ℝ) ≤ 1 / Real.sqrt τ := (one_le_div hsq_pos).mpr hsq_le_one
    have h2div : 2 ≤ 2 / Real.sqrt τ := (le_div_iff₀ hsq_pos).mpr (by linarith)
    have h3eq : (3 : ℝ) / Real.sqrt τ = 1 / Real.sqrt τ + 2 / Real.sqrt τ := by ring
    linarith
  have hk_ge_2n : 2 * n ≤ k := by
    have hk_gt : S / τ - 1 < (k : ℝ) := Nat.sub_one_lt_floor (S / τ)
    have hSτ : 2 * (n : ℝ) ≤ S / τ := by
      rw [(Real.mul_self_sqrt hτ0.le).symm, ← div_div]
      calc 2 * (n : ℝ) ≤ 2 * (3 / Real.sqrt τ) := by linarith
        _ = 6 * (1 / Real.sqrt τ) := by ring
        _ ≤ (S / Real.sqrt τ) * (1 / Real.sqrt τ) :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ hsq_pos).mpr (by linarith)) (by positivity)
        _ = S / Real.sqrt τ / Real.sqrt τ := by ring
    exact Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith))
  have hbase3 : (3 : ℝ) ≤ |1 - τ * ((n : ℝ) * Real.pi) ^ 2| := by
    have hmul : 2 < (n : ℝ) * (Real.pi * Real.sqrt τ) :=
      (div_lt_iff₀ (mul_pos Real.pi_pos hsq_pos)).mp hn_gt
    have hsq : 4 < τ * ((n : ℝ) * Real.pi) ^ 2 := by
      have h1 : (2 : ℝ) ^ 2 < ((n : ℝ) * (Real.pi * Real.sqrt τ)) ^ 2 :=
        pow_lt_pow_left₀ hmul zero_le_two two_ne_zero
      have h2 : ((n : ℝ) * (Real.pi * Real.sqrt τ)) ^ 2 = τ * ((n : ℝ) * Real.pi) ^ 2 := by
        calc ((n : ℝ) * (Real.pi * Real.sqrt τ)) ^ 2
            = (Real.sqrt τ) ^ 2 * ((n : ℝ) * Real.pi) ^ 2 := by ring
          _ = τ * ((n : ℝ) * Real.pi) ^ 2 := by rw [Real.sq_sqrt hτ0.le]
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  have hpow3 : (4 : ℝ) ^ n * (2 : ℝ) ^ n ≤ |1 - τ * ((n : ℝ) * Real.pi) ^ 2| ^ k := by
    calc (4 : ℝ) ^ n * (2 : ℝ) ^ n = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ (9 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ = (3 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      _ ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk_ge_2n
      _ ≤ |1 - τ * ((n : ℝ) * Real.pi) ^ 2| ^ k := pow_le_pow_left₀ (by norm_num) hbase3 k
  have hexp_le : Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * ((k : ℝ) * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg k) hτ0.le))
  have h2n_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have habs_diff : ((4 : ℝ) ^ n - 1) * (2 : ℝ) ^ n ≤
      |(1 - τ * ((n : ℝ) * Real.pi) ^ 2) ^ k -
        Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * ((k : ℝ) * τ))| := by
    have htri := abs_sub_abs_le_abs_sub
      ((1 - τ * ((n : ℝ) * Real.pi) ^ 2) ^ k)
      (Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * ((k : ℝ) * τ)))
    rw [abs_pow, abs_of_pos (Real.exp_pos _)] at htri; nlinarith
  have hcancel : (4 : ℝ) ^ n - 1 ≤
      (2⁻¹ : ℝ) ^ n *
        |(1 - τ * ((n : ℝ) * Real.pi) ^ 2) ^ k -
          Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * ((k : ℝ) * τ))| := by
    calc (4 : ℝ) ^ n - 1
        = (2⁻¹ : ℝ) ^ n * (((4 : ℝ) ^ n - 1) * (2 : ℝ) ^ n) := by
          rw [← mul_assoc, mul_comm ((2⁻¹ : ℝ) ^ n), mul_assoc, ← mul_pow]; norm_num
      _ ≤ (2⁻¹ : ℝ) ^ n *
            |(1 - τ * ((n : ℝ) * Real.pi) ^ 2) ^ k -
              Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * ((k : ℝ) * τ))| :=
          mul_le_mul_of_nonneg_left habs_diff (by positivity)
  have h4n : (n : ℝ) ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ n - 1) := by
    have hnat : ((2 * n + 1 : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (four_pow_ge_two_mul_add_one n)
    push_cast at hnat; linarith
  have hn_M : M < (n : ℝ) := by
    have h1 : 2 * (M + 1) < 2 / (Real.pi * Real.sqrt τ) := by
      rw [lt_div_iff₀ (mul_pos Real.pi_pos hsq_pos)]
      have h2 := (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hτM; linarith
    linarith
  linarith

private lemma sq_integral_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  let I : ℝ := ∫ t in (0 : ℝ)..1, f t
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - I) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : ∀ t : ℝ, (f t - I) ^ 2 = f t ^ 2 - 2 * I * f t + I ^ 2 := fun _ ↦ by ring
  simp_rw [hexp] at hnonneg
  have h1 : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 1 := (hf.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t ↦ 2 * I * f t) volume 0 1 :=
    (continuous_const.mul hf).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, one_smul] at hnonneg
  change 0 ≤ (∫ t in (0 : ℝ)..1, f t ^ 2) - 2 * I * I + I ^ 2 at hnonneg
  change I ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2; linarith

private lemma fourier_mode_norm_lower_bounds {d : ℝ → ℝ³} {c : ℕ → ℝ} (hc : PolyBound c)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t = fourierSineSum c t • (stdBasisVec 0 : ℝ³))
    {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M)
    (hmode : M < (1 / 2 : ℝ) * |c (n - 1)|) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, M < ‖d t‖) ∧
      M < Real.sqrt (∫ t in (0 : ℝ)..1, ‖d t‖ ^ 2) := by
  have heq_fn : Set.EqOn
      (fun t ↦ ⟪d t, stdBasisVec 0⟫_ℝ * Real.sin ((n : ℝ) * Real.pi * t))
      (fun t ↦ fourierSineSum c t * Real.sin ((n : ℝ) * Real.pi * t))
      (Set.uIcc 0 1) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; simp [hd t ht]
  have hint := integral_fourierSineSum_mul_sin hc (n - 1)
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  simp_rw [hn_cast] at hint
  have hM_int : M < |∫ t in (0 : ℝ)..1,
      ⟪d t, stdBasisVec 0⟫_ℝ * Real.sin ((n : ℝ) * Real.pi * t)| := by
    rw [intervalIntegral.integral_congr heq_fn, hint, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact hmode
  have hpoint_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |⟪d t, stdBasisVec 0⟫_ℝ * Real.sin ((n : ℝ) * Real.pi * t)| ≤ ‖d t‖ := fun t _ ↦ by
    rw [abs_mul]
    calc |⟪d t, stdBasisVec 0⟫_ℝ| * |Real.sin ((n : ℝ) * Real.pi * t)|
        ≤ (‖d t‖ * ‖stdBasisVec 0‖) * 1 :=
          mul_le_mul (abs_real_inner_le_norm _ _) (Real.abs_sin_le_one _) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖d t‖ := by simp
  refine ⟨?_, ?_⟩
  · by_contra hno; push Not at hno
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (f := fun t ↦ ⟪d t, stdBasisVec 0⟫_ℝ * Real.sin ((n : ℝ) * Real.pi * t))
      fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
        exact (hpoint_le t (Set.Ioc_subset_Icc_self ht)).trans (hno t (Set.Ioc_subset_Icc_self ht))
    rw [Real.norm_eq_abs] at hle; linarith [show M * |1 - (0 : ℝ)| = M by norm_num]
  · have hf_cont : Continuous (fun t ↦ fourierSineSum c t * Real.sin ((n : ℝ) * Real.pi * t)) :=
      ((contDiff_two_fourierSineSum hc).continuous).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hcs := sq_integral_le_integral_sq hf_cont
    rw [← intervalIntegral.integral_congr heq_fn] at hcs
    have hae : ∀ᵐ t ∂volume.restrict (Set.uIoc (0 : ℝ) 1),
        ‖fourierSineSum c t‖ ^ 2 = ‖d t‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [hd t (Set.Ioc_subset_Icc_self ht), norm_smul, norm_stdBasisVec, mul_one]
    have heq2 : (∫ t in (0 : ℝ)..1,
        (fourierSineSum c t * Real.sin ((n : ℝ) * Real.pi * t)) ^ 2) ≤
        ∫ t in (0 : ℝ)..1, ‖d t‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one ((hf_cont.pow 2).intervalIntegrable 0 1)
        (((contDiff_two_fourierSineSum hc).continuous.norm.pow 2).intervalIntegrable 0 1
          |>.congr_ae hae) fun t ht ↦ by
        have h1 : |fourierSineSum c t * Real.sin ((n : ℝ) * Real.pi * t)| ≤ ‖d t‖ := by
          simpa [hd t ht] using hpoint_le t ht
        calc (fourierSineSum c t * Real.sin ((n : ℝ) * Real.pi * t)) ^ 2
            = |fourierSineSum c t * Real.sin ((n : ℝ) * Real.pi * t)| ^ 2 := (sq_abs _).symm
          _ ≤ ‖d t‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine Real.lt_sqrt_of_sq_lt ?_
    calc M ^ 2
        < |∫ t in (0 : ℝ)..1, ⟪d t, stdBasisVec 0⟫_ℝ * Real.sin ((n : ℝ) * Real.pi * t)| ^ 2 :=
          pow_lt_pow_left₀ hM_int hM.le two_ne_zero
      _ = (∫ t in (0 : ℝ)..1, ⟪d t, stdBasisVec 0⟫_ℝ * Real.sin ((n : ℝ) * Real.pi * t)) ^ 2 :=
          sq_abs _
      _ ≤ ∫ t in (0 : ℝ)..1, ‖d t‖ ^ 2 := hcs.trans heq2

/-- **Case-2 Refutation of Theorem 7 (`arXiv:2601.23244v1`, Section 3.4, `ll. 694–700`).**

On the horizontal plane $\varphi(x) = \langle e_2, x\rangle$ with endpoints $p = e_0$, $q = e_1$ and
real-analytic initial curve
$\gamma_0(t) = (1 - t)e_0 + t e_1 + (\sum_{n=1}^\infty 2^{-n}\sin(n\pi t))e_0$, all standing and
local hypotheses of Theorems 3, 5, and 7 hold, yet for every fixed time horizon $S > 0$ and every
threshold $M > 0$, both the uniform error and the $L^2([0, 1])$ error of the semi-discrete explicit
forward-Euler PDHG iterates exceed $M$ for all sufficiently small $\tau > 0$. -/
theorem theorem7_semidiscrete_blowup :
    let φ : ℝ³ → ℝ := fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ
    let p : ℝ³ := stdBasisVec 0
    let q : ℝ³ := stdBasisVec 1
    ∀ {ε ω S : ℝ}, 0 < ε → 0 < S →
      ∃ γ : ℝ → ℝ → ℝ³,
        IsLevelSetTubeRegular φ 1 1 ∧
        LipschitzWith 0 (gradient φ) ∧
        φ p = 0 ∧
        φ q = 0 ∧
        (∀ α, IsPdhgPdeSolution φ ε α p q (Set.Ici 0) (fun _ _ ↦ 0) γ) ∧
        (∀ s ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ closedTube φ 1) ∧
        (∀ α, 1 / 2 < α * ε → α * ε < 1 →
          ∃ C ≥ 0, ∀ μ ≥ 0, ∀ s ≥ 0,
            pdhgLyapunov φ ε α μ (fun _ ↦ 0) (γ s) ≤ μ * C * Real.exp (-2 * Real.pi ^ 2 * s)) ∧
        ∀ {M : ℝ}, 0 < M →
          ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
            let τLam := τ / (1 - ε * τ)
            1 + ε * τLam ≠ 0 ∧
            τ = τLam / (1 + ε * τLam) ∧
            ∃ k : ℕ, (k : ℝ) * τ ≤ S ∧
              (∃ t ∈ Set.Icc (0 : ℝ) 1,
                M < ‖(pdhgIter φ ε τLam τ ω (fun _ ↦ 0, γ 0) k).2 t - γ ((k : ℝ) * τ) t‖) ∧
              M < Real.sqrt (∫ t in (0 : ℝ)..1,
                ‖(pdhgIter φ ε τLam τ ω (fun _ ↦ 0, γ 0) k).2 t - γ ((k : ℝ) * τ) t‖ ^ 2) := by
  intro φ p q ε ω S hε hS
  dsimp only [φ, p, q]
  refine ⟨blowupCurve, isLevelSetTubeRegular_planePhi, lipschitzWith_gradient_planePhi,
    planePhi_stdBasisVec_zero, planePhi_stdBasisVec_one,
    fun α ↦ blowupCurve_isPdhgPdeSolution ε α,
    fun s _ t _ ↦ ?_,
    fun α _ _ ↦ blowupCurve_lyapunov_decay ε α,
    fun {M} hM ↦ ?_⟩
  · rw [mem_closedTube_iff]
    change |planePhi (blowupCurve s t)| ≤ 1
    rw [blowupCurve, chordPerturb, planePhi_chord_add_e0, abs_zero]; exact zero_le_one
  · let τ₀ : ℝ := min (1 / (2 * ε)) (min 1 (min ((S / 6) ^ 2) ((1 / (Real.pi * (M + 1))) ^ 2)))
    refine ⟨τ₀, lt_min (by positivity) (lt_min zero_lt_one (lt_min (sq_pos_of_pos (by positivity))
      (sq_pos_of_pos (by positivity)))), fun τ ⟨hτ_pos, hτ_lt⟩ ↦ ?_⟩
    have h1m : 0 < 1 - ε * τ := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * ε)).mp
        (lt_of_lt_of_le hτ_lt (min_le_left _ _))
      linarith
    let τLam : ℝ := τ / (1 - ε * τ)
    have heq : 1 + ε * τLam = 1 / (1 - ε * τ) := by
      dsimp only [τLam]; field_simp [h1m.ne']; ring
    refine ⟨by rw [heq]; exact div_ne_zero one_ne_zero h1m.ne',
      by rw [heq, div_div_div_cancel_right₀ h1m.ne', div_one], ?_⟩
    have hsqrt_S : Real.sqrt τ ≤ S / 6 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ S / 6)]
      exact Real.sqrt_le_sqrt (lt_of_lt_of_le hτ_lt
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hsqrt_M : Real.pi * Real.sqrt τ < 1 / (M + 1) := by
      have hlt : Real.sqrt τ < 1 / (Real.pi * (M + 1)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (Real.pi * (M + 1)))]
        exact Real.sqrt_lt_sqrt hτ_pos.le (lt_of_lt_of_le hτ_lt
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have h1 := (lt_div_iff₀ (mul_pos Real.pi_pos (by linarith : 0 < M + 1))).mp hlt
      exact (lt_div_iff₀ (by linarith : 0 < M + 1)).mpr (by linarith)
    obtain ⟨hkS, hmode⟩ := blowup_mode_lower_bound hS hM hτ_pos
      (lt_of_lt_of_le hτ_lt ((min_le_right _ _).trans (min_le_left _ _))).le hsqrt_S hsqrt_M
    set k : ℕ := ⌊S / τ⌋₊
    set n : ℕ := ⌈2 / (Real.pi * Real.sqrt τ)⌉₊ + 1
    refine ⟨k, hkS, ?_⟩
    let c : ℕ → ℝ := fun j ↦ discCoeff τ k j - pdeCoeff ((k : ℝ) * τ) j
    have hc_poly : PolyBound c := by
      obtain ⟨C₁, hC₁, m₁, hb₁⟩ := polyBound_discCoeff τ k
      obtain ⟨C₂, hC₂, m₂, hb₂⟩ := polyBound_pdeCoeff (mul_nonneg (Nat.cast_nonneg k) hτ_pos.le)
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max m₁ m₂, fun j ↦ ?_⟩
      have hj1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      calc |c j| ≤ |discCoeff τ k j| + |pdeCoeff ((k : ℝ) * τ) j| := abs_sub _ _
        _ ≤ C₁ * ((2⁻¹ : ℝ) ^ (j + 1) * (j + 1 : ℝ) ^ m₁) +
              C₂ * ((2⁻¹ : ℝ) ^ (j + 1) * (j + 1 : ℝ) ^ m₂) := add_le_add (hb₁ j) (hb₂ j)
        _ ≤ C₁ * ((2⁻¹ : ℝ) ^ (j + 1) * (j + 1 : ℝ) ^ max m₁ m₂) +
              C₂ * ((2⁻¹ : ℝ) ^ (j + 1) * (j + 1 : ℝ) ^ max m₁ m₂) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hj1 (le_max_left _ _)) (by positivity)) hC₁)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hj1 (le_max_right _ _)) (by positivity)) hC₂)
        _ = (C₁ + C₂) * ((2⁻¹ : ℝ) ^ (j + 1) * (j + 1 : ℝ) ^ max m₁ m₂) := by ring
    refine fourier_mode_norm_lower_bounds (n := n) hc_poly (fun t ht ↦ ?_) (Nat.succ_pos _) hM ?_
    · have hiter :
          (pdhgIter (fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ) ε (τ / (1 - ε * τ)) τ ω
            (fun _ ↦ 0, blowupCurve 0) k).2 t = discCurve τ k t :=
        (pdhgIter_blowupCurve_eq ε τLam τ ω k t ht).2
      rw [hiter]
      simp only [discCurve, blowupCurve, chordPerturb, c, fourierSineSum]
      have hs1 := (polyBound_summable (polyBound_discCoeff τ k)).of_norm_bounded fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((j +
          1 : ℝ) * Real.pi * t))
      have hs2 := (polyBound_summable
        (polyBound_pdeCoeff (mul_nonneg (Nat.cast_nonneg k) hτ_pos.le))).of_norm_bounded fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ((j +
          1 : ℝ) * Real.pi * t))
      have hvec : ∀ a b : ℝ,
          ((1 - t) • (stdBasisVec 0 : ℝ³) + t • (stdBasisVec 1 : ℝ³) + a • (stdBasisVec 0 : ℝ³)) -
            ((1 - t) • (stdBasisVec 0 : ℝ³) + t • (stdBasisVec 1 : ℝ³) + b • (stdBasisVec 0 : ℝ³)) =
            (a - b) • (stdBasisVec 0 : ℝ³) := fun _ _ ↦ by module
      rw [hvec, ← hs1.tsum_sub hs2]
      exact congrArg (· • (stdBasisVec 0 : ℝ³)) (tsum_congr fun j ↦ by ring)
    · have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_pos _)
      have hn_r : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
      have hcn : c (n - 1) = (2⁻¹ : ℝ) ^ n *
          ((1 - τ * ((n : ℝ) * Real.pi) ^ 2) ^ k -
            Real.exp (-(((n : ℝ) * Real.pi) ^ 2) * ((k : ℝ) * τ))) := by
        simp only [c, discCoeff, pdeCoeff, hn1, hn_r]; ring
      rw [hcn, abs_mul, abs_of_pos (by positivity : 0 < (2⁻¹ : ℝ) ^ n), ← mul_assoc]
      exact hmode

/-- Unconditional non-vacuity witness showing that all standing and local hypotheses of
`theorem7_semidiscrete_blowup` are jointly satisfiable at $\varepsilon = 1, \omega = 1, S = 1,
\alpha = 3/4$. -/
theorem theorem7_standing_hypotheses_nonvacuous :
    let φ : ℝ³ → ℝ := fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ
    let p : ℝ³ := stdBasisVec 0
    let q : ℝ³ := stdBasisVec 1
    ∃ γ : ℝ → ℝ → ℝ³,
      IsLevelSetTubeRegular φ 1 1 ∧
      LipschitzWith 0 (gradient φ) ∧
      φ p = 0 ∧
      φ q = 0 ∧
      IsPdhgPdeSolution φ 1 (3 / 4) p q (Set.Ici 0) (fun _ _ ↦ 0) γ ∧
      (∀ s ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ s t ∈ closedTube φ 1) ∧
      (1 / 2 : ℝ) < (3 / 4 : ℝ) * 1 ∧
      ((3 / 4 : ℝ) * 1) < 1 := by
  intro φ p q; dsimp only [φ, p, q]
  refine ⟨blowupCurve, isLevelSetTubeRegular_planePhi, lipschitzWith_gradient_planePhi,
    planePhi_stdBasisVec_zero, planePhi_stdBasisVec_one,
    blowupCurve_isPdhgPdeSolution 1 (3 / 4), fun s _ t _ ↦ ?_, by norm_num, by norm_num⟩
  rw [mem_closedTube_iff]
  change |planePhi (blowupCurve s t)| ≤ 1
  rw [blowupCurve, chordPerturb, planePhi_chord_add_e0, abs_zero]; exact zero_le_one

private lemma contDiff_two_singleMode (a : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ a * Real.sin (Real.pi * t)) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma deriv_deriv_singleMode (a t : ℝ) :
    deriv (deriv (fun x : ℝ ↦ a * Real.sin (Real.pi * x))) t =
      -(a * Real.pi ^ 2) * Real.sin (Real.pi * t) := by
  have hd1 : deriv (fun x : ℝ ↦ a * Real.sin (Real.pi * x)) =
      fun x : ℝ ↦ a * Real.pi * Real.cos (Real.pi * x) := by
    ext x; convert ((hasDerivAt_sin_freq Real.pi x).const_mul a).deriv using 1; ring
  rw [hd1]
  convert ((hasDerivAt_cos_freq Real.pi t).const_mul (a * Real.pi)).deriv using 1; ring

private lemma pow_sub_pow_le_mul_nat {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (k : ℕ) :
    b ^ k - a ^ k ≤ (b - a) * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbk : b ^ k ≤ 1 := pow_le_one₀ (ha.trans hab) hb1
    have hsub : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by
      rw [pow_succ', pow_succ']; ring
    have h1 : (b - a) * b ^ k ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hbk (sub_nonneg.mpr hab)
    have h2 : a * (b ^ k - a ^ k) ≤ a * ((b - a) * (k : ℝ)) := mul_le_mul_of_nonneg_left ih ha
    have h3 : a * ((b - a) * (k : ℝ)) ≤ 1 * ((b - a) * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (hab.trans hb1)
        (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg k))
    rw [hsub, Nat.cast_add, Nat.cast_one]; linarith

private lemma abs_one_sub_pow_sub_exp_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    |(1 - x) ^ k - Real.exp (-((k : ℝ) * x))| ≤ (k : ℝ) * x ^ 2 := by
  have h1mx_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1mx_le_exp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp_le_one : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
  have hpow_le : (1 - x) ^ k ≤ Real.exp (-((k : ℝ) * x)) := by
    calc (1 - x) ^ k ≤ (Real.exp (-x)) ^ k := pow_le_pow_left₀ h1mx_nonneg h1mx_le_exp k
      _ = Real.exp (-((k : ℝ) * x)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_sub_le : Real.exp (-x) - (1 - x) ≤ x ^ 2 := by
    have hx_pos : 0 < x + 1 := by linarith
    have hexp_inv : Real.exp (-x) ≤ (x + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp x])
    have hfrac : (x + 1)⁻¹ - (1 - x) = x ^ 2 / (x + 1) := by field_simp [hx_pos.ne']; ring
    have hdiv_le : x ^ 2 / (x + 1) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hpow_le), neg_sub,
    show -((k : ℝ) * x) = (k : ℝ) * (-x) by ring, Real.exp_nat_mul]
  calc (Real.exp (-x)) ^ k - (1 - x) ^ k
      ≤ (Real.exp (-x) - (1 - x)) * (k : ℝ) :=
        pow_sub_pow_le_mul_nat h1mx_nonneg h1mx_le_exp hexp_le_one k
    _ ≤ x ^ 2 * (k : ℝ) := mul_le_mul_of_nonneg_right hexp_sub_le (Nat.cast_nonneg k)
    _ = (k : ℝ) * x ^ 2 := mul_comm _ _

/-- **Sharp Positive Counterpart (Band-Limited Single-Mode Convergence).**

On the same horizontal plane $\varphi(x) = \langle e_2, x\rangle$ with endpoints $p = e_0$,
$q = e_1$, when the initial curve is restricted to a single spatial Fourier mode
$\gamma_0(t) = (1 - t)e_0 + t e_1 + c\sin(\pi t)e_0$, the exact high-resolution PDE solution is
$\gamma(s, t) = (1 - t)e_0 + t e_1 + c e^{-\pi^2 s}\sin(\pi t)e_0$ with $\lambda(s, t) = 0$, and
for every $\varepsilon > 0$, $\omega \in \mathbb{R}$, and $S > 0$, the semi-discrete explicit
forward-Euler PDHG iterates satisfy
$\max_{0 \le k \le S/\tau}\sup_{t \in [0, 1]} \|\gamma_k(t) - \gamma(k\tau, t)\| \to 0$ as
$\tau \to 0^+$ with $\tau_\lambda = \tau / (1 - \varepsilon\tau)$. -/
theorem bandLimited_planar_semidiscrete_convergence (c : ℝ) :
    let φ : ℝ³ → ℝ := fun x ↦ ⟪stdBasisVec 2, x⟫_ℝ
    let p : ℝ³ := stdBasisVec 0
    let q : ℝ³ := stdBasisVec 1
    let γ : ℝ → ℝ → ℝ³ := fun s t ↦
      (1 - t) • stdBasisVec 0 + t • stdBasisVec 1 +
        (c * Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * t)) • stdBasisVec 0
    ∀ {ε ω S : ℝ}, 0 < ε → 0 < S →
      (∀ α, IsPdhgPdeSolution φ ε α p q (Set.Ici 0) (fun _ _ ↦ 0) γ) ∧
      ∀ {δ : ℝ}, 0 < δ →
        ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀,
          let τLam := τ / (1 - ε * τ)
          ∀ k : ℕ, (k : ℝ) * τ ≤ S → ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖(pdhgIter φ ε τLam τ ω (fun _ ↦ 0, γ 0) k).2 t - γ ((k : ℝ) * τ) t‖ < δ := by
  intro φ p q γ ε ω S hε hS
  dsimp only [φ, p, q, γ]
  refine ⟨fun α ↦ isPdhgPdeSolution_iff.mpr ⟨fun s _ ↦ ⟨by simp, by simp [Real.sin_pi]⟩,
    fun s _ ↦ ⟨continuousOn_const,
      (contDiff_two_chordPerturb (contDiff_two_singleMode _)).contDiffOn⟩,
    fun s _ t ht ↦ ?_⟩, fun {δ} hδ ↦ ?_⟩
  · have hφ0 : ⟪stdBasisVec 2, (1 - t) • stdBasisVec 0 + t • stdBasisVec 1 +
        (c * Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * t)) • stdBasisVec 0⟫_ℝ = 0 :=
      planePhi_chord_add_e0 t _
    refine ⟨by simpa [hφ0] using hasDerivWithinAt_const s (Set.Ici (0 : ℝ)) (0 : ℝ), ?_⟩
    change HasDerivWithinAt (fun s' ↦ chordPerturb (fun x ↦
        c * Real.exp (-Real.pi ^ 2 * s') * Real.sin (Real.pi * x)) t)
      (curveAccel (chordPerturb (fun x ↦
        c * Real.exp (-Real.pi ^ 2 * s) * Real.sin (Real.pi * x))) t -
        ((1 - α * ε) * 0 + α * ⟪stdBasisVec 2, _⟫_ℝ) • gradient planePhi _) (Set.Ici 0) s
    rw [curveAccel_chordPerturb (contDiff_two_singleMode _) ht, deriv_deriv_singleMode, hφ0]
    simp only [mul_zero, add_zero, zero_smul, sub_zero]
    have h1 : HasDerivAt (fun w : ℝ ↦ -Real.pi ^ 2 * w) (-Real.pi ^ 2) s := by
      simpa using (hasDerivAt_id' s).const_mul (-Real.pi ^ 2)
    have hd_s : HasDerivAt (fun w : ℝ ↦ c * Real.exp (-Real.pi ^ 2 * w) * Real.sin (Real.pi * t))
        (-(c * Real.exp (-Real.pi ^ 2 * s) * Real.pi ^ 2) * Real.sin (Real.pi * t)) s := by
      convert ((h1.exp.const_mul c).mul_const (Real.sin (Real.pi * t))) using 1; ring
    exact ((hd_s.smul_const (stdBasisVec 0 : ℝ³)).const_add
      ((1 - t) • (stdBasisVec 0 : ℝ³) + t • (stdBasisVec 1 : ℝ³))).hasDerivWithinAt
  · let K : ℝ := (|c| + 1) * S * Real.pi ^ 4 + 1
    refine ⟨min (1 / (2 * ε)) (min (1 / Real.pi ^ 2) (δ / K)),
      lt_min (by positivity) (lt_min (by positivity) (by positivity)),
      fun τ ⟨hτ_pos, hτ_lt⟩ k hkS t ht ↦ ?_⟩
    let τLam : ℝ := τ / (1 - ε * τ)
    have hx1 : τ * Real.pi ^ 2 ≤ 1 := (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mp
      (lt_of_lt_of_le hτ_lt ((min_le_right _ _).trans (min_le_left _ _))).le
    have hτ_δ : τ < δ / K := lt_of_lt_of_le hτ_lt ((min_le_right _ _).trans (min_le_right _ _))
    have h0 : (fun t' : ℝ ↦ (1 - t') • (stdBasisVec 0 : ℝ³) + t' • (stdBasisVec 1 : ℝ³) +
        (c * Real.exp (-Real.pi ^ 2 * 0) * Real.sin (Real.pi * t')) • (stdBasisVec 0 : ℝ³)) =
        chordPerturb (fun t' ↦ c * (1 - τ * Real.pi ^ 2) ^ 0 * Real.sin (Real.pi * t')) := by
      ext t'; simp [chordPerturb]
    have hiter := (pdhgIter_chordPerturb_eq ε τLam τ ω
      (fun j t' ↦ c * (1 - τ * Real.pi ^ 2) ^ j * Real.sin (Real.pi * t'))
      (fun j ↦ contDiff_two_singleMode _)
      (fun j t' ↦ by rw [deriv_deriv_singleMode, pow_succ]; ring) k t ht).2
    rw [← h0] at hiter
    change ‖(pdhgIter planePhi ε τLam τ ω _ k).2 t -
      chordPerturb (fun t' ↦ c * Real.exp (-Real.pi ^ 2 * ((k : ℝ) * τ)) *
        Real.sin (Real.pi * t')) t‖ < δ
    rw [hiter]
    have hdiff : chordPerturb (fun t' ↦ c * (1 - τ * Real.pi ^ 2) ^ k * Real.sin (Real.pi * t')) t -
        chordPerturb (fun t' ↦ c * Real.exp (-Real.pi ^ 2 * ((k : ℝ) * τ)) *
          Real.sin (Real.pi * t')) t =
        (c * ((1 - τ * Real.pi ^ 2) ^ k - Real.exp (-Real.pi ^ 2 * ((k : ℝ) * τ))) *
          Real.sin (Real.pi * t)) • (stdBasisVec 0 : ℝ³) := by
      simp only [chordPerturb]; module
    rw [hdiff, norm_smul, norm_stdBasisVec, mul_one, Real.norm_eq_abs, abs_mul, abs_mul]
    have hpow := abs_one_sub_pow_sub_exp_le (by positivity) hx1 k
    rw [show -((k : ℝ) * (τ * Real.pi ^ 2)) = -Real.pi ^ 2 * ((k : ℝ) * τ) by ring] at hpow
    calc |c| * |(1 - τ * Real.pi ^ 2) ^ k - Real.exp (-Real.pi ^ 2 * ((k : ℝ) * τ))| *
            |Real.sin (Real.pi * t)|
        ≤ |c| * ((k : ℝ) * (τ * Real.pi ^ 2) ^ 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = |c| * ((k : ℝ) * τ) * Real.pi ^ 4 * τ := by ring
      _ ≤ (|c| + 1) * S * Real.pi ^ 4 * τ := by
          have : |c| * ((k : ℝ) * τ) ≤ (|c| + 1) * S := by
            nlinarith [abs_nonneg c, mul_nonneg (Nat.cast_nonneg k) hτ_pos.le]
          nlinarith [pow_nonneg Real.pi_pos.le 4, hτ_pos]
      _ < K * (δ / K) := by
          have h1 : (|c| + 1) * S * Real.pi ^ 4 * τ ≤ K * τ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hτ_pos.le
          have h2 : K * τ < K * (δ / K) := mul_lt_mul_of_pos_left hτ_δ (by positivity)
          linarith
      _ = δ := mul_div_cancel₀ δ (by positivity : K ≠ 0)

end Papers.arxiv_2601_23244
