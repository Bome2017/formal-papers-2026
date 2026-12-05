module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_13539.ZakTransformBase

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecialFunctions.Gaussian.Concentration

/-!
# Step 1: Analytic Unit-Norm Section `F^#` and Rank-1 Multiplier `A^#` (`arXiv:2608.13539`)

Formalization of Section 3.1 ("Step 1: Select analytic `F^#` and rank-1 `A^#`") of *HRT
counterexamples with exponential tails* (`arXiv:2608.13539`):

* `initWindow`: explicit smooth compactly supported window `f_0 ∈ C_c^∞(ℝ)` with pointwise
  unit-norm vector-Zak transform `‖𝒵₂ f_0(x, ω)‖ = 1` everywhere on `ℝ²`.
* `initWindowGauss` and `chiEps`: Gaussian smoothing `f_ε` of `f_0` and its entire vector-Zak
  extension `χ_ε : ℂ² → ℂ²`, together with direct uniform convergence `χ_ε → 𝒵₂ f_0` on `ℝ²`
  as `ε → 0⁺`.
* `rhoSharp`, `FSharpHolo`, `FSharp`: holomorphic normalization `F^#(z) = χ_ε(z) / s_ε(z)^{1/2}`
  on `Ω_{ρ^#}` giving a pointwise unit-norm strip-holomorphic section `F^# ∈ ℱ` with
  `F^#(z̄)^* F^#(z) = 1` on `Ω_{ρ^#}`.
* `ASharpHolo`, `ASharp`: rank-1 strip-holomorphic multiplier
  `A^#(z) = e^{2π i β z₁} F^#(z - τ) F^#(z̄)^*` solving `A^#(z) F^#(z) = e^{2π i β z₁} F^#(z - τ)`
  on `Ω_{ρ^#}`.

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`, Section 3.1):
* Smooth compactly supported unit-Zak window: `initWindow`, `norm_vectorZak_initWindow`.
* Gaussian smoothing and horizontal decay: `initWindowGauss`, `differentiable_initWindowGauss`,
  `norm_initWindowGauss_le`.
* Entire extension `χ_ε` and uniform convergence: `chiEps`, `differentiable_chiEps`,
  `tendsto_chiEps_realPt`.
* Holomorphic normalization and rank-1 multiplier: `rhoSharp`, `FSharpHolo`, `FSharp`,
  `ASharpHolo`, `ASharp`, `mulVec2_ASharpHolo_FSharpHolo`.

## Formalization Notes

None.
-/

public section
noncomputable section

set_option linter.style.longFile 1700

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_13539

/-! ### Smooth Compactly Supported Window with Unit-Norm Vector-Zak Transform -/

/-- Explicit smooth compactly supported window supported in `[0, 2]` whose vector-Zak transform
has unit Euclidean norm everywhere on `ℝ²`:
`f₀(t) = sin(π / 2 * ψ(t)) * cos(π / 2 * ψ(t - 1))`, where `ψ = Real.smoothTransition`. -/
def initWindow (t : ℝ) : ℂ :=
  ((Real.sin (Real.pi / 2 * Real.smoothTransition t) *
    Real.cos (Real.pi / 2 * Real.smoothTransition (t - 1)) : ℝ) : ℂ)

theorem initWindow_def :
    initWindow = fun t : ℝ ↦
      ((Real.sin (Real.pi / 2 * Real.smoothTransition t) *
        Real.cos (Real.pi / 2 * Real.smoothTransition (t - 1)) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem initWindow_apply (t : ℝ) :
    initWindow t =
      ((Real.sin (Real.pi / 2 * Real.smoothTransition t) *
        Real.cos (Real.pi / 2 * Real.smoothTransition (t - 1)) : ℝ) : ℂ) := by
  rfl

/-- `initWindow` vanishes for `t ≤ 0`. -/
theorem initWindow_of_nonpos {t : ℝ} (ht : t ≤ 0) : initWindow t = 0 := by
  rw [initWindow_apply, Real.smoothTransition.zero_of_nonpos ht, mul_zero, Real.sin_zero,
    zero_mul, Complex.ofReal_zero]

/-- `initWindow` vanishes for `2 ≤ t`. -/
theorem initWindow_of_two_le {t : ℝ} (ht : 2 ≤ t) : initWindow t = 0 := by
  rw [initWindow_apply, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
    mul_one, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero]

/-- Pointwise bound `‖initWindow t‖ ≤ 1` for all `t : ℝ`. -/
theorem norm_initWindow_le (t : ℝ) : ‖initWindow t‖ ≤ 1 := by
  rw [initWindow_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |Real.sin (Real.pi / 2 * Real.smoothTransition t)| *
        |Real.cos (Real.pi / 2 * Real.smoothTransition (t - 1))|
      ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `initWindow` is infinitely differentiable on `ℝ`. -/
theorem contDiff_initWindow : ContDiff ℝ (⊤ : ℕ∞) initWindow := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.sin (Real.pi / 2 * Real.smoothTransition t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul Real.smoothTransition.contDiff)
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ Real.cos (Real.pi / 2 * Real.smoothTransition (t - 1))) :=
    Real.contDiff_cos.comp
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  rw [initWindow_def]
  exact Complex.ofRealCLM.contDiff.comp (h1.mul h2)

/-- `initWindow` belongs to the Wiener shift space `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_initWindow : Gabor.MemWienerShiftSpace initWindow := by
  refine Gabor.memWienerShiftSpace_of_inv_one_add_sq
    contDiff_initWindow.continuous.aestronglyMeasurable (C := 5) (by norm_num) fun t ↦ ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [initWindow_of_nonpos ht0, norm_zero]; positivity
  · rcases le_or_gt 2 t with ht2 | ht2
    · rw [initWindow_of_two_le ht2, norm_zero]; positivity
    · refine (norm_initWindow_le t).trans ?_
      rw [le_div_iff₀ (by positivity), one_mul]
      nlinarith

/-- `initWindow` is globally Lipschitz on `ℝ`. -/
theorem exists_lipschitz_initWindow :
    ∃ L > 0, ∀ s t : ℝ, ‖initWindow s - initWindow t‖ ≤ L * |s - t| := by
  have hdiff : Differentiable ℝ initWindow := contDiff_initWindow.differentiable (by simp)
  have hcont : Continuous (deriv initWindow) := contDiff_initWindow.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 2) hcont.continuousOn
  refine ⟨max M 1, by positivity, fun s t ↦ ?_⟩
  have hbd : ∀ u : ℝ, ‖deriv initWindow u‖ ≤ max M 1 := fun u ↦ by
    rcases lt_or_ge u 0 with hu0 | hu0
    · have hev : initWindow =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hu0) fun v (hv : v < 0) ↦ initWindow_of_nonpos hv.le
      rw [hev.deriv_eq, deriv_const', norm_zero]; positivity
    · rcases lt_or_ge 2 u with hu2 | hu2
      · have hev : initWindow =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hu2)
            fun v (hv : 2 < v) ↦ initWindow_of_two_le hv.le
        rw [hev.deriv_eq, deriv_const', norm_zero]; positivity
      · exact (hM u ⟨hu0, hu2⟩).trans (le_max_left M 1)
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hdiff u) (fun u _ ↦ hbd u)
      (mem_univ t) (mem_univ s)

private lemma initWindow_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    initWindow x = ((Real.sin (Real.pi / 2 * Real.smoothTransition x) : ℝ) : ℂ) := by
  rw [initWindow_apply, Real.smoothTransition.zero_of_nonpos (show x - 1 ≤ 0 by linarith [hx.2]),
    mul_zero, Real.cos_zero, mul_one]

private lemma initWindow_add_one_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    initWindow (x + 1) = ((Real.cos (Real.pi / 2 * Real.smoothTransition x) : ℝ) : ℂ) := by
  rw [initWindow_apply, Real.smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith [hx.1]),
    mul_one, Real.sin_pi_div_two, one_mul, add_sub_cancel_right]

private lemma norm_vectorZak_sub_add_one_left (f₁ f₂ : ℝ → ℂ) (x ω : ℝ) :
    ‖vectorZak f₁ (x + 1) ω - vectorZak f₂ (x + 1) ω‖ =
      ‖vectorZak f₁ x ω - vectorZak f₂ x ω‖ := by
  have hmul_sub : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : EuclideanSpace ℂ (Fin 2)),
      mulVec2 M u - mulVec2 M v = mulVec2 M (u - v) := fun M u v ↦ by
    ext i; simp only [PiLp.sub_apply, mulVec2_apply, mul_sub, Finset.sum_sub_distrib]
  rw [vectorZak_add_one_left, vectorZak_add_one_left, ← smul_sub, hmul_sub, norm_smul]
  have hexp : ‖Complex.exp (Real.pi * Complex.I * (ω : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I * (ω : ℂ) = ((Real.pi * ω : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hZ : ‖mulVec2 pauliZ (vectorZak f₁ x ω - vectorZak f₂ x ω)‖ =
      ‖vectorZak f₁ x ω - vectorZak f₂ x ω‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mulVec2_pauliZ_zero,
      mulVec2_pauliZ_one, norm_neg]
  rw [hexp, one_mul, hZ]

private lemma norm_vectorZak_sub_add_int_left (f₁ f₂ : ℝ → ℂ) (n : ℤ) (x ω : ℝ) :
    ‖vectorZak f₁ (x + n) ω - vectorZak f₂ (x + n) ω‖ =
      ‖vectorZak f₁ x ω - vectorZak f₂ x ω‖ := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, norm_vectorZak_sub_add_one_left, ih]
  | pred k ih =>
    rw [show x + ((-k - 1 : ℤ) : ℝ) = (x - 1) + ((-k : ℤ) : ℝ) by push_cast; ring, ih]
    simpa only [sub_add_cancel] using (norm_vectorZak_sub_add_one_left f₁ f₂ (x - 1) ω).symm

/-- The vector-Zak transform of `initWindow` has unit Euclidean norm everywhere on `ℝ²`. -/
theorem norm_vectorZak_initWindow (x ω : ℝ) : ‖vectorZak initWindow x ω‖ = 1 := by
  have hIco : ∀ {y : ℝ}, y ∈ Set.Ico (0 : ℝ) 1 → ‖vectorZak initWindow y ω‖ = 1 := by
    intro y hy
    let s : ℂ := ((Real.sin (Real.pi / 2 * Real.smoothTransition y) : ℝ) : ℂ)
    let w : ℂ := ((Real.cos (Real.pi / 2 * Real.smoothTransition y) : ℝ) : ℂ) *
      Complex.exp (-(Real.pi * Complex.I * (ω : ℂ)))
    have hzak : ∀ (θ : ℝ) (c : ℂ),
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) = c →
        Gabor.zakTransform initWindow y θ =
          s + ((Real.cos (Real.pi / 2 * Real.smoothTransition y) : ℝ) : ℂ) * c := by
      intro θ c hc
      rw [Gabor.zakTransform_def]
      have hterm0 : ∀ k : ℤ, k ∉ ({0, -1} : Finset ℤ) →
          initWindow (y - k) * Complex.exp (2 * Real.pi * Complex.I * k * θ) = 0 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rcases lt_or_ge k 0 with hk_neg | hk_nonneg
        · have hk' : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
          rw [initWindow_of_two_le (by linarith [hy.1]), zero_mul]
        · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          rw [initWindow_of_nonpos (by linarith [hy.2]), zero_mul]
      rw [tsum_eq_sum hterm0, Finset.sum_pair (by decide)]
      simp only [Int.cast_zero, sub_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
        Int.cast_neg, Int.cast_one, sub_neg_eq_add, mul_neg, neg_mul]
      rw [initWindow_of_mem_Ico hy, initWindow_add_one_of_mem_Ico hy]
      dsimp only [s]
      rw [← hc]
    have hz0 : Gabor.zakTransform initWindow y (ω / 2) = s + w := by
      refine hzak (ω / 2) (Complex.exp (-(Real.pi * Complex.I * (ω : ℂ)))) ?_
      congr 1; push_cast; ring
    have hz1 : Gabor.zakTransform initWindow y ((ω + 1) / 2) = s - w := by
      have hexp1 : Complex.exp (-(2 * Real.pi * Complex.I * (((ω + 1) / 2 : ℝ) : ℂ))) =
          -Complex.exp (-(Real.pi * Complex.I * (ω : ℂ))) := by
        rw [show -(2 * Real.pi * Complex.I * (((ω + 1) / 2 : ℝ) : ℂ)) =
            -(Real.pi * Complex.I * (ω : ℂ)) + -(Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, show Complex.exp (-(Real.pi * Complex.I)) = -1 by
            rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]]
        ring
      rw [hzak ((ω + 1) / 2) _ hexp1]
      dsimp only [w]; ring
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vectorZak_apply_zero, vectorZak_apply_one,
      hz0, hz1, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num),
      parallelogram_law_with_norm ℝ s w]
    have hs2 : ‖s‖ ^ 2 = Real.sin (Real.pi / 2 * Real.smoothTransition y) ^ 2 := by
      dsimp only [s]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hw2 : ‖w‖ ^ 2 = Real.cos (Real.pi / 2 * Real.smoothTransition y) ^ 2 := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -(Real.pi * Complex.I * (ω : ℂ)) = ((-Real.pi * ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
    rw [hs2, hw2, Real.sin_sq_add_cos_sq]; norm_num
  have hsub : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  have hper := norm_vectorZak_sub_add_int_left initWindow 0 (⌊x⌋) (x - (⌊x⌋ : ℝ)) ω
  simp only [vectorZak_zero, sub_zero] at hper
  rw [show (x - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℝ) = x by ring] at hper
  rw [hper, hIco hsub]

/-! ### Gaussian Smoothing `f_ε` and Entire Extension `χ_ε` -/

/-- Gaussian smoothing `f_ε(z) = (4πε)^{-1/2} ∫_0^2 f_0(t) exp(-(z - t)^2 / (4ε)) dt` of
`initWindow`, entire for every `ε : ℝ`. -/
def initWindowGauss (ε : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (4 * Real.pi * ε) : ℝ)⁻¹ : ℂ) *
    ∫ t in (0 : ℝ)..2, initWindow t * Complex.exp (-((z - (t : ℂ)) ^ 2) / (4 * (ε : ℂ)))

theorem initWindowGauss_def (ε : ℝ) (z : ℂ) :
    initWindowGauss ε z = ((Real.sqrt (4 * Real.pi * ε) : ℝ)⁻¹ : ℂ) *
      ∫ t in (0 : ℝ)..2, initWindow t * Complex.exp (-((z - (t : ℂ)) ^ 2) / (4 * (ε : ℂ))) := by
  rfl

@[simp, grind =]
theorem initWindowGauss_apply (ε : ℝ) (z : ℂ) :
    initWindowGauss ε z = ((Real.sqrt (4 * Real.pi * ε) : ℝ)⁻¹ : ℂ) *
      ∫ t in (0 : ℝ)..2, initWindow t * Complex.exp (-((z - (t : ℂ)) ^ 2) / (4 * (ε : ℂ))) := by
  rfl

private lemma initWindowGauss_eq_cexp_neg_mul (ε : ℝ) (z : ℂ) :
    initWindowGauss ε z = ((Real.sqrt (4 * Real.pi * ε) : ℝ)⁻¹ : ℂ) *
      ∫ t in (0 : ℝ)..2,
        initWindow t * Complex.exp (-((4 * (ε : ℂ))⁻¹) * (z - (t : ℂ)) ^ 2) := by
  rw [initWindowGauss_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2; ring

private lemma differentiable_intervalIntegral_initWindow_cexp (c : ℂ) :
    Differentiable ℂ fun z : ℂ ↦
      ∫ t in (0 : ℝ)..2, initWindow t * Complex.exp (-c * (z - (t : ℂ)) ^ 2) := by
  let F : ℂ → ℝ → ℂ := fun z t ↦ initWindow t * Complex.exp (-c * (z - (t : ℂ)) ^ 2)
  let F' : ℂ → ℝ → ℂ := fun z t ↦
    initWindow t * (Complex.exp (-c * (z - (t : ℂ)) ^ 2) * (-c * (2 * (z - (t : ℂ)) ^ 1 * 1)))
  have hF_cont : ∀ z : ℂ, Continuous (F z) := fun z ↦
    contDiff_initWindow.continuous.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_const.sub Complex.continuous_ofReal).pow 2)))
  have hF'_cont : Continuous (fun p : ℂ × ℝ ↦ F' p.1 p.2) :=
    (contDiff_initWindow.continuous.comp continuous_snd).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd)).pow 2))).mul
        (continuous_const.mul ((continuous_const.mul
          ((continuous_fst.sub (Complex.continuous_ofReal.comp continuous_snd)).pow 1)).mul
          continuous_const)))
  intro z₀
  obtain ⟨B, hB⟩ := ((isCompact_closedBall z₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  have h_diff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (a := (0 : ℝ)) (b := 2) (μ := volume) (x₀ := z₀)
    (s := Metric.ball z₀ 1) (bound := fun _ ↦ B) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (hF_cont z).aestronglyMeasurable)
    ((hF_cont z₀).intervalIntegrable 0 2)
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun t ht z hz ↦ by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
      exact hB (z, t) ⟨Metric.ball_subset_closedBall hz, ht.1.le, ht.2⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ z _ ↦
      ((((hasDerivAt_id z).sub_const (t : ℂ)).pow 2).const_mul (-c)).cexp.const_mul
        (initWindow t))
  exact h_diff.2.differentiableAt

/-- `initWindowGauss ε` is an entire function `ℂ → ℂ` for every `ε : ℝ`. -/
theorem differentiable_initWindowGauss (ε : ℝ) : Differentiable ℂ (initWindowGauss ε) := by
  have heq : initWindowGauss ε = fun z ↦ ((Real.sqrt (4 * Real.pi * ε) : ℝ)⁻¹ : ℂ) *
      ∫ t in (0 : ℝ)..2,
        initWindow t * Complex.exp (-((4 * (ε : ℂ))⁻¹) * (z - (t : ℂ)) ^ 2) :=
    funext (initWindowGauss_eq_cexp_neg_mul ε)
  rw [heq]
  exact (differentiable_intervalIntegral_initWindow_cexp ((4 * (ε : ℂ))⁻¹)).const_mul _

private lemma norm_intervalIntegral_initWindow_cexp_le {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    {z : ℂ} (hz : ∀ y ∈ Set.Icc (0 : ℝ) 2, D ≤ |z.re - y|) :
    ‖∫ t in (0 : ℝ)..2, initWindow t * Complex.exp (-((c : ℂ)) * (z - (t : ℂ)) ^ 2)‖ ≤
      Real.exp (-c * (D ^ 2 - z.im ^ 2)) * 2 := by
  have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 2,
      ‖initWindow t * Complex.exp (-((c : ℂ)) * (z - (t : ℂ)) ^ 2)‖ ≤
        Real.exp (-c * (D ^ 2 - z.im ^ 2)) := by
    intro t ht
    have hD_le : D ^ 2 ≤ (z.re - t) ^ 2 := by
      rw [← sq_abs (z.re - t)]
      exact pow_le_pow_left₀ hD (hz t ⟨ht.1.le, ht.2⟩) 2
    have hre : (-((c : ℂ)) * (z - (t : ℂ)) ^ 2).re = -c * ((z.re - t) ^ 2 - z.im ^ 2) := by
      simp [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    rw [norm_mul, Complex.norm_exp, hre]
    calc ‖initWindow t‖ * Real.exp (-c * ((z.re - t) ^ 2 - z.im ^ 2))
        ≤ 1 * Real.exp (-c * (D ^ 2 - z.im ^ 2)) :=
          mul_le_mul (norm_initWindow_le t)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by linarith)))
            (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-c * (D ^ 2 - z.im ^ 2)) := one_mul _
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
    (C := Real.exp (-c * (D ^ 2 - z.im ^ 2)))
    (fun t ht ↦ hle t (by rwa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht))
  simpa only [sub_zero, abs_of_pos (two_pos : (0 : ℝ) < 2)] using hint

/-- Horizontal Gaussian decay estimate for `initWindowGauss ε` (`0 < ε`). -/
theorem norm_initWindowGauss_le {ε : ℝ} (hε : 0 < ε) {D : ℝ} (hD : 0 ≤ D) {z : ℂ}
    (hz : ∀ y ∈ Set.Icc (0 : ℝ) 2, D ≤ |z.re - y|) :
    ‖initWindowGauss ε z‖ ≤
      (Real.sqrt (4 * Real.pi * ε))⁻¹ * 2 *
        Real.exp (-(4 * ε)⁻¹ * (D ^ 2 - z.im ^ 2)) := by
  rw [initWindowGauss_eq_cexp_neg_mul, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hcast : (4 * (ε : ℂ))⁻¹ = (((4 * ε)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [hcast]
  have hbd := norm_intervalIntegral_initWindow_cexp_le (c := (4 * ε)⁻¹) (D := D)
    (by positivity) hD hz
  calc (Real.sqrt (4 * Real.pi * ε))⁻¹ *
        ‖∫ t in (0 : ℝ)..2,
          initWindow t * Complex.exp (-(((4 * ε)⁻¹ : ℝ) : ℂ) * (z - (t : ℂ)) ^ 2)‖
      ≤ (Real.sqrt (4 * Real.pi * ε))⁻¹ *
          (Real.exp (-(4 * ε)⁻¹ * (D ^ 2 - z.im ^ 2)) * 2) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (Real.sqrt (4 * Real.pi * ε))⁻¹ * 2 *
          Real.exp (-(4 * ε)⁻¹ * (D ^ 2 - z.im ^ 2)) := by ring

private lemma summable_exp_neg_mul_abs_int {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ ↦ Real.exp (-a * |(k : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) := by
    have hfun : (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-a)) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; ring_nf
    rw [hfun]
    exact summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  exact ⟨by simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat,
    by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat⟩

private lemma norm_initWindowGauss_sub_int_mul_cexp_le {ε : ℝ} (hε : 0 < ε) (z₀ : Fin 2 → ℂ) :
    ∃ M : ℤ → ℝ, Summable M ∧
      ∀ (i : Fin 2) (k : ℤ) (z : Fin 2 → ℂ), z ∈ Metric.ball z₀ 1 →
        ‖initWindowGauss ε (z 0 - (k : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (k : ℂ) *
            (if i = 0 then z 1 else z 1 + 1))‖ ≤ M k := by
  let R₀ : ℝ := |(z₀ 0).re| + 1; let im₀ : ℝ := |(z₀ 0).im| + 1; let ρ₀ : ℝ := |(z₀ 1).im| + 1
  let c : ℝ := (8 * ε)⁻¹; let b : ℝ := Real.pi * ρ₀
  let Ctot : ℝ := (Real.sqrt (4 * Real.pi * ε))⁻¹ * 2 *
    Real.exp ((4 * ε)⁻¹ * ((R₀ + 2) ^ 2 + im₀ ^ 2) + (b + 1) ^ 2 / (4 * c))
  refine ⟨fun k ↦ Ctot * Real.exp (-|(k : ℝ)|),
    (summable_exp_neg_mul_abs_int zero_lt_one |>.congr fun k ↦ by simp).mul_left Ctot,
    fun i k z hz ↦ ?_⟩
  have hn0 : ‖z 0 - z₀ 0‖ ≤ 1 :=
    ((norm_le_pi_norm (z - z₀) 0).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)).le
  have hn1 : ‖z 1 - z₀ 1‖ ≤ 1 :=
    ((norm_le_pi_norm (z - z₀) 1).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)).le
  have hre0 : |(z 0).re| ≤ R₀ := by
    have := (Complex.abs_re_le_norm (z 0 - z₀ 0)).trans hn0
    rw [Complex.sub_re] at this; linarith [abs_sub_abs_le_abs_sub (z 0).re (z₀ 0).re]
  have him0 : |(z 0).im| ≤ im₀ := by
    have := (Complex.abs_im_le_norm (z 0 - z₀ 0)).trans hn0
    rw [Complex.sub_im] at this; linarith [abs_sub_abs_le_abs_sub (z 0).im (z₀ 0).im]
  have him1 : |(z 1).im| ≤ ρ₀ := by
    have := (Complex.abs_im_le_norm (z 1 - z₀ 1)).trans hn1
    rw [Complex.sub_im] at this; linarith [abs_sub_abs_le_abs_sub (z 1).im (z₀ 1).im]
  let D : ℝ := max 0 (|(k : ℝ)| - (R₀ + 2))
  have hDy : ∀ y ∈ Set.Icc (0 : ℝ) 2, D ≤ |(z 0 - (k : ℂ)).re - y| := fun y hy ↦ by
    refine max_le (abs_nonneg _) ?_
    rw [Complex.sub_re, Complex.intCast_re]
    have hyabs : |y| ≤ 2 := by rw [abs_of_nonneg hy.1]; exact hy.2
    have htri : |(k : ℝ)| ≤ |(z 0).re - (k : ℝ) - y| + |(z 0).re - y| := by
      calc |(k : ℝ)| = |(z 0).re - y - ((z 0).re - (k : ℝ) - y)| := by ring_nf
        _ ≤ |(z 0).re - y| + |(z 0).re - (k : ℝ) - y| := abs_sub _ _
        _ = |(z 0).re - (k : ℝ) - y| + |(z 0).re - y| := add_comm _ _
    linarith [abs_sub (z 0).re y]
  have hgauss := norm_initWindowGauss_le hε (le_max_left 0 _) hDy
  have him_sq : (z 0 - (k : ℂ)).im ^ 2 ≤ im₀ ^ 2 := by
    rw [Complex.sub_im, Complex.intCast_im, sub_zero, ← sq_abs (z 0).im]
    exact pow_le_pow_left₀ (abs_nonneg _) him0 2
  have hD_sq : (k : ℝ) ^ 2 / 2 - (R₀ + 2) ^ 2 ≤ D ^ 2 := by
    dsimp only [D]
    rcases le_total |(k : ℝ)| (R₀ + 2) with hk | hk
    · rw [max_eq_left (sub_nonpos.mpr hk), zero_pow two_ne_zero, ← sq_abs (k : ℝ)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg (k : ℝ)) hk 2, sq_nonneg (R₀ + 2)]
    · rw [max_eq_right (sub_nonneg.mpr hk), ← sq_abs (k : ℝ)]
      nlinarith [sq_nonneg (|(k : ℝ)| - 2 * (R₀ + 2))]
  have hexp_norm :
      ‖Complex.exp (Real.pi * Complex.I * (k : ℂ) *
        (if i = 0 then z 1 else z 1 + 1))‖ ≤ Real.exp (b * |(k : ℝ)|) := by
    rw [Complex.norm_exp, Real.exp_le_exp,
      show (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1)).re =
        -Real.pi * (k : ℝ) * (z 1).im by split_ifs <;> simp [Complex.mul_re]]
    calc -Real.pi * (k : ℝ) * (z 1).im
        ≤ Real.pi * |(k : ℝ)| * |(z 1).im| := by
          simpa [abs_mul, abs_neg, abs_of_pos Real.pi_pos] using
            le_abs_self (-Real.pi * (k : ℝ) * (z 1).im)
      _ ≤ Real.pi * |(k : ℝ)| * ρ₀ := by gcongr
      _ = b * |(k : ℝ)| := by dsimp only [b]; ring
  have hcomplete : -c * (k : ℝ) ^ 2 + b * |(k : ℝ)| ≤ (b + 1) ^ 2 / (4 * c) - |(k : ℝ)| := by
    have hc : 0 < c := by dsimp only [c]; positivity
    have hsq : 0 ≤ c * (|(k : ℝ)| - (b + 1) / (2 * c)) ^ 2 := by positivity
    rw [sub_sq, sq_abs (k : ℝ)] at hsq
    have : c * (k : ℝ) ^ 2 - (b + 1) * |(k : ℝ)| + (b + 1) ^ 2 / (4 * c) =
        c * ((k : ℝ) ^ 2 - 2 * |(k : ℝ)| * ((b + 1) / (2 * c)) + ((b + 1) / (2 * c)) ^ 2) := by
      field_simp [hc.ne']; ring
    linarith [this]
  have hexp_bd : -(4 * ε)⁻¹ * (D ^ 2 - (z 0 - (k : ℂ)).im ^ 2) + b * |(k : ℝ)| ≤
      ((4 * ε)⁻¹ * ((R₀ + 2) ^ 2 + im₀ ^ 2) + (b + 1) ^ 2 / (4 * c)) + (-|(k : ℝ)|) := by
    have h1 : (4 * ε)⁻¹ * ((k : ℝ) ^ 2 / 2 - (R₀ + 2) ^ 2 - im₀ ^ 2) ≤
        (4 * ε)⁻¹ * (D ^ 2 - (z 0 - (k : ℂ)).im ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hhalf : (4 * ε)⁻¹ * ((k : ℝ) ^ 2 / 2 - (R₀ + 2) ^ 2 - im₀ ^ 2) =
        c * (k : ℝ) ^ 2 - (4 * ε)⁻¹ * ((R₀ + 2) ^ 2 + im₀ ^ 2) := by dsimp only [c]; ring
    linarith
  rw [norm_mul]
  calc ‖initWindowGauss ε (z 0 - (k : ℂ))‖ *
        ‖Complex.exp (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1))‖
      ≤ ((Real.sqrt (4 * Real.pi * ε))⁻¹ * 2 *
          Real.exp (-(4 * ε)⁻¹ * (D ^ 2 - (z 0 - (k : ℂ)).im ^ 2))) *
          Real.exp (b * |(k : ℝ)|) := mul_le_mul hgauss hexp_norm (norm_nonneg _) (by positivity)
    _ = (Real.sqrt (4 * Real.pi * ε))⁻¹ * 2 *
          Real.exp (-(4 * ε)⁻¹ * (D ^ 2 - (z 0 - (k : ℂ)).im ^ 2) + b * |(k : ℝ)|) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (Real.sqrt (4 * Real.pi * ε))⁻¹ * 2 *
          Real.exp (((4 * ε)⁻¹ * ((R₀ + 2) ^ 2 + im₀ ^ 2) + (b + 1) ^ 2 / (4 * c)) +
            (-|(k : ℝ)|)) := by gcongr
    _ = Ctot * Real.exp (-|(k : ℝ)|) := by dsimp only [Ctot]; rw [Real.exp_add]; ring

/-- Complexified vector-Zak transform `χ_ε(z)` of the Gaussian-smoothed window `f_ε`. -/
def chiEps (ε : ℝ) (z : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      ∑' k : ℤ, initWindowGauss ε (z 0 - (k : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1))

theorem chiEps_def (ε : ℝ) (z : Fin 2 → ℂ) :
    chiEps ε z = (EuclideanSpace.equiv (Fin 2) ℂ).symm fun i ↦
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ∑' k : ℤ, initWindowGauss ε (z 0 - (k : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1)) := by
  rfl

@[simp, grind =]
theorem chiEps_apply (ε : ℝ) (z : Fin 2 → ℂ) (i : Fin 2) :
    chiEps ε z i = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      ∑' k : ℤ, initWindowGauss ε (z 0 - (k : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1)) := by
  rfl

/-- For `0 < ε`, the defining series of `chiEps ε z` is summable at every `z ∈ ℂ²`. -/
theorem summable_chiEpsTerm {ε : ℝ} (hε : 0 < ε) (z : Fin 2 → ℂ) (i : Fin 2) :
    Summable fun k : ℤ ↦ initWindowGauss ε (z 0 - (k : ℂ)) *
      Complex.exp (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1)) := by
  obtain ⟨M, hM, hbd⟩ := norm_initWindowGauss_sub_int_mul_cexp_le hε z
  exact Summable.of_norm_bounded hM fun k ↦ hbd i k z (Metric.mem_ball_self one_pos)

/-- For `0 < ε`, `chiEps ε` is an entire map `ℂ² → ℂ²`. -/
theorem differentiable_chiEps {ε : ℝ} (hε : 0 < ε) : Differentiable ℂ (chiEps ε) := by
  let e : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.toContinuousLinearMap
  have heq : chiEps ε = fun z ↦ e fun i ↦
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ∑' k : ℤ, initWindowGauss ε (z 0 - (k : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1)) := by
    ext z i; rfl
  rw [heq]
  refine e.differentiable.comp (differentiable_pi.mpr fun i ↦ Differentiable.const_mul ?_ _)
  intro z₀
  obtain ⟨M, hM, hbd⟩ := norm_initWindowGauss_sub_int_mul_cexp_le hε z₀
  let f : ℤ → (Fin 2 → ℂ) → ℂ := fun k z ↦ initWindowGauss ε (z 0 - (k : ℂ)) *
    Complex.exp (Real.pi * Complex.I * (k : ℂ) * (if i = 0 then z 1 else z 1 + 1))
  have htend : TendstoUniformlyOn (fun t : Finset ℤ ↦ fun z ↦ ∑ k ∈ t, f k z)
      (fun z ↦ ∑' k : ℤ, f k z) atTop (Metric.ball z₀ 1) :=
    tendstoUniformlyOn_tsum hM fun k z hz ↦ hbd i k z hz
  have hterm : ∀ k : ℤ, Differentiable ℂ (f k) := fun k ↦
    ((differentiable_initWindowGauss ε).comp
      ((differentiable_apply 0).sub (differentiable_const _))).mul
      (Differentiable.cexp ((differentiable_const _).mul (by
        split_ifs
        · exact differentiable_apply 1
        · exact (differentiable_apply 1).add (differentiable_const _))))
  exact (htend.differentiableOn
    (Eventually.of_forall fun t ↦ DifferentiableOn.fun_sum fun k _ ↦ (hterm k).differentiableOn)
    Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds z₀ one_pos)

/-- Complexified quasi-periodicity of `chiEps ε` under unit shifts in the first coordinate. -/
theorem chiEps_add_single_zero {ε : ℝ} (_hε : 0 < ε) (z : Fin 2 → ℂ) :
    chiEps ε (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (chiEps ε z) := by
  have hshift : ∀ w : ℂ, (∑' k : ℤ, initWindowGauss ε (z 0 + 1 - (k : ℂ)) *
        Complex.exp (Real.pi * Complex.I * (k : ℂ) * w)) =
      Complex.exp (Real.pi * Complex.I * w) *
        (∑' k : ℤ, initWindowGauss ε (z 0 - (k : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (k : ℂ) * w)) := fun w ↦ by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    rw [show z 0 + 1 - ((k : ℂ) + 1) = z 0 - (k : ℂ) by ring,
      show Real.pi * Complex.I * ((k : ℂ) + 1) * w =
        Real.pi * Complex.I * w + Real.pi * Complex.I * (k : ℂ) * w by ring, Complex.exp_add]
    ring
  ext i; fin_cases i
  · change chiEps ε (z + Pi.single 0 1) 0 =
      Complex.exp (Real.pi * Complex.I * z 1) * mulVec2 pauliZ (chiEps ε z) 0
    rw [mulVec2_pauliZ_zero, chiEps_apply, chiEps_apply]
    simp only [Pi.add_apply, Pi.single_eq_same, Fin.isValue, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, add_zero, ↓reduceIte, hshift]
    ring
  · change chiEps ε (z + Pi.single 0 1) 1 =
      Complex.exp (Real.pi * Complex.I * z 1) * mulVec2 pauliZ (chiEps ε z) 1
    rw [mulVec2_pauliZ_one, chiEps_apply, chiEps_apply]
    simp only [Pi.add_apply, Pi.single_eq_same, Fin.isValue, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, add_zero, ↓reduceIte, hshift]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I]
    ring

/-- Complexified quasi-periodicity of `chiEps ε` under unit shifts in the second coordinate. -/
theorem chiEps_add_single_one (ε : ℝ) (z : Fin 2 → ℂ) :
    chiEps ε (z + Pi.single 1 1) = mulVec2 pauliX (chiEps ε z) := by
  ext i; fin_cases i
  · change chiEps ε (z + Pi.single 1 1) 0 = mulVec2 pauliX (chiEps ε z) 0
    rw [mulVec2_pauliX_zero, chiEps_apply, chiEps_apply]
    simp only [Pi.add_apply, Pi.single_eq_same, Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, add_zero, ↓reduceIte, one_ne_zero]
  · change chiEps ε (z + Pi.single 1 1) 1 = mulVec2 pauliX (chiEps ε z) 1
    rw [mulVec2_pauliX_one, chiEps_apply, chiEps_apply]
    simp only [Pi.add_apply, Pi.single_eq_same, Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, add_zero, one_ne_zero, ↓reduceIte]
    congr 1; refine tsum_congr fun k ↦ ?_; congr 1
    rw [show Real.pi * Complex.I * (k : ℂ) * (z 1 + 1 + 1) =
        Real.pi * Complex.I * (k : ℂ) * z 1 + (k : ℤ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- On real points `realPt x ω`, `chiEps ε` equals the vector-Zak transform of
`t ↦ initWindowGauss ε t`. -/
theorem chiEps_realPt (ε x ω : ℝ) :
    chiEps ε (realPt x ω) = vectorZak (fun t ↦ initWindowGauss ε (t : ℂ)) x ω := by
  ext i
  change chiEps ε (realPt x ω) i = vectorZak (fun t ↦ initWindowGauss ε (t : ℂ)) x ω i
  rw [chiEps_apply, vectorZak_apply]
  simp_rw [Gabor.zakTransform_def, realPt_zero, realPt_one]; split_ifs <;>
  · congr 1; refine tsum_congr fun k ↦ ?_
    congr 1; · push_cast; rfl
    · congr 1; push_cast; ring

/-! ### Uniform Convergence `chiEps ε → vectorZak initWindow` on `ℝ²` as `ε → 0⁺` -/

private lemma sqrt_four_pi_mul {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (4 * Real.pi * ε) = 2 * Real.sqrt ε * Real.sqrt Real.pi := by
  have h1 : 4 * Real.pi * ε = (2 * Real.sqrt ε) ^ 2 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt hε]; ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma initWindowGauss_ofReal_eq_conv {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    initWindowGauss ε (u : ℂ) =
      ∫ s : ℝ, initWindow (u - s) *
        ((Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) s : ℝ) : ℂ) := by
  have hker : ∀ y : ℝ,
      ((Real.sqrt (4 * Real.pi * ε) : ℝ)⁻¹ : ℂ) *
          (initWindow y * Complex.exp (-(((u : ℂ) - (y : ℂ)) ^ 2) / (4 * (ε : ℂ)))) =
        initWindow y * ((Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) (u - y) : ℝ) : ℂ) := by
    intro y
    rw [Real.gaussianDensity_def]
    have hsc : (2 * Real.sqrt ε)⁻¹ * (Real.sqrt Real.pi)⁻¹ =
        (Real.sqrt (4 * Real.pi * ε))⁻¹ := by
      rw [sqrt_four_pi_mul hε.le, mul_inv, mul_inv]; ring
    have hexp : Complex.exp (-((u : ℂ) - (y : ℂ)) ^ 2 / (4 * (ε : ℂ))) =
        ((Real.exp (-((2 * Real.sqrt ε)⁻¹ * (u - y)) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hr : -((2 * Real.sqrt ε)⁻¹ * (u - y)) ^ 2 = -(u - y) ^ 2 / (4 * ε) := by
        rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hε.le]; ring
      rw [hr]; push_cast; ring
    rw [hexp, show ((Real.sqrt (4 * Real.pi * ε) : ℝ)⁻¹ : ℂ) =
        (((2 * Real.sqrt ε)⁻¹ * (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) by
      exact_mod_cast hsc.symm]
    push_cast; ring
  have h1 : initWindowGauss ε (u : ℂ) =
      ∫ y in (0 : ℝ)..2, initWindow y *
        ((Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) (u - y) : ℝ) : ℂ) := by
    rw [initWindowGauss_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ hker y
  have h2 : ∫ y in (0 : ℝ)..2, initWindow y *
        ((Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) (u - y) : ℝ) : ℂ) =
      ∫ y : ℝ, initWindow y *
        ((Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) (u - y) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp only [Set.mem_Ioc, not_and, not_le] at hy
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [initWindow_of_nonpos hy0, zero_mul]
    · rw [initWindow_of_two_le (hy hy0).le, zero_mul]
  rw [h1, h2, ← integral_sub_left_eq_self _ volume u]
  congr 1 with s; rw [sub_sub_cancel]

private lemma integrable_gaussianDensity {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun s : ℝ ↦ Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) s) := by
  have heq : (fun s : ℝ ↦ Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) s) =
      fun s : ℝ ↦ ((2 * Real.sqrt ε)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
        Real.exp (-((2 * Real.sqrt ε)⁻¹) ^ 2 * s ^ 2) := by
    ext s; rw [Real.gaussianDensity_def]; ring_nf
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private lemma integral_abs_mul_exp_neg_div {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * ε))) ∧
      ∫ s : ℝ, |s| * Real.exp (-(s ^ 2) / (4 * ε)) = 4 * ε := by
  let g : ℝ → ℝ := fun s ↦ -2 * ε * Real.exp (-(s ^ 2) / (4 * ε))
  let g' : ℝ → ℝ := fun s ↦ s * Real.exp (-(s ^ 2) / (4 * ε))
  have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / (4 * ε)) (-(2 * s) / (4 * ε)) s := by
      simpa using (((hasDerivAt_pow 2 s).neg).div_const (4 * ε))
    convert (h1.exp).const_mul (-2 * ε) using 1
    dsimp only [g']; field_simp [hε.ne']; ring
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have harg : Tendsto (fun s : ℝ ↦ -(s ^ 2) / (4 * ε)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const
        (by positivity)
    simpa only [g, mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp harg).const_mul (-2 * ε)
  have hg'_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g' s := fun s hs ↦
    mul_nonneg hs.out.le (Real.exp_pos _).le
  have hint_pos : IntegrableOn g' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hg_deriv hg'_pos hg_tend
  have hval_pos : ∫ s in Set.Ioi 0, g' s = 2 * ε := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv hg'_pos hg_tend]; simp [g]
  have hint_abs_pos : IntegrableOn (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * ε))) (Set.Ioi 0) :=
    hint_pos.congr_fun (fun s hs ↦ by simp only [g', abs_of_pos hs]) measurableSet_Ioi
  have hval_abs_pos : ∫ s in Set.Ioi 0, |s| * Real.exp (-(s ^ 2) / (4 * ε)) = 2 * ε := by
    rw [← hval_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by simp only [g', abs_of_pos hs]
  have hpre : (fun s : ℝ ↦ -s) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext s; simp
  have hmp : MeasurePreserving (fun s : ℝ ↦ -s) volume volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (fun s : ℝ ↦ -s) := (Homeomorph.neg ℝ).measurableEmbedding
  have hint_Iic : IntegrableOn (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * ε))) (Set.Iic 0) := by
    refine IntegrableOn.congr_set_ae ?_ Iio_ae_eq_Iic.symm
    rw [← hpre]
    simpa only [Function.comp_def, abs_neg, neg_sq] using
      (hmp.integrableOn_comp_preimage hemb).mpr hint_abs_pos
  have hval_Iic : ∫ s in Set.Iic 0, |s| * Real.exp (-(s ^ 2) / (4 * ε)) = 2 * ε := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← hpre]
    have heq := hmp.setIntegral_preimage_emb hemb
      (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * ε))) (Set.Ioi 0)
    simp only [abs_neg, neg_sq] at heq
    rw [heq, hval_abs_pos]
  have hint_all : Integrable (fun s : ℝ ↦ |s| * Real.exp (-(s ^ 2) / (4 * ε))) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_abs_pos
  refine ⟨hint_all, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi hint_all, compl_Ioi, hval_abs_pos, hval_Iic]; ring

private lemma initWindowGauss_sub_initWindow_le {ε : ℝ} (hε : 0 < ε) (L : ℝ)
    (hL : ∀ s t : ℝ, ‖initWindow s - initWindow t‖ ≤ L * |s - t|) (u : ℝ) :
    ‖initWindowGauss ε (u : ℂ) - initWindow u‖ ≤
      (2 * L / Real.sqrt Real.pi) * Real.sqrt ε := by
  let K : ℝ → ℝ := fun s ↦ Real.gaussianDensity ((2 * Real.sqrt ε)⁻¹) s
  have hK_int : Integrable K := integrable_gaussianDensity hε
  have hK_cont : Continuous K := by simp_rw [K, Real.gaussianDensity_def]; fun_prop
  have hK_mass : ∫ s : ℝ, K s = 1 := Real.integral_gaussianDensity (by positivity)
  have h1 : initWindowGauss ε (u : ℂ) = ∫ s : ℝ, initWindow (u - s) * (K s : ℂ) :=
    initWindowGauss_ofReal_eq_conv hε u
  have h2 : initWindow u = ∫ s : ℝ, initWindow u * (K s : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, hK_mass, Complex.ofReal_one, mul_one]
  have hi1 : Integrable (fun s : ℝ ↦ initWindow (u - s) * (K s : ℂ)) :=
    hK_int.mono' ((contDiff_initWindow.continuous.comp (continuous_const.sub continuous_id)).mul
      (Complex.continuous_ofReal.comp hK_cont)).aestronglyMeasurable
      (.of_forall fun s ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (Real.gaussianDensity_nonneg (by positivity) s)]
        exact mul_le_of_le_one_left (Real.gaussianDensity_nonneg (by positivity) s)
          (norm_initWindow_le _))
  have hi2 : Integrable (fun s : ℝ ↦ initWindow u * (K s : ℂ)) :=
    (Complex.ofRealCLM.integrable_comp hK_int).const_mul (initWindow u)
  have hK_eq : ∀ s : ℝ, K s = (Real.sqrt (4 * Real.pi * ε))⁻¹ * Real.exp (-(s ^ 2) / (4 * ε)) :=
    fun s ↦ by
      dsimp only [K]
      rw [Real.gaussianDensity_def]
      have hexp : -((2 * Real.sqrt ε)⁻¹ * s) ^ 2 = -(s ^ 2) / (4 * ε) := by
        rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt hε.le]; ring
      have hsc : (2 * Real.sqrt ε)⁻¹ * (Real.sqrt Real.pi)⁻¹ =
          (Real.sqrt (4 * Real.pi * ε))⁻¹ := by
        rw [sqrt_four_pi_mul hε.le, mul_inv, mul_inv]; ring
      rw [hexp, ← mul_assoc, hsc]
  obtain ⟨hint_abs, hval_abs⟩ := integral_abs_mul_exp_neg_div hε
  have heq_maj : (fun s : ℝ ↦ L * (|s| * K s)) =
      fun s : ℝ ↦ (L * (Real.sqrt (4 * Real.pi * ε))⁻¹) *
        (|s| * Real.exp (-(s ^ 2) / (4 * ε))) := by
    ext s; rw [hK_eq s]; ring
  have hint_maj : Integrable (fun s : ℝ ↦ L * (|s| * K s)) := by
    rw [heq_maj]; exact hint_abs.const_mul _
  have hval_maj : ∫ s : ℝ, L * (|s| * K s) = (2 * L / Real.sqrt Real.pi) * Real.sqrt ε := by
    rw [heq_maj, integral_const_mul, hval_abs, sqrt_four_pi_mul hε.le]
    have hsq : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
    calc L * (2 * Real.sqrt ε * Real.sqrt Real.pi)⁻¹ * (4 * ε)
        = L * (2 * Real.sqrt ε * Real.sqrt Real.pi)⁻¹ * (4 * (Real.sqrt ε * Real.sqrt ε)) := by
          rw [← hsq]
      _ = (2 * L / Real.sqrt Real.pi) * Real.sqrt ε := by
          field_simp [Real.sqrt_ne_zero'.mpr hε, Real.sqrt_ne_zero'.mpr Real.pi_pos]
          ring
  rw [h1, h2, ← integral_sub hi1 hi2,
    show (fun s : ℝ ↦ initWindow (u - s) * (K s : ℂ) - initWindow u * (K s : ℂ)) =
      fun s : ℝ ↦ (initWindow (u - s) - initWindow u) * (K s : ℂ) from funext fun s ↦ by ring]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (.of_forall fun s ↦
    norm_nonneg _) hint_maj (.of_forall fun s ↦ ?_)).trans_eq hval_maj)
  dsimp only
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.gaussianDensity_nonneg (by positivity) s)]
  calc ‖initWindow (u - s) - initWindow u‖ * K s
      ≤ (L * |(u - s) - u|) * K s :=
        mul_le_mul_of_nonneg_right (hL (u - s) u) (Real.gaussianDensity_nonneg (by positivity) s)
    _ = L * (|s| * K s) := by rw [show (u - s) - u = -s by ring, abs_neg]; ring

private lemma tail_bound_initWindowGauss {ε y : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {k : ℤ} (hk : k ∉ Finset.Icc (-3 : ℤ) 3) :
    ‖initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ)‖ ≤
      (8 / Real.sqrt Real.pi) * Real.sqrt ε * Real.exp (-(|(k : ℝ)| - 3) / 8) := by
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  have hkabs : (4 : ℝ) ≤ |(k : ℝ)| := by
    rcases lt_or_ge k (-3) with hk_lt | hk_ge
    · have hk' : (k : ℝ) ≤ -4 := by exact_mod_cast (show k ≤ -4 by omega)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
  let D : ℝ := |(k : ℝ)| - 3
  have hD1 : 1 ≤ D := by dsimp only [D]; linarith
  have hDy : ∀ t ∈ Set.Icc (0 : ℝ) 2, D ≤ |((y - (k : ℝ) : ℝ) : ℂ).re - t| := fun t ht ↦ by
    rw [Complex.ofReal_re]
    have htri : |(k : ℝ)| ≤ |(y - (k : ℝ)) - t| + |y - t| := by
      calc |(k : ℝ)| = |(y - t) - (y - (k : ℝ) - t)| := by ring_nf
        _ ≤ |y - t| + |y - (k : ℝ) - t| := abs_sub _ _
        _ = |(y - (k : ℝ)) - t| + |y - t| := add_comm _ _
    have hyt : |y - t| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.1]⟩
    dsimp only [D]; linarith
  have hg := norm_initWindowGauss_le hε (by positivity) hDy
  rw [Complex.ofReal_im, zero_pow two_ne_zero, sub_zero, sqrt_four_pi_mul hε.le] at hg
  have hexp_split : -(4 * ε)⁻¹ * D ^ 2 ≤ -(8 * ε)⁻¹ + -(D / 8) := by
    have hD2a : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    have hD2b : D ≤ D ^ 2 := by nlinarith
    have h8a : (8 * ε)⁻¹ * 1 ≤ (8 * ε)⁻¹ * D ^ 2 :=
      mul_le_mul_of_nonneg_left hD2a (by positivity)
    have h8b : (8 : ℝ)⁻¹ ≤ (8 * ε)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith
    have h8c : D / 8 ≤ (8 * ε)⁻¹ * D ^ 2 := by
      calc D / 8 = (8 : ℝ)⁻¹ * D := by ring
        _ ≤ (8 * ε)⁻¹ * D := mul_le_mul_of_nonneg_right h8b (by positivity)
        _ ≤ (8 * ε)⁻¹ * D ^ 2 := mul_le_mul_of_nonneg_left hD2b (by positivity)
    linarith [show (4 * ε)⁻¹ * D ^ 2 = (8 * ε)⁻¹ * D ^ 2 + (8 * ε)⁻¹ * D ^ 2 by ring]
  have hsqrt_exp : (Real.sqrt ε)⁻¹ * Real.exp (-(8 * ε)⁻¹) ≤ 8 * Real.sqrt ε := by
    have hadd : (8 * ε)⁻¹ ≤ Real.exp ((8 * ε)⁻¹) := by linarith [Real.add_one_le_exp ((8 * ε)⁻¹)]
    have hexp_inv : Real.exp (-(8 * ε)⁻¹) ≤ 8 * ε := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by positivity) hadd).trans_eq (inv_inv _)
    have hmul_sqrt : (Real.sqrt ε)⁻¹ * ε = Real.sqrt ε := by
      rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hε), Real.mul_self_sqrt hε.le]
    calc (Real.sqrt ε)⁻¹ * Real.exp (-(8 * ε)⁻¹)
        ≤ (Real.sqrt ε)⁻¹ * (8 * ε) := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = 8 * ((Real.sqrt ε)⁻¹ * ε) := by ring
      _ = 8 * Real.sqrt ε := by rw [hmul_sqrt]
  dsimp only [D] at hg hexp_split
  calc ‖initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ)‖
      ≤ (2 * Real.sqrt ε * Real.sqrt Real.pi)⁻¹ * 2 *
          Real.exp (-(4 * ε)⁻¹ * (|(k : ℝ)| - 3) ^ 2) := hg
    _ = (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt ε)⁻¹ *
          Real.exp (-(4 * ε)⁻¹ * (|(k : ℝ)| - 3) ^ 2)) := by rw [mul_inv, mul_inv]; ring
    _ ≤ (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt ε)⁻¹ *
          Real.exp (-(8 * ε)⁻¹ + -((|(k : ℝ)| - 3) / 8))) := by gcongr
    _ = (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt ε)⁻¹ * Real.exp (-(8 * ε)⁻¹)) *
          Real.exp (-(|(k : ℝ)| - 3) / 8) := by
          rw [Real.exp_add, show -((|(k : ℝ)| - 3) / 8) = -(|(k : ℝ)| - 3) / 8 by ring]; ring
    _ ≤ (Real.sqrt Real.pi)⁻¹ * (8 * Real.sqrt ε) * Real.exp (-(|(k : ℝ)| - 3) / 8) := by gcongr
    _ = (8 / Real.sqrt Real.pi) * Real.sqrt ε * Real.exp (-(|(k : ℝ)| - 3) / 8) := by ring

/-- Uniform convergence of `chiEps ε (realPt x ω)` to `vectorZak initWindow x ω` over all of
`ℝ²` as `ε → 0⁺`. -/
theorem tendsto_chiEps_realPt :
    ∀ δ > 0, ∃ ε > 0, ∀ x ω : ℝ,
      ‖chiEps ε (realPt x ω) - vectorZak initWindow x ω‖ ≤ δ := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_initWindow
  let S : Finset ℤ := Finset.Icc (-3 : ℤ) 3
  have htail_sum : Summable (fun k : ℤ ↦ Real.exp (-(|(k : ℝ)| - 3) / 8)) := by
    have heq : (fun k : ℤ ↦ Real.exp (-(|(k : ℝ)| - 3) / 8)) =
        fun k : ℤ ↦ Real.exp (3 / 8) * Real.exp (-(1 / 8) * |(k : ℝ)|) := by
      ext k; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact (summable_exp_neg_mul_abs_int (by norm_num)).mul_left _
  let Ccore : ℝ := 7 * (2 * L / Real.sqrt Real.pi)
  let Ctail : ℝ := (8 / Real.sqrt Real.pi) * ∑' k : ℤ, Real.exp (-(|(k : ℝ)| - 3) / 8)
  let Ctot : ℝ := 2 * (Real.sqrt 2)⁻¹ * (Ccore + Ctail)
  have hCtot_pos : 0 < Ctot := by
    have hsum_pos : 0 < ∑' k : ℤ, Real.exp (-(|(k : ℝ)| - 3) / 8) :=
      lt_of_lt_of_le (Real.exp_pos _) (htail_sum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
    dsimp only [Ctot, Ccore, Ctail]; positivity
  intro δ hδ
  let ε : ℝ := min 1 ((δ / Ctot) ^ 2)
  have hε_pos : 0 < ε := lt_min one_pos (sq_pos_of_pos (div_pos hδ hCtot_pos))
  have hε_le : ε ≤ 1 := min_le_left _ _
  refine ⟨ε, hε_pos, fun x ω ↦ ?_⟩
  have hbd_Icc : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖chiEps ε (realPt y ω) - vectorZak initWindow y ω‖ ≤ Ctot * Real.sqrt ε := by
    intro y hy; rw [chiEps_realPt]
    have hcoord : ∀ i : Fin 2,
        ‖(vectorZak (fun t ↦ initWindowGauss ε (t : ℂ)) y ω -
          vectorZak initWindow y ω) i‖ ≤ (Real.sqrt 2)⁻¹ * (Ccore + Ctail) * Real.sqrt ε := by
      intro i
      let θ : ℝ := if i = 0 then ω / 2 else (ω + 1) / 2
      let φ : ℤ → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))
      have hφ_norm : ∀ k : ℤ, ‖φ k‖ = 1 := fun k ↦ by
        dsimp only [φ]
        rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ) =
            ((2 * Real.pi * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hs1 : Summable (fun k : ℤ ↦ initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ) * φ k) := by
        refine (summable_chiEpsTerm hε_pos (realPt y ω) i).congr fun k ↦ ?_
        dsimp only [φ, θ]; simp only [realPt_zero, realPt_one]
        congr 1; · push_cast; rfl
        · split_ifs <;> (congr 1; push_cast; ring)
      have hs0 : Summable (fun k : ℤ ↦ initWindow (y - (k : ℝ)) * φ k) :=
        memWienerShiftSpace_initWindow.summable_zakTerm y θ
      have hdiff_coord : (vectorZak (fun t ↦ initWindowGauss ε (t : ℂ)) y ω -
            vectorZak initWindow y ω) i =
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
            ∑' k : ℤ, (initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ) - initWindow (y - (k : ℝ))) *
              φ k := by
        change (vectorZak (fun t ↦ initWindowGauss ε (t : ℂ)) y ω i) -
            (vectorZak initWindow y ω i) = _
        rw [vectorZak_apply, vectorZak_apply, ← mul_sub]; congr 1
        have hif : (if i = 0 then Gabor.zakTransform (fun t ↦ initWindowGauss ε (t : ℂ)) y (ω / 2)
              else Gabor.zakTransform (fun t ↦ initWindowGauss ε (t : ℂ)) y ((ω + 1) / 2)) -
            (if i = 0 then Gabor.zakTransform initWindow y (ω / 2)
              else Gabor.zakTransform initWindow y ((ω + 1) / 2)) =
            Gabor.zakTransform (fun t ↦ initWindowGauss ε (t : ℂ)) y θ -
              Gabor.zakTransform initWindow y θ := by
          dsimp only [θ]; split_ifs <;> rfl
        rw [hif, Gabor.zakTransform_def, Gabor.zakTransform_def, ← hs1.tsum_sub hs0]
        refine tsum_congr fun k ↦ ?_; dsimp only [φ]; ring
      let uCore : ℤ → ℝ := fun k ↦ if k ∈ S then (2 * L / Real.sqrt Real.pi) * Real.sqrt ε else 0
      let uTail : ℤ → ℝ := fun k ↦
        (8 / Real.sqrt Real.pi) * Real.sqrt ε * Real.exp (-(|(k : ℝ)| - 3) / 8)
      have huCore : Summable uCore :=
        summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [uCore, hk]
      have huTail : Summable uTail := htail_sum.mul_left _
      have hterm_bd : ∀ k : ℤ,
          ‖(initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ) - initWindow (y - (k : ℝ))) * φ k‖ ≤
            uCore k + uTail k := fun k ↦ by
        rw [norm_mul, hφ_norm k, mul_one]
        by_cases hk : k ∈ S
        · have hcore := initWindowGauss_sub_initWindow_le hε_pos L hL (y - k)
          simp only [uCore, uTail, hk, ↓reduceIte]
          linarith [show 0 ≤ (8 / Real.sqrt Real.pi) * Real.sqrt ε *
            Real.exp (-(|(k : ℝ)| - 3) / 8) by positivity]
        · have hinit0 : initWindow (y - (k : ℝ)) = 0 := by
            simp only [S, Finset.mem_Icc, not_and, not_le] at hk
            rcases lt_or_ge k (-3) with hk_lt | hk_ge
            · have hk' : (k : ℝ) ≤ -4 := by exact_mod_cast (show k ≤ -4 by omega)
              exact initWindow_of_two_le (by linarith [hy.1])
            · have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
              exact initWindow_of_nonpos (by linarith [hy.2])
          rw [hinit0, sub_zero]; simp only [uCore, uTail, hk, ↓reduceIte, zero_add]
          exact tail_bound_initWindowGauss hε_pos hε_le hy hk
      have htsum_norm : Summable (fun k : ℤ ↦
          ‖(initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ) - initWindow (y - (k : ℝ))) * φ k‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd (huCore.add huTail)
      have hsum_core : ∑' k : ℤ, uCore k = Ccore * Real.sqrt ε := by
        rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [uCore, hk]]
        rw [show ∑ k ∈ S, uCore k = ∑ _ ∈ S, (2 * L / Real.sqrt Real.pi) * Real.sqrt ε from
          Finset.sum_congr rfl fun k hk ↦ by simp [uCore, hk],
          Finset.sum_const, nsmul_eq_mul, show (S.card : ℝ) = 7 by norm_num [S]]
        dsimp only [Ccore]; ring
      have hsum_tail : ∑' k : ℤ, uTail k = Ctail * Real.sqrt ε := by
        dsimp only [uTail, Ctail]
        rw [show (fun k : ℤ ↦ (8 / Real.sqrt Real.pi) * Real.sqrt ε *
            Real.exp (-(|(k : ℝ)| - 3) / 8)) = fun k : ℤ ↦
            ((8 / Real.sqrt Real.pi) * Real.sqrt ε) * Real.exp (-(|(k : ℝ)| - 3) / 8) from rfl,
          tsum_mul_left]; ring
      rw [hdiff_coord, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc ((Real.sqrt 2)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑' k : ℤ, (initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ) - initWindow (y - (k : ℝ))) *
            φ k‖
          ≤ ∑' k : ℤ, ‖(initWindowGauss ε ((y - (k : ℝ) : ℝ) : ℂ) - initWindow (y - (k : ℝ))) *
              φ k‖ := norm_tsum_le_tsum_norm htsum_norm
        _ ≤ ∑' k : ℤ, (uCore k + uTail k) := htsum_norm.tsum_le_tsum hterm_bd (huCore.add huTail)
        _ = (Ccore + Ctail) * Real.sqrt ε := by
            rw [huCore.tsum_add huTail, hsum_core, hsum_tail]; ring
    let v := vectorZak (fun t ↦ initWindowGauss ε (t : ℂ)) y ω - vectorZak initWindow y ω
    have hnorm_v : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := le_of_sq_le_sq (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      nlinarith [norm_nonneg (v 0), norm_nonneg (v 1)]) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := hnorm_v
      _ ≤ (Real.sqrt 2)⁻¹ * (Ccore + Ctail) * Real.sqrt ε +
            (Real.sqrt 2)⁻¹ * (Ccore + Ctail) * Real.sqrt ε := add_le_add (hcoord 0) (hcoord 1)
      _ = Ctot * Real.sqrt ε := by dsimp only [Ctot]; ring
  have hsub : x - (⌊x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le⟩
  calc ‖chiEps ε (realPt x ω) - vectorZak initWindow x ω‖
      = ‖vectorZak (fun t ↦ initWindowGauss ε (t : ℂ)) (x - (⌊x⌋ : ℝ)) ω -
          vectorZak initWindow (x - (⌊x⌋ : ℝ)) ω‖ := by
          rw [chiEps_realPt]
          conv_lhs => rw [show x = (x - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℝ) by ring]
          rw [norm_vectorZak_sub_add_int_left]
    _ = ‖chiEps ε (realPt (x - (⌊x⌋ : ℝ)) ω) - vectorZak initWindow (x - (⌊x⌋ : ℝ)) ω‖ := by
          rw [chiEps_realPt]
    _ ≤ Ctot * Real.sqrt ε := hbd_Icc _ hsub
    _ ≤ Ctot * (δ / Ctot) := by
          gcongr
          exact (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
            (Real.sqrt_sq (div_pos hδ hCtot_pos).le)
    _ = δ := mul_div_cancel₀ δ hCtot_pos.ne'

/-! ### Holomorphic Normalization `F^#` and Rank-1 Multiplier `A^#` -/

private def epsSharp : ℝ :=
  Classical.choose (tendsto_chiEps_realPt (1 / 4) (by norm_num))

private lemma epsSharp_pos : 0 < epsSharp :=
  (Classical.choose_spec (tendsto_chiEps_realPt (1 / 4) (by norm_num))).1

private lemma norm_chiEps_epsSharp_sub_le (x ω : ℝ) :
    ‖chiEps epsSharp (realPt x ω) - vectorZak initWindow x ω‖ ≤ 1 / 4 :=
  (Classical.choose_spec (tendsto_chiEps_realPt (1 / 4) (by norm_num))).2 x ω

private lemma norm_chiEps_epsSharp_ge (x ω : ℝ) :
    3 / 4 ≤ ‖chiEps epsSharp (realPt x ω)‖ := by
  have h1 := norm_sub_norm_le (vectorZak initWindow x ω) (chiEps epsSharp (realPt x ω))
  rw [norm_vectorZak_initWindow, norm_sub_rev] at h1
  linarith [norm_chiEps_epsSharp_sub_le x ω]

private lemma norm_chiEps_epsSharp_le (x ω : ℝ) :
    ‖chiEps epsSharp (realPt x ω)‖ ≤ 5 / 4 := by
  have h1 := norm_sub_norm_le (chiEps epsSharp (realPt x ω)) (vectorZak initWindow x ω)
  rw [norm_vectorZak_initWindow] at h1
  linarith [norm_chiEps_epsSharp_sub_le x ω]

private def sEps (z : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, vecConj (chiEps epsSharp (star z)) i * chiEps epsSharp z i

private lemma continuous_sEps : Continuous sEps := by
  have hchi : Continuous (chiEps epsSharp) := (differentiable_chiEps epsSharp_pos).continuous
  have hc : ∀ i : Fin 2, Continuous
      (fun z : Fin 2 → ℂ ↦ vecConj (chiEps epsSharp (star z)) i * chiEps epsSharp z i) :=
    fun i ↦ by
      simp_rw [vecConj_apply]
      exact (continuous_star.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
        (hchi.comp continuous_star))).mul ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp hchi)
  have heq : sEps = fun z ↦
      vecConj (chiEps epsSharp (star z)) 0 * chiEps epsSharp z 0 +
      vecConj (chiEps epsSharp (star z)) 1 * chiEps epsSharp z 1 :=
    funext fun z ↦ Fin.sum_univ_two _
  rw [heq]; exact (hc 0).add (hc 1)

private lemma sEps_realPt (x ω : ℝ) :
    sEps (realPt x ω) = ((‖chiEps epsSharp (realPt x ω)‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only [sEps]
  rw [star_realPt, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecConj_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma norm_sEps_realPt_sub_one_le (x ω : ℝ) :
    ‖sEps (realPt x ω) - 1‖ ≤ 9 / 16 := by
  rw [sEps_realPt, show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    show ‖chiEps epsSharp (realPt x ω)‖ ^ 2 - 1 =
      (‖chiEps epsSharp (realPt x ω)‖ - 1) * (‖chiEps epsSharp (realPt x ω)‖ + 1) by ring,
    abs_mul]
  have hdiff : |‖chiEps epsSharp (realPt x ω)‖ - 1| ≤ 1 / 4 := abs_le.mpr
    ⟨by linarith [norm_chiEps_epsSharp_ge x ω], by linarith [norm_chiEps_epsSharp_le x ω]⟩
  have hsum : |‖chiEps epsSharp (realPt x ω)‖ + 1| ≤ 9 / 4 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [norm_chiEps_epsSharp_le x ω]
  nlinarith [abs_nonneg (‖chiEps epsSharp (realPt x ω)‖ - 1),
    abs_nonneg (‖chiEps epsSharp (realPt x ω)‖ + 1)]

private lemma star_pi_single_one (j : Fin 2) :
    star (Pi.single j (1 : ℂ) : Fin 2 → ℂ) = Pi.single j 1 := by
  ext i; fin_cases i <;> fin_cases j <;> simp

private lemma star_exp_pi_I_star (w : ℂ) :
    (starRingEnd ℂ) (Complex.exp (Real.pi * Complex.I * (starRingEnd ℂ) w)) =
      Complex.exp (-(Real.pi * Complex.I * w)) := by
  rw [← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal, Complex.conj_I]

private lemma sEps_add_single_zero (z : Fin 2 → ℂ) :
    sEps (z + Pi.single 0 1) = sEps z := by
  dsimp only [sEps]
  rw [star_add, star_pi_single_one 0,
    chiEps_add_single_zero epsSharp_pos z, chiEps_add_single_zero epsSharp_pos (star z),
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [vecConj_apply, PiLp.smul_apply, smul_eq_mul, mulVec2_pauliZ_zero,
    mulVec2_pauliZ_one, map_mul, map_neg, Pi.star_apply, Complex.star_def]
  have he : (starRingEnd ℂ) (Complex.exp (Real.pi * Complex.I * (starRingEnd ℂ) (z 1))) *
      Complex.exp (Real.pi * Complex.I * z 1) = 1 := by
    rw [star_exp_pi_I_star, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination
    ((starRingEnd ℂ) (chiEps epsSharp (star z) 0) * chiEps epsSharp z 0 +
      (starRingEnd ℂ) (chiEps epsSharp (star z) 1) * chiEps epsSharp z 1) * he

private lemma sEps_add_single_one (z : Fin 2 → ℂ) :
    sEps (z + Pi.single 1 1) = sEps z := by
  dsimp only [sEps]
  rw [star_add, star_pi_single_one 1,
    chiEps_add_single_one epsSharp z, chiEps_add_single_one epsSharp (star z),
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [vecConj_apply, mulVec2_pauliX_zero, mulVec2_pauliX_one]
  ring

private lemma periodic_add_int_smul {f : (Fin 2 → ℂ) → ℂ} {v : Fin 2 → ℂ}
    (hf : ∀ z, f (z + v) = f z) (k : ℤ) (z : Fin 2 → ℂ) :
    f (z + (k : ℂ) • v) = f z := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ m ih => rw [Int.cast_add, Int.cast_one, add_smul, one_smul, ← add_assoc, hf, ih]
  | pred m ih =>
    rw [show z + ((-m - 1 : ℤ) : ℂ) • v = (z - v) + ((-m : ℤ) : ℂ) • v by push_cast; module, ih]
    simpa only [sub_add_cancel] using (hf (z - v)).symm

private lemma isCompact_boxC2 (a b c d r : ℝ) (hr : 0 ≤ r) :
    IsCompact {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc a b ∧ (z 1).re ∈ Set.Icc c d ∧
      |(z 0).im| ≤ r ∧ |(z 1).im| ≤ r} := by
  let K : Set (Fin 2 → ℂ) :=
    {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc a b ∧ (z 1).re ∈ Set.Icc c d ∧
      |(z 0).im| ≤ r ∧ |(z 1).im| ≤ r}
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℂ)]
    refine ⟨max |a| |b| + max |c| |d| + r + 1, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; fin_cases i
    · have := Complex.norm_le_abs_re_add_abs_im (z 0)
      have hre : |(z 0).re| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [hz.1.1, neg_abs_le a, le_max_left |a| |b|],
         by linarith [hz.1.2, le_abs_self b, le_max_right |a| |b|]⟩
      have him : |(z 0).im| ≤ r := hz.2.2.1
      dsimp; linarith [abs_nonneg c, le_max_left |c| |d|]
    · have := Complex.norm_le_abs_re_add_abs_im (z 1)
      have hre : |(z 1).re| ≤ max |c| |d| := abs_le.mpr
        ⟨by linarith [hz.2.1.1, neg_abs_le c, le_max_left |c| |d|],
         by linarith [hz.2.1.2, le_abs_self d, le_max_right |c| |d|]⟩
      have him : |(z 1).im| ≤ r := hz.2.2.2
      dsimp; linarith [abs_nonneg a, le_max_left |a| |b|]
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_apply 0))).inter
      ((isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_apply 1))).inter
        ((isClosed_Iic.preimage (continuous_abs.comp (Complex.continuous_im.comp
          (continuous_apply 0)))).inter
          (isClosed_Iic.preimage (continuous_abs.comp (Complex.continuous_im.comp
            (continuous_apply 1))))))
  exact Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd

private lemma exists_rhoSharp :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ ∀ z ∈ omegaStrip ρ, ‖sEps z - 1‖ < 13 / 16 := by
  let K : Set (Fin 2 → ℂ) :=
    {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc 0 1 ∧ (z 1).re ∈ Set.Icc 0 1 ∧
      |(z 0).im| ≤ 1 / 2 ∧ |(z 1).im| ≤ 1 / 2}
  have huc : UniformContinuousOn sEps K := (isCompact_boxC2 0 1 0 1 (1 / 2)
    (by norm_num)).uniformContinuousOn_of_continuous continuous_sEps.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 4) (by norm_num)
  let ρ : ℝ := min (1 / 2) (δ / 2)
  refine ⟨ρ, lt_min (by norm_num) (half_pos hδ_pos), min_le_left _ _, fun z hz ↦ ?_⟩
  rw [mem_omegaStrip_iff] at hz
  let k₀ : ℤ := ⌊(z 0).re⌋; let k₁ : ℤ := ⌊(z 1).re⌋
  let w : Fin 2 → ℂ := z + ((-k₀ : ℤ) : ℂ) • Pi.single 0 1 + ((-k₁ : ℤ) : ℂ) • Pi.single 1 1
  have hs_eq : sEps z = sEps w := by
    dsimp only [w]
    rw [periodic_add_int_smul sEps_add_single_one, periodic_add_int_smul sEps_add_single_zero]
  have hw0 : w 0 = z 0 - (k₀ : ℂ) := by simp [w, sub_eq_add_neg]
  have hw1 : w 1 = z 1 - (k₁ : ℂ) := by simp [w, sub_eq_add_neg]
  have hwK : w ∈ K := ⟨
    ⟨by rw [hw0, Complex.sub_re, Complex.intCast_re]; exact sub_nonneg.mpr (Int.floor_le _),
     by rw [hw0, Complex.sub_re, Complex.intCast_re]
        exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩,
    ⟨by rw [hw1, Complex.sub_re, Complex.intCast_re]; exact sub_nonneg.mpr (Int.floor_le _),
     by rw [hw1, Complex.sub_re, Complex.intCast_re]
        exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩,
    by rw [hw0, Complex.sub_im, Complex.intCast_im, sub_zero]
       exact (hz.1.trans_le (min_le_left _ _)).le,
    by rw [hw1, Complex.sub_im, Complex.intCast_im, sub_zero]
       exact (hz.2.trans_le (min_le_left _ _)).le⟩
  let w₀ : Fin 2 → ℂ := realPt (w 0).re (w 1).re
  have hw₀K : w₀ ∈ K :=
    ⟨by simpa [w₀] using hwK.1, by simpa [w₀] using hwK.2.1, by simp [w₀], by simp [w₀]⟩
  have hdist : dist w w₀ < δ := by
    rw [dist_pi_lt_iff hδ_pos]; intro i; fin_cases i
    · have hsub : w 0 - w₀ 0 = ((w 0).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [w₀]
      dsimp; rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, hw0, Complex.sub_im, Complex.intCast_im, sub_zero]
      exact hz.1.trans_le ((min_le_right _ _).trans (by linarith))
    · have hsub : w 1 - w₀ 1 = ((w 1).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [w₀]
      dsimp; rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, hw1, Complex.sub_im, Complex.intCast_im, sub_zero]
      exact hz.2.trans_le ((min_le_right _ _).trans (by linarith))
  have hdiff : ‖sEps w - sEps w₀‖ < 1 / 4 := by
    simpa only [dist_eq_norm] using hδ w hwK w₀ hw₀K hdist
  have hreal : ‖sEps w₀ - 1‖ ≤ 9 / 16 := by
    simpa only [w₀] using norm_sEps_realPt_sub_one_le (w 0).re (w 1).re
  rw [hs_eq]
  calc ‖sEps w - 1‖ = ‖(sEps w - sEps w₀) + (sEps w₀ - 1)‖ := by ring_nf
    _ ≤ ‖sEps w - sEps w₀‖ + ‖sEps w₀ - 1‖ := norm_add_le _ _
    _ < 1 / 4 + 9 / 16 := add_lt_add_of_lt_of_le hdiff hreal
    _ = 13 / 16 := by norm_num

/-- Strip half-width `ρ^# > 0` on which `s_ε(z)` remains in the open disc `B(1, 13 / 16)` and
hence `F^#` and `A^#` are holomorphic. -/
def rhoSharp : ℝ := Classical.choose exists_rhoSharp

/-- Positivity of `rhoSharp`. -/
theorem rhoSharp_pos : 0 < rhoSharp := (Classical.choose_spec exists_rhoSharp).1

/-- Upper bound `rhoSharp ≤ 1 / 2`. -/
theorem rhoSharp_le : rhoSharp ≤ 1 / 2 := (Classical.choose_spec exists_rhoSharp).2.1

private lemma norm_sEps_sub_one_lt {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) :
    ‖sEps z - 1‖ < 13 / 16 :=
  (Classical.choose_spec exists_rhoSharp).2.2 z hz

private lemma re_pos_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) : 0 < w.re := by
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)
  linarith [(abs_lt.mp (h1.trans_lt hw)).1]

private lemma sEps_mem_slitPlane {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) :
    sEps z ∈ Complex.slitPlane :=
  Or.inl (re_pos_of_norm_sub_one_lt_one ((norm_sEps_sub_one_lt hz).trans (by norm_num)))

private lemma norm_sEps_ge {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) : 3 / 16 ≤ ‖sEps z‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (sEps z)
  rw [norm_one, norm_sub_rev] at h1; linarith [norm_sEps_sub_one_lt hz]

private lemma differentiableOn_sEps : DifferentiableOn ℂ sEps (omegaStrip rhoSharp) := by
  have hchi : DifferentiableOn ℂ (chiEps epsSharp) (omegaStrip rhoSharp) :=
    (differentiable_chiEps epsSharp_pos).differentiableOn
  refine DifferentiableOn.fun_sum fun i _ ↦ ?_
  exact ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn
    (differentiableOn_vecConj_comp_star hchi)).mul
    ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hchi)

private def normChiHolo (z : Fin 2 → ℂ) : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (sEps z))

private lemma differentiableOn_normChiHolo :
    DifferentiableOn ℂ normChiHolo (omegaStrip rhoSharp) := by
  have hlog : DifferentiableOn ℂ (fun z ↦ Complex.log (sEps z)) (omegaStrip rhoSharp) :=
    fun z hz ↦ ((differentiableOn_sEps z hz).differentiableAt
      ((isOpen_omegaStrip rhoSharp).mem_nhds hz)).clog (sEps_mem_slitPlane hz)
      |>.differentiableWithinAt
  exact Complex.differentiable_exp.comp_differentiableOn (hlog.const_mul _)

private lemma normChiHolo_ne_zero (z : Fin 2 → ℂ) : normChiHolo z ≠ 0 := Complex.exp_ne_zero _

private lemma normChiHolo_sq {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) :
    normChiHolo z ^ 2 = sEps z := by
  dsimp only [normChiHolo]; rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (sEps z) +
      (1 / 2 : ℂ) * Complex.log (sEps z) = Complex.log (sEps z) by ring,
    Complex.exp_log (Complex.slitPlane_ne_zero (sEps_mem_slitPlane hz))]

private lemma normChiHolo_add_single_zero (z : Fin 2 → ℂ) :
    normChiHolo (z + Pi.single 0 1) = normChiHolo z := by
  simp only [normChiHolo, sEps_add_single_zero]

private lemma normChiHolo_add_single_one (z : Fin 2 → ℂ) :
    normChiHolo (z + Pi.single 1 1) = normChiHolo z := by
  simp only [normChiHolo, sEps_add_single_one]

private lemma normChiHolo_realPt (x ω : ℝ) :
    normChiHolo (realPt x ω) = ((‖chiEps epsSharp (realPt x ω)‖ : ℝ) : ℂ) := by
  have hr : 0 < ‖chiEps epsSharp (realPt x ω)‖ := by linarith [norm_chiEps_epsSharp_ge x ω]
  dsimp only [normChiHolo]
  rw [sEps_realPt, ← Complex.ofReal_log (pow_nonneg hr.le 2), Real.log_pow, Nat.cast_ofNat]
  push_cast
  rw [show (1 / 2 : ℂ) * (2 * (Real.log ‖chiEps epsSharp (realPt x ω)‖ : ℂ)) =
      ((Real.log ‖chiEps epsSharp (realPt x ω)‖ : ℝ) : ℂ) by ring,
    ← Complex.ofReal_exp, Real.exp_log hr]

/-- Holomorphic normalization `F^#(z) = χ_ε(z) / s_ε(z)^{1/2}` on `Ω_{ρ^#}`. -/
def FSharpHolo (z : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2) := (normChiHolo z)⁻¹ • chiEps epsSharp z

/-- Real restriction `F^#(x, ω) = F^#(realPt x ω)` of `FSharpHolo`. -/
def FSharp (x ω : ℝ) : EuclideanSpace ℂ (Fin 2) := FSharpHolo (realPt x ω)

theorem FSharp_def (x ω : ℝ) : FSharp x ω = FSharpHolo (realPt x ω) := by rfl

@[simp, grind =]
theorem FSharp_apply (x ω : ℝ) : FSharp x ω = FSharpHolo (realPt x ω) := by rfl

/-- Holomorphy of `FSharpHolo` on `omegaStrip rhoSharp`. -/
theorem differentiableOn_FSharpHolo : DifferentiableOn ℂ FSharpHolo (omegaStrip rhoSharp) := by
  have heq : FSharpHolo = fun z ↦ (normChiHolo z)⁻¹ • chiEps epsSharp z := rfl
  rw [heq]
  exact (differentiableOn_normChiHolo.inv fun z _ ↦ normChiHolo_ne_zero z).smul
    (differentiable_chiEps epsSharp_pos).differentiableOn

/-- Agreement of `FSharpHolo` on real points with `FSharp`. -/
theorem FSharpHolo_realPt (x ω : ℝ) : FSharpHolo (realPt x ω) = FSharp x ω := by rfl

/-- Complexified quasi-periodicity of `FSharpHolo` under unit shifts in the first coordinate. -/
theorem FSharpHolo_add_single_zero (z : Fin 2 → ℂ) :
    FSharpHolo (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (FSharpHolo z) := by
  dsimp only [FSharpHolo]
  rw [normChiHolo_add_single_zero, chiEps_add_single_zero epsSharp_pos z, mulVec2_smul, smul_comm]

/-- Complexified quasi-periodicity of `FSharpHolo` under unit shifts in the second coordinate. -/
theorem FSharpHolo_add_single_one (z : Fin 2 → ℂ) :
    FSharpHolo (z + Pi.single 1 1) = mulVec2 pauliX (FSharpHolo z) := by
  dsimp only [FSharpHolo]
  rw [normChiHolo_add_single_one, chiEps_add_single_one, mulVec2_smul]

/-- `FSharp` is a strip-holomorphic vector-Zak section. -/
theorem isStripHoloSection_FSharp : IsStripHoloSection FSharp :=
  isStripHoloSection_of_holoExt rhoSharp_pos differentiableOn_FSharpHolo
    (fun z _ ↦ FSharpHolo_add_single_zero z) (fun z _ ↦ FSharpHolo_add_single_one z)

/-- `FSharp` has Euclidean norm `1` everywhere on `ℝ²`. -/
theorem norm_FSharp (x ω : ℝ) : ‖FSharp x ω‖ = 1 := by
  have hr : 0 < ‖chiEps epsSharp (realPt x ω)‖ := by linarith [norm_chiEps_epsSharp_ge x ω]
  rw [FSharp_apply, FSharpHolo, normChiHolo_realPt, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']

/-- Holomorphic normalization identity `∑ i, vecConj (FSharpHolo (star z)) i * FSharpHolo z i = 1`
for all `z ∈ omegaStrip rhoSharp`. -/
theorem FSharpHolo_inner_eq_one {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) :
    (∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * FSharpHolo z i) = 1 := by
  let g : (Fin 2 → ℂ) → ℂ := fun w ↦
    ∑ i : Fin 2, vecConj (FSharpHolo (star w)) i * FSharpHolo w i
  have hg_diff : DifferentiableOn ℂ g (omegaStrip rhoSharp) :=
    DifferentiableOn.fun_sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn
        (differentiableOn_vecConj_comp_star differentiableOn_FSharpHolo)).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn
          differentiableOn_FSharpHolo)
  have hg_real : ∀ x ω : ℝ, g (realPt x ω) = 1 := fun x ω ↦ by
    dsimp only [g]
    rw [star_realPt, FSharpHolo_realPt]
    have hnorm : (∑ i : Fin 2, ‖FSharp x ω i‖ ^ 2) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_FSharp, one_pow]
    calc ∑ i : Fin 2, vecConj (FSharp x ω) i * FSharp x ω i
        = ∑ i : Fin 2, ((‖FSharp x ω i‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [vecConj_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      _ = ((∑ i : Fin 2, ‖FSharp x ω i‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_sum]
      _ = 1 := by rw [hnorm, Complex.ofReal_one]
  exact eq_on_omegaStrip_of_realPt_eq rhoSharp_pos hg_diff (differentiableOn_const 1) hg_real hz

/-- Fundamental-domain boundedness of `FSharpHolo` on `stripFundamental rhoSharp`. -/
theorem stripBounded_FSharpHolo : stripBounded rhoSharp FSharpHolo := by
  have hchi_bdd : stripBounded rhoSharp (chiEps epsSharp) :=
    stripBounded_of_continuousOn_closure (lt_add_one rhoSharp)
      (differentiable_chiEps epsSharp_pos).continuous.continuousOn
  obtain ⟨M, hM⟩ := stripBounded_iff.mp hchi_bdd
  refine stripBounded_of_bound (M := (Real.sqrt (3 / 16))⁻¹ * max M 0) fun z hz ↦ ?_
  have hz_strip : z ∈ omegaStrip rhoSharp := stripFundamental_subset_omegaStrip rhoSharp hz
  have hchi_le : ‖chiEps epsSharp z‖ ≤ max M 0 := (hM ⟨z, hz, rfl⟩).trans (le_max_left M 0)
  have hnorm_sq : 3 / 16 ≤ ‖normChiHolo z‖ ^ 2 := by
    rw [← norm_pow, normChiHolo_sq hz_strip]; exact norm_sEps_ge hz_strip
  have hnorm_ge : Real.sqrt (3 / 16) ≤ ‖normChiHolo z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hnorm_sq
  have hinv_le : ‖normChiHolo z‖⁻¹ ≤ (Real.sqrt (3 / 16))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hnorm_ge
  rw [FSharpHolo, norm_smul, norm_inv]
  exact mul_le_mul hinv_le hchi_le (norm_nonneg _) (by positivity)

private lemma l2_opNorm_le_two_mul_of_entry_le {M : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hM : ∀ i j : Fin 2, ‖M i j‖ ≤ B) : ‖M‖ ≤ 2 * B := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_sq : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsum_v : (‖v 0‖ + ‖v 1‖) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
  have hrow : ∀ i : Fin 2,
      ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v) i‖ ^ 2 ≤ 2 * B ^ 2 * ‖v‖ ^ 2 :=
    fun i ↦ by
      have hmv : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v = mulVec2 M v := by
        rw [mulVec2_def]
      have h1 : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v) i‖ ≤
          B * (‖v 0‖ + ‖v 1‖) := by
        rw [hmv, mulVec2_apply, Fin.sum_univ_two]
        calc ‖M i 0 * v 0 + M i 1 * v 1‖ ≤ ‖M i 0‖ * ‖v 0‖ + ‖M i 1‖ * ‖v 1‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ B * ‖v 0‖ + B * ‖v 1‖ := add_le_add
              (mul_le_mul_of_nonneg_right (hM i 0) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hM i 1) (norm_nonneg _))
          _ = B * (‖v 0‖ + ‖v 1‖) := by ring
      calc ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v) i‖ ^ 2
          ≤ (B * (‖v 0‖ + ‖v 1‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = B ^ 2 * (‖v 0‖ + ‖v 1‖) ^ 2 := by ring
        _ ≤ B ^ 2 * (2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hsum_v (sq_nonneg B)
        _ = 2 * B ^ 2 * ‖v‖ ^ 2 := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [hrow 0, hrow 1]

/-- Rank-1 complexified multiplier `A^#(z) = e^{2π i β z₀} F^#(z - τ) F^#(z̄)^*`
with `τ = (α, 2β)`. -/
def ASharpHolo (α β : ℝ) (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) *
      FSharpHolo (z - realPt α (2 * β)) i * vecConj (FSharpHolo (star z)) j

theorem ASharpHolo_def (α β : ℝ) (z : Fin 2 → ℂ) :
    ASharpHolo α β z = Matrix.of fun i j ↦
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) *
        FSharpHolo (z - realPt α (2 * β)) i * vecConj (FSharpHolo (star z)) j := by
  rfl

@[simp, grind =]
theorem ASharpHolo_apply (α β : ℝ) (z : Fin 2 → ℂ) (i j : Fin 2) :
    ASharpHolo α β z i j =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) *
        FSharpHolo (z - realPt α (2 * β)) i * vecConj (FSharpHolo (star z)) j := by
  rfl

/-- Real restriction `A^#(x, ω) = A^#(realPt x ω)` of the rank-1 multiplier `ASharpHolo`. -/
def ASharp (α β : ℝ) (x ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ASharpHolo α β (realPt x ω)

theorem ASharp_def (α β x ω : ℝ) : ASharp α β x ω = ASharpHolo α β (realPt x ω) := by rfl

@[simp, grind =]
theorem ASharp_apply (α β x ω : ℝ) : ASharp α β x ω = ASharpHolo α β (realPt x ω) := by rfl

/-- Holomorphy of `ASharpHolo α β` on `omegaStrip rhoSharp`. -/
theorem differentiableOn_ASharpHolo (α β : ℝ) :
    DifferentiableOn ℂ (ASharpHolo α β) (omegaStrip rhoSharp) := by
  let ofCLM : (Fin 2 → Fin 2 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.mkContinuous
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      2 fun A ↦ l2_opNorm_le_two_mul_of_entry_le (norm_nonneg A) fun i j ↦
        (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  have heq : ASharpHolo α β = fun z ↦ ofCLM fun i j ↦
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) *
        FSharpHolo (z - realPt α (2 * β)) i * vecConj (FSharpHolo (star z)) j := by
    ext z i j; rfl
  rw [heq]
  refine ofCLM.differentiable.comp_differentiableOn (differentiableOn_pi.mpr fun i ↦
    differentiableOn_pi.mpr fun j ↦ ?_)
  have hexp : DifferentiableOn ℂ
      (fun z : Fin 2 → ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0))
      (omegaStrip rhoSharp) :=
    ((differentiable_const _).mul (differentiable_apply 0)).cexp.differentiableOn
  have hshift : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ FSharpHolo (z - realPt α (2 * β)) i)
      (omegaStrip rhoSharp) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn
      (differentiableOn_FSharpHolo.comp
        (differentiable_id.sub (differentiable_const _)).differentiableOn
        fun z hz ↦ sub_realPt_mem_omegaStrip hz α (2 * β))
  have hconj : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ vecConj (FSharpHolo (star z)) j)
      (omegaStrip rhoSharp) :=
    (EuclideanSpace.proj (𝕜 := ℂ) j).differentiable.comp_differentiableOn
      (differentiableOn_vecConj_comp_star differentiableOn_FSharpHolo)
  exact (hexp.mul hshift).mul hconj

/-- Agreement of `ASharpHolo α β` on real points with `ASharp α β`. -/
theorem ASharpHolo_realPt (α β x ω : ℝ) :
    ASharpHolo α β (realPt x ω) = ASharp α β x ω := by rfl

/-- Complexified quasi-periodicity of `ASharpHolo α β` under unit shifts in the first
coordinate: `A^#(z + e₀) = Z A^#(z) Z`. -/
theorem ASharpHolo_add_single_zero (α β : ℝ) (z : Fin 2 → ℂ) :
    ASharpHolo α β (z + Pi.single 0 1) = pauliZ * ASharpHolo α β z * pauliZ := by
  ext i j
  have hshift1 : (z + Pi.single 0 (1 : ℂ)) - realPt α (2 * β) =
      (z - realPt α (2 * β)) + Pi.single 0 1 := by abel
  have hstar1 : star (z + Pi.single 0 (1 : ℂ)) = star z + Pi.single 0 1 := by
    rw [star_add, star_pi_single_one 0]
  have hcoord1 : (z - realPt α (2 * β)) 1 = z 1 - 2 * (β : ℂ) := by
    simp [realPt_one]
  have he : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (z 0 + 1)) *
      Complex.exp (Real.pi * Complex.I * (z 1 - 2 * (β : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (Real.pi * Complex.I * (starRingEnd ℂ) (z 1))) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) := by
    rw [star_exp_pi_I_star, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  simp only [ASharpHolo_apply, hshift1, hstar1, Pi.add_apply, Pi.single_eq_same,
    FSharpHolo_add_single_zero, hcoord1, vecConj_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.star_def, map_mul, Matrix.mul_apply, Fin.sum_univ_two, pauliZ_apply]
  fin_cases i <;> fin_cases j <;> simp <;>
    linear_combination (FSharpHolo (z - realPt α (2 * β)) _ *
      (starRingEnd ℂ) (FSharpHolo (star z) _)) * he

/-- Complexified quasi-periodicity of `ASharpHolo α β` under unit shifts in the second
coordinate: `A^#(z + e₁) = X A^#(z) X`. -/
theorem ASharpHolo_add_single_one (α β : ℝ) (z : Fin 2 → ℂ) :
    ASharpHolo α β (z + Pi.single 1 1) = pauliX * ASharpHolo α β z * pauliX := by
  ext i j
  have hshift1 : (z + Pi.single 1 (1 : ℂ)) - realPt α (2 * β) =
      (z - realPt α (2 * β)) + Pi.single 1 1 := by abel
  have hstar1 : star (z + Pi.single 1 (1 : ℂ)) = star z + Pi.single 1 1 := by
    rw [star_add, star_pi_single_one 1]
  simp only [ASharpHolo_apply, hshift1, hstar1, Pi.add_apply, Pi.single_eq_of_ne zero_ne_one,
    add_zero, FSharpHolo_add_single_one, vecConj_apply, Matrix.mul_apply, Fin.sum_univ_two,
    pauliX_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `ASharp α β` is a strip-holomorphic vector-Zak multiplier. -/
theorem isStripHoloMultiplier_ASharp (α β : ℝ) : IsStripHoloMultiplier (ASharp α β) :=
  isStripHoloMultiplier_of_holoExt rhoSharp_pos (differentiableOn_ASharpHolo α β)
    (fun z _ ↦ ASharpHolo_add_single_zero α β z)
    (fun z _ ↦ ASharpHolo_add_single_one α β z)

/-- Rank-1 outer-product action of `ASharpHolo α β z` on any vector in
`EuclideanSpace ℂ (Fin 2)`. -/
theorem mulVec2_ASharpHolo_eq (α β : ℝ) (z : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 (ASharpHolo α β z) v =
      (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) *
          ∑ j : Fin 2, vecConj (FSharpHolo (star z)) j * v j) •
        FSharpHolo (z - realPt α (2 * β)) := by
  ext i
  change mulVec2 (ASharpHolo α β z) v i =
    (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) *
        ∑ j : Fin 2, vecConj (FSharpHolo (star z)) j * v j) *
      FSharpHolo (z - realPt α (2 * β)) i
  rw [mulVec2_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ASharpHolo_apply]; ring

/-- `ASharpHolo` sends `FSharpHolo` to its modulated shift on `omegaStrip rhoSharp`:
`A^#(z) F^#(z) = e^{2π i β z₀} F^#(z - τ)`. -/
theorem mulVec2_ASharpHolo_FSharpHolo (α β : ℝ) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) :
    mulVec2 (ASharpHolo α β z) (FSharpHolo z) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) •
        FSharpHolo (z - realPt α (2 * β)) := by
  rw [mulVec2_ASharpHolo_eq, FSharpHolo_inner_eq_one hz, mul_one]

/-- Real-slice relation `A^#(x, ω) F^#(x, ω) = e^{2π i β x} F^#(x - α, ω - 2β)`. -/
theorem mulVec2_ASharp_FSharp (α β x ω : ℝ) :
    mulVec2 (ASharp α β x ω) (FSharp x ω) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (x : ℂ)) •
        FSharp (x - α) (ω - 2 * β) := by
  rw [ASharp_apply, FSharp_apply,
    mulVec2_ASharpHolo_FSharpHolo α β (realPt_mem_omegaStrip rhoSharp_pos x ω),
    realPt_zero, ← realPt_sub, FSharp_apply]

/-- Fundamental-domain boundedness of `ASharpHolo α β` on `stripFundamental rhoSharp`. -/
theorem stripBounded_ASharpHolo (α β : ℝ) : stripBounded rhoSharp (ASharpHolo α β) := by
  let Kτ : Set (Fin 2 → ℂ) :=
    {z : Fin 2 → ℂ | (z 0).re ∈ Set.Icc (-α) (1 - α) ∧
      (z 1).re ∈ Set.Icc (-(2 * β)) (1 - 2 * β) ∧
      |(z 0).im| ≤ rhoSharp ∧ |(z 1).im| ≤ rhoSharp}
  have hKτ_compact : IsCompact Kτ :=
    isCompact_boxC2 (-α) (1 - α) (-(2 * β)) (1 - 2 * β) rhoSharp rhoSharp_pos.le
  obtain ⟨Mτ, hMτ⟩ := hKτ_compact.exists_bound_of_continuousOn
    (differentiable_chiEps epsSharp_pos).continuous.continuousOn
  obtain ⟨MF, hMF⟩ := stripBounded_iff.mp stripBounded_FSharpHolo
  let C1 : ℝ := (Real.sqrt (3 / 16))⁻¹ * max Mτ 0
  let C2 : ℝ := max MF 0
  let Ce : ℝ := Real.exp (2 * Real.pi * |β| * rhoSharp)
  refine stripBounded_of_bound (M := 2 * (Ce * C1 * C2)) fun z hz ↦ ?_
  have hz_strip : z ∈ omegaStrip rhoSharp := stripFundamental_subset_omegaStrip rhoSharp hz
  rw [mem_stripFundamental_iff] at hz
  have hshift_mem : z - realPt α (2 * β) ∈ omegaStrip rhoSharp :=
    sub_realPt_mem_omegaStrip hz_strip α (2 * β)
  have hshift_K : z - realPt α (2 * β) ∈ Kτ := ⟨
    ⟨by simp [Complex.sub_re]; linarith [hz.2.1.1],
     by simp [Complex.sub_re]; linarith [hz.2.1.2]⟩,
    ⟨by simp [Complex.sub_re]; linarith [hz.2.2.1],
     by simp [Complex.sub_re]; linarith [hz.2.2.2]⟩,
    (mem_omegaStrip_iff.mp hshift_mem).1.le, (mem_omegaStrip_iff.mp hshift_mem).2.le⟩
  have hFshift_bd : ‖FSharpHolo (z - realPt α (2 * β))‖ ≤ C1 := by
    have hnorm_sq : 3 / 16 ≤ ‖normChiHolo (z - realPt α (2 * β))‖ ^ 2 := by
      rw [← norm_pow, normChiHolo_sq hshift_mem]; exact norm_sEps_ge hshift_mem
    have hnorm_ge : Real.sqrt (3 / 16) ≤ ‖normChiHolo (z - realPt α (2 * β))‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hnorm_sq
    rw [FSharpHolo, norm_smul, norm_inv]
    exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hnorm_ge)
      ((hMτ _ hshift_K).trans (le_max_left _ 0)) (norm_nonneg _) (by positivity)
  have hstar_mem : star z ∈ stripFundamental rhoSharp :=
    mem_stripFundamental_iff.mpr ⟨star_mem_omegaStrip hz_strip,
      by simpa only [Pi.star_apply, Complex.star_def, Complex.conj_re] using hz.2.1,
      by simpa only [Pi.star_apply, Complex.star_def, Complex.conj_re] using hz.2.2⟩
  have hFstar_bd : ‖FSharpHolo (star z)‖ ≤ C2 :=
    (hMF ⟨star z, hstar_mem, rfl⟩).trans (le_max_left _ 0)
  have hexp_bd : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0)‖ ≤ Ce := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (2 * Real.pi * Complex.I * (β : ℂ) * z 0).re = -2 * Real.pi * β * (z 0).im := by
      simp [Complex.mul_re]
    have h1 : -2 * Real.pi * β * (z 0).im ≤ 2 * Real.pi * |β| * |(z 0).im| := by
      simpa only [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        using le_abs_self (-2 * Real.pi * β * (z 0).im)
    have him : |(z 0).im| ≤ rhoSharp := (mem_omegaStrip_iff.mp hz_strip).1.le
    rw [hre]; exact h1.trans (by gcongr)
  have hC1 : 0 ≤ C1 := by dsimp only [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp only [C2]; positivity
  have hCe : 0 ≤ Ce := (Real.exp_pos _).le
  refine l2_opNorm_le_two_mul_of_entry_le (by positivity) fun i j ↦ ?_
  rw [ASharpHolo_apply, norm_mul, norm_mul, vecConj_apply, norm_star]
  have hi : ‖FSharpHolo (z - realPt α (2 * β)) i‖ ≤ C1 :=
    (PiLp.norm_apply_le _ i).trans hFshift_bd
  have hj : ‖FSharpHolo (star z) j‖ ≤ C2 := (PiLp.norm_apply_le _ j).trans hFstar_bd
  calc ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0)‖ *
        ‖FSharpHolo (z - realPt α (2 * β)) i‖ * ‖FSharpHolo (star z) j‖
      ≤ (Ce * C1) * C2 :=
        mul_le_mul (mul_le_mul hexp_bd hi (norm_nonneg _) hCe) hj (norm_nonneg _) (by positivity)
    _ = Ce * C1 * C2 := by ring

end Papers.arxiv_2608_13539
