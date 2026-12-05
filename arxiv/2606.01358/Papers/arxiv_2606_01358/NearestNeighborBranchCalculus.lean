module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.NearestNeighborResonantMap

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nearest-Neighbor Resonant Branch Calculus

Develops the $C^1$ branch calculus for `nearestNeighborResonantMap` and
`nearestNeighborFourthFreq` on the parameter strip $|\delta| < 1/2$ (Section 7.2 of Pierre
Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of oscillator
chains*, `arXiv:2606.01358v1`), under standard Lean axioms. Constructs global real angle lifts
`exists_global_lifts_nn`, partial-derivative fields `nnDerivFst` and `nnDerivSnd`, strict
monotonicity `nnDerivSndReal_lt_one` of the fourth-frequency branch, the period-$2\pi$ shift
`nnFourthLift_two_pi`, and positivity `nnNormWeight_pos` of the $L^2(\mathbb{T})$ norm weight
for $\delta \in (0, 1/2)$.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace Papers.arxiv_2606_01358

local instance instFactTwoPiPosNNBranch : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma unitCircle_angle_lift {C S C' S' : ℝ → ℝ}
    (hunit : ∀ t, C t ^ 2 + S t ^ 2 = 1)
    (hC : ∀ t, HasDerivAt C (C' t) t) (hS : ∀ t, HasDerivAt S (S' t) t)
    (hC'_cont : Continuous C') (hS'_cont : Continuous S') :
    ∃ α : ℝ → ℝ, (∀ t, Real.cos (α t) = C t ∧ Real.sin (α t) = S t) ∧
      (∀ t, HasDerivAt α (C t * S' t - S t * C' t) t) := by
  have hC_cont : Continuous C := continuous_iff_continuousAt.mpr fun t ↦ (hC t).continuousAt
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun t ↦ (hS t).continuousAt
  set ω : ℝ → ℝ := fun t ↦ C t * S' t - S t * C' t
  have hω_cont : Continuous ω := (hC_cont.mul hS'_cont).sub (hS_cont.mul hC'_cont)
  set α : ℝ → ℝ := fun t ↦ Complex.arg ⟨C 0, S 0⟩ + ∫ s in (0 : ℝ)..t, ω s
  have hα_hd : ∀ t, HasDerivAt α (ω t) t := fun t ↦
    ((hasDerivAt_const t (Complex.arg ⟨C 0, S 0⟩)).add
      (intervalIntegral.integral_hasDerivAt_right (hω_cont.intervalIntegrable 0 t)
        (hω_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hω_cont.continuousAt)).congr_deriv
      (zero_add _)
  refine ⟨α, fun t ↦ ?_, hα_hd⟩
  set Φ : ℝ → ℝ := fun s ↦ C s * Real.cos (α s) + S s * Real.sin (α s)
  have hΦ_hd : ∀ s, HasDerivAt Φ 0 s := fun s ↦ by
    have horth : C s * C' s + S s * S' s = 0 := by
      have h0 := (((hC s).mul (hC s)).add ((hS s).mul (hS s))).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by
            simp only [Pi.add_apply, Pi.mul_apply]; linear_combination hunit u))
      linarith
    have hcos_hd := (Real.hasDerivAt_cos (α s)).comp s (hα_hd s)
    have hsin_hd := (Real.hasDerivAt_sin (α s)).comp s (hα_hd s)
    exact ((((hC s).mul hcos_hd).add ((hS s).mul hsin_hd)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
      dsimp only [Function.comp_apply, ω]
      linear_combination -(C' s * Real.cos (α s) + S' s * Real.sin (α s)) * hunit s +
        (C s * Real.cos (α s) + S s * Real.sin (α s)) * horth)
  have hΦ_eq : Φ t = Φ 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hΦ_hd s).differentiableAt) (fun s ↦ (hΦ_hd s).deriv) t 0
  have hα0 : α 0 = Complex.arg ⟨C 0, S 0⟩ := by simp [α]
  have hz0_norm : ‖(⟨C 0, S 0⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; dsimp only; rw [hunit 0, Real.sqrt_one]
  have hz0_ne : (⟨C 0, S 0⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (hz0_norm ▸ one_ne_zero)
  have hΦ0 : Φ 0 = 1 := by
    dsimp only [Φ]; rw [hα0, Complex.cos_arg hz0_ne, Complex.sin_arg, hz0_norm]
    dsimp only; simp only [div_one]; linear_combination hunit 0
  have hsq0 : (Real.cos (α t) - C t) ^ 2 + (Real.sin (α t) - S t) ^ 2 = 0 := by
    dsimp only [Φ] at hΦ_eq
    linear_combination Real.sin_sq_add_cos_sq (α t) + hunit t - 2 * (hΦ_eq.trans hΦ0)
  exact ⟨by nlinarith [sq_nonneg (Real.sin (α t) - S t)],
    by nlinarith [sq_nonneg (Real.cos (α t) - C t)]⟩

/-- First partial derivative $\partial_{\xi_0} h_\delta(x_0, x_2)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def nnDerivFstReal (δ x₀ x₂ : ℝ) : ℝ :=
  nnResCos δ x₀ x₂ * deriv (fun x ↦ nnResSin δ x x₂) x₀ -
    nnResSin δ x₀ x₂ * deriv (fun x ↦ nnResCos δ x x₂) x₀

theorem nnDerivFstReal_def (δ x₀ x₂ : ℝ) :
    nnDerivFstReal δ x₀ x₂ =
      nnResCos δ x₀ x₂ * deriv (fun x ↦ nnResSin δ x x₂) x₀ -
        nnResSin δ x₀ x₂ * deriv (fun x ↦ nnResCos δ x x₂) x₀ := by rfl

/-- Second partial derivative $\partial_{\xi_2} h_\delta(x_0, x_2)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def nnDerivSndReal (δ x₀ x₂ : ℝ) : ℝ :=
  nnResCos δ x₀ x₂ * deriv (fun y ↦ nnResSin δ x₀ y) x₂ -
    nnResSin δ x₀ x₂ * deriv (fun y ↦ nnResCos δ x₀ y) x₂

theorem nnDerivSndReal_def (δ x₀ x₂ : ℝ) :
    nnDerivSndReal δ x₀ x₂ =
      nnResCos δ x₀ x₂ * deriv (fun y ↦ nnResSin δ x₀ y) x₂ -
        nnResSin δ x₀ x₂ * deriv (fun y ↦ nnResCos δ x₀ y) x₂ := by rfl

/-- $2\pi$-periodicity of `nnDerivFstReal` and `nnDerivSndReal` in both variables. -/
theorem nnDeriv_periodic (δ : ℝ) :
    (∀ x₂, Function.Periodic (fun x₀ ↦ nnDerivFstReal δ x₀ x₂) (2 * Real.pi)) ∧
      (∀ x₀, Function.Periodic (fun x₂ ↦ nnDerivFstReal δ x₀ x₂) (2 * Real.pi)) ∧
      (∀ x₂, Function.Periodic (fun x₀ ↦ nnDerivSndReal δ x₀ x₂) (2 * Real.pi)) ∧
      (∀ x₀, Function.Periodic (fun x₂ ↦ nnDerivSndReal δ x₀ x₂) (2 * Real.pi)) := by
  have hc1 : ∀ x₂ x₀, nnResCos δ (x₀ + 2 * Real.pi) x₂ = nnResCos δ x₀ x₂ :=
    fun x₂ x₀ ↦ congrArg Complex.re (nnResonant_periodic_fst δ x₂ x₀)
  have hs1 : ∀ x₂ x₀, nnResSin δ (x₀ + 2 * Real.pi) x₂ = nnResSin δ x₀ x₂ :=
    fun x₂ x₀ ↦ congrArg Complex.im (nnResonant_periodic_fst δ x₂ x₀)
  have hc2 : ∀ x₀ x₂, nnResCos δ x₀ (x₂ + 2 * Real.pi) = nnResCos δ x₀ x₂ :=
    fun x₀ x₂ ↦ congrArg Complex.re (nnResonant_periodic_snd δ x₀ x₂)
  have hs2 : ∀ x₀ x₂, nnResSin δ x₀ (x₂ + 2 * Real.pi) = nnResSin δ x₀ x₂ :=
    fun x₀ x₂ ↦ congrArg Complex.im (nnResonant_periodic_snd δ x₀ x₂)
  have hdp : ∀ {f : ℝ → ℝ}, (∀ x, f (x + 2 * Real.pi) = f x) →
      ∀ x, deriv f (x + 2 * Real.pi) = deriv f x := fun {f} hf x ↦ by
    rw [← deriv_comp_add_const f (2 * Real.pi) x, show (fun u ↦ f (u + 2 * Real.pi)) = f from
      funext hf]
  refine ⟨fun x₂ x₀ ↦ ?_, fun x₀ x₂ ↦ ?_, fun x₂ x₀ ↦ ?_, fun x₀ x₂ ↦ ?_⟩
  · dsimp [nnDerivFstReal]; rw [hc1 x₂ x₀, hs1 x₂ x₀, hdp (hs1 x₂) x₀, hdp (hc1 x₂) x₀]
  · dsimp [nnDerivFstReal]; rw [hc2 x₀ x₂, hs2 x₀ x₂,
      show (fun x ↦ nnResSin δ x (x₂ + 2 * Real.pi)) = fun x ↦ nnResSin δ x x₂ from
        funext fun x ↦ hs2 x x₂,
      show (fun x ↦ nnResCos δ x (x₂ + 2 * Real.pi)) = fun x ↦ nnResCos δ x x₂ from
        funext fun x ↦ hc2 x x₂]
  · dsimp [nnDerivSndReal]; rw [hc1 x₂ x₀, hs1 x₂ x₀,
      show (fun y ↦ nnResSin δ (x₀ + 2 * Real.pi) y) = fun y ↦ nnResSin δ x₀ y from
        funext fun y ↦ hs1 y x₀,
      show (fun y ↦ nnResCos δ (x₀ + 2 * Real.pi) y) = fun y ↦ nnResCos δ x₀ y from
        funext fun y ↦ hc1 y x₀]
  · dsimp [nnDerivSndReal]; rw [hc2 x₀ x₂, hs2 x₀ x₂, hdp (hs2 x₀) x₂, hdp (hc2 x₀) x₂]

private lemma nnPartials_hasDerivAt_and_cont :
    (∀ {δ : ℝ}, |δ| < 1 / 2 → ∀ x₀ x₂ : ℝ,
      HasDerivAt (fun x ↦ nnResCos δ x x₂) (deriv (fun x ↦ nnResCos δ x x₂) x₀) x₀ ∧
        HasDerivAt (fun x ↦ nnResSin δ x x₂) (deriv (fun x ↦ nnResSin δ x x₂) x₀) x₀ ∧
        HasDerivAt (fun y ↦ nnResCos δ x₀ y) (deriv (fun y ↦ nnResCos δ x₀ y) x₂) x₂ ∧
        HasDerivAt (fun y ↦ nnResSin δ x₀ y) (deriv (fun y ↦ nnResSin δ x₀ y) x₂) x₂) ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ nnDerivFstReal q.1 q.2.1 q.2.2) nnParamDom ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ nnDerivSndReal q.1 q.2.1 q.2.2) nnParamDom ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ nnResCos q.1 x q.2.2) q.2.1) nnParamDom ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ nnResSin q.1 x q.2.2) q.2.1) nnParamDom ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ nnResCos q.1 q.2.1 y) q.2.2) nnParamDom ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ nnResSin q.1 q.2.1 y) q.2.2) nnParamDom := by
  obtain ⟨_, hC_cd, hS_cd⟩ := contDiffOn_nnComponents
  have hp_fst : ∀ {F : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F nnParamDom →
      (∀ q ∈ nnParamDom, HasDerivAt (fun x ↦ F (q.1, x, q.2.2))
        (fderiv ℝ F q (0, 1, 0)) q.2.1) ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun x ↦ F (q.1, x, q.2.2)) q.2.1) nnParamDom := by
    intro F hF
    have hhd : ∀ q ∈ nnParamDom, HasDerivAt (fun x ↦ F (q.1, x, q.2.2))
        (fderiv ℝ F q (0, 1, 0)) q.2.1 := fun q hq ↦
      (((hF.contDiffAt (isOpen_nnParamDom.mem_nhds hq)).differentiableAt
        (by norm_num)).hasFDerivAt).comp_hasDerivAt q.2.1
        ((hasDerivAt_const q.2.1 q.1).prodMk ((hasDerivAt_id q.2.1).prodMk
          (hasDerivAt_const q.2.1 q.2.2)))
    refine ⟨hhd, ((hF.continuousOn_fderiv_of_isOpen isOpen_nnParamDom (by norm_num)).clm_apply
      (continuousOn_const : ContinuousOn (fun _ ↦ ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
        nnParamDom)).congr fun q hq ↦ (hhd q hq).deriv⟩
  have hp_snd : ∀ {F : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 F nnParamDom →
      (∀ q ∈ nnParamDom, HasDerivAt (fun y ↦ F (q.1, q.2.1, y))
        (fderiv ℝ F q (0, 0, 1)) q.2.2) ∧
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ F (q.1, q.2.1, y)) q.2.2) nnParamDom := by
    intro F hF
    have hhd : ∀ q ∈ nnParamDom, HasDerivAt (fun y ↦ F (q.1, q.2.1, y))
        (fderiv ℝ F q (0, 0, 1)) q.2.2 := fun q hq ↦
      (((hF.contDiffAt (isOpen_nnParamDom.mem_nhds hq)).differentiableAt
        (by norm_num)).hasFDerivAt).comp_hasDerivAt q.2.2
        ((hasDerivAt_const q.2.2 q.1).prodMk ((hasDerivAt_const q.2.2 q.2.1).prodMk
          (hasDerivAt_id q.2.2)))
    refine ⟨hhd, ((hF.continuousOn_fderiv_of_isOpen isOpen_nnParamDom (by norm_num)).clm_apply
      (continuousOn_const : ContinuousOn (fun _ ↦ ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
        nnParamDom)).congr fun q hq ↦ (hhd q hq).deriv⟩
  obtain ⟨hC1_hd, hC1_cont⟩ := hp_fst hC_cd
  obtain ⟨hS1_hd, hS1_cont⟩ := hp_fst hS_cd
  obtain ⟨hC2_hd, hC2_cont⟩ := hp_snd hC_cd
  obtain ⟨hS2_hd, hS2_cont⟩ := hp_snd hS_cd
  refine ⟨fun {δ} hδ x₀ x₂ ↦ ?_,
    (hC_cd.continuousOn.mul hS1_cont).sub (hS_cd.continuousOn.mul hC1_cont),
    (hC_cd.continuousOn.mul hS2_cont).sub (hS_cd.continuousOn.mul hC2_cont),
    hC1_cont, hS1_cont, hC2_cont, hS2_cont⟩
  have hq : (δ, x₀, x₂) ∈ nnParamDom := by rw [nnParamDom_def]; exact abs_lt.mp hδ
  exact ⟨(hC1_hd _ hq).differentiableAt.hasDerivAt, (hS1_hd _ hq).differentiableAt.hasDerivAt,
    (hC2_hd _ hq).differentiableAt.hasDerivAt, (hS2_hd _ hq).differentiableAt.hasDerivAt⟩

/-- Existence of global $C^1$ real angle lifts along each coordinate slice of
`nearestNeighborResonantMap δ` for $|\delta| < 1/2$. -/
theorem exists_global_lifts_nn {δ : ℝ} (hδ : |δ| < 1 / 2) :
    (∀ x₂ : ℝ, ∃ α₁ : ℝ → ℝ,
      (∀ x : ℝ, (α₁ x : AddCircle (2 * Real.pi)) =
        nearestNeighborResonantMap δ (x : AddCircle (2 * Real.pi))
          (x₂ : AddCircle (2 * Real.pi))) ∧
      (∀ x : ℝ, HasDerivAt α₁ (nnDerivFstReal δ x x₂) x)) ∧
    (∀ x₀ : ℝ, ∃ α₂ : ℝ → ℝ,
      (∀ y : ℝ, (α₂ y : AddCircle (2 * Real.pi)) =
        nearestNeighborResonantMap δ (x₀ : AddCircle (2 * Real.pi))
          (y : AddCircle (2 * Real.pi))) ∧
      (∀ y : ℝ, HasDerivAt α₂ (nnDerivSndReal δ x₀ y) y)) := by
  obtain ⟨hhd, _, _, hC1_c, hS1_c, hC2_c, hS2_c⟩ := nnPartials_hasDerivAt_and_cont
  constructor
  · intro x₂
    have hemb : Continuous (fun x : ℝ ↦ (δ, x, x₂)) :=
      (continuous_const : Continuous fun _ : ℝ ↦ δ).prodMk
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x₂))
    have hmem : ∀ x : ℝ, (δ, x, x₂) ∈ nnParamDom := fun _ ↦ by
      rw [nnParamDom_def]; exact abs_lt.mp hδ
    obtain ⟨α₁, hcs, hd⟩ := unitCircle_angle_lift (fun x ↦ nnResonant_sq_sum hδ x x₂)
      (fun x ↦ (hhd hδ x x₂).1) (fun x ↦ (hhd hδ x x₂).2.1)
      ((hC1_c.comp_continuous hemb hmem).congr fun _ ↦ rfl)
      ((hS1_c.comp_continuous hemb hmem).congr fun _ ↦ rfl)
    refine ⟨α₁, fun x ↦ ?_, hd⟩
    have hz : (⟨nnResCos δ x x₂, nnResSin δ x x₂⟩ : ℂ).re ^ 2 +
        (⟨nnResCos δ x x₂, nnResSin δ x x₂⟩ : ℂ).im ^ 2 = 1 := nnResonant_sq_sum hδ x x₂
    rw [nearestNeighborResonantMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ h,
      nearestNeighborResonantComplex_coe, coe_eq_arg_iff_cos_sin hz]
    exact hcs x
  · intro x₀
    have hemb : Continuous (fun y : ℝ ↦ (δ, x₀, y)) :=
      (continuous_const : Continuous fun _ : ℝ ↦ δ).prodMk
        ((continuous_const : Continuous fun _ : ℝ ↦ x₀).prodMk continuous_id)
    have hmem : ∀ y : ℝ, (δ, x₀, y) ∈ nnParamDom := fun _ ↦ by
      rw [nnParamDom_def]; exact abs_lt.mp hδ
    obtain ⟨α₂, hcs, hd⟩ := unitCircle_angle_lift (fun y ↦ nnResonant_sq_sum hδ x₀ y)
      (fun y ↦ (hhd hδ x₀ y).2.2.1) (fun y ↦ (hhd hδ x₀ y).2.2.2)
      ((hC2_c.comp_continuous hemb hmem).congr fun _ ↦ rfl)
      ((hS2_c.comp_continuous hemb hmem).congr fun _ ↦ rfl)
    refine ⟨α₂, fun y ↦ ?_, hd⟩
    have hz : (⟨nnResCos δ x₀ y, nnResSin δ x₀ y⟩ : ℂ).re ^ 2 +
        (⟨nnResCos δ x₀ y, nnResSin δ x₀ y⟩ : ℂ).im ^ 2 = 1 := nnResonant_sq_sum hδ x₀ y
    rw [nearestNeighborResonantMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hδ h,
      nearestNeighborResonantComplex_coe, coe_eq_arg_iff_cos_sin hz]
    exact hcs y

/-- Strict monotonicity bound $\partial_{\xi_2} h_\delta(x_0, x_2) < 1$ on $|\delta| < 1/2$. -/
theorem nnDerivSndReal_lt_one {δ : ℝ} (hδ : |δ| < 1 / 2) (x₀ x₂ : ℝ) :
    nnDerivSndReal δ x₀ x₂ < 1 := by
  have hne : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), nnDerivSndReal t x₀ x₂ - 1 ≠ 0 := fun t ht ↦ by
    have htabs : |t| < 1 / 2 := abs_lt.mpr ht
    obtain ⟨α₂, hα₂_coe, hα₂_hd⟩ := (exists_global_lifts_nn htabs).2 x₀
    set β : ℝ → ℝ := fun y ↦ x₀ + α₂ y - y
    have hβ_coe : ∀ y, (β y : AddCircle (2 * Real.pi)) =
        nearestNeighborFourthFreq t (x₀ : AddCircle (2 * Real.pi))
          (y : AddCircle (2 * Real.pi)) := fun y ↦ by
      dsimp [β]; rw [nearestNeighborFourthFreq_def, ← hα₂_coe y,
        ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    have hβ_hd : ∀ y, HasDerivAt β (nnDerivSndReal t x₀ y - 1) y := fun y ↦
      (((hasDerivAt_const y x₀).add (hα₂_hd y)).sub (hasDerivAt_id y)).congr_deriv (by ring)
    have hβ_cont : Continuous β := continuous_iff_continuousAt.mpr fun y ↦ (hβ_hd y).continuousAt
    set q : ℝ → ℝ := fun y ↦ (β (β y) - y) / (2 * Real.pi)
    have hq_cont : Continuous q :=
      ((hβ_cont.comp hβ_cont).sub continuous_id).div_const (2 * Real.pi)
    have hq_int : ∀ y, ∃ k : ℤ, q y = k := fun y ↦ by
      have h0 : ((β (β y) - y : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
        rw [QuotientAddGroup.mk_sub, hβ_coe (β y), hβ_coe y,
          nearestNeighborFourthFreq_involutive htabs, sub_self]
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
      obtain ⟨k, hk⟩ := h0; rw [zsmul_eq_mul] at hk
      refine ⟨k, ?_⟩; dsimp [q]; rw [← hk, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    have hq_const : ∀ y, β (β y) = y + (β (β 0) - 0) := fun y ↦ by
      suffices hqe : q y = q 0 by
        dsimp [q] at hqe
        have := (div_left_inj₀ Real.two_pi_pos.ne').mp hqe; linarith
      obtain ⟨ky, hky⟩ := hq_int y; obtain ⟨k0, hk0⟩ := hq_int 0
      by_contra hne_q
      have hkne : ky ≠ k0 := fun he ↦ hne_q (by rw [hky, hk0, he])
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · obtain ⟨z, hz⟩ := intermediate_value_univ y 0 hq_cont
          (show (ky : ℝ) + 1 / 2 ∈ Icc (q y) (q 0) from
            ⟨by rw [hky]; linarith,
             by rw [hk0]; have : (ky : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hlt
                linarith⟩)
        obtain ⟨kz, hkz⟩ := hq_int z
        have hhalf : ((2 * kz : ℤ) : ℝ) = ((2 * ky + 1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_injective hhalf; omega
      · obtain ⟨z, hz⟩ := intermediate_value_univ 0 y hq_cont
          (show (k0 : ℝ) + 1 / 2 ∈ Icc (q 0) (q y) from
            ⟨by rw [hk0]; linarith,
             by rw [hky]; have : (k0 : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast hgt
                linarith⟩)
        obtain ⟨kz, hkz⟩ := hq_int z
        have hhalf : ((2 * kz : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.cast_injective hhalf; omega
    have hcomp := ((hβ_hd (β x₂)).comp x₂ (hβ_hd x₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hq_const y).symm)
    have hid : HasDerivAt (fun y ↦ y + (β (β 0) - 0)) 1 x₂ :=
      (hasDerivAt_id x₂).add_const (β (β 0) - 0)
    have hprod := hcomp.unique hid
    intro h0; rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
  have h0_val : nnDerivSndReal 0 x₀ x₂ - 1 = -1 := by
    have hC0 : (fun y ↦ nnResCos 0 x₀ y) = fun _ ↦ -Real.cos x₀ := funext fun y ↦ by
      have hMC : nnMidCos 0 x₀ y = -Real.cos ((x₀ + y) / 2) := by rw [nnMidCos_def]; simp
      have hMS : nnMidSin 0 x₀ y = Real.sin ((x₀ + y) / 2) := by
        rw [nnMidSin_def, nnRadicand_def]; simp
      rw [nnResCos_def, hMC, hMS]
      have := Real.cos_add ((x₀ + y) / 2) ((x₀ - y) / 2)
      rw [show (x₀ + y) / 2 + (x₀ - y) / 2 = x₀ by ring] at this; linarith
    have hS0 : (fun y ↦ nnResSin 0 x₀ y) = fun _ ↦ Real.sin x₀ := funext fun y ↦ by
      have hMC : nnMidCos 0 x₀ y = -Real.cos ((x₀ + y) / 2) := by rw [nnMidCos_def]; simp
      have hMS : nnMidSin 0 x₀ y = Real.sin ((x₀ + y) / 2) := by
        rw [nnMidSin_def, nnRadicand_def]; simp
      rw [nnResSin_def, hMC, hMS]
      have := Real.sin_add ((x₀ + y) / 2) ((x₀ - y) / 2)
      rw [show (x₀ + y) / 2 + (x₀ - y) / 2 = x₀ by ring] at this; linarith
    dsimp [nnDerivSndReal]; rw [hC0, hS0, deriv_const, deriv_const]; ring
  have hemb : Continuous (fun t : ℝ ↦ (t, x₀, x₂)) :=
    continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (x₀, x₂))
  have hcont : ContinuousOn (fun t ↦ nnDerivSndReal t x₀ x₂ - 1) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    ((nnPartials_hasDerivAt_and_cont.2.2.1.comp hemb.continuousOn fun _ ht ↦ by
      rw [nnParamDom_def]; exact ht).congr fun _ _ ↦ rfl).sub continuousOn_const
  by_contra! hge
  obtain ⟨t, ht, h0⟩ := isPreconnected_Ioo.intermediate_value
    (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (abs_lt.mp hδ) hcont
    (show (0 : ℝ) ∈ Icc (nnDerivSndReal 0 x₀ x₂ - 1) (nnDerivSndReal δ x₀ x₂ - 1) from
      ⟨by linarith [h0_val], by linarith⟩)
  exact hne t ht h0

/-- Period-$2\pi$ shift of a lifted fourth-frequency branch $\beta(2\pi) = \beta(0) - 2\pi$. -/
theorem nnFourthLift_two_pi {δ : ℝ} (hδ : |δ| < 1 / 2) (x₀ : ℝ) {β : ℝ → ℝ}
    (hβ_coe : ∀ y, (β y : AddCircle (2 * Real.pi)) =
      nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi)))
    (hβ_hd : ∀ y, HasDerivAt β (nnDerivSndReal δ x₀ y - 1) y) :
    β (2 * Real.pi) = β 0 - 2 * Real.pi := by
  have hanti : StrictAnti β := strictAnti_of_deriv_neg fun y ↦ by
    rw [(hβ_hd y).deriv]; linarith [nnDerivSndReal_lt_one hδ x₀ y]
  have hβ_cont : Continuous β := continuous_iff_continuousAt.mpr fun y ↦ (hβ_hd y).continuousAt
  have hlt : β (2 * Real.pi) < β 0 := hanti Real.two_pi_pos
  have hcoe_eq : ((β 0 - β (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [QuotientAddGroup.mk_sub, hβ_coe 0, hβ_coe (2 * Real.pi),
      show ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) by
        rw [QuotientAddGroup.mk_zero, QuotientAddGroup.eq_zero_iff]
        exact AddSubgroup.mem_zmultiples (2 * Real.pi),
      sub_self]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hcoe_eq
  obtain ⟨k, hk⟩ := hcoe_eq
  rw [zsmul_eq_mul] at hk
  have hk_pos : (0 : ℤ) < k := by
    exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith [Real.two_pi_pos])
  have hk_lt2 : k < 2 := by
    by_contra! hk2
    have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hmem : β 0 - 2 * Real.pi ∈ Ioo (β (2 * Real.pi)) (β 0) :=
      ⟨by nlinarith [Real.two_pi_pos], by linarith [Real.two_pi_pos]⟩
    obtain ⟨z, hzI, hβz⟩ := intermediate_value_Ioo' Real.two_pi_pos.le hβ_cont.continuousOn hmem
    have h4_eq : nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
        (z : AddCircle (2 * Real.pi)) =
        nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))
          ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [← hβ_coe z, ← hβ_coe 0, hβz, eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
        show β 0 - (β 0 - 2 * Real.pi) = 2 * Real.pi by ring, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_zmultiples (2 * Real.pi)
    have hz_coe : (z : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
      simpa only [nearestNeighborFourthFreq_involutive hδ] using
        congrArg (nearestNeighborFourthFreq δ (x₀ : AddCircle (2 * Real.pi))) h4_eq
    have hz0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      ⟨hzI.1.le, by linarith [hzI.2]⟩ ⟨le_rfl, by linarith [Real.two_pi_pos]⟩).mp hz_coe
    linarith [hzI.1]
  have hk1 : k = 1 := by omega
  rw [hk1, Int.cast_one, one_mul] at hk; linarith

/-- First partial derivative $\partial_{\xi_0} h_\delta$ descended to $\mathbb{T} \times
\mathbb{T}$. -/
def nnDerivFst (δ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  liftBiperiodic (nnDerivFstReal δ) (nnDeriv_periodic δ).1 (nnDeriv_periodic δ).2.1 ξ₀ ξ₂

theorem nnDerivFst_def (δ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    nnDerivFst δ ξ₀ ξ₂ =
      liftBiperiodic (nnDerivFstReal δ) (nnDeriv_periodic δ).1 (nnDeriv_periodic δ).2.1 ξ₀ ξ₂ :=
  by rfl

/-- Second partial derivative $\partial_{\xi_2} h_\delta$ descended to $\mathbb{T} \times
\mathbb{T}$. -/
def nnDerivSnd (δ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  liftBiperiodic (nnDerivSndReal δ) (nnDeriv_periodic δ).2.2.1 (nnDeriv_periodic δ).2.2.2 ξ₀ ξ₂

theorem nnDerivSnd_def (δ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    nnDerivSnd δ ξ₀ ξ₂ =
      liftBiperiodic (nnDerivSndReal δ) (nnDeriv_periodic δ).2.2.1
        (nnDeriv_periodic δ).2.2.2 ξ₀ ξ₂ := by rfl

/-- Evaluation of `nnDerivFst` and `nnDerivSnd` on quotient representatives. -/
theorem nnDeriv_coe (δ x₀ x₂ : ℝ) :
    nnDerivFst δ (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi)) =
      nnDerivFstReal δ x₀ x₂ ∧
    nnDerivSnd δ (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi)) =
      nnDerivSndReal δ x₀ x₂ :=
  ⟨liftBiperiodic_coe _ _ _ x₀ x₂, liftBiperiodic_coe _ _ _ x₀ x₂⟩

/-- Joint continuity of `nnDerivFst δ` and `nnDerivSnd δ` on $\mathbb{T} \times \mathbb{T}$ for
$|\delta| < 1/2$. -/
theorem continuous_nnDeriv {δ : ℝ} (hδ : |δ| < 1 / 2) :
    Continuous (Function.uncurry (nnDerivFst δ)) ∧
      Continuous (Function.uncurry (nnDerivSnd δ)) := by
  have hemb : Continuous (fun p : ℝ × ℝ ↦ (δ, p)) := continuous_const.prodMk continuous_id
  have hmem : ∀ p : ℝ × ℝ, (δ, p) ∈ nnParamDom := fun _ ↦ by
    rw [nnParamDom_def]; exact abs_lt.mp hδ
  exact ⟨continuous_uncurry_of_coe (fun x₀ x₂ ↦ (nnDeriv_coe δ x₀ x₂).1)
      ((nnPartials_hasDerivAt_and_cont.2.1.comp_continuous hemb hmem).congr fun _ ↦ rfl),
    continuous_uncurry_of_coe (fun x₀ x₂ ↦ (nnDeriv_coe δ x₀ x₂).2)
      ((nnPartials_hasDerivAt_and_cont.2.2.1.comp_continuous hemb hmem).congr fun _ ↦ rfl)⟩

/-- $L^2(\mathbb{T})$ normalization weight $\int_{\mathbb{T}} (\partial_{\xi_2}
h_\delta(\xi_0, \eta))^2 \, d\eta$. -/
def nnNormWeight (δ : ℝ) (ξ₀ : AddCircle (2 * Real.pi)) : ℝ :=
  ∫ η, nnDerivSnd δ ξ₀ η ^ 2 ∂PhononBoltzmann.brillouinMeasure

theorem nnNormWeight_def (δ : ℝ) (ξ₀ : AddCircle (2 * Real.pi)) :
    nnNormWeight δ ξ₀ = ∫ η, nnDerivSnd δ ξ₀ η ^ 2 ∂PhononBoltzmann.brillouinMeasure := by rfl

/-- Strict positivity of `nnNormWeight δ ξ₀` for $\delta \in (0, 1/2)$. -/
theorem nnNormWeight_pos {δ : ℝ} (hδ : δ ∈ Ioo 0 (1 / 2)) (ξ₀ : AddCircle (2 * Real.pi)) :
    0 < nnNormWeight δ ξ₀ := by
  have hδ_abs : |δ| < 1 / 2 := abs_lt.mpr ⟨by linarith [hδ.1], hδ.2⟩
  induction ξ₀ using QuotientAddGroup.induction_on with
  | H x₀ =>
    rw [nnNormWeight_def, PhononBoltzmann.integral_brillouinMeasure_eq_intervalIntegral _ 0,
      zero_add]
    have hcongr : ∀ y : ℝ, nnDerivSnd δ (x₀ : AddCircle (2 * Real.pi))
        (y : AddCircle (2 * Real.pi)) ^ 2 = nnDerivSndReal δ x₀ y ^ 2 :=
      fun y ↦ by rw [(nnDeriv_coe δ x₀ y).2]
    simp_rw [hcongr]
    obtain ⟨α₂, hα₂_coe, hα₂_hd⟩ := (exists_global_lifts_nn hδ_abs).2 x₀
    have hd_cont : Continuous (fun y ↦ nnDerivSndReal δ x₀ y ^ 2) := by
      have hc2 := (continuous_nnDeriv hδ_abs).2.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ (x₀ : AddCircle (2 * Real.pi))).prodMk
          (AddCircle.continuous_mk' (2 * Real.pi)))
      exact (hc2.pow 2).congr fun y ↦ by dsimp [Function.uncurry]; rw [(nnDeriv_coe δ x₀ y).2]
    suffices hex : ∃ c ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < nnDerivSndReal δ x₀ c ^ 2 from
      intervalIntegral.integral_pos Real.two_pi_pos hd_cont.continuousOn
        (fun y _ ↦ sq_nonneg _) hex
    by_contra! hall0
    have hd0_all : ∀ y : ℝ, nnDerivSndReal δ x₀ y = 0 := fun y ↦ by
      set r := y - ⌊y / (2 * Real.pi)⌋ * (2 * Real.pi)
      have hr_mem : r ∈ Icc 0 (2 * Real.pi) := by
        have h1 := Int.floor_le (y / (2 * Real.pi))
        have h2 := Int.lt_floor_add_one (y / (2 * Real.pi))
        rw [le_div_iff₀ Real.two_pi_pos] at h1; rw [div_lt_iff₀ Real.two_pi_pos] at h2
        exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
      have hr0 : nnDerivSndReal δ x₀ r = 0 := by
        nlinarith [hall0 r hr_mem, sq_nonneg (nnDerivSndReal δ x₀ r)]
      have hcoe : (y : AddCircle (2 * Real.pi)) = (r : AddCircle (2 * Real.pi)) := by
        rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub,
          show y - r = ⌊y / (2 * Real.pi)⌋ • (2 * Real.pi) by dsimp [r]; rw [zsmul_eq_mul]; ring,
          QuotientAddGroup.eq_zero_iff]
        exact AddSubgroup.zsmul_mem_zmultiples (2 * Real.pi) _
      rw [← (nnDeriv_coe δ x₀ y).2, hcoe, (nnDeriv_coe δ x₀ r).2, hr0]
    have hα₂_const : ∀ y : ℝ, α₂ y = α₂ 0 := fun y ↦
      is_const_of_deriv_eq_zero (fun u ↦ (hα₂_hd u).differentiableAt)
        (fun u ↦ by rw [(hα₂_hd u).deriv, hd0_all u]) y 0
    set x₁ := α₂ 0; set C := x₀ + x₁
    set E := nearestNeighborDispersionReal δ x₀ + nearestNeighborDispersionReal δ x₁
    have hcons_all : ∀ y : ℝ,
        nearestNeighborDispersionReal δ y + nearestNeighborDispersionReal δ (C - y) = E :=
      fun y ↦ by
        have hc := nearestNeighborResonantMap_energy_conservation hδ_abs
          (x₀ : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi))
        rw [nearestNeighborFourthFreq_def, ← hα₂_coe y, hα₂_const y,
          ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub] at hc
        simpa only [nearestNeighborDispersion_coe, ← nearestNeighborDispersionReal_def, E, C, x₁]
          using hc.symm
    have h_at1 := hcons_all (C / 2)
    rw [show C - C / 2 = C / 2 by ring] at h_at1
    have h_at2 := hcons_all (C / 2 + Real.pi)
    rw [show C - (C / 2 + Real.pi) = C / 2 - Real.pi by ring] at h_at2
    have hd_pi1 : nearestNeighborDispersionReal δ (C / 2 + Real.pi) =
        Real.sqrt (1 + 2 * δ * Real.cos (C / 2)) := by
      rw [nearestNeighborDispersionReal_def, Real.cos_add_pi]; ring_nf
    have hd_pi2 : nearestNeighborDispersionReal δ (C / 2 - Real.pi) =
        Real.sqrt (1 + 2 * δ * Real.cos (C / 2)) := by
      rw [nearestNeighborDispersionReal_def, Real.cos_sub_pi]; ring_nf
    rw [hd_pi1, hd_pi2] at h_at2
    rw [nearestNeighborDispersionReal_def] at h_at1
    have h1sub : ∀ x : ℝ, 0 < 1 - 2 * δ * Real.cos x := fun x ↦ by
      nlinarith [hδ.1, hδ.2, Real.cos_le_one x]
    have hsq_eq : 1 - 2 * δ * Real.cos (C / 2) = 1 + 2 * δ * Real.cos (C / 2) := by
      have h1 : Real.sqrt (1 - 2 * δ * Real.cos (C / 2)) =
          Real.sqrt (1 + 2 * δ * Real.cos (C / 2)) := by linarith
      have hp1 : 0 ≤ 1 - 2 * δ * Real.cos (C / 2) := (h1sub (C / 2)).le
      have hp2 : 0 ≤ 1 + 2 * δ * Real.cos (C / 2) := by
        have := (h1sub (C / 2 + Real.pi)).le
        rwa [Real.cos_add_pi, mul_neg, sub_neg_eq_add] at this
      rw [← Real.sq_sqrt hp1, ← Real.sq_sqrt hp2, h1]
    have hcos_C2 : Real.cos (C / 2) = 0 :=
      (mul_eq_zero.mp (show 4 * δ * Real.cos (C / 2) = 0 by linarith)).resolve_left
        (by linarith [hδ.1])
    have hE_eq2 : E = 2 := by rw [← h_at1, hcos_C2, mul_zero, sub_zero, Real.sqrt_one]; norm_num
    have h_at3 := hcons_all (C / 2 - Real.pi / 2)
    rw [show C - (C / 2 - Real.pi / 2) = C / 2 + Real.pi / 2 by ring, hE_eq2,
      nearestNeighborDispersionReal_def, nearestNeighborDispersionReal_def,
      Real.cos_sub_pi_div_two, Real.cos_add_pi_div_two] at h_at3
    set s0 := Real.sin (C / 2)
    have hs0_sq : s0 ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (C / 2); rw [hcos_C2] at this; dsimp [s0]; linarith
    have ha_pos : 0 ≤ 1 - 2 * δ * s0 := by
      have := (h1sub (C / 2 - Real.pi / 2)).le
      rwa [Real.cos_sub_pi_div_two] at this
    have hb_pos : 0 ≤ 1 + 2 * δ * s0 := by
      have := (h1sub (C / 2 + Real.pi / 2)).le
      rwa [Real.cos_add_pi_div_two, mul_neg, sub_neg_eq_add] at this
    have hsq3 : (Real.sqrt (1 - 2 * δ * s0) + Real.sqrt (1 + 2 * δ * s0)) ^ 2 = 4 := by
      rw [show 1 - 2 * δ * (-s0) = 1 + 2 * δ * s0 by ring] at h_at3; rw [h_at3]; norm_num
    rw [add_sq, Real.sq_sqrt ha_pos, Real.sq_sqrt hb_pos,
      mul_assoc 2 (Real.sqrt (1 - 2 * δ * s0)) (Real.sqrt (1 + 2 * δ * s0)),
      ← Real.sqrt_mul ha_pos,
      show (1 - 2 * δ * s0) * (1 + 2 * δ * s0) = 1 - 4 * δ ^ 2 * s0 ^ 2 by ring,
      hs0_sq, mul_one] at hsq3
    have hrt1 : Real.sqrt (1 - 4 * δ ^ 2) = 1 := by linarith
    have h14_nn : 0 ≤ 1 - 4 * δ ^ 2 := by nlinarith [hδ.1, hδ.2]
    have h14_eq : 1 - 4 * δ ^ 2 = 1 := by rw [← Real.sq_sqrt h14_nn, hrt1]; norm_num
    nlinarith [hδ.1]



end Papers.arxiv_2606_01358

end
end
