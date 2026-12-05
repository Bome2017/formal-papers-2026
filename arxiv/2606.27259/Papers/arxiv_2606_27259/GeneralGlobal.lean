module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2606_27259.GeneralLocalError
public import Papers.arxiv_2606_27259.GeneralOccupation

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Fourth-Moment Growth and Global Weak Convergence for General Sticky Diffusions

Formalizes Section 4.2 (Lemma 4.5 and Theorem 4.6) and its Appendix A.2 proof from
`arXiv:2606.27259v1` under standard Lean axioms, establishing uniform fourth-moment control and
`O(h)` global weak convergence of Algorithm 2 relative to backward Kolmogorov PDE solutions and
sticky diffusion SDE paths, together with a variable-coefficient benchmark witness.

## Main declarations

* `lemma_fourth_moment_bound_diffusion_scheme` — uniform discrete Gronwall bound
  `sup_{k ≤ N} E[1 + X_k^4] ≤ C_T (1 + x₀^4)` for `N * h = T` and small `h` (Lemma 4.5).
* `thm_global_err_cont_scheme_diffusion` — global `O(h)` weak convergence
  `|E[φ(X_N)] - u(0, x₀)| ≤ C (1 + x₀^4) h` (Theorem 4.6).
* `thm_global_err_cont_scheme_diffusion_stickyDiffusion` — global `O(h)` weak convergence
  `|E[φ(X_N)] - E[φ(Y_T)]| ≤ C (1 + x₀^4) h` against any `IsStickyDiffusion` path `Y` started
  a.s. at `x₀` via Feynman-Kac.
* `generalGlobal_benchmark_satisfiable` — non-vacuity instantiation on the genuinely
  state-dependent coefficients `σ(x) = 2 + cos x`, `b(x) = (1/2) σ(x)^2 + 9 / (2κ)`, and
  exact backward solution `u(t, x) = exp(9 t / (2κ) - x)`.

## Source correspondence & errata

* `main.tex`, Section 4.2 & Appendix A.2
  (`lemma:fourth_moment_bound_diffusion_scheme`, `thm:global_err_cont_scheme_diffusion`).
* Source discrepancies: None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Filter Topology NNReal

namespace Papers.arxiv_2606_27259

/-! ### Section 1: One-step fourth-moment growth and discrete Gronwall bound -/

private theorem one_add_pow_four_le {x : ℝ} : (1 + x) ^ 4 ≤ 8 * (1 + x ^ 4) := by
  have hq : 0 ≤ 7 * (x + 5 / 7) ^ 2 + 24 / 7 := by positivity
  have hid : 8 * (1 + x ^ 4) - (1 + x) ^ 4 =
      (x - 1) ^ 2 * (7 * (x + 5 / 7) ^ 2 + 24 / 7) := by ring
  nlinarith [mul_nonneg (sq_nonneg (x - 1)) hq]

private theorem poly_growth_fourth_le {L x a b : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (ha : |a| ≤ L * (1 + x)) (hb : |b| ≤ L * (1 + x)) :
    |4 * x ^ 3 * a + 6 * x ^ 2 * b ^ 2| ≤ 8 * (4 * L + 6 * L ^ 2) * (1 + x ^ 4) ∧
    |6 * x ^ 2 * a ^ 2 + 12 * x * a * b ^ 2 + (9 / 5 : ℝ) * b ^ 4| ≤
      8 * (6 * L ^ 2 + 12 * L ^ 3 + (9 / 5 : ℝ) * L ^ 4) * (1 + x ^ 4) ∧
    |4 * x * a ^ 3 + 6 * a ^ 2 * b ^ 2| ≤ 8 * (4 * L ^ 3 + 6 * L ^ 4) * (1 + x ^ 4) ∧
    a ^ 4 ≤ 8 * L ^ 4 * (1 + x ^ 4) := by
  have h1x : 1 ≤ 1 + x := by linarith
  have hx1 : x ≤ 1 + x := by linarith
  have hM : 0 ≤ L * (1 + x) := mul_nonneg hL.le (by linarith)
  have hp4 : (1 + x) ^ 4 ≤ 8 * (1 + x ^ 4) := one_add_pow_four_le
  have hx3a : |4 * x ^ 3 * a| ≤ 4 * L * (1 + x) ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_of_nonneg hx]
    calc 4 * x ^ 3 * |a| ≤ 4 * (1 + x) ^ 3 * (L * (1 + x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx1 3) zero_le_four)
            ha (abs_nonneg _) (by positivity)
      _ = 4 * L * (1 + x) ^ 4 := by ring
  have hx2b2 : |6 * x ^ 2 * b ^ 2| ≤ 6 * L ^ 2 * (1 + x) ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_of_nonneg hx, abs_pow]
    calc 6 * x ^ 2 * |b| ^ 2 ≤ 6 * (1 + x) ^ 2 * (L * (1 + x)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx1 2) (by norm_num))
            (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _) (by positivity)
      _ = 6 * L ^ 2 * (1 + x) ^ 4 := by ring
  have hx2a2 : |6 * x ^ 2 * a ^ 2| ≤ 6 * L ^ 2 * (1 + x) ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_of_nonneg hx, abs_pow]
    calc 6 * x ^ 2 * |a| ^ 2 ≤ 6 * (1 + x) ^ 2 * (L * (1 + x)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx1 2) (by norm_num))
            (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _) (by positivity)
      _ = 6 * L ^ 2 * (1 + x) ^ 4 := by ring
  have hxab2 : |12 * x * a * b ^ 2| ≤ 12 * L ^ 3 * (1 + x) ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hx, abs_pow]
    calc 12 * x * |a| * |b| ^ 2
        ≤ 12 * (1 + x) * (L * (1 + x)) * (L * (1 + x)) ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx1 (by norm_num)) ha
            (abs_nonneg _) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hb 2)
            (sq_nonneg _) (by positivity)
      _ = 12 * L ^ 3 * (1 + x) ^ 4 := by ring
  have hb4 : |(9 / 5 : ℝ) * b ^ 4| ≤ (9 / 5 : ℝ) * L ^ 4 * (1 + x) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_pow]
    calc (9 / 5 : ℝ) * |b| ^ 4 ≤ (9 / 5 : ℝ) * (L * (1 + x)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 4) (by norm_num)
      _ = (9 / 5 : ℝ) * L ^ 4 * (1 + x) ^ 4 := by ring
  have hxa3 : |4 * x * a ^ 3| ≤ 4 * L ^ 3 * (1 + x) ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hx, abs_pow]
    calc 4 * x * |a| ^ 3 ≤ 4 * (1 + x) * (L * (1 + x)) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx1 zero_le_four)
            (pow_le_pow_left₀ (abs_nonneg _) ha 3) (by positivity) (by positivity)
      _ = 4 * L ^ 3 * (1 + x) ^ 4 := by ring
  have ha2b2 : |6 * a ^ 2 * b ^ 2| ≤ 6 * L ^ 4 * (1 + x) ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_pow]
    calc 6 * |a| ^ 2 * |b| ^ 2 ≤ 6 * (L * (1 + x)) ^ 2 * (L * (1 + x)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2)
            (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _) (by positivity)
      _ = 6 * L ^ 4 * (1 + x) ^ 4 := by ring
  have ha4 : a ^ 4 ≤ 8 * L ^ 4 * (1 + x ^ 4) := by
    calc a ^ 4 ≤ |a| ^ 4 := (le_abs_self _).trans (by rw [abs_pow])
      _ ≤ (L * (1 + x)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ha 4
      _ = L ^ 4 * (1 + x) ^ 4 := by ring
      _ ≤ L ^ 4 * (8 * (1 + x ^ 4)) := mul_le_mul_of_nonneg_left hp4 (by positivity)
      _ = 8 * L ^ 4 * (1 + x ^ 4) := by ring
  refine ⟨?_, ?_, ?_, ha4⟩
  · refine ((abs_add_le _ _).trans (add_le_add hx3a hx2b2)).trans ?_
    rw [← add_mul]; exact (mul_le_mul_of_nonneg_left hp4 (by positivity)).trans_eq (by ring)
  · refine (((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hx2a2 hxab2)) hb4))).trans ?_
    rw [← add_mul, ← add_mul]; exact (mul_le_mul_of_nonneg_left hp4 (by positivity)).trans_eq
      (by ring)
  · refine ((abs_add_le _ _).trans (add_le_add hxa3 ha2b2)).trans ?_
    rw [← add_mul]; exact (mul_le_mul_of_nonneg_left hp4 (by positivity)).trans_eq (by ring)

private theorem integral_poly4_unifStep {h c4 c3 c2 c1 c0 : ℝ} (hh : 0 < h) :
    ∫ z, (c4 * z ^ 4 + c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0) ∂unifStep h =
      c4 * ((9 / 5 : ℝ) * h ^ 2) + c2 * h + c0 := by
  have hi_c : ∀ f : ℝ → ℝ, Continuous f → Integrable f (unifStep h) := fun f hf ↦
    integrable_unifStep_of_continuousOn f hf.continuousOn
  have h_one : ∫ _ : ℝ, (1 : ℝ) ∂unifStep h = 1 := by
    have _ := isProbabilityMeasure_unifStep hh; simp [Measure.real]
  rw [integral_add (hi_c _ (by fun_prop)) (hi_c _ (by fun_prop)),
    integral_add (hi_c _ (by fun_prop)) (hi_c _ (by fun_prop)),
    integral_add (hi_c _ (by fun_prop)) (hi_c _ (by fun_prop)),
    integral_add (hi_c _ (by fun_prop)) (hi_c _ (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    show (fun _ : ℝ ↦ c0) = fun _ : ℝ ↦ c0 * (1 : ℝ) from funext fun _ ↦ (mul_one _).symm,
    integral_const_mul, h_one, unifStep_moment_one hh, unifStep_moment_two hh,
    unifStep_moment_three hh, unifStep_moment_four hh]
  ring

private theorem oneStep_fourth_moment_le {b σ : ℝ → ℝ} {κ : ℝ}
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) :
    ∃ δ > 0, ∃ C > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, 0 ≤ x →
      ∫ y, y ^ 4 ∂diffusionKernel b σ κ h hb hσ x ≤ (1 + C * h) * x ^ 4 + C * h := by
  obtain ⟨δ₀, hδ₀, _, _, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, _, _, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  obtain ⟨L, hL, hgrowth⟩ := hlin
  let B_M := max |b₁| |b₂|; have hBM_nn : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  let C_in : ℝ := (2 * σ₂ * Real.sqrt 3 + B_M) ^ 4 + 1
  let C_out : ℝ := 8 * ((4 * L + 6 * L ^ 2) + (6 * L ^ 2 + 12 * L ^ 3 + (9 / 5 : ℝ) * L ^ 4) +
    (4 * L ^ 3 + 6 * L ^ 4) + L ^ 4) + 1
  let C := max C_in C_out
  refine ⟨min δ₀ 1, by positivity, C, by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1; have hh1 : h ≤ 1 := hh.2.le.trans (min_le_right _ _)
  have hh0 : h ∈ Set.Ioo 0 δ₀ := ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩
  have h_in_le : C_in ≤ C := le_max_left _ _
  have h_out_le : C_out ≤ C := le_max_right _ _
  by_cases hxb : σ x * Real.sqrt (3 * h) < x
  · rw [diffusionKernel_apply_of_gt hxb, integral_map
      (by fun_prop : Measurable fun z ↦ |x + σ x * z + b x * h|).aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ y ^ 4).aestronglyMeasurable]
    have hpow4 : (fun z : ℝ ↦ |x + σ x * z + b x * h| ^ 4) =
        fun z ↦ (x + σ x * z + b x * h) ^ 4 := funext fun z ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [hpow4]
    have hpoly : (fun z : ℝ ↦ (x + σ x * z + b x * h) ^ 4) = fun z ↦
        σ x ^ 4 * z ^ 4 + (4 * σ x ^ 3 * (x + b x * h)) * z ^ 3 +
        (6 * (x + b x * h) ^ 2 * σ x ^ 2) * z ^ 2 +
        (4 * σ x * (x + b x * h) ^ 3) * z + (x + b x * h) ^ 4 := by ext z; ring
    have heval : ∫ z, (x + σ x * z + b x * h) ^ 4 ∂unifStep h =
        x ^ 4 + (4 * x ^ 3 * b x + 6 * x ^ 2 * σ x ^ 2) * h +
        (6 * x ^ 2 * b x ^ 2 + 12 * x * b x * σ x ^ 2 + (9 / 5 : ℝ) * σ x ^ 4) * h ^ 2 +
        (4 * x * b x ^ 3 + 6 * b x ^ 2 * σ x ^ 2) * h ^ 3 + b x ^ 4 * h ^ 4 := by
      rw [hpoly, integral_poly4_unifStep hh_pos]; ring
    have hg := hgrowth x hx
    have hba : |b x| ≤ L * (1 + x) := (le_add_of_nonneg_right (abs_nonneg (σ x))).trans hg
    have hσa : |σ x| ≤ L * (1 + x) := (le_add_of_nonneg_left (abs_nonneg (b x))).trans hg
    obtain ⟨t1, t2, t3, t4⟩ := poly_growth_fourth_le hL hx hba hσa
    have h1x4 : 0 ≤ 1 + x ^ 4 := by positivity
    have h2_le : h ^ 2 ≤ h := by nlinarith only [hh_pos.le, hh1]
    have h3_le : h ^ 3 ≤ h := by nlinarith only [hh_pos.le, hh1, h2_le]
    have h4_le : h ^ 4 ≤ h := by nlinarith only [hh_pos.le, hh1, h3_le]
    have e1 := mul_le_mul_of_nonneg_right (le_abs_self _ |>.trans t1) hh_pos.le
    have e2 := mul_le_mul (le_abs_self _ |>.trans t2) h2_le (sq_nonneg h) (by positivity)
    have e3 := mul_le_mul (le_abs_self _ |>.trans t3) h3_le (pow_nonneg hh_pos.le 3)
      (by positivity)
    have e4 := mul_le_mul t4 h4_le (pow_nonneg hh_pos.le 4) (by positivity)
    have hsum : ∫ z, (x + σ x * z + b x * h) ^ 4 ∂unifStep h ≤
        x ^ 4 + C_out * h * (1 + x ^ 4) := by
      rw [heval]; dsimp only [C_out]
      nlinarith only [e1, e2, e3, e4, mul_nonneg hh_pos.le h1x4]
    exact hsum.trans (by
      have hCx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_out_le hh_pos.le) h1x4
      nlinarith only [hCx])
  · have hx_b : x ∈ diffusionBoundaryLayer σ h := ⟨hx, le_of_not_gt hxb⟩
    obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inl hx_b)
    have hbx_abs : |b x| ≤ B_M :=
      abs_le.mpr ⟨by linarith [neg_abs_le b₁, le_max_left |b₁| |b₂|, hbx.1],
        by linarith [le_abs_self b₂, le_max_right |b₁| |b₂|, hbx.2]⟩
    have hσ_abs : |σ x| ≤ σ₂ := abs_of_nonneg (hσ₁.le.trans hσx.1) |>.trans_le hσx.2
    have hx_le : x ≤ σ₂ * Real.sqrt (3 * h) := hBnd hh0 hx_b
    have hr_eq : Real.sqrt (3 * h) = Real.sqrt 3 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
    have hh_rt : h ≤ Real.sqrt h := by
      nlinarith only [Real.sq_sqrt hh_pos.le, Real.sqrt_nonneg h, hh1]
    have hy_ae : ∀ᵐ y ∂diffusionKernel b σ κ h hb hσ x,
        y ^ 4 ≤ (2 * σ₂ * Real.sqrt 3 + B_M) ^ 4 * h ^ 2 :=
      (diffusionKernel_ae_mem_Icc hb hσ hh_pos hx).mono fun y hy ↦ by
        have hy_le : y ≤ (2 * σ₂ * Real.sqrt 3 + B_M) * Real.sqrt h := calc
          y ≤ x + |σ x| * Real.sqrt (3 * h) + |b x| * h := hy.2
          _ ≤ σ₂ * Real.sqrt (3 * h) + σ₂ * Real.sqrt (3 * h) + B_M * Real.sqrt h := by gcongr
          _ = (2 * σ₂ * Real.sqrt 3 + B_M) * Real.sqrt h := by rw [hr_eq]; ring
        have hp4 := pow_le_pow_left₀ hy.1 hy_le 4
        rwa [mul_pow, show Real.sqrt h ^ 4 = (Real.sqrt h ^ 2) ^ 2 by ring,
          Real.sq_sqrt hh_pos.le] at hp4
    have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh_pos
    have h_int := integral_mono_ae
      (integrable_diffusionKernel_of_continuousOn hb hσ hh_pos hx (by fun_prop))
      (integrable_const _) hy_ae
    rw [integral_const, probReal_univ, one_smul] at h_int
    have hh2 : h ^ 2 ≤ h := by nlinarith only [hh_pos.le, hh1]
    have h_ch : ∫ y, y ^ 4 ∂diffusionKernel b σ κ h hb hσ x ≤ C * h := by
      have h1 : (2 * σ₂ * Real.sqrt 3 + B_M) ^ 4 * h ^ 2 ≤
          (2 * σ₂ * Real.sqrt 3 + B_M) ^ 4 * h :=
        mul_le_mul_of_nonneg_left hh2 (pow_nonneg (by positivity) 4)
      have h2 : (2 * σ₂ * Real.sqrt 3 + B_M) ^ 4 * h ≤ C_in * h := by
        dsimp only [C_in]; nlinarith [hh_pos.le]
      have h3 : C_in * h ≤ C * h := mul_le_mul_of_nonneg_right h_in_le hh_pos.le
      exact h_int.trans (h1.trans (h2.trans h3))
    have hCx4 : 0 ≤ C * h * x ^ 4 := by positivity
    linarith only [h_ch, hCx4, show (1 + C * h) * x ^ 4 + C * h = x ^ 4 + C * h * x ^ 4 + C * h
      by ring, show 0 ≤ x ^ 4 from by positivity]

/-- Uniform fourth-moment bound: under local coefficient regularity and global linear
growth, for `T > 0` there exist `δ > 0` and `C_T > 0` independent of `x₀ ≥ 0`, `N`, `h`, and
`k ≤ N` such that `E[1 + X_k^4] ≤ C_T * (1 + x₀^4)` whenever `0 < h < δ` and `N * h = T`. -/
theorem lemma_fourth_moment_bound_diffusion_scheme {b σ : ℝ → ℝ} {κ T : ℝ}
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C_T > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = T →
        ∀ k ≤ N, ∫ ω, (1 + ω k ^ 4) ∂diffusionChainLaw b σ κ h x₀ hb hσ hh ≤
          C_T * (1 + x₀ ^ 4) := by
  obtain ⟨δ, hδ, C, hC, hstep⟩ := oneStep_fourth_moment_le (κ := κ) hreg hlin hb hσ
  let C_T : ℝ := 1 + (1 + C * T) * Real.exp (C * T)
  refine ⟨δ, hδ, C_T, by positivity, fun {x₀} hx₀ {N h} hh hlt hNh k hk ↦ ?_⟩
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  let P := diffusionChainLaw b σ κ h x₀ hb hσ hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  let u : ℕ → ℝ := fun j ↦ ∫ ω, ω j ^ 4 ∂P
  have hu0 : u 0 = x₀ ^ 4 := by
    have hae0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (diffusionKernel b σ κ h hb hσ) x₀
    calc u 0 = ∫ _, x₀ ^ 4 ∂P := integral_congr_ae (hae0.mono fun ω hω ↦ by simp [hω])
      _ = x₀ ^ 4 := by simp
  have hu_nn : 0 ≤ u 0 := by rw [hu0]; positivity
  have hu_rec : ∀ n : ℕ, u (n + 1) ≤ (1 + C * h) * u n + C * h := fun n ↦ by
    obtain ⟨htow, hint_k⟩ := diffusionChainLaw_integral_eval_succ hb hσ hlin hh hx₀ n
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ y ^ 4) (Set.Ici 0))
    have hint_n := integrable_diffusionChainLaw_of_continuousOn (κ := κ) hb hσ hlin hh hx₀ n
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ y ^ 4) (Set.Ici 0))
    have hae_le : (fun ω : ℕ → ℝ ↦ ∫ y, y ^ 4 ∂diffusionKernel b σ κ h hb hσ (ω n)) ≤ᵐ[P]
        fun ω ↦ (1 + C * h) * ω n ^ 4 + C * h :=
      (diffusionChainLaw_ae_nonneg hb hσ hh hx₀).mono fun ω hω ↦
        hstep ⟨hh, hlt⟩ (hω n)
    have hmono := integral_mono_ae hint_k ((hint_n.const_mul (1 + C * h)).add (integrable_const _))
      hae_le
    calc u (n + 1) = ∫ ω, ∫ y, y ^ 4 ∂diffusionKernel b σ κ h hb hσ (ω n) ∂P := htow
      _ ≤ ∫ ω, ((1 + C * h) * ω n ^ 4 + C * h) ∂P := hmono
      _ = (1 + C * h) * u n + C * h := by
          rw [integral_add (hint_n.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
  have hgron : u k ≤ (u 0 + ∑ _ ∈ Finset.Ico 0 k, C * h) *
      Real.exp (∑ _ ∈ Finset.Ico 0 k, C * h) :=
    discrete_gronwall hu_nn (fun n _ ↦ hu_rec n) (fun _ _ ↦ by positivity)
      (fun _ _ ↦ by positivity) (Nat.zero_le k)
  simp only [Finset.sum_const, Nat.card_Ico, tsub_zero, nsmul_eq_mul] at hgron
  have hkh : (k : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans_eq hNh
  have hkCh : (k : ℝ) * (C * h) ≤ C * T := by
    calc (k : ℝ) * (C * h) = C * ((k : ℝ) * h) := by ring
      _ ≤ C * T := mul_le_mul_of_nonneg_left hkh hC.le
  have hexp_le : Real.exp ((k : ℝ) * (C * h)) ≤ Real.exp (C * T) := Real.exp_le_exp.mpr hkCh
  have hsum_le : x₀ ^ 4 + (k : ℝ) * (C * h) ≤ (1 + C * T) * (1 + x₀ ^ 4) := by
    have hx4 : 0 ≤ x₀ ^ 4 := by positivity
    have hCT : 0 ≤ C * T := mul_nonneg hC.le hT.le
    calc x₀ ^ 4 + (k : ℝ) * (C * h) ≤ x₀ ^ 4 + C * T := by linarith only [hkCh]
      _ ≤ (1 + C * T) * (1 + x₀ ^ 4) := by nlinarith only [hx4, hCT]
  have hu_le : u k ≤ (1 + C * T) * Real.exp (C * T) * (1 + x₀ ^ 4) := by
    rw [hu0] at hgron
    exact hgron.trans ((mul_le_mul hsum_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
      (by ring))
  have hint_uk := integrable_diffusionChainLaw_of_continuousOn (κ := κ) hb hσ hlin hh hx₀ k
    (by fun_prop : ContinuousOn (fun y : ℝ ↦ y ^ 4) (Set.Ici 0))
  have h_one_add : ∫ ω, (1 + ω k ^ 4) ∂P = 1 + u k := by
    rw [integral_add (integrable_const _) hint_uk, integral_const, probReal_univ, one_smul]
  rw [h_one_add]
  have h1x : 1 ≤ 1 + x₀ ^ 4 := by linarith [show 0 ≤ x₀ ^ 4 from by positivity]
  dsimp only [C_T]
  nlinarith only [hu_le, h1x]

/-! ### Section 2: Global `O(h)` weak convergence and Feynman-Kac bridge -/

private theorem measurableSet_diffusionExtLayer' {b σ : ℝ → ℝ} (hb : Measurable b)
    (hσ : Measurable σ) (h : ℝ) : MeasurableSet (diffusionExtLayer b σ h) :=
  (measurableSet_Ici.inter (measurableSet_le measurable_id (hσ.mul measurable_const))).union
    (measurableSet_Ici.inter ((measurableSet_lt (hσ.mul measurable_const) measurable_id).inter
      (measurableSet_le ((measurable_id.sub (hσ.mul measurable_const)).add
        (hb.mul measurable_const)) measurable_const)))

private theorem diffusionChainLaw_condExp_oneStep {b σ : ℝ → ℝ} {κ T x₀ : ℝ}
    (hlin : AssumpLinearGrowth b σ) (hb : Measurable b) (hσ : Measurable σ) (hx₀ : 0 ≤ x₀)
    {u : ℝ → ℝ → ℝ} (hsol : DiffusionBackwardSol b σ κ T u) {N k : ℕ} {h : ℝ} (hh : 0 < h)
    (hNh : (N : ℝ) * h = T) (hk : k < N) :
    (diffusionChainLaw b σ κ h x₀ hb hσ hh)[fun ω : ℕ → ℝ ↦
        u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k) | Filtration.piLE k]
      =ᵐ[diffusionChainLaw b σ κ h x₀ hb hσ hh]
      fun ω ↦ ∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k))
        ∂diffusionKernel b σ κ h hb hσ (ω k) := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  let P := diffusionChainLaw b σ κ h x₀ hb hσ hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  have hth : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans_eq hNh
  have hth_mem : ((k + 1 : ℕ) : ℝ) * h ∈ Set.Icc 0 T := ⟨by positivity, hth⟩
  have ht_mem : (k : ℝ) * h ∈ Set.Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg k) hh.le, le_trans (by push_cast; linarith [hh.le]) hth⟩
  have hc1 := (hsol.1 _ hth_mem).continuousOn
  have hc0 := (hsol.1 _ ht_mem).continuousOn
  have h1_int := integrable_diffusionChainLaw_of_continuousOn (κ := κ) hb hσ hlin hh hx₀ (k + 1) hc1
  have h0_int := integrable_diffusionChainLaw_of_continuousOn (κ := κ) hb hσ hlin hh hx₀ k hc0
  have hce1 := diffusionChainLaw_condExp_eval_succ (κ := κ) hb hσ hlin hh hx₀ k hc1
  let g0_clamp : ℝ → ℝ := fun z ↦ u (k * h) (max z 0)
  have hg0_cont : Continuous g0_clamp :=
    hc0.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hae0 : (fun ω : ℕ → ℝ ↦ u (k * h) (ω k)) =ᵐ[P] fun ω ↦ g0_clamp (ω k) :=
    (diffusionChainLaw_ae_nonneg hb hσ hh hx₀).mono fun ω hω ↦ by
      dsimp only [g0_clamp]; rw [max_eq_left (hω k)]
  have hg0_sm : StronglyMeasurable[Filtration.piLE k] (fun ω : ℕ → ℝ ↦ g0_clamp (ω k)) :=
    (hg0_cont.measurable.comp (Filtration.adapted_piLE k)).stronglyMeasurable
  have hce0 : P[fun ω : ℕ → ℝ ↦ u (k * h) (ω k) | Filtration.piLE k] =ᵐ[P]
      fun ω ↦ u (k * h) (ω k) :=
    ((condExp_congr_ae hae0).trans ((condExp_of_stronglyMeasurable (Filtration.le _ k) hg0_sm
      (h0_int.congr hae0)).eventuallyEq)).trans hae0.symm
  refine (condExp_sub h1_int h0_int (Filtration.piLE k)).trans ?_
  filter_upwards [hce1, hce0, diffusionChainLaw_ae_nonneg hb hσ hh hx₀] with ω h1 h0 hω
  rw [Pi.sub_apply, h1, h0]
  have hint_u1 := integrable_diffusionKernel_of_continuousOn (κ := κ) hb hσ hh (hω k) hc1
  conv_lhs =>
    rw [show u (k * h) (ω k) = ∫ _, u (k * h) (ω k) ∂diffusionKernel b σ κ h hb hσ (ω k) by simp]
  rw [← integral_sub hint_u1 (integrable_const _)]

/-- Global `O(h)` weak convergence of the modified Euler-Maruyama scheme for general sticky
diffusions relative to the backward PDE solution `u`: there exist `δ > 0` and `C > 0`, independent
of `x₀ ≥ 0`, `N`, and `h`, such that `|E[φ(X_N)] - u(0, x₀)| ≤ C (1 + x₀^4) h` whenever
`0 < h < δ` and `N * h = T`. -/
theorem thm_global_err_cont_scheme_diffusion {b σ : ℝ → ℝ} {κ T : ℝ}
    (hκ : 0 < κ) (hT : 0 < T)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ)
    {u : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hsol : DiffusionBackwardSol b σ κ T u) (hterm : ∀ x ∈ Set.Ici 0, u T x = φ x)
    (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = T →
        |∫ ω, φ (ω N) ∂diffusionChainLaw b σ κ h x₀ hb hσ hh - u 0 x₀| ≤
          C * (1 + x₀ ^ 4) * h := by
  obtain ⟨δ₁, hδ₁, M, hM_pos, hM⟩ :=
    thm_local_err_cont_scheme_diffusion_general hκ hT hreg hlin hb hσ hsol hsp htm
  obtain ⟨δ₂, hδ₂, M₁, hM₁_pos, hM₁⟩ :=
    corollary_local_err_diffusion hκ hT hreg hlin hb hσ hsol hsp htm
  obtain ⟨δ₃, hδ₃, C_b, hCb_pos, hkey⟩ :=
    lemma_key_diffusion_general hκ hT hreg hlin hb hσ
  obtain ⟨δ₄, hδ₄, C_T, hCT_pos, hmom4⟩ :=
    lemma_fourth_moment_bound_diffusion_scheme (κ := κ) hreg hlin hb hσ hT
  let δ := min (min δ₁ δ₂) (min δ₃ δ₄)
  let C := M₁ * (1 + C_b) + M * T * C_T
  refine ⟨δ, by positivity, C, by positivity, fun {x₀} hx₀ {N h} hh hlt hNh ↦ ?_⟩
  have h1 : h < δ₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : h < δ₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : h < δ₃ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : h < δ₄ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  let P := diffusionChainLaw b σ κ h x₀ hb hσ hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  let I : Set ℝ := diffusionExtLayer b σ h
  have hI_meas : MeasurableSet I := measurableSet_diffusionExtLayer' hb hσ h
  have h_int_u : ∀ k ≤ N, Integrable (fun ω : ℕ → ℝ ↦ u (k * h) (ω k)) P := fun k hk ↦ by
    have ht_mem : (k : ℝ) * h ∈ Set.Icc 0 T :=
      ⟨mul_nonneg (Nat.cast_nonneg k) hh.le,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans_eq hNh⟩
    exact integrable_diffusionChainLaw_of_continuousOn hb hσ hlin hh hx₀ k
      (hsol.1 _ ht_mem).continuousOn
  have h_eq_term : ∫ ω, φ (ω N) ∂P = ∫ ω, u (N * h) (ω N) ∂P := by
    refine integral_congr_ae ((diffusionChainLaw_ae_nonneg hb hσ hh hx₀).mono fun ω hω ↦ ?_)
    dsimp only; rw [hNh, hterm (ω N) (hω N)]
  have h_eq_init : ∫ ω, u ((0 : ℕ) * h) (ω 0) ∂P = u 0 x₀ := by
    have hae0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (diffusionKernel b σ κ h hb hσ) x₀
    calc ∫ ω, u ((0 : ℕ) * h) (ω 0) ∂P
        = ∫ _, u 0 x₀ ∂P := integral_congr_ae (hae0.mono fun ω hω ↦ by simp [hω])
      _ = u 0 x₀ := by simp
  let E : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
    ∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k)) ∂diffusionKernel b σ κ h hb hσ (ω k)
  have hstep_eq : ∀ k ∈ Finset.range N,
      ∫ ω, (u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k)) ∂P = ∫ ω, E k ω ∂P ∧
      Integrable (E k) P := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hce : P[fun ω ↦ u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k) |
        Filtration.piLE k] =ᵐ[P] E k :=
      diffusionChainLaw_condExp_oneStep hlin hb hσ hx₀ hsol hh hNh hkN
    refine ⟨?_, integrable_condExp.congr hce⟩
    rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).le k)]
    exact integral_congr_ae hce
  have htele : ∫ ω, φ (ω N) ∂P - u 0 x₀ = ∑ k ∈ Finset.range N, ∫ ω, E k ω ∂P := by
    rw [h_eq_term, ← h_eq_init,
      ← integral_sub (h_int_u N le_rfl) (h_int_u 0 (Nat.zero_le N))]
    have hsum_fn : (fun ω : ℕ → ℝ ↦ u (N * h) (ω N) - u ((0 : ℕ) * h) (ω 0)) =
        fun ω ↦ ∑ k ∈ Finset.range N, (u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k)) := by
      ext ω; exact (Finset.sum_range_sub (fun k ↦ u ((k : ℕ) * h) (ω k)) N).symm
    rw [hsum_fn, integral_finsetSum
        (f := fun k (ω : ℕ → ℝ) ↦ u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k)) _
        fun k hk ↦ (h_int_u (k + 1) (Finset.mem_range.mp hk)).sub
          (h_int_u k (Finset.mem_range.mp hk).le)]
    exact Finset.sum_congr rfl fun k hk ↦ (hstep_eq k hk).1
  have h1x4 : 1 ≤ 1 + x₀ ^ 4 := by linarith [show 0 ≤ x₀ ^ 4 from by positivity]
  have h_in : ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P ≤
      M₁ * (1 + C_b) * (1 + x₀ ^ 4) * h := by
    have hcor := hM₁ hx₀ hh h2 hNh
    have hocc := hkey hx₀ hh h3 hNh
    have h_raw : ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P ≤
        M₁ * (1 + C_b) * h := calc
      _ ≤ M₁ * (h + h * ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P) := hcor
      _ ≤ M₁ * (h + h * C_b) :=
          mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left hocc.le hh.le) h) hM₁_pos.le
      _ = M₁ * (1 + C_b) * h := by ring
    exact h_raw.trans (by
      have := mul_le_mul_of_nonneg_left h1x4 (mul_nonneg hM₁_pos.le (by positivity : 0 ≤ 1 + C_b))
      nlinarith only [this, hh.le])
  have h_int_out : ∀ k ∈ Finset.range N, Integrable (fun ω ↦ |E k ω| * Iᶜ.indicator 1 (ω k)) P :=
    fun k hk ↦ by
      have hind_eq : (fun ω : ℕ → ℝ ↦ |E k ω| * Iᶜ.indicator 1 (ω k)) =
          ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Iᶜ).indicator (fun ω ↦ |E k ω|) := by
        ext ω; by_cases hx : ω k ∈ I <;> simp [Set.indicator, Set.mem_compl_iff, hx]
      rw [hind_eq]
      exact (hstep_eq k hk).2.abs.indicator (hI_meas.compl.preimage (measurable_pi_apply k))
  have h_ext : ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P ≤
      (M * T * C_T) * (1 + x₀ ^ 4) * h := by
    have hstep_out : ∀ k ∈ Finset.range N,
        ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P ≤ M * h ^ 2 * (C_T * (1 + x₀ ^ 4)) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have ht0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
      have hth : (k : ℝ) * h + h ≤ T :=
        (by push_cast; ring : (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h).symm ▸
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hh.le).trans_eq hNh)
      have h_int_mom := (integrable_diffusionChainLaw_of_continuousOn (κ := κ) hb hσ hlin hh hx₀ k
        (by fun_prop : ContinuousOn (fun y : ℝ ↦ 1 + y ^ 4) (Set.Ici 0))).const_mul (M * h ^ 2)
      have hm1 : ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P ≤
          ∫ ω, M * h ^ 2 * (1 + ω k ^ 4) ∂P :=
        integral_mono_ae (h_int_out k hk) h_int_mom
          ((diffusionChainLaw_ae_nonneg hb hσ hh hx₀).mono fun ω hω ↦ by
            dsimp only
            by_cases hx : ω k ∈ I
            · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), mul_zero]
              have : 0 ≤ ω k ^ 4 := by positivity
              positivity
            · rw [Set.indicator_of_mem ((Set.mem_compl_iff _ _).mpr hx), Pi.one_apply, mul_one]
              have hloc := hM ht0 ⟨hh, h1⟩ hth (hω k)
              rw [ite_eq_right hx,
                show (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h by push_cast; ring] at hloc
              exact hloc)
      rw [integral_const_mul] at hm1
      exact hm1.trans (mul_le_mul_of_nonneg_left (hmom4 hx₀ hh h4 hNh k hkN.le) (by positivity))
    calc ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P
        ≤ ∑ _ ∈ Finset.range N, M * h ^ 2 * (C_T * (1 + x₀ ^ 4)) := Finset.sum_le_sum hstep_out
      _ = (N : ℝ) * h * (M * C_T * (1 + x₀ ^ 4) * h) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = (M * T * C_T) * (1 + x₀ ^ 4) * h := by rw [hNh]; ring
  have hsplit_sum : ∀ k ∈ Finset.range N,
      |∫ ω, E k ω ∂P| ≤ ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P +
        ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P := fun k hk ↦ by
    have h_int_in : Integrable (fun ω ↦ |E k ω| * I.indicator 1 (ω k)) P := by
      have hind_eq : (fun ω : ℕ → ℝ ↦ |E k ω| * I.indicator 1 (ω k)) =
          ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' I).indicator (fun ω ↦ |E k ω|) := by
        ext ω; by_cases hx : ω k ∈ I <;> simp [Set.indicator, hx]
      rw [hind_eq]
      exact (hstep_eq k hk).2.abs.indicator (hI_meas.preimage (measurable_pi_apply k))
    have heq : (fun ω ↦ |E k ω|) =
        fun ω ↦ |E k ω| * I.indicator 1 (ω k) + |E k ω| * Iᶜ.indicator 1 (ω k) := by
      ext ω; by_cases hx : ω k ∈ I <;> simp [Set.indicator, Set.mem_compl_iff, hx]
    calc |∫ ω, E k ω ∂P| ≤ ∫ ω, |E k ω| ∂P := abs_integral_le_integral_abs
      _ = ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P +
            ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P := by
          rw [heq, integral_add h_int_in (h_int_out k hk)]
  rw [htele]
  calc |∑ k ∈ Finset.range N, ∫ ω, E k ω ∂P|
      ≤ ∑ k ∈ Finset.range N, |∫ ω, E k ω ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P +
          ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P) := Finset.sum_le_sum hsplit_sum
    _ = (∑ k ∈ Finset.range N, ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P) +
          ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P := Finset.sum_add_distrib
    _ ≤ C * (1 + x₀ ^ 4) * h := by dsimp only [C]; linarith only [h_in, h_ext]

/-- Global `O(h)` weak convergence comparing the discrete scheme `diffusionChainLaw` directly
against any sticky diffusion `(Y, L)` (`IsStickyDiffusion ℱ W P b σ κ Y L`) started a.s. at
`x₀ ≥ 0`, via the Feynman-Kac identity `feynmanKac_eval_zero_eq`. -/
theorem thm_global_err_cont_scheme_diffusion_stickyDiffusion.{u_1} {b σ : ℝ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < (T : ℝ))
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ)
    (hb : Measurable b) (hσ : Measurable σ)
    {u u_t u_x u_xx : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hsol : IsBackwardPDESolution b σ κ (T : ℝ) φ u u_t u_x u_xx)
    (hC4 : ∀ t ∈ Set.Icc 0 (T : ℝ), ContDiffOn ℝ 4 (u t) (Set.Ici 0))
    (hC2t : ∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 (T : ℝ)))
    (hsp : SbmSpatialBounds (T : ℝ) u) (htm : SbmTimeBound (T : ℝ) u) :
    ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      ∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y L : ℝ≥0 → Ω → ℝ},
        IsStickyDiffusion ℱ W P b σ κ Y L →
        (Y 0 =ᵐ[P] fun _ ↦ x₀) →
        ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = (T : ℝ) →
          |∫ ω, φ (ω N) ∂diffusionChainLaw b σ κ h x₀ hb hσ hh - ∫ ω, φ (Y T ω) ∂P| ≤
            C * (1 + x₀ ^ 4) * h := by
  have hdiff := diffusionBackwardSol_of_isBackwardPDESolution hsol hC4 hC2t
  obtain ⟨δ, hδ, C, hC, hconv⟩ :=
    thm_global_err_cont_scheme_diffusion hκ hT hreg hlin hb hσ hdiff hsol.terminal hsp htm
  refine ⟨δ, hδ, C, hC, fun {x₀} hx₀ {Ω mΩ ℱ W P Y L} hY hY0 {N h} hh hlt hNh ↦ ?_⟩
  rw [feynmanKac_eval_zero_eq hY hsol hY0]
  exact hconv hx₀ hh hlt hNh

/-! ### Section 3: Variable-coefficient benchmark non-vacuity check -/

/-- Non-vacuity benchmark: the genuinely state-dependent coefficients `σ(x) = 2 + cos x` and
`b(x) = (1 / 2) * (2 + cos x)^2 + 9 / (2 * κ)` satisfy `AssumpLocalCoeffReg` and
`AssumpLinearGrowth`, and the exact backward Kolmogorov solution `u(t, x) = exp(9 t / (2 * κ) - x)`
with `φ(x) = exp(9 T / (2 * κ) - x)` satisfies every PDE, boundary, and derivative-bound
hypothesis of `thm_global_err_cont_scheme_diffusion` and
`thm_global_err_cont_scheme_diffusion_stickyDiffusion`. -/
theorem generalGlobal_benchmark_satisfiable.{u_1} {κ : ℝ} (hκ : 0 < κ) {T : ℝ≥0}
    (hT : 0 < (T : ℝ)) :
    let σ : ℝ → ℝ := fun x ↦ 2 + Real.cos x
    let b : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (2 + Real.cos x) ^ 2 + 9 / (2 * κ)
    let φ : ℝ → ℝ := fun x ↦ Real.exp ((9 / (2 * κ)) * (T : ℝ) - x)
    ∃ (hb : Measurable b) (hσ : Measurable σ),
      AssumpLocalCoeffReg b σ ∧ AssumpLinearGrowth b σ ∧ b 0 ≠ σ 0 ^ 2 / (2 * κ) ∧
      ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
        (∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = (T : ℝ) →
          |∫ ω, φ (ω N) ∂diffusionChainLaw b σ κ h x₀ hb hσ hh - Real.exp (-x₀)| ≤
            C * (1 + x₀ ^ 4) * h) ∧
        (∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
          {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y L : ℝ≥0 → Ω → ℝ},
          IsStickyDiffusion ℱ W P b σ κ Y L →
          (Y 0 =ᵐ[P] fun _ ↦ x₀) →
          ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = (T : ℝ) →
            |∫ ω, φ (ω N) ∂diffusionChainLaw b σ κ h x₀ hb hσ hh - ∫ ω, φ (Y T ω) ∂P| ≤
              C * (1 + x₀ ^ 4) * h) := by
  intro σ b φ
  let lam : ℝ := 9 / (2 * κ)
  have hlam : 0 < lam := by positivity
  have hb_meas : Measurable b := by fun_prop
  have hσ_meas : Measurable σ := by fun_prop
  have hσ_ge1 : ∀ x : ℝ, 1 ≤ σ x := fun x ↦ by dsimp [σ]; linarith [Real.neg_one_le_cos x]
  have hσ_le3 : ∀ x : ℝ, σ x ≤ 3 := fun x ↦ by dsimp [σ]; linarith [Real.cos_le_one x]
  have hσ_abs : ∀ x : ℝ, |σ x| ≤ 3 := fun x ↦ by
    rw [abs_of_pos (by linarith [hσ_ge1 x])]; exact hσ_le3 x
  have hb_abs : ∀ x : ℝ, |b x| ≤ 9 / 2 + lam := fun x ↦ by
    have hnn : 0 ≤ b x := by dsimp [b]; positivity
    rw [abs_of_nonneg hnn]; dsimp [b]
    have hsq : (2 + Real.cos x) ^ 2 ≤ 9 := by
      have := hσ_ge1 x; have := hσ_le3 x; dsimp [σ] at *; nlinarith
    linarith
  have hreg : AssumpLocalCoeffReg b σ :=
    ⟨1, zero_lt_one, by fun_prop, by fun_prop, by dsimp [σ]; norm_num, 1, zero_lt_one,
      fun x _ ↦ hσ_ge1 x⟩
  have hlin : AssumpLinearGrowth b σ :=
    ⟨15 / 2 + lam, by positivity, fun x hx ↦ by
      have h1x : 1 ≤ 1 + x := by linarith
      calc |b x| + |σ x| ≤ (9 / 2 + lam) + 3 := add_le_add (hb_abs x) (hσ_abs x)
        _ = (15 / 2 + lam) * 1 := by ring
        _ ≤ (15 / 2 + lam) * (1 + x) := mul_le_mul_of_nonneg_left h1x (by positivity)⟩
  have hnondeg : b 0 ≠ σ 0 ^ 2 / (2 * κ) := by
    dsimp [b, σ]; simp only [Real.cos_zero]; norm_num
  let u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (lam * t - x)
  let u_t : ℝ → ℝ → ℝ := fun t x ↦ lam * Real.exp (lam * t - x)
  let u_x : ℝ → ℝ → ℝ := fun t x ↦ -Real.exp (lam * t - x)
  let u_xx : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (lam * t - x)
  let E₀ : ℝ := Real.exp (lam * (T : ℝ))
  have hbnd_u : ∀ s ∈ Set.Icc 0 (T : ℝ), ∀ x ∈ Set.Ici (0 : ℝ), |u s x| ≤ E₀ :=
    fun s hs x hx ↦ by
      dsimp [u, E₀]; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.2, Set.mem_Ici.mp hx, hlam.le])
  have hcont_u : Continuous (Function.uncurry u) := by fun_prop
  have hsol : IsBackwardPDESolution b σ κ (T : ℝ) φ u u_t u_x u_xx :=
    ⟨hT, hcont_u.continuousOn, (continuous_const.mul hcont_u).continuousOn,
      hcont_u.neg.continuousOn, hcont_u.continuousOn, ⟨E₀, hbnd_u⟩,
      ⟨lam * E₀, fun s hs x hx ↦ by
        dsimp [u_t]; rw [abs_mul, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left (hbnd_u s hs x hx) hlam.le⟩,
      ⟨E₀, fun s hs x hx ↦ by dsimp [u_x]; rw [abs_neg]; exact hbnd_u s hs x hx⟩,
      ⟨E₀, hbnd_u⟩,
      fun s _ x _ ↦ ((((hasDerivAt_id s).const_mul lam).sub_const x).exp.congr_deriv
        (by dsimp [u_t]; ring)).hasDerivWithinAt,
      fun s _ x _ ↦ (((hasDerivAt_id x).const_sub (lam * s)).exp.congr_deriv
        (by dsimp [u_x]; ring)).hasDerivWithinAt,
      fun s _ x _ ↦ ((((hasDerivAt_id x).const_sub (lam * s)).exp.neg).congr_deriv
        (by dsimp [u_xx]; ring)).hasDerivWithinAt,
      fun s _ x _ ↦ by
        dsimp [u_t, u_x, u_xx, b, σ, lam]
        have : (9 / (2 * κ)) * Real.exp (9 / (2 * κ) * s - x) +
            ((1 / 2 : ℝ) * (2 + Real.cos x) ^ 2 + 9 / (2 * κ)) * (-Real.exp (9 / (2 * κ) * s - x)) +
            (1 / 2 : ℝ) * (2 + Real.cos x) ^ 2 * Real.exp (9 / (2 * κ) * s - x) = 0 := by ring
        exact this,
      fun s _ ↦ by
        dsimp [u_x, u_xx, b, σ, lam]; simp only [Real.cos_zero]
        have : (1 / 2 : ℝ) * (2 + 1) ^ 2 * (-Real.exp (9 / (2 * κ) * s - 0)) =
            κ * (((1 / 2 : ℝ) * (2 + 1) ^ 2 + 9 / (2 * κ)) * (-Real.exp (9 / (2 * κ) * s - 0)) +
              (1 / 2 : ℝ) * (2 + 1) ^ 2 * Real.exp (9 / (2 * κ) * s - 0)) := by
          field_simp [hκ.ne']; ring
        exact this,
      fun _ _ ↦ rfl,
      ⟨3 * E₀, fun s hs x hx ↦ by
        dsimp [u_x]; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        have hb0 := hbnd_u s hs x hx
        dsimp [u] at hb0; rw [abs_of_pos (Real.exp_pos _)] at hb0
        exact mul_le_mul (hσ_abs x) hb0 (Real.exp_pos _).le (by norm_num)⟩⟩
  have hC4 : ∀ t ∈ Set.Icc 0 (T : ℝ), ContDiffOn ℝ 4 (u t) (Set.Ici 0) :=
    fun t _ ↦ (by fun_prop : ContDiff ℝ 4 (u t)).contDiffOn
  have hC2t : ∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 (T : ℝ)) :=
    fun x _ ↦ (by fun_prop : ContDiff ℝ 2 (fun s ↦ u s x)).contDiffOn
  have hsp_eq : ∀ (j : ℕ) (t : ℝ) {x : ℝ}, x ∈ Set.Ici 0 →
      iteratedDerivWithin j (u t) (Set.Ici 0) x = (-1 : ℝ) ^ j * u t x := fun j t x hx ↦ by
    have h1 : iteratedDerivWithin j (u t) (Set.Ici 0) x = iteratedDeriv j (u t) x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (by fun_prop) hx
    have h2 : u t = fun y ↦ Real.exp (lam * t) * Real.exp ((-1 : ℝ) * y) := funext fun y ↦ by
      dsimp [u]; rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, iteratedDeriv_const_mul (Real.exp (lam * t)) (by fun_prop),
      iteratedDeriv_exp_const_mul]
    ring
  have hsp : SbmSpatialBounds (T : ℝ) u := fun j _ ↦ ⟨E₀, fun t ht x hx ↦ by
    rw [hsp_eq j t hx, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hbnd_u t ht x hx⟩
  have htm : SbmTimeBound (T : ℝ) u := ⟨lam ^ 2 * E₀, fun t ht x hx ↦ by
    have h1 : iteratedDerivWithin 2 (fun s ↦ u s x) (Set.Icc 0 (T : ℝ)) t =
        iteratedDeriv 2 (fun s ↦ u s x) t :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) (by fun_prop) ht
    have h2 : (fun s ↦ u s x) = fun s ↦ Real.exp (-x) * Real.exp (lam * s) := funext fun s ↦ by
      dsimp [u]; rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2, iteratedDeriv_const_mul (Real.exp (-x)) (by fun_prop),
      iteratedDeriv_exp_const_mul]
    have hval : Real.exp (-x) * (lam ^ 2 * Real.exp (lam * t)) = lam ^ 2 * u t x := by
      dsimp [u]
      calc Real.exp (-x) * (lam ^ 2 * Real.exp (lam * t))
          = lam ^ 2 * (Real.exp (lam * t) * Real.exp (-x)) := by ring
        _ = lam ^ 2 * Real.exp (lam * t - x) := by
            rw [← Real.exp_add, show lam * t + -x = lam * t - x by ring]
    rw [hval, abs_mul, abs_of_pos (sq_pos_of_pos hlam)]
    exact mul_le_mul_of_nonneg_left (hbnd_u t ht x hx) (sq_nonneg lam)⟩
  have hdiff := diffusionBackwardSol_of_isBackwardPDESolution hsol hC4 hC2t
  obtain ⟨δ, hδ, C, hC, hconv⟩ :=
    thm_global_err_cont_scheme_diffusion hκ hT hreg hlin hb_meas hσ_meas hdiff hsol.terminal hsp htm
  refine ⟨hb_meas, hσ_meas, hreg, hlin, hnondeg, δ, hδ, C, hC, fun {x₀} hx₀ ↦
    ⟨fun {N h} hh hlt hNh ↦ ?_, fun {Ω mΩ ℱ W P Y L} hY hY0 {N h} hh hlt hNh ↦ ?_⟩⟩
  · have hu0 : u 0 x₀ = Real.exp (-x₀) := by simp [u]
    rw [← hu0]; exact hconv hx₀ hh hlt hNh
  · rw [feynmanKac_eval_zero_eq hY hsol hY0]; exact hconv hx₀ hh hlt hNh

end Papers.arxiv_2606_27259

end
