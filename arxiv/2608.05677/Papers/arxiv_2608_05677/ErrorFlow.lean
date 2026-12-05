module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quansen Jiu, Yuhan Cao, "Periodic Solutions
   to the Steady Viscous Burgers Equation: A Constructive Example", arXiv:2608.05677,
   https://arxiv.org/abs/2608.05677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2608_05677.ErrorAlgebra

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error-Equation ODE Flows, Parameter Regularity, Variational Equation, and Exponential Damping

Shared analytical ODE infrastructure for Section 3 (`\ref{th4.1}`, `\ref{La4.2}`, `\ref{th6.1}`,
`\ref{La6.2}`) of Jiu and Cao, *Periodic Solutions to the Steady Viscous Burgers Equation: A
Constructive Example* (`arXiv:2608.05677`):

1. **Smooth compactly-supported identity cutoff (`cutoffId`)**: equals `s` on `[-R, R]`
   (and in a neighborhood of `s` when `R > 0`), vanishes for `|s| ≥ R + 1`, and is `C^∞` with
   globally bounded first derivative.
2. **Global augmented error flow and variational derivative (`errorSolFlow`, `errorSolFlowDeriv`)**:
   globally Lipschitz `C^∞` flow on `ℝ × ℝ` via `ODE.nonautFlowGlobal` and
   `ODE.contDiff_nonautFlow_path`, yielding local Cauchy well-posedness (`local_error_cauchy`,
   Lemma 3.1 / Lemma 3.3), the variational ODE (`hasDerivAt_errorSolFlowDeriv`, `\eqref{4.11}` /
   `\eqref{6.11}`), and global `L`-periodic `C²` extension when `v(L) = v(0)`
   (`errorSolFlow_periodic_of_eq`).
3. **Elementary exponential FTC damping estimates (`ode_damping_three_bound`)**: explicit bounds
   for `∫_0^L (L - t)^k e^{-3 (L - t)} dt` (`k = 0, 1, 2`) and `1 - cos (λ² y) ≤ (λ²(L-y))²/2`.

## Main declarations

* `Papers.arxiv_2608_05677.cutoffId`
* `Papers.arxiv_2608_05677.errorSolFlow`, `Papers.arxiv_2608_05677.errorSolFlowDeriv`
* `Papers.arxiv_2608_05677.hasDerivAt_errorSolFlow`,
  `Papers.arxiv_2608_05677.contDiff_two_errorSolFlow`,
  `Papers.arxiv_2608_05677.errorSolFlow_eq_of_hasDerivAt`,
  `Papers.arxiv_2608_05677.errorSolFlow_periodic_of_eq`
* `Papers.arxiv_2608_05677.continuous_errorSolFlow_param`,
  `Papers.arxiv_2608_05677.continuousOn_errorSolFlowDeriv`,
  `Papers.arxiv_2608_05677.continuous_errorSolFlowDeriv_param`,
  `Papers.arxiv_2608_05677.hasDerivAt_errorSolFlowDeriv`
* `Papers.arxiv_2608_05677.local_error_cauchy`
* `Papers.arxiv_2608_05677.ode_damping_three_bound`,
  `Papers.arxiv_2608_05677.one_sub_cos_dist_two_pi_le`

## Source correspondence

* Section 3.1 (`Lemma 3.1`, `\eqref{4.3}`–`\eqref{4.4}`, `\eqref{44.9}`–`\eqref{4.11}`) and
  Section 3.2 (`Lemma 3.3`, `\eqref{6.3}`–`\eqref{6.4}`, `\eqref{6.9}`–`\eqref{6.11}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_05677

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Real

/-! ### Smooth compactly-supported identity cutoff `cutoffId` -/

section CutoffIdSection

/-- Smooth cutoff `cutoffId R s = Real.smoothTransition ((R + 1)^2 - s^2) * s`: equals `s` on
`[-R, R]` (and in a neighborhood when `R > 0`) and vanishes for `|s| ≥ R + 1`. -/
def cutoffId (R s : ℝ) : ℝ :=
  Real.smoothTransition ((R + 1) ^ 2 - s ^ 2) * s

theorem cutoffId_def (R : ℝ) :
    cutoffId R = fun s ↦ Real.smoothTransition ((R + 1) ^ 2 - s ^ 2) * s := by
  ext s; rw [cutoffId]

theorem cutoffId_apply (R s : ℝ) :
    cutoffId R s = Real.smoothTransition ((R + 1) ^ 2 - s ^ 2) * s := by
  rw [cutoffId]

theorem contDiff_cutoffId (R : ℝ) : ContDiff ℝ ∞ (cutoffId R) := by
  rw [cutoffId_def]
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).mul
    contDiff_id

theorem cutoffId_eventuallyEq_id {R s : ℝ} (hR : 0 < R) (hs : |s| ≤ R) :
    cutoffId R =ᶠ[𝓝 s] id := by
  have hcont : Continuous (fun t : ℝ ↦ (R + 1) ^ 2 - t ^ 2) := by fun_prop
  have hpos : 1 < (R + 1) ^ 2 - s ^ 2 := by
    have hss : s ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR.le])
    nlinarith
  have hev : ∀ᶠ t in 𝓝 s, 1 < (R + 1) ^ 2 - t ^ 2 :=
    hcont.continuousAt.eventually (lt_mem_nhds hpos)
  refine hev.mono fun t ht ↦ ?_
  rw [cutoffId_apply, Real.smoothTransition.one_of_one_le ht.le, one_mul, id_eq]

theorem cutoffId_eq_self {R s : ℝ} (hR : 0 ≤ R) (hs : |s| ≤ R) : cutoffId R s = s := by
  have hss : s ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
  have h1 : 1 ≤ (R + 1) ^ 2 - s ^ 2 := by nlinarith
  rw [cutoffId_apply, Real.smoothTransition.one_of_one_le h1, one_mul]

theorem deriv_cutoffId_eq_one {R s : ℝ} (hR : 0 < R) (hs : |s| ≤ R) :
    deriv (cutoffId R) s = 1 := by
  simp [(cutoffId_eventuallyEq_id hR hs).deriv_eq]

theorem cutoffId_eq_zero {R s : ℝ} (hR : 0 ≤ R) (hs : R + 1 ≤ |s|) : cutoffId R s = 0 := by
  have hss : (R + 1) ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith)])
  have h0 : (R + 1) ^ 2 - s ^ 2 ≤ 0 := by linarith
  rw [cutoffId_apply, Real.smoothTransition.zero_of_nonpos h0, zero_mul]

theorem abs_cutoffId_le {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : |cutoffId R s| ≤ R + 1 := by
  by_cases hs : |s| ≤ R + 1
  · rw [cutoffId_apply, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc Real.smoothTransition ((R + 1) ^ 2 - s ^ 2) * |s|
        ≤ 1 * (R + 1) := mul_le_mul (Real.smoothTransition.le_one _) hs (abs_nonneg s) zero_le_one
      _ = R + 1 := one_mul _
  · push Not at hs
    rw [cutoffId_eq_zero hR hs.le, abs_zero]
    linarith

theorem cutoffId_deriv_bound (R : ℝ) :
    ∃ M > 0, ∀ s : ℝ, |deriv (cutoffId R) s| ≤ M ∧ |deriv (fun t ↦ cutoffId R t ^ 2) s| ≤ M := by
  have hc1 : Continuous (deriv (cutoffId R)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_cutoffId R)).2.continuous
  have hc2 : Continuous (deriv (fun t ↦ cutoffId R t ^ 2)) :=
    (contDiff_infty_iff_deriv.mp ((contDiff_cutoffId R).pow 2)).2.continuous
  set B : ℝ := max |R| 0 + 2
  have hB_pos : 0 < B := by positivity
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max (max M₁ M₂) 1, by positivity, fun s ↦ ?_⟩
  by_cases hs : |s| ≤ B
  · have hs_mem : s ∈ Icc (-B) B := abs_le.mp hs
    exact ⟨(hM₁ s hs_mem).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hM₂ s hs_mem).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · push Not at hs
    have hev : ∀ᶠ t in 𝓝 s, (R + 1) ^ 2 - t ^ 2 ≤ 0 := by
      have hgt : max |R| 0 + 1 < |s| := by linarith
      have hsq : (R + 1) ^ 2 < s ^ 2 := by
        have hR1 : |R + 1| ≤ max |R| 0 + 1 := by
          calc |R + 1| ≤ |R| + |(1 : ℝ)| := abs_add_le R 1
            _ = |R| + 1 := by norm_num
            _ ≤ max |R| 0 + 1 := by gcongr; exact le_max_left _ _
        exact sq_lt_sq.mpr (hR1.trans_lt hgt)
      exact ((by fun_prop : Continuous fun t : ℝ ↦ (R + 1) ^ 2 - t ^ 2).continuousAt.eventually
        (gt_mem_nhds (by linarith : (R + 1) ^ 2 - s ^ 2 < 0))).mono fun _ ht ↦ ht.le
    have hzero : cutoffId R =ᶠ[𝓝 s] fun _ ↦ 0 := hev.mono fun t ht ↦ by
      rw [cutoffId_apply, Real.smoothTransition.zero_of_nonpos ht, zero_mul]
    have hzero2 : (fun t ↦ cutoffId R t ^ 2) =ᶠ[𝓝 s] fun _ ↦ 0 :=
      hzero.mono fun t ht ↦ by simp [ht]
    rw [hzero.deriv_eq, hzero2.deriv_eq, deriv_const, abs_zero]
    constructor <;> positivity

end CutoffIdSection

/-! ### Global augmented ODE vector field, `errorSolFlow`, and `local_error_cauchy` -/

section FlowSection

private noncomputable def errorAugField (n : ℕ) (lam x₀ R y : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (errorFirstOrderRHS n lam x₀ p.2 y (cutoffId R p.1), 0)

private lemma errorAugField_decomp (n : ℕ) (lam x₀ R : ℝ) :
    let φ₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((lam ^ (2 * n + 2) / 2) * cutoffId R p.1 ^ 2 + p.2, 0)
    let φ₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (cutoffId R p.1, 0)
    let f₀ : ℝ → ℝ × ℝ := fun y ↦
      (scaledErrorAntideriv n lam (lam ^ 2 * y) -
        (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀, 0)
    ∀ y p, errorAugField n lam x₀ R y p =
      f₀ y + φ₁ p + approxSum n (lam ^ 2) (lam ^ 2 * y) • φ₂ p := by
  intro φ₁ φ₂ f₀ y p
  ext
  · simp [errorAugField, errorFirstOrderRHS_apply, φ₁, φ₂, f₀]
    ring
  · simp [errorAugField, φ₁, φ₂, f₀]

private lemma errorAugField_contDiff_iter (n : ℕ) (lam x₀ R : ℝ) :
    (∀ y : ℝ, ContDiff ℝ ∞ (errorAugField n lam x₀ R y)) ∧
    (∀ k : ℕ, Continuous fun q : ℝ × (ℝ × ℝ) ↦
      iteratedFDeriv ℝ k (errorAugField n lam x₀ R q.1) q.2) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, ∀ p : ℝ × ℝ,
      ‖fderiv ℝ (errorAugField n lam x₀ R y) p‖ ≤ K) := by
  let φ₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((lam ^ (2 * n + 2) / 2) * cutoffId R p.1 ^ 2 + p.2, 0)
  let φ₂ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (cutoffId R p.1, 0)
  let f₀ : ℝ → ℝ × ℝ := fun y ↦
    (scaledErrorAntideriv n lam (lam ^ 2 * y) -
      (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀, 0)
  let a : ℝ → ℝ := fun y ↦ approxSum n (lam ^ 2) (lam ^ 2 * y)
  have hφ₁ : ContDiff ℝ ∞ φ₁ :=
    (((contDiff_const.mul (((contDiff_cutoffId R).comp contDiff_fst).pow 2)).add
      contDiff_snd).prodMk contDiff_const)
  have hφ₂ : ContDiff ℝ ∞ φ₂ := ((contDiff_cutoffId R).comp contDiff_fst).prodMk contDiff_const
  have ha_c : Continuous a := (contDiff_approxSum n (lam ^ 2)).continuous.comp
    (continuous_const.mul continuous_id)
  have hf₀_c : Continuous f₀ :=
    ((((((contDiff_scaledErrorAntideriv n lam).continuous.comp
      (continuous_const.mul continuous_id)).sub continuous_const).sub
        continuous_const).prodMk continuous_const))
  have hcd : ∀ y : ℝ, ContDiff ℝ ∞ (errorAugField n lam x₀ R y) := fun y ↦ by
    have heq : errorAugField n lam x₀ R y = fun p ↦ f₀ y + φ₁ p + a y • φ₂ p :=
      funext (errorAugField_decomp n lam x₀ R y)
    rw [heq]
    exact (contDiff_const.add hφ₁).add (hφ₂.const_smul (a y))
  refine ⟨hcd, ?_, ?_⟩
  · intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have heq : (fun q : ℝ × (ℝ × ℝ) ↦
          iteratedFDeriv ℝ 0 (errorAugField n lam x₀ R q.1) q.2) =
          (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm ∘
            fun q : ℝ × (ℝ × ℝ) ↦ errorAugField n lam x₀ R q.1 q.2 := by
        funext q
        refine ContinuousMultilinearMap.ext fun v ↦ ?_
        simp [continuousMultilinearCurryFin0_symm_apply]
      rw [heq]
      refine (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp ?_
      have heq' : (fun q : ℝ × (ℝ × ℝ) ↦ errorAugField n lam x₀ R q.1 q.2) =
          fun q ↦ f₀ q.1 + φ₁ q.2 + a q.1 • φ₂ q.2 :=
        funext fun q ↦ errorAugField_decomp n lam x₀ R q.1 q.2
      rw [heq']
      exact ((hf₀_c.comp continuous_fst).add (hφ₁.continuous.comp continuous_snd)).add
        ((ha_c.comp continuous_fst).smul (hφ₂.continuous.comp continuous_snd))
    · have hiter_eq : ∀ q : ℝ × (ℝ × ℝ),
          iteratedFDeriv ℝ k (errorAugField n lam x₀ R q.1) q.2 =
            iteratedFDeriv ℝ k φ₁ q.2 + a q.1 • iteratedFDeriv ℝ k φ₂ q.2 := by
        intro q
        have hfun : errorAugField n lam x₀ R q.1 =
            (fun _ : ℝ × ℝ ↦ f₀ q.1) + (φ₁ + a q.1 • φ₂) := by
          funext p
          change errorAugField n lam x₀ R q.1 p = f₀ q.1 + (φ₁ p + a q.1 • φ₂ p)
          rw [errorAugField_decomp n lam x₀ R q.1 p, add_assoc]
        have hg_cd : ContDiff ℝ k (a q.1 • φ₂) := (hφ₂.of_le (by simp)).const_smul (a q.1)
        have hsum_cd : ContDiff ℝ k (φ₁ + a q.1 • φ₂) :=
          (hφ₁.of_le (by simp)).add hg_cd
        rw [hfun, iteratedFDeriv_add contDiff_const hsum_cd, Pi.add_apply,
          iteratedFDeriv_const_of_ne hk, Pi.zero_apply, zero_add,
          iteratedFDeriv_add (hφ₁.of_le (by simp)) hg_cd,
          Pi.add_apply, iteratedFDeriv_const_smul_apply ((hφ₂.of_le (by simp)).contDiffAt)]
      rw [funext hiter_eq]
      exact ((hφ₁.continuous_iteratedFDeriv (by simp)).comp continuous_snd).add
        ((ha_c.comp continuous_fst).smul
          ((hφ₂.continuous_iteratedFDeriv (by simp)).comp continuous_snd))
  · obtain ⟨M, hM, hMb⟩ := cutoffId_deriv_bound R
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      (contDiff_approxSum n (lam ^ 2)).continuous.continuousOn
    have ha_bd : ∀ y : ℝ, |a y| ≤ max B 1 := fun y ↦ by
      obtain ⟨x', hx', hxx'⟩ := (periodic_approxSum n (lam ^ 2)).exists_mem_Ico₀
        Real.two_pi_pos (lam ^ 2 * y)
      dsimp only [a]
      rw [hxx']
      exact (hB x' (Ico_subset_Icc_self hx')).trans (le_max_left _ _)
    have hK1 : ∀ p : ℝ × ℝ, ‖fderiv ℝ φ₁ p‖ ≤ |lam ^ (2 * n + 2) / 2| * M + 1 := fun p ↦ by
      let L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ ∘L
        ContinuousLinearMap.fst ℝ ℝ ℝ
      let L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ ∘L
        ContinuousLinearMap.snd ℝ ℝ ℝ
      have hfd1 : HasDerivAt (fun s : ℝ ↦ cutoffId R s ^ 2)
          (deriv (fun s ↦ cutoffId R s ^ 2) p.1) p.1 :=
        (((contDiff_cutoffId R).pow 2).differentiable (by simp) p.1).hasDerivAt
      have hfd_fst : HasFDerivAt (fun q : ℝ × ℝ ↦ (lam ^ (2 * n + 2) / 2) * cutoffId R q.1 ^ 2)
          (((lam ^ (2 * n + 2) / 2) * deriv (fun s ↦ cutoffId R s ^ 2) p.1) •
            ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have hcomp : HasDerivAt (fun s ↦ (lam ^ (2 * n + 2) / 2) * cutoffId R s ^ 2)
            ((lam ^ (2 * n + 2) / 2) * deriv (fun s ↦ cutoffId R s ^ 2) p.1) p.1 :=
          hfd1.const_mul _
        exact hcomp.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hfd_snd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hfd_φ₁ : HasFDerivAt φ₁
          (((lam ^ (2 * n + 2) / 2) * deriv (fun s ↦ cutoffId R s ^ 2) p.1) • L₁ + L₂) p := by
        have hsum := hfd_fst.add hfd_snd
        have hprod := (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.comp p hsum
        refine hprod.congr_fderiv ?_
        ext <;> simp [L₁, L₂]
      rw [hfd_φ₁.fderiv]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hL₁ : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
          simp [L₁, Prod.norm_def]
        calc |lam ^ (2 * n + 2) / 2| * |deriv (fun s ↦ cutoffId R s ^ 2) p.1| * ‖L₁‖
            ≤ |lam ^ (2 * n + 2) / 2| * M * 1 := by
              gcongr
              exact (hMb p.1).2
          _ = |lam ^ (2 * n + 2) / 2| * M := mul_one _
      · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
          simp [L₂, Prod.norm_def]
    have hK2 : ∀ p : ℝ × ℝ, ‖fderiv ℝ φ₂ p‖ ≤ M := fun p ↦ by
      let L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ ∘L
        ContinuousLinearMap.fst ℝ ℝ ℝ
      have hfd : HasDerivAt (cutoffId R) (deriv (cutoffId R) p.1) p.1 :=
        ((contDiff_cutoffId R).differentiable (by simp) p.1).hasDerivAt
      have hcomp := hfd.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hfd_φ₂ : HasFDerivAt φ₂ (deriv (cutoffId R) p.1 • L₁) p := by
        have hp := (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.comp p hcomp
        exact hp.congr_fderiv (by ext <;> simp [L₁])
      rw [hfd_φ₂.fderiv, norm_smul, Real.norm_eq_abs]
      have hL₁ : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
        simp [L₁, Prod.norm_def]
      calc |deriv (cutoffId R) p.1| * ‖L₁‖
          ≤ M * 1 := mul_le_mul (hMb p.1).1 hL₁ (norm_nonneg _) hM.le
        _ = M := mul_one _
    refine ⟨(|lam ^ (2 * n + 2) / 2| * M + 1) + max B 1 * M, by positivity, fun y p ↦ ?_⟩
    have heq : errorAugField n lam x₀ R y = fun q ↦ f₀ y + φ₁ q + a y • φ₂ q :=
      funext (errorAugField_decomp n lam x₀ R y)
    have hfd_tot : HasFDerivAt (errorAugField n lam x₀ R y)
        (fderiv ℝ φ₁ p + a y • fderiv ℝ φ₂ p) p := by
      rw [heq]
      have h1 : HasFDerivAt (fun q ↦ f₀ y + φ₁ q) (fderiv ℝ φ₁ p) p := by
        simpa using (hasFDerivAt_const (f₀ y) p).fun_add
          ((hφ₁.differentiable (by simp) p).hasFDerivAt)
      exact h1.fun_add (((hφ₂.differentiable (by simp) p).hasFDerivAt).const_smul (a y))
    rw [hfd_tot.fderiv]
    refine (norm_add_le _ _).trans (add_le_add (hK1 p) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (ha_bd y) (hK2 p) (norm_nonneg _) (by positivity)

private lemma errorAugField_lip (n : ℕ) (lam x₀ R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ Continuous (Function.uncurry (errorAugField n lam x₀ R)) ∧
      ∀ y : ℝ, ∀ p₁ p₂ : ℝ × ℝ,
        ‖errorAugField n lam x₀ R y p₁ - errorAugField n lam x₀ R y p₂‖ ≤ K * ‖p₁ - p₂‖ := by
  obtain ⟨hcd, hiter, K, hK, hbd⟩ := errorAugField_contDiff_iter n lam x₀ R
  have hcont : Continuous (Function.uncurry (errorAugField n lam x₀ R)) := by
    have heq : Function.uncurry (errorAugField n lam x₀ R) =
        continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ) ∘
          fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ 0 (errorAugField n lam x₀ R q.1) q.2 := by
      ext ⟨y, p⟩ <;> simp [Function.uncurry, continuousMultilinearCurryFin0_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).continuous.comp (hiter 0)
  refine ⟨K, hK, hcont, fun y p₁ p₂ ↦ ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hcd y).differentiable (by simp) z) (fun z _ ↦ hbd y z) (mem_univ p₂) (mem_univ p₁)

/-- Global solution flow `v(y, y₀)` of the cutoff first-order ODE
`v'(y) = errorFirstOrderRHS n lam x₀ y₀ y (cutoffId R (v y))`, `v(0) = x₀`. -/
def errorSolFlow (n : ℕ) (lam x₀ y₀ R y : ℝ) : ℝ :=
  (ODE.nonautFlowGlobal (errorAugField n lam x₀ R) 0 (x₀, y₀) y).1

/-- Shooting derivative `∂_{y₀} errorSolFlow n lam x₀ y₀ R y`. -/
def errorSolFlowDeriv (n : ℕ) (lam x₀ y₀ R y : ℝ) : ℝ :=
  deriv (fun z ↦ errorSolFlow n lam x₀ z R y) y₀

@[simp]
theorem errorSolFlow_zero_arg (n : ℕ) (lam x₀ y₀ R : ℝ) :
    errorSolFlow n lam x₀ y₀ R 0 = x₀ := by
  rw [errorSolFlow, ODE.nonautFlowGlobal_init]

private lemma errorAugFlow_snd (n : ℕ) (lam x₀ y₀ R y : ℝ) :
    (ODE.nonautFlowGlobal (errorAugField n lam x₀ R) 0 (x₀, y₀) y).2 = y₀ := by
  obtain ⟨_, _, hcont, hlip⟩ := errorAugField_lip n lam x₀ R
  let g : ℝ → ℝ := fun t ↦ (ODE.nonautFlowGlobal (errorAugField n lam x₀ R) 0 (x₀, y₀) t).2
  have hg_d : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hfl := ODE.hasDerivAt_nonautFlowGlobal hcont hlip 0 (x₀, y₀) t
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hfl
    simpa only [g, errorAugField, ContinuousLinearMap.coe_snd', Function.comp_def] using hsnd
  have hg0 : g 0 = y₀ := by simp [g]
  exact (is_const_of_deriv_eq_zero (fun t ↦ (hg_d t).differentiableAt)
    (fun t ↦ (hg_d t).deriv) y 0).trans hg0

theorem hasDerivAt_errorSolFlow (n : ℕ) (lam x₀ y₀ R y : ℝ) :
    HasDerivAt (errorSolFlow n lam x₀ y₀ R)
      (errorFirstOrderRHS n lam x₀ y₀ y (cutoffId R (errorSolFlow n lam x₀ y₀ R y))) y := by
  obtain ⟨_, _, hcont, hlip⟩ := errorAugField_lip n lam x₀ R
  have hfl := ODE.hasDerivAt_nonautFlowGlobal hcont hlip 0 (x₀, y₀) y
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y hfl
  change HasDerivAt (errorSolFlow n lam x₀ y₀ R)
    (errorFirstOrderRHS n lam x₀
      ((ODE.nonautFlowGlobal (errorAugField n lam x₀ R) 0 (x₀, y₀) y).2) y
      (cutoffId R (errorSolFlow n lam x₀ y₀ R y))) y at hfst
  rwa [errorAugFlow_snd] at hfst

theorem continuous_errorSolFlow (n : ℕ) (lam x₀ y₀ R : ℝ) :
    Continuous (errorSolFlow n lam x₀ y₀ R) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_errorSolFlow n lam x₀ y₀ R y).continuousAt

theorem contDiff_two_errorSolFlow (n : ℕ) (lam x₀ y₀ R : ℝ) :
    ContDiff ℝ 2 (errorSolFlow n lam x₀ y₀ R) := by
  let v : ℝ → ℝ := errorSolFlow n lam x₀ y₀ R
  have hv_d : ∀ y : ℝ, HasDerivAt v
      (errorFirstOrderRHS n lam x₀ y₀ y (cutoffId R (v y))) y :=
    hasDerivAt_errorSolFlow n lam x₀ y₀ R
  have hderiv_v : deriv v = fun y ↦ errorFirstOrderRHS n lam x₀ y₀ y (cutoffId R (v y)) :=
    funext fun y ↦ (hv_d y).deriv
  have hdiff_v : Differentiable ℝ v := fun y ↦ (hv_d y).differentiableAt
  have hcd_U : ContDiff ℝ 1 (approxSum n (lam ^ 2)) :=
    (contDiff_approxSum n (lam ^ 2)).of_le (by simp)
  have hcd_F : ContDiff ℝ 1 (scaledErrorAntideriv n lam) :=
    (contDiff_scaledErrorAntideriv n lam).of_le (by simp)
  have hcd_cut : ContDiff ℝ 1 (cutoffId R) := (contDiff_cutoffId R).of_le (by simp)
  have hcd_v1 : ContDiff ℝ 1 v := by
    refine contDiff_one_iff_deriv.mpr ⟨hdiff_v, ?_⟩
    rw [hderiv_v]
    have hc1 : Continuous (approxSum n (lam ^ 2)) := (contDiff_approxSum n (lam ^ 2)).continuous
    have hc2 : Continuous (scaledErrorAntideriv n lam) :=
      (contDiff_scaledErrorAntideriv n lam).continuous
    have hc3 : Continuous (cutoffId R) := (contDiff_cutoffId R).continuous
    have hc_v : Continuous v := continuous_errorSolFlow n lam x₀ y₀ R
    have hrhs_eq : (fun y ↦ errorFirstOrderRHS n lam x₀ y₀ y (cutoffId R (v y))) =
        fun y ↦ (lam ^ (2 * n + 2) / 2) * cutoffId R (v y) ^ 2 +
          approxSum n (lam ^ 2) (lam ^ 2 * y) * cutoffId R (v y) +
          scaledErrorAntideriv n lam (lam ^ 2 * y) +
          (y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by
      ext y; rw [errorFirstOrderRHS_apply]; ring
    rw [hrhs_eq]
    fun_prop
  have hcd_deriv : ContDiff ℝ 1 (deriv v) := by
    rw [hderiv_v]
    have hcomp : ContDiff ℝ 1 (fun y ↦ cutoffId R (v y)) := hcd_cut.comp hcd_v1
    have hU : ContDiff ℝ 1 (fun y ↦ approxSum n (lam ^ 2) (lam ^ 2 * y)) :=
      hcd_U.comp (contDiff_const.mul contDiff_id)
    have hF : ContDiff ℝ 1 (fun y ↦ scaledErrorAntideriv n lam (lam ^ 2 * y)) :=
      hcd_F.comp (contDiff_const.mul contDiff_id)
    have heq : (fun y ↦ errorFirstOrderRHS n lam x₀ y₀ y (cutoffId R (v y))) =
        fun y ↦ (lam ^ (2 * n + 2) / 2) * cutoffId R (v y) ^ 2 +
          approxSum n (lam ^ 2) (lam ^ 2 * y) * cutoffId R (v y) +
          scaledErrorAntideriv n lam (lam ^ 2 * y) +
          (y₀ - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by
      ext y; rw [errorFirstOrderRHS_apply]; ring
    rw [heq]
    exact (((contDiff_const.mul (hcomp.pow 2)).add (hU.mul hcomp)).add hF).add contDiff_const
  rw [show (2 : ℕ∞ω) = (1 + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv]
  exact ⟨hdiff_v, by simp, hcd_deriv⟩

theorem hasDerivAt_errorSolFlow_of_bound {n : ℕ} {lam x₀ y₀ R y : ℝ} (hR : 0 ≤ R)
    (hy : |errorSolFlow n lam x₀ y₀ R y| ≤ R) :
    HasDerivAt (errorSolFlow n lam x₀ y₀ R)
      (errorFirstOrderRHS n lam x₀ y₀ y (errorSolFlow n lam x₀ y₀ R y)) y := by
  have hd := hasDerivAt_errorSolFlow n lam x₀ y₀ R y
  rwa [cutoffId_eq_self hR hy] at hd

theorem errorSolFlow_eq_of_hasDerivAt {n : ℕ} {lam x₀ y₀ R a b : ℝ} (hR : 0 ≤ R)
    (h0 : (0 : ℝ) ∈ Icc a b) {w : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc a b)) (hw0 : w 0 = x₀)
    (hw_bd : ∀ t ∈ Icc a b, |w t| ≤ R)
    (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (errorFirstOrderRHS n lam x₀ y₀ t (w t)) t) :
    EqOn w (errorSolFlow n lam x₀ y₀ R) (Icc a b) := by
  obtain ⟨_, _, hcont, hlip⟩ := errorAugField_lip n lam x₀ R
  let γ : ℝ → ℝ × ℝ := fun t ↦ (w t, y₀)
  have hγ_init : γ 0 = (x₀, y₀) := by simp [γ, hw0]
  have hγ_deriv : ∀ t ∈ Ioo a b, HasDerivAt γ (errorAugField n lam x₀ R t (γ t)) t := by
    intro t ht
    have hd := hw_deriv t ht
    dsimp only [errorAugField, γ]
    rw [cutoffId_eq_self hR (hw_bd t (Ioo_subset_Icc_self ht))]
    exact hd.prodMk (hasDerivAt_const t y₀)
  have hγ_eq := ODE.eq_nonautFlow_of_hasDerivAt h0 hcont.continuousOn (fun τ _ ↦ hlip τ)
    (hw_cont.prodMk continuousOn_const) hγ_init hγ_deriv
  intro t ht
  have heq := hγ_eq ht
  rw [← ODE.nonautFlowGlobal_eq_nonautFlow h0 ht hcont.continuousOn (fun τ _ ↦ hlip τ) (x₀, y₀)]
    at heq
  exact congrArg Prod.fst heq

/-- If `v = errorSolFlow n lam x₀ y₀ R` stays in `[-R, R]` on `[0, L]` (`L = 2π/λ²`) and
satisfies `v L = x₀`, then `v` extends globally to an `L`-periodic `C²` solution of
`\eqref{4.2}` / `\eqref{6.2}` on all `ℝ` with `|v y| ≤ R` everywhere. -/
theorem errorSolFlow_periodic_of_eq {n : ℕ} {lam x₀ y₀ R : ℝ} (hlam : lam ≠ 0) (hR : 0 ≤ R)
    (hbd : ∀ y ∈ Icc (0 : ℝ) (2 * π / lam ^ 2), |errorSolFlow n lam x₀ y₀ R y| ≤ R)
    (hper_end : errorSolFlow n lam x₀ y₀ R (2 * π / lam ^ 2) = x₀) :
    Function.Periodic (errorSolFlow n lam x₀ y₀ R) (2 * π / lam ^ 2) ∧
      ContDiff ℝ 2 (errorSolFlow n lam x₀ y₀ R) ∧
      (∀ y : ℝ, |errorSolFlow n lam x₀ y₀ R y| ≤ R) ∧
      (∀ y : ℝ, errorSecondOrderLHS n lam (errorSolFlow n lam x₀ y₀ R) y = 0) := by
  set L : ℝ := 2 * π / lam ^ 2
  have hL : 0 < L := div_pos Real.two_pi_pos (sq_pos_of_ne_zero hlam)
  obtain ⟨_, _, hcont, hlip⟩ := errorAugField_lip n lam x₀ R
  let γ : ℝ → ℝ × ℝ := fun y ↦
    ODE.nonautFlowGlobal (errorAugField n lam x₀ R) 0 (x₀, y₀) (y + L)
  have hγ_init : γ 0 = (x₀, y₀) := by
    dsimp only [γ]
    rw [zero_add]
    ext
    · exact hper_end
    · exact errorAugFlow_snd n lam x₀ y₀ R L
  have hγ_deriv : ∀ y : ℝ, HasDerivAt γ (errorAugField n lam x₀ R y (γ y)) y := fun y ↦ by
    have h1 := ODE.hasDerivAt_nonautFlowGlobal hcont hlip 0 (x₀, y₀) (y + L)
    have hadd : HasDerivAt (fun z : ℝ ↦ z + L) 1 y := by
      simpa using (hasDerivAt_id y).add_const L
    have hcomp := (h1.scomp y hadd).congr_deriv (one_smul ℝ _)
    simp only [Function.comp_def] at hcomp
    have hfield : errorAugField n lam x₀ R (y + L) (γ y) = errorAugField n lam x₀ R y (γ y) := by
      ext
      · exact periodic_errorFirstOrderRHS n hlam x₀ (γ y).2 y (cutoffId R (γ y).1)
      · rfl
    rwa [hfield] at hcomp
  have hper_flow : Function.Periodic (errorSolFlow n lam x₀ y₀ R) L := fun y ↦ by
    have heq := ODE.eq_nonautFlowGlobal_of_hasDerivAt hcont hlip hγ_init hγ_deriv y
    exact congrArg Prod.fst heq
  have hbd_all : ∀ y : ℝ, |errorSolFlow n lam x₀ y₀ R y| ≤ R := fun y ↦ by
    obtain ⟨y', hy', hyy'⟩ := hper_flow.exists_mem_Ico₀ hL y
    rw [hyy']
    exact hbd y' (Ico_subset_Icc_self hy')
  have hode1 : ∀ y : ℝ, HasDerivAt (errorSolFlow n lam x₀ y₀ R)
      (errorFirstOrderRHS n lam x₀ y₀ y (errorSolFlow n lam x₀ y₀ R y)) y := fun y ↦
    hasDerivAt_errorSolFlow_of_bound hR (hbd_all y)
  obtain ⟨hcd2, hode2⟩ := firstOrder_implies_secondOrder_global hode1
  exact ⟨hper_flow, hcd2, hbd_all, hode2⟩

/-- Local Cauchy problem (`Lemma 3.1` / `Lemma 3.3`, `\eqref{4.3}` / `\eqref{6.3}`): for any
`lam ≠ 0`, `x₀`, `y₀`, there exists `T > 0` such that `\eqref{4.3}` / `\eqref{6.3}` has a unique
`C²` solution on `[0, T)`. -/
theorem local_error_cauchy (n : ℕ) {lam : ℝ} (_hlam : lam ≠ 0) (x₀ y₀ : ℝ) :
    ∃ T > 0, ∃ v : ℝ → ℝ,
      ContDiff ℝ 2 v ∧ v 0 = x₀ ∧ deriv v 0 = y₀ ∧
        (∀ y ∈ Ico (0 : ℝ) T, errorSecondOrderLHS n lam v y = 0) ∧
        ∀ w : ℝ → ℝ, w 0 = x₀ → deriv w 0 = y₀ →
          (∀ t ∈ Ico (0 : ℝ) T, DifferentiableAt ℝ w t) →
          ContinuousOn (deriv w) (Ico (0 : ℝ) T) →
          (∀ t ∈ Ioo (0 : ℝ) T,
            DifferentiableAt ℝ (deriv w) t ∧ errorSecondOrderLHS n lam w t = 0) →
          ∀ t ∈ Ico (0 : ℝ) T, w t = v t := by
  set R : ℝ := |x₀| + 1
  have hR : 0 < R := by positivity
  let v : ℝ → ℝ := errorSolFlow n lam x₀ y₀ R
  have hv_cont : Continuous v := continuous_errorSolFlow n lam x₀ y₀ R
  have hv0_lt : |v 0| < R := by
    dsimp only [v]
    rw [errorSolFlow_zero_arg]
    linarith
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), |v y| < R :=
    (continuous_abs.comp hv_cont).continuousAt.eventually (gt_mem_nhds hv0_lt)
  obtain ⟨T, hT, hT_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hv_all_bd : ∀ y ∈ Ioo (-T) T, |v y| < R := fun y hy ↦ by
    apply hT_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact hy
  have hode1_open : ∀ y ∈ Ioo (-T) T,
      HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ y (v y)) y := fun y hy ↦
    hasDerivAt_errorSolFlow_of_bound hR.le (hv_all_bd y hy).le
  have hdv0 : deriv v 0 = y₀ := by
    have hd0 := (hode1_open 0 ⟨by linarith, hT⟩).deriv
    dsimp only [v] at hd0
    rw [errorSolFlow_zero_arg, errorFirstOrderRHS_init] at hd0
    exact hd0
  have hode2_Ico : ∀ y ∈ Ico (0 : ℝ) T, errorSecondOrderLHS n lam v y = 0 := fun y hy ↦ by
    have hev_y : ∀ᶠ t in 𝓝 y, HasDerivAt v (errorFirstOrderRHS n lam x₀ y₀ t (v t)) t :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by linarith [hy.1]) hy.2) hode1_open
    exact (firstOrder_implies_secondOrder_at hev_y).2
  refine ⟨T, hT, v, contDiff_two_errorSolFlow n lam x₀ y₀ R,
    errorSolFlow_zero_arg n lam x₀ y₀ R, hdv0, hode2_Ico, ?_⟩
  intro w hw0 hdw0 hw_diff hdw_cont hdw_ode t ht
  have hw_cont : ContinuousOn w (Icc 0 t) := fun s hs ↦
    (hw_diff s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
  have hw_bd : ∀ s ∈ Icc 0 t, |w s| ≤ R := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁, hs₁, hs₁_gt⟩ := hnot
    let S : Set ℝ := Icc 0 t ∩ (fun s ↦ |w s|) ⁻¹' Ici R
    have hS_closed : IsClosed S :=
      (hw_cont.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    have hS_comp : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc hS_closed
      inter_subset_left
    have hS_ne : S.Nonempty := ⟨s₁, hs₁, hs₁_gt.le⟩
    obtain ⟨s₀, hs₀, hs₀_min⟩ := hS_comp.exists_isLeast hS_ne
    have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀.1.1 with h0 | hpos
      · have hbad : R ≤ |w 0| := h0 ▸ hs₀.2
        rw [hw0] at hbad
        linarith
      · exact hpos
    have hsub_s₀ : Icc 0 s₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt (hs₀.1.2.trans_lt ht.2)⟩
    have hbd_s₀ : ∀ s ∈ Icc 0 s₀, |w s| ≤ R := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · have hlim : Tendsto (fun u ↦ |w u|) (𝓝[<] s) (𝓝 |w s|) :=
          ((hw_diff s (hsub_s₀ hs)).continuousAt.abs).tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with u hu
        by_contra hu_gt
        push Not at hu_gt
        have hu_mem : u ∈ S := ⟨⟨hu.1.le, hu.2.le.trans hs₀.1.2⟩, hu_gt.le⟩
        linarith [hs₀_min hu_mem, hu.2]
      · by_contra hs_gt
        push Not at hs_gt
        have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.trans hs₀.1.2⟩, hs_gt.le⟩
        linarith [hs₀_min hs_mem, hs_lt]
    have hode1_s₀ : ∀ s ∈ Icc 0 s₀, deriv w s = errorFirstOrderRHS n lam x₀ y₀ s (w s) :=
      secondOrder_implies_firstOrder hs₀_pos.le hw0 hdw0
        (fun s hs ↦ hw_diff s (hsub_s₀ hs)) (hdw_cont.mono hsub_s₀)
        (fun s hs ↦ (hdw_ode s ⟨hs.1, hs.2.trans (hs₀.1.2.trans_lt ht.2)⟩).1)
        (fun s hs ↦ (hdw_ode s ⟨hs.1, hs.2.trans (hs₀.1.2.trans_lt ht.2)⟩).2)
    have heq_s₀ : w s₀ = v s₀ := errorSolFlow_eq_of_hasDerivAt hR.le
      ⟨le_rfl, hs₀_pos.le⟩ (hw_cont.mono (Icc_subset_Icc_right hs₀.1.2)) hw0 hbd_s₀
      (fun s hs ↦ by
        rw [← hode1_s₀ s (Ioo_subset_Icc_self hs)]
        exact (hw_diff s (hsub_s₀ (Ioo_subset_Icc_self hs))).hasDerivAt)
      ⟨hs₀_pos.le, le_rfl⟩
    have hv_lt := hv_all_bd s₀ ⟨by linarith, hs₀.1.2.trans_lt ht.2⟩
    have hs₀_R : R ≤ |w s₀| := hs₀.2
    rw [heq_s₀] at hs₀_R
    linarith
  have hsub_t : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hode1_t : ∀ s ∈ Icc 0 t, deriv w s = errorFirstOrderRHS n lam x₀ y₀ s (w s) :=
    secondOrder_implies_firstOrder ht.1 hw0 hdw0
      (fun s hs ↦ hw_diff s (hsub_t hs)) (hdw_cont.mono hsub_t)
      (fun s hs ↦ (hdw_ode s ⟨hs.1, hs.2.trans ht.2⟩).1)
      (fun s hs ↦ (hdw_ode s ⟨hs.1, hs.2.trans ht.2⟩).2)
  exact errorSolFlow_eq_of_hasDerivAt hR.le ⟨le_rfl, ht.1⟩ hw_cont hw0 hw_bd
    (fun s hs ↦ by
      rw [← hode1_t s (Ioo_subset_Icc_self hs)]
      exact (hw_diff s (hsub_t (Ioo_subset_Icc_self hs))).hasDerivAt)
    ⟨ht.1, le_rfl⟩

end FlowSection

/-! ### Parameter regularity (`C^∞` in `y₀`) and variational ODE (`\eqref{4.11}`, `\eqref{6.11}`) -/

section ParameterVariationalSection

private noncomputable def projFstPath (a b : ℝ) : C(Icc a b, ℝ × ℝ) →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun t ↦ (f t).1, continuous_fst.comp f.continuous⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 fun f ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun t ↦ ?_
      exact (norm_fst_le (f t)).trans (ContinuousMap.norm_coe_le_norm f t)

private lemma contDiff_errorSolFlow_path (n : ℕ) (lam x₀ R : ℝ) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b) :
    ContDiff ℝ ∞ (fun z : ℝ ↦
      (⟨fun t : Icc a b ↦ errorSolFlow n lam x₀ z R t,
        (continuous_errorSolFlow n lam x₀ z R).continuousOn.comp_continuous continuous_subtype_val
          fun t ↦ t.2⟩ : C(Icc a b, ℝ))) := by
  obtain ⟨hcd, hiter, K, _, hbd⟩ := errorAugField_contDiff_iter n lam x₀ R
  obtain ⟨_, _, hcont, hlip⟩ := errorAugField_lip n lam x₀ R
  have hpath := ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) h0
    hcont.continuousOn
    (fun t _ ↦ by
      have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ∞ := by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
      simpa [htop] using hcd t)
    (fun k _ ↦ (hiter k).continuousOn)
    (fun t _ p₁ p₂ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hcd t).differentiable (by simp) w) (fun w _ ↦ hbd t w)
      (mem_univ p₂) (mem_univ p₁))
  have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ∞ := by rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  rw [htop] at hpath
  have hline : ContDiff ℝ ∞ (fun z : ℝ ↦ (x₀, z)) := contDiff_const.prodMk contDiff_id
  have hcomp := (projFstPath a b).contDiff.comp (hpath.comp hline)
  have heq : (fun z : ℝ ↦
      (⟨fun t : Icc a b ↦ errorSolFlow n lam x₀ z R t,
        (continuous_errorSolFlow n lam x₀ z R).continuousOn.comp_continuous continuous_subtype_val
          fun t ↦ t.2⟩ : C(Icc a b, ℝ))) =
      fun z : ℝ ↦ projFstPath a b (⟨fun t : Icc a b ↦
        ODE.nonautFlow (errorAugField n lam x₀ R) a b 0 (x₀, z) t,
      (ODE.continuousOn_nonautFlow h0 hcont.continuousOn (fun τ _ ↦ hlip τ)
        (x₀, z)).comp_continuous continuous_subtype_val fun t ↦ t.2⟩) := by
    ext z t
    have hfl := ODE.nonautFlowGlobal_eq_nonautFlow h0 t.2 hcont.continuousOn (fun τ _ ↦ hlip τ)
      (x₀, z)
    exact congrArg Prod.fst hfl
  rw [heq]
  exact hcomp

theorem contDiff_errorSolFlow_param (n : ℕ) (lam x₀ R y : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ ↦ errorSolFlow n lam x₀ z R y) := by
  let a : ℝ := min 0 y
  let b : ℝ := max 0 y
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hy : y ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  exact (ContinuousMap.evalCLM (R := ℝ) (⟨y, hy⟩ : Icc a b)).contDiff.comp
    (contDiff_errorSolFlow_path n lam x₀ R h0)

theorem continuousOn_errorSolFlowDeriv (n : ℕ) (lam x₀ y₀ R : ℝ) {a b : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) :
    ContinuousOn (errorSolFlowDeriv n lam x₀ y₀ R) (Icc a b) := by
  have hpath := contDiff_errorSolFlow_path n lam x₀ R h0
  let Ψ : ℝ → C(Icc a b, ℝ) := fun z ↦ ⟨fun t : Icc a b ↦ errorSolFlow n lam x₀ z R t,
    (continuous_errorSolFlow n lam x₀ z R).continuousOn.comp_continuous continuous_subtype_val
      fun t ↦ t.2⟩
  have hΨ_d : HasDerivAt Ψ (deriv Ψ y₀) y₀ := (hpath.differentiable (by simp) y₀).hasDerivAt
  have hcont_sub : Continuous fun t : Icc a b ↦ errorSolFlowDeriv n lam x₀ y₀ R t := by
    have heq : (fun t : Icc a b ↦ errorSolFlowDeriv n lam x₀ y₀ R t) = fun t ↦ deriv Ψ y₀ t := by
      ext t
      have hpt := (ContinuousMap.evalCLM (R := ℝ) t).hasFDerivAt.comp_hasDerivAt y₀ hΨ_d
      exact hpt.deriv
    rw [heq]
    exact (deriv Ψ y₀).continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub

theorem continuous_errorSolFlow_param (n : ℕ) (lam x₀ R : ℝ) :
    Continuous (Function.uncurry fun y₀ y ↦ errorSolFlow n lam x₀ y₀ R y) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, y⟩
  let M : ℝ := |y| + 1
  have hM : -M ≤ M := by linarith [abs_nonneg y]
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩
  have hpath := contDiff_errorSolFlow_path n lam x₀ R h0
  let Ψ : ℝ → C(Icc (-M) M, ℝ) := fun z ↦ ⟨fun t : Icc (-M) M ↦ errorSolFlow n lam x₀ z R t,
    (continuous_errorSolFlow n lam x₀ z R).continuousOn.comp_continuous continuous_subtype_val
      fun t ↦ t.2⟩
  have heval : Continuous fun q : ℝ × ℝ ↦ Ψ q.1 (projIcc (-M) M hM q.2) :=
    continuous_eval.comp (hpath.continuous.prodMap (continuous_projIcc (h := hM)))
  have hev : (fun q : ℝ × ℝ ↦ Ψ q.1 (projIcc (-M) M hM q.2)) =ᶠ[𝓝 (y₀, y)]
      Function.uncurry (fun z t ↦ errorSolFlow n lam x₀ z R t) := by
    have hnh : (univ ×ˢ Ioo (-M) M : Set (ℝ × ℝ)) ∈ 𝓝 (y₀, y) :=
      IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioo)
        ⟨mem_univ _, by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩
    filter_upwards [hnh] with ⟨z, t⟩ ht
    change errorSolFlow n lam x₀ z R (projIcc (-M) M hM t : ℝ) = errorSolFlow n lam x₀ z R t
    rw [projIcc_of_mem hM (Ioo_subset_Icc_self ht.2)]
  exact heval.continuousAt.congr_of_eventuallyEq hev.symm

theorem continuous_errorSolFlowDeriv_param (n : ℕ) (lam x₀ R : ℝ) :
    Continuous (Function.uncurry fun y₀ y ↦ errorSolFlowDeriv n lam x₀ y₀ R y) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, y⟩
  let M : ℝ := |y| + 1
  have hM : -M ≤ M := by linarith [abs_nonneg y]
  have h0 : (0 : ℝ) ∈ Icc (-M) M := ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩
  have hpath := contDiff_errorSolFlow_path n lam x₀ R h0
  let Ψ : ℝ → C(Icc (-M) M, ℝ) := fun z ↦ ⟨fun t : Icc (-M) M ↦ errorSolFlow n lam x₀ z R t,
    (continuous_errorSolFlow n lam x₀ z R).continuousOn.comp_continuous continuous_subtype_val
      fun t ↦ t.2⟩
  have hΨ_c : Continuous (deriv Ψ) := (contDiff_infty_iff_deriv.mp hpath).2.continuous
  have heval : Continuous fun q : ℝ × ℝ ↦ deriv Ψ q.1 (projIcc (-M) M hM q.2) :=
    continuous_eval.comp (hΨ_c.prodMap (continuous_projIcc (h := hM)))
  have hev : (fun q : ℝ × ℝ ↦ deriv Ψ q.1 (projIcc (-M) M hM q.2)) =ᶠ[𝓝 (y₀, y)]
      Function.uncurry (fun z t ↦ errorSolFlowDeriv n lam x₀ z R t) := by
    have hnh : (univ ×ˢ Ioo (-M) M : Set (ℝ × ℝ)) ∈ 𝓝 (y₀, y) :=
      IsOpen.mem_nhds (isOpen_univ.prod isOpen_Ioo)
        ⟨mem_univ _, by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩
    filter_upwards [hnh] with ⟨z, t⟩ ht
    have ht_icc : t ∈ Icc (-M) M := Ioo_subset_Icc_self ht.2
    have hΨ_d : HasDerivAt Ψ (deriv Ψ z) z := (hpath.differentiable (by simp) z).hasDerivAt
    have hcomp :=
      (ContinuousMap.evalCLM (R := ℝ) (⟨t, ht_icc⟩ : Icc (-M) M)).hasFDerivAt.comp_hasDerivAt
        z hΨ_d
    change deriv Ψ z (projIcc (-M) M hM t) = deriv (fun w ↦ errorSolFlow n lam x₀ w R t) z
    rw [projIcc_of_mem hM ht_icc]
    exact hcomp.deriv.symm
  exact heval.continuousAt.congr_of_eventuallyEq hev.symm

private noncomputable def errorRHSIntegrand (n : ℕ) (lam x₀ R z s : ℝ) : ℝ :=
  errorFirstOrderRHS n lam x₀ z s (cutoffId R (errorSolFlow n lam x₀ z R s))

private noncomputable def errorRHSIntegrandDeriv (n : ℕ) (lam x₀ R z s : ℝ) : ℝ :=
  (lam ^ (2 * n + 2) * cutoffId R (errorSolFlow n lam x₀ z R s) +
      approxSum n (lam ^ 2) (lam ^ 2 * s)) *
    deriv (cutoffId R) (errorSolFlow n lam x₀ z R s) * errorSolFlowDeriv n lam x₀ z R s + 1

private lemma continuous_errorRHSIntegrand (n : ℕ) (lam x₀ R z : ℝ) :
    Continuous (errorRHSIntegrand n lam x₀ R z) := by
  have hcU : Continuous (approxSum n (lam ^ 2)) := (contDiff_approxSum n (lam ^ 2)).continuous
  have hcF : Continuous (scaledErrorAntideriv n lam) :=
    (contDiff_scaledErrorAntideriv n lam).continuous
  have hcv : Continuous (fun s ↦ cutoffId R (errorSolFlow n lam x₀ z R s)) :=
    (contDiff_cutoffId R).continuous.comp (continuous_errorSolFlow n lam x₀ z R)
  have heq : errorRHSIntegrand n lam x₀ R z = fun s ↦
      (lam ^ (2 * n + 2) / 2) * cutoffId R (errorSolFlow n lam x₀ z R s) ^ 2 +
        approxSum n (lam ^ 2) (lam ^ 2 * s) * cutoffId R (errorSolFlow n lam x₀ z R s) +
        scaledErrorAntideriv n lam (lam ^ 2 * s) +
        (z - (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by
    ext s; dsimp only [errorRHSIntegrand]; rw [errorFirstOrderRHS_apply]; ring
  rw [heq]
  exact (((continuous_const.mul (hcv.pow 2)).add
    ((hcU.comp (continuous_const.mul continuous_id)).mul hcv)).add
    (hcF.comp (continuous_const.mul continuous_id))).add continuous_const

private lemma continuous_errorRHSIntegrandDeriv (n : ℕ) (lam x₀ R : ℝ) :
    Continuous (Function.uncurry (errorRHSIntegrandDeriv n lam x₀ R)) := by
  have hv_p := continuous_errorSolFlow_param n lam x₀ R
  have hvz_p := continuous_errorSolFlowDeriv_param n lam x₀ R
  have hc_cut : Continuous (cutoffId R) := (contDiff_cutoffId R).continuous
  have hc_dcut : Continuous (deriv (cutoffId R)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_cutoffId R)).2.continuous
  have hcU : Continuous (approxSum n (lam ^ 2)) := (contDiff_approxSum n (lam ^ 2)).continuous
  have heq : Function.uncurry (errorRHSIntegrandDeriv n lam x₀ R) = fun q : ℝ × ℝ ↦
      (lam ^ (2 * n + 2) * cutoffId R (errorSolFlow n lam x₀ q.1 R q.2) +
          approxSum n (lam ^ 2) (lam ^ 2 * q.2)) *
        deriv (cutoffId R) (errorSolFlow n lam x₀ q.1 R q.2) *
        errorSolFlowDeriv n lam x₀ q.1 R q.2 + 1 := by
    ext ⟨z, s⟩; rfl
  rw [heq]
  exact ((((continuous_const.mul (hc_cut.comp hv_p)).add
    (hcU.comp (continuous_const.mul continuous_snd))).mul (hc_dcut.comp hv_p)).mul hvz_p).add
    continuous_const

private lemma hasDerivAt_errorRHSIntegrand (n : ℕ) (lam x₀ R s z : ℝ) :
    HasDerivAt (fun w ↦ errorRHSIntegrand n lam x₀ R w s)
      (errorRHSIntegrandDeriv n lam x₀ R z s) z := by
  have hv_d : HasDerivAt (fun w ↦ errorSolFlow n lam x₀ w R s)
      (errorSolFlowDeriv n lam x₀ z R s) z :=
    ((contDiff_errorSolFlow_param n lam x₀ R s).differentiable (by simp) z).hasDerivAt
  have hcut_d : HasDerivAt (cutoffId R) (deriv (cutoffId R) (errorSolFlow n lam x₀ z R s))
      (errorSolFlow n lam x₀ z R s) :=
    ((contDiff_cutoffId R).differentiable (by simp) _).hasDerivAt
  have hcomp : HasDerivAt (cutoffId R ∘ fun w ↦ errorSolFlow n lam x₀ w R s)
      (deriv (cutoffId R) (errorSolFlow n lam x₀ z R s) * errorSolFlowDeriv n lam x₀ z R s) z :=
    HasDerivAt.comp z hcut_d hv_d
  dsimp only [Function.comp_def] at hcomp
  have heq : (fun w ↦ errorRHSIntegrand n lam x₀ R w s) = fun w ↦
      (lam ^ (2 * n + 2) / 2) * (cutoffId R (errorSolFlow n lam x₀ w R s) *
          cutoffId R (errorSolFlow n lam x₀ w R s)) +
        approxSum n (lam ^ 2) (lam ^ 2 * s) * cutoffId R (errorSolFlow n lam x₀ w R s) + w +
        (scaledErrorAntideriv n lam (lam ^ 2 * s) -
          (lam ^ (2 * n + 2) / 2) * x₀ ^ 2 - approxSum n (lam ^ 2) 0 * x₀) := by
    ext w; dsimp only [errorRHSIntegrand]; rw [errorFirstOrderRHS_apply]; ring
  rw [heq]
  have h1 := (hcomp.mul hcomp).const_mul (lam ^ (2 * n + 2) / 2)
  have h2 := hcomp.const_mul (approxSum n (lam ^ 2) (lam ^ 2 * s))
  refine (((h1.fun_add h2).fun_add (hasDerivAt_id z)).add_const _).congr_deriv ?_
  dsimp only [errorRHSIntegrandDeriv]
  ring

private lemma errorSolFlow_integral_rep (n : ℕ) (lam x₀ R z t : ℝ) :
    errorSolFlow n lam x₀ z R t = x₀ + ∫ s in (0 : ℝ)..t, errorRHSIntegrand n lam x₀ R z s := by
  have hder : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (errorSolFlow n lam x₀ z R) (errorRHSIntegrand n lam x₀ R z s) s := fun s _ ↦
    hasDerivAt_errorSolFlow n lam x₀ z R s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuous_errorRHSIntegrand n lam x₀ R z).intervalIntegrable 0 t)
  rw [errorSolFlow_zero_arg] at hftc
  linarith

private lemma errorSolFlowDeriv_integral_rep (n : ℕ) (lam x₀ y₀ R t : ℝ) :
    errorSolFlowDeriv n lam x₀ y₀ R t =
      ∫ s in (0 : ℝ)..t, errorRHSIntegrandDeriv n lam x₀ R y₀ s := by
  let K : Set ℝ := Metric.closedBall y₀ 1
  have hK_nhds : K ∈ 𝓝 y₀ := Metric.closedBall_mem_nhds y₀ zero_lt_one
  have hGz_cont := continuous_errorRHSIntegrandDeriv n lam x₀ R
  have hcompact : IsCompact (K ×ˢ uIcc (0 : ℝ) t) :=
    (isCompact_closedBall y₀ 1).prod isCompact_uIcc
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hGz_cont.continuousOn
  have hmeas1 : ∀ᶠ z in 𝓝 y₀,
      AEStronglyMeasurable (errorRHSIntegrand n lam x₀ R z) (volume.restrict (uIoc 0 t)) :=
    Eventually.of_forall fun z ↦ (continuous_errorRHSIntegrand n lam x₀ R z).aestronglyMeasurable
  have hint1 : IntervalIntegrable (errorRHSIntegrand n lam x₀ R y₀) volume 0 t :=
    (continuous_errorRHSIntegrand n lam x₀ R y₀).intervalIntegrable 0 t
  have hmeas2 : AEStronglyMeasurable (errorRHSIntegrandDeriv n lam x₀ R y₀)
      (volume.restrict (uIoc 0 t)) := by
    have heq : errorRHSIntegrandDeriv n lam x₀ R y₀ =
        Function.uncurry (errorRHSIntegrandDeriv n lam x₀ R) ∘ fun s ↦ (y₀, s) := rfl
    rw [heq]
    exact (hGz_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
      ∀ z ∈ K, ‖errorRHSIntegrandDeriv n lam x₀ R z s‖ ≤ max B 0 :=
    ae_of_all _ fun s hs z hz ↦ (hB (z, s) ⟨hz, uIoc_subset_uIcc hs⟩).trans (le_max_left _ _)
  have hdiff : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) t →
      ∀ z ∈ K, HasDerivAt (fun w ↦ errorRHSIntegrand n lam x₀ R w s)
        (errorRHSIntegrandDeriv n lam x₀ R z s) z :=
    ae_of_all _ fun s _ z _ ↦ hasDerivAt_errorRHSIntegrand n lam x₀ R s z
  obtain ⟨_, hderiv_int⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hK_nhds hmeas1 hint1 hmeas2 hbound intervalIntegrable_const hdiff
  have hadd := hderiv_int.const_add x₀
  have heq_v : (fun z ↦ x₀ + ∫ s in (0 : ℝ)..t, errorRHSIntegrand n lam x₀ R z s) =
      fun z ↦ errorSolFlow n lam x₀ z R t := by
    ext z; exact (errorSolFlow_integral_rep n lam x₀ R z t).symm
  rw [heq_v] at hadd
  exact hadd.deriv

/-- Variational ODE `\eqref{4.11}` / `\eqref{6.11}`: when `R > 0` and
`|errorSolFlow n lam x₀ y₀ R s| ≤ R` on `[0, L]` (`0 ≤ L`), `z := errorSolFlowDeriv n lam x₀ y₀ R`
satisfies `z 0 = 0`, is `ContinuousOn` `[0, L]`, and satisfies
`z'(t) = (λ^{2n+2} v(t) + U_n(λ², λ² t)) z(t) + 1` for all `t ∈ (0, L)`. -/
theorem hasDerivAt_errorSolFlowDeriv {n : ℕ} {lam x₀ y₀ R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hbd : ∀ s ∈ Icc (0 : ℝ) L, |errorSolFlow n lam x₀ y₀ R s| ≤ R) :
    errorSolFlowDeriv n lam x₀ y₀ R 0 = 0 ∧
      ContinuousOn (errorSolFlowDeriv n lam x₀ y₀ R) (Icc 0 L) ∧
      ∀ t ∈ Ioo (0 : ℝ) L, HasDerivAt (errorSolFlowDeriv n lam x₀ y₀ R)
        ((lam ^ (2 * n + 2) * errorSolFlow n lam x₀ y₀ R t +
          approxSum n (lam ^ 2) (lam ^ 2 * t)) * errorSolFlowDeriv n lam x₀ y₀ R t + 1) t := by
  have hGz_simp : ∀ s ∈ Icc (0 : ℝ) L, errorRHSIntegrandDeriv n lam x₀ R y₀ s =
      (lam ^ (2 * n + 2) * errorSolFlow n lam x₀ y₀ R s +
        approxSum n (lam ^ 2) (lam ^ 2 * s)) * errorSolFlowDeriv n lam x₀ y₀ R s + 1 := by
    intro s hs
    dsimp only [errorRHSIntegrandDeriv]
    rw [cutoffId_eq_self hR.le (hbd s hs), deriv_cutoffId_eq_one hR (hbd s hs), mul_one]
  refine ⟨?_, continuousOn_errorSolFlowDeriv n lam x₀ y₀ R ⟨le_rfl, hL⟩, fun t ht ↦ ?_⟩
  · rw [errorSolFlowDeriv_integral_rep n lam x₀ y₀ R 0, intervalIntegral.integral_same]
  · have hφ_cont : Continuous (fun s ↦ errorRHSIntegrandDeriv n lam x₀ R y₀ s) := by
      have heq : (fun s ↦ errorRHSIntegrandDeriv n lam x₀ R y₀ s) =
          Function.uncurry (errorRHSIntegrandDeriv n lam x₀ R) ∘ fun s ↦ (y₀, s) := rfl
      rw [heq]
      exact (continuous_errorRHSIntegrandDeriv n lam x₀ R).comp
        (continuous_const.prodMk continuous_id)
    have hprim := (hφ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hev : (fun r ↦ ∫ s in (0 : ℝ)..r, errorRHSIntegrandDeriv n lam x₀ R y₀ s) =ᶠ[𝓝 t]
        errorSolFlowDeriv n lam x₀ y₀ R := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact (errorSolFlowDeriv_integral_rep n lam x₀ y₀ R r).symm
    have hder := hprim.congr_of_eventuallyEq hev.symm
    rw [hGz_simp t (Ioo_subset_Icc_self ht)] at hder
    exact hder

end ParameterVariationalSection

/-! ### Elementary exponential FTC damping bounds and trigonometric remainder estimate -/

section DampingEstimatesSection

theorem one_sub_cos_dist_two_pi_le {lam L y : ℝ} (hL : lam ^ 2 * L = 2 * π) :
    |1 - Real.cos (lam ^ 2 * y)| ≤ (lam ^ 2) ^ 2 * (L - y) ^ 2 / 2 := by
  have heq : Real.cos (lam ^ 2 * y) = Real.cos (lam ^ 2 * (L - y)) := by
    calc Real.cos (lam ^ 2 * y) = Real.cos (2 * π - lam ^ 2 * (L - y)) := by
          congr 1; linarith
      _ = Real.cos (lam ^ 2 * (L - y)) := by rw [Real.cos_two_pi_sub]
  have hnn : 0 ≤ 1 - Real.cos (lam ^ 2 * (L - y)) := sub_nonneg.mpr (Real.cos_le_one _)
  rw [heq, abs_of_nonneg hnn]
  have hbd := Real.one_sub_sq_div_two_le_cos (x := lam ^ 2 * (L - y))
  calc 1 - Real.cos (lam ^ 2 * (L - y)) ≤ (lam ^ 2 * (L - y)) ^ 2 / 2 := by linarith
    _ = (lam ^ 2) ^ 2 * (L - y) ^ 2 / 2 := by ring

private lemma integral_exp_neg_three_le {L : ℝ} (_hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, Real.exp (-3 * (L - t)) ≤ 1 / 3 := by
  let F : ℝ → ℝ := fun t ↦ (1 / 3 : ℝ) * Real.exp (-3 * (L - t))
  have hF : ∀ t : ℝ, HasDerivAt F (Real.exp (-3 * (L - t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -3 * (L - s)) 3 t := by
      have hd := (hasDerivAt_const t L).sub (hasDerivAt_id t)
      exact (hd.const_mul (-3)).congr_deriv (by ring)
    exact ((hlin.exp).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t ↦ Real.exp (-3 * (L - t))).intervalIntegrable 0 L)
  rw [hint]
  dsimp only [F]
  rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hpos : 0 ≤ (1 / 3 : ℝ) * Real.exp (-3 * (L - 0)) := by positivity
  linarith

private lemma integral_sub_mul_exp_neg_three_le {L : ℝ} (_hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, (L - t) * Real.exp (-3 * (L - t)) ≤ 1 / 9 := by
  let F : ℝ → ℝ := fun t ↦ ((L - t) / 3 + 1 / 9) * Real.exp (-3 * (L - t))
  have hF : ∀ t : ℝ, HasDerivAt F ((L - t) * Real.exp (-3 * (L - t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -3 * (L - s)) 3 t := by
      have hd := (hasDerivAt_const t L).sub (hasDerivAt_id t)
      exact (hd.const_mul (-3)).congr_deriv (by ring)
    have hpre : HasDerivAt (fun s : ℝ ↦ (L - s) / 3 + 1 / 9) (-(1 / 3 : ℝ)) t := by
      have hd := ((hasDerivAt_const t L).sub (hasDerivAt_id t)).div_const 3
      exact (hd.add_const (1 / 9 : ℝ)).congr_deriv (by ring)
    exact (hpre.mul hlin.exp).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t ↦ (L - t) * Real.exp (-3 * (L - t))).intervalIntegrable 0 L)
  rw [hint]
  dsimp only [F]
  rw [sub_self, zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, sub_zero]
  have hnn : 0 ≤ (L / 3 + 1 / 9) * Real.exp (-3 * L) := by positivity
  linarith

private lemma integral_sq_sub_mul_exp_neg_three_le {L : ℝ} (_hL : 0 ≤ L) :
    ∫ t in (0 : ℝ)..L, (L - t) ^ 2 * Real.exp (-3 * (L - t)) ≤ 2 / 27 := by
  let F : ℝ → ℝ := fun t ↦ ((L - t) ^ 2 / 3 + 2 * (L - t) / 9 + 2 / 27) * Real.exp (-3 * (L - t))
  have hF : ∀ t : ℝ, HasDerivAt F ((L - t) ^ 2 * Real.exp (-3 * (L - t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -3 * (L - s)) 3 t := by
      have hd := (hasDerivAt_const t L).sub (hasDerivAt_id t)
      exact (hd.const_mul (-3)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun s : ℝ ↦ L - s) (-1) t :=
      ((hasDerivAt_const t L).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hpre : HasDerivAt (fun s : ℝ ↦ (L - s) ^ 2 / 3 + 2 * (L - s) / 9 + 2 / 27)
        (-2 * (L - t) / 3 - 2 / 9) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (L - s) * (L - s)) (-2 * (L - t)) t :=
        (hsub.mul hsub).congr_deriv (by ring)
      have h1 := (hsq.div_const 3).fun_add ((hsub.const_mul 2).div_const 9)
      have h2 := h1.add_const (2 / 27 : ℝ)
      have heq : (fun s : ℝ ↦ (L - s) * (L - s) / 3 + 2 * (L - s) / 9 + 2 / 27) =
          fun s ↦ (L - s) ^ 2 / 3 + 2 * (L - s) / 9 + 2 / 27 := by
        ext s; ring
      rw [heq] at h2
      exact h2.congr_deriv (by ring)
    exact (hpre.mul hlin.exp).congr_deriv (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous fun t ↦ (L - t) ^ 2 * Real.exp (-3 * (L - t))).intervalIntegrable
      0 L)
  rw [hint]
  dsimp only [F]
  rw [sub_self, mul_zero]
  norm_num [Real.exp_zero]
  have hnn : 0 ≤ (L ^ 2 / 3 + 2 * L / 9 + 2 / 27) * Real.exp (-(3 * L)) := by positivity
  linarith

/-- Variation-of-constants bound for `-z'(t) - 3 z(t) + q(t) = 0`, `z(0) = 0` on `[0, L]`:
if `|q(t)| ≤ A₀ + A₁ (L - t) + A₂ (L - t)^2`, then `|z(L)| ≤ A₀ / 3 + A₁ / 9 + 2 A₂ / 27`. -/
theorem ode_damping_three_bound {L A₀ A₁ A₂ : ℝ} (hL : 0 ≤ L) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) {z q : ℝ → ℝ} (hz_cont : ContinuousOn z (Icc 0 L))
    (hq_cont : ContinuousOn q (Icc 0 L)) (hz0 : z 0 = 0)
    (hz_deriv : ∀ t ∈ Ioo (0 : ℝ) L, HasDerivAt z (-3 * z t + q t) t)
    (hq_bd : ∀ t ∈ Icc (0 : ℝ) L, |q t| ≤ A₀ + A₁ * (L - t) + A₂ * (L - t) ^ 2) :
    |z L| ≤ A₀ / 3 + A₁ / 9 + 2 * A₂ / 27 := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (3 * t) * z t
  have hh_cont : ContinuousOn h (Icc 0 L) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hz_cont
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) L, HasDerivAt h (Real.exp (3 * t) * q t) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (3 * s)) (3 * Real.exp (3 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
        simpa using (hasDerivAt_id t).const_mul 3
      exact hlin.exp.congr_deriv (by ring)
    exact (hexp.mul (hz_deriv t ht)).congr_deriv (by ring)
  have hq_int : IntervalIntegrable (fun t ↦ Real.exp (3 * t) * q t) volume 0 L :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      hq_cont).intervalIntegrable_of_Icc hL
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hh_cont hh_deriv hq_int
  have hh0 : h 0 = 0 := by simp [h, hz0]
  rw [hh0, sub_zero] at hftc
  have hzL : z L = ∫ t in (0 : ℝ)..L, Real.exp (-3 * (L - t)) * q t := by
    have hmul := congrArg (Real.exp (-3 * L) * ·) hftc.symm
    dsimp only [h] at hmul
    rw [← mul_assoc, ← Real.exp_add, show (-3 * L + 3 * L : ℝ) = 0 by ring, Real.exp_zero,
      one_mul, ← intervalIntegral.integral_const_mul] at hmul
    refine hmul.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hzL]
  have h1 : |∫ t in (0 : ℝ)..L, Real.exp (-3 * (L - t)) * q t| ≤
      ∫ t in (0 : ℝ)..L, |Real.exp (-3 * (L - t)) * q t| :=
    intervalIntegral.abs_integral_le_integral_abs hL
  let Φ : ℝ → ℝ := fun t ↦
    A₀ * Real.exp (-3 * (L - t)) + A₁ * ((L - t) * Real.exp (-3 * (L - t))) +
      A₂ * ((L - t) ^ 2 * Real.exp (-3 * (L - t)))
  have hΦ_eq : Φ = fun t ↦ (A₀ + A₁ * (L - t) + A₂ * (L - t) ^ 2) * Real.exp (-3 * (L - t)) := by
    ext t; dsimp only [Φ]; ring
  have hexp_c : Continuous fun t : ℝ ↦ Real.exp (-3 * (L - t)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_abs : IntervalIntegrable (fun t ↦ |Real.exp (-3 * (L - t)) * q t|) volume 0 L :=
    ((hexp_c.continuousOn.mul hq_cont).abs).intervalIntegrable_of_Icc hL
  have hint_Φ : IntervalIntegrable Φ volume 0 L :=
    (by fun_prop : Continuous Φ).intervalIntegrable 0 L
  have h2 : ∫ t in (0 : ℝ)..L, |Real.exp (-3 * (L - t)) * q t| ≤ ∫ t in (0 : ℝ)..L, Φ t := by
    refine intervalIntegral.integral_mono_on hL hint_abs hint_Φ fun t ht ↦ ?_
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, hΦ_eq]
    rw [mul_comm (Real.exp (-3 * (L - t)))]
    exact mul_le_mul_of_nonneg_right (hq_bd t ht) (Real.exp_pos _).le
  have h3 : ∫ t in (0 : ℝ)..L, Φ t =
      A₀ * (∫ t in (0 : ℝ)..L, Real.exp (-3 * (L - t))) +
        A₁ * (∫ t in (0 : ℝ)..L, (L - t) * Real.exp (-3 * (L - t))) +
        A₂ * (∫ t in (0 : ℝ)..L, (L - t) ^ 2 * Real.exp (-3 * (L - t))) := by
    have hc0 : IntervalIntegrable (fun t ↦ A₀ * Real.exp (-3 * (L - t))) volume 0 L :=
      (by fun_prop : Continuous fun t ↦ A₀ * Real.exp (-3 * (L - t))).intervalIntegrable 0 L
    have hc1 : IntervalIntegrable (fun t ↦ A₁ * ((L - t) * Real.exp (-3 * (L - t)))) volume 0 L :=
      (by fun_prop : Continuous fun t ↦
        A₁ * ((L - t) * Real.exp (-3 * (L - t)))).intervalIntegrable 0 L
    have hc2 : IntervalIntegrable
        (fun t ↦ A₂ * ((L - t) ^ 2 * Real.exp (-3 * (L - t)))) volume 0 L :=
      (by fun_prop : Continuous fun t ↦
        A₂ * ((L - t) ^ 2 * Real.exp (-3 * (L - t)))).intervalIntegrable 0 L
    dsimp only [Φ]
    rw [intervalIntegral.integral_add (hc0.add hc1) hc2, intervalIntegral.integral_add hc0 hc1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hb0 := mul_le_mul_of_nonneg_left (integral_exp_neg_three_le hL) hA₀
  have hb1 := mul_le_mul_of_nonneg_left (integral_sub_mul_exp_neg_three_le hL) hA₁
  have hb2 := mul_le_mul_of_nonneg_left (integral_sq_sub_mul_exp_neg_three_le hL) hA₂
  linarith [h1, h2, h3, hb0, hb1, hb2]

end DampingEstimatesSection

end Papers.arxiv_2608_05677

end

