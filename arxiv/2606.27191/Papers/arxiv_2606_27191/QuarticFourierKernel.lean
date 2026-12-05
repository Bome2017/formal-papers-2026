module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.QuarticFourierIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gressman–Stein Upper Bound, Smoothness, and Strict Positivity of $\widehat{f_{n, s}}$

Remark 6.1 for `quarticFourierKernel` under standard Lean axioms:
$C^\infty$-smoothness away from the origin for $0 < s < n + 2$, anisotropic homogeneity, the
Gressman–Stein upper bound $|\widehat{f_{n, s}}(\zeta)| \le C f_{n, n + 2 - s}(\zeta)$ (both real
and `ENNReal` forms), and for $n = 1$ and $1 < s < 3$, strict positivity
$\widehat{f_{1, s}}(\zeta) > 0$ ($\zeta \ne 0$) and two-sided equivalence
$\widehat{f_{1, s}} \sim f_{1, 3 - s}$.

## Main declarations

- `Papers.arxiv_2606_27191.contDiffOn_quarticFourierKernel`,
  `Papers.arxiv_2606_27191.quarticFourierKernel_anisotropicDilate`
- `Papers.arxiv_2606_27191.exists_abs_quarticFourierKernel_le`,
  `Papers.arxiv_2606_27191.exists_quarticFourierKernelENNReal_le`
- `Papers.arxiv_2606_27191.quarticFourierKernel_pos`,
  `Papers.arxiv_2606_27191.exists_quarticFourierKernel_equiv`

## Source correspondence

- `main.tex` (`arXiv:2606.27191`): Section 6, Remark 6.1
  (`\label{gressmanstein}`, `lines 797–803`) and `lines 648–650`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_27191

open Complex Filter Function MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap

/-! ### 1. Smoothness on $\{0\}^c$, Anisotropic Homogeneity, and Gressman–Stein Upper Bound -/

section SmoothnessAndHomogeneity

private lemma opNorm_anisoScaleCLM_le (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ‖anisoScaleCLM n μ‖ ≤ 1 + μ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [Prod.norm_def, Prod.norm_def, anisoScaleCLM_apply]
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ,
    abs_mul, abs_of_nonneg (sq_nonneg μ)]
  exact max_le
    (mul_le_mul (by nlinarith [sq_nonneg (μ - 1 / 2)]) (le_max_left _ _) (norm_nonneg _)
      (by positivity))
    (mul_le_mul (by linarith) (le_max_right _ _) (abs_nonneg _) (by positivity))

private lemma norm_anisoScaleCLM_ge {n : ℕ} {μ : ℝ} (hμ : 1 ≤ μ)
    (ζ : EuclideanSpace ℝ (Fin n) × ℝ) :
    μ * ‖ζ‖ ≤ ‖anisoScaleCLM n μ ζ‖ := by
  rw [Prod.norm_def, Prod.norm_def, anisoScaleCLM_apply]
  dsimp only
  have hμ0 : 0 ≤ μ := zero_le_one.trans hμ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0,
    abs_mul, abs_of_nonneg (sq_nonneg μ), mul_max_of_nonneg _ _ hμ0]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))

/-- For $0 < s < n + 2$, `quarticFourierKernel s` is smooth ($C^\infty$) away from the origin. -/
theorem contDiffOn_quarticFourierKernel {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hsn : s < (n : ℝ) + 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (quarticFourierKernel (n := n) s)
      {(0 : EuclideanSpace ℝ (Fin n) × ℝ)}ᶜ := by
  intro ζ₀ hζ₀; rw [mem_compl_iff, mem_singleton_iff] at hζ₀
  set δ : ℝ := ‖ζ₀‖ / 2; have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hζ₀)
  set U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.ball ζ₀ δ
  have hU_norm : ∀ ζ ∈ U, δ ≤ ‖ζ‖ := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm] at hζ
    have : ‖ζ₀‖ ≤ ‖ζ‖ + ‖ζ - ζ₀‖ := by simpa [sub_sub_cancel] using norm_sub_le ζ (ζ - ζ₀)
    dsimp [δ] at hζ ⊢; linarith
  set F : (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ := fun ζ μ ↦
    μ ^ ((n : ℝ) + 1 - s) * realFourierH1Schwartz n (anisoScaleCLM n μ ζ)
  set p : (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ →
      FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ :=
    fun ζ μ i ↦ iteratedFDeriv ℝ i (fun w ↦ F w μ) ζ
  have hp_eq : ∀ ζ μ i, p ζ μ i = μ ^ ((n : ℝ) + 1 - s) •
      (iteratedFDeriv ℝ i (realFourierH1Schwartz n) (anisoScaleCLM n μ ζ)).compContinuousLinearMap
        (fun _ ↦ anisoScaleCLM n μ) := fun ζ μ i ↦ by
    change iteratedFDeriv ℝ i ((ContinuousLinearMap.lsmul ℝ ℝ (μ ^ ((n : ℝ) + 1 - s))) ∘
      ((realFourierH1Schwartz n : _ → ℝ) ∘ anisoScaleCLM n μ)) ζ = _
    rw [(ContinuousLinearMap.lsmul ℝ ℝ (μ ^ ((n : ℝ) + 1 - s))).iteratedFDeriv_comp_left
      (((realFourierH1Schwartz n).smooth ⊤).comp (anisoScaleCLM n μ).contDiff).contDiffAt
      (mod_cast le_top), (anisoScaleCLM n μ).iteratedFDeriv_comp_right
      ((realFourierH1Schwartz n).smooth ⊤) ζ (mod_cast le_top)]
    ext v; simp
  let S_sem (K i : ℕ) : ℝ := SchwartzMap.seminorm ℝ K i (realFourierH1Schwartz n)
  have hS_nn : ∀ K i, 0 ≤ S_sem K i := fun K i ↦ by
    change 0 ≤ (SchwartzMap.seminorm ℝ K i) (realFourierH1Schwartz n); positivity
  let bound (i : ℕ) (μ : ℝ) : ℝ :=
    if μ ≤ 1 then S_sem 0 i * 2 ^ i * μ ^ ((n : ℝ) + 1 - s)
    else S_sem (n + 3 + 2 * i) i * 2 ^ i * δ ^ (-(n + 3 + 2 * i : ℝ)) * μ ^ (-2 - s)
  have hL_cont : Continuous (anisoScaleCLM n) := by
    rw [show anisoScaleCLM n = fun μ : ℝ ↦
      μ • (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod 0 +
      (μ ^ 2) • (0 : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ) by ext μ z <;> simp]; fun_prop
  have hser := hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ)
    (E := ℝ) (H := EuclideanSpace ℝ (Fin n) × ℝ) (α := ℝ) (μ := volume.restrict (Ioi 0))
    (F := F) (p := p) (s := U) (n := ((⊤ : ℕ∞) : ℕ∞ω)) (bound := bound) isOpen_ball ?_ ?_ ?_ ?_
  · have hcont := (contDiffOn_const (c := 4 / Real.Gamma (s / 4))).mul hser.contDiffOn
    rw [show quarticFourierKernel (n := n) s =
      fun ζ ↦ (4 / Real.Gamma (s / 4)) * ∫ μ in Ioi (0 : ℝ), F ζ μ by
        ext ζ; simp only [quarticFourierKernel_def, F, realFourierH1Schwartz_apply,
          anisoScaleCLM_apply]]
    exact ((hcont ζ₀ (mem_ball_self hδ)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ))).contDiffWithinAt
  · intro ζ _ i _
    let Φ := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin n) × ℝ)
      (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin n) × ℝ) ℝ
    have h2 : Continuous fun μ : ℝ ↦
        iteratedFDeriv ℝ i (realFourierH1Schwartz n) (anisoScaleCLM n μ ζ) :=
      (((realFourierH1Schwartz n).smooth ⊤).continuous_iteratedFDeriv (m := i)
        (mod_cast le_top)).comp ((ContinuousLinearMap.apply ℝ _ ζ).continuous.comp hL_cont)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    rw [funext fun μ ↦ hp_eq ζ μ i]
    exact (ContinuousOn.rpow_const continuousOn_id fun μ hμ ↦ Or.inl (mem_Ioi.mp hμ).ne').smul
      ((Φ.cont.comp (continuous_pi fun _ ↦ hL_cont)).clm_apply h2).continuousOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ ζ hζ i _
    rw [mem_Ioi] at hμ; rw [hp_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hμ _)]
    have hcomp_le : ‖(iteratedFDeriv ℝ i (realFourierH1Schwartz n)
        (anisoScaleCLM n μ ζ)).compContinuousLinearMap (fun _ ↦ anisoScaleCLM n μ)‖ ≤
        ‖iteratedFDeriv ℝ i (realFourierH1Schwartz n) (anisoScaleCLM n μ ζ)‖ *
          (1 + μ ^ 2) ^ i := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_fin]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (opNorm_anisoScaleCLM_le n hμ.le) i) (norm_nonneg _)
    dsimp [bound]; split_ifs with hle
    · exact (mul_le_mul_of_nonneg_left (hcomp_le.trans (mul_le_mul
        (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (realFourierH1Schwartz n) i _)
        (pow_le_pow_left₀ (by positivity) (by nlinarith : 1 + μ ^ 2 ≤ 2) i)
        (by positivity) (hS_nn 0 i))) (Real.rpow_nonneg hμ.le _)).trans_eq (by ring)
    · push Not at hle; set K := n + 3 + 2 * i
      have h12 : (1 + μ ^ 2) ^ i ≤ (2 : ℝ) ^ i * μ ^ (2 * i) :=
        (pow_le_pow_left₀ (by positivity) (by nlinarith : 1 + μ ^ 2 ≤ 2 * μ ^ 2) i).trans_eq
          (by rw [mul_pow, ← pow_mul])
      have hnorm_ge : μ * δ ≤ ‖anisoScaleCLM n μ ζ‖ :=
        (mul_le_mul_of_nonneg_left (hU_norm ζ hζ) hμ.le).trans (norm_anisoScaleCLM_ge hle.le ζ)
      have hsem : ‖iteratedFDeriv ℝ i (realFourierH1Schwartz n) (anisoScaleCLM n μ ζ)‖ ≤
          S_sem K i * ((μ * δ) ^ K)⁻¹ := by
        refine (le_mul_inv_iff₀ (pow_pos (mul_pos hμ hδ) K)).mpr ?_; rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm_ge K)
          (norm_nonneg _)).trans (SchwartzMap.le_seminorm ℝ K i _ _)
      have hpow_eq : μ ^ ((n : ℝ) + 1 - s) * (((μ * δ) ^ K)⁻¹ * μ ^ (2 * i)) =
          δ ^ (-(n + 3 + 2 * i : ℝ)) * μ ^ (-2 - s) := by
        have hK_eq : -(K : ℝ) = -(n + 3 + 2 * i : ℝ) := by dsimp [K]; push_cast; ring
        rw [mul_pow, mul_inv, ← Real.rpow_natCast μ K, ← Real.rpow_natCast δ K,
          ← Real.rpow_neg hμ.le, ← Real.rpow_neg hδ.le, ← Real.rpow_natCast μ (2 * i),
          show μ ^ ((n : ℝ) + 1 - s) * (μ ^ (-(K : ℝ)) * δ ^ (-(K : ℝ)) *
            μ ^ ((2 * i : ℕ) : ℝ)) = δ ^ (-(n + 3 + 2 * i : ℝ)) *
              (μ ^ ((n : ℝ) + 1 - s) * μ ^ (-(K : ℝ)) * μ ^ ((2 * i : ℕ) : ℝ)) by
            rw [hK_eq]; ring, ← Real.rpow_add hμ, ← Real.rpow_add hμ]
        congr 2; dsimp [K]; push_cast; ring
      exact (mul_le_mul_of_nonneg_left (hcomp_le.trans (mul_le_mul hsem h12 (by positivity)
        (mul_nonneg (hS_nn K i) (by positivity))))
        (Real.rpow_nonneg hμ.le _)).trans_eq (by linear_combination S_sem K i * 2 ^ i * hpow_eq)
  · intro i _
    refine integrableOn_Ioi_rpow_split (p := (n : ℝ) + 1 - s) (q := -2 - s) (by linarith)
      (by linarith) (bound i) (Measurable.ite measurableSet_Iic
        (measurable_const.mul (measurable_id.pow_const _))
        (measurable_const.mul (measurable_id.pow_const _))).aestronglyMeasurable
      (fun μ _ ↦ by
        dsimp [bound]; have := hS_nn 0 i; have := hS_nn (n + 3 + 2 * i) i
        split_ifs <;> positivity)
      (S_sem 0 i * 2 ^ i) (S_sem (n + 3 + 2 * i) i * 2 ^ i * δ ^ (-(n + 3 + 2 * i : ℝ)))
      (fun μ hμ ↦ by dsimp only [bound]; simp [hμ.2])
      (fun μ hμ ↦ by dsimp only [bound]; simp [not_le.mpr hμ])
  · exact ae_of_all _ fun μ ↦ (contDiff_const.mul
      (((realFourierH1Schwartz n).smooth ⊤).comp (anisoScaleCLM n μ).contDiff) :
        ContDiff ℝ ∞ (fun w ↦ F w μ)).ftaylorSeries.hasFTaylorSeriesUpToOn U

/-- Anisotropic parabolic homogeneity of `quarticFourierKernel`: for $r > 0$,
$\widehat{f_{n, s}}(r \xi, r^2 \tau) = r^{-(n + 2 - s)} \widehat{f_{n, s}}(\xi, \tau)$. -/
theorem quarticFourierKernel_anisotropicDilate {n : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    quarticFourierKernel s (r • ξ, r ^ 2 * τ) =
      r ^ (-((n : ℝ) + 2 - s)) * quarticFourierKernel s (ξ, τ) := by
  rw [quarticFourierKernel_apply, quarticFourierKernel_apply]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun ν : ℝ ↦ (r⁻¹ * ν) ^ ((n : ℝ) + 1 - s) * realFourierH1 (ν • ξ, ν ^ 2 * τ)) 0 hr
  rw [mul_zero, smul_eq_mul] at hsub
  have h1 : (∫ μ in Ioi (0 : ℝ),
      μ ^ ((n : ℝ) + 1 - s) * realFourierH1 (μ • (r • ξ), μ ^ 2 * (r ^ 2 * τ))) =
      ∫ μ in Ioi (0 : ℝ), (r⁻¹ * (r * μ)) ^ ((n : ℝ) + 1 - s) *
        realFourierH1 ((r * μ) • ξ, (r * μ) ^ 2 * τ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    rw [inv_mul_cancel_left₀ hr.ne', smul_smul, mul_comm μ r]; congr 3; ring
  have h2 : (∫ x in Ioi (0 : ℝ),
      (r⁻¹ * x) ^ ((n : ℝ) + 1 - s) * realFourierH1 (x • ξ, x ^ 2 * τ)) =
      r⁻¹ ^ ((n : ℝ) + 1 - s) *
        ∫ x in Ioi (0 : ℝ), x ^ ((n : ℝ) + 1 - s) * realFourierH1 (x • ξ, x ^ 2 * τ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (mem_Ioi.mp hx).le, mul_assoc]
  have hr_pow : r⁻¹ * r⁻¹ ^ ((n : ℝ) + 1 - s) = r ^ (-((n : ℝ) + 2 - s)) := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_neg_one r, ← Real.rpow_add hr]
    congr 1; ring
  rw [h1, hsub, h2, ← mul_assoc r⁻¹, hr_pow]; ring

private lemma isCompact_anisotropicUnitSphere (n : ℕ) :
    IsCompact {ζ : EuclideanSpace ℝ (Fin n) × ℝ | ‖ζ.1‖ ^ 4 + ζ.2 ^ 2 = 1} := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ) 1)
    (isClosed_eq (by fun_prop) continuous_const) fun ζ hζ ↦ ?_
  dsimp at hζ; rw [mem_closedBall_zero_iff]; change max ‖ζ.1‖ |ζ.2| ≤ 1
  have h1 : ‖ζ.1‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    linarith [one_lt_pow₀ hgt (by norm_num : 4 ≠ 0), sq_nonneg ζ.2]
  have h2 : |ζ.2| ≤ 1 := by
    by_contra hgt; push Not at hgt
    have := one_lt_pow₀ hgt (by norm_num : 2 ≠ 0)
    rw [sq_abs] at this; linarith [pow_nonneg (norm_nonneg ζ.1) 4]
  exact max_le h1 h2

private lemma exists_unit_quarticFourierKernel_eq {n : ℕ} (s : ℝ)
    {ζ : EuclideanSpace ℝ (Fin n) × ℝ} (hζ : ζ ≠ 0) :
    ∃ u ∈ {w : EuclideanSpace ℝ (Fin n) × ℝ | ‖w.1‖ ^ 4 + w.2 ^ 2 = 1},
      quarticFourierKernel s ζ =
        quarticFourierKernel s u * quarticKernel ((n : ℝ) + 2 - s) ζ := by
  have hQ : 0 < ‖ζ.1‖ ^ 4 + ζ.2 ^ 2 := quartic_pos_of_ne_zero hζ
  set N : ℝ := (‖ζ.1‖ ^ 4 + ζ.2 ^ 2) ^ (1 / 4 : ℝ)
  have hN : 0 < N := Real.rpow_pos_of_pos hQ _
  refine ⟨(N⁻¹ • ζ.1, N⁻¹ ^ 2 * ζ.2), ?_, ?_⟩
  · dsimp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), mul_pow, mul_pow,
      ← pow_mul, ← mul_add, inv_pow,
      show N ^ 4 = ‖ζ.1‖ ^ 4 + ζ.2 ^ 2 by
        dsimp [N]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hQ.le]; norm_num,
      inv_mul_cancel₀ hQ.ne']
  · have hζ_eq : ζ = (N • (N⁻¹ • ζ.1), N ^ 2 * (N⁻¹ ^ 2 * ζ.2)) := by
      ext <;> [simp [smul_inv_smul₀ hN.ne']; (dsimp; have := hN.ne'; field_simp)]
    have hhom : N ^ (-((n : ℝ) + 2 - s)) = quarticKernel ((n : ℝ) + 2 - s) ζ := by
      rw [quarticKernel_def]; dsimp [N]; rw [← Real.rpow_mul hQ.le]; congr 1; ring
    conv_lhs => rw [hζ_eq]
    rw [quarticFourierKernel_anisotropicDilate s hN, hhom, mul_comm]

/-- Gressman–Stein upper bound: for $0 < s < n + 2$, there exists $C > 0$ such that
$|\widehat{f_{n, s}}(\zeta)| \le C f_{n, n + 2 - s}(\zeta)$ for all $\zeta \ne 0$. -/
theorem exists_abs_quarticFourierKernel_le {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hsn : s < (n : ℝ) + 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : EuclideanSpace ℝ (Fin n) × ℝ, ζ ≠ 0 →
      |quarticFourierKernel s ζ| ≤ C * quarticKernel ((n : ℝ) + 2 - s) ζ := by
  set S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {ζ | ‖ζ.1‖ ^ 4 + ζ.2 ^ 2 = 1}
  have hS_sub : S ⊆ {0}ᶜ := by
    rintro ζ hζ h0; rw [mem_singleton_iff] at h0; subst h0; dsimp [S] at hζ; norm_num at hζ
  obtain ⟨ζ_max, _, hmax⟩ := (isCompact_anisotropicUnitSphere n).exists_isMaxOn
    ⟨(0, 1), by dsimp [S]; simp⟩
    (continuous_abs.comp_continuousOn
      ((contDiffOn_quarticFourierKernel hs0 hsn).continuousOn.mono hS_sub))
  refine ⟨max |quarticFourierKernel s ζ_max| 1, by positivity, fun ζ hζ ↦ ?_⟩
  obtain ⟨u, hu, heq⟩ := exists_unit_quarticFourierKernel_eq s hζ
  have hqk_nn : 0 ≤ quarticKernel ((n : ℝ) + 2 - s) ζ := by rw [quarticKernel_def]; positivity
  rw [heq, abs_mul, abs_of_nonneg hqk_nn]
  exact mul_le_mul_of_nonneg_right ((hmax hu).trans (le_max_left _ _)) hqk_nn

/-- Extended-real Gressman–Stein upper bound valid at every point
$\zeta \in \mathbb{R}^n \times \mathbb{R}$ (including $\zeta = 0$, where
`quarticKernelENNReal (n + 2 - s) 0 = ⊤`). -/
theorem exists_quarticFourierKernelENNReal_le {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hsn : s < (n : ℝ) + 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : EuclideanSpace ℝ (Fin n) × ℝ,
      ENNReal.ofReal |quarticFourierKernel s ζ| ≤
        ENNReal.ofReal C * quarticKernelENNReal ((n : ℝ) + 2 - s) ζ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_quarticFourierKernel_le (n := n) hs0 hsn
  refine ⟨C, hC, fun ζ ↦ ?_⟩
  by_cases hζ : ζ = 0
  · subst hζ; rw [quarticKernelENNReal_def]
    simp only [Prod.fst_zero, norm_zero, Prod.snd_zero]
    rw [show (0 : ℝ) ^ 4 + (0 : ℝ) ^ 2 = 0 by norm_num, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · refine (ENNReal.ofReal_le_ofReal (hbound ζ hζ)).trans_eq ?_
    rw [ENNReal.ofReal_mul hC.le, quarticKernel_def, quarticKernelENNReal_def,
      ENNReal.ofReal_rpow_of_pos (quartic_pos_of_ne_zero hζ)]

end SmoothnessAndHomogeneity

/-! ### 2. Strict Positivity and Two-Sided Equivalence for $n = 1, 1 < s < 3$ -/

section PositivityAndEquivalence

private def isoFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := EuclideanSpace.single 0 x
  invFun v := v.ofLp 0
  left_inv x := by simp
  right_inv v := by ext i; rw [Subsingleton.elim i 0]; simp
  map_add' x y := by ext i; rw [Subsingleton.elim i 0]; simp
  map_smul' c x := by ext i; rw [Subsingleton.elim i 0]; simp
  norm_map' x := by simp

private lemma realFourierH1_fin1_eq (ξ τ : ℝ) :
    realFourierH1 (isoFin1 ξ, τ) = 2 * √Real.pi * Real.exp (-Real.pi ^ 2 * τ ^ 2) *
      ∫ x in Ioi (0 : ℝ), Real.cos (2 * Real.pi * ξ * x) * Real.exp (-x ^ 4) := by
  let e := Homeomorph.prodCongr isoFin1.toHomeomorph (Homeomorph.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    isoFin1.measurePreserving.prod (MeasurePreserving.id volume)
  rw [realFourierH1_apply, ← hmp.integral_comp e.measurableEmbedding]
  set f₁ : ℝ → ℂ := fun x ↦ cexp (↑(-2 * Real.pi * ξ * x) * I) * ↑(Real.exp (-x ^ 4))
  set f₂ : ℝ → ℂ := fun t ↦ cexp (I * ↑(-2 * Real.pi * τ) * ↑t) * cexp (-(1 : ℂ) * (t : ℂ) ^ 2)
  have hf₁₂_eq : ∀ p : ℝ × ℝ, f₁ p.1 * f₂ p.2 =
      cexp (↑(-2 * Real.pi * (p.1 * ξ + p.2 * τ)) * I) * ↑(Real.exp (-p.1 ^ 4 - p.2 ^ 2)) :=
    fun p ↦ by dsimp only [f₁, f₂]; rw [ofReal_exp, ofReal_exp, mul_mul_mul_comm, ← Complex.exp_add,
      ← Complex.exp_add]; congr 1 <;> (congr 1; push_cast; ring)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 ^ 4 - p.2 ^ 2)) volume :=
    ((hmp.integrable_comp_emb (g := fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      Real.exp (-‖z.1‖ ^ 4 - z.2 ^ 2)) e.measurableEmbedding).mpr
      (integrable_quarticHeat_prod 1)).congr (ae_of_all _ fun p ↦ by
        change Real.exp (-‖isoFin1 p.1‖ ^ 4 - p.2 ^ 2) = _
        rw [isoFin1.norm_map, Real.norm_eq_abs, show |p.1| ^ 4 = (|p.1| ^ 2) ^ 2 by ring, sq_abs]
        exact congrArg Real.exp (by ring))
  have hf₁₂_int : Integrable (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) volume :=
    hdom.mono' (by dsimp [f₁, f₂]; fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [hf₁₂_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have hcongr : (∫ p : ℝ × ℝ, Real.cos (2 * Real.pi * (⟪(e p).1, isoFin1 ξ⟫_ℝ + (e p).2 * τ)) *
        Real.exp (-‖(e p).1‖ ^ 4 - (e p).2 ^ 2)) = (∫ p : ℝ × ℝ, f₁ p.1 * f₂ p.2).re := by
    rw [← RCLike.re_to_complex, ← integral_re hf₁₂_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    change Real.cos (2 * Real.pi * (⟪isoFin1 p.1, isoFin1 ξ⟫_ℝ + p.2 * τ)) *
      Real.exp (-‖isoFin1 p.1‖ ^ 4 - p.2 ^ 2) = RCLike.re (f₁ p.1 * f₂ p.2)
    rw [RCLike.re_to_complex, hf₁₂_eq, re_cexp_mul_I_mul_ofReal, isoFin1.inner_map_map,
      RCLike.inner_apply, conj_trivial, mul_comm ξ p.1, isoFin1.norm_map, Real.norm_eq_abs,
      show |p.1| ^ 4 = (|p.1| ^ 2) ^ 2 by ring, sq_abs,
      ← Real.cos_neg (2 * Real.pi * (p.1 * ξ + p.2 * τ))]; congr 2 <;> ring
  have hf₂_val : ∫ t : ℝ, f₂ t = ↑(√Real.pi * Real.exp (-Real.pi ^ 2 * τ ^ 2)) := by
    rw [fourierIntegral_gaussian (b := 1) (by simp) (↑(-2 * Real.pi * τ)), div_one,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow,
      show -(↑(-2 * Real.pi * τ) : ℂ) ^ 2 / (4 * 1) = ((-Real.pi ^ 2 * τ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← ofReal_exp, ← ofReal_mul]
  have hf₁_int : Integrable f₁ volume :=
    ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp 1)).mono'
      (by dsimp [f₁]; fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        dsimp [f₁]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]))
  set g : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * ξ * x) * Real.exp (-x ^ 4)
  have hf₁_re_pt : ∀ x, (f₁ x).re = g x := fun x ↦ by
    dsimp only [f₁, g]; rw [re_cexp_mul_I_mul_ofReal, ← Real.cos_neg (2 * Real.pi * ξ * x)]
    congr 2; ring
  have hg_int : Integrable g volume :=
    (Complex.reCLM.integrable_comp hf₁_int).congr (ae_of_all _ hf₁_re_pt)
  have hf₁_re : (∫ x : ℝ, f₁ x).re = 2 * ∫ x in Ioi (0 : ℝ), g x := by
    have hre : (∫ x : ℝ, f₁ x).re = ∫ x : ℝ, g x := by
      rw [← RCLike.re_to_complex, ← integral_re hf₁_int]
      exact integral_congr_ae (ae_of_all _ fun x ↦
        (RCLike.re_to_complex (x := f₁ x)).trans (hf₁_re_pt x))
    rw [hre, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union
      (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
    have hneg : (∫ x in Iic (0 : ℝ), g x) = ∫ x in Ioi (0 : ℝ), g x := by
      rw [show (0 : ℝ) = -(0 : ℝ) by ring, ← integral_comp_neg_Ioi, neg_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [g]; rw [mul_neg, Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring]
    linarith
  refine hcongr.trans ?_; change (∫ p : ℝ × ℝ, f₁ p.1 * f₂ p.2 ∂(volume.prod volume)).re = _
  rw [MeasureTheory.integral_prod_mul f₁ f₂, hf₂_val, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, hf₁_re]; ring

private lemma integrableOn_rpow_exp_quartic {q lam : ℝ} (hq : -1 < q) (hlam : 0 < lam) :
    IntegrableOn (fun x : ℝ ↦ x ^ q * Real.exp (-lam * x ^ 4)) (Ioi 0) volume :=
  IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_rpow hq (by norm_num : (0 : ℝ) < 4)
    hlam) (fun x _ ↦ by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast x 4])
    measurableSet_Ioi

private lemma integral_cos_mul_exp_quartic_eq {ξ lam : ℝ} (hξ : ξ ≠ 0) (hlam : 0 < lam) :
    ∫ x in Ioi (0 : ℝ), Real.cos (2 * Real.pi * ξ * x) * Real.exp (-lam * x ^ 4) =
      (Real.pi ^ 2 * ξ ^ 2)⁻¹ * ∫ x in Ioi (0 : ℝ), (1 - Real.cos (2 * Real.pi * ξ * x)) *
        (4 * lam ^ 2 * x ^ 6 - 3 * lam * x ^ 2) * Real.exp (-lam * x ^ 4) := by
  set κ : ℝ := 2 * Real.pi * ξ
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
  set g₁ : ℝ → ℝ := fun x ↦ Real.cos (κ * x) * Real.exp (-lam * x ^ 4)
  set g₂ : ℝ → ℝ := fun x ↦
    (1 - Real.cos (κ * x)) * (4 * lam ^ 2 * x ^ 6 - 3 * lam * x ^ 2) * Real.exp (-lam * x ^ 4)
  set U : ℝ → ℝ := fun x ↦
    (Real.sin (κ * x) / κ + 4 * lam * x ^ 3 * (1 - Real.cos (κ * x)) / κ ^ 2) *
      Real.exp (-lam * x ^ 4)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt U (g₁ x - (4 / κ ^ 2) * g₂ x) x := fun x _ ↦ by
    have hkx := (hasDerivAt_id x).const_mul κ
    exact (((hkx.sin.div_const κ).add ((((hasDerivAt_pow 3 x).const_mul (4 * lam)).mul
      ((hasDerivAt_const x (1 : ℝ)).sub hkx.cos)).div_const (κ ^ 2))).mul
      (((hasDerivAt_pow 4 x).const_mul (-lam)).exp)).congr_deriv
      (by dsimp only [g₁, g₂, id]; norm_num; field_simp; ring)
  have hg₁_int : IntegrableOn g₁ (Ioi 0) volume := by
    refine (integrableOn_rpow_exp_quartic (q := 0) neg_one_lt_zero hlam).mono'
      (Continuous.aestronglyMeasurable (by dsimp [g₁]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [g₁]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_zero]
    exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le
  have hg₂_int : IntegrableOn g₂ (Ioi 0) volume := by
    refine (((integrableOn_rpow_exp_quartic (q := 6) (by norm_num) hlam).const_mul
      (8 * lam ^ 2)).add ((integrableOn_rpow_exp_quartic (q := 2) (by norm_num) hlam).const_mul
      (6 * lam))).mono' (Continuous.aestronglyMeasurable (by dsimp [g₂]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [g₂, Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hc : |1 - Real.cos (κ * x)| ≤ 2 := abs_le.mpr
      ⟨by linarith [Real.cos_le_one (κ * x)], by linarith [Real.neg_one_le_cos (κ * x)]⟩
    have hp : |4 * lam ^ 2 * x ^ 6 - 3 * lam * x ^ 2| ≤ 4 * lam ^ 2 * x ^ 6 + 3 * lam * x ^ 2 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hc hp (abs_nonneg _) zero_le_two)
      (Real.exp_pos _).le).trans_eq (by ring)
  have htend : Tendsto U atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 lam hlam).const_mul
      (|κ|⁻¹ + 8 * lam / κ ^ 2)
    rw [mul_zero] at hlim; refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    rw [Real.norm_eq_abs]; dsimp only [U]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    have hs1 : |Real.sin (κ * x) / κ| ≤ |κ|⁻¹ * x ^ 3 := by
      rw [abs_div, div_eq_inv_mul]
      calc |κ|⁻¹ * |Real.sin (κ * x)| ≤ |κ|⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ ≤ |κ|⁻¹ * x ^ 3 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hx) (by positivity)
    have hc2 : |4 * lam * x ^ 3 * (1 - Real.cos (κ * x)) / κ ^ 2| ≤ 8 * lam / κ ^ 2 * x ^ 3 := by
      rw [abs_div, abs_pow, sq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * lam * x ^ 3),
        abs_of_nonneg (by linarith [Real.cos_le_one (κ * x)])]
      have hnum : 4 * lam * x ^ 3 * (1 - Real.cos (κ * x)) ≤ 8 * lam * x ^ 3 :=
        (mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (κ * x)] :
          1 - Real.cos (κ * x) ≤ 2) (by positivity)).trans_eq (by ring)
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg κ)).trans_eq (by ring)
    have hpre : |Real.sin (κ * x) / κ + 4 * lam * x ^ 3 * (1 - Real.cos (κ * x)) / κ ^ 2| ≤
        (|κ|⁻¹ + 8 * lam / κ ^ 2) * x ^ 3 :=
      (abs_add_le _ _).trans ((add_le_add hs1 hc2).trans_eq (by ring))
    have hx4 : x ≤ x ^ 4 := le_self_pow₀ hx (by norm_num)
    exact (mul_le_mul hpre (Real.exp_le_exp.mpr (by nlinarith : -lam * x ^ 4 ≤ -lam * x))
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hg₁_int.sub (hg₂_int.const_mul _)) htend
  rw [show U 0 = 0 by simp [U], sub_zero, integral_sub hg₁_int (hg₂_int.const_mul _),
    integral_const_mul, sub_eq_zero] at hftc
  rw [hftc]; dsimp [κ]; field_simp; ring

private lemma integrableOn_rpow_exp_sub_div {p a b : ℝ} (hp_lo : -4 < p) (ha : 0 < a)
    (hb : 0 ≤ b) (hbp : -1 < p ∨ (p ≤ 0 ∧ 0 < b)) :
    IntegrableOn (fun lam : ℝ ↦ lam ^ p * Real.exp (-a * lam - b / lam)) (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable
      (fun lam : ℝ ↦ lam ^ p * Real.exp (-a * lam - b / lam)) (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦
      Or.inl (mem_Ioi.mp hu).ne').mul (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul continuousOn_id).sub
          (continuousOn_const.div continuousOn_id fun u hu ↦ (mem_Ioi.mp hu).ne'))))
      measurableSet_Ioi
  rcases hbp with hp1 | ⟨hp0, hb_pos⟩
  · refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := a)
      (by linarith) ha).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    rw [mem_Ioi] at hlam; rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [div_nonneg hb hlam.le]))
      (Real.rpow_nonneg hlam.le p)
  · rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union (((TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := 3) (r := b)
      (by norm_num) hb_pos).mono_set Ioc_subset_Ioi_self).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_)
      (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := a) zero_lt_one
        ha).mono_set (Ioi_subset_Ioi zero_le_one)).mono'
        (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.1.le p) (Real.exp_pos _).le)]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hlam.1 hlam.2 (by linarith))
        (Real.exp_le_exp.mpr (by linarith [mul_pos ha hlam.1]))
        (Real.exp_pos _).le (Real.rpow_nonneg hlam.1.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      rw [mem_Ioi] at hlam; have hlam0 : 0 < lam := zero_lt_one.trans hlam
      rw [Real.norm_of_nonneg (by positivity), sub_self]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hlam.le hp0)
        (Real.exp_le_exp.mpr (by linarith [div_nonneg hb hlam0.le]))
        (Real.exp_pos _).le (Real.rpow_nonneg hlam0.le _)

private lemma integral_lam_exp_ftc {s a b : ℝ} (hs1 : 1 < s) (hs3 : s < 3) (ha : 0 < a)
    (hb : 0 ≤ b) :
    IntegrableOn (fun lam : ℝ ↦
      ((s - 1) * lam ^ (s / 4 - 1 / 2) + 4 * b * lam ^ (s / 4 - 3 / 2)) *
        Real.exp (-a * lam - b / lam)) (Ioi 0) volume ∧
    ∫ lam in Ioi (0 : ℝ),
      (4 * a * lam ^ (s / 4 + 1 / 2) - 3 * lam ^ (s / 4 - 1 / 2)) *
        Real.exp (-a * lam - b / lam) =
      ∫ lam in Ioi (0 : ℝ),
        ((s - 1) * lam ^ (s / 4 - 1 / 2) + 4 * b * lam ^ (s / 4 - 3 / 2)) *
          Real.exp (-a * lam - b / lam) := by
  set f_lhs : ℝ → ℝ := fun lam ↦
    (4 * a * lam ^ (s / 4 + 1 / 2) - 3 * lam ^ (s / 4 - 1 / 2)) * Real.exp (-a * lam - b / lam)
  set f_rhs : ℝ → ℝ := fun lam ↦
    ((s - 1) * lam ^ (s / 4 - 1 / 2) + 4 * b * lam ^ (s / 4 - 3 / 2)) *
      Real.exp (-a * lam - b / lam)
  set G : ℝ → ℝ := fun lam ↦ -(4 * lam ^ (s / 4 + 1 / 2) * Real.exp (-a * lam - b / lam))
  have hG0 : G 0 = 0 := by dsimp [G]; rw [Real.zero_rpow (by linarith)]; ring
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    rw [ContinuousWithinAt, hG0]
    have hc : ContinuousAt (fun lam : ℝ ↦ 4 * lam ^ (s / 4 + 1 / 2)) 0 := continuousAt_const.mul
      (Real.continuousAt_rpow_const 0 (s / 4 + 1 / 2) (Or.inr (by linarith)))
    refine squeeze_zero_norm' ?_ ((show 4 * (0 : ℝ) ^ (s / 4 + 1 / 2) = 0 by
      rw [Real.zero_rpow (by linarith), mul_zero]) ▸ (hc.continuousWithinAt (s := Ici 0)).tendsto)
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    rw [Real.norm_eq_abs]; dsimp only [G]
    rcases eq_or_lt_of_le (mem_Ici.mp hlam) with rfl | hpos
    · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (Real.rpow_nonneg le_rfl _)]; simp
    · rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith [mul_pos ha hpos, div_nonneg hb hpos.le]))
  have hderiv : ∀ lam ∈ Ioi (0 : ℝ), HasDerivAt G (f_lhs lam - f_rhs lam) lam := fun lam hlam ↦ by
    rw [mem_Ioi] at hlam
    refine ((((hasDerivAt_id lam).rpow_const (p := s / 4 + 1 / 2)
        (Or.inl hlam.ne')).const_mul 4).mul
      ((((hasDerivAt_id lam).const_mul (-a)).sub
        ((hasDerivAt_const lam b).div (hasDerivAt_id lam) hlam.ne')).exp)).neg.congr_deriv ?_
    dsimp only [f_lhs, f_rhs, id, Pi.sub_apply, Pi.div_apply]
    rw [show lam ^ (s / 4 + 1 / 2) = lam ^ (s / 4 - 3 / 2) * lam ^ 2 by
        rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]; congr 1; push_cast; ring,
      show lam ^ (s / 4 + 1 / 2 - 1) = lam ^ (s / 4 - 3 / 2) * lam by
        rw [show s / 4 + 1 / 2 - 1 = (s / 4 - 3 / 2) + 1 by ring, Real.rpow_add hlam,
          Real.rpow_one],
      show lam ^ (s / 4 - 1 / 2) = lam ^ (s / 4 - 3 / 2) * lam by
        rw [show s / 4 - 1 / 2 = (s / 4 - 3 / 2) + 1 by ring, Real.rpow_add hlam, Real.rpow_one]]
    have := hlam.ne'; field_simp; ring
  have hf_lhs_int : IntegrableOn f_lhs (Ioi 0) volume :=
    IntegrableOn.congr_fun
      (((integrableOn_rpow_exp_sub_div (p := s / 4 + 1 / 2) (by linarith) ha hb
        (Or.inl (by linarith))).const_mul (4 * a)).sub
        ((integrableOn_rpow_exp_sub_div (p := s / 4 - 1 / 2) (by linarith) ha hb
          (Or.inl (by linarith))).const_mul 3))
      (fun lam _ ↦ by dsimp [f_lhs]; ring) measurableSet_Ioi
  have hf_rhs_int : IntegrableOn f_rhs (Ioi 0) volume := by
    have h1 := (integrableOn_rpow_exp_sub_div (p := s / 4 - 1 / 2) (by linarith) ha hb
      (Or.inl (by linarith))).const_mul (s - 1)
    have h2 : IntegrableOn (fun lam : ℝ ↦ 4 * b *
        (lam ^ (s / 4 - 3 / 2) * Real.exp (-a * lam - b / lam))) (Ioi 0) volume := by
      by_cases hb0 : b = 0
      · simp [hb0]
      · exact (integrableOn_rpow_exp_sub_div (p := s / 4 - 3 / 2) (by linarith) ha hb
          (Or.inr ⟨by linarith, lt_of_le_of_ne hb (Ne.symm hb0)⟩)).const_mul (4 * b)
    exact IntegrableOn.congr_fun (h1.add h2) (fun lam _ ↦ by dsimp [f_rhs]; ring) measurableSet_Ioi
  have htend : Tendsto G atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / 4 + 1 / 2) a ha).const_mul 4
    rw [mul_zero] at hlim; refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam0 : 0 < lam := zero_lt_one.trans_le hlam; rw [Real.norm_eq_abs]; dsimp only [G]
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_pos (Real.rpow_pos_of_pos hlam0 _), abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [div_nonneg hb hlam0.le]))
      (Real.rpow_nonneg hlam0.le _)) (by positivity)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (hf_lhs_int.sub hf_rhs_int) htend
  rw [hG0, sub_zero, integral_sub hf_lhs_int hf_rhs_int, sub_eq_zero] at hftc
  exact ⟨hf_rhs_int, hftc⟩

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hc := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hc
  have h2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (θ / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith [Real.cos_sq_add_sin_sq (θ / 2)]

private lemma setIntegral_Ioi_pos_of_pos {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_pos : ∀ x > 0, 0 < g x) : 0 < ∫ x in Ioi (0 : ℝ), g x := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hg_int]
  · exact lt_of_lt_of_le (by simp) (measure_mono fun x hx ↦ ⟨(hg_pos x hx).ne', hx⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hg_pos x hx).le

/-- For $n = 1$ and $1 < s < 3$, the Fourier kernel $\widehat{f_{1, s}}(\zeta)$ is strictly
positive at every nonzero frequency $\zeta \in \mathbb{R}^1 \times \mathbb{R}$. -/
theorem quarticFourierKernel_pos {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3)
    {ζ : EuclideanSpace ℝ (Fin 1) × ℝ} (hζ : ζ ≠ 0) :
    0 < quarticFourierKernel s ζ := by
  set ξ : ℝ := ζ.1.ofLp 0; set τ : ℝ := ζ.2
  have hζ_eq : ζ = (isoFin1 ξ, τ) :=
    Prod.ext (by ext i; rw [Subsingleton.elim i 0]; simp [isoFin1, ξ]) rfl
  rw [hζ_eq]; have hGamma_pos : 0 < Real.Gamma (s / 4) := Real.Gamma_pos_of_pos (by linarith)
  by_cases hξ : ξ = 0
  · have hτ : τ ≠ 0 := fun hτ0 ↦ hζ (by rw [hζ_eq, hξ, hτ0, map_zero]; rfl)
    rw [hξ, quarticFourierKernel_apply]
    have hI4_pos : 0 < ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 4) := setIntegral_Ioi_pos_of_pos
      ((integrableOn_rpow_exp_quartic (q := 0) (lam := 1) neg_one_lt_zero zero_lt_one).congr_fun
        (fun x _ ↦ by simp) measurableSet_Ioi) fun _ _ ↦ Real.exp_pos _
    have hcongr : (∫ μ in Ioi (0 : ℝ), μ ^ ((1 : ℕ) + 1 - s) *
        realFourierH1 (μ • isoFin1 0, μ ^ 2 * τ)) = (2 * √Real.pi *
          ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 4)) *
          ∫ μ in Ioi (0 : ℝ), μ ^ (2 - s) * Real.exp (-(Real.pi ^ 2 * τ ^ 2) * μ ^ 4) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
      rw [map_zero, smul_zero, ← map_zero isoFin1, realFourierH1_fin1_eq]
      simp only [Nat.cast_one, mul_zero, zero_mul, Real.cos_zero, one_mul]
      rw [show (1 : ℝ) + 1 - s = 2 - s by ring,
        show -Real.pi ^ 2 * (μ ^ 2 * τ) ^ 2 = -(Real.pi ^ 2 * τ ^ 2) * μ ^ 4 by ring]; ring
    have hμ_pos : 0 < ∫ μ in Ioi (0 : ℝ), μ ^ (2 - s) *
        Real.exp (-(Real.pi ^ 2 * τ ^ 2) * μ ^ 4) := setIntegral_Ioi_pos_of_pos
      (integrableOn_rpow_exp_quartic (by linarith) (by positivity))
      fun μ hμ ↦ mul_pos (Real.rpow_pos_of_pos hμ _) (Real.exp_pos _)
    rw [hcongr]; positivity
  · set μI : Measure ℝ := volume.restrict (Ioi 0)
    set F_ibp : ℝ × ℝ → ℝ := fun p ↦ (1 - Real.cos (2 * Real.pi * ξ * p.2)) *
      (4 * p.1 ^ (s / 4 + 1 / 2) * p.2 ^ 6 - 3 * p.1 ^ (s / 4 - 1 / 2) * p.2 ^ 2) *
      Real.exp (-p.1 * p.2 ^ 4 - Real.pi ^ 2 * τ ^ 2 / p.1)
    set J_raw : ℝ → ℝ := fun lam ↦ ∫ x in Ioi (0 : ℝ), (1 - Real.cos (2 * Real.pi * ξ * x)) *
      (4 * lam ^ 2 * x ^ 6 - 3 * lam * x ^ 2) * Real.exp (-lam * x ^ 4)
    have hrew : quarticFourierKernel s (isoFin1 ξ, τ) =
        (2 * √Real.pi / (Real.Gamma (s / 4) * Real.pi ^ 2 * ξ ^ 2)) *
          ∫ lam, (∫ x, F_ibp (lam, x) ∂μI) ∂μI := by
      rw [quarticFourierKernel_apply]
      have hsub_lam := MeasureTheory.integral_comp_rpow_Ioi
        (fun lam : ℝ ↦ lam ^ (s / 4 - 3 / 2) * Real.exp (-Real.pi ^ 2 * τ ^ 2 / lam) *
          ((Real.pi ^ 2 * ξ ^ 2)⁻¹ * J_raw lam)) (p := (-4 : ℝ)) (by norm_num)
      have hstep1 : (∫ μ in Ioi (0 : ℝ), μ ^ ((1 : ℕ) + 1 - s) *
          realFourierH1 (μ • isoFin1 ξ, μ ^ 2 * τ)) = (2 * √Real.pi / 4) *
          ∫ μ in Ioi (0 : ℝ), (|-4| * μ ^ ((-4 : ℝ) - 1)) • ((μ ^ (-4 : ℝ)) ^ (s / 4 - 3 / 2) *
            Real.exp (-Real.pi ^ 2 * τ ^ 2 / μ ^ (-4 : ℝ)) *
            ((Real.pi ^ 2 * ξ ^ 2)⁻¹ * J_raw (μ ^ (-4 : ℝ)))) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ ↦ ?_
        rw [mem_Ioi] at hμ; have hμ0 : μ ≠ 0 := hμ.ne'
        rw [← isoFin1.map_smul, smul_eq_mul, realFourierH1_fin1_eq]
        have hx_sub := MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ ↦
          Real.cos (2 * Real.pi * (μ * ξ) * y) * Real.exp (-y ^ 4)) 0 (inv_pos.mpr hμ)
        rw [mul_zero, inv_inv, smul_eq_mul] at hx_sub
        have hx_eq : (∫ y in Ioi (0 : ℝ),
            Real.cos (2 * Real.pi * (μ * ξ) * y) * Real.exp (-y ^ 4)) = μ⁻¹ * ∫ x in Ioi (0 : ℝ),
              Real.cos (2 * Real.pi * ξ * x) * Real.exp (-μ ^ (-4 : ℝ) * x ^ 4) := by
          rw [eq_inv_mul_iff_mul_eq₀ hμ0, ← hx_sub]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [show 2 * Real.pi * (μ * ξ) * (μ⁻¹ * x) = 2 * Real.pi * ξ * x by field_simp,
            show -(μ⁻¹ * x) ^ 4 = -μ ^ (-4 : ℝ) * x ^ 4 by
              rw [mul_pow, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hμ.le,
                Real.rpow_natCast]; field_simp]
        rw [hx_eq, integral_cos_mul_exp_quartic_eq hξ (Real.rpow_pos_of_pos hμ (-4))]
        have hp_pow : μ ^ (2 - s) * μ⁻¹ = μ ^ ((-4 : ℝ) - 1) * (μ ^ (-4 : ℝ)) ^ (s / 4 - 3 / 2) :=
          by rw [← Real.rpow_mul hμ.le, ← Real.rpow_add hμ, ← Real.rpow_neg_one μ,
            ← Real.rpow_add hμ]; congr 1; ring
        have hp_exp : -Real.pi ^ 2 * (μ ^ 2 * τ) ^ 2 = -Real.pi ^ 2 * τ ^ 2 / μ ^ (-4 : ℝ) := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hμ.le, Real.rpow_natCast]
          field_simp
        simp only [smul_eq_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), Nat.cast_one]
        rw [show (1 : ℝ) + 1 - s = 2 - s by ring, hp_exp]
        have hJ_eq : (∫ x in Ioi (0 : ℝ), (1 - Real.cos (2 * Real.pi * ξ * x)) *
            (4 * (μ ^ (-4 : ℝ)) ^ 2 * x ^ 6 - 3 * μ ^ (-4 : ℝ) * x ^ 2) *
              Real.exp (-μ ^ (-4 : ℝ) * x ^ 4)) = J_raw (μ ^ (-4 : ℝ)) := rfl
        rw [hJ_eq]
        linear_combination (2 * √Real.pi * Real.exp (-Real.pi ^ 2 * τ ^ 2 / μ ^ (-4 : ℝ)) *
          ((Real.pi ^ 2 * ξ ^ 2)⁻¹ * J_raw (μ ^ (-4 : ℝ)))) * hp_pow
      rw [hstep1, hsub_lam]
      have hstep2 : (∫ lam in Ioi (0 : ℝ), lam ^ (s / 4 - 3 / 2) *
          Real.exp (-Real.pi ^ 2 * τ ^ 2 / lam) * ((Real.pi ^ 2 * ξ ^ 2)⁻¹ * J_raw lam)) =
          (Real.pi ^ 2 * ξ ^ 2)⁻¹ * ∫ lam, (∫ x, F_ibp (lam, x) ∂μI) ∂μI := by
        dsimp only [μI]; rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_; rw [mem_Ioi] at hlam
        rw [mul_left_comm _ (Real.pi ^ 2 * ξ ^ 2)⁻¹]; congr 1; dsimp only [J_raw]
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        dsimp only [F_ibp]
        have hp_a : lam ^ (s / 4 - 3 / 2) * lam ^ 2 = lam ^ (s / 4 + 1 / 2) := by
          rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]; congr 1; push_cast; ring
        have hp_b : lam ^ (s / 4 - 3 / 2) * lam = lam ^ (s / 4 - 1 / 2) := by
          rw [show s / 4 - 1 / 2 = (s / 4 - 3 / 2) + 1 by ring, Real.rpow_add hlam, Real.rpow_one]
        rw [show -lam * x ^ 4 - Real.pi ^ 2 * τ ^ 2 / lam =
          (-lam * x ^ 4) + (-Real.pi ^ 2 * τ ^ 2 / lam) by ring, Real.exp_add, ← hp_a, ← hp_b]
        ring
      rw [hstep2]; have := hGamma_pos.ne'; have := Real.pi_ne_zero; field_simp
    have hF_int : Integrable F_ibp (μI.prod μI) := by
      have hmeas : Measurable F_ibp := ((measurable_const.sub (Real.measurable_cos.comp
        (measurable_const.mul measurable_snd))).mul (((measurable_const.mul
          (measurable_fst.pow_const _)).mul (measurable_snd.pow_const 6)).sub
            ((measurable_const.mul (measurable_fst.pow_const _)).mul
              (measurable_snd.pow_const 2)))).mul (Real.measurable_exp.comp
        (((measurable_fst.neg.mul (measurable_snd.pow_const 4))).sub
          (measurable_const.div measurable_fst)))
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable,
        lintegral_lintegral_swap hmeas.eNorm.aemeasurable]
      set C_g : ℝ := 4 * Real.Gamma (s / 4 + 3 / 2) + 3 * Real.Gamma (s / 4 + 1 / 2)
      set φ : ℝ → ℝ := fun x ↦ (1 - Real.cos (2 * Real.pi * ξ * x)) * x ^ (-s)
      have hφ_meas : Measurable φ := (measurable_const.sub (Real.measurable_cos.comp
        (measurable_const.mul measurable_id))).mul (measurable_id.pow_const _)
      set B_x : ℝ → ℝ := fun x ↦ C_g * φ x
      have hBx_int : IntegrableOn B_x (Ioi 0) volume := by
        refine (integrableOn_Ioi_rpow_split (p := 2 - s) (q := -s) (by linarith) (by linarith) φ
          hφ_meas.aestronglyMeasurable (fun x hx ↦ mul_nonneg
            (by linarith [Real.cos_le_one (2 * Real.pi * ξ * x)]) (Real.rpow_nonneg hx.le _))
          (2 * Real.pi ^ 2 * ξ ^ 2) 2 (fun x hx ↦ ?_) (fun x hx ↦ ?_)).const_mul C_g
        · refine (mul_le_mul_of_nonneg_right (one_sub_cos_le_half_sq _)
            (Real.rpow_nonneg hx.1.le _)).trans_eq ?_
          rw [show (2 * Real.pi * ξ * x) ^ 2 / 2 * x ^ (-s) = 2 * Real.pi ^ 2 * ξ ^ 2 *
            (x ^ (2 : ℝ) * x ^ (-s)) by rw [Real.rpow_two]; ring,
            ← Real.rpow_add hx.1, ← sub_eq_add_neg]
        · exact mul_le_mul_of_nonneg_right
            (by linarith [Real.neg_one_le_cos (2 * Real.pi * ξ * x)])
            (Real.rpow_nonneg (zero_lt_one.trans hx).le _)
      refine lt_of_le_of_lt ?_ ((lintegral_ofReal_le_lintegral_eNorm B_x).trans_lt hBx_int.2)
      refine setLIntegral_mono (Measurable.ennreal_ofReal (measurable_const.mul hφ_meas))
        fun x hx ↦ ?_
      rw [mem_Ioi] at hx
      have hi1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s / 4 + 3 / 2)
        (r := x ^ 4) (by linarith) (pow_pos hx 4)
      have hi2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s / 4 + 1 / 2)
        (r := x ^ 4) (by linarith) (pow_pos hx 4)
      set d_lam : ℝ → ℝ := fun lam ↦ (1 - Real.cos (2 * Real.pi * ξ * x)) *
        (4 * x ^ 6 * (lam ^ ((s / 4 + 3 / 2) - 1) * Real.exp (-(x ^ 4 * lam))) +
          3 * x ^ 2 * (lam ^ ((s / 4 + 1 / 2) - 1) * Real.exp (-(x ^ 4 * lam))))
      have hd_int : Integrable d_lam μI :=
        ((hi1.const_mul (4 * x ^ 6)).add (hi2.const_mul (3 * x ^ 2))).const_mul _
      have hd_val : ∫ lam, d_lam lam ∂μI = B_x x := by
        dsimp only [d_lam, μI]
        rw [integral_const_mul, integral_add (hi1.const_mul _) (hi2.const_mul _),
          integral_const_mul, integral_const_mul,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (pow_pos hx 4),
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (pow_pos hx 4)]
        have hp_x : ∀ a : ℝ, x ^ (4 * a - s) * (1 / x ^ 4) ^ a = x ^ (-s) := fun a ↦ by
          rw [one_div, Real.inv_rpow (pow_nonneg hx.le 4), ← Real.rpow_natCast x 4,
            ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
          congr 1; push_cast; ring
        have h6 := hp_x (s / 4 + 3 / 2); have h2 := hp_x (s / 4 + 1 / 2)
        rw [show 4 * (s / 4 + 3 / 2) - s = ((6 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast] at h6
        rw [show 4 * (s / 4 + 1 / 2) - s = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast] at h2
        dsimp [B_x, C_g, φ]; linear_combination
          (1 - Real.cos (2 * Real.pi * ξ * x)) * 4 * Real.Gamma (s / 4 + 3 / 2) * h6 +
          (1 - Real.cos (2 * Real.pi * ξ * x)) * 3 * Real.Gamma (s / 4 + 1 / 2) * h2
      rw [← hd_val, ofReal_integral_eq_lintegral_ofReal hd_int]
      · refine setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ ?_
        rw [mem_Ioi] at hlam; rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
          Real.norm_eq_abs]; apply ENNReal.ofReal_le_ofReal; dsimp only [F_ibp, d_lam]
        have hc_nn : 0 ≤ 1 - Real.cos (2 * Real.pi * ξ * x) := by
          linarith [Real.cos_le_one (2 * Real.pi * ξ * x)]
        rw [abs_mul, abs_mul, abs_of_nonneg hc_nn, abs_of_pos (Real.exp_pos _), mul_assoc]
        have hexp_le : Real.exp (-lam * x ^ 4 - Real.pi ^ 2 * τ ^ 2 / lam) ≤
            Real.exp (-(x ^ 4 * lam)) := Real.exp_le_exp.mpr
          (by linarith [div_nonneg (by positivity : 0 ≤ Real.pi ^ 2 * τ ^ 2) hlam.le])
        have habs : |4 * lam ^ (s / 4 + 1 / 2) * x ^ 6 - 3 * lam ^ (s / 4 - 1 / 2) * x ^ 2| ≤
            4 * x ^ 6 * lam ^ ((s / 4 + 3 / 2) - 1) +
              3 * x ^ 2 * lam ^ ((s / 4 + 1 / 2) - 1) := (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
            show s / 4 + 3 / 2 - 1 = s / 4 + 1 / 2 by ring,
            show s / 4 + 1 / 2 - 1 = s / 4 - 1 / 2 by ring]; ring)
        exact (mul_le_mul_of_nonneg_left (mul_le_mul habs hexp_le (Real.exp_pos _).le
          (by positivity)) hc_nn).trans_eq (by ring)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
        have := (mem_Ioi.mp hlam).le
        have : 0 ≤ 1 - Real.cos (2 * Real.pi * ξ * x) := by
          linarith [Real.cos_le_one (2 * Real.pi * ξ * x)]
        dsimp only [d_lam]; positivity
    rw [hrew, integral_integral_swap hF_int]; refine mul_pos (by positivity) ?_
    set f_out : ℝ → ℝ := fun x ↦ ∫ lam, F_ibp (lam, x) ∂μI
    have hf_out_int : IntegrableOn f_out (Ioi 0) volume := hF_int.swap.integral_prod_left
    have hf_out_eq : ∀ x > 0, f_out x = (1 - Real.cos (2 * Real.pi * ξ * x)) * x ^ 2 *
        ∫ lam in Ioi (0 : ℝ), ((s - 1) * lam ^ (s / 4 - 1 / 2) +
          4 * (Real.pi ^ 2 * τ ^ 2) * lam ^ (s / 4 - 3 / 2)) *
            Real.exp (-(x ^ 4) * lam - Real.pi ^ 2 * τ ^ 2 / lam) := fun x hx ↦ by
      dsimp only [f_out, F_ibp, μI]
      rw [show (fun lam : ℝ ↦ (1 - Real.cos (2 * Real.pi * ξ * x)) *
            (4 * lam ^ (s / 4 + 1 / 2) * x ^ 6 - 3 * lam ^ (s / 4 - 1 / 2) * x ^ 2) *
            Real.exp (-lam * x ^ 4 - Real.pi ^ 2 * τ ^ 2 / lam)) =
          fun lam ↦ ((1 - Real.cos (2 * Real.pi * ξ * x)) * x ^ 2) *
            ((4 * (x ^ 4) * lam ^ (s / 4 + 1 / 2) - 3 * lam ^ (s / 4 - 1 / 2)) *
              Real.exp (-(x ^ 4) * lam - Real.pi ^ 2 * τ ^ 2 / lam)) by ext lam; ring,
        integral_const_mul, (integral_lam_exp_ftc hs1 hs3 (pow_pos hx 4) (by positivity)).2]
    have hξ_abs : 0 < |ξ| := abs_pos.mpr hξ
    have hf_out_pos_on : ∀ x ∈ Ioo (1 / (4 * |ξ|)) (1 / (2 * |ξ|)), 0 < f_out x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans (by positivity) hx.1; rw [hf_out_eq x hx_pos]
      have hcos_le : Real.cos (2 * Real.pi * ξ * x) ≤ 0 := by
        rw [← Real.cos_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
          abs_of_pos Real.pi_pos, abs_of_pos hx_pos]
        have hlo := mul_lt_mul_of_pos_left hx.1 (by positivity : 0 < 2 * Real.pi * |ξ|)
        have hhi := mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < 2 * Real.pi * |ξ|)
        rw [show 2 * Real.pi * |ξ| * (1 / (4 * |ξ|)) = Real.pi / 2 by
          have := hξ_abs.ne'; field_simp; ring] at hlo
        rw [show 2 * Real.pi * |ξ| * (1 / (2 * |ξ|)) = Real.pi by
          have := hξ_abs.ne'; field_simp] at hhi
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo.le
          (hhi.le.trans (by linarith [Real.pi_pos]))
      refine mul_pos (mul_pos (by linarith) (sq_pos_of_pos hx_pos)) (setIntegral_Ioi_pos_of_pos
        (integral_lam_exp_ftc hs1 hs3 (pow_pos hx_pos 4) (by positivity)).1 fun lam hlam ↦
          mul_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.rpow_pos_of_pos hlam _))
            (by positivity)) (Real.exp_pos _))
    change 0 < ∫ x in Ioi (0 : ℝ), f_out x
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hf_out_int]
    · have hvol : 0 < volume (Ioo (1 / (4 * |ξ|)) (1 / (2 * |ξ|))) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos, show 1 / (2 * |ξ|) - 1 / (4 * |ξ|) =
          1 / (4 * |ξ|) by have := hξ_abs.ne'; field_simp; ring]; positivity
      exact lt_of_lt_of_le hvol
        (measure_mono fun x hx ↦ ⟨(hf_out_pos_on x hx).ne', lt_trans (by positivity) hx.1⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx; rw [hf_out_eq x hx]
      refine mul_nonneg (mul_nonneg (by linarith [Real.cos_le_one (2 * Real.pi * ξ * x)])
        (sq_nonneg x)) (setIntegral_nonneg measurableSet_Ioi fun lam hlam ↦ mul_nonneg
          (add_nonneg (mul_nonneg (sub_nonneg.mpr hs1.le)
            (Real.rpow_nonneg (mem_Ioi.mp hlam).le _))
            (mul_nonneg (by positivity) (Real.rpow_nonneg (mem_Ioi.mp hlam).le _)))
          (Real.exp_pos _).le)

/-- For $n = 1$ and $1 < s < 3$, the Fourier kernel $\widehat{f_{1, s}}$ is comparable up to
positive constants to $f_{1, 3 - s}$ on $(\mathbb{R}^1 \times \mathbb{R}) \setminus \{0\}$. -/
theorem exists_quarticFourierKernel_equiv {s : ℝ} (hs1 : 1 < s) (hs3 : s < 3) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ζ : EuclideanSpace ℝ (Fin 1) × ℝ, ζ ≠ 0 →
      c₁ * quarticKernel (3 - s) ζ ≤ quarticFourierKernel s ζ ∧
      quarticFourierKernel s ζ ≤ c₂ * quarticKernel (3 - s) ζ := by
  have hs0 : 0 < s := by linarith
  have hsn : s < ((1 : ℕ) : ℝ) + 2 := by norm_num; linarith
  obtain ⟨c₂, hc₂, hup⟩ := exists_abs_quarticFourierKernel_le (n := 1) hs0 hsn
  set S : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := {ζ | ‖ζ.1‖ ^ 4 + ζ.2 ^ 2 = 1}
  have hS_sub : S ⊆ {0}ᶜ := by
    rintro ζ hζ h0; rw [mem_singleton_iff] at h0; subst h0; dsimp [S] at hζ; norm_num at hζ
  obtain ⟨ζ_min, hζ_min, hmin⟩ := (isCompact_anisotropicUnitSphere 1).exists_isMinOn
    ⟨(0, 1), by dsimp [S]; simp⟩
    ((contDiffOn_quarticFourierKernel hs0 hsn).continuousOn.mono hS_sub)
  refine ⟨quarticFourierKernel s ζ_min, c₂, quarticFourierKernel_pos hs1 hs3 (hS_sub hζ_min), hc₂,
    fun ζ hζ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu, heq⟩ := exists_unit_quarticFourierKernel_eq s hζ
    rw [heq, show ((1 : ℕ) : ℝ) + 2 - s = 3 - s by norm_num]
    exact mul_le_mul_of_nonneg_right (hmin hu) (by rw [quarticKernel_def]; positivity)
  · have hle := (le_abs_self _).trans (hup ζ hζ)
    rwa [show ((1 : ℕ) : ℝ) + 2 - s = 3 - s by norm_num] at hle

end PositivityAndEquivalence

end Papers.arxiv_2606_27191
