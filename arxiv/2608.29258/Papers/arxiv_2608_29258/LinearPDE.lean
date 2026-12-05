module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.KernelEstimates
public import Papers.arxiv_2608_29258.LinearEstimates
public import Papers.arxiv_2608_29258.LiouvilleKernel

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Homogeneous Linear PDE Verification (`arXiv:2608.29258`, §§2–3)

Proves that the Riemann representation formulas `psiLin` and `wLin` define smooth classical
solutions to the homogeneous radial 1D wave equation and homogeneous Liouville PDE with exact
initial data at `t = 1`.

## Main declarations

* `epdK0_sub_one`, `epdK0_zero`, `epdK1_sub_one`, `epdK0_pde_t`: boundary values and forward-time
  Euler–Poisson–Darboux PDE satisfied by `epdK0`.
* `psiLin_contDiffOn_Ioi`, `psiLin_ic0`, `psiLin_ic1`, `psiLin_pde`: smoothness on
  `(0, ∞) × ℝ`, initial data, and homogeneous 1D wave PDE for `psiLin`.
* `wLin_contDiffOn_Ioi`, `wLin_differentiableWithinAt_zero`, `derivWithin_wLin_zero_one`:
  global smoothness of `wLin` on `(0, ∞) × ℝ` and origin initial velocity at `(1, 0)`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 2 (`\label{lem:kernel-equation}`,
    `\eqref{eq:hom-linear}`).
  - Section 3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. Kernel Boundary Evaluations and Forward PDE for `K_0` -/

section KernelPDE

private lemma epdAuxF_one (lam : ℝ) : epdAuxF lam 1 = 1 := by
  rw [epdAuxF_def, Real.one_rpow, inv_one, sub_self, ordinaryHypergeometric_zero, mul_one]

private lemma deriv_epdAuxF_one (lam : ℝ) :
    deriv (epdAuxF lam) 1 = lam * (lam + 1) := by
  have hode := epdAuxF_ode lam (by norm_num : (1 / 2 : ℝ) < 1)
  rw [epdAuxF_one] at hode
  linarith

/-- Characteristic boundary value `K_0(t, t - 1) = 4^λ λ(λ + 1) (1 - t⁻¹) / 2` for `t > 0`. -/
theorem epdK0_sub_one (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    epdK0 lam t (t - 1) = (4 : ℝ) ^ lam * lam * (lam + 1) * (1 - t⁻¹) / 2 := by
  have hsq : (t - 1) ^ 2 < t ^ 2 + 1 := by nlinarith
  have hD : epdD t 1 (t - 1) = 4 * t := by rw [epdD_def]; ring
  have hQ : epdQ t 1 (t - 1) = 1 := by
    rw [epdQ_def, hD]; field_simp [ht.ne']
  rw [epdK0_eq lam ht hsq, hQ, deriv_epdAuxF_one, hD]
  have hfac : 2 * (t + 1) / (4 * t) - 1 = -(1 - t⁻¹) / 2 := by
    field_simp [ht.ne']; ring
  rw [one_mul, hfac]
  ring

/-- Vanishing of `K_0(1, 0)`. -/
@[simp]
theorem epdK0_zero (lam : ℝ) : epdK0 lam 1 0 = 0 := by
  simpa using epdK0_sub_one lam one_pos

/-- Characteristic boundary value `K_1(t, t - 1) = 4^λ` for `t > 0`. -/
theorem epdK1_sub_one (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    epdK1 lam t (t - 1) = (4 : ℝ) ^ lam := by
  rw [epdK1_def]
  have hD : epdD t 1 (t - 1) = 4 * t := by rw [epdD_def]; ring
  have hZ : epdZ t 1 (t - 1) = 0 := by rw [epdZ_def, sub_self, zero_div]
  rw [epdKernel_def, mul_one, hD, hZ, ordinaryHypergeometric_zero, mul_one,
    Real.mul_rpow (by norm_num) ht.le, Real.rpow_neg ht.le]
  have hpow : t ^ lam ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  field_simp [hpow]

private lemma hasDerivAt_epdK0_sub_one (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ epdK0 lam τ (τ - 1))
      ((4 : ℝ) ^ lam * lam * (lam + 1) / (2 * t ^ 2)) t := by
  let c₀ : ℝ := (4 : ℝ) ^ lam * lam * (lam + 1) / 2
  have hev : (fun τ ↦ epdK0 lam τ (τ - 1)) =ᶠ[𝓝 t] fun τ ↦ c₀ * (1 - τ⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    rw [epdK0_sub_one lam hτ]; dsimp only [c₀]; ring
  have hd : HasDerivAt (fun τ : ℝ ↦ c₀ * (1 - τ⁻¹)) (c₀ * (t ^ 2)⁻¹) t := by
    have hinv := (hasDerivAt_inv ht.ne').const_sub (1 : ℝ)
    simpa [zero_sub, neg_neg] using hinv.const_mul c₀
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [c₀]; ring

/-- Forward-variable Euler–Poisson–Darboux PDE for `K_0(t, σ) = -∂_s E_λ(t, 1, σ)` on
`{(t, σ) | 0 < t ∧ σ² < t² + 1}`. -/
theorem epdK0_pde_t (lam : ℝ) {t σ : ℝ} (ht : 0 < t) (hσ : σ ^ 2 < t ^ 2 + 1) :
    deriv (deriv (fun τ ↦ epdK0 lam τ σ)) t -
      deriv (deriv (fun y ↦ epdK0 lam t y)) σ -
      lam * (lam + 1) / t ^ 2 * epdK0 lam t σ = 0 := by
  let U_ts : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ σ ^ 2 < p.1 ^ 2 + p.2 ^ 2 }
  have hU_ts : IsOpen U_ts := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))))
  let G : ℝ × ℝ → ℝ := fun p ↦ epdKernel lam p.1 p.2 σ
  have hG_cd : ContDiffOn ℝ ∞ G U_ts := (epdKernel_contDiffOn lam).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
    fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2⟩
  have hp_ts : (t, (1 : ℝ)) ∈ U_ts := ⟨ht, one_pos, by simpa using hσ⟩
  have hG1_cd : ContDiffOn ℝ ∞ (partialFst G) U_ts := hG_cd.partialFst hU_ts
  have hG11_cd : ContDiffOn ℝ ∞ (partialFst (partialFst G)) U_ts := hG1_cd.partialFst hU_ts
  have hK0_ts : ∀ τ : ℝ, epdK0 lam τ σ = -partialSnd G (τ, 1) := fun τ ↦ by
    rw [epdK0_def, partialSnd_def]
  have hd_t_ev : deriv (fun τ ↦ epdK0 lam τ σ) =ᶠ[𝓝 t]
      fun τ ↦ -partialSnd (partialFst G) (τ, 1) := by
    have hmem : {τ : ℝ | (τ, (1 : ℝ)) ∈ U_ts} ∈ 𝓝 t :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU_ts.mem_nhds hp_ts)
    filter_upwards [hmem] with τ hτ
    have hfun : (fun x ↦ epdK0 lam x σ) = fun x ↦ -partialSnd G (x, 1) := funext hK0_ts
    rw [hfun, deriv.fun_neg, ← partialFst_def (partialSnd G) (τ, 1),
      partialFst_partialSnd_eq_partialSnd_partialFst hU_ts (hG_cd.of_le (by simp)) hτ]
  have htt_eq : deriv (deriv (fun τ ↦ epdK0 lam τ σ)) t =
      -deriv (fun s ↦ partialFst (partialFst G) (t, s)) 1 := by
    rw [hd_t_ev.deriv_eq, deriv.fun_neg, ← partialFst_def (partialSnd (partialFst G)) (t, 1),
      partialFst_partialSnd_eq_partialSnd_partialFst hU_ts (hG1_cd.of_le (by simp)) hp_ts,
      partialSnd_def]
  let U_sy : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < t ^ 2 + p.1 ^ 2 }
  have hU_sy : IsOpen U_sy := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_snd.pow 2) (continuous_const.add (continuous_fst.pow 2)))
  let H : ℝ × ℝ → ℝ := fun p ↦ epdKernel lam t p.1 p.2
  have hH_cd : ContDiffOn ℝ ∞ H U_sy := (epdKernel_contDiffOn lam).comp
    (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffOn
    fun p hp ↦ ⟨ht, hp.1, hp.2⟩
  have hp_sy : ((1 : ℝ), σ) ∈ U_sy := ⟨one_pos, by simpa using hσ⟩
  have hH2_cd : ContDiffOn ℝ ∞ (partialSnd H) U_sy := hH_cd.partialSnd hU_sy
  have hH22_cd : ContDiffOn ℝ ∞ (partialSnd (partialSnd H)) U_sy := hH2_cd.partialSnd hU_sy
  have hK0_sy : ∀ y : ℝ, epdK0 lam t y = -partialFst H (1, y) := fun y ↦ by
    rw [epdK0_def, partialFst_def]
  have hd_y_ev : deriv (fun y ↦ epdK0 lam t y) =ᶠ[𝓝 σ]
      fun y ↦ -partialFst (partialSnd H) (1, y) := by
    have hmem : {y : ℝ | ((1 : ℝ), y) ∈ U_sy} ∈ 𝓝 σ :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU_sy.mem_nhds hp_sy)
    filter_upwards [hmem] with y hy
    have hfun : (fun z ↦ epdK0 lam t z) = fun z ↦ -partialFst H (1, z) := funext hK0_sy
    rw [hfun, deriv.fun_neg, ← partialSnd_def (partialFst H) (1, y),
      ← partialFst_partialSnd_eq_partialSnd_partialFst hU_sy (hH_cd.of_le (by simp)) hy]
  have hyy_eq : deriv (deriv (fun y ↦ epdK0 lam t y)) σ =
      -deriv (fun s ↦ partialSnd (partialSnd H) (s, σ)) 1 := by
    rw [hd_y_ev.deriv_eq, deriv.fun_neg, ← partialSnd_def (partialFst (partialSnd H)) (1, σ),
      ← partialFst_partialSnd_eq_partialSnd_partialFst hU_sy (hH2_cd.of_le (by simp)) hp_sy,
      partialFst_def]
  let S_s : Set ℝ := { s : ℝ | 0 < s ∧ σ ^ 2 < t ^ 2 + s ^ 2 }
  have hS_s : IsOpen S_s := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_pow 2)))
  have h1S : (1 : ℝ) ∈ S_s := ⟨one_pos, by simpa using hσ⟩
  have hf1 : DifferentiableAt ℝ (fun s ↦ partialFst (partialFst G) (t, s)) 1 := by
    have hcd : ContDiffOn ℝ ∞ (fun s ↦ partialFst (partialFst G) (t, s)) S_s :=
      hG11_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs ↦ ⟨ht, hs.1, hs.2⟩
    exact (hcd.differentiableOn (by simp) 1 h1S).differentiableAt (hS_s.mem_nhds h1S)
  have hf2 : DifferentiableAt ℝ (fun s ↦ partialSnd (partialSnd H) (s, σ)) 1 := by
    have hcd : ContDiffOn ℝ ∞ (fun s ↦ partialSnd (partialSnd H) (s, σ)) S_s :=
      hH22_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs.1, hs.2⟩
    exact (hcd.differentiableOn (by simp) 1 h1S).differentiableAt (hS_s.mem_nhds h1S)
  have hf3_base : DifferentiableAt ℝ (fun s ↦ epdKernel lam t s σ) 1 := by
    have hcd : ContDiffOn ℝ ∞ (fun s ↦ epdKernel lam t s σ) S_s :=
      hG_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs ↦ ⟨ht, hs.1, hs.2⟩
    exact (hcd.differentiableOn (by simp) 1 h1S).differentiableAt (hS_s.mem_nhds h1S)
  have hev_zero :
      (fun s ↦ partialFst (partialFst G) (t, s) - partialSnd (partialSnd H) (s, σ) -
        lam * (lam + 1) / t ^ 2 * epdKernel lam t s σ) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hS_s.mem_nhds h1S] with s hs
    exact epdKernel_pde_t_of_sq_lt lam ht hs.1 hs.2
  have hderiv0 :
      deriv (fun s ↦ partialFst (partialFst G) (t, s) -
          partialSnd (partialSnd H) (s, σ) -
          lam * (lam + 1) / t ^ 2 * epdKernel lam t s σ) 1 =
        deriv (fun s ↦ partialFst (partialFst G) (t, s)) 1 -
          deriv (fun s ↦ partialSnd (partialSnd H) (s, σ)) 1 -
          lam * (lam + 1) / t ^ 2 * deriv (fun s ↦ epdKernel lam t s σ) 1 :=
    ((hf1.hasDerivAt.fun_sub hf2.hasDerivAt).fun_sub
      (hf3_base.hasDerivAt.const_mul _)).deriv
  rw [hev_zero.deriv_eq, deriv_const] at hderiv0
  rw [htt_eq, hyy_eq, epdK0_def]
  linarith

end KernelPDE

/-! ### 2. Convolution Operator and Homogeneous 1D Wave PDE (`psiLin`) -/

section LinearWavePDE

private def convK (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  ∫ σ in (-(t - 1))..(t - 1), K t σ * ψ (r - σ)

private lemma convK_eq (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (t r : ℝ) :
    (∫ ρ in (r - t + 1)..(r + t - 1), K t (r - ρ) * ψ ρ) = convK K ψ t r := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun σ ↦ K t σ * ψ (r - σ)) r (a := r - t + 1) (b := r + t - 1)
  simp only [sub_sub_cancel] at hsub
  rw [hsub, convK, show r - (r + t - 1) = -(t - 1) by ring, show r - (r - t + 1) = t - 1 by ring]

private lemma convK_contDiffOn_Ioi (K : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ)
    (hK : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hψ : ContDiff ℝ ∞ ψ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ convK K ψ p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let W : Set ((ℝ × ℝ) × ℝ) :=
    { q | 0 < q.1.1 ∧ (-(q.1.1 - 1) * (2 * q.2 - 1)) ^ 2 < q.1.1 ^ 2 + 1 }
  have hW_open : IsOpen W := (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_lt (((((continuous_fst.comp continuous_fst).sub continuous_const).neg).mul
      ((continuous_const.mul continuous_snd).sub continuous_const)).pow 2)
      (((continuous_fst.comp continuous_fst).pow 2).add continuous_const))
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    K q.1.1 (-(q.1.1 - 1) * (2 * q.2 - 1)) * ψ (q.1.2 + (q.1.1 - 1) * (2 * q.2 - 1))
  let g₁ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q ↦ (q.1.1, -(q.1.1 - 1) * (2 * q.2 - 1))
  let g₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2 + (q.1.1 - 1) * (2 * q.2 - 1)
  have hg₁ : ContDiff ℝ ∞ g₁ := (contDiff_fst.comp contDiff_fst).prodMk
    ((((contDiff_fst.comp contDiff_fst).sub contDiff_const).neg).mul
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have hg₂ : ContDiff ℝ ∞ g₂ := (contDiff_snd.comp contDiff_fst).add
    (((contDiff_fst.comp contDiff_fst).sub contDiff_const).mul
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have hF_cd : ContDiffOn ℝ ∞ F W :=
    (hK.comp hg₁.contDiffOn fun _ hq ↦ hq).mul (hψ.comp hg₂).contDiffOn
  have hUW : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), ∀ θ : unitInterval,
      (p, (θ : ℝ)) ∈ W := by
    rintro ⟨t, r⟩ ⟨ht, -⟩ θ
    have hsq : (-(t - 1) * (2 * (θ : ℝ) - 1)) ^ 2 ≤ (t - 1) ^ 2 := by
      rw [mul_pow, neg_sq]
      have hle1 : (2 * (θ : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [θ.2.1, θ.2.2]
      nlinarith [sq_nonneg (t - 1)]
    exact ⟨ht, by nlinarith [show 0 < t from ht]⟩
  have hint_cd := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (integrable_const (1 : ℝ) : Integrable (fun _ : unitInterval ↦ (1 : ℝ)) volume)
    continuous_subtype_val hW_open hF_cd hUW
  refine (((contDiff_const (c := (2 : ℝ))).mul
      (contDiff_fst.sub (contDiff_const (c := (1 : ℝ))))).contDiffOn.mul
      hint_cd).congr fun ⟨t, r⟩ _ ↦ ?_
  rw [← convK_eq K ψ t r]
  have hunit : (∫ θ : unitInterval, (1 : ℝ) • F ((t, r), (θ : ℝ))) =
      ∫ θ in (0 : ℝ)..1, F ((t, r), θ) := by
    simp only [one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc]
  rw [hunit]
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (f := fun ρ ↦ K t (r - ρ) * ψ ρ) (a := (0 : ℝ)) (b := 1) (2 * (t - 1)) (r - t + 1)
  rw [smul_eq_mul, mul_zero, zero_add,
    show 2 * (t - 1) * 1 + (r - t + 1) = r + t - 1 by ring] at hsub
  rw [← hsub]; congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [F]
  rw [show 2 * (t - 1) * θ + (r - t + 1) = r + (t - 1) * (2 * θ - 1) by ring,
    show r - (r + (t - 1) * (2 * θ - 1)) = -(t - 1) * (2 * θ - 1) by ring]

private lemma rect_mem_kernelDomain {t₀ : ℝ} (ht₀ : 0 < t₀) :
    let δ := min (t₀ / 2) (1 / 4 : ℝ)
    let B₀ := |t₀ - 1| + δ
    0 < δ ∧
      (∀ σ ∈ Set.Icc (-B₀) B₀, ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
        0 < t ∧ σ ^ 2 < t ^ 2 + 1) ∧
      (∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
        -(t - 1) ∈ Set.Icc (-B₀) B₀ ∧ (t - 1) ∈ Set.Icc (-B₀) B₀) := by
  intro δ B₀
  have hδ0 : 0 < δ := lt_min (half_pos ht₀) (by norm_num)
  have hδ_t : δ ≤ t₀ / 2 := min_le_left _ _
  have hδ_4 : δ ≤ 1 / 4 := min_le_right _ _
  refine ⟨hδ0, fun σ hσ t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_pos : 0 < t := by linarith [ht.1]
    have hσ_abs : |σ| ≤ B₀ := abs_le.mpr hσ
    have hσ_sq : σ ^ 2 ≤ B₀ ^ 2 := by rw [← sq_abs σ]; gcongr
    have hB_sq : B₀ ^ 2 < (t₀ - δ) ^ 2 + 1 := by
      dsimp only [B₀]
      rcases le_or_gt 1 t₀ with h1 | h1
      · rw [abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_neg (by linarith)]; nlinarith
    have ht_sq : (t₀ - δ) ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
    exact ⟨ht_pos, by nlinarith⟩
  · have h_diff : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h_abs : |t - 1| ≤ B₀ := by
      have htri : |t - 1| ≤ |t₀ - 1| + |t - t₀| := by
        simpa [sub_add_sub_cancel'] using abs_add_le (t₀ - 1) (t - t₀)
      linarith
    have h1 := abs_le.mp h_abs
    exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, h1⟩

private lemma convK_deriv_t (K : ℝ → ℝ → ℝ)
    (hK_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hK_even : ∀ t σ, K t (-σ) = K t σ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t₀ : ℝ} (ht₀ : 0 < t₀) (r : ℝ) :
    HasDerivAt (fun τ ↦ convK K ψ τ r)
      (K t₀ (t₀ - 1) * (ψ (r - t₀ + 1) + ψ (r + t₀ - 1)) +
        ∫ σ in (-(t₀ - 1))..(t₀ - 1), deriv (fun τ ↦ K τ σ) t₀ * ψ (r - σ)) t₀ := by
  let ΩK : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 }
  have hΩK : IsOpen ΩK := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_snd.pow 2) ((continuous_fst.pow 2).add continuous_const))
  let Kt : ℝ → ℝ → ℝ := fun τ σ ↦ deriv (fun x ↦ K x σ) τ
  have hKt_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Kt p.1 p.2) ΩK :=
    (hK_cd.partialFst hΩK).congr fun p _ ↦ (partialFst_def (fun q ↦ K q.1 q.2) p).symm
  let δ := min (t₀ / 2) (1 / 4 : ℝ); let B₀ := |t₀ - 1| + δ
  obtain ⟨hδ0, hrect, hlim⟩ := rect_mem_kernelDomain ht₀
  let rect : Set (ℝ × ℝ) := Set.Icc (-B₀) B₀ ×ˢ Set.Icc (t₀ - δ) (t₀ + δ)
  have hm : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) rect ΩK := fun q hq ↦ hrect q.1 hq.1 q.2 hq.2
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
  have hψc : Continuous (fun q : ℝ × ℝ ↦ ψ (r - q.1)) :=
    hψ.continuous.comp (continuous_const.sub continuous_fst)
  have hF : ContinuousOn (Function.uncurry fun σ τ ↦ K τ σ * ψ (r - σ)) rect :=
    (hK_cd.continuousOn.comp hmap.continuousOn hm).mul hψc.continuousOn
  have hFt : ContinuousOn (Function.uncurry fun σ τ ↦ Kt τ σ * ψ (r - σ)) rect :=
    (hKt_cd.continuousOn.comp hmap.continuousOn hm).mul hψc.continuousOn
  have hder : ∀ σ ∈ Set.Icc (-B₀) B₀, ∀ τ ∈ Set.Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun x ↦ K x σ * ψ (r - σ)) (Kt τ σ * ψ (r - σ)) τ := fun σ hσ τ hτ ↦ by
    have hK_sl : ContDiffOn ℝ ∞ (fun x ↦ K x σ) { x : ℝ | 0 < x ∧ σ ^ 2 < x ^ 2 + 1 } :=
      hK_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx ↦ hx
    have hmem := hrect σ hσ τ hτ
    have hopen : IsOpen { x : ℝ | 0 < x ∧ σ ^ 2 < x ^ 2 + 1 } :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const ((continuous_pow 2).add continuous_const))
    have hd := ((hK_sl.differentiableOn (by simp) τ hmem).differentiableAt
      (hopen.mem_nhds hmem)).hasDerivAt
    exact (hd.congr_deriv hd.deriv.symm).mul_const (ψ (r - σ))
  have hnhds : ∀ᶠ τ in 𝓝 t₀, τ ∈ Set.Icc (t₀ - δ) (t₀ + δ) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (r := fun τ ↦ -(τ - 1)) (s := fun τ ↦ τ - 1) (A := -B₀) (B := B₀) (δ := δ) (t₀ := t₀)
    (r' := -1) (s' := 1) hδ0 hF hFt hder
    (by filter_upwards [hnhds] with τ hτ; exact (hlim τ hτ).1)
    (by filter_upwards [hnhds] with τ hτ; exact (hlim τ hτ).2)
    (((hasDerivAt_id t₀).sub_const 1).neg.congr_deriv (by ring))
    (((hasDerivAt_id t₀).sub_const 1).congr_deriv (by ring))
  refine hleib.congr_deriv ?_
  rw [hK_even t₀ (t₀ - 1), show r - (t₀ - 1) = r - t₀ + 1 by ring,
    show r - -(t₀ - 1) = r + t₀ - 1 by ring]
  ring

private lemma convK_wave_op (lam : ℝ) (K : ℝ → ℝ → ℝ)
    (hK_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 })
    (hK_even : ∀ t σ, K t (-σ) = K t σ)
    (hK_pde : ∀ t σ, 0 < t → σ ^ 2 < t ^ 2 + 1 →
      deriv (deriv (fun τ ↦ K τ σ)) t - deriv (deriv (fun y ↦ K t y)) σ -
        lam * (lam + 1) / t ^ 2 * K t σ = 0)
    (b b' : ℝ → ℝ) (hb : ∀ t, 0 < t → b t = K t (t - 1))
    (hb' : ∀ t, 0 < t → HasDerivAt b (b' t) t)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    derivWithin (fun s ↦ derivWithin (fun τ ↦ convK K ψ τ r) (Set.Ici 1) s) (Set.Ici 1) t -
      deriv (deriv (fun y ↦ convK K ψ t y)) r -
      lam * (lam + 1) / t ^ 2 * convK K ψ t r =
      2 * b' t * (ψ (r + t - 1) + ψ (r - t + 1)) := by
  let ΩK : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ p.2 ^ 2 < p.1 ^ 2 + 1 }
  have hΩK : IsOpen ΩK := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_snd.pow 2) ((continuous_fst.pow 2).add continuous_const))
  let Kt : ℝ → ℝ → ℝ := fun τ σ ↦ deriv (fun x ↦ K x σ) τ
  let Ktt : ℝ → ℝ → ℝ := fun τ σ ↦ deriv (deriv (fun x ↦ K x σ)) τ
  let Kσ : ℝ → ℝ → ℝ := fun τ σ ↦ deriv (fun y ↦ K τ y) σ
  let Kσσ : ℝ → ℝ → ℝ := fun τ σ ↦ deriv (deriv (fun y ↦ K τ y)) σ
  have hKt_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Kt p.1 p.2) ΩK :=
    (hK_cd.partialFst hΩK).congr fun p _ ↦ (partialFst_def (fun q ↦ K q.1 q.2) p).symm
  have hKtt_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Ktt p.1 p.2) ΩK :=
    (hKt_cd.partialFst hΩK).congr fun p _ ↦ (partialFst_def (fun q ↦ Kt q.1 q.2) p).symm
  have hKσ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Kσ p.1 p.2) ΩK :=
    (hK_cd.partialSnd hΩK).congr fun p _ ↦ (partialSnd_def (fun q ↦ K q.1 q.2) p).symm
  have hKσσ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ Kσσ p.1 p.2) ΩK :=
    (hKσ_cd.partialSnd hΩK).congr fun p _ ↦ (partialSnd_def (fun q ↦ Kσ q.1 q.2) p).symm
  have hKt_even : ∀ τ σ, Kt τ (-σ) = Kt τ σ := fun τ σ ↦ by
    dsimp only [Kt]; congr 1; ext x; exact hK_even x σ
  have hKσ_odd : ∀ τ σ, (τ, σ) ∈ ΩK → Kσ τ (-σ) = -Kσ τ σ := fun τ σ hτ ↦ by
    have hopen : IsOpen { y : ℝ | y ^ 2 < τ ^ 2 + 1 } :=
      isOpen_lt (continuous_pow 2) continuous_const
    have hcd : ContDiffOn ℝ ∞ (fun y ↦ K τ y) { y : ℝ | y ^ 2 < τ ^ 2 + 1 } :=
      hK_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨hτ.1, hy⟩
    have hd := ((hcd.differentiableOn (by simp) σ hτ.2).differentiableAt
      (hopen.mem_nhds hτ.2)).hasDerivAt
    have hd' : HasDerivAt (fun y ↦ K τ y) (deriv (fun y ↦ K τ y) σ) (-(-σ)) := by
      simpa [neg_neg] using hd
    have hneg : HasDerivAt (fun y ↦ K τ y) (deriv (fun y ↦ K τ y) σ * -1) (-σ) :=
      (hd'.comp (-σ) (hasDerivAt_neg (-σ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (hK_even τ y).symm)
    dsimp only [Kσ]; rw [hneg.deriv]; ring
  have hb'_eq : b' t = Kt t (t - 1) + Kσ t (t - 1) := by
    have ht0 : 0 < t := by linarith
    have hev : b =ᶠ[𝓝 t] fun τ ↦ K τ (τ - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with τ hτ using hb τ hτ
    have hp : (t, t - 1) ∈ ΩK := ⟨ht0, by nlinarith⟩
    have hgr := hasDerivAt_comp_graph_real hΩK (hK_cd.of_le (by simp)) hp
      ((hasDerivAt_id t).sub_const 1)
    have hgr' := hgr.congr_of_eventuallyEq hev
    rw [partialFst_def, partialSnd_def, mul_one] at hgr'
    exact (hb' t ht0).unique hgr'
  have ht0 : 0 < t := by linarith
  let δ := min (t / 2) (1 / 4 : ℝ); let B₀ := |t - 1| + δ
  obtain ⟨hδ0, hrect, hlim⟩ := rect_mem_kernelDomain ht0
  let rect : Set (ℝ × ℝ) := Set.Icc (-B₀) B₀ ×ˢ Set.Icc (t - δ) (t + δ)
  have hm : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) rect ΩK := fun q hq ↦ hrect q.1 hq.1 q.2 hq.2
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
  have hψc : Continuous (fun q : ℝ × ℝ ↦ ψ (r - q.1)) :=
    hψ.continuous.comp (continuous_const.sub continuous_fst)
  have hF_t : ContinuousOn (Function.uncurry fun σ τ ↦ Kt τ σ * ψ (r - σ)) rect :=
    (hKt_cd.continuousOn.comp hmap.continuousOn hm).mul hψc.continuousOn
  have hFt_t : ContinuousOn (Function.uncurry fun σ τ ↦ Ktt τ σ * ψ (r - σ)) rect :=
    (hKtt_cd.continuousOn.comp hmap.continuousOn hm).mul hψc.continuousOn
  have hder_t : ∀ σ ∈ Set.Icc (-B₀) B₀, ∀ τ ∈ Set.Icc (t - δ) (t + δ),
      HasDerivAt (fun x ↦ Kt x σ * ψ (r - σ)) (Ktt τ σ * ψ (r - σ)) τ := fun σ hσ τ hτ ↦ by
    have hK_sl : ContDiffOn ℝ ∞ (fun x ↦ Kt x σ) { x : ℝ | 0 < x ∧ σ ^ 2 < x ^ 2 + 1 } :=
      hKt_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx ↦ hx
    have hmem := hrect σ hσ τ hτ
    have hopen : IsOpen { x : ℝ | 0 < x ∧ σ ^ 2 < x ^ 2 + 1 } :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const ((continuous_pow 2).add continuous_const))
    have hd := ((hK_sl.differentiableOn (by simp) τ hmem).differentiableAt
      (hopen.mem_nhds hmem)).hasDerivAt
    exact (hd.congr_deriv hd.deriv.symm).mul_const (ψ (r - σ))
  have hnhds : ∀ᶠ τ in 𝓝 t, τ ∈ Set.Icc (t - δ) (t + δ) :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hleib_int := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (r := fun τ ↦ -(τ - 1)) (s := fun τ ↦ τ - 1) (A := -B₀) (B := B₀) (δ := δ) (t₀ := t)
    (r' := -1) (s' := 1) hδ0 hF_t hFt_t hder_t
    (by filter_upwards [hnhds] with τ hτ; exact (hlim τ hτ).1)
    (by filter_upwards [hnhds] with τ hτ; exact (hlim τ hτ).2)
    (((hasDerivAt_id t).sub_const 1).neg.congr_deriv (by ring))
    (((hasDerivAt_id t).sub_const 1).congr_deriv (by ring))
  have hd_ψ_sum : HasDerivAt (fun τ ↦ ψ (r - τ + 1) + ψ (r + τ - 1))
      (deriv ψ (r + t - 1) - deriv ψ (r - t + 1)) t := by
    have h1 := ((hψ.differentiable (by simp) (r - t + 1)).hasDerivAt).comp t
      (((hasDerivAt_id t).const_sub r).add_const 1)
    have h2 := ((hψ.differentiable (by simp) (r + t - 1)).hasDerivAt).comp t
      (((hasDerivAt_id t).const_add r).sub_const 1)
    refine (h1.add h2).congr_deriv ?_; ring
  have hd_term1 : HasDerivAt (fun τ ↦ b τ * (ψ (r - τ + 1) + ψ (r + τ - 1)))
      (b' t * (ψ (r - t + 1) + ψ (r + t - 1)) +
        b t * (deriv ψ (r + t - 1) - deriv ψ (r - t + 1))) t :=
    (hb' t ht0).mul hd_ψ_sum
  have hev_dt1 : derivWithin (fun τ ↦ convK K ψ τ r) (Set.Ici 1) =ᶠ[𝓝[Set.Ici 1] t]
      fun τ ↦ b τ * (ψ (r - τ + 1) + ψ (r + τ - 1)) +
        ∫ σ in (-(τ - 1))..(τ - 1), Kt τ σ * ψ (r - σ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : 0 < τ := by linarith [Set.mem_Ici.mp hτ]
    rw [(convK_deriv_t K hK_cd hK_even hψ hτ0 r).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 1 τ hτ), hb τ hτ0]
  have htt_val : derivWithin (fun s ↦ derivWithin (fun τ ↦ convK K ψ τ r) (Set.Ici 1) s)
      (Set.Ici 1) t =
      b' t * (ψ (r - t + 1) + ψ (r + t - 1)) +
        b t * (deriv ψ (r + t - 1) - deriv ψ (r - t + 1)) +
        (Kt t (t - 1) * (ψ (r - t + 1) + ψ (r + t - 1)) +
          ∫ σ in (-(t - 1))..(t - 1), Ktt t σ * ψ (r - σ)) := by
    have hsum := ((hd_term1.fun_add hleib_int).hasDerivWithinAt).congr_of_eventuallyEq hev_dt1
      (by have h := (convK_deriv_t K hK_cd hK_even hψ ht0 r).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Ici 1 t ht)
          dsimp only [Pi.add_apply, Kt]
          rw [h, hb t ht0])
    rw [hsum.derivWithin (uniqueDiffOn_Ici 1 t ht), hKt_even t (t - 1),
      show r - (t - 1) = r - t + 1 by ring, show r - -(t - 1) = r + t - 1 by ring]
    ring
  have hKσ_con_der : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → ∀ y : ℝ,
      HasDerivAt (fun z ↦ convK K φ t z) (convK K (deriv φ) t y) y := fun φ hφ y ↦ by
    let rect_y : Set (ℝ × ℝ) := Set.Icc (-(t - 1)) (t - 1) ×ˢ Set.Icc (y - 1) (y + 1)
    have hK_sl : ContinuousOn (fun σ ↦ K t σ) (Set.Icc (-(t - 1)) (t - 1)) :=
      hK_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun σ hσ ↦ ⟨ht0, by
          have := abs_le.mpr hσ; have : σ ^ 2 ≤ (t - 1) ^ 2 := by rw [← sq_abs σ]; gcongr
          change σ ^ 2 < t ^ 2 + 1; nlinarith⟩
    have hF_y : ContinuousOn (Function.uncurry fun σ z ↦ K t σ * φ (z - σ)) rect_y :=
      (hK_sl.comp continuousOn_fst fun q (hq : q ∈ rect_y) ↦ hq.1).mul
        (hφ.continuous.comp (continuous_snd.sub continuous_fst)).continuousOn
    have hFt_y : ContinuousOn (Function.uncurry fun σ z ↦ K t σ * deriv φ (z - σ)) rect_y :=
      (hK_sl.comp continuousOn_fst fun q (hq : q ∈ rect_y) ↦ hq.1).mul
        ((hφ.continuous_deriv (by simp)).comp (continuous_snd.sub continuous_fst)).continuousOn
    have hmem_l : -(t - 1) ∈ Set.Icc (-(t - 1)) (t - 1) := ⟨le_rfl, by linarith⟩
    have hmem_r : t - 1 ∈ Set.Icc (-(t - 1)) (t - 1) := ⟨by linarith, le_rfl⟩
    have hleib_y := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (r := fun _ ↦ -(t - 1)) (s := fun _ ↦ t - 1) (A := -(t - 1)) (B := t - 1) (δ := 1)
      (t₀ := y) (r' := 0) (s' := 0) one_pos hF_y hFt_y
      (fun σ _ z _ ↦ by
        have hd := ((hφ.differentiable (by simp) (z - σ)).hasDerivAt).comp z
          ((hasDerivAt_id z).sub_const σ)
        simpa [Function.comp_def] using hd.const_mul (K t σ))
      (Eventually.of_forall fun _ ↦ hmem_l) (Eventually.of_forall fun _ ↦ hmem_r)
      (hasDerivAt_const y _) (hasDerivAt_const y _)
    refine hleib_y.congr_deriv ?_
    simp [convK]
  have hrr_eq : deriv (deriv (fun y ↦ convK K ψ t y)) r = convK K (deriv (deriv ψ)) t r := by
    have hf : deriv (fun y ↦ convK K ψ t y) = fun y ↦ convK K (deriv ψ) t y :=
      funext fun y ↦ (hKσ_con_der ψ hψ y).deriv
    rw [hf]
    exact (hKσ_con_der (deriv ψ) (ContDiff.deriv' hψ) r).deriv
  have hsub_dom : ∀ σ ∈ Set.Icc (-(t - 1)) (t - 1), (t, σ) ∈ ΩK := fun σ hσ ↦ by
    have : σ ^ 2 ≤ (t - 1) ^ 2 := by
      rw [← sq_abs σ]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hσ) 2
    exact ⟨ht0, by nlinarith⟩
  have hIcc_eq : Set.uIcc (-(t - 1)) (t - 1) = Set.Icc (-(t - 1)) (t - 1) :=
    Set.uIcc_of_le (by linarith)
  have hmin_eq : min (-(t - 1)) (t - 1) = -(t - 1) := min_eq_left (by linarith)
  have hmax_eq : max (-(t - 1)) (t - 1) = t - 1 := max_eq_right (by linarith)
  have hK_sl_c : ContinuousOn (fun σ ↦ K t σ) (Set.uIcc (-(t - 1)) (t - 1)) :=
    hK_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun σ hσ ↦ hsub_dom σ (hIcc_eq ▸ hσ)
  have hKσ_sl_c : ContinuousOn (fun σ ↦ Kσ t σ) (Set.uIcc (-(t - 1)) (t - 1)) :=
    hKσ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun σ hσ ↦ hsub_dom σ (hIcc_eq ▸ hσ)
  have hKσσ_sl_c : ContinuousOn (fun σ ↦ Kσσ t σ) (Set.uIcc (-(t - 1)) (t - 1)) :=
    hKσσ_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun σ hσ ↦ hsub_dom σ (hIcc_eq ▸ hσ)
  have hder_K : ∀ σ ∈ Set.Ioo (min (-(t - 1)) (t - 1)) (max (-(t - 1)) (t - 1)),
      HasDerivAt (fun y ↦ K t y) (Kσ t σ) σ := fun σ hσ ↦ by
    rw [hmin_eq, hmax_eq] at hσ
    have hmem : (t, σ) ∈ ΩK := hsub_dom σ ⟨hσ.1.le, hσ.2.le⟩
    have hopen : IsOpen { y : ℝ | y ^ 2 < t ^ 2 + 1 } :=
      isOpen_lt (continuous_pow 2) continuous_const
    have hcd : ContDiffOn ℝ ∞ (fun y ↦ K t y) { y : ℝ | y ^ 2 < t ^ 2 + 1 } :=
      hK_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨ht0, hy⟩
    have hd := ((hcd.differentiableOn (by simp) σ hmem.2).differentiableAt
      (hopen.mem_nhds hmem.2)).hasDerivAt
    exact hd.congr_deriv hd.deriv.symm
  have hder_Kσ : ∀ σ ∈ Set.Ioo (min (-(t - 1)) (t - 1)) (max (-(t - 1)) (t - 1)),
      HasDerivAt (fun y ↦ Kσ t y) (Kσσ t σ) σ := fun σ hσ ↦ by
    rw [hmin_eq, hmax_eq] at hσ
    have hmem : (t, σ) ∈ ΩK := hsub_dom σ ⟨hσ.1.le, hσ.2.le⟩
    have hopen : IsOpen { y : ℝ | y ^ 2 < t ^ 2 + 1 } :=
      isOpen_lt (continuous_pow 2) continuous_const
    have hcd : ContDiffOn ℝ ∞ (fun y ↦ Kσ t y) { y : ℝ | y ^ 2 < t ^ 2 + 1 } :=
      hKσ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨ht0, hy⟩
    have hd := ((hcd.differentiableOn (by simp) σ hmem.2).differentiableAt
      (hopen.mem_nhds hmem.2)).hasDerivAt
    exact hd.congr_deriv hd.deriv.symm
  have hder_negφ : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → ∀ σ : ℝ,
      HasDerivAt (fun y ↦ -φ (r - y)) (deriv φ (r - σ)) σ := fun φ hφ σ ↦ by
    have hd := ((hφ.differentiable (by simp) (r - σ)).hasDerivAt).comp σ
      ((hasDerivAt_id σ).const_sub r)
    simpa [Function.comp_def, mul_neg_one, neg_neg] using hd.fun_neg
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -(t - 1)) (b := t - 1) (u := K t) (u' := Kσ t)
    (v := fun σ ↦ -(deriv ψ) (r - σ)) (v' := fun σ ↦ (deriv (deriv ψ)) (r - σ))
    hK_sl_c
    ((hψ.continuous_deriv (by simp)).comp (continuous_const.sub continuous_id)).neg.continuousOn
    hder_K (fun σ _ ↦ hder_negφ (deriv ψ) (contDiff_infty_iff_deriv.mp hψ).2 σ)
    hKσ_sl_c.intervalIntegrable
    ((((contDiff_infty_iff_deriv.mp hψ).2).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -(t - 1)) (b := t - 1) (u := Kσ t) (u' := Kσσ t)
    (v := fun σ ↦ -ψ (r - σ)) (v' := fun σ ↦ (deriv ψ) (r - σ))
    hKσ_sl_c (hψ.continuous.comp (continuous_const.sub continuous_id)).neg.continuousOn
    hder_Kσ (fun σ _ ↦ hder_negφ ψ hψ σ)
    hKσσ_sl_c.intervalIntegrable
    ((hψ.continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable
  have hint_zero : (∫ σ in (-(t - 1))..(t - 1), Ktt t σ * ψ (r - σ)) -
      (∫ σ in (-(t - 1))..(t - 1), Kσσ t σ * ψ (r - σ)) -
      lam * (lam + 1) / t ^ 2 * convK K ψ t r = 0 := by
    let ψc : ℝ → ℝ := fun σ ↦ ψ (r - σ)
    have hψc_c : ContinuousOn ψc (Set.uIcc (-(t - 1)) (t - 1)) :=
      (hψ.continuous.comp (continuous_const.sub continuous_id)).continuousOn
    have hi1 : IntervalIntegrable (fun σ ↦ Ktt t σ * ψ (r - σ)) volume (-(t - 1)) (t - 1) :=
      ((hKtt_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun σ hσ ↦ hsub_dom σ (hIcc_eq ▸ hσ)).mul hψc_c).intervalIntegrable
    have hi2 : IntervalIntegrable (fun σ ↦ Kσσ t σ * ψ (r - σ)) volume (-(t - 1)) (t - 1) :=
      (hKσσ_sl_c.mul hψc_c).intervalIntegrable
    have hi3 : IntervalIntegrable (fun σ ↦ lam * (lam + 1) / t ^ 2 * (K t σ * ψ (r - σ)))
        volume (-(t - 1)) (t - 1) :=
      (continuousOn_const.mul (hK_sl_c.mul hψc_c)).intervalIntegrable
    rw [convK, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    refine (intervalIntegral.integral_congr fun σ hσ ↦ ?_).trans intervalIntegral.integral_zero
    have hmem := hsub_dom σ (hIcc_eq ▸ hσ)
    have hpde := hK_pde t σ hmem.1 hmem.2
    change Ktt t σ * ψ (r - σ) - Kσσ t σ * ψ (r - σ) -
      lam * (lam + 1) / t ^ 2 * (K t σ * ψ (r - σ)) = 0
    linear_combination ψ (r - σ) * hpde
  simp only [mul_neg, intervalIntegral.integral_neg] at hibp1 hibp2
  have hconv_rr : convK K (deriv (deriv ψ)) t r =
      b t * (deriv ψ (r + t - 1) - deriv ψ (r - t + 1)) -
        Kσ t (t - 1) * (ψ (r - t + 1) + ψ (r + t - 1)) +
        ∫ σ in (-(t - 1))..(t - 1), Kσσ t σ * ψ (r - σ) := by
    rw [convK, hibp1, hibp2, hb t ht0, hK_even t (t - 1),
      hKσ_odd t (t - 1) (hsub_dom (t - 1) ⟨by linarith, le_rfl⟩),
      show r - (t - 1) = r - t + 1 by ring, show r - -(t - 1) = r + t - 1 by ring]
    ring
  rw [htt_val, hrr_eq, hconv_rr, hb'_eq]
  linear_combination hint_zero

/-- Smoothness of `psiLin` on `(0, ∞) × ℝ`. -/
theorem psiLin_contDiffOn_Ioi (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ psiLin μ u₀ u₁ ε p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let lam := liouvilleLambda μ
  obtain ⟨hK1_cd, hK0_cd⟩ := epdK_contDiffOn lam
  have hψ₀ := psiZero_contDiff hu₀; have hψ₁ := psiOne_contDiff hu₀ hu₁ μ
  have hterm0 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ ε / 2 * (psiZero u₀ (p.2 + p.1 - 1) + psiZero u₀ (p.2 - p.1 + 1)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (contDiff_const.mul ((hψ₀.comp (by fun_prop)).add (hψ₀.comp (by fun_prop)))).contDiffOn
  have hconv0 := (contDiff_const (c := ε * epdConst lam)).contDiffOn.mul
    (convK_contDiffOn_Ioi (epdK0 lam) (psiZero u₀) hK0_cd hψ₀)
  have hconv1 := (contDiff_const (c := ε * epdConst lam)).contDiffOn.mul
    (convK_contDiffOn_Ioi (epdK1 lam) (psiOne u₀ u₁ μ) hK1_cd hψ₁)
  exact ((hterm0.add hconv0).add hconv1).congr fun p _ ↦ by
    rw [psiLin_def, convK_eq, convK_eq]

/-- Initial position value `ψ_lin(1, r) = ε ψ_0(r)` at `t = 1`. -/
@[simp]
theorem psiLin_ic0 (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε r : ℝ) :
    psiLin μ u₀ u₁ ε 1 r = ε * psiZero u₀ r := by
  rw [psiLin_def]
  have h1 : r - 1 + 1 = r := by ring
  have h2 : r + 1 - 1 = r := by ring
  rw [h1, h2, intervalIntegral.integral_same, intervalIntegral.integral_same]
  ring

/-- Initial velocity value `∂_t ψ_lin(1, r) = ε ψ_1(r)` at `t = 1`. -/
theorem psiLin_ic1 (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (ε r : ℝ) :
    derivWithin (fun s ↦ psiLin μ u₀ u₁ ε s r) (Set.Ici 1) 1 = ε * psiOne u₀ u₁ μ r := by
  let lam := liouvilleLambda μ
  obtain ⟨hK1_cd, hK0_cd⟩ := epdK_contDiffOn lam
  have hψ₀ := psiZero_contDiff hu₀
  have hψ₁ := psiOne_contDiff hu₀ hu₁ μ
  have hfun : (fun s ↦ psiLin μ u₀ u₁ ε s r) = fun s ↦
      ε / 2 * (psiZero u₀ (r + s - 1) + psiZero u₀ (r - s + 1)) +
        ε * epdConst lam * convK (epdK0 lam) (psiZero u₀) s r +
        ε * epdConst lam * convK (epdK1 lam) (psiOne u₀ u₁ μ) s r :=
    funext fun s ↦ by rw [psiLin_def, convK_eq, convK_eq]
  have hd0 :
      HasDerivAt (fun s ↦ ε / 2 * (psiZero u₀ (r + s - 1) + psiZero u₀ (r - s + 1))) 0 1 := by
    have hp0 : HasDerivAt (fun s : ℝ ↦ r + s - 1) 1 1 :=
      ((hasDerivAt_id' (1 : ℝ)).const_add r).sub_const 1
    have hm0 : HasDerivAt (fun s : ℝ ↦ r - s + 1) (-1) 1 :=
      ((hasDerivAt_id' (1 : ℝ)).const_sub r).add_const 1
    have hp := ((hψ₀.differentiable (by simp) _).hasDerivAt).comp 1 hp0
    have hm := ((hψ₀.differentiable (by simp) _).hasDerivAt).comp 1 hm0
    dsimp only [Function.comp_def] at hp hm
    have hp' : HasDerivAt (fun s ↦ psiZero u₀ (r + s - 1)) (deriv (psiZero u₀) r) 1 := by
      simpa [show r + (1 : ℝ) - 1 = r by ring] using hp
    have hm' : HasDerivAt (fun s ↦ psiZero u₀ (r - s + 1)) (-deriv (psiZero u₀) r) 1 := by
      simpa [show r - (1 : ℝ) + 1 = r by ring] using hm
    exact ((hp'.fun_add hm').const_mul (ε / 2)).congr_deriv (by ring)
  have hdK0 := (convK_deriv_t (epdK0 lam) hK0_cd (epdK0_neg lam) hψ₀ one_pos r).const_mul
    (ε * epdConst lam)
  have hdK1 := (convK_deriv_t (epdK1 lam) hK1_cd (epdK1_neg lam) hψ₁ one_pos r).const_mul
    (ε * epdConst lam)
  have htot : HasDerivAt (fun s ↦ psiLin μ u₀ u₁ ε s r)
      (0 + ε * epdConst lam * (epdK0 lam 1 (1 - 1) * (psiZero u₀ (r - 1 + 1) +
        psiZero u₀ (r + 1 - 1)) +
        ∫ σ in (-(1 - 1))..(1 - 1), deriv (fun τ ↦ epdK0 lam τ σ) 1 * psiZero u₀ (r - σ)) +
        ε * epdConst lam * (epdK1 lam 1 (1 - 1) * (psiOne u₀ u₁ μ (r - 1 + 1) +
          psiOne u₀ u₁ μ (r + 1 - 1)) +
          ∫ σ in (-(1 - 1))..(1 - 1),
            deriv (fun τ ↦ epdK1 lam τ σ) 1 * psiOne u₀ u₁ μ (r - σ))) 1 :=
    ((hd0.fun_add hdK0).fun_add hdK1).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ congr_fun hfun s)
  rw [htot.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl)]
  simp only [sub_self, neg_zero, intervalIntegral.integral_same, add_zero, zero_add,
    show r - (1 : ℝ) + 1 = r by ring, show r + (1 : ℝ) - 1 = r by ring, epdK0_zero, zero_mul,
    mul_zero]
  have hk1 : epdK1 lam 1 0 = (4 : ℝ) ^ lam := by simpa using epdK1_sub_one lam one_pos
  rw [hk1]
  have hnorm := two_mul_epdConst_mul_four_rpow lam
  calc ε * epdConst lam * ((4 : ℝ) ^ lam * (psiOne u₀ u₁ μ r + psiOne u₀ u₁ μ r))
      = ε * (2 * epdConst lam * (4 : ℝ) ^ lam) * psiOne u₀ u₁ μ r := by ring
    _ = ε * psiOne u₀ u₁ μ r := by rw [hnorm, mul_one]

/-- Exact homogeneous 1D wave PDE `∂_t^2 ψ_lin - ∂_r^2 ψ_lin - λ(λ+1)/t² ψ_lin = 0` on
`[1, ∞) × ℝ`. -/
theorem psiLin_pde (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁) (ε : ℝ) {t : ℝ} (ht : 1 ≤ t) (r : ℝ) :
    derivWithin (fun s ↦ derivWithin (fun τ ↦ psiLin μ u₀ u₁ ε τ r) (Set.Ici 1) s)
        (Set.Ici 1) t -
      deriv (deriv (fun y ↦ psiLin μ u₀ u₁ ε t y)) r -
      liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * psiLin μ u₀ u₁ ε t r = 0 := by
  let lam := liouvilleLambda μ; let c := epdConst lam
  let ψ₀ := psiZero u₀; let ψ₁ := psiOne u₀ u₁ μ
  let W : ℝ → ℝ → ℝ := fun τ y ↦ ε / 2 * (ψ₀ (y + τ - 1) + ψ₀ (y - τ + 1))
  let I₀ : ℝ → ℝ → ℝ := fun τ y ↦ convK (epdK0 lam) ψ₀ τ y
  let I₁ : ℝ → ℝ → ℝ := fun τ y ↦ convK (epdK1 lam) ψ₁ τ y
  have hfun : (fun q : ℝ × ℝ ↦ psiLin μ u₀ u₁ ε q.1 q.2) =
      fun q ↦ W q.1 q.2 + ε * c * I₀ q.1 q.2 + ε * c * I₁ q.1 q.2 :=
    funext fun q ↦ by rw [psiLin_def, convK_eq, convK_eq]
  obtain ⟨hK1_cd, hK0_cd⟩ := epdK_contDiffOn lam
  have hψ₀ := psiZero_contDiff hu₀; have hψ₁ := psiOne_contDiff hu₀ hu₁ μ
  have hW_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ W q.1 q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (contDiff_const.mul ((hψ₀.comp (by fun_prop)).add (hψ₀.comp (by fun_prop)))).contDiffOn
  have hI0_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ I₀ q.1 q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    convK_contDiffOn_Ioi (epdK0 lam) ψ₀ hK0_cd hψ₀
  have hI1_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ I₁ q.1 q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    convK_contDiffOn_Ioi (epdK1 lam) ψ₁ hK1_cd hψ₁
  have hslice_t : ∀ F : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ F q.1 q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) →
      ContDiffOn ℝ 2 (fun τ ↦ F τ r) (Set.Ici 1) := fun F hF ↦
    (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun τ hτ ↦ ⟨lt_of_lt_of_le one_pos hτ, trivial⟩).of_le (WithTop.coe_le_coe.mpr le_top)
  have hW_t := hslice_t W hW_cd; have hI0_t := hslice_t I₀ hI0_cd; have hI1_t := hslice_t I₁ hI1_cd
  have hslice_r : ∀ F : ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ F q.1 q.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) →
      ContDiff ℝ ∞ (fun y ↦ F t y) := fun F hF ↦ by
    rw [← contDiffOn_univ]
    exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y _ ↦ ⟨lt_of_lt_of_le one_pos ht, trivial⟩
  have hW_r := hslice_r W hW_cd; have hI0_r := hslice_r I₀ hI0_cd; have hI1_r := hslice_r I₁ hI1_cd
  have hud := uniqueDiffOn_Ici (1 : ℝ)
  have hdt_lin : ∀ F G : ℝ → ℝ, ContDiffOn ℝ 2 F (Set.Ici 1) → ContDiffOn ℝ 2 G (Set.Ici 1) →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ F τ + G τ) (Set.Ici 1) s) (Set.Ici 1) t =
        derivWithin (fun s ↦ derivWithin F (Set.Ici 1) s) (Set.Ici 1) t +
        derivWithin (fun s ↦ derivWithin G (Set.Ici 1) s) (Set.Ici 1) t := fun F G hF hG ↦ by
    have hev : derivWithin (fun τ ↦ F τ + G τ) (Set.Ici 1) =ᶠ[𝓝[Set.Ici 1] t]
        fun s ↦ derivWithin F (Set.Ici 1) s + derivWithin G (Set.Ici 1) s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((hF.differentiableOn (by norm_num) s hs).hasDerivWithinAt.fun_add
        (hG.differentiableOn (by norm_num) s hs).hasDerivWithinAt).derivWithin (hud s hs)
    have hF1 := (hF.derivWithin hud (m := 1) (by norm_num)).differentiableOn one_ne_zero t ht
    have hG1 := (hG.derivWithin hud (m := 1) (by norm_num)).differentiableOn one_ne_zero t ht
    have hsum := (hF1.hasDerivWithinAt.fun_add hG1.hasDerivWithinAt).congr_of_eventuallyEq
      hev (hev.self_of_nhdsWithin ht)
    exact hsum.derivWithin (hud t ht)
  have hdt_cmul : ∀ (a : ℝ) (F : ℝ → ℝ), ContDiffOn ℝ 2 F (Set.Ici 1) →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ a * F τ) (Set.Ici 1) s) (Set.Ici 1) t =
        a * derivWithin (fun s ↦ derivWithin F (Set.Ici 1) s) (Set.Ici 1) t := fun a F hF ↦ by
    have hev : derivWithin (fun τ ↦ a * F τ) (Set.Ici 1) =ᶠ[𝓝[Set.Ici 1] t]
        fun s ↦ a * derivWithin F (Set.Ici 1) s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ((hF.differentiableOn (by norm_num) s hs).hasDerivWithinAt.const_mul a).derivWithin
        (hud s hs)
    have hF1 := (hF.derivWithin hud (m := 1) (by norm_num)).differentiableOn one_ne_zero t ht
    have hcm := (hF1.hasDerivWithinAt.const_mul a).congr_of_eventuallyEq
      hev (hev.self_of_nhdsWithin ht)
    exact hcm.derivWithin (hud t ht)
  have hdr_lin : ∀ F G : ℝ → ℝ, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      deriv (deriv (fun y ↦ F y + G y)) r = deriv (deriv F) r + deriv (deriv G) r :=
    fun F G hF hG ↦ by
    have hev : deriv (fun y ↦ F y + G y) =ᶠ[𝓝 r] fun y ↦ deriv F y + deriv G y :=
      Eventually.of_forall fun y ↦
        ((hF.differentiable (by simp) y).hasDerivAt.fun_add
          (hG.differentiable (by simp) y).hasDerivAt).deriv
    rw [hev.deriv_eq]
    exact ((((contDiff_infty_iff_deriv.mp hF).2).differentiable (by simp) r).hasDerivAt.fun_add
      (((contDiff_infty_iff_deriv.mp hG).2).differentiable (by simp) r).hasDerivAt).deriv
  have hdr_cmul : ∀ (a : ℝ) (F : ℝ → ℝ), ContDiff ℝ ∞ F →
      deriv (deriv (fun y ↦ a * F y)) r = a * deriv (deriv F) r := fun a F hF ↦ by
    have hev : deriv (fun y ↦ a * F y) =ᶠ[𝓝 r] fun y ↦ a * deriv F y :=
      Eventually.of_forall fun y ↦ ((hF.differentiable (by simp) y).hasDerivAt.const_mul a).deriv
    rw [hev.deriv_eq]
    exact ((((contDiff_infty_iff_deriv.mp hF).2).differentiable (by simp) r).hasDerivAt.const_mul
      a).deriv
  have hψ_t_fun : (fun τ ↦ psiLin μ u₀ u₁ ε τ r) =
      fun τ ↦ (W τ r + ε * c * I₀ τ r) + ε * c * I₁ τ r := funext fun τ ↦ congr_fun hfun (τ, r)
  have hψ_r_fun : (fun y ↦ psiLin μ u₀ u₁ ε t y) =
      fun y ↦ (W t y + ε * c * I₀ t y) + ε * c * I₁ t y := funext fun y ↦ congr_fun hfun (t, y)
  have hdt_all : derivWithin (fun s ↦ derivWithin (fun τ ↦ psiLin μ u₀ u₁ ε τ r) (Set.Ici 1) s)
      (Set.Ici 1) t =
      derivWithin (fun s ↦ derivWithin (fun τ ↦ W τ r) (Set.Ici 1) s) (Set.Ici 1) t +
        ε * c * derivWithin (fun s ↦ derivWithin (fun τ ↦ I₀ τ r) (Set.Ici 1) s) (Set.Ici 1) t +
        ε * c * derivWithin (fun s ↦ derivWithin (fun τ ↦ I₁ τ r) (Set.Ici 1) s) (Set.Ici 1) t := by
    rw [hψ_t_fun, hdt_lin _ _ (hW_t.add (contDiffOn_const.mul hI0_t))
        (contDiffOn_const.mul hI1_t),
      hdt_lin _ _ hW_t (contDiffOn_const.mul hI0_t), hdt_cmul (ε * c) _ hI0_t,
      hdt_cmul (ε * c) _ hI1_t]
  have hdr_all : deriv (deriv (fun y ↦ psiLin μ u₀ u₁ ε t y)) r =
      deriv (deriv (fun y ↦ W t y)) r +
        ε * c * deriv (deriv (fun y ↦ I₀ t y)) r +
        ε * c * deriv (deriv (fun y ↦ I₁ t y)) r := by
    rw [hψ_r_fun, hdr_lin _ _ (hW_r.add (contDiff_const.mul hI0_r))
        (contDiff_const.mul hI1_r),
      hdr_lin _ _ hW_r (contDiff_const.mul hI0_r), hdr_cmul (ε * c) _ hI0_r,
      hdr_cmul (ε * c) _ hI1_r]
  have hW_wave : derivWithin (fun s ↦ derivWithin (fun τ ↦ W τ r) (Set.Ici 1) s) (Set.Ici 1) t -
      deriv (deriv (fun y ↦ W t y)) r = 0 := by
    have hWt_ev : derivWithin (fun τ ↦ W τ r) (Set.Ici 1) =ᶠ[𝓝[Set.Ici 1] t]
        fun τ ↦ ε / 2 * (deriv ψ₀ (r + τ - 1) - deriv ψ₀ (r - τ + 1)) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hp := ((hψ₀.differentiable (by simp) _).hasDerivAt).comp τ
        (((hasDerivAt_id' τ).const_add r).sub_const 1)
      have hm := ((hψ₀.differentiable (by simp) _).hasDerivAt).comp τ
        (((hasDerivAt_id' τ).const_sub r).add_const 1)
      have hsum : HasDerivAt (fun x ↦ W x r)
          (ε / 2 * (deriv ψ₀ (r + τ - 1) - deriv ψ₀ (r - τ + 1))) τ :=
        ((hp.fun_add hm).const_mul (ε / 2)).congr_deriv (by ring)
      exact hsum.hasDerivWithinAt.derivWithin (hud τ hτ)
    have hWtt_d : HasDerivAt (fun s ↦ ε / 2 * (deriv ψ₀ (r + s - 1) - deriv ψ₀ (r - s + 1)))
        (ε / 2 * (deriv (deriv ψ₀) (r + t - 1) + deriv (deriv ψ₀) (r - t + 1))) t := by
      have hp :=
        ((((contDiff_infty_iff_deriv.mp hψ₀).2).differentiable (by simp) _).hasDerivAt).comp t
          (((hasDerivAt_id' t).const_add r).sub_const 1)
      have hm :=
        ((((contDiff_infty_iff_deriv.mp hψ₀).2).differentiable (by simp) _).hasDerivAt).comp t
          (((hasDerivAt_id' t).const_sub r).add_const 1)
      exact ((hp.fun_sub hm).const_mul (ε / 2)).congr_deriv (by ring)
    have hWtt : derivWithin (fun s ↦ derivWithin (fun τ ↦ W τ r) (Set.Ici 1) s) (Set.Ici 1) t =
        ε / 2 * (deriv (deriv ψ₀) (r + t - 1) + deriv (deriv ψ₀) (r - t + 1)) :=
      (hWtt_d.hasDerivWithinAt.congr_of_eventuallyEq hWt_ev
        (hWt_ev.self_of_nhdsWithin ht)).derivWithin (hud t ht)
    have hWr_ev : deriv (fun y ↦ W t y) =ᶠ[𝓝 r]
        fun y ↦ ε / 2 * (deriv ψ₀ (y + t - 1) + deriv ψ₀ (y - t + 1)) :=
      Eventually.of_forall fun y ↦ by
        have hp := ((hψ₀.differentiable (by simp) _).hasDerivAt).comp y
          (((hasDerivAt_id' y).add_const t).sub_const 1)
        have hm := ((hψ₀.differentiable (by simp) _).hasDerivAt).comp y
          (((hasDerivAt_id' y).sub_const t).add_const 1)
        exact (((hp.fun_add hm).const_mul (ε / 2)).congr_deriv (by ring)).deriv
    have hWrr_d : HasDerivAt (fun y ↦ ε / 2 * (deriv ψ₀ (y + t - 1) + deriv ψ₀ (y - t + 1)))
        (ε / 2 * (deriv (deriv ψ₀) (r + t - 1) + deriv (deriv ψ₀) (r - t + 1))) r := by
      have hp :=
        ((((contDiff_infty_iff_deriv.mp hψ₀).2).differentiable (by simp) _).hasDerivAt).comp r
          (((hasDerivAt_id' r).add_const t).sub_const 1)
      have hm :=
        ((((contDiff_infty_iff_deriv.mp hψ₀).2).differentiable (by simp) _).hasDerivAt).comp r
          (((hasDerivAt_id' r).sub_const t).add_const 1)
      exact ((hp.fun_add hm).const_mul (ε / 2)).congr_deriv (by ring)
    have hWrr : deriv (deriv (fun y ↦ W t y)) r =
        ε / 2 * (deriv (deriv ψ₀) (r + t - 1) + deriv (deriv ψ₀) (r - t + 1)) := by
      rw [hWr_ev.deriv_eq, hWrr_d.deriv]
    rw [hWtt, hWrr, sub_self]
  have hI0_wave := convK_wave_op lam (epdK0 lam) hK0_cd (epdK0_neg lam)
    (fun t σ ht0 hσ ↦ epdK0_pde_t lam ht0 hσ)
    (fun τ ↦ (4 : ℝ) ^ lam * lam * (lam + 1) * (1 - τ⁻¹) / 2)
    (fun τ ↦ (4 : ℝ) ^ lam * lam * (lam + 1) / (2 * τ ^ 2))
    (fun τ hτ ↦ (epdK0_sub_one lam hτ).symm)
    (fun τ hτ ↦ by
      have hd := hasDerivAt_epdK0_sub_one lam hτ
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hτ] with s hs
      exact (epdK0_sub_one lam hs).symm)
    hψ₀ ht r
  have hI1_wave := convK_wave_op lam (epdK1 lam) hK1_cd (epdK1_neg lam)
    (fun t σ ht0 hσ ↦ by
      conv_lhs => simp only [epdK1_def]
      exact epdKernel_pde_t_of_sq_lt lam ht0 one_pos (by simpa using hσ))
    (fun _ ↦ (4 : ℝ) ^ lam) (fun _ ↦ 0)
    (fun τ hτ ↦ (epdK1_sub_one lam hτ).symm)
    (fun τ _ ↦ hasDerivAt_const τ _)
    hψ₁ ht r
  have hnorm := two_mul_epdConst_mul_four_rpow lam
  have hI0_term : ε * c * (2 * ((4 : ℝ) ^ lam * lam * (lam + 1) / (2 * t ^ 2)) *
      (ψ₀ (r + t - 1) + ψ₀ (r - t + 1))) -
      lam * (lam + 1) / t ^ 2 * W t r = 0 := by
    have hcoeff : ε * c * (2 * ((4 : ℝ) ^ lam * lam * (lam + 1) / (2 * t ^ 2))) =
        lam * (lam + 1) / t ^ 2 * (ε / 2) := calc
      ε * c * (2 * ((4 : ℝ) ^ lam * lam * (lam + 1) / (2 * t ^ 2)))
          = (2 * c * (4 : ℝ) ^ lam) * (lam * (lam + 1) / t ^ 2 * (ε / 2)) := by ring
      _ = lam * (lam + 1) / t ^ 2 * (ε / 2) := by rw [show c = epdConst lam by rfl, hnorm, one_mul]
    dsimp only [W]
    rw [← mul_assoc (lam * (lam + 1) / t ^ 2) (ε / 2), ← mul_assoc (ε * c), hcoeff, sub_self]
  rw [hdt_all, hdr_all, congr_fun hfun (t, r)]
  dsimp only [lam, c, ψ₀, ψ₁, I₀, I₁] at hI0_wave hI1_wave hI0_term ⊢
  linear_combination hW_wave + ε * epdConst (liouvilleLambda μ) * hI0_wave +
    ε * epdConst (liouvilleLambda μ) * hI1_wave + hI0_term

end LinearWavePDE

/-! ### 3. Global Smoothness and Origin Initial Velocity of `wLin` -/

section LinearWProperties

private lemma wLin_eq_hadamard_Ioi {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁)
    (μ ε : ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    wLin μ u₀ u₁ ε t r = ∫ θ in (0 : ℝ)..1, deriv (fun y ↦ psiLin μ u₀ u₁ ε t y) (θ * r) := by
  by_cases hr : r = 0
  · subst hr
    rw [wLin_def]; simp only [ite_true, mul_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul]
  · rw [wLin_of_ne_zero μ u₀ u₁ ε t hr]
    have hslice : ContDiff ℝ ∞ (fun y ↦ psiLin μ u₀ u₁ ε t y) := by
      rw [← contDiffOn_univ]
      exact (psiLin_contDiffOn_Ioi μ hu₀ hu₁ ε).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ) fun y _ ↦ ⟨ht, trivial⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hslice.differentiable (by simp) y).hasDerivAt)
      ((hslice.continuous_deriv (by simp)).intervalIntegrable 0 r)
    rw [psiLin_zero hu₀r hu₁r, sub_zero] at hftc
    have hcomp := intervalIntegral.smul_integral_comp_mul_add
      (f := fun y ↦ deriv (fun z ↦ psiLin μ u₀ u₁ ε t z) y) (a := (0 : ℝ)) (b := 1) r 0
    simp only [smul_eq_mul, mul_zero, mul_one, add_zero] at hcomp
    rw [hftc] at hcomp; rw [← hcomp]; field_simp [hr]

/-- Joint `C^∞` smoothness of `w_lin` on `(0, ∞) × ℝ` across `r = 0`. -/
theorem wLin_contDiffOn_Ioi (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ wLin μ u₀ u₁ ε p.1 p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let U : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ psiLin μ u₀ u₁ ε p.1 p.2
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ U := psiLin_contDiffOn_Ioi μ hu₀ hu₁ ε
  have hG_cd : ContDiffOn ℝ ∞ (partialSnd Ψ) U := hΨ_cd.partialSnd hU
  let W : Set ((ℝ × ℝ) × ℝ) := (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)
  have hW : IsOpen W := (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ partialSnd Ψ (q.1.1, q.2 * q.1.2)
  have hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2 * q.1.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
  have hF_cd : ContDiffOn ℝ ∞ F W := hG_cd.comp hg.contDiffOn fun q hq ↦ ⟨hq.1.1, trivial⟩
  have hint_cd := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (integrable_const (1 : ℝ) : Integrable (fun _ : unitInterval ↦ (1 : ℝ)) volume)
    continuous_subtype_val hW hF_cd (fun p (hp : p ∈ U) θ ↦ ⟨⟨hp.1, trivial⟩, trivial⟩)
  refine hint_cd.congr fun ⟨t, r⟩ htr ↦ ?_
  have hunit : (∫ θ : unitInterval, (1 : ℝ) • F ((t, r), (θ : ℝ))) =
      ∫ θ in (0 : ℝ)..1, F ((t, r), θ) := by
    simp only [one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc]
  rw [hunit, wLin_eq_hadamard_Ioi hu₀ hu₁ hu₀r hu₁r μ ε htr.1 r]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [F, partialSnd_def, Ψ]

/-- Right time differentiability of `s ↦ w_lin(s, 0)` at `s = 1`. -/
theorem wLin_differentiableWithinAt_zero (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (ε : ℝ) :
    DifferentiableWithinAt ℝ (fun s ↦ wLin μ u₀ u₁ ε s 0) (Set.Ici 1) 1 := by
  have hcd : ContDiffOn ℝ ∞ (fun s ↦ wLin μ u₀ u₁ ε s 0) (Set.Ioi 0) :=
    (wLin_contDiffOn_Ioi μ hu₀ hu₁ hu₀r hu₁r ε).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, trivial⟩
  exact ((hcd.differentiableOn (by simp) 1 one_pos).differentiableAt
    (isOpen_Ioi.mem_nhds one_pos)).differentiableWithinAt

/-- Exact origin initial velocity `∂_t w_lin(1, 0) = ε (u_1(0) + (μ/2) u_0(0))` at `t = 1`. -/
theorem derivWithin_wLin_zero_one (μ : ℝ) {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₀r : Function.IsRadial u₀) (hu₁r : Function.IsRadial u₁) (ε : ℝ) :
    derivWithin (fun s ↦ wLin μ u₀ u₁ ε s 0) (Set.Ici 1) 1 =
      ε * (radialSlice u₁ 0 + liouvilleA μ * radialSlice u₀ 0) := by
  let U : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  let Ψ : ℝ × ℝ → ℝ := fun p ↦ psiLin μ u₀ u₁ ε p.1 p.2
  have hΨ_cd := psiLin_contDiffOn_Ioi μ hu₀ hu₁ ε
  have hw0_diff : DifferentiableAt ℝ (fun s ↦ wLin μ u₀ u₁ ε s 0) 1 := by
    have hcd : ContDiffOn ℝ ∞ (fun s ↦ wLin μ u₀ u₁ ε s 0) (Set.Ioi 0) :=
      (wLin_contDiffOn_Ioi μ hu₀ hu₁ hu₀r hu₁r ε).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, trivial⟩
    exact (hcd.differentiableOn (by simp) 1 one_pos).differentiableAt (isOpen_Ioi.mem_nhds one_pos)
  have hw0_fun : (fun s ↦ wLin μ u₀ u₁ ε s 0) = fun s ↦ partialSnd Ψ (s, 0) :=
    funext fun s ↦ by rw [wLin_def]; simp [partialSnd_def, Ψ]
  have hpf1_eq : (fun y ↦ partialFst Ψ (1, y)) = fun y ↦ ε * psiOne u₀ u₁ μ y := by
    ext y
    have hψ_s : DifferentiableAt ℝ (fun s ↦ psiLin μ u₀ u₁ ε s y) 1 :=
      hΨ_cd.differentiableAt_fst hU (by simp) (p := (1, y)) ⟨one_pos, trivial⟩
    rw [partialFst_def,
      ← hψ_s.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 1 le_rfl)]
    exact psiLin_ic1 μ hu₀ hu₁ ε y
  have hpsi1_der : deriv (fun y ↦ ε * psiOne u₀ u₁ μ y) 0 =
      ε * (radialSlice u₁ 0 + liouvilleA μ * radialSlice u₀ 0) := by
    let g : ℝ → ℝ := fun y ↦ ε * (radialSlice u₁ y + liouvilleA μ * radialSlice u₀ y)
    have hg : Differentiable ℝ g := differentiable_const _ |>.mul
      ((radialSlice_contDiff hu₁).differentiable (by simp) |>.add
        ((radialSlice_contDiff hu₀).differentiable (by simp) |>.const_mul _))
    have hd : HasDerivAt (fun y ↦ y * g y) (1 * g 0 + 0 * deriv g 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (hg 0).hasDerivAt
    have heq : (fun y ↦ ε * psiOne u₀ u₁ μ y) = fun y ↦ y * g y := funext fun y ↦ by
      rw [psiOne_def]; dsimp only [g]; ring
    rw [heq, hd.deriv]
    dsimp only [g]; ring
  have hd_w0 : derivWithin (fun s ↦ wLin μ u₀ u₁ ε s 0) (Set.Ici 1) 1 =
      deriv (fun s ↦ wLin μ u₀ u₁ ε s 0) 1 :=
    (DifferentiableAt.hasDerivAt hw0_diff).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 1 1 le_rfl)
  rw [hd_w0, hw0_fun, ← partialFst_def (partialSnd Ψ) (1, 0),
    partialFst_partialSnd_eq_partialSnd_partialFst hU (hΨ_cd.of_le (by simp)) ⟨one_pos, trivial⟩,
    partialSnd_def, hpf1_eq, hpsi1_der]

end LinearWProperties

end Papers.arxiv_2608_29258

end
