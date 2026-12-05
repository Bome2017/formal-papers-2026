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

import PaperLib.Analysis.Calculus.PlanarPartial
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2608_29258.KernelEstimates
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Liouville Transformation and Hypergeometric Riemann Kernel (`arXiv:2608.29258`, §§2.1–2.2)

Formalizes the radial Liouville transformation reducing the 3D semilinear Euler–Poisson–Darboux
Cauchy problem to a 1D wave equation with scale-invariant mass term, together with the Gauss
hypergeometric differential equation and Riemann kernel partial differential equations.

## Main declarations

* **Gauss hypergeometric & Riemann kernel (§2.2)**:
  `hypergeometric_ode_and_zero`, `epdAuxF_ode`, `mem_epdKernelDomain_of_cone`,
  `epdKernel_contDiffOn`, `epdKernel_pde_t_of_sq_lt`, `epdKernel_pde_s_of_sq_lt`,
  `epdKernel_pde_t`, `epdKernel_pde_s`, `epdKernel_characteristic`,
  `epdRiemannKernel_contDiffOn`, `epdRiemannKernel_pde_s`, `epdRiemannKernel_characteristic`,
  `epdRiemannKernel_characteristic_deriv`.
* **Liouville transformation & forward 1D reduction (§2.1)**:
  `IsLiouvilleWSol`, `IsLiouvillePsiSol`, `liouvilleW`, `liouvillePsi`,
  `liouville_forward_core`, `liouville_forward_psi`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 2.1 (`\label{liou}`, `\eqref{eq:w-equation}`, `\eqref{eq:psi}`,
    `\eqref{eq:psi-equation}`, `\eqref{eq:Gw}`): `IsLiouvilleWSol`, `IsLiouvillePsiSol`,
    `liouvilleW`, `liouvillePsi`, `liouville_forward_core`, `liouville_forward_psi`.
  - Section 2.2 (`\label{lem:hypergeometric}`, `\eqref{eq:hyp-ode}`, `\eqref{eq:kernel-t}`,
    `\eqref{eq:kernel-s}`,
    `\eqref{eq:kernel-characteristic}`, `\eqref{eq:F-hyper}`):
    `hypergeometric_ode_and_zero`, `epdAuxF_ode`, `epdKernel_contDiffOn`, `epdKernel_pde_t`,
    `epdKernel_pde_s`, `epdKernel_characteristic`.
  - Section 2.3 kernel identities (`\eqref{QQ-1}`, `\eqref{QQ-2}`, `\eqref{QQ-4}`):
    `epdRiemannKernel_characteristic`, `epdRiemannKernel_characteristic_deriv`,
    `epdRiemannKernel_pde_s`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2608_29258

/-! ### 1. Gauss Hypergeometric Equation and Riemann Kernel PDEs (§2.2) -/

section HypergeometricKernel

/-- Gauss's hypergeometric differential equation on `(-1, 1)` and unit normalization at `z = 0`
for real parameters `α, γ, δ` with `δ ∉ {0, -1, -2, ...}`. -/
theorem hypergeometric_ode_and_zero (α γ δ : ℝ) (hδ : ∀ n : ℕ, δ ≠ -(n : ℝ)) :
    (∀ z : ℝ, |z| < 1 →
      z * (1 - z) * deriv (deriv (₂F₁ α γ δ)) z +
        (δ - (α + γ + 1) * z) * deriv (₂F₁ α γ δ) z -
        α * γ * ₂F₁ α γ δ z = 0) ∧
      ₂F₁ α γ δ (0 : ℝ) = 1 := by
  have hc : ∀ n : ℕ, δ + (n : ℝ) ≠ 0 := fun n h ↦ hδ n (by linarith)
  refine ⟨fun z hz ↦ ?_, ordinaryHypergeometric_zero α γ δ⟩
  exact ordinaryHypergeometric_ode α γ hc (by rwa [Real.norm_eq_abs])

private lemma hasDerivAt_comp_one_sub_inv_of_contDiffOn {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Metric.ball (0 : ℝ) 1)) {q : ℝ} (hq : 1 / 2 < q) :
    HasDerivAt (fun x : ℝ ↦ G (1 - x⁻¹)) ((q ^ 2)⁻¹ * deriv G (1 - q⁻¹)) q := by
  have hq0 : 0 < q := by linarith
  have hinv_lt : q⁻¹ < 2 := (inv_lt_comm₀ hq0 two_pos).mpr (by linarith)
  have hball : 1 - q⁻¹ ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith [inv_pos.mpr hq0]⟩
  have hdG : HasDerivAt G (deriv G (1 - q⁻¹)) (1 - q⁻¹) :=
    ((hG.differentiableOn (by simp) _ hball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hball)).hasDerivAt
  have harg : HasDerivAt (fun x : ℝ ↦ 1 - x⁻¹) ((q ^ 2)⁻¹) q :=
    ((hasDerivAt_inv hq0.ne').const_sub (1 : ℝ)).congr_deriv (by ring)
  simpa [Function.comp_def, mul_comm] using hdG.comp q harg

/-- Second-order ordinary differential equation satisfied by `epdAuxF lam` on `(1/2, ∞)`. -/
theorem epdAuxF_ode (lam : ℝ) {Q : ℝ} (hQ : 1 / 2 < Q) :
    Q * (Q - 1) * deriv (deriv (epdAuxF lam)) Q + (2 * Q - 1) * deriv (epdAuxF lam) Q =
      lam * (lam + 1) * epdAuxF lam Q := by
  let H : ℝ → ℝ := ₂F₁ (-lam) (-lam) (1 : ℝ)
  have hH : ContDiffOn ℝ ∞ H (Metric.ball (0 : ℝ) 1) :=
    Hypergeometric.contDiffOn_ordinaryHypergeometric (-lam) (-lam) (1 : ℝ)
  have hH1 : ContDiffOn ℝ ∞ (deriv H) (Metric.ball (0 : ℝ) 1) :=
    hH.deriv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)
  let F₁ : ℝ → ℝ := fun q ↦ lam * q ^ (lam - 1) * H (1 - q⁻¹) + q ^ (lam - 2) * deriv H (1 - q⁻¹)
  let F₂ : ℝ → ℝ := fun q ↦
    lam * (lam - 1) * q ^ (lam - 2) * H (1 - q⁻¹) +
      (2 * lam - 2) * q ^ (lam - 3) * deriv H (1 - q⁻¹) +
      q ^ (lam - 4) * deriv (deriv H) (1 - q⁻¹)
  have hd1 : ∀ q : ℝ, 1 / 2 < q → HasDerivAt (epdAuxF lam) (F₁ q) q := fun q hq ↦ by
    have hq0 : 0 < q := by linarith
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ lam) (lam * q ^ (lam - 1)) q := by
      simpa [one_mul, mul_comm] using (hasDerivAt_id' q).rpow_const (Or.inl hq0.ne')
    have hev : (fun x ↦ x ^ lam * H (1 - x⁻¹)) =ᶠ[𝓝 q] epdAuxF lam :=
      Eventually.of_forall fun x ↦ (epdAuxF_def lam x).symm
    have hmul :=
      (hp.fun_mul (hasDerivAt_comp_one_sub_inv_of_contDiffOn hH hq)).congr_of_eventuallyEq hev.symm
    refine hmul.congr_deriv ?_
    have hpow : q ^ lam * (q ^ 2)⁻¹ = q ^ (lam - 2) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]; ring_nf
    dsimp only [F₁]; linear_combination deriv H (1 - q⁻¹) * hpow
  have hd2 : HasDerivAt F₁ (F₂ Q) Q := by
    have hQ0 : 0 < Q := by linarith
    have hp1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ (lam - 1))
        (lam * (lam - 1) * Q ^ (lam - 2)) Q :=
      (((hasDerivAt_id' Q).rpow_const (Or.inl hQ0.ne') (p := lam - 1)).const_mul lam).congr_deriv
        (by rw [show lam - 1 - 1 = lam - 2 by ring]; ring)
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ (lam - 2)) ((lam - 2) * Q ^ (lam - 3)) Q :=
      ((hasDerivAt_id' Q).rpow_const (Or.inl hQ0.ne') (p := lam - 2)).congr_deriv
        (by rw [show lam - 2 - 1 = lam - 3 by ring]; ring)
    refine ((hp1.fun_mul (hasDerivAt_comp_one_sub_inv_of_contDiffOn hH hQ)).fun_add
      (hp2.fun_mul (hasDerivAt_comp_one_sub_inv_of_contDiffOn hH1 hQ))).congr_deriv ?_
    have hpow3 : Q ^ (lam - 1) * (Q ^ 2)⁻¹ = Q ^ (lam - 3) := by
      rw [← Real.rpow_natCast Q 2, ← Real.rpow_neg hQ0.le, ← Real.rpow_add hQ0]; ring_nf
    have hpow4 : Q ^ (lam - 2) * (Q ^ 2)⁻¹ = Q ^ (lam - 4) := by
      rw [← Real.rpow_natCast Q 2, ← Real.rpow_neg hQ0.le, ← Real.rpow_add hQ0]; ring_nf
    dsimp only [F₂]
    linear_combination lam * deriv H (1 - Q⁻¹) * hpow3 + deriv (deriv H) (1 - Q⁻¹) * hpow4
  have hd_ev : deriv (epdAuxF lam) =ᶠ[𝓝 Q] F₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds hQ] with q hq using (hd1 q hq).deriv
  have hQ0 : 0 < Q := by linarith
  have hinv : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hQ0.ne'
  have hinv2 : Q ^ 2 * Q⁻¹ ^ 2 = 1 := by rw [← mul_pow, hinv, one_pow]
  have hinv3 : Q ^ 2 * Q⁻¹ ^ 3 = Q⁻¹ := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, ← mul_assoc, hinv2, one_mul]
  have hinv4 : Q ^ 2 * Q⁻¹ ^ 4 = Q⁻¹ ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, ← mul_assoc, hinv2, one_mul]
  have hinv3' : Q * Q⁻¹ ^ 3 = Q⁻¹ ^ 2 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, ← mul_assoc, hinv, one_mul]
  have hinv2' : Q * Q⁻¹ ^ 2 = Q⁻¹ := by
    rw [sq, ← mul_assoc, hinv, one_mul]
  have hrpow : ∀ k : ℕ, Q ^ (lam - (k : ℝ)) = Q ^ lam * (Q⁻¹) ^ k := fun k ↦ by
    rw [sub_eq_add_neg, Real.rpow_add hQ0, Real.rpow_neg hQ0.le, Real.rpow_natCast, inv_pow]
  have hz : |1 - Q⁻¹| < 1 := by
    have hinv_lt : Q⁻¹ < 2 := (inv_lt_comm₀ hQ0 two_pos).mpr (by linarith)
    exact abs_lt.mpr ⟨by linarith, by linarith [inv_pos.mpr hQ0]⟩
  have hode :=
    (hypergeometric_ode_and_zero (-lam) (-lam) 1 (fun n h ↦ by linarith)).1 (1 - Q⁻¹) hz
  have hr1 : Q ^ (lam - 1) = Q ^ lam * Q⁻¹ := by simpa using hrpow 1
  have hr2 : Q ^ (lam - 2) = Q ^ lam * (Q⁻¹) ^ 2 := by simpa using hrpow 2
  have hr3 : Q ^ (lam - 3) = Q ^ lam * (Q⁻¹) ^ 3 := by simpa using hrpow 3
  have hr4 : Q ^ (lam - 4) = Q ^ lam * (Q⁻¹) ^ 4 := by simpa using hrpow 4
  rw [(hd1 Q hQ).deriv, hd_ev.deriv_eq, hd2.deriv, epdAuxF_def]
  dsimp only [F₁, F₂, H] at hode ⊢
  rw [hr1, hr2, hr3, hr4]
  calc Q * (Q - 1) *
        (lam * (lam - 1) * (Q ^ lam * Q⁻¹ ^ 2) * ₂F₁ (-lam) (-lam) 1 (1 - Q⁻¹) +
          (2 * lam - 2) * (Q ^ lam * Q⁻¹ ^ 3) * deriv (₂F₁ (-lam) (-lam) 1) (1 - Q⁻¹) +
          (Q ^ lam * Q⁻¹ ^ 4) * deriv (deriv (₂F₁ (-lam) (-lam) 1)) (1 - Q⁻¹)) +
        (2 * Q - 1) *
          (lam * (Q ^ lam * Q⁻¹) * ₂F₁ (-lam) (-lam) 1 (1 - Q⁻¹) +
            (Q ^ lam * Q⁻¹ ^ 2) * deriv (₂F₁ (-lam) (-lam) 1) (1 - Q⁻¹))
      = Q ^ lam * (lam * (lam - 1) * (Q ^ 2 * Q⁻¹ ^ 2 - Q * Q⁻¹ ^ 2) *
          ₂F₁ (-lam) (-lam) 1 (1 - Q⁻¹) +
        (2 * lam - 2) * (Q ^ 2 * Q⁻¹ ^ 3 - Q * Q⁻¹ ^ 3) *
          deriv (₂F₁ (-lam) (-lam) 1) (1 - Q⁻¹) +
        (Q ^ 2 * Q⁻¹ ^ 4 - Q * Q⁻¹ ^ 4) *
          deriv (deriv (₂F₁ (-lam) (-lam) 1)) (1 - Q⁻¹) +
        lam * (2 * (Q * Q⁻¹) - Q⁻¹) * ₂F₁ (-lam) (-lam) 1 (1 - Q⁻¹) +
        (2 * (Q * Q⁻¹ ^ 2) - Q⁻¹ ^ 2) * deriv (₂F₁ (-lam) (-lam) 1) (1 - Q⁻¹)) := by ring
    _ = Q ^ lam * (lam * (lam - 1) * (1 - Q⁻¹) * ₂F₁ (-lam) (-lam) 1 (1 - Q⁻¹) +
        (2 * lam - 2) * (Q⁻¹ - Q⁻¹ ^ 2) * deriv (₂F₁ (-lam) (-lam) 1) (1 - Q⁻¹) +
        (Q⁻¹ ^ 2 - Q⁻¹ ^ 3) * deriv (deriv (₂F₁ (-lam) (-lam) 1)) (1 - Q⁻¹) +
        lam * (2 - Q⁻¹) * ₂F₁ (-lam) (-lam) 1 (1 - Q⁻¹) +
        (2 * Q⁻¹ - Q⁻¹ ^ 2) * deriv (₂F₁ (-lam) (-lam) 1) (1 - Q⁻¹)) := by
        have hinv4' : Q * Q⁻¹ ^ 4 = Q⁻¹ ^ 3 := by
          rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, ← mul_assoc, hinv, one_mul]
        rw [hinv, hinv2, hinv2', hinv3, hinv3', hinv4, hinv4', show (2 : ℝ) * 1 = 2 by norm_num]
    _ = lam * (lam + 1) * (Q ^ lam * ₂F₁ (-lam) (-lam) 1 (1 - Q⁻¹)) := by
        linear_combination Q ^ lam * Q⁻¹ * hode

/-- Every point in the closed backward cone `0 < s ≤ t`, `|σ| ≤ t - s` satisfies the strict
domain inequality `σ² < t² + s²` together with `0 < t` and `0 < s`. -/
theorem mem_epdKernelDomain_of_cone {t s σ : ℝ} (hs : 0 < s) (hst : s ≤ t) (hσ : |σ| ≤ t - s) :
    0 < t ∧ 0 < s ∧ σ ^ 2 < t ^ 2 + s ^ 2 := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hsq : σ ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) hσ 2
  exact ⟨ht, hs, by nlinarith⟩

/-- Joint `C^∞` smoothness of `epdKernel lam` on `{ (t, s, σ) | 0 < t ∧ 0 < s ∧ σ² < t² + s² }`.
-/
theorem epdKernel_contDiffOn (lam : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ epdKernel lam q.1 q.2.1 q.2.2)
      { q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } := by
  let Ω : Set (ℝ × ℝ × ℝ) :=
    { q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
  have hfst : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.1) Ω := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) Ω :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hthd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) Ω :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hD_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ epdD q.1 q.2.1 q.2.2) Ω :=
    (((hfst.add hsnd).pow 2).sub (hthd.pow 2)).congr fun q _ ↦ epdD_def q.1 q.2.1 q.2.2
  have hQ_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ epdQ q.1 q.2.1 q.2.2) Ω :=
    (hD_cd.div (((contDiffOn_const (c := (4 : ℝ))).mul hfst).mul hsnd)
      fun q hq ↦ by have := hq.1; have := hq.2.1; positivity).congr
      fun q _ ↦ epdQ_def q.1 q.2.1 q.2.2
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ ↦ epdQ q.1 q.2.1 q.2.2) Ω (Set.Ioi (1 / 2 : ℝ)) := by
    intro q hq
    dsimp only
    rw [Set.mem_Ioi, epdQ_def, lt_div_iff₀ (by have := hq.1; have := hq.2.1; positivity)]
    linarith [epdD_gt_two_mul hq.2.2]
  refine ((contDiffOn_const (c := (4 : ℝ) ^ lam)).mul
    ((epdAuxF_contDiffOn lam).comp hQ_cd hmaps)).congr fun q hq ↦ ?_
  exact epdKernel_eq_four_rpow_mul_epdAuxF lam hq.1 hq.2.1
    (lt_trans (by have := hq.1; have := hq.2.1; positivity) (epdD_gt_two_mul hq.2.2))

private lemma deriv_deriv_epdAuxF_comp (lam : ℝ) {U : Set ℝ} (hU : IsOpen U) {x₀ : ℝ}
    (hx₀ : x₀ ∈ U) {k g g₁ : ℝ → ℝ} {g₂ : ℝ}
    (hk : ∀ x ∈ U, k x = (4 : ℝ) ^ lam * epdAuxF lam (g x))
    (hg_gt : ∀ x ∈ U, 1 / 2 < g x)
    (hg₁ : ∀ x ∈ U, HasDerivAt g (g₁ x) x)
    (hg₂ : HasDerivAt g₁ g₂ x₀) :
    deriv (deriv k) x₀ =
      (4 : ℝ) ^ lam *
        (deriv (deriv (epdAuxF lam)) (g x₀) * (g₁ x₀) ^ 2 +
          deriv (epdAuxF lam) (g x₀) * g₂) := by
  have hF_cd := epdAuxF_contDiffOn lam
  have hF1_cd := hF_cd.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)
  have hd_U : ∀ x ∈ U,
      HasDerivAt (fun z ↦ (4 : ℝ) ^ lam * epdAuxF lam (g z))
        ((4 : ℝ) ^ lam * (deriv (epdAuxF lam) (g x) * g₁ x)) x := fun x hx ↦ by
    have hdF : HasDerivAt (epdAuxF lam) (deriv (epdAuxF lam) (g x)) (g x) :=
      ((hF_cd.differentiableOn (by simp) (g x) (hg_gt x hx)).differentiableAt
        (isOpen_Ioi.mem_nhds (hg_gt x hx))).hasDerivAt
    simpa [Function.comp_def, mul_assoc] using (hdF.comp x (hg₁ x hx)).const_mul ((4 : ℝ) ^ lam)
  have hk_ev : k =ᶠ[𝓝 x₀] fun z ↦ (4 : ℝ) ^ lam * epdAuxF lam (g z) := by
    filter_upwards [hU.mem_nhds hx₀] with x hx using hk x hx
  have hdk_ev : deriv k =ᶠ[𝓝 x₀] fun x ↦ (4 : ℝ) ^ lam * (deriv (epdAuxF lam) (g x) * g₁ x) := by
    filter_upwards [hU.mem_nhds hx₀] with x hx
    have hloc : k =ᶠ[𝓝 x] fun z ↦ (4 : ℝ) ^ lam * epdAuxF lam (g z) := by
      filter_upwards [hU.mem_nhds hx] with z hz using hk z hz
    rw [hloc.deriv_eq, (hd_U x hx).deriv]
  have hdF' : HasDerivAt (deriv (epdAuxF lam)) (deriv (deriv (epdAuxF lam)) (g x₀)) (g x₀) :=
    ((hF1_cd.differentiableOn (by simp) (g x₀) (hg_gt x₀ hx₀)).differentiableAt
      (isOpen_Ioi.mem_nhds (hg_gt x₀ hx₀))).hasDerivAt
  have hd2 := ((hdF'.comp x₀ (hg₁ x₀ hx₀)).fun_mul hg₂).const_mul ((4 : ℝ) ^ lam)
  dsimp only [Function.comp_def] at hd2
  rw [hdk_ev.deriv_eq, hd2.deriv]; ring

/-- Forward-variable Euler–Poisson–Darboux kernel equation for `epdKernel lam` on the natural
domain `0 < t`, `0 < s`, `σ² < t² + s²`. -/
theorem epdKernel_pde_t_of_sq_lt (lam : ℝ) {t s σ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hσ : σ ^ 2 < t ^ 2 + s ^ 2) :
    deriv (deriv (fun τ ↦ epdKernel lam τ s σ)) t -
      deriv (deriv (fun y ↦ epdKernel lam t s y)) σ -
      lam * (lam + 1) / t ^ 2 * epdKernel lam t s σ = 0 := by
  let Ut : Set ℝ := { τ : ℝ | 0 < τ ∧ σ ^ 2 < τ ^ 2 + s ^ 2 }
  have hUt : IsOpen Ut := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const ((continuous_pow 2).add continuous_const))
  let qt₁ : ℝ → ℝ := fun τ ↦ (1 - (s ^ 2 - σ ^ 2) * (τ ^ 2)⁻¹) / (4 * s)
  have hqt_eq : ∀ τ : ℝ, τ ≠ 0 →
      epdQ τ s σ = (τ + 2 * s + (s ^ 2 - σ ^ 2) * τ⁻¹) / (4 * s) := fun τ hτ ↦ by
    rw [epdQ_def, epdD_def]; field_simp [hτ, hs.ne']; ring
  have hqt₁ : ∀ τ ∈ Ut, HasDerivAt (fun x ↦ epdQ x s σ) (qt₁ τ) τ := fun τ hτ ↦ by
    have hτ0 : 0 < τ := hτ.1
    have hev : (fun x ↦ epdQ x s σ) =ᶠ[𝓝 τ]
        fun x ↦ (x + 2 * s + (s ^ 2 - σ ^ 2) * x⁻¹) / (4 * s) := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hτ0] with x hx using hqt_eq x hx.ne'
    have hd_num : HasDerivAt (fun x : ℝ ↦ x + 2 * s + (s ^ 2 - σ ^ 2) * x⁻¹)
        (1 - (s ^ 2 - σ ^ 2) * (τ ^ 2)⁻¹) τ := by
      have h1 := ((hasDerivAt_id τ).add_const (2 * s)).add
        ((hasDerivAt_inv hτ0.ne').const_mul (s ^ 2 - σ ^ 2))
      exact h1.congr_deriv (by ring)
    exact (hd_num.div_const (4 * s)).congr_of_eventuallyEq hev
  have hqt₂ : HasDerivAt qt₁ ((s ^ 2 - σ ^ 2) / (2 * s * t ^ 3)) t := by
    have hd_sq : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t := by
      simpa using (hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 ht.ne')
    have hd := (((hd_sq.const_mul (s ^ 2 - σ ^ 2)).const_sub (1 : ℝ))).div_const (4 * s)
    refine hd.congr_deriv ?_
    field_simp [ht.ne', hs.ne']; ring
  have hkt := deriv_deriv_epdAuxF_comp lam hUt ⟨ht, hσ⟩ (k := fun τ ↦ epdKernel lam τ s σ)
    (fun τ hτ ↦ epdKernel_eq_four_rpow_mul_epdAuxF lam hτ.1 hs
      (lt_trans (by have := hτ.1; positivity) (epdD_gt_two_mul hτ.2)))
    (fun τ hτ ↦ by
      rw [epdQ_def, lt_div_iff₀ (by have := hτ.1; positivity)]
      linarith [epdD_gt_two_mul hτ.2])
    hqt₁ hqt₂
  let Uy : Set ℝ := { y : ℝ | y ^ 2 < t ^ 2 + s ^ 2 }
  have hUy : IsOpen Uy := isOpen_lt (continuous_pow 2) continuous_const
  let qy₁ : ℝ → ℝ := fun y ↦ -y / (2 * t * s)
  have hqy₁ : ∀ y ∈ Uy, HasDerivAt (fun z ↦ epdQ t s z) (qy₁ y) y := fun y _ ↦ by
    have hfun : (fun z ↦ epdQ t s z) = fun z ↦ ((t + s) ^ 2 - z ^ 2) / (4 * t * s) :=
      funext fun z ↦ by rw [epdQ_def, epdD_def]
    rw [hfun]
    refine (((hasDerivAt_const y _).sub (by simpa using hasDerivAt_pow 2 y)).div_const
      (4 * t * s)).congr_deriv ?_
    dsimp only [qy₁]; field_simp [ht.ne', hs.ne']; ring
  have hqy₂ : HasDerivAt qy₁ (-1 / (2 * t * s)) σ := by
    simpa [qy₁, neg_div] using ((hasDerivAt_id σ).neg).div_const (2 * t * s)
  have hky := deriv_deriv_epdAuxF_comp lam hUy hσ (k := fun y ↦ epdKernel lam t s y)
    (fun y hy ↦ epdKernel_eq_four_rpow_mul_epdAuxF lam ht hs
      (lt_trans (by positivity) (epdD_gt_two_mul hy)))
    (fun y hy ↦ by rw [epdQ_def, lt_div_iff₀ (by positivity)]; linarith [epdD_gt_two_mul hy])
    hqy₁ hqy₂
  have hQ_gt : 1 / 2 < epdQ t s σ := by
    rw [epdQ_def, lt_div_iff₀ (by positivity)]; linarith [epdD_gt_two_mul hσ]
  have hQ_sq : (qt₁ t) ^ 2 - (qy₁ σ) ^ 2 = epdQ t s σ * (epdQ t s σ - 1) / t ^ 2 := by
    dsimp only [qt₁, qy₁]; rw [epdQ_def, epdD_def]; field_simp [ht.ne', hs.ne']; ring
  have hQ_d2 : (s ^ 2 - σ ^ 2) / (2 * s * t ^ 3) - (-1 / (2 * t * s)) =
      (2 * epdQ t s σ - 1) / t ^ 2 := by
    rw [epdQ_def, epdD_def]; field_simp [ht.ne', hs.ne']; ring
  have hD_pos : 0 < epdD t s σ := lt_trans (by positivity) (epdD_gt_two_mul hσ)
  rw [hkt, hky, epdKernel_eq_four_rpow_mul_epdAuxF lam ht hs hD_pos]
  have hode := epdAuxF_ode lam hQ_gt
  calc (4 : ℝ) ^ lam * (deriv (deriv (epdAuxF lam)) (epdQ t s σ) * qt₁ t ^ 2 +
          deriv (epdAuxF lam) (epdQ t s σ) * ((s ^ 2 - σ ^ 2) / (2 * s * t ^ 3))) -
        (4 : ℝ) ^ lam * (deriv (deriv (epdAuxF lam)) (epdQ t s σ) * qy₁ σ ^ 2 +
          deriv (epdAuxF lam) (epdQ t s σ) * (-1 / (2 * t * s))) -
        lam * (lam + 1) / t ^ 2 * ((4 : ℝ) ^ lam * epdAuxF lam (epdQ t s σ))
      = (4 : ℝ) ^ lam * (deriv (deriv (epdAuxF lam)) (epdQ t s σ) * (qt₁ t ^ 2 - qy₁ σ ^ 2) +
          deriv (epdAuxF lam) (epdQ t s σ) *
            ((s ^ 2 - σ ^ 2) / (2 * s * t ^ 3) - (-1 / (2 * t * s))) -
          lam * (lam + 1) / t ^ 2 * epdAuxF lam (epdQ t s σ)) := by ring
    _ = (4 : ℝ) ^ lam / t ^ 2 *
          (epdQ t s σ * (epdQ t s σ - 1) * deriv (deriv (epdAuxF lam)) (epdQ t s σ) +
            (2 * epdQ t s σ - 1) * deriv (epdAuxF lam) (epdQ t s σ) -
            lam * (lam + 1) * epdAuxF lam (epdQ t s σ)) := by rw [hQ_sq, hQ_d2]; ring
    _ = 0 := by rw [hode, sub_self, mul_zero]

/-- Backward-variable Euler–Poisson–Darboux kernel equation for `epdKernel lam` on the natural
domain `0 < t`, `0 < s`, `σ² < t² + s²`. -/
theorem epdKernel_pde_s_of_sq_lt (lam : ℝ) {t s σ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hσ : σ ^ 2 < t ^ 2 + s ^ 2) :
    deriv (deriv (fun τ ↦ epdKernel lam t τ σ)) s -
      deriv (deriv (fun y ↦ epdKernel lam t s y)) σ -
      lam * (lam + 1) / s ^ 2 * epdKernel lam t s σ = 0 := by
  have hc1 : (fun τ ↦ epdKernel lam t τ σ) = fun τ ↦ epdKernel lam τ t σ :=
    funext fun τ ↦ epdKernel_comm lam τ t σ
  have hc2 : (fun y ↦ epdKernel lam t s y) = fun y ↦ epdKernel lam s t y :=
    funext fun y ↦ epdKernel_comm lam s t y
  rw [hc1, hc2, epdKernel_comm lam s t σ]
  exact epdKernel_pde_t_of_sq_lt lam hs ht (by linarith)

/-- Forward-variable Euler–Poisson–Darboux kernel equation on the open light cone `1 ≤ s < t`,
`|σ| < t - s`. -/
theorem epdKernel_pde_t (lam : ℝ) {t s σ : ℝ} (hs1 : 1 ≤ s) (hst : s < t) (hσ : |σ| < t - s) :
    deriv (deriv (fun τ ↦ epdKernel lam τ s σ)) t -
      deriv (deriv (fun y ↦ epdKernel lam t s y)) σ -
      lam * (lam + 1) / t ^ 2 * epdKernel lam t s σ = 0 := by
  obtain ⟨ht, hs, hsq⟩ := mem_epdKernelDomain_of_cone (by linarith) hst.le hσ.le
  exact epdKernel_pde_t_of_sq_lt lam ht hs hsq

/-- Backward-variable Euler–Poisson–Darboux kernel equation on the open light cone `1 ≤ s < t`,
`|σ| < t - s`. -/
theorem epdKernel_pde_s (lam : ℝ) {t s σ : ℝ} (hs1 : 1 ≤ s) (hst : s < t) (hσ : |σ| < t - s) :
    deriv (deriv (fun τ ↦ epdKernel lam t τ σ)) s -
      deriv (deriv (fun y ↦ epdKernel lam t s y)) σ -
      lam * (lam + 1) / s ^ 2 * epdKernel lam t s σ = 0 := by
  obtain ⟨ht, hs, hsq⟩ := mem_epdKernelDomain_of_cone (by linarith) hst.le hσ.le
  exact epdKernel_pde_s_of_sq_lt lam ht hs hsq

private lemma epdKernel_char_of_pos (lam : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    epdKernel lam t s (t - s) = (4 : ℝ) ^ lam := by
  have hts : 0 < t * s := mul_pos ht hs
  have hD : epdD t s (t - s) = 4 * (t * s) := by rw [epdD_def]; ring
  have hZ : epdZ t s (t - s) = 0 := by rw [epdZ_def, sub_self, zero_div]
  rw [epdKernel_def, hD, hZ, ordinaryHypergeometric_zero, mul_one,
    Real.mul_rpow (by positivity) hts.le, Real.rpow_neg hts.le]
  have hpow : (t * s) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hts _).ne'
  field_simp [hpow]

/-- Characteristic boundary values `E_λ(t, s, ±(t - s)) = 4^λ` and
`2 c_λ E_λ(t, s, ±(t - s)) = 1` for `0 < s ≤ t`. -/
theorem epdKernel_characteristic (lam : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    epdKernel lam t s (t - s) = (4 : ℝ) ^ lam ∧
      epdKernel lam t s (-(t - s)) = (4 : ℝ) ^ lam ∧
      2 * epdConst lam * epdKernel lam t s (t - s) = 1 ∧
      2 * epdConst lam * epdKernel lam t s (-(t - s)) = 1 := by
  have h1 := epdKernel_char_of_pos lam (lt_of_lt_of_le hs hst) hs
  have h2 : epdKernel lam t s (-(t - s)) = (4 : ℝ) ^ lam := by rw [epdKernel_neg, h1]
  exact ⟨h1, h2, by rw [h1, two_mul_epdConst_mul_four_rpow],
    by rw [h2, two_mul_epdConst_mul_four_rpow]⟩

/-- Joint `C^∞` smoothness of `(s, ρ) ↦ epdRiemannKernel lam t r s ρ` on
`{ (s, ρ) | 0 < s ∧ (r - ρ)² < t² + s² }` when `0 < t`. -/
theorem epdRiemannKernel_contDiffOn (lam t r : ℝ) (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ epdRiemannKernel lam t r p.1 p.2)
      { p : ℝ × ℝ | 0 < p.1 ∧ (r - p.2) ^ 2 < t ^ 2 + p.1 ^ 2 } := by
  let Ω₂ : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ (r - p.2) ^ 2 < t ^ 2 + p.1 ^ 2 }
  let Φ : ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (t, p.1, r - p.2)
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  have hmaps : MapsTo Φ Ω₂
      { q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 } :=
    fun p hp ↦ ⟨ht, hp.1, hp.2⟩
  exact ((contDiffOn_const (c := 2 * epdConst lam)).mul
    ((epdKernel_contDiffOn lam).comp hΦ.contDiffOn hmaps)).congr
    fun p _ ↦ epdRiemannKernel_def lam t r p.1 p.2

/-- Backward-variable homogeneous Euler–Poisson–Darboux equation satisfied by
`(s, ρ) ↦ epdRiemannKernel lam t r s ρ` on `{ (s, ρ) | 0 < s ∧ (r - ρ)² < t² + s² }`. -/
theorem epdRiemannKernel_pde_s (lam t r : ℝ) {s ρ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hρ : (r - ρ) ^ 2 < t ^ 2 + s ^ 2) :
    deriv (deriv (fun τ ↦ epdRiemannKernel lam t r τ ρ)) s -
      deriv (deriv (fun y ↦ epdRiemannKernel lam t r s y)) ρ -
      lam * (lam + 1) / s ^ 2 * epdRiemannKernel lam t r s ρ = 0 := by
  let U_s : Set ℝ := { τ : ℝ | 0 < τ ∧ (r - ρ) ^ 2 < t ^ 2 + τ ^ 2 }
  have hU_s : IsOpen U_s := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_pow 2)))
  have hK_cd := epdKernel_contDiffOn lam
  have hs_cd : ContDiffOn ℝ ∞ (fun τ ↦ epdKernel lam t τ (r - ρ)) U_s :=
    hK_cd.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun τ hτ ↦ ⟨ht, hτ.1, hτ.2⟩
  have hs_d1 := (hs_cd.differentiableOn (by simp) _ ⟨hs, hρ⟩).differentiableAt
    (hU_s.mem_nhds ⟨hs, hρ⟩)
  have hs_d2 := ((hs_cd.deriv_of_isOpen hU_s (m := ∞) (by simp)).differentiableOn (by simp) _
    ⟨hs, hρ⟩).differentiableAt (hU_s.mem_nhds ⟨hs, hρ⟩)
  have hds_eq : deriv (deriv (fun τ ↦ epdRiemannKernel lam t r τ ρ)) s =
      2 * epdConst lam * deriv (deriv (fun τ ↦ epdKernel lam t τ (r - ρ))) s := by
    have hf : (fun τ ↦ epdRiemannKernel lam t r τ ρ) =
        fun τ ↦ (2 * epdConst lam) * epdKernel lam t τ (r - ρ) :=
      funext fun τ ↦ epdRiemannKernel_def lam t r τ ρ
    have hev : deriv (fun τ ↦ (2 * epdConst lam) * epdKernel lam t τ (r - ρ)) =ᶠ[𝓝 s]
        fun τ ↦ (2 * epdConst lam) * deriv (fun x ↦ epdKernel lam t x (r - ρ)) τ := by
      filter_upwards [hU_s.mem_nhds ⟨hs, hρ⟩] with τ hτ
      exact (((hs_cd.differentiableOn (by simp) _ hτ).differentiableAt
        (hU_s.mem_nhds hτ)).hasDerivAt.const_mul _).deriv
    rw [hf, hev.deriv_eq, (hs_d2.hasDerivAt.const_mul _).deriv]
  let U_y : Set ℝ := { σ : ℝ | σ ^ 2 < t ^ 2 + s ^ 2 }
  have hU_y : IsOpen U_y := isOpen_lt (continuous_pow 2) continuous_const
  have hy_cd : ContDiffOn ℝ ∞ (fun σ ↦ epdKernel lam t s σ) U_y :=
    hK_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun σ hσ ↦ ⟨ht, hs, hσ⟩
  have hy_cd1 := hy_cd.deriv_of_isOpen hU_y (m := ∞) (by simp)
  let V_y : Set ℝ := { y : ℝ | (r - y) ^ 2 < t ^ 2 + s ^ 2 }
  have hV_y : IsOpen V_y := isOpen_lt ((continuous_const.sub continuous_id).pow 2) continuous_const
  have hd_rho1 : deriv (fun y ↦ (2 * epdConst lam) * epdKernel lam t s (r - y)) =ᶠ[𝓝 ρ]
      fun y ↦ -(2 * epdConst lam) * deriv (fun σ ↦ epdKernel lam t s σ) (r - y) := by
    filter_upwards [hV_y.mem_nhds hρ] with y hy
    have hd1 := ((hy_cd.differentiableOn (by simp) (r - y) hy).differentiableAt
      (hU_y.mem_nhds hy)).hasDerivAt
    have hc := (hd1.comp y ((hasDerivAt_const y r).sub (hasDerivAt_id y))).const_mul
      (2 * epdConst lam)
    dsimp only [Function.comp_def] at hc
    rw [hc.deriv]; ring
  have hd_rho2 : deriv (deriv (fun y ↦ epdRiemannKernel lam t r s y)) ρ =
      2 * epdConst lam * deriv (deriv (fun σ ↦ epdKernel lam t s σ)) (r - ρ) := by
    have hf : (fun y ↦ epdRiemannKernel lam t r s y) =
        fun y ↦ (2 * epdConst lam) * epdKernel lam t s (r - y) :=
      funext fun y ↦ epdRiemannKernel_def lam t r s y
    have hd2 := ((hy_cd1.differentiableOn (by simp) (r - ρ) hρ).differentiableAt
      (hU_y.mem_nhds hρ)).hasDerivAt
    have hc := (hd2.comp ρ ((hasDerivAt_const ρ r).sub (hasDerivAt_id ρ))).const_mul
      (-(2 * epdConst lam))
    dsimp only [Function.comp_def] at hc
    rw [hf, hd_rho1.deriv_eq, hc.deriv]; ring
  rw [hds_eq, hd_rho2, epdRiemannKernel_def]
  linear_combination 2 * epdConst lam * epdKernel_pde_s_of_sq_lt lam ht hs hρ

/-- Unit normalization of `epdRiemannKernel` along both backward characteristics
`ρ = r ± (t - s)` for `0 < t` and `0 < s`. -/
theorem epdRiemannKernel_characteristic (lam t r s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    epdRiemannKernel lam t r s (r + (t - s)) = 1 ∧
      epdRiemannKernel lam t r s (r - (t - s)) = 1 := by
  have h1 := epdKernel_char_of_pos lam ht hs
  refine ⟨?_, ?_⟩
  · rw [epdRiemannKernel_def, show r - (r + (t - s)) = -(t - s) by ring, epdKernel_neg, h1,
      two_mul_epdConst_mul_four_rpow]
  · rw [epdRiemannKernel_def, show r - (r - (t - s)) = t - s by ring, h1,
      two_mul_epdConst_mul_four_rpow]

/-- Tangential directional derivative identities `(∂_s ∓ ∂_ρ) R_λ = 0` along the backward
characteristics `ρ = r ± (t - s)` for `0 < t` and `0 < s`. -/
theorem epdRiemannKernel_characteristic_deriv (lam t r s : ℝ) (ht : 0 < t) (hs : 0 < s) :
    deriv (fun τ ↦ epdRiemannKernel lam t r τ (r + (t - s))) s -
        deriv (fun ρ ↦ epdRiemannKernel lam t r s ρ) (r + (t - s)) = 0 ∧
      deriv (fun τ ↦ epdRiemannKernel lam t r τ (r - (t - s))) s +
        deriv (fun ρ ↦ epdRiemannKernel lam t r s ρ) (r - (t - s)) = 0 := by
  let Ω₂ : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.1 ∧ (r - p.2) ^ 2 < t ^ 2 + p.1 ^ 2 }
  have hΩ₂ : IsOpen Ω₂ := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((continuous_const.sub continuous_snd).pow 2)
      (continuous_const.add (continuous_fst.pow 2)))
  let F : ℝ × ℝ → ℝ := fun p ↦ epdRiemannKernel lam t r p.1 p.2
  have hF : ContDiffOn ℝ 1 F Ω₂ := (epdRiemannKernel_contDiffOn lam t r ht).of_le (by simp)
  refine ⟨?_, ?_⟩
  · have hp : (s, r + (t - s)) ∈ Ω₂ := ⟨hs, by nlinarith⟩
    have hy : HasDerivAt (fun τ ↦ r + (t - τ)) (-1) s :=
      (((hasDerivAt_id s).const_sub t).const_add r).congr_deriv (by ring)
    have hgr := hasDerivAt_comp_graph_real hΩ₂ hF hp hy
    have hev : (fun τ ↦ F (τ, r + (t - τ))) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hs] with τ hτ
      exact (epdRiemannKernel_characteristic lam t r τ ht hτ).1
    have h0 := hgr.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
    rw [partialFst_def, partialSnd_def] at h0
    dsimp only [F] at h0; linarith
  · have hp : (s, r - (t - s)) ∈ Ω₂ := ⟨hs, by nlinarith⟩
    have hy : HasDerivAt (fun τ ↦ r - (t - τ)) 1 s :=
      (((hasDerivAt_id s).const_sub t).const_sub r).congr_deriv (by ring)
    have hgr := hasDerivAt_comp_graph_real hΩ₂ hF hp hy
    have hev : (fun τ ↦ F (τ, r - (t - τ))) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hs] with τ hτ
      exact (epdRiemannKernel_characteristic lam t r τ ht hτ).2
    have h0 := hgr.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
    rw [partialFst_def, partialSnd_def] at h0
    dsimp only [F] at h0; linarith

end HypergeometricKernel

/-! ### 2. Radial Liouville Transformation and Cauchy Problem Equivalence (§2.1) -/

section LiouvilleTransform

/-- Classical even radial solution `w(t, r)` of the Liouville-transformed equation on
`[1, ∞) × ℝ`, smooth of class `C²` away from `r = 0`. -/
def IsLiouvilleWSol (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (w : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∧
    ContDiffOn ℝ 2 w (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) ∧
    (∀ t r : ℝ, 1 ≤ t → w (t, -r) = w (t, r)) ∧
    (∀ t r : ℝ, 1 ≤ t → 0 < r →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ w (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ w (t, y))) r -
        2 / r * deriv (fun y ↦ w (t, y)) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * w (t, r) =
        t ^ (-nonlinearBeta μ p) * |w (t, r)| ^ p) ∧
    (∀ r : ℝ, w (1, r) = ε * radialSlice u₀ r) ∧
    (∀ r : ℝ,
      derivWithin (fun s ↦ w (s, r)) (Set.Ici 1) 1 =
        ε * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r))

theorem isLiouvilleWSol_def (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (w : ℝ × ℝ → ℝ) :
    IsLiouvilleWSol u₀ u₁ μ p ε w =
      (ContinuousOn w (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∧
        ContDiffOn ℝ 2 w (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) ∧
        (∀ t r : ℝ, 1 ≤ t → w (t, -r) = w (t, r)) ∧
        (∀ t r : ℝ, 1 ≤ t → 0 < r →
          derivWithin (fun s ↦ derivWithin (fun τ ↦ w (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
            deriv (deriv (fun y ↦ w (t, y))) r -
            2 / r * deriv (fun y ↦ w (t, y)) r -
            liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * w (t, r) =
            t ^ (-nonlinearBeta μ p) * |w (t, r)| ^ p) ∧
        (∀ r : ℝ, w (1, r) = ε * radialSlice u₀ r) ∧
        (∀ r : ℝ,
          derivWithin (fun s ↦ w (s, r)) (Set.Ici 1) 1 =
            ε * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r))) := by rfl

/-- Classical odd 1D wave formulation `ψ(t, r) = r w(t, r)` on `[1, ∞) × ℝ`, smooth of class `C²`
on `[1, ∞) × (ℝ \ {0})`. -/
def IsLiouvillePsiSol (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (w ψ : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∧
    ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) ∧
    (∀ t r : ℝ, 1 ≤ t → ψ (t, r) = r * w (t, r)) ∧
    (∀ t r : ℝ, 1 ≤ t → ψ (t, -r) = -ψ (t, r)) ∧
    (∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
        deriv (deriv (fun y ↦ ψ (t, y))) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) =
        nonlinearSource μ p w t r) ∧
    (∀ r : ℝ, ψ (1, r) = ε * psiZero u₀ r) ∧
    (∀ r : ℝ, derivWithin (fun s ↦ ψ (s, r)) (Set.Ici 1) 1 = ε * psiOne u₀ u₁ μ r)

theorem isLiouvillePsiSol_def (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (w ψ : ℝ × ℝ → ℝ) :
    IsLiouvillePsiSol u₀ u₁ μ p ε w ψ =
      (ContinuousOn ψ (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∧
        ContDiffOn ℝ 2 ψ (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) ∧
        (∀ t r : ℝ, 1 ≤ t → ψ (t, r) = r * w (t, r)) ∧
        (∀ t r : ℝ, 1 ≤ t → ψ (t, -r) = -ψ (t, r)) ∧
        (∀ t r : ℝ, 1 ≤ t → r ≠ 0 →
          derivWithin (fun s ↦ derivWithin (fun τ ↦ ψ (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t -
            deriv (deriv (fun y ↦ ψ (t, y))) r -
            liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * ψ (t, r) =
            nonlinearSource μ p w t r) ∧
        (∀ r : ℝ, ψ (1, r) = ε * psiZero u₀ r) ∧
        (∀ r : ℝ, derivWithin (fun s ↦ ψ (s, r)) (Set.Ici 1) 1 = ε * psiOne u₀ u₁ μ r)) := by
  rfl

/-- Liouville rescaled radial profile `w(t, r) = t^(μ/2) u(t, r e_1)`. -/
def liouvilleW (μ : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ (μ / 2) * radialSlice (fun x ↦ u (q.1, x)) q.2

theorem liouvilleW_def (μ : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) :
    liouvilleW μ u q = q.1 ^ (μ / 2) * radialSlice (fun x ↦ u (q.1, x)) q.2 := by rfl

/-- Transformed 1D wave profile `ψ(t, r) = r w(t, r)`. -/
def liouvillePsi (μ : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 * liouvilleW μ u q

theorem liouvillePsi_def (μ : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (q : ℝ × ℝ) :
    liouvillePsi μ u q = q.2 * liouvilleW μ u q := by rfl

private lemma single_zero_eq_smul_e0 (r : ℝ) :
    EuclideanSpace.single 0 r =
      r • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
  ext i; simp [PiLp.smul_apply, PiLp.single_apply]

private lemma single_zero_ne_zero {r : ℝ} (hr : r ≠ 0) :
    (EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h
  simp only [PiLp.zero_apply, PiLp.single_apply] at h0
  exact hr (by simpa using h0)

private lemma derivWithin_rpow_mul_Ici (α : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici (1 : ℝ))) {t : ℝ} (ht : 1 ≤ t) :
    derivWithin (fun s ↦ s ^ α * f s) (Set.Ici 1) t =
        α * t ^ (α - 1) * f t + t ^ α * derivWithin f (Set.Ici 1) t ∧
      derivWithin (fun s ↦ derivWithin (fun τ ↦ τ ^ α * f τ) (Set.Ici 1) s) (Set.Ici 1) t =
        t ^ α * (derivWithin (fun s ↦ derivWithin f (Set.Ici 1) s) (Set.Ici 1) t +
          2 * α / t * derivWithin f (Set.Ici 1) t +
          α * (α - 1) / t ^ 2 * f t) := by
  have hud := uniqueDiffOn_Ici (1 : ℝ)
  have hdf : ∀ s ∈ Set.Ici (1 : ℝ),
      HasDerivWithinAt f (derivWithin f (Set.Ici 1) s) (Set.Ici 1) s :=
    fun s hs ↦ (hf.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hdf1_cd : ContDiffOn ℝ 1 (fun s ↦ derivWithin f (Set.Ici 1) s) (Set.Ici 1) :=
    hf.derivWithin hud (m := 1) (by norm_num)
  have hd1 : ∀ s ∈ Set.Ici (1 : ℝ),
      HasDerivWithinAt (fun τ ↦ τ ^ α * f τ)
        (α * s ^ (α - 1) * f s + s ^ α * derivWithin f (Set.Ici 1) s) (Set.Ici 1) s :=
    fun s hs ↦ by
      have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
      have hp : HasDerivWithinAt (fun τ : ℝ ↦ τ ^ α) (α * s ^ (α - 1)) (Set.Ici 1) s := by
        simpa [one_mul, mul_comm] using
          ((hasDerivAt_id' s).rpow_const (Or.inl hs0.ne')).hasDerivWithinAt
      exact hp.mul (hdf s hs)
  have h1_eq : ∀ s ∈ Set.Ici (1 : ℝ),
      derivWithin (fun τ ↦ τ ^ α * f τ) (Set.Ici 1) s =
        α * s ^ (α - 1) * f s + s ^ α * derivWithin f (Set.Ici 1) s :=
    fun s hs ↦ (hd1 s hs).derivWithin (hud s hs)
  refine ⟨h1_eq t ht, ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hp1 : HasDerivWithinAt (fun s : ℝ ↦ α * s ^ (α - 1))
      (α * (α - 1) * t ^ (α - 2)) (Set.Ici 1) t :=
    ((((hasDerivAt_id' t).rpow_const (Or.inl ht0.ne') (p := α - 1)).const_mul α).congr_deriv
      (by rw [show α - 1 - 1 = α - 2 by ring]; ring)).hasDerivWithinAt
  have hp0 : HasDerivWithinAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) (Set.Ici 1) t := by
    simpa [one_mul, mul_comm] using
      ((hasDerivAt_id' t).rpow_const (Or.inl ht0.ne')).hasDerivWithinAt
  have hdf2 : HasDerivWithinAt (fun s ↦ derivWithin f (Set.Ici 1) s)
      (derivWithin (fun s ↦ derivWithin f (Set.Ici 1) s) (Set.Ici 1) t) (Set.Ici 1) t :=
    (hdf1_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd2 := ((hp1.mul (hdf t ht)).add (hp0.mul hdf2)).congr (fun s hs ↦ h1_eq s hs) (h1_eq t ht)
  rw [hd2.derivWithin (hud t ht)]
  have hr1 : t ^ (α - 1) = t ^ α * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]
  have hr2 : t ^ (α - 2) = t ^ α * (t ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg ht0.le, Real.rpow_two]
  rw [hr1, hr2]; field_simp [ht0.ne']; ring

private lemma deriv_two_mul_id {g : ℝ → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    deriv (deriv (fun y ↦ y * g y)) r = 2 * deriv g r + r * deriv (deriv g) r := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hV_sub, hV_open, hrV⟩ := _root_.mem_nhds_iff.mp hU_mem
  have hVg : ContDiffOn ℝ 2 g V := hU_cd.mono hV_sub
  have hd1_ev : deriv (fun y ↦ y * g y) =ᶠ[𝓝 r] fun y ↦ g y + y * deriv g y := by
    filter_upwards [hV_open.mem_nhds hrV] with y hy
    have hdy := ((hVg.differentiableOn (by norm_num) y hy).differentiableAt
      (hV_open.mem_nhds hy)).hasDerivAt
    exact (((hasDerivAt_id' y).fun_mul hdy).congr_deriv (by ring)).deriv
  have hg1_cd : ContDiffOn ℝ 1 (deriv g) V := hVg.deriv_of_isOpen hV_open (m := 1) (by norm_num)
  have hdg := ((hVg.differentiableOn (by norm_num) r hrV).differentiableAt
    (hV_open.mem_nhds hrV)).hasDerivAt
  have hdg1 := ((hg1_cd.differentiableOn one_ne_zero r hrV).differentiableAt
    (hV_open.mem_nhds hrV)).hasDerivAt
  rw [hd1_ev.deriv_eq, (hdg.fun_add ((hasDerivAt_id' r).fun_mul hdg1)).deriv]; ring

/-- Core forward Liouville reduction from `IsEPDSol` to the rescaled profile `liouvilleW`
(regularity, evenness, PDE on `r > 0`, `t = 1` value, `t = 1` velocity away from `r = 0`) and
the full 1D formulation `IsLiouvillePsiSol` for `liouvillePsi`. -/
theorem liouville_forward_core {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsEPDSol u₀ u₁ μ p ε u) :
    ContinuousOn (liouvilleW μ u) (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∧
      ContDiffOn ℝ 2 (liouvilleW μ u) (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) ∧
      (∀ t r : ℝ, 1 ≤ t → liouvilleW μ u (t, -r) = liouvilleW μ u (t, r)) ∧
      (∀ t r : ℝ, 1 ≤ t → 0 < r →
        derivWithin (fun s ↦ derivWithin (fun τ ↦ liouvilleW μ u (τ, r)) (Set.Ici 1) s)
            (Set.Ici 1) t -
          deriv (deriv (fun y ↦ liouvilleW μ u (t, y))) r -
          2 / r * deriv (fun y ↦ liouvilleW μ u (t, y)) r -
          liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * liouvilleW μ u (t, r) =
          t ^ (-nonlinearBeta μ p) * |liouvilleW μ u (t, r)| ^ p) ∧
      (∀ r : ℝ, liouvilleW μ u (1, r) = ε * radialSlice u₀ r) ∧
      (∀ r : ℝ, r ≠ 0 →
        derivWithin (fun s ↦ liouvilleW μ u (s, r)) (Set.Ici 1) 1 =
          ε * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r)) ∧
      IsLiouvillePsiSol u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u) := by
  obtain ⟨hu_cont, hu_cd, hu_rad, hu_pde, hu_ic0, hu_ic1⟩ := (isEPDSol_def u₀ u₁ μ p ε u).mp hu
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let ι : ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 3) := fun q ↦ (q.1, q.2 • e₀)
  have hι_cd : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)
  have hw_eq : ∀ q : ℝ × ℝ, liouvilleW μ u q = q.1 ^ (μ / 2) * u (ι q) := fun q ↦ by
    rw [liouvilleW_def, radialSlice_def, single_zero_eq_smul_e0]
  have hw_cont : ContinuousOn (liouvilleW μ u) (Set.Ici (1 : ℝ) ×ˢ Set.univ) := by
    refine (((continuousOn_fst (s := Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set ℝ))).rpow_const
      fun q hq ↦ Or.inl (by linarith [Set.mem_Ici.mp hq.1])).mul
      (hu_cont.comp hι_cd.continuous.continuousOn fun q hq ↦ ⟨hq.1, trivial⟩)).congr
      fun q _ ↦ hw_eq q
  have hw_cd : ContDiffOn ℝ 2 (liouvilleW μ u) (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) := by
    refine (((contDiffOn_fst (s := Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ))).rpow_const_of_ne
      fun q hq ↦ by linarith [Set.mem_Ici.mp hq.1]).mul
      (hu_cd.comp (hι_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        fun q hq ↦ ⟨hq.1, ?_⟩)).congr
      fun q _ ↦ hw_eq q
    dsimp only [ι, e₀]
    rw [Set.mem_compl_singleton_iff, ← single_zero_eq_smul_e0]
    exact single_zero_ne_zero hq.2
  have hw_even : ∀ t r : ℝ, 1 ≤ t → liouvilleW μ u (t, -r) = liouvilleW μ u (t, r) :=
    fun t r _ ↦ by
      rw [liouvilleW_def, liouvilleW_def,
        radialSlice_neg_of_isRadial ((isRadialSpacetime_def u).mp hu_rad t)]
  have hw_ic0 : ∀ r : ℝ, liouvilleW μ u (1, r) = ε * radialSlice u₀ r := fun r ↦ by
    rw [liouvilleW_def, Real.one_rpow, one_mul, radialSlice_def, hu_ic0, radialSlice_def]
  have hw_ic1_ne : ∀ r : ℝ, r ≠ 0 →
      derivWithin (fun s ↦ liouvilleW μ u (s, r)) (Set.Ici 1) 1 =
        ε * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r) := fun r hr ↦ by
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 r
    have hcd_s : ContDiffOn ℝ 2 (fun s ↦ u (s, x)) (Set.Ici 1) :=
      hu_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun s hs ↦ ⟨hs, single_zero_ne_zero hr⟩
    have hd := (derivWithin_rpow_mul_Ici (μ / 2) hcd_s le_rfl).1
    have hfun : (fun s ↦ liouvilleW μ u (s, r)) = fun s ↦ s ^ (μ / 2) * u (s, x) :=
      funext fun s ↦ by rw [liouvilleW_def, radialSlice_def]
    rw [hfun, hd, Real.one_rpow, Real.one_rpow, hu_ic0 x, hu_ic1 x, liouvilleA_def,
      radialSlice_def, radialSlice_def]; ring
  have hw_pde : ∀ t r : ℝ, 1 ≤ t → 0 < r →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ liouvilleW μ u (τ, r)) (Set.Ici 1) s)
          (Set.Ici 1) t -
        deriv (deriv (fun y ↦ liouvilleW μ u (t, y))) r -
        2 / r * deriv (fun y ↦ liouvilleW μ u (t, y)) r -
        liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * liouvilleW μ u (t, r) =
        t ^ (-nonlinearBeta μ p) * |liouvilleW μ u (t, r)| ^ p := fun t r ht hr ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 r
    have hx_ne : x ≠ 0 := single_zero_ne_zero hr.ne'
    have hx_norm : ‖x‖ = r := by simp [x, PiLp.norm_single, abs_of_pos hr]
    let F_u : ℝ → ℝ := radialSlice (fun z ↦ u (t, z))
    have hFu_cd : ContDiffOn ℝ 2 F_u (Set.Ioi 0) := by
      have hmap : ContDiff ℝ 2 (fun ρ : ℝ ↦ (t, ρ • e₀)) :=
        (contDiff_const.prodMk (contDiff_id.smul contDiff_const)).of_le
          (WithTop.coe_le_coe.mpr le_top)
      refine (hu_cd.comp hmap.contDiffOn fun ρ hρ ↦ ⟨ht, ?_⟩).congr fun ρ _ ↦ by
        dsimp only [F_u, Function.comp_def, e₀]; rw [radialSlice_def, single_zero_eq_smul_e0]
      rw [Set.mem_compl_singleton_iff, ← single_zero_eq_smul_e0]
      exact single_zero_ne_zero (Set.mem_Ioi.mp hρ).ne'
    have hFu_at : ContDiffAt ℝ 2 F_u ‖x‖ := by
      rw [hx_norm]; exact hFu_cd.contDiffAt (isOpen_Ioi.mem_nhds hr)
    have hlap := hFu_at.laplacian_comp_norm hx_ne
    have hrad_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ F_u ‖y‖) = fun y ↦ u (t, y) :=
      funext fun y ↦ radialSlice_norm_of_isRadial ((isRadialSpacetime_def u).mp hu_rad t) y
    rw [hrad_eq, hx_norm, finrank_euclideanSpace_fin] at hlap
    have hcd_s : ContDiffOn ℝ 2 (fun s ↦ u (s, x)) (Set.Ici 1) :=
      hu_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, hx_ne⟩
    have hdt2 := (derivWithin_rpow_mul_Ici (μ / 2) hcd_s ht).2
    have hfun_t : (fun τ ↦ liouvilleW μ u (τ, r)) = fun τ ↦ τ ^ (μ / 2) * u (τ, x) :=
      funext fun τ ↦ by rw [liouvilleW_def, radialSlice_def]
    have hfun_r : (fun y ↦ liouvilleW μ u (t, y)) = fun y ↦ t ^ (μ / 2) * F_u y :=
      funext fun y ↦ liouvilleW_def μ u (t, y)
    have hdr1 : deriv (fun y ↦ t ^ (μ / 2) * F_u y) r = t ^ (μ / 2) * deriv F_u r := by
      rw [hx_norm] at hFu_at
      exact ((hFu_at.differentiableAt (by norm_num)).hasDerivAt.const_mul _).deriv
    have hdr2 : deriv (deriv (fun y ↦ t ^ (μ / 2) * F_u y)) r =
        t ^ (μ / 2) * deriv (deriv F_u) r := by
      have hev : deriv (fun y ↦ t ^ (μ / 2) * F_u y) =ᶠ[𝓝 r] fun y ↦ t ^ (μ / 2) * deriv F_u y := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with y hy
        exact (((hFu_cd.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
          (by norm_num)).hasDerivAt.const_mul _).deriv
      have hdF1 := ((hFu_cd.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
        one_ne_zero r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
      rw [hev.deriv_eq, (hdF1.hasDerivAt.const_mul _).deriv]
    have hpde_x := hu_pde t x ht hx_ne
    have hpow_rhs : t ^ (-nonlinearBeta μ p) * |liouvilleW μ u (t, r)| ^ p =
        t ^ (μ / 2) * |u (t, x)| ^ p := by
      rw [liouvilleW_def, radialSlice_def, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ht0 (μ / 2)),
        Real.mul_rpow (Real.rpow_pos_of_pos ht0 _).le (abs_nonneg _),
        ← Real.rpow_mul ht0.le, ← mul_assoc, ← Real.rpow_add ht0, nonlinearBeta_def]
      congr 2; ring
    rw [hfun_t, hdt2, hfun_r, hdr1, hdr2, hpow_rhs, liouvilleW_def, radialSlice_def,
      liouvilleLambda_def]
    rw [show 2 * (μ / 2) / t = μ / t by ring]
    linear_combination t ^ (μ / 2) * hpde_x + t ^ (μ / 2) * hlap
  have hψ_sol : IsLiouvillePsiSol u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u) := by
    rw [isLiouvillePsiSol_def]
    have hψ_eq_all : ∀ q : ℝ × ℝ, liouvillePsi μ u q = q.2 * liouvilleW μ u q :=
      liouvillePsi_def μ u
    have hψ_cont : ContinuousOn (liouvillePsi μ u) (Set.Ici (1 : ℝ) ×ˢ Set.univ) :=
      (continuousOn_snd.mul hw_cont).congr fun q _ ↦ hψ_eq_all q
    have hψ_cd : ContDiffOn ℝ 2 (liouvillePsi μ u) (Set.Ici (1 : ℝ) ×ˢ ({(0 : ℝ)}ᶜ)) :=
      (contDiffOn_snd.mul hw_cd).congr fun q _ ↦ hψ_eq_all q
    have hψ_odd : ∀ t r : ℝ, 1 ≤ t → liouvillePsi μ u (t, -r) = -liouvillePsi μ u (t, r) :=
      fun t r ht ↦ by rw [liouvillePsi_def, liouvillePsi_def, hw_even t r ht]; ring
    have hψ_pde_pos : ∀ t r : ℝ, 1 ≤ t → 0 < r →
        derivWithin (fun s ↦ derivWithin (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Ici 1) s)
            (Set.Ici 1) t -
          deriv (deriv (fun y ↦ liouvillePsi μ u (t, y))) r -
          liouvilleLambda μ * (liouvilleLambda μ + 1) / t ^ 2 * liouvillePsi μ u (t, r) =
          nonlinearSource μ p (liouvilleW μ u) t r := fun t r ht hr ↦ by
      have hud := uniqueDiffOn_Ici (1 : ℝ)
      have hw_s_cd : ContDiffOn ℝ 2 (fun τ ↦ liouvilleW μ u (τ, r)) (Set.Ici 1) :=
        hw_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, hr.ne'⟩
      have hdt1 : ∀ s ∈ Set.Ici (1 : ℝ),
          derivWithin (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Ici 1) s =
            r * derivWithin (fun τ ↦ liouvilleW μ u (τ, r)) (Set.Ici 1) s := fun s hs ↦ by
        have hd := ((hw_s_cd.differentiableOn (by norm_num) s hs).hasDerivWithinAt.const_mul r)
        exact (hd.congr (fun τ _ ↦ liouvillePsi_def μ u (τ, r))
          (liouvillePsi_def μ u (s, r))).derivWithin (hud s hs)
      have hw_s_d1 := hw_s_cd.derivWithin hud (m := 1) (by norm_num)
      have hdt2 : derivWithin
          (fun s ↦ derivWithin (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t =
          r * derivWithin
            (fun s ↦ derivWithin (fun τ ↦ liouvilleW μ u (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t :=
        (((hw_s_d1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_mul r).congr
          hdt1 (hdt1 t ht)).derivWithin (hud t ht)
      have hw_r_at : ContDiffAt ℝ 2 (fun y ↦ liouvilleW μ u (t, y)) r :=
        (hw_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (s := ({(0 : ℝ)}ᶜ)) fun y hy ↦ ⟨ht, hy⟩).contDiffAt
          (isOpen_compl_singleton.mem_nhds hr.ne')
      have hdr2 : deriv (deriv (fun y ↦ liouvillePsi μ u (t, y))) r =
          2 * deriv (fun y ↦ liouvilleW μ u (t, y)) r +
            r * deriv (deriv (fun y ↦ liouvilleW μ u (t, y))) r := by
        have hf : (fun y ↦ liouvillePsi μ u (t, y)) = fun y ↦ y * liouvilleW μ u (t, y) :=
          funext fun y ↦ liouvillePsi_def μ u (t, y)
        rw [hf, deriv_two_mul_id hw_r_at]
      rw [hdt2, hdr2, liouvillePsi_def, nonlinearSource_def, abs_of_pos hr]
      have h2r : r * (2 / r * deriv (fun y ↦ liouvilleW μ u (t, y)) r) =
          2 * deriv (fun y ↦ liouvilleW μ u (t, y)) r := by field_simp [hr.ne']
      linear_combination r * hw_pde t r ht hr + h2r
    refine ⟨hψ_cont, hψ_cd, fun t r _ ↦ liouvillePsi_def μ u (t, r), hψ_odd, ?_, ?_, ?_⟩
    · intro t r ht hr
      rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
      · have hud := uniqueDiffOn_Ici (1 : ℝ)
        have hψ_s_cd : ContDiffOn ℝ 2 (fun τ ↦ liouvillePsi μ u (τ, -r)) (Set.Ici 1) :=
          hψ_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
            fun s hs ↦ ⟨hs, neg_ne_zero.mpr hr⟩
        have hdt1 : ∀ s ∈ Set.Ici (1 : ℝ),
            derivWithin (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Ici 1) s =
              -derivWithin (fun τ ↦ liouvillePsi μ u (τ, -r)) (Set.Ici 1) s := fun s hs ↦ by
          have hd := (hψ_s_cd.differentiableOn (by norm_num) s hs).hasDerivWithinAt.neg
          exact (hd.congr
            (fun τ hτ ↦ by dsimp only [Pi.neg_apply]; rw [hψ_odd τ r hτ, neg_neg])
            (by dsimp only [Pi.neg_apply]; rw [hψ_odd s r hs, neg_neg])).derivWithin (hud s hs)
        have hψ_s_d1 := hψ_s_cd.derivWithin hud (m := 1) (by norm_num)
        have hdt2 : derivWithin
            (fun s ↦ derivWithin (fun τ ↦ liouvillePsi μ u (τ, r)) (Set.Ici 1) s) (Set.Ici 1) t =
            -derivWithin (fun s ↦ derivWithin (fun τ ↦ liouvillePsi μ u (τ, -r)) (Set.Ici 1) s)
              (Set.Ici 1) t :=
          ((hψ_s_d1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.neg.congr
            hdt1 (hdt1 t ht)).derivWithin (hud t ht)
        have hψ_slice : ContDiffOn ℝ 2 (fun y ↦ liouvillePsi μ u (t, y)) ({(0 : ℝ)}ᶜ) :=
          hψ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy ↦ ⟨ht, hy⟩
        have hdr1 : deriv (fun y ↦ liouvillePsi μ u (t, y)) =ᶠ[𝓝 r]
            fun y ↦ deriv (fun z ↦ liouvillePsi μ u (t, z)) (-y) := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hr] with y hy
          have hd := ((hψ_slice.differentiableOn (by norm_num) (-y)
            (neg_ne_zero.mpr hy)).differentiableAt
            (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hy))).hasDerivAt
          have hfn : (fun z ↦ liouvillePsi μ u (t, z)) =ᶠ[𝓝 y]
              fun z ↦ -liouvillePsi μ u (t, -z) :=
            Eventually.of_forall fun z ↦ by dsimp only; rw [hψ_odd t z ht, neg_neg]
          have hc := ((hd.comp y (hasDerivAt_neg y)).fun_neg).congr_of_eventuallyEq hfn
          rw [hc.deriv]; ring
        have hdr2 : deriv (deriv (fun y ↦ liouvillePsi μ u (t, y))) r =
            -deriv (deriv (fun z ↦ liouvillePsi μ u (t, z))) (-r) := by
          have hs1 := hψ_slice.deriv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)
          have hd := ((hs1.differentiableOn one_ne_zero (-r) (neg_ne_zero.mpr hr)).differentiableAt
            (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hr))).hasDerivAt
          have hc := hd.comp r (hasDerivAt_neg r)
          dsimp only [Function.comp_def] at hc
          rw [hdr1.deriv_eq, hc.deriv]; ring
        have hp_pos := hψ_pde_pos t (-r) ht (neg_pos.mpr hr_neg)
        rw [hψ_odd t r ht, nonlinearSource_neg] at hp_pos
        rw [hdt2, hdr2]
        linear_combination -hp_pos
      · exact absurd rfl hr
      · exact hψ_pde_pos t r ht hr_pos
    · intro r; rw [liouvillePsi_def, hw_ic0, psiZero_def]; ring
    · intro r
      by_cases hr : r = 0
      · subst hr
        have hzero : (fun s ↦ liouvillePsi μ u (s, 0)) = fun _ ↦ 0 :=
          funext fun s ↦ by rw [liouvillePsi_def, zero_mul]
        rw [hzero, psiOne_zero, mul_zero]
        exact (hasDerivWithinAt_const (1 : ℝ) (Set.Ici (1 : ℝ)) (0 : ℝ)).derivWithin
          (uniqueDiffOn_Ici (1 : ℝ) 1 le_rfl)
      · have hud := uniqueDiffOn_Ici (1 : ℝ)
        have hw_s_cd : ContDiffOn ℝ 2 (fun s ↦ liouvilleW μ u (s, r)) (Set.Ici 1) :=
          hw_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, hr⟩
        have hd := ((hw_s_cd.differentiableOn (by norm_num) 1 le_rfl).hasDerivWithinAt.const_mul r)
        have h1 := (hd.congr (fun s _ ↦ liouvillePsi_def μ u (s, r))
          (liouvillePsi_def μ u (1, r))).derivWithin (hud 1 le_rfl)
        rw [h1, hw_ic1_ne r hr, psiOne_def]; ring
  exact ⟨hw_cont, hw_cd, hw_even, hw_pde, hw_ic0, hw_ic1_ne, hψ_sol⟩

/-- Forward Liouville reduction to the 1D wave formulation `ψ(t, r) = r w(t, r)`. -/
theorem liouville_forward_psi {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ} {μ p ε : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsEPDSol u₀ u₁ μ p ε u) :
    IsLiouvillePsiSol u₀ u₁ μ p ε (liouvilleW μ u) (liouvillePsi μ u) :=
  (liouville_forward_core hu).2.2.2.2.2.2

end LiouvilleTransform

end Papers.arxiv_2608_29258

end
