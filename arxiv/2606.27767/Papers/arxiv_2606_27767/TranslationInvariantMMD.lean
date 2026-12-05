module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Pierre-Cyril
   Aubin-Frankowski, Youssef Mroueh, "Difference of Convex Programming in the Wasserstein Space
   with Applications to MMD Optimization", arXiv:2606.27767 (v1),
   https://arxiv.org/abs/2606.27767. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27767.RadialKernels

import Mathlib.Analysis.Convex.Continuous

/-!
# Translation-Invariant MMD DC Decomposition and Energy Distance

This module formalizes the translation-invariant MMD DC decomposition (Proposition 7
`\label{prop:DC_radial_MMD}`, Lemmas 1–2 `\label{lemma:potential_int_cvx}`) and the Energy
Distance DC decomposition (Section 5 Eq. (29),
Appendix D.1 Eqs. (41)–(42)) from Clément Bonet, Pierre-Cyril Aubin-Frankowski, and Youssef
Mroueh, *Difference of Convex Programming in the Wasserstein Space with Applications to MMD
Optimization* (`arXiv:2606.27767v1`).

## Main declarations

- **Translation-invariant MMD DC decomposition** (Proposition 7 `\label{prop:DC_radial_MMD}`,
  Lemmas 1–2):
  `Papers.arxiv_2606_27767.lemma_potential_int_cvx`,
  `Papers.arxiv_2606_27767.lemma_quadratic_growth`,
  `Papers.arxiv_2606_27767.tiMmdFp`, `Papers.arxiv_2606_27767.tiMmdFm`,
  `Papers.arxiv_2606_27767.symmetrizeKernel_dc`,
  `Papers.arxiv_2606_27767.prop_DC_radial_MMD`,
  `Papers.arxiv_2606_27767.prop_DC_radial_MMD_on`.
- **Energy Distance DC decomposition** (Section 5 Eq. (29), Appendix D.1 Eqs. (41)–(42)):
  `Papers.arxiv_2606_27767.energyDistanceHalf`,
  `Papers.arxiv_2606_27767.prop_DC_energy_distance`.

## Source correspondence

From `neurips_2026.tex` and `appendix.tex`:
- Section 4 (Eq. (26), Proposition 7 `\label{prop:DC_radial_MMD}`),
  Section 5 (Eq. (29)), Appendix D.1 (Eqs. (41)–(42)),
  and Appendix E.3 (lines 812–880).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_27767

/-! ### 1. Translation-Invariant MMD DC Decomposition (Proposition 7, Lemmas 1–2) -/

section TranslationInvariantMMD

/-- **Lemma 1**: if $\psi : \mathbb{R}^d \to \mathbb{R}$ is
$\alpha$-strongly convex ($\alpha \ge 0$) and $\nu$-integrable, then
$V(x) = \int \psi(x - y)\,d\nu(y)$ is $\alpha$-strongly convex (Appendix E.3, line 817). -/
theorem lemma_potential_int_cvx {d : ℕ} (ν : P2 d) {α : ℝ} {ψ : Euc d → ℝ}
    (hψ_sc : StrongConvexOn Set.univ α ψ)
    (hint : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψ (x - y)) (ν : Measure (Euc d))) :
    StrongConvexOn Set.univ α (fun x : Euc d ↦ ∫ y, ψ (x - y) ∂(ν : Measure (Euc d))) := by
  refine ⟨convex_univ, fun x₀ _ x₁ _ a b ha hb hab ↦ ?_⟩
  have hconst_int : Integrable (fun _ : Euc d ↦ (α / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2)
      (ν : Measure (Euc d)) := integrable_const _
  have hpt : (fun y : Euc d ↦ ψ ((a • x₀ + b • x₁) - y)) ≤
      fun y : Euc d ↦ a * ψ (x₀ - y) + b * ψ (x₁ - y) -
        (α / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2 := fun y ↦ by
    have hlin : (a • x₀ + b • x₁) - y = a • (x₀ - y) + b • (x₁ - y) := by
      calc (a • x₀ + b • x₁) - y
          = (a • x₀ + b • x₁) - (a + b) • y := by rw [hab, one_smul]
        _ = a • (x₀ - y) + b • (x₁ - y) := by module
    have hsub : (x₀ - y) - (x₁ - y) = x₀ - x₁ := by abel
    have hsc := hψ_sc.2 (Set.mem_univ (x₀ - y)) (Set.mem_univ (x₁ - y)) ha hb hab
    rw [← hlin, hsub] at hsc
    dsimp only at hsc
    simpa only [smul_eq_mul] using hsc.trans_eq (by ring)
  calc ∫ y, ψ ((a • x₀ + b • x₁) - y) ∂(ν : Measure (Euc d))
      ≤ ∫ y, (a * ψ (x₀ - y) + b * ψ (x₁ - y) -
          (α / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2) ∂(ν : Measure (Euc d)) :=
        integral_mono (hint (a • x₀ + b • x₁))
          (((hint x₀).const_mul a).add ((hint x₁).const_mul b) |>.sub hconst_int) hpt
    _ = a • (∫ y, ψ (x₀ - y) ∂(ν : Measure (Euc d))) +
          b • (∫ y, ψ (x₁ - y) ∂(ν : Measure (Euc d))) -
          α / 2 * (a * b) * ‖x₀ - x₁‖ ^ 2 := by
        have h1 := MeasureTheory.integral_sub
          (((hint x₀).const_mul a).add ((hint x₁).const_mul b)) hconst_int
        have h2 := MeasureTheory.integral_add
          ((hint x₀).const_mul a) ((hint x₁).const_mul b)
        rw [integral_const_mul, integral_const_mul] at h2
        simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul] at h1 ⊢
        dsimp only [Pi.add_apply] at h1
        change ∫ y, (a * ψ (x₀ - y) + b * ψ (x₁ - y)) -
          α / 2 * (a * b) * ‖x₀ - x₁‖ ^ 2 ∂(ν : Measure (Euc d)) = _ at h1
        linarith
    _ = a • (fun x : Euc d ↦ ∫ y, ψ (x - y) ∂(ν : Measure (Euc d))) x₀ +
          b • (fun x : Euc d ↦ ∫ y, ψ (x - y) ∂(ν : Measure (Euc d))) x₁ -
          a * b * (fun r ↦ α / 2 * r ^ 2) ‖x₀ - x₁‖ := by
        dsimp only
        ring

/-- **Lemma 2**: if $\psi : \mathbb{R}^d \to \mathbb{R}$ is
$\nu$-integrable and satisfies $\psi(x) \ge -a - b\|x\|_2^2$ for all $x \in \mathbb{R}^d$, then
$V(x) = \int \psi(x - y)\,d\nu(y)$ satisfies $V(x) \ge -a' - b'\|x\|_2^2$ for all
$x \in \mathbb{R}^d$ (Appendix E.3, line 834). -/
theorem lemma_quadratic_growth {d : ℕ} (ν : P2 d) {ψ : Euc d → ℝ}
    (hint : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψ (x - y)) (ν : Measure (Euc d)))
    {a b : ℝ} (hψ_lb : ∀ x : Euc d, -a - b * ‖x‖ ^ 2 ≤ ψ x) :
    ∃ a' b' : ℝ, ∀ x : Euc d, -a' - b' * ‖x‖ ^ 2 ≤ ∫ y, ψ (x - y) ∂(ν : Measure (Euc d)) := by
  have hsq : Integrable (fun y : Euc d ↦ ‖y‖ ^ 2) (ν : Measure (Euc d)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp ν.hasFiniteMoment.memLp_id
  by_cases hb : 0 ≤ b
  · refine ⟨a + 2 * b * ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (Euc d)), 2 * b, fun x ↦ ?_⟩
    have hdom : Integrable (fun y : Euc d ↦ (-a - 2 * b * ‖x‖ ^ 2) - 2 * b * ‖y‖ ^ 2)
        (ν : Measure (Euc d)) :=
      (integrable_const _).sub (hsq.const_mul (2 * b))
    have hpt : (fun y : Euc d ↦ (-a - 2 * b * ‖x‖ ^ 2) - 2 * b * ‖y‖ ^ 2) ≤
        fun y : Euc d ↦ ψ (x - y) := fun y ↦ by
      have h1 := hψ_lb (x - y)
      have htri := norm_sub_le x y
      have hsq_le : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x - y‖, norm_nonneg x, norm_nonneg y,
          norm_nonneg (x - y)]
      nlinarith
    have hint_le := integral_mono hdom (hint x) hpt
    rw [integral_sub (integrable_const _) (hsq.const_mul (2 * b)), integral_const_mul] at hint_le
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hint_le
    linarith
  · push Not at hb
    refine ⟨a, 0, fun x ↦ ?_⟩
    have hpt : (fun _ : Euc d ↦ -a) ≤ fun y : Euc d ↦ ψ (x - y) := fun y ↦ by
      have h1 := hψ_lb (x - y)
      nlinarith [sq_nonneg ‖x - y‖]
    have hint_le := integral_mono (integrable_const (-a)) (hint x) hpt
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hint_le
    linarith

/-- Convex part $\mathcal{F}^+(\mu) = \frac{1}{2}\iint \psi_+(x - y)\,d\mu(x)\,d\mu(y) +
\int V_-(x)\,d\mu(x) + c(\nu)$ in Proposition 7. -/
noncomputable def tiMmdFp {d : ℕ} (ψp ψm : Euc d → ℝ) (ν μ : P2 d) : ℝ :=
  interactionEnergyP2 ψp μ +
    potentialEnergyP2 (fun x ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d))) μ +
    mmdConst (fun x y ↦ ψp (x - y) - ψm (x - y)) ν

@[simp]
theorem tiMmdFp_def {d : ℕ} (ψp ψm : Euc d → ℝ) (ν μ : P2 d) :
    tiMmdFp ψp ψm ν μ =
      interactionEnergyP2 ψp μ +
        potentialEnergyP2 (fun x ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d))) μ +
        mmdConst (fun x y ↦ ψp (x - y) - ψm (x - y)) ν := by rfl

/-- Concave-subtracted convex part $\mathcal{F}^-(\mu) = \frac{1}{2}\iint \psi_-(x - y)\,d\mu(x)\,
d\mu(y) + \int V_+(x)\,d\mu(x)$ in Proposition 7. -/
noncomputable def tiMmdFm {d : ℕ} (ψp ψm : Euc d → ℝ) (ν μ : P2 d) : ℝ :=
  interactionEnergyP2 ψm μ +
    potentialEnergyP2 (fun x ↦ ∫ y, ψp (x - y) ∂(ν : Measure (Euc d))) μ

@[simp]
theorem tiMmdFm_def {d : ℕ} (ψp ψm : Euc d → ℝ) (ν μ : P2 d) :
    tiMmdFm ψp ψm ν μ =
      interactionEnergyP2 ψm μ +
        potentialEnergyP2 (fun x ↦ ∫ y, ψp (x - y) ∂(ν : Measure (Euc d))) μ := by rfl

theorem tiMmdFp_sub_tiMmdFm {d : ℕ} {ψp ψm : Euc d → ℝ} (ν μ : P2 d)
    (hint_μp : Integrable (uncurry fun x y : Euc d ↦ ψp (x - y))
      ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))))
    (hint_μm : Integrable (uncurry fun x y : Euc d ↦ ψm (x - y))
      ((μ : Measure (Euc d)).prod (μ : Measure (Euc d))))
    (hint_νp : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψp (x - y)) (ν : Measure (Euc d)))
    (hint_νm : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψm (x - y)) (ν : Measure (Euc d)))
    (hint_Vp : Integrable (fun x : Euc d ↦ ∫ y, ψp (x - y) ∂(ν : Measure (Euc d)))
      (μ : Measure (Euc d)))
    (hint_Vm : Integrable (fun x : Euc d ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d)))
      (μ : Measure (Euc d))) :
    tiMmdFp ψp ψm ν μ - tiMmdFm ψp ψm ν μ =
      mmdHalfSq (fun x y ↦ ψp (x - y) - ψm (x - y)) ν μ := by
  let k : Euc d → Euc d → ℝ := fun x y ↦ ψp (x - y) - ψm (x - y)
  have hW_sub : kernelInteractionP2 k μ = interactionEnergyP2 ψp μ - interactionEnergyP2 ψm μ := by
    rw [kernelInteractionP2_def, interactionEnergyP2_def, interactionEnergyP2_def]
    dsimp only [k]
    change (1 / 2 : ℝ) * ∫ x, ∫ y, (uncurry fun x y : Euc d ↦ ψp (x - y) - ψm (x - y)) (x, y)
        ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) =
      (1 / 2 : ℝ) * ∫ x, ∫ y, (uncurry fun x y : Euc d ↦ ψp (x - y)) (x, y)
        ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d)) -
      (1 / 2 : ℝ) * ∫ x, ∫ y, (uncurry fun x y : Euc d ↦ ψm (x - y)) (x, y)
        ∂(μ : Measure (Euc d)) ∂(μ : Measure (Euc d))
    rw [← integral_prod (uncurry fun x y : Euc d ↦ ψp (x - y) - ψm (x - y)) (hint_μp.sub hint_μm),
      ← integral_prod (uncurry fun x y : Euc d ↦ ψp (x - y)) hint_μp,
      ← integral_prod (uncurry fun x y : Euc d ↦ ψm (x - y)) hint_μm]
    have hsub_fn : (uncurry fun x y : Euc d ↦ ψp (x - y) - ψm (x - y)) =
        (uncurry fun x y : Euc d ↦ ψp (x - y)) - (uncurry fun x y : Euc d ↦ ψm (x - y)) := rfl
    rw [hsub_fn]
    simp only [Pi.sub_apply]
    rw [integral_sub hint_μp hint_μm]
    ring
  have hV_eq : mmdPotential k ν =
      fun x : Euc d ↦ (∫ y, ψm (x - y) ∂(ν : Measure (Euc d))) -
        (∫ y, ψp (x - y) ∂(ν : Measure (Euc d))) := by
    ext x
    rw [mmdPotential_def, integral_sub (hint_νp x) (hint_νm x)]
    ring
  have hV_sub : potentialEnergyP2 (mmdPotential k ν) μ =
      potentialEnergyP2 (fun x ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d))) μ -
        potentialEnergyP2 (fun x ↦ ∫ y, ψp (x - y) ∂(ν : Measure (Euc d))) μ := by
    rw [hV_eq, potentialEnergyP2_def, potentialEnergyP2_def, potentialEnergyP2_def,
      integral_sub hint_Vm hint_Vp]
  rw [tiMmdFp, tiMmdFm, mmdHalfSq_def, hW_sub, hV_sub]
  ring

/-- Symmetrization remark in Proposition 7 (`neurips_2026.tex`, line 454): if $\psi$ is even and
$\psi = \psi_+ - \psi_-$, then $\tilde{\psi}_\pm(z) = \frac{1}{2}(\psi_\pm(z) + \psi_\pm(-z))$
are even, $\alpha_\pm$-strongly convex on any symmetric convex set $S$, and satisfy
$\psi = \tilde{\psi}_+ - \tilde{\psi}_-$. -/
theorem symmetrizeKernel_dc {d : ℕ} {S : Set (Euc d)} (hS_symm : ∀ z ∈ S, -z ∈ S)
    {ψ ψp ψm : Euc d → ℝ} {αp αm : ℝ}
    (hψ_even : ∀ z : Euc d, ψ (-z) = ψ z) (hdecomp : ∀ z : Euc d, ψ z = ψp z - ψm z)
    (hp_sc : StrongConvexOn S αp ψp) (hm_sc : StrongConvexOn S αm ψm) :
    let ψp' : Euc d → ℝ := fun z ↦ (1 / 2 : ℝ) * (ψp z + ψp (-z))
    let ψm' : Euc d → ℝ := fun z ↦ (1 / 2 : ℝ) * (ψm z + ψm (-z))
    (∀ z : Euc d, ψp' (-z) = ψp' z) ∧ (∀ z : Euc d, ψm' (-z) = ψm' z) ∧
      (∀ z : Euc d, ψ z = ψp' z - ψm' z) ∧
      StrongConvexOn S αp ψp' ∧ StrongConvexOn S αm ψm' := by
  dsimp only
  have hsym_sc : ∀ {f : Euc d → ℝ} {α : ℝ}, StrongConvexOn S α f →
      StrongConvexOn S α (fun z : Euc d ↦ (1 / 2 : ℝ) * (f z + f (-z))) := by
    intro f α hf
    refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := hf.2 hx hy ha hb hab
    have h2 := hf.2 (hS_symm x hx) (hS_symm y hy) ha hb hab
    have hneg_lin : -(a • x + b • y) = a • (-x) + b • (-y) := by module
    have hneg_sub : -x - -y = -(x - y) := by abel
    rw [← hneg_lin, hneg_sub, norm_neg] at h2
    simp only [smul_eq_mul] at h1 h2 ⊢
    linarith
  refine ⟨fun z ↦ by simp [add_comm], fun z ↦ by simp [add_comm], fun z ↦ ?_,
    hsym_sc hp_sc, hsym_sc hm_sc⟩
  have h1 := hdecomp z
  have h2 := hdecomp (-z)
  rw [hψ_even z] at h2
  linarith

/-- **Proposition 7 (`\label{prop:DC_radial_MMD}` — DC Decomposition of Translation-Invariant
MMD, Full-Space Form)**: let $k(x, y) = \psi(x - y)$ with $\psi = \psi_+ - \psi_-$ where
$\psi_+, \psi_- : \mathbb{R}^d \to \mathbb{R}$ are $\alpha_+, \alpha_-$-strongly convex
($\alpha_+, \alpha_- \ge 0$) with quadratic upper growth. Then
$\frac{1}{2}\mathrm{MMD}_k^2(\mu, \nu) = \mathcal{F}^+(\mu) - \mathcal{F}^-(\mu)$ where
$\mathcal{F}^+$ is $\alpha_-$-totally convex and $\mathcal{F}^-$ is $\alpha_+$-totally convex
along $L^2$-curves. -/
theorem prop_DC_radial_MMD {d : ℕ} (ν : P2 d) {ψ ψp ψm : Euc d → ℝ} {αp αm Cp Cm : ℝ}
    (hαp : 0 ≤ αp) (hαm : 0 ≤ αm)
    (hdecomp : ∀ z : Euc d, ψ z = ψp z - ψm z)
    (hp_sc : StrongConvexOn Set.univ αp ψp) (hm_sc : StrongConvexOn Set.univ αm ψm)
    (hp_ub : ∀ z : Euc d, ψp z ≤ Cp * (1 + ‖z‖ ^ 2))
    (hm_ub : ∀ z : Euc d, ψm z ≤ Cm * (1 + ‖z‖ ^ 2)) :
    (∀ μ : P2 d, tiMmdFp ψp ψm ν μ - tiMmdFm ψp ψm ν μ =
        mmdHalfSq (fun x y ↦ ψ (x - y)) ν μ) ∧
      IsTotallyConvexCurve αm (tiMmdFp ψp ψm ν) ∧
      IsTotallyConvexCurve αp (tiMmdFm ψp ψm ν) := by
  have hp_cvx : ConvexOn ℝ Set.univ ψp := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hp_sc.2 hx hy ha hb hab
    have hnn : 0 ≤ αp / 2 * (a * b) * ‖x - y‖ ^ 2 := by positivity
    linarith
  have hm_cvx : ConvexOn ℝ Set.univ ψm := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hm_sc.2 hx hy ha hb hab
    have hnn : 0 ≤ αm / 2 * (a * b) * ‖x - y‖ ^ 2 := by positivity
    linarith
  obtain ⟨ap, bp, hp_lb⟩ := convexOn_quadratic_lower_bound hp_cvx
  obtain ⟨am, bm, hm_lb⟩ := convexOn_quadratic_lower_bound hm_cvx
  have hp_abs : ∀ z : Euc d, |ψp z| ≤ (max Cp 0 + |ap| + |bp|) * (1 + ‖z‖ ^ 2) := fun z ↦ by
    rw [abs_le]
    refine ⟨?_, (hp_ub z).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left Cp 0, abs_nonneg ap, abs_nonneg bp]) (by positivity))⟩
    have h1 := hp_lb z
    have h2 : -|ap| - |bp| * ‖z‖ ^ 2 ≤ -ap - bp * ‖z‖ ^ 2 :=
      sub_le_sub (neg_le_neg (le_abs_self ap))
        (mul_le_mul_of_nonneg_right (le_abs_self bp) (sq_nonneg ‖z‖))
    have hexp : (max Cp 0 + |ap| + |bp|) * (1 + ‖z‖ ^ 2) =
        max Cp 0 * (1 + ‖z‖ ^ 2) + |ap| + |ap| * ‖z‖ ^ 2 + |bp| + |bp| * ‖z‖ ^ 2 := by ring
    have hnn : 0 ≤ max Cp 0 * (1 + ‖z‖ ^ 2) + |ap| * ‖z‖ ^ 2 + |bp| := by positivity
    linarith
  have hm_abs : ∀ z : Euc d, |ψm z| ≤ (max Cm 0 + |am| + |bm|) * (1 + ‖z‖ ^ 2) := fun z ↦ by
    rw [abs_le]
    refine ⟨?_, (hm_ub z).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_max_left Cm 0, abs_nonneg am, abs_nonneg bm]) (by positivity))⟩
    have h1 := hm_lb z
    have h2 : -|am| - |bm| * ‖z‖ ^ 2 ≤ -am - bm * ‖z‖ ^ 2 :=
      sub_le_sub (neg_le_neg (le_abs_self am))
        (mul_le_mul_of_nonneg_right (le_abs_self bm) (sq_nonneg ‖z‖))
    have hexp : (max Cm 0 + |am| + |bm|) * (1 + ‖z‖ ^ 2) =
        max Cm 0 * (1 + ‖z‖ ^ 2) + |am| + |am| * ‖z‖ ^ 2 + |bm| + |bm| * ‖z‖ ^ 2 := by ring
    have hnn : 0 ≤ max Cm 0 * (1 + ‖z‖ ^ 2) + |am| * ‖z‖ ^ 2 + |bm| := by positivity
    linarith
  have hp_meas : Measurable ψp :=
    (continuousOn_univ.1 (by simpa using hp_cvx.continuousOn_interior)).measurable
  have hm_meas : Measurable ψm :=
    (continuousOn_univ.1 (by simpa using hm_cvx.continuousOn_interior)).measurable
  have hint_νp : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψp (x - y)) (ν : Measure (Euc d)) :=
    fun x ↦ integrable_of_quad_growth_P2 ν (hp_meas.comp (measurable_const.sub measurable_id))
      (C := (max Cp 0 + |ap| + |bp|) * (2 + 2 * ‖x‖ ^ 2))
      fun y ↦ (hp_abs (x - y)).trans (by
        have htri := norm_sub_le x y
        have hsq_le : 1 + ‖x - y‖ ^ 2 ≤ (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x - y‖, sq_nonneg ‖x‖, sq_nonneg ‖y‖,
            norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]
        have hK : 0 ≤ max Cp 0 + |ap| + |bp| := by
          linarith [le_max_right Cp 0, abs_nonneg ap, abs_nonneg bp]
        calc (max Cp 0 + |ap| + |bp|) * (1 + ‖x - y‖ ^ 2)
            ≤ (max Cp 0 + |ap| + |bp|) * ((2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq_le hK
          _ = (max Cp 0 + |ap| + |bp|) * (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by ring)
  have hint_νm : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψm (x - y)) (ν : Measure (Euc d)) :=
    fun x ↦ integrable_of_quad_growth_P2 ν (hm_meas.comp (measurable_const.sub measurable_id))
      (C := (max Cm 0 + |am| + |bm|) * (2 + 2 * ‖x‖ ^ 2))
      fun y ↦ (hm_abs (x - y)).trans (by
        have htri := norm_sub_le x y
        have hsq_le : 1 + ‖x - y‖ ^ 2 ≤ (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x - y‖, sq_nonneg ‖x‖, sq_nonneg ‖y‖,
            norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]
        have hK : 0 ≤ max Cm 0 + |am| + |bm| := by
          linarith [le_max_right Cm 0, abs_nonneg am, abs_nonneg bm]
        calc (max Cm 0 + |am| + |bm|) * (1 + ‖x - y‖ ^ 2)
            ≤ (max Cm 0 + |am| + |bm|) * ((2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq_le hK
          _ = (max Cm 0 + |am| + |bm|) * (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by ring)
  let Vp : Euc d → ℝ := fun x ↦ ∫ y, ψp (x - y) ∂(ν : Measure (Euc d))
  let Vm : Euc d → ℝ := fun x ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d))
  have hVp_sc : StrongConvexOn Set.univ αp Vp := lemma_potential_int_cvx ν hp_sc hint_νp
  have hVm_sc : StrongConvexOn Set.univ αm Vm := lemma_potential_int_cvx ν hm_sc hint_νm
  have hVp_cvx : ConvexOn ℝ Set.univ Vp := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hVp_sc.2 hx hy ha hb hab
    have hnn : 0 ≤ αp / 2 * (a * b) * ‖x - y‖ ^ 2 := by positivity
    linarith
  have hVm_cvx : ConvexOn ℝ Set.univ Vm := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hVm_sc.2 hx hy ha hb hab
    have hnn : 0 ≤ αm / 2 * (a * b) * ‖x - y‖ ^ 2 := by positivity
    linarith
  obtain ⟨avp, bvp, hVp_lb⟩ := convexOn_quadratic_lower_bound hVp_cvx
  obtain ⟨avm, bvm, hVm_lb⟩ := convexOn_quadratic_lower_bound hVm_cvx
  have hsq_ν : Integrable (fun y : Euc d ↦ ‖y‖ ^ 2) (ν : Measure (Euc d)) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp ν.hasFiniteMoment.memLp_id
  have hVp_abs : ∀ x : Euc d, |Vp x| ≤
      ((max Cp 0 + |ap| + |bp|) * (2 + 2 * ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (Euc d))) + |avp| + |bvp|) *
        (1 + ‖x‖ ^ 2) := fun x ↦ by
    let A := max Cp 0 + |ap| + |bp|
    let I := ∫ y : Euc d, ‖y‖ ^ 2 ∂(ν : Measure (Euc d))
    have hA : 0 ≤ A := by dsimp only [A]; linarith [le_max_right Cp 0, abs_nonneg ap, abs_nonneg bp]
    have hI : 0 ≤ I := integral_nonneg fun y ↦ sq_nonneg ‖y‖
    have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := hVp_lb x
      have h2 : -|avp| - |bvp| * ‖x‖ ^ 2 ≤ -avp - bvp * ‖x‖ ^ 2 :=
        sub_le_sub (neg_le_neg (le_abs_self avp))
          (mul_le_mul_of_nonneg_right (le_abs_self bvp) hx2)
      have hle : -|avp| - |bvp| * ‖x‖ ^ 2 ≤ Vp x := h2.trans h1
      have hAI : 0 ≤ A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) := by positivity
      have havp : 0 ≤ |avp| * ‖x‖ ^ 2 := mul_nonneg (abs_nonneg avp) hx2
      have hbvp : 0 ≤ |bvp| := abs_nonneg bvp
      have hexp : (A * (2 + 2 * I) + |avp| + |bvp|) * (1 + ‖x‖ ^ 2) =
          A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) + |avp| + |avp| * ‖x‖ ^ 2 + |bvp| + |bvp| * ‖x‖ ^ 2 := by
        ring
      change -((A * (2 + 2 * I) + |avp| + |bvp|) * (1 + ‖x‖ ^ 2)) ≤ Vp x
      linarith
    · have hdom : Integrable (fun y : Euc d ↦ A * (1 + 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2))
          (ν : Measure (Euc d)) :=
        ((integrable_const (1 + 2 * ‖x‖ ^ 2)).add (hsq_ν.const_mul 2)).const_mul A
      have hpt : (fun y : Euc d ↦ ψp (x - y)) ≤
          fun y : Euc d ↦ A * (1 + 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := fun y ↦ by
        refine (abs_le.mp (hp_abs (x - y))).2.trans (mul_le_mul_of_nonneg_left ?_ hA)
        have htri := norm_sub_le x y
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x - y‖, norm_nonneg x, norm_nonneg y,
          norm_nonneg (x - y)]
      have hint_le := integral_mono (hint_νp x) hdom hpt
      rw [integral_const_mul, integral_add (integrable_const _) (hsq_ν.const_mul 2),
        integral_const_mul] at hint_le
      simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hint_le
      have hAI_le : A * (1 + 2 * ‖x‖ ^ 2 + 2 * I) ≤ A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) := by
        have hdiff : A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) - A * (1 + 2 * ‖x‖ ^ 2 + 2 * I) =
            A * (1 + 2 * I * ‖x‖ ^ 2) := by ring
        have hnn : 0 ≤ A * (1 + 2 * I * ‖x‖ ^ 2) := by positivity
        linarith
      have hrem : 0 ≤ (|avp| + |bvp|) * (1 + ‖x‖ ^ 2) := by positivity
      change Vp x ≤ (A * (2 + 2 * I) + |avp| + |bvp|) * (1 + ‖x‖ ^ 2)
      linarith [show (A * (2 + 2 * I) + |avp| + |bvp|) * (1 + ‖x‖ ^ 2) =
        A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) + (|avp| + |bvp|) * (1 + ‖x‖ ^ 2) by ring]
  have hVm_abs : ∀ x : Euc d, |Vm x| ≤
      ((max Cm 0 + |am| + |bm|) * (2 + 2 * ∫ y, ‖y‖ ^ 2 ∂(ν : Measure (Euc d))) + |avm| + |bvm|) *
        (1 + ‖x‖ ^ 2) := fun x ↦ by
    let A := max Cm 0 + |am| + |bm|
    let I := ∫ y : Euc d, ‖y‖ ^ 2 ∂(ν : Measure (Euc d))
    have hA : 0 ≤ A := by dsimp only [A]; linarith [le_max_right Cm 0, abs_nonneg am, abs_nonneg bm]
    have hI : 0 ≤ I := integral_nonneg fun y ↦ sq_nonneg ‖y‖
    have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 := hVm_lb x
      have h2 : -|avm| - |bvm| * ‖x‖ ^ 2 ≤ -avm - bvm * ‖x‖ ^ 2 :=
        sub_le_sub (neg_le_neg (le_abs_self avm))
          (mul_le_mul_of_nonneg_right (le_abs_self bvm) hx2)
      have hle : -|avm| - |bvm| * ‖x‖ ^ 2 ≤ Vm x := h2.trans h1
      have hAI : 0 ≤ A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) := by positivity
      have havm : 0 ≤ |avm| * ‖x‖ ^ 2 := mul_nonneg (abs_nonneg avm) hx2
      have hbvm : 0 ≤ |bvm| := abs_nonneg bvm
      have hexp : (A * (2 + 2 * I) + |avm| + |bvm|) * (1 + ‖x‖ ^ 2) =
          A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) + |avm| + |avm| * ‖x‖ ^ 2 + |bvm| + |bvm| * ‖x‖ ^ 2 := by
        ring
      change -((A * (2 + 2 * I) + |avm| + |bvm|) * (1 + ‖x‖ ^ 2)) ≤ Vm x
      linarith
    · have hdom : Integrable (fun y : Euc d ↦ A * (1 + 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2))
          (ν : Measure (Euc d)) :=
        ((integrable_const (1 + 2 * ‖x‖ ^ 2)).add (hsq_ν.const_mul 2)).const_mul A
      have hpt : (fun y : Euc d ↦ ψm (x - y)) ≤
          fun y : Euc d ↦ A * (1 + 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := fun y ↦ by
        refine (abs_le.mp (hm_abs (x - y))).2.trans (mul_le_mul_of_nonneg_left ?_ hA)
        have htri := norm_sub_le x y
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x - y‖, norm_nonneg x, norm_nonneg y,
          norm_nonneg (x - y)]
      have hint_le := integral_mono (hint_νm x) hdom hpt
      rw [integral_const_mul, integral_add (integrable_const _) (hsq_ν.const_mul 2),
        integral_const_mul] at hint_le
      simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hint_le
      have hAI_le : A * (1 + 2 * ‖x‖ ^ 2 + 2 * I) ≤ A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) := by
        have hdiff : A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) - A * (1 + 2 * ‖x‖ ^ 2 + 2 * I) =
            A * (1 + 2 * I * ‖x‖ ^ 2) := by ring
        have hnn : 0 ≤ A * (1 + 2 * I * ‖x‖ ^ 2) := by positivity
        linarith
      have hrem : 0 ≤ (|avm| + |bvm|) * (1 + ‖x‖ ^ 2) := by positivity
      change Vm x ≤ (A * (2 + 2 * I) + |avm| + |bvm|) * (1 + ‖x‖ ^ 2)
      linarith [show (A * (2 + 2 * I) + |avm| + |bvm|) * (1 + ‖x‖ ^ 2) =
        A * (2 + 2 * I) * (1 + ‖x‖ ^ 2) + (|avm| + |bvm|) * (1 + ‖x‖ ^ 2) by ring]
  have hVp_meas : Measurable Vp :=
    (continuousOn_univ.1 (by simpa using hVp_cvx.continuousOn_interior)).measurable
  have hVm_meas : Measurable Vm :=
    (continuousOn_univ.1 (by simpa using hVm_cvx.continuousOn_interior)).measurable
  have hVp_int : ∀ μ : P2 d, Integrable Vp (μ : Measure (Euc d)) := fun μ ↦
    integrable_of_quad_growth_P2 μ hVp_meas hVp_abs
  have hVm_int : ∀ μ : P2 d, Integrable Vm (μ : Measure (Euc d)) := fun μ ↦
    integrable_of_quad_growth_P2 μ hVm_meas hVm_abs
  have hWp_curve : IsTotallyConvexCurve 0 (interactionEnergyP2 ψp) :=
    isTotallyConvexCurve_interactionEnergyP2 hp_cvx
      (fun η ↦ integrable_prod_of_quad_growth_P2 η η hp_meas hp_abs)
  have hWm_curve : IsTotallyConvexCurve 0 (interactionEnergyP2 ψm) :=
    isTotallyConvexCurve_interactionEnergyP2 hm_cvx
      (fun η ↦ integrable_prod_of_quad_growth_P2 η η hm_meas hm_abs)
  have hVp_curve : IsTotallyConvexCurve αp (potentialEnergyP2 Vp) :=
    isTotallyConvexCurve_potentialEnergyP2 hVp_meas hVp_sc hVp_int
  have hVm_curve : IsTotallyConvexCurve αm (potentialEnergyP2 Vm) :=
    isTotallyConvexCurve_potentialEnergyP2 hVm_meas hVm_sc hVm_int
  refine ⟨fun μ ↦ ?_, ?_, ?_⟩
  · have h_eq : (fun x y : Euc d ↦ ψ (x - y)) = fun x y ↦ ψp (x - y) - ψm (x - y) := by
      ext x y; exact hdecomp (x - y)
    rw [h_eq]
    exact tiMmdFp_sub_tiMmdFm ν μ (integrable_prod_of_quad_growth_P2 μ μ hp_meas hp_abs)
      (integrable_prod_of_quad_growth_P2 μ μ hm_meas hm_abs) hint_νp hint_νm (hVp_int μ) (hVm_int μ)
  · rw [isTotallyConvexCurve_iff] at hWp_curve hVm_curve ⊢
    intro μ T S t ht
    have h1 := hWp_curve μ T S t ht
    have h2 := hVm_curve μ T S t ht
    rw [tiMmdFp, tiMmdFp, tiMmdFp]
    linarith
  · rw [isTotallyConvexCurve_iff] at hWm_curve hVp_curve ⊢
    intro μ T S t ht
    have h1 := hWm_curve μ T S t ht
    have h2 := hVp_curve μ T S t ht
    rw [tiMmdFm, tiMmdFm, tiMmdFm]
    linarith

private lemma abs_le_quad_of_lip {d : ℕ} {f : Euc d → ℝ}
    (hf_diff : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ x y : Euc d, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) (x : Euc d) :
    |f x| ≤ (|f 0| + ‖∇ f 0‖ + L / 2) * (1 + ‖x‖ ^ 2) := by
  have hneg : ∀ z : Euc d, ∇ (-f) z = -∇ f z := fun z ↦
    HasGradientAt.gradient (by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hf_diff z).hasGradientAt.neg)
  have hb1 := bregman_lower_bound_of_lip hf_diff hL hf_lip x 0
  have hb2 := bregman_lower_bound_of_lip hf_diff.neg hL (fun u v ↦ by
    rw [hneg u, hneg v, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, norm_sub_rev]
    exact hf_lip u v) x 0
  rw [sub_zero] at hb1 hb2
  rw [hneg 0, inner_neg_left] at hb2
  simp only [Pi.neg_apply] at hb2
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
  have hexp : (|f 0| + ‖∇ f 0‖ + L / 2) * (1 + ‖x‖ ^ 2) =
      |f 0| + |f 0| * ‖x‖ ^ 2 + ‖∇ f 0‖ * (1 + ‖x‖ ^ 2) + (L / 2) + (L / 2) * ‖x‖ ^ 2 := by ring
  have hnn : 0 ≤ |f 0| * ‖x‖ ^ 2 + (L / 2) := by positivity
  have hnx0 := mul_le_mul_of_nonneg_left hx (norm_nonneg (∇ f 0))
  have hi := abs_le.mp (abs_real_inner_le_norm (∇ f 0) x)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hb1, hi.1, neg_abs_le (f 0)]
  · linarith [hb2, hi.2, le_abs_self (f 0)]

/-- **Proposition 7 (`\label{prop:DC_radial_MMD}` — Convex Domain Form)**: for a convex set
$\Omega \subseteq \mathbb{R}^d$ and $\nu \in \mathcal{P}_2(\Omega)$, if
$\psi_\pm : \mathbb{R}^d \to \mathbb{R}$ are $C^{1,1}$ even functions that are $\alpha_\pm$-strongly
convex on $\Omega - \Omega$ ($\alpha_\pm \ge 0$), then on $\mathcal{P}_2(\Omega)$,
$\frac{1}{2}\mathrm{MMD}_k^2(\mu, \nu) = \mathcal{F}^+(\mu) - \mathcal{F}^-(\mu)$ where
$\mathcal{F}^+$ is $\alpha_-$-totally convex and $\mathcal{F}^-$ is $\alpha_+$-totally convex. -/
theorem prop_DC_radial_MMD_on {d : ℕ} {Ω : Set (Euc d)}
    (hΩ_conv : Convex ℝ Ω) {ν : P2 d} (hν : ν ∈ P2Supported Ω)
    {ψ ψp ψm : Euc d → ℝ} {αp αm Lp Lm : ℝ}
    (hαp : 0 ≤ αp) (hαm : 0 ≤ αm)
    (hdecomp : ∀ z : Euc d, ψ z = ψp z - ψm z)
    (hp_cd : ContDiff ℝ 1 ψp) (hm_cd : ContDiff ℝ 1 ψm)
    (hp_even : ∀ z : Euc d, ψp (-z) = ψp z) (hm_even : ∀ z : Euc d, ψm (-z) = ψm z)
    (hLp : 0 ≤ Lp) (hLm : 0 ≤ Lm)
    (hp_lip : ∀ x y : Euc d, ‖∇ ψp x - ∇ ψp y‖ ≤ Lp * ‖x - y‖)
    (hm_lip : ∀ x y : Euc d, ‖∇ ψm x - ∇ ψm y‖ ≤ Lm * ‖x - y‖)
    (hp_sc : StrongConvexOn (Ω - Ω) αp ψp) (hm_sc : StrongConvexOn (Ω - Ω) αm ψm) :
    (∀ μ : P2 d, tiMmdFp ψp ψm ν μ - tiMmdFm ψp ψm ν μ =
        mmdHalfSq (fun x y ↦ ψ (x - y)) ν μ) ∧
      IsTotallyConvexOn (P2Supported Ω) αm (tiMmdFp ψp ψm ν) ∧
      IsTotallyConvexOn (P2Supported Ω) αp (tiMmdFm ψp ψm ν) := by
  have hp_cvx : ConvexOn ℝ (Ω - Ω) ψp := by
    refine ⟨hΩ_conv.sub hΩ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hp_sc.2 hx hy ha hb hab
    have hnn : 0 ≤ αp / 2 * (a * b) * ‖x - y‖ ^ 2 := by positivity
    linarith
  have hm_cvx : ConvexOn ℝ (Ω - Ω) ψm := by
    refine ⟨hΩ_conv.sub hΩ_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hm_sc.2 hx hy ha hb hab
    have hnn : 0 ≤ αm / 2 * (a * b) * ‖x - y‖ ^ 2 := by positivity
    linarith
  have hp_quad := abs_le_quad_of_lip (hp_cd.differentiable one_ne_zero) hLp hp_lip
  have hm_quad := abs_le_quad_of_lip (hm_cd.differentiable one_ne_zero) hLm hm_lip
  let Vp : Euc d → ℝ := fun x ↦ ∫ y, ψp (x - y) ∂(ν : Measure (Euc d))
  let Vm : Euc d → ℝ := fun x ↦ ∫ y, ψm (x - y) ∂(ν : Measure (Euc d))
  have hVp_cd : ContDiff ℝ 1 Vp := contDiff_convolution_P2 hp_cd hLp hp_lip ν
  have hVm_cd : ContDiff ℝ 1 Vm := contDiff_convolution_P2 hm_cd hLm hm_lip ν
  have hVp_lip : ∀ x y : Euc d, ‖∇ Vp x - ∇ Vp y‖ ≤ Lp * ‖x - y‖ := fun x y ↦ by
    rw [(hasGradientAt_convolution_P2 hp_cd hLp hp_lip ν x).gradient,
      (hasGradientAt_convolution_P2 hp_cd hLp hp_lip ν y).gradient]
    exact interactionGradVec_lip hp_cd hLp hp_lip ν x y
  have hVm_lip : ∀ x y : Euc d, ‖∇ Vm x - ∇ Vm y‖ ≤ Lm * ‖x - y‖ := fun x y ↦ by
    rw [(hasGradientAt_convolution_P2 hm_cd hLm hm_lip ν x).gradient,
      (hasGradientAt_convolution_P2 hm_cd hLm hm_lip ν y).gradient]
    exact interactionGradVec_lip hm_cd hLm hm_lip ν x y
  have hint_νp : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψp (x - y)) (ν : Measure (Euc d)) :=
    fun x ↦ integrable_of_quad_growth_P2 ν
      (hp_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
      (C := (|ψp 0| + ‖∇ ψp 0‖ + Lp / 2) * (2 + 2 * ‖x‖ ^ 2)) fun y ↦ by
        have htri := norm_sub_le x y
        have hsq_le : 1 + ‖x - y‖ ^ 2 ≤ (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x - y‖, sq_nonneg ‖x‖, sq_nonneg ‖y‖,
            norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]
        exact (hp_quad (x - y)).trans (by
          calc (|ψp 0| + ‖∇ ψp 0‖ + Lp / 2) * (1 + ‖x - y‖ ^ 2)
              ≤ (|ψp 0| + ‖∇ ψp 0‖ + Lp / 2) * ((2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = (|ψp 0| + ‖∇ ψp 0‖ + Lp / 2) * (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by ring)
  have hint_νm : ∀ x : Euc d, Integrable (fun y : Euc d ↦ ψm (x - y)) (ν : Measure (Euc d)) :=
    fun x ↦ integrable_of_quad_growth_P2 ν
      (hm_cd.continuous.measurable.comp (measurable_const.sub measurable_id))
      (C := (|ψm 0| + ‖∇ ψm 0‖ + Lm / 2) * (2 + 2 * ‖x‖ ^ 2)) fun y ↦ by
        have htri := norm_sub_le x y
        have hsq_le : 1 + ‖x - y‖ ^ 2 ≤ (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x - y‖, sq_nonneg ‖x‖, sq_nonneg ‖y‖,
            norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]
        exact (hm_quad (x - y)).trans (by
          calc (|ψm 0| + ‖∇ ψm 0‖ + Lm / 2) * (1 + ‖x - y‖ ^ 2)
              ≤ (|ψm 0| + ‖∇ ψm 0‖ + Lm / 2) * ((2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = (|ψm 0| + ‖∇ ψm 0‖ + Lm / 2) * (2 + 2 * ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by ring)
  have hVp_sc_Ω : StrongConvexOn Ω αp Vp := by
    refine ⟨hΩ_conv, fun x₀ hx₀ x₁ hx₁ a b ha hb hab ↦ ?_⟩
    have hconst_int : Integrable (fun _ : Euc d ↦ (αp / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2)
        (ν : Measure (Euc d)) := integrable_const _
    have hae : (fun y : Euc d ↦ ψp ((a • x₀ + b • x₁) - y)) ≤ᵐ[(ν : Measure (Euc d))]
        fun y : Euc d ↦ a * ψp (x₀ - y) + b * ψp (x₁ - y) -
          (αp / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2 := by
      filter_upwards [(mem_P2Supported_iff.1 hν)] with y hy
      have hy_mem : y ∈ Ω := hy
      have hlin : (a • x₀ + b • x₁) - y = a • (x₀ - y) + b • (x₁ - y) := by
        calc (a • x₀ + b • x₁) - y = (a • x₀ + b • x₁) - (a + b) • y := by rw [hab, one_smul]
          _ = a • (x₀ - y) + b • (x₁ - y) := by module
      have hsub : (x₀ - y) - (x₁ - y) = x₀ - x₁ := by abel
      have hsc := hp_sc.2 (Set.sub_mem_sub hx₀ hy_mem) (Set.sub_mem_sub hx₁ hy_mem) ha hb hab
      rw [← hlin, hsub] at hsc
      dsimp only at hsc
      simpa only [smul_eq_mul] using hsc.trans_eq (by ring)
    calc Vp (a • x₀ + b • x₁)
        ≤ ∫ y, (a * ψp (x₀ - y) + b * ψp (x₁ - y) -
            (αp / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2) ∂(ν : Measure (Euc d)) :=
          integral_mono_ae (hint_νp (a • x₀ + b • x₁))
            (((hint_νp x₀).const_mul a).add ((hint_νp x₁).const_mul b) |>.sub hconst_int) hae
      _ = a • Vp x₀ + b • Vp x₁ - αp / 2 * (a * b) * ‖x₀ - x₁‖ ^ 2 := by
          have h1 := MeasureTheory.integral_sub
            (((hint_νp x₀).const_mul a).add ((hint_νp x₁).const_mul b)) hconst_int
          have h2 := MeasureTheory.integral_add
            ((hint_νp x₀).const_mul a) ((hint_νp x₁).const_mul b)
          rw [integral_const_mul, integral_const_mul] at h2
          simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul] at h1 ⊢
          dsimp only [Pi.add_apply] at h1
          change ∫ y, (a * ψp (x₀ - y) + b * ψp (x₁ - y)) -
            αp / 2 * (a * b) * ‖x₀ - x₁‖ ^ 2 ∂(ν : Measure (Euc d)) = _ at h1
          dsimp only [Vp]
          linarith
      _ = a • Vp x₀ + b • Vp x₁ - a * b * (fun r ↦ αp / 2 * r ^ 2) ‖x₀ - x₁‖ := by
          dsimp only; ring
  have hVm_sc_Ω : StrongConvexOn Ω αm Vm := by
    refine ⟨hΩ_conv, fun x₀ hx₀ x₁ hx₁ a b ha hb hab ↦ ?_⟩
    have hconst_int : Integrable (fun _ : Euc d ↦ (αm / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2)
        (ν : Measure (Euc d)) := integrable_const _
    have hae : (fun y : Euc d ↦ ψm ((a • x₀ + b • x₁) - y)) ≤ᵐ[(ν : Measure (Euc d))]
        fun y : Euc d ↦ a * ψm (x₀ - y) + b * ψm (x₁ - y) -
          (αm / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2 := by
      filter_upwards [(mem_P2Supported_iff.1 hν)] with y hy
      have hy_mem : y ∈ Ω := hy
      have hlin : (a • x₀ + b • x₁) - y = a • (x₀ - y) + b • (x₁ - y) := by
        calc (a • x₀ + b • x₁) - y = (a • x₀ + b • x₁) - (a + b) • y := by rw [hab, one_smul]
          _ = a • (x₀ - y) + b • (x₁ - y) := by module
      have hsub : (x₀ - y) - (x₁ - y) = x₀ - x₁ := by abel
      have hsc := hm_sc.2 (Set.sub_mem_sub hx₀ hy_mem) (Set.sub_mem_sub hx₁ hy_mem) ha hb hab
      rw [← hlin, hsub] at hsc
      dsimp only at hsc
      simpa only [smul_eq_mul] using hsc.trans_eq (by ring)
    calc Vm (a • x₀ + b • x₁)
        ≤ ∫ y, (a * ψm (x₀ - y) + b * ψm (x₁ - y) -
            (αm / 2) * (a * b) * ‖x₀ - x₁‖ ^ 2) ∂(ν : Measure (Euc d)) :=
          integral_mono_ae (hint_νm (a • x₀ + b • x₁))
            (((hint_νm x₀).const_mul a).add ((hint_νm x₁).const_mul b) |>.sub hconst_int) hae
      _ = a • Vm x₀ + b • Vm x₁ - αm / 2 * (a * b) * ‖x₀ - x₁‖ ^ 2 := by
          have h1 := MeasureTheory.integral_sub
            (((hint_νm x₀).const_mul a).add ((hint_νm x₁).const_mul b)) hconst_int
          have h2 := MeasureTheory.integral_add
            ((hint_νm x₀).const_mul a) ((hint_νm x₁).const_mul b)
          rw [integral_const_mul, integral_const_mul] at h2
          simp only [MeasureTheory.integral_const, probReal_univ, smul_eq_mul] at h1 ⊢
          dsimp only [Pi.add_apply] at h1
          change ∫ y, (a * ψm (x₀ - y) + b * ψm (x₁ - y)) -
            αm / 2 * (a * b) * ‖x₀ - x₁‖ ^ 2 ∂(ν : Measure (Euc d)) = _ at h1
          dsimp only [Vm]
          linarith
      _ = a • Vm x₀ + b • Vm x₁ - a * b * (fun r ↦ αm / 2 * r ^ 2) ‖x₀ - x₁‖ := by
          dsimp only; ring
  have hVp_int : ∀ μ : P2 d, Integrable Vp (μ : Measure (Euc d)) := fun μ ↦
    integrable_of_quad_growth_P2 μ hVp_cd.continuous.measurable
      (abs_le_quad_of_lip (hVp_cd.differentiable one_ne_zero) hLp hVp_lip)
  have hVm_int : ∀ μ : P2 d, Integrable Vm (μ : Measure (Euc d)) := fun μ ↦
    integrable_of_quad_growth_P2 μ hVm_cd.continuous.measurable
      (abs_le_quad_of_lip (hVm_cd.differentiable one_ne_zero) hLm hVm_lip)
  have hWp_tc := isTotallyConvexOn_interactionEnergyP2_convex hp_cd hp_even hLp hp_lip hp_cvx
  have hWm_tc := isTotallyConvexOn_interactionEnergyP2_convex hm_cd hm_even hLm hm_lip hm_cvx
  have hVp_tc := isTotallyConvexOn_potentialEnergyP2_strong hVp_cd hLp hVp_lip hVp_sc_Ω
  have hVm_tc := isTotallyConvexOn_potentialEnergyP2_strong hVm_cd hLm hVm_lip hVm_sc_Ω
  have hWp_diff := isWDifferentiable_interactionEnergyP2 hp_cd hp_even hLp hp_lip
  have hWm_diff := isWDifferentiable_interactionEnergyP2 hm_cd hm_even hLm hm_lip
  have hVp_diff := isWDifferentiable_potentialEnergyP2 hVp_cd hLp hVp_lip
  have hVm_diff := isWDifferentiable_potentialEnergyP2 hVm_cd hLm hVm_lip
  refine ⟨fun μ ↦ ?_, ?_, ?_⟩
  · have h_eq : (fun x y : Euc d ↦ ψ (x - y)) = fun x y ↦ ψp (x - y) - ψm (x - y) := by
      ext x y; exact hdecomp (x - y)
    rw [h_eq]
    exact tiMmdFp_sub_tiMmdFm ν μ
      (integrable_prod_of_quad_growth_P2 μ μ hp_cd.continuous.measurable hp_quad)
      (integrable_prod_of_quad_growth_P2 μ μ hm_cd.continuous.measurable hm_quad)
      hint_νp hint_νm (hVp_int μ) (hVm_int μ)
  · rw [isTotallyConvexOn_iff] at hWp_tc hVm_tc ⊢
    intro μ T S hμ hT hS
    have h1 := hWp_tc μ T S hμ hT hS
    have h2 := hVm_tc μ T S hμ hT hS
    unfold tiMmdFp
    rw [wassersteinBregmanDiv_const_add,
      wassersteinBregmanDiv_add (isWDifferentiable_iff.1 hWp_diff (pushforwardP2 μ S))
        (isWDifferentiable_iff.1 hVm_diff (pushforwardP2 μ S))]
    linarith
  · rw [isTotallyConvexOn_iff] at hWm_tc hVp_tc ⊢
    intro μ T S hμ hT hS
    have h1 := hWm_tc μ T S hμ hT hS
    have h2 := hVp_tc μ T S hμ hT hS
    unfold tiMmdFm
    rw [wassersteinBregmanDiv_add (isWDifferentiable_iff.1 hWm_diff (pushforwardP2 μ S))
      (isWDifferentiable_iff.1 hVp_diff (pushforwardP2 μ S))]
    linarith

end TranslationInvariantMMD

/-! ### 2. Energy Distance DC Decomposition (Section 5 Eq. (29), Appendix D.1 Eqs. (41)–(42)) -/

section EnergyDistanceDC

/-- Half squared Energy Distance $\frac{1}{2}\mathrm{ED}(\mu, \nu) =
\frac{1}{2}\mathrm{MMD}_{k_{\mathrm{Riesz}}}^2(\mu, \nu)$ induced by the negative distance
kernel $k(x, y) = -\|x - y\|_2$ (Section 5 Eq. (29), Appendix D.1 Eq. (41)). -/
noncomputable def energyDistanceHalf {d : ℕ} (ν μ : P2 d) : ℝ :=
  mmdHalfSq (fun x y : Euc d ↦ -‖x - y‖) ν μ

/-- **DC decomposition of the Energy Distance** (Section 5 Eq. (29), Appendix D.1 Eq. (42)):
setting $\psi_+(z) = 0$ and $\psi_-(z) = \|z\|_2$, we have
$\frac{1}{2}\mathrm{ED}(\mu, \nu) = \mathcal{F}^+(\mu) - \mathcal{F}^-(\mu)$ where
$\mathcal{F}^+(\mu) = \iint \|x - y\|_2\,d\nu(y)\,d\mu(x) + c(\nu)$ and
$\mathcal{F}^-(\mu) = \frac{1}{2}\iint \|x - y\|_2\,d\mu(x)\,d\mu(y)$ are both $0$-totally
convex along $L^2$-curves. -/
theorem prop_DC_energy_distance {d : ℕ} (ν : P2 d) :
    let ψp : Euc d → ℝ := fun _ ↦ 0
    let ψm : Euc d → ℝ := fun z ↦ ‖z‖
    (∀ μ : P2 d, tiMmdFp ψp ψm ν μ - tiMmdFm ψp ψm ν μ = energyDistanceHalf ν μ) ∧
      IsTotallyConvexCurve 0 (tiMmdFp ψp ψm ν) ∧
      IsTotallyConvexCurve 0 (tiMmdFm ψp ψm ν) := by
  dsimp only
  have hp_sc : StrongConvexOn Set.univ 0 (fun _ : Euc d ↦ (0 : ℝ)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp
  have hm_sc : StrongConvexOn Set.univ 0 (fun z : Euc d ↦ ‖z‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, zero_div, zero_mul, mul_zero, sub_zero]
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hres := prop_DC_radial_MMD (ψ := fun z : Euc d ↦ -‖z‖) (Cp := 0) (Cm := 1) ν
    le_rfl le_rfl (fun z ↦ by ring) hp_sc hm_sc
    (fun z ↦ by positivity)
    (fun z ↦ by
      have hx : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
      linarith)
  exact ⟨fun μ ↦ by simpa [energyDistanceHalf] using hres.1 μ, hres.2.1, hres.2.2⟩

end EnergyDistanceDC

end Papers.arxiv_2606_27767
