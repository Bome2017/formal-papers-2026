module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_14947.KernelSymmetry

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Backstepping Invertibility, Single-Kernel Symmetry, and Feedback Gains

Formalizes the remaining parts of Section 3 (`lem:HS`, `sec:onekernel`, \eqref{eq:inverse},
\eqref{eq:symmlam}--\eqref{eq:aseries}) and the feedback gain reduction
(\eqref{eq:rapidfb}, \eqref{eq:gain1}--\eqref{eq:gain2}):

1. Density of $\mathrm{span}\{\Psi_s \mid s \in \mathbb{R}\}$ in `L2RiemannPair` via
   `dense_coshSpanIcc02` and `closure_sinhSpanIcc02`, yielding the group law
   $\mathcal{T}_\mu \circ \mathcal{T}_\lambda = \mathcal{T}_{\lambda+\mu}$, the bounded
   invertibility equivalence `backstepTransformEquiv lam : L2RiemannPair ≃L[ℝ] L2RiemannPair`
   with inverse $\mathcal{T}_{-\lambda}$ (\eqref{eq:inverse}), and $1 \le M_\lambda$.
2. Single-kernel reduction (`sec:onekernel`): symmetries \eqref{eq:symmlam}, scalar kernel
   $a(z, \sigma)$ \eqref{eq:scalara}, reflection formula \eqref{eq:symm}, and Taylor truncation
   \eqref{eq:aseries}.
3. Repaired feedback gains `gainVelTrue`, `gainStrainTrue` matching the exact trolley feedback
   integral $(e^{2\lambda} I_1 + e^{-2\lambda} I_2) / (\sqrt{2}\cosh 2\lambda)$ of
   \eqref{eq:rapidfb}, together with the paper's stated gains `gainVelPaper`, `gainStrainPaper`
   (\eqref{eq:gain1}--\eqref{eq:gain2}) and an explicit nonzero counterexample
   `errata_gain_formula_counterexample` documenting the sign/denominator discrepancy.

## Main declarations

- `dense_span_radialEigenPsiLp`: density of $\mathrm{span}\{\Psi_s\}$ in `L2RiemannPair`.
- `backstepTransform_comp`, `backstepTransform_zero`, `backstepTransformEquiv`,
  `backstepTransformEquiv_symm`, `one_le_backstepCondConst`: group law and bounded invertibility
  \eqref{eq:inverse} (`lem:HS`).
- `kernel_symmlam`, `scalarKernelA`, `kernelXX_eq_scalarKernelA`, `kernelXY_eq_scalarKernelA`,
  `scalarKernelA_taylor_bound`: single-kernel reduction (`sec:onekernel`,
  \eqref{eq:symmlam}--\eqref{eq:aseries}).
- `scalarKernelEven`, `scalarKernelOdd`, `gainVelTrue`, `gainStrainTrue`,
  `riemannFeedbackI1`, `riemannFeedbackI2`, `integral_trueGains_eq_rapidfb`: repaired
  feedback gains matching \eqref{eq:rapidfb}.
- `gainVelPaper`, `gainStrainPaper`, `integral_paperGains_eq`,
  `errata_gain_formula_counterexample`: analysis of \eqref{eq:gain1}--\eqref{eq:gain2} and
  counterexample for `README.md#formalization-notes`.

## Source correspondence

- `\label{lem:HS}`, `\label{eq:inverse}`: `backstepTransformEquiv`,
  `backstepTransformEquiv_symm`, `one_le_backstepCondConst`.
- `\label{sec:onekernel}`, `\label{eq:symmlam}`, `\label{eq:scalara}`, `\label{eq:symm}`,
  `\label{eq:aseries}`: `kernel_symmlam`, `scalarKernelA`, `kernelXY_eq_scalarKernelA`,
  `scalarKernelA_taylor_bound`.
- `\label{eq:rapidfb}`, `\label{eq:gain1}`, `\label{eq:gain2}`: `gainVelTrue`, `gainStrainTrue`,
  `integral_trueGains_eq_rapidfb`, `gainVelPaper`, `gainStrainPaper`,
  `errata_gain_formula_counterexample`.

## Formalization notes

In `arXiv:2609.14947v1` (`chain05.tex`, `\label{eq:gain1}`--`\label{eq:gain2}`), the stated
gain formulas have `+ a_e(-2\lambda, \sqrt{x})` and `- a_o(-2\lambda, \sqrt{x})` over
$e^{4\lambda} - 1$, which correspond to $(e^{2\lambda} I_1 - e^{-2\lambda} I_2) /
(\sqrt{2} \sinh 2\lambda)$ rather than the feedback term
$(e^{2\lambda} I_1 + e^{-2\lambda} I_2) / (\sqrt{2} \cosh 2\lambda)$ of `\eqref{eq:rapidfb}`.
The repaired expressions `- a_e(-2\lambda, \sqrt{x})` and `+ a_o(-2\lambda, \sqrt{x})` over
$e^{4\lambda} + 1$ match `\eqref{eq:rapidfb}` identically (`integral_trueGains_eq_rapidfb`), and
`errata_gain_formula_counterexample` exhibits an explicit mismatch at $\lambda = 1$ with
$u_t \equiv 1$, $u_x \equiv 0$.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Interval Polynomial

namespace Papers.arxiv_2609_14947

/-! ### Section 1: Dense Span of `radialEigenPsiLp`, Group Law, and `backstepTransformEquiv` -/

private lemma riemannXi_xh (xh ux ut : ℝ) :
    riemannXiBarXhPointwise xh ux ut = √xh / 2 * (ux + ut) := by
  change √xh / 2 * (ux + ut) = _; rfl

private lemma riemannEta_xh (xh ux ut : ℝ) :
    riemannEtaBarXhPointwise xh ux ut = √xh / 2 * (ux - ut) := by
  change √xh / 2 * (ux - ut) = _; rfl

private lemma xFromXh_mapsTo_Ioo02 {xh : ℝ} (hxh : xh ∈ Set.Ioo (0 : ℝ) 2) :
    xFromXh xh ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [xFromXh_def]
  exact ⟨div_pos (sq_pos_of_pos hxh.1) (by norm_num), by nlinarith [hxh.1, hxh.2]⟩

private lemma xFromXh_injOn_Ioo02 : Set.InjOn xFromXh (Set.Ioo (0 : ℝ) 2) := by
  intro xh₁ h₁ xh₂ h₂ heq
  rw [xFromXh_def, xFromXh_def] at heq
  nlinarith [h₁.1, h₂.1]

private lemma xFromXh_image_Ioo02 : xFromXh '' Set.Ioo (0 : ℝ) 2 = Set.Ioo (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (fun x ⟨xh, hxh, hxeq⟩ ↦ hxeq ▸ xFromXh_mapsTo_Ioo02 hxh) ?_
  intro x hx
  refine ⟨xhCoord x, ⟨by simp [xhCoord_def, hx.1], ?_⟩, xFromXh_xhCoord hx.1.le⟩
  have hsq : √x < 1 := by simpa using Real.sqrt_lt_sqrt hx.1.le hx.2
  calc xhCoord x = 2 * √x := xhCoord_def x
    _ < 2 * 1 := by linarith
    _ = 2 := by norm_num

private lemma abelP0_sum_radialEigenPsi (s r : ℝ) :
    (radialEigenPsi s r).1 + (radialEigenPsi (-s) r).1 = √r * Real.besselI 0 (s * r) ∧
    (radialEigenPsi s r).2 + (radialEigenPsi (-s) r).2 = -√r * Real.besselI 0 (s * r) := by
  have hb0 : Real.besselI 0 (-s * r) = Real.besselI 0 (s * r) := by
    simpa [neg_mul] using Real.besselI_int_neg 0 (s * r)
  have hb1 : Real.besselI 1 (-s * r) = -Real.besselI 1 (s * r) := by
    simpa [neg_mul] using Real.besselI_int_neg 1 (s * r)
  simp only [radialEigenPsi_def, hb0, hb1]
  constructor <;> ring

private lemma abelP1_diff_radialEigenPsi (s r : ℝ) :
    (radialEigenPsi s r).1 - (radialEigenPsi (-s) r).1 = √r * Real.besselI 1 (s * r) ∧
    (radialEigenPsi s r).2 - (radialEigenPsi (-s) r).2 = √r * Real.besselI 1 (s * r) := by
  have hb0 : Real.besselI 0 (-s * r) = Real.besselI 0 (s * r) := by
    simpa [neg_mul] using Real.besselI_int_neg 0 (s * r)
  have hb1 : Real.besselI 1 (-s * r) = -Real.besselI 1 (s * r) := by
    simpa [neg_mul] using Real.besselI_int_neg 1 (s * r)
  simp only [radialEigenPsi_def, hb0, hb1]
  constructor <;> ring

private def clamp02 (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2)) : ℝ →ᵇ ℝ where
  toFun x := f (Set.projIcc (0 : ℝ) 2 zero_le_two x)
  continuous_toFun := hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun x ↦ (Set.projIcc (0 : ℝ) 2 zero_le_two x).2
  map_bounded' := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.abs
    refine ⟨2 * max M 0, fun x y ↦ ?_⟩
    have hx : |f (Set.projIcc (0 : ℝ) 2 zero_le_two x)| ≤ max M 0 :=
      (hM ⟨_, (Set.projIcc 0 2 zero_le_two x).2, rfl⟩).trans (le_max_left _ _)
    have hy : |f (Set.projIcc (0 : ℝ) 2 zero_le_two y)| ≤ max M 0 :=
      (hM ⟨_, (Set.projIcc 0 2 zero_le_two y).2, rfl⟩).trans (le_max_left _ _)
    rw [Real.dist_eq]
    linarith [abs_sub (f (Set.projIcc (0 : ℝ) 2 zero_le_two x))
      (f (Set.projIcc (0 : ℝ) 2 zero_le_two y))]

private lemma clamp02_toLp_ae (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2)) :
    (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf) : ℝ → ℝ) =ᵐ[μ02] f := by
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ02) (𝕜 := ℝ)
    (clamp02 f hf), ae_restrict_mem measurableSet_Ioo] with x hcoe hx
  rw [hcoe]
  dsimp only [clamp02, BoundedContinuousFunction.coe_mk]
  rw [Set.projIcc_of_mem zero_le_two (Set.Ioo_subset_Icc_self hx)]

private lemma norm_toLp_clamp02_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2))
    {M : ℝ} (hM : 0 ≤ M) (hbnd : ∀ x ∈ Set.Icc (0 : ℝ) 2, |f x| ≤ M) :
    ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf)‖ ≤ √2 * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, BoundedContinuousFunction.inner_toLp, mul_pow,
    Real.sq_sqrt zero_le_two]
  have hint_f : IntegrableOn (fun x ↦ f x * f x) (Set.Ioo (0 : ℝ) 2) volume :=
    ((hf.mul hf).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 2, (clamp02 f hf x) * starRingEnd ℝ (clamp02 f hf x) =
      ∫ x in Set.Ioo (0 : ℝ) 2, f x * f x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    simp only [clamp02, BoundedContinuousFunction.coe_mk,
      Set.projIcc_of_mem zero_le_two (Set.Ioo_subset_Icc_self hx), conj_trivial]
  change ∫ x in Set.Ioo (0 : ℝ) 2, clamp02 f hf x * starRingEnd ℝ (clamp02 f hf x) ≤ 2 * M ^ 2
  rw [hcongr]
  have hint_M : IntegrableOn (fun _ : ℝ ↦ M ^ 2) (Set.Ioo (0 : ℝ) 2) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  refine (setIntegral_mono_on hint_f hint_M measurableSet_Ioo fun x hx ↦ ?_).trans_eq ?_
  · rw [← sq]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbnd x (Set.Ioo_subset_Icc_self hx)) 2
  · rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal zero_le_two]

private lemma toLp_eq_zero_of_eq_on_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2))
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 2, f x = 0) :
    BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf) = 0 := by
  refine Lp.ext ?_
  filter_upwards [clamp02_toLp_ae f hf, Lp.coeFn_zero ℝ 2 μ02,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  rw [h1, h2, Pi.zero_apply, h0 x (Set.Ioo_subset_Icc_self hx)]

private lemma toLp_clamp02_add {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 2)) :
    BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 (fun r ↦ f r + g r) (hf.add hg)) =
      BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf) +
      BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 g hg) := by
  refine Lp.ext ?_
  filter_upwards [clamp02_toLp_ae (fun r ↦ f r + g r) (hf.add hg),
    Lp.coeFn_add (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf))
      (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 g hg)),
    clamp02_toLp_ae f hf, clamp02_toLp_ae g hg] with r h1 hadd hf' hg'
  exact h1.trans (by rw [hadd, Pi.add_apply, hf', hg'])

private lemma toLp_clamp02_sub {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 2)) :
    BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 (fun r ↦ f r - g r) (hf.sub hg)) =
      BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf) -
      BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 g hg) := by
  refine Lp.ext ?_
  filter_upwards [clamp02_toLp_ae (fun r ↦ f r - g r) (hf.sub hg),
    Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf))
      (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 g hg)),
    clamp02_toLp_ae f hf, clamp02_toLp_ae g hg] with r h1 hsub hf' hg'
  exact h1.trans (by rw [hsub, Pi.sub_apply, hf', hg'])

private lemma toLp_clamp02_smul (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2)) :
    BoundedContinuousFunction.toLp 2 μ02 ℝ
        (clamp02 (fun r ↦ c * f r) (continuousOn_const.mul hf)) =
      c • BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf) := by
  refine Lp.ext ?_
  filter_upwards [clamp02_toLp_ae (fun r ↦ c * f r) (continuousOn_const.mul hf),
    Lp.coeFn_smul c (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf)),
    clamp02_toLp_ae f hf] with r h1 hsmul hf'
  exact h1.trans (by rw [hsmul, Pi.smul_apply, smul_eq_mul, hf'])

private lemma toLp_clamp02_congr {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 2)) (heq : ∀ r ∈ Set.Icc (0 : ℝ) 2, f r = g r) :
    BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 f hf) =
      BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 g hg) := by
  refine Lp.ext ?_
  filter_upwards [clamp02_toLp_ae f hf, clamp02_toLp_ae g hg,
    ae_restrict_mem measurableSet_Ioo] with r h1 h2 hr
  rw [h1, h2, heq r (Set.Ioo_subset_Icc_self hr)]

private lemma continuous_besselI_mul_real (n : ℤ) (s : ℝ) :
    Continuous (fun r : ℝ ↦ Real.besselI (n : ℝ) (s * r)) :=
  (Real.contDiff_besselI_int n).continuous.comp (continuous_const.mul continuous_id)

private lemma r_mul_sin_mem_Icc02 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 2)
    {θ : ℝ} (hθ : θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2)) :
    r * Real.sin θ ∈ Set.Icc (0 : ℝ) 2 := by
  rw [Set.uIcc_of_le Real.pi_div_two_pos.le] at hθ
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact ⟨mul_nonneg hr.1 hs0, (mul_le_of_le_one_right hr.1 (Real.sin_le_one θ)).trans hr.2⟩

private lemma pair_add_mem_span {u₁ u₂ v₁ v₂ : L2Riemann}
    (hu : WithLp.toLp 2 (u₁, u₂) ∈ Submodule.span ℝ (Set.range radialEigenPsiLp))
    (hv : WithLp.toLp 2 (v₁, v₂) ∈ Submodule.span ℝ (Set.range radialEigenPsiLp)) :
    WithLp.toLp 2 (u₁ + v₁, u₂ + v₂) ∈ Submodule.span ℝ (Set.range radialEigenPsiLp) := by
  have heq : WithLp.toLp 2 (u₁ + v₁, u₂ + v₂) =
      WithLp.toLp 2 (u₁, u₂) + WithLp.toLp 2 (v₁, v₂) := rfl
  rw [heq]; exact add_mem hu hv

private lemma pair_smul_mem_span (c : ℝ) {u₁ u₂ : L2Riemann}
    (hu : WithLp.toLp 2 (u₁, u₂) ∈ Submodule.span ℝ (Set.range radialEigenPsiLp)) :
    WithLp.toLp 2 (c • u₁, c • u₂) ∈ Submodule.span ℝ (Set.range radialEigenPsiLp) := by
  have heq : WithLp.toLp 2 (c • u₁, c • u₂) = c • WithLp.toLp 2 (u₁, u₂) := rfl
  rw [heq]; exact Submodule.smul_mem _ c hu

private lemma continuous_abelP0_mem_span (p : C(Set.Icc (0 : ℝ) 2, ℝ))
    (hp : p ∈ coshSpanIcc02) :
    let F : ℝ → ℝ := fun r ↦ √r * abelP0 (fun y ↦ p (Set.projIcc 0 2 zero_le_two y)) r
    ∃ hF : ContinuousOn F (Set.Icc (0 : ℝ) 2),
      WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF),
        -BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF)) ∈
        Submodule.span ℝ (Set.range radialEigenPsiLp) := by
  have hmem : ∀ q ∈ coshSpanIcc02,
      ∃ F : ℝ → ℝ, ∃ hF : ContinuousOn F (Set.Icc (0 : ℝ) 2),
        (∀ r ∈ Set.Icc (0 : ℝ) 2,
          F r = √r * abelP0 (fun y ↦ q (Set.projIcc 0 2 zero_le_two y)) r) ∧
        WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF),
          -BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF)) ∈
          Submodule.span ℝ (Set.range radialEigenPsiLp) := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨s, rfl⟩
      have hb0 : Continuous fun r : ℝ ↦ Real.besselI 0 (s * r) := by
        simpa using continuous_besselI_mul_real 0 s
      have hFs : ContinuousOn (fun r ↦ √r * Real.besselI 0 (s * r)) (Set.Icc (0 : ℝ) 2) :=
        (Real.continuous_sqrt.mul hb0).continuousOn
      refine ⟨fun r ↦ √r * Real.besselI 0 (s * r), hFs, fun r hr ↦ ?_, ?_⟩
      · dsimp only
        rw [← abelP0_cosh s r]
        have heq : ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (coshContinuousMap s) (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) =
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (s * (r * Real.sin θ)) := by
          refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
          change Real.cosh (s * (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)).1) =
            Real.cosh (s * (r * Real.sin θ))
          rw [Set.projIcc_of_mem zero_le_two (r_mul_sin_mem_Icc02 hr hθ)]
        simp only [abelP0_def, heq]
      · have hpair : WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ
            (clamp02 (fun r ↦ √r * Real.besselI 0 (s * r)) hFs),
            -BoundedContinuousFunction.toLp 2 μ02 ℝ
              (clamp02 (fun r ↦ √r * Real.besselI 0 (s * r)) hFs)) =
            radialEigenPsiLp s + radialEigenPsiLp (-s) := by
          refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
          · filter_upwards [clamp02_toLp_ae (fun r ↦ √r * Real.besselI 0 (s * r)) hFs,
              Lp.coeFn_add (radialEigenPsiLp s).fst (radialEigenPsiLp (-s)).fst,
              radialEigenPsiLp_fst_ae s, radialEigenPsiLp_fst_ae (-s)]
              with r h1 hadd hf1 hf2
            have hfst : (radialEigenPsiLp s + radialEigenPsiLp (-s)).ofLp.1 =
                (radialEigenPsiLp s).fst + (radialEigenPsiLp (-s)).fst := rfl
            rw [hfst, h1, hadd, Pi.add_apply, hf1, hf2, (abelP0_sum_radialEigenPsi s r).1]
          · filter_upwards [Lp.coeFn_neg (BoundedContinuousFunction.toLp 2 μ02 ℝ
                (clamp02 (fun r ↦ √r * Real.besselI 0 (s * r)) hFs)),
              clamp02_toLp_ae (fun r ↦ √r * Real.besselI 0 (s * r)) hFs,
              Lp.coeFn_add (radialEigenPsiLp s).snd (radialEigenPsiLp (-s)).snd,
              radialEigenPsiLp_snd_ae s, radialEigenPsiLp_snd_ae (-s)]
              with r hneg h1 hadd hs1 hs2
            have hsnd : (radialEigenPsiLp s + radialEigenPsiLp (-s)).ofLp.2 =
                (radialEigenPsiLp s).snd + (radialEigenPsiLp (-s)).snd := rfl
            rw [hsnd, hneg, Pi.neg_apply, h1, hadd, Pi.add_apply, hs1, hs2,
              (abelP0_sum_radialEigenPsi s r).2]; ring
        rw [hpair]
        exact add_mem (Submodule.subset_span ⟨s, rfl⟩) (Submodule.subset_span ⟨-s, rfl⟩)
    · refine ⟨fun _ ↦ 0, continuousOn_const, fun r _ ↦ by simp [abelP0_def], ?_⟩
      rw [toLp_eq_zero_of_eq_on_Icc continuousOn_const fun _ _ ↦ rfl, neg_zero]
      exact Submodule.zero_mem _
    · rintro u v _ _ ⟨Fu, hFu, hu_eq, hu_mem⟩ ⟨Fv, hFv, hv_eq, hv_mem⟩
      refine ⟨fun r ↦ Fu r + Fv r, hFu.add hFv, fun r hr ↦ ?_, ?_⟩
      · dsimp only
        rw [hu_eq r hr, hv_eq r hr, ← mul_add]
        congr 1; simp only [abelP0_def, ContinuousMap.add_apply]
        have hint : ∀ (g : C(Set.Icc (0 : ℝ) 2, ℝ)),
            IntervalIntegrable (fun θ ↦ g (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))
              volume 0 (Real.pi / 2) := fun g ↦
          (g.continuous.comp (continuous_projIcc.comp
            (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
        rw [← mul_add, ← intervalIntegral.integral_add (hint u) (hint v)]
      · rw [toLp_clamp02_add hFu hFv, neg_add]; exact pair_add_mem_span hu_mem hv_mem
    · rintro c u _ ⟨Fu, hFu, hu_eq, hu_mem⟩
      refine ⟨fun r ↦ c * Fu r, continuousOn_const.mul hFu, fun r hr ↦ ?_, ?_⟩
      · dsimp only
        rw [hu_eq r hr]
        simp only [abelP0_def, ContinuousMap.smul_apply, smul_eq_mul,
          intervalIntegral.integral_const_mul]; ring
      · rw [toLp_clamp02_smul c hFu, ← smul_neg]; exact pair_smul_mem_span c hu_mem
  obtain ⟨F, hF, hFeq, hFmem⟩ := hmem p hp
  have hF_cont : ContinuousOn
      (fun r ↦ √r * abelP0 (fun y ↦ p (Set.projIcc 0 2 zero_le_two y)) r) (Set.Icc (0 : ℝ) 2) :=
    hF.congr fun r hr ↦ (hFeq r hr).symm
  refine ⟨hF_cont, ?_⟩
  simpa [toLp_clamp02_congr hF_cont hF fun r hr ↦ (hFeq r hr).symm] using hFmem

private lemma continuous_abelP1_mem_span (p : C(Set.Icc (0 : ℝ) 2, ℝ))
    (hp : p ∈ sinhSpanIcc02) :
    let G : ℝ → ℝ := fun r ↦ √r * abelP1 (fun y ↦ p (Set.projIcc 0 2 zero_le_two y)) r
    ∃ hG : ContinuousOn G (Set.Icc (0 : ℝ) 2),
      WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG),
        BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG)) ∈
        Submodule.span ℝ (Set.range radialEigenPsiLp) := by
  have hmem : ∀ q ∈ sinhSpanIcc02,
      ∃ G : ℝ → ℝ, ∃ hG : ContinuousOn G (Set.Icc (0 : ℝ) 2),
        (∀ r ∈ Set.Icc (0 : ℝ) 2,
          G r = √r * abelP1 (fun y ↦ q (Set.projIcc 0 2 zero_le_two y)) r) ∧
        WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG),
          BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG)) ∈
          Submodule.span ℝ (Set.range radialEigenPsiLp) := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨s, rfl⟩
      have hb1 : Continuous fun r : ℝ ↦ Real.besselI 1 (s * r) := by
        simpa using continuous_besselI_mul_real 1 s
      have hGs : ContinuousOn (fun r ↦ √r * Real.besselI 1 (s * r)) (Set.Icc (0 : ℝ) 2) :=
        (Real.continuous_sqrt.mul hb1).continuousOn
      refine ⟨fun r ↦ √r * Real.besselI 1 (s * r), hGs, fun r hr ↦ ?_, ?_⟩
      · dsimp only
        rw [← abelP1_sinh s r]
        have heq : ∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.sin θ * (sinhContinuousMap s) (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) =
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * Real.sinh (s * (r * Real.sin θ)) := by
          refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
          change Real.sin θ * Real.sinh (s * (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)).1) =
            Real.sin θ * Real.sinh (s * (r * Real.sin θ))
          rw [Set.projIcc_of_mem zero_le_two (r_mul_sin_mem_Icc02 hr hθ)]
        simp only [abelP1_def, heq]
      · have hpair : WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ
            (clamp02 (fun r ↦ √r * Real.besselI 1 (s * r)) hGs),
            BoundedContinuousFunction.toLp 2 μ02 ℝ
              (clamp02 (fun r ↦ √r * Real.besselI 1 (s * r)) hGs)) =
            radialEigenPsiLp s - radialEigenPsiLp (-s) := by
          refine WithLp.ofLp_injective 2 (Prod.ext (Lp.ext ?_) (Lp.ext ?_))
          · filter_upwards [clamp02_toLp_ae (fun r ↦ √r * Real.besselI 1 (s * r)) hGs,
              Lp.coeFn_sub (radialEigenPsiLp s).fst (radialEigenPsiLp (-s)).fst,
              radialEigenPsiLp_fst_ae s, radialEigenPsiLp_fst_ae (-s)]
              with r h1 hsub hf1 hf2
            have hfst : (radialEigenPsiLp s - radialEigenPsiLp (-s)).ofLp.1 =
                (radialEigenPsiLp s).fst - (radialEigenPsiLp (-s)).fst := rfl
            rw [hfst, h1, hsub, Pi.sub_apply, hf1, hf2, (abelP1_diff_radialEigenPsi s r).1]
          · filter_upwards [clamp02_toLp_ae (fun r ↦ √r * Real.besselI 1 (s * r)) hGs,
              Lp.coeFn_sub (radialEigenPsiLp s).snd (radialEigenPsiLp (-s)).snd,
              radialEigenPsiLp_snd_ae s, radialEigenPsiLp_snd_ae (-s)]
              with r h1 hsub hs1 hs2
            have hsnd : (radialEigenPsiLp s - radialEigenPsiLp (-s)).ofLp.2 =
                (radialEigenPsiLp s).snd - (radialEigenPsiLp (-s)).snd := rfl
            rw [hsnd, h1, hsub, Pi.sub_apply, hs1, hs2, (abelP1_diff_radialEigenPsi s r).2]
        rw [hpair]
        exact sub_mem (Submodule.subset_span ⟨s, rfl⟩) (Submodule.subset_span ⟨-s, rfl⟩)
    · refine ⟨fun _ ↦ 0, continuousOn_const, fun r _ ↦ by simp [abelP1_def], ?_⟩
      rw [toLp_eq_zero_of_eq_on_Icc continuousOn_const fun _ _ ↦ rfl]
      exact Submodule.zero_mem _
    · rintro u v _ _ ⟨Gu, hGu, hu_eq, hu_mem⟩ ⟨Gv, hGv, hv_eq, hv_mem⟩
      refine ⟨fun r ↦ Gu r + Gv r, hGu.add hGv, fun r hr ↦ ?_, ?_⟩
      · dsimp only
        rw [hu_eq r hr, hv_eq r hr, ← mul_add]
        congr 1; simp only [abelP1_def, ContinuousMap.add_apply]
        have hint : ∀ (g : C(Set.Icc (0 : ℝ) 2, ℝ)),
            IntervalIntegrable
              (fun θ ↦ Real.sin θ * g (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))
              volume 0 (Real.pi / 2) := fun g ↦
          (Real.continuous_sin.mul (g.continuous.comp (continuous_projIcc.comp
            (continuous_const.mul Real.continuous_sin)))).intervalIntegrable _ _
        simp_rw [mul_add]
        rw [← mul_add, ← intervalIntegral.integral_add (hint u) (hint v)]
      · rw [toLp_clamp02_add hGu hGv]; exact pair_add_mem_span hu_mem hv_mem
    · rintro c u _ ⟨Gu, hGu, hu_eq, hu_mem⟩
      refine ⟨fun r ↦ c * Gu r, continuousOn_const.mul hGu, fun r hr ↦ ?_, ?_⟩
      · dsimp only
        rw [hu_eq r hr]
        simp only [abelP1_def, ContinuousMap.smul_apply, smul_eq_mul]
        have hcongr :
            (fun θ ↦ Real.sin θ * (c * u (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))) =
            fun θ ↦ c * (Real.sin θ * u (Set.projIcc 0 2 zero_le_two (r * Real.sin θ))) := by
          ext θ; ring
        rw [hcongr, intervalIntegral.integral_const_mul]; ring
      · rw [toLp_clamp02_smul c hGu]; exact pair_smul_mem_span c hu_mem
  obtain ⟨G, hG, hGeq, hGmem⟩ := hmem p hp
  have hG_cont : ContinuousOn
      (fun r ↦ √r * abelP1 (fun y ↦ p (Set.projIcc 0 2 zero_le_two y)) r) (Set.Icc (0 : ℝ) 2) :=
    hG.congr fun r hr ↦ (hGeq r hr).symm
  refine ⟨hG_cont, ?_⟩
  simpa [toLp_clamp02_congr hG_cont hG fun r hr ↦ (hGeq r hr).symm] using hGmem

private lemma exists_poly_approx_zero_cutoff (g : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ[X], ContinuousOn (fun r ↦ √r * (r * Q.eval r)) (Set.Icc (0 : ℝ) 2) ∧
      ‖BoundedContinuousFunction.toLp 2 μ02 ℝ
          (clamp02 (fun r ↦ √r * (r * Q.eval r))
            ((Real.continuous_sqrt.mul (continuous_id.mul Q.continuous)).continuousOn)) -
        BoundedContinuousFunction.toLp 2 μ02 ℝ g‖ < ε := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ : ∃ M > 0, ∀ x : ℝ, |g x| ≤ M := by
    obtain ⟨M, hM⟩ := g.isBounded_range.exists_pos_norm_le
    exact ⟨M, hM.1, fun x ↦ hM.2 (g x) ⟨x, rfl⟩⟩
  let δ := min (ε ^ 2 / (64 * M₀ ^ 2)) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ2 : 2 * δ ≤ 1 := by linarith [min_le_right (ε ^ 2 / (64 * M₀ ^ 2)) (1 / 2 : ℝ)]
  let χ : ℝ → ℝ := fun r ↦ max 0 (min 1 ((r - δ) / δ))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))
  have hχ_01 : ∀ r, χ r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_zero : ∀ r ≤ δ, χ r = 0 := fun r hr ↦ by
    have hle0 : (r - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    dsimp only [χ]; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  have hχ_one : ∀ r, 2 * δ ≤ r → χ r = 1 := fun r hr ↦ by
    have hge1 : 1 ≤ (r - δ) / δ := by rw [le_div_iff₀ hδ]; linarith
    dsimp only [χ]; rw [min_eq_left hge1, max_eq_right zero_le_one]
  let h : ℝ → ℝ := fun r ↦ if r ≤ δ then 0 else χ r * g r / (r * √r)
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 2) := by
    have hh_eq : ∀ r : ℝ, h r = if r ≤ δ / 2 then 0 else χ r * g r / (r * √r) := fun r ↦ by
      by_cases hr : r ≤ δ
      · have h0 : χ r = 0 := hχ_zero r hr
        dsimp only [h]; split_ifs <;> simp [h0]
      · have hnot : ¬(r ≤ δ / 2) := by linarith
        dsimp only [h]; simp [hr, hnot]
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show (Set.Icc (0 : ℝ) 2).domRestrict h = (Set.Icc (0 : ℝ) 2).domRestrict
        (fun r ↦ if r ≤ δ / 2 then 0 else χ r * g r / (r * √r)) from funext fun x ↦ hh_eq x.1]
    rw [continuous_iff_continuousAt]
    intro ⟨r, hr⟩
    by_cases hrd : r < δ
    · have hconst : ContinuousAt (fun _ : Set.Icc (0 : ℝ) 2 ↦ (0 : ℝ)) ⟨r, hr⟩ :=
        continuousAt_const
      refine hconst.congr ?_
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hrd]
        with x (hx : x.1 < δ)
      dsimp only [Set.domRestrict_apply]
      split_ifs
      · rfl
      · simp [hχ_zero x.1 hx.le]
    · have hrpos : 0 < r := by linarith [not_lt.mp hrd, hδ]
      let f_pos : Set.Icc (0 : ℝ) 2 → ℝ := fun x ↦ χ x.1 * g x.1 / (x.1 * √x.1)
      have hquot : ContinuousAt f_pos ⟨r, hr⟩ :=
        ((hχ_cont.comp continuous_subtype_val).continuousAt.mul
          (g.continuous.comp continuous_subtype_val).continuousAt).div
          ((continuous_subtype_val.mul (Real.continuous_sqrt.comp
            continuous_subtype_val)).continuousAt)
          (by positivity)
      refine hquot.congr ?_
      have hdr2 : δ / 2 < r := by linarith [not_lt.mp hrd, hδ]
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hdr2]
        with x (hx : δ / 2 < x.1)
      change χ x.1 * g x.1 / (x.1 * √x.1) =
        if x.1 ≤ δ / 2 then 0 else χ x.1 * g x.1 / (x.1 * √x.1)
      simp [not_le.mpr hx]
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn 0 2 h hh_cont (ε / (8 * √2))
    (by positivity)
  have hQ_cont : ContinuousOn (fun r ↦ √r * (r * Q.eval r)) (Set.Icc (0 : ℝ) 2) :=
    (Real.continuous_sqrt.mul (continuous_id.mul Q.continuous)).continuousOn
  refine ⟨Q, hQ_cont, ?_⟩
  let fCut : ℝ → ℝ := fun r ↦ χ r * g r
  have hfCut_cont : ContinuousOn fCut (Set.Icc (0 : ℝ) 2) :=
    (hχ_cont.mul g.continuous).continuousOn
  have h1 : ‖BoundedContinuousFunction.toLp 2 μ02 ℝ
        (clamp02 (fun r ↦ √r * (r * Q.eval r)) hQ_cont) -
      BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 fCut hfCut_cont)‖ < ε / 2 := by
    rw [← toLp_clamp02_sub hQ_cont hfCut_cont]
    have hbnd : ∀ r ∈ Set.Icc (0 : ℝ) 2, |√r * (r * Q.eval r) - fCut r| ≤
        (2 * √2) * (ε / (8 * √2)) := fun r hr ↦ by
      have hmul_eq : fCut r = √r * (r * h r) := by
        dsimp only [fCut, h]
        split_ifs with hrd
        · rw [hχ_zero r hrd]; ring
        · have hrp : 0 < r := by linarith
          have hsq : √r ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
          field_simp [hrp.ne', hsq]
      rw [hmul_eq, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r),
        abs_of_nonneg hr.1]
      have hsr : √r ≤ √2 := Real.sqrt_le_sqrt hr.2
      have hq : |Q.eval r - h r| ≤ ε / (8 * √2) := (hQ r hr).le
      calc √r * (r * |Q.eval r - h r|)
          ≤ √2 * (2 * (ε / (8 * √2))) :=
            mul_le_mul hsr (mul_le_mul hr.2 hq (abs_nonneg _) (by positivity))
              (mul_nonneg hr.1 (abs_nonneg _)) (Real.sqrt_nonneg _)
        _ = (2 * √2) * (ε / (8 * √2)) := by ring
    refine (norm_toLp_clamp02_le (hQ_cont.sub hfCut_cont) (by positivity) hbnd).trans_lt ?_
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hgt1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hcalc : √2 * ((2 * √2) * (ε / (8 * √2))) = ε / (2 * √2) := by
      calc √2 * ((2 * √2) * (ε / (8 * √2))) = (√2 * √2) * (2 * ε) / (8 * √2) := by ring
        _ = 2 * (2 * ε) / (8 * √2) := by rw [hsq2]
        _ = ε / (2 * √2) := by field_simp [hs2]; ring
    rw [hcalc]
    exact div_lt_div_of_pos_left hε zero_lt_two (by linarith)
  have h2 : ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 fCut hfCut_cont) -
      BoundedContinuousFunction.toLp 2 μ02 ℝ g‖ < ε / 2 := by
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [← real_inner_self_eq_norm_sq]
    have hinner_eq : ⟪BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 fCut hfCut_cont) -
        BoundedContinuousFunction.toLp 2 μ02 ℝ g,
        BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 fCut hfCut_cont) -
        BoundedContinuousFunction.toLp 2 μ02 ℝ g⟫_ℝ =
        ∫ r in Set.Ioo (0 : ℝ) 2, (fCut r - g r) ^ 2 := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 fCut hfCut_cont))
          (BoundedContinuousFunction.toLp 2 μ02 ℝ g),
        clamp02_toLp_ae fCut hfCut_cont,
        BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ02) (𝕜 := ℝ) g]
        with r hsub hfc hgcoe
      rw [hsub, Pi.sub_apply, hfc, hgcoe, RCLike.inner_apply, conj_trivial, sq]
    rw [hinner_eq]
    have hint_diff : IntegrableOn (fun r ↦ (fCut r - g r) ^ 2) (Set.Ioo (0 : ℝ) 2) volume :=
      (((hfCut_cont.sub g.continuous.continuousOn).pow 2).integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hint_ind : IntegrableOn
        (fun r ↦ (Set.Ioo (0 : ℝ) (2 * δ)).indicator (fun _ ↦ 4 * M₀ ^ 2) r)
        (Set.Ioo (0 : ℝ) 2) volume :=
      (integrableOn_const (hs := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).indicator measurableSet_Ioo
    have h_le : ∀ r ∈ Set.Ioo (0 : ℝ) 2,
        (fCut r - g r) ^ 2 ≤ (Set.Ioo (0 : ℝ) (2 * δ)).indicator (fun _ ↦ 4 * M₀ ^ 2) r := by
      intro r hr
      by_cases hr2 : r < 2 * δ
      · rw [Set.indicator_of_mem (⟨hr.1, hr2⟩ : r ∈ Set.Ioo (0 : ℝ) (2 * δ))]
        have h1 : |fCut r - g r| ≤ 2 * M₀ := by
          calc |χ r * g r - g r| ≤ |χ r| * |g r| + |g r| := by
                simpa [abs_mul] using abs_sub (χ r * g r) (g r)
            _ ≤ 1 * M₀ + M₀ := by
                gcongr
                · rw [abs_of_nonneg (hχ_01 r).1]; exact (hχ_01 r).2
                · exact hM₀ r
                · exact hM₀ r
            _ = 2 * M₀ := by ring
        calc (fCut r - g r) ^ 2 = |fCut r - g r| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * M₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * M₀ ^ 2 := by ring
      · rw [Set.indicator_of_notMem (fun (hmem : r ∈ Set.Ioo (0 : ℝ) (2 * δ)) ↦ hr2 hmem.2)]
        have h1 : χ r = 1 := hχ_one r (not_lt.mp hr2)
        simp [fCut, h1]
    have hmono := setIntegral_mono_on hint_diff hint_ind measurableSet_Ioo h_le
    rw [setIntegral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real_def,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (by linarith)),
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)] at hmono
    have hlt : 2 * δ * (4 * M₀ ^ 2) < (ε / 2) ^ 2 := by
      have hle1 : δ ≤ ε ^ 2 / (64 * M₀ ^ 2) := min_le_left _ _
      have h_le2 : 2 * δ * (4 * M₀ ^ 2) ≤ ε ^ 2 / 8 := by
        calc 2 * δ * (4 * M₀ ^ 2) = 8 * M₀ ^ 2 * δ := by ring
          _ ≤ 8 * M₀ ^ 2 * (ε ^ 2 / (64 * M₀ ^ 2)) := by gcongr
          _ = ε ^ 2 / 8 := by field_simp [hM₀_pos.ne']; ring
      linarith [sq_pos_of_pos hε]
    exact hmono.trans_lt hlt
  calc ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 (fun r ↦ √r * (r * Q.eval r)) hQ_cont) -
        BoundedContinuousFunction.toLp 2 μ02 ℝ g‖
      ≤ ‖BoundedContinuousFunction.toLp 2 μ02 ℝ
            (clamp02 (fun r ↦ √r * (r * Q.eval r)) hQ_cont) -
          BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 fCut hfCut_cont)‖ +
        ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 fCut hfCut_cont) -
          BoundedContinuousFunction.toLp 2 μ02 ℝ g‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma contDiff_mul_eval (Q : ℝ[X]) : ContDiff ℝ 1 (fun r : ℝ ↦ r * Q.eval r) :=
  contDiff_id.mul (by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using Q.contDiff_aeval (R := ℝ) (𝕜 := ℝ) 1)

private lemma abel_approx_lp_lt {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc (0 : ℝ) 2))
    {Q : ℝ[X]} {g : ℝ →ᵇ ℝ} {target p : C(Set.Icc (0 : ℝ) 2, ℝ)} {ε : ℝ}
    (hp_norm : ‖p - target‖ < ε / 4)
    (hQ : ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 (fun r ↦ √r * (r * Q.eval r))
        ((Real.continuous_sqrt.mul (continuous_id.mul Q.continuous)).continuousOn)) -
      BoundedContinuousFunction.toLp 2 μ02 ℝ g‖ < ε / 2)
    (habel_diff : ∀ r ∈ Set.Icc (0 : ℝ) 2, |F r - √r * (r * Q.eval r)| ≤ √2 * ‖p - target‖) :
    ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF) -
      BoundedContinuousFunction.toLp 2 μ02 ℝ g‖ < ε := by
  have hQ_cont : ContinuousOn (fun r ↦ √r * (r * Q.eval r)) (Set.Icc (0 : ℝ) 2) :=
    (Real.continuous_sqrt.mul (continuous_id.mul Q.continuous)).continuousOn
  have hdiff_lp : ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF) -
      BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 (fun r ↦ √r * (r * Q.eval r)) hQ_cont)‖ <
      ε / 2 := by
    rw [← toLp_clamp02_sub hF hQ_cont]
    refine (norm_toLp_clamp02_le (hF.sub hQ_cont) (by positivity) habel_diff).trans_lt ?_
    calc √2 * (√2 * ‖p - target‖) = 2 * ‖p - target‖ := by
          rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
      _ < 2 * (ε / 4) := by gcongr
      _ = ε / 2 := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

private lemma exists_coshSpan_approx_zero_cutoff (g : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Icc (0 : ℝ) 2)),
      WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF),
        -BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF)) ∈
        Submodule.span ℝ (Set.range radialEigenPsiLp) ∧
      ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF) -
        BoundedContinuousFunction.toLp 2 μ02 ℝ g‖ < ε := by
  obtain ⟨Q, _, hQ⟩ := exists_poly_approx_zero_cutoff g (half_pos hε)
  let h0 : ℝ → ℝ := fun r ↦ r * Q.eval r
  have hh0_c1 : ContDiff ℝ 1 h0 := contDiff_mul_eval Q
  let invh0 : ℝ → ℝ := abelP0Inv h0
  let target : C(Set.Icc (0 : ℝ) 2, ℝ) :=
    ⟨fun r ↦ invh0 r.1, (continuous_abelP0Inv hh0_c1).comp continuous_subtype_val⟩
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp (dense_coshSpanIcc02 target)
    (ε / 4) (by positivity)
  have hp_norm : ‖p - target‖ < ε / 4 := by rw [← dist_eq_norm, dist_comm]; exact hp_dist
  obtain ⟨hF_cont, hF_mem⟩ := continuous_abelP0_mem_span p hp_mem
  refine ⟨_, hF_cont, hF_mem, abel_approx_lp_lt hF_cont hp_norm hQ fun r hr ↦ ?_⟩
  have hcongr_invh0 : abelP0 invh0 r =
      abelP0 (fun y ↦ target (Set.projIcc 0 2 zero_le_two y)) r := by
    simp only [abelP0_def]; congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    simp [target, Set.projIcc_of_mem zero_le_two (r_mul_sin_mem_Icc02 hr hθ)]
  have hinv : abelP0 invh0 r = r * Q.eval r := abelP0_abelP0Inv hh0_c1 r
  rw [← hinv, hcongr_invh0, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
  have hab : |abelP0 (fun y ↦ p (Set.projIcc 0 2 zero_le_two y)) r -
        abelP0 (fun y ↦ target (Set.projIcc 0 2 zero_le_two y)) r| ≤ ‖p - target‖ := by
    simp only [abelP0_def, ← mul_sub]
    have hci : ∀ (q : C(Set.Icc (0 : ℝ) 2, ℝ)),
        IntervalIntegrable (fun θ ↦ q (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))
          volume 0 (Real.pi / 2) := fun q ↦
      (q.continuous.comp (continuous_projIcc.comp
        (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hci p) (hci target), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi), ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := Real.pi / 2)
      (f := fun θ ↦ p (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) -
        target (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))
      (C := ‖p - target‖) fun θ _ ↦ by
      rw [Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (p - target) _
    rw [sub_zero, abs_of_nonneg Real.pi_div_two_pos.le] at hle
    calc (2 / Real.pi) * ‖∫ θ in (0 : ℝ)..(Real.pi / 2),
            (p (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) -
              target (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))‖
        ≤ (2 / Real.pi) * (‖p - target‖ * (Real.pi / 2)) := by gcongr
      _ = ‖p - target‖ := by field_simp [Real.pi_ne_zero]
  exact mul_le_mul (Real.sqrt_le_sqrt hr.2) hab (abs_nonneg _) (Real.sqrt_nonneg _)

private lemma exists_sinhSpan_approx_zero_cutoff (g : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ → ℝ) (hG : ContinuousOn G (Set.Icc (0 : ℝ) 2)),
      WithLp.toLp 2 (BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG),
        BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG)) ∈
        Submodule.span ℝ (Set.range radialEigenPsiLp) ∧
      ‖BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG) -
        BoundedContinuousFunction.toLp 2 μ02 ℝ g‖ < ε := by
  obtain ⟨Q, _, hQ⟩ := exists_poly_approx_zero_cutoff g (half_pos hε)
  let h0 : ℝ → ℝ := fun r ↦ r * Q.eval r
  have hh0_c1 : ContDiff ℝ 1 h0 := contDiff_mul_eval Q
  have hh0_0 : h0 0 = 0 := by simp [h0]
  let invh1 : ℝ → ℝ := abelP1Inv h0
  let target : C(Set.Icc (0 : ℝ) 2, ℝ) :=
    ⟨fun r ↦ invh1 r.1,
      (continuous_abelP1Inv_of_eq_zero hh0_c1 hh0_0).comp continuous_subtype_val⟩
  have htarget0 : target ∈ closure (sinhSpanIcc02 : Set C(Set.Icc (0 : ℝ) 2, ℝ)) := by
    rw [closure_sinhSpanIcc02]
    change invh1 0 = 0
    simp [invh1, abelP1Inv_def]
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp htarget0 (ε / 4) (by positivity)
  have hp_norm : ‖p - target‖ < ε / 4 := by rw [← dist_eq_norm, dist_comm]; exact hp_dist
  obtain ⟨hG_cont, hG_mem⟩ := continuous_abelP1_mem_span p hp_mem
  refine ⟨_, hG_cont, hG_mem, abel_approx_lp_lt hG_cont hp_norm hQ fun r hr ↦ ?_⟩
  have hcongr_invh1 : abelP1 invh1 r =
      abelP1 (fun y ↦ target (Set.projIcc 0 2 zero_le_two y)) r := by
    simp only [abelP1_def]; congr 1
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    simp [target, Set.projIcc_of_mem zero_le_two (r_mul_sin_mem_Icc02 hr hθ)]
  have hinv : abelP1 invh1 r = r * Q.eval r := abelP1_abelP1Inv hh0_c1 hh0_0 r
  rw [← hinv, hcongr_invh1, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
  have hab : |abelP1 (fun y ↦ p (Set.projIcc 0 2 zero_le_two y)) r -
        abelP1 (fun y ↦ target (Set.projIcc 0 2 zero_le_two y)) r| ≤ ‖p - target‖ := by
    simp only [abelP1_def, ← mul_sub]
    have hci : ∀ (q : C(Set.Icc (0 : ℝ) 2, ℝ)),
        IntervalIntegrable
          (fun θ ↦ Real.sin θ * q (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))
          volume 0 (Real.pi / 2) := fun q ↦
      (Real.continuous_sin.mul (q.continuous.comp (continuous_projIcc.comp
        (continuous_const.mul Real.continuous_sin)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hci p) (hci target), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi), ← Real.norm_eq_abs]
    have hcongr2 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin θ * p (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) -
          Real.sin θ * target (Set.projIcc 0 2 zero_le_two (r * Real.sin θ))) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ * (p (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) -
            target (Set.projIcc 0 2 zero_le_two (r * Real.sin θ))) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [hcongr2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := Real.pi / 2)
      (f := fun θ ↦ Real.sin θ * (p (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) -
        target (Set.projIcc 0 2 zero_le_two (r * Real.sin θ))))
      (C := ‖p - target‖) fun θ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one θ) (ContinuousMap.norm_coe_le_norm (p - target) _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [sub_zero, abs_of_nonneg Real.pi_div_two_pos.le] at hle
    calc (2 / Real.pi) * ‖∫ θ in (0 : ℝ)..(Real.pi / 2),
            Real.sin θ * (p (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)) -
              target (Set.projIcc 0 2 zero_le_two (r * Real.sin θ)))‖
        ≤ (2 / Real.pi) * (‖p - target‖ * (Real.pi / 2)) := by gcongr
      _ = ‖p - target‖ := by field_simp [Real.pi_ne_zero]
  exact mul_le_mul (Real.sqrt_le_sqrt hr.2) hab (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Density of $\mathrm{span}\{\Psi_s \mid s \in \mathbb{R}\}$ in `L2RiemannPair`
(`lem:HS`, `eq:inverse`). -/
theorem dense_span_radialEigenPsiLp :
    Dense (Submodule.span ℝ (Set.range radialEigenPsiLp) : Set L2RiemannPair) := by
  rw [Metric.dense_iff]
  intro w ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨g₁, hg₁⟩ := (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (𝕜 := ℝ) (μ := μ02)
    (p := 2) (by norm_num)).exists_dist_lt ((1 / 2 : ℝ) • (w.fst - w.snd)) hε4
  obtain ⟨g₂, hg₂⟩ := (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (𝕜 := ℝ) (μ := μ02)
    (p := 2) (by norm_num)).exists_dist_lt ((1 / 2 : ℝ) • (w.fst + w.snd)) hε4
  obtain ⟨F, hF, hF_mem, hF_dist⟩ := exists_coshSpan_approx_zero_cutoff g₁ hε4
  obtain ⟨G, hG, hG_mem, hG_dist⟩ := exists_sinhSpan_approx_zero_cutoff g₂ hε4
  let u₀ : L2Riemann := BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 F hF)
  let v₀ : L2Riemann := BoundedContinuousFunction.toLp 2 μ02 ℝ (clamp02 G hG)
  let z : L2RiemannPair := WithLp.toLp 2 (u₀, -u₀) + WithLp.toLp 2 (v₀, v₀)
  refine ⟨z, ?_, add_mem hF_mem hG_mem⟩
  have hz_eq : z = WithLp.toLp 2 (u₀ + v₀, v₀ - u₀) := by
    refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    change -u₀ + v₀ = v₀ - u₀
    rw [sub_eq_add_neg, add_comm]
  have hu : ‖u₀ - (1 / 2 : ℝ) • (w.fst - w.snd)‖ < ε / 2 := by
    rw [dist_comm, dist_eq_norm] at hg₁
    calc ‖u₀ - (1 / 2 : ℝ) • (w.fst - w.snd)‖
        ≤ ‖u₀ - BoundedContinuousFunction.toLp 2 μ02 ℝ g₁‖ +
          ‖BoundedContinuousFunction.toLp 2 μ02 ℝ g₁ - (1 / 2 : ℝ) • (w.fst - w.snd)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hF_dist hg₁
      _ = ε / 2 := by ring
  have hv : ‖v₀ - (1 / 2 : ℝ) • (w.fst + w.snd)‖ < ε / 2 := by
    rw [dist_comm, dist_eq_norm] at hg₂
    calc ‖v₀ - (1 / 2 : ℝ) • (w.fst + w.snd)‖
        ≤ ‖v₀ - BoundedContinuousFunction.toLp 2 μ02 ℝ g₂‖ +
          ‖BoundedContinuousFunction.toLp 2 μ02 ℝ g₂ - (1 / 2 : ℝ) • (w.fst + w.snd)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add hG_dist hg₂
      _ = ε / 2 := by ring
  rw [Metric.mem_ball, dist_eq_norm, hz_eq]
  have hdiff_fst : (WithLp.toLp 2 (u₀ + v₀, v₀ - u₀) - w).fst =
      (u₀ - (1 / 2 : ℝ) • (w.fst - w.snd)) + (v₀ - (1 / 2 : ℝ) • (w.fst + w.snd)) := by
    change u₀ + v₀ - w.fst = _
    module
  have hdiff_snd : (WithLp.toLp 2 (u₀ + v₀, v₀ - u₀) - w).snd =
      (v₀ - (1 / 2 : ℝ) • (w.fst + w.snd)) - (u₀ - (1 / 2 : ℝ) • (w.fst - w.snd)) := by
    change v₀ - u₀ - w.snd = _
    module
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, hdiff_fst, hdiff_snd]
  have hpar : ‖(u₀ - (1 / 2 : ℝ) • (w.fst - w.snd)) + (v₀ - (1 / 2 : ℝ) • (w.fst + w.snd))‖ ^ 2 +
      ‖(v₀ - (1 / 2 : ℝ) • (w.fst + w.snd)) - (u₀ - (1 / 2 : ℝ) • (w.fst - w.snd))‖ ^ 2 =
      2 * (‖u₀ - (1 / 2 : ℝ) • (w.fst - w.snd)‖ ^ 2 +
        ‖v₀ - (1 / 2 : ℝ) • (w.fst + w.snd)‖ ^ 2) := by
    have h := parallelogram_law_with_norm ℝ (v₀ - (1 / 2 : ℝ) • (w.fst + w.snd))
      (u₀ - (1 / 2 : ℝ) • (w.fst - w.snd))
    rw [add_comm (v₀ - (1 / 2 : ℝ) • (w.fst + w.snd))
      (u₀ - (1 / 2 : ℝ) • (w.fst - w.snd))] at h
    linarith
  rw [hpar]
  have hu2 : ‖u₀ - (1 / 2 : ℝ) • (w.fst - w.snd)‖ ^ 2 < (ε / 2) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (u₀ - (1 / 2 : ℝ) • (w.fst - w.snd))]) hu
  have hv2 : ‖v₀ - (1 / 2 : ℝ) • (w.fst + w.snd)‖ ^ 2 < (ε / 2) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (v₀ - (1 / 2 : ℝ) • (w.fst + w.snd))]) hv
  nlinarith

/-- Group composition law $\mathcal{T}_\mu \circ \mathcal{T}_\lambda =
\mathcal{T}_{\lambda + \mu}$ on `L2RiemannPair` (`lem:HS`, `eq:inverse`). -/
theorem backstepTransform_comp (mu lam : ℝ) :
    (backstepTransform mu).comp (backstepTransform lam) = backstepTransform (lam + mu) := by
  have heq : Set.EqOn ((backstepTransform mu).comp (backstepTransform lam))
      (backstepTransform (lam + mu)) (Submodule.span ℝ (Set.range radialEigenPsiLp)) := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by simp only [map_add, hu, hv])
      (fun c u _ hu ↦ by simp only [map_smul, hu]) hx
    rintro _ ⟨s, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, backstepTransform_radialEigenPsiLp, add_assoc]
  have heq_clos : Set.EqOn ((backstepTransform mu).comp (backstepTransform lam))
      (backstepTransform (lam + mu))
      (closure (Submodule.span ℝ (Set.range radialEigenPsiLp) : Set L2RiemannPair)) :=
    heq.closure (((backstepTransform mu).comp (backstepTransform lam)).continuous)
      ((backstepTransform (lam + mu)).continuous)
  ext1 x
  exact heq_clos (by rw [dense_span_radialEigenPsiLp.closure_eq]; trivial)

/-- Identity law $\mathcal{T}_0 = I$ on `L2RiemannPair`. -/
@[simp] theorem backstepTransform_zero :
    backstepTransform 0 = ContinuousLinearMap.id ℝ L2RiemannPair := by
  have heq : Set.EqOn (backstepTransform 0) (ContinuousLinearMap.id ℝ L2RiemannPair)
      (Submodule.span ℝ (Set.range radialEigenPsiLp)) := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by simp only [map_add, hu, hv])
      (fun c u _ hu ↦ by simp only [map_smul, hu]) hx
    rintro _ ⟨s, rfl⟩
    simp [backstepTransform_radialEigenPsiLp]
  have heq_clos : Set.EqOn (backstepTransform 0) (ContinuousLinearMap.id ℝ L2RiemannPair)
      (closure (Submodule.span ℝ (Set.range radialEigenPsiLp) : Set L2RiemannPair)) :=
    heq.closure ((backstepTransform 0).continuous)
      ((ContinuousLinearMap.id ℝ L2RiemannPair).continuous)
  ext1 x
  exact heq_clos (by rw [dense_span_radialEigenPsiLp.closure_eq]; trivial)

/-- Left inverse $\mathcal{T}_{-\lambda} \circ \mathcal{T}_\lambda = I$ on `L2RiemannPair`
(`lem:HS`, \eqref{eq:inverse}). -/
theorem backstepTransform_neg_comp (lam : ℝ) :
    (backstepTransform (-lam)).comp (backstepTransform lam) = 1 := by
  rw [backstepTransform_comp, add_neg_cancel, backstepTransform_zero]
  rfl

/-- Right inverse $\mathcal{T}_\lambda \circ \mathcal{T}_{-\lambda} = I$ on `L2RiemannPair`
(`lem:HS`, \eqref{eq:inverse}). -/
theorem backstepTransform_comp_neg (lam : ℝ) :
    (backstepTransform lam).comp (backstepTransform (-lam)) = 1 := by
  rw [backstepTransform_comp, neg_add_cancel, backstepTransform_zero]
  rfl

/-- Bounded linear equivalence $\mathcal{T}_\lambda : L^2(0, 2)^2 \simeq_L L^2(0, 2)^2$
(`lem:HS`, \eqref{eq:inverse}). -/
def backstepTransformEquiv (lam : ℝ) : L2RiemannPair ≃L[ℝ] L2RiemannPair :=
  ContinuousLinearEquiv.equivOfInverse' (backstepTransform lam) (backstepTransform (-lam))
    (by rw [backstepTransform_comp_neg]; rfl)
    (by rw [backstepTransform_neg_comp]; rfl)

@[simp] theorem backstepTransformEquiv_apply (lam : ℝ) (p : L2RiemannPair) :
    backstepTransformEquiv lam p = backstepTransform lam p := by
  unfold backstepTransformEquiv; rfl

/-- Explicit inverse formula $\mathcal{T}_\lambda^{-1} = \mathcal{T}_{-\lambda}$
(`lem:HS`, \eqref{eq:inverse}). -/
@[simp] theorem backstepTransformEquiv_symm (lam : ℝ) :
    (backstepTransformEquiv lam).symm = backstepTransformEquiv (-lam) := by
  ext p
  change backstepTransform (-lam) p = backstepTransform (-lam) p
  rfl

/-- Condition number lower bound $1 \le M_\lambda =
\|\mathcal{T}_\lambda\|\,\|\mathcal{T}_{-\lambda}\|$ of Lemma `lem:HS`. -/
theorem one_le_backstepCondConst (lam : ℝ) : 1 ≤ backstepCondConst lam := by
  have h1 : (1 : ℝ) ≤ ‖(1 : L2RiemannPair →L[ℝ] L2RiemannPair)‖ := by
    have hpos : 0 < ‖radialEigenPsiLp 0‖ := by
      rw [norm_pos_iff]
      intro h0
      have hae : ((radialEigenPsiLp 0).fst : ℝ → ℝ) =ᵐ[μ02] ((0 : L2RiemannPair).fst : ℝ → ℝ) :=
        Lp.ext_iff.mp (congrArg WithLp.fst h0)
      have hmem : ∀ᵐ r ∂μ02, (radialEigenPsi 0 r).1 = 0 := by
        filter_upwards [radialEigenPsiLp_fst_ae 0, hae, Lp.coeFn_zero ℝ 2 μ02] with r hr1 hr2 hz
        change ((0 : L2RiemannPair).fst : ℝ → ℝ) r = 0 at hz
        linarith
      have hpos_r : ∀ r ∈ Set.Ioo (0 : ℝ) 2, (radialEigenPsi 0 r).1 ≠ 0 := fun r hr ↦ by
        simp only [radialEigenPsi_def, zero_mul, Real.besselI_zero]
        have hsq : 0 < √r := Real.sqrt_pos.mpr hr.1
        have hne : √r / 2 * (1 + 0) ≠ 0 := by positivity
        simpa using hne
      have hnull : μ02 (Set.Ioo (0 : ℝ) 2) = 0 :=
        measure_mono_null (fun r hr ↦ hpos_r r hr) (ae_iff.mp hmem)
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo] at hnull
      norm_num at hnull
    have hle := ContinuousLinearMap.le_opNorm (1 : L2RiemannPair →L[ℝ] L2RiemannPair)
      (radialEigenPsiLp 0)
    rw [one_apply_eq_self] at hle
    exact le_of_mul_le_mul_right (by simpa using hle) hpos
  calc (1 : ℝ) ≤ ‖(1 : L2RiemannPair →L[ℝ] L2RiemannPair)‖ := h1
    _ = ‖(backstepTransform lam).comp (backstepTransform (-lam))‖ := by
        rw [backstepTransform_comp_neg]
    _ ≤ ‖backstepTransform lam‖ * ‖backstepTransform (-lam)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = backstepCondConst lam := (backstepCondConst_def lam).symm

/-! ### Section 2: Single-Kernel Symmetry and Taylor Expansion (`sec:onekernel`) -/

/-- Kernel rate-reversal symmetries \eqref{eq:symmlam}:
$K^{\eta\eta}_\lambda = K^{\xi\xi}_{-\lambda}$ and
$K^{\eta\xi}_\lambda = K^{\xi\eta}_{-\lambda}$. -/
theorem kernel_symmlam (lam xh yh : ℝ) :
    kernelYY lam xh yh = kernelXX (-lam) xh yh ∧ kernelYX lam xh yh = kernelXY (-lam) xh yh :=
  ⟨kernelYY_eq_kernelXX_neg lam xh yh, kernelYX_eq_kernelXY_neg lam xh yh⟩

/-- Single scalar kernel $a(z, \sigma) := k^{\xi\xi}(z, \sigma)$ of \eqref{eq:scalara}. -/
@[expose] def scalarKernelA (z σ : ℝ) : ℝ := scaledKXX z σ

@[simp] theorem scalarKernelA_def (z σ : ℝ) : scalarKernelA z σ = scaledKXX z σ := rfl

/-- Representation \eqref{eq:scalara} of $K^{\xi\xi}$ via `scalarKernelA`. -/
theorem kernelXX_eq_scalarKernelA (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 ≤ yh) :
    kernelXX lam xh yh = Real.sqrt (yh / xh) / xh * scalarKernelA (lam * xh) (yh / xh) := by
  change (if 0 < xh ∧ 0 ≤ yh then _ else 0) = _
  exact ite_eq_left ⟨hxh, hyh⟩

/-- Scalar reflection formula \eqref{eq:symm} for $K^{\xi\eta}$ via `scalarKernelA`. -/
theorem kernelXY_eq_scalarKernelA (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 ≤ yh) :
    kernelXY lam xh yh = -(Real.sqrt (yh / xh) / xh * scalarKernelA (lam * xh) (-(yh / xh))) :=
  kernelXY_eq_neg_scaledKXX_neg lam hxh hyh

/-- Cubic Taylor truncation \eqref{eq:aseries} of $a(z, \sigma)$:
$\bigl|a(z, \sigma) - \bigl(\frac{z}{2} + \frac{z^2}{4}(\sigma - 1) +
\frac{z^3}{24}(\sigma - 1)(3\sigma - 1)\bigr)\bigr| \le C |z|^4$ uniformly on compact
$|z| \le Z$, $|\sigma| \le S$. -/
theorem scalarKernelA_taylor_bound {Z S : ℝ} (_hZ : 0 ≤ Z) (_hS : 0 ≤ S) :
    ∃ C > 0, ∀ z σ : ℝ, |z| ≤ Z → |σ| ≤ S →
      |scalarKernelA z σ -
          (z / 2 + z ^ 2 / 4 * (σ - 1) + z ^ 3 / 24 * (σ - 1) * (3 * σ - 1))| ≤ C * |z| ^ 4 := by
  let Z1 := max Z 1
  have hZ1 : 0 < Z1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R := 2 * Z1 * Real.exp S
  obtain ⟨C0, hC0_pos, hC0⟩ := polyABCD_rapid_decay_on_Icc (R := R) (S := S) (by positivity)
  have hs2 : Summable (fun m : ℕ ↦ ((m + 4 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := by
    have h := (summable_pow_mul_half_pow 2).comp_injective
      (fun a b (hab : a + 4 = b + 4) ↦ Nat.add_right_cancel hab)
    exact (h.mul_right 16).congr fun m ↦ by rw [Function.comp_apply, pow_add]; ring
  let S4 : ℝ := ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m
  have hS4_nn : 0 ≤ S4 := tsum_nonneg fun m ↦ by positivity
  refine ⟨C0 * (Real.exp S / R) ^ 4 * S4 + 1, by positivity, fun z σ hz hσ ↦ ?_⟩
  have hratio : |z| * (Real.exp S / R) ≤ 1 / 2 := by
    have hz1 : |z| ≤ Z1 := hz.trans (le_max_left _ _)
    calc |z| * (Real.exp S / R) ≤ Z1 * (Real.exp S / R) :=
          mul_le_mul_of_nonneg_right hz1 (by positivity)
      _ = 1 / 2 := by dsimp [R]; field_simp [hZ1.ne', (Real.exp_pos S).ne']
  have hterm_bnd : ∀ m : ℕ, |z ^ m * (polyA (m + 4)).eval σ| ≤
      C0 * (Real.exp S / R) ^ 4 * (((m + 4 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
    rw [abs_mul, abs_pow]
    calc |z| ^ m * |(polyA (m + 4)).eval σ|
        ≤ |z| ^ m * (C0 * ((m + 4 : ℕ) : ℝ) ^ 2 * (Real.exp S / R) ^ (m + 4)) :=
          mul_le_mul_of_nonneg_left (hC0 (m + 4) (by omega) σ hσ).1 (by positivity)
      _ = C0 * (Real.exp S / R) ^ 4 * ((m + 4 : ℕ) : ℝ) ^ 2 *
            (|z| * (Real.exp S / R)) ^ m := by rw [pow_add, mul_pow]; ring
      _ ≤ C0 * (Real.exp S / R) ^ 4 * ((m + 4 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio m) (by positivity)
      _ = C0 * (Real.exp S / R) ^ 4 * (((m + 4 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := by ring
  have hsum_m : Summable (fun m : ℕ ↦ ‖z ^ m * (polyA (m + 4)).eval σ‖) :=
    Summable.of_norm_bounded (hs2.mul_left (C0 * (Real.exp S / R) ^ 4)) fun m ↦ by
      rw [norm_norm, Real.norm_eq_abs]; exact hterm_bnd m
  have hsum_n : Summable (fun n : ℕ ↦ z ^ n * (polyA n).eval σ) :=
    (summable_scaled_terms z σ).1.of_norm
  have hsum1 : Summable (fun n : ℕ ↦ z ^ (n + 1) * (polyA (n + 1)).eval σ) :=
    hsum_n.comp_injective Nat.succ_injective
  have hsum2 : Summable (fun n : ℕ ↦ z ^ (n + 2) * (polyA (n + 2)).eval σ) :=
    hsum1.comp_injective Nat.succ_injective
  have hsum3 : Summable (fun n : ℕ ↦ z ^ (n + 3) * (polyA (n + 3)).eval σ) :=
    hsum2.comp_injective Nat.succ_injective
  have hdiff : scalarKernelA z σ -
      (z / 2 + z ^ 2 / 4 * (σ - 1) + z ^ 3 / 24 * (σ - 1) * (3 * σ - 1)) =
      z ^ 4 * ∑' m : ℕ, z ^ m * (polyA (m + 4)).eval σ := by
    rw [scalarKernelA_def, scaledKXX_def, hsum_n.tsum_eq_zero_add, hsum1.tsum_eq_zero_add,
      hsum2.tsum_eq_zero_add, hsum3.tsum_eq_zero_add]
    simp only [polyA_zero, polyA_one, polyA_two, polyA_three, Polynomial.eval_zero,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, mul_zero, zero_add]
    have hshift : (∑' m : ℕ, z ^ (m + 1 + 1 + 1 + 1) * (polyA (m + 1 + 1 + 1 + 1)).eval σ) =
        z ^ 4 * ∑' m : ℕ, z ^ m * (polyA (m + 4)).eval σ := by
      rw [← tsum_mul_left]
      congr 1; ext m; rw [show m + 1 + 1 + 1 + 1 = m + 4 by omega, pow_add]; ring
    rw [hshift]; ring
  rw [hdiff, abs_mul, abs_pow]
  have htsum_bnd : |∑' m : ℕ, z ^ m * (polyA (m + 4)).eval σ| ≤
      C0 * (Real.exp S / R) ^ 4 * S4 := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsum_m).trans ((hsum_m.tsum_le_tsum
      (fun m ↦ by simpa [Real.norm_eq_abs] using hterm_bnd m)
      (hs2.mul_left _)).trans_eq tsum_mul_left)
  calc |z| ^ 4 * |∑' m : ℕ, z ^ m * (polyA (m + 4)).eval σ|
      ≤ |z| ^ 4 * (C0 * (Real.exp S / R) ^ 4 * S4) :=
        mul_le_mul_of_nonneg_left htsum_bnd (by positivity)
    _ ≤ (C0 * (Real.exp S / R) ^ 4 * S4 + 1) * |z| ^ 4 := by
        nlinarith [pow_nonneg (abs_nonneg z) 4]

/-! ### Section 3: Feedback Gains (`eq:rapidfb`) and `eq:gain1`–`eq:gain2` Erratum -/

/-- Even part $a_e(z, \sigma) = \frac{1}{2}(a(z, \sigma) + a(z, -\sigma))$ of `scalarKernelA`. -/
@[expose] def scalarKernelEven (z σ : ℝ) : ℝ := (scalarKernelA z σ + scalarKernelA z (-σ)) / 2

/-- Odd part $a_o(z, \sigma) = \frac{1}{2}(a(z, \sigma) - a(z, -\sigma))$ of `scalarKernelA`. -/
@[expose] def scalarKernelOdd (z σ : ℝ) : ℝ := (scalarKernelA z σ - scalarKernelA z (-σ)) / 2

@[simp] theorem scalarKernelEven_def (z σ : ℝ) :
    scalarKernelEven z σ = (scalarKernelA z σ + scalarKernelA z (-σ)) / 2 := rfl

@[simp] theorem scalarKernelOdd_def (z σ : ℝ) :
    scalarKernelOdd z σ = (scalarKernelA z σ - scalarKernelA z (-σ)) / 2 := rfl

/-- Repaired velocity feedback gain $g_1^{\lambda,\mathrm{true}}(x)$ matching \eqref{eq:rapidfb}:
$\frac{e^{4\lambda} a_e(2\lambda, \sqrt{x}) - a_e(-2\lambda, \sqrt{x})}{e^{4\lambda} + 1}$. -/
@[expose] def gainVelTrue (lam x : ℝ) : ℝ :=
  (Real.exp (4 * lam) * scalarKernelEven (2 * lam) √x - scalarKernelEven (-2 * lam) √x) /
    (Real.exp (4 * lam) + 1)

/-- Strain gain $g_2^{\lambda,\mathrm{true}}(x)$ matching \eqref{eq:rapidfb}:
$\sqrt{x}\frac{e^{4\lambda} a_o(2\lambda, \sqrt{x}) +
a_o(-2\lambda, \sqrt{x})}{e^{4\lambda}+1}$. -/
@[expose] def gainStrainTrue (lam x : ℝ) : ℝ :=
  √x * (Real.exp (4 * lam) * scalarKernelOdd (2 * lam) √x + scalarKernelOdd (-2 * lam) √x) /
    (Real.exp (4 * lam) + 1)

/-- Trolley kernel integral $I_1 = \int_0^2 (K^{\xi\xi}(2, \hat{y}) \bar{\xi}(\hat{y}) +
K^{\xi\eta}(2, \hat{y}) \bar{\eta}(\hat{y}))\,d\hat{y}$ of \eqref{eq:Idefa}. -/
@[expose] def riemannFeedbackI1 (lam : ℝ) (y v : ℝ → ℝ) : ℝ :=
  ∫ yh in (0 : ℝ)..2,
    kernelXX lam 2 yh * riemannXiBarXhPointwise yh (y yh) (v yh) +
    kernelXY lam 2 yh * riemannEtaBarXhPointwise yh (y yh) (v yh)

/-- Trolley kernel integral $I_2 = \int_0^2 (K^{\eta\xi}(2, \hat{y}) \bar{\xi}(\hat{y}) +
K^{\eta\eta}(2, \hat{y}) \bar{\eta}(\hat{y}))\,d\hat{y}$ of \eqref{eq:Idefa}. -/
@[expose] def riemannFeedbackI2 (lam : ℝ) (y v : ℝ → ℝ) : ℝ :=
  ∫ yh in (0 : ℝ)..2,
    kernelYX lam 2 yh * riemannXiBarXhPointwise yh (y yh) (v yh) +
    kernelYY lam 2 yh * riemannEtaBarXhPointwise yh (y yh) (v yh)

private lemma xFromXh_integral_eq (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ yh in (0 : ℝ)..2, (yh / 2) * f (xFromXh yh) := by
  have hderiv : ∀ yh ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivWithinAt xFromXh (yh / 2) (Set.Ioo (0 : ℝ) 2) yh := fun yh _ ↦ by
    rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
    exact (((hasDerivAt_pow 2 yh).div_const 4).congr_deriv (by ring)).hasDerivWithinAt
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← xFromXh_image_Ioo02,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      xFromXh_injOn_Ioo02 f]
  refine setIntegral_congr_fun measurableSet_Ioo fun yh hyh ↦ ?_
  rw [abs_of_pos (by linarith [hyh.1]), smul_eq_mul]

private lemma integrable_kernel_riemann (lam : ℝ) {y v : ℝ → ℝ}
    (hy : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1))
    {K₁ K₂ : ℝ → ℝ → ℝ} {sk₁ sk₂ : ℝ → ℝ → ℝ}
    (hs1 : ContDiff ℝ 1 (Function.uncurry sk₁)) (hs2 : ContDiff ℝ 1 (Function.uncurry sk₂))
    (hK1 : ∀ yh, 0 ≤ yh → K₁ 2 yh = √(yh / 2) / 2 * sk₁ (lam * 2) (yh / 2))
    (hK2 : ∀ yh, 0 ≤ yh → K₂ 2 yh = √(yh / 2) / 2 * sk₂ (lam * 2) (yh / 2)) :
    IntervalIntegrable (fun yh ↦
        K₁ 2 yh * riemannXiBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)) +
        K₂ 2 yh * riemannEtaBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh))) volume 0 2 := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mpr ?_
  have hc_x : ContinuousOn xFromXh (Set.Icc (0 : ℝ) 2) := by
    rw [show xFromXh = fun ρ : ℝ ↦ ρ ^ 2 / 4 from funext xFromXh_def]
    exact ((continuous_id.pow 2).div_const 4).continuousOn
  have hm_x : Set.MapsTo xFromXh (Set.Icc (0 : ℝ) 2) (Set.Icc (0 : ℝ) 1) := fun ρ hρ ↦ by
    rw [xFromXh_def]
    exact ⟨by positivity, by nlinarith [hρ.1, hρ.2]⟩
  have hyc : ContinuousOn (fun yh ↦ y (xFromXh yh)) (Set.Icc (0 : ℝ) 2) := hy.comp hc_x hm_x
  have hvc : ContinuousOn (fun yh ↦ v (xFromXh yh)) (Set.Icc (0 : ℝ) 2) := hv.comp hc_x hm_x
  have hxi : ContinuousOn (fun yh ↦ riemannXiBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)))
      (Set.Icc (0 : ℝ) 2) := by
    simp_rw [riemannXi_xh]
    exact (Real.continuous_sqrt.continuousOn.div_const 2).mul (hyc.add hvc)
  have heta : ContinuousOn
      (fun yh ↦ riemannEtaBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)))
      (Set.Icc (0 : ℝ) 2) := by
    simp_rw [riemannEta_xh]
    exact (Real.continuous_sqrt.continuousOn.div_const 2).mul (hyc.sub hvc)
  have hk1c : ContinuousOn (K₁ 2) (Set.Icc (0 : ℝ) 2) :=
    (((Real.continuous_sqrt.comp (continuous_id.div_const 2)).div_const 2).mul
      (hs1.continuous.comp
        (continuous_const.prodMk (continuous_id.div_const 2)))).continuousOn.congr
      fun yh hyh ↦ hK1 yh hyh.1
  have hk2c : ContinuousOn (K₂ 2) (Set.Icc (0 : ℝ) 2) :=
    (((Real.continuous_sqrt.comp (continuous_id.div_const 2)).div_const 2).mul
      (hs2.continuous.comp
        (continuous_const.prodMk (continuous_id.div_const 2)))).continuousOn.congr
      fun yh hyh ↦ hK2 yh hyh.1
  exact ((hk1c.mul hxi).add (hk2c.mul heta)).integrableOn_Icc

private lemma kernel_at_two_nonneg (lam : ℝ) {yh : ℝ} (hyh : 0 ≤ yh) :
    kernelXX lam 2 yh = √(yh / 2) / 2 * scaledKXX (lam * 2) (yh / 2) ∧
    kernelXY lam 2 yh = √(yh / 2) / 2 * scaledKXY (lam * 2) (yh / 2) ∧
    kernelYX lam 2 yh = √(yh / 2) / 2 * scaledKYX (lam * 2) (yh / 2) ∧
    kernelYY lam 2 yh = √(yh / 2) / 2 * scaledKYY (lam * 2) (yh / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · change (if 0 < (2 : ℝ) ∧ 0 ≤ yh then _ else 0) = _
    exact ite_eq_left ⟨zero_lt_two, hyh⟩

private lemma kernel_at_two_A (lam : ℝ) {yh : ℝ} (hyh : 0 ≤ yh) :
    kernelXX lam 2 yh = √(yh / 2) / 2 * scalarKernelA (2 * lam) (yh / 2) ∧
    kernelXY lam 2 yh = -(√(yh / 2) / 2 * scalarKernelA (2 * lam) (-(yh / 2))) ∧
    kernelYX lam 2 yh = -(√(yh / 2) / 2 * scalarKernelA (-2 * lam) (-(yh / 2))) ∧
    kernelYY lam 2 yh = √(yh / 2) / 2 * scalarKernelA (-2 * lam) (yh / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kernelXX_eq_scalarKernelA lam zero_lt_two hyh, mul_comm lam 2]
  · rw [kernelXY_eq_scalarKernelA lam zero_lt_two hyh, mul_comm lam 2]
  · rw [kernelYX_eq_kernelXY_neg, kernelXY_eq_scalarKernelA (-lam) zero_lt_two hyh]; ring_nf
  · rw [kernelYY_eq_kernelXX_neg, kernelXX_eq_scalarKernelA (-lam) zero_lt_two hyh]; ring_nf

private lemma gain_integrand_pointwise (lam : ℝ) {yh : ℝ} (hyh : yh ∈ Set.Ioo (0 : ℝ) 2)
    (ux ut : ℝ) :
    (yh / 2) * (gainVelTrue lam (xFromXh yh) * ut +
        gainStrainTrue lam (xFromXh yh) * (ux / √(xFromXh yh))) =
      (Real.exp (2 * lam) *
          (kernelXX lam 2 yh * riemannXiBarXhPointwise yh ux ut +
            kernelXY lam 2 yh * riemannEtaBarXhPointwise yh ux ut) +
        Real.exp (-2 * lam) *
          (kernelYX lam 2 yh * riemannXiBarXhPointwise yh ux ut +
            kernelYY lam 2 yh * riemannEtaBarXhPointwise yh ux ut)) /
        (√2 * Real.cosh (2 * lam)) := by
  have hsq : √(xFromXh yh) = yh / 2 := by
    rw [xFromXh_def, show yh ^ 2 / 4 = (yh / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hyh.1])]
  obtain ⟨h1, h2, h3, h4⟩ := kernel_at_two_A lam hyh.1.le
  have hxi : riemannXiBarXhPointwise yh ux ut = √yh / 2 * (ux + ut) := riemannXi_xh yh ux ut
  have heta : riemannEtaBarXhPointwise yh ux ut = √yh / 2 * (ux - ut) := riemannEta_xh yh ux ut
  have hcosh : Real.cosh (2 * lam) = (Real.exp (2 * lam) + Real.exp (-2 * lam)) / 2 := by
    rw [Real.cosh_eq, neg_mul]
  have hexp4 : Real.exp (4 * lam) = Real.exp (2 * lam) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hexp_pm : Real.exp (2 * lam) * Real.exp (-2 * lam) = 1 := by
    rw [← Real.exp_add, show 2 * lam + -2 * lam = 0 by ring, Real.exp_zero]
  have hsq2 : √yh = √2 * √(yh / 2) := by
    rw [← Real.sqrt_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
  have hsq_half : √(yh / 2) ^ 2 = yh / 2 := Real.sq_sqrt (by linarith [hyh.1])
  rw [gainVelTrue, gainStrainTrue, hsq, h1, h2, h3, h4, hxi, heta, hsq2, hcosh, hexp4]
  simp only [scalarKernelEven_def, scalarKernelOdd_def]
  set ap := scalarKernelA (2 * lam) (yh / 2)
  set am := scalarKernelA (2 * lam) (-(yh / 2))
  set bp := scalarKernelA (-2 * lam) (yh / 2)
  set bm := scalarKernelA (-2 * lam) (-(yh / 2))
  set ep := Real.exp (2 * lam)
  set em := Real.exp (-2 * lam)
  set A := ap * (ux + ut) - am * (ux - ut)
  set B := -bm * (ux + ut) + bp * (ux - ut)
  have hp_pos : 0 < ep := Real.exp_pos _
  have hm_pos : 0 < em := Real.exp_pos _
  have hy_ne : yh ≠ 0 := hyh.1.ne'
  have hs2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hL : yh / 2 * ((ep ^ 2 * ((ap + am) / 2) - (bp + bm) / 2) / (ep ^ 2 + 1) * ut +
      yh / 2 * (ep ^ 2 * ((ap - am) / 2) + (bp - bm) / 2) / (ep ^ 2 + 1) * (ux / (yh / 2))) =
      yh * (ep ^ 2 * A + B) / (4 * (ep ^ 2 + 1)) := by
    dsimp only [A, B]; field_simp [hy_ne]; ring
  have hR : (ep * (√(yh / 2) / 2 * ap * (√2 * √(yh / 2) / 2 * (ux + ut)) +
        -(√(yh / 2) / 2 * am) * (√2 * √(yh / 2) / 2 * (ux - ut))) +
      em * (-(√(yh / 2) / 2 * bm) * (√2 * √(yh / 2) / 2 * (ux + ut)) +
        √(yh / 2) / 2 * bp * (√2 * √(yh / 2) / 2 * (ux - ut)))) /
      (√2 * ((ep + em) / 2)) =
      yh * (ep * A + em * B) / (4 * (ep + em)) := by
    have hfac : ep * (√(yh / 2) / 2 * ap * (√2 * √(yh / 2) / 2 * (ux + ut)) +
          -(√(yh / 2) / 2 * am) * (√2 * √(yh / 2) / 2 * (ux - ut))) +
        em * (-(√(yh / 2) / 2 * bm) * (√2 * √(yh / 2) / 2 * (ux + ut)) +
          √(yh / 2) / 2 * bp * (√2 * √(yh / 2) / 2 * (ux - ut))) =
        √2 * √(yh / 2) ^ 2 / 4 * (ep * A + em * B) := by
      dsimp only [A, B]; ring
    rw [hfac, hsq_half]
    have hsum_ne : ep + em ≠ 0 := by positivity
    field_simp [hs2_ne, hsum_ne]
  rw [hL, hR, div_eq_div_iff (by positivity) (by positivity)]
  have hid : (ep * A + em * B) * (ep ^ 2 + 1) = (ep ^ 2 * A + B) * (ep + em) := by
    linear_combination ep * (B - A) * hexp_pm
  linear_combination 4 * yh * hid.symm

/-- Exact trolley feedback integral identity for `gainVelTrue` and `gainStrainTrue` matching
\eqref{eq:rapidfb}: for any continuous $(y, v)$ on $[0, 1]$,
$\int_0^1 \bigl(g_1^{\lambda,\mathrm{true}}(x) v(x) + g_2^{\lambda,\mathrm{true}}(x)
\frac{y(x)}{\sqrt{x}}\bigr)\,dx =
\frac{e^{2\lambda} I_1 + e^{-2\lambda} I_2}{\sqrt{2} \cosh(2\lambda)}$. -/
theorem integral_trueGains_eq_rapidfb (lam : ℝ) (y v : ℝ → ℝ)
    (hy : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, gainVelTrue lam x * v x + gainStrainTrue lam x * (y x / √x)) =
      (Real.exp (2 * lam) * riemannFeedbackI1 lam (fun yh ↦ y (xFromXh yh))
          (fun yh ↦ v (xFromXh yh)) +
        Real.exp (-2 * lam) * riemannFeedbackI2 lam (fun yh ↦ y (xFromXh yh))
          (fun yh ↦ v (xFromXh yh))) / (√2 * Real.cosh (2 * lam)) := by
  rw [xFromXh_integral_eq
    fun x ↦ gainVelTrue lam x * v x + gainStrainTrue lam x * (y x / √x)]
  have hae : (fun yh ↦ (yh / 2) * (gainVelTrue lam (xFromXh yh) * v (xFromXh yh) +
      gainStrainTrue lam (xFromXh yh) * (y (xFromXh yh) / √(xFromXh yh)))) =ᵐ[μ02]
      fun yh ↦ (Real.exp (2 * lam) *
          (kernelXX lam 2 yh * riemannXiBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)) +
            kernelXY lam 2 yh * riemannEtaBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh))) +
        Real.exp (-2 * lam) *
          (kernelYX lam 2 yh * riemannXiBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)) +
            kernelYY lam 2 yh * riemannEtaBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)))) /
        (√2 * Real.cosh (2 * lam)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with yh hyh
    exact gain_integrand_pointwise lam hyh (y (xFromXh yh)) (v (xFromXh yh))
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae]
  have hI1 := integrable_kernel_riemann lam hy hv (K₁ := kernelXX lam) (K₂ := kernelXY lam)
    scaledK_contDiff_one.1 scaledK_contDiff_one.2.1
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).1)
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).2.1)
  have hI2 := integrable_kernel_riemann lam hy hv (K₁ := kernelYX lam) (K₂ := kernelYY lam)
    scaledK_contDiff_one.2.2.1 scaledK_contDiff_one.2.2.2
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).2.2.1)
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).2.2.2)
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    intervalIntegral.integral_div, intervalIntegral.integral_add
      (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- Velocity gain $g_1^\lambda(x)$ as stated in \eqref{eq:gain1}. -/
@[expose] def gainVelPaper (lam x : ℝ) : ℝ :=
  (Real.exp (4 * lam) * scalarKernelEven (2 * lam) √x + scalarKernelEven (-2 * lam) √x) /
    (Real.exp (4 * lam) - 1)

/-- Strain gain $g_2^\lambda(x)$ as stated in \eqref{eq:gain2}. -/
@[expose] def gainStrainPaper (lam x : ℝ) : ℝ :=
  √x * (Real.exp (4 * lam) * scalarKernelOdd (2 * lam) √x - scalarKernelOdd (-2 * lam) √x) /
    (Real.exp (4 * lam) - 1)

private lemma gain_paper_integrand_pointwise {lam : ℝ} (hlam : lam ≠ 0) {yh : ℝ}
    (hyh : yh ∈ Set.Ioo (0 : ℝ) 2) (ux ut : ℝ) :
    (yh / 2) * (gainVelPaper lam (xFromXh yh) * ut +
        gainStrainPaper lam (xFromXh yh) * (ux / √(xFromXh yh))) =
      (Real.exp (2 * lam) *
          (kernelXX lam 2 yh * riemannXiBarXhPointwise yh ux ut +
            kernelXY lam 2 yh * riemannEtaBarXhPointwise yh ux ut) -
        Real.exp (-2 * lam) *
          (kernelYX lam 2 yh * riemannXiBarXhPointwise yh ux ut +
            kernelYY lam 2 yh * riemannEtaBarXhPointwise yh ux ut)) /
        (√2 * Real.sinh (2 * lam)) := by
  have hsq : √(xFromXh yh) = yh / 2 := by
    rw [xFromXh_def, show yh ^ 2 / 4 = (yh / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hyh.1])]
  obtain ⟨h1, h2, h3, h4⟩ := kernel_at_two_A lam hyh.1.le
  have hxi : riemannXiBarXhPointwise yh ux ut = √yh / 2 * (ux + ut) := riemannXi_xh yh ux ut
  have heta : riemannEtaBarXhPointwise yh ux ut = √yh / 2 * (ux - ut) := riemannEta_xh yh ux ut
  have hsinh : Real.sinh (2 * lam) = (Real.exp (2 * lam) - Real.exp (-2 * lam)) / 2 := by
    rw [Real.sinh_eq, neg_mul]
  have hexp4 : Real.exp (4 * lam) = Real.exp (2 * lam) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hexp_pm : Real.exp (2 * lam) * Real.exp (-2 * lam) = 1 := by
    rw [← Real.exp_add, show 2 * lam + -2 * lam = 0 by ring, Real.exp_zero]
  have hsq2 : √yh = √2 * √(yh / 2) := by
    rw [← Real.sqrt_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
  have hsq_half : √(yh / 2) ^ 2 = yh / 2 := Real.sq_sqrt (by linarith [hyh.1])
  rw [gainVelPaper, gainStrainPaper, hsq, h1, h2, h3, h4, hxi, heta, hsq2, hsinh, hexp4]
  simp only [scalarKernelEven_def, scalarKernelOdd_def]
  set ap := scalarKernelA (2 * lam) (yh / 2)
  set am := scalarKernelA (2 * lam) (-(yh / 2))
  set bp := scalarKernelA (-2 * lam) (yh / 2)
  set bm := scalarKernelA (-2 * lam) (-(yh / 2))
  set ep := Real.exp (2 * lam)
  set em := Real.exp (-2 * lam)
  set A := ap * (ux + ut) - am * (ux - ut)
  set B := -bm * (ux + ut) + bp * (ux - ut)
  have hy_ne : yh ≠ 0 := hyh.1.ne'
  have hs2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hep_sub : ep - em ≠ 0 := fun h0 ↦
    hlam (by linarith [Real.exp_injective (sub_eq_zero.mp h0)])
  have hden_ne : ep ^ 2 - 1 ≠ 0 := fun h0 ↦ by
    have h4e : Real.exp (4 * lam) = 1 := by rw [hexp4]; linarith
    exact hlam (by linarith [Real.exp_injective (by simpa using h4e)])
  have hL : yh / 2 * ((ep ^ 2 * ((ap + am) / 2) + (bp + bm) / 2) / (ep ^ 2 - 1) * ut +
      yh / 2 * (ep ^ 2 * ((ap - am) / 2) - (bp - bm) / 2) / (ep ^ 2 - 1) * (ux / (yh / 2))) =
      yh * (ep ^ 2 * A - B) / (4 * (ep ^ 2 - 1)) := by
    dsimp only [A, B]; field_simp [hy_ne]; ring
  have hR : (ep * (√(yh / 2) / 2 * ap * (√2 * √(yh / 2) / 2 * (ux + ut)) +
        -(√(yh / 2) / 2 * am) * (√2 * √(yh / 2) / 2 * (ux - ut))) -
      em * (-(√(yh / 2) / 2 * bm) * (√2 * √(yh / 2) / 2 * (ux + ut)) +
        √(yh / 2) / 2 * bp * (√2 * √(yh / 2) / 2 * (ux - ut)))) /
      (√2 * ((ep - em) / 2)) =
      yh * (ep * A - em * B) / (4 * (ep - em)) := by
    have hfac : ep * (√(yh / 2) / 2 * ap * (√2 * √(yh / 2) / 2 * (ux + ut)) +
          -(√(yh / 2) / 2 * am) * (√2 * √(yh / 2) / 2 * (ux - ut))) -
        em * (-(√(yh / 2) / 2 * bm) * (√2 * √(yh / 2) / 2 * (ux + ut)) +
          √(yh / 2) / 2 * bp * (√2 * √(yh / 2) / 2 * (ux - ut))) =
        √2 * √(yh / 2) ^ 2 / 4 * (ep * A - em * B) := by
      dsimp only [A, B]; ring
    rw [hfac, hsq_half]
    field_simp [hs2_ne, hep_sub]
  rw [hL, hR, div_eq_div_iff (mul_ne_zero (by norm_num) hden_ne)
    (mul_ne_zero (by norm_num) hep_sub)]
  have hid : (ep * A - em * B) * (ep ^ 2 - 1) = (ep ^ 2 * A - B) * (ep - em) := by
    linear_combination ep * (A - B) * hexp_pm
  linear_combination 4 * yh * hid.symm

/-- Exact integral produced by the paper's stated formulas \eqref{eq:gain1}--\eqref{eq:gain2}:
for $\lambda \ne 0$ and continuous $(y, v)$ on $[0, 1]$,
$\int_0^1 \bigl(g_1^\lambda(x) v(x) + g_2^\lambda(x) \frac{y(x)}{\sqrt{x}}\bigr)\,dx =
\frac{e^{2\lambda} I_1 - e^{-2\lambda} I_2}{\sqrt{2} \sinh(2\lambda)}$. -/
theorem integral_paperGains_eq {lam : ℝ} (hlam : lam ≠ 0) (y v : ℝ → ℝ)
    (hy : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, gainVelPaper lam x * v x + gainStrainPaper lam x * (y x / √x)) =
      (Real.exp (2 * lam) * riemannFeedbackI1 lam (fun yh ↦ y (xFromXh yh))
          (fun yh ↦ v (xFromXh yh)) -
        Real.exp (-2 * lam) * riemannFeedbackI2 lam (fun yh ↦ y (xFromXh yh))
          (fun yh ↦ v (xFromXh yh))) / (√2 * Real.sinh (2 * lam)) := by
  rw [xFromXh_integral_eq
    fun x ↦ gainVelPaper lam x * v x + gainStrainPaper lam x * (y x / √x)]
  have hae : (fun yh ↦ (yh / 2) * (gainVelPaper lam (xFromXh yh) * v (xFromXh yh) +
      gainStrainPaper lam (xFromXh yh) * (y (xFromXh yh) / √(xFromXh yh)))) =ᵐ[μ02]
      fun yh ↦ (Real.exp (2 * lam) *
          (kernelXX lam 2 yh * riemannXiBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)) +
            kernelXY lam 2 yh * riemannEtaBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh))) -
        Real.exp (-2 * lam) *
          (kernelYX lam 2 yh * riemannXiBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)) +
            kernelYY lam 2 yh * riemannEtaBarXhPointwise yh (y (xFromXh yh)) (v (xFromXh yh)))) /
        (√2 * Real.sinh (2 * lam)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with yh hyh
    exact gain_paper_integrand_pointwise hlam hyh (y (xFromXh yh)) (v (xFromXh yh))
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae]
  have hI1 := integrable_kernel_riemann lam hy hv (K₁ := kernelXX lam) (K₂ := kernelXY lam)
    scaledK_contDiff_one.1 scaledK_contDiff_one.2.1
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).1)
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).2.1)
  have hI2 := integrable_kernel_riemann lam hy hv (K₁ := kernelYX lam) (K₂ := kernelYY lam)
    scaledK_contDiff_one.2.2.1 scaledK_contDiff_one.2.2.2
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).2.2.1)
    (fun yh hyh ↦ (kernel_at_two_nonneg lam hyh).2.2.2)
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    intervalIntegral.integral_div, intervalIntegral.integral_sub
      (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

private lemma riemannFeedbackI_const_vel (lam : ℝ) :
    Real.exp (2 * lam) * riemannFeedbackI1 lam (fun _ ↦ 0) (fun _ ↦ 1) =
      (√2 / 2) * (Real.exp (2 * lam) - (Real.besselI 0 (2 * lam) + Real.besselI 1 (2 * lam))) ∧
    Real.exp (-2 * lam) * riemannFeedbackI2 lam (fun _ ↦ 0) (fun _ ↦ 1) =
      (√2 / 2) * ((Real.besselI 0 (2 * lam) - Real.besselI 1 (2 * lam)) -
        Real.exp (-2 * lam)) := by
  have hp := backstepTransformPointwise_radialEigenPsi lam 0 (xh := 2) zero_le_two
  have hp1 := congrArg Prod.fst hp
  have hp2 := congrArg Prod.snd hp
  rw [backstepTransformPointwise_def] at hp1 hp2
  have hpsi0_fst : ∀ r : ℝ, (radialEigenPsi 0 r).1 = √r / 2 := fun r ↦ by
    simp [radialEigenPsi_def, Real.besselI_zero]
  have hpsi0_snd : ∀ r : ℝ, (radialEigenPsi 0 r).2 = -(√r / 2) := fun r ↦ by
    simp [radialEigenPsi_def, Real.besselI_zero]
  simp_rw [hpsi0_fst, hpsi0_snd] at hp1 hp2
  rw [zero_add] at hp1 hp2
  have hr2_fst : (radialEigenPsi lam 2).1 =
      √2 / 2 * (Real.besselI 0 (2 * lam) + Real.besselI 1 (2 * lam)) := by
    rw [radialEigenPsi_def, mul_comm lam 2]
  have hr2_snd : (radialEigenPsi lam 2).2 =
      √2 / 2 * (Real.besselI 1 (2 * lam) - Real.besselI 0 (2 * lam)) := by
    rw [radialEigenPsi_def, mul_comm lam 2]
  have hker1 : (∫ yh in (0 : ℝ)..2,
        kernelXX lam 2 yh * (√yh / 2) + kernelXY lam 2 yh * -(√yh / 2)) =
      riemannFeedbackI1 lam (fun _ ↦ 0) (fun _ ↦ 1) := by
    refine intervalIntegral.integral_congr fun yh _ ↦ ?_
    rw [riemannXi_xh, riemannEta_xh]; ring
  have hker2 : (∫ yh in (0 : ℝ)..2,
        kernelYX lam 2 yh * (√yh / 2) + kernelYY lam 2 yh * -(√yh / 2)) =
      riemannFeedbackI2 lam (fun _ ↦ 0) (fun _ ↦ 1) := by
    refine intervalIntegral.integral_congr fun yh _ ↦ ?_
    rw [riemannXi_xh, riemannEta_xh]; ring
  rw [hker1, hr2_fst] at hp1
  rw [hker2, hr2_snd] at hp2
  constructor
  · rw [mul_comm lam 2] at hp1
    linear_combination -hp1
  · rw [show -lam * 2 = -2 * lam by ring] at hp2
    linear_combination -hp2

private lemma two_thirds_le_besselI0_sub_besselI1 :
    (2 / 3 : ℝ) ≤ Real.besselI 0 2 - Real.besselI 1 2 := by
  have hs0 := Real.hasSum_besselI_natCast 0 2
  have hs1 := Real.hasSum_besselI_natCast 1 2
  have hsub := hs0.sub hs1
  have hterm : ∀ j : ℕ, 0 ≤
      ((2 / 2 : ℝ) ^ (2 * j + 0) / ((j.factorial : ℝ) * ((j + 0).factorial : ℝ)) -
       (2 / 2 : ℝ) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))) := fun j ↦ by
    rw [div_self two_ne_zero, one_pow, one_pow, add_zero, sub_nonneg,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ j))) (Nat.cast_nonneg _)
  have hsum_le := sum_le_hasSum (Finset.range 3) (fun j _ ↦ hterm j) hsub
  have hfin : (∑ j ∈ Finset.range 3,
      ((2 / 2 : ℝ) ^ (2 * j + 0) / ((j.factorial : ℝ) * ((j + 0).factorial : ℝ)) -
       (2 / 2 : ℝ) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))) = 2 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Counterexample for `README.md#formalization-notes` (`arXiv:2609.14947v1`, `chain05.tex`,
`\label{eq:gain1}`--
`\label{eq:gain2}`): at $\lambda = 1$ with smooth state $(y, v) = (0, 1)$ ($u_x \equiv 0$,
$u_t \equiv 1$), the stated gain integral disagrees strictly with the feedback term
$(e^2 I_1 + e^{-2} I_2) / (\sqrt{2} \cosh 2)$ of \eqref{eq:rapidfb}. -/
theorem errata_gain_formula_counterexample :
    ∃ (lam : ℝ) (y v : ℝ → ℝ), ContinuousOn y (Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn v (Set.Icc (0 : ℝ) 1) ∧
      (∫ x in (0 : ℝ)..1, gainVelPaper lam x * v x + gainStrainPaper lam x * (y x / √x)) ≠
        (Real.exp (2 * lam) * riemannFeedbackI1 lam (fun yh ↦ y (xFromXh yh))
            (fun yh ↦ v (xFromXh yh)) +
          Real.exp (-2 * lam) * riemannFeedbackI2 lam (fun yh ↦ y (xFromXh yh))
            (fun yh ↦ v (xFromXh yh))) / (√2 * Real.cosh (2 * lam)) := by
  refine ⟨1, fun _ ↦ 0, fun _ ↦ 1, continuousOn_const, continuousOn_const, ?_⟩
  rw [integral_paperGains_eq one_ne_zero (fun _ ↦ 0) (fun _ ↦ 1)
    continuousOn_const continuousOn_const]
  have hI := riemannFeedbackI_const_vel 1
  simp only [mul_one] at hI ⊢
  rw [hI.1, hI.2]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hL : (√2 / 2 * (Real.exp 2 - (Real.besselI 0 2 + Real.besselI 1 2)) -
      √2 / 2 * (Real.besselI 0 2 - Real.besselI 1 2 - Real.exp (-2))) / (√2 * Real.sinh 2) =
      (Real.cosh 2 - Real.besselI 0 2) / Real.sinh 2 := by
    have hcosh2 : Real.cosh 2 = (Real.exp 2 + Real.exp (-2)) / 2 := Real.cosh_eq 2
    rw [hcosh2]; field_simp [hs2]; ring
  have hR : (√2 / 2 * (Real.exp 2 - (Real.besselI 0 2 + Real.besselI 1 2)) +
      √2 / 2 * (Real.besselI 0 2 - Real.besselI 1 2 - Real.exp (-2))) / (√2 * Real.cosh 2) =
      (Real.sinh 2 - Real.besselI 1 2) / Real.cosh 2 := by
    have hsinh2 : Real.sinh 2 = (Real.exp 2 - Real.exp (-2)) / 2 := Real.sinh_eq 2
    rw [hsinh2]; field_simp [hs2]; ring
  rw [hL, hR]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hem2 : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, lt_div_iff₀ (by positivity : (0 : ℝ) < 7), inv_mul_lt_iff₀ (by linarith)]
    linarith
  have hsinh_gt : (3 : ℝ) < Real.sinh 2 := by rw [Real.sinh_eq]; linarith
  have hcosh_pos : 0 < Real.cosh 2 := Real.cosh_pos 2
  have hdiff_ge : (2 / 3 : ℝ) ≤ Real.besselI 0 2 - Real.besselI 1 2 :=
    two_thirds_le_besselI0_sub_besselI1
  have hb0_pos : 0 ≤ Real.besselI 0 2 := (Real.besselI_zero_left_pos 2).le
  intro heq
  have hcross := (div_eq_div_iff (by linarith : Real.sinh 2 ≠ 0) hcosh_pos.ne').mp heq
  have hsq : Real.cosh 2 ^ 2 - Real.sinh 2 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 2
  have hcomb : Real.cosh 2 * Real.besselI 0 2 - Real.sinh 2 * Real.besselI 1 2 = 1 := by
    linear_combination hsq - hcross
  have hid2 : Real.cosh 2 * Real.besselI 0 2 - Real.sinh 2 * Real.besselI 1 2 =
      Real.exp (-2) * Real.besselI 0 2 + Real.sinh 2 * (Real.besselI 0 2 - Real.besselI 1 2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hgt2 : (2 : ℝ) < Real.exp (-2) * Real.besselI 0 2 +
      Real.sinh 2 * (Real.besselI 0 2 - Real.besselI 1 2) := by
    have h1 : (0 : ℝ) ≤ Real.exp (-2) * Real.besselI 0 2 :=
      mul_nonneg (Real.exp_pos _).le hb0_pos
    have h2 : (2 : ℝ) < Real.sinh 2 * (Real.besselI 0 2 - Real.besselI 1 2) := by nlinarith
    linarith
  linarith

end Papers.arxiv_2609_14947
