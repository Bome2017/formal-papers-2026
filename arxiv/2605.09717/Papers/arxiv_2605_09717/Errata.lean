module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_09717.Examples
public import Papers.arxiv_2605_09717.Regularisation

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Explicit Counterexamples for Source Discrepancies

Genuine reproducing kernel Hilbert space (`RKHS.OfKernel`) and spectral regulariser counterexamples
refuting the seven mathematical discrepancies in Gilles Germain, *The general regularisation scheme
applied to conditional density estimation* (`arXiv:2605.09717v1`,
`paper_CDE.tex`), under standard Lean axioms:

1. **`erratum_frechet_grad_discrepancyZ`** (lines 271 & 286): `f ↦ ‖I_k f - f_*‖` is not Fréchet
   differentiable at `0`, and at `f = 2 • e₀` on `OnePtRKHS 1` its Fréchet gradient differs from
   both `L_H f - L_H 0` in `H` and `2(I_k f - f_*)` in `L²(Z)`.
2. **`erratum_A4_squared_constant`** (lines 352, 367, 404, 783): on `OnePtRKHS (1 / 2)`
   (`κ = 1/2`), unit density/bound data violate `κ ^ 2` (`1 / 4 < 1 / 2 = ‖scalarKerVec H 0‖`).
3. **`erratum_tikhonov_eq_alpha`** (lines 531–536, Appendix B lines 1327–1335): on `OnePtRKHS 1`
   with `lam = 1`, `\eqref{eq alpha}` yields `f_paper = (2/3) • e₀ ≠ (1/2) • e₀ = f_true` with
   strictly worse regularized objective (`-1/2 < -4/9`), solving `(L̂ + (1/2) I) f = b̂`.
4. **`erratum_landweber_qualification_constants`** (lines 555–556): `δ = 0` yields zero
   qualification (no `γ_ν > 0` works at `ν = 1`), and `δ = 1 / 100` violates `γ_ν = ν ^ ν = 4`
   at `ν = 2`, `lam = 1 / 10`, `σ = 1`.
5. **`erratum_landweber_mixed_bias_line_568`** (line 568): on `TwoPtRKHS` (`κ = 1`) with `δ = 1`,
   `u = e₀`, `f₀ = L_H u`, and `zSample = ![1]`, `L̂ f₀ = 0` forces
   `‖I_k ((I - L̂ g_t(L̂)) f₀)‖ = 1 / (2 √2)` for all `t`, violating `‖u‖_Z t^(-1)` at `t = 0`
   and all `t ≥ 3`.
6. **`erratum_landweber_beta_sign_lines_570_575`** (lines 570–575): on `OnePtRKHS 1` with `δ = 1`
   and `f₀ = 0`, the paper's `β^{(t)} = -2/n ∑ δ_i` and `α^{(t)}` recurrence produce
   `(-2) • e₀ ≠ e₀` at `t = 1` and `0 ≠ e₀` at `t = 2`.
7. **`erratum_def21_strict_inequalities`** (lines 459, 526, 555–556): literal strict suprema `<` in
   Definition 2.1 fail for both Tikhonov (`B = D = γ = 1`) and Landweber (`B = κ⁻², D = γ = 1`),
   realized on `OnePtRKHS 2` (`κ = 2`, `scalarKernel = 4`).

## Main declarations

* `Papers.arxiv_2605_09717.erratum_frechet_grad_discrepancyZ`
* `Papers.arxiv_2605_09717.erratum_A4_squared_constant`
* `Papers.arxiv_2605_09717.erratum_tikhonov_eq_alpha`
* `Papers.arxiv_2605_09717.erratum_landweber_qualification_constants`
* `Papers.arxiv_2605_09717.erratum_landweber_mixed_bias_line_568`
* `Papers.arxiv_2605_09717.erratum_landweber_beta_sign_lines_570_575`
* `Papers.arxiv_2605_09717.IsStrictDef21Regulariser`
* `Papers.arxiv_2605_09717.erratum_def21_strict_inequalities`

## Source correspondence

* `paper_CDE.tex` (`arXiv:2605.09717v1`), lines 271, 286, 352, 367, 404, 459, 526, 531–536,
  555–556, 568, 570–575, 783, and 1327–1335.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory Matrix
open scoped BigOperators ENNReal InnerProductSpace NNReal

section ErrataWitnesses

/-! ### 1. Shared 1-Point and 2-Point RKHS Constructions -/

private def onePtKernel (κ : ℝ) : Fin 1 → Fin 1 → ℝ :=
  fun _ _ ↦ κ ^ 2

private lemma onePtKernel_posSemidef (κ : ℝ) : Matrix.PosSemidef (onePtKernel κ) := by
  change Matrix.PosSemidef (Matrix.of (onePtKernel κ))
  have heq : Matrix.of (onePtKernel κ) =
      Matrix.vecMulVec (fun _ : Fin 1 ↦ κ) (star fun _ : Fin 1 ↦ κ) := by
    ext i j
    simp [onePtKernel, Matrix.vecMulVec_apply, sq]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star _

private def onePtOp (κ : ℝ) : Matrix (Fin 1) (Fin 1) (ℝ →L[ℝ] ℝ) :=
  TauCeti.positiveDefiniteKernelOperator (onePtKernel κ)

private lemma onePtOp_posSemidef (κ : ℝ) : (onePtOp κ).PosSemidef :=
  TauCeti.posSemidef_positiveDefiniteKernelOperator (onePtKernel_posSemidef κ)

private local instance instFactPosSemidefOnePt (κ : ℝ) : Fact (onePtOp κ).PosSemidef :=
  ⟨onePtOp_posSemidef κ⟩

private abbrev OnePtRKHS (κ : ℝ) : Type :=
  RKHS.OfKernel (onePtOp κ)

private lemma onePt_scalarKernel (κ : ℝ) (i j : Fin 1) :
    RKHS.scalarKernel (OnePtRKHS κ) i j = κ ^ 2 := by
  rw [RKHS.scalarKernel_def, RKHS.OfKernel.kernel_ofKernel, onePtOp,
    TauCeti.positiveDefiniteKernelOperator_apply]
  simp [onePtKernel]

private lemma onePt_bound (κ : ℝ) (z : Fin 1) :
    RKHS.scalarKernel (OnePtRKHS κ) z z ≤ κ ^ 2 :=
  (onePt_scalarKernel κ z z).le

private lemma onePt_meas (κ : ℝ) (μ : Measure (Fin 1)) (f : OnePtRKHS κ) :
    AEStronglyMeasurable (fun z : Fin 1 ↦ f z) μ :=
  (measurable_of_countable _).aestronglyMeasurable

private lemma onePt_norm_kerVec {κ : ℝ} (hκ : 0 ≤ κ) :
    ‖RKHS.scalarKerVec (OnePtRKHS κ) 0‖ = κ := by
  rw [RKHS.norm_scalarKerVec, onePt_scalarKernel, Real.sqrt_sq hκ]

private lemma onePt_norm_inclusionL2_sq {κ : ℝ} (hκ : 0 ≤ κ) (f : OnePtRKHS κ) :
    ‖RKHS.inclusionL2 (OnePtRKHS κ) (Measure.dirac 0) hκ (onePt_bound κ)
        (onePt_meas κ (Measure.dirac 0)) f‖ ^ 2 =
      (f 0) ^ 2 := by
  rw [RKHS.norm_inclusionL2_apply_sq, integral_dirac]

private lemma onePt_norm_inclusionL2 {κ : ℝ} (hκ : 0 ≤ κ) (f : OnePtRKHS κ) :
    ‖RKHS.inclusionL2 (OnePtRKHS κ) (Measure.dirac 0) hκ (onePt_bound κ)
        (onePt_meas κ (Measure.dirac 0)) f‖ =
      |f 0| := by
  rw [← Real.sqrt_sq (norm_nonneg _), onePt_norm_inclusionL2_sq hκ f, Real.sqrt_sq_eq_abs]

private lemma onePt_integralOpH_apply {κ : ℝ} (hκ : 0 ≤ κ) (f : OnePtRKHS κ) :
    RKHS.integralOpH (OnePtRKHS κ) (Measure.dirac 0) hκ (onePt_bound κ)
        (onePt_meas κ (Measure.dirac 0)) f =
      f 0 • RKHS.scalarKerVec (OnePtRKHS κ) 0 := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [RKHS.inner_integralOpH, integral_dirac, real_inner_smul_left, RKHS.inner_scalarKerVec_left]

private lemma onePt_empiricalCovOp_apply (κ : ℝ) (zSample : Fin 1 → Fin 1) (f : OnePtRKHS κ) :
    RKHS.empiricalCovOp (OnePtRKHS κ) zSample f =
      f (zSample 0) • RKHS.scalarKerVec (OnePtRKHS κ) (zSample 0) := by
  rw [RKHS.empiricalCovOp_eq_average_rankOneKer]
  simp

private def twoPtKernel : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = j then 1 else 0

private lemma twoPtKernel_posSemidef : Matrix.PosSemidef twoPtKernel := by
  change Matrix.PosSemidef (Matrix.of twoPtKernel)
  rw [show Matrix.of twoPtKernel = (1 : Matrix (Fin 2) (Fin 2) ℝ) from by
    ext i j; simp [twoPtKernel, Matrix.one_apply]]
  exact Matrix.PosSemidef.one

private def twoPtOp : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) :=
  TauCeti.positiveDefiniteKernelOperator twoPtKernel

private lemma twoPtOp_posSemidef : twoPtOp.PosSemidef :=
  TauCeti.posSemidef_positiveDefiniteKernelOperator twoPtKernel_posSemidef

private local instance instFactPosSemidefTwoPt : Fact twoPtOp.PosSemidef :=
  ⟨twoPtOp_posSemidef⟩

private abbrev TwoPtRKHS : Type :=
  RKHS.OfKernel twoPtOp

private lemma twoPt_scalarKernel (i j : Fin 2) :
    RKHS.scalarKernel TwoPtRKHS i j = if i = j then 1 else 0 := by
  rw [RKHS.scalarKernel_def, RKHS.OfKernel.kernel_ofKernel, twoPtOp,
    TauCeti.positiveDefiniteKernelOperator_apply]
  simp [twoPtKernel]

private lemma twoPt_bound (z : Fin 2) :
    RKHS.scalarKernel TwoPtRKHS z z ≤ (1 : ℝ) ^ 2 := by
  simp [twoPt_scalarKernel]

private def twoPtMeasure : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

private local instance twoPtMeasure_isProb : IsProbabilityMeasure twoPtMeasure := by
  refine ⟨?_⟩
  simp [twoPtMeasure, ENNReal.inv_two_add_inv_two]

private lemma twoPt_meas (f : TwoPtRKHS) :
    AEStronglyMeasurable (fun z : Fin 2 ↦ f z) twoPtMeasure :=
  (measurable_of_countable _).aestronglyMeasurable

private lemma twoPt_integral (φ : Fin 2 → ℝ) :
    ∫ z, φ z ∂twoPtMeasure = (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [twoPtMeasure, Measure.real_def, add_apply, smul_apply, smul_eq_mul]
  norm_num [Measure.dirac_apply, ENNReal.toReal_inv]

private lemma twoPt_eq_sum (f : TwoPtRKHS) :
    f = f 0 • RKHS.scalarKerVec TwoPtRKHS 0 + f 1 • RKHS.scalarKerVec TwoPtRKHS 1 := by
  let e₀ := RKHS.scalarKerVec TwoPtRKHS 0
  let e₁ := RKHS.scalarKerVec TwoPtRKHS 1
  let S : Submodule ℝ TwoPtRKHS := Submodule.span ℝ ({e₀, e₁} : Set TwoPtRKHS)
  have hSfin : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (by simp)
  have hSclosed : IsClosed (S : Set TwoPtRKHS) := S.isClosed_of_finiteDimensional
  have hle : Submodule.span ℝ {RKHS.kerFun TwoPtRKHS x v | (x : Fin 2) (v : ℝ)} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    rw [RKHS.kerFun_apply_eq_smul_scalarKerVec]
    fin_cases x
    · exact S.smul_mem v (Submodule.subset_span (by simp [e₀]))
    · exact S.smul_mem v (Submodule.subset_span (by simp [e₁]))
  have htop : S = ⊤ := by
    have hd := RKHS.kerFun_dense (𝕜 := ℝ) (X := Fin 2) (V := ℝ) TwoPtRKHS
    have hcl : S.topologicalClosure = S := SetLike.coe_injective hSclosed.closure_eq
    exact top_le_iff.mp (hd ▸ hcl ▸ Submodule.topologicalClosure_mono hle)
  have hmem : f ∈ S := htop ▸ Submodule.mem_top
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have h0 : f 0 = a := by
    have := congrArg (fun g : TwoPtRKHS ↦ g 0) hab
    simpa [e₀, e₁, RKHS.scalarKerVec_apply, twoPt_scalarKernel] using this.symm
  have h1 : f 1 = b := by
    have := congrArg (fun g : TwoPtRKHS ↦ g 1) hab
    simpa [e₀, e₁, RKHS.scalarKerVec_apply, twoPt_scalarKernel] using this.symm
  rw [← h0, ← h1] at hab
  exact hab.symm

private lemma twoPt_inner (f g : TwoPtRKHS) :
    ⟪f, g⟫_ℝ = f 0 * g 0 + f 1 * g 1 := by
  conv_lhs => lhs; rw [twoPt_eq_sum f]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    RKHS.inner_scalarKerVec_left, RKHS.inner_scalarKerVec_left]

private lemma twoPt_integralOpH :
    RKHS.integralOpH TwoPtRKHS twoPtMeasure zero_le_one twoPt_bound twoPt_meas =
      (1 / 2 : ℝ) • (1 : TwoPtRKHS →L[ℝ] TwoPtRKHS) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  rw [RKHS.inner_integralOpH, twoPt_integral, smul_apply, one_apply_eq_self, real_inner_smul_left,
    twoPt_inner]
  ring

private lemma twoPt_norm_inclusionL2_sq (f : TwoPtRKHS) :
    ‖RKHS.inclusionL2 TwoPtRKHS twoPtMeasure zero_le_one twoPt_bound twoPt_meas f‖ ^ 2 =
      (1 / 2 : ℝ) * (f 0 ^ 2 + f 1 ^ 2) := by
  rw [RKHS.norm_inclusionL2_apply_sq, twoPt_integral]
  ring

/-! ### 2. Erratum 1: Fréchet Derivative of `𝔻(f, f_*)` (`paper_CDE.tex` lines 271 & 286) -/

/-- **Erratum 1 (Fréchet differentiability and gradient of `𝔻(f, f_*)`, `paper_CDE.tex` lines
271 & 286)**: on the 1-point RKHS (`κ = 1`, `μZ = Measure.dirac 0`) with `fStarL2 = 0`:
1. `f ↦ discrepancyZ I_k 0 f` is not Fréchet differentiable at `0` (nor is `x ↦ ‖x - 0‖` at `0`
   in `L²(μZ)`).
2. At `f = 2 • scalarKerVec H 0`, `discrepancyZ I_k 0` has Fréchet derivative
   `L = innerSL ℝ (scalarKerVec H 0)`, which strictly differs from `innerSL ℝ (L_H f - L_H 0)`
   (evaluating to `1 ≠ 2` on `scalarKerVec H 0`).
3. On `L²(μZ)`, `x ↦ ‖x - 0‖` has Fréchet derivative `M` at `I_k f` satisfying `M (I_k e₀) = 1`
   and `‖M‖ = 1`, strictly differing from `innerSL ℝ (2 • (I_k f - 0))` (evaluating to `4` on
   `I_k e₀` and having norm `4`). -/
theorem erratum_frechet_grad_discrepancyZ :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 1) ℝ) (μZ : Measure (Fin 1)) (_ : IsProbabilityMeasure μZ)
      (hκ : (0 : ℝ) ≤ 1) (hbound : ∀ z : Fin 1, RKHS.scalarKernel H z z ≤ 1 ^ 2)
      (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 1 ↦ f z) μZ),
      let I_k := RKHS.inclusionL2 H μZ hκ hbound hmeas
      let L_H := RKHS.integralOpH H μZ hκ hbound hmeas
      let e₀ := RKHS.scalarKerVec H 0
      let f := (2 : ℝ) • e₀
      (¬ DifferentiableAt ℝ (fun g : H ↦ discrepancyZ I_k 0 g) 0) ∧
      (¬ DifferentiableAt ℝ (fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖) 0) ∧
      (HasFDerivAt (fun g : H ↦ discrepancyZ I_k 0 g) (innerSL ℝ e₀) f) ∧
      (innerSL ℝ e₀ ≠ innerSL ℝ (L_H f - L_H 0)) ∧
      (innerSL ℝ e₀ e₀ = 1 ∧ innerSL ℝ (L_H f - L_H 0) e₀ = 2) ∧
      (∃ M : Lp ℝ 2 μZ →L[ℝ] ℝ,
        HasFDerivAt (fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖) M (I_k f) ∧
        M ≠ innerSL ℝ ((2 : ℝ) • (I_k f - 0)) ∧
        M (I_k e₀) = 1 ∧
        innerSL ℝ ((2 : ℝ) • (I_k f - 0)) (I_k e₀) = 4 ∧
        ‖M‖ = 1 ∧
        ‖(2 : ℝ) • (I_k f - 0)‖ = 4) := by
  let H := OnePtRKHS 1
  let μZ : Measure (Fin 1) := Measure.dirac 0
  have hprob : IsProbabilityMeasure μZ := Measure.dirac.isProbabilityMeasure
  have hκ : (0 : ℝ) ≤ 1 := zero_le_one
  have hbound : ∀ z : Fin 1, RKHS.scalarKernel H z z ≤ 1 ^ 2 := onePt_bound 1
  have hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 1 ↦ f z) μZ := onePt_meas 1 μZ
  let I_k := RKHS.inclusionL2 H μZ hκ hbound hmeas
  let L_H := RKHS.integralOpH H μZ hκ hbound hmeas
  let e₀ := RKHS.scalarKerVec H 0
  let f := (2 : ℝ) • e₀
  have he₀_0 : e₀ 0 = 1 := by
    simp [e₀, H, onePt_scalarKernel]
  have hnorm_e₀ : ‖e₀‖ = 1 := onePt_norm_kerVec hκ
  have hnorm_Ike₀ : ‖I_k e₀‖ = 1 := by
    rw [onePt_norm_inclusionL2 hκ e₀, he₀_0, abs_one]
  have hIke₀_ne : I_k e₀ ≠ 0 := fun h0 ↦ by
    have h1 := hnorm_Ike₀
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hdisc (g : H) : discrepancyZ I_k 0 g = |innerSL ℝ e₀ g| := by
    rw [discrepancyZ_apply, sub_zero, onePt_norm_inclusionL2 hκ g, innerSL_apply_apply,
      RKHS.inner_scalarKerVec_left]
  have hnot_H : ¬ DifferentiableAt ℝ (fun g : H ↦ discrepancyZ I_k 0 g) 0 := by
    intro hdiff
    have hdiff' : DifferentiableAt ℝ (fun g : H ↦ discrepancyZ I_k 0 g) ((0 : ℝ) • e₀) := by
      simpa only [zero_smul] using hdiff
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ discrepancyZ I_k 0 (t • e₀)) 0 :=
      hdiff'.comp 0 (differentiableAt_id.smul_const e₀)
    have hfun : (fun t : ℝ ↦ discrepancyZ I_k 0 (t • e₀)) = (abs : ℝ → ℝ) := by
      ext t
      rw [hdisc, map_smul, smul_eq_mul, innerSL_apply_apply, RKHS.inner_scalarKerVec_left,
        he₀_0, mul_one]
    rw [hfun] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  have hnot_L2 : ¬ DifferentiableAt ℝ (fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖) 0 := by
    intro hdiff
    have hdiff' : DifferentiableAt ℝ (fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖)
        ((0 : ℝ) • I_k e₀) := by
      simpa only [zero_smul] using hdiff
    have hcomp : DifferentiableAt ℝ
        ((fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖) ∘ fun t : ℝ ↦ t • I_k e₀) 0 :=
      hdiff'.comp 0 (differentiableAt_id.smul_const (I_k e₀))
    have hfun : ((fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖) ∘ fun t : ℝ ↦ t • I_k e₀) =
        (abs : ℝ → ℝ) := by
      ext t
      simp only [Function.comp_apply, sub_zero, norm_smul, Real.norm_eq_abs, hnorm_Ike₀, mul_one]
    rw [hfun] at hcomp
    exact not_differentiableAt_abs_zero hcomp
  have hfderiv_H : HasFDerivAt (fun g : H ↦ discrepancyZ I_k 0 g) (innerSL ℝ e₀) f := by
    have hf_val : 0 < innerSL ℝ e₀ f := by
      simp [f, innerSL_apply_apply, hnorm_e₀]
    have hopen : IsOpen {g : H | 0 < innerSL ℝ e₀ g} :=
      isOpen_lt continuous_const (innerSL ℝ e₀).continuous
    have hnhds : ∀ᶠ g in nhds f, discrepancyZ I_k 0 g = innerSL ℝ e₀ g := by
      filter_upwards [hopen.mem_nhds hf_val] with g hg
      rw [hdisc, abs_of_pos hg]
    exact (innerSL ℝ e₀).hasFDerivAt.congr_of_eventuallyEq hnhds
  have hL_f : L_H f = (2 : ℝ) • e₀ := by
    rw [onePt_integralOpH_apply hκ f]
    have hf0 : f 0 = 2 := by simp [f, he₀_0]
    rw [hf0]
  have hL_0 : L_H 0 = 0 := map_zero L_H
  have heval1 : innerSL ℝ e₀ e₀ = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hnorm_e₀, one_pow]
  have heval2 : innerSL ℝ (L_H f - L_H 0) e₀ = 2 := by
    rw [hL_f, hL_0, sub_zero, innerSL_apply_apply, real_inner_smul_left,
      RKHS.inner_scalarKerVec_left, he₀_0, mul_one]
  have hne_H : innerSL ℝ e₀ ≠ innerSL ℝ (L_H f - L_H 0) := fun heq ↦ by
    have h := congrArg (fun L : H →L[ℝ] ℝ ↦ L e₀) heq
    rw [heval1, heval2] at h
    norm_num at h
  have hIkf : I_k f = (2 : ℝ) • I_k e₀ := by
    dsimp only [f]
    exact map_smul I_k (2 : ℝ) e₀
  have hnorm_Ikf : ‖I_k f‖ = 2 := by
    rw [hIkf, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, hnorm_Ike₀, mul_one]
  have hIkf_ne : I_k f ≠ 0 := fun h0 ↦ by
    have h2 := hnorm_Ikf
    rw [h0, norm_zero] at h2
    norm_num at h2
  let M : Lp ℝ 2 μZ →L[ℝ] ℝ := innerSL ℝ (I_k e₀)
  have hM_deriv : HasFDerivAt (fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖) M (I_k f) := by
    have hbase := TauCeti.hasFDerivAt_norm_of_ne hIkf_ne
    have hfun : (fun x : Lp ℝ 2 μZ ↦ ‖x - (0 : Lp ℝ 2 μZ)‖) = (fun x : Lp ℝ 2 μZ ↦ ‖x‖) := by
      ext x
      rw [sub_zero]
    have hMeq : ‖I_k f‖⁻¹ • innerSL ℝ (I_k f) = M := by
      rw [hnorm_Ikf, hIkf, map_smul, smul_smul]
      norm_num [M]
    rw [hfun, ← hMeq]
    exact hbase
  have hM_val : M (I_k e₀) = 1 := by
    simp [M, innerSL_apply_apply, hnorm_Ike₀]
  have hgrad_val : innerSL ℝ ((2 : ℝ) • (I_k f - 0)) (I_k e₀) = 4 := by
    rw [sub_zero, hIkf, smul_smul, innerSL_apply_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hnorm_Ike₀]
    norm_num
  have hM_ne : M ≠ innerSL ℝ ((2 : ℝ) • (I_k f - 0)) := fun heq ↦ by
    have h := congrArg (fun L : Lp ℝ 2 μZ →L[ℝ] ℝ ↦ L (I_k e₀)) heq
    rw [hM_val, hgrad_val] at h
    norm_num at h
  have hM_norm : ‖M‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simpa [M, innerSL_apply_apply, hnorm_Ike₀] using abs_real_inner_le_norm (I_k e₀) v
    · have hle := le_opNorm M (I_k e₀)
      rw [hM_val, hnorm_Ike₀, mul_one, Real.norm_eq_abs, abs_one] at hle
      exact hle
  have hgrad_norm : ‖(2 : ℝ) • (I_k f - 0)‖ = 4 := by
    rw [sub_zero, hIkf, smul_smul, norm_smul, Real.norm_eq_abs, hnorm_Ike₀]
    norm_num
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, μZ, hprob, hκ, hbound,
    hmeas, hnot_H, hnot_L2, hfderiv_H, hne_H, ⟨heval1, heval2⟩,
    ⟨M, hM_deriv, hM_ne, hM_val, hgrad_val, hM_norm, hgrad_norm⟩⟩

/-! ### 3. Erratum 2: Squared `(A4)` Constant (`paper_CDE.tex` lines 352, 367, 404, 783) -/

/-- **Erratum 2 (Squared Assumption (A4) constant, `paper_CDE.tex` lines 352, 367, 404, 783)**:
on the 1-point RKHS with `κ = 1 / 2` (`k(0, 0) = (1 / 2) ^ 2 = 1 / 4`), unit density/bound data
satisfy all standing hypotheses, yet `κ ^ 2 < ‖scalarKerVec H 0‖` (`1 / 4 < 1 / 2`), refuting
the paper's squared `(A4)` bounds `κ ^ 2`, `κ ^ 2 * ‖q_Z‖_∞ ^ 2`, `κ ^ 2 * B ^ 2`, and
`κ ^ 2 * ‖q_U‖_∞ ^ 2`. -/
theorem erratum_A4_squared_constant :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 1) ℝ) (ν : Measure (Fin 1)) (qZ qX : Fin 1 → ℝ) (B : ℝ),
      IsProbabilityMeasure (ν.withDensity (fun z ↦ ENNReal.ofReal (qZ z))) ∧
      IsProbabilityMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (qX x))) ∧
      (∀ z : Fin 1, RKHS.scalarKernel H z z ≤ (1 / 2 : ℝ) ^ 2) ∧
      (∀ z : Fin 1, |qZ z| ≤ (1 : ℝ)) ∧
      (0 < B ∧ |B| ≤ B) ∧
      ‖RKHS.scalarKerVec H 0‖ = 1 / 2 ∧
      (1 / 2 : ℝ) ^ 2 < ‖RKHS.scalarKerVec H 0‖ ∧
      (1 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 < ‖qZ 0 • RKHS.scalarKerVec H 0‖ ∧
      (1 / 2 : ℝ) ^ 2 * B ^ 2 < ‖B • RKHS.scalarKerVec H 0‖ := by
  let H := OnePtRKHS (1 / 2 : ℝ)
  let ν : Measure (Fin 1) := Measure.dirac 0
  let qZ : Fin 1 → ℝ := fun _ ↦ 1
  let qX : Fin 1 → ℝ := fun _ ↦ 1
  have hdens : ν.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) = ν := by
    simp
  have hprobZ : IsProbabilityMeasure (ν.withDensity (fun z ↦ ENNReal.ofReal (qZ z))) := by
    rw [show (fun z ↦ ENNReal.ofReal (qZ z)) = fun _ ↦ ENNReal.ofReal (1 : ℝ) from rfl, hdens]
    exact Measure.dirac.isProbabilityMeasure
  have hprobX : IsProbabilityMeasure (ν.withDensity (fun x ↦ ENNReal.ofReal (qX x))) := by
    rw [show (fun x ↦ ENNReal.ofReal (qX x)) = fun _ ↦ ENNReal.ofReal (1 : ℝ) from rfl, hdens]
    exact Measure.dirac.isProbabilityMeasure
  have hnorm : ‖RKHS.scalarKerVec H 0‖ = 1 / 2 := onePt_norm_kerVec (by norm_num)
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, ν, qZ, qX, 1,
    hprobZ, hprobX, onePt_bound (1 / 2), fun _ ↦ by simp [qZ], ⟨zero_lt_one, by simp⟩,
    hnorm, ?_, ?_, ?_⟩ <;>
    simp [qZ, hnorm] <;> norm_num

/-! ### 4. Erratum 3: Tikhonov Representer Formula (`paper_CDE.tex` lines 531–536, 1327–1335) -/

/-- **Erratum 3 (Factor-of-2 omission in Tikhonov representer formula `\eqref{eq alpha}`,
`paper_CDE.tex` lines 531–536 and Appendix B lines 1327–1335)**: on the 1-point RKHS (`κ = 1`)
with `nZ = 1`, `nV = 1`, `zSample = ![0]`, `vSample = ![0]`, `ℓ = fun _ ↦ scalarKerVec H 0`, and
`lam = 1`, the paper's formula `β_paper = 2 / (nV * lam) = 2` and
`α_paper = -(4 / lam) • (2 K + nZ * lam * I)⁻¹ *ᵥ B̂ = fun _ ↦ -(4 / 3)` yields
`f_paper = (2 / 3) • e₀ ≠ (1 / 2) • e₀ = f_true` with strictly worse regularized objective
(`-1 / 2 < -4 / 9`), solving `(L̂ + (1 / 2) • 1) f_paper = b̂` instead of `(L̂ + 1 • 1) f = b̂`.
-/
theorem erratum_tikhonov_eq_alpha :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 1) ℝ),
      (∀ z : Fin 1, RKHS.scalarKernel H z z ≤ (1 : ℝ) ^ 2) ∧
      let zSample : Fin 1 → Fin 1 := ![0]
      let vSample : Fin 1 → Fin 1 := ![0]
      let ℓ : Fin 1 → H := fun _ ↦ RKHS.scalarKerVec H 0
      let K : Matrix (Fin 1) (Fin 1) ℝ :=
        Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
      let B_hat : Fin 1 → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
      let α_paper : Fin 1 → ℝ :=
        (-(4 / (1 : ℝ))) •
          (((2 : ℝ) • K + (((1 : ℕ) : ℝ) * (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ
            B_hat)
      let β_paper : ℝ := (2 : ℝ) / ((1 : ℕ) * (1 : ℝ))
      let f_paper := grsAnsatz H ℓ zSample vSample 0 α_paper β_paper
      let f_true := grsEstimator H tikhonovFilter 1 ℓ zSample vSample
        (tikhonovFilter_bound_on_eigenvalues zSample zero_lt_one)
      α_paper = (fun _ ↦ -(4 / 3 : ℝ)) ∧
      β_paper = 2 ∧
      f_paper ≠ f_true ∧
      empObjective H ℓ zSample vSample f_true + 1 * ‖f_true‖ ^ 2 = -(1 / 2 : ℝ) ∧
      empObjective H ℓ zSample vSample f_paper + 1 * ‖f_paper‖ ^ 2 = -(4 / 9 : ℝ) ∧
      empObjective H ℓ zSample vSample f_true + 1 * ‖f_true‖ ^ 2 <
        empObjective H ℓ zSample vSample f_paper + 1 * ‖f_paper‖ ^ 2 ∧
      RKHS.empiricalCovOp H zSample f_paper + ((1 : ℝ) / 2) • f_paper = empRHS ℓ vSample := by
  let H := OnePtRKHS 1
  let e₀ := RKHS.scalarKerVec H 0
  let zSample : Fin 1 → Fin 1 := ![0]
  let vSample : Fin 1 → Fin 1 := ![0]
  let ℓ : Fin 1 → H := fun _ ↦ e₀
  let K : Matrix (Fin 1) (Fin 1) ℝ :=
    Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
  let B_hat : Fin 1 → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
  let α_paper : Fin 1 → ℝ :=
    (-(4 / (1 : ℝ))) •
      (((2 : ℝ) • K + (((1 : ℕ) : ℝ) * (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ B_hat)
  let β_paper : ℝ := (2 : ℝ) / ((1 : ℕ) * (1 : ℝ))
  let f_paper := grsAnsatz H ℓ zSample vSample 0 α_paper β_paper
  let f_true := grsEstimator H tikhonovFilter 1 ℓ zSample vSample
    (tikhonovFilter_bound_on_eigenvalues zSample zero_lt_one)
  have hnorm_e₀ : ‖e₀‖ = 1 := onePt_norm_kerVec zero_le_one
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := hnorm_e₀
    rw [h0, norm_zero] at h1
    norm_num at h1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, H, onePt_scalarKernel]
  have hempRHS : empRHS ℓ vSample = e₀ := by
    rw [empRHS_def]
    simp [ℓ]
  have hB_hat : B_hat = fun _ ↦ (1 : ℝ) := by
    ext i
    fin_cases i
    simp [B_hat, hempRHS, zSample, he₀_0]
  have hK_eq : K = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [K, H, onePt_scalarKernel]
  have hM_eq : (2 : ℝ) • K + (((1 : ℕ) : ℝ) * (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hK_eq]
    ext i j
    fin_cases i; fin_cases j
    simp
    norm_num
  have hM_inv : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (3 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp
  have hα_eq : α_paper = fun _ ↦ -(4 / 3 : ℝ) := by
    dsimp only [α_paper]
    rw [hM_eq, hM_inv, hB_hat]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
    norm_num
  have hβ_eq : β_paper = 2 := by norm_num [β_paper]
  have hf_paper : f_paper = (2 / 3 : ℝ) • e₀ := by
    dsimp only [f_paper]
    rw [grsAnsatz_def, hα_eq, hβ_eq, hempRHS]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Nat.cast_one, mul_one, zero_add, zSample, Matrix.cons_val_zero]
    rw [← add_smul]
    norm_num
    rfl
  have hf_true : f_true = (1 / 2 : ℝ) • e₀ := by
    dsimp only [f_true]
    rw [grsEstimator_tikhonov_eq_grsAnsatz ℓ zero_lt_one zero_lt_one zSample vSample zero_lt_one]
    rw [grsAnsatz_def, hempRHS]
    simp only [Nat.cast_one, mul_one, zero_add, inv_one, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, zSample, Matrix.cons_val_zero]
    have hK_raw : (Matrix.of fun i j : Fin 1 ↦ RKHS.scalarKernel H (![0] i) (![0] j)) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [H, onePt_scalarKernel]
    have hM2_raw : (Matrix.of fun i j : Fin 1 ↦ RKHS.scalarKernel H (![0] i) (![0] j)) +
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hK_raw]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    have hM2_inv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp
    have hcoeff : ((-1 : ℝ) • ((Matrix.of fun i j : Fin 1 ↦ RKHS.scalarKernel H (![0] i)
        (![0] j)) + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *ᵥ
        fun i ↦ e₀ (![0] i)) 0 = -(1 / 2 : ℝ) := by
      rw [hM2_raw, hM2_inv]
      simp [he₀_0, Matrix.mulVec, dotProduct]
    rw [hcoeff]
    dsimp only [e₀]
    rw [← add_smul]
    norm_num
  have hne : f_paper ≠ f_true := fun heq ↦ by
    rw [hf_paper, hf_true] at heq
    have h0 : ((2 / 3 : ℝ) - 1 / 2) • e₀ = 0 := by
      rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · norm_num at h
    · exact he₀_ne h
  have hobj (c : ℝ) : empObjective H ℓ zSample vSample (c • e₀) + 1 * ‖c • e₀‖ ^ 2 =
      2 * c ^ 2 - 2 * c := by
    rw [empObjective_apply, norm_smul, Real.norm_eq_abs, hnorm_e₀, mul_one, sq_abs]
    simp [zSample, vSample, ℓ, RKHS.coe_smul, he₀_0, inner_smul_left, hnorm_e₀]
    ring
  have hobj_true : empObjective H ℓ zSample vSample f_true + 1 * ‖f_true‖ ^ 2 = -(1 / 2 : ℝ) := by
    rw [hf_true, hobj]
    norm_num
  have hobj_paper :
      empObjective H ℓ zSample vSample f_paper + 1 * ‖f_paper‖ ^ 2 = -(4 / 9 : ℝ) := by
    rw [hf_paper, hobj]
    norm_num
  have hlt : empObjective H ℓ zSample vSample f_true + 1 * ‖f_true‖ ^ 2 <
      empObjective H ℓ zSample vSample f_paper + 1 * ‖f_paper‖ ^ 2 := by
    rw [hobj_true, hobj_paper]
    norm_num
  have hhalf : RKHS.empiricalCovOp H zSample f_paper + ((1 : ℝ) / 2) • f_paper =
      empRHS ℓ vSample := by
    rw [hf_paper, onePt_empiricalCovOp_apply, hempRHS]
    simp only [zSample, Matrix.cons_val_zero, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, he₀_0,
      mul_one, smul_smul]
    dsimp only [e₀, H]
    rw [← add_smul]
    norm_num
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, onePt_bound 1,
    hα_eq, hβ_eq, hne, hobj_true, hobj_paper, hlt, hhalf⟩

/-! ### 5. Erratum 4: Landweber Qualification Constants (`paper_CDE.tex` lines 555–556) -/

/-- **Erratum 4 (Landweber step-size lower bound and qualification constants, `paper_CDE.tex`
lines 555–556)**:
1. For `δ₀ = fun _ ↦ 0` (`∀ i, δ₀ i ∈ [0, 1 / 1 ^ 2]`, `IsRegulariser 1 (landweberReg δ₀) 1 1 1`),
   for every `γν > 0` there exist `lam ∈ (0, 1 ^ 2)` and `σ ∈ (0, 1 ^ 2]` violating qualification
   at `ν = 1`, so `¬ HasQualification 1 (landweberReg δ₀) 1 γν` for all `γν : ℝ`.
2. For `δ₁ = fun _ ↦ 1 / 100` (`∀ i, δ₁ i ∈ (0, 1 / 1 ^ 2]`, `IsRegulariser 1 (landweberReg δ₁)
   1 1 1`), the paper's claimed `γ_ν = ν ^ ν = 4` fails at `ν = 2`, `lam = 1 / 10`, `σ = 1`
   (`4 / 100 < 9 / 10 ≤ (99 / 100) ^ 10`), so `¬ HasQualification 1 (landweberReg δ₁) 2 4`. -/
theorem erratum_landweber_qualification_constants :
    let δ₀ : ℕ → ℝ := fun _ ↦ 0
    let δ₁ : ℕ → ℝ := fun _ ↦ 1 / 100
    (∀ i, δ₀ i ∈ Set.Icc (0 : ℝ) (1 / 1 ^ 2)) ∧
    IsRegulariser 1 (landweberReg δ₀) ((1 : ℝ) ^ 2)⁻¹ 1 1 ∧
    (∀ γν : ℝ, 0 < γν →
      ∃ lam ∈ Set.Ioo (0 : ℝ) (1 ^ 2), ∃ σ ∈ Set.Ioc (0 : ℝ) (1 ^ 2),
        γν * lam ^ (1 : ℝ) < |1 - σ * landweberReg δ₀ lam σ| * σ ^ (1 : ℝ)) ∧
    (∀ γν : ℝ, ¬ HasQualification 1 (landweberReg δ₀) 1 γν) ∧
    (∀ i, δ₁ i ∈ Set.Ioc (0 : ℝ) (1 / 1 ^ 2)) ∧
    IsRegulariser 1 (landweberReg δ₁) ((1 : ℝ) ^ 2)⁻¹ 1 1 ∧
    (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 ^ 2) ∧
    (1 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 ^ 2) ∧
    ((2 : ℝ) ^ (2 : ℝ)) * (1 / 10 : ℝ) ^ (2 : ℝ) <
      |1 - (1 : ℝ) * landweberReg δ₁ (1 / 10) 1| * (1 : ℝ) ^ (2 : ℝ) ∧
    ¬ HasQualification 1 (landweberReg δ₁) 2 ((2 : ℝ) ^ (2 : ℝ)) := by
  let δ₀ : ℕ → ℝ := fun _ ↦ 0
  let δ₁ : ℕ → ℝ := fun _ ↦ 1 / 100
  have hreg₀ : IsRegulariser 1 (landweberReg δ₀) ((1 : ℝ) ^ 2)⁻¹ 1 1 :=
    isRegulariser_landweber zero_lt_one (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
  have hreg₁ : IsRegulariser 1 (landweberReg δ₁) ((1 : ℝ) ^ 2)⁻¹ 1 1 :=
    isRegulariser_landweber zero_lt_one (fun _ ↦ by norm_num [δ₁]) (fun _ ↦ by norm_num [δ₁])
  have hfail₀ : ∀ γν : ℝ, 0 < γν →
      ∃ lam ∈ Set.Ioo (0 : ℝ) (1 ^ 2), ∃ σ ∈ Set.Ioc (0 : ℝ) (1 ^ 2),
        γν * lam ^ (1 : ℝ) < |1 - σ * landweberReg δ₀ lam σ| * σ ^ (1 : ℝ) := by
    intro γν hγν
    let lam : ℝ := min (1 / 2 : ℝ) ((2 * γν)⁻¹)
    have hlam0 : 0 < lam := lt_min (by norm_num) (inv_pos.mpr (mul_pos zero_lt_two hγν))
    have hlam1 : lam < 1 ^ 2 := by
      calc lam ≤ 1 / 2 := min_le_left _ _
        _ < 1 ^ 2 := by norm_num
    have hlam_bd : γν * lam ≤ 1 / 2 := by
      calc γν * lam ≤ γν * (2 * γν)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hγν.le
        _ = 1 / 2 := by field_simp [hγν.ne']
    have hzero : landweberReg δ₀ lam 1 = 0 := by
      rw [landweberReg_apply, ContinuousLinearMap.landweberFilter_def]
      simp [δ₀]
    refine ⟨lam, ⟨hlam0, hlam1⟩, 1, ⟨zero_lt_one, by norm_num⟩, ?_⟩
    rw [hzero, mul_zero, sub_zero, abs_one, Real.rpow_one, Real.rpow_one, one_mul]
    linarith
  have hnotq₀ : ∀ γν : ℝ, ¬ HasQualification 1 (landweberReg δ₀) 1 γν := by
    intro γν hq
    rw [hasQualification_iff] at hq
    rcases hq with ⟨_, hγν, hbd⟩
    obtain ⟨lam, hlam, σ, hσ, hlt⟩ := hfail₀ γν hγν
    exact not_lt_of_ge (hbd lam hlam σ hσ) hlt
  have hfloor : Nat.floor (1 / (1 / 10 : ℝ)) = 10 := by
    norm_num
  have hres₁ : |1 - (1 : ℝ) * landweberReg δ₁ (1 / 10) 1| = (99 / 100 : ℝ) ^ 10 := by
    rw [landweberReg_apply, hfloor, ContinuousLinearMap.mul_landweberFilter, sub_sub_cancel]
    have hprod : ∏ _j ∈ Finset.range 10, (1 - δ₁ _j * (1 : ℝ)) = (99 / 100 : ℝ) ^ 10 := by
      simp [δ₁]
      norm_num
    rw [hprod, abs_of_nonneg (by positivity)]
  have hbern : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 10 := by
    have h := one_add_mul_le_pow (a := -(1 / 100 : ℝ)) (by norm_num) 10
    norm_num at h ⊢
  have hfail₁ : ((2 : ℝ) ^ (2 : ℝ)) * (1 / 10 : ℝ) ^ (2 : ℝ) <
      |1 - (1 : ℝ) * landweberReg δ₁ (1 / 10) 1| * (1 : ℝ) ^ (2 : ℝ) := by
    rw [hres₁, Real.one_rpow, mul_one]
    have hlhs : ((2 : ℝ) ^ (2 : ℝ)) * (1 / 10 : ℝ) ^ (2 : ℝ) = (4 / 100 : ℝ) := by norm_num
    rw [hlhs]
    linarith
  have hnotq₁ : ¬ HasQualification 1 (landweberReg δ₁) 2 ((2 : ℝ) ^ (2 : ℝ)) := by
    intro hq
    rw [hasQualification_iff] at hq
    exact not_lt_of_ge (hq.2.2 (1 / 10) (by norm_num) 1 (by norm_num)) hfail₁
  exact ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩, hreg₀, hfail₀, hnotq₀,
    fun _ ↦ ⟨by norm_num [δ₁], by norm_num [δ₁]⟩, hreg₁, by norm_num, by norm_num, hfail₁, hnotq₁⟩

/-! ### 6. Erratum 5: Mixed Empirical/Population Landweber Bias (`paper_CDE.tex` line 568) -/

/-- **Erratum 5 (Mixed empirical/population Landweber bias bound, `paper_CDE.tex` line 568)**:
on the 2-point Kronecker RKHS (`κ = 1`) with uniform probability measure `μZ`, constant step size
`δ = fun _ ↦ 1` (`HasQualification 1 (landweberReg δ) 1 1`), source element
`u = scalarKerVec H 0`, `f₀ = L_H u = (L_H ^ (1 : ℝ)) u`, and 1-point sample `zSample = ![1]`:
since `L̂ f₀ = 0`, we have `(1 - L̂ ∘ g_t(L̂)) f₀ = f₀` for every `t : ℕ`, so the claimed bound
`‖I_k ((1 - L̂ ∘ g_t(L̂)) f₀)‖ ≤ ‖I_k u‖ * 1 * (t : ℝ) ^ (-1 : ℝ)` fails at `t = 0` and for all
`t ≥ 3`. -/
theorem erratum_landweber_mixed_bias_line_568 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 2) ℝ) (μZ : Measure (Fin 2)) (_ : IsProbabilityMeasure μZ)
      (hκ : (0 : ℝ) ≤ 1) (hbound : ∀ z : Fin 2, RKHS.scalarKernel H z z ≤ 1 ^ 2)
      (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 2 ↦ f z) μZ),
      let δ : ℕ → ℝ := fun _ ↦ 1
      let I_k := RKHS.inclusionL2 H μZ hκ hbound hmeas
      let L_H := RKHS.integralOpH H μZ hκ hbound hmeas
      let u := RKHS.scalarKerVec H 0
      let f₀ := L_H u
      let zSample : Fin 1 → Fin 2 := ![1]
      let Lhat := RKHS.empiricalCovOp H zSample
      IsRegulariser 1 (landweberReg δ) ((1 : ℝ) ^ 2)⁻¹ 1 1 ∧
      HasQualification 1 (landweberReg δ) 1 1 ∧
      f₀ = (L_H ^ (1 : ℝ)) u ∧
      I_k f₀ = (RKHS.integralOpL2 H μZ hκ hbound hmeas ^ (1 : ℝ)) (I_k u) ∧
      (∀ (t : ℕ)
        (hbd : ∃ C : ℝ, ∀ μ : ℝ,
          Module.End.HasEigenvalue (Lhat : Module.End ℝ H) μ →
            |ContinuousLinearMap.landweberFilter δ t μ| ≤ C),
        ((1 : H →L[ℝ] H) - Lhat.comp (compactFunCalc Lhat
          (RKHS.isCompactOperator_empiricalCovOp H zSample)
          (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
          (ContinuousLinearMap.landweberFilter δ t) hbd)) f₀ = f₀ ∧
        ‖I_k (((1 : H →L[ℝ] H) - Lhat.comp (compactFunCalc Lhat
          (RKHS.isCompactOperator_empiricalCovOp H zSample)
          (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
          (ContinuousLinearMap.landweberFilter δ t) hbd)) f₀)‖ =
            (2 * Real.sqrt 2)⁻¹ ∧
        ((t = 0 ∨ 3 ≤ t) →
          ‖I_k u‖ * 1 * (t : ℝ) ^ (-1 : ℝ) <
            ‖I_k (((1 : H →L[ℝ] H) - Lhat.comp (compactFunCalc Lhat
              (RKHS.isCompactOperator_empiricalCovOp H zSample)
              (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
              (ContinuousLinearMap.landweberFilter δ t) hbd)) f₀)‖)) := by
  let H := TwoPtRKHS
  let μZ := twoPtMeasure
  have hprob : IsProbabilityMeasure μZ := twoPtMeasure_isProb
  have hκ : (0 : ℝ) ≤ 1 := zero_le_one
  have hbound : ∀ z : Fin 2, RKHS.scalarKernel H z z ≤ 1 ^ 2 := twoPt_bound
  have hmeas : ∀ f : H, AEStronglyMeasurable (fun z : Fin 2 ↦ f z) μZ := twoPt_meas
  let δ : ℕ → ℝ := fun _ ↦ 1
  let I_k := RKHS.inclusionL2 H μZ hκ hbound hmeas
  let L_H := RKHS.integralOpH H μZ hκ hbound hmeas
  let L_L2 := RKHS.integralOpL2 H μZ hκ hbound hmeas
  let u := RKHS.scalarKerVec H 0
  let f₀ := L_H u
  let zSample : Fin 1 → Fin 2 := ![1]
  let Lhat := RKHS.empiricalCovOp H zSample
  have hreg : IsRegulariser 1 (landweberReg δ) ((1 : ℝ) ^ 2)⁻¹ 1 1 :=
    isRegulariser_landweber zero_lt_one (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num)
  have hqual : HasQualification 1 (landweberReg δ) 1 1 := by
    rw [hasQualification_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun lam hlam σ hσ ↦ ?_⟩
    set t : ℕ := Nat.floor (1 / lam)
    have hlam_lt : (1 : ℝ) < 1 / lam := (one_lt_div hlam.1).mpr (by simpa using hlam.2)
    have ht_ge1 : 1 ≤ t := Nat.floor_pos.mpr hlam_lt.le
    have hqt := landweber_qualification_t zero_lt_one zero_lt_one (δ := δ)
      (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [δ]) zero_lt_one ht_ge1 hσ
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_ge1
    have hlt_exp : 1 / lam < Real.exp 1 * (t : ℝ) := by
      have hfl : 1 / lam < (t : ℝ) + 1 := Nat.lt_floor_add_one (1 / lam)
      have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h1_le_t : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht_ge1
      nlinarith
    have hinv_lt : (Real.exp 1 * (t : ℝ))⁻¹ < lam := by
      have hpos : 0 < 1 / lam := div_pos zero_lt_one hlam.1
      calc (Real.exp 1 * (t : ℝ))⁻¹ < (1 / lam)⁻¹ := inv_strictAnti₀ hpos hlt_exp
        _ = lam := by simp
    have hrhs_eq : (1 / (Real.exp 1 * 1)) ^ (1 : ℝ) * (t : ℝ) ^ (-1 : ℝ) =
        (Real.exp 1 * (t : ℝ))⁻¹ := by
      rw [Real.rpow_one, Real.rpow_neg ht_pos.le, Real.rpow_one, mul_one, one_div, mul_inv]
    rw [Real.rpow_one] at hqt
    rw [landweberReg_apply, one_mul, Real.rpow_one, Real.rpow_one]
    exact hqt.trans (hrhs_eq ▸ hinv_lt.le)
  have hf₀_rpow : f₀ = (L_H ^ (1 : ℝ)) u := by
    have hnonneg : 0 ≤ L_H := RKHS.nonneg_integralOpH hκ hbound hmeas
    rw [CFC.rpow_one L_H hnonneg]
  have hIkf₀_rpow : I_k f₀ = (L_L2 ^ (1 : ℝ)) (I_k u) := by
    have hnonneg : 0 ≤ L_L2 := RKHS.nonneg_integralOpL2 hκ hbound hmeas
    rw [CFC.rpow_one L_L2 hnonneg]
    dsimp only [f₀, L_H, L_L2]
    rw [RKHS.integralOpH_def, RKHS.integralOpL2_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
  have hL_H_u : f₀ = (1 / 2 : ℝ) • u := by
    dsimp only [f₀, L_H]
    rw [twoPt_integralOpH]
    rfl
  have hu0 : u 0 = 1 := by simp [u, H, twoPt_scalarKernel]
  have hu1 : u 1 = 0 := by simp [u, H, twoPt_scalarKernel]
  have hnorm_Iku : ‖I_k u‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖I_k u‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [twoPt_norm_inclusionL2_sq u, hu0, hu1]
      norm_num [inv_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hnorm_Ikf₀ : ‖I_k f₀‖ = (2 * Real.sqrt 2)⁻¹ := by
    rw [hL_H_u, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hnorm_Iku,
      mul_inv]
    ring
  have hLhat_f₀ : Lhat f₀ = 0 := by
    rw [hL_H_u, map_smul]
    dsimp only [Lhat]
    rw [RKHS.empiricalCovOp_eq_average_rankOneKer]
    simp [zSample, RKHS.rankOneKer_apply, hu1]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, μZ, hprob, hκ, hbound,
    hmeas, hreg, hqual, hf₀_rpow, hIkf₀_rpow, fun t hbd ↦ ?_⟩
  have hG : compactFunCalc Lhat (RKHS.isCompactOperator_empiricalCovOp H zSample)
      (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
      (ContinuousLinearMap.landweberFilter δ t) hbd f₀ =
      ContinuousLinearMap.landweberFilter δ t 0 • f₀ :=
    ContinuousLinearMap.compactFunCalc_apply_of_apply_eq_smul _ _ _ hbd
      (by rw [hLhat_f₀, zero_smul])
  have hres : ((1 : H →L[ℝ] H) - Lhat.comp (compactFunCalc Lhat
      (RKHS.isCompactOperator_empiricalCovOp H zSample)
      (RKHS.isSelfAdjoint_empiricalCovOp H zSample)
      (ContinuousLinearMap.landweberFilter δ t) hbd)) f₀ = f₀ := by
    rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, hG, map_smul, hLhat_f₀,
      smul_zero, sub_zero]
  refine ⟨hres, ?_, ?_⟩
  · rw [hres, hnorm_Ikf₀]
  · intro ht
    rw [hres, hnorm_Ikf₀, hnorm_Iku]
    have hsqrt_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    rcases ht with rfl | ht3
    · simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0), mul_zero]
      positivity
    · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hinv : (t : ℝ) ^ (-1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_one]
        exact inv_anti₀ (by norm_num) (by exact_mod_cast ht3)
      calc (Real.sqrt 2)⁻¹ * 1 * (t : ℝ) ^ (-1 : ℝ)
          ≤ (Real.sqrt 2)⁻¹ * (3 : ℝ)⁻¹ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hinv hsqrt_pos.le
        _ < (Real.sqrt 2)⁻¹ * (2 : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_left (by norm_num) hsqrt_pos
        _ = (2 * Real.sqrt 2)⁻¹ := by rw [mul_inv]; ring

/-! ### 7. Erratum 6: Landweber `α^{(t)}, β^{(t)}` Sign/Factor (`paper_CDE.tex` lines 570–575) -/

/-- **Erratum 6 (Sign and factor-of-2 errors in Landweber `α^{(t)}, β^{(t)}`, `paper_CDE.tex`
lines 570–575)**: on the 1-point RKHS (`κ = 1`) with `nZ = 1`, `nV = 1`, `zSample = ![0]`,
`vSample = ![0]`, `ℓ = fun _ ↦ scalarKerVec H 0`, `δ = fun _ ↦ 1`, and `f₀ = 0`, the paper's
formulas give `β_paper(1) = -2`, `α_paper(1) = 0`, and `grsAnsatz ... 0 α_paper(1) β_paper(1) =
(-2) • e₀`, whereas `landweberIterate H ℓ zSample vSample δ 0 1 = e₀ ≠ (-2) • e₀` (and at
`t = 2`, `landweberIterate ... 2 = e₀ ≠ 0 = grsAnsatz ... 0 (α_paper 2) (β_paper 2)`). -/
theorem erratum_landweber_beta_sign_lines_570_575 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H (Fin 1) ℝ),
      (∀ z : Fin 1, RKHS.scalarKernel H z z ≤ (1 : ℝ) ^ 2) ∧
      let zSample : Fin 1 → Fin 1 := ![0]
      let vSample : Fin 1 → Fin 1 := ![0]
      let ℓ : Fin 1 → H := fun _ ↦ RKHS.scalarKerVec H 0
      let δ : ℕ → ℝ := fun _ ↦ 1
      let F₀ : Fin 1 → ℝ := fun i ↦ (0 : H) (zSample i)
      let K : Matrix (Fin 1) (Fin 1) ℝ :=
        Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
      let B_hat : Fin 1 → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
      let β_paper : ℕ → ℝ := fun t ↦ -(2 / ((1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range t, δ i
      let α_paper : ℕ → (Fin 1 → ℝ) := Nat.rec 0 fun t α ↦
        α - ((2 * δ t) / ((1 : ℕ) : ℝ)) • (F₀ + K *ᵥ α + (((1 : ℕ) : ℝ) * β_paper t) • B_hat)
      β_paper 1 = -2 ∧
      α_paper 1 = 0 ∧
      landweberIterate H ℓ zSample vSample δ 0 1 = RKHS.scalarKerVec H 0 ∧
      grsAnsatz H ℓ zSample vSample 0 (α_paper 1) (β_paper 1) =
        (-2 : ℝ) • RKHS.scalarKerVec H 0 ∧
      landweberIterate H ℓ zSample vSample δ 0 1 ≠
        grsAnsatz H ℓ zSample vSample 0 0 (-2) ∧
      landweberIterate H ℓ zSample vSample δ 0 1 ≠
        grsAnsatz H ℓ zSample vSample 0 (α_paper 1) (β_paper 1) ∧
      landweberIterate H ℓ zSample vSample δ 0 2 = RKHS.scalarKerVec H 0 ∧
      grsAnsatz H ℓ zSample vSample 0 (α_paper 2) (β_paper 2) = 0 ∧
      landweberIterate H ℓ zSample vSample δ 0 2 ≠
        grsAnsatz H ℓ zSample vSample 0 (α_paper 2) (β_paper 2) := by
  let H := OnePtRKHS 1
  let e₀ := RKHS.scalarKerVec H 0
  let zSample : Fin 1 → Fin 1 := ![0]
  let vSample : Fin 1 → Fin 1 := ![0]
  let ℓ : Fin 1 → H := fun _ ↦ e₀
  let δ : ℕ → ℝ := fun _ ↦ 1
  let F₀ : Fin 1 → ℝ := fun i ↦ (0 : H) (zSample i)
  let K : Matrix (Fin 1) (Fin 1) ℝ :=
    Matrix.of fun i j ↦ RKHS.scalarKernel H (zSample i) (zSample j)
  let B_hat : Fin 1 → ℝ := fun i ↦ empRHS ℓ vSample (zSample i)
  let β_paper : ℕ → ℝ := fun t ↦ -(2 / ((1 : ℕ) : ℝ)) * ∑ i ∈ Finset.range t, δ i
  let α_paper : ℕ → (Fin 1 → ℝ) := Nat.rec 0 fun t α ↦
    α - ((2 * δ t) / ((1 : ℕ) : ℝ)) • (F₀ + K *ᵥ α + (((1 : ℕ) : ℝ) * β_paper t) • B_hat)
  have hnorm_e₀ : ‖e₀‖ = 1 := onePt_norm_kerVec zero_le_one
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := hnorm_e₀
    rw [h0, norm_zero] at h1
    norm_num at h1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, H, onePt_scalarKernel]
  have hempRHS : empRHS ℓ vSample = e₀ := by
    rw [empRHS_def]
    simp [ℓ]
  have hF₀ : F₀ = 0 := by ext i; simp [F₀]
  have hB_hat : B_hat = fun _ ↦ (1 : ℝ) := by
    ext i
    fin_cases i
    simp [B_hat, hempRHS, zSample, he₀_0]
  have hβ0 : β_paper 0 = 0 := by simp [β_paper]
  have hβ1 : β_paper 1 = -2 := by norm_num [β_paper, δ]
  have hβ2 : β_paper 2 = -4 := by norm_num [β_paper, δ, Finset.sum_range_succ]
  have hα0 : α_paper 0 = 0 := rfl
  have hα1 : α_paper 1 = 0 := by
    change α_paper 0 - ((2 * δ 0) / ((1 : ℕ) : ℝ)) •
        (F₀ + K *ᵥ α_paper 0 + (((1 : ℕ) : ℝ) * β_paper 0) • B_hat) = 0
    rw [hα0, hF₀, hβ0]
    simp
  have hα2 : α_paper 2 = fun _ ↦ (4 : ℝ) := by
    change α_paper 1 - ((2 * δ 1) / ((1 : ℕ) : ℝ)) •
        (F₀ + K *ᵥ α_paper 1 + (((1 : ℕ) : ℝ) * β_paper 1) • B_hat) = fun _ ↦ 4
    rw [hα1, hF₀, hβ1, hB_hat]
    ext i
    fin_cases i
    simp [δ]
    norm_num
  have hit1 : landweberIterate H ℓ zSample vSample δ 0 1 = e₀ := by
    rw [landweberIterate_succ, landweberIterate_zero, map_zero, zero_sub, hempRHS]
    simp [δ]
  have hit2 : landweberIterate H ℓ zSample vSample δ 0 2 = e₀ := by
    rw [landweberIterate_succ, hit1, onePt_empiricalCovOp_apply]
    simp only [δ, zSample, Matrix.cons_val_zero, he₀_0, one_smul, hempRHS]
    dsimp only [e₀]
    rw [sub_self, sub_zero]
  have hans1 : grsAnsatz H ℓ zSample vSample 0 (α_paper 1) (β_paper 1) = (-2 : ℝ) • e₀ := by
    rw [hα1, hβ1, grsAnsatz_def, hempRHS]
    simp
  have hans0_2 : grsAnsatz H ℓ zSample vSample 0 0 (-2) = (-2 : ℝ) • e₀ := by
    rw [grsAnsatz_def, hempRHS]
    simp
  have hans2 : grsAnsatz H ℓ zSample vSample 0 (α_paper 2) (β_paper 2) = 0 := by
    rw [hα2, hβ2, grsAnsatz_def, hempRHS]
    simp only [zero_add, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, zSample, Matrix.cons_val_zero, Nat.cast_one, mul_one]
    dsimp only [e₀]
    rw [← add_smul]
    norm_num
  have hne1 : e₀ ≠ (-2 : ℝ) • e₀ := fun heq ↦ by
    have h0 : (1 - (-2 : ℝ)) • e₀ = 0 := by
      rw [sub_smul, one_smul, ← heq, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · norm_num at h
    · exact he₀_ne h
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, onePt_bound 1,
    hβ1, hα1, hit1, hans1, ?_, ?_, hit2, hans2, ?_⟩
  · rwa [hit1, hans0_2]
  · rwa [hit1, hans1]
  · rwa [hit2, hans2]

/-! ### 7. Strict Inequalities in Definition 2.1 (`paper_CDE.tex`, lines 459, 526, 555–556) -/

/-- Literal strict-inequality formulation of Definition 2.1 (`paper_CDE.tex`, line 459),
testing suprema over `σ ∈ (0, κ²]` even when `λ` is restricted to the open interval `(0, κ²)`. -/
def IsStrictDef21Regulariser (κ : ℝ) (g : ℝ → ℝ → ℝ) (B D γ : ℝ) : Prop :=
  0 < B ∧ 0 < D ∧ 0 < γ ∧
    ∀ lam ∈ Set.Ioo 0 (κ ^ 2),
      sSup ((fun σ ↦ |σ * g lam σ|) '' Set.Ioc 0 (κ ^ 2)) < D ∧
      sSup ((fun σ ↦ |g lam σ|) '' Set.Ioc 0 (κ ^ 2)) < B / lam ∧
      sSup ((fun σ ↦ |1 - σ * g lam σ|) '' Set.Ioc 0 (κ ^ 2)) < γ

/-- **Erratum #7 (`paper_CDE.tex`, lines 459, 526, 555–556)**: literal strict suprema `< D`,
`< B / λ`, and `< γ` over `0 < σ ≤ κ²` fail for both Tikhonov (`B = D = γ = 1`) and Landweber
(`B = κ⁻², D = γ = 1`):
1. For Tikhonov on any `κ > 0` (witnessed on `OnePtRKHS 1` with `κ = 1, λ = 1 / 2`),
   `sSup_{0 < σ ≤ 1} |1 - σ g_{1/2}(σ)| = 1` and `sSup_{0 < σ ≤ 1} |g_{1/2}(σ)| = 2 = 1 / (1/2)`.
2. For Landweber with `κ = 2` and `δ ≡ 1 / 4` (realized on `OnePtRKHS 2` where
   `‖L̂‖ = k(0, 0) = 4 = κ²`), `IsRegulariser 2 (landweberReg δ) (1 / 4) 1 1` holds, yet at
   `λ = 1 ∈ (0, 4)` (`t = 1`) the eigenvalue `σ = 4` gives `|4 * g_1(4)| = 1`, and at
   `λ = 2 ∈ (0, 4)` (`t = 0`) every `σ ∈ (0, 4]` has `|1 - σ g_2(σ)| = 1`. -/
theorem erratum_def21_strict_inequalities :
    IsRegulariser 1 tikhonovFilter 1 1 1 ∧
      ¬ IsStrictDef21Regulariser 1 tikhonovFilter 1 1 1 ∧
      sSup ((fun σ ↦ |1 - σ * tikhonovFilter (1 / 2 : ℝ) σ|) '' Set.Ioc 0 ((1 : ℝ) ^ 2)) = 1 ∧
      sSup ((fun σ ↦ |tikhonovFilter (1 / 2 : ℝ) σ|) '' Set.Ioc 0 ((1 : ℝ) ^ 2)) =
        1 / (1 / 2 : ℝ) ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (_ : RKHS ℝ H (Fin 1) ℝ),
        (∀ z : Fin 1, RKHS.scalarKernel H z z ≤ (2 : ℝ) ^ 2) ∧
        ‖RKHS.empiricalCovOp H (fun _ : Fin 1 ↦ (0 : Fin 1))‖ = (2 : ℝ) ^ 2 ∧
        let δ : ℕ → ℝ := fun _ ↦ ((2 : ℝ) ^ 2)⁻¹
        (∀ i : ℕ, δ i ∈ Set.Icc 0 ((2 : ℝ) ^ 2)⁻¹) ∧
        IsRegulariser 2 (landweberReg δ) ((2 : ℝ) ^ 2)⁻¹ 1 1 ∧
        ¬ IsStrictDef21Regulariser 2 (landweberReg δ) ((2 : ℝ) ^ 2)⁻¹ 1 1 ∧
        |(2 : ℝ) ^ 2 * landweberReg δ 1 ((2 : ℝ) ^ 2)| = 1 ∧
        ∀ σ ∈ Set.Ioc 0 ((2 : ℝ) ^ 2), |1 - σ * landweberReg δ 2 σ| = 1) := by
  have hres_eq (σ : ℝ) (hpos : 0 < σ + (1 / 2 : ℝ)) :
      1 - σ * tikhonovFilter (1 / 2 : ℝ) σ = (1 / 2 : ℝ) / (σ + 1 / 2) := by
    rw [tikhonovFilter_apply, ← div_eq_mul_inv, one_sub_div hpos.ne', add_sub_cancel_left]
  let S_res : Set ℝ :=
    (fun σ ↦ |1 - σ * tikhonovFilter (1 / 2 : ℝ) σ|) '' Set.Ioc 0 ((1 : ℝ) ^ 2)
  have hS_res_bdd : BddAbove S_res := by
    refine ⟨1, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    dsimp only
    have hpos : 0 < σ + (1 / 2 : ℝ) := by linarith [hσ.1]
    rw [hres_eq σ hpos, abs_of_nonneg (div_nonneg (by norm_num) hpos.le), div_le_one hpos]
    linarith [hσ.1]
  have hS_res_eq : sSup S_res = 1 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨|1 - 1 * tikhonovFilter (1 / 2 : ℝ) 1|, 1, ⟨zero_lt_one, by norm_num⟩, rfl⟩
        ?_
      rintro _ ⟨σ, hσ, rfl⟩
      dsimp only
      have hpos : 0 < σ + (1 / 2 : ℝ) := by linarith [hσ.1]
      rw [hres_eq σ hpos, abs_of_nonneg (div_nonneg (by norm_num) hpos.le), div_le_one hpos]
      linarith [hσ.1]
    · by_contra hnot
      have hlt : sSup S_res < 1 := not_le.mp hnot
      let s : ℝ := max (sSup S_res) 0
      have hs0 : 0 ≤ s := le_max_right _ _
      have hs1 : s < 1 := max_lt hlt zero_lt_one
      let σ : ℝ := min 1 ((1 - s) / 4)
      have hσ0 : 0 < σ := lt_min zero_lt_one (div_pos (sub_pos.mpr hs1) (by norm_num))
      have hσ_mem : σ ∈ Set.Ioc 0 ((1 : ℝ) ^ 2) := ⟨hσ0, (min_le_left _ _).trans_eq (by norm_num)⟩
      have hpos : 0 < σ + (1 / 2 : ℝ) := by linarith
      have hval_lt : s < |1 - σ * tikhonovFilter (1 / 2 : ℝ) σ| := by
        rw [hres_eq σ hpos, abs_of_nonneg (div_nonneg (by norm_num) hpos.le), lt_div_iff₀ hpos]
        have hσ_le : σ ≤ (1 - s) / 4 := min_le_right _ _
        nlinarith
      have hle_sup := le_csSup hS_res_bdd ⟨σ, hσ_mem, rfl⟩
      linarith [le_max_left (sSup S_res) 0]
  let S_flt : Set ℝ :=
    (fun σ ↦ |tikhonovFilter (1 / 2 : ℝ) σ|) '' Set.Ioc 0 ((1 : ℝ) ^ 2)
  have hS_flt_bdd : BddAbove S_flt := by
    refine ⟨2, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    dsimp only
    have hpos : 0 < σ + (1 / 2 : ℝ) := by linarith [hσ.1]
    rw [tikhonovFilter_apply, abs_of_pos (inv_pos.mpr hpos), inv_le_comm₀ hpos (by norm_num)]
    linarith [hσ.1]
  have hS_flt_eq : sSup S_flt = 1 / (1 / 2 : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨|tikhonovFilter (1 / 2 : ℝ) 1|, 1, ⟨zero_lt_one, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨σ, hσ, rfl⟩
      dsimp only
      have hpos : 0 < σ + (1 / 2 : ℝ) := by linarith [hσ.1]
      rw [tikhonovFilter_apply, abs_of_pos (inv_pos.mpr hpos)]
      have hle : (σ + 1 / 2)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [hσ.1])
      linarith
    · by_contra hnot
      have hlt : sSup S_flt < 1 / (1 / 2 : ℝ) := not_le.mp hnot
      have hs_lt : sSup S_flt < 2 := by norm_num at hlt; exact hlt
      let s : ℝ := max (sSup S_flt) (1 / 2)
      have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hs2 : s < 2 := max_lt hs_lt (by norm_num)
      let σ : ℝ := min 1 ((2 - s) / 8)
      have hσ0 : 0 < σ := lt_min zero_lt_one (div_pos (sub_pos.mpr hs2) (by norm_num))
      have hσ_mem : σ ∈ Set.Ioc 0 ((1 : ℝ) ^ 2) := ⟨hσ0, (min_le_left _ _).trans_eq (by norm_num)⟩
      have hpos : 0 < σ + (1 / 2 : ℝ) := by linarith
      have hval_lt : s < |tikhonovFilter (1 / 2 : ℝ) σ| := by
        rw [tikhonovFilter_apply, abs_of_pos (inv_pos.mpr hpos), ← one_div, lt_div_iff₀ hpos]
        have hσ_le : σ ≤ (2 - s) / 8 := min_le_right _ _
        nlinarith
      have hle_sup := le_csSup hS_flt_bdd ⟨σ, hσ_mem, rfl⟩
      linarith [le_max_left (sSup S_flt) (1 / 2)]
  have htik_not : ¬ IsStrictDef21Regulariser 1 tikhonovFilter 1 1 1 := by
    intro ⟨_, _, _, hbd⟩
    have hhalf := (hbd (1 / 2) ⟨by norm_num, by norm_num⟩).2.2
    change sSup S_res < 1 at hhalf
    linarith [hS_res_eq]
  have hcov_norm : ‖RKHS.empiricalCovOp (OnePtRKHS 2) (fun _ : Fin 1 ↦ (0 : Fin 1))‖ =
      (2 : ℝ) ^ 2 := by
    rw [RKHS.empiricalCovOp_eq_average_rankOneKer]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      inv_one, one_smul, RKHS.opNorm_rankOneKer, onePt_scalarKernel]
  let δ : ℕ → ℝ := fun _ ↦ ((2 : ℝ) ^ 2)⁻¹
  have hδ_mem : ∀ i : ℕ, δ i ∈ Set.Icc 0 ((2 : ℝ) ^ 2)⁻¹ := fun _ ↦ ⟨by norm_num, le_rfl⟩
  have hreg_lw : IsRegulariser 2 (landweberReg δ) ((2 : ℝ) ^ 2)⁻¹ 1 1 :=
    isRegulariser_landweber (by norm_num) (fun i ↦ (hδ_mem i).1) (fun i ↦ (hδ_mem i).2)
  have hlw_sig4 : |(2 : ℝ) ^ 2 * landweberReg δ 1 ((2 : ℝ) ^ 2)| = 1 := by
    have hfl : Nat.floor (1 / (1 : ℝ)) = 1 := by norm_num
    rw [landweberReg_apply, hfl, ContinuousLinearMap.landweberFilter_succ,
      ContinuousLinearMap.landweberFilter_zero]
    norm_num [δ]
  have hlw_t0 : ∀ σ ∈ Set.Ioc 0 ((2 : ℝ) ^ 2), |1 - σ * landweberReg δ 2 σ| = 1 := by
    intro σ _
    have hfl : Nat.floor (1 / (2 : ℝ)) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    rw [landweberReg_apply, hfl, ContinuousLinearMap.landweberFilter_zero]
    norm_num
  have hlw_not : ¬ IsStrictDef21Regulariser 2 (landweberReg δ) ((2 : ℝ) ^ 2)⁻¹ 1 1 := by
    intro ⟨_, _, _, hbd⟩
    have hlam1 := (hbd 1 ⟨by norm_num, by norm_num⟩).1
    have hbdd_lw : BddAbove ((fun σ ↦ |σ * landweberReg δ 1 σ|) '' Set.Ioc 0 ((2 : ℝ) ^ 2)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨σ, hσ, rfl⟩
      exact ((isRegulariser_iff _ _ _ _ _).mp hreg_lw).2.2.2 1 ⟨by norm_num, by norm_num⟩ σ
        ⟨hσ.1.le, hσ.2⟩ |>.1
    have hmem : (1 : ℝ) ∈ (fun σ ↦ |σ * landweberReg δ 1 σ|) '' Set.Ioc 0 ((2 : ℝ) ^ 2) :=
      ⟨(2 : ℝ) ^ 2, ⟨by norm_num, le_rfl⟩, hlw_sig4⟩
    have hle1 : 1 ≤ sSup ((fun σ ↦ |σ * landweberReg δ 1 σ|) '' Set.Ioc 0 ((2 : ℝ) ^ 2)) :=
      le_csSup hbdd_lw hmem
    linarith
  refine ⟨isRegulariser_tikhonov 1, htik_not, hS_res_eq, hS_flt_eq,
    OnePtRKHS 2, inferInstance, inferInstance, inferInstance, inferInstance,
    onePt_bound 2, hcov_norm, hδ_mem, hreg_lw, hlw_not, hlw_sig4, hlw_t0⟩

end ErrataWitnesses

end Papers.arxiv_2605_09717
