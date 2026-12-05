module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.Lp.WeakStarExt
public import Papers.arxiv_2609_24614.Defs

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Determinant

/-!
# Automorphism-Induced Unitary Operators, Weak-$*$ Limits, and Necessity in Theorem 1.1

Formalizes Section 2 (Lemmas 2.1–2.3) and Section 3.1 (the necessity implication
`(i) ⇒ (ii)` of Theorem 1.1) of Guangfu Cao, Li He, and Shuqing Zhang,
*Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Möbius change of variables**: complex derivative, real Jacobian determinant
   $|\det D\sigma_a(w)| = (1 - |a|^2)^2 / |1 - \overline{a} w|^4$, quasi-measure-preservation, and
   area change-of-variables formulas on `Complex.diskAreaMeasure`.
2. **Automorphism-induced unitary operator $U_a$** (`bergmanUnitary`): unitary involutive
   isometry $(U_a f)(w) = f(\sigma_a(w)) \sigma_a'(w)$ on $A^2(\mathbb{D})$ and the Toeplitz
   covariance identity $\langle U_a g, T_\varphi U_a f \rangle$.
3. **Weak null convergence of $U_a p$**: $U_a p \rightharpoonup 0$ in $A^2(\mathbb{D})$ as
   $|a| \to 1^-$ for every analytic polynomial $p$.
4. **Pullback symbols and Stone–Weierstrass $L^1$ density**: $\varphi \circ \sigma_a \in L^\infty$
   with $\|\varphi \circ \sigma_a\|_\infty \le \|\varphi\|_\infty$, and density of mixed
   monomials $w^m \overline{w}^n$ in $L^1(\mathbb{D}, \mathrm{d}A)$.
5. **Weak-$*$ convergence $\varphi \circ \sigma_a \overset{w^*}{\longrightarrow} 0$**: for any
   compact Toeplitz operator $T_\varphi$, $\varphi \circ \sigma_a \to 0$ weak-$*$ in
   $L^\infty(\mathbb{D})$.
6. **Necessity in Theorem 1.1 (`(i) ⇒ (ii)`)**: compactness of $T_\varphi$ implies vanishing of
   pseudohyperbolic averages $M_\rho \varphi(a)$ ($\rho \in (0, 1)$) and Bergman metric disk
   averages ($r > 0$) as $|a| \to 1^-$.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 2 (`\label{lem:unitary}`, `\label{eq:covariance}`): `bergmanUnitary`,
    `bergmanUnitary_involutive`, `inner_bergmanToeplitz_bergmanUnitary`.
  - Section 2 (`\label{lem:weak}`): `tendsto_inner_bergmanUnitary_monomial`,
    `tendsto_inner_bergmanUnitary_poly`.
  - Section 2 (`\label{lem:weakstar}`, `\label{eq:weakstar}`, `\label{eq:test}`):
    `compMobiusInvolutionLp`, `norm_compMobiusInvolutionLp_le`, `mixedMonomialLp`,
    `dense_span_mixedMonomialLp`, `weakStarTendsto_compMobiusInvolutionLp_zero`,
    `tendsto_integral_compMobiusInvolution_zero`.
  - Section 3.1 (`\label{sec:necessity}`, Theorem 1.1 `(i) ⇒ (ii)`, `\label{eq:bergman}`,
    `\label{eq:main}`): `bergmanDiskAvgFun_eq_integral_mobiusInvolution`,
    `tendsto_bergmanDiskAvgFun_zero_of_isCompactOperator`,
    `tendsto_bergmanMetricAvgFun_zero_of_isCompactOperator`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2609_24614

/-! ### 1. Möbius Automorphism Derivative, Jacobian, and Change of Variables -/

section MobiusChangeOfVariables

private lemma measurable_mobiusInvolution (a : ℂ) :
    Measurable (Complex.mobiusInvolution a) := by
  have hdef : Complex.mobiusInvolution a = fun z ↦ (a - z) / (1 - star a * z) :=
    funext (Complex.mobiusInvolution_def a)
  rw [hdef]; fun_prop

private lemma setIntegral_ball_diskAreaMeasure_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) :
    ∫ z in ball (0 : ℂ) 1, g z ∂Complex.diskAreaMeasure = ∫ z, g z ∂Complex.diskAreaMeasure := by
  rw [← integral_indicator isOpen_ball.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
  exact indicator_of_mem hz g

/-- Complex derivative of `Complex.mobiusInvolution a` on `closedBall (0 : ℂ) 1` for
`a ∈ ball (0 : ℂ) 1`. -/
theorem deriv_mobiusInvolution {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    deriv (Complex.mobiusInvolution a) w = -(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * w) ^ 2 :=
  (Complex.hasDerivAt_mobiusInvolution
    (Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha)
      (mem_closedBall_zero_iff.mp hw))).deriv

/-- Modulus of the complex derivative of `Complex.mobiusInvolution a` on `closedBall (0 : ℂ) 1`. -/
theorem norm_deriv_mobiusInvolution {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖deriv (Complex.mobiusInvolution a) w‖ = (1 - ‖a‖ ^ 2) / ‖1 - star a * w‖ ^ 2 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  rw [deriv_mobiusInvolution ha hw, norm_div, norm_neg, norm_pow,
    show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by nlinarith [norm_nonneg a])]

/-- Squared modulus of the complex derivative of `Complex.mobiusInvolution a` on
`closedBall (0 : ℂ) 1`. -/
theorem norm_deriv_mobiusInvolution_sq {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖deriv (Complex.mobiusInvolution a) w‖ ^ 2 = (1 - ‖a‖ ^ 2) ^ 2 / ‖1 - star a * w‖ ^ 4 := by
  rw [norm_deriv_mobiusInvolution ha hw, div_pow, ← pow_mul]

/-- Real Jacobian determinant `|(fderiv ℝ (Complex.mobiusInvolution a) w).det|` on
`closedBall (0 : ℂ) 1`. -/
theorem abs_det_fderiv_mobiusInvolution {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    |(fderiv ℝ (Complex.mobiusInvolution a) w).det| =
      (1 - ‖a‖ ^ 2) ^ 2 / ‖1 - star a * w‖ ^ 4 := by
  have hden : 1 - star a * w ≠ 0 :=
    Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha) (mem_closedBall_zero_iff.mp hw)
  have hd := Complex.hasDerivAt_mobiusInvolution hden
  have hf := hd.hasFDerivAt.restrictScalars ℝ
  rw [hf.fderiv, ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
    ContinuousLinearMap.det_restrictScalars_smulRight_one,
    abs_of_nonneg (sq_nonneg _), ← hd.deriv, norm_deriv_mobiusInvolution_sq ha hw]

/-- Chain-rule identity `σ_a'(σ_a(w)) * σ_a'(w) = 1` on `ball (0 : ℂ) 1`. -/
theorem deriv_mobiusInvolution_comp {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w) *
      deriv (Complex.mobiusInvolution a) w = 1 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hdiff := Complex.differentiableOn_mobiusInvolution ha1
  have hσw := Complex.mapsTo_mobiusInvolution_ball ha hw
  have hd1 := (hdiff.differentiableAt (isOpen_ball.mem_nhds hσw)).hasDerivAt
  have hd2 := (hdiff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hev : (Complex.mobiusInvolution a ∘ Complex.mobiusInvolution a) =ᶠ[𝓝 w] id := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hz).le
  exact (hd1.comp w hd2).unique ((hasDerivAt_id' w).congr_of_eventuallyEq hev)

/-- `Complex.mobiusInvolution a` is a bijection on `ball (0 : ℂ) 1` for `a ∈ ball (0 : ℂ) 1`. -/
theorem bijOn_mobiusInvolution_ball {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    BijOn (Complex.mobiusInvolution a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  refine ⟨Complex.mapsTo_mobiusInvolution_ball ha, fun w₁ hw₁ w₂ hw₂ h ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hw₁).le, h,
      Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hw₂).le]
  · exact ⟨Complex.mobiusInvolution a z, Complex.mapsTo_mobiusInvolution_ball ha hz,
      Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hz).le⟩

private lemma image_mobiusInvolution_eq_preimage_inter {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {s : Set ℂ} (hs_sub : s ⊆ ball (0 : ℂ) 1) :
    Complex.mobiusInvolution a '' s =
      Complex.mobiusInvolution a ⁻¹' s ∩ ball (0 : ℂ) 1 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, Complex.mapsTo_mobiusInvolution_ball ha (hs_sub hw)⟩
    rw [mem_preimage, Complex.mobiusInvolution_involutive ha1
      (mem_ball_zero_iff.mp (hs_sub hw)).le]
    exact hw
  · rintro ⟨hzs, hzb⟩
    exact ⟨Complex.mobiusInvolution a z, hzs,
      Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hzb).le⟩

/-- `Complex.mobiusInvolution a` is quasi-measure-preserving on `Complex.diskAreaMeasure`. -/
theorem quasiMeasurePreserving_mobiusInvolution_diskAreaMeasure {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    QuasiMeasurePreserving (Complex.mobiusInvolution a)
      Complex.diskAreaMeasure Complex.diskAreaMeasure := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hmeas := measurable_mobiusInvolution a
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hpi_ne : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  rw [Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, mul_eq_zero, or_iff_right hpi_ne] at hs0
  rw [Measure.map_apply hmeas hs, Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hmeas hs), mul_eq_zero, or_iff_right hpi_ne]
  have hpre_eq : Complex.mobiusInvolution a ⁻¹' s ∩ ball (0 : ℂ) 1 =
      Complex.mobiusInvolution a '' (s ∩ ball (0 : ℂ) 1) := by
    rw [image_mobiusInvolution_eq_preimage_inter ha inter_subset_right]
    ext z; simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Complex.mapsTo_mobiusInvolution_ball ha h2⟩, h2⟩,
      fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hpre_eq]
  refine (TauCeti.volume_image_eq_zero_iff (s := s ∩ ball (0 : ℂ) 1)
    (fun z hz ↦ (Complex.differentiableOn_mobiusInvolution ha1).differentiableAt
      (isOpen_ball.mem_nhds hz.2))
    (hs.inter isOpen_ball.measurableSet).nullMeasurableSet
    ((bijOn_mobiusInvolution_ball ha).injOn.mono inter_subset_right) ?_).mpr hs0
  refine ae_restrict_of_forall_mem (hs.inter isOpen_ball.measurableSet) fun z hz ↦ ?_
  rw [deriv_mobiusInvolution ha (ball_subset_closedBall hz.2)]
  have hnum : -((1 : ℂ) - (‖a‖ : ℂ) ^ 2) ≠ 0 := by
    rw [neg_ne_zero, show (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_ne_zero]
    nlinarith [norm_nonneg a]
  exact div_ne_zero hnum (pow_ne_zero 2 (Complex.one_sub_star_mul_ne_zero ha1
    (mem_ball_zero_iff.mp hz.2).le))

/-- Area change-of-variables on `Complex.diskAreaMeasure` over `σ_a '' s` for measurable
`s ⊆ ball (0 : ℂ) 1`. -/
theorem setIntegral_image_mobiusInvolution_diskAreaMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {s : Set ℂ} (hs : MeasurableSet s)
    (hs_sub : s ⊆ ball (0 : ℂ) 1) (g : ℂ → E) :
    ∫ z in Complex.mobiusInvolution a '' s, g z ∂Complex.diskAreaMeasure =
      ∫ w in s, ‖deriv (Complex.mobiusInvolution a) w‖ ^ 2 •
        g (Complex.mobiusInvolution a w) ∂Complex.diskAreaMeasure := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hmeas_im : MeasurableSet (Complex.mobiusInvolution a '' s) := by
    rw [image_mobiusInvolution_eq_preimage_inter ha hs_sub]
    exact ((measurable_mobiusInvolution a) hs).inter isOpen_ball.measurableSet
  rw [Complex.setIntegral_diskAreaMeasure_eq hmeas_im,
    Complex.setIntegral_diskAreaMeasure_eq hs,
    inter_eq_left.mpr ((Complex.mapsTo_mobiusInvolution_ball ha).mono_left hs_sub).image_subset,
    inter_eq_left.mpr hs_sub,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun w hw ↦ (Complex.differentiableOn_mobiusInvolution ha1).differentiableAt
        (isOpen_ball.mem_nhds (hs_sub hw)))
      hs ((bijOn_mobiusInvolution_ball ha).injOn.mono hs_sub) g]

/-- Global area change-of-variables on `Complex.diskAreaMeasure` for `Complex.mobiusInvolution a`.
-/
theorem integral_comp_mobiusInvolution_diskAreaMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (g : ℂ → E) :
    ∫ z, g z ∂Complex.diskAreaMeasure =
      ∫ w, ‖deriv (Complex.mobiusInvolution a) w‖ ^ 2 •
        g (Complex.mobiusInvolution a w) ∂Complex.diskAreaMeasure := by
  rw [← setIntegral_ball_diskAreaMeasure_eq_integral g,
    ← (bijOn_mobiusInvolution_ball ha).image_eq,
    setIntegral_image_mobiusInvolution_diskAreaMeasure ha isOpen_ball.measurableSet Subset.rfl g,
    setIntegral_ball_diskAreaMeasure_eq_integral]

end MobiusChangeOfVariables

/-! ### 2. Automorphism-Induced Unitary Operator and Covariance Identity (Lemma 2.1) -/

section BergmanUnitary

/-- Holomorphicity of `(w ↦ f (σ_a w) * σ_a'(w))` on `ball (0 : ℂ) 1`. -/
theorem differentiableOn_bergmanUnitaryFun {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBergmanSpace 2) :
    DifferentiableOn ℂ
      (fun w ↦ f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w)
      (ball (0 : ℂ) 1) :=
  (f.differentiableOn.comp
    (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
    (Complex.mapsTo_mobiusInvolution_ball ha)).mul
    ((Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha)).deriv isOpen_ball)

/-- `L^2(diskAreaMeasure)` membership of `(w ↦ f (σ_a w) * σ_a'(w))`. -/
theorem memLp_bergmanUnitaryFun {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBergmanSpace 2) :
    MemLp (fun w ↦ f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w)
      (ENNReal.ofReal 2) Complex.diskAreaMeasure := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hmeas : AEStronglyMeasurable
      (fun w ↦ f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w)
      Complex.diskAreaMeasure :=
    Complex.aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_bergmanUnitaryFun ha f).continuousOn
  have hint : Integrable
      (fun w ↦ ‖f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w‖ ^ (2 : ℝ))
      Complex.diskAreaMeasure := by
    refine (Complex.integrable_norm_rpow_mul_norm_deriv_sq_of_injOn (p := 2)
      (Complex.differentiableOn_mobiusInvolution ha1) (Complex.mapsTo_mobiusInvolution_ball ha)
      (bijOn_mobiusInvolution_ball ha).injOn f.integrable_norm_rpow).congr
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.rpow_two, Real.rpow_two]
  exact (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
    ENNReal.ofReal_ne_top).mp
    (by simpa [ENNReal.toReal_ofReal (zero_le_two : (0 : ℝ) ≤ 2)] using hint)

/-- Automorphism-induced unitary involution $(U_a f)(w) = f(\sigma_a(w)) \sigma_a'(w)$ on
$A^2(\mathbb{D})$ (`Complex.DiskBergmanSpace 2`) for `a ∈ ball (0 : ℂ) 1`. -/
def bergmanUnitary (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    Complex.DiskBergmanSpace 2 ≃ₗᵢ[ℂ] Complex.DiskBergmanSpace 2 where
  toFun f := Complex.DiskBergmanSpace.mkOfDifferentiableOn 2
    (fun w ↦ f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w)
    (differentiableOn_bergmanUnitaryFun ha f) (memLp_bergmanUnitaryFun ha f)
  invFun f := Complex.DiskBergmanSpace.mkOfDifferentiableOn 2
    (fun w ↦ f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w)
    (differentiableOn_bergmanUnitaryFun ha f) (memLp_bergmanUnitaryFun ha f)
  map_add' f g := by
    ext w hw; simp only [Complex.DiskBergmanSpace.add_apply,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw]; ring
  map_smul' c f := by
    ext w hw; simp only [Complex.DiskBergmanSpace.smul_apply, RingHom.id_apply,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw]; ring
  left_inv f := by
    ext w hw
    simp only [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _
        (Complex.mapsTo_mobiusInvolution_ball ha hw),
      Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hw).le]
    rw [mul_assoc, deriv_mobiusInvolution_comp ha hw, mul_one]
  right_inv f := by
    ext w hw
    simp only [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw,
      Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _
        (Complex.mapsTo_mobiusInvolution_ball ha hw),
      Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hw).le]
    rw [mul_assoc, deriv_mobiusInvolution_comp ha hw, mul_one]
  norm_map' f := by
    let F : Complex.DiskBergmanSpace 2 := Complex.DiskBergmanSpace.mkOfDifferentiableOn 2
      (fun w ↦ f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w)
      (differentiableOn_bergmanUnitaryFun ha f) (memLp_bergmanUnitaryFun ha f)
    have hpow : ‖F‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := by
      rw [Complex.DiskBergmanSpace.norm_rpow_eq_integral,
        Complex.DiskBergmanSpace.norm_rpow_eq_integral]
      calc
        ∫ w, ‖F w‖ ^ (2 : ℝ) ∂Complex.diskAreaMeasure
            = ∫ w, ‖f (Complex.mobiusInvolution a w)‖ ^ (2 : ℝ) *
                ‖deriv (Complex.mobiusInvolution a) w‖ ^ 2 ∂Complex.diskAreaMeasure := by
              refine integral_congr_ae ?_
              filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
              simp only [F, Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw,
                norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_two]
        _ = ∫ z, ‖f z‖ ^ (2 : ℝ) ∂Complex.diskAreaMeasure :=
              Complex.integral_norm_rpow_mul_norm_deriv_sq_eq_of_bijOn
                (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha))
                (bijOn_mobiusInvolution_ball ha)
    exact Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg _) (norm_nonneg _) hpow

/-- Definitional expansion of `bergmanUnitary`. -/
theorem bergmanUnitary_def (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBergmanSpace 2) (w : ℂ) :
    bergmanUnitary a ha f w = (ball (0 : ℂ) 1).indicator
      (fun z ↦ f (Complex.mobiusInvolution a z) * deriv (Complex.mobiusInvolution a) z) w :=
  rfl

@[simp, grind =]
theorem bergmanUnitary_apply_of_mem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBergmanSpace 2) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanUnitary a ha f w =
      f (Complex.mobiusInvolution a w) * deriv (Complex.mobiusInvolution a) w := by
  rw [bergmanUnitary_def, indicator_of_mem hw]

@[grind =]
theorem bergmanUnitary_apply_of_notMem {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBergmanSpace 2) {w : ℂ} (hw : w ∉ ball (0 : ℂ) 1) :
    bergmanUnitary a ha f w = 0 := by
  rw [bergmanUnitary_def, indicator_of_notMem hw]

/-- Closed-form pointwise formula for `bergmanUnitary a ha f w` on `ball (0 : ℂ) 1`. -/
theorem bergmanUnitary_apply_formula {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBergmanSpace 2) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanUnitary a ha f w =
      f (Complex.mobiusInvolution a w) * (-(1 - (‖a‖ : ℂ) ^ 2) / (1 - star a * w) ^ 2) := by
  rw [bergmanUnitary_apply_of_mem ha f hw, deriv_mobiusInvolution ha (ball_subset_closedBall hw)]

/-- Involution property `bergmanUnitary a ha (bergmanUnitary a ha f) = f`. -/
@[simp]
theorem bergmanUnitary_involutive {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskBergmanSpace 2) :
    bergmanUnitary a ha (bergmanUnitary a ha f) = f :=
  (bergmanUnitary a ha).left_inv f

/-- Self-adjointness / symmetry `(bergmanUnitary a ha).symm = bergmanUnitary a ha`. -/
@[simp]
theorem bergmanUnitary_symm {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (bergmanUnitary a ha).symm = bergmanUnitary a ha := by
  ext f w hw; rfl

/-- **Toeplitz automorphism covariance identity** (`\label{eq:covariance}`):
`⟪U_a g, T_φ (U_a f)⟫_ℂ = ∫ w, φ (σ_a w) * f w * star (g w) ∂diskAreaMeasure`. -/
theorem inner_bergmanToeplitz_bergmanUnitary {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (f g : Complex.DiskBergmanSpace 2) :
    ⟪bergmanUnitary a ha g,
      Complex.DiskBergmanSpace.bergmanToeplitz φ (bergmanUnitary a ha f)⟫_ℂ =
      ∫ w, φ (Complex.mobiusInvolution a w) * f w * star (g w) ∂Complex.diskAreaMeasure := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  rw [Complex.DiskBergmanSpace.inner_bergmanToeplitz_apply,
    integral_comp_mobiusInvolution_diskAreaMeasure ha]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
  have hσw := Complex.mapsTo_mobiusInvolution_ball ha hw
  have hchain : deriv (Complex.mobiusInvolution a) w * star (deriv (Complex.mobiusInvolution a) w) *
      (deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w) *
        star (deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w))) = 1 := by
    have hc := deriv_mobiusInvolution_comp ha hw
    calc _ = (deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w) *
              deriv (Complex.mobiusInvolution a) w) *
            star (deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w) *
              deriv (Complex.mobiusInvolution a) w) := by rw [star_mul']; ring
      _ = 1 := by rw [hc, star_one, mul_one]
  rw [bergmanUnitary_apply_of_mem ha f hσw, bergmanUnitary_apply_of_mem ha g hσw,
    Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hw).le,
    Complex.real_smul, star_mul',
    show ((‖deriv (Complex.mobiusInvolution a) w‖ ^ 2 : ℝ) : ℂ) =
      deriv (Complex.mobiusInvolution a) w * star (deriv (Complex.mobiusInvolution a) w) by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]]
  calc
    deriv (Complex.mobiusInvolution a) w * star (deriv (Complex.mobiusInvolution a) w) *
        (φ (Complex.mobiusInvolution a w) *
          (f w * deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w)) *
          (star (g w) * star (deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w))))
        = (φ (Complex.mobiusInvolution a w) * f w * star (g w)) *
          (deriv (Complex.mobiusInvolution a) w * star (deriv (Complex.mobiusInvolution a) w) *
            (deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w) *
              star (deriv (Complex.mobiusInvolution a) (Complex.mobiusInvolution a w)))) := by
          ring
    _ = φ (Complex.mobiusInvolution a w) * f w * star (g w) := by rw [hchain, mul_one]

end BergmanUnitary

/-! ### 3. Weak Null Convergence of Automorphism Images of Polynomials (Lemma 2.2) -/

section WeakConvergencePolynomials

private lemma exists_bound_ball_of_mem_span_monomial {p : Complex.DiskBergmanSpace 2}
    (hp : p ∈ Submodule.span ℂ (Set.range (Complex.DiskBergmanSpace.monomial 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ ball (0 : ℂ) 1, ‖p w‖ ≤ C := by
  refine Submodule.span_induction
    (p := fun x _ ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ ball (0 : ℂ) 1, ‖x w‖ ≤ C) ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨n, rfl⟩
    refine ⟨1, zero_le_one, fun w hw ↦ ?_⟩
    rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 n hw, norm_pow]
    exact pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
  · exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  · rintro x y _ _ ⟨Cx, hCx0, hCx⟩ ⟨Cy, hCy0, hCy⟩
    refine ⟨Cx + Cy, add_nonneg hCx0 hCy0, fun w hw ↦ ?_⟩
    rw [Complex.DiskBergmanSpace.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hCx w hw) (hCy w hw))
  · rintro c x _ ⟨Cx, hCx0, hCx⟩
    refine ⟨‖c‖ * Cx, mul_nonneg (norm_nonneg c) hCx0, fun w hw ↦ ?_⟩
    rw [Complex.DiskBergmanSpace.smul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hCx w hw) (norm_nonneg c)

private lemma tendsto_inner_reproducingKernel_bergmanUnitary
    {p : Complex.DiskBergmanSpace 2}
    (hp : p ∈ Submodule.span ℂ (Set.range (Complex.DiskBergmanSpace.monomial 2)))
    {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦
        ⟪Complex.DiskBergmanSpace.reproducingKernel b hb, bergmanUnitary a.1 a.2 p⟫_ℂ)
      diskUnitBoundaryFilter (𝓝 0) := by
  obtain ⟨C, hC0, hCp⟩ := exists_bound_ball_of_mem_span_monomial hp
  have hb_pos : 0 < 1 - ‖b‖ := sub_pos.mpr (mem_ball_zero_iff.mp hb)
  have h1a : Tendsto (fun a : ball (0 : ℂ) 1 ↦ 1 - ‖(a : ℂ)‖ ^ 2)
      diskUnitBoundaryFilter (𝓝 0) := by
    simpa using (tendsto_norm_diskUnitBoundaryFilter.pow 2).const_sub 1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      (by simpa using ((h1a.div_const ((1 - ‖b‖) ^ 2)).const_mul C)))
  rw [Complex.DiskBergmanSpace.inner_reproducingKernel hb, bergmanUnitary_apply_of_mem a.2 p hb,
    norm_mul, norm_deriv_mobiusInvolution a.2 (ball_subset_closedBall hb)]
  have ha1 : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.mp a.2
  have hden_le : 1 - ‖b‖ ≤ ‖1 - star a.1 * b‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star a.1 * b)
    rw [norm_one, norm_mul, norm_star] at htri; nlinarith [norm_nonneg a.1, norm_nonneg b]
  refine mul_le_mul (hCp _ (Complex.mapsTo_mobiusInvolution_ball a.2 hb))
    (div_le_div_of_nonneg_left (by nlinarith [norm_nonneg a.1]) (sq_pos_of_pos hb_pos)
      (pow_le_pow_left₀ hb_pos.le hden_le 2))
    (div_nonneg (by nlinarith [norm_nonneg a.1]) (sq_nonneg _)) hC0

/-- **Weak null convergence of automorphism images of analytic polynomials** (`\label{lem:weak}`):
for every analytic polynomial `p` and `g : Complex.DiskBergmanSpace 2`,
`⟪g, bergmanUnitary a.1 a.2 p⟫_ℂ → 0` as `|a| → 1⁻`. -/
theorem tendsto_inner_bergmanUnitary_poly
    {p : Complex.DiskBergmanSpace 2}
    (hp : p ∈ Submodule.span ℂ (Set.range (Complex.DiskBergmanSpace.monomial 2)))
    (g : Complex.DiskBergmanSpace 2) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ ⟪g, bergmanUnitary a.1 a.2 p⟫_ℂ)
      diskUnitBoundaryFilter (𝓝 0) := by
  have hspan : ∀ k ∈ Submodule.span ℂ
      {k : Complex.DiskBergmanSpace 2 |
        ∃ b hb, k = Complex.DiskBergmanSpace.reproducingKernel b hb},
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ ⟪k, bergmanUnitary a.1 a.2 p⟫_ℂ)
        diskUnitBoundaryFilter (𝓝 0) := fun k hk ↦ by
    refine Submodule.span_induction (p := fun x _ ↦
      Tendsto (fun a : ball (0 : ℂ) 1 ↦ ⟪x, bergmanUnitary a.1 a.2 p⟫_ℂ)
        diskUnitBoundaryFilter (𝓝 0)) ?_ ?_ ?_ ?_ hk
    · rintro _ ⟨b, hb, rfl⟩; exact tendsto_inner_reproducingKernel_bergmanUnitary hp hb
    · simpa only [inner_zero_left] using tendsto_const_nhds
    · intro x y _ _ hx hy; simpa only [inner_add_left, add_zero] using hx.add hy
    · intro c x _ hx; simpa only [inner_smul_left, mul_zero] using hx.const_mul (starRingEnd ℂ c)
  let M : ℝ := ‖p‖ + 1
  have hM : 0 < M := by positivity
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨k, hkg, hk_mem⟩ := Metric.dense_iff.mp
    Complex.DiskBergmanSpace.dense_span_reproducingKernel g (ε / (2 * M)) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hkg
  filter_upwards [Metric.tendsto_nhds.mp (hspan k hk_mem) (ε / 2) (half_pos hε)] with a ha
  rw [dist_zero_right] at ha ⊢
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (g - k) (bergmanUnitary a.1 a.2 p)
  rw [(bergmanUnitary a.1 a.2).norm_map] at hcs
  have hMle : ‖p‖ ≤ M := le_add_of_nonneg_right zero_le_one
  calc
    ‖⟪g, bergmanUnitary a.1 a.2 p⟫_ℂ‖
        = ‖⟪g - k, bergmanUnitary a.1 a.2 p⟫_ℂ + ⟪k, bergmanUnitary a.1 a.2 p⟫_ℂ‖ := by
          rw [← inner_add_left, sub_add_cancel]
    _ ≤ ‖g - k‖ * M + ‖⟪k, bergmanUnitary a.1 a.2 p⟫_ℂ‖ :=
          (norm_add_le _ _).trans
            (add_le_add_left (hcs.trans (mul_le_mul_of_nonneg_left hMle (norm_nonneg _))) _)
    _ < (ε / (2 * M)) * M + ε / 2 := add_lt_add (mul_lt_mul_of_pos_right hkg hM) ha
    _ = ε := by field_simp [hM.ne']; ring

/-- Weak null convergence `⟪g, bergmanUnitary a.1 a.2 (monomial 2 n)⟫_ℂ → 0` for every monomial
degree `n : ℕ` (`\label{lem:weak}`). -/
theorem tendsto_inner_bergmanUnitary_monomial (n : ℕ) (g : Complex.DiskBergmanSpace 2) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦
        ⟪g, bergmanUnitary a.1 a.2 (Complex.DiskBergmanSpace.monomial 2 n)⟫_ℂ)
      diskUnitBoundaryFilter (𝓝 0) :=
  tendsto_inner_bergmanUnitary_poly (Submodule.subset_span ⟨n, rfl⟩) g

end WeakConvergencePolynomials

/-! ### 4. Pullback Symbols in $L^\infty$ and Mixed-Polynomial Density in $L^1$ -/

section PullbackAndMixedPolynomialDensity

/-- `MemLp` of `w ↦ φ (Complex.mobiusInvolution a w)` in `L^∞(diskAreaMeasure)`. -/
theorem memLp_comp_mobiusInvolution {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    MemLp (fun w ↦ φ (Complex.mobiusInvolution a w)) ∞ Complex.diskAreaMeasure :=
  MemLp.of_bound
    ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_mobiusInvolution_diskAreaMeasure ha))
    ‖φ‖
    ((quasiMeasurePreserving_mobiusInvolution_diskAreaMeasure ha).tendsto_ae.eventually
      (Lp.ae_norm_le_norm_top φ))

/-- Pullback symbol $\varphi \circ \sigma_a$ in $L^\infty(\mathbb{D}, \mathrm{d}A)$ for
`a ∈ ball (0 : ℂ) 1`. -/
def compMobiusInvolutionLp (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) : Lp ℂ ∞ Complex.diskAreaMeasure :=
  (memLp_comp_mobiusInvolution ha φ).toLp (fun w ↦ φ (Complex.mobiusInvolution a w))

/-- Definitional expansion of `compMobiusInvolutionLp`. -/
theorem compMobiusInvolutionLp_def (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    compMobiusInvolutionLp a ha φ =
      (memLp_comp_mobiusInvolution ha φ).toLp (fun w ↦ φ (Complex.mobiusInvolution a w)) :=
  rfl

/-- Almost-everywhere equality `(compMobiusInvolutionLp a ha φ) w = φ (σ_a w)`. -/
theorem compMobiusInvolutionLp_coeFn_ae {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    (compMobiusInvolutionLp a ha φ : ℂ → ℂ) =ᵐ[Complex.diskAreaMeasure]
      fun w ↦ φ (Complex.mobiusInvolution a w) :=
  (memLp_comp_mobiusInvolution ha φ).coeFn_toLp

/-- Uniform $L^\infty$ bound `‖compMobiusInvolutionLp a ha φ‖ ≤ ‖φ‖`. -/
theorem norm_compMobiusInvolutionLp_le {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ‖compMobiusInvolutionLp a ha φ‖ ≤ ‖φ‖ := by
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg φ) ?_
  filter_upwards [compMobiusInvolutionLp_coeFn_ae ha φ,
    (quasiMeasurePreserving_mobiusInvolution_diskAreaMeasure ha).tendsto_ae.eventually
      (Lp.ae_norm_le_norm_top φ)] with w hw hφw
  rw [hw]; exact hφw

/-- `MemLp` of `w ↦ w ^ m * star w ^ n` in `L^1(diskAreaMeasure)`. -/
theorem memLp_mixedMonomial (m n : ℕ) :
    MemLp (fun w : ℂ ↦ w ^ m * star w ^ n) 1 Complex.diskAreaMeasure := by
  refine MemLp.of_bound
    (by fun_prop : Continuous fun w : ℂ ↦ w ^ m * star w ^ n).aestronglyMeasurable 1 ?_
  filter_upwards [Complex.ae_norm_lt_one_diskAreaMeasure] with w hw
  rw [norm_mul, norm_pow, norm_pow, norm_star]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) n)
    (pow_le_one₀ (norm_nonneg w) hw.le)).trans (pow_le_one₀ (norm_nonneg w) hw.le)

/-- Mixed monomial $w^m \overline{w}^n$ as an element of $L^1(\mathbb{D}, \mathrm{d}A)$. -/
def mixedMonomialLp (m n : ℕ) : Lp ℂ 1 Complex.diskAreaMeasure :=
  (memLp_mixedMonomial m n).toLp (fun w : ℂ ↦ w ^ m * star w ^ n)

/-- Definitional expansion of `mixedMonomialLp`. -/
theorem mixedMonomialLp_def (m n : ℕ) :
    mixedMonomialLp m n = (memLp_mixedMonomial m n).toLp (fun w : ℂ ↦ w ^ m * star w ^ n) :=
  rfl

/-- Almost-everywhere equality `(mixedMonomialLp m n) w = w ^ m * star w ^ n`. -/
theorem mixedMonomialLp_coeFn_ae (m n : ℕ) :
    (mixedMonomialLp m n : ℂ → ℂ) =ᵐ[Complex.diskAreaMeasure] fun w : ℂ ↦ w ^ m * star w ^ n :=
  (memLp_mixedMonomial m n).coeFn_toLp

private def extendClosedBall (f : C(closedBall (0 : ℂ) 1, ℂ)) (w : ℂ) : ℂ := by
  classical
  exact if hw : w ∈ closedBall (0 : ℂ) 1 then f ⟨w, hw⟩ else 0

private lemma norm_extendClosedBall_le (f : C(closedBall (0 : ℂ) 1, ℂ)) (w : ℂ) :
    ‖extendClosedBall f w‖ ≤ ‖f‖ := by
  classical
  dsimp only [extendClosedBall]; split_ifs with hw
  · exact f.norm_coe_le_norm ⟨w, hw⟩
  · simp

private lemma memLp_extendClosedBall (f : C(closedBall (0 : ℂ) 1, ℂ)) :
    MemLp (extendClosedBall f) 1 Complex.diskAreaMeasure := by
  classical
  exact MemLp.of_bound
    (Measurable.dite f.continuous.measurable measurable_const
      measurableSet_closedBall).aestronglyMeasurable ‖f‖
    (Eventually.of_forall (norm_extendClosedBall_le f))

private def continuousMapClosedBallToL1 :
    C(closedBall (0 : ℂ) 1, ℂ) →L[ℂ] Lp ℂ 1 Complex.diskAreaMeasure :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_extendClosedBall f).toLp (extendClosedBall f)
      map_add' := fun f g ↦ by
        classical
        apply Lp.ext
        filter_upwards [(memLp_extendClosedBall (f + g)).coeFn_toLp,
          (memLp_extendClosedBall f).coeFn_toLp, (memLp_extendClosedBall g).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendClosedBall f).toLp _)
            ((memLp_extendClosedBall g).toLp _)] with w hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg]; dsimp only [extendClosedBall]; split_ifs <;> simp
      map_smul' := fun c f ↦ by
        classical
        apply Lp.ext
        filter_upwards [(memLp_extendClosedBall (c • f)).coeFn_toLp,
          (memLp_extendClosedBall f).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendClosedBall f).toLp _)] with w hcf hf hsmul
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]
        dsimp only [extendClosedBall]; split_ifs <;> simp }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp _ (memLp_extendClosedBall f), eLpNorm_one_eq_lintegral_eNorm]
      · have hle : ∫⁻ w, ‖extendClosedBall f w‖ₑ ∂Complex.diskAreaMeasure ≤
            ∫⁻ _w, ENNReal.ofReal ‖f‖ ∂Complex.diskAreaMeasure :=
          lintegral_mono fun w ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_extendClosedBall_le f w)
        exact (ENNReal.toReal_mono (by simp) hle).trans_eq (by simp)
      · exact (memLp_extendClosedBall f).aestronglyMeasurable)

private lemma continuousMapClosedBallToL1_coeFn_ae (f : C(closedBall (0 : ℂ) 1, ℂ)) :
    (continuousMapClosedBallToL1 f : ℂ → ℂ) =ᵐ[Complex.diskAreaMeasure] extendClosedBall f :=
  (memLp_extendClosedBall f).coeFn_toLp

/-- **Density of mixed polynomials in $L^1(\mathbb{D}, \mathrm{d}A)$**: the `ℂ`-linear span of
`mixedMonomialLp m n` (`m, n : ℕ`) is dense in `Lp ℂ 1 Complex.diskAreaMeasure`. -/
theorem dense_span_mixedMonomialLp :
    Dense (Submodule.span ℂ
      {u : Lp ℂ 1 Complex.diskAreaMeasure | ∃ m n : ℕ, u = mixedMonomialLp m n} :
      Set (Lp ℂ 1 Complex.diskAreaMeasure)) := by
  classical
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let z₀ : C(closedBall (0 : ℂ) 1, ℂ) :=
    ContinuousMap.restrict (closedBall (0 : ℂ) 1) (ContinuousMap.id ℂ)
  let P₀ : Submodule ℂ C(closedBall (0 : ℂ) 1, ℂ) :=
    Submodule.span ℂ {g : C(closedBall (0 : ℂ) 1, ℂ) | ∃ m n : ℕ, g = z₀ ^ m * star z₀ ^ n}
  have hone : (1 : C(closedBall (0 : ℂ) 1, ℂ)) ∈ P₀ := Submodule.subset_span ⟨0, 0, by simp⟩
  let A : StarSubalgebra ℂ C(closedBall (0 : ℂ) 1, ℂ) :=
    { carrier := (P₀ : Set C(closedBall (0 : ℂ) 1, ℂ))
      one_mem' := hone, add_mem' := P₀.add_mem, zero_mem' := P₀.zero_mem
      mul_mem' := fun {f g} hf hg ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ x * g ∈ P₀)
          ?_ (by rw [zero_mul]; exact P₀.zero_mem)
          (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact P₀.add_mem hx hy)
          (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact P₀.smul_mem c hx) hf
        rintro _ ⟨m₁, n₁, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦ (z₀ ^ m₁ * star z₀ ^ n₁) * y ∈ P₀)
          ?_ (by rw [mul_zero]; exact P₀.zero_mem)
          (fun _ _ _ _ hy₁ hy₂ ↦ by rw [mul_add]; exact P₀.add_mem hy₁ hy₂)
          (fun c _ _ hy ↦ by rw [mul_smul_comm]; exact P₀.smul_mem c hy) hg
        rintro _ ⟨m₂, n₂, rfl⟩
        rw [show (z₀ ^ m₁ * star z₀ ^ n₁) * (z₀ ^ m₂ * star z₀ ^ n₂) =
          z₀ ^ (m₁ + m₂) * star z₀ ^ (n₁ + n₂) by rw [pow_add, pow_add]; ring]
        exact Submodule.subset_span ⟨m₁ + m₂, n₁ + n₂, rfl⟩
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact P₀.smul_mem c hone
      star_mem' := fun {f} hf ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ star x ∈ P₀)
          ?_ (by rw [star_zero]; exact P₀.zero_mem)
          (fun _ _ _ _ hx hy ↦ by rw [star_add]; exact P₀.add_mem hx hy)
          (fun c _ _ hx ↦ by rw [star_smul]; exact P₀.smul_mem (star c) hx) hf
        rintro _ ⟨m, n, rfl⟩
        rw [star_mul', star_pow, star_pow, star_star, mul_comm]
        exact Submodule.subset_span ⟨n, m, rfl⟩ }
  have hA_sep : A.SeparatesPoints := fun x y hxy ↦ by
    refine ⟨⇑z₀, ⟨z₀, ?_, rfl⟩, ?_⟩
    · change z₀ ∈ P₀; simpa using (Submodule.subset_span ⟨1, 0, rfl⟩ : z₀ ^ 1 * star z₀ ^ 0 ∈ P₀)
    · simp only [ContinuousMap.restrict_apply, ContinuousMap.id_apply, z₀]
      exact fun h ↦ hxy (Subtype.ext h)
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  let M₀ : Submodule ℂ (Lp ℂ 1 Complex.diskAreaMeasure) :=
    Submodule.span ℂ
      {u : Lp ℂ 1 Complex.diskAreaMeasure | ∃ m n : ℕ, u = mixedMonomialLp m n}
  let M : Submodule ℂ (Lp ℂ 1 Complex.diskAreaMeasure) := M₀.topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℂ 1 Complex.diskAreaMeasure)) :=
    M₀.isClosed_topologicalClosure
  have hA_sub : (A : Set C(closedBall (0 : ℂ) 1, ℂ)) ⊆
      continuousMapClosedBallToL1 ⁻¹' (M : Set (Lp ℂ 1 Complex.diskAreaMeasure)) := fun g hg ↦ by
    change g ∈ P₀ at hg
    refine Submodule.span_induction (p := fun x _ ↦ continuousMapClosedBallToL1 x ∈ M)
      ?_ (by rw [map_zero]; exact M.zero_mem)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact M.add_mem hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact M.smul_mem c hx) hg
    rintro _ ⟨m, n, rfl⟩
    have heq : continuousMapClosedBallToL1 (z₀ ^ m * star z₀ ^ n) = mixedMonomialLp m n := by
      apply Lp.ext
      filter_upwards [continuousMapClosedBallToL1_coeFn_ae (z₀ ^ m * star z₀ ^ n),
        mixedMonomialLp_coeFn_ae m n, Complex.ae_mem_ball_diskAreaMeasure] with w h1 h2 hw
      rw [h1, h2]; simp [extendClosedBall, ball_subset_closedBall hw, z₀]
    rw [heq]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, n, rfl⟩)
  have hall_cont : ∀ g : C(closedBall (0 : ℂ) 1, ℂ), continuousMapClosedBallToL1 g ∈ M := fun g ↦
    ((hM_closed.preimage continuousMapClosedBallToL1.continuous).closure_subset_iff.mpr hA_sub)
      (by have hg_top : g ∈ (⊤ : StarSubalgebra ℂ C(closedBall (0 : ℂ) 1, ℂ)) := trivial
          rwa [← hA_top] at hg_top)
  have h_bcf_range : Set.range (BoundedContinuousFunction.toLp 1 Complex.diskAreaMeasure ℂ) ⊆
      (M : Set (Lp ℂ 1 Complex.diskAreaMeasure)) := by
    rintro _ ⟨g, rfl⟩
    let g_res : C(closedBall (0 : ℂ) 1, ℂ) := g.toContinuousMap.restrict (closedBall (0 : ℂ) 1)
    have heq : BoundedContinuousFunction.toLp 1 Complex.diskAreaMeasure ℂ g =
        continuousMapClosedBallToL1 g_res := by
      apply Lp.ext
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 1 Complex.diskAreaMeasure ℂ g,
        continuousMapClosedBallToL1_coeFn_ae g_res, Complex.ae_mem_ball_diskAreaMeasure]
        with w hg1 hg2 hw
      rw [hg1, hg2]; simp [extendClosedBall, ball_subset_closedBall hw, g_res]
    rw [heq]; exact hall_cont g_res
  have hM_univ : (M : Set (Lp ℂ 1 Complex.diskAreaMeasure)) = univ :=
    univ_subset_iff.mp ((BoundedContinuousFunction.toLp_denseRange ℂ
      Complex.diskAreaMeasure ℂ ENNReal.one_ne_top).closure_eq ▸
      hM_closed.closure_subset_iff.mpr h_bcf_range)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  refine SetLike.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hxM : x ∈ (M : Set (Lp ℂ 1 Complex.diskAreaMeasure)) := hM_univ ▸ trivial
  exact hxM

end PullbackAndMixedPolynomialDensity

/-! ### 5. Weak-$*$ Vanishing of Pullback Symbols for Compact Toeplitz Operators (Lemma 2.3) -/

section WeakStarVanishing

private lemma integrable_lp_mul (ψ : Lp ℂ ∞ Complex.diskAreaMeasure)
    (h : Lp ℂ 1 Complex.diskAreaMeasure) :
    Integrable (fun w ↦ ψ w * h w) Complex.diskAreaMeasure := by
  let prodLp : Lp ℂ 1 Complex.diskAreaMeasure := ψ • h
  refine (memLp_one_iff_integrable.mp (Lp.memLp prodLp)).congr ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 1) ψ h] with w hw
  rw [hw]; change ψ w • h w = ψ w * h w; rw [smul_eq_mul]

/-- **Weak-$*$ vanishing of Möbius pullback symbols** (`\label{lem:weakstar}`,
`\label{eq:weakstar}`): if `IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ)`, then
`compMobiusInvolutionLp a.1 a.2 φ` converges weak-$*$ to `0` in `L^∞(diskAreaMeasure)` along
`diskUnitBoundaryFilter`. -/
theorem weakStarTendsto_compMobiusInvolutionLp_zero {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hT : IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ)) :
    MeasureTheory.Lp.WeakStarTendsto
      (fun a : ball (0 : ℂ) 1 ↦ compMobiusInvolutionLp a.1 a.2 φ)
      diskUnitBoundaryFilter 0 := by
  have hmon : ∀ m n : ℕ, Tendsto
      (fun a : ball (0 : ℂ) 1 ↦
        ∫ w, compMobiusInvolutionLp a.1 a.2 φ w * mixedMonomialLp m n w ∂Complex.diskAreaMeasure)
      diskUnitBoundaryFilter (𝓝 0) := fun m n ↦ by
    let pm : Complex.DiskBergmanSpace 2 := Complex.DiskBergmanSpace.monomial 2 m
    let qn : Complex.DiskBergmanSpace 2 := Complex.DiskBergmanSpace.monomial 2 n
    have hTpm := Complex.DiskBergmanSpace.tendsto_zero_of_isCompactOperator_of_tendsto_inner
      (E := Complex.DiskBergmanSpace 2) hT
      (Eventually.of_forall fun a ↦ by rw [(bergmanUnitary a.1 a.2).norm_map])
      (tendsto_inner_bergmanUnitary_monomial m)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
        (by simpa using (hTpm.norm).const_mul ‖qn‖))
    have hint_eq : ∫ w, compMobiusInvolutionLp a.1 a.2 φ w * mixedMonomialLp m n w
          ∂Complex.diskAreaMeasure =
        ⟪bergmanUnitary a.1 a.2 qn,
          Complex.DiskBergmanSpace.bergmanToeplitz φ (bergmanUnitary a.1 a.2 pm)⟫_ℂ := by
      rw [inner_bergmanToeplitz_bergmanUnitary a.2 φ pm qn]
      refine integral_congr_ae ?_
      filter_upwards [compMobiusInvolutionLp_coeFn_ae a.2 φ, mixedMonomialLp_coeFn_ae m n,
        Complex.ae_mem_ball_diskAreaMeasure] with w hφw hmnw hw
      rw [hφw, hmnw, Complex.DiskBergmanSpace.monomial_apply_of_mem 2 m hw,
        Complex.DiskBergmanSpace.monomial_apply_of_mem 2 n hw, star_pow, mul_assoc]
    rw [hint_eq]
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [(bergmanUnitary a.1 a.2).norm_map])
  have hspan : ∀ h ∈ (Submodule.span ℂ
      {u : Lp ℂ 1 Complex.diskAreaMeasure | ∃ m n : ℕ, u = mixedMonomialLp m n} :
        Set (Lp ℂ 1 Complex.diskAreaMeasure)),
      Tendsto (fun a : ball (0 : ℂ) 1 ↦
        ∫ w, compMobiusInvolutionLp a.1 a.2 φ w * h w ∂Complex.diskAreaMeasure)
        diskUnitBoundaryFilter
        (𝓝 (∫ w, (0 : Lp ℂ ∞ Complex.diskAreaMeasure) w * h w ∂Complex.diskAreaMeasure)) := by
    intro h hh
    have hzero :
        ∫ w, (0 : Lp ℂ ∞ Complex.diskAreaMeasure) w * h w ∂Complex.diskAreaMeasure = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ ∞ Complex.diskAreaMeasure] with w hw0
      rw [hw0, Pi.zero_apply, zero_mul]
    rw [hzero]
    refine Submodule.span_induction (p := fun x _ ↦
      Tendsto (fun a : ball (0 : ℂ) 1 ↦
        ∫ w, compMobiusInvolutionLp a.1 a.2 φ w * x w ∂Complex.diskAreaMeasure)
        diskUnitBoundaryFilter (𝓝 0)) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨m, n, rfl⟩; exact hmon m n
    · have hz : ∀ a : ball (0 : ℂ) 1,
          ∫ w, compMobiusInvolutionLp a.1 a.2 φ w *
            (0 : Lp ℂ 1 Complex.diskAreaMeasure) w ∂Complex.diskAreaMeasure = 0 := fun a ↦ by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℂ 1 Complex.diskAreaMeasure] with w hw
        rw [hw, Pi.zero_apply, mul_zero]
      simp_rw [hz]; exact tendsto_const_nhds
    · intro x y _ _ hx hy
      have hadd : ∀ a : ball (0 : ℂ) 1,
          ∫ w, compMobiusInvolutionLp a.1 a.2 φ w * (x + y) w ∂Complex.diskAreaMeasure =
          (∫ w, compMobiusInvolutionLp a.1 a.2 φ w * x w ∂Complex.diskAreaMeasure) +
          (∫ w, compMobiusInvolutionLp a.1 a.2 φ w * y w ∂Complex.diskAreaMeasure) := fun a ↦ by
        rw [← integral_add (integrable_lp_mul _ x) (integrable_lp_mul _ y)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add x y] with w hw; rw [hw, Pi.add_apply, mul_add]
      simp_rw [hadd]; simpa only [add_zero] using hx.add hy
    · intro c x _ hx
      have hsmul : ∀ a : ball (0 : ℂ) 1,
          ∫ w, compMobiusInvolutionLp a.1 a.2 φ w * (c • x) w ∂Complex.diskAreaMeasure =
          c * ∫ w, compMobiusInvolutionLp a.1 a.2 φ w * x w ∂Complex.diskAreaMeasure := fun a ↦ by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c x] with w hw; rw [hw, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hsmul]; simpa only [mul_zero] using hx.const_mul c
  exact MeasureTheory.Lp.weakStarTendsto_of_bdd_of_dense
    ⟨‖φ‖, Eventually.of_forall fun a ↦ norm_compMobiusInvolutionLp_le a.2 φ⟩
    dense_span_mixedMonomialLp hspan

/-- Integral pairing formulation of Lemma 2.3 (`\label{eq:test}`): for every
`h : Lp ℂ 1 Complex.diskAreaMeasure`, `∫ w, φ (σ_a w) * h w ∂diskAreaMeasure → 0` as `|a| → 1⁻`. -/
theorem tendsto_integral_compMobiusInvolution_zero {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hT : IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ))
    (h : Lp ℂ 1 Complex.diskAreaMeasure) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦
        ∫ w, φ (Complex.mobiusInvolution a.1 w) * h w ∂Complex.diskAreaMeasure)
      diskUnitBoundaryFilter (𝓝 0) := by
  have hw := (weakStarTendsto_compMobiusInvolutionLp_zero hT) h
  have hzero : ∫ w, (0 : Lp ℂ ∞ Complex.diskAreaMeasure) w * h w ∂Complex.diskAreaMeasure = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ ∞ Complex.diskAreaMeasure] with w hw0
    rw [hw0, Pi.zero_apply, zero_mul]
  rw [hzero] at hw
  refine hw.congr fun a ↦ integral_congr_ae ?_
  filter_upwards [compMobiusInvolutionLp_coeFn_ae a.2 φ] with w hφw; rw [hφw]

end WeakStarVanishing

/-! ### 6. Necessity in Theorem 1.1 `(i) ⇒ (ii)` (Section 3.1) -/

section Necessity

/-- Change-of-variables weight $H_{a,\rho}(w) = \mathbf{1}_{B(0,\rho)}(w)
\frac{(1 - \rho^2 |a|^2)^2}{\rho^2 |1 - \overline{a} w|^4}$ (`\label{eq:weight}`). -/
def diskAvgWeightFun (a : ℂ) (ρ : ℝ) : ℂ → ℂ :=
  (ball (0 : ℂ) ρ).indicator
    (fun w ↦ (((1 - ρ ^ 2 * ‖a‖ ^ 2) ^ 2 / (ρ ^ 2 * ‖1 - star a * w‖ ^ 4) : ℝ) : ℂ))

/-- Definitional expansion of `diskAvgWeightFun`. -/
theorem diskAvgWeightFun_def (a : ℂ) (ρ : ℝ) (w : ℂ) :
    diskAvgWeightFun a ρ w = (ball (0 : ℂ) ρ).indicator
      (fun z ↦ (((1 - ρ ^ 2 * ‖a‖ ^ 2) ^ 2 / (ρ ^ 2 * ‖1 - star a * z‖ ^ 4) : ℝ) : ℂ)) w :=
  rfl

/-- Change-of-variables representation of `bergmanDiskAvgFun ρ φ a` (`\label{eq:average}`) for
`a ∈ ball (0 : ℂ) 1` and `0 < ρ < 1`. -/
theorem bergmanDiskAvgFun_eq_integral_mobiusInvolution {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    bergmanDiskAvgFun ρ φ a =
      ∫ w, φ (Complex.mobiusInvolution a w) * diskAvgWeightFun a ρ w ∂Complex.diskAreaMeasure := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a_c : (1 : ℂ) - (‖a‖ : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by nlinarith [norm_nonneg a] : 1 - ‖a‖ ^ 2 ≠ 0)
  have hden_α : 1 - ρ ^ 2 * ‖a‖ ^ 2 ≠ 0 := by
    have hρ2 : ρ ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 two_ne_zero
    have ha2 : ‖a‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg a) ha1 two_ne_zero
    nlinarith [sq_nonneg ρ, sq_nonneg ‖a‖]
  rw [bergmanDiskAvgFun_apply_of_mem ρ φ ha,
    diskAreaMeasure_real_bergmanPseudoDisk ha hρ0 hρ1, TauCeti.pseudoHyperbolicRadius_def,
    bergmanPseudoDisk_eq_image_ball ha hρ1,
    setIntegral_image_mobiusInvolution_diskAreaMeasure ha isOpen_ball.measurableSet
      (ball_subset_ball hρ1.le) (fun z ↦ (φ z : ℂ)),
    ← integral_const_mul, ← integral_indicator isOpen_ball.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp only [diskAvgWeightFun_def]
  by_cases hw : w ∈ ball (0 : ℂ) ρ
  · rw [indicator_of_mem hw, indicator_of_mem hw,
      norm_deriv_mobiusInvolution_sq ha (ball_subset_closedBall (ball_subset_ball hρ1.le hw)),
      Complex.real_smul]
    push_cast; field_simp [hρ0.ne', h1a_c, hden_α]
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero]

private lemma norm_diskAvgWeightFun_le {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (w : ℂ) :
    ‖diskAvgWeightFun z ρ w‖ ≤
      (ball (0 : ℂ) ρ).indicator (fun _ ↦ (ρ ^ 2 * (1 - ρ) ^ 4)⁻¹) w := by
  rw [diskAvgWeightFun_def]
  by_cases hw : w ∈ ball (0 : ℂ) ρ
  · rw [indicator_of_mem hw, indicator_of_mem hw, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hwρ : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz)
    have hρ_sq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
    have hnum_le : (1 - ρ ^ 2 * ‖z‖ ^ 2) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 1 - ρ ^ 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ρ, sq_nonneg ‖z‖]
      have h2 : 1 - ρ ^ 2 * ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ, sq_nonneg ‖z‖]
      nlinarith
    have hden_ge : 1 - ρ ≤ ‖1 - star z * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star z * w)
      rw [norm_one, norm_mul, norm_star] at htri; nlinarith [norm_nonneg z, norm_nonneg w]
    have hden_pos : 0 < ρ ^ 2 * (1 - ρ) ^ 4 :=
      mul_pos (sq_pos_of_pos hρ.1) (pow_pos (sub_pos.mpr hρ.2) 4)
    rw [div_eq_mul_inv]
    refine (mul_le_mul hnum_le (inv_anti₀ hden_pos
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hρ.2).le hden_ge 4) (sq_nonneg ρ)))
      (inv_nonneg.mpr (mul_nonneg (sq_nonneg ρ) (pow_nonneg (norm_nonneg _) 4)))
      zero_le_one).trans_eq (one_mul _)
  · rw [indicator_of_notMem hw, indicator_of_notMem hw, norm_zero]

private lemma aestronglyMeasurable_diskAvgWeightFun {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    AEStronglyMeasurable (diskAvgWeightFun a ρ) Complex.diskAreaMeasure := by
  have hcont : ContinuousOn (fun w : ℂ ↦
      (((1 - ρ ^ 2 * ‖a‖ ^ 2) ^ 2 / (ρ ^ 2 * ‖1 - star a * w‖ ^ 4) : ℝ) : ℂ))
      (ball (0 : ℂ) ρ) := by
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div continuousOn_const
      (continuousOn_const.mul ((continuous_const.sub (continuous_const.mul
        continuous_id)).norm.pow 4).continuousOn) fun w hw ↦ ?_)
    have hden_ne := Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha)
      ((mem_ball_zero_iff.mp hw).le.trans hρ.2.le)
    exact mul_ne_zero (sq_pos_of_pos hρ.1).ne' (pow_ne_zero 4 (norm_pos_iff.mpr hden_ne).ne')
  rw [Complex.diskAreaMeasure_def]
  exact ((aestronglyMeasurable_indicator_iff isOpen_ball.measurableSet).mpr
    (hcont.aestronglyMeasurable isOpen_ball.measurableSet)).restrict.smul_measure _

/-- **Necessity in Theorem 1.1 (`\label{eq:main}`)**: if `bergmanToeplitz φ` is compact, then
for every fixed `ρ ∈ Ioo (0 : ℝ) 1`, `bergmanDiskAvgFun ρ φ a → 0` as `|a| → 1⁻`. -/
theorem tendsto_bergmanDiskAvgFun_zero_of_isCompactOperator
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hT : IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun ρ φ a)
      diskUnitBoundaryFilter (𝓝 0) := by
  by_contra hnot
  rw [tendsto_diskUnitBoundaryFilter_iff] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hbad⟩ := hnot
  have hR_mem : ∀ j : ℕ, (1 - ((1 : ℝ) / 2) ^ (j + 1)) ∈ Ioo (0 : ℝ) 1 := fun j ↦
    ⟨sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j)),
      sub_lt_self _ (by positivity)⟩
  choose a ha_gt ha_ge using fun j : ℕ ↦ hbad (1 - ((1 : ℝ) / 2) ^ (j + 1)) (hR_mem j)
  have ha_norm : Tendsto (fun j : ℕ ↦ ‖(a j : ℂ)‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun j : ℕ ↦ 1 - ((1 : ℝ) / 2) ^ (j + 1)) (h := fun _ ↦ (1 : ℝ)) ?_
      tendsto_const_nhds (fun j ↦ (ha_gt j).le) (fun j ↦ (mem_ball_zero_iff.mp (a j).2).le)
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  obtain ⟨ζ, hζ_cl, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun j ↦ ball_subset_closedBall (a j).2)
  have hζ_norm : ‖ζ‖ = 1 :=
    tendsto_nhds_unique ((continuous_norm.tendsto ζ).comp hψ_lim)
      (ha_norm.comp hψ_mono.tendsto_atTop)
  let b : ℕ → ball (0 : ℂ) 1 := fun j ↦ a (ψ j)
  have hb_filter : Tendsto b atTop diskUnitBoundaryFilter := by
    rw [diskUnitBoundaryFilter_def, tendsto_comap_iff]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ha_norm.comp hψ_mono.tendsto_atTop)
      (Eventually.of_forall fun j ↦ mem_Iio.mpr (mem_ball_zero_iff.mp (b j).2))
  let B : ℂ → ℝ := (ball (0 : ℂ) ρ).indicator (fun _ ↦ (ρ ^ 2 * (1 - ρ) ^ 4)⁻¹)
  have hB_int : Integrable B Complex.diskAreaMeasure :=
    (integrable_const _).indicator isOpen_ball.measurableSet
  have hw_pt : ∀ w : ℂ, Tendsto (fun j : ℕ ↦ diskAvgWeightFun (b j).1 ρ w)
      atTop (𝓝 (diskAvgWeightFun ζ ρ w)) := fun w ↦ by
    simp_rw [diskAvgWeightFun_def]
    by_cases hw : w ∈ ball (0 : ℂ) ρ
    · simp_rw [indicator_of_mem hw]
      have hden_ζ : 1 - star ζ * w ≠ 0 := fun h0 ↦ by
        have h1 : ‖star ζ * w‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, norm_star, hζ_norm, one_mul] at h1; linarith [mem_ball_zero_iff.mp hw, hρ.2]
      have hstar_lim : Tendsto (fun j : ℕ ↦ star (b j).1) atTop (𝓝 (star ζ)) :=
        (continuous_star.tendsto ζ).comp hψ_lim
      have hden_lim : Tendsto (fun j : ℕ ↦ ‖(1 : ℂ) - star (b j).1 * w‖)
          atTop (𝓝 ‖(1 : ℂ) - star ζ * w‖) :=
        ((tendsto_const_nhds (x := (1 : ℂ))).sub (hstar_lim.mul_const w)).norm
      have hnorm_lim : Tendsto (fun j : ℕ ↦ ‖(b j).1‖) atTop (𝓝 ‖ζ‖) :=
        (continuous_norm.tendsto ζ).comp hψ_lim
      have hnum_lim : Tendsto (fun j : ℕ ↦ ((1 : ℝ) - ρ ^ 2 * ‖(b j).1‖ ^ 2) ^ 2)
          atTop (𝓝 (((1 : ℝ) - ρ ^ 2 * ‖ζ‖ ^ 2) ^ 2)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hnorm_lim.pow 2).const_mul (ρ ^ 2))).pow 2
      exact (Complex.continuous_ofReal.tendsto _).comp
        (hnum_lim.div ((hden_lim.pow 4).const_mul (ρ ^ 2))
          (mul_ne_zero (sq_pos_of_pos hρ.1).ne' (pow_ne_zero 4 (norm_pos_iff.mpr hden_ζ).ne')))
    · simp_rw [indicator_of_notMem hw]; exact tendsto_const_nhds
  have hdom_diff : ∀ j : ℕ, ∀ᵐ w ∂Complex.diskAreaMeasure,
      ‖diskAvgWeightFun (b j).1 ρ w - diskAvgWeightFun ζ ρ w‖ ≤ 2 * B w := fun j ↦
    Eventually.of_forall fun w ↦
      (norm_sub_le _ _).trans ((add_le_add (norm_diskAvgWeightFun_le hρ
        (ball_subset_closedBall (b j).2) w) (norm_diskAvgWeightFun_le hρ hζ_cl w)).trans_eq
        (by ring))
  have hL1_lim : Tendsto (fun j : ℕ ↦
      ∫ w, ‖diskAvgWeightFun (b j).1 ρ w - diskAvgWeightFun ζ ρ w‖ ∂Complex.diskAreaMeasure)
      atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun w ↦ 2 * B w)
      (fun j ↦ ((aestronglyMeasurable_diskAvgWeightFun hρ (b j).2).sub
        (aestronglyMeasurable_of_tendsto_ae _ (fun i ↦ aestronglyMeasurable_diskAvgWeightFun hρ
          (b i).2) (Eventually.of_forall hw_pt))).norm)
      (hB_int.const_mul 2)
      (fun j ↦ (hdom_diff j).mono fun w hw ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])
      (Eventually.of_forall fun w ↦ by simpa using (tendsto_sub_nhds_zero_iff.mpr (hw_pt w)).norm)
    rwa [integral_zero] at hdom
  have hζ_int : Integrable (diskAvgWeightFun ζ ρ) Complex.diskAreaMeasure :=
    hB_int.mono' (aestronglyMeasurable_of_tendsto_ae _
      (fun i ↦ aestronglyMeasurable_diskAvgWeightFun hρ (b i).2) (Eventually.of_forall hw_pt))
      (Eventually.of_forall (norm_diskAvgWeightFun_le hρ hζ_cl))
  let Hζ : Lp ℂ 1 Complex.diskAreaMeasure := (memLp_one_iff_integrable.mpr hζ_int).toLp _
  have h1_lim := (tendsto_integral_compMobiusInvolution_zero hT Hζ).comp hb_filter
  have havg_lim : Tendsto (fun j : ℕ ↦ bergmanDiskAvgFun ρ φ (b j)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using h1_lim.norm.add (hL1_lim.const_mul ‖φ‖)))
    rw [bergmanDiskAvgFun_eq_integral_mobiusInvolution hρ.1 hρ.2 φ (b j).2]
    have hφ_ae := (quasiMeasurePreserving_mobiusInvolution_diskAreaMeasure
      (b j).2).tendsto_ae.eventually (Lp.ae_norm_le_norm_top φ)
    have hHζ_ae := (memLp_one_iff_integrable.mpr hζ_int).coeFn_toLp
    have hint1 : Integrable (fun w ↦ φ (Complex.mobiusInvolution (b j).1 w) * Hζ w)
        Complex.diskAreaMeasure :=
      (integrable_lp_mul (compMobiusInvolutionLp (b j).1 (b j).2 φ) Hζ).congr
        (by filter_upwards [compMobiusInvolutionLp_coeFn_ae (b j).2 φ] with w h2; rw [h2])
    have hint2 : Integrable (fun w ↦ φ (Complex.mobiusInvolution (b j).1 w) *
          (diskAvgWeightFun (b j).1 ρ w - Hζ w)) Complex.diskAreaMeasure :=
      ((hB_int.const_mul 2).const_mul ‖φ‖).mono'
        (((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_mobiusInvolution_diskAreaMeasure (b j).2)).mul
          ((aestronglyMeasurable_diskAvgWeightFun hρ (b j).2).sub
            (Lp.aestronglyMeasurable Hζ)))
        (by filter_upwards [hφ_ae, hHζ_ae, hdom_diff j] with w hφw hHζ hbd
            rw [norm_mul, hHζ]; exact mul_le_mul hφw hbd (norm_nonneg _) (norm_nonneg φ))
    have hsplit : ∫ w, φ (Complex.mobiusInvolution (b j).1 w) * diskAvgWeightFun (b j).1 ρ w
          ∂Complex.diskAreaMeasure =
        (∫ w, φ (Complex.mobiusInvolution (b j).1 w) * Hζ w ∂Complex.diskAreaMeasure) +
        (∫ w, φ (Complex.mobiusInvolution (b j).1 w) *
          (diskAvgWeightFun (b j).1 ρ w - Hζ w) ∂Complex.diskAreaMeasure) := by
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); ring
    have hbd2 : ‖∫ w, φ (Complex.mobiusInvolution (b j).1 w) *
          (diskAvgWeightFun (b j).1 ρ w - Hζ w) ∂Complex.diskAreaMeasure‖ ≤
        ‖φ‖ * ∫ w, ‖diskAvgWeightFun (b j).1 ρ w - diskAvgWeightFun ζ ρ w‖
          ∂Complex.diskAreaMeasure := by
      calc
        _ ≤ ∫ w, ‖φ (Complex.mobiusInvolution (b j).1 w) *
              (diskAvgWeightFun (b j).1 ρ w - Hζ w)‖ ∂Complex.diskAreaMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w, ‖φ‖ * ‖diskAvgWeightFun (b j).1 ρ w - diskAvgWeightFun ζ ρ w‖
              ∂Complex.diskAreaMeasure :=
            integral_mono_ae hint2.norm
              (((hB_int.const_mul 2).mono' ((aestronglyMeasurable_diskAvgWeightFun hρ (b j).2).sub
                (aestronglyMeasurable_of_tendsto_ae _ (fun i ↦
                  aestronglyMeasurable_diskAvgWeightFun hρ (b i).2)
                  (Eventually.of_forall hw_pt))).norm
                (by filter_upwards [hdom_diff j] with w hw
                    rwa [Real.norm_of_nonneg (norm_nonneg _)])).const_mul ‖φ‖)
              (by filter_upwards [hφ_ae, hHζ_ae] with w hφw hHζ
                  rw [norm_mul, hHζ]; exact mul_le_mul_of_nonneg_right hφw (norm_nonneg _))
        _ = ‖φ‖ * ∫ w, ‖diskAvgWeightFun (b j).1 ρ w - diskAvgWeightFun ζ ρ w‖
              ∂Complex.diskAreaMeasure := integral_const_mul _ _
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add le_rfl hbd2)
  have hnorm0 : Tendsto (fun j : ℕ ↦ ‖bergmanDiskAvgFun ρ φ (b j)‖) atTop (𝓝 0) := by
    have h := (continuous_norm.tendsto (0 : ℂ)).comp havg_lim
    rwa [Function.comp_def, norm_zero] at h
  obtain ⟨j, hj⟩ := ((Metric.tendsto_nhds.mp hnorm0 ε₀ hε₀).mono fun j hj ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hj).exists
  exact not_lt_of_ge (by simpa [dist_zero_right] using ha_ge (ψ j)) hj

/-- **Necessity in Theorem 1.1 (`(i) ⇒ (ii)`, `\label{eq:bergman}`)**: if `bergmanToeplitz φ` is
compact, then for every fixed Bergman metric radius `r > 0`, `bergmanMetricAvgFun r φ a → 0` as
`|a| → 1⁻`. -/
theorem tendsto_bergmanMetricAvgFun_zero_of_isCompactOperator
    {φ : Lp ℂ ∞ Complex.diskAreaMeasure}
    (hT : IsCompactOperator (Complex.DiskBergmanSpace.bergmanToeplitz φ))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a)
      diskUnitBoundaryFilter (𝓝 0) := by
  have h_eq : (fun a : ball (0 : ℂ) 1 ↦ bergmanMetricAvgFun r φ a) =
      fun a : ball (0 : ℂ) 1 ↦ bergmanDiskAvgFun (Real.tanh r) φ a :=
    funext fun a ↦ bergmanMetricAvgFun_eq_bergmanDiskAvgFun r φ a.2
  rw [h_eq]
  have htanh_pos : 0 < Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) zero_lt_two)
      (div_pos (add_pos (Real.exp_pos r) (Real.exp_pos (-r))) zero_lt_two)
  exact tendsto_bergmanDiskAvgFun_zero_of_isCompactOperator hT ⟨htanh_pos, Real.tanh_lt_one r⟩

end Necessity

end Papers.arxiv_2609_24614

end
