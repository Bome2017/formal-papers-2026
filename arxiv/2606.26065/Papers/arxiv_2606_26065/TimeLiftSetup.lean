module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.FourFlatteningExtension
public import Papers.arxiv_2606_26065.OrderZeroAmplitude
public import Papers.arxiv_2606_26065.SchattenFlattenings
public import Papers.arxiv_2606_26065.SymbolFlattening
public import Papers.arxiv_2606_26065.TimeChaining
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten

import PaperLib.MeasureTheory.Covering.ClosedBallAverage
import PaperLib.MeasureTheory.Covering.DoublingMetricMeasure

/-!
# Time-Regularity Setup, Pullback Telescope, and Galerkin Shell Stabilization

Formalizes the pullback four-flattening three-term telescope, the time-dependent localized model
`LocalizedTimeModel`, Assumption `ass:time` (`\eqref{eq:m-inc}`--`\eqref{eq:time-absorb}`, `C^θ`
cutoff convergence, and the Galerkin-state finite-state stabilization condition), intrinsic
`K_ρ` shell stabilization for `(rhoGalerkin1, rhoGalerkin2)`, and the logarithmic flattening
bound for `dyadicFlatScale` (`arXiv:2606.26065`, Section 3.1).

## Main declarations

* `Papers.arxiv_2606_26065.pullbackFourFlattening`,
  `Papers.arxiv_2606_26065.gaugeSubSum_pullback_sub_le`: covariance-pullback flattenings and
  exact three-term difference telescope.
* `Papers.arxiv_2606_26065.LocalizedTimeModel`,
  `Papers.arxiv_2606_26065.TimeRegularityAssumption`,
  `Papers.arxiv_2606_26065.blockTimeTriple`,
  `Papers.arxiv_2606_26065.GalerkinFiniteStateCondition`: time-dependent localized model and
  Assumption `ass:time`.
* `Papers.arxiv_2606_26065.rhoGalerkinPair_finite_states`: uniform `K_ρ` finite-state and
  eventual-`⊤` shell stabilization of `(rhoGalerkin1, rhoGalerkin2)`.
* `Papers.arxiv_2606_26065.baseKernel_bounded_dyadicFlatScale_le`,
  `Papers.arxiv_2606_26065.log_le_inv_mul_rpow`: logarithmic Schatten-exponent elimination for
  admissible dyadic triples.

## Source correspondence

Formalizes Section 3.1 (`\label{ass:time}`, `\eqref{eq:m-inc}`--`\eqref{eq:time-absorb}`, and the
three-term pullback telescope and dyadic flattening bounds in `\label{thm:block}`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory Set TauCeti TauCeti.OperatorIdealFamily
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

lemma separableSpace_L2Freq (d : ℕ) : SeparableSpace (L2Freq d) := by
  have _ : IsBorelRegularMetricMeasure (volume : Measure (FreqSpace d)) :=
    isBorelRegularMetricMeasure_euclidean_volume d
  exact separableSpace_lp_of_isBorelRegular_of_secondCountable (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

/-! ### 1. Pullback Four-Flattenings and Exact Three-Term Telescope -/

section PullbackTelescope

variable {𝒜 ℬ 𝒜tilde ℬtilde 𝒞 ℰ : Type*}
  [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
  [NormedAddCommGroup ℬ] [InnerProductSpace ℝ ℬ] [CompleteSpace ℬ]
  [NormedAddCommGroup 𝒜tilde] [InnerProductSpace ℝ 𝒜tilde] [CompleteSpace 𝒜tilde]
  [NormedAddCommGroup ℬtilde] [InnerProductSpace ℝ ℬtilde] [CompleteSpace ℬtilde]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]

private lemma hilbertTensorMap_sub_left {U₁ U₂ V₁ V₂ : Type*}
    [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁]
    [NormedAddCommGroup U₂] [InnerProductSpace ℝ U₂]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    (A₁ A₂ : U₁ →L[ℝ] U₂) (B : V₁ →L[ℝ] V₂) :
    hilbertTensorMap (A₁ - A₂) B = hilbertTensorMap A₁ B - hilbertTensorMap A₂ B := by
  refine hilbertTensor_ext_pure fun u v ↦ ?_
  rw [hilbertTensorMap_pure, sub_apply, sub_apply, hilbertTensorMap_pure, hilbertTensorMap_pure,
    pureHilbertTensor_def, pureHilbertTensor_def, pureHilbertTensor_def,
    TensorProduct.sub_tmul, UniformSpace.Completion.coe_sub]

private lemma hilbertTensorMap_sub_right {U₁ U₂ V₁ V₂ : Type*}
    [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁]
    [NormedAddCommGroup U₂] [InnerProductSpace ℝ U₂]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    (A : U₁ →L[ℝ] U₂) (B₁ B₂ : V₁ →L[ℝ] V₂) :
    hilbertTensorMap A (B₁ - B₂) = hilbertTensorMap A B₁ - hilbertTensorMap A B₂ := by
  refine hilbertTensor_ext_pure fun u v ↦ ?_
  rw [hilbertTensorMap_pure, sub_apply, sub_apply, hilbertTensorMap_pure, hilbertTensorMap_pure,
    pureHilbertTensor_def, pureHilbertTensor_def, pureHilbertTensor_def,
    TensorProduct.tmul_sub, UniformSpace.Completion.coe_sub]

lemma fourFlatteningSystem_eq_of_eq {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (hH : H₁ = H₂) (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    F₁.f1 = F₂.f1 ∧ F₁.f2 = F₂.f2 ∧ F₁.f3 = F₂.f3 ∧ F₁.f4 = F₂.f4 := by
  subst hH
  refine ⟨hilbertTensor3_ext_pure fun a b c ↦ ext_inner_right ℝ fun e ↦ ?_,
    hilbertTensor3_ext_pure fun a b e ↦ ext_inner_right ℝ fun c ↦ ?_,
    hilbertTensor_ext_pure fun a c ↦ hilbertTensor_ext_inner_pure fun b e ↦ ?_,
    hilbertTensor_ext_pure fun b c ↦ hilbertTensor_ext_inner_pure fun a e ↦ ?_⟩
  · rw [F₁.inner_f1, F₂.inner_f1]
  · rw [F₁.inner_f2, F₂.inner_f2]
  · rw [F₁.inner_f3, F₂.inner_f3]
  · rw [F₁.inner_f4, F₂.inner_f4]

lemma maxFlatteningSchattenNorm_eq_of_eq {r : ℝ} (hr1 : 1 ≤ r)
    {H₁ H₂ : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (hH : H₁ = H₂)
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂) :
    maxFlatteningSchattenNorm r hr1 F₁ = maxFlatteningSchattenNorm r hr1 F₂ := by
  obtain ⟨e1, e2, e3, e4⟩ := fourFlatteningSystem_eq_of_eq hH F₁ F₂
  simp only [maxFlatteningSchattenNorm_def, e1, e2, e3, e4]

/-- Covariance-pullback `FourFlatteningSystem` associated with `pullbackLeft H U1 U2`. -/
def pullbackFourFlattening {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    FourFlatteningSystem (pullbackLeft H U1 U2) where
  f1 := F.f1 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ 𝒞)
  f2 := F.f2 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ ℰ)
  f3 := hilbertTensorMap (ContinuousLinearMap.adjoint U2) (ContinuousLinearMap.id ℝ ℰ) ∘L
    F.f3 ∘L hilbertTensorMap U1 (ContinuousLinearMap.id ℝ 𝒞)
  f4 := hilbertTensorMap (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.id ℝ ℰ) ∘L
    F.f4 ∘L hilbertTensorMap U2 (ContinuousLinearMap.id ℝ 𝒞)
  inner_f1 a b c e := by
    simp only [ContinuousLinearMap.comp_apply, hilbertTensorMap_pure,
      ContinuousLinearMap.id_apply, F.inner_f1, pullbackLeft_apply]
  inner_f2 a b c e := by
    simp only [ContinuousLinearMap.comp_apply, hilbertTensorMap_pure,
      ContinuousLinearMap.id_apply, F.inner_f2, pullbackLeft_apply]
  inner_f3 a b c e := by
    simp only [ContinuousLinearMap.comp_apply, hilbertTensorMap_pure, ContinuousLinearMap.id_apply,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_hilbertTensorMap,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id, F.inner_f3,
      pullbackLeft_apply]
  inner_f4 a b c e := by
    simp only [ContinuousLinearMap.comp_apply, hilbertTensorMap_pure, ContinuousLinearMap.id_apply,
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_hilbertTensorMap,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_id, F.inner_f4,
      pullbackLeft_apply]

@[simp] lemma pullbackFourFlattening_f1 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    (pullbackFourFlattening F U1 U2).f1 =
      F.f1 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ 𝒞) := by
  unfold pullbackFourFlattening; rfl

@[simp] lemma pullbackFourFlattening_f2 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    (pullbackFourFlattening F U1 U2).f2 =
      F.f2 ∘L hilbertTensorMap (hilbertTensorMap U1 U2) (ContinuousLinearMap.id ℝ ℰ) := by
  unfold pullbackFourFlattening; rfl

@[simp] lemma pullbackFourFlattening_f3 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    (pullbackFourFlattening F U1 U2).f3 =
      hilbertTensorMap (ContinuousLinearMap.adjoint U2) (ContinuousLinearMap.id ℝ ℰ) ∘L
        F.f3 ∘L hilbertTensorMap U1 (ContinuousLinearMap.id ℝ 𝒞) := by
  unfold pullbackFourFlattening; rfl

@[simp] lemma pullbackFourFlattening_f4 {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    (pullbackFourFlattening F U1 U2).f4 =
      hilbertTensorMap (ContinuousLinearMap.adjoint U1) (ContinuousLinearMap.id ℝ ℰ) ∘L
        F.f4 ∘L hilbertTensorMap U2 (ContinuousLinearMap.id ℝ 𝒞) := by
  unfold pullbackFourFlattening; rfl

lemma isSchatten_gauge_ne_top {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} {hr1 : 1 ≤ r} {T : U →L[ℝ] V} (hT : IsSchatten r hr1 T) :
    (schatten ℝ r hr1).gauge T ≠ ∞ := by
  rw [← lt_top_iff_ne_top, ← operatorGauge_apply]
  exact OperatorGauge.mem_finiteSubmodule.1 hT

private lemma isSchatten_comp_comp {U U' V V' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [CompleteSpace U']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
    {r : ℝ} {hr1 : 1 ≤ r} (A : V →L[ℝ] V') {T : U →L[ℝ] V} (hT : IsSchatten r hr1 T)
    (B : U' →L[ℝ] U) : IsSchatten r hr1 (A ∘L T ∘L B) := by
  have hlt : (schatten ℝ r hr1).gauge T < ∞ := (isSchatten_gauge_ne_top hT).lt_top
  have hfin : ((schatten ℝ r hr1).operatorGauge U' V') (A ∘L T ∘L B) < ∞ := by
    rw [operatorGauge_apply]
    exact (gauge_schatten_comp_comp_le hr1 A T B).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hlt) eNorm_lt_top)
  exact OperatorGauge.mem_finiteSubmodule.2 hfin

lemma isSchatten_pullbackFourFlattening {r : ℝ} {hr1 : 1 ≤ r}
    {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ} {F : FourFlatteningSystem H}
    (hF : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    let Ft := pullbackFourFlattening F U1 U2
    IsSchatten r hr1 Ft.f1 ∧ IsSchatten r hr1 Ft.f2 ∧
      IsSchatten r hr1 Ft.f3 ∧ IsSchatten r hr1 Ft.f4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pullbackFourFlattening_f1, ← ContinuousLinearMap.id_comp F.f1]
    exact isSchatten_comp_comp (ContinuousLinearMap.id ℝ ℰ) hF.1 _
  · rw [pullbackFourFlattening_f2, ← ContinuousLinearMap.id_comp F.f2]
    exact isSchatten_comp_comp (ContinuousLinearMap.id ℝ 𝒞) hF.2.1 _
  · rw [pullbackFourFlattening_f3]
    exact isSchatten_comp_comp _ hF.2.2.1 _
  · rw [pullbackFourFlattening_f4]
    exact isSchatten_comp_comp _ hF.2.2.2 _

lemma sub_pullbackFourFlattening_eq {H_u H_v : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F_u : FourFlatteningSystem H_u) (F_v : FourFlatteningSystem H_v)
    (U1_u U1_v : 𝒜tilde →L[ℝ] 𝒜) (U2_u U2_v : ℬtilde →L[ℝ] ℬ) :
    let Fu := pullbackFourFlattening F_u U1_u U2_u
    let Fv := pullbackFourFlattening F_v U1_v U2_v
    let P1 := pullbackFourFlattening (subFourFlattening F_u F_v) U1_u U2_u
    let P2 := pullbackFourFlattening F_v (U1_u - U1_v) U2_u
    let P3 := pullbackFourFlattening F_v U1_v (U2_u - U2_v)
    Fu.f1 - Fv.f1 = P1.f1 + P2.f1 + P3.f1 ∧
      Fu.f2 - Fv.f2 = P1.f2 + P2.f2 + P3.f2 ∧
      Fu.f3 - Fv.f3 = P1.f3 + P2.f3 + P3.f3 ∧
      Fu.f4 - Fv.f4 = P1.f4 + P2.f4 + P3.f4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [pullbackFourFlattening_f1, pullbackFourFlattening_f2, pullbackFourFlattening_f3,
      pullbackFourFlattening_f4, subFourFlattening_f1, subFourFlattening_f2,
      subFourFlattening_f3, subFourFlattening_f4, hilbertTensorMap_sub_left,
      hilbertTensorMap_sub_right, map_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub] <;>
    abel

lemma gauge_pullback_le {r : ℝ} (hr : 2 ≤ r) {H : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F : FourFlatteningSystem H)
    (hF : IsSchatten r (by linarith) F.f1 ∧ IsSchatten r (by linarith) F.f2 ∧
      IsSchatten r (by linarith) F.f3 ∧ IsSchatten r (by linarith) F.f4)
    (U1 : 𝒜tilde →L[ℝ] 𝒜) (U2 : ℬtilde →L[ℝ] ℬ) :
    let Ft := pullbackFourFlattening F U1 U2
    ((schatten ℝ r (by linarith)).gauge Ft.f1).toReal ≤
        ‖U1‖ * ‖U2‖ * maxFlatteningSchattenNorm r (by linarith) F ∧
      ((schatten ℝ r (by linarith)).gauge Ft.f2).toReal ≤
        ‖U1‖ * ‖U2‖ * maxFlatteningSchattenNorm r (by linarith) F ∧
      ((schatten ℝ r (by linarith)).gauge Ft.f3).toReal ≤
        ‖U1‖ * ‖U2‖ * maxFlatteningSchattenNorm r (by linarith) F ∧
      ((schatten ℝ r (by linarith)).gauge Ft.f4).toReal ≤
        ‖U1‖ * ‖U2‖ * maxFlatteningSchattenNorm r (by linarith) F := by
  have hmax := max_schatten_flattening_pullback_le hr F (isSchatten_gauge_ne_top hF.1)
    (isSchatten_gauge_ne_top hF.2.1) (isSchatten_gauge_ne_top hF.2.2.1)
    (isSchatten_gauge_ne_top hF.2.2.2) U1 U2 (pullbackFourFlattening F U1 U2)
  rw [maxFlatteningSchattenNorm_def] at hmax
  exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hmax,
    ((le_max_right _ _).trans (le_max_left _ _)).trans hmax,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hmax,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hmax⟩

lemma gauge_add3_toReal_le {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {r : ℝ} (hr1 : 1 ≤ r) {A B C : U →L[ℝ] V}
    (hA : IsSchatten r hr1 A) (hB : IsSchatten r hr1 B) (hC : IsSchatten r hr1 C) :
    ((schatten ℝ r hr1).gauge (A + B + C)).toReal ≤
      ((schatten ℝ r hr1).gauge A).toReal + ((schatten ℝ r hr1).gauge B).toReal +
        ((schatten ℝ r hr1).gauge C).toReal := by
  have hAn := isSchatten_gauge_ne_top hA
  have hBn := isSchatten_gauge_ne_top hB
  have hCn := isSchatten_gauge_ne_top hC
  have h1 : (schatten ℝ r hr1).gauge (A + B + C) ≤
      (schatten ℝ r hr1).gauge A + (schatten ℝ r hr1).gauge B + (schatten ℝ r hr1).gauge C :=
    ((schatten ℝ r hr1).gauge_add_le (A + B) C).trans
      (add_le_add ((schatten ℝ r hr1).gauge_add_le A B) le_rfl)
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hAn, hBn⟩, hCn⟩)
    h1).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hAn, hBn⟩) hCn, ENNReal.toReal_add hAn hBn]

lemma gaugeSubSum_pullback_sub_le {r : ℝ} (hr : 2 ≤ r) {H_u H_v : FourLinearForm 𝒜 ℬ 𝒞 ℰ}
    (F_u : FourFlatteningSystem H_u) (F_v : FourFlatteningSystem H_v)
    (hFu : IsSchatten r (by linarith) F_u.f1 ∧ IsSchatten r (by linarith) F_u.f2 ∧
      IsSchatten r (by linarith) F_u.f3 ∧ IsSchatten r (by linarith) F_u.f4)
    (hFv : IsSchatten r (by linarith) F_v.f1 ∧ IsSchatten r (by linarith) F_v.f2 ∧
      IsSchatten r (by linarith) F_v.f3 ∧ IsSchatten r (by linarith) F_v.f4)
    (U1_u U1_v : 𝒜tilde →L[ℝ] 𝒜) (U2_u U2_v : ℬtilde →L[ℝ] ℬ) :
    gaugeSubSum (r := r) (by linarith) (pullbackFourFlattening F_u U1_u U2_u)
        (pullbackFourFlattening F_v U1_v U2_v) ≤
      4 * (‖U1_u‖ * ‖U2_u‖ *
          maxFlatteningSchattenNorm r (by linarith) (subFourFlattening F_u F_v) +
        ‖U1_u - U1_v‖ * ‖U2_u‖ * maxFlatteningSchattenNorm r (by linarith) F_v +
        ‖U1_v‖ * ‖U2_u - U2_v‖ * maxFlatteningSchattenNorm r (by linarith) F_v) := by
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨e1, e2, e3, e4⟩ := sub_pullbackFourFlattening_eq F_u F_v U1_u U1_v U2_u U2_v
  have hSub := isSchatten_subFourFlattening hFu hFv
  have hp1 := isSchatten_pullbackFourFlattening hSub U1_u U2_u
  have hp2 := isSchatten_pullbackFourFlattening hFv (U1_u - U1_v) U2_u
  have hp3 := isSchatten_pullbackFourFlattening hFv U1_v (U2_u - U2_v)
  have g1 := gauge_pullback_le hr (subFourFlattening F_u F_v) hSub U1_u U2_u
  have g2 := gauge_pullback_le hr F_v hFv (U1_u - U1_v) U2_u
  have g3 := gauge_pullback_le hr F_v hFv U1_v (U2_u - U2_v)
  have hb1 := (gauge_add3_toReal_le hr1 hp1.1 hp2.1 hp3.1).trans
    (add_le_add (add_le_add g1.1 g2.1) g3.1)
  have hb2 := (gauge_add3_toReal_le hr1 hp1.2.1 hp2.2.1 hp3.2.1).trans
    (add_le_add (add_le_add g1.2.1 g2.2.1) g3.2.1)
  have hb3 := (gauge_add3_toReal_le hr1 hp1.2.2.1 hp2.2.2.1 hp3.2.2.1).trans
    (add_le_add (add_le_add g1.2.2.1 g2.2.2.1) g3.2.2.1)
  have hb4 := (gauge_add3_toReal_le hr1 hp1.2.2.2 hp2.2.2.2 hp3.2.2.2).trans
    (add_le_add (add_le_add g1.2.2.2 g2.2.2.2) g3.2.2.2)
  rw [gaugeSubSum_def, e1, e2, e3, e4]; linarith

end PullbackTelescope

/-! ### 2. Time-Dependent Localized Model and Assumption `ass:time` -/

/-- Localized continuous-frequency second-chaos model satisfying `\eqref{eq:m-size}` and
`\eqref{eq:S-size}` (`sec:setup`). -/
structure LocalizedTimeModel (d K : ℕ) (T : ℝ) (ℋ₁ ℋ₂ : Type*)
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] where
  /-- Derivative regularity order `K > 4d`. -/
  hK : 4 * d < K
  /-- Nonnegative time horizon `T ≥ 0`. -/
  hT : 0 ≤ T
  /-- Dyadic near-output admissibility constants `c_ap ∈ (0, 1)` and `C_out ≥ 1`. -/
  adm : DyadicAdmissibility
  /-- Smooth compactly supported physical localization cutoffs `ρ, χ_in, χ_out`. -/
  cs : CutoffSystem d
  /-- Smooth high-frequency Galerkin multipliers `c_Λ^{(1)}, c_Λ^{(2)}`. -/
  gm : GalerkinMultipliers d
  /-- Soft incidence kernel `k ∈ L¹(ℝ^d) ∩ L²(ℝ^d)`. -/
  sk : SoftIncidenceKernel d
  /-- Deterministic multiplier envelope `K_det(N) > 0`. -/
  kDet : ℕ → ℝ
  /-- Positivity of `K_det(N)`. -/
  hkDet_pos : ∀ jN, 0 < kDet jN
  /-- Smooth frequency-time amplitudes `m_{Λ,N,Q,M,u}`. -/
  m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ
  /-- `C^K` regularity of `m_{Λ,N,Q,M,u}` on `Δ_T`. -/
  hm_smooth : ∀ Λ jN jQ jM, ∀ u ∈ TimeSimplex T, ContDiff ℝ K (m Λ jN jQ jM u)
  /-- Boundedness of all normalized rescaled derivatives of `m_{Λ,N,Q,M,u}` on `Δ_T`. -/
  hm_bdd : ∀ Λ jN jQ jM, ∀ u ∈ TimeSimplex T, ∀ k : Fin (K + 1),
    BddAbove (Set.range fun y ↦
      ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM (m Λ jN jQ jM u)) y‖)
  /-- Uniform normalized amplitude bound `C_m` (`\eqref{eq:m-size}`). -/
  C_m : ℝ
  /-- Nonnegativity of `C_m`. -/
  hC_m_nonneg : 0 ≤ C_m
  /-- Normalized order-zero symbol bound `\eqref{eq:m-size}` on `Δ_T`. -/
  hm_size : ∀ Λ jN jQ jM, ∀ u ∈ TimeSimplex T,
    symbolNorm K jN jQ jM (m Λ jN jQ jM u) ≤ C_m
  /-- First covariance synthesis operator `S_{1,Λ,N,s} : L² → ℋ₁`. -/
  S1 : GalerkinCutoff → ℕ → ℝ → (L2Freq d →L[ℝ] ℋ₁)
  /-- Second covariance synthesis operator `S_{2,Λ,N,t} : L² → ℋ₂`. -/
  S2 : GalerkinCutoff → ℕ → ℝ → (L2Freq d →L[ℝ] ℋ₂)
  /-- First covariance dyadic envelope `𝒜₁(N) > 0`. -/
  amp1 : ℕ → ℝ
  /-- Second covariance dyadic envelope `𝒜₂(N) > 0`. -/
  amp2 : ℕ → ℝ
  /-- Positivity of `𝒜₁(N)`. -/
  hamp1_pos : ∀ jN, 0 < amp1 jN
  /-- Positivity of `𝒜₂(N)`. -/
  hamp2_pos : ∀ jN, 0 < amp2 jN
  /-- Uniform synthesis constant `C_S` (`\eqref{eq:S-size}`). -/
  C_S : ℝ
  /-- Nonnegativity of `C_S`. -/
  hC_S_nonneg : 0 ≤ C_S
  /-- Uniform operator bound `\eqref{eq:S-size}` for `S₁` on `[0, T]`. -/
  hS1_size : ∀ Λ jN, ∀ s ∈ Icc (0 : ℝ) T, ‖S1 Λ jN s‖ ≤ C_S * amp1 jN
  /-- Uniform operator bound `\eqref{eq:S-size}` for `S₂` on `[0, T]`. -/
  hS2_size : ∀ Λ jN, ∀ t ∈ Icc (0 : ℝ) T, ‖S2 Λ jN t‖ ≤ C_S * amp2 jN

/-- Total centered envelope `𝒢(N) = K_det(N) 𝒜₁(N) 𝒜₂(N)` (`\eqref{eq:G-envelope}`). -/
def LocalizedTimeModel.gEnv {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN : ℕ) : ℝ :=
  totalCenteredEnvelope M.kDet M.amp1 M.amp2 jN

@[simp]
lemma LocalizedTimeModel.gEnv_apply {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN : ℕ) :
    M.gEnv jN = totalCenteredEnvelope M.kDet M.amp1 M.amp2 jN := by
  unfold LocalizedTimeModel.gEnv; rfl

lemma LocalizedTimeModel.gEnv_pos {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN : ℕ) : 0 < M.gEnv jN := by
  rw [LocalizedTimeModel.gEnv_apply, totalCenteredEnvelope_apply]
  exact mul_pos (mul_pos (M.hkDet_pos jN) (M.hamp1_pos jN)) (M.hamp2_pos jN)

/-- Time-increment, small-exponent absorption, and `C^θ` cutoff-convergence hypotheses
(`\label{ass:time}`, `\eqref{eq:m-inc}`--`\eqref{eq:time-absorb}`). -/
structure TimeRegularityAssumption {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) where
  /-- Upper Hölder threshold `θ₀ > 0`. -/
  theta0 : ℝ
  /-- Positivity of `θ₀`. -/
  htheta0_pos : 0 < theta0
  /-- Time-increment scale `Θ₀(N) ≥ 0` for the normalized amplitude. -/
  Theta0 : ℕ → ℝ
  /-- Time-increment scale `Θ₁(N) ≥ 0` for `S₁`. -/
  Theta1 : ℕ → ℝ
  /-- Time-increment scale `Θ₂(N) ≥ 0` for `S₂`. -/
  Theta2 : ℕ → ℝ
  /-- Nonnegativity of `Θ₀(N)`. -/
  hTheta0_nonneg : ∀ jN, 0 ≤ Theta0 jN
  /-- Nonnegativity of `Θ₁(N)`. -/
  hTheta1_nonneg : ∀ jN, 0 ≤ Theta1 jN
  /-- Nonnegativity of `Θ₂(N)`. -/
  hTheta2_nonneg : ∀ jN, 0 ≤ Theta2 jN
  /-- Increment constant `C_θ ≥ 0`. -/
  C_theta : ℝ → ℝ
  /-- Nonnegativity of `C_θ`. -/
  hC_theta_nonneg : ∀ θ, 0 ≤ C_theta θ
  /-- Amplitude time increment bound `\eqref{eq:m-inc}`. -/
  m_inc : ∀ {θ : ℝ}, 0 < θ → θ ≤ theta0 → ∀ Λ jN jQ jM,
    ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      symbolNorm K jN jQ jM (fun x ↦ M.m Λ jN jQ jM u x - M.m Λ jN jQ jM v x) ≤
        C_theta θ * (Theta0 jN) ^ θ * (simplexDist u v) ^ θ
  /-- First synthesis map time increment bound `\eqref{eq:S1-inc}`. -/
  S1_inc : ∀ {θ : ℝ}, 0 < θ → θ ≤ theta0 → ∀ Λ jN,
    ∀ s ∈ Icc (0 : ℝ) T, ∀ s' ∈ Icc (0 : ℝ) T,
      ‖M.S1 Λ jN s - M.S1 Λ jN s'‖ ≤
        C_theta θ * M.amp1 jN * (Theta1 jN) ^ θ * |s - s'| ^ θ
  /-- Second synthesis map time increment bound `\eqref{eq:S2-inc}`. -/
  S2_inc : ∀ {θ : ℝ}, 0 < θ → θ ≤ theta0 → ∀ Λ jN,
    ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T,
      ‖M.S2 Λ jN t - M.S2 Λ jN t'‖ ≤
        C_theta θ * M.amp2 jN * (Theta2 jN) ^ θ * |t - t'| ^ θ
  /-- Small-exponent polynomial absorption `\eqref{eq:time-absorb}`. -/
  time_absorb : ∀ eps : ℝ, 0 < eps → ∃ θ : ℝ, 0 < θ ∧ θ ≤ theta0 ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ jN : ℕ,
      (1 + Theta0 jN + Theta1 jN + Theta2 jN) ^ θ ≤ C * (dyadicScale jN) ^ eps
  /-- Uniform amplitude convergence along dyadic cutoffs `jL → ∞`. -/
  m_conv_unif : ∀ jN jQ jM : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ jL : ℕ in atTop,
    ∀ u ∈ TimeSimplex T,
      symbolNorm K jN jQ jM (fun x ↦
        M.m (jL : GalerkinCutoff) jN jQ jM u x - M.m ⊤ jN jQ jM u x) ≤ δ
  /-- `θ`-Hölder amplitude seminorm convergence along dyadic cutoffs `jL → ∞`. -/
  m_conv_holder : ∀ {θ : ℝ}, 0 < θ → θ ≤ theta0 → ∀ jN jQ jM : ℕ,
    ∀ δ : ℝ, 0 < δ → ∀ᶠ jL : ℕ in atTop,
      ∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
        symbolNorm K jN jQ jM (fun x ↦
          (M.m (jL : GalerkinCutoff) jN jQ jM u x - M.m ⊤ jN jQ jM u x) -
          (M.m (jL : GalerkinCutoff) jN jQ jM v x - M.m ⊤ jN jQ jM v x)) ≤
            δ * (simplexDist u v) ^ θ
  /-- Uniform `S₁` convergence along dyadic cutoffs `jL → ∞`. -/
  S1_conv_unif : ∀ jN : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ jL : ℕ in atTop,
    ∀ s ∈ Icc (0 : ℝ) T,
      ‖M.S1 (jL : GalerkinCutoff) jN s - M.S1 ⊤ jN s‖ ≤ δ
  /-- `θ`-Hölder `S₁` seminorm convergence along dyadic cutoffs `jL → ∞`. -/
  S1_conv_holder : ∀ {θ : ℝ}, 0 < θ → θ ≤ theta0 → ∀ jN : ℕ,
    ∀ δ : ℝ, 0 < δ → ∀ᶠ jL : ℕ in atTop,
      ∀ s ∈ Icc (0 : ℝ) T, ∀ s' ∈ Icc (0 : ℝ) T,
        ‖(M.S1 (jL : GalerkinCutoff) jN s - M.S1 ⊤ jN s) -
          (M.S1 (jL : GalerkinCutoff) jN s' - M.S1 ⊤ jN s')‖ ≤ δ * |s - s'| ^ θ
  /-- Uniform `S₂` convergence along dyadic cutoffs `jL → ∞`. -/
  S2_conv_unif : ∀ jN : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ jL : ℕ in atTop,
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖M.S2 (jL : GalerkinCutoff) jN t - M.S2 ⊤ jN t‖ ≤ δ
  /-- `θ`-Hölder `S₂` seminorm convergence along dyadic cutoffs `jL → ∞`. -/
  S2_conv_holder : ∀ {θ : ℝ}, 0 < θ → θ ≤ theta0 → ∀ jN : ℕ,
    ∀ δ : ℝ, 0 < δ → ∀ᶠ jL : ℕ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T,
        ‖(M.S2 (jL : GalerkinCutoff) jN t - M.S2 ⊤ jN t) -
          (M.S2 (jL : GalerkinCutoff) jN t' - M.S2 ⊤ jN t')‖ ≤ δ * |t - t'| ^ θ

/-- Restricted time-dependent triple `(m_{Λ,N,Q,M}|_{Δ_T}, S_{1,Λ,N}|_{[0,T]}, S_{2,Λ,N}|_{[0,T]})`
used in the Galerkin finite-state condition. -/
def blockTimeTriple {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (↥(TimeSimplex T) → JointFreq d → ℝ) ×
      (↥(Icc (0 : ℝ) T) → (L2Freq d →L[ℝ] ℋ₁)) ×
      (↥(Icc (0 : ℝ) T) → (L2Freq d →L[ℝ] ℋ₂)) :=
  (fun u ↦ M.m Λ jN jQ jM u.1, fun s ↦ M.S1 Λ jN s.1, fun t ↦ M.S2 Λ jN t.1)

@[simp]
lemma blockTimeTriple_apply {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    blockTimeTriple M Λ jN jQ jM =
      (fun u ↦ M.m Λ jN jQ jM u.1, fun s ↦ M.S1 Λ jN s.1, fun t ↦ M.S2 Λ jN t.1) := by
  unfold blockTimeTriple; rfl

/-- Standard Galerkin-state finite-state and stabilization condition in Assumption `ass:time`:
uniformly across dyadic triples `(jN, jQ, jM)`, `blockTimeTriple` assumes at most `lCut` distinct
states across `Λ` and is eventually equal to its `⊤` limiting state as `jL → ∞`. -/
structure GalerkinFiniteStateCondition {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) where
  /-- Uniform finite-state bound `L_cut ≥ 1` independent of dyadic scales. -/
  lCut : ℕ
  /-- Positivity of `L_cut`. -/
  hlCut_pos : 0 < lCut
  /-- Finite-state representation of `{blockTimeTriple M Λ jN jQ jM}_Λ` of size `≤ L_cut`. -/
  finite_states : ∀ jN jQ jM : ℕ, ∃ s : Finset GalerkinCutoff, s.card ≤ lCut ∧
    ∀ Λ : GalerkinCutoff, ∃ Λ₀ ∈ s,
      blockTimeTriple M Λ jN jQ jM = blockTimeTriple M Λ₀ jN jQ jM
  /-- Eventual stabilization to the `⊤` state along dyadic cutoffs `jL → ∞`. -/
  eventually_top : ∀ jN jQ jM : ℕ, ∀ᶠ jL : ℕ in atTop,
    blockTimeTriple M (jL : GalerkinCutoff) jN jQ jM = blockTimeTriple M ⊤ jN jQ jM

/-! ### 3. Intrinsic Shell Stabilization for `(rhoGalerkin1, rhoGalerkin2)` -/

section ShellStabilization

private lemma rhoScale_ne_zero_norm_between {d : ℕ} {cs : CutoffSystem d} {jN : ℕ}
    {ξ : FreqSpace d} (h : rhoScale cs jN ξ ≠ 0) :
    cs.r0 * dyadicScale jN ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ cs.r1 * dyadicScale jN := by
  have hmem : (dyadicScale jN)⁻¹ • ξ ∈ tsupport cs.rho :=
    subset_tsupport cs.rho (by simpa only [rhoScale_apply, Function.mem_support] using h)
  have hsub := cs.tsupport_rho_subset hmem
  have hdN := dyadicScale_pos jN
  have hnorm : ‖(dyadicScale jN)⁻¹ • ξ‖ = (dyadicScale jN)⁻¹ * ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdN.le)]
  rw [Set.mem_ofPred_eq, hnorm] at hsub
  refine ⟨?_, ?_⟩
  · calc cs.r0 * dyadicScale jN ≤ ((dyadicScale jN)⁻¹ * ‖ξ‖) * dyadicScale jN :=
          mul_le_mul_of_nonneg_right hsub.1 hdN.le
      _ = ‖ξ‖ := by field_simp [hdN.ne']
  · calc ‖ξ‖ = ((dyadicScale jN)⁻¹ * ‖ξ‖) * dyadicScale jN := by field_simp [hdN.ne']
      _ ≤ cs.r1 * dyadicScale jN := mul_le_mul_of_nonneg_right hsub.2 hdN.le

private lemma rhoGalerkin_eq_zero_of_le {d : ℕ} (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    {jN jL : ℕ} (hle : 2 * dyadicScale jL ≤ cs.r0 * dyadicScale jN) :
    rhoGalerkin1 cs gm (jL : GalerkinCutoff) jN = 0 ∧
      rhoGalerkin2 cs gm (jL : GalerkinCutoff) jN = 0 := by
  constructor <;> ext ξ <;> simp only [rhoGalerkin1_apply, rhoGalerkin2_apply, Pi.zero_apply]
  · by_cases h : rhoScale cs jN ξ = 0
    · rw [h, zero_mul]
    · rw [gm.zero_of_ge1 jL ξ (hle.trans (rhoScale_ne_zero_norm_between h).1), mul_zero]
  · by_cases h : rhoScale cs jN ξ = 0
    · rw [h, zero_mul]
    · rw [gm.zero_of_ge2 jL ξ (hle.trans (rhoScale_ne_zero_norm_between h).1), mul_zero]

lemma rhoGalerkin_eq_top_of_ge {d : ℕ} (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    {jN jL : ℕ} (hge : cs.r1 * dyadicScale jN ≤ dyadicScale jL) :
    rhoGalerkin1 cs gm (jL : GalerkinCutoff) jN = rhoGalerkin1 cs gm ⊤ jN ∧
      rhoGalerkin2 cs gm (jL : GalerkinCutoff) jN = rhoGalerkin2 cs gm ⊤ jN := by
  constructor <;> ext ξ <;> simp only [rhoGalerkin1_apply, rhoGalerkin2_apply,
    gm.top_eq_one1, gm.top_eq_one2, mul_one]
  · by_cases h : rhoScale cs jN ξ = 0
    · rw [h, zero_mul]
    · rw [gm.one_of_le1 jL ξ ((rhoScale_ne_zero_norm_between h).2.trans hge), mul_one]
  · by_cases h : rhoScale cs jN ξ = 0
    · rw [h, zero_mul]
    · rw [gm.one_of_le2 jL ξ ((rhoScale_ne_zero_norm_between h).2.trans hge), mul_one]

/-- Intrinsic finite-state and eventual stabilization property of the shell-truncated Galerkin
pairs `(rhoGalerkin1 cs gm Λ jN, rhoGalerkin2 cs gm Λ jN)`: there exists `K_rho ≥ 1` independent
of `jN` and `gm` such that across all `Λ : GalerkinCutoff` at most `K_rho` distinct pairs occur,
and for fixed `jN` the sequence stabilizes identically to `⊤` for all sufficiently large `jL`. -/
theorem rhoGalerkinPair_finite_states {d : ℕ} (cs : CutoffSystem d) (gm : GalerkinMultipliers d) :
    ∃ K_rho : ℕ, 0 < K_rho ∧ ∀ jN : ℕ,
      (∃ s_rho : Finset GalerkinCutoff, s_rho.card ≤ K_rho ∧
        ∀ Λ : GalerkinCutoff, ∃ Λ₀ ∈ s_rho,
          (rhoGalerkin1 cs gm Λ jN, rhoGalerkin2 cs gm Λ jN) =
            (rhoGalerkin1 cs gm Λ₀ jN, rhoGalerkin2 cs gm Λ₀ jN)) ∧
      (∀ᶠ jL : ℕ in atTop,
        (rhoGalerkin1 cs gm (jL : GalerkinCutoff) jN,
          rhoGalerkin2 cs gm (jL : GalerkinCutoff) jN) =
        (rhoGalerkin1 cs gm ⊤ jN, rhoGalerkin2 cs gm ⊤ jN)) := by
  classical
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * cs.r1 / cs.r0) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 2, Nat.succ_pos _, fun jN ↦ ?_⟩
  have htop : ∀ᶠ jL : ℕ in atTop,
      (rhoGalerkin1 cs gm (jL : GalerkinCutoff) jN, rhoGalerkin2 cs gm (jL : GalerkinCutoff) jN) =
        (rhoGalerkin1 cs gm ⊤ jN, rhoGalerkin2 cs gm ⊤ jN) := by
    obtain ⟨jL0, hjL0⟩ :=
      pow_unbounded_of_one_lt (cs.r1 * dyadicScale jN) (by norm_num : (1 : ℝ) < 2)
    refine eventually_atTop.mpr ⟨jL0, fun jL hjL ↦ ?_⟩
    have hle : cs.r1 * dyadicScale jN ≤ dyadicScale jL := by
      have : (2 : ℝ) ^ jL0 ≤ dyadicScale jL := by
        rw [dyadicScale_apply]; exact pow_le_pow_right₀ (by norm_num) hjL
      linarith
    have hpair := rhoGalerkin_eq_top_of_ge cs gm hle
    exact Prod.ext hpair.1 hpair.2
  refine ⟨?_, htop⟩
  let mid : ℕ → Prop := fun jL ↦
    cs.r0 * dyadicScale jN < 2 * dyadicScale jL ∧ dyadicScale jL < cs.r1 * dyadicScale jN
  by_cases hmid : ∃ jL : ℕ, mid jL
  · let a : ℕ := Nat.find hmid
    have ha : mid a := Nat.find_spec hmid
    have hmid_sub : ∀ jL : ℕ, mid jL → jL ∈ Finset.Ico a (a + k) := fun jL hjL ↦ by
      rw [Finset.mem_Ico]
      refine ⟨Nat.find_min' hmid hjL, ?_⟩
      by_contra! hge
      have h1 : (2 : ℝ) ^ k ≤ dyadicScale jL / dyadicScale a := by
        have hp : (2 : ℝ) ^ k * dyadicScale a = dyadicScale (a + k) := by
          rw [dyadicScale_apply, dyadicScale_apply, pow_add]; ring
        have hle : dyadicScale (a + k) ≤ dyadicScale jL := by
          rw [dyadicScale_apply, dyadicScale_apply]; exact pow_le_pow_right₀ (by norm_num) hge
        exact (le_div_iff₀ (dyadicScale_pos a)).mpr (hp ▸ hle)
      have h2 : dyadicScale jL / dyadicScale a < 2 * cs.r1 / cs.r0 := by
        have h_num : dyadicScale jL < cs.r1 * dyadicScale jN := hjL.2
        have h_den : cs.r0 * dyadicScale jN / 2 < dyadicScale a := by linarith [ha.1]
        have hr1_nn : 0 ≤ cs.r1 := cs.hr0_pos.le.trans cs.hr0_lt_r1.le
        have h_den_pos : 0 < cs.r0 * dyadicScale jN / 2 :=
          div_pos (mul_pos cs.hr0_pos (dyadicScale_pos jN)) two_pos
        calc dyadicScale jL / dyadicScale a
            < (cs.r1 * dyadicScale jN) / (cs.r0 * dyadicScale jN / 2) :=
              div_lt_div₀ h_num h_den.le (mul_nonneg hr1_nn (dyadicScale_pos jN).le) h_den_pos
          _ = 2 * cs.r1 / cs.r0 := by field_simp [(dyadicScale_pos jN).ne']
      linarith [hk, h1, h2]
    by_cases hlow : ∃ jL : ℕ, 2 * dyadicScale jL ≤ cs.r0 * dyadicScale jN
    · obtain ⟨jL0, hjL0⟩ := hlow
      let s_rho : Finset GalerkinCutoff :=
        insert (⊤ : GalerkinCutoff)
          (insert (jL0 : GalerkinCutoff)
            ((Finset.Ico a (a + k)).image fun j : ℕ ↦ (j : GalerkinCutoff)))
      refine ⟨s_rho, ?_, fun Λ ↦ ?_⟩
      · calc s_rho.card
            ≤ (insert (jL0 : GalerkinCutoff)
                ((Finset.Ico a (a + k)).image fun j : ℕ ↦ (j : GalerkinCutoff))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (((Finset.Ico a (a + k)).image fun j : ℕ ↦
                (j : GalerkinCutoff)).card + 1) + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) _
          _ ≤ ((Finset.Ico a (a + k)).card + 1) + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) _
          _ = k + 2 := by rw [Nat.card_Ico]; omega
      · induction Λ using WithTop.recTopCoe with
        | top => exact ⟨⊤, Finset.mem_insert_self _ _, rfl⟩
        | coe jL =>
          by_cases h1 : 2 * dyadicScale jL ≤ cs.r0 * dyadicScale jN
          · refine ⟨(jL0 : GalerkinCutoff), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                ?_⟩
            have p1 := rhoGalerkin_eq_zero_of_le cs gm h1
            have p2 := rhoGalerkin_eq_zero_of_le cs gm hjL0
            exact Prod.ext (p1.1.trans p2.1.symm) (p1.2.trans p2.2.symm)
          · by_cases h2 : cs.r1 * dyadicScale jN ≤ dyadicScale jL
            · refine ⟨⊤, Finset.mem_insert_self _ _, ?_⟩
              have p1 := rhoGalerkin_eq_top_of_ge cs gm h2
              exact Prod.ext p1.1 p1.2
            · refine ⟨(jL : GalerkinCutoff), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (hmid_sub jL ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩))),
                rfl⟩
    · let s_rho : Finset GalerkinCutoff :=
        insert (⊤ : GalerkinCutoff)
          ((Finset.Ico a (a + k)).image fun j : ℕ ↦ (j : GalerkinCutoff))
      refine ⟨s_rho, ?_, fun Λ ↦ ?_⟩
      · calc s_rho.card
            ≤ ((Finset.Ico a (a + k)).image fun j : ℕ ↦ (j : GalerkinCutoff)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (Finset.Ico a (a + k)).card + 1 := Nat.add_le_add_right Finset.card_image_le _
          _ = k + 1 := by rw [Nat.card_Ico]; omega
          _ ≤ k + 2 := by omega
      · induction Λ using WithTop.recTopCoe with
        | top => exact ⟨⊤, Finset.mem_insert_self _ _, rfl⟩
        | coe jL =>
          have h1 : cs.r0 * dyadicScale jN < 2 * dyadicScale jL := by
            by_contra! hle; exact hlow ⟨jL, hle⟩
          by_cases h2 : cs.r1 * dyadicScale jN ≤ dyadicScale jL
          · refine ⟨⊤, Finset.mem_insert_self _ _, ?_⟩
            have p1 := rhoGalerkin_eq_top_of_ge cs gm h2
            exact Prod.ext p1.1 p1.2
          · refine ⟨(jL : GalerkinCutoff), Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (hmid_sub jL ⟨h1, lt_of_not_ge h2⟩)), rfl⟩
  · by_cases hlow : ∃ jL : ℕ, 2 * dyadicScale jL ≤ cs.r0 * dyadicScale jN
    · obtain ⟨jL0, hjL0⟩ := hlow
      let s_rho : Finset GalerkinCutoff := {⊤, (jL0 : GalerkinCutoff)}
      refine ⟨s_rho, ?_, fun Λ ↦ ?_⟩
      · calc s_rho.card ≤ 2 := Finset.card_le_two
          _ ≤ k + 2 := by omega
      · induction Λ using WithTop.recTopCoe with
        | top => exact ⟨⊤, by simp [s_rho], rfl⟩
        | coe jL =>
          by_cases h1 : 2 * dyadicScale jL ≤ cs.r0 * dyadicScale jN
          · refine ⟨(jL0 : GalerkinCutoff), by simp [s_rho], ?_⟩
            have p1 := rhoGalerkin_eq_zero_of_le cs gm h1
            have p2 := rhoGalerkin_eq_zero_of_le cs gm hjL0
            exact Prod.ext (p1.1.trans p2.1.symm) (p1.2.trans p2.2.symm)
          · have h2 : cs.r1 * dyadicScale jN ≤ dyadicScale jL := by
              by_contra! hlt; exact hmid ⟨jL, lt_of_not_ge h1, hlt⟩
            refine ⟨⊤, by simp [s_rho], ?_⟩
            have p1 := rhoGalerkin_eq_top_of_ge cs gm h2
            exact Prod.ext p1.1 p1.2
    · refine ⟨{⊤}, by simp, fun Λ ↦ ?_⟩
      induction Λ using WithTop.recTopCoe with
      | top => exact ⟨⊤, Finset.mem_singleton_self _, rfl⟩
      | coe jL =>
        have h1 : cs.r0 * dyadicScale jN < 2 * dyadicScale jL := by
          by_contra! hle; exact hlow ⟨jL, hle⟩
        have h2 : cs.r1 * dyadicScale jN ≤ dyadicScale jL := by
          by_contra! hlt; exact hmid ⟨jL, h1, hlt⟩
        refine ⟨⊤, Finset.mem_singleton_self _, ?_⟩
        have p1 := rhoGalerkin_eq_top_of_ge cs gm h2
        exact Prod.ext p1.1 p1.2

end ShellStabilization

/-! ### 4. Logarithmic Flattening Reduction for Admissible Dyadic Triples -/

section FlatScaleLog

lemma baseKernel_bounded_dyadicFlatScale_le {d : ℕ} (adm : DyadicAdmissibility)
    (r : ℝ) (jN jQ jM : ℕ) (hadm : IsAdmissibleTriad adm jN jQ jM)
    (hr_ge : Real.log (dyadicScale jN * dyadicScale jQ * dyadicScale jM) ≤ r) (_hr2 : 2 ≤ r) :
    dyadicFlatScale d r jN jQ jM ≤
      Real.exp d * (1 + adm.cOut ^ ((d : ℝ) / 2)) *
        (dyadicScale jN) ^ ((d : ℝ) / 2) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2)) := by
  have hdN := dyadicScale_pos jN
  have hdQ := dyadicScale_pos jQ
  have hdM := dyadicScale_pos jM
  have h1N := one_le_dyadicScale jN
  have h1Q := one_le_dyadicScale jQ
  have h1M := one_le_dyadicScale jM
  have hr_pos : 0 < r := by linarith
  have hpow_le : ∀ j : ℕ, 1 ≤ dyadicScale j →
      dyadicScale j ≤ dyadicScale jN * dyadicScale jQ * dyadicScale jM →
      (dyadicScale j) ^ ((d : ℝ) / r) ≤ Real.exp d := fun j hj1 hjle ↦ by
    have hlog : Real.log (dyadicScale j) ≤ r :=
      (Real.log_le_log (by linarith) hjle).trans hr_ge
    have harg : (d : ℝ) / r * Real.log (dyadicScale j) ≤ (d : ℝ) := by
      calc (d : ℝ) / r * Real.log (dyadicScale j)
          ≤ (d : ℝ) / r * r := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (d : ℝ) := div_mul_cancel₀ _ hr_pos.ne'
    rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log _)]
    exact Real.exp_le_exp.mpr harg
  have hNr := hpow_le jN h1N (by
    calc dyadicScale jN = dyadicScale jN * 1 * 1 := by ring
      _ ≤ dyadicScale jN * dyadicScale jQ * dyadicScale jM := by gcongr)
  have hQr := hpow_le jQ h1Q (by
    calc dyadicScale jQ = 1 * dyadicScale jQ * 1 := by ring
      _ ≤ dyadicScale jN * dyadicScale jQ * dyadicScale jM := by gcongr)
  have hMr := hpow_le jM h1M (by
    calc dyadicScale jM = 1 * 1 * dyadicScale jM := by ring
      _ ≤ dyadicScale jN * dyadicScale jQ * dyadicScale jM := by gcongr)
  have hcOut1 : 1 ≤ adm.cOut := adm.hcOut_ge_one
  have hQ_adm : dyadicScale jQ ≤ adm.cOut * dyadicScale jN :=
    (isAdmissibleTriad_iff adm jN jQ jM).mp hadm |>.1.trans
      (mul_le_mul_of_nonneg_right (adm.hcAp_lt_one.le.trans hcOut1) hdN.le)
  have hM_adm : dyadicScale jM ≤ adm.cOut * dyadicScale jN :=
    ((isAdmissibleTriad_iff adm jN jQ jM).mp hadm).2
  have hQM : (dyadicScale jQ) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) ≤
      adm.cOut ^ ((d : ℝ) / 2) * (dyadicScale jN) ^ ((d : ℝ) / 2) *
        ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2)) := by
    have hQr' := Real.rpow_le_rpow hdQ.le hQ_adm (by positivity : 0 ≤ (d : ℝ) / 2)
    have hMr' := Real.rpow_le_rpow hdM.le hM_adm (by positivity : 0 ≤ (d : ℝ) / 2)
    rw [Real.mul_rpow (by linarith) hdN.le] at hQr' hMr'
    have hnnQ : 0 ≤ (dyadicScale jQ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg hdQ.le _
    have hnnM : 0 ≤ (dyadicScale jM) ^ ((d : ℝ) / 2) := Real.rpow_nonneg hdM.le _
    calc (dyadicScale jQ) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2)
        ≤ (adm.cOut ^ ((d : ℝ) / 2) * (dyadicScale jN) ^ ((d : ℝ) / 2)) *
            (dyadicScale jM) ^ ((d : ℝ) / 2) := mul_le_mul_of_nonneg_right hQr' hnnM
      _ ≤ (adm.cOut ^ ((d : ℝ) / 2) * (dyadicScale jN) ^ ((d : ℝ) / 2)) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnnQ) (by positivity)
      _ = _ := by ring
  have hcOut_ge : 1 ≤ adm.cOut ^ ((d : ℝ) / 2) :=
    Real.one_le_rpow hcOut1 (by positivity)
  rw [dyadicFlatScale_apply]
  calc (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
          (dyadicScale jM) ^ ((d : ℝ) / r) +
        (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) *
          (dyadicScale jQ) ^ ((d : ℝ) / r) +
        (dyadicScale jQ) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) *
          (dyadicScale jN) ^ ((d : ℝ) / r)
      ≤ (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) * Real.exp d +
          (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) * Real.exp d +
          (dyadicScale jQ) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) * Real.exp d := by
        gcongr
    _ = Real.exp d * ((dyadicScale jN) ^ ((d : ℝ) / 2) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2)) +
          (dyadicScale jQ) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2)) := by ring
    _ ≤ Real.exp d * (1 * (dyadicScale jN) ^ ((d : ℝ) / 2) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2)) +
          adm.cOut ^ ((d : ℝ) / 2) * (dyadicScale jN) ^ ((d : ℝ) / 2) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2) + (dyadicScale jM) ^ ((d : ℝ) / 2))) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hQM) (Real.exp_pos d).le
    _ = _ := by ring

lemma log_le_inv_mul_rpow {x α : ℝ} (_hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) α)
  have h2 : α * Real.log x ≤ x ^ α := by
    rw [← Real.log_rpow (by linarith)]; linarith
  calc Real.log x = α⁻¹ * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ α⁻¹ * x ^ α := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα.le)

end FlatScaleLog

end Papers.arxiv_2606_26065
