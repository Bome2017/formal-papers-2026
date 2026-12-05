module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.BisphericalGeometry

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Weighted `k`-Plane Transform `R_α` and Dual Weighted `k`-Plane Transform `R_α^*`

This module defines the weighted totally geodesic `k`-plane transform `R_α` and its dual
transform `R_α^*` on real hyperbolic space `HypSpace m` (`ℍ^{m+1}`) from Section 3 of Datta,
Deshmukh, and Kumar (`arXiv:2610.39502v1`), in Lean with standard axioms:

1. **Weighted totally geodesic `k`-plane transform `R_α`** (Definition 3.1, Eq. `(3.1)`):
   `eWeightedKPlaneTransform` (`ℝ≥0∞`), `IsWeightedKPlaneIntegrableAt`, `weightedKPlaneTransform`
   (Bochner integral into any real Banach space), reduction at `α = k` to the unweighted
   totally geodesic `k`-plane transform, `O(m + 1)`-equivariance, and measurability via
   a Gaussian-weighted ambient lift (`xiKAmbientLiftMap`).
2. **Dual weighted `k`-plane transform `R_α^*`** (Definition 3.4, Eqs. `(3.3)`–`(3.4)`):
   the canonical `O(m + 1)`-induced probability measure `xiKThroughMeasure` on `{ξ ∈ Ξ_k | x ∈ ξ}`,
   independence of the Lorentz coset representative `g` with `g • 0 = x`,
   `eDualWeightedKPlaneTransform`, `dualWeightedKPlaneTransform`, and Borel/strong measurability.

## Main declarations

* `Papers.arxiv_2610_39502.eWeightedKPlaneTransform`,
  `Papers.arxiv_2610_39502.IsWeightedKPlaneIntegrableAt`,
  `Papers.arxiv_2610_39502.weightedKPlaneTransform`,
  `Papers.arxiv_2610_39502.measurable_weightedKPlaneTransform`.
* `Papers.arxiv_2610_39502.xiKThroughMeasure`,
  `Papers.arxiv_2610_39502.xiKThroughMeasure_eq_map_of_smul_hypOrigin`,
  `Papers.arxiv_2610_39502.eDualWeightedKPlaneTransform`,
  `Papers.arxiv_2610_39502.dualWeightedKPlaneTransform`,
  `Papers.arxiv_2610_39502.measurable_dualWeightedKPlaneTransform`.

## Source correspondence

* Section 3 (`\label{TransfosmPreliminariesSection}`, lines 220–266):
  * Definition 3.1 (`\label{WeightedKPlaneTransform}`, Eq. `(3.1)`): `eWeightedKPlaneTransform`,
    `IsWeightedKPlaneIntegrableAt`, `weightedKPlaneTransform`.
  * Definition 3.4 & Remark 3.6 (`\label{DualTransformDefinition}`, Eqs. `(3.3)` & `(3.4)`):
    `xiKThroughMeasure`, `xiKThroughMeasure_eq_map_of_smul_hypOrigin`,
    `eDualWeightedKPlaneTransform`, `dualWeightedKPlaneTransform`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal InnerProductSpace Manifold Matrix Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Weighted `k`-Plane Transform `R_α` (Definition 3.1) -/

/-- Extended nonnegative **weighted totally geodesic `k`-plane transform** `R_α F(ξ) ∈ ℝ≥0∞`
on `HypSpace m` (`1 ≤ k`), integrating `F(x) sinh^{α - k} d(x, u_ξ)` against the intrinsic
`k`-dimensional Riemannian submanifold measure `xiKSubmanifoldMeasure hk1 ξ`. -/
def eWeightedKPlaneTransform {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    (F : HypSpace m → ℝ≥0∞) (ξ : XiK m k) : ℝ≥0∞ :=
  ∫⁻ x, F x * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
    ∂xiKSubmanifoldMeasure hk1 ξ

theorem eWeightedKPlaneTransform_def {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    (F : HypSpace m → ℝ≥0∞) (ξ : XiK m k) :
    eWeightedKPlaneTransform hk1 α F ξ =
      ∫⁻ x, F x * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
        ∂xiKSubmanifoldMeasure hk1 ξ := by rfl

/-- Pointwise Lebesgue integrability of the weighted `k`-plane integrand
`x ↦ sinh^{α - k} d(x, u_ξ) • f(x)` along `ξ ∈ Ξ_k(ℍ^{m+1})`. -/
def IsWeightedKPlaneIntegrableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (f : HypSpace m → E) (ξ : XiK m k) : Prop :=
  Integrable (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x)
    (xiKSubmanifoldMeasure hk1 ξ)

theorem isWeightedKPlaneIntegrableAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (f : HypSpace m → E) (ξ : XiK m k) :
    IsWeightedKPlaneIntegrableAt hk1 α f ξ ↔
      Integrable (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x)
        (xiKSubmanifoldMeasure hk1 ξ) := by rfl

/-- Bochner **weighted totally geodesic `k`-plane transform** `R_α f(ξ)` for Banach-space-valued
(including `ℝ`- and `ℂ`-valued) functions `f : HypSpace m → E`. -/
def weightedKPlaneTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (f : HypSpace m → E) (ξ : XiK m k) : E :=
  ∫ x, Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x
    ∂xiKSubmanifoldMeasure hk1 ξ

theorem weightedKPlaneTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (f : HypSpace m → E) (ξ : XiK m k) :
    weightedKPlaneTransform hk1 α f ξ =
      ∫ x, Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x
        ∂xiKSubmanifoldMeasure hk1 ξ := by rfl

/-- Singletons have measure zero under `riemannianVolume` on `HypSpace d` (`d + 1 ≥ 1`). -/
theorem riemannianVolume_singleton_hypSpace (d : ℕ) (p : HypSpace d) :
    riemannianVolume (𝓡 (d + 1)) (HypSpace d) {p} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) := inferInstance
  have hpre : WithMetric.ofWithMetric ⁻¹' ({p.ofWithMetric} :
      Set (EuclideanSpace ℝ (Fin (d + 1)))) = {p} := by
    ext z; simp [WithMetric.ofWithMetric_inj]
  rw [← hpre, ← Measure.map_apply WithMetric.continuous_ofWithMetric.measurable
    (measurableSet_singleton _), map_ofWithMetric_riemannianVolume_hypSpace,
    withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton, measure_singleton,
    zero_smul, lintegral_zero_measure]

/-- Singletons have measure zero under `xiKSubmanifoldMeasure hk1 ξ` (`1 ≤ k`). -/
theorem xiKSubmanifoldMeasure_singleton {m k : ℕ} (hk1 : 1 ≤ k) (ξ : XiK m k) (p : HypSpace m) :
    xiKSubmanifoldMeasure hk1 ξ {p} = 0 := by
  have hm : Measurable (fun x : HypSpace (k - 1) ↦ (xiKIsoParam hk1 ξ x).1) :=
    (continuous_subtype_val.comp (xiKIsoParam hk1 ξ).continuous).measurable
  rw [xiKSubmanifoldMeasure_def, Measure.map_apply hm (measurableSet_singleton p)]
  have hsub : ((fun x : HypSpace (k - 1) ↦ (xiKIsoParam hk1 ξ x).1) ⁻¹' {p}).Subsingleton := by
    intro x hx y hy
    exact (xiKIsoParam hk1 ξ).injective (Subtype.ext (hx.trans hy.symm))
  rcases hsub.eq_empty_or_singleton with hemp | ⟨q, hq⟩
  · rw [hemp, measure_empty]
  · rw [hq, riemannianVolume_singleton_hypSpace]

private lemma measurable_sinh_hypDist_rpow {m : ℕ} (u : HypSpace m) (β : ℝ) :
    Measurable (fun x : HypSpace m ↦ Real.sinh (hypDist x u) ^ β) := by
  have hc : Continuous (fun x : HypSpace m ↦ hypDist x u) := by
    simpa only [hypDist_comm _ u] using continuous_hypDist_right u
  exact (Real.continuous_sinh.measurable.comp hc.measurable).pow_const β

/-- Characterization of `IsWeightedKPlaneIntegrableAt` via finiteness of
`eWeightedKPlaneTransform` on `‖f ·‖ₑ`. -/
theorem isWeightedKPlaneIntegrableAt_iff_eWeightedKPlaneTransform_lt_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f : HypSpace m → E} {ξ : XiK m k}
    (hf : AEStronglyMeasurable f (xiKSubmanifoldMeasure hk1 ξ)) :
    IsWeightedKPlaneIntegrableAt hk1 α f ξ ↔
      eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ < ⊤ := by
  have hsm : AEStronglyMeasurable
      (fun x ↦ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x)
      (xiKSubmanifoldMeasure hk1 ξ) :=
    (measurable_sinh_hypDist_rpow (originFoot ξ) (α - (k : ℝ))).aestronglyMeasurable.smul hf
  rw [isWeightedKPlaneIntegrableAt_def, Integrable, and_iff_right hsm,
    HasFiniteIntegral, eWeightedKPlaneTransform_def]
  have hcongr : ∀ x : HypSpace m,
      ‖Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • f x‖ₑ =
        ‖f x‖ₑ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))) :=
    fun x ↦ by
      have hnn : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
        Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
      rw [eNorm_smul, Real.eNorm_of_nonneg hnn, mul_comm]
  simp_rw [hcongr]

/-- Pointwise `enorm` domination `‖R_α f(ξ)‖ₑ ≤ R_α (‖f ·‖ₑ)(ξ)`. -/
theorem enorm_weightedKPlaneTransform_le_eWeightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (f : HypSpace m → E) (ξ : XiK m k) :
    ‖weightedKPlaneTransform hk1 α f ξ‖ₑ ≤
      eWeightedKPlaneTransform hk1 α (fun x ↦ ‖f x‖ₑ) ξ := by
  rw [weightedKPlaneTransform_def, eWeightedKPlaneTransform_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x ↦ ?_)
  have hnn : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
    Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
  rw [eNorm_smul, Real.eNorm_of_nonneg hnn, mul_comm]

/-- At `α = k`, `eWeightedKPlaneTransform` reduces to the unweighted `k`-plane `lintegral`. -/
@[simp]
theorem eWeightedKPlaneTransform_natCast_self {m k : ℕ} (hk1 : 1 ≤ k)
    (F : HypSpace m → ℝ≥0∞) (ξ : XiK m k) :
    eWeightedKPlaneTransform hk1 (k : ℝ) F ξ = ∫⁻ x, F x ∂xiKSubmanifoldMeasure hk1 ξ := by
  rw [eWeightedKPlaneTransform_def]
  simp [sub_self]

/-- At `α = k`, `weightedKPlaneTransform` reduces to the unweighted totally geodesic `k`-plane
transform `∫ x, f x ∂xiKSubmanifoldMeasure hk1 ξ`. -/
@[simp]
theorem weightedKPlaneTransform_natCast_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (f : HypSpace m → E) (ξ : XiK m k) :
    weightedKPlaneTransform hk1 (k : ℝ) f ξ = ∫ x, f x ∂xiKSubmanifoldMeasure hk1 ξ := by
  rw [weightedKPlaneTransform_def]
  simp [sub_self]

/-- `O(m + 1)`-equivariance of `eWeightedKPlaneTransform` (composition form). -/
theorem eWeightedKPlaneTransform_orthActXiK_comp {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    (F : HypSpace m → ℝ≥0∞) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    eWeightedKPlaneTransform hk1 α F (orthActXiK Q ξ) =
      eWeightedKPlaneTransform hk1 α
        (fun x ↦ F (LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) • x))
        ξ := by
  let KQ := LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)
  have hemb : MeasurableEmbedding (fun x : HypSpace m ↦ KQ • x) := by
    have heq : (fun x : HypSpace m ↦ KQ • x) = ⇑KQ.toIsom.toDiffeomorph.toHomeomorph :=
      funext fun x ↦ by
        change KQ • x = KQ.toIsom x
        rw [LorentzGroup.toIsom_apply]
    rw [heq]
    exact KQ.toIsom.toDiffeomorph.toHomeomorph.measurableEmbedding
  rw [eWeightedKPlaneTransform_def, orthActXiK_def, ← map_lorentz_xiKSubmanifoldMeasure hk1 KQ ξ,
    hemb.lintegral_map, eWeightedKPlaneTransform_def]
  refine lintegral_congr fun x ↦ ?_
  rw [← orthActXiK_def, originFoot_orthActXiK]
  change F (KQ • x) * ENNReal.ofReal (Real.sinh (hypDist (KQ • x) (KQ • originFoot ξ)) ^ _) = _
  rw [hypDist_smul]

/-- `O(m + 1)`-equivariance of `eWeightedKPlaneTransform`. -/
theorem eWeightedKPlaneTransform_orthActXiK {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    (F : HypSpace m → ℝ≥0∞) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    eWeightedKPlaneTransform hk1 α
      (fun x ↦ F ((LorentzGroup.ofOrthogonal
        (MeasureTheory.orthToLinearIsometryEquiv Q))⁻¹ • x))
      (orthActXiK Q ξ) =
      eWeightedKPlaneTransform hk1 α F ξ := by
  rw [eWeightedKPlaneTransform_orthActXiK_comp]
  simp

/-- `O(m + 1)`-equivariance of `weightedKPlaneTransform` (composition form). -/
theorem weightedKPlaneTransform_orthActXiK_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (f : HypSpace m → E)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    weightedKPlaneTransform hk1 α f (orthActXiK Q ξ) =
      weightedKPlaneTransform hk1 α
        (fun x ↦ f (LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q) • x))
        ξ := by
  let KQ := LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q)
  have hemb : MeasurableEmbedding (fun x : HypSpace m ↦ KQ • x) := by
    have heq : (fun x : HypSpace m ↦ KQ • x) = ⇑KQ.toIsom.toDiffeomorph.toHomeomorph :=
      funext fun x ↦ by
        change KQ • x = KQ.toIsom x
        rw [LorentzGroup.toIsom_apply]
    rw [heq]
    exact KQ.toIsom.toDiffeomorph.toHomeomorph.measurableEmbedding
  rw [weightedKPlaneTransform_def, orthActXiK_def, ← map_lorentz_xiKSubmanifoldMeasure hk1 KQ ξ,
    hemb.integral_map, weightedKPlaneTransform_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [← orthActXiK_def, originFoot_orthActXiK]
  change Real.sinh (hypDist (KQ • x) (KQ • originFoot ξ)) ^ _ • f (KQ • x) = _
  rw [hypDist_smul]

/-- `O(m + 1)`-equivariance of `weightedKPlaneTransform`. -/
theorem weightedKPlaneTransform_orthActXiK
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) (f : HypSpace m → E)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (ξ : XiK m k) :
    weightedKPlaneTransform hk1 α
      (fun x ↦ f ((LorentzGroup.ofOrthogonal
        (MeasureTheory.orthToLinearIsometryEquiv Q))⁻¹ • x))
      (orthActXiK Q ξ) =
      weightedKPlaneTransform hk1 α f ξ := by
  rw [weightedKPlaneTransform_orthActXiK_comp]
  simp

/-! #### Jointly Continuous Ambient Lift for Measurability of `R_α` on `Ξ_k(ℍ^{m+1})` -/

private def xiKAmbientLiftMap {m k : ℕ} (ξ : XiK m k)
    (z : EuclideanSpace ℝ (Fin (m + 1))) : HypSpace m :=
  let P := (xiKNormalBundleHomeomorph m k ξ).1.1.1
  let p₀ := hypLift (originFoot ξ).ofWithMetric
  have hp_mem : hypTime (P z) • p₀ + ((0 : ℝ), P z) ∈
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) := by
    have hP_mem : P z ∈ xiKSlice ξ := by
      have hP_eq : P z = (xiKSlice ξ).starProjection z := by
        dsimp only [P]
        rw [coe_xiKNormalBundleHomeomorph, xiKNormalBundleEquiv_apply_fst]
      rw [hP_eq]
      exact Submodule.starProjection_apply_mem _ z
    have horth : ⟪(originFoot ξ).ofWithMetric, P z⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp (originFoot_ofWithMetric_mem_slice_orth ξ) _
        hP_mem
    rw [mem_hyperboloid]
    refine ⟨?_, ?_⟩
    · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [add_zero, hypLift_fst]
      exact mul_pos (hypTime_pos _) (hypTime_pos _)
    · rw [minkowskiNormSq_def]
      dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [add_zero, hypLift_fst, hypLift_snd, ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, conj_trivial, horth,
        real_inner_comm (originFoot ξ).ofWithMetric (P z), horth, mul_zero,
        add_zero, zero_add, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have h1 := hypTime_sq (originFoot ξ).ofWithMetric
      have h2 := hypTime_sq (P z)
      linear_combination h2 + hypTime (P z) ^ 2 * h1
  (hypSpaceToHyperboloid m).symm ⟨hypTime (P z) • p₀ + ((0 : ℝ), P z), hp_mem⟩

private lemma continuous_xiKAmbientLiftMap (m k : ℕ) :
    Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      xiKAmbientLiftMap q.1 q.2) := by
  have hP : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      (xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2) :=
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
      ((xiKNormalBundleHomeomorph m k).continuous.comp continuous_fst)))).clm_apply continuous_snd
  have hp0 : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hypLift (originFoot q.1).ofWithMetric) := by
    have hy := (continuous_originFoot_ofWithMetric m k).comp
      (continuous_fst (Y := EuclideanSpace ℝ (Fin (m + 1))))
    have heq : (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
        hypLift (originFoot q.1).ofWithMetric) =
        fun q ↦ (hypTime (originFoot q.1).ofWithMetric, (originFoot q.1).ofWithMetric) :=
      funext fun _ ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
    rw [heq]
    exact (contDiff_hypTime.continuous.comp hy).prodMk hy
  refine (hypSpaceToHyperboloid m).symm.continuous.comp (Continuous.subtype_mk ?_ _)
  exact ((contDiff_hypTime.continuous.comp hP).smul hp0).add (continuous_const.prodMk hP)

private lemma gaussianMoment_pos_and_lt_top' (d : ℕ) :
    0 < ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) ∧
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))) < ⊤ := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ d * Real.exp (-r ^ 2)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (d : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))) < ⊤ := by
    refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans_lt
      hint.hasFiniteIntegral
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le d) (Real.exp_pos _).le)]
  have hpos : 0 < ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1])
    calc (0 : ℝ≥0∞) < ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := by
          simp [Real.volume_Ioo, Real.exp_pos]
      _ ≤ ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 : ℝ) ≤ r ^ d := one_le_pow₀ hr.1.le
          have h2 : Real.exp (-4) ≤ Real.exp (-r ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2])
          nlinarith [Real.exp_pos (-4)]
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) :=
          lintegral_mono_set hsub
  exact ⟨hpos, hfin⟩

private lemma euclideanGaussian_pos_and_lt_top (d : ℕ) :
    0 < (∫⁻ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) ∧
      (∫⁻ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) < ⊤ := by
  rcases d with _ | d'
  · have : Unique (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      rw [volume_euclideanSpace_eq_dirac]
      simp
    have hconst : ∀ w : EuclideanSpace ℝ (Fin 0),
        ENNReal.ofReal (Real.exp (-‖w‖ ^ 2)) = 1 := fun w ↦ by
      rw [Subsingleton.elim w 0]
      simp
    simp_rw [hconst]
    rw [lintegral_const, hvol, one_mul]
    exact ⟨zero_lt_one, ENNReal.one_lt_top⟩
  · have : Nontrivial (EuclideanSpace ℝ (Fin (d' + 1))) := inferInstance
    obtain ⟨hm_pos, hm_top⟩ := gaussianMoment_pos_and_lt_top' d'
    have hm : Measurable (fun w : EuclideanSpace ℝ (Fin (d' + 1)) ↦
        ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) :=
      (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm,
      finrank_euclideanSpace_fin, Nat.add_sub_cancel]
    have hray : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d') *
          ENNReal.ofReal (Real.exp (-‖r • (u : EuclideanSpace ℝ (Fin (d' + 1)))‖ ^ 2))) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d' * Real.exp (-r ^ 2)) := fun u ↦ by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le,
        ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    simp_rw [hray]
    rw [lintegral_const, ← ofReal_sphereArea]
    have hs_pos : 0 < ENNReal.ofReal (sphereArea (d' + 1)) :=
      ENNReal.ofReal_pos.mpr (sphereArea_pos (Nat.succ_pos d'))
    exact ⟨ENNReal.mul_pos hm_pos.ne' hs_pos.ne',
      ENNReal.mul_lt_top hm_top ENNReal.ofReal_lt_top⟩

private lemma xiKSubmanifoldMeasure_ambient_eq {m k : ℕ} (hk1 : 1 ≤ k) (ξ : XiK m k) :
    ∃ U : WithLp 2 (EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1 - k))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      ∃ φ : HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ},
        (∀ x y, hypDist (φ x).1 (φ y).1 = hypDist x y) ∧
        ∀ (v : EuclideanSpace ℝ (Fin ((k - 1) + 1)))
          (w : EuclideanSpace ℝ (Fin (m + 1 - k))),
          (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w))) =
            U (WithLp.toLp 2 (v, 0)) ∧
          ‖U (WithLp.toLp 2 (v, w)) -
              (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w)))‖ = ‖w‖ ∧
          hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w)))) =
            hypTime v ∧
          xiKAmbientLiftMap ξ (U (WithLp.toLp 2 (v, w))) =
            (φ (WithMetric.toWithMetric (hypMetric (k - 1)) v)).1 := by
  have hk_le : k ≤ m + 1 := by
    have hle := Submodule.finrank_le ξ.1
    rw [ξ.2.1, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at hle
    omega
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  have hdim_V : Module.finrank ℝ (xiKSlice ξ) = (k - 1) + 1 :=
    (finrank_xiKSlice ξ).trans hk_eq.symm
  have hdim_O : Module.finrank ℝ (xiKSlice ξ)ᗮ = m + 1 - k := by
    have h := Submodule.finrank_add_finrank_orthogonal (xiKSlice ξ)
    rw [finrank_euclideanSpace_fin, finrank_xiKSlice ξ] at h
    omega
  let bV := (stdOrthonormalBasis ℝ (xiKSlice ξ)).reindex (finCongr hdim_V)
  let bO := (stdOrthonormalBasis ℝ (xiKSlice ξ)ᗮ).reindex (finCongr hdim_O)
  let f_lin : WithLp 2 (EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1 - k))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun p ↦ ∑ i, p.ofLp.1 i • (bV i : EuclideanSpace ℝ (Fin (m + 1))) +
        ∑ j, p.ofLp.2 j • (bO j : EuclideanSpace ℝ (Fin (m + 1)))
      map_add' := fun p q ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c p ↦ by
        dsimp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
        simp only [smul_add, Finset.smul_sum, smul_smul, RingHom.id_apply] }
  have hbV : ∀ i₁ i₂, ⟪(bV i₁ : EuclideanSpace ℝ (Fin (m + 1))),
      (bV i₂ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = if i₁ = i₂ then 1 else 0 := fun i₁ i₂ ↦ by
    by_cases h : i₁ = i₂
    · subst h
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
      have hn : ‖(bV i₁ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := bV.orthonormal.1 i₁
      rw [hn, one_pow]
    · rw [ite_eq_right h]; exact bV.orthonormal.2 h
  have hf_inner : ∀ p q, ⟪f_lin p, f_lin q⟫_ℝ = ⟪p, q⟫_ℝ := fun p q ↦ by
    have horth_VO : ∀ i j, ⟪(bV i : EuclideanSpace ℝ (Fin (m + 1))),
        (bO j : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = 0 := fun i j ↦
      (Submodule.mem_orthogonal (xiKSlice ξ) _).mp (bO j).2 _ (bV i).2
    have horth_OV : ∀ j i, ⟪(bO j : EuclideanSpace ℝ (Fin (m + 1))),
        (bV i : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = 0 := fun j i ↦ by
      rw [real_inner_comm]; exact horth_VO i j
    have hbO : ∀ j₁ j₂, ⟪(bO j₁ : EuclideanSpace ℝ (Fin (m + 1))),
        (bO j₂ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
      by_cases h : j₁ = j₂
      · subst h
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
        have hn : ‖(bO j₁ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := bO.orthonormal.1 j₁
        rw [hn, one_pow]
      · rw [ite_eq_right h]; exact bO.orthonormal.2 h
    change ⟪∑ i, p.ofLp.1 i • (bV i : EuclideanSpace ℝ (Fin (m + 1))) +
        ∑ j, p.ofLp.2 j • (bO j : EuclideanSpace ℝ (Fin (m + 1))),
      ∑ i, q.ofLp.1 i • (bV i : EuclideanSpace ℝ (Fin (m + 1))) +
        ∑ j, q.ofLp.2 j • (bO j : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = _
    simp only [inner_add_left, inner_add_right, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, horth_VO, horth_OV, hbV, hbO, mul_zero, Finset.sum_const_zero,
      add_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
  have hfinrank_eq : Module.finrank ℝ
      (WithLp 2 (EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1 - k)))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  let U := (LinearMap.isometryOfInner f_lin hf_inner).toLinearIsometryEquiv hfinrank_eq
  have hU_apply : ∀ v w, U (WithLp.toLp 2 (v, w)) =
      ∑ i, v i • (bV i : EuclideanSpace ℝ (Fin (m + 1))) +
        ∑ j, w j • (bO j : EuclideanSpace ℝ (Fin (m + 1))) := fun _ _ ↦ rfl
  let p₀ := hypSpaceToHyperboloid m (originFoot ξ)
  have hp₀_eq : (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) =
      hypLift (originFoot ξ).ofWithMetric := coe_hypSpaceToHyperboloid_apply m (originFoot ξ)
  let L_lin : (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
    { toFun := fun a ↦ a.1 • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
        ((0 : ℝ), ∑ i, a.2 i • (bV i : EuclideanSpace ℝ (Fin (m + 1))))
      map_add' := fun a b ↦ by
        apply Prod.ext
        · simp [add_smul]
        · simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
          abel
      map_smul' := fun c a ↦ by
        apply Prod.ext
        · simp [smul_smul]
        · simp [PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  let L : (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
    { toLinearMap := L_lin, cont := LinearMap.continuous_of_finiteDimensional L_lin }
  have hL_lor : ∀ a b, lorentzForm (L a) (L b) = lorentzForm a b := fun a b ↦ by
    have hv_orth : ∀ v : EuclideanSpace ℝ (Fin ((k - 1) + 1)),
        ⟪(originFoot ξ).ofWithMetric, ∑ i, v i • (bV i : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = 0 :=
      fun v ↦ by
        refine (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
          (originFoot_ofWithMetric_mem_slice_orth ξ) _ ?_
        exact (xiKSlice ξ).sum_mem fun i _ ↦ (xiKSlice ξ).smul_mem _ (bV i).2
    have hnorm_sum : ∀ v w : EuclideanSpace ℝ (Fin ((k - 1) + 1)),
        ⟪∑ i, v i • (bV i : EuclideanSpace ℝ (Fin (m + 1))),
          ∑ i, w i • (bV i : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = ⟪v, w⟫_ℝ := fun v w ↦ by
      have h := hf_inner (WithLp.toLp 2 (v, 0)) (WithLp.toLp 2 (w, 0))
      simpa [f_lin, WithLp.prod_inner_apply] using h
    change lorentzForm (a.1 • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
        ((0 : ℝ), ∑ i, a.2 i • (bV i : EuclideanSpace ℝ (Fin (m + 1)))))
      (b.1 • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
        ((0 : ℝ), ∑ i, b.2 i • (bV i : EuclideanSpace ℝ (Fin (m + 1))))) = _
    rw [lorentzForm_apply, lorentzForm_apply, hp₀_eq]
    dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hypLift_fst, hypLift_snd, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hv_orth b.2,
      real_inner_comm (originFoot ξ).ofWithMetric
        (∑ i, a.2 i • (bV i : EuclideanSpace ℝ (Fin (m + 1)))),
      hv_orth a.2, real_inner_self_eq_norm_sq, hnorm_sum]
    have htsq := hypTime_sq (originFoot ξ).ofWithMetric
    linear_combination -a.1 * b.1 * htsq
  have hL_mem : ∀ x : HypSpace (k - 1),
      L (hypLift x.ofWithMetric) ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun x ↦ by
      rw [mem_hyperboloid]
      have hsq : lorentzForm (L (hypLift x.ofWithMetric)) (L (hypLift x.ofWithMetric)) = -1 := by
        rw [hL_lor, lorentzForm_hypLift_self]
      have hmink : minkowskiNormSq (L (hypLift x.ofWithMetric)) = 1 := by
        linarith [lorentzForm_self (L (hypLift x.ofWithMetric))]
      have hpos : 0 < (L (hypLift x.ofWithMetric)).1 := by
        change 0 < (hypLift x.ofWithMetric).1 *
          (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))).1 + 0
        rw [add_zero, hypLift_fst, hp₀_eq, hypLift_fst]
        exact mul_pos (hypTime_pos _) (hypTime_pos _)
      exact ⟨hpos, hmink⟩
  have hL_xi : ∀ x : HypSpace (k - 1), L (hypLift x.ofWithMetric) ∈ ξ.1 := fun x ↦ by
    change (hypLift x.ofWithMetric).1 • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
      ((0 : ℝ), _) ∈ ξ.1
    refine ξ.1.add_mem (ξ.1.smul_mem _ ?_) (mem_xiKSlice_iff.mp ?_)
    · rw [hp₀_eq]; exact mem_xiKSet_iff.mp (originFoot_mem_xiKSet ξ)
    · exact (xiKSlice ξ).sum_mem fun i _ ↦ (xiKSlice ξ).smul_mem _ (bV i).2
  let L_inv_lin : (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) :=
    { toFun := fun w ↦ (-lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) w,
        WithLp.toLp 2 (fun i ↦ ⟪(bV i : EuclideanSpace ℝ (Fin (m + 1))), w.2⟫_ℝ))
      map_add' := fun a b ↦ Prod.ext (by simp [map_add]; ring) (by ext i; simp [inner_add_right])
      map_smul' := fun c a ↦ Prod.ext (by simp [map_smul]; ring)
        (by ext i; simp [inner_smul_right]) }
  let L_inv : (ℝ × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin ((k - 1) + 1))) :=
    { toLinearMap := L_inv_lin, cont := LinearMap.continuous_of_finiteDimensional L_inv_lin }
  have hL_Linv : ∀ w ∈ ξ.1, L (L_inv w) = w := fun w hw ↦ by
    rw [xiK_eq_span_originFoot_sup_slice] at hw
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨z, hz, rfl⟩ := hw₂
    dsimp only [LinearMap.inr_apply] at hsum
    rw [← hp₀_eq] at hsum; subst hsum
    have hzp : lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) ((0 : ℝ), z) = 0 := by
      rw [hp₀_eq, lorentzForm_apply, hypLift_fst, hypLift_snd, mul_zero, sub_zero]
      exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
        (originFoot_ofWithMetric_mem_slice_orth ξ) z hz
    have h1 : -lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
        (a • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ((0 : ℝ), z)) = a := by
      rw [map_add, map_smul, smul_eq_mul, hzp, add_zero,
        TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one]
      ring
    have h2 : ∀ i, ⟪(bV i : EuclideanSpace ℝ (Fin (m + 1))),
        (a • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ((0 : ℝ), z)).2⟫_ℝ =
        ⟪(bV i : EuclideanSpace ℝ (Fin (m + 1))), z⟫_ℝ := fun i ↦ by
      rw [Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right, hp₀_eq, hypLift_snd]
      dsimp only
      rw [real_inner_comm (originFoot ξ).ofWithMetric,
        (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
          (originFoot_ofWithMetric_mem_slice_orth ξ) _ (bV i).2, mul_zero, zero_add]
    have hz_sum : ∑ i, ⟪(bV i : EuclideanSpace ℝ (Fin (m + 1))), z⟫_ℝ •
        (bV i : EuclideanSpace ℝ (Fin (m + 1))) = z := by
      have hb := bV.sum_repr' ⟨z, hz⟩
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hb
    change (-lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
        (a • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ((0 : ℝ), z))) •
        (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
      ((0 : ℝ), ∑ i, ⟪(bV i : EuclideanSpace ℝ (Fin (m + 1))),
        (a • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) + ((0 : ℝ), z)).2⟫_ℝ •
        (bV i : EuclideanSpace ℝ (Fin (m + 1)))) = _
    rw [h1]; simp_rw [h2]; rw [hz_sum]
  have hy_mem : ∀ y : {x : HypSpace m // x ∈ xiKSet ξ},
      L_inv (hypLift y.1.ofWithMetric) ∈
        TauCeti.hyperboloid (EuclideanSpace ℝ (Fin ((k - 1) + 1))) := fun y ↦ by
    have hd := hL_Linv _ (mem_xiKSet_iff.mp y.2)
    have hsq : lorentzForm (L_inv (hypLift y.1.ofWithMetric))
        (L_inv (hypLift y.1.ofWithMetric)) = -1 := by
      rw [← hL_lor, hd, lorentzForm_hypLift_self]
    have hmink : minkowskiNormSq (L_inv (hypLift y.1.ofWithMetric)) = 1 := by
      linarith [lorentzForm_self (L_inv (hypLift y.1.ofWithMetric))]
    have hpos : 0 < (L_inv (hypLift y.1.ofWithMetric)).1 := by
      change 0 < -lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
        (hypLift y.1.ofWithMetric)
      have hcs := TauCeti.Hyperboloid.lorentzForm_le_neg_one p₀ (hypSpaceToHyperboloid m y.1)
      rw [coe_hypSpaceToHyperboloid_apply, coe_hypSpaceToHyperboloid_apply] at hcs
      rw [hp₀_eq]
      linarith
    exact mem_hyperboloid.mpr ⟨hpos, hmink⟩
  let φ : HypSpace (k - 1) ≃ₜ {x : HypSpace m // x ∈ xiKSet ξ} :=
    { toFun := fun x ↦ ⟨(hypSpaceToHyperboloid m).symm ⟨L (hypLift x.ofWithMetric), hL_mem x⟩, by
        rw [mem_xiKSet_iff, ← coe_hypSpaceToHyperboloid_apply,
          (hypSpaceToHyperboloid m).apply_symm_apply]
        exact hL_xi x⟩
      invFun := fun y ↦ (hypSpaceToHyperboloid (k - 1)).symm
        ⟨L_inv (hypLift y.1.ofWithMetric), hy_mem y⟩
      left_inv := fun x ↦ by
        apply (hypSpaceToHyperboloid (k - 1)).injective; apply Subtype.ext
        dsimp only
        rw [(hypSpaceToHyperboloid (k - 1)).apply_symm_apply]
        dsimp only
        have hsymm : hypLift ((hypSpaceToHyperboloid m).symm
            ⟨L (hypLift x.ofWithMetric), hL_mem x⟩).ofWithMetric = L (hypLift x.ofWithMetric) := by
          rw [← coe_hypSpaceToHyperboloid_apply, (hypSpaceToHyperboloid m).apply_symm_apply]
        rw [coe_hypSpaceToHyperboloid_apply, hsymm]
        apply Prod.ext
        · have h := hL_lor (1, 0) (hypLift x.ofWithMetric)
          have h10 : L (1, 0) = (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) := by
            change (1 : ℝ) • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
              ((0 : ℝ), ∑ i, (0 : EuclideanSpace ℝ (Fin ((k - 1) + 1))) i •
                (bV i : EuclideanSpace ℝ (Fin (m + 1)))) = _
            simp
          rw [h10] at h
          change -lorentzForm (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1)))
            (L (hypLift x.ofWithMetric)) = _
          rw [h, lorentzForm_apply, hypLift_fst, hypLift_snd, one_mul, inner_zero_left, zero_sub,
            neg_neg]
        · ext i
          change ⟪(bV i : EuclideanSpace ℝ (Fin (m + 1))),
            ((hypLift x.ofWithMetric).1 • (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
              ((0 : ℝ), ∑ j, (hypLift x.ofWithMetric).2 j •
                (bV j : EuclideanSpace ℝ (Fin (m + 1))))).2⟫_ℝ = _
          rw [Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right, hp₀_eq, hypLift_snd]
          dsimp only
          rw [real_inner_comm (originFoot ξ).ofWithMetric,
            (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp
              (originFoot_ofWithMetric_mem_slice_orth ξ) _ (bV i).2, mul_zero, zero_add,
            inner_sum]
          simp_rw [real_inner_smul_right]
          rw [Finset.sum_eq_single i]
          · rw [hbV i i, ite_eq_left rfl, mul_one, hypLift_snd]
          · intro j _ hj; rw [hbV i j, ite_eq_right hj.symm, mul_zero]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
      right_inv := fun y ↦ by
        apply Subtype.ext; apply (hypSpaceToHyperboloid m).injective; apply Subtype.ext
        dsimp only
        rw [(hypSpaceToHyperboloid m).apply_symm_apply]
        dsimp only
        have hsymm : hypLift ((hypSpaceToHyperboloid (k - 1)).symm
            ⟨L_inv (hypLift y.1.ofWithMetric), hy_mem y⟩).ofWithMetric =
            L_inv (hypLift y.1.ofWithMetric) := by
          rw [← coe_hypSpaceToHyperboloid_apply, (hypSpaceToHyperboloid (k - 1)).apply_symm_apply]
        rw [coe_hypSpaceToHyperboloid_apply, hsymm]
        exact hL_Linv _ (mem_xiKSet_iff.mp y.2)
      continuous_toFun := by
        refine Continuous.subtype_mk ((hypSpaceToHyperboloid m).symm.continuous.comp
          (Continuous.subtype_mk (L.continuous.comp ?_) _)) _
        have heq : (fun x : HypSpace (k - 1) ↦ hypLift x.ofWithMetric) =
            fun x ↦ (hypTime x.ofWithMetric, x.ofWithMetric) :=
          funext fun _ ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
        rw [heq]
        exact (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric).prodMk
          WithMetric.continuous_ofWithMetric
      continuous_invFun := by
        refine (hypSpaceToHyperboloid (k - 1)).symm.continuous.comp
          (Continuous.subtype_mk (L_inv.continuous.comp ?_) _)
        have heq : (fun y : {x : HypSpace m // x ∈ xiKSet ξ} ↦ hypLift y.1.ofWithMetric) =
            fun y ↦ (hypTime y.1.ofWithMetric, y.1.ofWithMetric) :=
          funext fun _ ↦ Prod.ext (hypLift_fst _) (hypLift_snd _)
        rw [heq]
        exact (contDiff_hypTime.continuous.comp
          (WithMetric.continuous_ofWithMetric.comp continuous_subtype_val)).prodMk
          (WithMetric.continuous_ofWithMetric.comp continuous_subtype_val) }
  have hφ_dist : ∀ x y, hypDist (φ x).1 (φ y).1 = hypDist x y := fun x y ↦ by
    refine Real.cosh_injOn (hypDist_nonneg _ _) (hypDist_nonneg _ _) ?_
    rw [cosh_hypDist, cosh_hypDist, ← coe_hypSpaceToHyperboloid_apply,
      ← coe_hypSpaceToHyperboloid_apply]
    change -lorentzForm
      ((hypSpaceToHyperboloid m ((hypSpaceToHyperboloid m).symm _)).1)
      ((hypSpaceToHyperboloid m ((hypSpaceToHyperboloid m).symm _)).1) = _
    rw [(hypSpaceToHyperboloid m).apply_symm_apply, (hypSpaceToHyperboloid m).apply_symm_apply,
      hL_lor]
  refine ⟨U, φ, hφ_dist, fun v w ↦ ?_⟩
  have hPU : (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w))) =
      U (WithLp.toLp 2 (v, 0)) := by
    have hproj_eq : (xiKNormalBundleHomeomorph m k ξ).1.1.1 = (xiKSlice ξ).starProjection := by
      rw [coe_xiKNormalBundleHomeomorph, xiKNormalBundleEquiv_apply_fst]
    rw [hproj_eq]
    have hmem : U (WithLp.toLp 2 (v, 0)) ∈ xiKSlice ξ := by
      rw [hU_apply]; simp only [PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact (xiKSlice ξ).sum_mem fun i _ ↦ (xiKSlice ξ).smul_mem _ (bV i).2
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun z hz ↦ ?_
    have hsub : U (WithLp.toLp 2 (v, w)) - U (WithLp.toLp 2 (v, 0)) =
        ∑ j, w j • (bO j : EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [hU_apply, hU_apply]; simp
    rw [hsub]
    have horth : ∑ j, w j • (bO j : EuclideanSpace ℝ (Fin (m + 1))) ∈ (xiKSlice ξ)ᗮ :=
      (xiKSlice ξ)ᗮ.sum_mem fun j _ ↦ (xiKSlice ξ)ᗮ.smul_mem _ (bO j).2
    exact (Submodule.mem_orthogonal' (xiKSlice ξ) _).mp horth z hz
  have hnorm_diff : ‖U (WithLp.toLp 2 (v, w)) - U (WithLp.toLp 2 (v, 0))‖ = ‖w‖ := by
    have heq : U (WithLp.toLp 2 (v, w)) - U (WithLp.toLp 2 (v, 0)) = U (WithLp.toLp 2 (0, w)) := by
      rw [← map_sub]; congr 1; apply WithLp.ofLp_injective 2; ext1 <;> simp
    rw [heq, U.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : EuclideanSpace ℝ (Fin ((k - 1) + 1)))‖ ^ 2 + ‖w‖ ^ 2 = ‖w‖ ^ 2
    simp
  have htime_eq : hypTime (U (WithLp.toLp 2 (v, 0))) = hypTime v := by
    rw [hypTime_def, hypTime_def, U.norm_map]
    have hnv : ‖WithLp.toLp 2 (v, (0 : EuclideanSpace ℝ (Fin (m + 1 - k))))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖v‖ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1 - k)))‖ ^ 2 = ‖v‖ ^ 2
      simp
    rw [hnv]
  refine ⟨hPU, by rw [hPU, hnorm_diff], by rw [hPU, htime_eq], ?_⟩
  apply (hypSpaceToHyperboloid m).injective; apply Subtype.ext
  dsimp only [xiKAmbientLiftMap]
  rw [(hypSpaceToHyperboloid m).apply_symm_apply]
  change _ = (hypSpaceToHyperboloid m ((hypSpaceToHyperboloid m).symm _)).1
  rw [(hypSpaceToHyperboloid m).apply_symm_apply]
  dsimp only
  rw [hPU, htime_eq]
  change hypTime v • hypLift (originFoot ξ).ofWithMetric + ((0 : ℝ), U (WithLp.toLp 2 (v, 0))) =
    (hypLift (WithMetric.toWithMetric (hypMetric (k - 1)) v).ofWithMetric).1 •
      (p₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1))) +
      ((0 : ℝ), ∑ i, (hypLift (WithMetric.toWithMetric (hypMetric (k - 1)) v).ofWithMetric).2 i •
        (bV i : EuclideanSpace ℝ (Fin (m + 1))))
  rw [WithMetric.ofWithMetric_toWithMetric, hypLift_fst, hypLift_snd, hp₀_eq, hU_apply]
  simp

private lemma lintegral_xiKSubmanifoldMeasure_eq_gaussian {m k : ℕ} (hk1 : 1 ≤ k)
    (ξ : XiK m k) {H : HypSpace m → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, H x ∂xiKSubmanifoldMeasure hk1 ξ) *
        (∫⁻ w : EuclideanSpace ℝ (Fin (m + 1 - k)), ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) =
      ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
        ENNReal.ofReal
          (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
            (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) *
          H (xiKAmbientLiftMap ξ z) := by
  obtain ⟨U, φ, hφ_dist, hprops⟩ := xiKSubmanifoldMeasure_ambient_eq hk1 ξ
  have hmφ : Measurable (fun x : HypSpace (k - 1) ↦ (φ x).1) :=
    continuous_subtype_val.measurable.comp φ.continuous.measurable
  have hm_ht : Measurable (fun v : EuclideanSpace ℝ (Fin ((k - 1) + 1)) ↦
      ENNReal.ofReal (hypTime v)⁻¹) :=
    ENNReal.measurable_ofReal.comp (measurable_inv.comp contDiff_hypTime.continuous.measurable)
  have hm_fv : Measurable (fun v : EuclideanSpace ℝ (Fin ((k - 1) + 1)) ↦
      H (φ (WithMetric.toWithMetric (hypMetric (k - 1)) v)).1) :=
    hH.comp (hmφ.comp WithMetric.continuous_toWithMetric.measurable)
  rw [← xiKSubmanifoldMeasure_eq_map_of_isometry hk1 ξ φ hφ_dist,
    lintegral_map hH hmφ,
    ← lintegral_map (f := fun v ↦ H (φ (WithMetric.toWithMetric (hypMetric (k - 1)) v)).1)
      hm_fv WithMetric.continuous_ofWithMetric.measurable,
    map_ofWithMetric_riemannianVolume_hypSpace (k - 1),
    lintegral_withDensity_eq_lintegral_mul₀' hm_ht.aemeasurable hm_fv.aemeasurable]
  rw [← U.measurePreserving.lintegral_comp_emb U.toHomeomorph.measurableEmbedding,
    ← (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin ((k - 1) + 1)))
      (EuclideanSpace ℝ (Fin (m + 1 - k)))).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hcongr : ∀ p : EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1 - k)),
      ENNReal.ofReal
          (Real.exp (-‖U (WithLp.toLp 2 p) -
            (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))‖ ^ 2) *
            (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))))⁻¹) *
          H (xiKAmbientLiftMap ξ (U (WithLp.toLp 2 p))) =
        (ENNReal.ofReal (hypTime p.1)⁻¹ *
          H (φ (WithMetric.toWithMetric (hypMetric (k - 1)) p.1)).1) *
          ENNReal.ofReal (Real.exp (-‖p.2‖ ^ 2)) := fun ⟨v, w⟩ ↦ by
    obtain ⟨_, hnd, hht, hlift⟩ := hprops v w
    rw [hnd, hht, hlift, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  change _ = ∫⁻ p : EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1 - k)),
    ENNReal.ofReal
      (Real.exp (-‖U (WithLp.toLp 2 p) -
        (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))‖ ^ 2) *
        (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))))⁻¹) *
      H (xiKAmbientLiftMap ξ (U (WithLp.toLp 2 p)))
  simp_rw [hcongr]
  rw [show (volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
      EuclideanSpace ℝ (Fin (m + 1 - k)))) = volume.prod volume from Measure.volume_eq_prod _ _]
  exact (lintegral_prod_mul
    (f := fun v ↦ ENNReal.ofReal (hypTime v)⁻¹ *
      H (φ (WithMetric.toWithMetric (hypMetric (k - 1)) v)).1)
    (g := fun w ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2)))
    (hm_ht.mul hm_fv).aemeasurable
    ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal
      |>.aemeasurable)).symm

private lemma integral_xiKSubmanifoldMeasure_eq_gaussian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k : ℕ} (hk1 : 1 ≤ k)
    (ξ : XiK m k) {h : HypSpace m → E} (hh : StronglyMeasurable h) :
    ∫ x, h x ∂xiKSubmanifoldMeasure hk1 ξ =
      (∫⁻ w : EuclideanSpace ℝ (Fin (m + 1 - k)), ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))).toReal⁻¹ •
        ∫ z : EuclideanSpace ℝ (Fin (m + 1)),
          (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
            (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) •
          h (xiKAmbientLiftMap ξ z) := by
  by_cases hE : CompleteSpace E
  swap
  · rw [integral_of_not_completeSpace hE, integral_of_not_completeSpace hE, smul_zero]
  set c_enn := ∫⁻ w : EuclideanSpace ℝ (Fin (m + 1 - k)), ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))
  obtain ⟨hc_pos, hc_top⟩ := euclideanGaussian_pos_and_lt_top (m + 1 - k)
  have hc_real_pos : 0 < c_enn.toReal := ENNReal.toReal_pos hc_pos.ne' hc_top.ne
  have hm_enorm : Measurable (fun x ↦ ‖h x‖ₑ) := hh.eNorm
  have hfin_iff : Integrable h (xiKSubmanifoldMeasure hk1 ξ) ↔
      Integrable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) •
          h (xiKAmbientLiftMap ξ z)) volume := by
    have hsm_lhs : AEStronglyMeasurable h (xiKSubmanifoldMeasure hk1 ξ) := hh.aestronglyMeasurable
    have hcont_w : Continuous (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) :=
      (Real.continuous_exp.comp
        ((continuous_id.sub (xiKNormalBundleHomeomorph m k ξ).1.1.1.continuous).norm.pow 2).neg).mul
        ((contDiff_hypTime.continuous.comp
          (xiKNormalBundleHomeomorph m k ξ).1.1.1.continuous).inv₀ fun z ↦ (hypTime_pos _).ne')
    have hsm_rhs : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) •
          h (xiKAmbientLiftMap ξ z)) volume :=
      hcont_w.aestronglyMeasurable.smul
        (hh.comp_measurable ((continuous_xiKAmbientLiftMap m k).comp
          (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
    rw [Integrable, Integrable, and_iff_right hsm_lhs, and_iff_right hsm_rhs,
      HasFiniteIntegral, HasFiniteIntegral]
    have hlin := lintegral_xiKSubmanifoldMeasure_eq_gaussian hk1 ξ hm_enorm
    have hrhs_eq : (∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
        ‖(Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) •
          h (xiKAmbientLiftMap ξ z)‖ₑ) =
        ∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
          ENNReal.ofReal
            (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
              (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) *
            ‖h (xiKAmbientLiftMap ξ z)‖ₑ :=
      lintegral_congr fun z ↦ by
        rw [eNorm_smul, Real.eNorm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (inv_nonneg.mpr (hypTime_pos _).le))]
    rw [hrhs_eq, ← hlin]
    refine ⟨fun hlt ↦ ENNReal.mul_lt_top hlt hc_top, fun hlt ↦ ?_⟩
    have heq_cancel : ∫⁻ x, ‖h x‖ₑ ∂xiKSubmanifoldMeasure hk1 ξ =
        ((∫⁻ x, ‖h x‖ₑ ∂xiKSubmanifoldMeasure hk1 ξ) * c_enn) * c_enn⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel hc_pos.ne' hc_top.ne, mul_one]
    rw [heq_cancel]
    exact ENNReal.mul_lt_top hlt (ENNReal.inv_lt_top.mpr hc_pos)
  by_cases hint : Integrable h (xiKSubmanifoldMeasure hk1 ξ)
  · have hint_rhs := hfin_iff.mp hint
    obtain ⟨U, φ, hφ_dist, hprops⟩ := xiKSubmanifoldMeasure_ambient_eq hk1 ξ
    rw [← xiKSubmanifoldMeasure_eq_map_of_isometry hk1 ξ φ hφ_dist] at hint ⊢
    have hmφ : Measurable (fun x : HypSpace (k - 1) ↦ (φ x).1) :=
      continuous_subtype_val.measurable.comp φ.continuous.measurable
    have hm_ht : Measurable (fun v : EuclideanSpace ℝ (Fin ((k - 1) + 1)) ↦
        ENNReal.ofReal (hypTime v)⁻¹) :=
      ENNReal.measurable_ofReal.comp (measurable_inv.comp contDiff_hypTime.continuous.measurable)
    rw [integral_map hmφ.aemeasurable hint.aestronglyMeasurable]
    have hemb_wm : MeasurableEmbedding
        (WithMetric.ofWithMetric : HypSpace (k - 1) →
          EuclideanSpace ℝ (Fin ((k - 1) + 1))) :=
      (WithMetric.continuous_ofWithMetric).measurable |> fun hm1 ↦
        { injective := WithMetric.ofWithMetric_injective
          measurable := hm1
          measurableSet_image' := fun s hs ↦ by
            have heq : WithMetric.ofWithMetric '' s =
                WithMetric.toWithMetric (hypMetric (k - 1)) ⁻¹' s := by
              ext v; simp only [Set.mem_image, Set.mem_preimage]
              exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
                fun hv ↦ ⟨_, hv, WithMetric.ofWithMetric_toWithMetric (hypMetric (k - 1)) v⟩⟩
            rw [heq]
            exact hs.preimage WithMetric.continuous_toWithMetric.measurable }
    have hcomp_eq : (∫ x : HypSpace (k - 1), h (φ x).1
          ∂riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1))) =
        ∫ v : EuclideanSpace ℝ (Fin ((k - 1) + 1)),
          h (φ (WithMetric.toWithMetric (hypMetric (k - 1)) v)).1
          ∂Measure.map WithMetric.ofWithMetric
            (riemannianVolume (𝓡 ((k - 1) + 1)) (HypSpace (k - 1))) := by
      rw [hemb_wm.integral_map]
    rw [hcomp_eq, map_ofWithMetric_riemannianVolume_hypSpace (k - 1),
      integral_withDensity_eq_integral_toReal_smul hm_ht
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have htoR : ∀ v : EuclideanSpace ℝ (Fin ((k - 1) + 1)),
        (ENNReal.ofReal (hypTime v)⁻¹).toReal = (hypTime v)⁻¹ := fun v ↦
      ENNReal.toReal_ofReal (inv_nonneg.mpr (hypTime_pos v).le)
    simp_rw [htoR]
    rw [← U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding,
      ← (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin ((k - 1) + 1)))
        (EuclideanSpace ℝ (Fin (m + 1 - k)))).integral_comp
        (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
          EuclideanSpace ℝ (Fin (m + 1 - k)) ↦
        (Real.exp (-‖U (WithLp.toLp 2 p) -
          (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))))⁻¹) •
          h (xiKAmbientLiftMap ξ (U (WithLp.toLp 2 p)))) volume := by
      have h1 := (U.measurePreserving.integrable_comp_emb U.toHomeomorph.measurableEmbedding).mpr
        hint_rhs
      exact ((WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin ((k - 1) + 1)))
        (EuclideanSpace ℝ (Fin (m + 1 - k)))).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).measurableEmbedding).mpr h1
    change _ = c_enn.toReal⁻¹ • ∫ p : EuclideanSpace ℝ (Fin ((k - 1) + 1)) ×
        EuclideanSpace ℝ (Fin (m + 1 - k)),
      (Real.exp (-‖U (WithLp.toLp 2 p) -
        (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))‖ ^ 2) *
        (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 p))))⁻¹) •
        h (xiKAmbientLiftMap ξ (U (WithLp.toLp 2 p)))
    rw [Measure.volume_eq_prod] at hint_prod ⊢
    rw [integral_prod _ hint_prod]
    have hinner : ∀ v : EuclideanSpace ℝ (Fin ((k - 1) + 1)),
        (∫ w : EuclideanSpace ℝ (Fin (m + 1 - k)),
          (Real.exp (-‖U (WithLp.toLp 2 (v, w)) -
            (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w)))‖ ^ 2) *
            (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w)))))⁻¹) •
            h (xiKAmbientLiftMap ξ (U (WithLp.toLp 2 (v, w))))) =
        c_enn.toReal • ((hypTime v)⁻¹ •
          h (φ (WithMetric.toWithMetric (hypMetric (k - 1)) v)).1) := fun v ↦ by
      have hcongr_w : ∀ w : EuclideanSpace ℝ (Fin (m + 1 - k)),
          (Real.exp (-‖U (WithLp.toLp 2 (v, w)) -
            (xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w)))‖ ^ 2) *
            (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 (U (WithLp.toLp 2 (v, w)))))⁻¹) •
            h (xiKAmbientLiftMap ξ (U (WithLp.toLp 2 (v, w)))) =
          Real.exp (-‖w‖ ^ 2) • ((hypTime v)⁻¹ •
            h (φ (WithMetric.toWithMetric (hypMetric (k - 1)) v)).1) := fun w ↦ by
        obtain ⟨_, hnd, hht, hlift⟩ := hprops v w
        rw [hnd, hht, hlift, smul_smul]
      simp_rw [hcongr_w]
      rw [integral_smul_const]
      congr 1
      have hc_g : Continuous (fun w : EuclideanSpace ℝ (Fin (m + 1 - k)) ↦ Real.exp (-‖w‖ ^ 2)) :=
        by fun_prop
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w ↦ (Real.exp_pos _).le)
        hc_g.aestronglyMeasurable]
    simp_rw [hinner]
    rw [integral_smul, smul_smul, inv_mul_cancel₀ hc_real_pos.ne', one_smul]
  · have hnot_rhs : ¬ Integrable (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) •
          h (xiKAmbientLiftMap ξ z)) volume := fun hr ↦ hint (hfin_iff.mpr hr)
    rw [integral_undef hint, integral_undef hnot_rhs, smul_zero]

/-- Borel measurability of `ξ ↦ eWeightedKPlaneTransform hk1 α F ξ` for measurable `F`. -/
@[fun_prop]
theorem measurable_eWeightedKPlaneTransform {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ)
    {F : HypSpace m → ℝ≥0∞} (hF : Measurable F) :
    Measurable (eWeightedKPlaneTransform hk1 α F) := by
  let c_enn := ∫⁻ w : EuclideanSpace ℝ (Fin (m + 1 - k)), ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))
  obtain ⟨hc_pos, hc_top⟩ := euclideanGaussian_pos_and_lt_top (m + 1 - k)
  have hP : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      (xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2) :=
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
      ((xiKNormalBundleHomeomorph m k).continuous.comp continuous_fst)))).clm_apply continuous_snd
  have hw_cont : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      Real.exp (-‖q.2 - (xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2‖ ^ 2) *
        (hypTime ((xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2))⁻¹) :=
    (Real.continuous_exp.comp ((continuous_snd.sub hP).norm.pow 2).neg).mul
      ((contDiff_hypTime.continuous.comp hP).inv₀ fun _ ↦ (hypTime_pos _).ne')
  have hdist_cont : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hypDist (xiKAmbientLiftMap q.1 q.2) (originFoot q.1)) := by
    have hc1 := continuous_xiKAmbientLiftMap m k
    have hc2 := (continuous_originFoot m k).comp
      (continuous_fst (Y := EuclideanSpace ℝ (Fin (m + 1))))
    have harg : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
        hypTime (xiKAmbientLiftMap q.1 q.2).ofWithMetric *
          hypTime (originFoot q.1).ofWithMetric -
          ⟪(xiKAmbientLiftMap q.1 q.2).ofWithMetric, (originFoot q.1).ofWithMetric⟫_ℝ) :=
      ((contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc1)).mul
        (contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc2))).sub
        ((WithMetric.continuous_ofWithMetric.comp hc1).inner
          (WithMetric.continuous_ofWithMetric.comp hc2))
    refine (Real.continuousOn_arcosh.comp_continuous harg fun q ↦ ?_).congr fun q ↦ ?_
    · simpa [lorentzForm_apply] using one_le_neg_lorentzForm_hypLift
        (xiKAmbientLiftMap q.1 q.2).ofWithMetric (originFoot q.1).ofWithMetric
    · dsimp only [Function.comp_apply]
      rw [← cosh_hypDist_eq, Real.arcosh_cosh (hypDist_nonneg _ _)]
  have hjoint : Measurable (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      ENNReal.ofReal
        (Real.exp (-‖q.2 - (xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2))⁻¹) *
        (F (xiKAmbientLiftMap q.1 q.2) *
          ENNReal.ofReal
            (Real.sinh (hypDist (xiKAmbientLiftMap q.1 q.2) (originFoot q.1)) ^
              (α - (k : ℝ))))) :=
    hw_cont.measurable.ennreal_ofReal.mul
      ((hF.comp (continuous_xiKAmbientLiftMap m k).measurable).mul
        ((Real.continuous_sinh.comp hdist_cont).measurable.pow_const _).ennreal_ofReal)
  have heq : eWeightedKPlaneTransform hk1 α F = fun ξ ↦
      (∫⁻ z : EuclideanSpace ℝ (Fin (m + 1)),
        ENNReal.ofReal
          (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
            (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) *
          (F (xiKAmbientLiftMap ξ z) *
            ENNReal.ofReal
              (Real.sinh (hypDist (xiKAmbientLiftMap ξ z) (originFoot ξ)) ^
                (α - (k : ℝ))))) * c_enn⁻¹ := by
    funext ξ
    have h := lintegral_xiKSubmanifoldMeasure_eq_gaussian hk1 ξ
      (H := fun x ↦ F x * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ))))
      (hF.mul (measurable_sinh_hypDist_rpow (originFoot ξ) (α - (k : ℝ))).ennreal_ofReal)
    rw [← h, ← eWeightedKPlaneTransform_def, mul_assoc,
      ENNReal.mul_inv_cancel hc_pos.ne' hc_top.ne, mul_one]
  rw [heq]
  exact hjoint.lintegral_prod_right'.mul_const _

/-- Strong measurability of `ξ ↦ weightedKPlaneTransform hk1 α f ξ` for strongly measurable `f`. -/
theorem StronglyMeasurable.weightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f : HypSpace m → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (Papers.arxiv_2610_39502.weightedKPlaneTransform hk1 α f) := by
  let c_inv :=
    (∫⁻ w : EuclideanSpace ℝ (Fin (m + 1 - k)), ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))).toReal⁻¹
  have hP : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      (xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2) :=
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
      ((xiKNormalBundleHomeomorph m k).continuous.comp continuous_fst)))).clm_apply continuous_snd
  have hw_cont : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      Real.exp (-‖q.2 - (xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2‖ ^ 2) *
        (hypTime ((xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2))⁻¹) :=
    (Real.continuous_exp.comp ((continuous_snd.sub hP).norm.pow 2).neg).mul
      ((contDiff_hypTime.continuous.comp hP).inv₀ fun _ ↦ (hypTime_pos _).ne')
  have hdist_cont : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      hypDist (xiKAmbientLiftMap q.1 q.2) (originFoot q.1)) := by
    have hc1 := continuous_xiKAmbientLiftMap m k
    have hc2 := (continuous_originFoot m k).comp
      (continuous_fst (Y := EuclideanSpace ℝ (Fin (m + 1))))
    have harg : Continuous (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
        hypTime (xiKAmbientLiftMap q.1 q.2).ofWithMetric *
          hypTime (originFoot q.1).ofWithMetric -
          ⟪(xiKAmbientLiftMap q.1 q.2).ofWithMetric, (originFoot q.1).ofWithMetric⟫_ℝ) :=
      ((contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc1)).mul
        (contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc2))).sub
        ((WithMetric.continuous_ofWithMetric.comp hc1).inner
          (WithMetric.continuous_ofWithMetric.comp hc2))
    refine (Real.continuousOn_arcosh.comp_continuous harg fun q ↦ ?_).congr fun q ↦ ?_
    · simpa [lorentzForm_apply] using one_le_neg_lorentzForm_hypLift
        (xiKAmbientLiftMap q.1 q.2).ofWithMetric (originFoot q.1).ofWithMetric
    · dsimp only [Function.comp_apply]
      rw [← cosh_hypDist_eq, Real.arcosh_cosh (hypDist_nonneg _ _)]
  have hjoint : StronglyMeasurable (fun q : XiK m k × EuclideanSpace ℝ (Fin (m + 1)) ↦
      (Real.exp (-‖q.2 - (xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2‖ ^ 2) *
        (hypTime ((xiKNormalBundleHomeomorph m k q.1).1.1.1 q.2))⁻¹) •
        (Real.sinh (hypDist (xiKAmbientLiftMap q.1 q.2) (originFoot q.1)) ^ (α - (k : ℝ)) •
          f (xiKAmbientLiftMap q.1 q.2))) :=
    hw_cont.stronglyMeasurable.smul
      ((((Real.continuous_sinh.comp hdist_cont).measurable.pow_const _).stronglyMeasurable).smul
        (hf.comp_measurable (continuous_xiKAmbientLiftMap m k).measurable))
  have heq : Papers.arxiv_2610_39502.weightedKPlaneTransform hk1 α f = fun ξ ↦
      c_inv • ∫ z : EuclideanSpace ℝ (Fin (m + 1)),
        (Real.exp (-‖z - (xiKNormalBundleHomeomorph m k ξ).1.1.1 z‖ ^ 2) *
          (hypTime ((xiKNormalBundleHomeomorph m k ξ).1.1.1 z))⁻¹) •
          (Real.sinh (hypDist (xiKAmbientLiftMap ξ z) (originFoot ξ)) ^ (α - (k : ℝ)) •
            f (xiKAmbientLiftMap ξ z)) := by
    funext ξ
    rw [weightedKPlaneTransform_def]
    exact integral_xiKSubmanifoldMeasure_eq_gaussian hk1 ξ
      (((measurable_sinh_hypDist_rpow (originFoot ξ) (α - (k : ℝ))).stronglyMeasurable).smul hf)
  rw [heq]
  exact hjoint.integral_prod_right'.const_smul c_inv

/-- Borel measurability of `ξ ↦ weightedKPlaneTransform hk1 α f ξ` for measurable `f` into a
second-countable Borel Banach space (such as `ℝ` or `ℂ`). -/
@[fun_prop]
theorem measurable_weightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {m k : ℕ} (hk1 : 1 ≤ k) (α : ℝ) {f : HypSpace m → E} (hf : Measurable f) :
    Measurable (weightedKPlaneTransform hk1 α f) :=
  (StronglyMeasurable.weightedKPlaneTransform hk1 α hf.stronglyMeasurable).measurable

/-! ### 2. Dual Weighted `k`-Plane Transform `R_α^*` (Definition 3.4) -/

/-- Canonical `O(m + 1)`-induced probability measure on the pencil `{ξ ∈ Ξ_k(ℍ^{m+1}) | x ∈ ξ}`
of `k`-dimensional totally geodesic submanifolds passing through `x ∈ ℍ^{m+1}`. -/
def xiKThroughMeasure (m k : ℕ) (hk : k ≤ m) (x : HypSpace m) : Measure (XiK m k) :=
  (MeasureTheory.orthogonalHaarProbMeasure (m + 1)).map
    (fun Q ↦ lorentzActXiK (LorentzGroup.boostTo x.ofWithMetric)
      (orthActXiK Q (stdXiK m k hk)))

theorem xiKThroughMeasure_def (m k : ℕ) (hk : k ≤ m) (x : HypSpace m) :
    xiKThroughMeasure m k hk x =
      (MeasureTheory.orthogonalHaarProbMeasure (m + 1)).map
        (fun Q ↦ lorentzActXiK (LorentzGroup.boostTo x.ofWithMetric)
          (orthActXiK Q (stdXiK m k hk))) := by rfl

private lemma measurable_lorentz_orthAct_stdXiK {m k : ℕ} (hk : k ≤ m) (g : LorentzGroup m) :
    Measurable (fun Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) :=
  ((continuous_lorentzActXiK g).comp
    ((continuous_orthActXiK m k).comp (continuous_id.prodMk continuous_const))).measurable

/-- `xiKThroughMeasure m k hk x` is a probability measure on `Ξ_k(ℍ^{m+1})`. -/
instance instIsProbabilityMeasureXiKThroughMeasure (m k : ℕ) (hk : k ≤ m) (x : HypSpace m) :
    IsProbabilityMeasure (xiKThroughMeasure m k hk x) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_lorentz_orthAct_stdXiK hk _).aemeasurable).mpr inferInstance

/-- Support property: for every `g : LorentzGroup m` with `g • hypOrigin m = x` and every
`Q ∈ O(m + 1)`, `x` lies on `lorentzActXiK g (orthActXiK Q (stdXiK m k hk))`. -/
theorem mem_xiKSet_lorentzActXiK_orthActXiK_stdXiK {m k : ℕ} (hk : k ≤ m)
    {g : LorentzGroup m} {x : HypSpace m} (hg : g • hypOrigin m = x)
    (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    x ∈ xiKSet (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) := by
  rw [mem_xiKSet_lorentzActXiK, ← hg, inv_smul_smul, orthActXiK_def, mem_xiKSet_lorentzActXiK]
  have h0 : (LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv Q))⁻¹ •
      hypOrigin m = hypOrigin m := by
    apply WithMetric.ofWithMetric_injective
    rw [ofOrthogonal_inv, LorentzGroup.ofOrthogonal_smul, ofWithMetric_hypOrigin, map_zero]
  rw [h0]
  exact hypOrigin_mem_stdXiK m k hk

/-- Specialization of the support property to `g = LorentzGroup.boostTo x.ofWithMetric`. -/
theorem mem_xiKSet_lorentzActXiK_boostTo_orthActXiK_stdXiK {m k : ℕ} (hk : k ≤ m)
    (x : HypSpace m) (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    x ∈ xiKSet (lorentzActXiK (LorentzGroup.boostTo x.ofWithMetric)
      (orthActXiK Q (stdXiK m k hk))) :=
  mem_xiKSet_lorentzActXiK_orthActXiK_stdXiK hk
    (by rw [LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric]) Q

/-- Almost every `ξ` under `xiKThroughMeasure m k hk x` passes through `x`. -/
theorem ae_mem_xiKSet_xiKThroughMeasure {m k : ℕ} (hk : k ≤ m) (x : HypSpace m) :
    ∀ᵐ ξ ∂xiKThroughMeasure m k hk x, x ∈ xiKSet ξ := by
  have hmeas_set : MeasurableSet {ξ : XiK m k | x ∈ xiKSet ξ} := by
    have heq : {ξ : XiK m k | x ∈ xiKSet ξ} =
        {ξ : XiK m k | footOfPerp ξ x = x} := by
      ext ξ; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ footOfPerp_mem_xiKSet ξ x⟩
      exact ((existsUnique_dist_eq_infDist_xiK ξ x).unique
        ⟨footOfPerp_mem_xiKSet ξ x, fun y hy ↦ by
          have h1 := cosh_hypDist_eq_cosh_footOfPerp_mul ξ x hy
          exact (Real.cosh_strictMonoOn.le_iff_le (hypDist_nonneg _ _) (hypDist_nonneg _ _)).mp
            (h1 ▸ le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _))⟩
        ⟨hx, fun y _ ↦ by rw [hypDist_self]; exact hypDist_nonneg x y⟩)
    rw [heq]
    have hcont_fp : Continuous (fun ξ : XiK m k ↦ footOfPerp ξ x) := by
      let B := LorentzGroup.boostTo x.ofWithMetric
      have hfp : (fun ξ : XiK m k ↦ footOfPerp ξ x) =
          fun ξ ↦ B • originFoot (lorentzActXiK B⁻¹ ξ) := by
        funext ξ
        have hp : B • hypOrigin m = x := by
          rw [LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric]
        rw [originFoot_lorentzActXiK, inv_inv, hp, smul_inv_smul]
      rw [hfp]
      have hB : Continuous (fun y : HypSpace m ↦ B • y) := by
        have heqB : (fun y : HypSpace m ↦ B • y) = ⇑B.toIsom :=
          funext fun y ↦ (LorentzGroup.toIsom_apply B y).symm
        rw [heqB]; exact B.toIsom.continuous
      exact hB.comp ((continuous_originFoot m k).comp (continuous_lorentzActXiK B⁻¹))
    exact isClosed_eq hcont_fp continuous_const |>.measurableSet
  rw [xiKThroughMeasure_def, ae_map_iff (measurable_lorentz_orthAct_stdXiK hk _).aemeasurable
    hmeas_set]
  exact ae_of_all _ (mem_xiKSet_lorentzActXiK_boostTo_orthActXiK_stdXiK hk x)

/-- **Coset representative independence of `xiKThroughMeasure`**: for ANY `g : LorentzGroup m`
such that `g • hypOrigin m = x`, pushing forward `orthogonalHaarProbMeasure (m + 1)` along
`Q ↦ lorentzActXiK g (orthActXiK Q (stdXiK m k hk))` recovers `xiKThroughMeasure m k hk x`. -/
theorem xiKThroughMeasure_eq_map_of_smul_hypOrigin {m k : ℕ} (hk : k ≤ m)
    {g : LorentzGroup m} {x : HypSpace m} (hg : g • hypOrigin m = x) :
    (MeasureTheory.orthogonalHaarProbMeasure (m + 1)).map
        (fun Q ↦ lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) =
      xiKThroughMeasure m k hk x := by
  let B := LorentzGroup.boostTo x.ofWithMetric
  have hB : B • hypOrigin m = x := by
    rw [LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric]
  have hfix : (B⁻¹ * g) • hypOrigin m = hypOrigin m := by
    rw [mul_smul, hg, ← hB, inv_smul_smul]
  obtain ⟨U, hU⟩ := LorentzGroup.exists_ofOrthogonal_of_smul_hypOrigin hfix
  obtain ⟨R, hR⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective (m + 1) U
  have hg_eq : g = B * LorentzGroup.ofOrthogonal (MeasureTheory.orthToLinearIsometryEquiv R) := by
    rw [hR, ← hU, ← mul_assoc, mul_inv_cancel, one_mul]
  have hcomp : (fun Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) =
      (fun Q ↦ lorentzActXiK B (orthActXiK Q (stdXiK m k hk))) ∘ (R * ·) := by
    funext Q
    simp only [Function.comp_apply, hg_eq, orthActXiK_def, ← lorentzActXiK_mul]
    congr 1
    rw [mul_assoc, map_mul, ofOrthogonal_mul]
  rw [hcomp, ← Measure.map_map (measurable_lorentz_orthAct_stdXiK hk B) (measurable_const_mul R),
    map_mul_left_eq_self, xiKThroughMeasure_def]

/-- Extended nonnegative **dual weighted `k`-plane transform** `R_α^* Φ(x) ∈ ℝ≥0∞`. -/
def eDualWeightedKPlaneTransform {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    (Φ : XiK m k → ℝ≥0∞) (x : HypSpace m) : ℝ≥0∞ :=
  ∫⁻ ξ, Φ ξ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
    ∂xiKThroughMeasure m k hk x

theorem eDualWeightedKPlaneTransform_def {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    (Φ : XiK m k → ℝ≥0∞) (x : HypSpace m) :
    eDualWeightedKPlaneTransform hk α Φ x =
      ∫⁻ ξ, Φ ξ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))
        ∂xiKThroughMeasure m k hk x := by rfl

/-- Bochner **dual weighted `k`-plane transform** `R_α^* φ(x)` for Banach-space-valued
(including `ℝ`- and `ℂ`-valued) functions `φ : XiK m k → E`. -/
def dualWeightedKPlaneTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk : k ≤ m) (α : ℝ) (φ : XiK m k → E) (x : HypSpace m) : E :=
  ∫ ξ, Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ
    ∂xiKThroughMeasure m k hk x

theorem dualWeightedKPlaneTransform_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk : k ≤ m) (α : ℝ) (φ : XiK m k → E) (x : HypSpace m) :
    dualWeightedKPlaneTransform hk α φ x =
      ∫ ξ, Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ
        ∂xiKThroughMeasure m k hk x := by rfl

/-- Group-integral representation of `eDualWeightedKPlaneTransform` for any `g : LorentzGroup m`
satisfying `g • hypOrigin m = x`. -/
theorem eDualWeightedKPlaneTransform_eq_lintegral_orth {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    {Φ : XiK m k → ℝ≥0∞} (hΦ : Measurable Φ) {g : LorentzGroup m} {x : HypSpace m}
    (hg : g • hypOrigin m = x) :
    eDualWeightedKPlaneTransform hk α Φ x =
      ∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        Φ (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))) *
          ENNReal.ofReal
            (Real.sinh (hypDist (g • hypOrigin m)
              (originFoot (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))))) ^ (α - (k : ℝ)))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
  have hw : Measurable (fun ξ : XiK m k ↦
      Φ ξ * ENNReal.ofReal (Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)))) :=
    hΦ.mul (((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
      (continuous_originFoot m k))).measurable.pow_const _).ennreal_ofReal)
  rw [eDualWeightedKPlaneTransform_def, ← xiKThroughMeasure_eq_map_of_smul_hypOrigin hk hg,
    lintegral_map hw (measurable_lorentz_orthAct_stdXiK hk g)]
  simp_rw [hg]

/-- Group-integral representation of `dualWeightedKPlaneTransform` for any `g : LorentzGroup m`
satisfying `g • hypOrigin m = x`. -/
theorem dualWeightedKPlaneTransform_eq_integral_orth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk : k ≤ m) (α : ℝ) {φ : XiK m k → E} {x : HypSpace m}
    (hφ : AEStronglyMeasurable φ (xiKThroughMeasure m k hk x))
    {g : LorentzGroup m} (hg : g • hypOrigin m = x) :
    dualWeightedKPlaneTransform hk α φ x =
      ∫ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        Real.sinh (hypDist (g • hypOrigin m)
          (originFoot (lorentzActXiK g (orthActXiK Q (stdXiK m k hk))))) ^ (α - (k : ℝ)) •
          φ (lorentzActXiK g (orthActXiK Q (stdXiK m k hk)))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
  have hw : AEStronglyMeasurable (fun ξ : XiK m k ↦
      Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) • φ ξ)
      (xiKThroughMeasure m k hk x) :=
    (((Real.continuous_sinh.comp ((continuous_hypDist_right x).comp
      (continuous_originFoot m k))).measurable.pow_const _).aestronglyMeasurable).smul hφ
  rw [← xiKThroughMeasure_eq_map_of_smul_hypOrigin hk hg] at hw
  rw [dualWeightedKPlaneTransform_def, ← xiKThroughMeasure_eq_map_of_smul_hypOrigin hk hg,
    integral_map (measurable_lorentz_orthAct_stdXiK hk g).aemeasurable hw]
  simp_rw [hg]

/-- Pointwise `enorm` domination `‖R_α^* φ(x)‖ₑ ≤ R_α^* (‖φ ·‖ₑ)(x)`. -/
theorem enorm_dualWeightedKPlaneTransform_le_eDualWeightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk : k ≤ m) (α : ℝ) (φ : XiK m k → E) (x : HypSpace m) :
    ‖dualWeightedKPlaneTransform hk α φ x‖ₑ ≤
      eDualWeightedKPlaneTransform hk α (fun ξ ↦ ‖φ ξ‖ₑ) x := by
  rw [dualWeightedKPlaneTransform_def, eDualWeightedKPlaneTransform_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun ξ ↦ ?_)
  have hnn : 0 ≤ Real.sinh (hypDist x (originFoot ξ)) ^ (α - (k : ℝ)) :=
    Real.rpow_nonneg (Real.sinh_nonneg_iff.mpr (hypDist_nonneg _ _)) _
  rw [eNorm_smul, Real.eNorm_of_nonneg hnn, mul_comm]

/-- Borel measurability of `x ↦ eDualWeightedKPlaneTransform hk α Φ x` for measurable `Φ`. -/
@[fun_prop]
theorem measurable_eDualWeightedKPlaneTransform {m k : ℕ} (hk : k ≤ m) (α : ℝ)
    {Φ : XiK m k → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (eDualWeightedKPlaneTransform hk α Φ) := by
  have hdist_cont : Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      hypDist p.1 (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
        (orthActXiK p.2 (stdXiK m k hk))))) := by
    have hc1 : Continuous (Prod.fst :
        HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ → HypSpace m) := continuous_fst
    have hc2 := (continuous_originFoot m k).comp (continuous_throughParam m k hk)
    have harg : Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
        hypTime p.1.ofWithMetric *
          hypTime (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
            (orthActXiK p.2 (stdXiK m k hk)))).ofWithMetric -
          ⟪p.1.ofWithMetric,
            (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
              (orthActXiK p.2 (stdXiK m k hk)))).ofWithMetric⟫_ℝ) :=
      ((contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc1)).mul
        (contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc2))).sub
        ((WithMetric.continuous_ofWithMetric.comp hc1).inner
          (WithMetric.continuous_ofWithMetric.comp hc2))
    refine (Real.continuousOn_arcosh.comp_continuous harg fun p ↦ ?_).congr fun p ↦ ?_
    · simpa [lorentzForm_apply] using one_le_neg_lorentzForm_hypLift
        p.1.ofWithMetric _
    · dsimp only [Function.comp_apply]
      rw [← cosh_hypDist_eq, Real.arcosh_cosh (hypDist_nonneg _ _)]
  have hjoint : Measurable (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      Φ (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
        (orthActXiK p.2 (stdXiK m k hk))) *
        ENNReal.ofReal
          (Real.sinh (hypDist p.1 (originFoot (lorentzActXiK
            (LorentzGroup.boostTo p.1.ofWithMetric) (orthActXiK p.2 (stdXiK m k hk))))) ^
            (α - (k : ℝ)))) :=
    (hΦ.comp (continuous_throughParam m k hk).measurable).mul
      (((Real.continuous_sinh.comp hdist_cont).measurable.pow_const _).ennreal_ofReal)
  have heq : eDualWeightedKPlaneTransform hk α Φ = fun x ↦
      ∫⁻ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        Φ (lorentzActXiK (LorentzGroup.boostTo x.ofWithMetric)
          (orthActXiK Q (stdXiK m k hk))) *
          ENNReal.ofReal
            (Real.sinh (hypDist x (originFoot (lorentzActXiK
              (LorentzGroup.boostTo x.ofWithMetric) (orthActXiK Q (stdXiK m k hk))))) ^
              (α - (k : ℝ)))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
    funext x
    have hBx : LorentzGroup.boostTo x.ofWithMetric • hypOrigin m = x := by
      rw [LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric]
    simpa only [hBx] using eDualWeightedKPlaneTransform_eq_lintegral_orth hk α hΦ hBx
  rw [heq]
  exact hjoint.lintegral_prod_right'

/-- Strong measurability of `x ↦ dualWeightedKPlaneTransform hk α φ x` for strongly measurable `φ`.
-/
theorem StronglyMeasurable.dualWeightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk : k ≤ m) (α : ℝ) {φ : XiK m k → E} (hφ : StronglyMeasurable φ) :
    StronglyMeasurable (Papers.arxiv_2610_39502.dualWeightedKPlaneTransform hk α φ) := by
  have hdist_cont : Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      hypDist p.1 (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
        (orthActXiK p.2 (stdXiK m k hk))))) := by
    have hc1 : Continuous (Prod.fst :
        HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ → HypSpace m) := continuous_fst
    have hc2 := (continuous_originFoot m k).comp (continuous_throughParam m k hk)
    have harg : Continuous (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
        hypTime p.1.ofWithMetric *
          hypTime (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
            (orthActXiK p.2 (stdXiK m k hk)))).ofWithMetric -
          ⟪p.1.ofWithMetric,
            (originFoot (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
              (orthActXiK p.2 (stdXiK m k hk)))).ofWithMetric⟫_ℝ) :=
      ((contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc1)).mul
        (contDiff_hypTime.continuous.comp (WithMetric.continuous_ofWithMetric.comp hc2))).sub
        ((WithMetric.continuous_ofWithMetric.comp hc1).inner
          (WithMetric.continuous_ofWithMetric.comp hc2))
    refine (Real.continuousOn_arcosh.comp_continuous harg fun p ↦ ?_).congr fun p ↦ ?_
    · simpa [lorentzForm_apply] using one_le_neg_lorentzForm_hypLift
        p.1.ofWithMetric _
    · dsimp only [Function.comp_apply]
      rw [← cosh_hypDist_eq, Real.arcosh_cosh (hypDist_nonneg _ _)]
  have hjoint : StronglyMeasurable (fun p : HypSpace m × Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      Real.sinh (hypDist p.1 (originFoot (lorentzActXiK
        (LorentzGroup.boostTo p.1.ofWithMetric) (orthActXiK p.2 (stdXiK m k hk))))) ^
        (α - (k : ℝ)) •
        φ (lorentzActXiK (LorentzGroup.boostTo p.1.ofWithMetric)
          (orthActXiK p.2 (stdXiK m k hk)))) :=
    (((Real.continuous_sinh.comp hdist_cont).measurable.pow_const _).stronglyMeasurable).smul
      (hφ.comp_measurable (continuous_throughParam m k hk).measurable)
  have heq : Papers.arxiv_2610_39502.dualWeightedKPlaneTransform hk α φ = fun x ↦
      ∫ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        Real.sinh (hypDist x (originFoot (lorentzActXiK
          (LorentzGroup.boostTo x.ofWithMetric) (orthActXiK Q (stdXiK m k hk))))) ^
          (α - (k : ℝ)) •
          φ (lorentzActXiK (LorentzGroup.boostTo x.ofWithMetric)
            (orthActXiK Q (stdXiK m k hk)))
        ∂MeasureTheory.orthogonalHaarProbMeasure (m + 1) := by
    funext x
    have hBx : LorentzGroup.boostTo x.ofWithMetric • hypOrigin m = x := by
      rw [LorentzGroup.boostTo_smul_hypOrigin, WithMetric.toWithMetric_ofWithMetric]
    simpa only [hBx] using
      dualWeightedKPlaneTransform_eq_integral_orth hk α hφ.aestronglyMeasurable hBx
  rw [heq]
  exact hjoint.integral_prod_right'

/-- Borel measurability of `x ↦ dualWeightedKPlaneTransform hk α φ x` for measurable `φ` into a
second-countable Borel Banach space (such as `ℝ` or `ℂ`). -/
@[fun_prop]
theorem measurable_dualWeightedKPlaneTransform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {m k : ℕ} (hk : k ≤ m) (α : ℝ) {φ : XiK m k → E} (hφ : Measurable φ) :
    Measurable (dualWeightedKPlaneTransform hk α φ) :=
  (StronglyMeasurable.dualWeightedKPlaneTransform hk α hφ.stronglyMeasurable).measurable

end Papers.arxiv_2610_39502
