module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Papers.arxiv_2604_11448.Defs

import PaperLib.MeasureTheory.Covering.ApproximateDiff.Basic
import PaperLib.MeasureTheory.Covering.ApproximateDiff.WhitneyLusin
import PaperLib.MeasureTheory.Covering.DensityTopology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Bases
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Collinearity of Fibered Sobolev Gradients

Almost-everywhere collinearity $\nabla u(x) = c(x)\,\nabla\theta(x)$ on the regular phase set
$R_\theta = \{x \in \Omega : \nabla\theta(x) \neq 0\}$ for Sobolev functions
$u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$) agreeing almost everywhere in $\Omega$ with a
composite $v \circ \theta$ of a Lipschitz phase $\theta$ and an arbitrary scalar profile
$v : \mathbb{R} \to \mathbb{R}$.

The proof avoids any regularity assumption on $v$: exhausting $\Omega$ by bounded open sets,
applying Rademacher's theorem and the Whitney--Lusin $C^1$-approximation of $\theta$, rectifying
$\theta$ locally near points of $R_\theta$ via the inverse function theorem, approximating the
pulled-back Sobolev function by test functions on coordinate boxes, and passing to 1D slices along
transverse coordinates where $u$ is a.e. constant on a measurable slice set.

## Main declarations

- `ae_gradient_eq_smul_of_eq_comp_phase`: a.e. collinearity of $\nabla u$ with $\nabla\theta$ on
  $R_\theta$ for $u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$) with $u = v \circ \theta$ a.e.
- `ae_gradient_eq_smul_of_mem_fibered`: specialization to $u \in
  \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)$ with Lipschitz phase on $\overline{\Omega}$.

## Source correspondence

- `50_ejemplos.tex` (Proposition 6.6).
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology Distributions InnerProductSpace
open MeasureTheory Set Filter TopologicalSpace TauCeti

section OneDimCalculus

private theorem measure_isolatedPoints_eq_zero (S : Set ℝ) :
    volume { t ∈ S | ∃ p q : ℚ, (p : ℝ) < t ∧ t < q ∧ ∀ s ∈ S, (p : ℝ) < s → s < q → s = t } =
      0 := by
  let Siso : Set ℝ :=
    { t ∈ S | ∃ p q : ℚ, (p : ℝ) < t ∧ t < q ∧ ∀ s ∈ S, (p : ℝ) < s → s < q → s = t }
  have hsub : Siso ⊆
      ⋃ pq : ℚ × ℚ, { t ∈ S | (pq.1 : ℝ) < t ∧ t < pq.2 ∧
        ∀ s ∈ S, (pq.1 : ℝ) < s → s < pq.2 → s = t } := by
    rintro t ⟨htS, p, q, hp, hq, huniq⟩
    exact mem_iUnion.mpr ⟨(p, q), ⟨htS, hp, hq, huniq⟩⟩
  have hcnt : (⋃ pq : ℚ × ℚ, { t ∈ S | (pq.1 : ℝ) < t ∧ t < pq.2 ∧
      ∀ s ∈ S, (pq.1 : ℝ) < s → s < pq.2 → s = t }).Countable := by
    refine countable_iUnion fun pq => Set.Subsingleton.countable ?_
    rintro t₁ ⟨ht₁S, hp₁, hq₁, huniq₁⟩ t₂ ⟨ht₂S, hp₂, hq₂, _⟩
    exact (huniq₁ t₂ ht₂S hp₂ hq₂).symm
  exact measure_mono_null hsub (hcnt.measure_zero volume)

private theorem deriv_eq_zero_of_constOn_of_not_isolated {f : ℝ → ℝ} {S : Set ℝ} {c L t : ℝ}
    (htS : t ∈ S) (hfS : ∀ s ∈ S, f s = c) (hder : HasDerivAt f L t)
    (hniso : ¬ ∃ p q : ℚ, (p : ℝ) < t ∧ t < q ∧ ∀ s ∈ S, (p : ℝ) < s → s < q → s = t) :
    L = 0 := by
  have hcl : t ∈ closure (S \ {t}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, _, hp_lt⟩ := exists_rat_btwn (sub_lt_self t hε)
    obtain ⟨q, htq, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    have hex : ∃ s ∈ S, (p : ℝ) < s ∧ s < q ∧ s ≠ t := by
      by_contra hnone
      push Not at hnone
      exact hniso ⟨p, q, hp_lt, htq, hnone⟩
    rcases hex with ⟨s, hsS, hps, hsq, hne⟩
    refine ⟨s, ⟨hsS, hne⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hne : (𝓝[S \ {t}] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hslope1 : Tendsto (slope f t) (𝓝[S \ {t}] t) (𝓝 L) :=
    (hasDerivAt_iff_tendsto_slope.mp hder).mono_left (nhdsWithin_mono t fun _ hx => hx.2)
  have hslope0 : Tendsto (slope f t) (𝓝[S \ {t}] t) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field, hfS s hs.1, hfS t htS, sub_self, zero_div]
  exact tendsto_nhds_unique hslope1 hslope0

end OneDimCalculus

section LocalDiffeo

private noncomputable def coordFlipEquiv {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (i : Fin n) (ha : L (EuclideanSpace.single i 1) ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ + ((L - EuclideanSpace.proj i).smulRight e)
  let G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ + (((L e)⁻¹ • (EuclideanSpace.proj i - L))).smulRight e
  { toLinearMap := F.toLinearMap
    invFun := G
    left_inv := fun w => by
      dsimp [F, G]
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_add, map_smul]
      have hpe : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) e = 1 := by simp [e]
      have hpw : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) w = w i := rfl
      rw [hpe, hpw, smul_add, smul_smul, add_assoc w, ← add_smul, ← add_smul]
      have hcoeff : (L e)⁻¹ * (w i - L w) +
          (L w - w i + (L w - w i) * ((L e)⁻¹ * (1 - L e))) = 0 := by
        have ha' : L e ≠ 0 := ha
        field_simp [ha']
        ring
      rw [hcoeff, zero_smul, add_zero]
    right_inv := fun y => by
      dsimp [F, G]
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_add, map_smul]
      have hpe : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) e = 1 := by simp [e]
      have hpy : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y = y i := rfl
      rw [hpe, hpy, add_assoc, ← add_smul]
      have hcoeff : (L e)⁻¹ * (y i - L y) + (L y - y i + (L e)⁻¹ * (y i - L y) * (L e - 1)) =
          0 := by
        have ha' : L e ≠ 0 := ha
        field_simp [ha']
        ring
      rw [hcoeff, zero_smul, add_zero]
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }

private theorem continuousLinearEquiv_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] E) :
    (e : E →L[ℝ] E).det ≠ 0 := by
  intro hdet
  have h1 : (e : E →L[ℝ] E).det * (e.symm : E →L[ℝ] E).det = 1 := by
    change LinearMap.det (e : E →ₗ[ℝ] E) * LinearMap.det (e.symm : E →ₗ[ℝ] E) = 1
    rw [← LinearMap.det_comp]
    have hcomp : (e : E →ₗ[ℝ] E).comp (e.symm : E →ₗ[ℝ] E) = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.det_id]
  rw [hdet, zero_mul] at h1
  exact zero_ne_one h1

private theorem adjoint_smul_single_eq_gradient {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x) (i : Fin n)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : HasFDerivAt Φ
      (ContinuousLinearMap.id ℝ _ +
        ((fderiv ℝ g x - EuclideanSpace.proj i).smulRight (EuclideanSpace.single i 1))) x)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : ∀ j : Fin n, j ≠ i → inner ℝ ξ (EuclideanSpace.single j 1) = 0) :
    (fderiv ℝ Φ x).adjoint ξ = (ξ i) • _root_.gradient g x := by
  have hξ_eq : ξ = (ξ i) • EuclideanSpace.single i 1 := by
    ext r
    by_cases hr : r = i
    · subst hr; simp
    · have h0 := hξ r hr
      rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at h0
      simp [h0, hr]
  have hgrad_inner : ∀ z : EuclideanSpace ℝ (Fin n),
      inner ℝ (_root_.gradient g x) z = fderiv ℝ g x z := by
    intro z
    have hfd : fderiv ℝ g x = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (_root_.gradient g x) :=
      (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).fderiv
    rw [hfd, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [← sub_eq_zero]
  have hsq : ‖(fderiv ℝ Φ x).adjoint ξ - (ξ i) • _root_.gradient g x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, sub_eq_zero]
    have hall : ∀ z : EuclideanSpace ℝ (Fin n),
        inner ℝ ((fderiv ℝ Φ x).adjoint ξ) z = inner ℝ ((ξ i) • _root_.gradient g x) z := by
      intro z
      rw [ContinuousLinearMap.adjoint_inner_left, hΦ.fderiv]
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply]
      have hpz : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z = z i := rfl
      rw [hpz, hξ_eq, inner_smul_left, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp only [one_mul, RCLike.conj_to_real, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_true]
      rw [inner_smul_left, RCLike.conj_to_real, hgrad_inner]
      ring
    exact hall _
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end LocalDiffeo

section SliceSobolev

private theorem eq_insertNth_zero_add_smul {m : ℕ} (j : Fin (m + 1)) (t : ℝ) (z : Fin m → ℝ) :
    WithLp.toLp 2 (j.insertNth t z) =
      WithLp.toLp 2 (j.insertNth 0 z) + t • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [Fin.insertNth_apply_same]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]

private theorem lintegral_enorm_le_of_lp {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp F p μ) {g : E → F} (hg : g =ᵐ[μ] f) :
    ∫⁻ x, ‖g x‖ₑ ∂μ ≤
      ENNReal.ofReal ‖f‖ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
  calc
    ∫⁻ x, ‖g x‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
      lintegral_congr_ae (hg.mono fun _ hx => congrArg (‖·‖ₑ) hx)
    _ = eLpNorm f 1 μ := (eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)).symm
    _ ≤ eLpNorm f p μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ Fact.out (Lp.aestronglyMeasurable f)
    _ = ENNReal.ofReal ‖f‖ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

private theorem tendsto_integral_mul_of_lintegral_enorm {a b : ℝ} {η : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ioo a b)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Ioo a b)) {bseq : ℕ → ℝ → ℝ}
    (hb_cont : ∀ r, Continuous (bseq r))
    (hb_fin : ∀ r, ∫⁻ t in Ioo a b, ‖bseq r t - u t‖ₑ < ∞)
    (htend : Tendsto (fun r => ∫⁻ t in Ioo a b, ‖bseq r t - u t‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun r => ∫ t, η t * bseq r t) atTop (𝓝 (∫ t, η t * u t)) := by
  obtain ⟨C₀, hC₀⟩ := hη_supp.isCompact.exists_bound_of_continuousOn hη_cont.continuousOn
  let C : ℝ := max C₀ 0
  have hC : ∀ t, |η t| ≤ C := fun t => by
    by_cases ht : t ∈ tsupport η
    · exact (hC₀ t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]; exact le_max_right _ _
  have hint2 : Integrable (fun t => η t * u t) := by
    have hsupp_in : ∀ t ∉ Ioo a b, η t * u t = 0 := fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h => ht (hη_sub h), zero_mul]
    rw [← integrableOn_iff_integrable_of_support_subset
      (fun t ht => by by_contra hmem; exact ht (hsupp_in t hmem))]
    exact hu.bdd_mul hη_cont.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t => by simpa using hC t)
  have hbound : ∀ r : ℕ, ‖(∫ t, η t * bseq r t) - ∫ t, η t * u t‖ ≤
      C * (∫⁻ t in Ioo a b, ‖bseq r t - u t‖ₑ).toReal := fun r => by
    have hint1 : Integrable (fun t => η t * bseq r t) :=
      (hη_cont.mul (hb_cont r)).integrable_of_hasCompactSupport hη_supp.mul_right
    rw [← integral_sub hint1 hint2]
    have hsupp_in : ∀ t ∉ Ioo a b, η t * bseq r t - η t * u t = 0 := fun t ht => by
      simp [image_eq_zero_of_notMem_tsupport fun h => ht (hη_sub h)]
    have hm_sub : AEStronglyMeasurable (fun t => bseq r t - u t) (volume.restrict (Ioo a b)) :=
      (hb_cont r).aestronglyMeasurable.restrict.sub hu.aestronglyMeasurable
    calc
      ‖∫ t, η t * bseq r t - η t * u t‖
          ≤ ∫ t, ‖η t * bseq r t - η t * u t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Ioo a b, ‖η t * bseq r t - η t * u t‖ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro t ht; rw [hsupp_in t ht, norm_zero]
      _ ≤ ∫ t in Ioo a b, C * ‖bseq r t - u t‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
        · have hint_norm : Integrable (fun t => ‖bseq r t - u t‖) (volume.restrict (Ioo a b)) :=
            ⟨hm_sub.norm, (hasFiniteIntegral_norm_iff _).mpr (hasFiniteIntegral_iff_eNorm.mpr
              (hb_fin r))⟩
          exact hint_norm.const_mul C
        · refine Eventually.of_forall fun t => ?_
          dsimp only
          rw [← mul_sub, norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
      _ = C * (∫⁻ t in Ioo a b, ‖bseq r t - u t‖ₑ).toReal := by
        rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ => norm_nonneg _) hm_sub.norm]
        simp only [ofReal_norm]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound
    (by simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp htend).const_mul C)

private theorem hasWeakLineDerivOn_slice_of_w1p {m : ℕ}
    {B_open B_sub_open : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hB_sub_le : B_sub_open ≤ B_open)
    (hB_sub_compact : IsCompact (closure (B_sub_open : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hB_sub_cl : closure (B_sub_open : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      (B_open : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (w : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) B_open p)
    (j : Fin (m + 1)) {a b : ℝ} {Q : Set (Fin m → ℝ)}
    (hB_sub_eq : (B_sub_open : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      ((MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)) ⁻¹' (Ioo a b ×ˢ Q))
    {v_w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hv_meas : Measurable v_w)
    (hv_ae : v_w =ᵐ[volume.restrict (B_open : Set (EuclideanSpace ℝ (Fin (m + 1))))] W1p.value w)
    {g_w : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hg_meas : Measurable g_w)
    (hg_ae : g_w =ᵐ[volume.restrict (B_open : Set (EuclideanSpace ℝ (Fin (m + 1))))]
      W1p.gradient w) :
    let eq_j := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)
    ∀ᵐ z ∂(volume.restrict Q),
      IntegrableOn (fun t => inner ℝ (g_w (eq_j.symm (t, z))) (EuclideanSpace.single j 1))
        (Ioo a b) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t => v_w (eq_j.symm (t, z)))
        (fun t => inner ℝ (g_w (eq_j.symm (t, z))) (EuclideanSpace.single j 1)) 1 := by
  intro eq_j
  let e_j : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single j 1
  have he_j_norm : ‖e_j‖ = 1 := by simp [e_j, PiLp.norm_single]
  have hmp_symm : MeasurePreserving eq_j.symm (volume.prod volume) volume :=
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) j).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))).symm
  let μB : Measure (EuclideanSpace ℝ (Fin (m + 1))) := volume.restrict (B_sub_open : Set _)
  have hμB_fin : μB Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hB_sub_compact.measure_lt_top
  have : IsFiniteMeasure μB := ⟨hμB_fin⟩
  let w_sub := W1p.restrictL hB_sub_le w
  have hw_mem := W1p.restrictL_mem_closure_range_ofTestFunctionₗ hp hB_sub_compact hB_sub_cl w
  let Cμ : ℝ≥0∞ := μB Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hCμ_ne_top : Cμ ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hμB_fin.ne
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    exact div_le_self zero_le_one hp1
  let M : ℝ := Cμ.toReal + 1
  have hM_pos : 0 < M := by positivity
  have hchoose : ∀ r : ℕ, ∃ ψ : 𝓓(B_open, ℝ),
      ‖W1p.restrictL hB_sub_le (W1p.ofTestFunctionₗ volume B_open p ψ) - w_sub‖ <
        (2⁻¹ : ℝ) ^ r / M := fun r => by
    obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp hw_mem ((2⁻¹ : ℝ) ^ r / M) (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hdist
    exact ⟨ψ, hdist⟩
  let φ : ℕ → 𝓓(B_open, ℝ) := fun r => (hchoose r).choose
  have hφ_norm : ∀ r : ℕ,
      ‖W1p.restrictL hB_sub_le (W1p.ofTestFunctionₗ volume B_open p (φ r)) - w_sub‖ <
        (2⁻¹ : ℝ) ^ r / M :=
    fun r => (hchoose r).choose_spec
  have hshrink : ∀ r : ℕ,
      ENNReal.ofReal ((2⁻¹ : ℝ) ^ r / M) * Cμ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) :=
    fun r => by
      rw [← ENNReal.ofReal_toReal hCμ_ne_top, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        (2⁻¹ : ℝ) ^ r / M * Cμ.toReal = (2⁻¹ : ℝ) ^ r * (Cμ.toReal / M) := by ring
        _ ≤ (2⁻¹ : ℝ) ^ r * 1 := by
          gcongr; exact (div_le_one hM_pos).mpr (le_add_of_le_of_nonneg le_rfl zero_le_one)
        _ = (2⁻¹ : ℝ) ^ r := mul_one _
  have hmono : ae μB ≤ ae (volume.restrict (B_open : Set _)) :=
    ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hB_sub_le))
  have hval_bound : ∀ r : ℕ,
      ∫⁻ x in (B_sub_open : Set _),
        ‖(φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - v_w x‖ₑ ≤
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) := fun r => by
    let u_r := W1p.restrictL hB_sub_le (W1p.ofTestFunctionₗ volume B_open p (φ r))
    have hae : (fun x => (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - v_w x) =ᵐ[μB]
        W1p.value (u_r - w_sub) := by
      filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) hB_sub_le (φ r),
        hv_ae.filter_mono hmono, W1p.value_restrictL_ae hB_sub_le w,
        W1p.value_sub_ae u_r w_sub] with x h1 h2 h3 h4
      rw [h4]
      exact congrArg₂ (· - ·) h1.symm (h2.trans h3.symm)
    refine (lintegral_enorm_le_of_lp (W1p.value (u_r - w_sub)) hae).trans ?_
    refine le_trans ?_ (hshrink r)
    gcongr
    exact (W1p.norm_value_le (u_r - w_sub)).trans (hφ_norm r).le
  have hgrad_bound : ∀ r : ℕ,
      ∫⁻ x in (B_sub_open : Set _),
        ‖_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - g_w x‖ₑ ≤
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ r) := fun r => by
    let u_r := W1p.restrictL hB_sub_le (W1p.ofTestFunctionₗ volume B_open p (φ r))
    have hae :
        (fun x => _root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - g_w x) =ᵐ[μB]
          W1p.gradient (u_r - w_sub) := by
      have hsub : (W1p.gradient (u_r - w_sub) : _ → _) =ᵐ[μB]
          ⇑(W1p.gradient u_r) - ⇑(W1p.gradient w_sub) :=
        W1p.gradient_sub u_r w_sub ▸ Lp.coeFn_sub (W1p.gradient u_r) (W1p.gradient w_sub)
      filter_upwards
        [W1p.gradient_restrictL_ae hB_sub_le (W1p.ofTestFunctionₗ volume B_open p (φ r)),
        (gradientTestFunctionLp_apply_ae (mu := volume) p (φ r)).filter_mono hmono,
        hg_ae.filter_mono hmono, W1p.gradient_restrictL_ae hB_sub_le w, hsub] with x
        h1 h2 h3 h4 h5
      have h1' : W1p.gradient u_r x = _root_.gradient (φ r : _ → ℝ) x := by
        dsimp [u_r]
        rw [h1, W1p.gradient_ofTestFunctionₗ, h2]
      have h5' : W1p.gradient (u_r - w_sub) x = W1p.gradient u_r x - W1p.gradient w_sub x := h5
      rw [h5', h1', h3, ← h4]
    refine (lintegral_enorm_le_of_lp (W1p.gradient (u_r - w_sub)) hae).trans ?_
    refine le_trans ?_ (hshrink r)
    gcongr
    exact (W1p.norm_gradient_le (u_r - w_sub)).trans (hφ_norm r).le
  have hval_tot_lt : ∫⁻ x in (B_sub_open : Set _), ‖v_w x‖ₑ < ∞ := by
    have hae : v_w =ᵐ[μB] W1p.value w_sub := by
      filter_upwards [hv_ae.filter_mono hmono, W1p.value_restrictL_ae hB_sub_le w] with x h1 h2
      exact h1.trans h2.symm
    exact (lintegral_enorm_le_of_lp (W1p.value w_sub) hae).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCμ_ne_top.lt_top)
  have hgrad_tot_lt : ∫⁻ x in (B_sub_open : Set _), ‖g_w x‖ₑ < ∞ := by
    have hae : g_w =ᵐ[μB] W1p.gradient w_sub := by
      filter_upwards [hg_ae.filter_mono hmono, W1p.gradient_restrictL_ae hB_sub_le w] with x h1 h2
      exact h1.trans h2.symm
    exact (lintegral_enorm_le_of_lp (W1p.gradient w_sub) hae).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCμ_ne_top.lt_top)
  have heq_pre : eq_j.symm ⁻¹' (B_sub_open : Set _) = Ioo a b ×ˢ Q := by
    rw [hB_sub_eq]
    ext ⟨t, z⟩
    change eq_j (eq_j.symm (t, z)) ∈ Ioo a b ×ˢ Q ↔ (t, z) ∈ Ioo a b ×ˢ Q
    rw [eq_j.apply_symm_apply]
  have hm_eqj : Measurable eq_j.symm := eq_j.symm.measurable
  have hinner_meas : Measurable (fun v : EuclideanSpace ℝ (Fin (m + 1)) => inner ℝ v e_j) :=
    (continuous_id.inner continuous_const).measurable
  let err1 : ℕ → ℝ → (Fin m → ℝ) → ℝ≥0∞ := fun r t z =>
    ‖(φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z)) - v_w (eq_j.symm (t, z))‖ₑ
  let err2 : ℕ → ℝ → (Fin m → ℝ) → ℝ≥0∞ := fun r t z =>
    ‖inner ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z))) e_j -
      inner ℝ (g_w (eq_j.symm (t, z))) e_j‖ₑ
  have herr1_meas : ∀ r, Measurable (fun p : ℝ × (Fin m → ℝ) => err1 r p.1 p.2) := fun r =>
    (((φ r).continuous.measurable.comp hm_eqj).sub (hv_meas.comp hm_eqj)).eNorm
  have herr2_meas : ∀ r, Measurable (fun p : ℝ × (Fin m → ℝ) => err2 r p.1 p.2) := fun r => by
    have hgr : Measurable (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :=
      (φ r).contDiff.continuous_gradient (by simp) |>.measurable
    exact ((hinner_meas.comp (hgr.comp hm_eqj)).sub
      (hinner_meas.comp (hg_meas.comp hm_eqj))).eNorm
  have htsum_geom : (∑' r : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ r)) < ∞ := by
    have heq : (fun r : ℕ => ENNReal.ofReal ((2⁻¹ : ℝ) ^ r)) = fun r => (2⁻¹ : ℝ≥0∞) ^ r := by
      ext r; rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [heq, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  have hS1_lt : ∀ᵐ z ∂(volume.restrict Q), (∑' r : ℕ, ∫⁻ t in Ioo a b, err1 r t z) < ∞ := by
    refine ae_lt_top (Measurable.tsum fun r => (herr1_meas r).lintegral_prod_left') ?_
    rw [lintegral_tsum fun r => (herr1_meas r).aemeasurable.lintegral_prod_left']
    refine ((tsum_le_tsum fun r => ?_).trans_lt htsum_geom).ne
    rw [← setLIntegral_prod_symm (fun p : ℝ × (Fin m → ℝ) => err1 r p.1 p.2)
      (herr1_meas r).aemeasurable, ← heq_pre]
    have hmap := hmp_symm.setLIntegral_comp_preimage_emb eq_j.symm.measurableEmbedding
      (fun x => ‖(φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - v_w x‖ₑ) (B_sub_open : Set _)
    rw [hmap]
    exact hval_bound r
  have hS2_lt : ∀ᵐ z ∂(volume.restrict Q), (∑' r : ℕ, ∫⁻ t in Ioo a b, err2 r t z) < ∞ := by
    refine ae_lt_top (Measurable.tsum fun r => (herr2_meas r).lintegral_prod_left') ?_
    rw [lintegral_tsum fun r => (herr2_meas r).aemeasurable.lintegral_prod_left']
    refine ((tsum_le_tsum fun r => ?_).trans_lt htsum_geom).ne
    rw [← setLIntegral_prod_symm (fun p : ℝ × (Fin m → ℝ) => err2 r p.1 p.2)
      (herr2_meas r).aemeasurable, ← heq_pre]
    have hle : ∫⁻ p in eq_j.symm ⁻¹' (B_sub_open : Set _), err2 r p.1 p.2 ≤
        ∫⁻ p in eq_j.symm ⁻¹' (B_sub_open : Set _),
          ‖_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm p) -
            g_w (eq_j.symm p)‖ₑ := by
      refine lintegral_mono fun p => ?_
      dsimp [err2]
      rw [← inner_sub_left, Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        |inner ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm p) -
            g_w (eq_j.symm p)) e_j|
            ≤ ‖_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm p) -
                g_w (eq_j.symm p)‖ * ‖e_j‖ := abs_real_inner_le_norm _ _
        _ = ‖_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm p) -
                g_w (eq_j.symm p)‖ := by rw [he_j_norm, mul_one]
    have hmap := hmp_symm.setLIntegral_comp_preimage_emb eq_j.symm.measurableEmbedding
      (fun x => ‖_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - g_w x‖ₑ)
      (B_sub_open : Set _)
    have hgb := hgrad_bound r
    rw [← hmap] at hgb
    exact hle.trans hgb
  have hval_slice_lt : ∀ᵐ z ∂(volume.restrict Q),
      ∫⁻ t in Ioo a b, ‖v_w (eq_j.symm (t, z))‖ₑ < ∞ := by
    have hm : Measurable (fun p : ℝ × (Fin m → ℝ) => ‖v_w (eq_j.symm p)‖ₑ) :=
      (hv_meas.comp hm_eqj).eNorm
    refine ae_lt_top hm.lintegral_prod_left' ?_
    rw [← setLIntegral_prod_symm _ hm.aemeasurable, ← heq_pre]
    have hmap := hmp_symm.setLIntegral_comp_preimage_emb eq_j.symm.measurableEmbedding
      (fun x => ‖v_w x‖ₑ) (B_sub_open : Set _)
    rw [hmap]
    exact hval_tot_lt.ne
  have hgrad_slice_lt : ∀ᵐ z ∂(volume.restrict Q),
      ∫⁻ t in Ioo a b, ‖inner ℝ (g_w (eq_j.symm (t, z))) e_j‖ₑ < ∞ := by
    have hm : Measurable (fun p : ℝ × (Fin m → ℝ) => ‖inner ℝ (g_w (eq_j.symm p)) e_j‖ₑ) :=
      (hinner_meas.comp (hg_meas.comp hm_eqj)).eNorm
    refine ae_lt_top hm.lintegral_prod_left' ?_
    rw [← setLIntegral_prod_symm _ hm.aemeasurable, ← heq_pre]
    have hle : ∫⁻ p in eq_j.symm ⁻¹' (B_sub_open : Set _),
        ‖inner ℝ (g_w (eq_j.symm p)) e_j‖ₑ ≤
        ∫⁻ p in eq_j.symm ⁻¹' (B_sub_open : Set _), ‖g_w (eq_j.symm p)‖ₑ := by
      refine lintegral_mono fun p => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        |inner ℝ (g_w (eq_j.symm p)) e_j|
            ≤ ‖g_w (eq_j.symm p)‖ * ‖e_j‖ := abs_real_inner_le_norm _ _
        _ = ‖g_w (eq_j.symm p)‖ := by rw [he_j_norm, mul_one]
    have hmap := hmp_symm.setLIntegral_comp_preimage_emb eq_j.symm.measurableEmbedding
      (fun x => ‖g_w x‖ₑ) (B_sub_open : Set _)
    rw [← hmap] at hgrad_tot_lt
    exact (hle.trans_lt hgrad_tot_lt).ne
  filter_upwards [hS1_lt, hS2_lt, hval_slice_lt, hgrad_slice_lt] with z hz1 hz2 hvz hgz
  have hmeas_vz : Measurable (fun t => v_w (eq_j.symm (t, z))) :=
    hv_meas.comp (hm_eqj.comp (measurable_id.prodMk measurable_const))
  have hmeas_gz : Measurable (fun t => inner ℝ (g_w (eq_j.symm (t, z))) e_j) :=
    hinner_meas.comp (hg_meas.comp (hm_eqj.comp (measurable_id.prodMk measurable_const)))
  have hint_vz : IntegrableOn (fun t => v_w (eq_j.symm (t, z))) (Ioo a b) :=
    ⟨hmeas_vz.aestronglyMeasurable, hvz⟩
  have hint_gz : IntegrableOn (fun t => inner ℝ (g_w (eq_j.symm (t, z))) e_j) (Ioo a b) :=
    ⟨hmeas_gz.aestronglyMeasurable, hgz⟩
  refine ⟨hint_gz, ?_⟩
  rw [hasWeakLineDerivOn_iff hint_vz.locallyIntegrableOn hint_gz.locallyIntegrableOn]
  intro η hη_cd hη_supp hη_sub
  have hdη_cont : Continuous (fun t => lineDeriv ℝ η t 1) :=
    ((hη_cd.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun t =>
      (hη_cd.differentiable (by simp) t).lineDeriv_eq_fderiv.symm
  have hdη_sup_sub : Function.support (fun t => lineDeriv ℝ η t 1) ⊆ tsupport η := by
    intro t ht
    by_contra hnt
    rw [notMem_tsupport_iff_eventuallyEq] at hnt
    have h0 : fderiv ℝ η t = 0 := by simpa using hnt.fderiv_eq
    exact ht (by
      dsimp only
      rw [(hη_cd.differentiable (by simp) t).lineDeriv_eq_fderiv, h0, zero_apply])
  have hdη_supp : HasCompactSupport (fun t => lineDeriv ℝ η t 1) := hη_supp.mono' hdη_sup_sub
  have hdη_sub : tsupport (fun t => lineDeriv ℝ η t 1) ⊆ Ioo a b :=
    (closure_minimal hdη_sup_sub isClosed_closure).trans hη_sub
  have heq_insert : ∀ s : ℝ, eq_j.symm (s, z) = eq_j.symm (0, z) + s • e_j :=
    fun s => eq_insertNth_zero_add_smul j s z
  have heq_r : ∀ r : ℕ,
      ∫ t, lineDeriv ℝ η t 1 * (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z)) =
        - ∫ t, η t * inner ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (eq_j.symm (t, z))) e_j := by
    intro r
    let ψ_r : ℝ → ℝ := fun t => (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z))
    let dψ_r : ℝ → ℝ := fun t =>
      inner ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z))) e_j
    have hline_r : ∀ t : ℝ, HasLineDerivAt ℝ ψ_r (dψ_r t) t 1 := fun t => by
      have hline0 : HasDerivAt (fun s : ℝ => eq_j.symm (0, z) + s • e_j) e_j t := by
        simpa using ((hasDerivAt_id t).smul_const e_j).const_add (eq_j.symm (0, z))
      have hcomp := (φ r).contDiff.differentiable (by simp) (eq_j.symm (t, z)) |>.hasGradientAt
      have hcomp' : HasFDerivAt (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (innerSL ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
            (eq_j.symm (t, z)))) (eq_j.symm (0, z) + t • e_j) := by
        rw [← heq_insert t]
        exact hcomp.hasFDerivAt
      have hder := hcomp'.comp_hasDerivAt t hline0
      have hfun_eq : ψ_r = ⇑(φ r) ∘ fun s : ℝ => eq_j.symm (0, z) + s • e_j := by
        ext s; dsimp [ψ_r]; rw [heq_insert s]
      have hder' : HasDerivAt ψ_r (dψ_r t) t := by
        rw [hfun_eq]
        simpa [dψ_r, innerSL_apply_apply, real_inner_comm] using hder
      simpa using hder'.hasFDerivAt.hasLineDerivAt 1
    have hcont_ψ : Continuous ψ_r := by
      have : ψ_r = fun t => (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (eq_j.symm (0, z) + t • e_j) := by
        ext t; dsimp [ψ_r]; rw [heq_insert t]
      rw [this]
      exact (φ r).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hcont_dψ : Continuous dψ_r := by
      have : dψ_r = fun t => inner ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (eq_j.symm (0, z) + t • e_j)) e_j := by
        ext t; dsimp [dψ_r]; rw [heq_insert t]
      rw [this]
      exact (((φ r).contDiff.continuous_gradient (by simp)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
    have hweak := hasWeakLineDerivOn_of_hasLineDerivAt (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
      (hcont_ψ.locallyIntegrable.locallyIntegrableOn (Ioo a b))
      (hcont_dψ.locallyIntegrable.locallyIntegrableOn (Ioo a b)) fun t _ => hline_r t
    rw [hasWeakLineDerivOn_iff (hcont_ψ.locallyIntegrable.locallyIntegrableOn (Ioo a b))
      (hcont_dψ.locallyIntegrable.locallyIntegrableOn (Ioo a b))] at hweak
    exact hweak η hη_cd hη_supp hη_sub
  have hLHS := tendsto_integral_mul_of_lintegral_enorm hdη_cont hdη_supp hdη_sub hint_vz
    (bseq := fun r t => (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z)))
    (fun r => by
      have : (fun t => (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z))) =
          fun t => (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (0, z) + t • e_j) := by
        ext t; rw [heq_insert t]
      rw [this]
      exact (φ r).continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    (fun r => (le_tsum (fun k => ∫⁻ t in Ioo a b, err1 k t z) r).trans_lt hz1)
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz1.ne)
  have hRHS := (tendsto_integral_mul_of_lintegral_enorm hη_cd.continuous hη_supp hη_sub hint_gz
    (bseq := fun r t =>
      inner ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (t, z))) e_j)
    (fun r => by
      have : (fun t => inner ℝ (_root_.gradient (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (eq_j.symm (t, z))) e_j) = fun t => inner ℝ (_root_.gradient
            (φ r : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (eq_j.symm (0, z) + t • e_j)) e_j := by
        ext t; rw [heq_insert t]
      rw [this]
      exact (((φ r).contDiff.continuous_gradient (by simp)).comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const)
    (fun r => (le_tsum (fun k => ∫⁻ t in Ioo a b, err2 k t z) r).trans_lt hz2)
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz2.ne)).neg
  exact tendsto_nhds_unique (hLHS.congr heq_r) hRHS

end SliceSobolev

section MainTheorems

private theorem tangentialGradPart_eq_zero_of_eq_smul {n : ℕ}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hx : g x = c • _root_.gradient θ x) :
    tangentialGradPart θ g x = 0 := by
  by_cases hgrad : _root_.gradient θ x = 0
  · simp [tangentialGradPart_def, normalGradPart_def, phaseUnitNormal_def, hx, hgrad]
  · have hnorm : ‖_root_.gradient θ x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
    rw [tangentialGradPart_def, normalGradPart_def, phaseUnitNormal_def, hx,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have hcoeff : c * (‖_root_.gradient θ x‖⁻¹ * ‖_root_.gradient θ x‖ ^ 2) *
        ‖_root_.gradient θ x‖⁻¹ = c := by
      field_simp [hnorm]
    rw [smul_smul, hcoeff, sub_self]

private theorem exists_smul_of_tangentialGradPart_eq_zero {n : ℕ}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : tangentialGradPart θ g x = 0) :
    g x = (inner ℝ (g x) (phaseUnitNormal θ x) / ‖_root_.gradient θ x‖) • _root_.gradient θ x := by
  have h1 : g x = normalGradPart θ g x :=
    sub_eq_zero.mp (by simpa [tangentialGradPart_def] using hx)
  calc
    g x = normalGradPart θ g x := h1
    _ = (inner ℝ (g x) (phaseUnitNormal θ x) / ‖_root_.gradient θ x‖) • _root_.gradient θ x := by
      rw [normalGradPart_def]
      nth_rw 2 [phaseUnitNormal_def]
      rw [smul_smul, ← div_eq_mul_inv]

private theorem ae_tangentialGradPart_eq_zero_on_compact_diff {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU_open : IsOpen U) (hUΩ : U ⊆ (Ω : Set _))
    {θ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : ContDiff ℝ 1 g) {K : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hK_comp : IsCompact K) (hKU : K ⊆ U)
    {N_D N_uv : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hN_D_meas : MeasurableSet N_D) (hN_D_null : volume N_D = 0)
    (hN_uv_meas : MeasurableSet N_uv) (hN_uv_null : volume N_uv = 0)
    (hK_eq : ∀ x ∈ K \ N_D, g x = θ x ∧ fderiv ℝ g x = fderiv ℝ θ x)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) Ω p)
    {v : ℝ → ℝ} (huv : ∀ x ∈ (Ω : Set _) \ N_uv, W1p.value u x = v (θ x)) :
    volume { x ∈ K ∩ regularPhaseSet (Ω : Set _) θ |
      tangentialGradPart θ (W1p.gradient u) x ≠ 0 } = 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let bad := { x ∈ regularPhaseSet (Ω : Set _) θ | tangentialGradPart θ (W1p.gradient u) x ≠ 0 }
  have hlocal : ∀ x₀ : E, x₀ ∈ (K \ N_D) ∩ regularPhaseSet (Ω : Set _) θ →
      ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ volume (bad ∩ (K \ N_D) ∩ V) = 0 := by
    intro x₀ ⟨⟨hx₀K, hx₀N⟩, hx₀R⟩
    have hx₀_eq := hK_eq x₀ ⟨hx₀K, hx₀N⟩
    have hgrad_g0 : _root_.gradient g x₀ ≠ 0 := by
      have hfd_eq : fderiv ℝ g x₀ = fderiv ℝ θ x₀ := hx₀_eq.2
      have hgr_eq : _root_.gradient g x₀ = _root_.gradient θ x₀ := by
        simp only [_root_.gradient, hfd_eq]
      rw [hgr_eq]
      exact (mem_regularPhaseSet_iff.mp hx₀R).2
    have hfd_g0 : fderiv ℝ g x₀ ≠ 0 := by
      intro h0
      exact hgrad_g0 (TauCeti.gradient_eq_zero_iff.mpr h0)
    have hex_i : ∃ i : Fin (m + 1), fderiv ℝ g x₀ (EuclideanSpace.single i 1) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hfd_g0
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.ext
      intro i
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact hnone i
    rcases hex_i with ⟨i, hi_ne⟩
    let e_i : E := EuclideanSpace.single i 1
    let Φ : E → E := fun x => x + (g x - x i) • e_i
    have hΦ_cd : ContDiff ℝ 1 Φ :=
      contDiff_id.add ((hg.sub (EuclideanSpace.proj i).contDiff).smul contDiff_const)
    have hΦ_fderiv : ∀ x : E, HasFDerivAt Φ
        (ContinuousLinearMap.id ℝ E +
          ((fderiv ℝ g x - EuclideanSpace.proj i).smulRight e_i)) x :=
      fun x => (hasFDerivAt_id x).add (((hg.differentiable one_ne_zero x).hasFDerivAt.sub
        (EuclideanSpace.proj i).hasFDerivAt).smul_const e_i)
    let W : Set E := { x : E | fderiv ℝ g x e_i ≠ 0 }
    have hW_open : IsOpen W :=
      isOpen_ne.preimage ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    let L_equiv : ∀ x : E, x ∈ W → (E ≃L[ℝ] E) :=
      fun x hx => coordFlipEquiv (fderiv ℝ g x) i hx
    have hΦ_equiv : ∀ x (hx : x ∈ W), HasFDerivAt Φ (L_equiv x hx : E →L[ℝ] E) x :=
      fun x hx => hΦ_fderiv x
    let φ : OpenPartialHomeomorph E E :=
      (hΦ_cd.contDiffAt).toOpenPartialHomeomorph Φ (hΦ_equiv x₀ hi_ne) one_ne_zero
    let Ψ : E → E := φ.symm
    let O : Set E := φ.target ∩ Ψ ⁻¹' (U ∩ W)
    have hO_open : IsOpen O := φ.isOpen_inter_preimage_symm (hU_open.inter hW_open)
    let y₀ : E := Φ x₀
    have hy₀_tgt : y₀ ∈ φ.target :=
      (hΦ_cd.contDiffAt).image_mem_toOpenPartialHomeomorph_target
        (hΦ_equiv x₀ hi_ne) one_ne_zero
    have hΨ_y₀ : Ψ y₀ = x₀ :=
      (hΦ_cd.contDiffAt).localInverse_apply_image (hΦ_equiv x₀ hi_ne) one_ne_zero
    have hy₀_O : y₀ ∈ O :=
      ⟨hy₀_tgt, by change Ψ y₀ ∈ U ∩ W; rw [hΨ_y₀]; exact ⟨hKU hx₀K, hi_ne⟩⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hO_open y₀ hy₀_O
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    have hcl_ball_sub : Metric.closedBall y₀ r ⊆ O :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
    let δ : ℝ := r / ((m : ℝ) + 2)
    have hδ_pos : 0 < δ := by positivity
    let B : Set E := { y : E | ∀ k : Fin (m + 1), y k ∈ Ioo (y₀ k - δ) (y₀ k + δ) }
    have hB_open : IsOpen B := by
      have hB_eq : B = ⋂ k : Fin (m + 1),
          (fun y : E => y k) ⁻¹' Ioo (y₀ k - δ) (y₀ k + δ) := by
        ext y; simp [B]
      rw [hB_eq]
      exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (EuclideanSpace.proj k).continuous
    have hB_convex : Convex ℝ B := by
      refine convex_iff_forall_pos.mpr fun y₁ hy₁ y₂ hy₂ a b ha hb hab k => ?_
      have h1 := hy₁ k
      have h2 := hy₂ k
      change a * y₁ k + b * y₂ k ∈ Ioo (y₀ k - δ) (y₀ k + δ)
      have hlo : y₀ k - δ < a * y₁ k + b * y₂ k := by
        calc
          y₀ k - δ = (a + b) * (y₀ k - δ) := by rw [hab, one_mul]
          _ = a * (y₀ k - δ) + b * (y₀ k - δ) := by ring
          _ < a * y₁ k + b * y₂ k :=
            add_lt_add (mul_lt_mul_of_pos_left h1.1 ha) (mul_lt_mul_of_pos_left h2.1 hb)
      have hhi : a * y₁ k + b * y₂ k < y₀ k + δ := by
        calc
          a * y₁ k + b * y₂ k < a * (y₀ k + δ) + b * (y₀ k + δ) :=
            add_lt_add (mul_lt_mul_of_pos_left h1.2 ha) (mul_lt_mul_of_pos_left h2.2 hb)
          _ = (a + b) * (y₀ k + δ) := by ring
          _ = y₀ k + δ := by rw [hab, one_mul]
      exact ⟨hlo, hhi⟩
    let Kbox : Set E := { y : E | ∀ k : Fin (m + 1), y k ∈ Icc (y₀ k - δ) (y₀ k + δ) }
    have hKbox_closed : IsClosed Kbox := by
      have h_eq : Kbox = ⋂ k : Fin (m + 1),
          (fun y : E => y k) ⁻¹' Icc (y₀ k - δ) (y₀ k + δ) := by
        ext y; simp [Kbox]
      rw [h_eq]
      exact isClosed_iInter fun k => isClosed_Icc.preimage (EuclideanSpace.proj k).continuous
    have hKbox_sub_ball : Kbox ⊆ Metric.closedBall y₀ r := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq_le : ‖y - y₀‖ ^ 2 ≤ r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ k : Fin (m + 1), ‖(y - y₀) k‖ ^ 2 ≤ δ ^ 2 := fun k => by
          have hk := hy k
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have habs : |y k - y₀ k| ≤ δ := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
          simpa only [sq_abs] using
            sq_le_sq' (by linarith [abs_nonneg (y k - y₀ k), habs]) habs
        calc
          ∑ k : Fin (m + 1), ‖(y - y₀) k‖ ^ 2 ≤ ∑ _k : Fin (m + 1), δ ^ 2 :=
            Finset.sum_le_sum fun k _ => hterm k
          _ = ((m : ℝ) + 1) * δ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
          _ ≤ ((m : ℝ) + 2) ^ 2 * δ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          _ = r ^ 2 := by
            dsimp [δ]
            rw [div_pow, mul_div_cancel₀ _ (by positivity)]
      exact (abs_le_of_sq_le_sq' hsq_le hr_pos.le).2
    have hB_sub_Kbox : B ⊆ Kbox := fun _ hy k => Ioo_subset_Icc_self (hy k)
    have hB_cl_sub_O : closure B ⊆ O :=
      (closure_minimal hB_sub_Kbox hKbox_closed).trans (hKbox_sub_ball.trans hcl_ball_sub)
    have hB_sub_O : B ⊆ O := subset_closure.trans hB_cl_sub_O
    have hB_compact : IsCompact (closure B) :=
      (isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure
        ((closure_minimal hB_sub_Kbox hKbox_closed).trans hKbox_sub_ball)
    have hΨ_hasFDeriv : ∀ y (hy : y ∈ O),
        HasFDerivAt Ψ ((L_equiv (Ψ y) hy.2.2).symm : E →L[ℝ] E) y :=
      fun y hy => φ.hasFDerivAt_symm hy.1 (hΦ_equiv (Ψ y) hy.2.2)
    have hΨ_contDiff : ContDiffOn ℝ 1 Ψ O :=
      hO_open.contDiffOn_iff.mpr fun y hy =>
        φ.contDiffAt_symm hy.1 (hΦ_equiv (Ψ y) hy.2.2) hΦ_cd.contDiffAt
    have hΨ_det_ne : ∀ y ∈ closure B, (fderiv ℝ Ψ y).det ≠ 0 := fun y hy => by
      have hyO := hB_cl_sub_O hy
      rw [(hΨ_hasFDeriv y hyO).fderiv]
      exact continuousLinearEquiv_det_ne_zero _
    obtain ⟨c_Ψ, L_Ψ, hc_Ψ, hdet_Ψ_cl, hL_Ψ_cl⟩ :=
      MeasureTheory.exists_det_bounds_of_isCompact hO_open hΨ_contDiff hB_compact hB_cl_sub_O
        hΨ_det_ne
    let B_open : Opens E := ⟨B, hB_open⟩
    have hΨ_diff : DifferentiableOn ℝ Ψ (B_open : Set E) :=
      (hΨ_contDiff.differentiableOn one_ne_zero).mono hB_sub_O
    have hΨ_inj : InjOn Ψ (B_open : Set E) :=
      φ.symm.injOn.mono (hB_sub_O.trans inter_subset_left)
    let V : Set E := φ.source ∩ Φ ⁻¹' B
    have hV_open : IsOpen V := by
      have hφc : ContinuousOn Φ φ.source := by
        simpa only [φ, ContDiffAt.toOpenPartialHomeomorph_coe] using φ.continuousOn
      exact hφc.isOpen_inter_preimage φ.open_source hB_open
    let V_open : Opens E := ⟨V, hV_open⟩
    have hV_sub_U : V ⊆ U := fun x hx => by
      have hΦO : Φ x ∈ O := hB_sub_O hx.2
      have hΨΦ : Ψ (Φ x) = x := φ.left_inv hx.1
      rw [← hΨΦ]
      exact hΦO.2.1
    have hVΩ : V_open ≤ Ω := fun _ hx => hUΩ (hV_sub_U hx)
    have hΨ_maps : MapsTo Ψ (B_open : Set E) (V_open : Set E) := fun y hy => by
      have hy_tgt : y ∈ φ.target := (hB_sub_O hy).1
      refine ⟨φ.map_target hy_tgt, ?_⟩
      change Φ (Ψ y) ∈ B
      have hΦΨ : Φ (Ψ y) = y := by
        simpa only [Φ, Ψ, φ, ContDiffAt.toOpenPartialHomeomorph_coe] using φ.right_inv hy_tgt
      rwa [hΦΨ]
    have hL_Ψ : ∀ y ∈ (B_open : Set E), ‖fderiv ℝ Ψ y‖ ≤ L_Ψ :=
      fun y hy => hL_Ψ_cl y (subset_closure hy)
    have hdet_Ψ : ∀ y ∈ (B_open : Set E), c_Ψ ≤ |(fderiv ℝ Ψ y).det| :=
      fun y hy => hdet_Ψ_cl y (subset_closure hy)
    have hx₀_V : x₀ ∈ V :=
      ⟨(hΦ_cd.contDiffAt).mem_toOpenPartialHomeomorph_source (hΦ_equiv x₀ hi_ne) one_ne_zero,
        fun _ => ⟨sub_lt_self _ hδ_pos, lt_add_of_pos_right _ hδ_pos⟩⟩
    have hy₀_B : y₀ ∈ B := fun _ => ⟨sub_lt_self _ hδ_pos, lt_add_of_pos_right _ hδ_pos⟩
    have hL_Ψ_nonneg : 0 ≤ L_Ψ := (norm_nonneg (fderiv ℝ Ψ y₀)).trans (hL_Ψ y₀ hy₀_B)
    have hΨ_lip : LipschitzOnWith L_Ψ.toNNReal Ψ B := by
      refine hB_convex.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy => (hΨ_hasFDeriv y (hB_sub_O hy)).differentiableAt) fun y hy => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L_Ψ hL_Ψ_nonneg]
      exact hL_Ψ y hy
    let w := W1p.compL Ψ hp hΨ_diff hΨ_inj hΨ_maps hL_Ψ hc_Ψ hdet_Ψ (W1p.restrictL hVΩ u)
    let v_w : E → ℝ := (Lp.aestronglyMeasurable (W1p.value w)).mk (W1p.value w)
    have hv_meas : Measurable v_w := (Lp.aestronglyMeasurable (W1p.value w)).measurable_mk
    have hv_ae : v_w =ᵐ[volume.restrict B] W1p.value w :=
      (Lp.aestronglyMeasurable (W1p.value w)).ae_eq_mk.symm
    let g_w : E → E := (Lp.aestronglyMeasurable (W1p.gradient w)).mk (W1p.gradient w)
    have hg_meas : Measurable g_w := (Lp.aestronglyMeasurable (W1p.gradient w)).measurable_mk
    have hg_ae : g_w =ᵐ[volume.restrict B] W1p.gradient w :=
      (Lp.aestronglyMeasurable (W1p.gradient w)).ae_eq_mk.symm
    have hmap_le : (volume.restrict B).map Ψ ≤ (ENNReal.ofReal c_Ψ)⁻¹ • volume.restrict V :=
      map_restrict_le_smul_restrict_of_differentiableOn volume hB_open hΨ_diff hΨ_inj hΨ_maps
        hc_Ψ hdet_Ψ
    have hmap_ac : (volume.restrict B).map Ψ ≪ volume.restrict V :=
      Measure.absolutelyContinuous_of_le_smul hmap_le
    have hΨ_aemeas : AEMeasurable Ψ (volume.restrict B) :=
      hΨ_diff.continuousOn.aemeasurable hB_open.measurableSet
    have hval_pull : (fun y => v_w y) =ᵐ[volume.restrict B] fun y => W1p.value u (Ψ y) :=
      (hv_ae.trans (W1p.value_compL_ae Ψ hp hΨ_diff hΨ_inj hΨ_maps hL_Ψ hc_Ψ hdet_Ψ
        (W1p.restrictL hVΩ u))).trans
        (ae_comp_of_map_absolutelyContinuous hΨ_aemeas hmap_ac (W1p.value_restrictL_ae hVΩ u))
    have hgrad_pull : (fun y => g_w y) =ᵐ[volume.restrict B]
        fun y => (fderiv ℝ Ψ y).adjoint (W1p.gradient u (Ψ y)) := by
      have h1 := W1p.gradient_compL_ae Ψ hp hΨ_diff hΨ_inj hΨ_maps hL_Ψ hc_Ψ hdet_Ψ
        (W1p.restrictL hVΩ u)
      have h2 := ae_comp_of_map_absolutelyContinuous hΨ_aemeas hmap_ac
        (W1p.gradient_restrictL_ae hVΩ u)
      filter_upwards [hg_ae, h1, h2] with y hy1 hy2 hy3
      rw [hy1, hy2, hy3]
    have hmeas_in_B : ∀ {S : Set E}, MeasurableSet S → MeasurableSet (B ∩ Ψ ⁻¹' S) := by
      intro S hS
      have hm1 : Measurable (B.domRestrict Ψ) :=
        (continuousOn_iff_continuous_domRestrict.mp hΨ_diff.continuousOn).measurable
      have hm2 : MeasurableSet ((Subtype.val : B → E) '' ((B.domRestrict Ψ) ⁻¹' S)) :=
        (MeasurableEmbedding.subtype_coe hB_open.measurableSet).measurableSet_image.mpr (hm1 hS)
      convert hm2 using 1
      ext y
      constructor
      · rintro ⟨hyB, hyS⟩; exact ⟨⟨y, hyB⟩, hyS, rfl⟩
      · rintro ⟨⟨y', hyB⟩, hyS, rfl⟩; exact ⟨hyB, hyS⟩
    have hbad_pre_null : volume (B ∩ Ψ ⁻¹' (N_D ∪ N_uv)) = 0 := by
      have hm_bad : MeasurableSet (N_D ∪ N_uv) := hN_D_meas.union hN_uv_meas
      have hT_meas : MeasurableSet (B ∩ Ψ ⁻¹' (N_D ∪ N_uv)) := hmeas_in_B hm_bad
      have h0 : volume.restrict V (N_D ∪ N_uv) = 0 := by
        rw [← nonpos_iff_eq_zero]
        calc
          volume.restrict V (N_D ∪ N_uv) ≤ volume (N_D ∪ N_uv) := Measure.restrict_le_self _
          _ ≤ volume N_D + volume N_uv := measure_union_le _ _
          _ = 0 := by simp [hN_D_null, hN_uv_null]
      have hmap0 : ((volume.restrict B).map Ψ) (N_D ∪ N_uv) = 0 := hmap_ac h0
      rw [Measure.map_apply_of_aemeasurable hΨ_aemeas hm_bad] at hmap0
      rw [← nonpos_iff_eq_zero]
      calc
        volume (B ∩ Ψ ⁻¹' (N_D ∪ N_uv))
            = (volume.restrict B) (B ∩ Ψ ⁻¹' (N_D ∪ N_uv)) := by
          rw [Measure.restrict_apply hT_meas, inter_right_comm, inter_self]
        _ ≤ (volume.restrict B) (Ψ ⁻¹' (N_D ∪ N_uv)) := measure_mono inter_subset_right
        _ = 0 := hmap0
    have hnull_of_ae : ∀ {P : E → Prop}, (∀ᵐ y ∂volume.restrict B, P y) →
        volume { y ∈ B | ¬ P y } = 0 := by
      intro P hae
      rw [ae_iff] at hae
      obtain ⟨M, hM_sub, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hae
      have hBM_null : volume (B ∩ M) = 0 := by
        rw [inter_comm, ← Measure.restrict_apply hM_meas]
        exact hM_null
      have hsub : { y ∈ B | ¬ P y } ⊆ B ∩ M := fun y hy => ⟨hy.1, hM_sub hy.2⟩
      exact measure_mono_null hsub hBM_null
    obtain ⟨N_val, hN_val_sub, hN_val_meas, hN_val_null⟩ :=
      exists_measurable_superset_of_null (hnull_of_ae hval_pull)
    obtain ⟨N_grad, hN_grad_sub, hN_grad_meas, hN_grad_null⟩ :=
      exists_measurable_superset_of_null (hnull_of_ae hgrad_pull)
    let N_B_bad : Set E := (B ∩ Ψ ⁻¹' (N_D ∪ N_uv)) ∪ (B ∩ N_val)
    have hN_B_bad_meas : MeasurableSet N_B_bad :=
      (hmeas_in_B (hN_D_meas.union hN_uv_meas)).union (hB_open.measurableSet.inter hN_val_meas)
    have hN_B_bad_null : volume N_B_bad = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine (measure_union_le _ _).trans ?_
      rw [hbad_pre_null, zero_add]
      exact (measure_mono_null inter_subset_right hN_val_null).le
    let E₀ : Set E := B ∩ Ψ ⁻¹' K
    have hE₀_meas : MeasurableSet E₀ := hmeas_in_B hK_comp.measurableSet
    have hv_const_E₀ : ∀ y ∈ E₀ \ N_B_bad, v_w y = v (y i) := by
      intro y ⟨⟨hyB, hyK⟩, hyNotBad⟩
      have hy_nval : y ∉ N_val := fun h => hyNotBad (Or.inr ⟨hyB, h⟩)
      have hy_nbad : Ψ y ∉ N_D ∪ N_uv := fun h => hyNotBad (Or.inl ⟨hyB, h⟩)
      have hy_vw : v_w y = W1p.value u (Ψ y) := by
        by_contra hne
        exact hy_nval (hN_val_sub ⟨hyB, hne⟩)
      have hy_u : W1p.value u (Ψ y) = v (θ (Ψ y)) :=
        huv (Ψ y) ⟨hVΩ (hΨ_maps hyB), fun h => hy_nbad (Or.inr h)⟩
      have hy_θg : g (Ψ y) = θ (Ψ y) := (hK_eq (Ψ y) ⟨hyK, fun h => hy_nbad (Or.inl h)⟩).1
      have hy_ΦΨ : Φ (Ψ y) = y := by
        simpa only [Φ, Ψ, φ, ContDiffAt.toOpenPartialHomeomorph_coe] using
          φ.right_inv (hB_sub_O hyB).1
      have hy_gi : g (Ψ y) = y i := by
        have hΦi : (Φ (Ψ y)) i = g (Ψ y) := by
          dsimp [Φ, e_i]
          change (Ψ y + (g (Ψ y) - (Ψ y).ofLp i) •
            (EuclideanSpace.single i (1 : ℝ))).ofLp i = g (Ψ y)
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
          simp
        rw [← hΦi, hy_ΦΨ]
      rw [hy_vw, hy_u, ← hy_θg, hy_gi]
    have hM_tang_null : ∀ j : Fin (m + 1), j ≠ i →
        volume { y ∈ E₀ | inner ℝ (g_w y) (EuclideanSpace.single j 1) ≠ 0 } = 0 := by
      intro j hji
      obtain ⟨s_i, hs_i⟩ := Fin.exists_succAbove_eq hji.symm
      let eq_j := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)
      have hmp_symm : MeasurePreserving eq_j.symm (volume.prod volume) volume :=
        ((volume_preserving_piFinSuccAbove (fun _ => ℝ) j).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))).symm
      let swapMap : (Fin m → ℝ) × ℝ → E := fun p => eq_j.symm (p.2, p.1)
      have hmp_swap : MeasurePreserving swapMap (volume.prod volume) volume :=
        hmp_symm.comp ⟨measurable_swap, Measure.prod_swap⟩
      let δ_k : ℕ → ℝ := fun k => δ * (1 - 1 / ((k : ℝ) + 2))
      have hδ_k_pos : ∀ k : ℕ, 0 < δ_k k := fun k =>
        mul_pos hδ_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) k])))
      have hδ_k_lt : ∀ k : ℕ, δ_k k < δ := fun k => by
        have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        nlinarith
      let B_k : ℕ → Set E := fun k =>
        { y : E | ∀ r : Fin (m + 1), y r ∈ Ioo (y₀ r - δ_k k) (y₀ r + δ_k k) }
      have hB_union : B ⊆ ⋃ k : ℕ, B_k k := by
        intro y hy
        let f : Fin (m + 1) → ℝ := fun r => δ - |y r - y₀ r|
        obtain ⟨r₀, _, hr₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
        have hε_pos : 0 < f r₀ :=
          sub_pos.mpr (abs_lt.mpr ⟨by linarith [(hy r₀).1], by linarith [(hy r₀).2]⟩)
        obtain ⟨k, hk⟩ := exists_nat_gt (δ / f r₀)
        refine mem_iUnion.mpr ⟨k, fun r => ?_⟩
        have h1 : δ / ((k : ℝ) + 2) < f r₀ := by
          have hk1 : δ < (k : ℝ) * f r₀ := (div_lt_iff₀ hε_pos).mp hk
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [hε_pos]
        have hle := hr₀ r (Finset.mem_univ r)
        dsimp [f] at hle
        have hδ_eq : δ_k k = δ - δ / ((k : ℝ) + 2) := by
          dsimp [δ_k]
          ring
        have habs : |y r - y₀ r| < δ_k k := by rw [hδ_eq]; linarith
        rw [abs_lt] at habs
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
      suffices hslice : ∀ k : ℕ,
          volume { y ∈ B_k k | y ∈ E₀ ∧ inner ℝ (g_w y) (EuclideanSpace.single j 1) ≠ 0 } = 0 by
        refine measure_mono_null ?_ (measure_iUnion_null hslice)
        intro y hy
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hB_union hy.1.1)
        exact mem_iUnion.mpr ⟨k, hk, hy.1, hy.2⟩
      intro k
      have hBk_open : IsOpen (B_k k) := by
        have h_eq : B_k k = ⋂ r : Fin (m + 1),
            (fun y : E => y r) ⁻¹' Ioo (y₀ r - δ_k k) (y₀ r + δ_k k) := by
          ext y; simp [B_k]
        rw [h_eq]
        exact isOpen_iInter_of_finite fun r =>
          isOpen_Ioo.preimage (EuclideanSpace.proj r).continuous
      let B_sub_open : Opens E := ⟨B_k k, hBk_open⟩
      have hB_sub_le : B_sub_open ≤ B_open := fun y hy r =>
        ⟨by linarith [(hy r).1, hδ_k_lt k], by linarith [(hy r).2, hδ_k_lt k]⟩
      let Kbox_k : Set E :=
        { y : E | ∀ r : Fin (m + 1), y r ∈ Icc (y₀ r - δ_k k) (y₀ r + δ_k k) }
      have hKbox_k_closed : IsClosed Kbox_k := by
        have h_eq : Kbox_k = ⋂ r : Fin (m + 1),
            (fun y : E => y r) ⁻¹' Icc (y₀ r - δ_k k) (y₀ r + δ_k k) := by
          ext y; simp [Kbox_k]
        rw [h_eq]
        exact isClosed_iInter fun r => isClosed_Icc.preimage (EuclideanSpace.proj r).continuous
      have hBk_sub_Kbox : (B_sub_open : Set E) ⊆ Kbox_k :=
        fun _ hy r => Ioo_subset_Icc_self (hy r)
      have hBk_cl_sub : closure (B_sub_open : Set E) ⊆ B :=
        (closure_minimal hBk_sub_Kbox hKbox_k_closed).trans
          fun _ hy r => ⟨by linarith [(hy r).1, hδ_k_lt k], by linarith [(hy r).2, hδ_k_lt k]⟩
      have hBk_compact : IsCompact (closure (B_sub_open : Set E)) :=
        hB_compact.of_isClosed_subset isClosed_closure (hBk_cl_sub.trans subset_closure)
      let a_k : ℝ := y₀ j - δ_k k
      let b_k : ℝ := y₀ j + δ_k k
      have hab_k : a_k < b_k := by linarith [hδ_k_pos k]
      let Q_k : Set (Fin m → ℝ) :=
        { z | ∀ s : Fin m, z s ∈ Ioo (y₀ (j.succAbove s) - δ_k k) (y₀ (j.succAbove s) + δ_k k) }
      have hQk_open : IsOpen Q_k := by
        have h_eq : Q_k = ⋂ s : Fin m,
            (fun z : Fin m → ℝ => z s) ⁻¹'
              Ioo (y₀ (j.succAbove s) - δ_k k) (y₀ (j.succAbove s) + δ_k k) := by
          ext z; simp [Q_k]
        rw [h_eq]
        exact isOpen_iInter_of_finite fun s => isOpen_Ioo.preimage (continuous_apply s)
      have hBk_eq : (B_sub_open : Set E) = eq_j ⁻¹' (Ioo a_k b_k ×ˢ Q_k) := by
        ext y
        simp only [B_sub_open, Opens.coe_mk, mem_preimage, mem_prod, mem_ofPred_eq,
          B_k, Q_k, a_k, b_k, eq_j, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp_symm,
          MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · intro hy; exact ⟨hy j, fun s => hy (j.succAbove s)⟩
        · rintro ⟨hyj, hys⟩ r
          by_cases hr : r = j
          · subst hr; exact hyj
          · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr; exact hys s
      have hw_slice := hasWeakLineDerivOn_slice_of_w1p hB_sub_le hBk_compact hBk_cl_sub hp w j
        hBk_eq hv_meas hv_ae hg_meas hg_ae
      have hbad_slice_null : ∀ᵐ z ∂(volume.restrict Q_k),
          volume { t ∈ Ioo a_k b_k | eq_j.symm (t, z) ∈ N_B_bad } = 0 := by
        let Bad_swap : Set ((Fin m → ℝ) × ℝ) :=
          { p ∈ Q_k ×ˢ Ioo a_k b_k | swapMap p ∈ N_B_bad }
        have hBad_swap_meas : MeasurableSet Bad_swap :=
          (hQk_open.measurableSet.prod isOpen_Ioo.measurableSet).inter
            (hmp_swap.measurable hN_B_bad_meas)
        have hpre_null : (volume.prod volume) (swapMap ⁻¹' N_B_bad) = 0 := by
          rwa [hmp_swap.measure_preimage hN_B_bad_meas.nullMeasurableSet]
        have hBad_swap_null : (volume.prod volume) Bad_swap = 0 :=
          measure_mono_null (fun _ hp => hp.2) hpre_null
        have hnull_prod := ae_restrict_of_ae (μ := volume) (s := Q_k)
          ((Measure.measure_prod_null hBad_swap_meas).mp hBad_swap_null)
        filter_upwards [ae_restrict_mem hQk_open.measurableSet, hnull_prod] with z hzQ hnull_z
        refine measure_mono_null (fun t ht => ?_) hnull_z
        exact ⟨⟨hzQ, ht.1⟩, ht.2⟩
      let GoodBad_swap : Set ((Fin m → ℝ) × ℝ) :=
        { p ∈ Q_k ×ˢ Ioo a_k b_k |
          swapMap p ∈ E₀ ∧ inner ℝ (g_w (swapMap p)) (EuclideanSpace.single j 1) ≠ 0 }
      have hinner_j_meas : Measurable (fun v : E => inner ℝ v (EuclideanSpace.single j 1)) :=
        (continuous_id.inner continuous_const).measurable
      have hGB_meas : MeasurableSet GoodBad_swap := by
        have hm1 : MeasurableSet (swapMap ⁻¹' E₀) := hmp_swap.measurable hE₀_meas
        have hm2 : Measurable (fun p : (Fin m → ℝ) × ℝ =>
            inner ℝ (g_w (swapMap p)) (EuclideanSpace.single j 1)) :=
          hinner_j_meas.comp (hg_meas.comp hmp_swap.measurable)
        exact (hQk_open.measurableSet.prod isOpen_Ioo.measurableSet).inter
          (hm1.inter ((measurableSet_singleton (0 : ℝ)).compl.preimage hm2))
      have hGB_null : (volume.prod volume) GoodBad_swap = 0 := by
        rw [Measure.measure_prod_null hGB_meas]
        have hae_z := (ae_restrict_iff' hQk_open.measurableSet).mp (hw_slice.and hbad_slice_null)
        filter_upwards [hae_z] with z hz
        by_cases hzQ : z ∈ Q_k
        · rcases hz hzQ with ⟨⟨hz_int, hz_weak⟩, hbad_z⟩
          obtain ⟨f_z, hf_cont, hf_ae⟩ := hz_weak.exists_continuousOn_ae_eq hz_int
          have hf_der := hz_weak.ae_hasDerivAt (hf_cont.mono Ioo_subset_Icc_self) hf_ae hab_k.le
          rw [uIoc_of_le hab_k.le] at hf_der
          let N_z₁ : Set ℝ := { t ∈ Ioo a_k b_k | eq_j.symm (t, z) ∈ N_B_bad }
          let N_z₂ : Set ℝ := { t ∈ Ioo a_k b_k | v_w (eq_j.symm (t, z)) ≠ f_z t }
          let N_z₃ : Set ℝ :=
            { t ∈ Ioo a_k b_k |
              ¬ HasDerivAt f_z (inner ℝ (g_w (eq_j.symm (t, z))) (EuclideanSpace.single j 1)) t }
          have hNz₂_null : volume N_z₂ = 0 := by
            obtain ⟨M, hM_sub, hM_meas, hM_null⟩ :=
              exists_measurable_superset_of_null (ae_iff.mp hf_ae)
            have hIM_null : volume (Ioo a_k b_k ∩ M) = 0 := by
              rw [inter_comm, ← Measure.restrict_apply hM_meas]
              exact hM_null
            have hsub : N_z₂ ⊆ Ioo a_k b_k ∩ M := fun t ht => ⟨ht.1, hM_sub ht.2⟩
            exact measure_mono_null hsub hIM_null
          have hNz₃_null : volume N_z₃ = 0 := by
            rw [ae_iff] at hf_der
            have hsub_z₃ : N_z₃ ⊆ { t | ¬ (t ∈ Ioc a_k b_k → HasDerivAt f_z
                (inner ℝ (g_w (eq_j.symm (t, z))) (EuclideanSpace.single j 1)) t) } :=
              fun t ht h => ht.2 (h (Ioo_subset_Ioc_self ht.1))
            exact measure_mono_null hsub_z₃ hf_der
          let M_z : Set ℝ := N_z₁ ∪ N_z₂ ∪ N_z₃
          have hMz_null : volume M_z = 0 := by
            rw [← nonpos_iff_eq_zero]
            refine (measure_union_le _ _).trans ?_
            rw [hNz₃_null, add_zero]
            refine (measure_union_le _ _).trans ?_
            rw [hbad_z, hNz₂_null, add_zero]
          let S_z : Set ℝ := { t ∈ Ioo a_k b_k | eq_j.symm (t, z) ∈ E₀ ∧ t ∉ M_z }
          have hSz_const : ∀ t ∈ S_z, f_z t = v (z s_i) := by
            intro t ⟨htI, htE₀, htMz⟩
            have ht_nbad : eq_j.symm (t, z) ∉ N_B_bad := fun h => htMz (Or.inl (Or.inl ⟨htI, h⟩))
            have ht_eq : v_w (eq_j.symm (t, z)) = f_z t := by
              by_contra hne
              exact htMz (Or.inl (Or.inr ⟨htI, hne⟩))
            have hi_coord : (eq_j.symm (t, z)) i = z s_i := by
              dsimp [eq_j]
              rw [← hs_i]
              simp [Fin.insertNth_apply_succAbove]
            rw [← ht_eq, hv_const_E₀ (eq_j.symm (t, z)) ⟨htE₀, ht_nbad⟩, hi_coord]
          have hS_iso_null := measure_isolatedPoints_eq_zero S_z
          have hsub_null : Prod.mk z ⁻¹' GoodBad_swap ⊆ M_z ∪
              { t ∈ S_z | ∃ p q : ℚ, (p : ℝ) < t ∧ t < q ∧
                ∀ s ∈ S_z, (p : ℝ) < s → s < q → s = t } := by
            intro t ⟨⟨_, htI⟩, htE₀, htg⟩
            by_cases htMz : t ∈ M_z
            · exact Or.inl htMz
            · refine Or.inr ⟨⟨htI, htE₀, htMz⟩, ?_⟩
              by_contra hniso
              have hder : HasDerivAt f_z
                  (inner ℝ (g_w (eq_j.symm (t, z))) (EuclideanSpace.single j 1)) t := by
                by_contra hnd
                exact htMz (Or.inr ⟨htI, hnd⟩)
              exact htg (deriv_eq_zero_of_constOn_of_not_isolated (S := S_z) ⟨htI, htE₀, htMz⟩
                hSz_const hder hniso)
          have hU_null : volume (M_z ∪
              { t ∈ S_z | ∃ p q : ℚ, (p : ℝ) < t ∧ t < q ∧
                ∀ s ∈ S_z, (p : ℝ) < s → s < q → s = t }) = 0 := by
            rw [← nonpos_iff_eq_zero]
            refine (measure_union_le _ _).trans ?_
            rw [hMz_null, hS_iso_null, add_zero]
          exact measure_mono_null hsub_null hU_null
        · have hempty : Prod.mk z ⁻¹' GoodBad_swap = ∅ := by
            ext t; simp [GoodBad_swap, hzQ]
          rw [hempty, measure_empty]
          rfl
      have hpre_eq : swapMap ⁻¹' { y ∈ B_k k | y ∈ E₀ ∧
          inner ℝ (g_w y) (EuclideanSpace.single j 1) ≠ 0 } = GoodBad_swap := by
        ext ⟨z, t⟩
        have hmem_iff : swapMap (z, t) ∈ B_k k ↔ (z, t) ∈ Q_k ×ˢ Ioo a_k b_k := by
          have hmem' : eq_j.symm (t, z) ∈ (B_sub_open : Set E) ↔ (t, z) ∈ Ioo a_k b_k ×ˢ Q_k := by
            rw [hBk_eq]; simp
          simpa [swapMap, B_sub_open, and_comm] using hmem'
        simp only [mem_preimage, mem_ofPred_eq, GoodBad_swap, mem_prod]
        constructor
        · rintro ⟨hB, hE, hg⟩
          exact ⟨(hmem_iff.mp hB), hE, hg⟩
        · rintro ⟨hQ, hE, hg⟩
          exact ⟨hmem_iff.mpr hQ, hE, hg⟩
      have hmeas_set : MeasurableSet { y ∈ B_k k | y ∈ E₀ ∧
          inner ℝ (g_w y) (EuclideanSpace.single j 1) ≠ 0 } :=
        hBk_open.measurableSet.inter (hE₀_meas.inter
          ((measurableSet_singleton (0 : ℝ)).compl.preimage (hinner_j_meas.comp hg_meas)))
      rw [← hmp_swap.measure_preimage hmeas_set.nullMeasurableSet, hpre_eq]
      exact hGB_null
    let M_tang : Set E := ⋃ j : Fin (m + 1), ⋃ (_ : j ≠ i),
      { y ∈ E₀ | inner ℝ (g_w y) (EuclideanSpace.single j 1) ≠ 0 }
    have hM_tang_null' : volume M_tang = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun hji => hM_tang_null j hji
    let N_B : Set E := M_tang ∪ (B ∩ N_grad) ∪ N_B_bad
    have hN_B_sub : N_B ⊆ B := by
      rintro y ((hy | hy) | hy)
      · rcases mem_iUnion.mp hy with ⟨_, hj⟩
        rcases mem_iUnion.mp hj with ⟨_, hyE₀, _⟩
        exact hyE₀.1
      · exact hy.1
      · rcases hy with hy | hy
        · exact hy.1
        · exact hy.1
    have hN_B_null : volume N_B = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine (measure_union_le _ _).trans ?_
      rw [hN_B_bad_null, add_zero]
      refine (measure_union_le _ _).trans ?_
      rw [hM_tang_null', zero_add]
      exact (measure_mono_null inter_subset_right hN_grad_null).le
    have hΨ_img_null : volume (Ψ '' N_B) = 0 := by
      have hH_null : μH[(m + 1 : ℕ)] N_B = 0 := by
        have hvol := EuclideanSpace.volume_eq_smul_hausdorffMeasure (m + 1)
        have hc0 : volume (Metric.ball (0 : E) 1) / 2 ^ (m + 1) ≠ 0 :=
          EuclideanSpace.volume_ball_div_two_pow_ne_zero (m + 1)
        have hmul : (volume (Metric.ball (0 : E) 1) / 2 ^ (m + 1)) * μH[(m + 1 : ℕ)] N_B = 0 := by
          have h1 := congrArg (fun μ : Measure E => μ N_B) hvol
          rw [_root_.smul_apply, smul_eq_mul] at h1
          rw [← h1, hN_B_null]
        exact (_root_.mul_eq_zero.mp hmul).resolve_left hc0
      have hH_img : μH[(m + 1 : ℕ)] (Ψ '' N_B) = 0 := by
        have hle := (hΨ_lip.mono hN_B_sub).hausdorffMeasure_image_le
          (Nat.cast_nonneg (m + 1))
        rw [hH_null, mul_zero] at hle
        exact nonpos_iff_eq_zero.mp hle
      rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure (m + 1), _root_.smul_apply, smul_eq_mul,
        hH_img, mul_zero]
    refine ⟨V, hV_open, hx₀_V, measure_mono_null ?_ hΨ_img_null⟩
    intro x ⟨⟨hx_bad, hxK, hxND⟩, hxV⟩
    let y : E := Φ x
    have hyB : y ∈ B := hxV.2
    have hyΨ : Ψ y = x := φ.left_inv hxV.1
    have hyE₀ : y ∈ E₀ := ⟨hyB, by change Ψ y ∈ K; rwa [hyΨ]⟩
    refine ⟨y, ?_, hyΨ⟩
    by_contra hyNB
    have hy_ntang : y ∉ M_tang := fun h => hyNB (Or.inl (Or.inl h))
    have hy_ngrad : y ∉ B ∩ N_grad := fun h => hyNB (Or.inl (Or.inr h))
    have hgrad_eq : g_w y = (fderiv ℝ Ψ y).adjoint (W1p.gradient u x) := by
      rw [← hyΨ]
      by_contra hne
      exact hy_ngrad ⟨hyB, hN_grad_sub ⟨hyB, hne⟩⟩
    have hxW : x ∈ W := by
      have := (hB_sub_O hyB).2.2
      rwa [hyΨ] at this
    have hcomp_adj : (fderiv ℝ Φ x).adjoint ((fderiv ℝ Ψ y).adjoint (W1p.gradient u x)) =
        W1p.gradient u x := by
      rw [← sub_eq_zero]
      have hsq : ‖(fderiv ℝ Φ x).adjoint ((fderiv ℝ Ψ y).adjoint (W1p.gradient u x)) -
          W1p.gradient u x‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, sub_eq_zero]
        have hall : ∀ z : E,
            inner ℝ ((fderiv ℝ Φ x).adjoint ((fderiv ℝ Ψ y).adjoint (W1p.gradient u x))) z =
              inner ℝ (W1p.gradient u x) z := fun z => by
          rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
          have hL_eq : L_equiv (Ψ y) (hB_sub_O hyB).2.2 = L_equiv x hxW := by
            have hfun : ∀ (a b : E) (ha : a ∈ W) (hb : b ∈ W),
                a = b → L_equiv a ha = L_equiv b hb := by
              rintro a _ ha hb rfl; rfl
            exact hfun (Ψ y) x (hB_sub_O hyB).2.2 hxW hyΨ
          have hfd_Ψ : fderiv ℝ Ψ y = ((L_equiv x hxW).symm : E →L[ℝ] E) := by
            rw [(hΨ_hasFDeriv y (hB_sub_O hyB)).fderiv, hL_eq]
          have hfd_Φ : fderiv ℝ Φ x = (L_equiv x hxW : E →L[ℝ] E) := (hΦ_equiv x hxW).fderiv
          rw [hfd_Ψ, hfd_Φ]
          simp
        exact hall _
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hgrad_u_eq : W1p.gradient u x = (fderiv ℝ Φ x).adjoint (g_w y) := by
      rw [hgrad_eq, hcomp_adj]
    have hξ : ∀ j : Fin (m + 1), j ≠ i →
        inner ℝ (g_w y) (EuclideanSpace.single j 1) = 0 := by
      intro j hji
      by_contra hne
      exact hy_ntang (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, hyE₀, hne⟩⟩)
    have hgrad_col : W1p.gradient u x = (g_w y i) • _root_.gradient θ x := by
      rw [hgrad_u_eq, adjoint_smul_single_eq_gradient (hg.differentiable one_ne_zero x) i
        (hΦ_fderiv x) (g_w y) hξ]
      have hgr_eq : _root_.gradient g x = _root_.gradient θ x := by
        simp only [_root_.gradient, (hK_eq x ⟨hxK, hxND⟩).2]
      rw [hgr_eq]
    exact hx_bad.2 (tangentialGradPart_eq_zero_of_eq_smul hgrad_col)
  let ι := { x₀ : E // x₀ ∈ (K \ N_D) ∩ regularPhaseSet (Ω : Set _) θ }
  let Vcov : ι → Set E := fun x₀ => (hlocal x₀.1 x₀.2).choose
  have hVcov_open : ∀ x₀ : ι, IsOpen (Vcov x₀) := fun x₀ => (hlocal x₀.1 x₀.2).choose_spec.1
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable Vcov hVcov_open
  have hbad_ND : volume (bad ∩ (K \ N_D)) = 0 := by
    have hsub : bad ∩ (K \ N_D) ⊆ ⋃ x₀ ∈ T, (bad ∩ (K \ N_D) ∩ Vcov x₀) := by
      intro x ⟨hx_bad, hxKND⟩
      have hx_in : x ∈ ⋃ x₀ : ι, Vcov x₀ :=
        mem_iUnion.mpr ⟨⟨x, hxKND, hx_bad.1⟩, (hlocal x ⟨hxKND, hx_bad.1⟩).choose_spec.2.1⟩
      rw [← hT_eq] at hx_in
      obtain ⟨x₀, hx₀T, hxV⟩ := mem_iUnion₂.mp hx_in
      exact mem_iUnion₂.mpr ⟨x₀, hx₀T, ⟨hx_bad, hxKND⟩, hxV⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hT_cnt).mpr fun x₀ _ =>
      (hlocal x₀.1 x₀.2).choose_spec.2.2)
  have hbad_K_null : volume ((bad ∩ (K \ N_D)) ∪ N_D) = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (measure_union_le _ _).trans ?_
    rw [hbad_ND, hN_D_null, add_zero]
  refine measure_mono_null (fun x hx => ?_) hbad_K_null
  by_cases hxN : x ∈ N_D
  · exact Or.inr hxN
  · exact Or.inl ⟨⟨hx.1.2, hx.2⟩, hx.1.1, hxN⟩

/-- If $u \in W^{1,p}(\Omega)$ ($1 \le p < \infty$) agrees a.e. in $\Omega$ with $v \circ \theta$
for an arbitrary scalar profile $v : \mathbb{R} \to \mathbb{R}$ and a Lipschitz phase $\theta$ on
$\Omega$, then $\nabla u(x)$ is collinear with $\nabla\theta(x)$ almost everywhere on
$R_\theta = \{x \in \Omega : \nabla\theta(x) \neq 0\}$. -/
theorem ae_gradient_eq_smul_of_eq_comp_phase {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p)
    {v : ℝ → ℝ}
    (huv : (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x => v (θ x)) :
    ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ᵐ x ∂volume.restrict (regularPhaseSet (Ω : Set _) θ),
        W1p.gradient u x = c x • _root_.gradient θ x := by
  cases n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    have hR : regularPhaseSet (Ω : Set (EuclideanSpace ℝ (Fin 0))) θ = ∅ := by
      ext x
      simp [mem_regularPhaseSet_iff, Subsingleton.eq_zero (_root_.gradient θ x)]
    rw [hR, Measure.restrict_empty]
    simp
  | succ m =>
    let E := EuclideanSpace ℝ (Fin (m + 1))
    let bad : Set E :=
      { x ∈ regularPhaseSet (Ω : Set E) θ | tangentialGradPart θ (W1p.gradient u) x ≠ 0 }
    have hbad_null : volume bad = 0 := by
      let U : ℕ → Set E := fun k => (Ω : Set E) ∩ Metric.ball 0 ((k : ℝ) + 1)
      have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k => Ω.isOpen.inter Metric.isOpen_ball
      have hUΩ : ∀ k : ℕ, U k ⊆ (Ω : Set E) := fun _ => inter_subset_left
      have hU_fin : ∀ k : ℕ, volume (U k) < ∞ := fun k =>
        (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
      have hΩ_union : (Ω : Set E) ⊆ ⋃ k : ℕ, U k := by
        intro x hxΩ
        obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
        refine mem_iUnion.mpr ⟨k, hxΩ, ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      suffices hU_bad : ∀ k : ℕ, volume (bad ∩ U k) = 0 by
        refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hU_bad)
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hΩ_union hx.1.1)
        exact mem_iUnion.mpr ⟨k, hx, hk⟩
      intro k
      have hθ_meas : AEStronglyMeasurable θ (volume.restrict (U k)) :=
        (hθ.continuousOn.mono (hUΩ k)).aestronglyMeasurable (hU_open k).measurableSet
      have hθ_diff : ∀ᵐ x ∂volume.restrict (U k), DifferentiableAt ℝ θ x := by
        have hloc := hθ.ae_differentiableWithinAt_of_mem (μ := volume)
        filter_upwards [ae_restrict_mem (hU_open k).measurableSet,
          ae_restrict_of_ae hloc] with x hxU hdiff
        exact (hdiff (hUΩ k hxU)).differentiableAt (Ω.isOpen.mem_nhds (hUΩ k hxU))
      have hθ_ess : ∀ x ∈ U k, x ∈ TauCeti.essentialInterior volume (U k) := fun x hxU =>
        (hU_open k).isDensityOpen.subset_essentialInterior hxU
      have hθ_approx : ∀ᵐ x ∂volume.restrict (U k), ∃ L, HasApproxDiffAtOn θ (U k) x L := by
        filter_upwards [ae_restrict_mem (hU_open k).measurableSet, hθ_diff] with x hxU hdiff
        exact ⟨fderiv ℝ θ x, hdiff.hasFDerivAt.hasApproxDiffAtOn (hθ_ess x hxU)⟩
      have hθ_deriv_eq : ∀ᵐ x ∂volume.restrict (U k), approxDeriv θ (U k) x = fderiv ℝ θ x := by
        filter_upwards [ae_restrict_mem (hU_open k).measurableSet, hθ_diff] with x hxU hdiff
        exact hdiff.hasFDerivAt.approxDeriv_eq (hU_open k).nullMeasurableSet hθ_meas
          (hθ_ess x hxU)
      have hND_pre : volume { x ∈ U k | approxDeriv θ (U k) x ≠ fderiv ℝ θ x } = 0 := by
        rw [ae_iff] at hθ_deriv_eq
        obtain ⟨M, hM_sub, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hθ_deriv_eq
        have hUM_null : volume (U k ∩ M) = 0 := by
          rw [inter_comm, ← Measure.restrict_apply hM_meas]
          exact hM_null
        have hsub : { x ∈ U k | approxDeriv θ (U k) x ≠ fderiv ℝ θ x } ⊆ U k ∩ M :=
          fun x hx => ⟨hx.1, hM_sub hx.2⟩
        exact measure_mono_null hsub hUM_null
      obtain ⟨N_D, hN_D_sub, hN_D_meas, hN_D_null⟩ := exists_measurable_superset_of_null hND_pre
      have huv_pre : volume { x ∈ (Ω : Set E) | W1p.value u x ≠ v (θ x) } = 0 := by
        rw [EventuallyEq, ae_iff] at huv
        obtain ⟨M, hM_sub, hM_meas, hM_null⟩ := exists_measurable_superset_of_null huv
        have hΩM_null : volume ((Ω : Set E) ∩ M) = 0 := by
          rw [inter_comm, ← Measure.restrict_apply hM_meas]
          exact hM_null
        have hsub : { x ∈ (Ω : Set E) | W1p.value u x ≠ v (θ x) } ⊆ (Ω : Set E) ∩ M :=
          fun x hx => ⟨hx.1, hM_sub hx.2⟩
        exact measure_mono_null hsub hΩM_null
      obtain ⟨N_uv, hN_uv_sub, hN_uv_meas, hN_uv_null⟩ := exists_measurable_superset_of_null huv_pre
      have huv_on : ∀ x ∈ (Ω : Set E) \ N_uv, W1p.value u x = v (θ x) := fun x ⟨hxΩ, hxN⟩ => by
        by_contra hne
        exact hxN (hN_uv_sub ⟨hxΩ, hne⟩)
      have hbad_lt : ∀ r : ℕ, volume (bad ∩ U k) < (1 : ℝ≥0∞) / ((r : ℝ≥0∞) + 1) := by
        intro r
        have hη : (0 : ℝ≥0∞) < 1 / ((r : ℝ≥0∞) + 1) :=
          ENNReal.div_pos one_ne_zero (by simp)
        obtain ⟨K, hKU, hK_comp, hK_vol, g, hg_cd, hg_eq, hg_fd⟩ :=
          MeasureTheory.exists_isCompact_contDiff_eqOn_of_ae_hasApproxDiffAtOn (hU_open k)
            (hU_fin k) hθ_meas hθ_approx hη
        have hK_eq : ∀ x ∈ K \ N_D, g x = θ x ∧ fderiv ℝ g x = fderiv ℝ θ x :=
          fun x ⟨hxK, hxN⟩ => by
            refine ⟨hg_eq hxK, ?_⟩
            rw [hg_fd x hxK]
            by_contra hne
            exact hxN (hN_D_sub ⟨hKU hxK, hne⟩)
        have hbad_K : volume { x ∈ K ∩ regularPhaseSet (Ω : Set E) θ |
            tangentialGradPart θ (W1p.gradient u) x ≠ 0 } = 0 :=
          ae_tangentialGradPart_eq_zero_on_compact_diff (hU_open k) (hUΩ k) hg_cd hK_comp hKU
            hN_D_meas hN_D_null hN_uv_meas hN_uv_null hK_eq hp u huv_on
        calc
          volume (bad ∩ U k) ≤ volume ((bad ∩ K) ∪ (U k \ K)) := by
            refine measure_mono fun x ⟨hx_bad, hxU⟩ => ?_
            by_cases hxK : x ∈ K
            · exact Or.inl ⟨hx_bad, hxK⟩
            · exact Or.inr ⟨hxU, hxK⟩
          _ ≤ volume (bad ∩ K) + volume (U k \ K) := measure_union_le _ _
          _ = volume (U k \ K) := by
            have h1 : bad ∩ K = { x ∈ K ∩ regularPhaseSet (Ω : Set E) θ |
                tangentialGradPart θ (W1p.gradient u) x ≠ 0 } := by
              ext x
              constructor
              · rintro ⟨⟨hxR, hxt⟩, hxK⟩; exact ⟨⟨hxK, hxR⟩, hxt⟩
              · rintro ⟨⟨hxK, hxR⟩, hxt⟩; exact ⟨⟨hxR, hxt⟩, hxK⟩
            rw [h1, hbad_K, zero_add]
          _ < 1 / ((r : ℝ≥0∞) + 1) := hK_vol
      rw [← nonpos_iff_eq_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      rw [zero_add]
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
      refine (hbad_lt r).le.trans ?_
      have h1 : (1 : ℝ≥0∞) / ((r : ℝ≥0∞) + 1) = ENNReal.ofReal (1 / ((r : ℝ) + 1)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_add (Nat.cast_nonneg r) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [h1, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hr.le
    refine ⟨fun x => inner ℝ (W1p.gradient u x) (phaseUnitNormal θ x) / ‖_root_.gradient θ x‖, ?_⟩
    have hae_R : ∀ᵐ x ∂volume, x ∈ regularPhaseSet (Ω : Set E) θ →
        tangentialGradPart θ (W1p.gradient u) x = 0 := by
      have hle : { x : E | ¬ (x ∈ regularPhaseSet (Ω : Set E) θ →
          tangentialGradPart θ (W1p.gradient u) x = 0) } ⊆ bad := by
        intro x hx
        push Not at hx
        exact hx
      rw [ae_iff]
      exact measure_mono_null hle hbad_null
    have hR_meas : MeasurableSet (regularPhaseSet (Ω : Set E) θ) := by
      rw [regularPhaseSet_def]
      exact Ω.isOpen.measurableSet.inter
        ((TauCeti.measurable_gradient θ) (measurableSet_singleton 0).compl)
    filter_upwards [ae_restrict_mem hR_meas, ae_restrict_of_ae hae_R] with x hxR htan
    exact exists_smul_of_tangentialGradPart_eq_zero (htan hxR)

/-- Almost-everywhere collinearity of $\nabla u$ with $\nabla\theta$ on $R_\theta$ for every
fibered competitor $u \in \mathcal{A}_{E,F}^{\mathrm{fib}}(\Omega;\theta)$ when $\theta$ is
Lipschitz on $\overline{\Omega}$. -/
theorem ae_gradient_eq_smul_of_mem_fibered {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {E F : Set (EuclideanSpace ℝ (Fin n))}
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : u ∈ FiberedKernelClass Ω θ E F) :
    ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ᵐ x ∂volume.restrict (regularPhaseSet (Ω : Set _) θ),
        W1p.gradient u x = c x • _root_.gradient θ x := by
  rcases (mem_fiberedKernelClass_iff.mp hu).2 with ⟨v, huv⟩
  exact ae_gradient_eq_smul_of_eq_comp_phase (hθ.mono subset_closure) (by norm_num) u huv

end MainTheorems

end Papers.arxiv_2604_11448

