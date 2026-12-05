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

public import Papers.arxiv_2604_11448.Reduced1D

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Coarea.Integral

/-!
# Structural Properties of the One-Dimensional Reduced Capacity Problem

Additional structural results for the reduced variational problem associated with a fixed phase
$\theta : \mathbb{R}^n \to \mathbb{R}$, covering the coarea pushforward decomposition
$A_{p,\theta}(t) = w_\theta(t)\,\rho_\theta(t)$, series additivity of reduced resistance and
component-wise additivity of the energy weight, continuity and monotonicity in the level
parameters, invariance under strictly increasing Lipschitz reparametrizations of the phase, and
the sharp comparison with the linear profile.

## Main declarations

- `fiberPushforwardMeasure`, `fiberAverageGradPow`, `energyWeight_eq_pushforwardWeight_mul`:
  decomposition $A_{p,\theta}(t) = w_\theta(t)\,\rho_\theta(t)$ into the coarea pushforward weight
  and the fiberwise average of $|\nabla\theta|^p$.
- `reducedResistance_add`, `energyWeight_eq_sum_components`: series composition law for reduced
  resistance and parallel additivity of the energy weight over disjoint fiber components.
- `continuousOn_reducedResistance`, `continuousOn_reducedCapacity`,
  `continuousOn_reducedResistance_toReal`, `continuousOn_reducedCapacity_toReal`,
  `reducedResistance_mono_right`, `reducedCapacity_anti_right`, `reducedResistance_mono_left`,
  `reducedCapacity_anti_left`, `reducedResistance_strictMono_right`,
  `reducedCapacity_strictAnti_right`, `reducedResistance_strictMono_left`,
  `reducedCapacity_strictAnti_left`: continuity and monotonicity with respect to the levels.
- `energyWeight_comp_strictMono`, `reducedResistance_comp_strictMono`,
  `reducedCapacity_comp_strictMono`: invariance under strictly increasing Lipschitz phase
  reparametrizations.
- `reducedEnergy_linearProfile_eq`, `reducedCapacity_le_reducedEnergy_linearProfile`,
  `reducedCapacity_eq_reducedEnergy_linearProfile_iff`, `reducedResistance_pos_of_lipschitz`,
  `optimalProfile_isW11On_and_minimizes_of_lt_top`: sharp comparison with $v_{\mathrm{lin}}$,
  positivity of $R_{p,\theta}(a,b)$ on bounded Lipschitz domains, and optimality of $v_*$ from
  $R_{p,\theta}(a,b) < \infty$ alone.

## Source correspondence

- `00_intro_capacidad_fase.tex` (Theorem 1.1).
- `20_reduccion_1d_capacidad.tex` (Remark 3.7, Remark 3.8, Corollary 3.9, Lemma 3.10,
  Proposition 3.12).
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter TopologicalSpace TauCeti

section PushforwardDecomposition

variable {n : ℕ}

/-- The normalized fiberwise coarea measure
$\mu_t = w_\theta(t)^{-1} |\nabla\theta|^{-1}\,\mathcal{H}^{n-1}|_{\Sigma_t \cap \Omega}$. -/
@[expose] noncomputable def fiberPushforwardMeasure (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (pushforwardWeight Ω θ t)⁻¹ •
    (μHE[n - 1].restrict (levelFiber Ω θ t)).withDensity
      (fun x => (ENNReal.ofReal ‖_root_.gradient θ x‖)⁻¹)

theorem fiberPushforwardMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    fiberPushforwardMeasure Ω θ t =
      (pushforwardWeight Ω θ t)⁻¹ •
        (μHE[n - 1].restrict (levelFiber Ω θ t)).withDensity
          (fun x => (ENNReal.ofReal ‖_root_.gradient θ x‖)⁻¹) :=
  rfl

/-- The fiberwise average
$\rho_\theta(t) = \int_{\Sigma_t \cap \Omega} |\nabla\theta(x)|^p\,\mathrm{d}\mu_t(x)$
with respect to the normalized coarea measure $\mu_t$. -/
@[expose] noncomputable def fiberAverageGradPow (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖_root_.gradient θ x‖ ^ p) ∂(fiberPushforwardMeasure Ω θ t)

theorem fiberAverageGradPow_def (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    fiberAverageGradPow p Ω θ t =
      ∫⁻ x, ENNReal.ofReal (‖_root_.gradient θ x‖ ^ p) ∂(fiberPushforwardMeasure Ω θ t) :=
  rfl

/-- When $0 < w_\theta(t) < \infty$, the normalized coarea measure $\mu_t$ has total mass $1$. -/
theorem fiberPushforwardMeasure_univ {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (hw_pos : 0 < pushforwardWeight Ω θ t) (hw_top : pushforwardWeight Ω θ t < ⊤) :
    fiberPushforwardMeasure Ω θ t univ = 1 := by
  rw [fiberPushforwardMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← pushforwardWeight_def,
    ENNReal.inv_mul_cancel hw_pos.ne' hw_top.ne]

/-- **Coarea pushforward versus energy weight** (`\label{rem:pushforward-vs-peso-energetico}`,
`\eqref{eq:Ap-como-w-rho}`): whenever $0 < w_\theta(t) < \infty$, the energy weight factors as
$A_{p,\theta}(t) = w_\theta(t)\,\rho_\theta(t)$. -/
theorem energyWeight_eq_pushforwardWeight_mul {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    (hw_pos : 0 < pushforwardWeight Ω θ t) (hw_top : pushforwardWeight Ω θ t < ⊤) :
    energyWeight p Ω θ t = pushforwardWeight Ω θ t * fiberAverageGradPow p Ω θ t := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hmeas_inv : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      (ENNReal.ofReal ‖_root_.gradient θ x‖)⁻¹) :=
    ((TauCeti.measurable_gradient θ).norm.ennreal_ofReal).inv
  have havg : fiberAverageGradPow p Ω θ t =
      (pushforwardWeight Ω θ t)⁻¹ * energyWeight p Ω θ t := by
    rw [fiberAverageGradPow_def, fiberPushforwardMeasure_def, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ hmeas_inv
        ((TauCeti.measurable_gradient θ).norm.pow_const p).ennreal_ofReal,
      energyWeight_def]
    refine congrArg ((pushforwardWeight Ω θ t)⁻¹ * ·) (lintegral_congr fun x => ?_)
    by_cases hgx : ‖_root_.gradient θ x‖ = 0
    · simp [hgx, Real.zero_rpow hp_pos.ne', Real.zero_rpow hp1_pos.ne']
    · have hgx_pos : 0 < ‖_root_.gradient θ x‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgx)
      dsimp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_inv_of_pos hgx_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hgx_pos.le)]
      congr 1
      calc
        ‖_root_.gradient θ x‖⁻¹ * ‖_root_.gradient θ x‖ ^ p
          = ‖_root_.gradient θ x‖ ^ (-1 : ℝ) * ‖_root_.gradient θ x‖ ^ p := by
              rw [Real.rpow_neg_one]
        _ = ‖_root_.gradient θ x‖ ^ (-1 + p) :=
              (Real.rpow_add hgx_pos (-1) p).symm
        _ = ‖_root_.gradient θ x‖ ^ (p - 1) := by congr 1; ring
  rw [havg, ← mul_assoc, ENNReal.mul_inv_cancel hw_pos.ne' hw_top.ne, one_mul]

end PushforwardDecomposition

section SeriesAndParallelLaws

variable {n : ℕ}

/-- **Series law for reduced resistance** (`\label{rem:ley-serie-paralelo}`,
`\eqref{eq:ley-serie-resistencia}`): for every $a < c < b$,
$R_{p,\theta}(a, b) = R_{p,\theta}(a, c) + R_{p,\theta}(c, b)$. -/
theorem reducedResistance_add (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    reducedResistance p Ω θ a b =
      reducedResistance p Ω θ a c + reducedResistance p Ω θ c b := by
  rw [reducedResistance_def, reducedResistance_def, reducedResistance_def]
  have hae : (Ioo a c ∪ Ioo c b : Set ℝ) =ᵐ[volume] Ioo a b := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := volume))
      rw [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioo, mem_Ioo] at hx
      rcases hx with ⟨hx1 | hx2, hnot⟩
      · exact hnot ⟨hx1.1, hx1.2.trans hcb⟩
      · exact hnot ⟨hac.trans hx2.1, hx2.2⟩
    · refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton : volume {c} = 0)
      rw [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioo, mem_Ioo] at hx
      rw [mem_singleton_iff]
      by_contra hxc
      rcases lt_trichotomy x c with hlt | heq | hgt
      · exact hx.2 (Or.inl ⟨hx.1.1, hlt⟩)
      · exact hxc heq
      · exact hx.2 (Or.inr ⟨hgt, hx.1.2⟩)
  have hdisj : Disjoint (Ioo a c) (Ioo c b) :=
    disjoint_left.mpr fun _ hx1 hx2 => by linarith [hx1.2, hx2.1]
  rw [← setLIntegral_congr hae, lintegral_union measurableSet_Ioo hdisj]

/-- **Component-wise additivity of the energy weight** (`\label{rem:ley-serie-paralelo}`,
`\eqref{eq:suma-componentes-peso}`): if the fiber $\Sigma_t \cap \Omega$ decomposes as a finite
disjoint union $\bigsqcup_{j \in s} \Sigma_t^j$ of measurable sets, then $A_{p,\theta}(t)$ is the
sum of the corresponding fiber integrals. -/
theorem energyWeight_eq_sum_components {ι : Type*} (s : Finset ι)
    (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (S : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hS_meas : ∀ j ∈ s, MeasurableSet (S j))
    (hS_disj : (s : Set ι).PairwiseDisjoint S)
    (hS_union : levelFiber Ω θ t = ⋃ j ∈ s, S j) :
    energyWeight p Ω θ t =
      ∑ j ∈ s, ∫⁻ x in S j, ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] := by
  rw [energyWeight_def, hS_union, lintegral_biUnion_finset hS_disj hS_meas]

end SeriesAndParallelLaws

section ContinuityAndMonotonicity

variable {n : ℕ}

private lemma aemeasurable_resistanceWeight {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) :
    AEMeasurable (fun t : ℝ => (energyWeight p Ω θ t) ^ (-(1 / (p - 1)))) volume := by
  have heq : energyWeight p Ω θ = fun t =>
      ∫⁻ x in regularPhaseSet Ω θ ∩ θ ⁻¹' {t},
        ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] := by
    ext t
    rw [energyWeight_def]
    have hp1 : p - 1 ≠ 0 := by linarith
    have hreg_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0} :=
      (measurableSet_singleton 0).compl.preimage (TauCeti.measurable_gradient θ)
    let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := μHE[n - 1].restrict (levelFiber Ω θ t)
    have hsplit := lintegral_add_compl
      (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)))
      hreg_meas (μ := μ₀)
    have hcompl_zero :
        ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0}ᶜ,
          ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μ₀ = 0 := by
      refine setLIntegral_eq_zero hreg_meas.compl fun x hx => ?_
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_not] at hx
      simp [hx, Real.zero_rpow hp1]
    have hset_eq : {x : EuclideanSpace ℝ (Fin n) | _root_.gradient θ x ≠ 0} ∩ levelFiber Ω θ t =
        regularPhaseSet Ω θ ∩ θ ⁻¹' {t} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_levelFiber_iff, mem_regularPhaseSet_iff,
        mem_preimage, mem_singleton_iff]
      tauto
    rw [hcompl_zero, add_zero, Measure.restrict_restrict hreg_meas, hset_eq] at hsplit
    exact hsplit.symm
  have hR_meas : MeasurableSet (regularPhaseSet Ω θ) := by
    rw [regularPhaseSet_def]
    exact hΩ.inter ((measurableSet_singleton 0).compl.preimage (TauCeti.measurable_gradient θ))
  have hd : ∀ x ∈ regularPhaseSet Ω θ,
      HasFDerivWithinAt θ (fderiv ℝ θ x) (regularPhaseSet Ω θ) x := by
    intro x hx
    have hne : fderiv ℝ θ x ≠ 0 := by
      intro h0
      exact (mem_regularPhaseSet_iff.mp hx).2 (by simp [_root_.gradient, h0])
    have hdiff : DifferentiableAt ℝ θ x := by
      by_contra hnd
      exact hne (fderiv_zero_of_not_differentiableAt hnd)
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1))) :=
    ((TauCeti.measurable_gradient θ).norm.pow_const (p - 1)).ennreal_ofReal
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - Module.finrank ℝ ℝ = n - 1 := by
    simp
  have hA_meas : AEMeasurable (energyWeight p Ω θ) volume := by
    rw [heq]
    simpa [hdim] using
      aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt volume hR_meas.nullMeasurableSet hd hg
  exact hA_meas.pow_const _

private lemma reducedResistance_pos_of_ae_lt_top {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b)
    (hA_top : ∀ᵐ t ∂volume.restrict (Ioo a b), energyWeight p Ω θ t < ⊤) :
    0 < reducedResistance p Ω θ a b := by
  have hp1_neg : -(1 / (p - 1)) < 0 := by linarith [one_div_pos.mpr (by linarith : 0 < p - 1)]
  rw [pos_iff_ne_zero, reducedResistance_def]
  intro h0
  have hB_meas : AEMeasurable
      (fun t : ℝ => (energyWeight p Ω θ t) ^ (-(1 / (p - 1)))) (volume.restrict (Ioo a b)) :=
    (aemeasurable_resistanceWeight hp hΩ θ).restrict
  have hae0 := (lintegral_eq_zero_iff' hB_meas).mp h0
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
    filter_upwards [hA_top, hae0] with t htA htB
    by_cases hA0 : energyWeight p Ω θ t = 0
    · rw [hA0, ENNReal.zero_rpow_of_neg hp1_neg] at htB
      exact (by simp : (⊤ : ℝ≥0∞) ≠ 0) htB
    · have hB_pos : 0 < (energyWeight p Ω θ t) ^ (-(1 / (p - 1))) :=
        ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) htA.ne
      exact hB_pos.ne' htB
  have hvol0 : volume (Ioo a b) = 0 := by
    have h1 : volume.restrict (Ioo a b) univ = 0 := by simpa using ae_iff.mp hfalse
    simpa using h1
  rw [Real.volume_Ioo] at hvol0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol0

private lemma ennreal_rpow_lt_rpow_of_neg {x y : ℝ≥0∞} (hx : 0 < x) (hxy : x < y)
    {r : ℝ} (hr : r < 0) :
    y ^ r < x ^ r := by
  have hx_top : x ≠ ⊤ := hxy.ne_top
  by_cases hy_top : y = ⊤
  · rw [hy_top, ENNReal.top_rpow_of_neg hr]
    exact ENNReal.rpow_pos hx hx_top
  · have hr_pos : 0 < -r := neg_pos.mpr hr
    have hy : y ^ r = (y ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
    have hx' : x ^ r = (x ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
    rw [hy, hx']
    exact ENNReal.inv_lt_inv.mpr (ENNReal.rpow_lt_rpow hxy hr_pos)

private lemma ennreal_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} (hxy : x ≤ y)
    {r : ℝ} (hr : r ≤ 0) :
    y ^ r ≤ x ^ r := by
  have hr_nonneg : 0 ≤ -r := neg_nonneg.mpr hr
  have hy : y ^ r = (y ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
  have hx' : x ^ r = (x ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
  rw [hy, hx']
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy hr_nonneg)

/-- **Continuity of reduced resistance with respect to the levels**
(`\label{cor:continuidad-monotonicidad-niveles}`): when
$A_{p,\theta}^{-1/(p-1)} \in L^1_{\mathrm{loc}}(I)$ on an open interval $I \subset \mathbb{R}$,
the map $(a, b) \mapsto R_{p,\theta}(a, b)$ is continuous on
$\{(a, b) \in I \times I : a < b\}$. -/
theorem continuousOn_reducedResistance_toReal {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hR_loc : ∀ a ∈ I, ∀ b ∈ I, a < b → reducedResistance p Ω θ a b < ⊤) :
    ContinuousOn (fun q : ℝ × ℝ => (reducedResistance p Ω θ q.1 q.2).toReal)
      {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2} := by
  intro q₀ hq₀
  rcases hq₀ with ⟨ha₀, hb₀, hab₀⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hI q₀.1 ha₀
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hI q₀.2 hb₀
  let a₁ : ℝ := q₀.1 - r₁ / 2
  let b₁ : ℝ := q₀.2 + r₂ / 2
  have ha₁_lt : a₁ < q₀.1 := by dsimp [a₁]; linarith
  have hb₁_gt : q₀.2 < b₁ := by dsimp [b₁]; linarith
  have ha₁_mem : a₁ ∈ I := hr₁_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [a₁]
    rw [abs_of_neg (by linarith)]
    linarith)
  have hb₁_mem : b₁ ∈ I := hr₂_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [b₁]
    rw [abs_of_pos (by linarith)]
    linarith)
  have ha₁b₁ : a₁ < b₁ := ha₁_lt.trans (hab₀.trans hb₁_gt)
  have hR₁_top : reducedResistance p Ω θ a₁ b₁ < ⊤ := hR_loc a₁ ha₁_mem b₁ hb₁_mem ha₁b₁
  let B : ℝ → ℝ≥0∞ := fun t => (energyWeight p Ω θ t) ^ (-(1 / (p - 1)))
  have hB_meas : AEMeasurable B (volume.restrict (Ioo a₁ b₁)) :=
    (aemeasurable_resistanceWeight hp hΩ θ).restrict
  have hB_lt_top : ∀ᵐ t ∂volume.restrict (Ioo a₁ b₁), B t < ⊤ := by
    refine ae_lt_top' hB_meas ?_
    rw [← reducedResistance_def]
    exact hR₁_top.ne
  let bfun : ℝ → ℝ := fun t => (B t).toReal
  have hbfun_nonneg : ∀ t, 0 ≤ bfun t := fun _ => ENNReal.toReal_nonneg
  have hB_eq_ofReal :
      (fun t => ENNReal.ofReal (bfun t)) =ᵐ[volume.restrict (Ioo a₁ b₁)] B := by
    filter_upwards [hB_lt_top] with t ht
    exact ENNReal.ofReal_toReal ht.ne
  have hbfun_int : IntegrableOn bfun (Ioo a₁ b₁) := by
    refine ⟨hB_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => hbfun_nonneg _),
      lintegral_congr_ae hB_eq_ofReal, ← reducedResistance_def]
    exact hR₁_top
  have hbfun_int_icc : IntegrableOn bfun (Icc a₁ b₁) := by
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hprim_cont : ContinuousOn (fun t => ∫ s in a₁..t, bfun s) (Icc a₁ b₁) := by
    rw [← uIcc_of_le ha₁b₁.le] at hbfun_int_icc ⊢
    exact intervalIntegral.continuousOn_primitive_interval hbfun_int_icc
  let U : Set (ℝ × ℝ) := Ioo a₁ b₁ ×ˢ Ioo a₁ b₁
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hq₀_U : q₀ ∈ U := ⟨⟨ha₁_lt, hab₀.trans hb₁_gt⟩, ⟨ha₁_lt.trans hab₀, hb₁_gt⟩⟩
  have hdiff_cont : ContinuousOn (fun q : ℝ × ℝ =>
      (∫ s in a₁..q.2, bfun s) - (∫ s in a₁..q.1, bfun s)) (Icc a₁ b₁ ×ˢ Icc a₁ b₁) :=
    (hprim_cont.comp continuousOn_snd fun _ hq => (mem_prod.mp hq).2).sub
      (hprim_cont.comp continuousOn_fst fun _ hq => (mem_prod.mp hq).1)
  have hdiff_at : ContinuousWithinAt (fun q : ℝ × ℝ =>
      (∫ s in a₁..q.2, bfun s) - (∫ s in a₁..q.1, bfun s))
      {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2} q₀ := by
    have hcont_at : ContinuousAt (fun q : ℝ × ℝ =>
        (∫ s in a₁..q.2, bfun s) - (∫ s in a₁..q.1, bfun s)) q₀ :=
      (hdiff_cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).continuousAt
        (hU_open.mem_nhds hq₀_U)
    exact hcont_at.continuousWithinAt
  have hev_eq :
      (fun q : ℝ × ℝ => (∫ s in a₁..q.2, bfun s) - (∫ s in a₁..q.1, bfun s)) =ᶠ[
        𝓝[{q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2}] q₀]
      (fun q : ℝ × ℝ => (reducedResistance p Ω θ q.1 q.2).toReal) := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hq₀_U), self_mem_nhdsWithin] with q hqU hqS
    rcases hqU with ⟨hq1, hq2⟩
    rcases hqS with ⟨_, _, hq12⟩
    have hres_eq : ∀ {u v : ℝ}, a₁ < u → u < v → v < b₁ →
        (reducedResistance p Ω θ u v).toReal = ∫ s in u..v, bfun s := by
      intro u v hau huv hvb
      have hsub : Ioo u v ⊆ Ioo a₁ b₁ := Ioo_subset_Ioo hau.le hvb.le
      have hB_uv : (fun s => ENNReal.ofReal (bfun s)) =ᵐ[volume.restrict (Ioo u v)] B :=
        ae_restrict_of_ae_restrict_of_subset hsub hB_eq_ofReal
      have hbfun_uv : Integrable bfun (volume.restrict (Ioo u v)) := hbfun_int.mono_set hsub
      have h1 : reducedResistance p Ω θ u v = ENNReal.ofReal (∫ s in u..v, bfun s) := by
        rw [reducedResistance_def, ← lintegral_congr_ae hB_uv,
          intervalIntegral.integral_of_le huv.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ofReal_integral_eq_lintegral_ofReal hbfun_uv
            (Eventually.of_forall (by intro s; simp [hbfun_nonneg]))]
      rw [h1, ENNReal.toReal_ofReal]
      rw [intervalIntegral.integral_of_le huv.le]
      exact integral_nonneg (f := bfun) hbfun_nonneg
    have hadd_int : (∫ s in a₁..q.1, bfun s) + (∫ s in q.1..q.2, bfun s) =
        ∫ s in a₁..q.2, bfun s := by
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · exact (hbfun_int_icc.mono_set (uIcc_subset_Icc
          (left_mem_Icc.mpr ha₁b₁.le) (Ioo_subset_Icc_self hq1))).intervalIntegrable
      · exact (hbfun_int_icc.mono_set
          (uIcc_subset_Icc (Ioo_subset_Icc_self hq1) (Ioo_subset_Icc_self hq2))).intervalIntegrable
    rw [hres_eq hq1.1 hq12 hq2.2]
    linarith
  exact hdiff_at.congr_of_eventuallyEq hev_eq.symm
    (hev_eq.symm.self_of_nhdsWithin ⟨ha₀, hb₀, hab₀⟩)

/-- **Continuity of reduced resistance into $\overline{\mathbb{R}}_+$ with respect to the levels**
(`\label{cor:continuidad-monotonicidad-niveles}`): when $A_{p,\theta}^{-1/(p-1)} \in
L^1_{\mathrm{loc}}(I)$ on an open set $I \subset \mathbb{R}$, the map
$(a, b) \mapsto R_{p,\theta}(a, b) \in [0, \infty]$ is continuous on
$\{(a, b) \in I \times I : a < b\}$. -/
theorem continuousOn_reducedResistance {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hR_loc : ∀ a ∈ I, ∀ b ∈ I, a < b → reducedResistance p Ω θ a b < ⊤) :
    ContinuousOn (fun q : ℝ × ℝ => reducedResistance p Ω θ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2} := by
  refine (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_reducedResistance_toReal hp hΩ θ hI hR_loc)).congr fun q hq => ?_
  rcases hq with ⟨ha, hb, hab⟩
  exact (ENNReal.ofReal_toReal (hR_loc q.1 ha q.2 hb hab).ne).symm

/-- **Continuity of reduced capacity into $\overline{\mathbb{R}}_+$ with respect to the levels**
(`\label{cor:continuidad-monotonicidad-niveles}`): when $A_{p,\theta}^{-1/(p-1)} \in
L^1_{\mathrm{loc}}(I)$ on an open set $I \subset \mathbb{R}$, the map
$(a, b) \mapsto \mathrm{cap}_{p,\theta}(a, b) \in [0, \infty]$ is continuous on
$\{(a, b) \in I \times I : a < b\}$. -/
theorem continuousOn_reducedCapacity {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hR_loc : ∀ a ∈ I, ∀ b ∈ I, a < b → reducedResistance p Ω θ a b < ⊤) :
    ContinuousOn (fun q : ℝ × ℝ => reducedCapacity p Ω θ q.1 q.2)
      {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2} := by
  refine ((ENNReal.continuous_rpow_const (y := 1 - p)).comp_continuousOn
    (continuousOn_reducedResistance hp hΩ θ hI hR_loc)).congr fun q hq => ?_
  exact reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hq.2.2

/-- **Continuity of reduced capacity with respect to the levels**
(`\label{cor:continuidad-monotonicidad-niveles}`): when $0 < A_{p,\theta}(t) < \infty$ a.e. and
$A_{p,\theta}^{-1/(p-1)} \in L^1_{\mathrm{loc}}(I)$ on an open interval $I \subset \mathbb{R}$,
the map $(a, b) \mapsto \mathrm{cap}_{p,\theta}(a, b)$ is continuous on
$\{(a, b) \in I \times I : a < b\}$. -/
theorem continuousOn_reducedCapacity_toReal {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {I : Set ℝ} (hI : IsOpen I) (hI_conn : OrdConnected I)
    (hA_top : ∀ᵐ t ∂volume.restrict I, energyWeight p Ω θ t < ⊤)
    (hR_loc : ∀ a ∈ I, ∀ b ∈ I, a < b → reducedResistance p Ω θ a b < ⊤) :
    ContinuousOn (fun q : ℝ × ℝ => (reducedCapacity p Ω θ q.1 q.2).toReal)
      {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2} := by
  have hR_cont := continuousOn_reducedResistance_toReal hp hΩ θ hI hR_loc
  have hcomp : ContinuousOn (fun q : ℝ × ℝ =>
      ((reducedResistance p Ω θ q.1 q.2).toReal) ^ (1 - p))
      {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 < q.2} := by
    intro q hq
    simp only [mem_ofPred_eq] at hq
    rcases hq with ⟨ha, hb, hab⟩
    have hsub_I : Ioo q.1 q.2 ⊆ I :=
      Ioo_subset_Icc_self.trans (hI_conn.out ha hb)
    have hR_pos : 0 < reducedResistance p Ω θ q.1 q.2 :=
      reducedResistance_pos_of_ae_lt_top hp hΩ θ hab
        (ae_restrict_of_ae_restrict_of_subset hsub_I hA_top)
    have hR_top : reducedResistance p Ω θ q.1 q.2 < ⊤ := hR_loc q.1 ha q.2 hb hab
    have hR_real_ne : (reducedResistance p Ω θ q.1 q.2).toReal ≠ 0 :=
      (ENNReal.toReal_pos hR_pos.ne' hR_top.ne).ne'
    exact ((hR_cont q ⟨ha, hb, hab⟩).rpow_const (Or.inl hR_real_ne))
  refine hcomp.congr fun q hq => ?_
  simp only [mem_ofPred_eq] at hq
  dsimp only
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hq.2.2, ENNReal.toReal_rpow]

/-- **Monotonicity of reduced resistance in the upper level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedResistance_mono_right (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b₁ b₂ : ℝ} (hab₁ : a < b₁) (hb₁₂ : b₁ < b₂) :
    reducedResistance p Ω θ a b₁ ≤ reducedResistance p Ω θ a b₂ := by
  rw [reducedResistance_add p Ω θ hab₁ hb₁₂]
  exact le_self_add

/-- **Antitonicity of reduced capacity in the upper level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedCapacity_anti_right {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b₁ b₂ : ℝ} (hab₁ : a < b₁) (hb₁₂ : b₁ < b₂) :
    reducedCapacity p Ω θ a b₂ ≤ reducedCapacity p Ω θ a b₁ := by
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ (hab₁.trans hb₁₂),
    reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab₁]
  exact ennreal_rpow_le_rpow_of_nonpos
    (reducedResistance_mono_right p Ω θ hab₁ hb₁₂) (by linarith)

/-- **Monotonicity of reduced resistance in the lower level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedResistance_mono_left (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a₁ a₂ b : ℝ} (ha₁₂ : a₁ < a₂) (ha₂b : a₂ < b) :
    reducedResistance p Ω θ a₂ b ≤ reducedResistance p Ω θ a₁ b := by
  rw [reducedResistance_add p Ω θ ha₁₂ ha₂b]
  exact le_add_self

/-- **Antitonicity of reduced capacity in the lower level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedCapacity_anti_left {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a₁ a₂ b : ℝ} (ha₁₂ : a₁ < a₂) (ha₂b : a₂ < b) :
    reducedCapacity p Ω θ a₁ b ≤ reducedCapacity p Ω θ a₂ b := by
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ (ha₁₂.trans ha₂b),
    reducedCapacity_eq_rpow_reducedResistance hp hΩ θ ha₂b]
  exact ennreal_rpow_le_rpow_of_nonpos
    (reducedResistance_mono_left p Ω θ ha₁₂ ha₂b) (by linarith)

/-- **Strict monotonicity of reduced resistance in the upper level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedResistance_strictMono_right {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b₁ b₂ : ℝ} (hab₁ : a < b₁) (hb₁₂ : b₁ < b₂)
    (hR_top : reducedResistance p Ω θ a b₁ < ⊤)
    (hA_top : ∀ᵐ t ∂volume.restrict (Ioo b₁ b₂), energyWeight p Ω θ t < ⊤) :
    reducedResistance p Ω θ a b₁ < reducedResistance p Ω θ a b₂ := by
  rw [reducedResistance_add p Ω θ hab₁ hb₁₂]
  exact ENNReal.lt_add_right hR_top.ne
    (reducedResistance_pos_of_ae_lt_top hp hΩ θ hb₁₂ hA_top).ne'

/-- **Strict antitonicity of reduced capacity in the upper level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedCapacity_strictAnti_right {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b₁ b₂ : ℝ} (hab₁ : a < b₁) (hb₁₂ : b₁ < b₂)
    (hR_top : reducedResistance p Ω θ a b₁ < ⊤)
    (hA_top : ∀ᵐ t ∂volume.restrict (Ioo a b₂), energyWeight p Ω θ t < ⊤) :
    reducedCapacity p Ω θ a b₂ < reducedCapacity p Ω θ a b₁ := by
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ (hab₁.trans hb₁₂),
    reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab₁]
  have hR_pos : 0 < reducedResistance p Ω θ a b₁ :=
    reducedResistance_pos_of_ae_lt_top hp hΩ θ hab₁
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hb₁₂.le) hA_top)
  have hR_lt := reducedResistance_strictMono_right hp hΩ θ hab₁ hb₁₂ hR_top
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hab₁.le) hA_top)
  exact ennreal_rpow_lt_rpow_of_neg hR_pos hR_lt (by linarith)

/-- **Strict monotonicity of reduced resistance in the lower level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedResistance_strictMono_left {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a₁ a₂ b : ℝ} (ha₁₂ : a₁ < a₂) (ha₂b : a₂ < b)
    (hR_top : reducedResistance p Ω θ a₂ b < ⊤)
    (hA_top : ∀ᵐ t ∂volume.restrict (Ioo a₁ a₂), energyWeight p Ω θ t < ⊤) :
    reducedResistance p Ω θ a₂ b < reducedResistance p Ω θ a₁ b := by
  rw [reducedResistance_add p Ω θ ha₁₂ ha₂b, add_comm]
  exact ENNReal.lt_add_right hR_top.ne
    (reducedResistance_pos_of_ae_lt_top hp hΩ θ ha₁₂ hA_top).ne'

/-- **Strict antitonicity of reduced capacity in the lower level**
(`\label{cor:continuidad-monotonicidad-niveles}`). -/
theorem reducedCapacity_strictAnti_left {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a₁ a₂ b : ℝ} (ha₁₂ : a₁ < a₂) (ha₂b : a₂ < b)
    (hR_top : reducedResistance p Ω θ a₂ b < ⊤)
    (hA_top : ∀ᵐ t ∂volume.restrict (Ioo a₁ b), energyWeight p Ω θ t < ⊤) :
    reducedCapacity p Ω θ a₁ b < reducedCapacity p Ω θ a₂ b := by
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ (ha₁₂.trans ha₂b),
    reducedCapacity_eq_rpow_reducedResistance hp hΩ θ ha₂b]
  have hR_pos : 0 < reducedResistance p Ω θ a₂ b :=
    reducedResistance_pos_of_ae_lt_top hp hΩ θ ha₂b
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ha₁₂.le) hA_top)
  have hR_lt := reducedResistance_strictMono_left hp hΩ θ ha₁₂ ha₂b hR_top
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ha₂b.le) hA_top)
  exact ennreal_rpow_lt_rpow_of_neg hR_pos hR_lt (by linarith)

end ContinuityAndMonotonicity

section ReparametrizationInvariance

variable {n : ℕ}

private lemma gradient_comp_strictMono_of_differentiableAt {φ : ℝ → ℝ}
    (hφ_mono : StrictMono φ) (hφ_cont : Continuous φ) {t : ℝ}
    (hdφ : DifferentiableAt ℝ φ t) (hφ_pos : 0 < deriv φ t)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : θ x = t) :
    _root_.gradient (φ ∘ θ) x = deriv φ t • _root_.gradient θ x := by
  by_cases hdθ : DifferentiableAt ℝ θ x
  · have hfderiv_φ : fderiv ℝ φ t = (1 : ℝ →L[ℝ] ℝ).smulRight (deriv φ t) :=
      ContinuousLinearMap.ext fun v => by simp
    have hfderiv_comp : fderiv ℝ (φ ∘ θ) x = deriv φ t • fderiv ℝ θ x := by
      rw [fderiv_comp x (hx ▸ hdφ) hdθ, hx, hfderiv_φ]
      ext v
      simp [mul_comm]
    simp [_root_.gradient, hfderiv_comp]
  · have hnd_comp : ¬ DifferentiableAt ℝ (φ ∘ θ) x := by
      intro hd_comp
      let ψ : ℝ → ℝ := Function.invFun φ
      have hψ_left : Function.LeftInverse ψ φ := Function.leftInverse_invFun hφ_mono.injective
      have h_ev_right : ∀ᶠ y in 𝓝 (φ t), φ (ψ y) = y := by
        have hnhds : Ioo (φ (t - 1)) (φ (t + 1)) ∈ 𝓝 (φ t) :=
          Ioo_mem_nhds (hφ_mono (by linarith)) (hφ_mono (by linarith))
        filter_upwards [hnhds] with y hy
        obtain ⟨s, _, rfl⟩ := intermediate_value_Ioo (by linarith : t - 1 ≤ t + 1)
          hφ_cont.continuousOn hy
        rw [hψ_left s]
      have hψ_cont : ContinuousAt ψ (φ t) := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hnhds : Ioo (φ (t - ε / 2)) (φ (t + ε / 2)) ∈ 𝓝 (φ t) :=
          Ioo_mem_nhds (hφ_mono (by linarith)) (hφ_mono (by linarith))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
        refine ⟨δ, hδ_pos, fun y hy => ?_⟩
        have hy_mem := hδ_sub hy
        obtain ⟨s, _, rfl⟩ := intermediate_value_Ioo (by linarith : t - ε / 2 ≤ t + ε / 2)
          hφ_cont.continuousOn hy_mem
        rw [hψ_left s, hψ_left t, Real.dist_eq, abs_lt]
        have hs_lt : t - ε / 2 < s ∧ s < t + ε / 2 :=
          ⟨hφ_mono.lt_iff_lt.mp hy_mem.1, hφ_mono.lt_iff_lt.mp hy_mem.2⟩
        constructor <;> linarith
      have hdφ_psi : HasDerivAt φ (deriv φ t) (ψ (φ t)) := by
        rw [hψ_left t]
        exact hdφ.hasDerivAt
      have hdψ : HasDerivAt ψ (deriv φ t)⁻¹ (φ t) :=
        HasDerivAt.of_local_left_inverse hψ_cont hdφ_psi hφ_pos.ne' h_ev_right
      have hφθ : (φ ∘ θ) x = φ t := congrArg φ hx
      have hdψ' : DifferentiableAt ℝ ψ ((φ ∘ θ) x) := by
        rw [hφθ]
        exact hdψ.differentiableAt
      have hdθ' : DifferentiableAt ℝ (ψ ∘ (φ ∘ θ)) x :=
        hdψ'.comp x hd_comp
      have hcomp_eq : ψ ∘ (φ ∘ θ) = θ := by
        ext z
        exact hψ_left (θ z)
      rw [hcomp_eq] at hdθ'
      exact hdθ hdθ'
    simp [_root_.gradient, fderiv_zero_of_not_differentiableAt hdθ,
      fderiv_zero_of_not_differentiableAt hnd_comp]

/-- **Transformation of the energy weight under strictly increasing reparametrization**
(`\label{lem:invariancia-reparametrizacion-fase}`,
`\eqref{eq:transformacion-peso-reparametrizacion}`): if $\phi : \mathbb{R} \to \mathbb{R}$ is
continuous and strictly increasing and differentiable at $t$ with $\phi'(t) > 0$, then for
$\widetilde{\theta} = \phi \circ \theta$,
$A_{p,\widetilde{\theta}}(\phi(t)) = \phi'(t)^{p-1} A_{p,\theta}(t)$. -/
theorem energyWeight_comp_strictMono {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Measurable θ)
    {φ : ℝ → ℝ} (hφ_mono : StrictMono φ) (hφ_cont : Continuous φ)
    {t : ℝ} (hdφ : DifferentiableAt ℝ φ t) (hφ_pos : 0 < deriv φ t) :
    energyWeight p Ω (φ ∘ θ) (φ t) =
      ENNReal.ofReal (deriv φ t ^ (p - 1)) * energyWeight p Ω θ t := by
  have hp1_nonneg : 0 ≤ p - 1 := by linarith
  have hfib : levelFiber Ω (φ ∘ θ) (φ t) = levelFiber Ω θ t := by
    ext x
    simp only [mem_levelFiber_iff, Function.comp_apply, hφ_mono.injective.eq_iff]
  have hfib_meas : MeasurableSet (levelFiber Ω θ t) := by
    rw [levelFiber_def]
    exact hΩ.inter (hθ (measurableSet_singleton t))
  rw [energyWeight_def, energyWeight_def, hfib,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hfib_meas fun x hx_mem => ?_
  have hx : θ x = t := (mem_levelFiber_iff.mp hx_mem).2
  rw [gradient_comp_strictMono_of_differentiableAt hφ_mono hφ_cont hdφ hφ_pos θ hx,
    norm_smul, Real.norm_eq_abs, abs_of_pos hφ_pos,
    Real.mul_rpow hφ_pos.le (norm_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hφ_pos.le (p - 1))]

/-- **Invariance of reduced resistance under strictly increasing Lipschitz reparametrization**
(`\label{lem:invariancia-reparametrizacion-fase}`, `\eqref{eq:invariancia-resistencia-reducida}`):
if $\phi : \mathbb{R} \to \mathbb{R}$ is Lipschitz and strictly increasing with $\phi'(t) > 0$
a.e. on $(a, b)$, then $R_{p,\phi \circ \theta}(\phi(a), \phi(b)) = R_{p,\theta}(a, b)$. -/
theorem reducedResistance_comp_strictMono {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Measurable θ)
    {φ : ℝ → ℝ} {Kφ : ℝ≥0} (hφ_lip : LipschitzWith Kφ φ) (hφ_mono : StrictMono φ)
    {a b : ℝ} (hab : a < b)
    (hφ_pos : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < deriv φ t) :
    reducedResistance p Ω (φ ∘ θ) (φ a) (φ b) = reducedResistance p Ω θ a b := by
  have hp1_pos : 0 < p - 1 := by linarith
  let N : Set ℝ := toMeasurable volume {t : ℝ | ¬ DifferentiableAt ℝ φ t}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_vol : volume N = 0 := by
    rw [measure_toMeasurable]
    simpa [ae_iff] using hφ_mono.monotone.ae_differentiableAt
  let s : Set ℝ := Ioo a b \ N
  have hs_meas : MeasurableSet s := measurableSet_Ioo.diff hN_meas
  have hs_diff : ∀ t ∈ s, DifferentiableAt ℝ φ t := by
    intro t ht
    by_contra hnd
    exact ht.2 (subset_toMeasurable volume _ hnd)
  have hφ_image : φ '' Ioo a b = Ioo (φ a) (φ b) := by
    ext y
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨hat, htb⟩, rfl⟩
      exact ⟨hφ_mono hat, hφ_mono htb⟩
    · rintro ⟨hay, hyb⟩
      obtain ⟨t, ht_mem, rfl⟩ := intermediate_value_Ioo hab.le hφ_lip.continuous.continuousOn
        ⟨hay, hyb⟩
      exact ⟨t, ht_mem, rfl⟩
  have hφN_vol : volume (φ '' N) = 0 := by
    rw [← MeasureTheory.hausdorffMeasure_real]
    refine nonpos_iff_eq_zero.mp ((hφ_lip.hausdorffMeasure_image_le zero_le_one N).trans ?_)
    simp [MeasureTheory.hausdorffMeasure_real, hN_vol]
  have hs_ae : s =ᵐ[volume] Ioo a b := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun t ht => ht.2 ht.1.1) (measure_empty (μ := volume)), ?_⟩
    have hdiff_sub : Ioo a b \ s ⊆ N := by
      intro t ht
      by_contra htN
      exact ht.2 ⟨ht.1, htN⟩
    exact measure_mono_null hdiff_sub hN_vol
  have hφs_ae : φ '' s =ᵐ[volume] Ioo (φ a) (φ b) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun y hy => ?_) (measure_empty (μ := volume)), ?_⟩
    · rcases hy with ⟨⟨t, hts, rfl⟩, hnot⟩
      exact False.elim (hnot ⟨hφ_mono hts.1.1, hφ_mono hts.1.2⟩)
    · have hdiff_sub : Ioo (φ a) (φ b) \ φ '' s ⊆ φ '' N := by
        rintro y ⟨hy_ioo, hnot⟩
        obtain ⟨t, ht, rfl⟩ := hφ_image ▸ hy_ioo
        refine ⟨t, ?_, rfl⟩
        by_contra htN
        have hmem : φ t ∈ φ '' s := ⟨t, ⟨ht, htN⟩, rfl⟩
        exact hnot hmem
      exact measure_mono_null hdiff_sub hφN_vol
  rw [reducedResistance_def, reducedResistance_def, ← setLIntegral_congr hφs_ae,
    MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs_meas
      (fun t ht => (hs_diff t ht).hasDerivAt.hasDerivWithinAt)
      (hφ_mono.monotone.monotoneOn s),
    setLIntegral_congr hs_ae]
  refine setLIntegral_congr_fun_ae measurableSet_Ioo ?_
  rw [← ae_restrict_iff' measurableSet_Ioo]
  have hN_ae : ∀ᵐ t ∂volume, t ∉ N := by
    rw [ae_iff]
    simpa using hN_vol
  have hs_ev : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hN_ae] with t ht ht_mem
    exact ⟨ht_mem, ht⟩
  filter_upwards [hs_ev, hφ_pos] with t hts hdt_pos
  have hrpow_pos : 0 < deriv φ t ^ (p - 1) := Real.rpow_pos_of_pos hdt_pos (p - 1)
  have hc_pos : 0 < ENNReal.ofReal (deriv φ t ^ (p - 1)) := ENNReal.ofReal_pos.mpr hrpow_pos
  have hc_top : ENNReal.ofReal (deriv φ t ^ (p - 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrpow_mul :
      (ENNReal.ofReal (deriv φ t ^ (p - 1)) * energyWeight p Ω θ t) ^ (-(1 / (p - 1))) =
        ENNReal.ofReal (deriv φ t ^ (p - 1)) ^ (-(1 / (p - 1))) *
          (energyWeight p Ω θ t) ^ (-(1 / (p - 1))) := by
    by_cases hA0 : energyWeight p Ω θ t = 0
    · rw [hA0, mul_zero, ENNReal.zero_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos]),
        ENNReal.mul_top (ENNReal.rpow_pos hc_pos hc_top).ne']
    · by_cases hAtop : energyWeight p Ω θ t = ⊤
      · rw [hAtop, ENNReal.mul_top hc_pos.ne',
          ENNReal.top_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos]), mul_zero]
      · exact ENNReal.mul_rpow_of_ne_top hc_top hAtop (-(1 / (p - 1)))
  rw [energyWeight_comp_strictMono hp hΩ hθ hφ_mono hφ_lip.continuous (hs_diff t hts) hdt_pos,
    hrpow_mul,
    ENNReal.ofReal_rpow_of_pos hrpow_pos (p := -(1 / (p - 1))),
    ← Real.rpow_mul hdt_pos.le]
  have hexp : (p - 1) * -(1 / (p - 1)) = -1 := by field_simp
  rw [hexp, Real.rpow_neg_one, ← mul_assoc, ← ENNReal.ofReal_mul hdt_pos.le,
    mul_inv_cancel₀ hdt_pos.ne', ENNReal.ofReal_one, one_mul]

/-- **Invariance of reduced capacity under strictly increasing Lipschitz reparametrization**
(`\label{lem:invariancia-reparametrizacion-fase}`, `\eqref{eq:invariancia-capacidad-reducida}`):
if $\phi : \mathbb{R} \to \mathbb{R}$ is Lipschitz and strictly increasing with $\phi'(t) > 0$
a.e. on $(a, b)$, then
$\mathrm{cap}_{p,\phi \circ \theta}(\phi(a), \phi(b)) = \mathrm{cap}_{p,\theta}(a, b)$. -/
theorem reducedCapacity_comp_strictMono {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} (hθ : Measurable θ)
    {φ : ℝ → ℝ} {Kφ : ℝ≥0} (hφ_lip : LipschitzWith Kφ φ) (hφ_mono : StrictMono φ)
    {a b : ℝ} (hab : a < b)
    (hφ_pos : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < deriv φ t) :
    reducedCapacity p Ω (φ ∘ θ) (φ a) (φ b) = reducedCapacity p Ω θ a b := by
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ (φ ∘ θ) (hφ_mono hab),
    reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab,
    reducedResistance_comp_strictMono hp hΩ hθ hφ_lip hφ_mono hab hφ_pos]

end ReparametrizationInvariance

section LinearProfileComparison

variable {n : ℕ}

/-- **Reduced energy of the linear profile** (`\label{prop:mejora-perfil-lineal}`,
`\eqref{eq:energia-perfil-lineal}`): for every $a < b$,
$\mathcal{E}_{p,\theta}(v_{\mathrm{lin}}; a, b) =
(b - a)^{-p} \int_a^b A_{p,\theta}(t)\,\mathrm{d}t$. -/
theorem reducedEnergy_linearProfile_eq (p : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    {a b : ℝ} (hab : a < b) :
    reducedEnergy p Ω θ (linearProfile a b) a b =
      ENNReal.ofReal ((b - a)⁻¹ ^ p) * ∫⁻ t in Ioo a b, energyWeight p Ω θ t := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hderiv : ∀ t : ℝ, deriv (linearProfile a b) t = (b - a)⁻¹ := by
    intro t
    have hd : HasDerivAt (linearProfile a b) (1 / (b - a)) t := by
      rw [show linearProfile a b = fun x => (x - a) / (b - a) from
        funext (linearProfile_def a b)]
      exact ((hasDerivAt_id' t).sub_const a).div_const (b - a)
    simpa [one_div] using hd.deriv
  rw [reducedEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [hderiv t, abs_of_pos (inv_pos.mpr hba_pos)]

/-- **Improvement over the linear profile** (`\label{prop:mejora-perfil-lineal}`,
`\eqref{eq:capacidad-reducida-mejor-lineal}`): for every $p > 1$ and $a < b$,
$\mathrm{cap}_{p,\theta}(a, b) \le \mathcal{E}_{p,\theta}(v_{\mathrm{lin}}; a, b)$. -/
theorem reducedCapacity_le_reducedEnergy_linearProfile (p : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (θ : EuclideanSpace ℝ (Fin n) → ℝ)
    {a b : ℝ} (hab : a < b) :
    reducedCapacity p Ω θ a b ≤ reducedEnergy p Ω θ (linearProfile a b) a b := by
  by_cases hE_top : reducedEnergy p Ω θ (linearProfile a b) a b = ⊤
  · rw [hE_top]
    exact le_top
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let K : ℝ≥0 := ⟨(b - a)⁻¹, inv_nonneg.mpr hba_pos.le⟩
  have hlip : LipschitzOnWith K (linearProfile a b) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s _ t _
    change |(s - a) / (b - a) - (t - a) / (b - a)| ≤ (b - a)⁻¹ * |s - t|
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hba_pos, div_eq_inv_mul]
  have ha : linearProfile a b a = 0 := by simp [linearProfile_def]
  have hb : linearProfile a b b = 1 := by simp [linearProfile_def, div_self hba_pos.ne']
  rw [reducedCapacity_def]
  exact sInf_le ⟨linearProfile a b, IsW11On.of_lipschitzOnWith hlip, ha, hb,
    lt_top_iff_ne_top.mpr hE_top, rfl⟩

/-- **Equality characterization for the linear profile** (`\label{prop:mejora-perfil-lineal}`):
when $A_{p,\theta}(t) > 0$ a.e. on $(a, b)$ and $R_{p,\theta}(a, b) < \infty$, equality
$\mathrm{cap}_{p,\theta}(a, b) = \mathcal{E}_{p,\theta}(v_{\mathrm{lin}}; a, b)$ holds if and only
if $A_{p,\theta}(t)$ is almost everywhere constant on $(a, b)$. -/
theorem reducedCapacity_eq_reducedEnergy_linearProfile_iff {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    (θ : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (hab : a < b)
    (hA_pos : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < energyWeight p Ω θ t)
    (hR_top : reducedResistance p Ω θ a b < ⊤) :
    reducedCapacity p Ω θ a b = reducedEnergy p Ω θ (linearProfile a b) a b ↔
      ∃ c : ℝ≥0∞, energyWeight p Ω θ =ᵐ[volume.restrict (Ioo a b)] fun _ => c := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hba_pos).ne'
  have hba_top : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  let A : ℝ → ℝ≥0∞ := energyWeight p Ω θ
  let B : ℝ → ℝ≥0∞ := fun t => (A t) ^ (-(1 / (p - 1)))
  have hB_meas : AEMeasurable B (volume.restrict (Ioo a b)) :=
    (aemeasurable_resistanceWeight hp hΩ θ).restrict
  have hA_meas : AEMeasurable A (volume.restrict (Ioo a b)) := by
    have hB_pow : AEMeasurable (fun t => (B t) ^ (-(p - 1))) (volume.restrict (Ioo a b)) :=
      hB_meas.pow_const _
    refine hB_pow.congr (Eventually.of_forall fun t => ?_)
    dsimp only [B]
    rw [← ENNReal.rpow_mul]
    have hexp : -(1 / (p - 1)) * -(p - 1) = 1 := by field_simp
    rw [hexp, ENNReal.rpow_one]
  let IA : ℝ≥0∞ := ∫⁻ t in Ioo a b, A t
  let IR : ℝ≥0∞ := reducedResistance p Ω θ a b
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab,
    reducedEnergy_linearProfile_eq p Ω θ hab]
  by_cases hIA_top : IA = ⊤
  · change IR ^ (1 - p) = ENNReal.ofReal ((b - a)⁻¹ ^ p) * IA ↔ _
    rw [hIA_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (inv_pos.mpr hba_pos) p)).ne']
    have hIR_zero_iff : IR ^ (1 - p) = ⊤ ↔ A =ᵐ[volume.restrict (Ioo a b)] fun _ => ⊤ := by
      constructor
      · intro htop
        have hIR0 : IR = 0 := by
          by_contra hne0
          have hpos : 0 < IR := pos_iff_ne_zero.mpr hne0
          have hne_top : IR ^ (1 - p) ≠ ⊤ := by
            rw [show (1 : ℝ) - p = -(p - 1) by ring, ENNReal.rpow_neg]
            exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hpos hR_top.ne).ne'
          exact hne_top htop
        dsimp only [IR] at hIR0
        rw [reducedResistance_def] at hIR0
        have hae0 := (lintegral_eq_zero_iff' hB_meas).mp hIR0
        filter_upwards [hae0] with t ht
        by_contra hAt_top
        have hAt0 : A t ≠ 0 := by
          intro h0
          dsimp only [B] at ht
          rw [h0, ENNReal.zero_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos])] at ht
          exact (by simp : (⊤ : ℝ≥0∞) ≠ 0) ht
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hAt0) hAt_top).ne' ht
      · intro hAtop
        have hIR0 : IR = 0 := by
          dsimp only [IR]
          rw [reducedResistance_def, lintegral_eq_zero_iff' hB_meas]
          filter_upwards [hAtop] with t ht
          dsimp only [B]
          rw [ht, ENNReal.top_rpow_of_neg (by linarith [one_div_pos.mpr hp1_pos])]
          rfl
        rw [hIR0, ENNReal.zero_rpow_of_neg (by linarith : 1 - p < 0)]
    rw [hIR_zero_iff]
    constructor
    · intro h
      exact ⟨⊤, h⟩
    · rintro ⟨c, hc⟩
      by_cases hctop : c = ⊤
      · rwa [hctop] at hc
      · have hIA_lt : IA < ⊤ := by
          calc
            IA = ∫⁻ _ in Ioo a b, c := lintegral_congr_ae hc
            _ = c * ENNReal.ofReal (b - a) := by rw [setLIntegral_const, Real.volume_Ioo]
            _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hctop) ENNReal.ofReal_lt_top
        exact False.elim (hIA_lt.ne hIA_top)
  · have hA_lt_top : ∀ᵐ t ∂volume.restrict (Ioo a b), A t < ⊤ :=
      ae_lt_top' hA_meas hIA_top
    have hIR_pos : 0 < IR := reducedResistance_pos_of_ae_lt_top hp hΩ θ hab hA_lt_top
    have hIA_pos : 0 < IA := by
      rw [pos_iff_ne_zero]
      intro h0
      have hae0 := (lintegral_eq_zero_iff' hA_meas).mp h0
      have hfalse : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
        filter_upwards [hA_pos, hae0] with t ht1 ht2
        exact ht1.ne' ht2
      have hvol0 : volume (Ioo a b) = 0 := by
        have h1 : volume.restrict (Ioo a b) univ = 0 := by simpa using ae_iff.mp hfalse
        simpa using h1
      rw [Real.volume_Ioo] at hvol0
      exact hba_ne hvol0
    set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have hq_pos : 0 < q := hpq.symm.pos
    have hpq_rel : -(1 / p) * q = -(1 / (p - 1)) := by
      dsimp only [q]
      field_simp
    let f : ℝ → ℝ≥0∞ := fun t => (A t) ^ (1 / p)
    let g : ℝ → ℝ≥0∞ := fun t => (A t) ^ (-(1 / p))
    have hf_meas : AEMeasurable f (volume.restrict (Ioo a b)) := hA_meas.pow_const _
    have hg_meas : AEMeasurable g (volume.restrict (Ioo a b)) := hA_meas.pow_const _
    have hfp : f ^ p = A := by
      ext t
      dsimp only [Pi.pow_apply, f]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hgq : g ^ q = B := by
      ext t
      dsimp only [Pi.pow_apply, g, B]
      rw [← ENNReal.rpow_mul, hpq_rel]
    have hfg : f * g =ᵐ[volume.restrict (Ioo a b)] 1 := by
      filter_upwards [hA_pos, hA_lt_top] with t ht0 ht_top
      change (A t) ^ (1 / p) * (A t) ^ (-(1 / p)) = 1
      rw [← ENNReal.rpow_add _ _ ht0.ne' ht_top.ne, add_neg_cancel, ENNReal.rpow_zero]
    have hfg_int : (∫⁻ t in Ioo a b, (f * g) t) = ENNReal.ofReal (b - a) := by
      rw [lintegral_congr_ae hfg]
      simp [Real.volume_Ioo]
    have hIR_eq_B : (∫⁻ t in Ioo a b, B t) = IR := by
      dsimp only [IR, B]
      rw [reducedResistance_def]
    have hfp_int : (∫⁻ t in Ioo a b, f t ^ p) = IA := by
      change (∫⁻ t in Ioo a b, (f ^ p) t) = IA
      rw [hfp]
    have hgq_int : (∫⁻ t in Ioo a b, g t ^ q) = IR := by
      change (∫⁻ t in Ioo a b, (g ^ q) t) = IR
      rw [hgq, hIR_eq_B]
    have hholder_iff := ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top
      (μ := volume.restrict (Ioo a b)) hpq hf_meas hg_meas
      (hfp_int ▸ hIA_top)
      (hgq_int ▸ hR_top.ne)
      (hfp_int ▸ hIA_pos.ne')
      (hgq_int ▸ hIR_pos.ne')
    rw [hfg_int, hfp_int, hgq_int, hfp, hgq] at hholder_iff
    have hscale_iff :
        IR ^ (1 - p) = ENNReal.ofReal ((b - a)⁻¹ ^ p) * IA ↔
          ENNReal.ofReal (b - a) = IA ^ (1 / p) * IR ^ (1 / q) := by
      have hIR_pow_pos : 0 < IR ^ (p - 1) := ENNReal.rpow_pos hIR_pos hR_top.ne
      have hIR_pow_top : IR ^ (p - 1) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hp1_pos.le hR_top.ne).ne
      have hba_pow_pos : 0 < ENNReal.ofReal ((b - a) ^ p) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hba_pos p)
      have hba_pow_top : ENNReal.ofReal ((b - a) ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hinv_ba : ENNReal.ofReal ((b - a)⁻¹ ^ p) = (ENNReal.ofReal ((b - a) ^ p))⁻¹ := by
        rw [Real.inv_rpow hba_pos.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hba_pos p)]
      have hinv_IR : IR ^ (1 - p) = (IR ^ (p - 1))⁻¹ := by
        rw [show (1 : ℝ) - p = -(p - 1) by ring, ENNReal.rpow_neg]
      constructor
      · intro h
        rw [hinv_ba, hinv_IR] at h
        have h1 : ENNReal.ofReal ((b - a) ^ p) = IA * IR ^ (p - 1) := by
          calc
            ENNReal.ofReal ((b - a) ^ p)
              = ENNReal.ofReal ((b - a) ^ p) * ((IR ^ (p - 1))⁻¹ * IR ^ (p - 1)) := by
                  rw [ENNReal.inv_mul_cancel hIR_pow_pos.ne' hIR_pow_top, mul_one]
            _ = ENNReal.ofReal ((b - a) ^ p) * ((ENNReal.ofReal ((b - a) ^ p))⁻¹ * IA) *
                  IR ^ (p - 1) := by
                  rw [← h, mul_assoc]
            _ = IA * IR ^ (p - 1) := by
                  rw [← mul_assoc, ENNReal.mul_inv_cancel hba_pow_pos.ne' hba_pow_top, one_mul]
        have h2 := congrArg (· ^ (1 / p)) h1
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hba_pos p) (p := 1 / p),
          ← Real.rpow_mul hba_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ← ENNReal.rpow_mul] at h2
        have hexp : (p - 1) * (1 / p) = 1 / q := by
          dsimp only [q]
          field_simp
        rwa [hexp] at h2
      · intro h
        have h1 := congrArg (· ^ p) h
        rw [ENNReal.ofReal_rpow_of_pos hba_pos (p := p),
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at h1
        have hexp : 1 / q * p = p - 1 := by
          dsimp only [q]
          field_simp
        rw [hexp] at h1
        rw [hinv_ba, hinv_IR]
        calc
          (IR ^ (p - 1))⁻¹
            = (ENNReal.ofReal ((b - a) ^ p))⁻¹ *
                (ENNReal.ofReal ((b - a) ^ p) * (IR ^ (p - 1))⁻¹) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hba_pow_pos.ne' hba_pow_top, one_mul]
          _ = (ENNReal.ofReal ((b - a) ^ p))⁻¹ *
                ((IA * IR ^ (p - 1)) * (IR ^ (p - 1))⁻¹) := by
                rw [h1]
          _ = (ENNReal.ofReal ((b - a) ^ p))⁻¹ * IA := by
                rw [mul_assoc, ENNReal.mul_inv_cancel hIR_pow_pos.ne' hIR_pow_top, mul_one]
    rw [hscale_iff, hholder_iff]
    constructor
    · intro hprop
      let c : ℝ≥0∞ := (IA * IR⁻¹) ^ ((p - 1) / p)
      refine ⟨c, ?_⟩
      filter_upwards [hprop, hA_pos, hA_lt_top] with t ht ht0 ht_top
      have hAt_eq : IA⁻¹ * A t = IR⁻¹ * (A t) ^ (-(1 / (p - 1))) := ht
      have hB_pos : 0 < (A t) ^ (1 / (p - 1)) :=
        ENNReal.rpow_pos ht0 ht_top.ne
      have hB_top : (A t) ^ (1 / (p - 1)) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ht_top.ne).ne
      have hpow_eq : (A t) ^ (p / (p - 1)) = IA * IR⁻¹ := by
        calc
          (A t) ^ (p / (p - 1))
            = (A t) ^ (1 + 1 / (p - 1)) := by
                congr 1
                field_simp
                ring
          _ = A t * (A t) ^ (1 / (p - 1)) := by
                rw [ENNReal.rpow_add _ _ ht0.ne' ht_top.ne, ENNReal.rpow_one]
          _ = IA * (IA⁻¹ * A t) * (A t) ^ (1 / (p - 1)) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel hIA_pos.ne' hIA_top, one_mul]
          _ = IA * (IR⁻¹ * (A t) ^ (-(1 / (p - 1)))) * (A t) ^ (1 / (p - 1)) := by
                rw [hAt_eq]
          _ = IA * IR⁻¹ * ((A t) ^ (-(1 / (p - 1))) * (A t) ^ (1 / (p - 1))) := by
                ring
          _ = IA * IR⁻¹ * 1 := by
                rw [← ENNReal.rpow_add _ _ ht0.ne' ht_top.ne, neg_add_cancel, ENNReal.rpow_zero]
          _ = IA * IR⁻¹ := mul_one _
      have hrpow := congrArg (· ^ ((p - 1) / p)) hpow_eq
      rw [← ENNReal.rpow_mul] at hrpow
      have hexp : p / (p - 1) * ((p - 1) / p) = 1 := by field_simp
      rw [hexp, ENNReal.rpow_one] at hrpow
      exact hrpow
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro hc0
        have hfalse : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
          filter_upwards [hA_pos, hc] with t ht1 ht2
          rw [ht2, hc0] at ht1
          exact (lt_irrefl 0) ht1
        have hvol0 : volume (Ioo a b) = 0 := by
          have h1 : volume.restrict (Ioo a b) univ = 0 := by simpa using ae_iff.mp hfalse
          simpa using h1
        rw [Real.volume_Ioo] at hvol0
        exact hba_ne hvol0
      have hctop : c ≠ ⊤ := by
        intro hctop
        have hfalse : ∀ᵐ t ∂volume.restrict (Ioo a b), False := by
          filter_upwards [hA_lt_top, hc] with t ht1 ht2
          dsimp only [A] at ht1
          rw [ht2, hctop] at ht1
          exact (lt_irrefl ⊤) ht1
        have hvol0 : volume (Ioo a b) = 0 := by
          have h1 : volume.restrict (Ioo a b) univ = 0 := by simpa using ae_iff.mp hfalse
          simpa using h1
        rw [Real.volume_Ioo] at hvol0
        exact hba_ne hvol0
      have hIA_eq : IA = c * ENNReal.ofReal (b - a) := by
        calc
          IA = ∫⁻ _ in Ioo a b, c := lintegral_congr_ae hc
          _ = c * ENNReal.ofReal (b - a) := by rw [setLIntegral_const, Real.volume_Ioo]
      have hIR_eq : IR = c ^ (-(1 / (p - 1))) * ENNReal.ofReal (b - a) := by
        calc
          IR = ∫⁻ _ in Ioo a b, c ^ (-(1 / (p - 1))) := by
                dsimp only [IR]
                rw [reducedResistance_def]
                refine lintegral_congr_ae ?_
                filter_upwards [hc] with t ht
                rw [ht]
          _ = c ^ (-(1 / (p - 1))) * ENNReal.ofReal (b - a) := by
                rw [setLIntegral_const, Real.volume_Ioo]
      have hc_pow_pos : 0 < c ^ (-(1 / (p - 1))) :=
        ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hctop
      have hc_pow_top : c ^ (-(1 / (p - 1))) ≠ ⊤ := by
        rw [show -(1 / (p - 1)) = -(1 / (p - 1)) from rfl, ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hctop).ne'
      filter_upwards [hc] with t ht
      change IA⁻¹ * A t = IR⁻¹ * B t
      dsimp only [A, B]
      rw [ht, hIA_eq, hIR_eq, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop),
        ENNReal.mul_inv (Or.inl hc_pow_pos.ne') (Or.inl hc_pow_top)]
      calc
        c⁻¹ * (ENNReal.ofReal (b - a))⁻¹ * c
          = (ENNReal.ofReal (b - a))⁻¹ * (c⁻¹ * c) := by ring
        _ = (ENNReal.ofReal (b - a))⁻¹ := by
              rw [ENNReal.inv_mul_cancel hc0 hctop, mul_one]
        _ = (ENNReal.ofReal (b - a))⁻¹ *
              ((c ^ (-(1 / (p - 1))))⁻¹ * c ^ (-(1 / (p - 1)))) := by
              rw [ENNReal.inv_mul_cancel hc_pow_pos.ne' hc_pow_top, mul_one]
        _ = (c ^ (-(1 / (p - 1))))⁻¹ * (ENNReal.ofReal (b - a))⁻¹ * c ^ (-(1 / (p - 1))) := by
              ring

end LinearProfileComparison

section OptimalProfileFromFiniteness

variable {n : ℕ}

/-- For any $p > 1$, bounded open set $\Omega \subset \mathbb{R}^n$, Lipschitz phase $\theta$ on
$\overline{\Omega}$, and levels $a < b$, the reduced resistance satisfies
$0 < R_{p,\theta}(a, b)$. -/
theorem reducedResistance_pos_of_lipschitz {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {a b : ℝ} (hab : a < b) :
    0 < reducedResistance p (Ω : Set (EuclideanSpace ℝ (Fin n))) θ a b := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp.le
  have hp_pos : 0 < p := by linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let K : ℝ≥0 := ⟨(b - a)⁻¹, inv_nonneg.mpr hba_pos.le⟩
  have hlip : LipschitzOnWith K (linearProfile a b) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s _ t _
    change |(s - a) / (b - a) - (t - a) / (b - a)| ≤ (b - a)⁻¹ * |s - t|
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hba_pos, div_eq_inv_mul]
  have ha : linearProfile a b a = 0 := by simp [linearProfile_def]
  have hb : linearProfile a b b = 1 := by simp [linearProfile_def, div_self hba_pos.ne']
  obtain ⟨u, hu_val, _⟩ :=
    mem_w1p_comp_phase_and_gradient_ae (p := p) hΩ hθ hab hlip ha hb
  have hdir_lt_top : dirichletEnergy p u < ⊤ := by
    have hint := (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hint
    rw [dirichletEnergy_def, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  have hcap_lt_top : reducedCapacity p (Ω : Set _) θ a b < ⊤ := by
    calc
      reducedCapacity p (Ω : Set _) θ a b
        ≤ reducedEnergy p (Ω : Set _) θ (linearProfile a b) a b :=
            reducedCapacity_le_reducedEnergy_linearProfile p (Ω : Set _) θ hab
      _ = dirichletEnergy p u :=
            (dirichletEnergy_comp_phase_eq_reducedEnergy hp hθ hab hlip ha hb u hu_val).symm
      _ < ⊤ := hdir_lt_top
  by_contra hR0
  rw [not_lt, nonpos_iff_eq_zero] at hR0
  rw [reducedCapacity_eq_rpow_reducedResistance hp Ω.isOpen.measurableSet θ hab, hR0,
    ENNReal.zero_rpow_of_neg (by linarith : 1 - p < 0)] at hcap_lt_top
  exact (lt_irrefl ⊤) hcap_lt_top

/-- **Explicit optimal profile from finiteness of reduced resistance**
(`\label{thm:estructura-problema-reducido}`, `00_intro_capacidad_fase.tex:85-116`): on a bounded
open set $\Omega \subset \mathbb{R}^n$ with Lipschitz phase $\theta$ on $\overline{\Omega}$ and
levels $a < b$, the assumption $R_{p,\theta}(a, b) < \infty$ alone suffices for
$v_*(t) = R_{p,\theta}(a, t) / R_{p,\theta}(a, b)$ to belong to $W^{1,1}(a, b)$, satisfy
$v_*(a) = 0$, $v_*(b) = 1$, and attain $\mathrm{cap}_{p,\theta}(a, b)$. -/
theorem optimalProfile_isW11On_and_minimizes_of_lt_top {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {a b : ℝ} (hab : a < b)
    (hR_top : reducedResistance p (Ω : Set (EuclideanSpace ℝ (Fin n))) θ a b < ⊤) :
    IsW11On a b (optimalProfile p (Ω : Set _) θ a b) ∧
      optimalProfile p (Ω : Set _) θ a b a = 0 ∧
      optimalProfile p (Ω : Set _) θ a b b = 1 ∧
      reducedEnergy p (Ω : Set _) θ (optimalProfile p (Ω : Set _) θ a b) a b =
        reducedCapacity p (Ω : Set _) θ a b :=
  optimalProfile_isW11On_and_minimizes hp Ω.isOpen.measurableSet θ hab
    (reducedResistance_pos_of_lipschitz hp hΩ hθ hab) hR_top

end OptimalProfileFromFiniteness

end Papers.arxiv_2604_11448
