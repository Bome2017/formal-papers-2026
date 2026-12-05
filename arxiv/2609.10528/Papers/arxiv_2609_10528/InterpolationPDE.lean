module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Hsuan Ho, "The Ding--Song--Sun
   inequality via a maximum principle", arXiv:2609.10528, https://arxiv.org/abs/2609.10528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2609_10528.Defs

/-!
# Rank-One Interpolation, Bounded-Support Bounds, and Parabolic Deficit Flow PDE

This module formalizes the rank-one interpolation model, bounded-support single-site bounds,
and the cooperative parabolic PDE system of Section 3.2 (lines 295--392) of Fu-Hsuan Ho,
*The Ding--Song--Sun inequality via a maximum principle* (`arXiv:2609.10528`):

1. **Identification of the time-`t` interpolated model as a ferromagnetic Gibbs model
   (lines 315--317)**:
   - `interpCoupling K w t`: off-diagonal couplings `K_{uv} + t w_u w_v` at time `t` with zero
     diagonal.
   - `isFerromagneticCoupling_interpCoupling`, `interpExponent_eq_gibbsExponent_sub`,
     `interpMeasure_eq_gibbsMeasure`, `interpMagnetization_eq_magnetization`, and
     `interpCov_eq_spinCov`.
2. **Bounded-support single-site measures and coefficient bounds (`\label{eq:bounded-coefficients}`,
   lines 297, 357--362, 385--392)**:
   - `IsBoundedSupportMeasure M μ`: probability measure supported in `[-M, M]`.
   - `deficitDriftQ`, `deficitDriftR`, `deficitCoupling`: coefficients `b_q`, `b_r`, and `c_o` of
     the cooperative parabolic system `\eqref{eq:deficit-flow}`.
   - Global bounds `abs_interpMagnetization_le`, `abs_interpCov_le`,
     `abs_magnetizationDeficit_le`, `abs_deficitDriftQ_le`, `abs_deficitDriftR_le`,
     and `deficitCoupling_le`.
3. **Heat equation and magnetization flow (`\label{eq:magnetization-flow}`, lines 345--365)**:
   - `hasDerivAt_interpPartition_t` and partition function heat equation
     `deriv_interpPartition_t` (`\partial_t Z = \frac{1}{2} \partial_w^2 Z`).
   - `deriv_interpMagnetization_t` (`\label{eq:magnetization-flow}`).
-/

public section

namespace Papers.arxiv_2609_10528

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Identification of the Time-`t` Interpolated Model as a Ferromagnetic Gibbs Model -/

/-- Off-diagonal coupling matrix at interpolation time `t` (Section 3.2, line 315):
`(interpCoupling K w t)_{uv} = K_{uv} + t w_u w_v` for `u ≠ v` and `0` on the diagonal. -/
def interpCoupling {V : Type*} [DecidableEq V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = v then 0 else K u v + t * w u * w v

/-- Definitional expansion of `interpCoupling`. -/
theorem interpCoupling_def {V : Type*} [DecidableEq V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) :
    interpCoupling K w t =
      Matrix.of fun u v ↦ if u = v then 0 else K u v + t * w u * w v := by rfl

@[simp]
theorem interpCoupling_apply {V : Type*} [DecidableEq V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (u v : V) :
    interpCoupling K w t u v = if u = v then 0 else K u v + t * w u * w v := by rfl

/-- If `K` is a ferromagnetic coupling matrix, `0 ≤ t`, and `w ≥ 0`, then `interpCoupling K w t`
is a ferromagnetic coupling matrix (Section 3.2, line 315). -/
theorem isFerromagneticCoupling_interpCoupling {V : Type*} [DecidableEq V]
    {K : Matrix V V ℝ} (hK : IsFerromagneticCoupling K)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {t : ℝ} (ht : 0 ≤ t) :
    IsFerromagneticCoupling (interpCoupling K w t) := by
  rw [isFerromagneticCoupling_iff]
  refine ⟨?_, ?_, fun v ↦ by simp [interpCoupling_apply]⟩
  · ext u v
    by_cases huv : u = v
    · subst huv; simp [interpCoupling_apply]
    · have hvu : v ≠ u := Ne.symm huv
      simp only [Matrix.transpose_apply, interpCoupling_apply, huv, hvu, ↓reduceIte,
        hK.symm_apply v u]
      ring
  · rw [ProbabilityTheory.isFerromagnetic_iff]
    intro u v huv
    simp only [interpCoupling_apply, huv, ↓reduceIte]
    have := hK.nonneg u v; have := hw u; have := hw v
    positivity

/-- Decomposition of the rank-one interpolation exponent `\eqref{eq:interpolation}` into the
Gibbs exponent with couplings `interpCoupling K w t` and the single-site quadratic modification
`-\sum_v \frac{(1 - t) w_v^2}{2} x_v^2` (Section 3.2, lines 315--317). -/
theorem interpExponent_eq_gibbsExponent_sub {V : Type*} [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hK : ∀ v : V, K v v = 0)
    (w : V → ℝ) (t : ℝ) (f x : V → ℝ) :
    interpExponent K w t f x =
      gibbsExponent (interpCoupling K w t) f x -
        ∑ v : V, ((1 - t) * w v ^ 2 / 2) * x v ^ 2 := by
  rw [interpExponent_def, gibbsExponent_def]
  have hdouble :
      (∑ u : V, ∑ v : V, interpCoupling K w t u v * x u * x v) =
        (∑ u : V, ∑ v : V, K u v * x u * x v) +
          t * (∑ v : V, w v * x v) ^ 2 - t * ∑ v : V, w v ^ 2 * x v ^ 2 := by
    have hterm : ∀ u v : V,
        interpCoupling K w t u v * x u * x v =
          K u v * x u * x v + t * ((w u * x u) * (w v * x v)) -
            if u = v then t * (w u ^ 2 * x u ^ 2) else 0 := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp only [interpCoupling_apply, ↓reduceIte, hK u]; ring
      · simp only [interpCoupling_apply, huv, ↓reduceIte]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiag : (∑ u : V, ∑ v : V, if u = v then t * (w u ^ 2 * x u ^ 2) else 0) =
        t * ∑ v : V, w v ^ 2 * x v ^ 2 := by simp [Finset.mul_sum]
    have hsq : (∑ u : V, ∑ v : V, t * ((w u * x u) * (w v * x v))) =
        t * (∑ v : V, w v * x v) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hdiag, hsq]
  have hquad : (∑ v : V, ((1 - t) * w v ^ 2 / 2) * x v ^ 2) =
      ((1 - t) / 2) * ∑ v : V, w v ^ 2 * x v ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hdouble, hquad]; ring

private theorem lintegral_fin_nat_prod_eq_prod {n : ℕ}
    {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hemb :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurableEmbedding
    rw [← hmp.lintegral_comp_emb hemb]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    have hmeas_tail : Measurable (fun x : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (x j)) := by fun_prop
    rw [lintegral_prod_mul (hf 0).aemeasurable hmeas_tail.aemeasurable, ih (fun i ↦ hf i.succ)]

private theorem lintegral_fintype_prod_eq_prod {V : Type*} [Fintype V]
    {μ : V → Measure ℝ} [∀ v, SigmaFinite (μ v)]
    {f : V → ℝ → ℝ≥0∞} (hf : ∀ v, Measurable (f v)) :
    ∫⁻ x : V → ℝ, ∏ v, f v (x v) ∂Measure.pi μ = ∏ v, ∫⁻ x, f v x ∂μ v := by
  let e := (Fintype.equivFin V).symm
  have hmp := measurePreserving_piCongrLeft μ e
  have hemb := (MeasurableEquiv.piCongrLeft (fun _ : V ↦ ℝ) e).measurableEmbedding
  rw [← hmp.lintegral_comp_emb hemb]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    lintegral_fin_nat_prod_eq_prod (fun i ↦ hf (e i))]

private theorem pi_withDensity_ofReal {V : Type*} [Fintype V]
    (μ : V → Measure ℝ) [∀ v, SigmaFinite (μ v)]
    {ρ : V → ℝ → ℝ} (hρ_meas : ∀ v, Measurable (ρ v)) (hρ_nn : ∀ v y, 0 ≤ ρ v y) :
    Measure.pi (fun v ↦ (μ v).withDensity (fun y ↦ ENNReal.ofReal (ρ v y))) =
      (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (∏ v : V, ρ v (x v))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind :
      (Set.univ.pi s).indicator (fun x : V → ℝ ↦ ENNReal.ofReal (∏ v : V, ρ v (x v))) =
        fun x : V → ℝ ↦ ∏ v : V, (s v).indicator (fun y ↦ ENNReal.ofReal (ρ v y)) (x v) := by
    ext x
    have hprod_ofReal :
        ENNReal.ofReal (∏ v : V, ρ v (x v)) = ∏ v : V, ENNReal.ofReal (ρ v (x v)) :=
      ENNReal.ofReal_prod_of_nonneg fun v _ ↦ hρ_nn v (x v)
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, hprod_ofReal]
      exact Finset.prod_congr rfl fun v _ ↦
        (Set.indicator_of_mem (hx v trivial) (fun y ↦ ENNReal.ofReal (ρ v y))).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      rcases hx with ⟨v, hv⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (Set.indicator_of_notMem hv _)).symm
  rw [hind,
    lintegral_fintype_prod_eq_prod (fun v ↦ ((hρ_meas v).ennreal_ofReal).indicator (hs v))]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [lintegral_indicator (hs v), ← withDensity_apply _ (hs v)]

/-- Identification of the interpolated partition function `interpPartition K w ν t f` with the
Gibbs partition function of `interpCoupling K w t` under the quadratically tilted single-site
measures `quadraticTiltMeasure (ν v) ((1 - t) * w v ^ 2 / 2)` (Section 3.2, lines 315--317). -/
theorem gibbsPartition_interpCoupling_eq {V : Type*} [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hK : ∀ v : V, K v v = 0)
    (w : V → ℝ) (ν : V → Measure ℝ) [∀ v, SigmaFinite (ν v)] (t : ℝ) (f : V → ℝ)
    (hZ : ∀ v : V, 0 < ∫ y, Real.exp (-((1 - t) * w v ^ 2 / 2) * y ^ 2) ∂ν v) :
    gibbsPartition (interpCoupling K w t)
      (fun v ↦ quadraticTiltMeasure (ν v) ((1 - t) * w v ^ 2 / 2)) f =
      interpPartition K w ν t f /
        ∏ v : V, ∫ y, Real.exp (-((1 - t) * w v ^ 2 / 2) * y ^ 2) ∂ν v := by
  let c : V → ℝ := fun v ↦ (1 - t) * w v ^ 2 / 2
  let Z : V → ℝ := fun v ↦ ∫ y, Real.exp (-c v * y ^ 2) ∂ν v
  let ρ : V → ℝ → ℝ := fun v y ↦ Real.exp (-c v * y ^ 2) / Z v
  have hρ_meas : ∀ v : V, Measurable (ρ v) := fun v ↦ by unfold ρ; fun_prop
  have hρ_nn : ∀ (v : V) (y : ℝ), 0 ≤ ρ v y := fun v y ↦
    div_nonneg (Real.exp_pos _).le (hZ v).le
  have hpi :
      Measure.pi (fun v ↦ quadraticTiltMeasure (ν v) (c v)) =
        (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (∏ v : V, ρ v (x v))) := by
    simp_rw [quadraticTiltMeasure_def]; exact pi_withDensity_ofReal ν hρ_meas hρ_nn
  have hprod_meas : Measurable (fun x : V → ℝ ↦ ∏ v : V, ρ v (x v)) := by fun_prop
  have hprod_nn : ∀ x : V → ℝ, 0 ≤ ∏ v : V, ρ v (x v) :=
    fun x ↦ Finset.prod_nonneg fun v _ ↦ hρ_nn v (x v)
  rw [gibbsPartition_def, hpi,
    TauCeti.Probability.integral_withDensity_ofReal hprod_meas.aemeasurable
      (Eventually.of_forall hprod_nn)]
  have hcongr :
      (fun x : V → ℝ ↦ (∏ v : V, ρ v (x v)) • gibbsWeight (interpCoupling K w t) f x) =
        fun x : V → ℝ ↦ interpWeight K w t f x / ∏ v : V, Z v := by
    ext x
    have hprod_eq : (∏ v : V, ρ v (x v)) =
        Real.exp (-∑ v : V, c v * x v ^ 2) / ∏ v : V, Z v := by
      simp only [ρ, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, neg_mul]
    rw [smul_eq_mul, hprod_eq, interpWeight_def, interpExponent_eq_gibbsExponent_sub hK,
      sub_eq_add_neg, Real.exp_add, ← gibbsWeight_def]
    ring
  rw [hcongr, MeasureTheory.integral_div, ← interpPartition_def]

/-- The time-`t` rank-one interpolated Gibbs measure `interpMeasure K w ν t f` coincides with the
ferromagnetic Gibbs measure `gibbsMeasure` for couplings `interpCoupling K w t` and single-site
measures `quadraticTiltMeasure (ν v) ((1 - t) * w v ^ 2 / 2)` (Section 3.2, lines 315--317). -/
theorem interpMeasure_eq_gibbsMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hK : ∀ v : V, K v v = 0)
    (w : V → ℝ) (ν : V → Measure ℝ) [∀ v, SigmaFinite (ν v)] (t : ℝ) (f : V → ℝ)
    (hZ : ∀ v : V, 0 < ∫ y, Real.exp (-((1 - t) * w v ^ 2 / 2) * y ^ 2) ∂ν v) :
    interpMeasure K w ν t f =
      gibbsMeasure (interpCoupling K w t)
        (fun v ↦ quadraticTiltMeasure (ν v) ((1 - t) * w v ^ 2 / 2)) f := by
  let c : V → ℝ := fun v ↦ (1 - t) * w v ^ 2 / 2
  let Z : V → ℝ := fun v ↦ ∫ y, Real.exp (-c v * y ^ 2) ∂ν v
  let ρ : V → ℝ → ℝ := fun v y ↦ Real.exp (-c v * y ^ 2) / Z v
  have hρ_meas : ∀ v : V, Measurable (ρ v) := fun v ↦ by unfold ρ; fun_prop
  have hρ_nn : ∀ (v : V) (y : ℝ), 0 ≤ ρ v y := fun v y ↦
    div_nonneg (Real.exp_pos _).le (hZ v).le
  have hpi :
      Measure.pi (fun v ↦ quadraticTiltMeasure (ν v) (c v)) =
        (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (∏ v : V, ρ v (x v))) := by
    simp_rw [quadraticTiltMeasure_def]; exact pi_withDensity_ofReal ν hρ_meas hρ_nn
  have hprod_meas : Measurable (fun x : V → ℝ ↦ ∏ v : V, ρ v (x v)) := by fun_prop
  have hprod_nn : ∀ x : V → ℝ, 0 ≤ ∏ v : V, ρ v (x v) :=
    fun x ↦ Finset.prod_nonneg fun v _ ↦ hρ_nn v (x v)
  have hZprod_pos : 0 < ∏ v : V, Z v := Finset.prod_pos fun v _ ↦ hZ v
  rw [gibbsMeasure_def, gibbsPartition_interpCoupling_eq hK w ν t f hZ]
  change _ = ((Measure.pi fun v ↦ quadraticTiltMeasure (ν v) (c v)).withDensity
      fun x ↦ ENNReal.ofReal
        (gibbsWeight (interpCoupling K w t) f x / (interpPartition K w ν t f / ∏ v : V, Z v)))
  rw [hpi,
    ← withDensity_mul (Measure.pi ν) hprod_meas.ennreal_ofReal
      ((continuous_gibbsWeight (interpCoupling K w t) f).measurable.div_const _).ennreal_ofReal,
    interpMeasure_def]
  congr 1; ext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hprod_nn x)]
  congr 1
  have hprod_eq : (∏ v : V, ρ v (x v)) =
      Real.exp (-∑ v : V, c v * x v ^ 2) / ∏ v : V, Z v := by
    simp only [ρ, Finset.prod_div_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, neg_mul]
  have hexp_eq : interpWeight K w t f x =
      gibbsWeight (interpCoupling K w t) f x * Real.exp (-∑ v : V, c v * x v ^ 2) := by
    rw [interpWeight_def, interpExponent_eq_gibbsExponent_sub hK, sub_eq_add_neg,
      Real.exp_add, ← gibbsWeight_def]
  rw [hprod_eq, hexp_eq]
  have hne : (∏ v : V, Z v) ≠ 0 := hZprod_pos.ne'
  field_simp [hne]

/-- The interpolated magnetization `interpMagnetization K w ν o t f` coincides with the Gibbs
magnetization of `interpCoupling K w t` under the quadratically tilted single-site measures
(Section 3.2, lines 315--317). -/
theorem interpMagnetization_eq_magnetization {V : Type*} [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hK : ∀ v : V, K v v = 0)
    (w : V → ℝ) (ν : V → Measure ℝ) [∀ v, SigmaFinite (ν v)] (o : V) (t : ℝ) (f : V → ℝ)
    (hZ : ∀ v : V, 0 < ∫ y, Real.exp (-((1 - t) * w v ^ 2 / 2) * y ^ 2) ∂ν v) :
    interpMagnetization K w ν o t f =
      magnetization (interpCoupling K w t)
        (fun v ↦ quadraticTiltMeasure (ν v) ((1 - t) * w v ^ 2 / 2)) o f := by
  rw [interpMagnetization_def, magnetization_def, interpMeasure_eq_gibbsMeasure hK w ν t f hZ]

/-- The interpolated covariance `interpCov K w ν t f o v` coincides with the Gibbs spin-spin
covariance `spinCov` of `interpCoupling K w t` under the quadratically tilted single-site measures
(Section 3.2, lines 315--317). -/
theorem interpCov_eq_spinCov {V : Type*} [Fintype V] [DecidableEq V]
    {K : Matrix V V ℝ} (hK : ∀ v : V, K v v = 0)
    (w : V → ℝ) (ν : V → Measure ℝ) [∀ v, SigmaFinite (ν v)] (t : ℝ) (f : V → ℝ) (o v : V)
    (hZ : ∀ u : V, 0 < ∫ y, Real.exp (-((1 - t) * w u ^ 2 / 2) * y ^ 2) ∂ν u) :
    interpCov K w ν t f o v =
      spinCov (interpCoupling K w t)
        (fun u ↦ quadraticTiltMeasure (ν u) ((1 - t) * w u ^ 2 / 2)) f o v := by
  rw [interpCov_def, spinCov_def, interpMeasure_eq_gibbsMeasure hK w ν t f hZ]

/-! ### 2. Bounded-Support Single-Site Measures and Coefficient Bounds -/

/-- Predicate stating that a single-site Borel probability measure `\mu` on `ℝ` is supported in
`[-M, M]` (Section 3.2, line 297). -/
def IsBoundedSupportMeasure (M : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc (-M) M)ᶜ = 0

/-- Definitional expansion of `IsBoundedSupportMeasure`. -/
theorem isBoundedSupportMeasure_def (M : ℝ) (μ : Measure ℝ) :
    IsBoundedSupportMeasure M μ = (IsProbabilityMeasure μ ∧ μ (Set.Icc (-M) M)ᶜ = 0) := by rfl

@[simp]
theorem isBoundedSupportMeasure_iff {M : ℝ} {μ : Measure ℝ} :
    IsBoundedSupportMeasure M μ ↔ IsProbabilityMeasure μ ∧ μ (Set.Icc (-M) M)ᶜ = 0 := by rfl

theorem IsBoundedSupportMeasure.isProbabilityMeasure {M : ℝ} {μ : Measure ℝ}
    (h : IsBoundedSupportMeasure M μ) : IsProbabilityMeasure μ := h.1

theorem IsBoundedSupportMeasure.measure_Icc_compl_eq_zero {M : ℝ} {μ : Measure ℝ}
    (h : IsBoundedSupportMeasure M μ) : μ (Set.Icc (-M) M)ᶜ = 0 := h.2

theorem IsBoundedSupportMeasure.ae_mem_Icc {M : ℝ} {μ : Measure ℝ}
    (h : IsBoundedSupportMeasure M μ) : ∀ᵐ x ∂μ, x ∈ Set.Icc (-M) M := by
  rw [ae_iff]; exact h.2

theorem IsBoundedSupportMeasure.ae_abs_le {M : ℝ} {μ : Measure ℝ}
    (h : IsBoundedSupportMeasure M μ) : ∀ᵐ x ∂μ, |x| ≤ M := by
  filter_upwards [h.ae_mem_Icc] with x hx using abs_le.mpr hx

theorem IsBoundedSupportMeasure.quadraticTiltPartition_pos {M : ℝ} {μ : Measure ℝ}
    (h : IsBoundedSupportMeasure M μ) (c : ℝ) :
    0 < ∫ y, Real.exp (-c * y ^ 2) ∂μ := by
  have : IsProbabilityMeasure μ := h.1
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) := by fun_prop
  have hK : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨B, hB⟩ :=
    hK.exists_bound_of_continuousOn (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2)) hcont.continuousOn
  have hint : Integrable (fun y ↦ Real.exp (-c * y ^ 2)) μ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable B ?_
    filter_upwards [h.ae_mem_Icc] with y hy using hB y hy
  rw [← MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) ∩ Set.univ = Set.univ := by
      ext y; simp [Function.mem_support, Real.exp_ne_zero]
    rw [hsupp, measure_univ]; exact zero_lt_one
  · exact Eventually.of_forall fun y ↦ (Real.exp_pos _).le
  · exact hint.integrableOn

theorem IsBoundedSupportMeasure.quadraticTiltMeasure {M : ℝ} {μ : Measure ℝ}
    (h : IsBoundedSupportMeasure M μ) (c : ℝ) :
    IsBoundedSupportMeasure M (quadraticTiltMeasure μ c) := by
  have : IsProbabilityMeasure μ := h.1
  have hZ : 0 < ∫ y, Real.exp (-c * y ^ 2) ∂μ := h.quadraticTiltPartition_pos c
  have hcont : Continuous (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) := by fun_prop
  have hK : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨B, hB⟩ :=
    hK.exists_bound_of_continuousOn (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2)) hcont.continuousOn
  have hint : Integrable (fun y ↦ Real.exp (-c * y ^ 2)) μ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable B ?_
    filter_upwards [h.ae_mem_Icc] with y hy using hB y hy
  have hdens_int : Integrable (fun y ↦ Real.exp (-c * y ^ 2) / ∫ z, Real.exp (-c * z ^ 2) ∂μ) μ :=
    hint.div_const _
  have hdens_nn : ∀ y, 0 ≤ Real.exp (-c * y ^ 2) / ∫ z, Real.exp (-c * z ^ 2) ∂μ :=
    fun y ↦ div_nonneg (Real.exp_pos _).le hZ.le
  refine ⟨⟨?_⟩, ?_⟩
  · rw [quadraticTiltMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdens_int (Eventually.of_forall hdens_nn),
      MeasureTheory.integral_div, div_self hZ.ne', ENNReal.ofReal_one]
  · rw [quadraticTiltMeasure_def]; exact withDensity_absolutelyContinuous μ _ h.2

/-- If every single-site measure `\nu_v` is supported in `[-M, M]`, then the product measure
`Measure.pi ν` assigns measure zero to the complement of `[-M, M]^V`. -/
theorem pi_measure_Icc_compl_eq_zero {V : Type*} [Fintype V] {M : ℝ} {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) :
    (Measure.pi ν) (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M)ᶜ = 0 := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).1
  have hcompl :
      (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M)ᶜ ⊆
        ⋃ v : V, Function.eval v ⁻¹' (Set.Icc (-M) M)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    rcases hx with ⟨v, hv⟩
    exact Set.mem_iUnion.mpr ⟨v, hv⟩
  exact measure_mono_null hcompl
    (measure_iUnion_null fun v ↦ Measure.pi_eval_preimage_null ν (hν v).2)

/-- If every single-site measure `\nu_v` is supported in `[-M, M]`, then almost surely under
`Measure.pi ν` every spin coordinate satisfies `|x_v| ≤ M`. -/
theorem ae_abs_le_of_isBoundedSupportMeasure {V : Type*} [Fintype V] {M : ℝ} {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) :
    ∀ᵐ x ∂Measure.pi ν, ∀ v : V, |x v| ≤ M := by
  have hmem : ∀ᵐ x ∂Measure.pi ν, x ∈ Set.univ.pi fun _ : V ↦ Set.Icc (-M) M := by
    rw [ae_iff]; exact pi_measure_Icc_compl_eq_zero hν
  filter_upwards [hmem] with x hx v using abs_le.mpr (hx v trivial)

private theorem integrable_of_continuous_of_isBoundedSupportMeasure
    {V : Type*} [Fintype V] {M : ℝ} {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v))
    {F : (V → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F (Measure.pi ν) := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).1
  have hK : IsCompact (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := F) hF.continuousOn
  have hmem : ∀ᵐ x ∂Measure.pi ν, x ∈ Set.univ.pi fun _ : V ↦ Set.Icc (-M) M := by
    rw [ae_iff]; exact pi_measure_Icc_compl_eq_zero hν
  refine Integrable.of_bound hF.aestronglyMeasurable C ?_
  filter_upwards [hmem] with x hx using hC x hx

private theorem continuous_interpExponent {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) :
    Continuous (interpExponent K w t f) := by
  rw [funext (interpExponent_def K w t f)]; fun_prop

private theorem continuous_interpWeight {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) :
    Continuous (interpWeight K w t f) := by
  rw [funext (interpWeight_def K w t f)]
  exact Real.continuous_exp.comp (continuous_interpExponent K w t f)

private theorem interpWeight_nonneg {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f x : V → ℝ) :
    0 ≤ interpWeight K w t f x :=
  (interpWeight_pos K w t f x).le

/-- Under bounded-support single-site measures, the interpolated partition function
`interpPartition K w ν t f` is strictly positive. -/
theorem interpPartition_pos {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) :
    0 < interpPartition K w ν t f := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).1
  have hint : Integrable (interpWeight K w t f) (Measure.pi ν) :=
    integrable_of_continuous_of_isBoundedSupportMeasure hν (continuous_interpWeight K w t f)
  rw [interpPartition_def, ← MeasureTheory.setIntegral_univ,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (interpWeight K w t f) ∩ Set.univ = Set.univ := by
      ext x; simp [Function.mem_support, (interpWeight_pos K w t f x).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  · exact Eventually.of_forall fun x ↦ interpWeight_nonneg K w t f x
  · exact hint.integrableOn

/-- Under bounded-support single-site measures, `interpMeasure K w ν t f` is a probability
measure. -/
theorem isProbabilityMeasure_interpMeasure {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) :
    IsProbabilityMeasure (interpMeasure K w ν t f) := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).1
  have hZ : 0 < interpPartition K w ν t f := interpPartition_pos K w hν t f
  have hint : Integrable (interpWeight K w t f) (Measure.pi ν) :=
    integrable_of_continuous_of_isBoundedSupportMeasure hν (continuous_interpWeight K w t f)
  have hdens_int :
      Integrable (fun x ↦ interpWeight K w t f x / interpPartition K w ν t f) (Measure.pi ν) :=
    hint.div_const _
  have hdens_nn : ∀ x, 0 ≤ interpWeight K w t f x / interpPartition K w ν t f :=
    fun x ↦ div_nonneg (interpWeight_nonneg K w t f x) hZ.le
  refine ⟨?_⟩
  rw [interpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hdens_int (Eventually.of_forall hdens_nn),
    MeasureTheory.integral_div, ← interpPartition_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- Integration against `interpMeasure K w ν t f` in terms of `interpWeight` and
`interpPartition`. -/
theorem integral_interpMeasure {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (t : ℝ) (f : V → ℝ)
    (F : (V → ℝ) → ℝ) :
    ∫ x, F x ∂interpMeasure K w ν t f =
      (∫ x, F x * interpWeight K w t f x ∂Measure.pi ν) / interpPartition K w ν t f := by
  have hZ : 0 ≤ interpPartition K w ν t f := by
    rw [interpPartition_def]; exact integral_nonneg fun x ↦ interpWeight_nonneg K w t f x
  have hmeas : AEMeasurable (fun x ↦ interpWeight K w t f x / interpPartition K w ν t f)
      (Measure.pi ν) :=
    ((continuous_interpWeight K w t f).measurable.div_const _).aemeasurable
  have hnn : ∀ x, 0 ≤ interpWeight K w t f x / interpPartition K w ν t f :=
    fun x ↦ div_nonneg (interpWeight_nonneg K w t f x) hZ
  rw [interpMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hmeas (Eventually.of_forall hnn)]
  have hcongr : (fun x ↦ (interpWeight K w t f x / interpPartition K w ν t f) • F x) =
      fun x ↦ (F x * interpWeight K w t f x) / interpPartition K w ν t f := by
    ext x; rw [smul_eq_mul]; ring
  rw [hcongr, MeasureTheory.integral_div]

private theorem ae_abs_le_interpMeasure {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) :
    ∀ᵐ x ∂interpMeasure K w ν t f, ∀ v : V, |x v| ≤ M := by
  rw [interpMeasure_def]
  exact withDensity_absolutelyContinuous (Measure.pi ν) _ (ae_abs_le_of_isBoundedSupportMeasure hν)

private theorem integrable_interpMeasure_of_continuous {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ)
    {F : (V → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F (interpMeasure K w ν t f) := by
  have hZ : 0 ≤ interpPartition K w ν t f := by
    rw [interpPartition_def]; exact integral_nonneg fun x ↦ interpWeight_nonneg K w t f x
  have hmeas : AEMeasurable (fun x ↦ interpWeight K w t f x / interpPartition K w ν t f)
      (Measure.pi ν) :=
    ((continuous_interpWeight K w t f).measurable.div_const _).aemeasurable
  have hnn : ∀ x, 0 ≤ interpWeight K w t f x / interpPartition K w ν t f :=
    fun x ↦ div_nonneg (interpWeight_nonneg K w t f x) hZ
  rw [interpMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas (Eventually.of_forall hnn)]
  exact integrable_of_continuous_of_isBoundedSupportMeasure hν
    (((continuous_interpWeight K w t f).div_const _).smul hF)

private theorem memLp_two_eval_interpMeasure {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) (o : V) :
    MemLp (fun x : V → ℝ ↦ x o) 2 (interpMeasure K w ν t f) := by
  have : IsProbabilityMeasure (interpMeasure K w ν t f) :=
    isProbabilityMeasure_interpMeasure K w hν t f
  refine MemLp.of_bound (continuous_apply o).aestronglyMeasurable M ?_
  filter_upwards [ae_abs_le_interpMeasure K w hν t f] with x hx using hx o

/-- Under single-site measures supported in `[-M, M]`, the interpolated magnetization satisfies
`|m_o(t, f)| ≤ M` (Section 3.2, line 385). -/
theorem abs_interpMagnetization_le {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) :
    |interpMagnetization K w ν o t f| ≤ M := by
  have : IsProbabilityMeasure (interpMeasure K w ν t f) :=
    isProbabilityMeasure_interpMeasure K w hν t f
  rw [interpMagnetization_def, ← Real.norm_eq_abs]
  calc
    ‖∫ x, x o ∂interpMeasure K w ν t f‖ ≤ ∫ x, ‖x o‖ ∂interpMeasure K w ν t f :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : V → ℝ, M ∂interpMeasure K w ν t f := by
      refine integral_mono_ae
        (integrable_interpMeasure_of_continuous K w hν t f (continuous_apply o)).norm
        (integrable_const M) ?_
      filter_upwards [ae_abs_le_interpMeasure K w hν t f] with x hx
      simpa [Real.norm_eq_abs] using hx o
    _ = M := by simp

/-- Under single-site measures supported in `[-M, M]`, the interpolated spin-spin covariance
satisfies `|\Cov_{t, f}(x_o, x_v)| ≤ M^2` (Section 3.2, lines 385--386). -/
theorem abs_interpCov_le {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) (o v : V) :
    |interpCov K w ν t f o v| ≤ M ^ 2 := by
  have : IsProbabilityMeasure (interpMeasure K w ν t f) :=
    isProbabilityMeasure_interpMeasure K w hν t f
  let μ := interpMeasure K w ν t f
  have hvar_le : ∀ u : V, ∫ x : V → ℝ, (x u - ∫ y : V → ℝ, y u ∂μ) ^ 2 ∂μ ≤ M ^ 2 := fun u ↦ by
    have hXu : MemLp (fun x : V → ℝ ↦ x u) 2 μ := memLp_two_eval_interpMeasure K w hν t f u
    have hcov_self : ∫ x : V → ℝ, (x u - ∫ y : V → ℝ, y u ∂μ) ^ 2 ∂μ =
        (∫ x : V → ℝ, x u ^ 2 ∂μ) - (∫ y : V → ℝ, y u ∂μ) ^ 2 := by
      simpa [ProbabilityTheory.covariance, sq, Pi.mul_apply] using
        ProbabilityTheory.covariance_eq_sub hXu hXu
    rw [hcov_self]
    have hsq_le : ∫ x : V → ℝ, x u ^ 2 ∂μ ≤ M ^ 2 := by
      calc
        ∫ x : V → ℝ, x u ^ 2 ∂μ ≤ ∫ _ : V → ℝ, M ^ 2 ∂μ := by
          refine integral_mono_ae
            (integrable_interpMeasure_of_continuous K w hν t f ((continuous_apply u).pow 2))
            (integrable_const (M ^ 2)) ?_
          filter_upwards [ae_abs_le_interpMeasure K w hν t f] with x hx
          have hxu : |x u| ≤ M := hx u
          have : 0 ≤ M := (abs_nonneg (x u)).trans hxu
          nlinarith [abs_le.mp hxu]
        _ = M ^ 2 := by simp
    linarith [sq_nonneg (∫ y : V → ℝ, y u ∂μ)]
  rw [interpCov_def, ProbabilityTheory.covariance, ← Real.norm_eq_abs]
  have hint_o : Integrable (fun x : V → ℝ ↦ (x o - ∫ y : V → ℝ, y o ∂μ) ^ 2) μ :=
    integrable_interpMeasure_of_continuous K w hν t f (by fun_prop)
  have hint_v : Integrable (fun x : V → ℝ ↦ (x v - ∫ y : V → ℝ, y v ∂μ) ^ 2) μ :=
    integrable_interpMeasure_of_continuous K w hν t f (by fun_prop)
  have hint_prod : Integrable
      (fun x : V → ℝ ↦ (x o - ∫ y : V → ℝ, y o ∂μ) * (x v - ∫ y : V → ℝ, y v ∂μ)) μ :=
    integrable_interpMeasure_of_continuous K w hν t f (by fun_prop)
  calc
    ‖∫ x : V → ℝ, (x o - ∫ y : V → ℝ, y o ∂μ) * (x v - ∫ y : V → ℝ, y v ∂μ) ∂μ‖ ≤
        ∫ x : V → ℝ, ‖(x o - ∫ y : V → ℝ, y o ∂μ) * (x v - ∫ y : V → ℝ, y v ∂μ)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : V → ℝ,
          ((x o - ∫ y : V → ℝ, y o ∂μ) ^ 2 + (x v - ∫ y : V → ℝ, y v ∂μ) ^ 2) / 2 ∂μ := by
      refine integral_mono_ae hint_prod.norm ((hint_o.add hint_v).div_const 2)
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, abs_le]
      have h1 := sq_nonneg (x o - (∫ y : V → ℝ, y o ∂μ) - (x v - ∫ y : V → ℝ, y v ∂μ))
      have h2 := sq_nonneg (x o - (∫ y : V → ℝ, y o ∂μ) + (x v - ∫ y : V → ℝ, y v ∂μ))
      constructor <;> linarith
    _ = ((∫ x : V → ℝ, (x o - ∫ y : V → ℝ, y o ∂μ) ^ 2 ∂μ) +
          (∫ x : V → ℝ, (x v - ∫ y : V → ℝ, y v ∂μ) ^ 2 ∂μ)) / 2 := by
      rw [MeasureTheory.integral_div, integral_add hint_o hint_v]
    _ ≤ (M ^ 2 + M ^ 2) / 2 := by linarith [hvar_le o, hvar_le v]
    _ = M ^ 2 := by ring

/-- First-order `q`-drift coefficient `b_q = \frac{1}{2} w \cdot (m^+ + m^-)` in the parabolic
deficit equation `\eqref{eq:deficit-flow}` (Section 3.2, line 359). -/
noncomputable def deficitDriftQ {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ) (t q r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, w v *
    (interpMagnetization K w ν v t (k + (q + r) • w + g) +
      interpMagnetization K w ν v t (k + (q - r) • w - g))

/-- Definitional expansion of `deficitDriftQ`. -/
theorem deficitDriftQ_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ) (t q r : ℝ) :
    deficitDriftQ K w ν k g t q r =
      (1 / 2 : ℝ) * ∑ v : V, w v *
        (interpMagnetization K w ν v t (k + (q + r) • w + g) +
          interpMagnetization K w ν v t (k + (q - r) • w - g)) := by rfl

/-- First-order `r`-drift coefficient `b_r = \frac{1}{2} w \cdot (m^+ - m^-)` in the parabolic
deficit equation `\eqref{eq:deficit-flow}` (Section 3.2, line 360). -/
noncomputable def deficitDriftR {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ) (t q r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : V, w v *
    (interpMagnetization K w ν v t (k + (q + r) • w + g) -
      interpMagnetization K w ν v t (k + (q - r) • w - g))

/-- Definitional expansion of `deficitDriftR`. -/
theorem deficitDriftR_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ) (t q r : ℝ) :
    deficitDriftR K w ν k g t q r =
      (1 / 2 : ℝ) * ∑ v : V, w v *
        (interpMagnetization K w ν v t (k + (q + r) • w + g) -
          interpMagnetization K w ν v t (k + (q - r) • w - g)) := by rfl

/-- Cooperative zeroth-order coupling coefficient
`c_o = \sum_v w_v \Cov_{t, k + q w}(x_o, x_v)` in `\eqref{eq:deficit-flow}` and
`\eqref{eq:cooperative}` (Section 3.2, lines 361, 381). -/
noncomputable def deficitCoupling {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k : V → ℝ) (o : V) (t q : ℝ) : ℝ :=
  ∑ v : V, w v * interpCov K w ν t (k + q • w) o v

/-- Definitional expansion of `deficitCoupling`. -/
theorem deficitCoupling_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k : V → ℝ) (o : V) (t q : ℝ) :
    deficitCoupling K w ν k o t q = ∑ v : V, w v * interpCov K w ν t (k + q • w) o v := by rfl

/-- Global bound `|D_o(t, q, r)| ≤ 4 M` from `\eqref{eq:bounded-coefficients}`
(Section 3.2, line 389). -/
theorem abs_magnetizationDeficit_le {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (o : V) (t q r : ℝ) :
    |magnetizationDeficit K w ν k g o t q r| ≤ 4 * M := by
  rw [magnetizationDeficit_def]
  have h0 := abs_interpMagnetization_le K w hν o t (k + q • w)
  have hp := abs_interpMagnetization_le K w hν o t (k + (q + r) • w + g)
  have hm := abs_interpMagnetization_le K w hν o t (k + (q - r) • w - g)
  rw [abs_le] at h0 hp hm ⊢; constructor <;> linarith

/-- Global bound `|b_q| ≤ M \sum_v w_v` from `\eqref{eq:bounded-coefficients}`
(Section 3.2, line 390). -/
theorem abs_deficitDriftQ_le {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (t q r : ℝ) :
    |deficitDriftQ K w ν k g t q r| ≤ M * ∑ v : V, w v := by
  rw [deficitDriftQ_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum :
      |∑ v : V, w v * (interpMagnetization K w ν v t (k + (q + r) • w + g) +
        interpMagnetization K w ν v t (k + (q - r) • w - g))| ≤ ∑ v : V, w v * (2 * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hw v)]
    have hp := abs_interpMagnetization_le K w hν v t (k + (q + r) • w + g)
    have hm := abs_interpMagnetization_le K w hν v t (k + (q - r) • w - g)
    have htr := abs_add_le (interpMagnetization K w ν v t (k + (q + r) • w + g))
      (interpMagnetization K w ν v t (k + (q - r) • w - g))
    exact mul_le_mul_of_nonneg_left (by linarith) (hw v)
  have hfactor : (∑ v : V, w v * (2 * M)) = (2 * M) * ∑ v : V, w v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- Global bound `|b_r| ≤ M \sum_v w_v` from `\eqref{eq:bounded-coefficients}`
(Section 3.2, line 390). -/
theorem abs_deficitDriftR_le {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (t q r : ℝ) :
    |deficitDriftR K w ν k g t q r| ≤ M * ∑ v : V, w v := by
  rw [deficitDriftR_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum :
      |∑ v : V, w v * (interpMagnetization K w ν v t (k + (q + r) • w + g) -
        interpMagnetization K w ν v t (k + (q - r) • w - g))| ≤ ∑ v : V, w v * (2 * M) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hw v)]
    have hp := abs_interpMagnetization_le K w hν v t (k + (q + r) • w + g)
    have hm := abs_interpMagnetization_le K w hν v t (k + (q - r) • w - g)
    have htr := abs_sub (interpMagnetization K w ν v t (k + (q + r) • w + g))
      (interpMagnetization K w ν v t (k + (q - r) • w - g))
    exact mul_le_mul_of_nonneg_left (by linarith) (hw v)
  have hfactor : (∑ v : V, w v * (2 * M)) = (2 * M) * ∑ v : V, w v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- Global upper bound `c_o ≤ M^2 \sum_v w_v` from `\eqref{eq:bounded-coefficients}`
(Section 3.2, line 391). -/
theorem deficitCoupling_le {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k : V → ℝ) (o : V) (t q : ℝ) :
    deficitCoupling K w ν k o t q ≤ M ^ 2 * ∑ v : V, w v := by
  rw [deficitCoupling_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [mul_comm (M ^ 2) (w v)]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_interpCov_le K w hν t (k + q • w) o v)) (hw v)

/-! ### 3. Heat Equation and Magnetization Flow -/

private theorem hasDerivAt_integral_pi_of_isBoundedSupportMeasure
    {V : Type*} [Fintype V] {M : ℝ} {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) {F F' : ℝ → (V → ℝ) → ℝ}
    (hF : Continuous F.uncurry) (hF' : Continuous F'.uncurry)
    (hderiv : ∀ (x : V → ℝ) (s : ℝ), HasDerivAt (fun r ↦ F r x) (F' s x) s) (t₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, F s x ∂Measure.pi ν) (∫ x, F' t₀ x ∂Measure.pi ν) t₀ := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).1
  let u : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  have hu : u ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  let K : Set (V → ℝ) := Set.univ.pi fun _ : V ↦ Set.Icc (-M) M
  have hK : IsCompact (u ×ˢ K) := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := F'.uncurry) hF'.continuousOn
  have hmem : ∀ᵐ x ∂Measure.pi ν, x ∈ K := by rw [ae_iff]; exact pi_measure_Icc_compl_eq_zero hν
  have hF_cont : ∀ s : ℝ, Continuous (F s) :=
    fun s ↦ hF.comp (continuous_const.prodMk continuous_id)
  have hF'_cont : Continuous (F' t₀) := hF'.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C) hu
    (Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
    (integrable_of_continuous_of_isBoundedSupportMeasure hν (hF_cont t₀))
    hF'_cont.aestronglyMeasurable ?_ (integrable_const C)
    (Eventually.of_forall fun x s _ ↦ hderiv x s)).2
  filter_upwards [hmem] with x hx s hs using hC (s, x) ⟨hs, hx⟩

private theorem continuous_integral_pi_of_isBoundedSupportMeasure
    {P V : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]
    [Fintype V] {M : ℝ} {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v))
    {F : P → (V → ℝ) → ℝ} (hF : Continuous F.uncurry) :
    Continuous (fun p ↦ ∫ x, F p x ∂Measure.pi ν) := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).1
  rw [continuous_iff_continuousAt]; intro p₀
  obtain ⟨u, hu_comp, hu_nhds⟩ := exists_compact_mem_nhds p₀
  let K : Set (V → ℝ) := Set.univ.pi fun _ : V ↦ Set.Icc (-M) M
  have hK : IsCompact (u ×ˢ K) := hu_comp.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := F.uncurry) hF.continuousOn
  have hmem : ∀ᵐ x ∂Measure.pi ν, x ∈ K := by rw [ae_iff]; exact pi_measure_Icc_compl_eq_zero hν
  have hF_cont : ∀ p : P, Continuous (F p) :=
    fun p ↦ hF.comp (continuous_const.prodMk continuous_id)
  refine continuousAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun p ↦ (hF_cont p).aestronglyMeasurable) ?_ (integrable_const C)
    (Eventually.of_forall fun x ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [hu_nhds] with p hp
  filter_upwards [hmem] with x hx using hC (p, x) ⟨hp, hx⟩

/-- Joint continuity of the interpolated partition function `(t, f) ↦ interpPartition K w ν t f`
under bounded-support single-site measures. -/
theorem continuous_interpPartition {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) :
    Continuous (fun p : ℝ × (V → ℝ) ↦ interpPartition K w ν p.1 p.2) := by
  have h : (fun p : ℝ × (V → ℝ) ↦ interpPartition K w ν p.1 p.2) =
      fun p : ℝ × (V → ℝ) ↦ ∫ x, interpWeight K w p.1 p.2 x ∂Measure.pi ν := by
    ext p; exact interpPartition_def K w ν p.1 p.2
  rw [h]
  refine continuous_integral_pi_of_isBoundedSupportMeasure hν ?_
  have hunc : (Function.uncurry fun (p : ℝ × (V → ℝ)) (x : V → ℝ) ↦ interpWeight K w p.1 p.2 x) =
      fun q : (ℝ × (V → ℝ)) × (V → ℝ) ↦
        Real.exp ((1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * q.2 u * q.2 v) +
          (∑ v : V, q.1.2 v * q.2 v) + (q.1.1 / 2 : ℝ) * (∑ v : V, w v * q.2 v) ^ 2 -
          (1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * q.2 v ^ 2)) := by
    ext ⟨⟨t, f⟩, x⟩; simp [Function.uncurry, interpWeight_def, interpExponent_def]
  rw [hunc]; fun_prop

/-- Joint continuity of the interpolated magnetization `(t, f) ↦ interpMagnetization K w ν o t f`
under bounded-support single-site measures. -/
theorem continuous_interpMagnetization {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) :
    Continuous (fun p : ℝ × (V → ℝ) ↦ interpMagnetization K w ν o p.1 p.2) := by
  have h : (fun p : ℝ × (V → ℝ) ↦ interpMagnetization K w ν o p.1 p.2) =
      fun p : ℝ × (V → ℝ) ↦
        (∫ x, x o * interpWeight K w p.1 p.2 x ∂Measure.pi ν) / interpPartition K w ν p.1 p.2 := by
    ext p; rw [interpMagnetization_def, integral_interpMeasure]
  rw [h]
  refine Continuous.div ?_ (continuous_interpPartition K w hν)
    (fun p ↦ (interpPartition_pos K w hν p.1 p.2).ne')
  refine continuous_integral_pi_of_isBoundedSupportMeasure hν ?_
  have hunc :
      (Function.uncurry fun (p : ℝ × (V → ℝ)) (x : V → ℝ) ↦ x o * interpWeight K w p.1 p.2 x) =
        fun q : (ℝ × (V → ℝ)) × (V → ℝ) ↦
          q.2 o * Real.exp ((1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * q.2 u * q.2 v) +
            (∑ v : V, q.1.2 v * q.2 v) + (q.1.1 / 2 : ℝ) * (∑ v : V, w v * q.2 v) ^ 2 -
            (1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * q.2 v ^ 2)) := by
    ext ⟨⟨t, f⟩, x⟩; simp [Function.uncurry, interpWeight_def, interpExponent_def]
  rw [hunc]; fun_prop

private theorem hasDerivAt_interpExponent_t {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (f x : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ interpExponent K w s f x)
      ((1 / 2 : ℝ) * (∑ v : V, w v * x v) ^ 2) t := by
  have hcongr : (fun s : ℝ ↦ interpExponent K w s f x) =
      fun s : ℝ ↦
        ((1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * x u * x v) + ∑ v : V, f v * x v) +
          s * ((1 / 2 : ℝ) * (∑ v : V, w v * x v) ^ 2) -
          (1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * x v ^ 2) := by
    ext s; rw [interpExponent_def]; ring
  rw [hcongr]
  simpa using
    (((hasDerivAt_id t).mul_const ((1 / 2 : ℝ) * (∑ v : V, w v * x v) ^ 2)).const_add
      ((1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * x u * x v) + ∑ v : V, f v * x v)).sub_const
      ((1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * x v ^ 2))

private theorem hasDerivAt_interpWeight_t {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (f x : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ interpWeight K w s f x)
      ((1 / 2 : ℝ) * (∑ v : V, w v * x v) ^ 2 * interpWeight K w t f x) t := by
  simpa [interpWeight_def, mul_comm] using (hasDerivAt_interpExponent_t K w f x t).exp

private theorem interpExponent_add_smul {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) (s : ℝ) (x : V → ℝ) :
    interpExponent K w t (f + s • w) x =
      interpExponent K w t f x + s * ∑ v : V, w v * x v := by
  simp only [interpExponent_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring

private theorem hasDerivAt_interpExponent_w {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f x : V → ℝ) (s : ℝ) :
    HasDerivAt (fun r ↦ interpExponent K w t (f + r • w) x) (∑ v : V, w v * x v) s := by
  have hcongr : (fun r : ℝ ↦ interpExponent K w t (f + r • w) x) =
      fun r : ℝ ↦ interpExponent K w t f x + r * ∑ v : V, w v * x v := by
    ext r; exact interpExponent_add_smul K w t f r x
  rw [hcongr]
  simpa using ((hasDerivAt_id s).mul_const (∑ v : V, w v * x v)).const_add
    (interpExponent K w t f x)

private theorem hasDerivAt_interpWeight_w {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f x : V → ℝ) (s : ℝ) :
    HasDerivAt (fun r ↦ interpWeight K w t (f + r • w) x)
      ((∑ v : V, w v * x v) * interpWeight K w t (f + s • w) x) s := by
  simpa [interpWeight_def, mul_comm] using (hasDerivAt_interpExponent_w K w t f x s).exp

private theorem continuous_uncurry_interpWeight_t {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (f : V → ℝ) :
    Continuous (Function.uncurry fun (s : ℝ) (x : V → ℝ) ↦ interpWeight K w s f x) := by
  have h : (Function.uncurry fun (s : ℝ) (x : V → ℝ) ↦ interpWeight K w s f x) =
      fun p : ℝ × (V → ℝ) ↦
        Real.exp ((1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * p.2 u * p.2 v) +
          (∑ v : V, f v * p.2 v) + (p.1 / 2 : ℝ) * (∑ v : V, w v * p.2 v) ^ 2 -
          (1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * p.2 v ^ 2)) := by
    ext ⟨s, x⟩; simp [Function.uncurry, interpWeight_def, interpExponent_def]
  rw [h]; fun_prop

private theorem continuous_uncurry_interpWeight_w {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) :
    Continuous (Function.uncurry fun (s : ℝ) (x : V → ℝ) ↦ interpWeight K w t (f + s • w) x) := by
  have h : (Function.uncurry fun (s : ℝ) (x : V → ℝ) ↦ interpWeight K w t (f + s • w) x) =
      fun p : ℝ × (V → ℝ) ↦
        Real.exp ((1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * p.2 u * p.2 v) +
          (∑ v : V, (f v + p.1 * w v) * p.2 v) + (t / 2 : ℝ) * (∑ v : V, w v * p.2 v) ^ 2 -
          (1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * p.2 v ^ 2)) := by
    ext ⟨s, x⟩; simp [Function.uncurry, interpWeight_def, interpExponent_def]
  rw [h]; fun_prop

private theorem hasDerivAt_integral_mul_interpWeight_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (f : V → ℝ)
    {φ : (V → ℝ) → ℝ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, φ x * interpWeight K w s f x ∂Measure.pi ν)
      ((1 / 2 : ℝ) * ∫ x, φ x * (∑ v : V, w v * x v) ^ 2 * interpWeight K w t f x
        ∂Measure.pi ν) t := by
  rw [← integral_const_mul]
  exact hasDerivAt_integral_pi_of_isBoundedSupportMeasure hν
    (F := fun s x ↦ φ x * interpWeight K w s f x)
    (F' := fun s x ↦ (1 / 2 : ℝ) * (φ x * (∑ v : V, w v * x v) ^ 2 * interpWeight K w s f x))
    (by
      change Continuous fun p : ℝ × (V → ℝ) ↦
        φ p.2 * (Function.uncurry fun s x ↦ interpWeight K w s f x) p
      exact (hφ.comp continuous_snd).mul (continuous_uncurry_interpWeight_t K w f))
    (by
      change Continuous fun p : ℝ × (V → ℝ) ↦
        (1 / 2 : ℝ) * (φ p.2 * (∑ v : V, w v * p.2 v) ^ 2 *
          (Function.uncurry fun s x ↦ interpWeight K w s f x) p)
      have h1 : Continuous fun p : ℝ × (V → ℝ) ↦ (∑ v : V, w v * p.2 v) ^ 2 := by fun_prop
      exact continuous_const.mul
        (((hφ.comp continuous_snd).mul h1).mul (continuous_uncurry_interpWeight_t K w f)))
    (fun x s ↦ by
      convert (hasDerivAt_interpWeight_t K w f x s).const_mul (φ x) using 1; ring) t

private theorem hasDerivAt_integral_mul_interpWeight_w {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ)
    {φ : (V → ℝ) → ℝ} (hφ : Continuous φ) (r : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, φ x * interpWeight K w t (f + s • w) x ∂Measure.pi ν)
      (∫ x, φ x * (∑ v : V, w v * x v) * interpWeight K w t (f + r • w) x ∂Measure.pi ν) r := by
  refine hasDerivAt_integral_pi_of_isBoundedSupportMeasure hν
    (F := fun s x ↦ φ x * interpWeight K w t (f + s • w) x)
    (F' := fun s x ↦ φ x * (∑ v : V, w v * x v) * interpWeight K w t (f + s • w) x)
    (by
      change Continuous fun p : ℝ × (V → ℝ) ↦
        φ p.2 * (Function.uncurry fun s x ↦ interpWeight K w t (f + s • w) x) p
      exact (hφ.comp continuous_snd).mul (continuous_uncurry_interpWeight_w K w t f))
    (by
      change Continuous fun p : ℝ × (V → ℝ) ↦
        φ p.2 * (∑ v : V, w v * p.2 v) *
          (Function.uncurry fun s x ↦ interpWeight K w t (f + s • w) x) p
      have h1 : Continuous fun p : ℝ × (V → ℝ) ↦ ∑ v : V, w v * p.2 v := by fun_prop
      exact ((hφ.comp continuous_snd).mul h1).mul (continuous_uncurry_interpWeight_w K w t f))
    (fun x s ↦ by
      convert (hasDerivAt_interpWeight_w K w t f x s).const_mul (φ x) using 1; ring) r

/-- Time derivative of the rank-one interpolated partition function `Z(t, f)`
(Section 3.2, line 348). -/
theorem hasDerivAt_interpPartition_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) :
    HasDerivAt (fun s ↦ interpPartition K w ν s f)
      ((1 / 2 : ℝ) * ∫ x, (∑ v : V, w v * x v) ^ 2 * interpWeight K w t f x
        ∂Measure.pi ν) t := by
  simpa [interpPartition_def] using
    hasDerivAt_integral_mul_interpWeight_t K w hν f (φ := fun _ ↦ 1) continuous_const t

/-- Directional derivative `\partial_w Z(t, f + r w)` of the interpolated partition function
along `w` (Section 3.2, line 348). -/
theorem hasDerivAt_interpPartition_w {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ interpPartition K w ν t (f + s • w))
      (∫ x, (∑ v : V, w v * x v) * interpWeight K w t (f + r • w) x ∂Measure.pi ν) r := by
  simpa [interpPartition_def] using
    hasDerivAt_integral_mul_interpWeight_w K w hν t f (φ := fun _ ↦ 1) continuous_const r

/-- Second directional derivative `\partial_w^2 Z(t, f + r w)` of the interpolated partition
function along `w` (Section 3.2, line 348). -/
theorem hasDerivAt_deriv_interpPartition_w {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ deriv (fun s : ℝ ↦ interpPartition K w ν t (f + s • w)) u)
      (∫ x, (∑ v : V, w v * x v) ^ 2 * interpWeight K w t (f + r • w) x ∂Measure.pi ν) r := by
  have hderiv_eq : (fun u : ℝ ↦ deriv (fun s : ℝ ↦ interpPartition K w ν t (f + s • w)) u) =
      fun u : ℝ ↦ ∫ x, (∑ v : V, w v * x v) * interpWeight K w t (f + u • w) x ∂Measure.pi ν := by
    ext u; exact (hasDerivAt_interpPartition_w K w hν t f u).deriv
  rw [hderiv_eq]
  simpa [sq] using hasDerivAt_integral_mul_interpWeight_w K w hν t f
    (φ := fun x ↦ ∑ v : V, w v * x v) (by fun_prop) r

/-- Partition function heat equation `\partial_t Z = \frac{1}{2} \partial_w^2 Z`
(Section 3.2, line 348). -/
theorem deriv_interpPartition_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) :
    deriv (fun s : ℝ ↦ interpPartition K w ν s f) t =
      (1 / 2 : ℝ) *
        deriv (fun r : ℝ ↦ deriv (fun s : ℝ ↦ interpPartition K w ν t (f + s • w)) r) 0 := by
  rw [(hasDerivAt_interpPartition_t K w hν t f).deriv]
  have h2 := (hasDerivAt_deriv_interpPartition_w K w hν t f 0).deriv
  simp only [zero_smul, add_zero] at h2; rw [h2]

private theorem hasDerivAt_integral_interpMeasure_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (f : V → ℝ)
    {φ : (V → ℝ) → ℝ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, φ x ∂interpMeasure K w ν s f)
      ((1 / 2 : ℝ) *
        ((∫ x, φ x * (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t f) -
          (∫ x, φ x ∂interpMeasure K w ν t f) *
            (∫ x, (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t f))) t := by
  have hcongr : (fun s : ℝ ↦ ∫ x, φ x ∂interpMeasure K w ν s f) =
      fun s : ℝ ↦
        (∫ x, φ x * interpWeight K w s f x ∂Measure.pi ν) / interpPartition K w ν s f := by
    ext s; exact integral_interpMeasure K w ν s f φ
  rw [hcongr]
  have hZ : interpPartition K w ν t f ≠ 0 := (interpPartition_pos K w hν t f).ne'
  convert (hasDerivAt_integral_mul_interpWeight_t K w hν f hφ t).div
    (hasDerivAt_interpPartition_t K w hν t f) hZ using 1
  rw [integral_interpMeasure, integral_interpMeasure, integral_interpMeasure]; field_simp [hZ]

private theorem hasDerivAt_integral_interpMeasure_w {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ)
    {φ : (V → ℝ) → ℝ} (hφ : Continuous φ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x, φ x ∂interpMeasure K w ν t (f + s • w))
      ((∫ x, φ x * (∑ v : V, w v * x v) ∂interpMeasure K w ν t (f + r • w)) -
        (∫ x, φ x ∂interpMeasure K w ν t (f + r • w)) *
          (∫ x, (∑ v : V, w v * x v) ∂interpMeasure K w ν t (f + r • w))) r := by
  have hcongr : (fun s : ℝ ↦ ∫ x, φ x ∂interpMeasure K w ν t (f + s • w)) =
      fun s : ℝ ↦ (∫ x, φ x * interpWeight K w t (f + s • w) x ∂Measure.pi ν) /
        interpPartition K w ν t (f + s • w) := by
    ext s; exact integral_interpMeasure K w ν t (f + s • w) φ
  rw [hcongr]
  have hZ : interpPartition K w ν t (f + r • w) ≠ 0 :=
    (interpPartition_pos K w hν t (f + r • w)).ne'
  convert (hasDerivAt_integral_mul_interpWeight_w K w hν t f hφ r).div
    (hasDerivAt_interpPartition_w K w hν t f r) hZ using 1
  rw [integral_interpMeasure, integral_interpMeasure, integral_interpMeasure]; field_simp [hZ]

private theorem integral_sum_mul_interpMeasure {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (t : ℝ) (f : V → ℝ) :
    (∫ x, (∑ v : V, w v * x v) ∂interpMeasure K w ν t f) =
      ∑ v : V, w v * interpMagnetization K w ν v t f := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun v _ ↦ by rw [integral_const_mul, ← interpMagnetization_def]
  · intro v _; exact integrable_interpMeasure_of_continuous K w hν t f (by fun_prop)

private theorem integral_eval_mul_sum_sub_eq_sum_interpCov {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) :
    (∫ x, x o * (∑ v : V, w v * x v) ∂interpMeasure K w ν t f) -
        (∫ x, x o ∂interpMeasure K w ν t f) *
          (∫ x, (∑ v : V, w v * x v) ∂interpMeasure K w ν t f) =
      ∑ v : V, w v * interpCov K w ν t f o v := by
  have : IsProbabilityMeasure (interpMeasure K w ν t f) :=
    isProbabilityMeasure_interpMeasure K w hν t f
  have hprod_sum : (∫ x, x o * (∑ v : V, w v * x v) ∂interpMeasure K w ν t f) =
      ∑ v : V, w v * ∫ x, x o * x v ∂interpMeasure K w ν t f := by
    have hcongr : (fun x : V → ℝ ↦ x o * ∑ v : V, w v * x v) =
        fun x : V → ℝ ↦ ∑ v : V, w v * (x o * x v) := by
      ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hcongr, integral_finsetSum]
    · exact Finset.sum_congr rfl fun v _ ↦ integral_const_mul _ _
    · intro v _; exact integrable_interpMeasure_of_continuous K w hν t f (by fun_prop)
  rw [hprod_sum, integral_sum_mul_interpMeasure K w hν t f, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [interpCov_def,
    ProbabilityTheory.covariance_eq_sub
      (memLp_two_eval_interpMeasure K w hν t f o) (memLp_two_eval_interpMeasure K w hν t f v),
    interpMagnetization_def]
  change w v * ∫ x, x o * x v ∂interpMeasure K w ν t f -
      (∫ x, x o ∂interpMeasure K w ν t f) * (w v * ∫ x, x v ∂interpMeasure K w ν t f) =
    w v * ((∫ x, x o * x v ∂interpMeasure K w ν t f) -
      (∫ x, x o ∂interpMeasure K w ν t f) * (∫ x, x v ∂interpMeasure K w ν t f))
  ring

/-- First directional derivative `\partial_w m_o(t, f + r w)` of the interpolated magnetization
along `w` (Section 3.2, lines 361, 381). -/
theorem hasDerivAt_interpMagnetization_w {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w))
      (∑ v : V, w v * interpCov K w ν t (f + r • w) o v) r := by
  have h := hasDerivAt_integral_interpMeasure_w K w hν t f
    (φ := fun x : V → ℝ ↦ x o) (continuous_apply o) r
  rw [integral_eval_mul_sum_sub_eq_sum_interpCov K w hν o t (f + r • w)] at h
  simpa [interpMagnetization_def] using h

/-- First directional derivative `\partial_w m_o(t, f)` at `s = 0` (Section 3.2, line 381). -/
theorem hasDerivAt_interpMagnetization_w_zero {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) :
    HasDerivAt (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w))
      (∑ v : V, w v * interpCov K w ν t f o v) (0 : ℝ) := by
  simpa using hasDerivAt_interpMagnetization_w K w hν o t f 0

/-- Identification `c_o = \partial_q m_o^0` from Section 3.2, lines 361 and 381. -/
theorem deriv_interpMagnetization_q {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k : V → ℝ) (o : V) (t q : ℝ) :
    deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (k + s • w)) q =
      deficitCoupling K w ν k o t q := by
  rw [deficitCoupling_def]; exact (hasDerivAt_interpMagnetization_w K w hν o t k q).deriv

/-- Time derivative `\partial_t m_o(t, f)` of the interpolated magnetization. -/
theorem hasDerivAt_interpMagnetization_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) :
    HasDerivAt (fun s : ℝ ↦ interpMagnetization K w ν o s f)
      ((1 / 2 : ℝ) *
        ((∫ x, x o * (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t f) -
          (∫ x, x o ∂interpMeasure K w ν t f) *
            (∫ x, (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t f))) t := by
  simpa [interpMagnetization_def] using
    hasDerivAt_integral_interpMeasure_t K w hν f (φ := fun x : V → ℝ ↦ x o) (continuous_apply o) t

/-- Second directional derivative `\partial_w^2 m_o(t, f + r w)` of the interpolated
magnetization along `w` (Section 3.2, lines 352--355). -/
theorem hasDerivAt_deriv_interpMagnetization_w {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w)) u)
      (((∫ x, x o * (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t (f + r • w)) -
          (∫ x, x o ∂interpMeasure K w ν t (f + r • w)) *
            (∫ x, (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t (f + r • w))) -
        2 * (∑ v : V, w v * interpMagnetization K w ν v t (f + r • w)) *
          deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w)) r) r := by
  have hfirst_eq :
      (fun u : ℝ ↦ deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w)) u) =
        fun u : ℝ ↦
          (∫ x, x o * (∑ v : V, w v * x v) ∂interpMeasure K w ν t (f + u • w)) -
            (∫ x, x o ∂interpMeasure K w ν t (f + u • w)) *
              (∫ x, (∑ v : V, w v * x v) ∂interpMeasure K w ν t (f + u • w)) := by
    ext u
    simpa [interpMagnetization_def] using
      (hasDerivAt_integral_interpMeasure_w K w hν t f
        (φ := fun x : V → ℝ ↦ x o) (continuous_apply o) u).deriv
  have hfirst_at_r := congr_fun hfirst_eq r
  rw [hfirst_eq]
  have hd1 := hasDerivAt_integral_interpMeasure_w K w hν t f
    (φ := fun x : V → ℝ ↦ x o * ∑ v : V, w v * x v) (by fun_prop) r
  have hd2 := hasDerivAt_integral_interpMeasure_w K w hν t f
    (φ := fun x : V → ℝ ↦ x o) (continuous_apply o) r
  have hd3 := hasDerivAt_integral_interpMeasure_w K w hν t f
    (φ := fun x : V → ℝ ↦ ∑ v : V, w v * x v) (by fun_prop) r
  convert hd1.sub (hd2.mul hd3) using 1
  rw [hfirst_at_r, ← integral_sum_mul_interpMeasure K w hν t (f + r • w)]
  have hsq1 : (∫ x, (x o * ∑ v : V, w v * x v) * ∑ v : V, w v * x v
      ∂interpMeasure K w ν t (f + r • w)) =
        ∫ x, x o * (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t (f + r • w) := by
    congr 1; ext x; ring
  have hsq2 : (∫ x, (∑ v : V, w v * x v) * ∑ v : V, w v * x v
      ∂interpMeasure K w ν t (f + r • w)) =
        ∫ x, (∑ v : V, w v * x v) ^ 2 ∂interpMeasure K w ν t (f + r • w) := by
    congr 1; ext x; ring
  rw [hsq1, hsq2]; ring

/-- Magnetization Burgers-type flow equation `\eqref{eq:magnetization-flow}` along `f + q • w`
(Section 3.2, lines 352--355). -/
theorem deriv_interpMagnetization_t_shift {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) (q : ℝ) :
    deriv (fun s : ℝ ↦ interpMagnetization K w ν o s (f + q • w)) t =
      (1 / 2 : ℝ) *
        deriv (fun r : ℝ ↦ deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w)) r) q +
      (∑ v : V, w v * interpMagnetization K w ν v t (f + q • w)) *
        deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w)) q := by
  rw [(hasDerivAt_interpMagnetization_t K w hν o t (f + q • w)).deriv,
    (hasDerivAt_deriv_interpMagnetization_w K w hν o t f q).deriv]; ring

/-- Magnetization Burgers-type flow equation `\eqref{eq:magnetization-flow}`
(Section 3.2, lines 352--355):
`\partial_t m_o(t, f) = \frac{1}{2} \partial_w^2 m_o(t, f)`
`+ (w \cdot m(t, f)) \partial_w m_o(t, f)`. -/
theorem deriv_interpMagnetization_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (o : V) (t : ℝ) (f : V → ℝ) :
    deriv (fun s : ℝ ↦ interpMagnetization K w ν o s f) t =
      (1 / 2 : ℝ) *
        deriv (fun r : ℝ ↦
          deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w)) r) (0 : ℝ) +
      (∑ v : V, w v * interpMagnetization K w ν v t f) *
        deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (f + s • w)) (0 : ℝ) := by
  simpa using deriv_interpMagnetization_t_shift K w hν o t f 0

end Papers.arxiv_2609_10528

end
