module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.TwoPointVRAux

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic

/-!
# Two-Point Variance-Reduced Optimistic Gradient Descent (`TP-VR-Opt`)

Formalization of Section 4 (`sec:twopoint_vr`) and Appendix B (`app:two_point`) of
`arXiv:2605.22191v1`, building on `Papers.arxiv_2605_22191.TwoPointVRAux`:
* Conditional bias (`lem:bias`) and conditional/expected second-moment bounds
  (`lem:second-moment-center`, `cor:second-moment-play`) on general filtered probability spaces;
* Algorithm `TP-VR-Opt` (`alg:tp-vr-opt`), general `(η, δ)` bound (`thm:exp-regret`), and
  oracle-tuned `O(D √(d S_bar_T))` bound (`thm:two_point`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Conditional Bias and Second-Moment Bounds
(`lem:bias`, `lem:second-moment-center`, `cor:second-moment-play`) -/

section ConditionalBounds

private lemma meas_mono {Ω α : Type*} [MeasurableSpace α] {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f : Ω → α} (hf : Measurable[m] f) : Measurable[mΩ] f :=
  hf.mono hm le_rfl

private lemma integrable_sq_sub_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {g mPred : Ω → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hg_meas : Measurable[mΩ] g) (hm_meas : Measurable[mΩ] mPred)
    (hg_bdd : ∀ ω, ‖g ω‖ ≤ L) (hm_sq : Integrable (fun ω ↦ ‖mPred ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖g ω - mPred ω‖ ^ 2) P := by
  refine Integrable.mono' ((integrable_const (2 * L ^ 2)).add (hm_sq.const_mul 2))
    (((hg_meas.sub hm_meas).norm).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le (g ω) (mPred ω)).trans (add_le_add (hg_bdd ω) le_rfl)) 2
  nlinarith [sq_nonneg (L - ‖mPred ω‖)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} [NeZero d]

/-- **Lemma `lem:bias` (part 1)**: `E[(d ⟪a, v⟫) v - a | m] = 0` for `m`-measurable `a` and
independent `v ~ Unif(S^{d-1})`. -/
lemma condExp_sphereZeroMean_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv_meas : Measurable[mΩ] v)
    (hv_law : HasLaw v (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : Indep m (MeasurableSpace.comap v inferInstance) P)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : Measurable[m] a) (ha_int : Integrable a P) :
    P[fun ω ↦ sphereZeroMean d (a ω) (v ω : EuclideanSpace ℝ (Fin d)) | m] =ᵐ[P] 0 := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let Z : Fin d → Ω → EuclideanSpace ℝ (Fin d) :=
    fun j ω ↦ sphereZeroMean d (e j) (v ω : EuclideanSpace ℝ (Fin d))
  have hZ_meas : ∀ j, Measurable[MeasurableSpace.comap v inferInstance] (Z j) := fun j ↦
    (continuous_sphereZeroMean (e j)).measurable.comp (comap_measurable v)
  have hZ_bound : ∀ j ω, ‖Z j ω‖ ≤ (d : ℝ) + 1 := fun j ω ↦ by
    simpa [show ‖e j‖ = 1 by simp [e]] using norm_sphereZeroMean_le (e j) (v ω)
  have hZ_int : ∀ j, Integrable (Z j) P := fun j ↦
    Integrable.of_bound (meas_mono hv_meas.comap_le (hZ_meas j)).aestronglyMeasurable
      ((d : ℝ) + 1) (Eventually.of_forall (hZ_bound j))
  have ha_comp_meas : ∀ j, Measurable[m] (fun ω ↦ (a ω) j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp ha_meas
  have hprod_int : ∀ j, Integrable (fun ω ↦ ((a ω) j) • Z j ω) P := fun j ↦
    Integrable.mono' (ha_int.norm.mul_const ((d : ℝ) + 1))
      ((meas_mono hm (ha_comp_meas j)).aestronglyMeasurable.smul (hZ_int j).1)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (PiLp.norm_apply_le (a ω) j) (hZ_bound j ω)
          (norm_nonneg _) (norm_nonneg _))
  have hZ_ce : ∀ j, P[Z j | m] =ᵐ[P] 0 := fun j ↦ by
    have hind := condExp_indep_eq hv_meas.comap_le hm (hZ_meas j).stronglyMeasurable hv_indep.symm
    have hmean : P[Z j] = 0 := by
      let fZ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d) :=
        fun u ↦ sphereZeroMean d (e j) (u : EuclideanSpace ℝ (Fin d))
      change P[fZ ∘ v] = 0
      rw [hv_law.integral_comp (continuous_sphereZeroMean (e j)).aestronglyMeasurable]
      exact integral_sphereZeroMean_eq_zero (e j)
    filter_upwards [hind] with ω hω; simpa [hmean] using hω
  have hterm_ce : ∀ j, P[fun ω ↦ ((a ω) j) • Z j ω | m] =ᵐ[P] 0 := fun j ↦ by
    have hpull : P[fun ω ↦ ((a ω) j) • Z j ω | m] =ᵐ[P] fun ω ↦ ((a ω) j) • P[Z j | m] ω :=
      condExp_smul_of_aestronglyMeasurable_left (μ := P) (m := m)
        (ha_comp_meas j).aestronglyMeasurable (hprod_int j) (hZ_int j)
    filter_upwards [hpull, hZ_ce j] with ω h1 h2
    dsimp only [Pi.zero_apply] at h2 ⊢; rw [h1, h2, smul_zero]
  rw [sphereZeroMean_sum_basis a v]
  refine (condExp_finsetSum (μ := P) (m := m) (s := Finset.univ) fun j _ ↦ hprod_int j).trans ?_
  filter_upwards [ae_all_iff.2 hterm_ce] with ω hω
  simp only [Finset.sum_apply, hω, Pi.zero_apply, Finset.sum_const_zero]

omit [IsProbabilityMeasure P] [NeZero d] in
/-- **Lemma `lem:bias` (part 2)**: conditioned smoothness bias norm bound `‖b_t‖ ≤ (d / 2) β δ`. -/
lemma norm_condExp_smoothnessBias_le {m : MeasurableSpace Ω}
    (dom : BcoDomain d) {L β : ℝ} (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy_mem : ∀ ω, y ω ∈ dom.shrunkSet (δ / dom.r))
    (v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∀ᵐ ω ∂P, ‖P[fun ω ↦ smoothnessBias d f.fn f.grad (y ω)
        (v ω : EuclideanSpace ℝ (Fin d)) δ | m] ω‖ ≤ ((d : ℝ) / 2) * β * δ :=
  ae_bdd_norm_condExp_of_ae_bdd_norm
    (Eventually.of_forall fun ω ↦ norm_smoothnessBias_le dom f hβ hδ0 hδr (hy_mem ω) (v ω))

/-- **Lemma `lem:bias` (part 3)**: `E[gHat_t | F_t] = g_t^y + E[B_t | F_t]` a.e. -/
lemma condExp_tpvrGradEst_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv_meas : Measurable[mΩ] v)
    (hv_law : HasLaw v (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : Indep m (MeasurableSpace.comap v inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y mPred : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : Measurable[m] y)
    (hy_mem : ∀ ω, y ω ∈ dom.shrunkSet (δ / dom.r))
    (hm_meas : Measurable[m] mPred) (hm_int : Integrable mPred P) :
    P[fun ω ↦ tpvrGradEst d f.fn (y ω) (mPred ω) (v ω : EuclideanSpace ℝ (Fin d)) δ | m] =ᵐ[P]
      fun ω ↦ f.grad (y ω) +
        P[fun ω ↦ smoothnessBias d f.fn f.grad (y ω) (v ω : EuclideanSpace ℝ (Fin d)) δ | m] ω := by
  have hy_X : ∀ ω, y ω ∈ dom.X := fun ω ↦
    dom.shrunkSet_subset_X (div_nonneg hδ0.le dom.r_pos.le)
      ((div_le_one dom.r_pos).2 hδr) (hy_mem ω)
  have hy0 := meas_mono hm hy_meas; have hm0 := meas_mono hm hm_meas
  have hgrad_meas : Measurable[m] (fun ω ↦ f.grad (y ω)) := f.measurable_grad.comp hy_meas
  have hgrad_int : Integrable (fun ω ↦ f.grad (y ω)) P :=
    Integrable.of_bound (meas_mono hm hgrad_meas).aestronglyMeasurable L
      (Eventually.of_forall fun ω ↦ f.grad_norm_le (y ω) (hy_X ω))
  let Z : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ sphereZeroMean d (f.grad (y ω) - mPred ω) (v ω : EuclideanSpace ℝ (Fin d))
  let B : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ smoothnessBias d f.fn f.grad (y ω) (v ω : EuclideanSpace ℝ (Fin d)) δ
  have hZ_int : Integrable Z P := Integrable.mono'
    (((integrable_const L).add hm_int.norm).const_mul ((d : ℝ) + 1))
    (measurable_sphereZeroMean_of ((f.measurable_grad.comp hy0).sub hm0)
      hv_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      dsimp only [Z, Pi.add_apply]
      have htri : ‖f.grad (y ω) - mPred ω‖ ≤ L + ‖mPred ω‖ :=
        (norm_sub_le _ _).trans (add_le_add (f.grad_norm_le _ (hy_X ω)) le_rfl)
      exact (norm_sphereZeroMean_le _ (v ω)).trans (mul_le_mul_of_nonneg_left htri (by positivity)))
  have hB_int : Integrable B P :=
    Integrable.of_bound (measurable_smoothnessBias_of f hy0 hv_meas δ).aestronglyMeasurable
      (((d : ℝ) / 2) * β * δ)
      (Eventually.of_forall fun ω ↦ norm_smoothnessBias_le dom f hβ hδ0 hδr (hy_mem ω) (v ω))
  have hcongr := condExp_congr_ae (μ := P) (m := m) (Eventually.of_forall fun ω ↦
    eq_add_of_sub_eq' (tpvrGradEst_sub_grad f.fn f.grad (y ω) (mPred ω)
      (v ω : EuclideanSpace ℝ (Fin d)) hδ0.ne'))
  have hadd1 : P[fun ω ↦ f.grad (y ω) + (Z ω + B ω) | m] =ᵐ[P]
      fun ω ↦ P[fun ω ↦ f.grad (y ω) | m] ω + P[fun ω ↦ Z ω + B ω | m] ω :=
    condExp_add hgrad_int (hZ_int.add hB_int) m
  have hadd2 : P[fun ω ↦ Z ω + B ω | m] =ᵐ[P] fun ω ↦ P[Z | m] ω + P[B | m] ω :=
    condExp_add hZ_int hB_int m
  have hgrad_ce := condExp_of_stronglyMeasurable hm hgrad_meas.stronglyMeasurable hgrad_int
  have hZ_ce : P[Z | m] =ᵐ[P] 0 := condExp_sphereZeroMean_eq_zero hm hv_meas hv_law hv_indep
    (hgrad_meas.sub hm_meas) (hgrad_int.sub hm_int)
  filter_upwards [hcongr, hadd1, hadd2, hZ_ce] with ω h1 h2 h3 h4
  dsimp only [Pi.zero_apply] at h4; rw [h1, h2, h3, hgrad_ce, h4, zero_add]

omit [NeZero d] in
/-- Conditional second moment of `⟪a, v⟫`: `E[⟪a, v⟫^2 | m] = ‖a‖^2 / d`. -/
lemma condExp_inner_sq_sphere_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv_meas : Measurable[mΩ] v)
    (hv_law : HasLaw v (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : Indep m (MeasurableSpace.comap v inferInstance) P)
    {a : Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : Measurable[m] a)
    (ha_sq : Integrable (fun ω ↦ ‖a ω‖ ^ 2) P) :
    P[fun ω ↦ ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 | m] =ᵐ[P]
      fun ω ↦ ‖a ω‖ ^ 2 / (d : ℝ) := by
  let A : Fin d → Fin d → Ω → ℝ := fun i j ω ↦ (a ω) i * (a ω) j
  let V : Fin d → Fin d → Ω → ℝ :=
    fun i j ω ↦ (v ω : EuclideanSpace ℝ (Fin d)) i * (v ω : EuclideanSpace ℝ (Fin d)) j
  have hexp : (fun ω ↦ ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) =
      ∑ i : Fin d, fun ω ↦ ∑ j : Fin d, A i j ω * V i j ω := by
    ext1 ω; simp only [Finset.sum_apply]
    rw [show ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        ∑ i : Fin d, (a ω) i * (v ω : EuclideanSpace ℝ (Fin d)) i by
          simp [PiLp.inner_apply, mul_comm],
      sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [A, V]; ring
  have hA_meas : ∀ i j, Measurable[m] (A i j) := fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp ha_meas).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp ha_meas)
  have hV_meas : ∀ i j, Measurable[MeasurableSpace.comap v inferInstance] (V i j) := fun i j ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtype_val)).measurable.comp
      (comap_measurable v)
  have hV_bound : ∀ i j ω, ‖V i j ω‖ ≤ 1 := fun i j ω ↦ by
    have hv1 : ‖(v ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul ((PiLp.norm_apply_le _ i).trans hv1.le)
      ((PiLp.norm_apply_le _ j).trans hv1.le) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hV_int : ∀ i j, Integrable (V i j) P := fun i j ↦
    Integrable.of_bound (meas_mono hv_meas.comap_le (hV_meas i j)).aestronglyMeasurable 1
      (Eventually.of_forall (hV_bound i j))
  have hAV_int : ∀ i j, Integrable (fun ω ↦ A i j ω * V i j ω) P := fun i j ↦
    Integrable.mono' ha_sq ((meas_mono hm (hA_meas i j)).aestronglyMeasurable.mul (hV_int i j).1)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, show |A i j ω| = |(a ω) i| * |(a ω) j| from abs_mul _ _,
          show |V i j ω| = ‖V i j ω‖ from rfl]
        exact (mul_le_mul (mul_le_mul (PiLp.norm_apply_le (a ω) i) (PiLp.norm_apply_le (a ω) j)
          (norm_nonneg _) (norm_nonneg _)) (hV_bound i j ω) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
  have hV_ce : ∀ i j, P[V i j | m] =ᵐ[P] fun _ ↦ if i = j then (1 : ℝ) / d else 0 := fun i j ↦ by
    have hind := condExp_indep_eq hv_meas.comap_le hm (hV_meas i j).stronglyMeasurable hv_indep.symm
    have hmean : P[V i j] = if i = j then (1 : ℝ) / d else 0 := by
      let fV : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
        fun u ↦ (u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j
      change P[fV ∘ v] = _
      rw [hv_law.integral_comp (by dsimp only [fV]; fun_prop)]
      exact integral_sphere_coord_mul_coord i j
    filter_upwards [hind] with ω hω; simpa [hmean] using hω
  have hterm_ce : ∀ i j, P[fun ω ↦ A i j ω * V i j ω | m] =ᵐ[P]
      fun ω ↦ A i j ω * (if i = j then (1 : ℝ) / d else 0) := fun i j ↦ by
    have hpull : P[fun ω ↦ A i j ω * V i j ω | m] =ᵐ[P] fun ω ↦ A i j ω * P[V i j | m] ω :=
      condExp_mul_of_aestronglyMeasurable_left (μ := P) (m := m)
        (hA_meas i j).aestronglyMeasurable (hAV_int i j) (hV_int i j)
    filter_upwards [hpull, hV_ce i j] with ω h1 h2; rw [h1, h2]
  rw [hexp]
  have hsum_i := condExp_finsetSum (μ := P) (m := m) (s := Finset.univ)
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hAV_int i j)
  have hsum_j : ∀ i, P[fun ω ↦ ∑ j : Fin d, A i j ω * V i j ω | m] =ᵐ[P]
      ∑ j ∈ Finset.univ, P[fun ω ↦ A i j ω * V i j ω | m] := fun i ↦ by
    rw [show (fun ω ↦ ∑ j : Fin d, A i j ω * V i j ω) =
      ∑ j : Fin d, fun ω ↦ A i j ω * V i j ω by ext1; simp]
    exact condExp_finsetSum (μ := P) (m := m) (s := Finset.univ) (fun j _ ↦ hAV_int i j)
  filter_upwards [hsum_i, ae_all_iff.2 hsum_j,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 (hterm_ce i)] with ω h2 h3 h4
  rw [h2]; simp only [Finset.sum_apply]
  have hrhs : (∑ i : Fin d, (P[fun ω ↦ ∑ j : Fin d, A i j ω * V i j ω | m]) ω) =
      ∑ i : Fin d, ∑ j : Fin d, A i j ω * (if i = j then (1 : ℝ) / d else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi3 := h3 i; simp only [Finset.sum_apply] at hi3; rw [hi3]
      exact Finset.sum_congr rfl fun j _ ↦ h4 i j
  rw [hrhs, EuclideanSpace.norm_sq_eq]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A, Real.norm_eq_abs,
    ← Finset.sum_mul, div_eq_mul_inv, one_mul, ← sq, sq_abs]

/-- **Lemma `lem:second-moment-center`**:
`E[‖gHat_t - m_t‖^2 | F_t] ≤ 2 d ‖g_t^y - m_t‖^2 + (d^2 / 2) β^2 δ^2`. -/
lemma condExp_tpvrGradEst_sub_pred_sq_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv_meas : Measurable[mΩ] v)
    (hv_law : HasLaw v (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : Indep m (MeasurableSpace.comap v inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y mPred : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : Measurable[m] y)
    (hy_mem : ∀ ω, y ω ∈ dom.shrunkSet (δ / dom.r))
    (hm_meas : Measurable[m] mPred) (hm_sq : Integrable (fun ω ↦ ‖mPred ω‖ ^ 2) P) :
    P[fun ω ↦ ‖tpvrGradEst d f.fn (y ω) (mPred ω)
        (v ω : EuclideanSpace ℝ (Fin d)) δ - mPred ω‖ ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ 2 * (d : ℝ) * ‖f.grad (y ω) - mPred ω‖ ^ 2 +
        ((d : ℝ) ^ 2 / 2) * β ^ 2 * δ ^ 2 := by
  have hy_X : ∀ ω, y ω ∈ dom.X := fun ω ↦
    dom.shrunkSet_subset_X (div_nonneg hδ0.le dom.r_pos.le)
      ((div_le_one dom.r_pos).2 hδr) (hy_mem ω)
  have hy0 := meas_mono hm hy_meas; have hm0 := meas_mono hm hm_meas
  have hv0 := continuous_subtype_val.measurable.comp hv_meas
  let a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ f.grad (y ω) - mPred ω
  have ha_meas : Measurable[m] a := (f.measurable_grad.comp hy_meas).sub hm_meas
  have ha_sq : Integrable (fun ω ↦ ‖a ω‖ ^ 2) P :=
    integrable_sq_sub_of_bound (f.measurable_grad.comp hy0) hm0
      (fun ω ↦ f.grad_norm_le (y ω) (hy_X ω)) hm_sq
  let lhs : Ω → ℝ := fun ω ↦
    ‖tpvrGradEst d f.fn (y ω) (mPred ω) (v ω : EuclideanSpace ℝ (Fin d)) δ - mPred ω‖ ^ 2
  let rhs : Ω → ℝ := fun ω ↦
    (2 * (d : ℝ) ^ 2) * ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 +
      ((d : ℝ) ^ 2 / 2) * β ^ 2 * δ ^ 2
  have hpw : ∀ ω, lhs ω ≤ rhs ω := fun ω ↦ by
    have hsplit := tpvrGradEst_sub_pred f.fn f.grad (y ω) (mPred ω)
      (v ω : EuclideanSpace ℝ (Fin d)) hδ0.ne'
    have hv1 : ‖(v ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have hB2 : 2 * ‖smoothnessBias d f.fn f.grad (y ω) (v ω : EuclideanSpace ℝ (Fin d)) δ‖ ^ 2 ≤
        ((d : ℝ) ^ 2 / 2) * β ^ 2 * δ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _)
        (norm_smoothnessBias_le dom f hβ hδ0 hδr (hy_mem ω) (v ω)) 2
      nlinarith [show 2 * (((d : ℝ) / 2) * β * δ) ^ 2 = ((d : ℝ) ^ 2 / 2) * β ^ 2 * δ ^ 2 by ring]
    have hterm1 : ‖((d : ℝ) * ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ) •
        (v ω : EuclideanSpace ℝ (Fin d))‖ ^ 2 =
        (d : ℝ) ^ 2 * ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hv1, mul_one, sq_abs, mul_pow]
    dsimp only [lhs, rhs]; rw [hsplit]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
      (((d : ℝ) * ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ) • (v ω : EuclideanSpace ℝ (Fin d)))
      (smoothnessBias d f.fn f.grad (y ω) (v ω : EuclideanSpace ℝ (Fin d)) δ)) 2
    nlinarith [sq_nonneg (‖((d : ℝ) * ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ) •
      (v ω : EuclideanSpace ℝ (Fin d))‖ -
      ‖smoothnessBias d f.fn f.grad (y ω) (v ω : EuclideanSpace ℝ (Fin d)) δ‖)]
  have hinner_int : Integrable (fun ω ↦ ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) P :=
    Integrable.mono' ha_sq
      (Measurable.pow_const (m := mΩ) (measurable_inner_of (meas_mono hm ha_meas) hv0)
        2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hcs := abs_real_inner_le_norm (a ω) (v ω : EuclideanSpace ℝ (Fin d))
        rw [show ‖(v ω : EuclideanSpace ℝ (Fin d))‖ = 1 by simp, mul_one] at hcs
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2)
  have hlhs_meas : Measurable[mΩ] lhs :=
    (continuous_norm.measurable.comp
      ((measurable_tpvrGradEst_of f.fn f.measurable_fn hy0 hm0 hv_meas δ).sub hm0)).pow_const 2
  have hlhs_int : Integrable lhs P :=
    Integrable.mono' ((hinner_int.const_mul (2 * (d : ℝ) ^ 2)).add (integrable_const _))
      hlhs_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpw ω)
  have hmono := condExp_mono (m := m) hlhs_int
    ((hinner_int.const_mul (2 * (d : ℝ) ^ 2)).add (integrable_const _)) (Eventually.of_forall hpw)
  have hadd : P[rhs | m] =ᵐ[P] fun ω ↦ P[fun ω ↦ (2 * (d : ℝ) ^ 2) *
      ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 | m] ω +
      P[fun _ ↦ ((d : ℝ) ^ 2 / 2) * β ^ 2 * δ ^ 2 | m] ω :=
    condExp_add (hinner_int.const_mul (2 * (d : ℝ) ^ 2))
      (integrable_const (((d : ℝ) ^ 2 / 2) * β ^ 2 * δ ^ 2)) m
  have hsmul : P[fun ω ↦ (2 * (d : ℝ) ^ 2) *
      ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 | m] =ᵐ[P]
      fun ω ↦ (2 * (d : ℝ) ^ 2) *
        P[fun ω ↦ ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 | m] ω :=
    condExp_smul (μ := P) (2 * (d : ℝ) ^ 2)
      (fun ω ↦ ⟪a ω, (v ω : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) m
  have hconst := condExp_const (μ := P) hm (((d : ℝ) ^ 2 / 2) * β ^ 2 * δ ^ 2)
  have hinner_ce := condExp_inner_sq_sphere_eq hm hv_meas hv_law hv_indep ha_meas ha_sq
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  filter_upwards [hmono, hadd, hsmul, hinner_ce] with ω h1 h2 h3 h4
  change P[lhs | m] ω ≤ P[rhs | m] ω at h1
  rw [h2, h3, hconst, h4, show (2 * (d : ℝ) ^ 2) * (‖a ω‖ ^ 2 / (d : ℝ)) =
    2 * (d : ℝ) * ‖a ω‖ ^ 2 by field_simp [hd]] at h1
  exact h1

/-- **Corollary `cor:second-moment-play` (conditional step)**:
`E[‖gHat_t - m_t‖^2 | F_t] ≤ 4 d E[‖g_t^x - m_t‖^2 | F_t] + (d^2 / 2 + 4 d) β^2 δ^2`. -/
lemma condExp_tpvrGradEst_sub_pred_sq_le_play {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv_meas : Measurable[mΩ] v)
    (hv_law : HasLaw v (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : Indep m (MeasurableSpace.comap v inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y mPred : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : Measurable[m] y)
    (hy_mem : ∀ ω, y ω ∈ dom.shrunkSet (δ / dom.r))
    (hm_meas : Measurable[m] mPred) (hm_sq : Integrable (fun ω ↦ ‖mPred ω‖ ^ 2) P) :
    P[fun ω ↦ ‖tpvrGradEst d f.fn (y ω) (mPred ω)
        (v ω : EuclideanSpace ℝ (Fin d)) δ - mPred ω‖ ^ 2 | m] ≤ᵐ[P]
      fun ω ↦ 4 * (d : ℝ) *
        P[fun ω ↦ ‖f.grad (y ω + δ • (v ω : EuclideanSpace ℝ (Fin d))) - mPred ω‖ ^ 2 | m] ω +
          ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 := by
  have hy_X : ∀ ω, y ω ∈ dom.X := fun ω ↦
    dom.shrunkSet_subset_X (div_nonneg hδ0.le dom.r_pos.le)
      ((div_le_one dom.r_pos).2 hδr) (hy_mem ω)
  have hx_X : ∀ ω, y ω + δ • (v ω : EuclideanSpace ℝ (Fin d)) ∈ dom.X := fun ω ↦
    dom.add_perturbation_mem_X hδ0.le hδr (hy_mem ω) (by simp)
  have hy0 := meas_mono hm hy_meas; have hm0 := meas_mono hm hm_meas
  have hv0 := continuous_subtype_val.measurable.comp hv_meas
  let errY : Ω → ℝ := fun ω ↦ ‖f.grad (y ω) - mPred ω‖ ^ 2
  let errX : Ω → ℝ := fun ω ↦ ‖f.grad (y ω + δ • (v ω : EuclideanSpace ℝ (Fin d))) - mPred ω‖ ^ 2
  have herrY_meas : Measurable[m] errY :=
    (((f.measurable_grad.comp hy_meas).sub hm_meas).norm).pow_const 2
  have herrY_int : Integrable errY P :=
    integrable_sq_sub_of_bound (f.measurable_grad.comp hy0) hm0
      (fun ω ↦ f.grad_norm_le (y ω) (hy_X ω)) hm_sq
  have herrX_int : Integrable errX P :=
    integrable_sq_sub_of_bound (f.measurable_grad.comp (hy0.add (hv0.const_smul δ))) hm0
      (fun ω ↦ f.grad_norm_le _ (hx_X ω)) hm_sq
  have hmono := condExp_mono (m := m) herrY_int ((herrX_int.const_mul 2).add (integrable_const _))
    (Eventually.of_forall fun ω ↦ (norm_grad_sub_sq_le_of_add f (hx_X ω) (hy_X ω) (by simp)).1)
  have hceY := condExp_of_stronglyMeasurable hm herrY_meas.stronglyMeasurable herrY_int
  have hadd : P[fun ω ↦ 2 * errX ω + 2 * β ^ 2 * δ ^ 2 | m] =ᵐ[P]
      fun ω ↦ P[fun ω ↦ 2 * errX ω | m] ω + P[fun _ ↦ 2 * β ^ 2 * δ ^ 2 | m] ω :=
    condExp_add (herrX_int.const_mul 2) (integrable_const (2 * β ^ 2 * δ ^ 2)) m
  have hsmul : P[fun ω ↦ 2 * errX ω | m] =ᵐ[P] fun ω ↦ 2 * P[errX | m] ω :=
    condExp_smul (μ := P) (2 : ℝ) errX m
  have hconst := condExp_const (μ := P) hm (2 * β ^ 2 * δ ^ 2)
  have hcenter := condExp_tpvrGradEst_sub_pred_sq_le hm hv_meas hv_law hv_indep
    dom f hβ hδ0 hδr hy_meas hy_mem hm_meas hm_sq
  filter_upwards [hcenter, hmono, hadd, hsmul] with ω h1 h2 h3 h4
  change P[errY | m] ω ≤ P[fun ω ↦ 2 * errX ω + 2 * β ^ 2 * δ ^ 2 | m] ω at h2
  rw [hceY, h3, h4, hconst] at h2
  have h2' : 2 * (d : ℝ) * errY ω ≤
      2 * (d : ℝ) * (2 * P[errX | m] ω + 2 * β ^ 2 * δ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- **Corollary `cor:second-moment-play` (single-step expectation)**. -/
lemma integral_tpvrGradEst_sub_pred_sq_le_play {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {v : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hv_meas : Measurable[mΩ] v)
    (hv_law : HasLaw v (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : Indep m (MeasurableSpace.comap v inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {y mPred : Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : Measurable[m] y)
    (hy_mem : ∀ ω, y ω ∈ dom.shrunkSet (δ / dom.r))
    (hm_meas : Measurable[m] mPred) (hm_sq : Integrable (fun ω ↦ ‖mPred ω‖ ^ 2) P) :
    ∫ ω, ‖tpvrGradEst d f.fn (y ω) (mPred ω)
        (v ω : EuclideanSpace ℝ (Fin d)) δ - mPred ω‖ ^ 2 ∂P ≤
      4 * (d : ℝ) *
        ∫ ω, ‖f.grad (y ω + δ • (v ω : EuclideanSpace ℝ (Fin d))) - mPred ω‖ ^ 2 ∂P +
          ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 := by
  have hint := integral_mono_ae integrable_condExp
    ((integrable_condExp.const_mul (4 * (d : ℝ))).add (integrable_const _))
    (condExp_tpvrGradEst_sub_pred_sq_le_play hm hv_meas hv_law hv_indep
      dom f hβ hδ0 hδr hy_meas hy_mem hm_meas hm_sq)
  simp only [Pi.add_apply] at hint
  rw [integral_condExp hm,
    integral_add (integrable_condExp.const_mul (4 * (d : ℝ))) (integrable_const _),
    integral_const_mul, integral_condExp hm, integral_const, smul_eq_mul,
    probReal_univ, one_mul] at hint
  exact hint

/-- **Corollary `cor:second-moment-play` (summed over `T` rounds)**. -/
lemma sum_integral_tpvrGradEst_sub_sq_le (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_meas : ∀ t, Measurable[mΩ] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (y m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hy_meas : ∀ t, Measurable[F t] (y t))
    (hy_mem : ∀ t ω, y t ω ∈ dom.shrunkSet (δ / dom.r))
    (hm_meas : ∀ t, Measurable[F t] (m t))
    (hm_sq : ∀ t, Integrable (fun ω ↦ ‖m t ω‖ ^ 2) P) (T : ℕ) :
    ∑ t ∈ Finset.range T, ∫ ω, ‖tpvrGradEst d (f t).fn (y t ω) (m t ω)
        (v t ω : EuclideanSpace ℝ (Fin d)) δ - m t ω‖ ^ 2 ∂P ≤
      4 * (d : ℝ) * expectedPredError P (fun t ↦ (f t).grad)
        (fun t ω ↦ y t ω + δ • (v t ω : EuclideanSpace ℝ (Fin d))) m T +
          ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T := by
  have hx_X : ∀ t ω, y t ω + δ • (v t ω : EuclideanSpace ℝ (Fin d)) ∈ dom.X := fun t ω ↦
    dom.add_perturbation_mem_X hδ0.le hδr (hy_mem t ω) (by simp)
  have herr_int : ∀ t, Integrable
      (fun ω ↦ ‖(f t).grad (y t ω + δ • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2) P :=
    fun t ↦ integrable_sq_sub_of_bound ((f t).measurable_grad.comp
      ((meas_mono (F.le t) (hy_meas t)).add
        ((continuous_subtype_val.measurable.comp (hv_meas t)).const_smul δ)))
      (meas_mono (F.le t) (hm_meas t)) (fun ω ↦ (f t).grad_norm_le _ (hx_X t ω)) (hm_sq t)
  have hexp : expectedPredError P (fun t ↦ (f t).grad)
      (fun t ω ↦ y t ω + δ • (v t ω : EuclideanSpace ℝ (Fin d))) m T =
      ∑ t ∈ Finset.range T,
        ∫ ω, ‖(f t).grad (y t ω + δ • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P :=
    integral_finsetSum (Finset.range T) (fun t _ ↦ herr_int t)
  calc ∑ t ∈ Finset.range T, ∫ ω, ‖tpvrGradEst d (f t).fn (y t ω) (m t ω)
          (v t ω : EuclideanSpace ℝ (Fin d)) δ - m t ω‖ ^ 2 ∂P
      ≤ ∑ t ∈ Finset.range T, (4 * (d : ℝ) *
          ∫ ω, ‖(f t).grad (y t ω + δ • (v t ω : EuclideanSpace ℝ (Fin d))) - m t ω‖ ^ 2 ∂P +
            ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2) := Finset.sum_le_sum fun t _ ↦
        integral_tpvrGradEst_sub_pred_sq_le_play (F.le t) (hv_meas t) (hv_law t) (hv_indep t)
          dom (f t) hβ hδ0 hδr (hy_meas t) (hy_mem t) (hm_meas t) (hm_sq t)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hexp, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_comm (T : ℝ)]

end ConditionalBounds

/-! ### Algorithm 1 (`alg:tp-vr-opt`) and Regret Guarantees
(`thm:exp-regret`, `thm:two_point`) -/

section AlgorithmAndRegret

/-- Auxiliary projected-gradient sequence `y'_t` of Algorithm 1 (`alg:tp-vr-opt`). -/
def tpvrAux {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => y0
  | t + 1, ω =>
      let y := dom.projShrunk (δ / dom.r) (tpvrAux dom f m v y0 η δ t ω - η • m t ω)
      let gHat := tpvrGradEst d (f t) y (m t ω) (v t ω : EuclideanSpace ℝ (Fin d)) δ
      dom.projShrunk (δ / dom.r) (tpvrAux dom f m v y0 η δ t ω - η • gHat)

/-- Center sequence `y_t = Π_{X_α}(y'_t - η m_t)` of `TP-VR-Opt`. -/
def tpvrCenter {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  dom.projShrunk (δ / dom.r) (tpvrAux dom f m v y0 η δ t ω - η • m t ω)

/-- Played decision sequence `x_t = y_t + δ v_t` of `TP-VR-Opt`. -/
def tpvrPlay {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  tpvrCenter dom f m v y0 η δ t ω + δ • (v t ω : EuclideanSpace ℝ (Fin d))

/-- Variance-reduced two-point gradient estimator `gHat_t` of `TP-VR-Opt`. -/
def tpvrGrad {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  tpvrGradEst d (f t) (tpvrCenter dom f m v y0 η δ t ω) (m t ω)
    (v t ω : EuclideanSpace ℝ (Fin d)) δ

@[simp] lemma tpvrAux_zero {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (ω : Ω) :
    tpvrAux dom f m v y0 η δ 0 ω = y0 := rfl

@[simp] lemma tpvrAux_succ {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    tpvrAux dom f m v y0 η δ (t + 1) ω =
      dom.projShrunk (δ / dom.r)
        (tpvrAux dom f m v y0 η δ t ω - η • tpvrGrad dom f m v y0 η δ t ω) := rfl

lemma tpvrAux_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {y0 : EuclideanSpace ℝ (Fin d)} (η δ : ℝ) (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (t : ℕ) (ω : Ω) : tpvrAux dom f m v y0 η δ t ω ∈ dom.shrunkSet (δ / dom.r) := by
  cases t with | zero => exact hy0 | succ t => exact dom.projShrunk_mem _ _

lemma tpvrCenter_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    tpvrCenter dom f m v y0 η δ t ω ∈ dom.shrunkSet (δ / dom.r) :=
  dom.projShrunk_mem _ _

lemma tpvrPlay_mem_X {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (y0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ dom.r)
    (t : ℕ) (ω : Ω) : tpvrPlay dom f m v y0 η δ t ω ∈ dom.X :=
  dom.add_perturbation_mem_X hδ0 hδr (tpvrCenter_mem_shrunkSet dom f m v y0 η δ t ω) (by simp)

lemma measurable_tpvrAux {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} (F : Filtration ℕ mΩ)
    (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t)) (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) :
    ∀ t : ℕ, Measurable[F t] (tpvrAux dom f m v y0 η δ t)
  | 0 => measurable_const
  | t + 1 => by
      have ih := (measurable_tpvrAux F dom hf_meas hm_adapt hv_adapt y0 η δ t).mono
        (F.mono (Nat.le_succ t)) le_rfl
      have hm1 := (hm_adapt t).mono (F.mono (Nat.le_succ t)) le_rfl
      have hy : Measurable[F (t + 1)] (tpvrCenter dom f m v y0 η δ t) :=
        (dom.measurable_projShrunk (δ / dom.r)).comp (ih.sub (hm1.const_smul η))
      have hg : Measurable[F (t + 1)] (tpvrGrad dom f m v y0 η δ t) :=
        measurable_tpvrGradEst_of (f t) (hf_meas t) hy hm1 (hv_adapt t) δ
      exact (dom.measurable_projShrunk (δ / dom.r)).comp (ih.sub (hg.const_smul η))

lemma measurable_tpvrCenter {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} (F : Filtration ℕ mΩ)
    (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F t] (tpvrCenter dom f m v y0 η δ t) :=
  (dom.measurable_projShrunk _).comp
    ((measurable_tpvrAux F dom hf_meas hm_adapt hv_adapt y0 η δ t).sub ((hm_adapt t).const_smul η))

lemma measurable_tpvrPlay {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ} (F : Filtration ℕ mΩ)
    (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ t, Measurable (f t))
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F (t + 1)] (tpvrPlay dom f m v y0 η δ t) :=
  ((measurable_tpvrCenter F dom hf_meas hm_adapt hv_adapt y0 η δ t).mono
    (F.mono (Nat.le_succ t)) le_rfl).add
    ((continuous_subtype_val.measurable.comp (hv_adapt t)).const_smul δ)

/-- **Theorem `thm:exp-regret`** against an arbitrary fixed comparator `u ∈ dom.X`. -/
theorem exp_staticRegret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {y0 : EuclideanSpace ℝ (Fin d)} {η δ : ℝ}
    (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r)) (hη : 0 < η) (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ dom.X) (T : ℕ) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    ∫ ω, staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ∂P ≤
      dom.D ^ 2 / (2 * η) +
        η * (4 * (d : ℝ) * expectedPredError P (fun t ↦ (f t).grad) x m T +
          ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T) +
        dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T := by
  intro x
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hβ : 0 ≤ β := (f 0).nonneg_beta_of_domain dom
  have hα0 : 0 ≤ δ / dom.r := div_nonneg hδ0.le dom.r_pos.le
  have hα1 : δ / dom.r ≤ 1 := (div_le_one dom.r_pos).2 hδr
  let y := tpvrCenter dom (fun t ↦ (f t).fn) m v y0 η δ
  let y' := tpvrAux dom (fun t ↦ (f t).fn) m v y0 η δ
  let gHat := tpvrGrad dom (fun t ↦ (f t).fn) m v y0 η δ
  let yStar : EuclideanSpace ℝ (Fin d) := (1 - δ / dom.r) • u
  have hyStar_shr : yStar ∈ dom.shrunkSet (δ / dom.r) := dom.smul_mem_shrunkSet hu
  have hyStar_X : yStar ∈ dom.X := dom.shrunkSet_subset_X hα0 hα1 hyStar_shr
  have hy0_X : y0 ∈ dom.X := dom.shrunkSet_subset_X hα0 hα1 hy0
  have hf_meas : ∀ t, Measurable (f t).fn := fun t ↦ (f t).measurable_fn
  have hv_meas : ∀ t, Measurable[mΩ] (v t) := fun t ↦ meas_mono (F.le (t + 1)) (hv_adapt t)
  have hy_meas : ∀ t, Measurable[F t] (y t) :=
    measurable_tpvrCenter F dom hf_meas hm_adapt hv_adapt y0 η δ
  have hy_mem : ∀ t ω, y t ω ∈ dom.shrunkSet (δ / dom.r) :=
    tpvrCenter_mem_shrunkSet dom (fun t ↦ (f t).fn) m v y0 η δ
  have hy_X : ∀ t ω, y t ω ∈ dom.X := fun t ω ↦ dom.shrunkSet_subset_X hα0 hα1 (hy_mem t ω)
  have hx_mem : ∀ t ω, x t ω ∈ dom.X :=
    tpvrPlay_mem_X dom (fun t ↦ (f t).fn) m v y0 η hδ0.le hδr
  have hm_sq : ∀ t, Integrable (fun ω ↦ ‖m t ω‖ ^ 2) P := fun t ↦
    Integrable.of_bound
      ((meas_mono (F.le t) (hm_adapt t)).norm.pow_const 2).aestronglyMeasurable (L ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hm_bdd t ω) 2)
  have hm_int : ∀ t, Integrable (m t) P := fun t ↦
    Integrable.of_bound (meas_mono (F.le t) (hm_adapt t)).aestronglyMeasurable L
      (Eventually.of_forall (hm_bdd t))
  have hreg_int : Integrable (fun ω ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) P :=
    Integrable.of_bound ((Finset.measurable_sum (Finset.range T) fun t _ ↦
      ((f t).measurable_fn.comp (meas_mono (F.le (t + 1))
        (measurable_tpvrPlay F dom hf_meas hm_adapt hv_adapt y0 η δ t))).sub_const
        ((f t).fn u)).aestronglyMeasurable) ((T : ℝ) * (L * dom.D))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T|
            ≤ ∑ t ∈ Finset.range T, |(f t).fn (x t ω) - (f t).fn u| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range T, (L * dom.D) := Finset.sum_le_sum fun t _ ↦
              ((f t).abs_sub_le_of_mem hL (hx_mem t ω) hu).trans
                (mul_le_mul_of_nonneg_left (dom.norm_sub_le_D (hx_mem t ω) hu) hL)
          _ = (T : ℝ) * (L * dom.D) := by simp)
  have hgHat_bdd : ∀ t ω, ‖gHat t ω - m t ω‖ ≤ 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ :=
    fun t ω ↦ norm_tpvrGradEst_sub_pred_le dom (f t) hβ hδ0 hδr (hy_mem t ω) (hm_bdd t ω) (v t ω)
  have hgHat_meas : ∀ t, Measurable[mΩ] (gHat t) := fun t ↦
    measurable_tpvrGradEst_of (f t).fn (hf_meas t) (meas_mono (F.le t) (hy_meas t))
      (meas_mono (F.le t) (hm_adapt t)) (hv_meas t) δ
  have hsq_int : ∀ t, Integrable (fun ω ↦ ‖gHat t ω - m t ω‖ ^ 2) P := fun t ↦
    Integrable.of_bound
      (((hgHat_meas t).sub (meas_mono (F.le t) (hm_adapt t))).norm.pow_const 2).aestronglyMeasurable
      ((2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ) ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgHat_bdd t ω) 2)
  have hbias_int : ∀ t, Integrable (fun ω ↦ ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ) P :=
    fun t ↦ Integrable.of_bound (measurable_inner_of
        (((f t).measurable_grad.comp (meas_mono (F.le t) (hy_meas t))).sub (hgHat_meas t))
        ((meas_mono (F.le t) (hy_meas t)).sub_const yStar)).aestronglyMeasurable
      ((2 * L + 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ) * dom.D) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h2 : ‖(f t).grad (y t ω) - gHat t ω‖ ≤
            2 * L + 2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ := by
          rw [show (f t).grad (y t ω) - gHat t ω =
            ((f t).grad (y t ω) - m t ω) - (gHat t ω - m t ω) by abel]
          linarith [norm_sub_le ((f t).grad (y t ω) - m t ω) (gHat t ω - m t ω),
            norm_sub_le ((f t).grad (y t ω)) (m t ω), (f t).grad_norm_le _ (hy_X t ω),
            hm_bdd t ω, hgHat_bdd t ω]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul h2 (dom.norm_sub_le_D (hy_X t ω) hyStar_X) (norm_nonneg _) (by positivity)))
  have hpw : ∀ ω, staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ≤
      dom.D ^ 2 / (2 * η) + η * ∑ t ∈ Finset.range T, ‖gHat t ω - m t ω‖ ^ 2 +
        ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ +
        (L + L * dom.D / dom.r) * δ * T := fun ω ↦ by
    have hdec := staticRegret_le_shrunk dom f (x := fun t ↦ x t ω) (y := fun t ↦ y t ω)
      (v := fun t ↦ (v t ω : EuclideanSpace ℝ (Fin d))) T hL hu hδ0.le hδr
      (fun t _ ↦ hy_mem t ω) (fun t _ ↦ (norm_eq_of_mem_sphere (v t ω)).le) (fun t _ ↦ rfl)
    have hconv : ∑ t ∈ Finset.range T, ((f t).fn (y t ω) - (f t).fn yStar) ≤
        ∑ t ∈ Finset.range T, ⟪gHat t ω, y t ω - yStar⟫_ℝ +
          ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hc := (f t).sub_le_inner_grad (hy_X t ω) hyStar_X
      rw [show (f t).grad (y t ω) = gHat t ω + ((f t).grad (y t ω) - gHat t ω) by abel,
        inner_add_left] at hc
      linarith
    have hogd := optimistic_ogd_sum (dom.shrunkSet_nonempty (δ / dom.r))
      (dom.shrunkSet_isClosed (δ / dom.r)) (dom.shrunkSet_convex (δ / dom.r))
      (fun t ↦ y' t ω) (fun t ↦ y t ω) (fun t ↦ m t ω) (fun t ↦ gHat t ω)
      hη hyStar_shr (fun _ ↦ rfl) (fun _ ↦ rfl) T
    have hdiam : ‖yStar - y' 0 ω‖ ^ 2 / (2 * η) ≤ dom.D ^ 2 / (2 * η) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (dom.norm_sub_le_D hyStar_X hy0_X) 2) (by positivity)
    linarith
  let f1 : Ω → ℝ := fun _ ↦ dom.D ^ 2 / (2 * η)
  let f2 : Ω → ℝ := fun ω ↦ η * ∑ t ∈ Finset.range T, ‖gHat t ω - m t ω‖ ^ 2
  let f3 : Ω → ℝ :=
    fun ω ↦ ∑ t ∈ Finset.range T, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ
  let f4 : Ω → ℝ := fun _ ↦ (L + L * dom.D / dom.r) * δ * T
  have hi1 : Integrable f1 P := integrable_const _
  have hi2 : Integrable f2 P :=
    (integrable_finsetSum (Finset.range T) fun t _ ↦ hsq_int t).const_mul η
  have hi3 : Integrable f3 P := integrable_finsetSum (Finset.range T) fun t _ ↦ hbias_int t
  have hi4 : Integrable f4 P := integrable_const _
  have hi12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hi1.add hi2
  have hi123 : Integrable (fun ω ↦ (f1 ω + f2 ω) + f3 ω) P := hi12.add hi3
  have hi1234 : Integrable (fun ω ↦ ((f1 ω + f2 ω) + f3 ω) + f4 ω) P := hi123.add hi4
  have hint := integral_mono hreg_int hi1234 hpw
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2] at hint
  dsimp only [f1, f2, f3, f4] at hint
  rw [integral_const, integral_const] at hint
  simp only [smul_eq_mul, probReal_univ, one_mul] at hint
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hsq_int t,
    integral_finsetSum _ fun t _ ↦ hbias_int t] at hint
  have hsm := sum_integral_tpvrGradEst_sub_sq_le F hv_meas hv_law hv_indep dom f hβ hδ0 hδr
    y m hy_meas hy_mem hm_adapt hm_sq T
  have hbias_sum : ∑ t ∈ Finset.range T,
      ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ ∂P ≤
      dom.D * d * β * δ * T / 2 := by
    have hterm : ∀ t ∈ Finset.range T,
        ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ ∂P ≤
          dom.D * d * β * δ / 2 := fun t _ ↦ by
      have hgrad_int : Integrable (fun ω ↦ (f t).grad (y t ω)) P :=
        Integrable.of_bound
          ((f t).measurable_grad.comp (meas_mono (F.le t) (hy_meas t))).aestronglyMeasurable L
          (Eventually.of_forall fun ω ↦ (f t).grad_norm_le _ (hy_X t ω))
      have hgHat_int : Integrable (gHat t) P :=
        Integrable.mono' ((hm_int t).norm.add (integrable_const
          (2 * (d : ℝ) * L + ((d : ℝ) / 2) * β * δ))) (hgHat_meas t).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            dsimp only [Pi.add_apply]
            have htri := norm_add_le (m t ω) (gHat t ω - m t ω)
            rw [add_sub_cancel] at htri; exact htri.trans (add_le_add le_rfl (hgHat_bdd t ω)))
      have hpull : P[fun ω ↦ ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ | F t] =ᵐ[P]
          fun ω ↦ ⟪P[fun ω ↦ (f t).grad (y t ω) - gHat t ω | F t] ω, y t ω - yStar⟫_ℝ := by
        have hinner : ∀ a b : EuclideanSpace ℝ (Fin d),
            ((innerSL ℝ) a) b = ⟪a, b⟫_ℝ := fun a b ↦ by simp
        have hraw := condExp_bilin_of_aestronglyMeasurable_right (μ := P) (m := F t)
          (innerSL ℝ) ((hy_meas t).sub_const yStar).aestronglyMeasurable
          ((hbias_int t).congr (Eventually.of_forall fun ω ↦ (hinner _ _).symm))
          (hgrad_int.sub hgHat_int)
        simpa only [hinner, Pi.sub_apply] using hraw
      have hsub_ce : P[fun ω ↦ (f t).grad (y t ω) - gHat t ω | F t] =ᵐ[P]
          fun ω ↦ P[fun ω ↦ (f t).grad (y t ω) | F t] ω - P[gHat t | F t] ω :=
        condExp_sub hgrad_int hgHat_int (F t)
      have hgrad_ce : P[fun ω ↦ (f t).grad (y t ω) | F t] = fun ω ↦ (f t).grad (y t ω) :=
        condExp_of_stronglyMeasurable (F.le t)
          ((f t).measurable_grad.comp (hy_meas t)).stronglyMeasurable hgrad_int
      have htp_ce : P[gHat t | F t] =ᵐ[P] fun ω ↦ (f t).grad (y t ω) +
          P[fun ω ↦ smoothnessBias d (f t).fn (f t).grad (y t ω)
            (v t ω : EuclideanSpace ℝ (Fin d)) δ | F t] ω :=
        condExp_tpvrGradEst_eq (F.le t) (hv_meas t) (hv_law t) (hv_indep t)
          dom (f t) hβ hδ0 hδr (hy_meas t) (hy_mem t) (hm_adapt t) (hm_int t)
      have hbnorm := norm_condExp_smoothnessBias_le (P := P) (m := F t)
        dom (f t) hβ hδ0 hδr (hy_mem t) (v t)
      have hae : P[fun ω ↦ ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ | F t] ≤ᵐ[P]
          fun _ ↦ dom.D * d * β * δ / 2 := by
        filter_upwards [hpull, hsub_ce, htp_ce, hbnorm] with ω h1 h2 h3 h4
        rw [h1, h2, hgrad_ce, h3, sub_add_cancel_left]
        have hcs := real_inner_le_norm (-P[fun ω ↦ smoothnessBias d (f t).fn (f t).grad (y t ω)
          (v t ω : EuclideanSpace ℝ (Fin d)) δ | F t] ω) (y t ω - yStar)
        rw [norm_neg] at hcs
        have hmul := mul_le_mul h4 (dom.norm_sub_le_D (hy_X t ω) hyStar_X)
          (norm_nonneg _) (by positivity)
        linarith
      rw [← integral_condExp (F.le t)]
      have hint_ae := integral_mono_ae integrable_condExp (integrable_const _) hae
      rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at hint_ae
    calc ∑ t ∈ Finset.range T, ∫ ω, ⟪(f t).grad (y t ω) - gHat t ω, y t ω - yStar⟫_ℝ ∂P
        ≤ ∑ _ ∈ Finset.range T, (dom.D * d * β * δ / 2) := Finset.sum_le_sum hterm
      _ = dom.D * d * β * δ * T / 2 := by simp [nsmul_eq_mul]; ring
  have hη_sm : η * ∑ t ∈ Finset.range T, ∫ ω, ‖gHat t ω - m t ω‖ ^ 2 ∂P ≤
      η * (4 * (d : ℝ) * expectedPredError P (fun t ↦ (f t).grad) x m T +
        ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T) := mul_le_mul_of_nonneg_left hsm hη.le
  linarith

/-- **Theorem `thm:exp-regret`** for expected minimax regret `E[∑ f_t(x_t) - min_{u ∈ X} ∑ f_t(u)]`.
-/
theorem exp_regret_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {y0 : EuclideanSpace ℝ (Fin d)} {η δ : ℝ}
    (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r)) (hη : 0 < η) (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (T : ℕ) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) '' dom.X) ∂P ≤
      dom.D ^ 2 / (2 * η) +
        η * (4 * (d : ℝ) * expectedPredError P (fun t ↦ (f t).grad) x m T +
          ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T) +
        dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T := by
  intro x
  let Fsum : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∑ t ∈ Finset.range T, (f t).fn u
  have hFcont : Continuous Fsum := by
    have := fun t ↦ (f t).continuous_fn
    fun_prop
  obtain ⟨xStar, hxStar, hmin⟩ := dom.isCompact.exists_isMinOn dom.nonempty hFcont.continuousOn
  have hle : ∀ ω u, u ∈ dom.X →
      staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T ≤
        staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T := fun ω u hu ↦ by
    change ∑ t ∈ Finset.range T, ((f t).fn (x t ω) - (f t).fn u) ≤
      ∑ t ∈ Finset.range T, ((f t).fn (x t ω) - (f t).fn xStar)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    exact sub_le_sub_left (hmin hu) _
  have heq : ∀ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) '' dom.X) =
      staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T := fun ω ↦
    le_antisymm
      (csSup_le ⟨_, xStar, hxStar, rfl⟩ fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu)
      (le_csSup ⟨staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) xStar T,
        fun _ ⟨u, hu, he⟩ ↦ he ▸ hle ω u hu⟩ ⟨xStar, hxStar, rfl⟩)
  simp_rw [heq]
  exact exp_staticRegret_le F hv_adapt hv_law hv_indep dom f hm_adapt hm_bdd hy0 hη hδ0 hδr hxStar T

/-- **Theorem `thm:two_point`** (exact three-term bound matching `app_two_point.tex`). -/
theorem two_point_regret_exact {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {T : ℕ} (hT : 0 < T)
    {η δ : ℝ} {y0 : EuclideanSpace ℝ (Fin d)} (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (hη_eq : η = dom.D / Real.sqrt (8 * (d : ℝ) *
      (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1)))
    (hδ_eq : δ = min (Real.sqrt (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1) / ((d : ℝ) * β * T))
      (min (1 / (β * Real.sqrt T)) (dom.r / 2))) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) '' dom.X) ∂P ≤
      dom.D * Real.sqrt (2 * d * (S + 1)) + dom.D * Real.sqrt (2 * d * S) +
        (dom.D / Real.sqrt (8 * d)) * (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T) +
        (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) := by
  intro x S
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hS0 : 0 ≤ S := expectedPredError_nonneg P _ _ _ T
  have hS1 : 0 < S + 1 := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hS_def : expectedPredError P (fun t ↦ (f t).grad) x m T = S := rfl
  rw [hS_def] at hη_eq hδ_eq
  have hη : 0 < η := by
    rw [hη_eq]; exact div_pos dom.D_pos (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) hd0) hS1))
  have hδ0 : 0 < δ := by
    rw [hδ_eq]
    exact lt_min (div_pos (Real.sqrt_pos.2 hS1) (mul_pos (mul_pos hd0 hβ) hT0))
      (lt_min (div_pos one_pos (mul_pos hβ (Real.sqrt_pos.2 hT0))) (by linarith [dom.r_pos]))
  have hδ_le1 : δ ≤ Real.sqrt (S + 1) / ((d : ℝ) * β * T) := hδ_eq ▸ min_le_left _ _
  have hδr : δ ≤ dom.r :=
    (hδ_eq ▸ (min_le_right _ _).trans (min_le_right _ _)).trans (by linarith [dom.r_pos])
  have hexp := exp_regret_le F hv_adapt hv_law hv_indep dom f hm_adapt hm_bdd hy0 hη hδ0 hδr T
  have hA1 : dom.D ^ 2 / (2 * η) = dom.D * Real.sqrt (2 * d * (S + 1)) := by
    rw [hη_eq, show 8 * (d : ℝ) * (S + 1) = 2 ^ 2 * (2 * (d : ℝ) * (S + 1)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    field_simp [dom.D_pos.ne']
  have hA2 : 4 * (d : ℝ) * η * S ≤ dom.D * Real.sqrt (2 * d * S) := by
    rw [hη_eq]
    have hfrac : (4 * (d : ℝ) * S) / Real.sqrt (8 * (d : ℝ) * (S + 1)) ≤
        Real.sqrt (2 * (d : ℝ) * S) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hd0.le) hS1.le),
        show (4 * (d : ℝ) * S) ^ 2 / (8 * (d : ℝ) * (S + 1)) = (2 * (d : ℝ) * S) * (S / (S + 1))
          by field_simp [hd0.ne']; ring]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg two_pos.le hd0.le) hS0)
        ((div_le_one hS1).2 (by linarith))
    convert mul_le_mul_of_nonneg_left hfrac dom.D_nonneg using 1; ring
  have hB : η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T ≤
      (dom.D / Real.sqrt (8 * d)) * (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T) := by
    have hδ2 : δ ^ 2 ≤ (S + 1) / ((d : ℝ) ^ 2 * β ^ 2 * T ^ 2) := by
      have hp := pow_le_pow_left₀ hδ0.le hδ_le1 2
      rwa [div_pow, Real.sq_sqrt hS1.le, mul_pow, mul_pow] at hp
    have h1 : η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T ≤
        η * (1 / 2 + 4 / (d : ℝ)) * ((S + 1) / T) := by
      have hcoef : 0 ≤ η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 := by positivity
      calc η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T
          ≤ η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 *
              ((S + 1) / ((d : ℝ) ^ 2 * β ^ 2 * T ^ 2)) * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 hcoef) hT0.le
        _ = η * (1 / 2 + 4 / (d : ℝ)) * ((S + 1) / T) := by
            field_simp [hd0.ne', hβ.ne', hT0.ne']
    refine h1.trans_eq ?_
    rw [hη_eq, Real.sqrt_mul (mul_nonneg (by norm_num) hd0.le)]
    have hs : Real.sqrt (S + 1) ≠ 0 := (Real.sqrt_pos.2 hS1).ne'
    field_simp [hs]; rw [Real.sq_sqrt hS1.le]
  have hC : dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T ≤
      (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) := by
    have hcoef : 0 ≤ (dom.D * d * β / 2 + (L + L * dom.D / dom.r)) * T :=
      mul_nonneg (add_nonneg (div_nonneg (mul_nonneg (mul_nonneg dom.D_nonneg hd0.le) hβ.le)
        two_pos.le) (add_nonneg hL (div_nonneg (mul_nonneg hL dom.D_nonneg) dom.r_pos.le)))
        hT0.le
    calc dom.D * d * β * δ * T / 2 + (L + L * dom.D / dom.r) * δ * T
        = (dom.D * d * β / 2 + (L + L * dom.D / dom.r)) * T * δ := by ring
      _ ≤ (dom.D * d * β / 2 + (L + L * dom.D / dom.r)) * T *
            (Real.sqrt (S + 1) / ((d : ℝ) * β * T)) := mul_le_mul_of_nonneg_left hδ_le1 hcoef
      _ = (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) := by
          field_simp [hd0.ne', hβ.ne', hT0.ne']
  linarith [show η * (4 * (d : ℝ) * S + ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T) =
    4 * (d : ℝ) * η * S + η * ((d : ℝ) ^ 2 / 2 + 4 * d) * β ^ 2 * δ ^ 2 * T by ring]

/-- **Theorem `thm:two_point`** (explicit `O(D √(d S_bar_T))` closed-form bound). -/
theorem two_point_regret {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] (F : Filtration ℕ mΩ)
    {v : ℕ → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hv_adapt : ∀ t, Measurable[F (t + 1)] (v t))
    (hv_law : ∀ t, HasLaw (v t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (hv_indep : ∀ t, Indep (F t) (MeasurableSpace.comap (v t) inferInstance) P)
    (dom : BcoDomain d) {L β : ℝ} (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 < β)
    {m : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hm_adapt : ∀ t, Measurable[F t] (m t))
    (hm_bdd : ∀ t ω, ‖m t ω‖ ≤ L) {T : ℕ} (hT : 0 < T)
    {η δ : ℝ} {y0 : EuclideanSpace ℝ (Fin d)} (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (hη_eq : η = dom.D / Real.sqrt (8 * (d : ℝ) *
      (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1)))
    (hδ_eq : δ = min (Real.sqrt (expectedPredError P (fun t ↦ (f t).grad)
        (tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ) m T + 1) / ((d : ℝ) * β * T))
      (min (1 / (β * Real.sqrt T)) (dom.r / 2))) :
    let x := tpvrPlay dom (fun t ↦ (f t).fn) m v y0 η δ
    let S := expectedPredError P (fun t ↦ (f t).grad) x m T
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn) (fun t ↦ x t ω) u T) '' dom.X) ∂P ≤
      (2 * Real.sqrt 2 + 5 / 2 + 3 * L / (2 * dom.r * β)) * dom.D * Real.sqrt (d * (S + 1)) := by
  intro x S
  have hS0 : 0 ≤ S := expectedPredError_nonneg P _ _ _ T
  have hS1 : 0 < S + 1 := by linarith
  have hL : 0 ≤ L := (f 0).nonneg_L_of_nonempty dom.nonempty
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hr0 := dom.r_pos
  have hD0 := dom.D_nonneg
  have hex := two_point_regret_exact F hv_adapt hv_law hv_indep dom f hβ hm_adapt hm_bdd hT hy0
    hη_eq hδ_eq
  have hsqrt_le : Real.sqrt (S + 1) ≤ Real.sqrt (d * (S + 1)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hS1.le hd1)
  have hsqrt2 : Real.sqrt (2 * (d : ℝ) * (S + 1)) = Real.sqrt 2 * Real.sqrt (d * (S + 1)) := by
    rw [show 2 * (d : ℝ) * (S + 1) = 2 * ((d : ℝ) * (S + 1)) by ring, Real.sqrt_mul zero_le_two]
  have hA2 : Real.sqrt (2 * (d : ℝ) * S) ≤ Real.sqrt 2 * Real.sqrt (d * (S + 1)) :=
    (Real.sqrt_le_sqrt (by nlinarith [hd1])).trans hsqrt2.le
  have hB : (dom.D / Real.sqrt (8 * d)) * (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T) ≤
      2 * dom.D * Real.sqrt (d * (S + 1)) := by
    have hcoef1 : (1 / 2 + 4 / (d : ℝ)) ≤ 9 / 2 := by
      linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 4) hd1]
    have hcoef2 : (9 / 2 : ℝ) / Real.sqrt (8 * d) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
      have hs8 : 9 / 2 ≤ 2 * Real.sqrt 8 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num), Real.sqrt_nonneg 8]
      exact hs8.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right (by norm_num) hd1)) zero_le_two)
    calc (dom.D / Real.sqrt (8 * d)) * (1 / 2 + 4 / (d : ℝ)) * (Real.sqrt (S + 1) / T)
        = dom.D * ((1 / 2 + 4 / (d : ℝ)) / Real.sqrt (8 * d)) * (Real.sqrt (S + 1) / T) := by ring
      _ ≤ dom.D * 2 * Real.sqrt (d * (S + 1)) := mul_le_mul (mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right hcoef1 (Real.sqrt_nonneg _)).trans hcoef2) hD0)
          ((div_le_self (Real.sqrt_nonneg _) hT1).trans hsqrt_le) (by positivity) (by positivity)
      _ = 2 * dom.D * Real.sqrt (d * (S + 1)) := by ring
  have hC : (dom.D / 2 + (L * (1 + dom.D / dom.r)) / (d * β)) * Real.sqrt (S + 1) ≤
      (1 / 2 + 3 * L / (2 * dom.r * β)) * dom.D * Real.sqrt (d * (S + 1)) := by
    have hdom1 : 1 + dom.D / dom.r ≤ (3 / 2) * (dom.D / dom.r) := by
      have : (1 : ℝ) ≤ dom.D / (2 * dom.r) := (one_le_div (by positivity)).2 dom.two_mul_r_le_D
      linarith [show dom.D / (2 * dom.r) = (1 / 2) * (dom.D / dom.r) by ring]
    have hfrac : (L * (1 + dom.D / dom.r)) / (d * β) ≤ (3 * L / (2 * dom.r * β)) * dom.D :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdom1 hL) hβ
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 hβ.le)).trans_eq (by ring)
    exact mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hA1 : dom.D * Real.sqrt (2 * d * (S + 1)) =
      Real.sqrt 2 * dom.D * Real.sqrt (d * (S + 1)) := by rw [hsqrt2]; ring
  have hA2' : dom.D * Real.sqrt (2 * d * S) ≤
      Real.sqrt 2 * dom.D * Real.sqrt (d * (S + 1)) :=
    (mul_le_mul_of_nonneg_left hA2 hD0).trans_eq (by ring)
  linarith

/-- Non-vacuity witness for `two_point_regret` on `unitBallDomain 2` with `f_t(x) = ‖x‖^2 / 2`
(`L = 1`, `β = 1`, `δ = 1 / 2`, `S = 1 / 4 > 0`). -/
lemma two_point_nonvacuous :
    let dom := unitBallDomain 2
    let f : ℕ → SmoothConvexLoss dom.X 1 1 := fun _ ↦
      { fn := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
        grad := fun x ↦ x
        convex := ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ by
          simp only [smul_eq_mul]
          have h1 := norm_add_sq_real (a • x) (b • y)
          have h2 := norm_sub_sq_real x y
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
            inner_smul_left, inner_smul_right, conj_trivial] at h1
          have hlin : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - ‖a • x + b • y‖ ^ 2 =
              a * b * ‖x - y‖ ^ 2 := by rw [h1, h2]; ring
          rw [hab, one_mul] at hlin
          linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]⟩
        hasFDeriv := fun x ↦ by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          have hid : ∀ h : EuclideanSpace ℝ (Fin 2),
              (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - (innerSL ℝ x) h =
                (1 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
            rw [norm_add_sq_real, innerSL_apply_apply]; ring
          simp_rw [hid]
          refine Asymptotics.isLittleO_iff.2 fun c hc ↦
            Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < 2 * c))
              fun h hh ↦ ?_
          rw [mem_ball_zero_iff] at hh
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [norm_nonneg h]
        lipschitzOn := by
          rw [lipschitzOnWith_iff_dist_le_mul]
          intro x hx y hy
          have hR1 : dom.R = 1 := rfl
          have hx1 : ‖x‖ ≤ 1 := by
            simpa [dist_zero_right, hR1] using Metric.mem_closedBall.mp (dom.subset_ball hx)
          have hy1 : ‖y‖ ≤ 1 := by
            simpa [dist_zero_right, hR1] using Metric.mem_closedBall.mp (dom.subset_ball hy)
          rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal 1 zero_le_one, one_mul,
            show (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y‖ ^ 2 =
              ((‖x‖ + ‖y‖) / 2) * (‖x‖ - ‖y‖) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)).trans
            (by nlinarith [norm_nonneg (x - y)])
        grad_norm_le := fun x hx ↦ by
          have hR1 : dom.R = 1 := rfl
          simpa [dist_zero_right, hR1] using Metric.mem_closedBall.mp (dom.subset_ball hx)
        smoothOn := fun x _ y _ ↦ by simp }
    let η := dom.D / Real.sqrt (16 * ((1 / 4 : ℝ) + 1))
    let δ : ℝ := 1 / 2
    ∫ ω, sSup ((fun u ↦ staticRegret (fun t ↦ (f t).fn)
        (fun t ↦ tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
          (fun t ω ↦ ω t) 0 η δ t ω) u 1) '' dom.X) ∂sphereMeasure 2 ≤
      (2 * Real.sqrt 2 + 5 / 2 + 3 / (2 * dom.r)) * dom.D *
        Real.sqrt (2 * ((1 / 4 : ℝ) + 1)) := by
  intro dom f η δ
  have hzero : dom.projShrunk (δ / dom.r) 0 = 0 := by
    have h0 := dom.inner_sub_projShrunk_le_zero (δ / dom.r) 0 (dom.zero_mem_shrunkSet _)
    rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq] at h0
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _)))
  have hS : expectedPredError (sphereMeasure 2) (fun t ↦ (f t).grad)
      (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ)
      (fun _ _ ↦ 0) 1 = 1 / 4 := by
    change ∫ ω, ∑ t ∈ Finset.range 1, ‖(f t).grad (tpvrPlay dom (fun t ↦ (f t).fn)
      (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ t ω) - 0‖ ^ 2 ∂sphereMeasure 2 = 1 / 4
    have hpt : ∀ ω : sphereSampleSpace 2,
        ‖(f 0).grad (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
          (fun t ω ↦ ω t) 0 η δ 0 ω) - 0‖ ^ 2 = 1 / 4 := fun ω ↦ by
      have hc : tpvrCenter dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ 0 ω =
          0 := by simpa [tpvrCenter] using hzero
      simp only [tpvrPlay, hc, f, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere, mul_one, δ]
      norm_num
    simp only [Finset.sum_range_one, hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hη_eq : η = dom.D / Real.sqrt (8 * ((2 : ℕ) : ℝ) * (expectedPredError (sphereMeasure 2)
      (fun t ↦ (f t).grad) (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0)
        (fun t ω ↦ ω t) 0 η δ) (fun _ _ ↦ 0) 1 + 1)) := by
    rw [hS]; norm_num [η]
  have hδ_eq : δ = min (Real.sqrt (expectedPredError (sphereMeasure 2) (fun t ↦ (f t).grad)
      (tpvrPlay dom (fun t ↦ (f t).fn) (fun _ _ ↦ 0) (fun t ω ↦ ω t) 0 η δ)
        (fun _ _ ↦ 0) 1 + 1) / (((2 : ℕ) : ℝ) * 1 * ((1 : ℕ) : ℝ)))
      (min (1 / (1 * Real.sqrt ((1 : ℕ) : ℝ))) (dom.r / 2)) := by
    rw [hS]
    have hr1 : dom.r = 1 := rfl
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ((1 / 4 : ℝ) + 1) / 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((1 / 4 : ℝ) + 1) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    rw [hr1, min_eq_right (show (1 : ℝ) / 2 ≤ 1 / (1 * Real.sqrt ((1 : ℕ) : ℝ)) by norm_num)]
    rw [show (((2 : ℕ) : ℝ) * 1 * ((1 : ℕ) : ℝ)) = 2 by norm_num,
      show (1 / 2 : ℝ) = dom.r / 2 by rw [hr1]]
    rw [hr1]
    exact (min_eq_right hsq).symm
  have hbound := two_point_regret (sphereFiltration 2)
    (fun t ↦ measurable_eval_sphereFiltration 2 t) (hasLaw_eval_sphereMeasure 2)
    (indep_sphereFiltration_eval 2) dom f one_pos (m := fun _ _ ↦ 0) (fun _ ↦ measurable_const)
    (fun _ _ ↦ by simp) Nat.one_pos (y0 := 0) (dom.zero_mem_shrunkSet (δ / dom.r))
    hη_eq hδ_eq
  simpa [hS] using hbound

end AlgorithmAndRegret

end Papers.arxiv_2605_22191

end
