module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23944.Concentration
public import Papers.arxiv_2605_23944.Decomposition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Optimality Gap of Tilted Recommendation Distributions

Formalizes Section 4 (`sec:tilted_dist`), Theorem 7 (`thm:tilt_opt`), and Appendix F
(`app:proofs_tilt`) of `arXiv:2605.23944v1`, under standard Lean axioms.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_23944

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Part 1: Genuine Sampling Classes $\mathcal{Q}$ and $\mathcal{Q}^{\mathrm{Tilt}}$ -/

/-- Radial-equatorial sampling kernel on `FeatureSphere d` with radial law `P`. -/
def samplingKernel {d : ℕ} (m : FeatureSphere d) (P : Measure ℝ) : Measure (FeatureSphere d) :=
  (P.prod (TauCeti.Probability.uniformSphereMeasure (OrthSubspace m))).map
    (fun p ↦ sphereFromDecomp m p.1 p.2)

theorem samplingKernel_def {d : ℕ} (m : FeatureSphere d) (P : Measure ℝ) :
    samplingKernel m P = (P.prod (TauCeti.Probability.uniformSphereMeasure (OrthSubspace m))).map
      (fun p ↦ sphereFromDecomp m p.1 p.2) := by rfl

private lemma nontrivial_orthSubspace_of_le {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) :
    Nontrivial (OrthSubspace m) :=
  Module.finrank_pos_iff (R := ℝ).mp (by rw [finrank_orthSubspace]; omega)

/-- For `2 ≤ d` and probability `P`, `samplingKernel m P` is a probability measure. -/
theorem isProbabilityMeasure_samplingKernel {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d)
    {P : Measure ℝ} [IsProbabilityMeasure P] : IsProbabilityMeasure (samplingKernel m P) := by
  have := nontrivial_orthSubspace_of_le hd m; rw [samplingKernel_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_sphereFromDecomp m).aemeasurable).mpr inferInstance

/-- Deterministic-tilt sampling kernel on `FeatureSphere d` placing point mass at `v : ℝ`. -/
def tiltedKernel {d : ℕ} (m : FeatureSphere d) (v : ℝ) : Measure (FeatureSphere d) :=
  samplingKernel m (Measure.dirac v)

theorem tiltedKernel_def {d : ℕ} (m : FeatureSphere d) (v : ℝ) :
    tiltedKernel m v = samplingKernel m (Measure.dirac v) := by rfl

/-- General radial-equatorial sampling class $\mathcal{Q}$ with radial law on `[-1, 1]`. -/
def samplingClass (d : ℕ) : Set (FeatureSphere d → Measure (FeatureSphere d)) :=
  {q | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
    ∀ m, q m = samplingKernel m P}

theorem samplingClass_def (d : ℕ) : samplingClass d = {q | ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
    P (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧ ∀ m, q m = samplingKernel m P} := by rfl

/-- Deterministic-tilt subclass $\mathcal{Q}^{\mathrm{Tilt}}$ with `v ∈ [-1, 1]`. -/
def tiltedSamplingClass (d : ℕ) : Set (FeatureSphere d → Measure (FeatureSphere d)) :=
  {q | ∃ v ∈ Set.Icc (-1 : ℝ) 1, ∀ m, q m = tiltedKernel m v}

theorem tiltedSamplingClass_def (d : ℕ) : tiltedSamplingClass d =
    {q | ∃ v ∈ Set.Icc (-1 : ℝ) 1, ∀ m, q m = tiltedKernel m v} := by rfl

/-- Every `m ↦ tiltedKernel m v` with `v ∈ [-1, 1]` lies in `tiltedSamplingClass d`. -/
theorem tiltedKernel_mem_tiltedSamplingClass (d : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (fun m : FeatureSphere d ↦ tiltedKernel m v) ∈ tiltedSamplingClass d := ⟨v, hv, fun _ ↦ rfl⟩

/-- Every deterministic-tilt kernel family belongs to `samplingClass d`. -/
theorem tiltedSamplingClass_subset_samplingClass (d : ℕ)
    : tiltedSamplingClass d ⊆ samplingClass d := by
  rintro q ⟨v, hv, hq⟩
  refine ⟨Measure.dirac v, inferInstance, ?_, fun m ↦ by rw [hq m, tiltedKernel_def]⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hv]

private lemma aemeasurable_pair_of_map_eq_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ × β}
    {ν₁ : Measure ℝ} {ν₂ : Measure β} [IsProbabilityMeasure ν₂] (hν₁ : ν₁ ≪ volume)
    (hmap : μ.map f = ν₁.prod ν₂) : AEMeasurable f μ := by
  have hne : (Set.univ : Set β).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact (zero_ne_one (α := ℝ≥0∞)) (by simpa [h] using IsProbabilityMeasure.measure_univ (μ := ν₂))
  have : Nonempty β := ⟨hne.some⟩; by_contra hnot
  have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero μ)
  let z₀ : ℝ × β := Classical.ofNonempty
  have heval := congrArg (fun ν ↦ ν ({z₀.1} ×ˢ (Set.univ : Set β))) (hmap.symm.trans hdir)
  simp only [Measure.prod_prod, hν₁ Real.volume_singleton, zero_mul, Measure.dirac_apply' _
    ((measurableSet_singleton _).prod MeasurableSet.univ)] at heval
  rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_singleton _) (Set.mem_univ _)),
    Pi.one_apply] at heval; exact zero_ne_one heval

private lemma samplingKernel_fidelityMeasure_eq_posteriorMeasure {d : ℕ} (hd : 2 ≤ d)
    (m : FeatureSphere d) {κ : ℝ} (hκ : 0 ≤ κ) :
    samplingKernel m (fidelityMeasure d κ) = posteriorMeasure m κ := by
  have := nontrivial_orthSubspace_of_le hd m; have := isProbabilityMeasure_posteriorMeasure m hκ
  have := isProbabilityMeasure_fidelityMeasure hd hκ
  have hmap := map_msgFidelity_orthSphereComponent_posteriorMeasure hd m hκ
  have haemeas := aemeasurable_pair_of_map_eq_prod
    (by rw [fidelityMeasure_def]; exact withDensity_absolutelyContinuous _ _) hmap
  rw [samplingKernel_def, ← hmap, AEMeasurable.map_map_of_aemeasurable
    (measurable_sphereFromDecomp m).aemeasurable haemeas, show (fun p : ℝ × OrthSphere m ↦
      sphereFromDecomp m p.1 p.2) ∘ (fun x ↦ (msgFidelity m x, orthSphereComponent hd m x)) = id
    from funext fun x ↦ Subtype.ext <| by
      rw [Function.comp_apply, id_eq, coe_sphereFromDecomp_of_mem m
        (abs_le.mp (abs_msgFidelity_le_one m x)), ← orthComponent_eq_coe_orthSphereComponent hd m x,
        ← featureSphere_eq_msgFidelity_add_orthComponent hd m x], Measure.map_id]

/-- For `2 ≤ d` and `0 ≤ κ`, the Bayesian posterior kernel belongs to `samplingClass d`. -/
theorem posteriorMeasure_mem_samplingClass {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    (fun m : FeatureSphere d ↦ posteriorMeasure m κ) ∈ samplingClass d := by
  refine ⟨fidelityMeasure d κ, isProbabilityMeasure_fidelityMeasure hd hκ, ?_,
    fun m ↦ (samplingKernel_fidelityMeasure_eq_posteriorMeasure hd m hκ).symm⟩
  rw [fidelityMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
    setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Icc.compl fun w hw ↦
      by rw [fidelityPDF_of_notMem_Ioo (fun h ↦ hw (Ioo_subset_Icc_self h)), ENNReal.ofReal_zero],
    lintegral_zero]

/-! ### Part 2: General Sampling Interaction and Expected Utility -/

/-- Conditional distribution of an $n$-item recommendation menu sampled i.i.d. from `q m`. -/
def samplingMenuMeasure {d : ℕ} (q : FeatureSphere d → Measure (FeatureSphere d))
    (m : FeatureSphere d) (n : ℕ) : Measure (Fin n → FeatureSphere d) := Measure.pi (fun _ ↦ q m)

theorem samplingMenuMeasure_def {d : ℕ} (q : FeatureSphere d → Measure (FeatureSphere d))
    (m : FeatureSphere d) (n : ℕ) : samplingMenuMeasure q m n = Measure.pi (fun _ ↦ q m) := by rfl

/-- When `q m` is a probability measure, `samplingMenuMeasure q m n` is a probability measure. -/
theorem isProbabilityMeasure_samplingMenuMeasure {d : ℕ}
    (q : FeatureSphere d → Measure (FeatureSphere d)) (m : FeatureSphere d)
    [IsProbabilityMeasure (q m)] (n : ℕ) : IsProbabilityMeasure (samplingMenuMeasure q m n) := by
  rw [samplingMenuMeasure_def]; infer_instance

/-- Full three-stage interaction measure on `(h, m, θs)` under sampling kernel `q`. -/
def samplingInteractionMeasure (d : ℕ) (κ : ℝ) (q : FeatureSphere d → Measure (FeatureSphere d))
    (n : ℕ) : Measure (FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d)) :=
  (priorMeasure d).bind (fun h ↦ (messageMeasure h κ).bind (fun m ↦
    (samplingMenuMeasure q m n).map (fun θs ↦ (h, m, θs))))

theorem samplingInteractionMeasure_def (d : ℕ) (κ : ℝ)
    (q : FeatureSphere d → Measure (FeatureSphere d)) (n : ℕ) :
    samplingInteractionMeasure d κ q n = (priorMeasure d).bind (fun h ↦ (messageMeasure h κ).bind
      (fun m ↦ (samplingMenuMeasure q m n).map (fun θs ↦ (h, m, θs)))) := by rfl

/-- Expected product utility under sampling scheme `q`. -/
def expectedSamplingUtility (d : ℕ) (κ : ℝ) (q : FeatureSphere d → Measure (FeatureSphere d))
    (n : ℕ) : ℝ := ∫ ω, menuMaxUtility ω.1 ω.2.2 ∂samplingInteractionMeasure d κ q n

theorem expectedSamplingUtility_def (d : ℕ) (κ : ℝ) (q : FeatureSphere d →
    Measure (FeatureSphere d))
    (n : ℕ) : expectedSamplingUtility d κ q n =
      ∫ ω, menuMaxUtility ω.1 ω.2.2 ∂samplingInteractionMeasure d κ q n := by rfl

/-- For `n = 0`, `expectedSamplingUtility d κ q 0 = 0` for any sampling kernel `q`. -/
@[simp] theorem expectedSamplingUtility_zero (d : ℕ) (κ : ℝ)
    (q : FeatureSphere d → Measure (FeatureSphere d)) : expectedSamplingUtility d κ q 0 = 0 := by
  simp [expectedSamplingUtility_def]

/-- Under `q m = posteriorMeasure m κ`, `expectedSamplingUtility` equals `expectedMenuUtility`. -/
theorem expectedSamplingUtility_posteriorMeasure (d : ℕ) (κ : ℝ) (n : ℕ) :
    expectedSamplingUtility d κ (fun m ↦ posteriorMeasure m κ) n = expectedMenuUtility d κ n := by
  rw [expectedSamplingUtility_def, expectedMenuUtility_def, samplingInteractionMeasure_def,
    interactionMeasure_def]; simp_rw [samplingMenuMeasure_def, menuMeasure_def]

private lemma ae_mem_Ioo_fidelityMeasure' {d : ℕ} (κ : ℝ) :
    ∀ᵐ w ∂fidelityMeasure d κ, w ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [ae_iff, fidelityMeasure_def, show {w : ℝ | w ∉ Set.Ioo (-1 : ℝ) 1} = (Set.Ioo (-1) 1)ᶜ
      from rfl, withDensity_apply _ measurableSet_Ioo.compl, setLIntegral_congr_fun
      measurableSet_Ioo.compl (fun _ hw ↦ by
        rw [fidelityPDF_of_notMem_Ioo hw, ENNReal.ofReal_zero])]; simp

private lemma ae_mem_Ioo_orthTupleMeasure {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    ∀ᵐ xs ∂orthTupleMeasure d n, ∀ i, xs i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  rw [orthTupleMeasure_def, eventually_all]
  exact fun _ ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n ↦ fidelityMeasure (d - 1) 0)).eventually (ae_mem_Ioo_fidelityMeasure' 0)

private lemma aemeasurable_orthSphereComponent {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) :
    AEMeasurable (orthSphereComponent hd m) (priorMeasure d) := by
  have := nontrivial_orthSubspace_of_le hd m; have := isProbabilityMeasure_fidelityMeasure hd le_rfl
  have := isProbabilityMeasure_priorMeasure (by omega : 1 ≤ d)
  have hmap := map_msgFidelity_orthSphereComponent_posteriorMeasure hd m (κ := 0) le_rfl
  rw [posteriorMeasure_zero] at hmap
  exact (aemeasurable_pair_of_map_eq_prod
    (by rw [fidelityMeasure_def]; exact withDensity_absolutelyContinuous _ _) hmap).snd

private lemma ae_mem_Ioo_msgFidelity_priorMeasure {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d) :
    ∀ᵐ x ∂priorMeasure d, msgFidelity m x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hmap : (priorMeasure d).map (msgFidelity m) = fidelityMeasure d 0 := by
    rw [← posteriorMeasure_zero m, map_msgFidelity_posteriorMeasure hd m 0]
  rw [ae_iff, show {x : FeatureSphere d | ¬msgFidelity m x ∈ Set.Ioo (-1 : ℝ) 1} =
      msgFidelity m ⁻¹' (Set.Ioo (-1 : ℝ) 1)ᶜ from rfl,
    ← Measure.map_apply (measurable_msgFidelity m) measurableSet_Ioo.compl, hmap]
  exact ae_iff.mp (ae_mem_Ioo_fidelityMeasure' 0)

private def reconstructFromPrior {d : ℕ} (m : FeatureSphere d) (v : ℝ) (x : FeatureSphere d) :
    FeatureSphere d :=
  if h : v ∈ Set.Icc (-1 : ℝ) 1 ∧
      (x : FeatureSpace d) - msgFidelity m x • (m : FeatureSpace d) ≠ 0 then
    let z := (x : FeatureSpace d) - msgFidelity m x • (m : FeatureSpace d); let u := ‖z‖⁻¹ • z
    ⟨v • (m : FeatureSpace d) + Real.sqrt (1 - v ^ 2) • u, by
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h.2)]
      have hm : ‖(m : FeatureSpace d)‖ = 1 := norm_eq_of_mem_sphere m
      have hz : ⟪(m : FeatureSpace d), z⟫ = 0 := by
        simp [z, inner_sub_right, real_inner_smul_right, hm, msgFidelity_eq_inner]
      have horth : ⟪v • (m : FeatureSpace d), Real.sqrt (1 - v ^ 2) • u⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right,
          show ⟪(m : FeatureSpace d), u⟫ = 0 by simp [u, real_inner_smul_right, hz],
          mul_zero, mul_zero]
      rw [Metric.mem_sphere, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
        show ‖v • (m : FeatureSpace d) + Real.sqrt (1 - v ^ 2) • u‖ ^ 2 = 1 by
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul, hm, hu, mul_one,
            mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
            Real.sq_sqrt (by nlinarith [h.1.1, h.1.2])]; ring, Real.sqrt_one]⟩
  else m

private lemma measurable_reconstructFromPrior {d : ℕ} : Measurable (Function.uncurry
    fun (m : FeatureSphere d) (p : ℝ × FeatureSphere d) ↦ reconstructFromPrior m p.1 p.2) := by
  let S : Set (FeatureSphere d × (ℝ × FeatureSphere d)) := {q | q.2.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
    (q.2.2 : FeatureSpace d) - msgFidelity q.1 q.2.2 • (q.1 : FeatureSpace d) ≠ 0}
  have hS : MeasurableSet S := (measurableSet_Icc.preimage (measurable_fst.comp
    measurable_snd)).inter ((measurableSet_singleton (0 : FeatureSpace d)).compl.preimage
      (by simp_rw [msgFidelity_eq_inner]; fun_prop))
  have hcoe : (fun q : FeatureSphere d × (ℝ × FeatureSphere d) ↦
      (reconstructFromPrior q.1 q.2.1 q.2.2 : FeatureSpace d)) = fun q ↦ if q ∈ S then
        let z := (q.2.2 : FeatureSpace d) - msgFidelity q.1 q.2.2 • (q.1 : FeatureSpace d)
        q.2.1 • (q.1 : FeatureSpace d) + Real.sqrt (1 - q.2.1 ^ 2) • (‖z‖⁻¹ • z)
      else (q.1 : FeatureSpace d) := by
    ext q : 1; dsimp only [reconstructFromPrior, S]; simp only [Set.mem_ofPred_eq]
    rw [apply_dite (fun x : FeatureSphere d ↦ (x : FeatureSpace d))]; split_ifs <;> rfl
  refine Measurable.subtype_mk (hcoe ▸ Measurable.ite hS ?_ (by fun_prop))
  simp_rw [msgFidelity_eq_inner]; fun_prop

private lemma samplingKernel_eq_map_reconstruct {d : ℕ} (hd : 2 ≤ d) (m : FeatureSphere d)
    {P : Measure ℝ} (hP : P (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    samplingKernel m P =
      (P.prod (priorMeasure d)).map (fun p ↦ reconstructFromPrior m p.1 p.2) := by
  have := isProbabilityMeasure_priorMeasure (by omega : 1 ≤ d)
  have hP_ae : ∀ᵐ v ∂P, v ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff, show {v : ℝ | ¬v ∈ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ from rfl, hP]
  have := nontrivial_orthSubspace_of_le hd m; let g := aemeasurable_orthSphereComponent hd m
  have horth : (priorMeasure d).map g.mk =
      TauCeti.Probability.uniformSphereMeasure (OrthSubspace m) := by
    rw [← Measure.map_congr g.ae_eq_mk, ← posteriorMeasure_zero m,
      map_orthSphereComponent_posteriorMeasure hd m le_rfl]
  rw [samplingKernel_def, ← horth, ← Measure.map_id (μ := P), Measure.map_prod_map _ _
      measurable_id g.measurable_mk, Measure.map_id,
    Measure.map_map (measurable_sphereFromDecomp m) (measurable_id.prodMap g.measurable_mk)]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP_ae,
    Measure.quasiMeasurePreserving_snd.ae g.ae_eq_mk,
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_Ioo_msgFidelity_priorMeasure hd m)]
    with ⟨v, x⟩ hv hgk hx
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq] at hgk ⊢; rw [← hgk]
  let z := (x : FeatureSpace d) - msgFidelity m x • (m : FeatureSpace d)
  have hz_eq : z = Real.sqrt (1 - (msgFidelity m x) ^ 2) • orthComponent m x := by
    dsimp only [z]; rw [featureSphere_eq_msgFidelity_add_orthComponent hd m x, add_sub_cancel_left]
  have hs_pos : 0 < Real.sqrt (1 - (msgFidelity m x) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  have hnorm_z : ‖z‖ = Real.sqrt (1 - (msgFidelity m x) ^ 2) := by
    rw [hz_eq, norm_smul, norm_orthComponent hd m x, mul_one, Real.norm_of_nonneg hs_pos.le]
  have hz_ne : z ≠ 0 := fun h0 ↦ hs_pos.ne' (by simpa [h0] using hnorm_z.symm)
  have hu_eq : ‖z‖⁻¹ • z = ((orthSphereComponent hd m x : OrthSubspace m) : FeatureSpace d) := by
    rw [hnorm_z, hz_eq, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul,
      orthComponent_eq_coe_orthSphereComponent hd m x]
  refine Subtype.ext ?_; rw [coe_sphereFromDecomp_of_mem m hv]; dsimp only [reconstructFromPrior]
  split_ifs with hcond
  · exact congrArg (fun u ↦ v • (m : FeatureSpace d) + Real.sqrt (1 - v ^ 2) • u) hu_eq.symm
  · exact absurd ⟨hv, hz_ne⟩ hcond

private lemma measurable_samplingKernel {d : ℕ} (hd : 2 ≤ d) {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : P (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    Measurable (fun m : FeatureSphere d ↦ samplingKernel m P) := by
  simp_rw [samplingKernel_eq_map_reconstruct hd _ hP]
  exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry measurable_reconstructFromPrior

private lemma measurable_map_prodMk_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : α → Measure β} (hfin : ∀ a, IsFiniteMeasure (μ a)) (hμ : Measurable μ) :
    Measurable (fun a : α ↦ (μ a).map (fun b ↦ (a, b))) := by
  have : ∀ a : α, IsFiniteMeasure ((μ a).map (fun b ↦ (a, b))) := fun a ↦
    have := hfin a; Measure.isFiniteMeasure_map (μ a) (fun b ↦ (a, b))
  refine Measurable.measure_of_isPiSystem (S := Set.image2 (· ×ˢ ·) {s | MeasurableSet s}
      {t | MeasurableSet t}) generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [show (fun a : α ↦ ((μ a).map (fun b ↦ (a, b))) (s ×ˢ t)) = fun a ↦
        s.indicator (fun a' ↦ μ a' t) a from funext fun a ↦ by
      rw [Measure.map_apply (by fun_prop) (hs.prod ht)]; by_cases ha : a ∈ s <;> simp [ha]]
    exact ((Measure.measurable_coe ht).comp hμ).indicator hs
  · rw [show (fun a : α ↦ ((μ a).map (fun b ↦ (a, b))) Set.univ) = fun a ↦ μ a Set.univ from
      funext fun a ↦ by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]]
    exact (Measure.measurable_coe MeasurableSet.univ).comp hμ

private lemma measurable_samplingMenu_triple {d : ℕ}
    {q : FeatureSphere d → Measure (FeatureSphere d)} (hq_meas : Measurable q)
    (hq_prob : ∀ m, IsProbabilityMeasure (q m)) (n : ℕ) :
    Measurable (fun m : FeatureSphere d ↦ samplingMenuMeasure q m n) ∧
      Measurable (fun p : FeatureSphere d × FeatureSphere d ↦
        (samplingMenuMeasure q p.2 n).map (fun θs ↦ (p.1, p.2, θs))) := by
  have hfin_m : ∀ m, IsFiniteMeasure (samplingMenuMeasure q m n) := fun m ↦ by
    have := hq_prob m; have := isProbabilityMeasure_samplingMenuMeasure q m n; infer_instance
  have hpi : IsPiSystem (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦
      {s : Set (FeatureSphere d) | MeasurableSet s}) := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    exact ⟨fun i ↦ s₁ i ∩ s₂ i, fun i _ ↦ show MeasurableSet (s₁ i ∩ s₂ i) from
      (hs₁ i (Set.mem_univ i)).inter (hs₂ i (Set.mem_univ i)), by ext f; simp [forall_and]⟩
  have hmenu : Measurable (fun m : FeatureSphere d ↦ samplingMenuMeasure q m n) := by
    refine Measurable.measure_of_isPiSystem (S := Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦
        {s | MeasurableSet s}) generateFrom_pi.symm hpi ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      rw [show (fun m : FeatureSphere d ↦ samplingMenuMeasure q m n (Set.univ.pi s)) =
          fun m ↦ ∏ i : Fin n, q m (s i) from funext fun m ↦ by
        have := hq_prob m; simp only [samplingMenuMeasure_def, Measure.pi_pi]]
      exact Finset.measurable_prod _ fun i _ ↦
        (Measure.measurable_coe (hs i (Set.mem_univ i))).comp hq_meas
    · rw [show (fun m : FeatureSphere d ↦ samplingMenuMeasure q m n Set.univ) =
          fun m ↦ ∏ _i : Fin n, q m Set.univ from funext fun m ↦ by
        have := hq_prob m; rw [show (Set.univ : Set (Fin n → FeatureSphere d)) =
          Set.univ.pi (fun _ ↦ Set.univ) by simp]; simp only [samplingMenuMeasure_def,
            Measure.pi_pi]]
      exact Finset.measurable_prod _ fun _ _ ↦
        (Measure.measurable_coe MeasurableSet.univ).comp hq_meas
  let e := MeasurableEquiv.prodAssoc
    (α := FeatureSphere d) (β := FeatureSphere d) (γ := Fin n → FeatureSphere d)
  refine ⟨hmenu, ?_⟩
  rw [show (fun p : FeatureSphere d × FeatureSphere d ↦
      (samplingMenuMeasure q p.2 n).map (fun θs ↦ (p.1, p.2, θs))) =
      (Measure.map e) ∘ (fun p ↦ (samplingMenuMeasure q p.2 n).map (fun θs ↦ (p, θs))) from
    funext fun ⟨h, m⟩ ↦ by
      simp only [Function.comp_apply]; rw [Measure.map_map e.measurable (by fun_prop)]; rfl]
  exact (Measure.measurable_map _ e.measurable).comp
    (measurable_map_prodMk_left (fun p ↦ hfin_m p.2) (hmenu.comp measurable_snd))

/-! ### Part 3: Scalar Product-Measure Representation for General Kernels -/

/-- Scalar product law $(W, (V_i)_{i < n}, (X_i)_{i < n})$ for a radial sampling law `P`. -/
def samplingScalarMeasure (d : ℕ) (κ : ℝ) (P : Measure ℝ) (n : ℕ) :
    Measure (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
  (fidelityMeasure d κ).prod ((Measure.pi (fun _ : Fin n ↦ P)).prod (orthTupleMeasure d n))

theorem samplingScalarMeasure_def (d : ℕ) (κ : ℝ) (P : Measure ℝ) (n : ℕ) :
    samplingScalarMeasure d κ P n = (fidelityMeasure d κ).prod
      ((Measure.pi (fun _ : Fin n ↦ P)).prod (orthTupleMeasure d n)) := by rfl

/-- For `3 ≤ d`, `0 ≤ κ`, and probability `P`, `samplingScalarMeasure d κ P n` is a probability. -/
theorem isProbabilityMeasure_samplingScalarMeasure {d : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (samplingScalarMeasure d κ P n) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_orthTupleMeasure hd n; rw [samplingScalarMeasure_def]; infer_instance

private lemma productUtility_sphereFromDecomp_sphereFromDecomp {d : ℕ} (m : FeatureSphere d)
    {w v : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) (y z : OrthSphere m) :
    productUtility (sphereFromDecomp m w y) (sphereFromDecomp m v z) =
      scalarItemUtility w v ⟪(y : OrthSubspace m), (z : OrthSubspace m)⟫ := by
  rw [productUtility_apply, coe_sphereFromDecomp_of_mem m hw y,
    coe_sphereFromDecomp_of_mem m hv z, scalarItemUtility_apply]
  have hm : ⟪(m : FeatureSpace d), (m : FeatureSpace d)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere m, one_pow]
  have hmy : ⟪(m : FeatureSpace d), ((y : OrthSubspace m) : FeatureSpace d)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.1.2
  have hmz : ⟪(m : FeatureSpace d), ((z : OrthSubspace m) : FeatureSpace d)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.1.2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hm, hmz, (real_inner_comm _ _).trans hmy, Submodule.coe_inner]; ring

private lemma map_unzip_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ μ.prod ν)).map
        (fun f : Fin n → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
      (Measure.pi (fun _ : Fin n ↦ μ)).prod (Measure.pi (fun _ : Fin n ↦ ν)) := by
  let U := fun f : Fin n → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  symm; refine Measure.prod_eq_generateFrom _root_.generateFrom_pi _root_.generateFrom_pi
    isPiSystem_pi isPiSystem_pi (Measure.FiniteSpanningSetsIn.pi fun _ ↦ μ.toFiniteSpanningSetsIn)
    (Measure.FiniteSpanningSetsIn.pi fun _ ↦ ν.toFiniteSpanningSetsIn) ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [Measure.map_apply (by fun_prop : Measurable U) ((MeasurableSet.univ_pi fun i ↦
      hs i trivial).prod (MeasurableSet.univ_pi fun i ↦ ht i trivial)),
    show U ⁻¹' ((Set.univ.pi s) ×ˢ (Set.univ.pi t)) = Set.univ.pi (fun i ↦ s i ×ˢ t i) by
      ext f; simp [U, forall_and], Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod _ _

private lemma map_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ)
    (μd : Measure δ) [SFinite μb] [SFinite μc] [SFinite μd] :
    ((μa.prod μb).prod (μc.prod μd)).map (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μa.prod μc).prod (μb.prod μd) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  let g : (α × β) × γ × δ → ℝ≥0∞ := fun q ↦ f ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hg : Measurable g := hf.comp (by fun_prop)
  rw [lintegral_map hf (by fun_prop), lintegral_prod g hg.aemeasurable,
    lintegral_prod f hf.aemeasurable, lintegral_prod _ hg.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  simp_rw [show ∀ b : β, (∫⁻ y, g ((a, b), y) ∂μc.prod μd) = ∫⁻ c, ∫⁻ d, f ((a, c), (b, d)) ∂μd
      ∂μc from fun b ↦
      lintegral_prod _ (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable,
    show ∀ c : γ, (∫⁻ y, f ((a, c), y) ∂μb.prod μd) = ∫⁻ b, ∫⁻ d, f ((a, c), (b, d)) ∂μd ∂μb
      from fun c ↦ lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  exact lintegral_lintegral_swap (hf.comp (by fun_prop) : Measurable (fun q : (β × γ) × δ ↦
    f ((a, q.1.2), (q.1.1, q.2)))).lintegral_prod_right'.aemeasurable

private lemma expectedSamplingUtility_eq_integral_prod {d n : ℕ} (hd : 1 ≤ d) {κ : ℝ}
    (hκ : 0 ≤ κ) {q : FeatureSphere d → Measure (FeatureSphere d)} (hq_meas : Measurable q)
    (hq_prob : ∀ m, IsProbabilityMeasure (q m)) :
    expectedSamplingUtility d κ q n =
      ∫ m, ∫ r : FeatureSphere d × (Fin n → FeatureSphere d), menuMaxUtility r.1 r.2
        ∂((posteriorMeasure m κ).prod (samplingMenuMeasure q m n)) ∂priorMeasure d := by
  have := isProbabilityMeasure_priorMeasure hd; have :=
    isProbabilityMeasure_jointPrefMsgMeasure hd hκ
  have hmsg_meas : Measurable (fun h : FeatureSphere d ↦ messageMeasure h κ) := by
    rw [show (fun h : FeatureSphere d ↦ messageMeasure h κ) = (fun p : FeatureSphere d × ℝ ↦
        TauCeti.Probability.vonMisesFisherMeasure p.1 p.2) ∘ (fun h ↦ (h, κ)) from
      funext fun h ↦ messageMeasure_def h κ]
    exact TauCeti.Probability.measurable_vonMisesFisherMeasure.comp
      (measurable_id.prodMk measurable_const)
  have hpost_meas : Measurable (fun m : FeatureSphere d ↦ posteriorMeasure m κ) := by
    rw [show (fun m : FeatureSphere d ↦ posteriorMeasure m κ) = (fun p : FeatureSphere d × ℝ ↦
        TauCeti.Probability.vonMisesFisherMeasure p.1 p.2) ∘ (fun m ↦ (m, κ)) from
      funext fun m ↦ posteriorMeasure_def m κ]
    exact TauCeti.Probability.measurable_vonMisesFisherMeasure.comp
      (measurable_id.prodMk measurable_const)
  obtain ⟨hmenu_meas, hK_meas⟩ := measurable_samplingMenu_triple hq_meas hq_prob n
  have hinter_eq : samplingInteractionMeasure d κ q n = (jointPrefMsgMeasure d κ).bind
      (fun p ↦ (samplingMenuMeasure q p.2 n).map (fun θs ↦ (p.1, p.2, θs))) := by
    rw [jointPrefMsgMeasure_def, Measure.bind_bind (measurable_map_prodMk_left
          (fun h ↦ instIsFiniteMeasureMessageMeasure h κ) hmsg_meas).aemeasurable
        hK_meas.aemeasurable, samplingInteractionMeasure_def]
    refine Measure.bind_congr_right (.of_forall fun h ↦ ?_); ext s hs; dsimp only
    have hm : AEMeasurable (fun m ↦ (samplingMenuMeasure q m n).map (fun θs ↦ (h, m, θs)))
        (messageMeasure h κ) := (hK_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hKs : Measurable (fun p : FeatureSphere d × FeatureSphere d ↦
        ((samplingMenuMeasure q p.2 n).map (fun θs ↦ (p.1, p.2, θs))) s) :=
      (Measure.measurable_coe hs).comp hK_meas
    have hg : Measurable (fun b : FeatureSphere d ↦ (h, b)) := measurable_const.prodMk measurable_id
    rw [Measure.bind_apply hs hm, Measure.bind_apply hs hK_meas.aemeasurable, lintegral_map hKs hg]
  have : IsProbabilityMeasure ((jointPrefMsgMeasure d κ).bind
      (fun p ↦ (samplingMenuMeasure q p.2 n).map (fun θs ↦ (p.1, p.2, θs)))) := by
    refine isProbabilityMeasure_bind hK_meas.aemeasurable (.of_forall fun p ↦ ?_)
    have := hq_prob p.2; have := isProbabilityMeasure_samplingMenuMeasure q p.2 n
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hf_meas : Measurable (fun ω : FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d) ↦
      menuMaxUtility ω.1 ω.2.2) :=
    measurable_menuMaxUtility_of_measurable measurable_fst (measurable_snd.comp measurable_snd)
  have hf_int : Integrable (fun ω : FeatureSphere d × FeatureSphere d × (Fin n → FeatureSphere d) ↦
      menuMaxUtility ω.1 ω.2.2) ((jointPrefMsgMeasure d κ).bind
      (fun p ↦ (samplingMenuMeasure q p.2 n).map (fun θs ↦ (p.1, p.2, θs)))) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one ω.1 ω.2.2)
  let F := fun p : FeatureSphere d × FeatureSphere d ↦
    ∫ θs, menuMaxUtility p.1 θs ∂samplingMenuMeasure q p.2 n
  have hF_aesm (ν : Measure (FeatureSphere d × FeatureSphere d)) : AEStronglyMeasurable F ν :=
    StronglyMeasurable.aestronglyMeasurable_integral_measure
      (measurable_menuMaxUtility_of_measurable (measurable_fst.comp measurable_fst)
        measurable_snd).stronglyMeasurable
      (hmenu_meas.comp measurable_snd) (.of_forall fun p ↦ by
        have := hq_prob p.2; have := isProbabilityMeasure_samplingMenuMeasure q p.2 n
        exact measure_ne_top _ _)
  have hF_int : Integrable F (jointPrefMsgMeasure d κ) :=
    Integrable.of_bound (hF_aesm _) 1 (.of_forall fun p ↦ by
      have := hq_prob p.2; have := isProbabilityMeasure_samplingMenuMeasure q p.2 n
      rw [Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans ((integral_mono_ae (Integrable.of_bound
        (measurable_menuMaxUtility_of_measurable measurable_const
          measurable_id).aestronglyMeasurable 1 (.of_forall fun θs ↦ by
          simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one p.1 θs)).abs
        (integrable_const 1) (.of_forall fun θs ↦ abs_menuMaxUtility_le_one p.1 θs)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])))
  have hmap_right : Measurable (fun m : FeatureSphere d ↦
      (posteriorMeasure m κ).map (fun h ↦ (h, m))) := by
    rw [show (fun m : FeatureSphere d ↦ (posteriorMeasure m κ).map (fun h ↦ (h, m))) =
        (Measure.map Prod.swap) ∘ (fun m ↦ (posteriorMeasure m κ).map (fun h ↦ (m, h))) from
      funext fun m ↦ by
        simp only [Function.comp_apply]; rw [Measure.map_map measurable_swap (by fun_prop)]; rfl]
    exact (Measure.measurable_map _ measurable_swap).comp
      (measurable_map_prodMk_left (fun m ↦ instIsFiniteMeasurePosteriorMeasure m κ) hpost_meas)
  rw [expectedSamplingUtility_def, hinter_eq, Measure.integral_bind hK_meas.aemeasurable hf_int,
    show (fun p : FeatureSphere d × FeatureSphere d ↦ ∫ ω, menuMaxUtility ω.1 ω.2.2
      ∂((samplingMenuMeasure q p.2 n).map (fun θs ↦ (p.1, p.2, θs)))) = F from funext fun p ↦ by
      have := hq_prob p.2; have := isProbabilityMeasure_samplingMenuMeasure q p.2 n
      exact integral_map (by fun_prop) hf_meas.aestronglyMeasurable,
    jointPrefMsgMeasure_eq_bind_posterior hd hκ]
  rw [jointPrefMsgMeasure_eq_bind_posterior hd hκ] at hF_int
  rw [Measure.integral_bind hmap_right.aemeasurable hF_int]
  refine integral_congr_ae (.of_forall fun m ↦ ?_); dsimp only
  have := isProbabilityMeasure_posteriorMeasure m hκ; have := hq_prob m
  have := isProbabilityMeasure_samplingMenuMeasure q m n
  rw [integral_map (by fun_prop) (hF_aesm _)]; dsimp only [F]
  exact (integral_prod (fun r : FeatureSphere d × (Fin n → FeatureSphere d) ↦
    menuMaxUtility r.1 r.2) (Integrable.of_bound measurable_menuMaxUtility.aestronglyMeasurable 1
    (.of_forall fun r ↦ by
      simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one r.1 r.2))).symm

private lemma integral_posterior_prod_samplingMenu {d n : ℕ} (hd : 3 ≤ d) (m : FeatureSphere d)
    {κ : ℝ} (hκ : 0 ≤ κ) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : P (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∫ r : FeatureSphere d × (Fin n → FeatureSphere d), menuMaxUtility r.1 r.2
      ∂((posteriorMeasure m κ).prod (samplingMenuMeasure (fun m' ↦ samplingKernel m' P) m n)) =
      ∫ s, scalarMenuMaxUtility n s ∂samplingScalarMeasure d κ P n := by
  have hd2 : 2 ≤ d := by omega
  have := nontrivial_orthSubspace_of_le hd2 m; have := isProbabilityMeasure_fidelityMeasure hd2 hκ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d - 1) (κ := 0) le_rfl
  let μW := fidelityMeasure d κ; let μY := TauCeti.Probability.uniformSphereMeasure (OrthSubspace m)
  let f₁ : ℝ × OrthSphere m → FeatureSphere d := fun r ↦ sphereFromDecomp m r.1 r.2
  have hf₁ : Measurable f₁ := measurable_sphereFromDecomp m
  let f₂ : (Fin n → ℝ) × (Fin n → OrthSphere m) → (Fin n → FeatureSphere d) :=
    fun p i ↦ f₁ (p.1 i, p.2 i)
  have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun i ↦ hf₁.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  let ν := (μW.prod μY).prod ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ μY))
  have hmenu_eq : samplingMenuMeasure (fun m' ↦ samplingKernel m' P) m n =
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ μY)).map f₂ := by
    rw [samplingMenuMeasure_def]; simp_rw [samplingKernel_def]
    rw [show (fun _ : Fin n ↦ (P.prod μY).map (fun p ↦ sphereFromDecomp m p.1 p.2)) =
        fun _ ↦ (P.prod μY).map f₁ from rfl, ← Measure.pi_map_pi (fun _ ↦ hf₁.aemeasurable),
      ← map_unzip_pi_prod P μY n, Measure.map_map hf₂ (by fun_prop)]; rfl
  rw [show (posteriorMeasure m κ).prod (samplingMenuMeasure (fun m' ↦ samplingKernel m' P) m n) =
      ν.map (Prod.map f₁ f₂) from by
    rw [(samplingKernel_fidelityMeasure_eq_posteriorMeasure hd2 m hκ).symm, samplingKernel_def,
      hmenu_eq, Measure.map_prod_map _ _ hf₁ hf₂],
    integral_map (hf₁.prodMap hf₂).aemeasurable measurable_menuMaxUtility.aestronglyMeasurable]
  let Ψ : OrthSphere m × (Fin n → OrthSphere m) → (Fin n → ℝ) :=
    fun q i ↦ ⟪(q.1 : OrthSubspace m), (q.2 i : OrthSubspace m)⟫
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun i ↦ continuous_inner.measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)))
  let projM : (ℝ × OrthSphere m) × ((Fin n → ℝ) × (Fin n → OrthSphere m)) →
      ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun z ↦ (z.1.1, z.2.1, Ψ (z.1.2, z.2.2))
  have hprojM : Measurable projM := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (hΨ.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  have hV_ae : ∀ᵐ vs ∂Measure.pi (fun _ : Fin n ↦ P), ∀ i, vs i ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [eventually_all]; refine fun i ↦ Measure.tendsto_eval_ae_ae.eventually ?_
    rw [ae_iff, show {v : ℝ | ¬v ∈ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ from rfl, hP]
  have hpt_ae : (fun z ↦ menuMaxUtility (Prod.map f₁ f₂ z).1 (Prod.map f₁ f₂ z).2) =ᵐ[ν]
      (fun z ↦ scalarMenuMaxUtility n (projM z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae
        ((ae_mem_Ioo_fidelityMeasure' (d := d) κ).mono fun _ hw ↦ Ioo_subset_Icc_self hw)),
      Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hV_ae)] with
      ⟨⟨w, y⟩, ⟨vs, ys⟩⟩ hw hvs
    by_cases hn : 0 < n
    · rw [Prod.map_apply, menuMaxUtility_of_pos hn, scalarMenuMaxUtility_of_pos hn]
      exact Finset.sup'_congr _ rfl fun i _ ↦
        productUtility_sphereFromDecomp_sphereFromDecomp m hw (hvs i) y (ys i)
    · cases Nat.eq_zero_of_not_pos hn; simp
  have hν_map : ν.map projM = samplingScalarMeasure d κ P n := by
    rw [show projM = ⇑MeasurableEquiv.prodAssoc ∘ Prod.map id Ψ ∘ (fun z : (ℝ × OrthSphere m) ×
          ((Fin n → ℝ) × (Fin n → OrthSphere m)) ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) from rfl,
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((measurable_id.prodMap hΨ).comp (by fun_prop)),
      ← Measure.map_map (measurable_id.prodMap hΨ) (by fun_prop),
      map_prodProdProdComm μW μY (Measure.pi fun _ ↦ P) (Measure.pi fun _ ↦ μY),
      ← Measure.map_prod_map _ _ measurable_id hΨ, Measure.map_id,
      map_inner_equatorial_prod_pi hd m, Measure.prodAssoc_prod, samplingScalarMeasure_def,
      orthTupleMeasure_def]
  rw [integral_congr_ae hpt_ae, ← integral_map hprojM.aemeasurable
    measurable_scalarMenuMaxUtility.aestronglyMeasurable, hν_map]

/-- Scalar integral representation of `expectedSamplingUtility d κ q n` for
`q m = samplingKernel m P` with `P` supported on `[-1, 1]`. -/
theorem expectedSamplingUtility_eq_integral_samplingScalarMeasure {d n : ℕ} (hd : 3 ≤ d)
    {κ : ℝ} (hκ : 0 ≤ κ) {q : FeatureSphere d → Measure (FeatureSphere d)} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : P (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hq : ∀ m, q m = samplingKernel m P) :
    expectedSamplingUtility d κ q n =
      ∫ s, scalarMenuMaxUtility n s ∂samplingScalarMeasure d κ P n := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_priorMeasure hd1
  rw [show q = fun m ↦ samplingKernel m P from funext hq,
    expectedSamplingUtility_eq_integral_prod hd1 hκ (measurable_samplingKernel hd2 hP)
      (fun m ↦ isProbabilityMeasure_samplingKernel hd2 m)]
  simp_rw [integral_posterior_prod_samplingMenu hd _ hκ hP, integral_const, probReal_univ, one_smul]

/-! ### Part 4: Deterministic-Tilt Closed Form and Maximum Attainment -/

private lemma ae_abs_orthMax_le_one {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    ∀ᵐ xs ∂orthTupleMeasure d n, |orthMax n xs| ≤ 1 :=
  (ae_mem_Ioo_orthTupleMeasure hd n).mono fun _ hxs ↦
    abs_orthMax_le_one fun i ↦ le_of_lt (abs_lt.mpr (hxs i))

private lemma abs_sqrt_one_sub_sq_le_one (w : ℝ) : |Real.sqrt (1 - w ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; nlinarith [sq_nonneg w]

private lemma pi_dirac_eq_dirac (n : ℕ) (v : ℝ) :
    Measure.pi (fun _ : Fin n ↦ Measure.dirac v) = Measure.dirac (fun _ : Fin n ↦ v) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  by_cases h : ∀ i : Fin n, v ∈ s i
  · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_mem (fun i _ ↦ h i),
      Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h i), Pi.one_apply]).symm
  · have hnot : (fun _ : Fin n ↦ v) ∉ Set.univ.pi s := fun hm ↦ h fun i ↦ hm i trivial
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hnot]
    push Not at h; obtain ⟨i₀, hi₀⟩ := h; exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
      rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀])).symm

private lemma finset_sup'_const_add_mul_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (f : ι → ℝ) :
    s.sup' hs (fun i ↦ a + b * f i) = a + b * s.sup' hs f := by
  refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ add_le_add_right
      (mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hb) a) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [heq]; exact Finset.le_sup' (fun i ↦ a + b * f i) hi₀

private lemma integral_prod_fst' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν] (f : α → ℝ)
    (hf : Integrable (fun p : α × β ↦ f p.1) (μ.prod ν)) :
    (∫ p : α × β, f p.1 ∂μ.prod ν) = ∫ a, f a ∂μ := by
  rw [integral_prod _ hf]; simp_rw [integral_const, probReal_univ, one_smul]

private lemma integral_prod_snd' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν] (f : β → ℝ)
    (hf : Integrable (fun p : α × β ↦ f p.2) (μ.prod ν)) :
    (∫ p : α × β, f p.2 ∂μ.prod ν) = ∫ b, f b ∂ν := by
  rw [integral_prod _ hf]; dsimp only; rw [integral_const, probReal_univ, one_smul]

/-- Closed-form expected utility of `tiltedKernel m v` for `3 ≤ d`, `0 ≤ κ`, `1 ≤ n`, and
`v ∈ [-1, 1]`. -/
theorem expectedSamplingUtility_tiltedKernel {d n : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ)
    (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    expectedSamplingUtility d κ (fun m ↦ tiltedKernel m v) n =
      v * (∫ w, w ∂fidelityMeasure d κ) +
        Real.sqrt (1 - v ^ 2) * (∫ w, Real.sqrt (1 - w ^ 2) ∂fidelityMeasure d κ) *
          (∫ xs, orthMax n xs ∂orthTupleMeasure d n) := by
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_orthTupleMeasure hd n
  have hdirac_supp : (Measure.dirac v) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp [hv]
  rw [expectedSamplingUtility_eq_integral_samplingScalarMeasure hd hκ hdirac_supp
      (fun m ↦ tiltedKernel_def m v), samplingScalarMeasure_def, pi_dirac_eq_dirac n v]
  let μW := fidelityMeasure d κ; let μV := Measure.dirac (fun _ : Fin n ↦ v)
  let μX := orthTupleMeasure d n
  have hW_ae := ae_mem_Ioo_fidelityMeasure' (d := d) κ; have hX_ae := ae_abs_orthMax_le_one hd n
  have h_ae : (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ scalarMenuMaxUtility n s) =ᵐ[
      μW.prod (μV.prod μX)]
      fun s ↦ s.1 * v + Real.sqrt (1 - s.1 ^ 2) * Real.sqrt (1 - v ^ 2) * orthMax n s.2.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (by simp [μV] : ∀ᵐ vs ∂μV, vs = fun _ ↦ v))] with
      ⟨w, vs, xs⟩ hvs
    dsimp only at hvs; rw [hvs, scalarMenuMaxUtility_of_pos hn, orthMax_of_pos hn]
    simp_rw [scalarItemUtility_apply]
    exact finset_sup'_const_add_mul_nonneg Finset.univ _ (w * v)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) xs
  let g₁ : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun s ↦ s.1 * v
  let g₂ : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun s ↦ (Real.sqrt (1 - s.1 ^ 2) * Real.sqrt (1 - v ^ 2)) * orthMax n s.2.2
  have hg₁ : Integrable g₁ (μW.prod (μV.prod μX)) := Integrable.of_bound (by fun_prop) |v| (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW_ae] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg v) (le_of_lt (abs_lt.mpr hs)))
  have hg₂ : Integrable g₂ (μW.prod (μV.prod μX)) := Integrable.of_bound (by fun_prop) 1 (by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hX_ae)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul ((mul_le_mul (abs_sqrt_one_sub_sq_le_one s.1)
      (abs_sqrt_one_sub_sq_le_one v) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      hs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hX_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ orthMax n p.2) (μV.prod μX) :=
    Integrable.of_bound ((measurable_orthMax n).comp measurable_snd).aestronglyMeasurable 1
      (by filter_upwards [Measure.quasiMeasurePreserving_snd.ae hX_ae] with p hp
          simpa [Real.norm_eq_abs] using hp)
  rw [integral_congr_ae h_ae, integral_add hg₁ hg₂,
    show (∫ s, g₁ s ∂μW.prod (μV.prod μX)) = v * ∫ w, w ∂μW by
      rw [show g₁ = fun s ↦ s.1 * v from rfl, integral_prod_fst' (fun w ↦ w * v) hg₁,
        integral_mul_const, mul_comm],
    show (∫ s, g₂ s ∂μW.prod (μV.prod μX)) =
        Real.sqrt (1 - v ^ 2) * (∫ w, Real.sqrt (1 - w ^ 2) ∂μW) * ∫ xs, orthMax n xs ∂μX by
      rw [show (∫ s, g₂ s ∂μW.prod (μV.prod μX)) = ∫ s, (Real.sqrt (1 - s.1 ^ 2) *
          Real.sqrt (1 - v ^ 2)) * orthMax n s.2.2 ∂μW.prod (μV.prod μX) from rfl,
        integral_prod_mul (fun w ↦ Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - v ^ 2))
          (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ orthMax n p.2),
        integral_prod_snd' (orthMax n) hX_int, integral_mul_const]; ring]

/-- Existence of a deterministic tilt parameter $v^* \in [-1, 1]$ maximizing
`expectedSamplingUtility d κ q n` over `tiltedSamplingClass d`. -/
theorem exists_isMaxOn_tiltedSamplingClass {d : ℕ} (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ v ∈ Set.Icc (-1 : ℝ) 1, IsMaxOn (fun q ↦ expectedSamplingUtility d κ q n)
      (tiltedSamplingClass d) (fun m ↦ tiltedKernel m v) := by
  by_cases hn : 0 < n
  · let g : ℝ → ℝ := fun v ↦ v * (∫ w, w ∂fidelityMeasure d κ) +
      Real.sqrt (1 - v ^ 2) * (∫ w, Real.sqrt (1 - w ^ 2) ∂fidelityMeasure d κ) *
        (∫ xs, orthMax n xs ∂orthTupleMeasure d n)
    obtain ⟨vStar, hvStar_mem, hvStar_max⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b :=
      1)).exists_isMaxOn
      ⟨(0 : ℝ), by norm_num⟩ (by fun_prop : Continuous g).continuousOn
    refine ⟨vStar, hvStar_mem, ?_⟩; rintro q ⟨v, hv, hq⟩
    change expectedSamplingUtility d κ q n ≤ _; dsimp only
    rw [funext hq, expectedSamplingUtility_tiltedKernel hd hκ hn hv,
      expectedSamplingUtility_tiltedKernel hd hκ hn hvStar_mem]
    exact hvStar_max hv
  · cases Nat.eq_zero_of_not_pos hn; exact ⟨0, ⟨by norm_num, by norm_num⟩, fun q _ ↦ by simp⟩

/-- Attainment of the supremum over `tiltedSamplingClass d` by a deterministic tilt
`v* ∈ [-1, 1]`. -/
theorem exists_expectedSamplingUtility_tiltedKernel_eq_sSup {d : ℕ} (hd : 3 ≤ d) {κ : ℝ}
    (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ v ∈ Set.Icc (-1 : ℝ) 1, expectedSamplingUtility d κ (fun m ↦ tiltedKernel m v) n =
      sSup {y | ∃ q' ∈ tiltedSamplingClass d, expectedSamplingUtility d κ q' n = y} := by
  obtain ⟨vStar, hvStar, hmax⟩ := exists_isMaxOn_tiltedSamplingClass hd hκ n
  refine ⟨vStar, hvStar, le_antisymm ?_ ?_⟩
  · exact le_csSup ⟨expectedSamplingUtility d κ (fun m ↦ tiltedKernel m vStar) n,
      by rintro _ ⟨q', hq', rfl⟩; exact hmax hq'⟩
      ⟨_, tiltedKernel_mem_tiltedSamplingClass d hvStar, rfl⟩
  · exact csSup_le ⟨_, _, tiltedKernel_mem_tiltedSamplingClass d hvStar, rfl⟩
      (by rintro _ ⟨q', hq', rfl⟩; exact hmax hq')

/-! ### Part 5: Theorem 7 (`thm:tilt_opt`) — Near-Optimality of Tilted Distributions -/

/-- Explicit positive universal constant $2 + 4 \bar{K} + K_{\mathrm{orth}}$ in Theorem 7. -/
def tiltOptGapConst : ℝ := 2 + 4 * wDevConst + orthMaxDevConst

theorem tiltOptGapConst_def : tiltOptGapConst = 2 + 4 * wDevConst + orthMaxDevConst := by rfl

/-- The universal constant `tiltOptGapConst` is strictly positive. -/
theorem tiltOptGapConst_pos : 0 < tiltOptGapConst := by
  rw [tiltOptGapConst_def]; linarith [wDevConst_pos, orthMaxDevConst_pos]

private lemma integral_abs_sqrt_sub_mean_le {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    let κ := kappaOfRho d ρ
    ∫ w, |Real.sqrt (1 - w ^ 2) - ∫ u, Real.sqrt (1 - u ^ 2) ∂fidelityMeasure d κ|
      ∂fidelityMeasure d κ ≤ 4 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
  let κ := kappaOfRho d ρ; let p := fidelityMeasure d κ
  have hκ : 0 ≤ κ := kappaOfRho_nonneg (by omega) hρ
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hd3 : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have hb0 : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1ρ
  have hW_ae := ae_mem_Ioo_fidelityMeasure' (d := d) κ
  have hρ_abs : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ.1]; exact hρ.2.le
  have hint_s : Integrable (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) p := Integrable.of_bound
    (by fun_prop) 1 (.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using abs_sqrt_one_sub_sq_le_one w)
  have hint_sr : Integrable (fun w : ℝ ↦ |Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2)|) p :=
    (hint_s.sub (integrable_const _)).abs
  have hint_wr : Integrable (fun w : ℝ ↦ (2 / Real.sqrt (1 - ρ ^ 2)) * |w - ρ|) p := by
    refine (Integrable.of_bound (by fun_prop) 2 ?_).const_mul _
    filter_upwards [hW_ae] with w hw; rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub w ρ).trans ((add_le_add (abs_lt.mpr hw).le hρ_abs).trans_eq (by norm_num))
  have h_rho : ∫ w, |Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2)| ∂p ≤
      2 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
    calc ∫ w, |Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2)| ∂p
        ≤ ∫ w, (2 / Real.sqrt (1 - ρ ^ 2)) * |w - ρ| ∂p := by
          refine integral_mono_ae hint_sr hint_wr ?_
          filter_upwards [hW_ae] with w hw
          set a := Real.sqrt (1 - w ^ 2); set b := Real.sqrt (1 - ρ ^ 2)
          have hdiff : |a - b| * (a + b) = |w + ρ| * |w - ρ| := by
            have hsq : (a - b) * (a + b) = -((w + ρ) * (w - ρ)) := by
              nlinarith [Real.sq_sqrt (by nlinarith [hw.1, hw.2] : 0 ≤ 1 - w ^ 2),
                Real.sq_sqrt h1ρ.le]
            rw [← abs_of_pos (by linarith [Real.sqrt_nonneg (1 - w ^ 2)] : 0 < a + b), ← abs_mul,
              hsq, abs_neg, abs_mul]
          have hwp : |w + ρ| ≤ 2 :=
            (abs_add_le w ρ).trans ((add_le_add (abs_lt.mpr hw).le hρ_abs).trans_eq (by norm_num))
          rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
          calc |a - b| * b ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left
                (by linarith [Real.sqrt_nonneg (1 - w ^ 2)]) (abs_nonneg _)
            _ = |w + ρ| * |w - ρ| := hdiff
            _ ≤ 2 * |w - ρ| := mul_le_mul_of_nonneg_right hwp (abs_nonneg _)
      _ = (2 / Real.sqrt (1 - ρ ^ 2)) * ∫ w, |w - ρ| ∂p := integral_const_mul _ _
      _ ≤ (2 / Real.sqrt (1 - ρ ^ 2)) * (wDevConst / Real.sqrt (((d : ℝ) - 3) * (1 - ρ ^ 2))) :=
          mul_le_mul_of_nonneg_left (fidelity_abs_sub_rho_le hd hρ) (by positivity)
      _ = 2 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
          rw [Real.sqrt_mul hd3.le]; field_simp [hb0.ne', (Real.sqrt_pos.mpr hd3).ne']
          rw [Real.sq_sqrt h1ρ.le]
  let μS : ℝ := ∫ u, Real.sqrt (1 - u ^ 2) ∂p
  have hmean_diff : |μS - Real.sqrt (1 - ρ ^ 2)| ≤
      ∫ w, |Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2)| ∂p := by
    rw [show μS - Real.sqrt (1 - ρ ^ 2) = ∫ u, (Real.sqrt (1 - u ^ 2) - Real.sqrt (1 - ρ ^ 2)) ∂p by
      rw [integral_sub hint_s (integrable_const _), integral_const, probReal_univ, one_smul]]
    exact abs_integral_le_integral_abs
  have hdouble : 2 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) +
      2 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) =
      4 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by ring
  calc ∫ w, |Real.sqrt (1 - w ^ 2) - μS| ∂p
      ≤ ∫ w, (|Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2)| + |μS - Real.sqrt (1 - ρ ^ 2)|) ∂p :=
        integral_mono (hint_s.sub (integrable_const _)).abs (hint_sr.add (integrable_const _))
          fun w ↦ by rw [abs_sub_comm μS (Real.sqrt (1 - ρ ^ 2))]; exact abs_sub_le _ _ _
    _ = (∫ w, |Real.sqrt (1 - w ^ 2) - Real.sqrt (1 - ρ ^ 2)| ∂p) + |μS - Real.sqrt (1 - ρ ^ 2)| :=
        by rw [integral_add hint_sr (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ 4 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) :=
        (add_le_add h_rho (hmean_diff.trans h_rho)).trans_eq hdouble

private lemma scalarMenuMaxUtility_integral_le_tilted_add {d n : ℕ} (hd : 4 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hn : 0 < n) {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP_supp : P (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    let κ := kappaOfRho d ρ
    ∫ s, scalarMenuMaxUtility n s ∂samplingScalarMeasure d κ P n ≤
      sSup {y | ∃ q' ∈ tiltedSamplingClass d, expectedSamplingUtility d κ q' n = y} +
        tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
  let κ := kappaOfRho d ρ; have hd3 : 3 ≤ d := by omega
  have hκ : 0 ≤ κ := kappaOfRho_nonneg hd3 hρ
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h1ρ_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hd_pos : (0 : ℝ) < (d : ℝ) - 3 := by linarith [show (4 : ℝ) ≤ d by exact_mod_cast hd]
  have := isProbabilityMeasure_fidelityMeasure (by omega : 2 ≤ d) hκ
  have := isProbabilityMeasure_orthTupleMeasure hd3 n
  have := isProbabilityMeasure_samplingScalarMeasure hd3 hκ P n
  let p := fidelityMeasure d κ; let μV := Measure.pi (fun _ : Fin n ↦ P)
  let μX := orthTupleMeasure d n; let μW := ∫ w, w ∂p
  let μS := ∫ w, Real.sqrt (1 - w ^ 2) ∂p; let μM := ∫ xs, orthMax n xs ∂μX
  let T := sSup {y | ∃ q' ∈ tiltedSamplingClass d, expectedSamplingUtility d κ q' n = y}
  have hW_ae := ae_mem_Ioo_fidelityMeasure' (d := d) κ; have hX_ae :=
    ae_mem_Ioo_orthTupleMeasure hd3 n
  have hV_ae : ∀ᵐ vs ∂μV, ∀ i, vs i ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [eventually_all]; refine fun i ↦ Measure.tendsto_eval_ae_ae.eventually ?_
    rw [ae_iff, show {v : ℝ | ¬v ∈ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ from rfl, hP_supp]
  have hint_s : Integrable (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) p := Integrable.of_bound
    (by fun_prop) 1 (.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using abs_sqrt_one_sub_sq_le_one w)
  have hμS_nonneg : 0 ≤ μS := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hμS_le_one : μS ≤ 1 := (integral_mono hint_s (integrable_const 1) fun w ↦
    (le_abs_self _).trans (abs_sqrt_one_sub_sq_le_one w)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  have hint_w : Integrable (fun w ↦ |w - μW|) p := Integrable.of_bound (by fun_prop) (1 + |μW|) (by
    filter_upwards [hW_ae] with w hw
    rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub w μW).trans (by linarith [abs_lt.mpr hw]))
  have hint_m : Integrable (fun xs ↦ |orthMax n xs - μM|) μX := Integrable.of_bound
    (continuous_abs.measurable.comp
      ((measurable_orthMax n).sub measurable_const)).aestronglyMeasurable
    (1 + |μM|) (by
      filter_upwards [ae_abs_orthMax_le_one hd3 n] with xs hxs
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add hxs le_rfl))
  have hint_lhs : Integrable (scalarMenuMaxUtility n) (p.prod (μV.prod μX)) :=
    Integrable.of_bound measurable_scalarMenuMaxUtility.aestronglyMeasurable 1 (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW_ae,
        Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae hV_ae), Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae hX_ae)] with ⟨w, vs, xs⟩ hw hvs hxs
      rw [Real.norm_eq_abs]; exact abs_scalarMenuMaxUtility_le_one (le_of_lt (abs_lt.mpr hw))
        (fun i ↦ abs_le.mpr (hvs i)) (fun i ↦ le_of_lt (abs_lt.mpr (hxs i))))
  have heW : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ |s.1 - μW|)
      (p.prod (μV.prod μX)) := hint_w.comp_fst (μV.prod μX)
  have hint_s' : Integrable (fun w ↦ |Real.sqrt (1 - w ^ 2) - μS|) p :=
    (hint_s.sub (integrable_const μS)).abs
  have heS : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ |Real.sqrt (1 - s.1 ^ 2) - μS|)
      (p.prod (μV.prod μX)) := hint_s'.comp_fst (μV.prod μX)
  have heM : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ |orthMax n s.2.2 - μM|)
      (p.prod (μV.prod μX)) := (hint_m.comp_snd μV).comp_snd p
  have hsum1 : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦ T + |s.1 - μW|)
      (p.prod (μV.prod μX)) := (integrable_const T).add heW
  have hsum2 : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦
      T + |s.1 - μW| + |Real.sqrt (1 - s.1 ^ 2) - μS|) (p.prod (μV.prod μX)) := hsum1.add heS
  have hsum3 : Integrable (fun s : ℝ × (Fin n → ℝ) × (Fin n → ℝ) ↦
      T + |s.1 - μW| + |Real.sqrt (1 - s.1 ^ 2) - μS| + |orthMax n s.2.2 - μM|)
      (p.prod (μV.prod μX)) := hsum2.add heM
  have hpt_ae : ∀ᵐ s ∂p.prod (μV.prod μX), scalarMenuMaxUtility n s ≤
      T + |s.1 - μW| + |Real.sqrt (1 - s.1 ^ 2) - μS| + |orthMax n s.2.2 - μM| := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW_ae,
      Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae hV_ae), Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hX_ae)] with ⟨w, vs, xs⟩ hw hvs hxs
    rw [scalarMenuMaxUtility_of_pos hn]; refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [scalarItemUtility_apply]
    have hsq_vi : 0 ≤ Real.sqrt (1 - vs i ^ 2) := Real.sqrt_nonneg _
    have hsq_vi_le : Real.sqrt (1 - vs i ^ 2) ≤ 1 :=
      (le_abs_self _).trans (abs_sqrt_one_sub_sq_le_one (vs i))
    have ht1 : (w - μW) * vs i ≤ |w - μW| := by
      calc (w - μW) * vs i ≤ |(w - μW) * vs i| := le_abs_self _
        _ = |w - μW| * |vs i| := abs_mul _ _
        _ ≤ |w - μW| := mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hvs i))
    have hprod_le : |Real.sqrt (1 - vs i ^ 2) * xs i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hsq_vi]
      exact (mul_le_mul hsq_vi_le (le_of_lt (abs_lt.mpr (hxs i))) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    have ht2 : (Real.sqrt (1 - w ^ 2) - μS) * (Real.sqrt (1 - vs i ^ 2) * xs i) ≤
        |Real.sqrt (1 - w ^ 2) - μS| := by
      calc (Real.sqrt (1 - w ^ 2) - μS) * (Real.sqrt (1 - vs i ^ 2) * xs i)
          ≤ |(Real.sqrt (1 - w ^ 2) - μS) * (Real.sqrt (1 - vs i ^ 2) * xs i)| := le_abs_self _
        _ = |Real.sqrt (1 - w ^ 2) - μS| * |Real.sqrt (1 - vs i ^ 2) * xs i| := abs_mul _ _
        _ ≤ |Real.sqrt (1 - w ^ 2) - μS| := mul_le_of_le_one_right (abs_nonneg _) hprod_le
    have ht3 : μS * Real.sqrt (1 - vs i ^ 2) * xs i ≤
      μS * Real.sqrt (1 - vs i ^ 2) * orthMax n xs :=
      mul_le_mul_of_nonneg_left (by
        rw [orthMax_of_pos hn]; exact Finset.le_sup' xs (Finset.mem_univ i))
        (mul_nonneg hμS_nonneg hsq_vi)
    have hcoeff_le : |μS * Real.sqrt (1 - vs i ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hμS_nonneg hsq_vi)]
      exact (mul_le_mul hμS_le_one hsq_vi_le hsq_vi zero_le_one).trans_eq (one_mul 1)
    have ht4 : μS * Real.sqrt (1 - vs i ^ 2) * (orthMax n xs - μM) ≤ |orthMax n xs - μM| := by
      calc μS * Real.sqrt (1 - vs i ^ 2) * (orthMax n xs - μM)
          ≤ |μS * Real.sqrt (1 - vs i ^ 2) * (orthMax n xs - μM)| := le_abs_self _
        _ = |μS * Real.sqrt (1 - vs i ^ 2)| * |orthMax n xs - μM| := abs_mul _ _
        _ ≤ |orthMax n xs - μM| := mul_le_of_le_one_left (abs_nonneg _) hcoeff_le
    have ht5 : μW * vs i + μS * Real.sqrt (1 - vs i ^ 2) * μM ≤ T := by
      obtain ⟨vMax, _, hmax⟩ := exists_isMaxOn_tiltedSamplingClass hd3 hκ n
      have hle : expectedSamplingUtility d κ (fun m ↦ tiltedKernel m (vs i)) n ≤ T :=
        le_csSup ⟨expectedSamplingUtility d κ (fun m ↦ tiltedKernel m vMax) n, by
          rintro _ ⟨q', hq', rfl⟩; exact hmax hq'⟩
          ⟨_, tiltedKernel_mem_tiltedSamplingClass d (hvs i), rfl⟩
      calc μW * vs i + μS * Real.sqrt (1 - vs i ^ 2) * μM
          = vs i * μW + Real.sqrt (1 - vs i ^ 2) * μS * μM := by ring
        _ = expectedSamplingUtility d κ (fun m ↦ tiltedKernel m (vs i)) n :=
          (expectedSamplingUtility_tiltedKernel hd3 hκ hn (hvs i)).symm
        _ ≤ T := hle
    calc w * vs i + Real.sqrt (1 - w ^ 2) * Real.sqrt (1 - vs i ^ 2) * xs i
        = (μW * vs i + μS * Real.sqrt (1 - vs i ^ 2) * μM) + (w - μW) * vs i +
            (Real.sqrt (1 - w ^ 2) - μS) * (Real.sqrt (1 - vs i ^ 2) * xs i) +
            (μS * Real.sqrt (1 - vs i ^ 2) * xs i - μS * Real.sqrt (1 - vs i ^ 2) * orthMax n xs) +
            μS * Real.sqrt (1 - vs i ^ 2) * (orthMax n xs - μM) := by ring
      _ ≤ T + |w - μW| + |Real.sqrt (1 - w ^ 2) - μS| + 0 + |orthMax n xs - μM| :=
          add_le_add (add_le_add (add_le_add (add_le_add ht5 ht1) ht2) (sub_nonpos.mpr ht3)) ht4
      _ = T + |w - μW| + |Real.sqrt (1 - w ^ 2) - μS| + |orthMax n xs - μM| := by ring
  have hmono := integral_mono_ae hint_lhs hsum3 hpt_ae
  rw [← samplingScalarMeasure_def] at hmono
  rw [samplingScalarMeasure_def, integral_add hsum2 heM, integral_add hsum1 heS,
    integral_add (integrable_const T) heW, integral_const, probReal_univ, one_smul,
    integral_prod_fst' (fun w ↦ |w - μW|) heW,
    integral_prod_fst' (fun w ↦ |Real.sqrt (1 - w ^ 2) - μS|) heS,
    (integral_prod_snd' (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ |orthMax n q.2 - μM|) heM).trans
      (integral_prod_snd' (fun xs ↦ |orthMax n xs - μM|) (hint_m.comp_snd μV)),
    ← samplingScalarMeasure_def] at hmono
  have hbd1 : (∫ w, |w - μW| ∂p) ≤ 2 / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) :=
    (fidelity_abs_sub_mean_le hd hκ).trans (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (Real.sqrt_pos.mpr hd_pos) h1ρ) (mul_le_of_le_one_right (Real.sqrt_nonneg _) h1ρ_le))
  have hbd2 : (∫ w, |Real.sqrt (1 - w ^ 2) - μS| ∂p) ≤
      4 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) :=
    integral_abs_sqrt_sub_mean_le hd hρ
  have hbd3 : (∫ xs, |orthMax n xs - μM| ∂μX) ≤
      orthMaxDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) :=
    (orthMax_abs_sub_mean_le hd n).trans (div_le_div_of_nonneg_left orthMaxDevConst_pos.le
      (mul_pos (Real.sqrt_pos.mpr hd_pos) h1ρ) (mul_le_of_le_one_right (Real.sqrt_nonneg _) h1ρ_le))
  calc ∫ s, scalarMenuMaxUtility n s ∂samplingScalarMeasure d κ P n
      ≤ T + (∫ w, |w - μW| ∂p) + (∫ w, |Real.sqrt (1 - w ^ 2) - μS| ∂p) +
          (∫ xs, |orthMax n xs - μM| ∂μX) := hmono
    _ ≤ T + 2 / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) +
          4 * wDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) +
          orthMaxDevConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) :=
        add_le_add (add_le_add (add_le_add le_rfl hbd1) hbd2) hbd3
    _ = T + tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
        rw [tiltOptGapConst_def, add_div, add_div]; ring

/-- Theorem 7 (`thm:tilt_opt`, pointwise bound): for `4 ≤ d`, `ρ ∈ [0, 1)`, `n : ℕ`, and
`q ∈ samplingClass d`, `expectedSamplingUtility` exceeds the optimal tilted utility by at most
`tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2))`. -/
theorem expectedSamplingUtility_le_tilted_add {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (n : ℕ)
    {q : FeatureSphere d → Measure (FeatureSphere d)} (hq : q ∈ samplingClass d) :
    expectedSamplingUtility d (kappaOfRho d ρ) q n ≤
      sSup {y | ∃ q' ∈ tiltedSamplingClass d,
        expectedSamplingUtility d (kappaOfRho d ρ) q' n = y} +
        tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
  let κ := kappaOfRho d ρ; have hd3 : 3 ≤ d := by omega
  have hκ : 0 ≤ κ := kappaOfRho_nonneg hd3 hρ
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  by_cases hn : 0 < n
  · obtain ⟨P, hP_prob, hP_supp, hq_eq⟩ := hq; have := hP_prob
    rw [expectedSamplingUtility_eq_integral_samplingScalarMeasure hd3 hκ hP_supp hq_eq]
    exact scalarMenuMaxUtility_integral_le_tilted_add hd hρ hn hP_supp
  · cases Nat.eq_zero_of_not_pos hn; rw [expectedSamplingUtility_zero]
    obtain ⟨_, hvStar⟩ := exists_expectedSamplingUtility_tiltedKernel_eq_sSup hd3 hκ 0
    rw [← hvStar.2, expectedSamplingUtility_zero, zero_add]
    exact div_nonneg tiltOptGapConst_pos.le (mul_nonneg (Real.sqrt_nonneg _) h1ρ)

/-- Theorem 7 (`thm:tilt_opt`, supremum form): for `4 ≤ d`, `ρ ∈ [0, 1)`, and `n : ℕ`, the
supremum of `expectedSamplingUtility` over `samplingClass d` exceeds that over
`tiltedSamplingClass d` by at most `tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2))`. -/
theorem sSup_expectedSamplingUtility_le_tilted {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    sSup {y | ∃ q ∈ samplingClass d, expectedSamplingUtility d (kappaOfRho d ρ) q n = y} ≤
      sSup {y | ∃ q' ∈ tiltedSamplingClass d,
        expectedSamplingUtility d (kappaOfRho d ρ) q' n = y} +
        tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
  refine csSup_le ?_ ?_
  · refine ⟨_, fun m ↦ tiltedKernel m 0, tiltedSamplingClass_subset_samplingClass d
      (tiltedKernel_mem_tiltedSamplingClass d ⟨by norm_num, by norm_num⟩), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩; exact expectedSamplingUtility_le_tilted_add hd hρ n hq

private lemma measurable_samplingKernel_of_measurable {d : ℕ} (hd : 2 ≤ d)
    {P : FeatureSphere d → Measure ℝ} (hP_meas : Measurable P)
    (hP_prob : ∀ m, IsProbabilityMeasure (P m))
    (hP_supp : ∀ m, P m (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    Measurable (fun m : FeatureSphere d ↦ samplingKernel m (P m)) := by
  have := isProbabilityMeasure_priorMeasure (by omega : 1 ≤ d)
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let f : (FeatureSphere d × ℝ) × FeatureSphere d → ℝ≥0∞ :=
    fun q ↦ s.indicator 1 (reconstructFromPrior q.1.1 q.1.2 q.2)
  have hf : Measurable f := (measurable_const.indicator hs).comp
    (measurable_reconstructFromPrior.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  let g : FeatureSphere d × ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ x, f (p, x) ∂priorMeasure d
  have hg : Measurable g := hf.lintegral_prod_right'
  have heq : (fun m : FeatureSphere d ↦ samplingKernel m (P m) s) =
      fun m ↦ ∫⁻ p, g p ∂((P m).map (fun v ↦ (m, v))) := by
    ext1 m; have := hP_prob m
    have hre : Measurable (fun q : ℝ × FeatureSphere d ↦ reconstructFromPrior m q.1 q.2) :=
      measurable_reconstructFromPrior.comp (measurable_const.prodMk measurable_id)
    rw [samplingKernel_eq_map_reconstruct hd m (hP_supp m), Measure.map_apply hre hs,
      ← lintegral_indicator_one (hs.preimage hre),
      show (fun q : ℝ × FeatureSphere d ↦
          ((fun r : ℝ × FeatureSphere d ↦ reconstructFromPrior m r.1 r.2) ⁻¹' s).indicator 1 q) =
        fun q ↦ f ((m, q.1), q.2) from rfl,
      lintegral_prod (fun q : ℝ × FeatureSphere d ↦ f ((m, q.1), q.2)) (hf.comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable]
    exact (lintegral_map hg (measurable_const.prodMk measurable_id)).symm
  rw [heq]
  exact (Measure.measurable_lintegral hg).comp
    (measurable_map_prodMk_left (fun m ↦ have := hP_prob m; inferInstance) hP_meas)

/-- Theorem 7 (`thm:tilt_opt`, message-dependent measurable radial laws): for `4 ≤ d`,
`ρ ∈ [0, 1)`, `n : ℕ`, and any measurable family `m ↦ P m` of probability laws on `[-1, 1]`, the
kernel `q m = samplingKernel m (P m)` has expected utility at most the optimal tilted utility plus
`tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2))`. -/
theorem expectedSamplingUtility_le_tilted_add_of_measurable {d : ℕ} (hd : 4 ≤ d) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) {P : FeatureSphere d → Measure ℝ}
    (hP_meas : Measurable P) (hP_prob : ∀ m, IsProbabilityMeasure (P m))
    (hP_supp : ∀ m, P m (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    {q : FeatureSphere d → Measure (FeatureSphere d)} (hq : ∀ m, q m = samplingKernel m (P m)) :
    expectedSamplingUtility d (kappaOfRho d ρ) q n ≤
      sSup {y | ∃ q' ∈ tiltedSamplingClass d,
        expectedSamplingUtility d (kappaOfRho d ρ) q' n = y} +
        tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
  let κ := kappaOfRho d ρ
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd3 : 3 ≤ d := by omega
  have hκ : 0 ≤ κ := kappaOfRho_nonneg hd3 hρ
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  by_cases hn : 0 < n
  · have := isProbabilityMeasure_priorMeasure hd1
    have hq_meas : Measurable q :=
      (funext hq) ▸ measurable_samplingKernel_of_measurable hd2 hP_meas hP_prob hP_supp
    have hq_prob : ∀ m, IsProbabilityMeasure (q m) := fun m ↦ by
      rw [hq m]; have := hP_prob m; exact isProbabilityMeasure_samplingKernel hd2 m
    have hpost_meas : Measurable (fun m : FeatureSphere d ↦ posteriorMeasure m κ) := by
      rw [show (fun m : FeatureSphere d ↦ posteriorMeasure m κ) = (fun p : FeatureSphere d × ℝ ↦
          TauCeti.Probability.vonMisesFisherMeasure p.1 p.2) ∘ (fun m ↦ (m, κ)) from
        funext fun m ↦ posteriorMeasure_def m κ]
      exact TauCeti.Probability.measurable_vonMisesFisherMeasure.comp
        (measurable_id.prodMk measurable_const)
    have hmenu_meas : Measurable (fun m : FeatureSphere d ↦ samplingMenuMeasure q m n) :=
      (measurable_samplingMenu_triple hq_meas hq_prob n).1
    have hfin_prod : ∀ m : FeatureSphere d,
        IsFiniteMeasure ((posteriorMeasure m κ).prod (samplingMenuMeasure q m n)) := fun m ↦ by
      have := isProbabilityMeasure_posteriorMeasure m hκ; have := hq_prob m
      have := isProbabilityMeasure_samplingMenuMeasure q m n; infer_instance
    have hprod_meas : Measurable (fun m : FeatureSphere d ↦
        (posteriorMeasure m κ).prod (samplingMenuMeasure q m n)) := by
      refine Measurable.measure_of_isPiSystem (S := Set.image2 (· ×ˢ ·) {s | MeasurableSet s}
          {t | MeasurableSet t}) generateFrom_prod.symm isPiSystem_prod ?_ ?_
      · rintro _ ⟨s, hs, t, ht, rfl⟩
        rw [show (fun m : FeatureSphere d ↦
            ((posteriorMeasure m κ).prod (samplingMenuMeasure q m n)) (s ×ˢ t)) =
            fun m ↦ posteriorMeasure m κ s * samplingMenuMeasure q m n t from funext fun m ↦ by
          have := hq_prob m; have := isProbabilityMeasure_samplingMenuMeasure q m n
          exact Measure.prod_prod s t]
        exact ((Measure.measurable_coe hs).comp hpost_meas).mul
          ((Measure.measurable_coe ht).comp hmenu_meas)
      · rw [show (fun m : FeatureSphere d ↦
            ((posteriorMeasure m κ).prod (samplingMenuMeasure q m n)) Set.univ) =
            fun m ↦ posteriorMeasure m κ Set.univ * samplingMenuMeasure q m n Set.univ from
            funext fun m ↦ by
          have := hq_prob m; have := isProbabilityMeasure_samplingMenuMeasure q m n
          rw [← Set.univ_prod_univ, Measure.prod_prod]]
        exact ((Measure.measurable_coe MeasurableSet.univ).comp hpost_meas).mul
          ((Measure.measurable_coe MeasurableSet.univ).comp hmenu_meas)
    let G : FeatureSphere d → ℝ := fun m ↦
      ∫ r : FeatureSphere d × (Fin n → FeatureSphere d), menuMaxUtility r.1 r.2
        ∂((posteriorMeasure m κ).prod (samplingMenuMeasure q m n))
    have hG_aesm : AEStronglyMeasurable G (priorMeasure d) :=
      StronglyMeasurable.aestronglyMeasurable_integral_measure
        (measurable_menuMaxUtility.comp measurable_snd).stronglyMeasurable hprod_meas
        (.of_forall fun m ↦ measure_ne_top _ _)
    have hG_int : Integrable G (priorMeasure d) :=
      Integrable.of_bound hG_aesm 1 (.of_forall fun m ↦ by
        have := isProbabilityMeasure_posteriorMeasure m hκ; have := hq_prob m
        have := isProbabilityMeasure_samplingMenuMeasure q m n
        rw [Real.norm_eq_abs]
        exact abs_integral_le_integral_abs.trans ((integral_mono_ae (Integrable.of_bound
          measurable_menuMaxUtility.aestronglyMeasurable 1 (.of_forall fun r ↦ by
            simpa [Real.norm_eq_abs] using abs_menuMaxUtility_le_one r.1 r.2)).abs
          (integrable_const 1) (.of_forall fun r ↦ abs_menuMaxUtility_le_one r.1 r.2)).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])))
    let T := sSup {y | ∃ q' ∈ tiltedSamplingClass d,
      expectedSamplingUtility d (kappaOfRho d ρ) q' n = y}
    have hG_le : ∀ m, G m ≤ T + tiltOptGapConst / (Real.sqrt ((d : ℝ) - 3) * (1 - ρ ^ 2)) := by
      intro m; have := hP_prob m
      have hmenu_eq : samplingMenuMeasure q m n =
          samplingMenuMeasure (fun m' ↦ samplingKernel m' (P m)) m n := by
        simp_rw [samplingMenuMeasure_def, hq m]
      dsimp only [G]; rw [hmenu_eq, integral_posterior_prod_samplingMenu hd3 m hκ (hP_supp m)]
      exact scalarMenuMaxUtility_integral_le_tilted_add hd hρ hn (hP_supp m)
    rw [expectedSamplingUtility_eq_integral_prod hd1 hκ hq_meas hq_prob]
    exact (integral_mono_ae hG_int (integrable_const _) (.of_forall hG_le)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  · cases Nat.eq_zero_of_not_pos hn; rw [expectedSamplingUtility_zero]
    obtain ⟨_, hvStar⟩ := exists_expectedSamplingUtility_tiltedKernel_eq_sSup hd3 hκ 0
    rw [← hvStar.2, expectedSamplingUtility_zero, zero_add]
    exact div_nonneg tiltOptGapConst_pos.le (mul_nonneg (Real.sqrt_nonneg _) h1ρ)

end Papers.arxiv_2605_23944

end
end
