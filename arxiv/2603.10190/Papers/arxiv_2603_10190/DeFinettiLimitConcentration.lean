module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Michele Caprio,
   "Hoeffding-Type Concentration Bounds for Exchangeable Random Variables", arXiv:2603.10190
   (v3), https://arxiv.org/abs/2603.10190. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2603_10190.ExchangeableHoeffding

import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.DeFinetti.CanonicalMixture
import TauCeti.Probability.DeFinetti.Correspondence

/-!
# de Finetti Limit and Set-Valued Concentration for Exchangeable Variables

Formalization in Lean 4 with standard Lean axioms of the interval-hull characterization,
component-mean-set concentration, almost sure de Finetti limit, and limit-centered Hoeffding bounds
from Section 3 of Nina Maria Gottschling and Michele Caprio, *Hoeffding-Type Concentration Bounds
for Exchangeable Random Variables* (`arXiv:2603.10190v3`, `arxiv_draft-2.tex`).

## Main declarations

* Interval hull: `Papers.arxiv_2603_10190.deFinettiComponentMeanSet_subset_Icc`,
  `Icc_subset_of_deFinettiComponentMeanSet_subset`,
  `convexHull_deFinettiComponentMeanSet_eq_Icc`.
* Set-valued concentration: `Papers.arxiv_2603_10190.exchangeable_hoeffding_componentMeanSet`.
* de Finetti limit: `Papers.arxiv_2603_10190.deFinettiPathLimsup`, `coe_deFinettiPathLimsup`,
  `measurable_deFinettiPathLimsup`, `deFinettiLimit`, `deFinettiLimit_def`,
  `deFinettiLimit_apply`, `measurable_deFinettiLimit`, `ae_tendsto_sampleMeanUnit_infinitePi`,
  `ae_tendsto_sampleMeanUnit_deFinettiLimit`, `map_coe_deFinettiLimit_eq`,
  `map_deFinettiLimit_eq`, `support_map_coe_deFinettiLimit_eq`,
  `support_map_deFinettiLimit_eq`, `exists_deFinettiLimit`.
* Limit-centered concentration:
  `Papers.arxiv_2603_10190.exchangeable_hoeffding_deFinettiLimit_upper`,
  `exchangeable_hoeffding_deFinettiLimit_lower`, `exchangeable_hoeffding_deFinettiLimit_abs`,
  `ae_mem_deFinettiComponentMeanSet_deFinettiLimit`, `ae_infDist_le_dist_deFinettiLimit`,
  `ae_deFinettiLimit_mem_Icc`.

## Source correspondence

* Remark 3.2 (`arxiv_draft-2.tex` v3, L686–690): `deFinettiComponentMeanSet_subset_Icc`,
  `Icc_subset_of_deFinettiComponentMeanSet_subset`, `convexHull_deFinettiComponentMeanSet_eq_Icc`.
* Corollary 3.4 (`\label{cor:mean-set}`, L726–793): `exchangeable_hoeffding_componentMeanSet`.
* Proposition 3.5 (`\label{prop:definetti-limit}`, L798–883): `deFinettiPathLimsup`,
  `deFinettiLimit`, `ae_tendsto_sampleMeanUnit_deFinettiLimit`, `map_coe_deFinettiLimit_eq`,
  `map_deFinettiLimit_eq`, `support_map_coe_deFinettiLimit_eq`, `support_map_deFinettiLimit_eq`,
  `exists_deFinettiLimit`.
* Corollary 3.6 (`\label{cor:definetti-limit-concentration}`, L890–1031):
  `exchangeable_hoeffding_deFinettiLimit_{upper,lower,abs}`,
  `ae_mem_deFinettiComponentMeanSet_deFinettiLimit`, `ae_infDist_le_dist_deFinettiLimit`,
  `ae_deFinettiLimit_mem_Icc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_10190

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Interval hull of the component mean set -/

section ComponentMeanSetHull

/-- The component mean set `deFinettiComponentMeanSet ρ` is contained in the closed interval
`Set.Icc (deFinettiSupportInfMean ρ) (deFinettiSupportSupMean ρ)`. -/
theorem deFinettiComponentMeanSet_subset_Icc
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    deFinettiComponentMeanSet ρ ⊆
      Set.Icc (deFinettiSupportInfMean ρ) (deFinettiSupportSupMean ρ) := by
  rw [deFinettiComponentMeanSet_def]
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨deFinettiSupportInfMean_le_unitMean hq, unitMean_le_deFinettiSupportSupMean hq⟩

/-- Every closed interval containing `deFinettiComponentMeanSet ρ` also contains
`Set.Icc (deFinettiSupportInfMean ρ) (deFinettiSupportSupMean ρ)`. -/
theorem Icc_subset_of_deFinettiComponentMeanSet_subset
    {ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)} {a b : ℝ}
    (hsub : deFinettiComponentMeanSet ρ ⊆ Set.Icc a b) :
    Set.Icc (deFinettiSupportInfMean ρ) (deFinettiSupportSupMean ρ) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc
    (hsub (deFinettiSupportInfMean_mem_deFinettiComponentMeanSet ρ)).1
    (hsub (deFinettiSupportSupMean_mem_deFinettiComponentMeanSet ρ)).2

/-- The real convex hull of `deFinettiComponentMeanSet ρ` equals the closed interval
`Set.Icc (deFinettiSupportInfMean ρ) (deFinettiSupportSupMean ρ)`. -/
theorem convexHull_deFinettiComponentMeanSet_eq_Icc
    (ρ : ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
    convexHull ℝ (deFinettiComponentMeanSet ρ) =
      Set.Icc (deFinettiSupportInfMean ρ) (deFinettiSupportSupMean ρ) :=
  Set.Subset.antisymm
    (convexHull_min (deFinettiComponentMeanSet_subset_Icc ρ) (convex_Icc _ _))
    ((convex_convexHull ℝ (deFinettiComponentMeanSet ρ)).ordConnected.out
      (subset_convexHull ℝ _ (deFinettiSupportInfMean_mem_deFinettiComponentMeanSet ρ))
      (subset_convexHull ℝ _ (deFinettiSupportSupMean_mem_deFinettiComponentMeanSet ρ)))

end ComponentMeanSetHull

/-! ### 2. Concentration around the component mean set -/

section ComponentMeanSetConcentration

private theorem pathLaw_eq_deFinettiBarycenter_deFinettiMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    TauCeti.Probability.pathLaw P X =
      Measure.deFinettiBarycenter
        ((TauCeti.Probability.deFinettiMeasure P X :
          ProbabilityMeasure (ProbabilityMeasure unitInterval)) :
          Measure (ProbabilityMeasure unitInterval)) := by
  rw [Measure.deFinettiBarycenter_def]
  exact TauCeti.Probability.pathLaw_eq_bind_infinitePi_deFinettiMeasure_of_exchangeable
    hX_exch hX_meas

private theorem pi_hoeffding_unitInterval (q : ProbabilityMeasure unitInterval)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin M ↦ (q : Measure unitInterval)).real
        {v : Fin M → unitInterval | (∑ m : Fin M, (v m : ℝ)) / (M : ℝ) - unitMean q ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) ∧
    (Measure.pi fun _ : Fin M ↦ (q : Measure unitInterval)).real
        {v : Fin M → unitInterval | unitMean q - (∑ m : Fin M, (v m : ℝ)) / (M : ℝ) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let Q : Measure (Fin M → unitInterval) := Measure.pi fun _ : Fin M ↦ (q : Measure unitInterval)
  let Y : Fin M → (Fin M → unitInterval) → ℝ := fun m v ↦ (v m : ℝ)
  have hmap : ∀ m : Fin M, Q.map (fun v : Fin M → unitInterval ↦ v m) =
      (q : Measure unitInterval) := fun m ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ (q : Measure unitInterval)) m).map_eq
  have hident : ∀ m : Fin M, ProbabilityTheory.IdentDistrib (Y m) (Y ⟨0, hM⟩) Q Q := fun m ↦ by
    refine ⟨(measurable_subtype_coe.comp (measurable_pi_apply m)).aemeasurable,
      (measurable_subtype_coe.comp (measurable_pi_apply (⟨0, hM⟩ : Fin M))).aemeasurable, ?_⟩
    change Q.map (Subtype.val ∘ fun v : Fin M → unitInterval ↦ v m) =
      Q.map (Subtype.val ∘ fun v : Fin M → unitInterval ↦ v ⟨0, hM⟩)
    rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply m),
      ← Measure.map_map measurable_subtype_coe (measurable_pi_apply (⟨0, hM⟩ : Fin M)),
      hmap m, hmap ⟨0, hM⟩]
  have hmean : ∫ v', Y ⟨0, hM⟩ v' ∂Q = unitMean q := by
    have him := integral_map (μ := Q) (measurable_pi_apply (⟨0, hM⟩ : Fin M)).aemeasurable
      (f := (Subtype.val : unitInterval → ℝ)) measurable_subtype_coe.aestronglyMeasurable
    exact (hmap ⟨0, hM⟩ ▸ him).symm.trans (unitMean_def q).symm
  have hhoeff := hoeffding_iid hM
    (ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_subtype_coe.aemeasurable))
    hident (fun m ↦ Filter.Eventually.of_forall fun v ↦ (v m).2) ht
  rwa [hmean] at hhoeff

/-- **Concentration around the component mean set.**
For `M > 0`, an exchangeable `unitInterval`-valued sequence `X`, mixing law `ρ`, and `t ≥ 0`:
`P.real {ω | Metric.infDist (sampleMeanUnit X M ω) (deFinettiComponentMeanSet ρ) ≥ t}`
`≤ 2 * Real.exp (-2 * M * t ^ 2)`. -/
theorem exchangeable_hoeffding_componentMeanSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | Metric.infDist (sampleMeanUnit X M ω)
        (deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P X)) ≥ t} ≤
      2 * Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  let avg : (Fin M → unitInterval) → ℝ := fun v ↦ (∑ m : Fin M, (v m : ℝ)) / (M : ℝ)
  let C_t : Set (Fin M → unitInterval) :=
    {v | Metric.infDist (avg v) (deFinettiComponentMeanSet ρ) ≥ t}
  have hC_meas : MeasurableSet C_t :=
    ((Metric.continuous_infDist_pt _).measurable.comp ((Finset.measurable_sum _ fun m _ ↦
      measurable_subtype_coe.comp (measurable_pi_apply m)).div_const (M : ℝ))) measurableSet_Ici
  let pref : Ω → (Fin M → unitInterval) := fun ω m ↦ X m.val ω
  have hpre :
      {ω | Metric.infDist (sampleMeanUnit X M ω) (deFinettiComponentMeanSet ρ) ≥ t} =
        pref ⁻¹' C_t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, C_t, avg, sampleMeanUnit_apply, pref,
      Fin.sum_univ_eq_sum_range (fun m ↦ (X m ω : ℝ)) M]
  have hmap_pref : P.map pref = TauCeti.Probability.prefixLaw P X M := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  have hpref_eq := prefixLaw_eq_bind_pi_of_deFinettiBarycenter hX_meas
    (pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch) M
  have hae_bound :
      ∀ᵐ (q : ProbabilityMeasure unitInterval)
        ∂(ρ : Measure (ProbabilityMeasure unitInterval)),
        (ProbabilityMeasure.pi fun _ : Fin M ↦ q).toMeasure C_t ≤
          ENNReal.ofReal (2 * Real.exp (-2 * (M : ℝ) * t ^ 2)) := by
    filter_upwards [Measure.support_mem_ae (μ := (ρ : Measure (ProbabilityMeasure unitInterval)))]
      with q hq
    rw [ProbabilityMeasure.toMeasure_pi]
    let Q : Measure (Fin M → unitInterval) := Measure.pi fun _ : Fin M ↦ (q : Measure unitInterval)
    have hsub : C_t ⊆ {v : Fin M → unitInterval | avg v - unitMean q ≥ t} ∪
        {v : Fin M → unitInterval | unitMean q - avg v ≥ t} := fun v hv ↦ by
      have hdist : t ≤ |avg v - unitMean q| := hv.trans
        ((Metric.infDist_le_dist_of_mem (unitMean_mem_deFinettiComponentMeanSet hq)).trans_eq
          (Real.dist_eq _ _))
      simp only [Set.mem_union, Set.mem_ofPred_eq, ge_iff_le]
      exact (le_abs.mp hdist).imp id fun h ↦ by linarith
    have hhoeff := pi_hoeffding_unitInterval q hM ht
    have hreal : Q.real C_t ≤ 2 * Real.exp (-2 * (M : ℝ) * t ^ 2) :=
      (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
        (add_le_add hhoeff.1 hhoeff.2).trans_eq (by ring)
    exact (MeasureTheory.ofReal_measureReal (s := C_t) (μ := Q)).symm ▸
      ENNReal.ofReal_le_ofReal hreal
  have hκ : Measurable fun q : ProbabilityMeasure unitInterval ↦
      (ProbabilityMeasure.pi fun _ : Fin M ↦ q).toMeasure :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
  have hle_enn : P (pref ⁻¹' C_t) ≤ ENNReal.ofReal (2 * Real.exp (-2 * (M : ℝ) * t ^ 2)) := by
    rw [← Measure.map_apply (Measurable.of_eval fun m ↦ hX_meas m.val) hC_meas, hmap_pref,
      hpref_eq, Measure.bind_apply hC_meas hκ.aemeasurable]
    exact (lintegral_mono_ae hae_bound).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [hpre, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

end ComponentMeanSetConcentration

/-! ### 3. The de Finetti limit -/

section DeFinettiLimit

private theorem sampleMeanUnit_path_mem_Icc (N : ℕ) (x : ℕ → unitInterval) :
    0 ≤ sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x ∧
      sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x ≤ 1 := by
  refine ⟨sampleMeanUnit_nonneg _ N x, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sampleMeanUnit_apply]
  · exact sampleMeanUnit_le_one _ hN x

/-- Path-space limsup map taking `x : ℕ → unitInterval` to the `unitInterval`-valued limit
superior of `sampleMeanUnit (fun n y ↦ y n) N x` as `N → ∞`. -/
def deFinettiPathLimsup (x : ℕ → unitInterval) : unitInterval :=
  ⟨(Filter.limsup
      (fun N : ℕ ↦ ((sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x : ℝ) : EReal))
      Filter.atTop).toReal,
    by
      let u : ℕ → EReal :=
        fun N ↦ ((sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x : ℝ) : EReal)
      have h0 : (0 : EReal) ≤ Filter.limsup u Filter.atTop :=
        (Filter.le_liminf_of_le (h := Filter.Eventually.of_forall fun N ↦
          EReal.coe_le_coe_iff.mpr (sampleMeanUnit_path_mem_Icc N x).1)).trans
          Filter.liminf_le_limsup
      have h1 : Filter.limsup u Filter.atTop ≤ (1 : EReal) := Filter.limsup_le_of_le
        (h := Filter.Eventually.of_forall fun N ↦
          EReal.coe_le_coe_iff.mpr (sampleMeanUnit_path_mem_Icc N x).2)
      exact ⟨EReal.toReal_nonneg h0, (EReal.toReal_le_toReal h1
        (EReal.bot_lt_zero.trans_le h0).ne' (EReal.coe_ne_top 1)).trans_eq EReal.toReal_one⟩⟩

/-- Real-valued coercion of `deFinettiPathLimsup x`. -/
theorem coe_deFinettiPathLimsup (x : ℕ → unitInterval) :
    (deFinettiPathLimsup x : ℝ) =
      (Filter.limsup
        (fun N : ℕ ↦ ((sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x : ℝ) : EReal))
        Filter.atTop).toReal := by rfl

private theorem coe_deFinettiPathLimsup_eq_of_tendsto {x : ℕ → unitInterval} {c : ℝ}
    (htend : Filter.Tendsto
      (fun N ↦ sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x) Filter.atTop (𝓝 c)) :
    (deFinettiPathLimsup x : ℝ) = c := by
  have htend_ereal : Filter.Tendsto
      (fun N ↦ ((sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x : ℝ) : EReal))
      Filter.atTop (𝓝 (c : EReal)) := (continuous_coe_real_ereal.continuousAt.tendsto).comp htend
  rw [coe_deFinettiPathLimsup, htend_ereal.limsup_eq, EReal.toReal_coe]

private theorem measurable_sampleMeanUnit_path (N : ℕ) :
    Measurable fun x : ℕ → unitInterval ↦
      sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) N x := by
  simp only [sampleMeanUnit_def]
  exact (Finset.measurable_sum _ fun m _ ↦
    measurable_subtype_coe.comp (measurable_pi_apply m)).div_const (N : ℝ)

/-- `deFinettiPathLimsup` is measurable on `(ℕ → unitInterval)`. -/
theorem measurable_deFinettiPathLimsup : Measurable deFinettiPathLimsup :=
  (measurable_ereal_toReal.comp (Measurable.limsup fun N ↦
    measurable_coe_real_ereal.comp (measurable_sampleMeanUnit_path N))).subtype_mk

/-- The canonical `[0, 1]`-valued de Finetti limit random variable associated with a process
`X : ℕ → Ω → unitInterval`, defined via the pathwise limsup of empirical averages. -/
def deFinettiLimit {Ω : Type*} (X : ℕ → Ω → unitInterval) (ω : Ω) : unitInterval :=
  deFinettiPathLimsup (fun n ↦ X n ω)

/-- Definitional expansion of `deFinettiLimit`. -/
theorem deFinettiLimit_def {Ω : Type*} (X : ℕ → Ω → unitInterval) :
    deFinettiLimit X = fun ω ↦ deFinettiPathLimsup (fun n ↦ X n ω) := by rfl

/-- Pointwise evaluation of `deFinettiLimit`. -/
@[simp]
theorem deFinettiLimit_apply {Ω : Type*} (X : ℕ → Ω → unitInterval) (ω : Ω) :
    deFinettiLimit X ω = deFinettiPathLimsup (fun n ↦ X n ω) := by rfl

/-- If each coordinate `X n` is measurable, then `deFinettiLimit X` is measurable. -/
theorem measurable_deFinettiLimit {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → unitInterval} (hX_meas : ∀ n, Measurable (X n)) :
    Measurable (deFinettiLimit X) :=
  measurable_deFinettiPathLimsup.comp (Measurable.of_eval hX_meas)

/-- Under `q^{⊗ ℕ}`, the empirical averages converge almost surely to `unitMean q`. -/
theorem ae_tendsto_sampleMeanUnit_infinitePi (q : ProbabilityMeasure unitInterval) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)),
      Filter.Tendsto
        (fun M ↦ sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) M x)
        Filter.atTop (𝓝 (unitMean q)) := by
  let μ : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)
  let Y : ℕ → (ℕ → unitInterval) → ℝ := fun n x ↦ (x n : ℝ)
  have hY_meas : ∀ n, Measurable (Y n) :=
    fun n ↦ measurable_subtype_coe.comp (measurable_pi_apply n)
  have hmap : ∀ i : ℕ, μ.map (fun x : ℕ → unitInterval ↦ x i) = (q : Measure unitInterval) :=
    fun i ↦ Measure.infinitePi_map_eval _ i
  have hident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ := fun i ↦ by
    refine ⟨(hY_meas i).aemeasurable, (hY_meas 0).aemeasurable, ?_⟩
    change μ.map (Subtype.val ∘ fun x : ℕ → unitInterval ↦ x i) =
      μ.map (Subtype.val ∘ fun x : ℕ → unitInterval ↦ x 0)
    rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply i),
      ← Measure.map_map measurable_subtype_coe (measurable_pi_apply 0), hmap i, hmap 0]
  have hslln := ProbabilityTheory.strong_law_ae Y
    (Integrable.of_mem_Icc 0 1 (hY_meas 0).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ (x 0).2))
    (fun _ _ hij ↦ (ProbabilityTheory.iIndepFun_infinitePi
      (X := fun _ (u : unitInterval) ↦ (u : ℝ)) fun _ ↦ measurable_subtype_coe).indepFun hij)
    hident
  have hmean : μ[Y 0] = unitMean q := by
    have him := integral_map (μ := μ) (measurable_pi_apply 0).aemeasurable
      (f := (Subtype.val : unitInterval → ℝ)) measurable_subtype_coe.aestronglyMeasurable
    exact (hmap 0 ▸ him).symm.trans (unitMean_def q).symm
  filter_upwards [hslln] with x hx
  rw [hmean] at hx
  simpa only [sampleMeanUnit_apply, Y, smul_eq_mul, inv_mul_eq_div] using hx

private theorem ae_deFinettiPathLimsup_eq_unitMean (q : ProbabilityMeasure unitInterval) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)),
      (deFinettiPathLimsup x : ℝ) = unitMean q := by
  filter_upwards [ae_tendsto_sampleMeanUnit_infinitePi q] with x hx
  exact coe_deFinettiPathLimsup_eq_of_tendsto hx

/-- For a measurable exchangeable process `X`, the sample means `sampleMeanUnit X M` converge
`P`-almost surely to `deFinettiLimit X`. -/
theorem ae_tendsto_sampleMeanUnit_deFinettiLimit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun M ↦ sampleMeanUnit X M ω) Filter.atTop
      (𝓝 (deFinettiLimit X ω : ℝ)) := by
  let avg : ℕ → (ℕ → unitInterval) → ℝ :=
    fun M x ↦ sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) M x
  let C : Set (ℕ → unitInterval) :=
    {x | Filter.Tendsto (fun M ↦ avg M x) Filter.atTop (𝓝 (deFinettiPathLimsup x : ℝ))}
  have hC_eq :
      C = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m),
        {x : ℕ → unitInterval | |avg m x - (deFinettiPathLimsup x : ℝ)| ≤ 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [C, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq]
    refine ⟨fun hx k ↦ ?_, fun hx ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hx (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m hm ↦ (hN m hm).le⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hx k
      exact ⟨N, fun m hm ↦ (hN m hm).trans_lt hk⟩
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        (continuous_abs.measurable.comp ((measurable_sampleMeanUnit_path m).sub
          (measurable_subtype_coe.comp measurable_deFinettiPathLimsup))) measurableSet_Iic
  have hcompl_zero : (TauCeti.Probability.pathLaw P X) Cᶜ = 0 := by
    rw [pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch,
      Measure.deFinettiBarycenter_apply _ hC_meas.compl]
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe hC_meas.compl).comp
      TauCeti.MeasureTheory.measurable_infinitePi_const)).mpr (Filter.Eventually.of_forall
        fun q ↦ ae_iff.mp ?_)
    filter_upwards [ae_tendsto_sampleMeanUnit_infinitePi q] with x hx
    change Filter.Tendsto (fun M ↦ avg M x) Filter.atTop (𝓝 (deFinettiPathLimsup x : ℝ))
    rwa [coe_deFinettiPathLimsup_eq_of_tendsto hx]
  have hpre_zero : P ((fun ω n ↦ X n ω) ⁻¹' Cᶜ) = 0 := by
    rwa [← Measure.map_apply (Measurable.of_eval hX_meas) hC_meas.compl]
  have hpre_eq :
      {ω | ¬ Filter.Tendsto (fun M ↦ sampleMeanUnit X M ω) Filter.atTop
          (𝓝 (deFinettiLimit X ω : ℝ))} = (fun ω n ↦ X n ω) ⁻¹' Cᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, C, avg,
      sampleMeanUnit_apply, deFinettiLimit_apply]
  exact ae_iff.mpr (hpre_eq ▸ hpre_zero)

/-- The law of `deFinettiLimit X` equals the pushforward of `deFinettiMeasure P X` under
`q ↦ ⟨unitMean q, ...⟩`. -/
theorem map_deFinettiLimit_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    P.map (deFinettiLimit X) =
      (TauCeti.Probability.deFinettiMeasure P X : Measure (ProbabilityMeasure unitInterval)).map
        (fun q ↦ (⟨unitMean q, unitMean_nonneg q, unitMean_le_one q⟩ : unitInterval)) := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  let μUnit : ProbabilityMeasure unitInterval → unitInterval :=
    fun q ↦ ⟨unitMean q, unitMean_nonneg q, unitMean_le_one q⟩
  have hμUnit_meas : Measurable μUnit := continuous_unitMean.measurable.subtype_mk
  have hcomp : P.map (deFinettiLimit X) =
      (TauCeti.Probability.pathLaw P X).map deFinettiPathLimsup := by
    rw [TauCeti.Probability.pathLaw_def,
      Measure.map_map measurable_deFinettiPathLimsup (Measurable.of_eval hX_meas)]; rfl
  rw [hcomp]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply measurable_deFinettiPathLimsup hB, Measure.map_apply hμUnit_meas hB,
    pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch,
    Measure.deFinettiBarycenter_apply _ (hB.preimage measurable_deFinettiPathLimsup)]
  calc
    ∫⁻ q : ProbabilityMeasure unitInterval,
        (Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval))
          (deFinettiPathLimsup ⁻¹' B) ∂(ρ : Measure (ProbabilityMeasure unitInterval)) =
      ∫⁻ q : ProbabilityMeasure unitInterval, (μUnit ⁻¹' B).indicator (fun _ ↦ 1) q
        ∂(ρ : Measure (ProbabilityMeasure unitInterval)) := by
      refine lintegral_congr fun q ↦ ?_
      have hcongr : (deFinettiPathLimsup ⁻¹' B : Set (ℕ → unitInterval)) =ᵐ[
            Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)]
          {x : ℕ → unitInterval | μUnit q ∈ B} := by
        filter_upwards [ae_deFinettiPathLimsup_eq_unitMean q] with x hx
        simp only [Set.mem_preimage, show deFinettiPathLimsup x = μUnit q from Subtype.ext hx]
      rw [measure_congr hcongr]
      by_cases hmem : μUnit q ∈ B <;> simp [hmem]
    _ = (ρ : Measure (ProbabilityMeasure unitInterval)) (μUnit ⁻¹' B) := by
      rw [MeasureTheory.lintegral_indicator_const (hB.preimage hμUnit_meas) 1, one_mul]

/-- The law of `(deFinettiLimit X · : ℝ)` equals `(deFinettiMeasure P X).map unitMean`. -/
theorem map_coe_deFinettiLimit_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    P.map (fun ω ↦ (deFinettiLimit X ω : ℝ)) =
      (TauCeti.Probability.deFinettiMeasure P X : Measure (ProbabilityMeasure unitInterval)).map
        unitMean := by
  let μUnit : ProbabilityMeasure unitInterval → unitInterval :=
    fun q ↦ ⟨unitMean q, unitMean_nonneg q, unitMean_le_one q⟩
  change P.map (Subtype.val ∘ deFinettiLimit X) =
    (TauCeti.Probability.deFinettiMeasure P X :
      Measure (ProbabilityMeasure unitInterval)).map (Subtype.val ∘ μUnit)
  rw [← Measure.map_map measurable_subtype_coe (measurable_deFinettiLimit hX_meas),
    ← Measure.map_map measurable_subtype_coe continuous_unitMean.measurable.subtype_mk,
    map_deFinettiLimit_eq hX_meas hX_exch]

/-- The support of `P.map (fun ω ↦ (deFinettiLimit X ω : ℝ))` is `deFinettiComponentMeanSet ρ`. -/
theorem support_map_coe_deFinettiLimit_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    Measure.support (P.map (fun ω ↦ (deFinettiLimit X ω : ℝ))) =
      deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P X) := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  rw [map_coe_deFinettiLimit_eq hX_meas hX_exch, Measure.support_map_eq_closure_image
      (ρ : Measure (ProbabilityMeasure unitInterval)) Measure.support_mem_ae continuous_unitMean,
    ← deFinettiComponentMeanSet_def]
  exact (closed_deFinettiComponentMeanSet ρ).closure_eq

/-- The `Subtype.val` image of `Measure.support (P.map (deFinettiLimit X))` is
`deFinettiComponentMeanSet ρ`. -/
theorem support_map_deFinettiLimit_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    Subtype.val '' Measure.support (P.map (deFinettiLimit X)) =
      deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P X) := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  let μUnit : ProbabilityMeasure unitInterval → unitInterval :=
    fun q ↦ ⟨unitMean q, unitMean_nonneg q, unitMean_le_one q⟩
  have hcont : Continuous μUnit := continuous_unitMean.subtype_mk _
  have hcomp : IsCompact
      (μUnit '' Measure.support (ρ : Measure (ProbabilityMeasure unitInterval))) :=
    Measure.isClosed_support.isCompact.image hcont
  rw [map_deFinettiLimit_eq hX_meas hX_exch, Measure.support_map_eq_closure_image
      (ρ : Measure (ProbabilityMeasure unitInterval)) Measure.support_mem_ae hcont,
    hcomp.isClosed.closure_eq, ← Set.image_comp,
    show Subtype.val ∘ μUnit = unitMean from rfl, ← deFinettiComponentMeanSet_def]

/-- **Existence of the de Finetti limit.**
For a measurable exchangeable process `X`, there exists a measurable `[0, 1]`-valued random
variable `L` to which `sampleMeanUnit X M` converges `P`-almost surely, with real pushforward law
`(deFinettiMeasure P X).map unitMean` and support `deFinettiComponentMeanSet ρ`. -/
theorem exists_deFinettiLimit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    ∃ L : Ω → unitInterval,
      Measurable L ∧
      (∀ᵐ ω ∂P, Filter.Tendsto (fun M ↦ sampleMeanUnit X M ω) Filter.atTop (𝓝 (L ω : ℝ))) ∧
      P.map (fun ω ↦ (L ω : ℝ)) =
        (TauCeti.Probability.deFinettiMeasure P X : Measure (ProbabilityMeasure unitInterval)).map
          unitMean ∧
      Measure.support (P.map (fun ω ↦ (L ω : ℝ))) =
        deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P X) :=
  ⟨deFinettiLimit X, measurable_deFinettiLimit hX_meas,
    ae_tendsto_sampleMeanUnit_deFinettiLimit hX_meas hX_exch,
    map_coe_deFinettiLimit_eq hX_meas hX_exch,
    support_map_coe_deFinettiLimit_eq hX_meas hX_exch⟩

end DeFinettiLimit

/-! ### 4. Concentration around the de Finetti limit -/

section DeFinettiLimitConcentration

private theorem exchangeable_path_event_le_of_infinitePi_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {E : Set (ℕ → unitInterval)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ q : ProbabilityMeasure unitInterval,
      (Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)).real E ≤ c) :
    P.real ((fun ω n ↦ X n ω) ⁻¹' E) ≤ c := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  have hle_enn : P ((fun ω n ↦ X n ω) ⁻¹' E) ≤ ENNReal.ofReal c := by
    rw [← Measure.map_apply (Measurable.of_eval hX_meas) hE]
    change (TauCeti.Probability.pathLaw P X) E ≤ ENNReal.ofReal c
    rw [pathLaw_eq_deFinettiBarycenter_deFinettiMeasure hX_meas hX_exch,
      Measure.deFinettiBarycenter_apply _ hE]
    refine (lintegral_mono fun q ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    rw [← MeasureTheory.ofReal_measureReal (s := E)
      (μ := Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval))]
    exact ENNReal.ofReal_le_ofReal (hbound q)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hc hle_enn

private theorem exchangeable_hoeffding_deFinettiLimit_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) (upper : Bool) :
    P.real {ω | (if upper then sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ)
        else (deFinettiLimit X ω : ℝ) - sampleMeanUnit X M ω) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let pathDiff : (ℕ → unitInterval) → ℝ := fun x ↦
    if upper then sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) M x -
        (deFinettiPathLimsup x : ℝ)
      else (deFinettiPathLimsup x : ℝ) -
        sampleMeanUnit (fun n (y : ℕ → unitInterval) ↦ y n) M x
  have hpathDiff : Measurable pathDiff := by
    cases upper
    · exact (measurable_subtype_coe.comp measurable_deFinettiPathLimsup).sub
        (measurable_sampleMeanUnit_path M)
    · exact (measurable_sampleMeanUnit_path M).sub
        (measurable_subtype_coe.comp measurable_deFinettiPathLimsup)
  let E : Set (ℕ → unitInterval) := {x | pathDiff x ≥ t}
  have hpre :
      {ω | (if upper then sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ)
          else (deFinettiLimit X ω : ℝ) - sampleMeanUnit X M ω) ≥ t} =
        (fun ω n ↦ X n ω) ⁻¹' E := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, pathDiff, sampleMeanUnit_apply,
      deFinettiLimit_apply]
  rw [hpre]
  refine exchangeable_path_event_le_of_infinitePi_le hX_meas hX_exch (hpathDiff measurableSet_Ici)
    (Real.exp_pos _).le fun q ↦ ?_
  let avgFin : (Fin M → unitInterval) → ℝ := fun v ↦ (∑ m : Fin M, (v m : ℝ)) / (M : ℝ)
  have havgFin : Measurable avgFin := (Finset.measurable_sum _ fun m _ ↦
    measurable_subtype_coe.comp (measurable_pi_apply m)).div_const (M : ℝ)
  let B : Set (Fin M → unitInterval) :=
    {v | (if upper then avgFin v - unitMean q else unitMean q - avgFin v) ≥ t}
  have hB : MeasurableSet B := by
    cases upper
    · exact (measurable_const.sub havgFin) measurableSet_Ici
    · exact (havgFin.sub measurable_const) measurableSet_Ici
  have hcongr : E =ᵐ[Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)]
      TauCeti.Probability.prefixProj unitInterval M ⁻¹' B := by
    filter_upwards [ae_deFinettiPathLimsup_eq_unitMean q] with x hx
    simp only [E, B, pathDiff, avgFin, Set.mem_ofPred_eq, Set.mem_preimage,
      sampleMeanUnit_apply, TauCeti.Probability.prefixProj_apply, hx,
      Fin.sum_univ_eq_sum_range (fun m ↦ (x m : ℝ)) M]
  change (Measure.infinitePi fun _ : ℕ ↦ (q : Measure unitInterval)).real E ≤ _
  rw [measureReal_congr hcongr, measureReal_def,
    ← Measure.map_apply (TauCeti.Probability.measurable_prefixProj M) hB,
    show TauCeti.Probability.prefixProj unitInterval M =
        fun x : ℕ → unitInterval ↦ fun m : Fin M ↦ x m.val from
      funext fun x ↦ funext fun m ↦ TauCeti.Probability.prefixProj_apply M x m,
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const q M, ← measureReal_def]
  cases upper
  · simpa [B, avgFin] using (pi_hoeffding_unitInterval q hM ht).2
  · simpa [B, avgFin] using (pi_hoeffding_unitInterval q hM ht).1

/-- **Upper Hoeffding-type concentration around the de Finetti limit.** -/
theorem exchangeable_hoeffding_deFinettiLimit_upper {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ) ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  simpa using exchangeable_hoeffding_deFinettiLimit_aux hX_meas hX_exch hM ht true

/-- **Lower Hoeffding-type concentration around the de Finetti limit.** -/
theorem exchangeable_hoeffding_deFinettiLimit_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (deFinettiLimit X ω : ℝ) - sampleMeanUnit X M ω ≥ t} ≤
      Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  simpa using exchangeable_hoeffding_deFinettiLimit_aux hX_meas hX_exch hM ht false

/-- **Two-sided Hoeffding-type concentration around the de Finetti limit.** -/
theorem exchangeable_hoeffding_deFinettiLimit_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ)| ≥ t} ≤
      2 * Real.exp (-2 * (M : ℝ) * t ^ 2) := by
  let A : Set Ω := {ω | sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ) ≥ t}
  let B : Set Ω := {ω | (deFinettiLimit X ω : ℝ) - sampleMeanUnit X M ω ≥ t}
  have hsub : {ω | |sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ)| ≥ t} ⊆ A ∪ B := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, ge_iff_le] at hω ⊢
    exact (le_abs.mp hω).imp id fun h ↦ by linarith
  exact (measureReal_mono hsub).trans <| (measureReal_union_le A B).trans <|
    (add_le_add (exchangeable_hoeffding_deFinettiLimit_upper hX_meas hX_exch hM ht)
      (exchangeable_hoeffding_deFinettiLimit_lower hX_meas hX_exch hM ht)).trans_eq (by ring)

/-- Almost surely under `P`, `(deFinettiLimit X ω : ℝ)` belongs to
`deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P X)`. -/
theorem ae_mem_deFinettiComponentMeanSet_deFinettiLimit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    ∀ᵐ ω ∂P, (deFinettiLimit X ω : ℝ) ∈
      deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P X) := by
  let ρ := TauCeti.Probability.deFinettiMeasure P X
  have hae_map :
      ∀ᵐ y ∂(P.map fun ω ↦ (deFinettiLimit X ω : ℝ)), y ∈ deFinettiComponentMeanSet ρ := by
    rw [← support_map_coe_deFinettiLimit_eq hX_meas hX_exch]; exact Measure.support_mem_ae
  exact (ae_map_iff (measurable_subtype_coe.comp (measurable_deFinettiLimit hX_meas)).aemeasurable
    (closed_deFinettiComponentMeanSet ρ).measurableSet).mp hae_map

/-- Almost surely under `P`, `Metric.infDist (sampleMeanUnit X M ω) (deFinettiComponentMeanSet ρ)`
is bounded above by `|sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ)|`. -/
theorem ae_infDist_le_dist_deFinettiLimit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X)
    (M : ℕ) :
    ∀ᵐ ω ∂P, Metric.infDist (sampleMeanUnit X M ω)
        (deFinettiComponentMeanSet (TauCeti.Probability.deFinettiMeasure P X)) ≤
      |sampleMeanUnit X M ω - (deFinettiLimit X ω : ℝ)| := by
  filter_upwards [ae_mem_deFinettiComponentMeanSet_deFinettiLimit hX_meas hX_exch] with ω hω
  exact (Metric.infDist_le_dist_of_mem hω).trans_eq (Real.dist_eq _ _)

/-- Almost surely under `P`, `(deFinettiLimit X ω : ℝ)` belongs to
`Set.Icc (deFinettiSupportInfMean ρ) (deFinettiSupportSupMean ρ)`. -/
theorem ae_deFinettiLimit_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → unitInterval}
    (hX_meas : ∀ n, Measurable (X n)) (hX_exch : TauCeti.Probability.Exchangeable P X) :
    ∀ᵐ ω ∂P, (deFinettiLimit X ω : ℝ) ∈
      Set.Icc (deFinettiSupportInfMean (TauCeti.Probability.deFinettiMeasure P X))
        (deFinettiSupportSupMean (TauCeti.Probability.deFinettiMeasure P X)) := by
  filter_upwards [ae_mem_deFinettiComponentMeanSet_deFinettiLimit hX_meas hX_exch] with ω hω
  exact deFinettiComponentMeanSet_subset_Icc _ hω

end DeFinettiLimitConcentration

end Papers.arxiv_2603_10190
