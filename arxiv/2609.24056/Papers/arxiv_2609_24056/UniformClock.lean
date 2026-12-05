module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Eval

/-!
# Uniform Marked Poisson Processes and Mark Time-Reversal Symmetry

This module defines the canonical rate-`|V|` Poisson process with i.i.d. uniform marks on a finite
nonempty vertex type `V`, establishes its exact time-mark product factorization, Poisson ring-count
law, and time-reversal symmetry of chronological mark lists:

* `UnifSample`, `unifStepMeasure`, `unifClockMeasure`, `unifTimeMeasure`, `unifMarkMeasure`:
  rate-`|V|` marked Poisson sample space `ℕ → ℝ × V`.
* `unifToProdEquiv`, `measurePreserving_unifToProd`, `indepFun_unifTimes_unifMarks`: independence
  and exact law factorization between inter-arrival times (`Exp(|V|)`) and uniform vertex marks.
* `unifCount`, `hasLaw_unifCount_poissonMeasure`, `unifRings`, `unifMarkList`, `ae_valid_unifRings`:
  Poisson count law `Poi(|V| t)` and strictly increasing ring times in `(0, t]`.
* `reverseAtTime`, `measurePreserving_reverseAtTime`, `measure_unifMarkList_reverse_eq`: exact
  time-reversal invariance of `(unifMarkList t u).reverse` for Penrose duality.

## Main declarations

* `Papers.«arxiv-2609.24056».UnifSample`, `Papers.«arxiv-2609.24056».unifStepMeasure`,
  `Papers.«arxiv-2609.24056».unifClockMeasure`, `Papers.«arxiv-2609.24056».unifToProdEquiv`
* `Papers.«arxiv-2609.24056».measurePreserving_unifToProd`,
  `Papers.«arxiv-2609.24056».indepFun_unifTimes_unifMarks`
* `Papers.«arxiv-2609.24056».unifCount`, `Papers.«arxiv-2609.24056».unifRings`,
  `Papers.«arxiv-2609.24056».unifMarkList`,
  `Papers.«arxiv-2609.24056».hasLaw_unifCount_poissonMeasure`,
  `Papers.«arxiv-2609.24056».ae_valid_unifRings`
* `Papers.«arxiv-2609.24056».reverseAtTime`,
  `Papers.«arxiv-2609.24056».measurePreserving_reverseAtTime`,
  `Papers.«arxiv-2609.24056».measure_unifMarkList_reverse_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Competing-exponential rate-`|V|` representation and time reversal for `eq:duality_penrose` and
  `eq:duality_reexpressed` (L85–107), and Poisson ring counts for `lemma:path_bounds` (L221–231).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

section UniformMarked

/-- Sample space `ℕ → ℝ × V` of inter-arrival times paired with uniform vertex marks. -/
abbrev UnifSample (V : Type*) := ℕ → ℝ × V

/-- Single-step product measure `Exp(r) × Unif(V)` on `ℝ × V`. -/
noncomputable def unifStepMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (r : ℝ) : Measure (ℝ × V) :=
  (expMeasure r).prod (PMF.uniformFintype V).toMeasure

/-- Definitional expansion of `unifStepMeasure`. -/
theorem unifStepMeasure_def (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (r : ℝ) : unifStepMeasure V r = (expMeasure r).prod (PMF.uniformFintype V).toMeasure := by rfl

/-- `unifStepMeasure V r` is a probability measure whenever `0 < r`. -/
theorem isProbabilityMeasure_unifStepMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (unifStepMeasure V r) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [unifStepMeasure]; infer_instance

/-- Canonical marked Poisson process measure of total rate `|V|` with i.i.d. uniform marks on `V`.
-/
noncomputable def unifClockMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    Measure (UnifSample V) :=
  Measure.infinitePi fun _ : ℕ ↦ unifStepMeasure V (Fintype.card V : ℝ)

/-- Definitional expansion of `unifClockMeasure`. -/
theorem unifClockMeasure_def (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    unifClockMeasure V = Measure.infinitePi fun _ : ℕ ↦ unifStepMeasure V (Fintype.card V : ℝ) := by
  rfl

/-- `unifClockMeasure V` is a probability measure on `UnifSample V`. -/
instance instIsProbabilityMeasureUnifClockMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] : IsProbabilityMeasure (unifClockMeasure V) := by
  let _ := isProbabilityMeasure_unifStepMeasure V (r := (Fintype.card V : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos)
  rw [unifClockMeasure]; infer_instance

/-- Marginal measure on inter-arrival sequences `ℕ → ℝ` with i.i.d. `Exp(|V|)` increments. -/
noncomputable def unifTimeMeasure (V : Type*) [Fintype V] : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure (Fintype.card V : ℝ)

/-- Definitional expansion of `unifTimeMeasure`. -/
theorem unifTimeMeasure_def (V : Type*) [Fintype V] :
    unifTimeMeasure V = Measure.infinitePi fun _ : ℕ ↦ expMeasure (Fintype.card V : ℝ) := by rfl

/-- Marginal measure on mark sequences `ℕ → V` with i.i.d. uniform marks on `V`. -/
noncomputable def unifMarkMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    Measure (ℕ → V) :=
  Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype V).toMeasure

/-- Definitional expansion of `unifMarkMeasure`. -/
theorem unifMarkMeasure_def (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    unifMarkMeasure V = Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformFintype V).toMeasure := by rfl

/-- `unifTimeMeasure V` is a probability measure for nonempty finite `V`. -/
theorem isProbabilityMeasure_unifTimeMeasure (V : Type*) [Fintype V] [Nonempty V] :
    IsProbabilityMeasure (unifTimeMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure (Fintype.card V : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
  rw [unifTimeMeasure]; infer_instance

/-- `unifMarkMeasure V` is a probability measure for nonempty finite `V`. -/
instance instIsProbabilityMeasureUnifMarkMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] : IsProbabilityMeasure (unifMarkMeasure V) := by
  rw [unifMarkMeasure]; infer_instance

/-- Clamped `k`-th `ℝ≥0` inter-arrival time of a uniform marked clock sample `u`. -/
noncomputable def unifWaitNN {V : Type*} (k : ℕ) (u : UnifSample V) : ℝ≥0 :=
  Real.toNNReal (u k).1

/-- Pointwise evaluation of `unifWaitNN`. -/
@[simp, grind =]
theorem unifWaitNN_apply {V : Type*} (k : ℕ) (u : UnifSample V) :
    unifWaitNN k u = Real.toNNReal (u k).1 := by rfl

/-- Sequence of real inter-arrival times of `u : UnifSample V`. -/
def unifTimes {V : Type*} (u : UnifSample V) : ℕ → ℝ := fun k ↦ (u k).1

/-- Pointwise evaluation of `unifTimes`. -/
@[simp, grind =]
theorem unifTimes_apply {V : Type*} (u : UnifSample V) (k : ℕ) :
    unifTimes u k = (u k).1 := by rfl

/-- Sequence of site marks of `u : UnifSample V`. -/
def unifMarks {V : Type*} (u : UnifSample V) : ℕ → V := fun k ↦ (u k).2

/-- Pointwise evaluation of `unifMarks`. -/
@[simp, grind =]
theorem unifMarks_apply {V : Type*} (u : UnifSample V) (k : ℕ) :
    unifMarks u k = (u k).2 := by rfl

/-- Measurable equivalence splitting `UnifSample V` into time stream `ℕ → ℝ` and mark stream
`ℕ → V`. -/
def unifToProdEquiv (V : Type*) [MeasurableSpace V] : UnifSample V ≃ᵐ (ℕ → ℝ) × (ℕ → V) where
  toFun u := (unifTimes u, unifMarks u)
  invFun p k := (p.1 k, p.2 k)
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k))
  measurable_invFun := measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)

/-- Pointwise evaluation of `unifToProdEquiv`. -/
@[simp]
theorem unifToProdEquiv_apply (V : Type*) [MeasurableSpace V] (u : UnifSample V) :
    unifToProdEquiv V u = (unifTimes u, unifMarks u) := by
  unfold unifToProdEquiv; rfl

/-- Pointwise evaluation of `(unifToProdEquiv V).symm`. -/
@[simp]
theorem unifToProdEquiv_symm_apply (V : Type*) [MeasurableSpace V]
    (p : (ℕ → ℝ) × (ℕ → V)) (k : ℕ) :
    (unifToProdEquiv V).symm p k = (p.1 k, p.2 k) := by
  unfold unifToProdEquiv; rfl

/-- Measurability of `unifWaitNN k`. -/
theorem measurable_unifWaitNN {V : Type*} [MeasurableSpace V] (k : ℕ) :
    Measurable (unifWaitNN (V := V) k) :=
  (measurable_fst.comp (measurable_pi_apply k)).real_toNNReal

/-- `unifToProdEquiv.symm` pushes `(unifTimeMeasure V).prod (unifMarkMeasure V)` to
`unifClockMeasure V`. -/
theorem measurePreserving_prodToUnif (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    MeasurePreserving (unifToProdEquiv V).symm
      ((unifTimeMeasure V).prod (unifMarkMeasure V)) (unifClockMeasure V) where
  measurable := (unifToProdEquiv V).symm.measurable
  map_eq := by
    let _ := isProbabilityMeasure_unifStepMeasure V (r := (Fintype.card V : ℝ))
      (Nat.cast_pos.mpr Fintype.card_pos)
    let _ := isProbabilityMeasure_unifTimeMeasure V
    let νV := (PMF.uniformFintype V).toMeasure
    let E := expMeasure (Fintype.card V : ℝ)
    let _ : IsProbabilityMeasure E :=
      isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
    rw [unifClockMeasure]
    refine Measure.eq_infinitePi
      (fun _ : ℕ ↦ unifStepMeasure V (Fintype.card V : ℝ)) fun s A hA ↦ ?_
    rw [Measure.map_apply (unifToProdEquiv V).symm.measurable
        (MeasurableSet.pi s.countable_toSet fun k _ ↦ hA k)]
    have hpre : (unifToProdEquiv V).symm ⁻¹' (s : Set ℕ).pi A =
        {p : (ℕ → ℝ) × (ℕ → V) | ∀ k ∈ s, (p.1 k, p.2 k) ∈ A k} := rfl
    have hm_set : MeasurableSet {p : (ℕ → ℝ) × (ℕ → V) | ∀ k ∈ s, (p.1 k, p.2 k) ∈ A k} :=
      (unifToProdEquiv V).symm.measurable (MeasurableSet.pi s.countable_toSet fun k _ ↦ hA k)
    rw [hpre, Measure.prod_apply hm_set]
    classical
    let A' (k : ℕ) : Set (ℝ × V) := if k ∈ s then A k else Set.univ
    have hA' : ∀ k, MeasurableSet (A' k) := fun k ↦ by
      dsimp [A']; split_ifs with hk <;> [exact hA k; exact MeasurableSet.univ]
    have hsec : ∀ ts : ℕ → ℝ,
        (unifMarkMeasure V) (Prod.mk ts ⁻¹' {p | ∀ k ∈ s, (p.1 k, p.2 k) ∈ A k}) =
          ∏ k ∈ s, νV (Prod.mk (ts k) ⁻¹' A' k) := fun ts ↦ by
      have hpi : Prod.mk ts ⁻¹' {p : (ℕ → ℝ) × (ℕ → V) | ∀ k ∈ s, (p.1 k, p.2 k) ∈ A k} =
          (s : Set ℕ).pi fun k ↦ Prod.mk (ts k) ⁻¹' A' k := by
        ext ms
        simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_pi, Finset.mem_coe, A']
        exact forall₂_congr fun k hk ↦ by simp [hk]
      rw [hpi, unifMarkMeasure, Measure.infinitePi_pi _ fun k _ ↦ measurable_prodMk_left (hA' k)]
    simp_rw [hsec]
    let X (k : ℕ) (ts : ℕ → ℝ) : ℝ≥0∞ := νV (Prod.mk (ts k) ⁻¹' A' k)
    have hX_meas : ∀ k, Measurable (X k) := fun k ↦
      (measurable_measure_prodMk_left (hA' k)).comp (measurable_pi_apply k)
    have hX_indep : iIndepFun X (unifTimeMeasure V) := by
      rw [unifTimeMeasure]
      exact iIndepFun_infinitePi fun k ↦ measurable_measure_prodMk_left (hA' k)
    change ∫⁻ ts, ∏ k ∈ s, X k ts ∂unifTimeMeasure V = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun s X hX_indep hX_meas]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hmap_k : (unifTimeMeasure V).map (fun ts : ℕ → ℝ ↦ ts k) = E := by
      rw [unifTimeMeasure, Measure.infinitePi_map_eval]
    have hlint := (lintegral_map (μ := unifTimeMeasure V)
      (f := fun t : ℝ ↦ νV (Prod.mk t ⁻¹' A' k)) (g := fun ts : ℕ → ℝ ↦ ts k)
      (measurable_measure_prodMk_left (hA' k)) (measurable_pi_apply k)).symm
    rw [hmap_k] at hlint
    dsimp [X]
    rw [hlint, ← Measure.prod_apply (hA' k)]
    simp [A', hk, unifStepMeasure, E, νV]

/-- `unifToProdEquiv` pushes `unifClockMeasure V` to
`(unifTimeMeasure V).prod (unifMarkMeasure V)`. -/
theorem measurePreserving_unifToProd (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    MeasurePreserving (unifToProdEquiv V)
      (unifClockMeasure V) ((unifTimeMeasure V).prod (unifMarkMeasure V)) where
  measurable := (unifToProdEquiv V).measurable
  map_eq := by
    let _ := isProbabilityMeasure_unifTimeMeasure V
    rw [← (measurePreserving_prodToUnif V).map_eq,
      Measure.map_map (unifToProdEquiv V).measurable (unifToProdEquiv V).symm.measurable]
    have hid : ⇑(unifToProdEquiv V) ∘ ⇑(unifToProdEquiv V).symm = id :=
      funext (unifToProdEquiv V).apply_symm_apply
    rw [hid, Measure.map_id]

/-- Under `unifClockMeasure V`, `unifTimes` has law `unifTimeMeasure V`. -/
theorem hasLaw_unifTimes (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    HasLaw (unifTimes (V := V)) (unifTimeMeasure V) (unifClockMeasure V) := by
  let _ := isProbabilityMeasure_unifTimeMeasure V
  have hm : Measurable (unifTimes (V := V)) :=
    measurable_fst.comp (unifToProdEquiv V).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  change (unifClockMeasure V).map (Prod.fst ∘ ⇑(unifToProdEquiv V)) = unifTimeMeasure V
  rw [← Measure.map_map measurable_fst (unifToProdEquiv V).measurable,
    (measurePreserving_unifToProd V).map_eq, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under `unifClockMeasure V`, `unifMarks` has law `unifMarkMeasure V`. -/
theorem hasLaw_unifMarks (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    HasLaw (unifMarks (V := V)) (unifMarkMeasure V) (unifClockMeasure V) := by
  let _ := isProbabilityMeasure_unifTimeMeasure V
  have hm : Measurable (unifMarks (V := V)) :=
    measurable_snd.comp (unifToProdEquiv V).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  change (unifClockMeasure V).map (Prod.snd ∘ ⇑(unifToProdEquiv V)) = unifMarkMeasure V
  rw [← Measure.map_map measurable_snd (unifToProdEquiv V).measurable,
    (measurePreserving_unifToProd V).map_eq, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `unifClockMeasure V`, the inter-arrival stream `unifTimes` and mark stream `unifMarks`
are independent. -/
theorem indepFun_unifTimes_unifMarks (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    IndepFun (unifTimes (V := V)) (unifMarks (V := V)) (unifClockMeasure V) := by
  let _ := isProbabilityMeasure_unifTimeMeasure V
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (hasLaw_unifTimes V).aemeasurable (hasLaw_unifMarks V).aemeasurable).mpr ?_
  change (unifClockMeasure V).map (⇑(unifToProdEquiv V)) =
    ((unifClockMeasure V).map unifTimes).prod ((unifClockMeasure V).map unifMarks)
  rw [(measurePreserving_unifToProd V).map_eq, (hasLaw_unifTimes V).map_eq,
    (hasLaw_unifMarks V).map_eq]

/-- Each inter-arrival time `(u k).1` has `Exp(|V|)` law under `unifClockMeasure V`. -/
theorem hasLaw_unifWait_expMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (k : ℕ) :
    HasLaw (fun u : UnifSample V ↦ (u k).1) (expMeasure (Fintype.card V : ℝ))
      (unifClockMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure (Fintype.card V : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
  let _ := isProbabilityMeasure_unifTimeMeasure V
  have hm1 : Measurable (unifTimes (V := V)) :=
    measurable_fst.comp (unifToProdEquiv V).measurable
  refine ⟨(measurable_fst.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
  change (unifClockMeasure V).map ((fun ts : ℕ → ℝ ↦ ts k) ∘ unifTimes) =
    expMeasure (Fintype.card V : ℝ)
  rw [← Measure.map_map (measurable_pi_apply k) hm1, (hasLaw_unifTimes V).map_eq, unifTimeMeasure,
    Measure.infinitePi_map_eval]

/-- Each clamped inter-arrival `(unifWaitNN k u : ℝ)` has `Exp(|V|)` law. -/
theorem hasLaw_unifWaitNN_expMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (k : ℕ) :
    HasLaw (fun u : UnifSample V ↦ (unifWaitNN k u : ℝ)) (expMeasure ((Fintype.card V : ℝ≥0) : ℝ))
      (unifClockMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure (Fintype.card V : ℝ)) :=
    isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr Fintype.card_pos)
  have hm : Measurable fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) :=
    measurable_real_toNNReal.coe_nnreal_real
  have hg : Measurable fun u : UnifSample V ↦ (u k).1 :=
    measurable_fst.comp (measurable_pi_apply k)
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure (Fintype.card V : ℝ)]
      id := by
    filter_upwards [ae_pos_expMeasure (Fintype.card V : ℝ)] with x hx
    exact Real.coe_toNNReal x hx.le
  refine ⟨(measurable_unifWaitNN k).coe_nnreal_real.aemeasurable, ?_⟩
  change (unifClockMeasure V).map
      ((fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) ∘ fun u : UnifSample V ↦ (u k).1) =
    expMeasure ((Fintype.card V : ℝ≥0) : ℝ)
  rw [← Measure.map_map hm hg, (hasLaw_unifWait_expMeasure V k).map_eq, Measure.map_congr hae,
    Measure.map_id, NNReal.coe_natCast]

/-- The sequence `unifWaitNN` is mutually independent under `unifClockMeasure V`. -/
theorem iIndepFun_unifWaitNN (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    iIndepFun (unifWaitNN (V := V)) (unifClockMeasure V) := by
  let _ := isProbabilityMeasure_unifStepMeasure V (r := (Fintype.card V : ℝ))
    (Nat.cast_pos.mpr Fintype.card_pos)
  rw [unifClockMeasure]
  exact iIndepFun_infinitePi (X := fun _ (p : ℝ × V) ↦ Real.toNNReal p.1)
    fun _ ↦ measurable_fst.real_toNNReal

/-- Almost surely under `unifClockMeasure V`, all inter-arrival times `(u k).1` are strictly
positive. -/
theorem ae_pos_unifClockMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    ∀ᵐ u ∂(unifClockMeasure V), ∀ k : ℕ, 0 < (u k).1 := by
  refine ae_all_iff.mpr fun k ↦ ?_
  exact ae_pos_of_hasLaw_expMeasure (hasLaw_unifWait_expMeasure V k)

/-- Almost surely under `unifClockMeasure V`, the arrival sequence diverges to `+∞`. -/
theorem ae_tendsto_unifArrival (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] :
    ∀ᵐ u ∂(unifClockMeasure V), Tendsto (fun n ↦ arrival unifWaitNN n u) atTop atTop :=
  @ae_tendsto_arrival_atTop_of_expMeasure _ _ _ _ (Fintype.card V : ℝ≥0)
    (iIndepFun_unifWaitNN V) (hasLaw_unifWaitNN_expMeasure V)

/-- Total number of rings up to time `t : ℝ≥0` in `u : UnifSample V`. -/
noncomputable def unifCount {V : Type*} (t : ℝ≥0) (u : UnifSample V) : ℕ :=
  renewalCountNat unifWaitNN t u

/-- Definitional expansion of `unifCount`. -/
theorem unifCount_def {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifCount t u = renewalCountNat unifWaitNN t u := by rfl

/-- Measurability of `unifCount t`. -/
theorem measurable_unifCount {V : Type*} [MeasurableSpace V] (t : ℝ≥0) :
    Measurable (unifCount (V := V) t) :=
  measurable_renewalCountNat measurable_unifWaitNN t

/-- Under `unifClockMeasure V`, `unifCount t` has Poisson distribution with mean `|V| * t`. -/
theorem hasLaw_unifCount_poissonMeasure (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V]
    (t : ℝ≥0) :
    HasLaw (unifCount (V := V) t) (poissonMeasure ((Fintype.card V : ℝ≥0) * t))
      (unifClockMeasure V) :=
  @hasLaw_renewalCountNat_poissonMeasure _ _ _ _ (Fintype.card V : ℝ≥0)
    (iIndepFun_unifWaitNN V) (hasLaw_unifWaitNN_expMeasure V) t

/-- Chronological list of `(time, mark)` rings of `u : UnifSample V` in `[0, t]`. -/
noncomputable def unifRings {V : Type*} (t : ℝ≥0) (u : UnifSample V) : List (ℝ × V) :=
  List.ofFn fun i : Fin (unifCount t u) ↦ ((arrival unifWaitNN (i.1 + 1) u : ℝ), (u i.1).2)

/-- Definitional expansion of `unifRings`. -/
theorem unifRings_def {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifRings t u = List.ofFn fun i : Fin (unifCount t u) ↦
      ((arrival unifWaitNN (i.1 + 1) u : ℝ), (u i.1).2) := by rfl

/-- Length of `unifRings t u` equals `unifCount t u`. -/
@[simp]
theorem length_unifRings {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    (unifRings t u).length = unifCount t u := by
  simp [unifRings]

/-- Chronological list of mark sites of `u : UnifSample V` in `[0, t]`. -/
noncomputable def unifMarkList {V : Type*} (t : ℝ≥0) (u : UnifSample V) : List V :=
  List.ofFn fun i : Fin (unifCount t u) ↦ (u i.1).2

/-- Definitional expansion of `unifMarkList`. -/
theorem unifMarkList_def {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifMarkList t u = List.ofFn fun i : Fin (unifCount t u) ↦ (u i.1).2 := by rfl

/-- Length of `unifMarkList t u` equals `unifCount t u`. -/
@[simp]
theorem length_unifMarkList {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    (unifMarkList t u).length = unifCount t u := by
  simp [unifMarkList]

/-- Element lookup for `unifMarkList t u`. -/
@[simp]
theorem getElem_unifMarkList {V : Type*} (t : ℝ≥0) (u : UnifSample V) (i : ℕ)
    (hi : i < (unifMarkList t u).length) :
    (unifMarkList t u)[i] = (u i).2 := by
  simp [unifMarkList]

/-- Mapping `Prod.snd` over `unifRings t u` equals `unifMarkList t u`. -/
@[simp]
theorem unifRings_map_snd {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    (unifRings t u).map Prod.snd = unifMarkList t u := by
  simp [unifRings, unifMarkList, List.map_ofFn]
  rfl

/-- Almost surely under `unifClockMeasure V`, every ring in `unifRings t u` lies in `(0, t]` and
the timestamps are strictly increasing. -/
theorem ae_valid_unifRings (V : Type*) [Fintype V] [Nonempty V] [MeasurableSpace V] (t : ℝ≥0) :
    ∀ᵐ u ∂(unifClockMeasure V),
      (∀ r ∈ unifRings t u, 0 < r.1 ∧ r.1 ≤ (t : ℝ)) ∧
      ((unifRings t u).map Prod.fst).Pairwise (· < ·) := by
  filter_upwards [ae_pos_unifClockMeasure V, ae_tendsto_unifArrival V] with u hpos ht
  have hpos_nn : ∀ n, 0 < unifWaitNN n u := fun n ↦ Real.toNNReal_pos.mpr (hpos n)
  have hstrict : StrictMono fun n ↦ arrival unifWaitNN (n + 1) u :=
    strictMono_arrival_succ (T := unifWaitNN) fun n ↦ hpos_nn (n + 1)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [unifRings, List.mem_ofFn] at hr
    rcases hr with ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · have h0 : unifWaitNN 0 u ≤ arrival unifWaitNN (i.1 + 1) u := by
        simpa [arrival_def] using monotone_arrival unifWaitNN u (Nat.succ_le_succ (Nat.zero_le i.1))
      exact_mod_cast (hpos_nn 0).trans_le h0
    · have hle : arrival unifWaitNN (i.1 + 1) u ≤ arrival unifWaitNN (unifCount t u) u :=
        monotone_arrival unifWaitNN u (Nat.succ_le_of_lt i.2)
      have hcnt : arrival unifWaitNN (unifCount t u) u ≤ t := arrival_renewalCountNat_le ht t
      exact_mod_cast hle.trans hcnt
  · rw [unifRings, List.map_ofFn, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact_mod_cast hstrict hij

/-- Index involution reversing `< m` and fixing `≥ m`. -/
private def reversePrefixEquiv (m : ℕ) : Equiv.Perm ℕ where
  toFun k := if k < m then m - 1 - k else k
  invFun k := if k < m then m - 1 - k else k
  left_inv k := by
    by_cases hk : k < m
    · have h1 : m - 1 - k < m := by omega
      simp [hk, h1]; omega
    · simp [hk]
  right_inv k := by
    by_cases hk : k < m
    · have h1 : m - 1 - k < m := by omega
      simp [hk, h1]; omega
    · simp [hk]

/-- Time-reversal of the first `unifCount t u` marks in `[0, t]`, preserving all ring times. -/
noncomputable def reverseAtTime {V : Type*} (t : ℝ≥0) (u : UnifSample V) : UnifSample V :=
  fun k ↦ ((u k).1, (u (reversePrefixEquiv (unifCount t u) k)).2)

/-- `reverseAtTime t` preserves `unifTimes`. -/
@[simp]
theorem unifTimes_reverseAtTime {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifTimes (reverseAtTime t u) = unifTimes u := by
  unfold unifTimes reverseAtTime; rfl

/-- `reverseAtTime t` preserves `unifWaitNN k`. -/
theorem unifWaitNN_reverseAtTime {V : Type*} (t : ℝ≥0) (k : ℕ) (u : UnifSample V) :
    unifWaitNN k (reverseAtTime t u) = unifWaitNN k u := by
  unfold unifWaitNN reverseAtTime; rfl

/-- `reverseAtTime t` preserves `unifCount t`. -/
@[simp]
theorem unifCount_reverseAtTime {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifCount t (reverseAtTime t u) = unifCount t u := by
  have harr : ∀ n, arrival unifWaitNN n (reverseAtTime t u) = arrival unifWaitNN n u := fun n ↦ by
    simp only [arrival_def, unifWaitNN_reverseAtTime]
  have hfun : (fun n ↦ arrival unifWaitNN n (reverseAtTime t u)) = fun n ↦ arrival unifWaitNN n u :=
    funext harr
  unfold unifCount
  rw [renewalCountNat_def, renewalCountNat_def, renewalCount_def, renewalCount_def]
  simp only [harr]
  rw [hfun]

/-- `reverseAtTime t` reverses `unifMarkList t`. -/
theorem unifMarkList_reverseAtTime {V : Type*} (t : ℝ≥0) (u : UnifSample V) :
    unifMarkList t (reverseAtTime t u) = (unifMarkList t u).reverse := by
  refine List.ext_getElem (by simp [unifMarkList]) fun i hi1 hi2 ↦ ?_
  simp only [unifMarkList, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn,
    unifCount_reverseAtTime, reverseAtTime, reversePrefixEquiv, Equiv.coe_fn_mk]
  have hi : i < unifCount t u := by simpa [unifMarkList] using hi1
  simp [hi]

/-- Measurability of `reverseAtTime t`. -/
theorem measurable_reverseAtTime {V : Type*} [MeasurableSpace V] (t : ℝ≥0) :
    Measurable (reverseAtTime (V := V) t) := by
  refine measurable_pi_iff.mpr fun k ↦ (measurable_fst.comp (measurable_pi_apply k)).prodMk ?_
  have hms : Measurable fun (u : UnifSample V) j ↦ (u j).2 :=
    measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have hidx : Measurable fun u : UnifSample V ↦ reversePrefixEquiv (unifCount t u) k :=
    (Measurable.of_discrete (f := fun m ↦ reversePrefixEquiv m k)).comp (measurable_unifCount t)
  exact hms.eval_index hidx

/-- **Time-reversal symmetry**: `reverseAtTime t` preserves `unifClockMeasure V`. -/
theorem measurePreserving_reverseAtTime (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] (t : ℝ≥0) :
    MeasurePreserving (reverseAtTime (V := V) t) (unifClockMeasure V) (unifClockMeasure V) where
  measurable := measurable_reverseAtTime t
  map_eq := by
    let _ := isProbabilityMeasure_unifTimeMeasure V
    let e := unifToProdEquiv V
    let cnt (ts : ℕ → ℝ) : ℕ := renewalCountNat (fun n w ↦ Real.toNNReal (w n)) t ts
    let R : (ℕ → ℝ) × (ℕ → V) → (ℕ → ℝ) × (ℕ → V) := fun ⟨ts, ms⟩ ↦
      (ts, fun k ↦ ms (reversePrefixEquiv (cnt ts) k))
    have hcnt_eq : ∀ p : (ℕ → ℝ) × (ℕ → V),
        unifCount t (e.symm p) = cnt p.1 := fun ⟨ts, ms⟩ ↦ by
      have harr : ∀ n, arrival unifWaitNN n (e.symm (ts, ms)) =
          arrival (fun n w ↦ Real.toNNReal (w n)) n ts := fun n ↦ by
        simp [arrival_def, unifWaitNN, e]
      have hfun : (fun n ↦ arrival unifWaitNN n (e.symm (ts, ms))) =
          fun n ↦ arrival (fun n w ↦ Real.toNNReal (w n)) n ts := funext harr
      unfold unifCount
      dsimp only [cnt]
      rw [renewalCountNat_def, renewalCountNat_def, renewalCount_def, renewalCount_def]
      simp only [harr]
      rw [hfun]
    have hR_eq : ⇑e ∘ reverseAtTime t ∘ ⇑e.symm = R := by
      funext ⟨ts, ms⟩
      refine Prod.ext rfl (funext fun k ↦ ?_)
      simp [e, reverseAtTime, unifMarks, R, hcnt_eq]
    have hR_meas : Measurable R := by
      have hm1 := (measurable_reverseAtTime (V := V) t).comp e.symm.measurable
      rw [← hR_eq]
      exact e.measurable.comp hm1
    have hR_mp : MeasurePreserving R
        ((unifTimeMeasure V).prod (unifMarkMeasure V))
        ((unifTimeMeasure V).prod (unifMarkMeasure V)) := by
      refine ⟨hR_meas, ?_⟩
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hR_meas (hA.prod hB), Measure.prod_apply (hR_meas (hA.prod hB))]
      have hsec : ∀ ts : ℕ → ℝ,
          (unifMarkMeasure V) (Prod.mk ts ⁻¹' (R ⁻¹' (A ×ˢ B))) =
            A.indicator 1 ts * (unifMarkMeasure V) B := fun ts ↦ by
        by_cases hts : ts ∈ A
        · simp only [Set.indicator_of_mem hts, Pi.one_apply, one_mul]
          let perm : (ℕ → V) → (ℕ → V) := fun ms k ↦ ms (reversePrefixEquiv (cnt ts) k)
          have hperm_mp : MeasurePreserving perm (unifMarkMeasure V) (unifMarkMeasure V) := by
            refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _, ?_⟩
            rw [unifMarkMeasure]
            exact Measure.map_infinitePi_infinitePi_of_inj (reversePrefixEquiv (cnt ts)).injective
          have hpre : Prod.mk ts ⁻¹' (R ⁻¹' (A ×ˢ B)) = perm ⁻¹' B := by
            ext ms; simp [R, perm, hts]
          rw [hpre, ← Measure.map_apply hperm_mp.measurable hB, hperm_mp.map_eq]
        · simp only [Set.indicator_of_notMem hts, zero_mul]
          have he : Prod.mk ts ⁻¹' (R ⁻¹' (A ×ˢ B)) = ∅ := by ext ms; simp [R, hts]
          rw [he, measure_empty]
      simp_rw [hsec, lintegral_mul_const _ (measurable_one.indicator hA),
        lintegral_indicator_one hA]
    have hcomp_symm : reverseAtTime t ∘ ⇑e.symm = ⇑e.symm ∘ R := by
      funext ⟨ts, ms⟩
      have h1 := congrArg (fun f ↦ e.symm (f (ts, ms))) hR_eq
      simpa [Function.comp_apply] using h1
    calc (unifClockMeasure V).map (reverseAtTime t)
        = ((((unifTimeMeasure V).prod (unifMarkMeasure V)).map ⇑e.symm).map
            (reverseAtTime t)) := by
          rw [(measurePreserving_prodToUnif V).map_eq]
      _ = (((unifTimeMeasure V).prod (unifMarkMeasure V)).map (reverseAtTime t ∘ ⇑e.symm)) :=
          Measure.map_map (measurable_reverseAtTime t) e.symm.measurable
      _ = (((unifTimeMeasure V).prod (unifMarkMeasure V)).map (⇑e.symm ∘ R)) := by
          rw [hcomp_symm]
      _ = ((((unifTimeMeasure V).prod (unifMarkMeasure V)).map R).map ⇑e.symm) :=
          (Measure.map_map e.symm.measurable hR_meas).symm
      _ = ((unifTimeMeasure V).prod (unifMarkMeasure V)).map ⇑e.symm := by rw [hR_mp.map_eq]
      _ = unifClockMeasure V := (measurePreserving_prodToUnif V).map_eq

/-- For every set `S : Set (List V)`, `{u | unifMarkList t u ∈ S}` is measurable in
`UnifSample V`. -/
theorem measurableSet_comp_unifMarkList {V : Type*} [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (t : ℝ≥0) (S : Set (List V)) :
    MeasurableSet {u : UnifSample V | unifMarkList t u ∈ S} := by
  have heq : {u : UnifSample V | unifMarkList t u ∈ S} =
      ⋃ m : ℕ, {u | unifCount t u = m} ∩
        {u | List.ofFn (fun i : Fin m ↦ (u i.1).2) ∈ S} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hu
      refine ⟨unifCount t u, rfl, ?_⟩
      simpa [unifMarkList] using hu
    · rintro ⟨m, rfl, hu⟩
      simpa [unifMarkList] using hu
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ ?_
  refine ((measurable_unifCount t) (measurableSet_singleton m)).inter ?_
  have hm' : Measurable fun (u : UnifSample V) (i : Fin m) ↦ (u i.1).2 :=
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i.1)
  change MeasurableSet ((fun (u : UnifSample V) (i : Fin m) ↦ (u i.1).2) ⁻¹'
    {v : Fin m → V | List.ofFn v ∈ S})
  exact hm' (Set.Finite.measurableSet (Set.toFinite _))

/-- Under `unifClockMeasure V`, `(unifMarkList t u).reverse ∈ S` has the exact same probability as
`unifMarkList t u ∈ S`. -/
theorem measure_unifMarkList_reverse_eq (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (t : ℝ≥0) (S : Set (List V)) :
    unifClockMeasure V {u | (unifMarkList t u).reverse ∈ S} =
      unifClockMeasure V {u | unifMarkList t u ∈ S} := by
  have hpre : reverseAtTime t ⁻¹' {u : UnifSample V | unifMarkList t u ∈ S} =
      {u : UnifSample V | (unifMarkList t u).reverse ∈ S} := by
    ext u
    simp [unifMarkList_reverseAtTime]
  rw [← hpre]
  exact (measurePreserving_reverseAtTime V t).measure_preimage
    (measurableSet_comp_unifMarkList t S).nullMeasurableSet

end UniformMarked

end Papers.arxiv_2609_24056
