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

public import Papers.arxiv_2609_24056.ClockStep

import PaperLib.Probability.ContactProcessPhaseTransition.PoissonMerge
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Competing-Exponential Clock Merging from Site Clocks to Uniform Marked Clocks

This module proves the exact single-step and multi-step competing-exponential pushforward theorems
from independent unit-rate site Poisson clocks `SiteClockSample V` on a finite nonempty vertex
type `V` to the rate-`|V|` uniform marked Poisson process `UnifSample V`:

* `measurePreserving_latStep`: exact `|V|`-ary competing-exponential theorem showing that
  `latStep` pushes `siteClockMeasure V` to `(unifStepMeasure V |V|).prod (siteClockMeasure V)`.
* `measurePreserving_latToUnif`: iterating `latStep` pushes `siteClockMeasure V` to
  `unifClockMeasure V`.

## Main declarations

* `Papers.«arxiv-2609.24056».measurePreserving_latStep`
* `Papers.«arxiv-2609.24056».measurePreserving_latToUnif`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Equivalence between independent rate-1 site Poisson clocks on finite `Λ ⊂ ℤ^d` and a rate-`|Λ|`
  marked Poisson process with i.i.d. uniform site marks (L30–35, L85–107, L189–197).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_24056

/-! ### Exact competing-exponential pushforward theorems -/

section CompetingExpPushforward

private theorem measurePreserving_glueSiteClock_partial {V : Type*} [Fintype V] [DecidableEq V]
    (x₀ : V) :
    MeasurePreserving
      (fun p : ({y : V // y ≠ x₀} → ℝ) × SiteClockSample V ↦ fun x ↦
        if h : x = x₀ then p.2 x₀ else consStream (p.1 ⟨x, h⟩, p.2 x))
      ((Measure.pi fun _ : {y : V // y ≠ x₀} ↦ expMeasure 1).prod (siteClockMeasure V))
      (siteClockMeasure V) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let W := {y : V // y ≠ x₀}
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℕ → ℝ) (fun y ↦ y = x₀)
  have h1 : MeasurePreserving eSplit (siteClockMeasure V)
      ((Measure.pi fun _ : {y : V // y = x₀} ↦ poissonStreamMeasure).prod
        (siteClockMeasure W)) := by
    rw [siteClockMeasure_eq_pi, siteClockMeasure_eq_pi]
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : V ↦ poissonStreamMeasure) (fun y ↦ y = x₀)
  let _ : Unique {y : V // y = x₀} := ⟨⟨⟨x₀, rfl⟩⟩, fun y ↦ Subtype.ext y.2⟩
  let eUniq := MeasurableEquiv.funUnique {y : V // y = x₀} (ℕ → ℝ)
  let eAll := eSplit.trans (eUniq.prodCongr (MeasurableEquiv.refl _))
  have h2 : MeasurePreserving (eUniq.prodCongr (MeasurableEquiv.refl (SiteClockSample W)))
      ((Measure.pi fun _ : {y : V // y = x₀} ↦ poissonStreamMeasure).prod (siteClockMeasure W))
      (poissonStreamMeasure.prod (siteClockMeasure W)) :=
    (measurePreserving_funUnique poissonStreamMeasure {y : V // y = x₀}).prod
      (MeasurePreserving.id _)
  have heAll : MeasurePreserving eAll (siteClockMeasure V)
      (poissonStreamMeasure.prod (siteClockMeasure W)) := h2.comp h1
  let reord : (W → ℝ) × ((ℕ → ℝ) × SiteClockSample W) →
      (ℕ → ℝ) × ((W → ℝ) × SiteClockSample W) := fun ⟨s, w₀, v'⟩ ↦ (w₀, (s, v'))
  have hreord_meas : Measurable reord :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hreord_mp : MeasurePreserving reord
      ((Measure.pi fun _ : W ↦ expMeasure 1).prod (poissonStreamMeasure.prod (siteClockMeasure W)))
      (poissonStreamMeasure.prod
        ((Measure.pi fun _ : W ↦ expMeasure 1).prod (siteClockMeasure W))) := by
    refine ⟨hreord_meas, ?_⟩
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hreord_meas (hA.prod hB), Measure.prod_apply (hreord_meas (hA.prod hB))]
    have hsec : ∀ s : W → ℝ,
        (poissonStreamMeasure.prod (siteClockMeasure W))
          (Prod.mk s ⁻¹' (reord ⁻¹' (A ×ˢ B))) =
        poissonStreamMeasure A * (siteClockMeasure W) (Prod.mk s ⁻¹' B) := fun s ↦ by
      rw [Measure.prod_apply (measurable_prodMk_left (hreord_meas (hA.prod hB)))]
      have hsec' : ∀ w₀ : ℕ → ℝ,
          (siteClockMeasure W) (Prod.mk w₀ ⁻¹' (Prod.mk s ⁻¹' (reord ⁻¹' (A ×ˢ B)))) =
            A.indicator 1 w₀ * (siteClockMeasure W) (Prod.mk s ⁻¹' B) := fun w₀ ↦ by
        by_cases hw0 : w₀ ∈ A
        · simp only [Set.indicator_of_mem hw0, Pi.one_apply, one_mul]
          congr 1; ext v'; simp [reord, hw0]
        · simp only [Set.indicator_of_notMem hw0, zero_mul]
          have he : Prod.mk w₀ ⁻¹' (Prod.mk s ⁻¹' (reord ⁻¹' (A ×ˢ B))) = ∅ := by
            ext v'; simp [reord, hw0]
          rw [he, measure_empty]
      simp_rw [hsec', lintegral_mul_const _ (measurable_one.indicator hA),
        lintegral_indicator_one hA]
    simp_rw [hsec, lintegral_const_mul _ (measurable_measure_prodMk_left hB),
      ← Measure.prod_apply hB]
  have hcons : MeasurePreserving (Prod.map (id : (ℕ → ℝ) → ℕ → ℝ) (consSiteClock (V := W)))
      (poissonStreamMeasure.prod
        ((Measure.pi fun _ : W ↦ expMeasure 1).prod (siteClockMeasure W)))
      (poissonStreamMeasure.prod (siteClockMeasure W)) :=
    (MeasurePreserving.id _).prod (measurePreserving_consSiteClock W)
  have htotal := heAll.symm.comp (hcons.comp (hreord_mp.comp ((MeasurePreserving.id _).prod heAll)))
  have hfun : ⇑eAll.symm ∘ Prod.map (id : (ℕ → ℝ) → ℕ → ℝ) (consSiteClock (V := W)) ∘
      reord ∘ Prod.map id ⇑eAll =
      fun p : (W → ℝ) × SiteClockSample V ↦ fun x ↦
        if h : x = x₀ then p.2 x₀ else consStream (p.1 ⟨x, h⟩, p.2 x) := by
    funext ⟨s, v⟩ x
    change eSplit.symm (fun _ ↦ v x₀, consSiteClock (s, fun y : W ↦ v y.1)) x = _
    by_cases hx : x = x₀
    · subst hx
      simp only [eSplit, ↓reduceDIte, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    · simp only [eSplit, hx, ↓reduceDIte, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      rw [consSiteClock_def]
  rwa [hfun] at htotal

private theorem card_ne_add_one {V : Type*} [Fintype V] [DecidableEq V] (x₀ : V) :
    (Fintype.card {y : V // y ≠ x₀} : ℝ) + 1 = (Fintype.card V : ℝ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have h := Fintype.card_subtype_compl (fun y : V ↦ y = x₀)
  change Fintype.card {y : V // y ≠ x₀} = Fintype.card V - Fintype.card {y : V // y = x₀} at h
  have h1 : Fintype.card {y : V // y = x₀} = 1 := by
    let _ : Unique {y : V // y = x₀} := ⟨⟨⟨x₀, rfl⟩⟩, fun y ↦ Subtype.ext y.2⟩
    exact Fintype.card_unique
  rw [h1] at h
  exact_mod_cast (show Fintype.card {y : V // y ≠ x₀} + 1 = Fintype.card V by omega)

private theorem ofReal_exp_neg_prod {W : Type*} [Fintype W] (s : W → ℝ) (t : ℝ) :
    ∏ y : W, ENNReal.ofReal (Real.exp (-(s y + t))) =
      ENNReal.ofReal (Real.exp (-((Fintype.card W : ℝ) * t))) *
        ∏ y : W, ENNReal.ofReal (Real.exp (-s y)) := by
  have hsplit : ∀ y : W, ENNReal.ofReal (Real.exp (-(s y + t))) =
      ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (Real.exp (-s y)) := fun y ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  generalize Fintype.card W = k
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ, ihk, Nat.cast_succ, add_mul, one_mul, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

private theorem measurable_prod_exp_neg_local (W : Type*) [Fintype W] :
    Measurable fun u : W → ℝ ↦ ∏ y : W, ENNReal.ofReal (Real.exp (-u y)) :=
  Finset.measurable_prod Finset.univ fun y _ ↦ ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_neg.comp (measurable_pi_apply y)))

private theorem lintegral_pi_shift_exp (W : Type*) [Fintype W] (t : ℝ) (ht : 0 < t)
    {ψ : (W → ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ u' in {u' : W → ℝ | ∀ y : W, 0 < u' y},
        (∏ y : W, ENNReal.ofReal (Real.exp (-u' y))) *
          (if ∀ y : W, t < u' y then ψ (fun y ↦ u' y - t) else 0)
        ∂(Measure.pi fun _ : W ↦ volume) =
      ENNReal.ofReal (Real.exp (-((Fintype.card W : ℝ) * t))) *
        ∫⁻ s : W → ℝ, ψ s ∂(Measure.pi fun _ : W ↦ expMeasure 1) := by
  have hgt_W : MeasurableSet {u' : W → ℝ | ∀ y : W, t < u' y} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y ↦ measurableSet_lt measurable_const (measurable_pi_apply y)
  have hsub_ind :
      {u' : W → ℝ | ∀ y : W, 0 < u' y}.indicator
        (fun u' ↦ (∏ y : W, ENNReal.ofReal (Real.exp (-u' y))) *
          if ∀ y : W, t < u' y then ψ (fun y ↦ u' y - t) else 0) =
      fun u' ↦ if ∀ y : W, t < u' y then
        (∏ y : W, ENNReal.ofReal (Real.exp (-u' y))) * ψ (fun y ↦ u' y - t) else 0 := by
    ext u'
    by_cases hu' : ∀ y : W, t < u' y
    · rw [Set.indicator_of_mem (show u' ∈ _ from fun y ↦ ht.trans (hu' y)), ite_eq_left hu',
        ite_eq_left hu']
    · rw [ite_eq_right hu']
      by_cases h0 : ∀ y : W, 0 < u' y
      · rw [Set.indicator_of_mem (show u' ∈ _ from h0), ite_eq_right hu', mul_zero]
      · rw [Set.indicator_of_notMem (show u' ∉ _ from h0)]
  let G : (W → ℝ) → ℝ≥0∞ := fun u' ↦
    if ∀ y : W, t < u' y then
      (∏ y : W, ENNReal.ofReal (Real.exp (-u' y))) * ψ (fun y ↦ u' y - t) else 0
  rw [← lintegral_indicator (measurableSet_all_pos W), hsub_ind]
  let trans : (W → ℝ) ≃ᵐ (W → ℝ) :=
    MeasurableEquiv.arrowCongr' (Equiv.refl W) (MeasurableEquiv.addRight t)
  have htrans_mp : MeasurePreserving trans (Measure.pi fun _ : W ↦ (volume : Measure ℝ))
      (Measure.pi fun _ : W ↦ volume) :=
    volume_preserving_arrowCongr' (Equiv.refl W) (MeasurableEquiv.addRight t)
      (measurePreserving_add_right volume t)
  change ∫⁻ u' : W → ℝ, G u' ∂(Measure.pi fun _ : W ↦ volume) = _
  rw [← htrans_mp.lintegral_comp_emb trans.measurableEmbedding G]
  have htrans_apply : ∀ s : W → ℝ, ∀ y : W, trans s y = s y + t := fun _ _ ↦ rfl
  have htrans_eq : (fun s : W → ℝ ↦ G (trans s)) =
      fun s : W → ℝ ↦ ENNReal.ofReal (Real.exp (-((Fintype.card W : ℝ) * t))) *
        {s : W → ℝ | ∀ y : W, 0 < s y}.indicator
          (fun s ↦ (∏ y : W, ENNReal.ofReal (Real.exp (-s y))) * ψ s) s := by
    funext s
    simp only [G, htrans_apply, add_sub_cancel_right]
    have hiff_s : (∀ y : W, t < s y + t) ↔ ∀ y : W, 0 < s y :=
      forall_congr' fun y ↦ by constructor <;> intro h <;> linarith
    by_cases hs : ∀ y : W, 0 < s y
    · rw [ite_eq_left (hiff_s.mpr hs), Set.indicator_of_mem (show s ∈ _ from hs),
        ofReal_exp_neg_prod, mul_assoc]
    · rw [ite_eq_right (mt hiff_s.mp hs), Set.indicator_of_notMem (show s ∉ _ from hs), mul_zero]
  have hm_ind : Measurable fun s : W → ℝ ↦
      {s : W → ℝ | ∀ y : W, 0 < s y}.indicator
        (fun s ↦ (∏ y : W, ENNReal.ofReal (Real.exp (-s y))) * ψ s) s :=
    ((measurable_prod_exp_neg_local W).mul hψ).indicator (measurableSet_all_pos W)
  rw [htrans_eq, lintegral_const_mul _ hm_ind,
    lintegral_indicator (measurableSet_all_pos W), ← lintegral_pi_expMeasure_one W hψ]

private theorem measurable_expPDF_local (r : ℝ) : Measurable (exponentialPDF r) := by
  have heq : exponentialPDF r =
      fun x ↦ ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-(r * x)) else 0) :=
    funext fun x ↦ exponentialPDF_eq r x
  rw [heq]
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_neg.comp (measurable_const.mul measurable_id)))) measurable_const)

private theorem unifStepMeasure_prod_apply (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {A : Set (ℝ × V)} (hA : MeasurableSet A) {B : Set (SiteClockSample V)} :
    ((unifStepMeasure V (Fintype.card V : ℝ)).prod (siteClockMeasure V)) (A ×ˢ B) =
      (∑ x₀ : V, ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-((Fintype.card V : ℝ) * t))) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x₀)) * (siteClockMeasure V) B := by
  classical
  let d : ℝ := (Fintype.card V : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  rw [Measure.prod_prod, unifStepMeasure_def, Measure.prod_apply hA]
  congr 1
  have hsecA : ∀ t : ℝ, (PMF.uniformFintype V).toMeasure (Prod.mk t ⁻¹' A) =
      ∑ x₀ : V, A.indicator (fun _ ↦ (Fintype.card V : ℝ≥0∞)⁻¹) (t, x₀) := fun t ↦ by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    by_cases ht : (t, x₀) ∈ A
    · rw [Set.indicator_of_mem (show x₀ ∈ Prod.mk t ⁻¹' A from ht), Set.indicator_of_mem ht,
        PMF.uniformFintype_apply]
    · rw [Set.indicator_of_notMem (show x₀ ∉ Prod.mk t ⁻¹' A from ht),
        Set.indicator_of_notMem ht]
  have hmeas_ind : ∀ x₀ : V, Measurable fun t : ℝ ↦
      A.indicator (fun _ ↦ (Fintype.card V : ℝ≥0∞)⁻¹) (t, x₀) := fun x₀ ↦
    measurable_const.indicator ((measurable_id.prodMk measurable_const) hA)
  simp_rw [hsecA]
  rw [lintegral_finsetSum Finset.univ fun x₀ _ ↦ hmeas_ind x₀]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [expMeasure_eq_withDensity_restrict_Ioi d,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_expPDF_local d) (hmeas_ind x₀)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Set.mem_Ioi] at ht
  simp only [Pi.mul_apply, exponentialPDF_eq, ht.le, ↓reduceIte]
  have hcard_inv : (Fintype.card V : ℝ≥0∞)⁻¹ = ENNReal.ofReal d⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast]
  by_cases hA_mem : (t, x₀) ∈ A
  · rw [Set.indicator_of_mem hA_mem, Set.indicator_of_mem hA_mem, mul_one, hcard_inv,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [d]
    rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
  · simp only [Set.indicator_of_notMem hA_mem, mul_zero]

/-- **Exact `|V|`-ary competing-exponential theorem**: `latStep` pushes `siteClockMeasure V` to
`(unifStepMeasure V |V|).prod (siteClockMeasure V)`. -/
theorem measurePreserving_latStep (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    MeasurePreserving (latStep (V := V))
      (siteClockMeasure V)
      ((unifStepMeasure V (Fintype.card V : ℝ)).prod (siteClockMeasure V)) where
  measurable := measurable_latStep
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let _ := isProbabilityMeasure_unifStepMeasure V (Nat.cast_pos.mpr (Fintype.card_pos (α := V)))
    let d : ℝ := (Fintype.card V : ℝ)
    let μU : Measure (V → ℝ) := Measure.pi fun _ : V ↦ expMeasure 1
    let μV : Measure (SiteClockSample V) := siteClockMeasure V
    let stepSplit : (V → ℝ) × SiteClockSample V → (ℝ × V) × SiteClockSample V := fun ⟨u, v⟩ ↦
      let x₀ := firstSite V (consSiteClock (u, v))
      let t₁ := max (u x₀) 0
      ((t₁, x₀), fun x ↦ if x = x₀ then v x₀ else consStream (max (u x) 0 - t₁, v x))
    have hcomp : latStep (V := V) = stepSplit ∘ splitSiteClock := by
      funext ω
      dsimp only [Function.comp_apply, stepSplit]
      rw [consSiteClock_splitSiteClock, latStep_def, splitSiteClock_def]
    have hstep_meas : Measurable stepSplit := by
      have hcomp' : stepSplit = latStep (V := V) ∘ consSiteClock := by
        funext ⟨u, v⟩
        dsimp only [Function.comp_apply, stepSplit]
        rw [latStep_def, consSiteClock_apply_zero]
        refine Prod.ext rfl (funext fun x ↦ ?_)
        by_cases hx : x = firstSite V (consSiteClock (u, v))
        · simp only [hx, ↓reduceIte, consSiteClock_apply_succ]
        · simp only [hx, ↓reduceIte, consSiteClock_apply_zero, consSiteClock_apply_succ]
      rw [hcomp']; exact measurable_latStep.comp measurable_consSiteClock
    rw [hcomp, ← Measure.map_map hstep_meas measurable_splitSiteClock,
      (measurePreserving_splitSiteClock V).map_eq]
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply hstep_meas (MeasurableSet.prod hA hB),
      Measure.prod_apply (hstep_meas (MeasurableSet.prod hA hB))]
    let g : (V → ℝ) → ℝ≥0∞ := fun u ↦ μV (Prod.mk u ⁻¹' (stepSplit ⁻¹' (A ×ˢ B)))
    have hg_meas : Measurable g :=
      measurable_measure_prodMk_left (hstep_meas (MeasurableSet.prod hA hB))
    let U_win (x₀ : V) : Set (V → ℝ) :=
      {u : V → ℝ | (∀ x : V, 0 < u x) ∧ ∀ y : V, y ≠ x₀ → u x₀ < u y}
    have hU_meas : ∀ x₀ : V, MeasurableSet (U_win x₀) := fun x₀ ↦ by
      rw [show U_win x₀ = {u : V → ℝ | ∀ x : V, 0 < u x} ∩
          {u : V → ℝ | ∀ y : V, y ≠ x₀ → u x₀ < u y} from rfl]
      refine (measurableSet_all_pos V).inter ?_
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun y ↦ ?_
      by_cases h : y = x₀
      · subst h
        have htriv : {u : V → ℝ | y ≠ y → u y < u y} = Set.univ := by ext u; simp
        rw [htriv]
        exact MeasurableSet.univ
      · have heq : {u : V → ℝ | y ≠ x₀ → u x₀ < u y} = {u : V → ℝ | u x₀ < u y} := by
          ext u; simp [h]
        rw [heq]
        exact measurableSet_lt (measurable_pi_apply x₀) (measurable_pi_apply y)
    have hU_disj : Pairwise fun x₀ x₁ ↦ Disjoint (U_win x₀) (U_win x₁) := by
      intro x₀ x₁ hne; rw [Set.disjoint_left]; intro u h0 h1
      linarith [h0.2 x₁ hne.symm, h1.2 x₀ hne]
    have hae_union : ∀ᵐ u ∂μU, u ∈ ⋃ x₀ : V, U_win x₀ := by
      filter_upwards [ae_good_pi_expMeasure_one V] with u ⟨hpos, hne⟩
      obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
      exact Set.mem_iUnion.mpr ⟨x₀, hpos, fun y hy ↦
        lt_of_le_of_ne (hx₀ y (Finset.mem_univ y)) (hne x₀ y hy.symm)⟩
    have hlhs_split : ∫⁻ u, g u ∂μU = ∑ x₀ : V, ∫⁻ u in U_win x₀, g u ∂μU := by
      have hind_ae : g =ᵐ[μU] (⋃ x₀ : V, U_win x₀).indicator g :=
        hae_union.mono fun u hu ↦ (Set.indicator_of_mem hu g).symm
      rw [lintegral_congr_ae hind_ae, lintegral_indicator (MeasurableSet.iUnion hU_meas),
        lintegral_iUnion hU_meas hU_disj, tsum_fintype]
    have hwin_eq : ∀ x₀ : V, ∫⁻ u in U_win x₀, g u ∂μU =
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(d * t))) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x₀)) * μV B := fun x₀ ↦ by
      classical
      let W := {y : V // y ≠ x₀}
      let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun y ↦ y = x₀)
      have hΦ_exp' : MeasurePreserving eSplit μU
          ((Measure.pi fun _ : {y : V // y = x₀} ↦ expMeasure 1).prod
            (Measure.pi fun _ : W ↦ expMeasure 1)) := by
        convert measurePreserving_piEquivPiSubtypeProd
          (fun _ : V ↦ expMeasure 1) (fun y ↦ y = x₀)
      let _ : Unique {y : V // y = x₀} := ⟨⟨⟨x₀, rfl⟩⟩, fun y ↦ Subtype.ext y.2⟩
      let eUniq := MeasurableEquiv.funUnique {y : V // y = x₀} ℝ
      let Φ : (V → ℝ) ≃ᵐ ℝ × (W → ℝ) := eSplit.trans (eUniq.prodCongr (MeasurableEquiv.refl _))
      have hΦ_exp : MeasurePreserving Φ μU
          ((expMeasure 1).prod (Measure.pi fun _ : W ↦ expMeasure 1)) := by
        have h_u := (measurePreserving_funUnique (expMeasure 1) {y : V // y = x₀}).prod
          (MeasurePreserving.id (Measure.pi fun _ : W ↦ expMeasure 1))
        convert h_u.comp hΦ_exp'
        exact funext fun _ ↦ rfl
      have hΦ_symm : ∀ (t : ℝ) (u' : W → ℝ) (y : V),
          Φ.symm (t, u') y = if h : y = x₀ then t else u' ⟨y, h⟩ := fun t u' y ↦ by
        change eSplit.symm (eUniq.symm t, u') y = _
        rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        dsimp only
        by_cases hy : y = x₀
        · rw [dite_eq_left hy, dite_eq_left hy]; rfl
        · rw [dite_eq_right hy, dite_eq_right hy]
      have hΦ_mem : ∀ (t : ℝ) (u' : W → ℝ),
          Φ.symm (t, u') ∈ U_win x₀ ↔ 0 < t ∧ ∀ y : W, t < u' y := fun t u' ↦ by
        refine ⟨fun ⟨hp, hl⟩ ↦ ⟨by simpa [hΦ_symm] using hp x₀,
            fun y ↦ by simpa [hΦ_symm, y.2] using hl y.1 y.2⟩,
          fun ⟨ht, hu'⟩ ↦ ⟨fun y ↦ ?_, fun y hy ↦ by simpa [hΦ_symm, hy] using hu' ⟨y, hy⟩⟩⟩
        by_cases hy : y = x₀
        · subst hy; simpa [hΦ_symm] using ht
        · simpa [hΦ_symm, hy] using ht.trans (hu' ⟨y, hy⟩)
      let ψ : (W → ℝ) → ℝ≥0∞ := fun s ↦ μV {v | (fun x ↦ if h : x = x₀ then v x₀
        else consStream (s ⟨x, h⟩, v x)) ∈ B}
      have hψ_meas : Measurable ψ := by
        let fψ : (W → ℝ) × SiteClockSample V → SiteClockSample V := fun p x ↦
          if h : x = x₀ then p.2 x₀ else consStream (p.1 ⟨x, h⟩, p.2 x)
        have hfψ : Measurable fψ := measurable_pi_iff.mpr fun x ↦ by
          by_cases hx : x = x₀
          · subst hx; simp only [fψ, ↓reduceDIte]; exact (measurable_pi_apply x).comp measurable_snd
          · simp only [fψ, hx, ↓reduceDIte]
            exact measurable_consStream.comp
              (((measurable_pi_apply (⟨x, hx⟩ : W)).comp measurable_fst).prodMk
                ((measurable_pi_apply x).comp measurable_snd))
        exact measurable_measure_prodMk_left (hfψ hB)
      have hg_Φ : ∀ (t : ℝ) (u' : W → ℝ), 0 < t → (∀ y : W, t < u' y) →
          g (Φ.symm (t, u')) = if (t, x₀) ∈ A then ψ (fun y ↦ u' y - t) else 0 :=
        fun t u' ht hu' ↦ by
          have hfs : ∀ v : SiteClockSample V,
              firstSite V (consSiteClock (Φ.symm (t, u'), v)) = x₀ := fun v ↦
            firstSite_eq_of_strict_min fun y hy ↦ by
              have h1 : consSiteClock (Φ.symm (t, u'), v) x₀ 0 = t := by
                rw [consSiteClock_apply_zero, hΦ_symm, dite_eq_left rfl]
              have h2 : consSiteClock (Φ.symm (t, u'), v) y 0 = u' ⟨y, hy⟩ := by
                rw [consSiteClock_apply_zero, hΦ_symm, dite_eq_right hy]
              rw [h1, h2, max_eq_left ht.le, max_eq_left (ht.trans (hu' ⟨y, hy⟩)).le]
              exact hu' ⟨y, hy⟩
          dsimp only [g, ψ]
          by_cases hA_mem : (t, x₀) ∈ A
          · simp only [hA_mem, ↓reduceIte]
            congr 1; ext v
            have hx0 : Φ.symm (t, u') x₀ = t := by rw [hΦ_symm, dite_eq_left rfl]
            simp only [Set.mem_preimage, stepSplit, hfs v, hx0, max_eq_left ht.le,
              Set.mem_prod, hA_mem, true_and, Set.mem_ofPred]
            constructor
            · intro h; convert h using 1; ext x k
              by_cases hx : x = x₀
              · subst hx; rw [dite_eq_left rfl, ite_eq_left rfl]
              · rw [dite_eq_right hx, ite_eq_right hx]
                cases k with
                | zero =>
                  change u' ⟨x, hx⟩ - t = max (Φ.symm (t, u') x) 0 - t
                  rw [hΦ_symm, dite_eq_right hx, max_eq_left (ht.trans (hu' ⟨x, hx⟩)).le]
                | succ k => rfl
            · intro h; convert h using 1; ext x k
              by_cases hx : x = x₀
              · subst hx; rw [ite_eq_left rfl, dite_eq_left rfl]
              · rw [ite_eq_right hx, dite_eq_right hx]
                cases k with
                | zero =>
                  change max (Φ.symm (t, u') x) 0 - t = u' ⟨x, hx⟩ - t
                  rw [hΦ_symm, dite_eq_right hx, max_eq_left (ht.trans (hu' ⟨x, hx⟩)).le]
                | succ k => rfl
          · simp only [hA_mem, ↓reduceIte]
            have hemp : Prod.mk (Φ.symm (t, u')) ⁻¹' (stepSplit ⁻¹' (A ×ˢ B)) = ∅ := by
              ext v; have hx0 : Φ.symm (t, u') x₀ = t := by rw [hΦ_symm, dite_eq_left rfl]
              simp [stepSplit, hfs v, hx0, max_eq_left ht.le, hA_mem]
            rw [hemp, measure_empty]
      let indG : (V → ℝ) → ℝ≥0∞ := (U_win x₀).indicator g
      have hindG_meas : Measurable indG := hg_meas.indicator (hU_meas x₀)
      have hm_uncurry_ind :
          Measurable (Function.uncurry fun (t : ℝ) (u' : W → ℝ) ↦ indG (Φ.symm (t, u'))) :=
        hindG_meas.comp Φ.symm.measurable
      rw [← lintegral_indicator (hU_meas x₀)]
      change ∫⁻ u, indG u ∂μU = _
      rw [← hΦ_exp.symm.lintegral_comp_emb Φ.symm.measurableEmbedding indG,
        lintegral_prod (fun z ↦ indG (Φ.symm z)) (hindG_meas.comp Φ.symm.measurable).aemeasurable,
        lintegral_expMeasure_one hm_uncurry_ind.lintegral_prod_right]
      have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-t)) *
            (∫⁻ u' : W → ℝ, (U_win x₀).indicator g (Φ.symm (t, u'))
              ∂(Measure.pi fun _ : W ↦ expMeasure 1)) =
          (ENNReal.ofReal (Real.exp (-(d * t))) *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x₀)) * μV B :=
        fun t ht ↦ by
          rw [Set.mem_Ioi] at ht
          have hmem_t : ∀ u' : W → ℝ, (U_win x₀).indicator g (Φ.symm (t, u')) =
              if ∀ y : W, t < u' y then g (Φ.symm (t, u')) else 0 := fun u' ↦ by
            by_cases hu' : ∀ y : W, t < u' y
            · rw [Set.indicator_of_mem (show Φ.symm (t, u') ∈ _ from (hΦ_mem t u').mpr ⟨ht, hu'⟩),
                ite_eq_left hu']
            · rw [Set.indicator_of_notMem (show Φ.symm (t, u') ∉ _ from
                  fun h ↦ hu' ((hΦ_mem t u').mp h).2), ite_eq_right hu']
          simp_rw [hmem_t]
          have hgt_W : MeasurableSet {u' : W → ℝ | ∀ y : W, t < u' y} := by
            rw [Set.ofPred_forall]
            exact MeasurableSet.iInter fun y ↦
              measurableSet_lt measurable_const (measurable_pi_apply y)
          have hm_u' : Measurable fun u' : W → ℝ ↦
              if ∀ y : W, t < u' y then g (Φ.symm (t, u')) else 0 :=
            Measurable.ite hgt_W
              (hg_meas.comp (Φ.symm.measurable.comp (measurable_const.prodMk measurable_id)))
              measurable_const
          rw [lintegral_pi_expMeasure_one W hm_u']
          by_cases hA_mem : (t, x₀) ∈ A
          · rw [Set.indicator_of_mem hA_mem, mul_one]
            have hcongr_u' : ∀ u' ∈ {u' : W → ℝ | ∀ y : W, 0 < u' y},
                (∏ y : W, ENNReal.ofReal (Real.exp (-u' y))) *
                  (if ∀ y : W, t < u' y then g (Φ.symm (t, u')) else 0) =
                (∏ y : W, ENNReal.ofReal (Real.exp (-u' y))) *
                  (if ∀ y : W, t < u' y then ψ (fun y ↦ u' y - t) else 0) := fun u' _ ↦ by
              by_cases hu' : ∀ y : W, t < u' y
              · rw [ite_eq_left hu', ite_eq_left hu', hg_Φ t u' ht hu', ite_eq_left hA_mem]
              · rw [ite_eq_right hu', ite_eq_right hu']
            rw [setLIntegral_congr_fun (measurableSet_all_pos W) hcongr_u',
              lintegral_pi_shift_exp W t ht hψ_meas]
            have hψ_int : ∫⁻ s : W → ℝ, ψ s ∂(Measure.pi fun _ : W ↦ expMeasure 1) = μV B := by
              have hglue := measurePreserving_glueSiteClock_partial x₀
              have hpre_m : MeasurableSet ((fun p : (W → ℝ) × SiteClockSample V ↦ fun x ↦
                  if h : x = x₀ then p.2 x₀ else consStream (p.1 ⟨x, h⟩, p.2 x)) ⁻¹' B) :=
                hglue.measurable hB
              have hsec_ψ : ∀ s : W → ℝ, ψ s = μV (Prod.mk s ⁻¹' ((fun p : (W → ℝ) ×
                  SiteClockSample V ↦ fun x ↦
                    if h : x = x₀ then p.2 x₀ else consStream (p.1 ⟨x, h⟩, p.2 x)) ⁻¹' B)) :=
                fun _ ↦ rfl
              simp_rw [hsec_ψ]
              rw [← Measure.prod_apply hpre_m, ← Measure.map_apply hglue.measurable hB,
                hglue.map_eq]
            rw [hψ_int, ← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            congr 2; dsimp only [d, W]; rw [← card_ne_add_one x₀]; ring
          · rw [Set.indicator_of_notMem hA_mem, mul_zero, zero_mul]
            have hz : ∫⁻ u' in {u' : W → ℝ | ∀ y : W, 0 < u' y},
                (∏ y : W, ENNReal.ofReal (Real.exp (-u' y))) *
                  (if ∀ y : W, t < u' y then g (Φ.symm (t, u')) else 0)
                ∂(Measure.pi fun _ : W ↦ volume) = 0 := by
              refine (lintegral_eq_zero_iff ((measurable_prod_exp_neg_local W).mul hm_u')).mpr
                (ae_of_all _ fun u' ↦ ?_)
              dsimp only [Pi.mul_apply, Pi.zero_apply]
              by_cases hu' : ∀ y : W, t < u' y
              · rw [ite_eq_left hu', hg_Φ t u' ht hu', ite_eq_right hA_mem, mul_zero]
              · rw [ite_eq_right hu', mul_zero]
            rw [hz, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t]
      have hm_t : Measurable fun t : ℝ ↦
          ENNReal.ofReal (Real.exp (-(d * t))) * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, x₀) :=
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_neg.comp (measurable_const_mul d)))).mul
          (measurable_const.indicator ((measurable_id.prodMk measurable_const) hA))
      rw [lintegral_mul_const _ hm_t]
    rw [hlhs_split]
    simp_rw [hwin_eq]
    rw [← Finset.sum_mul, ← Measure.prod_prod, unifStepMeasure_prod_apply V hA]

/-- **Multi-step competing-exponential theorem**: `latToUnif` pushes `siteClockMeasure V` to
`unifClockMeasure V`. -/
theorem measurePreserving_latToUnif (V : Type*) [Fintype V] [Nonempty V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    MeasurePreserving (latToUnif (V := V)) (siteClockMeasure V) (unifClockMeasure V) where
  measurable := measurable_latToUnif
  map_eq := by
    let P := siteClockMeasure V
    let E := unifStepMeasure V (Fintype.card V : ℝ)
    let _ : IsProbabilityMeasure E :=
      isProbabilityMeasure_unifStepMeasure V (Nat.cast_pos.mpr Fintype.card_pos)
    have hprefix : ∀ N : ℕ, MeasurePreserving
        (fun ω : SiteClockSample V ↦ (fun i : Fin N ↦ latToUnif ω i.1, latNext^[N] ω))
        P ((Measure.pi fun _ : Fin N ↦ E).prod P) := fun N ↦ by
      induction N with
      | zero =>
        dsimp only [Function.iterate_zero, id_eq]
        have hm0 : Measurable fun ω : SiteClockSample V ↦ (fun i : Fin 0 ↦ latToUnif ω i.1, ω) :=
          (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i).prodMk measurable_id
        refine ⟨hm0, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
        rw [Measure.map_apply hm0 (hA.prod hB)]
        by_cases h0 : (Fin.elim0 : Fin 0 → ℝ × V) ∈ A
        · have hA_univ : A = Set.univ := Set.eq_univ_of_forall fun f ↦
            (show f = Fin.elim0 from funext fun i ↦ Fin.elim0 i) ▸ h0
          rw [show (fun ω : SiteClockSample V ↦ (fun i : Fin 0 ↦ latToUnif ω i.1, ω)) ⁻¹'
              (A ×ˢ B) = B from by ext ω; simp [hA_univ], hA_univ, measure_univ, one_mul]
        · have hA_emp : A = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦ h0
            ((show f = Fin.elim0 from funext fun i ↦ Fin.elim0 i) ▸ hf)
          rw [hA_emp, Set.empty_prod, Set.preimage_empty, measure_empty, measure_empty, zero_mul]
      | succ N ih =>
        let extend : (Fin N → ℝ × V) × ((ℝ × V) × SiteClockSample V) →
            (Fin (N + 1) → ℝ × V) × SiteClockSample V := fun ⟨v, r, ω⟩ ↦ (Fin.snoc v r, ω)
        have hsnoc_meas : Measurable (fun q : (Fin N → ℝ × V) × (ℝ × V) ↦
            Fin.snoc (α := fun _ ↦ ℝ × V) q.1 q.2) :=
          measurable_pi_iff.mpr fun i ↦ Fin.lastCases
            (by simpa [Fin.snoc_last] using (measurable_snd :
              Measurable fun q : (Fin N → ℝ × V) × (ℝ × V) ↦ q.2))
            (fun j ↦ by
              have hm : Measurable fun q : (Fin N → ℝ × V) × (ℝ × V) ↦ q.1 j :=
                (measurable_pi_apply j).comp measurable_fst
              simpa only [Fin.snoc_castSucc] using hm)
            i
        have hsnoc_mp : MeasurePreserving
            (fun q : (Fin N → ℝ × V) × (ℝ × V) ↦ Fin.snoc (α := fun _ ↦ ℝ × V) q.1 q.2)
            ((Measure.pi fun _ : Fin N ↦ E).prod E) (Measure.pi fun _ : Fin (N + 1) ↦ E) := by
          refine ⟨hsnoc_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
          rw [Measure.map_apply hsnoc_meas (MeasurableSet.univ_pi hs)]
          have hpre : (fun q : (Fin N → ℝ × V) × (ℝ × V) ↦
                Fin.snoc (α := fun _ ↦ ℝ × V) q.1 q.2) ⁻¹' Set.univ.pi s =
              (Set.univ.pi fun j : Fin N ↦ s j.castSucc) ×ˢ s (Fin.last N) := by
            ext ⟨v, r⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ,
              forall_true_left, Set.mem_prod]
            exact ⟨fun h ↦ ⟨fun j ↦ by simpa [Fin.snoc_castSucc] using h j.castSucc,
                by simpa [Fin.snoc_last] using h (Fin.last N)⟩,
              fun ⟨hv, hr⟩ i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hr)
                (fun j ↦ by simpa [Fin.snoc_castSucc] using hv j) i⟩
          rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
        let assocL : (Fin N → ℝ × V) × ((ℝ × V) × SiteClockSample V) →
            ((Fin N → ℝ × V) × (ℝ × V)) × SiteClockSample V := fun x ↦ ((x.1, x.2.1), x.2.2)
        have hassoc_meas : Measurable assocL :=
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)
        have hassoc : MeasurePreserving assocL
            ((Measure.pi fun _ : Fin N ↦ E).prod (E.prod P))
            (((Measure.pi fun _ : Fin N ↦ E).prod E).prod P) := by
          refine ⟨hassoc_meas, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
          rw [Measure.map_apply hassoc_meas (hA.prod hB),
            Measure.prod_apply (hassoc_meas (hA.prod hB))]
          have hsec : ∀ v : Fin N → ℝ × V,
              (E.prod P) (Prod.mk v ⁻¹' (assocL ⁻¹' (A ×ˢ B))) = E (Prod.mk v ⁻¹' A) * P B :=
            fun v ↦ by
              rw [show Prod.mk v ⁻¹' (assocL ⁻¹' (A ×ˢ B)) = (Prod.mk v ⁻¹' A) ×ˢ B from by
                ext ⟨r, ω⟩; simp [assocL], Measure.prod_prod]
          simp_rw [hsec, lintegral_mul_const _ (measurable_measure_prodMk_left hA),
            ← Measure.prod_apply hA]
        have hext_mp : MeasurePreserving extend
            ((Measure.pi fun _ : Fin N ↦ E).prod (E.prod P))
            ((Measure.pi fun _ : Fin (N + 1) ↦ E).prod P) :=
          (hsnoc_mp.prod (MeasurePreserving.id P)).comp hassoc
        have hcomp : (fun ω : SiteClockSample V ↦
            (fun i : Fin (N + 1) ↦ latToUnif ω i.1, latNext^[N + 1] ω)) =
            extend ∘ Prod.map id (latStep (V := V)) ∘
              fun ω ↦ (fun i : Fin N ↦ latToUnif ω i.1, latNext^[N] ω) := by
          funext ω; simp only [Function.comp_apply, Prod.map_apply, id_eq, extend,
            Function.iterate_succ_apply']
          refine Prod.ext (funext fun i ↦ Fin.lastCases (by simp [Fin.snoc_last, latToUnif_def])
            (fun j ↦ by simp [Fin.snoc_castSucc]) i) (by rw [latNext_def])
        rw [hcomp]
        exact hext_mp.comp (((MeasurePreserving.id _).prod (measurePreserving_latStep V)).comp ih)
    rw [unifClockMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ E) fun s A hA ↦ ?_
    let N : ℕ := s.sup id + 1
    have hlt : ∀ k ∈ s, k < N := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    have hproj_mp : MeasurePreserving
        (fun ω : SiteClockSample V ↦ fun i : Fin N ↦ latToUnif ω i.1) P
        (Measure.pi fun _ : Fin N ↦ E) :=
      (MeasureTheory.measurePreserving_fst (μ := Measure.pi fun _ : Fin N ↦ E) (ν := P)).comp
        (hprefix N)
    let B : Fin N → Set (ℝ × V) := fun i ↦ if i.1 ∈ s then A i.1 else Set.univ
    have hB : ∀ i : Fin N, MeasurableSet (B i) := fun i ↦ by
      dsimp [B]; split_ifs with hi <;> [exact hA i.1; exact MeasurableSet.univ]
    have hpre : latToUnif (V := V) ⁻¹' (s : Set ℕ).pi A =
        (fun ω ↦ fun i : Fin N ↦ latToUnif ω i.1) ⁻¹' Set.univ.pi B := by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ,
        forall_true_left, B]
      exact ⟨fun h i ↦ by split_ifs with hi <;> [exact h i.1 hi; trivial],
        fun h k hk ↦ by simpa [hk] using h ⟨k, hlt k hk⟩⟩
    rw [Measure.map_apply measurable_latToUnif
        (MeasurableSet.pi s.countable_toSet fun i _ ↦ hA i),
      hpre, ← Measure.map_apply hproj_mp.measurable (MeasurableSet.univ_pi hB),
      hproj_mp.map_eq, Measure.pi_pi,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.1 ∈ s),
      Finset.prod_eq_one (s := Finset.univ.filter fun i : Fin N ↦ ¬ i.1 ∈ s)
        (fun i hi ↦ by simp [B, (Finset.mem_filter.mp hi).2]),
      mul_one]
    exact Finset.prod_bij (fun i _ ↦ i.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, hlt k hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
      (fun i hi ↦ by simp [B, (Finset.mem_filter.mp hi).2])

end CompetingExpPushforward

end Papers.arxiv_2609_24056
