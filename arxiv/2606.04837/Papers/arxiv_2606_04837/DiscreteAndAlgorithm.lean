module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Papers.arxiv_2606_04837.ResetWalk
public import Papers.arxiv_2606_04837.ExactFormula
public import PaperLib.Probability.Concentration.GeometricSum
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Geometric Gaps, Binomial Tails, and Iterative Interval Refinement

Formalizes Section 4.3 (geometric gaps and binomial tail laws), Section 5 (the greedy threshold
feasibility test and iterative interval refinement / bisection algorithm), and concrete
deterministic and probabilistic non-vacuity witnesses for `MaxMinSpacing_arXiv.tex`
(`arXiv:2606.04837`).

## Main declarations

* Geometric gaps (Section 4.3):
  `firstPassageProb_shiftedGeometric`, `hasLaw_firstPassageNat_sub_one_shiftedGeometric`,
  `measureReal_firstPassageNat_eq_binomial`, `measureReal_walkPos_lt_eq_zero_of_le`,
  `tauPgf_shiftedGeometric_eq_telescopic_sum`, `tauPgf_shiftedGeometric`,
  `tauPgfReal_shiftedGeometric`, `tauPowerSeries_shiftedGeometric`,
  `maxMinSpacing_ge_shiftedGeometric_eq_sum`, `maxMinSpacing_ge_shiftedGeometric_eq_binomial`,
  together with `ℕ`-valued increment bridges:
  `hasLaw_firstPassageNat_sub_one_shiftedGeometric_nat`, `tauPgf_shiftedGeometric_nat`,
  `maxMinSpacing_ge_shiftedGeometric_nat_eq_sum`,
  `maxMinSpacing_ge_shiftedGeometric_nat_eq_binomial`.
* Iterative interval refinement (Section 5):
  `greedyIndices`, `greedySelection`, `feasibility_test`,
  `greedySelection_mem_admissibleSelections`, `le_selectionMinSpacing_greedySelection`,
  `greedySelection_admissible_and_le`,
  `greedySelection_mem_and_le_iff`, `selectionMinSpacing_greedySelection_eq_maxMinSpacing`,
  `bisectionInterval`, `bisectionApprox`, `mem_Icc_bisectionInterval`,
  `bisectionInterval_fst_monotone`, `bisectionInterval_snd_antitone`, `bisectionInterval_width`,
  `abs_bisectionApprox_sub_maxMinSpacing_le`, `tendsto_bisectionApprox`,
  `greedySelection_bisection_left_admissible`.
* Joint non-vacuity witnesses:
  `fig1Config`, `fig1Opt1`, `fig1Opt2`, `strictMono_fig1Config`, `maxMinSpacing_fig1Config`,
  `fig1_opt_witness`, `fig1_bisection_witness`, `exists_shiftedGeometric_maxMinSpacing_witness`.

## Source correspondence

`MaxMinSpacing_arXiv.tex` (`arXiv:2606.04837`):
* Section 4.3 (L834–878):
  - `\label{eq:pgf-geom}` (L849): `tauPgf_shiftedGeometric`, `tauPgfReal_shiftedGeometric`,
    `tauPowerSeries_shiftedGeometric`, `tauPgf_shiftedGeometric_eq_telescopic_sum`.
  - `\label{rem:memoryless}` (discrete half, L875): `firstPassageProb_shiftedGeometric`,
    `hasLaw_firstPassageNat_sub_one_shiftedGeometric`, `measureReal_firstPassageNat_eq_binomial`.
  - `\label{eq:max-min-bin}` (L854–856): `maxMinSpacing_ge_shiftedGeometric_eq_sum`.
  - `\label{eq:max-min-bin2}` (L860–863): `maxMinSpacing_ge_shiftedGeometric_eq_binomial`.
* Section 5 (L881–952):
  - `\label{eq:greedy-indices}` (L908–914): `greedyIndices`.
  - `\label{eq:feasibility-test}` (L922–933): `feasibility_test`, `greedySelection`,
    `greedySelection_admissible_and_le`, `selectionMinSpacing_greedySelection_eq_maxMinSpacing`.
  - Interval initialization and bisection updates (L895–951): `bisectionInterval`,
    `bisectionApprox`, `mem_Icc_bisectionInterval`, `bisectionInterval_width`,
    `abs_bisectionApprox_sub_maxMinSpacing_le`, `tendsto_bisectionApprox`,
    `greedySelection_bisection_left_admissible`.
* Figure 1 (`selectionhq.pdf`, `N = 7`, `M = 4`, L330–335):
  `fig1Config`, `fig1Opt1`, `fig1Opt2`, `maxMinSpacing_fig1Config`, `fig1_opt_witness`,
  `fig1_bisection_witness`.

## Formalization Notes

None. Note that the Section 4.3 geometric-gap formulas hold for all success parameters
`0 < (p : ℝ) ≤ 1` (including the deterministic unit-step endpoint `p = 1`), and Section 5
bisection holds for any `Monotone P` (`StrictMono P` is not required).
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2606_04837

/-! ### Section 4.3: Geometric gaps, PGF, and binomial tails -/

private lemma identDistrib_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {T : ℕ → Ω → α} {μ : Measure α} (hlaw : ∀ n, HasLaw (T n) μ P) (n : ℕ) :
    IdentDistrib (T n) (T 0) P P :=
  (hlaw n).identDistrib (hlaw 0)

private lemma ae_one_le_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, 1 ≤ X ω := by
  have hm : Measurable (fun x : ℝ ↦ 1 ≤ x) := by fun_prop
  rw [hX.ae_iff (p := (1 ≤ ·)) hm,
    ae_map_iff (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable measurableSet_Ici,
    ae_iff]
  have hpre : {k : ℕ | ¬ (1 ≤ (k : ℝ))} = ({0} : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_le]
    cases k <;> simp
  rw [hpre, shiftedGeometricMeasure_singleton_zero]

private lemma ae_exists_nat_succ_eq_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, ∃ m : ℕ, X ω = ((m + 1 : ℕ) : ℝ) := by
  let S : Set ℝ := Set.range (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ))
  have hS : MeasurableSet S := (Set.countable_range _).measurableSet
  rw [ae_iff]
  have heq : {ω | ¬ ∃ m : ℕ, X ω = ((m + 1 : ℕ) : ℝ)} = X ⁻¹' Sᶜ := by
    ext ω; simp [S, eq_comm]
  rw [heq, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hS.compl, hX.map_eq,
    Measure.map_apply (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))) hS.compl]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Sᶜ = ({0} : Set ℕ) := by
    ext k
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, not_exists,
      Set.mem_singleton_iff, S]
    cases k with
    | zero =>
      refine ⟨fun _ ↦ rfl, fun _ m hm ↦ ?_⟩
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [hm, Nat.cast_zero] at hpos
      exact lt_irrefl 0 hpos
    | succ k =>
      refine ⟨fun h ↦ absurd rfl (h k), fun h ↦ by cases h⟩
  rw [hpre, shiftedGeometricMeasure_singleton_zero]

private lemma measure_zero_lt_one_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    P {ω | X ω = 0} < 1 := by
  have hz : P {ω | X ω = 0} = 0 :=
    measure_mono_null (fun _ (hx : X _ = 0) ↦ show ¬ 1 ≤ X _ by linarith)
      (ae_iff.mp (ae_one_le_of_hasLaw_shiftedGeometric hX))
  rw [hz]
  exact zero_lt_one

private lemma sum_range_choose_left (r k : ℕ) :
    ∑ m ∈ Finset.range (r + 1), m.choose k = (r + 1).choose (k + 1) := by
  induction r with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ (r + 1) k]

private lemma firstPassageProb_shiftedGeometric_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∀ s : ℕ, ∀ (T : ℕ → Ω → ℝ), (∀ n, Measurable (T n)) → iIndepFun T P →
      (∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) →
      1 ≤ s → ∀ k : ℕ,
        firstPassageProb T P (s : ℝ) (k + 1) =
          ((s - 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (s - 1 - k) := by
  have hp_ne : p ≠ 0 := fun h ↦ hp.ne' (congrArg Subtype.val h)
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro T hT hindep hlaw hs k
    have := hindep.isProbabilityMeasure
    cases k with
    | zero =>
      have hset : {ω | crossingTime (walkPos fun j ↦ T j ω) (s : ℝ) 1 = ((1 : ℕ) : ℕ∞)} =
          T 0 ⁻¹' Set.Ici (s : ℝ) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
        rw [crossingTime_one, nextCrossing_eq_coe_iff]
        simp only [Nat.zero_lt_one, walkPos_zero, sub_zero, true_and]
        have hwp1 : walkPos (fun j ↦ T j ω) 1 = T 0 ω := by
          rw [walkPos_succ, walkPos_zero, zero_add]
        rw [hwp1]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun r hr0 hr1 ↦ by omega⟩⟩
      rw [firstPassageProb_def, hset, measureReal_def, ← Measure.map_apply (hT 0) measurableSet_Ici,
        (hlaw 0).map_eq, Measure.map_apply (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
          measurableSet_Ici, ← measureReal_def]
      have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici (s : ℝ) = {m : ℕ | (s - 1) + 1 ≤ m} := by
        ext m
        simp only [Set.mem_preimage, Set.mem_Ici, Nat.cast_le, Set.mem_ofPred_eq]
        omega
      rw [hpre, shiftedGeometricMeasure_real_Ici hp_ne (s - 1)]
      simp
    | succ k =>
      rcases eq_or_lt_of_le hs with rfl | hs_ge2
      · have hae : {ω | crossingTime (walkPos fun j ↦ T j ω) ((1 : ℕ) : ℝ) 1 =
            ((k + 2 : ℕ) : ℕ∞)} =ᵐ[P] (∅ : Set Ω) := by
          refine eventuallyEqSet_iff.mpr ?_
          filter_upwards [ae_one_le_of_hasLaw_shiftedGeometric (hlaw 0)] with ω hω
          simp only [Nat.cast_one, Set.mem_empty_iff_false, iff_false]
          intro hct
          rw [crossingTime_one, nextCrossing_eq_coe_iff] at hct
          have h1 := hct.2.2 1 Nat.zero_lt_one (by omega)
          rw [walkPos_succ, walkPos_zero, sub_zero, zero_add] at h1
          linarith
        rw [firstPassageProb_def, measureReal_congr hae, measureReal_empty]
        simp [Nat.choose_eq_zero_of_lt]
      · let T' : ℕ → Ω → ℝ := fun n ω ↦ T (n + 1) ω
        have hT' : ∀ n, Measurable (T' n) := fun n ↦ hT (n + 1)
        have hindep' : iIndepFun T' P := hindep.precomp Nat.succ_injective
        have hlaw' : ∀ n, HasLaw (T' n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P :=
          fun n ↦ hlaw (n + 1)
        let E : ℕ → Set Ω := fun j ↦
          {ω | T 0 ω = ((j + 1 : ℕ) : ℝ)} ∩
            {ω | crossingTime (walkPos fun r ↦ T' r ω) ((s - (j + 1) : ℕ) : ℝ) 1 =
              ((k + 1 : ℕ) : ℕ∞)}
        have hstep_iff (j : ℕ) (hj : j < s - 1) (ω : Ω) (hT0 : T 0 ω = ((j + 1 : ℕ) : ℝ)) :
            crossingTime (walkPos fun r ↦ T r ω) (s : ℝ) 1 = ((k + 2 : ℕ) : ℕ∞) ↔
              crossingTime (walkPos fun r ↦ T' r ω) ((s - (j + 1) : ℕ) : ℝ) 1 =
                ((k + 1 : ℕ) : ℕ∞) := by
          have hs_sub : ((s - (j + 1) : ℕ) : ℝ) = (s : ℝ) - ((j + 1 : ℕ) : ℝ) :=
            Nat.cast_sub (by omega)
          have hwalk_add (r : ℕ) :
              walkPos (fun i ↦ T i ω) (r + 1) =
                ((j + 1 : ℕ) : ℝ) + walkPos (fun u ↦ T' u ω) r := by
            rw [add_comm r 1, walkPos_add, walkPos_succ, walkPos_zero, zero_add, hT0]
            simp [T', add_comm 1]
          rw [crossingTime_one, nextCrossing_eq_coe_iff, crossingTime_one, nextCrossing_eq_coe_iff]
          simp only [walkPos_zero, sub_zero, Nat.zero_lt_succ, true_and]
          constructor
          · rintro ⟨hge, hlt⟩
            refine ⟨?_, fun r hr0 hrk ↦ ?_⟩
            · rw [hwalk_add (k + 1)] at hge
              linarith [hs_sub]
            · have hlt' := hlt (r + 1) (Nat.succ_pos r) (by omega)
              rw [hwalk_add r] at hlt'
              linarith [hs_sub]
          · rintro ⟨hge, hlt⟩
            refine ⟨?_, fun ℓ hℓ0 hℓk ↦ ?_⟩
            · rw [hwalk_add (k + 1)]
              linarith [hs_sub]
            · rcases Nat.eq_or_lt_of_le hℓ0 with rfl | hℓ1
              · rw [walkPos_succ, walkPos_zero, zero_add, hT0]
                exact_mod_cast (by omega : j + 1 < s)
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hℓ1.le
                have hr0 : 0 < r := by omega
                have hlt' := hlt r hr0 (by omega)
                rw [hwalk_add r]
                linarith [hs_sub]
        have hae : {ω | crossingTime (walkPos fun r ↦ T r ω) (s : ℝ) 1 = ((k + 2 : ℕ) : ℕ∞)} =ᵐ[P]
            ⋃ j ∈ Finset.range (s - 1), E j := by
          refine eventuallyEqSet_iff.mpr ?_
          filter_upwards [ae_exists_nat_succ_eq_of_hasLaw_shiftedGeometric (hlaw 0)] with ω ⟨m, hm⟩
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, E, Set.mem_inter_iff]
          constructor
          · intro hct
            have hm_lt : m < s - 1 := by
              have hct' := hct
              rw [crossingTime_one, nextCrossing_eq_coe_iff] at hct'
              have h1 := hct'.2.2 1 Nat.zero_lt_one (by omega)
              rw [walkPos_succ, walkPos_zero, sub_zero, zero_add, hm] at h1
              have : m + 1 < s := Nat.cast_lt.mp h1
              omega
            exact ⟨m, hm_lt, hm, (hstep_iff m hm_lt ω hm).mp hct⟩
          · rintro ⟨j, hj, hT0, hct'⟩
            exact (hstep_iff j hj ω hT0).mpr hct'
        have hdisj : (Finset.range (s - 1) : Set ℕ).PairwiseDisjoint E := fun i _ j _ hij ↦
          disjoint_left.mpr fun ω ⟨hi, _⟩ ⟨hj, _⟩ ↦ by
            have heq : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := hi.symm.trans hj
            exact hij (Nat.succ.inj (by exact_mod_cast heq))
        have hmeas (j : ℕ) (_ : j ∈ Finset.range (s - 1)) : MeasurableSet (E j) :=
          ((hT 0) (measurableSet_singleton _)).inter
            (measurable_crossingTime (measurable_walkPos hT') _ 1 (measurableSet_singleton _))
        rw [firstPassageProb_def, measureReal_congr hae,
          measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top P _)]
        have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hT
          (Set.Iio_disjoint_Ici (a := 1) le_rfl)
        have hW_meas :
            Measurable[TauCeti.Probability.blockSigma T (Set.Ici 1)] (fun ω (r : ℕ) ↦ T' r ω) :=
          let _ := TauCeti.Probability.blockSigma T (Set.Ici 1)
          measurable_pi_iff.mpr fun r ↦
            TauCeti.Probability.measurable_blockSigma_of_mem (Z := T) (S := Set.Ici 1)
              (i := r + 1) (Set.mem_Ici.mpr (by omega))
        have hE_prod (j : ℕ) (hj : j ∈ Finset.range (s - 1)) :
            P.real (E j) = ((1 - (p : ℝ)) ^ j * (p : ℝ)) *
              (((s - 2 - j).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (s - 2 - j - k)) := by
          have hj_lt := Finset.mem_range.mp hj
          have h1_block : MeasurableSet[TauCeti.Probability.blockSigma T (Set.Iio 1)]
              {ω | T 0 ω = ((j + 1 : ℕ) : ℝ)} := by
            let _ := TauCeti.Probability.blockSigma T (Set.Iio 1)
            exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := T)
              (Set.mem_Iio.mpr Nat.zero_lt_one) (measurableSet_singleton _)
          have h2_block : MeasurableSet[TauCeti.Probability.blockSigma T (Set.Ici 1)]
              {ω | crossingTime (walkPos fun r ↦ T' r ω) ((s - (j + 1) : ℕ) : ℝ) 1 =
                ((k + 1 : ℕ) : ℕ∞)} := by
            let _ := TauCeti.Probability.blockSigma T (Set.Ici 1)
            have hm_ct : Measurable (fun w : ℕ → ℝ ↦
                crossingTime (walkPos w) ((s - (j + 1) : ℕ) : ℝ) 1) :=
              measurable_crossingTime (measurable_walkPos fun r ↦ measurable_pi_apply r) _ 1
            exact (hm_ct.comp hW_meas) (measurableSet_singleton _)
          have hinter := (Indep_iff _ _ P).mp hind_block _ _ h1_block h2_block
          have hinter_real : P.real (E j) =
              P.real {ω | T 0 ω = ((j + 1 : ℕ) : ℝ)} *
                P.real {ω | crossingTime (walkPos fun r ↦ T' r ω) ((s - (j + 1) : ℕ) : ℝ) 1 =
                  ((k + 1 : ℕ) : ℕ∞)} := by
            simpa only [E, measureReal_def, ← ENNReal.toReal_mul] using
              congrArg ENNReal.toReal hinter
          have hP1 : P.real {ω | T 0 ω = ((j + 1 : ℕ) : ℝ)} = (1 - (p : ℝ)) ^ j * (p : ℝ) := by
            rw [show {ω | T 0 ω = ((j + 1 : ℕ) : ℝ)} = T 0 ⁻¹' {((j + 1 : ℕ) : ℝ)} from rfl,
              measureReal_def, ← Measure.map_apply (hT 0) (measurableSet_singleton _),
              (hlaw 0).map_eq, Measure.map_apply (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
                (measurableSet_singleton _), ← measureReal_def]
            have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {((j + 1 : ℕ) : ℝ)} = ({j + 1} : Set ℕ) := by
              ext m
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              exact_mod_cast Iff.rfl
            rw [hpre, shiftedGeometricMeasure_real_singleton hp_ne j]
          have hP2 :
              P.real {ω | crossingTime (walkPos fun r ↦ T' r ω) ((s - (j + 1) : ℕ) : ℝ) 1 =
                ((k + 1 : ℕ) : ℕ∞)} =
                ((s - 2 - j).choose k : ℝ) * (p : ℝ) ^ k *
                  (1 - (p : ℝ)) ^ (s - 2 - j - k) := by
            have hrec := ih (s - (j + 1)) (by omega) T' hT' hindep' hlaw' (by omega) k
            rw [firstPassageProb_def] at hrec
            simpa only [show s - (j + 1) - 1 = s - 2 - j by omega] using hrec
          rw [hinter_real, hP1, hP2]
        rw [Finset.sum_congr rfl hE_prod]
        have hterm (j : ℕ) (hj : j ∈ Finset.range (s - 1)) :
            ((1 - (p : ℝ)) ^ j * (p : ℝ)) *
              (((s - 2 - j).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (s - 2 - j - k)) =
              ((s - 2 - j).choose k : ℝ) * ((p : ℝ) ^ (k + 1) *
                (1 - (p : ℝ)) ^ (s - 1 - (k + 1))) := by
          have hj_lt := Finset.mem_range.mp hj
          by_cases hk_le : k ≤ s - 2 - j
          · have hexp : j + (s - 2 - j - k) = s - 1 - (k + 1) := by omega
            calc
              ((1 - (p : ℝ)) ^ j * (p : ℝ)) *
                  (((s - 2 - j).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (s - 2 - j - k))
                  = ((s - 2 - j).choose k : ℝ) * (((p : ℝ) * (p : ℝ) ^ k) *
                      ((1 - (p : ℝ)) ^ j * (1 - (p : ℝ)) ^ (s - 2 - j - k))) := by ring
              _ = ((s - 2 - j).choose k : ℝ) *
                    ((p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (s - 1 - (k + 1))) := by
                  rw [← pow_succ', ← pow_add, hexp]
          · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk_le)]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum]
        have hsum_choose :
            ∑ j ∈ Finset.range (s - 1), (s - 2 - j).choose k = (s - 1).choose (k + 1) := by
          obtain ⟨r, hr⟩ : ∃ r : ℕ, s = r + 2 := ⟨s - 2, by omega⟩
          subst hr
          simp only [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
          have href :
              ∑ j ∈ Finset.range (r + 1), (r - j).choose k =
                ∑ m ∈ Finset.range (r + 1), m.choose k := by
            simpa only [Nat.add_sub_cancel] using
              Finset.sum_range_reflect (fun m ↦ m.choose k) (r + 1)
          rw [href, sum_range_choose_left]
        rw [hsum_choose]
        ring

section GeometricGaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval}

/-- Exact first-passage PMF (`\label{rem:memoryless}` discrete half) for i.i.d. shifted geometric
increments with success parameter `0 < p ≤ 1` and integer threshold `s ≥ 1`:
`ℙ(τ_1(s) = k + 1) = C(s - 1, k) p^k (1 - p)^{s - 1 - k}`. -/
theorem firstPassageProb_shiftedGeometric {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    firstPassageProb T P (s : ℝ) (k + 1) =
      ((s - 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (s - 1 - k) :=
  firstPassageProb_shiftedGeometric_aux hp s T hT hindep hlaw hs k

/-- Point mass of `firstPassageNat` for i.i.d. shifted geometric increments and `s ≥ 1`. -/
theorem measureReal_firstPassageNat_eq_binomial {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    P.real {ω | firstPassageNat (walkPos fun j ↦ T j ω) (s : ℝ) = k + 1} =
      ((s - 1).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (s - 1 - k) := by
  have := hindep.isProbabilityMeasure
  have hae := ae_crossingTime_lt_top hindep (identDistrib_of_hasLaw hlaw)
    ((ae_one_le_of_hasLaw_shiftedGeometric (hlaw 0)).mono fun _ hω ↦ by linarith)
    (measure_zero_lt_one_of_hasLaw_shiftedGeometric (hlaw 0)) (s : ℝ) 1
  rw [← firstPassageProb_eq_firstPassageNat_of_ae T (s : ℝ) hae (k + 1)]
  exact firstPassageProb_shiftedGeometric hT hindep hlaw hp hs k

/-- Memoryless binomial law: for i.i.d. shifted geometric increments
with `0 < p ≤ 1` and `s ≥ 1`, `τ_1(s) - 1` has law `binomial (s - 1) p`. -/
theorem hasLaw_firstPassageNat_sub_one_shiftedGeometric {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) :
    HasLaw (fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) (s : ℝ) - 1)
      (binomial (s - 1) p) P := by
  have := hindep.isProbabilityMeasure
  let X : Ω → ℕ := fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) (s : ℝ) - 1
  have hX : Measurable X := (measurable_firstPassageNat (measurable_walkPos hT) (s : ℝ)).sub_const 1
  have hae := ae_crossingTime_lt_top hindep (identDistrib_of_hasLaw hlaw)
    ((ae_one_le_of_hasLaw_shiftedGeometric (hlaw 0)).mono fun _ hω ↦ by linarith)
    (measure_zero_lt_one_of_hasLaw_shiftedGeometric (hlaw 0)) (s : ℝ) 1
  refine ⟨hX.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton k), ← measureReal_def]
  have hset : X ⁻¹' {k} =ᵐ[P]
      {ω | firstPassageNat (walkPos fun j ↦ T j ω) (s : ℝ) = k + 1} := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hae] with ω hω
    have h1 : 1 ≤ firstPassageNat (walkPos fun j ↦ T j ω) (s : ℝ) := by
      rw [firstPassageNat_def, ← ENat.natCast_le_natCast, ENat.natCast_toNat hω, Nat.cast_one]
      exact le_crossingTime _ (s : ℝ) 1
    simp only [X, Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [measureReal_congr hset, measureReal_firstPassageNat_eq_binomial hT hindep hlaw hp hs k,
    binomial_real_singleton]

/-- Vanishing of `ℙ(P_k < s)` for `k ≥ s` when increments have shifted geometric laws (`T_j ≥ 1`
almost surely). -/
theorem measureReal_walkPos_lt_eq_zero_of_le {T : ℕ → Ω → ℝ}
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    {s k : ℕ} (hsk : s ≤ k) :
    P.real {ω | walkPos (fun j ↦ T j ω) k < (s : ℝ)} = 0 := by
  have hae : ∀ᵐ ω ∂P, ∀ j, 1 ≤ T j ω :=
    ae_all_iff.mpr fun j ↦ ae_one_le_of_hasLaw_shiftedGeometric (hlaw j)
  have hnull : {ω | walkPos (fun j ↦ T j ω) k < (s : ℝ)} =ᵐ[P] (∅ : Set Ω) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hae] with ω hω
    simp only [Set.mem_empty_iff_false, iff_false, not_lt]
    have hge : (k : ℝ) ≤ walkPos (fun j ↦ T j ω) k := by
      rw [walkPos_def]
      calc
        (k : ℝ) = ∑ _j ∈ Finset.range k, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range k, T j ω := Finset.sum_le_sum fun j _ ↦ hω j
    exact (Nat.cast_le.mpr hsk).trans hge
  rw [measureReal_congr hnull, measureReal_empty]

/-- Truncated telescopic representation (L845) of `tauPgf` for shifted geometric increments:
only indices `1 ≤ k < s` contribute on the open unit disk `‖z‖ < 1`. -/
theorem tauPgf_shiftedGeometric_eq_telescopic_sum {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    {s : ℕ} (hs : 1 ≤ s) {z : ℂ} (hz : ‖z‖ < 1) :
    tauPgf T P (s : ℝ) z =
      z - (1 - z) * ∑ k ∈ Finset.range (s - 1),
        (P.real {ω | walkPos (fun j ↦ T j ω) (k + 1) < (s : ℝ)} : ℂ) * z ^ (k + 1) := by
  have := hindep.isProbabilityMeasure
  have hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω :=
    (ae_one_le_of_hasLaw_shiftedGeometric (hlaw 0)).mono fun _ hω ↦ by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [tauPgf_eq_telescopic hT (identDistrib_of_hasLaw hlaw) hnn hs_pos hz]
  congr 2
  refine tsum_eq_sum fun k hk ↦ ?_
  have hle : s ≤ k + 1 := by
    rw [Finset.mem_range] at hk
    omega
  rw [measureReal_walkPos_lt_eq_zero_of_le hlaw hle, Complex.ofReal_zero, zero_mul]

/-- Complex first-passage PGF (`\label{eq:pgf-geom}`, L849) for i.i.d. shifted geometric
increments with `0 < p ≤ 1` and `s ≥ 1`:
`tauPgf T P s z = z * ((1 - p) + p * z) ^ (s - 1)` for all `z : ℂ`. -/
theorem tauPgf_shiftedGeometric {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) (z : ℂ) :
    tauPgf T P (s : ℝ) z = z * ((1 - (p : ℝ) : ℂ) + (p : ℝ) * z) ^ (s - 1) := by
  have htsum :
      tauPgf T P (s : ℝ) z =
        ∑ k ∈ Finset.range s, (firstPassageProb T P (s : ℝ) (k + 1) : ℂ) * z ^ (k + 1) := by
    rw [tauPgf_def]
    have hsum :
        (∑' k : ℕ, (firstPassageProb T P (s : ℝ) k : ℂ) * z ^ k) =
          ∑ k ∈ Finset.range (s + 1), (firstPassageProb T P (s : ℝ) k : ℂ) * z ^ k := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      rw [firstPassageProb_shiftedGeometric hT hindep hlaw hp hs m,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hsum, Finset.sum_range_succ']
    simp
  rw [htsum]
  have hterm (k : ℕ) :
      (firstPassageProb T P (s : ℝ) (k + 1) : ℂ) * z ^ (k + 1) =
        z * (((p : ℂ) * z) ^ k * (1 - (p : ℂ)) ^ (s - 1 - k) * ((s - 1).choose k : ℂ)) := by
    rw [firstPassageProb_shiftedGeometric hT hindep hlaw hp hs k]
    push_cast
    rw [pow_succ', mul_pow]
    ring
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum]
  have hpow := (add_pow ((p : ℂ) * z) (1 - (p : ℂ)) (s - 1)).symm
  rw [show s - 1 + 1 = s by omega] at hpow
  rw [hpow]
  congr 1
  ring

/-- Real first-passage PGF for i.i.d. shifted geometric increments with
`0 < p ≤ 1` and `s ≥ 1`. -/
theorem tauPgfReal_shiftedGeometric {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) (r : ℝ) :
    tauPgfReal T P (s : ℝ) r = r * ((1 - (p : ℝ)) + (p : ℝ) * r) ^ (s - 1) := by
  apply Complex.ofReal_injective
  rw [← tauPgf_ofReal_eq_tauPgfReal, tauPgf_shiftedGeometric hT hindep hlaw hp hs]
  push_cast
  rfl

private lemma coeff_C_add_C_mul_X_pow (a b : ℝ) (n k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.C a + PowerSeries.C b * PowerSeries.X) ^ n) =
      (n.choose k : ℝ) * b ^ k * a ^ (n - k) := by
  rw [add_comm, add_pow]
  simp only [map_sum, mul_pow, ← map_pow PowerSeries.C, ← map_natCast PowerSeries.C]
  have hterm (j : ℕ) :
      PowerSeries.coeff k (PowerSeries.C (b ^ j) * PowerSeries.X ^ j * PowerSeries.C (a ^ (n - j)) *
          PowerSeries.C (n.choose j : ℝ)) =
        if k = j then (n.choose j : ℝ) * b ^ j * a ^ (n - j) else 0 := by
    rw [show PowerSeries.C (b ^ j) * PowerSeries.X ^ j * PowerSeries.C (a ^ (n - j)) *
        PowerSeries.C (n.choose j : ℝ) =
        PowerSeries.X ^ j * PowerSeries.C ((n.choose j : ℝ) * b ^ j * a ^ (n - j)) by
      simp only [map_mul]
      ring]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hkj : j ≤ k
    · have hsub : (k - j = 0) ↔ (k = j) := by omega
      simp only [hkj, ↓reduceIte, PowerSeries.coeff_C, hsub]
    · simp only [hkj, ↓reduceIte, show k ≠ j by omega]
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with hkn
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun hle ↦ hkn (Nat.lt_succ_of_le hle))]

/-- Formal power series representation of `tauPowerSeries` for i.i.d. shifted geometric
increments (`0 < p ≤ 1`, `s ≥ 1`). -/
theorem tauPowerSeries_shiftedGeometric {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) :
    tauPowerSeries T P (s : ℝ) =
      PowerSeries.X * (PowerSeries.C (1 - (p : ℝ)) + PowerSeries.C (p : ℝ) * PowerSeries.X) ^
        (s - 1) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_tauPowerSeries, firstPassageProb_zero]
    nth_rw 1 [← pow_one PowerSeries.X]
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  | succ k =>
    rw [coeff_tauPowerSeries]
    nth_rw 1 [← pow_one PowerSeries.X]
    rw [PowerSeries.coeff_X_pow_mul, firstPassageProb_shiftedGeometric hT hindep hlaw hp hs k,
      coeff_C_add_C_mul_X_pow]

/-- Exact binomial-sum tail formula (`\label{eq:max-min-bin}`, L854–856) for the max-min spacing
of i.i.d. shifted geometric increments with `0 < p ≤ 1`, `1 ≤ M ≤ N`, and integer threshold
`s ≥ 1`. -/
theorem maxMinSpacing_ge_shiftedGeometric_eq_sum {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {M N s : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hs : 1 ≤ s) :
    P.real {ω | (s : ℝ) ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} =
      ∑ k ∈ Finset.range (N - M + 1),
        ((M * (s - 1)).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (M * (s - 1) - k) := by
  have := hindep.isProbabilityMeasure
  have hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω :=
    (ae_one_le_of_hasLaw_shiftedGeometric (hlaw 0)).mono fun _ hω ↦ by linarith
  have hzero := measure_zero_lt_one_of_hasLaw_shiftedGeometric (hlaw 0)
  rw [maxMinSpacing_ge_eq_coeff_powerSeries hT hindep (identDistrib_of_hasLaw hlaw) hnn hzero
      hM hMN,
    tauPowerSeries_shiftedGeometric hT hindep hlaw hp hs, mul_pow, ← pow_mul, mul_comm (s - 1) M]
  have hinv : (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = PowerSeries.mk fun _ ↦ (1 : ℝ) :=
    ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
      (PowerSeries.mk_one_mul_one_sub_eq_one ℝ)).symm
  rw [hinv, mul_assoc, PowerSeries.coeff_X_pow_mul' (p := _ * _) M N]
  simp only [hMN, ↓reduceIte]
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  simp only [PowerSeries.coeff_mk, mul_one]
  exact Finset.sum_congr rfl fun k _ ↦
    coeff_C_add_C_mul_X_pow (1 - (p : ℝ)) (p : ℝ) (M * (s - 1)) k

/-- Exact binomial CDF tail formula (`\label{eq:max-min-bin2}`, L860–863) for the max-min spacing
of i.i.d. shifted geometric increments:
`ℙ(S^* ≥ s) = Bin(M(s - 1), p)([0, N - M])`. -/
theorem maxMinSpacing_ge_shiftedGeometric_eq_binomial {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hp : 0 < (p : ℝ)) {M N s : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hs : 1 ≤ s) :
    P.real {ω | (s : ℝ) ≤ maxMinSpacing M N (walkPos fun j ↦ T j ω)} =
      (binomial (M * (s - 1)) p).real (Set.Iic (N - M)) := by
  rw [maxMinSpacing_ge_shiftedGeometric_eq_sum hT hindep hlaw hp hM hMN hs]
  have hIic : (Set.Iic (N - M) : Set ℕ) = (Finset.range (N - M + 1) : Set ℕ) := by
    ext k; simp
  rw [hIic, ← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun k _ ↦ (binomial_real_singleton (M * (s - 1)) k p).symm

/-- `ℕ`-valued increment bridge for the memoryless binomial law. -/
theorem hasLaw_firstPassageNat_sub_one_shiftedGeometric_nat {Tnat : ℕ → Ω → ℕ}
    (hT : ∀ n, Measurable (Tnat n)) (hindep : iIndepFun Tnat P)
    (hlaw : ∀ n, HasLaw (Tnat n) (shiftedGeometricMeasure p) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) :
    HasLaw (fun ω ↦ firstPassageNat (walkPos fun j ↦ (Tnat j ω : ℝ)) (s : ℝ) - 1)
      (binomial (s - 1) p) P :=
  hasLaw_firstPassageNat_sub_one_shiftedGeometric
    (fun n ↦ Measurable.of_discrete.comp (hT n))
    (hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete))
    (fun n ↦ (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
      (hlaw n))
    hp hs

/-- `ℕ`-valued increment bridge for the geometric first-passage PGF. -/
theorem tauPgf_shiftedGeometric_nat {Tnat : ℕ → Ω → ℕ} (hT : ∀ n, Measurable (Tnat n))
    (hindep : iIndepFun Tnat P) (hlaw : ∀ n, HasLaw (Tnat n) (shiftedGeometricMeasure p) P)
    (hp : 0 < (p : ℝ)) {s : ℕ} (hs : 1 ≤ s) (z : ℂ) :
    tauPgf (fun n ω ↦ (Tnat n ω : ℝ)) P (s : ℝ) z =
      z * ((1 - (p : ℝ) : ℂ) + (p : ℝ) * z) ^ (s - 1) :=
  tauPgf_shiftedGeometric
    (fun n ↦ Measurable.of_discrete.comp (hT n))
    (hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete))
    (fun n ↦ (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
      (hlaw n))
    hp hs z

/-- `ℕ`-valued increment bridge for `eq:max-min-bin` (L854–856). -/
theorem maxMinSpacing_ge_shiftedGeometric_nat_eq_sum {Tnat : ℕ → Ω → ℕ}
    (hT : ∀ n, Measurable (Tnat n)) (hindep : iIndepFun Tnat P)
    (hlaw : ∀ n, HasLaw (Tnat n) (shiftedGeometricMeasure p) P)
    (hp : 0 < (p : ℝ)) {M N s : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hs : 1 ≤ s) :
    P.real {ω | (s : ℝ) ≤ maxMinSpacing M N (walkPos fun j ↦ (Tnat j ω : ℝ))} =
      ∑ k ∈ Finset.range (N - M + 1),
        ((M * (s - 1)).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (M * (s - 1) - k) :=
  maxMinSpacing_ge_shiftedGeometric_eq_sum
    (fun n ↦ Measurable.of_discrete.comp (hT n))
    (hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete))
    (fun n ↦ (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
      (hlaw n))
    hp hM hMN hs

/-- `ℕ`-valued increment bridge for `eq:max-min-bin2` (L860–863). -/
theorem maxMinSpacing_ge_shiftedGeometric_nat_eq_binomial {Tnat : ℕ → Ω → ℕ}
    (hT : ∀ n, Measurable (Tnat n)) (hindep : iIndepFun Tnat P)
    (hlaw : ∀ n, HasLaw (Tnat n) (shiftedGeometricMeasure p) P)
    (hp : 0 < (p : ℝ)) {M N s : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) (hs : 1 ≤ s) :
    P.real {ω | (s : ℝ) ≤ maxMinSpacing M N (walkPos fun j ↦ (Tnat j ω : ℝ))} =
      (binomial (M * (s - 1)) p).real (Set.Iic (N - M)) :=
  maxMinSpacing_ge_shiftedGeometric_eq_binomial
    (fun n ↦ Measurable.of_discrete.comp (hT n))
    (hindep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete))
    (fun n ↦ (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
      (hlaw n))
    hp hM hMN hs

end GeometricGaps

/-! ### Section 5: Greedy feasibility test and iterative interval refinement -/

/-- Greedy index sequence `\label{eq:greedy-indices}` (L908–914): `j_0 = 0` and
`j_r = min {ℓ > j_{r-1} : P ℓ - P j_{r-1} ≥ s}`, matching `crossingTime P s`. -/
noncomputable def greedyIndices (P : ℕ → ℝ) (s : ℝ) : ℕ → ℕ∞ :=
  crossingTime P s

/-- Definitional unfolding of `greedyIndices`. -/
theorem greedyIndices_def (P : ℕ → ℝ) (s : ℝ) : greedyIndices P s = crossingTime P s :=
  (rfl)

@[simp]
theorem greedyIndices_zero (P : ℕ → ℝ) (s : ℝ) : greedyIndices P s 0 = 0 := by
  rw [greedyIndices_def, crossingTime_zero]

theorem greedyIndices_succ (P : ℕ → ℝ) (s : ℝ) (r : ℕ) :
    greedyIndices P s (r + 1) = ENat.recTopCoe ⊤ (nextCrossing P s) (greedyIndices P s r) := by
  rw [greedyIndices_def, crossingTime_succ]

@[simp]
theorem greedyIndices_one (P : ℕ → ℝ) (s : ℝ) : greedyIndices P s 1 = nextCrossing P s 0 := by
  rw [greedyIndices_def, crossingTime_one]

/-- Greedy admissible index selection `(0, j_1, ..., j_{M-1}, N)` associated with threshold `s`
(L930–933). -/
noncomputable def greedySelection (P : ℕ → ℝ) (s : ℝ) (M N : ℕ) : Fin (M + 1) → ℕ :=
  fun r ↦ if r.1 < M then (greedyIndices P s r.1).toNat else N

/-- Definitional unfolding of `greedySelection`. -/
theorem greedySelection_def (P : ℕ → ℝ) (s : ℝ) (M N : ℕ) :
    greedySelection P s M N = fun r ↦ if r.1 < M then (greedyIndices P s r.1).toNat else N :=
  (rfl)

@[simp]
theorem greedySelection_of_lt (P : ℕ → ℝ) (s : ℝ) {M N : ℕ} {r : Fin (M + 1)} (hr : r.1 < M) :
    greedySelection P s M N r = (greedyIndices P s r.1).toNat := by
  simp [greedySelection_def, hr]

@[simp]
theorem greedySelection_last (P : ℕ → ℝ) (s : ℝ) (M N : ℕ) :
    greedySelection P s M N (Fin.last M) = N := by
  simp [greedySelection_def]

@[simp]
theorem greedySelection_zero (P : ℕ → ℝ) (s : ℝ) {M N : ℕ} (hM : 0 < M) :
    greedySelection P s M N 0 = 0 := by
  simp [greedySelection_def, hM]

/-- Greedy feasibility equivalence (`\label{eq:feasibility-test}`, L922–926): for `1 ≤ M ≤ N` and
monotone `P`, threshold `s` is feasible (`s ≤ S^*`) iff `greedyIndices P s M ≤ N`. -/
theorem feasibility_test {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ} (hP : Monotone P)
    (s : ℝ) :
    s ≤ maxMinSpacing M N P ↔ greedyIndices P s M ≤ (N : ℕ∞) :=
  maxMinSpacing_ge_iff_crossingTime_le hM hMN hP s

/-- When `greedyIndices P s M ≤ N`, `greedySelection P s M N` is an admissible selection in
`I_{M,N}`. -/
theorem greedySelection_mem_admissibleSelections {M N : ℕ} (hM : 1 ≤ M) (P : ℕ → ℝ) {s : ℝ}
    (hfeas : greedyIndices P s M ≤ (N : ℕ∞)) :
    greedySelection P s M N ∈ admissibleSelections M N := by
  rw [greedyIndices_def] at hfeas
  have hfin : ∀ k ≤ M, crossingTime P s k ≠ ⊤ := fun k hk ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top N) ((monotone_crossingTime P s hk).trans hfeas)
  rw [mem_admissibleSelections, isAdmissibleSelection_def]
  refine ⟨greedySelection_zero P s hM, fun a b hab ↦ ?_, greedySelection_last P s M N⟩
  rw [Fin.lt_def] at hab
  have ha_lt : a.1 < M := Nat.lt_of_lt_of_le hab (Nat.lt_succ_iff.mp b.2)
  have hb_le : b.1 ≤ M := Nat.lt_succ_iff.mp b.2
  rw [greedySelection_of_lt P s ha_lt, greedyIndices_def]
  have hlt := strictMono_crossingTime_of_lt_top hab (lt_top_iff_ne_top.mpr (hfin a.1 ha_lt.le))
  by_cases hbM : b.1 < M
  · rw [greedySelection_of_lt P s hbM, greedyIndices_def]
    rw [← ENat.natCast_toNat (hfin a.1 ha_lt.le), ← ENat.natCast_toNat (hfin b.1 hb_le),
      ENat.natCast_lt_natCast] at hlt
    exact hlt
  · have hb_eq : b = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hb_eq
    rw [greedySelection_last]
    have hltN := lt_of_lt_of_le hlt hfeas
    rwa [← ENat.natCast_toNat (hfin a.1 ha_lt.le), ENat.natCast_lt_natCast] at hltN

/-- When `greedyIndices P s M ≤ N`, every consecutive spacing of `greedySelection P s M N` is at
least `s`. -/
theorem le_selectionMinSpacing_greedySelection {M N : ℕ} (hM : 1 ≤ M) {P : ℕ → ℝ} (hP : Monotone P)
    {s : ℝ} (hfeas : greedyIndices P s M ≤ (N : ℕ∞)) :
    s ≤ selectionMinSpacing M P (greedySelection P s M N) := by
  rw [greedyIndices_def] at hfeas
  have hfin : ∀ k ≤ M, crossingTime P s k ≠ ⊤ := fun k hk ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top N) ((monotone_crossingTime P s hk).trans hfeas)
  have hnat : ∀ k ≤ M, (crossingTime P s k).toNat ≤ N := fun k hk ↦
    ENat.toNat_le_of_le_natCast ((monotone_crossingTime P s hk).trans hfeas)
  rw [le_selectionMinSpacing_iff hM]
  intro j
  have hj_lt : j.1 < M := j.2
  have hjm : crossingTime P s j.1 = ((crossingTime P s j.1).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hfin j.1 hj_lt.le)).symm
  have hjm1 : crossingTime P s (j.1 + 1) = ((crossingTime P s (j.1 + 1)).toNat : ℕ∞) :=
    (ENat.natCast_toNat (hfin (j.1 + 1) hj_lt)).symm
  have hs_step := ((nextCrossing_eq_coe_iff P s _ _).mp
    ((crossingTime_succ_of_eq_natCast hjm).symm.trans hjm1)).2.1
  rw [greedySelection_of_lt P s (r := j.castSucc) hj_lt, greedyIndices_def]
  simp only [Fin.val_castSucc]
  by_cases hj1 : j.1 + 1 < M
  · rw [greedySelection_of_lt P s (r := j.succ) (by simp only [Fin.val_succ]; exact hj1),
      greedyIndices_def]
    exact hs_step
  · have hj_last : j.succ = Fin.last M := Fin.ext (by simp; omega)
    rw [hj_last, greedySelection_last]
    have hPN : P (crossingTime P s (j.1 + 1)).toNat ≤ P N := hP (hnat (j.1 + 1) hj_lt)
    linarith

/-- Combined greedy witness theorem (L928–933): whenever `greedyIndices P s M ≤ N`,
`greedySelection P s M N` is admissible and achieves minimal spacing at least `s`. -/
theorem greedySelection_admissible_and_le {M N : ℕ} (hM : 1 ≤ M) {P : ℕ → ℝ} (hP : Monotone P)
    {s : ℝ} (hfeas : greedyIndices P s M ≤ (N : ℕ∞)) :
    greedySelection P s M N ∈ admissibleSelections M N ∧
      s ≤ selectionMinSpacing M P (greedySelection P s M N) :=
  ⟨greedySelection_mem_admissibleSelections hM P hfeas,
    le_selectionMinSpacing_greedySelection hM hP hfeas⟩

/-- Characterization of feasibility via `greedySelection`: `s ≤ S^*` iff `greedySelection P s M N`
is admissible with minimal spacing at least `s`. -/
theorem greedySelection_mem_and_le_iff {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {P : ℕ → ℝ} (hP : Monotone P) (s : ℝ) :
    s ≤ maxMinSpacing M N P ↔
      greedySelection P s M N ∈ admissibleSelections M N ∧
        s ≤ selectionMinSpacing M P (greedySelection P s M N) := by
  refine ⟨fun hs ↦ greedySelection_admissible_and_le hM hP
      ((feasibility_test hM hMN hP s).mp hs), ?_⟩
  rintro ⟨hadm, hle⟩
  exact hle.trans (selectionMinSpacing_le_maxMinSpacing hM hMN P hadm)

/-- Optimality of `greedySelection` at `s = maxMinSpacing M N P`: the greedy selection achieves the
exact max-min spacing `S^*`. -/
theorem selectionMinSpacing_greedySelection_eq_maxMinSpacing {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {P : ℕ → ℝ} (hP : Monotone P) :
    greedySelection P (maxMinSpacing M N P) M N ∈ admissibleSelections M N ∧
      selectionMinSpacing M P (greedySelection P (maxMinSpacing M N P) M N) =
        maxMinSpacing M N P := by
  have hfeas := (feasibility_test hM hMN hP (maxMinSpacing M N P)).mp le_rfl
  obtain ⟨hadm, hge⟩ := greedySelection_admissible_and_le hM hP hfeas
  exact ⟨hadm, le_antisymm (selectionMinSpacing_le_maxMinSpacing hM hMN P hadm) hge⟩

/-- Bisection interval `(a_k, b_k)` for the iterative interval refinement method (L897–944),
initialized at `(0, (P N - P 0) / M)` and updated by greedy threshold feasibility at the
midpoint. -/
noncomputable def bisectionInterval (M N : ℕ) (P : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, (P N - P 0) / M)
  | k + 1 =>
    let ab := bisectionInterval M N P k
    let s := (ab.1 + ab.2) / 2
    if greedyIndices P s M ≤ (N : ℕ∞) then (s, ab.2) else (ab.1, s)

@[simp]
theorem bisectionInterval_zero (M N : ℕ) (P : ℕ → ℝ) :
    bisectionInterval M N P 0 = (0, (P N - P 0) / M) :=
  (rfl)

theorem bisectionInterval_succ (M N : ℕ) (P : ℕ → ℝ) (k : ℕ) :
    bisectionInterval M N P (k + 1) =
      let ab := bisectionInterval M N P k
      let s := (ab.1 + ab.2) / 2
      if greedyIndices P s M ≤ (N : ℕ∞) then (s, ab.2) else (ab.1, s) :=
  (rfl)

/-- Midpoint approximation `s_k = (a_k + b_k) / 2` returned after `k` bisection steps
(L945–947). -/
noncomputable def bisectionApprox (M N : ℕ) (P : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((bisectionInterval M N P k).1 + (bisectionInterval M N P k).2) / 2

/-- Definitional unfolding of `bisectionApprox`. -/
theorem bisectionApprox_def (M N : ℕ) (P : ℕ → ℝ) (k : ℕ) :
    bisectionApprox M N P k = ((bisectionInterval M N P k).1 + (bisectionInterval M N P k).2) / 2 :=
  (rfl)

/-- Invariant enclosure (L895–944): for `1 ≤ M ≤ N` and monotone `P`, `maxMinSpacing M N P` lies
in `[a_k, b_k]` at every iteration `k`. -/
theorem mem_Icc_bisectionInterval {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hP : Monotone P) (k : ℕ) :
    maxMinSpacing M N P ∈ Set.Icc (bisectionInterval M N P k).1 (bisectionInterval M N P k).2 := by
  induction k with
  | zero =>
    rw [bisectionInterval_zero]
    exact ⟨maxMinSpacing_nonneg hM hMN hP, maxMinSpacing_le_div hM hMN P⟩
  | succ k ih =>
    rw [bisectionInterval_succ]
    dsimp only
    split_ifs with hfeas
    · exact ⟨(feasibility_test hM hMN hP _).mpr hfeas, ih.2⟩
    · have hlt : maxMinSpacing M N P <
          ((bisectionInterval M N P k).1 + (bisectionInterval M N P k).2) / 2 :=
        lt_of_not_ge fun hge ↦ hfeas ((feasibility_test hM hMN hP _).mp hge)
      exact ⟨ih.1, hlt.le⟩

/-- Nested monotonicity of left endpoints `a_k`. -/
theorem bisectionInterval_fst_monotone {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hP : Monotone P) :
    Monotone (fun k ↦ (bisectionInterval M N P k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hle : (bisectionInterval M N P k).1 ≤ (bisectionInterval M N P k).2 :=
    (mem_Icc_bisectionInterval hM hMN hP k).1.trans (mem_Icc_bisectionInterval hM hMN hP k).2
  rw [bisectionInterval_succ]
  dsimp only
  split_ifs
  · linarith
  · exact le_rfl

/-- Nested antitonicity of right endpoints `b_k`. -/
theorem bisectionInterval_snd_antitone {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hP : Monotone P) :
    Antitone (fun k ↦ (bisectionInterval M N P k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hle : (bisectionInterval M N P k).1 ≤ (bisectionInterval M N P k).2 :=
    (mem_Icc_bisectionInterval hM hMN hP k).1.trans (mem_Icc_bisectionInterval hM hMN hP k).2
  rw [bisectionInterval_succ]
  dsimp only
  split_ifs
  · exact le_rfl
  · linarith

/-- Geometric contraction of the bisection interval width:
`b_k - a_k = ((P N - P 0) / M) / 2 ^ k`. -/
theorem bisectionInterval_width (M N : ℕ) (P : ℕ → ℝ) (k : ℕ) :
    (bisectionInterval M N P k).2 - (bisectionInterval M N P k).1 =
      ((P N - P 0) / M) / 2 ^ k := by
  induction k with
  | zero => simp [bisectionInterval_zero]
  | succ k ih =>
    rw [bisectionInterval_succ]
    dsimp only
    split_ifs
    · calc
        (bisectionInterval M N P k).2 -
            ((bisectionInterval M N P k).1 + (bisectionInterval M N P k).2) / 2
            = ((bisectionInterval M N P k).2 - (bisectionInterval M N P k).1) / 2 := by ring
        _ = (((P N - P 0) / M) / 2 ^ k) / 2 := by rw [ih]
        _ = ((P N - P 0) / M) / 2 ^ (k + 1) := by rw [div_div, ← pow_succ]
    · calc
        ((bisectionInterval M N P k).1 + (bisectionInterval M N P k).2) / 2 -
            (bisectionInterval M N P k).1
            = ((bisectionInterval M N P k).2 - (bisectionInterval M N P k).1) / 2 := by ring
        _ = (((P N - P 0) / M) / 2 ^ k) / 2 := by rw [ih]
        _ = ((P N - P 0) / M) / 2 ^ (k + 1) := by rw [div_div, ← pow_succ]

/-- Explicit midpoint error bound after `k` steps:
`|bisectionApprox M N P k - maxMinSpacing M N P| ≤ ((P N - P 0) / M) / 2 ^ (k + 1)`. -/
theorem abs_bisectionApprox_sub_maxMinSpacing_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {P : ℕ → ℝ} (hP : Monotone P) (k : ℕ) :
    |bisectionApprox M N P k - maxMinSpacing M N P| ≤ ((P N - P 0) / M) / 2 ^ (k + 1) := by
  have hmem := mem_Icc_bisectionInterval hM hMN hP k
  have hw := bisectionInterval_width M N P k
  rw [bisectionApprox_def, abs_le]
  have hw_next : ((bisectionInterval M N P k).2 - (bisectionInterval M N P k).1) / 2 =
      ((P N - P 0) / M) / 2 ^ (k + 1) := by
    rw [hw, div_div, ← pow_succ]
  constructor <;> linarith [hmem.1, hmem.2, hw_next]

/-- Convergence of the bisection midpoint sequence to `maxMinSpacing M N P`. -/
theorem tendsto_bisectionApprox {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) {P : ℕ → ℝ}
    (hP : Monotone P) :
    Tendsto (bisectionApprox M N P) atTop (𝓝 (maxMinSpacing M N P)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun k ↦ norm_nonneg _)
    (fun k ↦ by
      simpa only [Real.norm_eq_abs] using abs_bisectionApprox_sub_maxMinSpacing_le hM hMN hP k) ?_
  have hhalf : Tendsto (fun k : ℕ ↦ (((P N - P 0) / M) / 2) * (1 / 2 : ℝ) ^ k)
      atTop (𝓝 ((((P N - P 0) / M) / 2) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at hhalf
  refine hhalf.congr fun k ↦ ?_
  rw [pow_succ', one_div, inv_pow, ← div_eq_mul_inv, div_div]

/-- Approximately optimal greedy selection at the final feasible left endpoint `(bisectionInterval
M N P k).1` (L948–951): it is admissible in `I_{M,N}` and achieves minimal spacing within
`((P N - P 0) / M) / 2 ^ k` of `maxMinSpacing M N P`. -/
theorem greedySelection_bisection_left_admissible {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {P : ℕ → ℝ} (hP : Monotone P) (k : ℕ) :
    greedySelection P (bisectionInterval M N P k).1 M N ∈ admissibleSelections M N ∧
      maxMinSpacing M N P - ((P N - P 0) / M) / 2 ^ k ≤
        selectionMinSpacing M P (greedySelection P (bisectionInterval M N P k).1 M N) ∧
      selectionMinSpacing M P (greedySelection P (bisectionInterval M N P k).1 M N) ≤
        maxMinSpacing M N P := by
  have hmem := mem_Icc_bisectionInterval hM hMN hP k
  have hfeas : greedyIndices P (bisectionInterval M N P k).1 M ≤ (N : ℕ∞) :=
    (feasibility_test hM hMN hP _).mp hmem.1
  obtain ⟨hadm, hge⟩ := greedySelection_admissible_and_le hM hP hfeas
  have hw := bisectionInterval_width M N P k
  refine ⟨hadm, ?_, selectionMinSpacing_le_maxMinSpacing hM hMN P hadm⟩
  linarith [hmem.2]

/-! ### Joint non-vacuity witnesses (Figure 1 and geometric gaps) -/

/-- Deterministic point configuration modeling Figure 1 (`selectionhq.pdf`, `N = 7`, `M = 4`):
`(P_0, ..., P_7) = (0, 19, 26, 65, 67, 78, 89, 100)`, with unique optimal spacing `P_5 - P_3 = 13`
attained by `(0, 1, 3, 5, 7)` and `(0, 2, 3, 5, 7)`. -/
def fig1Config : ℕ → ℝ
  | 0 => 0
  | 1 => 19
  | 2 => 26
  | 3 => 65
  | 4 => 67
  | 5 => 78
  | 6 => 89
  | n + 7 => 100 + 11 * (n : ℝ)

/-- First optimal selection `(0, 1, 3, 5, 7)` in Figure 1 (`selectionhq.pdf`). -/
def fig1Opt1 : Fin 5 → ℕ := ![0, 1, 3, 5, 7]

/-- Second optimal selection `(0, 2, 3, 5, 7)` in Figure 1 (`selectionhq.pdf`). -/
def fig1Opt2 : Fin 5 → ℕ := ![0, 2, 3, 5, 7]

/-- `fig1Config` is strictly increasing on all of `ℕ`. -/
theorem strictMono_fig1Config : StrictMono fig1Config := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => norm_num [fig1Config]
  | k + 7 =>
    simp only [fig1Config]
    change 100 + 11 * (k : ℝ) < 100 + 11 * ((k + 1 : ℕ) : ℝ)
    push_cast
    linarith

private lemma fig1_selectionMinSpacing_le {i : Fin 5 → ℕ} (hi : i ∈ admissibleSelections 4 7) :
    selectionMinSpacing 4 fig1Config i ≤ 13 := by
  have hi' := mem_admissibleSelections.mp hi
  have h0 : i 0 = 0 := isAdmissibleSelection_zero_eq hi'
  have h4 : i 4 = 7 := isAdmissibleSelection_last_eq hi'
  have hstrict := isAdmissibleSelection_strictMono hi'
  have h01 : i 0 < i 1 := hstrict (by decide)
  have h12 : i 1 < i 2 := hstrict (by decide)
  have h23 : i 2 < i 3 := hstrict (by decide)
  have h34 : i 3 < i 4 := hstrict (by decide)
  have hle (j : Fin 4) : selectionMinSpacing 4 fig1Config i ≤
      fig1Config (i j.succ) - fig1Config (i j.castSucc) :=
    selectionMinSpacing_le (by omega) fig1Config i j
  by_cases h6 : i 3 = 6
  · have h := hle 3
    rw [show (3 : Fin 4).succ = 4 from rfl, show (3 : Fin 4).castSucc = 3 from rfl, h4, h6] at h
    have hv : fig1Config 7 - fig1Config 6 = 11 := by norm_num [fig1Config]
    linarith
  · by_cases hi1 : 3 ≤ i 1
    · have hi1_eq : i 1 = 3 := by omega
      have hi2_eq : i 2 = 4 := by omega
      have h := hle 1
      rw [show (1 : Fin 4).succ = 2 from rfl, show (1 : Fin 4).castSucc = 1 from rfl,
        hi1_eq, hi2_eq] at h
      have hv : fig1Config 4 - fig1Config 3 = 2 := by norm_num [fig1Config]
      linarith
    · by_cases hi2 : i 2 ≤ 2
      · have hi1_eq : i 1 = 1 := by omega
        have hi2_eq : i 2 = 2 := by omega
        have h := hle 1
        rw [show (1 : Fin 4).succ = 2 from rfl, show (1 : Fin 4).castSucc = 1 from rfl,
          hi1_eq, hi2_eq] at h
        have hv : fig1Config 2 - fig1Config 1 = 7 := by norm_num [fig1Config]
        linarith
      · have h23_cases : (i 2 = 3 ∧ i 3 = 4) ∨ (i 2 = 4 ∧ i 3 = 5) ∨ (i 2 = 3 ∧ i 3 = 5) := by
          omega
        have h := hle 2
        rw [show (2 : Fin 4).succ = 3 from rfl, show (2 : Fin 4).castSucc = 2 from rfl] at h
        rcases h23_cases with ⟨h2e, h3e⟩ | ⟨h2e, h3e⟩ | ⟨h2e, h3e⟩
        · rw [h2e, h3e] at h
          have hv : fig1Config 4 - fig1Config 3 = 2 := by norm_num [fig1Config]
          linarith
        · rw [h2e, h3e] at h
          have hv : fig1Config 5 - fig1Config 4 = 11 := by norm_num [fig1Config]
          linarith
        · rw [h2e, h3e] at h
          have hv : fig1Config 5 - fig1Config 3 = 13 := by norm_num [fig1Config]
          linarith

/-- Figure 1 optimal spacing (`N = 7, M = 4`): `maxMinSpacing 4 7 fig1Config = 13`. -/
theorem maxMinSpacing_fig1Config : maxMinSpacing 4 7 fig1Config = 13 := by
  have h1 : fig1Opt1 ∈ admissibleSelections 4 7 := by
    rw [mem_admissibleSelections, isAdmissibleSelection_def]
    refine ⟨rfl, ?_, rfl⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [fig1Opt1]
  have hs1 : selectionMinSpacing 4 fig1Config fig1Opt1 = 13 := by
    rw [selectionMinSpacing_of_pos (by omega)]
    refine le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))) (by
      norm_num [fig1Opt1, fig1Config])) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> norm_num [fig1Opt1, fig1Config]
  refine le_antisymm ?_ ?_
  · rw [maxMinSpacing_of_le (by omega) (by omega)]
    exact Finset.sup'_le _ _ fun i hi ↦ fig1_selectionMinSpacing_le hi
  · rw [← hs1]
    exact selectionMinSpacing_le_maxMinSpacing (by omega) (by omega) fig1Config h1

/-- Joint deterministic witness for Figure 1 (`selectionhq.pdf`, `N = 7, M = 4`): both
`(0, 1, 3, 5, 7)` and `(0, 2, 3, 5, 7)` are admissible optimal selections achieving
`P_5 - P_3 = 13`, and `greedySelection fig1Config 13 4 7` recovers `(0, 1, 3, 5, 7)`. -/
theorem fig1_opt_witness :
    fig1Opt1 ∈ admissibleSelections 4 7 ∧
      fig1Opt2 ∈ admissibleSelections 4 7 ∧
      selectionMinSpacing 4 fig1Config fig1Opt1 = fig1Config 5 - fig1Config 3 ∧
      selectionMinSpacing 4 fig1Config fig1Opt2 = fig1Config 5 - fig1Config 3 ∧
      greedySelection fig1Config 13 4 7 = fig1Opt1 := by
  have h1 : fig1Opt1 ∈ admissibleSelections 4 7 := by
    rw [mem_admissibleSelections, isAdmissibleSelection_def]
    refine ⟨rfl, ?_, rfl⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [fig1Opt1]
  have h2 : fig1Opt2 ∈ admissibleSelections 4 7 := by
    rw [mem_admissibleSelections, isAdmissibleSelection_def]
    refine ⟨rfl, ?_, rfl⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [fig1Opt2]
  have hs1 : selectionMinSpacing 4 fig1Config fig1Opt1 = fig1Config 5 - fig1Config 3 := by
    rw [selectionMinSpacing_of_pos (by omega)]
    refine le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))) (by
      norm_num [fig1Opt1, fig1Config])) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> norm_num [fig1Opt1, fig1Config]
  have hs2 : selectionMinSpacing 4 fig1Config fig1Opt2 = fig1Config 5 - fig1Config 3 := by
    rw [selectionMinSpacing_of_pos (by omega)]
    refine le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))) (by
      norm_num [fig1Opt2, fig1Config])) (Finset.le_inf' _ _ fun j _ ↦ ?_)
    fin_cases j <;> norm_num [fig1Opt2, fig1Config]
  have hg1 : greedyIndices fig1Config 13 1 = (1 : ℕ∞) := by
    rw [greedyIndices_one, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, nextCrossing_eq_coe_iff]
    refine ⟨by omega, by norm_num [fig1Config], fun k hk0 hk1 ↦ by omega⟩
  have hg2 : greedyIndices fig1Config 13 2 = (3 : ℕ∞) := by
    rw [greedyIndices_succ, hg1]
    change nextCrossing fig1Config 13 1 = ((3 : ℕ) : ℕ∞)
    rw [nextCrossing_eq_coe_iff]
    refine ⟨by omega, by norm_num [fig1Config], fun k hk1 hk3 ↦ ?_⟩
    obtain rfl : k = 2 := by omega
    norm_num [fig1Config]
  have hg3 : greedyIndices fig1Config 13 3 = (5 : ℕ∞) := by
    rw [greedyIndices_succ, hg2]
    change nextCrossing fig1Config 13 3 = ((5 : ℕ) : ℕ∞)
    rw [nextCrossing_eq_coe_iff]
    refine ⟨by omega, by norm_num [fig1Config], fun k hk3 hk5 ↦ ?_⟩
    obtain rfl : k = 4 := by omega
    norm_num [fig1Config]
  refine ⟨h1, h2, hs1, hs2, ?_⟩
  ext r
  fin_cases r
  · simp [fig1Opt1]
  · simp [greedySelection_of_lt, hg1, fig1Opt1]
  · simp [greedySelection_of_lt, hg2, fig1Opt1]
  · simp [greedySelection_of_lt, hg3, fig1Opt1]
  · change greedySelection fig1Config 13 4 7 (Fin.last 4) = fig1Opt1 4
    rw [greedySelection_last]
    rfl

/-- Explicit bisection trace witness on `fig1Config` (`N = 7, M = 4`): initial interval `(0, 25)`
refines to `(25 / 2, 25)` at step 1 and `(25 / 2, 75 / 4)` at step 2, enclosing `S^* = 13` at
every step. -/
theorem fig1_bisection_witness :
    (∀ k : ℕ, (13 : ℝ) ∈ Set.Icc (bisectionInterval 4 7 fig1Config k).1
        (bisectionInterval 4 7 fig1Config k).2) ∧
      bisectionInterval 4 7 fig1Config 1 = (25 / 2, 25) ∧
      bisectionInterval 4 7 fig1Config 2 = (25 / 2, 75 / 4) ∧
      |bisectionApprox 4 7 fig1Config 2 - 13| ≤ 25 / 8 := by
  have hmono : Monotone fig1Config := strictMono_fig1Config.monotone
  have hIcc : ∀ k : ℕ, (13 : ℝ) ∈ Set.Icc (bisectionInterval 4 7 fig1Config k).1
      (bisectionInterval 4 7 fig1Config k).2 := by
    intro k
    simpa only [maxMinSpacing_fig1Config] using
      mem_Icc_bisectionInterval (M := 4) (N := 7) (by omega) (by omega) hmono k
  have h0 : bisectionInterval 4 7 fig1Config 0 = (0, 25) := by
    rw [bisectionInterval_zero]
    norm_num [fig1Config]
  have hfeas1 : greedyIndices fig1Config ((0 + 25) / 2) 4 ≤ ((7 : ℕ) : ℕ∞) := by
    rw [← feasibility_test (by omega) (by omega) hmono, maxMinSpacing_fig1Config]
    norm_num
  have h1 : bisectionInterval 4 7 fig1Config 1 = (25 / 2, 25) := by
    rw [bisectionInterval_succ, h0]
    dsimp only
    simp only [hfeas1, ↓reduceIte]
    norm_num
  have hfeas2 : ¬ greedyIndices fig1Config ((25 / 2 + 25) / 2) 4 ≤ ((7 : ℕ) : ℕ∞) := by
    rw [← feasibility_test (by omega) (by omega) hmono, maxMinSpacing_fig1Config]
    norm_num
  have h2 : bisectionInterval 4 7 fig1Config 2 = (25 / 2, 75 / 4) := by
    rw [bisectionInterval_succ, h1]
    dsimp only
    simp only [hfeas2, ↓reduceIte]
    norm_num
  have herr : |bisectionApprox 4 7 fig1Config 2 - 13| ≤ 25 / 8 := by
    rw [bisectionApprox_def, h2]
    norm_num
  exact ⟨hIcc, h1, h2, herr⟩

/-- Joint non-vacuity witness for geometric gaps (Section 4.3): an explicit probability space
supporting i.i.d. shifted geometric increments with parameter `p = 1 / 2 ∈ (0, 1)`, where
`ℙ(S^* ≥ 2) = Bin(2, 1 / 2)([0, 1]) = 3 / 4 ∈ (0, 1)` for `(M, N) = (2, 3)`. -/
theorem exists_shiftedGeometric_maxMinSpacing_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (p : unitInterval) (Tnat : ℕ → Ω → ℕ) (T : ℕ → Ω → ℝ),
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      (∀ n, Measurable (Tnat n)) ∧
      iIndepFun Tnat P ∧
      (∀ n, HasLaw (Tnat n) (shiftedGeometricMeasure p) P) ∧
      (∀ n ω, T n ω = (Tnat n ω : ℝ)) ∧
      (∀ n, Measurable (T n)) ∧
      iIndepFun T P ∧
      (∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) ∧
      HasLaw (fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) (2 : ℝ) - 1) (binomial 1 p) P ∧
      P.real {ω | (2 : ℝ) ≤ maxMinSpacing 2 3 (walkPos fun j ↦ T j ω)} = 3 / 4 ∧
      (binomial (2 * (2 - 1)) p).real (Set.Iic (3 - 2)) = 3 / 4 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp0 : 0 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ shiftedGeometricMeasure p
  let Tnat : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
  let T : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦ (ω n : ℝ)
  have hTnat : ∀ n, Measurable (Tnat n) := fun n ↦ measurable_pi_apply n
  have hindep_nat : iIndepFun Tnat P := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hlaw_nat : ∀ n, HasLaw (Tnat n) (shiftedGeometricMeasure p) P := fun n ↦
    ⟨(hTnat n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hT : ∀ n, Measurable (T n) := fun n ↦ Measurable.of_discrete.comp (hTnat n)
  have hindep : iIndepFun T P :=
    hindep_nat.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw : ∀ n, HasLaw (T n) ((shiftedGeometricMeasure p).map (Nat.cast : ℕ → ℝ)) P := fun n ↦
    (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
      (hlaw_nat n)
  have hfp := hasLaw_firstPassageNat_sub_one_shiftedGeometric hT hindep hlaw hp0 (s := 2) (by omega)
  have htail := maxMinSpacing_ge_shiftedGeometric_eq_sum hT hindep hlaw hp0 (M := 2) (N := 3)
    (s := 2) (by omega) (by omega) (by omega)
  have hbin := maxMinSpacing_ge_shiftedGeometric_eq_binomial hT hindep hlaw hp0 (M := 2) (N := 3)
    (s := 2) (by omega) (by omega) (by omega)
  have hval : (∑ k ∈ Finset.range (3 - 2 + 1),
      ((2 * (2 - 1)).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (2 * (2 - 1) - k)) = 3 / 4 := by
    norm_num [Finset.sum_range_succ, p]
  refine ⟨ℕ → ℕ, inferInstance, P, inferInstance, p, Tnat, T, hp0, hp1, hTnat, hindep_nat,
    hlaw_nat, fun _ _ ↦ rfl, hT, hindep, hlaw, hfp, htail.trans hval, ?_⟩
  rw [← hbin, htail, hval]

end Papers.arxiv_2606_04837
