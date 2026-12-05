module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08712.GenealogicalCriterion

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weighted Generation Functional, Moment Identities, and Subharmonic Extinction

This module establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the weighted generation functional, its first-moment recursions, and the unified subharmonic and
critical extinction theorem for the continuous-time branching random walk on `ℤ` and its
restrictions to subsets `S ⊆ ℤ` (in particular `I_N = {-N, ..., N}`) in `arXiv:2602.08712`.

Using the weighted generation functional `weightedGenSumENN` associated with a positive spatial
test function `φ : ℤ → ℝ`, we prove:
1. Local offspring first and second moments (`lintegral_childCountDir`,
   `lintegral_sq_natChildCountDir`), the `L²` Cauchy–Schwarz inequality on `ℝ≥0∞`, and
   strictly positive zero-offspring probability (`measure_hasZeroChildren_pos`).
2. First-moment subharmonic upper bounds (`lintegral_weightedGenSumENN_le`) and eigenfunction
   identities (`lintegral_weightedGenSumENN_eq`) across generations.
3. Unified almost-sure extinction (`diesOutOn_of_subharmonic` and
   `measure_diesOutOn_eq_one_of_subharmonic`) whenever `φ` is uniformly positive and subharmonic
   (`ρ ≤ 1`), covering both subcritical and critical regimes via Markov's inequality,
   disjoint-generation independence, and Borel–Cantelli summability.

## Main declarations

* `Papers.«arxiv-2602.08712».weightedGenSumENN`,
  `Papers.«arxiv-2602.08712».lintegral_weightedGenSumENN_le`,
  `Papers.«arxiv-2602.08712».lintegral_weightedGenSumENN_eq`: weighted generation functional and
  its first-moment bounds and identities.
* `Papers.«arxiv-2602.08712».diesOutOn_of_subharmonic`,
  `Papers.«arxiv-2602.08712».measure_diesOutOn_eq_one_of_subharmonic`: unified subcritical and
  critical extinction for uniformly positive subharmonic functions.

## Source correspondence

* Section 4.3 (`main_15.tex`, lines 107–140): subcritical (`λ < λ_c(N)`) and critical
  (`λ = λ_c(N)`) extinction on `ℤ` and `I_N`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2602_08712

/-! ### 1. Local Offspring Moments, Zero-Offspring Positivity, and Second-Moment Helpers -/

private lemma measurePreserving_eval_clockStreamMeasure (k : ℕ) :
    MeasurePreserving (fun w : ℕ → ℝ ↦ w k)
      clockStreamMeasure (ProbabilityTheory.expMeasure 1) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [clockStreamMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k

private lemma measurePreserving_eval_singleTreeMeasure (u : List BrwStep) :
    MeasurePreserving (fun ω : SingleTreeSample ↦ ω u) singleTreeMeasure nodeLocalMeasure := by
  rw [singleTreeMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : List BrwStep ↦ nodeLocalMeasure) u

private lemma lintegral_exp_neg_partialInterarrivalSum {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∫⁻ w : ℕ → ℝ, ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w))
      ∂clockStreamMeasure = (ENNReal.ofReal (1 / (1 + c))) ^ n := by
  induction n with
  | zero =>
    simp only [partialInterarrivalSum_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one, pow_zero]
  | succ n ih =>
    have hsplit : (fun w : ℕ → ℝ ↦
          ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum (n + 1) w))) =
        (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w))) *
          (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * max (w n) 0))) := by
      ext w
      rw [Pi.mul_apply, partialInterarrivalSum_succ, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    have hind_pref : IndepFun (fun w (i : Fin n) ↦ w i.1) (fun w : ℕ → ℝ ↦ w n)
        clockStreamMeasure := by
      rw [clockStreamMeasure_def]
      exact (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)).indepFun_prefix
        (fun i ↦ measurable_pi_apply i) n
    have hφ : Measurable fun z : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp (-c * ∑ j : Fin n, max (z j) 0)) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp (measurable_const_mul (-c) |>.comp
        (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).max measurable_const)))
    have hψ : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-c * max x 0)) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (measurable_const_mul (-c) |>.comp (measurable_id.max measurable_const)))
    have hind_fn : IndepFun
        (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w)))
        (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * max (w n) 0))) clockStreamMeasure := by
      have hcomp : (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w))) =
          (fun z : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (-c * ∑ j : Fin n, max (z j) 0))) ∘
            (fun w (i : Fin n) ↦ w i.1) := by
        ext w; simp only [Function.comp_apply, partialInterarrivalSum_def]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ max (w j) 0) n]
      rw [hcomp]
      exact hind_pref.comp hφ hψ
    have hm1 : Measurable fun w : ℕ → ℝ ↦
        ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w)) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (measurable_const_mul (-c) |>.comp (measurable_partialInterarrivalSum n)))
    have hm2 : Measurable fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * max (w n) 0)) :=
      hψ.comp (measurable_pi_apply n)
    have hbase : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-c * max x 0))
        ∂(ProbabilityTheory.expMeasure 1) = ENNReal.ofReal (1 / (1 + c)) := by
      have hc1 : -c < 1 := by linarith
      have hint : Integrable (fun x : ℝ ↦ Real.exp (-c * x)) (ProbabilityTheory.expMeasure 1) :=
        (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr hc1
      have hae : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-c * max x 0)))
          =ᵐ[ProbabilityTheory.expMeasure 1]
          fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-c * x)) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
        rw [max_eq_left hx.le]
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have hmgf : ∫ x : ℝ, Real.exp (-c * x) ∂(ProbabilityTheory.expMeasure 1) =
          ProbabilityTheory.mgf id (ProbabilityTheory.expMeasure 1) (-c) := rfl
      rw [hmgf, TauCeti.Probability.mgf_id_expMeasure one_pos hc1]
      ring_nf
    rw [hsplit,
      ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind_fn,
      ih, (measurePreserving_eval_clockStreamMeasure n).lintegral_comp hψ, hbase, pow_succ]

private lemma measure_birthArrivalAge_lt_nodeLifetime {lam : ℝ} (hlam : 0 < lam)
    (dir : Bool) (k : ℕ) :
    nodeLocalMeasure {loc : NodeLocalSample | birthArrivalAge lam loc dir k < nodeLifetime loc} =
      (ENNReal.ofReal (lam / (lam + 1))) ^ (k + 1) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let pair : NodeLocalSample → ℝ × (ℕ → ℝ) := fun loc ↦ (nodeLifetime loc, dirStream loc dir)
  have hpair : HasLaw pair ((ProbabilityTheory.expMeasure 1).prod clockStreamMeasure)
      nodeLocalMeasure :=
    (indepFun_nodeLifetime_dirStream dir).hasLaw_prod hasLaw_nodeLifetime
      (measurePreserving_dirStream dir).hasLaw
  let E : Set (ℝ × (ℕ → ℝ)) := {p | partialInterarrivalSum (k + 1) p.2 / lam < p.1}
  have hE_meas : MeasurableSet E := measurableSet_lt
    (((measurable_partialInterarrivalSum (k + 1)).comp measurable_snd).div_const lam)
    measurable_fst
  have hpre : {loc : NodeLocalSample | birthArrivalAge lam loc dir k < nodeLifetime loc} =
      pair ⁻¹' E := by
    ext loc
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, pair, birthArrivalAge_def, ite_eq_left hlam]
  rw [hpre, ← Measure.map_apply (measurable_nodeLifetime.prodMk (measurable_dirStream dir)) hE_meas,
    hpair.map_eq, Measure.prod_apply_symm hE_meas]
  have hslice (w : ℕ → ℝ) :
      (ProbabilityTheory.expMeasure 1) ((fun x ↦ (x, w)) ⁻¹' E) =
        ENNReal.ofReal (Real.exp (-(1 / lam) * partialInterarrivalSum (k + 1) w)) := by
    have hset : (fun x ↦ (x, w)) ⁻¹' E = Set.Ioi (partialInterarrivalSum (k + 1) w / lam) := by
      ext x; simp [E]
    have hnonneg : 0 ≤ partialInterarrivalSum (k + 1) w / lam :=
      div_nonneg (partialInterarrivalSum_nonneg _ _) hlam.le
    rw [hset, TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left hnonneg]
    congr 2; ring
  simp_rw [hslice]
  rw [lintegral_exp_neg_partialInterarrivalSum (div_nonneg zero_le_one hlam.le) (k + 1)]
  congr 2; field_simp [hlam.ne']

/-- First moment of directional offspring count during a node's lifetime is `λ`. -/
theorem lintegral_childCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∫⁻ loc : NodeLocalSample, childCountDir lam loc dir ∂nodeLocalMeasure =
      ENNReal.ofReal lam := by
  have hm (k : ℕ) : Measurable fun loc : NodeLocalSample ↦
      if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite ((MeasurableSet.const (0 < lam)).inter
      (measurableSet_lt (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime))
      measurable_const measurable_const
  simp_rw [childCountDir_def]
  rw [lintegral_tsum fun k ↦ (hm k).aemeasurable]
  have hterm (k : ℕ) :
      (∫⁻ loc : NodeLocalSample,
        if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0
        ∂nodeLocalMeasure) = (ENNReal.ofReal (lam / (lam + 1))) ^ (k + 1) := by
    have heq : (fun loc : NodeLocalSample ↦
        if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0) =
        {loc : NodeLocalSample | birthArrivalAge lam loc dir k < nodeLifetime loc}.indicator 1 := by
      ext loc; by_cases h : birthArrivalAge lam loc dir k < nodeLifetime loc <;> simp [hlam, h]
    rw [heq, lintegral_indicator_one (measurableSet_lt (measurable_birthArrivalAge lam dir k)
      measurable_nodeLifetime), measure_birthArrivalAge_lt_nodeLifetime hlam dir k]
  simp_rw [hterm, ENNReal.tsum_geometric_add_one]
  have hr_eq : 1 - ENNReal.ofReal (lam / (lam + 1)) = ENNReal.ofReal (1 / (lam + 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; field_simp; ring
  rw [hr_eq, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 1 / (lam + 1)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam / (lam + 1))]
  congr 1; field_simp

private lemma ae_finite_children_dir_nodeLocal {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∀ᵐ loc ∂nodeLocalMeasure,
      {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.Finite := by
  have hae := (measurePreserving_dirStream dir).quasiMeasurePreserving.ae
    (ae_tendsto_arrival_clockStreamMeasure hlam)
  filter_upwards [hae] with loc hloc
  rw [Filter.tendsto_atTop_atTop] at hloc
  obtain ⟨N, hN⟩ := hloc ⟨max (nodeLifetime loc) 0, le_max_right _ _⟩
  refine (Finset.range (N + 1)).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  rw [Set.mem_ofPred_eq] at hk
  by_contra hge
  push Not at hge
  have h1 : nodeLifetime loc ≤
      (TauCeti.Probability.arrival
        (fun j (u : ℕ → ℝ) ↦ Real.toNNReal (u j / lam)) (k + 1)
        (dirStream loc dir) : ℝ) :=
    (le_max_left _ _).trans (NNReal.coe_le_coe.mpr (hN (k + 1) (by omega)))
  have h2 : (TauCeti.Probability.arrival
        (fun j (u : ℕ → ℝ) ↦ Real.toNNReal (u j / lam)) (k + 1)
        (dirStream loc dir) : ℝ) = birthArrivalAge lam loc dir k := by
    rw [← coe_arrival_dirStream_eq_birthArrivalAge hlam loc dir k]
    simp only [TauCeti.Probability.arrival_def]
  linarith

private lemma natCast_natChildCountDir_of_finite {lam : ℝ} {loc : NodeLocalSample} {dir : Bool}
    (hfin : {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.Finite) :
    (natChildCountDir lam loc dir : ℝ≥0∞) = childCountDir lam loc dir := by
  rw [natChildCountDir_def, childCountDir_def, ← hfin.coe_toFinset]
  simp only [Set.ncard_coe_finset]
  rw [tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ by
    have hk' : ¬(0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc) := by
      simpa [Set.Finite.mem_toFinset] using hk
    simp [hk']]
  have hcongr : ∑ k ∈ hfin.toFinset,
      (if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0) =
      ∑ _k ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' : 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc := by
        simpa [Set.Finite.mem_toFinset] using hk
      simp [hk']
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Almost-sure equality between `natChildCountDir` and `childCountDir` in `ℝ≥0∞`. -/
theorem ae_natChildCountDir_eq_childCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    (fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ≥0∞)) =ᵐ[nodeLocalMeasure]
      fun loc ↦ childCountDir lam loc dir := by
  filter_upwards [ae_finite_children_dir_nodeLocal hlam dir] with loc hfin
  exact natCast_natChildCountDir_of_finite hfin

/-- Borel measurability of `natChildCountDir lam · dir`. -/
theorem measurable_natChildCountDir (lam : ℝ) (dir : Bool) :
    Measurable fun loc : NodeLocalSample ↦ natChildCountDir lam loc dir := by
  have hchild : Measurable fun loc : NodeLocalSample ↦ childCountDir lam loc dir :=
    Measurable.tsum fun k ↦ Measurable.ite
      ((MeasurableSet.const (0 < lam)).inter
        (measurableSet_lt (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime))
      measurable_const measurable_const
  have hfun : (fun loc : NodeLocalSample ↦ natChildCountDir lam loc dir) =
      fun loc ↦ Nat.floor (childCountDir lam loc dir).toReal := by
    ext loc
    by_cases hfin :
        {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.Finite
    · rw [← natCast_natChildCountDir_of_finite hfin, ENNReal.toReal_natCast, Nat.floor_natCast]
    · rw [natChildCountDir_def, Set.Infinite.ncard hfin]
      have htop : childCountDir lam loc dir = ⊤ := by
        rw [childCountDir_def, eq_top_iff]
        refine le_of_forall_lt fun c hc ↦ ?_
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hc.ne
        obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hfin M
        refine hM.trans_le ?_
        calc
          (M : ℝ≥0∞) = ∑ _k ∈ s, (1 : ℝ≥0∞) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one, hs_card]
          _ ≤ ∑ k ∈ s, if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then
                1 else 0 :=
              Finset.sum_le_sum fun k hk ↦ by
                have hk' := hs_sub hk; rw [Set.mem_ofPred_eq] at hk'; rw [ite_eq_left hk']
          _ ≤ ∑' k : ℕ, if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then
                1 else 0 := sum_le_tsum s
      rw [htop, ENNReal.toReal_top, Nat.floor_zero]
  rw [hfun]
  have hfloor : Measurable (Nat.floor : ℝ → ℕ) := by
    refine measurable_to_countable' fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      rw [show (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio 1 by ext x; simp]
      exact measurableSet_Iio
    · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        constructor
        · intro h
          have hpos : 0 ≤ x := by
            by_contra hneg; push Not at hneg
            exact hn (h ▸ Nat.floor_of_nonpos hneg.le)
          simpa using (Nat.floor_eq_iff hpos).mp h
        · intro ⟨h1, h2⟩
          exact (Nat.floor_eq_iff (hn0.trans h1)).mpr ⟨h1, by simpa using h2⟩
      rw [hpre]; exact measurableSet_Ico
  exact hfloor.comp hchild.ennreal_toReal

private lemma tsum_nat_add_one_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, (k : ℝ) * r ^ k = r / (1 - r) ^ 2 := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hs : Summable fun k : ℕ ↦ (k : ℝ) * r ^ k := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs1 : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr0 hr1
  have hs_shift : ∑' k : ℕ, (k : ℝ) * r ^ k =
      r * (∑' k : ℕ, (k : ℝ) * r ^ k) + r * (∑' k : ℕ, r ^ k) := by
    conv_lhs => rw [hs.tsum_eq_zero_add]
    have hterm : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) =
        fun k : ℕ ↦ r * ((k : ℝ) * r ^ k) + r * r ^ k := by
      ext k; push_cast; rw [pow_succ']; ring
    rw [Nat.cast_zero, zero_mul, zero_add, hterm,
      Summable.tsum_add (hs.mul_left r) (hs1.mul_left r), tsum_mul_left, tsum_mul_left]
  have hgeom : ∑' k : ℕ, r ^ k = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  rw [hgeom] at hs_shift
  field_simp [hne] at hs_shift ⊢
  linarith

/-- Second moment of directional offspring count during a node's lifetime is `λ + 2 λ²`. -/
theorem lintegral_sq_natChildCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∫⁻ loc : NodeLocalSample, (natChildCountDir lam loc dir : ℝ≥0∞) ^ 2 ∂nodeLocalMeasure =
      ENNReal.ofReal (lam + 2 * lam ^ 2) := by
  have hae_sq : (fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ≥0∞) ^ 2)
      =ᵐ[nodeLocalMeasure]
      fun loc ↦ ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) := by
    filter_upwards [ae_finite_children_dir_nodeLocal hlam dir] with loc hfin
    let N : ℕ := natChildCountDir lam loc dir
    have hdown : ∀ a b : ℕ, a ≤ b →
        birthArrivalAge lam loc dir b < nodeLifetime loc →
        birthArrivalAge lam loc dir a < nodeLifetime loc := by
      intro a b hab hb
      have hmono : birthArrivalAge lam loc dir a ≤ birthArrivalAge lam loc dir b := by
        rw [birthArrivalAge_def, birthArrivalAge_def, ite_eq_left hlam, ite_eq_left hlam]
        exact div_le_div_of_nonneg_right
          (monotone_partialInterarrivalSum (dirStream loc dir) (Nat.succ_le_succ hab)) hlam.le
      exact hmono.trans_lt hb
    have hset_eq : {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc} =
        (Finset.range N : Set ℕ) := by
      have hcard_fin : hfin.toFinset.card = N := by
        change hfin.toFinset.card = natChildCountDir lam loc dir
        rw [← Set.ncard_coe_finset, hfin.coe_toFinset, natChildCountDir_def]
      have hmem_lt : ∀ k ∈ hfin.toFinset, k < N := by
        intro k hk
        have hsub : Finset.range (k + 1) ⊆ hfin.toFinset := by
          intro j hj
          rw [Finset.mem_range] at hj
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          have hk' : 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc := by
            simpa [Set.Finite.mem_toFinset] using hk
          exact ⟨hlam, hdown j k (Nat.lt_succ_iff.mp hj) hk'.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hcard_fin] at hle
        omega
      have hfin_eq : hfin.toFinset = Finset.range N :=
        Finset.eq_of_subset_of_card_le (fun k hk ↦ Finset.mem_range.mpr (hmem_lt k hk))
          (by rw [Finset.card_range, hcard_fin])
      rw [← hfin_eq, hfin.coe_toFinset]
    have hiff (k : ℕ) : birthArrivalAge lam loc dir k < nodeLifetime loc ↔ k < N := by
      simpa [hlam] using Set.ext_iff.mp hset_eq k
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      have hk' : ¬(birthArrivalAge lam loc dir k < nodeLifetime loc) := by
        rw [hiff k]; simpa using hk
      simp [hk']]
    have hcongr : ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) =
        ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℝ≥0∞) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [(hiff k).mpr (Finset.mem_range.mp hk)]
    rw [hcongr]
    have hnat_sq : ∀ m : ℕ, ∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2 := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    norm_cast
    exact (hnat_sq N).symm
  have hm (k : ℕ) : Measurable fun loc : NodeLocalSample ↦
      ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) :=
    measurable_const.mul (Measurable.ite
      (measurableSet_lt (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime)
      measurable_const measurable_const)
  rw [lintegral_congr_ae hae_sq, lintegral_tsum fun k ↦ (hm k).aemeasurable]
  have hterm (k : ℕ) :
      (∫⁻ loc : NodeLocalSample, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) ∂nodeLocalMeasure) =
      ((2 * k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (lam / (lam + 1))) ^ (k + 1) := by
    rw [lintegral_const_mul _ (Measurable.ite (measurableSet_lt
      (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime)
      measurable_const measurable_const)]
    congr 1
    have heq : (fun loc : NodeLocalSample ↦
        if birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0) =
        {loc | birthArrivalAge lam loc dir k < nodeLifetime loc}.indicator 1 := by
      ext loc; by_cases h : birthArrivalAge lam loc dir k < nodeLifetime loc <;> simp [h]
    rw [heq, lintegral_indicator_one (measurableSet_lt (measurable_birthArrivalAge lam dir k)
      measurable_nodeLifetime), measure_birthArrivalAge_lt_nodeLifetime hlam dir k]
  simp_rw [hterm]
  set r : ℝ := lam / (lam + 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hterm_ofReal (k : ℕ) :
      ((2 * k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal r) ^ (k + 1) =
        ENNReal.ofReal ((2 * (k : ℝ) + 1) * r ^ (k + 1)) := by
    rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast; rfl
  simp_rw [hterm_ofReal]
  have hs_k_base : Summable fun k : ℕ ↦ (k : ℝ) * r ^ k := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs_k : Summable fun k : ℕ ↦ (2 * r) * ((k : ℝ) * r ^ k) := hs_k_base.mul_left (2 * r)
  have hs_g : Summable fun k : ℕ ↦ r * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hsplit : (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * r ^ (k + 1)) =
      fun k : ℕ ↦ (2 * r) * ((k : ℝ) * r ^ k) + r * r ^ k := by
    ext k; rw [pow_succ']; ring
  have hs_real : Summable fun k : ℕ ↦ (2 * (k : ℝ) + 1) * r ^ (k + 1) := by
    rw [hsplit]; exact hs_k.add hs_g
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs_real]
  congr 1
  rw [hsplit, Summable.tsum_add hs_k hs_g, tsum_mul_left, tsum_mul_left,
    tsum_nat_add_one_geom hr0 hr1, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 - r = 1 / (lam + 1) := by dsimp [r]; field_simp; ring
  rw [h1r]; dsimp [r]; field_simp; ring

private lemma measure_hasZeroChildren_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < nodeLocalMeasure {loc : NodeLocalSample | ∀ s : BrwStep,
      ¬(0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc)} := by
  let E0 : Set NodeLocalSample := {loc | nodeLifetime loc ≤ 1}
  let E1 : Set NodeLocalSample := {loc | lam < dirStream loc false 0}
  let E2 : Set NodeLocalSample := {loc | lam < dirStream loc true 0}
  have hsub : E0 ∩ E1 ∩ E2 ⊆
      {loc : NodeLocalSample | ∀ s : BrwStep,
        ¬(0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc)} := by
    rintro loc ⟨⟨hL, hF⟩, hT⟩ ⟨dir, k⟩ ⟨_, hlt⟩
    have hle0 : birthArrivalAge lam loc dir 0 ≤ birthArrivalAge lam loc dir k := by
      rw [birthArrivalAge_def, birthArrivalAge_def, ite_eq_left hlam, ite_eq_left hlam]
      exact div_le_div_of_nonneg_right
        (monotone_partialInterarrivalSum (dirStream loc dir) (Nat.succ_le_succ (Nat.zero_le k)))
        hlam.le
    have h1lt : 1 < birthArrivalAge lam loc dir 0 := by
      rw [birthArrivalAge_def, ite_eq_left hlam, partialInterarrivalSum_succ,
        partialInterarrivalSum_zero, zero_add]
      have hdir : lam < dirStream loc dir 0 := by cases dir <;> assumption
      rw [one_lt_div hlam]
      exact hdir.trans_le (le_max_left _ _)
    have hL' : nodeLifetime loc ≤ 1 := hL
    have hlt' : birthArrivalAge lam loc dir k < nodeLifetime loc := hlt
    linarith
  let sets : (i : Option Bool) → Set (NodeLocalFactor i)
    | none => Set.Iic (1 : ℝ)
    | some _ => (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi lam
  have hinter : E0 ∩ E1 ∩ E2 =
      ⋂ i ∈ ({none, some false, some true} : Finset (Option Bool)),
        nodeLocalComponent i ⁻¹' sets i := by
    ext loc; simp [E0, E1, E2, sets, and_assoc]
  have hmsets : ∀ i ∈ ({none, some false, some true} : Finset (Option Bool)),
      MeasurableSet (sets i) := by
    intro i _
    cases i with
    | none => exact measurableSet_Iic
    | some _ => exact measurableSet_Ioi.preimage (measurable_pi_apply 0)
  have hprod := iIndepFun_nodeLocalComponent.measure_inter_preimage_eq_mul
    ({none, some false, some true} : Finset (Option Bool)) hmsets
  rw [← hinter] at hprod
  have hpos0 : 0 < nodeLocalMeasure E0 := by
    rw [hasLaw_nodeLifetime.measure_eq measurableSet_Iic]
    change 0 < (ProbabilityTheory.expMeasure 1) (Set.Iic (1 : ℝ))
    have hcompl : (ProbabilityTheory.expMeasure 1) (Set.Iic (1 : ℝ)) =
        1 - (ProbabilityTheory.expMeasure 1) (Set.Ioi (1 : ℝ)) := by
      let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
      rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
    rw [hcompl, TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left zero_le_one]
    simp only [mul_one, tsub_pos_iff_lt]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hpos_dir (dir : Bool) :
      0 < nodeLocalMeasure {loc : NodeLocalSample | lam < dirStream loc dir 0} := by
    have hlaw : HasLaw (fun loc : NodeLocalSample ↦ dirStream loc dir 0)
        (ProbabilityTheory.expMeasure 1) nodeLocalMeasure :=
      (measurePreserving_eval_clockStreamMeasure 0).hasLaw.comp
        (measurePreserving_dirStream dir).hasLaw
    rw [hlaw.measure_eq measurableSet_Ioi]
    change 0 < (ProbabilityTheory.expMeasure 1) (Set.Ioi lam)
    rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left hlam.le]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hpos_inter : 0 < nodeLocalMeasure (E0 ∩ E1 ∩ E2) := by
    have hset0 : nodeLocalComponent none ⁻¹' sets none = E0 := by ext loc; simp [E0, sets]
    have hset_dir (dir : Bool) : nodeLocalComponent (some dir) ⁻¹' sets (some dir) =
        {loc : NodeLocalSample | lam < dirStream loc dir 0} := by ext loc; simp [sets]
    rw [hprod, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, hset0, hset_dir false, hset_dir true]
    exact ENNReal.mul_pos hpos0.ne'
      (ENNReal.mul_pos (hpos_dir false).ne' (hpos_dir true).ne').ne'
  exact hpos_inter.trans_le (measure_mono hsub)

/-- Cauchy–Schwarz inequality for `ℝ≥0∞`-valued Lebesgue integrals. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * (∫⁻ a, g a ^ 2 ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
  have hpow : (∫⁻ a, f a * g a ∂μ) ^ (2 : ℝ) ≤
      ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow hholder (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
  norm_num at hpow
  simpa only [ENNReal.rpow_two] using hpow

/-- Product of two `ℝ≥0∞`-valued `tsum`s as a double `tsum` over the product index type. -/
theorem ennreal_tsum_mul_tsum {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 := by
  rw [tsum_prod', ← ENNReal.tsum_mul_right]
  exact tsum_congr fun a ↦ (ENNReal.tsum_mul_left).symm

/-- Elementary `ℝ≥0∞` inequality `(a + b)² ≤ 2 (a² + b²)`. -/
theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  cases a using ENNReal.recTopCoe with
  | top => simp
  | coe a =>
    cases b using ENNReal.recTopCoe with
    | top => simp
    | coe b =>
      norm_cast
      exact_mod_cast (by nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))] :
        ((a : ℝ) + (b : ℝ)) ^ 2 ≤ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2))

/-! ### 2. Weighted Generation Functional and First-Moment Bounds -/

private def listConsEquiv (n : ℕ) :
    {u : List BrwStep // u.length = n + 1} ≃ BrwStep × {v : List BrwStep // v.length = n} where
  toFun
    | ⟨[], hu⟩ => absurd hu (Nat.succ_ne_zero n).symm
    | ⟨s :: v, hu⟩ => (s, ⟨v, Nat.succ.inj hu⟩)
  invFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  left_inv
    | ⟨[], hu⟩ => absurd hu (Nat.succ_ne_zero n).symm
    | ⟨_ :: _, _⟩ => rfl
  right_inv
    | (_, ⟨_, _⟩) => rfl

private def listUnitEquiv : {u : List BrwStep // u.length = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl⟩
  left_inv
    | ⟨[], _⟩ => rfl
    | ⟨_ :: _, hu⟩ => by simp at hu
  right_inv _ := rfl

/-- Total `φ`-weighted mass of generation-`n` individuals born on `S` from a single ancestor at
`x₀` in tree `ω`. -/
def weightedGenSumENN (S : Set ℤ) (lam : ℝ) (φ : ℤ → ℝ) (x₀ : ℤ) (n : ℕ)
    (ω : SingleTreeSample) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  ∑' u : {u : List BrwStep // u.length = n},
    if isBornTree S lam ω x₀ u.1 then ENNReal.ofReal (φ (walkPos x₀ u.1)) else 0

/-- Defining unfolding of `weightedGenSumENN`. -/
theorem weightedGenSumENN_def (S : Set ℤ) (lam : ℝ) (φ : ℤ → ℝ) (x₀ : ℤ) (n : ℕ)
    (ω : SingleTreeSample) :
    weightedGenSumENN S lam φ x₀ n ω =
      let _ := Classical.propDecidable
      ∑' u : {u : List BrwStep // u.length = n},
        if isBornTree S lam ω x₀ u.1 then ENNReal.ofReal (φ (walkPos x₀ u.1)) else 0 := rfl

/-- Base case `n = 0` of `weightedGenSumENN`. -/
@[simp]
theorem weightedGenSumENN_zero (S : Set ℤ) (lam : ℝ) (φ : ℤ → ℝ) (x₀ : ℤ)
    (ω : SingleTreeSample) :
    weightedGenSumENN S lam φ x₀ 0 ω =
      let _ := Classical.propDecidable
      if x₀ ∈ S then ENNReal.ofReal (φ x₀) else 0 := by
  classical
  rw [weightedGenSumENN_def, ← Equiv.tsum_eq listUnitEquiv.symm]
  dsimp [listUnitEquiv]
  simp

/-- One-step genealogical recursion for `weightedGenSumENN` at generation `n + 1`. -/
theorem weightedGenSumENN_succ (S : Set ℤ) (lam : ℝ) (φ : ℤ → ℝ) (x₀ : ℤ) (n : ℕ)
    (ω : SingleTreeSample) :
    weightedGenSumENN S lam φ x₀ (n + 1) ω =
      let _ := Classical.propDecidable
      if x₀ ∈ S ∧ 0 < lam then
        ∑' s : BrwStep,
          (if birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) then (1 : ℝ≥0∞) else 0) *
            weightedGenSumENN S lam φ (x₀ + dirStep s.1) n (treeShift s ω)
      else 0 := by
  classical
  rw [weightedGenSumENN_def, ← Equiv.tsum_eq (listConsEquiv n).symm, tsum_prod']
  by_cases hroot : x₀ ∈ S ∧ 0 < lam
  · rw [ite_eq_left hroot]
    refine tsum_congr fun s ↦ ?_
    rw [weightedGenSumENN_def, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    change (if isBornTree S lam ω x₀ (s :: v.1) then
        ENNReal.ofReal (φ (walkPos x₀ (s :: v.1))) else 0) =
      (if birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) then (1 : ℝ≥0∞) else 0) *
        (if isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) v.1 then
          ENNReal.ofReal (φ (walkPos (x₀ + dirStep s.1) v.1)) else 0)
    rw [isBornTree_cons, walkPos_cons]
    by_cases hage : birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) <;>
      by_cases hv : isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) v.1 <;>
      simp [hroot, hage, hv]
  · rw [ite_eq_right hroot]
    have hzero (s : BrwStep) :
        (∑' v : {v : List BrwStep // v.length = n},
          if isBornTree S lam ω x₀ (s :: v.1) then
            ENNReal.ofReal (φ (walkPos x₀ (s :: v.1))) else 0) = 0 := by
      refine tsum_eq_zero_iff.mpr fun v ↦ ?_
      rw [isBornTree_cons]
      have hnot : ¬(x₀ ∈ S ∧ 0 < lam ∧
          birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) ∧
          isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) v.1) := by tauto
      rw [ite_eq_right hnot]
    exact tsum_eq_zero_iff.mpr hzero

/-- `weightedGenSumENN S lam φ x₀ n` is Borel measurable on `SingleTreeSample`. -/
@[fun_prop]
theorem measurable_weightedGenSumENN (S : Set ℤ) (lam : ℝ) (φ : ℤ → ℝ) (x₀ : ℤ) (n : ℕ) :
    Measurable (weightedGenSumENN S lam φ x₀ n) := by
  classical
  change Measurable fun ω ↦ ∑' u : {u : List BrwStep // u.length = n},
    if isBornTree S lam ω x₀ u.1 then ENNReal.ofReal (φ (walkPos x₀ u.1)) else 0
  exact Measurable.tsum fun u ↦
    Measurable.ite (measurableSet_isBornTree S lam x₀ u.1) measurable_const measurable_const

/-- If `x₀ ∉ S`, `weightedGenSumENN S lam φ x₀ n` has zero expectation. -/
theorem lintegral_weightedGenSumENN_eq_zero_of_notMem {S : Set ℤ} (lam : ℝ) (φ : ℤ → ℝ)
    {x₀ : ℤ} (hx₀ : x₀ ∉ S) (n : ℕ) :
    ∫⁻ ω : SingleTreeSample, weightedGenSumENN S lam φ x₀ n ω ∂singleTreeMeasure = 0 := by
  classical
  have hzero : weightedGenSumENN S lam φ x₀ n = 0 := by
    ext ω
    rw [weightedGenSumENN_def, Pi.zero_apply]
    refine tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun hborn ↦ hx₀ ?_
    have hstays := staysIn_of_isBornTree hborn
    cases hu0 : u.1 with
    | nil => rw [hu0, staysIn_nil] at hstays; exact hstays
    | cons s v => rw [hu0, staysIn_cons] at hstays; exact hstays.1
  simp [hzero]

private lemma lintegral_weightedGenSumENN_succ_step {S : Set ℤ} {lam : ℝ} (hlam : 0 < lam)
    (φ : ℤ → ℝ) {x₀ : ℤ} (hx₀ : x₀ ∈ S) (n : ℕ) :
    ∫⁻ ω : SingleTreeSample, weightedGenSumENN S lam φ x₀ (n + 1) ω ∂singleTreeMeasure =
      ENNReal.ofReal lam * ∑ d : Bool,
        ∫⁻ ω' : SingleTreeSample,
          weightedGenSumENN S lam φ (x₀ + dirStep d) n ω' ∂singleTreeMeasure := by
  classical
  have hm_ind (s : BrwStep) : Measurable fun loc : NodeLocalSample ↦
      if birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite
      (measurableSet_lt (measurable_birthArrivalAge lam s.1 s.2) measurable_nodeLifetime)
      measurable_const measurable_const
  have hm_sum (s : BrwStep) : Measurable fun ω : SingleTreeSample ↦
      (if birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) then (1 : ℝ≥0∞) else 0) *
        weightedGenSumENN S lam φ (x₀ + dirStep s.1) n (treeShift s ω) :=
    ((hm_ind s).comp (measurable_pi_apply [])).mul
      ((measurable_weightedGenSumENN S lam φ (x₀ + dirStep s.1) n).comp (measurable_treeShift s))
  have hterm (s : BrwStep) :
      (∫⁻ ω : SingleTreeSample,
        (if birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) then (1 : ℝ≥0∞) else 0) *
          weightedGenSumENN S lam φ (x₀ + dirStep s.1) n (treeShift s ω) ∂singleTreeMeasure) =
      (∫⁻ loc : NodeLocalSample,
        (if birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc then (1 : ℝ≥0∞) else 0)
        ∂nodeLocalMeasure) *
      (∫⁻ ω' : SingleTreeSample,
        weightedGenSumENN S lam φ (x₀ + dirStep s.1) n ω' ∂singleTreeMeasure) := by
    have hind : IndepFun
        (fun ω : SingleTreeSample ↦
          if birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω []) then (1 : ℝ≥0∞) else 0)
        (fun ω : SingleTreeSample ↦
          weightedGenSumENN S lam φ (x₀ + dirStep s.1) n (treeShift s ω))
        singleTreeMeasure :=
      indepFun_root_treeShift.comp (hm_ind s)
        ((measurable_weightedGenSumENN S lam φ (x₀ + dirStep s.1) n).comp (measurable_pi_apply s))
    have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((hm_ind s).comp (measurable_pi_apply []))
      ((measurable_weightedGenSumENN S lam φ (x₀ + dirStep s.1) n).comp (measurable_treeShift s))
      hind
    dsimp only [Function.comp_def, Pi.mul_apply] at hmul
    rw [hmul, (measurePreserving_eval_singleTreeMeasure []).lintegral_comp (hm_ind s),
      (measurePreserving_treeShift s).lintegral_comp
        (measurable_weightedGenSumENN S lam φ (x₀ + dirStep s.1) n)]
  have hdir_sum (d : Bool) :
      (∑' k : ℕ, ∫⁻ loc : NodeLocalSample,
        (if birthArrivalAge lam loc d k < nodeLifetime loc then (1 : ℝ≥0∞) else 0)
        ∂nodeLocalMeasure) = ENNReal.ofReal lam := by
    have heq (k : ℕ) : (fun loc : NodeLocalSample ↦
        if birthArrivalAge lam loc d k < nodeLifetime loc then (1 : ℝ≥0∞) else 0) =
        fun loc ↦ if 0 < lam ∧ birthArrivalAge lam loc d k < nodeLifetime loc then 1 else 0 := by
      ext loc; simp [hlam]
    have hm (k : ℕ) : Measurable fun loc : NodeLocalSample ↦
        if 0 < lam ∧ birthArrivalAge lam loc d k < nodeLifetime loc then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite ((MeasurableSet.const (0 < lam)).inter
        (measurableSet_lt (measurable_birthArrivalAge lam d k) measurable_nodeLifetime))
        measurable_const measurable_const
    simp_rw [heq]
    rw [← lintegral_tsum fun k ↦ (hm k).aemeasurable]
    exact lintegral_childCountDir hlam d
  simp_rw [weightedGenSumENN_succ, hx₀, hlam, and_self, ite_true]
  rw [lintegral_tsum fun s ↦ (hm_sum s).aemeasurable]
  simp_rw [hterm]
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_right, hdir_sum]
  rw [tsum_fintype, ← Finset.mul_sum]

/-- First-moment subharmonic upper bound: if `φ ≥ 0` on `S` satisfies the subharmonic inequality
`∑ d : Bool, (if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) ≤ ρ * φ x` on `S`, then
the expected generation-`n` `φ`-weighted mass from `x₀ ∈ S` is at most `ρ ^ n * φ x₀`. -/
theorem lintegral_weightedGenSumENN_le {S : Set ℤ} {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ)
    {φ : ℤ → ℝ} (hφ_nonneg : ∀ x ∈ S, 0 ≤ φ x)
    (hsub : ∀ x ∈ S,
      let _ := Classical.propDecidable
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) ≤ ρ * φ x)
    {x₀ : ℤ} (hx₀ : x₀ ∈ S) (n : ℕ) :
    ∫⁻ ω : SingleTreeSample, weightedGenSumENN S lam φ x₀ n ω ∂singleTreeMeasure ≤
      ENNReal.ofReal (ρ ^ n * φ x₀) := by
  classical
  induction n generalizing x₀ with
  | zero =>
    simp [weightedGenSumENN_zero, hx₀]
  | succ n ih =>
    rw [lintegral_weightedGenSumENN_succ_step hlam φ hx₀ n]
    have hdir (d : Bool) :
        ENNReal.ofReal lam *
          (∫⁻ ω' : SingleTreeSample,
            weightedGenSumENN S lam φ (x₀ + dirStep d) n ω' ∂singleTreeMeasure) ≤
        ENNReal.ofReal (if x₀ + dirStep d ∈ S then lam * (ρ ^ n * φ (x₀ + dirStep d)) else 0) := by
      by_cases hd : x₀ + dirStep d ∈ S
      · rw [ite_eq_left hd, ENNReal.ofReal_mul hlam.le]
        exact mul_le_mul_right (ih hd) _
      · rw [ite_eq_right hd, lintegral_weightedGenSumENN_eq_zero_of_notMem lam φ hd n,
          mul_zero, ENNReal.ofReal_zero]
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun d _ ↦ hdir d).trans ?_
    have hnonneg_d (d : Bool) :
        0 ≤ if x₀ + dirStep d ∈ S then lam * (ρ ^ n * φ (x₀ + dirStep d)) else 0 := by
      split_ifs with hd
      · exact mul_nonneg hlam.le (mul_nonneg (pow_nonneg hρ n) (hφ_nonneg _ hd))
      · exact le_rfl
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ hnonneg_d d]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfactor :
        (∑ d : Bool, if x₀ + dirStep d ∈ S then lam * (ρ ^ n * φ (x₀ + dirStep d)) else 0) =
          ρ ^ n * ∑ d : Bool, if x₀ + dirStep d ∈ S then lam * φ (x₀ + dirStep d) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor, pow_succ']
    calc
      ρ ^ n * ∑ d : Bool, (if x₀ + dirStep d ∈ S then lam * φ (x₀ + dirStep d) else 0)
          ≤ ρ ^ n * (ρ * φ x₀) := mul_le_mul_of_nonneg_left (hsub x₀ hx₀) (pow_nonneg hρ n)
      _ = ρ * ρ ^ n * φ x₀ := by ring

/-- First-moment eigenfunction identity: when `φ ≥ 0` on `S` satisfies the exact eigenfunction
equation `∑ d : Bool, (if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) = ρ * φ x` on `S`,
the expected generation-`n` `φ`-weighted mass from `x₀ ∈ S` equals `ρ ^ n * φ x₀`. -/
theorem lintegral_weightedGenSumENN_eq {S : Set ℤ} {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ)
    {φ : ℤ → ℝ} (hφ_nonneg : ∀ x ∈ S, 0 ≤ φ x)
    (heig : ∀ x ∈ S,
      let _ := Classical.propDecidable
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) = ρ * φ x)
    {x₀ : ℤ} (hx₀ : x₀ ∈ S) (n : ℕ) :
    ∫⁻ ω : SingleTreeSample, weightedGenSumENN S lam φ x₀ n ω ∂singleTreeMeasure =
      ENNReal.ofReal (ρ ^ n * φ x₀) := by
  classical
  induction n generalizing x₀ with
  | zero =>
    simp [weightedGenSumENN_zero, hx₀]
  | succ n ih =>
    rw [lintegral_weightedGenSumENN_succ_step hlam φ hx₀ n]
    have hdir (d : Bool) :
        ENNReal.ofReal lam *
          (∫⁻ ω' : SingleTreeSample,
            weightedGenSumENN S lam φ (x₀ + dirStep d) n ω' ∂singleTreeMeasure) =
        ENNReal.ofReal (if x₀ + dirStep d ∈ S then lam * (ρ ^ n * φ (x₀ + dirStep d)) else 0) := by
      by_cases hd : x₀ + dirStep d ∈ S
      · rw [ite_eq_left hd, ENNReal.ofReal_mul hlam.le, ih hd]
      · rw [ite_eq_right hd, lintegral_weightedGenSumENN_eq_zero_of_notMem lam φ hd n,
          mul_zero, ENNReal.ofReal_zero]
    rw [Finset.mul_sum]
    simp_rw [hdir]
    have hnonneg_d (d : Bool) :
        0 ≤ if x₀ + dirStep d ∈ S then lam * (ρ ^ n * φ (x₀ + dirStep d)) else 0 := by
      split_ifs with hd
      · exact mul_nonneg hlam.le (mul_nonneg (pow_nonneg hρ n) (hφ_nonneg _ hd))
      · exact le_rfl
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ ↦ hnonneg_d d]
    congr 1
    have hfactor :
        (∑ d : Bool, if x₀ + dirStep d ∈ S then lam * (ρ ^ n * φ (x₀ + dirStep d)) else 0) =
          ρ ^ n * ∑ d : Bool, if x₀ + dirStep d ∈ S then lam * φ (x₀ + dirStep d) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor, heig x₀ hx₀, pow_succ']
    ring

/-! ### 3. Unified Subharmonic and Critical Extinction (`ρ ≤ 1`) -/

private lemma isBornTree_append_singleton {S : Set ℤ} {lam : ℝ} {ω : SingleTreeSample}
    {x₀ : ℤ} {u : List BrwStep} {s : BrwStep} :
    isBornTree S lam ω x₀ (u ++ [s]) ↔
      isBornTree S lam ω x₀ u ∧ walkPos x₀ u ∈ S ∧ 0 < lam ∧
        birthArrivalAge lam (ω u) s.1 s.2 < nodeLifetime (ω u) ∧
        walkPos x₀ u + dirStep s.1 ∈ S := by
  induction u generalizing ω x₀ with
  | nil =>
    simp only [List.nil_append, isBornTree_cons, walkPos_nil]
    tauto
  | cons s₀ u ih =>
    simp only [List.cons_append, isBornTree_cons, walkPos_cons, treeShift_apply, ih]
    tauto

private lemma isBornTree_congr_of_lt_length {S : Set ℤ} {lam : ℝ} {ω₁ ω₂ : SingleTreeSample}
    {k : ℕ} (h : ∀ v : List BrwStep, v.length < k → ω₁ v = ω₂ v) (x₀ : ℤ)
    {u : List BrwStep} (hu : u.length = k) :
    isBornTree S lam ω₁ x₀ u ↔ isBornTree S lam ω₂ x₀ u := by
  induction k generalizing ω₁ ω₂ x₀ u with
  | zero =>
    rw [List.length_eq_zero_iff.mp hu]
    rfl
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons s v =>
      have hroot : ω₁ [] = ω₂ [] := h [] (Nat.zero_lt_succ k)
      have hshift : ∀ w : List BrwStep, w.length < k → treeShift s ω₁ w = treeShift s ω₂ w :=
        fun w hw ↦ h (s :: w) (Nat.succ_lt_succ hw)
      simp only [isBornTree_cons, hroot,
        ih hshift (x₀ + dirStep s.1) (Nat.succ.inj (by simpa using hu))]

private def defaultNodeLocal : NodeLocalSample := (0, fun _ ↦ 0, fun _ ↦ 0)

private def prefixTree (p : InitParticle) (n : ℕ)
    (z : ↥{r : Σ _ : InitParticle, List BrwStep | r.2.length < n} → NodeLocalSample) :
    SingleTreeSample :=
  fun u ↦ if hu : u.length < n then z ⟨⟨p, u⟩, hu⟩ else defaultNodeLocal

private lemma isBornTree_piCurry_iff_prefixTree {S : Set ℤ} {lam : ℝ} {n : ℕ}
    (ξ : (Σ _ : InitParticle, List BrwStep) → NodeLocalSample) (p : InitParticle)
    {u : List BrwStep} (hu : u.length = n) :
    isBornTree S lam
        (MeasurableEquiv.piCurry (fun (_ : InitParticle) (_ : List BrwStep) ↦ NodeLocalSample) ξ p)
        p.1 u ↔
      isBornTree S lam
        (prefixTree p n ({r : Σ _ : InitParticle, List BrwStep | r.2.length < n}.domRestrict ξ))
        p.1 u := by
  refine isBornTree_congr_of_lt_length (fun v hv ↦ ?_) p.1 hu
  simp [prefixTree, hv, MeasurableEquiv.piCurry, Sigma.curry]

private lemma measurableSet_bornGenParticles_eq_finset (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ)
    (n : ℕ) (F : Finset (InitParticle × List BrwStep)) :
    MeasurableSet {ω : BrwSample | bornGenParticles η₀ S lam n ω = (F : Set _)} := by
  classical
  let Cand : Set (InitParticle × List BrwStep) :=
    {q | q.1 ∈ activeInitFinset η₀ ∧ q.2.length = n}
  have hCand_count : Cand.Countable := by
    have hlen_count : {u : List BrwStep | u.length = n}.Countable := Set.to_countable _
    exact ((activeInitFinset η₀).finite_toSet.countable.prod hlen_count).mono
      fun q hq ↦ by dsimp [Cand] at hq; exact ⟨hq.1, hq.2⟩
  have hsub_all : ∀ ω : BrwSample, bornGenParticles η₀ S lam n ω ⊆ Cand := by
    intro ω q hq
    rw [mem_bornGenParticles_iff] at hq
    exact ⟨mem_activeInitFinset_iff.mpr hq.1, hq.2.1⟩
  by_cases hF : (F : Set (InitParticle × List BrwStep)) ⊆ Cand
  · have heq : {ω : BrwSample | bornGenParticles η₀ S lam n ω = (F : Set _)} =
        ⋂ q : Cand, if q.1 ∈ F then
          {ω : BrwSample | isBornTree S lam (ω q.1.1) q.1.1.1 q.1.2}
        else
          {ω : BrwSample | isBornTree S lam (ω q.1.1) q.1.1.1 q.1.2}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.ext_iff, mem_bornGenParticles_iff]
      constructor
      · intro h q
        have hqCand := q.2
        by_cases hqF : q.1 ∈ F
        · rw [ite_eq_left hqF, Set.mem_ofPred_eq]
          exact ((h q.1).mpr hqF).2.2
        · rw [ite_eq_right hqF, Set.mem_compl_iff, Set.mem_ofPred_eq]
          intro hborn
          exact hqF ((h q.1).mp ⟨mem_activeInitFinset_iff.mp hqCand.1, hqCand.2, hborn⟩)
      · intro h q
        constructor
        · intro hq
          have hqCand : q ∈ Cand := ⟨mem_activeInitFinset_iff.mpr hq.1, hq.2.1⟩
          have hq' := h ⟨q, hqCand⟩
          by_contra hqF
          dsimp only at hq'
          have hqF' : q ∉ F := by simpa [Finset.mem_coe] using hqF
          rw [ite_eq_right hqF', Set.mem_compl_iff, Set.mem_ofPred_eq] at hq'
          exact hq' hq.2.2
        · intro hqF
          have hqCand : q ∈ Cand := hF hqF
          have hq' := h ⟨q, hqCand⟩
          dsimp only at hq'
          have hqF' : q ∈ F := Finset.mem_coe.mp hqF
          rw [ite_eq_left hqF', Set.mem_ofPred_eq] at hq'
          exact ⟨mem_activeInitFinset_iff.mp hqCand.1, hqCand.2, hq'⟩
    have : Countable Cand := hCand_count.to_subtype
    rw [heq]
    refine MeasurableSet.iInter fun q ↦ ?_
    split_ifs
    · exact (measurableSet_isBornTree S lam q.1.1.1 q.1.2).preimage (measurable_pi_apply q.1.1)
    · exact ((measurableSet_isBornTree S lam q.1.1.1 q.1.2).preimage
        (measurable_pi_apply q.1.1)).compl
  · have hemp : {ω : BrwSample | bornGenParticles η₀ S lam n ω = (F : Set _)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hF (h ▸ hsub_all ω)
    rw [hemp]; exact MeasurableSet.empty

private lemma measurableSet_bornGenParticles_nonempty (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ)
    (n : ℕ) :
    MeasurableSet {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} := by
  have heq : {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty} =
      ⋃ q : InitParticle × List BrwStep,
        {ω : BrwSample | q ∈ bornGenParticles η₀ S lam n ω} := by
    ext ω; simp [Set.Nonempty]
  rw [heq]
  refine MeasurableSet.iUnion fun q ↦ ?_
  simp_rw [mem_bornGenParticles_iff]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_isBornTree S lam q.1.1 q.2).preimage (measurable_pi_apply q.1)))

private lemma bound_small_gen_step {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam : ℝ} (hlam : 0 < lam)
    (n K : ℕ) :
    let p₀ : ℝ≥0∞ := nodeLocalMeasure {loc : NodeLocalSample | ∀ s : BrwStep,
      ¬(0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc)}
    p₀ ^ K *
        brwMeasure {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Finite ∧
          1 ≤ (bornGenParticles η₀ S lam n ω).ncard ∧
          (bornGenParticles η₀ S lam n ω).ncard < K} ≤
      brwMeasure {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Nonempty ∧
        bornGenParticles η₀ S lam (n + 1) ω = ∅} := by
  classical
  intro p₀
  let G (m : ℕ) (ω : BrwSample) := bornGenParticles η₀ S lam m ω
  let Cand : Set (InitParticle × List BrwStep) :=
    {q | q.1 ∈ activeInitFinset η₀ ∧ q.2.length = n}
  let SmallIdx := {F : Finset (InitParticle × List BrwStep) //
    (F : Set (InitParticle × List BrwStep)) ⊆ Cand ∧ 1 ≤ F.card ∧ F.card < K}
  have hCand_count : Cand.Countable := by
    have hlen_count : {u : List BrwStep | u.length = n}.Countable := Set.to_countable _
    exact ((activeInitFinset η₀).finite_toSet.countable.prod hlen_count).mono
      fun q hq ↦ by dsimp [Cand] at hq; exact ⟨hq.1, hq.2⟩
  have : Countable Cand := hCand_count.to_subtype
  let embedF : SmallIdx → Finset Cand := fun F ↦
    F.1.attach.image fun q ↦ ⟨q.1, F.2.1 q.2⟩
  have hembed_inj : Function.Injective embedF := by
    intro F₁ F₂ h
    apply Subtype.ext
    ext q
    constructor
    · intro hq
      have hmem : (⟨q, F₁.2.1 hq⟩ : Cand) ∈ embedF F₁ :=
        Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
      rw [h, Finset.mem_image] at hmem
      rcases hmem with ⟨q', _, hq'⟩
      have hq_eq : q'.1 = q := Subtype.ext_iff.mp hq'
      exact hq_eq ▸ q'.2
    · intro hq
      have hmem : (⟨q, F₂.2.1 hq⟩ : Cand) ∈ embedF F₂ :=
        Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩
      rw [← h, Finset.mem_image] at hmem
      rcases hmem with ⟨q', _, hq'⟩
      have hq_eq : q'.1 = q := Subtype.ext_iff.mp hq'
      exact hq_eq ▸ q'.2
  have : Countable SmallIdx := hembed_inj.countable
  have hsmall_union :
      {ω : BrwSample | (G n ω).Finite ∧ 1 ≤ (G n ω).ncard ∧ (G n ω).ncard < K} =
        ⋃ F : SmallIdx, {ω : BrwSample | G n ω = (F.1 : Set _)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hfin, h1, hK⟩
      have hsub : ((hfin.toFinset : Finset _) : Set _) ⊆ Cand := by
        intro q hq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_bornGenParticles_iff] at hq
        exact ⟨mem_activeInitFinset_iff.mpr hq.1, hq.2.1⟩
      have hcard : hfin.toFinset.card = (G n ω).ncard := by
        rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
      refine ⟨⟨hfin.toFinset, hsub, hcard ▸ h1, hcard ▸ hK⟩, hfin.coe_toFinset.symm⟩
    · rintro ⟨F, hF⟩
      rw [hF]
      exact ⟨F.1.finite_toSet, by simpa using F.2.2.1, by simpa using F.2.2.2⟩
  have hdisj_F : Pairwise
      (Function.onFun Disjoint fun F : SmallIdx ↦ {ω : BrwSample | G n ω = (F.1 : Set _)}) := by
    intro F₁ F₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (Subtype.ext (Finset.coe_injective (h1.symm.trans h2)))
  have hmeas_small :
      brwMeasure {ω : BrwSample | (G n ω).Finite ∧ 1 ≤ (G n ω).ncard ∧ (G n ω).ncard < K} =
        ∑' F : SmallIdx, brwMeasure {ω : BrwSample | G n ω = (F.1 : Set _)} := by
    rw [hsmall_union, measure_iUnion hdisj_F
      fun F ↦ measurableSet_bornGenParticles_eq_finset η₀ S lam n F.1]
  let zeroSet : Set NodeLocalSample :=
    {loc : NodeLocalSample | ∀ s : BrwStep,
      ¬(0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc)}
  have hzeroSet_meas : MeasurableSet zeroSet := by
    have heq : zeroSet = ⋂ s : BrwStep,
        {loc : NodeLocalSample | birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc}ᶜ := by
      ext loc; simp [zeroSet, hlam]
    rw [heq]
    exact MeasurableSet.iInter fun s ↦
      (measurableSet_lt (measurable_birthArrivalAge lam s.1 s.2) measurable_nodeLifetime).compl
  have hp₀_le_one : p₀ ≤ 1 := prob_le_one
  let μSigma : Measure ((Σ _ : InitParticle, List BrwStep) → NodeLocalSample) :=
    Measure.infinitePi fun _ : (Σ _ : InitParticle, List BrwStep) ↦ nodeLocalMeasure
  let e : ((Σ _ : InitParticle, List BrwStep) → NodeLocalSample) ≃ᵐ BrwSample :=
    MeasurableEquiv.piCurry fun (_ : InitParticle) (_ : List BrwStep) ↦ NodeLocalSample
  have hemp_mp : MeasurePreserving e μSigma brwMeasure :=
    ⟨e.measurable, by
      rw [brwMeasure_def]; simp_rw [singleTreeMeasure_def]
      exact Measure.infinitePi_map_piCurry fun (_ : InitParticle) (_ : List BrwStep) ↦
        nodeLocalMeasure⟩
  let A_lt : Set (Σ _ : InitParticle, List BrwStep) := {r | r.2.length < n}
  let A_eq : Set (Σ _ : InitParticle, List BrwStep) := {r | r.2.length = n}
  have hdisj_A : Disjoint A_lt A_eq :=
    Set.disjoint_left.mpr fun r h1 h2 ↦ Nat.ne_of_lt h1 h2
  have hind_A : IndepFun (fun ξ ↦ A_lt.domRestrict ξ) (fun ξ ↦ A_eq.domRestrict ξ) μSigma :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : (Σ _ : InitParticle, List BrwStep) ↦ nodeLocalMeasure) hdisj_A
  let restrictLt : ((Σ _ : InitParticle, List BrwStep) → NodeLocalSample) →
      (↥A_lt → NodeLocalSample) := A_lt.domRestrict
  let restrictEq : ((Σ _ : InitParticle, List BrwStep) → NodeLocalSample) →
      (↥A_eq → NodeLocalSample) := A_eq.domRestrict
  have hprefix_meas (p : InitParticle) :
      Measurable (prefixTree p n : (↥A_lt → NodeLocalSample) → SingleTreeSample) := by
    refine Measurable.of_eval fun u ↦ ?_
    dsimp [prefixTree]
    split_ifs with hu
    · exact measurable_pi_apply (⟨⟨p, u⟩, hu⟩ : ↥A_lt)
    · exact measurable_const
  have hterm_F (F : SmallIdx) :
      p₀ ^ K * brwMeasure {ω : BrwSample | G n ω = (F.1 : Set _)} ≤
        brwMeasure {ω : BrwSample | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅} := by
    let ZF : Set BrwSample := {ω : BrwSample | ∀ q ∈ F.1, ω q.1 q.2 ∈ zeroSet}
    have hZF_meas : MeasurableSet ZF := by
      have heq : ZF = ⋂ q ∈ F.1, (fun ω : BrwSample ↦ ω q.1 q.2) ⁻¹' zeroSet := by
        ext ω; simp [ZF]
      rw [heq]
      exact Finset.measurableSet_biInter F.1 fun q _ ↦
        hzeroSet_meas.preimage ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
    have hsub_ext : {ω : BrwSample | G n ω = (F.1 : Set _)} ∩ ZF ⊆
        {ω : BrwSample | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅} := by
      rintro ω ⟨hGn, hZ⟩
      refine ⟨hGn, ?_⟩
      ext ⟨p, u⟩
      simp only [G, mem_bornGenParticles_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp hlen hborn
      have hne_nil : u ≠ [] := by intro h0; simp [h0] at hlen
      obtain ⟨s, w, hw⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne_nil)
      have hu_eq : u = w.reverse ++ [s] := by simpa using congrArg List.reverse hw
      subst hu_eq
      set v := w.reverse
      have hv_len : v.length = n := Nat.succ_inj.mp (by simpa [List.length_append] using hlen)
      rw [isBornTree_append_singleton] at hborn
      have hv_mem : (p, v) ∈ G n ω := ⟨hp, hv_len, hborn.1⟩
      rw [hGn, Finset.mem_coe] at hv_mem
      exact hZ (p, v) hv_mem s ⟨hborn.2.2.1, hborn.2.2.2.1⟩
    let B1 : Set (↥A_lt → NodeLocalSample) :=
      {z | {q : InitParticle × List BrwStep | q.1.2 < η₀ q.1.1 ∧ q.2.length = n ∧
        isBornTree S lam (prefixTree q.1 n z) q.1.1 q.2} = (F.1 : Set _)}
    have hpre1 : e ⁻¹' {ω : BrwSample | G n ω = (F.1 : Set _)} = restrictLt ⁻¹' B1 := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, bornGenParticles_def, B1, restrictLt]
      suffices {q : InitParticle × List BrwStep |
            q.1.2 < η₀ q.1.1 ∧ q.2.length = n ∧ isBornTree S lam (e ξ q.1) q.1.1 q.2} =
          {q : InitParticle × List BrwStep | q.1.2 < η₀ q.1.1 ∧ q.2.length = n ∧
            isBornTree S lam (prefixTree q.1 n (A_lt.domRestrict ξ)) q.1.1 q.2} by
        rw [this]
      refine Set.ext fun q ↦ ?_
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro _ hlen
      exact isBornTree_piCurry_iff_prefixTree ξ q.1 hlen
    have hB1_meas : MeasurableSet B1 := by
      have heq : B1 = ⋂ q : Cand, if q.1 ∈ F.1 then
          {z : ↥A_lt → NodeLocalSample | isBornTree S lam (prefixTree q.1.1 n z) q.1.1.1 q.1.2}
        else
          {z : ↥A_lt → NodeLocalSample |
            isBornTree S lam (prefixTree q.1.1 n z) q.1.1.1 q.1.2}ᶜ := by
        ext z
        simp only [B1, Set.mem_ofPred_eq, Set.mem_iInter, Set.ext_iff]
        constructor
        · intro h q
          have hqCand := q.2
          by_cases hqF : q.1 ∈ F.1
          · rw [ite_eq_left hqF, Set.mem_ofPred_eq]
            exact ((h q.1).mpr hqF).2.2
          · rw [ite_eq_right hqF, Set.mem_compl_iff, Set.mem_ofPred_eq]
            intro hborn
            exact hqF ((h q.1).mp ⟨mem_activeInitFinset_iff.mp hqCand.1, hqCand.2, hborn⟩)
        · intro h q
          constructor
          · intro hq
            have hqCand : q ∈ Cand := ⟨mem_activeInitFinset_iff.mpr hq.1, hq.2.1⟩
            have hq' := h ⟨q, hqCand⟩
            by_contra hqF
            dsimp only at hq'
            have hqF' : q ∉ F.1 := by simpa [Finset.mem_coe] using hqF
            rw [ite_eq_right hqF', Set.mem_compl_iff, Set.mem_ofPred_eq] at hq'
            exact hq' hq.2.2
          · intro hqF
            have hqCand : q ∈ Cand := F.2.1 hqF
            have hq' := h ⟨q, hqCand⟩
            dsimp only at hq'
            have hqF' : q ∈ F.1 := Finset.mem_coe.mp hqF
            rw [ite_eq_left hqF', Set.mem_ofPred_eq] at hq'
            exact ⟨mem_activeInitFinset_iff.mp hqCand.1, hqCand.2, hq'⟩
      rw [heq]
      refine MeasurableSet.iInter fun q ↦ ?_
      split_ifs
      · exact (measurableSet_isBornTree S lam q.1.1.1 q.1.2).preimage (hprefix_meas q.1.1)
      · exact ((measurableSet_isBornTree S lam q.1.1.1 q.1.2).preimage
          (hprefix_meas q.1.1)).compl
    let B2 : Set (↥A_eq → NodeLocalSample) :=
      {y | ∀ q : F.1, y ⟨⟨q.1.1, q.1.2⟩, (F.2.1 q.2).2⟩ ∈ zeroSet}
    have hB2_meas : MeasurableSet B2 := by
      have heq : B2 = ⋂ q : F.1,
          (fun y : ↥A_eq → NodeLocalSample ↦ y ⟨⟨q.1.1, q.1.2⟩, (F.2.1 q.2).2⟩) ⁻¹' zeroSet := by
        ext y; simp [B2]
      rw [heq]
      exact MeasurableSet.iInter fun q ↦ hzeroSet_meas.preimage (measurable_pi_apply _)
    have hpre2 : e ⁻¹' ZF = restrictEq ⁻¹' B2 := by
      ext ξ; simp [ZF, B2, restrictEq, e, MeasurableEquiv.piCurry, Sigma.curry]
    have hind_sets := hind_A.measure_inter_preimage_eq_mul B1 B2 hB1_meas hB2_meas
    rw [← hpre1, ← hpre2, ← Set.preimage_inter,
      hemp_mp.measure_preimage
        ((measurableSet_bornGenParticles_eq_finset η₀ S lam n F.1).inter
          hZF_meas).nullMeasurableSet,
      hemp_mp.measure_preimage
        (measurableSet_bornGenParticles_eq_finset η₀ S lam n F.1).nullMeasurableSet,
      hemp_mp.measure_preimage hZF_meas.nullMeasurableSet] at hind_sets
    have hZF_prob : brwMeasure ZF = p₀ ^ F.1.card := by
      rw [← hemp_mp.measure_preimage hZF_meas.nullMeasurableSet]
      have hpre_inter : e ⁻¹' ZF = ⋂ q ∈ F.1,
          (fun ξ : (Σ _ : InitParticle, List BrwStep) → NodeLocalSample ↦ ξ ⟨q.1, q.2⟩) ⁻¹'
            zeroSet := by
        ext ξ; simp [ZF, e, MeasurableEquiv.piCurry, Sigma.curry]
      let embQ : F.1 → (Σ _ : InitParticle, List BrwStep) := fun q ↦ ⟨q.1.1, q.1.2⟩
      have hembQ_inj : Function.Injective embQ := by
        rintro ⟨⟨p₁, u₁⟩, _⟩ ⟨⟨p₂, u₂⟩, _⟩ h
        cases h; rfl
      have hiind : iIndepFun (fun (q : F.1) ξ ↦ ξ (embQ q)) μSigma :=
        (TauCeti.Probability.iIndepFun_eval_infinitePi
          (fun _ : (Σ _ : InitParticle, List BrwStep) ↦ nodeLocalMeasure)).precomp hembQ_inj
      have hpre_attach : e ⁻¹' ZF =
          ⋂ q ∈ (Finset.univ : Finset F.1), (fun ξ ↦ ξ (embQ q)) ⁻¹' zeroSet := by
        rw [hpre_inter]; ext ξ; simp [embQ]
      rw [hpre_attach, hiind.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ hzeroSet_meas)]
      have hfac (q : F.1) : μSigma ((fun ξ ↦ ξ (embQ q)) ⁻¹' zeroSet) = p₀ :=
        (measurePreserving_eval_infinitePi
          (fun _ : (Σ _ : InitParticle, List BrwStep) ↦ nodeLocalMeasure) (embQ q)).measure_preimage
          hzeroSet_meas.nullMeasurableSet
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    calc
      p₀ ^ K * brwMeasure {ω | G n ω = (F.1 : Set _)}
          ≤ p₀ ^ F.1.card * brwMeasure {ω | G n ω = (F.1 : Set _)} :=
            mul_le_mul_left (pow_le_pow_of_le_one zero_le hp₀_le_one F.2.2.2.le) _
      _ = brwMeasure {ω | G n ω = (F.1 : Set _)} * brwMeasure ZF := by
            rw [hZF_prob, mul_comm]
      _ = brwMeasure ({ω | G n ω = (F.1 : Set _)} ∩ ZF) := hind_sets.symm
      _ ≤ brwMeasure {ω | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅} := measure_mono hsub_ext
  have hdisj_ext : Pairwise (Function.onFun Disjoint fun F : SmallIdx ↦
      {ω : BrwSample | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅}) := by
    intro F₁ F₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (Subtype.ext (Finset.coe_injective (h1.1.symm.trans h2.1)))
  have hmeas_ext (F : SmallIdx) :
      MeasurableSet {ω : BrwSample | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅} := by
    change MeasurableSet
      ({ω : BrwSample | G n ω = (F.1 : Set _)} ∩ {ω : BrwSample | G (n + 1) ω = ∅})
    simpa only [G, Finset.coe_empty] using
      (measurableSet_bornGenParticles_eq_finset η₀ S lam n F.1).inter
        (measurableSet_bornGenParticles_eq_finset η₀ S lam (n + 1) ∅)
  have hunion_sub :
      (⋃ F : SmallIdx, {ω : BrwSample | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅}) ⊆
        {ω : BrwSample | (G n ω).Nonempty ∧ G (n + 1) ω = ∅} := by
    rintro ω ⟨_, ⟨F, rfl⟩, hGn, hGn1⟩
    refine ⟨?_, hGn1⟩
    rw [hGn, Finset.coe_nonempty, ← Finset.card_pos]
    exact lt_of_lt_of_le Nat.zero_lt_one F.2.2.1
  calc
    p₀ ^ K * brwMeasure {ω | (G n ω).Finite ∧ 1 ≤ (G n ω).ncard ∧ (G n ω).ncard < K}
        = p₀ ^ K * ∑' F : SmallIdx, brwMeasure {ω | G n ω = (F.1 : Set _)} := by rw [hmeas_small]
    _ = ∑' F : SmallIdx, p₀ ^ K * brwMeasure {ω | G n ω = (F.1 : Set _)} :=
          ENNReal.tsum_mul_left.symm
    _ ≤ ∑' F : SmallIdx, brwMeasure {ω : BrwSample | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅} :=
          tsum_le_tsum hterm_F
    _ = brwMeasure (⋃ F : SmallIdx, {ω | G n ω = (F.1 : Set _) ∧ G (n + 1) ω = ∅}) :=
          (measure_iUnion hdisj_ext hmeas_ext).symm
    _ ≤ brwMeasure {ω | (G n ω).Nonempty ∧ G (n + 1) ω = ∅} := measure_mono hunion_sub

private lemma bound_large_gen_markov {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam c_min : ℝ}
    (hlam : 0 < lam) (hc_min : 0 < c_min) {φ : ℤ → ℝ} (hφ_min : ∀ x ∈ S, c_min ≤ φ x)
    (hsub : ∀ x ∈ S,
      let _ := Classical.propDecidable
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) ≤ φ x)
    (n K : ℕ) (hK : 1 ≤ K) :
    let _ := Classical.propDecidable
    let W₀ : ℝ≥0∞ := ∑ p ∈ activeInitFinset η₀, if p.1 ∈ S then ENNReal.ofReal (φ p.1) else 0
    brwMeasure {ω : BrwSample | (bornGenParticles η₀ S lam n ω).Finite ∧
      K ≤ (bornGenParticles η₀ S lam n ω).ncard} ≤
      W₀ / ((K : ℝ≥0∞) * ENNReal.ofReal c_min) := by
  classical
  intro _ W₀
  let G := bornGenParticles η₀ S lam n
  let Wtot (ω : BrwSample) : ℝ≥0∞ :=
    ∑ p ∈ activeInitFinset η₀, weightedGenSumENN S lam φ p.1 n (ω p)
  have hWtot_meas : Measurable Wtot :=
    Finset.measurable_fun_sum _ fun p _ ↦
      (measurable_weightedGenSumENN S lam φ p.1 n).comp (measurable_pi_apply p)
  have hφ_nonneg : ∀ x ∈ S, 0 ≤ φ x := fun x hx ↦ hc_min.le.trans (hφ_min x hx)
  have hsub1 : ∀ x ∈ S,
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) ≤ 1 * φ x := by
    intro x hx; rw [one_mul]; exact hsub x hx
  have hWtot_int : ∫⁻ ω : BrwSample, Wtot ω ∂brwMeasure ≤ W₀ := by
    have hsum_int : ∀ s : Finset InitParticle,
        (∫⁻ ω : BrwSample, ∑ p ∈ s, weightedGenSumENN S lam φ p.1 n (ω p) ∂brwMeasure) =
          ∑ p ∈ s, ∫⁻ ω : BrwSample, weightedGenSumENN S lam φ p.1 n (ω p) ∂brwMeasure := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left (f := fun ω : BrwSample ↦ weightedGenSumENN S lam φ a.1 n (ω a))
          ((measurable_weightedGenSumENN S lam φ a.1 n).comp (measurable_pi_apply a)), ih]
    change ∫⁻ ω : BrwSample, ∑ p ∈ activeInitFinset η₀, weightedGenSumENN S lam φ p.1 n (ω p)
      ∂brwMeasure ≤ W₀
    rw [hsum_int]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [(measurePreserving_eval_brwMeasure p).lintegral_comp
      (measurable_weightedGenSumENN S lam φ p.1 n)]
    by_cases hp : p.1 ∈ S
    · rw [ite_eq_left hp]
      simpa only [one_pow, one_mul] using
        lintegral_weightedGenSumENN_le hlam zero_le_one hφ_nonneg hsub1 hp n
    · rw [ite_eq_right hp, lintegral_weightedGenSumENN_eq_zero_of_notMem lam φ hp n]
  have hpt : ∀ ω ∈ {ω : BrwSample | (G ω).Finite ∧ K ≤ (G ω).ncard},
      (K : ℝ≥0∞) * ENNReal.ofReal c_min ≤ Wtot ω := by
    rintro ω ⟨hfin, hge⟩
    have hcard_eq : hfin.toFinset.card = (G ω).ncard := by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
    have hsum_ge : (K : ℝ≥0∞) * ENNReal.ofReal c_min ≤
        ∑ q ∈ hfin.toFinset, ENNReal.ofReal (φ (walkPos q.1.1 q.2)) := by
      calc
        (K : ℝ≥0∞) * ENNReal.ofReal c_min
            ≤ ((G ω).ncard : ℝ≥0∞) * ENNReal.ofReal c_min :=
              mul_le_mul_left (Nat.cast_le.mpr hge) _
        _ = ∑ _q ∈ hfin.toFinset, ENNReal.ofReal c_min := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
        _ ≤ ∑ q ∈ hfin.toFinset, ENNReal.ofReal (φ (walkPos q.1.1 q.2)) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              rw [Set.Finite.mem_toFinset, mem_bornGenParticles_iff] at hq
              exact ENNReal.ofReal_le_ofReal (hφ_min _ (walkPos_mem_of_isBornTree hq.2.2))
    have hsum_le : (∑ q ∈ hfin.toFinset, ENNReal.ofReal (φ (walkPos q.1.1 q.2))) ≤ Wtot ω := by
      let fiber (p : InitParticle) : Finset {u : List BrwStep // u.length = n} :=
        (hfin.toFinset.filter fun q ↦ q.1 = p).attach.image fun q ↦
          ⟨q.1.2, by
            have hq := (Finset.mem_filter.mp q.2).1
            rw [Set.Finite.mem_toFinset, mem_bornGenParticles_iff] at hq
            exact hq.2.1⟩
      have hfiber_sum (p : InitParticle) :
          (∑ q ∈ hfin.toFinset.filter fun q ↦ q.1 = p,
            ENNReal.ofReal (φ (walkPos q.1.1 q.2))) ≤
          weightedGenSumENN S lam φ p.1 n (ω p) := by
        rw [weightedGenSumENN_def]
        have hrew : (∑ q ∈ hfin.toFinset.filter fun q ↦ q.1 = p,
              ENNReal.ofReal (φ (walkPos q.1.1 q.2))) =
            ∑ u ∈ fiber p,
              if isBornTree S lam (ω p) p.1 u.1 then
                ENNReal.ofReal (φ (walkPos p.1 u.1)) else 0 := by
          dsimp only [fiber]
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hq := Finset.mem_filter.mp q.2
            have hqG := hq.1
            rw [Set.Finite.mem_toFinset, mem_bornGenParticles_iff] at hqG
            have hp_eq : q.1.1 = p := hq.2
            have hborn_orig : isBornTree S lam (ω q.1.1) q.1.1.1 q.1.2 := hqG.2.2
            have hborn_p : isBornTree S lam (ω p) p.1 q.1.2 := by
              simpa only [hp_eq] using hborn_orig
            rw [ite_eq_left hborn_p]
            exact congrArg (fun x : InitParticle ↦ ENNReal.ofReal (φ (walkPos x.1 q.1.2))) hp_eq
          · intro q₁ _ q₂ _ h
            have hp1 : q₁.1.1 = p := (Finset.mem_filter.mp q₁.2).2
            have hp2 : q₂.1.1 = p := (Finset.mem_filter.mp q₂.2).2
            exact Subtype.ext (Prod.ext (hp1.trans hp2.symm) (Subtype.ext_iff.mp h))
        rw [hrew]
        exact sum_le_tsum (fiber p)
      have hpart : (∑ q ∈ hfin.toFinset, ENNReal.ofReal (φ (walkPos q.1.1 q.2))) =
          ∑ p ∈ activeInitFinset η₀,
            ∑ q ∈ hfin.toFinset.filter fun q ↦ q.1 = p,
              ENNReal.ofReal (φ (walkPos q.1.1 q.2)) := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext q
          simp only [Finset.mem_biUnion, Finset.mem_filter, mem_activeInitFinset_iff]
          constructor
          · intro hq
            have hqG := hq
            rw [Set.Finite.mem_toFinset, mem_bornGenParticles_iff] at hqG
            exact ⟨q.1, hqG.1, hq, rfl⟩
          · rintro ⟨_, _, hq, _⟩; exact hq
        · intro p₁ _ p₂ _ hp12
          refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ hp12 ?_
          exact (Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2
      rw [hpart]
      exact Finset.sum_le_sum fun p _ ↦ hfiber_sum p
    exact hsum_ge.trans hsum_le
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := brwMeasure)
    (hWtot_meas.aemeasurable (μ := brwMeasure)) ((K : ℝ≥0∞) * ENNReal.ofReal c_min)
  have hsub_set : {ω : BrwSample | (G ω).Finite ∧ K ≤ (G ω).ncard} ⊆
      {ω : BrwSample | (K : ℝ≥0∞) * ENNReal.ofReal c_min ≤ Wtot ω} := hpt
  have hc_pos : 0 < (K : ℝ≥0∞) * ENNReal.ofReal c_min :=
    ENNReal.mul_pos (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)) (ENNReal.ofReal_pos.mpr hc_min).ne'
  have hc_top : (K : ℝ≥0∞) * ENNReal.ofReal c_min ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_top), mul_comm]
  exact ((mul_le_mul_right (measure_mono hsub_set) _).trans hmarkov).trans hWtot_int

/-- Unified subharmonic/critical extinction criterion: if `φ : ℤ → ℝ` is uniformly positive on `S`
and satisfies the subharmonic inequality
`∑ d : Bool, (if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) ≤ φ x` on `S`, then the
branching random walk on `S` at rate `lam > 0` survives with probability `0`. -/
theorem diesOutOn_of_subharmonic (η₀ : ℤ →₀ ℕ) (S : Set ℤ) {lam c_min : ℝ}
    (hlam : 0 < lam) (hc_min : 0 < c_min) {φ : ℤ → ℝ} (hφ_min : ∀ x ∈ S, c_min ≤ φ x)
    (hsub : ∀ x ∈ S,
      let _ := Classical.propDecidable
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) ≤ φ x) :
    brwMeasure (survivesOn η₀ S lam) = 0 := by
  classical
  let G (n : ℕ) (ω : BrwSample) := bornGenParticles η₀ S lam n ω
  let p₀ : ℝ≥0∞ := nodeLocalMeasure {loc : NodeLocalSample | ∀ s : BrwStep,
    ¬(0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc)}
  have hp₀_pos : 0 < p₀ := measure_hasZeroChildren_pos hlam
  have hp₀_top : p₀ ≠ ⊤ := measure_ne_top _ _
  let W₀ : ℝ≥0∞ := ∑ p ∈ activeInitFinset η₀, if p.1 ∈ S then ENNReal.ofReal (φ p.1) else 0
  let D (n : ℕ) : Set BrwSample := {ω : BrwSample | (G n ω).Nonempty ∧ G (n + 1) ω = ∅}
  have hD_meas (n : ℕ) : MeasurableSet (D n) := by
    have h0 := (measurableSet_bornGenParticles_nonempty η₀ S lam n).inter
      (measurableSet_bornGenParticles_eq_finset η₀ S lam (n + 1) ∅)
    change MeasurableSet ({ω : BrwSample | (G n ω).Nonempty} ∩ {ω : BrwSample | G (n + 1) ω = ∅})
    simpa only [G, Finset.coe_empty] using h0
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    change Disjoint (D m) (D n)
    rw [Set.disjoint_left]
    intro ω hm hn
    have hne : (G (m + 1) ω).Nonempty :=
      bornGenParticles_nonempty_anti_gen (Nat.succ_le_of_lt hlt) hn.1
    rw [hm.2] at hne
    exact Set.not_nonempty_empty hne
  have hD_tsum : (∑' n : ℕ, brwMeasure (D n)) ≠ ⊤ := by
    rw [← measure_iUnion hD_disj hD_meas]
    exact measure_ne_top _ _
  have hD_tendsto : Tendsto (fun n : ℕ ↦ brwMeasure (D n)) atTop (nhds 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hD_tsum
  have hgen_le_K (K : ℕ) (hK : 1 ≤ K) :
      brwMeasure (genSurvivesOn η₀ S lam) ≤ W₀ / ((K : ℝ≥0∞) * ENNReal.ofReal c_min) := by
    have hpK_pos : 0 < p₀ ^ K := ENNReal.pow_pos hp₀_pos K
    have hpK_top : p₀ ^ K ≠ ⊤ := ENNReal.pow_ne_top hp₀_top
    have hstep_n (n : ℕ) :
        brwMeasure (genSurvivesOn η₀ S lam) ≤
          brwMeasure (D n) / p₀ ^ K + W₀ / ((K : ℝ≥0∞) * ENNReal.ofReal c_min) := by
      have hgen_sub : genSurvivesOn η₀ S lam ⊆ {ω : BrwSample | (G n ω).Nonempty} :=
        fun ω hω ↦ hω n
      have hae_sub : {ω : BrwSample | (G n ω).Nonempty} ≤ᵐ[brwMeasure]
          ({ω : BrwSample | (G n ω).Finite ∧ 1 ≤ (G n ω).ncard ∧ (G n ω).ncard < K} ∪
            {ω : BrwSample | (G n ω).Finite ∧ K ≤ (G n ω).ncard} : Set BrwSample) := by
        filter_upwards [ae_finite_bornGenParticles η₀ S lam] with ω hfin_all hne
        have hfin := hfin_all n
        have h1 : 1 ≤ (G n ω).ncard := Nat.succ_le_iff.mpr ((Set.ncard_pos hfin).mpr hne)
        rcases lt_or_ge (G n ω).ncard K with hlt | hge
        · exact Or.inl ⟨hfin, h1, hlt⟩
        · exact Or.inr ⟨hfin, hge⟩
      have hsmall_le :
          brwMeasure {ω : BrwSample | (G n ω).Finite ∧ 1 ≤ (G n ω).ncard ∧ (G n ω).ncard < K} ≤
            brwMeasure (D n) / p₀ ^ K := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpK_pos.ne') (Or.inl hpK_top), mul_comm]
        exact bound_small_gen_step hlam n K
      calc
        brwMeasure (genSurvivesOn η₀ S lam)
            ≤ brwMeasure {ω : BrwSample | (G n ω).Nonempty} := measure_mono hgen_sub
        _ ≤ brwMeasure ({ω : BrwSample | (G n ω).Finite ∧ 1 ≤ (G n ω).ncard ∧
              (G n ω).ncard < K} ∪
              {ω : BrwSample | (G n ω).Finite ∧ K ≤ (G n ω).ncard}) := measure_mono_ae hae_sub
        _ ≤ brwMeasure {ω : BrwSample | (G n ω).Finite ∧ 1 ≤ (G n ω).ncard ∧
              (G n ω).ncard < K} +
            brwMeasure {ω : BrwSample | (G n ω).Finite ∧ K ≤ (G n ω).ncard} :=
              measure_union_le _ _
        _ ≤ brwMeasure (D n) / p₀ ^ K + W₀ / ((K : ℝ≥0∞) * ENNReal.ofReal c_min) :=
              add_le_add hsmall_le (bound_large_gen_markov hlam hc_min hφ_min hsub n K hK)
    have hlim : Tendsto (fun n : ℕ ↦
        brwMeasure (D n) / p₀ ^ K + W₀ / ((K : ℝ≥0∞) * ENNReal.ofReal c_min)) atTop
        (nhds (0 / p₀ ^ K + W₀ / ((K : ℝ≥0∞) * ENNReal.ofReal c_min))) :=
      (ENNReal.Tendsto.div_const hD_tendsto (Or.inr hpK_pos.ne')).add tendsto_const_nhds
    rw [ENNReal.zero_div, zero_add] at hlim
    exact ge_of_tendsto' hlim hstep_n
  have hlim_K : Tendsto (fun K : ℕ ↦ W₀ / ((K : ℝ≥0∞) * ENNReal.ofReal c_min)) atTop (nhds 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      have hKc_pos : 0 < (K : ℝ≥0∞) * ENNReal.ofReal c_min :=
        ENNReal.mul_pos (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.ofReal_pos.mpr hc_min).ne'
      have hKc_top : (K : ℝ≥0∞) * ENNReal.ofReal c_min ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) ENNReal.ofReal_ne_top
      rw [ENNReal.div_le_iff_le_mul (Or.inl hKc_pos.ne') (Or.inl hKc_top)]
      simp [hKc_pos.ne']
    · have hW₀_top : W₀ ≠ ⊤ := ENNReal.sum_ne_top.mpr fun p _ ↦ by split_ifs <;> simp
      have hden_pos : 0 < ε * ENNReal.ofReal c_min :=
        ENNReal.mul_pos hε.ne' (ENNReal.ofReal_pos.mpr hc_min).ne'
      have hden_top : ε * ENNReal.ofReal c_min ≠ ⊤ :=
        ENNReal.mul_ne_top hε_top ENNReal.ofReal_ne_top
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hW₀_top hden_pos.ne')
      filter_upwards [Filter.eventually_ge_atTop (max N 1)] with K hK
      have hK1 : 1 ≤ K := (le_max_right N 1).trans hK
      have hKN : (N : ℝ≥0∞) ≤ K := Nat.cast_le.mpr ((le_max_left N 1).trans hK)
      have hKc_pos : 0 < (K : ℝ≥0∞) * ENNReal.ofReal c_min :=
        ENNReal.mul_pos (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.ofReal_pos.mpr hc_min).ne'
      have hKc_top : (K : ℝ≥0∞) * ENNReal.ofReal c_min ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) ENNReal.ofReal_ne_top
      rw [ENNReal.div_le_iff_le_mul (Or.inl hKc_pos.ne') (Or.inl hKc_top)]
      have hW_le : W₀ ≤ (N : ℝ≥0∞) * (ε * ENNReal.ofReal c_min) :=
        (ENNReal.div_le_iff_le_mul (Or.inl hden_pos.ne') (Or.inl hden_top)).mp hN.le
      calc
        W₀ ≤ (N : ℝ≥0∞) * (ε * ENNReal.ofReal c_min) := hW_le
        _ ≤ (K : ℝ≥0∞) * (ε * ENNReal.ofReal c_min) := mul_le_mul_left hKN _
        _ = ε * ((K : ℝ≥0∞) * ENNReal.ofReal c_min) := by ring
  have hgen_le_zero : brwMeasure (genSurvivesOn η₀ S lam) ≤ 0 :=
    ge_of_tendsto hlim_K (Filter.eventually_ge_atTop 1 |>.mono fun K hK ↦ hgen_le_K K hK)
  rw [measure_congr (survivesOn_ae_eq_genSurvivesOn η₀ S lam)]
  exact le_antisymm hgen_le_zero zero_le

/-- Under the hypotheses of `diesOutOn_of_subharmonic`, extinction `diesOutOn η₀ S lam` holds with
probability `1`. -/
theorem measure_diesOutOn_eq_one_of_subharmonic (η₀ : ℤ →₀ ℕ) (S : Set ℤ) {lam c_min : ℝ}
    (hlam : 0 < lam) (hc_min : 0 < c_min) {φ : ℤ → ℝ} (hφ_min : ∀ x ∈ S, c_min ≤ φ x)
    (hsub : ∀ x ∈ S,
      let _ := Classical.propDecidable
      (∑ d : Bool, if x + dirStep d ∈ S then lam * φ (x + dirStep d) else 0) ≤ φ x) :
    brwMeasure (diesOutOn η₀ S lam) = 1 := by
  classical
  rw [diesOutOn_def, measure_compl (measurableSet_survivesOn η₀ S lam) (measure_ne_top _ _),
    diesOutOn_of_subharmonic η₀ S hlam hc_min hφ_min hsub, measure_univ, tsub_zero]

end Papers.arxiv_2602_08712
