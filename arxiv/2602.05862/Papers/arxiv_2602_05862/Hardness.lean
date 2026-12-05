module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.Statistics

import Mathlib.Probability.UniformOn
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Impossibility of Non-Trivial Distribution-Free Upper Bounds on Classical TV

This module formalizes Section 1.1 (`\label{sec:DF_UCB_original_TV}`) and Appendix A.1
(`thm:hardness`) of `arXiv:2602.05862v3`, establishing that any distribution-free upper confidence
bound (`DF-UCB`) for classical total variation distance `Papers.«arxiv-2602.05862».probTvDist`
satisfies `1 ≤ U z` with probability at least `1 - α` whenever `P` and `Q` share no atoms
(`Disjoint {x | 0 < P {x}} {x | 0 < Q {x}}`), and consequently `U z = 1` with probability at
least `1 - α` when `U` takes values in `[0, 1]` (or even `(-∞, 1]`).

## Main declarations

- `Papers.«arxiv-2602.05862».thm_hardness_ge`
- `Papers.«arxiv-2602.05862».thm_hardness`
- `Papers.«arxiv-2602.05862».thm_hardness_witness`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{thm:hardness}` (`main.tex:241-247`, proof `main.tex:692-711`): `thm_hardness_ge`,
    `thm_hardness`, and `thm_hardness_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section Hardness

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def measureAtoms {α : Type*} [MeasurableSpace α] (ν : Measure α) : Set α :=
  {x | 0 < ν {x}}

private lemma measureAtoms_def {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    measureAtoms ν = {x | 0 < ν {x}} := by
  rfl

private lemma mem_measureAtoms_iff {α : Type*} [MeasurableSpace α] (ν : Measure α) (x : α) :
    x ∈ measureAtoms ν ↔ 0 < ν {x} := by
  rfl

private lemma countable_measureAtoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsFiniteMeasure ν] : (measureAtoms ν).Countable := by
  rw [measureAtoms_def]
  exact Measure.countable_meas_level_set_pos (μ := ν) measurable_id

private lemma measure_measureAtoms_eq_zero {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (P Q : Measure E)
    [IsProbabilityMeasure Q] (hdisj : Disjoint (measureAtoms P) (measureAtoms Q)) :
    P (measureAtoms Q) = 0 := by
  have hcount : Countable (measureAtoms Q) := (countable_measureAtoms Q).to_subtype
  have hsub : measureAtoms Q = ⋃ x : measureAtoms Q, ({x.1} : Set E) := by
    ext z; simp
  rw [hsub]
  refine measure_iUnion_null fun x ↦ ?_
  have hxnot : x.1 ∉ measureAtoms P := Set.disjoint_right.1 hdisj x.2
  rw [mem_measureAtoms_iff, not_lt, nonpos_iff_eq_zero] at hxnot
  exact hxnot

private lemma ae_notMem_measureAtoms_iidLaw {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {N : ℕ} (P Q : Measure E) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hdisj : Disjoint (measureAtoms P) (measureAtoms Q)) :
    ∀ᵐ xs ∂iidLaw N P, ∀ i : Fin N, xs i ∉ measureAtoms Q := by
  rw [ae_all_iff]
  intro i
  have hP0 : P (measureAtoms Q) = 0 := measure_measureAtoms_eq_zero P Q hdisj
  have hmp : MeasurePreserving (fun xs : Fin N → E ↦ xs i) (iidLaw N P) P := by
    rw [iidLaw_def]; exact measurePreserving_eval (fun _ : Fin N ↦ P) i
  have hpre : iidLaw N P ((fun xs : Fin N → E ↦ xs i) ⁻¹' measureAtoms Q) = 0 := by
    rw [hmp.measure_preimage (countable_measureAtoms Q).measurableSet.nullMeasurableSet, hP0]
  exact ae_iff.2 (by convert hpre using 2; ext xs; simp)

private lemma probTvDist_empMeasure_eq_one_of_notMem_atoms {d N : ℕ} (hN : 1 ≤ N)
    (Q : Measure (Euc d)) [IsProbabilityMeasure Q] (xs : Fin N → Euc d)
    (hxs : ∀ i : Fin N, xs i ∉ measureAtoms Q) :
    probTvDist (empMeasure xs) Q = 1 := by
  have := isProbabilityMeasure_empMeasure hN xs
  let F : Finset (Euc d) := Finset.image xs Finset.univ
  let A : Set (Euc d) := (F : Set (Euc d))
  have hA_meas : MeasurableSet A := F.measurableSet
  have hempA : (empMeasure xs).real A = 1 := by
    rw [← integral_indicator_one hA_meas, integral_empMeasure]
    have hsum : ∑ i : Fin N, A.indicator (1 : Euc d → ℝ) (xs i) = (N : ℝ) := by
      calc ∑ i : Fin N, A.indicator (1 : Euc d → ℝ) (xs i)
          = ∑ _i : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦
              Set.indicator_of_mem
                (Finset.mem_coe.2 (Finset.mem_image_of_mem xs (Finset.mem_univ i))) _
        _ = (N : ℝ) := by simp
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hsum, inv_mul_cancel₀ hN0]
  have hQA0 : Q A = 0 := by
    have hsub : A ⊆ ⋃ i : Fin N, ({xs i} : Set (Euc d)) := by
      intro z hz
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hz) with ⟨i, _, rfl⟩
      exact Set.mem_iUnion.2 ⟨i, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
    have hi := hxs i
    rw [mem_measureAtoms_iff, not_lt, nonpos_iff_eq_zero] at hi
    exact hi
  have hQA_real : Q.real A = 0 := by rw [measureReal_def, hQA0, ENNReal.toReal_zero]
  have hge : 1 ≤ probTvDist (empMeasure xs) Q := by
    have hsub := measureReal_sub_le_probTvDist (empMeasure xs) Q hA_meas
    linarith
  exact le_antisymm (probTvDist_le_one _ _) hge

private lemma map_injective_pi_eq_iidLaw_h {E : Type*} [MeasurableSpace E] {n N : ℕ}
    (P : Measure E) [IsProbabilityMeasure P] {k : Fin n → Fin N} (hk : Function.Injective k) :
    (iidLaw N P).map (fun x i ↦ x (k i)) = iidLaw n P := by
  rw [iidLaw_def, iidLaw_def]
  have hpre := (iIndepFun_pi (μ := fun _ : Fin N ↦ P) (X := fun (_ : Fin N) ↦ (id : E → E))
    fun _ ↦ aemeasurable_id).precomp hk
  exact (hpre.hasLaw_pi fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ P) (k i)).hasLaw).map_eq

private lemma sampleWithoutReplacement_iidLaw_h {E : Type*} [MeasurableSpace E] {n N : ℕ}
    (hnN : n ≤ N) (P : Measure E) [IsProbabilityMeasure P] :
    TauCeti.Probability.sampleWithoutReplacement (ι := Fin n) (κ := Fin N) (iidLaw N P) =
      iidLaw n P := by
  let E_inj : Set (Fin n → Fin N) := {k | Function.Injective k}
  let emb : Fin n → Fin N := Fin.castLE hnN
  have hemb : Function.Injective emb := fun _ _ hab ↦ Fin.castLE_inj.1 hab
  let μ_sel : Measure (Fin n → Fin N) := uniformOn E_inj
  have hμ_prob : IsProbabilityMeasure μ_sel :=
    isProbabilityMeasure_uniformOn (Set.toFinite E_inj) ⟨emb, hemb⟩
  have hμ_ae : ∀ᵐ k ∂μ_sel, Function.Injective k := by
    rw [ae_iff]; change μ_sel E_injᶜ = 0
    rw [measure_compl (Set.toFinite E_inj).measurableSet (measure_ne_top _ _), measure_univ,
      uniformOn_self (Set.toFinite E_inj) ⟨emb, hemb⟩, tsub_self]
  rw [TauCeti.Probability.sampleWithoutReplacement_def,
    TauCeti.Probability.samplePopulation_eq_bind,
    Measure.bind_congr_right (hμ_ae.mono fun k hk ↦ map_injective_pi_eq_iidLaw_h P hk),
    Measure.bind_const, measure_univ, one_smul]

private lemma hardness_resample_bound {d n m N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    {α : ℝ} (hα1 : α ≤ 1)
    (U : ((Fin n → Euc d) × (Fin m → Euc d)) × I → ℝ)
    (hU : IsDFUCB probTvDist α U)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hdisj : Disjoint (measureAtoms P) (measureAtoms Q)) :
    1 - α - (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) ≤
      (randomizedSampleLaw n m P Q).real {z | 1 ≤ U z} := by
  have hN : 1 ≤ N := hn.trans hnN
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  let S : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) := {z | 1 ≤ U z}
  let B := toMeasurable (randomizedSampleLaw n m P Q) S
  let e_assoc : ((Fin n → Euc d) × (Fin m → Euc d)) × I ≃ᵐ
      (Fin n → Euc d) × ((Fin m → Euc d) × I) := MeasurableEquiv.prodAssoc
  let B' := e_assoc.symm ⁻¹' B
  have hB'_meas : MeasurableSet B' := e_assoc.symm.measurable (measurableSet_toMeasurable _ _)
  let μYQ : Measure ((Fin m → Euc d) × I) := (iidLaw m Q).prod (volume : Measure I)
  have hmap_assoc (ν : Measure (Fin n → Euc d)) [IsProbabilityMeasure ν] :
      ((ν.prod (iidLaw m Q)).prod (volume : Measure I)) B = (ν.prod μYQ) B' := by
    have hpa := MeasurePreserving.symm e_assoc
      (measurePreserving_prodAssoc ν (iidLaw m Q) (volume : Measure I))
    rw [← Measure.map_apply e_assoc.symm.measurable (measurableSet_toMeasurable _ _)]
    exact congrArg (fun m ↦ m B) hpa.map_eq.symm
  let ρ_with :=
    TauCeti.Probability.sampleWithReplacement (ι := Fin n) (κ := Fin N) (iidLaw N P)
  let ρ_without :=
    TauCeti.Probability.sampleWithoutReplacement (ι := Fin n) (κ := Fin N) (iidLaw N P)
  have hwithout_eq : ρ_without = iidLaw n P := sampleWithoutReplacement_iidLaw_h hnN P
  have : IsProbabilityMeasure ρ_without := hwithout_eq ▸ isProbabilityMeasure_iidLaw n P
  have hwith_le_without :
      (ρ_with.prod μYQ) B' ≤ (ρ_without.prod μYQ) B' + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
    rw [Measure.prod_apply_symm hB'_meas, Measure.prod_apply_symm hB'_meas]
    have hpt (p : (Fin m → Euc d) × I) : ρ_with ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') ≤
        ρ_without ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
      have h0 : ρ_with ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') ≤
          ρ_without ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') +
            ((Fintype.card (Fin n)).choose 2 : ℝ≥0∞) / Fintype.card (Fin N) :=
        TauCeti.Probability.sampleWithReplacement_le_sampleWithoutReplacement_add
          ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B')
      rwa [Fintype.card_fin, Fintype.card_fin] at h0
    calc ∫⁻ p, ρ_with ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') ∂μYQ
        ≤ ∫⁻ p, (ρ_without ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') +
            ((n.choose 2 : ℕ) : ℝ≥0∞) / N) ∂μYQ := lintegral_mono hpt
      _ = (∫⁻ p, ρ_without ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') ∂μYQ) +
            ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  let μ_all : Measure (Fin n → Fin N) := uniformOn (Set.univ : Set (Fin n → Fin N))
  have hμ_all_prob : IsProbabilityMeasure μ_all :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨fun _ ↦ ⟨0, hN⟩, Set.mem_univ _⟩
  have hwith_eq_bind :
      (ρ_with.prod μYQ) B' =
        ∫⁻ xs, (randomizedSampleLaw n m (empMeasure xs) Q) B ∂(iidLaw N P) := by
    have hsw : ρ_with = TauCeti.Probability.samplePopulation μ_all (iidLaw N P) :=
      TauCeti.Probability.sampleWithReplacement_eq_samplePopulation_uniformOn (iidLaw N P)
    let Φ : (Fin n → Fin N) × (((Fin m → Euc d) × I) × (Fin N → Euc d)) →
        (Fin n → Euc d) × ((Fin m → Euc d) × I) := fun q ↦ (fun i ↦ q.2.2 (q.1 i), q.2.1)
    have hΦ : Measurable Φ :=
      ((TauCeti.Probability.measurable_reindexPopulation (α := Euc d) (ι := Fin n)
        (κ := Fin N)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd)
    have hmeas_swap : Measurable (Function.uncurry fun
        (p : (Fin m → Euc d) × I) (xs : Fin N → Euc d) ↦
        μ_all ((fun k i ↦ xs (k i)) ⁻¹' ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B'))) := by
      convert measurable_measure_prodMk_right (μ := μ_all) (hΦ hB'_meas) using 1
      ext ⟨p, xs⟩; rfl
    rw [Measure.prod_apply_symm hB'_meas]
    have hrw (p : (Fin m → Euc d) × I) :
        ρ_with ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') =
          ∫⁻ xs, μ_all ((fun k i ↦ xs (k i)) ⁻¹' ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B'))
            ∂(iidLaw N P) :=
      hsw ▸ TauCeti.Probability.samplePopulation_apply_population
        (hB'_meas.preimage measurable_prodMk_right)
    simp_rw [hrw]
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    refine lintegral_congr fun xs ↦ ?_
    have hemp_eq : iidLaw n (empMeasure xs) = μ_all.map (fun k i ↦ xs (k i)) := by
      rw [iidLaw_def, empMeasure_def]
      have hpeq := TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn
        (ι := Fin n) (κ := Fin N) xs
      rw [ProbabilityMeasure.toMeasure_pi] at hpeq
      have heach :
          (TauCeti.Probability.empiricalFiniteMeasure xs : Measure (Euc d)) =
            (TauCeti.Probability.empiricalMeasureOfFintype xs : Measure (Euc d)) := by
        rw [← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype xs,
          ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
      simpa only [heach] using hpeq
    have hinner (p : (Fin m → Euc d) × I) :
        μ_all ((fun k i ↦ xs (k i)) ⁻¹' ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B')) =
          (iidLaw n (empMeasure xs)) ((fun x : Fin n → Euc d ↦ (x, p)) ⁻¹' B') := by
      rw [hemp_eq, Measure.map_apply (TauCeti.Probability.measurable_readPopulation xs)
        (hB'_meas.preimage measurable_prodMk_right)]
    have := isProbabilityMeasure_empMeasure hN xs
    simp_rw [hinner, ← Measure.prod_apply_symm hB'_meas]
    rw [randomizedSampleLaw_def, twoSampleLaw_def]
    exact (hmap_assoc (iidLaw n (empMeasure xs))).symm
  have hae_low : ∀ᵐ xs ∂(iidLaw N P),
      ENNReal.ofReal (1 - α) ≤ randomizedSampleLaw n m (empMeasure xs) Q B := by
    filter_upwards [ae_notMem_measureAtoms_iidLaw P Q hdisj (N := N)] with xs hxs
    have := isProbabilityMeasure_empMeasure hN xs
    have htv := probTvDist_empMeasure_eq_one_of_notMem_atoms hN Q xs hxs
    have h2 : 1 - α ≤ (randomizedSampleLaw n m (empMeasure xs) Q).real B :=
      ((isDFUCB_iff _ _ _).1 hU (empMeasure xs) Q).trans (measureReal_mono fun z hz ↦
        subset_toMeasurable _ _ (by rw [htv] at hz; exact hz))
    rw [measureReal_def] at h2
    exact (ENNReal.ofReal_le_ofReal h2).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hchain : ENNReal.ofReal (1 - α) ≤
      randomizedSampleLaw n m P Q S + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
    calc ENNReal.ofReal (1 - α)
        = ∫⁻ _xs, ENNReal.ofReal (1 - α) ∂(iidLaw N P) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ xs, randomizedSampleLaw n m (empMeasure xs) Q B ∂(iidLaw N P) :=
          lintegral_mono_ae hae_low
      _ = (ρ_with.prod μYQ) B' := hwith_eq_bind.symm
      _ ≤ (ρ_without.prod μYQ) B' + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := hwith_le_without
      _ = randomizedSampleLaw n m P Q S + ((n.choose 2 : ℕ) : ℝ≥0∞) / N := by
          rw [hwithout_eq, ← hmap_assoc (iidLaw n P), ← twoSampleLaw_def,
            ← randomizedSampleLaw_def, measure_toMeasurable]
  have htop_col : ((n.choose 2 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.2 (zero_lt_one.trans_le hN).ne')
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, htop_col⟩) hchain
  rw [ENNReal.toReal_add (measure_ne_top _ _) htop_col, ← measureReal_def,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sub_nonneg.2 hα1)] at hreal
  have hchoose_real : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (show 2 * n.choose 2 = n * (n - 1) by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd])
    push_cast at hcast; rw [Nat.cast_sub hn, Nat.cast_one] at hcast; linarith
  rw [hchoose_real] at hreal
  linarith [show (n : ℝ) * ((n : ℝ) - 1) / 2 / (N : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) by ring]

/-- **Impossibility theorem (inequality form)**: any `DF-UCB` on classical total variation
distance satisfies `1 ≤ U z` with probability at least `1 - α` whenever `P` and `Q` have disjoint
sets of atoms. -/
theorem thm_hardness_ge {d n m : ℕ} (_hd : 1 ≤ d) (hn : 1 ≤ n) (_hm : 1 ≤ m)
    {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ)
    (hU : IsDFUCB probTvDist α U)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hdisj : Disjoint {x | 0 < P {x}} {x | 0 < Q {x}}) :
    1 - α ≤ (randomizedSampleLaw n m P Q).real {z | 1 ≤ U z} := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let N : ℕ := max n (Nat.ceil ((n : ℝ) ^ 2 / ε) + 1)
  have hnN : n ≤ N := le_max_left _ _
  have hN_gt : (n : ℝ) ^ 2 / ε < (N : ℝ) := by
    have h1 : (n : ℝ) ^ 2 / ε ≤ Nat.ceil ((n : ℝ) ^ 2 / ε) := Nat.le_ceil _
    have h2 : (Nat.ceil ((n : ℝ) ^ 2 / ε) : ℝ) < (Nat.ceil ((n : ℝ) ^ 2 / ε) + 1 : ℕ) := by
      push_cast; linarith
    have hle : Nat.ceil ((n : ℝ) ^ 2 / ε) + 1 ≤ N := le_max_right n _
    exact (h1.trans_lt h2).trans_le (Nat.cast_le.2 hle)
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (sq_nonneg _) hε.le) hN_gt
  have hcol_lt : (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) < ε := by
    have hnum : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hdiv : (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) ≤ (n : ℝ) ^ 2 / (N : ℝ) := by
      calc (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ))
          ≤ (n : ℝ) ^ 2 / (2 * (N : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (n : ℝ) ^ 2 / (N : ℝ) := by
            by_cases hn0 : (n : ℝ) ^ 2 = 0
            · simp [hn0]
            · exact div_le_div_of_nonneg_left (sq_nonneg _) hN_pos (by linarith)
    have hNε : (n : ℝ) ^ 2 / (N : ℝ) < ε :=
      (div_lt_iff₀ hN_pos).2 (by rw [mul_comm]; exact (div_lt_iff₀ hε).1 hN_gt)
    exact hdiv.trans_lt hNε
  have hres := hardness_resample_bound hn hnN hα1 U hU P Q hdisj
  linarith

/-- **Impossibility of non-trivial distribution-free upper bounds on classical TV**: any `DF-UCB`
`U` satisfying `∀ z, U z ≤ 1` attains `U z = 1` with probability at least `1 - α` whenever `P` and
`Q` have disjoint sets of atoms. While the paper states `U ∈ [0, 1]`, only the upper bound
`∀ z, U z ≤ 1` is needed. -/
theorem thm_hardness {d n m : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d))) × I → ℝ)
    (hU : IsDFUCB probTvDist α U) (hU_le : ∀ z, U z ≤ 1)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hdisj : Disjoint {x | 0 < P {x}} {x | 0 < Q {x}}) :
    1 - α ≤ (randomizedSampleLaw n m P Q).real {z | U z = 1} := by
  have hset : {z | (1 : ℝ) ≤ U z} = {z | U z = 1} := by
    ext z; exact ⟨fun h ↦ le_antisymm (hU_le z) h, fun h ↦ h.ge⟩
  rw [← hset]
  exact thm_hardness_ge hd hn hm hα0 hα1 U hU P Q hdisj

private lemma disjoint_measureAtoms_dirac_of_ne {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {x₀ x₁ : E} (hne : x₀ ≠ x₁) :
    Disjoint (measureAtoms (Measure.dirac x₀)) (measureAtoms (Measure.dirac x₁)) := by
  rw [Set.disjoint_left]
  intro x hxP hxQ
  rw [mem_measureAtoms_iff] at hxP hxQ
  have hxx0 : x = x₀ := by
    by_contra h
    rw [Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_notMem (by simp [Ne.symm h])] at hxP
    simp at hxP
  have hxx1 : x = x₁ := by
    by_contra h
    rw [Measure.dirac_apply' _ (measurableSet_singleton x),
      Set.indicator_of_notMem (by simp [Ne.symm h])] at hxQ
    simp at hxQ
  exact hne (hxx0.symm.trans hxx1)

private lemma e1_ne_zero :
    (0 : Euc 1) ≠ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1) := by
  intro h
  have h0 := congrArg (fun v : Euc 1 ↦ v 0) h
  simp at h0

/-- Non-vacuity witness for `thm_hardness`: `U := fun _ ↦ 1` satisfies
`IsDFUCB probTvDist (1 / 2) U`, `∀ z, 0 ≤ U z ∧ U z ≤ 1`, and the disjoint-atoms hypothesis on two
distinct Dirac distributions in `EuclideanSpace ℝ (Fin 1)`. -/
theorem thm_hardness_witness :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P)
      (_ : IsProbabilityMeasure Q)
      (U : ((Fin 1 → EuclideanSpace ℝ (Fin 1)) ×
        (Fin 1 → EuclideanSpace ℝ (Fin 1))) × I → ℝ),
      IsDFUCB probTvDist (1 / 2 : ℝ) U ∧ (∀ z, 0 ≤ U z ∧ U z ≤ 1) ∧
        Disjoint {x | 0 < P {x}} {x | 0 < Q {x}} ∧
        1 - (1 / 2 : ℝ) ≤ (randomizedSampleLaw 1 1 P Q).real {z | U z = 1} := by
  let P : Measure (Euc 1) := Measure.dirac (0 : Euc 1)
  let Q : Measure (Euc 1) := Measure.dirac ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1))
  let U : ((Fin 1 → Euc 1) × (Fin 1 → Euc 1)) × I → ℝ := fun _ ↦ 1
  have hU : IsDFUCB probTvDist (1 / 2 : ℝ) U := by
    refine (isDFUCB_iff _ _ _).2 fun P' Q' _ _ ↦ ?_
    have huniv : {z : ((Fin 1 → Euc 1) × (Fin 1 → Euc 1)) × I |
        probTvDist P' Q' ≤ U z} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, U]
      exact probTvDist_le_one P' Q'
    rw [huniv, probReal_univ]; norm_num
  have hdisj : Disjoint {x | 0 < P {x}} {x | 0 < Q {x}} :=
    disjoint_measureAtoms_dirac_of_ne e1_ne_zero
  refine ⟨P, Q, inferInstance, inferInstance, U, hU, fun _ ↦ ⟨zero_le_one, le_rfl⟩, hdisj,
    thm_hardness le_rfl le_rfl le_rfl (by norm_num) (by norm_num) U hU (fun _ ↦ le_rfl) P Q hdisj⟩

end Hardness

end Papers.arxiv_2602_05862
