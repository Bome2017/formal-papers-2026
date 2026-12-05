module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.StoppingTimeProduct

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.Renyi.Entropy
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Basic

/-!
# Information-Theoretic Lower Bound and Strict Non-Attainment

Formalization of `thm:lower-bound` (L817–831) and `prop:lower-bound-strict` (L835–849) from
Section 3 of `arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac
Fair-Sampling Construction* by Claude Gravel), using Wald's entropy identity for stopped words,
the Shannon grouping identity, KL-divergence uniqueness, and a non-vacuity witness on `Fin 2`.

## Main declarations

- `stoppedWord`, `shannonEntropy_stoppedWord`: stopped trajectory word and Wald entropy identity
  `H(a_1, ..., a_τ) = E[τ] * H(π)`.
- `one_le_of_isFairStoppingTime`, `thm_lower_bound`, `thm_lower_bound_real`: lower bound
  `log m / H(π) ≤ E[τ]` for every fair stopping rule `τ ∈ 𝔄_m`.
- `prop_lower_bound_strict`, `prop_lower_bound_strict_real`, `lower_bound_strict_nonvacuous_fin2`:
  strict inequality `log m / H(π) < E[τ]` for all `m ≥ 2` and non-degenerate `π`, plus witness.

## Source correspondence (`manuscript_arxiv_v2.tex`)

- Section 3 (`\label{thm:lower-bound}`, L817–831): `thm_lower_bound`, `thm_lower_bound_real`.
- Section 3 (`\label{prop:lower-bound-strict}`, L835–849): `prop_lower_bound_strict`,
  `prop_lower_bound_strict_real`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2608_20234

/-! ### Part 2: Information-Theoretic Lower Bound and Strictness -/

section LowerBoundAndStrictness

variable {I : Type*}

/-- Stopped prefix word `(a_0, ..., a_{τ - 1})` generated up to stopping time `τ`. -/
noncomputable def stoppedWord (τ : (ℕ → I) → WithTop ℕ) (ω : ℕ → I) : List I :=
  prefixWord (τ ω).untopA ω

/-- Definitional unfolding of `stoppedWord`. -/
lemma stoppedWord_def (τ : (ℕ → I) → WithTop ℕ) (ω : ℕ → I) :
    stoppedWord τ ω = prefixWord (τ ω).untopA ω := by rfl

private lemma drawFiltration_le_comap_prefixWord [MeasurableSpace I]
    [MeasurableSpace (List I)] [DiscreteMeasurableSpace (List I)] (t : ℕ) :
    drawFiltration I t ≤ MeasurableSpace.comap (prefixWord t) inferInstance := by
  rw [drawFiltration_def, prefixFiltration_def]
  refine iSup₂_le fun k hk s hs ↦ ?_
  rcases hs with ⟨B, _, rfl⟩
  refine ⟨{w : List I | ∃ h : k < w.length, w[k]'h ∈ B}, MeasurableSet.of_discrete, ?_⟩
  ext ω; simp [prefixWord_def, hk]

private lemma wordCylinder_subset_or_disjoint_of_measurableSet_drawFiltration [MeasurableSpace I]
    {t : ℕ} {S : Set (ℕ → I)} (hS : MeasurableSet[drawFiltration I t] S)
    {w : List I} (hw : w.length = t) :
    wordCylinder w ⊆ S ∨ Disjoint (wordCylinder w) S := by
  let _ : MeasurableSpace (List I) := ⊤
  have _ : DiscreteMeasurableSpace (List I) := ⟨fun _ ↦ trivial⟩
  obtain ⟨U, _, rfl⟩ := drawFiltration_le_comap_prefixWord t S hS
  by_cases hwU : w ∈ U
  · exact Or.inl fun ω hω ↦ by
      change prefixWord t ω ∈ U; rwa [(mem_wordCylinder_iff_prefixWord_eq hw ω).mp hω]
  · exact Or.inr (Set.disjoint_left.mpr fun ω hω hmem ↦ hwU (by
      change prefixWord t ω ∈ U at hmem
      rwa [(mem_wordCylinder_iff_prefixWord_eq hw ω).mp hω] at hmem))

private lemma ne_top_and_stoppedWord_eq_iff (τ : (ℕ → I) → WithTop ℕ) (w : List I) (ω : ℕ → I) :
    (τ ω ≠ ⊤ ∧ stoppedWord τ ω = w) ↔ τ ω = (w.length : WithTop ℕ) ∧ ω ∈ wordCylinder w := by
  constructor
  · rintro ⟨hfin, hw⟩
    lift τ ω to ℕ using hfin with t ht
    have huntop : (τ ω).untopA = t := by rw [← ht]; rfl
    have hlen : w.length = t := by rw [← hw, stoppedWord_def, huntop, length_prefixWord]
    refine ⟨by rw [hlen]; rfl, (mem_wordCylinder_iff_prefixWord_eq hlen ω).mpr ?_⟩
    rwa [stoppedWord_def, huntop] at hw
  · rintro ⟨ht, hcyl⟩
    have huntop : (τ ω).untopA = w.length := by rw [ht]; rfl
    exact ⟨by rw [ht]; exact WithTop.coe_ne_top, by
      rw [stoppedWord_def, huntop]; exact (mem_wordCylinder_iff_prefixWord_eq rfl ω).mp hcyl⟩

private lemma measurable_stoppedWord [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace (List I)] {τ : (ℕ → I) → WithTop ℕ}
    (hτ : IsStoppingTime (drawFiltration I) τ) :
    Measurable (stoppedWord τ) := by
  refine measurable_to_countable' fun w ↦ ?_
  have hpre : stoppedWord τ ⁻¹' {w} = ({ω | τ ω = (w.length : WithTop ℕ)} ∩ wordCylinder w) ∪
      (if w.length = (⊤ : WithTop ℕ).untopA then {ω | τ ω = ⊤} ∩ wordCylinder w else ∅) := by
    ext ω
    by_cases hfin : τ ω = ⊤
    · split_ifs with hlen
      · change stoppedWord τ ω = w ↔
          (τ ω = (w.length : WithTop ℕ) ∧ ω ∈ wordCylinder w) ∨
          (τ ω = ⊤ ∧ ω ∈ wordCylinder w)
        rw [stoppedWord_def, hfin]
        exact ⟨fun hw ↦ Or.inr ⟨rfl, (mem_wordCylinder_iff_prefixWord_eq hlen ω).mpr hw⟩,
          fun h ↦ h.elim (fun hc ↦ absurd hc.1 (WithTop.coe_ne_top (a := w.length)).symm)
            (fun hc ↦ (mem_wordCylinder_iff_prefixWord_eq hlen ω).mp hc.2)⟩
      · change stoppedWord τ ω = w ↔
          (τ ω = (w.length : WithTop ℕ) ∧ ω ∈ wordCylinder w) ∨ False
        rw [stoppedWord_def, hfin]
        exact ⟨fun hw ↦ absurd (by rw [← hw, length_prefixWord]) hlen,
          fun h ↦ h.elim (fun hc ↦ absurd hc.1 (WithTop.coe_ne_top (a := w.length)).symm)
            False.elim⟩
    · have h1 : stoppedWord τ ω = w ↔ τ ω = (w.length : WithTop ℕ) ∧ ω ∈ wordCylinder w :=
        ⟨fun hw ↦ (ne_top_and_stoppedWord_eq_iff τ w ω).mp ⟨hfin, hw⟩,
          fun h ↦ ((ne_top_and_stoppedWord_eq_iff τ w ω).mpr h).2⟩
      split_ifs
      · change stoppedWord τ ω = w ↔
          (τ ω = (w.length : WithTop ℕ) ∧ ω ∈ wordCylinder w) ∨
          (τ ω = ⊤ ∧ ω ∈ wordCylinder w)
        rw [h1]; exact ⟨Or.inl, fun h ↦ h.elim id fun hc ↦ absurd hc.1 hfin⟩
      · change stoppedWord τ ω = w ↔
          (τ ω = (w.length : WithTop ℕ) ∧ ω ∈ wordCylinder w) ∨ False
        rw [h1]; exact ⟨Or.inl, fun h ↦ h.elim id False.elim⟩
  rw [hpre]
  refine (((drawFiltration I).le w.length _ (hτ.measurableSet_eq w.length)).inter
    (measurableSet_wordCylinder w)).union ?_
  split_ifs
  · exact hτ.measurableSet_eq_top.inter (measurableSet_wordCylinder w)
  · exact MeasurableSet.empty

/-- For `m ≥ 2`, any fair `m`-way stopping time `τ` satisfies `1 ≤ τ ω` everywhere. -/
lemma one_le_of_isFairStoppingTime [MeasurableSpace I] {m : ℕ} (hm : 2 ≤ m)
    {τ : (ℕ → I) → WithTop ℕ} (hfair : IsFairStoppingTime I m τ)
    {π : PMF I} (hπ : IsNonDegenerate π) (ω : ℕ → I) : (1 : WithTop ℕ) ≤ τ ω := by
  rw [isFairStoppingTime_def] at hfair
  obtain ⟨hτ, A, hA_meas, _, _, hA_prob⟩ := hfair
  have hle0_bot : MeasurableSet[⊥] {ω' : ℕ → I | τ ω' ≤ (0 : WithTop ℕ)} := by
    rw [← drawFiltration_zero I]; exact hτ 0
  have hle0_empty : {ω' : ℕ → I | τ ω' ≤ (0 : WithTop ℕ)} = ∅ := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hle0_bot with h | h
    · exact h
    · exfalso
      let j : Fin m := ⟨0, by omega⟩
      have hAj_bot : MeasurableSet[⊥] (A j) := by
        have hinter : A j = A j ∩ {ω' : ℕ → I | τ ω' ≤ (0 : WithTop ℕ)} := by rw [h, Set.inter_univ]
        rw [hinter, ← drawFiltration_zero I]; exact (hA_meas j).2 0
      rcases MeasurableSpace.measurableSet_bot_iff.mp hAj_bot with h0 | h1
      · have hp := hA_prob π hπ j; rw [h0, measure_empty] at hp
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m) hp.symm
      · have hp := hA_prob π hπ j; rw [h1, measure_univ] at hp
        have h1m : (1 : ℝ≥0∞) < m := by exact_mod_cast (by omega : 1 < m)
        exact (ENNReal.inv_lt_one.mpr h1m).ne hp.symm
  by_contra! hlt
  have hle0 : τ ω ≤ (0 : WithTop ℕ) := match h : τ ω with
    | ⊤ => by rw [h] at hlt; exact absurd hlt (not_lt.mpr le_top)
    | (n : ℕ) => by rw [h] at hlt; exact WithTop.coe_le_coe.mpr (Nat.lt_one_iff.mp
        (WithTop.coe_lt_coe.mp hlt)).le
  have hmem : ω ∈ (∅ : Set (ℕ → I)) := hle0_empty ▸ hle0
  exact hmem

private lemma measurePreserving_eval_sourceMeasure [MeasurableSpace I] (π : PMF I) (k : ℕ) :
    MeasurePreserving (fun ω : ℕ → I ↦ ω k) (sourceMeasure π) π.toMeasure where
  measurable := measurable_pi_apply k
  map_eq := by
    have hev : (fun ω : ℕ → I ↦ ω k) =
        (fun g : ({k} : Finset ℕ) → I ↦ g ⟨k, Finset.mem_singleton_self k⟩) ∘
          Finset.restrict {k} := rfl
    have hm_eval : Measurable (fun g : ({k} : Finset ℕ) → I ↦
        g ⟨k, Finset.mem_singleton_self k⟩) := measurable_pi_apply _
    rw [hev, ← Measure.map_map hm_eval (Finset.measurable_restrict {k}),
      sourceMeasure_def, Measure.infinitePiNat_map_restrict,
      (measurePreserving_eval (fun _ : ({k} : Finset ℕ) ↦ π.toMeasure)
        ⟨k, Finset.mem_singleton_self k⟩).map_eq]

private lemma iIndepFun_eval_sourceMeasure [MeasurableSpace I] (π : PMF I) :
    iIndepFun (fun k (ω : ℕ → I) ↦ ω k) (sourceMeasure π) := by
  rw [iIndepFun_iff_finset]
  intro s
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i.1).aemeasurable)]
  change Measure.map (s.restrict : (ℕ → I) → (s → I)) (sourceMeasure π) =
    Measure.pi fun i : s ↦ Measure.map (fun ω : ℕ → I ↦ ω i.1) (sourceMeasure π)
  nth_rw 1 [sourceMeasure_def]
  rw [Measure.infinitePiNat_map_restrict]
  congr 1; funext i; exact (measurePreserving_eval_sourceMeasure π i.1).map_eq.symm

private lemma prod_toReal_eq_pmfMonomialReal (π : PMF I) :
    ∀ (t : ℕ) (ω : ℕ → I),
      ∏ k ∈ Finset.range t, (π (ω k)).toReal = pmfMonomialReal π (wordCounts (prefixWord t ω))
  | 0, _ => by simp
  | t + 1, ω => by
    rw [Finset.prod_range_succ, prod_toReal_eq_pmfMonomialReal π t ω, wordCounts_prefixWord,
      wordCounts_prefixWord, walkState_succ, pmfMonomialReal_add, pmfMonomialReal_unitVec]

/-- **Wald's entropy identity** for stopped words:
when `H(π) < ∞` and `E[τ] < ∞`, `H(a_1, ..., a_τ) = E[τ] * H(π)`. -/
theorem shannonEntropy_stoppedWord [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {mList : MeasurableSpace (List I)} {hdisc : DiscreteMeasurableSpace (List I)}
    {π : PMF I} (hH : shannonEntropy π ≠ ⊤) {τ : (ℕ → I) → WithTop ℕ}
    (hτ : IsStoppingTime (drawFiltration I) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π) ≠ ⊤) :
    InformationTheory.shannonEntropy ((sourceMeasure π).map (stoppedWord τ)) =
      ENNReal.ofReal ((∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π)).toReal *
        (shannonEntropy π).toReal) := by
  let _ : MeasurableSpace (List I) := mList
  have _ : DiscreteMeasurableSpace (List I) := hdisc
  set P := sourceMeasure π
  set W := stoppedWord τ
  set f : I → ℝ := fun i ↦ -Real.log (π i).toReal
  set X : ℕ → (ℕ → I) → ℝ := fun k ω ↦ f (ω k)
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ neg_nonneg.mpr (Real.log_nonpos
    ENNReal.toReal_nonneg (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (π.coe_le_one i)))
  have hlint_f : ∫⁻ i, ENNReal.ofReal (f i) ∂π.toMeasure = shannonEntropy π := by
    rw [lintegral_countable', shannonEntropy_def, InformationTheory.pmfShannonEntropy_def]
    refine tsum_congr fun i ↦ ?_
    rw [PMF.toMeasure_apply_singleton π i (measurableSet_singleton i)]
    by_cases hi : π i = 0
    · simp [hi]
    · rw [← ENNReal.ofReal_toReal (π.apply_ne_top i), ← ENNReal.ofReal_mul (hf_nn i)]
      congr 1; simp [f]; ring
  have hf_int : Integrable f π.toMeasure := ⟨(measurable_of_countable f).aestronglyMeasurable, by
    simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (hf_nn _), hlint_f] using hH.lt_top⟩
  have hf_eq : ∫ i, f i ∂π.toMeasure = (shannonEntropy π).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn)
      (measurable_of_countable f).aestronglyMeasurable, hlint_f]
  have hk_meas : ∀ k, Measurable[drawFiltration I (k + 1)] (fun ω : ℕ → I ↦ ω k) := fun k ↦ by
    rw [drawFiltration_def]
    exact measurable_prefixFiltration_succ (fun m (ω : ℕ → I) ↦ ω m)
      (fun m ↦ measurable_pi_apply m) k
  have hX_meas : ∀ k, StronglyMeasurable[drawFiltration I (k + 1)] (X k) := fun k ↦
    ((measurable_of_countable f).comp (hk_meas k)).stronglyMeasurable
  have hX_ind : ∀ k, Indep (drawFiltration I k) (MeasurableSpace.comap (X k) inferInstance) P :=
    fun k ↦ by
      rw [drawFiltration_def, show X k = f ∘ (fun ω : ℕ → I ↦ ω k) from rfl,
        ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_right ((iIndepFun_eval_sourceMeasure π).indep_prefixFiltration
        (fun m ↦ measurable_pi_apply m) k)
        (MeasurableSpace.comap_mono (measurable_of_countable f).comap_le)
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    { aemeasurable_fst := ((measurable_of_countable f).comp (measurable_pi_apply k)).aemeasurable
      aemeasurable_snd := ((measurable_of_countable f).comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change Measure.map (f ∘ fun ω : ℕ → I ↦ ω k) P = Measure.map (f ∘ fun ω : ℕ → I ↦ ω 0) P
        rw [← Measure.map_map (measurable_of_countable f) (measurable_pi_apply k),
          ← Measure.map_map (measurable_of_countable f) (measurable_pi_apply 0),
          (measurePreserving_eval_sourceMeasure π k).map_eq,
          (measurePreserving_eval_sourceMeasure π 0).map_eq] }
  have hX0_int : Integrable (X 0) P :=
    (measurePreserving_eval_sourceMeasure π 0).integrable_comp_of_integrable hf_int
  have hX0_eq : ∫ ω, X 0 ω ∂P = (shannonEntropy π).toReal := by
    change ∫ ω, f (ω 0) ∂P = (shannonEntropy π).toReal
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable f).aestronglyMeasurable,
      (measurePreserving_eval_sourceMeasure π 0).map_eq, hf_eq]
  have hwald := integral_stoppedValue_partialSumProcess_of_indep
    hX_meas hX_ind hX_ident hX0_int hτ hτ_int
  have hS_int := integrable_stoppedValue_partialSumProcess_of_indep
    hX_meas hX_ind hX_ident hX0_int hτ hτ_int
  rw [hX0_eq, mul_comm (shannonEntropy π).toReal] at hwald
  have hS_nn : ∀ ω, 0 ≤ stoppedValue (partialSumProcess X) τ ω := fun ω ↦ by
    rw [stoppedValue, partialSumProcess_def]; exact Finset.sum_nonneg fun k _ ↦ hf_nn (ω k)
  have hS_lint : ∫⁻ ω, ENNReal.ofReal (stoppedValue (partialSumProcess X) τ ω) ∂P =
      ENNReal.ofReal ((∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal * (shannonEntropy π).toReal) := by
    rw [← hwald, ofReal_integral_eq_lintegral_ofReal hS_int (ae_of_all _ hS_nn)]
  have hτ_ae : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  have h_nz : ∀ᵐ ω ∂P, ∀ k : ℕ, π (ω k) ≠ 0 := ae_all_iff.mpr fun k ↦ by
    rw [ae_iff]
    have heq : {ω : ℕ → I | ¬ π (ω k) ≠ 0} = (fun ω ↦ ω k) ⁻¹' {i | π i = 0} := by
      ext ω; simp
    rw [heq, ← Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete,
      (measurePreserving_eval_sourceMeasure π k).map_eq,
      PMF.toMeasure_apply π (s := {i | π i = 0}) MeasurableSet.of_discrete]
    exact tsum_eq_zero_iff.mpr fun i ↦ by by_cases hi : π i = 0 <;> simp [hi]
  have hae_eq : (fun ω ↦ ENNReal.ofReal (stoppedValue (partialSumProcess X) τ ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (-Real.log ((P.map W).real {W ω})) := by
    filter_upwards [hτ_ae, h_nz] with ω hfin hnz
    set w := W ω
    obtain ⟨ht_eq, hcyl⟩ := (ne_top_and_stoppedWord_eq_iff τ w ω).mp ⟨hfin, rfl⟩
    have huntop : (τ ω).untopA = w.length := by rw [ht_eq]; rfl
    have hmap_w : (P.map W) {w} = P (wordCylinder w) := by
      rw [Measure.map_apply (measurable_stoppedWord hτ) (measurableSet_singleton w)]
      have hset : P (W ⁻¹' {w}) = P {ω' | τ ω' ≠ ⊤ ∧ W ω' = w} := measure_congr (by
        filter_upwards [hτ_ae] with ω' hω'
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hω', ne_eq,
          not_false_eq_true, true_and])
      have heq_set : {ω' | τ ω' ≠ ⊤ ∧ W ω' = w} = {ω' | τ ω' = w.length} ∩ wordCylinder w := by
        ext ω'; exact ne_top_and_stoppedWord_eq_iff τ w ω'
      rw [hset, heq_set, Set.inter_comm]
      rcases wordCylinder_subset_or_disjoint_of_measurableSet_drawFiltration
          (hτ.measurableSet_eq w.length) rfl with hsub | hdisj
      · exact congrArg P (Set.inter_eq_left.mpr fun ω' hω' ↦ by simpa using hsub hω')
      · exfalso; exact (Set.disjoint_left.mp hdisj) hcyl ht_eq
    have hreal_w : (P.map W).real {w} = pmfMonomialReal π (wordCounts w) := by
      rw [Measure.real, hmap_w, sourceMeasure_wordCylinder, pmfMonomial_eq_ofReal,
        ENNReal.toReal_ofReal (pmfMonomialReal_nonneg π _)]
    have hprod_eq : pmfMonomialReal π (wordCounts w) =
        ∏ k ∈ Finset.range (τ ω).untopA, (π (ω k)).toReal := by
      rw [show w = prefixWord (τ ω).untopA ω from rfl,
        ← prod_toReal_eq_pmfMonomialReal π (τ ω).untopA ω]
    have hlog_eq : -Real.log ((P.map W).real {w}) = stoppedValue (partialSumProcess X) τ ω := by
      rw [hreal_w, hprod_eq, Real.log_prod fun k _ ↦
        (ENNReal.toReal_pos (hnz k) (π.apply_ne_top _)).ne', ← Finset.sum_neg_distrib]
      rfl
    rw [hlog_eq]
  have hmap_meas : Measurable W := measurable_stoppedWord hτ
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hmap_meas MeasurableSet.univ]; simp⟩
  have hlint_map : ∫⁻ ω, ENNReal.ofReal (-Real.log ((P.map W).real {W ω})) ∂P =
      InformationTheory.shannonEntropy (P.map W) := by
    have hfm : Measurable (fun w : List I ↦ ENNReal.ofReal (-Real.log ((P.map W).real {w}))) :=
      measurable_of_countable _
    rw [← lintegral_map hfm hmap_meas, lintegral_countable', InformationTheory.shannonEntropy_def]
    refine tsum_congr fun w ↦ ?_
    by_cases hw0 : (P.map W) {w} = 0
    · simp [Measure.real, hw0]
    · have h0 : 0 ≤ (P.map W).real {w} := ENNReal.toReal_nonneg
      have hle1 : (P.map W).real {w} ≤ 1 := by
        simpa [Measure.real] using
          ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P.map W))
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map W) {w})]
      change ENNReal.ofReal (-Real.log ((P.map W).real {w})) *
          ENNReal.ofReal ((P.map W).real {w}) =
        ENNReal.ofReal ((P.map W).real {w}).negMulLog
      rw [← ENNReal.ofReal_mul (neg_nonneg.mpr (Real.log_nonpos h0 hle1))]
      congr 1; simp [Real.negMulLog, mul_comm]
  rw [← hlint_map, ← lintegral_congr_ae hae_eq, hS_lint]

private lemma pmf_map_eq_tsum_fiber {α β : Type*} (p : PMF α) (f : α → β) (y : β) :
    p.map f y = ∑' x : {a : α // f a = y}, p x.1 := by
  classical
  rw [PMF.map_apply, show (fun a : α ↦ if y = f a then p a else 0) =
    Set.indicator {a : α | f a = y} p from funext fun a ↦ by
      by_cases ha : f a = y <;> [simp [ha]; simp [ha, Ne.symm ha]]]
  exact (tsum_subtype {a : α | f a = y} p).symm

private lemma shannonEntropy_map_grouping_id {α β : Type*} (p : PMF α) (f : α → β) :
    InformationTheory.pmfShannonEntropy p = InformationTheory.pmfShannonEntropy (p.map f) +
      ∑' y : β, ∑' x : {a : α // f a = y},
        ENNReal.ofReal (-(p x.1).toReal * Real.log ((p x.1).toReal / (p.map f y).toReal)) := by
  have hterm : ∀ y : β,
      ∑' x : {a : α // f a = y}, ENNReal.ofReal (-(p x.1).toReal * Real.log (p x.1).toReal) =
        ENNReal.ofReal (-((p.map f) y).toReal * Real.log ((p.map f) y).toReal) +
          ∑' x : {a : α // f a = y}, ENNReal.ofReal
            (-(p x.1).toReal * Real.log ((p x.1).toReal / (p.map f y).toReal)) := fun y ↦ by
    by_cases hy0 : p.map f y = 0
    · have hx0 : ∀ x : {a : α // f a = y}, p x.1 = 0 := fun x ↦
        le_antisymm (((le_tsum (fun z : {a : α // f a = y} ↦ p z.1) x).trans_eq
          (pmf_map_eq_tsum_fiber p f y).symm).trans_eq hy0) zero_le
      simp [hy0, hx0]
    · have hvy : 0 < (p.map f y).toReal := ENNReal.toReal_pos hy0 ((p.map f).apply_ne_top y)
      have hv1 : (p.map f y).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top ((p.map f).coe_le_one y)
      have hlogv_nn : 0 ≤ -Real.log (p.map f y).toReal :=
        neg_nonneg.mpr (Real.log_nonpos hvy.le hv1)
      have hpt : ∀ x : {a : α // f a = y},
          ENNReal.ofReal (-(p x.1).toReal * Real.log (p x.1).toReal) =
            p x.1 * ENNReal.ofReal (-Real.log (p.map f y).toReal) +
              ENNReal.ofReal (-(p x.1).toReal * Real.log ((p x.1).toReal / (p.map f y).toReal)) :=
        fun x ↦ by
          by_cases hx0 : p x.1 = 0
          · simp [hx0]
          · have hux : 0 < (p x.1).toReal := ENNReal.toReal_pos hx0 (p.apply_ne_top x.1)
            have hle_y : p x.1 ≤ p.map f y :=
              (le_tsum (fun z : {a : α // f a = y} ↦ p z.1) x).trans_eq
                (pmf_map_eq_tsum_fiber p f y).symm
            have huv : (p x.1).toReal / (p.map f y).toReal ≤ 1 :=
              (div_le_one hvy).mpr (ENNReal.toReal_mono ((p.map f).apply_ne_top y) hle_y)
            have hlog_uv : 0 ≤ -(p x.1).toReal * Real.log ((p x.1).toReal / (p.map f y).toReal) :=
              mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hux.le)
                (Real.log_nonpos (div_pos hux hvy).le huv)
            have hl : ENNReal.ofReal ((p x.1).toReal * (-Real.log (p.map f y).toReal)) =
                p x.1 * ENNReal.ofReal (-Real.log (p.map f y).toReal) := by
              conv_rhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top x.1)]
              rw [← ENNReal.ofReal_mul hux.le]
            rw [← hl, ← ENNReal.ofReal_add (mul_nonneg hux.le hlogv_nn) hlog_uv]
            congr 1; rw [Real.log_div hux.ne' hvy.ne']; ring
      simp_rw [hpt, tsum_add, ENNReal.tsum_mul_right, ← pmf_map_eq_tsum_fiber p f y]
      congr 1
      nth_rw 1 [← ENNReal.ofReal_toReal ((p.map f).apply_ne_top y)]
      rw [← ENNReal.ofReal_mul hvy.le]
      congr 1; ring
  rw [InformationTheory.pmfShannonEntropy_def, InformationTheory.pmfShannonEntropy_def,
    ← (Equiv.sigmaFiberEquiv f).tsum_eq, tsum_sigma']
  simp_rw [show ∀ (y : β) (x : {a : α // f a = y}), (Equiv.sigmaFiberEquiv f ⟨y, x⟩) = x.1 from
    fun _ _ ↦ rfl, hterm, tsum_add]

private lemma existsUnique_pos_fiber_of_pmfShannonEntropy_map_eq {α β : Type*} (p : PMF α)
    (f : α → β) (hp : InformationTheory.pmfShannonEntropy p ≠ ⊤)
    (heq : InformationTheory.pmfShannonEntropy (p.map f) = InformationTheory.pmfShannonEntropy p) :
    ∀ y : β, p.map f y ≠ 0 → ∃! a : α, f a = y ∧ p a ≠ 0 ∧ p a = p.map f y := by
  have hgrp := shannonEntropy_map_grouping_id p f
  have hfin : InformationTheory.pmfShannonEntropy (p.map f) ≠ ⊤ := by rw [heq]; exact hp
  rw [← heq] at hgrp
  have hex0 : ∀ y : β, ∀ x : {a : α // f a = y},
      ENNReal.ofReal (-(p x.1).toReal * Real.log ((p x.1).toReal / (p.map f y).toReal)) = 0 := by
    have hzero : ∑' y : β, ∑' x : {a : α // f a = y},
        ENNReal.ofReal (-(p x.1).toReal * Real.log ((p x.1).toReal / (p.map f y).toReal)) = 0 := by
      conv_lhs at hgrp => rw [← add_zero (InformationTheory.pmfShannonEntropy (p.map f))]
      exact ((ENNReal.add_right_inj hfin).mp hgrp).symm
    exact fun y x ↦ (tsum_eq_zero_iff.mp ((tsum_eq_zero_iff.mp hzero) y)) x
  intro y hy0
  have hne : ∃ a : α, f a = y ∧ p a ≠ 0 := by
    by_contra hnot; push Not at hnot
    apply hy0; rw [pmf_map_eq_tsum_fiber]; exact tsum_eq_zero_iff.mpr fun x ↦ hnot x.1 x.2
  obtain ⟨a₀, ha₀_f, ha₀_nz⟩ := hne
  have hle_eq : ∀ a : α, f a = y → p a ≠ 0 → p a = p.map f y := fun a haf han ↦ by
    have h0 := hex0 y ⟨a, haf⟩
    rw [ENNReal.ofReal_eq_zero] at h0
    have hua : 0 < (p a).toReal := ENNReal.toReal_pos han (p.apply_ne_top a)
    have hvy : 0 < (p.map f y).toReal := ENNReal.toReal_pos hy0 ((p.map f).apply_ne_top y)
    have hle_y : p a ≤ p.map f y :=
      (le_tsum (fun z : {z : α // f z = y} ↦ p z.1) ⟨a, haf⟩).trans_eq
        (pmf_map_eq_tsum_fiber p f y).symm
    have huv1 : (p a).toReal / (p.map f y).toReal ≤ 1 :=
      (div_le_one hvy).mpr (ENNReal.toReal_mono ((p.map f).apply_ne_top y) hle_y)
    have hlog_ge : 0 ≤ Real.log ((p a).toReal / (p.map f y).toReal) :=
      nonneg_of_mul_nonpos_right (by linarith) (neg_neg_iff_pos.mpr hua)
    have hlog0 : Real.log ((p a).toReal / (p.map f y).toReal) = 0 :=
      le_antisymm (Real.log_nonpos (div_pos hua hvy).le huv1) hlog_ge
    have hdiv1 : (p a).toReal / (p.map f y).toReal = 1 :=
      (Real.log_eq_zero.mp hlog0).resolve_left (div_pos hua hvy).ne' |>
        fun h ↦ h.resolve_right (by linarith [div_pos hua hvy])
    have heq_r : (p a).toReal = (p.map f y).toReal := (div_eq_one_iff_eq hvy.ne').mp hdiv1
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top a),
      ← ENNReal.ofReal_toReal ((p.map f).apply_ne_top y), heq_r]
  refine ⟨a₀, ⟨ha₀_f, ha₀_nz, hle_eq a₀ ha₀_f ha₀_nz⟩, fun a ⟨haf, han, _⟩ ↦ ?_⟩
  by_contra hne_a
  classical
  let z₀ : {z : α // f z = y} := ⟨a₀, ha₀_f⟩
  let z : {z : α // f z = y} := ⟨a, haf⟩
  have hzne : z₀ ≠ z := fun h ↦ hne_a (congrArg Subtype.val h).symm
  have hsum : p a₀ + p a ≤ p.map f y := by
    have hpair : ∑ z' ∈ ({z₀, z} : Finset {z' : α // f z' = y}), p z'.1 = p a₀ + p a :=
      Finset.sum_pair hzne
    rw [pmf_map_eq_tsum_fiber, ← hpair]
    exact CompleteLattice.summable.sum_le_tsum {z₀, z} fun _ _ ↦ zero_le
  rw [hle_eq a₀ ha₀_f ha₀_nz] at hsum
  exact han (by_contra fun hpa0 ↦ absurd hsum
    (not_le_of_gt (ENNReal.lt_add_right ((p.map f).apply_ne_top y) hpa0)))

private lemma cylinder_subset_of_inter_stopped_nonempty [MeasurableSpace I] {m : ℕ}
    {A : Fin m → Set (ℕ → I)} {τ : (ℕ → I) → WithTop ℕ} (hτ : IsStoppingTime (drawFiltration I) τ)
    (hA_meas : ∀ j, MeasurableSet[hτ.measurableSpace] (A j)) (w : List I) (j : Fin m)
    (hne : (A j ∩ ({ω | τ ω = (w.length : WithTop ℕ)} ∩ wordCylinder w)).Nonempty) :
    wordCylinder w ⊆ A j ∧ wordCylinder w ⊆ {ω | τ ω = (w.length : WithTop ℕ)} := by
  have hmeas : MeasurableSet[drawFiltration I w.length]
      (A j ∩ {ω | τ ω = (w.length : WithTop ℕ)}) :=
    (hτ.measurableSet_inter_eq_iff (A j) w.length).mp
      ((hA_meas j).inter (hτ.measurableSet_eq' w.length))
  rcases wordCylinder_subset_or_disjoint_of_measurableSet_drawFiltration hmeas rfl with hsub | hdisj
  · exact ⟨fun ω hω ↦ (hsub hω).1, fun ω hω ↦ (hsub hω).2⟩
  · exfalso; obtain ⟨ω, hωA, hωt, hωc⟩ := hne; exact (Set.disjoint_left.mp hdisj) hωc ⟨hωA, hωt⟩

private noncomputable def outOfWord {m : ℕ} (hm : 0 < m) (A : Fin m → Set (ℕ → I))
    (τ : (ℕ → I) → WithTop ℕ) (w : List I) : Fin m := by
  classical
  exact if h : ∃ j : Fin m,
      (A j ∩ ({ω | τ ω = (w.length : WithTop ℕ)} ∩ wordCylinder w)).Nonempty
    then Classical.choose h else ⟨0, hm⟩

private lemma outOfWord_stoppedWord_iff [MeasurableSpace I] {m : ℕ} (hm : 0 < m)
    {A : Fin m → Set (ℕ → I)} {τ : (ℕ → I) → WithTop ℕ} (hτ : IsStoppingTime (drawFiltration I) τ)
    (hA_meas : ∀ j, MeasurableSet[hτ.measurableSpace] (A j))
    (hA_disj : Pairwise (Function.onFun Disjoint A)) (hA_univ : (⋃ j, A j) = Set.univ)
    {ω : ℕ → I} (hfin : τ ω ≠ ⊤) (j : Fin m) :
    outOfWord hm A τ (stoppedWord τ ω) = j ↔ ω ∈ A j := by
  set w := stoppedWord τ ω
  obtain ⟨ht, hcyl⟩ := (ne_top_and_stoppedWord_eq_iff τ w ω).mp ⟨hfin, rfl⟩
  have hmem_ex : ∃ j₀ : Fin m,
      (A j₀ ∩ ({ω' | τ ω' = (w.length : WithTop ℕ)} ∩ wordCylinder w)).Nonempty := by
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hA_univ.symm ▸ Set.mem_univ ω)
    exact ⟨j₀, ω, hj₀, ht, hcyl⟩
  have hout : outOfWord hm A τ w = Classical.choose hmem_ex := by
    simp [outOfWord, hmem_ex]
  have hsub := (cylinder_subset_of_inter_stopped_nonempty hτ hA_meas w (Classical.choose hmem_ex)
    (Classical.choose_spec hmem_ex)).1
  have hωc : ω ∈ A (Classical.choose hmem_ex) := hsub hcyl
  rw [hout]; constructor
  · rintro rfl; exact hωc
  · intro hωj; by_contra hne
    exact (Set.disjoint_left.mp (hA_disj hne)) hωc hωj

private lemma map_outOfWord_stoppedWord [Countable I]
    [MeasurableSpace I] [DiscreteMeasurableSpace I]
    [MeasurableSpace (List I)] [DiscreteMeasurableSpace (List I)]
    {m : ℕ} (hm : 0 < m) [Nonempty (Fin m)] {π : PMF I} (hπ : IsNonDegenerate π)
    {τ : (ℕ → I) → WithTop ℕ} (hτ : IsStoppingTime (drawFiltration I) τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π) ≠ ⊤)
    {A : Fin m → Set (ℕ → I)} (hA_meas : ∀ j, MeasurableSet[hτ.measurableSpace] (A j))
    (hA_disj : Pairwise (Function.onFun Disjoint A)) (hA_univ : (⋃ j, A j) = Set.univ)
    (hA_prob : ∀ π' : PMF I, IsNonDegenerate π' → ∀ j, sourceMeasure π' (A j) = (m : ℝ≥0∞)⁻¹)
    [IsProbabilityMeasure ((sourceMeasure π).map (stoppedWord τ))] :
    ((sourceMeasure π).map (stoppedWord τ)).toPMF.map (outOfWord hm A τ) =
      PMF.uniformFintype (Fin m) := by
  set P := sourceMeasure π; set W := stoppedWord τ; set f := outOfWord hm A τ
  have hW_meas : Measurable W := measurable_stoppedWord hτ
  have hτ_ae : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  ext j; rw [PMF.map_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hsub : (∑' w : List I, @ite ℝ≥0∞ (j = f w) (Classical.propDecidable _)
        ((P.map W).toPMF w) 0) =
      ∑' w : {w : List I // f w = j}, P (W ⁻¹' {w.1}) := by
    have hind : (fun w : List I ↦ @ite ℝ≥0∞ (j = f w) (Classical.propDecidable _)
          ((P.map W).toPMF w) 0) =
        Set.indicator {w : List I | j = f w} (fun w ↦ P (W ⁻¹' {w})) := by
      ext w
      rw [Measure.toPMF_apply, Measure.map_apply hW_meas (measurableSet_singleton w)]
      by_cases hw : j = f w <;> simp [hw]
    rw [hind, ← tsum_subtype {w : List I | j = f w} (fun w ↦ P (W ⁻¹' {w}))]
    exact Equiv.tsum_eq ⟨fun w : {w : List I | j = f w} ↦ ⟨w.1, w.2.symm⟩,
      fun w : {w : List I // f w = j} ↦ ⟨w.1, w.2.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (fun w : {w : List I // f w = j} ↦ P (W ⁻¹' {w.1}))
  have hunion : (⋃ w : {w : List I // f w = j}, W ⁻¹' {w.1}) = {ω | f (W ω) = j} := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun w : {w : List I // f w = j} ↦ W ⁻¹' {w.1}) :=
    fun w₁ w₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2; exact h1.symm.trans h2))
  have hcongr : P {ω | f (W ω) = j} = P (A j) := measure_congr (by
    filter_upwards [hτ_ae] with ω hfin
    exact outOfWord_stoppedWord_iff hm hτ hA_meas hA_disj hA_univ hfin j)
  change (∑' w : List I, @ite ℝ≥0∞ (j = f w) (Classical.propDecidable _) ((P.map W).toPMF w) 0) =
    (m : ℝ≥0∞)⁻¹
  rw [hsub, ← measure_iUnion hdisj fun w ↦ hW_meas (measurableSet_singleton w.1), hunion,
    hcongr, hA_prob π hπ j]

/-- **Information-theoretic lower bound** (`\label{thm:lower-bound}`, L817–831):
for any `m ≥ 1`, any non-degenerate `π : PMF I`, and any fair `m`-way stopping time `τ ∈ 𝔄_m`,
`ENNReal.ofReal (Real.log m) / shannonEntropy π ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π)`. -/
theorem thm_lower_bound [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π)
    {τ : (ℕ → I) → WithTop ℕ} (hfair : IsFairStoppingTime I m τ) :
    ENNReal.ofReal (Real.log m) / shannonEntropy π ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  by_cases hH : shannonEntropy π = ⊤
  · simp [hH]
  by_cases hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π) = ⊤
  · simp [hτ_int]
  rw [isFairStoppingTime_def] at hfair
  obtain ⟨hτ, A, hA_meas, hA_disj, hA_univ, hA_prob⟩ := hfair
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let _ : MeasurableSpace (List I) := ⊤
  have hdisc : DiscreteMeasurableSpace (List I) := ⟨fun _ ↦ trivial⟩
  have hW_meas : Measurable (stoppedWord τ) := measurable_stoppedWord hτ
  have : IsProbabilityMeasure ((sourceMeasure π).map (stoppedWord τ)) :=
    ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ]; simp⟩
  have hgrp := shannonEntropy_map_grouping_id
    ((sourceMeasure π).map (stoppedWord τ)).toPMF (outOfWord (by omega) A τ)
  have hle_ent : InformationTheory.pmfShannonEntropy
        (((sourceMeasure π).map (stoppedWord τ)).toPMF.map (outOfWord (by omega) A τ)) ≤
      InformationTheory.pmfShannonEntropy ((sourceMeasure π).map (stoppedWord τ)).toPMF :=
    hgrp ▸ le_self_add
  rw [map_outOfWord_stoppedWord (by omega) hπ hτ hτ_int hA_meas hA_disj hA_univ hA_prob,
    ← InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card
      1 (fun j : Fin m ↦ PMF.uniformFintype_apply j), Fintype.card_fin,
    ← InformationTheory.shannonEntropy_toMeasure, Measure.toPMF_toMeasure,
    shannonEntropy_stoppedWord (hdisc := hdisc) hH hτ hτ_int] at hle_ent
  have hH_pos : 0 < (shannonEntropy π).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) hH
    rw [shannonEntropy_def, ← InformationTheory.pmfRenyiEntropy_one] at h0
    obtain ⟨a, ha⟩ := (InformationTheory.pmfRenyiEntropy_eq_zero_iff 1 π).mp h0
    have h1 := ((isNonDegenerate_def π).mp hπ a)
    simp [ha] at h1
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ENNReal.toReal_nonneg hH_pos.le)).mp hle_ent
  have hdiv : Real.log m / (shannonEntropy π).toReal ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π)).toReal := (div_le_iff₀ hH_pos).mpr hreal
  rw [← ENNReal.ofReal_toReal hH, ← ENNReal.ofReal_toReal hτ_int,
    ← ENNReal.ofReal_div_of_pos hH_pos]
  exact ENNReal.ofReal_le_ofReal hdiv

/-- Real-valued version of `thm_lower_bound` when `E[τ] < ∞`. -/
theorem thm_lower_bound_real [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 1 ≤ m) {π : PMF I} (hπ : IsNonDegenerate π)
    {τ : (ℕ → I) → WithTop ℕ} (hfair : IsFairStoppingTime I m τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π) ≠ ⊤) :
    Real.log m / (shannonEntropy π).toReal ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π)).toReal := by
  have hle := ENNReal.toReal_mono hτ_int (thm_lower_bound hm hπ hfair)
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast hm))] at hle

private lemma pmfMonomial_nsmul (π : PMF I) (n : ℕ) (x : I →₀ ℕ) :
    pmfMonomial π (n • x) = (pmfMonomial π x) ^ n := by
  induction n with | zero => simp | succ _ ih => rw [succ_nsmul, pmfMonomial_add, ih, pow_succ]

private lemma measurableSet_walkState_eq [MeasurableSpace I] [MeasurableSingletonClass I]
    {t : ℕ} {x : I →₀ ℕ} (hx : monWeight x = t) :
    MeasurableSet {ω : ℕ → I | walkState t ω = x} := by
  have := finite_wordCounts_eq x; let _ := Fintype.ofFinite {w : List I // wordCounts w = x}
  have hunion : {ω : ℕ → I | walkState t ω = x} =
      ⋃ w : {w : List I // wordCounts w = x}, wordCylinder w.1 := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    refine ⟨fun h ↦ ⟨prefixWord t ω, by rw [wordCounts_prefixWord, h],
      (mem_wordCylinder_iff_prefixWord_eq (length_prefixWord t ω) ω).mpr rfl⟩, ?_⟩
    rintro ⟨w, hw, hcyl⟩
    have hlen : w.length = t := by rw [← monWeight_wordCounts w, hw, hx]
    rw [mem_wordCylinder_iff_prefixWord_eq hlen] at hcyl
    rw [← wordCounts_prefixWord, hcyl, hw]
  rw [hunion]; exact MeasurableSet.iUnion fun w ↦ measurableSet_wordCylinder w.1

/-- **Strict lower bound** (`\label{prop:lower-bound-strict}`, L835–849):
for every `m ≥ 2`, every non-degenerate `π₀ : PMF I`, and every fair `m`-way stopping time `τ`,
`ENNReal.ofReal (Real.log m) / shannonEntropy π₀ <
  ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀)`. -/
theorem prop_lower_bound_strict [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 2 ≤ m) {π₀ : PMF I} (hπ₀ : IsNonDegenerate π₀)
    {τ : (ℕ → I) → WithTop ℕ} (hfair : IsFairStoppingTime I m τ) :
    ENNReal.ofReal (Real.log m) / shannonEntropy π₀ <
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀) := by
  refine lt_of_le_of_ne (thm_lower_bound (by omega) hπ₀ hfair) ?_
  intro heq
  have h1le : ∀ ω, (1 : WithTop ℕ) ≤ τ ω := one_le_of_isFairStoppingTime hm hfair hπ₀
  have hlint_ge1 : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(sourceMeasure π₀) := by simp
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀) := lintegral_mono fun ω ↦
          (ENat.toENNReal_one).symm.trans_le (ENat.toENNReal_mono (h1le ω))
  by_cases hH : shannonEntropy π₀ = ⊤
  · rw [hH, ENNReal.div_top] at heq; exact absurd heq (ne_of_lt (zero_lt_one.trans_le hlint_ge1))
  have hH_pos : 0 < shannonEntropy π₀ := by
    by_contra! hle0; have h0 : shannonEntropy π₀ = 0 := le_antisymm hle0 zero_le
    rw [shannonEntropy_def, ← InformationTheory.pmfRenyiEntropy_one] at h0
    obtain ⟨a, ha⟩ := (InformationTheory.pmfRenyiEntropy_eq_zero_iff 1 π₀).mp h0
    have h1 := (isNonDegenerate_def π₀).mp hπ₀ a; simp [ha] at h1
  by_cases hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀) = ⊤
  · rw [hτ_int, ENNReal.div_eq_top] at heq
    rcases heq with ⟨_, h0⟩ | ⟨htop, _⟩
    · exact hH_pos.ne' h0
    · exact ENNReal.ofReal_ne_top htop
  rw [isFairStoppingTime_def] at hfair
  obtain ⟨hτ, A, hA_meas, hA_disj, hA_univ, hA_prob⟩ := hfair
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let _ : MeasurableSpace (List I) := ⊤
  have hdisc : DiscreteMeasurableSpace (List I) := ⟨fun _ ↦ trivial⟩
  set P := sourceMeasure π₀; set W := stoppedWord τ; set μW := P.map W
  have hW_meas : Measurable W := measurable_stoppedWord hτ
  have : IsProbabilityMeasure μW := ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ]; simp⟩
  have hH_real_pos : 0 < (shannonEntropy π₀).toReal := ENNReal.toReal_pos hH_pos.ne' hH
  have hprod_eq : ENNReal.ofReal (Real.log m) =
      ENNReal.ofReal ((∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal * (shannonEntropy π₀).toReal) := by
    have hr := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_div,
      ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))] at hr
    rw [(div_eq_iff hH_real_pos.ne').mp hr]
  have hent_eq : InformationTheory.pmfShannonEntropy (μW.toPMF.map (outOfWord (by omega) A τ)) =
      InformationTheory.pmfShannonEntropy μW.toPMF := by
    rw [map_outOfWord_stoppedWord (by omega) hπ₀ hτ hτ_int hA_meas hA_disj hA_univ hA_prob,
      ← InformationTheory.pmfRenyiEntropy_one,
      InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card
        1 (fun j : Fin m ↦ PMF.uniformFintype_apply j), Fintype.card_fin,
      ← InformationTheory.shannonEntropy_toMeasure, Measure.toPMF_toMeasure,
      shannonEntropy_stoppedWord (hdisc := hdisc) hH hτ hτ_int, hprod_eq]
  have hent_fin : InformationTheory.pmfShannonEntropy μW.toPMF ≠ ⊤ := by
    rw [← InformationTheory.shannonEntropy_toMeasure, Measure.toPMF_toMeasure,
      shannonEntropy_stoppedWord (hdisc := hdisc) hH hτ hτ_int]; exact ENNReal.ofReal_ne_top
  have huniq := existsUnique_pos_fiber_of_pmfShannonEntropy_map_eq
    μW.toPMF (outOfWord (by omega) A τ) hent_fin hent_eq
  choose w hw_spec _ using fun j : Fin m ↦ huniq j (by
    rw [map_outOfWord_stoppedWord (by omega) hπ₀ hτ hτ_int hA_meas hA_disj hA_univ hA_prob,
      PMF.uniformFintype_apply, Fintype.card_fin]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m))
  have hw_inj : Function.Injective w := fun j₁ j₂ hij ↦
    (hw_spec j₁).1.symm.trans (congrArg (outOfWord (by omega) A τ) hij |>.trans (hw_spec j₂).1)
  have hτ_ae : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_int
  have hcyl_sub : ∀ j : Fin m,
      wordCylinder (w j) ⊆ A j ∧ 1 ≤ (w j).length ∧
      pmfMonomial π₀ (wordCounts (w j)) = (m : ℝ≥0∞)⁻¹ := fun j ↦ by
    have hpos_j : 0 < P (W ⁻¹' {w j}) := by
      have hm_eq := (hw_spec j).2.2
      rw [Measure.toPMF_apply, Measure.map_apply hW_meas (measurableSet_singleton _),
        map_outOfWord_stoppedWord (by omega) hπ₀ hτ hτ_int hA_meas hA_disj hA_univ hA_prob,
        PMF.uniformFintype_apply, Fintype.card_fin] at hm_eq
      rw [hm_eq]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top m)
    have hnonempty : {ω : ℕ → I | τ ω ≠ ⊤ ∧ W ω = w j}.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : P (W ⁻¹' {w j}) = 0 := by
        have hae : ∀ᵐ ω ∂P, ω ∉ W ⁻¹' {w j} := by
          filter_upwards [hτ_ae] with ω hfin hw
          exact Set.eq_empty_iff_forall_notMem.mp hempty ω ⟨hfin, hw⟩
        change P {a | W a = w j} = 0
        simpa using ae_iff.mp hae
      exact hpos_j.ne' h0
    obtain ⟨ω₀, hfin₀, hW₀⟩ := hnonempty
    obtain ⟨ht₀, hcyl₀⟩ := (ne_top_and_stoppedWord_eq_iff τ (w j) ω₀).mp ⟨hfin₀, hW₀⟩
    have hω₀A : ω₀ ∈ A j := (outOfWord_stoppedWord_iff (by omega) hτ hA_meas hA_disj hA_univ
      hfin₀ j).mp (hW₀.symm ▸ (hw_spec j).1)
    have hcyl := cylinder_subset_of_inter_stopped_nonempty hτ hA_meas (w j) j ⟨ω₀, hω₀A, ht₀, hcyl₀⟩
    have hlen1 : 1 ≤ (w j).length := by
      have := ht₀ ▸ h1le ω₀; exact WithTop.coe_le_coe.mp this
    have hP_eq : P (wordCylinder (w j)) = (m : ℝ≥0∞)⁻¹ := by
      have hset : P (W ⁻¹' {w j}) = P ({ω | τ ω = (w j).length} ∩ wordCylinder (w j)) := by
        refine measure_congr ?_
        filter_upwards [hτ_ae] with ω hω
        exact ⟨fun hw ↦ (ne_top_and_stoppedWord_eq_iff τ (w j) ω).mp ⟨hω, hw⟩,
          fun h ↦ ((ne_top_and_stoppedWord_eq_iff τ (w j) ω).mpr h).2⟩
      rw [Set.inter_comm, Set.inter_eq_left.mpr hcyl.2] at hset
      have hm_eq := (hw_spec j).2.2
      rw [Measure.toPMF_apply, Measure.map_apply hW_meas (measurableSet_singleton _),
        map_outOfWord_stoppedWord (by omega) hπ₀ hτ hτ_int hA_meas hA_disj hA_univ hA_prob,
        PMF.uniformFintype_apply, Fintype.card_fin] at hm_eq
      exact hset.symm.trans hm_eq
    exact ⟨hcyl.1, hlen1, sourceMeasure_wordCylinder π₀ (w j) ▸ hP_eq⟩
  have hmono_le : ∀ (j : Fin m) (π : PMF I), IsNonDegenerate π →
      pmfMonomial π (wordCounts (w j)) ≤ (m : ℝ≥0∞)⁻¹ := fun j π hπ ↦ by
    rw [← sourceMeasure_wordCylinder π (w j), ← hA_prob π hπ j]
    exact measure_mono (hcyl_sub j).1
  let x : Fin m → (I →₀ ℕ) := fun j ↦ wordCounts (w j)
  let t : Fin m → ℕ := fun j ↦ (w j).length
  have hnot_axis : ∀ j : Fin m, ∀ i : I, x j i < t j := fun j i ↦ by
    have hle : x j i ≤ t j := by
      dsimp [x, t]; rw [← monWeight_wordCounts (w j)]
      classical
      exact if hi : i ∈ (x j).support then by
        rw [monWeight_def, Finsupp.sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      else by rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have haxis : x j = t j • unitVec i := by
      ext k; classical
      by_cases hki : k = i
      · subst hki; simp [heq, unitVec_apply]
      · have hk0 : x j k = 0 := by
          have hwt : monWeight (x j) = t j := monWeight_wordCounts (w j)
          rw [monWeight_def, Finsupp.sum] at hwt
          by_contra hnz
          have hmem_i : i ∈ (x j).support := Finsupp.mem_support_iff.mpr (by
            rw [heq]; dsimp only [t]; have := (hcyl_sub j).2.1; omega)
          have hmem_k : k ∈ (x j).support := Finsupp.mem_support_iff.mpr hnz
          have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := x j)
            (Finset.insert_subset_iff.mpr ⟨hmem_i, Finset.singleton_subset_iff.mpr hmem_k⟩)
            (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_insert (Finset.mem_singleton.not.mpr (Ne.symm hki)),
            Finset.sum_singleton, heq, hwt] at hpair; omega
        simp [hk0, unitVec_apply, Ne.symm hki]
    obtain ⟨i₀, i₁, hne_i, _, _⟩ := hπ₀.exists_ne_pos
    classical
    let i' := if i = i₀ then i₁ else i₀
    have hii' : i ≠ i' := by
      dsimp only [i']; split_ifs with h <;> [exact h ▸ hne_i; exact h]
    set ε : ℝ := (4 * (t j : ℝ))⁻¹
    have ht_pos : (0 : ℝ) < t j := Nat.cast_pos.mpr (hcyl_sub j).2.1
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < 2⁻¹ := by
      dsimp [ε]; rw [inv_lt_inv₀ (by positivity) (by norm_num)]
      linarith [show (1 : ℝ) ≤ t j by exact_mod_cast (hcyl_sub j).2.1]
    let a : ℝ≥0 := ⟨1 - ε, by linarith⟩; let b : ℝ≥0 := ⟨ε, hε_pos.le⟩
    let π' : PMF I := (PMF.pure i).mix
      (NNReal.coe_injective (by change (1 - ε) + ε = 1; ring) : a + b = 1) (PMF.pure i')
    have hπ' : IsNonDegenerate π' := (isNonDegenerate_def π').mpr fun z ↦ by
      dsimp only [π']; rw [PMF.mix_apply, PMF.pure_apply, PMF.pure_apply]
      rcases eq_or_ne z i with rfl | hz0
      · simp only [↓reduceIte, hii', mul_one, mul_zero, add_zero, ENNReal.coe_lt_one_iff,
          ← NNReal.coe_lt_coe]; change (1 - ε : ℝ) < 1; linarith
      · rcases eq_or_ne z i' with rfl | hz1
        · simp only [hz0, ↓reduceIte, mul_zero, zero_add, mul_one, ENNReal.coe_lt_one_iff,
            ← NNReal.coe_lt_coe]; change ε < 1; linarith
        · simp [hz0, hz1]
    have hmon := hmono_le j π' hπ'
    have hπ'_i : π' i = ENNReal.ofReal (1 - ε) := by
      dsimp only [π']; rw [PMF.mix_apply, PMF.pure_apply, PMF.pure_apply]
      simp only [↓reduceIte, hii', mul_one, mul_zero, add_zero]
      exact (ENNReal.ofReal_eq_coe_nnreal (by linarith)).symm
    have hns : ∀ n : ℕ, pmfMonomial π' (n • unitVec i) = (π' i) ^ n := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        rw [succ_nsmul, pmfMonomial_add, ih, pmfMonomial_unitVec, pow_succ]
    change pmfMonomial π' (x j) ≤ _ at hmon
    rw [haxis, hns, hπ'_i, ← ENNReal.ofReal_pow (by linarith),
      show (m : ℝ≥0∞)⁻¹ = ENNReal.ofReal (m : ℝ)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast (by omega : 0 < m)),
          ENNReal.ofReal_natCast],
      ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (Nat.cast_nonneg m))] at hmon
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) (t j)
    have hte : (t j : ℝ) * ε = 4⁻¹ := by dsimp [ε]; field_simp
    have h34 : (3 / 4 : ℝ) ≤ (1 - ε) ^ (t j) := by
      rw [show 1 + -ε = 1 - ε by ring, show 1 + (t j : ℝ) * -ε = 1 - (t j : ℝ) * ε by ring,
        hte] at hbern; linarith
    have hm_le2 : (m : ℝ)⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by exact_mod_cast (by omega : 0 < m))
      (by norm_num)).mpr (by exact_mod_cast hm)
    linarith
  have hpi₀_eq : ∀ j : Fin m, ∀ i : I, (π₀ i).toReal = (x j i : ℝ) / (t j : ℝ) := by
    intro j
    have ht_pos : (0 : ℝ) < t j := Nat.cast_pos.mpr (hcyl_sub j).2.1
    have hsum_x : ∑ i ∈ (x j).support, (x j i : ℝ) / (t j : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, show ∑ i ∈ (x j).support, x j i = monWeight (x j) by
        rw [monWeight_def, Finsupp.sum], monWeight_wordCounts (w j)]
      exact div_self ht_pos.ne'
    have hsum_eq : ∑' i : I, ENNReal.ofReal ((x j i : ℝ) / (t j : ℝ)) = 1 := by
      rw [tsum_eq_sum (s := (x j).support) fun i hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi],
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, hsum_x, ENNReal.ofReal_one]
    let q : PMF I := ⟨fun i ↦ ENNReal.ofReal ((x j i : ℝ) / (t j : ℝ)),
      CompleteLattice.summable.hasSum_iff.mpr hsum_eq⟩
    have hq : IsNonDegenerate q := (isNonDegenerate_def q).mpr fun i ↦ by
      change ENNReal.ofReal ((x j i : ℝ) / (t j : ℝ)) < 1
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, div_lt_one ht_pos]
      exact_mod_cast hnot_axis j i
    have hmon_le : pmfMonomialReal q (x j) ≤ pmfMonomialReal π₀ (x j) := by
      have h1 := (hmono_le j q hq).trans_eq (hcyl_sub j).2.2.symm
      rwa [pmfMonomial_eq_ofReal, pmfMonomial_eq_ofReal,
        ENNReal.ofReal_le_ofReal_iff (pmfMonomialReal_nonneg π₀ _)] at h1
    have hpi₀_supp : ∀ i ∈ (x j).support, 0 < (π₀ i).toReal := fun i hi ↦ by
      have hpos : 0 < pmfMonomial π₀ (x j) := by
        rw [(hcyl_sub j).2.2]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top m)
      have hpi_nz : π₀ i ≠ 0 := fun h0 ↦ by
        have hmul0 : pmfMonomial π₀ (x j) = 0 := by
          classical
          rw [pmfMonomial_def, ← Finset.mul_prod_erase _ _ hi, h0,
            zero_pow (Finsupp.mem_support_iff.mp hi), zero_mul]
        exact hpos.ne' hmul0
      exact ENNReal.toReal_pos hpi_nz (π₀.apply_ne_top i)
    have hq_supp : ∀ i ∈ (x j).support, 0 < (q i).toReal := fun i hi ↦ by
      change 0 < (ENNReal.ofReal ((x j i : ℝ) / (t j : ℝ))).toReal
      rw [ENNReal.toReal_ofReal (by positivity)]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))) ht_pos
    have hq_pos_real : 0 < pmfMonomialReal q (x j) := by
      rw [pmfMonomialReal_def]; exact Finset.prod_pos fun i hi ↦ pow_pos (hq_supp i hi) _
    have hlog_le := Real.log_le_log hq_pos_real hmon_le
    rw [pmfMonomialReal_def, pmfMonomialReal_def, Real.log_prod fun i hi ↦
      (pow_pos (hq_supp i hi) _).ne', Real.log_prod fun i hi ↦
      (pow_pos (hpi₀_supp i hi) _).ne'] at hlog_le
    simp_rw [Real.log_pow] at hlog_le
    have hkl_le : ∑ i ∈ (x j).support, ((q i).toReal * Real.log ((q i).toReal / (π₀ i).toReal) -
        ((q i).toReal - (π₀ i).toReal)) ≤ 0 := by
      have hq_toReal : ∀ i : I, (q i).toReal = (x j i : ℝ) / (t j : ℝ) := fun i ↦ by
        change (ENNReal.ofReal ((x j i : ℝ) / (t j : ℝ))).toReal = _
        exact ENNReal.toReal_ofReal (by positivity)
      have hq_sum1 : ∑ i ∈ (x j).support, (q i).toReal = 1 := by
        simp_rw [hq_toReal]; exact hsum_x
      have hpi_sum_le : ∑ i ∈ (x j).support, (π₀ i).toReal ≤ 1 :=
        ((ENNReal.summable_toReal π₀.tsum_coe_ne_top).sum_le_tsum (x j).support fun _ _ ↦
          ENNReal.toReal_nonneg).trans_eq (tsum_toReal_eq_one π₀)
      have hdiv_le : ∑ i ∈ (x j).support, (q i).toReal * Real.log ((q i).toReal / (π₀ i).toReal) ≤
          0 := by
        have hscale := mul_le_mul_of_nonneg_left hlog_le (inv_pos.mpr ht_pos).le
        rw [Finset.mul_sum, Finset.mul_sum] at hscale
        have hrew : ∑ i ∈ (x j).support, (q i).toReal * Real.log ((q i).toReal / (π₀ i).toReal) =
            (∑ i ∈ (x j).support, (t j : ℝ)⁻¹ * ((x j i : ℝ) * Real.log (q i).toReal)) -
            (∑ i ∈ (x j).support, (t j : ℝ)⁻¹ * ((x j i : ℝ) * Real.log (π₀ i).toReal)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Real.log_div (hq_supp i hi).ne' (hpi₀_supp i hi).ne']
          change (ENNReal.ofReal ((x j i : ℝ) / (t j : ℝ))).toReal * _ = _
          rw [ENNReal.toReal_ofReal (by positivity)]; ring
        linarith
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq_sum1]; linarith
    have hterm_nn : ∀ i ∈ (x j).support,
        0 ≤ (q i).toReal * Real.log ((q i).toReal / (π₀ i).toReal) -
          ((q i).toReal - (π₀ i).toReal) := fun i hi ↦ by
      have hu := hq_supp i hi; have hv := hpi₀_supp i hi
      have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu)
      rw [show Real.log ((π₀ i).toReal / (q i).toReal) = -Real.log ((q i).toReal / (π₀ i).toReal) by
        rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hu.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at hmul; linarith
    have hterm0 : ∀ i ∈ (x j).support,
        (q i).toReal * Real.log ((q i).toReal / (π₀ i).toReal) -
          ((q i).toReal - (π₀ i).toReal) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp
        (le_antisymm hkl_le (Finset.sum_nonneg hterm_nn))
    have hpi_supp_eq : ∀ i ∈ (x j).support, (π₀ i).toReal = (x j i : ℝ) / (t j : ℝ) := fun i hi ↦ by
      have hu := hq_supp i hi; have hv := hpi₀_supp i hi
      have hz := hterm0 i hi
      have hlog_eq : Real.log ((π₀ i).toReal / (q i).toReal) =
          (π₀ i).toReal / (q i).toReal - 1 := by
        have hlog_r : Real.log ((q i).toReal / (π₀ i).toReal) =
            -Real.log ((π₀ i).toReal / (q i).toReal) := by
          rw [Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne']; ring
        have h1 : (q i).toReal * (-Real.log ((π₀ i).toReal / (q i).toReal) -
            (1 - (π₀ i).toReal / (q i).toReal)) = 0 := by
          rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hu.ne', ← hlog_r]
          linarith
        linarith [(mul_eq_zero.mp h1).resolve_left hu.ne']
      have hratio : (π₀ i).toReal / (q i).toReal = 1 := by
        by_contra hne
        have hlt := Real.add_one_lt_exp (Real.log_ne_zero_of_pos_of_ne_one (div_pos hv hu) hne)
        rw [Real.exp_log (div_pos hv hu)] at hlt; linarith
      have heq_q := (div_eq_one_iff_eq hu.ne').mp hratio
      change (π₀ i).toReal = (ENNReal.ofReal ((x j i : ℝ) / (t j : ℝ))).toReal at heq_q
      rwa [ENNReal.toReal_ofReal (by positivity)] at heq_q
    have hpi_sum1 : ∑ i ∈ (x j).support, (π₀ i).toReal = 1 := by
      rw [Finset.sum_congr rfl hpi_supp_eq]; exact hsum_x
    intro i
    by_cases hi : i ∈ (x j).support
    · exact hpi_supp_eq i hi
    · rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero, zero_div]
      have hle : (π₀ i).toReal + ∑ k ∈ (x j).support, (π₀ k).toReal ≤ 1 := by
        classical
        rw [← Finset.sum_insert (f := fun k ↦ (π₀ k).toReal) hi]
        exact ((ENNReal.summable_toReal π₀.tsum_coe_ne_top).sum_le_tsum _ fun _ _ ↦
          ENNReal.toReal_nonneg).trans_eq (tsum_toReal_eq_one π₀)
      linarith [ENNReal.toReal_nonneg (a := π₀ i)]
  have ht_const : ∀ j : Fin m, t j = t ⟨0, by omega⟩ := fun j ↦ by
    have ht_eq : ∀ k : Fin m, (t k : ℝ) * (shannonEntropy π₀).toReal = Real.log m := fun k ↦ by
      have hreal : pmfMonomialReal π₀ (x k) = (m : ℝ)⁻¹ := by
        have := congrArg ENNReal.toReal (hcyl_sub k).2.2
        rwa [pmfMonomial_eq_ofReal, ENNReal.toReal_ofReal (pmfMonomialReal_nonneg π₀ _),
          ENNReal.toReal_inv, ENNReal.toReal_natCast] at this
      have htk_pos : (0 : ℝ) < t k := Nat.cast_pos.mpr (hcyl_sub k).2.1
      have hlog := congrArg Real.log hreal
      rw [pmfMonomialReal_def, Real.log_prod fun i hi ↦ (pow_pos (by
        have hx0 : 0 < (x k i : ℝ) / (t k : ℝ) := div_pos (Nat.cast_pos.mpr
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))) htk_pos
        rwa [hpi₀_eq k i]) _).ne', Real.log_inv] at hlog
      simp_rw [Real.log_pow] at hlog
      have hterm_nn : ∀ i : I, 0 ≤ -(π₀ i).toReal * Real.log (π₀ i).toReal := fun i ↦ by
        nlinarith [ENNReal.toReal_nonneg (a := π₀ i), Real.log_nonpos ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top (π₀.coe_le_one i))]
      have hH_enn : shannonEntropy π₀ =
          ENNReal.ofReal (∑ i ∈ (x k).support, -(π₀ i).toReal * Real.log (π₀ i).toReal) := by
        rw [shannonEntropy_def, InformationTheory.pmfShannonEntropy_def,
          tsum_eq_sum (s := (x k).support) fun i hi ↦ by
            have := hpi₀_eq k i
            rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero, zero_div] at this
            simp [this],
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hterm_nn i]
      have hH_eq : (shannonEntropy π₀).toReal =
          ∑ i ∈ (x k).support, -(π₀ i).toReal * Real.log (π₀ i).toReal := by
        rw [hH_enn, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hterm_nn i)]
      rw [hH_eq, Finset.mul_sum]
      calc ∑ i ∈ (x k).support, (t k : ℝ) * (-(π₀ i).toReal * Real.log (π₀ i).toReal)
          = ∑ i ∈ (x k).support, -((x k i : ℝ) * Real.log (π₀ i).toReal) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hpi₀_eq k i]; field_simp [htk_pos.ne']
        _ = -(∑ i ∈ (x k).support, (x k i : ℝ) * Real.log (π₀ i).toReal) := by
              rw [Finset.sum_neg_distrib]
        _ = Real.log m := by rw [hlog]; ring
    have heq_r := (ht_eq j).trans (ht_eq ⟨0, by omega⟩).symm
    exact_mod_cast mul_right_cancel₀ hH_real_pos.ne' heq_r
  let j₀ : Fin m := ⟨0, by omega⟩
  let x₀ := x j₀; let t₀ := t j₀
  have hx_eq : ∀ j : Fin m, x j = x₀ := fun j ↦ by
    ext i
    have h1 := (hpi₀_eq j i).symm.trans (hpi₀_eq j₀ i)
    rw [ht_const j] at h1
    have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr (hcyl_sub j₀).2.1
    exact_mod_cast (div_left_inj₀ ht₀_pos.ne').mp h1
  have hm_le_mc : m ≤ multinomialCoeff x₀ := by
    have := finite_wordCounts_eq x₀
    let _ := Fintype.ofFinite {u : List I // wordCounts u = x₀}
    let φ : Fin m → {u : List I // wordCounts u = x₀} := fun j ↦ ⟨w j, hx_eq j⟩
    have hφ : Function.Injective φ := fun j₁ j₂ h ↦ hw_inj (congrArg Subtype.val h)
    calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ ≤ Fintype.card {u : List I // wordCounts u = x₀} := Fintype.card_le_of_injective φ hφ
      _ = multinomialCoeff x₀ := by
          rw [← Nat.card_eq_fintype_card, card_wordCounts_eq_multinomialCoeff x₀]
  obtain ⟨i₀, hi₀⟩ := π₀.support_nonempty
  let y₀ : I →₀ ℕ := t₀ • unitVec i₀
  have hwt_x₀ : monWeight x₀ = t₀ := monWeight_wordCounts (w j₀)
  have hwt_y₀ : monWeight y₀ = t₀ := by simp [y₀]
  have hyx_ne : y₀ ≠ x₀ := fun heq ↦ by
    classical
    have h1 : t₀ = x₀ i₀ := by
      simpa [y₀, unitVec_apply] using congrArg (fun f : I →₀ ℕ ↦ f i₀) heq
    have hlt : x₀ i₀ < t₀ := hnot_axis j₀ i₀
    omega
  set S₁ := {ω : ℕ → I | walkState t₀ ω = x₀}; set S₂ := {ω : ℕ → I | walkState t₀ ω = y₀}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦
    hyx_ne ((Set.mem_ofPred_eq.mp h2).symm.trans (Set.mem_ofPred_eq.mp h1))
  have hadd_le : P S₁ + P S₂ ≤ 1 := by
    rw [← measure_union hdisj (measurableSet_walkState_eq hwt_y₀)]
    exact prob_le_one
  have hS₂_pos : 0 < P S₂ := by
    change 0 < sourceMeasure π₀ {ω | walkState t₀ ω = y₀}
    rw [sourceMeasure_walkState_eq π₀ hwt_y₀, pmfMonomial_nsmul, pmfMonomial_unitVec]
    exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr (multinomialCoeff_pos y₀).ne')
      (pow_ne_zero t₀ ((π₀.apply_pos_iff i₀).mpr hi₀).ne')
  have hS₁_lt : P S₁ < 1 := lt_of_lt_of_le
    (ENNReal.lt_add_right (measure_ne_top P S₁) hS₂_pos.ne') hadd_le
  have hS₁_ge : 1 ≤ P S₁ := by
    change 1 ≤ sourceMeasure π₀ {ω | walkState t₀ ω = x₀}
    rw [sourceMeasure_walkState_eq π₀ hwt_x₀, show pmfMonomial π₀ x₀ = (m : ℝ≥0∞)⁻¹ from
      (hcyl_sub j₀).2.2, ← ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))
      (ENNReal.natCast_ne_top m)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_mc) zero_le
  exact hS₁_lt.not_ge hS₁_ge

/-- Real-valued version of `prop_lower_bound_strict` when `E[τ] < ∞`. -/
theorem prop_lower_bound_strict_real [Countable I] [MeasurableSpace I] [DiscreteMeasurableSpace I]
    {m : ℕ} (hm : 2 ≤ m) {π₀ : PMF I} (hπ₀ : IsNonDegenerate π₀)
    {τ : (ℕ → I) → WithTop ℕ} (hfair : IsFairStoppingTime I m τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀) ≠ ⊤) :
    Real.log m / (shannonEntropy π₀).toReal <
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀)).toReal := by
  by_cases hH : shannonEntropy π₀ = ⊤
  · have h1le := one_le_of_isFairStoppingTime hm hfair hπ₀
    have hlint_ge1 : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀) := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(sourceMeasure π₀) := by simp
        _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀) := lintegral_mono fun ω ↦
            (ENat.toENNReal_one).symm.trans_le (ENat.toENNReal_mono (h1le ω))
    have hr1 : 1 ≤ (∫⁻ ω, ENat.toENNReal (τ ω) ∂(sourceMeasure π₀)).toReal := by
      simpa using ENNReal.toReal_mono hτ_int hlint_ge1
    rw [hH, ENNReal.toReal_top, div_zero]; linarith
  · have hlt := ENNReal.toReal_strict_mono hτ_int (prop_lower_bound_strict hm hπ₀ hfair)
    rwa [ENNReal.toReal_div,
      ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))] at hlt

/-- Non-vacuity witness for `prop_lower_bound_strict`: `hittingTime (Hm (Fin 2) 2)` and
`PMF.uniformFintype (Fin 2)` satisfy the strict lower bound. -/
theorem lower_bound_strict_nonvacuous_fin2 :
    IsFairStoppingTime (Fin 2) 2 (hittingTime (Hm (Fin 2) 2)) ∧
      Real.log 2 / (shannonEntropy (PMF.uniformFintype (Fin 2))).toReal <
        expectedHittingTime 2 (PMF.uniformFintype (Fin 2)) := by
  have hπ := isNonDegenerate_uniformFintype (I := Fin 2) (by simp)
  have hfair := thm_BL_Hm (I := Fin 2) (by norm_num : 1 ≤ 2)
  rw [expectedHittingTime_def]
  exact ⟨hfair, prop_lower_bound_strict_real (I := Fin 2) le_rfl hπ hfair
    (hittingTime_Hm_lintegral_ne_top (I := Fin 2) (by norm_num : 1 ≤ 2) hπ)⟩

end LowerBoundAndStrictness

end Papers.arxiv_2608_20234
