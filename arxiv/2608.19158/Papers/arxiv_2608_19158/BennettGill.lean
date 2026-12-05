module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.OraclePTMReplay

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Concentration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bennett–Gill Random-Oracle Non-Containment for `PromiseBPP` and `PromiseQuasi`

This module formalizes the promise-problem Bennett–Gill argument (`oracle-implications.tex:163`,
`oracle-implications.tex:194`) of `arXiv:2608.19158`: if a promise problem `L` does not belong to
`PromiseBPP` (resp. `PromiseQuasi`), then with probability `1` over a random oracle `O`, `L` does
not belong to `PromiseBPP^O` (resp. `PromiseQuasi^O`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_19158.wordsOfLenLe`: finite set of all binary words of length `≤ m`.
* `Papers.arxiv_2608_19158.extendFinset`: zero-extension of a finite partial truth table to an
  `Oracle`.

## Main results

* `Papers.arxiv_2608_19158.measurable_oraclePTMCode_acceptProb`: measurability of
  `O ↦ code.acceptProb O x` with respect to `randomOracleMeasure`.
* `Papers.arxiv_2608_19158.not_mem_PromiseBPPOracle_ae`: `L ∉ PromiseBPP` implies
  `randomOracleMeasure {O | L ∈ PromiseBPPOracle O} = 0`.
* `Papers.arxiv_2608_19158.not_mem_PromiseQuasiOracle_ae`: `L ∉ PromiseQuasi` implies
  `randomOracleMeasure {O | L ∈ PromiseQuasiOracle O} = 0`.
-/

public section

open scoped BigOperators ENNReal MeasureTheory
open Finset Cslib Cslib.Complexity Cslib.Probability Cslib.BitString
open MeasureTheory Turing Turing.MultiTapeTM Turing.MultiTapeMachine

namespace Papers.arxiv_2608_19158

/-! ### Part 1: Finite Query Support and Measurability -/

/-- The finite set of all binary words of length at most `m`. -/
def wordsOfLenLe (m : ℕ) : Finset (List Bool) :=
  Finset.univ.image (queryWordOfFin m)

lemma mem_wordsOfLenLe_iff {m : ℕ} {w : List Bool} :
    w ∈ wordsOfLenLe m ↔ w.length ≤ m := by
  simp only [wordsOfLenLe, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact length_queryWordOfFin_le m i
  · intro hw
    have h1 := encodeQueryNat_pos w
    have h2 := encodeQueryNat_lt_of_length_le hw
    refine ⟨⟨encodeQueryNat w - 1, by omega⟩, ?_⟩
    have hdec := decodeQueryNat_succ_eq_some m ⟨encodeQueryNat w - 1, by omega⟩
    have hval : (⟨encodeQueryNat w - 1, by omega⟩ : Fin (2 ^ (m + 1) - 1)).val + 1 =
        encodeQueryNat w := by dsimp; omega
    rw [hval, decodeQueryNat_encodeQueryNat] at hdec
    exact (Option.some.inj hdec).symm

/-- Extend a finite assignment `u : U → Bool` to a total `Oracle` by returning `false` outside
`U`. -/
def extendFinset (U : Finset (List Bool)) (u : U → Bool) : Oracle :=
  fun w ↦ if h : w ∈ U then u ⟨w, h⟩ else false

lemma extendFinset_apply_mem {U : Finset (List Bool)} (u : U → Bool) {w : List Bool}
    (hw : w ∈ U) : extendFinset U u w = u ⟨w, hw⟩ := by
  simp [extendFinset, hw]

lemma coinOracleRunFrom_eq_of_eqOn {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    (machine : MultiTapePTM k Bool Control Operation) {O₁ O₂ : Oracle}
    {inputSize steps : ℕ} {cfg : FiniteConfig k Bool Control Operation}
    (hsb : FiniteConfig.SpaceBound inputSize steps 1 cfg) (coins : List Bool)
    (hEq : ∀ w, w.length ≤ steps + coins.length → O₁ w = O₂ w) :
    coinOracleRunFrom machine O₁ cfg coins = coinOracleRunFrom machine O₂ cfg coins := by
  induction coins generalizing steps cfg with
  | nil => rw [coinOracleRunFrom_nil, coinOracleRunFrom_nil]
  | cons coin rest ih =>
    have hstep : coinOracleStep machine O₁ cfg coin = coinOracleStep machine O₂ cfg coin := by
      rw [coinOracleStep_eq, coinOracleStep_eq]
      split_ifs with hq
      · have hlen := length_coinPendingRequest_le machine hsb coin
        rw [hEq _ (by simp only [List.length_cons]; omega)]
      · rfl
    have hsb' : FiniteConfig.SpaceBound inputSize (steps + 1) 1
        (coinOracleStep machine O₂ cfg coin) := by
      rw [coinOracleStep_eq]
      exact spaceBound_coinReplyStep machine hsb _
    rw [coinOracleRunFrom_cons, coinOracleRunFrom_cons, hstep]
    exact ih hsb' (fun w hw ↦ hEq w (by simp only [List.length_cons]; omega))

lemma oraclePTMCode_acceptProb_eq_of_eqOn (code : OraclePTMCode) (x : List Bool)
    {O₁ O₂ : Oracle} (hEq : ∀ w, w.length ≤ ptmSimClock code x.length → O₁ w = O₂ w) :
    code.acceptProb O₁ x = code.acceptProb O₂ x := by
  rw [oraclePTMCode_acceptProb_eq_avg_replay, oraclePTMCode_acceptProb_eq_avg_replay,
    ← ptmSimClock_eq code x.length]
  congr 1
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrun := coinOracleRunFrom_eq_of_eqOn code.machine
    (FiniteConfig.spaceBound_init (k := code.k) (Oracle := Unit) code.machine.initial x 1)
    (List.ofFn r) (fun w hw ↦ hEq w (by simpa using hw))
  rw [hrun]

lemma oraclePTMCode_acceptProb_nonneg (code : OraclePTMCode) (O : Oracle) (x : List Bool) :
    0 ≤ code.acceptProb O x := by
  rw [OraclePTMCode.acceptProb_eq]
  exact ENNReal.toReal_nonneg

lemma oraclePTMCode_acceptProb_le_one (code : OraclePTMCode) (O : Oracle) (x : List Bool) :
    code.acceptProb O x ≤ 1 := by
  rw [OraclePTMCode.acceptProb_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)

/-- For every clocked oracle PTM `code` and input `x`, `O ↦ code.acceptProb O x` is measurable
with respect to `randomOracleMeasure`. -/
theorem measurable_oraclePTMCode_acceptProb (code : OraclePTMCode) (x : List Bool) :
    Measurable (fun O : Oracle ↦ code.acceptProb O x) := by
  let U := wordsOfLenLe (ptmSimClock code x.length)
  have hfac : (fun O : Oracle ↦ code.acceptProb O x) =
      (fun u : U → Bool ↦ code.acceptProb (extendFinset U u) x) ∘ U.restrict := by
    funext O
    dsimp only [Function.comp_apply]
    refine oraclePTMCode_acceptProb_eq_of_eqOn code x fun w hw ↦ ?_
    have hwU : w ∈ U := mem_wordsOfLenLe_iff.mpr hw
    rw [extendFinset_apply_mem _ hwU]
    rfl
  rw [hfac]
  exact (measurable_of_finite _).comp (measurable_restrict U)

/-! ### Part 2: Finite-Cylinder Integrals and Density-to-Expectation Bounds -/

private def compatFinset (U S : Finset (List Bool)) (v : S → Bool) : Finset (U → Bool) :=
  Finset.univ.filter fun u ↦ ∀ w : S, ∀ hw : w.1 ∈ U, u ⟨w.1, hw⟩ = v w

private lemma cylinderAtom_eq_biUnion_compatFinset {U S : Finset (List Bool)} (hSU : S ⊆ U)
    (v : S → Bool) :
    cylinderAtom S v = ⋃ u ∈ compatFinset U S v, cylinderAtom U u := by
  ext O
  simp only [mem_cylinderAtom_iff, compatFinset, Set.mem_iUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hS
    refine ⟨U.restrict O, fun w hw ↦ ?_, rfl⟩
    exact congrFun hS w
  · rintro ⟨u, hu, hU⟩
    funext w
    have hwU : w.1 ∈ U := hSU w.2
    have h1 : O w.1 = u ⟨w.1, hwU⟩ := congrFun hU ⟨w.1, hwU⟩
    exact h1.trans (hu w hwU)

private lemma setIntegral_cylinderAtom_eq_avg {U S : Finset (List Bool)} (hSU : S ⊆ U)
    (v : S → Bool) {g : Oracle → ℝ}
    (hg_dep : ∀ O₁ O₂, (∀ w ∈ U, O₁ w = O₂ w) → g O₁ = g O₂) :
    (∫ O in cylinderAtom S v, g O ∂randomOracleMeasure) /
        (randomOracleMeasure (cylinderAtom S v)).toReal =
      (∑ u ∈ compatFinset U S v, g (extendFinset U u)) / ((compatFinset U S v).card : ℝ) := by
  classical
  have hdisj : Set.PairwiseDisjoint (compatFinset U S v : Set (U → Bool)) (cylinderAtom U) := by
    intro u₁ _ u₂ _ hne
    change Disjoint (cylinderAtom U u₁) (cylinderAtom U u₂)
    rw [Set.disjoint_left]
    intro O h1 h2
    rw [mem_cylinderAtom_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  have hcard_pos : 0 < (compatFinset U S v).card := by
    refine Finset.card_pos.mpr ⟨fun w ↦ if h : w.1 ∈ S then v ⟨w.1, h⟩ else false, ?_⟩
    simp only [compatFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro w _
    simp [w.2]
  have hμ_atom (u : U → Bool) :
      (randomOracleMeasure (cylinderAtom U u)).toReal = (2 : ℝ)⁻¹ ^ U.card := by
    rw [randomOracleMeasure_cylinderAtom, ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num
  have hμ_S :
      (randomOracleMeasure (cylinderAtom S v)).toReal =
        ((compatFinset U S v).card : ℝ) * (2 : ℝ)⁻¹ ^ U.card := by
    rw [cylinderAtom_eq_biUnion_compatFinset hSU v,
      measure_biUnion_finset hdisj (fun u _ ↦ measurableSet_cylinderAtom U u),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    simp [hμ_atom]
  have hint (u : U → Bool) : IntegrableOn g (cylinderAtom U u) randomOracleMeasure := by
    have hconst : Set.EqOn g (fun _ ↦ g (extendFinset U u)) (cylinderAtom U u) := by
      intro O hO
      rw [mem_cylinderAtom_iff] at hO
      refine hg_dep O (extendFinset U u) fun w hw ↦ ?_
      rw [extendFinset_apply_mem _ hw]
      exact congrFun hO ⟨w, hw⟩
    exact (integrableOn_const (hs := measure_ne_top _ _)).congr_fun hconst.symm
      (measurableSet_cylinderAtom U u)
  have hI_atom (u : U → Bool) :
      ∫ O in cylinderAtom U u, g O ∂randomOracleMeasure =
        (2 : ℝ)⁻¹ ^ U.card * g (extendFinset U u) := by
    have hconst : Set.EqOn g (fun _ ↦ g (extendFinset U u)) (cylinderAtom U u) := by
      intro O hO
      rw [mem_cylinderAtom_iff] at hO
      refine hg_dep O (extendFinset U u) fun w hw ↦ ?_
      rw [extendFinset_apply_mem _ hw]
      exact congrFun hO ⟨w, hw⟩
    rw [setIntegral_congr_fun (measurableSet_cylinderAtom U u) hconst,
      setIntegral_const, smul_eq_mul, Measure.real, hμ_atom u]
  rw [cylinderAtom_eq_biUnion_compatFinset hSU v,
    integral_biUnion_finset _ (fun u _ ↦ measurableSet_cylinderAtom U u) hdisj
      (fun u _ ↦ hint u),
    ← cylinderAtom_eq_biUnion_compatFinset hSU v, hμ_S]
  simp_rw [hI_atom, ← Finset.mul_sum]
  have hpow_ne : (2 : ℝ)⁻¹ ^ U.card ≠ 0 := by positivity
  field_simp [hpow_ne]

private lemma avg_gt_eleven_eighteenths_of_density {E : Set Oracle} (hE : MeasurableSet E)
    {S : Finset (List Bool)} {v : S → Bool}
    (hdens : (1 - (12 : ℝ≥0∞)⁻¹) * randomOracleMeasure (cylinderAtom S v) <
      randomOracleMeasure (E ∩ cylinderAtom S v))
    {g : Oracle → ℝ} (hg_meas : Measurable g)
    (hg0 : ∀ O, 0 ≤ g O) (hg1 : ∀ O, g O ≤ 1)
    (hE_ge : ∀ O ∈ E, (2 : ℝ) / 3 ≤ g O) :
    (11 : ℝ) / 18 <
      (∫ O in cylinderAtom S v, g O ∂randomOracleMeasure) /
        (randomOracleMeasure (cylinderAtom S v)).toReal := by
  have hC_meas := measurableSet_cylinderAtom S v
  have hC_pos : 0 < (randomOracleMeasure (cylinderAtom S v)).toReal :=
    ENNReal.toReal_pos (randomOracleMeasure_cylinderAtom_pos S v).ne' (measure_ne_top _ _)
  have hdens_r : (11 : ℝ) / 12 * (randomOracleMeasure (cylinderAtom S v)).toReal <
      (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal := by
    have hlt := ENNReal.toReal_strict_mono (measure_ne_top _ _) hdens
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv] at hlt
    norm_num at hlt ⊢
    exact hlt
  have hint_C : IntegrableOn g (cylinderAtom S v) randomOracleMeasure := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
      hg_meas.aestronglyMeasurable ?_
    filter_upwards with O
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 O)]
    exact hg1 O
  have hsub : E ∩ cylinderAtom S v ⊆ cylinderAtom S v := Set.inter_subset_right
  have hI_mono : ∫ O in E ∩ cylinderAtom S v, g O ∂randomOracleMeasure ≤
      ∫ O in cylinderAtom S v, g O ∂randomOracleMeasure :=
    setIntegral_mono_set hint_C (Filter.Eventually.of_forall hg0)
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub]; simp))
  have hI_low : (2 : ℝ) / 3 * (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal ≤
      ∫ O in E ∩ cylinderAtom S v, g O ∂randomOracleMeasure := by
    have hconst : (2 : ℝ) / 3 * (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal =
        ∫ _ in E ∩ cylinderAtom S v, ((2 : ℝ) / 3) ∂randomOracleMeasure := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      (hint_C.mono_set hsub) (hE.inter hC_meas) fun O hO ↦ hE_ge O hO.1
  rw [lt_div_iff₀ hC_pos]
  linarith

private lemma avg_lt_seven_eighteenths_of_density {E : Set Oracle} (hE : MeasurableSet E)
    {S : Finset (List Bool)} {v : S → Bool}
    (hdens : (1 - (12 : ℝ≥0∞)⁻¹) * randomOracleMeasure (cylinderAtom S v) <
      randomOracleMeasure (E ∩ cylinderAtom S v))
    {g : Oracle → ℝ} (hg_meas : Measurable g)
    (hg0 : ∀ O, 0 ≤ g O) (hg1 : ∀ O, g O ≤ 1)
    (hE_le : ∀ O ∈ E, g O ≤ (1 : ℝ) / 3) :
    (∫ O in cylinderAtom S v, g O ∂randomOracleMeasure) /
        (randomOracleMeasure (cylinderAtom S v)).toReal < (7 : ℝ) / 18 := by
  have hC_meas := measurableSet_cylinderAtom S v
  have hC_pos : 0 < (randomOracleMeasure (cylinderAtom S v)).toReal :=
    ENNReal.toReal_pos (randomOracleMeasure_cylinderAtom_pos S v).ne' (measure_ne_top _ _)
  have hdens_r : (11 : ℝ) / 12 * (randomOracleMeasure (cylinderAtom S v)).toReal <
      (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal := by
    have hlt := ENNReal.toReal_strict_mono (measure_ne_top _ _) hdens
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (by norm_num) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv] at hlt
    norm_num at hlt ⊢
    exact hlt
  have hdisj : Disjoint (E ∩ cylinderAtom S v) (cylinderAtom S v \ E) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hun : (E ∩ cylinderAtom S v) ∪ (cylinderAtom S v \ E) = cylinderAtom S v := by
    ext O; by_cases hO : O ∈ E <;> simp [hO]
  have hsplit_μ : (randomOracleMeasure (cylinderAtom S v)).toReal =
      (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal +
        (randomOracleMeasure (cylinderAtom S v \ E)).toReal := by
    have h := measure_union (μ := randomOracleMeasure) hdisj (hC_meas.diff hE)
    rw [hun] at h
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
  have hint_C : IntegrableOn g (cylinderAtom S v) randomOracleMeasure := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
      hg_meas.aestronglyMeasurable ?_
    filter_upwards with O
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 O)]
    exact hg1 O
  have hI_split : ∫ O in cylinderAtom S v, g O ∂randomOracleMeasure =
      (∫ O in E ∩ cylinderAtom S v, g O ∂randomOracleMeasure) +
        (∫ O in cylinderAtom S v \ E, g O ∂randomOracleMeasure) := by
    conv_lhs => rw [← hun]
    rw [setIntegral_union hdisj (hC_meas.diff hE)
      (hint_C.mono_set Set.inter_subset_right) (hint_C.mono_set Set.sdiff_subset)]
  have hI1 : ∫ O in E ∩ cylinderAtom S v, g O ∂randomOracleMeasure ≤
      (1 : ℝ) / 3 * (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal := by
    have hconst : (1 : ℝ) / 3 * (randomOracleMeasure (E ∩ cylinderAtom S v)).toReal =
        ∫ _ in E ∩ cylinderAtom S v, ((1 : ℝ) / 3) ∂randomOracleMeasure := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rw [hconst]
    refine setIntegral_mono_on (hint_C.mono_set Set.inter_subset_right)
      (integrableOn_const (hs := measure_ne_top _ _)) (hE.inter hC_meas) fun O hO ↦ hE_le O hO.1
  have hI2 : ∫ O in cylinderAtom S v \ E, g O ∂randomOracleMeasure ≤
      (randomOracleMeasure (cylinderAtom S v \ E)).toReal := by
    have hconst : (randomOracleMeasure (cylinderAtom S v \ E)).toReal =
        ∫ _ in cylinderAtom S v \ E, (1 : ℝ) ∂randomOracleMeasure := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    rw [hconst]
    refine setIntegral_mono_on (hint_C.mono_set Set.sdiff_subset)
      (integrableOn_const (hs := measure_ne_top _ _)) (hC_meas.diff hE) fun O _ ↦ hg1 O
  rw [div_lt_iff₀ hC_pos]
  linarith

/-! ### Part 3: Exact Lazy-vs-Eager Equivalence by Finite-Sum Induction -/

private def compatCache (U : Finset (List Bool)) (cache : List (List Bool × Bool)) :
    Finset (U → Bool) :=
  Finset.univ.filter fun u ↦ ∀ w : U, ∀ e, cache.find? (fun p ↦ p.1 == w.1) = some e → u w = e.2

private lemma compatCache_nonempty (U : Finset (List Bool)) (cache : List (List Bool × Bool)) :
    (compatCache U cache).Nonempty := by
  refine ⟨fun w ↦ ((cache.find? (fun p ↦ p.1 == w.1)).map Prod.snd).getD false, ?_⟩
  simp only [compatCache, Finset.mem_filter, Finset.mem_univ, true_and]
  intro w e he
  simp [he]

private lemma card_compatCache_pos (U : Finset (List Bool)) (cache : List (List Bool × Bool)) :
    0 < (compatCache U cache).card :=
  Finset.card_pos.mpr (compatCache_nonempty U cache)

private lemma mem_compatCache_cons_of_find_none {U : Finset (List Bool)}
    {cache : List (List Bool × Bool)} {w : List Bool} (hw : w ∈ U)
    (hnone : cache.find? (fun p ↦ p.1 == w) = none) (b : Bool) (u : U → Bool) :
    u ∈ compatCache U ((w, b) :: cache) ↔ u ∈ compatCache U cache ∧ u ⟨w, hw⟩ = b := by
  simp only [compatCache, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun w' e he ↦ ?_, ?_⟩
    · by_cases heq : w = w'.1
      · subst heq; rw [hnone] at he; exact nomatch he
      · have hbeq : (w == w'.1) = false := beq_false_of_ne heq
        exact h w' e (by simp [hbeq, he])
    · exact h ⟨w, hw⟩ (w, b) (by simp)
  · rintro ⟨h, hub⟩ w' e he
    by_cases heq : w = w'.1
    · have hw' : w' = ⟨w, hw⟩ := Subtype.ext heq.symm
      subst hw'
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq] at he
      subst he
      exact hub
    · have hbeq : (w == w'.1) = false := beq_false_of_ne heq
      simp only [List.find?_cons, hbeq] at he
      exact h w' e he

private lemma compatCache_split {U : Finset (List Bool)} {cache : List (List Bool × Bool)}
    {w : List Bool} (hw : w ∈ U) (hnone : cache.find? (fun p ↦ p.1 == w) = none) :
    compatCache U ((w, false) :: cache) ∪ compatCache U ((w, true) :: cache) =
      compatCache U cache ∧
    Disjoint (compatCache U ((w, false) :: cache)) (compatCache U ((w, true) :: cache)) ∧
    (compatCache U ((w, false) :: cache)).card = (compatCache U ((w, true) :: cache)).card ∧
    (compatCache U cache).card = 2 * (compatCache U ((w, false) :: cache)).card := by
  classical
  have hun : compatCache U ((w, false) :: cache) ∪ compatCache U ((w, true) :: cache) =
      compatCache U cache := by
    ext u
    simp only [Finset.mem_union, mem_compatCache_cons_of_find_none hw hnone]
    cases hu : u ⟨w, hw⟩ <;> simp
  have hdisj : Disjoint (compatCache U ((w, false) :: cache))
      (compatCache U ((w, true) :: cache)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [mem_compatCache_cons_of_find_none hw hnone] at h1 h2
    have := h1.2.symm.trans h2.2
    exact Bool.false_ne_true this
  have hcard_eq : (compatCache U ((w, false) :: cache)).card =
      (compatCache U ((w, true) :: cache)).card := by
    refine Finset.card_bij (fun u _ ↦ Function.update u ⟨w, hw⟩ true) ?_ ?_ ?_
    · intro u hu
      rw [mem_compatCache_cons_of_find_none hw hnone] at hu ⊢
      refine ⟨?_, by simp⟩
      simp only [compatCache, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro w' e he
      by_cases hne : w' = ⟨w, hw⟩
      · subst hne; rw [hnone] at he; exact nomatch he
      · rw [Function.update_of_ne hne]; exact hu.1 w' e he
    · intro u₁ hu₁ u₂ hu₂ hup
      rw [mem_compatCache_cons_of_find_none hw hnone] at hu₁ hu₂
      funext w'
      by_cases hne : w' = ⟨w, hw⟩
      · subst hne; exact hu₁.2.trans hu₂.2.symm
      · have := congrFun hup w'
        rwa [Function.update_of_ne hne, Function.update_of_ne hne] at this
    · intro u hu
      rw [mem_compatCache_cons_of_find_none hw hnone] at hu
      refine ⟨Function.update u ⟨w, hw⟩ false, ?_, ?_⟩
      · rw [mem_compatCache_cons_of_find_none hw hnone]
        refine ⟨?_, by simp⟩
        simp only [compatCache, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        intro w' e he
        by_cases hne : w' = ⟨w, hw⟩
        · subst hne; rw [hnone] at he; exact nomatch he
        · rw [Function.update_of_ne hne]; exact hu.1 w' e he
      · funext w'
        by_cases hne : w' = ⟨w, hw⟩
        · subst hne; simp [hu.2]
        · simp [Function.update_of_ne hne]
  have hsum : (compatCache U cache).card = 2 * (compatCache U ((w, false) :: cache)).card := by
    rw [← hun, Finset.card_union_of_disjoint hdisj, ← hcard_eq, two_mul]
  exact ⟨hun, hdisj, hcard_eq, hsum⟩

private lemma pairSlice_cons_ofFn (c : Bool) (rest : List Bool) (f0 : Bool)
    (frest : Fin rest.length → Bool) :
    pairSlice (c :: rest) (List.ofFn (Fin.cons f0 frest : Fin (rest.length + 1) → Bool))
        (rest.length + 1) =
      (c, f0) :: pairSlice rest (List.ofFn frest) rest.length := by
  rw [pairSlice_eq, pairSlice_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [List.getD_eq_getElem?_getD]
  · refine List.map_congr_left fun i hi ↦ ?_
    have hi_lt : i < rest.length := List.mem_range.mp hi
    simp only [Function.comp_apply, List.getD_cons_succ, Prod.mk.injEq, true_and]
    simp [List.getD_eq_getElem?_getD, hi_lt]

private lemma sum_coinLazyRunFrom_eq_avg_compatCache {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (U : Finset (List Bool)) {inputSize steps : ℕ}
    {cfg : FiniteConfig k Bool Control Operation}
    (hsb : FiniteConfig.SpaceBound inputSize steps 1 cfg) (coins : List Bool)
    (hU : ∀ w, w.length ≤ steps + coins.length → w ∈ U) (cache : List (List Bool × Bool)) :
    (∑ fresh : Fin coins.length → Bool,
      if (coinLazyRunFrom machine (cfg, cache)
          (pairSlice coins (List.ofFn fresh) coins.length)).1.tapes.output = encBool true
      then (1 : ℝ) else 0) / (2 : ℝ) ^ coins.length =
    (∑ u ∈ compatCache U cache,
      if (coinOracleRunFrom machine (extendFinset U u) cfg coins).tapes.output = encBool true
      then (1 : ℝ) else 0) / ((compatCache U cache).card : ℝ) := by
  induction coins generalizing steps cfg cache with
  | nil =>
    have hc_pos : (0 : ℝ) < ((compatCache U cache).card : ℝ) :=
      Nat.cast_pos.mpr (card_compatCache_pos U cache)
    simp only [List.length_nil, pow_zero, div_one, pairSlice_eq, List.range_zero, List.map_nil,
      coinLazyRunFrom_nil, coinOracleRunFrom_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [Nat.cast_one, one_mul, mul_div_cancel_left₀ _ hc_pos.ne']
  | cons c rest ih =>
    have hsplit_fresh :
        (∑ fresh : Fin (c :: rest).length → Bool,
          if (coinLazyRunFrom machine (cfg, cache)
              (pairSlice (c :: rest) (List.ofFn fresh) (c :: rest).length)).1.tapes.output =
                encBool true
          then (1 : ℝ) else 0) =
        ∑ f0 : Bool, ∑ frest : Fin rest.length → Bool,
          if (coinLazyRunFrom machine (coinLazyStep machine (cfg, cache) (c, f0))
              (pairSlice rest (List.ofFn frest) rest.length)).1.tapes.output = encBool true
          then (1 : ℝ) else 0 := by
      let e : Bool × (Fin rest.length → Bool) ≃ (Fin (rest.length + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          left_inv := fun ⟨f0, frest⟩ ↦ by ext <;> simp
          right_inv := fun f ↦ by
            funext i
            exact Fin.cases (by simp) (fun j ↦ by simp) i }
      rw [← Fintype.sum_prod_type']
      symm
      refine Fintype.sum_equiv e _ _ (fun ⟨f0, frest⟩ ↦ ?_)
      dsimp only [e, Equiv.coe_fn_mk, List.length_cons]
      simp only [pairSlice_cons_ofFn, coinLazyRunFrom_cons]
    rw [hsplit_fresh, List.length_cons, pow_succ, Fintype.sum_bool]
    have havg2 (a b : ℝ) : (a + b) / ((2 : ℝ) ^ rest.length * 2) =
        (a / (2 : ℝ) ^ rest.length + b / (2 : ℝ) ^ rest.length) / 2 := by ring
    rw [havg2]
    by_cases hq : (coinPendingQuery machine cfg c).isSome = true
    · set w := coinPendingRequest machine cfg c
      have hwU : w ∈ U :=
        hU w ((length_coinPendingRequest_le machine hsb c).trans (by
          simp only [List.length_cons]; omega))
      cases hfind : cache.find? (fun e ↦ e.1 == w) with
      | some e =>
        have hstep_lazy (f0 : Bool) :
            coinLazyStep machine (cfg, cache) (c, f0) =
              (coinReplyStep machine cfg (c, e.2), cache) := by
          rw [coinLazyStep_eq]; simp [hq, w, hfind]
        have hstep_ora (u : U → Bool) (hu : u ∈ compatCache U cache) :
            coinOracleStep machine (extendFinset U u) cfg c =
              coinReplyStep machine cfg (c, e.2) := by
          rw [coinOracleStep_eq]
          simp only [hq, ↓reduceIte]
          have hub : u ⟨w, hwU⟩ = e.2 := by
            simp only [compatCache, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu ⟨w, hwU⟩ e hfind
          rw [show coinPendingRequest machine cfg c = w from rfl,
            extendFinset_apply_mem u hwU, hub]
        rw [hstep_lazy true, hstep_lazy false,
          ih (spaceBound_coinReplyStep machine hsb (c, e.2))
            (fun w' hw' ↦ hU w' (by simp only [List.length_cons]; omega)) cache]
        have hsum_eq :
            (∑ u ∈ compatCache U cache,
              if (coinOracleRunFrom machine (extendFinset U u)
                  (coinReplyStep machine cfg (c, e.2)) rest).tapes.output = encBool true
              then (1 : ℝ) else 0) =
            ∑ u ∈ compatCache U cache,
              if (coinOracleRunFrom machine (extendFinset U u) cfg (c :: rest)).tapes.output =
                encBool true
              then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [coinOracleRunFrom_cons, hstep_ora u hu]
        rw [hsum_eq]; ring
      | none =>
        have hstep_lazy (f0 : Bool) :
            coinLazyStep machine (cfg, cache) (c, f0) =
              (coinReplyStep machine cfg (c, f0), (w, f0) :: cache) := by
          rw [coinLazyStep_eq]; simp [hq, w, hfind]
        rw [hstep_lazy true, hstep_lazy false,
          ih (spaceBound_coinReplyStep machine hsb (c, true))
            (fun w' hw' ↦ hU w' (by simp only [List.length_cons]; omega)) ((w, true) :: cache),
          ih (spaceBound_coinReplyStep machine hsb (c, false))
            (fun w' hw' ↦ hU w' (by simp only [List.length_cons]; omega)) ((w, false) :: cache)]
        obtain ⟨hun, hdisj, hceq, hctot⟩ := compatCache_split hwU hfind
        have hpart_b (b : Bool) :
            (∑ u ∈ compatCache U ((w, b) :: cache),
              if (coinOracleRunFrom machine (extendFinset U u)
                  (coinReplyStep machine cfg (c, b)) rest).tapes.output = encBool true
              then (1 : ℝ) else 0) =
            ∑ u ∈ compatCache U ((w, b) :: cache),
              if (coinOracleRunFrom machine (extendFinset U u) cfg (c :: rest)).tapes.output =
                encBool true
              then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          rw [mem_compatCache_cons_of_find_none hwU hfind] at hu
          have hst : coinOracleStep machine (extendFinset U u) cfg c =
              coinReplyStep machine cfg (c, b) := by
            rw [coinOracleStep_eq]
            simp only [hq, ↓reduceIte]
            rw [show coinPendingRequest machine cfg c = w from rfl,
              extendFinset_apply_mem u hwU, hu.2]
          rw [coinOracleRunFrom_cons, hst]
        rw [hpart_b true, hpart_b false, ← hceq]
        have hsum_union :
            (∑ u ∈ compatCache U ((w, true) :: cache),
              if (coinOracleRunFrom machine (extendFinset U u) cfg (c :: rest)).tapes.output =
                encBool true then (1 : ℝ) else 0) +
            (∑ u ∈ compatCache U ((w, false) :: cache),
              if (coinOracleRunFrom machine (extendFinset U u) cfg (c :: rest)).tapes.output =
                encBool true then (1 : ℝ) else 0) =
            ∑ u ∈ compatCache U cache,
              if (coinOracleRunFrom machine (extendFinset U u) cfg (c :: rest)).tapes.output =
                encBool true then (1 : ℝ) else 0 := by
          rw [add_comm, ← Finset.sum_union hdisj, hun]
        have hcf_ne : ((compatCache U ((w, false) :: cache)).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (card_compatCache_pos U _).ne'
        rw [hctot, Nat.cast_mul, Nat.cast_ofNat]
        calc ((∑ u ∈ compatCache U ((w, true) :: cache), _) / _ +
              (∑ u ∈ compatCache U ((w, false) :: cache), _) / _) / 2
            = ((∑ u ∈ compatCache U ((w, true) :: cache), _) +
                (∑ u ∈ compatCache U ((w, false) :: cache), _)) /
                (2 * ((compatCache U ((w, false) :: cache)).card : ℝ)) := by ring
          _ = _ := by rw [hsum_union]
    · have hstep_lazy (f0 : Bool) :
          coinLazyStep machine (cfg, cache) (c, f0) =
            (coinReplyStep machine cfg (c, false), cache) := by
        rw [coinLazyStep_eq]; simp [hq]
      have hstep_ora (u : U → Bool) :
          coinOracleStep machine (extendFinset U u) cfg c =
            coinReplyStep machine cfg (c, false) := by
        rw [coinOracleStep_eq]; simp [hq]
      rw [hstep_lazy true, hstep_lazy false,
        ih (spaceBound_coinReplyStep machine hsb (c, false))
          (fun w' hw' ↦ hU w' (by simp only [List.length_cons]; omega)) cache]
      have hsum_eq :
          (∑ u ∈ compatCache U cache,
            if (coinOracleRunFrom machine (extendFinset U u)
                (coinReplyStep machine cfg (c, false)) rest).tapes.output = encBool true
            then (1 : ℝ) else 0) =
          ∑ u ∈ compatCache U cache,
            if (coinOracleRunFrom machine (extendFinset U u) cfg (c :: rest)).tapes.output =
              encBool true
            then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [coinOracleRunFrom_cons, hstep_ora u]
      rw [hsum_eq]; ring

private noncomputable def initCacheOfAtom (S : Finset (List Bool)) (v : S → Bool) :
    List (List Bool × Bool) :=
  S.toList.map fun w ↦ if h : w ∈ S then (w, v ⟨w, h⟩) else (w, false)

private lemma compatCache_initCacheOfAtom {U S : Finset (List Bool)} (hSU : S ⊆ U)
    (v : S → Bool) :
    compatCache U (initCacheOfAtom S v) = compatFinset U S v := by
  classical
  ext u
  simp only [compatCache, compatFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h w hwU
    have hmem : (w.1, v w) ∈ initCacheOfAtom S v := by
      unfold initCacheOfAtom
      refine List.mem_map.mpr ⟨w.1, Finset.mem_toList.mpr w.2, by simp [w.2]⟩
    have hfind : ∃ e, (initCacheOfAtom S v).find? (fun p ↦ p.1 == w.1) = some e := by
      cases hf : (initCacheOfAtom S v).find? (fun p ↦ p.1 == w.1) with
      | some e => exact ⟨e, rfl⟩
      | none =>
        have := List.find?_eq_none.mp hf (w.1, v w) hmem
        simp at this
    obtain ⟨e, he⟩ := hfind
    have he_mem := List.mem_of_find?_eq_some he
    have he_sat := List.find?_some he
    have he_eq : e.1 = w.1 := beq_iff_eq.mp he_sat
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp he_mem
    have hw'S : w' ∈ S := Finset.mem_toList.mp hw'
    simp only [hw'S, ↓reduceDIte] at he_eq he
    have hw_sub : (⟨w', hw'S⟩ : S) = w := Subtype.ext he_eq
    have h1 := h ⟨w.1, hwU⟩ (w', v ⟨w', hw'S⟩) he
    simpa [hw_sub] using h1
  · intro h w e he
    have he_mem := List.mem_of_find?_eq_some he
    have he_sat := List.find?_some he
    have he_eq : e.1 = w.1 := beq_iff_eq.mp he_sat
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp he_mem
    have hw'S : w' ∈ S := Finset.mem_toList.mp hw'
    simp only [hw'S, ↓reduceDIte] at he_eq ⊢
    have hw_eq : w = ⟨w', hSU hw'S⟩ := Subtype.ext he_eq.symm
    rw [hw_eq]
    exact h ⟨w', hw'S⟩ (hSU hw'S)

/-! ### Part 4: Strict PPT Lazy Simulator and Majority Amplification -/

private noncomputable def simLazyOnce (code : OraclePTMCode) (initCache : List (List Bool × Bool))
    (x : List Bool) : ProbComp Bool :=
  (fun bits ↦ ptmLazyAccept code initCache (x, bits)) <$>
    BitString.sampleList (2 * ptmSimClock code x.length)

private lemma isPPTOn_simLazyOnce (code : OraclePTMCode) (initCache : List (List Bool × Bool)) :
    IsPPTOn encBits encBool (simLazyOnce code initCache) := by
  have hlen : ComputableInPolyTime (fun x : List Bool ↦ 2 * ptmSimClock code x.length)
      encBits encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      ((computableInPolyTime_ptmSimClock code).comp (by fun_prop))
  exact hlen.sampleList.map_with (computableInPolyTime_ptmLazyAccept code initCache)

private lemma prob_simLazyOnce_eq_cylinderAvg (code : OraclePTMCode)
    (S : Finset (List Bool)) (v : S → Bool) (x : List Bool) :
    Pr[simLazyOnce code (initCacheOfAtom S v) x] =
      (∫ O in cylinderAtom S v, code.acceptProb O x ∂randomOracleMeasure) /
        (randomOracleMeasure (cylinderAtom S v)).toReal := by
  classical
  let T := ptmSimClock code x.length
  let U := S ∪ wordsOfLenLe T
  have hSU : S ⊆ U := Finset.subset_union_left
  have hU_words : ∀ w, w.length ≤ 0 + T → w ∈ U := fun w hw ↦
    Finset.mem_union_right S (mem_wordsOfLenLe_iff.mpr (by simpa using hw))
  rw [setIntegral_cylinderAtom_eq_avg hSU v (fun O₁ O₂ hEq ↦
    oraclePTMCode_acceptProb_eq_of_eqOn code x fun w hw ↦
      hEq w (Finset.mem_union_right S (mem_wordsOfLenLe_iff.mpr hw))),
    ← compatCache_initCacheOfAtom hSU v]
  unfold simLazyOnce
  rw [probability_sampleList_verifier (ptmLazyAccept code (initCacheOfAtom S v)) x (2 * T)]
  unfold acceptCount
  let e : (Fin T → Bool) × (Fin T → Bool) ≃ (Fin (2 * T) → Bool) :=
    { toFun := fun p i ↦ if h : i.val < T then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - T, by omega⟩
      invFun := fun f ↦ (fun i ↦ f ⟨i.val, by omega⟩, fun i ↦ f ⟨T + i.val, by omega⟩)
      left_inv := fun ⟨r, f⟩ ↦ by
        ext i <;> simp [i.isLt]
      right_inv := fun f ↦ by
        funext i
        by_cases h : i.val < T
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega }
  have hbits_take (r f : Fin T → Bool) :
      (List.ofFn (e (r, f))).take T = List.ofFn r := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    have hiT : i < T := by simpa using hi2
    simp only [List.getElem_take, List.getElem_ofFn, e, Equiv.coe_fn_mk, hiT, ↓reduceDIte]
  have hbits_drop (r f : Fin T → Bool) :
      ((List.ofFn (e (r, f))).drop T).take T = List.ofFn f := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    have hiT : i < T := by simpa using hi2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, e, Equiv.coe_fn_mk]
    have hnot : ¬ (T + i < T) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  have hcard_sum :
      ((Finset.univ.filter fun bits : Fin (2 * T) → Bool ↦
        ptmLazyAccept code (initCacheOfAtom S v) (x, List.ofFn bits) = true).card : ℝ) =
      ∑ r : Fin T → Bool, ∑ f : Fin T → Bool,
        if (coinLazyRunFrom code.machine
            (FiniteConfig.init code.machine.initial x, initCacheOfAtom S v)
            (pairSlice (List.ofFn r) (List.ofFn f) T)).1.tapes.output = encBool true
        then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e _ _ (fun ⟨r, f⟩ ↦ ?_)
    simp only [ptmLazyAccept_eq, show ptmSimClock code x.length = T from rfl, hbits_take,
      hbits_drop, decide_eq_true_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcard_sum, two_mul, pow_add, ← div_div, Finset.sum_div]
  have hinner (r : Fin T → Bool) :
      (∑ f : Fin T → Bool,
        if (coinLazyRunFrom code.machine
            (FiniteConfig.init code.machine.initial x, initCacheOfAtom S v)
            (pairSlice (List.ofFn r) (List.ofFn f) T)).1.tapes.output = encBool true
        then (1 : ℝ) else 0) / (2 : ℝ) ^ T =
      (∑ u ∈ compatCache U (initCacheOfAtom S v),
        if (coinOracleRunFrom code.machine (extendFinset U u)
            (FiniteConfig.init code.machine.initial x) (List.ofFn r)).tapes.output = encBool true
        then (1 : ℝ) else 0) / ((compatCache U (initCacheOfAtom S v)).card : ℝ) := by
    have hlen_r : (List.ofFn r).length = T := by simp
    have h := sum_coinLazyRunFrom_eq_avg_compatCache code.machine U
      (FiniteConfig.spaceBound_init (k := code.k) (Oracle := Unit) code.machine.initial x 1)
      (List.ofFn r) (fun w hw ↦ hU_words w (by rwa [hlen_r] at hw)) (initCacheOfAtom S v)
    rw [← h, hlen_r]
  simp_rw [hinner, ← Finset.sum_div, div_div, mul_comm ((compatCache U _).card : ℝ), ← div_div,
    Finset.sum_comm (s := Finset.univ) (t := compatCache U _)]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [oraclePTMCode_acceptProb_eq_avg_replay, ← ptmSimClock_eq code x.length,
    Finset.card_filter, Nat.cast_sum]
  simp only [T, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, div_eq_mul_inv]

private noncomputable def simLazyAmp (code : OraclePTMCode) (initCache : List (List Bool × Bool))
    (x : List Bool) : ProbComp Bool :=
  Bool.not <$> OracleComp.testProbabilityLT (3 * 18 ^ 2) 1 2 (simLazyOnce code initCache x)

private lemma isPPTOn_simLazyAmp (code : OraclePTMCode) (initCache : List (List Bool × Bool)) :
    IsPPTOn encBits encBool (simLazyAmp code initCache) := by
  have htest := (isPPTOn_simLazyOnce code initCache).testProbabilityLT
    (ComputableInPolyTime.const (3 * 18 ^ 2)) (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const 2)
  exact htest.map ComputableInPolyTime.bool_not

private lemma prob_simLazyAmp_ge_two_thirds {code : OraclePTMCode}
    {initCache : List (List Bool × Bool)} {x : List Bool}
    (hgt : (11 : ℝ) / 18 < Pr[simLazyOnce code initCache x]) :
    (2 : ℝ) / 3 ≤ Pr[simLazyAmp code initCache x] := by
  have herr := Cslib.ProbComp.testProbabilityLT_error_pow 2 18 1 2 (by norm_num) (by norm_num)
    (simLazyOnce code initCache x)
  have hle : Pr[OracleComp.testProbabilityLT (3 * 18 ^ 2) 1 2 (simLazyOnce code initCache x)] ≤
      (1 / 2 : ℝ) ^ 2 := by
    refine le_trans ?_ herr
    have hsing :
        Pr[OracleComp.testProbabilityLT (3 * 18 ^ 2) 1 2 (simLazyOnce code initCache x)] =
          ((ProbComp.eval (OracleComp.testProbabilityLT (3 * 18 ^ 2) 1 2
            (simLazyOnce code initCache x))).toOuterMeasure {true}).toReal := by
      rw [PMF.toOuterMeasure_apply_singleton]
    rw [hsing]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun below hb ↦ ?_
    simp only [Set.mem_singleton_iff] at hb
    subst hb
    simp only [Set.mem_ofPred_eq, ite_true, not_le]
    have hpr : (ProbComp.eval (simLazyOnce code initCache x) true).toReal =
        Pr[simLazyOnce code initCache x] := rfl
    rw [hpr]
    norm_num at hgt ⊢
    linarith
  have hnot : Pr[simLazyAmp code initCache x] =
      1 - Pr[OracleComp.testProbabilityLT (3 * 18 ^ 2) 1 2 (simLazyOnce code initCache x)] :=
    ProbComp.probability_not _
  rw [hnot]
  norm_num at hle ⊢
  linarith

private lemma prob_simLazyAmp_le_one_third {code : OraclePTMCode}
    {initCache : List (List Bool × Bool)} {x : List Bool}
    (hlt : Pr[simLazyOnce code initCache x] < (7 : ℝ) / 18) :
    Pr[simLazyAmp code initCache x] ≤ (1 : ℝ) / 3 := by
  have herr := Cslib.ProbComp.testProbabilityLT_error_pow 2 18 1 2 (by norm_num) (by norm_num)
    (simLazyOnce code initCache x)
  have hle : Pr[simLazyAmp code initCache x] ≤ (1 / 2 : ℝ) ^ 2 := by
    refine le_trans ?_ herr
    have hmap : Pr[simLazyAmp code initCache x] =
        ((ProbComp.eval (OracleComp.testProbabilityLT (3 * 18 ^ 2) 1 2
          (simLazyOnce code initCache x))).toOuterMeasure {false}).toReal := by
      unfold simLazyAmp
      rw [← PMF.toOuterMeasure_apply_singleton, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
      congr 2
      ext b; cases b <;> simp
    rw [hmap]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun below hb ↦ ?_
    simp only [Set.mem_singleton_iff] at hb
    subst hb
    simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ite_false, not_le]
    have hpr : (ProbComp.eval (simLazyOnce code initCache x) true).toReal =
        Pr[simLazyOnce code initCache x] := rfl
    rw [hpr]
    norm_num at hlt ⊢
    linarith
  norm_num at hle ⊢
  linarith

/-! ### Part 5: Headline Bennett–Gill Theorems (`PromiseBPP^O` and `PromiseQuasi^O`) -/

private lemma measure_oraclePTMCode_solves_zero {L : PromiseProblem (List Bool)}
    (hL : L ∉ PromiseBPP) (code : OraclePTMCode) :
    randomOracleMeasure
      {O : Oracle | (∀ x ∈ L.yes, 2 / 3 ≤ code.acceptProb O x) ∧
        (∀ x ∈ L.no, code.acceptProb O x ≤ 1 / 3)} = 0 := by
  let E : Set Oracle :=
    {O : Oracle | (∀ x ∈ L.yes, 2 / 3 ≤ code.acceptProb O x) ∧
      (∀ x ∈ L.no, code.acceptProb O x ≤ 1 / 3)}
  have hE_meas : MeasurableSet E := by
    have heq : E =
        (⋂ x : List Bool, ⋂ _ : x ∈ L.yes, {O | (2 : ℝ) / 3 ≤ code.acceptProb O x}) ∩
        (⋂ x : List Bool, ⋂ _ : x ∈ L.no, {O | code.acceptProb O x ≤ (1 : ℝ) / 3}) := by
      ext O; simp [E]
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_le measurable_const (measurable_oraclePTMCode_acceptProb code x)
    · refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_le (measurable_oraclePTMCode_acceptProb code x) measurable_const
  by_contra hne
  have hpos : 0 < randomOracleMeasure E := pos_iff_ne_zero.mpr hne
  obtain ⟨S, v, hdens⟩ := exists_cylinder_atom_density hE_meas hpos
    (ε := (12 : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (by simp)) (by norm_num)
  apply hL
  rw [mem_PromiseBPP_iff_exists_isPPTOn]
  refine ⟨simLazyAmp code (initCacheOfAtom S v), isPPTOn_simLazyAmp code _, ?_, ?_⟩
  · intro x hx
    refine prob_simLazyAmp_ge_two_thirds ?_
    rw [prob_simLazyOnce_eq_cylinderAvg]
    exact avg_gt_eleven_eighteenths_of_density hE_meas hdens
      (measurable_oraclePTMCode_acceptProb code x)
      (fun O ↦ oraclePTMCode_acceptProb_nonneg code O x)
      (fun O ↦ oraclePTMCode_acceptProb_le_one code O x)
      (fun O hO ↦ hO.1 x hx)
  · intro x hx
    rw [ProbComp.probability_not]
    have hle : Pr[simLazyAmp code (initCacheOfAtom S v) x] ≤ 1 / 3 := by
      refine prob_simLazyAmp_le_one_third ?_
      rw [prob_simLazyOnce_eq_cylinderAvg]
      exact avg_lt_seven_eighteenths_of_density hE_meas hdens
        (measurable_oraclePTMCode_acceptProb code x)
        (fun O ↦ oraclePTMCode_acceptProb_nonneg code O x)
        (fun O ↦ oraclePTMCode_acceptProb_le_one code O x)
        (fun O hO ↦ hO.2 x hx)
    linarith

/-- **Bennett–Gill theorem for `PromiseBPP` (`oracle-implications.tex:163`)**: if a promise problem
`L` does not belong to `PromiseBPP`, then the set of oracles `O` for which `L ∈ PromiseBPP^O` has
`randomOracleMeasure` zero. -/
theorem not_mem_PromiseBPPOracle_ae {L : PromiseProblem (List Bool)} (hL : L ∉ PromiseBPP) :
    randomOracleMeasure {O : Oracle | L ∈ PromiseBPPOracle O} = 0 := by
  have hsub : {O : Oracle | L ∈ PromiseBPPOracle O} ⊆
      ⋃ code : OraclePTMCode,
        {O : Oracle | (∀ x ∈ L.yes, 2 / 3 ≤ code.acceptProb O x) ∧
          (∀ x ∈ L.no, code.acceptProb O x ≤ 1 / 3)} := by
    intro O hO
    obtain ⟨M, hM, hyes, hno⟩ := mem_PromiseBPPOracle_iff.mp hO
    obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM
    refine Set.mem_iUnion.mpr ⟨code, ?_, ?_⟩
    · intro x hx; rw [← hcode O x]; exact hyes x hx
    · intro x hx; rw [← hcode O x]; exact hno x hx
  exact measure_mono_null hsub (measure_iUnion_null (measure_oraclePTMCode_solves_zero hL))

private lemma measure_oraclePTMCode_solves_quasi_zero {L : PromiseProblem (List Bool)}
    (hL : L ∉ PromiseQuasi) (p : ℕ × OraclePTMCode) :
    randomOracleMeasure
      {O : Oracle | (∀ x ∈ L.yes, 2 / 3 ≤ p.2.acceptProb O (padQuasi p.1 x)) ∧
        (∀ x ∈ L.no, p.2.acceptProb O (padQuasi p.1 x) ≤ 1 / 3)} = 0 := by
  let E : Set Oracle :=
    {O : Oracle | (∀ x ∈ L.yes, 2 / 3 ≤ p.2.acceptProb O (padQuasi p.1 x)) ∧
      (∀ x ∈ L.no, p.2.acceptProb O (padQuasi p.1 x) ≤ 1 / 3)}
  have hE_meas : MeasurableSet E := by
    have heq : E =
        (⋂ x : List Bool, ⋂ _ : x ∈ L.yes,
          {O | (2 : ℝ) / 3 ≤ p.2.acceptProb O (padQuasi p.1 x)}) ∩
        (⋂ x : List Bool, ⋂ _ : x ∈ L.no,
          {O | p.2.acceptProb O (padQuasi p.1 x) ≤ (1 : ℝ) / 3}) := by
      ext O; simp [E]
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_le measurable_const
        (measurable_oraclePTMCode_acceptProb p.2 (padQuasi p.1 x))
    · refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact measurableSet_le
        (measurable_oraclePTMCode_acceptProb p.2 (padQuasi p.1 x)) measurable_const
  by_contra hne
  have hpos : 0 < randomOracleMeasure E := pos_iff_ne_zero.mpr hne
  obtain ⟨S, v, hdens⟩ := exists_cylinder_atom_density hE_meas hpos
    (ε := (12 : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.mpr (by simp)) (by norm_num)
  apply hL
  rw [mem_PromiseQuasi_iff]
  refine ⟨p.1, simLazyAmp p.2 (initCacheOfAtom S v), isPPTOn_simLazyAmp p.2 _, ?_, ?_⟩
  · intro x hx
    refine prob_simLazyAmp_ge_two_thirds ?_
    rw [prob_simLazyOnce_eq_cylinderAvg]
    exact avg_gt_eleven_eighteenths_of_density hE_meas hdens
      (measurable_oraclePTMCode_acceptProb p.2 (padQuasi p.1 x))
      (fun O ↦ oraclePTMCode_acceptProb_nonneg p.2 O (padQuasi p.1 x))
      (fun O ↦ oraclePTMCode_acceptProb_le_one p.2 O (padQuasi p.1 x))
      (fun O hO ↦ hO.1 x hx)
  · intro x hx
    refine prob_simLazyAmp_le_one_third ?_
    rw [prob_simLazyOnce_eq_cylinderAvg]
    exact avg_lt_seven_eighteenths_of_density hE_meas hdens
      (measurable_oraclePTMCode_acceptProb p.2 (padQuasi p.1 x))
      (fun O ↦ oraclePTMCode_acceptProb_nonneg p.2 O (padQuasi p.1 x))
      (fun O ↦ oraclePTMCode_acceptProb_le_one p.2 O (padQuasi p.1 x))
      (fun O hO ↦ hO.2 x hx)

/-- **Bennett–Gill theorem for `PromiseQuasi` (`oracle-implications.tex:194`)**: if a promise
problem `L` does not belong to `PromiseQuasi`, then the set of oracles `O` for which
`L ∈ PromiseQuasi^O` has `randomOracleMeasure` zero. -/
theorem not_mem_PromiseQuasiOracle_ae {L : PromiseProblem (List Bool)} (hL : L ∉ PromiseQuasi) :
    randomOracleMeasure {O : Oracle | L ∈ PromiseQuasiOracle O} = 0 := by
  have hsub : {O : Oracle | L ∈ PromiseQuasiOracle O} ⊆
      ⋃ p : ℕ × OraclePTMCode,
        {O : Oracle | (∀ x ∈ L.yes, 2 / 3 ≤ p.2.acceptProb O (padQuasi p.1 x)) ∧
          (∀ x ∈ L.no, p.2.acceptProb O (padQuasi p.1 x) ≤ 1 / 3)} := by
    intro O hO
    obtain ⟨c, M, hM, hyes, hno⟩ := mem_PromiseQuasiOracle_iff.mp hO
    obtain ⟨code, hcode⟩ := exists_oraclePTMCode_of_isOraclePPTOn hM
    refine Set.mem_iUnion.mpr ⟨(c, code), ?_, ?_⟩
    · intro x hx; rw [← hcode O (padQuasi c x)]; exact hyes x hx
    · intro x hx; rw [← hcode O (padQuasi c x)]; exact hno x hx
  exact measure_mono_null hsub (measure_iUnion_null (measure_oraclePTMCode_solves_quasi_zero hL))

end Papers.arxiv_2608_19158
