module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.LoopPointProcess
public import Papers.arxiv_2604_20514.CutIntervals
public import Papers.arxiv_2604_20514.LocalSurgery
public import Papers.arxiv_2604_20514.LoopRescaling

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Measurable Loop Observables, Partition Function, and Weighted Loop Measure

Constructs globally measurable extensions of `loopCount`, `isMacroLoop`, `JPlus`, and `JMinus`
on `Measure (MarkPoint G)` via dyadic bin approximations (`dyadicApproxConfig`), proves exact
agreement on `TimedConfig.toMeasure`, establishes Poisson exponential-moment integrability, and
defines the partition function `Z_G(θ, t, u)`, the `θ`-weighted random loop probability measure
`P^G_{θ,t,u}`, and expectation `E^G_{θ,t,u}`.

## Main declarations

- `Papers.arxiv_2604_20514.dyadicApproxConfig`, `Papers.arxiv_2604_20514.measLoopCount`,
  `Papers.arxiv_2604_20514.measMacroInd`, `Papers.arxiv_2604_20514.measJPlus`,
  `Papers.arxiv_2604_20514.measJMinus`: measurable loop observables on `Measure (MarkPoint G)`.
- `Papers.arxiv_2604_20514.partitionFun`: partition function `Z_G(θ, t, u)`.
- `Papers.arxiv_2604_20514.weightedLoopMeasure`, `Papers.arxiv_2604_20514.weightedLoopProb`,
  `Papers.arxiv_2604_20514.weightedLoopExp`, `Papers.arxiv_2604_20514.macroLoopEvent`:
  weighted random loop probability measure and macroscopic-loop event `A_η`.

## Source correspondence

- `main.tex`: Section 2.1 (`166–188`), Section 3.1 (`879–883`),
  Section 5.1 (`1816–1825`), Section 5.4 (`2092–2097`).
-/

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_20514

public section

/-! ### 1. Dyadic left-endpoint approximation and measurability on `Measure (MarkPoint G)` -/

/-- Left endpoint of dyadic bin `j : Fin (2 ^ m)` on `UnitAddCircle`. -/
noncomputable def dyadicLeft (m : ℕ) (j : Fin (2 ^ m)) : UnitAddCircle :=
  (((j.1 : ℝ) / (2 ^ m : ℝ)) : UnitAddCircle)

lemma dyadicLeft_def (m : ℕ) (j : Fin (2 ^ m)) :
    dyadicLeft m j = (((j.1 : ℝ) / (2 ^ m : ℝ)) : UnitAddCircle) := (rfl)

lemma dyadicLeft_zero (m : ℕ) : dyadicLeft m 0 = 0 := by
  simp [dyadicLeft_def]

lemma unitCoord_dyadicLeft (m : ℕ) (j : Fin (2 ^ m)) :
    unitCoord (dyadicLeft m j) = (j.1 : ℝ) / (2 ^ m : ℝ) := by
  rw [dyadicLeft_def, unitCoord_def]
  have h2 : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hj : (j.1 : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast j.isLt
  have hmem : (j.1 : ℝ) / (2 ^ m : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨div_nonneg (Nat.cast_nonneg _) h2.le, by rw [zero_add, div_lt_one h2]; exact hj⟩
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hmem)

lemma strictMono_unitCoord_dyadicLeft (m : ℕ) :
    StrictMono (fun j : Fin (2 ^ m) ↦ unitCoord (dyadicLeft m j)) := by
  intro j₁ j₂ hlt
  dsimp only
  rw [unitCoord_dyadicLeft, unitCoord_dyadicLeft]
  have hlt' : (j₁.1 : ℝ) < (j₂.1 : ℝ) := by exact_mod_cast Fin.lt_def.1 hlt
  exact div_lt_div_of_pos_right hlt' (by positivity)

lemma dyadicLeft_injective (m : ℕ) : Function.Injective (dyadicLeft m) := by
  intro j₁ j₂ h
  have h1 := congrArg unitCoord h
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact absurd h1 (ne_of_lt (strictMono_unitCoord_dyadicLeft m hlt))
  · exact heq
  · exact absurd h1 (ne_of_gt (strictMono_unitCoord_dyadicLeft m hgt))

/-- Snapping a circle point `s` to the left endpoint of its `m`-th dyadic bin. -/
noncomputable def dyadicMap (m : ℕ) (s : UnitAddCircle) : UnitAddCircle :=
  dyadicLeft m ⟨Nat.floor (unitCoord s * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m s).1⟩

lemma dyadicMap_zero (m : ℕ) : dyadicMap m 0 = 0 := by
  dsimp only [dyadicMap]
  simp only [unitCoord_zero, zero_mul, Nat.floor_zero]
  exact dyadicLeft_zero m

lemma dyadicMap_eq_dyadicLeft_iff {m : ℕ} {s : UnitAddCircle} {j : Fin (2 ^ m)} :
    s ∈ dyadicInterval m j ↔
      j = ⟨Nat.floor (unitCoord s * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m s).1⟩ := by
  constructor
  · intro hs
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_dyadicInterval m hne) hs
      (mem_dyadicInterval_floor m s).2
  · rintro rfl
    exact (mem_dyadicInterval_floor m s).2

lemma unitCoord_dyadicMap_le (m : ℕ) (s : UnitAddCircle) :
    unitCoord (dyadicMap m s) ≤ unitCoord s := by
  dsimp only [dyadicMap]
  rw [unitCoord_dyadicLeft]
  exact ((mem_dyadicInterval_iff _ _ _).1 (mem_dyadicInterval_floor m s).2).1

lemma unitCoord_lt_unitCoord_dyadicMap_add (m : ℕ) (s : UnitAddCircle) :
    unitCoord s < unitCoord (dyadicMap m s) + (2 : ℝ)⁻¹ ^ m := by
  dsimp only [dyadicMap]
  rw [unitCoord_dyadicLeft, inv_pow, ← one_div]
  have h2 := ((mem_dyadicInterval_iff _ _ _).1 (mem_dyadicInterval_floor m s).2).2
  dsimp only at h2
  have hsplit :
      ((Nat.floor (unitCoord s * (2 ^ m : ℝ)) : ℝ) + 1) / (2 ^ m : ℝ) =
        (Nat.floor (unitCoord s * (2 ^ m : ℝ)) : ℝ) / (2 ^ m : ℝ) + 1 / (2 ^ m : ℝ) := by ring
  linarith

/-- Raw finite boolean signature of a measure `ξ` across the `m`-th dyadic bin grid. -/
private noncomputable def rawBinBits {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (ξ : Measure (MarkPoint G)) : Fin (2 ^ m) → Bool × (GraphEdge G × LoopMark → Bool) :=
  fun j ↦ (decide (ξ (binAllSet G m j) = 1), fun p ↦ decide (ξ (binSet G m j p.1 p.2) = 1))

private noncomputable def decodeBinBit {V : Type*} [Fintype V] (G : SimpleGraph V)
    (bit : Bool × (GraphEdge G × LoopMark → Bool)) : Option (GraphEdge G × LoopMark) := by
  classical
  exact if bit.1 then
    let S := Finset.univ.filter fun p : GraphEdge G × LoopMark ↦ bit.2 p = true
    if h : S.card = 1 then some (Finset.card_eq_one.mp h).choose else none
  else none

/-- Discrete `m`-th dyadic bin code of `ξ : Measure (MarkPoint G)`. -/
noncomputable def dyadicBinCode {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (ξ : Measure (MarkPoint G)) (j : Fin (2 ^ m)) : Option (GraphEdge G × LoopMark) :=
  decodeBinBit G (rawBinBits G m ξ j)

/-- Construct a `TimedConfig G` from an `m`-th dyadic bin code. -/
noncomputable def configOfBinCode {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (code : Fin (2 ^ m) → Option (GraphEdge G × LoopMark)) : TimedConfig G := by
  classical
  exact
    { times := (Finset.univ.filter fun j : Fin (2 ^ m) ↦ (code j).isSome).image (dyadicLeft m)
      mark := fun s ↦ if h : ∃ j : Fin (2 ^ m), dyadicLeft m j = s then code h.choose else none
      mem_times_iff := fun s ↦ by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          split_ifs with h
          · rw [dyadicLeft_injective m h.choose_spec]; exact hj
          · exact absurd ⟨j, rfl⟩ h
        · intro hs
          split_ifs at hs with h
          · exact ⟨h.choose, hs, h.choose_spec⟩
          · simp at hs }

/-- `m`-th dyadic bin configuration approximation of a measure `ξ : Measure (MarkPoint G)`. -/
noncomputable def dyadicApproxConfig {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (ξ : Measure (MarkPoint G)) : TimedConfig G :=
  configOfBinCode G m (dyadicBinCode G m ξ)

private lemma times_dyadicApproxConfig {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (ξ : Measure (MarkPoint G)) :
    (dyadicApproxConfig G m ξ).times = by
      classical
      exact (Finset.univ.filter fun j : Fin (2 ^ m) ↦
        (dyadicBinCode G m ξ j).isSome).image (dyadicLeft m) := (rfl)

private lemma mark_dyadicApproxConfig {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (ξ : Measure (MarkPoint G)) (t : UnitAddCircle) :
    (dyadicApproxConfig G m ξ).mark t = by
      classical
      exact if h : ∃ j : Fin (2 ^ m), dyadicLeft m j = t then
        dyadicBinCode G m ξ h.choose else none := (rfl)

private lemma measurableSet_decide_measure_eq_one {V : Type*} (G : SimpleGraph V)
    {S : Set (MarkPoint G)} (hS : MeasurableSet S) (b : Bool) :
    MeasurableSet {ξ : Measure (MarkPoint G) | decide (ξ S = 1) = b} := by
  have hm : MeasurableSet {ξ : Measure (MarkPoint G) | ξ S = 1} :=
    (measurableSet_singleton (1 : ℝ≥0∞)).preimage (Measure.measurable_coe hS)
  cases b
  · convert hm.compl using 1
    ext ξ; simp
  · convert hm using 1
    ext ξ; simp

private lemma measurable_comp_dyadicBinCode {V α : Type*} [Fintype V] [MeasurableSpace α]
    (G : SimpleGraph V) (m : ℕ)
    (F : (Fin (2 ^ m) → Option (GraphEdge G × LoopMark)) → α) :
    Measurable fun ξ : Measure (MarkPoint G) ↦ F (dyadicBinCode G m ξ) := by
  classical
  let Raw := Fin (2 ^ m) → Bool × (GraphEdge G × LoopMark → Bool)
  let _ : MeasurableSpace Raw := ⊤
  have hraw : Measurable (rawBinBits G m) := by
    refine measurable_to_countable' fun r ↦ ?_
    have heq : (rawBinBits G m) ⁻¹' {r} =
        ⋂ j : Fin (2 ^ m),
          {ξ : Measure (MarkPoint G) | decide (ξ (binAllSet G m j) = 1) = (r j).1} ∩
          ⋂ p : GraphEdge G × LoopMark,
            {ξ : Measure (MarkPoint G) | decide (ξ (binSet G m j p.1 p.2) = 1) = (r j).2 p} := by
      ext ξ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff,
        Set.mem_ofPred_eq, rawBinBits, funext_iff, Prod.ext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_decide_measure_eq_one G (measurableSet_binAllSet G m j) (r j).1).inter
        (MeasurableSet.iInter fun p ↦
          measurableSet_decide_measure_eq_one G (measurableSet_binSet G m j p.1 p.2) ((r j).2 p))
  have hfun : (fun ξ : Measure (MarkPoint G) ↦ F (dyadicBinCode G m ξ)) =
      (fun r : Raw ↦ F (fun j ↦ decodeBinBit G (r j))) ∘ rawBinBits G m := rfl
  rw [hfun]
  exact measurable_from_top.comp hraw

private lemma times_card_dyadicApproxConfig_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (m : ℕ) {ξ : Measure (MarkPoint G)} (hξ : ξ univ ≠ ⊤) :
    (dyadicApproxConfig G m ξ).times.card ≤ Nat.floor (ξ univ).toReal := by
  classical
  let J := Finset.univ.filter fun j : Fin (2 ^ m) ↦ (dyadicBinCode G m ξ j).isSome
  have hcard : (dyadicApproxConfig G m ξ).times.card ≤ J.card := by
    rw [times_dyadicApproxConfig]
    exact Finset.card_image_le
  have hones : ∀ j ∈ J, ξ (binAllSet G m j) = 1 := by
    intro j hj
    have hs : (dyadicBinCode G m ξ j).isSome := (Finset.mem_filter.1 hj).2
    dsimp only [dyadicBinCode, decodeBinBit] at hs
    by_cases h1 : (rawBinBits G m ξ j).1 = true
    · exact of_decide_eq_true h1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hs
      simp at hs
  have hdisj : Pairwise (Disjoint on fun j : Fin (2 ^ m) ↦ binAllSet G m j) := by
    intro j₁ j₂ hne
    dsimp only [Function.onFun]
    rw [binAllSet_def, binAllSet_def]
    exact (pairwise_disjoint_dyadicInterval m hne).preimage fun z : MarkPoint G ↦ z.2.1
  have hsum_le : (J.card : ℝ≥0∞) ≤ ξ univ := by
    calc (J.card : ℝ≥0∞) = ∑ _j ∈ J, (1 : ℝ≥0∞) := by simp
      _ = ∑ j ∈ J, ξ (binAllSet G m j) := Finset.sum_congr rfl fun j hj ↦ (hones j hj).symm
      _ = ξ (⋃ j ∈ J, binAllSet G m j) := by
          symm
          exact measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hdisj hne)
            fun j _ ↦ measurableSet_binAllSet G m j
      _ ≤ ξ univ := measure_mono (Set.subset_univ _)
  have hle_toReal : (J.card : ℝ) ≤ (ξ univ).toReal := by
    simpa using ENNReal.toReal_mono hξ hsum_le
  exact hcard.trans (Nat.le_floor hle_toReal)

private lemma loopCount_dyadicApproxConfig_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (m : ℕ) {ξ : Measure (MarkPoint G)} (hξ : ξ univ ≠ ⊤) :
    loopCount (dyadicApproxConfig G m ξ) ≤ Nat.card V + Nat.floor (ξ univ).toReal :=
  (loopCount_le_card_add_card (dyadicApproxConfig G m ξ)).trans
    (Nat.add_le_add_left (times_card_dyadicApproxConfig_le m hξ) _)

private lemma sum_dirac_apply_ite {α : Type*} [MeasurableSpace α]
    (s : Finset α) (A : Set α) (hA : MeasurableSet A) :
    (∑ z ∈ s, Measure.dirac z) A =
      ∑ z ∈ s, (by classical exact if z ∈ A then (1 : ℝ≥0∞) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert z s hz ih =>
    rw [Finset.sum_insert hz, add_apply, Measure.dirac_apply' _ hA, ih, Finset.sum_insert hz]
    simp [Set.indicator_apply]

private lemma dyadicApproxConfig_toMeasure_eq_mapTimes {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) {m : ℕ}
    (hm : ∀ a ∈ cutTimes ω, ∀ b ∈ cutTimes ω, a ≠ b →
      (2 : ℝ)⁻¹ ^ m < |unitCoord a - unitCoord b|) :
    dyadicApproxConfig G m ω.toMeasure = mapTimes ω (dyadicMap m) := by
  classical
  have hsep : ∀ s₁ ∈ ω.times, ∀ s₂ ∈ ω.times, s₁ ≠ s₂ →
      ∀ j : Fin (2 ^ m), ¬ (s₁ ∈ dyadicInterval m j ∧ s₂ ∈ dyadicInterval m j) := by
    intro s₁ hs1 s₂ hs2 hne j ⟨h1, h2⟩
    have hbound := hm s₁ (times_subset_cutTimes ω hs1) s₂ (times_subset_cutTimes ω hs2) hne
    have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    rw [mem_dyadicInterval_iff] at h1 h2
    have hwidth : |unitCoord s₁ - unitCoord s₂| < (2 : ℝ)⁻¹ ^ m := by
      rw [inv_pow, ← one_div, abs_sub_lt_iff]
      have hdiff : ((j.1 : ℝ) + 1) / (2 ^ m : ℝ) - (j.1 : ℝ) / (2 ^ m : ℝ) = 1 / (2 ^ m : ℝ) := by
        field_simp; ring
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith
  have hcode : ∀ j : Fin (2 ^ m), dyadicBinCode G m ω.toMeasure j =
      if h : ∃ s ∈ ω.times, s ∈ dyadicInterval m j then ω.mark h.choose else none := by
    intro j
    by_cases hex : ∃ s ∈ ω.times, s ∈ dyadicInterval m j
    · rw [dite_eq_left hex]
      let s₀ := hex.choose
      have hs₀_times : s₀ ∈ ω.times := hex.choose_spec.1
      have hs₀_int : s₀ ∈ dyadicInterval m j := hex.choose_spec.2
      obtain ⟨em₀, hem₀⟩ := Option.isSome_iff_exists.1 ((ω.mem_times_iff s₀).1 hs₀_times)
      let z₀ : MarkPoint G := (em₀.1, s₀, em₀.2)
      have hz₀_mem : z₀ ∈ ω.toFinset := (mem_toFinset_iff ω z₀).2 hem₀
      have huniq_z : ∀ z ∈ ω.toFinset, z ∈ binAllSet G m j → z = z₀ := by
        intro z hz hzb
        rw [mem_binAllSet_iff] at hzb
        have hzm := (mem_toFinset_iff ω z).1 hz
        have hz_times : z.2.1 ∈ ω.times := (ω.mem_times_iff z.2.1).2 (by simp [hzm])
        have hzs : z.2.1 = s₀ := by
          by_contra hne
          exact hsep z.2.1 hz_times s₀ hs₀_times hne j ⟨hzb, hs₀_int⟩
        have hzm' : ω.mark s₀ = some (z.1, z.2.2) := hzs ▸ hzm
        rw [hem₀] at hzm'
        have heq := Option.some.inj hzm'
        rcases z with ⟨ze, zs, zmk⟩
        dsimp only at hzs heq
        exact Prod.ext (congrArg Prod.fst heq).symm (Prod.ext hzs (congrArg Prod.snd heq).symm)
      have hall1 : ω.toMeasure (binAllSet G m j) = 1 := by
        rw [ω.toMeasure_def, sum_dirac_apply_ite ω.toFinset _ (measurableSet_binAllSet G m j),
          Finset.sum_eq_single z₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd ((mem_binAllSet_iff G m j z₀).2 hs₀_int) h
        · intro z hz hne
          exact ite_eq_right_iff.mpr fun hzb ↦ absurd (huniq_z z hz hzb) hne
        · intro hnz; exact absurd hz₀_mem hnz
      have hbin_em₀ : ω.toMeasure (binSet G m j em₀.1 em₀.2) = 1 := by
        rw [ω.toMeasure_def, sum_dirac_apply_ite ω.toFinset _ (measurableSet_binSet G m j _ _),
          Finset.sum_eq_single z₀]
        · exact ite_eq_left_iff.mpr fun h ↦
            absurd ((mem_binSet_iff G m j em₀.1 em₀.2 z₀).2 ⟨rfl, hs₀_int, rfl⟩) h
        · intro z hz hne
          exact ite_eq_right_iff.mpr fun hzb ↦
            absurd (huniq_z z hz ((mem_binAllSet_iff G m j z).2
              ((mem_binSet_iff G m j _ _ z).1 hzb).2.1)) hne
        · intro hnz; exact absurd hz₀_mem hnz
      have hbin_ne : ∀ p : GraphEdge G × LoopMark, p ≠ em₀ →
          ω.toMeasure (binSet G m j p.1 p.2) = 0 := by
        intro p hpne
        rw [ω.toMeasure_def, sum_dirac_apply_ite ω.toFinset _ (measurableSet_binSet G m j _ _)]
        apply Finset.sum_eq_zero fun z hz ↦ ite_eq_right_iff.mpr fun hzb ↦ ?_
        obtain ⟨hp1, hzb', hp2⟩ := (mem_binSet_iff G m j p.1 p.2 z).1 hzb
        have heqz := huniq_z z hz ((mem_binAllSet_iff G m j z).2 hzb')
        exfalso
        apply hpne
        have hp1' : p.1 = z₀.1 := hp1.symm.trans (congrArg Prod.fst heqz)
        have hp2' : p.2 = z₀.2.2 := hp2.symm.trans (congrArg (fun q ↦ q.2.2) heqz)
        exact Prod.ext hp1' hp2'
      let S' := Finset.univ.filter fun p : GraphEdge G × LoopMark ↦
        (rawBinBits G m ω.toMeasure j).2 p = true
      have hS' : S' = {em₀} := by
        ext p
        simp only [S', rawBinBits, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · intro hp
          by_contra hne
          rw [hbin_ne p hne] at hp
          exact zero_ne_one hp
        · rintro rfl; exact hbin_em₀
      have hScard : S'.card = 1 := by rw [hS', Finset.card_singleton]
      have hchoose : (Finset.card_eq_one.mp hScard).choose = em₀ := by
        have hch := (Finset.card_eq_one.mp hScard).choose_spec
        have hmem : em₀ ∈ S' := hS' ▸ Finset.mem_singleton_self em₀
        rw [hch, Finset.mem_singleton] at hmem
        exact hmem.symm
      have hb1 : (rawBinBits G m ω.toMeasure j).1 = true := decide_eq_true hall1
      change decodeBinBit G (rawBinBits G m ω.toMeasure j) = ω.mark hex.choose
      dsimp only [decodeBinBit]
      rw [ite_eq_left hb1, dite_eq_left hScard, hchoose, hem₀]
    · rw [dite_eq_right hex]
      have hall0 : ω.toMeasure (binAllSet G m j) = 0 := by
        rw [ω.toMeasure_def, sum_dirac_apply_ite ω.toFinset _ (measurableSet_binAllSet G m j)]
        refine Finset.sum_eq_zero fun z hz ↦ ite_eq_right_iff.mpr fun hzb ↦ ?_
        have hzm := (mem_toFinset_iff ω z).1 hz
        exact absurd ⟨z.2.1, (ω.mem_times_iff z.2.1).2 (by simp [hzm]),
          (mem_binAllSet_iff G m j z).1 hzb⟩ hex
      have hb0 : (rawBinBits G m ω.toMeasure j).1 ≠ true := by
        simp [rawBinBits, hall0]
      change decodeBinBit G (rawBinBits G m ω.toMeasure j) = none
      dsimp only [decodeBinBit]
      rw [ite_eq_right hb0]
  have hmap_val : ∀ s ∈ ω.times, dyadicBinCode G m ω.toMeasure
      ⟨Nat.floor (unitCoord s * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m s).1⟩ = ω.mark s := by
    intro s hs
    have hex : ∃ s' ∈ ω.times, s' ∈ dyadicInterval m
        ⟨Nat.floor (unitCoord s * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m s).1⟩ :=
      ⟨s, hs, (mem_dyadicInterval_floor m s).2⟩
    rw [hcode _, dite_eq_left hex]
    have heq : hex.choose = s := by
      by_contra hne
      exact hsep hex.choose hex.choose_spec.1 s hs hne _
        ⟨hex.choose_spec.2, (mem_dyadicInterval_floor m s).2⟩
    rw [heq]
  refine TimedConfig.ext ?_ (funext fun t ↦ ?_)
  · ext t
    rw [times_dyadicApproxConfig, times_mapTimes]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hcode j] at hj
      split_ifs at hj with hex
      · refine ⟨hex.choose, hex.choose_spec.1, ?_⟩
        dsimp only [dyadicMap]
        congr 1
        exact (dyadicMap_eq_dyadicLeft_iff.1 hex.choose_spec.2).symm
      · simp at hj
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨Nat.floor (unitCoord s * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m s).1⟩, ?_, rfl⟩
      rw [hmap_val s hs]
      exact (ω.mem_times_iff s).1 hs
  · rw [mark_dyadicApproxConfig, mapTimes_def]
    dsimp only
    by_cases ht : ∃ s ∈ ω.times, dyadicMap m s = t
    · rw [dite_eq_left ht]
      let s₀ := ht.choose
      have hs₀ : s₀ ∈ ω.times := ht.choose_spec.1
      have hts₀ : dyadicMap m s₀ = t := ht.choose_spec.2
      let j₀ : Fin (2 ^ m) :=
        ⟨Nat.floor (unitCoord s₀ * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m s₀).1⟩
      have hhj : ∃ j : Fin (2 ^ m), dyadicLeft m j = t := ⟨j₀, hts₀⟩
      rw [dite_eq_left hhj, dyadicLeft_injective m (hhj.choose_spec.trans hts₀.symm),
        hmap_val s₀ hs₀]
    · rw [dite_eq_right ht]
      by_cases hhj : ∃ j : Fin (2 ^ m), dyadicLeft m j = t
      · rw [dite_eq_left hhj, hcode hhj.choose]
        split_ifs with hex
        · exfalso
          apply ht
          refine ⟨hex.choose, hex.choose_spec.1, ?_⟩
          dsimp only [dyadicMap]
          rw [← dyadicMap_eq_dyadicLeft_iff.1 hex.choose_spec.2, hhj.choose_spec]
        · rfl
      · rw [dite_eq_right hhj]

private lemma exists_dyadic_separation {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a ∈ cutTimes ω, ∀ b ∈ cutTimes ω, a ≠ b →
      (2 : ℝ)⁻¹ ^ m < |unitCoord a - unitCoord b| := by
  classical
  let pairs := (cutTimes ω ×ˢ cutTimes ω).filter fun p ↦ p.1 ≠ p.2
  by_cases hne : pairs.Nonempty
  · let δ := pairs.inf' hne fun p ↦ |unitCoord p.1 - unitCoord p.2|
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hab : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
      exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hab (unitCoord_injective h))
    obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m₀, fun m hm a ha b hb hne_ab ↦ ?_⟩
    have hpow : (2 : ℝ)⁻¹ ^ m ≤ (1 / 2 : ℝ) ^ m₀ := by
      rw [← one_div]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hmem : (a, b) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hne_ab⟩
    have hle := Finset.inf'_le (f := fun p : UnitAddCircle × UnitAddCircle ↦
      |unitCoord p.1 - unitCoord p.2|) hmem
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun m _ a ha b hb hne_ab ↦ ?_⟩
    exfalso
    have hmem : (a, b) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hne_ab⟩
    rw [hne] at hmem
    exact Finset.notMem_empty _ hmem

private lemma dyadicMap_strictMono_on_cutTimes {V : Type*} {G : SimpleGraph V} (ω : TimedConfig G)
    {m : ℕ} (hm : ∀ a ∈ cutTimes ω, ∀ b ∈ cutTimes ω, a ≠ b →
      (2 : ℝ)⁻¹ ^ m < |unitCoord a - unitCoord b|)
    {a b : UnitAddCircle} (ha : a ∈ cutTimes ω) (hb : b ∈ cutTimes ω)
    (hab : unitCoord a < unitCoord b) :
    unitCoord (dyadicMap m a) < unitCoord (dyadicMap m b) := by
  let ja : Fin (2 ^ m) := ⟨Nat.floor (unitCoord a * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m a).1⟩
  let jb : Fin (2 ^ m) := ⟨Nat.floor (unitCoord b * (2 ^ m : ℝ)), (mem_dyadicInterval_floor m b).1⟩
  have hle : ja ≤ jb :=
    Fin.le_def.2 (Nat.floor_mono (mul_le_mul_of_nonneg_right hab.le (by positivity)))
  have hne : ja ≠ jb := by
    intro heq
    have hmem_a := (mem_dyadicInterval_iff _ _ _).1 (mem_dyadicInterval_floor m a).2
    have hmem_b : b ∈ dyadicInterval m ja := heq ▸ (mem_dyadicInterval_floor m b).2
    rw [mem_dyadicInterval_iff] at hmem_b
    have hwidth : |unitCoord a - unitCoord b| < (2 : ℝ)⁻¹ ^ m := by
      rw [inv_pow, ← one_div, abs_sub_lt_iff]
      have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have hdiff : ((ja.1 : ℝ) + 1) / (2 ^ m : ℝ) - (ja.1 : ℝ) / (2 ^ m : ℝ) =
          1 / (2 ^ m : ℝ) := by field_simp; ring
      constructor <;> linarith [hmem_a.1, hmem_a.2, hmem_b.1, hmem_b.2]
    have hab_ne : a ≠ b := fun h ↦ absurd (congrArg unitCoord h) hab.ne
    linarith [hm a ha b hb hab_ne]
  exact strictMono_unitCoord_dyadicLeft m (lt_of_le_of_ne hle hne)

private lemma mapTimes_cut_bridge {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {φ : UnitAddCircle → UnitAddCircle} (h0 : φ 0 = 0)
    (hmono : ∀ a ∈ cutTimes ω, ∀ b ∈ cutTimes ω,
      unitCoord a < unitCoord b → unitCoord (φ a) < unitCoord (φ b)) :
    let ω' := mapTimes ω φ
    ∃ hcard : (cutTimes ω').card = (cutTimes ω).card,
      let eFin := finCongr hcard
      let eStrand : HalfStrand V (cutTimes ω').card ≃ HalfStrand V (cutTimes ω).card :=
        Equiv.prodCongr (Equiv.refl V) (Equiv.prodCongr eFin (Equiv.refl Bool))
      (cutTimes ω' = (cutTimes ω).image φ) ∧
      (∀ j : Fin (cutTimes ω).card,
        timeAt (cutTimes ω') (eFin.symm j) = φ (timeAt (cutTimes ω) j)) ∧
      (∀ p, vertMatch (cutTimes ω').card (eStrand.symm p) =
        eStrand.symm (vertMatch (cutTimes ω).card p)) ∧
      (∀ p, (markMatching G ω' (cutTimes ω')).val (eStrand.symm p) =
        eStrand.symm ((markMatching G ω (cutTimes ω)).val p)) ∧
      (eStrand.permCongr (loopPermOn ω' (cutTimes ω')) = loopPermOn ω (cutTimes ω)) := by
  classical
  let ω' := mapTimes ω φ
  have hinj : Set.InjOn φ (cutTimes ω) := by
    intro a ha b hb hab
    rcases lt_trichotomy (unitCoord a) (unitCoord b) with h | h | h
    · exact absurd (congrArg unitCoord hab) (ne_of_lt (hmono a ha b hb h))
    · exact unitCoord_injective h
    · exact absurd (congrArg unitCoord hab) (ne_of_gt (hmono b hb a ha h))
  have hcut : cutTimes ω' = (cutTimes ω).image φ := by
    ext t
    simp only [mem_cutTimes_iff, ω', times_mapTimes, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨0, Or.inl rfl, h0⟩
      · exact ⟨s, Or.inr hs, rfl⟩
    · rintro ⟨s, rfl | hs, rfl⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s, hs, rfl⟩
  have hcard : (cutTimes ω').card = (cutTimes ω).card := by
    rw [hcut, Finset.card_image_of_injOn hinj]
  let eFin : Fin (cutTimes ω').card ≃ Fin (cutTimes ω).card := finCongr hcard
  have htime : ∀ j : Fin (cutTimes ω).card,
      timeAt (cutTimes ω') (eFin.symm j) = φ (timeAt (cutTimes ω) j) := by
    intro j
    apply unitCoord_injective
    refine strictMono_eq_of_range_eq
      ((strictMono_unitCoord_timeAt (cutTimes ω')).comp (show StrictMono eFin.symm from
        fun a b hab ↦ by simpa [eFin] using hab))
      (fun a b hab ↦ hmono _ (timeAt_mem a) _ (timeAt_mem b)
        (strictMono_unitCoord_timeAt (cutTimes ω) hab)) ?_ j
    ext r
    constructor
    · rintro ⟨a, rfl⟩
      have ha : timeAt (cutTimes ω') (eFin.symm a) ∈ (cutTimes ω).image φ := hcut ▸ timeAt_mem _
      obtain ⟨s, hs, hs_eq⟩ := Finset.mem_image.1 ha
      obtain ⟨b, hb⟩ := exists_timeAt_eq hs
      exact ⟨b, by dsimp only [Function.comp_apply]; rw [hb, hs_eq]⟩
    · rintro ⟨a, rfl⟩
      have ha : φ (timeAt (cutTimes ω) a) ∈ cutTimes ω' :=
        hcut ▸ Finset.mem_image_of_mem φ (timeAt_mem a)
      obtain ⟨b, hb⟩ := exists_timeAt_eq ha
      refine ⟨eFin b, ?_⟩
      simp [hb]
  let eStrand : HalfStrand V (cutTimes ω').card ≃ HalfStrand V (cutTimes ω).card :=
    Equiv.prodCongr (Equiv.refl V) (Equiv.prodCongr eFin (Equiv.refl Bool))
  have heS : ∀ (v : V) (i : Fin (cutTimes ω).card) (b : Bool),
      eStrand.symm (v, i, b) = (v, eFin.symm i, b) := fun _ _ _ ↦ rfl
  have hvert : ∀ p : HalfStrand V (cutTimes ω).card,
      vertMatch (cutTimes ω').card (eStrand.symm p) =
        eStrand.symm (vertMatch (cutTimes ω).card p) := by
    rintro ⟨v, i, b⟩
    rw [heS, vertMatch_apply, vertMatch_apply, heS]
  have hm_eq : ∀ q : Fin (cutTimes ω).card,
      ω'.mark (timeAt (cutTimes ω') (eFin.symm q)) = ω.mark (timeAt (cutTimes ω) q) := by
    intro q; rw [htime q]; exact mark_mapTimes_of_injOn ω hinj (timeAt_mem q)
  have hadd : ∀ i : Fin (cutTimes ω).card, eFin.symm i + 1 = eFin.symm (i + 1) := fun i ↦ by
    ext; simp [eFin, fin_add_one_val, hcard]
  have hsub : ∀ i : Fin (cutTimes ω).card, eFin.symm i - 1 = eFin.symm (i - 1) := fun i ↦ by
    ext; simp [eFin, fin_sub_one_val, hcard]
  have hmark : ∀ p : HalfStrand V (cutTimes ω).card,
      (markMatching G ω' (cutTimes ω')).val (eStrand.symm p) =
        eStrand.symm ((markMatching G ω (cutTimes ω)).val p) := by
    rintro ⟨v, i, b⟩
    rw [heS, markMatching_val_apply, markMatching_val_apply]
    cases b
    · cases hm : ω.mark (timeAt (cutTimes ω) i) with
      | none =>
        rw [seamMap_false_none G _ ω'.mark v _ (hm_eq i ▸ hm),
          seamMap_false_none G _ ω.mark v i hm, hsub i, heS]
      | some em =>
        rcases em with ⟨e, mk⟩
        cases mk
        · rw [seamMap_false_cross G _ ω'.mark v _ e (hm_eq i ▸ hm),
            seamMap_false_cross G _ ω.mark v i e hm, hsub i, heS]
        · by_cases hv : v ∈ e.1
          · rw [seamMap_false_bar_mem G _ ω'.mark v _ e (hm_eq i ▸ hm) hv,
              seamMap_false_bar_mem G _ ω.mark v i e hm hv, heS]
          · rw [seamMap_false_bar_not_mem G _ ω'.mark v _ e (hm_eq i ▸ hm) hv,
              seamMap_false_bar_not_mem G _ ω.mark v i e hm hv, hsub i, heS]
    · cases hm : ω.mark (timeAt (cutTimes ω) (i + 1)) with
      | none =>
        rw [seamMap_true_none G _ ω'.mark v _ (hadd i ▸ hm_eq (i + 1) ▸ hm),
          seamMap_true_none G _ ω.mark v i hm, hadd i, heS]
      | some em =>
        rcases em with ⟨e, mk⟩
        cases mk
        · rw [seamMap_true_cross G _ ω'.mark v _ e (hadd i ▸ hm_eq (i + 1) ▸ hm),
            seamMap_true_cross G _ ω.mark v i e hm, hadd i, heS]
        · by_cases hv : v ∈ e.1
          · rw [seamMap_true_bar_mem G _ ω'.mark v _ e (hadd i ▸ hm_eq (i + 1) ▸ hm) hv,
              seamMap_true_bar_mem G _ ω.mark v i e hm hv, heS]
          · rw [seamMap_true_bar_not_mem G _ ω'.mark v _ e (hadd i ▸ hm_eq (i + 1) ▸ hm) hv,
              seamMap_true_bar_not_mem G _ ω.mark v i e hm hv, hadd i, heS]
  have hconj : eStrand.permCongr (loopPermOn ω' (cutTimes ω')) = loopPermOn ω (cutTimes ω) := by
    apply Equiv.Perm.ext
    intro p
    rw [Equiv.permCongr_apply, loopPermOn_def, loopPermOn_def, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hmark p, hvert _, Equiv.apply_symm_apply]
  exact ⟨hcard, hcut, htime, hvert, hmark, hconj⟩

private lemma isMacroLoop_mapTimes_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) {φ : UnitAddCircle → UnitAddCircle} (h0 : φ 0 = 0)
    (hmono : ∀ a ∈ cutTimes ω, ∀ b ∈ cutTimes ω,
      unitCoord a < unitCoord b → unitCoord (φ a) < unitCoord (φ b))
    (η : ℝ) :
    isMacroLoop (mapTimes ω φ) η ↔ isMacroLoop ω η := by
  let ω' := mapTimes ω φ
  obtain ⟨hcard, -, -, hvert, hmark, -⟩ := mapTimes_cut_bridge ω h0 hmono
  let eFin := finCongr hcard
  let eStrand : HalfStrand V (cutTimes ω').card ≃ HalfStrand V (cutTimes ω).card :=
    Equiv.prodCongr (Equiv.refl V) (Equiv.prodCongr eFin (Equiv.refl Bool))
  have hrel_symm : ∀ a b : HalfStrand V (cutTimes ω).card,
      (loopSetoid ω).r a b → (loopSetoid ω').r (eStrand.symm a) (eStrand.symm b) := by
    intro a b hab
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (hmark x).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (hvert x).symm)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hmark' : ∀ p, (markMatching G ω (cutTimes ω)).val (eStrand p) =
      eStrand ((markMatching G ω' (cutTimes ω')).val p) := fun p ↦ by
    have h := congrArg eStrand (hmark (eStrand p))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  have hvert' : ∀ p, vertMatch (cutTimes ω).card (eStrand p) =
      eStrand (vertMatch (cutTimes ω').card p) := fun p ↦ by
    have h := congrArg eStrand (hvert (eStrand p))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  have hrel_fwd : ∀ a b : HalfStrand V (cutTimes ω').card,
      (loopSetoid ω').r a b → (loopSetoid ω).r (eStrand a) (eStrand b) := by
    intro a b hab
    change Relation.EqvGen _ a b at hab
    induction hab with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (hmark' x).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (hvert' x).symm)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let fwd : Loop ω' → Loop ω := Quotient.map' eStrand hrel_fwd
  let bwd : Loop ω → Loop ω' := Quotient.map' eStrand.symm hrel_symm
  have hf_b : ∀ γ, bwd (fwd γ) = γ := fun γ ↦ Quotient.inductionOn γ fun p ↦ by
    change Quotient.mk _ (eStrand.symm (eStrand p)) = Quotient.mk _ p
    simp
  have hsupp_eq : ∀ γ : Loop ω', loopSupport ω' γ = loopSupport ω (fwd γ) := by
    intro γ
    ext v
    rw [mem_loopSupport_iff, mem_loopSupport_iff]
    constructor
    · rintro ⟨i, b, rfl⟩
      refine ⟨eFin i, b, ?_⟩
      rw [loopOfStrand_def, loopOfStrand_def]
      rfl
    · rintro ⟨i, b, h⟩
      refine ⟨eFin.symm i, b, ?_⟩
      have h' := congrArg bwd h
      rw [hf_b] at h'
      rw [← h', loopOfStrand_def, loopOfStrand_def]
      rfl
  rw [isMacroLoop_iff, isMacroLoop_iff]
  constructor
  · rintro ⟨γ, hγ⟩; exact ⟨fwd γ, hsupp_eq γ ▸ hγ⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨bwd γ, ?_⟩
    rw [hsupp_eq]
    have hfb : fwd (bwd γ) = γ := Quotient.inductionOn γ fun p ↦ by
      change Quotient.mk _ (eStrand (eStrand.symm p)) = Quotient.mk _ p
      simp
    rwa [hfb]

private lemma ind_dyadicApprox_eventually_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) :
    ∀ᵐ s : UnitAddCircle, ∃ M : ℕ, ∀ m ≥ M,
      indPlus (dyadicApproxConfig G m ω.toMeasure) e s = indPlus ω e s ∧
      indMinus (dyadicApproxConfig G m ω.toMeasure) e s = indMinus ω e s := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_dyadic_separation ω
  have hae : ∀ᵐ s : UnitAddCircle, s ∉ cutTimes ω := by
    rw [ae_iff]
    have hsing : ∀ t : UnitAddCircle, (volume : Measure UnitAddCircle) {t} = 0 := fun t ↦ by
      rw [← Metric.closedBall_zero (x := t), AddCircle.volume_closedBall]
      simp
    have hfin : (cutTimes ω : Set UnitAddCircle).Countable := (cutTimes ω).finite_toSet.countable
    convert (measure_biUnion_null_iff hfin).2 fun t _ ↦ hsing t using 2
    ext s; simp [mem_cutTimes_iff]; tauto
  filter_upwards [hae] with s hs_not
  let S := cutTimes ω
  let i := intervalOf S s
  have hlo : unitCoord (timeAt S i) < unitCoord s :=
    unitCoord_timeAt_intervalOf_lt (zero_mem_cutTimes ω) hs_not
  have hhi : unitCoord s < if i + 1 = 0 then 1 else unitCoord (timeAt S (i + 1)) := by
    by_cases hi : i + 1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; exact unitCoord_lt_one s
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact lt_unitCoord_timeAt_intervalOf_add_one (zero_mem_cutTimes ω) s hi
  have hgap : 0 < (if i + 1 = 0 then 1 else unitCoord (timeAt S (i + 1))) - unitCoord s :=
    sub_pos.mpr hhi
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max m₀ m₁, fun m hm ↦ ?_⟩
  have hm_sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (2 : ℝ)⁻¹ ^ m < |unitCoord a - unitCoord b| :=
    hm₀ m ((le_max_left m₀ m₁).trans hm)
  rw [dyadicApproxConfig_toMeasure_eq_mapTimes ω hm_sep]
  let ω' := mapTimes ω (dyadicMap m)
  obtain ⟨hcard, hcut, htime, -, -, hconj⟩ := mapTimes_cut_bridge ω (dyadicMap_zero m)
    (fun a ha b hb hab ↦ dyadicMap_strictMono_on_cutTimes ω hm_sep ha hb hab)
  let eFin := finCongr hcard
  let eStrand : HalfStrand V (cutTimes ω').card ≃ HalfStrand V S.card :=
    Equiv.prodCongr (Equiv.refl V) (Equiv.prodCongr eFin (Equiv.refl Bool))
  have hlo'' : unitCoord (timeAt (cutTimes ω') (eFin.symm i)) ≤ unitCoord s := by
    rw [htime i]; exact (unitCoord_dyadicMap_le m _).trans hlo.le
  have hinv : (2 : ℝ)⁻¹ ^ m ≤ (1 / 2 : ℝ) ^ m₁ := by
    rw [← one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right m₀ m₁).trans hm)
  have hnext : eFin.symm i + 1 = 0 ∨
      unitCoord s < unitCoord (timeAt (cutTimes ω') (eFin.symm i + 1)) := by
    by_cases hi : i + 1 = 0
    · left
      rw [show eFin.symm i + 1 = eFin.symm (i + 1) by ext; simp [eFin, fin_add_one_val, hcard], hi]
      ext; simp [eFin]
    · right
      rw [show eFin.symm i + 1 = eFin.symm (i + 1) by ext; simp [eFin, fin_add_one_val, hcard],
        htime (i + 1)]
      have hlt_add := unitCoord_lt_unitCoord_dyadicMap_add m (timeAt (cutTimes ω) (i + 1))
      have hm₁' : (1 / 2 : ℝ) ^ m₁ < unitCoord (timeAt (cutTimes ω) (i + 1)) - unitCoord s := by
        simpa [S, hi] using hm₁
      linarith
  have hinter_eq : intervalOf (cutTimes ω') s = eFin.symm i :=
    (intervalOf_eq_iff (zero_mem_cutTimes ω') s (eFin.symm i)).2 ⟨hlo'', hnext⟩
  have hs_not' : s ∉ ω'.times := by
    intro hmem
    have hmem' := times_subset_cutTimes ω' hmem
    rw [hcut, Finset.mem_image] at hmem'
    rcases hmem' with ⟨u, hu, hu_eq⟩
    have hneq : unitCoord s = unitCoord (dyadicMap m u) := congrArg unitCoord hu_eq.symm
    have hle1 : unitCoord s ≤ unitCoord u := hneq ▸ unitCoord_dyadicMap_le m u
    have hlt2 := unitCoord_lt_unitCoord_dyadicMap_add m u
    obtain ⟨j, hj⟩ := exists_timeAt_eq hu
    by_cases hji : j ≤ i
    · have : unitCoord u ≤ unitCoord (timeAt S i) :=
        hj ▸ (strictMono_unitCoord_timeAt S).monotone hji
      linarith
    · have hij_nat : i.val + 1 ≤ j.val := Fin.lt_def.1 (lt_of_not_ge hji)
      have hival : i.val + 1 < S.card := lt_of_le_of_lt hij_nat j.isLt
      have h1v : (i + 1).val = i.val + 1 := by
        rw [fin_add_one_val, ite_eq_left_iff.mpr fun h ↦ absurd hival h]
      have h0 : i + 1 ≠ 0 := fun h0' ↦ by
        have hv := congrArg Fin.val h0'
        rw [h1v, Fin.val_zero] at hv
        omega
      have hij : i + 1 ≤ j := Fin.le_def.2 (by rw [h1v]; exact hij_nat)
      have hj_ge : unitCoord (timeAt (cutTimes ω) (i + 1)) ≤ unitCoord u :=
        hj ▸ (strictMono_unitCoord_timeAt S).monotone hij
      have hhi' : unitCoord s < unitCoord (timeAt (cutTimes ω) (i + 1)) := by
        change unitCoord s < unitCoord (timeAt S (i + 1))
        rwa [ite_eq_right_iff.mpr fun h ↦ absurd h h0] at hhi
      have hgap' : (2 : ℝ)⁻¹ ^ m < unitCoord (timeAt (cutTimes ω) (i + 1)) - unitCoord s := by
        have h1' : (1 / 2 : ℝ) ^ m₁ < unitCoord (timeAt (cutTimes ω) (i + 1)) - unitCoord s := by
          simpa [S, h0] using hm₁
        linarith
      linarith
  have hs_notω : s ∉ ω.times := fun h ↦ hs_not (times_subset_cutTimes ω h)
  have hperm_inv : ∀ τ : Equiv.Perm (HalfStrand V (cutTimes ω').card),
      (eStrand.permCongr τ)⁻¹ = eStrand.permCongr τ⁻¹ := fun τ ↦ by
    apply Equiv.Perm.ext; intro p
    apply (eStrand.permCongr τ).injective
    change (eStrand.permCongr τ) ((eStrand.permCongr τ)⁻¹ p) =
      (eStrand.permCongr τ) (eStrand.permCongr τ⁻¹ p)
    simp [Equiv.permCongr_apply]
  have hperm_pow : ∀ (τ : Equiv.Perm (HalfStrand V (cutTimes ω').card)) (k : ℕ),
      (eStrand.permCongr τ) ^ k = eStrand.permCongr (τ ^ k) := fun τ k ↦ by
    induction k with
    | zero => apply Equiv.Perm.ext; intro p; simp [Equiv.permCongr_apply]
    | succ k ih =>
      rw [pow_succ, ih]
      apply Equiv.Perm.ext; intro p; simp [Equiv.permCongr_apply, pow_succ]
  have hperm_zpow : ∀ (τ : Equiv.Perm (HalfStrand V (cutTimes ω').card)) (k : ℤ),
      (eStrand.permCongr τ) ^ k = eStrand.permCongr (τ ^ k) := fun τ k ↦ by
    cases k with
    | ofNat n => simpa using hperm_pow τ n
    | negSucc n => rw [zpow_negSucc, zpow_negSucc, hperm_pow, hperm_inv]
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with | _ x y =>
    have hsc_iff : ∀ b : Bool,
        (loopPermOn ω' (cutTimes ω')).SameCycle (x, eFin.symm i, true) (y, eFin.symm i, b) ↔
        (loopPermOn ω S).SameCycle (x, i, true) (y, i, b) := fun b ↦ by
      rw [← hconj]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hperm_zpow, Equiv.permCongr_apply]
        change eStrand ((loopPermOn ω' (cutTimes ω') ^ k) (x, eFin.symm i, true)) = (y, i, b)
        rw [hk]; rfl
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [hperm_zpow, Equiv.permCongr_apply] at hk
        have h2 := congrArg eStrand.symm hk
        rw [Equiv.symm_apply_apply] at h2
        exact h2
    refine ⟨?_, ?_⟩
    · rw [indPlus_apply_mk ω' he hs_not', indPlus_apply_mk ω he hs_notω, hinter_eq]
      change (if (loopPermOn ω' (cutTimes ω')).SameCycle (x, eFin.symm i, true)
            (y, eFin.symm i, true) then 1 else 0) =
          if (loopPermOn ω S).SameCycle (x, i, true) (y, i, true) then 1 else 0
      simp [hsc_iff true]
    · rw [indMinus_apply_mk ω' he hs_not', indMinus_apply_mk ω he hs_notω, hinter_eq]
      change (if (loopPermOn ω' (cutTimes ω')).SameCycle (x, eFin.symm i, true)
            (y, eFin.symm i, false) then 1 else 0) =
          if (loopPermOn ω S).SameCycle (x, i, true) (y, i, false) then 1 else 0
      simp [hsc_iff false]

private lemma tendsto_JPlus_dyadicApprox {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) :
    Filter.Tendsto (fun m : ℕ ↦ JPlus (dyadicApproxConfig G m ω.toMeasure))
      Filter.atTop (𝓝 (JPlus ω)) := by
  classical
  have hind_tend : ∀ e : GraphEdge G,
      Filter.Tendsto (fun m : ℕ ↦ ∫ s : UnitAddCircle,
        indPlus (dyadicApproxConfig G m ω.toMeasure) e s)
        Filter.atTop (𝓝 (∫ s : UnitAddCircle, indPlus ω e s)) := fun e ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (indPlus_ae_integrable _ e).aestronglyMeasurable) (integrable_const 1)
      (fun m ↦ ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (indPlus_nonneg _ e s)]
        exact indPlus_le_one _ e s) ?_
    filter_upwards [ind_dyadicApprox_eventually_eq ω e] with s ⟨M, hM⟩
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨M, fun m hm ↦ (hM m hm).1.symm⟩)
  simp_rw [JPlus_def]
  have hsum : ∀ S : Finset (GraphEdge G),
      Filter.Tendsto (fun m : ℕ ↦ ∑ e ∈ S,
        ∫ s : UnitAddCircle, indPlus (dyadicApproxConfig G m ω.toMeasure) e s)
        Filter.atTop (𝓝 (∑ e ∈ S, ∫ s : UnitAddCircle, indPlus ω e s)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert e S he ih =>
      simp only [Finset.sum_insert he]
      exact (hind_tend e).add ih
  exact hsum Finset.univ

private lemma tendsto_JMinus_dyadicApprox {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) :
    Filter.Tendsto (fun m : ℕ ↦ JMinus (dyadicApproxConfig G m ω.toMeasure))
      Filter.atTop (𝓝 (JMinus ω)) := by
  classical
  have hind_tend : ∀ e : GraphEdge G,
      Filter.Tendsto (fun m : ℕ ↦ ∫ s : UnitAddCircle,
        indMinus (dyadicApproxConfig G m ω.toMeasure) e s)
        Filter.atTop (𝓝 (∫ s : UnitAddCircle, indMinus ω e s)) := fun e ↦ by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (indMinus_ae_integrable _ e).aestronglyMeasurable) (integrable_const 1)
      (fun m ↦ ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (indMinus_nonneg _ e s)]
        exact indMinus_le_one _ e s) ?_
    filter_upwards [ind_dyadicApprox_eventually_eq ω e] with s ⟨M, hM⟩
    exact tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨M, fun m hm ↦ (hM m hm).2.symm⟩)
  simp_rw [JMinus_def]
  have hsum : ∀ S : Finset (GraphEdge G),
      Filter.Tendsto (fun m : ℕ ↦ ∑ e ∈ S,
        ∫ s : UnitAddCircle, indMinus (dyadicApproxConfig G m ω.toMeasure) e s)
        Filter.atTop (𝓝 (∑ e ∈ S, ∫ s : UnitAddCircle, indMinus ω e s)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert e S he ih =>
      simp only [Finset.sum_insert he]
      exact (hind_tend e).add ih
  exact hsum Finset.univ

/-! ### 2. Globally measurable loop observables on `Measure (MarkPoint G)` -/

/-- Measurable extension of `loopCount` to all measures on `MarkPoint G`. -/
noncomputable def measLoopCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ξ : Measure (MarkPoint G)) : ℕ :=
  Nat.floor (⨆ n : ℕ, ⨅ k : ℕ, (loopCount (dyadicApproxConfig G (n + k) ξ) : ℝ≥0∞)).toReal

/-- Measurable extension of the macroscopic-loop indicator `1_{A_η}` to `Measure (MarkPoint G)`. -/
noncomputable def measMacroInd {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ)
    (ξ : Measure (MarkPoint G)) : ℝ := by
  classical
  exact if (⨆ n : ℕ, ⨅ k : ℕ,
      if isMacroLoop (dyadicApproxConfig G (n + k) ξ) η then (1 : ℝ≥0∞) else 0) = 1
    then 1 else 0

/-- Measurable extension of `JPlus` to `Measure (MarkPoint G)`. -/
noncomputable def measJPlus {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ξ : Measure (MarkPoint G)) : ℝ :=
  (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (JPlus (dyadicApproxConfig G (n + k) ξ))).toReal

/-- Measurable extension of `JMinus` to `Measure (MarkPoint G)`. -/
noncomputable def measJMinus {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ξ : Measure (MarkPoint G)) : ℝ :=
  (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (JMinus (dyadicApproxConfig G (n + k) ξ))).toReal

private lemma measurable_nat_floor : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio 1 := by
      ext x; simp
    rw [hpre]; exact measurableSet_Iio
  · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro h
        have hpos : 0 < x := by
          by_contra hle
          rw [Nat.floor_of_nonpos (le_of_not_gt hle)] at h
          exact hn h.symm
        rw [Nat.floor_eq_iff hpos.le] at h
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · intro ⟨h1, h2⟩
        have h0 : 0 ≤ x := le_trans (Nat.cast_nonneg n) h1
        rw [Nat.floor_eq_iff h0]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hpre]; exact measurableSet_Ico

lemma measurable_measLoopCount {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Measurable (measLoopCount G) := by
  have hterm : ∀ n k : ℕ, Measurable fun ξ : Measure (MarkPoint G) ↦
      (loopCount (dyadicApproxConfig G (n + k) ξ) : ℝ≥0∞) := fun n k ↦
    measurable_comp_dyadicBinCode G (n + k) fun c ↦ (loopCount (configOfBinCode G (n + k) c) : ℝ≥0∞)
  have hlim : Measurable fun ξ : Measure (MarkPoint G) ↦
      ⨆ n : ℕ, ⨅ k : ℕ, (loopCount (dyadicApproxConfig G (n + k) ξ) : ℝ≥0∞) :=
    Measurable.iSup fun n ↦ Measurable.iInf fun k ↦ hterm n k
  exact measurable_nat_floor.comp hlim.ennreal_toReal

lemma measurable_measMacroInd {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ) :
    Measurable (measMacroInd G η) := by
  classical
  have hterm : ∀ n k : ℕ, Measurable fun ξ : Measure (MarkPoint G) ↦
      if isMacroLoop (dyadicApproxConfig G (n + k) ξ) η then (1 : ℝ≥0∞) else 0 := fun n k ↦
    measurable_comp_dyadicBinCode G (n + k) fun c ↦
      if isMacroLoop (configOfBinCode G (n + k) c) η then (1 : ℝ≥0∞) else 0
  have hlim : Measurable fun ξ : Measure (MarkPoint G) ↦
      ⨆ n : ℕ, ⨅ k : ℕ,
        if isMacroLoop (dyadicApproxConfig G (n + k) ξ) η then (1 : ℝ≥0∞) else 0 :=
    Measurable.iSup fun n ↦ Measurable.iInf fun k ↦ hterm n k
  have hmset : MeasurableSet {ξ : Measure (MarkPoint G) | (⨆ n : ℕ, ⨅ k : ℕ,
      if isMacroLoop (dyadicApproxConfig G (n + k) ξ) η then (1 : ℝ≥0∞) else 0) = 1} :=
    (measurableSet_singleton 1).preimage hlim
  exact Measurable.ite hmset measurable_const measurable_const

lemma measurable_measJPlus {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Measurable (measJPlus G) := by
  have hterm : ∀ n k : ℕ, Measurable fun ξ : Measure (MarkPoint G) ↦
      ENNReal.ofReal (JPlus (dyadicApproxConfig G (n + k) ξ)) := fun n k ↦
    measurable_comp_dyadicBinCode G (n + k) fun c ↦
      ENNReal.ofReal (JPlus (configOfBinCode G (n + k) c))
  exact (Measurable.iSup fun n ↦ Measurable.iInf fun k ↦ hterm n k).ennreal_toReal

lemma measurable_measJMinus {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Measurable (measJMinus G) := by
  have hterm : ∀ n k : ℕ, Measurable fun ξ : Measure (MarkPoint G) ↦
      ENNReal.ofReal (JMinus (dyadicApproxConfig G (n + k) ξ)) := fun n k ↦
    measurable_comp_dyadicBinCode G (n + k) fun c ↦
      ENNReal.ofReal (JMinus (configOfBinCode G (n + k) c))
  exact (Measurable.iSup fun n ↦ Measurable.iInf fun k ↦ hterm n k).ennreal_toReal

private lemma iSup_iInf_eventually_const {α : Type*} [CompleteLattice α]
    {f : ℕ → α} {c : α} (h : ∃ n₀, ∀ m ≥ n₀, f m = c) :
    (⨆ n : ℕ, ⨅ k : ℕ, f (n + k)) = c := by
  obtain ⟨n₀, hn₀⟩ := h
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    refine iInf_le_of_le n₀ ?_
    rw [hn₀ (n + n₀) (by omega)]
  · refine le_iSup_of_le n₀ ?_
    refine le_iInf fun k ↦ ?_
    rw [hn₀ (n₀ + k) (by omega)]

@[simp]
lemma measLoopCount_toMeasure {V : Type*} [Fintype V] {G : SimpleGraph V} (ω : TimedConfig G) :
    measLoopCount G ω.toMeasure = loopCount ω := by
  obtain ⟨m₀, hm₀⟩ := exists_dyadic_separation ω
  have hconst : ∀ m ≥ m₀,
      (loopCount (dyadicApproxConfig G m ω.toMeasure) : ℝ≥0∞) = (loopCount ω : ℝ≥0∞) := by
    intro m hm
    have hm' := hm₀ m hm
    rw [dyadicApproxConfig_toMeasure_eq_mapTimes ω hm',
      loopCount_mapTimes_eq ω (dyadicMap_zero m) fun a ha b hb hab ↦
        dyadicMap_strictMono_on_cutTimes ω hm' ha hb hab]
  dsimp only [measLoopCount]
  rw [iSup_iInf_eventually_const ⟨m₀, hconst⟩]
  simp

@[simp]
lemma measMacroInd_toMeasure {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) (η : ℝ) :
    measMacroInd G η ω.toMeasure = by classical exact if isMacroLoop ω η then 1 else 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_dyadic_separation ω
  have hconst : ∀ m ≥ m₀,
      (if isMacroLoop (dyadicApproxConfig G m ω.toMeasure) η then (1 : ℝ≥0∞) else 0) =
        if isMacroLoop ω η then (1 : ℝ≥0∞) else 0 := by
    intro m hm
    have hm' := hm₀ m hm
    rw [dyadicApproxConfig_toMeasure_eq_mapTimes ω hm']
    congr 1
    exact propext (isMacroLoop_mapTimes_iff ω (dyadicMap_zero m)
      (fun a ha b hb hab ↦ dyadicMap_strictMono_on_cutTimes ω hm' ha hb hab) η)
  dsimp only [measMacroInd]
  rw [iSup_iInf_eventually_const ⟨m₀, hconst⟩]
  by_cases h : isMacroLoop ω η <;> simp [h]

private lemma iSup_iInf_tendsto_ennreal {f : ℕ → ℝ} {c : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 c)) :
    (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (f (n + k))) = ENNReal.ofReal c := by
  have hle : ∀ ε > (0 : ℝ),
      (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (f (n + k))) ≤ ENNReal.ofReal (c + ε) := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hf) ε hε
    refine iSup_le fun n ↦ ?_
    refine iInf_le_of_le n₀ ?_
    apply ENNReal.ofReal_le_ofReal
    have := abs_lt.1 (hn₀ (n + n₀) (by omega))
    linarith
  have hge : ∀ ε > (0 : ℝ),
      ENNReal.ofReal (c - ε) ≤ ⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (f (n + k)) := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hf) ε hε
    refine le_iSup_of_le n₀ ?_
    refine le_iInf fun k ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    have := abs_lt.1 (hn₀ (n₀ + k) (by omega))
    linarith
  apply le_antisymm
  · have hcomp1 : Continuous fun ε : ℝ ↦ ENNReal.ofReal (c + ε) :=
      ENNReal.continuous_ofReal.comp (by continuity)
    have ht : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (c + ε))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal c)) := by
      simpa using (hcomp1.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε ↦ hle ε hε)
  · have hcomp2 : Continuous fun ε : ℝ ↦ ENNReal.ofReal (c - ε) :=
      ENNReal.continuous_ofReal.comp (by continuity)
    have ht : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (c - ε))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal c)) := by
      simpa using (hcomp2.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε ↦ hge ε hε)

@[simp]
lemma measJPlus_toMeasure {V : Type*} [Fintype V] {G : SimpleGraph V} (ω : TimedConfig G) :
    measJPlus G ω.toMeasure = JPlus ω := by
  dsimp only [measJPlus]
  rw [iSup_iInf_tendsto_ennreal (tendsto_JPlus_dyadicApprox ω),
    ENNReal.toReal_ofReal (JPlus_nonneg ω)]

@[simp]
lemma measJMinus_toMeasure {V : Type*} [Fintype V] {G : SimpleGraph V} (ω : TimedConfig G) :
    measJMinus G ω.toMeasure = JMinus ω := by
  dsimp only [measJMinus]
  rw [iSup_iInf_tendsto_ennreal (tendsto_JMinus_dyadicApprox ω),
    ENNReal.toReal_ofReal (JMinus_nonneg ω)]

lemma measLoopCount_le_card_add_floor {V : Type*} [Fintype V] (G : SimpleGraph V)
    {ξ : Measure (MarkPoint G)} (hξ : ξ univ ≠ ⊤) :
    measLoopCount G ξ ≤ Fintype.card V + Nat.floor (ξ univ).toReal := by
  have hbound : ∀ m : ℕ,
      (loopCount (dyadicApproxConfig G m ξ) : ℝ≥0∞) ≤
        ((Fintype.card V + Nat.floor (ξ univ).toReal : ℕ) : ℝ≥0∞) := fun m ↦ by
    have h := loopCount_dyadicApproxConfig_le m hξ
    rw [Nat.card_eq_fintype_card] at h
    exact Nat.cast_le.2 h
  have hsup : (⨆ n : ℕ, ⨅ k : ℕ, (loopCount (dyadicApproxConfig G (n + k) ξ) : ℝ≥0∞)) ≤
      ((Fintype.card V + Nat.floor (ξ univ).toReal : ℕ) : ℝ≥0∞) :=
    iSup_le fun n ↦ iInf_le_of_le 0 (hbound (n + 0))
  have hleR :
      (⨆ n : ℕ, ⨅ k : ℕ, (loopCount (dyadicApproxConfig G (n + k) ξ) : ℝ≥0∞)).toReal ≤
        ((Fintype.card V + Nat.floor (ξ univ).toReal : ℕ) : ℝ) := by
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hsup
    rw [ENNReal.toReal_natCast] at h
    exact h
  exact Nat.floor_le_of_le hleR

lemma measMacroInd_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ)
    (ξ : Measure (MarkPoint G)) : 0 ≤ measMacroInd G η ξ := by
  dsimp only [measMacroInd]; split_ifs <;> norm_num

lemma measMacroInd_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ)
    (ξ : Measure (MarkPoint G)) : measMacroInd G η ξ ≤ 1 := by
  dsimp only [measMacroInd]; split_ifs <;> norm_num

lemma measJPlus_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ξ : Measure (MarkPoint G)) : 0 ≤ measJPlus G ξ :=
  ENNReal.toReal_nonneg

lemma measJMinus_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ξ : Measure (MarkPoint G)) : 0 ≤ measJMinus G ξ :=
  ENNReal.toReal_nonneg

lemma measJPlus_add_measJMinus_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ξ : Measure (MarkPoint G)) :
    measJPlus G ξ + measJMinus G ξ ≤ Fintype.card (GraphEdge G) := by
  have hpt : ∀ m : ℕ,
      ENNReal.ofReal (JPlus (dyadicApproxConfig G m ξ)) +
        ENNReal.ofReal (JMinus (dyadicApproxConfig G m ξ)) ≤
        (Fintype.card (GraphEdge G) : ℝ≥0∞) := fun m ↦ by
    rw [← ENNReal.ofReal_add (JPlus_nonneg _) (JMinus_nonneg _)]
    calc ENNReal.ofReal (JPlus _ + JMinus _)
        ≤ ENNReal.ofReal (Fintype.card (GraphEdge G)) :=
          ENNReal.ofReal_le_ofReal (JPlus_add_JMinus_le_card _)
      _ = (Fintype.card (GraphEdge G) : ℝ≥0∞) := by simp
  have h1 : ∀ n : ℕ,
      (⨅ k : ℕ, ENNReal.ofReal (JPlus (dyadicApproxConfig G (n + k) ξ))) +
        (⨅ k : ℕ, ENNReal.ofReal (JMinus (dyadicApproxConfig G (n + k) ξ))) ≤
        (Fintype.card (GraphEdge G) : ℝ≥0∞) := fun n ↦ by
    have hinf :
        (⨅ k : ℕ, ENNReal.ofReal (JPlus (dyadicApproxConfig G (n + k) ξ))) +
          (⨅ k : ℕ, ENNReal.ofReal (JMinus (dyadicApproxConfig G (n + k) ξ))) ≤
          ⨅ _k : ℕ, (Fintype.card (GraphEdge G) : ℝ≥0∞) :=
      le_iInf fun k ↦ (add_le_add
        (iInf_le (fun j ↦ ENNReal.ofReal (JPlus (dyadicApproxConfig G (n + j) ξ))) k)
        (iInf_le (fun j ↦ ENNReal.ofReal (JMinus (dyadicApproxConfig G (n + j) ξ))) k)).trans
        (hpt (n + k))
    rwa [iInf_const] at hinf
  have hsum :
      (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (JPlus (dyadicApproxConfig G (n + k) ξ))) +
        (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (JMinus (dyadicApproxConfig G (n + k) ξ))) ≤
        (Fintype.card (GraphEdge G) : ℝ≥0∞) := by
    rw [ENNReal.iSup_add]
    refine iSup_le fun n₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun n₂ ↦ ?_
    have hn1 : (⨅ k : ℕ, ENNReal.ofReal (JPlus (dyadicApproxConfig G (n₁ + k) ξ))) ≤
        ⨅ k : ℕ, ENNReal.ofReal (JPlus (dyadicApproxConfig G (max n₁ n₂ + k) ξ)) := by
      refine le_iInf fun k ↦ ?_
      have hle := iInf_le (fun j ↦ ENNReal.ofReal (JPlus (dyadicApproxConfig G (n₁ + j) ξ)))
        (max n₁ n₂ - n₁ + k)
      rwa [show n₁ + (max n₁ n₂ - n₁ + k) = max n₁ n₂ + k by omega] at hle
    have hn2 : (⨅ k : ℕ, ENNReal.ofReal (JMinus (dyadicApproxConfig G (n₂ + k) ξ))) ≤
        ⨅ k : ℕ, ENNReal.ofReal (JMinus (dyadicApproxConfig G (max n₁ n₂ + k) ξ)) := by
      refine le_iInf fun k ↦ ?_
      have hle := iInf_le (fun j ↦ ENNReal.ofReal (JMinus (dyadicApproxConfig G (n₂ + j) ξ)))
        (max n₁ n₂ - n₂ + k)
      rwa [show n₂ + (max n₁ n₂ - n₂ + k) = max n₁ n₂ + k by omega] at hle
    exact (add_le_add hn1 hn2).trans (h1 (max n₁ n₂))
  have h1ne : (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (JPlus (dyadicApproxConfig G (n + k) ξ))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le_trans le_self_add hsum)
  have h2ne : (⨆ n : ℕ, ⨅ k : ℕ, ENNReal.ofReal (JMinus (dyadicApproxConfig G (n + k) ξ))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le_trans le_add_self hsum)
  dsimp only [measJPlus, measJMinus]
  rw [← ENNReal.toReal_add h1ne h2ne]
  exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hsum).trans_eq (by simp)

/-! ### 3. Exponential integrability under `finitePoissonLaw` and `loopPointLaw` -/

lemma integrable_pow_mass_finitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q] {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun ξ : Measure X ↦ R ^ Nat.floor (ξ univ).toReal) (finitePoissonLaw r Q) := by
  have hm_mass : Measurable fun ξ : Measure X ↦ Nat.floor (ξ univ).toReal :=
    measurable_nat_floor.comp (Measure.measurable_coe MeasurableSet.univ).ennreal_toReal
  have hm_pow : Measurable fun ξ : Measure X ↦ R ^ Nat.floor (ξ univ).toReal :=
    Measurable.of_discrete.comp hm_mass
  have hbound :
      ∫⁻ ξ, ENNReal.ofReal (R ^ Nat.floor (ξ univ).toReal) ∂finitePoissonLaw r Q < ⊤ := by
    have hmap : (finitePoissonLaw r Q).map (fun ξ : Measure X ↦ ξ univ) =
        (poissonMeasure r).map (Nat.cast : ℕ → ℝ≥0∞) := map_mass_finitePoissonLaw r Q
    have hf : Measurable fun x : ℝ≥0∞ ↦ ENNReal.ofReal (R ^ Nat.floor x.toReal) :=
      (Measurable.of_discrete.comp
        (measurable_nat_floor.comp measurable_id.ennreal_toReal)).ennreal_ofReal
    change ∫⁻ ξ, (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (R ^ Nat.floor x.toReal)) (ξ univ)
      ∂finitePoissonLaw r Q < ⊤
    rw [← MeasureTheory.lintegral_map hf (Measure.measurable_coe MeasurableSet.univ),
      hmap, MeasureTheory.lintegral_map hf Measurable.of_discrete]
    have hnat : (fun k : ℕ ↦ ENNReal.ofReal (R ^ Nat.floor (k : ℝ≥0∞).toReal)) =
        fun k : ℕ ↦ ENNReal.ofReal (R ^ k) := by
      ext k; simp
    rw [hnat, lintegral_ofReal_poissonMeasure (fun k ↦ pow_nonneg hR k) r
      (hasSum_pow_poissonMeasure r R)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hm_pow.aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, Real.norm_of_nonneg (pow_nonneg hR _), ← ofReal_norm] using hbound

lemma integrable_pow_mass_loopPointLaw {V : Type*} [Finite V] (G : SimpleGraph V)
    (t u : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun ξ : Measure (MarkPoint G) ↦ R ^ Nat.floor (ξ univ).toReal)
      (loopPointLaw G t u) := by
  by_cases hμ : baseIntensity G t u = 0
  · rw [loopPointLaw_def, hμ, Measure.finitePoissonLawOf_zero]
    have hm : Measurable fun ξ : Measure (MarkPoint G) ↦ R ^ Nat.floor (ξ univ).toReal :=
      Measurable.of_discrete.comp
        (measurable_nat_floor.comp (Measure.measurable_coe MeasurableSet.univ).ennreal_toReal)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_dirac' _ hm.eNorm]
    exact eNorm_lt_top
  · rw [loopPointLaw_def, Measure.finitePoissonLawOf_def]
    have : NeZero (baseIntensity G t u) := ⟨hμ⟩
    exact integrable_pow_mass_finitePoissonLaw _ _ hR

lemma integrable_of_bound_pow_mass_loopPointLaw {V : Type*} [Finite V] (G : SimpleGraph V)
    (t u C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) {f : Measure (MarkPoint G) → ℝ}
    (hf : Measurable f)
    (hbound : ∀ᵐ ξ ∂loopPointLaw G t u, |f ξ| ≤ C * R ^ Nat.floor (ξ univ).toReal) :
    Integrable f (loopPointLaw G t u) := by
  refine ((integrable_pow_mass_loopPointLaw G t u hR).const_mul C).mono
    hf.aestronglyMeasurable ?_
  filter_upwards [hbound] with ξ hξ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (pow_nonneg hR _))]
  exact hξ

lemma integrable_pow_measLoopCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (θ t u : ℝ) (hθ : 0 ≤ θ) :
    Integrable (fun ξ ↦ θ ^ measLoopCount G ξ) (loopPointLaw G t u) := by
  have hm_fn : Measurable fun ξ : Measure (MarkPoint G) ↦ θ ^ measLoopCount G ξ :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp (measurable_measLoopCount G)
  by_cases hμ : baseIntensity G t u = 0
  · rw [loopPointLaw_def, hμ, Measure.finitePoissonLawOf_zero]
    exact integrable_dirac' hm_fn.stronglyMeasurable eNorm_lt_top
  · let R := max 1 θ
    have hR : 0 ≤ R := le_trans zero_le_one (le_max_left 1 θ)
    let C := max 1 (θ ^ Fintype.card V)
    have hC : 0 ≤ C := le_trans zero_le_one (le_max_left 1 _)
    refine integrable_of_bound_pow_mass_loopPointLaw G t u C R hC hR hm_fn ?_
    have hfin : ∀ᵐ ξ ∂loopPointLaw G t u, IsFiniteMeasure ξ := by
      rw [loopPointLaw_def, Measure.finitePoissonLawOf_def]
      exact ae_isFiniteMeasure_finitePoissonLaw _ _
    filter_upwards [hfin] with ξ hfin_ξ
    have hle := measLoopCount_le_card_add_floor G hfin_ξ.measure_univ_lt_top.ne
    rw [abs_of_nonneg (pow_nonneg hθ _)]
    have hRF : R ^ Fintype.card V ≤ max 1 (θ ^ Fintype.card V) := by
      rcases le_total θ 1 with h1 | h1
      · rw [show R = 1 from max_eq_left h1, one_pow]
        exact le_max_left _ _
      · rw [show R = θ from max_eq_right h1]
        exact le_max_right _ _
    calc θ ^ measLoopCount G ξ
        ≤ R ^ measLoopCount G ξ := pow_le_pow_left₀ hθ (le_max_right 1 θ) _
      _ ≤ R ^ (Fintype.card V + Nat.floor (ξ univ).toReal) :=
          pow_le_pow_right₀ (le_max_left 1 θ) hle
      _ = R ^ Fintype.card V * R ^ Nat.floor (ξ univ).toReal := pow_add R _ _
      _ ≤ max 1 (θ ^ Fintype.card V) * R ^ Nat.floor (ξ univ).toReal :=
          mul_le_mul_of_nonneg_right hRF (pow_nonneg hR _)

lemma integrable_measLoopCount {V : Type*} [Fintype V] (G : SimpleGraph V) (t u : ℝ) :
    Integrable (fun ξ ↦ (measLoopCount G ξ : ℝ)) (loopPointLaw G t u) := by
  have hm_fn : Measurable fun ξ : Measure (MarkPoint G) ↦ (measLoopCount G ξ : ℝ) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp (measurable_measLoopCount G)
  by_cases hμ : baseIntensity G t u = 0
  · rw [loopPointLaw_def, hμ, Measure.finitePoissonLawOf_zero]
    exact integrable_dirac' hm_fn.stronglyMeasurable eNorm_lt_top
  · refine integrable_of_bound_pow_mass_loopPointLaw G t u (Fintype.card V + 1) 2
      (by positivity) (by norm_num) hm_fn ?_
    have hfin : ∀ᵐ ξ ∂loopPointLaw G t u, IsFiniteMeasure ξ := by
      rw [loopPointLaw_def, Measure.finitePoissonLawOf_def]
      exact ae_isFiniteMeasure_finitePoissonLaw _ _
    filter_upwards [hfin] with ξ hfin_ξ
    have hle := measLoopCount_le_card_add_floor G hfin_ξ.measure_univ_lt_top.ne
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hnat :
        (measLoopCount G ξ : ℝ) ≤ (Fintype.card V : ℝ) + (Nat.floor (ξ univ).toReal : ℝ) := by
      exact_mod_cast hle
    have hk2 : (Nat.floor (ξ univ).toReal : ℝ) ≤ (2 : ℝ) ^ Nat.floor (ξ univ).toReal := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.floor (ξ univ).toReal := by
      exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
    nlinarith

/-! ### 4. Partition function `Z_G(θ, t, u)` and weighted loop probability `P^G_{θ,t,u}` -/

/-- Partition function `Z_G(θ, t, u) := ∫ θ^{λ(ω)} ρ^G_{t,u}(dω)`. -/
noncomputable def partitionFun {V : Type*} [Fintype V] (G : SimpleGraph V) (θ t u : ℝ) : ℝ :=
  ∫ ξ, θ ^ measLoopCount G ξ ∂loopPointLaw G t u

lemma partitionFun_def {V : Type*} [Fintype V] (G : SimpleGraph V) (θ t u : ℝ) :
    partitionFun G θ t u = ∫ ξ, θ ^ measLoopCount G ξ ∂loopPointLaw G t u := (rfl)

lemma partitionFun_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) (t u : ℝ) :
    0 < partitionFun G θ t u := by
  rw [partitionFun_def]
  have hint := integrable_pow_measLoopCount G θ t u hθ.le
  rw [integral_pos_iff_support_of_nonneg (fun ξ ↦ pow_nonneg hθ.le _) hint]
  have hsupp : Function.support (fun ξ : Measure (MarkPoint G) ↦ θ ^ measLoopCount G ξ) =
      Set.univ := by
    ext ξ
    simp [(pow_pos hθ _).ne']
  rw [hsupp]
  simp

lemma partitionFun_zero_time {V : Type*} [Fintype V] (G : SimpleGraph V) (θ u : ℝ) :
    partitionFun G θ 0 u = θ ^ Fintype.card V := by
  rw [partitionFun_def, loopPointLaw_zero_time]
  have hm : StronglyMeasurable fun ξ : Measure (MarkPoint G) ↦ θ ^ measLoopCount G ξ :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp
      (measurable_measLoopCount G)).stronglyMeasurable
  rw [integral_dirac' (fun ξ : Measure (MarkPoint G) ↦ θ ^ measLoopCount G ξ) 0 hm]
  have h0 : (0 : Measure (MarkPoint G)) = (TimedConfig.empty G).toMeasure := by
    have hem : (TimedConfig.empty G).toFinset = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun z hz ↦ by simp [mem_toFinset_iff] at hz
    rw [TimedConfig.toMeasure_def, hem]
    simp
  rw [h0, measLoopCount_toMeasure, loopCount_empty, Nat.card_eq_fintype_card]

@[simp]
lemma partitionFun_one {V : Type*} [Fintype V] (G : SimpleGraph V) (t u : ℝ) :
    partitionFun G 1 t u = 1 := by
  simp [partitionFun_def]

lemma le_partitionFun_of_one_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {θ t u : ℝ} (hθ : 1 ≤ θ) (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    θ ≤ partitionFun G θ t u := by
  rw [partitionFun_def]
  have hle : ∀ᵐ ξ ∂loopPointLaw G t u, θ ≤ θ ^ measLoopCount G ξ := by
    filter_upwards [ae_exists_toMeasure_loopPointLaw G ht hu0 hu1] with ξ hξ
    rcases hξ with ⟨ω, rfl⟩
    rw [measLoopCount_toMeasure]
    calc θ = θ ^ 1 := (pow_one θ).symm
      _ ≤ θ ^ loopCount ω := pow_le_pow_right₀ hθ (loopCount_pos ω)
  calc θ = ∫ _ξ, θ ∂loopPointLaw G t u := by simp
    _ ≤ ∫ ξ, θ ^ measLoopCount G ξ ∂loopPointLaw G t u :=
        integral_mono_ae (integrable_const θ)
          (integrable_pow_measLoopCount G θ t u (zero_le_one.trans hθ)) hle

lemma partitionFun_le_of_le_one {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {θ t u : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    partitionFun G θ t u ≤ θ := by
  rw [partitionFun_def]
  have hle : ∀ᵐ ξ ∂loopPointLaw G t u, θ ^ measLoopCount G ξ ≤ θ := by
    filter_upwards [ae_exists_toMeasure_loopPointLaw G ht hu0 hu1] with ξ hξ
    rcases hξ with ⟨ω, rfl⟩
    rw [measLoopCount_toMeasure]
    calc θ ^ loopCount ω ≤ θ ^ 1 :=
        pow_le_pow_of_le_one hθ0.le hθ1 (loopCount_pos ω)
      _ = θ := pow_one θ
  calc ∫ ξ, θ ^ measLoopCount G ξ ∂loopPointLaw G t u
      ≤ ∫ _ξ, θ ∂loopPointLaw G t u :=
        integral_mono_ae (integrable_pow_measLoopCount G θ t u hθ0.le)
          (integrable_const θ) hle
    _ = θ := by simp

/-- Weighted random loop probability measure `P^G_{θ,t,u}`. -/
noncomputable def weightedLoopMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (θ t u : ℝ) : Measure (Measure (MarkPoint G)) :=
  (loopPointLaw G t u).withDensity fun ξ ↦
    ENNReal.ofReal (θ ^ measLoopCount G ξ / partitionFun G θ t u)

lemma weightedLoopMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V) (θ t u : ℝ) :
    weightedLoopMeasure G θ t u = (loopPointLaw G t u).withDensity fun ξ ↦
      ENNReal.ofReal (θ ^ measLoopCount G ξ / partitionFun G θ t u) := (rfl)

lemma isProbabilityMeasure_weightedLoopMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) (t u : ℝ) :
    IsProbabilityMeasure (weightedLoopMeasure G θ t u) := by
  refine ⟨?_⟩
  rw [weightedLoopMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZ : 0 < partitionFun G θ t u := partitionFun_pos G hθ t u
  have hint : Integrable (fun ξ ↦ θ ^ measLoopCount G ξ / partitionFun G θ t u)
      (loopPointLaw G t u) :=
    (integrable_pow_measLoopCount G θ t u hθ.le).div_const _
  have hnn : ∀ ξ, 0 ≤ θ ^ measLoopCount G ξ / partitionFun G θ t u := fun ξ ↦
    div_nonneg (pow_nonneg hθ.le _) hZ.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    integral_div, ← partitionFun_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- Weighted random loop probability `P^G_{θ,t,u}(A)`. -/
noncomputable def weightedLoopProb {V : Type*} [Fintype V] (G : SimpleGraph V)
    (θ t u : ℝ) (A : Set (Measure (MarkPoint G))) : ℝ :=
  (weightedLoopMeasure G θ t u).real A

/-- Weighted random loop expectation `E^G_{θ,t,u}[f]`. -/
noncomputable def weightedLoopExp {V : Type*} [Fintype V] (G : SimpleGraph V)
    (θ t u : ℝ) (f : Measure (MarkPoint G) → ℝ) : ℝ :=
  ∫ ξ, f ξ ∂weightedLoopMeasure G θ t u

/-- Macroscopic-loop event `A_η` as a measurable set of point measures on `MarkPoint G`. -/
def macroLoopEvent {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ) :
    Set (Measure (MarkPoint G)) :=
  {ξ | measMacroInd G η ξ = 1}

lemma measurableSet_macroLoopEvent {V : Type*} [Fintype V] (G : SimpleGraph V) (η : ℝ) :
    MeasurableSet (macroLoopEvent G η) :=
  (measurableSet_singleton 1).preimage (measurable_measMacroInd G η)

lemma mem_macroLoopEvent_toMeasure_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (ω : TimedConfig G) (η : ℝ) :
    ω.toMeasure ∈ macroLoopEvent G η ↔ isMacroLoop ω η := by
  classical
  simp [macroLoopEvent]

lemma weightedLoopExp_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) (t u : ℝ) (f : Measure (MarkPoint G) → ℝ) :
    weightedLoopExp G θ t u f =
      (∫ ξ, θ ^ measLoopCount G ξ * f ξ ∂loopPointLaw G t u) / partitionFun G θ t u := by
  rw [weightedLoopExp, weightedLoopMeasure_def]
  have hm : Measurable fun ξ ↦ ENNReal.ofReal (θ ^ measLoopCount G ξ / partitionFun G θ t u) :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ θ ^ k)).comp
      (measurable_measLoopCount G)).div_const _ |>.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hθ.le _) (partitionFun_pos G hθ t u).le),
    smul_eq_mul, show ∀ ξ, θ ^ measLoopCount G ξ / partitionFun G θ t u * f ξ =
      (partitionFun G θ t u)⁻¹ * (θ ^ measLoopCount G ξ * f ξ) by intro ξ; ring,
    integral_const_mul, inv_mul_eq_div]

lemma weightedLoopProb_macroLoopEvent {V : Type*} [Fintype V] (G : SimpleGraph V)
    {θ : ℝ} (hθ : 0 < θ) (t u η : ℝ) :
    weightedLoopProb G θ t u (macroLoopEvent G η) =
      (∫ ξ, θ ^ measLoopCount G ξ * measMacroInd G η ξ ∂loopPointLaw G t u) /
        partitionFun G θ t u := by
  have hind : (macroLoopEvent G η).indicator (1 : Measure (MarkPoint G) → ℝ) =
      measMacroInd G η := by
    ext ξ
    dsimp only [macroLoopEvent, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      measMacroInd]
    split_ifs <;> simp_all
  rw [weightedLoopProb, ← integral_indicator_one (measurableSet_macroLoopEvent G η), hind]
  exact weightedLoopExp_eq G hθ t u (measMacroInd G η)

end

end Papers.arxiv_2604_20514

