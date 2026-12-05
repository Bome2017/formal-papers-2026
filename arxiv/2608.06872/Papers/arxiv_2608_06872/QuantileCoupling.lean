module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Charikar, Prasanna Ramakrishnan,
   Kangning Wang, "Pessimal Elections for Approximately Dominating Sets", arXiv:2608.06872 (v1),
   https://arxiv.org/abs/2608.06872v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.OneSidedSupremum
public import PaperLib.Probability.Concentration.KmtEmpiricalBridge
public import Papers.arxiv_2608_06872.MaximalLottery

import Mathlib.Data.Finset.Sort
import Mathlib.Probability.Independence.Integration

/-!
# Voter-Order Quantile Coupling and Empirical Simplex Deviation Bound

This helper module couples `t` i.i.d. draws from a `Convexity.StdSimplex ℝ C` distribution `D` on
each voter's strict preference order `<_v` to uniform `[0, 1]` random variables `U` via the
step-quantile transform, and transfers the KMT empirical-bridge `L¹` bound together with the exact
expected one-sided Brownian bridge supremum `√(π / 8)` to establish an empirical simplex
approximation error bound used in the proof of Theorem 5.1 of
Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang,
*Pessimal Elections for Approximately Dominating Sets* (`arXiv:2608.06872v1`).

## Main declarations

- `Papers.arxiv_2608_06872.empiricalSimplex`,
  `Papers.arxiv_2608_06872.empiricalSimplex_support_card_le`,
  `Papers.arxiv_2608_06872.expectedVoteFraction_empiricalSimplex`,
  `Papers.arxiv_2608_06872.voterMaxDeviation_bound`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06872

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u v

private def voterOrdVal {C : Type u} [Fintype C]
    (ord : LinearOrder C) (j : Fin (Fintype.card C)) : C :=
  let _ : LinearOrder C := ord
  Fintype.orderIsoFinOfCardEq C rfl j

private def voterOrdRank {C : Type u} [Fintype C]
    (ord : LinearOrder C) (c : C) : Fin (Fintype.card C) :=
  let _ : LinearOrder C := ord
  (Fintype.orderIsoFinOfCardEq C rfl).symm c

private def voterCumWeight {C : Type u} [Fintype C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) (r : ℕ) : ℝ :=
  let _ : LinearOrder C := ord
  let e := Fintype.orderIsoFinOfCardEq C rfl
  ∑ j : Fin (Fintype.card C), if (j : ℕ) < r then D.weights (e j) else 0

private lemma voterCumWeight_zero {C : Type u} [Fintype C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) :
    voterCumWeight D ord 0 = 0 := by
  simp [voterCumWeight]

private lemma voterCumWeight_card_le {C : Type u} [Fintype C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) {r : ℕ} (hr : Fintype.card C ≤ r) :
    voterCumWeight D ord r = 1 := by
  let _ : LinearOrder C := ord
  let e := Fintype.orderIsoFinOfCardEq C rfl
  change (∑ j : Fin (Fintype.card C), if (j : ℕ) < r then D.weights (e j) else 0) = 1
  have hsum :
      (∑ j : Fin (Fintype.card C), if (j : ℕ) < r then D.weights (e j) else 0) =
        ∑ j : Fin (Fintype.card C), D.weights (e j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hj : (j : ℕ) < r := lt_of_lt_of_le j.2 hr
      simp [hj]
  rw [hsum, Fintype.sum_equiv e.toEquiv (fun j ↦ D.weights (e j)) D.weights (fun _ ↦ rfl),
    D.total_of_fintype]

private lemma monotone_voterCumWeight {C : Type u} [Fintype C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) :
    Monotone (voterCumWeight D ord) := fun a b hr ↦ by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj1 : (j : ℕ) < a
  · have hj2 : (j : ℕ) < b := lt_of_lt_of_le hj1 hr
    simp [hj1, hj2]
  · simp only [hj1, ↓reduceIte]
    split_ifs
    · exact D.weights_nonneg _
    · exact le_rfl

private lemma voterCumWeight_nonneg {C : Type u} [Fintype C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) (r : ℕ) :
    0 ≤ voterCumWeight D ord r :=
  (voterCumWeight_zero D ord).symm.trans_le (monotone_voterCumWeight D ord (Nat.zero_le r))

private lemma voterCumWeight_le_one {C : Type u} [Fintype C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) (r : ℕ) :
    voterCumWeight D ord r ≤ 1 := by
  rcases le_or_gt (Fintype.card C) r with hr | hr
  · exact (voterCumWeight_card_le D ord hr).le
  · exact (monotone_voterCumWeight D ord hr.le).trans_eq (voterCumWeight_card_le D ord le_rfl)

private lemma voterCumWeight_succ {C : Type u} [Fintype C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) (j : Fin (Fintype.card C)) :
    voterCumWeight D ord (j.1 + 1) - voterCumWeight D ord j.1 =
      D.weights (voterOrdVal ord j) := by
  let _ : LinearOrder C := ord
  let e := Fintype.orderIsoFinOfCardEq C rfl
  change
    (∑ i : Fin (Fintype.card C), if (i : ℕ) < j.1 + 1 then D.weights (e i) else 0) -
      (∑ i : Fin (Fintype.card C), if (i : ℕ) < j.1 then D.weights (e i) else 0) =
    D.weights (e j)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : (i : ℕ) ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hlt : (i : ℕ) < j.1
    · have hlt1 : (i : ℕ) < j.1 + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1]
    · have hlt1 : ¬ (i : ℕ) < j.1 + 1 := by omega
      simp [hlt, hlt1]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private def voterPrefCdf {C : Type u} {V : Type v} [Fintype C]
    (E : Election C V) (D : Convexity.StdSimplex ℝ C) (v : V) (c : C) : ℝ := by
  classical exact ∑ b : C, if E.Prefers v c b then D.weights b else 0

private lemma voterPrefCdf_eq_cumWeight {C : Type u} {V : Type v} [Fintype C]
    (E : Election C V) (D : Convexity.StdSimplex ℝ C) (v : V) (c : C) :
    voterPrefCdf E D v c =
      voterCumWeight D (E.pref v) (voterOrdRank (E.pref v) c).1 := by
  classical
  let _ : LinearOrder C := E.pref v
  let e := Fintype.orderIsoFinOfCardEq C rfl
  rw [voterPrefCdf, voterCumWeight,
    ← Equiv.sum_comp e.toEquiv (fun b ↦ if E.Prefers v c b then D.weights b else 0)]
  change (∑ j : Fin (Fintype.card C), if E.Prefers v c (e j) then D.weights (e j) else 0) =
    ∑ j : Fin (Fintype.card C), if (j : ℕ) < (e.symm c).1 then D.weights (e j) else 0
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : E.Prefers v c (e j) ↔ (j : ℕ) < (e.symm c).1 := by
    change e j < c ↔ (j : ℕ) < (e.symm c).1
    calc e j < c
        ↔ e j < e (e.symm c) := by rw [e.apply_symm_apply]
      _ ↔ j < e.symm c := e.lt_iff_lt
      _ ↔ (j : ℕ) < (e.symm c).1 := Fin.lt_def
  simp only [hiff]

private lemma expectedVoteFraction_eq_avg_voterPrefCdf {C : Type u} {V : Type v}
    [Fintype C] [Fintype V]
    (E : Election C V) (D : Convexity.StdSimplex ℝ C) (a : C) :
    E.expectedVoteFraction D a = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, voterPrefCdf E D v a := by
  classical
  rw [Election.expectedVoteFraction_def]
  simp only [Election.voteFraction_def, Election.prefCount_def, Finset.card_filter, Nat.cast_sum,
    div_eq_inv_mul, voterPrefCdf]
  calc ∑ b : C, D.weights b * ((Fintype.card V : ℝ)⁻¹ *
          ∑ v : V, ((if E.Prefers v a b then 1 else 0 : ℕ) : ℝ))
      = (Fintype.card V : ℝ)⁻¹ * ∑ b : C, ∑ v : V,
          D.weights b * ((if E.Prefers v a b then 1 else 0 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← mul_assoc, mul_comm (D.weights b) _, mul_assoc, ← Finset.mul_sum]
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ b : C,
          D.weights b * ((if E.Prefers v a b then 1 else 0 : ℕ) : ℝ) := by
        rw [Finset.sum_comm]
    _ = (Fintype.card V : ℝ)⁻¹ *
          ∑ v : V, ∑ b : C, if E.Prefers v a b then D.weights b else 0 := by
        refine congrArg ((Fintype.card V : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun v _ ↦
          Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp)

private def voterQuantile {C : Type u} [Fintype C] [Nonempty C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) (u : ℝ) : C := by
  classical
  let _ : LinearOrder C := ord
  let e := Fintype.orderIsoFinOfCardEq C rfl
  let S : Finset (Fin (Fintype.card C)) :=
    Finset.univ.filter fun j : Fin (Fintype.card C) ↦ u ≤ voterCumWeight D ord (j.1 + 1)
  exact if hS : S.Nonempty then e (S.min' hS) else e ⟨0, Fintype.card_pos⟩

private lemma voterQuantile_eq_iff_mem_Ioc {C : Type u} [Fintype C] [Nonempty C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (j : Fin (Fintype.card C)) :
    voterQuantile D ord u = voterOrdVal ord j ↔
      u ∈ Ioc (voterCumWeight D ord j.1) (voterCumWeight D ord (j.1 + 1)) := by
  classical
  let _ : LinearOrder C := ord
  let m := Fintype.card C
  let e := Fintype.orderIsoFinOfCardEq C rfl
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ u ≤ voterCumWeight D ord (i.1 + 1)
  have hS : S.Nonempty := by
    let jLast : Fin m := ⟨m - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
    refine ⟨jLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hcard : m ≤ jLast.1 + 1 := by
      dsimp [jLast]
      have hm : 0 < m := Fintype.card_pos
      omega
    rw [voterCumWeight_card_le D ord hcard]
    exact hu.2
  let j₀ : Fin m := S.min' hS
  have hj₀_mem : u ≤ voterCumWeight D ord (j₀.1 + 1) := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hj₀_gt : voterCumWeight D ord j₀.1 < u := by
    rcases Nat.eq_zero_or_pos j₀.1 with h0 | hpos
    · rw [h0, voterCumWeight_zero]
      exact hu.1
    · let j' : Fin m := ⟨j₀.1 - 1, by omega⟩
      have hj'lt : j' < j₀ := Fin.lt_def.mpr (by dsimp [j']; omega)
      have hj'not : j' ∉ S := fun h ↦ absurd (S.min'_le j' h) (not_le_of_gt hj'lt)
      have hnotle : ¬ u ≤ voterCumWeight D ord (j'.1 + 1) := fun hle ↦
        hj'not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hj'_eq : j'.1 + 1 = j₀.1 := by dsimp [j']; omega
      rw [hj'_eq] at hnotle
      exact lt_of_not_ge hnotle
  have hval : voterQuantile D ord u = e j₀ := by
    dsimp [voterQuantile]
    split_ifs with h
    · rfl
    · exact absurd hS h
  change voterQuantile D ord u = e j ↔ _
  rw [hval, e.injective.eq_iff]
  constructor
  · rintro rfl
    exact ⟨hj₀_gt, hj₀_mem⟩
  · rintro ⟨hgt, hle⟩
    rcases lt_trichotomy j₀ j with hlt | rfl | hgt'
    · have hle_cum : voterCumWeight D ord (j₀.1 + 1) ≤ voterCumWeight D ord j.1 :=
        monotone_voterCumWeight D ord (Fin.lt_def.mp hlt)
      linarith
    · rfl
    · have hle_cum : voterCumWeight D ord (j.1 + 1) ≤ voterCumWeight D ord j₀.1 :=
        monotone_voterCumWeight D ord (Fin.lt_def.mp hgt')
      linarith

private lemma voterQuantile_lt_iff {C : Type u} [Fintype C] [Nonempty C]
    {V : Type v} (E : Election C V) (D : Convexity.StdSimplex ℝ C) (v : V)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (c : C) :
    E.Prefers v c (voterQuantile D (E.pref v) u) ↔ u ≤ voterPrefCdf E D v c := by
  let _ : LinearOrder C := E.pref v
  let e := Fintype.orderIsoFinOfCardEq C rfl
  let S : Finset (Fin (Fintype.card C)) :=
    Finset.univ.filter fun i : Fin (Fintype.card C) ↦ u ≤ voterCumWeight D (E.pref v) (i.1 + 1)
  have hS : S.Nonempty := by
    let jLast : Fin (Fintype.card C) :=
      ⟨Fintype.card C - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
    refine ⟨jLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hcard : Fintype.card C ≤ jLast.1 + 1 := by
      have hm : 0 < Fintype.card C := Fintype.card_pos
      dsimp [jLast]; omega
    rw [voterCumWeight_card_le D (E.pref v) hcard]
    exact hu.2
  let j₀ : Fin (Fintype.card C) := S.min' hS
  have hj₀_eq : voterQuantile D (E.pref v) u = e j₀ := by
    dsimp [voterQuantile]
    split_ifs with h
    · rfl
    · exact absurd hS h
  have hj₀_mem := (voterQuantile_eq_iff_mem_Ioc D (E.pref v) hu j₀).mp hj₀_eq
  rw [hj₀_eq, voterPrefCdf_eq_cumWeight E D v c]
  change E.Prefers v c (e j₀) ↔ u ≤ voterCumWeight D (E.pref v) (e.symm c).1
  have hpref : E.Prefers v c (e j₀) ↔ j₀ < e.symm c := by
    change e j₀ < c ↔ j₀ < e.symm c
    calc e j₀ < c
        ↔ e j₀ < e (e.symm c) := by rw [e.apply_symm_apply]
      _ ↔ j₀ < e.symm c := e.lt_iff_lt
  rw [hpref]
  constructor
  · intro hlt
    exact hj₀_mem.2.trans (monotone_voterCumWeight D (E.pref v) (Fin.lt_def.mp hlt))
  · intro hle
    by_contra hnot
    rw [not_lt] at hnot
    have hmon : voterCumWeight D (E.pref v) (e.symm c).1 ≤ voterCumWeight D (E.pref v) j₀.1 :=
      monotone_voterCumWeight D (E.pref v) (Fin.le_def.mp hnot)
    linarith [hj₀_mem.1]

private lemma measurable_voterQuantile {C : Type u} [Fintype C] [Nonempty C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) :
    @Measurable ℝ C inferInstance ⊤ (voterQuantile D ord) := by
  classical
  let _ : MeasurableSpace C := ⊤
  let _ : LinearOrder C := ord
  let m := Fintype.card C
  let e := Fintype.orderIsoFinOfCardEq C rfl
  have hpre : ∀ c : C, MeasurableSet ((voterQuantile D ord) ⁻¹' {c}) := fun c ↦ by
    let j := e.symm c
    have hS_ne : ∀ u : ℝ,
        (Finset.univ.filter fun i : Fin m ↦ u ≤ voterCumWeight D ord (i.1 + 1)).Nonempty ↔
          u ≤ 1 := fun u ↦ by
      constructor
      · rintro ⟨i, hi⟩
        exact (Finset.mem_filter.mp hi).2.trans (voterCumWeight_le_one D ord _)
      · intro hu1
        let jLast : Fin m := ⟨m - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
        refine ⟨jLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hcard : m ≤ jLast.1 + 1 := by
          have hm : 0 < m := Fintype.card_pos
          dsimp [jLast]; omega
        rwa [voterCumWeight_card_le D ord hcard]
    have hset :
        (voterQuantile D ord) ⁻¹' {c} =
          ({u : ℝ | u ≤ 1} ∩ {u : ℝ | u ≤ voterCumWeight D ord (j.1 + 1)} ∩
            ⋂ (i : Fin m) (_ : i < j), {u : ℝ | voterCumWeight D ord (i.1 + 1) < u}) ∪
          (if j = ⟨0, Fintype.card_pos⟩ then {u : ℝ | 1 < u} else ∅) := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
        mem_ofPred_eq]
      by_cases hu1 : u ≤ 1
      · have hne := (hS_ne u).mpr hu1
        have hnotgt : ¬ 1 < u := not_lt.mpr hu1
        have hif : u ∈ (if j = ⟨0, Fintype.card_pos⟩ then {u : ℝ | 1 < u} else ∅) ↔ False := by
          split_ifs <;> simp [hnotgt]
        rw [hif, or_false]
        let S : Finset (Fin m) :=
          Finset.univ.filter fun i : Fin m ↦ u ≤ voterCumWeight D ord (i.1 + 1)
        have hval : voterQuantile D ord u = e (S.min' hne) := by
          dsimp [voterQuantile]
          split_ifs with h
          · rfl
          · exact absurd hne h
        rw [hval, ← e.eq_symm_apply]
        constructor
        · intro hmin
          refine ⟨⟨hu1, ?_⟩, fun i hi ↦ ?_⟩
          · dsimp [j]
            rw [← hmin]
            exact (Finset.mem_filter.mp (S.min'_mem hne)).2
          · by_contra hnot
            rw [not_lt] at hnot
            have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            have hle : S.min' hne ≤ i := S.min'_le i hiS
            rw [hmin] at hle
            exact absurd (lt_of_lt_of_le hi hle) (lt_irrefl i)
        · rintro ⟨⟨_, hjle⟩, hlt⟩
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle⟩
          refine le_antisymm (S.min'_le j hjS) ?_
          by_contra hnot
          rw [not_le] at hnot
          exact absurd (S.min'_mem hne) (fun hmem ↦
            absurd (Finset.mem_filter.mp hmem).2 (not_le_of_gt (hlt _ hnot)))
      · have hnot_ne :
            ¬ (Finset.univ.filter fun i : Fin m ↦ u ≤ voterCumWeight D ord (i.1 + 1)).Nonempty :=
          mt (hS_ne u).mp hu1
        have hval : voterQuantile D ord u = e ⟨0, Fintype.card_pos⟩ := by
          dsimp [voterQuantile]
          split_ifs with h
          · exact absurd h hnot_ne
          · rfl
        have h1lt : 1 < u := lt_of_not_ge hu1
        rw [hval, ← e.eq_symm_apply, show (⟨0, Fintype.card_pos⟩ : Fin m) = j ↔
            j = ⟨0, Fintype.card_pos⟩ from eq_comm]
        split_ifs with hj0
        · simp [hu1, h1lt, hj0]
        · simpa [hu1] using hj0
    rw [hset]
    refine MeasurableSet.union ?_ ?_
    · refine ((measurableSet_Iic.inter measurableSet_Iic).inter ?_)
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_Ioi
    · split_ifs
      · exact measurableSet_Ioi
      · exact MeasurableSet.empty
  intro s _
  rw [show (voterQuantile D ord) ⁻¹' s = ⋃ c ∈ s, (voterQuantile D ord) ⁻¹' {c} by
    ext u; simp]
  exact MeasurableSet.biUnion s.to_countable fun c _ ↦ hpre c

private lemma ae_uniformUnit_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℝ} (hU : ∀ k, HasLaw (U k) uniformUnitMeasure P) :
    ∀ᵐ ω ∂P, ∀ k, U k ω ∈ Ioc (0 : ℝ) 1 := by
  refine ae_all_iff.mpr fun k ↦ ?_
  rw [ae_iff, (hU k).measure_eq (p := fun x : ℝ ↦ x ∉ Ioc (0 : ℝ) 1) measurableSet_Ioc.compl,
    show {x : ℝ | x ∉ Ioc (0 : ℝ) 1} = (Ioc (0 : ℝ) 1)ᶜ from rfl,
    uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl]
  refine measure_mono_null (fun x ⟨hx_not, hx0, hx1⟩ ↦ ?_)
    ((Set.toFinite ({0} : Set ℝ)).measure_zero volume)
  rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hx_not
  rcases hx_not with hle | hgt
  · exact le_antisymm hle hx0
  · exact False.elim (not_le_of_gt hgt hx1)

private lemma uniformUnitMeasure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformUnitMeasure.real (Ioc a b) = b - a := by
  have hsub : Ioc a b ⊆ Icc (0 : ℝ) 1 := fun x ⟨hx1, hx2⟩ ↦ ⟨ha.trans hx1.le, hx2.trans hb⟩
  rw [measureReal_def, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr hsub, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_indicator_voterQuantile_eq_weight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : ℕ → Ω → ℝ} (hU : ∀ k, HasLaw (U k) uniformUnitMeasure P)
    {C : Type u} [Fintype C] [Nonempty C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) (k : ℕ) (b : C) :
    ∫ ω, (if voterQuantile D ord (U k ω) = b then (1 : ℝ) else 0) ∂P = D.weights b := by
  let _ : LinearOrder C := ord
  let e := Fintype.orderIsoFinOfCardEq C rfl
  let j := e.symm b
  have hjb : e j = b := e.apply_symm_apply b
  let I : Set ℝ := Ioc (voterCumWeight D ord j.1) (voterCumWeight D ord (j.1 + 1))
  have hae :
      (fun ω ↦ if voterQuantile D ord (U k ω) = b then (1 : ℝ) else 0) =ᵐ[P]
        fun ω ↦ I.indicator (fun _ ↦ (1 : ℝ)) (U k ω) := by
    filter_upwards [ae_uniformUnit_Ioc hU] with ω hω
    have hiff : voterQuantile D ord (U k ω) = b ↔ U k ω ∈ I := by
      rw [← hjb]
      exact voterQuantile_eq_iff_mem_Ioc D ord (hω k) j
    by_cases hmem : U k ω ∈ I
    · have hq : voterQuantile D ord (U k ω) = b := hiff.mpr hmem
      simp [hq, hmem]
    · have hq : voterQuantile D ord (U k ω) ≠ b := fun h ↦ hmem (hiff.mp h)
      simp [hq, hmem]
  rw [integral_congr_ae hae,
    show (fun ω ↦ I.indicator (fun _ ↦ (1 : ℝ)) (U k ω)) =
        I.indicator (fun _ ↦ (1 : ℝ)) ∘ U k from rfl,
    (hU k).integral_comp (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable,
    integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one,
    uniformUnitMeasure_real_Ioc (voterCumWeight_nonneg D ord j.1)
      (monotone_voterCumWeight D ord (Nat.le_succ j.1)) (voterCumWeight_le_one D ord (j.1 + 1)),
    voterCumWeight_succ, show voterOrdVal ord j = e j from rfl, hjb]

private lemma integral_prod_voterQuantile_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_law : ∀ k, HasLaw (U k) uniformUnitMeasure P)
    {C : Type u} [Fintype C] [Nonempty C]
    (D : Convexity.StdSimplex ℝ C) (ord : LinearOrder C) (t : ℕ)
    (H : (Fin t → C) → ℝ) :
    ∫ ω, H (fun i : Fin t ↦ voterQuantile D ord (U i.1 ω)) ∂P =
      ∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) * H b₀ := by
  classical
  let _ : MeasurableSpace C := ⊤
  let X : Fin t → Ω → C := fun i ω ↦ voterQuantile D ord (U i.1 ω)
  have hX_meas : ∀ i : Fin t, AEMeasurable (X i) P := fun i ↦
    (measurable_voterQuantile D ord).comp_aemeasurable (hU_law i.1).aemeasurable
  have hX_indep : iIndepFun X P :=
    (hU_indep.precomp Fin.val_injective).comp (fun _ ↦ voterQuantile D ord)
      (fun _ ↦ measurable_voterQuantile D ord)
  have hdecomp :
      (fun ω ↦ H (fun i : Fin t ↦ X i ω)) =
        fun ω ↦ ∑ b₀ : Fin t → C,
          H b₀ * ∏ i : Fin t, (if X i ω = b₀ i then (1 : ℝ) else 0) := by
    funext ω
    symm
    rw [Finset.sum_eq_single (fun i : Fin t ↦ X i ω)]
    · simp
    · intro b₀ _ hb₀
      have hex : ∃ i : Fin t, X i ω ≠ b₀ i := by
        by_contra hno
        push Not at hno
        exact hb₀ (funext hno).symm
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : (∏ i : Fin t, if X i ω = b₀ i then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod0, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hint : ∀ b₀ ∈ (Finset.univ : Finset (Fin t → C)),
      Integrable (fun ω ↦ H b₀ * ∏ i : Fin t, if X i ω = b₀ i then (1 : ℝ) else 0) P :=
    fun b₀ _ ↦ by
      refine (integrable_const |H b₀|).mono' ?_ ?_
      · refine aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ ?_)
        let indFn : C → ℝ := fun c ↦ if c = b₀ i then 1 else 0
        exact ((measurable_of_countable indFn).comp_aemeasurable
          (hX_meas i)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul]
        have hprod_le : |∏ i : Fin t, if X i ω = b₀ i then (1 : ℝ) else 0| ≤ 1 := by
          by_cases h : ∀ i : Fin t, X i ω = b₀ i
          · simp [h]
          · push Not at h
            obtain ⟨i₀, hi₀⟩ := h
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), abs_zero]
            norm_num
        nlinarith [abs_nonneg (H b₀)]
  rw [hdecomp, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [integral_const_mul, mul_comm (H b₀) _]
  congr 1
  rw [hX_indep.integral_fun_prod_comp
    (f := fun (i : Fin t) (c : C) ↦ if c = b₀ i then (1 : ℝ) else 0)
    hX_meas fun i ↦ (measurable_of_countable _).aestronglyMeasurable]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact integral_indicator_voterQuantile_eq_weight hU_law D ord i.1 (b₀ i)

/-- Empirical standard-simplex distribution supported on the sample multiset `{b₀ i | i : Fin t}`.
-/
def empiricalSimplex {C : Type u} [Fintype C]
    (t : ℕ) (ht : 0 < t) (b₀ : Fin t → C) : Convexity.StdSimplex ℝ C := by
  classical
  exact
    { weights := Finsupp.equivFunOnFinite.symm fun c : C ↦
        ((Finset.univ.filter fun i : Fin t ↦ b₀ i = c).card : ℝ) / (t : ℝ)
      nonneg := fun c ↦ by
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        positivity
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
        simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
        rw [← Nat.cast_sum, ← Finset.card_biUnion]
        · have hpart : Finset.univ.biUnion (fun c : C ↦ Finset.univ.filter fun i : Fin t ↦
              b₀ i = c) = Finset.univ := by
            ext i
            simp
          rw [hpart, Finset.card_univ, Fintype.card_fin, div_self ht_ne]
        · intro c₁ _ c₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter,
            Finset.mem_univ, true_and]
          intro i rfl h2
          exact hne h2 }

/-- The support of `empiricalSimplex t ht b₀` has cardinality at most `t`. -/
theorem empiricalSimplex_support_card_le {C : Type u} [Fintype C]
    (t : ℕ) (ht : 0 < t) (b₀ : Fin t → C) :
    (empiricalSimplex t ht b₀).weights.support.card ≤ t := by
  classical
  have hsub : (empiricalSimplex t ht b₀).weights.support ⊆ Finset.univ.image b₀ := by
    intro c hc
    rw [Finsupp.mem_support_iff] at hc
    change ((Finset.univ.filter fun i : Fin t ↦ b₀ i = c).card : ℝ) / (t : ℝ) ≠ 0 at hc
    have hcard : (Finset.univ.filter fun i : Fin t ↦ b₀ i = c).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      simp [hemp] at hc
    obtain ⟨i, hi⟩ := hcard
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_fin t))

/-- Expected vote fraction against `empiricalSimplex t ht b₀` equals the sample average over
`i : Fin t`. -/
theorem expectedVoteFraction_empiricalSimplex {C : Type u} {V : Type v}
    [Fintype C] [Fintype V] (E : Election C V) (t : ℕ) (ht : 0 < t) (b₀ : Fin t → C) (a : C) :
    E.expectedVoteFraction (empiricalSimplex t ht b₀) a =
      (t : ℝ)⁻¹ * ∑ i : Fin t, E.voteFraction a (b₀ i) := by
  classical
  rw [Election.expectedVoteFraction_def]
  change (∑ c : C,
      (((Finset.univ.filter fun i : Fin t ↦ b₀ i = c).card : ℝ) / (t : ℝ)) *
        E.voteFraction a c) =
    (t : ℝ)⁻¹ * ∑ i : Fin t, E.voteFraction a (b₀ i)
  have hfiber :
      (∑ i : Fin t, E.voteFraction a (b₀ i)) =
        ∑ c : C, ((Finset.univ.filter fun i : Fin t ↦ b₀ i = c).card : ℝ) *
          E.voteFraction a c := by
    rw [← Finset.sum_fiberwise Finset.univ b₀ (fun i ↦ E.voteFraction a (b₀ i))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hconst :
        (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ b₀ i = c), E.voteFraction a (b₀ i)) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin t ↦ b₀ i = c), E.voteFraction a c :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Probabilistic existence of a `t`-sample empirical approximation via KMT + one-sided Brownian
bridge supremum**: for any KMT empirical-bridge `L¹` coupling `(U, W)` and sample size `t ≥ 1`,
there exists a tuple `b₀ : Fin t → C` whose `empiricalSimplex` shifts expected vote fractions
upwards against `D` by at most `(√(π / 8) + (Ckmt * log t + Kkmt / lamKmt) / √t) / √t`. -/
theorem voterMaxDeviation_bound {C : Type u} {V : Type v}
    [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]
    (E : Election C V) (D : Convexity.StdSimplex ℝ C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hU_indep : iIndepFun U P) (hU_law : ∀ k, HasLaw (U k) uniformUnitMeasure P)
    (hW : ∀ n, IsBrownianReal (W n) P)
    (t : ℕ) (ht : 1 ≤ t)
    (Ckmt Kkmt lamKmt : ℝ)
    (hkmt_int : Integrable (kmtEmpiricalMaxDeviation U (brownianBridge 1 (W t)) t) P ∧
      ∫ ω, kmtEmpiricalMaxDeviation U (brownianBridge 1 (W t)) t ω ∂P ≤
        (Ckmt * Real.log (t : ℝ) + Kkmt / lamKmt) / Real.sqrt (t : ℝ)) :
    ∃ b₀ : Fin t → C, ∀ a : C,
      E.expectedVoteFraction (empiricalSimplex t ht b₀) a - E.expectedVoteFraction D a ≤
        (Real.sqrt (Real.pi / 8) +
          (Ckmt * Real.log (t : ℝ) + Kkmt / lamKmt) / Real.sqrt (t : ℝ)) /
            Real.sqrt (t : ℝ) := by
  classical
  let ht_pos : 0 < t := ht
  let voterDev (v : V) (b : Fin t → C) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun c : C ↦
      ((t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v c (b i) then (1 : ℝ) else 0)) -
        voterPrefCdf E D v c
  let globalDev (b : Fin t → C) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun a : C ↦
      E.expectedVoteFraction (empiricalSimplex t ht_pos b) a - E.expectedVoteFraction D a
  have hpoint_global : ∀ b : Fin t → C,
      globalDev b ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, voterDev v b := fun b ↦ by
    refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [expectedVoteFraction_empiricalSimplex E t ht_pos b a,
      expectedVoteFraction_eq_avg_voterPrefCdf E D a]
    have hvote_avg :
        (t : ℝ)⁻¹ * ∑ i : Fin t, E.voteFraction a (b i) =
          (Fintype.card V : ℝ)⁻¹ *
            ∑ v : V, (t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v a (b i) then (1 : ℝ) else 0) := by
      simp only [Election.voteFraction_def, Election.prefCount_def, Finset.card_filter,
        Nat.cast_sum, div_eq_inv_mul]
      rw [Finset.mul_sum]
      calc ∑ i : Fin t, (t : ℝ)⁻¹ *
              ((Fintype.card V : ℝ)⁻¹ *
                ∑ v : V, ((if E.Prefers v a (b i) then 1 else 0 : ℕ) : ℝ))
          = (Fintype.card V : ℝ)⁻¹ * ∑ i : Fin t, ∑ v : V,
              (t : ℝ)⁻¹ * ((if E.Prefers v a (b i) then 1 else 0 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_assoc, mul_comm (t : ℝ)⁻¹ _, mul_assoc, ← Finset.mul_sum]
        _ = (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ∑ i : Fin t,
              (t : ℝ)⁻¹ * ((if E.Prefers v a (b i) then 1 else 0 : ℕ) : ℝ) := by
            rw [Finset.sum_comm]
        _ = (Fintype.card V : ℝ)⁻¹ *
              ∑ v : V, (t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v a (b i) then (1 : ℝ) else 0) := by
            refine congrArg ((Fintype.card V : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
            rw [← Finset.mul_sum]
            refine congrArg ((t : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp)
    rw [hvote_avg, ← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
    exact Finset.le_sup' (fun c : C ↦
      ((t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v c (b i) then (1 : ℝ) else 0)) -
        voterPrefCdf E D v c) (Finset.mem_univ a)
  let Bsup : Ω → ℝ := fun ω ↦
    sSup ((fun s : Icc (0 : ℝ) 1 ↦ brownianBridge 1 (W t) ⟨s.1, s.2.1⟩ ω) '' univ)
  let Δ : Ω → ℝ := kmtEmpiricalMaxDeviation U (brownianBridge 1 (W t)) t
  have hv_exp : ∀ v : V,
      (∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) * voterDev v b₀) ≤
        (Real.sqrt (Real.pi / 8) +
          (Ckmt * Real.log (t : ℝ) + Kkmt / lamKmt) / Real.sqrt (t : ℝ)) /
            Real.sqrt (t : ℝ) := fun v ↦ by
    rw [← integral_prod_voterQuantile_eq_sum hU_indep hU_law D (E.pref v) t (voterDev v)]
    let X : Fin t → Ω → C := fun i ω ↦ voterQuantile D (E.pref v) (U i.1 ω)
    have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht_pos)
    have hae_le :
        (fun ω ↦ voterDev v (fun i ↦ X i ω)) ≤ᵐ[P]
          fun ω ↦ (Real.sqrt (t : ℝ))⁻¹ * (Bsup ω + Δ ω) := by
      filter_upwards [ae_uniformUnit_Ioc hU_law, ae_continuous_brownianBridge (hW t) 1] with
        ω hUω hcont
      refine Finset.sup'_le _ _ fun c _ ↦ ?_
      let p : ℝ := voterPrefCdf E D v c
      have hp_range : p ∈ Icc (0 : ℝ) 1 := by
        dsimp [p]
        rw [voterPrefCdf_eq_cumWeight E D v c]
        exact ⟨voterCumWeight_nonneg _ _ _, voterCumWeight_le_one _ _ _⟩
      have hcdf_eq :
          (t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v c (X i ω) then (1 : ℝ) else 0) =
            uniformEmpiricalCdf U t p ω := by
        rw [uniformEmpiricalCdf_def]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range fun k : ℕ ↦ (Iic p).indicator (fun _ ↦ (1 : ℝ)) (U k ω)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiff := voterQuantile_lt_iff E D v (hUω i.1) c
        by_cases hmem : U i.1 ω ≤ p
        · have hpref : E.Prefers v c (X i ω) := hiff.mpr hmem
          have hite : (if E.Prefers v c (X i ω) then (1 : ℝ) else 0) = 1 := by
            simp only [hpref, ↓reduceIte]
          rw [hite, indicator_of_mem (mem_Iic.mpr hmem)]
        · have hnpref : ¬ E.Prefers v c (X i ω) := fun h ↦ hmem (hiff.mp h)
          have hite : (if E.Prefers v c (X i ω) then (1 : ℝ) else 0) = 0 := by
            simp only [hnpref, ↓reduceIte]
          rw [hite, indicator_of_notMem (by simp [hmem])]
      rw [hcdf_eq]
      have hbridge_eq :
          uniformEmpiricalCdf U t p ω - p =
            (Real.sqrt (t : ℝ))⁻¹ * uniformEmpiricalBridge U t p ω := by
        rw [uniformEmpiricalBridge_def, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
      have hB_le : brownianBridge 1 (W t) ⟨p, hp_range.1⟩ ω ≤ Bsup ω := by
        have hbb_cont : Continuous (fun s : Icc (0 : ℝ) 1 ↦
            brownianBridge 1 (W t) ⟨s.1, s.2.1⟩ ω) :=
          hcont.comp (Continuous.subtype_mk continuous_subtype_val _)
        exact le_csSup (isCompact_univ.image hbb_cont).bddAbove
          ⟨⟨p, hp_range⟩, mem_univ _, rfl⟩
      have hΔ_le :
          uniformEmpiricalBridge U t p ω - brownianBridge 1 (W t) ⟨p, hp_range.1⟩ ω ≤ Δ ω :=
        (le_abs_self _).trans (abs_sub_le_kmtEmpiricalMaxDeviation U t hcont hp_range)
      rw [hbridge_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    let _ : MeasurableSpace C := ⊤
    have hX_meas : ∀ i : Fin t, AEMeasurable (X i) P := fun i ↦
      (measurable_voterQuantile D (E.pref v)).comp_aemeasurable (hU_law i.1).aemeasurable
    have hint_lhs : Integrable (fun ω ↦ voterDev v (fun i ↦ X i ω)) P := by
      have hmeas : Measurable (voterDev v) := measurable_of_countable _
      refine (integrable_const (2 : ℝ)).mono' ?_ ?_
      · exact (hmeas.comp_aemeasurable (AEMeasurable.of_eval hX_meas)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_le]
        have hle1 : voterDev v (fun i ↦ X i ω) ≤ 2 := by
          refine Finset.sup'_le _ _ fun c _ ↦ ?_
          have h1 :
              (t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v c (X i ω) then (1 : ℝ) else 0) ≤ 1 := by
            have hs : (∑ i : Fin t, if E.Prefers v c (X i ω) then (1 : ℝ) else 0) ≤ (t : ℝ) := by
              calc ∑ i : Fin t, (if E.Prefers v c (X i ω) then (1 : ℝ) else 0)
                  ≤ ∑ _i : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
                _ = (t : ℝ) := by simp
            exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
              (inv_mul_cancel₀ (Nat.cast_pos.mpr ht_pos).ne')
          have h2 : 0 ≤ voterPrefCdf E D v c := by
            rw [voterPrefCdf_eq_cumWeight E D v c]
            exact voterCumWeight_nonneg _ _ _
          linarith
        have hge2 : -2 ≤ voterDev v (fun i ↦ X i ω) := by
          obtain ⟨c₀⟩ := ‹Nonempty C›
          have hmem : ((t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v c₀ (X i ω) then (1 : ℝ) else 0)) -
              voterPrefCdf E D v c₀ ≤ voterDev v (fun i ↦ X i ω) :=
            Finset.le_sup' (fun c : C ↦
              ((t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v c (X i ω) then (1 : ℝ) else 0)) -
                voterPrefCdf E D v c) (Finset.mem_univ c₀)
          have h1 : 0 ≤ (t : ℝ)⁻¹ * ∑ i : Fin t, (if E.Prefers v c₀ (X i ω) then (1 : ℝ) else 0) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)
          have h2 : voterPrefCdf E D v c₀ ≤ 1 := by
            rw [voterPrefCdf_eq_cumWeight E D v c₀]
            exact voterCumWeight_le_one _ _ _
          linarith
        exact ⟨hge2, hle1⟩
    have hint_B := (hW t).integrable_sSup_brownianBridge
    have hint_rhs : Integrable (fun ω ↦ (Real.sqrt (t : ℝ))⁻¹ * (Bsup ω + Δ ω)) P :=
      (hint_B.add hkmt_int.1).const_mul _
    calc ∫ ω, voterDev v (fun i ↦ X i ω) ∂P
        ≤ ∫ ω, (Real.sqrt (t : ℝ))⁻¹ * (Bsup ω + Δ ω) ∂P :=
          integral_mono_ae hint_lhs hint_rhs hae_le
      _ = (Real.sqrt (t : ℝ))⁻¹ * (∫ ω, Bsup ω ∂P + ∫ ω, Δ ω ∂P) := by
          rw [integral_const_mul, integral_add hint_B hkmt_int.1]
      _ ≤ (Real.sqrt (t : ℝ))⁻¹ *
            (Real.sqrt (Real.pi / 8) +
              (Ckmt * Real.log (t : ℝ) + Kkmt / lamKmt) / Real.sqrt (t : ℝ)) := by
          rw [(hW t).integral_sSup_brownianBridge]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hkmt_int.2) (by positivity)
      _ = (Real.sqrt (Real.pi / 8) +
            (Ckmt * Real.log (t : ℝ) + Kkmt / lamKmt) / Real.sqrt (t : ℝ)) /
              Real.sqrt (t : ℝ) := by
          rw [inv_mul_eq_div]
  let E_bound : ℝ :=
    (Real.sqrt (Real.pi / 8) +
      (Ckmt * Real.log (t : ℝ) + Kkmt / lamKmt) / Real.sqrt (t : ℝ)) /
        Real.sqrt (t : ℝ)
  have hsum_global :
      (∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) * globalDev b₀) ≤ E_bound := by
    calc ∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) * globalDev b₀
        ≤ ∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) *
            ((Fintype.card V : ℝ)⁻¹ * ∑ v : V, voterDev v b₀) := by
          refine Finset.sum_le_sum fun b₀ _ ↦ mul_le_mul_of_nonneg_left (hpoint_global b₀) ?_
          exact Finset.prod_nonneg fun i _ ↦ D.weights_nonneg (b₀ i)
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
            ∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) * voterDev v b₀ := by
          simp_rw [mul_left_comm _ (Fintype.card V : ℝ)⁻¹ _]
          rw [← Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _v : V, E_bound := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hv_exp v) (by positivity)
      _ = E_bound := by
          have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hV_ne, one_mul]
  have hsum_weights : ∑ b₀ : Fin t → C, ∏ i : Fin t, D.weights (b₀ i) = 1 := by
    rw [← Fintype.prod_sum fun (_ : Fin t) (c : C) ↦ D.weights c]
    simp [D.total_of_fintype]
  have hex : ∃ b₀ : Fin t → C, globalDev b₀ ≤ E_bound := by
    by_contra hnone
    push Not at hnone
    have hgt :
        ∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) * E_bound <
          ∑ b₀ : Fin t → C, (∏ i : Fin t, D.weights (b₀ i)) * globalDev b₀ := by
      have hne_sum :
          ∃ b₀ ∈ (Finset.univ : Finset (Fin t → C)),
            0 < ∏ i : Fin t, D.weights (b₀ i) := by
        obtain ⟨b₀, hb₀⟩ := D.support_weights_nonempty
        refine ⟨fun _ ↦ b₀, Finset.mem_univ _, Finset.prod_pos fun _ _ ↦ ?_⟩
        exact lt_of_le_of_ne (D.weights_nonneg b₀) (Finsupp.mem_support_iff.mp hb₀).symm
      obtain ⟨b₁, hb₁, hpos₁⟩ := hne_sum
      refine Finset.sum_lt_sum (fun b₀ _ ↦ mul_le_mul_of_nonneg_left (hnone b₀).le
        (Finset.prod_nonneg fun i _ ↦ D.weights_nonneg _)) ⟨b₁, hb₁, ?_⟩
      exact mul_lt_mul_of_pos_left (hnone b₁) hpos₁
    rw [← Finset.sum_mul, hsum_weights, one_mul] at hgt
    linarith
  obtain ⟨b₀, hb₀⟩ := hex
  refine ⟨b₀, fun a ↦ ?_⟩
  exact (Finset.le_sup' (fun a' : C ↦
    E.expectedVoteFraction (empiricalSimplex t ht_pos b₀) a' - E.expectedVoteFraction D a')
    (Finset.mem_univ a)).trans hb₀

end Papers.arxiv_2608_06872
