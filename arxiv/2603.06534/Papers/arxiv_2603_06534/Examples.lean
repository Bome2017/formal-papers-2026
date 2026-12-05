module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Asymmetric Stream Allocation and Linear Decodability in MIMO Coded
   Caching", arXiv:2603.06534 (v3), https://arxiv.org/abs/2603.06534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2603_06534.Algorithms
public import Papers.arxiv_2603_06534.AsymmetricScheduling
public import Papers.arxiv_2603_06534.DecodabilityModel
public import Papers.arxiv_2603_06534.LinearDecodability
public import Papers.arxiv_2603_06534.SystemModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Algorithm Instantiations

This module formalizes the worked examples (Example 1 / Fig. 2 and Example 2) from the paper,
connecting them directly to Lemma 1 (`linear_decodability_exists_channel` and
`linear_decodability_dense_zariski`), Subsection IV-A regular scheduling relations
(`regularSchedule_relations`), Algorithm 1 (`balancedGreedySelection_sound`,
`balancedGreedySelection_length_le`), and Algorithm 2 (`mem_linearFeasibleCheck_iff`).

## Main declarations

- `Papers.«arxiv-2603.06534».exmp1BaseCol`, `exmp1Cand`, `exmp1RetainedCol`, `exmp1_properties`:
  complete verification of Example 1 and Fig. 2 (`L = 10, G = 3, t = 1, Ω = 5, DoF_ref = 10,
  DoF_sch = 14`), including `(5, 2, 2)`-regularity, Subsection IV-A conservation, zero overlap,
  `C₁`/`C₂`, and Lemma 1 Zariski-dense linear decodability.
- `Papers.«arxiv-2603.06534».exmp2_properties`: complete verification of Example 2 (`L = 11, G = 6,
  t = 2, Ω = 5, DoF_ref = 15, DoF_sch = 24`), including `g_m = gcd(5, 3) = 1`, `d = 5`, `σ = 3`,
  `δ = 8`, `σ S = 6`, `HasBoundedOverlap 2`, `C₁`/`C₂`, Subsection IV-A conservation, exact
  interference sums in `{9, 10}`, and Lemma 1 Zariski-dense linear decodability.
- `Papers.«arxiv-2603.06534».exmp1_greedy_properties`, `exmp1_greedy_col1_properties`,
  `exmp2_greedy_properties`, `exmp2_greedy_col1_properties`: full execution and instantiation of
  Algorithms 1 and 2 (`length = 5`, `Nodup`, `toFinset = exmp{1,2}Cand {0,1}`,
  `balancedGreedySelection_quota_conservation`, and `balancedGreedySelection_regular_toFinset`) on
  both Example 1 and Example 2 baseline columns.

## Source correspondence

Corresponds to
`Revised_and_Submit_1/Asymmetric_full_multicast_scheduling.tex`
(Examples 1–2, lines 38–75 and 232–250) and
`Figs/running_example_tikz_body2.tex` (Fig. 2,
`arXiv:2603.06534v3`), referencing Lemma 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06534

private lemma userStreamCount_finset_val {K : ℕ} (s : Finset (Finset (Fin K))) (k : Fin K) :
    userStreamCount s.val k = (s.filter fun T ↦ k ∈ T).card := by
  rw [userStreamCount_def, ← Finset.filter_val]
  rfl

private lemma groupMultiplicity_finset_val {K : ℕ} (s : Finset (Finset (Fin K)))
    (T : Finset (Fin K)) :
    groupMultiplicity s.val T = if T ∈ s then 1 else 0 := by
  rw [groupMultiplicity_def]
  by_cases hT : T ∈ s
  · simp [hT, Multiset.count_eq_one_of_mem s.nodup hT]
  · simp [hT]

private lemma userStreamCount_singleton {K : ℕ} (T : Finset (Fin K)) (k : Fin K) :
    userStreamCount ({T} : Multiset (Finset (Fin K))) k = if k ∈ T then 1 else 0 := by
  rw [← add_zero ({T} : Multiset (Finset (Fin K))), Multiset.singleton_add,
    userStreamCount_cons, userStreamCount_zero, Nat.zero_add]

private lemma groupMultiplicity_singleton {K : ℕ} (T₀ T : Finset (Fin K)) :
    groupMultiplicity ({T₀} : Multiset (Finset (Fin K))) T = if T = T₀ then 1 else 0 := by
  rw [← add_zero ({T₀} : Multiset (Finset (Fin K))), Multiset.singleton_add,
    groupMultiplicity_cons, groupMultiplicity_zero, Nat.zero_add]

/-! ### Example 1 and Fig. 2 (`L = 10, G = 3, t = 1, Ω = 5`) -/

/-- The two baseline columns `𝒮(1), 𝒮(2)` from Example 1 and Fig. 2-a over `Fin 5`
(0-indexed). -/
def exmp1BaseCol (i : Fin 2) : Finset (Finset (Fin 5)) :=
  if i = 0 then
    {{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}}
  else
    {{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}}

lemma exmp1BaseCol_def (i : Fin 2) :
    exmp1BaseCol i = if i = 0 then
      {{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}}
    else
      {{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}} := by
  rw [exmp1BaseCol]

@[simp]
lemma exmp1BaseCol_zero :
    exmp1BaseCol 0 = {{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}} := by
  rw [exmp1BaseCol]
  decide

@[simp]
lemma exmp1BaseCol_one :
    exmp1BaseCol 1 = {{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}} := by
  rw [exmp1BaseCol]
  decide

/-- The two `(5, 2, 2)`-regular reassigned candidate collections `𝒞₁, 𝒞₂` completing Fig. 2-c. -/
def exmp1Cand (i : Fin 2) : Finset (Finset (Finset (Fin 5))) :=
  if i = 0 then
    { {{0, 3}, {1, 2}},
      {{0, 4}, {1, 3}},
      {{1, 3}, {2, 4}},
      {{0, 3}, {2, 4}},
      {{1, 2}, {0, 4}} }
  else
    { {{0, 1}, {2, 3}},
      {{0, 2}, {1, 4}},
      {{0, 2}, {3, 4}},
      {{0, 1}, {3, 4}},
      {{2, 3}, {1, 4}} }

lemma exmp1Cand_def (i : Fin 2) :
    exmp1Cand i = if i = 0 then
      { {{0, 3}, {1, 2}},
        {{0, 4}, {1, 3}},
        {{1, 3}, {2, 4}},
        {{0, 3}, {2, 4}},
        {{1, 2}, {0, 4}} }
    else
      { {{0, 1}, {2, 3}},
        {{0, 2}, {1, 4}},
        {{0, 2}, {3, 4}},
        {{0, 1}, {3, 4}},
        {{2, 3}, {1, 4}} } := by
  rw [exmp1Cand]

@[simp]
lemma exmp1Cand_zero :
    exmp1Cand 0 =
      { {{0, 3}, {1, 2}},
        {{0, 4}, {1, 3}},
        {{1, 3}, {2, 4}},
        {{0, 3}, {2, 4}},
        {{1, 2}, {0, 4}} } := by
  rw [exmp1Cand]
  decide

@[simp]
lemma exmp1Cand_one :
    exmp1Cand 1 =
      { {{0, 1}, {2, 3}},
        {{0, 2}, {1, 4}},
        {{0, 2}, {3, 4}},
        {{0, 1}, {3, 4}},
        {{2, 3}, {1, 4}} } := by
  rw [exmp1Cand]
  decide

/-- Retained column in Example 1 / Fig. 2-c formed by appending candidate `A` to
`exmp1BaseCol i`. -/
def exmp1RetainedCol (i : Fin 2) (A : Finset (Finset (Fin 5))) : Multiset (Finset (Fin 5)) :=
  (exmp1BaseCol i).val + A.val

lemma exmp1RetainedCol_def (i : Fin 2) (A : Finset (Finset (Fin 5))) :
    exmp1RetainedCol i A = (exmp1BaseCol i).val + A.val := by
  rw [exmp1RetainedCol]

private lemma exmp1RetainedCol_valid (i : Fin 2) {A : Finset (Finset (Fin 5))}
    (hA : A ∈ exmp1Cand i) :
    ValidGroupSet 1 Finset.univ (exmp1RetainedCol i A) := by
  rw [validGroupSet_iff]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
  rcases hi with rfl | rfl
  · simp only [exmp1Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
    intro T hT
    rcases hA with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [exmp1RetainedCol_def, exmp1BaseCol_zero, Multiset.mem_add, Finset.mem_val,
        Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide
  · simp only [exmp1Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
    intro T hT
    rcases hA with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [exmp1RetainedCol_def, exmp1BaseCol_one, Multiset.mem_add, Finset.mem_val,
        Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide

private lemma finset_conservation_of_regularSchedule {K S d σ : ℕ}
    {ψ : Fin S → Fin S}
    {baseCol : Fin S → Finset (Finset (Fin K))}
    {𝒞 : Fin S → Finset (Finset (Finset (Fin K)))}
    (hcons : ∀ j : Fin S, ∀ T ∈ (baseCol j).val,
      (∑ p ∈ Finset.univ.filter
          (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦ p.1 = j),
        (baseCol p.1).val.count T) +
      (Finset.univ.filter fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦
        ψ p.1 = j ∧ T ∈ p.2.1.1).card = (d + σ) * (baseCol j).val.count T) :
    ∀ j : Fin S, ∀ T ∈ baseCol j,
      (Finset.univ.filter fun p : Σ i : Fin S, ↥(𝒞 i) ↦
        p.1 = j ∧ T ∈ baseCol p.1).card +
      (Finset.univ.filter fun p : Σ i : Fin S, ↥(𝒞 i) ↦
        ψ p.1 = j ∧ T ∈ p.2.1).card = d + σ := by
  intro j T hTj
  have hc := hcons j T (Finset.mem_val.mpr hTj)
  have hcnt : (baseCol j).val.count T = 1 :=
    Multiset.count_eq_one_of_mem (baseCol j).nodup hTj
  rw [hcnt, mul_one] at hc
  let e : (Σ i : Fin S, ↥(𝒞 i)) ≃ (Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val) :=
    { toFun := fun p ↦
        ⟨p.1, ⟨⟨p.2.1, Multiset.mem_toFinset.mpr p.2.2⟩,
          ⟨0, Multiset.count_pos.mpr p.2.2⟩⟩⟩
      invFun := fun p ↦ ⟨p.1, ⟨p.2.1.1, Multiset.mem_toFinset.mp p.2.1.2⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨i, ⟨⟨A, hA⟩, ⟨q, hq⟩⟩⟩ ↦ by
        have hcntA : (𝒞 i).val.count A = 1 :=
          Multiset.count_eq_one_of_mem (𝒞 i).nodup (Multiset.mem_toFinset.mp hA)
        dsimp only at hq
        rw [hcntA] at hq
        have hq0 : q = 0 := by omega
        subst hq0
        rfl }
  have hsum :
      (∑ p ∈ Finset.univ.filter
          (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦ p.1 = j),
        (baseCol p.1).val.count T) =
      (Finset.univ.filter
          (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦ p.1 = j)).card := by
    have hcongr :
        (∑ p ∈ Finset.univ.filter
            (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦ p.1 = j),
          (baseCol p.1).val.count T) =
        ∑ _p ∈ Finset.univ.filter
            (fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦ p.1 = j),
          1 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2, hcnt]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 :
      (Finset.univ.filter fun p : Σ i : Fin S, ↥(𝒞 i) ↦
        p.1 = j ∧ T ∈ baseCol p.1).card =
      (Finset.univ.filter fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦
        p.1 = j).card := by
    refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    · intro q hq
      have hqj : (e.symm q).1 = j := (Finset.mem_filter.mp hq).2
      refine ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqj, ?_⟩,
        e.apply_symm_apply q⟩
      rw [hqj]
      exact hTj
  have h2 :
      (Finset.univ.filter fun p : Σ i : Fin S, ↥(𝒞 i) ↦
        ψ p.1 = j ∧ T ∈ p.2.1).card =
      (Finset.univ.filter fun p : Σ i : Fin S, CollectionEdgeIdx (𝒞 i).val ↦
        ψ p.1 = j ∧ T ∈ p.2.1.1).card := by
    refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro q hq
      exact ⟨e.symm q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, e.apply_symm_apply q⟩
  rw [h1, h2, ← hsum, hc]

/-- Complete verification of Example 1 and Fig. 2 (`L = 10, G = 3, t = 1, Ω = 5`,
`arXiv:2603.06534v3`): baseline symmetric scheduling (`β = 2 ∈ ℬ_5`, `B = 5`, `S = 2`,
`DoF_ref = 10`), `(5, 2, 2)`-regularity and Subsection IV-A conservation (`δ = 7`, `S̃ = 10`),
zero pairwise overlap in reassigned sets, `C₁` and `C₂`, `DoF_sch = 14` with stream distribution
`(3, 3, 3, 3, 2)`, and Lemma 1 Zariski-dense linear decodability on every retained column. -/
theorem exmp1_properties :
    let 𝒦 : Finset (Fin 5) := Finset.univ
    symBetaHat 1 5 = 2 ∧ symBHat 1 5 = 5 ∧ symSHat 1 5 = 2 ∧
      2 ∈ feasibleSymBetaSet 10 3 1 5 ∧
      colReplicationRel 2 7 10 5 2 ∧
      Disjoint (exmp1BaseCol 0) (exmp1BaseCol 1) ∧
      (exmp1BaseCol 0 ∪ exmp1BaseCol 1).card = Nat.choose 5 2 ∧
      (∀ i : Fin 2,
        ValidGroupSet 1 𝒦 (exmp1BaseCol i).val ∧ (exmp1BaseCol i).card = 5 ∧
          (∀ k ∈ 𝒦, userStreamCount (exmp1BaseCol i).val k = 2) ∧
          asymDoF 𝒦 (exmp1BaseCol i).val = 10) ∧
      (∀ i : Fin 2,
        IsRegularDonorCollection 5 2 2 (exmp1BaseCol (cyclicDonorMap 2 i)).val
            (exmp1Cand i).val ∧
          (exmp1Cand i).card = 5) ∧
      (∀ j : Fin 2, ∀ T ∈ exmp1BaseCol j,
        (Finset.univ.filter fun p : Σ i : Fin 2, ↥(exmp1Cand i) ↦
          p.1 = j ∧ T ∈ exmp1BaseCol p.1).card +
        (Finset.univ.filter fun p : Σ i : Fin 2, ↥(exmp1Cand i) ↦
          cyclicDonorMap 2 p.1 = j ∧ T ∈ p.2.1).card = 7) ∧
      (∀ i : Fin 2, ∀ A ∈ exmp1Cand i,
        HasBoundedOverlap 0 A ∧
          ValidGroupSet 1 𝒦 (exmp1RetainedCol i A) ∧
          CondC1 10 𝒦 (exmp1RetainedCol i A) ∧
          CondC2 3 𝒦 (exmp1RetainedCol i A) ∧
          asymDoF 𝒦 (exmp1RetainedCol i A) = 14 ∧
          (𝒦.filter fun k ↦ userStreamCount (exmp1RetainedCol i A) k = 3).card = 4 ∧
          (𝒦.filter fun k ↦ userStreamCount (exmp1RetainedCol i A) k = 2).card = 1 ∧
          (∃ U : Set (ChannelCoord 10 3 𝒦 → ℂ),
            @IsOpen (ChannelCoord 10 3 𝒦 → ℂ)
              (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 10 3 𝒦)) U ∧
            @Dense (ChannelCoord 10 3 𝒦 → ℂ)
              (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 10 3 𝒦)) U ∧
            ∀ h ∈ U, IsLinearlyDecodable 10 3 𝒦 (exmp1RetainedCol i A)
              (channelOfCoords 𝒦 h)) ∧
          (∃ H : Fin 5 → Matrix (Fin 3) (Fin 10) ℂ,
            IsLinearlyDecodable 10 3 𝒦 (exmp1RetainedCol i A) H)) := by
  dsimp only
  have hBeta : symBetaHat 1 5 = 2 := by rw [symBetaHat_def]; decide
  have hB : symBHat 1 5 = 5 := by rw [symBHat_def]; decide
  have hS : symSHat 1 5 = 2 := by rw [symSHat_def, symBHat_def]; decide
  have hmem2 : 2 ∈ feasibleSymBetaSet 10 3 1 5 := by
    rw [mem_feasibleSymBetaSet_iff, hBeta, hS]
    refine ⟨1, Nat.one_pos, ?_, ?_, ?_⟩ <;> decide
  have hBase : ∀ i : Fin 2,
      ValidGroupSet 1 Finset.univ (exmp1BaseCol i).val ∧ (exmp1BaseCol i).card = 5 ∧
        (∀ k ∈ (Finset.univ : Finset (Fin 5)), userStreamCount (exmp1BaseCol i).val k = 2) ∧
        asymDoF Finset.univ (exmp1BaseCol i).val = 10 := by
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · have hval : ValidGroupSet 1 Finset.univ (exmp1BaseCol 0).val := by
        rw [validGroupSet_iff]
        intro T hT
        simp only [exmp1BaseCol_zero, Finset.mem_val, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
      refine ⟨hval, by decide, ?_, ?_⟩
      · intro k _
        rw [userStreamCount_finset_val, exmp1BaseCol_zero]
        fin_cases k <;> decide
      · rw [asymDoF_eq_card_mul Finset.univ hval, Finset.card_val, exmp1BaseCol_zero]
        decide
    · have hval : ValidGroupSet 1 Finset.univ (exmp1BaseCol 1).val := by
        rw [validGroupSet_iff]
        intro T hT
        simp only [exmp1BaseCol_one, Finset.mem_val, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
      refine ⟨hval, by decide, ?_, ?_⟩
      · intro k _
        rw [userStreamCount_finset_val, exmp1BaseCol_one]
        fin_cases k <;> decide
      · rw [asymDoF_eq_card_mul Finset.univ hval, Finset.card_val, exmp1BaseCol_one]
        decide
  have hReg : ∀ i : Fin 2,
      IsRegularDonorCollection 5 2 2 (exmp1BaseCol (cyclicDonorMap 2 i)).val
          (exmp1Cand i).val ∧
        (exmp1Cand i).card = 5 := by
    intro i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    rcases hi with rfl | rfl
    · refine ⟨?_, by decide⟩
      rw [isRegularDonorCollection_iff]
      have hcy : cyclicDonorMap 2 0 = 1 := Fin.ext (by rw [cyclicDonorMap_val]; decide)
      rw [hcy]
      refine ⟨by decide, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_val, exmp1Cand_zero, Finset.mem_insert,
          Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp1BaseCol_one]
          decide
      · intro T hT
        simp only [Finset.mem_val, exmp1BaseCol_one, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp1Cand_zero, exmp1BaseCol_one]
          decide
    · refine ⟨?_, by decide⟩
      rw [isRegularDonorCollection_iff]
      have hcy : cyclicDonorMap 2 1 = 0 := Fin.ext (by rw [cyclicDonorMap_val]; decide)
      rw [hcy]
      refine ⟨by decide, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_val, exmp1Cand_one, Finset.mem_insert,
          Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp1BaseCol_zero]
          decide
      · intro T hT
        simp only [Finset.mem_val, exmp1BaseCol_zero, Finset.mem_insert,
          Finset.mem_singleton] at hT
        rcases hT with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp1Cand_one, exmp1BaseCol_zero]
          decide
  have hRel := regularSchedule_relations (S := 2) (baseCol := fun i ↦ (exmp1BaseCol i).val)
    (𝒞 := fun i ↦ (exmp1Cand i).val) Nat.two_pos (cyclicDonorMap_bijective 2)
    (fun i ↦ (hReg i).1) (fun i ↦ by rw [Finset.card_val]; exact (hReg i).2)
  refine ⟨hBeta, hB, hS, hmem2, hRel.2.2.2.2.2.1, ?_, ?_,
    hBase, hReg, finset_conservation_of_regularSchedule hRel.2.2.2.2.2.2.2, ?_⟩
  · rw [exmp1BaseCol_zero, exmp1BaseCol_one]
    decide
  · rw [exmp1BaseCol_zero, exmp1BaseCol_one]
    decide
  · intro i A hA
    have hval := exmp1RetainedCol_valid i hA
    have hC1 : CondC1 10 Finset.univ (exmp1RetainedCol i A) := by
      rw [condC1_iff]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp1Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T hT
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            groupMultiplicity_add, groupMultiplicity_finset_val, exmp1BaseCol_zero] at hT ⊢
          simp only [Multiset.mem_add, Finset.mem_val, Finset.mem_insert,
            Finset.mem_singleton] at hT
          rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide
      · simp only [exmp1Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T hT
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            groupMultiplicity_add, groupMultiplicity_finset_val, exmp1BaseCol_one] at hT ⊢
          simp only [Multiset.mem_add, Finset.mem_val, Finset.mem_insert,
            Finset.mem_singleton] at hT
          rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> decide
    have hC2 : CondC2 3 Finset.univ (exmp1RetainedCol i A) := by
      rw [condC2_iff]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp1Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        intro k _
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            userStreamCount_finset_val, exmp1BaseCol_zero]
          fin_cases k <;> decide
      · simp only [exmp1Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        intro k _
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · rw [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            userStreamCount_finset_val, exmp1BaseCol_one]
          fin_cases k <;> decide
    have hov : HasBoundedOverlap 0 A := by
      rw [hasBoundedOverlap_iff]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp1Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T₁ h₁ T₂ h₂ hne
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
            first | exact absurd rfl hne | decide
      · simp only [exmp1Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T₁ h₁ T₂ h₂ hne
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
            first | exact absurd rfl hne | decide
    have hdof : asymDoF Finset.univ (exmp1RetainedCol i A) = 14 := by
      rw [asymDoF_eq_card_mul Finset.univ hval, exmp1RetainedCol_def, Multiset.card_add]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp1Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;> decide
      · simp only [exmp1Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;> decide
    have hc3 : ((Finset.univ : Finset (Fin 5)).filter fun k ↦
        userStreamCount (exmp1RetainedCol i A) k = 3).card = 4 := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp1Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp1BaseCol_zero]
          decide
      · simp only [exmp1Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp1BaseCol_one]
          decide
    have hc2 : ((Finset.univ : Finset (Fin 5)).filter fun k ↦
        userStreamCount (exmp1RetainedCol i A) k = 2).card = 1 := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp1Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp1BaseCol_zero]
          decide
      · simp only [exmp1Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp1RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp1BaseCol_one]
          decide
    exact ⟨hov, hval, hC1, hC2, hdof, hc3, hc2,
      linear_decodability_dense_zariski Finset.univ (exmp1RetainedCol i A) hval hC1 hC2,
      linear_decodability_exists_channel Finset.univ (exmp1RetainedCol i A) hval hC1 hC2⟩

/-! ### Example 2 (`L = 11, G = 6, t = 2, Ω = 5`) -/

/-- Complete verification of Example 2 (`L = 11, G = 6, t = 2, Ω = 5`, `arXiv:2603.06534v3`):
baseline symmetric scheduling (`β = 3 ∈ ℬ_5`, `B = 5`, `S = 2`, `DoF_ref = 15`), minimal
regularity parameters (`g_m = gcd(5, 3) = 1`, `d = 5`, `σ = 3`, `δ = 8`, `σ S = 6`),
`(5, 3, 3)`-regularity and Subsection IV-A conservation (`δ = 8`, `S̃ = 10`), pairwise overlap
bound `τ = 2`, exact `θ_T = 1` and `∑_{k' ∉ T} β_{k'} ≤ 10` (`C₁` with `L = 11`, `C₂` with
`G = 6`), stream profile `(5, 5, 5, 5, 4)` with `DoF_sch = 24`, and Lemma 1 Zariski-dense linear
decodability on every retained column. -/
theorem exmp2_properties :
    let 𝒦 : Finset (Fin 5) := Finset.univ
    symBetaHat 2 5 = 3 ∧ symBHat 2 5 = 5 ∧ symSHat 2 5 = 2 ∧
      3 ∈ feasibleSymBetaSet 11 6 2 5 ∧
      Nat.gcd 5 3 = 1 ∧ minRegularD 5 3 = 5 ∧ minRegularSigma 5 3 = 3 ∧
      minRegularDelta 5 3 = 8 ∧ minRegularSigma 5 3 * 2 = 6 ∧
      colReplicationRel 3 8 10 5 2 ∧
      Disjoint (exmp2BaseCol 0) (exmp2BaseCol 1) ∧
      (exmp2BaseCol 0 ∪ exmp2BaseCol 1).card = Nat.choose 5 3 ∧
      (∀ i : Fin 2,
        ValidGroupSet 2 𝒦 (exmp2BaseCol i).val ∧ (exmp2BaseCol i).card = 5 ∧
          (∀ k ∈ 𝒦, userStreamCount (exmp2BaseCol i).val k = 3) ∧
          asymDoF 𝒦 (exmp2BaseCol i).val = 15) ∧
      (∀ i : Fin 2,
        IsRegularDonorCollection 5 3 3 (exmp2BaseCol (cyclicDonorMap 2 i)).val
            (exmp2Cand i).val ∧
          (exmp2Cand i).card = 5) ∧
      (∀ j : Fin 2, ∀ T ∈ exmp2BaseCol j,
        (Finset.univ.filter fun p : Σ i : Fin 2, ↥(exmp2Cand i) ↦
          p.1 = j ∧ T ∈ exmp2BaseCol p.1).card +
        (Finset.univ.filter fun p : Σ i : Fin 2, ↥(exmp2Cand i) ↦
          cyclicDonorMap 2 p.1 = j ∧ T ∈ p.2.1).card = 8) ∧
      (∀ i : Fin 2, ∀ A ∈ exmp2Cand i,
        HasBoundedOverlap 2 A ∧
          ValidGroupSet 2 𝒦 (exmp2RetainedCol i A) ∧
          (∀ T ∈ exmp2RetainedCol i A,
            groupMultiplicity (exmp2RetainedCol i A) T = 1 ∧
              ∑ k' ∈ 𝒦 \ T, userStreamCount (exmp2RetainedCol i A) k' ∈
                ({9, 10} : Finset ℕ)) ∧
          (∃ T ∈ exmp2RetainedCol i A,
            ∑ k' ∈ 𝒦 \ T, userStreamCount (exmp2RetainedCol i A) k' = 9) ∧
          (∃ T ∈ exmp2RetainedCol i A,
            ∑ k' ∈ 𝒦 \ T, userStreamCount (exmp2RetainedCol i A) k' = 10) ∧
          CondC1 11 𝒦 (exmp2RetainedCol i A) ∧
          CondC2 6 𝒦 (exmp2RetainedCol i A) ∧
          asymDoF 𝒦 (exmp2RetainedCol i A) = 24 ∧
          (𝒦.filter fun k ↦ userStreamCount (exmp2RetainedCol i A) k = 5).card = 4 ∧
          (𝒦.filter fun k ↦ userStreamCount (exmp2RetainedCol i A) k = 4).card = 1 ∧
          (∃ U : Set (ChannelCoord 11 6 𝒦 → ℂ),
            @IsOpen (ChannelCoord 11 6 𝒦 → ℂ)
              (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 11 6 𝒦)) U ∧
            @Dense (ChannelCoord 11 6 𝒦 → ℂ)
              (AlgebraicGeometry.affineZariskiTopology ℂ (ChannelCoord 11 6 𝒦)) U ∧
            ∀ h ∈ U, IsLinearlyDecodable 11 6 𝒦 (exmp2RetainedCol i A)
              (channelOfCoords 𝒦 h)) ∧
          (∃ H : Fin 5 → Matrix (Fin 6) (Fin 11) ℂ,
            IsLinearlyDecodable 11 6 𝒦 (exmp2RetainedCol i A) H)) := by
  dsimp only
  obtain ⟨hBase0, hReg, hRet0⟩ := exmp2_base_regular_and_conds
  have hBeta : symBetaHat 2 5 = 3 := by rw [symBetaHat_def]; decide
  have hB : symBHat 2 5 = 5 := by rw [symBHat_def]; decide
  have hS : symSHat 2 5 = 2 := by rw [symSHat_def, symBHat_def]; decide
  have hmem3 : 3 ∈ feasibleSymBetaSet 11 6 2 5 := by
    rw [mem_feasibleSymBetaSet_iff, hBeta, hS]
    refine ⟨1, Nat.one_pos, ?_, ?_, ?_⟩ <;> decide
  have hgcd : Nat.gcd 5 3 = 1 := by decide
  have hminD : minRegularD 5 3 = 5 := by rw [minRegularD_def]; decide
  have hminS : minRegularSigma 5 3 = 3 := by rw [minRegularSigma_def]; decide
  have hminDelta : minRegularDelta 5 3 = 8 := by rw [minRegularDelta_def]; decide
  have hdecomp : minRegularSigma 5 3 * 2 = 6 := by rw [hminS]
  have hRel := regularSchedule_relations (S := 2) (baseCol := fun i ↦ (exmp2BaseCol i).val)
    (𝒞 := fun i ↦ (exmp2Cand i).val) Nat.two_pos (cyclicDonorMap_bijective 2)
    (fun i ↦ (hReg i).1) (fun i ↦ by rw [Finset.card_val]; exact (hReg i).2)
  refine ⟨hBeta, hB, hS, hmem3, hgcd, hminD, hminS, hminDelta, hdecomp,
    hRel.2.2.2.2.2.1, ?_, ?_, ?_, hReg,
    finset_conservation_of_regularSchedule hRel.2.2.2.2.2.2.2, ?_⟩
  · rw [exmp2BaseCol_zero, exmp2BaseCol_one]
    decide
  · rw [exmp2BaseCol_zero, exmp2BaseCol_one]
    decide
  · intro i
    obtain ⟨hval, hcard, hβ⟩ := hBase0 i
    refine ⟨hval, hcard, hβ, ?_⟩
    rw [asymDoF_eq_card_mul Finset.univ hval, Finset.card_val, hcard]
  · intro i A hA
    obtain ⟨hval, hC1, hC2_6, hdof⟩ := hRet0 i A hA
    have hov : HasBoundedOverlap 2 A := by
      rw [hasBoundedOverlap_iff]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T₁ h₁ T₂ h₂ hne
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
            first | exact absurd rfl hne | decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T₁ h₁ T₂ h₂ hne
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
            first | exact absurd rfl hne | decide
    have hθsum : ∀ T ∈ exmp2RetainedCol i A,
        groupMultiplicity (exmp2RetainedCol i A) T = 1 ∧
          ∑ k' ∈ Finset.univ \ T, userStreamCount (exmp2RetainedCol i A) k' ∈
            ({9, 10} : Finset ℕ) := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T hT
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            groupMultiplicity_add, groupMultiplicity_finset_val, exmp2BaseCol_zero] at hT ⊢
          simp only [Multiset.mem_add, Finset.mem_val, Finset.mem_insert,
            Finset.mem_singleton] at hT
          rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        intro T hT
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            groupMultiplicity_add, groupMultiplicity_finset_val, exmp2BaseCol_one] at hT ⊢
          simp only [Multiset.mem_add, Finset.mem_val, Finset.mem_insert,
            Finset.mem_singleton] at hT
          rcases hT with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide
    have hsum9 : ∃ T ∈ exmp2RetainedCol i A,
        ∑ k' ∈ Finset.univ \ T, userStreamCount (exmp2RetainedCol i A) k' = 9 := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
          [refine ⟨{0, 1, 2}, ?_, ?_⟩; refine ⟨{0, 1, 2}, ?_, ?_⟩; refine ⟨{0, 1, 3}, ?_, ?_⟩;
           refine ⟨{0, 3, 4}, ?_, ?_⟩; refine ⟨{2, 3, 4}, ?_, ?_⟩] <;>
          simp only [exmp2RetainedCol_def, exmp2BaseCol_zero] <;> decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
          [refine ⟨{0, 2, 3}, ?_, ?_⟩; refine ⟨{0, 1, 4}, ?_, ?_⟩; refine ⟨{1, 2, 3}, ?_, ?_⟩;
           refine ⟨{0, 1, 4}, ?_, ?_⟩; refine ⟨{0, 2, 3}, ?_, ?_⟩] <;>
          simp only [exmp2RetainedCol_def, exmp2BaseCol_one] <;> decide
    have hsum10 : ∃ T ∈ exmp2RetainedCol i A,
        ∑ k' ∈ Finset.univ \ T, userStreamCount (exmp2RetainedCol i A) k' = 10 := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
          [refine ⟨{2, 3, 4}, ?_, ?_⟩; refine ⟨{0, 1, 3}, ?_, ?_⟩; refine ⟨{0, 1, 2}, ?_, ?_⟩;
           refine ⟨{0, 1, 2}, ?_, ?_⟩; refine ⟨{0, 1, 2}, ?_, ?_⟩] <;>
          simp only [exmp2RetainedCol_def, exmp2BaseCol_zero] <;> decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
          [refine ⟨{0, 1, 4}, ?_, ?_⟩; refine ⟨{0, 2, 3}, ?_, ?_⟩; refine ⟨{0, 1, 4}, ?_, ?_⟩;
           refine ⟨{0, 2, 3}, ?_, ?_⟩; refine ⟨{0, 1, 4}, ?_, ?_⟩] <;>
          simp only [exmp2RetainedCol_def, exmp2BaseCol_one] <;> decide
    have hc5 : ((Finset.univ : Finset (Fin 5)).filter fun k ↦
        userStreamCount (exmp2RetainedCol i A) k = 5).card = 4 := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp2BaseCol_zero]
          decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp2BaseCol_one]
          decide
    have hc4 : ((Finset.univ : Finset (Fin 5)).filter fun k ↦
        userStreamCount (exmp2RetainedCol i A) k = 4).card = 1 := by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · simp only [exmp2Cand_zero, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp2BaseCol_zero]
          decide
      · simp only [exmp2Cand_one, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [exmp2RetainedCol_def, userStreamCount_add, userStreamCount_finset_val,
            exmp2BaseCol_one]
          decide
    exact ⟨hov, hval, hθsum, hsum9, hsum10, hC1, hC2_6, hdof, hc5, hc4,
      linear_decodability_dense_zariski Finset.univ (exmp2RetainedCol i A) hval hC1 hC2_6,
      linear_decodability_exists_channel Finset.univ (exmp2RetainedCol i A) hval hC1 hC2_6⟩

/-! ### Instantiation of Algorithms 1 and 2 on Examples 1 and 2 -/

private lemma exmp1_greedy_len :
    (balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 0).val
      [{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] 2 5 0 2 15).1.length = 5 := by
  rw [exmp1BaseCol_zero]
  decide

private lemma exmp1_greedy_nodup :
    (balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 0).val
      [{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] 2 5 0 2 15).1.Nodup := by
  rw [exmp1BaseCol_zero]
  decide

private lemma exmp1_greedy_toFinset :
    (balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 0).val
      [{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] 2 5 0 2 15).1.toFinset = exmp1Cand 0 := by
  rw [exmp1BaseCol_zero, exmp1Cand_zero]
  decide

/-- Instantiation of Algorithms 1 and 2 on Example 1 (`L = 10, G = 3, m = 2, d = 5, τ = 0, β = 2`):
`{0, 3}` passes `linearFeasibleCheck`, and `balancedGreedySelection` yields `5` distinct
pairwise-disjoint `2`-subsets matching `exmp1Cand 0`, exhausting all quotas and satisfying
`(5, 2, 2)`-regularity and linear decodability. -/
theorem exmp1_greedy_properties :
    ({0, 3} : Finset (Fin 5)) ∈
      linearFeasibleCheck 10 3 Finset.univ (exmp1BaseCol 0).val (exmp1BaseCol 1) ∅ ∧
    let donorList : List (Finset (Fin 5)) := [{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}]
    let res := balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 0).val
      donorList 2 5 0 2 15
    res.1.length = 5 ∧ res.1.Nodup ∧ res.1.toFinset = exmp1Cand 0 ∧
      res.1.toFinset.card = 5 ∧
      (∀ T ∈ exmp1BaseCol 1, res.2 T = 0 ∧
        (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum = 2 ∧
        (res.1.toFinset.filter (fun B ↦ T ∈ B)).card = 2) ∧
      ∀ A ∈ res.1, A ⊆ exmp1BaseCol 1 ∧ A.card = 2 ∧ HasBoundedOverlap 0 A ∧
        CondC1 10 Finset.univ ((exmp1BaseCol 0).val + A.val) ∧
        CondC2 3 Finset.univ ((exmp1BaseCol 0).val + A.val) := by
  have hcol0 : CondC1 10 Finset.univ (exmp1BaseCol 0).val ∧
      CondC2 3 Finset.univ (exmp1BaseCol 0).val := by
    rw [condC1_iff, condC2_iff]
    constructor
    · intro T hT
      simp only [exmp1BaseCol_zero, userStreamCount_finset_val, groupMultiplicity_finset_val,
        Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
      rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro k _
      rw [userStreamCount_finset_val, exmp1BaseCol_zero]
      fin_cases k <;> decide
  have hfeas : ({0, 3} : Finset (Fin 5)) ∈
      linearFeasibleCheck 10 3 Finset.univ (exmp1BaseCol 0).val (exmp1BaseCol 1) ∅ := by
    rw [mem_linearFeasibleCheck_iff]
    refine ⟨by rw [exmp1BaseCol_one]; decide, ?_, ?_⟩
    · rw [condC1_iff]
      intro T hT
      simp only [Finset.empty_val, add_zero, Multiset.mem_add, Multiset.mem_singleton,
        Finset.mem_val, exmp1BaseCol_zero, Finset.mem_insert, Finset.mem_singleton] at hT
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        groupMultiplicity_add, groupMultiplicity_finset_val, userStreamCount_singleton,
        groupMultiplicity_singleton, exmp1BaseCol_zero]
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
    · rw [condC2_iff]
      intro k _
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        userStreamCount_singleton, exmp1BaseCol_zero]
      fin_cases k <;> decide
  have hdl : ([{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] : List (Finset (Fin 5))).toFinset =
      exmp1BaseCol 1 := by
    rw [exmp1BaseCol_one]
    decide
  have hdiv :
      ([{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] : List (Finset (Fin 5))).toFinset.card *
        ((5 * 2) /
          ([{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] : List (Finset (Fin 5))).toFinset.card) =
        5 * 2 := by
    decide
  have hquota := balancedGreedySelection_quota_conservation 10 3 Finset.univ (exmp1BaseCol 0).val
    [{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] 2 5 0 2 15 hcol0 exmp1_greedy_len hdiv
  have hreg := balancedGreedySelection_regular_toFinset 10 3 Finset.univ (exmp1BaseCol 0).val
    [{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] 2 5 0 2 15 hcol0 exmp1_greedy_len
    (by decide) exmp1_greedy_nodup hdiv
  have hsnd := balancedGreedySelection_sound 10 3 Finset.univ (exmp1BaseCol 0).val
    [{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] 2 5 0 2 15 hcol0
  refine ⟨hfeas, exmp1_greedy_len, exmp1_greedy_nodup, exmp1_greedy_toFinset, hreg.1,
    fun T hT ↦ ?_, fun A hA ↦ ?_⟩
  · have hTd : T ∈ ([{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] :
        List (Finset (Fin 5))).toFinset := hdl ▸ hT
    have hq := hquota T hTd
    have hr := hreg.2 T hTd
    have hq_val :
        (5 * 2) / ([{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] :
          List (Finset (Fin 5))).length = 2 := by
      decide
    have hcnt :
        ([{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] :
          List (Finset (Fin 5))).count T = 1 :=
      List.count_eq_one_of_mem (by decide) (List.mem_toFinset.mp hTd)
    have hr_val :
        (5 * 2) / ([{0, 3}, {1, 2}, {0, 4}, {1, 3}, {2, 4}] :
          List (Finset (Fin 5))).toFinset.card = 2 := by
      decide
    rw [hq_val, hcnt, mul_one] at hq
    rw [hr_val] at hr
    exact ⟨hq.1, hq.2, hr⟩
  · rw [hdl] at hsnd
    exact hsnd A hA

private lemma exmp2_greedy_len :
    (balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 0).val
      [{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] 3 5 2 3 15).1.length = 5 := by
  rw [exmp2BaseCol_zero]
  decide

private lemma exmp2_greedy_nodup :
    (balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 0).val
      [{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] 3 5 2 3 15).1.Nodup := by
  rw [exmp2BaseCol_zero]
  decide

private lemma exmp2_greedy_toFinset :
    (balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 0).val
      [{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] 3 5 2 3 15).1.toFinset =
        exmp2Cand 0 := by
  rw [exmp2BaseCol_zero, exmp2Cand_zero]
  decide

/-- Instantiation of Algorithms 1 and 2 on Example 2 (`L = 11, G = 6, m = 3, d = 5, τ = 2, β = 3`):
`{0, 1, 4}` passes `linearFeasibleCheck`, and `balancedGreedySelection` yields `5` distinct
`3`-subsets matching `exmp2Cand 0` with overlap at most `2`, exhausting all quotas and satisfying
`(5, 3, 3)`-regularity and linear decodability. -/
theorem exmp2_greedy_properties :
    ({0, 1, 4} : Finset (Fin 5)) ∈
      linearFeasibleCheck 11 6 Finset.univ (exmp2BaseCol 0).val (exmp2BaseCol 1) ∅ ∧
    let donorList : List (Finset (Fin 5)) :=
      [{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}]
    let res := balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 0).val
      donorList 3 5 2 3 15
    res.1.length = 5 ∧ res.1.Nodup ∧ res.1.toFinset = exmp2Cand 0 ∧
      res.1.toFinset.card = 5 ∧
      (∀ T ∈ exmp2BaseCol 1, res.2 T = 0 ∧
        (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum = 3 ∧
        (res.1.toFinset.filter (fun B ↦ T ∈ B)).card = 3) ∧
      ∀ A ∈ res.1, A ⊆ exmp2BaseCol 1 ∧ A.card = 3 ∧ HasBoundedOverlap 2 A ∧
        CondC1 11 Finset.univ ((exmp2BaseCol 0).val + A.val) ∧
        CondC2 6 Finset.univ ((exmp2BaseCol 0).val + A.val) := by
  have hcol0 : CondC1 11 Finset.univ (exmp2BaseCol 0).val ∧
      CondC2 6 Finset.univ (exmp2BaseCol 0).val := by
    rw [condC1_iff, condC2_iff]
    constructor
    · intro T hT
      simp only [exmp2BaseCol_zero, userStreamCount_finset_val, groupMultiplicity_finset_val,
        Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
      rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro k _
      rw [userStreamCount_finset_val, exmp2BaseCol_zero]
      fin_cases k <;> decide
  have hfeas : ({0, 1, 4} : Finset (Fin 5)) ∈
      linearFeasibleCheck 11 6 Finset.univ (exmp2BaseCol 0).val (exmp2BaseCol 1) ∅ := by
    rw [mem_linearFeasibleCheck_iff]
    refine ⟨by rw [exmp2BaseCol_one]; decide, ?_, ?_⟩
    · rw [condC1_iff]
      intro T hT
      simp only [Finset.empty_val, add_zero, Multiset.mem_add, Multiset.mem_singleton,
        Finset.mem_val, exmp2BaseCol_zero, Finset.mem_insert, Finset.mem_singleton] at hT
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        groupMultiplicity_add, groupMultiplicity_finset_val, userStreamCount_singleton,
        groupMultiplicity_singleton, exmp2BaseCol_zero]
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
    · rw [condC2_iff]
      intro k _
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        userStreamCount_singleton, exmp2BaseCol_zero]
      fin_cases k <;> decide
  have hdl : ([{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] :
      List (Finset (Fin 5))).toFinset = exmp2BaseCol 1 := by
    rw [exmp2BaseCol_one]
    decide
  have hdiv :
      ([{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] :
        List (Finset (Fin 5))).toFinset.card *
        ((5 * 3) /
          ([{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] :
            List (Finset (Fin 5))).toFinset.card) =
        5 * 3 := by
    decide
  have hquota := balancedGreedySelection_quota_conservation 11 6 Finset.univ (exmp2BaseCol 0).val
    [{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] 3 5 2 3 15 hcol0
    exmp2_greedy_len hdiv
  have hreg := balancedGreedySelection_regular_toFinset 11 6 Finset.univ (exmp2BaseCol 0).val
    [{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] 3 5 2 3 15 hcol0
    exmp2_greedy_len (by decide) exmp2_greedy_nodup hdiv
  have hsnd := balancedGreedySelection_sound 11 6 Finset.univ (exmp2BaseCol 0).val
    [{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] 3 5 2 3 15 hcol0
  refine ⟨hfeas, exmp2_greedy_len, exmp2_greedy_nodup, exmp2_greedy_toFinset, hreg.1,
    fun T hT ↦ ?_, fun A hA ↦ ?_⟩
  · have hTd : T ∈ ([{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] :
        List (Finset (Fin 5))).toFinset := hdl ▸ hT
    have hq := hquota T hTd
    have hr := hreg.2 T hTd
    have hq_val :
        (5 * 3) / ([{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] :
          List (Finset (Fin 5))).length = 3 := by
      decide
    have hcnt :
        ([{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] :
          List (Finset (Fin 5))).count T = 1 :=
      List.count_eq_one_of_mem (by decide) (List.mem_toFinset.mp hTd)
    have hr_val :
        (5 * 3) / ([{0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4}, {0, 2, 4}] :
          List (Finset (Fin 5))).toFinset.card = 3 := by
      decide
    rw [hq_val, hcnt, mul_one] at hq
    rw [hr_val] at hr
    exact ⟨hq.1, hq.2, hr⟩
  · rw [hdl] at hsnd
    exact hsnd A hA

private lemma exmp1_greedy_col1_len :
    (balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 1).val
      [{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] 2 5 0 2 15).1.length = 5 := by
  rw [exmp1BaseCol_one]
  decide

private lemma exmp1_greedy_col1_nodup :
    (balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 1).val
      [{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] 2 5 0 2 15).1.Nodup := by
  rw [exmp1BaseCol_one]
  decide

private lemma exmp1_greedy_col1_toFinset :
    (balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 1).val
      [{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] 2 5 0 2 15).1.toFinset = exmp1Cand 1 := by
  rw [exmp1BaseCol_one, exmp1Cand_one]
  decide

/-- Instantiation of Algorithms 1 and 2 on Example 1 column 2 (`L = 10, G = 3, m = 2, d = 5,
τ = 0, β = 2`): `{0, 1}` passes `linearFeasibleCheck`, and `balancedGreedySelection` yields `5`
distinct pairwise-disjoint `2`-subsets matching `exmp1Cand 1`, exhausting all quotas and satisfying
`(5, 2, 2)`-regularity and linear decodability. -/
theorem exmp1_greedy_col1_properties :
    ({0, 1} : Finset (Fin 5)) ∈
      linearFeasibleCheck 10 3 Finset.univ (exmp1BaseCol 1).val (exmp1BaseCol 0) ∅ ∧
    let donorList : List (Finset (Fin 5)) := [{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}]
    let res := balancedGreedySelection 10 3 Finset.univ (exmp1BaseCol 1).val
      donorList 2 5 0 2 15
    res.1.length = 5 ∧ res.1.Nodup ∧ res.1.toFinset = exmp1Cand 1 ∧
      res.1.toFinset.card = 5 ∧
      (∀ T ∈ exmp1BaseCol 0, res.2 T = 0 ∧
        (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum = 2 ∧
        (res.1.toFinset.filter (fun B ↦ T ∈ B)).card = 2) ∧
      ∀ A ∈ res.1, A ⊆ exmp1BaseCol 0 ∧ A.card = 2 ∧ HasBoundedOverlap 0 A ∧
        CondC1 10 Finset.univ ((exmp1BaseCol 1).val + A.val) ∧
        CondC2 3 Finset.univ ((exmp1BaseCol 1).val + A.val) := by
  have hcol1 : CondC1 10 Finset.univ (exmp1BaseCol 1).val ∧
      CondC2 3 Finset.univ (exmp1BaseCol 1).val := by
    rw [condC1_iff, condC2_iff]
    constructor
    · intro T hT
      simp only [exmp1BaseCol_one, userStreamCount_finset_val, groupMultiplicity_finset_val,
        Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
      rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro k _
      rw [userStreamCount_finset_val, exmp1BaseCol_one]
      fin_cases k <;> decide
  have hfeas : ({0, 1} : Finset (Fin 5)) ∈
      linearFeasibleCheck 10 3 Finset.univ (exmp1BaseCol 1).val (exmp1BaseCol 0) ∅ := by
    rw [mem_linearFeasibleCheck_iff]
    refine ⟨by rw [exmp1BaseCol_zero]; decide, ?_, ?_⟩
    · rw [condC1_iff]
      intro T hT
      simp only [Finset.empty_val, add_zero, Multiset.mem_add, Multiset.mem_singleton,
        Finset.mem_val, exmp1BaseCol_one, Finset.mem_insert, Finset.mem_singleton] at hT
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        groupMultiplicity_add, groupMultiplicity_finset_val, userStreamCount_singleton,
        groupMultiplicity_singleton, exmp1BaseCol_one]
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
    · rw [condC2_iff]
      intro k _
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        userStreamCount_singleton, exmp1BaseCol_one]
      fin_cases k <;> decide
  have hdl : ([{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] : List (Finset (Fin 5))).toFinset =
      exmp1BaseCol 0 := by
    rw [exmp1BaseCol_zero]
    decide
  have hdiv :
      ([{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] : List (Finset (Fin 5))).toFinset.card *
        ((5 * 2) /
          ([{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] : List (Finset (Fin 5))).toFinset.card) =
        5 * 2 := by
    decide
  have hquota := balancedGreedySelection_quota_conservation 10 3 Finset.univ (exmp1BaseCol 1).val
    [{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] 2 5 0 2 15 hcol1 exmp1_greedy_col1_len hdiv
  have hreg := balancedGreedySelection_regular_toFinset 10 3 Finset.univ (exmp1BaseCol 1).val
    [{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] 2 5 0 2 15 hcol1 exmp1_greedy_col1_len
    (by decide) exmp1_greedy_col1_nodup hdiv
  have hsnd := balancedGreedySelection_sound 10 3 Finset.univ (exmp1BaseCol 1).val
    [{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] 2 5 0 2 15 hcol1
  refine ⟨hfeas, exmp1_greedy_col1_len, exmp1_greedy_col1_nodup, exmp1_greedy_col1_toFinset,
    hreg.1, fun T hT ↦ ?_, fun A hA ↦ ?_⟩
  · have hTd : T ∈ ([{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] :
        List (Finset (Fin 5))).toFinset := hdl ▸ hT
    have hq := hquota T hTd
    have hr := hreg.2 T hTd
    have hq_val :
        (5 * 2) / ([{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] :
          List (Finset (Fin 5))).length = 2 := by
      decide
    have hcnt :
        ([{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] :
          List (Finset (Fin 5))).count T = 1 :=
      List.count_eq_one_of_mem (by decide) (List.mem_toFinset.mp hTd)
    have hr_val :
        (5 * 2) / ([{0, 1}, {2, 3}, {1, 4}, {0, 2}, {3, 4}] :
          List (Finset (Fin 5))).toFinset.card = 2 := by
      decide
    rw [hq_val, hcnt, mul_one] at hq
    rw [hr_val] at hr
    exact ⟨hq.1, hq.2, hr⟩
  · rw [hdl] at hsnd
    exact hsnd A hA

private lemma exmp2_greedy_col1_len :
    (balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 1).val
      [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] 3 5 2 3 15).1.length = 5 := by
  rw [exmp2BaseCol_one]
  decide

private lemma exmp2_greedy_col1_nodup :
    (balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 1).val
      [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] 3 5 2 3 15).1.Nodup := by
  rw [exmp2BaseCol_one]
  decide

private lemma exmp2_greedy_col1_toFinset :
    (balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 1).val
      [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] 3 5 2 3 15).1.toFinset =
        exmp2Cand 1 := by
  rw [exmp2BaseCol_one, exmp2Cand_one]
  decide

/-- Instantiation of Algorithms 1 and 2 on Example 2 column 2 (`L = 11, G = 6, m = 3, d = 5,
τ = 2, β = 3`): `{0, 1, 2}` passes `linearFeasibleCheck`, and `balancedGreedySelection` yields `5`
distinct `3`-subsets matching `exmp2Cand 1` with overlap at most `2`, exhausting all quotas and
satisfying `(5, 3, 3)`-regularity and linear decodability. -/
theorem exmp2_greedy_col1_properties :
    ({0, 1, 2} : Finset (Fin 5)) ∈
      linearFeasibleCheck 11 6 Finset.univ (exmp2BaseCol 1).val (exmp2BaseCol 0) ∅ ∧
    let donorList : List (Finset (Fin 5)) :=
      [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}]
    let res := balancedGreedySelection 11 6 Finset.univ (exmp2BaseCol 1).val
      donorList 3 5 2 3 15
    res.1.length = 5 ∧ res.1.Nodup ∧ res.1.toFinset = exmp2Cand 1 ∧
      res.1.toFinset.card = 5 ∧
      (∀ T ∈ exmp2BaseCol 0, res.2 T = 0 ∧
        (res.1.map (fun B ↦ if T ∈ B then 1 else 0)).sum = 3 ∧
        (res.1.toFinset.filter (fun B ↦ T ∈ B)).card = 3) ∧
      ∀ A ∈ res.1, A ⊆ exmp2BaseCol 0 ∧ A.card = 3 ∧ HasBoundedOverlap 2 A ∧
        CondC1 11 Finset.univ ((exmp2BaseCol 1).val + A.val) ∧
        CondC2 6 Finset.univ ((exmp2BaseCol 1).val + A.val) := by
  have hcol1 : CondC1 11 Finset.univ (exmp2BaseCol 1).val ∧
      CondC2 6 Finset.univ (exmp2BaseCol 1).val := by
    rw [condC1_iff, condC2_iff]
    constructor
    · intro T hT
      simp only [exmp2BaseCol_one, userStreamCount_finset_val, groupMultiplicity_finset_val,
        Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
      rcases hT with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro k _
      rw [userStreamCount_finset_val, exmp2BaseCol_one]
      fin_cases k <;> decide
  have hfeas : ({0, 1, 2} : Finset (Fin 5)) ∈
      linearFeasibleCheck 11 6 Finset.univ (exmp2BaseCol 1).val (exmp2BaseCol 0) ∅ := by
    rw [mem_linearFeasibleCheck_iff]
    refine ⟨by rw [exmp2BaseCol_zero]; decide, ?_, ?_⟩
    · rw [condC1_iff]
      intro T hT
      simp only [Finset.empty_val, add_zero, Multiset.mem_add, Multiset.mem_singleton,
        Finset.mem_val, exmp2BaseCol_one, Finset.mem_insert, Finset.mem_singleton] at hT
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        groupMultiplicity_add, groupMultiplicity_finset_val, userStreamCount_singleton,
        groupMultiplicity_singleton, exmp2BaseCol_one]
      rcases hT with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide
    · rw [condC2_iff]
      intro k _
      simp only [Finset.empty_val, add_zero, userStreamCount_add, userStreamCount_finset_val,
        userStreamCount_singleton, exmp2BaseCol_one]
      fin_cases k <;> decide
  have hdl : ([{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] :
      List (Finset (Fin 5))).toFinset = exmp2BaseCol 0 := by
    rw [exmp2BaseCol_zero]
    decide
  have hdiv :
      ([{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] :
        List (Finset (Fin 5))).toFinset.card *
        ((5 * 3) /
          ([{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] :
            List (Finset (Fin 5))).toFinset.card) =
        5 * 3 := by
    decide
  have hquota := balancedGreedySelection_quota_conservation 11 6 Finset.univ (exmp2BaseCol 1).val
    [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] 3 5 2 3 15 hcol1
    exmp2_greedy_col1_len hdiv
  have hreg := balancedGreedySelection_regular_toFinset 11 6 Finset.univ (exmp2BaseCol 1).val
    [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] 3 5 2 3 15 hcol1
    exmp2_greedy_col1_len (by decide) exmp2_greedy_col1_nodup hdiv
  have hsnd := balancedGreedySelection_sound 11 6 Finset.univ (exmp2BaseCol 1).val
    [{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] 3 5 2 3 15 hcol1
  refine ⟨hfeas, exmp2_greedy_col1_len, exmp2_greedy_col1_nodup, exmp2_greedy_col1_toFinset,
    hreg.1, fun T hT ↦ ?_, fun A hA ↦ ?_⟩
  · have hTd : T ∈ ([{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] :
        List (Finset (Fin 5))).toFinset := hdl ▸ hT
    have hq := hquota T hTd
    have hr := hreg.2 T hTd
    have hq_val :
        (5 * 3) / ([{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] :
          List (Finset (Fin 5))).length = 3 := by
      decide
    have hcnt :
        ([{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] :
          List (Finset (Fin 5))).count T = 1 :=
      List.count_eq_one_of_mem (by decide) (List.mem_toFinset.mp hTd)
    have hr_val :
        (5 * 3) / ([{0, 1, 2}, {0, 1, 3}, {2, 3, 4}, {1, 2, 4}, {0, 3, 4}] :
          List (Finset (Fin 5))).toFinset.card = 3 := by
      decide
    rw [hq_val, hcnt, mul_one] at hq
    rw [hr_val] at hr
    exact ⟨hq.1, hq.2, hr⟩
  · rw [hdl] at hsnd
    exact hsnd A hA

end Papers.arxiv_2603_06534
