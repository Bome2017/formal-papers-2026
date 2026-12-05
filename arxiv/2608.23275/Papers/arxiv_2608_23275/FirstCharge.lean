module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.HardPartners

import Mathlib.Tactic.FinCases

/-!
# First Discharging Step and Lemma 3

This module formalizes the initial charge `charge₀`, the first discharging rule `charge₁`, the
charge-conservation identity, incoming and outgoing flow bounds, and Lemma 3 from Section 3 of
Wu and Grünewald (`arXiv:2608.23275v1`) under
standard Lean axioms:

* `Papers.arxiv_2608_23275.charge₀`, `Papers.arxiv_2608_23275.IsSixOrPartner`,
  `Papers.arxiv_2608_23275.sendsOutCharge₁`, `Papers.arxiv_2608_23275.sendsInCharge₁`,
  `Papers.arxiv_2608_23275.step1Flow`, `Papers.arxiv_2608_23275.charge₁`: initial charge and
  Step 1 discharging flow on `splitVertexSet r S`.
* `Papers.arxiv_2608_23275.sum_charge₁_eq_sum_charge₀`: total charge conservation under Step 1.
* `Papers.arxiv_2608_23275.min_four_sub_deg_le_charge₁`,
  `Papers.arxiv_2608_23275.min_five_sub_deg_le_charge₁`: lower bounds on `charge₁`.
* `Papers.arxiv_2608_23275.charge₀_le_charge₁_of_isPartner`: Lemma 3(ii), partners do not lose
  charge in Step 1.
* `Papers.arxiv_2608_23275.isHardSixVertex_of_charge₁_neg`: Lemma 3(i), when
  `2 ≤ #A ≤ #X - 2`, `charge₁ r S A < 0` implies `IsHardSixVertex r S A`.

## Source correspondence

`2-wc_0726.tex`:

* Section 3, L196: `charge₀`, `IsSixOrPartner`, `sendsOutCharge₁`, `sendsInCharge₁`, `step1Flow`,
  `charge₁`, `sum_charge₁_eq_sum_charge₀`.
* Section 3, Lemma 3(i)–(ii) (, L198–220):
  `isHardSixVertex_of_charge₁_neg`, `charge₀_le_charge₁_of_isPartner`.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section FirstChargeDefs

variable {α : Type*} [DecidableEq α]

/-- Initial vertex charge `C₀(A) = 5 - d(A)`. -/
def charge₀ {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : ℤ :=
  (5 : ℤ) - (deg r S A : ℤ)

/-- Definitional unfolding of `charge₀`. -/
lemma charge₀_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    charge₀ r S A = (5 : ℤ) - (deg r S A : ℤ) := by
  rfl

/-- Predicate expressing that `A` is a 6-vertex or a partner of some hard 6-vertex. -/
def IsSixOrPartner {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : Prop :=
  IsSixVertex r S A ∨ ∃ H, IsPartner r S H A

/-- Definitional unfolding of `IsSixOrPartner`. -/
lemma isSixOrPartner_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    IsSixOrPartner r S A = (IsSixVertex r S A ∨ ∃ H, IsPartner r S H A) := by
  rfl

/-- Characterization of `IsSixOrPartner`. -/
@[simp]
theorem isSixOrPartner_iff {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    IsSixOrPartner r S A ↔ IsSixVertex r S A ∨ ∃ H, IsPartner r S H A :=
  Iff.rfl

/-- Every vertex satisfying `IsSixOrPartner` belongs to `splitVertexSet r S`. -/
theorem IsSixOrPartner.mem_splitVertexSet {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (h : IsSixOrPartner r S A) : A ∈ splitVertexSet r S := by
  rcases h with h6 | ⟨_, hp⟩
  · exact h6.mem_splitVertexSet
  · exact hp.mem_splitVertexSet

/-- Out-neighbour discharging condition in Step 1: `B` sends 1 unit of charge to its unique
out-neighbour `A = insert b B` when `outDeg r S B = 1` and `IsSixOrPartner r S A`. -/
def sendsOutCharge₁ {X : Finset α} (r : α) (S : SplitSystem X) (B A : Finset α) : Prop :=
  B ∈ splitVertexSet r S ∧ A ∈ splitVertexSet r S ∧
  outDeg r S B = 1 ∧ IsSixOrPartner r S A ∧
  ∃ b ∈ X.erase r \ B, A = insert b B

/-- Definitional unfolding of `sendsOutCharge₁`. -/
lemma sendsOutCharge₁_def {X : Finset α} (r : α) (S : SplitSystem X) (B A : Finset α) :
    sendsOutCharge₁ r S B A =
      (B ∈ splitVertexSet r S ∧ A ∈ splitVertexSet r S ∧
       outDeg r S B = 1 ∧ IsSixOrPartner r S A ∧
       ∃ b ∈ X.erase r \ B, A = insert b B) := by
  rfl

/-- In-neighbour discharging condition in Step 1: `B` sends 1 unit of charge to its unique
in-neighbour `A = B.erase a` when `inDeg r S B = 1` and `IsSixOrPartner r S A`. -/
def sendsInCharge₁ {X : Finset α} (r : α) (S : SplitSystem X) (B A : Finset α) : Prop :=
  B ∈ splitVertexSet r S ∧ A ∈ splitVertexSet r S ∧
  inDeg r S B = 1 ∧ IsSixOrPartner r S A ∧
  ∃ a ∈ B, A = B.erase a

/-- Definitional unfolding of `sendsInCharge₁`. -/
lemma sendsInCharge₁_def {X : Finset α} (r : α) (S : SplitSystem X) (B A : Finset α) :
    sendsInCharge₁ r S B A =
      (B ∈ splitVertexSet r S ∧ A ∈ splitVertexSet r S ∧
       inDeg r S B = 1 ∧ IsSixOrPartner r S A ∧
       ∃ a ∈ B, A = B.erase a) := by
  rfl

/-- Total charge sent from `B` to `A` in Step 1. -/
noncomputable def step1Flow {X : Finset α} (r : α) (S : SplitSystem X)
    (B A : Finset α) : ℤ := by
  classical
  exact (if sendsOutCharge₁ r S B A then 1 else 0) +
    (if sendsInCharge₁ r S B A then 1 else 0)

/-- Characterization of `step1Flow` under arbitrary decidability instances. -/
lemma step1Flow_def {X : Finset α} (r : α) (S : SplitSystem X) (B A : Finset α)
    [Decidable (sendsOutCharge₁ r S B A)] [Decidable (sendsInCharge₁ r S B A)] :
    step1Flow r S B A =
      (if sendsOutCharge₁ r S B A then 1 else 0) +
        (if sendsInCharge₁ r S B A then 1 else 0) := by
  dsimp only [step1Flow]
  by_cases h1 : sendsOutCharge₁ r S B A <;> by_cases h2 : sendsInCharge₁ r S B A <;> simp [h1, h2]

/-- Step-1 flow is always nonnegative. -/
theorem step1Flow_nonneg {X : Finset α} (r : α) (S : SplitSystem X) (B A : Finset α) :
    0 ≤ step1Flow r S B A := by
  classical
  rw [step1Flow_def]
  split_ifs <;> norm_num

/-- Charge `C₁(A)` after the first discharging step. -/
noncomputable def charge₁ {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : ℤ :=
  charge₀ r S A + ∑ B ∈ splitVertexSet r S, step1Flow r S B A -
    ∑ B ∈ splitVertexSet r S, step1Flow r S A B

/-- Definitional unfolding of `charge₁`. -/
lemma charge₁_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    charge₁ r S A =
      charge₀ r S A + ∑ B ∈ splitVertexSet r S, step1Flow r S B A -
        ∑ B ∈ splitVertexSet r S, step1Flow r S A B := by
  rfl

/-- Step 1 discharging conserves total charge over `splitVertexSet r S`. -/
theorem sum_charge₁_eq_sum_charge₀ {X : Finset α} (r : α) (S : SplitSystem X) :
    ∑ A ∈ splitVertexSet r S, charge₁ r S A =
      ∑ A ∈ splitVertexSet r S, charge₀ r S A := by
  simp_rw [charge₁_def, sum_sub_distrib, sum_add_distrib]
  have hswap :
      (∑ A ∈ splitVertexSet r S, ∑ B ∈ splitVertexSet r S, step1Flow r S B A) =
        ∑ A ∈ splitVertexSet r S, ∑ B ∈ splitVertexSet r S, step1Flow r S A B := by
    rw [Finset.sum_comm]
  omega

end FirstChargeDefs

section FlowCharacterization

variable {α : Type*} [DecidableEq α]

private lemma subset_erase_of_mem_splitVertexSet' {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : A ∈ splitVertexSet r S) : A ⊆ X.erase r := by
  by_cases hr : r ∈ X
  · exact subset_erase_of_mem_splitVertexSet hr hA
  · rcases mem_splitVertexSet.mp hA with ⟨s, _, rfl⟩
    rcases s.isSplit with ⟨C, hC, hs⟩
    have hnotC : r ∉ C := fun h ↦ hr (hC h)
    have hnotXC : r ∉ X \ C := fun h ↦ hr (sdiff_subset h)
    have hempty : s.avoiding r = ∅ := by
      rw [Split.avoiding_def, hs]
      simp [hnotC, hnotXC]
    rw [hempty]
    exact empty_subset _

private lemma eq_of_sendsOutCharge₁ {X : Finset α} {r : α} {S : SplitSystem X}
    {B A₁ A₂ : Finset α}
    (h1 : sendsOutCharge₁ r S B A₁) (h2 : sendsOutCharge₁ r S B A₂) : A₁ = A₂ := by
  rcases h1 with ⟨_, hA1, hout, _, b₁, hb₁, rfl⟩
  rcases h2 with ⟨_, hA2, _, _, b₂, hb₂, rfl⟩
  have hm1 : b₁ ∈ (X.erase r \ B).filter fun b ↦ insert b B ∈ splitVertexSet r S :=
    mem_filter.mpr ⟨hb₁, hA1⟩
  have hm2 : b₂ ∈ (X.erase r \ B).filter fun b ↦ insert b B ∈ splitVertexSet r S :=
    mem_filter.mpr ⟨hb₂, hA2⟩
  have hle1 : #((X.erase r \ B).filter fun b ↦ insert b B ∈ splitVertexSet r S) ≤ 1 := by
    rw [← outDeg_def, hout]
  have hb_eq : b₁ = b₂ := card_le_one.mp hle1 b₁ hm1 b₂ hm2
  rw [hb_eq]

private lemma eq_of_sendsInCharge₁ {X : Finset α} {r : α} {S : SplitSystem X}
    {B A₁ A₂ : Finset α}
    (h1 : sendsInCharge₁ r S B A₁) (h2 : sendsInCharge₁ r S B A₂) : A₁ = A₂ := by
  rcases h1 with ⟨_, hA1, hin, _, a₁, ha₁, rfl⟩
  rcases h2 with ⟨_, hA2, _, _, a₂, ha₂, rfl⟩
  have hm1 : a₁ ∈ B.filter fun a ↦ B.erase a ∈ splitVertexSet r S :=
    mem_filter.mpr ⟨ha₁, hA1⟩
  have hm2 : a₂ ∈ B.filter fun a ↦ B.erase a ∈ splitVertexSet r S :=
    mem_filter.mpr ⟨ha₂, hA2⟩
  have hle1 : #(B.filter fun a ↦ B.erase a ∈ splitVertexSet r S) ≤ 1 := by
    rw [← inDeg_def, hin]
  have ha_eq : a₁ = a₂ := card_le_one.mp hle1 a₁ hm1 a₂ hm2
  rw [ha_eq]

/-- Total out-neighbour charge sent by `B` in Step 1 is at most `1`. -/
theorem outFlow₁_le_one {X : Finset α} (r : α) (S : SplitSystem X) (B : Finset α)
    [DecidablePred (sendsOutCharge₁ r S B)] :
    ∑ A ∈ splitVertexSet r S, (if sendsOutCharge₁ r S B A then (1 : ℤ) else 0) ≤ 1 := by
  have hsum :
      (∑ A ∈ splitVertexSet r S, (if sendsOutCharge₁ r S B A then (1 : ℤ) else 0)) =
        (((splitVertexSet r S).filter (fun A ↦ sendsOutCharge₁ r S B A)).card : ℤ) := by
    rw [← sum_boole]
  rw [hsum]
  have hle : ((splitVertexSet r S).filter (fun A ↦ sendsOutCharge₁ r S B A)).card ≤ 1 := by
    rw [card_le_one]
    intro A₁ h1 A₂ h2
    exact eq_of_sendsOutCharge₁ (mem_filter.mp h1).2 (mem_filter.mp h2).2
  exact_mod_cast hle

/-- If `outDeg r S B ≠ 1`, `B` sends `0` out-neighbour charge in Step 1. -/
theorem outFlow₁_eq_zero_of_outDeg_ne_one {X : Finset α} {r : α} {S : SplitSystem X}
    {B : Finset α} (h : outDeg r S B ≠ 1)
    [DecidablePred (sendsOutCharge₁ r S B)] :
    ∑ A ∈ splitVertexSet r S, (if sendsOutCharge₁ r S B A then (1 : ℤ) else 0) = 0 := by
  refine sum_eq_zero fun A _ ↦ ?_
  rw [ite_eq_right_iff]
  intro hs
  exact absurd hs.2.2.1 h

/-- Total in-neighbour charge sent by `B` in Step 1 is at most `1`. -/
theorem inFlow₁_le_one {X : Finset α} (r : α) (S : SplitSystem X) (B : Finset α)
    [DecidablePred (sendsInCharge₁ r S B)] :
    ∑ A ∈ splitVertexSet r S, (if sendsInCharge₁ r S B A then (1 : ℤ) else 0) ≤ 1 := by
  have hsum :
      (∑ A ∈ splitVertexSet r S, (if sendsInCharge₁ r S B A then (1 : ℤ) else 0)) =
        (((splitVertexSet r S).filter (fun A ↦ sendsInCharge₁ r S B A)).card : ℤ) := by
    rw [← sum_boole]
  rw [hsum]
  have hle : ((splitVertexSet r S).filter (fun A ↦ sendsInCharge₁ r S B A)).card ≤ 1 := by
    rw [card_le_one]
    intro A₁ h1 A₂ h2
    exact eq_of_sendsInCharge₁ (mem_filter.mp h1).2 (mem_filter.mp h2).2
  exact_mod_cast hle

/-- If `inDeg r S B ≠ 1`, `B` sends `0` in-neighbour charge in Step 1. -/
theorem inFlow₁_eq_zero_of_inDeg_ne_one {X : Finset α} {r : α} {S : SplitSystem X}
    {B : Finset α} (h : inDeg r S B ≠ 1)
    [DecidablePred (sendsInCharge₁ r S B)] :
    ∑ A ∈ splitVertexSet r S, (if sendsInCharge₁ r S B A then (1 : ℤ) else 0) = 0 := by
  refine sum_eq_zero fun A _ ↦ ?_
  rw [ite_eq_right_iff]
  intro hs
  exact absurd hs.2.2.1 h

/-- Total charge sent out by `A` in Step 1 is at most `2`. -/
theorem sent₁_le_two {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    ∑ B ∈ splitVertexSet r S, step1Flow r S A B ≤ 2 := by
  classical
  simp_rw [step1Flow_def]
  rw [sum_add_distrib]
  linarith [outFlow₁_le_one r S A, inFlow₁_le_one r S A]

/-- If `deg r S A ≠ 2`, then `A` sends at most `1` unit of charge in Step 1. -/
theorem sent₁_le_one_of_deg_ne_two {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (h : deg r S A ≠ 2) :
    ∑ B ∈ splitVertexSet r S, step1Flow r S A B ≤ 1 := by
  classical
  simp_rw [step1Flow_def]
  rw [sum_add_distrib]
  by_cases hout : outDeg r S A = 1
  · have hin : inDeg r S A ≠ 1 := by
      rw [deg_def] at h
      omega
    rw [inFlow₁_eq_zero_of_inDeg_ne_one hin]
    linarith [outFlow₁_le_one r S A]
  · rw [outFlow₁_eq_zero_of_outDeg_ne_one hout]
    linarith [inFlow₁_le_one r S A]

/-- If `outDeg r S A ≠ 1` and `inDeg r S A ≠ 1`, then `A` sends `0` charge in Step 1. -/
theorem sent₁_eq_zero_of_ne_one {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hout : outDeg r S A ≠ 1) (hin : inDeg r S A ≠ 1) :
    ∑ B ∈ splitVertexSet r S, step1Flow r S A B = 0 := by
  classical
  simp_rw [step1Flow_def]
  rw [sum_add_distrib, outFlow₁_eq_zero_of_outDeg_ne_one hout,
    inFlow₁_eq_zero_of_inDeg_ne_one hin, add_zero]

/-- Total charge received by `A` in Step 1 is nonnegative. -/
theorem recv₁_nonneg {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    0 ≤ ∑ B ∈ splitVertexSet r S, step1Flow r S B A :=
  sum_nonneg fun B _ ↦ step1Flow_nonneg r S B A

/-- If `A` is neither a 6-vertex nor a partner of a hard 6-vertex, `A` receives `0` charge in
Step 1. -/
theorem recv₁_eq_zero_of_not_isSixOrPartner {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (h : ¬ IsSixOrPartner r S A) :
    ∑ B ∈ splitVertexSet r S, step1Flow r S B A = 0 := by
  classical
  refine sum_eq_zero fun B _ ↦ ?_
  rw [step1Flow_def]
  have h1 : ¬ sendsOutCharge₁ r S B A := fun hs ↦ h hs.2.2.2.1
  have h2 : ¬ sendsInCharge₁ r S B A := fun hs ↦ h hs.2.2.2.1
  simp [h1, h2]

/-- If `IsSixOrPartner r S A` and `A.erase a` is an in-neighbour of `A` with out-degree `1`, then
`A` receives at least `1` unit of charge in Step 1. -/
theorem recv₁_pos_of_erase_outDeg_eq_one {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsSixOrPartner r S A) {a : α} (ha : a ∈ A)
    (hAer : A.erase a ∈ splitVertexSet r S) (hout : outDeg r S (A.erase a) = 1) :
    1 ≤ ∑ B ∈ splitVertexSet r S, step1Flow r S B A := by
  classical
  have haX : a ∈ X.erase r := subset_erase_of_mem_splitVertexSet' hA.mem_splitVertexSet ha
  have hs : sendsOutCharge₁ r S (A.erase a) A :=
    ⟨hAer, hA.mem_splitVertexSet, hout, hA, a,
      mem_sdiff.mpr ⟨haX, notMem_erase a A⟩, (insert_erase ha).symm⟩
  have hflow : 1 ≤ step1Flow r S (A.erase a) A := by
    rw [step1Flow_def]
    split_ifs <;> omega
  exact hflow.trans (single_le_sum (fun B _ ↦ step1Flow_nonneg r S B A) hAer)

/-- If `IsSixOrPartner r S A` and `insert b A` is an out-neighbour of `A` with in-degree `1`, then
`A` receives at least `1` unit of charge in Step 1. -/
theorem recv₁_pos_of_insert_inDeg_eq_one {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} (hA : IsSixOrPartner r S A) {b : α} (hb : b ∈ X.erase r \ A)
    (hins : insert b A ∈ splitVertexSet r S) (hin : inDeg r S (insert b A) = 1) :
    1 ≤ ∑ B ∈ splitVertexSet r S, step1Flow r S B A := by
  classical
  have hbA : b ∉ A := (mem_sdiff.mp hb).2
  have hs : sendsInCharge₁ r S (insert b A) A :=
    ⟨hins, hA.mem_splitVertexSet, hin, hA, b, mem_insert_self b A, (erase_insert hbA).symm⟩
  have hflow : 1 ≤ step1Flow r S (insert b A) A := by
    rw [step1Flow_def]
    split_ifs <;> omega
  exact hflow.trans (single_le_sum (fun B _ ↦ step1Flow_nonneg r S B A) hins)

/-- Unconditional lower bound `min 0 (4 - deg r S A) ≤ charge₁ r S A`. -/
theorem min_four_sub_deg_le_charge₁ {X : Finset α} (r : α) (S : SplitSystem X)
    (A : Finset α) :
    min (0 : ℤ) (4 - (deg r S A : ℤ)) ≤ charge₁ r S A := by
  rw [charge₁_def, charge₀_def]
  have hrecv := recv₁_nonneg r S A
  by_cases hdeg : deg r S A = 2
  · have hsent := sent₁_le_two r S A
    have h4 : (min (0 : ℤ) (4 - (deg r S A : ℤ))) ≤ 0 := min_le_left _ _
    omega
  · have hsent := sent₁_le_one_of_deg_ne_two hdeg
    have h4 : (min (0 : ℤ) (4 - (deg r S A : ℤ))) ≤ 4 - (deg r S A : ℤ) := min_le_right _ _
    omega

/-- Layer lower bound `min 0 (5 - deg r S A) ≤ charge₁ r S A` when `2 ≤ #A ≤ #X - 2`. -/
theorem min_five_sub_deg_le_charge₁ {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    (h2 : 2 ≤ #A) (hup : #A ≤ #X - 2) :
    min (0 : ℤ) (5 - (deg r S A : ℤ)) ≤ charge₁ r S A := by
  have hout3 := outDeg_le_three_of_one_lt_card hr hS hA (by omega)
  have hin3 := inDeg_le_three_of_card_lt_sub_one hr hS hA (by omega)
  by_cases h4 : deg r S A ≤ 4
  · have hmin4 : (0 : ℤ) ≤ min (0 : ℤ) (4 - (deg r S A : ℤ)) := by omega
    have hc := min_four_sub_deg_le_charge₁ r S A
    have hmin5 : min (0 : ℤ) (5 - (deg r S A : ℤ)) ≤ 0 := min_le_left _ _
    omega
  · have hout_ne : outDeg r S A ≠ 1 := by
      rw [deg_def] at h4
      omega
    have hin_ne : inDeg r S A ≠ 1 := by
      rw [deg_def] at h4
      omega
    rw [charge₁_def, charge₀_def, sent₁_eq_zero_of_ne_one hout_ne hin_ne]
    have hrecv := recv₁_nonneg r S A
    have hmin5 : min (0 : ℤ) (5 - (deg r S A : ℤ)) ≤ 5 - (deg r S A : ℤ) := min_le_right _ _
    omega

end FlowCharacterization

section FirstChargeLemma

private lemma nodup_two_four {α : Type*} {x₁ x₂ z₁ z₂ z₃ z₄ : α}
    (hx : x₁ ≠ x₂) (hz : [z₁, z₂, z₃, z₄].Nodup)
    (h1 : x₁ ≠ z₁ ∧ x₁ ≠ z₂ ∧ x₁ ≠ z₃ ∧ x₁ ≠ z₄)
    (h2 : x₂ ≠ z₁ ∧ x₂ ≠ z₂ ∧ x₂ ≠ z₃ ∧ x₂ ≠ z₄) :
    [x₁, x₂, z₁, z₂, z₃, z₄].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hz ⊢
  exact ⟨⟨hx, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩,
    ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩, hz⟩

private lemma fin3_other_two (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  fin_cases i <;>
    first | exact ⟨1, 2, by decide⟩ | exact ⟨0, 2, by decide⟩ | exact ⟨0, 1, by decide⟩

private lemma fin3_third_of_ne {x y : Fin 3} (hxy : x ≠ y) :
    ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by
  fin_cases x <;> fin_cases y <;>
    first | contradiction | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

private lemma inj_vec3 {α : Type*} {x₀ x₁ x₂ : α} (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) : Injective ![x₀, x₁, x₂] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h12 |
      exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h12

variable {α : Type*} [DecidableEq α]

private lemma notMem_insert_of_ne {x y : α} {B : Finset α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ insert y B :=
  fun h ↦ hx ((mem_insert.mp h).resolve_left hxy)

private lemma notMem_insert_erase {x y z : α} {B : Finset α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ insert y (B.erase z) :=
  notMem_insert_of_ne hxy fun h ↦ hx (mem_of_mem_erase h)

private lemma notMem_insert_erase_self {x y : α} {B : Finset α} (hxy : x ≠ y) :
    x ∉ insert y (B.erase x) :=
  notMem_insert_of_ne hxy (notMem_erase x B)

private lemma not_isSixOrPartner_insert_of_partner {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A')
    {a b : α} (ha : a ∈ A) (hb : b ∈ X.erase r \ A)
    (hA' : A' = insert b (A.erase a))
    (hins_mem : insert b A ∈ splitVertexSet r S)
    (hout_eq : outDeg r S A' = 1)
    (hin_ins : inDeg r S (insert b A) = 2) :
    ¬ IsSixOrPartner r S (insert b A) := by
  have hHard := hp.isHardSixVertex
  have hAmem := hHard.mem_splitVertexSet
  have hA'mem := hp.mem_splitVertexSet
  have hbA : b ∉ A := (mem_sdiff.mp hb).2
  have hba : b ≠ a := fun h ↦ hbA (h ▸ ha)
  rintro (h6 | ⟨H, hpH⟩)
  · have h3 : 3 ≤ #A := hHard.three_le_card
    have h4 : #A ≤ #X - 4 := hHard.card_le_sub_four hr
    have hcard : #(insert b A) = #A + 1 := card_insert_of_notMem hbA
    have hout3 := outDeg_le_three_of_one_lt_card hr hS hins_mem (by omega)
    have hdeg := h6.deg_eq
    rw [deg_def, hin_ins] at hdeg
    omega
  · obtain ⟨y, hyH, z, hz, hEq, hHer, _, hout_Her, _⟩ := hpH.exists_pair_deg_eq_two hr hS
    have hzH : z ∉ H := (mem_sdiff.mp hz).2
    have hz_ins : z ∈ insert b A := hEq ▸ mem_insert_self z (H.erase y)
    have her_z : (insert b A).erase z = H.erase y := by
      rw [hEq, erase_insert (fun h ↦ hzH (mem_of_mem_erase h))]
    have hfilt : (insert b A).filter
        (fun w ↦ (insert b A).erase w ∈ splitVertexSet r S) = {b, a} := by
      symm
      apply eq_of_subset_of_card_le
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr ⟨mem_insert_self w A, by rw [erase_insert hbA]; exact hAmem⟩
        · exact mem_filter.mpr ⟨mem_insert_of_mem ha,
            by rw [erase_insert_of_ne hba, ← hA']; exact hA'mem⟩
      · rw [card_pair hba, ← inDeg_def, hin_ins]
    have hz_filt : z ∈ (insert b A).filter
        (fun w ↦ (insert b A).erase w ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨hz_ins, her_z ▸ hHer⟩
    rw [hfilt, mem_insert, mem_singleton] at hz_filt
    rcases hz_filt with hzb | hza
    · have hA_eq : H.erase y = A := by rw [← her_z, hzb, erase_insert hbA]
      have houtA := hHard.outDeg_eq_three
      rw [← hA_eq, hout_Her] at houtA
      omega
    · have hA'_eq : H.erase y = A' := by rw [← her_z, hza, erase_insert_of_ne hba, hA']
      rw [← hA'_eq, hout_Her] at hout_eq
      omega

private lemma not_isSixOrPartner_erase_of_partner {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A')
    {a b : α} (ha : a ∈ A) (hb : b ∈ X.erase r \ A)
    (hA' : A' = insert b (A.erase a))
    (her_mem : A.erase a ∈ splitVertexSet r S)
    (hout_er : outDeg r S (A.erase a) = 2)
    (hin_eq : inDeg r S A' = 1) :
    ¬ IsSixOrPartner r S (A.erase a) := by
  have hHard := hp.isHardSixVertex
  have hAmem := hHard.mem_splitVertexSet
  have hA'mem := hp.mem_splitVertexSet
  have hbA : b ∉ A := (mem_sdiff.mp hb).2
  have hab : a ≠ b := fun h ↦ hbA (h ▸ ha)
  rintro (h6 | ⟨H, hpH⟩)
  · have h3 : 3 ≤ #A := hHard.three_le_card
    have h4 : #A ≤ #X - 4 := hHard.card_le_sub_four hr
    have hcard : #(A.erase a) = #A - 1 := card_erase_of_mem ha
    have hin3 := inDeg_le_three_of_card_lt_sub_one hr hS her_mem (by omega)
    have hdeg := h6.deg_eq
    rw [deg_def, hout_er] at hdeg
    omega
  · obtain ⟨y, hyH, z, hz, hEq, _, hHins, _, hin_Hins⟩ := hpH.exists_pair_deg_eq_two hr hS
    have hzH : z ∉ H := (mem_sdiff.mp hz).2
    have hyz : y ≠ z := fun h ↦ hzH (h ▸ hyH)
    have hy_not : y ∉ A.erase a := by
      rw [hEq]
      simp [hyz]
    have hyX : y ∈ X.erase r :=
      subset_erase_of_mem_splitVertexSet hr hpH.isHardSixVertex.mem_splitVertexSet hyH
    have hins_y : insert y (A.erase a) = insert z H := by
      rw [hEq, insert_comm y z (H.erase y), insert_erase hyH]
    have haX : a ∈ X.erase r := subset_erase_of_mem_splitVertexSet hr hAmem ha
    have hfilt : (X.erase r \ A.erase a).filter
        (fun w ↦ insert w (A.erase a) ∈ splitVertexSet r S) = {a, b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨haX, notMem_erase w A⟩, by rw [insert_erase ha]; exact hAmem⟩
        · exact mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, fun h ↦ hbA (mem_of_mem_erase h)⟩,
              hA' ▸ hA'mem⟩
      · rw [card_pair hab, ← outDeg_def, hout_er]
    have hy_filt : y ∈ (X.erase r \ A.erase a).filter
        (fun w ↦ insert w (A.erase a) ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyX, hy_not⟩, hins_y ▸ hHins⟩
    rw [hfilt, mem_insert, mem_singleton] at hy_filt
    rcases hy_filt with hya | hyb
    · have hA_eq : insert z H = A := by rw [← hins_y, hya, insert_erase ha]
      have hinA := hHard.inDeg_eq_three
      rw [← hA_eq, hin_Hins] at hinA
      omega
    · have hA'_eq : insert z H = A' := by rw [← hins_y, hyb, ← hA']
      rw [← hA'_eq, hin_Hins] at hin_eq
      omega

/-- **Lemma 3(ii)**: every partner `A'` of a hard 6-vertex `A`
satisfies `charge₀ r S A' ≤ charge₁ r S A'`. -/
theorem charge₀_le_charge₁_of_isPartner {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A') :
    charge₀ r S A' ≤ charge₁ r S A' := by
  obtain ⟨a, ha, b, hb, hA', her_mem, hins_mem, hout_er, hin_ins⟩ :=
    hp.exists_pair_deg_eq_two hr hS
  have hAmem := hp.isHardSixVertex.mem_splitVertexSet
  have hbA : b ∉ A := (mem_sdiff.mp hb).2
  have hba : b ≠ a := fun h ↦ hbA (h ▸ ha)
  have hout_zero : ∀ B ∈ splitVertexSet r S, ¬ sendsOutCharge₁ r S A' B := by
    intro B _ hs
    rcases hs with ⟨_, hBmem, hout_eq, hB6, x, hx, rfl⟩
    have ha_er : a ∈ X.erase r \ A' := by
      refine mem_sdiff.mpr ⟨subset_erase_of_mem_splitVertexSet hr hAmem ha, ?_⟩
      rw [hA']
      simp [hba.symm]
    have hins_a : insert a A' = insert b A := by
      rw [hA', insert_comm a b (A.erase a), insert_erase ha]
    have ha_filt : a ∈ (X.erase r \ A').filter (fun w ↦ insert w A' ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨ha_er, hins_a ▸ hins_mem⟩
    have hx_filt : x ∈ (X.erase r \ A').filter (fun w ↦ insert w A' ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨hx, hBmem⟩
    have hle1 : #((X.erase r \ A').filter (fun w ↦ insert w A' ∈ splitVertexSet r S)) ≤ 1 := by
      rw [← outDeg_def, hout_eq]
    have hxa : x = a := card_le_one.mp hle1 x hx_filt a ha_filt
    rw [hxa, hins_a] at hB6
    exact not_isSixOrPartner_insert_of_partner hr hS hp ha hb hA' hins_mem hout_eq hin_ins hB6
  have hin_zero : ∀ B ∈ splitVertexSet r S, ¬ sendsInCharge₁ r S A' B := by
    intro B _ hs
    rcases hs with ⟨_, hBmem, hin_eq, hB6, x, hx, rfl⟩
    have hb_A' : b ∈ A' := hA' ▸ mem_insert_self b (A.erase a)
    have her_b : A'.erase b = A.erase a := by
      rw [hA', erase_insert (fun h ↦ hbA (mem_of_mem_erase h))]
    have hb_filt : b ∈ A'.filter (fun w ↦ A'.erase w ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨hb_A', her_b ▸ her_mem⟩
    have hx_filt : x ∈ A'.filter (fun w ↦ A'.erase w ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨hx, hBmem⟩
    have hle1 : #(A'.filter (fun w ↦ A'.erase w ∈ splitVertexSet r S)) ≤ 1 := by
      rw [← inDeg_def, hin_eq]
    have hxb : x = b := card_le_one.mp hle1 x hx_filt b hb_filt
    rw [hxb, her_b] at hB6
    exact not_isSixOrPartner_erase_of_partner hr hS hp ha hb hA' her_mem hout_er hin_eq hB6
  have hsent_zero : ∑ B ∈ splitVertexSet r S, step1Flow r S A' B = 0 := by
    classical
    refine sum_eq_zero fun B hB ↦ ?_
    rw [step1Flow_def]
    simp [hout_zero B hB, hin_zero B hB]
  rw [charge₁_def, hsent_zero, sub_zero]
  linarith [recv₁_nonneg r S A']

private lemma mem_b_of_out_erase {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) {a b : Fin 3 → α}
    (ha_mem : ∀ i : Fin 3, a i ∈ A) (ha_inj : Injective a)
    (hb_mem : ∀ j : Fin 3, b j ∈ X.erase r \ A) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hout_filt : (X.erase r \ A).filter
      (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    {i : Fin 3} {y : α} (hy : y ∈ X.erase r \ A.erase (a i)) (hya : y ≠ a i)
    (hins : insert y (A.erase (a i)) ∈ splitVertexSet r S) :
    ∃ j : Fin 3, y = b j := by
  by_contra hnot
  push Not at hnot
  have hy_s := mem_sdiff.mp hy
  have hy_nA : y ∉ A := fun h ↦ hy_s.2 (mem_erase.mpr ⟨hya, h⟩)
  have hb_f : ∀ j : Fin 3, insert (b j) A ∈ splitVertexSet r S := fun j ↦ by
    have hmem : b j ∈ (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) := by
      rw [hout_filt]
      fin_cases j <;> simp
    exact (mem_filter.mp hmem).2
  obtain ⟨i₁, i₂, hi₁, hi₂, hi₁₂⟩ := fin3_other_two i
  have ha₁ := ha_mem i₁
  have ha₂ := ha_mem i₂
  have hdisj : ∀ x ∈ A, ∀ z ∈ X.erase r \ A, x ≠ z :=
    fun _ hx _ hz h ↦ (mem_sdiff.mp hz).2 (h ▸ hx)
  have hAX := subset_of_mem_splitVertexSet hr hA
  have hy_sd : y ∈ X.erase r \ A := mem_sdiff.mpr ⟨hy_s.1, hy_nA⟩
  rcases nodup_triple_iff.mp hb_nd with ⟨⟨hb01, hb02⟩, hb12⟩
  have hnd4 : [b 0, b 1, b 2, y].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩ <;> simp [hb01, hb02, hb12, (hnot 0).symm,
      (hnot 1).symm, (hnot 2).symm]
  have hnd6 : [a i₁, a i₂, b 0, b 1, b 2, y].Nodup :=
    nodup_two_four (ha_inj.ne hi₁₂) hnd4
      ⟨hdisj _ ha₁ _ (hb_mem 0), hdisj _ ha₁ _ (hb_mem 1),
        hdisj _ ha₁ _ (hb_mem 2), hdisj _ ha₁ _ hy_sd⟩
      ⟨hdisj _ ha₂ _ (hb_mem 0), hdisj _ ha₂ _ (hb_mem 1),
        hdisj _ ha₂ _ (hb_mem 2), hdisj _ ha₂ _ hy_sd⟩
  have hb0A := (mem_sdiff.mp (hb_mem 0)).2
  have hb1A := (mem_sdiff.mp (hb_mem 1)).2
  have hb2A := (mem_sdiff.mp (hb_mem 2)).2
  refine not_four_vertices_of_mem_iff hr hS (hb_f 0) (hb_f 1) (hb_f 2) hins
    (hAX ha₁) (hAX ha₂)
    (erase_subset r X (mem_sdiff.mp (hb_mem 0)).1)
    (erase_subset r X (mem_sdiff.mp (hb_mem 1)).1)
    (erase_subset r X (mem_sdiff.mp (hb_mem 2)).1) (erase_subset r X hy_s.1) hnd6
    (Or.inl (mem_six_pos₁ (mem_insert_of_mem ha₁) (mem_insert_of_mem ha₂)
      (mem_insert_self _ A) (notMem_insert_of_ne hb01.symm hb1A)
      (notMem_insert_of_ne hb02.symm hb2A) (notMem_insert_of_ne (hnot 0) hy_nA)))
    (Or.inl (mem_six_pos₂ (mem_insert_of_mem ha₁) (mem_insert_of_mem ha₂)
      (notMem_insert_of_ne hb01 hb0A) (mem_insert_self _ A)
      (notMem_insert_of_ne hb12.symm hb2A) (notMem_insert_of_ne (hnot 1) hy_nA)))
    (Or.inl (mem_six_pos₃ (mem_insert_of_mem ha₁) (mem_insert_of_mem ha₂)
      (notMem_insert_of_ne hb02 hb0A) (notMem_insert_of_ne hb12 hb1A)
      (mem_insert_self _ A) (notMem_insert_of_ne (hnot 2) hy_nA)))
    (Or.inl (mem_six_pos₄
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁, ha₁⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₂, ha₂⟩))
      (notMem_insert_erase (hnot 0).symm hb0A) (notMem_insert_erase (hnot 1).symm hb1A)
      (notMem_insert_erase (hnot 2).symm hb2A) (mem_insert_self y _)))

private lemma mem_a_of_in_insert {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) {a b : Fin 3 → α}
    (ha_mem : ∀ i : Fin 3, a i ∈ A) (ha_nd : [a 0, a 1, a 2].Nodup)
    (hin_filt : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hb_mem : ∀ j : Fin 3, b j ∈ X.erase r \ A) (hb_inj : Injective b)
    {j : Fin 3} {x : α} (hx : x ∈ insert (b j) A) (hx_ne : x ≠ b j)
    (her : (insert (b j) A).erase x ∈ splitVertexSet r S) :
    ∃ i : Fin 3, x = a i := by
  by_contra hnot
  push Not at hnot
  have hxA : x ∈ A := (mem_insert.mp hx).resolve_left hx_ne
  have ha_f : ∀ i : Fin 3, A.erase (a i) ∈ splitVertexSet r S := fun i ↦ by
    have hmem : a i ∈ A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) := by
      rw [hin_filt]
      fin_cases i <;> simp
    exact (mem_filter.mp hmem).2
  obtain ⟨j₁, j₂, hj₁, hj₂, hj₁₂⟩ := fin3_other_two j
  have hb₁ := hb_mem j₁
  have hb₂ := hb_mem j₂
  have hdisj : ∀ z ∈ X.erase r \ A, ∀ w ∈ A, z ≠ w :=
    fun _ hz _ hw h ↦ (mem_sdiff.mp hz).2 (h ▸ hw)
  have hAX := subset_of_mem_splitVertexSet hr hA
  rcases nodup_triple_iff.mp ha_nd with ⟨⟨ha01, ha02⟩, ha12⟩
  have hnd4 : [a 0, a 1, a 2, x].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩ <;> simp [ha01, ha02, ha12, (hnot 0).symm,
      (hnot 1).symm, (hnot 2).symm]
  have hnd6 : [b j₁, b j₂, a 0, a 1, a 2, x].Nodup :=
    nodup_two_four (hb_inj.ne hj₁₂) hnd4
      ⟨hdisj _ hb₁ _ (ha_mem 0), hdisj _ hb₁ _ (ha_mem 1),
        hdisj _ hb₁ _ (ha_mem 2), hdisj _ hb₁ _ hxA⟩
      ⟨hdisj _ hb₂ _ (ha_mem 0), hdisj _ hb₂ _ (ha_mem 1),
        hdisj _ hb₂ _ (ha_mem 2), hdisj _ hb₂ _ hxA⟩
  have hb₁A := (mem_sdiff.mp hb₁).2
  have hb₂A := (mem_sdiff.mp hb₂).2
  have her_eq : (insert (b j) A).erase x = insert (b j) (A.erase x) :=
    erase_insert_of_ne hx_ne.symm
  refine not_four_vertices_of_mem_iff hr hS (ha_f 0) (ha_f 1) (ha_f 2) her
    (erase_subset r X (mem_sdiff.mp hb₁).1) (erase_subset r X (mem_sdiff.mp hb₂).1)
    (hAX (ha_mem 0)) (hAX (ha_mem 1)) (hAX (ha_mem 2)) (hAX hxA) hnd6
    (Or.inr (mem_six_neg₁ (fun h ↦ hb₁A (mem_of_mem_erase h))
      (fun h ↦ hb₂A (mem_of_mem_erase h)) (notMem_erase _ A)
      (mem_erase.mpr ⟨ha01.symm, ha_mem 1⟩) (mem_erase.mpr ⟨ha02.symm, ha_mem 2⟩)
      (mem_erase.mpr ⟨hnot 0, hxA⟩)))
    (Or.inr (mem_six_neg₂ (fun h ↦ hb₁A (mem_of_mem_erase h))
      (fun h ↦ hb₂A (mem_of_mem_erase h)) (mem_erase.mpr ⟨ha01, ha_mem 0⟩)
      (notMem_erase _ A) (mem_erase.mpr ⟨ha12.symm, ha_mem 2⟩) (mem_erase.mpr ⟨hnot 1, hxA⟩)))
    (Or.inr (mem_six_neg₃ (fun h ↦ hb₁A (mem_of_mem_erase h))
      (fun h ↦ hb₂A (mem_of_mem_erase h)) (mem_erase.mpr ⟨ha02, ha_mem 0⟩)
      (mem_erase.mpr ⟨ha12, ha_mem 1⟩) (notMem_erase _ A) (mem_erase.mpr ⟨hnot 2, hxA⟩)))
    (Or.inr (mem_six_neg₄
      (her_eq ▸ notMem_insert_erase (hb_inj.ne hj₁) hb₁A)
      (her_eq ▸ notMem_insert_erase (hb_inj.ne hj₂) hb₂A)
      (mem_erase.mpr ⟨(hnot 0).symm, mem_insert_of_mem (ha_mem 0)⟩)
      (mem_erase.mpr ⟨(hnot 1).symm, mem_insert_of_mem (ha_mem 1)⟩)
      (mem_erase.mpr ⟨(hnot 2).symm, mem_insert_of_mem (ha_mem 2)⟩)
      (notMem_erase x (insert (b j) A))))

private lemma refute_row_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) {a b : Fin 3 → α}
    (ha_mem : ∀ i : Fin 3, a i ∈ A) (ha_inj : Injective a)
    (hb_mem : ∀ j : Fin 3, b j ∈ X.erase r \ A) (hb_nd : [b 0, b 1, b 2].Nodup)
    {i : Fin 3}
    (h0 : insert (b 0) (A.erase (a i)) ∈ splitVertexSet r S)
    (h1 : insert (b 1) (A.erase (a i)) ∈ splitVertexSet r S)
    (h2 : insert (b 2) (A.erase (a i)) ∈ splitVertexSet r S) : False := by
  obtain ⟨i₁, i₂, hi₁, hi₂, hi₁₂⟩ := fin3_other_two i
  have hAX := subset_of_mem_splitVertexSet hr hA
  have hdisj : ∀ x ∈ A, ∀ z ∈ X.erase r \ A, x ≠ z :=
    fun _ hx _ hz h ↦ (mem_sdiff.mp hz).2 (h ▸ hx)
  rcases nodup_triple_iff.mp hb_nd with ⟨⟨hb01, hb02⟩, hb12⟩
  have hnd4 : [a i, b 0, b 1, b 2].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩ <;> simp [hb01, hb02, hb12,
      hdisj _ (ha_mem i) _ (hb_mem 0), hdisj _ (ha_mem i) _ (hb_mem 1),
      hdisj _ (ha_mem i) _ (hb_mem 2)]
  have hnd6 : [a i₁, a i₂, a i, b 0, b 1, b 2].Nodup :=
    nodup_two_four (ha_inj.ne hi₁₂) hnd4
      ⟨ha_inj.ne hi₁, hdisj _ (ha_mem i₁) _ (hb_mem 0),
        hdisj _ (ha_mem i₁) _ (hb_mem 1), hdisj _ (ha_mem i₁) _ (hb_mem 2)⟩
      ⟨ha_inj.ne hi₂, hdisj _ (ha_mem i₂) _ (hb_mem 0),
        hdisj _ (ha_mem i₂) _ (hb_mem 1), hdisj _ (ha_mem i₂) _ (hb_mem 2)⟩
  have hb0A := (mem_sdiff.mp (hb_mem 0)).2
  have hb1A := (mem_sdiff.mp (hb_mem 1)).2
  have hb2A := (mem_sdiff.mp (hb_mem 2)).2
  refine not_four_vertices_of_mem_iff hr hS hA h0 h1 h2
    (hAX (ha_mem i₁)) (hAX (ha_mem i₂)) (hAX (ha_mem i))
    (erase_subset r X (mem_sdiff.mp (hb_mem 0)).1)
    (erase_subset r X (mem_sdiff.mp (hb_mem 1)).1)
    (erase_subset r X (mem_sdiff.mp (hb_mem 2)).1) hnd6
    (Or.inl (mem_six_pos₁ (ha_mem i₁) (ha_mem i₂) (ha_mem i) hb0A hb1A hb2A))
    (Or.inl (mem_six_pos₂
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁, ha_mem i₁⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₂, ha_mem i₂⟩))
      (notMem_insert_erase_self (hdisj _ (ha_mem i) _ (hb_mem 0)))
      (mem_insert_self (b 0) _)
      (notMem_insert_erase hb01.symm hb1A) (notMem_insert_erase hb02.symm hb2A)))
    (Or.inl (mem_six_pos₃
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁, ha_mem i₁⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₂, ha_mem i₂⟩))
      (notMem_insert_erase_self (hdisj _ (ha_mem i) _ (hb_mem 1)))
      (notMem_insert_erase hb01 hb0A)
      (mem_insert_self (b 1) _) (notMem_insert_erase hb12.symm hb2A)))
    (Or.inl (mem_six_pos₄
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁, ha_mem i₁⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₂, ha_mem i₂⟩))
      (notMem_insert_erase_self (hdisj _ (ha_mem i) _ (hb_mem 2)))
      (notMem_insert_erase hb02 hb0A) (notMem_insert_erase hb12 hb1A) (mem_insert_self (b 2) _)))

private lemma refute_row2_col2 {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) {a b : Fin 3 → α}
    (ha_mem : ∀ i : Fin 3, a i ∈ A) (ha_inj : Injective a)
    (hb_mem : ∀ j : Fin 3, b j ∈ X.erase r \ A) (hb_inj : Injective b)
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi₁₂ : i₁ ≠ i₂) (hi₁₃ : i₁ ≠ i₃) (hi₂₃ : i₂ ≠ i₃)
    (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₂₃ : j₂ ≠ j₃)
    (h11 : insert (b j₁) (A.erase (a i₁)) ∈ splitVertexSet r S)
    (h12 : insert (b j₂) (A.erase (a i₁)) ∈ splitVertexSet r S)
    (h23 : insert (b j₃) (A.erase (a i₂)) ∈ splitVertexSet r S)
    (h33 : insert (b j₃) (A.erase (a i₃)) ∈ splitVertexSet r S) : False := by
  have hAX := subset_of_mem_splitVertexSet hr hA
  have hdisj : ∀ x ∈ A, ∀ z ∈ X.erase r \ A, x ≠ z :=
    fun _ hx _ hz h ↦ (mem_sdiff.mp hz).2 (h ▸ hx)
  have hnd4 : [b j₂, b j₁, a i₃, a i₂].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩ <;> simp [hb_inj.ne hj₁₂.symm,
      ha_inj.ne hi₂₃.symm, (hdisj _ (ha_mem i₃) _ (hb_mem j₂)).symm,
      (hdisj _ (ha_mem i₂) _ (hb_mem j₂)).symm, (hdisj _ (ha_mem i₃) _ (hb_mem j₁)).symm,
      (hdisj _ (ha_mem i₂) _ (hb_mem j₁)).symm]
  have hnd6 : [a i₁, b j₃, b j₂, b j₁, a i₃, a i₂].Nodup :=
    nodup_two_four (hdisj _ (ha_mem i₁) _ (hb_mem j₃)) hnd4
      ⟨hdisj _ (ha_mem i₁) _ (hb_mem j₂), hdisj _ (ha_mem i₁) _ (hb_mem j₁),
        ha_inj.ne hi₁₃, ha_inj.ne hi₁₂⟩
      ⟨hb_inj.ne hj₂₃.symm, hb_inj.ne hj₁₃.symm,
        (hdisj _ (ha_mem i₃) _ (hb_mem j₃)).symm, (hdisj _ (ha_mem i₂) _ (hb_mem j₃)).symm⟩
  have hb₁A := (mem_sdiff.mp (hb_mem j₁)).2
  have hb₂A := (mem_sdiff.mp (hb_mem j₂)).2
  have hb₃A := (mem_sdiff.mp (hb_mem j₃)).2
  refine not_four_vertices_of_mem_iff hr hS h11 h12 h23 h33
    (hAX (ha_mem i₁)) (erase_subset r X (mem_sdiff.mp (hb_mem j₃)).1)
    (erase_subset r X (mem_sdiff.mp (hb_mem j₂)).1)
    (erase_subset r X (mem_sdiff.mp (hb_mem j₁)).1)
    (hAX (ha_mem i₃)) (hAX (ha_mem i₂)) hnd6
    (Or.inr (mem_six_neg₁
      (notMem_insert_erase_self (hdisj _ (ha_mem i₁) _ (hb_mem j₁)))
      (notMem_insert_erase (hb_inj.ne hj₁₃.symm) hb₃A)
      (notMem_insert_erase (hb_inj.ne hj₁₂.symm) hb₂A)
      (mem_insert_self (b j₁) _)
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁₃.symm, ha_mem i₃⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁₂.symm, ha_mem i₂⟩))))
    (Or.inr (mem_six_neg₂
      (notMem_insert_erase_self (hdisj _ (ha_mem i₁) _ (hb_mem j₂)))
      (notMem_insert_erase (hb_inj.ne hj₂₃.symm) hb₃A)
      (mem_insert_self (b j₂) _)
      (notMem_insert_erase (hb_inj.ne hj₁₂) hb₁A)
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁₃.symm, ha_mem i₃⟩))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁₂.symm, ha_mem i₂⟩))))
    (Or.inl (mem_six_pos₃
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁₂, ha_mem i₁⟩))
      (mem_insert_self (b j₃) _)
      (notMem_insert_erase (hb_inj.ne hj₂₃) hb₂A)
      (notMem_insert_erase (hb_inj.ne hj₁₃) hb₁A)
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₂₃.symm, ha_mem i₃⟩))
      (notMem_insert_erase_self (hdisj _ (ha_mem i₂) _ (hb_mem j₃)))))
    (Or.inl (mem_six_pos₄
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₁₃, ha_mem i₁⟩))
      (mem_insert_self (b j₃) _)
      (notMem_insert_erase (hb_inj.ne hj₂₃) hb₂A)
      (notMem_insert_erase (hb_inj.ne hj₁₃) hb₁A)
      (notMem_insert_erase_self (hdisj _ (ha_mem i₃) _ (hb_mem j₃)))
      (mem_insert_of_mem (mem_erase.mpr ⟨ha_inj.ne hi₂₃, ha_mem i₂⟩))))

private lemma matching_from_perm {M : Fin 3 → Fin 3 → Bool}
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3}
    (hi₁₂ : i₁ ≠ i₂) (hi₁₃ : i₁ ≠ i₃) (hi₂₃ : i₂ ≠ i₃)
    (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₂₃ : j₂ ≠ j₃)
    (hm₁ : M i₁ j₁ = true) (hm₂ : M i₂ j₂ = true) (hm₃ : M i₃ j₃ = true) :
    ∃ c₀ c₁ c₂ : Fin 3, [c₀, c₁, c₂].Nodup ∧
      M 0 c₀ = true ∧ M 1 c₁ = true ∧ M 2 c₂ = true := by
  let g : Fin 3 → Fin 3 := fun i ↦ if i = i₁ then j₁ else if i = i₂ then j₂ else j₃
  have hcover : ∀ i : Fin 3, i = i₁ ∨ i = i₂ ∨ i = i₃ := by omega
  have hg₁ : g i₁ = j₁ := by simp [g]
  have hg₂ : g i₂ = j₂ := by simp [g, hi₁₂.symm]
  have hg₃ : g i₃ = j₃ := by simp [g, hi₁₃.symm, hi₂₃.symm]
  have hginj : Injective g := by
    intro x y hxy
    rcases hcover x with rfl | rfl | rfl <;> rcases hcover y with rfl | rfl | rfl <;> simp_all
  have hnd : [g 0, g 1, g 2].Nodup := by
    simpa using (show ([0, 1, 2] : List (Fin 3)).Nodup by decide).map hginj
  have hsat : ∀ i : Fin 3, M i (g i) = true := fun i ↦ by
    rcases hcover i with rfl | rfl | rfl
    · rwa [hg₁]
    · rwa [hg₂]
    · rwa [hg₃]
  exact ⟨g 0, g 1, g 2, hnd, hsat 0, hsat 1, hsat 2⟩

private lemma exists_matching_of_mat3
    (M : Fin 3 → Fin 3 → Bool)
    (hrow_pos : ∀ i : Fin 3, ∃ j : Fin 3, M i j = true)
    (hcol_pos : ∀ j : Fin 3, ∃ i : Fin 3, M i j = true)
    (hrow_lt : ∀ i : Fin 3, ¬ (M i 0 = true ∧ M i 1 = true ∧ M i 2 = true))
    (hpath : ∀ i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3,
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ → j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      M i₁ j₁ = true → M i₁ j₂ = true → M i₂ j₃ = true → M i₃ j₃ = true → False) :
    ∃ c₀ c₁ c₂ : Fin 3, [c₀, c₁, c₂].Nodup ∧
      M 0 c₀ = true ∧ M 1 c₁ = true ∧ M 2 c₂ = true := by
  by_cases htwo : ∃ i₁ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ M i₁ j₁ = true ∧ M i₁ j₂ = true
  · rcases htwo with ⟨i₁, j₁, j₂, hj₁₂, hm1, hm2⟩
    obtain ⟨j₃, hj₃₁, hj₃₂⟩ := fin3_third_of_ne hj₁₂
    have hnot3 : M i₁ j₃ ≠ true := by
      intro hm3
      apply hrow_lt i₁
      have hcov : ∀ k : Fin 3, k = j₁ ∨ k = j₂ ∨ k = j₃ := by omega
      refine ⟨?_, ?_, ?_⟩
      · rcases hcov 0 with h | h | h <;> rw [h] <;> assumption
      · rcases hcov 1 with h | h | h <;> rw [h] <;> assumption
      · rcases hcov 2 with h | h | h <;> rw [h] <;> assumption
    obtain ⟨i₂, hi₂⟩ := hcol_pos j₃
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hnot3 (h ▸ hi₂)
    obtain ⟨i₃, hi₃₁, hi₃₂⟩ := fin3_third_of_ne hi₁₂
    have hnot33 : M i₃ j₃ ≠ true := fun hm33 ↦ hpath i₁ i₂ i₃ j₁ j₂ j₃
      hi₁₂ hi₃₁.symm hi₃₂.symm hj₁₂ hj₃₁.symm hj₃₂.symm hm1 hm2 hi₂ hm33
    obtain ⟨j, hj⟩ := hrow_pos i₃
    have hcov : j = j₁ ∨ j = j₂ ∨ j = j₃ := by omega
    rcases hcov with rfl | rfl | rfl
    · exact matching_from_perm hi₁₂ hi₃₁.symm hi₃₂.symm
        hj₃₂.symm hj₁₂.symm hj₃₁ hm2 hi₂ hj
    · exact matching_from_perm hi₁₂ hi₃₁.symm hi₃₂.symm
        hj₃₁.symm hj₁₂ hj₃₂ hm1 hi₂ hj
    · exact absurd hj hnot33
  · push Not at htwo
    obtain ⟨c₀, hc₀⟩ := hrow_pos 0
    obtain ⟨c₁, hc₁⟩ := hrow_pos 1
    obtain ⟨c₂, hc₂⟩ := hrow_pos 2
    have hnd : [c₀, c₁, c₂].Nodup := by
      have huniq : ∀ i j₁ j₂ : Fin 3, M i j₁ = true → M i j₂ = true → j₁ = j₂ :=
        fun i j₁ j₂ h1 h2 ↦ by_contra fun hne ↦ htwo i j₁ j₂ hne h1 h2
      by_contra hnot
      have hmiss : ∃ j : Fin 3, j ≠ c₀ ∧ j ≠ c₁ ∧ j ≠ c₂ := by
        fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;>
          first | exact absurd (by decide) hnot | exact ⟨0, by decide⟩ |
            exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
      rcases hmiss with ⟨j, hj0, hj1, hj2⟩
      obtain ⟨i, hi⟩ := hcol_pos j
      fin_cases i
      · exact hj0 (huniq 0 j c₀ hi hc₀)
      · exact hj1 (huniq 1 j c₁ hi hc₁)
      · exact hj2 (huniq 2 j c₂ hi hc₂)
    exact ⟨c₀, c₁, c₂, hnd, hc₀, hc₁, hc₂⟩

/-- **Lemma 3(i)**: when `2 ≤ #A ≤ #X - 2`, if `charge₁ r S A < 0`,
then `A` is a hard 6-vertex. -/
theorem isHardSixVertex_of_charge₁_neg {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    (h2 : 2 ≤ #A) (hup : #A ≤ #X - 2) (hneg : charge₁ r S A < 0) :
    IsHardSixVertex r S A := by
  have hmin5 := min_five_sub_deg_le_charge₁ hr hS hA h2 hup
  have hdeg6 : 6 ≤ deg r S A := by
    by_contra hle
    have h0 : (0 : ℤ) ≤ min (0 : ℤ) (5 - (deg r S A : ℤ)) := by omega
    omega
  have hout3 := outDeg_le_three_of_one_lt_card hr hS hA (by omega)
  have hin3 := inDeg_le_three_of_card_lt_sub_one hr hS hA (by omega)
  have hout_eq : outDeg r S A = 3 := by rw [deg_def] at hdeg6; omega
  have hin_eq : inDeg r S A = 3 := by rw [deg_def] at hdeg6; omega
  have hdeg_eq : deg r S A = 6 := by rw [deg_def, hout_eq, hin_eq]
  have h6 : IsSixVertex r S A := by rw [isSixVertex_iff]; exact ⟨hA, hdeg_eq⟩
  have h6p : IsSixOrPartner r S A := Or.inl h6
  have hsent0 : ∑ B ∈ splitVertexSet r S, step1Flow r S A B = 0 :=
    sent₁_eq_zero_of_ne_one (by omega) (by omega)
  have hrecv0 : ∑ B ∈ splitVertexSet r S, step1Flow r S B A = 0 := by
    have h0 := recv₁_nonneg r S A
    rw [charge₁_def, charge₀_def, hdeg_eq, hsent0] at hneg
    omega
  obtain ⟨a₀, a₁, a₂, ha01, ha02, ha12, ha_filt⟩ :=
    card_eq_three.mp (inDeg_def r S A ▸ hin_eq)
  obtain ⟨b₀, b₁, b₂, hb01, hb02, hb12, hb_filt⟩ :=
    card_eq_three.mp (outDeg_def r S A ▸ hout_eq)
  let a : Fin 3 → α := ![a₀, a₁, a₂]
  let b : Fin 3 → α := ![b₀, b₁, b₂]
  have ha_nd : [a 0, a 1, a 2].Nodup := nodup_triple_iff.mpr ⟨⟨ha01, ha02⟩, ha12⟩
  have hb_nd : [b 0, b 1, b 2].Nodup := nodup_triple_iff.mpr ⟨⟨hb01, hb02⟩, hb12⟩
  have ha_inj : Injective a := inj_vec3 ha01 ha02 ha12
  have hb_inj : Injective b := inj_vec3 hb01 hb02 hb12
  have ha_filt' : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2} := ha_filt
  have hb_filt' :
      (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2} :=
    hb_filt
  have ha_f : ∀ i : Fin 3, a i ∈ A ∧ A.erase (a i) ∈ splitVertexSet r S :=
    fun i ↦ by
      have hmem : a i ∈ A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) := by
        rw [ha_filt']
        fin_cases i <;> simp
      exact mem_filter.mp hmem
  have hb_f : ∀ j : Fin 3, b j ∈ X.erase r \ A ∧ insert (b j) A ∈ splitVertexSet r S :=
    fun j ↦ by
      have hmem :
          b j ∈ (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) := by
        rw [hb_filt']
        fin_cases j <;> simp
      exact mem_filter.mp hmem
  let M : Fin 3 → Fin 3 → Bool :=
    fun i j ↦ decide (insert (b j) (A.erase (a i)) ∈ splitVertexSet r S)
  have hM_iff : ∀ i j, M i j = true ↔ insert (b j) (A.erase (a i)) ∈ splitVertexSet r S :=
    fun _ _ ↦ decide_eq_true_iff
  have hrow_pos : ∀ i : Fin 3, ∃ j : Fin 3, M i j = true := by
    intro i
    have hai := (ha_f i).1
    have ha_out : a i ∈ (X.erase r \ A.erase (a i)).filter
        (fun y ↦ insert y (A.erase (a i)) ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨subset_erase_of_mem_splitVertexSet hr hA hai, notMem_erase (a i) A⟩,
        by rwa [insert_erase hai]⟩
    have hge1 : 1 ≤ outDeg r S (A.erase (a i)) :=
      outDeg_def r S (A.erase (a i)) ▸ card_pos.mpr ⟨a i, ha_out⟩
    have hne1 : outDeg r S (A.erase (a i)) ≠ 1 := fun h ↦ by
      have := recv₁_pos_of_erase_outDeg_eq_one h6p hai (ha_f i).2 h; omega
    obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := exists_two_of_two_le_card
      (by rw [← outDeg_def]; omega :
        2 ≤ #((X.erase r \ A.erase (a i)).filter
          (fun y ↦ insert y (A.erase (a i)) ∈ splitVertexSet r S)))
    obtain ⟨y, hy_filt, hya⟩ : ∃ y ∈ (X.erase r \ A.erase (a i)).filter
        (fun y ↦ insert y (A.erase (a i)) ∈ splitVertexSet r S), y ≠ a i :=
      if h1 : x₁ = a i then ⟨x₂, hx₂, fun h ↦ hx₁₂ (h1.trans h.symm)⟩ else ⟨x₁, hx₁, h1⟩
    rcases mem_filter.mp hy_filt with ⟨hy_s, hy_ins⟩
    obtain ⟨j, rfl⟩ := mem_b_of_out_erase hr hS hA (fun k ↦ (ha_f k).1) ha_inj
      (fun k ↦ (hb_f k).1) hb_nd hb_filt' hy_s hya hy_ins
    exact ⟨j, (hM_iff i j).mpr hy_ins⟩
  have hcol_pos : ∀ j : Fin 3, ∃ i : Fin 3, M i j = true := by
    intro j
    have hbj := (hb_f j).1
    have hb_in : b j ∈ (insert (b j) A).filter
        (fun x ↦ (insert (b j) A).erase x ∈ splitVertexSet r S) :=
      mem_filter.mpr ⟨mem_insert_self (b j) A,
        by rwa [erase_insert (mem_sdiff.mp hbj).2]⟩
    have hge1 : 1 ≤ inDeg r S (insert (b j) A) :=
      inDeg_def r S (insert (b j) A) ▸ card_pos.mpr ⟨b j, hb_in⟩
    have hne1 : inDeg r S (insert (b j) A) ≠ 1 := fun h ↦ by
      have := recv₁_pos_of_insert_inDeg_eq_one h6p hbj (hb_f j).2 h; omega
    obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := exists_two_of_two_le_card
      (by rw [← inDeg_def]; omega :
        2 ≤ #((insert (b j) A).filter
          (fun x ↦ (insert (b j) A).erase x ∈ splitVertexSet r S)))
    obtain ⟨x, hx_filt, hxb⟩ : ∃ x ∈ (insert (b j) A).filter
        (fun x ↦ (insert (b j) A).erase x ∈ splitVertexSet r S), x ≠ b j :=
      if h1 : x₁ = b j then ⟨x₂, hx₂, fun h ↦ hx₁₂ (h1.trans h.symm)⟩ else ⟨x₁, hx₁, h1⟩
    rcases mem_filter.mp hx_filt with ⟨hx_ins, hx_er⟩
    obtain ⟨i, rfl⟩ := mem_a_of_in_insert hr hS hA (fun k ↦ (ha_f k).1) ha_nd ha_filt'
      (fun k ↦ (hb_f k).1) hb_inj hx_ins hxb hx_er
    exact ⟨i, (hM_iff i j).mpr ((erase_insert_of_ne hxb.symm) ▸ hx_er)⟩
  have hrow_lt : ∀ i : Fin 3, ¬ (M i 0 = true ∧ M i 1 = true ∧ M i 2 = true) :=
    fun i ⟨h0, h1, h2⟩ ↦ refute_row_three hr hS hA (fun k ↦ (ha_f k).1) ha_inj
      (fun k ↦ (hb_f k).1) hb_nd ((hM_iff i 0).mp h0) ((hM_iff i 1).mp h1) ((hM_iff i 2).mp h2)
  have hpath : ∀ i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3,
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ → j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      M i₁ j₁ = true → M i₁ j₂ = true → M i₂ j₃ = true → M i₃ j₃ = true → False :=
    fun i₁ i₂ i₃ j₁ j₂ j₃ hi₁₂ hi₁₃ hi₂₃ hj₁₂ hj₁₃ hj₂₃ h11 h12 h23 h33 ↦
      refute_row2_col2 hr hS hA (fun k ↦ (ha_f k).1) ha_inj (fun k ↦ (hb_f k).1) hb_inj
        hi₁₂ hi₁₃ hi₂₃ hj₁₂ hj₁₃ hj₂₃ ((hM_iff i₁ j₁).mp h11) ((hM_iff i₁ j₂).mp h12)
        ((hM_iff i₂ j₃).mp h23) ((hM_iff i₃ j₃).mp h33)
  obtain ⟨c₀, c₁, c₂, hc_nd, hc0, hc1, hc2⟩ :=
    exists_matching_of_mat3 M hrow_pos hcol_pos hrow_lt hpath
  have hb_c_nd : [b c₀, b c₁, b c₂].Nodup := by
    rw [nodup_triple_iff] at hc_nd ⊢
    exact ⟨⟨hb_inj.ne hc_nd.1.1, hb_inj.ne hc_nd.1.2⟩, hb_inj.ne hc_nd.2⟩
  have hset_eq : ({b 0, b 1, b 2} : Finset α) = {b c₀, b c₁, b c₂} := by
    have hc_univ : ∀ k : Fin 3, c₀ = k ∨ c₁ = k ∨ c₂ = k := by
      have hnd := nodup_triple_iff.mp hc_nd
      intro k
      omega
    ext y
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · rcases hc_univ 0 with rfl | rfl | rfl <;> simp [b]
      · rcases hc_univ 1 with rfl | rfl | rfl <;> simp [b]
      · rcases hc_univ 2 with rfl | rfl | rfl <;> simp [b]
    · rintro (rfl | rfl | rfl)
      · fin_cases c₀ <;> simp
      · fin_cases c₁ <;> simp
      · fin_cases c₂ <;> simp
  rw [isHardSixVertex_def]
  exact ⟨hA, a 0, a 1, a 2, b c₀, b c₁, b c₂, ha_nd, hb_c_nd, ha_filt', hb_filt'.trans hset_eq,
    (hM_iff 0 c₀).mp hc0, (hM_iff 1 c₁).mp hc1, (hM_iff 2 c₂).mp hc2⟩

end FirstChargeLemma

end

end Papers.arxiv_2608_23275
