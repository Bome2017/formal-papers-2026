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

public import Papers.arxiv_2608_23275.FirstCharge
public import Papers.arxiv_2608_23275.PartnerUniqueness
public import Papers.arxiv_2608_23275.SecondChargeOut

import Mathlib.Tactic.FinCases

/-!
# Second Discharging Step and Lemma 4

This module formalizes the second discharging step (`sendsCharge₂`, `step2Flow`, `charge₂`),
global and cardinality-filtered charge conservation, the dual in-degree branch of Case 2, the
existence of a partner `A'` with `1 ≤ charge₁ r S A'` for every hard 6-vertex `A`, and Lemma 4
from Section 3 of Wu and Grünewald (`arXiv:2608.23275v1`) under
standard Lean axioms:

* `Papers.arxiv_2608_23275.sendsCharge₂`, `Papers.arxiv_2608_23275.step2Flow`,
  `Papers.arxiv_2608_23275.charge₂`: Step 2 discharging relation, flow, and final charge.
* `Papers.arxiv_2608_23275.sum_charge₂_eq_sum_charge₁`,
  `Papers.arxiv_2608_23275.sum_charge₂_filter_card_eq`: Step 2 conserves total charge overall
  and within every cardinality class.
* `Papers.arxiv_2608_23275.outFlow₂_le_one_of_four_le_card`: every vertex `A` with `4 ≤ #A`
  sends at most `1` unit of charge in Step 2 (and `0` if `charge₁ r S A < 1`).
* `Papers.arxiv_2608_23275.exists_partner_good_of_two_inDeg_three`: Case 2 in-degree branch.
* `Papers.arxiv_2608_23275.exists_partner_one_le_charge₁_of_isHardSixVertex`: every hard
  6-vertex `A` with `5 ≤ #A ≤ #X - 5` has a partner `A'` with `1 ≤ charge₁ r S A'`.
* `nonneg_charge₂_of_five_le_card`: Lemma 4, `0 ≤ charge₂ r S A` for `5 ≤ #A ≤ #X - 5`.

## Source correspondence

`2-wc_0726.tex`:

* Section 3, L222: `sendsCharge₂`, `step2Flow`, `charge₂`, `sum_charge₂_eq_sum_charge₁`.
* Section 3, L319: `sum_charge₂_filter_card_eq`.
* Section 3, Lemma 4 (, L224–302):
  `outFlow₂_le_one_of_four_le_card`, `exists_partner_good_of_two_inDeg_three`,
  `exists_partner_one_le_charge₁_of_isHardSixVertex`, `nonneg_charge₂_of_five_le_card`.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section SecondChargeDefs

variable {α : Type*} [DecidableEq α]

/-- Step-2 discharging condition: `A'` sends `1` unit of charge to `A` if `A'` is a partner of
the hard 6-vertex `A` and `1 ≤ charge₁ r S A'`. -/
def sendsCharge₂ {X : Finset α} (r : α) (S : SplitSystem X) (A' A : Finset α) : Prop :=
  IsPartner r S A A' ∧ 1 ≤ charge₁ r S A'

/-- Definitional unfolding of `sendsCharge₂`. -/
lemma sendsCharge₂_def {X : Finset α} (r : α) (S : SplitSystem X) (A' A : Finset α) :
    sendsCharge₂ r S A' A = (IsPartner r S A A' ∧ 1 ≤ charge₁ r S A') := by
  rfl

/-- Characterization of `sendsCharge₂`. -/
@[simp]
theorem sendsCharge₂_iff {X : Finset α} (r : α) (S : SplitSystem X) (A' A : Finset α) :
    sendsCharge₂ r S A' A ↔ IsPartner r S A A' ∧ 1 ≤ charge₁ r S A' :=
  Iff.rfl

/-- Charge sent from `A'` to `A` in Step 2. -/
noncomputable def step2Flow {X : Finset α} (r : α) (S : SplitSystem X)
    (A' A : Finset α) : ℤ := by
  classical
  exact if sendsCharge₂ r S A' A then 1 else 0

/-- Characterization of `step2Flow` under arbitrary decidability instances. -/
lemma step2Flow_def {X : Finset α} (r : α) (S : SplitSystem X) (A' A : Finset α)
    [Decidable (sendsCharge₂ r S A' A)] :
    step2Flow r S A' A = if sendsCharge₂ r S A' A then 1 else 0 := by
  dsimp only [step2Flow]
  split_ifs <;> simp_all

/-- Step-2 flow is always nonnegative. -/
theorem step2Flow_nonneg {X : Finset α} (r : α) (S : SplitSystem X) (A' A : Finset α) :
    0 ≤ step2Flow r S A' A := by
  classical
  rw [step2Flow_def]
  split_ifs <;> norm_num

/-- Charge `C₂(A)` after the second discharging step. -/
noncomputable def charge₂ {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) : ℤ :=
  charge₁ r S A + ∑ B ∈ splitVertexSet r S, step2Flow r S B A -
    ∑ B ∈ splitVertexSet r S, step2Flow r S A B

/-- Definitional unfolding of `charge₂`. -/
lemma charge₂_def {X : Finset α} (r : α) (S : SplitSystem X) (A : Finset α) :
    charge₂ r S A =
      charge₁ r S A + ∑ B ∈ splitVertexSet r S, step2Flow r S B A -
        ∑ B ∈ splitVertexSet r S, step2Flow r S A B := by
  rfl

/-- Step 2 discharging preserves total charge over every cardinality-filtered subset of
`splitVertexSet r S`. -/
theorem sum_charge₂_filter_card_eq {X : Finset α} (r : α) (S : SplitSystem X)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ A ∈ (splitVertexSet r S).filter (fun A ↦ p (#A)), charge₂ r S A =
      ∑ A ∈ (splitVertexSet r S).filter (fun A ↦ p (#A)), charge₁ r S A := by
  classical
  let F := (splitVertexSet r S).filter (fun A ↦ p (#A))
  have hin_eq : ∀ A ∈ F, ∑ B ∈ splitVertexSet r S, step2Flow r S B A =
      ∑ B ∈ F, step2Flow r S B A := by
    intro A hAF
    have hpA : p (#A) := (mem_filter.mp hAF).2
    symm
    refine sum_subset (filter_subset _ _) fun B hBV hBF ↦ ?_
    rw [step2Flow_def, ite_eq_right_iff]
    intro hs
    have hcard := hs.1.card_eq
    exfalso
    exact hBF (mem_filter.mpr ⟨hBV, hcard ▸ hpA⟩)
  have hout_eq : ∀ A ∈ F, ∑ B ∈ splitVertexSet r S, step2Flow r S A B =
      ∑ B ∈ F, step2Flow r S A B := by
    intro A hAF
    have hpA : p (#A) := (mem_filter.mp hAF).2
    symm
    refine sum_subset (filter_subset _ _) fun B hBV hBF ↦ ?_
    rw [step2Flow_def, ite_eq_right_iff]
    intro hs
    have hcard := hs.1.card_eq
    exfalso
    exact hBF (mem_filter.mpr ⟨hBV, hcard.symm ▸ hpA⟩)
  calc
    ∑ A ∈ F, charge₂ r S A
        = ∑ A ∈ F, (charge₁ r S A + ∑ B ∈ F, step2Flow r S B A -
            ∑ B ∈ F, step2Flow r S A B) :=
          sum_congr rfl fun A hA ↦ by rw [charge₂_def, hin_eq A hA, hout_eq A hA]
    _ = ∑ A ∈ F, charge₁ r S A + ∑ A ∈ F, ∑ B ∈ F, step2Flow r S B A -
          ∑ A ∈ F, ∑ B ∈ F, step2Flow r S A B := by
          simp_rw [sum_sub_distrib, sum_add_distrib]
    _ = ∑ A ∈ F, charge₁ r S A := by
          rw [Finset.sum_comm (s := F) (t := F) (f := fun A B ↦ step2Flow r S B A)]
          omega

/-- Step 2 discharging conserves total charge over `splitVertexSet r S`. -/
theorem sum_charge₂_eq_sum_charge₁ {X : Finset α} (r : α) (S : SplitSystem X) :
    ∑ A ∈ splitVertexSet r S, charge₂ r S A = ∑ A ∈ splitVertexSet r S, charge₁ r S A := by
  simp_rw [charge₂_def, sum_sub_distrib, sum_add_distrib]
  have hswap :
      (∑ A ∈ splitVertexSet r S, ∑ B ∈ splitVertexSet r S, step2Flow r S B A) =
        ∑ A ∈ splitVertexSet r S, ∑ B ∈ splitVertexSet r S, step2Flow r S A B := by
    rw [Finset.sum_comm]
  omega

/-- When `4 ≤ #A`, `A` sends at most `1` unit of charge in Step 2 (by Lemma 2(iii)). -/
theorem outFlow₂_le_one_of_four_le_card {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible) {A : Finset α} (h4 : 4 ≤ #A) :
    ∑ B ∈ splitVertexSet r S, step2Flow r S A B ≤ 1 := by
  classical
  simp_rw [step2Flow_def]
  have hsum :
      (∑ B ∈ splitVertexSet r S, (if sendsCharge₂ r S A B then (1 : ℤ) else 0)) =
        (((splitVertexSet r S).filter (fun B ↦ sendsCharge₂ r S A B)).card : ℤ) := by
    rw [← sum_boole]
  rw [hsum]
  have hle : ((splitVertexSet r S).filter (fun B ↦ sendsCharge₂ r S A B)).card ≤ 1 := by
    rw [card_le_one]
    intro B₁ h1 B₂ h2
    exact eq_of_isPartner_of_four_le_card hr hS h4
      (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  exact_mod_cast hle

/-- If `charge₁ r S A < 1`, then `A` sends `0` charge in Step 2. -/
theorem outFlow₂_eq_zero_of_charge₁_lt_one {X : Finset α} (r : α) (S : SplitSystem X)
    {A : Finset α} (hlt : charge₁ r S A < 1) :
    ∑ B ∈ splitVertexSet r S, step2Flow r S A B = 0 := by
  classical
  refine sum_eq_zero fun B _ ↦ ?_
  rw [step2Flow_def, ite_eq_right_iff]
  intro hs
  have := hs.2
  omega

end SecondChargeDefs

section Helpers

variable {α : Type*}

private lemma a_mem_of_w [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {a : Fin 3 → α}
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2}) (i : Fin 3) :
    a i ∈ A ∧ A.erase (a i) ∈ splitVertexSet r S :=
  mem_filter.mp (hin ▸ (by fin_cases i <;> simp : a i ∈ ({a 0, a 1, a 2} : Finset α)))

private lemma b_mem_of_w [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ∈ X.erase r \ A ∧ insert (b j) A ∈ splitVertexSet r S :=
  mem_filter.mp (hout ▸ (by fin_cases j <;> simp : b j ∈ ({b 0, b 1, b 2} : Finset α)))

private lemma b_notMem [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ∉ A := (mem_sdiff.mp (b_mem_of_w hout j).1).2

private lemma b_memX [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ∈ X := erase_subset r X (mem_sdiff.mp (b_mem_of_w hout j).1).1

private lemma b_ne_r [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ≠ r := (mem_erase.mp (mem_sdiff.mp (b_mem_of_w hout j).1).1).1

private lemma a_ne_b [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {a b : Fin 3 → α}
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (i j : Fin 3) : a i ≠ b j := fun h ↦ b_notMem hout j (h ▸ (a_mem_of_w hin i).1)

private lemma inj_of_nodup_triple {f : Fin 3 → α} (hf : [f 0, f 1, f 2].Nodup) :
    Injective f := by
  rcases nodup_triple_iff.mp hf with ⟨⟨h01, h02⟩, h12⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h12 |
      exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h12

private lemma perm_nodup_triple {f : Fin 3 → α} (hf : [f 0, f 1, f 2].Nodup)
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    [f i₀, f i₁, f i₂].Nodup :=
  let h := inj_of_nodup_triple hf
  nodup_triple_iff.mpr ⟨⟨h.ne h01, h.ne h02⟩, h.ne h12⟩

private lemma perm_triple_finset [DecidableEq α] {f : Fin 3 → α} {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ({f i₀, f i₁, f i₂} : Finset α) = {f 0, f 1, f 2} := by
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    first | contradiction | (ext w; simp only [mem_insert, mem_singleton]; tauto)

private lemma fin3_third_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;>
    first | contradiction | exact ⟨0, by decide, by decide⟩ |
      exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩

private lemma fin3_cycle_pair {R : Fin 3 → Fin 3 → Prop}
    (h01 : R 0 2 ∨ R 1 2) (h12 : R 1 0 ∨ R 2 0) (h20 : R 2 1 ∨ R 0 1) :
    ∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ R i₀ i₂ ∧ R i₁ i₀ := by
  rcases h01 with h02 | h12'
  · rcases h12 with h10 | h20'
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h02, h10⟩
    · rcases h20 with h21 | h01'
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h21, h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h01', h20'⟩
  · rcases h12 with h10 | h20'
    · rcases h20 with h21 | h01'
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h10, h21⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h12', h01'⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h20', h12'⟩

private lemma nodup_append_disj {A : Finset α} {l₁ l₂ : List α} (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (h1 : ∀ x ∈ l₁, x ∈ A) (h2 : ∀ y ∈ l₂, y ∉ A) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨hl₁, hl₂, fun x hx y hy h ↦ h2 y hy (h ▸ h1 x hx)⟩

private lemma nodup_3_3 (A : Finset α) {x₁ x₂ x₃ y₁ y₂ y₃ : α} {l : List α}
    (hp : ([x₁, x₂, x₃] ++ [y₁, y₂, y₃]).Perm l) (hx : [x₁, x₂, x₃].Nodup)
    (hy : [y₁, y₂, y₃].Nodup) (hx1 : x₁ ∈ A) (hx2 : x₂ ∈ A) (hx3 : x₃ ∈ A)
    (hy1 : y₁ ∉ A) (hy2 : y₂ ∉ A) (hy3 : y₃ ∉ A) : l.Nodup :=
  (List.Perm.nodup_iff hp).mp <| nodup_append_disj hx hy
    (fun _ h ↦ by rcases (by simpa using h : _ = x₁ ∨ _ = x₂ ∨ _ = x₃) with rfl | rfl | rfl <;>
      assumption)
    (fun _ h ↦ by rcases (by simpa using h : _ = y₁ ∨ _ = y₂ ∨ _ = y₃) with rfl | rfl | rfl <;>
      assumption)

private lemma nodup_4_2 (A : Finset α) {x₁ x₂ x₃ x₄ y₁ y₂ : α} {l : List α}
    (hp : ([x₁, x₂, x₃, x₄] ++ [y₁, y₂]).Perm l) (hx : [x₁, x₂, x₃, x₄].Nodup) (hy12 : y₁ ≠ y₂)
    (hx1 : x₁ ∈ A) (hx2 : x₂ ∈ A) (hx3 : x₃ ∈ A) (hx4 : x₄ ∈ A) (hy1 : y₁ ∉ A) (hy2 : y₂ ∉ A) :
    l.Nodup :=
  (List.Perm.nodup_iff hp).mp <| nodup_append_disj hx (by simp [hy12])
    (fun _ h ↦ by rcases (by simpa using h : _ = x₁ ∨ _ = x₂ ∨ _ = x₃ ∨ _ = x₄) with
      rfl | rfl | rfl | rfl <;> assumption)
    (fun _ h ↦ by rcases (by simpa using h : _ = y₁ ∨ _ = y₂) with rfl | rfl <;> assumption)

private lemma nodup_2_4 (A : Finset α) {x₁ x₂ y₁ y₂ y₃ y₄ : α} {l : List α}
    (hp : ([x₁, x₂] ++ [y₁, y₂, y₃, y₄]).Perm l) (hx12 : x₁ ≠ x₂) (hy : [y₁, y₂, y₃, y₄].Nodup)
    (hx1 : x₁ ∈ A) (hx2 : x₂ ∈ A) (hy1 : y₁ ∉ A) (hy2 : y₂ ∉ A) (hy3 : y₃ ∉ A) (hy4 : y₄ ∉ A) :
    l.Nodup :=
  (List.Perm.nodup_iff hp).mp <| nodup_append_disj (by simp [hx12]) hy
    (fun _ h ↦ by rcases (by simpa using h : _ = x₁ ∨ _ = x₂) with rfl | rfl <;> assumption)
    (fun _ h ↦ by rcases (by simpa using h : _ = y₁ ∨ _ = y₂ ∨ _ = y₃ ∨ _ = y₄) with
      rfl | rfl | rfl | rfl <;> assumption)

private lemma nodup_quad_iff {x₁ x₂ x₃ x₄ : α} :
    [x₁, x₂, x₃, x₄].Nodup ↔ (x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄) ∧ (x₂ ≠ x₃ ∧ x₂ ≠ x₄) ∧ x₃ ≠ x₄ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]

private lemma exists_two_fifth_mem {A : Finset α} (h5 : 5 ≤ #A) (x₁ x₂ x₃ : α) :
    ∃ a₃ a₄ : α, a₃ ∈ A ∧ a₄ ∈ A ∧ a₃ ≠ a₄ ∧
      a₃ ≠ x₁ ∧ a₃ ≠ x₂ ∧ a₃ ≠ x₃ ∧ a₄ ≠ x₁ ∧ a₄ ≠ x₂ ∧ a₄ ≠ x₃ := by
  classical
  have hle : ∀ (s : Finset α) (x : α), #s - 1 ≤ #(s.erase x) := fun s x ↦ by
    by_cases hx : x ∈ s
    · rw [card_erase_of_mem hx]
    · rw [erase_eq_of_notMem hx]; omega
  have h1 := hle A x₁; have h2 := hle (A.erase x₁) x₂; have h3 := hle ((A.erase x₁).erase x₂) x₃
  obtain ⟨a₃, a₄, ha₃, ha₄, ha34⟩ :=
    exists_two_of_two_le_card (by omega : 2 ≤ #(((A.erase x₁).erase x₂).erase x₃))
  rcases mem_erase.mp ha₃ with ⟨h3', ha₃'⟩; rcases mem_erase.mp ha₃' with ⟨h32, ha₃''⟩
  rcases mem_erase.mp ha₃'' with ⟨h31, ha₃A⟩
  rcases mem_erase.mp ha₄ with ⟨h4', ha₄'⟩; rcases mem_erase.mp ha₄' with ⟨h42, ha₄''⟩
  rcases mem_erase.mp ha₄'' with ⟨h41, ha₄A⟩
  exact ⟨a₃, a₄, ha₃A, ha₄A, ha34, h31, h32, h3', h41, h42, h4'⟩

private lemma exists_two_out_of_three_le_outDeg [DecidableEq α] {X : Finset α} {r : α}
    (hr : r ∈ X) {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a b : Fin 3 → α}
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (i : Fin 3) (hout3 : 3 ≤ outDeg r S (insert (b i) (A.erase (a i)))) :
    ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ c₁ ∈ X.erase r \ A ∧ c₂ ∈ X.erase r \ A ∧
      c₁ ≠ b i ∧ c₂ ≠ b i ∧
      insert c₁ (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S ∧
      insert c₂ (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S := by
  let P := insert (b i) (A.erase (a i))
  have ha := a_mem_of_w hin i; have hb := b_mem_of_w hout i
  have haX : a i ∈ X.erase r := subset_erase_of_mem_splitVertexSet hr hA ha.1
  have hab : a i ≠ b i := a_ne_b hin hout i i
  let F := (X.erase r \ P).filter (fun c ↦ insert c P ∈ splitVertexSet r S)
  have haF : a i ∈ F := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨haX, by simp [P, hab]⟩, by rw [insert_comm, insert_erase ha.1]; exact hb.2⟩
  have hF3 : 3 ≤ #F := by dsimp only [F, P]; rwa [← outDeg_def]
  obtain ⟨c₁, c₂, hc₁e, hc₂e, hc12⟩ :=
    exists_two_of_two_le_card (by rw [card_erase_of_mem haF]; omega : 2 ≤ #(F.erase (a i)))
  rcases mem_erase.mp hc₁e with ⟨hc1a, hc₁F⟩; rcases mem_erase.mp hc₂e with ⟨hc2a, hc₂F⟩
  rcases mem_filter.mp hc₁F with ⟨hc₁s, hc₁V⟩; rcases mem_filter.mp hc₂F with ⟨hc₂s, hc₂V⟩
  rcases mem_sdiff.mp hc₁s with ⟨hc₁X, hc₁P⟩; rcases mem_sdiff.mp hc₂s with ⟨hc₂X, hc₂P⟩
  exact ⟨c₁, c₂, hc12,
    mem_sdiff.mpr ⟨hc₁X, fun h ↦ hc₁P (mem_insert_of_mem (mem_erase.mpr ⟨hc1a, h⟩))⟩,
    mem_sdiff.mpr ⟨hc₂X, fun h ↦ hc₂P (mem_insert_of_mem (mem_erase.mpr ⟨hc2a, h⟩))⟩,
    fun h ↦ hc₁P (h ▸ mem_insert_self _ _), fun h ↦ hc₂P (h ▸ mem_insert_self _ _), hc₁V, hc₂V⟩

private lemma exists_out_of_two_le_outDeg [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a b : α} (haA : a ∈ A) (hbA : b ∉ A) (hbV : insert b A ∈ splitVertexSet r S)
    (hout2 : 2 ≤ outDeg r S (insert b (A.erase a))) :
    ∃ c ∈ X.erase r \ A, c ≠ b ∧ insert c (insert b (A.erase a)) ∈ splitVertexSet r S := by
  let P := insert b (A.erase a)
  have haX : a ∈ X.erase r := subset_erase_of_mem_splitVertexSet hr hA haA
  have hab : a ≠ b := fun h ↦ hbA (h ▸ haA)
  let F := (X.erase r \ P).filter (fun c ↦ insert c P ∈ splitVertexSet r S)
  have haF : a ∈ F := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨haX, by simp [P, hab]⟩, by rw [insert_comm, insert_erase haA]; exact hbV⟩
  have hF2 : 2 ≤ #F := by dsimp only [F, P]; rwa [← outDeg_def]
  rcases card_pos.mp (by rw [card_erase_of_mem haF]; omega : 0 < #(F.erase a)) with ⟨c, hc⟩
  rcases mem_erase.mp hc with ⟨hca, hcF⟩
  rcases mem_filter.mp hcF with ⟨hcs, hcV⟩
  rcases mem_sdiff.mp hcs with ⟨hcX, hcP⟩
  exact ⟨c, mem_sdiff.mpr ⟨hcX, fun h ↦ hcP (mem_insert_of_mem (mem_erase.mpr ⟨hca, h⟩))⟩,
    fun h ↦ hcP (h ▸ mem_insert_self _ _), hcV⟩

private lemma exists_two_in_of_three_le_inDeg [DecidableEq α] {X : Finset α} {r : α}
    {S : SplitSystem X} {A : Finset α} {a b : α} (hAer : A.erase a ∈ splitVertexSet r S)
    (hbA : b ∉ A) (hin3 : 3 ≤ inDeg r S (insert b (A.erase a))) :
    ∃ d₁ d₂ : α, d₁ ≠ d₂ ∧ d₁ ∈ A.erase a ∧ d₂ ∈ A.erase a ∧
      (insert b (A.erase a)).erase d₁ ∈ splitVertexSet r S ∧
      (insert b (A.erase a)).erase d₂ ∈ splitVertexSet r S := by
  let P := insert b (A.erase a)
  let F := P.filter (fun d ↦ P.erase d ∈ splitVertexSet r S)
  have hbF : b ∈ F := mem_filter.mpr
    ⟨mem_insert_self _ _, by simp [P, erase_insert (fun h ↦ hbA (mem_of_mem_erase h)), hAer]⟩
  have hF3 : 3 ≤ #F := by dsimp only [F, P]; rwa [← inDeg_def]
  obtain ⟨d₁, d₂, hd₁e, hd₂e, hd12⟩ :=
    exists_two_of_two_le_card (by rw [card_erase_of_mem hbF]; omega : 2 ≤ #(F.erase b))
  rcases mem_erase.mp hd₁e with ⟨hd1b, hd₁F⟩; rcases mem_erase.mp hd₂e with ⟨hd2b, hd₂F⟩
  rcases mem_filter.mp hd₁F with ⟨hd₁P, hd₁V⟩; rcases mem_filter.mp hd₂F with ⟨hd₂P, hd₂V⟩
  exact ⟨d₁, d₂, hd12, (mem_insert.mp hd₁P).resolve_left hd1b,
    (mem_insert.mp hd₂P).resolve_left hd2b, hd₁V, hd₂V⟩

private lemma mie [DecidableEq α] {B : Finset α} {x y z : α} (hxz : x ≠ z) (hx : x ∈ B) :
    x ∈ insert y (B.erase z) := mem_insert_of_mem (mem_erase.mpr ⟨hxz, hx⟩)

private lemma nie [DecidableEq α] {B : Finset α} {x y z : α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ insert y (B.erase z) := by simp [hxy, hx]

private lemma zie [DecidableEq α] {B : Finset α} {y z : α} (hzy : z ≠ y) :
    z ∉ insert y (B.erase z) := by simp [hzy]

private lemma miie [DecidableEq α] {B : Finset α} {c x y z : α} (hxz : x ≠ z) (hx : x ∈ B) :
    x ∈ insert c (insert y (B.erase z)) := mem_insert_of_mem (mie hxz hx)

private lemma niie [DecidableEq α] {B : Finset α} {c x y z : α} (hxc : x ≠ c) (hxy : x ≠ y)
    (hx : x ∉ B) : x ∉ insert c (insert y (B.erase z)) := by simp [hxc, hxy, hx]

private lemma ziie [DecidableEq α] {B : Finset α} {c y z : α} (hzc : z ≠ c) (hzy : z ≠ y) :
    z ∉ insert c (insert y (B.erase z)) := by simp [hzc, hzy]

private lemma me_y [DecidableEq α] {B : Finset α} {y z w : α} (hyw : y ≠ w) :
    y ∈ (insert y (B.erase z)).erase w := mem_erase.mpr ⟨hyw, mem_insert_self _ _⟩

private lemma meie [DecidableEq α] {B : Finset α} {x y z w : α} (hxw : x ≠ w) (hxz : x ≠ z)
    (hx : x ∈ B) : x ∈ (insert y (B.erase z)).erase w := mem_erase.mpr ⟨hxw, mie hxz hx⟩

private lemma neie [DecidableEq α] {B : Finset α} {x y z w : α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ (insert y (B.erase z)).erase w := fun h ↦ nie hxy hx (mem_of_mem_erase h)

private lemma zeie [DecidableEq α] {B : Finset α} {y z w : α} (hzy : z ≠ y) :
    z ∉ (insert y (B.erase z)).erase w := fun h ↦ zie hzy (mem_of_mem_erase h)

private lemma meie_i [DecidableEq α] {B : Finset α} {c x y z w : α} (hxw : x ≠ w) (hxz : x ≠ z)
    (hx : x ∈ B) : x ∈ insert c ((insert y (B.erase z)).erase w) :=
  mem_insert_of_mem (meie hxw hxz hx)

private lemma nieie [DecidableEq α] {B : Finset α} {c x y z w : α} (hxc : x ≠ c) (hxy : x ≠ y)
    (hx : x ∉ B) : x ∉ insert c ((insert y (B.erase z)).erase w) := by simp [hxc, hxy, hx]

private lemma wieie [DecidableEq α] {B : Finset α} {c y z w : α} (hwc : w ≠ c) :
    w ∉ insert c ((insert y (B.erase z)).erase w) := by simp [hwc]

private lemma zieie [DecidableEq α] {B : Finset α} {c y z w : α} (hzc : z ≠ c) (hzy : z ≠ y) :
    z ∉ insert c ((insert y (B.erase z)).erase w) := by simp [hzc, hzy]

private lemma mc_y [DecidableEq α] {B : Finset α} {c y z w : α} (hyw : y ≠ w) :
    y ∈ insert c ((insert y (B.erase z)).erase w) := mem_insert_of_mem (me_y hyw)

private lemma a_ne_notMem {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∉ A) : x ≠ y :=
  fun h ↦ hy (h ▸ hx)

private lemma ni [DecidableEq α] {B : Finset α} {x y : α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ insert y B := by simp [hxy, hx]

private lemma refute_pos4 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {S₁ S₂ S₃ S₄ : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (h1 : S₁ ∈ splitVertexSet r S) (h2 : S₂ ∈ splitVertexSet r S)
    (h3 : S₃ ∈ splitVertexSet r S) (h4 : S₄ ∈ splitVertexSet r S)
    (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (p1 : u ∈ S₁ ∧ v ∈ S₁ ∧ z₁ ∈ S₁ ∧ z₂ ∉ S₁ ∧ z₃ ∉ S₁ ∧ z₄ ∉ S₁)
    (p2 : u ∈ S₂ ∧ v ∈ S₂ ∧ z₁ ∉ S₂ ∧ z₂ ∈ S₂ ∧ z₃ ∉ S₂ ∧ z₄ ∉ S₂)
    (p3 : u ∈ S₃ ∧ v ∈ S₃ ∧ z₁ ∉ S₃ ∧ z₂ ∉ S₃ ∧ z₃ ∈ S₃ ∧ z₄ ∉ S₃)
    (p4 : u ∈ S₄ ∧ v ∈ S₄ ∧ z₁ ∉ S₄ ∧ z₂ ∉ S₄ ∧ z₃ ∉ S₄ ∧ z₄ ∈ S₄) : False :=
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4 (sub h1 p1.1) (sub h1 p1.2.1) (sub h1 p1.2.2.1)
    (sub h2 p2.2.2.2.1) (sub h3 p3.2.2.2.2.1) (sub h4 p4.2.2.2.2.2) hnd
    (Or.inl (mem_six_pos₁ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2))
    (Or.inl (mem_six_pos₂ p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2))
    (Or.inl (mem_six_pos₃ p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2))
    (Or.inl (mem_six_pos₄ p4.1 p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2))

private lemma refute_neg4 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {S₁ S₂ S₃ S₄ : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (h1 : S₁ ∈ splitVertexSet r S) (h2 : S₂ ∈ splitVertexSet r S)
    (h3 : S₃ ∈ splitVertexSet r S) (h4 : S₄ ∈ splitVertexSet r S)
    (huX : u ∈ X) (hvX : v ∈ X) (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (p1 : u ∉ S₁ ∧ v ∉ S₁ ∧ z₁ ∉ S₁ ∧ z₂ ∈ S₁ ∧ z₃ ∈ S₁ ∧ z₄ ∈ S₁)
    (p2 : u ∉ S₂ ∧ v ∉ S₂ ∧ z₁ ∈ S₂ ∧ z₂ ∉ S₂ ∧ z₃ ∈ S₂ ∧ z₄ ∈ S₂)
    (p3 : u ∉ S₃ ∧ v ∉ S₃ ∧ z₁ ∈ S₃ ∧ z₂ ∈ S₃ ∧ z₃ ∉ S₃ ∧ z₄ ∈ S₃)
    (p4 : u ∉ S₄ ∧ v ∉ S₄ ∧ z₁ ∈ S₄ ∧ z₂ ∈ S₄ ∧ z₃ ∈ S₄ ∧ z₄ ∉ S₄) : False :=
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4
    huX hvX (sub h2 p2.2.2.1) (sub h1 p1.2.2.2.1) (sub h1 p1.2.2.2.2.1) (sub h1 p1.2.2.2.2.2) hnd
    (Or.inr (mem_six_neg₁ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2))
    (Or.inr (mem_six_neg₂ p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2))
    (Or.inr (mem_six_neg₃ p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2))
    (Or.inr (mem_six_neg₄ p4.1 p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2))

private lemma refute_neg2_pos2 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {S₁ S₂ S₃ S₄ : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (h1 : S₁ ∈ splitVertexSet r S) (h2 : S₂ ∈ splitVertexSet r S)
    (h3 : S₃ ∈ splitVertexSet r S) (h4 : S₄ ∈ splitVertexSet r S)
    (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (p1 : u ∉ S₁ ∧ v ∉ S₁ ∧ z₁ ∉ S₁ ∧ z₂ ∈ S₁ ∧ z₃ ∈ S₁ ∧ z₄ ∈ S₁)
    (p2 : u ∉ S₂ ∧ v ∉ S₂ ∧ z₁ ∈ S₂ ∧ z₂ ∉ S₂ ∧ z₃ ∈ S₂ ∧ z₄ ∈ S₂)
    (p3 : u ∈ S₃ ∧ v ∈ S₃ ∧ z₁ ∉ S₃ ∧ z₂ ∉ S₃ ∧ z₃ ∈ S₃ ∧ z₄ ∉ S₃)
    (p4 : u ∈ S₄ ∧ v ∈ S₄ ∧ z₁ ∉ S₄ ∧ z₂ ∉ S₄ ∧ z₃ ∉ S₄ ∧ z₄ ∈ S₄) : False :=
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4 (sub h3 p3.1) (sub h3 p3.2.1) (sub h2 p2.2.2.1)
    (sub h1 p1.2.2.2.1) (sub h3 p3.2.2.2.2.1) (sub h4 p4.2.2.2.2.2) hnd
    (Or.inr (mem_six_neg₁ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2))
    (Or.inr (mem_six_neg₂ p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2))
    (Or.inl (mem_six_pos₃ p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2))
    (Or.inl (mem_six_pos₄ p4.1 p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2))

private lemma refute_neg_pos_neg2 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {S₁ S₂ S₃ S₄ : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (h1 : S₁ ∈ splitVertexSet r S) (h2 : S₂ ∈ splitVertexSet r S)
    (h3 : S₃ ∈ splitVertexSet r S) (h4 : S₄ ∈ splitVertexSet r S)
    (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (p1 : u ∉ S₁ ∧ v ∉ S₁ ∧ z₁ ∉ S₁ ∧ z₂ ∈ S₁ ∧ z₃ ∈ S₁ ∧ z₄ ∈ S₁)
    (p2 : u ∈ S₂ ∧ v ∈ S₂ ∧ z₁ ∉ S₂ ∧ z₂ ∈ S₂ ∧ z₃ ∉ S₂ ∧ z₄ ∉ S₂)
    (p3 : u ∉ S₃ ∧ v ∉ S₃ ∧ z₁ ∈ S₃ ∧ z₂ ∈ S₃ ∧ z₃ ∉ S₃ ∧ z₄ ∈ S₃)
    (p4 : u ∉ S₄ ∧ v ∉ S₄ ∧ z₁ ∈ S₄ ∧ z₂ ∈ S₄ ∧ z₃ ∈ S₄ ∧ z₄ ∉ S₄) : False :=
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4 (sub h2 p2.1) (sub h2 p2.2.1)
    (sub h3 p3.2.2.1) (sub h1 p1.2.2.2.1) (sub h1 p1.2.2.2.2.1) (sub h1 p1.2.2.2.2.2) hnd
    (Or.inr (mem_six_neg₁ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2))
    (Or.inl (mem_six_pos₂ p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2))
    (Or.inr (mem_six_neg₃ p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2))
    (Or.inr (mem_six_neg₄ p4.1 p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2))

private lemma refute_in2_out2 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A S₁ S₂ T₁ T₂ : Finset α} {u v d₂ d₁ y₂ y₁ : α}
    (h1 : S₁.erase d₁ ∈ splitVertexSet r S) (h2 : S₂.erase d₂ ∈ splitVertexSet r S)
    (h3 : T₁ ∈ splitVertexSet r S) (h4 : T₂ ∈ splitVertexSet r S)
    (hA1 : [u, d₂, d₁].Nodup) (hA2 : [v, y₂, y₁].Nodup)
    (huA : u ∈ A) (hd2A : d₂ ∈ A) (hd1A : d₁ ∈ A) (hvA : v ∉ A) (hy2A : y₂ ∉ A) (hy1A : y₁ ∉ A)
    (hs1 : u ∈ S₁ ∧ v ∈ S₁ ∧ d₂ ∈ S₁ ∧ y₂ ∉ S₁ ∧ y₁ ∉ S₁)
    (hs2 : u ∈ S₂ ∧ v ∈ S₂ ∧ d₁ ∈ S₂ ∧ y₂ ∉ S₂ ∧ y₁ ∉ S₂)
    (ht1 : u ∉ T₁ ∧ v ∉ T₁ ∧ d₂ ∈ T₁ ∧ d₁ ∈ T₁ ∧ y₂ ∉ T₁ ∧ y₁ ∈ T₁)
    (ht2 : u ∉ T₂ ∧ v ∉ T₂ ∧ d₂ ∈ T₂ ∧ d₁ ∈ T₂ ∧ y₂ ∈ T₂ ∧ y₁ ∉ T₂) :
    False := by
  have hp : ([u, d₂, d₁] ++ [v, y₂, y₁]).Perm [u, v, d₂, d₁, y₂, y₁] := by
    simpa using (by decide : ([0, 2, 3, 1, 4, 5] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
      ![u, v, d₂, d₁, y₂, y₁]
  have hnd := nodup_3_3 A hp hA1 hA2 huA hd2A hd1A hvA hy2A hy1A
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  rcases hnd' with ⟨⟨_, hud2, hud1, _⟩, ⟨hvd2, hvd1, _⟩, ⟨hd2d1, _⟩, _⟩
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  have hu1 := mem_erase.mpr ⟨hud1, hs1.1⟩; have hv1 := mem_erase.mpr ⟨hvd1, hs1.2.1⟩
  have hd21 := mem_erase.mpr ⟨hd2d1, hs1.2.2.1⟩
  have hd12 := mem_erase.mpr ⟨Ne.symm hd2d1, hs2.2.2.1⟩
  refine not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4 (sub h1 hu1) (sub h1 hv1) (sub h1 hd21)
    (sub h2 hd12) (sub h4 ht2.2.2.2.2.1) (sub h3 ht1.2.2.2.2.2) hnd
    (Or.inl (mem_six_pos₁ hu1 hv1 hd21 (notMem_erase _ _)
      (fun h ↦ hs1.2.2.2.1 (mem_of_mem_erase h)) (fun h ↦ hs1.2.2.2.2 (mem_of_mem_erase h))))
    (Or.inl (mem_six_pos₂ (mem_erase.mpr ⟨hud2, hs2.1⟩) (mem_erase.mpr ⟨hvd2, hs2.2.1⟩)
      (notMem_erase _ _) hd12
      (fun h ↦ hs2.2.2.2.1 (mem_of_mem_erase h)) (fun h ↦ hs2.2.2.2.2 (mem_of_mem_erase h))))
    (Or.inr (mem_six_neg₃ ht1.1 ht1.2.1 ht1.2.2.1 ht1.2.2.2.1 ht1.2.2.2.2.1 ht1.2.2.2.2.2))
    (Or.inr (mem_six_neg₄ ht2.1 ht2.2.1 ht2.2.2.1 ht2.2.2.2.1 ht2.2.2.2.2.1 ht2.2.2.2.2.2))

end Helpers

section CaseTwoIn

variable {α : Type*} [DecidableEq α]

private lemma l261_not_both_in {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h5 : 5 ≤ #A)
    {a b : Fin 3 → α} (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi_in : (insert (b i) (A.erase (a i))).erase (a k) ∈ splitVertexSet r S)
    (hj_in : (insert (b j) (A.erase (a j))).erase (a k) ∈ splitVertexSet r S) : False := by
  have hbi := inj_of_nodup_triple hb_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  obtain ⟨a₃, a₄, ha₃A, ha₄A, ha34, ha3i, ha3j, ha3k, ha4i, ha4j, ha4k⟩ :=
    exists_two_fifth_mem h5 (a i) (a j) (a k)
  have hnd := nodup_3_3 A (List.Perm.refl _)
    (nodup_triple_iff.mpr ⟨⟨ha34, ha3k⟩, ha4k⟩)
    (perm_nodup_triple hb_nd hjk.symm hik.symm hij.symm)
    ha₃A ha₄A (ha k) (hbA k) (hbA j) (hbA i)
  refine refute_pos4 hr hS hA (hdiag k) hj_in hi_in hnd
    ⟨ha₃A, ha₄A, ha k, hbA k, hbA j, hbA i⟩
    ⟨mie ha3k ha₃A, mie ha4k ha₄A, zie (hab k k),
      mem_insert_self _ _, nie (hbi.ne hjk) (hbA j), nie (hbi.ne hik) (hbA i)⟩
    ⟨meie ha3k ha3j ha₃A, meie ha4k ha4j ha₄A, notMem_erase _ _,
      neie (hbi.ne hjk.symm) (hbA k), me_y (hab k j).symm, neie (hbi.ne hij) (hbA i)⟩
    ⟨meie ha3k ha3i ha₃A, meie ha4k ha4i ha₄A, notMem_erase _ _,
      neie (hbi.ne hik.symm) (hbA k), neie (hbi.ne hij.symm) (hbA j), me_y (hab k i).symm⟩

private lemma step2_insert_notMem {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    {p q k : Fin 3} (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k)
    {d₁ d₂ : α} (hd12 : d₁ ≠ d₂) (hd₁e : d₁ ∈ A.erase (a p)) (hd₂e : d₂ ∈ A.erase (a p))
    (hd1ak : d₁ ≠ a k) (hd2ak : d₂ ≠ a k)
    (hd₁V : (insert (b p) (A.erase (a p))).erase d₁ ∈ splitVertexSet r S)
    (hd₂V : (insert (b p) (A.erase (a p))).erase d₂ ∈ splitVertexSet r S) :
    insert (b k) (insert (b p) (A.erase (a k))) ∉ splitVertexSet r S := by
  intro hins
  have hrA := notMem_of_mem_splitVertexSet hr hA
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout
  have hbX := b_memX hout; have hab := a_ne_b hin hout
  rcases mem_erase.mp hd₁e with ⟨hd1ap, hd₁A⟩; rcases mem_erase.mp hd₂e with ⟨hd2ap, hd₂A⟩
  have hp : ([d₁, d₂, a k] ++ [r, b q, b p]).Perm [r, b q, b p, d₁, d₂, a k] := by
    simpa using (by decide : ([3, 4, 5, 0, 1, 2] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
      ![r, b q, b p, d₁, d₂, a k]
  have hnd := nodup_3_3 A hp (nodup_triple_iff.mpr ⟨⟨hd12, hd1ak⟩, hd2ak⟩)
    (nodup_triple_iff.mpr ⟨⟨(b_ne_r hout q).symm, (b_ne_r hout p).symm⟩, hbi.ne hpq.symm⟩)
    hd₁A hd₂A (ha k) hrA (hbA q) (hbA p)
  have hnr : ∀ V ∈ splitVertexSet r S, r ∉ V := fun V hV ↦ notMem_of_mem_splitVertexSet hr hV
  refine refute_neg4 hr hS hA hd₁V hd₂V hins hr (hbX q) hnd
    ⟨hrA, hbA q, hbA p, hd₁A, hd₂A, ha k⟩
    ⟨hnr _ hd₁V, neie (hbi.ne hpq.symm) (hbA q), me_y (a_ne_notMem hd₁A (hbA p)).symm,
      notMem_erase _ _, meie hd12.symm hd2ap hd₂A, meie hd1ak.symm (hai.ne hpk.symm) (ha k)⟩
    ⟨hnr _ hd₂V, neie (hbi.ne hpq.symm) (hbA q), me_y (a_ne_notMem hd₂A (hbA p)).symm,
      meie hd12 hd1ap hd₁A, notMem_erase _ _, meie hd2ak.symm (hai.ne hpk.symm) (ha k)⟩
    ⟨hnr _ hins, niie (hbi.ne hqk) (hbi.ne hpq.symm) (hbA q),
      mem_insert_of_mem (mem_insert_self _ _), miie hd1ak hd₁A, miie hd2ak hd₂A,
      ziie (hab k k) (hab k p)⟩

private lemma outDeg_le_two_of_two_inDeg_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h5 : 5 ≤ #A)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi3 : inDeg r S (insert (b i) (A.erase (a i))) = 3)
    (hj3 : inDeg r S (insert (b j) (A.erase (a j))) = 3) :
    outDeg r S (insert (b k) (A.erase (a k))) ≤ 2 := by
  by_contra hgt
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  obtain ⟨c₁, c₂, hc12, hc₁s, hc₂s, hc1bk, hc2bk, hc₁V, hc₂V⟩ :=
    exists_two_out_of_three_le_outDeg hr hA hin hout k (by omega)
  rcases mem_sdiff.mp hc₁s with ⟨_, hc1A⟩; rcases mem_sdiff.mp hc₂s with ⟨_, hc2A⟩
  have hnot_both : (insert (b i) (A.erase (a i))).erase (a k) ∉ splitVertexSet r S ∨
      (insert (b j) (A.erase (a j))).erase (a k) ∉ splitVertexSet r S := by
    by_contra hboth; push Not at hboth
    exact l261_not_both_in hr hS hA h5 hb_nd hin hout hdiag hij hik hjk hboth.1 hboth.2
  suffices hstep : ∀ {p q : Fin 3}, p ≠ q → p ≠ k → q ≠ k →
      inDeg r S (insert (b p) (A.erase (a p))) = 3 →
      (insert (b p) (A.erase (a p))).erase (a k) ∉ splitVertexSet r S → False by
    rcases hnot_both with hni | hnj
    · exact hstep hij hik hjk hi3 hni
    · exact hstep hij.symm hjk hik hj3 hnj
  intro p q hpq hpk hqk hp3 hnpk
  obtain ⟨d₁, d₂, hd12, hd₁e, hd₂e, hd₁V, hd₂V⟩ :=
    exists_two_in_of_three_le_inDeg (a_mem_of_w hin p).2 (hbA p) (by omega)
  rcases mem_erase.mp hd₁e with ⟨hd1ap, hd₁A⟩; rcases mem_erase.mp hd₂e with ⟨hd2ap, hd₂A⟩
  have hd1ak : d₁ ≠ a k := fun h ↦ hnpk (h ▸ hd₁V)
  have hd2ak : d₂ ≠ a k := fun h ↦ hnpk (h ▸ hd₂V)
  have hins_not := step2_insert_notMem hr hS hA ha_nd hb_nd hin hout hpq hpk hqk
    hd12 hd₁e hd₂e hd1ak hd2ak hd₁V hd₂V
  have hc1bp : c₁ ≠ b p := fun h ↦ hins_not <| by
    rw [insert_comm (b k) (b p)]; exact h ▸ hc₁V
  have hc2bp : c₂ ≠ b p := fun h ↦ hins_not <| by
    rw [insert_comm (b k) (b p)]; exact h ▸ hc₂V
  have hp : ([a k, d₂, d₁] ++ [b p, c₂, c₁]).Perm [a k, b p, c₂, c₁, d₂, d₁] := by
    simpa using (by decide : ([0, 4, 5, 1, 2, 3] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
      ![a k, b p, c₂, c₁, d₂, d₁]
  have hnd := nodup_3_3 A hp (nodup_triple_iff.mpr ⟨⟨hd2ak.symm, hd1ak.symm⟩, hd12.symm⟩)
    (nodup_triple_iff.mpr ⟨⟨hc2bp.symm, hc1bp.symm⟩, hc12.symm⟩)
    (ha k) hd₂A hd₁A (hbA p) hc2A hc1A
  refine refute_neg2_pos2 hr hS hc₁V hc₂V hd₁V hd₂V hnd
    ⟨ziie (a_ne_notMem (ha k) hc1A) (hab k k), niie hc1bp.symm (hbi.ne hpk) (hbA p),
      niie hc12.symm hc2bk hc2A, mem_insert_self _ _, miie hd2ak hd₂A, miie hd1ak hd₁A⟩
    ⟨ziie (a_ne_notMem (ha k) hc2A) (hab k k), niie hc2bp.symm (hbi.ne hpk) (hbA p),
      mem_insert_self _ _, niie hc12 hc1bk hc1A, miie hd2ak hd₂A, miie hd1ak hd₁A⟩
    ⟨meie hd1ak.symm (hai.ne hpk.symm) (ha k), me_y (a_ne_notMem hd₁A (hbA p)).symm,
      neie hc2bp hc2A, neie hc1bp hc1A, meie hd12.symm hd2ap hd₂A, notMem_erase _ _⟩
    ⟨meie hd2ak.symm (hai.ne hpk.symm) (ha k), me_y (a_ne_notMem hd₂A (hbA p)).symm,
      neie hc2bp hc2A, neie hc1bp hc1A, notMem_erase _ _, meie hd12 hd1ap hd₁A⟩

private lemma exists_partner_good_of_aligned_in {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (hno_cross : ∀ i j : Fin 3, i ≠ j → insert (b j) (A.erase (a i)) ∉ splitVertexSet r S)
    (hin0 : inDeg r S (insert (b 0) (A.erase (a 0))) = 3)
    (hout0 : outDeg r S (insert (b 0) (A.erase (a 0))) = 2)
    (hin1 : inDeg r S (insert (b 1) (A.erase (a 1))) = 3)
    (ha2_not : (insert (b 0) (A.erase (a 0))).erase (a 2) ∉ splitVertexSet r S)
    (ha0_not : (insert (b 1) (A.erase (a 1))).erase (a 0) ∉ splitVertexSet r S) :
    ∃ a' ∈ insert (b 0) (A.erase (a 0)),
      (insert (b 0) (A.erase (a 0))).erase a' ∈ splitVertexSet r S ∧
      outDeg r S ((insert (b 0) (A.erase (a 0))).erase a') = 1 := by
  have hrA := notMem_of_mem_splitVertexSet hr hA
  have hnr : ∀ V ∈ splitVertexSet r S, r ∉ V := fun V hV ↦ notMem_of_mem_splitVertexSet hr hV
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout
  have hbX := b_memX hout; have hab := a_ne_b hin hout
  let P₀ := insert (b 0) (A.erase (a 0))
  let P₁ := insert (b 1) (A.erase (a 1))
  let P₂ := insert (b 2) (A.erase (a 2))
  obtain ⟨d₀1, d₀2, hd012, hd₀1e, hd₀2e, hd₀1V, hd₀2V⟩ :=
    exists_two_in_of_three_le_inDeg (a_mem_of_w hin 0).2 (hbA 0) (by omega)
  obtain ⟨d₁1, d₁2, hd112, hd₁1e, hd₁2e, hd₁1V, hd₁2V⟩ :=
    exists_two_in_of_three_le_inDeg (a_mem_of_w hin 1).2 (hbA 1) (by omega)
  obtain ⟨c₁, hc₁s, hc1b0, hc₁V⟩ :=
    exists_out_of_two_le_outDeg hr hA (ha 0) (hbA 0) (b_mem_of_w hout 0).2 (by omega)
  rcases mem_erase.mp hd₀1e with ⟨hd01a0, hd₀1A⟩; rcases mem_erase.mp hd₀2e with ⟨hd02a0, hd₀2A⟩
  rcases mem_erase.mp hd₁1e with ⟨hd11a1, hd₁1A⟩; rcases mem_erase.mp hd₁2e with ⟨hd12a1, hd₁2A⟩
  rcases mem_sdiff.mp hc₁s with ⟨hc₁X, hc1A⟩
  have hd01a2 : d₀1 ≠ a 2 := fun h ↦ ha2_not (h ▸ hd₀1V)
  have hd02a2 : d₀2 ≠ a 2 := fun h ↦ ha2_not (h ▸ hd₀2V)
  have hd11a0 : d₁1 ≠ a 0 := fun h ↦ ha0_not (h ▸ hd₁1V)
  have hd12a0 : d₁2 ≠ a 0 := fun h ↦ ha0_not (h ▸ hd₁2V)
  have hstep4 : ¬ (insert c₁ (P₀.erase d₀1) ∈ splitVertexSet r S ∧
      insert c₁ (P₀.erase d₀2) ∈ splitVertexSet r S) := by
    rintro ⟨h41, h42⟩
    by_cases hc1b12 : c₁ = b 1 ∨ c₁ = b 2
    · have hsub4 : ∀ k m : Fin 3, k ≠ 0 → m ≠ 0 → k ≠ m → c₁ = b k → False := by
        intro k m hk0 hm0 hkm hck
        subst hck
        have hp : ([d₀1, d₀2] ++ [r, b m, b k, b 0]).Perm [r, b m, d₀1, d₀2, b k, b 0] := by
          simpa using (by decide : ([2, 3, 0, 1, 4, 5] : List (Fin 6)).Perm
            [0, 1, 2, 3, 4, 5]).map ![r, b m, d₀1, d₀2, b k, b 0]
        have hnd := nodup_2_4 A hp hd012 (nodup_quad_iff.mpr
          ⟨⟨(b_ne_r hout m).symm, (b_ne_r hout k).symm, (b_ne_r hout 0).symm⟩,
            ⟨hbi.ne hkm.symm, hbi.ne hm0⟩, hbi.ne hk0⟩)
          hd₀1A hd₀2A hrA (hbA m) (hbA k) (hbA 0)
        refine refute_neg4 hr hS h41 h42 (b_mem_of_w hout 0).2 (b_mem_of_w hout k).2
          hr (hbX m) hnd
          ⟨hnr _ h41, nieie (hbi.ne hkm.symm) (hbi.ne hm0) (hbA m),
            wieie (a_ne_notMem hd₀1A (hbA k)), meie_i hd012.symm hd02a0 hd₀2A,
            mem_insert_self _ _, mc_y (a_ne_notMem hd₀1A (hbA 0)).symm⟩
          ⟨hnr _ h42, nieie (hbi.ne hkm.symm) (hbi.ne hm0) (hbA m),
            meie_i hd012 hd01a0 hd₀1A, wieie (a_ne_notMem hd₀2A (hbA k)),
            mem_insert_self _ _, mc_y (a_ne_notMem hd₀2A (hbA 0)).symm⟩
          ⟨hnr _ (b_mem_of_w hout 0).2, ni (hbi.ne hm0) (hbA m),
            mem_insert_of_mem hd₀1A, mem_insert_of_mem hd₀2A,
            ni (hbi.ne hk0) (hbA k), mem_insert_self _ _⟩
          ⟨hnr _ (b_mem_of_w hout k).2, ni (hbi.ne hkm.symm) (hbA m),
            mem_insert_of_mem hd₀1A, mem_insert_of_mem hd₀2A,
            mem_insert_self _ _, ni (hbi.ne hk0.symm) (hbA 0)⟩
      rcases hc1b12 with h | h
      · exact hsub4 1 2 (by decide) (by decide) (by decide) h
      · exact hsub4 2 1 (by decide) (by decide) (by decide) h
    · push Not at hc1b12
      have hp : ([d₀2, d₀1] ++ [b 0, c₁, b 2, b 1]).Perm [b 0, c₁, b 2, b 1, d₀2, d₀1] := by
        simpa using (by decide : ([4, 5, 0, 1, 2, 3] : List (Fin 6)).Perm
          [0, 1, 2, 3, 4, 5]).map ![b 0, c₁, b 2, b 1, d₀2, d₀1]
      have hnd := nodup_2_4 A hp hd012.symm (nodup_quad_iff.mpr
        ⟨⟨hc1b0.symm, hbi.ne (by decide), hbi.ne (by decide)⟩,
          ⟨hc1b12.2, hc1b12.1⟩, hbi.ne (by decide)⟩)
        hd₀2A hd₀1A (hbA 0) hc1A (hbA 2) (hbA 1)
      refine refute_neg2_pos2 hr hS (b_mem_of_w hout 1).2 (b_mem_of_w hout 2).2 h41 h42 hnd
        ⟨ni (hbi.ne (by decide)) (hbA 0), ni hc1b12.1 hc1A, ni (hbi.ne (by decide)) (hbA 2),
          mem_insert_self _ _, mem_insert_of_mem hd₀2A, mem_insert_of_mem hd₀1A⟩
        ⟨ni (hbi.ne (by decide)) (hbA 0), ni hc1b12.2 hc1A, mem_insert_self _ _,
          ni (hbi.ne (by decide)) (hbA 1), mem_insert_of_mem hd₀2A, mem_insert_of_mem hd₀1A⟩
        ⟨mc_y (a_ne_notMem hd₀1A (hbA 0)).symm, mem_insert_self _ _,
          nieie hc1b12.2.symm (hbi.ne (by decide)) (hbA 2),
          nieie hc1b12.1.symm (hbi.ne (by decide)) (hbA 1),
          meie_i hd012.symm hd02a0 hd₀2A, wieie (a_ne_notMem hd₀1A hc1A)⟩
        ⟨mc_y (a_ne_notMem hd₀2A (hbA 0)).symm, mem_insert_self _ _,
          nieie hc1b12.2.symm (hbi.ne (by decide)) (hbA 2),
          nieie hc1b12.1.symm (hbi.ne (by decide)) (hbA 1),
          wieie (a_ne_notMem hd₀2A hc1A), meie_i hd012 hd01a0 hd₀1A⟩
  obtain ⟨d₀₁, d₀₂, hd0_ne, hd₀₁A, hd₀₂A, hd01a0, hd02a0, hd01a2, hd02a2,
      hd₀₁V, hd₀₂V, hnot4⟩ :
      ∃ d₀₁ d₀₂ : α, d₀₁ ≠ d₀₂ ∧ d₀₁ ∈ A ∧ d₀₂ ∈ A ∧ d₀₁ ≠ a 0 ∧ d₀₂ ≠ a 0 ∧
        d₀₁ ≠ a 2 ∧ d₀₂ ≠ a 2 ∧ P₀.erase d₀₁ ∈ splitVertexSet r S ∧
        P₀.erase d₀₂ ∈ splitVertexSet r S ∧
        insert c₁ (P₀.erase d₀₂) ∉ splitVertexSet r S := by
    by_cases h42 : insert c₁ (P₀.erase d₀2) ∈ splitVertexSet r S
    · exact ⟨d₀2, d₀1, hd012.symm, hd₀2A, hd₀1A, hd02a0, hd01a0, hd02a2, hd01a2,
        hd₀2V, hd₀1V, fun h41 ↦ hstep4 ⟨h41, h42⟩⟩
    · exact ⟨d₀1, d₀2, hd012, hd₀1A, hd₀2A, hd01a0, hd02a0, hd01a2, hd02a2,
        hd₀1V, hd₀2V, h42⟩
  have hstep5 : d₀₂ ≠ d₁1 ∧ d₀₂ ≠ d₁2 := by
    by_contra h5
    have h5' : d₀₂ = d₁1 ∨ d₀₂ = d₁2 := by tauto
    obtain ⟨d₁₂, hd1_ne, hd₁₂A, hd02a1, hd12a1, hd12a0, hP1d02, hd₁₂V⟩ :
        ∃ d₁₂ : α, d₀₂ ≠ d₁₂ ∧ d₁₂ ∈ A ∧ d₀₂ ≠ a 1 ∧ d₁₂ ≠ a 1 ∧ d₁₂ ≠ a 0 ∧
          P₁.erase d₀₂ ∈ splitVertexSet r S ∧ P₁.erase d₁₂ ∈ splitVertexSet r S := by
      rcases h5' with rfl | rfl
      · exact ⟨d₁2, hd112, hd₁2A, hd11a1, hd12a1, hd12a0, hd₁1V, hd₁2V⟩
      · exact ⟨d₁1, hd112.symm, hd₁1A, hd12a1, hd11a1, hd11a0, hd₁2V, hd₁1V⟩
    by_cases hd12a2 : d₁₂ = a 2
    · by_cases hd01a1 : d₀₁ = a 1
      · have hP0a1 : P₀.erase (a 1) ∈ splitVertexSet r S := hd01a1 ▸ hd₀₁V
        have hp : ([a 0, d₀₂, a 2, a 1] ++ [b 1, b 0]).Perm [a 0, b 1, d₀₂, a 2, b 0, a 1] := by
          simpa using (by decide : ([0, 2, 3, 5, 1, 4] : List (Fin 6)).Perm
            [0, 1, 2, 3, 4, 5]).map ![a 0, b 1, d₀₂, a 2, b 0, a 1]
        have hnd := nodup_4_2 A hp (nodup_quad_iff.mpr
          ⟨⟨hd02a0.symm, hai.ne (by decide), hai.ne (by decide)⟩,
            ⟨hd02a2, hd02a1⟩, hai.ne (by decide)⟩)
          (hbi.ne (by decide : (1 : Fin 3) ≠ 0)) (ha 0) hd₀₂A (ha 2) (ha 1) (hbA 1) (hbA 0)
        refine refute_neg_pos_neg2 hr hS hd₀₂V hP1d02 (a_mem_of_w hin 0).2 hP0a1 hnd
          ⟨zeie (hab 0 0), neie (hbi.ne (by decide)) (hbA 1), notMem_erase _ _,
            meie hd02a2.symm (hai.ne (by decide)) (ha 2),
            me_y (a_ne_notMem hd₀₂A (hbA 0)).symm, meie hd02a1.symm (hai.ne (by decide)) (ha 1)⟩
          ⟨meie hd02a0.symm (hai.ne (by decide)) (ha 0),
            me_y (a_ne_notMem hd₀₂A (hbA 1)).symm, notMem_erase _ _,
            meie hd02a2.symm (hai.ne (by decide)) (ha 2),
            neie (hbi.ne (by decide)) (hbA 0), zeie (hab 1 1)⟩
          ⟨notMem_erase _ _, fun h ↦ hbA 1 (mem_of_mem_erase h), mem_erase.mpr ⟨hd02a0, hd₀₂A⟩,
            mem_erase.mpr ⟨hai.ne (by decide), ha 2⟩, fun h ↦ hbA 0 (mem_of_mem_erase h),
            mem_erase.mpr ⟨hai.ne (by decide), ha 1⟩⟩
          ⟨zeie (hab 0 0), neie (hbi.ne (by decide)) (hbA 1),
            meie hd02a1 hd02a0 hd₀₂A, meie (hai.ne (by decide)) (hai.ne (by decide)) (ha 2),
            me_y (hab 1 0).symm, notMem_erase _ _⟩
      · have hp : ([d₀₂, a 2, a 1, d₀₁] ++ [r, b 1]).Perm [r, b 1, d₀₂, a 2, a 1, d₀₁] := by
          simpa using (by decide : ([2, 3, 4, 5, 0, 1] : List (Fin 6)).Perm
            [0, 1, 2, 3, 4, 5]).map ![r, b 1, d₀₂, a 2, a 1, d₀₁]
        have hnd := nodup_4_2 A hp (nodup_quad_iff.mpr
          ⟨⟨hd02a2, hd02a1, hd0_ne.symm⟩, ⟨hai.ne (by decide), hd01a2.symm⟩, Ne.symm hd01a1⟩)
          (b_ne_r hout 1).symm hd₀₂A (ha 2) (ha 1) hd₀₁A hrA (hbA 1)
        refine refute_neg4 hr hS hd₀₂V (hdiag 2) (a_mem_of_w hin 1).2 hd₀₁V hr (hbX 1) hnd
          ⟨hnr _ hd₀₂V, neie (hbi.ne (by decide)) (hbA 1), notMem_erase _ _,
            meie hd02a2.symm (hai.ne (by decide)) (ha 2),
            meie hd02a1.symm (hai.ne (by decide)) (ha 1), meie hd0_ne hd01a0 hd₀₁A⟩
          ⟨hnr _ (hdiag 2), nie (hbi.ne (by decide)) (hbA 1), mie hd02a2 hd₀₂A,
            zie (hab 2 2), mie (hai.ne (by decide)) (ha 1), mie hd01a2 hd₀₁A⟩
          ⟨hnr _ (a_mem_of_w hin 1).2, fun h ↦ hbA 1 (mem_of_mem_erase h),
            mem_erase.mpr ⟨hd02a1, hd₀₂A⟩, mem_erase.mpr ⟨hai.ne (by decide), ha 2⟩,
            notMem_erase _ _, mem_erase.mpr ⟨hd01a1, hd₀₁A⟩⟩
          ⟨hnr _ hd₀₁V, neie (hbi.ne (by decide)) (hbA 1),
            meie hd0_ne.symm hd02a0 hd₀₂A, meie hd01a2.symm (hai.ne (by decide)) (ha 2),
            meie (Ne.symm hd01a1) (hai.ne (by decide)) (ha 1), notMem_erase _ _⟩
    · have hp : ([d₀₂, d₁₂, a 2, a 0] ++ [r, b 0]).Perm [r, b 0, d₀₂, d₁₂, a 2, a 0] := by
        simpa using (by decide : ([2, 3, 4, 5, 0, 1] : List (Fin 6)).Perm
          [0, 1, 2, 3, 4, 5]).map ![r, b 0, d₀₂, d₁₂, a 2, a 0]
      have hnd := nodup_4_2 A hp (nodup_quad_iff.mpr
        ⟨⟨hd1_ne, hd02a2, hd02a0⟩, ⟨hd12a2, hd12a0⟩, hai.ne (by decide)⟩)
        (b_ne_r hout 0).symm hd₀₂A hd₁₂A (ha 2) (ha 0) hrA (hbA 0)
      refine refute_neg4 hr hS hP1d02 hd₁₂V (hdiag 2) (a_mem_of_w hin 0).2 hr (hbX 0) hnd
        ⟨hnr _ hP1d02, neie (hbi.ne (by decide)) (hbA 0), notMem_erase _ _,
          meie hd1_ne.symm hd12a1 hd₁₂A, meie hd02a2.symm (hai.ne (by decide)) (ha 2),
          meie hd02a0.symm (hai.ne (by decide)) (ha 0)⟩
        ⟨hnr _ hd₁₂V, neie (hbi.ne (by decide)) (hbA 0), meie hd1_ne hd02a1 hd₀₂A,
          notMem_erase _ _, meie (Ne.symm hd12a2) (hai.ne (by decide)) (ha 2),
          meie hd12a0.symm (hai.ne (by decide)) (ha 0)⟩
        ⟨hnr _ (hdiag 2), nie (hbi.ne (by decide)) (hbA 0), mie hd02a2 hd₀₂A,
          mie hd12a2 hd₁₂A, zie (hab 2 2), mie (hai.ne (by decide)) (ha 0)⟩
        ⟨hnr _ (a_mem_of_w hin 0).2, fun h ↦ hbA 0 (mem_of_mem_erase h),
          mem_erase.mpr ⟨hd02a0, hd₀₂A⟩, mem_erase.mpr ⟨hd12a0, hd₁₂A⟩,
          mem_erase.mpr ⟨hai.ne (by decide), ha 2⟩, notMem_erase _ _⟩
  let Q := P₀.erase d₀₂
  have hd₀₂P₀ : d₀₂ ∈ P₀ := mie hd02a0 hd₀₂A
  have hd₀₂Q : d₀₂ ∈ X.erase r \ Q :=
    mem_sdiff.mpr ⟨subset_erase_of_mem_splitVertexSet hr hA hd₀₂A, notMem_erase _ _⟩
  refine ⟨d₀₂, hd₀₂P₀, hd₀₂V, ?_⟩
  by_contra hout_ne
  let FQ := (X.erase r \ Q).filter (fun g ↦ insert g Q ∈ splitVertexSet r S)
  have hd₀₂FQ : d₀₂ ∈ FQ :=
    mem_filter.mpr ⟨hd₀₂Q, by simpa [Q, insert_erase hd₀₂P₀] using hdiag 0⟩
  have hQ1 : 1 ≤ #FQ := card_pos.mpr ⟨d₀₂, hd₀₂FQ⟩
  have hFQ2 : 2 ≤ #FQ := by
    have hne1 : #FQ ≠ 1 := by simpa [FQ, outDeg_def] using hout_ne
    omega
  rcases card_pos.mp (by rw [card_erase_of_mem hd₀₂FQ]; omega : 0 < #(FQ.erase d₀₂)) with ⟨g, hg⟩
  rcases mem_erase.mp hg with ⟨hgd, hgFQ⟩
  rcases mem_filter.mp hgFQ with ⟨hgQ, hgV⟩
  rcases mem_sdiff.mp hgQ with ⟨hgX, hgnQ⟩
  have hgc1 : g ≠ c₁ := fun h ↦ hnot4 (h ▸ hgV)
  have hga0 : g ≠ a 0 := by
    rintro rfl
    have hAer : insert (b 0) (A.erase d₀₂) ∈ splitVertexSet r S := by
      have heq : insert (a 0) Q = insert (b 0) (A.erase d₀₂) := by
        ext x
        simp only [Q, P₀, mem_insert, mem_erase]
        rcases eq_or_ne x (b 0) with rfl | hxb
        · exact iff_of_true (Or.inr ⟨(a_ne_notMem hd₀₂A (hbA 0)).symm, Or.inl rfl⟩) (Or.inl rfl)
        · rcases eq_or_ne x (a 0) with rfl | hxa
          · exact iff_of_true (Or.inl rfl) (Or.inr ⟨hd02a0.symm, ha 0⟩)
          · simp [hxb, hxa]
      exact heq ▸ hgV
    have hd02a1 : d₀₂ ≠ a 1 := fun h ↦ hno_cross 1 0 (by decide) (h ▸ hAer)
    have hp : ([d₀₂, a 0, a 1, a 2] ++ [r, b 1]).Perm [r, b 1, d₀₂, a 0, a 1, a 2] := by
      simpa using (by decide : ([2, 3, 4, 5, 0, 1] : List (Fin 6)).Perm
        [0, 1, 2, 3, 4, 5]).map ![r, b 1, d₀₂, a 0, a 1, a 2]
    have hnd := nodup_4_2 A hp (nodup_quad_iff.mpr
      ⟨⟨hd02a0, hd02a1, hd02a2⟩, ⟨hai.ne (by decide), hai.ne (by decide)⟩, hai.ne (by decide)⟩)
      (b_ne_r hout 1).symm hd₀₂A (ha 0) (ha 1) (ha 2) hrA (hbA 1)
    refine refute_neg4 hr hS hAer (a_mem_of_w hin 0).2 (a_mem_of_w hin 1).2 (a_mem_of_w hin 2).2
      hr (hbX 1) hnd
      ⟨hnr _ hAer, nie (hbi.ne (by decide)) (hbA 1), zie (a_ne_notMem hd₀₂A (hbA 0)),
        mie hd02a0.symm (ha 0), mie hd02a1.symm (ha 1), mie hd02a2.symm (ha 2)⟩
      ⟨hnr _ (a_mem_of_w hin 0).2, fun h ↦ hbA 1 (mem_of_mem_erase h),
        mem_erase.mpr ⟨hd02a0, hd₀₂A⟩, notMem_erase _ _,
        mem_erase.mpr ⟨hai.ne (by decide), ha 1⟩, mem_erase.mpr ⟨hai.ne (by decide), ha 2⟩⟩
      ⟨hnr _ (a_mem_of_w hin 1).2, fun h ↦ hbA 1 (mem_of_mem_erase h),
        mem_erase.mpr ⟨hd02a1, hd₀₂A⟩, mem_erase.mpr ⟨hai.ne (by decide), ha 0⟩,
        notMem_erase _ _, mem_erase.mpr ⟨hai.ne (by decide), ha 2⟩⟩
      ⟨hnr _ (a_mem_of_w hin 2).2, fun h ↦ hbA 1 (mem_of_mem_erase h),
        mem_erase.mpr ⟨hd02a2, hd₀₂A⟩, mem_erase.mpr ⟨hai.ne (by decide), ha 0⟩,
        mem_erase.mpr ⟨hai.ne (by decide), ha 1⟩, notMem_erase _ _⟩
  have hgA : g ∉ A := fun hgA ↦ hgnQ (meie hgd hga0 hgA)
  have hstep6b : ∀ S₄ ∈ splitVertexSet r S,
      (∀ x ∈ A, x ≠ a 0 → x ≠ d₀₂ → x ∈ S₄) →
      b 2 ∉ S₄ → b 1 ∈ S₄ → a 0 ∉ S₄ → False := by
    intro S₄ hS₄ hS₄A hS₄b2 hS₄b1 hS₄a0
    have hp : ([d₁1, d₁2, a 0] ++ [r, b 2, b 1]).Perm [r, b 2, d₁1, d₁2, b 1, a 0] := by
      simpa using (by decide : ([2, 3, 5, 0, 1, 4] : List (Fin 6)).Perm
        [0, 1, 2, 3, 4, 5]).map ![r, b 2, d₁1, d₁2, b 1, a 0]
    have hnd := nodup_3_3 A hp (nodup_triple_iff.mpr ⟨⟨hd112, hd11a0⟩, hd12a0⟩)
      (nodup_triple_iff.mpr ⟨⟨(b_ne_r hout 2).symm, (b_ne_r hout 1).symm⟩, hbi.ne (by decide)⟩)
      hd₁1A hd₁2A (ha 0) hrA (hbA 2) (hbA 1)
    refine refute_neg4 hr hS hd₁1V hd₁2V (a_mem_of_w hin 1).2 hS₄ hr (hbX 2) hnd
      ⟨hnr _ hd₁1V, neie (hbi.ne (by decide)) (hbA 2), notMem_erase _ _,
        meie hd112.symm hd12a1 hd₁2A, me_y (a_ne_notMem hd₁1A (hbA 1)).symm,
        meie hd11a0.symm (hai.ne (by decide)) (ha 0)⟩
      ⟨hnr _ hd₁2V, neie (hbi.ne (by decide)) (hbA 2), meie hd112 hd11a1 hd₁1A,
        notMem_erase _ _, me_y (a_ne_notMem hd₁2A (hbA 1)).symm,
        meie hd12a0.symm (hai.ne (by decide)) (ha 0)⟩
      ⟨hnr _ (a_mem_of_w hin 1).2, fun h ↦ hbA 2 (mem_of_mem_erase h),
        mem_erase.mpr ⟨hd11a1, hd₁1A⟩, mem_erase.mpr ⟨hd12a1, hd₁2A⟩,
        fun h ↦ hbA 1 (mem_of_mem_erase h), mem_erase.mpr ⟨hai.ne (by decide), ha 0⟩⟩
      ⟨hnr _ hS₄, hS₄b2, hS₄A d₁1 hd₁1A hd11a0 hstep5.1.symm,
        hS₄A d₁2 hd₁2A hd12a0 hstep5.2.symm, hS₄b1, hS₄a0⟩
  have hc1b1 : c₁ ≠ b 1 := fun h ↦ hstep6b (insert c₁ P₀) hc₁V
    (fun _ hx hx0 _ ↦ miie hx0 hx) (niie (h ▸ hbi.ne (by decide)) (hbi.ne (by decide)) (hbA 2))
    (h ▸ mem_insert_self _ _) (ziie (a_ne_notMem (ha 0) hc1A) (hab 0 0))
  have hgb1 : g ≠ b 1 := fun h ↦ hstep6b (insert g Q) hgV
    (fun _ hx hx0 hxd ↦ meie_i hxd hx0 hx)
    (nieie (h ▸ hbi.ne (by decide)) (hbi.ne (by decide)) (hbA 2))
    (h ▸ mem_insert_self _ _) (zieie (a_ne_notMem (ha 0) hgA) (hab 0 0))
  have hp : ([a 0, d₁2, d₁1] ++ [b 1, c₁, g]).Perm [a 0, b 1, c₁, g, d₁2, d₁1] := by
    simpa using (by decide : ([0, 4, 5, 1, 2, 3] : List (Fin 6)).Perm
      [0, 1, 2, 3, 4, 5]).map ![a 0, b 1, c₁, g, d₁2, d₁1]
  have hnd := nodup_3_3 A hp (nodup_triple_iff.mpr ⟨⟨hd12a0.symm, hd11a0.symm⟩, hd112.symm⟩)
    (nodup_triple_iff.mpr ⟨⟨hc1b1.symm, hgb1.symm⟩, hgc1.symm⟩)
    (ha 0) hd₁2A hd₁1A (hbA 1) hc1A hgA
  refine refute_neg2_pos2 hr hS hgV hc₁V hd₁1V hd₁2V hnd
    ⟨zieie (a_ne_notMem (ha 0) hgA) (hab 0 0),
      nieie hgb1.symm (hbi.ne (by decide)) (hbA 1),
      nieie hgc1.symm hc1b0 hc1A, mem_insert_self _ _,
      meie_i hstep5.2.symm hd12a0 hd₁2A, meie_i hstep5.1.symm hd11a0 hd₁1A⟩
    ⟨ziie (a_ne_notMem (ha 0) hc1A) (hab 0 0),
      niie hc1b1.symm (hbi.ne (by decide)) (hbA 1),
      mem_insert_self _ _, niie hgc1 (fun h ↦ hgA (by
        have : b 0 ∈ Q := me_y (a_ne_notMem hd₀₂A (hbA 0)).symm
        exact False.elim (hgnQ (h ▸ this)))) hgA,
      miie hd12a0 hd₁2A, miie hd11a0 hd₁1A⟩
    ⟨meie hd11a0.symm (hai.ne (by decide)) (ha 0), me_y (a_ne_notMem hd₁1A (hbA 1)).symm,
      neie hc1b1 hc1A, neie hgb1 hgA, meie hd112.symm hd12a1 hd₁2A, notMem_erase _ _⟩
    ⟨meie hd12a0.symm (hai.ne (by decide)) (ha 0), me_y (a_ne_notMem hd₁2A (hbA 1)).symm,
      neie hc1b1 hc1A, neie hgb1 hgA, notMem_erase _ _, meie hd112 hd11a1 hd₁1A⟩

/-- Case 2 in-degree branch of Lemma 4: if `5 ≤ #A`,
`#A ≤ #X - 4`, no cross-pairs exist, and two distinct partners of `A` have in-degree `3`,
then `A` has a partner either of degree at most `4` or with an in-neighbour of out-degree `1`. -/
theorem exists_partner_good_of_two_inDeg_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h5 : 5 ≤ #A) (h4 : #A ≤ #X - 4)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (hno_cross : ∀ i j : Fin 3, i ≠ j → insert (b j) (A.erase (a i)) ∉ splitVertexSet r S)
    {i j : Fin 3} (hij : i ≠ j)
    (hi3 : inDeg r S (insert (b i) (A.erase (a i))) = 3)
    (hj3 : inDeg r S (insert (b j) (A.erase (a j))) = 3) :
    ∃ A', IsPartner r S A A' ∧ (deg r S A' ≤ 4 ∨
      ∃ a' ∈ A', A'.erase a' ∈ splitVertexSet r S ∧ outDeg r S (A'.erase a') = 1) := by
  let P : Fin 3 → Finset α := fun m ↦ insert (b m) (A.erase (a m))
  have hP : ∀ m : Fin 3, IsPartner r S A (P m) := fun m ↦
    IsPartner.exists_witness_with_pair hA ha_nd hb_nd hin hout hdiag m
      (fun n hnm ↦ hno_cross m n hnm.symm) (fun n hnm ↦ hno_cross n m hnm)
  by_cases hdeg : ∃ m : Fin 3, deg r S (P m) ≤ 4
  · rcases hdeg with ⟨m, hm⟩; exact ⟨P m, hP m, Or.inl hm⟩
  · push Not at hdeg
    have hdeg5 : ∀ m : Fin 3, 5 ≤ deg r S (P m) := fun m ↦ hdeg m
    have hbound : ∀ m : Fin 3, outDeg r S (P m) ≤ 3 ∧ inDeg r S (P m) ≤ 3 := fun m ↦ by
      have hcard := (hP m).card_eq
      exact ⟨outDeg_le_three_of_one_lt_card hr hS (hdiag m) (by omega),
        inDeg_le_three_of_card_lt_sub_one hr hS (hdiag m) (by omega)⟩
    obtain ⟨k, hik, hjk⟩ := fin3_third_of_ne hij
    have houtk2 := outDeg_le_two_of_two_inDeg_three hr hS hA h5 ha_nd hb_nd hin hout hdiag
      hij hik hjk hi3 hj3
    have hk3 : inDeg r S (P k) = 3 := by
      have := hdeg5 k; have := (hbound k).2; rw [deg_def] at *; dsimp only [P] at *; omega
    have houti2 := outDeg_le_two_of_two_inDeg_three hr hS hA h5 ha_nd hb_nd hin hout hdiag
      hjk hij.symm hik.symm hj3 hk3
    have houtj2 := outDeg_le_two_of_two_inDeg_three hr hS hA h5 ha_nd hb_nd hin hout hdiag
      hik hij hjk.symm hi3 hk3
    have h32 : ∀ m : Fin 3, inDeg r S (P m) = 3 ∧ outDeg r S (P m) = 2 := fun m ↦ by
      have hm : m = i ∨ m = j ∨ m = k := (by
        decide : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w = x ∨ w = y ∨ w = z)
        i j k m hij hik hjk
      have hi_eq : inDeg r S (P m) = 3 := by
        rcases hm with rfl | rfl | rfl <;> first | exact hi3 | exact hj3 | exact hk3
      have ho_le : outDeg r S (P m) ≤ 2 := by
        rcases hm with rfl | rfl | rfl <;> first | exact houti2 | exact houtj2 | exact houtk2
      have := hdeg5 m; rw [deg_def] at *; dsimp only [P] at *; exact ⟨hi_eq, by omega⟩
    let R : Fin 3 → Fin 3 → Prop := fun x z ↦ (P x).erase (a z) ∉ splitVertexSet r S
    have hR : ∀ {x y z : Fin 3}, x ≠ y → x ≠ z → y ≠ z → R x z ∨ R y z := by
      intro x y z hxy hxz hyz
      by_contra hboth; dsimp only [R] at hboth; push Not at hboth
      exact l261_not_both_in hr hS hA h5 hb_nd hin hout hdiag hxy hxz hyz hboth.1 hboth.2
    obtain ⟨i₀, i₁, i₂, h01, h02, h12, hR02, hR10⟩ := fin3_cycle_pair
      (hR (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide))
      (hR (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide))
      (hR (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide))
    let a' : Fin 3 → α := ![a i₀, a i₁, a i₂]; let b' : Fin 3 → α := ![b i₀, b i₁, b i₂]
    obtain ⟨a'', ha'', ha''V, ha''1⟩ := exists_partner_good_of_aligned_in hr hS hA
      (perm_nodup_triple ha_nd h01 h02 h12 : [a' 0, a' 1, a' 2].Nodup)
      (perm_nodup_triple hb_nd h01 h02 h12 : [b' 0, b' 1, b' 2].Nodup)
      (hin.trans (perm_triple_finset h01 h02 h12).symm : _ = {a' 0, a' 1, a' 2})
      (hout.trans (perm_triple_finset h01 h02 h12).symm : _ = {b' 0, b' 1, b' 2})
      (fun m ↦ by fin_cases m <;> exact hdiag _)
      (fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> first
          | contradiction | exact hno_cross i₀ i₁ h01 | exact hno_cross i₀ i₂ h02
          | exact hno_cross i₁ i₀ h01.symm | exact hno_cross i₁ i₂ h12
          | exact hno_cross i₂ i₀ h02.symm | exact hno_cross i₂ i₁ h12.symm)
      (h32 i₀).1 (h32 i₀).2 (h32 i₁).1 hR02 hR10
    exact ⟨P i₀, hP i₀, Or.inr ⟨a'', ha'', ha''V, ha''1⟩⟩

end CaseTwoIn

section SecondChargeMain

variable {α : Type*} [DecidableEq α]

private lemma l261_not_both_out {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h5 : #A ≤ #X - 5)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi_out : insert (b k) (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S)
    (hj_out : insert (b k) (insert (b j) (A.erase (a j))) ∈ splitVertexSet r S) : False := by
  have hAX := subset_of_mem_splitVertexSet hr hA
  have hai := inj_of_nodup_triple ha_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  have hle : ∀ (s : Finset α) (x : α), #s - 1 ≤ #(s.erase x) := fun s x ↦ by
    by_cases hx : x ∈ s
    · rw [card_erase_of_mem hx]
    · rw [erase_eq_of_notMem hx]; omega
  have hApos : 0 < #A := card_pos.mpr ⟨a 0, ha 0⟩
  have h2 : 2 ≤ #((((X \ A).erase (b 0)).erase (b 1)).erase (b 2)) := by
    have := hle (X \ A) (b 0); have := hle ((X \ A).erase (b 0)) (b 1)
    have := hle (((X \ A).erase (b 0)).erase (b 1)) (b 2); have := card_sdiff_of_subset hAX; omega
  obtain ⟨x₁, x₂, hx₁, hx₂, hx12⟩ := exists_two_of_two_le_card h2
  have hx_prop : ∀ x ∈ (((X \ A).erase (b 0)).erase (b 1)).erase (b 2),
      x ∈ X ∧ x ∉ A ∧ ∀ m : Fin 3, x ≠ b m := fun x hx ↦ by
    rcases mem_erase.mp hx with ⟨_, hx'⟩; rcases mem_erase.mp hx' with ⟨_, hx''⟩
    rcases mem_erase.mp hx'' with ⟨_, hxXA⟩; rcases mem_sdiff.mp hxXA with ⟨hxX, hxA⟩
    exact ⟨hxX, hxA, fun m ↦ by fin_cases m <;> assumption⟩
  obtain ⟨hx1X, hx1A, hx1b⟩ := hx_prop x₁ hx₁; obtain ⟨hx2X, hx2A, hx2b⟩ := hx_prop x₂ hx₂
  have hp : ([a k, a j, a i] ++ [x₁, x₂, b k]).Perm [x₁, x₂, b k, a k, a j, a i] := by
    simpa using (by decide : ([3, 4, 5, 0, 1, 2] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
      ![x₁, x₂, b k, a k, a j, a i]
  have hnd := nodup_3_3 A hp (perm_nodup_triple ha_nd hjk.symm hik.symm hij.symm)
    (nodup_triple_iff.mpr ⟨⟨hx12, hx1b k⟩, hx2b k⟩) (ha k) (ha j) (ha i) hx1A hx2A (hbA k)
  refine refute_neg4 hr hS hA (hdiag k) hj_out hi_out hx1X hx2X hnd
    ⟨hx1A, hx2A, hbA k, ha k, ha j, ha i⟩
    ⟨nie (hx1b k) hx1A, nie (hx2b k) hx2A, mem_insert_self _ _,
      zie (hab k k), mie (hai.ne hjk) (ha j), mie (hai.ne hik) (ha i)⟩
    ⟨niie (hx1b k) (hx1b j) hx1A, niie (hx2b k) (hx2b j) hx2A, mem_insert_self _ _,
      miie (hai.ne hjk.symm) (ha k), ziie (hab j k) (hab j j), miie (hai.ne hij) (ha i)⟩
    ⟨niie (hx1b k) (hx1b i) hx1A, niie (hx2b k) (hx2b i) hx2A, mem_insert_self _ _,
      miie (hai.ne hik.symm) (ha k), miie (hai.ne hij.symm) (ha j), ziie (hab i k) (hab i i)⟩

private lemma inDeg_le_two_of_two_outDeg_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h5 : 5 ≤ #A) (hup : #A ≤ #X - 5)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi3 : outDeg r S (insert (b i) (A.erase (a i))) = 3)
    (hj3 : outDeg r S (insert (b j) (A.erase (a j))) = 3) :
    inDeg r S (insert (b k) (A.erase (a k))) ≤ 2 := by
  by_contra hgt
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  obtain ⟨d₁, d₂, hd12, hd₁e, hd₂e, hd₁V, hd₂V⟩ :=
    exists_two_in_of_three_le_inDeg (a_mem_of_w hin k).2 (hbA k) (by omega)
  rcases mem_erase.mp hd₁e with ⟨hd1ak, hd₁A⟩; rcases mem_erase.mp hd₂e with ⟨hd2ak, hd₂A⟩
  have hnot_both : insert (b k) (insert (b i) (A.erase (a i))) ∉ splitVertexSet r S ∨
      insert (b k) (insert (b j) (A.erase (a j))) ∉ splitVertexSet r S := by
    by_contra hboth; push Not at hboth
    exact l261_not_both_out hr hS hA hup ha_nd hin hout hdiag hij hik hjk hboth.1 hboth.2
  suffices hstep : ∀ {p q : Fin 3}, p ≠ q → p ≠ k → q ≠ k →
      outDeg r S (insert (b p) (A.erase (a p))) = 3 →
      insert (b k) (insert (b p) (A.erase (a p))) ∉ splitVertexSet r S → False by
    rcases hnot_both with hni | hnj
    · exact hstep hij hik hjk hi3 hni
    · exact hstep hij.symm hjk hik hj3 hnj
  intro p q hpq hpk hqk hp3 hnpk
  obtain ⟨c₁, c₂, hc12, hc₁s, hc₂s, hc1bp, hc2bp, hc₁V, hc₂V⟩ :=
    exists_two_out_of_three_le_outDeg hr hA hin hout p (by omega)
  rcases mem_sdiff.mp hc₁s with ⟨_, hc1A⟩; rcases mem_sdiff.mp hc₂s with ⟨_, hc2A⟩
  have hc1bk : c₁ ≠ b k := fun h ↦ hnpk (h ▸ hc₁V)
  have hc2bk : c₂ ≠ b k := fun h ↦ hnpk (h ▸ hc₂V)
  have her_not : (insert (b k) (A.erase (a k))).erase (a p) ∉ splitVertexSet r S := by
    intro her
    obtain ⟨a₃, _, ha₃A, _, _, ha3q, ha3p, ha3k, _⟩ :=
      exists_two_fifth_mem h5 (a q) (a p) (a k)
    have hnd := nodup_3_3 A (List.Perm.refl _)
      (nodup_triple_iff.mpr ⟨⟨ha3q.symm, hai.ne hpq.symm⟩, ha3p⟩)
      (nodup_triple_iff.mpr ⟨⟨hc12, hc1bk⟩, hc2bk⟩) (ha q) ha₃A (ha p) hc1A hc2A (hbA k)
    refine refute_pos4 hr hS hA hc₁V hc₂V her hnd
      ⟨ha q, ha₃A, ha p, hc1A, hc2A, hbA k⟩
      ⟨miie (hai.ne hpq.symm) (ha q), miie ha3p ha₃A, ziie (a_ne_notMem (ha p) hc1A) (hab p p),
        mem_insert_self _ _, niie hc12.symm hc2bp hc2A, niie hc1bk.symm (hbi.ne hpk.symm) (hbA k)⟩
      ⟨miie (hai.ne hpq.symm) (ha q), miie ha3p ha₃A, ziie (a_ne_notMem (ha p) hc2A) (hab p p),
        niie hc12 hc1bp hc1A, mem_insert_self _ _, niie hc2bk.symm (hbi.ne hpk.symm) (hbA k)⟩
      ⟨meie (hai.ne hpq.symm) (hai.ne hqk) (ha q), meie ha3p ha3k ha₃A, notMem_erase _ _,
        neie hc1bk hc1A, neie hc2bk hc2A, me_y (hab p k).symm⟩
  have hd1ap : d₁ ≠ a p := fun h ↦ her_not (h ▸ hd₁V)
  have hd2ap : d₂ ≠ a p := fun h ↦ her_not (h ▸ hd₂V)
  exact refute_in2_out2 hr hS hd₁V hd₂V hc₁V hc₂V
    (nodup_triple_iff.mpr ⟨⟨hd2ap.symm, hd1ap.symm⟩, hd12.symm⟩)
    (nodup_triple_iff.mpr ⟨⟨hc2bk.symm, hc1bk.symm⟩, hc12.symm⟩)
    (ha p) hd₂A hd₁A (hbA k) hc2A hc1A
    ⟨mie (hai.ne hpk) (ha p), mem_insert_self _ _, mie hd2ak hd₂A, nie hc2bk hc2A, nie hc1bk hc1A⟩
    ⟨mie (hai.ne hpk) (ha p), mem_insert_self _ _, mie hd1ak hd₁A, nie hc2bk hc2A, nie hc1bk hc1A⟩
    ⟨ziie (a_ne_notMem (ha p) hc1A) (hab p p), niie hc1bk.symm (hbi.ne hpk.symm) (hbA k),
      miie hd2ap hd₂A, miie hd1ap hd₁A, niie hc12.symm hc2bp hc2A, mem_insert_self _ _⟩
    ⟨ziie (a_ne_notMem (ha p) hc2A) (hab p p), niie hc2bk.symm (hbi.ne hpk.symm) (hbA k),
      miie hd2ap hd₂A, miie hd1ap hd₁A, mem_insert_self _ _, niie hc12 hc1bp hc1A⟩

private lemma partner_eq_diag_of_no_cross {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible) {A A' : Finset α}
    {a b : Fin 3 → α}
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hno_cross : ∀ i j : Fin 3, i ≠ j → insert (b j) (A.erase (a i)) ∉ splitVertexSet r S)
    (hp : IsPartner r S A A') :
    ∃ m : Fin 3, A' = insert (b m) (A.erase (a m)) := by
  obtain ⟨a', ha', b', hb', hA', ha'V, hb'V, _⟩ := hp.exists_pair_deg_eq_two hr hS
  have ha'_mem : a' ∈ ({a 0, a 1, a 2} : Finset α) := hin ▸ mem_filter.mpr ⟨ha', ha'V⟩
  have hb'_mem : b' ∈ ({b 0, b 1, b 2} : Finset α) := hout ▸ mem_filter.mpr ⟨hb', hb'V⟩
  have ⟨i, hi⟩ : ∃ i : Fin 3, a' = a i := by
    simp only [mem_insert, mem_singleton] at ha'_mem
    rcases ha'_mem with rfl | rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  have ⟨j, hj⟩ : ∃ j : Fin 3, b' = b j := by
    simp only [mem_insert, mem_singleton] at hb'_mem
    rcases hb'_mem with rfl | rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  by_cases hij : i = j
  · exact ⟨i, by rw [hA', hi, hj, hij]⟩
  · exact absurd (by rw [← hi, ← hj, ← hA']; exact hp.mem_splitVertexSet) (hno_cross i j hij)

private lemma one_le_charge₁_of_partner_deg_eq_five {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A' : Finset α} (hp : IsPartner r S A A') (h5 : 5 ≤ #A) (hup : #A ≤ #X - 5)
    (hdeg : deg r S A' = 5) (hrecv : 1 ≤ ∑ B ∈ splitVertexSet r S, step1Flow r S B A') :
    1 ≤ charge₁ r S A' := by
  have hcard := hp.card_eq
  have hout3 := outDeg_le_three_of_one_lt_card hr hS hp.mem_splitVertexSet (by omega)
  have hin3 := inDeg_le_three_of_card_lt_sub_one hr hS hp.mem_splitVertexSet (by omega)
  have hsent : ∑ B ∈ splitVertexSet r S, step1Flow r S A' B = 0 :=
    sent₁_eq_zero_of_ne_one (by rw [deg_def] at hdeg; omega) (by rw [deg_def] at hdeg; omega)
  rw [charge₁_def, charge₀_def, hdeg, hsent]
  omega

/-- Every hard 6-vertex `A` with `5 ≤ #A ≤ #X - 5` has a partner `A'` satisfying
`1 ≤ charge₁ r S A'`. -/
theorem exists_partner_one_le_charge₁_of_isHardSixVertex {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hHard : IsHardSixVertex r S A) (h5 : 5 ≤ #A) (hup : #A ≤ #X - 5) :
    ∃ A', IsPartner r S A A' ∧ 1 ≤ charge₁ r S A' := by
  have hAmem := hHard.mem_splitVertexSet
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, ha_nd, hb_nd, hin, hout, h0, h1, h2⟩ := hHard.exists_witness
  let a : Fin 3 → α := ![a₀, a₁, a₂]; let b : Fin 3 → α := ![b₀, b₁, b₂]
  have ha_nd' : [a 0, a 1, a 2].Nodup := ha_nd
  have hb_nd' : [b 0, b 1, b 2].Nodup := hb_nd
  have hin' : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2} := hin
  have hout' : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2} :=
    hout
  have hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S := fun j ↦ by
    fin_cases j <;> assumption
  by_cases hcross : ∃ i j : Fin 3, i ≠ j ∧ insert (b j) (A.erase (a i)) ∈ splitVertexSet r S
  · obtain ⟨A', hp, hdeg4⟩ := exists_partner_deg_le_four_of_not_all_partners hr hS hAmem
      (by omega : 4 ≤ #A) ha_nd' hb_nd' hin' hout' hdiag hcross
    have hle := charge₀_le_charge₁_of_isPartner hr hS hp
    rw [charge₀_def] at hle
    exact ⟨A', hp, by omega⟩
  · push Not at hcross
    let P : Fin 3 → Finset α := fun m ↦ insert (b m) (A.erase (a m))
    have hP : ∀ m : Fin 3, IsPartner r S A (P m) := fun m ↦
      IsPartner.exists_witness_with_pair hAmem ha_nd' hb_nd' hin' hout' hdiag m
        (fun n hnm ↦ hcross m n hnm.symm) (fun n hnm ↦ hcross n m hnm)
    by_cases hdeg4 : ∃ m : Fin 3, deg r S (P m) ≤ 4
    · rcases hdeg4 with ⟨m, hm⟩
      have hle := charge₀_le_charge₁_of_isPartner hr hS (hP m)
      rw [charge₀_def] at hle
      exact ⟨P m, hP m, by omega⟩
    · push Not at hdeg4
      have hbound : ∀ m : Fin 3, outDeg r S (P m) ≤ 3 ∧ inDeg r S (P m) ≤ 3 := fun m ↦ by
        have hcard := (hP m).card_eq
        exact ⟨outDeg_le_three_of_one_lt_card hr hS (hdiag m) (by omega),
          inDeg_le_three_of_card_lt_sub_one hr hS (hdiag m) (by omega)⟩
      have hdisj : ∀ m : Fin 3, outDeg r S (P m) = 3 ∨ inDeg r S (P m) = 3 := fun m ↦ by
        have := hdeg4 m; have := (hbound m).1; have := (hbound m).2; rw [deg_def] at *; omega
      have hpig : (∃ i j : Fin 3, i ≠ j ∧ outDeg r S (P i) = 3 ∧ outDeg r S (P j) = 3) ∨
          (∃ i j : Fin 3, i ≠ j ∧ inDeg r S (P i) = 3 ∧ inDeg r S (P j) = 3) := by
        rcases hdisj 0 with h0' | h0' <;> rcases hdisj 1 with h1' | h1' <;>
          rcases hdisj 2 with h2' | h2'
        · exact Or.inl ⟨0, 1, by decide, h0', h1'⟩
        · exact Or.inl ⟨0, 1, by decide, h0', h1'⟩
        · exact Or.inl ⟨0, 2, by decide, h0', h2'⟩
        · exact Or.inr ⟨1, 2, by decide, h1', h2'⟩
        · exact Or.inl ⟨1, 2, by decide, h1', h2'⟩
        · exact Or.inr ⟨0, 2, by decide, h0', h2'⟩
        · exact Or.inr ⟨0, 1, by decide, h0', h1'⟩
        · exact Or.inr ⟨0, 1, by decide, h0', h1'⟩
      rcases hpig with ⟨i, j, hij, hi3, hj3⟩ | ⟨i, j, hij, hi3, hj3⟩
      · obtain ⟨k, hik, hjk⟩ := fin3_third_of_ne hij
        have hink2 := inDeg_le_two_of_two_outDeg_three hr hS hAmem h5 hup ha_nd' hb_nd' hin' hout'
          hdiag hij hik hjk hi3 hj3
        have hk3 : outDeg r S (P k) = 3 := by
          have := hdeg4 k; have := (hbound k).1; rw [deg_def] at *; dsimp only [P] at *; omega
        have hini2 := inDeg_le_two_of_two_outDeg_three hr hS hAmem h5 hup ha_nd' hb_nd' hin' hout'
          hdiag hjk hij.symm hik.symm hj3 hk3
        have hinj2 := inDeg_le_two_of_two_outDeg_three hr hS hAmem h5 hup ha_nd' hb_nd' hin' hout'
          hdiag hik hij hjk.symm hi3 hk3
        have hdeg5 : ∀ m : Fin 3, deg r S (P m) = 5 := fun m ↦ by
          have hm : m = i ∨ m = j ∨ m = k := (by
            decide : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w = x ∨ w = y ∨ w = z)
            i j k m hij hik hjk
          have ho : outDeg r S (P m) = 3 := by
            rcases hm with rfl | rfl | rfl <;> first | exact hi3 | exact hj3 | exact hk3
          have hi_le : inDeg r S (P m) ≤ 2 := by
            rcases hm with rfl | rfl | rfl <;> first | exact hini2 | exact hinj2 | exact hink2
          have := hdeg4 m; rw [deg_def] at *; omega
        obtain ⟨A', hp, hgood⟩ := exists_partner_good_of_two_outDeg_three hr hS hAmem (by omega) hup
          ha_nd' hb_nd' hin' hout' hdiag hcross hij hi3 hj3
        rcases hgood with hle4 | ⟨c, hc_mem, hcV, hc1⟩
        · have hle := charge₀_le_charge₁_of_isPartner hr hS hp
          rw [charge₀_def] at hle
          exact ⟨A', hp, by omega⟩
        · obtain ⟨m, rfl⟩ := partner_eq_diag_of_no_cross hr hS hin' hout' hcross hp
          have hrecv := recv₁_pos_of_insert_inDeg_eq_one
            ((isSixOrPartner_iff r S _).mpr (Or.inr ⟨A, hp⟩)) hc_mem hcV hc1
          exact ⟨P m, hp, one_le_charge₁_of_partner_deg_eq_five hr hS hp h5 hup (hdeg5 m) hrecv⟩
      · obtain ⟨k, hik, hjk⟩ := fin3_third_of_ne hij
        have houtk2 := outDeg_le_two_of_two_inDeg_three hr hS hAmem h5 ha_nd' hb_nd' hin' hout'
          hdiag hij hik hjk hi3 hj3
        have hk3 : inDeg r S (P k) = 3 := by
          have := hdeg4 k; have := (hbound k).2; rw [deg_def] at *; dsimp only [P] at *; omega
        have houti2 := outDeg_le_two_of_two_inDeg_three hr hS hAmem h5 ha_nd' hb_nd' hin' hout'
          hdiag hjk hij.symm hik.symm hj3 hk3
        have houtj2 := outDeg_le_two_of_two_inDeg_three hr hS hAmem h5 ha_nd' hb_nd' hin' hout'
          hdiag hik hij hjk.symm hi3 hk3
        have hdeg5 : ∀ m : Fin 3, deg r S (P m) = 5 := fun m ↦ by
          have hm : m = i ∨ m = j ∨ m = k := (by
            decide : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w = x ∨ w = y ∨ w = z)
            i j k m hij hik hjk
          have hi_eq : inDeg r S (P m) = 3 := by
            rcases hm with rfl | rfl | rfl <;> first | exact hi3 | exact hj3 | exact hk3
          have ho_le : outDeg r S (P m) ≤ 2 := by
            rcases hm with rfl | rfl | rfl <;> first | exact houti2 | exact houtj2 | exact houtk2
          have := hdeg4 m; rw [deg_def] at *; omega
        obtain ⟨A', hp, hgood⟩ := exists_partner_good_of_two_inDeg_three hr hS hAmem h5 (by omega)
          ha_nd' hb_nd' hin' hout' hdiag hcross hij hi3 hj3
        rcases hgood with hle4 | ⟨a', ha', ha'V, ha'1⟩
        · have hle := charge₀_le_charge₁_of_isPartner hr hS hp
          rw [charge₀_def] at hle
          exact ⟨A', hp, by omega⟩
        · obtain ⟨m, rfl⟩ := partner_eq_diag_of_no_cross hr hS hin' hout' hcross hp
          have hrecv := recv₁_pos_of_erase_outDeg_eq_one
            ((isSixOrPartner_iff r S _).mpr (Or.inr ⟨A, hp⟩)) ha' ha'V ha'1
          exact ⟨P m, hp, one_le_charge₁_of_partner_deg_eq_five hr hS hp h5 hup (hdeg5 m) hrecv⟩

/-- **Lemma 4**: every vertex `A ∈ splitVertexSet r S` with
`5 ≤ #A ≤ #X - 5` has nonnegative charge `0 ≤ charge₂ r S A`. -/
theorem nonneg_charge₂_of_five_le_card {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h5 : 5 ≤ #A) (hup : #A ≤ #X - 5) :
    0 ≤ charge₂ r S A := by
  have hin_nn : 0 ≤ ∑ B ∈ splitVertexSet r S, step2Flow r S B A :=
    sum_nonneg fun B _ ↦ step2Flow_nonneg r S B A
  by_cases hneg : charge₁ r S A < 0
  · have hHard := isHardSixVertex_of_charge₁_neg hr hS hA (by omega) (by omega) hneg
    have hmin5 := min_five_sub_deg_le_charge₁ hr hS hA (by omega) (by omega)
    rw [hHard.isSixVertex.deg_eq] at hmin5
    have hout0 := outFlow₂_eq_zero_of_charge₁_lt_one r S (A := A) (by omega)
    obtain ⟨A', hp, hc1'⟩ := exists_partner_one_le_charge₁_of_isHardSixVertex hr hS hHard h5 hup
    have hflow : 1 ≤ step2Flow r S A' A := by
      classical
      rw [step2Flow_def]
      split_ifs with hs
      · omega
      · exact absurd ((sendsCharge₂_iff r S A' A).mpr ⟨hp, hc1'⟩) hs
    have hin1 : 1 ≤ ∑ B ∈ splitVertexSet r S, step2Flow r S B A :=
      hflow.trans (single_le_sum (fun B _ ↦ step2Flow_nonneg r S B A) hp.mem_splitVertexSet)
    rw [charge₂_def, hout0]
    omega
  · by_cases hlt1 : charge₁ r S A < 1
    · have hout0 := outFlow₂_eq_zero_of_charge₁_lt_one r S hlt1
      rw [charge₂_def, hout0]
      omega
    · have hout1 := outFlow₂_le_one_of_four_le_card hr hS (by omega : 4 ≤ #A)
      rw [charge₂_def]
      omega

end SecondChargeMain

end

end Papers.arxiv_2608_23275
