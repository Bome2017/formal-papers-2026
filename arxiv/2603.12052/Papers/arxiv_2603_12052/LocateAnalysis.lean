module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.LocateVeryGood
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (Part 3): Expected Running Time (`lem:time-atom-finding`) and Theorem 3

This file proves the expected running time bound of Algorithm 4 (`alg:atom-finding`) and
assembles **Theorem 3 (`thm:locating-good-clusters`)** (`locating_good_clusters`) from
Lolck, Thorup, and Yan (`arXiv:2603.12052`).
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

private theorem pmf_sum_toReal_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum := p.tsum_coe
  rw [tsum_fintype] at htsum
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), htsum, ENNReal.toReal_one]

private theorem pmf_bool_sum_one (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  have h := pmf_sum_toReal_one p
  rwa [Fintype.sum_bool] at h

private theorem isGoodVertexOn_of_deg_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {v : V} (hv : v ∈ S)
    (hd : closedDegreeOn G S v = 1) :
    IsGoodVertexOn G S α β v := by
  rw [isGoodVertexOn_iff, cleanOn_nonempty_iff]
  refine ⟨{v}, Finset.singleton_subset_iff.mpr (mem_closedNeighborOn_self hv),
    Finset.singleton_nonempty v, fun u hu ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp hu, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
    simp only [Nat.cast_zero]; exact mul_nonneg hα (Nat.cast_nonneg _)
  · have hcard : #(closedNeighborOn G S v) = 1 := by rw [← closedDegreeOn_eq_card]; exact hd
    rw [hcard, Finset.card_singleton]; simp only [Nat.cast_one, mul_one]; linarith

section RunningTimeProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def checkCap (α β γ : ℝ) (d : ℕ) : ℝ :=
  if d ≤ 1 then 1
  else ((16 / (β * γ ^ 2)) * Real.log (d : ℝ) + 1) * (checkInnerIters α β γ : ℝ) + 2

private theorem checkCap_ge_one {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (d : ℕ) :
    1 ≤ checkCap α β γ d := by
  unfold checkCap
  split_ifs with h
  · exact le_rfl
  · have hlog : 0 ≤ Real.log (d : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
    have hnn : 0 ≤ ((16 / (β * γ ^ 2)) * Real.log (d : ℝ) + 1) * (checkInnerIters α β γ : ℝ) := by
      positivity
    linarith

private theorem checkCap_mono {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : checkCap α β γ d₁ ≤ checkCap α β γ d₂ := by
  unfold checkCap
  by_cases h1 : d₁ ≤ 1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : d₂ ≤ 1
    · simp only [h2, ↓reduceIte, le_refl]
    · simp only [h2, ↓reduceIte]
      have hlog : 0 ≤ Real.log (d₂ : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ d₂ by omega))
      have hnn : 0 ≤ ((16 / (β * γ ^ 2)) * Real.log (d₂ : ℝ) + 1) *
          (checkInnerIters α β γ : ℝ) := by positivity
      linarith
  · have h2 : ¬ d₂ ≤ 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hd1 : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log (d₁ : ℝ) ≤ Real.log (d₂ : ℝ) :=
      Real.log_le_log hd1 (Nat.cast_le.mpr h)
    have hmul : (16 / (β * γ ^ 2)) * Real.log (d₁ : ℝ) ≤
        (16 / (β * γ ^ 2)) * Real.log (d₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right (add_le_add_right hmul 1)
      (Nat.cast_nonneg (checkInnerIters α β γ))
    linarith

private theorem clean_work_le_sum_deg (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β : ℝ} (hα : α < 1) (hβ : β < 1) {v : V}
    (hKne : (cleanOn G S α β (closedNeighborOn G S v)).Nonempty)
    {C : Finset V} (hKC : cleanOn G S α β (closedNeighborOn G S v) ⊆ C) :
    (closedDegreeOn G S v : ℝ) ^ 2 ≤
      (1 / ((1 - α) * (1 - β))) * ∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ) := by
  set K := cleanOn G S α β (closedNeighborOn G S v)
  obtain ⟨inst, hK_eq, hK_card⟩ := cleanOn_eq_filter_of_nonempty hKne
  have h1mα : 0 < 1 - α := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  have hdv : (#(closedNeighborOn G S v) : ℝ) = (closedDegreeOn G S v : ℝ) := by
    rw [closedDegreeOn_eq_card]
  rw [hdv] at hK_card
  have hdeg_lb : ∀ u ∈ K, (1 - α) * (closedDegreeOn G S v : ℝ) ≤
      (closedDegreeOn G Finset.univ u : ℝ) := by
    intro u hu
    have hu' : u ∈ @Finset.filter V _ inst (closedNeighborOn G S v) := hK_eq ▸ hu
    have hsym : (#(closedNeighborOn G S u ∆ closedNeighborOn G S v) : ℝ) ≤
        α * (closedDegreeOn G S v : ℝ) := by
      rw [← hdv]; exact (@Finset.mem_filter V _ inst _ u).mp hu' |>.2
    have hcard_le : #(closedNeighborOn G S v) ≤
        #(closedNeighborOn G S u) + #(closedNeighborOn G S u ∆ closedNeighborOn G S v) := by
      refine (Finset.card_le_card fun x hx ↦ ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_symmDiff]
      by_cases hxu : x ∈ closedNeighborOn G S u <;> tauto
    have hcard_leR : (closedDegreeOn G S v : ℝ) ≤ (closedDegreeOn G S u : ℝ) +
        (#(closedNeighborOn G S u ∆ closedNeighborOn G S v) : ℝ) := by
      rw [closedDegreeOn_eq_card, closedDegreeOn_eq_card]
      exact_mod_cast hcard_le
    have hmono : (closedDegreeOn G S u : ℝ) ≤ (closedDegreeOn G Finset.univ u : ℝ) :=
      Nat.cast_le.mpr (closedDegreeOn_mono (Finset.subset_univ S))
    linarith
  have hsum : (1 - α) * (1 - β) * (closedDegreeOn G S v : ℝ) ^ 2 ≤
      ∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ) := by
    calc
      (1 - α) * (1 - β) * (closedDegreeOn G S v : ℝ) ^ 2
          = ((1 - β) * (closedDegreeOn G S v : ℝ)) * ((1 - α) * (closedDegreeOn G S v : ℝ)) := by
            ring
      _ ≤ (#K : ℝ) * ((1 - α) * (closedDegreeOn G S v : ℝ)) :=
            mul_le_mul_of_nonneg_right hK_card (by positivity)
      _ = ∑ _u ∈ K, (1 - α) * (closedDegreeOn G S v : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ K, (closedDegreeOn G Finset.univ u : ℝ) := Finset.sum_le_sum hdeg_lb
      _ ≤ ∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hKC fun _ _ _ ↦ Nat.cast_nonneg _
  rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos h1mα h1mβ)]
  linarith

private noncomputable def workPotential (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε δ γ c_step : ℝ) (S : Finset V) (Q : Multiset V) : ℝ :=
  let α := atomAlpha ε δ γ
  let β := atomBeta ε δ γ
  let n := Fintype.card V
  (∑ v : V, (Multiset.count v Q : ℝ) *
      if v ∈ S then checkCap α β γ (closedDegreeOn G S v) else 1) +
  (∑ v ∈ S, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G S v),
      (delQueueCopies n δ i : ℝ) * checkCap α β γ i) +
  (1 / ((1 - α) * (1 - β)) + c_step) * (∑ v ∈ S, (closedDegreeOn G Finset.univ v : ℝ)) +
  (#S : ℝ)

private theorem workPotential_erase_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε δ γ c_step : ℝ) (S : Finset V) {Q : Multiset V} {v : V} (hvQ : v ∈ Q) :
    workPotential G ε δ γ c_step S (Q.erase v) +
      (if v ∈ S then checkCap (atomAlpha ε δ γ) (atomBeta ε δ γ) γ (closedDegreeOn G S v)
        else 1) =
    workPotential G ε δ γ c_step S Q := by
  unfold workPotential
  set w : V → ℝ := fun u ↦
    if u ∈ S then checkCap (atomAlpha ε δ γ) (atomBeta ε δ γ) γ (closedDegreeOn G S u) else 1
  have hsum : (∑ u : V, (Multiset.count u (Q.erase v) : ℝ) * w u) + w v =
      ∑ u : V, (Multiset.count u Q : ℝ) * w u := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase Finset.univ (fun u ↦ (Multiset.count u Q : ℝ) * w u)
        (Finset.mem_univ v)]
    have hrest : ∑ u ∈ Finset.univ.erase v, (Multiset.count u (Q.erase v) : ℝ) * w u =
        ∑ u ∈ Finset.univ.erase v, (Multiset.count u Q : ℝ) * w u :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [Multiset.count_erase_of_ne (Finset.mem_erase.mp hu).1]
    have hpos : 1 ≤ Multiset.count v Q := Multiset.count_pos.mpr hvQ
    rw [hrest, Multiset.count_erase_self, Nat.cast_sub hpos, Nat.cast_one]
    ring
  linarith

private theorem workPotential_remove_cluster (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε δ γ c_step : ℝ} (hβ_pos : 0 < atomBeta ε δ γ) (hγ0 : 0 < γ)
    (S : Finset V) (Q : Multiset V) {C : Finset V} (hCS : C ⊆ S) :
    workPotential G ε δ γ c_step (S \ C)
        (Q + deleteClusterPush G (Fintype.card V) δ S C) +
      (1 / ((1 - atomAlpha ε δ γ) * (1 - atomBeta ε δ γ)) + c_step) *
        (∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ)) + (#C : ℝ) ≤
    workPotential G ε δ γ c_step S Q := by
  unfold workPotential
  set α := atomAlpha ε δ γ
  set β := atomBeta ε δ γ
  set n := Fintype.card V
  -- Terms 3 and 4 split cleanly across `S = (S \ C) ∪ C`.
  have h3 : ∑ u ∈ S, (closedDegreeOn G Finset.univ u : ℝ) =
      (∑ u ∈ S \ C, (closedDegreeOn G Finset.univ u : ℝ)) +
        ∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ) :=
    (Finset.sum_sdiff hCS).symm
  have h4 : (#S : ℝ) = (#(S \ C) : ℝ) + (#C : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hCS
    exact_mod_cast this.symm
  -- Terms 1 and 2 combined decrease on every vertex `v`.
  have h12 :
      (∑ v : V, (Multiset.count v (Q + deleteClusterPush G n δ S C) : ℝ) *
        if v ∈ S \ C then checkCap α β γ (closedDegreeOn G (S \ C) v) else 1) +
      (∑ v ∈ S \ C, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G (S \ C) v),
        (delQueueCopies n δ i : ℝ) * checkCap α β γ i) ≤
      (∑ v : V, (Multiset.count v Q : ℝ) *
        if v ∈ S then checkCap α β γ (closedDegreeOn G S v) else 1) +
      (∑ v ∈ S, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G S v),
        (delQueueCopies n δ i : ℝ) * checkCap α β γ i) := by
    have hsplit_Q :
        (∑ v : V, (Multiset.count v (Q + deleteClusterPush G n δ S C) : ℝ) *
          if v ∈ S \ C then checkCap α β γ (closedDegreeOn G (S \ C) v) else 1) =
        (∑ v : V, (Multiset.count v Q : ℝ) *
          if v ∈ S \ C then checkCap α β γ (closedDegreeOn G (S \ C) v) else 1) +
        (∑ v ∈ S \ C,
          (∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
            (delQueueCopies n δ i : ℝ)) * checkCap α β γ (closedDegreeOn G (S \ C) v)) := by
      have hadd : ∀ v : V,
          (Multiset.count v (Q + deleteClusterPush G n δ S C) : ℝ) *
            (if v ∈ S \ C then checkCap α β γ (closedDegreeOn G (S \ C) v) else 1) =
          (Multiset.count v Q : ℝ) *
            (if v ∈ S \ C then checkCap α β γ (closedDegreeOn G (S \ C) v) else 1) +
          (Multiset.count v (deleteClusterPush G n δ S C) : ℝ) *
            (if v ∈ S \ C then checkCap α β γ (closedDegreeOn G (S \ C) v) else 1) := by
        intro v; rw [Multiset.count_add, Nat.cast_add, add_mul]
      simp_rw [hadd, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ (S \ C)) fun v _ hv ↦ by
        rw [deleteClusterPush_count]; simp [hv]]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [deleteClusterPush_count]
      simp only [hv, ↓reduceIte, Nat.cast_sum]
    have hQ_le :
        (∑ v : V, (Multiset.count v Q : ℝ) *
          if v ∈ S \ C then checkCap α β γ (closedDegreeOn G (S \ C) v) else 1) ≤
        (∑ v : V, (Multiset.count v Q : ℝ) *
          if v ∈ S then checkCap α β γ (closedDegreeOn G S v) else 1) := by
      refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hv : v ∈ S \ C
      · have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
        simp only [hv, hvS, ↓reduceIte]
        exact checkCap_mono hβ_pos hγ0 (closedDegreeOn_mono sdiff_subset)
      · simp only [hv, ↓reduceIte]
        split_ifs
        · exact checkCap_ge_one hβ_pos hγ0 _
        · exact le_rfl
    have hfut_le :
        (∑ v ∈ S \ C,
          (∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
            (delQueueCopies n δ i : ℝ)) * checkCap α β γ (closedDegreeOn G (S \ C) v)) +
        (∑ v ∈ S \ C, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G (S \ C) v),
          (delQueueCopies n δ i : ℝ) * checkCap α β γ i) ≤
        ∑ v ∈ S, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G S v),
          (delQueueCopies n δ i : ℝ) * checkCap α β γ i := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ v ∈ S \ C,
            ((∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
                (delQueueCopies n δ i : ℝ)) * checkCap α β γ (closedDegreeOn G (S \ C) v) +
              ∑ i ∈ Finset.Ico 1 (closedDegreeOn G (S \ C) v),
                (delQueueCopies n δ i : ℝ) * checkCap α β γ i)
            ≤ ∑ v ∈ S \ C, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G S v),
                (delQueueCopies n δ i : ℝ) * checkCap α β γ i := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have h1d : 1 ≤ closedDegreeOn G (S \ C) v := closedDegreeOn_pos hv
              have hdd : closedDegreeOn G (S \ C) v ≤ closedDegreeOn G S v :=
                closedDegreeOn_mono sdiff_subset
              rw [← Finset.sum_Ico_consecutive _ h1d hdd, add_comm]
              refine add_le_add_right ?_ _
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun i hi ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (checkCap_mono hβ_pos hγ0 (Finset.mem_Ico.mp hi).1) (Nat.cast_nonneg _)
        _ ≤ ∑ v ∈ S, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G S v),
              (delQueueCopies n δ i : ℝ) * checkCap α β γ i :=
            Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦
              Finset.sum_nonneg fun i _ ↦
                mul_nonneg (Nat.cast_nonneg _)
                  (show 0 ≤ checkCap α β γ i by linarith [checkCap_ge_one (α := α) hβ_pos hγ0 i])
    linarith
  rw [h3, h4]; linarith

/-- Explicit graph-independent constant in the `O(m log n + n)` expected work bound of
Algorithm 4 (`alg:atom-finding`) and Algorithm 1 (`alg:atom-pivot`). -/
noncomputable def locateWorkConst (ε δ γ c_step : ℝ) : ℝ :=
  let α := atomAlpha ε δ γ
  let β := atomBeta ε δ γ
  let A := (16 / (β * γ ^ 2)) * (checkInnerIters α β γ : ℝ)
  let B := (checkInnerIters α β γ : ℝ) + 2
  2 * (6 * (1 + δ) * A + 8 * (1 + δ) * B + A) +
  4 * ((6 * (1 + δ) / δ) * A + (8 * (1 + δ) / δ) * B + A) +
  6 * B + 2 + 2 * (1 / ((1 - α) * (1 - β)) + c_step) + 2

/-- Nonnegativity of the work constant `locateWorkConst ε δ γ c_step` in the valid parameter
regime. -/
theorem locateWorkConst_nonneg {ε δ γ c_step : ℝ}
    (hδ0 : 0 < δ) (hγ0 : 0 < γ) (hβ0 : 0 < atomBeta ε δ γ)
    (hα1 : atomAlpha ε δ γ < 1) (hβ1 : atomBeta ε δ γ < 1) (hc_nn : 0 ≤ c_step) :
    0 ≤ locateWorkConst ε δ γ c_step := by
  have h1mα : 0 < 1 - atomAlpha ε δ γ := by linarith
  have h1mβ : 0 < 1 - atomBeta ε δ γ := by linarith
  unfold locateWorkConst
  positivity

private theorem log_div_bounds {d : ℕ} {δ : ℝ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ Real.log ((d : ℝ) / (1 + δ)) ∧
      Real.log (d : ℝ) ≤ 3 * Real.log ((d : ℝ) / (1 + δ)) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1pδ : 0 < 1 + δ := by linarith
  have hfrac_ge : (4 / 3 : ℝ) ≤ (d : ℝ) / (1 + δ) := by
    rw [le_div_iff₀ h1pδ]; nlinarith
  have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hlow : (1 / 4 : ℝ) ≤ Real.log ((d : ℝ) / (1 + δ)) :=
    hlog43.trans (Real.log_le_log (by norm_num) hfrac_ge)
  have h3 : Real.log (d : ℝ) ≤ 3 * Real.log ((d : ℝ) / (1 + δ)) := by
    have hpow : (d : ℝ) ≤ ((d : ℝ) / (1 + δ)) ^ 3 := by
      rw [div_pow, le_div_iff₀ (pow_pos h1pδ 3)]
      have hcub : (1 + δ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by gcongr; linarith
      have hsq : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hcub4 : (1 + δ) ^ 3 ≤ 4 := by linarith [show ((3 / 2 : ℝ) ^ 3) = 27 / 8 by norm_num]
      have hmul : (d : ℝ) * (1 + δ) ^ 3 ≤ (d : ℝ) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hcub4.trans hsq) (by linarith)
      linarith [show (d : ℝ) ^ 3 = (d : ℝ) * (d : ℝ) ^ 2 by ring]
    have hlog := Real.log_le_log (by linarith) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  exact ⟨hlow, h3⟩

private theorem workPotential_init_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε δ γ c_step : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ < 1 / 2)
    (hα1 : atomAlpha ε δ γ < 1) (hβ1 : atomBeta ε δ γ < 1) (hc_nn : 0 ≤ c_step)
    (hn : 1 ≤ Fintype.card V) :
    workPotential G ε δ γ c_step Finset.univ (initQueue G δ) ≤
      locateWorkConst ε δ γ c_step *
        ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ) +
          (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := by
  set α := atomAlpha ε δ γ
  set β := atomBeta ε δ γ
  set n := Fintype.card V
  set m := #G.edgeFinset
  set A := (16 / (β * γ ^ 2)) * (checkInnerIters α β γ : ℝ)
  set B := (checkInnerIters α β γ : ℝ) + 2
  have hβ_pos : 0 < β := atomBeta_pos hε0 hε1 hδ0 hγ2
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_ge2 : 2 ≤ B := by
    dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) (checkInnerIters α β γ)]
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hδ1 : δ < 1 := by linarith
  have h1mα : 0 < 1 - α := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  have hcc_eq : ∀ d, 2 ≤ d → checkCap α β γ d = A * Real.log (d : ℝ) + B := fun d hd ↦ by
    unfold checkCap
    have hnot : ¬ d ≤ 1 := by omega
    simp only [hnot, ↓reduceIte, A, B]; ring
  -- Handshaking bounds for closed degrees on `Finset.univ`.
  have hdeg_eq : ∀ v : V, closedDegreeOn G Finset.univ v = G.degree v + 1 := fun v ↦ by
    have : closedDegreeOn G Finset.univ v = closedDegree G v := by
      rw [closedDegreeOn_eq_card, closedDegree_eq_card]
      congr 1; ext w; simp [mem_closedNeighborOn, mem_closedNeighborFinset]
    rw [this, closedDegree_eq_degree_add_one]
  have hsum_deg_all : ∑ v : V, (closedDegreeOn G Finset.univ v : ℝ) =
      2 * (m : ℝ) + (n : ℝ) := by
    have hnat : ∑ v : V, closedDegreeOn G Finset.univ v = 2 * m + n := by
      simp_rw [hdeg_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one, SimpleGraph.sum_degrees_eq_twice_card_edges]
      rfl
    exact_mod_cast hnat
  set Hi : Finset V := Finset.univ.filter fun v ↦ 2 ≤ closedDegreeOn G Finset.univ v
  have hHi_card : (#Hi : ℝ) ≤ 2 * (m : ℝ) := by
    have hnat : #Hi ≤ 2 * m := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      calc
        #Hi = ∑ _v ∈ Hi, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ v ∈ Hi, G.degree v := Finset.sum_le_sum fun v hv ↦ by
              have h2 := (Finset.mem_filter.mp hv).2; rw [hdeg_eq] at h2; omega
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ Hi)
    exact_mod_cast hnat
  have hHi_sum : ∑ v ∈ Hi, (closedDegreeOn G Finset.univ v : ℝ) ≤ 4 * (m : ℝ) := by
    have hnat : ∑ v ∈ Hi, closedDegreeOn G Finset.univ v ≤ 4 * m := by
      have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G)
      calc
        ∑ v ∈ Hi, closedDegreeOn G Finset.univ v
            ≤ ∑ v ∈ Hi, 2 * G.degree v := Finset.sum_le_sum fun v hv ↦ by
              have h2v := (Finset.mem_filter.mp hv).2; rw [hdeg_eq] at h2v ⊢; omega
        _ ≤ ∑ v : V, 2 * G.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ Hi)
        _ = 4 * m := by rw [← Finset.mul_sum, h2]; omega
    exact_mod_cast hnat
  have hdeg_le_n : ∀ v : V, closedDegreeOn G Finset.univ v ≤ n := fun v ↦ by
    rw [closedDegreeOn_eq_card]; exact Finset.card_le_univ _
  -- Term 1 bound (`initQueue`).
  set K₁ : ℝ := 6 * (1 + δ) * A + 8 * (1 + δ) * B + A
  have hterm1 :
      (∑ v : V, (Multiset.count v (initQueue G δ) : ℝ) *
        if v ∈ (Finset.univ : Finset V) then checkCap α β γ (closedDegreeOn G Finset.univ v)
        else 1) ≤
      2 * K₁ * ((m : ℝ) * Real.log (n : ℝ)) + 2 * B * (m : ℝ) + (n : ℝ) := by
    simp only [Finset.mem_univ, ↓reduceIte, initQueue_count]
    have hpt : ∀ v : V,
        (initQueueCopies n δ (closedDegreeOn G Finset.univ v) : ℝ) *
          checkCap α β γ (closedDegreeOn G Finset.univ v) ≤
        if v ∈ Hi then K₁ * Real.log (n : ℝ) + B else 1 := by
      intro v
      set d := closedDegreeOn G Finset.univ v
      by_cases hv : v ∈ Hi
      · simp only [hv, ↓reduceIte]
        have hd2 : 2 ≤ d := (Finset.mem_filter.mp hv).2
        have ⟨hlow, h3⟩ := log_div_bounds hd2 hδ0 hδh
        have hlog_le_n : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (hdeg_le_n v))
        have hq := initQueueCopies_le hn hδ0 hδ1 hd2
        rw [hcc_eq d hd2]
        have hlogd_pos : 0 < Real.log ((d : ℝ) / (1 + δ)) := by linarith
        have hdivA : 2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ)) *
            (A * Real.log (d : ℝ)) ≤ 6 * (1 + δ) * A * Real.log (n : ℝ) := by
          have hrat : Real.log (d : ℝ) / Real.log ((d : ℝ) / (1 + δ)) ≤ 3 := by
            rw [div_le_iff₀ hlogd_pos]; linarith
          have hrew : 2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ)) *
              (A * Real.log (d : ℝ)) =
              (2 * (1 + δ) * A * Real.log (n : ℝ)) *
                (Real.log (d : ℝ) / Real.log ((d : ℝ) / (1 + δ))) := by ring
          rw [hrew]
          have := mul_le_mul_of_nonneg_left hrat (show 0 ≤ 2 * (1 + δ) * A * Real.log (n : ℝ) by
            positivity)
          linarith
        have hdivB : 2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ)) * B ≤
            8 * (1 + δ) * B * Real.log (n : ℝ) := by
          have hinv : 1 / Real.log ((d : ℝ) / (1 + δ)) ≤ 4 := by
            rw [div_le_iff₀ hlogd_pos]; linarith
          have hrew : 2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ)) * B =
              (2 * (1 + δ) * B * Real.log (n : ℝ)) * (1 / Real.log ((d : ℝ) / (1 + δ))) := by ring
          rw [hrew]
          have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * (1 + δ) * B * Real.log (n : ℝ) by
            positivity)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hq (show 0 ≤ A * Real.log (d : ℝ) + B by
          have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
          positivity)
        have hAlog : A * Real.log (d : ℝ) ≤ A * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_n hA_nn
        dsimp [K₁]; nlinarith
      · simp only [hv, ↓reduceIte]
        have hd_pos : 1 ≤ d := closedDegreeOn_pos (Finset.mem_univ v)
        have hlt : ¬ 2 ≤ d := fun h2 ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
        have hd1 : d = 1 := by omega
        rw [hd1, initQueueCopies_one]; unfold checkCap; simp
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ ↦ hpt v
    have hsplit : (∑ v : V, if v ∈ Hi then K₁ * Real.log (n : ℝ) + B else (1 : ℝ)) ≤
        (#Hi : ℝ) * (K₁ * Real.log (n : ℝ) + B) + (n : ℝ) := by
      have h1 : ∀ v : V, (if v ∈ Hi then K₁ * Real.log (n : ℝ) + B else (1 : ℝ)) ≤
          (if v ∈ Hi then K₁ * Real.log (n : ℝ) + B else 0) + 1 := fun v ↦ by
        split_ifs <;> linarith
      refine (Finset.sum_le_sum fun v _ ↦ h1 v).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hK1_nn : 0 ≤ K₁ * Real.log (n : ℝ) + B := by dsimp [K₁]; positivity
    have hHi_mul := mul_le_mul_of_nonneg_right hHi_card hK1_nn
    linarith
  -- Term 2 bound (future deletion pushes).
  set K₂ : ℝ := (6 * (1 + δ) / δ) * A + (8 * (1 + δ) / δ) * B + A
  have hterm2 :
      (∑ v : V, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G Finset.univ v),
        (delQueueCopies n δ i : ℝ) * checkCap α β γ i) ≤
      4 * K₂ * ((m : ℝ) * Real.log (n : ℝ)) + (4 * B + 2) * (m : ℝ) := by
    have hper : ∀ v : V,
        (∑ i ∈ Finset.Ico 1 (closedDegreeOn G Finset.univ v),
          (delQueueCopies n δ i : ℝ) * checkCap α β γ i) ≤
        if v ∈ Hi then
          (K₂ * Real.log (n : ℝ) + B) * (closedDegreeOn G Finset.univ v : ℝ) + 1
        else 0 := by
      intro v
      set d := closedDegreeOn G Finset.univ v
      by_cases hv : v ∈ Hi
      · simp only [hv, ↓reduceIte]
        have hd2 : 2 ≤ d := (Finset.mem_filter.mp hv).2
        rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 2 by norm_num) hd2]
        have h1_eq : ∑ i ∈ Finset.Ico 1 2, (delQueueCopies n δ i : ℝ) * checkCap α β γ i = 1 := by
          have : Finset.Ico 1 2 = {1} := by decide
          rw [this, Finset.sum_singleton, delQueueCopies_one]; unfold checkCap; simp
        rw [h1_eq, add_comm]
        refine add_le_add_left ?_ 1
        have hpt_i : ∀ i ∈ Finset.Ico 2 d,
            (delQueueCopies n δ i : ℝ) * checkCap α β γ i ≤ K₂ * Real.log (n : ℝ) + B := by
          intro i hi
          rw [Finset.mem_Ico] at hi
          have hi2 : 2 ≤ i := hi.1
          have hi_le_n : i ≤ n := le_trans hi.2.le (hdeg_le_n v)
          have ⟨hlow, h3⟩ := log_div_bounds hi2 hδ0 hδh
          have hlog_le_n : Real.log (i : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hi_le_n)
          have hlogi_pos : 0 < Real.log ((i : ℝ) / (1 + δ)) := by linarith
          have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
          have hq1 := delQueueCopies_le hn hδ0 hδ1 hi2
          have hq : (delQueueCopies n δ i : ℝ) ≤
              (2 * (1 + δ) / δ) * Real.log (n : ℝ) / Real.log ((i : ℝ) / (1 + δ)) + 1 := by
            have hle_div : 2 * (1 + δ) * Real.log (n : ℝ) /
                (δ * (i : ℝ) * Real.log ((i : ℝ) / (1 + δ))) ≤
                (2 * (1 + δ) / δ) * Real.log (n : ℝ) / Real.log ((i : ℝ) / (1 + δ)) := by
              have heq : (2 * (1 + δ) / δ) * Real.log (n : ℝ) / Real.log ((i : ℝ) / (1 + δ)) =
                  2 * (1 + δ) * Real.log (n : ℝ) / (δ * 1 * Real.log ((i : ℝ) / (1 + δ))) := by
                field_simp [ne_of_gt hδ0, ne_of_gt hlogi_pos]
              rw [heq]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi_ge1 hδ0.le) hlogi_pos.le)
            linarith
          rw [hcc_eq i hi2]
          have hdivA : (2 * (1 + δ) / δ) * Real.log (n : ℝ) / Real.log ((i : ℝ) / (1 + δ)) *
              (A * Real.log (i : ℝ)) ≤ (6 * (1 + δ) / δ) * A * Real.log (n : ℝ) := by
            have hrat : Real.log (i : ℝ) / Real.log ((i : ℝ) / (1 + δ)) ≤ 3 := by
              rw [div_le_iff₀ hlogi_pos]; linarith
            have hrew : (2 * (1 + δ) / δ) * Real.log (n : ℝ) / Real.log ((i : ℝ) / (1 + δ)) *
                (A * Real.log (i : ℝ)) =
                ((2 * (1 + δ) / δ) * A * Real.log (n : ℝ)) *
                  (Real.log (i : ℝ) / Real.log ((i : ℝ) / (1 + δ))) := by ring
            rw [hrew]
            have hmul := mul_le_mul_of_nonneg_left hrat
              (show 0 ≤ (2 * (1 + δ) / δ) * A * Real.log (n : ℝ) by positivity)
            have heq : (2 * (1 + δ) / δ) * A * Real.log (n : ℝ) * 3 =
                (6 * (1 + δ) / δ) * A * Real.log (n : ℝ) := by ring
            linarith
          have hdivB : (2 * (1 + δ) / δ) * Real.log (n : ℝ) / Real.log ((i : ℝ) / (1 + δ)) * B ≤
              (8 * (1 + δ) / δ) * B * Real.log (n : ℝ) := by
            have hinv : 1 / Real.log ((i : ℝ) / (1 + δ)) ≤ 4 := by
              rw [div_le_iff₀ hlogi_pos]; linarith
            have hrew : (2 * (1 + δ) / δ) * Real.log (n : ℝ) / Real.log ((i : ℝ) / (1 + δ)) * B =
                ((2 * (1 + δ) / δ) * B * Real.log (n : ℝ)) *
                  (1 / Real.log ((i : ℝ) / (1 + δ))) := by ring
            rw [hrew]
            have hmul := mul_le_mul_of_nonneg_left hinv
              (show 0 ≤ (2 * (1 + δ) / δ) * B * Real.log (n : ℝ) by positivity)
            have heq : (2 * (1 + δ) / δ) * B * Real.log (n : ℝ) * 4 =
                (8 * (1 + δ) / δ) * B * Real.log (n : ℝ) := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right hq (show 0 ≤ A * Real.log (i : ℝ) + B by
            have : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))
            positivity)
          have hAlog : A * Real.log (i : ℝ) ≤ A * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le_n hA_nn
          dsimp [K₂]; nlinarith
        calc
          ∑ i ∈ Finset.Ico 2 d, (delQueueCopies n δ i : ℝ) * checkCap α β γ i
              ≤ ∑ _i ∈ Finset.Ico 2 d, (K₂ * Real.log (n : ℝ) + B) := Finset.sum_le_sum hpt_i
          _ = ((d - 2 : ℕ) : ℝ) * (K₂ * Real.log (n : ℝ) + B) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (K₂ * Real.log (n : ℝ) + B) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le d 2))
                  (by dsimp [K₂]; positivity)
          _ = (K₂ * Real.log (n : ℝ) + B) * (d : ℝ) := mul_comm _ _
      · simp only [hv, ↓reduceIte]
        have hd_pos : 1 ≤ d := closedDegreeOn_pos (Finset.mem_univ v)
        have hlt : ¬ 2 ≤ d := fun h2 ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
        have hd1 : d = 1 := by omega
        rw [hd1]; simp
    refine (Finset.sum_le_sum fun v _ ↦ hper v).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hK2_nn : 0 ≤ K₂ * Real.log (n : ℝ) + B := by dsimp [K₂]; positivity
    have h1 := mul_le_mul_of_nonneg_left hHi_sum hK2_nn
    linarith
  -- Combine all 4 terms of `workPotential`.
  unfold workPotential
  rw [hsum_deg_all, Finset.card_univ]
  set W := locateWorkConst ε δ γ c_step
  have h1c_nn : 0 ≤ 1 / ((1 - α) * (1 - β)) + c_step := by positivity
  have hK1_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK2_nn : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hc_log : 2 * K₁ + 4 * K₂ ≤ W := by
    dsimp [W, locateWorkConst, K₁, K₂, A, B, α, β]; linarith
  have hc_m : 2 * B + (4 * B + 2) + 2 * (1 / ((1 - α) * (1 - β)) + c_step) ≤ W := by
    dsimp [W, locateWorkConst, K₁, K₂, A, B, α, β]; linarith
  have hc_n : 1 + (1 / ((1 - α) * (1 - β)) + c_step) + 1 ≤ W := by
    dsimp [W, locateWorkConst, K₁, K₂, A, B, α, β]; linarith
  have hmlogn_nn : 0 ≤ (m : ℝ) * Real.log (n : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlogn_nn
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Generalized Lemma `lem:time-atom-finding` (L669 / Appendix A.3)**: Expected total work of
Algorithm 4 (`alg:atom-finding`) plus any adversary step work
`stepWork S C ≤ c_step * ∑_{v ∈ C} d_S(v)` is at most
`locateWorkConst ε δ γ c_step * (m log n + m + n)` for EVERY finite graph `G`. -/
theorem locate_total_expected_work_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (stepWork : Finset V → Finset V → ℕ)
    {ε δ γ c_step : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ < 1 / 2)
    (hα1 : atomAlpha ε δ γ < 1) (hβ1 : atomBeta ε δ γ < 1) (hc_nn : 0 ≤ c_step)
    (hstep : ∀ S C, C ⊆ S → (stepWork S C : ℝ) ≤ c_step * ∑ u ∈ C, (closedDegreeOn G S u : ℝ)) :
    locateTotalExpectedWorkOn G Adv stepWork ε δ γ Finset.univ (initQueue G δ) ≤
      locateWorkConst ε δ γ c_step *
        ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ) +
          (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := by
  by_cases hn0 : Fintype.card V = 0
  · have hemp : ¬ (Finset.univ : Finset V).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, not_not, Finset.univ_eq_empty_iff]
      exact Fintype.card_eq_zero_iff.mp hn0
    rw [locateTotalExpectedWorkOn_empty G Adv stepWork ε δ γ hemp, hn0]
    have hα_pos : 0 < atomAlpha ε δ γ := atomAlpha_pos hε0 hε1 hδ0 hγ2
    have hβ_pos : 0 < atomBeta ε δ γ := atomBeta_pos hε0 hε1 hδ0 hγ2
    have h1mα : 0 < 1 - atomAlpha ε δ γ := by linarith
    have h1mβ : 0 < 1 - atomBeta ε δ γ := by linarith
    have hW_nn : 0 ≤ locateWorkConst ε δ γ c_step := by unfold locateWorkConst; positivity
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg hW_nn (Nat.cast_nonneg _)
  have hn : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn0
  set α := atomAlpha ε δ γ
  set β := atomBeta ε δ γ
  have hα_pos : 0 < α := atomAlpha_pos hε0 hε1 hδ0 hγ2
  have hβ_pos : 0 < β := atomBeta_pos hε0 hε1 hδ0 hγ2
  have h1mα : 0 < 1 - α := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  have hstep_init : ∀ S C, C ⊆ S →
      (stepWork S C : ℝ) ≤ c_step * ∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ) :=
    fun S C hCS ↦ (hstep S C hCS).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (closedDegreeOn_mono (Finset.subset_univ S)))
      hc_nn)
  have hpot : ∀ (k m : ℕ) (S : Finset V) (Q : Multiset V), #S = k → Q.card = m →
      locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q ≤
        workPotential G ε δ γ c_step S Q := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih_k =>
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        intro S Q hk hm
        by_cases hS : S.Nonempty
        · by_cases hQ : Q ≠ 0
          · rw [locateTotalExpectedWorkOn_queue_ne_zero G Adv stepWork ε δ γ hS hQ]
            set v := popVertex Q hQ
            set Q₁ := Q.erase v
            have hQ₁_lt : Q₁.card < m := hm ▸ card_erase_popVertex Q hQ
            have herase :=
              workPotential_erase_eq G ε δ γ c_step S (show v ∈ Q from popVertex_mem Q hQ)
            have hidle_le :
                (∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
                  if C.Nonempty then
                    (stepWork S C : ℝ) +
                      locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                        (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
                  else locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q₁) ≤
                workPotential G ε δ γ c_step S Q₁ := by
              have hterm : ∀ C : Finset V,
                  ((Adv.onIdle S Q₁) C).toReal *
                    (if C.Nonempty then
                      (stepWork S C : ℝ) +
                        locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                          (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
                    else locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q₁) ≤
                  ((Adv.onIdle S Q₁) C).toReal * workPotential G ε δ γ c_step S Q₁ := by
                intro C
                by_cases hsupp : C ∈ (Adv.onIdle S Q₁).support
                · have hCS := Adv.onIdle_valid S Q₁ C hsupp
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  by_cases hCne : C.Nonempty
                  · simp only [hCne, ↓reduceIte]
                    have hlt : #(S \ C) < k :=
                      hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hCS hCne)
                    have hrec := ih_k #(S \ C) hlt _ (S \ C)
                      (Q₁ + deleteClusterPush G (Fintype.card V) δ S C) rfl rfl
                    have hdrop :=
                      workPotential_remove_cluster G (c_step := c_step) hβ_pos hγ0 S Q₁ hCS
                    have hsw := hstep_init S C hCS
                    have hnn : 0 ≤ (1 / ((1 - α) * (1 - β))) *
                        (∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ)) :=
                      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
                    have hCnn : (0 : ℝ) ≤ (#C : ℝ) := Nat.cast_nonneg _
                    linarith
                  · simp only [hCne, ↓reduceIte]
                    exact ih_m Q₁.card hQ₁_lt S Q₁ hk rfl
                · have h0 : (Adv.onIdle S Q₁) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
                  simp [h0]
              exact (Finset.sum_le_sum fun C _ ↦ hterm C).trans (by
                rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul])
            by_cases hv : v ∈ S
            · simp only [hv, ↓reduceDIte]
              simp only [hv, ↓reduceIte] at herase
              have hp_add := pmf_bool_sum_one (checkPMF G S α β γ v hv)
              by_cases hKne : (cleanOn G S α β (closedNeighborOn G S v)).Nonempty
              · rw [dite_eq_left_of_eq_true (eq_true hKne)]
                have hKS : cleanOn G S α β (closedNeighborOn G S v) ⊆ S :=
                  (cleanOn_subset G S α β _).trans closedNeighborOn_subset
                have hrep_le :
                    (closedDegreeOn G S v : ℝ) ^ 2 +
                      (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                        ((stepWork S C : ℝ) +
                          locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                            (Q₁ + deleteClusterPush G (Fintype.card V) δ S C))) ≤
                    workPotential G ε δ γ c_step S Q₁ := by
                  have hterm : ∀ C : Finset V,
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                        ((closedDegreeOn G S v : ℝ) ^ 2 + (stepWork S C : ℝ) +
                          locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                            (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)) ≤
                      ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                        workPotential G ε δ γ c_step S Q₁ := by
                    intro C
                    by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
                    · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
                      have hCne : C.Nonempty := hKne.mono hC.1
                      have hlt : #(S \ C) < k :=
                        hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hCne)
                      have hrec := ih_k #(S \ C) hlt _ (S \ C)
                        (Q₁ + deleteClusterPush G (Fintype.card V) δ S C) rfl rfl
                      have hdrop := workPotential_remove_cluster G (c_step := c_step)
                        hβ_pos hγ0 S Q₁ hC.2
                      have hcl := clean_work_le_sum_deg G hα1 hβ1 hKne hC.1
                      have hsw := hstep_init S C hC.2
                      have hCnn : (0 : ℝ) ≤ (#C : ℝ) := Nat.cast_nonneg _
                      exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
                    · have h0 : (Adv.onReport S Q₁ _ hKne hKS) C = 0 := by
                        simpa [PMF.mem_support_iff] using hsupp
                      simp [h0]
                  have hsum_eq :
                      (closedDegreeOn G S v : ℝ) ^ 2 +
                        (∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                          ((stepWork S C : ℝ) +
                            locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                              (Q₁ + deleteClusterPush G (Fintype.card V) δ S C))) =
                      ∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                        ((closedDegreeOn G S v : ℝ) ^ 2 + (stepWork S C : ℝ) +
                          locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                            (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)) := by
                    have : (closedDegreeOn G S v : ℝ) ^ 2 =
                        ∑ C : Finset V, ((Adv.onReport S Q₁ _ hKne hKS) C).toReal *
                          (closedDegreeOn G S v : ℝ) ^ 2 := by
                      rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul]
                    conv_lhs => rw [this]
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun C _ ↦ by ring
                  rw [hsum_eq]
                  exact (Finset.sum_le_sum fun C _ ↦ hterm C).trans (by
                    rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul])
                have hcw_le : 1 + (checkWork G S α β γ v : ℝ) ≤
                    checkCap α β γ (closedDegreeOn G S v) := by
                  by_cases hd1 : closedDegreeOn G S v = 1
                  · rw [checkWork_eq_zero_of_deg_one G S α β γ hd1]
                    unfold checkCap; simp [hd1]
                  · have hd_pos : 1 ≤ closedDegreeOn G S v := closedDegreeOn_pos hv
                    have hnot : ¬ closedDegreeOn G S v ≤ 1 := by omega
                    unfold checkCap; simp only [hnot, ↓reduceIte]
                    linarith [checkWork_le_of_deg_le G S (α := α) hβ_pos hγ0 v hd_pos le_rfl]
                have h1 := mul_le_mul_of_nonneg_left hrep_le
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv true))
                have h2 := mul_le_mul_of_nonneg_left hidle_le
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv false))
                have hcomb :
                    (checkPMF G S α β γ v hv true).toReal * workPotential G ε δ γ c_step S Q₁ +
                    (checkPMF G S α β γ v hv false).toReal * workPotential G ε δ γ c_step S Q₁ =
                    workPotential G ε δ γ c_step S Q₁ := by
                  rw [← add_mul, hp_add, one_mul]
                linarith
              · rw [dite_eq_right_of_eq_false (eq_false hKne)]
                have hemp : cleanOn G S α β (closedNeighborOn G S v) = ∅ :=
                  Finset.not_nonempty_iff_eq_empty.mp hKne
                have hcf := check_false_prob G hα_pos hβ_pos hβ1.le hγ0 (by linarith) hv hemp
                have hpt_le : (checkPMF G S α β γ v hv true).toReal ≤
                    1 / (closedDegreeOn G S v : ℝ) ^ 2 := by linarith
                have hclean_exp : (checkPMF G S α β γ v hv true).toReal *
                    (closedDegreeOn G S v : ℝ) ^ 2 ≤ 1 := by
                  have hpos : (0 : ℝ) < (closedDegreeOn G S v : ℝ) ^ 2 := by
                    have := closedDegreeOn_pos (G := G) hv; positivity
                  calc
                    (checkPMF G S α β γ v hv true).toReal * (closedDegreeOn G S v : ℝ) ^ 2
                        ≤ (1 / (closedDegreeOn G S v : ℝ) ^ 2) * (closedDegreeOn G S v : ℝ) ^ 2 :=
                          mul_le_mul_of_nonneg_right hpt_le hpos.le
                    _ = 1 := one_div_mul_cancel (ne_of_gt hpos)
                have hd_ge2 : 2 ≤ closedDegreeOn G S v := by
                  by_contra hlt
                  have hd1 : closedDegreeOn G S v = 1 := by
                    have := closedDegreeOn_pos (G := G) hv; omega
                  exact hKne ((isGoodVertexOn_iff G S α β v).mp
                    (isGoodVertexOn_of_deg_one G hα_pos.le hβ_pos.le hv hd1))
                have hcw_le : 1 + (checkWork G S α β γ v : ℝ) + 1 ≤
                    checkCap α β γ (closedDegreeOn G S v) := by
                  unfold checkCap
                  have hnot : ¬ closedDegreeOn G S v ≤ 1 := by omega
                  simp only [hnot, ↓reduceIte]
                  linarith [checkWork_le_of_deg_le G S (α := α) hβ_pos hγ0 v
                    (by omega : 1 ≤ _) le_rfl]
                have h1 := mul_le_mul_of_nonneg_left hidle_le
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv true))
                have h2 := mul_le_mul_of_nonneg_left hidle_le
                  (ENNReal.toReal_nonneg (a := checkPMF G S α β γ v hv false))
                have hcomb :
                    (checkPMF G S α β γ v hv true).toReal * workPotential G ε δ γ c_step S Q₁ +
                    (checkPMF G S α β γ v hv false).toReal * workPotential G ε δ γ c_step S Q₁ =
                    workPotential G ε δ γ c_step S Q₁ := by
                  rw [← add_mul, hp_add, one_mul]
                linarith
            · simp only [hv, ↓reduceDIte]
              simp only [hv, ↓reduceIte] at herase
              linarith
          · push Not at hQ
            subst hQ
            rw [locateTotalExpectedWorkOn_queue_empty G Adv stepWork ε δ γ hS]
            have hterm : ∀ C : Finset V,
                ((Adv.onEmptyQueue S hS) C).toReal *
                  (1 + (stepWork S C : ℝ) +
                    locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                      (deleteClusterPush G (Fintype.card V) δ S C)) ≤
                ((Adv.onEmptyQueue S hS) C).toReal * workPotential G ε δ γ c_step S 0 := by
              intro C
              by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
              · have hC := Adv.onEmptyQueue_valid S hS C hsupp
                have hlt : #(S \ C) < k :=
                  hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hC.1)
                have hrec := ih_k #(S \ C) hlt _ (S \ C)
                  (deleteClusterPush G (Fintype.card V) δ S C) rfl rfl
                have hdrop := workPotential_remove_cluster G (c_step := c_step) hβ_pos hγ0 S 0 hC.2
                rw [zero_add] at hdrop
                have hsw := hstep_init S C hC.2
                have hCge1 : (1 : ℝ) ≤ (#C : ℝ) := by
                  exact_mod_cast Finset.card_pos.mpr hC.1
                have hnn : 0 ≤ (1 / ((1 - α) * (1 - β))) *
                    (∑ u ∈ C, (closedDegreeOn G Finset.univ u : ℝ)) :=
                  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
                exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
              · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by
                  simpa [PMF.mem_support_iff] using hsupp
                simp [h0]
            have hsum_eq :
                1 + ∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                  ((stepWork S C : ℝ) +
                    locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                      (deleteClusterPush G (Fintype.card V) δ S C)) =
                ∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
                  (1 + (stepWork S C : ℝ) +
                    locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                      (deleteClusterPush G (Fintype.card V) δ S C)) := by
              conv_lhs => rw [← pmf_sum_toReal_one (Adv.onEmptyQueue S hS)]
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun C _ ↦ by ring
            rw [hsum_eq]
            exact (Finset.sum_le_sum fun C _ ↦ hterm C).trans (by
              rw [← Finset.sum_mul, pmf_sum_toReal_one, one_mul])
        · rw [locateTotalExpectedWorkOn_empty G Adv stepWork ε δ γ hS]
          unfold workPotential
          have h1 : 0 ≤ ∑ v : V, (Multiset.count v Q : ℝ) *
              if v ∈ S then checkCap α β γ (closedDegreeOn G S v) else 1 :=
            Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (by
              split_ifs
              · linarith [checkCap_ge_one (α := α) hβ_pos hγ0 (closedDegreeOn G S v)]
              · norm_num)
          have h2 : 0 ≤ ∑ v ∈ S, ∑ i ∈ Finset.Ico 1 (closedDegreeOn G S v),
              (delQueueCopies (Fintype.card V) δ i : ℝ) * checkCap α β γ i :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
              mul_nonneg (Nat.cast_nonneg _)
                (show 0 ≤ checkCap α β γ i by linarith [checkCap_ge_one (α := α) hβ_pos hγ0 i])
          have h3 : 0 ≤ (1 / ((1 - α) * (1 - β)) + c_step) *
              ∑ v ∈ S, (closedDegreeOn G Finset.univ v : ℝ) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          linarith [Nat.cast_nonneg (α := ℝ) #S]
  exact (hpot _ _ Finset.univ (initQueue G δ) rfl rfl).trans
    (workPotential_init_le G hε0 hε1 hδ0 hδh hγ0 hγ2 hα1 hβ1 hc_nn hn)

/-- **Lemma `lem:time-atom-finding` (L669)** for every finite graph `G`: expected internal work
of Algorithm 4 is `O(m log n + n)`. -/
theorem locate_good_cluster_expected_time (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) {ε δ γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ < 1 / 2)
    (hα1 : atomAlpha ε δ γ < 1) (hβ1 : atomBeta ε δ γ < 1) :
    locateExpectedWorkOn G Adv ε δ γ Finset.univ (initQueue G δ) ≤
      locateWorkConst ε δ γ 0 *
        ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ) +
          (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) :=
  locate_total_expected_work_le G Adv (fun _ _ ↦ 0) hε0 hε1 hδ0 hδh hγ0 hγ2 hα1 hβ1 le_rfl
    (fun _ _ _ ↦ by simp)

/-- Helper: whenever `2 ≤ n` and `n ≤ 2 m`, `m log n + m + n ≤ 7 * m log n`. -/
theorem mlogn_add_m_add_n_le {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ 2 * m) :
    (m : ℝ) * Real.log (n : ℝ) + (m : ℝ) + (n : ℝ) ≤ 7 * ((m : ℝ) * Real.log (n : ℝ)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn_le : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
  nlinarith

/-- **Lemma `lem:time-atom-finding` (L669, literal `O(m log n)` form)**: When `n ≥ 2` and
`n ≤ 2 m` (e.g., no isolated vertices), expected internal work of Algorithm 4 is at most
`7 * locateWorkConst ε δ γ 0 * (m * log n)`. -/
theorem locate_good_cluster_expected_time_mlogn (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) {ε δ γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2) (hγ0 : 0 < γ) (hγ2 : γ < 1 / 2)
    (hα1 : atomAlpha ε δ γ < 1) (hβ1 : atomBeta ε δ γ < 1)
    (hn2 : 2 ≤ Fintype.card V) (hnm : Fintype.card V ≤ 2 * #G.edgeFinset) :
    locateExpectedWorkOn G Adv ε δ γ Finset.univ (initQueue G δ) ≤
      7 * locateWorkConst ε δ γ 0 * ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ)) := by
  have h1 := locate_good_cluster_expected_time G Adv hε0 hε1 hδ0 hδh hγ0 hγ2 hα1 hβ1
  have h2 := mlogn_add_m_add_n_le hn2 hnm
  have hβ_pos : 0 < atomBeta ε δ γ := atomBeta_pos hε0 hε1 hδ0 hγ2
  have h1mα : 0 < 1 - atomAlpha ε δ γ := by linarith
  have h1mβ : 0 < 1 - atomBeta ε δ γ := by linarith
  have hW_nn : 0 ≤ locateWorkConst ε δ γ 0 := by unfold locateWorkConst; positivity
  calc
    locateExpectedWorkOn G Adv ε δ γ Finset.univ (initQueue G δ)
        ≤ locateWorkConst ε δ γ 0 *
            ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ) +
              (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := h1
    _ ≤ locateWorkConst ε δ γ 0 * (7 * ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hW_nn
    _ = 7 * locateWorkConst ε δ γ 0 * ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ)) := by
          ring

/-- **Theorem 3 (`thm:locating-good-clusters`, L186 / L676)**: Algorithm 4 (`alg:atom-finding`)
simultaneously satisfies:
1. Every reported nonempty cluster `K = Clean[α, β](N_S(v))` is `atomGoodness ε δ γ`-good;
2. `ε²`-good-on-average clusters are missed with probability at most `1 / n^3`;
3. Expected total internal work is at most `locateWorkConst ε δ γ 0 * (m log n + m + n)` for all
   finite graphs (and `≤ 7 * locateWorkConst ε δ γ 0 * m log n` whenever `n ≥ 2` and `n ≤ 2 m`). -/
theorem locating_good_clusters (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) {ε δ γ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2)
    (hγ0 : 0 < γ) (hγ2 : γ < 1 / 2)
    (hden : 0 < 1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ))
    (hα1 : atomAlpha ε δ γ < 1) :
    (∀ (S : Finset V) (v : V),
      (cleanOn G S (atomAlpha ε δ γ) (atomBeta ε δ γ) (closedNeighborOn G S v)).Nonempty →
      IsGoodClusterOn G S (atomGoodness ε δ γ)
        (cleanOn G S (atomAlpha ε δ γ) (atomBeta ε δ γ) (closedNeighborOn G S v))) ∧
    locateMissProb G Adv ε δ γ Finset.univ (initQueue G δ) ≤ 1 / (Fintype.card V : ℝ) ^ 3 ∧
    locateExpectedWorkOn G Adv ε δ γ Finset.univ (initQueue G δ) ≤
      locateWorkConst ε δ γ 0 *
        ((#G.edgeFinset : ℝ) * Real.log (Fintype.card V : ℝ) +
          (#G.edgeFinset : ℝ) + (Fintype.card V : ℝ)) := by
  have hε1 : ε < 1 := by linarith
  have hδ1 : δ < 1 := by linarith
  have hβ1 : atomBeta ε δ γ < 1 := atomBeta_lt_one hε1 hδ0 hγ2 hden
  exact ⟨fun S v hne ↦ reported_cluster_good_enough G hε1 hδ0 hγ2 hden hne,
    locate_good_cluster_very_good G Adv hε0 hε hδ0 hδ1 hγ0 hγ2 hden,
    locate_good_cluster_expected_time G Adv hε0 hε1 hδ0 hδh hγ0 hγ2 hα1 hβ1⟩

end RunningTimeProof

end Papers.arxiv_2603_12052

end
