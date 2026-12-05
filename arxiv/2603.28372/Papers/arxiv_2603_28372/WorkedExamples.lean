module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kagan Akcay, MohammadJavad Salehi, Giuseppe
   Caire, "Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks",
   arXiv:2603.28372 (v1), https://arxiv.org/abs/2603.28372v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28372.Defs
public import Papers.arxiv_2603_28372.CodedCaching
public import Papers.arxiv_2603_28372.FairnessScheduling
public import Papers.arxiv_2603_28372.DynamicScheduling
public import Papers.arxiv_2603_28372.VirtualQueueHeuristic
public import PaperLib.InformationTheory.NetworkInformation.CodedCaching.MaddahAliNiesen

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples 1-5, Table I Optimality, and Joint Non-Vacuity on Figure 1

Formalizes exact Euclidean-plane and rational instantiations of the running 2-AP, 6-user,
3-profile network from Figure 1 (`model_new.pdf`), covering Examples 1-5 and Table I
(`arXiv:2603.28372v1`) together with a joint non-vacuity check for all main theorem bundles.

## Main declarations

- `Papers.arxiv_2603_28372.figNet`, `Papers.arxiv_2603_28372.figPat1`,
  `Papers.arxiv_2603_28372.figPat2`, `Papers.arxiv_2603_28372.figPat3`: Figure 1 network and
  nonzero activation patterns.
- `Papers.arxiv_2603_28372.figNet_ex2_decode`, `Papers.arxiv_2603_28372.figNet_ex3_ex4`,
  `Papers.arxiv_2603_28372.figNet_equiv_4_5`: exact Examples 2-5 and equivalence-class checks.
- `Papers.arxiv_2603_28372.figNet_pf_optimal`, `Papers.arxiv_2603_28372.figNet_hf_optimal`:
  exact Table I proportional-fairness and hard-fairness optimality certificates.
- `Papers.arxiv_2603_28372.figNet_joint_nonvacuity`: joint inhabitation check of all main
  theorem hypotheses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2603.28372v1`):
- Figure 1 (`model_new.pdf`) & Examples 1-4.
- Example 5 & Table I.

## Formalization Notes

Exact 6-user rate vectors (`main.tex:610, 720, 725`) and Table I values (`main.tex:1014`) are
verified; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_28372

open PaperLib.InformationTheory

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Running 2-AP, 6-user, 3-profile network from Figure 1 (`model_new.pdf`) and Examples 1-5
(`main.tex:531-611, 655-682, 717-726, 902-1074`), realizing the exact Table I servable sets. -/
noncomputable def figNet : MultiAPNetwork 2 6 3 where
  apPos := ![pt2 0 0, pt2 2 0]
  userPos := ![pt2 (-1) 0, pt2 (2 / 5) 0, pt2 1 0, pt2 2 1, pt2 3 0, pt2 (5 / 2) (-(1 / 2))]
  rTrans := 3 / 2
  rInter := 7 / 4
  cacheAssign := ![0, 2, 2, 0, 1, 1]
  rTrans_nonneg := by norm_num
  rTrans_le_rInter := by norm_num

private lemma figNet_cacheAssign_eq : figNet.cacheAssign = ![0, 2, 2, 0, 1, 1] := rfl

/-- Characterization of transmission reachability (`dist ≤ rTrans`) in `figNet`. -/
theorem figNet_le_rTrans_iff (i : Fin 2) (k : Fin 6) :
    dist (figNet.apPos i) (figNet.userPos k) ≤ figNet.rTrans ↔
      (i = 0 ∧ (k = 0 ∨ k = 1 ∨ k = 2)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)) := by
  fin_cases i <;> fin_cases k <;>
  · rw [← sq_le_sq₀ dist_nonneg figNet.rTrans_nonneg]
    simp [figNet, pt2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num

/-- Characterization of non-interference (`rInter < dist`) in `figNet`. -/
theorem figNet_rInter_lt_iff (i : Fin 2) (k : Fin 6) :
    figNet.rInter < dist (figNet.apPos i) (figNet.userPos k) ↔
      (i = 0 ∧ (k = 3 ∨ k = 4 ∨ k = 5)) ∨ (i = 1 ∧ k = 0) := by
  fin_cases i <;> fin_cases k <;>
  · rw [← sq_lt_sq₀ (figNet.rTrans_nonneg.trans figNet.rTrans_le_rInter) dist_nonneg]
    simp [figNet, pt2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num

/-- Characterization of interference-zone membership (`dist ≤ rInter`) in `figNet`. -/
theorem figNet_le_rInter_iff (i : Fin 2) (k : Fin 6) :
    dist (figNet.apPos i) (figNet.userPos k) ≤ figNet.rInter ↔
      (i = 0 ∧ (k = 0 ∨ k = 1 ∨ k = 2)) ∨
        (i = 1 ∧ (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)) := by
  rw [← not_lt, figNet_rInter_lt_iff]
  fin_cases i <;> fin_cases k <;> decide

/-- Explicit AP-1 activation pattern `p_1 = (1, 0)`. -/
def figPat1 : ActivationPattern 2 := ⟨![true, false], ⟨0, rfl⟩⟩

/-- Explicit AP-2 activation pattern `p_2 = (0, 1)`. -/
def figPat2 : ActivationPattern 2 := ⟨![false, true], ⟨1, rfl⟩⟩

/-- Explicit joint activation pattern `p_3 = (1, 1)`. -/
def figPat3 : ActivationPattern 2 := ⟨![true, true], ⟨0, rfl⟩⟩

private lemma figPat_cases (p : ActivationPattern 2) :
    p = figPat1 ∨ p = figPat2 ∨ p = figPat3 := by
  cases h0 : p.isActive 0 <;> cases h1 : p.isActive 1
  · obtain ⟨i, hi⟩ := p.exists_active
    fin_cases i <;> simp_all
  · right; left; ext i; fin_cases i <;> simp [figPat2, h0, h1]
  · left; ext i; fin_cases i <;> simp [figPat1, h0, h1]
  · right; right; ext i; fin_cases i <;> simp [figPat3, h0, h1]

private lemma figNet_servable_pat1 :
    figNet.servableUsers figPat1.isActive 0 = {0, 1, 2} := by
  ext k
  rw [MultiAPNetwork.mem_servableUsers_iff, MultiAPNetwork.canServe_iff]
  constructor
  · rintro ⟨_, hdist, _⟩
    have := (figNet_le_rTrans_iff 0 k).mp hdist
    fin_cases k <;> simp_all
  · intro hk
    refine ⟨rfl, (figNet_le_rTrans_iff 0 k).mpr (.inl ⟨rfl, by fin_cases k <;> simp_all⟩), ?_⟩
    intro i' hne hi'
    fin_cases i' <;> simp_all [figPat1]

private lemma figNet_servable_pat2 :
    figNet.servableUsers figPat2.isActive 1 = {2, 3, 4, 5} := by
  ext k
  rw [MultiAPNetwork.mem_servableUsers_iff, MultiAPNetwork.canServe_iff]
  constructor
  · rintro ⟨_, hdist, _⟩
    have := (figNet_le_rTrans_iff 1 k).mp hdist
    fin_cases k <;> simp_all
  · intro hk
    refine ⟨rfl, (figNet_le_rTrans_iff 1 k).mpr (.inr ⟨rfl, by fin_cases k <;> simp_all⟩), ?_⟩
    intro i' hne hi'
    fin_cases i' <;> simp_all [figPat2]

private lemma figNet_servable_pat3_0 :
    figNet.servableUsers figPat3.isActive 0 = {0} := by
  ext k
  rw [MultiAPNetwork.mem_servableUsers_iff, MultiAPNetwork.canServe_iff]
  constructor
  · rintro ⟨_, hdist, hinter⟩
    have h1 := (figNet_rInter_lt_iff 1 k).mp (hinter 1 (by decide) rfl)
    fin_cases k <;> simp_all
  · intro hk
    rw [Finset.mem_singleton.mp hk]
    refine ⟨rfl, (figNet_le_rTrans_iff 0 0).mpr (.inl ⟨rfl, by simp⟩), fun i' hne _ ↦ ?_⟩
    fin_cases i'
    · exact absurd rfl hne
    · exact (figNet_rInter_lt_iff 1 0).mpr (.inr ⟨rfl, rfl⟩)

private lemma figNet_servable_pat3_1 :
    figNet.servableUsers figPat3.isActive 1 = {3, 4, 5} := by
  ext k
  rw [MultiAPNetwork.mem_servableUsers_iff, MultiAPNetwork.canServe_iff]
  constructor
  · rintro ⟨_, hdist, hinter⟩
    have h0 := (figNet_rInter_lt_iff 0 k).mp (hinter 0 (by decide) rfl)
    fin_cases k <;> simp_all
  · intro hk
    refine ⟨rfl, (figNet_le_rTrans_iff 1 k).mpr (.inr ⟨rfl, by fin_cases k <;> simp_all⟩),
      fun i' hne _ ↦ ?_⟩
    fin_cases i'
    · exact (figNet_rInter_lt_iff 0 k).mpr (.inl ⟨rfl, by fin_cases k <;> simp_all⟩)
    · exact absurd rfl hne

/-- Example 2 (`main.tex:574-611`): under `p_2 = (0, 1)`, `{u_3, u_4, u_5}` is feasible, needs `3`
coded transmissions of rate `1`, delivers every subpacket error-free, and yields the 6-user rate
vector `(0, 0, 1, 1, 1, 0)`. -/
theorem figNet_ex2_decode {File : Type*} (d : Fin 6 → File) {B : ℕ}
    (w : File → mnFileWord (Fin 3) 1 B) :
    let V : Finset (Fin 6) := {2, 3, 4}
    figNet.IsFeasibleSubset figPat2.isActive 1 V ∧
    (transmittedSubsets figNet V 1).card = 3 ∧
    instantRate 3 1 V.card = 1 ∧
    (∀ k (hk : k ∈ V), ∀ T, decodeSubpacket figNet V d k hk
      (mnPlace 1 B (figNet.cacheAssign k) w) (transmittedDelivery figNet V d w) T = w (d k) T) ∧
    let sched : PatternSchedule figNet figPat2 := ⟨fun _ ↦ V, fun ⟨j, hj⟩ ↦ by
      have hj1 : j = 1 := by fin_cases j <;> simp_all [figPat2]
      subst hj1
      exact (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp [V], by
        rw [figNet_servable_pat2]; decide, fun x hx y hy hca ↦ by
        rw [figNet_cacheAssign_eq] at hca
        fin_cases x <;> fin_cases y <;> simp_all [V]⟩⟩
    scheduleRateVector figNet 1 figPat2 sched = ![0, 0, 1, 1, 1, 0] := by
  intro V
  have hfeas : figNet.IsFeasibleSubset figPat2.isActive 1 V :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp [V], by
      rw [figNet_servable_pat2]; decide, fun x hx y hy hca ↦ by
      rw [figNet_cacheAssign_eq] at hca
      fin_cases x <;> fin_cases y <;> simp_all [V]⟩
  have hcardV : V.card = 3 := by decide
  have hslots : transmissionSlots 3 1 3 = 3 := by rw [transmissionSlots_def]; decide
  have hrate : instantRate 3 1 V.card = 1 := by
    rw [instantRate_def, hcardV, hslots]; norm_num
  refine ⟨hfeas, (transmittedCodewords_card figNet hfeas 1).trans (hcardV ▸ hslots), hrate,
    fun k hk T ↦ codeword_decode_correct figNet hfeas d w hk T, ?_⟩
  intro sched
  ext k
  fin_cases k
  · exact scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> simp_all [figPat2, sched, V]
  · exact scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> simp_all [figPat2, sched, V]
  · rw [scheduleRateVector_apply_of_mem (i := ⟨1, rfl⟩) (by simp [sched, V]), hrate]; rfl
  · rw [scheduleRateVector_apply_of_mem (i := ⟨1, rfl⟩) (by simp [sched, V]), hrate]; rfl
  · rw [scheduleRateVector_apply_of_mem (i := ⟨1, rfl⟩) (by simp [sched, V]), hrate]; rfl
  · exact scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
      fin_cases j <;> simp_all [figPat2, sched, V]

/-- Examples 3 & 4 (`main.tex:655-682, 717-726`): under `p_1 = (1, 0)`, AP `0` has exactly `5`
feasible subsets, `{u_1, u_2}` yields `3` codewords and rate `1` (6-vector `(1, 1, 0, 0, 0, 0)`),
while `{u_1}` yields `2` codewords and rate `3/2` (6-vector `(3/2, 0, 0, 0, 0, 0)`). -/
theorem figNet_ex3_ex4 :
    Nat.card { V : Finset (Fin 6) // figNet.IsFeasibleSubset figPat1.isActive 0 V } = 5 ∧
    (transmittedSubsets figNet {0, 1} 1).card = 3 ∧
    instantRate 3 1 2 = 1 ∧
    (transmittedSubsets figNet {0} 1).card = 2 ∧
    instantRate 3 1 1 = 3 / 2 := by
  have h12 : figNet.IsFeasibleSubset figPat1.isActive 0 {0, 1} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by
      rw [figNet_servable_pat1]; decide, fun x hx y hy hca ↦ by
      rw [figNet_cacheAssign_eq] at hca
      fin_cases x <;> fin_cases y <;> simp_all⟩
  have h1 : figNet.IsFeasibleSubset figPat1.isActive 0 {0} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by
      rw [figNet_servable_pat1]; decide, fun _ _ _ _ _ ↦ by simp_all⟩
  have hprof : ∀ l : Fin 3, (figNet.servableUsersByProfile figPat1.isActive 0 l).card =
      if l = 0 then 1 else if l = 1 then 0 else 2 := fun l ↦ by
    fin_cases l <;>
      · simp only [MultiAPNetwork.servableUsersByProfile_def, figNet_servable_pat1]
        decide
  have hcnt :
      Nat.card { V : Finset (Fin 6) // figNet.IsFeasibleSubset figPat1.isActive 0 V } = 5 := by
    classical
    rw [Nat.card_eq_fintype_card, card_feasibleSubsets, Fin.prod_univ_three]
    simp [hprof]
  refine ⟨hcnt, ?_, ?_, ?_, ?_⟩
  · rw [transmittedCodewords_card figNet h12 1, transmissionSlots_def]; decide
  · rw [instantRate_def, transmissionSlots_def]; norm_num
  · rw [transmittedCodewords_card figNet h1 1, transmissionSlots_def]; decide
  · rw [instantRate_def, transmissionSlots_def]; norm_num

/-- Example 5 (`main.tex:911`): users `u_5` (`4`) and `u_6` (`5`) are equivalent in `figNet`, and
they are the unique non-trivial equivalence pair, reducing `6` users to `5` equivalence classes. -/
theorem figNet_equiv_4_5 :
    figNet.EquivalentUsers 4 5 ∧
    (∀ k₁ k₂ : Fin 6, figNet.EquivalentUsers k₁ k₂ → k₁ = k₂ ∨
      (k₁ = 4 ∧ k₂ = 5) ∨ (k₁ = 5 ∧ k₂ = 4)) ∧
    userEquivClassCount figNet = 5 := by
  have h45 : figNet.EquivalentUsers 4 5 := by
    rw [MultiAPNetwork.equivalentUsers_iff, figNet_cacheAssign_eq]
    refine ⟨rfl, fun i ↦ ?_⟩
    rw [figNet_le_rTrans_iff, figNet_le_rTrans_iff, figNet_le_rInter_iff, figNet_le_rInter_iff]
    fin_cases i <;> decide
  have hchar : ∀ k₁ k₂ : Fin 6, figNet.EquivalentUsers k₁ k₂ →
      k₁ = k₂ ∨ (k₁ = 4 ∧ k₂ = 5) ∨ (k₁ = 5 ∧ k₂ = 4) := by
    intro k₁ k₂ hEq
    rw [MultiAPNetwork.equivalentUsers_iff, figNet_cacheAssign_eq] at hEq
    obtain ⟨hca, hdist⟩ := hEq
    have h0 := hdist 0
    have h1 := hdist 1
    rw [figNet_le_rTrans_iff, figNet_le_rTrans_iff, figNet_le_rInter_iff,
      figNet_le_rInter_iff] at h0 h1
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  have hcard : userEquivClassCount figNet = 5 := by
    let f : Quotient figNet.userSetoid → Fin 5 := Quotient.lift
      ![0, 1, 2, 3, 4, 4] fun a b hab ↦ by
        rw [MultiAPNetwork.userSetoid_equiv_iff] at hab
        rcases hchar a b hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    let g : Fin 5 → Quotient figNet.userSetoid :=
      ![Quotient.mk _ 0, Quotient.mk _ 1, Quotient.mk _ 2, Quotient.mk _ 3, Quotient.mk _ 4]
    let e : Quotient figNet.userSetoid ≃ Fin 5 :=
      ⟨f, g, fun q ↦ by
        induction q using Quotient.inductionOn with
        | _ k =>
          fin_cases k <;> first
            | rfl
            | exact Quotient.sound ((figNet.userSetoid_equiv_iff 4 5).mpr h45),
        fun j ↦ by fin_cases j <;> rfl⟩
    exact (Fintype.card_fin _).symm.trans
      ((Fintype.card_congr ((reducedNetworkEquiv figNet).symm.trans e)).trans
        (Fintype.card_fin 5))
  exact ⟨h45, hchar, hcard⟩

private def figNet_mkSched1 (V : Finset (Fin 6))
    (hV : figNet.IsFeasibleSubset figPat1.isActive 0 V) : PatternSchedule figNet figPat1 :=
  ⟨fun _ ↦ V, fun ⟨j, hj⟩ ↦ by
    have hj0 : j = 0 := by fin_cases j <;> simp_all [figPat1]
    exact hj0 ▸ hV⟩

private def figNet_mkSched2 (V : Finset (Fin 6))
    (hV : figNet.IsFeasibleSubset figPat2.isActive 1 V) : PatternSchedule figNet figPat2 :=
  ⟨fun _ ↦ V, fun ⟨j, hj⟩ ↦ by
    have hj1 : j = 1 := by fin_cases j <;> simp_all [figPat2]
    exact hj1 ▸ hV⟩

private def figNet_mkSched3 (V₁ : Finset (Fin 6))
    (hV₁ : figNet.IsFeasibleSubset figPat3.isActive 1 V₁) : PatternSchedule figNet figPat3 :=
  ⟨fun i ↦ if i.1 = 0 then {0} else V₁, fun ⟨j, hj⟩ ↦ by
    fin_cases j
    · change figNet.IsFeasibleSubset figPat3.isActive 0 (if (0 : Fin 2).1 = 0 then {0} else V₁)
      simp only [Fin.val_zero, ↓reduceIte]
      exact (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by
        rw [figNet_servable_pat3_0], fun _ _ _ _ _ ↦ by simp_all⟩
    · change figNet.IsFeasibleSubset figPat3.isActive 1 (if (1 : Fin 2).1 = 0 then {0} else V₁)
      simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      exact hV₁⟩

private lemma figPat3_sub_notMem {sched : PatternSchedule figNet figPat3} {k : Fin 6}
    (h0 : k ∉ sched.subset ⟨0, rfl⟩) (h1 : k ∉ sched.subset ⟨1, rfl⟩) :
    ∀ i : { i : Fin 2 // figPat3.isActive i = true }, k ∉ sched.subset i := fun ⟨j, hj⟩ ↦ by
  fin_cases j
  · change k ∉ sched.subset ⟨0, rfl⟩; exact h0
  · change k ∉ sched.subset ⟨1, rfl⟩; exact h1

private lemma hv_mkSched1 (V : Finset (Fin 6)) (hV : figNet.IsFeasibleSubset figPat1.isActive 0 V) :
    scheduleRateVector figNet 1 figPat1 (figNet_mkSched1 V hV) =
      fun k ↦ if k ∈ V then instantRate 3 1 V.card else 0 := by
  ext k; split_ifs with hk
  · exact scheduleRateVector_apply_of_mem (i := ⟨0, rfl⟩) hk
  · exact scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
      have hj0 : j = 0 := by fin_cases j <;> simp_all [figPat1]
      subst hj0; exact hk

private lemma hv_mkSched2 (V : Finset (Fin 6)) (hV : figNet.IsFeasibleSubset figPat2.isActive 1 V) :
    scheduleRateVector figNet 1 figPat2 (figNet_mkSched2 V hV) =
      fun k ↦ if k ∈ V then instantRate 3 1 V.card else 0 := by
  ext k; split_ifs with hk
  · exact scheduleRateVector_apply_of_mem (i := ⟨1, rfl⟩) hk
  · exact scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
      have hj1 : j = 1 := by fin_cases j <;> simp_all [figPat2]
      subst hj1; exact hk

private lemma hv_mkSched3 (V₁ : Finset (Fin 6))
    (hV₁ : figNet.IsFeasibleSubset figPat3.isActive 1 V₁) :
    scheduleRateVector figNet 1 figPat3 (figNet_mkSched3 V₁ hV₁) =
      fun k ↦ if k = 0 then instantRate 3 1 1 else if k ∈ V₁ then instantRate 3 1 V₁.card
        else 0 := by
  ext k
  have hsub0 : (figNet_mkSched3 V₁ hV₁).subset ⟨0, rfl⟩ = {0} := by simp [figNet_mkSched3]
  have hsub1 : (figNet_mkSched3 V₁ hV₁).subset ⟨1, rfl⟩ = V₁ := by simp [figNet_mkSched3]
  split_ifs with hk0 hk1
  · subst hk0
    rw [scheduleRateVector_apply_of_mem (i := ⟨0, rfl⟩) (by rw [hsub0]; simp), hsub0,
      Finset.card_singleton]
  · rw [scheduleRateVector_apply_of_mem (i := ⟨1, rfl⟩) (by rw [hsub1]; exact hk1), hsub1]
  · exact scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
      fin_cases j
      · change k ∉ (figNet_mkSched3 V₁ hV₁).subset ⟨0, rfl⟩
        rw [hsub0, Finset.mem_singleton]; exact hk0
      · change k ∉ (figNet_mkSched3 V₁ hV₁).subset ⟨1, rfl⟩
        rw [hsub1]; exact hk1

private lemma figNet_injOn_of_disj {V : Finset (Fin 6)}
    (h12 : ¬(1 ∈ V ∧ 2 ∈ V)) (h03 : ¬(0 ∈ V ∧ 3 ∈ V)) (h45 : ¬(4 ∈ V ∧ 5 ∈ V)) :
    Set.InjOn figNet.cacheAssign (V : Set (Fin 6)) := by
  intro x hx y hy hca
  rw [figNet_cacheAssign_eq] at hca
  fin_cases x <;> fin_cases y <;> simp_all

private lemma eq_pair_of_three₁₂ {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hsub : S ⊆ {a, b, c}) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) : S = {a, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (· ▸ ha) (· ▸ hb)⟩
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hx :
      x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd hx hc

private lemma eq_pair_of_three₁₃ {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hsub : S ⊆ {a, b, c}) (ha : a ∈ S) (hb : b ∉ S) (hc : c ∈ S) : S = {a, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (· ▸ ha) (· ▸ hc)⟩
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hx :
      x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
  · exact .inl rfl
  · exact absurd hx hb
  · exact .inr rfl

private lemma eq_singleton_of_three {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hsub : S ⊆ {a, b, c}) (ha : a ∈ S) (hb : b ∉ S) (hc : c ∉ S) : S = {a} := by
  ext x; rw [Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ ha⟩
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hx :
      x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
  · rfl
  · exact absurd hx hb
  · exact absurd hx hc

private lemma eq_singleton_of_three₂ {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hsub : S ⊆ {a, b, c}) (ha : a ∉ S) (hb : b ∈ S) (hc : c ∉ S) : S = {b} := by
  ext x; rw [Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hb⟩
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hx :
      x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
  · exact absurd hx ha
  · rfl
  · exact absurd hx hc

private lemma eq_singleton_of_three₃ {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hsub : S ⊆ {a, b, c}) (ha : a ∉ S) (hb : b ∉ S) (hc : c ∈ S) : S = {c} := by
  ext x; rw [Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hc⟩
  rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hx :
      x = a ∨ x = b ∨ x = c) with rfl | rfl | rfl
  · exact absurd hx ha
  · exact absurd hx hb
  · rfl

private lemma figNet_linear_bound (c : Fin 6 → ℝ) (hc : ∀ k, 0 ≤ c k) (B : ℝ)
    (h13 : c 1 * (3 / 2) ≤ B) (h14 : c 2 * (3 / 2) ≤ B)
    (h11 : c 0 + c 1 ≤ B) (h12 : c 0 + c 2 ≤ B)
    (h21 : c 2 + c 3 + c 4 ≤ B) (h22 : c 2 + c 3 + c 5 ≤ B)
    (h31 : c 0 * (3 / 2) + c 3 + c 4 ≤ B) (h32 : c 0 * (3 / 2) + c 3 + c 5 ≤ B)
    (h33 : c 0 * (3 / 2) + c 3 * (3 / 2) ≤ B)
    (h34 : c 0 * (3 / 2) + c 4 * (3 / 2) ≤ B)
    (h35 : c 0 * (3 / 2) + c 5 * (3 / 2) ≤ B)
    {r : Fin 6 → ℝ} (hr : r ∈ goodputRegion figNet 1) :
    ∑ k : Fin 6, c k * r k ≤ B := by
  rw [goodputRegion_def] at hr
  refine convexHull_min (t := { v : Fin 6 → ℝ | ∑ k : Fin 6, c k * v k ≤ B }) ?_
    (fun x hx y hy a b ha hb hab ↦ ?_) hr
  · rintro _ hr_mem
    obtain ⟨p, sched, rfl⟩ := mem_allInstantRateVectors_iff.mp hr_mem
    change ∑ k : Fin 6, c k * scheduleRateVector figNet 1 p sched k ≤ B
    have hr1 : instantRate 3 1 1 = 3 / 2 := by rw [instantRate_def, transmissionSlots_def]; norm_num
    have hr2 : instantRate 3 1 2 = 1 := by rw [instantRate_def, transmissionSlots_def]; norm_num
    rcases figPat_cases p with rfl | rfl | rfl
    · have hV := (figNet.isFeasibleSubset_iff ..).mp (sched.feasible ⟨0, rfl⟩)
      have hsub : sched.subset ⟨0, rfl⟩ ⊆ {0, 1, 2} := figNet_servable_pat1 ▸ hV.2.1
      have hn12 : ¬(1 ∈ sched.subset ⟨0, rfl⟩ ∧ 2 ∈ sched.subset ⟨0, rfl⟩) := fun ⟨h1, h2⟩ ↦ by
        have := hV.2.2 h1 h2 rfl; omega
      have hzero : ∀ k ∉ sched.subset ⟨0, rfl⟩,
          scheduleRateVector figNet 1 figPat1 sched k = 0 := fun k hk ↦
        scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
          have hj0 : j = 0 := by fin_cases j <;> simp_all [figPat1]
          subst hj0; exact hk
      have hsum0 : ∑ k : Fin 6, c k * scheduleRateVector figNet 1 figPat1 sched k =
          ∑ k ∈ sched.subset ⟨0, rfl⟩, c k * scheduleRateVector figNet 1 figPat1 sched k :=
        (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simp [hzero k hk]).symm
      have hsum1 : ∑ k ∈ sched.subset ⟨0, rfl⟩, c k * scheduleRateVector figNet 1 figPat1 sched k =
          ∑ k ∈ sched.subset ⟨0, rfl⟩, c k * instantRate 3 1 (sched.subset ⟨0, rfl⟩).card :=
        Finset.sum_congr rfl fun k hk ↦
          congrArg (c k * ·) (scheduleRateVector_apply_of_mem (i := ⟨0, rfl⟩) hk)
      rw [hsum0, hsum1]
      by_cases h0 : (0 : Fin 6) ∈ sched.subset ⟨0, rfl⟩ <;>
        by_cases h1 : (1 : Fin 6) ∈ sched.subset ⟨0, rfl⟩ <;>
        by_cases h2 : (2 : Fin 6) ∈ sched.subset ⟨0, rfl⟩
      · exact absurd ⟨h1, h2⟩ hn12
      · rw [eq_pair_of_three₁₂ hsub h0 h1 h2]; norm_num [Finset.card_pair, hr2]; linarith
      · rw [eq_pair_of_three₁₃ hsub h0 h1 h2]; norm_num [Finset.card_pair, hr2]; linarith
      · rw [eq_singleton_of_three hsub h0 h1 h2]; norm_num [hr1]; linarith [hc 3, hc 4]
      · exact absurd ⟨h1, h2⟩ hn12
      · rw [eq_singleton_of_three₂ hsub h0 h1 h2]; norm_num [hr1]; exact h13
      · rw [eq_singleton_of_three₃ hsub h0 h1 h2]; norm_num [hr1]; exact h14
      · obtain ⟨k, hk⟩ := hV.1
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hk :
            k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact absurd hk h0
        · exact absurd hk h1
        · exact absurd hk h2
    · have hV := (figNet.isFeasibleSubset_iff ..).mp (sched.feasible ⟨1, rfl⟩)
      have hsub : sched.subset ⟨1, rfl⟩ ⊆ {2, 3, 4, 5} := figNet_servable_pat2 ▸ hV.2.1
      have hn45 : ¬(4 ∈ sched.subset ⟨1, rfl⟩ ∧ 5 ∈ sched.subset ⟨1, rfl⟩) := fun ⟨h4, h5⟩ ↦ by
        have := hV.2.2 h4 h5 rfl; omega
      have hzero : ∀ k ∉ sched.subset ⟨1, rfl⟩,
          scheduleRateVector figNet 1 figPat2 sched k = 0 := fun k hk ↦
        scheduleRateVector_apply_of_notMem fun ⟨j, hj⟩ ↦ by
          have hj1 : j = 1 := by fin_cases j <;> simp_all [figPat2]
          subst hj1; exact hk
      have hsum0 : ∑ k : Fin 6, c k * scheduleRateVector figNet 1 figPat2 sched k =
          ∑ k ∈ sched.subset ⟨1, rfl⟩, c k * scheduleRateVector figNet 1 figPat2 sched k :=
        (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simp [hzero k hk]).symm
      have hsum2 : ∑ k ∈ sched.subset ⟨1, rfl⟩, c k * scheduleRateVector figNet 1 figPat2 sched k =
          ∑ k ∈ sched.subset ⟨1, rfl⟩, c k * instantRate 3 1 (sched.subset ⟨1, rfl⟩).card :=
        Finset.sum_congr rfl fun k hk ↦
          congrArg (c k * ·) (scheduleRateVector_apply_of_mem (i := ⟨1, rfl⟩) hk)
      rw [hsum0, hsum2]
      rcases Nat.lt_or_ge (sched.subset ⟨1, rfl⟩).card 2 with hlt | hge
      · have hcard1 : (sched.subset ⟨1, rfl⟩).card = 1 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hV.1.card_pos
        obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
        rw [hk₀, Finset.card_singleton, hr1, Finset.sum_singleton]
        have hk0_mem : k₀ ∈ ({2, 3, 4, 5} : Finset (Fin 6)) :=
          hsub (hk₀ ▸ Finset.mem_singleton_self _)
        fin_cases k₀
        · simp at hk0_mem
        · simp at hk0_mem
        · change c 2 * (3 / 2) ≤ B; exact h14
        · change c 3 * (3 / 2) ≤ B; linarith [hc 0]
        · change c 4 * (3 / 2) ≤ B; linarith [hc 0]
        · change c 5 * (3 / 2) ≤ B; linarith [hc 0]
      · have hrate1 : instantRate 3 1 (sched.subset ⟨1, rfl⟩).card = 1 := by
          rw [instantRate_const_of_ge (by norm_num : 1 < 3) hge]; norm_num
        rw [hrate1]
        simp_rw [mul_one]
        by_cases h4 : (4 : Fin 6) ∈ sched.subset ⟨1, rfl⟩
        · have hsub4 : sched.subset ⟨1, rfl⟩ ⊆ {2, 3, 4} := fun k hk ↦ by
            rcases Finset.mem_insert.mp (hsub hk) with rfl | hk1; · simp
            rcases Finset.mem_insert.mp hk1 with rfl | hk2; · simp
            rcases Finset.mem_insert.mp hk2 with rfl | hk3; · simp
            exact absurd (Finset.mem_singleton.mp hk3 ▸ hk) fun h5 ↦ hn45 ⟨h4, h5⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub4 fun k _ _ ↦ hc k).trans
            (by norm_num [Finset.sum_insert]; linarith)
        · have hsub5 : sched.subset ⟨1, rfl⟩ ⊆ {2, 3, 5} := fun k hk ↦ by
            rcases Finset.mem_insert.mp (hsub hk) with rfl | hk1; · simp
            rcases Finset.mem_insert.mp hk1 with rfl | hk2; · simp
            rcases Finset.mem_insert.mp hk2 with rfl | hk3
            · exact absurd hk h4
            · simp [Finset.mem_singleton.mp hk3]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub5 fun k _ _ ↦ hc k).trans
            (by norm_num [Finset.sum_insert]; linarith)
    · have hV0 := (figNet.isFeasibleSubset_iff ..).mp (sched.feasible ⟨0, rfl⟩)
      have hV1 := (figNet.isFeasibleSubset_iff ..).mp (sched.feasible ⟨1, rfl⟩)
      have heq0 : sched.subset ⟨0, rfl⟩ = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨by
          obtain ⟨k, hk⟩ := hV0.1
          have := figNet_servable_pat3_0 ▸ hV0.2.1 hk
          rwa [← Finset.mem_singleton.mp this],
          fun k hk ↦ Finset.mem_singleton.mp (figNet_servable_pat3_0 ▸ hV0.2.1 hk)⟩
      have hsub1 : sched.subset ⟨1, rfl⟩ ⊆ {3, 4, 5} := figNet_servable_pat3_1 ▸ hV1.2.1
      have hn45 : ¬(4 ∈ sched.subset ⟨1, rfl⟩ ∧ 5 ∈ sched.subset ⟨1, rfl⟩) := fun ⟨h4, h5⟩ ↦ by
        have := hV1.2.2 h4 h5 rfl; omega
      have hr0 : scheduleRateVector figNet 1 figPat3 sched 0 = 3 / 2 := by
        rw [scheduleRateVector_apply_of_mem (i := ⟨0, rfl⟩) (by rw [heq0]; simp), heq0,
          Finset.card_singleton, hr1]
      have hk1_0 : (1 : Fin 6) ∉ sched.subset ⟨0, rfl⟩ := by rw [heq0]; decide
      have hk2_0 : (2 : Fin 6) ∉ sched.subset ⟨0, rfl⟩ := by rw [heq0]; decide
      have hk1_1 : (1 : Fin 6) ∉ sched.subset ⟨1, rfl⟩ := fun h ↦ by
        have hm := hsub1 h; simp at hm
      have hk2_1 : (2 : Fin 6) ∉ sched.subset ⟨1, rfl⟩ := fun h ↦ by
        have hm := hsub1 h; simp at hm
      have hr_1 : scheduleRateVector figNet 1 figPat3 sched 1 = 0 :=
        scheduleRateVector_apply_of_notMem (figPat3_sub_notMem hk1_0 hk1_1)
      have hr_2 : scheduleRateVector figNet 1 figPat3 sched 2 = 0 :=
        scheduleRateVector_apply_of_notMem (figPat3_sub_notMem hk2_0 hk2_1)
      have hpat3 : ∀ (k : Fin 6), k ∈ ({3, 4, 5} : Finset (Fin 6)) →
          scheduleRateVector figNet 1 figPat3 sched k =
            if k ∈ sched.subset ⟨1, rfl⟩ then instantRate 3 1 (sched.subset ⟨1, rfl⟩).card
            else 0 := fun k hk ↦ by
        split_ifs with hmem
        · exact scheduleRateVector_apply_of_mem (i := ⟨1, rfl⟩) hmem
        · refine scheduleRateVector_apply_of_notMem (figPat3_sub_notMem ?_ hmem)
          rw [heq0, Finset.mem_singleton]
          rintro rfl; simp at hk
      rw [Fin.sum_univ_six, hr0, hr_1, hr_2, mul_zero, mul_zero, add_zero, add_zero,
        hpat3 3 (by simp), hpat3 4 (by simp), hpat3 5 (by simp)]
      by_cases h3 : (3 : Fin 6) ∈ sched.subset ⟨1, rfl⟩ <;>
        by_cases h4 : (4 : Fin 6) ∈ sched.subset ⟨1, rfl⟩ <;>
        by_cases h5 : (5 : Fin 6) ∈ sched.subset ⟨1, rfl⟩
      · exact absurd ⟨h4, h5⟩ hn45
      · rw [eq_pair_of_three₁₂ hsub1 h3 h4 h5]; simp [hr2]; linarith
      · rw [eq_pair_of_three₁₃ hsub1 h3 h4 h5]; simp [hr2]; linarith
      · rw [eq_singleton_of_three hsub1 h3 h4 h5]; simp [hr1]; linarith
      · exact absurd ⟨h4, h5⟩ hn45
      · rw [eq_singleton_of_three₂ hsub1 h3 h4 h5]; simp [hr1]; linarith
      · rw [eq_singleton_of_three₃ hsub1 h3 h4 h5]; simp [hr1]; linarith
      · obtain ⟨k, hk⟩ := hV1.1
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub1 hk :
            k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl
        · exact absurd hk h3
        · exact absurd hk h4
        · exact absurd hk h5
  · change ∑ k : Fin 6, c k * x k ≤ B at hx
    change ∑ k : Fin 6, c k * y k ≤ B at hy
    change ∑ k : Fin 6, c k * (a • x + b • y) k ≤ B
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hmul : ∀ (s : ℝ) (z : Fin 6 → ℝ),
        (∑ k : Fin 6, c k * (s * z k)) = s * ∑ k : Fin 6, c k * z k :=
      fun s z ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul a x, hmul b y]
    nlinarith [hx, hy, ha, hb, hab]

/-- Table I exact proportional-fairness optimum on `figNet` (`main.tex:1017-1042`):
the unique PF maximizer in `goodputRegion figNet 1 ∩ {r | ∀ k, 0 < r k}` is
`(5/8, 1/4, 5/12, 5/6, 5/12, 5/12)`, realized with weights `(1/6, 5/24, 5/24, 5/24, 5/24)`. -/
theorem figNet_pf_optimal :
    let rPF : Fin 6 → ℝ := ![5 / 8, 1 / 4, 5 / 12, 5 / 6, 5 / 12, 5 / 12]
    rPF ∈ goodputRegion figNet 1 ∩ {r | ∀ k, 0 < r k} ∧
    IsMaxOn pfUtility (goodputRegion figNet 1 ∩ {r | ∀ k, 0 < r k}) rPF ∧
    ∀ r, r ∈ goodputRegion figNet 1 ∩ {r | ∀ k, 0 < r k} →
      IsMaxOn pfUtility (goodputRegion figNet 1 ∩ {r | ∀ k, 0 < r k}) r → r = rPF := by
  classical
  have h13 : figNet.IsFeasibleSubset figPat1.isActive 0 {1} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat1]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h21 : figNet.IsFeasibleSubset figPat2.isActive 1 {2, 3, 4} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat2]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h22 : figNet.IsFeasibleSubset figPat2.isActive 1 {2, 3, 5} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat2]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h31 : figNet.IsFeasibleSubset figPat3.isActive 1 {3, 4} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat3_1]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h32 : figNet.IsFeasibleSubset figPat3.isActive 1 {3, 5} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat3_1]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  let s13 := figNet_mkSched1 {1} h13
  let s21 := figNet_mkSched2 {2, 3, 4} h21
  let s22 := figNet_mkSched2 {2, 3, 5} h22
  let s31 := figNet_mkSched3 {3, 4} h31
  let s32 := figNet_mkSched3 {3, 5} h32
  have hr1 : instantRate 3 1 1 = 3 / 2 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hr2 : instantRate 3 1 2 = 1 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hr3 : instantRate 3 1 3 = 1 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hv13 : scheduleRateVector figNet 1 figPat1 s13 = ![0, 3 / 2, 0, 0, 0, 0] := by
    rw [hv_mkSched1, show ({1} : Finset (Fin 6)).card = 1 by decide, hr1]
    ext k; fin_cases k <;> simp
  have hv21 : scheduleRateVector figNet 1 figPat2 s21 = ![0, 0, 1, 1, 1, 0] := by
    rw [hv_mkSched2, show ({2, 3, 4} : Finset (Fin 6)).card = 3 by decide, hr3]
    ext k; fin_cases k <;> simp
  have hv22 : scheduleRateVector figNet 1 figPat2 s22 = ![0, 0, 1, 1, 0, 1] := by
    rw [hv_mkSched2, show ({2, 3, 5} : Finset (Fin 6)).card = 3 by decide, hr3]
    ext k; fin_cases k <;> simp
  have hv31 : scheduleRateVector figNet 1 figPat3 s31 = ![3 / 2, 0, 0, 1, 1, 0] := by
    rw [hv_mkSched3, show ({3, 4} : Finset (Fin 6)).card = 2 by decide, hr1, hr2]
    ext k; fin_cases k <;> simp
  have hv32 : scheduleRateVector figNet 1 figPat3 s32 = ![3 / 2, 0, 0, 1, 0, 1] := by
    rw [hv_mkSched3, show ({3, 5} : Finset (Fin 6)).card = 2 by decide, hr1, hr2]
    ext k; fin_cases k <;> simp
  let rPF : Fin 6 → ℝ := ![5 / 8, 1 / 4, 5 / 12, 5 / 6, 5 / 12, 5 / 12]
  have hrPF_hull : rPF ∈ goodputRegion figNet 1 := by
    let w : Fin 5 → ℝ := ![1 / 6, 5 / 24, 5 / 24, 5 / 24, 5 / 24]
    let z : Fin 5 → (Fin 6 → ℝ) := ![scheduleRateVector figNet 1 figPat1 s13,
      scheduleRateVector figNet 1 figPat2 s21, scheduleRateVector figNet 1 figPat2 s22,
      scheduleRateVector figNet 1 figPat3 s31, scheduleRateVector figNet 1 figPat3 s32]
    have hsum : rPF = ∑ j : Fin 5, w j • z j := by
      ext k
      rw [Finset.sum_apply, Fin.sum_univ_five]
      simp only [z, Pi.smul_apply, smul_eq_mul, hv13, hv21, hv22, hv31, hv32]
      fin_cases k <;> norm_num [rPF, w]
    rw [hsum]
    refine (convex_goodputRegion figNet 1).sum_mem (fun j _ ↦ by fin_cases j <;> norm_num [w])
      (by simp [w, Fin.sum_univ_five]; norm_num) fun j _ ↦ ?_
    rw [goodputRegion_def]
    refine subset_convexHull ℝ _ ?_
    fin_cases j <;> exact mem_allInstantRateVectors_iff.mpr ⟨_, _, rfl⟩
  have hrPF_pos : ∀ k, 0 < rPF k := fun k ↦ by fin_cases k <;> norm_num [rPF]
  have hmem : rPF ∈ goodputRegion figNet 1 ∩ {r | ∀ k, 0 < r k} := ⟨hrPF_hull, hrPF_pos⟩
  have hmax : IsMaxOn pfUtility (goodputRegion figNet 1 ∩ {r | ∀ k, 0 < r k}) rPF := by
    intro r ⟨hr_hull, hr_pos⟩
    let c : Fin 6 → ℝ := ![8 / 5, 4, 12 / 5, 6 / 5, 12 / 5, 12 / 5]
    have hlin := figNet_linear_bound c (fun k ↦ by fin_cases k <;> norm_num [c]) 6
      (by norm_num [c]) (by norm_num [c]) (by norm_num [c]) (by norm_num [c]) (by norm_num [c])
      (by norm_num [c]) (by norm_num [c]) (by norm_num [c]) (by norm_num [c]) (by norm_num [c])
      (by norm_num [c]) hr_hull
    have hlog : ∀ k : Fin 6, Real.log (r k) - Real.log (rPF k) ≤ c k * r k - 1 := fun k ↦ by
      have hdiv := (Real.log_div (hr_pos k).ne' (hrPF_pos k).ne').symm ▸
        Real.log_le_sub_one_of_pos (div_pos (hr_pos k) (hrPF_pos k))
      have hck : r k / rPF k = c k * r k := by fin_cases k <;> norm_num [rPF, c] <;> ring
      linarith
    have hdiff : pfUtility r - pfUtility rPF ≤ (∑ k : Fin 6, c k * r k) - 6 := by
      rw [pfUtility_def, pfUtility_def, ← Finset.sum_sub_distrib]
      exact (Finset.sum_le_sum fun k _ ↦ hlog k).trans_eq (by simp [Finset.sum_sub_distrib])
    exact sub_nonpos.mp (hdiff.trans (sub_nonpos.mpr hlin))
  exact ⟨hmem, hmax, fun r hr hrmax ↦ unique_isMaxOn_pf hr hmem hrmax hmax⟩

/-- Table I exact hard-fairness optimum on `figNet` (`main.tex:1044-1068`): all users receive
goodput `3 / 7 ≈ 0.43`, maximizing `hfUtility`. -/
theorem figNet_hf_optimal :
    let rHF : Fin 6 → ℝ := fun _ ↦ 3 / 7
    rHF ∈ goodputRegion figNet 1 ∧
    IsMaxOn (hfUtility (by norm_num : 0 < 6)) (goodputRegion figNet 1) rHF ∧
    sSup (hfUtility (by norm_num : 0 < 6) '' goodputRegion figNet 1) = 3 / 7 := by
  classical
  have h13 : figNet.IsFeasibleSubset figPat1.isActive 0 {1} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat1]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h21 : figNet.IsFeasibleSubset figPat2.isActive 1 {2, 3, 4} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat2]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h22 : figNet.IsFeasibleSubset figPat2.isActive 1 {2, 3, 5} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat2]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h34 : figNet.IsFeasibleSubset figPat3.isActive 1 {4} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat3_1]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  have h35 : figNet.IsFeasibleSubset figPat3.isActive 1 {5} :=
    (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat3_1]; decide,
      figNet_injOn_of_disj (by decide) (by decide) (by decide)⟩
  let s13 := figNet_mkSched1 {1} h13
  let s21 := figNet_mkSched2 {2, 3, 4} h21
  let s22 := figNet_mkSched2 {2, 3, 5} h22
  let s34 := figNet_mkSched3 {4} h34
  let s35 := figNet_mkSched3 {5} h35
  have hr1 : instantRate 3 1 1 = 3 / 2 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hr3 : instantRate 3 1 3 = 1 := by
    rw [instantRate_def, transmissionSlots_def]; norm_num [Nat.choose]
  have hv13 : scheduleRateVector figNet 1 figPat1 s13 = ![0, 3 / 2, 0, 0, 0, 0] := by
    rw [hv_mkSched1, show ({1} : Finset (Fin 6)).card = 1 by decide, hr1]
    ext k; fin_cases k <;> simp
  have hv21 : scheduleRateVector figNet 1 figPat2 s21 = ![0, 0, 1, 1, 1, 0] := by
    rw [hv_mkSched2, show ({2, 3, 4} : Finset (Fin 6)).card = 3 by decide, hr3]
    ext k; fin_cases k <;> simp
  have hv22 : scheduleRateVector figNet 1 figPat2 s22 = ![0, 0, 1, 1, 0, 1] := by
    rw [hv_mkSched2, show ({2, 3, 5} : Finset (Fin 6)).card = 3 by decide, hr3]
    ext k; fin_cases k <;> simp
  have hv34 : scheduleRateVector figNet 1 figPat3 s34 = ![3 / 2, 0, 0, 0, 3 / 2, 0] := by
    rw [hv_mkSched3, show ({4} : Finset (Fin 6)).card = 1 by decide, hr1]
    ext k; fin_cases k <;> simp
  have hv35 : scheduleRateVector figNet 1 figPat3 s35 = ![3 / 2, 0, 0, 0, 0, 3 / 2] := by
    rw [hv_mkSched3, show ({5} : Finset (Fin 6)).card = 1 by decide, hr1]
    ext k; fin_cases k <;> simp
  let rHF : Fin 6 → ℝ := fun _ ↦ 3 / 7
  have hrHF_hull : rHF ∈ goodputRegion figNet 1 := by
    let w : Fin 5 → ℝ := ![2 / 7, 3 / 14, 3 / 14, 1 / 7, 1 / 7]
    let z : Fin 5 → (Fin 6 → ℝ) := ![scheduleRateVector figNet 1 figPat1 s13,
      scheduleRateVector figNet 1 figPat2 s21, scheduleRateVector figNet 1 figPat2 s22,
      scheduleRateVector figNet 1 figPat3 s34, scheduleRateVector figNet 1 figPat3 s35]
    have hsum : rHF = ∑ j : Fin 5, w j • z j := by
      ext k
      rw [Finset.sum_apply, Fin.sum_univ_five]
      simp only [z, Pi.smul_apply, smul_eq_mul, hv13, hv21, hv22, hv34, hv35]
      fin_cases k <;> norm_num [rHF, w]
    rw [hsum]
    refine (convex_goodputRegion figNet 1).sum_mem (fun j _ ↦ by fin_cases j <;> norm_num [w])
      (by simp [w, Fin.sum_univ_five]; norm_num) fun j _ ↦ ?_
    rw [goodputRegion_def]
    refine subset_convexHull ℝ _ ?_
    fin_cases j <;> exact mem_allInstantRateVectors_iff.mpr ⟨_, _, rfl⟩
  have hval : hfUtility (by norm_num : 0 < 6) rHF = 3 / 7 :=
    le_antisymm (hfUtility_le _ _ 0) ((le_hfUtility_iff _).mpr fun _ ↦ le_rfl)
  have hmax : IsMaxOn (hfUtility (by norm_num : 0 < 6)) (goodputRegion figNet 1) rHF := by
    intro r hr_hull
    let w : Fin 6 → ℝ := ![1 / 7, 2 / 7, 2 / 7, 0, 1 / 7, 1 / 7]
    have hlin := figNet_linear_bound w (fun k ↦ by fin_cases k <;> norm_num [w]) (3 / 7)
      (by norm_num [w]) (by norm_num [w]) (by norm_num [w]) (by norm_num [w]) (by norm_num [w])
      (by norm_num [w]) (by norm_num [w]) (by norm_num [w]) (by norm_num [w]) (by norm_num [w])
      (by norm_num [w]) hr_hull
    have hmin_le : hfUtility (by norm_num : 0 < 6) r ≤ ∑ k : Fin 6, w k * r k := by
      have hw1 : ∑ k : Fin 6, w k = 1 := by rw [Fin.sum_univ_six]; norm_num [w]
      have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
        mul_le_mul_of_nonneg_left (hfUtility_le (by norm_num : 0 < 6) r k)
          (show 0 ≤ w k by fin_cases k <;> norm_num [w])
      rw [← Finset.sum_mul, hw1, one_mul] at hle
      exact hle
    exact hmin_le.trans (hlin.trans_eq hval.symm)
  refine ⟨hrHF_hull, hmax, IsGreatest.csSup_eq ⟨⟨rHF, hrHF_hull, hval⟩, ?_⟩⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (hmax hr).trans_eq hval

/-- Joint non-vacuity sanity check: `figNet` simultaneously satisfies all hypotheses of the
main theorems (goodput region existence, quotient reduction, DPP convergence, exact WSRM, and
VQH feasibility). -/
theorem figNet_joint_nonvacuity :
    (allInstantRateVectors figNet 1).Nonempty ∧
    (∃ r₀ ∈ goodputRegion figNet 1, ∀ k, 0 < r₀ k) ∧
    (∃ (i : Fin 2) (k : Fin 6), dist (figNet.apPos i) (figNet.userPos k) ≤ figNet.rTrans) ∧
    (1 : ℕ) < 3 ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      pfUtility ((1 / (T : ℝ)) • ∑ s : Fin T,
        (pfDPPTrajectory figNet 1 10 (by norm_num : (0 : ℝ) < 10) (by decide)
          ⟨0, 0, (figNet_le_rTrans_iff 0 0).mpr (.inl ⟨rfl, by simp⟩)⟩ 0 fun _ ↦ le_rfl).R s) ≥
      pfUtility ![5 / 8, 1 / 4, 5 / 12, 5 / 6, 5 / 12, 5 / 12] - (6 * (3 : ℝ) ^ 2) / 10 - ε) ∧
    (vqhRun figNet 1 (fun _ ↦ 1) (fun s hs ↦ hs.choose) [0, 1, 2, 3, 4, 5]).active.Nonempty := by
  have hreach : ∃ (i : Fin 2) (k : Fin 6),
      dist (figNet.apPos i) (figNet.userPos k) ≤ figNet.rTrans :=
    ⟨0, 0, (figNet_le_rTrans_iff 0 0).mpr (.inl ⟨rfl, by simp⟩)⟩
  obtain ⟨rPF_mem, _, _⟩ := figNet_pf_optimal
  refine ⟨⟨_, mem_allInstantRateVectors_iff.mpr ⟨figPat1, figNet_mkSched1 {0} (by
    exact (figNet.isFeasibleSubset_iff ..).mpr ⟨by simp, by rw [figNet_servable_pat1]; decide,
      fun _ _ _ _ _ ↦ by simp_all⟩), rfl⟩⟩,
    ⟨_, rPF_mem.1, rPF_mem.2⟩, hreach, by decide, fun ε hε ↦ ?_, ?_⟩
  · have hrPF_range : ![5 / 8, 1 / 4, 5 / 12, 5 / 6, 5 / 12, 5 / 12] ∈
        convexHull ℝ (Set.range (fun x : Σ p : ActivationPattern 2, PatternSchedule figNet p ↦
          scheduleRateVector figNet 1 x.1 x.2)) := by
      simpa [goodputRegion_def, allInstantRateVectors_def] using rPF_mem.1
    have hrPF_adm : ![5 / 8, 1 / 4, 5 / 12, 5 / 6, 5 / 12, 5 / 12] ∈
        pfAdmissibleSet 6 (Nat.choose 3 1 : ℝ) := by
      rw [pfAdmissibleSet_def]
      exact fun k ↦ ⟨rPF_mem.2 k,
        (mem_goodputRegion_nonneg_and_le (by decide : 1 < 3) rPF_mem.1 k).2⟩
    obtain ⟨T₀, hT₀, hbd⟩ := dpp_pf_asymptotic_bound
      (pfDPPTrajectory figNet 1 10 (by norm_num) (by decide) hreach 0 fun _ ↦ le_rfl)
      (by norm_num : (0 : ℝ) < 10) hε
      (pfDPPTrajectory_A figNet 1 10 (by norm_num) (by decide) hreach 0 fun _ ↦ le_rfl)
      hrPF_range hrPF_adm
    refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
    simpa [Nat.choose_one_right] using (hbd T hT).2
  · exact vqhRun_active_nonempty figNet 1 (fun _ ↦ 1) (fun s hs ↦ hs.choose)
      ⟨0, by simp, 0, (figNet_le_rTrans_iff 0 0).mpr (.inl ⟨rfl, by simp⟩)⟩

end Papers.arxiv_2603_28372
