module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Eric Shellef, "The Pile
   Process on a Cycle", arXiv:2606.08581, https://arxiv.org/abs/2606.08581v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_08581/README.md.
-/

public import Papers.arxiv_2606_08581.HoleDrift

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Level Potential Accounting and the Drift Lemma

Formalizes the high-level potential accounting and the full one-step Drift Lemma
(`\label{lem:drift}`, lines 333–448 of *The Pile Process on a Cycle*) under standard Lean axioms:

* `deltaHigh_weighted_sum_ge`: whenever `IsValidPileState n η` and `1 < holeCount η`, the weighted
  sum of `Δ_high(x, y)` over all transition atoms `(x, y)` is at least `(1 / 6)` times the total
  weight of free vertices of height at least `2`.
* `drift_lemma`: whenever `IsValidPileState n η` and `1 < holeCount η`, the conditional expected
  potential drift satisfies `1 / 6 ≤ expectedDeltaG n η`.
* `integral_potentialG_step_sub_ge`: Bochner integral form
  `1 / 6 ≤ (∫ η', potentialG n η' ∂(cyclePileKernel n η)) - potentialG n η`.

## Main declarations

* `Papers.arxiv_2606_08581.deltaHigh_weighted_sum_ge`: high-level potential drift bound.
* `Papers.arxiv_2606_08581.drift_lemma`: full Drift Lemma.
* `Papers.arxiv_2606_08581.integral_potentialG_step_sub_ge`: Markov-kernel integral drift bound.

## Source correspondence

* `\label{lem:drift}` (lines 333–448) in `Pile2.tex`
  (`arXiv:2606.08581`).

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Multiset ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2606_08581

section HighLevelAccounting

private lemma three_le_of_isValid_one_lt_holeCount {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) : 3 ≤ n := by
  have hc : holeCount η ≤ n := by
    rw [holeCount_def]; exact le_trans (Finset.card_filter_le _ _) (by simp)
  by_contra hlt; have hn2 : n = 2 := by omega
  subst hn2
  have hfilt : (Finset.univ.filter fun v : Fin 2 ↦ η v = 0) = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [← holeCount_def, Fintype.card_fin]; omega
  have hzero : ∀ v : Fin 2, η v = 0 := fun v ↦ by
    have hv := Finset.mem_univ v; rw [← hfilt, Finset.mem_filter] at hv; exact hv.2
  have htot := ((isValidPileState_def 2 η).mp hvalid).1
  rw [totalParticles_def] at htot; simp [hzero] at htot

private def cutPt {n : ℕ} (h₀ : Fin n) (k : ℕ) (hk : k < n) : Fin n := h₀ + ⟨k, hk⟩

private lemma cutCoord_cutPt {n : ℕ} [NeZero n] (h₀ : Fin n) (k : ℕ) (hk : k < n) :
    cutCoord n h₀ (cutPt h₀ k hk) = k := by
  rw [cutCoord_def]; dsimp only [cutPt]; rw [add_sub_cancel_left]

private lemma cutCoord_injective {n : ℕ} [NeZero n] (h₀ : Fin n) :
    Function.Injective (cutCoord n h₀) := by
  intro a b hab; rw [cutCoord_def, cutCoord_def] at hab; exact sub_left_inj.mp (Fin.ext hab)

private lemma cutPt_cutCoord {n : ℕ} [NeZero n] (h₀ v : Fin n) :
    cutPt h₀ (cutCoord n h₀ v) (cutCoord_lt n h₀ v) = v :=
  cutCoord_injective h₀ (cutCoord_cutPt h₀ (cutCoord n h₀ v) (cutCoord_lt n h₀ v))

private lemma adj_cutPt_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h₀ : Fin n) (k : ℕ)
    (hk1 : k + 1 < n) :
    (SimpleGraph.cycleGraph n).Adj (cutPt h₀ k (by omega)) (cutPt h₀ (k + 1) hk1) := by
  have hn1 : 1 < n := by omega
  rw [SimpleGraph.cycleGraph_adj']; right
  have hstep : cutPt h₀ k (by omega) + ⟨1, hn1⟩ = cutPt h₀ (k + 1) hk1 := by
    dsimp only [cutPt]; rw [add_assoc]; congr 1; ext; rw [Fin.val_add]; exact Nat.mod_eq_of_lt hk1
  rw [← hstep, add_sub_cancel_left]

private def leftNb {n : ℕ} (h₀ : Fin n) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n - 1) :
    Fin n := cutPt h₀ (p - 1) (by omega)

private def rightNb {n : ℕ} (h₀ : Fin n) (p : ℕ) : Fin n :=
  if h : p + 1 < n then cutPt h₀ (p + 1) h else h₀

private lemma adj_leftNb {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h₀ : Fin n) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - 1) :
    (SimpleGraph.cycleGraph n).Adj (cutPt h₀ p (by omega)) (leftNb h₀ p hp1 hpn) := by
  have hstep := adj_cutPt_step hn h₀ (p - 1) (by omega)
  have heq : cutPt h₀ (p - 1 + 1) (by omega) = cutPt h₀ p (by omega) := by
    dsimp only [cutPt]; congr 1; ext; dsimp only; omega
  rw [heq] at hstep; exact hstep.symm

private lemma adj_rightNb {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h₀ : Fin n) (p : ℕ) (hpn : p ≤ n - 1) :
    (SimpleGraph.cycleGraph n).Adj (cutPt h₀ p (by omega)) (rightNb h₀ p) := by
  dsimp only [rightNb]; split_ifs with hlt
  · exact adj_cutPt_step hn h₀ p hlt
  · have hn1 : 1 < n := by omega
    rw [SimpleGraph.cycleGraph_adj']; right
    have hstep : cutPt h₀ p (by omega) + ⟨1, hn1⟩ = h₀ := by
      dsimp only [cutPt]; rw [add_assoc]
      have h0 : (⟨p, by omega⟩ : Fin n) + ⟨1, hn1⟩ = 0 := by
        ext; rw [Fin.val_add, (by omega : p + 1 = n), Nat.mod_self]; rfl
      rw [h0, add_zero]
    exact congrArg Fin.val (sub_eq_of_eq_add (hstep.symm.trans (add_comm _ _)))

private lemma leftNb_ne_rightNb {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h₀ : Fin n) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - 1) : leftNb h₀ p hp1 hpn ≠ rightNb h₀ p := by
  intro h; have hc := congrArg (cutCoord n h₀) h; dsimp only [leftNb, rightNb] at hc
  split_ifs at hc with hlt
  exacts [by rw [cutCoord_cutPt, cutCoord_cutPt] at hc; omega,
    by rw [cutCoord_cutPt, cutCoord_self] at hc; omega]

private lemma adj_cutPt_cases {n : ℕ} [NeZero n] (hn : 3 ≤ n) (h₀ : Fin n) (p : ℕ) (hp1 : 1 ≤ p)
    (hpn : p ≤ n - 1) {y : Fin n}
    (hadj : (SimpleGraph.cycleGraph n).Adj (cutPt h₀ p (by omega)) y) :
    y = leftNb h₀ p hp1 hpn ∨ y = rightNb h₀ p := by
  have hn1 : 1 < n := by omega
  rcases SimpleGraph.cycleGraph_adj'.mp hadj with h1 | h2
  · left; have hy_eq : y = cutPt h₀ p (by omega) - ⟨1, hn1⟩ := by
      rw [← (Fin.ext h1 : cutPt h₀ p (by omega) - y = ⟨1, hn1⟩), sub_sub_cancel]
    rw [hy_eq]; dsimp only [leftNb, cutPt]; rw [add_sub_assoc]
    congr 1; ext; rw [Fin.coe_sub_iff_le.mpr hp1]
  · right; have hy_eq : y = cutPt h₀ p (by omega) + ⟨1, hn1⟩ :=
      (eq_add_of_sub_eq (Fin.ext h2)).trans (add_comm _ _)
    dsimp only [rightNb, cutPt] at hy_eq ⊢; split_ifs with hlt
    · rw [hy_eq, add_assoc]; congr 1; ext; rw [Fin.val_add]; exact Nat.mod_eq_of_lt hlt
    · rw [hy_eq, add_assoc]
      have h0 : (⟨p, by omega⟩ : Fin n) + ⟨1, hn1⟩ = 0 := by
        ext; rw [Fin.val_add, (by omega : p + 1 = n), Nat.mod_self]; rfl
      rw [h0, add_zero]

private def levelCoordSet {n : ℕ} (h₀ : Fin n) (H : ℕ) (η : Fin n → ℕ) : Finset ℕ :=
  (levelSet H η).image (cutCoord n h₀)

private lemma mem_levelCoordSet_iff {n : ℕ} [NeZero n] (h₀ : Fin n) {H : ℕ} {η : Fin n → ℕ}
    {k : ℕ} (hk : k < n) : k ∈ levelCoordSet h₀ H η ↔ H ≤ η (cutPt h₀ k hk) := by
  simp only [levelCoordSet, Finset.mem_image, mem_levelSet]
  refine ⟨?_, fun h ↦ ⟨cutPt h₀ k hk, h, cutCoord_cutPt h₀ k hk⟩⟩
  rintro ⟨v, hv, rfl⟩; rwa [cutPt_cutCoord]

private lemma levelCoordSet_bounds {n : ℕ} [NeZero n] {η : Fin n → ℕ} {h₀ : Fin n}
    (hh₀ : η h₀ = 0) {H : ℕ} (hH : 2 ≤ H) {p : ℕ} (hp : p ∈ levelCoordSet h₀ H η) :
    1 ≤ p ∧ p ≤ n - 1 := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
  have hvH : H ≤ η v := mem_levelSet.mp hv; have hlt := cutCoord_lt n h₀ v
  have hne0 : cutCoord n h₀ v ≠ 0 := fun h0 ↦ by
    rw [cutCoord_injective h₀ (h0.trans (cutCoord_self n h₀).symm)] at hvH; omega
  omega

private lemma le_eta_leftNb_iff {n : ℕ} [NeZero n] {η : Fin n → ℕ} {h₀ : Fin n}
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n - 1) (H : ℕ) :
    H ≤ η (leftNb h₀ p hp1 hpn) ↔ p - 1 ∈ levelCoordSet h₀ H η := by
  dsimp only [leftNb]; exact (mem_levelCoordSet_iff h₀ (by omega)).symm

private lemma le_eta_rightNb_iff {n : ℕ} [NeZero n] {η : Fin n → ℕ} {h₀ : Fin n}
    (hh₀ : η h₀ = 0) {H : ℕ} (hH : 2 ≤ H) (p : ℕ) :
    H ≤ η (rightNb h₀ p) ↔ p + 1 ∈ levelCoordSet h₀ H η := by
  dsimp only [rightNb]; split_ifs with hlt
  · exact (mem_levelCoordSet_iff h₀ hlt).symm
  · exact ⟨fun h ↦ by rw [hh₀] at h; omega, fun h ↦ by
      have := levelCoordSet_bounds hh₀ hH h; omega⟩

private lemma minNeighbors_eq_singleton_of_lt_ge {n : ℕ} {η : Fin n → ℕ} {H : ℕ}
    {x nb₁ nb₂ : Fin n} (hHx : H ≤ η x)
    (hcases : ∀ y, (SimpleGraph.cycleGraph n).Adj x y → y = nb₁ ∨ y = nb₂)
    (hadj₁ : (SimpleGraph.cycleGraph n).Adj x nb₁) (hlt₁ : η nb₁ < H) (hge₂ : H ≤ η nb₂) :
    x ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧
      minNeighbors (SimpleGraph.cycleGraph n) η x = {nb₁} := by
  refine ⟨(mem_freeVertices _).mpr ⟨nb₁, hadj₁, by omega⟩, ?_⟩
  ext y; simp only [mem_minNeighbors, Finset.mem_singleton]
  refine ⟨fun ⟨hadj, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨hadj₁, fun z hz ↦ ?_⟩⟩
  · rcases hcases y hadj with rfl | rfl
    · rfl
    · have := hmin nb₁ hadj₁; omega
  · rcases hcases z hz with rfl | rfl <;> omega

private lemma minNeighbors_eq_singleton_left {n : ℕ} [NeZero n] (hn : 3 ≤ n) {η : Fin n → ℕ}
    {h₀ : Fin n} {H : ℕ} (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n - 1) (hp1n : p + 1 < n)
    (hpS : p ∈ levelCoordSet h₀ H η) (hl : p - 1 ∉ levelCoordSet h₀ H η)
    (hr : p + 1 ∈ levelCoordSet h₀ H η) :
    cutPt h₀ p (by omega) ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧
      minNeighbors (SimpleGraph.cycleGraph n) η (cutPt h₀ p (by omega)) =
        {leftNb h₀ p hp1 hpn} :=
  minNeighbors_eq_singleton_of_lt_ge ((mem_levelCoordSet_iff h₀ (by omega)).mp hpS)
    (fun _ h ↦ adj_cutPt_cases hn h₀ p hp1 hpn h) (adj_leftNb hn h₀ p hp1 hpn)
    (by have := (le_eta_leftNb_iff p hp1 hpn H).not.mpr hl; omega)
    (by dsimp only [rightNb]; split_ifs; exact (mem_levelCoordSet_iff h₀ hp1n).mp hr)

private lemma minNeighbors_eq_singleton_right {n : ℕ} [NeZero n] (hn : 3 ≤ n) {η : Fin n → ℕ}
    {h₀ : Fin n} (hh₀ : η h₀ = 0) {H : ℕ} (hH : 2 ≤ H) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n - 1)
    (hpS : p ∈ levelCoordSet h₀ H η) (hl : p - 1 ∈ levelCoordSet h₀ H η)
    (hr : p + 1 ∉ levelCoordSet h₀ H η) :
    cutPt h₀ p (by omega) ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧
      minNeighbors (SimpleGraph.cycleGraph n) η (cutPt h₀ p (by omega)) =
        {rightNb h₀ p} :=
  minNeighbors_eq_singleton_of_lt_ge ((mem_levelCoordSet_iff h₀ (by omega)).mp hpS)
    (fun _ h ↦ (adj_cutPt_cases hn h₀ p hp1 hpn h).symm) (adj_rightNb hn h₀ p hpn)
    (by have := (le_eta_rightNb_iff hh₀ hH p).not.mpr hr; omega)
    ((le_eta_leftNb_iff p hp1 hpn H).mpr hl)

private def IsMaxInterval (S : Finset ℕ) (ℓ r : ℕ) : Prop :=
  ℓ ≤ r ∧ Finset.Icc ℓ r ⊆ S ∧ ℓ - 1 ∉ S ∧ r + 1 ∉ S

private lemma exists_left_endpoint {S : Finset ℕ} (hpos : ∀ q ∈ S, 1 ≤ q) :
    ∀ p ∈ S, ∃ ℓ ≤ p, Finset.Icc ℓ p ⊆ S ∧ ℓ - 1 ∉ S := by
  intro p; induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp; by_cases hpred : p - 1 ∈ S
    · have hp1 : 1 ≤ p := hpos p hp; obtain ⟨ℓ, hℓp, hsub, hnot⟩ := ih (p - 1) (by omega) hpred
      exact ⟨ℓ, by omega, fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx
        by_cases hxp : x = p; exacts [hxp ▸ hp, hsub (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)], hnot⟩
    · exact ⟨p, le_rfl, fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx; rwa [(by omega : x = p)], hpred⟩

private lemma exists_right_endpoint {S : Finset ℕ} {bound : ℕ} (hb : ∀ q ∈ S, q ≤ bound)
    {ℓ p : ℕ} (hℓp : ℓ ≤ p) (hsub : Finset.Icc ℓ p ⊆ S) :
    ∃ r, p ≤ r ∧ Finset.Icc ℓ r ⊆ S ∧ r + 1 ∉ S := by
  suffices h : ∀ d p, ℓ ≤ p → Finset.Icc ℓ p ⊆ S → bound - p ≤ d →
      ∃ r, p ≤ r ∧ Finset.Icc ℓ r ⊆ S ∧ r + 1 ∉ S from h (bound - p) p hℓp hsub le_rfl
  intro d; induction d with
  | zero => exact fun p _ hsub hd ↦ ⟨p, le_rfl, hsub, fun hs ↦ by have := hb (p + 1) hs; omega⟩
  | succ d ih =>
    intro p hℓp hsub hd; by_cases hsucc : p + 1 ∈ S
    · obtain ⟨r, hpr, hsubr, hnot⟩ := ih (p + 1) (by omega) (fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx
        by_cases hxp : x = p + 1; exacts [hxp ▸ hsucc, hsub (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)])
        (by omega)
      exact ⟨r, by omega, hsubr, hnot⟩
    · exact ⟨p, le_rfl, hsub, hsucc⟩

private lemma exists_isMaxInterval {S : Finset ℕ} (hpos : ∀ q ∈ S, 1 ≤ q)
    {bound : ℕ} (hb : ∀ q ∈ S, q ≤ bound) {p : ℕ} (hp : p ∈ S) :
    ∃ ℓ r, IsMaxInterval S ℓ r ∧ p ∈ Finset.Icc ℓ r := by
  obtain ⟨ℓ, hℓp, hsub1, hnotL⟩ := exists_left_endpoint hpos p hp
  obtain ⟨r, hpr, hsub2, hnotR⟩ := exists_right_endpoint hb hℓp hsub1
  exact ⟨ℓ, r, ⟨by omega, hsub2, hnotL, hnotR⟩, Finset.mem_Icc.mpr ⟨hℓp, hpr⟩⟩

private lemma isMaxInterval_unique {S : Finset ℕ} {ℓ₁ r₁ ℓ₂ r₂ p : ℕ}
    (h1 : IsMaxInterval S ℓ₁ r₁) (h2 : IsMaxInterval S ℓ₂ r₂)
    (hp1 : p ∈ Finset.Icc ℓ₁ r₁) (hp2 : p ∈ Finset.Icc ℓ₂ r₂) : ℓ₁ = ℓ₂ ∧ r₁ = r₂ := by
  simp only [Finset.mem_Icc] at hp1 hp2
  refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [h2.2.2.1 (h1.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      h1.2.2.1 (h2.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [h1.2.2.2 (h2.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      h2.2.2.2 (h1.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]

private def isMaxIntervalB (S : Finset ℕ) (ℓ r : ℕ) : Bool :=
  decide (ℓ ≤ r ∧ (∀ x ∈ Finset.Icc ℓ r, x ∈ S) ∧ ℓ - 1 ∉ S ∧ r + 1 ∉ S)

private lemma isMaxIntervalB_eq_true (S : Finset ℕ) (ℓ r : ℕ) :
    isMaxIntervalB S ℓ r = true ↔ IsMaxInterval S ℓ r := by
  rw [isMaxIntervalB, decide_eq_true_eq]; rfl

private def intervalRight (S : Finset ℕ) (ℓ : ℕ) : ℕ :=
  let cand := (Finset.Icc ℓ (S.sup id)).filter fun r ↦ isMaxIntervalB S ℓ r = true
  if h : cand.Nonempty then cand.min' h else ℓ

private lemma intervalRight_spec {S : Finset ℕ} (hpos : ∀ q ∈ S, 1 ≤ q)
    {bound : ℕ} (hb : ∀ q ∈ S, q ≤ bound) {ℓ : ℕ} (hℓ : ℓ ∈ S.filter fun q ↦ q - 1 ∉ S) :
    IsMaxInterval S ℓ (intervalRight S ℓ) := by
  obtain ⟨ℓ', r', hint, hp⟩ := exists_isMaxInterval hpos hb (Finset.mem_filter.mp hℓ).1
  simp only [Finset.mem_Icc] at hp
  have hℓ_eq : ℓ' = ℓ := by_contra fun hne ↦
    (Finset.mem_filter.mp hℓ).2 (hint.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  subst hℓ_eq
  have hr_mem : r' ∈ (Finset.Icc ℓ' (S.sup id)).filter fun r ↦ isMaxIntervalB S ℓ' r = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hint.1,
      Finset.le_sup (f := id) (hint.2.1 (Finset.right_mem_Icc.mpr hint.1))⟩,
      (isMaxIntervalB_eq_true S ℓ' r').mpr hint⟩
  have hne : ((Finset.Icc ℓ' (S.sup id)).filter fun r ↦ isMaxIntervalB S ℓ' r = true).Nonempty :=
    ⟨r', hr_mem⟩
  dsimp only [intervalRight]; rw [dite_eq_left hne]
  exact (isMaxIntervalB_eq_true S ℓ' _).mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

private lemma mem_iff_exists_leftEnd {S : Finset ℕ} (hpos : ∀ q ∈ S, 1 ≤ q)
    {bound : ℕ} (hb : ∀ q ∈ S, q ≤ bound) (p : ℕ) :
    p ∈ S ↔ ∃ ℓ ∈ S.filter (fun q ↦ q - 1 ∉ S), p ∈ Finset.Icc ℓ (intervalRight S ℓ) := by
  refine ⟨fun hp ↦ ?_, fun ⟨ℓ, hℓ, hp_in⟩ ↦ (intervalRight_spec hpos hb hℓ).2.1 hp_in⟩
  obtain ⟨ℓ, r, hint, hp_in⟩ := exists_isMaxInterval hpos hb hp
  have hℓ_mem : ℓ ∈ S.filter (fun q ↦ q - 1 ∉ S) :=
    Finset.mem_filter.mpr ⟨hint.2.1 (Finset.left_mem_Icc.mpr hint.1), hint.2.2.1⟩
  have hspec := intervalRight_spec hpos hb hℓ_mem
  have hr_eq := (isMaxInterval_unique hint hspec (Finset.left_mem_Icc.mpr hint.1)
    (Finset.left_mem_Icc.mpr hspec.1)).2
  exact ⟨ℓ, hℓ_mem, hr_eq ▸ hp_in⟩

private lemma pairwiseDisjoint_intervals {S : Finset ℕ} (hpos : ∀ q ∈ S, 1 ≤ q)
    {bound : ℕ} (hb : ∀ q ∈ S, q ≤ bound) :
    ((S.filter fun q ↦ q - 1 ∉ S) : Set ℕ).PairwiseDisjoint
      (fun ℓ ↦ Finset.Icc ℓ (intervalRight S ℓ)) := by
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
  exact hne (isMaxInterval_unique (intervalRight_spec hpos hb (Finset.mem_coe.mp hℓ₁))
    (intervalRight_spec hpos hb (Finset.mem_coe.mp hℓ₂)) hp₁ hp₂).1

private lemma levelSet_stepConfig_eq_of_ne {n K : ℕ} {η : Fin n → ℕ} {x y : Fin n}
    (hxy : x ≠ y) (hKx : K ≠ η x) (hKy : K ≠ η y + 1) :
    levelSet K (stepConfig η x y) = levelSet K η := by
  ext z; simp only [mem_levelSet]; by_cases hzx : z = x
  · subst hzx; rw [stepConfig_apply_left hxy]; omega
  · by_cases hzy : z = y
    exacts [by subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega,
      by rw [stepConfig_apply_of_ne hzx hzy]]

private lemma levelSet_stepConfig_eq_erase {n : ℕ} {η : Fin n → ℕ} {x y : Fin n}
    (hxy : x ≠ y) (hlt : η y + 1 < η x) :
    levelSet (η x) (stepConfig η x y) = (levelSet (η x) η).erase x := by
  ext z; simp only [mem_levelSet, Finset.mem_erase]; by_cases hzx : z = x
  · subst hzx; rw [stepConfig_apply_left hxy]; omega
  · by_cases hzy : z = y
    exacts [by subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega,
      by rw [stepConfig_apply_of_ne hzx hzy]; tauto]

private lemma levelSet_stepConfig_eq_insert {n : ℕ} {η : Fin n → ℕ} {x y : Fin n}
    (hxy : x ≠ y) (hlt : η y + 1 < η x) :
    levelSet (η y + 1) (stepConfig η x y) = insert y (levelSet (η y + 1) η) := by
  ext z; simp only [mem_levelSet, Finset.mem_insert]; by_cases hzy : z = y
  · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
  · by_cases hzx : z = x
    exacts [by subst hzx; rw [stepConfig_apply_left hxy]; omega,
      by rw [stepConfig_apply_of_ne hzx hzy]; tauto]

private lemma levelSet_stepConfig_eq_insert_erase {n : ℕ} {η : Fin n → ℕ} {x y : Fin n}
    (hxy : x ≠ y) (heq : η x = η y + 1) :
    levelSet (η x) (stepConfig η x y) = insert y ((levelSet (η x) η).erase x) := by
  ext z; simp only [mem_levelSet, Finset.mem_insert, Finset.mem_erase]; by_cases hzy : z = y
  · subst hzy; rw [stepConfig_apply_right_of_ne hxy]; omega
  · by_cases hzx : z = x
    exacts [by subst hzx; rw [stepConfig_apply_left hxy]; omega,
      by rw [stepConfig_apply_of_ne hzx hzy]; tauto]

private lemma sum_levelWeight_mul_levelCount_sub {n : ℕ} {η : Fin n → ℕ}
    (hmass : totalParticles η = n) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x) :
    ∑ H ∈ Finset.Icc 1 n,
        levelWeight n H * ((levelCount H (stepConfig η x y) : ℝ) - (levelCount H η : ℝ)) =
      ∑ H ∈ Finset.Icc 2 n,
        if η y + 2 ≤ H ∧ H ≤ η x then levelAlpha n H else 0 := by
  obtain ⟨hlt, hxy⟩ := lt_of_mem_minNeighbors _ hx hy
  have hx_le_n : η x ≤ n :=
    le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)) hmass.le
  have hcount_eq : ∀ H : ℕ, H ≠ η x → H ≠ η y + 1 →
      levelCount H (stepConfig η x y) = levelCount H η := fun H hHx hHy ↦ by
    rw [levelCount_def, levelCount_def, levelSet_stepConfig_eq_of_ne hxy hHx hHy]
  by_cases hadj_h : η x = η y + 1
  · have hlhs0 : (∑ H ∈ Finset.Icc 1 n, levelWeight n H *
        ((levelCount H (stepConfig η x y) : ℝ) - (levelCount H η : ℝ))) = 0 :=
      Finset.sum_eq_zero fun H _ ↦ by
        by_cases hHa : H = η x
        · subst hHa; have hy_not : y ∉ (levelSet (η x) η).erase x := by
            simp only [Finset.mem_erase, mem_levelSet]; omega
          have hc : levelCount (η x) (stepConfig η x y) = levelCount (η x) η := by
            rw [levelCount_def, levelCount_def, levelSet_stepConfig_eq_insert_erase hxy hadj_h,
              Finset.card_insert_of_notMem hy_not]
            exact Finset.card_erase_add_one (mem_levelSet.mpr le_rfl)
          rw [hc, sub_self, mul_zero]
        · rw [hcount_eq H hHa (by omega), sub_self, mul_zero]
    rw [hlhs0, Finset.sum_eq_zero fun H _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
  · have hy1_mem : η y + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hx_mem_erase : η x ∈ (Finset.Icc 1 n).erase (η y + 1) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hx_le_n⟩⟩
    have hdiff_x : (levelCount (η x) (stepConfig η x y) : ℝ) - (levelCount (η x) η : ℝ) = -1 := by
      have h1 : levelCount (η x) (stepConfig η x y) + 1 = levelCount (η x) η := by
        rw [levelCount_def, levelCount_def, levelSet_stepConfig_eq_erase hxy (by omega),
          Finset.card_erase_add_one (mem_levelSet.mpr le_rfl)]
      have h2 := (Nat.cast_inj (R := ℝ)).mpr h1; rw [Nat.cast_add, Nat.cast_one] at h2; linarith
    have hdiff_y :
        (levelCount (η y + 1) (stepConfig η x y) : ℝ) - (levelCount (η y + 1) η : ℝ) = 1 := by
      have hy_not : y ∉ levelSet (η y + 1) η := by simp only [mem_levelSet]; omega
      have h1 : levelCount (η y + 1) (stepConfig η x y) = levelCount (η y + 1) η + 1 := by
        rw [levelCount_def, levelCount_def, levelSet_stepConfig_eq_insert hxy (by omega),
          Finset.card_insert_of_notMem hy_not]
      have h2 := (Nat.cast_inj (R := ℝ)).mpr h1; rw [Nat.cast_add, Nat.cast_one] at h2; linarith
    have hlhs_eq : ∑ H ∈ Finset.Icc 1 n, levelWeight n H *
          ((levelCount H (stepConfig η x y) : ℝ) - (levelCount H η : ℝ)) =
        levelWeight n (η y + 1) - levelWeight n (η x) := by
      rw [← Finset.add_sum_erase _ _ hy1_mem, ← Finset.add_sum_erase _ _ hx_mem_erase]
      have hrest : (∑ H ∈ ((Finset.Icc 1 n).erase (η y + 1)).erase (η x), levelWeight n H *
            ((levelCount H (stepConfig η x y) : ℝ) - (levelCount H η : ℝ))) = 0 :=
        Finset.sum_eq_zero fun H hH ↦ by
          have h1 := Finset.mem_erase.mp hH
          rw [hcount_eq H h1.1 (Finset.mem_erase.mp h1.2).1, sub_self, mul_zero]
      rw [hrest, hdiff_y, hdiff_x]; ring
    have htele : ∀ d b, 1 ≤ b → b + d ≤ n → levelWeight n b - levelWeight n (b + d) =
        ∑ H ∈ Finset.Icc (b + 1) (b + d), levelAlpha n H := fun d ↦ by
      induction d with
      | zero => intro b _ _; simp
      | succ d ih =>
        intro b hb1 hbd; have h1 := ih b hb1 (by omega)
        have h2 := levelWeight_sub_succ (n := n) (H := b + d + 1) (by omega) (by omega)
        rw [(by omega : b + d + 1 - 1 = b + d)] at h2
        have hins : Finset.Icc (b + 1) (b + (d + 1)) =
            insert (b + d + 1) (Finset.Icc (b + 1) (b + d)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          (by omega : b + (d + 1) = b + d + 1)]; linarith
    have hrhs_eq :
        (∑ H ∈ Finset.Icc 2 n, if η y + 2 ≤ H ∧ H ≤ η x then levelAlpha n H else 0) =
          ∑ H ∈ Finset.Icc (η y + 2) (η x), levelAlpha n H := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext H; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    have htele_app := htele (η x - (η y + 1)) (η y + 1) (by omega) (by omega)
    rw [(by omega : η y + 1 + (η x - (η y + 1)) = η x),
      (by omega : η y + 1 + 1 = η y + 2)] at htele_app
    rw [hlhs_eq, hrhs_eq, htele_app]

private noncomputable def levelContrib (n : ℕ) (η : Fin n → ℕ) (H : ℕ) (x y : Fin n) : ℝ :=
  (levelMomentInertia H (stepConfig η x y) - levelMomentInertia H η) +
    if η y + 2 ≤ H ∧ H ≤ η x then levelAlpha n H else 0

private lemma deltaHigh_eq_sum_levelContrib {n : ℕ} {η : Fin n → ℕ}
    (hmass : totalParticles η = n) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x) :
    deltaHigh n η x y = ∑ H ∈ Finset.Icc 2 n, levelContrib n η H x y := by
  rw [deltaHigh_def, sum_levelWeight_mul_levelCount_sub hmass hx hy, ← Finset.sum_add_distrib]; rfl

private lemma sum_deltaHigh_eq_sum_levels {n : ℕ} {η : Fin n → ℕ} (hmass : totalParticles η = n) :
    (∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
      ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
        ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
          deltaHigh n η x y) =
    ∑ H ∈ Finset.Icc 2 n, ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
      ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
        ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
          levelContrib n η H x y := by
  have hpt : (∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
        ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
          ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
            deltaHigh n η x y) = _ :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ by
      rw [deltaHigh_eq_sum_levelContrib hmass hx hy, Finset.mul_sum]
  rw [hpt, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma exists_preserved_hole {n : ℕ} {η : Fin n → ℕ} (hM : 1 < holeCount η)
    (h₀ : Fin n) (hh₀ : η h₀ = 0) {x : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η) (y : Fin n) :
    ∃ h₁ : Fin n, η h₁ = 0 ∧ stepConfig η x y h₁ = 0 := by
  have hxpos : 0 < η x := pos_of_mem_freeVertices _ hx
  by_cases hy0 : y = h₀
  · let S0 := (Finset.univ.filter fun v : Fin n ↦ η v = 0).erase h₀
    have hcard : 0 < S0.card := by
      have hm : h₀ ∈ Finset.univ.filter fun v : Fin n ↦ η v = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, hh₀⟩
      have h1 := Finset.card_erase_add_one hm; rw [← holeCount_def] at h1; dsimp only [S0]; omega
    obtain ⟨h₁, hh₁⟩ := Finset.card_pos.mp hcard
    have hh₁_0 : η h₁ = 0 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh₁)).2
    exact ⟨h₁, hh₁_0, by rw [stepConfig_apply_of_ne (fun h ↦ by rw [h] at hh₁_0; omega)
      (hy0 ▸ Finset.ne_of_mem_erase hh₁), hh₁_0]⟩
  · exact ⟨h₀, hh₀, by rw [stepConfig_apply_of_ne (fun h ↦ by rw [h] at hh₀; omega)
      (Ne.symm hy0), hh₀]⟩

private lemma levelMomentInertia_eq_of_levelSet_eq {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x)
    (hset : levelSet H (stepConfig η x y) = levelSet H η) :
    levelMomentInertia H (stepConfig η x y) = levelMomentInertia H η := by
  obtain ⟨h₁, hh₁, hh₁'⟩ := exists_preserved_hole hM h₀ hh₀ hx y
  rw [levelMomentInertia_eq_of_hole (isValidPileState_step hvalid hx hy) hH hh₁',
    levelMomentInertia_eq_of_hole hvalid hH hh₁, levelMultisetAt_def, levelMultisetAt_def, hset]

private lemma levelMultisetAt_diam {n : ℕ} {η : Fin n → ℕ} (hvalid : IsValidPileState n η)
    {H : ℕ} (hH : 2 ≤ H) {h₁ : Fin n} (hh₁ : η h₁ = 0) :
    ∀ a ∈ levelMultisetAt h₁ H η, ∀ b ∈ levelMultisetAt h₁ H η,
      |a - b| ≤ 2 * (n : ℝ) / (H : ℝ) := by
  intro a ha b hb; rw [levelMultisetAt_def] at ha hb
  obtain ⟨va, hva, rfl⟩ := Multiset.mem_map.mp ha; obtain ⟨vb, hvb, rfl⟩ := Multiset.mem_map.mp hb
  exact le_of_lt (cor_diameter hvalid hH hh₁ hva hvb)

private lemma alpha_algebraic_bounds {n H : ℕ} (hH : 2 ≤ H) (hHn : H ≤ n) :
    1 ≤ (n : ℝ) / (H : ℝ) ∧ 2 * (2 * (n : ℝ) / (H : ℝ)) + 1 ≤ 5 * ((n : ℝ) / (H : ℝ)) ^ 2 ∧
      (2 * (n : ℝ) / (H : ℝ)) ^ 2 = 4 * ((n : ℝ) / (H : ℝ)) ^ 2 ∧
      (H : ℝ) ≤ (H : ℝ) * ((n : ℝ) / (H : ℝ)) ^ 2 := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hq : 1 ≤ (n : ℝ) / (H : ℝ) := (one_le_div hH_pos).mpr (by exact_mod_cast hHn)
  have hq2 : (n : ℝ) / (H : ℝ) ≤ ((n : ℝ) / (H : ℝ)) ^ 2 := by nlinarith
  have h1_le_q2 : 1 ≤ ((n : ℝ) / (H : ℝ)) ^ 2 := le_trans hq hq2
  have h4 : 2 * (2 * (n : ℝ) / (H : ℝ)) = 4 * ((n : ℝ) / (H : ℝ)) := by ring
  refine ⟨hq, by linarith, by ring, by nlinarith⟩

private lemma levelContrib_eq_zero_of_lt {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x) (hxlt : η x < H) :
    levelContrib n η H x y = 0 := by
  obtain ⟨_, hxy⟩ := lt_of_mem_minNeighbors _ hx hy; dsimp only [levelContrib]
  rw [levelMomentInertia_eq_of_levelSet_eq hvalid hM hH hh₀ hx hy
      (levelSet_stepConfig_eq_of_ne hxy (by omega) (by omega)),
    sub_self, zero_add, ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma levelMomentInertia_sub_of_insert_y {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hH : 2 ≤ H) {h₀ : Fin n} (hh₀ : η h₀ = 0)
    {x y : Fin n} (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x)
    (hxgt : H < η x) (hyeq : η y = H - 1) :
    levelMomentInertia H (stepConfig η x y) - levelMomentInertia H η =
      momentInertia ((cutCoord n h₀ y : ℝ) ::ₘ levelMultisetAt h₀ H η) -
        momentInertia (levelMultisetAt h₀ H η) := by
  obtain ⟨_, hxy⟩ := lt_of_mem_minNeighbors _ hx hy
  have hh₀' : stepConfig η x y h₀ = 0 := by
    rw [stepConfig_apply_of_ne (fun h ↦ by rw [← h, hh₀] at hxgt; omega)
      (fun h ↦ by rw [← h, hh₀] at hyeq; omega), hh₀]
  have hset : levelSet H (stepConfig η x y) = insert y (levelSet H η) := by
    rw [(by omega : H = η y + 1)]; exact levelSet_stepConfig_eq_insert hxy (by omega)
  have hy_not : y ∉ levelSet H η := by simp only [mem_levelSet]; omega
  rw [levelMomentInertia_eq_of_hole (isValidPileState_step hvalid hx hy) hH hh₀',
    levelMomentInertia_eq_of_hole hvalid hH hh₀, levelMultisetAt_def, hset,
    ← Finset.cons_eq_insert _ _ hy_not, Finset.cons_val, Multiset.map_cons, ← levelMultisetAt_def]

private lemma levelContrib_nonneg_of_gt {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x) (hxgt : H < η x) :
    0 ≤ levelContrib n η H x y := by
  obtain ⟨_, hxy⟩ := lt_of_mem_minNeighbors _ hx hy
  have halpha_nn : 0 ≤ if η y + 2 ≤ H ∧ H ≤ η x then levelAlpha n H else 0 := by
    split_ifs; exacts [levelAlpha_nonneg n H, le_rfl]
  by_cases hyeq : η y = H - 1
  · dsimp only [levelContrib]; rw [levelMomentInertia_sub_of_insert_y hvalid hH hh₀ hx hy hxgt hyeq]
    have hle := momentInertia_le_cons (cutCoord n h₀ y : ℝ) (levelMultisetAt h₀ H η); linarith
  · dsimp only [levelContrib]
    rw [levelMomentInertia_eq_of_levelSet_eq hvalid hM hH hh₀ hx hy
        (levelSet_stepConfig_eq_of_ne hxy (by omega) (by omega)), sub_self, zero_add]
    exact halpha_nn

private lemma levelContrib_ge_alpha_of_gt_of_le_sub_two {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x)
    (hxgt : H < η x) (hyle : η y + 2 ≤ H) : levelAlpha n H ≤ levelContrib n η H x y := by
  obtain ⟨_, hxy⟩ := lt_of_mem_minNeighbors _ hx hy; dsimp only [levelContrib]
  rw [levelMomentInertia_eq_of_levelSet_eq hvalid hM hH hh₀ hx hy
      (levelSet_stepConfig_eq_of_ne hxy (by omega) (by omega)),
    sub_self, zero_add, ite_eq_left_iff.mpr fun h ↦ by omega]

private lemma finset_map_eq_cons {n : ℕ} (h₀ : Fin n) {S : Finset (Fin n)} {z : Fin n}
    (hz : z ∈ S) :
    (S.val.map fun w ↦ (cutCoord n h₀ w : ℝ)) =
      (cutCoord n h₀ z : ℝ) ::ₘ ((S.erase z).val.map fun w ↦ (cutCoord n h₀ w : ℝ)) := by
  conv_lhs =>
    rw [← Finset.insert_erase hz, Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
      Multiset.map_cons]

private lemma levelContrib_ge_of_eq_of_le_sub_two {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H) (hHn : H ≤ n)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) {x y : Fin n}
    (hx : x ∈ freeVertices (SimpleGraph.cycleGraph n) η)
    (hy : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x)
    (hxeq : η x = H) (hyle : η y + 2 ≤ H) :
    60 * ((n : ℝ) / (H : ℝ)) ^ 2 ≤ levelContrib n η H x y := by
  obtain ⟨_, hxy⟩ := lt_of_mem_minNeighbors _ hx hy
  obtain ⟨h₁, hh₁, hh₁'⟩ := exists_preserved_hole hM h₀ hh₀ hx y
  have hset : levelSet H (stepConfig η x y) = (levelSet H η).erase x := by
    rw [← hxeq]; exact levelSet_stepConfig_eq_erase hxy (by omega)
  have hx_in : x ∈ levelSet H η := mem_levelSet.mpr (by omega)
  have hx_mem_mult : (cutCoord n h₁ x : ℝ) ∈ levelMultisetAt h₁ H η := by
    rw [levelMultisetAt_def]; exact Multiset.mem_map.mpr ⟨x, hx_in, rfl⟩
  have hmult' : levelMultisetAt h₁ H (stepConfig η x y) =
      (levelMultisetAt h₁ H η).erase (cutCoord n h₁ x : ℝ) := by
    rw [levelMultisetAt_def, levelMultisetAt_def, hset, finset_map_eq_cons h₁ hx_in,
      Multiset.erase_cons_head]
  have hloss : levelMomentInertia H η - levelMomentInertia H (stepConfig η x y) ≤
      (2 * (n : ℝ) / (H : ℝ)) ^ 2 := by
    rw [levelMomentInertia_eq_of_hole hvalid hH hh₁,
      levelMomentInertia_eq_of_hole (isValidPileState_step hvalid hx hy) hH hh₁', hmult']
    exact momentInertia_sub_erase_le hx_mem_mult (levelMultisetAt_diam hvalid hH hh₁)
  obtain ⟨_, _, hsq, _⟩ := alpha_algebraic_bounds hH hHn
  dsimp only [levelContrib]; rw [levelAlpha_def, ite_eq_left_iff.mpr fun h ↦ by omega]; linarith

private lemma levelContrib_eq_move_one {n H : ℕ} [NeZero n] {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hn : 3 ≤ n) (hH : 2 ≤ H) {h₀ : Fin n} (hh₀ : η h₀ = 0)
    (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n - 1) (hxeq : η (cutPt h₀ p (by omega)) = H)
    (y : Fin n) (hyf : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η (cutPt h₀ p (by omega)))
    (hyeq : η y = H - 1) :
    let x := cutPt h₀ p (by omega)
    let R := ((levelSet H η).erase x).val.map fun z ↦ (cutCoord n h₀ z : ℝ)
    levelMultisetAt h₀ H η = (p : ℝ) ::ₘ R ∧
      levelContrib n η H x y =
        momentInertia (((p : ℝ) + (if y = leftNb h₀ p hp1 hpn then (-1 : ℝ) else 1)) ::ₘ R) -
          momentInertia ((p : ℝ) ::ₘ R) := by
  intro x R
  have hx_val : η x = H := hxeq
  have hx_in : x ∈ levelSet H η := mem_levelSet.mpr (by omega)
  have hadj := ((mem_minNeighbors _).mp hyf).1; have hy_adj := adj_cutPt_cases hn h₀ p hp1 hpn hadj
  have hxy : x ≠ y := fun heq ↦ by rw [heq] at hx_val; omega
  have hxf : x ∈ freeVertices (SimpleGraph.cycleGraph n) η :=
    (mem_freeVertices _).mpr ⟨y, hadj, by omega⟩
  have hx_ne_h₀ : x ≠ h₀ := fun heq ↦ by rw [heq, hh₀] at hx_val; omega
  have hy_ne_h₀ : y ≠ h₀ := fun heq ↦ by rw [heq, hh₀] at hyeq; omega
  have hh₀' : stepConfig η x y h₀ = 0 := by
    rw [stepConfig_apply_of_ne (Ne.symm hx_ne_h₀) (Ne.symm hy_ne_h₀), hh₀]
  have hmult_eta : levelMultisetAt h₀ H η = (p : ℝ) ::ₘ R := by
    rw [levelMultisetAt_def, finset_map_eq_cons h₀ hx_in]; dsimp only [x]; rw [cutCoord_cutPt]
  have hset : levelSet H (stepConfig η x y) = insert y ((levelSet H η).erase x) := by
    rw [← hx_val]; exact levelSet_stepConfig_eq_insert_erase hxy (by omega)
  have hy_not : y ∉ (levelSet H η).erase x := by simp only [Finset.mem_erase, mem_levelSet]; omega
  have hmult_eta' : levelMultisetAt h₀ H (stepConfig η x y) = (cutCoord n h₀ y : ℝ) ::ₘ R := by
    rw [levelMultisetAt_def, hset, ← Finset.cons_eq_insert _ _ hy_not, Finset.cons_val,
      Multiset.map_cons]
  have hcy : (cutCoord n h₀ y : ℝ) =
      (p : ℝ) + (if y = leftNb h₀ p hp1 hpn then (-1 : ℝ) else 1) := by
    rcases hy_adj with rfl | rfl
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
      dsimp only [leftNb]; rw [cutCoord_cutPt, Nat.cast_sub hp1, Nat.cast_one]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((leftNb_ne_rightNb hn h₀ p hp1 hpn).symm h)]
      dsimp only [rightNb] at hy_ne_h₀ ⊢; split_ifs at hy_ne_h₀ ⊢
      exacts [by rw [cutCoord_cutPt, Nat.cast_add, Nat.cast_one], False.elim (hy_ne_h₀ rfl)]
  refine ⟨hmult_eta, ?_⟩; dsimp only [levelContrib]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, add_zero,
    levelMomentInertia_eq_of_hole (isValidPileState_step hvalid hxf hyf) hH hh₀',
    levelMomentInertia_eq_of_hole hvalid hH hh₀, hmult_eta', hmult_eta, hcy]

private lemma levelContrib_ge_of_eq_of_eq_sub_one {n H : ℕ} [NeZero n] {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hn : 3 ≤ n) (hH : 2 ≤ H) (hHn : H ≤ n)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n - 1)
    (hxeq : η (cutPt h₀ p (by omega)) = H) (y : Fin n)
    (hyf : y ∈ minNeighbors (SimpleGraph.cycleGraph n) η (cutPt h₀ p (by omega)))
    (hyeq : η y = H - 1) :
    -(5 * ((n : ℝ) / (H : ℝ)) ^ 2) ≤ levelContrib n η H (cutPt h₀ p (by omega)) y := by
  obtain ⟨hmult, hdiff⟩ := levelContrib_eq_move_one hvalid hn hH hh₀ p hp1 hpn hxeq y hyf hyeq
  have habs := abs_momentInertia_sub_le_of_move_one (a := (p : ℝ))
    (ε := if y = leftNb h₀ p hp1 hpn then (-1 : ℝ) else 1)
    (by split_ifs <;> simp) (hmult ▸ levelMultisetAt_diam hvalid hH hh₀)
  obtain ⟨_, h2d1, _, _⟩ := alpha_algebraic_bounds hH hHn
  have hlo := (abs_le.mp habs).1; rw [hdiff]; linarith

private lemma levelMultisetAt_eq_cons_cons {n H : ℕ} [NeZero n] {η : Fin n → ℕ}
    (h₀ : Fin n) {ℓ r : ℕ} (hℓr : ℓ < r) (hrn : r ≤ n - 1)
    (hu : H ≤ η (cutPt h₀ ℓ (by omega))) (hw : H ≤ η (cutPt h₀ r (by omega))) :
    let u := cutPt h₀ ℓ (by omega); let w := cutPt h₀ r (by omega)
    let R₀ := (((levelSet H η).erase u).erase w).val.map fun z ↦ (cutCoord n h₀ z : ℝ)
    levelMultisetAt h₀ H η = (ℓ : ℝ) ::ₘ ((r : ℝ) ::ₘ R₀) ∧
      (((levelSet H η).erase u).val.map fun z ↦ (cutCoord n h₀ z : ℝ)) = (r : ℝ) ::ₘ R₀ ∧
      (((levelSet H η).erase w).val.map fun z ↦ (cutCoord n h₀ z : ℝ)) = (ℓ : ℝ) ::ₘ R₀ := by
  intro u w R₀
  have huw : u ≠ w := fun heq ↦ by
    have hc := congrArg (cutCoord n h₀) heq
    dsimp only [u, w] at hc; rw [cutCoord_cutPt, cutCoord_cutPt] at hc; omega
  have hu_in : u ∈ levelSet H η := mem_levelSet.mpr hu
  have hw_in : w ∈ levelSet H η := mem_levelSet.mpr hw
  have herase_u :
      (((levelSet H η).erase u).val.map fun z ↦ (cutCoord n h₀ z : ℝ)) = (r : ℝ) ::ₘ R₀ := by
    rw [finset_map_eq_cons h₀ (Finset.mem_erase.mpr ⟨huw.symm, hw_in⟩)]; dsimp only [w]
    rw [cutCoord_cutPt]
  have herase_w :
      (((levelSet H η).erase w).val.map fun z ↦ (cutCoord n h₀ z : ℝ)) = (ℓ : ℝ) ::ₘ R₀ := by
    rw [finset_map_eq_cons h₀ (Finset.mem_erase.mpr ⟨huw, hu_in⟩), Finset.erase_right_comm]
    dsimp only [u]; rw [cutCoord_cutPt]
  have hmult : levelMultisetAt h₀ H η = (ℓ : ℝ) ::ₘ ((r : ℝ) ::ₘ R₀) := by
    rw [levelMultisetAt_def, finset_map_eq_cons h₀ hu_in, herase_u]; dsimp only [u]
    rw [cutCoord_cutPt]
  exact ⟨hmult, herase_u, herase_w⟩

private lemma levelContrib_eq_insert_of_gt {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hH : 2 ≤ H) {h₀ : Fin n} (hh₀ : η h₀ = 0)
    {p : ℕ} (hpn : p ≤ n - 1) (hp : H < η (cutPt h₀ p (by have := h₀.isLt; omega)))
    {y : Fin n}
    (hy_adj : (SimpleGraph.cycleGraph n).Adj (cutPt h₀ p (by have := h₀.isLt; omega)) y)
    (hy_le : ∀ z, (SimpleGraph.cycleGraph n).Adj (cutPt h₀ p (by have := h₀.isLt; omega)) z →
      η y ≤ η z)
    (hyeq : η y = H - 1) :
    levelContrib n η H (cutPt h₀ p (by have := h₀.isLt; omega)) y =
      momentInertia ((cutCoord n h₀ y : ℝ) ::ₘ levelMultisetAt h₀ H η) -
        momentInertia (levelMultisetAt h₀ H η) := by
  have hxf := (mem_freeVertices (SimpleGraph.cycleGraph n) (η := η)).mpr ⟨y, hy_adj, by omega⟩
  have hyf := (mem_minNeighbors (SimpleGraph.cycleGraph n) (η := η)).mpr ⟨hy_adj, hy_le⟩
  dsimp only [levelContrib]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, add_zero,
    levelMomentInertia_sub_of_insert_y hvalid hH hh₀ hxf hyf hp hyeq]

private lemma two_sided_of_one_eq {n H : ℕ} [NeZero n] {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hn : 3 ≤ n) (hH : 2 ≤ H) {h₀ : Fin n} (hh₀ : η h₀ = 0)
    {ℓ r : ℕ} (hℓr : ℓ < r) (hℓ1 : 1 ≤ ℓ) (hrn : r ≤ n - 1)
    (hu : H ≤ η (cutPt h₀ ℓ (by omega))) (hw : H ≤ η (cutPt h₀ r (by omega)))
    (huL : η (leftNb h₀ ℓ hℓ1 (by omega)) = H - 1) (huR : H ≤ η (rightNb h₀ ℓ))
    (hwL : H ≤ η (leftNb h₀ r (by omega) hrn)) (hwR : η (rightNb h₀ r) = H - 1) :
    2 * (((r : ℝ) - (ℓ : ℝ)) + 1 - 1 / (levelCount H η : ℝ)) ≤
      levelContrib n η H (cutPt h₀ ℓ (by omega)) (leftNb h₀ ℓ hℓ1 (by omega)) +
        levelContrib n η H (cutPt h₀ r (by omega)) (rightNb h₀ r) := by
  obtain ⟨hmult_u, herase_u, herase_w⟩ :=
    levelMultisetAt_eq_cons_cons (η := η) (H := H) h₀ hℓr hrn hu hw
  set R₀ := (((levelSet H η).erase (cutPt h₀ ℓ (by omega))).erase
    (cutPt h₀ r (by omega))).val.map fun z ↦ (cutCoord n h₀ z : ℝ)
  have hcard_eq : (((ℓ : ℝ) ::ₘ (r : ℝ) ::ₘ R₀).card : ℝ) = (levelCount H η : ℝ) := by
    rw [← hmult_u, card_levelMultisetAt]
  have hdu_ge : momentInertia (((ℓ : ℝ) - 1) ::ₘ (r : ℝ) ::ₘ R₀) -
      momentInertia ((ℓ : ℝ) ::ₘ (r : ℝ) ::ₘ R₀) ≤
      levelContrib n η H (cutPt h₀ ℓ (by omega)) (leftNb h₀ ℓ hℓ1 (by omega)) := by
    by_cases hu_eq : η (cutPt h₀ ℓ (by omega)) = H
    · have huLf := (mem_minNeighbors (SimpleGraph.cycleGraph n) (η := η)).mpr
        ⟨adj_leftNb hn h₀ ℓ hℓ1 (by omega), fun z hz ↦ by
          rcases adj_cutPt_cases hn h₀ ℓ hℓ1 (by omega) hz with rfl | rfl <;> omega⟩
      obtain ⟨_, hdu⟩ := levelContrib_eq_move_one hvalid hn hH hh₀ ℓ hℓ1 (by omega) hu_eq
        (leftNb h₀ ℓ hℓ1 (by omega)) huLf huL
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), ← sub_eq_add_neg, herase_u] at hdu
      exact hdu.ge
    · have hcuL : (cutCoord n h₀ (leftNb h₀ ℓ hℓ1 (by omega)) : ℝ) = (ℓ : ℝ) - 1 := by
        dsimp only [leftNb]; rw [cutCoord_cutPt, Nat.cast_sub hℓ1, Nat.cast_one]
      have hdu_eq := levelContrib_eq_insert_of_gt hvalid hH hh₀ (by omega) (by omega)
        (adj_leftNb hn h₀ ℓ hℓ1 (by omega)) (fun z hz ↦ by
          rcases adj_cutPt_cases hn h₀ ℓ hℓ1 (by omega) hz with rfl | rfl <;> omega) huL
      rw [hcuL, hmult_u] at hdu_eq
      have hcons := momentInertia_le_cons (ℓ : ℝ) (((ℓ : ℝ) - 1) ::ₘ (r : ℝ) ::ₘ R₀)
      rw [Multiset.cons_swap (ℓ : ℝ) ((ℓ : ℝ) - 1)] at hcons; linarith
  have hdw_ge : momentInertia (((r : ℝ) + 1) ::ₘ (ℓ : ℝ) ::ₘ R₀) -
      momentInertia ((ℓ : ℝ) ::ₘ (r : ℝ) ::ₘ R₀) ≤
      levelContrib n η H (cutPt h₀ r (by omega)) (rightNb h₀ r) := by
    by_cases hw_eq : η (cutPt h₀ r (by omega)) = H
    · have hwRf := (mem_minNeighbors (SimpleGraph.cycleGraph n) (η := η)).mpr
        ⟨adj_rightNb hn h₀ r hrn, fun z hz ↦ by
          rcases adj_cutPt_cases hn h₀ r (by omega) hrn hz with rfl | rfl <;> omega⟩
      obtain ⟨_, hdw⟩ := levelContrib_eq_move_one hvalid hn hH hh₀ r (by omega) hrn hw_eq
        (rightNb h₀ r) hwRf hwR
      rw [ite_eq_right_iff.mpr fun h ↦
          False.elim ((leftNb_ne_rightNb hn h₀ r (by omega) hrn).symm h), herase_w,
        Multiset.cons_swap (r : ℝ) (ℓ : ℝ)] at hdw
      exact hdw.ge
    · have hwR_ne_h₀ : rightNb h₀ r ≠ h₀ := fun heq ↦ by rw [heq, hh₀] at hwR; omega
      have hcwR : (cutCoord n h₀ (rightNb h₀ r) : ℝ) = (r : ℝ) + 1 := by
        dsimp only [rightNb] at hwR_ne_h₀ ⊢; split_ifs at hwR_ne_h₀ ⊢
        exacts [by rw [cutCoord_cutPt, Nat.cast_add, Nat.cast_one], False.elim (hwR_ne_h₀ rfl)]
      have hdw_eq := levelContrib_eq_insert_of_gt hvalid hH hh₀ hrn (by omega)
        (adj_rightNb hn h₀ r hrn) (fun z hz ↦ by
          rcases adj_cutPt_cases hn h₀ r (by omega) hrn hz with rfl | rfl <;> omega) hwR
      rw [hcwR, hmult_u] at hdw_eq
      have hcons := momentInertia_le_cons (r : ℝ) ((ℓ : ℝ) ::ₘ ((r : ℝ) + 1) ::ₘ R₀)
      have hperm : (r : ℝ) ::ₘ (ℓ : ℝ) ::ₘ ((r : ℝ) + 1) ::ₘ R₀ =
          ((r : ℝ) + 1) ::ₘ (ℓ : ℝ) ::ₘ (r : ℝ) ::ₘ R₀ := by
        rw [Multiset.cons_swap (r : ℝ) (ℓ : ℝ), Multiset.cons_swap (r : ℝ) ((r : ℝ) + 1),
          Multiset.cons_swap (ℓ : ℝ) ((r : ℝ) + 1)]
      rw [hperm, Multiset.cons_swap (ℓ : ℝ) ((r : ℝ) + 1)] at hcons; linarith
  have htwo := two_sided_movement (ℓ : ℝ) (r : ℝ) R₀
  dsimp only at htwo; rw [hcard_eq, Multiset.cons_swap (ℓ : ℝ) ((r : ℝ) + 1)] at htwo; linarith

private lemma two_sided_of_gt_gt {n H : ℕ} [NeZero n] {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hn : 3 ≤ n) (hH : 2 ≤ H) {h₀ : Fin n} (hh₀ : η h₀ = 0)
    {ℓ r : ℕ} (hℓr : ℓ < r) (hℓ1 : 1 ≤ ℓ) (hrn : r ≤ n - 1)
    (hu : H < η (cutPt h₀ ℓ (by omega))) (hw : H < η (cutPt h₀ r (by omega)))
    (huL : η (leftNb h₀ ℓ hℓ1 (by omega)) = H - 1) (huR : H ≤ η (rightNb h₀ ℓ))
    (hwL : H ≤ η (leftNb h₀ r (by omega) hrn)) (hwR : η (rightNb h₀ r) = H - 1) :
    ((r - ℓ : ℕ) : ℝ) ≤
      levelContrib n η H (cutPt h₀ ℓ (by omega)) (leftNb h₀ ℓ hℓ1 (by omega)) +
        levelContrib n η H (cutPt h₀ r (by omega)) (rightNb h₀ r) := by
  let u := cutPt h₀ ℓ (by omega); let w := cutPt h₀ r (by omega)
  have huw : u ≠ w := fun heq ↦ by
    have hc := congrArg (cutCoord n h₀) heq
    dsimp only [u, w] at hc; rw [cutCoord_cutPt, cutCoord_cutPt] at hc; omega
  have hcard2 : 2 ≤ levelCount H η := by
    rw [levelCount_def]
    calc 2 = ({u, w} : Finset (Fin n)).card := (Finset.card_pair huw).symm
      _ ≤ (levelSet H η).card := Finset.card_le_card fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          exacts [mem_levelSet.mpr (by dsimp only [u]; omega),
            (Finset.mem_singleton.mp hz') ▸ mem_levelSet.mpr (by dsimp only [w]; omega)]
  have hwR_ne_h₀ : rightNb h₀ r ≠ h₀ := fun heq ↦ by rw [heq, hh₀] at hwR; omega
  have hcuL : (cutCoord n h₀ (leftNb h₀ ℓ hℓ1 (by omega)) : ℝ) = (ℓ : ℝ) - 1 := by
    dsimp only [leftNb]; rw [cutCoord_cutPt, Nat.cast_sub hℓ1, Nat.cast_one]
  have hcwR : (cutCoord n h₀ (rightNb h₀ r) : ℝ) = (r : ℝ) + 1 := by
    dsimp only [rightNb] at hwR_ne_h₀ ⊢; split_ifs at hwR_ne_h₀ ⊢
    exacts [by rw [cutCoord_cutPt, Nat.cast_add, Nat.cast_one], False.elim (hwR_ne_h₀ rfl)]
  set A := levelMultisetAt h₀ H η
  have hm_eq : (A.card : ℝ) = (levelCount H η : ℝ) := by dsimp only [A]; rw [card_levelMultisetAt]
  have hm2 : (2 : ℝ) ≤ (A.card : ℝ) := by rw [hm_eq]; exact_mod_cast hcard2
  have hratio : (1 / 2 : ℝ) ≤ (A.card : ℝ) / ((A.card : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hdu := levelContrib_eq_insert_of_gt hvalid hH hh₀ (by omega) hu
    (adj_leftNb hn h₀ ℓ hℓ1 (by omega))
    (fun z hz ↦ by rcases adj_cutPt_cases hn h₀ ℓ hℓ1 (by omega) hz with rfl | rfl <;> omega) huL
  have hdw := levelContrib_eq_insert_of_gt hvalid hH hh₀ hrn hw
    (adj_rightNb hn h₀ r hrn)
    (fun z hz ↦ by rcases adj_cutPt_cases hn h₀ r (by omega) hrn hz with rfl | rfl <;> omega) hwR
  rw [hcuL, momentInertia_cons] at hdu; rw [hcwR, momentInertia_cons] at hdw
  have hsub_cast : ((r - ℓ : ℕ) : ℝ) = (r : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
  have hquad : 2 * ((r : ℝ) - (ℓ : ℝ)) ≤
      ((ℓ : ℝ) - 1 - multisetMean A) ^ 2 + ((r : ℝ) + 1 - multisetMean A) ^ 2 := by
    have hdiff_nn : (0 : ℝ) ≤ (r : ℝ) - (ℓ : ℝ) := by rw [← hsub_cast]; exact Nat.cast_nonneg _
    nlinarith [sq_nonneg ((r : ℝ) - (ℓ : ℝ)), sq_nonneg (2 * multisetMean A - ((ℓ : ℝ) + (r : ℝ)))]
  have hsq_nn : 0 ≤ (((ℓ : ℝ) - 1) - multisetMean A) ^ 2 +
      (((r : ℝ) + 1) - multisetMean A) ^ 2 := by positivity
  rw [hdu, hdw, hsub_cast]; nlinarith

private def bndVertsOf {n : ℕ} (S : Finset ℕ) (h₀ : Fin n) (ℓ : ℕ) :
    Finset (Fin n) :=
  if h : ℓ < n ∧ intervalRight S ℓ < n then
    if ℓ = intervalRight S ℓ then {cutPt h₀ ℓ h.1}
    else {cutPt h₀ ℓ h.1, cutPt h₀ (intervalRight S ℓ) h.2}
  else ∅

private def isNeutralSingleton {n : ℕ} [NeZero n] (η : Fin n → ℕ) (h₀ : Fin n) (H ℓ : ℕ) : Bool :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ n - 1 then
    decide (ℓ ∈ levelCoordSet h₀ H η ∧ ℓ - 1 ∉ levelCoordSet h₀ H η ∧
      ℓ + 1 ∉ levelCoordSet h₀ H η ∧ η (cutPt h₀ ℓ (by have := NeZero.pos n; omega)) = H ∧
      η (leftNb h₀ ℓ h.1 h.2) = H - 1 ∧ η (rightNb h₀ ℓ) = H - 1)
  else false

private def hasNeutralSingleton {n : ℕ} [NeZero n] (η : Fin n → ℕ) (h₀ : Fin n) (H : ℕ) : Bool :=
  let S := levelCoordSet h₀ H η
  decide (S.card = 1 ∧
    ((S.filter fun q ↦ q - 1 ∉ S).filter fun ℓ ↦ isNeutralSingleton η h₀ H ℓ = true).Nonempty)

private lemma isNeutralSingleton_eq_true_iff {n : ℕ} [NeZero n] {η : Fin n → ℕ} {h₀ : Fin n}
    {H ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n - 1) :
    isNeutralSingleton η h₀ H ℓ = true ↔
      ℓ ∈ levelCoordSet h₀ H η ∧ ℓ - 1 ∉ levelCoordSet h₀ H η ∧
        ℓ + 1 ∉ levelCoordSet h₀ H η ∧ η (cutPt h₀ ℓ (by have := NeZero.pos n; omega)) = H ∧
        η (leftNb h₀ ℓ hℓ1 hℓn) = H - 1 ∧ η (rightNb h₀ ℓ) = H - 1 := by
  have h1 : (if h : 1 ≤ ℓ ∧ ℓ ≤ n - 1 then
      decide (ℓ ∈ levelCoordSet h₀ H η ∧ ℓ - 1 ∉ levelCoordSet h₀ H η ∧
        ℓ + 1 ∉ levelCoordSet h₀ H η ∧ η (cutPt h₀ ℓ (by have := NeZero.pos n; omega)) = H ∧
        η (leftNb h₀ ℓ h.1 h.2) = H - 1 ∧ η (rightNb h₀ ℓ) = H - 1)
      else false) = decide (ℓ ∈ levelCoordSet h₀ H η ∧ ℓ - 1 ∉ levelCoordSet h₀ H η ∧
        ℓ + 1 ∉ levelCoordSet h₀ H η ∧ η (cutPt h₀ ℓ (by have := NeZero.pos n; omega)) = H ∧
        η (leftNb h₀ ℓ hℓ1 hℓn) = H - 1 ∧ η (rightNb h₀ ℓ) = H - 1) :=
    dite_eq_left ⟨hℓ1, hℓn⟩
  rw [isNeutralSingleton, h1, decide_eq_true_eq]

private lemma singleton_interval_weighted_sum_ge {n H : ℕ} [NeZero n] (hn : 3 ≤ n)
    {η : Fin n → ℕ} (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H)
    (hHn : H ≤ n) {h₀ : Fin n} (hh₀ : η h₀ = 0) {ℓ : ℕ}
    (hℓS : ℓ ∈ levelCoordSet h₀ H η) (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n - 1)
    (hnotL : ℓ - 1 ∉ levelCoordSet h₀ H η) (hnotR : ℓ + 1 ∉ levelCoordSet h₀ H η) :
    let S := levelCoordSet h₀ H η; let u := cutPt h₀ ℓ (by omega)
    (1 / 2 : ℝ) * (∑ x ∈ ({u} : Finset (Fin n)) with
          x ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧ η x = H, (η x : ℝ)) -
      (if S.card = 1 ∧ isNeutralSingleton η h₀ H ℓ = true then (1 / 2 : ℝ) * (H : ℝ) else 0) ≤
    ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η u,
      ((η u : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η u).card : ℝ)) *
        levelContrib n η H u y := by
  intro S u; have hu_ge : H ≤ η u := (mem_levelCoordSet_iff h₀ (by omega)).mp hℓS
  have huL_lt : η (leftNb h₀ ℓ hℓ1 (by omega)) < H := by
    have := (le_eta_leftNb_iff ℓ hℓ1 (by omega) H).not.mpr hnotL; omega
  have huR_lt : η (rightNb h₀ ℓ) < H := by
    have := (le_eta_rightNb_iff hh₀ hH ℓ).not.mpr hnotR; omega
  have huf : u ∈ freeVertices (SimpleGraph.cycleGraph n) η :=
    (mem_freeVertices (SimpleGraph.cycleGraph n)).mpr
      ⟨leftNb h₀ ℓ hℓ1 (by omega), adj_leftNb hn h₀ ℓ hℓ1 (by omega), by omega⟩
  have hns_iff := isNeutralSingleton_eq_true_iff (η := η) (h₀ := h₀) (H := H) hℓ1 hℓn
  by_cases hu_gt : H < η u
  · have hnot_neut : ¬ (S.card = 1 ∧ isNeutralSingleton η h₀ H ℓ = true) := by
      rintro ⟨_, hns⟩; rw [hns_iff] at hns; exact (ne_of_gt hu_gt) hns.2.2.2.1
    have hep0 : (∑ x ∈ ({u} : Finset (Fin n)) with
          x ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧ η x = H, (η x : ℝ)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx' := Finset.mem_filter.mp hx; rw [Finset.mem_singleton.mp hx'.1] at hx'; omega
    rw [hep0, mul_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_neut h), sub_zero]
    exact Finset.sum_nonneg fun y hy ↦
      mul_nonneg (by positivity) (levelContrib_nonneg_of_gt hvalid hM hH hh₀ huf hy hu_gt)
  · have hu_eq : η u = H := by omega
    have hfilt : (({u} : Finset (Fin n)).filter fun x ↦
        x ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧ η x = H) = {u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ huf, h ▸ hu_eq⟩⟩
    rw [hfilt, Finset.sum_singleton, hu_eq]
    by_cases hdrop2 : η (leftNb h₀ ℓ hℓ1 (by omega)) ≤ H - 2 ∨
        η (rightNb h₀ ℓ) ≤ H - 2
    · have hnot_neut : ¬ (S.card = 1 ∧ isNeutralSingleton η h₀ H ℓ = true) := by
        rintro ⟨_, hns⟩; rw [hns_iff] at hns; rcases hdrop2 with h1 | h2 <;> omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_neut h), sub_zero]
      have hcard_ne : ((minNeighbors (SimpleGraph.cycleGraph n) η u).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (minNeighbors_nonempty_of_mem_freeVertices _ huf).card_pos.ne'
      have hy_le : ∀ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η u, η y + 2 ≤ H := fun y hy ↦ by
        have hmin := ((mem_minNeighbors _).mp hy).2
        rcases hdrop2 with h1 | h2
        · have := hmin (leftNb h₀ ℓ hℓ1 (by omega)) (adj_leftNb hn h₀ ℓ hℓ1 (by omega)); omega
        · have := hmin (rightNb h₀ ℓ) (adj_rightNb hn h₀ ℓ (by omega)); omega
      obtain ⟨_, _, _, hH_sq⟩ := alpha_algebraic_bounds hH hHn
      have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
      calc (1 / 2 : ℝ) * (H : ℝ) ≤ 60 * ((H : ℝ) * ((n : ℝ) / (H : ℝ)) ^ 2) := by nlinarith
        _ = ∑ _y ∈ minNeighbors (SimpleGraph.cycleGraph n) η u,
              ((H : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η u).card : ℝ)) *
                (60 * ((n : ℝ) / (H : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_ne]
        _ ≤ _ := Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
              (levelContrib_ge_of_eq_of_le_sub_two hvalid hM hH hHn hh₀ huf hy hu_eq (hy_le y hy))
              (by positivity)
    · have hL_eq : η (leftNb h₀ ℓ hℓ1 (by omega)) = H - 1 := by omega
      have hR_eq : η (rightNb h₀ ℓ) = H - 1 := by omega
      have hneut : isNeutralSingleton η h₀ H ℓ = true :=
        hns_iff.mpr ⟨hℓS, hnotL, hnotR, hu_eq, hL_eq, hR_eq⟩
      have hM_eq : minNeighbors (SimpleGraph.cycleGraph n) η u =
          {leftNb h₀ ℓ hℓ1 (by omega), rightNb h₀ ℓ} := by
        ext y; simp only [mem_minNeighbors, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hadj, _⟩ ↦ adj_cutPt_cases hn h₀ ℓ hℓ1 (by omega) hadj, ?_⟩
        rintro (rfl | rfl)
        exacts [⟨adj_leftNb hn h₀ ℓ hℓ1 (by omega), fun z hz ↦ by
            rcases adj_cutPt_cases hn h₀ ℓ hℓ1 (by omega) hz with rfl | rfl <;> omega⟩,
          ⟨adj_rightNb hn h₀ ℓ (by omega), fun z hz ↦ by
            rcases adj_cutPt_cases hn h₀ ℓ hℓ1 (by omega) hz with rfl | rfl <;> omega⟩]
      have hne_lr := leftNb_ne_rightNb hn h₀ ℓ hℓ1 (by omega)
      rw [hM_eq, Finset.sum_pair hne_lr, Finset.card_pair hne_lr]
      obtain ⟨hmult, hdL⟩ := levelContrib_eq_move_one hvalid hn hH hh₀ ℓ hℓ1 (by omega) hu_eq
        (leftNb h₀ ℓ hℓ1 (by omega)) (hM_eq ▸ Finset.mem_insert_self _ _) hL_eq
      obtain ⟨_, hdR⟩ := levelContrib_eq_move_one hvalid hn hH hh₀ ℓ hℓ1 (by omega) hu_eq
        (rightNb h₀ ℓ)
        (hM_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hR_eq
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hdL
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne_lr.symm h)] at hdR
      set R := ((levelSet H η).erase u).val.map fun z ↦ (cutCoord n h₀ z : ℝ)
      have h1 := momentInertia_cons_add_sub (ℓ : ℝ) (-1) R
      have h2 := momentInertia_cons_add_sub (ℓ : ℝ) 1 R
      have hm_pos : (0 : ℝ) < (R.card : ℝ) + 1 := by positivity
      have hcard_R : (R.card : ℝ) + 1 = (S.card : ℝ) := by
        have hc1 : ((ℓ : ℝ) ::ₘ R).card = levelCount H η := by rw [← hmult, card_levelMultisetAt]
        have hc2 : levelCount H η = S.card := by
          rw [levelCount_def]; dsimp only [S, levelCoordSet]
          rw [Finset.card_image_of_injective _ (cutCoord_injective h₀)]
        simp only [Multiset.card_cons] at hc1
        have hcast := (Nat.cast_inj (R := ℝ)).mpr (hc1.trans hc2)
        rw [Nat.cast_add, Nat.cast_one] at hcast; exact hcast
      have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
      by_cases hS1 : S.card = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hS1, hneut⟩)]
        have hinv_le : 1 / ((R.card : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hm_pos.le
        have hsum_nn : 0 ≤ levelContrib n η H (cutPt h₀ ℓ (by omega)) (leftNb h₀ ℓ hℓ1 (by omega)) +
            levelContrib n η H (cutPt h₀ ℓ (by omega)) (rightNb h₀ ℓ) := by
          rw [hdL, hdR]; linarith
        norm_num; nlinarith
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hS1 h.1), sub_zero]
        have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨ℓ, hℓS⟩
        have hS2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 2 ≤ S.card by omega)
        have hinv_le : 1 / ((R.card : ℝ) + 1) ≤ 1 / 2 := by
          rw [hcard_R, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hsum_ge : 1 ≤ levelContrib n η H (cutPt h₀ ℓ (by omega)) (leftNb h₀ ℓ hℓ1 (by omega)) +
            levelContrib n η H (cutPt h₀ ℓ (by omega)) (rightNb h₀ ℓ) := by
          rw [hdL, hdR]; linarith
        norm_num; nlinarith

private lemma endpoint_weighted_floor {n H : ℕ} [NeZero n] (hn : 3 ≤ n) {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H) (hHn : H ≤ n)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n - 1)
    (hp_ge : H ≤ η (cutPt h₀ p (by omega))) {nb : Fin n} (hnb_lt : η nb < H)
    (hnb_mem : nb ∈ minNeighbors (SimpleGraph.cycleGraph n) η (cutPt h₀ p (by omega))) :
    -(5 * (H : ℝ) * ((n : ℝ) / (H : ℝ)) ^ 2) ≤
      (η (cutPt h₀ p (by omega)) : ℝ) * levelContrib n η H (cutPt h₀ p (by omega)) nb := by
  have h5_neg : -(5 * (H : ℝ) * ((n : ℝ) / (H : ℝ)) ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hpf := (mem_freeVertices (SimpleGraph.cycleGraph n) (η := η)).mpr
    ⟨nb, ((mem_minNeighbors (SimpleGraph.cycleGraph n)).mp hnb_mem).1, by omega⟩
  by_cases hp_eq : η (cutPt h₀ p (by omega)) = H
  · by_cases hnb_le : η nb ≤ H - 2
    · have hc :=
        levelContrib_ge_of_eq_of_le_sub_two hvalid hM hH hHn hh₀ hpf hnb_mem hp_eq (by omega)
      have h60 : (0 : ℝ) ≤ 60 * ((n : ℝ) / (H : ℝ)) ^ 2 := by positivity
      exact le_trans h5_neg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    · have hc := levelContrib_ge_of_eq_of_eq_sub_one hvalid hn hH hHn hh₀ p hp1 hpn hp_eq nb
        hnb_mem (by omega)
      rw [hp_eq]; nlinarith
  · exact le_trans h5_neg (mul_nonneg (Nat.cast_nonneg _)
      (levelContrib_nonneg_of_gt hvalid hM hH hh₀ hpf hnb_mem (by omega)))

private lemma endpoint_weighted_big_of_le_sub_two {n H : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H) (hHn : H ≤ n)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) (p : ℕ) (hpn : p ≤ n - 1)
    (hp_ge : H ≤ η (cutPt h₀ p (by omega))) {nb : Fin n}
    (hnb_mem : nb ∈ minNeighbors (SimpleGraph.cycleGraph n) η (cutPt h₀ p (by omega)))
    (hnb_le : η nb ≤ H - 2) :
    60 * (H : ℝ) * ((n : ℝ) / (H : ℝ)) ^ 2 ≤
      (η (cutPt h₀ p (by omega)) : ℝ) * levelContrib n η H (cutPt h₀ p (by omega)) nb := by
  have hpf := (mem_freeVertices (SimpleGraph.cycleGraph n) (η := η)).mpr
    ⟨nb, ((mem_minNeighbors (SimpleGraph.cycleGraph n)).mp hnb_mem).1, by omega⟩
  have hp_cast : (H : ℝ) ≤ (η (cutPt h₀ p (by omega)) : ℝ) := by exact_mod_cast hp_ge
  by_cases hp_eq : η (cutPt h₀ p (by omega)) = H
  · have hc := levelContrib_ge_of_eq_of_le_sub_two hvalid hM hH hHn hh₀ hpf hnb_mem hp_eq (by omega)
    rw [hp_eq]; nlinarith
  · have hc := levelContrib_ge_alpha_of_gt_of_le_sub_two hvalid hM hH hh₀ hpf hnb_mem
      (by omega) (by omega)
    rw [levelAlpha_def] at hc; have hnn : (0 : ℝ) ≤ ((n : ℝ) / (H : ℝ)) ^ 2 := by positivity
    have hc' : 60 * ((n : ℝ) / (H : ℝ)) ^ 2 ≤ levelContrib n η H (cutPt h₀ p (by omega)) nb := by
      linarith
    have hc'' := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg H)
    have h_mono := mul_le_mul_of_nonneg_right hp_cast (by linarith); linarith

private lemma nonsingleton_interval_weighted_sum_ge {n H : ℕ} [NeZero n] (hn : 3 ≤ n)
    {η : Fin n → ℕ} (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H)
    (hHn : H ≤ n) {h₀ : Fin n} (hh₀ : η h₀ = 0) {ℓ r : ℕ}
    (hspec : IsMaxInterval (levelCoordSet h₀ H η) ℓ r) (hℓr : ℓ < r)
    (hℓ1 : 1 ≤ ℓ) (hrn : r ≤ n - 1) :
    let u := cutPt h₀ ℓ (by omega); let w := cutPt h₀ r (by omega)
    (1 / 2 : ℝ) * (∑ x ∈ ({u, w} : Finset (Fin n)) with
          x ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧ η x = H, (η x : ℝ)) +
      (H : ℝ) * ((r - ℓ : ℕ) : ℝ) ≤
    ∑ x ∈ ({u, w} : Finset (Fin n)), ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
      ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
        levelContrib n η H x y := by
  intro u w; set S := levelCoordSet h₀ H η
  have hℓS := hspec.2.1 (Finset.left_mem_Icc.mpr hspec.1)
  have hrS := hspec.2.1 (Finset.right_mem_Icc.mpr hspec.1)
  have hu_ge : H ≤ η (cutPt h₀ ℓ (by omega)) := (mem_levelCoordSet_iff h₀ (by omega)).mp hℓS
  have hw_ge : H ≤ η (cutPt h₀ r (by omega)) := (mem_levelCoordSet_iff h₀ (by omega)).mp hrS
  have huw : u ≠ w := fun heq ↦ by
    have hc := congrArg (cutCoord n h₀) heq
    dsimp only [u, w] at hc; rw [cutCoord_cutPt, cutCoord_cutPt] at hc; omega
  have huL_lt : η (leftNb h₀ ℓ hℓ1 (by omega)) < H := by
    have := (le_eta_leftNb_iff ℓ hℓ1 (by omega) H).not.mpr hspec.2.2.1; omega
  have hwR_lt : η (rightNb h₀ r) < H := by
    have := (le_eta_rightNb_iff hh₀ hH r).not.mpr hspec.2.2.2; omega
  have hℓ1_in : ℓ + 1 ∈ S := hspec.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hr1_in : r - 1 ∈ S := hspec.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨huf, hMu⟩ :=
    minNeighbors_eq_singleton_left hn ℓ hℓ1 (by omega) (by have := hn; omega) hℓS hspec.2.2.1 hℓ1_in
  obtain ⟨hwf, hMw⟩ :=
    minNeighbors_eq_singleton_right hn hh₀ hH r (by omega) hrn hrS hr1_in hspec.2.2.2
  rw [Finset.sum_pair huw]; dsimp only [u, w]
  have hep_le : (∑ x ∈ ({cutPt h₀ ℓ (by omega), cutPt h₀ r (by omega)} : Finset (Fin n)) with
        x ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧ η x = H, (η x : ℝ)) ≤
      (if η (cutPt h₀ ℓ (by omega)) = H then (H : ℝ) else 0) +
        (if η (cutPt h₀ r (by omega)) = H then (H : ℝ) else 0) := by
    rw [Finset.sum_filter, Finset.sum_pair (show cutPt h₀ ℓ _ ≠ cutPt h₀ r _ from huw)]
    refine add_le_add ?_ ?_ <;> (split_ifs with h1 h2 <;> simp_all)
  rw [hMu, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one,
    hMw, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  have huL_mem := hMu ▸ Finset.mem_singleton_self (leftNb h₀ ℓ hℓ1 (by omega))
  have hwR_mem := hMw ▸ Finset.mem_singleton_self (rightNb h₀ r)
  have hdiam_rl : ((r - ℓ : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (H : ℝ)) ^ 2 := by
    have hd := cor_diameter hvalid hH hh₀ (mem_levelSet.mpr hu_ge) (mem_levelSet.mpr hw_ge)
    rw [cutCoord_cutPt, cutCoord_cutPt] at hd
    have hsub_cast : ((r - ℓ : ℕ) : ℝ) = (r : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
    have habs_eq : |(ℓ : ℝ) - (r : ℝ)| = (r : ℝ) - (ℓ : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (by rw [← hsub_cast]; exact Nat.cast_nonneg _)]
    rw [habs_eq, ← hsub_cast, mul_div_assoc] at hd
    obtain ⟨hq, _, _, _⟩ := alpha_algebraic_bounds hH hHn
    have hq2 : (n : ℝ) / (H : ℝ) ≤ ((n : ℝ) / (H : ℝ)) ^ 2 := by nlinarith only [hq]
    linarith only [hd, hq2]
  obtain ⟨_, _, _, hH_sq⟩ := alpha_algebraic_bounds hH hHn
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have hH_rl : (H : ℝ) * ((r - ℓ : ℕ) : ℝ) ≤ 2 * (H : ℝ) * ((n : ℝ) / (H : ℝ)) ^ 2 :=
    by have h1 := mul_le_mul_of_nonneg_left hdiam_rl hH_nn; linarith
  have h_u_floor := endpoint_weighted_floor hn hvalid hM hH hHn hh₀ ℓ hℓ1 (by omega) hu_ge
    huL_lt huL_mem
  have h_w_floor := endpoint_weighted_floor hn hvalid hM hH hHn hh₀ r (by omega) hrn hw_ge
    hwR_lt hwR_mem
  have hep_2H : (if η (cutPt h₀ ℓ (by omega)) = H then (H : ℝ) else 0) +
      (if η (cutPt h₀ r (by omega)) = H then (H : ℝ) else 0) ≤ 2 * (H : ℝ) := by
    split_ifs <;> linarith
  by_cases huL_le2 : η (leftNb h₀ ℓ hℓ1 (by omega)) ≤ H - 2
  · exact le_trans (by linarith) (add_le_add (endpoint_weighted_big_of_le_sub_two hvalid hM hH hHn
      hh₀ ℓ (by omega) hu_ge huL_mem huL_le2) h_w_floor)
  · by_cases hwR_le2 : η (rightNb h₀ r) ≤ H - 2
    · exact le_trans (by linarith) (add_le_add h_u_floor (endpoint_weighted_big_of_le_sub_two
        hvalid hM hH hHn hh₀ r hrn hw_ge hwR_mem hwR_le2))
    · have huL_eq : η (leftNb h₀ ℓ hℓ1 (by omega)) = H - 1 := by omega
      have hwR_eq : η (rightNb h₀ r) = H - 1 := by omega
      have huR_ge : H ≤ η (rightNb h₀ ℓ) :=
        (le_eta_rightNb_iff hh₀ hH ℓ).mpr hℓ1_in
      have hwL_ge : H ≤ η (leftNb h₀ r (by omega) hrn) :=
        (le_eta_leftNb_iff r (by omega) hrn H).mpr hr1_in
      have hcard2 : 2 ≤ levelCount H η := by
        rw [levelCount_def]
        calc 2 = ({u, w} : Finset (Fin n)).card := (Finset.card_pair huw).symm
          _ ≤ (levelSet H η).card := Finset.card_le_card fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              exacts [mem_levelSet.mpr hu_ge,
                (Finset.mem_singleton.mp hz') ▸ mem_levelSet.mpr hw_ge]
      have hm_pos : (0 : ℝ) < (levelCount H η : ℝ) := by positivity
      have hm2 : (2 : ℝ) ≤ (levelCount H η : ℝ) := by exact_mod_cast hcard2
      have hinv_le : 1 / (levelCount H η : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      have hsub_cast : ((r - ℓ : ℕ) : ℝ) = (r : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
      have hu_nn := levelContrib_nonneg_of_gt hvalid hM hH hh₀ huf huL_mem
      have hw_nn := levelContrib_nonneg_of_gt hvalid hM hH hh₀ hwf hwR_mem
      have hu_cast : (H : ℝ) ≤ (η (cutPt h₀ ℓ (by omega)) : ℝ) := by exact_mod_cast hu_ge
      have hw_cast : (H : ℝ) ≤ (η (cutPt h₀ r (by omega)) : ℝ) := by exact_mod_cast hw_ge
      have hHrl_nn : (0 : ℝ) ≤ (H : ℝ) * ((r - ℓ : ℕ) : ℝ) := mul_nonneg hH_nn (Nat.cast_nonneg _)
      by_cases hor : η (cutPt h₀ ℓ (by omega)) = H ∨ η (cutPt h₀ r (by omega)) = H
      · have htwo := two_sided_of_one_eq hvalid hn hH hh₀ hℓr hℓ1 hrn hu_ge hw_ge
          huL_eq huR_ge hwL_ge hwR_eq
        have htwo' : 2 * ((r - ℓ : ℕ) : ℝ) + 1 ≤
            levelContrib n η H (cutPt h₀ ℓ (by omega)) (leftNb h₀ ℓ hℓ1 (by omega)) +
              levelContrib n η H (cutPt h₀ r (by omega)) (rightNb h₀ r) := by
          rw [hsub_cast]; linarith
        have hH_two := mul_le_mul_of_nonneg_left htwo' hH_nn; rw [mul_add, mul_one] at hH_two
        by_cases hu_eq : η (cutPt h₀ ℓ (by omega)) = H <;>
          by_cases hw_eq : η (cutPt h₀ r (by omega)) = H
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hu_eq),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hw_eq)] at hep_le
          rw [hu_eq, hw_eq]; linarith
        · have hw_prod := mul_le_mul_of_nonneg_right hw_cast (hw_nn (by omega))
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hu_eq),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hw_eq h)] at hep_le
          rw [hu_eq]; linarith
        · have hu_prod := mul_le_mul_of_nonneg_right hu_cast (hu_nn (by omega))
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu_eq h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hw_eq)] at hep_le
          rw [hw_eq]; linarith
        · omega
      · have hu_gt : H < η (cutPt h₀ ℓ (by omega)) := by omega
        have hw_gt : H < η (cutPt h₀ r (by omega)) := by omega
        have hH_two := mul_le_mul_of_nonneg_left (two_sided_of_gt_gt hvalid hn hH hh₀ hℓr hℓ1
          hrn hu_gt hw_gt huL_eq huR_ge hwL_ge hwR_eq) hH_nn
        have hu_prod := mul_le_mul_of_nonneg_right hu_cast (hu_nn hu_gt)
        have hw_prod := mul_le_mul_of_nonneg_right hw_cast (hw_nn hw_gt)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hor (Or.inl h)),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hor (Or.inr h))] at hep_le
        linarith

private lemma interval_weighted_sum_ge {n H : ℕ} [NeZero n] (hn : 3 ≤ n) {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) (hH : 2 ≤ H) (hHn : H ≤ n)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) {ℓ : ℕ}
    (hℓ : ℓ ∈ (levelCoordSet h₀ H η).filter fun q ↦ q - 1 ∉ levelCoordSet h₀ H η) :
    let S := levelCoordSet h₀ H η; let r := intervalRight S ℓ
    (1 / 2 : ℝ) * (∑ x ∈ bndVertsOf S h₀ ℓ with
          x ∈ freeVertices (SimpleGraph.cycleGraph n) η ∧ η x = H, (η x : ℝ)) +
      (H : ℝ) * ((r - ℓ : ℕ) : ℝ) -
      (if S.card = 1 ∧ isNeutralSingleton η h₀ H ℓ = true then (1 / 2 : ℝ) * (H : ℝ) else 0) ≤
    ∑ x ∈ bndVertsOf S h₀ ℓ, ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
      ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
        levelContrib n η H x y := by
  intro S r
  have hspec := intervalRight_spec (fun q hq ↦ (levelCoordSet_bounds hh₀ hH hq).1)
    (fun q hq ↦ (levelCoordSet_bounds hh₀ hH hq).2) hℓ
  have hℓS := (Finset.mem_filter.mp hℓ).1; have hrS := hspec.2.1 (Finset.right_mem_Icc.mpr hspec.1)
  have hℓ1 := (levelCoordSet_bounds hh₀ hH hℓS).1; have hℓn := (levelCoordSet_bounds hh₀ hH hℓS).2
  have hrn := (levelCoordSet_bounds hh₀ hH hrS).2
  have hlt_pair : ℓ < n ∧ intervalRight S ℓ < n :=
    ⟨by have := hn; omega, by have := hn; dsimp only [S]; omega⟩
  rw [show bndVertsOf S h₀ ℓ = if ℓ = r then {cutPt h₀ ℓ hlt_pair.1}
      else {cutPt h₀ ℓ hlt_pair.1, cutPt h₀ r hlt_pair.2} by
    dsimp only [bndVertsOf, r]; rw [dite_eq_left_of_eq_true (eq_true hlt_pair)]]
  rcases Nat.eq_or_lt_of_le hspec.1 with hlr_eq | hlr_lt
  · have hrl0 : r - ℓ = 0 := by dsimp only [r, S]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlr_eq), Finset.sum_singleton, hrl0,
      Nat.cast_zero, mul_zero, add_zero]
    exact singleton_interval_weighted_sum_ge hn hvalid hM hH hHn hh₀ hℓS hℓ1 hℓn
      hspec.2.2.1 (hlr_eq ▸ hspec.2.2.2)
  · have hnot_neut : ¬ (S.card = 1 ∧ isNeutralSingleton η h₀ H ℓ = true) := by
      rintro ⟨_, hns⟩; have hns' := (isNeutralSingleton_eq_true_iff hℓ1 hℓn).mp hns
      exact hns'.2.2.1 (hspec.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hne : ℓ ≠ r := by dsimp only [r, S]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_neut h), sub_zero]
    exact nonsingleton_interval_weighted_sum_ge hn hvalid hM hH hHn hh₀ hspec hlr_lt hℓ1 hrn

private lemma neutralSingleton_prev_level_surplus {n H : ℕ} [NeZero n] (hn : 3 ≤ n)
    {η : Fin n → ℕ} (hvalid : IsValidPileState n η) (hM : 1 < holeCount η)
    {h₀ : Fin n} (hh₀ : η h₀ = 0) (hH : 2 ≤ H) (hcard1 : (levelCoordSet h₀ H η).card = 1)
    {ℓ : ℕ} (hneut : isNeutralSingleton η h₀ H ℓ = true) :
    3 ≤ H ∧ (1 / 2 : ℝ) * (H : ℝ) ≤
      ∑ ℓ' ∈ (levelCoordSet h₀ (H - 1) η).filter fun q ↦ q - 1 ∉ levelCoordSet h₀ (H - 1) η,
        ((H - 1 : ℕ) : ℝ) * ((intervalRight (levelCoordSet h₀ (H - 1) η) ℓ' - ℓ' : ℕ) : ℝ) := by
  have hbnds : 1 ≤ ℓ ∧ ℓ ≤ n - 1 := by
    by_contra hnot; dsimp only [isNeutralSingleton] at hneut
    rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hneut; simp at hneut
  obtain ⟨hp1, hpn⟩ := hbnds
  obtain ⟨_, _, _, hu_eq, hL_eq, hR_eq⟩ := (isNeutralSingleton_eq_true_iff hp1 hpn).mp hneut
  let u := cutPt h₀ ℓ (by omega)
  have hlevel_eq : levelSet H η = {u} := by
    have hcard_l : (levelSet H η).card = 1 := by
      rw [← Finset.card_image_of_injective (levelSet H η) (cutCoord_injective h₀)]; exact hcard1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard_l
    have hu_in : u ∈ levelSet H η := mem_levelSet.mpr (by dsimp only [u]; omega)
    rw [hv, Finset.mem_singleton] at hu_in; rw [hv, hu_in]
  have hH3 : 3 ≤ H := by
    by_contra hlt; have hH2 : H = 2 := by omega
    have hhc := holeCount_eq_sum_sub_one ((isValidPileState_def n η).mp hvalid).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hhc
    have hrest : (∑ v ∈ Finset.univ.erase u, (η v - 1)) = 0 := Finset.sum_eq_zero fun v hv ↦ by
      have hv_not : v ∉ levelSet H η := by
        rw [hlevel_eq, Finset.mem_singleton]; exact Finset.ne_of_mem_erase hv
      rw [mem_levelSet] at hv_not; omega
    rw [hrest, add_zero, hu_eq, hH2] at hhc; omega
  refine ⟨hH3, ?_⟩; set S' := levelCoordSet h₀ (H - 1) η
  have hpred_in : ℓ - 1 ∈ S' := by rw [← le_eta_leftNb_iff ℓ hp1 hpn (H - 1)]; omega
  have hsucc_in : ℓ + 1 ∈ S' := by rw [← le_eta_rightNb_iff hh₀ (by omega) ℓ]; omega
  have hℓ_in_S' : ℓ ∈ S' := (mem_levelCoordSet_iff h₀ (by omega)).mpr (by omega)
  obtain ⟨ℓ', hℓ'_mem, hpred_mem⟩ :=
    (mem_iff_exists_leftEnd (fun _ hq ↦ (levelCoordSet_bounds hh₀ (by omega) hq).1)
      (fun _ hq ↦ (levelCoordSet_bounds hh₀ (by omega) hq).2) (ℓ - 1)).mp hpred_in
  have hspec' := intervalRight_spec (fun _ hq ↦ (levelCoordSet_bounds hh₀ (by omega) hq).1)
    (fun _ hq ↦ (levelCoordSet_bounds hh₀ (by omega) hq).2) hℓ'_mem
  obtain ⟨hℓ'_le, hpred_le_r'⟩ := Finset.mem_Icc.mp hpred_mem
  change ℓ - 1 ≤ intervalRight S' ℓ' at hpred_le_r'
  have hr'_ge : ℓ + 1 ≤ intervalRight S' ℓ' := by
    by_contra hlt
    rcases (show intervalRight S' ℓ' = ℓ - 1 ∨ intervalRight S' ℓ' = ℓ by omega) with heq | heq
    exacts [hspec'.2.2.2 ((by omega : intervalRight S' ℓ' + 1 = ℓ).symm ▸ hℓ_in_S'),
      hspec'.2.2.2 ((by omega : intervalRight S' ℓ' + 1 = ℓ + 1).symm ▸ hsucc_in)]
  have hlen2 : (2 : ℝ) ≤ ((intervalRight S' ℓ' - ℓ' : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ intervalRight S' ℓ' - ℓ' by omega)
  have hH1_pos : (0 : ℝ) ≤ ((H - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hH_sub : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hH3_real : (3 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH3
  exact le_trans (by nlinarith) (Finset.single_le_sum
    (f := fun q ↦ ((H - 1 : ℕ) : ℝ) * ((intervalRight S' q - q : ℕ) : ℝ))
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hℓ'_mem)

private lemma per_level_drift_bound {n H : ℕ} [NeZero n] (hn : 3 ≤ n) {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) {h₀ : Fin n} (hh₀ : η h₀ = 0)
    (hH2 : 2 ≤ H) (hHn : H ≤ n) :
    let Gc := SimpleGraph.cycleGraph n; let S := levelCoordSet h₀ H η
    (1 / 2 : ℝ) * (∑ x ∈ freeVertices Gc η with η x = H, (η x : ℝ)) +
      (∑ ℓ ∈ S.filter fun q ↦ q - 1 ∉ S, (H : ℝ) * ((intervalRight S ℓ - ℓ : ℕ) : ℝ)) -
      (if hasNeutralSingleton η h₀ H = true then (1 / 2 : ℝ) * (H : ℝ) else 0) ≤
    ∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
      ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * levelContrib n η H x y := by
  intro Gc S; set L := S.filter fun q ↦ q - 1 ∉ S
  have hpos_S : ∀ q ∈ S, 1 ≤ q := fun _ hq ↦ (levelCoordSet_bounds hh₀ hH2 hq).1
  have hb_S : ∀ q ∈ S, q ≤ n - 1 := fun _ hq ↦ (levelCoordSet_bounds hh₀ hH2 hq).2
  have hbnd_sub_icc : ∀ ℓ ∈ L, ∀ x ∈ bndVertsOf S h₀ ℓ,
      cutCoord n h₀ x ∈ Finset.Icc ℓ (intervalRight S ℓ) := by
    intro ℓ hℓ x hx; have hspec := intervalRight_spec hpos_S hb_S hℓ
    rw [bndVertsOf] at hx; split_ifs at hx with hlt heq
    · rw [Finset.mem_singleton.mp hx, cutCoord_cutPt]; exact Finset.left_mem_Icc.mpr hspec.1
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      exacts [by rw [cutCoord_cutPt]; exact Finset.left_mem_Icc.mpr hspec.1,
        by rw [Finset.mem_singleton.mp hx', cutCoord_cutPt]; exact Finset.right_mem_Icc.mpr hspec.1]
    · simp at hx
  have hbnd_disj : (L : Set ℕ).PairwiseDisjoint (bndVertsOf S h₀) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    exact Finset.disjoint_left.mp (pairwiseDisjoint_intervals hpos_S hb_S hℓ₁ hℓ₂ hne)
      (hbnd_sub_icc ℓ₁ (Finset.mem_coe.mp hℓ₁) x hx₁)
      (hbnd_sub_icc ℓ₂ (Finset.mem_coe.mp hℓ₂) x hx₂)
  let U := L.biUnion (bndVertsOf S h₀)
  have hU_sub : U ⊆ freeVertices Gc η := by
    intro x hx; obtain ⟨ℓ, hℓ, hxb⟩ := Finset.mem_biUnion.mp hx
    have hspec := intervalRight_spec hpos_S hb_S hℓ
    have hℓ1 := hpos_S ℓ (Finset.mem_filter.mp hℓ).1; have hℓn := hb_S ℓ (Finset.mem_filter.mp hℓ).1
    have hrn := hb_S _ (hspec.2.1 (Finset.right_mem_Icc.mpr hspec.1))
    have hu_ge : H ≤ η (cutPt h₀ ℓ (by have := hn; omega)) :=
      (mem_levelCoordSet_iff h₀ _).mp (Finset.mem_filter.mp hℓ).1
    have hw_ge : H ≤ η (cutPt h₀ (intervalRight S ℓ) (by have := hn; omega)) :=
      (mem_levelCoordSet_iff h₀ _).mp (hspec.2.1 (Finset.right_mem_Icc.mpr hspec.1))
    have huL_lt : η (leftNb h₀ ℓ hℓ1 hℓn) < H := by
      have := (le_eta_leftNb_iff ℓ hℓ1 hℓn H).not.mpr hspec.2.2.1; omega
    have hwR_lt : η (rightNb h₀ (intervalRight S ℓ)) < H := by
      have := (le_eta_rightNb_iff hh₀ hH2 (intervalRight S ℓ)).not.mpr hspec.2.2.2; omega
    rw [bndVertsOf] at hxb; split_ifs at hxb with hlt heq
    · rw [Finset.mem_singleton.mp hxb]
      exact (mem_freeVertices _).mpr ⟨leftNb h₀ ℓ hℓ1 hℓn, adj_leftNb hn h₀ ℓ hℓ1 hℓn, by omega⟩
    · rcases Finset.mem_insert.mp hxb with rfl | hx'
      · exact (mem_freeVertices _).mpr ⟨leftNb h₀ ℓ hℓ1 hℓn, adj_leftNb hn h₀ ℓ hℓ1 hℓn, by omega⟩
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_freeVertices _).mpr ⟨rightNb h₀ (intervalRight S ℓ),
          adj_rightNb hn h₀ (intervalRight S ℓ) hrn, by omega⟩
    · simp at hxb
  have hmem_U_of_eq : ∀ x ∈ freeVertices Gc η, η x = H → x ∈ U := by
    intro x hxf hxH
    have hxS : cutCoord n h₀ x ∈ S := Finset.mem_image.mpr ⟨x, mem_levelSet.mpr (by omega), rfl⟩
    obtain ⟨ℓ, hℓ, hp_in⟩ := (mem_iff_exists_leftEnd hpos_S hb_S _).mp hxS
    have hspec := intervalRight_spec hpos_S hb_S hℓ
    have hℓ_in := hspec.2.1 (Finset.left_mem_Icc.mpr hspec.1)
    have hr_in := hspec.2.1 (Finset.right_mem_Icc.mpr hspec.1)
    have hx_bounds := levelCoordSet_bounds hh₀ hH2 hxS
    obtain ⟨hℓ_le_x, hx_le_r⟩ := Finset.mem_Icc.mp hp_in
    have hx_eq : x = cutPt h₀ (cutCoord n h₀ x) (cutCoord_lt n h₀ x) := (cutPt_cutCoord h₀ x).symm
    have h_end : cutCoord n h₀ x = ℓ ∨ cutCoord n h₀ x = intervalRight S ℓ := by
      by_contra hmid; have hc1 := hx_bounds.1; have hcn := hx_bounds.2
      have h1 : cutCoord n h₀ x - 1 ∈ S := hspec.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h2 : cutCoord n h₀ x + 1 ∈ S := hspec.2.1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      obtain ⟨y, hy_adj, hy_lt⟩ := (mem_freeVertices _).mp hxf; rw [hx_eq] at hy_adj hy_lt hxH
      rcases adj_cutPt_cases hn h₀ (cutCoord n h₀ x) hc1 hcn hy_adj with hy_eq | hy_eq
      · rw [hy_eq] at hy_lt; have := (le_eta_leftNb_iff (cutCoord n h₀ x) hc1 hcn H).mpr h1; omega
      · rw [hy_eq] at hy_lt
        have := (le_eta_rightNb_iff hh₀ hH2 (cutCoord n h₀ x)).mpr h2; omega
    refine Finset.mem_biUnion.mpr ⟨ℓ, hℓ, ?_⟩; rw [bndVertsOf]; split_ifs with hlt heq
    · rw [Finset.mem_singleton, hx_eq]; congr 1; omega
    · rcases h_end with h1 | h2
      exacts [Finset.mem_insert.mpr (Or.inl (by rw [hx_eq]; congr 1)),
        Finset.mem_insert_of_mem (by rw [Finset.mem_singleton, hx_eq]; congr 1)]
    · exact False.elim (hlt ⟨by have := hn; have := hpos_S ℓ hℓ_in; omega,
        by have := hn; have := hb_S _ hr_in; omega⟩)
  have hfilt_eq : (∑ x ∈ freeVertices Gc η with η x = H, (η x : ℝ)) =
      ∑ ℓ ∈ L, ∑ x ∈ bndVertsOf S h₀ ℓ with x ∈ freeVertices Gc η ∧ η x = H, (η x : ℝ) := by
    have hset_eq : ((freeVertices Gc η).filter fun x ↦ η x = H) =
        U.filter fun x ↦ x ∈ freeVertices Gc η ∧ η x = H := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hxf, hxH⟩ ↦ ⟨hmem_U_of_eq x hxf hxH, hxf, hxH⟩, fun ⟨_, hxf, hxH⟩ ↦ ⟨hxf, hxH⟩⟩
    rw [hset_eq, Finset.sum_filter, Finset.sum_biUnion hbnd_disj]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  have hneut_sum :
      (∑ ℓ ∈ L, if S.card = 1 ∧ isNeutralSingleton η h₀ H ℓ = true then
          (1 / 2 : ℝ) * (H : ℝ) else 0) ≤
      if hasNeutralSingleton η h₀ H = true then (1 / 2 : ℝ) * (H : ℝ) else 0 := by
    by_cases hex : hasNeutralSingleton η h₀ H = true
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hex)]
      have hex' := hex; rw [hasNeutralSingleton, decide_eq_true_eq] at hex'
      obtain ⟨hS1, ℓ₀, hℓ₀m⟩ := hex'; have hℓ₀L := (Finset.mem_filter.mp hℓ₀m).1
      have hL_sub : L ⊆ {ℓ₀} := fun q hq ↦ by
        obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hS1
        have h1 : q ∈ S := (Finset.mem_filter.mp hq).1
        have h2 : ℓ₀ ∈ S := (Finset.mem_filter.mp hℓ₀L).1
        dsimp only [S] at h1 h2; rw [hs₀, Finset.mem_singleton] at h1 h2
        rw [Finset.mem_singleton, h1, h2]
      have hH_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (H : ℝ) := by positivity
      calc _ ≤ ∑ _ℓ ∈ ({ℓ₀} : Finset ℕ),
              if S.card = 1 ∧ isNeutralSingleton η h₀ H _ℓ = true then
                (1 / 2 : ℝ) * (H : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun _ _ _ ↦ by
              split_ifs <;> [exact hH_nn; exact le_rfl]
        _ ≤ (1 / 2 : ℝ) * (H : ℝ) := by
            rw [Finset.sum_singleton]; split_ifs <;> [exact le_rfl; exact hH_nn]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)]
      exact le_of_eq (Finset.sum_eq_zero fun ℓ hℓ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <|
        hex (by rw [hasNeutralSingleton, decide_eq_true_eq]
                exact ⟨h.1, ℓ, Finset.mem_filter.mpr ⟨hℓ, h.2⟩⟩))
  have hsum_intervals : (∑ ℓ ∈ L, ((1 / 2 : ℝ) * (∑ x ∈ bndVertsOf S h₀ ℓ with
            x ∈ freeVertices Gc η ∧ η x = H, (η x : ℝ)) +
          (H : ℝ) * ((intervalRight S ℓ - ℓ : ℕ) : ℝ) -
          (if S.card = 1 ∧ isNeutralSingleton η h₀ H ℓ = true then (1 / 2 : ℝ) * (H : ℝ) else 0))) ≤
      ∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
        ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * levelContrib n η H x y := by
    calc _ ≤ ∑ x ∈ U, ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * levelContrib n η H x y := by
          rw [Finset.sum_biUnion hbnd_disj]
          exact Finset.sum_le_sum fun ℓ hℓ ↦ interval_weighted_sum_ge hn hvalid hM hH2 hHn hh₀ hℓ
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun x hxf hxnot ↦
            Finset.sum_nonneg fun y hy ↦ mul_nonneg (by positivity) (by
              rcases lt_or_gt_of_ne (fun hxH : η x = H ↦ hxnot (hmem_U_of_eq x hxf hxH)) with
                hxlt | hxgt
              exacts [le_of_eq (levelContrib_eq_zero_of_lt hvalid hM hH2 hh₀ hxf hy hxlt).symm,
                levelContrib_nonneg_of_gt hvalid hM hH2 hh₀ hxf hy hxgt])
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_intervals
  rw [← Finset.mul_sum, ← hfilt_eq] at hsum_intervals
  exact le_trans (sub_le_sub_left hneut_sum _) hsum_intervals

private lemma exists_zero_vertex {n : ℕ} {η : Fin n → ℕ} (hM : 1 < holeCount η) :
    ∃ h₀ : Fin n, η h₀ = 0 :=
  have ⟨h₀, hm⟩ := (Finset.card_pos.mp (by rw [← holeCount_def]; omega) :
    (Finset.univ.filter fun v : Fin n ↦ η v = 0).Nonempty)
  ⟨h₀, (Finset.mem_filter.mp hm).2⟩

end HighLevelAccounting

/-- High-level potential accounting (`\label{lem:drift}`, lines 333–393): for any valid
configuration `η` with `1 < holeCount η`, the weighted sum of `Δ_high(x, y)` over all transition
atoms `(x, y)` is at least `(1 / 6)` times the total weight of free vertices of height at least
`2`. -/
theorem deltaHigh_weighted_sum_ge {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) :
    (1 / 6 : ℝ) *
        ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η with 2 ≤ η x, (η x : ℝ) ≤
      ∑ x ∈ freeVertices (SimpleGraph.cycleGraph n) η,
        ∑ y ∈ minNeighbors (SimpleGraph.cycleGraph n) η x,
          ((η x : ℝ) / ((minNeighbors (SimpleGraph.cycleGraph n) η x).card : ℝ)) *
            deltaHigh n η x y := by
  let Gc := SimpleGraph.cycleGraph n
  have hn : 3 ≤ n := three_le_of_isValid_one_lt_holeCount hvalid hM
  have : NeZero n := ⟨by omega⟩
  have hmass : totalParticles η = n := ((isValidPileState_def n η).mp hvalid).1
  have htot_n : ∑ v : Fin n, η v = n := totalParticles_def η ▸ hmass
  obtain ⟨h₀, hh₀⟩ := exists_zero_vertex hM
  let ep : ℕ → ℝ := fun H ↦ (1 / 2 : ℝ) * (∑ x ∈ freeVertices Gc η with η x = H, (η x : ℝ))
  let surp : ℕ → ℝ := fun H ↦
    ∑ ℓ ∈ (levelCoordSet h₀ H η).filter fun q ↦ q - 1 ∉ levelCoordSet h₀ H η,
      (H : ℝ) * ((intervalRight (levelCoordSet h₀ H η) ℓ - ℓ : ℕ) : ℝ)
  let pen : ℕ → ℝ := fun H ↦ if hasNeutralSingleton η h₀ H = true then (1 / 2 : ℝ) * (H : ℝ) else 0
  have hpen2 : pen 2 = 0 := by
    dsimp only [pen]; split_ifs with hex
    · rw [hasNeutralSingleton, decide_eq_true_eq] at hex; obtain ⟨hS1, ℓ, hℓm⟩ := hex
      have := (neutralSingleton_prev_level_surplus hn hvalid hM hh₀ le_rfl hS1
        (Finset.mem_filter.mp hℓm).2).1; omega
    · rfl
  have hpen_le : ∀ H ∈ Finset.Icc 3 n, pen H ≤ surp (H - 1) := fun H hH ↦ by
    simp only [Finset.mem_Icc] at hH; dsimp only [pen]; split_ifs with hex
    · rw [hasNeutralSingleton, decide_eq_true_eq] at hex; obtain ⟨hS1, ℓ, hℓm⟩ := hex
      exact (neutralSingleton_prev_level_surplus hn hvalid hM hh₀ (by omega) hS1
        (Finset.mem_filter.mp hℓm).2).2
    · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpen_sum : ∑ H ∈ Finset.Icc 2 n, pen H ≤ ∑ H ∈ Finset.Icc 2 n, surp H := by
    have hsplit : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), hpen2, zero_add]
    calc _ ≤ ∑ H ∈ Finset.Icc 3 n, surp (H - 1) := Finset.sum_le_sum hpen_le
      _ = ∑ H ∈ Finset.Icc 2 (n - 1), surp H := Finset.sum_bij (fun H _ ↦ H - 1)
          (fun _ hH ↦ by simp only [Finset.mem_Icc] at hH ⊢; omega)
          (fun _ h₁ _ h₂ _ ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
          (fun b hb ↦ by
            simp only [Finset.mem_Icc] at hb
            exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
      _ ≤ ∑ H ∈ insert 2 (Finset.Icc 3 n), surp H := by
          rw [← hsplit]; exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hsum_levels : (∑ H ∈ Finset.Icc 2 n, ep H) + (∑ H ∈ Finset.Icc 2 n, surp H) -
        (∑ H ∈ Finset.Icc 2 n, pen H) ≤
      ∑ H ∈ Finset.Icc 2 n, ∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
        ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * levelContrib n η H x y := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib] using
      Finset.sum_le_sum fun H (hH : H ∈ Finset.Icc 2 n) ↦
        per_level_drift_bound hn hvalid hM hh₀ (Finset.mem_Icc.mp hH).1 (Finset.mem_Icc.mp hH).2
  have hep_total : (∑ H ∈ Finset.Icc 2 n, ep H) =
      (1 / 2 : ℝ) * ∑ x ∈ freeVertices Gc η with 2 ≤ η x, (η x : ℝ) := by
    dsimp only [ep]; rw [← Finset.mul_sum]; congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ η x)
      (t := Finset.Icc 2 n) (s := (freeVertices Gc η).filter fun x ↦ 2 ≤ η x)]
    · refine Finset.sum_congr rfl fun H hH ↦ ?_
      have hH2 := (Finset.mem_Icc.mp hH).1; rw [Finset.filter_filter]
      exact Finset.sum_congr
        (Finset.filter_congr fun x _ ↦ ⟨fun h ↦ ⟨by omega, h⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl
    · intro x hx
      have h1 : η x ≤ ∑ v : Fin n, η v :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
      rw [htot_n] at h1; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx).2, h1⟩
  have hsum_nn : 0 ≤ ∑ x ∈ freeVertices Gc η with 2 ≤ η x, (η x : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [sum_deltaHigh_eq_sum_levels hmass]; linarith

/-- Full one-step Drift Lemma (`\label{lem:drift}`, lines 333–448): whenever `IsValidPileState n η`
and `1 < holeCount η`, the conditional expected potential increment satisfies
`1 / 6 ≤ expectedDeltaG n η`. -/
theorem drift_lemma {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) :
    (1 / 6 : ℝ) ≤ expectedDeltaG n η := by
  classical
  let Gc := SimpleGraph.cycleGraph n
  have hn : 3 ≤ n := three_le_of_isValid_one_lt_holeCount hvalid hM
  have : NeZero n := ⟨by omega⟩
  have htot_n : ∑ v : Fin n, η v = n :=
    totalParticles_def η ▸ ((isValidPileState_def n η).mp hvalid).1
  obtain ⟨h₀, hh₀⟩ := exists_zero_vertex hM
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin n, 0 < η v := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ v : Fin n, η v = 0 := Finset.sum_eq_zero fun v _ ↦ by have := hall v; omega
    rw [htot_n] at hsum0; omega
  have hfree_ne : (freeVertices Gc η).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hconst : ∀ (k : ℕ) (hk : k < n), η (cutPt h₀ k hk) = 0 := fun k hk ↦ by
      induction k with
      | zero => rw [(by dsimp only [cutPt]; ext; simp : cutPt h₀ 0 hk = h₀), hh₀]
      | succ k ih =>
        have hk_eq0 := ih (by omega); by_contra hne0
        have hmem : cutPt h₀ (k + 1) hk ∈ freeVertices Gc η := (mem_freeVertices Gc).mpr
          ⟨cutPt h₀ k (by omega), (adj_cutPt_step hn h₀ k hk).symm, by omega⟩
        rw [hemp] at hmem; simp at hmem
    have hv₀_eq := hconst (cutCoord n h₀ v₀) (cutCoord_lt n h₀ v₀)
    rw [cutPt_cutCoord] at hv₀_eq; omega
  have hS_pos : (0 : ℝ) < (freeMass Gc η : ℝ) :=
    Nat.cast_pos.mpr ((freeMass_pos_iff Gc).mpr hfree_ne)
  have hsplit_atoms :
      (∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
          ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) *
            (potentialG n (stepConfig η x y) - potentialG n η)) =
        (∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaHigh n η x y) +
          ∑ x ∈ freeVertices Gc η, ∑ y ∈ minNeighbors Gc η x,
            ((η x : ℝ) / ((minNeighbors Gc η x).card : ℝ)) * deltaZero n η x y := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [potentialG_step_sub_eq]; ring
  have hhigh := deltaHigh_weighted_sum_ge hvalid hM
  have hzero := deltaZero_weighted_sum_ge hvalid hM
  have hpart_free : (freeMass Gc η : ℝ) =
      (∑ x ∈ freeVertices Gc η with 2 ≤ η x, (η x : ℝ)) +
        ∑ x ∈ freeVertices Gc η with η x = 1, (η x : ℝ) := by
    rw [freeMass_def, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ 2 ≤ η x)]
    congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hxf, hnot2⟩ ↦ ⟨hxf, by have := pos_of_mem_freeVertices Gc hxf; omega⟩,
      fun ⟨hxf, hx1⟩ ↦ ⟨hxf, by omega⟩⟩
  have h1_nn : 0 ≤ ∑ x ∈ freeVertices Gc η with η x = 1, (η x : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [expectedDeltaG_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hfree_ne)]
  calc (1 / 6 : ℝ) = (1 / (freeMass Gc η : ℝ)) * ((1 / 6 : ℝ) * (freeMass Gc η : ℝ)) := by
        field_simp [hS_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hsplit_atoms]; linarith) (by positivity)

/-- Bochner integral form of the Drift Lemma: whenever `IsValidPileState n η`
and `1 < holeCount η`,
`1 / 6 ≤ (∫ η', potentialG n η' ∂(cyclePileKernel n η)) - potentialG n η`. -/
theorem integral_potentialG_step_sub_ge {n : ℕ} {η : Fin n → ℕ}
    (hvalid : IsValidPileState n η) (hM : 1 < holeCount η) :
    (1 / 6 : ℝ) ≤ (∫ η', potentialG n η' ∂(cyclePileKernel n η)) - potentialG n η := by
  rw [integral_potentialG_step_sub]; exact drift_lemma hvalid hM

end Papers.arxiv_2606_08581
