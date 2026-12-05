module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.ReflectedHalfLineWalk
public import Papers.arxiv_2610_36790.InverseRangeDecompBase

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2610_36790.InverseRangeDecomp

/-!
# Reflected Half-Line Hitting-Time Decomposition and Excursion Law

This module proves that the level hitting times `T_n^+ = inf {k ≥ 0 : X_k = n}` of a reflected
once-reinforced random walk on `ℤ₊` are almost surely finite, coincide with `invRange X n`,
satisfy `T_n^+ = 1 + ∑_{1 ≤ j < n} (T_{j+1}^+ - T_j^+)`, and decompose into mutually independent
increments `reflectedIncrement X j` distributed as width-`2j` excursion times `excursionRep (2 * j)`
on `orrwExcursionMeasure c`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_forall_exists_hit`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_eq_invRange`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_one_le_reflectedIncrement`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_eq_one_add_sum`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_sub_eq_sum`:
  almost-sure finiteness, coincidence with `invRange`, and additive increment decomposition of
  `reflectedHitTime`.
* `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.iIndepFun_reflectedIncrement_succ`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.iIndepFun_reflectedIncrement`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.identDistrib_reflectedIncrement`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.identDistrib_reflectedIncrement_seq`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.identDistrib_reflectedHitTime`:
  mutual independence and compound-geometric excursion laws of `reflectedIncrement` and
  `reflectedHitTime`.
* `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.measureReal_reflectedIncrement_ge`:
  single-excursion lower tail inequality
  `(c / (1 + c)) * ℙ(τ_{2j} > 2m) ≤ ℙ(T_{j+1}^+ - T_j^+ ≥ 2m + 2)` for
  `reflectedIncrement X j`.

## Source correspondence

* Section 2, Remark 2.3 (`\label{rem-2.3}`, `LIL-ORRW-Hu-Song-Wang-10-27.tex:324-345`) and
  half-line analogue of Lemma 2.1 of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Boundary stay-exit recurrence and almost-sure decomposition of `reflectedHitTime` -/

section HitTimesAndRecurrence

private lemma nat_sInf_eq_of_mem_of_lt {S : Set ℕ} {m : ℕ} (hm : m ∈ S) (hmin : ∀ j < m, j ∉ S) :
    sInf S = m :=
  le_antisymm (Nat.sInf_le hm)
    (le_csInf ⟨m, hm⟩ fun j hj ↦ by_contra fun h ↦ hmin j (not_le.mp h) hj)

private def cylEvent {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ} (x : Fin (s + 1) → ℤ) : Set Ω :=
  {ω | ∀ j : Fin (s + 1), X j.1 ω = x j}

private def snocInt {s : ℕ} (x : Fin (s + 1) → ℤ) (y : ℤ) : Fin (s + 2) → ℤ := Fin.snoc x y

private def extPath {s : ℕ} (x : Fin (s + 1) → ℤ) (n : ℕ) : ℤ :=
  if hn : n < s + 1 then x ⟨n, hn⟩ else x (Fin.last s)

private lemma extPath_of_lt {s : ℕ} (x : Fin (s + 1) → ℤ) {n : ℕ} (hn : n < s + 1) :
    extPath x n = x ⟨n, hn⟩ := by dsimp only [extPath]; split_ifs; rfl

private lemma measurableSet_cylEvent {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) {s : ℕ} (x : Fin (s + 1) → ℤ) :
    MeasurableSet (cylEvent X x) := by
  rw [show cylEvent X x = ⋂ j : Fin (s + 1), X j.1 ⁻¹' {x j} by ext ω; simp [cylEvent]]
  exact MeasurableSet.iInter fun j ↦ hX j.1 (measurableSet_singleton (x j))

private lemma cylEvent_snoc {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ} (x : Fin (s + 1) → ℤ) (y : ℤ) :
    cylEvent X (snocInt x y) = cylEvent X x ∩ {ω | X (s + 1) ω = y} := by
  ext ω; simp [cylEvent, snocInt, Fin.forall_fin_succ']

private lemma sup'_snoc_eq {s : ℕ} (x : Fin (s + 1) → ℤ) {y : ℤ}
    (hy : y ≤ Finset.univ.sup' Finset.univ_nonempty x) :
    Finset.univ.sup' Finset.univ_nonempty (snocInt x y) = Finset.univ.sup' Finset.univ_nonempty x :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ Fin.lastCases (by simpa [snocInt] using hy)
      (fun j ↦ by
        simp only [snocInt, Fin.snoc_castSucc]; exact Finset.le_sup' x (Finset.mem_univ j)) j)
    (Finset.sup'_le _ _ fun j _ ↦ by
      rw [show x j = snocInt x y j.castSucc by simp [snocInt]]
      exact Finset.le_sup' (snocInt x y) (Finset.mem_univ j.castSucc))

private lemma measureReal_iUnion_disjoint {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hmeas : ∀ a, MeasurableSet (E a)) :
    P.real (⋃ a, E a) = ∑' a, P.real (E a) := by
  rw [Measure.real, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun a ↦ measure_ne_top P (E a)]; rfl

private lemma measureReal_inter_eq_mul_of_ae_iUnion {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω} {E : ι → Set Ω}
    {q : ℝ} (hB : MeasurableSet B) (hE_meas : ∀ p, MeasurableSet (E p))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hae_A : A =ᵐ[P] ⋃ p, E p)
    (hterm : ∀ p, P.real (E p ∩ B) = q * P.real (E p)) : P.real (A ∩ B) = q * P.real A := by
  have hae_AB : A ∩ B =ᵐ[P] ⋃ p, E p ∩ B := hae_A.mono fun ω hω ↦ by
    simp only [Set.mem_inter_iff, Set.mem_iUnion] at hω ⊢; tauto
  have hdisj_EB : Pairwise (Function.onFun Disjoint fun p ↦ E p ∩ B) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (hE_disj hne) h1.1 h2.1
  calc P.real (A ∩ B) = ∑' p, P.real (E p ∩ B) := by
        rw [measureReal_congr hae_AB,
          measureReal_iUnion_disjoint P hdisj_EB fun p ↦ (hE_meas p).inter hB]
    _ = q * ∑' p, P.real (E p) := by rw [tsum_congr hterm, tsum_mul_left]
    _ = q * P.real A := by
        rw [← measureReal_iUnion_disjoint P hE_disj hE_meas, ← measureReal_congr hae_A]

private lemma exists_eq_before_of_nn {y : ℕ → ℤ} (hy : IsNearestNeighborPath y) {k : ℕ} {a : ℤ}
    (h0 : y 0 ≤ a) (hk : a ≤ y k) : ∃ m ≤ k, y m = a := by
  induction k with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ k ih =>
    by_cases hle : a ≤ y k
    · rcases ih hle with ⟨m, hmk, hm⟩; exact ⟨m, hmk.trans (Nat.le_succ k), hm⟩
    · rcases hy.step k with h | h <;> [exact ⟨k + 1, le_rfl, by omega⟩; (exfalso; omega)]

private lemma qStay_reflected_top_eq_zero (c : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℕ) :
    qStay c (2 * j) t (j + j) = qStay c (2 * j) t 0 := by
  have hsym := qStay_symm c (by omega : 1 ≤ 2 * j) t (2 * j) le_rfl
  rw [Nat.sub_self] at hsym; simpa [show j + j = 2 * j by omega] using hsym

private def reflectedExitAfter {Ω : Type*} (X : ℕ → Ω → ℤ) (s j : ℕ) : ℕ → Set Ω
  | 0 => ∅
  | t + 1 => {ω | (∀ r : ℕ, 1 ≤ r → r < t + 1 → 0 ≤ X (s + r) ω ∧ X (s + r) ω ≤ (j : ℤ)) ∧
      X (s + (t + 1)) ω = (j : ℤ) + 1}

private lemma measurableSet_reflectedExitAfter {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (s j t : ℕ) :
    MeasurableSet (reflectedExitAfter X s j t) := by
  rcases t with _ | t
  · exact MeasurableSet.empty
  · rw [show reflectedExitAfter X s j (t + 1) =
        (⋂ r ∈ Finset.Ico 1 (t + 1), X (s + r) ⁻¹' Set.Icc 0 (j : ℤ)) ∩
          X (s + (t + 1)) ⁻¹' {(j : ℤ) + 1} by ext ω; simp [reflectedExitAfter]]
    exact (Finset.measurableSet_biInter _ fun r _ ↦ hX (s + r) MeasurableSet.of_discrete).inter
      (hX (s + (t + 1)) (measurableSet_singleton _))

private lemma pairwise_disjoint_reflectedExitAfter {Ω : Type*} (X : ℕ → Ω → ℤ) (s j : ℕ) :
    Pairwise (Function.onFun Disjoint (reflectedExitAfter X s j)) := fun t₁ t₂ hne ↦ by
  have hlt : ∀ {a b : ℕ}, a < b →
      Disjoint (reflectedExitAfter X s j a) (reflectedExitAfter X s j b) := fun {a b} h ↦ by
    rcases a with _ | a; · simp [reflectedExitAfter]
    rcases b with _ | b; · omega
    exact Set.disjoint_left.mpr fun _ h1 h2 ↦
      absurd h1.2 (by have := (h2.1 (a + 1) (by omega) h).2; omega)
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · exact hlt h
  · exact absurd rfl hne
  · exact (hlt h).symm

private lemma reflectedExitAfter_add_two {Ω : Type*} (X : ℕ → Ω → ℤ) (s j t : ℕ) :
    reflectedExitAfter X s j (t + 2) =
      {ω | 0 ≤ X (s + 1) ω ∧ X (s + 1) ω ≤ (j : ℤ)} ∩ reflectedExitAfter X (s + 1) j (t + 1) := by
  ext ω; simp only [reflectedExitAfter, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine ⟨fun ⟨hstay, hex⟩ ↦ ⟨hstay 1 le_rfl (by omega), fun r hr1 hrt ↦
      by simpa [Nat.add_right_comm s 1 r, add_assoc] using hstay (r + 1) (by omega) (by omega),
      by simpa [add_assoc, add_comm 1 (t + 1)] using hex⟩,
    fun ⟨h1, hstay, hex⟩ ↦ ⟨fun r hr1 hrt ↦ ?_, by simpa [add_assoc, add_comm 1 (t + 1)] using hex⟩⟩
  rcases eq_or_lt_of_le hr1 with rfl | _
  · exact h1
  · rw [show s + r = (s + 1) + (r - 1) by omega]; exact hstay (r - 1) (by omega) (by omega)

private lemma cylEvent_snoc_inter_reflectedExitAfter_one {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ}
    (x : Fin (s + 1) → ℤ) (y : ℤ) (j : ℕ) :
    cylEvent X (snocInt x y) ∩ reflectedExitAfter X s j 1 =
      if y = (j : ℤ) + 1 then cylEvent X (snocInt x y) else ∅ := by
  ext ω; rw [cylEvent_snoc]; simp only [reflectedExitAfter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  split_ifs with hy
  · exact ⟨And.left, fun ⟨hxω, hyω⟩ ↦ ⟨⟨hxω, hyω⟩, fun r hr1 _ ↦ by omega, by rwa [hyω]⟩⟩
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, hyω⟩ _ hex; exact hy (hyω ▸ hex)

private lemma cylEvent_snoc_inter_reflectedStay {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ}
    (x : Fin (s + 1) → ℤ) (y : ℤ) (j : ℕ) (B : Set Ω) :
    cylEvent X (snocInt x y) ∩ ({ω | 0 ≤ X (s + 1) ω ∧ X (s + 1) ω ≤ (j : ℤ)} ∩ B) =
      if 0 ≤ y ∧ y ≤ (j : ℤ) then cylEvent X (snocInt x y) ∩ B else ∅ := by
  ext ω; rw [cylEvent_snoc]; split_ifs with hy
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, _, hB⟩ ↦ ⟨h1, hB⟩, fun ⟨⟨hxω, hyω⟩, hB⟩ ↦ ⟨⟨hxω, hyω⟩, hyω.symm ▸ hy, hB⟩⟩
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, hyω⟩ hstay _; exact hy (hyω ▸ hstay)

private lemma measureReal_cylEvent_inter_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X)
    {s : ℕ} (x : Fin (s + 1) → ℤ) {B : Set Ω} (hB : MeasurableSet B) :
    P.real (cylEvent X x ∩ B) =
      P.real (cylEvent X (snocInt x (x (Fin.last s) + 1)) ∩ B) +
        P.real (cylEvent X (snocInt x (x (Fin.last s) - 1)) ∩ B) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure; let xs := x (Fin.last s)
  have hae : cylEvent X x ∩ B =ᵐ[P]
      (cylEvent X (snocInt x (xs + 1)) ∩ B) ∪ (cylEvent X (snocInt x (xs - 1)) ∩ B) := by
    filter_upwards [hX.ae_isNearestNeighborPath] with ω hnn
    simp only [cylEvent_snoc, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxω, hBω⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨h1.1.1, h1.2⟩) (fun h2 ↦ ⟨h2.1.1, h2.2⟩)⟩
    have hlast : X s ω = xs := hxω (Fin.last s)
    rcases hnn.step s with hup | hdn
    · exact Or.inl ⟨⟨hxω, hlast ▸ hup⟩, hBω⟩
    · exact Or.inr ⟨⟨hxω, hlast ▸ hdn⟩, hBω⟩
  have hdisj : Disjoint (cylEvent X (snocInt x (xs + 1)) ∩ B)
      (cylEvent X (snocInt x (xs - 1)) ∩ B) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    rw [cylEvent_snoc] at h1 h2
    have h1' : X (s + 1) ω = xs + 1 := h1.1.2; have h2' : X (s + 1) ω = xs - 1 := h2.1.2; omega
  rw [measureReal_congr hae,
    measureReal_union hdisj ((measurableSet_cylEvent hX.measurable_walk _).inter hB)]

private lemma measureReal_cylEvent_inter_reflectedExitAfter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X)
    {j : ℕ} (hj : 1 ≤ j) (t : ℕ) :
    ∀ {s : ℕ} (_ : 1 ≤ s) (x : Fin (s + 1) → ℤ) {z : ℕ} (_ : z ≤ j),
      Finset.univ.sup' Finset.univ_nonempty x = (j : ℤ) → x (Fin.last s) = (z : ℤ) →
      P.real (cylEvent X x ∩ reflectedExitAfter X s j t) =
        qStay c (2 * j) t (j + z) * P.real (cylEvent X x) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro s hs x z hz hM hlast
    have hc1 : 1 + c ≠ 0 := by linarith [hX.pos_param]
    have hup : P.real (cylEvent X (snocInt x (x (Fin.last s) + 1))) =
        reflectedORRWUpProb c x * P.real (cylEvent X x) := by
      rw [cylEvent_snoc]; exact hX.trans_up s hs x
    have hdn : P.real (cylEvent X (snocInt x (x (Fin.last s) - 1))) =
        (1 - reflectedORRWUpProb c x) * P.real (cylEvent X x) := by
      rw [cylEvent_snoc]; exact hX.trans_down s hs x
    rcases t with _ | _ | t
    · simp [reflectedExitAfter, qStay_zero]
    · rw [measureReal_cylEvent_inter_step hX x
        (measurableSet_reflectedExitAfter hX.measurable_walk s j 1),
        cylEvent_snoc_inter_reflectedExitAfter_one, cylEvent_snoc_inter_reflectedExitAfter_one,
        qStay_one]
      by_cases hzj : z = j
      · subst z
        have hprob : reflectedORRWUpProb c x = 1 / (1 + c) := by
          rw [reflectedORRWUpProb_def]; dsimp only; rw [hM, hlast, ite_eq_right_iff.mpr (by omega),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_left_iff.mpr (fun _ ↦ by omega), measureReal_empty, add_zero, hup, hprob]
      · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ by omega)]; simp
    · rw [measureReal_cylEvent_inter_step hX x
        (measurableSet_reflectedExitAfter hX.measurable_walk s j (t + 2)),
        reflectedExitAfter_add_two, cylEvent_snoc_inter_reflectedStay,
        cylEvent_snoc_inter_reflectedStay, qStay_add_two]
      have hstep : ∀ (y : ℤ) {z' : ℕ} (hz' : z' ≤ j) (hy : y = (z' : ℤ)),
          P.real (cylEvent X (snocInt x y) ∩ reflectedExitAfter X (s + 1) j (t + 1)) =
            qStay c (2 * j) (t + 1) (j + z') * P.real (cylEvent X (snocInt x y)) :=
        fun y {z'} hz' hy ↦ ih (t + 1) (by omega) (by omega : 1 ≤ s + 1) (snocInt x y) hz'
          ((sup'_snoc_eq x (by omega : y ≤ Finset.univ.sup' _ x)).trans hM)
          (by simpa [snocInt] using hy)
      by_cases hz0 : z = 0
      · subst z
        have hin : 0 ≤ x (Fin.last s) + 1 ∧ x (Fin.last s) + 1 ≤ (j : ℤ) := by omega
        have hih := hstep (x (Fin.last s) + 1) hj (by omega)
        have hprob : reflectedORRWUpProb c x = 1 := by
          rw [reflectedORRWUpProb_def]; dsimp only; rw [ite_eq_left_iff.mpr (by omega)]
        have hsym := qStay_symm c (by omega : 1 ≤ 2 * j) (t + 1) (j - 1) (by omega)
        rw [show 2 * j - (j - 1) = j + 1 by omega] at hsym
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hin h), ite_eq_right_iff.mpr (fun h ↦ by omega),
          measureReal_empty, add_zero, hih, hup, hprob, one_mul, add_zero,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ← hsym]; ring
      · by_cases hzj : z = j
        · subst z
          have hin : 0 ≤ x (Fin.last s) - 1 ∧ x (Fin.last s) - 1 ≤ (j : ℤ) := by omega
          have hih := hstep (x (Fin.last s) - 1) (by omega : j - 1 ≤ j) (by omega)
          have hprob : reflectedORRWUpProb c x = 1 / (1 + c) := by
            rw [reflectedORRWUpProb_def]; dsimp only; rw [hM, hlast,
              ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd hin h),
            measureReal_empty, zero_add, hih, hdn, hprob, show j + j = 2 * j by omega,
            ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
            show 2 * j - 1 = j + (j - 1) by omega]; field_simp; ring
        · have hin₁ : 0 ≤ x (Fin.last s) + 1 ∧ x (Fin.last s) + 1 ≤ (j : ℤ) := by omega
          have hin₂ : 0 ≤ x (Fin.last s) - 1 ∧ x (Fin.last s) - 1 ≤ (j : ℤ) := by omega
          have hih₁ := hstep (x (Fin.last s) + 1) (by omega : z + 1 ≤ j) (by omega)
          have hih₂ := hstep (x (Fin.last s) - 1) (by omega : z - 1 ≤ j) (by omega)
          have hprob : reflectedORRWUpProb c x = 1 / 2 := by
            rw [reflectedORRWUpProb_def]; dsimp only; rw [hM, hlast,
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hin₁ h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hin₂ h), hih₁, hih₂, hup, hdn, hprob,
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            show j + z + 1 = j + (z + 1) by omega, show j + z - 1 = j + (z - 1) by omega]; ring

private lemma reflected_before_hit_lt {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}
    (hnn : IsNearestNeighborPath (fun n ↦ X n ω)) {j s : ℕ} (hs : reflectedHitTime X j ω = s) :
    ∀ n < s, X n ω < (j : ℤ) := fun n hn ↦ by
  by_contra hge; push Not at hge
  rcases exists_eq_before_of_nn hnn (hnn.zero.symm ▸ (by omega)) hge with ⟨m, _, hm⟩
  have hle : s ≤ m := hs ▸ reflectedHitTime_le hm
  omega

private def IsFirstReflectedHitPrefix (j s : ℕ) (x : Fin (s + 1) → ℤ) : Prop :=
  x ⟨0, Nat.zero_lt_succ s⟩ = 0 ∧ x (Fin.last s) = (j : ℤ) ∧
    (∀ r : Fin (s + 1), 0 ≤ x r ∧ x r ≤ (j : ℤ)) ∧ (∀ n < s, extPath x n ≠ (j : ℤ))

private lemma IsFirstReflectedHitPrefix.sup'_eq {j s : ℕ} {x : Fin (s + 1) → ℤ}
    (hx : IsFirstReflectedHitPrefix j s x) : Finset.univ.sup' Finset.univ_nonempty x = (j : ℤ) :=
  le_antisymm (Finset.sup'_le _ _ fun r _ ↦ (hx.2.2.1 r).2)
    (hx.2.1 ▸ Finset.le_sup' x (Finset.mem_univ (Fin.last s)))

private lemma mem_isFirstReflectedHitPrefix_of_walk {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}
    (hnn : IsNearestNeighborPath (fun n ↦ X n ω)) (hnonneg : ∀ n : ℕ, 0 ≤ X n ω)
    {j : ℕ} (hj : 1 ≤ j) (hwit : ∃ n : ℕ, X n ω = (j : ℤ)) :
    let s := reflectedHitTime X j ω
    1 ≤ s ∧ IsFirstReflectedHitPrefix j s (fun r : Fin (s + 1) ↦ X r.1 ω) := by
  intro s; have hmem : X s ω = (j : ℤ) := reflectedHitTime_mem hwit
  have hlt_before := reflected_before_hit_lt hnn (s := s) (j := j) rfl
  refine ⟨by have := hnn.zero; by_contra h; rw [show s = 0 by omega] at hmem; omega,
    hnn.zero, hmem, fun r ↦ ⟨hnonneg r.1, ?_⟩,
    fun n hn ↦ by rw [extPath_of_lt _ (by omega)]; exact (hlt_before n hn).ne⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp r.2) with hr_eq | hr_lt
  · change X r.1 ω ≤ (j : ℤ); rw [hr_eq]; exact hmem.le
  · exact (hlt_before r.1 hr_lt).le

private lemma reflectedHitTime_eq_of_isFirst {Ω : Type*} {X : ℕ → Ω → ℤ} {j s : ℕ}
    {x : Fin (s + 1) → ℤ} (hx : IsFirstReflectedHitPrefix j s x) {ω : Ω} (hω : ω ∈ cylEvent X x) :
    reflectedHitTime X j ω = s ∧ X s ω = (j : ℤ) := by
  have hXs : X s ω = (j : ℤ) := (hω (Fin.last s)).trans hx.2.1
  refine ⟨reflectedHitTime_eq_of_mem_of_lt hXs fun n hn ↦ ?_, hXs⟩
  have hxn : X n ω = extPath x n := by rw [extPath_of_lt x (by omega)]; exact hω ⟨n, by omega⟩
  rw [hxn]; exact hx.2.2.2 n hn

private lemma reflectedExitAfter_iff_reflectedIncrement {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}
    (hnn : IsNearestNeighborPath (fun n ↦ X n ω)) (hnonneg : ∀ n : ℕ, 0 ≤ X n ω)
    {j s : ℕ} (hs : reflectedHitTime X j ω = s) (hXs : X s ω = (j : ℤ)) (t : ℕ) :
    ω ∈ reflectedExitAfter X s j t ↔
      (∃ n : ℕ, X n ω = (j : ℤ) + 1) ∧ reflectedIncrement X j ω = t := by
  have hbefore := reflected_before_hit_lt hnn hs; constructor
  · rcases t with _ | t
    · intro h; cases h
    · rintro ⟨hstay, hex⟩
      have hhit : reflectedHitTime X (j + 1) ω = s + (t + 1) :=
        reflectedHitTime_eq_of_mem_of_lt (by simpa [Nat.cast_add] using hex) fun n hn ↦ by
          by_cases hns : n ≤ s
          · rcases eq_or_lt_of_le hns with rfl | hlt
            · rw [hXs, Nat.cast_add, Nat.cast_one]; omega
            · have := hbefore n hlt; rw [Nat.cast_add, Nat.cast_one]; omega
          · obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
            have := (hstay r (by omega) (by omega)).2; rw [Nat.cast_add, Nat.cast_one]; omega
      exact ⟨⟨s + (t + 1), by simpa [Nat.cast_add] using hex⟩,
        by rw [reflectedIncrement_def, hhit, hs]; omega⟩
  · rintro ⟨⟨q, hq⟩, hinc⟩
    let s' := reflectedHitTime X (j + 1) ω
    have hs'_mem : X s' ω = (j : ℤ) + 1 := by
      have hm := reflectedHitTime_mem (n := j + 1) ⟨q, by simpa [Nat.cast_add] using hq⟩
      simpa [Nat.cast_add] using hm
    have hlt_ss' : s < s' := by
      rcases exists_eq_before_of_nn hnn (hnn.zero.symm ▸ (by omega))
          (by omega : (j : ℤ) ≤ X s' ω) with ⟨m, _, hm⟩
      have hms : s ≤ m := hs ▸ reflectedHitTime_le hm
      have : m ≠ s' := fun heq ↦ by rw [heq] at hm; omega
      omega
    have ht_eq : t = s' - s := by rw [← hinc, reflectedIncrement_def, hs]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
    rw [hu]; refine ⟨fun r hr1 hru ↦ ⟨hnonneg (s + r), ?_⟩, (by omega : s' = s + (u + 1)) ▸ hs'_mem⟩
    by_contra hgt; push Not at hgt
    rcases exists_eq_before_of_nn hnn (hnn.zero.symm ▸ (by omega))
        (by omega : (j : ℤ) + 1 ≤ X (s + r) ω) with ⟨m, hmr, hm⟩
    have hs'_le : s' ≤ m := reflectedHitTime_le (n := j + 1) (by simpa [Nat.cast_add] using hm)
    omega

/-- Almost surely, a reflected once-reinforced random walk visits every nonnegative integer level
`n : ℕ`. -/
theorem IsReflectedOnceReinforcedWalk.ae_forall_exists_hit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ k : ℕ, X k ω = (n : ℤ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [ae_all_iff]; intro n; induction n with
  | zero => exact hX.start_zero.mono fun ω h0 ↦ ⟨0, h0⟩
  | succ j ih =>
    rcases j with _ | j
    · exact (ae_iff.mpr hX.step_one_support).mono fun ω h1 ↦ ⟨1, by simpa using h1⟩
    · have hj : 1 ≤ j + 1 := by omega
      have hcyl_null : ∀ (s : ℕ) (_ : 1 ≤ s) (x : Fin (s + 1) → ℤ),
          IsFirstReflectedHitPrefix (j + 1) s x →
          P ((cylEvent X x ∩
            {ω | IsNearestNeighborPath (fun k ↦ X k ω) ∧ ∀ k : ℕ, 0 ≤ X k ω}) ∩
            {ω | ¬ ∃ k : ℕ, X k ω = ((j + 2 : ℕ) : ℤ)}) = 0 := fun s hs x hx ↦ by
        let U := ⋃ t : ℕ, reflectedExitAfter X s (j + 1) t
        have hcyl_meas := measurableSet_cylEvent hX.measurable_walk x
        have hU_meas := MeasurableSet.iUnion fun t ↦
          measurableSet_reflectedExitAfter hX.measurable_walk s (j + 1) t
        have hdisj : Pairwise (Function.onFun Disjoint
            fun t : ℕ ↦ cylEvent X x ∩ reflectedExitAfter X s (j + 1) t) :=
          fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
            Set.disjoint_left.mp (pairwise_disjoint_reflectedExitAfter X s (j + 1) hne) h1.2 h2.2
        have hreal_eq : P.real (cylEvent X x ∩ U) = P.real (cylEvent X x) := by
          rw [Set.inter_iUnion, measureReal_iUnion_disjoint P hdisj fun t ↦ hcyl_meas.inter
              (measurableSet_reflectedExitAfter hX.measurable_walk s (j + 1) t),
            tsum_congr fun t ↦ by rw [measureReal_cylEvent_inter_reflectedExitAfter hX hj t hs x
              le_rfl hx.sup'_eq hx.2.1, qStay_reflected_top_eq_zero c hj t],
            tsum_mul_right, tsum_qStay_zero hX.pos_param (by omega : 1 ≤ 2 * (j + 1)), one_mul]
        have hdiff_null : P (cylEvent X x \ U) = 0 := (ENNReal.toReal_eq_zero_iff _).mp (by
          rw [show cylEvent X x \ U = cylEvent X x \ (cylEvent X x ∩ U) by
              ext ω; simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]; tauto,
            ← Measure.real, measureReal_sdiff Set.inter_subset_left (hcyl_meas.inter hU_meas),
            hreal_eq, sub_self]) |>.resolve_right (measure_ne_top P _)
        refine measure_mono_null (t := cylEvent X x \ U) ?_ hdiff_null
        rintro ω ⟨⟨hωx, hnn, hnonneg⟩, hnowit⟩; refine ⟨hωx, fun hωU ↦ hnowit ?_⟩
        rcases Set.mem_iUnion.mp hωU with ⟨t, ht⟩
        rcases reflectedHitTime_eq_of_isFirst hx hωx with ⟨hinv, hXs⟩
        simpa [Nat.cast_add, add_assoc] using
          ((reflectedExitAfter_iff_reflectedIncrement hnn hnonneg hinv hXs t).mp ht).1
      rw [ae_iff]
      let G := {ω | IsNearestNeighborPath (fun k ↦ X k ω) ∧ (∀ k : ℕ, 0 ≤ X k ω) ∧
        ∃ k : ℕ, X k ω = ((j + 1 : ℕ) : ℤ)}
      refine measure_mono_null (t := Gᶜ ∪ ⋃ (s : {s : ℕ // 1 ≤ s})
          (x : {x : Fin (s.1 + 1) → ℤ // IsFirstReflectedHitPrefix (j + 1) s.1 x}),
          (cylEvent X x.1 ∩
            {ω | IsNearestNeighborPath (fun k ↦ X k ω) ∧ ∀ k : ℕ, 0 ≤ X k ω}) ∩
            {ω | ¬ ∃ k : ℕ, X k ω = ((j + 2 : ℕ) : ℤ)}) ?_
        (measure_union_null (ae_iff.mp (hX.ae_isNearestNeighborPath.and (hX.ae_nonneg.and ih)))
          (measure_iUnion_null fun s ↦ measure_iUnion_null fun x ↦ hcyl_null s.1 s.2 x.1 x.2))
      intro ω hω; by_cases hG : ω ∈ G
      · rcases mem_isFirstReflectedHitPrefix_of_walk hG.1 hG.2.1 hj hG.2.2 with ⟨hs1, hpref⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨reflectedHitTime X (j + 1) ω, hs1⟩,
          Set.mem_iUnion.mpr ⟨⟨fun r ↦ X r.1 ω, hpref⟩, ⟨fun _ ↦ rfl, hG.1, hG.2.1⟩, hω⟩⟩)
      · exact Or.inl hG

/-- Almost surely, the level hitting time `reflectedHitTime X n` coincides with the inverse range
`invRange X n` for every `n : ℕ`. -/
theorem IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_eq_invRange {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, reflectedHitTime X n ω = invRange X n ω := by
  filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_nonneg, hX.ae_forall_exists_hit]
    with ω hnn hnonneg hwit n
  let y : ℕ → ℤ := fun k ↦ X k ω
  have hrange : ∀ k : ℕ, (pathRange y k : ℤ) = pathMax y k := fun k ↦ by
    have hmin : pathMin y k = 0 := le_antisymm ((pathMin_le (Nat.zero_le k)).trans hnn.zero.le)
      (by rw [pathMin_def]; exact Finset.le_inf' _ _ fun j _ ↦ hnonneg j)
    rw [coe_pathRange, hmin, sub_zero]
  rcases n with _ | n
  · rw [invRange_def, pathInvRange_def]
    exact (Nat.eq_zero_of_le_zero (reflectedHitTime_le (X := X) (n := 0) hnn.zero)).trans
      (Nat.eq_zero_of_le_zero (Nat.sInf_le (pathRange_zero y))).symm
  · let s := reflectedHitTime X (n + 1) ω
    have hmem : y s = ((n + 1 : ℕ) : ℤ) := reflectedHitTime_mem (hwit (n + 1))
    have hbefore := reflected_before_hit_lt hnn (s := s) (j := n + 1) (ω := ω) rfl
    have hmax_s : pathMax y s = ((n + 1 : ℕ) : ℤ) := by
      rw [pathMax_def]; refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_)
        (hmem ▸ Finset.le_sup' y (Finset.mem_range.mpr (Nat.lt_succ_self s)))
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with rfl | hk_lt
      · exact hmem.le
      · exact (hbefore k hk_lt).le
    have hrange_s : pathRange y s = n + 1 := by have := hrange s; rw [hmax_s] at this; omega
    have hrange_lt : ∀ k < s, pathRange y k ≠ n + 1 := fun k hk heq ↦ by
      rcases Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := k)) y with
        ⟨m, hm_mem, hm_eq⟩
      rw [← pathMax_def, show pathMax y k = ((n + 1 : ℕ) : ℤ) by rw [← hrange k, heq]] at hm_eq
      have := hbefore m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)).trans_lt hk)
      change y m < ((n + 1 : ℕ) : ℤ) at this; omega
    rw [invRange_def, pathInvRange_def]; exact (nat_sInf_eq_of_mem_of_lt hrange_s hrange_lt).symm

/-- Almost surely, every level waiting-time increment `reflectedIncrement X j` is at least `1`. -/
theorem IsReflectedOnceReinforcedWalk.ae_one_le_reflectedIncrement {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, 1 ≤ reflectedIncrement X j ω := by
  filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_hit] with ω hnn hwit j
  let s := reflectedHitTime X j ω; let s' := reflectedHitTime X (j + 1) ω
  have hs'_mem : X s' ω = ((j + 1 : ℕ) : ℤ) := reflectedHitTime_mem (hwit (j + 1))
  rcases exists_eq_before_of_nn hnn (hnn.zero.symm ▸ (by omega))
      (by omega : (j : ℤ) ≤ X s' ω) with ⟨m, _, hm⟩
  have hms : s ≤ m := reflectedHitTime_le hm
  have : m ≠ s' := fun heq ↦ by rw [heq] at hm; omega
  rw [reflectedIncrement_def]; omega

/-- Almost surely, `reflectedHitTime X n` decomposes as `1 + ∑_{1 ≤ j < n} reflectedIncrement X j`
for every `n ≥ 1`. -/
theorem IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_eq_one_add_sum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      reflectedHitTime X n ω = 1 + ∑ j ∈ Finset.Ico 1 n, reflectedIncrement X j ω := by
  filter_upwards [hX.ae_reflectedHitTime_one, hX.ae_one_le_reflectedIncrement]
    with ω h1 hpos n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, ← ih (by omega)]
    have hge := hpos (m + 1); rw [reflectedIncrement_def] at hge ⊢; omega

/-- Almost surely, for `1 ≤ a ≤ b`, the block waiting time `T_b^+ - T_a^+` equals
`∑_{a ≤ j < b} reflectedIncrement X j`. -/
theorem IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_sub_eq_sum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      reflectedHitTime X b ω - reflectedHitTime X a ω =
        ∑ j ∈ Finset.Ico a b, reflectedIncrement X j ω :=
  hX.ae_reflectedHitTime_eq_one_add_sum.mono fun ω hω a b ha hab ↦ by
    rw [hω a ha, hω b (ha.trans hab),
      ← Finset.sum_Ico_consecutive (fun j ↦ reflectedIncrement X j ω) ha hab]; omega

end HitTimesAndRecurrence

/-! ### 2. Joint distribution, mutual independence, and excursion representation -/

section JointLawAndIndependence

private def partialTime {m : ℕ} (t' : Fin m → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => partialTime t' k + if h : k < m then t' ⟨k, h⟩ else 0

private lemma monotone_partialTime {m : ℕ} (t' : Fin m → ℕ) : Monotone (partialTime t') :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

private def IsAdmissibleReflectedPrefix (m : ℕ) (t' : Fin m → ℕ)
    (x : Fin (partialTime t' m + 1) → ℤ) : Prop :=
  (∀ k ≤ m, extPath x (partialTime t' k) = (k : ℤ) + 1 ∧
      ∀ n < partialTime t' k, extPath x n ≠ (k : ℤ) + 1) ∧
    (∀ r : Fin (partialTime t' m + 1), 0 ≤ x r ∧ x r ≤ (m : ℤ) + 1)

private lemma reflectedHitTime_eq_partialTime_of_admissible {Ω : Type*} {X : ℕ → Ω → ℤ}
    {m : ℕ} {t' : Fin m → ℕ} {x : Fin (partialTime t' m + 1) → ℤ}
    (hx : IsAdmissibleReflectedPrefix m t' x) {ω : Ω} (hω : ω ∈ cylEvent X x) {k : ℕ} (hk : k ≤ m) :
    reflectedHitTime X (k + 1) ω = partialTime t' k ∧ X (partialTime t' k) ω = (k : ℤ) + 1 := by
  have hlt : partialTime t' k < partialTime t' m + 1 :=
    Nat.lt_succ_of_le (monotone_partialTime t' hk)
  rcases hx.1 k hk with ⟨hrk, hmink⟩
  have hXs : X (partialTime t' k) ω = (k : ℤ) + 1 :=
    ((extPath_of_lt x hlt).symm ▸ hω ⟨partialTime t' k, hlt⟩).trans hrk
  refine ⟨reflectedHitTime_eq_of_mem_of_lt (n := k + 1) (by simpa [Nat.cast_add] using hXs)
      fun n hn ↦ ?_, hXs⟩
  have hxn : X n ω = extPath x n := by rw [extPath_of_lt x (by omega)]; exact hω ⟨n, by omega⟩
  rw [hxn, Nat.cast_add, Nat.cast_one]; exact hmink n hn

private lemma reflectedIncrement_eq_of_admissible {Ω : Type*} {X : ℕ → Ω → ℤ}
    {m : ℕ} {t' : Fin m → ℕ} {x : Fin (partialTime t' m + 1) → ℤ}
    (hx : IsAdmissibleReflectedPrefix m t' x) {ω : Ω} (hω : ω ∈ cylEvent X x) (r : Fin m) :
    reflectedIncrement X (r.1 + 1) ω = t' r := by
  rw [reflectedIncrement_def, (reflectedHitTime_eq_partialTime_of_admissible hx hω r.2).1,
    (reflectedHitTime_eq_partialTime_of_admissible hx hω (Nat.le_of_lt r.2)).1]
  simp [partialTime, r.2]

private lemma admissibleReflected_of_walk {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}
    (hnn : IsNearestNeighborPath (fun n ↦ X n ω)) (hnonneg : ∀ n : ℕ, 0 ≤ X n ω)
    (hwit : ∀ k : ℕ, ∃ n : ℕ, X n ω = (k : ℤ)) (h1 : reflectedHitTime X 1 ω = 1)
    (hpos : ∀ j : ℕ, 1 ≤ reflectedIncrement X j ω)
    {m : ℕ} (t' : Fin m → ℕ) (hinc : ∀ r : Fin m, reflectedIncrement X (r.1 + 1) ω = t' r) :
    IsAdmissibleReflectedPrefix m t' (fun j : Fin (partialTime t' m + 1) ↦ X j.1 ω) := by
  have hinv_eq : ∀ k ≤ m, reflectedHitTime X (k + 1) ω = partialTime t' k := fun k hk ↦ by
    induction k with
    | zero => exact h1
    | succ k ih =>
      have hkm : k < m := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_lt hkm); have hstep := hinc ⟨k, hkm⟩; have hge := hpos (k + 1)
      rw [reflectedIncrement_def] at hstep hge
      rw [show partialTime t' (k + 1) = partialTime t' k + t' ⟨k, hkm⟩ by simp [partialTime, hkm],
        ← hprev, ← hstep]; exact (Nat.add_sub_of_le (by omega)).symm
  have hmem_k : ∀ k ≤ m, X (partialTime t' k) ω = (k : ℤ) + 1 := fun k hk ↦ by
    have hm := reflectedHitTime_mem (X := X) (n := k + 1) (hwit (k + 1))
    rw [hinv_eq k hk] at hm; simpa [Nat.cast_add] using hm
  refine ⟨fun k hk ↦ ⟨(extPath_of_lt _ (Nat.lt_succ_of_le (monotone_partialTime t' hk))).symm ▸
      hmem_k k hk, fun n hn heq ↦ ?_⟩, fun r ↦ ⟨hnonneg r.1, ?_⟩⟩
  · rw [extPath_of_lt _ (Nat.lt_succ_of_lt (hn.trans_le (monotone_partialTime t' hk)))] at heq
    have hle_n : reflectedHitTime X (k + 1) ω ≤ n :=
      reflectedHitTime_le (n := k + 1) (by simpa [Nat.cast_add] using heq)
    rw [hinv_eq k hk] at hle_n; omega
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp r.2) with hr_eq | hr_lt
    · change X r.1 ω ≤ (m : ℤ) + 1; rw [hr_eq]; exact (hmem_k m le_rfl).le
    · by_contra hgt; push Not at hgt
      rcases exists_eq_before_of_nn hnn (hnn.zero.symm ▸ (by omega))
          (by omega : (m : ℤ) + 1 ≤ X r.1 ω) with ⟨q, _, hq⟩
      have hle_q : reflectedHitTime X (m + 1) ω ≤ q :=
        reflectedHitTime_le (n := m + 1) (by simpa [Nat.cast_add] using hq)
      rw [hinv_eq m le_rfl] at hle_q; omega

private lemma measureReal_reflectedIncrement_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ (m : ℕ) (t : Fin m → ℕ),
      P.real {ω | ∀ r : Fin m, reflectedIncrement X (r.1 + 1) ω = t r} =
        ∏ r : Fin m, (orrwExcursionMeasure c).real {ξ | excursionRep (2 * (r.1 + 1)) ξ = t r} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro m; induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t; let t' : Fin m → ℕ := fun r ↦ t r.castSucc; let tn : ℕ := t (Fin.last m)
    let s : ℕ := partialTime t' m; have hs : 1 ≤ s := monotone_partialTime t' (Nat.zero_le m)
    let A : Set Ω := {ω | ∀ r : Fin m, reflectedIncrement X (r.1 + 1) ω = t' r}
    let B : Set Ω := {ω | reflectedIncrement X (m + 1) ω = tn}
    let Idx := {x : Fin (s + 1) → ℤ // IsAdmissibleReflectedPrefix m t' x}
    let E : Idx → Set Ω := fun p ↦ cylEvent X p.1
    have hE_disj : Pairwise (Function.onFun Disjoint E) := fun _ _ hne ↦ Set.disjoint_left.mpr
      fun _ h1 h2 ↦ hne (Subtype.ext (funext fun j ↦ (h1 j).symm.trans (h2 j)))
    have hae_A : A =ᵐ[P] ⋃ p : Idx, E p := by
      filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_nonneg, hX.ae_forall_exists_hit,
        hX.ae_reflectedHitTime_one, hX.ae_one_le_reflectedIncrement]
        with ω hnn hnonneg hwit h1 hpos
      simp only [Set.mem_iUnion]
      exact ⟨fun hAω ↦ ⟨⟨fun j ↦ X j.1 ω,
          admissibleReflected_of_walk hnn hnonneg hwit h1 hpos t' hAω⟩, fun _ ↦ rfl⟩,
        fun ⟨⟨_, hx⟩, hωx⟩ r ↦ reflectedIncrement_eq_of_admissible hx hωx r⟩
    have hterm : ∀ p : Idx, P.real (E p ∩ B) = qStay c (2 * (m + 1)) tn 0 * P.real (E p) := by
      rintro ⟨x, hx⟩
      have hcongr : cylEvent X x ∩ B =ᵐ[P] cylEvent X x ∩ reflectedExitAfter X s (m + 1) tn := by
        filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_nonneg, hX.ae_forall_exists_hit]
          with ω hnn hnonneg hwit
        simp only [Set.mem_inter_iff]; refine and_congr_right fun hωx ↦ ?_
        rcases reflectedHitTime_eq_partialTime_of_admissible hx hωx le_rfl with ⟨hinv, hXs⟩
        have hiff := reflectedExitAfter_iff_reflectedIncrement hnn hnonneg hinv hXs tn
        exact ⟨fun hinc ↦ hiff.mpr ⟨by simpa [Nat.cast_add, add_assoc] using hwit (m + 2), hinc⟩,
          fun hex ↦ (hiff.mp hex).2⟩
      have hlast_eq : x (Fin.last s) = ((m + 1 : ℕ) : ℤ) := by
        rw [show x (Fin.last s) = extPath x s by simp [extPath]; rfl]
        simpa [Nat.cast_add] using (hx.1 m le_rfl).1
      have hM_eq : Finset.univ.sup' Finset.univ_nonempty x = ((m + 1 : ℕ) : ℤ) :=
        le_antisymm (Finset.sup'_le _ _ fun r _ ↦ by simpa [Nat.cast_add] using (hx.2 r).2)
          (hlast_eq ▸ Finset.le_sup' x (Finset.mem_univ (Fin.last s)))
      rw [measureReal_congr hcongr, measureReal_cylEvent_inter_reflectedExitAfter hX
        (by omega : 1 ≤ m + 1) tn hs x le_rfl hM_eq hlast_eq,
        qStay_reflected_top_eq_zero c (by omega : 1 ≤ m + 1) tn]
    have hmul := measureReal_inter_eq_mul_of_ae_iUnion P (A := A) (B := B) (E := E)
      (measurable_reflectedIncrement hX.measurable_walk (m + 1) (measurableSet_singleton tn))
      (fun p : Idx ↦ measurableSet_cylEvent hX.measurable_walk p.1) hE_disj hae_A hterm
    rw [show {ω | ∀ r : Fin (m + 1), reflectedIncrement X (r.1 + 1) ω = t r} = A ∩ B by
        ext ω; simp [A, B, t', tn, Fin.forall_fin_succ'],
      hmul, ih t', ← real_excursionRep_eq_qStay hX.pos_param (by omega : 1 ≤ 2 * (m + 1)) tn,
      mul_comm, Fin.prod_univ_castSucc]; rfl

private lemma map_reflectedIncrement_fin_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) (m : ℕ) :
    P.map (fun ω (r : Fin m) ↦ reflectedIncrement X (r.1 + 1) ω) =
      (orrwExcursionMeasure c).map (fun ξ (r : Fin m) ↦ excursionRep (2 * (r.1 + 1)) ξ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm1 : Measurable (fun ω (r : Fin m) ↦ reflectedIncrement X (r.1 + 1) ω) :=
    measurable_pi_iff.mpr fun r ↦ measurable_reflectedIncrement hX.measurable_walk (r.1 + 1)
  have hm2 : Measurable (fun ξ (r : Fin m) ↦ excursionRep (2 * (r.1 + 1)) ξ) :=
    measurable_pi_iff.mpr fun r ↦ measurable_excursionRep (2 * (r.1 + 1))
  refine Measure.ext_of_singleton fun t ↦ ?_
  rw [Measure.map_apply hm1 (measurableSet_singleton t),
    Measure.map_apply hm2 (measurableSet_singleton t), ← ENNReal.ofReal_toReal (measure_ne_top P _),
    ← ENNReal.ofReal_toReal (measure_ne_top (orrwExcursionMeasure c) _)]
  refine congrArg ENNReal.ofReal ?_
  have hind_exc : iIndepFun (fun (r : Fin m) ξ ↦ excursionRep (2 * (r.1 + 1)) ξ)
      (orrwExcursionMeasure c) :=
    (iIndepFun_excursionRep c).precomp fun _ _ h ↦ Fin.ext (by omega)
  have hprod_exc := hind_exc.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun r ↦ {t r}) (fun r _ ↦ measurableSet_singleton (t r))
  rw [show (fun ω (r : Fin m) ↦ reflectedIncrement X (r.1 + 1) ω) ⁻¹' {t} =
      {ω | ∀ r : Fin m, reflectedIncrement X (r.1 + 1) ω = t r} by ext ω; simp [funext_iff]]
  change P.real {ω | ∀ r : Fin m, reflectedIncrement X (r.1 + 1) ω = t r} =
    (orrwExcursionMeasure c).real ((fun ξ (r : Fin m) ↦ excursionRep (2 * (r.1 + 1)) ξ) ⁻¹' {t})
  rw [measureReal_reflectedIncrement_fin hX m t,
    show (fun ξ (r : Fin m) ↦ excursionRep (2 * (r.1 + 1)) ξ) ⁻¹' {t} =
      ⋂ r ∈ (Finset.univ : Finset (Fin m)),
        (fun ξ ↦ excursionRep (2 * (r.1 + 1)) ξ) ⁻¹' {t r} by ext ξ; simp [funext_iff],
    Measure.real, hprod_exc, ENNReal.toReal_prod]; rfl

private lemma map_reflectedIncrement_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X)
    {j : ℕ} (hj : 1 ≤ j) :
    P.map (reflectedIncrement X j) = (orrwExcursionMeasure c).map (excursionRep (2 * j)) := by
  let idx : Fin j := ⟨j - 1, by omega⟩
  rw [show reflectedIncrement X j = (fun u : Fin j → ℕ ↦ u idx) ∘
        (fun ω (r : Fin j) ↦ reflectedIncrement X (r.1 + 1) ω) by
          ext ω; simp [idx, Nat.sub_add_cancel hj],
      show excursionRep (2 * j) = (fun u : Fin j → ℕ ↦ u idx) ∘
        (fun ξ (r : Fin j) ↦ excursionRep (2 * (r.1 + 1)) ξ) by
          ext ξ; simp [idx, Nat.sub_add_cancel hj],
      ← Measure.map_map (measurable_pi_apply idx)
        (measurable_pi_iff.mpr fun r ↦ measurable_reflectedIncrement hX.measurable_walk (r.1 + 1)),
      ← Measure.map_map (measurable_pi_apply idx)
        (measurable_pi_iff.mpr fun r ↦ measurable_excursionRep (2 * (r.1 + 1))),
      map_reflectedIncrement_fin_eq hX j]

/-- Mutual independence of the reflected waiting-time increments
`(reflectedIncrement X (j + 1))_{j : ℕ}`. -/
theorem IsReflectedOnceReinforcedWalk.iIndepFun_reflectedIncrement_succ {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    iIndepFun (fun j : ℕ ↦ reflectedIncrement X (j + 1)) P := by
  have hind_exc : iIndepFun (fun j : ℕ ↦ excursionRep (2 * (j + 1))) (orrwExcursionMeasure c) :=
    (iIndepFun_excursionRep c).precomp fun _ _ h ↦ by omega
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_exc ⊢
  intro S s hs; let m : ℕ := S.sup id + 1
  have hlt_m : ∀ j ∈ S, j < m := fun j hj ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  let U : Set (Fin m → ℕ) := {u | ∀ j (hj : j ∈ S), u ⟨j, hlt_m j hj⟩ ∈ s j}
  have hm1 : Measurable (fun ω (r : Fin m) ↦ reflectedIncrement X (r.1 + 1) ω) :=
    measurable_pi_iff.mpr fun r ↦ measurable_reflectedIncrement hX.measurable_walk (r.1 + 1)
  have hm2 : Measurable (fun ξ (r : Fin m) ↦ excursionRep (2 * (r.1 + 1)) ξ) :=
    measurable_pi_iff.mpr fun r ↦ measurable_excursionRep (2 * (r.1 + 1))
  have hpre1 : (⋂ j ∈ S, reflectedIncrement X (j + 1) ⁻¹' s j) =
      (fun ω (r : Fin m) ↦ reflectedIncrement X (r.1 + 1) ω) ⁻¹' U := by ext ω; simp [U]
  have hpre2 : (⋂ j ∈ S, excursionRep (2 * (j + 1)) ⁻¹' s j) =
      (fun ξ (r : Fin m) ↦ excursionRep (2 * (r.1 + 1)) ξ) ⁻¹' U := by ext ξ; simp [U]
  have hmap := congrArg (fun ν ↦ ν U) (map_reflectedIncrement_fin_eq hX m)
  rw [Measure.map_apply hm1 MeasurableSet.of_discrete,
    Measure.map_apply hm2 MeasurableSet.of_discrete, ← hpre1, ← hpre2] at hmap
  rw [hmap, hind_exc S hs]; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have h1 := congrArg (fun ν ↦ ν (s j)) (map_reflectedIncrement_eq hX (by omega : 1 ≤ j + 1))
  rw [Measure.map_apply (measurable_reflectedIncrement hX.measurable_walk (j + 1)) (hs j hj),
    Measure.map_apply (measurable_excursionRep (2 * (j + 1))) (hs j hj)] at h1
  exact h1.symm

/-- Mutual independence of the reflected waiting-time increments
`(reflectedIncrement X j)_{j ≥ 1}`. -/
theorem IsReflectedOnceReinforcedWalk.iIndepFun_reflectedIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    iIndepFun (fun j : {j : ℕ // 1 ≤ j} ↦ reflectedIncrement X j.1) P := by
  have hg : Function.Injective (fun j : {j : ℕ // 1 ≤ j} ↦ j.1 - 1) := by
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ (h : j₁ - 1 = j₂ - 1); exact Subtype.ext (show j₁ = j₂ by omega)
  convert hX.iIndepFun_reflectedIncrement_succ.precomp hg using 1
  ext ⟨j, hj⟩ ω; exact (Nat.sub_add_cancel hj).symm ▸ rfl

/-- Each waiting-time increment `reflectedIncrement X j` (`j ≥ 1`) has the same distribution as
`excursionRep (2 * j)` under `orrwExcursionMeasure c`. -/
theorem IsReflectedOnceReinforcedWalk.identDistrib_reflectedIncrement {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {j : ℕ} (hj : 1 ≤ j) :
    IdentDistrib (reflectedIncrement X j) (excursionRep (2 * j)) P (orrwExcursionMeasure c) :=
  ⟨(measurable_reflectedIncrement hX.measurable_walk j).aemeasurable,
    (measurable_excursionRep (2 * j)).aemeasurable, map_reflectedIncrement_eq hX hj⟩

/-- The increment sequence `(reflectedIncrement X (j + 1))_{j : ℕ}` under `P` has the same joint
distribution on `ℕ → ℕ` as `(excursionRep (2 * (j + 1)))_{j : ℕ}` under
`orrwExcursionMeasure c`. -/
theorem IsReflectedOnceReinforcedWalk.identDistrib_reflectedIncrement_seq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    IdentDistrib (fun ω (j : ℕ) ↦ reflectedIncrement X (j + 1) ω)
      (fun ξ (j : ℕ) ↦ excursionRep (2 * (j + 1)) ξ) P (orrwExcursionMeasure c) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm1 : ∀ j, Measurable (reflectedIncrement X (j + 1)) := fun j ↦
    measurable_reflectedIncrement hX.measurable_walk (j + 1)
  have hm2 : ∀ j, Measurable (excursionRep (2 * (j + 1))) := fun j ↦
    measurable_excursionRep (2 * (j + 1))
  refine ⟨(measurable_pi_iff.mpr hm1).aemeasurable, (measurable_pi_iff.mpr hm2).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm1).mp hX.iIndepFun_reflectedIncrement_succ,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hm2).mp
      ((iIndepFun_excursionRep c).precomp fun _ _ h ↦ by omega)]
  congrm Measure.infinitePi fun j ↦ ?_; exact map_reflectedIncrement_eq hX (by omega)

/-- For every `n ≥ 1`, the level hitting time `reflectedHitTime X n` under `P` has the same
distribution as `1 + ∑_{1 ≤ j < n} excursionRep (2 * j)` under `orrwExcursionMeasure c`. -/
theorem IsReflectedOnceReinforcedWalk.identDistrib_reflectedHitTime {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {n : ℕ} (hn : 1 ≤ n) :
    IdentDistrib (reflectedHitTime X n)
      (fun ξ ↦ 1 + ∑ j ∈ Finset.Ico 1 n, excursionRep (2 * j) ξ) P (orrwExcursionMeasure c) := by
  let φ : (ℕ → ℕ) → ℕ := fun u ↦ 1 + ∑ r ∈ Finset.range (n - 1), u r
  have hcomp := hX.identDistrib_reflectedIncrement_seq.comp
    (measurable_const.add (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r) : Measurable φ)
  have hsum_eq : ∀ f : ℕ → ℕ,
      1 + ∑ r ∈ Finset.range (n - 1), f (r + 1) = 1 + ∑ j ∈ Finset.Ico 1 n, f j := fun f ↦ by
    congr 1; rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [add_comm 1 r]
  have hae_left : reflectedHitTime X n =ᵐ[P] (φ ∘ fun ω j ↦ reflectedIncrement X (j + 1) ω) :=
    hX.ae_reflectedHitTime_eq_one_add_sum.mono fun ω hω ↦ by
      dsimp only [Function.comp_apply, φ]; rw [hsum_eq (fun j ↦ reflectedIncrement X j ω), hω n hn]
  have hright : (φ ∘ fun ξ j ↦ excursionRep (2 * (j + 1)) ξ) =
      fun ξ ↦ 1 + ∑ j ∈ Finset.Ico 1 n, excursionRep (2 * j) ξ :=
    funext fun ξ ↦ hsum_eq (fun j ↦ excursionRep (2 * j) ξ)
  refine ⟨(measurable_reflectedHitTime hX.measurable_walk n).aemeasurable,
    hright ▸ hcomp.aemeasurable_snd, ?_⟩
  rw [Measure.map_congr hae_left, ← hright]; exact hcomp.map_eq

/-- Single-excursion lower tail inequality for the reflected walk: for `j ≥ 1` and `m : ℕ`,
`(c / (1 + c)) * ℙ(τ_{2j} > 2 m) ≤ ℙ(T_{j+1}^+ - T_j^+ ≥ 2 m + 2)`. -/
theorem IsReflectedOnceReinforcedWalk.measureReal_reflectedIncrement_ge {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    (c / (1 + c)) * ssrwMeasure.real {b | 2 * m < ssrwExitTime (2 * j) b} ≤
      P.real {ω | 2 * m + 2 ≤ reflectedIncrement X j ω} := by
  let μ := orrwExcursionMeasure c
  have hid := (hX.identDistrib_reflectedIncrement hj).measure_mem_eq
    (s := Set.Ici (2 * m + 2)) MeasurableSet.of_discrete
  rw [show P.real {ω | 2 * m + 2 ≤ reflectedIncrement X j ω} =
    μ.real {ξ | 2 * m + 2 ≤ excursionRep (2 * j) ξ} from congrArg ENNReal.toReal hid]
  let E₁ : Set (ℕ → ℕ × (ℕ → ℕ → Bool)) := {ξ | 1 ≤ excursionY (2 * j) ξ}
  let E₂ : Set (ℕ → ℕ × (ℕ → ℕ → Bool)) := {ξ | 2 * m < excursionTau (2 * j) 0 ξ}
  have hsub : E₁ ∩ E₂ ⊆ {ξ | 2 * m + 2 ≤ excursionRep (2 * j) ξ} := by
    rintro ξ ⟨hy, htau⟩
    simp only [E₁, E₂, Set.mem_ofPred_eq] at hy htau ⊢
    rw [excursionRep_def]
    have h0 := Finset.single_le_sum (f := fun r ↦ 1 + excursionTau (2 * j) r ξ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hy)
    omega
  have hind : IndepFun (excursionY (2 * j)) (excursionTau (2 * j) 0) μ :=
    (indepFun_excursionY_excursionTau c (2 * j)).comp measurable_id (measurable_pi_apply 0)
  have hmul : μ.real (E₁ ∩ E₂) = μ.real E₁ * μ.real E₂ := by
    have hm := hind.measure_inter_preimage_eq_mul (Set.Ici 1) (Set.Ioi (2 * m))
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    change μ (E₁ ∩ E₂) = μ E₁ * μ E₂ at hm
    rw [Measure.real, hm, ENNReal.toReal_mul]; rfl
  have hE₁ : μ.real E₁ = c / (1 + c) := by
    have hcomp : E₁ = ({ξ | excursionRep (2 * j) ξ = 1})ᶜ := by
      ext ξ
      simp only [E₁, Set.mem_ofPred_eq, Set.mem_compl_iff, excursionRep_def]
      refine ⟨fun hy h1 ↦ ?_, fun hne ↦ ?_⟩
      · have h0 := Finset.single_le_sum (f := fun r ↦ 1 + excursionTau (2 * j) r ξ)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hy)
        omega
      · by_contra hy0
        have : excursionY (2 * j) ξ = 0 := by omega
        simp [this] at hne
    have hm_one : MeasurableSet {ξ | excursionRep (2 * j) ξ = 1} :=
      measurable_excursionRep (2 * j) (measurableSet_singleton 1)
    rw [hcomp, probReal_compl_eq_one_sub hm_one,
      real_excursionRep_eq_qStay hX.pos_param (by omega : 1 ≤ 2 * j) 1, qStay_one]
    simp only [true_or, ↓reduceIte]
    have hc1 : 1 + c ≠ 0 := by linarith [hX.pos_param]
    field_simp; ring
  have hE₂ : μ.real E₂ = ssrwMeasure.real {b | 2 * m < ssrwExitTime (2 * j) b} := by
    have hlaw := (hasLaw_excursionTau c (2 * j) 0).map_eq
    have hpre : E₂ = excursionTau (2 * j) 0 ⁻¹' Set.Ioi (2 * m) := rfl
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_excursionTau (2 * j) 0)
      MeasurableSet.of_discrete, hlaw,
      Measure.map_apply (measurable_ssrwExitTime (2 * j)) MeasurableSet.of_discrete]
    rfl
  calc (c / (1 + c)) * ssrwMeasure.real {b | 2 * m < ssrwExitTime (2 * j) b}
      = μ.real (E₁ ∩ E₂) := by rw [hmul, hE₁, hE₂]
    _ ≤ μ.real {ξ | 2 * m + 2 ≤ excursionRep (2 * j) ξ} :=
        measureReal_mono hsub (measure_ne_top μ _)

end JointLawAndIndependence

end Papers.arxiv_2610_36790
