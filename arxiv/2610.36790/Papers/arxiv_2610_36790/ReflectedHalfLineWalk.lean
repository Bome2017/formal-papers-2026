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

public import Papers.arxiv_2610_36790.Defs

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Reflected Once-Reinforced Random Walk on `ℤ₊`: Specification and Hitting Times

This module defines the transition law and pathwise hitting times of the once-reinforced random
walk (ORRW) on `ℤ₊` reflected at `0` with reinforcement parameter `c > 0`, and derives its basic
almost-sure properties under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36790.reflectedORRWUpProb`: upward step probability after finite history
  `x : Fin (n + 1) → ℤ`, equal to `1` at `≤ 0`, `1 / (1 + c)` at the running maximum above `0`,
  and `1 / 2` in the interior of `(0, M_n)`.
* `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk`: specification of a reflected
  once-reinforced random walk `X = (X_n)_{n ≥ 0}` started at `0` with parameter `c > 0`.
* `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.isProbabilityMeasure`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_isNearestNeighborPath`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_nonneg`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_runningMin_eq_zero`,
  `Papers.arxiv_2610_36790.IsReflectedOnceReinforcedWalk.ae_rangeWalk_eq_runningMax`:
  almost-sure nearest-neighbor path property, nonnegativity, vanishing running minimum, and
  coincidence of the range `R_n` with the running maximum `M_n`.
* `Papers.arxiv_2610_36790.reflectedHitTime`, `Papers.arxiv_2610_36790.reflectedIncrement`:
  level hitting times `T_n^+ = inf {k ≥ 0 : X_k = n}` and consecutive waiting-time increments
  `T_{j+1}^+ - T_j^+`, together with measurability and initial values `T_0^+ = 0`, `T_1^+ = 1`.

## Source correspondence

* Section 1, Remarks 1.1 and 1.2, and
  Section 2, Remark 2.3 (`\label{rem-2.3}`, `LIL-ORRW-Hu-Song-Wang-10-27.tex:324-345`) of
  `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2610_36790

/-! ### 1. Transition probabilities and reflected walk specification -/

section ReflectedWalkSpec

/-- Upward step probability of the reflected once-reinforced random walk on `ℤ₊` with
reinforcement parameter `c > 0` after history `x : Fin (n + 1) → ℤ`: `1` at or below `0`,
`1 / (1 + c)` at the running maximum above `0`, and `1 / 2` strictly between `0` and the running
maximum. -/
noncomputable def reflectedORRWUpProb (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℤ) : ℝ :=
  let M := Finset.univ.sup' Finset.univ_nonempty x
  if x (Fin.last n) ≤ 0 then 1
  else if x (Fin.last n) = M then 1 / (1 + c)
  else 1 / 2

theorem reflectedORRWUpProb_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℤ) :
    reflectedORRWUpProb c x =
      let M := Finset.univ.sup' Finset.univ_nonempty x
      if x (Fin.last n) ≤ 0 then 1
      else if x (Fin.last n) = M then 1 / (1 + c)
      else 1 / 2 := by rfl

theorem reflectedORRWUpProb_nonneg {c : ℝ} (hc : 0 < c) {n : ℕ} (x : Fin (n + 1) → ℤ) :
    0 ≤ reflectedORRWUpProb c x := by
  dsimp only [reflectedORRWUpProb]; split_ifs <;> positivity

theorem reflectedORRWUpProb_le_one {c : ℝ} (hc : 0 < c) {n : ℕ} (x : Fin (n + 1) → ℤ) :
    reflectedORRWUpProb c x ≤ 1 := by
  dsimp only [reflectedORRWUpProb]; split_ifs
  · exact le_rfl
  · rw [div_le_one (by linarith)]; linarith
  · norm_num

/-- Specification of a once-reinforced random walk `X = (X_n)_{n ≥ 0}` on `ℤ₊` reflected at `0`
with reinforcement parameter `c > 0` started at `0`. -/
structure IsReflectedOnceReinforcedWalk {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℝ) (X : ℕ → Ω → ℤ) : Prop where
  /-- Strictly positive reinforcement parameter `c > 0`. -/
  pos_param : 0 < c
  /-- Measurability of the position `X n` at every discrete step `n : ℕ`. -/
  measurable_walk : ∀ n : ℕ, Measurable (X n)
  /-- Almost-sure initial position `X 0 = 0`. -/
  start_zero : ∀ᵐ ω ∂P, X 0 ω = 0
  /-- First-step certainty `ℙ(X_1 = 1) = 1` away from the reflecting barrier at `0`. -/
  step_one : P.real {ω | X 1 ω = 1} = 1
  /-- First-step support concentrated on `{1}`. -/
  step_one_support : P {ω | X 1 ω ≠ 1} = 0
  /-- Cylinder-conditional upward step probability `reflectedORRWUpProb c x` for `n ≥ 1`. -/
  trans_up : ∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℤ),
    let E := {ω | ∀ j : Fin (n + 1), X j.1 ω = x j}
    P.real (E ∩ {ω | X (n + 1) ω = x (Fin.last n) + 1}) =
      reflectedORRWUpProb c x * P.real E
  /-- Cylinder-conditional downward step probability `1 - reflectedORRWUpProb c x` for
  `n ≥ 1`. -/
  trans_down : ∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℤ),
    let E := {ω | ∀ j : Fin (n + 1), X j.1 ω = x j}
    P.real (E ∩ {ω | X (n + 1) ω = x (Fin.last n) - 1}) =
      (1 - reflectedORRWUpProb c x) * P.real E
  /-- Nearest-neighbor step support `X_{n+1} ∈ {X_n + 1, X_n - 1}` for `n ≥ 1`. -/
  trans_support : ∀ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℤ) (y : ℤ),
    y ≠ x (Fin.last n) + 1 → y ≠ x (Fin.last n) - 1 →
    P ({ω | ∀ j : Fin (n + 1), X j.1 ω = x j} ∩ {ω | X (n + 1) ω = y}) = 0

/-- Every measure supporting an `IsReflectedOnceReinforcedWalk` is a probability measure. -/
theorem IsReflectedOnceReinforcedWalk.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    IsProbabilityMeasure P := by
  let A₁ : Set Ω := {ω | X 1 ω = 1}
  have hfin : P A₁ ≠ ⊤ := fun ht ↦ by have h := hX.step_one; simp [A₁, Measure.real, ht] at h
  have hP₁ : P A₁ = 1 := by
    rw [← ENNReal.ofReal_one, ← hX.step_one, Measure.real, ENNReal.ofReal_toReal hfin]
  have hd : Disjoint A₁ {ω | X 1 ω ≠ 1} := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
  have hU : (Set.univ : Set Ω) = A₁ ∪ {ω | X 1 ω ≠ 1} := by ext ω; simp [A₁, eq_or_ne]
  exact ⟨by rw [hU, measure_union hd (hX.measurable_walk 1 (measurableSet_singleton 1)).compl,
    hP₁, hX.step_one_support, add_zero]⟩

/-- Almost every trajectory of a reflected once-reinforced random walk is a nearest-neighbor path
started at `0`. -/
theorem IsReflectedOnceReinforcedWalk.ae_isNearestNeighborPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, IsNearestNeighborPath (fun n ↦ X n ω) := by
  have hge : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      X (n + 1) ω = X n ω + 1 ∨ X (n + 1) ω = X n ω - 1 := ae_all_iff.mpr fun n ↦
    if hn : 1 ≤ n then (ae_iff.mpr (measure_mono_null (t := ⋃ (x : Fin (n + 1) → ℤ) (y : ℤ)
          (_ : y ≠ x (Fin.last n) + 1 ∧ y ≠ x (Fin.last n) - 1),
          {ω | ∀ j : Fin (n + 1), X j.1 ω = x j} ∩ {ω | X (n + 1) ω = y})
        (fun ω hω ↦ Set.mem_iUnion.mpr ⟨fun j ↦ X j.1 ω, Set.mem_iUnion.mpr
          ⟨X (n + 1) ω, Set.mem_iUnion.mpr ⟨by simpa [not_or] using hω, fun _ ↦ rfl, rfl⟩⟩⟩)
        (measure_iUnion_null fun x ↦ measure_iUnion_null fun y ↦ measure_iUnion_null fun h ↦
          hX.trans_support n hn x y h.1 h.2))).mono fun _ hω _ ↦ hω
    else Eventually.of_forall fun _ h ↦ absurd h hn
  filter_upwards [hX.start_zero, ae_iff.mpr hX.step_one_support, hge] with ω h0 h1ω hgeω
  rw [isNearestNeighborPath_iff]; refine ⟨h0, fun n ↦ ?_⟩
  rcases n with _ | n
  · left; change X 1 ω = X 0 ω + 1; rw [h0, h1ω]; rfl
  · exact hgeω (n + 1) (by omega)

/-- Almost every trajectory of a reflected once-reinforced random walk stays nonnegative at all
times `n : ℕ`. -/
theorem IsReflectedOnceReinforcedWalk.ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ X n ω := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [ae_all_iff]; intro n; induction n with
  | zero => exact hX.start_zero.mono fun _ h0 ↦ h0.ge
  | succ n ih =>
    rcases n with _ | n
    · exact (ae_iff.mpr hX.step_one_support).mono fun _ h1 ↦ by change 0 ≤ X 1 _; omega
    · have hnull : P ({ω | X (n + 1) ω = 0} ∩ {ω | X (n + 2) ω = -1}) = 0 :=
        measure_mono_null (t := ⋃ x : {x : Fin (n + 2) → ℤ // x (Fin.last (n + 1)) = 0},
            {ω | ∀ j : Fin (n + 2), X j.1 ω = x.1 j} ∩ {ω | X (n + 2) ω = -1})
          (fun ω ⟨h0, hneg⟩ ↦ Set.mem_iUnion.mpr ⟨⟨fun j ↦ X j.1 ω, h0⟩, fun _ ↦ rfl, hneg⟩)
          (measure_iUnion_null fun ⟨x, hx⟩ ↦ by
            have hr := hX.trans_down (n + 1) (by omega) x; dsimp only at hr
            rw [reflectedORRWUpProb_def] at hr; dsimp only at hr
            rw [hx, ite_eq_left_iff.mpr (by omega), sub_self, zero_mul, zero_sub] at hr
            exact (ENNReal.toReal_eq_zero_iff _).mp hr |>.resolve_right (measure_ne_top P _))
      have hnot : ∀ᵐ ω ∂P, ¬ (X (n + 1) ω = 0 ∧ X (n + 2) ω = -1) := by
        rw [ae_iff]; simpa [Set.inter_def] using hnull
      filter_upwards [ih, hX.ae_isNearestNeighborPath, hnot] with ω hge0 hpath hno
      have hst := hpath.step (n + 1); change 0 ≤ X (n + 2) ω
      change X (n + 2) ω = X (n + 1) ω + 1 ∨ X (n + 2) ω = X (n + 1) ω - 1 at hst; omega

/-- Almost surely, the running minimum of a reflected once-reinforced random walk vanishes at all
times `n : ℕ`. -/
theorem IsReflectedOnceReinforcedWalk.ae_runningMin_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, runningMin X n ω = 0 :=
  (hX.start_zero.and hX.ae_nonneg).mono fun ω ⟨h0, hnn⟩ n ↦ by
    rw [runningMin_def]; exact le_antisymm ((pathMin_le (Nat.zero_le n)).trans h0.le)
      (by rw [pathMin_def]; exact Finset.le_inf' _ _ fun j _ ↦ hnn j)

/-- Almost surely, the range process of a reflected once-reinforced random walk coincides with its
running maximum at all times `n : ℕ`. -/
theorem IsReflectedOnceReinforcedWalk.ae_rangeWalk_eq_runningMax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (rangeWalk X n ω : ℤ) = runningMax X n ω :=
  hX.ae_runningMin_eq_zero.mono fun ω hm n ↦ by
    rw [rangeWalk_def, coe_pathRange, ← runningMax_def, ← runningMin_def, hm n, sub_zero]

end ReflectedWalkSpec

/-! ### 2. Level hitting times, increments, and initial values -/

section ReflectedHitTimes

private lemma nat_sInf_eq_of_mem_of_lt {S : Set ℕ} {m : ℕ} (hm : m ∈ S) (hmin : ∀ j < m, j ∉ S) :
    sInf S = m :=
  le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ fun j hj ↦ by_contra fun h ↦
    hmin j (not_le.mp h) hj)

private lemma nat_sInf_eq_iff_local {S : Set ℕ} {m : ℕ} :
    sInf S = m ↔ (m = 0 ∧ (0 ∈ S ∨ S = ∅)) ∨ (0 < m ∧ m ∈ S ∧ ∀ j < m, j ∉ S) :=
  ⟨fun hs ↦ if hm : m = 0 then Or.inl ⟨hm, S.eq_empty_or_nonempty.elim Or.inr fun h ↦
      Or.inl (by subst hm; exact hs ▸ Nat.sInf_mem h)⟩
    else Or.inr ⟨Nat.pos_of_ne_zero hm, hs ▸ Nat.sInf_mem (by_contra fun he ↦ by
        rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at hs; omega),
      fun j _ hjS ↦ absurd (Nat.sInf_le hjS) (by omega)⟩,
   by rintro (⟨rfl, h0 | rfl⟩ | ⟨_, hmS, hmin⟩)
      · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
      · exact Nat.sInf_empty
      · exact nat_sInf_eq_of_mem_of_lt hmS hmin⟩

private lemma measurable_sInf_of_pred_local {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → Prop} (hP : ∀ s : ℕ, MeasurableSet {ω | P s ω}) :
    Measurable (fun ω ↦ sInf {s : ℕ | P s ω}) := measurable_to_countable' fun m ↦ by
  rw [show (fun ω ↦ sInf {s : ℕ | P s ω}) ⁻¹' {m} = if m = 0 then
      {ω | P 0 ω} ∪ ⋂ s : ℕ, {ω | ¬ P s ω}
    else {ω | P m ω} ∩ ⋂ j ∈ Finset.range m, {ω | ¬ P j ω} by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, nat_sInf_eq_iff_local]
    split_ifs with hm0 <;> simp [hm0, Nat.pos_of_ne_zero, Set.eq_empty_iff_forall_notMem]]
  split_ifs
  · exact (hP 0).union (MeasurableSet.iInter fun s ↦ (hP s).compl)
  · exact (hP m).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl)

/-- First hitting time `T_n^+ = inf {k ≥ 0 : X_k = n}` of level `n : ℕ` for a walk `X`. -/
noncomputable def reflectedHitTime {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℕ :=
  sInf {k : ℕ | X k ω = (n : ℤ)}

/-- Waiting-time increment `T_{j+1}^+ - T_j^+` between consecutive level hitting times. -/
noncomputable def reflectedIncrement {Ω : Type*} (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) : ℕ :=
  reflectedHitTime X (j + 1) ω - reflectedHitTime X j ω

theorem reflectedHitTime_def {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    reflectedHitTime X n ω = sInf {k : ℕ | X k ω = (n : ℤ)} := by rfl

theorem reflectedIncrement_def {Ω : Type*} (X : ℕ → Ω → ℤ) (j : ℕ) (ω : Ω) :
    reflectedIncrement X j ω = reflectedHitTime X (j + 1) ω - reflectedHitTime X j ω := by rfl

/-- If trajectory `X · ω` visits level `n`, it is at level `n` at time `reflectedHitTime X n ω`.
-/
theorem reflectedHitTime_mem {Ω : Type*} {X : ℕ → Ω → ℤ} {n : ℕ} {ω : Ω}
    (hwit : ∃ k : ℕ, X k ω = (n : ℤ)) :
    X (reflectedHitTime X n ω) ω = (n : ℤ) :=
  Nat.sInf_mem (s := {k : ℕ | X k ω = (n : ℤ)}) hwit

/-- If `X k ω = n`, then `reflectedHitTime X n ω ≤ k`. -/
theorem reflectedHitTime_le {Ω : Type*} {X : ℕ → Ω → ℤ} {n k : ℕ} {ω : Ω}
    (hk : X k ω = (n : ℤ)) :
    reflectedHitTime X n ω ≤ k :=
  Nat.sInf_le (s := {m : ℕ | X m ω = (n : ℤ)}) hk

/-- Characterization of `reflectedHitTime X n ω = m` by hitting at `m` and avoiding `n` before `m`.
-/
theorem reflectedHitTime_eq_of_mem_of_lt {Ω : Type*} {X : ℕ → Ω → ℤ} {n m : ℕ} {ω : Ω}
    (hm : X m ω = (n : ℤ)) (hmin : ∀ k < m, X k ω ≠ (n : ℤ)) :
    reflectedHitTime X n ω = m :=
  nat_sInf_eq_of_mem_of_lt hm hmin

/-- Measurability of the level hitting time `reflectedHitTime X n` when every coordinate `X k`
is measurable. -/
theorem measurable_reflectedHitTime {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (n : ℕ) : Measurable (reflectedHitTime X n) :=
  measurable_sInf_of_pred_local fun k ↦ hX k (measurableSet_singleton (n : ℤ))

/-- Measurability of the level waiting-time increment `reflectedIncrement X j` when every
coordinate `X k` is measurable. -/
theorem measurable_reflectedIncrement {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (j : ℕ) : Measurable (reflectedIncrement X j) :=
  (measurable_reflectedHitTime hX (j + 1)).sub (measurable_reflectedHitTime hX j)

/-- Almost surely, the level hitting time of `0` equals `0`. -/
theorem IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, reflectedHitTime X 0 ω = 0 :=
  hX.start_zero.mono fun _ h0 ↦ Nat.eq_zero_of_le_zero (reflectedHitTime_le (by simpa using h0))

/-- Almost surely, the level hitting time of `1` equals `1`. -/
theorem IsReflectedOnceReinforcedWalk.ae_reflectedHitTime_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, reflectedHitTime X 1 ω = 1 := by
  filter_upwards [hX.start_zero, ae_iff.mpr hX.step_one_support] with ω h0 h1
  refine reflectedHitTime_eq_of_mem_of_lt (by simpa using h1) fun k hk ↦ ?_
  obtain rfl : k = 0 := by omega
  intro h; rw [h0] at h; exact absurd h (by decide)

end ReflectedHitTimes

end Papers.arxiv_2610_36790
