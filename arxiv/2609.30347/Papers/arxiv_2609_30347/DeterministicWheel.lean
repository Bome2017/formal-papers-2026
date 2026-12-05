module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30347.WheelPercolation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic `ringWord` One-Ring Wheel Model

Formalizes the deterministic `ringWord` one-ring wheel model (`\label{sec:bulk}`, lines 178–186)
of `arXiv:2609.30347v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `cycVCount`, `detWheelExpectedComponents`, `expected_detWheelNewComponentCount`,
  `cycVCount_ringWord_le_one`, `sum_detWheel_spokeAbsent_eq`, `ringWord_wheel_diff_le`.

## Source correspondence

* `curvature-percolation-homology.tex`, Section 4.3
  (`\label{sec:bulk}`, lines 178–186).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter Topology MeasureTheory intervalIntegral

/-! ### 1. Deterministic `ringWord` One-Ring Wheel Model -/

/-- Number of `.vType` vertices in the length-`k` cyclic subword of `w` starting at index `i`
(`\label{sec:bulk}`, lines 178–186). -/
@[expose]
def cycVCount (w : List RingVertexType) (i k : ℕ) : ℕ :=
  ((Finset.range k).filter fun m ↦ w.getD ((i + m) % w.length) .eType == .vType).card

theorem cycVCount_def (w : List RingVertexType) (i k : ℕ) :
    cycVCount w i k =
      ((Finset.range k).filter fun m ↦ w.getD ((i + m) % w.length) .eType == .vType).card := rfl

/-- Exact expected number of new components contributed by a cycle with deterministic vertex-type
word `w` at bond probability `p` (`\label{sec:bulk}`, lines 178–186): an `.eType` vertex lacks an
inward spoke with probability `1 - p`, while a `.vType` vertex lacks both inward spokes with
probability `(1 - p) ^ 2`. -/
@[expose]
def detWheelExpectedComponents (p : ℝ) (w : List RingVertexType) : ℝ :=
  (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 1 (w.length - 1),
    (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) +
  (w.length : ℝ) * (1 - p) * p ^ (w.length - 1) * (1 - p) ^ (w.length + w.count .vType) +
  p ^ w.length * (1 - p) ^ (w.length + w.count .vType)

@[simp]
theorem detWheelExpectedComponents_apply (p : ℝ) (w : List RingVertexType) :
    detWheelExpectedComponents p w =
      (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 1 (w.length - 1),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) +
      (w.length : ℝ) * (1 - p) * p ^ (w.length - 1) * (1 - p) ^ (w.length + w.count .vType) +
      p ^ w.length * (1 - p) ^ (w.length + w.count .vType) := rfl

private lemma sum_bernoulli_ind {α : Type*} [Fintype α] [DecidableEq α] (w : α → Bool → ℝ)
    (A : Finset α) (f : α → Bool) [DecidablePred fun u : α → Bool ↦ ∀ a ∈ A, u a = f a] :
    (∑ u : α → Bool, (∏ a : α, w a (u a)) * if ∀ a ∈ A, u a = f a then (1 : ℝ) else 0) =
      (∏ a ∈ A, w a (f a)) * ∏ a ∈ Finset.univ \ A, (w a true + w a false) := by
  have hfac : ∀ u : α → Bool,
      (∏ a : α, w a (u a)) * (if ∀ a ∈ A, u a = f a then (1 : ℝ) else 0) =
      ∏ a : α, if a ∈ A then (if u a = f a then w a (u a) else 0) else w a (u a) := fun u ↦ by
    by_cases hu : ∀ a ∈ A, u a = f a
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hu hn), mul_one]
      exact Finset.prod_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha, hu]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hu), mul_zero]
      push Not at hu
      obtain ⟨a₀, ha₀, hne⟩ := hu
      exact (Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀, hne])).symm
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun a b ↦ if a ∈ A then (if b = f a then w a b else 0) else w a b)]
  have hterm : ∀ a : α,
      (∑ b : Bool, if a ∈ A then (if b = f a then w a b else 0) else w a b) =
      if a ∈ A then w a (f a) else w a true + w a false := fun a ↦ by
    rw [Fintype.sum_bool]
    by_cases ha : a ∈ A <;> cases f a <;> simp [ha]
  simp_rw [hterm]
  rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun a ha ↦ by simp [ha]
  · exact Finset.prod_congr rfl fun a ha ↦ by simp [(Finset.mem_sdiff.mp ha).2]

private def ringShiftW {r : ℕ} (i : Fin r) (m : ℕ) : Fin r :=
  ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩

private lemma ringShiftW_inj {r : ℕ} (i : Fin r) {m₁ m₂ : ℕ} (hm₁ : m₁ < r) (hm₂ : m₂ < r)
    (h : ringShiftW i m₁ = ringShiftW i m₂) : m₁ = m₂ := by
  have hval : (i.1 + m₁) % r = (i.1 + m₂) % r := congrArg Fin.val h
  have hi : i.1 < r := i.2
  have hmod : ∀ m < r, (i.1 + m) % r = if i.1 + m < r then i.1 + m else i.1 + m - r := fun m hm ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show i.1 + m = (i.1 + m - r) + r by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod m₁ hm₁, hmod m₂ hm₂] at hval
  split_ifs at hval <;> omega

private lemma ringShiftW_ne_prev {r : ℕ} (i : Fin r) {m : ℕ} (hm : m < r - 1) :
    ringShiftW i m ≠ cyclicPrev i.pos i := by
  intro h
  have hval : (i.1 + m) % r = (i.1 + (r - 1)) % r := congrArg Fin.val h
  have hmod : ∀ k < r, (i.1 + k) % r = if i.1 + k < r then i.1 + k else i.1 + k - r := fun k hk ↦ by
    split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · conv_lhs => rw [show i.1 + k = (i.1 + k - r) + r by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hi : i.1 < r := i.2
  rw [hmod m (by omega), hmod (r - 1) (by omega)] at hval
  split_ifs at hval <;> omega

private lemma exists_ringShiftW {r : ℕ} (i j : Fin r) :
    ∃ m : ℕ, m < r ∧ ringShiftW i m = j := by
  refine ⟨(j.1 + r - i.1) % r, Nat.mod_lt _ i.pos, ?_⟩
  ext
  have hi : i.1 < r := i.2
  have hj : j.1 < r := j.2
  simp only [ringShiftW]
  rw [Nat.add_mod_mod, show i.1 + (j.1 + r - i.1) = j.1 + r by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

private lemma card_filter_univ_eq_count (w : List RingVertexType) :
    (Finset.univ.filter fun b : Fin w.length ↦ w.getD b.1 .eType == .vType).card =
      w.count .vType := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter, List.length_cons, Fin.sum_univ_succ (n := xs.length), List.count_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      ← Finset.card_filter, ih]
    cases x <;> simp [add_comm]

private lemma card_filter_arc_eq_cycVCount (w : List RingVertexType) (i : Fin w.length)
    {k : ℕ} (_hk : k ≤ w.length) :
    (((Finset.range k).image (ringShiftW i)).filter
      fun b : Fin w.length ↦ w.getD b.1 .eType == .vType).card = cycVCount w i k := by
  rw [Finset.card_filter, Finset.sum_image (fun m₁ hm₁ m₂ hm₂ h ↦
    ringShiftW_inj i (by rw [Finset.coe_range, Set.mem_Iio] at hm₁; omega)
      (by rw [Finset.coe_range, Set.mem_Iio] at hm₂; omega) h),
    cycVCount_def, Finset.card_filter]
  rfl

private lemma sum_detWheel_spoke_arc {w : List RingVertexType} (p : ℝ)
    (B : Finset (Fin w.length)) :
    (∑ sp : Fin w.length → Bool × Bool,
      (∏ j : Fin w.length, (if (sp j).1 then 1 - p else p) * (if (sp j).2 then 1 - p else p)) *
      (if ∀ b ∈ B,
        twoTypeWheelSpokeAbsent (fun i : Fin w.length ↦ w.getD i.1 .eType) sp b = true
        then (1 : ℝ) else 0)) =
      (1 - p) ^ (B.card + (B.filter fun b : Fin w.length ↦ w.getD b.1 .eType == .vType).card) := by
  classical
  let e : (Fin w.length → Bool × Bool) ≃ (Fin w.length × Bool → Bool) :=
    { toFun := fun sp x ↦ if x.2 then (sp x.1).2 else (sp x.1).1
      invFun := fun g j ↦ (g (j, false), g (j, true))
      left_inv := fun sp ↦ funext fun _ ↦ rfl
      right_inv := fun g ↦ funext fun ⟨_, b⟩ ↦ by cases b <;> rfl }
  let wt : Fin w.length × Bool → Bool → ℝ := fun _ c ↦ if c then 1 - p else p
  let A : Finset (Fin w.length × Bool) :=
    B.image (·, false) ∪
      (B.filter fun b : Fin w.length ↦ w.getD b.1 .eType == .vType).image (·, true)
  have hiff : ∀ sp : Fin w.length → Bool × Bool,
      (∀ b ∈ B, twoTypeWheelSpokeAbsent (fun i : Fin w.length ↦ w.getD i.1 .eType) sp b = true) ↔
      (∀ x ∈ A, e sp x = true) := fun sp ↦ by
    simp only [A, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro h ⟨j, c⟩ (⟨b, hb, h1⟩ | ⟨b, ⟨hb, hv⟩, h1⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have hjb := h b hb
        cases hty : w.getD b.1 .eType
        · rw [twoTypeWheelSpokeAbsent_eType _ _ hty] at hjb; simp [e, hjb]
        · rw [twoTypeWheelSpokeAbsent_vType _ _ hty, Bool.and_eq_true] at hjb; simp [e, hjb.1]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        have hjb := h b hb
        have hv' : w.getD b.1 .eType = .vType := by simpa using hv
        rw [twoTypeWheelSpokeAbsent_vType _ _ hv', Bool.and_eq_true] at hjb
        simp [e, hjb.2]
    · intro h b hb
      have h1 : (sp b).1 = true := h (b, false) (Or.inl ⟨b, hb, rfl⟩)
      cases hty : w.getD b.1 .eType
      · exact (twoTypeWheelSpokeAbsent_eType _ _ hty).trans h1
      · have h2 : (sp b).2 = true := by
          have hmem :
              ∃ a, (a ∈ B ∧ (w.getD a.1 .eType == .vType) = true) ∧ (a, true) = (b, true) :=
            ⟨b, ⟨hb, by simp only [hty, beq_self_eq_true]⟩, rfl⟩
          exact h (b, true) (Or.inr hmem)
        rw [twoTypeWheelSpokeAbsent_vType _ _ hty, h1, h2]
        rfl
  have hprod : ∀ sp : Fin w.length → Bool × Bool,
      (∏ j : Fin w.length, (if (sp j).1 then 1 - p else p) * (if (sp j).2 then 1 - p else p)) =
      ∏ x : Fin w.length × Bool, wt x (e sp x) := fun sp ↦ by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.prod_bool]
    simp [wt, e, mul_comm]
  rw [Fintype.sum_equiv e _ (fun u ↦ (∏ x, wt x (u x)) * if ∀ x ∈ A, u x = true then 1 else 0)
    (fun sp ↦ by
      rw [hprod sp]
      by_cases h : ∀ b ∈ B,
          twoTypeWheelSpokeAbsent (fun i : Fin w.length ↦ w.getD i.1 .eType) sp b = true
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd ((hiff sp).mp h) hn)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd ((hiff sp).mpr hp) h)])]
  rw [sum_bernoulli_ind]
  have hdisj : Disjoint (B.image (·, false))
      ((B.filter fun b : Fin w.length ↦ w.getD b.1 .eType == .vType).image (·, true)) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact Bool.noConfusion (Prod.mk.inj h).2
  have hcardA : A.card =
      B.card + (B.filter fun b : Fin w.length ↦ w.getD b.1 .eType == .vType).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
  have hp1 : (∏ x ∈ A, wt x true) = (1 - p) ^ A.card := by simp [wt]
  have hp2 : (∏ x ∈ Finset.univ \ A, (wt x true + wt x false)) = 1 :=
    Finset.prod_eq_one fun x _ ↦ by simp [wt]
  rw [hp1, hp2, mul_one, hcardA]

/-- Exact deterministic expectation identity for a fixed vertex-type word `w` (`\label{sec:bulk}`,
lines 178–186). -/
theorem expected_detWheelNewComponentCount {w : List RingVertexType} (hw : 3 ≤ w.length) (p : ℝ) :
    ∑ ω : (Fin w.length → Bool) × (Fin w.length → Bool × Bool),
        (∏ i : Fin w.length, if ω.1 i then p else 1 - p) *
        (∏ i : Fin w.length, (if (ω.2 i).1 then 1 - p else p) * (if (ω.2 i).2 then 1 - p else p)) *
        (wheelNewComponentCount w.length ω.1
          (twoTypeWheelSpokeAbsent (fun i : Fin w.length ↦ w.getD i.1 .eType) ω.2) : ℝ) =
      detWheelExpectedComponents p w := by
  classical
  set r := w.length
  let vtype : Fin r → RingVertexType := fun i ↦ w.getD i.1 .eType
  let rimW : (Fin r → Bool) → ℝ := fun rim ↦ ∏ i : Fin r, if rim i then p else 1 - p
  let spW : (Fin r → Bool × Bool) → ℝ := fun sp ↦
    ∏ i : Fin r, (if (sp i).1 then 1 - p else p) * (if (sp i).2 then 1 - p else p)
  have hcyl : ∀ (A B : Finset (Fin r)) (f : Fin r → Bool),
      (∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
        rimW ω.1 * spW ω.2 *
        (if (∀ a ∈ A, ω.1 a = f a) ∧ (∀ b ∈ B, twoTypeWheelSpokeAbsent vtype ω.2 b = true)
          then (1 : ℝ) else 0)) =
      (∏ a ∈ A, if f a then p else 1 - p) *
        (1 - p) ^ (B.card + (B.filter fun b : Fin r ↦ w.getD b.1 .eType == .vType).card) := by
    intro A B f
    have hind : ∀ (rim : Fin r → Bool) (sp : Fin r → Bool × Bool),
        rimW rim * spW sp *
          (if (∀ a ∈ A, rim a = f a) ∧ (∀ b ∈ B, twoTypeWheelSpokeAbsent vtype sp b = true)
            then (1 : ℝ) else 0) =
        (rimW rim * if ∀ a ∈ A, rim a = f a then 1 else 0) *
        (spW sp * if ∀ b ∈ B, twoTypeWheelSpokeAbsent vtype sp b = true then 1 else 0) := by
      intro rim sp
      by_cases hA : ∀ a ∈ A, rim a = f a <;>
        by_cases hB : ∀ b ∈ B, twoTypeWheelSpokeAbsent vtype sp b = true
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hA, hB⟩ hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hA hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hB hn)]
        ring
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2 hB),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hB)]
        ring
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp.1 hA),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hA)]
        ring
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp.1 hA),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hA)]
        ring
    rw [Fintype.sum_prod_type]
    simp_rw [hind, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · have hsb := sum_bernoulli_ind (fun (_ : Fin r) (b : Bool) ↦ if b then p else 1 - p) A f
      have h2 : (∏ a ∈ Finset.univ \ A, ((if true then p else 1 - p) +
        if false then p else 1 - p)) = 1 := Finset.prod_eq_one fun _ _ ↦ by simp
      rw [h2, mul_one] at hsb
      exact hsb
    · exact sum_detWheel_spoke_arc p B
  have hfull : (∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
      rimW ω.1 * spW ω.2 *
      (if fullCycle ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) then (1 : ℝ) else 0)) =
      p ^ r * (1 - p) ^ (r + w.count .vType) := by
    have hiff : ∀ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
        fullCycle ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) ↔
        (∀ a ∈ (Finset.univ : Finset (Fin r)), ω.1 a = true) ∧
        (∀ b ∈ (Finset.univ : Finset (Fin r)), twoTypeWheelSpokeAbsent vtype ω.2 b = true) :=
      fun ω ↦ by simp [fullCycle_iff]
    simp_rw [fun ω ↦ if_congr (hiff ω) (rfl : (1 : ℝ) = 1) (rfl : (0 : ℝ) = 0)]
    rw [hcyl, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_filter_univ_eq_count]
    simp
  have hlong : ∀ i : Fin r, (∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
      rimW ω.1 * spW ω.2 *
      (if longRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i then (1 : ℝ) else 0)) =
      (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) := by
    intro i
    let f : Fin r → Bool := fun x ↦ if x = cyclicPrev i.pos i then false else true
    have hiff : ∀ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
        longRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i ↔
        (∀ a ∈ (Finset.univ : Finset (Fin r)), ω.1 a = f a) ∧
        (∀ b ∈ (Finset.univ : Finset (Fin r)), twoTypeWheelSpokeAbsent vtype ω.2 b = true) := by
      intro ω
      rw [longRun_iff]
      constructor
      · rintro ⟨hprev, hmid, hspoke⟩
        refine ⟨fun a _ ↦ ?_, fun b _ ↦ hspoke b⟩
        dsimp only [f]
        split_ifs with ha
        · exact ha ▸ hprev
        · obtain ⟨m, hm, rfl⟩ := exists_ringShiftW i a
          have hm_ne : m ≠ r - 1 := fun h ↦ by
            have heq : ringShiftW i m = cyclicPrev i.pos i := by
              ext; rw [ringShiftW, cyclicPrev_val, h]
            exact ha heq
          exact hmid ⟨m, by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_, fun j ↦ h2 j (Finset.mem_univ j)⟩
        · simpa [f] using h1 (cyclicPrev i.pos i) (Finset.mem_univ _)
        · intro m
          have hm := h1 (ringShiftW i m.1) (Finset.mem_univ _)
          have hf : f (ringShiftW i m.1) = true := by simp [f, ringShiftW_ne_prev i m.2]
          exact hf ▸ hm
    simp_rw [fun ω ↦ if_congr (hiff ω) (rfl : (1 : ℝ) = 1) (rfl : (0 : ℝ) = 0)]
    rw [hcyl, ← Finset.mul_prod_erase Finset.univ (fun a ↦ if f a then p else 1 - p)
      (Finset.mem_univ (cyclicPrev i.pos i))]
    have hhead : (if f (cyclicPrev i.pos i) then p else 1 - p) = 1 - p := by simp [f]
    have hconst : ∀ a ∈ Finset.univ.erase (cyclicPrev i.pos i),
        (if f a then p else 1 - p) = p := fun a ha ↦ by simp [f, (Finset.mem_erase.mp ha).1]
    rw [hhead, Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      card_filter_univ_eq_count]
  have hshort : ∀ (i : Fin r) {k : ℕ} (hk : k ∈ Finset.Icc 1 (r - 1)),
      (∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
        rimW ω.1 * spW ω.2 *
        (if shortRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i k then (1 : ℝ) else 0)) =
      (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i.1 k) := by
    intro i k hk
    have hk' := Finset.mem_Icc.mp hk
    let S : Finset (Fin r) := (Finset.range (k - 1)).image (ringShiftW i)
    let A : Finset (Fin r) := insert (cyclicPrev i.pos i) (insert (ringShiftW i (k - 1)) S)
    let B : Finset (Fin r) := (Finset.range k).image (ringShiftW i)
    let f : Fin r → Bool := fun x ↦
      if x = cyclicPrev i.pos i ∨ x = ringShiftW i (k - 1) then false else true
    have hlast_not : ringShiftW i (k - 1) ∉ S := fun hm ↦ by
      obtain ⟨m, hm1, hm2⟩ := Finset.mem_image.mp hm
      have h1 := ringShiftW_inj i (by rw [Finset.mem_range] at hm1; omega) (by omega) hm2
      rw [Finset.mem_range] at hm1
      omega
    have hprev_not : cyclicPrev i.pos i ∉ insert (ringShiftW i (k - 1)) S := by
      rw [Finset.mem_insert]
      rintro (h | hm)
      · exact ringShiftW_ne_prev i (by omega : k - 1 < r - 1) h.symm
      · obtain ⟨m, hm1, hm2⟩ := Finset.mem_image.mp hm
        exact ringShiftW_ne_prev i (by rw [Finset.mem_range] at hm1; omega) hm2
    have hS_card : S.card = k - 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro m₁ hm₁ m₂ hm₂ h
      exact ringShiftW_inj i (by rw [Finset.coe_range, Set.mem_Iio] at hm₁; omega)
        (by rw [Finset.coe_range, Set.mem_Iio] at hm₂; omega) h
    have hB_card : B.card = k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro m₁ hm₁ m₂ hm₂ h
      exact ringShiftW_inj i (by rw [Finset.coe_range, Set.mem_Iio] at hm₁; omega)
        (by rw [Finset.coe_range, Set.mem_Iio] at hm₂; omega) h
    have hf_mid : ∀ m < k - 1, f (ringShiftW i m) = true := fun m hm ↦ by
      have h1 := ringShiftW_ne_prev i (by omega : m < r - 1)
      have h2 : ringShiftW i m ≠ ringShiftW i (k - 1) := fun h ↦ by
        have := ringShiftW_inj i (by omega) (by omega) h; omega
      simp [f, h1, h2]
    have hiff : ∀ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
        shortRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i k ↔
        (∀ a ∈ A, ω.1 a = f a) ∧ (∀ b ∈ B, twoTypeWheelSpokeAbsent vtype ω.2 b = true) := by
      intro ω
      rw [shortRun_iff]
      constructor
      · rintro ⟨hprev, hmid, hlast, hspoke⟩
        refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · simp only [A, Finset.mem_insert] at ha
          rcases ha with rfl | rfl | haS
          · simpa [f] using hprev
          · have hf : f (ringShiftW i (k - 1)) = false := by simp [f]
            exact hf ▸ hlast
          · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp haS
            rw [Finset.mem_range] at hm
            rw [hf_mid m hm]
            exact hmid m hm
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
          rw [Finset.mem_range] at hm
          exact hspoke m hm
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [f] using h1 (cyclicPrev i.pos i) (Finset.mem_insert_self _ _)
        · intro m hm
          have hm1 := h1 (ringShiftW i m) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)))
          exact (hf_mid m hm) ▸ hm1
        · have hl := h1 (ringShiftW i (k - 1))
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hf : f (ringShiftW i (k - 1)) = false := by simp [f]
          exact hf ▸ hl
        · intro m hm
          exact h2 (ringShiftW i m) (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
    simp_rw [fun ω ↦ if_congr (hiff ω) (rfl : (1 : ℝ) = 1) (rfl : (0 : ℝ) = 0)]
    rw [hcyl, show A = insert (cyclicPrev i.pos i) (insert (ringShiftW i (k - 1)) S) from rfl,
      Finset.prod_insert hprev_not, Finset.prod_insert hlast_not]
    have hhead1 : (if f (cyclicPrev i.pos i) then p else 1 - p) = 1 - p := by simp [f]
    have hhead2 : (if f (ringShiftW i (k - 1)) then p else 1 - p) = 1 - p := by simp [f]
    have hconst : ∀ a ∈ S, (if f a then p else 1 - p) = p := fun a ha ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_range] at hm
      simp [hf_mid m hm]
    rw [hhead1, hhead2, Finset.prod_congr rfl hconst, Finset.prod_const, hS_card, hB_card,
      card_filter_arc_eq_cycVCount w i (by omega)]
    ring
  have hexpand : ∀ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
      rimW ω.1 * spW ω.2 * (wheelNewComponentCount r ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) : ℝ) =
        (∑ i : Fin r, ∑ k ∈ Finset.Icc 1 (r - 1),
          rimW ω.1 * spW ω.2 *
            (if shortRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i k then (1 : ℝ) else 0)) +
        (∑ i : Fin r,
          rimW ω.1 * spW ω.2 *
            (if longRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i then (1 : ℝ) else 0)) +
        rimW ω.1 * spW ω.2 *
          (if fullCycle ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) then (1 : ℝ) else 0) := fun ω ↦ by
    rw [wheelNewComponentCount_eq_run_sum hw]
    push_cast
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun ω _ ↦ hexpand ω, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool),
      ∑ i : Fin r, ∑ k ∈ Finset.Icc 1 (r - 1),
        rimW ω.1 * spW ω.2 *
          (if shortRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i k then (1 : ℝ) else 0)) =
      ∑ i ∈ Finset.range r, ∑ k ∈ Finset.Icc 1 (r - 1),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k) := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin r,
        (∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool), ∑ k ∈ Finset.Icc 1 (r - 1),
          rimW ω.1 * spW ω.2 *
            (if shortRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i k then (1 : ℝ) else 0)) =
        ∑ k ∈ Finset.Icc 1 (r - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i.1 k) := fun i ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k hk ↦ hshort i hk
    simp_rw [hinner]
    exact Fin.sum_univ_eq_sum_range
      (fun i ↦ ∑ k ∈ Finset.Icc 1 (r - 1),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) r
  have hl1 : (∑ ω : (Fin r → Bool) × (Fin r → Bool × Bool), ∑ i : Fin r,
      rimW ω.1 * spW ω.2 *
        (if longRun ω.1 (twoTypeWheelSpokeAbsent vtype ω.2) i then (1 : ℝ) else 0)) =
      (r : ℝ) * (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) := by
    rw [Finset.sum_comm]
    simp_rw [hlong, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hs1, hl1, hfull, detWheelExpectedComponents_apply]

private lemma getD_append_left' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right' {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma getD_replicate_eq {α : Type*} (n : ℕ) (a d : α) (i : ℕ) :
    (List.replicate n a).getD i d = if i < n then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private lemma ringSubst_getD_succ_ne {q m : ℕ} (x : RingVertexType) :
    (ringSubst q x).getD (m + 1) .eType ≠ .vType := by
  cases x
  · rw [ringSubst_eType, List.getD_cons_succ, getD_replicate_eq]
    split_ifs <;> exact fun h ↦ RingVertexType.noConfusion h
  · rw [ringSubst_vType, List.getD_cons_succ, getD_replicate_eq]
    split_ifs <;> exact fun h ↦ RingVertexType.noConfusion h

private def vTypeGapOK (d : ℕ) (w : List RingVertexType) : Prop :=
  ∀ i j : ℕ, i < j → j < w.length → w.getD i .eType = .vType → w.getD j .eType = .vType →
    d ≤ j - i

private lemma vTypeGapOK_append {d : ℕ} {w₁ w₂ : List RingVertexType}
    (h1 : vTypeGapOK d w₁) (h2 : vTypeGapOK d w₂)
    (hcross : ∀ i j : ℕ, i < w₁.length → j < w₂.length →
      w₁.getD i .eType = .vType → w₂.getD j .eType = .vType → d ≤ w₁.length + j - i) :
    vTypeGapOK d (w₁ ++ w₂) := by
  intro i j hij hlen hi hj
  rw [List.length_append] at hlen
  by_cases hi1 : i < w₁.length
  · rw [getD_append_left' w₁ w₂ .eType hi1] at hi
    by_cases hj1 : j < w₁.length
    · rw [getD_append_left' w₁ w₂ .eType hj1] at hj
      exact h1 i j hij hj1 hi hj
    · rw [getD_append_right' w₁ w₂ .eType (by omega)] at hj
      have hj2 : j - w₁.length < w₂.length := by omega
      have hc := hcross i (j - w₁.length) hi1 hj2 hi hj
      omega
  · rw [getD_append_right' w₁ w₂ .eType (by omega)] at hi hj
    have := h2 (i - w₁.length) (j - w₁.length) (by omega) (by omega) hi hj
    omega

private lemma ringSubst_length_ge {q : ℕ} (hq : 7 ≤ q) (x : RingVertexType) :
    q - 5 ≤ (ringSubst q x).length := by
  cases x
  · rw [ringSubst_eType, List.length_cons, List.length_replicate]; omega
  · rw [ringSubst_vType, List.length_cons, List.length_replicate]; omega

private lemma vTypeGapOK_ringWordSubst {q : ℕ} (hq : 7 ≤ q) (w : List RingVertexType) :
    vTypeGapOK (q - 5) (ringWordSubst q w) := by
  induction w with
  | nil =>
    intro i j _ h
    rw [ringWordSubst_nil, List.length_nil] at h
    omega
  | cons x xs ih =>
    rw [ringWordSubst_cons]
    have hhead : vTypeGapOK (q - 5) (ringSubst q x) := fun i j hij _ _ hj ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact absurd hj (ringSubst_getD_succ_ne x)
    refine vTypeGapOK_append hhead ih (fun i j _ _ hvi _ ↦ ?_)
    have hi0 : i = 0 := by
      by_contra hne
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact absurd hvi (ringSubst_getD_succ_ne x)
    subst hi0
    have hlen := ringSubst_length_ge hq x
    omega

private lemma ringCount_ge_add_five {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    q - 4 ≤ ringCount q (n + 2) := by
  have h1 : ringCount q 2 ≤ ringCount q (n + 2) := by
    induction n with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (ringCount_monotone hq (k + 1))
  rw [ringCount_two] at h1
  have hqpos : 0 < q := by omega
  nlinarith

private lemma ringWord_length_ge_sub_five_mul {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (q - 5) * ringCount q (n + 1) ≤ ringCount q (n + 2) := by
  rw [← ringWord_length hq n, ← ringWord_length hq (n + 1), ringWord_succ_two q n]
  induction ringWord q (n + 1) with
  | nil => simp [ringWordSubst_nil]
  | cons x xs ih =>
    rw [ringWordSubst_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ringSubst_length_ge hq x) ih

private lemma ringCount_succ_two_ge_sq {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    (q - 5) ^ 2 ≤ ringCount q (n + 2) := by
  have h1 : (q - 5) * ringCount q (n + 1) ≤ ringCount q (n + 2) :=
    ringWord_length_ge_sub_five_mul hq n
  have h2 : q - 5 ≤ ringCount q (n + 1) := by
    clear h1
    induction n with
    | zero => rw [ringCount_one]; omega
    | succ k ih => exact ih.trans (ringCount_monotone hq k)
  exact (Nat.pow_two (q - 5) ▸ Nat.mul_le_mul_left (q - 5) h2).trans h1

private lemma vType_add_sub_five_le {q : ℕ} (hq : 7 ≤ q) (u : List RingVertexType) :
    ∀ a : ℕ, a < (ringWordSubst q u).length →
      (ringWordSubst q u).getD a .eType = .vType → a + (q - 5) ≤ (ringWordSubst q u).length := by
  induction u with
  | nil =>
    intro a ha
    rw [ringWordSubst_nil, List.length_nil] at ha
    omega
  | cons x xs ih =>
    intro a ha hva
    rw [ringWordSubst_cons, List.length_append] at ha ⊢
    rw [ringWordSubst_cons] at hva
    have hsub := ringSubst_length_ge hq x
    by_cases hlt : a < (ringSubst q x).length
    · rw [getD_append_left' (ringSubst q x) (ringWordSubst q xs) .eType hlt] at hva
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · omega
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        exact absurd hva (ringSubst_getD_succ_ne x)
    · rw [getD_append_right' (ringSubst q x) (ringWordSubst q xs) .eType (by omega)] at hva
      have ih' := ih (a - (ringSubst q x).length) (by omega) hva
      omega

/-- In `ringWord q (n + 2)` (`q ≥ 7`), consecutive `.vType` vertices are separated by at least
`q - 5` positions around the cycle (`\label{sec:bulk}`, line 179), so every cyclic subword of
length `k ≤ q - 5` contains at most one `.vType` vertex. -/
theorem cycVCount_ringWord_le_one {q : ℕ} (hq : 7 ≤ q) (n i k : ℕ) (hk : k ≤ q - 5) :
    cycVCount (ringWord q (n + 2)) i k ≤ 1 := by
  set w := ringWord q (n + 2)
  have hlen : w.length = ringCount q (n + 2) := ringWord_length hq (n + 1)
  have hpos : 0 < w.length := hlen ▸ ringCount_pos hq (n + 2)
  have hgap : vTypeGapOK (q - 5) w := by
    rw [show w = ringWordSubst q (ringWord q (n + 1)) from ringWord_succ_two q n]
    exact vTypeGapOK_ringWordSubst hq _
  have hend : ∀ a : ℕ, a < w.length → w.getD a .eType = .vType → a + (q - 5) ≤ w.length := by
    rw [show w = ringWordSubst q (ringWord q (n + 1)) from ringWord_succ_two q n]
    exact vType_add_sub_five_le hq _
  rw [cycVCount_def, Finset.card_le_one]
  intro m₁ hm₁ m₂ hm₂
  simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq] at hm₁ hm₂
  rcases hm₁ with ⟨hm₁, hv₁⟩
  rcases hm₂ with ⟨hm₂, hv₂⟩
  by_contra hne
  wlog hlt : m₁ < m₂
  · exact this hq n i k hk hlen hpos hgap hend m₂ m₁ hm₂ hv₂ hm₁ hv₁ (Ne.symm hne) (by omega)
  set a := (i + m₁) % w.length
  set b := (i + m₂) % w.length
  have ha : a < w.length := Nat.mod_lt _ hpos
  have ha_end : a + (q - 5) ≤ w.length := hend a ha hv₁
  have hlt_w : a + (m₂ - m₁) < w.length := by omega
  have hb_eq : a + (m₂ - m₁) = b := by
    dsimp only [a, b]
    rw [← Nat.mod_eq_of_lt hlt_w, Nat.mod_add_mod, show i + m₁ + (m₂ - m₁) = i + m₂ by omega]
  have hg := hgap a b (by omega) (by omega) hv₁ hv₂
  omega

private lemma sum_cycVCount_eq (w : List RingVertexType) (k : ℕ) (_hk : k ≤ w.length) :
    (∑ i ∈ Finset.range w.length, cycVCount w i k) = k * w.count .vType := by
  by_cases hw0 : w.length = 0
  · have hk0 : k = 0 := by omega
    simp [hw0, hk0]
  · simp_rw [cycVCount_def, Finset.card_filter]
    rw [Finset.sum_comm]
    have hpos : 0 < w.length := Nat.pos_of_ne_zero hw0
    have hinner : ∀ m ∈ Finset.range k,
        (∑ i ∈ Finset.range w.length, if (w.getD ((i + m) % w.length) .eType == .vType) = true
          then 1 else 0) = w.count .vType := fun m _ ↦ by
      have hbij : ∑ i ∈ Finset.range w.length,
          (if (w.getD ((i + m) % w.length) .eType == .vType) = true then 1 else 0) =
          ∑ j ∈ Finset.range w.length,
          (if (w.getD j .eType == .vType) = true then 1 else 0) := by
        refine Finset.sum_bij (fun i _ ↦ (i + m) % w.length)
          (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hpos))
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            rw [Finset.mem_range] at hi₁ hi₂
            have h2 := congrArg (fun x ↦ (x + (w.length - m % w.length)) % w.length) h
            have hadd : ∀ i < w.length,
                ((i + m) % w.length + (w.length - m % w.length)) % w.length = i := fun i hi ↦ by
              have hm_lt : m % w.length < w.length := Nat.mod_lt _ hpos
              have hdiv : m = w.length * (m / w.length) + m % w.length :=
                (Nat.div_add_mod m w.length).symm
              have hsum : i + m + (w.length - m % w.length) =
                  i + (m / w.length + 1) * w.length := by
                zify [hm_lt.le]
                have hdivz : (m : ℤ) =
                  (w.length : ℤ) * (m / w.length : ℕ) + (m % w.length : ℕ) := by
                  exact_mod_cast hdiv
                linarith
              rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
            rwa [hadd i₁ hi₁, hadd i₂ hi₂] at h2)
          (fun j hj ↦ by
            rw [Finset.mem_range] at hj
            refine ⟨(j + (w.length - m % w.length)) % w.length,
              Finset.mem_range.mpr (Nat.mod_lt _ hpos), ?_⟩
            have hm_lt : m % w.length < w.length := Nat.mod_lt _ hpos
            have hdiv : m = w.length * (m / w.length) + m % w.length :=
              (Nat.div_add_mod m w.length).symm
            have hsum : j + (w.length - m % w.length) + m =
                j + (m / w.length + 1) * w.length := by
              zify [hm_lt.le]
              have hdivz : (m : ℤ) = (w.length : ℤ) * (m / w.length : ℕ) + (m % w.length : ℕ) := by
                exact_mod_cast hdiv
              linarith
            rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj])
          (fun _ _ ↦ rfl)
      rw [hbij, ← Fin.sum_univ_eq_sum_range, ← Finset.card_filter, card_filter_univ_eq_count]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exact run-length spoke-absence sum for `ringWord q (n + 2)` when `1 ≤ k ≤ q - 5`
(`\label{sec:bulk}`, lines 178–186): since every cyclic length-`k` subword has at most one `.vType`
vertex, the sum over all `r_n` starting positions equals
`r_n * (1 - p) ^ k * (1 - k * (v_n / r_n) * p)`. -/
theorem sum_detWheel_spokeAbsent_eq {q : ℕ} (hq : 7 ≤ q) (n k : ℕ) (hk : k ≤ q - 5) (p : ℝ) :
    (∑ i ∈ Finset.range (ringWord q (n + 2)).length, (1 - p) ^ (k + cycVCount (ringWord q (n +
      2)) i k)) =
      (ringCount q (n + 2) : ℝ) * (1 - p) ^ k *
        (1 - (k : ℝ) * ((ringCount q (n + 1) : ℝ) / (ringCount q (n + 2) : ℝ)) * p) := by
  set w := ringWord q (n + 2)
  have hlen : w.length = ringCount q (n + 2) := ringWord_length hq (n + 1)
  have hv : w.count .vType = ringCount q (n + 1) := ringWord_count_vType hq n
  have hrpos : (ringCount q (n + 2) : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast ringCount_pos hq (n + 2))
  have hklen : k ≤ w.length := (hk.trans (by omega : q - 5 ≤ q - 4)).trans
    (hlen ▸ ringCount_ge_add_five hq n)
  have hterm : ∀ i ∈ Finset.range w.length,
      (1 - p) ^ (k + cycVCount w i k) =
      (1 - p) ^ k - (cycVCount w i k : ℝ) * ((1 - p) ^ k * p) := fun i _ ↦ by
    have hle := cycVCount_ringWord_le_one hq n i k hk
    interval_cases h : cycVCount w i k
    · simp
    · simp [pow_succ]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul]
  have hsum_cast : (∑ i ∈ Finset.range w.length, (cycVCount w i k : ℝ)) =
      (k : ℝ) * (ringCount q (n + 1) : ℝ) := by
    have hs := sum_cycVCount_eq w k hklen
    rw [hv] at hs
    exact_mod_cast hs
  rw [hsum_cast, hlen]
  field_simp [hrpos]

private lemma integral_one_sub_sq_mul_pow (m : ℕ) :
    ∫ p in (0 : ℝ)..1, (1 - p) ^ 2 * p ^ m =
      2 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
  have hfun : (fun p : ℝ ↦ (1 - p) ^ 2 * p ^ m) =
      fun p : ℝ ↦ p ^ m - 2 * p ^ (m + 1) + p ^ (m + 2) := funext fun _ ↦ by ring
  have hi0 : IntervalIntegrable (fun p : ℝ ↦ p ^ m) MeasureTheory.volume 0 1 :=
    (continuous_pow m).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun p : ℝ ↦ 2 * p ^ (m + 1)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_pow (m + 1))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun p : ℝ ↦ p ^ (m + 2)) MeasureTheory.volume 0 1 :=
    (continuous_pow (m + 2)).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_add (hi0.sub hi1) hi2,
    intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow]
  have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2, h3]
  ring

private lemma one_sub_pow_sub_linear_bounds {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (k : ℕ) :
    0 ≤ (1 - x) ^ k - (1 - (k : ℝ) * x) ∧
      (1 - x) ^ k - (1 - (k : ℝ) * x) ≤ ((k * (k - 1) : ℕ) : ℝ) / 2 * x ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hid : (1 - x) ^ (m + 1) - (1 - ((m + 1 : ℕ) : ℝ) * x) =
        (1 - x) * ((1 - x) ^ m - (1 - (m : ℝ) * x)) + (m : ℝ) * x ^ 2 := by
      push_cast; rw [pow_succ]; ring
    rw [hid]
    have h1x₀ : 0 ≤ 1 - x := sub_nonneg.mpr hx₁
    have h1x₁ : 1 - x ≤ 1 := by linarith
    constructor
    · exact add_nonneg (mul_nonneg h1x₀ ih.1) (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x))
    · have hm_eq : (((m + 1) * ((m + 1) - 1) : ℕ) : ℝ) = (m * (m - 1) : ℕ) + 2 * (m : ℝ) := by
        rcases m with _ | j
        · simp
        · simp only [Nat.add_sub_cancel]; push_cast; ring
      have hterm1 : (1 - x) * ((1 - x) ^ m - (1 - (m : ℝ) * x)) ≤
          1 * (((m * (m - 1) : ℕ) : ℝ) / 2 * x ^ 2) :=
        mul_le_mul h1x₁ ih.2 ih.1 zero_le_one
      rw [hm_eq]
      linarith

private lemma wheel_den_ne_zero {α : ℝ} (hα₀ : 0 ≤ α) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    1 - p * (1 - p) * (1 - α * p) ≠ 0 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hprod : p * (1 - p) * (1 - α * p) ≤ 1 / 4 := by
    have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    calc p * (1 - p) * (1 - α * p) ≤ p * (1 - p) * 1 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hp₀ h1p)
      _ = p * (1 - p) := mul_one _
      _ ≤ 1 / 4 := hp1p
  linarith

private lemma sum_Icc_one_sub_sq_mul_pow_int_le {q r : ℕ} (hq : 7 ≤ q) :
    (∑ k ∈ Finset.Icc (q - 4) (r - 1), ∫ p in (0 : ℝ)..1, (1 - p) ^ 2 * p ^ (k - 1)) ≤
      1 / ((q : ℝ) - 5) ^ 2 := by
  have hq5_pos : (0 : ℝ) < (q : ℝ) - 5 := by
    have : (7 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hterm_int : ∀ k ∈ Finset.Icc (q - 4) (r - 1),
      ∫ p in (0 : ℝ)..1, (1 - p) ^ 2 * p ^ (k - 1) =
        1 / ((k : ℝ) * ((k : ℝ) + 1)) - 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [integral_one_sub_sq_mul_pow (k - 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hden_eq : (((k - 1 + 1 : ℕ) : ℝ) * ((k - 1 + 2 : ℕ) : ℝ) * ((k - 1 + 3 : ℕ) : ℝ)) =
        (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega,
        show k - 1 + 3 = k + 2 by omega]
      push_cast; ring
    rw [hden_eq]
    field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]
    ring
  rw [Finset.sum_congr rfl hterm_int]
  by_cases hle : q - 4 ≤ r - 1
  · have htel : ∀ d : ℕ,
        (∑ k ∈ Finset.Icc (q - 4) (q - 4 + d),
          (1 / ((k : ℝ) * ((k : ℝ) + 1)) - 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) =
        1 / (((q - 4 : ℕ) : ℝ) * (((q - 4 : ℕ) : ℝ) + 1)) -
          1 / ((((q - 4 + d : ℕ) : ℝ) + 1) * (((q - 4 + d : ℕ) : ℝ) + 2)) := by
      intro d
      induction d with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      | succ m ih =>
        have hIcc : Finset.Icc (q - 4) (q - 4 + (m + 1)) =
            insert (q - 4 + (m + 1)) (Finset.Icc (q - 4) (q - 4 + m)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : q - 4 + (m + 1) ∉ Finset.Icc (q - 4) (q - 4 + m) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot, ih]
        push_cast
        ring
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, htel d]
    have hq4_eq : ((q - 4 : ℕ) : ℝ) = (q : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ q)]; norm_num
    rw [hq4_eq]
    have hr_nonneg : (0 : ℝ) ≤
        1 / ((((q - 4 + d : ℕ) : ℝ) + 1) * (((q - 4 + d : ℕ) : ℝ) + 2)) := by
      positivity
    have hden_le : ((q : ℝ) - 5) ^ 2 ≤ ((q : ℝ) - 4) * ((q : ℝ) - 4 + 1) := by nlinarith
    have hinv_le : 1 / (((q : ℝ) - 4) * ((q : ℝ) - 4 + 1)) ≤ 1 / ((q : ℝ) - 5) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hq5_pos) hden_le
    linarith
  · have hempty : Finset.Icc (q - 4) (r - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity

private lemma wheelIntegrand_series_split {q : ℕ} (hq : 7 ≤ q) {α p : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    wheelIntegrand α p =
      (∑ k ∈ Finset.Icc 1 (q - 5), (1 - p) ^ 2 * p ^ (k - 1) * ((1 - p) * (1 - α * p)) ^ k) +
      (∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + (q - 5)) * ((1 - p) * (1 - α * p)) ^ (m + (q - 4))) := by
  set s : ℝ := (1 - p) * (1 - α * p)
  have h1p₀ : 0 ≤ 1 - p := by linarith
  have hs₀ : 0 ≤ s := mul_nonneg h1p₀ (by nlinarith)
  have hs₁ : s ≤ 1 := by
    have h1 : 1 - p ≤ 1 := by linarith
    have h2 : 1 - α * p ≤ 1 := by nlinarith
    have h0 : 0 ≤ 1 - α * p := by nlinarith
    exact (mul_le_mul h1 h2 h0 zero_le_one).trans (by norm_num)
  have hps₀ : 0 ≤ p * s := mul_nonneg hp₀ hs₀
  have hps_lt : p * s < 1 := by
    by_cases hp1' : p = 1
    · subst hp1'; simp [s]
    · calc p * s ≤ p * 1 := mul_le_mul_of_nonneg_left hs₁ hp₀
        _ = p := mul_one p
        _ < 1 := lt_of_le_of_ne hp₁ hp1'
  have hne1 : 1 - p * s ≠ 0 := by linarith
  have hgeom : (∑' j : ℕ, (1 - p) ^ 2 * s * (p * s) ^ j) = wheelIntegrand α p := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hps₀ hps_lt, wheelIntegrand_apply]
    dsimp only [s]
    field_simp [hne1]
  have hsum : Summable (fun j : ℕ ↦ (1 - p) ^ 2 * s * (p * s) ^ j) :=
    (hasSum_geometric_of_lt_one hps₀ hps_lt).summable.mul_left ((1 - p) ^ 2 * s)
  rw [← hgeom, ← hsum.sum_add_tsum_nat_add (q - 5)]
  congr 1
  · refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
        rw [Finset.mem_Icc] at hk; omega⟩)
      (fun j _ ↦ by rw [Nat.add_sub_cancel, mul_pow, pow_succ]; ring)
  · refine tsum_congr fun m ↦ ?_
    have hexp : m + (q - 5) + 1 = m + (q - 4) := by omega
    rw [mul_pow, ← mul_assoc, mul_assoc ((1 - p) ^ 2) s, mul_comm s (p ^ (m + (q - 5))),
      ← mul_assoc, mul_assoc ((1 - p) ^ 2 * p ^ (m + (q - 5))) s, ← pow_succ', hexp]

private lemma wheelIntegrand_tail_le {q : ℕ} (hq : 7 ≤ q) {α p : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + (q - 5)) * ((1 - p) * (1 - α * p)) ^ (m + (q - 4))) ≤
      (4 / 3 : ℝ) * ((1 - p) ^ 2 * p ^ (q - 5)) := by
  set s : ℝ := (1 - p) * (1 - α * p)
  have h1p₀ : 0 ≤ 1 - p := by linarith
  have hs₀ : 0 ≤ s := mul_nonneg h1p₀ (by nlinarith)
  have hs₁ : s ≤ 1 := by
    have h1 : 1 - p ≤ 1 := by linarith
    have h2 : 1 - α * p ≤ 1 := by nlinarith
    have h0 : 0 ≤ 1 - α * p := by nlinarith
    exact (mul_le_mul h1 h2 h0 zero_le_one).trans (by norm_num)
  have hs_le_1p : s ≤ 1 - p := by
    calc s = (1 - p) * (1 - α * p) := rfl
      _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left (by nlinarith) h1p₀
      _ = 1 - p := mul_one _
  have hq4 : 1 ≤ q - 4 := by omega
  have hterm_le : ∀ m : ℕ,
      (1 - p) ^ 2 * p ^ (m + (q - 5)) * s ^ (m + (q - 4)) ≤
      ((1 - p) ^ 2 * p ^ (q - 5)) * (p * (1 - p)) ^ m := fun m ↦ by
    have hsm : s ^ (m + (q - 4)) ≤ (1 - p) ^ m := by
      calc s ^ (m + (q - 4)) ≤ s ^ m := pow_le_pow_of_le_one hs₀ hs₁ (by omega)
        _ ≤ (1 - p) ^ m := pow_le_pow_left₀ hs₀ hs_le_1p m
    rw [pow_add p m (q - 5), mul_pow p (1 - p) m]
    calc (1 - p) ^ 2 * (p ^ m * p ^ (q - 5)) * s ^ (m + (q - 4))
        ≤ (1 - p) ^ 2 * (p ^ m * p ^ (q - 5)) * (1 - p) ^ m :=
          mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ((1 - p) ^ 2 * p ^ (q - 5)) * (p ^ m * (1 - p) ^ m) := by ring
  have hqp_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp₀ h1p₀
  have hqp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hsum_dom : Summable (fun m : ℕ ↦ ((1 - p) ^ 2 * p ^ (q - 5)) * (p * (1 - p)) ^ m) :=
    (hasSum_geometric_of_lt_one hqp_nonneg (by linarith)).summable.mul_left _
  have hsum_lhs : Summable (fun m : ℕ ↦ (1 - p) ^ 2 * p ^ (m + (q - 5)) * s ^ (m + (q - 4))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsum_dom
  have hinv_le : (1 - p * (1 - p))⁻¹ ≤ 4 / 3 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 4) (by linarith : 3 / 4 ≤
      1 - p * (1 - p))
    simpa [one_div] using h1
  calc (∑' m : ℕ, (1 - p) ^ 2 * p ^ (m + (q - 5)) * s ^ (m + (q - 4)))
      ≤ ∑' m : ℕ, ((1 - p) ^ 2 * p ^ (q - 5)) * (p * (1 - p)) ^ m :=
        hsum_lhs.tsum_le_tsum hterm_le hsum_dom
    _ = ((1 - p) ^ 2 * p ^ (q - 5)) * (1 - p * (1 - p))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hqp_nonneg (by linarith)]
    _ ≤ ((1 - p) ^ 2 * p ^ (q - 5)) * (4 / 3) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (4 / 3 : ℝ) * ((1 - p) ^ 2 * p ^ (q - 5)) := by ring

private lemma detWheel_sub_wheelIntegrand_pt_le {q : ℕ} (hq : 7 ≤ q) (n : ℕ)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    |detWheelExpectedComponents p (ringWord q (n + 2)) / (ringCount q (n + 2) : ℝ) -
      wheelIntegrand ((ringCount q (n + 1) : ℝ) / (ringCount q (n + 2) : ℝ)) p| ≤
      ((ringCount q (n + 1) : ℝ) / (ringCount q (n + 2) : ℝ)) ^ 2 *
        (∑ k ∈ Finset.Icc 1 (q - 5),
          (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) +
      (∑ k ∈ Finset.Icc (q - 4) (ringCount q (n + 2) - 1), (1 - p) ^ 2 * p ^ (k - 1)) +
      (4 / 3 : ℝ) * ((1 - p) ^ 2 * p ^ (q - 5)) +
      (1 - p) * p ^ (ringCount q (n + 2) - 1) +
      p ^ ringCount q (n + 2) := by
  set w := ringWord q (n + 2)
  set r := ringCount q (n + 2)
  set v := ringCount q (n + 1)
  have hlen : w.length = r := ringWord_length hq (n + 1)
  have hrpos : 0 < r := ringCount_pos hq (n + 2)
  have hr_ge : q - 4 ≤ r := ringCount_ge_add_five hq n
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  set α : ℝ := (v : ℝ) / (r : ℝ)
  have hα₀ : 0 ≤ α := by positivity
  have hα₁ : α ≤ 1 := by
    rw [div_le_one hr_pos_r]
    exact_mod_cast ringCount_monotone hq n
  have h1p₀ : 0 ≤ 1 - p := by linarith
  have h1p₁ : 1 - p ≤ 1 := by linarith
  have hαp₀ : 0 ≤ α * p := mul_nonneg hα₀ hp₀
  have hαp₁ : α * p ≤ 1 := by nlinarith
  have hIcc_split : ∀ f : ℕ → ℝ,
      (∑ k ∈ Finset.Icc 1 (r - 1), f k) =
      (∑ k ∈ Finset.Icc 1 (q - 5), f k) + (∑ k ∈ Finset.Icc (q - 4) (r - 1), f k) := fun f ↦ by
    have hdisj : Disjoint (Finset.Icc 1 (q - 5)) (Finset.Icc (q - 4) (r - 1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 (q - 5) ∪ Finset.Icc (q - 4) (r - 1) = Finset.Icc 1 (r - 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
  let S₁ : ℝ := ∑ k ∈ Finset.Icc 1 (q - 5), (1 - p) ^ 2 * p ^ (k - 1) *
    (1 - p) ^ k * ((1 - (k : ℝ) * (α * p)) - (1 - α * p) ^ k)
  let S₂ : ℝ := (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc (q - 4) (r - 1),
    (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ)
  let S₃ : ℝ := (r : ℝ) * (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) / (r : ℝ) +
    p ^ r * (1 - p) ^ (r + w.count .vType) / (r : ℝ)
  let T : ℝ := ∑' m : ℕ,
    (1 - p) ^ 2 * p ^ (m + (q - 5)) * ((1 - p) * (1 - α * p)) ^ (m + (q - 4))
  have hhead_eq :
      (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 1 (q - 5),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ) -
      (∑ k ∈ Finset.Icc 1 (q - 5),
        (1 - p) ^ 2 * p ^ (k - 1) * ((1 - p) * (1 - α * p)) ^ k) = S₁ := by
    rw [Finset.sum_comm]
    have hsum_k : (∑ k ∈ Finset.Icc 1 (q - 5), ∑ i ∈ Finset.range w.length,
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) =
        (r : ℝ) * ∑ k ∈ Finset.Icc 1 (q - 5),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * (1 - (k : ℝ) * (α * p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [← Finset.mul_sum, sum_detWheel_spokeAbsent_eq hq n k hk.2 p]
      dsimp only [α, v, r]
      ring
    rw [hsum_k, mul_div_cancel_left₀ _ hr_pos_r.ne', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  have hsplit_det : detWheelExpectedComponents p w / (r : ℝ) =
      (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 1 (q - 5),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) / (r : ℝ) + S₂ + S₃ := by
    rw [detWheelExpectedComponents_apply, hlen]
    have hswap : (∑ i ∈ Finset.range r, ∑ k ∈ Finset.Icc 1 (r - 1),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) =
        (∑ i ∈ Finset.range r, ∑ k ∈ Finset.Icc 1 (q - 5),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) +
        (∑ i ∈ Finset.range r, ∑ k ∈ Finset.Icc (q - 4) (r - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) := by
      simp_rw [hIcc_split, Finset.sum_add_distrib]
    rw [hswap]
    dsimp only [S₂, S₃]
    rw [hlen]
    ring
  have hdiff_eq : detWheelExpectedComponents p w / (r : ℝ) - wheelIntegrand α p =
      S₁ + S₂ + S₃ - T := by
    rw [hsplit_det, wheelIntegrand_series_split hq hα₀ hα₁ hp₀ hp₁]
    dsimp only [T]
    linear_combination hhead_eq
  have hS₁_abs : |S₁| ≤ α ^ 2 * ∑ k ∈ Finset.Icc 1 (q - 5),
      (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1) := by
    have hpt : ∀ k ∈ Finset.Icc 1 (q - 5),
        |(1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * ((1 - (k : ℝ) * (α * p)) - (1 - α * p) ^ k)| ≤
          α ^ 2 * ((((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hbd := one_sub_pow_sub_linear_bounds hαp₀ hαp₁ k
      have habs_sub : |(1 - (k : ℝ) * (α * p)) - (1 - α * p) ^ k| =
          (1 - α * p) ^ k - (1 - (k : ℝ) * (α * p)) := by
        rw [abs_sub_comm, abs_of_nonneg hbd.1]
      rw [abs_mul, abs_of_nonneg (by positivity), habs_sub]
      calc (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k * ((1 - α * p) ^ k - (1 - (k : ℝ) * (α * p)))
          ≤ (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k *
              ((((k * (k - 1) : ℕ) : ℝ) / 2) * (α * p) ^ 2) :=
            mul_le_mul_of_nonneg_left hbd.2 (by positivity)
        _ = α ^ 2 * ((((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) *
              (p ^ (k - 1) * p ^ 2)) := by ring
        _ = α ^ 2 * ((((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) := by
            rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
    calc |S₁| ≤ ∑ k ∈ Finset.Icc 1 (q - 5),
          |(1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ k *
            ((1 - (k : ℝ) * (α * p)) - (1 - α * p) ^ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (q - 5),
          α ^ 2 * ((((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) :=
          Finset.sum_le_sum hpt
      _ = α ^ 2 * ∑ k ∈ Finset.Icc 1 (q - 5),
          (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1) :=
          (Finset.mul_sum _ _ _).symm
  have hS₂_abs : |S₂| ≤ ∑ k ∈ Finset.Icc (q - 4) (r - 1), (1 - p) ^ 2 * p ^ (k - 1) := by
    have hS₂_nonneg : 0 ≤ S₂ := by
      dsimp only [S₂]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        hr_pos_r.le
    rw [abs_of_nonneg hS₂_nonneg]
    have hinner : ∀ i ∈ Finset.range w.length,
        (∑ k ∈ Finset.Icc (q - 4) (r - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) ≤
        ∑ k ∈ Finset.Icc (q - 4) (r - 1), (1 - p) ^ 2 * p ^ (k - 1) := fun i _ ↦
      Finset.sum_le_sum fun k _ ↦ by
        calc (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)
            ≤ (1 - p) ^ 2 * p ^ (k - 1) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ h1p₀ h1p₁) (by positivity)
          _ = (1 - p) ^ 2 * p ^ (k - 1) := mul_one _
    have hnum : (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc (q - 4) (r - 1),
        (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) ≤
        (r : ℝ) * ∑ k ∈ Finset.Icc (q - 4) (r - 1), (1 - p) ^ 2 * p ^ (k - 1) := by
      calc (∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc (q - 4) (r - 1),
            (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k))
          ≤ ∑ _i ∈ Finset.range w.length,
              ∑ k ∈ Finset.Icc (q - 4) (r - 1), (1 - p) ^ 2 * p ^ (k - 1) :=
            Finset.sum_le_sum hinner
        _ = (r : ℝ) * ∑ k ∈ Finset.Icc (q - 4) (r - 1), (1 - p) ^ 2 * p ^ (k - 1) := by
            rw [Finset.sum_const, Finset.card_range, hlen, nsmul_eq_mul]
    rw [div_le_iff₀ hr_pos_r]
    linarith
  have hS₃_abs : |S₃| ≤ (1 - p) * p ^ (r - 1) + p ^ r := by
    have hS₃_nonneg : 0 ≤ S₃ := by dsimp only [S₃]; positivity
    rw [abs_of_nonneg hS₃_nonneg]
    dsimp only [S₃]
    have ht1 : (r : ℝ) * (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) / (r : ℝ) =
        ((1 - p) * p ^ (r - 1)) * (1 - p) ^ (r + w.count .vType) := by
      field_simp [hr_pos_r.ne']
    have ht1_le : (r : ℝ) * (1 - p) * p ^ (r - 1) * (1 - p) ^ (r + w.count .vType) / (r : ℝ) ≤
        (1 - p) * p ^ (r - 1) := by
      rw [ht1]
      calc ((1 - p) * p ^ (r - 1)) * (1 - p) ^ (r + w.count .vType)
          ≤ ((1 - p) * p ^ (r - 1)) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ h1p₀ h1p₁) (by positivity)
        _ = (1 - p) * p ^ (r - 1) := mul_one _
    have ht2_le : p ^ r * (1 - p) ^ (r + w.count .vType) / (r : ℝ) ≤ p ^ r := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrpos
      calc p ^ r * (1 - p) ^ (r + w.count .vType) / (r : ℝ)
          ≤ p ^ r * 1 / (r : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_one₀ h1p₀ h1p₁) (by positivity)) hr_pos_r.le
        _ = p ^ r / (r : ℝ) := by rw [mul_one]
        _ ≤ p ^ r / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hr1
        _ = p ^ r := div_one _
    linarith
  have hT_abs : |T| ≤ (4 / 3 : ℝ) * ((1 - p) ^ 2 * p ^ (q - 5)) := by
    have hT_nonneg : 0 ≤ T := by
      dsimp only [T]
      exact tsum_nonneg fun m ↦ by positivity
    rw [abs_of_nonneg hT_nonneg]
    exact wheelIntegrand_tail_le hq hα₀ hα₁ hp₀ hp₁
  calc |detWheelExpectedComponents p w / (r : ℝ) - wheelIntegrand α p|
      = |S₁ + S₂ + S₃ - T| := by rw [hdiff_eq]
    _ ≤ |S₁| + |S₂| + |S₃| + |T| := by
        have h1 : |S₁ + S₂ + S₃ - T| ≤ |S₁ + S₂ + S₃| + |T| := abs_sub _ _
        have h2 : |S₁ + S₂ + S₃| ≤ |S₁ + S₂| + |S₃| := abs_add_le _ _
        have h3 : |S₁ + S₂| ≤ |S₁| + |S₂| := abs_add_le _ _
        linarith
    _ ≤ α ^ 2 * (∑ k ∈ Finset.Icc 1 (q - 5),
          (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) +
        (∑ k ∈ Finset.Icc (q - 4) (r - 1), (1 - p) ^ 2 * p ^ (k - 1)) +
        (4 / 3 : ℝ) * ((1 - p) ^ 2 * p ^ (q - 5)) +
        (1 - p) * p ^ (r - 1) +
        p ^ r := by linarith

private lemma sum_second_order_int_le (q : ℕ) :
    (∑ k ∈ Finset.Icc 1 (q - 5), ∫ p in (0 : ℝ)..1,
      (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) ≤ 1 / 15 := by
  have hterm : ∀ k ∈ Finset.Icc 1 (q - 5),
      ∫ p in (0 : ℝ)..1, (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1) ≤
        ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1) * (1 / 30) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hcont : Continuous (fun p : ℝ ↦
        (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) := by fun_prop
    have hi1 : IntervalIntegrable (fun p : ℝ ↦
        (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun p : ℝ ↦
        (((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1)) * ((1 - p) ^ 2 * p ^ 2)) volume 0 1 :=
      (by fun_prop : Continuous fun p : ℝ ↦
        (((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1)) *
          ((1 - p) ^ 2 * p ^ 2)).intervalIntegrable 0 1
    have hmono : (∫ p in (0 : ℝ)..1,
        (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) ≤
        ∫ p in (0 : ℝ)..1,
          (((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1)) * ((1 - p) ^ 2 * p ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hi1 hi2 fun p hp ↦ ?_
      rcases hp with ⟨hp₀, hp₁⟩
      have h1p₀ : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
      have hqp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have hpow_le : (p * (1 - p)) ^ (k - 1) ≤ (1 / 4) ^ (k - 1) :=
        pow_le_pow_left₀ (mul_nonneg hp₀ h1p₀) hqp (k - 1)
      have hpoly : (1 - p) ^ (k + 2) * p ^ (k + 1) ≤
          (p * (1 - p)) ^ (k - 1) * ((1 - p) ^ 2 * p ^ 2) := by
        rw [show k + 2 = (k - 1) + 3 by omega, show k + 1 = (k - 1) + 2 by omega,
          pow_add (1 - p), pow_add p, mul_pow p (1 - p)]
        have h1p_le : (1 - p) ^ 3 ≤ (1 - p) ^ 2 :=
          pow_le_pow_of_le_one h1p₀ (by linarith) (by omega)
        calc (1 - p) ^ (k - 1) * (1 - p) ^ 3 * (p ^ (k - 1) * p ^ 2)
            = (p ^ (k - 1) * (1 - p) ^ (k - 1)) * ((1 - p) ^ 3 * p ^ 2) := by ring
          _ ≤ (p ^ (k - 1) * (1 - p) ^ (k - 1)) * ((1 - p) ^ 2 * p ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1p_le (sq_nonneg p))
                (by positivity)
      calc (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)
          = (((k * (k - 1) : ℕ) : ℝ) / 2) * ((1 - p) ^ (k + 2) * p ^ (k + 1)) := by ring
        _ ≤ (((k * (k - 1) : ℕ) : ℝ) / 2) *
              ((p * (1 - p)) ^ (k - 1) * ((1 - p) ^ 2 * p ^ 2)) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ ≤ (((k * (k - 1) : ℕ) : ℝ) / 2) * ((1 / 4) ^ (k - 1) * ((1 - p) ^ 2 * p ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity))
              (by positivity)
        _ = (((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1)) * ((1 - p) ^ 2 * p ^ 2) := by ring
    have hint30 : ∫ p in (0 : ℝ)..1, (1 - p) ^ 2 * p ^ 2 = 1 / 30 := by
      rw [integral_one_sub_sq_mul_pow 2]
      norm_num
    rw [intervalIntegral.integral_const_mul, hint30] at hmono
    exact hmono
  have hgeom_sum : ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 1 m, ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1)) ≤ 2 := by
    intro m
    have hterm_le : ∀ k : ℕ,
        ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1) ≤
          2 * (1 / 2) ^ (k - 1) - 2 * (1 / 2) ^ k := by
      intro k
      rcases k with _ | _ | j
      · simp
      · simp
      · have hj_nat : (j + 2) * (j + 1) ≤ 2 * 2 ^ (j + 1) := by
          clear hterm m
          rcases j with _ | s
          · norm_num
          · induction s with
            | zero => norm_num
            | succ i ih =>
              calc (i + 1 + 1 + 2) * (i + 1 + 1 + 1)
                  = (i + 4) * (i + 3) := by ring
                _ ≤ (2 * (i + 2)) * (i + 3) := Nat.mul_le_mul_right (i + 3) (by omega)
                _ = 2 * ((i + 3) * (i + 2)) := by ring
                _ ≤ 2 * (2 * 2 ^ (i + 1 + 1)) := Nat.mul_le_mul_left 2 ih
                _ = 2 * 2 ^ (i + 1 + 1 + 1) := by rw [Nat.pow_succ]; ring
        have hj_le : (((j + 2) * (j + 1) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast hj_nat
        have hpow : (1 / 4 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) := by
          rw [← mul_pow]; norm_num
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
        simp only [Nat.add_sub_cancel]
        rw [hpow, pow_succ (1 / 2 : ℝ) (j + 1)]
        have hmul := mul_le_mul_of_nonneg_right hj_le (mul_nonneg hpos.le hpos.le)
        have hcancel : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (((j + 2) * (j + 1) : ℕ) : ℝ) / 2 * ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1))
            = ((((j + 2) * (j + 1) : ℕ) : ℝ) *
                ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1))) / 2 := by ring
          _ ≤ (2 * (2 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1))) / 2 :=
              by linarith
          _ = ((2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1)) * (1 / 2 : ℝ) ^ (j + 1) := by ring
          _ = 1 * (1 / 2 : ℝ) ^ (j + 1) := by rw [hcancel]
          _ = 2 * (1 / 2 : ℝ) ^ (j + 1) - 2 * ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ)) := by ring
    rcases m with _ | d
    · simp
    · have htel : ∀ d : ℕ, (∑ k ∈ Finset.Icc 1 (d + 1),
          (2 * (1 / 2 : ℝ) ^ (k - 1) - 2 * (1 / 2 : ℝ) ^ k)) =
          2 - 2 * (1 / 2 : ℝ) ^ (d + 1) := by
        intro d
        induction d with
        | zero => norm_num
        | succ i ih =>
          have hIcc : Finset.Icc 1 (i + 1 + 1) =
              insert (i + 1 + 1) (Finset.Icc 1 (i + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : i + 1 + 1 ∉ Finset.Icc 1 (i + 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot, ih]
          simp only [Nat.add_sub_cancel]
          ring
      calc (∑ k ∈ Finset.Icc 1 (d + 1), ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1))
          ≤ ∑ k ∈ Finset.Icc 1 (d + 1), (2 * (1 / 2 : ℝ) ^ (k - 1) - 2 * (1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = 2 - 2 * (1 / 2 : ℝ) ^ (d + 1) := htel d
        _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (d + 1)]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (q - 5),
      ∫ p in (0 : ℝ)..1, (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)) ≤
      (∑ k ∈ Finset.Icc 1 (q - 5), ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / 4) ^ (k - 1)) * (1 / 30) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  linarith [hgeom_sum (q - 5)]

/-- Integrated deterministic vs. renewal wheel comparison (`\label{sec:bulk}`, lines 178–186):
for every $q \ge 7$ and $n \ge 0$, the $L^1([0,1])$ difference between the per-vertex expected
component density of `ringWord q (n + 2)` and the independent-type wheel integrand at
$\alpha_n = r_{n+1} / r_{n+2}$ is $O(1 / q^2)$, specifically bounded by $5 / (q - 5)^2$. -/
theorem ringWord_wheel_diff_le {q : ℕ} (hq : 7 ≤ q) (n : ℕ) :
    ∫ p in (0 : ℝ)..1,
      |detWheelExpectedComponents p (ringWord q (n + 2)) / (ringCount q (n + 2) : ℝ) -
        wheelIntegrand ((ringCount q (n + 1) : ℝ) / (ringCount q (n + 2) : ℝ)) p| ≤
      5 / ((q : ℝ) - 5) ^ 2 := by
  set w := ringWord q (n + 2)
  set r := ringCount q (n + 2)
  set v := ringCount q (n + 1)
  have hlen : w.length = r := ringWord_length hq (n + 1)
  have hrpos : 0 < r := ringCount_pos hq (n + 2)
  have hr_ge : q - 4 ≤ r := ringCount_ge_add_five hq n
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have hq5_pos : (0 : ℝ) < (q : ℝ) - 5 := by
    have : (7 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hq5_sq_pos : (0 : ℝ) < ((q : ℝ) - 5) ^ 2 := sq_pos_of_pos hq5_pos
  set α : ℝ := (v : ℝ) / (r : ℝ)
  have hα₀ : 0 ≤ α := by positivity
  have hα_bound : α ≤ 1 / ((q : ℝ) - 5) := by
    have hmul : (q - 5) * v ≤ r := ringWord_length_ge_sub_five_mul hq n
    have hmul_r : ((q : ℝ) - 5) * (v : ℝ) ≤ (r : ℝ) := by
      have hq5_cast : ((q - 5 : ℕ) : ℝ) = (q : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega : 5 ≤ q)]; norm_num
      rw [← hq5_cast]
      exact_mod_cast hmul
    rw [div_le_div_iff₀ hr_pos_r hq5_pos]
    nlinarith
  have hα_sq : α ^ 2 ≤ 1 / ((q : ℝ) - 5) ^ 2 := by
    calc α ^ 2 ≤ (1 / ((q : ℝ) - 5)) ^ 2 := pow_le_pow_left₀ hα₀ hα_bound 2
      _ = 1 / ((q : ℝ) - 5) ^ 2 := one_div_pow _ 2
  let f₁ : ℝ → ℝ := fun p ↦ α ^ 2 * ∑ k ∈ Finset.Icc 1 (q - 5),
    (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)
  let f₂ : ℝ → ℝ := fun p ↦ ∑ k ∈ Finset.Icc (q - 4) (r - 1), (1 - p) ^ 2 * p ^ (k - 1)
  let f₃ : ℝ → ℝ := fun p ↦ (4 / 3 : ℝ) * ((1 - p) ^ 2 * p ^ (q - 5))
  let f₄ : ℝ → ℝ := fun p ↦ (1 - p) * p ^ (r - 1)
  let f₅ : ℝ → ℝ := fun p ↦ p ^ r
  have hf₁_cont : Continuous f₁ := by fun_prop
  have hf₂_cont : Continuous f₂ := by fun_prop
  have hf₃_cont : Continuous f₃ := by fun_prop
  have hf₄_cont : Continuous f₄ := by fun_prop
  have hf₅_cont : Continuous f₅ := by fun_prop
  have hdet_cont : Continuous (fun p : ℝ ↦ detWheelExpectedComponents p w / (r : ℝ)) := by
    have hfun : (fun p : ℝ ↦ detWheelExpectedComponents p w / (r : ℝ)) =
        fun p : ℝ ↦ ((∑ i ∈ Finset.range w.length, ∑ k ∈ Finset.Icc 1 (w.length - 1),
          (1 - p) ^ 2 * p ^ (k - 1) * (1 - p) ^ (k + cycVCount w i k)) +
          (w.length : ℝ) * (1 - p) * p ^ (w.length - 1) * (1 - p) ^ (w.length + w.count .vType) +
          p ^ w.length * (1 - p) ^ (w.length + w.count .vType)) / (r : ℝ) :=
      funext fun p ↦ by rw [detWheelExpectedComponents_apply]
    rw [hfun]
    fun_prop
  have hwheel_contOn : ContinuousOn (fun p : ℝ ↦ wheelIntegrand α p) (Set.uIcc 0 1) := by
    have hfun : (fun p : ℝ ↦ wheelIntegrand α p) =
        fun p : ℝ ↦ (1 - p) ^ 3 * (1 - α * p) / (1 - p * (1 - p) * (1 - α * p)) :=
      funext (wheelIntegrand_apply α)
    rw [hfun]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    exact wheel_den_ne_zero hα₀ hp.1 hp.2
  have hlhs_int : IntervalIntegrable
      (fun p : ℝ ↦ |detWheelExpectedComponents p w / (r : ℝ) - wheelIntegrand α p|) volume 0 1 :=
    (hdet_cont.continuousOn.sub hwheel_contOn).abs.intervalIntegrable
  have hrhs_int : IntervalIntegrable
      (fun p : ℝ ↦ f₁ p + f₂ p + f₃ p + f₄ p + f₅ p) volume 0 1 :=
    ((((hf₁_cont.intervalIntegrable 0 1).add (hf₂_cont.intervalIntegrable 0 1)).add
      (hf₃_cont.intervalIntegrable 0 1)).add (hf₄_cont.intervalIntegrable 0 1)).add
      (hf₅_cont.intervalIntegrable 0 1)
  have hmono : (∫ p in (0 : ℝ)..1,
      |detWheelExpectedComponents p w / (r : ℝ) - wheelIntegrand α p|) ≤
      ∫ p in (0 : ℝ)..1, (f₁ p + f₂ p + f₃ p + f₄ p + f₅ p) := by
    refine intervalIntegral.integral_mono_on zero_le_one hlhs_int hrhs_int fun p hp ↦ ?_
    exact detWheel_sub_wheelIntegrand_pt_le hq n hp.1 hp.2
  have hsplit_int : (∫ p in (0 : ℝ)..1, (f₁ p + f₂ p + f₃ p + f₄ p + f₅ p)) =
      (∫ p in (0 : ℝ)..1, f₁ p) + (∫ p in (0 : ℝ)..1, f₂ p) +
      (∫ p in (0 : ℝ)..1, f₃ p) + (∫ p in (0 : ℝ)..1, f₄ p) +
      (∫ p in (0 : ℝ)..1, f₅ p) := by
    have i12 : IntervalIntegrable (fun p : ℝ ↦ f₁ p + f₂ p) volume 0 1 :=
      (hf₁_cont.intervalIntegrable 0 1).add (hf₂_cont.intervalIntegrable 0 1)
    have i123 : IntervalIntegrable (fun p : ℝ ↦ f₁ p + f₂ p + f₃ p) volume 0 1 :=
      i12.add (hf₃_cont.intervalIntegrable 0 1)
    have i1234 : IntervalIntegrable (fun p : ℝ ↦ f₁ p + f₂ p + f₃ p + f₄ p) volume 0 1 :=
      i123.add (hf₄_cont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add i1234 (hf₅_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_add i123 (hf₄_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_add i12 (hf₃_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_add (hf₁_cont.intervalIntegrable 0 1)
        (hf₂_cont.intervalIntegrable 0 1)]
  have hi₁ : (∫ p in (0 : ℝ)..1, f₁ p) ≤ 1 / ((q : ℝ) - 5) ^ 2 := by
    have hint_k : ∀ k ∈ Finset.Icc 1 (q - 5), IntervalIntegrable
        (fun p : ℝ ↦ (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1))
        volume 0 1 := fun k _ ↦ (by fun_prop : Continuous fun p : ℝ ↦
      (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1)).intervalIntegrable 0 1
    have hf1_eq : (∫ p in (0 : ℝ)..1, f₁ p) = α ^ 2 * ∑ k ∈ Finset.Icc 1 (q - 5),
        ∫ p in (0 : ℝ)..1, (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1) := by
      dsimp only [f₁]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum hint_k]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 (q - 5),
        ∫ p in (0 : ℝ)..1, (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ intervalIntegral.integral_nonneg zero_le_one fun p hp ↦ by
        have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
        have hp0 : 0 ≤ p := hp.1
        positivity
    rw [hf1_eq]
    calc α ^ 2 * (∑ k ∈ Finset.Icc 1 (q - 5),
          ∫ p in (0 : ℝ)..1, (((k * (k - 1) : ℕ) : ℝ) / 2) * (1 - p) ^ (k + 2) * p ^ (k + 1))
        ≤ (1 / ((q : ℝ) - 5) ^ 2) * (1 / 15) :=
          mul_le_mul hα_sq (sum_second_order_int_le q) hsum_nonneg (by positivity)
      _ ≤ 1 / ((q : ℝ) - 5) ^ 2 := by
          have hnonneg : 0 ≤ 1 / ((q : ℝ) - 5) ^ 2 := by positivity
          linarith
  have hi₂ : (∫ p in (0 : ℝ)..1, f₂ p) ≤ 1 / ((q : ℝ) - 5) ^ 2 := by
    have hint_k : ∀ k ∈ Finset.Icc (q - 4) (r - 1),
        IntervalIntegrable (fun p : ℝ ↦ (1 - p) ^ 2 * p ^ (k - 1)) volume 0 1 :=
      fun k _ ↦ (by fun_prop : Continuous fun p : ℝ ↦ (1 - p) ^ 2 * p ^ (k - 1)).intervalIntegrable
        0 1
    dsimp only [f₂]
    rw [intervalIntegral.integral_finsetSum hint_k]
    exact sum_Icc_one_sub_sq_mul_pow_int_le hq
  have hi₃ : (∫ p in (0 : ℝ)..1, f₃ p) ≤ 1 / ((q : ℝ) - 5) ^ 2 := by
    dsimp only [f₃]
    rw [intervalIntegral.integral_const_mul, integral_one_sub_sq_mul_pow (q - 5)]
    rw [show q - 5 + 1 = q - 4 by omega, show q - 5 + 2 = q - 3 by omega,
      show q - 5 + 3 = q - 2 by omega]
    have hq4 : ((q - 4 : ℕ) : ℝ) = (q : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hq3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hq4, hq3, hq2]
    have hq7 : (7 : ℝ) ≤ q := by exact_mod_cast hq
    have hden_pos : 0 < 3 * (((q : ℝ) - 4) * ((q : ℝ) - 3) * ((q : ℝ) - 2)) :=
      mul_pos (by norm_num) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    have hprod_eq : (4 / 3 : ℝ) * (2 / (((q : ℝ) - 4) * ((q : ℝ) - 3) * ((q : ℝ) - 2))) =
        8 / (3 * (((q : ℝ) - 4) * ((q : ℝ) - 3) * ((q : ℝ) - 2))) := by
      field_simp [hden_pos.ne']
      ring
    rw [hprod_eq, div_le_div_iff₀ hden_pos hq5_sq_pos]
    nlinarith
  have hi₄ : (∫ p in (0 : ℝ)..1, f₄ p) ≤ 1 / ((q : ℝ) - 5) ^ 2 := by
    dsimp only [f₄]
    have hle : (∫ p in (0 : ℝ)..1, (1 - p) * p ^ (r - 1)) ≤
        ∫ p in (0 : ℝ)..1, (1 : ℝ) * p ^ (r - 1) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun p : ℝ ↦ (1 - p) * p ^ (r - 1)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun p : ℝ ↦ (1 : ℝ) * p ^ (r - 1)).intervalIntegrable 0 1)
        fun p hp ↦ mul_le_mul_of_nonneg_right (by linarith [hp.1]) (pow_nonneg hp.1 _)
    have hint1 : (∫ p in (0 : ℝ)..1, (1 : ℝ) * p ^ (r - 1)) = 1 / (r : ℝ) := by
      simp only [one_mul, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, not_false_eq_true, zero_pow, sub_zero]
      have hr1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
      rw [hr1]
    have hsq_le : ((q : ℝ) - 5) ^ 2 ≤ (r : ℝ) := by
      have hq5_cast : ((q - 5 : ℕ) : ℝ) = (q : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega : 5 ≤ q)]; norm_num
      rw [← hq5_cast]
      exact_mod_cast ringCount_succ_two_ge_sq hq n
    have hinv : 1 / (r : ℝ) ≤ 1 / ((q : ℝ) - 5) ^ 2 :=
      one_div_le_one_div_of_le hq5_sq_pos hsq_le
    linarith
  have hi₅ : (∫ p in (0 : ℝ)..1, f₅ p) ≤ 1 / ((q : ℝ) - 5) ^ 2 := by
    dsimp only [f₅]
    rw [integral_pow]
    have hint : ((1 : ℝ) ^ (r + 1) - (0 : ℝ) ^ (r + 1)) / ((r : ℝ) + 1) =
        1 / ((r : ℝ) + 1) := by
      rw [one_pow, zero_pow (by omega), sub_zero]
    rw [hint]
    have hsq_le : ((q : ℝ) - 5) ^ 2 ≤ (r : ℝ) + 1 := by
      have hq5_cast : ((q - 5 : ℕ) : ℝ) = (q : ℝ) - 5 := by
        rw [Nat.cast_sub (by omega : 5 ≤ q)]; norm_num
      have h1 : (q - 5) ^ 2 ≤ r := ringCount_succ_two_ge_sq hq n
      have h2 : ((q - 5 : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast h1
      rw [hq5_cast] at h2
      linarith
    exact one_div_le_one_div_of_le hq5_sq_pos hsq_le
  calc (∫ p in (0 : ℝ)..1,
        |detWheelExpectedComponents p w / (r : ℝ) - wheelIntegrand α p|)
      ≤ ∫ p in (0 : ℝ)..1, (f₁ p + f₂ p + f₃ p + f₄ p + f₅ p) := hmono
    _ = (∫ p in (0 : ℝ)..1, f₁ p) + (∫ p in (0 : ℝ)..1, f₂ p) +
        (∫ p in (0 : ℝ)..1, f₃ p) + (∫ p in (0 : ℝ)..1, f₄ p) +
        (∫ p in (0 : ℝ)..1, f₅ p) := hsplit_int
    _ ≤ 1 / ((q : ℝ) - 5) ^ 2 + 1 / ((q : ℝ) - 5) ^ 2 + 1 / ((q : ℝ) - 5) ^ 2 +
        1 / ((q : ℝ) - 5) ^ 2 + 1 / ((q : ℝ) - 5) ^ 2 := by linarith
    _ = 5 / ((q : ℝ) - 5) ^ 2 := by ring

end Papers.arxiv_2609_30347
