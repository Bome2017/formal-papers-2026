module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Ken Ono, Richard E. Schwartz,
   Dinesh S. Thakur, "Four-digit Kaprekar dynamics in odd bases", arXiv:2606.20439,
   https://arxiv.org/abs/2606.20439. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_20439/README.md.
-/

public import Papers.arxiv_2606_20439.CycleLengths

import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Joint Non-Vacuity

This module formalizes all concrete base-specific examples (`B = 7, 9, 11, 17`) from
`arXiv:2606.20439` together with joint non-vacuity theorems witnessing the hypothesis bundles
of all main structural, cycle-length, and uniqueness results under standard Lean axioms.

## Main declarations

- `digitTuple`, `nonconstant_of_ne`: constructor and non-constancy helper for four-digit
  strings in `DigitString B`.
- `ex_base7`: base-`7` digit-string orbit from `3100`, difference-coordinate `3`-cycle
  `(3, 1) ↦ (5, 1) ↦ (5, 3) ↦ (3, 1)`, projective order `λ(7) = 3`, `c_max(7) = 3`, and
  `N_7(3) = 1`.
- `ex_base11`, `ex_base11_projective`: base-`11` digit-string orbit from `5100`, both
  difference-coordinate `5`-cycles, `c_max(11) = 5`, `N_11(5) = 2`, and links to
  `ex_bijection_base11` and `ex_conjugacy_base11`.
- `ex_base9`: base-`9` difference coordinates `(5, 1)`, both `3`-cycles, `λ(9) = 3`, and
  strict inequality `c_max(9) = 3 < 4`.
- `ex_orderbound_seventeen`, `ex_base17`: base-`17` projective order `λ(17) = 4`, explicit
  `4`-cycle starting at `(5, 1)`, and `c_max(17) = 4 < 8`.
- `nonvacuity_thm_structural_base7`, `nonvacuity_cor_length_base11`,
  `nonvacuity_cor_gt_17_base19`, `nonvacuity_cor_unique_cycle_iff`: joint non-vacuity checks.

## Source correspondence

- `arXiv:2606.20439`, Section 1.1 (`ex:main-examples`, lines 293–364), Section 3
  (`ex:bijection`, `ex:conjugacy`), Section 4 (`ex:orderbound`), and Section 5 (`ex:counting`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_20439

public section

/-! ### Digit-string constructors and concrete orbit helpers -/

/-- Construct a four-digit string in base `B` from its four digits. -/
def digitTuple {B : ℕ} (d₀ d₁ d₂ d₃ : Fin B) : DigitString B :=
  fun i ↦ match i with | 0 => d₀ | 1 => d₁ | 2 => d₂ | 3 => d₃

/-- Definitional equation for `digitTuple`. -/
lemma digitTuple_def {B : ℕ} (d₀ d₁ d₂ d₃ : Fin B) :
    digitTuple d₀ d₁ d₂ d₃ = fun i ↦ match i with
      | 0 => d₀ | 1 => d₁ | 2 => d₂ | 3 => d₃ := by
  unfold digitTuple; rfl

/-- Leading digit of `digitTuple d₀ d₁ d₂ d₃`. -/
@[simp]
lemma digitTuple_zero {B : ℕ} (d₀ d₁ d₂ d₃ : Fin B) : digitTuple d₀ d₁ d₂ d₃ 0 = d₀ := by
  unfold digitTuple; rfl

/-- Second digit of `digitTuple d₀ d₁ d₂ d₃`. -/
@[simp]
lemma digitTuple_one {B : ℕ} (d₀ d₁ d₂ d₃ : Fin B) : digitTuple d₀ d₁ d₂ d₃ 1 = d₁ := by
  unfold digitTuple; rfl

/-- Third digit of `digitTuple d₀ d₁ d₂ d₃`. -/
@[simp]
lemma digitTuple_two {B : ℕ} (d₀ d₁ d₂ d₃ : Fin B) : digitTuple d₀ d₁ d₂ d₃ 2 = d₂ := by
  unfold digitTuple; rfl

/-- Trailing digit of `digitTuple d₀ d₁ d₂ d₃`. -/
@[simp]
lemma digitTuple_three {B : ℕ} (d₀ d₁ d₂ d₃ : Fin B) : digitTuple d₀ d₁ d₂ d₃ 3 = d₃ := by
  unfold digitTuple; rfl

/-- A four-digit string whose outer digits differ is nonconstant. -/
lemma nonconstant_of_ne {B : ℕ} {a b c d : Fin B} (h : a ≠ d) :
    IsNonconstant (digitTuple a b c d) :=
  (isNonconstant_def _).2 fun hconst ↦ h (by simpa using hconst 0 3)

private lemma digitString_ext {B : ℕ} {u v : DigitString B}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext i
  match i with
  | ⟨0, _⟩ => exact congrArg Fin.val h0
  | ⟨1, _⟩ => exact congrArg Fin.val h1
  | ⟨2, _⟩ => exact congrArg Fin.val h2
  | ⟨3, _⟩ => exact congrArg Fin.val h3

private lemma antitone_digitTuple {B : ℕ} {s₀ s₁ s₂ s₃ : Fin B}
    (hs : s₁ ≤ s₀ ∧ s₂ ≤ s₁ ∧ s₃ ≤ s₂) : Antitone (digitTuple s₀ s₁ s₂ s₃) := by
  intro i j hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact le_rfl
  | 0, 1 => exact hs.1
  | 0, 2 => exact hs.2.1.trans hs.1
  | 0, 3 => exact hs.2.2.trans (hs.2.1.trans hs.1)
  | 1, 2 => exact hs.2.1
  | 1, 3 => exact hs.2.2.trans hs.2.1
  | 2, 3 => exact hs.2.2
  | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => exact absurd hij (by decide)

private def perm_2301 : Equiv.Perm (Fin 4) :=
  ⟨fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1,
   fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1, by decide, by decide⟩

private def perm_0231 : Equiv.Perm (Fin 4) :=
  ⟨fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1,
   fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2, by decide, by decide⟩

private def perm_0213 : Equiv.Perm (Fin 4) :=
  ⟨fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3,
   fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3, by decide, by decide⟩

private lemma sortDescDigits_eq_of_perm {B : ℕ} {w v : DigitString B}
    (σ : Equiv.Perm (Fin 4)) (hv : Antitone v) (hcomp : w ∘ σ = v) :
    sortDescDigits w = v := by
  have hanti : Antitone (w ∘ σ) := hcomp.symm ▸ hv
  have hsort : Antitone (w ∘ Tuple.sortDesc w) := by
    rw [← sortDescDigits_def]; exact sortDescDigits_antitone w
  rw [sortDescDigits_def, ← Tuple.unique_antitone hanti hsort, hcomp]

private lemma sortDescDigits_lift_of_perm {B : ℕ} {p : DiffPair B} (σ : Equiv.Perm (Fin 4))
    {s₀ s₁ s₂ s₃ : Fin B} (hs : s₁ ≤ s₀ ∧ s₂ ≤ s₁ ∧ s₃ ≤ s₂)
    (h0 : ((kaprekarLift B p).1 (σ 0)).1 = s₀.1) (h1 : ((kaprekarLift B p).1 (σ 1)).1 = s₁.1)
    (h2 : ((kaprekarLift B p).1 (σ 2)).1 = s₂.1)
    (h3 : ((kaprekarLift B p).1 (σ 3)).1 = s₃.1) :
    sortDescDigits (kaprekarLift B p).1 = digitTuple s₀ s₁ s₂ s₃ :=
  sortDescDigits_eq_of_perm σ (antitone_digitTuple hs)
    (digitString_ext (Fin.ext h0) (Fin.ext h1) (Fin.ext h2) (Fin.ext h3))

private lemma sortDescDigits_lift_id {B : ℕ} {p : DiffPair B} (hp : 0 < p.d₂)
    {s₀ s₁ s₂ s₃ : Fin B} (hs : s₁ ≤ s₀ ∧ s₂ ≤ s₁ ∧ s₃ ≤ s₂)
    (heq : p.d₁ = s₀.1 ∧ p.d₂ - 1 = s₁.1 ∧ B - p.d₂ - 1 = s₂.1 ∧ B - p.d₁ = s₃.1) :
    sortDescDigits (kaprekarLift B p).1 = digitTuple s₀ s₁ s₂ s₃ := by
  obtain ⟨d0, d1, d2, d3⟩ := kaprekarLift_pos_digits hp
  exact sortDescDigits_lift_of_perm (Equiv.refl (Fin 4)) hs
    (d0.trans heq.1) (d1.trans heq.2.1) (d2.trans heq.2.2.1) (d3.trans heq.2.2.2)

private lemma sortDescDigits_lift_2301 {B : ℕ} {p : DiffPair B} (hp : 0 < p.d₂)
    {s₀ s₁ s₂ s₃ : Fin B} (hs : s₁ ≤ s₀ ∧ s₂ ≤ s₁ ∧ s₃ ≤ s₂)
    (heq : B - p.d₂ - 1 = s₀.1 ∧ B - p.d₁ = s₁.1 ∧ p.d₁ = s₂.1 ∧ p.d₂ - 1 = s₃.1) :
    sortDescDigits (kaprekarLift B p).1 = digitTuple s₀ s₁ s₂ s₃ := by
  obtain ⟨d0, d1, d2, d3⟩ := kaprekarLift_pos_digits hp
  exact sortDescDigits_lift_of_perm perm_2301 hs
    (by simp [perm_2301, d2, heq.1]) (by simp [perm_2301, d3, heq.2.1])
    (by simp [perm_2301, d0, heq.2.2.1]) (by simp [perm_2301, d1, heq.2.2.2])

private lemma sortDescDigits_lift_0231 {B : ℕ} {p : DiffPair B} (hp : 0 < p.d₂)
    {s₀ s₁ s₂ s₃ : Fin B} (hs : s₁ ≤ s₀ ∧ s₂ ≤ s₁ ∧ s₃ ≤ s₂)
    (heq : p.d₁ = s₀.1 ∧ B - p.d₂ - 1 = s₁.1 ∧ B - p.d₁ = s₂.1 ∧ p.d₂ - 1 = s₃.1) :
    sortDescDigits (kaprekarLift B p).1 = digitTuple s₀ s₁ s₂ s₃ := by
  obtain ⟨d0, d1, d2, d3⟩ := kaprekarLift_pos_digits hp
  exact sortDescDigits_lift_of_perm perm_0231 hs
    (by simp [perm_0231, d0, heq.1]) (by simp [perm_0231, d2, heq.2.1])
    (by simp [perm_0231, d3, heq.2.2.1]) (by simp [perm_0231, d1, heq.2.2.2])

private lemma sortDescDigits_lift_0213 {B : ℕ} {p : DiffPair B} (hp : 0 < p.d₂)
    {s₀ s₁ s₂ s₃ : Fin B} (hs : s₁ ≤ s₀ ∧ s₂ ≤ s₁ ∧ s₃ ≤ s₂)
    (heq : p.d₁ = s₀.1 ∧ B - p.d₂ - 1 = s₁.1 ∧ p.d₂ - 1 = s₂.1 ∧ B - p.d₁ = s₃.1) :
    sortDescDigits (kaprekarLift B p).1 = digitTuple s₀ s₁ s₂ s₃ := by
  obtain ⟨d0, d1, d2, d3⟩ := kaprekarLift_pos_digits hp
  exact sortDescDigits_lift_of_perm perm_0213 hs
    (by simp [perm_0213, d0, heq.1]) (by simp [perm_0213, d2, heq.2.1])
    (by simp [perm_0213, d1, heq.2.2.1]) (by simp [perm_0213, d3, heq.2.2.2])

private lemma diffCoords_of_antitone {B : ℕ} {w : NonconstantDigitString B}
    (hanti : Antitone w.1) (q : DiffPair B)
    (hd : (w.1 0).1 - (w.1 3).1 = q.d₁ ∧ (w.1 1).1 - (w.1 2).1 = q.d₂) :
    diffCoords w = q :=
  let h := diffCoords_of_perm (Equiv.refl (Fin 4)) hanti
  DiffPair.ext (h.1.trans hd.1) (h.2.trans hd.2)

private lemma diffPair_ne_of_d1 {B : ℕ} {p q : DiffPair B} (h : p.d₁ ≠ q.d₁) : p ≠ q :=
  fun heq ↦ h (congrArg DiffPair.d₁ heq)

private lemma kaprekarMap_row1_eq {B : ℕ} {p q : DiffPair B}
    (h : 0 < p.d₂ ∧ p.d₂ < p.d₁ ∧ B ≤ p.d₁ + p.d₂ + 1 ∧ p.d₂ - 1 ≤ B - p.d₁ ∧
      p.d₁ - p.d₂ + 1 = q.d₁ ∧ p.d₁ - p.d₂ - 1 = q.d₂) : kaprekarMap B p = q :=
  let r := kaprekarMap_acde_row1 h.1 h.2.1 h.2.2.1 h.2.2.2.1
  DiffPair.ext (r.1.trans h.2.2.2.2.1) (r.2.trans h.2.2.2.2.2)

private lemma kaprekarMap_row2_eq {B : ℕ} {p q : DiffPair B}
    (h : 0 < p.d₂ ∧ p.d₂ < p.d₁ ∧ p.d₁ < B - p.d₁ ∧
      B - 2 * p.d₂ = q.d₁ ∧ B - 2 * p.d₁ = q.d₂) : kaprekarMap B p = q :=
  let r := kaprekarMap_acde_row2 h.1 h.2.1 h.2.2.1
  DiffPair.ext (r.1.trans h.2.2.2.1) (r.2.trans h.2.2.2.2)

private lemma kaprekarMap_row3_eq {B : ℕ} {p q : DiffPair B}
    (h : 0 < p.d₂ ∧ p.d₂ < p.d₁ ∧ B ≤ p.d₁ + p.d₂ + 1 ∧ B - p.d₁ < p.d₂ - 1 ∧
      p.d₂ - 1 < B - p.d₂ - 1 ∧ 2 * p.d₁ - B = q.d₁ ∧ B - 2 * p.d₂ = q.d₂) :
    kaprekarMap B p = q :=
  let r := kaprekarMap_acde_row3 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  DiffPair.ext (r.1.trans h.2.2.2.2.2.1) (r.2.trans h.2.2.2.2.2.2)

private lemma kaprekarMap_row4_eq {B : ℕ} {p q : DiffPair B}
    (h : 0 < p.d₂ ∧ p.d₂ < p.d₁ ∧ p.d₁ + p.d₂ + 1 < B ∧ B - p.d₁ < p.d₁ ∧
      B - 2 * p.d₂ = q.d₁ ∧ 2 * p.d₁ - B = q.d₂) : kaprekarMap B p = q :=
  let r := kaprekarMap_acde_row4 h.1 h.2.1 h.2.2.1 h.2.2.2.1
  DiffPair.ext (r.1.trans h.2.2.2.2.1) (r.2.trans h.2.2.2.2.2)

private lemma kaprekarMap_row5_eq {B : ℕ} {p q : DiffPair B}
    (h : 0 < p.d₂ ∧ p.d₂ < p.d₁ ∧ B - p.d₂ - 1 < p.d₂ - 1 ∧
      2 * p.d₁ - B = q.d₁ ∧ 2 * p.d₂ - B = q.d₂) : kaprekarMap B p = q :=
  let r := kaprekarMap_acde_row5 h.1 h.2.1 h.2.2.1
  DiffPair.ext (r.1.trans h.2.2.2.1) (r.2.trans h.2.2.2.2)

private lemma le_maxTerminalCycleLen_of_kaprekarMap_cycle {B L : ℕ} {p : DiffPair B}
    (hL : 0 < L) (hper : (kaprekarMap B)^[L] p = p)
    (hmin : ∀ k, 0 < k → k < L → (kaprekarMap B)^[k] p ≠ p) :
    L ≤ maxTerminalCycleLen (kaprekarDigitStep B) := by
  have hp_mem : p ∈ Function.periodicPts (kaprekarMap B) := ⟨L, hL, hper⟩
  have hm_pos : 0 < Function.minimalPeriod (kaprekarMap B) p :=
    Function.minimalPeriod_pos_of_mem_periodicPts hp_mem
  have hm_le : Function.minimalPeriod (kaprekarMap B) p ≤ L :=
    Function.IsPeriodicPt.minimalPeriod_le hL hper
  have hm_eq : Function.minimalPeriod (kaprekarMap B) p = L := by
    by_contra hne
    exact hmin _ hm_pos (lt_of_le_of_ne hm_le hne)
      (Function.isPeriodicPt_minimalPeriod (kaprekarMap B) p)
  let w : Function.periodicPts (kaprekarDigitStep B) := (periodicPtsEquiv B).symm ⟨p, hp_mem⟩
  have hdiff : diffCoords w.1 = p := by
    have h := congrArg Subtype.val ((periodicPtsEquiv B).apply_symm_apply ⟨p, hp_mem⟩)
    rwa [periodicPtsEquiv_apply] at h
  have hw_min : Function.minimalPeriod (kaprekarDigitStep B) w.1 = L := by
    rw [← minimalPeriod_diffCoords_eq w.2, hdiff, hm_eq]
  let c : PermCycle (periodicPerm (kaprekarDigitStep B)) :=
    Quotient.mk (Equiv.Perm.SameCycle.setoid (periodicPerm (kaprekarDigitStep B))) w
  have hcnt : 0 < terminalCycleCount (kaprekarDigitStep B) L := by
    rw [terminalCycleCount_def, permCycleCount_def, Nat.card_pos_iff]
    refine ⟨⟨⟨c, ?_⟩⟩, inferInstance⟩
    rw [cycleLength_mk, minimalPeriod_periodicPerm_eq, hw_min]
  exact le_maxTerminalCycleLen (kaprekarDigitStep B) hcnt

/-! ### Concrete base examples from `arXiv:2606.20439` -/

/-- Base-`7` worked example (`ex:main-examples` `B = 7` and `ex:counting`):
digit-string orbit `3100 ↦ 5430 ↦ 5520 ↦ 5322 ↦ 5430`, difference-coordinate `3`-cycle
`(3, 1) ↦ (5, 1) ↦ (5, 3) ↦ (3, 1)`, `λ(7) = 3`, `c_max(7) = 3 = (7 - 1) / 2`, and
`N_7(3) = 1`. -/
theorem ex_base7 :
    let w₀ : NonconstantDigitString 7 := ⟨digitTuple 3 1 0 0, nonconstant_of_ne (by decide)⟩
    let p₃₁ : DiffPair 7 := ⟨3, 1, by decide, by decide, by decide⟩
    let p₅₁ : DiffPair 7 := ⟨5, 1, by decide, by decide, by decide⟩
    let p₅₃ : DiffPair 7 := ⟨5, 3, by decide, by decide, by decide⟩
    let sp₃₁ : StablePair 7 := ⟨p₃₁, by rw [isStablePair_iff]; decide⟩
    diffCoords w₀ = p₃₁ ∧
      (stableEquivRS 7 sp₃₁).1 = (2, 1) ∧
      sortDescDigits w₀.1 = digitTuple 3 1 0 0 ∧
      sortDescDigits ((kaprekarDigitStep 7)^[1] w₀).1 = digitTuple 5 4 3 0 ∧
      sortDescDigits ((kaprekarDigitStep 7)^[2] w₀).1 = digitTuple 5 5 2 0 ∧
      sortDescDigits ((kaprekarDigitStep 7)^[3] w₀).1 = digitTuple 5 3 2 2 ∧
      sortDescDigits ((kaprekarDigitStep 7)^[4] w₀).1 = digitTuple 5 4 3 0 ∧
      (kaprekarDigitStep 7)^[4] w₀ = (kaprekarDigitStep 7)^[1] w₀ ∧
      kaprekarMap 7 p₃₁ = p₅₁ ∧
      kaprekarMap 7 p₅₁ = p₅₃ ∧
      kaprekarMap 7 p₅₃ = p₃₁ ∧
      projOrderTwo 7 = 3 ∧
      maxTerminalCycleLen (kaprekarDigitStep 7) = 3 ∧
      3 = (7 - 1) / 2 ∧
      terminalCycleCount (kaprekarDigitStep 7) 3 = 1 ∧
      totalTerminalCycles (kaprekarDigitStep 7) = 1 := by
  intro w₀ p₃₁ p₅₁ p₅₃ sp₃₁
  have hw₀_anti : Antitone w₀.1 := antitone_digitTuple (by decide)
  have hdiff : diffCoords w₀ = p₃₁ := diffCoords_of_antitone hw₀_anti p₃₁ (by decide)
  have hs1 : kaprekarMap 7 p₃₁ = p₅₁ := kaprekarMap_row2_eq (by decide)
  have hs2 : kaprekarMap 7 p₅₁ = p₅₃ := kaprekarMap_row1_eq (by decide)
  have hs3 : kaprekarMap 7 p₅₃ = p₃₁ := kaprekarMap_row1_eq (by decide)
  have hit1 : (kaprekarDigitStep 7)^[1] w₀ = kaprekarLift 7 p₃₁ := by
    simpa [hdiff] using kaprekarDigitStep_iterate_succ 0 w₀
  have hit2 : (kaprekarDigitStep 7)^[2] w₀ = kaprekarLift 7 p₅₁ := by
    simpa [hdiff, hs1] using kaprekarDigitStep_iterate_succ 1 w₀
  have hit3 : (kaprekarDigitStep 7)^[3] w₀ = kaprekarLift 7 p₅₃ := by
    simpa [hdiff, hs1, hs2] using kaprekarDigitStep_iterate_succ 2 w₀
  have hit4 : (kaprekarDigitStep 7)^[4] w₀ = (kaprekarDigitStep 7)^[1] w₀ := by
    rw [kaprekarDigitStep_iterate_succ 3 w₀, hit1, hdiff]
    simp [Function.iterate_succ_apply', hs1, hs2, hs3]
  have hsort1 : sortDescDigits (kaprekarLift 7 p₃₁).1 = digitTuple 5 4 3 0 :=
    sortDescDigits_lift_2301 (by decide) (by decide) (by decide)
  have hsort2 : sortDescDigits (kaprekarLift 7 p₅₁).1 = digitTuple 5 5 2 0 :=
    sortDescDigits_lift_0231 (by decide) (by decide) (by decide)
  have hsort3 : sortDescDigits (kaprekarLift 7 p₅₃).1 = digitTuple 5 3 2 2 :=
    sortDescDigits_lift_0213 (by decide) (by decide) (by decide)
  refine ⟨hdiff, by simp [sp₃₁, p₃₁],
    sortDescDigits_eq_of_perm (Equiv.refl (Fin 4)) hw₀_anti rfl,
    by rw [hit1]; exact hsort1, by rw [hit2]; exact hsort2, by rw [hit3]; exact hsort3,
    by rw [hit4, hit1]; exact hsort1, hit4, hs1, hs2, hs3,
    ex_counting_seven.1, ex_counting_seven.2.1, rfl, ex_counting_seven.2.2,
    totalTerminalCycles_base_seven⟩

/-- Base-`11` worked example (`ex:main-examples` `B = 11`, `ex:orderbound`, `ex:counting`):
digit-string orbit `5100 ↦ 9650 ↦ 9920 ↦ 9632 ↦ 7742 ↦ 7652 ↦ 9650`, both
difference-coordinate `5`-cycles `(5, 1) ↦ (9, 1) ↦ (9, 7) ↦ (7, 3) ↦ (5, 3) ↦ (5, 1)` and
`(3, 1) ↦ (9, 5) ↦ (7, 1) ↦ (9, 3) ↦ (7, 5) ↦ (3, 1)`, `λ(11) = 5`, `c_max(11) = 5`, and
`N_11(5) = 2`. -/
theorem ex_base11 :
    let w₀ : NonconstantDigitString 11 := ⟨digitTuple 5 1 0 0, nonconstant_of_ne (by decide)⟩
    let p₅₁ : DiffPair 11 := ⟨5, 1, by decide, by decide, by decide⟩
    let p₉₁ : DiffPair 11 := ⟨9, 1, by decide, by decide, by decide⟩
    let p₉₇ : DiffPair 11 := ⟨9, 7, by decide, by decide, by decide⟩
    let p₇₃ : DiffPair 11 := ⟨7, 3, by decide, by decide, by decide⟩
    let p₅₃ : DiffPair 11 := ⟨5, 3, by decide, by decide, by decide⟩
    let q₃₁ : DiffPair 11 := ⟨3, 1, by decide, by decide, by decide⟩
    let q₉₅ : DiffPair 11 := ⟨9, 5, by decide, by decide, by decide⟩
    let q₇₁ : DiffPair 11 := ⟨7, 1, by decide, by decide, by decide⟩
    let q₉₃ : DiffPair 11 := ⟨9, 3, by decide, by decide, by decide⟩
    let q₇₅ : DiffPair 11 := ⟨7, 5, by decide, by decide, by decide⟩
    let sp₅₁ : StablePair 11 := ⟨p₅₁, by rw [isStablePair_iff]; decide⟩
    diffCoords w₀ = p₅₁ ∧
      (stableEquivRS 11 sp₅₁).1 = (3, 2) ∧
      sortDescDigits w₀.1 = digitTuple 5 1 0 0 ∧
      sortDescDigits ((kaprekarDigitStep 11)^[1] w₀).1 = digitTuple 9 6 5 0 ∧
      sortDescDigits ((kaprekarDigitStep 11)^[2] w₀).1 = digitTuple 9 9 2 0 ∧
      sortDescDigits ((kaprekarDigitStep 11)^[3] w₀).1 = digitTuple 9 6 3 2 ∧
      sortDescDigits ((kaprekarDigitStep 11)^[4] w₀).1 = digitTuple 7 7 4 2 ∧
      sortDescDigits ((kaprekarDigitStep 11)^[5] w₀).1 = digitTuple 7 6 5 2 ∧
      sortDescDigits ((kaprekarDigitStep 11)^[6] w₀).1 = digitTuple 9 6 5 0 ∧
      (kaprekarDigitStep 11)^[6] w₀ = (kaprekarDigitStep 11)^[1] w₀ ∧
      (kaprekarMap 11 p₅₁ = p₉₁ ∧ kaprekarMap 11 p₉₁ = p₉₇ ∧ kaprekarMap 11 p₉₇ = p₇₃ ∧
        kaprekarMap 11 p₇₃ = p₅₃ ∧ kaprekarMap 11 p₅₃ = p₅₁) ∧
      (kaprekarMap 11 q₃₁ = q₉₅ ∧ kaprekarMap 11 q₉₅ = q₇₁ ∧ kaprekarMap 11 q₇₁ = q₉₃ ∧
        kaprekarMap 11 q₉₃ = q₇₅ ∧ kaprekarMap 11 q₇₅ = q₃₁) ∧
      projOrderTwo 11 = 5 ∧
      maxTerminalCycleLen (kaprekarDigitStep 11) = 5 ∧
      terminalCycleCount (kaprekarDigitStep 11) 5 = 2 := by
  intro w₀ p₅₁ p₉₁ p₉₇ p₇₃ p₅₃ q₃₁ q₉₅ q₇₁ q₉₃ q₇₅ sp₅₁
  have hw₀_anti : Antitone w₀.1 := antitone_digitTuple (by decide)
  have hdiff : diffCoords w₀ = p₅₁ := diffCoords_of_antitone hw₀_anti p₅₁ (by decide)
  have hs1 : kaprekarMap 11 p₅₁ = p₉₁ := kaprekarMap_row2_eq (by decide)
  have hs2 : kaprekarMap 11 p₉₁ = p₉₇ := kaprekarMap_row1_eq (by decide)
  have hs3 : kaprekarMap 11 p₉₇ = p₇₃ := kaprekarMap_row5_eq (by decide)
  have hs4 : kaprekarMap 11 p₇₃ = p₅₃ := kaprekarMap_row1_eq (by decide)
  have hs5 : kaprekarMap 11 p₅₃ = p₅₁ := kaprekarMap_row2_eq (by decide)
  have ht1 : kaprekarMap 11 q₃₁ = q₉₅ := kaprekarMap_row2_eq (by decide)
  have ht2 : kaprekarMap 11 q₉₅ = q₇₁ := kaprekarMap_row3_eq (by decide)
  have ht3 : kaprekarMap 11 q₇₁ = q₉₃ := kaprekarMap_row4_eq (by decide)
  have ht4 : kaprekarMap 11 q₉₃ = q₇₅ := kaprekarMap_row1_eq (by decide)
  have ht5 : kaprekarMap 11 q₇₅ = q₃₁ := kaprekarMap_row1_eq (by decide)
  have hit1 : (kaprekarDigitStep 11)^[1] w₀ = kaprekarLift 11 p₅₁ := by
    simpa [hdiff] using kaprekarDigitStep_iterate_succ 0 w₀
  have hit2 : (kaprekarDigitStep 11)^[2] w₀ = kaprekarLift 11 p₉₁ := by
    simpa [hdiff, hs1] using kaprekarDigitStep_iterate_succ 1 w₀
  have hit3 : (kaprekarDigitStep 11)^[3] w₀ = kaprekarLift 11 p₉₇ := by
    simpa [hdiff, hs1, hs2] using kaprekarDigitStep_iterate_succ 2 w₀
  have hit4 : (kaprekarDigitStep 11)^[4] w₀ = kaprekarLift 11 p₇₃ := by
    simpa [hdiff, hs1, hs2, hs3] using kaprekarDigitStep_iterate_succ 3 w₀
  have hit5 : (kaprekarDigitStep 11)^[5] w₀ = kaprekarLift 11 p₅₃ := by
    simpa [hdiff, hs1, hs2, hs3, hs4] using kaprekarDigitStep_iterate_succ 4 w₀
  have hit6 : (kaprekarDigitStep 11)^[6] w₀ = (kaprekarDigitStep 11)^[1] w₀ := by
    rw [kaprekarDigitStep_iterate_succ 5 w₀, hit1, hdiff]
    simp [Function.iterate_succ_apply', hs1, hs2, hs3, hs4, hs5]
  have hsort1 : sortDescDigits (kaprekarLift 11 p₅₁).1 = digitTuple 9 6 5 0 :=
    sortDescDigits_lift_2301 (by decide) (by decide) (by decide)
  have hsort2 : sortDescDigits (kaprekarLift 11 p₉₁).1 = digitTuple 9 9 2 0 :=
    sortDescDigits_lift_0231 (by decide) (by decide) (by decide)
  have hsort3 : sortDescDigits (kaprekarLift 11 p₉₇).1 = digitTuple 9 6 3 2 :=
    sortDescDigits_lift_id (by decide) (by decide) (by decide)
  have hsort4 : sortDescDigits (kaprekarLift 11 p₇₃).1 = digitTuple 7 7 4 2 :=
    sortDescDigits_lift_0231 (by decide) (by decide) (by decide)
  have hsort5 : sortDescDigits (kaprekarLift 11 p₅₃).1 = digitTuple 7 6 5 2 :=
    sortDescDigits_lift_2301 (by decide) (by decide) (by decide)
  refine ⟨hdiff, by simp [sp₅₁, p₅₁],
    sortDescDigits_eq_of_perm (Equiv.refl (Fin 4)) hw₀_anti rfl,
    by rw [hit1]; exact hsort1, by rw [hit2]; exact hsort2, by rw [hit3]; exact hsort3,
    by rw [hit4]; exact hsort4, by rw [hit5]; exact hsort5,
    by rw [hit6, hit1]; exact hsort1, hit6,
    ⟨hs1, hs2, hs3, hs4, hs5⟩, ⟨ht1, ht2, ht3, ht4, ht5⟩,
    ex_counting_eleven.1, ex_counting_eleven.2.1, ex_counting_eleven.2.2⟩

/-- Base-`11` projective model link (`ex:bijection` and `ex:conjugacy`): `Φ(7, 3) = {[5], [2]} =
{[6], [9]}` and `(5, 1) ↦ (9, 1)` conjugates `{[3], [2]} ↦ {[5], [4]}`. -/
theorem ex_base11_projective :
    let p₇₃ : StablePair 11 :=
      ⟨⟨7, 3, by decide, by decide, by decide⟩, by rw [isStablePair_iff]; decide⟩
    let p₅₁ : StablePair 11 :=
      ⟨⟨5, 1, by decide, by decide, by decide⟩, by rw [isStablePair_iff]; decide⟩
    let p₉₁ : StablePair 11 :=
      ⟨⟨9, 1, by decide, by decide, by decide⟩, by rw [isStablePair_iff]; decide⟩
    (phiEquiv 11 (by decide) (by decide) p₇₃).1 =
        s(projClass (5 : ZMod 11) (by decide), projClass (2 : ZMod 11) (by decide)) ∧
      projClass (2 : ZMod 11) (by decide) = projClass (9 : ZMod 11) (by decide) ∧
      projClass (5 : ZMod 11) (by decide) = projClass (6 : ZMod 11) (by decide) ∧
      kaprekarMapStable 11 (by decide) (by decide) p₅₁ = p₉₁ ∧
      (phiEquiv 11 (by decide) (by decide) p₅₁).1 =
        s(projClass (3 : ZMod 11) (by decide), projClass (2 : ZMod 11) (by decide)) ∧
      (phiEquiv 11 (by decide) (by decide) p₉₁).1 =
        s(projClass (5 : ZMod 11) (by decide), projClass (4 : ZMod 11) (by decide)) ∧
      doublingPair 11 (by decide) (by decide) (phiEquiv 11 (by decide) (by decide) p₅₁) =
        phiEquiv 11 (by decide) (by decide) p₉₁ :=
  ⟨ex_bijection_base11.1, ex_bijection_base11.2.1, ex_bijection_base11.2.2,
    ex_conjugacy_base11.1, ex_conjugacy_base11.2.1, ex_conjugacy_base11.2.2.1,
    ex_conjugacy_base11.2.2.2⟩

/-- Base-`9` worked example (`ex:main-examples` `B = 9` and `ex:orderbound`):
difference coordinates `(5, 1)` from `5100`, both `3`-cycles `(5, 1) ↦ (7, 1) ↦ (7, 5) ↦ (5, 1)`
and `(3, 1) ↦ (7, 3) ↦ (5, 3) ↦ (3, 1)`, `λ(9) = 3`, and `c_max(9) = 3 < (9 - 1) / 2`. -/
theorem ex_base9 :
    let w₀ : NonconstantDigitString 9 := ⟨digitTuple 5 1 0 0, nonconstant_of_ne (by decide)⟩
    let p₅₁ : DiffPair 9 := ⟨5, 1, by decide, by decide, by decide⟩
    let p₇₁ : DiffPair 9 := ⟨7, 1, by decide, by decide, by decide⟩
    let p₇₅ : DiffPair 9 := ⟨7, 5, by decide, by decide, by decide⟩
    let q₃₁ : DiffPair 9 := ⟨3, 1, by decide, by decide, by decide⟩
    let q₇₃ : DiffPair 9 := ⟨7, 3, by decide, by decide, by decide⟩
    let q₅₃ : DiffPair 9 := ⟨5, 3, by decide, by decide, by decide⟩
    let sp₅₁ : StablePair 9 := ⟨p₅₁, by rw [isStablePair_iff]; decide⟩
    diffCoords w₀ = p₅₁ ∧
      (stableEquivRS 9 sp₅₁).1 = (3, 2) ∧
      (kaprekarMap 9 p₅₁ = p₇₁ ∧ kaprekarMap 9 p₇₁ = p₇₅ ∧ kaprekarMap 9 p₇₅ = p₅₁ ∧
        p₇₁ ≠ p₅₁ ∧ p₇₅ ≠ p₅₁) ∧
      (kaprekarMap 9 q₃₁ = q₇₃ ∧ kaprekarMap 9 q₇₃ = q₅₃ ∧ kaprekarMap 9 q₅₃ = q₃₁ ∧
        q₇₃ ≠ q₃₁ ∧ q₅₃ ≠ q₃₁) ∧
      projOrderTwo 9 = 3 ∧
      maxTerminalCycleLen (kaprekarDigitStep 9) = 3 ∧
      maxTerminalCycleLen (kaprekarDigitStep 9) < (9 - 1) / 2 := by
  intro w₀ p₅₁ p₇₁ p₇₅ q₃₁ q₇₃ q₅₃ sp₅₁
  have hw₀_anti : Antitone w₀.1 := antitone_digitTuple (by decide)
  have hdiff : diffCoords w₀ = p₅₁ := diffCoords_of_antitone hw₀_anti p₅₁ (by decide)
  have hs1 : kaprekarMap 9 p₅₁ = p₇₁ := kaprekarMap_row4_eq (by decide)
  have hs2 : kaprekarMap 9 p₇₁ = p₇₅ := kaprekarMap_row1_eq (by decide)
  have hs3 : kaprekarMap 9 p₇₅ = p₅₁ := kaprekarMap_row5_eq (by decide)
  have ht1 : kaprekarMap 9 q₃₁ = q₇₃ := kaprekarMap_row2_eq (by decide)
  have ht2 : kaprekarMap 9 q₇₃ = q₅₃ := kaprekarMap_row1_eq (by decide)
  have ht3 : kaprekarMap 9 q₅₃ = q₃₁ := kaprekarMap_row1_eq (by decide)
  have hne1 : p₇₁ ≠ p₅₁ := diffPair_ne_of_d1 (by decide)
  have hne2 : p₇₅ ≠ p₅₁ := diffPair_ne_of_d1 (by decide)
  have hle : 3 ≤ maxTerminalCycleLen (kaprekarDigitStep 9) := by
    refine le_maxTerminalCycleLen_of_kaprekarMap_cycle (p := p₅₁) (by decide) ?_ ?_
    · simp [Function.iterate_succ_apply', hs1, hs2, hs3]
    · intro k hk0 hk3
      match k with
      | 1 => simpa [hs1] using hne1
      | 2 => simp [Function.iterate_succ_apply', hs1, hs2, hne2]
  have hup : maxTerminalCycleLen (kaprekarDigitStep 9) ≤ 3 :=
    (lem_orderbound (by decide : Odd 9) (by decide)).trans_eq ex_orderbound_nine
  have hcmax : maxTerminalCycleLen (kaprekarDigitStep 9) = 3 := le_antisymm hup hle
  refine ⟨hdiff, by simp [sp₅₁, p₅₁], ⟨hs1, hs2, hs3, hne1, hne2⟩,
    ⟨ht1, ht2, ht3, diffPair_ne_of_d1 (by decide), diffPair_ne_of_d1 (by decide)⟩,
    ex_orderbound_nine, hcmax, by rw [hcmax]; decide⟩

/-- Projective order of `2` modulo `17` is `λ(17) = 4` (witnessed by `2^4 ≡ -1 (mod 17)`). -/
theorem ex_orderbound_seventeen : projOrderTwo 17 = 4 := by
  apply le_antisymm
  · exact projOrderTwo_le_of_pos_of_pow (by decide) (Or.inr (by decide))
  · by_contra! hlt
    have hpos := projOrderTwo_pos (by decide : Odd 17)
    have hpow := two_pow_projOrderTwo (by decide : Odd 17)
    match hm : projOrderTwo 17 with
    | 0 => omega
    | 1 | 2 | 3 => rw [hm] at hpow; revert hpow; decide
    | _ + 4 => omega

/-- Base-`17` worked example (`ex:main-examples` `B = 17`):
difference coordinates `(5, 1)` from `5100`, the explicit `4`-cycle
`(5, 1) ↦ (15, 7) ↦ (13, 3) ↦ (11, 9) ↦ (5, 1)`, `λ(17) = 4`, and
`c_max(17) = 4 < (17 - 1) / 2`. -/
theorem ex_base17 :
    let w₀ : NonconstantDigitString 17 := ⟨digitTuple 5 1 0 0, nonconstant_of_ne (by decide)⟩
    let p₅₁ : DiffPair 17 := ⟨5, 1, by decide, by decide, by decide⟩
    let p₁₅₇ : DiffPair 17 := ⟨15, 7, by decide, by decide, by decide⟩
    let p₁₃₃ : DiffPair 17 := ⟨13, 3, by decide, by decide, by decide⟩
    let p₁₁₉ : DiffPair 17 := ⟨11, 9, by decide, by decide, by decide⟩
    let sp₅₁ : StablePair 17 := ⟨p₅₁, by rw [isStablePair_iff]; decide⟩
    diffCoords w₀ = p₅₁ ∧
      (stableEquivRS 17 sp₅₁).1 = (3, 2) ∧
      kaprekarMap 17 p₅₁ = p₁₅₇ ∧
      kaprekarMap 17 p₁₅₇ = p₁₃₃ ∧
      kaprekarMap 17 p₁₃₃ = p₁₁₉ ∧
      kaprekarMap 17 p₁₁₉ = p₅₁ ∧
      p₁₅₇ ≠ p₅₁ ∧ p₁₃₃ ≠ p₅₁ ∧ p₁₁₉ ≠ p₅₁ ∧
      projOrderTwo 17 = 4 ∧
      maxTerminalCycleLen (kaprekarDigitStep 17) = 4 ∧
      maxTerminalCycleLen (kaprekarDigitStep 17) < (17 - 1) / 2 := by
  intro w₀ p₅₁ p₁₅₇ p₁₃₃ p₁₁₉ sp₅₁
  have hw₀_anti : Antitone w₀.1 := antitone_digitTuple (by decide)
  have hdiff : diffCoords w₀ = p₅₁ := diffCoords_of_antitone hw₀_anti p₅₁ (by decide)
  have hs1 : kaprekarMap 17 p₅₁ = p₁₅₇ := kaprekarMap_row2_eq (by decide)
  have hs2 : kaprekarMap 17 p₁₅₇ = p₁₃₃ := kaprekarMap_row3_eq (by decide)
  have hs3 : kaprekarMap 17 p₁₃₃ = p₁₁₉ := kaprekarMap_row1_eq (by decide)
  have hs4 : kaprekarMap 17 p₁₁₉ = p₅₁ := kaprekarMap_row5_eq (by decide)
  have hne1 : p₁₅₇ ≠ p₅₁ := diffPair_ne_of_d1 (by decide)
  have hne2 : p₁₃₃ ≠ p₅₁ := diffPair_ne_of_d1 (by decide)
  have hne3 : p₁₁₉ ≠ p₅₁ := diffPair_ne_of_d1 (by decide)
  have hle : 4 ≤ maxTerminalCycleLen (kaprekarDigitStep 17) := by
    refine le_maxTerminalCycleLen_of_kaprekarMap_cycle (p := p₅₁) (by decide) ?_ ?_
    · simp [Function.iterate_succ_apply', hs1, hs2, hs3, hs4]
    · intro k hk0 hk4
      match k with
      | 1 => simpa [hs1] using hne1
      | 2 => simp [Function.iterate_succ_apply', hs1, hs2, hne2]
      | 3 => simp [Function.iterate_succ_apply', hs1, hs2, hs3, hne3]
  have hup : maxTerminalCycleLen (kaprekarDigitStep 17) ≤ 4 :=
    (lem_orderbound (by decide : Odd 17) (by decide)).trans_eq ex_orderbound_seventeen
  have hcmax : maxTerminalCycleLen (kaprekarDigitStep 17) = 4 := le_antisymm hup hle
  refine ⟨hdiff, by simp [sp₅₁, p₅₁], hs1, hs2, hs3, hs4, hne1, hne2, hne3,
    ex_orderbound_seventeen, hcmax, by rw [hcmax]; decide⟩

/-! ### Joint non-vacuity checks for main theorems -/

/-- Joint non-vacuity check for `thm_structural` at `B = 7`: the base hypotheses `Odd 7`,
`3 < 7`, and nonemptiness of `NonconstantDigitString 7`, `StablePair 7`, and `ProjPair 7` hold
simultaneously together with all four conclusions of `thm_structural`. -/
theorem nonvacuity_thm_structural_base7 :
    ∃ (hB_odd : Odd 7) (hB3 : 3 < 7),
      Nonempty (NonconstantDigitString 7) ∧
      Nonempty (StablePair 7) ∧
      Nonempty (ProjPair 7) ∧
      (∀ {p : DiffPair 7}, IsStablePair p → IsStablePair (kaprekarMap 7 p)) ∧
      (∀ p : DiffPair 7, IsStablePair ((kaprekarMap 7)^[3] p)) ∧
      Function.Bijective (phiEquiv 7 hB_odd hB3) ∧
      Function.Semiconj (phiEquiv 7 hB_odd hB3) (kaprekarMapStable 7 hB_odd hB3)
        (doublingPair 7 hB_odd (by omega)) := by
  have hB_odd : Odd 7 := by decide
  have hB3 : 3 < 7 := by decide
  have hw : Nonempty (NonconstantDigitString 7) :=
    ⟨⟨digitTuple 3 1 0 0, nonconstant_of_ne (by decide)⟩⟩
  have hsp : StablePair 7 :=
    ⟨⟨3, 1, by decide, by decide, by decide⟩, by rw [isStablePair_iff]; decide⟩
  exact ⟨hB_odd, hB3, hw, ⟨hsp⟩, ⟨phiEquiv 7 hB_odd hB3 hsp⟩, thm_structural hB_odd hB3⟩

/-- Joint non-vacuity check for `cor_length` equality, `cor_primecriterion`, and
`thm_explicit_cycle_counts` at `B = 11`: `Odd 11`, `3 < 11`, `7 ≤ 11`, `Nat.Prime 11`,
`λ(11) = 5`, and `0 < 5` all hold jointly, yielding `c_max(11) = 5` and `N_11(5) = 2`. -/
theorem nonvacuity_cor_length_base11 :
    Odd 11 ∧ 3 < 11 ∧ 7 ≤ 11 ∧ Nat.Prime 11 ∧ projOrderTwo 11 = (11 - 1) / 2 ∧ 0 < (5 : ℕ) ∧
      maxTerminalCycleLen (kaprekarDigitStep 11) = (11 - 1) / 2 ∧
      terminalCycleCount (kaprekarDigitStep 11) (maxTerminalCycleLen (kaprekarDigitStep 11)) =
        (maxTerminalCycleLen (kaprekarDigitStep 11) - 1) / 2 ∧
      terminalCycleCount (kaprekarDigitStep 11) 5 = 2 := by
  have hB_odd : Odd 11 := by decide
  have hB3 : 3 < 11 := by decide
  have hlam : projOrderTwo 11 = (11 - 1) / 2 := ex_orderbound_eleven.trans (by decide)
  have hcmax : maxTerminalCycleLen (kaprekarDigitStep 11) = (11 - 1) / 2 :=
    (cor_length hB_odd hB3).2.mpr ⟨by decide, by decide, hlam⟩
  have hcrit := cor_primecriterion hB_odd hB3 hcmax
  have hcnt : terminalCycleCount (kaprekarDigitStep 11) 5 = 2 := by
    rw [hcmax] at hcrit; simpa using hcrit
  exact ⟨hB_odd, hB3, by decide, by decide, hlam, by decide, hcmax, hcrit, hcnt⟩

/-- Joint non-vacuity check for `cor_gt_17_two_cycles` at `B = 19`: `Odd 19`, `17 < 19`,
`λ(19) = 9`, and `2 ≤ N_19(λ(19))`. -/
theorem nonvacuity_cor_gt_17_base19 :
    Odd 19 ∧ 17 < 19 ∧ projOrderTwo 19 = 9 ∧
      2 ≤ terminalCycleCount (kaprekarDigitStep 19) (projOrderTwo 19) := by
  have hB_odd : Odd 19 := by decide
  have hB17 : 17 < 19 := by decide
  have hord : projOrderTwo 19 = 9 := by
    apply le_antisymm
    · exact projOrderTwo_le_of_pos_of_pow (by decide) (Or.inr (by decide))
    · by_contra! hlt
      have hpos := projOrderTwo_pos hB_odd
      have hpow := two_pow_projOrderTwo hB_odd
      match hm : projOrderTwo 19 with
      | 0 => omega
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rw [hm] at hpow; revert hpow; decide
      | _ + 9 => omega
  exact ⟨hB_odd, hB17, hord, cor_gt_17_two_cycles hB_odd hB17⟩

/-- Joint non-vacuity check for `cor_unique_cycle_iff` on all three unique-cycle odd bases
`B = 3, 5, 7`, the exceptional length `c_max(5) = 1`, and the non-unique composite witness
`B = 9`. -/
theorem nonvacuity_cor_unique_cycle_iff :
    (Odd 3 ∧ totalTerminalCycles (kaprekarDigitStep 3) = 1) ∧
      (Odd 5 ∧ totalTerminalCycles (kaprekarDigitStep 5) = 1 ∧
        maxTerminalCycleLen (kaprekarDigitStep 5) = 1) ∧
      (Odd 7 ∧ totalTerminalCycles (kaprekarDigitStep 7) = 1) ∧
      (Odd 9 ∧ totalTerminalCycles (kaprekarDigitStep 9) ≠ 1) := by
  refine ⟨⟨by decide, (cor_unique_cycle_iff (by decide : Odd 3)).mpr (Or.inl rfl)⟩,
    ⟨by decide, (cor_unique_cycle_iff (by decide : Odd 5)).mpr (Or.inr (Or.inl rfl)),
      maxTerminalCycleLen_base_five⟩,
    ⟨by decide, (cor_unique_cycle_iff (by decide : Odd 7)).mpr (Or.inr (Or.inr rfl))⟩,
    ⟨by decide, ?_⟩⟩
  rw [ne_eq, cor_unique_cycle_iff (by decide : Odd 9)]
  decide

end

end Papers.arxiv_2606_20439
