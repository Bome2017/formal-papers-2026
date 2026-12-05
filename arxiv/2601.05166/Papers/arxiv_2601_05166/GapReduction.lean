module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
public import Papers.arxiv_2601_05166.PermPatterns
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap Amplification Reduction from `Left PPM` to `Gap #PPM`

Implements the parameterized reduction `gapReduction` from Section 4 (`thm:gap-hard`) of Michal
Opler, "Inapproximability of Counting Permutation Patterns" (`arXiv:2601.05166`,
`main.tex` lines 470–562).

For fixed `0 < ε < 1/2` with `α = ⌈2 / ε⌉₊` and threshold `M(k) = ((α + 1) * k) ^ ⌈2α / ε⌉₊`:
* If `k = 0` or `n < M(k)`, we solve `Left PPM` exhaustively via `checkLPPMOfMask p (2 ^ n)` in
  FPT time `F(k) * poly(|enc p|)` and emit a trivial yes- or no-instance of `GapSPPM ε hε1`.
* Otherwise, we inflate the leftmost element of `π` by `increasingPerm (α * k)` and the leftmost
  element of `τ` by `layeredPerm (α * k) (n ^ α)`.
  - Yes-instances yield at least `(n ^ α) ^ (α * k) = n ^ (α^2 * k) ≥ (n') ^ ((1 - ε) * k')` copies
    (`eq:gap-yes`).
  - No-instances have no copy intersecting the initial block (Claims A & B), yielding at most
    `Nat.choose (n - 1) k' ≤ n ^ k' < (n') ^ (ε * k')` copies (`eq:gap-no`).

## Main definitions

* `checkLPPMOfMask`: bitmask-bounded exhaustive decider for `Left PPM`.
* `gapAlpha`, `gapExp`, `gapThreshold`: integer reduction parameters for fixed `0 < ε < 1/2`.
* `gapTrivialYes`, `gapTrivialNo`: constant yes- and no-instances of `GapSPPM`.
* `gapReduction`: the complete FPT gap-amplification reduction `PermPair → PermPair`.

## Main results

* `checkLPPMOfMask_two_pow_iff`: `checkLPPMOfMask p (2 ^ p.textLen) = true ↔ p ∈ LPPM`.
* `gapReduction_of_small`, `gapReduction_of_large`: branch characterizations.
* `gapReduction_patternLen_le`, `gapReduction_large_patternLen_eq`,
  `gapReduction_large_textLen_le`: parameter and text-length bounds.
* `exists_computableInO_gapReduction`: FPT time-and-space bound `F(k) * (|enc p| + 1) ^ D` with
  fixed `D` independent of `k`.
-/

public section

namespace Papers.arxiv_2601_05166

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Exhaustive bitmask decider for `Left PPM` -/

/-- Exhaustive bitmask decider for `Left PPM`: checks whether some mask `m < maskBound` selects a
left-aligned `k`-element subset of `{0, ..., n - 1}` inducing an order-isomorphic copy of `π`. -/
@[expose] def checkLPPMOfMask (p : PermPair) (maskBound : ℕ) : Bool :=
  let k := p.pattern.len
  let n := p.text.len
  if decide (k = 0) || decide (n = 0) then false
  else
    let patL := p.pattern.toList
    let txtL := p.text.toList
    (List.range maskBound).any fun m =>
      m.testBit 0 &&
      let sel := (List.range n).filter fun j => m.testBit j
      decide (sel.length = k) &&
      (List.range k).all fun i =>
        (List.range k).all fun j =>
          decide (decide (patL.getD i 0 < patL.getD j 0) =
            decide (txtL.getD (sel.getD i 0) 0 < txtL.getD (sel.getD j 0) 0))

private def incMask (l : List ℕ) : ℕ :=
  (l.map fun x => 2 ^ x).sum

private theorem two_pow_dvd_incMask {l : List ℕ} {a : ℕ} (ha : ∀ x ∈ l, a ≤ x) :
    2 ^ a ∣ incMask l := by
  induction l with
  | nil => simp [incMask]
  | cons x rest ih =>
    simp only [incMask, List.map_cons, List.sum_cons]
    refine dvd_add ?_ (ih fun y hy => ha y (List.mem_cons_of_mem x hy))
    exact Nat.pow_dvd_pow 2 (ha x List.mem_cons_self)

private theorem incMask_add_two_pow_le {l : List ℕ} {b n : ℕ}
    (hpw : l.Pairwise (· < ·)) (hbd : ∀ x ∈ l, b ≤ x ∧ x < n) (hbn : b ≤ n) :
    incMask l + 2 ^ b ≤ 2 ^ n := by
  induction l generalizing b with
  | nil => simpa [incMask] using Nat.pow_le_pow_right (by omega : 0 < 2) hbn
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    have ha := hbd a List.mem_cons_self
    have hrest := ih hpw.2 (b := a + 1)
      (fun y hy => ⟨hpw.1 y hy, (hbd y (List.mem_cons_of_mem a hy)).2⟩) (by omega)
    have hba : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha.1
    have h2a : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
    simp only [incMask, List.map_cons, List.sum_cons] at hrest ⊢
    omega

private theorem incMask_lt_two_pow {l : List ℕ} {n : ℕ}
    (hpw : l.Pairwise (· < ·)) (hbd : ∀ x ∈ l, x < n) : incMask l < 2 ^ n := by
  have h := incMask_add_two_pow_le hpw (b := 0) (fun x hx => ⟨Nat.zero_le x, hbd x hx⟩)
    (Nat.zero_le n)
  simpa using h

private theorem testBit_incMask {l : List ℕ} (hpw : l.Pairwise (· < ·)) (j : ℕ) :
    (incMask l).testBit j = decide (j ∈ l) := by
  induction l generalizing j with
  | nil => simp [incMask]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    have hdvd : 2 ^ (a + 1) ∣ incMask rest :=
      two_pow_dvd_incMask fun x hx => hpw.1 x hx
    obtain ⟨q, hq⟩ := hdvd
    have hsum : incMask (a :: rest) = 2 ^ a + 2 ^ (a + 1) * q := by
      simp only [incMask, List.map_cons, List.sum_cons]
      rw [← hq]; rfl
    rw [hsum]
    rcases lt_trichotomy j a with hlt | rfl | hgt
    · have hnot : j ∉ a :: rest := by
        simp only [List.mem_cons, not_or]
        exact ⟨by omega, fun hm => by have := hpw.1 j hm; omega⟩
      rw [decide_eq_false hnot]
      have hdiv : (2 ^ a + 2 ^ (a + 1) * q) / 2 ^ j =
          2 ^ (a - j) + 2 ^ (a + 1 - j) * q := by
        have h1 : 2 ^ a = 2 ^ j * 2 ^ (a - j) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have h2 : 2 ^ (a + 1) = 2 ^ j * 2 ^ (a + 1 - j) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [h1, h2, mul_assoc, ← mul_add, Nat.mul_div_right _ (Nat.two_pow_pos j)]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have he1 : 2 ∣ 2 ^ (a - j) := by
        rw [show a - j = (a - j - 1) + 1 by omega, Nat.pow_succ]; exact dvd_mul_left 2 _
      have he2 : 2 ∣ 2 ^ (a + 1 - j) * q := by
        rw [show a + 1 - j = (a - j) + 1 by omega, Nat.pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) q
      obtain ⟨k1, hk1⟩ := he1
      obtain ⟨k2, hk2⟩ := he2
      have hmod : (2 ^ (a - j) + 2 ^ (a + 1 - j) * q) % 2 = 0 := by rw [hk1, hk2]; omega
      simp [hmod]
    · rw [decide_eq_true List.mem_cons_self]
      have hdiv : (2 ^ j + 2 ^ (j + 1) * q) / 2 ^ j = 1 + 2 * q := by
        have h2 : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
        rw [h2, mul_assoc, show 2 ^ j + 2 ^ j * (2 * q) = 2 ^ j * (1 + 2 * q) by ring,
          Nat.mul_div_right _ (Nat.two_pow_pos j)]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have hmod : (1 + 2 * q) % 2 = 1 := by omega
      simp [hmod]
    · have hmem : (j ∈ a :: rest) ↔ (j ∈ rest) := by
        simp only [List.mem_cons, show j ≠ a by omega, false_or]
      rw [decide_eq_decide.mpr hmem, ← ih hpw.2 j, hq]
      have hdiv : (2 ^ a + 2 ^ (a + 1) * q) / 2 ^ j = (2 ^ (a + 1) * q) / 2 ^ j := by
        have hstep : (2 ^ a + 2 ^ (a + 1) * q) / 2 ^ (a + 1) = q := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (a + 1))]
          have hlt2 : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
          rw [Nat.div_eq_of_lt hlt2, Nat.zero_add]
        have hdecomp : 2 ^ j = 2 ^ (a + 1) * 2 ^ (j - (a + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hdecomp, ← Nat.div_div_eq_div_mul, hstep, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_right q (Nat.two_pow_pos (a + 1))]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]

private theorem pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exfalso; exact List.not_mem_nil ((hmem b).mpr List.mem_cons_self)
  | cons a r₁ ih =>
    cases l₂ with
    | nil => exfalso; exact List.not_mem_nil ((hmem a).mp List.mem_cons_self)
    | cons b r₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: r₂ := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: r₁ := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have := h₂.1 a ha'; have := h₁.1 b hb'; omega
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x => ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxr
        have hne : x ≠ a := by have := h₁.1 x hxr; omega
        exact (hx.mp (Or.inr hxr)).resolve_left hne
      · intro hxr
        have hne : x ≠ a := by have := h₂.1 x hxr; omega
        exact (hx.mpr (Or.inr hxr)).resolve_left hne

/-- `checkLPPMOfMask p (2 ^ p.textLen)` decides `LPPM` exactly. -/
theorem checkLPPMOfMask_two_pow_iff (p : PermPair) :
    checkLPPMOfMask p (2 ^ p.textLen) = true ↔ p ∈ LPPM := by
  unfold checkLPPMOfMask
  change (if decide (p.pattern.len = 0) || decide (p.text.len = 0) then false else _) = true ↔
    HasLeftAlignedCopy p.pattern.perm p.text.perm
  by_cases hzero : p.pattern.len = 0 ∨ p.text.len = 0
  · have hb : (decide (p.pattern.len = 0) || decide (p.text.len = 0)) = true := by
      rcases hzero with h | h <;> simp [h]
    simp only [hb, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨_, hk, hn, _⟩
    omega
  · push Not at hzero
    have hk : 0 < p.pattern.len := Nat.pos_of_ne_zero hzero.1
    have hn : 0 < p.text.len := Nat.pos_of_ne_zero hzero.2
    have hb : (decide (p.pattern.len = 0) || decide (p.text.len = 0)) = false := by
      simp [hzero.1, hzero.2]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨m, _, hm0, hlen, hord⟩
      set sel := (List.range p.text.len).filter fun j => m.testBit j
      have hpw : sel.Pairwise (· < ·) := List.pairwise_lt_range.filter _
      have hsel_lt : ∀ i (hi : i < sel.length), sel[i] < p.text.len := fun i hi => by
        have hm := List.getElem_mem hi
        exact List.mem_range.mp (List.mem_filter.mp hm).1
      have hsel_mono : ∀ i j (hi : i < sel.length) (hj : j < sel.length), i < j →
          sel[i] < sel[j] := fun i j hi hj hij =>
        (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
      have hsel0 : sel[0]'(by omega) = 0 := by
        have h0mem : 0 ∈ sel := List.mem_filter.mpr ⟨List.mem_range.mpr hn, hm0⟩
        obtain ⟨idx, hidx, hidx0⟩ := List.getElem_of_mem h0mem
        by_cases hz : idx = 0
        · subst hz; exact hidx0
        · have hlt := hsel_mono 0 idx (by omega) hidx (Nat.pos_of_ne_zero hz)
          omega
      refine ⟨{
        toFun := fun i => ⟨sel[i.val]'(by omega), hsel_lt i.val (by omega)⟩
        strictMono := fun i j hij => hsel_mono i.val j.val (by omega) (by omega) hij
        preservesOrder := fun i j => by
          have ho := hord i.val i.isLt j.val j.isLt
          have hpi : p.pattern.toList.getD i.val 0 = (p.pattern.perm i).val := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [FinPerm.length_toList]; exact i.isLt),
              Option.getD_some, FinPerm.getElem_toList]
          have hpj : p.pattern.toList.getD j.val 0 = (p.pattern.perm j).val := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [FinPerm.length_toList]; exact j.isLt),
              Option.getD_some, FinPerm.getElem_toList]
          have hsi : sel.getD i.val 0 = sel[i.val]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hsj : sel.getD j.val 0 = sel[j.val]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hti : p.text.toList.getD (sel.getD i.val 0) 0 =
              (p.text.perm ⟨sel[i.val]'(by omega), hsel_lt i.val (by omega)⟩).val := by
            rw [hsi, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem
                (by rw [FinPerm.length_toList]; exact hsel_lt i.val (by omega)),
              Option.getD_some, FinPerm.getElem_toList]
          have htj : p.text.toList.getD (sel.getD j.val 0) 0 =
              (p.text.perm ⟨sel[j.val]'(by omega), hsel_lt j.val (by omega)⟩).val := by
            rw [hsj, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem
                (by rw [FinPerm.length_toList]; exact hsel_lt j.val (by omega)),
              Option.getD_some, FinPerm.getElem_toList]
          rw [hpi, hpj, hti, htj] at ho
          simpa [decide_eq_decide] using ho }, hk, hn, Fin.ext hsel0⟩
    · rintro ⟨e, _, _, h0⟩
      let l : List ℕ := List.ofFn fun i : Fin p.pattern.len => (e.toFun i).val
      have hl_pw : l.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [l, List.length_ofFn] at hi hj
        simp only [l, List.getElem_ofFn]
        exact e.strictMono (show (⟨i, hi⟩ : Fin p.pattern.len) < ⟨j, hj⟩ from hij)
      have hl_bd : ∀ x ∈ l, x < p.text.len := by
        intro x hx
        simp only [l, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact (e.toFun i).isLt
      let m := incMask l
      have hm_lt : m < 2 ^ p.text.len := incMask_lt_two_pow hl_pw hl_bd
      have h0mem : 0 ∈ l := by
        simp only [l, List.mem_ofFn]
        exact ⟨⟨0, hk⟩, congrArg Fin.val h0⟩
      have hm0 : m.testBit 0 = true := by
        rw [testBit_incMask hl_pw, decide_eq_true h0mem]
      have hsel_eq : (List.range p.text.len).filter (fun j => m.testBit j) = l := by
        refine pairwise_lt_eq_of_mem_iff (List.pairwise_lt_range.filter _) hl_pw fun j => ?_
        simp only [List.mem_filter, List.mem_range, m, testBit_incMask hl_pw, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hl_bd j h, h⟩⟩
      refine ⟨m, hm_lt, hm0, by rw [hsel_eq]; simp [l], fun i hi j hj => ?_⟩
      rw [hsel_eq]
      have hpi : p.pattern.toList.getD i 0 = (p.pattern.perm ⟨i, hi⟩).val := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [FinPerm.length_toList]; exact hi),
          Option.getD_some, FinPerm.getElem_toList]
      have hpj : p.pattern.toList.getD j 0 = (p.pattern.perm ⟨j, hj⟩).val := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [FinPerm.length_toList]; exact hj),
          Option.getD_some, FinPerm.getElem_toList]
      have hsi : l.getD i 0 = (e.toFun ⟨i, hi⟩).val := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [l, hi]), Option.getD_some]
        simp [l]
      have hsj : l.getD j 0 = (e.toFun ⟨j, hj⟩).val := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [l, hj]), Option.getD_some]
        simp [l]
      have hti : p.text.toList.getD (l.getD i 0) 0 = (p.text.perm (e.toFun ⟨i, hi⟩)).val := by
        rw [hsi, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [FinPerm.length_toList]; exact (e.toFun ⟨i, hi⟩).isLt),
          Option.getD_some, FinPerm.getElem_toList]
      have htj : p.text.toList.getD (l.getD j 0) 0 = (p.text.perm (e.toFun ⟨j, hj⟩)).val := by
        rw [hsj, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [FinPerm.length_toList]; exact (e.toFun ⟨j, hj⟩).isLt),
          Option.getD_some, FinPerm.getElem_toList]
      rw [hpi, hpj, hti, htj]
      exact decide_eq_decide.mpr (e.preservesOrder ⟨i, hi⟩ ⟨j, hj⟩)

/-! ### Parameters, trivial instances, and the `gapReduction` map -/

/-- Inflation factor `α = ⌈2 / ε⌉₊` (`main.tex` line 476). -/
noncomputable def gapAlpha (ε : ℝ) : ℕ := ⌈2 / ε⌉₊

/-- Integer threshold exponent `⌈2α / ε⌉₊` (`main.tex` line 508). -/
noncomputable def gapExp (ε : ℝ) : ℕ := ⌈2 * (gapAlpha ε : ℝ) / ε⌉₊

/-- Small-text threshold `M(k) = ((α + 1) * k) ^ gapExp ε` (`main.tex` line 508). -/
noncomputable def gapThreshold (ε : ℝ) (k : ℕ) : ℕ :=
  ((gapAlpha ε + 1) * k) ^ gapExp ε

/-- For `0 < ε < 1/2`, the inflation factor satisfies `5 ≤ gapAlpha ε`. -/
theorem gapAlpha_ge_five {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : 5 ≤ gapAlpha ε := by
  have h4 : (4 : ℝ) < 2 / ε := by
    rw [lt_div_iff₀ hε0]; linarith
  have hceil : (4 : ℝ) < (gapAlpha ε : ℝ) := h4.trans_le (Nat.le_ceil _)
  have hnat : 4 < gapAlpha ε := by exact_mod_cast hceil
  omega

/-- By definition of ceiling, `2 / ε ≤ gapAlpha ε`. -/
theorem gapAlpha_le_inv_mul (ε : ℝ) : 2 / ε ≤ (gapAlpha ε : ℝ) :=
  Nat.le_ceil _

/-- For `0 < ε < 1/2`, the threshold exponent satisfies `1 ≤ gapExp ε`. -/
theorem gapExp_ge_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : 1 ≤ gapExp ε := by
  have hα : (1 : ℝ) ≤ (gapAlpha ε : ℝ) := by
    exact_mod_cast (show 1 ≤ gapAlpha ε by have := gapAlpha_ge_five hε0 hε1; omega)
  have hpos : (0 : ℝ) < 2 * (gapAlpha ε : ℝ) / ε := by positivity
  have hceil : (0 : ℝ) < (gapExp ε : ℝ) := hpos.trans_le (Nat.le_ceil _)
  have hnat : 0 < gapExp ε := by exact_mod_cast hceil
  omega

/-- For `0 < ε < 1/2` and `1 ≤ k`, the small-text threshold satisfies `2 ≤ gapThreshold ε k`. -/
theorem gapThreshold_ge_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ gapThreshold ε k := by
  have hα := gapAlpha_ge_five hε0 hε1
  have hE := gapExp_ge_one hε0 hε1
  have hbase : 2 ≤ (gapAlpha ε + 1) * k := by nlinarith
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ gapExp ε := Nat.pow_le_pow_right (by omega) hE
    _ ≤ ((gapAlpha ε + 1) * k) ^ gapExp ε := Nat.pow_le_pow_left hbase _

/-- Trivial yes-instance `(1, 12)` of `GapSPPM` (`n = 2`, `k = 1`, `# = 2`). -/
def gapTrivialYes : PermPair := ⟨increasingPerm 1, increasingPerm 2⟩

/-- Trivial no-instance `(12, 21)` of `GapSPPM` (`n = 2`, `k = 2`, `# = 0`). -/
def gapTrivialNo : PermPair := ⟨increasingPerm 2, decreasingPerm 2⟩

/-- The trivial yes-instance `(1, 12)` has exactly `2` pattern copies. -/
theorem patternCountPair_gapTrivialYes : patternCountPair gapTrivialYes = 2 := by
  classical
  unfold gapTrivialYes
  rw [patternCountPair_eq, patternCount_eq_card]
  let toFin : PatternEmbedding (increasingPerm 1).perm (increasingPerm 2).perm ≃ Fin 2 :=
    { toFun := fun e => ⟨(e.toFun ⟨0, by simp⟩).val, by
        simpa [increasingPerm_len] using (e.toFun ⟨0, by simp⟩).isLt⟩
      invFun := fun b =>
        { toFun := fun _ => ⟨b.val, by simp [increasingPerm_len]; omega⟩
          strictMono := fun i j hij => by
            have hi := i.isLt; have hj := j.isLt
            simp only [increasingPerm_len] at hi hj
            have : i.val < j.val := hij; omega
          preservesOrder := fun i j => by
            have hi := i.isLt; have hj := j.isLt
            simp only [increasingPerm_len] at hi hj
            have heq : i = j := Fin.ext (by omega)
            subst heq; simp }
      left_inv := fun e => by
        ext i
        have hi := i.isLt; simp only [increasingPerm_len] at hi
        have hi0 : i = ⟨0, by simp⟩ := Fin.ext (by dsimp; omega)
        subst hi0; rfl
      right_inv := fun b => Fin.ext rfl }
  simpa using Fintype.card_congr toFin

/-- The trivial no-instance `(12, 21)` has `0` pattern copies. -/
theorem patternCountPair_gapTrivialNo : patternCountPair gapTrivialNo = 0 := by
  classical
  unfold gapTrivialNo
  rw [patternCountPair_eq, patternCount_eq_card, Fintype.card_eq_zero_iff]
  refine ⟨fun e => ?_⟩
  have hlt : (⟨0, by simp⟩ : Fin (increasingPerm 2).len) < ⟨1, by simp⟩ :=
    Fin.lt_def.mpr (by simp)
  have hmono := e.strictMono hlt
  have hord := (e.preservesOrder ⟨0, by simp⟩ ⟨1, by simp⟩).mp (by
    rw [Fin.lt_def, increasingPerm_apply, increasingPerm_apply]; simp)
  rw [Fin.lt_def, decreasingPerm_apply, decreasingPerm_apply] at hord
  have h1 : (e.toFun ⟨0, by simp⟩).val < (e.toFun ⟨1, by simp⟩).val := hmono
  have h2 := (e.toFun ⟨1, by simp⟩).isLt
  simp only [decreasingPerm_len] at h2
  omega

/-- `gapTrivialYes` belongs to the yes-set of `GapSPPM ε hε1` for `0 < ε < 1/2`. -/
theorem gapTrivialYes_mem_yes {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    gapTrivialYes ∈ (GapSPPM ε hε1).yes := by
  rw [mem_GapSPPM_yes]
  refine ⟨by simp [gapTrivialYes], by simp [gapTrivialYes], ?_⟩
  rw [patternCountPair_gapTrivialYes]
  simp only [gapTrivialYes, increasingPerm_len, Nat.cast_ofNat, Nat.cast_one, mul_one]
  calc (2 : ℝ) ^ (1 - ε)
      ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 := Real.rpow_one 2

/-- `gapTrivialNo` belongs to the no-set of `GapSPPM ε hε1` for `ε < 1/2`. -/
theorem gapTrivialNo_mem_no {ε : ℝ} (hε1 : ε < 1 / 2) :
    gapTrivialNo ∈ (GapSPPM ε hε1).no := by
  rw [mem_GapSPPM_no]
  refine ⟨by simp [gapTrivialNo], by simp [gapTrivialNo], ?_⟩
  rw [patternCountPair_gapTrivialNo]
  simp only [Nat.cast_zero]
  positivity

/-- The trivial yes-instance `(1, 12)` belongs to `LPPM`. -/
theorem gapTrivialYes_mem_LPPM : gapTrivialYes ∈ LPPM := by
  unfold gapTrivialYes
  refine ⟨⟨fun _ => ⟨0, by simp⟩, fun i j hij => by
    have hi := i.isLt; have hj := j.isLt
    simp only [increasingPerm_len] at hi hj
    have : i.val < j.val := hij; omega, fun i j => by
    have hi := i.isLt; have hj := j.isLt
    simp only [increasingPerm_len] at hi hj
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp⟩, by simp, by simp, rfl⟩

/-- The Section 4 gap-amplification reduction from `Left PPM` to `Gap #PPM` (`main.tex`
lines 475–514). -/
noncomputable def gapReduction (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (p : PermPair) : PermPair :=
  let α := gapAlpha ε
  let M := gapThreshold ε p.pattern.len
  if hsmall : p.pattern.len = 0 ∨ p.text.len < M then
    if checkLPPMOfMask p (2 ^ p.text.len) then gapTrivialYes else gapTrivialNo
  else
    have hk : 0 < p.pattern.len := by omega
    have hM2 : 2 ≤ M := gapThreshold_ge_two hε0 hε1 hk
    have hn : 0 < p.text.len := by omega
    have hα : 5 ≤ α := gapAlpha_ge_five hε0 hε1
    have hαk : 0 < α * p.pattern.len := by nlinarith
    have hna : 0 < p.text.len ^ α := Nat.pow_pos hn
    ⟨inflateLeftmost p.pattern (increasingPerm (α * p.pattern.len)) hk
        (by rw [increasingPerm_len]; exact hαk),
     inflateLeftmost p.text (layeredPerm (α * p.pattern.len) (p.text.len ^ α)) hn
        (by rw [layeredPerm_len]; exact Nat.mul_pos hαk hna)⟩

/-! ### Branch unfolding, size bounds, and `ineq:k-and-n` -/

/-- Unfolding `gapReduction` on small instances (`k = 0` or `n < gapThreshold ε k`). -/
theorem gapReduction_of_small {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hsmall : p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len) :
    gapReduction ε hε0 hε1 p =
      if checkLPPMOfMask p (2 ^ p.text.len) then gapTrivialYes else gapTrivialNo := by
  unfold gapReduction
  simp only [hsmall, ↓reduceDIte]

/-- Unfolding `gapReduction` on large instances (`k ≥ 1` and `n ≥ gapThreshold ε k`). -/
theorem gapReduction_of_large {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hlarge : ¬(p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len))
    (hk : 0 < p.pattern.len) (hn : 0 < p.text.len)
    (hαk : 0 < (increasingPerm (gapAlpha ε * p.pattern.len)).len)
    (hlay : 0 < (layeredPerm (gapAlpha ε * p.pattern.len) (p.text.len ^ gapAlpha ε)).len) :
    gapReduction ε hε0 hε1 p =
      ⟨inflateLeftmost p.pattern (increasingPerm (gapAlpha ε * p.pattern.len)) hk hαk,
       inflateLeftmost p.text
         (layeredPerm (gapAlpha ε * p.pattern.len) (p.text.len ^ gapAlpha ε)) hn hlay⟩ := by
  unfold gapReduction
  simp only [hlarge, ↓reduceDIte]

/-- Output pattern and text lengths of `gapReduction` on small instances. -/
theorem gapReduction_small_sizes {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hsmall : p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len) :
    (gapReduction ε hε0 hε1 p).patternLen ≤ 2 ∧ (gapReduction ε hε0 hε1 p).textLen = 2 := by
  unfold gapReduction
  simp only [hsmall, ↓reduceDIte]
  split_ifs <;> simp [gapTrivialYes, gapTrivialNo]

/-- Exact output pattern length `k' = (α + 1) * k - 1` on large instances. -/
theorem gapReduction_large_patternLen_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hlarge : ¬(p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len)) :
    (gapReduction ε hε0 hε1 p).patternLen =
      (gapAlpha ε + 1) * p.patternLen - 1 := by
  rw [PermPair.patternLen_eq_len, PermPair.patternLen_eq_len]
  unfold gapReduction
  simp only [hlarge, ↓reduceDIte, inflateLeftmost_len, increasingPerm_len]
  have hk : 1 ≤ p.pattern.len := by omega
  have : gapAlpha ε * p.pattern.len + (p.pattern.len - 1) =
      (gapAlpha ε + 1) * p.pattern.len - 1 := by
    rw [Nat.add_mul, one_mul]; omega
  exact this

/-- Exact output text length `n' = α * k * n ^ α + (n - 1)` on large instances. -/
theorem gapReduction_large_textLen_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hlarge : ¬(p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len)) :
    (gapReduction ε hε0 hε1 p).textLen =
      gapAlpha ε * p.patternLen * p.textLen ^ gapAlpha ε + (p.textLen - 1) := by
  rw [PermPair.textLen_eq_len, PermPair.patternLen_eq_len, PermPair.textLen_eq_len]
  unfold gapReduction
  simp only [hlarge, ↓reduceDIte, inflateLeftmost_len, layeredPerm_len]

/-- Linear parameter bound `(gapReduction p).patternLen ≤ (α + 1) * k + 2`. -/
theorem gapReduction_patternLen_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (p : PermPair) :
    (gapReduction ε hε0 hε1 p).patternLen ≤ (gapAlpha ε + 1) * p.patternLen + 2 := by
  by_cases hsmall : p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len
  · have h := (gapReduction_small_sizes hε0 hε1 hsmall).1
    omega
  · rw [gapReduction_large_patternLen_eq hε0 hε1 hsmall]
    omega

/-- Lower and upper text-length bounds (`ineq:k-and-n`, `main.tex` line 519) on large instances. -/
theorem gap_ineq_k_and_n {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {p : PermPair}
    (hlarge : ¬(p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len)) :
    let α := gapAlpha ε
    let k := p.pattern.len
    let n := p.text.len
    let n' := (gapReduction ε hε0 hε1 p).textLen
    n ^ α ≤ n' ∧
    n' ≤ (α + 1) * k * n ^ α ∧
    n' ≤ n ^ (α + 1) ∧
    (n' : ℝ) ≤ (n : ℝ) ^ (ε / (2 * (α : ℝ))) * (n : ℝ) ^ α := by
  dsimp only
  set α := gapAlpha ε
  set k := p.pattern.len
  set n := p.text.len
  set n' := (gapReduction ε hε0 hε1 p).textLen
  have hk : 1 ≤ k := by omega
  have hα : 5 ≤ α := gapAlpha_ge_five hε0 hε1
  have hE : 1 ≤ gapExp ε := gapExp_ge_one hε0 hε1
  have hM : ((α + 1) * k) ^ gapExp ε ≤ n := by
    change gapThreshold ε k ≤ n; omega
  have hn2 : 2 ≤ n := (gapThreshold_ge_two hε0 hε1 hk).trans hM
  have hn'_eq : n' = α * k * n ^ α + (n - 1) := gapReduction_large_textLen_eq hε0 hε1 hlarge
  have hlow : n ^ α ≤ n' := by
    rw [hn'_eq]
    have h1 : 1 * n ^ α ≤ α * k * n ^ α := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hna_ge_n : n ≤ n ^ α := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ α := Nat.pow_le_pow_right (by omega) (by omega)
  have hup1 : n' ≤ (α + 1) * k * n ^ α := by
    rw [hn'_eq]
    have h1 : n - 1 ≤ k * n ^ α := by
      have : n ^ α ≤ k * n ^ α := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h2 : (α + 1) * k * n ^ α = α * k * n ^ α + k * n ^ α := by ring
    omega
  have hbase_le_n : (α + 1) * k ≤ n := by
    calc (α + 1) * k = ((α + 1) * k) ^ 1 := (pow_one _).symm
      _ ≤ ((α + 1) * k) ^ gapExp ε := Nat.pow_le_pow_right (by nlinarith) hE
      _ ≤ n := hM
  have hup2 : n' ≤ n ^ (α + 1) := by
    calc n' ≤ (α + 1) * k * n ^ α := hup1
      _ ≤ n * n ^ α := Nat.mul_le_mul_right _ hbase_le_n
      _ = n ^ (α + 1) := by rw [pow_succ']
  have hup_real : (n' : ℝ) ≤ (n : ℝ) ^ (ε / (2 * (α : ℝ))) * (n : ℝ) ^ α := by
    have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (show 0 < α by omega)
    have hbase_ge1 : (1 : ℝ) ≤ (((α + 1) * k : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (α + 1) * k by nlinarith)
    have hE_ge : 2 * (α : ℝ) / ε ≤ (gapExp ε : ℝ) := Nat.le_ceil _
    have hprod_ge1 : (1 : ℝ) ≤ (gapExp ε : ℝ) * (ε / (2 * (α : ℝ))) := by
      have h1 : (2 * (α : ℝ) / ε) * (ε / (2 * (α : ℝ))) = 1 := by field_simp
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hE_ge (by positivity)
    have hpow_le : (((α + 1) * k : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / (2 * (α : ℝ))) := by
      calc (((α + 1) * k : ℕ) : ℝ)
          = (((α + 1) * k : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (((α + 1) * k : ℕ) : ℝ) ^ ((gapExp ε : ℝ) * (ε / (2 * (α : ℝ)))) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hprod_ge1
        _ = ((((α + 1) * k : ℕ) : ℝ) ^ (gapExp ε : ℝ)) ^ (ε / (2 * (α : ℝ))) :=
            Real.rpow_mul (by positivity) _ _
        _ = (((((α + 1) * k) ^ gapExp ε : ℕ) : ℝ)) ^ (ε / (2 * (α : ℝ))) := by
            rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (n : ℝ) ^ (ε / (2 * (α : ℝ))) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM) (by positivity)
    calc (n' : ℝ)
        ≤ (((α + 1) * k * n ^ α : ℕ) : ℝ) := by exact_mod_cast hup1
      _ = (((α + 1) * k : ℕ) : ℝ) * (n : ℝ) ^ α := by push_cast; ring
      _ ≤ (n : ℝ) ^ (ε / (2 * (α : ℝ))) * (n : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
  exact ⟨hlow, hup1, hup2, hup_real⟩


/-! ### FPT time-and-space computability of `gapReduction` -/

private theorem computableInPolyTime_listGetD_gap {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {idx : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) (d x)) encIn encA := by
  have h := ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.getElem? hl hidx) hd
  simpa only [List.getD_eq_getElem?_getD] using h

private theorem computableInPolyTime_unary_pow_const (a : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ a) encUnary encUnary := by
  induction a with
  | zero => exact (ComputableInPolyTime.const 1).of_enc_eq fun _ => rfl
  | succ a ih =>
    exact (ComputableInPolyTime.unary_mul.comp (ih.prod ComputableInPolyTime.id')).of_enc_eq
      fun n => by simp [pow_succ]

private theorem computableInPolyTime_binary_pow_const (a : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n ^ a) encNat encNat := by
  induction a with
  | zero => exact (ComputableInPolyTime.const 1).of_enc_eq fun _ => rfl
  | succ a ih =>
    exact (ComputableInPolyTime.binary_mul.comp (ih.prod ComputableInPolyTime.id')).of_enc_eq
      fun n => by simp [pow_succ]

private theorem computableInPolyTime_checkLPPMOfMask :
    ComputableInPolyTime (fun q : PermPair × ℕ => checkLPPMOfMask q.1 q.2)
      (encPair encPermPair encUnary) encBool := by
  let encQ := encPair encPermPair encUnary
  have hp : ComputableInPolyTime (fun q : PermPair × ℕ => q.1) encQ encPermPair :=
    ComputableInPolyTime.fst _ _
  have hmb : ComputableInPolyTime (fun q : PermPair × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hk : ComputableInPolyTime (fun q : PermPair × ℕ => q.1.pattern.len) encQ encUnary :=
    (computableInPolyTime_finPerm_len_unary.comp computableInPolyTime_permPair_pattern).comp hp
  have hn : ComputableInPolyTime (fun q : PermPair × ℕ => q.1.text.len) encQ encUnary :=
    (computableInPolyTime_finPerm_len_unary.comp computableInPolyTime_permPair_text).comp hp
  have hpatL : ComputableInPolyTime (fun q : PermPair × ℕ => q.1.pattern.toList)
      encQ (encList encNat) :=
    (computableInPolyTime_finPerm_toList.comp computableInPolyTime_permPair_pattern).comp hp
  have htxtL : ComputableInPolyTime (fun q : PermPair × ℕ => q.1.text.toList)
      encQ (encList encNat) :=
    (computableInPolyTime_finPerm_toList.comp computableInPolyTime_permPair_text).comp hp
  have hzero := ComputableInPolyTime.bool_or'
    (hk.decide_eq' (ComputableInPolyTime.const 0))
    (hn.decide_eq' (ComputableInPolyTime.const 0))
  have hany : ComputableInPolyTime
      (fun q : PermPair × ℕ =>
        (List.range q.2).any fun m =>
          m.testBit 0 &&
          let sel := (List.range q.1.text.len).filter fun j => m.testBit j
          decide (sel.length = q.1.pattern.len) &&
          (List.range q.1.pattern.len).all fun i =>
            (List.range q.1.pattern.len).all fun j =>
              decide (decide (q.1.pattern.toList.getD i 0 < q.1.pattern.toList.getD j 0) =
                decide (q.1.text.toList.getD (sel.getD i 0) 0 <
                  q.1.text.toList.getD (sel.getD j 0) 0)))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hmb) ?_
    let encR := encPair encQ encUnary
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hm := ComputableInPolyTime.snd encQ encUnary
    have hm0 := ComputableInPolyTime.unary_testBit' hm (ComputableInPolyTime.const 0)
    have hsel : ComputableInPolyTime
        (fun r : (PermPair × ℕ) × ℕ => (List.range r.1.1.text.len).filter fun j => r.2.testBit j)
        encR (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (hn.comp hr1)) ?_
      exact ComputableInPolyTime.unary_testBit'
        (hm.comp (ComputableInPolyTime.fst encR encUnary))
        (ComputableInPolyTime.snd encR encUnary)
    have hlen_eq := ((ComputableInPolyTime.length_list encUnary).comp hsel).decide_eq'
      (hk.comp hr1)
    have hall : ComputableInPolyTime
        (fun r : (PermPair × ℕ) × ℕ =>
          let sel := (List.range r.1.1.text.len).filter fun j => r.2.testBit j
          (List.range r.1.1.pattern.len).all fun i =>
            (List.range r.1.1.pattern.len).all fun j =>
              decide (decide (r.1.1.pattern.toList.getD i 0 < r.1.1.pattern.toList.getD j 0) =
                decide (r.1.1.text.toList.getD (sel.getD i 0) 0 <
                  r.1.1.text.toList.getD (sel.getD j 0) 0)))
        encR encBool := by
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.range.comp (hk.comp hr1)) ?_
      let encS := encPair encR encUnary
      have hs1 := ComputableInPolyTime.fst encR encUnary
      have hi := ComputableInPolyTime.snd encR encUnary
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.range.comp ((hk.comp hr1).comp hs1)) ?_
      have ht1 := ComputableInPolyTime.fst encS encUnary
      have hj := ComputableInPolyTime.snd encS encUnary
      have hi' := hi.comp ht1
      have hr' := hs1.comp ht1
      have hq' := hr1.comp hr'
      have hpi := computableInPolyTime_listGetD_gap (hpatL.comp hq') hi'
        (ComputableInPolyTime.const 0)
      have hpj := computableInPolyTime_listGetD_gap (hpatL.comp hq') hj
        (ComputableInPolyTime.const 0)
      have hsi := computableInPolyTime_listGetD_gap (hsel.comp hr') hi'
        (ComputableInPolyTime.const 0)
      have hsj := computableInPolyTime_listGetD_gap (hsel.comp hr') hj
        (ComputableInPolyTime.const 0)
      have hti := computableInPolyTime_listGetD_gap (htxtL.comp hq') hsi
        (ComputableInPolyTime.const 0)
      have htj := computableInPolyTime_listGetD_gap (htxtL.comp hq') hsj
        (ComputableInPolyTime.const 0)
      exact (ComputableInPolyTime.binary_lt' hpi hpj).decide_eq'
        (ComputableInPolyTime.binary_lt' hti htj)
    exact ComputableInPolyTime.bool_and' hm0 (ComputableInPolyTime.bool_and' hlen_eq hall)
  exact (ComputableInPolyTime.ite hzero (ComputableInPolyTime.const false) hany).of_enc_eq
    fun _ => rfl

/-- **FPT time-and-space bound for `gapReduction`**: for every fixed `0 < ε < 1/2`,
`gapReduction ε hε0 hε1` is computable in time and space `F(k) * (|enc p| + 1) ^ D` for a
constant `D` independent of `k`. -/
theorem exists_computableInO_gapReduction (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ (F : ℕ → ℕ) (D : ℕ),
      ComputableInO (gapReduction ε hε0 hε1) encPermPair encPermPair
        (fun p => F p.patternLen * ((encPermPair p).length + 1) ^ D)
        (fun p => F p.patternLen * ((encPermPair p).length + 1) ^ D) := by
  let α := gapAlpha ε
  let E_exp := gapExp ε
  have hk_u : ComputableInPolyTime (fun p : PermPair => p.pattern.len) encPermPair encUnary :=
    computableInPolyTime_finPerm_len_unary.comp computableInPolyTime_permPair_pattern
  have hn_u : ComputableInPolyTime (fun p : PermPair => p.text.len) encPermPair encUnary :=
    computableInPolyTime_finPerm_len_unary.comp computableInPolyTime_permPair_text
  have hk_b : ComputableInPolyTime (fun p : PermPair => p.pattern.len) encPermPair encNat :=
    ComputableInPolyTime.unary_to_binary.comp hk_u
  have hn_b : ComputableInPolyTime (fun p : PermPair => p.text.len) encPermPair encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hM_b : ComputableInPolyTime (fun p : PermPair => gapThreshold ε p.pattern.len)
      encPermPair encNat := by
    have hmul := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const (α + 1)).prod hk_b)
    exact ((computableInPolyTime_binary_pow_const E_exp).comp hmul).of_enc_eq fun _ => rfl
  have hsmall_b : ComputableInPolyTime
      (fun p : PermPair =>
        decide (p.pattern.len = 0) || decide (p.text.len < gapThreshold ε p.pattern.len))
      encPermPair encBool :=
    ComputableInPolyTime.bool_or'
      (hk_u.decide_eq' (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.binary_lt' hn_b hM_b)
  have hν : ComputableInPolyTime
      (fun p : PermPair =>
        if !decide (p.pattern.len = 0) && decide (p.text.len < gapThreshold ε p.pattern.len)
        then p.text.len else 0)
      encPermPair encUnary :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp (hk_u.decide_eq' (ComputableInPolyTime.const 0)))
        (ComputableInPolyTime.binary_lt' hn_b hM_b))
      hn_u (ComputableInPolyTime.const 0)
  have hpatL : ComputableInPolyTime (fun p : PermPair => p.pattern.toList)
      encPermPair (encList encNat) :=
    computableInPolyTime_finPerm_toList.comp computableInPolyTime_permPair_pattern
  have htxtL : ComputableInPolyTime (fun p : PermPair => p.text.toList)
      encPermPair (encList encNat) :=
    computableInPolyTime_finPerm_toList.comp computableInPolyTime_permPair_text
  -- Build the combined `(p, maskBound) ↦ ((gapReduction ...).pattern.toList, .text.toList)`
  -- polynomial-time map.
  have hbody_poly : ComputableInPolyTime
      (fun q : PermPair × ℕ =>
        if decide (q.1.pattern.len = 0) ||
            decide (q.1.text.len < gapThreshold ε q.1.pattern.len) then
          if checkLPPMOfMask q.1 q.2 then
            (gapTrivialYes.pattern.toList, gapTrivialYes.text.toList)
          else
            (gapTrivialNo.pattern.toList, gapTrivialNo.text.toList)
        else
          let αk := α * q.1.pattern.len
          let b := q.1.text.len ^ α
          (inflateLeftmostList q.1.pattern.toList ((List.range αk).map fun i => i),
           inflateLeftmostList q.1.text.toList
             ((List.range (αk * b)).map fun i => (i / b) * b + (b - 1 - i % b))))
      (encPair encPermPair encUnary) (encPair (encList encNat) (encList encNat)) := by
    let encQ := encPair encPermPair encUnary
    have hp := ComputableInPolyTime.fst encPermPair encUnary
    have hsm_q := hsmall_b.comp hp
    have hsmall_branch : ComputableInPolyTime
        (fun q : PermPair × ℕ =>
          if checkLPPMOfMask q.1 q.2 then
            (gapTrivialYes.pattern.toList, gapTrivialYes.text.toList)
          else
            (gapTrivialNo.pattern.toList, gapTrivialNo.text.toList))
        encQ (encPair (encList encNat) (encList encNat)) :=
      ComputableInPolyTime.ite computableInPolyTime_checkLPPMOfMask
        (ComputableInPolyTime.const (gapTrivialYes.pattern.toList, gapTrivialYes.text.toList))
        (ComputableInPolyTime.const (gapTrivialNo.pattern.toList, gapTrivialNo.text.toList))
    have hαk : ComputableInPolyTime (fun q : PermPair × ℕ => α * q.1.pattern.len) encQ encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const α).prod (hk_u.comp hp))
    have hb : ComputableInPolyTime (fun q : PermPair × ℕ => q.1.text.len ^ α) encQ encUnary :=
      (computableInPolyTime_unary_pow_const α).comp (hn_u.comp hp)
    have hinc : ComputableInPolyTime
        (fun q : PermPair × ℕ => (List.range (α * q.1.pattern.len)).map fun i => i)
        encQ (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hαk)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encQ encUnary))
    have hlay : ComputableInPolyTime
        (fun q : PermPair × ℕ =>
          (List.range (α * q.1.pattern.len * q.1.text.len ^ α)).map fun i =>
            (i / q.1.text.len ^ α) * q.1.text.len ^ α +
              (q.1.text.len ^ α - 1 - i % q.1.text.len ^ α))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_mul.comp (hαk.prod hb))) ?_
      have hr1 := ComputableInPolyTime.fst encQ encUnary
      have hi := ComputableInPolyTime.snd encQ encUnary
      have hb' := hb.comp hr1
      have hq := ComputableInPolyTime.unary_div' hi hb'
      have hmod := ComputableInPolyTime.unary_mod.comp (hi.prod hb')
      have hterm1 := ComputableInPolyTime.unary_mul.comp (hq.prod hb')
      have hterm2 := ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hb' (ComputableInPolyTime.const 1)) hmod
      exact ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hterm1 hterm2)
    have hpat_out := computableInPolyTime_inflateLeftmostList.comp ((hpatL.comp hp).prod hinc)
    have htxt_out := computableInPolyTime_inflateLeftmostList.comp ((htxtL.comp hp).prod hlay)
    exact ComputableInPolyTime.ite hsm_q hsmall_branch (hpat_out.prod htxt_out)
  obtain ⟨C, D, hpadO⟩ := hbody_poly.exists_computableInO_pad hν
  -- Show the padded output equals `gapReduction ε hε0 hε1 p` on every `p : PermPair`.
  have henc_eq : ∀ p : PermPair,
      encPermPair (gapReduction ε hε0 hε1 p) =
      encPair (encList encNat) (encList encNat)
        (if decide (p.pattern.len = 0) || decide (p.text.len < gapThreshold ε p.pattern.len) then
          if checkLPPMOfMask p (2 ^ (if !decide (p.pattern.len = 0) &&
              decide (p.text.len < gapThreshold ε p.pattern.len) then p.text.len else 0)) then
            (gapTrivialYes.pattern.toList, gapTrivialYes.text.toList)
          else
            (gapTrivialNo.pattern.toList, gapTrivialNo.text.toList)
        else
          let αk := α * p.pattern.len
          let b := p.text.len ^ α
          (inflateLeftmostList p.pattern.toList ((List.range αk).map fun i => i),
           inflateLeftmostList p.text.toList
             ((List.range (αk * b)).map fun i => (i / b) * b + (b - 1 - i % b)))) := by
    intro p
    change encPair (encList encNat) (encList encNat)
      ((gapReduction ε hε0 hε1 p).pattern.toList, (gapReduction ε hε0 hε1 p).text.toList) = _
    congr 1
    by_cases hsmall : p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len
    · have hsb : (decide (p.pattern.len = 0) ||
          decide (p.text.len < gapThreshold ε p.pattern.len)) = true := by
        rcases hsmall with h | h <;> simp [h]
      unfold gapReduction
      simp only [hsmall, ↓reduceDIte, hsb, ↓reduceIte]
      by_cases hk0 : p.pattern.len = 0
      · have hchk1 : checkLPPMOfMask p (2 ^ p.text.len) = false := by
          simp [checkLPPMOfMask, hk0]
        have hchk2 : checkLPPMOfMask p (2 ^ (if !decide (p.pattern.len = 0) &&
            decide (p.text.len < gapThreshold ε p.pattern.len) then p.text.len else 0)) =
            false := by
          simp [checkLPPMOfMask, hk0]
        rw [hchk1, hchk2]
        rfl
      · have hlt : p.text.len < gapThreshold ε p.pattern.len := hsmall.resolve_left hk0
        have hcond : (!decide (p.pattern.len = 0) &&
            decide (p.text.len < gapThreshold ε p.pattern.len)) = true := by
          simp [hk0, hlt]
        simp only [hcond, ↓reduceIte]
        split_ifs <;> rfl
    · have hsb : (decide (p.pattern.len = 0) ||
          decide (p.text.len < gapThreshold ε p.pattern.len)) = false := by
        push Not at hsmall; simp [hsmall.1, hsmall.2]
      unfold gapReduction
      simp only [hsmall, ↓reduceDIte, hsb, Bool.false_eq_true, ↓reduceIte]
      have hk : 0 < p.pattern.len := by omega
      have hM2 : 2 ≤ gapThreshold ε p.pattern.len := gapThreshold_ge_two hε0 hε1 hk
      have hn : 0 < p.text.len := by omega
      have hα : 5 ≤ α := gapAlpha_ge_five hε0 hε1
      have hna : 0 < p.text.len ^ gapAlpha ε := Nat.pow_pos hn
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [inflateLeftmost_toList, increasingPerm_toList]
        simp [α]
      · dsimp only
        rw [inflateLeftmost_toList, layeredPerm_toList hna]
  have hpadO' : ComputableInO (gapReduction ε hε0 hε1) encPermPair encPermPair
      (fun p => C * 2 ^ (D * (if !decide (p.pattern.len = 0) &&
          decide (p.text.len < gapThreshold ε p.pattern.len) then p.text.len else 0)) *
        ((encPermPair p).length + 1) ^ D)
      (fun p => C * 2 ^ (D * (if !decide (p.pattern.len = 0) &&
          decide (p.text.len < gapThreshold ε p.pattern.len) then p.text.len else 0)) *
        ((encPermPair p).length + 1) ^ D) :=
    hpadO.of_enc_eq henc_eq
  refine ⟨fun k => C * 2 ^ (D * gapThreshold ε k), D, ?_⟩
  refine hpadO'.mono_le (fun p => ?_) (fun p => ?_)
  all_goals
    have hν_le : (if !decide (p.pattern.len = 0) &&
        decide (p.text.len < gapThreshold ε p.pattern.len) then p.text.len else 0) ≤
        gapThreshold ε p.patternLen := by
      split_ifs with h
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at h
        exact h.2.le
      · exact Nat.zero_le _
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left D hν_le)))

end Papers.arxiv_2601_05166
