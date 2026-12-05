module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.GenericRAM.Algebraic
public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.RealRAMCore
public import Papers.arxiv_2604_23330.ThreeSumGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-RAM Decision Complexity, Conjecture 5.2, and Theorem 5.3 (`ThreeSumRAM1`)

Defines the standard memory encodings and Real-RAM decision-time complexity predicate
`RealRAMDecidableInTime` on `Cslib.GenericRAM.Algebraic.real`, states **Conjecture 5.2**
(`ThreeSumIntConjecture`, `ThreeSumRealConjecture`), proves the general fine-grained reduction
composition theorem `realRAM_reduce_subquad`, and implements and verifies the `O(n)` in-place
Real-RAM reduction from `ThreeSumInt` to `GeomBase` establishing **Theorem 5.3**
(`thm_geomBase_3sum`, `main.tex:508-510`).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib.GenericRAM

/-! ### Part 1: Canonical Real-RAM Memory Encodings -/

/-- Standard Real-RAM input memory encoding of a real list `A : List ℝ` for **3SUM**:
`mem 0 = .inl A.length`, `mem (i + 1) = .inr A[i]` for `i < A.length`, and `.inl 0` elsewhere. -/
@[expose] def encodeThreeSumReal (A : List ℝ) : ℕ → ℕ ⊕ ℝ := fun a ↦
  if a = 0 then .inl A.length
  else if h : a - 1 < A.length then .inr A[a - 1]
  else .inl 0

/-- Standard Real-RAM input memory encoding of an integer list `A : List ℤ` for integer **3SUM**:
identical to `encodeThreeSumReal` on the coerced real list `A.map Int.cast`. -/
@[expose] def encodeThreeSumInt (A : List ℤ) : ℕ → ℕ ⊕ ℝ :=
  encodeThreeSumReal (List.map (fun z : ℤ ↦ (z : ℝ)) A)

/-- Standard Real-RAM input memory encoding of a **GeomBase** instance `U : List (ℕ × Fin 3)`:
`mem 0 = .inl U.length`, `mem (2*i + 1) = .inr (U[i].1 : ℝ)`, `mem (2*i + 2) = .inr (U[i].2.val)`,
and `.inl 0` elsewhere. -/
@[expose] def encodeGeomBase (U : List (ℕ × Fin 3)) : ℕ → ℕ ⊕ ℝ := fun a ↦
  if a = 0 then .inl U.length
  else if h : (a - 1) / 2 < U.length then
    if (a - 1) % 2 = 0 then .inr (U[(a - 1) / 2].1 : ℝ)
    else .inr (U[(a - 1) / 2].2.val : ℝ)
  else .inl 0

@[simp] theorem encodeGeomBase_zero (U : List (ℕ × Fin 3)) :
    encodeGeomBase U 0 = .inl U.length := rfl

theorem encodeGeomBase_x (U : List (ℕ × Fin 3)) {i : ℕ} (hi : i < U.length) :
    encodeGeomBase U (2 * i + 1) = .inr (U[i].1 : ℝ) := by
  simp [encodeGeomBase, hi]

theorem encodeGeomBase_row (U : List (ℕ × Fin 3)) {i : ℕ} (hi : i < U.length) :
    encodeGeomBase U (2 * i + 2) = .inr (U[i].2.val : ℝ) := by
  have hq : (2 * i + 1) / 2 = i := by omega
  have hr : (2 * i + 1) % 2 = 1 := by omega
  simp [encodeGeomBase, hq, hr, hi]

theorem encodeGeomBase_beyond (U : List (ℕ × Fin 3)) {a : ℕ} (ha : 2 * U.length + 1 ≤ a) :
    encodeGeomBase U a = .inl 0 := by
  have h0 : a ≠ 0 := by omega
  have hge : ¬((a - 1) / 2 < U.length) := by omega
  simp [encodeGeomBase, h0, hge]

/-- Standard Real-RAM input memory encoding of a **Stabbing and Avoiding Segments** instance
`(S, A)`: `mem 0 = .inl S.length`, `mem 1 = .inl A.length`, followed by 4 real coordinates
`(p_x, p_y, q_x, q_y)` per segment in `S ++ A`, and `.inl 0` elsewhere. -/
@[expose] def encodeStabAvoid (S A : List Segment2D) : ℕ → ℕ ⊕ ℝ := fun a ↦
  if a = 0 then .inl S.length
  else if a = 1 then .inl A.length
  else
    let segs := S ++ A
    let idx := (a - 2) / 4
    if h : idx < segs.length then
      match (a - 2) % 4 with
      | 0 => .inr (segs[idx].p 0)
      | 1 => .inr (segs[idx].p 1)
      | 2 => .inr (segs[idx].q 0)
      | _ => .inr (segs[idx].q 1)
    else .inl 0

@[simp] theorem encodeStabAvoid_zero (S A : List Segment2D) :
    encodeStabAvoid S A 0 = .inl S.length := rfl

@[simp] theorem encodeStabAvoid_one (S A : List Segment2D) :
    encodeStabAvoid S A 1 = .inl A.length := rfl

theorem encodeStabAvoid_seg (S A : List Segment2D) {k : ℕ} (hk : k < (S ++ A).length) :
    encodeStabAvoid S A (2 + 4 * k) = .inr ((S ++ A)[k].p 0) ∧
    encodeStabAvoid S A (2 + 4 * k + 1) = .inr ((S ++ A)[k].p 1) ∧
    encodeStabAvoid S A (2 + 4 * k + 2) = .inr ((S ++ A)[k].q 0) ∧
    encodeStabAvoid S A (2 + 4 * k + 3) = .inr ((S ++ A)[k].q 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : 2 + 4 * k ≠ 0 := by omega
    have h1 : 2 + 4 * k ≠ 1 := by omega
    have hq : (2 + 4 * k - 2) / 4 = k := by omega
    have hr : (2 + 4 * k - 2) % 4 = 0 := by omega
    simp only [encodeStabAvoid, h0, h1, ↓reduceIte, hq, hr, hk, ↓reduceDIte]
  · have h0 : 2 + 4 * k + 1 ≠ 0 := by omega
    have h1 : 2 + 4 * k + 1 ≠ 1 := by omega
    have hq : (2 + 4 * k + 1 - 2) / 4 = k := by omega
    have hr : (2 + 4 * k + 1 - 2) % 4 = 1 := by omega
    simp only [encodeStabAvoid, h0, h1, ↓reduceIte, hq, hr, hk, ↓reduceDIte]
  · have h0 : 2 + 4 * k + 2 ≠ 0 := by omega
    have h1 : 2 + 4 * k + 2 ≠ 1 := by omega
    have hq : (2 + 4 * k + 2 - 2) / 4 = k := by omega
    have hr : (2 + 4 * k + 2 - 2) % 4 = 2 := by omega
    simp only [encodeStabAvoid, h0, h1, ↓reduceIte, hq, hr, hk, ↓reduceDIte]
  · have h0 : 2 + 4 * k + 3 ≠ 0 := by omega
    have h1 : 2 + 4 * k + 3 ≠ 1 := by omega
    have hq : (2 + 4 * k + 3 - 2) / 4 = k := by omega
    have hr : (2 + 4 * k + 3 - 2) % 4 = 3 := by omega
    simp only [encodeStabAvoid, h0, h1, ↓reduceIte, hq, hr, hk, ↓reduceDIte]

theorem encodeStabAvoid_beyond (S A : List Segment2D) {a : ℕ}
    (ha : 4 * (S ++ A).length + 2 ≤ a) :
    encodeStabAvoid S A a = .inl 0 := by
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  have hge : ¬((a - 2) / 4 < (S ++ A).length) := by omega
  simp only [encodeStabAvoid, h0, h1, ↓reduceIte, hge, ↓reduceDIte]

/-- Standard Real-RAM input memory encoding of a **Double-Wedge Intersection** instance `D`:
`mem 0 = .inl D.length`, followed by 5 cells per double-wedge `(s₁, b₁, s₂, b₂, kindWord)` where
`kindWord = .inl 0` for `.bowtie` and `.inl 1` for `.hourglass`, and `.inl 0` elsewhere. -/
@[expose] def encodeDoubleWedges (D : List DoubleWedge) : ℕ → ℕ ⊕ ℝ := fun a ↦
  if a = 0 then .inl D.length
  else
    let idx := (a - 1) / 5
    if h : idx < D.length then
      match (a - 1) % 5 with
      | 0 => .inr D[idx].line₁.slope
      | 1 => .inr D[idx].line₁.intercept
      | 2 => .inr D[idx].line₂.slope
      | 3 => .inr D[idx].line₂.intercept
      | _ => .inl (match D[idx].kind with | .bowtie => 0 | .hourglass => 1)
    else .inl 0

@[simp] theorem encodeDoubleWedges_zero (D : List DoubleWedge) :
    encodeDoubleWedges D 0 = .inl D.length := rfl

theorem encodeDoubleWedges_entry (D : List DoubleWedge) {k : ℕ} (hk : k < D.length) :
    encodeDoubleWedges D (5 * k + 1) = .inr D[k].line₁.slope ∧
    encodeDoubleWedges D (5 * k + 2) = .inr D[k].line₁.intercept ∧
    encodeDoubleWedges D (5 * k + 3) = .inr D[k].line₂.slope ∧
    encodeDoubleWedges D (5 * k + 4) = .inr D[k].line₂.intercept ∧
    encodeDoubleWedges D (5 * k + 5) =
      .inl (match D[k].kind with | .bowtie => 0 | .hourglass => 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hq : (5 * k + 1 - 1) / 5 = k := by omega
    have hr : (5 * k + 1 - 1) % 5 = 0 := by omega
    simp only [encodeDoubleWedges, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      hq, hr, hk, ↓reduceDIte]
  · have hq : (5 * k + 2 - 1) / 5 = k := by omega
    have hr : (5 * k + 2 - 1) % 5 = 1 := by omega
    simp only [encodeDoubleWedges, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, hq, hr, hk, ↓reduceDIte]
  · have hq : (5 * k + 3 - 1) / 5 = k := by omega
    have hr : (5 * k + 3 - 1) % 5 = 2 := by omega
    simp only [encodeDoubleWedges, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, hq, hr, hk, ↓reduceDIte]
  · have hq : (5 * k + 4 - 1) / 5 = k := by omega
    have hr : (5 * k + 4 - 1) % 5 = 3 := by omega
    simp only [encodeDoubleWedges, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, hq, hr, hk, ↓reduceDIte]
  · have hq : (5 * k + 5 - 1) / 5 = k := by omega
    have hr : (5 * k + 5 - 1) % 5 = 4 := by omega
    simp only [encodeDoubleWedges, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, hq, hr, hk, ↓reduceDIte]

theorem encodeDoubleWedges_beyond (D : List DoubleWedge) {a : ℕ}
    (ha : 5 * D.length + 1 ≤ a) :
    encodeDoubleWedges D a = .inl 0 := by
  have h0 : a ≠ 0 := by omega
  have hge : ¬((a - 1) / 5 < D.length) := by omega
  simp only [encodeDoubleWedges, h0, ↓reduceIte, hge, ↓reduceDIte]

/-! ### Part 2: Real-RAM Complexity Predicate, Non-Vacuity, and Conjecture 5.2 -/

/-- A decision problem `P : α → Prop` with size measure `size : α → ℕ` and memory encoding
`enc : α → (ℕ → ℕ ⊕ ℝ)` is decidable in `O(T n)` time on the exact Real-RAM
(`Cslib.GenericRAM.Algebraic.real`) with `O(log(n + 2))`-bit word width if there is a fixed
real-RAM program `prog` deciding `P x` (returning `.inl 1` iff `P x`) in `≤ C * T (size x) + C`
instructions for every instance `x` and every word width `w ≥ cW * ⌈log₂(size x + 2)⌉ + cW`. -/
@[expose] def RealRAMDecidableInTime {α : Type*} (P : α → Prop) (size : α → ℕ)
    (enc : α → (ℕ → ℕ ⊕ ℝ)) (T : ℕ → ℝ) : Prop :=
  ∃ (r : ℕ) (prog : Program realRAM r) (C cW : ℕ), 1 ≤ cW ∧
    ∀ (x : α) (w : ℕ), cW * Nat.clog 2 (size x + 2) + cW ≤ w →
      ∃ (v : ℕ ⊕ ℝ) (steps : ℕ),
        Executes w prog ⟨0, Data.init (.inl 0) (enc x)⟩ v steps ∧
        (steps : ℝ) ≤ (C : ℝ) * T (size x) + (C : ℝ) ∧
        (P x ↔ v = .inl 1)

/-- Non-vacuity witness for `RealRAMDecidableInTime`: testing whether a real list `A` is nonempty
is decidable in `O(1)` time on `Cslib.GenericRAM.Algebraic.real`. -/
theorem realRAMDecidableInTime_nonvacuous :
    RealRAMDecidableInTime (fun A : List ℝ ↦ A ≠
      []) List.length encodeThreeSumReal (fun _ ↦ 1) := by
  let prog : Program realRAM 2 :=
    [.op (.load 1 0),
     .branch (cWordLt 0 1) 4,
     .op (.const 1 (.word 0)),
     .halt 1,
     .op (.const 1 (.word 1)),
     .halt 1]
  refine ⟨2, prog, 10, 4, by decide, fun A w hw ↦ ?_⟩
  have hw4 : 4 ≤ w := by omega
  have h2w : 16 ≤ 2 ^ w := by
    have : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw4
    simpa using this
  have hlenW : A.length < 2 ^ w := by
    have hcl : A.length + 2 ≤ 2 ^ Nat.clog 2 (A.length + 2) := Nat.le_pow_clog (by decide) _
    have hpow : 2 ^ Nat.clog 2 (A.length + 2) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    omega
  set x0 : Data realRAM 2 := Data.init (.inl 0) (encodeThreeSumReal A)
  set x1 : Data realRAM 2 := x0.set 1 (.inl A.length)
  have hs0 : Next w prog ⟨0, x0⟩ ⟨1, x1⟩ := by
    have ho : (Op.load (1 : Fin 2) 0 : Op realRAM 2).eval w x0 = some x1 :=
      eval_load_word (x := x0) (d := 1) (a := 0) (addr := 0) (k := A.length) rfl (by omega)
        (by simp [x0, Data.init, encodeThreeSumReal]) hlenW
    have hv0 : 0 < 2 ^ w := by omega
    have hv1 : 1 < 2 ^ w := by omega
    simp only [Next, step, hv0, hv1, decide_true, ↓reduceIte, prog, List.getElem?_cons_zero, ho,
      Outcome.continue]
  by_cases hne : A ≠ []
  · have hpos : 0 < A.length := List.length_pos_of_ne_nil hne
    have hc : (cWordLt (0 : Fin 2) 1).eval w x1 = some true := by
      have h := eval_cWordLt (w := w) (x := x1) (a := 0) (b := 1) (na := 0) (nb := A.length)
        (by simp +decide [x1, x0, Data.set, Data.init, Function.update])
        (by simp +decide [x1, Data.set, Function.update]) (by omega) hlenW
      simpa [hpos] using h
    have hs1 : Next w prog ⟨1, x1⟩ ⟨4, x1⟩ := by
      have hv1 : 1 < 2 ^ w := by omega
      have hv4 : 4 < 2 ^ w := by omega
      simp only [Next, step, hv1, hv4, decide_true, ↓reduceIte, prog, List.getElem?_cons_succ,
        List.getElem?_cons_zero, hc, Outcome.continue]
    set x2 : Data realRAM 2 := x1.set 1 (.inl 1)
    have hs2 : Next w prog ⟨4, x1⟩ ⟨5, x2⟩ := by
      have ho : (Op.const (1 : Fin 2) (.word 1) : Op realRAM 2).eval w x1 = some x2 :=
        eval_constW (x := x1) (d := 1) (k := 1) (by omega)
      have hv4 : 4 < 2 ^ w := by omega
      have hv5 : 5 < 2 ^ w := by omega
      simp only [Next, step, hv4, hv5, decide_true, ↓reduceIte, prog, List.getElem?_cons_succ,
        List.getElem?_cons_zero, ho, Outcome.continue]
    have hh : step w prog ⟨5, x2⟩ = .halt (.inl 1) := by
      have hv5 : 5 < 2 ^ w := by omega
      have hr : x2.regs 1 = .inl 1 := by simp +decide [x2, Data.set, Function.update]
      have ha : Algebraic.admissible (K := ℝ) w (.inl 1) = true := by
        simp only [Algebraic.admissible, decide_eq_true_eq]; omega
      simp only [step, hv5, decide_true, ↓reduceIte, prog, List.getElem?_cons_succ,
        List.getElem?_cons_zero, hr, ha]
    refine ⟨.inl 1, 4, ⟨⟨5, x2⟩, 3, .head _ _ _ _ hs0 (.head _ _ _ _ hs1 (.head _ _ _ _ hs2
      (.refl _))), hh, rfl⟩, by norm_num, ⟨fun _ ↦ rfl, fun _ ↦ hne⟩⟩
  · have hlen0 : A.length = 0 := by simp [not_not.1 hne]
    have hc : (cWordLt (0 : Fin 2) 1).eval w x1 = some false := by
      have h := eval_cWordLt (w := w) (x := x1) (a := 0) (b := 1) (na := 0) (nb := A.length)
        (by simp +decide [x1, x0, Data.set, Data.init, Function.update])
        (by simp +decide [x1, Data.set, Function.update]) (by omega) hlenW
      simpa [hlen0] using h
    have hs1 : Next w prog ⟨1, x1⟩ ⟨2, x1⟩ := by
      have hv1 : 1 < 2 ^ w := by omega
      have hv2 : 2 < 2 ^ w := by omega
      simp only [Next, step, hv1, hv2, decide_true, ↓reduceIte, prog, List.getElem?_cons_succ,
        List.getElem?_cons_zero, hc, Bool.false_eq_true, Outcome.continue]
    set x2 : Data realRAM 2 := x1.set 1 (.inl 0)
    have hs2 : Next w prog ⟨2, x1⟩ ⟨3, x2⟩ := by
      have ho : (Op.const (1 : Fin 2) (.word 0) : Op realRAM 2).eval w x1 = some x2 :=
        eval_constW (x := x1) (d := 1) (k := 0) (by omega)
      have hv2 : 2 < 2 ^ w := by omega
      have hv3 : 3 < 2 ^ w := by omega
      simp only [Next, step, hv2, hv3, decide_true, ↓reduceIte, prog, List.getElem?_cons_succ,
        List.getElem?_cons_zero, ho, Outcome.continue]
    have hh : step w prog ⟨3, x2⟩ = .halt (.inl 0) := by
      have hv3 : 3 < 2 ^ w := by omega
      have hr : x2.regs 1 = .inl 0 := by simp +decide [x2, Data.set, Function.update]
      have ha : Algebraic.admissible (K := ℝ) w (.inl 0) = true := by
        simp only [Algebraic.admissible, decide_eq_true_eq]; omega
      simp only [step, hv3, decide_true, ↓reduceIte, prog, List.getElem?_cons_succ,
        List.getElem?_cons_zero, hr, ha]
    refine ⟨.inl 0, 4, ⟨⟨3, x2⟩, 3, .head _ _ _ _ hs0 (.head _ _ _ _ hs1 (.head _ _ _ _ hs2
      (.refl _))), hh, rfl⟩, by norm_num, ⟨fun h ↦ absurd h hne, fun h ↦ by cases h⟩⟩

/-- **Conjecture 5.2 (Integer 3SUM Hypothesis)** (`con:3sum`, `main.tex:492-493`):
there is no `O(n ^ (2 - ε))`-time Real-RAM algorithm for integer **3SUM** for any `ε > 0`. -/
@[expose] def ThreeSumIntConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬RealRAMDecidableInTime ThreeSumInt List.length encodeThreeSumInt (fun n ↦ (n : ℝ) ^ (2 - ε))

/-- **Conjecture 5.2 (Real 3SUM Hypothesis)** (`con:3sum`, `main.tex:482-493`):
there is no `O(n ^ (2 - ε))`-time Real-RAM algorithm for real **3SUM** for any `ε > 0`. -/
@[expose] def ThreeSumRealConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬RealRAMDecidableInTime ThreeSumReal List.length encodeThreeSumReal (fun n ↦ (n : ℝ) ^ (2 - ε))

/-- Integer 3SUM hardness immediately implies Real 3SUM hardness, because `encodeThreeSumInt A`
coincides with `encodeThreeSumReal (A.map Int.cast)`. -/
theorem threeSumIntConjecture_imp_real (hInt : ThreeSumIntConjecture) : ThreeSumRealConjecture := by
  intro ε hε hReal
  apply hInt ε hε
  obtain ⟨r, prog, C, cW, hcW, hspec⟩ := hReal
  refine ⟨r, prog, C, cW, hcW, fun A w hw ↦ ?_⟩
  have hlen : (List.map (fun z : ℤ ↦ (z : ℝ)) A).length = A.length := List.length_map _
  obtain ⟨v, steps, hex, hst, hiff⟩ := hspec (List.map (fun z : ℤ ↦ (z : ℝ)) A) w (by rwa [hlen])
  change Executes w prog ⟨0, Data.init (.inl 0) (encodeThreeSumInt A)⟩ v steps at hex
  refine ⟨v, steps, hex, by rwa [hlen] at hst, ?_⟩
  rw [← hiff, threeSumInt_iff, threeSumReal_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    refine ⟨(a : ℝ), ⟨a, ha, rfl⟩, (b : ℝ), ⟨b, hb, rfl⟩, (c : ℝ), ⟨c, hc, rfl⟩, ?_⟩
    exact_mod_cast hsum
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, hsum⟩
    refine ⟨a, ha, b, hb, c, hc, ?_⟩
    exact_mod_cast hsum

/-! ### Part 3: General Subquadratic Fine-Grained Reduction Composition -/

/-- General Real-RAM fine-grained reduction theorem: if a prefix program `P_pre` transforms every
encoded `P`-instance `x` of size `n` in `O(n log(n + 2))` steps into an encoded `Q`-instance `y`
of size `≤ C₃ * n + C₄` with `P x ↔ Q y`, then any `O(m ^ (2 - ε))`-time Real-RAM decider for `Q`
yields an `O(n ^ (2 - δ))`-time Real-RAM decider for `P` (with `δ > 0`). -/
theorem realRAM_reduce_subquad {α β : Type*}
    {P : α → Prop} {sizeA : α → ℕ} {encA : α → (ℕ → ℕ ⊕ ℝ)}
    {Q : β → Prop} {sizeB : β → ℕ} {encB : β → (ℕ → ℕ ⊕ ℝ)}
    {rPre : ℕ} (P_pre : Program realRAM rPre)
    (C₁ C₃ C₄ cWPre : ℕ) (hcW : 1 ≤ cWPre)
    (hRed : ∀ (x : α) (w : ℕ), cWPre * Nat.clog 2 (sizeA x + 2) + cWPre ≤ w →
      ∃ (y : β) (tPre : ℕ),
        Runs w P_pre ⟨0, Data.init (.inl 0) (encA x)⟩
          ⟨P_pre.length, Data.init (.inl 0) (encB y)⟩ tPre ∧
        tPre ≤ C₁ * sizeA x * Nat.clog 2 (sizeA x + 2) + C₁ ∧
        sizeB y ≤ C₃ * sizeA x + C₄ ∧
        (P x ↔ Q y))
    {ε : ℝ} (hε : 0 < ε)
    (hDecQ : RealRAMDecidableInTime Q sizeB encB (fun m ↦ (m : ℝ) ^ (2 - ε))) :
    ∃ δ : ℝ, 0 < δ ∧ RealRAMDecidableInTime P sizeA encA (fun n ↦ (n : ℝ) ^ (2 - δ)) := by
  obtain ⟨rQ, progQ, CQ, cWQ, hcWQ, hSpecQ⟩ := hDecQ
  obtain ⟨δ, CR, hδ, _, hBound⟩ := subquad_compose_bound hε (C₁ : ℝ) (CQ : ℝ) (C₃ : ℝ) (C₄ : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let kScale : ℕ := Nat.clog 2 (C₃ + C₄ + 2)
  let kProg : ℕ := Nat.clog 2 (P_pre.length + progQ.length + 2) + 1
  let cW : ℕ := max cWPre (cWQ * (kScale + 1) + kProg + 1)
  let C0 : ℕ := C₁ + CQ * (C₄ + 1) ^ 2 + CQ + Nat.ceil CR + 1
  let rFull : ℕ := max rPre rQ
  let P_full : Program realRAM rFull :=
    relocProg (le_max_left rPre rQ) 0 P_pre ++
      relocProg (le_max_right rPre rQ) P_pre.length progQ
  refine ⟨δ, hδ, rFull, P_full, C0, cW, by omega, fun x w hw ↦ ?_⟩
  have hwPre : cWPre * Nat.clog 2 (sizeA x + 2) + cWPre ≤ w := by
    have h1 : cWPre ≤ cW := le_max_left _ _
    have h2 : cWPre * Nat.clog 2 (sizeA x + 2) ≤ cW * Nat.clog 2 (sizeA x + 2) :=
      Nat.mul_le_mul_right _ h1
    omega
  obtain ⟨y, tPre, hRunPre, htPre, hSizeY, hIff⟩ := hRed x w hwPre
  have hclogY : Nat.clog 2 (sizeB y + 2) ≤ Nat.clog 2 (sizeA x + 2) + kScale := by
    apply Nat.clog_le_of_le_pow
    have h1 : sizeB y + 2 ≤ (C₃ + C₄ + 2) * (sizeA x + 2) := by nlinarith
    have h2 : C₃ + C₄ + 2 ≤ 2 ^ kScale := Nat.le_pow_clog (by decide) _
    have h3 : sizeA x + 2 ≤ 2 ^ Nat.clog 2 (sizeA x + 2) := Nat.le_pow_clog (by decide) _
    calc sizeB y + 2 ≤ (C₃ + C₄ + 2) * (sizeA x + 2) := h1
      _ ≤ 2 ^ kScale * 2 ^ Nat.clog 2 (sizeA x + 2) := Nat.mul_le_mul h2 h3
      _ = 2 ^ (Nat.clog 2 (sizeA x + 2) + kScale) := by rw [pow_add, mul_comm]
  have hwQ : cWQ * Nat.clog 2 (sizeB y + 2) + cWQ ≤ w := by
    have h1 : cWQ * (kScale + 1) + kProg + 1 ≤ cW := le_max_right _ _
    have h2 : cWQ * Nat.clog 2 (sizeB y + 2) ≤
        cWQ * Nat.clog 2 (sizeA x + 2) + cWQ * kScale := by
      have := Nat.mul_le_mul_left cWQ hclogY
      rwa [Nat.mul_add] at this
    have h3 : cWQ * Nat.clog 2 (sizeA x + 2) ≤ cW * Nat.clog 2 (sizeA x + 2) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have h4 : cWQ * kScale + cWQ = cWQ * (kScale + 1) := by ring
    omega
  obtain ⟨v, tQ, hExecQ, htQ, hIffQ⟩ := hSpecQ y w hwQ
  have hPC : P_pre.length + progQ.length < 2 ^ w := by
    have h1 : P_pre.length + progQ.length + 2 ≤ 2 ^ kProg := by
      have := Nat.le_pow_clog (by decide : 1 < 2) (P_pre.length + progQ.length + 2)
      have hpow : 2 ^ Nat.clog 2 (P_pre.length + progQ.length + 2) ≤ 2 ^ kProg :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2 : kProg ≤ w := by
      have : cWQ * (kScale + 1) + kProg + 1 ≤ cW := le_max_right _ _
      omega
    have h3 : 2 ^ kProg ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h2
    omega
  have hExecFull : Executes w P_full ⟨0, Data.init (.inl 0) (encA x)⟩ v (tPre + tQ) :=
    realRAM_executes_append_reloc P_pre progQ hRunPre hExecQ le_rfl le_rfl hPC
  refine ⟨v, tPre + tQ, hExecFull, ?_, hIff.trans hIffQ⟩
  have htPreR : (tPre : ℝ) ≤ (C₁ : ℝ) * (sizeA x : ℝ) * (Nat.clog 2 (sizeA x + 2) : ℝ) +
      (C₁ : ℝ) := by exact_mod_cast htPre
  have hCR_le : CR ≤ (C0 : ℝ) := by
    have h1 : CR ≤ (Nat.ceil CR : ℝ) := Nat.le_ceil CR
    have h2 : (Nat.ceil CR : ℝ) ≤ (C0 : ℝ) := by exact_mod_cast (show Nat.ceil CR ≤ C0 by omega)
    linarith
  by_cases hn0 : sizeA x = 0
  · have hszY0 : sizeB y ≤ C₄ := by rw [hn0] at hSizeY; simpa using hSizeY
    have htPre0 : (tPre : ℝ) ≤ (C₁ : ℝ) := by rw [hn0] at htPreR; simpa using htPreR
    have hpowY : (sizeB y : ℝ) ^ (2 - ε) ≤ ((C₄ + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
      by_cases he2 : 2 - ε ≤ 0
      · by_cases hy0 : sizeB y = 0
        · rw [hy0, Nat.cast_zero]
          have h0 : (0 : ℝ) ^ (2 - ε) ≤ 1 := by
            rcases lt_or_eq_of_le he2 with hlt | heq
            · rw [Real.zero_rpow hlt.ne]; norm_num
            · rw [heq, Real.rpow_zero]
          have h1 : (1 : ℝ) ≤ ((C₄ + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
            have : (1 : ℝ) ≤ ((C₄ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos C₄
            nlinarith
          linarith
        · have hy1 : (1 : ℝ) ≤ (sizeB y : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hy0
          have hle1 : (sizeB y : ℝ) ^ (2 - ε) ≤ 1 := by
            calc (sizeB y : ℝ) ^ (2 - ε) ≤ (sizeB y : ℝ) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hy1 he2
              _ = 1 := Real.rpow_zero _
          have h1 : (1 : ℝ) ≤ ((C₄ + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
            have : (1 : ℝ) ≤ ((C₄ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos C₄
            nlinarith
          linarith
      · push Not at he2
        have hleB : (sizeB y : ℝ) ≤ ((C₄ + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : sizeB y ≤ C₄ + 1)
        have h1 : (sizeB y : ℝ) ^ (2 - ε) ≤ ((C₄ + 1 : ℕ) : ℝ) ^ (2 - ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hleB he2.le
        have h2 : ((C₄ + 1 : ℕ) : ℝ) ^ (2 - ε) ≤ ((C₄ + 1 : ℕ) : ℝ) ^ (2 : ℕ) := by
          have h2' := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Nat.succ_pos C₄ : (1 : ℝ) ≤ ((C₄ + 1 : ℕ) : ℝ))
            (by push_cast; linarith : 2 - ε ≤ ((2 : ℕ) : ℝ))
          rwa [Real.rpow_natCast] at h2'
        exact h1.trans h2
    have hCQ_mul : (CQ : ℝ) * (sizeB y : ℝ) ^ (2 - ε) ≤
        (CQ : ℝ) * ((C₄ + 1 : ℕ) : ℝ) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hpowY (Nat.cast_nonneg _)
    have hsum_le : (C₁ : ℝ) + (CQ : ℝ) * ((C₄ + 1 : ℕ) : ℝ) ^ (2 : ℕ) + (CQ : ℝ) ≤ (C0 : ℝ) := by
      exact_mod_cast (show C₁ + CQ * (C₄ + 1) ^ 2 + CQ ≤ C0 by omega)
    have hpow0_nn : 0 ≤ (C0 : ℝ) * (sizeA x : ℝ) ^ (2 - δ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    push_cast
    linarith
  · have hn1 : 1 ≤ sizeA x := Nat.pos_of_ne_zero hn0
    have hSizeYR : (sizeB y : ℝ) ≤ (C₃ : ℝ) * (sizeA x : ℝ) + (C₄ : ℝ) := by exact_mod_cast hSizeY
    have hb := hBound (sizeA x) (sizeB y) hn1 hSizeYR
    have hpow_nn : 0 ≤ (sizeA x : ℝ) ^ (2 - δ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hCR_mul : CR * (sizeA x : ℝ) ^ (2 - δ) ≤ (C0 : ℝ) * (sizeA x : ℝ) ^ (2 - δ) :=
      mul_le_mul_of_nonneg_right hCR_le hpow_nn
    have hCRQ_le : CR + (CQ : ℝ) ≤ (C0 : ℝ) := by
      have h1 : CR ≤ (Nat.ceil CR : ℝ) := Nat.le_ceil CR
      have h2 : (Nat.ceil CR : ℝ) + (CQ : ℝ) ≤ (C0 : ℝ) := by
        exact_mod_cast (show Nat.ceil CR + CQ ≤ C0 by omega)
      linarith
    push_cast
    linarith

/-! ### Part 4: `O(n)` Real-RAM Reduction `ThreeSumInt → GeomBase` (Theorem 5.3) -/

private abbrev gN : Fin 24 := 0
private abbrev gI : Fin 24 := 1
private abbrev gAddr : Fin 24 := 2
private abbrev gV : Fin 24 := 3
private abbrev gNegR : Fin 24 := 4
private abbrev gM : Fin 24 := 5
private abbrev gTwoM : Fin 24 := 6
private abbrev gOneW : Fin 24 := 7
private abbrev gThreeW : Fin 24 := 8
private abbrev gSixW : Fin 24 := 9
private abbrev gZeroR : Fin 24 := 10
private abbrev gOneR : Fin 24 := 11
private abbrev gTwoR : Fin 24 := 12
private abbrev gTmpR : Fin 24 := 13
private abbrev gK : Fin 24 := 14
private abbrev gZeroW : Fin 24 := 15

private def r3SumInit : RCode 24 :=
  rSeqList [
    rConstW gZeroW 0, rLoad gN gZeroW, rConstW gOneW 1, rConstW gThreeW 3, rConstW gSixW 6,
    rConstQ gZeroR 0, rConstQ gOneR 1, rConstQ gTwoR 2, rConstQ gM 0, rConstW gI 0]

private def r3SumMaxBody : RCode 24 :=
  rSeqList [
    rWordAdd gAddr gI gOneW, rLoad gV gAddr, rNeg gNegR gV,
    .branch (cRealLt gM gV) (rCopy gM gV) .skip,
    .branch (cRealLt gM gNegR) (rCopy gM gNegR) .skip,
    rWordAdd gI gI gOneW]

private def r3SumMaxLoop : RCode 24 := .whileLoop (cWordLt gI gN) r3SumMaxBody

private def r3SumPrepM : RCode 24 :=
  rSeqList [rAdd gM gM gOneR, rAdd gTwoM gM gM, rCopy gI gN]

private def r3SumWriteBody : RCode 24 :=
  rSeqList [
    rWordSub gK gI gOneW, rLoad gV gI,
    rMul gTmpR gTwoR gV, rAdd gTmpR gTmpR gTwoM,
    rWordMul gAddr gSixW gK,
    rWordAdd gAddr gAddr gOneW, rStore gAddr gTmpR,
    rWordAdd gAddr gAddr gOneW, rStore gAddr gZeroR,
    rSub gNegR gTwoM gV,
    rWordAdd gAddr gAddr gOneW, rStore gAddr gNegR,
    rWordAdd gAddr gAddr gOneW, rStore gAddr gOneR,
    rWordAdd gAddr gAddr gOneW, rStore gAddr gTmpR,
    rWordAdd gAddr gAddr gOneW, rStore gAddr gTwoR,
    rCopy gI gK]

private def r3SumWriteLoop : RCode 24 := .whileLoop (cWordLt gZeroW gI) r3SumWriteBody

private def r3SumFinish : RCode 24 :=
  rSeqList [rWordMul gAddr gThreeW gN, rStore gZeroW gAddr, rZeroRegs 24]

/-- Compiled `O(n)`-time in-place Real-RAM reduction `ThreeSumInt → GeomBase`. -/
def rThreeSumToGeomBase : RCode 24 :=
  rSeqList [r3SumInit, r3SumMaxLoop, r3SumPrepM, r3SumWriteLoop, r3SumFinish]

private theorem r3SumInit_size : r3SumInit.size = 10 := by rfl
private theorem r3SumMaxBody_size : r3SumMaxBody.size = 10 := by rfl
private theorem r3SumMaxLoop_size : r3SumMaxLoop.size = 13 := by rfl
private theorem r3SumPrepM_size : r3SumPrepM.size = 3 := by rfl
private theorem r3SumWriteBody_size : r3SumWriteBody.size = 19 := by rfl
private theorem r3SumWriteLoop_size : r3SumWriteLoop.size = 22 := by rfl
private theorem r3SumFinish_size : r3SumFinish.size = 26 := by
  simp [r3SumFinish, rZeroRegs_size]
theorem rThreeSumToGeomBase_size : rThreeSumToGeomBase.size = 74 := by
  simp [rThreeSumToGeomBase, r3SumInit_size, r3SumMaxLoop_size, r3SumPrepM_size,
    r3SumWriteLoop_size, r3SumFinish_size]

private def prefixMaxAbs (A : List ℤ) (i : ℕ) : ℕ :=
  (A.take i).foldr (fun a acc ↦ max a.natAbs acc) 0

private theorem prefixMaxAbs_zero (A : List ℤ) : prefixMaxAbs A 0 = 0 := rfl

private theorem prefixMaxAbs_succ (A : List ℤ) {i : ℕ} (hi : i < A.length) :
    prefixMaxAbs A (i + 1) = max (prefixMaxAbs A i) A[i].natAbs := by
  have htake : A.take (i + 1) = A.take i ++ [A[i]] := List.take_succ_eq_append_getElem hi
  have hfold : ∀ (L : List ℤ) (v : ℤ),
      (L ++ [v]).foldr (fun a acc ↦ max a.natAbs acc) 0 =
        max (L.foldr (fun a acc ↦ max a.natAbs acc) 0) v.natAbs := by
    intro L v; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.cons_append, List.foldr_cons, ih, max_assoc]
  simpa only [prefixMaxAbs, htake] using hfold (A.take i) A[i]

private theorem prefixMaxAbs_length (A : List ℤ) : prefixMaxAbs A A.length = threeSumMaxAbs A := by
  have haux : ∀ L : List ℤ, L.foldr (fun a acc ↦ max a.natAbs acc) 0 = threeSumMaxAbs L := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih => rw [List.foldr_cons, ih, threeSumMaxAbs_cons]
  simp only [prefixMaxAbs, List.take_length, haux]

private theorem max_real_abs_eq (m : ℕ) (a : ℤ) :
    max (max (m : ℝ) (a : ℝ)) (-(a : ℝ)) = ((max m a.natAbs : ℕ) : ℝ) := by
  have habs : max (a : ℝ) (-(a : ℝ)) = (a.natAbs : ℝ) := by
    rw [← abs_eq_max_neg, ← Int.cast_abs, ← Int.natCast_natAbs a]; rfl
  rw [max_assoc, habs, Nat.cast_max]

private theorem threeSumToGeomBase_getElem (A : List ℤ) {k : ℕ} (hk : k < A.length) :
    let U := threeSumToGeomBase A
    let M : ℤ := (threeSumShift A : ℤ)
    U[3 * k]'(by rw [threeSumToGeomBase_length]; omega) = ((2 * A[k] + 2 * M).toNat, 0) ∧
    U[3 * k + 1]'(by rw [threeSumToGeomBase_length]; omega) = ((2 * M - A[k]).toNat, 1) ∧
    U[3 * k + 2]'(by rw [threeSumToGeomBase_length]; omega) = ((2 * A[k] + 2 * M).toNat, 2) := by
  dsimp only
  set M : ℤ := (threeSumShift A : ℤ)
  have haux : ∀ (L : List ℤ) (k : ℕ) (hk : k < L.length),
      let F : List (ℕ × Fin 3) := L.flatMap fun a ↦
        [((2 * a + 2 * M).toNat, 0), ((2 * M - a).toNat, 1), ((2 * a + 2 * M).toNat, 2)]
      have hlen : F.length = 3 * L.length := by
        simp only [F, List.length_flatMap]
        have hm : ∀ T : List ℤ, (T.map fun _ ↦ 3).sum = 3 * T.length := by
          intro T; induction T with
          | nil => simp
          | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
        simpa using hm L
      F[3 * k]'(by omega) = ((2 * L[k] + 2 * M).toNat, 0) ∧
      F[3 * k + 1]'(by omega) = ((2 * M - L[k]).toNat, 1) ∧
      F[3 * k + 2]'(by omega) = ((2 * L[k] + 2 * M).toNat, 2) := by
    intro L
    induction L with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
      intro k hk
      cases k with
      | zero => simp [List.flatMap_cons]
      | succ k =>
        have hk' : k < xs.length := by simpa using hk
        obtain ⟨h0, h1, h2⟩ := ih k hk'
        refine ⟨?_, ?_, ?_⟩
        · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
            show 3 * (k + 1) = (3 * k) + 3 by omega] using h0
        · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
            show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega] using h1
        · simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
            show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega] using h2
  exact haux A k hk

/-- Verification of `rThreeSumToGeomBase`: transforms `encodeThreeSumInt A` into
`encodeGeomBase (threeSumToGeomBase A)` in `≤ 34 * n + 45` real-RAM instructions. -/
theorem rThreeSumToGeomBase_spec (A : List ℤ) {w : ℕ}
    (hw : 4 * Nat.clog 2 (A.length + 2) + 8 ≤ w) :
    let p := rThreeSumToGeomBase.assemble 0
    ∃ t : ℕ,
      Runs w p ⟨0, Data.init (.inl 0) (encodeThreeSumInt A)⟩
        ⟨p.length, Data.init (.inl 0) (encodeGeomBase (threeSumToGeomBase A))⟩ t ∧
      t ≤ 34 * A.length + 45 := by
  intro p
  set n := A.length
  set x0 : Data realRAM 24 := Data.init (.inl 0) (encodeThreeSumInt A)
  have hAt : CodeAt p 0 rThreeSumToGeomBase := codeAt_self rThreeSumToGeomBase
  have h2w_n : 6 * n + 100 < 2 ^ w := by
    have hcl : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) _
    have hpow : 2 ^ (Nat.clog 2 (n + 2) + 8) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hpow
    have : 2 ^ 8 = 256 := by norm_num
    nlinarith
  -- Step 1: `r3SumInit` (10 instructions).
  have hInitAt : CodeAt p 0 r3SumInit := codeAt_seq_left hAt
  have hRest1 : CodeAt p 10
      (rSeqList [r3SumMaxLoop, r3SumPrepM, r3SumWriteLoop, r3SumFinish]) := by
    simpa [rThreeSumToGeomBase, r3SumInit_size] using codeAt_seq_right hAt
  have hInitRun : ∃ x1 : Data realRAM 24,
      RRuns w p 0 r3SumInit x0 x1 10 ∧
      x1.mem = encodeThreeSumInt A ∧
      x1.regs gZeroW = .inl 0 ∧ x1.regs gN = .inl n ∧ x1.regs gOneW = .inl 1 ∧
      x1.regs gThreeW = .inl 3 ∧ x1.regs gSixW = .inl 6 ∧ x1.regs gZeroR = .inr 0 ∧
      x1.regs gOneR = .inr 1 ∧ x1.regs gTwoR = .inr 2 ∧ x1.regs gM = .inr 0 ∧
      x1.regs gI = .inl 0 := by
    have h1 := RRuns.op (w := w) (codeAt_seq_left hInitAt) (by omega)
      (eval_constW (x := x0) (d := gZeroW) (k := 0) (by omega))
    set s1 := x0.set gZeroW (.inl 0)
    have hI2 := codeAt_seq_right hInitAt
    have h2 := RRuns.op (w := w) (codeAt_seq_left hI2) (by simp; omega)
      (eval_load_word (x := s1) (d := gN) (a := gZeroW) (addr := 0) (k := n)
        (by simp +decide [s1, Data.set, Function.update]) (by omega)
        (by simp [s1, x0, Data.set, Data.init, encodeThreeSumInt, encodeThreeSumReal, n])
        (by omega))
    set s2 := s1.set gN (.inl n)
    have hI3 := codeAt_seq_right hI2
    have h3 := RRuns.op (w := w) (codeAt_seq_left hI3)
      (by simp; omega)
      (eval_constW (x := s2) (d := gOneW) (k := 1) (by omega))
    set s3 := s2.set gOneW (.inl 1)
    have hI4 := codeAt_seq_right hI3
    have h4 := RRuns.op (w := w) (codeAt_seq_left hI4)
      (by simp; omega)
      (eval_constW (x := s3) (d := gThreeW) (k := 3) (by omega))
    set s4 := s3.set gThreeW (.inl 3)
    have hI5 := codeAt_seq_right hI4
    have h5 := RRuns.op (w := w) (codeAt_seq_left hI5)
      (by simp; omega)
      (eval_constW (x := s4) (d := gSixW) (k := 6) (by omega))
    set s5 := s4.set gSixW (.inl 6)
    have hI6 := codeAt_seq_right hI5
    have h6 := RRuns.op (w := w) (codeAt_seq_left hI6)
      (by simp; omega)
      (by simpa using eval_constQ (w := w) (x := s5) (d := gZeroR) (q := 0))
    set s6 := s5.set gZeroR (.inr 0)
    have hI7 := codeAt_seq_right hI6
    have h7 := RRuns.op (w := w) (codeAt_seq_left hI7)
      (by simp; omega)
      (by simpa using eval_constQ (w := w) (x := s6) (d := gOneR) (q := 1))
    set s7 := s6.set gOneR (.inr 1)
    have hI8 := codeAt_seq_right hI7
    have h8 := RRuns.op (w := w) (codeAt_seq_left hI8)
      (by simp; omega)
      (by simpa using eval_constQ (w := w) (x := s7) (d := gTwoR) (q := 2))
    set s8 := s7.set gTwoR (.inr 2)
    have hI9 := codeAt_seq_right hI8
    have h9 := RRuns.op (w := w) (codeAt_seq_left hI9)
      (by simp; omega)
      (by simpa using eval_constQ (w := w) (x := s8) (d := gM) (q := 0))
    set s9 := s8.set gM (.inr 0)
    have hI10 := codeAt_seq_right hI9
    have h10 := RRuns.op (w := w) hI10
      (by simp; omega)
      (eval_constW (x := s9) (d := gI) (k := 0) (by omega))
    set s10 := s9.set gI (.inl 0)
    refine ⟨s10, h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq
      (h9.seq h10)))))))), rfl,
      by simp +decide [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update],
      by simp +decide [s10, s9, s8, s7, s6, s5, s4, s3, s2, Data.set, Function.update],
      by simp +decide [s10, s9, s8, s7, s6, s5, s4, s3, Data.set, Function.update],
      by simp +decide [s10, s9, s8, s7, s6, s5, s4, Data.set, Function.update],
      by simp +decide [s10, s9, s8, s7, s6, s5, Data.set, Function.update],
      by simp +decide [s10, s9, s8, s7, s6, Data.set, Function.update],
      by simp +decide [s10, s9, s8, s7, Data.set, Function.update],
      by simp +decide [s10, s9, s8, Data.set, Function.update],
      by simp +decide [s10, s9, Data.set, Function.update],
      by simp +decide [s10, Data.set, Function.update]⟩
  obtain ⟨x1, hR1, hx1M, hx1ZW, hx1N, hx1OW, hx1TW, hx1SW, hx1ZR, hx1OR, hx1TwoR, hx1Max, hx1I⟩ :=
    hInitRun
  -- Step 2: `r3SumMaxLoop` (≤ 12 * n + 2 steps).
  have hMaxAt : CodeAt p 10 r3SumMaxLoop := codeAt_seq_left hRest1
  have hMaxPC : 10 + r3SumMaxLoop.size < 2 ^ w := by rw [r3SumMaxLoop_size]; omega
  have hRest2 : CodeAt p 23 (rSeqList [r3SumPrepM, r3SumWriteLoop, r3SumFinish]) := by
    have h := codeAt_seq_right hRest1
    rwa [r3SumMaxLoop_size] at h
  have hMaxRun : ∀ (rem i : ℕ) (z : Data realRAM 24),
      i + rem = n → z.mem = encodeThreeSumInt A →
      z.regs gI = .inl i → z.regs gM = .inr (prefixMaxAbs A i : ℝ) →
      z.regs gN = .inl n → z.regs gOneW = .inl 1 →
      (∀ reg : Fin 24, reg ∉ [gI, gAddr, gV, gNegR, gM] → z.regs reg = x1.regs reg) →
      ∃ (y : Data realRAM 24) (st : ℕ),
        RRuns w p 10 r3SumMaxLoop z y st ∧ st ≤ 12 * rem + 2 ∧
        y.mem = encodeThreeSumInt A ∧
        y.regs gM = .inr (threeSumMaxAbs A : ℝ) ∧
        (∀ reg : Fin 24, reg ∉ [gI, gAddr, gV, gNegR, gM] → y.regs reg = x1.regs reg) := by
    intro rem
    induction rem with
    | zero =>
      intro i z hi hzM hzI hzMax hzN hzOW hzRegs
      have hieq : i = n := by omega
      subst hieq
      have hc := eval_cWordLt (w := w) hzI hzN (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      exact ⟨z, 2, RRuns.while_false hMaxAt hMaxPC hc, by omega, hzM,
        by rwa [prefixMaxAbs_length] at hzMax, hzRegs⟩
    | succ rem ih =>
      intro i z hi hzM hzI hzMax hzN hzOW hzRegs
      have hilt : i < n := by omega
      have hc := eval_cWordLt (w := w) hzI hzN (by omega) (by omega)
      simp only [hilt, decide_true] at hc
      have hB : CodeAt p 12 r3SumMaxBody := codeAt_while_body hMaxAt
      have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
        (eval_wordAdd (x := z) (d := gAddr) hzI hzOW (by omega))
      set z1 := z.set gAddr (.inl (i + 1))
      have hB2 := codeAt_seq_right hB
      have hm_val : z1.mem (i + 1) = .inr (A[i] : ℝ) := by
        simp only [z1, Data.set, hzM, encodeThreeSumInt, encodeThreeSumReal, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, List.length_map,
          show i < A.length from hilt, ↓reduceDIte, List.getElem_map]
      have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2) (by simp; omega)
        (eval_load_real (x := z1) (d := gV) (by simp +decide [z1, Data.set, Function.update])
          (by omega) hm_val)
      set z2 := z1.set gV (.inr (A[i] : ℝ))
      have hB3 := codeAt_seq_right hB2
      have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
        (by simp; omega)
        (eval_neg (x := z2) (d := gNegR) (by simp +decide [z2, Data.set, Function.update]; rfl))
      set z3 := z2.set gNegR (.inr (-(A[i] : ℝ)))
      have hB4 := codeAt_seq_right hB3
      set m0 : ℝ := (prefixMaxAbs A i : ℝ)
      set m1 : ℝ := max m0 (A[i] : ℝ)
      have hs4 : ∃ st4, st4 ≤ 2 ∧
          RRuns w p (12 + (rWordAdd gAddr gI gOneW).size + (rLoad gV gAddr).size +
            (rNeg gNegR gV).size) (.branch (cRealLt gM gV) (rCopy gM gV) .skip)
            z3 (z3.set gM (.inr m1)) st4 := by
        have hbrPC : 12 + (rWordAdd gAddr gI gOneW).size + (rLoad gV gAddr).size +
            (rNeg gNegR gV).size + (RCode.branch (cRealLt gM gV) (rCopy gM gV) .skip).size <
            2 ^ w := by simp; omega
        have hcm := eval_cRealLt (w := w) (x := z3) (a := gM) (b := gV)
          (by simp +decide [z3, z2, z1, Data.set, Function.update, hzMax]; rfl)
          (by simp +decide [z3, z2, Data.set, Function.update]; rfl)
        by_cases hlt : m0 < (A[i] : ℝ)
        · simp only [hlt, decide_true] at hcm
          have hcp := RRuns.op (w := w) (codeAt_branch_true (codeAt_seq_left hB4))
            (by simp; omega)
            (eval_copy_real (x := z3) (d := gM) (s := gV)
              (by simp +decide [z3, z2, Data.set, Function.update]; rfl))
          have hm1_eq : m1 = (A[i] : ℝ) := max_eq_right hlt.le
          exact ⟨2, le_rfl, hm1_eq ▸ RRuns.branch_true (codeAt_seq_left hB4) hbrPC hcm hcp⟩
        · simp only [hlt, decide_false] at hcm
          have hm1_eq : m1 = m0 := max_eq_left (not_lt.1 hlt)
          have hset : z3.set gM (.inr m1) = z3 := by
            ext reg
            · by_cases hr : reg = gM
              · subst hr; simp +decide [z3, z2, z1, Data.set, Function.update, hzMax, hm1_eq, m0]
              · simp +decide [Data.set, Function.update, hr]
            · rfl
          exact ⟨2, le_rfl, by
            rw [hset]; exact RRuns.branch_false (codeAt_seq_left hB4) hbrPC hcm RRuns.skip⟩
      obtain ⟨st4, hst4, hR4⟩ := hs4
      set z4 := z3.set gM (.inr m1)
      have hB5 := codeAt_seq_right hB4
      set m2 : ℝ := max m1 (-(A[i] : ℝ))
      have hs5 : ∃ st5, st5 ≤ 2 ∧
          RRuns w p (12 + (rWordAdd gAddr gI gOneW).size + (rLoad gV gAddr).size +
            (rNeg gNegR gV).size + (RCode.branch (cRealLt gM gV) (rCopy gM gV) .skip).size)
            (.branch (cRealLt gM gNegR) (rCopy gM gNegR) .skip)
            z4 (z4.set gM (.inr m2)) st5 := by
        have hbrPC : 12 + (rWordAdd gAddr gI gOneW).size + (rLoad gV gAddr).size +
            (rNeg gNegR gV).size + (RCode.branch (cRealLt gM gV) (rCopy gM gV) .skip).size +
            (RCode.branch (cRealLt gM gNegR) (rCopy gM gNegR) .skip).size < 2 ^ w := by
          simp; omega
        have hcm := eval_cRealLt (w := w) (x := z4) (a := gM) (b := gNegR)
          (by simp +decide [z4, Data.set, Function.update]; rfl)
          (by simp +decide [z4, z3, Data.set, Function.update]; rfl)
        by_cases hlt : m1 < -(A[i] : ℝ)
        · simp only [hlt, decide_true] at hcm
          have hcp := RRuns.op (w := w) (codeAt_branch_true (codeAt_seq_left hB5))
            (by simp; omega)
            (eval_copy_real (x := z4) (d := gM) (s := gNegR)
              (by simp +decide [z4, z3, Data.set, Function.update]; rfl))
          have hm2_eq : m2 = -(A[i] : ℝ) := max_eq_right hlt.le
          exact ⟨2, le_rfl, hm2_eq ▸ RRuns.branch_true (codeAt_seq_left hB5) hbrPC hcm hcp⟩
        · simp only [hlt, decide_false] at hcm
          have hm2_eq : m2 = m1 := max_eq_left (not_lt.1 hlt)
          have hset : z4.set gM (.inr m2) = z4 := by
            ext reg
            · by_cases hr : reg = gM
              · subst hr; simp +decide [z4, Data.set, Function.update, hm2_eq]
              · simp +decide [Data.set, Function.update, hr]
            · rfl
          exact ⟨2, le_rfl, by
            rw [hset]; exact RRuns.branch_false (codeAt_seq_left hB5) hbrPC hcm RRuns.skip⟩
      obtain ⟨st5, hst5, hR5⟩ := hs5
      set z5 := z4.set gM (.inr m2)
      have hB6 := codeAt_seq_right hB5
      have hs6 := RRuns.op (w := w) hB6
        (by simp; omega)
        (eval_wordAdd (x := z5) (d := gI)
          (by simp +decide [z5, z4, z3, z2, z1, Data.set, Function.update, hzI]; rfl)
          (by simp +decide [z5, z4, z3, z2, z1, Data.set, Function.update, hzOW]; rfl) (by omega))
      set z6 := z5.set gI (.inl (i + 1))
      have hm2_eq : m2 = (prefixMaxAbs A (i + 1) : ℝ) := by
        rw [prefixMaxAbs_succ A hilt]; exact max_real_abs_eq (prefixMaxAbs A i) A[i]
      have hz6_regs : ∀ reg : Fin 24, reg ∉ [gI, gAddr, gV, gNegR, gM] →
          z6.regs reg = x1.regs reg := by
        intro reg hreg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        obtain ⟨r1, r2, r3, r4, r5⟩ := hreg
        simp only [z6, z5, z4, z3, z2, z1, Data.set, Function.update, r1, r2, r3, r4, r5]
        exact hzRegs reg (by simp [r1, r2, r3, r4, r5])
      obtain ⟨y, stR, hRR, hstR, hyM, hyMax, hyRegs⟩ := ih (i + 1) z6 (by omega) hzM
        (by simp +decide [z6, Data.set, Function.update])
        (by rw [← hm2_eq]; simp +decide [z6, z5, Data.set, Function.update])
        (by simp +decide [z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzN])
        (by simp +decide [z6, z5, z4, z3, z2, z1, Data.set, Function.update, hzOW])
        hz6_regs
      have hbody := hs1.seq (hs2.seq (hs3.seq (hR4.seq (hR5.seq hs6))))
      exact ⟨y, _, RRuns.while_step hMaxAt hMaxPC hc hbody hRR, by omega, hyM, hyMax, hyRegs⟩
  obtain ⟨x2, stMax, hR2, hstMax, hx2M, hx2Max, hx2Regs⟩ :=
    hMaxRun n 0 x1 (by omega) hx1M hx1I (by simp [prefixMaxAbs_zero, hx1Max]) hx1N hx1OW
      (fun _ _ ↦ rfl)
  -- Step 3: `r3SumPrepM` (3 instructions).
  have hPrepAt : CodeAt p 23 r3SumPrepM := codeAt_seq_left hRest2
  have hRest3 : CodeAt p 26 (rSeqList [r3SumWriteLoop, r3SumFinish]) := by
    have h := codeAt_seq_right hRest2
    rwa [r3SumPrepM_size] at h
  set M_Z : ℤ := (threeSumShift A : ℤ)
  have hM_eq : (threeSumMaxAbs A : ℝ) + 1 = (M_Z : ℝ) := by
    dsimp only [M_Z]; rw [threeSumShift_eq]; push_cast; ring
  have hx2OR : x2.regs gOneR = .inr 1 := (hx2Regs gOneR (by decide)).trans hx1OR
  have hx2N : x2.regs gN = .inl n := (hx2Regs gN (by decide)).trans hx1N
  have hP1 := RRuns.op (w := w) (codeAt_seq_left hPrepAt) (by omega)
    (eval_add (x := x2) (d := gM) hx2Max hx2OR)
  set p1 := x2.set gM (.inr ((threeSumMaxAbs A : ℝ) + 1))
  have hPrep2 := codeAt_seq_right hPrepAt
  have hP2 := RRuns.op (w := w) (codeAt_seq_left hPrep2) (by simp; omega)
    (eval_add (x := p1) (d := gTwoM)
      (by simp +decide [p1, Data.set, Function.update, hM_eq]; rfl)
      (by simp +decide [p1, Data.set, Function.update, hM_eq]; rfl))
  set p2 := p1.set gTwoM (.inr ((M_Z : ℝ) + (M_Z : ℝ)))
  have hPrep3 := codeAt_seq_right hPrep2
  have hP3 := RRuns.op (w := w) hPrep3 (by simp; omega)
    (eval_copy_word (x := p2) (d := gI) (s := gN)
      (by simp +decide [p2, p1, Data.set, Function.update, hx2N]; rfl) (by omega))
  set x3 := p2.set gI (.inl n)
  have hR3 : RRuns w p 23 r3SumPrepM x2 x3 3 := hP1.seq (hP2.seq hP3)
  -- Step 4: `r3SumWriteLoop` (backwards in-place, `21 * n + 2` steps).
  have hWrAt : CodeAt p 26 r3SumWriteLoop := codeAt_seq_left hRest3
  have hWrPC : 26 + r3SumWriteLoop.size < 2 ^ w := by rw [r3SumWriteLoop_size]; omega
  have hRest4 : CodeAt p 48 r3SumFinish := by
    simpa [r3SumWriteLoop_size, rSeqList_singleton] using codeAt_seq_right hRest3
  set U := threeSumToGeomBase A
  have hUlen : U.length = 3 * n := threeSumToGeomBase_length A
  have hbd_M : ∀ (k : ℕ) (hk : k < n), 0 ≤ 2 * A[k]'hk + 2 * M_Z ∧ 0 ≤ 2 * M_Z - A[k]'hk := by
    intro k hk
    have hle : (A[k]'hk).natAbs ≤ threeSumMaxAbs A := by
      have haux : ∀ (L : List ℤ) (a : ℤ), a ∈ L → a.natAbs ≤ threeSumMaxAbs L := by
        intro L; induction L with
        | nil => intro _ h; cases h
        | cons x xs ih =>
          intro a ha; rcases List.mem_cons.1 ha with rfl | hm
          · exact le_max_left _ _
          · exact (ih a hm).trans (le_max_right _ _)
      exact haux A (A[k]'hk) (List.getElem_mem hk)
    have habs : ((A[k]'hk).natAbs : ℤ) = |A[k]'hk| := Int.natCast_natAbs _
    have hM1 : M_Z = 1 + (threeSumMaxAbs A : ℤ) := by
      dsimp only [M_Z]; rw [threeSumShift_eq]; push_cast; ring
    have h2 : |A[k]'hk| ≤ (threeSumMaxAbs A : ℤ) := by omega
    exact ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
  have hWrRun : ∀ (i : ℕ) (z : Data realRAM 24) (hi : i ≤ n),
      z.regs gI = .inl i →
      z.regs gZeroW = .inl 0 → z.regs gOneW = .inl 1 → z.regs gSixW = .inl 6 →
      z.regs gZeroR = .inr 0 → z.regs gOneR = .inr 1 → z.regs gTwoR = .inr 2 →
      z.regs gTwoM = .inr (2 * (M_Z : ℝ)) →
      (∀ reg : Fin 24, reg ∉ [gI, gK, gAddr, gV, gNegR, gTmpR] → z.regs reg = x3.regs reg) →
      z.mem 0 = .inl n →
      (∀ (t : ℕ) (ht : t < i), z.mem (t + 1) = .inr (A[t]'(lt_of_lt_of_le ht hi) : ℝ)) →
      (∀ a, 6 * i + 1 ≤ a → z.mem a = encodeGeomBase U a) →
      ∃ (y : Data realRAM 24),
        RRuns w p 26 r3SumWriteLoop z y (21 * i + 2) ∧
        y.mem 0 = .inl n ∧
        (∀ a, 1 ≤ a → y.mem a = encodeGeomBase U a) ∧
        (∀ reg : Fin 24, reg ∉ [gI, gK, gAddr, gV, gNegR, gTmpR] → y.regs reg = x3.regs reg) := by
    intro i
    induction i with
    | zero =>
      intro z _ hzI hzZW _ _ _ _ _ _ hzRegs hz0 _ hzPost
      have hc := eval_cWordLt (w := w) hzZW hzI (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      exact ⟨z, RRuns.while_false hWrAt hWrPC hc, hz0, fun a ha ↦ hzPost a (by omega), hzRegs⟩
    | succ k ih =>
      intro z hk hzI hzZW hzOW hzSW hzZR hzOR hzTwoR hzTwoM hzRegs hz0 hzPre hzPost
      have hlt0 : 0 < k + 1 := Nat.succ_pos k
      have hc := eval_cWordLt (w := w) hzZW hzI (by omega) (by omega)
      simp only [hlt0, decide_true] at hc
      have hB : CodeAt p 28 r3SumWriteBody := codeAt_while_body hWrAt
      have hBsz : ∀ off ≤ 19, 28 + off < 2 ^ w := fun off hoff ↦ by omega
      have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (hBsz 1 (by omega))
        (eval_wordSub (x := z) (d := gK) hzI hzOW (by omega) (by omega))
      set w1 := z.set gK (.inl k)
      have hB2 := codeAt_seq_right hB
      have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2) (by simp; omega)
        (eval_load_real (x := w1) (d := gV) (a := gI) (addr := k + 1) (v := (A[k] : ℝ))
          (by simp +decide [w1, Data.set, Function.update, hzI]) (by omega)
          (by simpa [w1, Data.set] using hzPre k (Nat.lt_succ_self k)))
      set w2 := w1.set gV (.inr (A[k] : ℝ))
      have hB3 := codeAt_seq_right hB2
      have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
        (by simp; omega)
        (eval_mul (x := w2) (d := gTmpR) (a := gTwoR) (b := gV)
          (by simp +decide [w2, w1, Data.set, Function.update, hzTwoR]; rfl)
          (by simp +decide [w2, Data.set, Function.update]; rfl))
      set w3 := w2.set gTmpR (.inr (2 * (A[k] : ℝ)))
      have hB4 := codeAt_seq_right hB3
      have hs4 := RRuns.op (w := w) (codeAt_seq_left hB4)
        (by simp; omega)
        (eval_add (x := w3) (d := gTmpR) (a := gTmpR) (b := gTwoM)
          (by simp +decide [w3, Data.set, Function.update]; rfl)
          (by simp +decide [w3, w2, w1, Data.set, Function.update, hzTwoM]; rfl))
      set vA : ℝ := 2 * (A[k] : ℝ) + 2 * (M_Z : ℝ)
      set w4 := w3.set gTmpR (.inr vA)
      have hB5 := codeAt_seq_right hB4
      have hs5 := RRuns.op (w := w) (codeAt_seq_left hB5)
        (by simp; omega)
        (eval_wordMul (x := w4) (d := gAddr) (a := gSixW) (b := gK)
          (by simp +decide [w4, w3, w2, w1, Data.set, Function.update, hzSW]; rfl)
          (by simp +decide [w4, w3, w2, w1, Data.set, Function.update]; rfl)
          (by omega) (by omega) (by omega))
      set w5 := w4.set gAddr (.inl (6 * k))
      have hB6 := codeAt_seq_right hB5
      have hs6 := RRuns.op (w := w) (codeAt_seq_left hB6)
        (by simp; omega)
        (eval_wordAdd (x := w5) (d := gAddr) (a := gAddr) (b := gOneW)
          (by simp +decide [w5, Data.set, Function.update]; rfl)
          (by simp +decide [w5, w4, w3, w2, w1, Data.set, Function.update, hzOW]; rfl) (by omega))
      set w6 := w5.set gAddr (.inl (6 * k + 1))
      have hB7 := codeAt_seq_right hB6
      have hs7 := RRuns.op (w := w) (codeAt_seq_left hB7)
        (by simp; omega)
        (eval_store_real (x := w6) (a := gAddr) (s := gTmpR)
          (by simp +decide [w6, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [w6, w5, w4, Data.set, Function.update]; rfl))
      set w7 := w6.write (6 * k + 1) (.inr vA)
      have hB8 := codeAt_seq_right hB7
      have hs8 := RRuns.op (w := w) (codeAt_seq_left hB8)
        (by simp; omega)
        (eval_wordAdd (x := w7) (d := gAddr) (a := gAddr) (b := gOneW)
          (by simp +decide [w7, w6, Data.write, Data.set, Function.update]; rfl)
          (by simp +decide [w7, w6, w5, w4, w3, w2, w1, Data.write, Data.set, Function.update,
            hzOW]; rfl) (by omega))
      set w8 := w7.set gAddr (.inl (6 * k + 2))
      have hB9 := codeAt_seq_right hB8
      have hs9 := RRuns.op (w := w) (codeAt_seq_left hB9)
        (by simp; omega)
        (eval_store_real (x := w8) (a := gAddr) (s := gZeroR)
          (by simp +decide [w8, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [w8, w7, w6, w5, w4, w3, w2, w1, Data.write, Data.set, Function.update,
            hzZR]; rfl))
      set w9 := w8.write (6 * k + 2) (.inr 0)
      have hB10 := codeAt_seq_right hB9
      have hs10 := RRuns.op (w := w) (codeAt_seq_left hB10)
        (by simp; omega)
        (eval_sub (x := w9) (d := gNegR) (a := gTwoM) (b := gV)
          (by simp +decide [w9, w8, w7, w6, w5, w4, w3, w2, w1, Data.write, Data.set,
            Function.update, hzTwoM]; rfl)
          (by simp +decide [w9, w8, w7, w6, w5, w4, w3, w2, Data.write, Data.set,
            Function.update]; rfl))
      set vB : ℝ := 2 * (M_Z : ℝ) - (A[k] : ℝ)
      set w10 := w9.set gNegR (.inr vB)
      have hB11 := codeAt_seq_right hB10
      have hs11 := RRuns.op (w := w) (codeAt_seq_left hB11)
        (by simp; omega)
        (eval_wordAdd (x := w10) (d := gAddr) (a := gAddr) (b := gOneW)
          (by simp +decide [w10, w9, w8, Data.write, Data.set, Function.update]; rfl)
          (by simp +decide [w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, Data.write, Data.set,
            Function.update, hzOW]; rfl) (by omega))
      set w11 := w10.set gAddr (.inl (6 * k + 3))
      have hB12 := codeAt_seq_right hB11
      have hs12 := RRuns.op (w := w) (codeAt_seq_left hB12)
        (by simp; omega)
        (eval_store_real (x := w11) (a := gAddr) (s := gNegR)
          (by simp +decide [w11, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [w11, w10, Data.set, Function.update]; rfl))
      set w12 := w11.write (6 * k + 3) (.inr vB)
      have hB13 := codeAt_seq_right hB12
      have hs13 := RRuns.op (w := w) (codeAt_seq_left hB13)
        (by simp; omega)
        (eval_wordAdd (x := w12) (d := gAddr) (a := gAddr) (b := gOneW)
          (by simp +decide [w12, w11, Data.write, Data.set, Function.update]; rfl)
          (by simp +decide [w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, Data.write,
            Data.set, Function.update, hzOW]; rfl) (by omega))
      set w13 := w12.set gAddr (.inl (6 * k + 4))
      have hB14 := codeAt_seq_right hB13
      have hs14 := RRuns.op (w := w) (codeAt_seq_left hB14)
        (by simp; omega)
        (eval_store_real (x := w13) (a := gAddr) (s := gOneR)
          (by simp +decide [w13, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, Data.write,
            Data.set, Function.update, hzOR]; rfl))
      set w14 := w13.write (6 * k + 4) (.inr 1)
      have hB15 := codeAt_seq_right hB14
      have hs15 := RRuns.op (w := w) (codeAt_seq_left hB15)
        (by simp; omega)
        (eval_wordAdd (x := w14) (d := gAddr) (a := gAddr) (b := gOneW)
          (by simp +decide [w14, w13, Data.write, Data.set, Function.update]; rfl)
          (by simp +decide [w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1,
            Data.write, Data.set, Function.update, hzOW]; rfl) (by omega))
      set w15 := w14.set gAddr (.inl (6 * k + 5))
      have hB16 := codeAt_seq_right hB15
      have hs16 := RRuns.op (w := w) (codeAt_seq_left hB16)
        (by simp; omega)
        (eval_store_real (x := w15) (a := gAddr) (s := gTmpR)
          (by simp +decide [w15, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, Data.write,
            Data.set, Function.update]; rfl))
      set w16 := w15.write (6 * k + 5) (.inr vA)
      have hB17 := codeAt_seq_right hB16
      have hs17 := RRuns.op (w := w) (codeAt_seq_left hB17)
        (by simp; omega)
        (eval_wordAdd (x := w16) (d := gAddr) (a := gAddr) (b := gOneW)
          (by simp +decide [w16, w15, Data.write, Data.set, Function.update]; rfl)
          (by simp +decide [w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1,
            Data.write, Data.set, Function.update, hzOW]; rfl) (by omega))
      set w17 := w16.set gAddr (.inl (6 * k + 6))
      have hB18 := codeAt_seq_right hB17
      have hs18 := RRuns.op (w := w) (codeAt_seq_left hB18)
        (by simp; omega)
        (eval_store_real (x := w17) (a := gAddr) (s := gTwoR)
          (by simp +decide [w17, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [w17, w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2,
            w1, Data.write, Data.set, Function.update, hzTwoR]; rfl))
      set w18 := w17.write (6 * k + 6) (.inr 2)
      have hB19 := codeAt_seq_right hB18
      have hs19 := RRuns.op (w := w) hB19
        (by simp; omega)
        (eval_copy_word (x := w18) (d := gI) (s := gK)
          (by simp +decide [w18, w17, w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4,
            w3, w2, w1, Data.write, Data.set, Function.update]; rfl) (by omega))
      set w19 := w18.set gI (.inl k)
      have hbody : RRuns w p 28 r3SumWriteBody z w19 19 :=
        hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq (hs9.seq
          (hs10.seq (hs11.seq (hs12.seq (hs13.seq (hs14.seq (hs15.seq (hs16.seq (hs17.seq
            (hs18.seq hs19)))))))))))))))))
      have hmem_other : ∀ a, a ≠ 6 * k + 1 → a ≠ 6 * k + 2 → a ≠ 6 * k + 3 →
          a ≠ 6 * k + 4 → a ≠ 6 * k + 5 → a ≠ 6 * k + 6 → w19.mem a = z.mem a := by
        intro a h1 h2 h3 h4 h5 h6
        simp [w19, w18, w17, w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1,
          Data.set, Data.write, Function.update, h1, h2, h3, h4, h5, h6]
      have hU_get := threeSumToGeomBase_getElem A (by omega : k < A.length)
      have hbdK := hbd_M k (by omega)
      have hvA_eq : vA = (((2 * A[k]'(by omega) + 2 * M_Z).toNat : ℕ) : ℝ) := by
        have h1 : ((2 * A[k]'(by omega) + 2 * M_Z).toNat : ℤ) = 2 * A[k]'(by omega) + 2 * M_Z :=
          Int.toNat_of_nonneg hbdK.1
        have h2 : (((2 * A[k]'(by omega) + 2 * M_Z).toNat : ℕ) : ℝ) =
            ((2 * A[k]'(by omega) + 2 * M_Z : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; push_cast; rfl
      have hvB_eq : vB = (((2 * M_Z - A[k]'(by omega)).toNat : ℕ) : ℝ) := by
        have h1 : ((2 * M_Z - A[k]'(by omega)).toNat : ℤ) = 2 * M_Z - A[k]'(by omega) :=
          Int.toNat_of_nonneg hbdK.2
        have h2 : (((2 * M_Z - A[k]'(by omega)).toNat : ℕ) : ℝ) =
            ((2 * M_Z - A[k]'(by omega) : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; push_cast; rfl
      have hw19_post : ∀ a, 6 * k + 1 ≤ a → w19.mem a = encodeGeomBase U a := by
        intro a ha
        by_cases ha6 : 6 * (k + 1) + 1 ≤ a
        · rw [hmem_other a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hzPost a ha6
        · have hcases : a = 6 * k + 1 ∨ a = 6 * k + 2 ∨ a = 6 * k + 3 ∨
              a = 6 * k + 4 ∨ a = 6 * k + 5 ∨ a = 6 * k + 6 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
          · have hq : (6 * k + 1 - 1) / 2 = 3 * k := by omega
            have hr : (6 * k + 1 - 1) % 2 = 0 := by omega
            have hltU : 3 * k < U.length := by omega
            simp only [encodeGeomBase, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              hq, hr, hltU, ↓reduceDIte]
            dsimp only [U]; rw [hU_get.1]
            simp only [w19, w18, w17, w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, Data.set,
              Data.write, Function.update, show 6 * k + 1 ≠ 6 * k + 6 by omega,
              show 6 * k + 1 ≠ 6 * k + 5 by omega, show 6 * k + 1 ≠ 6 * k + 4 by omega,
              show 6 * k + 1 ≠ 6 * k + 3 by omega, show 6 * k + 1 ≠ 6 * k + 2 by omega]
            exact congrArg Sum.inr hvA_eq
          · have hq : (6 * k + 2 - 1) / 2 = 3 * k := by omega
            have hr : (6 * k + 2 - 1) % 2 = 1 := by omega
            have hltU : 3 * k < U.length := by omega
            simp only [encodeGeomBase, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
              ↓reduceIte, hq, hr, one_ne_zero, hltU, ↓reduceDIte]
            dsimp only [U]; rw [hU_get.1]
            simp [w19, w18, w17, w16, w15, w14, w13, w12, w11, w10, w9, Data.set, Data.write,
              Function.update]
          · have hq : (6 * k + 3 - 1) / 2 = 3 * k + 1 := by omega
            have hr : (6 * k + 3 - 1) % 2 = 0 := by omega
            have hltU : 3 * k + 1 < U.length := by omega
            simp only [encodeGeomBase, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
              ↓reduceIte, hq, hr, hltU, ↓reduceDIte]
            dsimp only [U]; rw [hU_get.2.1]
            simp only [w19, w18, w17, w16, w15, w14, w13, w12, Data.set, Data.write,
              Function.update, show 6 * k + 3 ≠ 6 * k + 6 by omega,
              show 6 * k + 3 ≠ 6 * k + 5 by omega, show 6 * k + 3 ≠ 6 * k + 4 by omega]
            exact congrArg Sum.inr hvB_eq
          · have hq : (6 * k + 4 - 1) / 2 = 3 * k + 1 := by omega
            have hr : (6 * k + 4 - 1) % 2 = 1 := by omega
            have hltU : 3 * k + 1 < U.length := by omega
            simp only [encodeGeomBase, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
              ↓reduceIte, hq, hr, one_ne_zero, hltU, ↓reduceDIte]
            dsimp only [U]; rw [hU_get.2.1]
            simp [w19, w18, w17, w16, w15, w14, Data.set, Data.write, Function.update]
          · have hq : (6 * k + 5 - 1) / 2 = 3 * k + 2 := by omega
            have hr : (6 * k + 5 - 1) % 2 = 0 := by omega
            have hltU : 3 * k + 2 < U.length := by omega
            simp only [encodeGeomBase, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
              ↓reduceIte, hq, hr, hltU, ↓reduceDIte]
            dsimp only [U]; rw [hU_get.2.2]
            simp only [w19, w18, w17, w16, Data.set, Data.write, Function.update,
              show 6 * k + 5 ≠ 6 * k + 6 by omega]
            exact congrArg Sum.inr hvA_eq
          · have hq : (6 * k + 6 - 1) / 2 = 3 * k + 2 := by omega
            have hr : (6 * k + 6 - 1) % 2 = 1 := by omega
            have hltU : 3 * k + 2 < U.length := by omega
            simp only [encodeGeomBase, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
              ↓reduceIte, hq, hr, one_ne_zero, hltU, ↓reduceDIte]
            dsimp only [U]; rw [hU_get.2.2]
            simp [w19, w18, Data.set, Data.write, Function.update]
      have hw19_regs : ∀ reg : Fin 24, reg ∉ [gI, gK, gAddr, gV, gNegR, gTmpR] →
          w19.regs reg = x3.regs reg := by
        intro reg hreg
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hreg
        simp only [w19, w18, w17, w16, w15, w14, w13, w12, w11, w10, w9, w8, w7, w6, w5, w4, w3,
          w2, w1, Data.set, Data.write, Function.update, r1, r2, r3, r4, r5, r6]
        exact hzRegs reg (by simp [r1, r2, r3, r4, r5, r6])
      obtain ⟨y, hyR, hy0, hyPost, hyRegs⟩ := ih w19 (by omega)
        (by simp +decide [w19, Data.set, Function.update])
        (by rw [hw19_regs gZeroW (by decide), ← hzRegs gZeroW (by decide)]; exact hzZW)
        (by rw [hw19_regs gOneW (by decide), ← hzRegs gOneW (by decide)]; exact hzOW)
        (by rw [hw19_regs gSixW (by decide), ← hzRegs gSixW (by decide)]; exact hzSW)
        (by rw [hw19_regs gZeroR (by decide), ← hzRegs gZeroR (by decide)]; exact hzZR)
        (by rw [hw19_regs gOneR (by decide), ← hzRegs gOneR (by decide)]; exact hzOR)
        (by rw [hw19_regs gTwoR (by decide), ← hzRegs gTwoR (by decide)]; exact hzTwoR)
        (by rw [hw19_regs gTwoM (by decide), ← hzRegs gTwoM (by decide)]; exact hzTwoM)
        hw19_regs
        (by rw [hmem_other 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hz0)
        (fun t ht ↦ by
          rw [hmem_other (t + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hzPre t (by omega))
        hw19_post
      refine ⟨y, ?_, hy0, hyPost, hyRegs⟩
      have hrun := RRuns.while_step hWrAt hWrPC hc hbody hyR
      exact (show 19 + 2 + (21 * k + 2) = 21 * (k + 1) + 2 by omega) ▸ hrun
  have hx3_keep : ∀ reg : Fin 24, reg ∉ [gI, gAddr, gV, gNegR, gM, gTwoM] →
      x3.regs reg = x1.regs reg := by
    intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hreg
    simp only [x3, p2, p1, Data.set, Function.update, r1, r5, r6]
    exact hx2Regs reg (by simp [r1, r2, r3, r4, r5])
  obtain ⟨x4, hR4, _, hx4Post, hx4Regs⟩ := hWrRun n x3 le_rfl
    (by simp +decide [x3, Data.set, Function.update])
    ((hx3_keep gZeroW (by decide)).trans hx1ZW)
    ((hx3_keep gOneW (by decide)).trans hx1OW)
    ((hx3_keep gSixW (by decide)).trans hx1SW)
    ((hx3_keep gZeroR (by decide)).trans hx1ZR)
    ((hx3_keep gOneR (by decide)).trans hx1OR)
    ((hx3_keep gTwoR (by decide)).trans hx1TwoR)
    (by simp +decide [x3, p2, Data.set, Function.update]; ring)
    (fun _ _ ↦ rfl)
    (by simp [x3, p2, p1, Data.set, hx2M, encodeThreeSumInt, encodeThreeSumReal, n])
    (fun t ht ↦ by
      simp only [x3, p2, p1, Data.set, hx2M, encodeThreeSumInt, encodeThreeSumReal,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        List.length_map, show t < A.length from ht, ↓reduceDIte, List.getElem_map])
    (fun a ha ↦ by
      have h1 : x3.mem a = .inl 0 := by
        have h0 : a ≠ 0 := by omega
        have hlt : ¬(a - 1 < n) := by omega
        simp [x3, p2, p1, Data.set, hx2M, encodeThreeSumInt, encodeThreeSumReal, h0, hlt, n]
      have h2 : encodeGeomBase U a = .inl 0 := by
        have h0 : a ≠ 0 := by omega
        have hlt : ¬((a - 1) / 2 < 3 * n) := by omega
        simp [encodeGeomBase, hUlen, h0, hlt]
      rw [h1, h2])
  -- Step 5: `r3SumFinish` (`mem 0 := .inl (3 * n)` + `rZeroRegs 24`, 26 instructions).
  have hF1 := RRuns.op (w := w) (codeAt_seq_left hRest4) (by omega)
    (eval_wordMul (x := x4) (d := gAddr) (a := gThreeW) (b := gN)
      ((hx4Regs gThreeW (by decide)).trans ((hx3_keep gThreeW (by decide)).trans hx1TW))
      ((hx4Regs gN (by decide)).trans ((hx3_keep gN (by decide)).trans hx1N))
      (by omega) (by omega) (by omega))
  set f1 := x4.set gAddr (.inl (3 * n))
  have hRest4b := codeAt_seq_right hRest4
  have hF2 := RRuns.op (w := w) (codeAt_seq_left hRest4b) (by simp; omega)
    (eval_store_word (x := f1) (a := gZeroW) (s := gAddr) (addr := 0) (k := 3 * n)
      (by
        have hz := (hx4Regs gZeroW (by decide)).trans ((hx3_keep gZeroW (by decide)).trans hx1ZW)
        simp +decide [f1, Data.set, Function.update, hz])
      (by omega) (by simp +decide [f1, Data.set, Function.update]) (by omega))
  set f2 := f1.write 0 (.inl (3 * n))
  have hRest4c : CodeAt p (48 + (rWordMul gAddr gThreeW gN).size + (rStore gZeroW gAddr).size)
      (rZeroRegs 24) := by
    simpa [r3SumFinish, rSeqList_singleton] using codeAt_seq_right hRest4b
  have hF3 := rZeroRegs_spec (w := w) hRest4c
    (by
      have h1 : (rWordMul gAddr gThreeW gN).size = 1 := rfl
      have h2 : (rStore gZeroW gAddr).size = 1 := rfl
      rw [h1, h2, rZeroRegs_size]; omega) f2
  have hf2_mem : f2.mem = encodeGeomBase U := by
    funext a
    by_cases ha0 : a = 0
    · subst ha0; simp [f2, Data.write, encodeGeomBase, hUlen]
    · simp only [f2, f1, Data.write, Data.set, Function.update, ha0]
      exact hx4Post a (Nat.pos_of_ne_zero ha0)
  have hF3' : RRuns w p (48 + (rWordMul gAddr gThreeW gN).size + (rStore gZeroW gAddr).size)
      (rZeroRegs 24) f2 (Data.init (.inl 0) (encodeGeomBase U)) 24 := by
    rwa [hf2_mem] at hF3
  have hR5 : RRuns w p 48 r3SumFinish x4 (Data.init (.inl 0) (encodeGeomBase U)) 26 :=
    hF1.seq (hF2.seq hF3')
  -- Assemble all 5 blocks.
  have hR45 : RRuns w p 26 (rSeqList [r3SumWriteLoop, r3SumFinish]) x3
      (Data.init (.inl 0) (encodeGeomBase U)) (21 * n + 2 + 26) :=
    hR4.seq (by rwa [r3SumWriteLoop_size])
  have hR345 : RRuns w p 23 (rSeqList [r3SumPrepM, r3SumWriteLoop, r3SumFinish]) x2
      (Data.init (.inl 0) (encodeGeomBase U)) (3 + (21 * n + 2 + 26)) :=
    hR3.seq (by rwa [r3SumPrepM_size])
  have hR2345 : RRuns w p 10 (rSeqList [r3SumMaxLoop, r3SumPrepM, r3SumWriteLoop, r3SumFinish]) x1
      (Data.init (.inl 0) (encodeGeomBase U)) (stMax + (3 + (21 * n + 2 + 26))) :=
    hR2.seq (by rwa [r3SumMaxLoop_size])
  have hAll : RRuns w p 0 rThreeSumToGeomBase x0
      (Data.init (.inl 0) (encodeGeomBase U)) (10 + (stMax + (3 + (21 * n + 2 + 26)))) :=
    hR1.seq (by rwa [r3SumInit_size])
  refine ⟨10 + (stMax + (3 + (21 * n + 2 + 26))), ?_, by omega⟩
  exact hAll.toRuns_assemble

/-- **Theorem 5.3 (Gajentaan–Overmars 1995)** (`main.tex:508-510`):
**GeomBase** cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for any `ε > 0` unless
**Conjecture 5.2** (`ThreeSumIntConjecture`) fails. -/
theorem thm_geomBase_3sum (hConj : ThreeSumIntConjecture) :
    ∀ ε : ℝ, 0 < ε →
      ¬RealRAMDecidableInTime GeomBase List.length encodeGeomBase (fun n ↦ (n : ℝ) ^ (2 - ε)) := by
  intro ε hε hDec
  obtain ⟨δ, hδ, hDec3⟩ := realRAM_reduce_subquad
    (P := ThreeSumInt) (sizeA := List.length) (encA := encodeThreeSumInt)
    (Q := GeomBase) (sizeB := List.length) (encB := encodeGeomBase)
    (rThreeSumToGeomBase.assemble 0) 45 3 0 8 (by decide)
    (fun A w hw ↦ by
      obtain ⟨t, hRun, ht⟩ := rThreeSumToGeomBase_spec A (w := w) (by omega)
      have hcl : 1 ≤ Nat.clog 2 (A.length + 2) := by
        by_contra h0; push Not at h0
        have h0' : Nat.clog 2 (A.length + 2) = 0 := by omega
        have hle := Nat.le_pow_clog (by decide : 1 < 2) (A.length + 2)
        rw [h0'] at hle; omega
      have ht' : t ≤ 45 * A.length * Nat.clog 2 (A.length + 2) + 45 := by nlinarith
      exact ⟨threeSumToGeomBase A, t, hRun, ht', by rw [threeSumToGeomBase_length]; omega,
        (geomBase_threeSumToGeomBase_iff A).symm⟩)
    hε hDec
  exact hConj δ hδ hDec3

end Papers.arxiv_2604_23330

end
