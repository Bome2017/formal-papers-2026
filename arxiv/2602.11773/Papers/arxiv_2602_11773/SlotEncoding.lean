module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Gutowski, Mikołaj Rams, "A Note on
   the Complexity of Directed Clique", arXiv:2602.11773 (v1), https://arxiv.org/abs/2602.11773v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11773.Reduction

/-!
# Active-Slot Arithmetic Encoding of the Reduction Vertex Set

This module formalizes the active-slot arithmetic encoding and concrete `Fin (N Φ)` vertex
enumeration for the Section 2 reduction of Grzegorz Gutowski and Mikołaj Rams, *"A Note on the
Complexity of Directed Clique"* (`arXiv:2602.11773v1`), under standard Lean axioms:

1. **Quotient-remainder gadget vertex codes (`validBinCode`, `validCopyCode`, `binToCode`,
   `copyToCode`, `binOfCode`, `copyOfCode`)**:
   encodes `BinaryVertex t` into `0, ..., 7 * t - 1` and `CopyIntVertex t` into
   `0, ..., 11 * t - 1` with explicit validity predicates and inverse decoders.
2. **Candidate slot range and active-slot bijection (`xSlotLimit`, `ySlotLimit`, `slotBound`,
   `isActiveSlot`, `vertexToSlot`, `slotToVertex`, `activeSlotEquiv`)**:
   embeds `ReductionVertex Φ` injectively into `0, ..., slotBound Φ - 1` and proves an explicit
   equivalence with `{s : Fin (slotBound Φ) // isActiveSlot Φ s.1 = true}` when
   `6 < Φ.clauses.length`.
3. **Order-preserving `Fin (N Φ)` enumeration (`activeSlots`, `N`, `filter_range_getElem_iff`,
   `finEquivActiveSlot`, `finReductionEquiv`)**:
   enumerates active slots in strictly increasing order with zero dummy vertices and constructs
   `finReductionEquiv : Fin (N Φ) ≃ ReductionVertex Φ`.

## Main declarations

- `Papers.arxiv_2602_11773.validBinCode`
- `Papers.arxiv_2602_11773.validCopyCode`
- `Papers.arxiv_2602_11773.slotBound`
- `Papers.arxiv_2602_11773.isActiveSlot`
- `Papers.arxiv_2602_11773.vertexToSlot`
- `Papers.arxiv_2602_11773.slotToVertex`
- `Papers.arxiv_2602_11773.activeSlotEquiv`
- `Papers.arxiv_2602_11773.activeSlots`
- `Papers.arxiv_2602_11773.N`
- `Papers.arxiv_2602_11773.finEquivActiveSlot`
- `Papers.arxiv_2602_11773.finReductionEquiv`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`, Section 2,
  lines 347–360): finite vertex-set realization of the reduction digraph `G` from
  `Existential-2-Level-3-CNF`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_11773

open Computability

private lemma mul_add_div_eq {a b c : ℕ} (hb : 0 < b) (hc : c < b) : (a * b + c) / b = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, zero_add]

private lemma mul_add_mod_eq {a b c : ℕ} (hc : c < b) : (a * b + c) % b = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

/-- Variable index of the `p`-th literal of clause `k` in `Φ` (defaulting out of range). -/
def litVarNat (Φ : Sigma2ThreeSATInstance) (k p : ℕ) : ℕ :=
  let ψ := sigma2ToThreeSAT Φ
  if decide (p = 0) then clauseLit1Var ψ k else if decide (p = 1) then clauseLit2Var ψ k
  else clauseLit3Var ψ k

/-- Polarity bit of the `p`-th literal of clause `k` in `Φ` (defaulting out of range). -/
def litPolBool (Φ : Sigma2ThreeSATInstance) (k p : ℕ) : Bool :=
  let ψ := sigma2ToThreeSAT Φ
  if decide (p = 0) then clauseLit1Pol ψ k else if decide (p = 1) then clauseLit2Pol ψ k
  else clauseLit3Pol ψ k

/-- Agreement of `litVarNat` with `(occLit Φ k p).1.1` on in-bounds indices. -/
lemma litVarNat_eq (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3) :
    litVarNat Φ k.1 p.1 = (occLit Φ k p).1.1 := by
  rcases p with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
    simp [litVarNat, occLit_def, sigma2ToThreeSAT_def]

/-- Agreement of `litPolBool` with `(occLit Φ k p).2` on in-bounds indices. -/
lemma litPolBool_eq (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3) :
    litPolBool Φ k.1 p.1 = (occLit Φ k p).2 := by
  rcases p with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;>
    simp [litPolBool, occLit_def, sigma2ToThreeSAT_def]

/-- Arithmetic `X`-occurrence test on raw clause and literal indices `(k, p)`. -/
def isXOccNat (Φ : Sigma2ThreeSATInstance) (k p : ℕ) : Bool :=
  decide (litVarNat Φ k p < Φ.numX)

private lemma isXOccNat_eq (Φ : Sigma2ThreeSATInstance) (k : Fin Φ.clauses.length) (p : Fin 3) :
    isXOccNat Φ k.1 p.1 = isXOcc Φ k p := by
  rw [isXOccNat, litVarNat_eq, isXOcc_def]

/-- Arithmetic copy-pair test on raw clause and literal indices `(k₁, p₁, k₂, p₂)`. -/
def isCopyPairNat (Φ : Sigma2ThreeSATInstance) (k₁ p₁ k₂ p₂ : ℕ) : Bool :=
  decide (k₁ < k₂) && isXOccNat Φ k₁ p₁ && isXOccNat Φ k₂ p₂ &&
    decide (litVarNat Φ k₁ p₁ = litVarNat Φ k₂ p₂)

private lemma isCopyPairNat_eq (Φ : Sigma2ThreeSATInstance) (k₁ k₂ : Fin Φ.clauses.length)
    (p₁ p₂ : Fin 3) : isCopyPairNat Φ k₁.1 p₁.1 k₂.1 p₂.1 = isCopyPairBool Φ k₁ p₁ k₂ p₂ := by
  rw [isCopyPairNat, isXOccNat_eq, isXOccNat_eq, litVarNat_eq, litVarNat_eq, isCopyPairBool_def]
  simp only [Fin.ext_iff]

/-- Validity test for a quotient-remainder code `r < 7 * t` representing `BinaryVertex t`. -/
def validBinCode (t r : ℕ) : Bool :=
  let q := r / t; let idx := r % t
  (decide (q < 4) && decide (idx = 0)) || (decide (q = 4) && decide (idx < t - 2)) ||
    ((decide (q = 5) || decide (q = 6)) && decide (idx < t - 1))

/-- Validity test for a quotient-remainder code `r < 11 * t` representing `CopyIntVertex t`. -/
def validCopyCode (t r : ℕ) : Bool :=
  let q := r / t; let idx := r % t
  (decide (q < 7) && validBinCode t r) ||
    (decide (7 ≤ q) && decide (q < 11) && decide (idx < t - 3))

/-- Quotient-remainder encoding of `BinaryVertex t` into `0, ..., 7 * t - 1`. -/
def binToCode {t : ℕ} : BinaryVertex t → ℕ
  | .x => 0 | .xF => t | .xT => 2 * t | .w => 3 * t
  | .aPrime i => 4 * t + i.1 | .aF i => 5 * t + i.1 | .aT i => 6 * t + i.1

/-- Quotient-remainder encoding of `CopyIntVertex t` into `0, ..., 11 * t - 1`. -/
def copyToCode {t : ℕ} : CopyIntVertex t → ℕ
  | .mid v => binToCode v
  | .a1 i => 7 * t + i.1 | .a2 i => 8 * t + i.1 | .a3 i => 9 * t + i.1 | .a4 i => 10 * t + i.1

/-- Middle binary-gadget vertices encode inside `CopyIntVertex t` via `binToCode`. -/
@[simp] lemma copyToCode_mid {t : ℕ} (v : BinaryVertex t) :
    copyToCode (.mid v) = binToCode v := rfl

/-- Upper bound `binToCode v < 7 * t` when `2 ≤ t`. -/
lemma binToCode_lt {t : ℕ} (ht : 2 ≤ t) (v : BinaryVertex t) : binToCode v < 7 * t := by
  cases v <;> simp only [binToCode] <;> omega

/-- Quotient tag `binToCode v / t` of an encoded `BinaryVertex t` when `2 ≤ t`. -/
lemma binToCode_div {t : ℕ} (ht : 2 ≤ t) (v : BinaryVertex t) :
    binToCode v / t = match v with
      | .x => 0 | .xF => 1 | .xT => 2 | .w => 3 | .aPrime _ => 4 | .aF _ => 5 | .aT _ => 6 := by
  have ht0 : 0 < t := by omega
  cases v with
  | x => exact Nat.zero_div t
  | xF => exact Nat.div_self ht0
  | xT => exact Nat.mul_div_left 2 ht0
  | w => exact Nat.mul_div_left 3 ht0
  | aPrime i | aF i | aT i => exact mul_add_div_eq ht0 (by omega)

/-- Remainder coordinate `binToCode v % t` of an encoded `BinaryVertex t` when `2 ≤ t`. -/
lemma binToCode_mod {t : ℕ} (ht : 2 ≤ t) (v : BinaryVertex t) :
    binToCode v % t = match v with
      | .x | .xF | .xT | .w => 0 | .aPrime i => i.1 | .aF i => i.1 | .aT i => i.1 := by
  cases v with
  | x => exact Nat.zero_mod t
  | xF => exact Nat.mod_self t
  | xT => exact Nat.mul_mod_left 2 t
  | w => exact Nat.mul_mod_left 3 t
  | aPrime i | aF i | aT i => exact mul_add_mod_eq (by omega)

private lemma copyToCode_lt {t : ℕ} (ht : 3 ≤ t) (u : CopyIntVertex t) :
    copyToCode u < 11 * t := by
  cases u with
  | mid v => have := binToCode_lt (by omega) v; simp only [copyToCode]; omega
  | a1 i | a2 i | a3 i | a4 i => simp only [copyToCode]; omega

/-- Quotient tag `copyToCode u / t` of an encoded `CopyIntVertex t` when `3 ≤ t`. -/
lemma copyToCode_div {t : ℕ} (ht : 3 ≤ t) (u : CopyIntVertex t) :
    copyToCode u / t = match u with
      | .mid v => binToCode v / t | .a1 _ => 7 | .a2 _ => 8 | .a3 _ => 9 | .a4 _ => 10 := by
  have ht0 : 0 < t := by omega
  cases u with
  | mid _ => rfl
  | a1 i | a2 i | a3 i | a4 i => exact mul_add_div_eq ht0 (by omega)

/-- Remainder coordinate `copyToCode u % t` of an encoded `CopyIntVertex t` when `3 ≤ t`. -/
lemma copyToCode_mod {t : ℕ} (ht : 3 ≤ t) (u : CopyIntVertex t) :
    copyToCode u % t = match u with
      | .mid v => binToCode v % t
      | .a1 i => i.1 | .a2 i => i.1 | .a3 i => i.1 | .a4 i => i.1 := by
  cases u with
  | mid _ => rfl
  | a1 i | a2 i | a3 i | a4 i => exact mul_add_mod_eq (by omega)

private lemma binToCode_valid {t : ℕ} (ht : 2 ≤ t) (v : BinaryVertex t) :
    validBinCode t (binToCode v) = true := by
  cases v with
  | x | xF | xT | w => simp [validBinCode, binToCode_div ht, binToCode_mod ht]
  | aPrime i | aF i | aT i => simp [validBinCode, binToCode_div ht, binToCode_mod ht, i.2]

private lemma copyToCode_valid {t : ℕ} (ht : 3 ≤ t) (u : CopyIntVertex t) :
    validCopyCode t (copyToCode u) = true := by
  have ht0 : 0 < t := by omega
  cases u with
  | mid v =>
    have hq : binToCode v / t < 7 :=
      (Nat.div_lt_iff_lt_mul ht0).mpr (by have := binToCode_lt (by omega) v; omega)
    simp [validCopyCode, copyToCode, hq, binToCode_valid (by omega) v]
  | a1 i | a2 i | a3 i | a4 i => simp [validCopyCode, copyToCode_div ht, copyToCode_mod ht, i.2]

private lemma validBinCode_iff {t r : ℕ} :
    validBinCode t r = true ↔
      (r / t < 4 ∧ r % t = 0) ∨ (r / t = 4 ∧ r % t < t - 2) ∨
        ((r / t = 5 ∨ r / t = 6) ∧ r % t < t - 1) := by
  simp only [validBinCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

private lemma validCopyCode_iff {t r : ℕ} :
    validCopyCode t r = true ↔
      (r / t < 7 ∧ validBinCode t r = true) ∨ (7 ≤ r / t ∧ r / t < 11 ∧ r % t < t - 3) := by
  simp only [validCopyCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Inverse decoder from valid arithmetic codes `r` to `BinaryVertex t`. -/
def binOfCode {t : ℕ} (r : ℕ) (hv : validBinCode t r = true) : BinaryVertex t :=
  if h0 : r / t = 0 then .x else if h1 : r / t = 1 then .xF
  else if h2 : r / t = 2 then .xT else if h3 : r / t = 3 then .w
  else if h4 : r / t = 4 then .aPrime ⟨r % t, by
    rcases validBinCode_iff.mp hv with ⟨h, _⟩ | ⟨_, hi⟩ | ⟨h | h, _⟩ <;> omega⟩
  else if h5 : r / t = 5 then .aF ⟨r % t, by
    rcases validBinCode_iff.mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hi⟩ <;> omega⟩
  else .aT ⟨r % t, by
    rcases validBinCode_iff.mp hv with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hi⟩ <;>
      (generalize r / t = q at *; omega)⟩

private lemma binOfCode_binToCode {t : ℕ} (ht : 2 ≤ t) (v : BinaryVertex t) :
    binOfCode (binToCode v) (binToCode_valid ht v) = v := by
  cases v with
  | x | xF | xT | w => simp [binOfCode, binToCode_div ht]
  | aPrime i | aF i | aT i => simp [binOfCode, binToCode_div ht, binToCode_mod ht]

private lemma binToCode_binOfCode {t : ℕ} (r : ℕ) (hv : validBinCode t r = true) :
    binToCode (binOfCode r hv) = r := by
  have hdm : r / t * t + r % t = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r t
  have hval := validBinCode_iff.mp hv; generalize hq : r / t = q at hdm hval
  rcases hval with ⟨hlt, _⟩ | ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩
  · rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
      (simp [binOfCode, hq, binToCode]; omega)
  all_goals simp [binOfCode, hq, binToCode]; omega

/-- Inverse decoder from valid arithmetic codes `r` to `CopyIntVertex t`. -/
def copyOfCode {t : ℕ} (r : ℕ) (hv : validCopyCode t r = true) : CopyIntVertex t :=
  if h7 : r / t < 7 then .mid (binOfCode r (by
    rcases validCopyCode_iff.mp hv with ⟨_, hb⟩ | ⟨_, _, _⟩ <;> [exact hb; omega]))
  else if h7e : r / t = 7 then .a1 ⟨r % t, by
    rcases validCopyCode_iff.mp hv with ⟨_, _⟩ | ⟨_, _, hi⟩ <;> [omega; exact hi]⟩
  else if h8e : r / t = 8 then .a2 ⟨r % t, by
    rcases validCopyCode_iff.mp hv with ⟨_, _⟩ | ⟨_, _, hi⟩ <;> [omega; exact hi]⟩
  else if h9e : r / t = 9 then .a3 ⟨r % t, by
    rcases validCopyCode_iff.mp hv with ⟨_, _⟩ | ⟨_, _, hi⟩ <;> [omega; exact hi]⟩
  else .a4 ⟨r % t, by
    rcases validCopyCode_iff.mp hv with ⟨_, _⟩ | ⟨_, _, hi⟩ <;> [omega; exact hi]⟩

private lemma copyOfCode_copyToCode {t : ℕ} (ht : 3 ≤ t) (u : CopyIntVertex t) :
    copyOfCode (copyToCode u) (copyToCode_valid ht u) = u := by
  have ht0 : 0 < t := by omega
  cases u with
  | mid v =>
    have hq : binToCode v / t < 7 :=
      (Nat.div_lt_iff_lt_mul ht0).mpr (by have := binToCode_lt (by omega) v; omega)
    simp only [copyOfCode, copyToCode, hq, ↓reduceDIte]
    exact congrArg CopyIntVertex.mid (binOfCode_binToCode (by omega) v)
  | a1 i | a2 i | a3 i | a4 i => simp [copyOfCode, copyToCode_div ht, copyToCode_mod ht]

private lemma copyToCode_copyOfCode {t : ℕ} (r : ℕ) (hv : validCopyCode t r = true) :
    copyToCode (copyOfCode r hv) = r := by
  have hdm : r / t * t + r % t = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r t
  by_cases h7 : r / t < 7
  · simp only [copyOfCode, h7, ↓reduceDIte, copyToCode]; exact binToCode_binOfCode r _
  · have hval := validCopyCode_iff.mp hv; generalize hq : r / t = q at hdm h7 hval
    rcases hval with ⟨hlt, _⟩ | ⟨_, _, _⟩
    · exact (h7 hlt).elim
    · rcases (by omega : q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10) with rfl | rfl | rfl | rfl <;>
        (simp [copyOfCode, hq, copyToCode]; omega)

/-- Upper endpoint of the `xBin` slot range `0, ..., xSlotLimit Φ - 1`. -/
def xSlotLimit (Φ : Sigma2ThreeSATInstance) : ℕ :=
  3 * Φ.clauses.length * (7 * reductionTarget Φ)

/-- Upper endpoint of the `yPair` slot range `xSlotLimit Φ, ..., ySlotLimit Φ - 1`. -/
def ySlotLimit (Φ : Sigma2ThreeSATInstance) : ℕ := xSlotLimit Φ + 6 * Φ.clauses.length

/-- Monotonicity `xSlotLimit Φ ≤ ySlotLimit Φ`. -/
lemma xSlotLimit_le_ySlotLimit (Φ : Sigma2ThreeSATInstance) : xSlotLimit Φ ≤ ySlotLimit Φ :=
  Nat.le_add_right _ _

/-- Arithmetic upper bound on candidate vertex slot codes for `ReductionVertex Φ`. -/
def slotBound (Φ : Sigma2ThreeSATInstance) : ℕ :=
  ySlotLimit Φ + (3 * Φ.clauses.length) * (3 * Φ.clauses.length) * (11 * reductionTarget Φ)

/-- Definitional unfolding of `slotBound`. -/
lemma slotBound_def (Φ : Sigma2ThreeSATInstance) :
    slotBound Φ =
      ySlotLimit Φ + (3 * Φ.clauses.length) * (3 * Φ.clauses.length) * (11 * reductionTarget Φ) :=
  rfl

/-- Boolean test identifying which natural numbers `s < slotBound Φ` encode a valid vertex in
`ReductionVertex Φ`. -/
def isActiveSlot (Φ : Sigma2ThreeSATInstance) (s : ℕ) : Bool :=
  let c := Φ.clauses.length; let t := reductionTarget Φ
  let xLim := xSlotLimit Φ; let yLim := ySlotLimit Φ
  if decide (s < xLim) then
    let kp := s / (7 * t)
    isXOccNat Φ (kp / 3) (kp % 3) && validBinCode t (s % (7 * t))
  else if decide (s < yLim) then
    let kp := (s - xLim) / 2
    !(isXOccNat Φ (kp / 3) (kp % 3))
  else if decide (s < slotBound Φ) then
    let u := s - yLim; let pair := u / (11 * t)
    let kp₁ := pair / (3 * c); let kp₂ := pair % (3 * c)
    isCopyPairNat Φ (kp₁ / 3) (kp₁ % 3) (kp₂ / 3) (kp₂ % 3) && validCopyCode t (u % (11 * t))
  else false

/-- Definitional unfolding of `isActiveSlot`. -/
lemma isActiveSlot_def (Φ : Sigma2ThreeSATInstance) (s : ℕ) :
    isActiveSlot Φ s =
      (let c := Φ.clauses.length; let t := reductionTarget Φ
       let xLim := xSlotLimit Φ; let yLim := ySlotLimit Φ
       if decide (s < xLim) then
         let kp := s / (7 * t)
         isXOccNat Φ (kp / 3) (kp % 3) && validBinCode t (s % (7 * t))
       else if decide (s < yLim) then
         let kp := (s - xLim) / 2
         !(isXOccNat Φ (kp / 3) (kp % 3))
       else if decide (s < slotBound Φ) then
         let u := s - yLim; let pair := u / (11 * t)
         let kp₁ := pair / (3 * c); let kp₂ := pair % (3 * c)
         isCopyPairNat Φ (kp₁ / 3) (kp₁ % 3) (kp₂ / 3) (kp₂ % 3) &&
           validCopyCode t (u % (11 * t))
       else false) := rfl

/-- Canonical arithmetic slot code for each vertex of `ReductionVertex Φ`. -/
def vertexToSlot (Φ : Sigma2ThreeSATInstance) : ReductionVertex Φ → ℕ
  | .xBin k p _ v => (k.1 * 3 + p.1) * (7 * reductionTarget Φ) + binToCode v
  | .yPair k p _ b => xSlotLimit Φ + (k.1 * 3 + p.1) * 2 + cond b 1 0
  | .copyInt k₁ p₁ k₂ p₂ _ u =>
    ySlotLimit Φ +
      ((k₁.1 * 3 + p₁.1) * (3 * Φ.clauses.length) + (k₂.1 * 3 + p₂.1)) *
        (11 * reductionTarget Φ) + copyToCode u

/-- Every `xBin` vertex encodes below `xSlotLimit Φ` when `6 < Φ.clauses.length`. -/
lemma xBin_slot_lt {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h) (v : BinaryVertex (reductionTarget Φ)) :
    vertexToSlot Φ (.xBin k p h v) < xSlotLimit Φ := by
  have ht : 2 ≤ reductionTarget Φ := by rw [reductionTarget_def]; omega
  have hv := binToCode_lt ht v
  have hm := Nat.mul_le_mul_right (7 * reductionTarget Φ)
    (by omega : k.1 * 3 + p.1 + 1 ≤ 3 * Φ.clauses.length)
  simp only [vertexToSlot, xSlotLimit, Nat.add_one_mul] at hm ⊢; omega

/-- Clause-literal quotient of an `xBin` slot code. -/
lemma xBin_slot_div {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h) (v : BinaryVertex (reductionTarget Φ)) :
    vertexToSlot Φ (.xBin k p h v) / (7 * reductionTarget Φ) = k.1 * 3 + p.1 :=
  mul_add_div_eq (by rw [reductionTarget_def]; omega)
    (binToCode_lt (by rw [reductionTarget_def]; omega) v)

/-- Gadget-vertex remainder of an `xBin` slot code. -/
lemma xBin_slot_mod {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (k : Fin Φ.clauses.length) (p : Fin 3) (h) (v : BinaryVertex (reductionTarget Φ)) :
    vertexToSlot Φ (.xBin k p h v) % (7 * reductionTarget Φ) = binToCode v :=
  mul_add_mod_eq (binToCode_lt (by rw [reductionTarget_def]; omega) v)

/-- Offset coordinate of a `yPair` slot code above `xSlotLimit Φ`. -/
lemma yPair_slot_sub {Φ : Sigma2ThreeSATInstance} (k : Fin Φ.clauses.length) (p : Fin 3)
    (h) (b : Bool) :
    vertexToSlot Φ (.yPair k p h b) - xSlotLimit Φ = (k.1 * 3 + p.1) * 2 + cond b 1 0 := by
  simp only [vertexToSlot]; omega

/-- Range bounds placing every `yPair` slot code in `[xSlotLimit Φ, ySlotLimit Φ)`. -/
lemma yPair_slot_bounds {Φ : Sigma2ThreeSATInstance} (k : Fin Φ.clauses.length) (p : Fin 3)
    (h) (b : Bool) : ¬ vertexToSlot Φ (.yPair k p h b) < xSlotLimit Φ ∧
      vertexToSlot Φ (.yPair k p h b) < ySlotLimit Φ := by
  have hb : cond b 1 0 < 2 := by cases b <;> decide
  simp only [vertexToSlot, ySlotLimit]; omega

/-- Lower-bound exclusions placing every `copyInt` slot code at or above `ySlotLimit Φ`. -/
lemma copyInt_slot_bounds {Φ : Sigma2ThreeSATInstance}
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h) (u : CopyIntVertex (reductionTarget Φ)) :
    ¬ vertexToSlot Φ (.copyInt k₁ p₁ k₂ p₂ h u) < xSlotLimit Φ ∧
      ¬ vertexToSlot Φ (.copyInt k₁ p₁ k₂ p₂ h u) < ySlotLimit Φ := by
  simp only [vertexToSlot, ySlotLimit]; omega

private lemma copyInt_slot_sub {Φ : Sigma2ThreeSATInstance}
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h) (u : CopyIntVertex (reductionTarget Φ)) :
    vertexToSlot Φ (.copyInt k₁ p₁ k₂ p₂ h u) - ySlotLimit Φ =
      ((k₁.1 * 3 + p₁.1) * (3 * Φ.clauses.length) + (k₂.1 * 3 + p₂.1)) *
        (11 * reductionTarget Φ) + copyToCode u := by simp only [vertexToSlot]; omega

/-- Copy-pair quotient of a `copyInt` slot code above `ySlotLimit Φ`. -/
lemma copyInt_slot_div {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h) (u : CopyIntVertex (reductionTarget Φ)) :
    (vertexToSlot Φ (.copyInt k₁ p₁ k₂ p₂ h u) - ySlotLimit Φ) / (11 * reductionTarget Φ) =
      (k₁.1 * 3 + p₁.1) * (3 * Φ.clauses.length) + (k₂.1 * 3 + p₂.1) := by
  rw [copyInt_slot_sub]
  exact mul_add_div_eq (by rw [reductionTarget_def]; omega)
    (copyToCode_lt (by rw [reductionTarget_def]; omega) u)

/-- Internal-vertex remainder of a `copyInt` slot code above `ySlotLimit Φ`. -/
lemma copyInt_slot_mod {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (k₁ : Fin Φ.clauses.length) (p₁ : Fin 3) (k₂ : Fin Φ.clauses.length) (p₂ : Fin 3)
    (h) (u : CopyIntVertex (reductionTarget Φ)) :
    (vertexToSlot Φ (.copyInt k₁ p₁ k₂ p₂ h u) - ySlotLimit Φ) % (11 * reductionTarget Φ) =
      copyToCode u := by
  rw [copyInt_slot_sub]; exact mul_add_mod_eq (copyToCode_lt (by rw [reductionTarget_def]; omega) u)

/-- Every encoded vertex slot lies strictly below `slotBound Φ` when `6 < Φ.clauses.length`. -/
lemma vertexToSlot_lt {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (w : ReductionVertex Φ) : vertexToSlot Φ w < slotBound Φ := by
  have ht : 3 ≤ reductionTarget Φ := by rw [reductionTarget_def]; omega
  cases w with
  | xBin k p h v => have := xBin_slot_lt hc k p h v; simp only [slotBound, ySlotLimit]; omega
  | yPair k p h b => have := (yPair_slot_bounds k p h b).2; simp only [slotBound]; omega
  | copyInt k₁ p₁ k₂ p₂ h u =>
    have hu := copyToCode_lt ht u
    have hm1 := Nat.mul_le_mul_right (3 * Φ.clauses.length)
      (by omega : k₁.1 * 3 + p₁.1 + 1 ≤ 3 * Φ.clauses.length)
    have hm2 := Nat.mul_le_mul_right (11 * reductionTarget Φ)
      (by rw [Nat.add_one_mul] at hm1; omega :
        (k₁.1 * 3 + p₁.1) * (3 * Φ.clauses.length) + (k₂.1 * 3 + p₂.1) + 1 ≤
          (3 * Φ.clauses.length) * (3 * Φ.clauses.length))
    rw [Nat.add_one_mul] at hm2; simp only [vertexToSlot, slotBound]; omega

/-- Every encoded vertex slot satisfies `isActiveSlot Φ (vertexToSlot Φ w) = true`. -/
lemma isActiveSlot_vertexToSlot {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (w : ReductionVertex Φ) : isActiveSlot Φ (vertexToSlot Φ w) = true := by
  have ht : 3 ≤ reductionTarget Φ := by rw [reductionTarget_def]; omega
  have h3c : 0 < 3 * Φ.clauses.length := by omega
  cases w with
  | xBin k p h v =>
    rw [isActiveSlot_def]
    simp only [xBin_slot_lt hc k p h v, decide_true, ↓reduceIte, xBin_slot_div hc, xBin_slot_mod hc,
      mul_add_div_eq (by omega : 0 < 3) p.2, mul_add_mod_eq p.2, isXOccNat_eq, h,
      binToCode_valid (by omega) v, Bool.and_self]
  | yPair k p h b =>
    have hb : cond b 1 0 < 2 := by cases b <;> decide
    have hbd := yPair_slot_bounds k p h b
    rw [isActiveSlot_def]
    simp only [hbd.1, hbd.2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      yPair_slot_sub, mul_add_div_eq (by omega : 0 < 2) hb,
      mul_add_div_eq (by omega : 0 < 3) p.2, mul_add_mod_eq p.2, isXOccNat_eq, h, Bool.not_false]
  | copyInt k₁ p₁ k₂ p₂ h u =>
    have hlt := vertexToSlot_lt hc (.copyInt k₁ p₁ k₂ p₂ h u)
    have hbd := copyInt_slot_bounds k₁ p₁ k₂ p₂ h u
    have hdp := mul_add_div_eq (a := k₁.1 * 3 + p₁.1) h3c
      (by omega : k₂.1 * 3 + p₂.1 < 3 * Φ.clauses.length)
    have hmp := mul_add_mod_eq (a := k₁.1 * 3 + p₁.1)
      (by omega : k₂.1 * 3 + p₂.1 < 3 * Φ.clauses.length)
    rw [isActiveSlot_def]
    simp only [hbd.1, hbd.2, hlt, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
      copyInt_slot_div hc, copyInt_slot_mod hc, hdp, hmp,
      mul_add_div_eq (by omega : 0 < 3) p₁.2, mul_add_mod_eq p₁.2,
      mul_add_div_eq (by omega : 0 < 3) p₂.2, mul_add_mod_eq p₂.2,
      isCopyPairNat_eq, h, copyToCode_valid ht u, Bool.and_self]

/-- Inverse map decoding an active slot `s < slotBound Φ` to `ReductionVertex Φ`. -/
def slotToVertex {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (s : {s : Fin (slotBound Φ) // isActiveSlot Φ s.1 = true}) : ReductionVertex Φ :=
  let t := reductionTarget Φ; let c := Φ.clauses.length
  let xLim := xSlotLimit Φ; let yLim := ySlotLimit Φ
  if hx : s.1.1 < xLim then
    let kp := s.1.1 / (7 * t); let r := s.1.1 % (7 * t)
    have hkp : kp < 3 * c :=
      (Nat.div_lt_iff_lt_mul (by simp only [t, reductionTarget_def]; omega)).mpr hx
    have hk : kp / 3 < c := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3)).mpr (by omega)
    have hact : isXOccNat Φ (kp / 3) (kp % 3) = true ∧ validBinCode t r = true := by
      have hs := s.2; rw [isActiveSlot_def] at hs
      simpa [hx, kp, r, t, xLim, Bool.and_eq_true] using hs
    .xBin ⟨kp / 3, hk⟩ ⟨kp % 3, Nat.mod_lt kp (by omega)⟩
      (by rw [← isXOccNat_eq]; exact hact.1) (binOfCode r hact.2)
  else if hy : s.1.1 < yLim then
    let kp := (s.1.1 - xLim) / 2
    have hkp : kp < 3 * c := by simp only [kp, yLim, ySlotLimit] at hy ⊢; omega
    have hk : kp / 3 < c := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3)).mpr (by omega)
    have hact : isXOccNat Φ (kp / 3) (kp % 3) = false := by
      have hs := s.2; rw [isActiveSlot_def] at hs; simpa [hx, hy, kp, xLim, yLim] using hs
    .yPair ⟨kp / 3, hk⟩ ⟨kp % 3, Nat.mod_lt kp (by omega)⟩
      (by rw [← isXOccNat_eq]; exact hact) (decide ((s.1.1 - xLim) % 2 = 1))
  else
    let u := s.1.1 - yLim; let pair := u / (11 * t); let r := u % (11 * t)
    let kp₁ := pair / (3 * c); let kp₂ := pair % (3 * c)
    have h3c : 0 < 3 * c := by omega
    have hu : u < (3 * c) * (3 * c) * (11 * t) := by
      have := s.1.2; simp only [u, yLim, c, t, slotBound] at this ⊢; omega
    have hpair : pair < (3 * c) * (3 * c) :=
      (Nat.div_lt_iff_lt_mul (by simp only [t, reductionTarget_def]; omega)).mpr hu
    have hkp₁ : kp₁ < 3 * c := (Nat.div_lt_iff_lt_mul h3c).mpr hpair
    have hkp₂ : kp₂ < 3 * c := Nat.mod_lt pair h3c
    have hk₁ : kp₁ / 3 < c := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3)).mpr (by omega)
    have hk₂ : kp₂ / 3 < c := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3)).mpr (by omega)
    have hact : isCopyPairNat Φ (kp₁ / 3) (kp₁ % 3) (kp₂ / 3) (kp₂ % 3) = true ∧
        validCopyCode t r = true := by
      have hs := s.2; rw [isActiveSlot_def] at hs
      simpa [hx, hy, s.1.2, u, pair, r, kp₁, kp₂, t, c, xLim, yLim, Bool.and_eq_true] using hs
    .copyInt ⟨kp₁ / 3, hk₁⟩ ⟨kp₁ % 3, Nat.mod_lt kp₁ (by omega)⟩
      ⟨kp₂ / 3, hk₂⟩ ⟨kp₂ % 3, Nat.mod_lt kp₂ (by omega)⟩
      (by rw [← isCopyPairNat_eq]; exact hact.1) (copyOfCode r hact.2)

/-- Explicit bijection between active slots in `Fin (slotBound Φ)` and `ReductionVertex Φ` when
`6 < Φ.clauses.length`. -/
def activeSlotEquiv {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length) :
    {s : Fin (slotBound Φ) // isActiveSlot Φ s.1 = true} ≃ ReductionVertex Φ where
  toFun := slotToVertex hc
  invFun w := ⟨⟨vertexToSlot Φ w, vertexToSlot_lt hc w⟩, isActiveSlot_vertexToSlot hc w⟩
  left_inv s := by
    have hdm : ∀ m n : ℕ, m / n * n + m % n = m := fun m n ↦ by
      rw [Nat.mul_comm]; exact Nat.div_add_mod m n
    apply Subtype.ext; apply Fin.ext; dsimp only [slotToVertex]
    by_cases hx : s.1.1 < xSlotLimit Φ
    · simp only [hx, ↓reduceDIte, vertexToSlot]; rw [binToCode_binOfCode, hdm, hdm]
    · simp only [hx, ↓reduceDIte]
      by_cases hy : s.1.1 < ySlotLimit Φ
      · simp only [hy, ↓reduceDIte, vertexToSlot]
        have h1 := Nat.div_add_mod ((s.1.1 - xSlotLimit Φ) / 2) 3
        have h2 := Nat.div_add_mod (s.1.1 - xSlotLimit Φ) 2
        rcases (by omega : (s.1.1 - xSlotLimit Φ) % 2 = 0 ∨ (s.1.1 - xSlotLimit Φ) % 2 = 1) with
          hm | hm <;> simp [hm] <;> omega
      · simp only [hy, ↓reduceDIte, vertexToSlot]; rw [copyToCode_copyOfCode, hdm, hdm, hdm]
        rw [Nat.add_assoc, hdm]; omega
  right_inv w := by
    have ht : 3 ≤ reductionTarget Φ := by rw [reductionTarget_def]; omega
    have h3c : 0 < 3 * Φ.clauses.length := by omega
    dsimp only [slotToVertex]
    cases w with
    | xBin k p h v =>
      simp only [xBin_slot_lt hc k p h v, ↓reduceDIte]
      congr 1
      · exact Fin.ext (by dsimp only; rw [xBin_slot_div hc, mul_add_div_eq (by omega) p.2])
      · exact Fin.ext (by dsimp only; rw [xBin_slot_div hc, mul_add_mod_eq p.2])
      · simpa [xBin_slot_mod hc] using binOfCode_binToCode (by omega) v
    | yPair k p h b =>
      have hb : cond b 1 0 < 2 := by cases b <;> decide
      have hbd := yPair_slot_bounds k p h b
      simp only [hbd.1, hbd.2, ↓reduceDIte]
      congr 1
      · apply Fin.ext; dsimp only
        rw [yPair_slot_sub, mul_add_div_eq (by omega) hb, mul_add_div_eq (by omega) p.2]
      · exact Fin.ext (by
          dsimp only; rw [yPair_slot_sub, mul_add_div_eq (by omega) hb, mul_add_mod_eq p.2])
      · rw [yPair_slot_sub, mul_add_mod_eq hb]; cases b <;> decide
    | copyInt k₁ p₁ k₂ p₂ h u =>
      have hbd := copyInt_slot_bounds k₁ p₁ k₂ p₂ h u
      have hdp := mul_add_div_eq (a := k₁.1 * 3 + p₁.1) h3c
        (by omega : k₂.1 * 3 + p₂.1 < 3 * Φ.clauses.length)
      have hmp := mul_add_mod_eq (a := k₁.1 * 3 + p₁.1)
        (by omega : k₂.1 * 3 + p₂.1 < 3 * Φ.clauses.length)
      simp only [hbd.1, hbd.2, ↓reduceDIte]
      congr 1
      · exact Fin.ext (by dsimp only; rw [copyInt_slot_div hc, hdp, mul_add_div_eq (by omega) p₁.2])
      · exact Fin.ext (by dsimp only; rw [copyInt_slot_div hc, hdp, mul_add_mod_eq p₁.2])
      · exact Fin.ext (by dsimp only; rw [copyInt_slot_div hc, hmp, mul_add_div_eq (by omega) p₂.2])
      · exact Fin.ext (by dsimp only; rw [copyInt_slot_div hc, hmp, mul_add_mod_eq p₂.2])
      · simpa [copyInt_slot_mod hc] using copyOfCode_copyToCode ht u

/-- Strictly increasing list of all active vertex slot codes in `0, ..., slotBound Φ - 1`. -/
def activeSlots (Φ : Sigma2ThreeSATInstance) : List ℕ :=
  (List.range (slotBound Φ)).filter (isActiveSlot Φ)

/-- Definitional unfolding of `activeSlots`. -/
lemma activeSlots_def (Φ : Sigma2ThreeSATInstance) :
    activeSlots Φ = (List.range (slotBound Φ)).filter (isActiveSlot Φ) := rfl

/-- Exact vertex count `N Φ = (activeSlots Φ).length` of `finReductionDigraph Φ`. -/
def N (Φ : Sigma2ThreeSATInstance) : ℕ := (activeSlots Φ).length

/-- Definitional unfolding of `N`. -/
lemma N_def (Φ : Sigma2ThreeSATInstance) : N Φ = (activeSlots Φ).length := rfl

/-- Every element of `activeSlots Φ` is strictly less than `slotBound Φ`. -/
lemma activeSlots_getElem_lt (Φ : Sigma2ThreeSATInstance) (i : Fin (N Φ)) :
    (activeSlots Φ)[i.1]'i.2 < slotBound Φ :=
  List.mem_range.mp (List.mem_filter.mp (List.getElem_mem i.2)).1

/-- Every element of `activeSlots Φ` satisfies `isActiveSlot Φ _ = true`. -/
lemma activeSlots_getElem_active (Φ : Sigma2ThreeSATInstance) (i : Fin (N Φ)) :
    isActiveSlot Φ ((activeSlots Φ)[i.1]'i.2) = true :=
  (List.mem_filter.mp (List.getElem_mem i.2)).2

/-- Exact rank characterization of the `i`-th element of `(List.range n).filter P`. -/
lemma filter_range_getElem_iff (P : ℕ → Bool) (n i s : ℕ) (hs : s < n) :
    (∃ hi : i < ((List.range n).filter P).length, ((List.range n).filter P)[i]'hi = s) ↔
      P s = true ∧ ((List.range s).filter P).length = i := by
  have hsplit : List.range n =
      List.range s ++ (s :: (List.range (n - s - 1)).map (· + (s + 1))) := by
    refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
    simp only [List.length_range] at hj; simp only [List.getElem_range]
    by_cases hjs : j < s
    · rw [List.getElem_append_left (by simpa using hjs), List.getElem_range]
    · rw [List.getElem_append_right (by simpa using hjs)]; simp only [List.length_range]
      by_cases hje : j = s
      · subst hje; simp
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - s ≠ 0)
        simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
  have hgt : ∀ x ∈ ((List.range (n - s - 1)).map (· + (s + 1))).filter P, s < x := by
    intro x hx; rw [List.mem_filter, List.mem_map] at hx; rcases hx.1 with ⟨_, _, rfl⟩; omega
  have hlt : ∀ x ∈ (List.range s).filter P, x < s := by
    intro x hx; rw [List.mem_filter, List.mem_range] at hx; exact hx.1
  rw [hsplit, List.filter_append, List.filter_cons]
  cases hPs : P s
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false, not_exists]
    intro hi heq; rcases List.mem_append.mp (heq ▸ List.getElem_mem hi) with h1 | h2
    · exact Nat.lt_irrefl s (hlt s h1)
    · exact Nat.lt_irrefl s (hgt s h2)
  · simp only [↓reduceIte, true_and]
    set L₁ := (List.range s).filter P
    set L₂ := ((List.range (n - s - 1)).map (· + (s + 1))).filter P
    constructor
    · rintro ⟨hi, heq⟩
      by_cases hil : i < L₁.length
      · rw [List.getElem_append_left hil] at heq
        exact (Nat.lt_irrefl s (heq ▸ hlt _ (List.getElem_mem hil))).elim
      · rw [List.getElem_append_right (by omega)] at heq
        cases hsub : i - L₁.length with
        | zero => omega
        | succ m =>
          have hlen : i < L₁.length + (L₂.length + 1) := by
            simpa only [List.length_append, List.length_cons] using hi
          have hm : m < L₂.length := by omega
          simp only [hsub, List.getElem_cons_succ] at heq
          exact (Nat.lt_irrefl s (heq ▸ hgt _ (List.getElem_mem hm))).elim
    · rintro rfl; refine ⟨by simp, ?_⟩; rw [List.getElem_append_right le_rfl]; simp

/-- Order-preserving bijection between `Fin (N Φ)` and active slots in `Fin (slotBound Φ)`. -/
def finEquivActiveSlot (Φ : Sigma2ThreeSATInstance) :
    Fin (N Φ) ≃ {s : Fin (slotBound Φ) // isActiveSlot Φ s.1 = true} where
  toFun i := ⟨⟨(activeSlots Φ)[i.1]'i.2, activeSlots_getElem_lt Φ i⟩,
    activeSlots_getElem_active Φ i⟩
  invFun s :=
    ⟨((List.range s.1.1).filter (isActiveSlot Φ)).length,
      ((filter_range_getElem_iff (isActiveSlot Φ) (slotBound Φ)
        ((List.range s.1.1).filter (isActiveSlot Φ)).length s.1.1 s.1.2).mpr ⟨s.2, rfl⟩).choose⟩
  left_inv i := Fin.ext
    ((filter_range_getElem_iff (isActiveSlot Φ) (slotBound Φ) i.1
      ((activeSlots Φ)[i.1]'i.2) (activeSlots_getElem_lt Φ i)).mp ⟨i.2, rfl⟩).2
  right_inv s := Subtype.ext <| Fin.ext
    ((filter_range_getElem_iff (isActiveSlot Φ) (slotBound Φ)
      ((List.range s.1.1).filter (isActiveSlot Φ)).length s.1.1 s.1.2).mpr ⟨s.2, rfl⟩).choose_spec

/-- Canonical bijection `Fin (N Φ) ≃ ReductionVertex Φ` enumerating active slots in order. -/
def finReductionEquiv {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length) :
    Fin (N Φ) ≃ ReductionVertex Φ := (finEquivActiveSlot Φ).trans (activeSlotEquiv hc)

end Papers.arxiv_2602_11773
