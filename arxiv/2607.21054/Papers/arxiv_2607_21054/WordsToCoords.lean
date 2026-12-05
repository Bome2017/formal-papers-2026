module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.Defs
public import TauCeti.GroupTheory.Coxeter.BraidEquivalence
import Mathlib.Tactic.Ring

/-!
# The Words-to-Coordinates Algorithm and Braid Invariance

Formalizes the Words-to-Coordinates Algorithm (Section 4 of `Shadows.tex`), its linear-time
single-pass state machine (`timecomplexity`), cyclic-shift equivariance, Examples 1–2, and braid
invariance on reduced words (`regions`, `regionslemma`) under standard Lean axioms.

## Main declarations

- Algorithm & examples: `maxDecPrefixLen`, `maxIncPrefixLen`, `wordStartsDec`, `wordRegion`,
  `greedyBlocks`, `decIncBlocks`, `incDecBlocks`, `incBlockSum`, `endsInOddInc`, `wordIncCount`,
  `wordEndsOddInc`, `wordXY`, `applyRegionFormula`, `wordsToCoords`, `example1_wordsToCoords`,
  `example2_wordsToCoords`.
- Linear scan (`timecomplexity`): `decPrefixScan`, `decPrefixVisits`, `wordsToCoordsLinear`,
  `wordsToCoordsLinear_eq`, `wordsToCoordsLinear_visits_le`.
- Braid invariance (`regions`, `regionslemma`): `isReduced_braid_adj`,
  `wordRegion_eq_of_isBraidMove`, `wordsToCoords_eq_of_isBraidMove`,
  `wordRegion_eq_of_braidEquivalent`, `wordsToCoords_eq_of_braidEquivalent`.

Source correspondence: `Shadows.tex` (`arXiv:2607.21054`), Section 4.
Errata: none.
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### Maximal decreasing/increasing prefixes and region assignment -/

/-- Length of the longest decreasing prefix `δ_a(d)` of a word in `ZMod 3`. -/
def maxDecPrefixLen : List (ZMod 3) → ℕ
  | [] => 0 | [_] => 1 | a :: b :: t => if b = a - 1 then maxDecPrefixLen (b :: t) + 1 else 1
/-- Length of the longest increasing prefix `γ_a(d)` of a word in `ZMod 3`. -/
def maxIncPrefixLen : List (ZMod 3) → ℕ
  | [] => 0 | [_] => 1 | a :: b :: t => if b = a + 1 then maxIncPrefixLen (b :: t) + 1 else 1

@[simp] theorem maxDecPrefixLen_nil : maxDecPrefixLen [] = 0 := by rfl
@[simp] theorem maxDecPrefixLen_singleton (a : ZMod 3) : maxDecPrefixLen [a] = 1 := by rfl
@[simp] theorem maxDecPrefixLen_cons_cons (a b : ZMod 3) (t : List (ZMod 3)) :
    maxDecPrefixLen (a :: b :: t) = if b = a - 1 then maxDecPrefixLen (b :: t) + 1 else 1 := by rfl
@[simp] theorem maxIncPrefixLen_nil : maxIncPrefixLen [] = 0 := by rfl
@[simp] theorem maxIncPrefixLen_singleton (a : ZMod 3) : maxIncPrefixLen [a] = 1 := by rfl
@[simp] theorem maxIncPrefixLen_cons_cons (a b : ZMod 3) (t : List (ZMod 3)) :
    maxIncPrefixLen (a :: b :: t) = if b = a + 1 then maxIncPrefixLen (b :: t) + 1 else 1 := by rfl

theorem maxDecPrefixLen_pos (a : ZMod 3) (t : List (ZMod 3)) : 0 < maxDecPrefixLen (a :: t) := by
  cases t <;> [simp; (simp only [maxDecPrefixLen_cons_cons]; split_ifs <;> omega)]
theorem maxIncPrefixLen_pos (a : ZMod 3) (t : List (ZMod 3)) : 0 < maxIncPrefixLen (a :: t) := by
  cases t <;> [simp; (simp only [maxIncPrefixLen_cons_cons]; split_ifs <;> omega)]

theorem maxDecPrefixLen_le_length : ∀ ω : List (ZMod 3), maxDecPrefixLen ω ≤ ω.length
  | [] | [_] => by simp
  | a :: b :: t => by
    have ih := maxDecPrefixLen_le_length (b :: t)
    simp only [maxDecPrefixLen_cons_cons, List.length_cons] at ih ⊢; split_ifs <;> omega
theorem maxIncPrefixLen_le_length : ∀ ω : List (ZMod 3), maxIncPrefixLen ω ≤ ω.length
  | [] | [_] => by simp
  | a :: b :: t => by
    have ih := maxIncPrefixLen_le_length (b :: t)
    simp only [maxIncPrefixLen_cons_cons, List.length_cons] at ih ⊢; split_ifs <;> omega

@[simp] theorem maxDecPrefixLen_map_add (k : ZMod 3) :
    ∀ ω : List (ZMod 3), maxDecPrefixLen (ω.map (· + k)) = maxDecPrefixLen ω
  | [] | [_] => by simp
  | a :: b :: t => by
    have ih := maxDecPrefixLen_map_add k (b :: t)
    simp only [List.map_cons, maxDecPrefixLen_cons_cons, add_sub_right_comm, add_left_inj]
      at ih ⊢; split_ifs <;> simp [ih]

@[simp] theorem maxIncPrefixLen_map_add (k : ZMod 3) :
    ∀ ω : List (ZMod 3), maxIncPrefixLen (ω.map (· + k)) = maxIncPrefixLen ω
  | [] | [_] => by simp
  | a :: b :: t => by
    have ih := maxIncPrefixLen_map_add k (b :: t)
    simp only [List.map_cons, maxIncPrefixLen_cons_cons, add_right_comm a k 1, add_left_inj]
      at ih ⊢; split_ifs <;> simp [ih]

/-- `true` when greedy decomposition starts with a decreasing block (Step 1 first branch):
`Even (maxDecPrefixLen ω) ∧ maxDecPrefixLen ω < ω.length`. -/
def wordStartsDec : List (ZMod 3) → Bool
  | [] => false
  | a :: t => decide (maxDecPrefixLen (a :: t) % 2 = 0 ∧ maxDecPrefixLen (a :: t) < (a :: t).length)
@[simp] theorem wordStartsDec_nil : wordStartsDec [] = false := by rfl
theorem wordStartsDec_cons (a : ZMod 3) (t : List (ZMod 3)) : wordStartsDec (a :: t) =
    decide (Even (maxDecPrefixLen (a :: t)) ∧ maxDecPrefixLen (a :: t) < (a :: t).length) := by
  simp [wordStartsDec, Nat.even_iff]
@[simp] theorem wordStartsDec_singleton (a : ZMod 3) : wordStartsDec [a] = false := by
  simp [wordStartsDec_cons]
@[simp] theorem wordStartsDec_map_add (k : ZMod 3) :
    ∀ ω : List (ZMod 3), wordStartsDec (ω.map (· + k)) = wordStartsDec ω
  | [] => by simp
  | a :: t => by
    rw [List.map_cons, wordStartsDec_cons, wordStartsDec_cons,
      show (a + k) :: t.map (· + k) = (a :: t).map (· + k) from rfl,
      maxDecPrefixLen_map_add, List.length_map]

/-- The region index `j ∈ ZMod 3` assigned by Step 1 (`none` for `[]`). -/
def wordRegion : List (ZMod 3) → Option (ZMod 3)
  | [] => none | a :: t => if wordStartsDec (a :: t) then some (a - 1) else some a
@[simp] theorem wordRegion_nil : wordRegion [] = none := by rfl
theorem wordRegion_cons (a : ZMod 3) (t : List (ZMod 3)) : wordRegion (a :: t) =
    if Even (maxDecPrefixLen (a :: t)) ∧ maxDecPrefixLen (a :: t) < (a :: t).length then
      some (a - 1) else some a := by simp [wordRegion, wordStartsDec_cons]
@[simp] theorem wordRegion_singleton (a : ZMod 3) : wordRegion [a] = some a := by
  simp [wordRegion_cons]
@[simp] theorem wordRegion_map_add (k : ZMod 3) :
    ∀ ω : List (ZMod 3), wordRegion (ω.map (· + k)) = (wordRegion ω).map (· + k)
  | [] => by simp
  | a :: t => by
    rw [List.map_cons, wordRegion_cons, wordRegion_cons,
      show (a + k) :: t.map (· + k) = (a :: t).map (· + k) from rfl,
      maxDecPrefixLen_map_add, List.length_map]
    split_ifs <;> simp [sub_add_eq_add_sub]

/-! ### Greedy alternating block decomposition and coordinate formulas -/

private def greedyBlocksAux : ℕ → Bool → List (ZMod 3) → List ℕ
  | 0, _, _ => [] | _, _, [] => []
  | fuel + 1, isInc, a :: t =>
    let d := if isInc then maxIncPrefixLen (a :: t) else maxDecPrefixLen (a :: t)
    d :: greedyBlocksAux fuel (!isInc) ((a :: t).drop d)

private theorem greedyBlocksAux_eq_of_ge : ∀ (f₁ f₂ : ℕ) (isInc : Bool) (ω : List (ZMod 3)),
    ω.length ≤ f₁ → ω.length ≤ f₂ → greedyBlocksAux f₁ isInc ω = greedyBlocksAux f₂ isInc ω
  | f₁, f₂, _, [], _, _ => by cases f₁ <;> cases f₂ <;> simp [greedyBlocksAux]
  | 0, _, _, _ :: _, h, _ | _, 0, _, _ :: _, _, h => by simp at h
  | f₁ + 1, f₂ + 1, isInc, a :: t, h₁, h₂ => by
    simp only [greedyBlocksAux, List.length_cons] at h₁ h₂ ⊢; congr 1
    have hp : 0 < if isInc then maxIncPrefixLen (a :: t) else maxDecPrefixLen (a :: t) := by
      cases isInc <;> [exact maxDecPrefixLen_pos a t; exact maxIncPrefixLen_pos a t]
    exact greedyBlocksAux_eq_of_ge f₁ f₂ (!isInc) _ (by simp; omega) (by simp; omega)

/-- Alternating maximal block lengths starting with inc (`isInc = true`) or dec (`false`). -/
def greedyBlocks (isInc : Bool) (ω : List (ZMod 3)) : List ℕ := greedyBlocksAux ω.length isInc ω
/-- Alternating maximal block lengths starting with a decreasing block (`δ γ δ γ ⋯`). -/
def decIncBlocks (ω : List (ZMod 3)) : List ℕ := greedyBlocks false ω
/-- Alternating maximal block lengths starting with an increasing block (`γ δ γ δ ⋯`). -/
def incDecBlocks (ω : List (ZMod 3)) : List ℕ := greedyBlocks true ω

theorem decIncBlocks_def (ω : List (ZMod 3)) : decIncBlocks ω = greedyBlocks false ω := by rfl
theorem incDecBlocks_def (ω : List (ZMod 3)) : incDecBlocks ω = greedyBlocks true ω := by rfl
@[simp] theorem greedyBlocks_nil (isInc : Bool) : greedyBlocks isInc [] = [] := by
  simp [greedyBlocks, greedyBlocksAux]
@[simp] theorem decIncBlocks_nil : decIncBlocks [] = [] := by simp [decIncBlocks_def]
@[simp] theorem incDecBlocks_nil : incDecBlocks [] = [] := by simp [incDecBlocks_def]
theorem greedyBlocks_cons (isInc : Bool) (a : ZMod 3) (t : List (ZMod 3)) :
    greedyBlocks isInc (a :: t) =
      let d := if isInc then maxIncPrefixLen (a :: t) else maxDecPrefixLen (a :: t)
      d :: greedyBlocks (!isInc) ((a :: t).drop d) := by
  simp only [greedyBlocks, List.length_cons, greedyBlocksAux]; congr 1
  apply greedyBlocksAux_eq_of_ge _ _ _ _ _ le_rfl
  cases isInc <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_drop, List.length_cons] <;>
    [have := maxDecPrefixLen_pos a t; have := maxIncPrefixLen_pos a t] <;> omega
theorem decIncBlocks_cons (a : ZMod 3) (t : List (ZMod 3)) : decIncBlocks (a :: t) =
    maxDecPrefixLen (a :: t) :: incDecBlocks ((a :: t).drop (maxDecPrefixLen (a :: t))) := by
  simp [decIncBlocks_def, incDecBlocks_def, greedyBlocks_cons]
theorem incDecBlocks_cons (a : ZMod 3) (t : List (ZMod 3)) : incDecBlocks (a :: t) =
    maxIncPrefixLen (a :: t) :: decIncBlocks ((a :: t).drop (maxIncPrefixLen (a :: t))) := by
  simp [decIncBlocks_def, incDecBlocks_def, greedyBlocks_cons]

@[simp] theorem greedyBlocks_map_add (k : ZMod 3) (isInc : Bool) :
    ∀ ω : List (ZMod 3), greedyBlocks isInc (ω.map (· + k)) = greedyBlocks isInc ω
  | [] => by simp
  | a :: t => by
    rw [List.map_cons, greedyBlocks_cons, greedyBlocks_cons]; dsimp only
    simp only [show ((a + k) :: t.map (· + k)) = (a :: t).map (· + k) from rfl,
      maxIncPrefixLen_map_add, maxDecPrefixLen_map_add, ← List.map_drop]
    congr 1; exact greedyBlocks_map_add k (!isInc) _
termination_by ω => ω.length
decreasing_by
  cases isInc <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_drop, List.length_cons] <;>
    [have := maxDecPrefixLen_pos a t; have := maxIncPrefixLen_pos a t] <;> omega
@[simp] theorem decIncBlocks_map_add (k : ZMod 3) (ω : List (ZMod 3)) :
    decIncBlocks (ω.map (· + k)) = decIncBlocks ω := by simp [decIncBlocks_def]
@[simp] theorem incDecBlocks_map_add (k : ZMod 3) (ω : List (ZMod 3)) :
    incDecBlocks (ω.map (· + k)) = incDecBlocks ω := by simp [incDecBlocks_def]

/-- Sum of increasing-block lengths from an alternating block list starting with `isInc`. -/
def incBlockSum (isInc : Bool) : List ℕ → ℕ
  | [] => 0 | n :: rest => (if isInc then n else 0) + incBlockSum (!isInc) rest
@[simp] theorem incBlockSum_nil (isInc : Bool) : incBlockSum isInc [] = 0 := by rfl
@[simp] theorem incBlockSum_cons (isInc : Bool) (n : ℕ) (rest : List ℕ) :
    incBlockSum isInc (n :: rest) = (if isInc then n else 0) + incBlockSum (!isInc) rest := by rfl

/-- `true` iff the final block in an alternating block list (starting in `isInc`) is odd inc. -/
def endsInOddInc (isInc : Bool) : List ℕ → Bool
  | [] => false | [n] => isInc && (n % 2 == 1) | _ :: b :: rest => endsInOddInc (!isInc) (b :: rest)
@[simp] theorem endsInOddInc_nil (isInc : Bool) : endsInOddInc isInc [] = false := by rfl
@[simp] theorem endsInOddInc_singleton (isInc : Bool) (n : ℕ) :
    endsInOddInc isInc [n] = (isInc && (n % 2 == 1)) := by rfl
@[simp] theorem endsInOddInc_cons_cons (isInc : Bool) (a b : ℕ) (rest : List ℕ) :
    endsInOddInc isInc (a :: b :: rest) = endsInOddInc (!isInc) (b :: rest) := by rfl

/-- Total number `u` of generators in increasing subwords of `ω` (Step 4). -/
def wordIncCount (ω : List (ZMod 3)) : ℕ :=
  if wordStartsDec ω then incBlockSum false (decIncBlocks ω) else incBlockSum true (incDecBlocks ω)
theorem wordIncCount_def (ω : List (ZMod 3)) : wordIncCount ω = if wordStartsDec ω then
    incBlockSum false (decIncBlocks ω) else incBlockSum true (incDecBlocks ω) := by rfl
@[simp] theorem wordIncCount_nil : wordIncCount [] = 0 := by simp [wordIncCount_def]
@[simp] theorem wordIncCount_map_add (k : ZMod 3) (ω : List (ZMod 3)) :
    wordIncCount (ω.map (· + k)) = wordIncCount ω := by simp [wordIncCount_def]

/-- `true` iff the block decomposition of `ω` ends in an increasing subword of odd length. -/
def wordEndsOddInc (ω : List (ZMod 3)) : Bool :=
  if wordStartsDec ω then endsInOddInc false (decIncBlocks ω)
  else endsInOddInc true (incDecBlocks ω)
theorem wordEndsOddInc_def (ω : List (ZMod 3)) : wordEndsOddInc ω = if wordStartsDec ω then
    endsInOddInc false (decIncBlocks ω) else endsInOddInc true (incDecBlocks ω) := by rfl
@[simp] theorem wordEndsOddInc_nil : wordEndsOddInc [] = false := by simp [wordEndsOddInc_def]
@[simp] theorem wordEndsOddInc_map_add (k : ZMod 3) (ω : List (ZMod 3)) :
    wordEndsOddInc (ω.map (· + k)) = wordEndsOddInc ω := by simp [wordEndsOddInc_def]

/-- The pair `(x, y) : ℤ × ℤ` computed in Step 5 of the Words-to-Coordinates Algorithm. -/
def wordXY (ω : List (ZMod 3)) : ℤ × ℤ :=
  let u : ℤ := (wordIncCount ω : ℤ)
  if wordEndsOddInc ω then (u + 1, (ω.length : ℤ) - u - 1) else (u, (ω.length : ℤ) - u)
theorem wordXY_def (ω : List (ZMod 3)) : wordXY ω = let u : ℤ := (wordIncCount ω : ℤ)
    if wordEndsOddInc ω then (u + 1, (ω.length : ℤ) - u - 1) else (u, (ω.length : ℤ) - u) := by rfl
@[simp] theorem wordXY_nil : wordXY [] = (0, 0) := by simp [wordXY_def]
@[simp] theorem wordXY_singleton (a : ZMod 3) : wordXY [a] = (2, -1) := by
  simp [wordXY_def, wordIncCount_def, wordEndsOddInc_def, incDecBlocks_def, greedyBlocks_cons]
@[simp] theorem wordXY_map_add (k : ZMod 3) (ω : List (ZMod 3)) :
    wordXY (ω.map (· + k)) = wordXY ω := by simp [wordXY_def]

/-- Step 6 coordinate conversion `(j, x, y) ↦ (n, m)` from `Shadows.tex:601-608`. -/
def applyRegionFormula (j : ZMod 3) (x y : ℤ) : ℤ × ℤ :=
  let eps : ℤ := if y % 2 = 0 then 0 else 1
  if j = 0 then if x % 2 = 0 then (x, y) else (x + y + 1 - eps, -y - 1)
  else if j = 1 then if x % 2 = 0 then (-x - y + eps, x - eps) else (1 - x, x + y)
  else if x % 2 = 0 then (y + eps, -x - y) else (-y - eps, -x + eps)
theorem applyRegionFormula_def (j : ZMod 3) (x y : ℤ) : applyRegionFormula j x y =
    let eps : ℤ := if y % 2 = 0 then 0 else 1
    if j = 0 then if x % 2 = 0 then (x, y) else (x + y + 1 - eps, -y - 1)
    else if j = 1 then if x % 2 = 0 then (-x - y + eps, x - eps) else (1 - x, x + y)
    else if x % 2 = 0 then (y + eps, -x - y) else (-y - eps, -x + eps) := by rfl
@[simp] theorem applyRegionFormula_zero (x y : ℤ) : applyRegionFormula 0 x y =
    if x % 2 = 0 then (x, y) else (x + y + 1 - (if y % 2 = 0 then 0 else 1), -y - 1) := by
  simp [applyRegionFormula_def]
@[simp] theorem applyRegionFormula_one (x y : ℤ) : applyRegionFormula 1 x y =
    if x % 2 = 0 then (-x - y + (if y % 2 = 0 then 0 else 1), x - (if y % 2 = 0 then 0 else 1))
    else (1 - x, x + y) := by simp [applyRegionFormula_def, show (1 : ZMod 3) ≠ 0 by decide]
@[simp] theorem applyRegionFormula_two (x y : ℤ) : applyRegionFormula 2 x y =
    if x % 2 = 0 then (y + (if y % 2 = 0 then 0 else 1), -x - y)
    else (-y - (if y % 2 = 0 then 0 else 1), -x + (if y % 2 = 0 then 0 else 1)) := by
  simp [applyRegionFormula_def, show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide]

/-- The Words-to-Coordinates Algorithm mapping `ω : List (ZMod 3)` to even coordinates `(n, m)`. -/
def wordsToCoords (ω : List (ZMod 3)) : ℤ × ℤ :=
  match wordRegion ω with
  | none => (0, 0) | some j => applyRegionFormula j (wordXY ω).1 (wordXY ω).2
theorem wordsToCoords_def (ω : List (ZMod 3)) : wordsToCoords ω = match wordRegion ω with
    | none => (0, 0) | some j => applyRegionFormula j (wordXY ω).1 (wordXY ω).2 := by rfl
@[simp] theorem wordsToCoords_nil : wordsToCoords [] = (0, 0) := by simp [wordsToCoords_def]
@[simp] theorem wordsToCoords_singleton (a : ZMod 3) :
    wordsToCoords [a] = applyRegionFormula a 2 (-1) := by simp [wordsToCoords_def]
theorem wordsToCoords_map_add (k : ZMod 3) (ω : List (ZMod 3)) :
    wordsToCoords (ω.map (· + k)) = match wordRegion ω with
      | none => (0, 0) | some j => applyRegionFormula (j + k) (wordXY ω).1 (wordXY ω).2 := by
  cases h : wordRegion ω <;> simp [wordsToCoords_def, h]

/-- Section 4, Example 1 (`Shadows.tex:623-631`). -/
theorem example1_wordsToCoords : wordsToCoords [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1] = (8, 3) ∧
    wordRegion [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1] = some 0 := by decide
/-- Section 4, Example 2 (`Shadows.tex:633-643`). -/
theorem example2_wordsToCoords : wordsToCoords [2, 1, 0, 2, 0, 1, 0, 2, 0] = (-8, 3) ∧
    wordRegion [2, 1, 0, 2, 0, 1, 0, 2, 0] = some 1 := by decide

/-! ### Linear-time single-pass state machine (`timecomplexity`) -/

/-- Single-pass scan returning `(maxDecPrefixLen ω, decide (maxDecPrefixLen ω < ω.length))`. -/
def decPrefixScan : List (ZMod 3) → ℕ × Bool
  | [] => (0, false) | [_] => (1, false)
  | a :: b :: t => if b = a - 1 then let p := decPrefixScan (b :: t); (p.1 + 1, p.2) else (1, true)
/-- Exact number of list-element inspections performed by `decPrefixScan`. -/
def decPrefixVisits : List (ZMod 3) → ℕ
  | [] => 0 | [_] => 1 | a :: b :: t => if b = a - 1 then 1 + decPrefixVisits (b :: t) else 2
@[simp] theorem decPrefixScan_nil : decPrefixScan [] = (0, false) := by rfl
@[simp] theorem decPrefixVisits_nil : decPrefixVisits [] = 0 := by rfl

theorem decPrefixScan_eq : ∀ ω : List (ZMod 3),
    decPrefixScan ω = (maxDecPrefixLen ω, decide (maxDecPrefixLen ω < ω.length))
  | [] | [_] => by simp [decPrefixScan]
  | a :: b :: t => by
    have ih := decPrefixScan_eq (b :: t)
    simp only [decPrefixScan, maxDecPrefixLen_cons_cons, List.length_cons]
    split_ifs <;> [rw [ih]; skip] <;> simp
theorem decPrefixVisits_eq_min :
    ∀ ω : List (ZMod 3), decPrefixVisits ω = min (maxDecPrefixLen ω + 1) ω.length
  | [] | [_] => by simp [decPrefixVisits]
  | a :: b :: t => by
    have ih := decPrefixVisits_eq_min (b :: t)
    simp only [decPrefixVisits, maxDecPrefixLen_cons_cons, List.length_cons]
    split_ifs <;> [rw [ih]; skip] <;> simp only [List.length_cons, Nat.min_def] <;>
      split_ifs <;> omega
theorem decPrefixVisits_le_length (ω : List (ZMod 3)) : decPrefixVisits ω ≤ ω.length := by
  rw [decPrefixVisits_eq_min]; exact Nat.min_le_right _ _
/-- Total generator inspections in `wordsToCoordsLinear` is at most `2 * ω.length`. -/
theorem wordsToCoordsLinear_visits_le (ω : List (ZMod 3)) :
    decPrefixVisits ω + ω.length ≤ 2 * ω.length := by
  have h := decPrefixVisits_le_length ω; omega

private structure BlockState where
  prev : ZMod 3
  isInc : Bool
  oddLen : Bool
  incSum : ℕ
  tot : ℕ
  deriving DecidableEq

private def stepBlockState (st : BlockState) (c : ZMod 3) : BlockState :=
  if c = (if st.isInc then st.prev + 1 else st.prev - 1) then
    ⟨c, st.isInc, !st.oddLen, st.incSum + (if st.isInc then 1 else 0), st.tot + 1⟩
  else let nextInc := !st.isInc
    ⟨c, nextInc, true, st.incSum + (if nextInc then 1 else 0), st.tot + 1⟩

private def BlockState.toXY (st : BlockState) : ℤ × ℤ :=
  let u : ℤ := (st.incSum : ℤ)
  if st.isInc && st.oddLen then (u + 1, (st.tot : ℤ) - u - 1) else (u, (st.tot : ℤ) - u)

/-- Linear-time single-pass `List.foldl` implementation of the Words-to-Coordinates Algorithm
(`Shadows.tex`, Remark `timecomplexity`). -/
def wordsToCoordsLinear (ω : List (ZMod 3)) : ℤ × ℤ :=
  match ω with
  | [] => (0, 0)
  | a :: t =>
    let scan := decPrefixScan (a :: t); let startDec := scan.1 % 2 == 0 && scan.2
    let startInc := !startDec; let j := if startDec then a - 1 else a
    let xy := (t.foldl stepBlockState ⟨a, startInc, true, if startInc then 1 else 0, 1⟩).toXY
    applyRegionFormula j xy.1 xy.2

private theorem foldl_stepBlockState_shift (xs : List (ZMod 3)) (p : ZMod 3)
    (b o : Bool) (inc inc₀ tot tot₀ : ℕ) :
    xs.foldl stepBlockState ⟨p, b, o, inc + inc₀, tot + tot₀⟩ =
      let r := xs.foldl stepBlockState ⟨p, b, o, inc, tot⟩
      ⟨r.prev, r.isInc, r.oddLen, r.incSum + inc₀, r.tot + tot₀⟩ := by
  induction xs generalizing p b o inc tot with
  | nil => simp
  | cons c t ih =>
    simp only [List.foldl_cons, stepBlockState]
    split_ifs <;> simp only [Nat.add_right_comm _ inc₀, Nat.add_right_comm _ tot₀] <;> apply ih
private theorem foldl_stepBlockState_run (a : ZMod 3) (isInc odd₀ : Bool) (inc₀ tot₀ : ℕ) :
    ∀ n : ℕ, (if isInc then gammaWord (a + 1) n else deltaWord (a - 1) n).foldl
      stepBlockState ⟨a, isInc, odd₀, inc₀, tot₀⟩ =
      ⟨(if isInc then a + (n : ZMod 3) else a - (n : ZMod 3)), isInc,
        xor odd₀ (n % 2 == 1), inc₀ + (if isInc then n else 0), tot₀ + n⟩
  | 0 => by cases isInc <;> simp
  | k + 1 => by
    have hodd : (!odd₀ ^^ k % 2 == 1) = (odd₀ ^^ (k + 1) % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> cases odd₀ <;>
        simp [Nat.add_mod, hk]
    cases isInc
    · have ih' := foldl_stepBlockState_run (a - 1) false (!odd₀) inc₀ (tot₀ + 1) k
      simp only [Bool.false_eq_true, ↓reduceIte] at ih'
      simp only [Bool.false_eq_true, ↓reduceIte, deltaWord_succ, List.foldl_cons, stepBlockState,
        Nat.add_zero, ih', BlockState.mk.injEq, Nat.cast_add, Nat.cast_one]
      exact ⟨by ring, trivial, hodd, trivial, by omega⟩
    · have ih' := foldl_stepBlockState_run (a + 1) true (!odd₀) (inc₀ + 1) (tot₀ + 1) k
      simp only [↓reduceIte] at ih'
      simp only [↓reduceIte, gammaWord_succ, List.foldl_cons, stepBlockState, ih',
        BlockState.mk.injEq, Nat.cast_add, Nat.cast_one]
      exact ⟨by ring, trivial, hodd, by omega, by omega⟩
private theorem prefix_split_of_isInc (isInc : Bool) (a : ZMod 3) (t : List (ZMod 3)) :
    let d := if isInc then maxIncPrefixLen (a :: t) else maxDecPrefixLen (a :: t)
    t.take (d - 1) = (if isInc then gammaWord (a + 1) (d - 1) else deltaWord (a - 1) (d - 1)) ∧
    ∀ c rem, (a :: t).drop d = c :: rem →
      c ≠ (if isInc then a + (d : ZMod 3) else a - (d : ZMod 3)) := by
  induction t generalizing a with
  | nil => cases isInc <;> simp
  | cons b t' ih =>
    have ihb := ih b; cases isInc <;> dsimp only at ihb ⊢
    · by_cases h : b = a - 1
      · subst h
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (maxDecPrefixLen_pos (a - 1) t').ne'
        simp only [Bool.false_eq_true, ↓reduceIte, maxDecPrefixLen_cons_cons, hm,
          Nat.succ_sub_one] at ihb ⊢
        refine ⟨by rw [List.take_succ_cons, deltaWord_succ, ihb.1], fun c rem hc ↦ ?_⟩
        rw [List.drop_succ_cons] at hc; have hne := ihb.2 c rem hc
        rwa [show (a - 1) - (m.succ : ZMod 3) =
          a - ((m.succ + 1 : ℕ) : ZMod 3) by push_cast; ring] at hne
      · simp [h]
    · by_cases h : b = a + 1
      · subst h
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (maxIncPrefixLen_pos (a + 1) t').ne'
        simp only [↓reduceIte, maxIncPrefixLen_cons_cons, hm, Nat.succ_sub_one] at ihb ⊢
        refine ⟨by rw [List.take_succ_cons, gammaWord_succ, ihb.1], fun c rem hc ↦ ?_⟩
        rw [List.drop_succ_cons] at hc; have hne := ihb.2 c rem hc
        rwa [show (a + 1) + (m.succ : ZMod 3) =
          a + ((m.succ + 1 : ℕ) : ZMod 3) by push_cast; ring] at hne
      · simp [h]
private theorem foldl_stepBlockState_eq_greedyBlocks (isInc : Bool) (a : ZMod 3)
    (t : List (ZMod 3)) :
    let st := t.foldl stepBlockState ⟨a, isInc, true, if isInc then 1 else 0, 1⟩
    let bs := greedyBlocks isInc (a :: t)
    st.incSum = incBlockSum isInc bs ∧ (st.isInc && st.oddLen) = endsInOddInc isInc bs ∧
    st.tot = (a :: t).length := by
  induction n : t.length using Nat.strong_induction_on generalizing isInc a t with
  | ind m ih_len => match t with
    | [] => cases isInc <;> simp [greedyBlocks_cons]
    | b :: t' =>
      set d := if isInc then maxIncPrefixLen (a :: b :: t') else maxDecPrefixLen (a :: b :: t')
      have hd_def : (if isInc then maxIncPrefixLen (a :: b :: t')
          else maxDecPrefixLen (a :: b :: t')) = d := rfl
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by
        cases isInc <;> [exact (maxDecPrefixLen_pos a _).ne'; exact (maxIncPrefixLen_pos a _).ne'])
      have hsplit : b :: t' = (b :: t').take k ++ (a :: b :: t').drop d := by
        rw [hk, List.drop_succ_cons]; exact (List.take_append_drop k _).symm
      have hpref := prefix_split_of_isInc isInc a (b :: t')
      dsimp only at hpref; rw [hd_def, show d - 1 = k from by omega] at hpref
      have hrun := foldl_stepBlockState_run a isInc true (if isInc then 1 else 0) 1 k
      have hodd : xor true (k % 2 == 1) = (d % 2 == 1) := by
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [hk, Nat.add_mod, h]
      rw [show (if isInc then 1 else 0) + (if isInc then k else 0) = if isInc then d else 0 by
          cases isInc <;> [simp; (simp [hk]; omega)], show 1 + k = d by omega, hodd] at hrun
      rw [show (b :: t').foldl stepBlockState ⟨a, isInc, true, if isInc then 1 else 0, 1⟩ =
          ((a :: b :: t').drop d).foldl stepBlockState ⟨if isInc then a + (k : ZMod 3)
            else a - (k : ZMod 3), isInc, d % 2 == 1, if isInc then d else 0, d⟩ from by
          conv_lhs => rw [hsplit, List.foldl_append, hpref.1, hrun],
        greedyBlocks_cons, hd_def]
      match hrem : (a :: b :: t').drop d with
      | [] =>
        have hdle : d ≤ (a :: b :: t').length := by
          cases isInc <;> [exact maxDecPrefixLen_le_length _; exact maxIncPrefixLen_le_length _]
        have hlen : (a :: b :: t').length - d = 0 := by simpa using congrArg List.length hrem
        simp [show d = (a :: b :: t').length by omega]
      | c :: rem =>
        have hstep : c ≠ let p := if isInc then a + (k : ZMod 3) else a - (k : ZMod 3)
          if isInc then p + 1 else p - 1 := by
          have hne := hpref.2 c rem hrem
          cases isInc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢ <;>
            [rwa [show a - (k : ZMod 3) - 1 = a - (d : ZMod 3) by rw [hk, Nat.cast_succ]; ring];
             rwa [show a + (k : ZMod 3) + 1 = a + (d : ZMod 3) by rw [hk, Nat.cast_succ]; ring]]
        rw [List.foldl_cons, stepBlockState]; simp only [hstep, ↓reduceIte]
        have hshift := foldl_stepBlockState_shift rem c (!isInc) true
          (if !isInc then 1 else 0) (if isInc then d else 0) 1 d
        rw [Nat.add_comm _ (if isInc then d else 0), Nat.add_comm 1 d] at hshift
        have hlen := congrArg List.length hrem
        simp only [List.length_drop, List.length_cons] at hlen n
        obtain ⟨ih1, ih2, ih3⟩ := ih_len rem.length (by omega) (!isInc) c rem rfl
        rw [hshift, hrem]; refine ⟨?_, ?_, by simp only [ih3, List.length_cons]; omega⟩
        · dsimp only; rw [ih1]; cases isInc <;> [simp; (simp; omega)]
        · dsimp only at ih2 ⊢; rw [ih2]; conv_rhs =>
            rw [greedyBlocks_cons (!isInc) c rem, endsInOddInc_cons_cons, ← greedyBlocks_cons]
private theorem foldl_eq_wordXY (h : ZMod 3) (t : List (ZMod 3)) :
    (t.foldl stepBlockState
      ⟨h, !wordStartsDec (h :: t), true, if !wordStartsDec (h :: t) then 1 else 0, 1⟩).toXY =
      wordXY (h :: t) := by
  obtain ⟨h1, h2, h3⟩ := foldl_stepBlockState_eq_greedyBlocks (!wordStartsDec (h :: t)) h t
  simp only [BlockState.toXY, wordXY_def, h1, h2, h3, wordIncCount_def, wordEndsOddInc_def]
  cases wordStartsDec (h :: t) <;> simp [decIncBlocks_def, incDecBlocks_def]

theorem wordsToCoordsLinear_eq : ∀ ω : List (ZMod 3), wordsToCoordsLinear ω = wordsToCoords ω
  | [] => by simp [wordsToCoordsLinear, wordsToCoords_nil]
  | a :: t => by
    simp only [wordsToCoordsLinear, wordsToCoords_def, decPrefixScan_eq]
    have hsd : (maxDecPrefixLen (a :: t) % 2 == 0 &&
        decide (maxDecPrefixLen (a :: t) < (a :: t).length)) =
        wordStartsDec (a :: t) := by simp [wordStartsDec, Bool.beq_eq_decide_eq]
    have hwr : wordRegion (a :: t) = some (if wordStartsDec (a :: t) then a - 1 else a) := by
      cases h : wordStartsDec (a :: t) <;> simp [wordRegion, h]
    rw [hsd, hwr, foldl_eq_wordXY]
@[simp] theorem wordsToCoordsLinear_nil : wordsToCoordsLinear [] = (0, 0) := by
  rw [wordsToCoordsLinear_eq, wordsToCoords_nil]

/-! ### Reduced-word adjacency and braid invariance (`regions` and `regionslemma`) -/

private theorem zmod3_ne_add_one : ∀ a : ZMod 3, a ≠ a + 1 := by decide
private theorem zmod3_ne_sub_one : ∀ a : ZMod 3, a ≠ a - 1 := by decide
private theorem zmod3_add_one_ne_sub_one : ∀ a : ZMod 3, a + 1 ≠ a - 1 := by decide
private theorem zmod3_sub_one_sub_one : ∀ a : ZMod 3, (a - 1) - 1 = a + 1 := by decide
private theorem zmod3_neg_add_succ : ∀ a : ZMod 3, -(a + (a + 1)) = a - 1 := by decide
private theorem zmod3_diff_or : ∀ a d : ZMod 3, d ≠ a - 1 → d = a ∨ d = a + 1 := by decide
private theorem zmod3_third_eq : ∀ {a b x : ZMod 3},
    a ≠ b → x ≠ a → x ≠ b → x = -(a + b) := by decide
private theorem zmod3_diff_cases : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
private theorem braidWord_ATilde2_eq (i j : ZMod 3) :
    CoxeterSystem.braidWord coxeterMatrixATilde2 i j = if i = j then [i] else [j, i, j] := by
  by_cases h : i = j <;>
    simp [CoxeterSystem.braidWord, coxeterMatrixATilde2_apply, h, CoxeterSystem.alternatingWord]
private theorem not_isReduced_pair (x : ZMod 3) : ¬cs.IsReduced [x, x] := by
  rw [show [x, x] = CoxeterSystem.alternatingWord x x 2 by simp [CoxeterSystem.alternatingWord]]
  exact cs.not_isReduced_alternatingWord x x (by simp) (by simp)
private theorem not_isReduced_alt4 {a b : ZMod 3} (hab : a ≠ b) : ¬cs.IsReduced [a, b, a, b] := by
  rw [show [a, b, a, b] = CoxeterSystem.alternatingWord a b 4 by
    simp [CoxeterSystem.alternatingWord]]
  exact cs.not_isReduced_alternatingWord a b (by simp [coxeterMatrixATilde2_off_diag hab])
    (by simp [coxeterMatrixATilde2_off_diag hab])

/-- If `pre ++ [a, b, a] ++ suf` is reduced with `a ≠ b`, then the letter immediately preceding or
following `[a, b, a]` (if any) must be `-(a + b)`. -/
theorem isReduced_braid_adj {pre suf : List (ZMod 3)} {a b : ZMod 3} (hab : a ≠ b)
    (hred : cs.IsReduced (pre ++ [a, b, a] ++ suf)) :
    (∀ x, pre.getLast? = some x → x = -(a + b)) ∧
    (∀ c, suf.head? = some c → c = -(a + b)) := by
  refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
  · have hne : pre ≠ [] := by rintro rfl; simp at hx
    have hsplit : pre = pre.dropLast ++ [x] := by
      simpa [Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hx)] using
        (List.dropLast_append_getLast hne).symm
    have h4 : cs.IsReduced [x, a, b, a] := by
      have hdrop := hred.drop pre.dropLast.length; nth_rw 2 [hsplit] at hdrop
      rw [List.append_assoc, List.append_assoc, List.drop_left] at hdrop; simpa using hdrop.take 4
    exact zmod3_third_eq hab (fun h ↦ not_isReduced_pair x (by subst h; simpa using h4.take 2))
      (fun h ↦ not_isReduced_alt4 hab.symm (by subst h; exact h4))
  · rcases suf with _ | ⟨d, t⟩; · simp at hc
    obtain rfl : c = d := by simpa using hc.symm
    have h4 : cs.IsReduced [a, b, a, c] := by
      have hdrop := hred.drop pre.length; rw [List.append_assoc, List.drop_left] at hdrop
      simpa using hdrop.take 4
    exact zmod3_third_eq hab (fun h ↦ not_isReduced_pair c (by subst h; simpa using h4.drop 2))
      (fun h ↦ not_isReduced_alt4 hab (by subst h; exact h4))

private theorem wordStartsDec_braid_succ_aux {pre suf : List (ZMod 3)} {a : ZMod 3}
    (hpre : pre ≠ []) (hred : cs.IsReduced (pre ++ [a, a + 1, a] ++ suf)) :
    maxDecPrefixLen (pre ++ [a, a + 1, a] ++ suf) % 2 =
      maxDecPrefixLen (pre ++ [a + 1, a, a + 1] ++ suf) % 2 ∧
    (maxDecPrefixLen (pre ++ [a, a + 1, a] ++ suf) < (pre ++ [a, a + 1, a] ++ suf).length ↔
      maxDecPrefixLen (pre ++ [a + 1, a, a + 1] ++ suf) <
        (pre ++ [a + 1, a, a + 1] ++ suf).length) := by
  have hab := zmod3_ne_add_one a; have hne1 := zmod3_add_one_ne_sub_one a
  have hsub : a = (a + 1) - 1 := by ring
  match pre with
  | [] => exact absurd rfl hpre
  | [x] =>
    have hx := (isReduced_braid_adj hab hred).1 x (by simp); rw [zmod3_neg_add_succ a] at hx
    subst hx
    simp only [List.cons_append, List.nil_append, maxDecPrefixLen_cons_cons, zmod3_sub_one_sub_one,
      hab, ↓reduceIte, ← hsub, hne1, List.length_cons]; exact ⟨trivial, by omega⟩
  | x :: y :: t =>
    by_cases hy : y = x - 1
    · have ih := wordStartsDec_braid_succ_aux (pre := y :: t) (List.cons_ne_nil _ _)
        (by simpa using hred.drop 1)
      simp only [List.cons_append, List.append_assoc, maxDecPrefixLen_cons_cons, hy, ↓reduceIte,
        List.length_cons] at ih ⊢; omega
    · simp [hy]
private theorem wordStartsDec_braid_succ_ne {pre suf : List (ZMod 3)} {a : ZMod 3}
    (hpre : pre ≠ []) (hred : cs.IsReduced (pre ++ [a, a + 1, a] ++ suf)) :
    wordStartsDec (pre ++ [a, a + 1, a] ++ suf) =
      wordStartsDec (pre ++ [a + 1, a, a + 1] ++ suf) ∧
    wordRegion (pre ++ [a, a + 1, a] ++ suf) = wordRegion (pre ++ [a + 1, a, a + 1] ++ suf) := by
  have ⟨hmod, hlt⟩ := wordStartsDec_braid_succ_aux hpre hred
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hpre
  simp only [List.cons_append, List.append_assoc, List.nil_append] at hmod hlt ⊢
  have h1 := and_congr (Iff.of_eq (congrArg (· = 0) hmod)) hlt
  simp only [wordStartsDec_cons, wordRegion_cons, Nat.even_iff]
  exact ⟨decide_eq_decide.mpr h1, by simp only [h1]⟩
private theorem wordRegion_braid_succ {pre suf : List (ZMod 3)} {a : ZMod 3}
    (hred : cs.IsReduced (pre ++ [a, a + 1, a] ++ suf)) :
    wordRegion (pre ++ [a, a + 1, a] ++ suf) = wordRegion (pre ++ [a + 1, a, a + 1] ++ suf) := by
  by_cases hpre : pre = []
  · subst hpre; simp [wordRegion_cons, show (a + 1) - 1 = a by ring, zmod3_add_one_ne_sub_one a]
  · exact (wordStartsDec_braid_succ_ne hpre hred).2

/-- Proposition `regions` (`Shadows.tex:655`): reduced words differing by a braid move lie in the
same region. -/
theorem wordRegion_eq_of_isBraidMove {ω ω' : List (ZMod 3)} (hω : cs.IsReduced ω)
    (hω' : cs.IsReduced ω') (hm : CoxeterSystem.IsBraidMove coxeterMatrixATilde2 ω ω') :
    wordRegion ω = wordRegion ω' := by
  rcases hm with ⟨pre, suf, i, j⟩
  rw [braidWord_ATilde2_eq i j] at hω ⊢; rw [braidWord_ATilde2_eq j i] at hω' ⊢
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte] at hω hω' ⊢
    rcases zmod3_diff_cases i j hij with rfl | rfl <;>
      [exact (wordRegion_braid_succ hω').symm; exact wordRegion_braid_succ hω]

private theorem foldl_stepBlockState_braid3 (a : ZMod 3) (st : BlockState) (hp : st.prev = a - 1) :
    ([a, a + 1, a].foldl stepBlockState st = ⟨a, false, true, st.incSum + 2, st.tot + 3⟩) ∧
    ([a + 1, a, a + 1].foldl stepBlockState st =
      ⟨a + 1, true, true, st.incSum + 1, st.tot + 3⟩) := by
  rcases st with ⟨p, inc0, odd0, u0, L0⟩; simp only at hp; subst hp
  have hab := zmod3_ne_add_one a; have h1 : (a - 1) - 1 = a + 1 := zmod3_sub_one_sub_one a
  cases inc0 <;> simp [stepBlockState, h1, show (a - 1) + 1 = a by ring,
    show (a + 1) - 1 = a by ring, show (a + 1) + 1 = a - 1 by rw [← h1]; ring,
    hab, hab.symm, zmod3_ne_sub_one a, zmod3_add_one_ne_sub_one a]
private theorem foldl_stepBlockState_braid_pair (a : ZMod 3) (u L : ℕ) (suf : List (ZMod 3))
    (hsuf : cs.IsReduced ([a, a + 1, a] ++ suf)) :
    (suf.foldl stepBlockState ⟨a, false, true, u + 2, L + 3⟩).toXY =
      (suf.foldl stepBlockState ⟨a + 1, true, true, u + 1, L + 3⟩).toXY := by
  have hab := zmod3_ne_add_one a
  have hcb : (a + 1) + 1 = a - 1 := by rw [← zmod3_sub_one_sub_one a]; ring
  match suf with
  | [] =>
    simp only [List.foldl_nil, BlockState.toXY, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and]; exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  | c :: tail =>
    have hc := (isReduced_braid_adj hab (pre := []) hsuf).2 c (by simp)
    rw [zmod3_neg_add_succ a] at hc; subst hc
    simp only [List.foldl_cons, show stepBlockState ⟨a, false, true, u + 2, L + 3⟩ (a - 1) =
        ⟨a - 1, false, false, u + 2, L + 4⟩ by simp [stepBlockState],
      show stepBlockState ⟨a + 1, true, true, u + 1, L + 3⟩ (a - 1) =
        ⟨a - 1, true, false, u + 2, L + 4⟩ by simp [stepBlockState, hcb]]
    match tail with
    | [] => simp [BlockState.toXY]
    | d :: t =>
      have hd_ne : d ≠ a - 1 := fun h ↦ not_isReduced_pair (a - 1)
        (by subst h; simpa using (hsuf.drop 3).take 2)
      rcases zmod3_diff_or a d hd_ne with hd | hd <;> rw [hd]
      · simp [stepBlockState, show a ≠ (a - 1) - 1 by rw [zmod3_sub_one_sub_one]; exact hab,
          show (a - 1) + 1 = a by ring]
      · simp [stepBlockState, zmod3_sub_one_sub_one a]
private theorem foldl_stepBlockState_prev (p x : ZMod 3) (st : BlockState) (hp : st.prev = p) :
    ∀ pt : List (ZMod 3), (p :: pt).getLast? = some x → (pt.foldl stepBlockState st).prev = x
  | [], h => by simp only [List.getLast?_singleton, Option.some.injEq] at h; simp [hp, h]
  | q :: qt, h => by
    rw [List.foldl_cons]
    refine foldl_stepBlockState_prev q x _ (by simp only [stepBlockState]; split_ifs <;> rfl)
      qt (by simpa using h)
private theorem wordXY_eq_of_isBraidMove_succ {pre suf : List (ZMod 3)} {a : ZMod 3}
    (hω : cs.IsReduced (pre ++ [a, a + 1, a] ++ suf)) :
    wordXY (pre ++ [a, a + 1, a] ++ suf) = wordXY (pre ++ [a + 1, a, a + 1] ++ suf) := by
  have hab := zmod3_ne_add_one a; have hne1 := zmod3_add_one_ne_sub_one a
  have hsub : a = (a + 1) - 1 := by ring
  have hsuf_red : cs.IsReduced ([a, a + 1, a] ++ suf) := by
    have hdrop := hω.drop pre.length; rwa [List.append_assoc, List.drop_left] at hdrop
  cases pre with
  | nil =>
    have hna : a ≠ (a + 1) + 1 := (by decide : ∀ x : ZMod 3, x ≠ (x + 1) + 1) a
    simp only [List.nil_append, List.cons_append]
    rw [← foldl_eq_wordXY, ← foldl_eq_wordXY,
      show wordStartsDec (a :: (a + 1) :: a :: suf) = false by simp [wordStartsDec_cons, hne1],
      show wordStartsDec ((a + 1) :: a :: (a + 1) :: suf) = true by
        simp [wordStartsDec_cons, maxDecPrefixLen_cons_cons, ← hsub, hne1]]
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, List.foldl_cons, stepBlockState,
      ← hsub, hna, hne1, Bool.false_eq_true]
    simpa [Nat.zero_add] using foldl_stepBlockState_braid_pair a 0 0 suf hsuf_red
  | cons p pt =>
    have hsd := (wordStartsDec_braid_succ_ne (pre := p :: pt) (List.cons_ne_nil _ _) hω).1
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hsd ⊢
    rw [← foldl_eq_wordXY, ← foldl_eq_wordXY, ← hsd, List.foldl_append, List.foldl_append]
    set b0 := !wordStartsDec (p :: (pt ++ a :: (a + 1) :: a :: suf))
    have hgl := List.getLast?_eq_some_getLast (List.cons_ne_nil p pt)
    have hx' := ((isReduced_braid_adj hab (pre := p :: pt) hω).1 _ hgl).trans
      (zmod3_neg_add_succ a)
    obtain ⟨hl, hr⟩ := foldl_stepBlockState_braid3 a _ (foldl_stepBlockState_prev p (a - 1)
      ⟨p, b0, true, if b0 then 1 else 0, 1⟩ rfl pt (hgl.trans (congrArg some hx')))
    rw [show a :: (a + 1) :: a :: suf = [a, a + 1, a] ++ suf from rfl, List.foldl_append, hl,
      show (a + 1) :: a :: (a + 1) :: suf = [a + 1, a, a + 1] ++ suf from rfl,
      List.foldl_append, hr]
    exact foldl_stepBlockState_braid_pair a _ _ suf hsuf_red

/-- Proposition `regionslemma` (`Shadows.tex:683`): reduced words differing by a braid move yield
the same coordinates under `wordsToCoords`. -/
theorem wordsToCoords_eq_of_isBraidMove {ω ω' : List (ZMod 3)} (hω : cs.IsReduced ω)
    (hω' : cs.IsReduced ω') (hm : CoxeterSystem.IsBraidMove coxeterMatrixATilde2 ω ω') :
    wordsToCoords ω = wordsToCoords ω' := by
  have hreg := wordRegion_eq_of_isBraidMove hω hω' hm
  rcases hm with ⟨pre, suf, i, j⟩
  rw [braidWord_ATilde2_eq i j] at hω hreg ⊢; rw [braidWord_ATilde2_eq j i] at hω' hreg ⊢
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte] at hω hω' hreg ⊢
    have hxy : wordXY (pre ++ [j, i, j] ++ suf) = wordXY (pre ++ [i, j, i] ++ suf) := by
      rcases zmod3_diff_cases i j hij with rfl | rfl <;>
        [exact (wordXY_eq_of_isBraidMove_succ hω').symm; exact wordXY_eq_of_isBraidMove_succ hω]
    simp only [wordsToCoords_def, hreg, hxy]

private theorem braidEquivalent_invariant {α : Type*} (f : List (ZMod 3) → α)
    (hf : ∀ {u v}, cs.IsReduced u → cs.IsReduced v →
      CoxeterSystem.IsBraidMove coxeterMatrixATilde2 u v → f u = f v)
    {ω ω' : List (ZMod 3)} (hω : cs.IsReduced ω)
    (heq : CoxeterSystem.BraidEquivalent coxeterMatrixATilde2 ω ω') : f ω = f ω' :=
  (CoxeterSystem.BraidEquivalent.induction_on
    (P := fun u v ↦ (cs.IsReduced u ↔ cs.IsReduced v) ∧ (cs.IsReduced u → f u = f v)) heq
    (fun {_ _} hm ↦ let h := (CoxeterSystem.BraidEquivalent.of_isBraidMove hm).isReduced_iff cs;
      ⟨h, fun hu ↦ hf hu (h.mp hu) hm⟩)
    (fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩) (fun h ↦ ⟨h.1.symm, fun hv ↦ (h.2 (h.1.mpr hv)).symm⟩)
    (fun h1 h2 ↦ ⟨h1.1.trans h2.1, fun hu ↦ (h1.2 hu).trans (h2.2 (h1.1.mp hu))⟩)).2 hω

/-- Reduced braid-equivalent words lie in the same region. -/
theorem wordRegion_eq_of_braidEquivalent {ω ω' : List (ZMod 3)} (hω : cs.IsReduced ω)
    (heq : CoxeterSystem.BraidEquivalent coxeterMatrixATilde2 ω ω') :
    wordRegion ω = wordRegion ω' :=
  braidEquivalent_invariant wordRegion wordRegion_eq_of_isBraidMove hω heq

/-- Reduced braid-equivalent words yield the same coordinates under `wordsToCoords`. -/
theorem wordsToCoords_eq_of_braidEquivalent {ω ω' : List (ZMod 3)} (hω : cs.IsReduced ω)
    (heq : CoxeterSystem.BraidEquivalent coxeterMatrixATilde2 ω ω') :
    wordsToCoords ω = wordsToCoords ω' :=
  braidEquivalent_invariant wordsToCoords wordsToCoords_eq_of_isBraidMove hω heq

end Papers.arxiv_2607_21054
