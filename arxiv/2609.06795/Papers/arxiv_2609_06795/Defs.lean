module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finsupp.Order

/-!
# Core Definitions for 2nd-Order Generalized Zeckendorf Expansions

This module defines the fundamental objects and notation for Sungkon Chang's paper on
second-order generalized Zeckendorf expansions (`arXiv:2609.06795`): finitely supported
non-negative integer coefficient tuples `ℕ →₀ ℕ`, the order `ord`, list conversions and prefix
concatenation `prependList`, evaluation `evalSeq`, semi-proper blocks and the standard expansion
rule `Ep`, `Em`, `E`, `Eo`, `Ebar`, second-order recurrence sequences `InHClass` and `HSeq`,
unique expansion and fundamental sequence predicates, counting sets `RSet`, `SSet`, `TSet`, `Tp`,
`Tm`, `Sp`, `Sm`, `SpShift`, `SV`, and the spectral constants `charRootAlpha`, `charRootBeta`,
`omegaConst`, `rConst`, `vConst`, `errTerm`, `ellZero`, and `pConst`.

All sequences and tuples use 0-based indexing (`G 0 = G₁`, `G 1 = G₂`, `ε 0 = ε₁`), aligning with
`LinearRecurrence.orderTwo`, `Colex (ℕ →₀ ℕ)`, and `Finset.range`.

## Main declarations

* `Papers.arxiv_2609_06795.ord`: support upper bound (`0` for the zero tuple, `max supp + 1`
  otherwise).
* `Papers.arxiv_2609_06795.ofList`, `Papers.arxiv_2609_06795.toList`,
  `Papers.arxiv_2609_06795.prependList`, `Papers.arxiv_2609_06795.shiftLeft`: conversions
  between finite `List ℕ` tuples and `ℕ →₀ ℕ` plus prefix/shift operators.
* `Papers.arxiv_2609_06795.evalSeq`: evaluation `∑ k, ε k * G k`.
* `Papers.arxiv_2609_06795.IsSemiProperBlock`, `Papers.arxiv_2609_06795.IsEpList`,
  `Papers.arxiv_2609_06795.Ep`, `Papers.arxiv_2609_06795.Em`, `Papers.arxiv_2609_06795.E`,
  `Papers.arxiv_2609_06795.Eo`, `Papers.arxiv_2609_06795.Ebar`,
  `Papers.arxiv_2609_06795.NNB`: standard rule of expansions and base-`B` ambient collection.
* `Papers.arxiv_2609_06795.InHClass`, `Papers.arxiv_2609_06795.HSeq`,
  `Papers.arxiv_2609_06795.HasUniqueExpansion`, `Papers.arxiv_2609_06795.IsFundamentalSeq`:
  second-order recurrence sequences, canonical increasing fundamental sequence, and expansion
  properties.
* `Papers.arxiv_2609_06795.RSet`, `Papers.arxiv_2609_06795.SSet`,
  `Papers.arxiv_2609_06795.TSet`, `Papers.arxiv_2609_06795.TpSet`,
  `Papers.arxiv_2609_06795.SpSet`, `Papers.arxiv_2609_06795.SpShiftSet`,
  `Papers.arxiv_2609_06795.SVSet`: expandable integer sets and tuple counting sets.
* `Papers.arxiv_2609_06795.charRootAlpha`, `Papers.arxiv_2609_06795.charRootBeta`,
  `Papers.arxiv_2609_06795.omegaConst`, `Papers.arxiv_2609_06795.rConst`,
  `Papers.arxiv_2609_06795.vConst`, `Papers.arxiv_2609_06795.errTerm`,
  `Papers.arxiv_2609_06795.ellZero`, `Papers.arxiv_2609_06795.pConst`: characteristic roots
  and asymptotic constants.

## Source correspondence

* `Zec-Expansions-2nd-Order-6-arXiv.tex` (`arXiv:2609.06795`):
  * `def:cf` (`ord`, `ofList`, `toList`, `evalSeq`)
  * `def:Z-collection` (`IsSemiProperBlock`, `IsEpList`, `Ep`, `Em`, `E`)
  * `def:expansions-eval` (`HasUniqueExpansion`, `IsFundamentalSeq`)
  * `def:3-recurrence` (`InHClass`), `HSeq`
  * `def:char-poly` (`charRootAlpha`, `charRootBeta`, `a0Const`, `b0Const`, `a1Const`, `b1Const`)
  * `def:R`, `eq:E(X)` (`RSet`, `rCard`, `omegaConst`, `betaAbs`, `rConst`, `gammaConst`, `errTerm`)
  * `thm:main-1` (`ellZero`, `pConst`)
  * `eq:block-decomp` (`prependList`, `IsEList`)
  * `thm:well-ordered` (`baseBound`, `NNB`)
  * `def:cF0` (`Eo`, `Ebar`), `def:tail-body` (`headTuple`, `tailTuple`), `def:ep[a,b]` (`pair23`)
  * `def:cFstar` (`equivClass`), `def:S(X)` (`SSet`, `TSet`), `def:Tp` (`TpSet`, `TmSet`, `SpSet`,
    `SmSet`), `def:Gm` (`SpShiftSet`), `def:Rv` (`SVSet`)

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Orders, list conversions, shifts, and evaluations -/

/-- The order `ord ε` of a finitely supported coefficient tuple `ε : ℕ →₀ ℕ`: `0` when `ε = 0`,
and `1 + max ε.support` otherwise. -/
def ord (ε : ℕ →₀ ℕ) : ℕ :=
  if h : ε.support.Nonempty then ε.support.max' h + 1 else 0

/-- Unfolding equation for `ord`. -/
theorem ord_def (ε : ℕ →₀ ℕ) :
    ord ε = if h : ε.support.Nonempty then ε.support.max' h + 1 else 0 := by
  rfl

@[simp]
theorem ord_zero : ord 0 = 0 := by
  simp [ord]

@[simp]
theorem ord_eq_zero_iff {ε : ℕ →₀ ℕ} : ord ε = 0 ↔ ε = 0 := by
  rcases eq_or_ne ε 0 with rfl | hne
  · simp
  · have hne_s : ε.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    rw [ord_def]
    simp [hne, hne_s]

@[simp]
theorem ord_pos_iff {ε : ℕ →₀ ℕ} : 0 < ord ε ↔ ε ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ord_eq_zero_iff]

theorem eq_zero_of_ord_le {ε : ℕ →₀ ℕ} {k : ℕ} (hk : ord ε ≤ k) : ε k = 0 := by
  by_contra hne
  have hmem : k ∈ ε.support := Finsupp.mem_support_iff.mpr hne
  have hne_s : ε.support.Nonempty := ⟨k, hmem⟩
  have hmax : k ≤ ε.support.max' hne_s := Finset.le_max' ε.support k hmem
  rw [ord_def] at hk
  simp only [hne_s, ↓reduceDIte] at hk
  omega

theorem lt_ord_of_ne_zero {ε : ℕ →₀ ℕ} {k : ℕ} (hk : ε k ≠ 0) : k < ord ε := by
  by_contra hle
  exact hk (eq_zero_of_ord_le (Nat.le_of_not_lt hle))

theorem ne_zero_ord_sub_one {ε : ℕ →₀ ℕ} (h : ε ≠ 0) : ε (ord ε - 1) ≠ 0 := by
  have hne : ε.support.Nonempty := Finsupp.support_nonempty_iff.mpr h
  rw [ord_def]
  simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
  exact Finsupp.mem_support_iff.mp (Finset.max'_mem ε.support hne)

theorem ord_le_iff {ε : ℕ →₀ ℕ} {n : ℕ} : ord ε ≤ n ↔ ∀ k, n ≤ k → ε k = 0 := by
  refine ⟨fun h k hk ↦ eq_zero_of_ord_le (h.trans hk), fun h ↦ ?_⟩
  by_contra hgt
  have hpos : 0 < ord ε := by omega
  have hne : ε ≠ 0 := ord_pos_iff.mp hpos
  exact ne_zero_ord_sub_one hne (h (ord ε - 1) (by omega))

@[simp]
theorem ord_single {k c : ℕ} (hc : c ≠ 0) : ord (Finsupp.single k c) = k + 1 := by
  apply le_antisymm
  · rw [ord_le_iff]
    intro j hj
    exact Finsupp.single_eq_of_ne (by omega)
  · exact Nat.succ_le_of_lt (lt_ord_of_ne_zero (by simp [hc]))

private theorem list_getD_eq_zero_of_le (l : List ℕ) {k : ℕ} (hk : l.length ≤ k) :
    l.getD k 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- Embed a finite list `l : List ℕ` into `ℕ →₀ ℕ` by zero-padding beyond `l.length`. -/
noncomputable def ofList (l : List ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range l.length) (fun i ↦ l.getD i 0) fun i hi ↦ by
    rw [Finset.mem_range]
    by_contra hle
    exact hi (list_getD_eq_zero_of_le l (Nat.le_of_not_lt hle))

/-- Unfolding equation for `ofList`. -/
theorem ofList_def (l : List ℕ) (i : ℕ) : ofList l i = l.getD i 0 := by
  simp [ofList]

@[simp]
theorem ofList_apply (l : List ℕ) (i : ℕ) : ofList l i = l.getD i 0 := by
  simp [ofList]

@[simp]
theorem ofList_nil : ofList [] = 0 := by
  ext i
  simp

theorem ord_ofList_le (l : List ℕ) : ord (ofList l) ≤ l.length := by
  rw [ord_le_iff]
  intro k hk
  simp [hk, List.getD_eq_getElem?_getD]

/-- Canonical minimal finite list representing `ε : ℕ →₀ ℕ`, of length `ord ε`. -/
def toList (ε : ℕ →₀ ℕ) : List ℕ :=
  List.ofFn fun i : Fin (ord ε) ↦ ε i

/-- Unfolding equation for `toList`. -/
theorem toList_def (ε : ℕ →₀ ℕ) : toList ε = List.ofFn fun i : Fin (ord ε) ↦ ε i := by
  rfl

@[simp]
theorem toList_zero : toList 0 = [] := by
  simp [toList]

@[simp]
theorem length_toList (ε : ℕ →₀ ℕ) : (toList ε).length = ord ε := by
  simp [toList]

@[simp]
theorem ofList_toList (ε : ℕ →₀ ℕ) : ofList (toList ε) = ε := by
  ext i
  simp only [ofList_apply, toList]
  by_cases hi : i < ord ε
  · simp [List.getD_eq_getElem?_getD, hi]
  · rw [list_getD_eq_zero_of_le _ (by simp; omega), eq_zero_of_ord_le (Nat.le_of_not_lt hi)]

/-- Prepend a finite prefix `v : List ℕ` (preserving its exact length `v.length`) before `w`. -/
noncomputable def prependList (v : List ℕ) (w : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset
    (Finset.range v.length ∪ w.support.map ⟨(· + v.length), add_left_injective _⟩)
    (fun i ↦ if i < v.length then v.getD i 0 else w (i - v.length)) fun i hi ↦ by
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_map]
      by_cases hiv : i < v.length
      · exact Or.inl hiv
      · refine Or.inr ⟨i - v.length, ?_, by simp [Nat.sub_add_cancel (Nat.le_of_not_lt hiv)]⟩
        rw [Finsupp.mem_support_iff]
        simpa [hiv] using hi

/-- Unfolding equation for `prependList`. -/
theorem prependList_def (v : List ℕ) (w : ℕ →₀ ℕ) (i : ℕ) :
    prependList v w i = if i < v.length then v.getD i 0 else w (i - v.length) := by
  rfl

@[simp]
theorem prependList_apply (v : List ℕ) (w : ℕ →₀ ℕ) (i : ℕ) :
    prependList v w i = if i < v.length then v.getD i 0 else w (i - v.length) := by
  rfl

@[simp]
theorem prependList_nil (w : ℕ →₀ ℕ) : prependList [] w = w := by
  ext i
  simp

theorem prependList_append (u v : List ℕ) (w : ℕ →₀ ℕ) :
    prependList (u ++ v) w = prependList u (prependList v w) := by
  ext i
  simp only [prependList_apply, List.length_append]
  by_cases h1 : i < u.length
  · have h2 : i < u.length + v.length := by omega
    simp [h1, h2, List.getD_eq_getElem?_getD]
  · by_cases h2 : i < u.length + v.length
    · have h3 : i - u.length < v.length := by omega
      simp [h1, h2, h3, List.getD_eq_getElem?_getD,
        List.getElem_append_right (Nat.le_of_not_lt h1)]
    · have h3 : ¬ i - u.length < v.length := by omega
      simp [h1, h2, h3, Nat.sub_sub]

@[simp]
theorem prependList_zero (v : List ℕ) : prependList v 0 = ofList v := by
  ext i
  by_cases hi : i < v.length
  · simp [hi]
  · simp [hi]

@[simp]
theorem prependList_inj_right (v : List ℕ) {w₁ w₂ : ℕ →₀ ℕ} :
    prependList v w₁ = prependList v w₂ ↔ w₁ = w₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext k
  have hk := congrArg (fun f ↦ f (k + v.length)) h
  simpa using hk

/-- Shift a coefficient tuple one position left: `(shiftLeft ε) k = ε (k + 1)`. -/
noncomputable def shiftLeft (ε : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.comapDomain Nat.succ ε Nat.succ_injective.injOn

/-- Unfolding equation for `shiftLeft`. -/
theorem shiftLeft_def (ε : ℕ →₀ ℕ) (k : ℕ) : shiftLeft ε k = ε (k + 1) := by
  rfl

@[simp]
theorem shiftLeft_apply (ε : ℕ →₀ ℕ) (k : ℕ) : shiftLeft ε k = ε (k + 1) := by
  rfl

@[simp]
theorem shiftLeft_zero : shiftLeft 0 = 0 := by
  ext k
  simp

@[simp]
theorem shiftLeft_prependList_cons (a : ℕ) (v : List ℕ) (w : ℕ →₀ ℕ) :
    shiftLeft (prependList (a :: v) w) = prependList v w := by
  ext k
  by_cases hk : k < v.length
  · simp [hk]
  · simp [hk, show k + 1 - (v.length + 1) = k - v.length by omega]

theorem prependList_head_shiftLeft (ε : ℕ →₀ ℕ) :
    prependList [ε 0] (shiftLeft ε) = ε := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp

/-- The second and third 1-based entries `(ε 1, ε 2)` (written `ε[2, 3]` in the paper). -/
def pair23 (ε : ℕ →₀ ℕ) : ℕ × ℕ :=
  (ε 1, ε 2)

/-- Unfolding equation for `pair23`. -/
theorem pair23_def (ε : ℕ →₀ ℕ) : pair23 ε = (ε 1, ε 2) := by
  rfl

@[simp]
theorem pair23_apply (ε : ℕ →₀ ℕ) : pair23 ε = (ε 1, ε 2) := by
  rfl

/-- Evaluation `ε · G = ∑ k, ε k * G k` of a tuple `ε` against a base sequence `G`. -/
def evalSeq (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) : ℕ :=
  ε.sum fun k c ↦ c * G k

/-- Unfolding equation for `evalSeq`. -/
theorem evalSeq_def (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) :
    evalSeq G ε = ε.sum fun k c ↦ c * G k := by
  rfl

@[simp]
theorem evalSeq_zero (G : ℕ → ℕ) : evalSeq G 0 = 0 := by
  simp [evalSeq]

@[simp]
theorem evalSeq_single (G : ℕ → ℕ) (k c : ℕ) :
    evalSeq G (Finsupp.single k c) = c * G k := by
  simp [evalSeq]

theorem evalSeq_eq_sum_range {G : ℕ → ℕ} {ε : ℕ →₀ ℕ} {N : ℕ} (hN : ord ε ≤ N) :
    evalSeq G ε = ∑ k ∈ Finset.range N, ε k * G k := by
  rw [evalSeq, Finsupp.sum_of_support_subset _ _ _ (fun _ _ ↦ zero_mul _)]
  intro k hk
  rw [Finset.mem_range]
  exact lt_of_lt_of_le (lt_ord_of_ne_zero (Finsupp.mem_support_iff.mp hk)) hN

theorem evalSeq_prependList (G : ℕ → ℕ) (v : List ℕ) (w : ℕ →₀ ℕ) :
    evalSeq G (prependList v w) =
      evalSeq G (ofList v) + evalSeq (fun k ↦ G (k + v.length)) w := by
  have hord : ord (prependList v w) ≤ v.length + ord w := by
    rw [ord_le_iff]
    intro k hk
    rw [prependList_apply, ite_eq_right_iff.mpr (by omega)]
    exact eq_zero_of_ord_le (by omega)
  rw [evalSeq_eq_sum_range hord, Finset.sum_range_add,
    evalSeq_eq_sum_range (ord_ofList_le v), evalSeq_eq_sum_range (le_refl (ord w))]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [hi]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prependList_apply, ite_eq_right_iff.mpr (by omega)]
    simp [add_comm]

theorem evalSeq_cons (G : ℕ → ℕ) (a : ℕ) (w : ℕ →₀ ℕ) :
    evalSeq G (prependList [a] w) = a * G 0 + evalSeq (fun k ↦ G (k + 1)) w := by
  rw [evalSeq_prependList, evalSeq_eq_sum_range (ord_ofList_le [a])]
  simp

theorem evalSeq_add (G : ℕ → ℕ) (ε δ : ℕ →₀ ℕ) :
    evalSeq G (ε + δ) = evalSeq G ε + evalSeq G δ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-! ### Semi-proper blocks and the standard rule of expansions -/

/-- A finite list `b : List ℕ` is a semi-proper block for parameters `(g, h)` if it is `[c]`
with `c < g` or `[c, g]` with `c < h`. -/
def IsSemiProperBlock (g h : ℕ) (b : List ℕ) : Prop :=
  0 < g ∧ 0 < h ∧ ((∃ c < g, b = [c]) ∨ (∃ c < h, b = [c, g]))

/-- Unfolding equation for `IsSemiProperBlock`. -/
theorem isSemiProperBlock_def (g h : ℕ) (b : List ℕ) :
    IsSemiProperBlock g h b ↔
      0 < g ∧ 0 < h ∧ ((∃ c < g, b = [c]) ∨ (∃ c < h, b = [c, g])) :=
  Iff.rfl

/-- Right-to-left concatenation predicate for finite tuples in `Ep`. -/
inductive IsEpList (g h : ℕ) : List ℕ → Prop
  | nil : IsEpList g h []
  | snoc_single {l : List ℕ} {c : ℕ} : IsEpList g h l → c < g → IsEpList g h (l ++ [c])
  | snoc_pair {l : List ℕ} {c : ℕ} : IsEpList g h l → c < h → IsEpList g h (l ++ [c, g])

/-- Recursive Boolean decision procedure on reversed lists for `IsEpList`. -/
def isEpListRev (g h : ℕ) : List ℕ → Bool
  | [] => true
  | c :: r =>
    if c < g then isEpListRev g h r
    else if c == g then
      match r with
      | b :: r' => decide (b < h) && isEpListRev g h r'
      | [] => false
    else false

@[simp]
theorem isEpListRev_nil (g h : ℕ) : isEpListRev g h [] = true := by
  rfl

@[simp]
theorem isEpListRev_cons (g h c : ℕ) (r : List ℕ) :
    isEpListRev g h (c :: r) =
      if c < g then isEpListRev g h r
      else if c == g then
        match r with
        | b :: r' => decide (b < h) && isEpListRev g h r'
        | [] => false
      else false := by
  cases r <;> rfl

/-- Boolean decision procedure for `IsEpList g h l`. -/
def isEpListBool (g h : ℕ) (l : List ℕ) : Bool :=
  isEpListRev g h l.reverse

private theorem isEpListRev_iff_isEpList_aux (g h : ℕ) :
    ∀ n : ℕ, ∀ r : List ℕ, r.length ≤ n → (IsEpList g h r.reverse ↔ isEpListRev g h r = true) := by
  intro n
  induction n with
  | zero =>
    intro r hr
    cases r with
    | nil =>
      simp only [List.reverse_nil, isEpListRev_nil, iff_true]
      exact IsEpList.nil
    | cons _ _ => simp at hr
  | succ n ih =>
    intro r hr
    cases r with
    | nil =>
      simp only [List.reverse_nil, isEpListRev_nil, iff_true]
      exact IsEpList.nil
    | cons c r =>
      rw [isEpListRev_cons, List.reverse_cons]
      by_cases hlt : c < g
      · simp only [hlt, ↓reduceIte]
        rw [← ih r (by simpa using hr)]
        constructor
        · intro hEp
          generalize hL : r.reverse ++ [c] = L at hEp
          cases hEp with
          | nil => exact absurd hL (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c []))
          | snoc_single hl' _ =>
            have heq := List.append_inj_left' hL (by simp)
            subst heq
            exact hl'
          | snoc_pair _ _ =>
            have hlast := congrArg List.getLast? hL
            simp at hlast
            omega
        · intro hEp
          exact IsEpList.snoc_single hEp hlt
      · by_cases heq : c = g
        · subst heq
          simp only [hlt, ↓reduceIte, beq_self_eq_true]
          cases r with
          | nil =>
            simp only [Bool.false_eq_true, iff_false]
            intro hEp
            generalize hL : ([].reverse : List ℕ) ++ [c] = L at hEp
            cases hEp with
            | nil => simp at hL
            | snoc_single _ hc =>
              have hlast := congrArg List.getLast? hL
              simp at hlast
              omega
            | snoc_pair _ _ =>
              have hlen := congrArg List.length hL
              simp at hlen
          | cons b r' =>
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            rw [← ih r' (by simp at hr; omega)]
            constructor
            · intro hEp
              generalize hL : (b :: r').reverse ++ [c] = L at hEp
              cases hEp with
              | nil => simp at hL
              | snoc_single _ hc =>
                have hlast := congrArg List.getLast? hL
                simp at hlast
                omega
              | snoc_pair hl' hc =>
                have hrev := congrArg List.reverse hL
                simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons,
                  List.reverse_nil, List.nil_append, List.cons_append,
                  List.cons.injEq, true_and] at hrev
                rw [hrev.1, hrev.2, List.reverse_reverse]
                exact ⟨hc, hl'⟩
            · rintro ⟨hb, hr'⟩
              simpa [List.append_assoc] using IsEpList.snoc_pair hr' hb
        · simp only [hlt, ↓reduceIte, beq_iff_eq, heq, Bool.false_eq_true, iff_false]
          intro hEp
          generalize hL : r.reverse ++ [c] = L at hEp
          cases hEp with
          | nil => exact absurd hL (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c []))
          | snoc_single _ hc =>
            have hlast := congrArg List.getLast? hL
            simp at hlast
            omega
          | snoc_pair _ _ =>
            have hlast := congrArg List.getLast? hL
            simp at hlast
            omega

theorem isEpList_iff_bool {g h : ℕ} {l : List ℕ} :
    IsEpList g h l ↔ isEpListBool g h l = true := by
  have := isEpListRev_iff_isEpList_aux g h l.reverse.length l.reverse le_rfl
  simpa [isEpListBool, List.reverse_reverse] using this

instance instDecidableIsEpList (g h : ℕ) (l : List ℕ) : Decidable (IsEpList g h l) :=
  decidable_of_iff (isEpListBool g h l = true) isEpList_iff_bool.symm

/-- Predicate on finite lists `l` representing elements of `E = Ep ∪ Em`. -/
def IsEList (g h : ℕ) (l : List ℕ) : Prop :=
  IsEpList g h l ∨ ∃ l', l = g :: l' ∧ IsEpList g h l'

/-- Unfolding equation for `IsEList`. -/
theorem isEList_def (g h : ℕ) (l : List ℕ) :
    IsEList g h l ↔ IsEpList g h l ∨ ∃ l', l = g :: l' ∧ IsEpList g h l' :=
  Iff.rfl

/-- The positive standard rule collection `Ep` consisting of concatenations of semi-proper
blocks. -/
def Ep (g h : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε | 0 < g ∧ 0 < h ∧ IsEpList g h (toList ε)}

/-- Unfolding equation for `Ep`. -/
theorem mem_ep_def {g h : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ Ep g h ↔ 0 < g ∧ 0 < h ∧ IsEpList g h (toList ε) :=
  Iff.rfl

/-- The leading-`g` standard rule collection `Em` of tuples `(g, ε₂, ...)` with
`(ε₂, ...) ∈ Ep`. -/
def Em (g h : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε | 0 < g ∧ 0 < h ∧ ε 0 = g ∧ shiftLeft ε ∈ Ep g h}

/-- Unfolding equation for `Em`. -/
theorem mem_em_def {g h : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ Em g h ↔ 0 < g ∧ 0 < h ∧ ε 0 = g ∧ shiftLeft ε ∈ Ep g h :=
  Iff.rfl

/-- The standard rule of expansions `E = Ep ∪ Em`. -/
def E (g h : ℕ) : Set (ℕ →₀ ℕ) :=
  Ep g h ∪ Em g h

/-- Unfolding equation for `E`. -/
theorem mem_e_iff {g h : ℕ} {ε : ℕ →₀ ℕ} : ε ∈ E g h ↔ ε ∈ Ep g h ∨ ε ∈ Em g h :=
  Iff.rfl

/-- The subcollection `Eo = {ε ∈ E | ε 0 = 0}`. -/
def Eo (g h : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε ∈ E g h | ε 0 = 0}

@[simp]
theorem mem_eo_iff {g h : ℕ} {ε : ℕ →₀ ℕ} : ε ∈ Eo g h ↔ ε ∈ E g h ∧ ε 0 = 0 :=
  Iff.rfl

/-- The subcollection `Ebar = {(ε 0) | ε ∈ E}` of single-entry tuples at index `0`. -/
def Ebar (g h : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε | ∃ δ ∈ E g h, ε = Finsupp.single 0 (δ 0)}

/-- Unfolding equation for `Ebar`. -/
theorem mem_ebar_iff {g h : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ Ebar g h ↔ ∃ δ ∈ E g h, ε = Finsupp.single 0 (δ 0) :=
  Iff.rfl

/-- Base `B = 1 + max g (h - 1)` dominating all entries of tuples in `E g h`. -/
def baseBound (g h : ℕ) : ℕ :=
  1 + max g (h - 1)

/-- Unfolding equation for `baseBound`. -/
theorem baseBound_def (g h : ℕ) : baseBound g h = 1 + max g (h - 1) := by
  rfl

/-- The collection `NNB B = {ε : ℕ →₀ ℕ | ∀ k, ε k < B}` of base-`B` tuples. -/
def NNB (B : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε | ∀ k, ε k < B}

@[simp]
theorem mem_nnb_iff {B : ℕ} {ε : ℕ →₀ ℕ} : ε ∈ NNB B ↔ ∀ k, ε k < B :=
  Iff.rfl

/-- The head single-entry tuple `\bar ε = single 0 (ε 0)`. -/
noncomputable def headTuple (ε : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.single 0 (ε 0)

/-- Unfolding equation for `headTuple`. -/
theorem headTuple_def (ε : ℕ →₀ ℕ) : headTuple ε = Finsupp.single 0 (ε 0) := by
  rfl

/-- The tail tuple `ε^\circ` with `ε^\circ 0 = 0` and `ε^\circ (k + 1) = ε (k + 1)`. -/
noncomputable def tailTuple (ε : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  prependList [0] (shiftLeft ε)

/-- Unfolding equation for `tailTuple`. -/
theorem tailTuple_def (ε : ℕ →₀ ℕ) : tailTuple ε = prependList [0] (shiftLeft ε) := by
  rfl

@[simp]
theorem tailTuple_zero_apply (ε : ℕ →₀ ℕ) : tailTuple ε 0 = 0 := by
  simp [tailTuple]

@[simp]
theorem tailTuple_succ_apply (ε : ℕ →₀ ℕ) (k : ℕ) : tailTuple ε (k + 1) = ε (k + 1) := by
  simp [tailTuple]

theorem headTuple_add_tailTuple (ε : ℕ →₀ ℕ) : headTuple ε + tailTuple ε = ε := by
  ext k
  cases k with
  | zero => simp [headTuple]
  | succ k => simp [headTuple]

/-! ### Recurrence sequences, `HSeq`, and fundamental / unique expansion predicates -/

/-- The second-order linear recurrence `G (k + 2) = g * G (k + 1) + h * G k` on `ℕ → ℕ`,
tied to `LinearRecurrence.orderTwo (g : ℤ) (-(h : ℤ))`. -/
def IsRecurrenceSeq (g h : ℕ) (G : ℕ → ℕ) : Prop :=
  (LinearRecurrence.orderTwo (g : ℤ) (-(h : ℤ))).IsSolution (fun k ↦ (G k : ℤ))

@[simp]
theorem isRecurrenceSeq_iff {g h : ℕ} {G : ℕ → ℕ} :
    IsRecurrenceSeq g h G ↔ ∀ k, G (k + 2) = g * G (k + 1) + h * G k := by
  rw [IsRecurrenceSeq, LinearRecurrence.isSolution_orderTwo_iff]
  constructor
  · intro hk k
    have hzk := hk k
    zify
    linarith
  · intro hk k
    have hnk := hk k
    zify at hnk
    linarith

/-- The class `H` of positive integer sequences `G` solving `G_{k+2} = g G_{k+1} + h G_k` with
distinct coprime initial values `(G 0, G 1)`. -/
def InHClass (g h : ℕ) (G : ℕ → ℕ) : Prop :=
  (∀ k, 0 < G k) ∧ IsRecurrenceSeq g h G ∧ G 0 ≠ G 1 ∧ Nat.Coprime (G 0) (G 1)

/-- Unfolding equation for `InHClass`. -/
theorem inHClass_def {g h : ℕ} {G : ℕ → ℕ} :
    InHClass g h G ↔
      (∀ k, 0 < G k) ∧ IsRecurrenceSeq g h G ∧ G 0 ≠ G 1 ∧ Nat.Coprime (G 0) (G 1) :=
  Iff.rfl

/-- Two-step recursive builder for second-order sequences `u (k + 2) = g * u (k + 1) + h * u k`. -/
def recSeq (g h a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | n + 2 => g * recSeq g h a b (n + 1) + h * recSeq g h a b n

@[simp]
theorem recSeq_zero (g h a b : ℕ) : recSeq g h a b 0 = a := by
  rfl

@[simp]
theorem recSeq_one (g h a b : ℕ) : recSeq g h a b 1 = b := by
  rfl

@[simp]
theorem recSeq_add_two (g h a b n : ℕ) :
    recSeq g h a b (n + 2) = g * recSeq g h a b (n + 1) + h * recSeq g h a b n := by
  rfl

theorem isRecurrenceSeq_recSeq (g h a b : ℕ) : IsRecurrenceSeq g h (recSeq g h a b) :=
  isRecurrenceSeq_iff.mpr (recSeq_add_two g h a b)

/-- The canonical increasing fundamental sequence `H` with `(H 0, H 1) = (1, g + 1)`. -/
def HSeq (g h : ℕ) : ℕ → ℕ :=
  recSeq g h 1 (g + 1)

/-- Unfolding equation for `HSeq`. -/
theorem HSeq_def (g h : ℕ) : HSeq g h = recSeq g h 1 (g + 1) := by
  rfl

@[simp]
theorem HSeq_zero (g h : ℕ) : HSeq g h 0 = 1 := by
  rfl

@[simp]
theorem HSeq_one (g h : ℕ) : HSeq g h 1 = g + 1 := by
  rfl

theorem HSeq_add_two (g h n : ℕ) :
    HSeq g h (n + 2) = g * HSeq g h (n + 1) + h * HSeq g h n := by
  rfl

theorem inHClass_HSeq {g h : ℕ} (hg : 0 < g) : InHClass g h (HSeq g h) := by
  refine ⟨fun k ↦ ?_, isRecurrenceSeq_recSeq g h 1 (g + 1), ?_, by simp⟩
  · induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n _ ih1 =>
      rw [HSeq_add_two]
      exact Nat.add_pos_left (Nat.mul_pos hg ih1) _
  · rw [HSeq_zero, HSeq_one]
    omega

/-- `G` has the unique expansion property under `E g h` when `evalSeq G` is injective on
`E g h`. -/
def HasUniqueExpansion (g h : ℕ) (G : ℕ → ℕ) : Prop :=
  Set.InjOn (evalSeq G) (E g h)

/-- Unfolding equation for `HasUniqueExpansion`. -/
theorem hasUniqueExpansion_def {g h : ℕ} {G : ℕ → ℕ} :
    HasUniqueExpansion g h G ↔ Set.InjOn (evalSeq G) (E g h) :=
  Iff.rfl

/-- `G` is a fundamental sequence for `E g h` when `evalSeq G` maps `E g h` bijectively onto
`ℕ`. -/
def IsFundamentalSeq (g h : ℕ) (G : ℕ → ℕ) : Prop :=
  Set.BijOn (evalSeq G) (E g h) Set.univ

/-- Unfolding equation for `IsFundamentalSeq`. -/
theorem isFundamentalSeq_def {g h : ℕ} {G : ℕ → ℕ} :
    IsFundamentalSeq g h G ↔ Set.BijOn (evalSeq G) (E g h) Set.univ :=
  Iff.rfl

/-! ### Expandable sets, counting sets, and equivalence classes -/

/-- The set `R_G` of positive integers having an `E`-expansion by `G`. -/
def RSet (g h : ℕ) (G : ℕ → ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ ε ∈ E g h, evalSeq G ε = n}

@[simp]
theorem mem_rSet_iff {g h : ℕ} {G : ℕ → ℕ} {n : ℕ} :
    n ∈ RSet g h G ↔ 0 < n ∧ ∃ ε ∈ E g h, evalSeq G ε = n :=
  Iff.rfl

/-- The count `#R_G(X)` of positive integers `≤ X` in `R_G`. -/
noncomputable def rCard (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : ℕ :=
  (RSet g h G ∩ Set.Iic X).ncard

/-- Unfolding equation for `rCard`. -/
theorem rCard_def (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) :
    rCard g h G X = (RSet g h G ∩ Set.Iic X).ncard := by
  rfl

/-- `S(X) = {ε ∈ E | ε · G ≤ X}`. -/
def SSet (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε ∈ E g h | evalSeq G ε ≤ X}

@[simp]
theorem mem_sSet_iff {g h : ℕ} {G : ℕ → ℕ} {X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ SSet g h G X ↔ ε ∈ E g h ∧ evalSeq G ε ≤ X :=
  Iff.rfl

/-- `T(X) = {ε ∈ E | ε · H ≤ X}`. -/
def TSet (g h : ℕ) (X : ℕ) : Set (ℕ →₀ ℕ) :=
  SSet g h (HSeq g h) X

@[simp]
theorem mem_tSet_iff {g h X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ TSet g h X ↔ ε ∈ E g h ∧ evalSeq (HSeq g h) ε ≤ X :=
  Iff.rfl

/-- `T_p(X) = {ε ∈ T(X) | ε ∈ Ep}`. -/
def TpSet (g h : ℕ) (X : ℕ) : Set (ℕ →₀ ℕ) :=
  TSet g h X ∩ Ep g h

@[simp]
theorem mem_tpSet_iff {g h X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ TpSet g h X ↔ ε ∈ E g h ∧ evalSeq (HSeq g h) ε ≤ X ∧ ε ∈ Ep g h :=
  ⟨fun ⟨hT, hEp⟩ ↦ ⟨hT.1, hT.2, hEp⟩, fun ⟨hE, hle, hEp⟩ ↦ ⟨⟨hE, hle⟩, hEp⟩⟩

/-- `T_m(X) = {ε ∈ T(X) | ε ∈ Em}`. -/
def TmSet (g h : ℕ) (X : ℕ) : Set (ℕ →₀ ℕ) :=
  TSet g h X ∩ Em g h

@[simp]
theorem mem_tmSet_iff {g h X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ TmSet g h X ↔ ε ∈ E g h ∧ evalSeq (HSeq g h) ε ≤ X ∧ ε ∈ Em g h :=
  ⟨fun ⟨hT, hEm⟩ ↦ ⟨hT.1, hT.2, hEm⟩, fun ⟨hE, hle, hEm⟩ ↦ ⟨⟨hE, hle⟩, hEm⟩⟩

/-- `S_p(X) = {ε ∈ S(X) | ε ∈ Ep}`. -/
def SpSet (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : Set (ℕ →₀ ℕ) :=
  SSet g h G X ∩ Ep g h

@[simp]
theorem mem_spSet_iff {g h : ℕ} {G : ℕ → ℕ} {X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ SpSet g h G X ↔ ε ∈ E g h ∧ evalSeq G ε ≤ X ∧ ε ∈ Ep g h :=
  ⟨fun ⟨hS, hEp⟩ ↦ ⟨hS.1, hS.2, hEp⟩, fun ⟨hE, hle, hEp⟩ ↦ ⟨⟨hE, hle⟩, hEp⟩⟩

/-- `S_m(X) = {ε ∈ S(X) | ε ∈ Em}`. -/
def SmSet (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : Set (ℕ →₀ ℕ) :=
  SSet g h G X ∩ Em g h

@[simp]
theorem mem_smSet_iff {g h : ℕ} {G : ℕ → ℕ} {X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ SmSet g h G X ↔ ε ∈ E g h ∧ evalSeq G ε ≤ X ∧ ε ∈ Em g h :=
  ⟨fun ⟨hS, hEm⟩ ↦ ⟨hS.1, hS.2, hEm⟩, fun ⟨hE, hle, hEm⟩ ↦ ⟨⟨hE, hle⟩, hEm⟩⟩

/-- `S_p^m(X)` (with 0-based `k = m - 1` leading zeros) consisting of tuples in `S_p(X)` with `k`
leading zeros followed by a suffix in `Ep`. -/
def SpShiftSet (g h : ℕ) (G : ℕ → ℕ) (k X : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε ∈ SpSet g h G X | ∃ w ∈ Ep g h, ε = prependList (List.replicate k 0) w}

@[simp]
theorem mem_spShiftSet_iff {g h : ℕ} {G : ℕ → ℕ} {k X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ SpShiftSet g h G k X ↔
      ε ∈ SpSet g h G X ∧ ∃ w ∈ Ep g h, ε = prependList (List.replicate k 0) w :=
  Iff.rfl

/-- `S(v : X) = {ε = (v : w) | w ∈ Ep, ε · G ≤ X}` for a finite prefix `v : List ℕ`. -/
def SVSet (g h : ℕ) (G : ℕ → ℕ) (v : List ℕ) (X : ℕ) : Set (ℕ →₀ ℕ) :=
  {ε ∈ E g h | evalSeq G ε ≤ X ∧ ∃ w ∈ Ep g h, ε = prependList v w}

@[simp]
theorem mem_svSet_iff {g h : ℕ} {G : ℕ → ℕ} {v : List ℕ} {X : ℕ} {ε : ℕ →₀ ℕ} :
    ε ∈ SVSet g h G v X ↔
      ε ∈ E g h ∧ evalSeq G ε ≤ X ∧ ∃ w ∈ Ep g h, ε = prependList v w :=
  Iff.rfl

/-- Equivalence class `⟦ε⟧ = {δ ∈ E | δ · G = ε · G}` inside `E`. -/
def equivClass (g h : ℕ) (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) : Set (ℕ →₀ ℕ) :=
  {δ ∈ E g h | evalSeq G δ = evalSeq G ε}

@[simp]
theorem mem_equivClass_iff {g h : ℕ} {G : ℕ → ℕ} {ε δ : ℕ →₀ ℕ} :
    δ ∈ equivClass g h G ε ↔ δ ∈ E g h ∧ evalSeq G δ = evalSeq G ε :=
  Iff.rfl

/-- Cardinality `#S(X)`. -/
noncomputable def sCard (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : ℕ :=
  (SSet g h G X).ncard

/-- Unfolding equation for `sCard`. -/
theorem sCard_def (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) :
    sCard g h G X = (SSet g h G X).ncard := by
  rfl

/-- Cardinality `#T(X)`. -/
noncomputable def tCard (g h : ℕ) (X : ℕ) : ℕ :=
  (TSet g h X).ncard

/-- Unfolding equation for `tCard`. -/
theorem tCard_def (g h : ℕ) (X : ℕ) :
    tCard g h X = (TSet g h X).ncard := by
  rfl

/-- Cardinality `#T_p(X)`. -/
noncomputable def tpCard (g h : ℕ) (X : ℕ) : ℕ :=
  (TpSet g h X).ncard

/-- Unfolding equation for `tpCard`. -/
theorem tpCard_def (g h : ℕ) (X : ℕ) :
    tpCard g h X = (TpSet g h X).ncard := by
  rfl

/-- Cardinality `#S_p(X)`. -/
noncomputable def spCard (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) : ℕ :=
  (SpSet g h G X).ncard

/-- Unfolding equation for `spCard`. -/
theorem spCard_def (g h : ℕ) (G : ℕ → ℕ) (X : ℕ) :
    spCard g h G X = (SpSet g h G X).ncard := by
  rfl

/-- Cardinality `#S_p^{k+1}(X)`. -/
noncomputable def spShiftCard (g h : ℕ) (G : ℕ → ℕ) (k X : ℕ) : ℕ :=
  (SpShiftSet g h G k X).ncard

/-- Unfolding equation for `spShiftCard`. -/
theorem spShiftCard_def (g h : ℕ) (G : ℕ → ℕ) (k X : ℕ) :
    spShiftCard g h G k X = (SpShiftSet g h G k X).ncard := by
  rfl

/-- Cardinality `#S(v : X)`. -/
noncomputable def svCard (g h : ℕ) (G : ℕ → ℕ) (v : List ℕ) (X : ℕ) : ℕ :=
  (SVSet g h G v X).ncard

/-- Unfolding equation for `svCard`. -/
theorem svCard_def (g h : ℕ) (G : ℕ → ℕ) (v : List ℕ) (X : ℕ) :
    svCard g h G v X = (SVSet g h G v X).ncard := by
  rfl

/-! ### Characteristic roots and asymptotic constants -/

/-- The positive root `α = (g + √(g^2 + 4h)) / 2 > 1` of `x^2 - gx - h`. -/
noncomputable def charRootAlpha (g h : ℕ) : ℝ :=
  ((g : ℝ) + Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ))) / 2

/-- Unfolding equation for `charRootAlpha`. -/
theorem charRootAlpha_def (g h : ℕ) :
    charRootAlpha g h = ((g : ℝ) + Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ))) / 2 := by
  rfl

/-- The conjugate root `β = (g - √(g^2 + 4h)) / 2 < 0` of `x^2 - gx - h`. -/
noncomputable def charRootBeta (g h : ℕ) : ℝ :=
  ((g : ℝ) - Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ))) / 2

/-- Unfolding equation for `charRootBeta`. -/
theorem charRootBeta_def (g h : ℕ) :
    charRootBeta g h = ((g : ℝ) - Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ))) / 2 := by
  rfl

/-- Reciprocal `ω = 1 / α` of the characteristic root `α`. -/
noncomputable def omegaConst (g h : ℕ) : ℝ :=
  1 / charRootAlpha g h

/-- Unfolding equation for `omegaConst`. -/
theorem omegaConst_def (g h : ℕ) : omegaConst g h = 1 / charRootAlpha g h := by
  rfl

/-- Absolute value `β₀ = |β|` of the conjugate root `β`. -/
noncomputable def betaAbs (g h : ℕ) : ℝ :=
  |charRootBeta g h|

/-- Unfolding equation for `betaAbs`. -/
theorem betaAbs_def (g h : ℕ) : betaAbs g h = |charRootBeta g h| := by
  rfl

/-- Binet leading coefficient `a₀ = ((g + 1)α + h) / (α^2 (α - β))` of `H`. -/
noncomputable def a0Const (g h : ℕ) : ℝ :=
  (((g + 1 : ℝ) * charRootAlpha g h + (h : ℝ)) /
    (charRootAlpha g h ^ 2 * (charRootAlpha g h - charRootBeta g h)))

/-- Unfolding equation for `a0Const`. -/
theorem a0Const_def (g h : ℕ) :
    a0Const g h = ((g + 1 : ℝ) * charRootAlpha g h + (h : ℝ)) /
      (charRootAlpha g h ^ 2 * (charRootAlpha g h - charRootBeta g h)) := by
  rfl

/-- Binet conjugate coefficient `b₀ = -((g + 1)β + h) / (β^2 (α - β))` of `H`. -/
noncomputable def b0Const (g h : ℕ) : ℝ :=
  -(((g + 1 : ℝ) * charRootBeta g h + (h : ℝ)) /
    (charRootBeta g h ^ 2 * (charRootAlpha g h - charRootBeta g h)))

/-- Unfolding equation for `b0Const`. -/
theorem b0Const_def (g h : ℕ) :
    b0Const g h = -(((g + 1 : ℝ) * charRootBeta g h + (h : ℝ)) /
      (charRootBeta g h ^ 2 * (charRootAlpha g h - charRootBeta g h))) := by
  rfl

/-- Binet leading coefficient `a₁ = (G_2 α + h G_1) / (α^2 (α - β))` of `G`. -/
noncomputable def a1Const (g h : ℕ) (G : ℕ → ℕ) : ℝ :=
  ((G 1 : ℝ) * charRootAlpha g h + (h : ℝ) * (G 0 : ℝ)) /
    (charRootAlpha g h ^ 2 * (charRootAlpha g h - charRootBeta g h))

/-- Unfolding equation for `a1Const`. -/
theorem a1Const_def (g h : ℕ) (G : ℕ → ℕ) :
    a1Const g h G = ((G 1 : ℝ) * charRootAlpha g h + (h : ℝ) * (G 0 : ℝ)) /
      (charRootAlpha g h ^ 2 * (charRootAlpha g h - charRootBeta g h)) := by
  rfl

/-- Binet conjugate coefficient `b₁ = -(G_2 β + h G_1) / (β^2 (α - β))` of `G`. -/
noncomputable def b1Const (g h : ℕ) (G : ℕ → ℕ) : ℝ :=
  -((G 1 : ℝ) * charRootBeta g h + (h : ℝ) * (G 0 : ℝ)) /
    (charRootBeta g h ^ 2 * (charRootAlpha g h - charRootBeta g h))

/-- Unfolding equation for `b1Const`. -/
theorem b1Const_def (g h : ℕ) (G : ℕ → ℕ) :
    b1Const g h G = -((G 1 : ℝ) * charRootBeta g h + (h : ℝ) * (G 0 : ℝ)) /
      (charRootBeta g h ^ 2 * (charRootAlpha g h - charRootBeta g h)) := by
  rfl

/-- Density ratio `r = ((g + 1)α + h) / (G_2 α + h G_1)` (`0`-based `(G 0, G 1) = (G₁, G₂)`). -/
noncomputable def rConst (g h : ℕ) (G : ℕ → ℕ) : ℝ :=
  ((g + 1 : ℝ) * charRootAlpha g h + (h : ℝ)) /
    ((G 1 : ℝ) * charRootAlpha g h + (h : ℝ) * (G 0 : ℝ))

/-- Unfolding equation for `rConst`. -/
theorem rConst_def (g h : ℕ) (G : ℕ → ℕ) :
    rConst g h G = ((g + 1 : ℝ) * charRootAlpha g h + (h : ℝ)) /
      ((G 1 : ℝ) * charRootAlpha g h + (h : ℝ) * (G 0 : ℝ)) := by
  rfl

/-- Constant `v = 1 / (1 + ω)` appearing in the counting asymptotic of `Ep`. -/
noncomputable def vConst (g h : ℕ) : ℝ :=
  1 / (1 + omegaConst g h)

/-- Unfolding equation for `vConst`. -/
theorem vConst_def (g h : ℕ) : vConst g h = 1 / (1 + omegaConst g h) := by
  rfl

/-- Error exponent `γ = log_α β₀` for the regime `β₀ > 1`. -/
noncomputable def gammaConst (g h : ℕ) : ℝ :=
  Real.logb (charRootAlpha g h) (betaAbs g h)

/-- Unfolding equation for `gammaConst`. -/
theorem gammaConst_def (g h : ℕ) :
    gammaConst g h = Real.logb (charRootAlpha g h) (betaAbs g h) := by
  rfl

/-- Error term `E(X)`: `1` for `β₀ < 1`, `ln X` for `β₀ = 1`, and `X^γ` for `β₀ > 1`. -/
noncomputable def errTerm (g h X : ℕ) : ℝ :=
  if betaAbs g h < 1 then 1
  else if betaAbs g h = 1 then Real.log (X : ℝ)
  else (X : ℝ) ^ gammaConst g h

/-- Unfolding equation for `errTerm`. -/
theorem errTerm_def (g h X : ℕ) :
    errTerm g h X =
      if betaAbs g h < 1 then 1
      else if betaAbs g h = 1 then Real.log (X : ℝ)
      else (X : ℝ) ^ gammaConst g h := by
  rfl

/-- Upper bound constant `ℓ₀ = g (G₂ + G₁) / (g G₂ + h G₁)` in the regime `g ≥ h`. -/
noncomputable def ellZero (g h : ℕ) (G : ℕ → ℕ) : ℝ :=
  (g : ℝ) * ((G 1 : ℝ) + (G 0 : ℝ)) / ((g : ℝ) * (G 1 : ℝ) + (h : ℝ) * (G 0 : ℝ))

/-- Unfolding equation for `ellZero`. -/
theorem ellZero_def (g h : ℕ) (G : ℕ → ℕ) :
    ellZero g h G =
      (g : ℝ) * ((G 1 : ℝ) + (G 0 : ℝ)) / ((g : ℝ) * (G 1 : ℝ) + (h : ℝ) * (G 0 : ℝ)) := by
  rfl

/-- Asymptotic limiting ratio `p = (r / (1 + ω)) (1 + ω - ∑_{k=1}^5 c_k ω^k)`. -/
noncomputable def pConst (g h : ℕ) (G : ℕ → ℕ) (c : Fin 5 → ℕ) : ℝ :=
  (rConst g h G / (1 + omegaConst g h)) *
    (1 + omegaConst g h - ∑ k : Fin 5, (c k : ℝ) * omegaConst g h ^ (k.val + 1))

/-- Unfolding equation for `pConst`. -/
theorem pConst_def (g h : ℕ) (G : ℕ → ℕ) (c : Fin 5 → ℕ) :
    pConst g h G c =
      (rConst g h G / (1 + omegaConst g h)) *
        (1 + omegaConst g h - ∑ k : Fin 5, (c k : ℝ) * omegaConst g h ^ (k.val + 1)) := by
  rfl

/-! ### Ambient base-`B` bounds -/

private theorem mem_isEpList_lt_baseBound {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {l : List ℕ} (hl : IsEpList g h l) : ∀ x ∈ l, x < baseBound g h := by
  induction hl with
  | nil => simp
  | snoc_single _ hc ih =>
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · rw [baseBound_def]
      omega
  | snoc_pair _ hc ih =>
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact ih x hx
    · rw [baseBound_def]
      omega
    · rw [baseBound_def]
      omega

theorem toList_injective : Function.Injective toList := by
  intro ε δ h
  simpa using congrArg ofList h

theorem mem_ep_mem_nnb {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ Ep g h) :
    ε ∈ NNB (baseBound g h) := by
  rcases hε with ⟨hg, hh, hEp⟩
  rw [mem_nnb_iff]
  intro k
  by_cases hk : k < ord ε
  · have hmem : ε k ∈ toList ε := by
      rw [toList_def, List.mem_ofFn]
      exact ⟨⟨k, hk⟩, rfl⟩
    exact mem_isEpList_lt_baseBound hg hh hEp (ε k) hmem
  · rw [eq_zero_of_ord_le (Nat.le_of_not_lt hk), baseBound_def]
    omega

theorem mem_e_mem_nnb {g h : ℕ} {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    ε ∈ NNB (baseBound g h) := by
  rcases hε with hEp | ⟨hg, hh, h0, hsh⟩
  · exact mem_ep_mem_nnb hEp
  · rw [mem_nnb_iff]
    intro k
    cases k with
    | zero =>
      rw [h0, baseBound_def]
      omega
    | succ k =>
      simpa using mem_ep_mem_nnb hsh k

end Papers.arxiv_2609_06795
