module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alphabet, Inductive Words $H_n, \tilde{H}_n$, and Coordinate Pattern $F_i$

This module formalizes the first part of Section 6.1 of Lei Jin and Yixiao Qiao, *Topological
entropy, mean dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`), under standard Lean
axioms: the compact alphabet $I = [0, 1] \cup \{-1\} \subseteq \mathbb{R}$, the full
shift space $\mathcal{I} = I^\mathbb{Z}$, the set-valued letters $\{\{-1\}, [0, 1]\}$, the
inductive words $H_{k+1}, \tilde{H}_{k+1}$, their `false`-run and $[0, 1]$-count invariants, and
the symmetric two-sided coordinate pattern $(F_i)_{i \in \mathbb{Z}}$ (`letterAt`) with its
uniform `false`-run property (`exists_false_run_letterAt`). The string $E$, base subshift
$(B, \sigma)$, punctured and compactified special flows $(A_\star^\gamma, \xi^\gamma)$ and
$(A^\gamma, \xi^\gamma)$, and mean-dimension lower bound from Sections 6.1b–6.2 follow in
companion module(s).

## Main declarations

- `Papers.«arxiv-2602.22643».alphabetSet`, `Papers.«arxiv-2602.22643».Alphabet`,
  `Papers.«arxiv-2602.22643».negOneLetter`, `Papers.«arxiv-2602.22643».ofUnitInterval`,
  `Papers.«arxiv-2602.22643».isometry_ofUnitInterval`,
  `Papers.«arxiv-2602.22643».isOpen_singleton_negOneLetter`,
  `Papers.«arxiv-2602.22643».FullShiftSpace`:
  the compact metrizable alphabet $I = [0, 1] \cup \{-1\} \subseteq \mathbb{R}$, its canonical
  elements and topology, and the full shift space $\mathcal{I} = I^\mathbb{Z}$.
- `Papers.«arxiv-2602.22643».letterSet`, `Papers.«arxiv-2602.22643».HasFalseRunAt`,
  `Papers.«arxiv-2602.22643».HasFalseRun`, `Papers.«arxiv-2602.22643».chooseFlipIdx`,
  `Papers.«arxiv-2602.22643».wordH`, `Papers.«arxiv-2602.22643».wordHTilde`,
  `Papers.«arxiv-2602.22643».SubwordFalseLe`, `Papers.«arxiv-2602.22643».NoAdjTrue`:
  the set-valued letters $\{\{-1\}, [0, 1]\}$ encoded over `Bool`, the inductive words $H_{k+1}$
  and $\tilde{H}_{k+1}$ ($0$-indexed by $k \in \mathbb{N}$), and the auxiliary flip/run
  predicates.
- `Papers.«arxiv-2602.22643».length_wordH`,
  `Papers.«arxiv-2602.22643».wordH_endpoints_and_noAdjTrue`,
  `Papers.«arxiv-2602.22643».wordH_flip_and_hasFalseRun`,
  `Papers.«arxiv-2602.22643».hasFalseRun_wordH`,
  `Papers.«arxiv-2602.22643».count_true_wordHTilde`,
  `Papers.«arxiv-2602.22643».count_true_wordH`,
  `Papers.«arxiv-2602.22643».wordH_getElem?_eq_of_le`:
  exact word length $2 \cdot 3^k$, endpoint and no-adjacent-`[0, 1]` invariants, existence of
  $(2k + 1)$ consecutive `-1` entries, $[0, 1]$-entry counts $(3^k + 1) / 2$, and prefix
  stability of $H_{k+1}$.
- `Papers.«arxiv-2602.22643».letterAtPos`, `Papers.«arxiv-2602.22643».letterAtPos_succ_eq_wordH`,
  `Papers.«arxiv-2602.22643».letterAtPos_aligned_false`, `Papers.«arxiv-2602.22643».letterAt`,
  `Papers.«arxiv-2602.22643».exists_false_run_aligned_pos`,
  `Papers.«arxiv-2602.22643».exists_false_run_letterAt`:
  the one-sided and symmetric two-sided coordinate patterns $(F_i)_{i \in \mathbb{Z}}$,
  block-wise dominance by $H_{k+1}$, and the uniform $(-1)$-run property across arbitrary
  intervals $[j, j + 4 \cdot 3^n]$.

## Source correspondence

Corresponds to the first part of Section 6.1 (alphabet $I$, words $H_n, \tilde{H}_n$, and
coordinate pattern $(F_i)_{i \in \mathbb{Z}}$) of `arXiv:2602.22643v1`; the remainder of
Section 6.1 and Section 6.2 follow in companion module(s).

-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2602_22643

/-! ### 1. Alphabet $I = [0, 1] \cup \{-1\}$ and Full Shift $(\mathcal{I}, \sigma)$ -/

/-- The Euclidean alphabet subset $I = [0, 1] \cup \{-1\} \subseteq \mathbb{R}$. -/
def alphabetSet : Set ℝ :=
  Set.Icc 0 1 ∪ {-1}

/-- Definitional formula for `alphabetSet`. -/
theorem alphabetSet_def : alphabetSet = Set.Icc 0 1 ∪ {-1} := rfl

/-- Membership characterization for `alphabetSet`. -/
@[simp, grind =]
theorem mem_alphabetSet_iff {r : ℝ} :
    r ∈ alphabetSet ↔ r ∈ Set.Icc (0 : ℝ) 1 ∨ r = -1 := Iff.rfl

/-- `alphabetSet` is compact in $\mathbb{R}$. -/
theorem isCompact_alphabetSet : IsCompact alphabetSet :=
  isCompact_Icc.union isCompact_singleton

/-- `alphabetSet` is closed in $\mathbb{R}$. -/
theorem isClosed_alphabetSet : IsClosed alphabetSet :=
  isCompact_alphabetSet.isClosed

/-- The compact metrizable alphabet $I = [0, 1] \cup \{-1\}$ with the Euclidean metric inherited
from $\mathbb{R}$. -/
abbrev Alphabet : Type := ↥alphabetSet

instance instCompactSpaceAlphabet : CompactSpace Alphabet :=
  isCompact_iff_compactSpace.mp isCompact_alphabetSet

/-- The isolated letter $-1 \in I$. -/
def negOneLetter : Alphabet := ⟨-1, Or.inr rfl⟩

/-- Real coordinate of `negOneLetter`. -/
@[simp, grind =]
theorem coe_negOneLetter : (negOneLetter : ℝ) = -1 := rfl

/-- Canonical isometric inclusion $[0, 1] \hookrightarrow I$. -/
def ofUnitInterval (u : unitInterval) : Alphabet :=
  ⟨u.1, Or.inl u.2⟩

/-- Real coordinate of `ofUnitInterval u`. -/
@[simp, grind =]
theorem coe_ofUnitInterval (u : unitInterval) : (ofUnitInterval u : ℝ) = u.1 := rfl

/-- `ofUnitInterval` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofUnitInterval : Continuous ofUnitInterval :=
  continuous_subtype_val.subtype_mk _

/-- `ofUnitInterval` is an isometry for the Euclidean metrics on $[0, 1]$ and $I$. -/
theorem isometry_ofUnitInterval : Isometry ofUnitInterval :=
  fun _ _ ↦ rfl

/-- `ofUnitInterval` is injective. -/
theorem injective_ofUnitInterval : Injective ofUnitInterval :=
  isometry_ofUnitInterval.injective

instance instNontrivialAlphabet : Nontrivial Alphabet :=
  ⟨negOneLetter, ofUnitInterval 0, fun h ↦ by
    have hval := congrArg Subtype.val h
    norm_num [coe_negOneLetter, coe_ofUnitInterval] at hval⟩

/-- Every element of `Alphabet` is either equal to `negOneLetter` or has nonnegative real
coordinate (`a.1 ∈ [0, 1]`). -/
theorem eq_negOneLetter_or_nonneg (a : Alphabet) :
    a = negOneLetter ∨ (0 : ℝ) ≤ a.1 := by
  rcases a.2 with ⟨h0, _⟩ | hneg
  · exact Or.inr h0
  · exact Or.inl (Subtype.ext hneg)

/-- An alphabet letter has nonnegative coordinate if and only if it is not `negOneLetter`. -/
theorem nonneg_iff_ne_negOneLetter {a : Alphabet} :
    (0 : ℝ) ≤ a.1 ↔ a ≠ negOneLetter := by
  refine ⟨fun h0 heq ↦ ?_, fun hne ↦ ?_⟩
  · rw [heq, coe_negOneLetter] at h0
    linarith
  · exact (eq_negOneLetter_or_nonneg a).resolve_left hne

/-- The singleton `{negOneLetter}` is open in `Alphabet`. -/
theorem isOpen_singleton_negOneLetter : IsOpen ({negOneLetter} : Set Alphabet) := by
  have heq : ({negOneLetter} : Set Alphabet) = {a : Alphabet | a.1 < (0 : ℝ)} := by
    ext a
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by rw [h, coe_negOneLetter]; norm_num, fun hlt ↦ ?_⟩
    exact (eq_negOneLetter_or_nonneg a).resolve_right (not_le.mpr hlt)
  rw [heq]
  exact isOpen_lt continuous_subtype_val continuous_const

/-- The subset `Set.range ofUnitInterval` consists of the letters with `0 ≤ a.1`. -/
theorem range_ofUnitInterval_eq :
    Set.range ofUnitInterval = {a : Alphabet | (0 : ℝ) ≤ a.1} := by
  ext a
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2.1, fun h0 ↦ ?_⟩
  rcases a.2 with ha | hneg
  · exact ⟨⟨a.1, ha⟩, Subtype.ext rfl⟩
  · rw [Set.mem_singleton_iff] at hneg
    linarith

/-- The two-sided full shift space $\mathcal{I} = I^\mathbb{Z}$. -/
abbrev FullShiftSpace : Type := ℤ → Alphabet

/-! ### 2. Inductive Words $H_n, \tilde{H}_n$ and `false`-Run Invariants -/

/-- Set-valued letter interpretation on `Bool`: `false` represents $\{-1\}$ and `true` represents
$[0, 1] \subseteq I$. -/
def letterSet : Bool → Set Alphabet
  | false => {negOneLetter}
  | true => Set.range ofUnitInterval

/-- Definitional formula for `letterSet false`. -/
@[simp, grind =]
theorem letterSet_false : letterSet false = {negOneLetter} := rfl

/-- Definitional formula for `letterSet true`. -/
@[simp, grind =]
theorem letterSet_true : letterSet true = Set.range ofUnitInterval := rfl

/-- Membership characterization for `letterSet`. -/
theorem mem_letterSet_iff {b : Bool} {a : Alphabet} :
    a ∈ letterSet b ↔ (if b then (0 : ℝ) ≤ a.1 else a = negOneLetter) := by
  cases b
  · simp [letterSet]
  · simp [letterSet, range_ofUnitInterval_eq]

/-- Each `letterSet b` is closed in `Alphabet`. -/
theorem isClosed_letterSet (b : Bool) : IsClosed (letterSet b) := by
  cases b
  · exact isClosed_singleton
  · rw [letterSet_true, range_ofUnitInterval_eq]
    exact isClosed_le continuous_const continuous_subtype_val

/-- Each `letterSet b` is nonempty. -/
theorem letterSet_nonempty (b : Bool) : (letterSet b).Nonempty := by
  cases b
  · exact ⟨negOneLetter, rfl⟩
  · exact ⟨ofUnitInterval 0, ⟨0, rfl⟩⟩

/-- Executable `Bool` check for whether `w : List Bool` has `m` consecutive `false` entries
starting at `s`. -/
def hasFalseRunAtBool (w : List Bool) (m s : ℕ) : Bool :=
  decide (s + m ≤ w.length) && (List.range m).all fun j ↦ w[s + j]? == some false

/-- Executable `Bool` check for whether `w : List Bool` contains at least `m` consecutive `false`
entries. -/
def hasFalseRunBool (w : List Bool) (m : ℕ) : Bool :=
  (List.range (w.length + 1)).any fun s ↦ hasFalseRunAtBool w m s

/-- Predicate that `w : List Bool` contains `m` consecutive `false` entries starting at `s`. -/
def HasFalseRunAt (w : List Bool) (m s : ℕ) : Prop :=
  s + m ≤ w.length ∧ ∀ j < m, w[s + j]? = some false

/-- Predicate that `w : List Bool` contains at least `m` consecutive `false` entries. -/
def HasFalseRun (w : List Bool) (m : ℕ) : Prop :=
  ∃ s ≤ w.length, HasFalseRunAt w m s

private lemma hasFalseRunAtBool_eq_true_iff {w : List Bool} {m s : ℕ} :
    hasFalseRunAtBool w m s = true ↔ HasFalseRunAt w m s := by
  simp [hasFalseRunAtBool, HasFalseRunAt]

private lemma hasFalseRunBool_eq_true_iff {w : List Bool} {m : ℕ} :
    hasFalseRunBool w m = true ↔ HasFalseRun w m := by
  simp only [hasFalseRunBool, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    hasFalseRunAtBool_eq_true_iff, HasFalseRun]

/-- Given a word `w : List Bool` (representing $H_{k+1}$ of length $2 \cdot 3^k$), find a
$0$-based index `i < w.length` with `w[i]? = some true` such that `w.set i false` contains
`2 * k + 3` consecutive `false`s (falling back to `w.length - 1`, which handles `k = 0`). -/
def chooseFlipIdx (w : List Bool) (k : ℕ) : ℕ :=
  match (List.range w.length).find? (fun i ↦
      (w[i]? == some true) && hasFalseRunBool (w.set i false) (2 * k + 3)) with
  | some i => i
  | none => w.length - 1

/-- The $0$-indexed inductive word `wordH k` of length $2 \cdot 3^k$, corresponding to $H_{k+1}$
in the paper (`wordH 0 = [false, true]` for $H_1 = \{-1\} \times [0, 1]$). -/
def wordH : ℕ → List Bool
  | 0 => [false, true]
  | k + 1 =>
    let w := wordH k
    w ++ w.set (chooseFlipIdx w k) false ++ w

/-- The modified word `wordHTilde k` of length $2 \cdot 3^k$, corresponding to $\tilde{H}_{k+1}$
in the paper, obtained by replacing one `true` entry in `wordH k` with `false`. -/
def wordHTilde (k : ℕ) : List Bool :=
  (wordH k).set (chooseFlipIdx (wordH k) k) false

/-- Inductive step identity `wordH (k + 1) = wordH k ++ wordHTilde k ++ wordH k`. -/
theorem wordH_succ (k : ℕ) :
    wordH (k + 1) = wordH k ++ wordHTilde k ++ wordH k := rfl

/-- Base word `wordH 0 = [false, true]`. -/
@[simp, grind =]
theorem wordH_zero : wordH 0 = [false, true] := rfl

/-- Modified base word `wordHTilde 0 = [false, false]`. -/
@[simp, grind =]
theorem wordHTilde_zero : wordHTilde 0 = [false, false] := by decide

/-- Second word `wordH 1 = [false, true, false, false, false, true]`. -/
theorem wordH_one : wordH 1 = [false, true, false, false, false, true] := by decide

/-- Modified second word `wordHTilde 1 = [false, false, false, false, false, true]`. -/
theorem wordHTilde_one : wordHTilde 1 = [false, false, false, false, false, true] := by decide

/-- Length of `wordHTilde k` equals length of `wordH k`. -/
@[simp]
theorem length_wordHTilde (k : ℕ) : (wordHTilde k).length = (wordH k).length := by
  simp [wordHTilde]

/-- Exact length `(wordH k).length = 2 * 3 ^ k` (`|H_n| = 2 * 3 ^ (n - 1)` for `n = k + 1`). -/
@[simp]
theorem length_wordH (k : ℕ) : (wordH k).length = 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [wordH_succ, List.length_append, List.length_append, length_wordHTilde, ih]
    ring

/-- Every `wordH k` has length at least `2`. -/
theorem two_le_length_wordH (k : ℕ) : 2 ≤ (wordH k).length := by
  rw [length_wordH]
  have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  omega

/-- Pointwise dominance `w₂[i] = false → w₁[i] = false` on equal-length `Bool` words, meaning `w₁`
is obtained from `w₂` by flipping zero or more `true` entries to `false`. -/
def SubwordFalseLe (w₁ w₂ : List Bool) : Prop :=
  w₁.length = w₂.length ∧ ∀ i < w₁.length, w₂[i]? = some false → w₁[i]? = some false

private lemma subwordFalseLe_refl (w : List Bool) : SubwordFalseLe w w :=
  ⟨rfl, fun _ _ h ↦ h⟩

private lemma subwordFalseLe_trans {w₁ w₂ w₃ : List Bool}
    (h₁₂ : SubwordFalseLe w₁ w₂) (h₂₃ : SubwordFalseLe w₂ w₃) : SubwordFalseLe w₁ w₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun i hi h₃ ↦ h₁₂.2 i hi (h₂₃.2 i (h₁₂.1 ▸ hi) h₃)⟩

private lemma subwordFalseLe_set_false (w : List Bool) (idx : ℕ) :
    SubwordFalseLe (w.set idx false) w := by
  refine ⟨List.length_set, fun i hi h ↦ ?_⟩
  rw [List.getElem?_set]
  by_cases hidx : idx = i
  · subst hidx
    rw [List.length_set] at hi
    simp [hi]
  · simp [hidx, h]

private lemma subwordFalseLe_append {u₁ u₂ v₁ v₂ : List Bool}
    (hu : SubwordFalseLe u₁ u₂) (hv : SubwordFalseLe v₁ v₂) :
    SubwordFalseLe (u₁ ++ v₁) (u₂ ++ v₂) := by
  refine ⟨by simp [hu.1, hv.1], fun i hi h ↦ ?_⟩
  rw [List.length_append] at hi
  by_cases hiu : i < u₁.length
  · rw [List.getElem?_append_left hiu]
    rw [List.getElem?_append_left (hu.1 ▸ hiu)] at h
    exact hu.2 i hiu h
  · have hge2 : u₂.length ≤ i := by have := hu.1; omega
    rw [List.getElem?_append_right (by omega)]
    rw [List.getElem?_append_right hge2, ← hu.1] at h
    exact hv.2 (i - u₁.length) (by omega) h

private lemma hasFalseRunAt_of_subwordFalseLe {w₁ w₂ : List Bool} {m s : ℕ}
    (hle : SubwordFalseLe w₁ w₂) (hrun : HasFalseRunAt w₂ m s) : HasFalseRunAt w₁ m s := by
  refine ⟨hle.1.symm ▸ hrun.1, fun j hj ↦ ?_⟩
  exact hle.2 (s + j) (by have := hrun.1; have := hle.1; omega) (hrun.2 j hj)

private lemma hasFalseRun_of_subwordFalseLe {w₁ w₂ : List Bool} {m : ℕ}
    (hle : SubwordFalseLe w₁ w₂) (hrun : HasFalseRun w₂ m) : HasFalseRun w₁ m := by
  obtain ⟨s, hs, hrun'⟩ := hrun
  exact ⟨s, hle.1.symm ▸ hs, hasFalseRunAt_of_subwordFalseLe hle hrun'⟩

private lemma hasFalseRun_append_left {u v : List Bool} {m : ℕ} (h : HasFalseRun u m) :
    HasFalseRun (u ++ v) m := by
  obtain ⟨s, hs, hlen, hget⟩ := h
  refine ⟨s, by simp; omega, by simp; omega, fun j hj ↦ ?_⟩
  rw [List.getElem?_append_left (by omega)]
  exact hget j hj

private lemma hasFalseRun_append_right {u v : List Bool} {m : ℕ} (h : HasFalseRun v m) :
    HasFalseRun (u ++ v) m := by
  obtain ⟨s, hs, hlen, hget⟩ := h
  refine ⟨u.length + s, by simp; omega, by simp; omega, fun j hj ↦ ?_⟩
  rw [Nat.add_assoc, List.getElem?_append_right (by omega)]
  simpa [Nat.add_sub_cancel_left] using hget j hj

/-- `wordHTilde k` is obtained from `wordH k` by flipping at most one entry to `false`. -/
theorem subwordFalseLe_wordHTilde (k : ℕ) : SubwordFalseLe (wordHTilde k) (wordH k) :=
  subwordFalseLe_set_false (wordH k) (chooseFlipIdx (wordH k) k)

/-- No-adjacent-`true` invariant on a `Bool` list. -/
def NoAdjTrue (w : List Bool) : Prop :=
  ∀ i, i + 1 < w.length → ¬ (w[i]? = some true ∧ w[i + 1]? = some true)

private lemma noAdjTrue_set_false {w : List Bool} (hw : NoAdjTrue w) (idx : ℕ) :
    NoAdjTrue (w.set idx false) := by
  intro i hi ⟨h1, h2⟩
  rw [List.length_set] at hi
  rw [List.getElem?_set] at h1 h2
  have hne1 : idx ≠ i := by intro heq; subst heq; simp at h1
  have hne2 : idx ≠ i + 1 := by intro heq; subst heq; simp at h2
  simp only [hne1, ↓reduceIte] at h1
  simp only [hne2, ↓reduceIte] at h2
  exact hw i hi ⟨h1, h2⟩

private lemma noAdjTrue_append {u v : List Bool} (hu : NoAdjTrue u) (hv : NoAdjTrue v)
    (hboundary : u ≠ [] → v ≠ [] → ¬ (u[u.length - 1]? = some true ∧ v[0]? = some true)) :
    NoAdjTrue (u ++ v) := by
  intro i hi ⟨h1, h2⟩
  rw [List.length_append] at hi
  by_cases hi1 : i + 1 < u.length
  · rw [List.getElem?_append_left (by omega)] at h1
    rw [List.getElem?_append_left hi1] at h2
    exact hu i hi1 ⟨h1, h2⟩
  · by_cases hi0 : i < u.length
    · have heq : i = u.length - 1 := by omega
      have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getElem?_append_left hi0, heq] at h1
      rw [List.getElem?_append_right (by omega), show i + 1 - u.length = 0 by omega] at h2
      exact hboundary hu_ne hv_ne ⟨h1, h2⟩
    · rw [List.getElem?_append_right (by omega)] at h1
      rw [List.getElem?_append_right (by omega),
        show i + 1 - u.length = (i - u.length) + 1 by omega] at h2
      exact hv (i - u.length) (by omega) ⟨h1, h2⟩

/-- Every `wordH k` starts with `false` and `true` (`[false, true]`), ends with `true`, and has no
two adjacent `true` entries. -/
theorem wordH_endpoints_and_noAdjTrue (k : ℕ) :
    (wordH k)[0]? = some false ∧
      (wordH k)[1]? = some true ∧
      (wordH k)[(wordH k).length - 1]? = some true ∧
      NoAdjTrue (wordH k) := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro i hi
    simp only [wordH_zero, List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    decide
  | succ k ih =>
    rcases ih with ⟨h0, h1, hlast, hnoadj⟩
    have hlen : 2 ≤ (wordH k).length := two_le_length_wordH k
    have hwt0 : (wordHTilde k)[0]? = some false :=
      (subwordFalseLe_wordHTilde k).2 0 (by rw [length_wordHTilde]; omega) h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [wordH_succ, List.append_assoc, List.getElem?_append_left (by omega)]
      exact h0
    · rw [wordH_succ, List.append_assoc, List.getElem?_append_left (by omega)]
      exact h1
    · rw [wordH_succ]
      have hlen_tot : (wordH k ++ wordHTilde k ++ wordH k).length - 1 =
          (wordH k ++ wordHTilde k).length + ((wordH k).length - 1) := by
        simp [length_wordHTilde]; omega
      rw [hlen_tot, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hlast
    · rw [wordH_succ]
      have hnoadj_tilde : NoAdjTrue (wordHTilde k) := noAdjTrue_set_false hnoadj _
      have h12 : NoAdjTrue (wordH k ++ wordHTilde k) :=
        noAdjTrue_append hnoadj hnoadj_tilde fun _ _ ⟨_, ht0⟩ ↦ by
          rw [hwt0] at ht0; cases ht0
      exact noAdjTrue_append h12 hnoadj fun _ _ ⟨_, ht0⟩ ↦ by
        rw [h0] at ht0; cases ht0

private lemma getElem?_eq_some_true_of_lt_of_ne_false {w : List Bool} {i : ℕ} (hi : i < w.length)
    (hne : w[i]? ≠ some false) : w[i]? = some true := by
  rw [List.getElem?_eq_getElem hi] at hne ⊢
  cases h : w[i]
  · exact False.elim (hne (by simp [h]))
  · simp

private lemma exists_flip_true_hasFalseRun {w : List Bool} {k : ℕ} (_hk : 1 ≤ k)
    (h0 : w[0]? = some false) (h1 : w[1]? = some true)
    (hlast : w[w.length - 1]? = some true) (hnoadj : NoAdjTrue w)
    (hrun : HasFalseRun w (2 * k + 1)) :
    ∃ i < w.length, w[i]? = some true ∧ HasFalseRun (w.set i false) (2 * k + 3) := by
  have hlen2 : 2 ≤ w.length := by
    by_contra hlt
    have h1_none : w[1]? = none := List.getElem?_eq_none (by omega)
    rw [h1] at h1_none
    cases h1_none
  by_cases hbig : HasFalseRun w (2 * k + 3)
  · exact ⟨w.length - 1, by omega, hlast,
      hasFalseRun_of_subwordFalseLe (subwordFalseLe_set_false w _) hbig⟩
  · classical
    have hex_s : ∃ s, s ≤ w.length ∧ HasFalseRunAt w (2 * k + 1) s := hrun
    rcases Nat.find_spec hex_s with ⟨hs₀_le, hs₀_len, hs₀_get⟩
    cases hs₀_eq : Nat.find hex_s with
    | zero =>
      exfalso
      rw [hs₀_eq] at hs₀_get
      have hf1 : w[1]? = some false := by simpa using hs₀_get 1 (by omega)
      rw [h1] at hf1
      cases hf1
    | succ p =>
      have hp_not : ¬ (p ≤ w.length ∧ HasFalseRunAt w (2 * k + 1) p) :=
        Nat.find_min hex_s (by omega)
      rw [hs₀_eq] at hs₀_le hs₀_len hs₀_get
      have hp_lt : p < w.length := by omega
      have hp_true : w[p]? = some true := by
        apply getElem?_eq_some_true_of_lt_of_ne_false hp_lt
        intro hpf
        apply hp_not
        refine ⟨by omega, by omega, fun j hj ↦ ?_⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simpa using hpf
        · have := hs₀_get (j - 1) (by omega)
          rw [show p + 1 + (j - 1) = p + j by omega] at this
          exact this
      cases p with
      | zero =>
        rw [h0] at hp_true
        cases hp_true
      | succ q =>
        have hq_false : w[q]? = some false := by
          by_contra hq_nf
          have hq_true := getElem?_eq_some_true_of_lt_of_ne_false (by omega) hq_nf
          exact hnoadj q (by omega) ⟨hq_true, hp_true⟩
        refine ⟨q + 1, hp_lt, hp_true, ⟨q, by simp; omega, by simp; omega, fun j hj ↦ ?_⟩⟩
        rw [List.getElem?_set]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp [hq_false]
        · by_cases hj_eq1 : j = 1
          · subst hj_eq1
            simp [hp_lt]
          · have hne : q + 1 ≠ q + j := by omega
            simp only [hne, ↓reduceIte]
            have hget := hs₀_get (j - 2) (by omega)
            rw [show q + 1 + 1 + (j - 2) = q + j by omega] at hget
            exact hget

/-- Inductive invariants for `wordH k` and `chooseFlipIdx (wordH k) k`:
1. `chooseFlipIdx (wordH k) k < (wordH k).length`,
2. `(wordH k)[chooseFlipIdx (wordH k) k]? = some true`, and
3. `HasFalseRun (wordH k) (2 * k + 1)` (i.e., $H_{k+1}$ has $2k + 1 = 2(k+1) - 1$ consecutive
   `false`s). -/
theorem wordH_flip_and_hasFalseRun :
    ∀ k : ℕ,
      chooseFlipIdx (wordH k) k < (wordH k).length ∧
      (wordH k)[chooseFlipIdx (wordH k) k]? = some true ∧
      HasFalseRun (wordH k) (2 * k + 1)
  | 0 => ⟨by decide, by decide, ⟨0, by decide, by decide, fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; decide⟩⟩
  | 1 => ⟨by decide, by decide, ⟨2, by decide, by decide, fun j hj ↦ by
      rcases j with _ | _ | _ | j
      · decide
      · decide
      · decide
      · omega⟩⟩
  | k + 2 => by
    rcases wordH_flip_and_hasFalseRun (k + 1) with ⟨_, _, hrun_prev⟩
    rcases wordH_endpoints_and_noAdjTrue (k + 1) with ⟨h0_prev, h1_prev, hlast_prev, hnoadj_prev⟩
    have hex_prev := exists_flip_true_hasFalseRun (k := k + 1) (by omega)
      h0_prev h1_prev hlast_prev hnoadj_prev hrun_prev
    have htilde_prev : HasFalseRun (wordHTilde (k + 1)) (2 * (k + 1) + 3) := by
      unfold wordHTilde chooseFlipIdx
      cases hfind : (List.range (wordH (k + 1)).length).find? (fun i ↦
          ((wordH (k + 1))[i]? == some true) &&
            hasFalseRunBool ((wordH (k + 1)).set i false) (2 * (k + 1) + 3)) with
      | none =>
        exfalso
        obtain ⟨i, hi_lt, hi_t, hi_r⟩ := hex_prev
        have hpred : (((wordH (k + 1))[i]? == some true) &&
            hasFalseRunBool ((wordH (k + 1)).set i false) (2 * (k + 1) + 3)) = true := by
          simp [hi_t, hasFalseRunBool_eq_true_iff.mpr hi_r]
        exact (List.find?_eq_none.mp hfind i (List.mem_range.mpr hi_lt)) hpred
      | some idx =>
        have hprop := List.find?_some hfind
        simp only [Bool.and_eq_true, hasFalseRunBool_eq_true_iff] at hprop
        exact hprop.2
    have hrun_cur : HasFalseRun (wordH (k + 2)) (2 * (k + 2) + 1) := by
      rw [wordH_succ (k + 1)]
      exact hasFalseRun_append_left (hasFalseRun_append_right htilde_prev)
    rcases wordH_endpoints_and_noAdjTrue (k + 2) with ⟨h0, h1, hlast, hnoadj⟩
    have hex_cur := exists_flip_true_hasFalseRun (k := k + 2) (by omega)
      h0 h1 hlast hnoadj hrun_cur
    unfold chooseFlipIdx
    cases hfind : (List.range (wordH (k + 2)).length).find? (fun i ↦
        ((wordH (k + 2))[i]? == some true) &&
          hasFalseRunBool ((wordH (k + 2)).set i false) (2 * (k + 2) + 3)) with
    | none =>
      exfalso
      obtain ⟨i, hi_lt, hi_t, hi_r⟩ := hex_cur
      have hpred : (((wordH (k + 2))[i]? == some true) &&
          hasFalseRunBool ((wordH (k + 2)).set i false) (2 * (k + 2) + 3)) = true := by
        simp [hi_t, hasFalseRunBool_eq_true_iff.mpr hi_r]
      exact (List.find?_eq_none.mp hfind i (List.mem_range.mpr hi_lt)) hpred
    | some idx =>
      have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hprop := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hprop
      exact ⟨hmem, hprop.1, hrun_cur⟩

/-- Every `wordH k` contains at least `2 * k + 1` consecutive `false` entries. -/
theorem hasFalseRun_wordH (k : ℕ) : HasFalseRun (wordH k) (2 * k + 1) :=
  (wordH_flip_and_hasFalseRun k).2.2

private lemma count_true_set_false_of_true :
    ∀ {w : List Bool} {idx : ℕ}, idx < w.length → w[idx]? = some true →
      (w.set idx false).count true + 1 = w.count true
  | [], _, hlt, _ => by simp at hlt
  | b :: bs, 0, _, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp [List.set]
  | b :: bs, idx + 1, hlt, hb => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
    simp only [List.getElem?_cons_succ] at hb
    have ih := count_true_set_false_of_true hlt hb
    simp only [List.set, List.count_cons]
    omega

/-- Exact count of `true`s (`[0, 1]` letters) in `wordHTilde k`: `(wordH k).count true - 1`. -/
theorem count_true_wordHTilde (k : ℕ) :
    (wordHTilde k).count true + 1 = (wordH k).count true := by
  rcases wordH_flip_and_hasFalseRun k with ⟨hlt, htrue, _⟩
  exact count_true_set_false_of_true hlt htrue

/-- Exact count of `true`s (`[0, 1]` letters) in `wordH k`:
`(wordH k).count true = (3 ^ k + 1) / 2` (i.e., $p_n = (3^{n-1} + 1)/2$ for $n = k + 1$). -/
@[simp]
theorem count_true_wordH (k : ℕ) :
    (wordH k).count true = (3 ^ k + 1) / 2 := by
  have hodd : ∀ m : ℕ, 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := fun m ↦ by
    induction m with
    | zero => decide
    | succ m ihm => omega
  induction k with
  | zero => decide
  | succ k ih =>
    have ht := count_true_wordHTilde k
    rw [wordH_succ, List.count_append, List.count_append]
    have h2 := hodd k
    have h3 := hodd (k + 1)
    have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega

/-- `wordH k` is a prefix of `wordH (k + 1)`. -/
theorem wordH_prefix_succ (k : ℕ) : wordH k <+: wordH (k + 1) := by
  rw [wordH_succ, List.append_assoc]
  exact List.prefix_append _ _

/-- `wordH k` is a prefix of `wordH m` whenever `k ≤ m`. -/
theorem wordH_prefix_of_le {k m : ℕ} (hkm : k ≤ m) : wordH k <+: wordH m := by
  induction hkm with
  | refl => exact List.prefix_refl _
  | @step r _ ih => exact ih.trans (wordH_prefix_succ r)

/-- Prefix stability of `0`-based indexing in `wordH`: if `i < 2 * 3 ^ k` and `k ≤ m`, then
`(wordH m)[i]? = (wordH k)[i]?`. -/
theorem wordH_getElem?_eq_of_le {i k m : ℕ} (hi : i < 2 * 3 ^ k) (hkm : k ≤ m) :
    (wordH m)[i]? = (wordH k)[i]? := by
  obtain ⟨t, ht⟩ := wordH_prefix_of_le hkm
  rw [← ht, List.getElem?_append_left (by rw [length_wordH]; exact hi)]

/-! ### 2b. Infinite Pattern `letterAt` and Uniform `false`-Runs -/

/-- One-sided positive coordinate pattern `letterAtPos i` (`i ≥ 1`), defined via
`(wordH i)[i - 1]` (and `false` at `0`). -/
def letterAtPos (i : ℕ) : Bool :=
  if i = 0 then false else ((wordH i)[i - 1]?).getD false

private lemma add_one_le_two_mul_three_pow (j : ℕ) : j + 1 ≤ 2 * 3 ^ (j + 1) := by
  induction j with
  | zero => decide
  | succ r ih =>
    have hpow : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow (r + 1) 3 (by decide)
    rw [pow_succ]; omega

/-- Agreement of `letterAtPos` with `wordH k` on `1 ≤ i ≤ 2 * 3 ^ k`: `letterAtPos (j + 1)` equals
the `j`-th entry of `wordH k` whenever `j < 2 * 3 ^ k`. -/
theorem letterAtPos_succ_eq_wordH {k j : ℕ} (hj : j < 2 * 3 ^ k) :
    some (letterAtPos (j + 1)) = (wordH k)[j]? := by
  have hlt_len : j < (wordH k).length := by rw [length_wordH]; exact hj
  have h1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
  simp only [letterAtPos, h1, ↓reduceIte, Nat.add_sub_cancel]
  have hj_pow : j < 2 * 3 ^ (j + 1) := lt_of_lt_of_le (Nat.lt_succ_self j)
    (add_one_le_two_mul_three_pow j)
  by_cases hkj : k ≤ j + 1
  · rw [wordH_getElem?_eq_of_le hj hkj, List.getElem?_eq_getElem hlt_len]
    rfl
  · have hjk : j + 1 ≤ k := by omega
    rw [(wordH_getElem?_eq_of_le (k := j + 1) (m := k) hj_pow hjk).symm,
      List.getElem?_eq_getElem hlt_len]
    rfl

/-- Every aligned subblock of `wordH m` of length `2 * 3 ^ k` (`k ≤ m`) is dominated
(`SubwordFalseLe`) by `wordH k`. -/
private lemma wordH_aligned_block_subwordFalseLe :
    ∀ {k m : ℕ} (_ : k ≤ m) {q : ℕ} (_ : q < 3 ^ (m - k)),
      ∀ j < 2 * 3 ^ k,
        (wordH k)[j]? = some false →
          (wordH m)[q * (2 * 3 ^ k) + j]? = some false := by
  intro k m hkm
  induction hkm with
  | refl =>
    intro q hq j _ hf
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; simpa using hf
  | @step r hkr ih =>
    intro q hq j hj hf
    set M := 3 ^ (r - k)
    have hM_pos : 0 < M := Nat.one_le_pow (r - k) 3 (by decide)
    have hr_sub : r + 1 - k = (r - k) + 1 := Nat.succ_sub hkr
    have hM_mul_lt : q < M * 3 := by simpa [hr_sub, pow_succ, M] using hq
    have hq_div_lt : q / M < 3 := Nat.div_lt_of_lt_mul hM_mul_lt
    have hq_rem_lt : q % M < M := Nat.mod_lt q hM_pos
    have hM_mul : M * (2 * 3 ^ k) = 2 * 3 ^ r := by
      calc M * (2 * 3 ^ k) = 2 * (3 ^ (r - k) * 3 ^ k) := by ring
        _ = 2 * 3 ^ (r - k + k) := by rw [← pow_add]
        _ = 2 * 3 ^ r := by rw [Nat.sub_add_cancel hkr]
    have hdecomp : q * (2 * 3 ^ k) + j =
        (q / M) * (2 * 3 ^ r) + ((q % M) * (2 * 3 ^ k) + j) := by
      have hq_eq := (Nat.div_add_mod q M).symm
      calc q * (2 * 3 ^ k) + j
          = (M * (q / M) + q % M) * (2 * 3 ^ k) + j := by conv_lhs => rw [hq_eq]
        _ = (q / M) * (M * (2 * 3 ^ k)) + ((q % M) * (2 * 3 ^ k) + j) := by ring
        _ = (q / M) * (2 * 3 ^ r) + ((q % M) * (2 * 3 ^ k) + j) := by rw [hM_mul]
    set t := (q % M) * (2 * 3 ^ k) + j
    have ht_lt : t < 2 * 3 ^ r := by
      have hrem_le : q % M + 1 ≤ M := hq_rem_lt
      calc t < (q % M) * (2 * 3 ^ k) + 2 * 3 ^ k := by omega
        _ = (q % M + 1) * (2 * 3 ^ k) := by ring
        _ ≤ M * (2 * 3 ^ k) := Nat.mul_le_mul_right _ hrem_le
        _ = 2 * 3 ^ r := hM_mul
    have hih : (wordH r)[t]? = some false := ih hq_rem_lt j hj hf
    have ht_len : t < (wordH r).length := by rw [length_wordH]; exact ht_lt
    have htt_len : t < (wordHTilde r).length := by rw [length_wordHTilde]; exact ht_len
    have hwt : (wordHTilde r)[t]? = some false := (subwordFalseLe_wordHTilde r).2 t htt_len hih
    rw [hdecomp, wordH_succ r]
    rcases Nat.lt_trichotomy (q / M) 1 with hc0 | hc1 | hc2
    · have hc_zero : q / M = 0 := Nat.lt_one_iff.mp hc0
      rw [hc_zero, zero_mul, zero_add, List.append_assoc, List.getElem?_append_left ht_len]
      exact hih
    · rw [hc1, one_mul, List.append_assoc,
        List.getElem?_append_right (by rw [length_wordH]; omega),
        length_wordH, Nat.add_sub_cancel_left, List.getElem?_append_left htt_len]
      exact hwt
    · have hc_two : q / M = 2 := by
        have h1 : 2 ≤ q / M := hc2
        have h2 : q / M ≤ 2 := Nat.lt_succ_iff.mp hq_div_lt
        exact le_antisymm h2 h1
      have h12_len : (wordH r ++ wordHTilde r).length = 2 * (2 * 3 ^ r) := by
        simp [length_wordH, length_wordHTilde]; ring
      rw [hc_two, List.getElem?_append_right (by rw [h12_len]; omega)]
      have hsub : 2 * (2 * 3 ^ r) + t - (wordH r ++ wordHTilde r).length = t := by
        rw [h12_len]; omega
      rw [hsub]
      exact hih

/-- Every aligned subblock of `letterAtPos` of length `2 * 3 ^ k` (`[q * 2 * 3^k + 1,
(q + 1) * 2 * 3^k]`) is dominated by `wordH k`, hence inherits its `false` positions. -/
theorem letterAtPos_aligned_false {k q j : ℕ} (hj : j < 2 * 3 ^ k)
    (hf : (wordH k)[j]? = some false) :
    letterAtPos (q * (2 * 3 ^ k) + j + 1) = false := by
  let idx := q * (2 * 3 ^ k) + j
  obtain ⟨m, hm⟩ : ∃ m, k ≤ m ∧ idx < 2 * 3 ^ m ∧ q < 3 ^ (m - k) := by
    refine ⟨k + q + 1, by omega, ?_, ?_⟩
    · have hq1 : q + 1 < 3 ^ (q + 1) := by
        induction q with
        | zero => decide
        | succ r ihr => rw [pow_succ]; omega
      calc q * (2 * 3 ^ k) + j < (q + 1) * (2 * 3 ^ k) := by nlinarith
        _ < 3 ^ (q + 1) * (2 * 3 ^ k) := Nat.mul_lt_mul_of_pos_right hq1 (by positivity)
        _ = 2 * 3 ^ (k + q + 1) := by rw [add_assoc, pow_add]; ring
    · have hksub : k + q + 1 - k = q + 1 := by omega
      rw [hksub]
      induction q with
      | zero => decide
      | succ r ihr => rw [pow_succ]; omega
  have hblock := wordH_aligned_block_subwordFalseLe hm.1 hm.2.2 j hj hf
  have hlat := letterAtPos_succ_eq_wordH (k := m) (j := idx) hm.2.1
  change some (letterAtPos (idx + 1)) = (wordH m)[idx]? at hlat
  rw [hblock] at hlat
  exact Option.some.inj hlat

/-- Two-sided coordinate pattern `letterAt : ℤ → Bool` corresponding to
$(F_i)_{i \in \mathbb{Z}}$: `letterAt 0 = false` ($F_0 = \{-1\}$),
`letterAt i = letterAtPos i.natAbs` ($F_{-i} = F_i$). -/
def letterAt (i : ℤ) : Bool :=
  if i = 0 then false else letterAtPos i.natAbs

/-- Value of `letterAt` at `0` ($F_0 = \{-1\}$). -/
@[simp, grind =]
theorem letterAt_zero : letterAt 0 = false := rfl

/-- Reflection symmetry `letterAt (-i) = letterAt i` ($F_{-i} = F_i$). -/
@[simp]
theorem letterAt_neg (i : ℤ) : letterAt (-i) = letterAt i := by
  by_cases hi : i = 0
  · subst hi; rfl
  · have hni : -i ≠ 0 := neg_ne_zero.mpr hi
    simp [letterAt, hi, hni]

/-- On positive integers, `letterAt (i : ℤ)` agrees with `letterAtPos i`. -/
theorem letterAt_natCast_pos {i : ℕ} (hi : 0 < i) : letterAt (i : ℤ) = letterAtPos i := by
  simp [letterAt, hi.ne']

/-- Every positive aligned block `[q * 2 * 3^k + 1, (q+1) * 2 * 3^k]` contains a contiguous
`false` run of length `2 * k + 1` in `letterAt`. -/
theorem exists_false_run_aligned_pos (k q : ℕ) :
    ∃ s : ℤ, q * (2 * 3 ^ k : ℤ) + 1 ≤ s ∧
      s + (2 * k + 1 : ℤ) ≤ (q + 1) * (2 * 3 ^ k : ℤ) + 1 ∧
      ∀ l : ℕ, l < 2 * k + 1 → letterAt (s + l) = false := by
  obtain ⟨r, hr_le, hr_len, hr_get⟩ := hasFalseRun_wordH k
  refine ⟨((q * (2 * 3 ^ k) + r + 1 : ℕ) : ℤ), by push_cast; omega, ?_, ?_⟩
  · have hr_len' : r + (2 * k + 1) ≤ 2 * 3 ^ k := by simpa [length_wordH] using hr_len
    push_cast
    nlinarith
  · intro l hl
    have hidx : ((q * (2 * 3 ^ k) + r + 1 : ℕ) : ℤ) + (l : ℤ) =
        ((q * (2 * 3 ^ k) + (r + l) + 1 : ℕ) : ℤ) := by
      push_cast; omega
    rw [hidx, letterAt_natCast_pos (by omega)]
    exact letterAtPos_aligned_false (by have := hr_len; rw [length_wordH] at this; omega)
      (hr_get l hl)

/-- **Uniform `false`-run property of `letterAt`**: for every `j : ℤ` and `n : ℕ` (representing
`n + 1` in `ℕ ≥ 1`), the interval `j .. j + 4 * 3 ^ n` contains `2 * n + 1` consecutive `false`
entries (in fact `Icc j (j + 4 * 3 ^ n)` contains an entire aligned block of length
`2 * 3 ^ n`). -/
theorem exists_false_run_letterAt (j : ℤ) (n : ℕ) :
    ∃ s : ℤ, j ≤ s ∧ s + (2 * n + 1 : ℤ) ≤ j + 4 * 3 ^ n + 1 ∧
      ∀ l : ℕ, l < 2 * n + 1 → letterAt (s + l) = false := by
  set L : ℤ := 2 * 3 ^ n
  have hL_pos : 0 < L := by positivity
  by_cases hj_pos : 1 ≤ j
  · let q : ℕ := ((j - 1) / L).toNat + 1
    have hq_cast : (q : ℤ) = (j - 1) / L + 1 := by
      have hdiv_nonneg : 0 ≤ (j - 1) / L := Int.ediv_nonneg (by omega) hL_pos.le
      simp [q, Int.toNat_of_nonneg hdiv_nonneg]
    obtain ⟨s, hs1, hs2, hs_false⟩ := exists_false_run_aligned_pos n q
    refine ⟨s, ?_, ?_, hs_false⟩
    · have hmod := Int.emod_lt_of_pos (j - 1) hL_pos
      have hdiv := Int.mul_ediv_add_emod (j - 1) L
      calc j = (j - 1) + 1 := by ring
        _ = L * ((j - 1) / L) + (j - 1) % L + 1 := by rw [hdiv]
        _ ≤ L * ((j - 1) / L + 1) + 1 := by linarith
        _ = (q : ℤ) * (2 * 3 ^ n : ℤ) + 1 := by rw [hq_cast]; ring
        _ ≤ s := hs1
    · have hdiv_le : (j - 1) / L * L ≤ j - 1 := by
        have := Int.emod_nonneg (j - 1) hL_pos.ne'
        have := Int.mul_ediv_add_emod (j - 1) L
        linarith
      calc s + (2 * n + 1 : ℤ) ≤ ((q : ℤ) + 1) * (2 * 3 ^ n : ℤ) + 1 := hs2
        _ = ((j - 1) / L + 2) * L + 1 := by rw [hq_cast]; ring
        _ = (j - 1) / L * L + 2 * L + 1 := by ring
        _ ≤ (j - 1) + 2 * L + 1 := by linarith
        _ ≤ j + 4 * 3 ^ n + 1 := by dsimp only [L]; linarith
  · by_cases hj_big_neg : j + 4 * 3 ^ n ≤ -1
    · -- Reflection: `j' = -(j + 4 * 3 ^ n) ≥ 1`, map `[j', j' + 4 * 3 ^ n]` back via `i ↦ -i`!
      set j' : ℤ := -(j + 4 * 3 ^ n)
      have hj'_pos : 1 ≤ j' := by omega
      let q : ℕ := ((j' - 1) / L).toNat + 1
      have hq_cast : (q : ℤ) = (j' - 1) / L + 1 := by
        have hdiv_nonneg : 0 ≤ (j' - 1) / L := Int.ediv_nonneg (by omega) hL_pos.le
        simp [q, Int.toNat_of_nonneg hdiv_nonneg]
      obtain ⟨s', hs1', hs2', hs_false'⟩ := exists_false_run_aligned_pos n q
      have hs'_lo : j' ≤ s' := by
        have hmod := Int.emod_lt_of_pos (j' - 1) hL_pos
        have hdiv := Int.mul_ediv_add_emod (j' - 1) L
        calc j' = (j' - 1) + 1 := by ring
          _ = L * ((j' - 1) / L) + (j' - 1) % L + 1 := by rw [hdiv]
          _ ≤ L * ((j' - 1) / L + 1) + 1 := by linarith
          _ = (q : ℤ) * (2 * 3 ^ n : ℤ) + 1 := by rw [hq_cast]; ring
          _ ≤ s' := hs1'
      have hs'_hi : s' + (2 * n + 1 : ℤ) ≤ j' + 4 * 3 ^ n + 1 := by
        have hdiv_le : (j' - 1) / L * L ≤ j' - 1 := by
          have := Int.emod_nonneg (j' - 1) hL_pos.ne'
          have := Int.mul_ediv_add_emod (j' - 1) L
          linarith
        calc s' + (2 * n + 1 : ℤ) ≤ ((q : ℤ) + 1) * (2 * 3 ^ n : ℤ) + 1 := hs2'
          _ = (j' - 1) / L * L + 2 * L + 1 := by rw [hq_cast]; ring
          _ ≤ (j' - 1) + 2 * L + 1 := by linarith
          _ ≤ j' + 4 * 3 ^ n + 1 := by dsimp only [L]; linarith
      refine ⟨-(s' + (2 * n + 1 : ℤ)) + 1, by linarith, by linarith, fun l hl ↦ ?_⟩
      have hneg_eq : -(s' + (2 * n + 1 : ℤ)) + 1 + (l : ℤ) =
          -(s' + ((2 * n - l : ℕ) : ℤ)) := by omega
      rw [hneg_eq, letterAt_neg]
      exact hs_false' (2 * n - l) (by omega)
    · -- Here `j ≤ 0` and `0 ≤ j + 4 * 3 ^ n`: check `[1, 2 * 3 ^ n]` or `[-(2 * 3 ^ n), -1]`!
      by_cases hj_half : j ≤ -(2 * 3 ^ n)
      · -- Then `[-(2 * 3 ^ n), -1]` lies inside `[j, j + 4 * 3 ^ n]`.
        obtain ⟨s', hs1', hs2', hs_false'⟩ := exists_false_run_aligned_pos n 0
        simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at hs1' hs2'
        refine ⟨-(s' + (2 * n + 1 : ℤ)) + 1, by linarith, by linarith, fun l hl ↦ ?_⟩
        have hneg_eq : -(s' + (2 * n + 1 : ℤ)) + 1 + (l : ℤ) =
            -(s' + ((2 * n - l : ℕ) : ℤ)) := by omega
        rw [hneg_eq, letterAt_neg]
        exact hs_false' (2 * n - l) (by omega)
      · -- Otherwise `-(2 * 3 ^ n) < j`, so `j + 4 * 3 ^ n ≥ 2 * 3 ^ n + 1`, and
        -- `[1, 2 * 3 ^ n]` lies inside `[j, j + 4 * 3 ^ n]`.
        obtain ⟨s', hs1', hs2', hs_false'⟩ := exists_false_run_aligned_pos n 0
        simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at hs1' hs2'
        exact ⟨s', by omega, by omega, hs_false'⟩

end Papers.arxiv_2602_22643
