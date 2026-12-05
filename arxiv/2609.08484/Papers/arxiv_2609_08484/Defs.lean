module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Sequence b-Colorings: Core Definitions and Equivalence API

Formalizes the foundational definitions of sequence b-colorings in simple graphs on top of
Mathlib's `SimpleGraph`, `SimpleGraph.Coloring`, and `Set.ncard`: non-increasing sequences of
positive integers (`IsValidFinSeq`, `IsValidInfSeq`, constructors `prefixSeq`, `constSeq`,
`constFinSeq`, `consSeq`, `appendOneSeq`, `finSeqAppendOne`, `finSeqIncLast`, `finSeq2`,
`finSeq3`, `oneAddFinSeq`, `regularGoalSeq`), color-dominating vertices (`IsCDV`), classical
b-colorings and the b-chromatic number (`IsBColoring`, `bChromaticNumber`), sequence realization
and spectrum parameters (`cdvCount`, `ColoringRealizes`, `RealizesFinSeq`,
`IsMaximalRealization`, `IsMinimalNonRealization`, `RealizesInfSeq`, `seqSpectrum`,
`seqChromaticNumber`, `seqBChromaticNumber`), and the sequential $m$-degree (`numDegGe`,
`seqMDegree`), together with their basic monotonicity, finiteness, and isomorphism invariance
APIs.

## Main declarations

- Sequences: `IsValidFinSeq`, `IsValidInfSeq`, `prefixSeq`, `constSeq`, `constFinSeq`,
  `consSeq`, `appendOneSeq`, `finSeqAppendOne`, `finSeqIncLast`, `finSeq2`, `finSeq3`,
  `oneAddFinSeq`, `regularGoalSeq`.
- Classical b-colorings: `IsCDV`, `IsBColoring`, `bChromaticNumber`.
- Sequence realizations and spectra: `cdvCount`, `ColoringRealizes`, `RealizesFinSeq`,
  `IsMaximalRealization`, `IsMinimalNonRealization`, `RealizesInfSeq`, `seqSpectrum`,
  `seqChromaticNumber`, `seqBChromaticNumber`.
- Sequential $m$-degree: `numDegGe`, `seqMDegree`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 2
  (`\label{s:defs}`, lines 84–152):
  - Lines 93–95: `IsCDV`, `IsBColoring`, `bChromaticNumber`.
  - Line 96: `IsValidFinSeq`, `IsValidInfSeq`, `constSeq`, `constFinSeq`, `consSeq`,
    `finSeq2`, `finSeq3`, `oneAddFinSeq`, `regularGoalSeq`.
  - `\label{d:sequence}` (lines 98–114): `ColoringRealizes`, `RealizesFinSeq`,
    `IsMaximalRealization`, `RealizesInfSeq`, `seqSpectrum`, `seqChromaticNumber`,
    `seqBChromaticNumber`.
  - Lines 136–150: `numDegGe`, `seqMDegree`.

## Formalization Notes

None for the definitions in this module.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2609_08484

/-! ### 1. Sequences of Positive Integers -/

section Sequences

/-- A finite sequence `s : Fin k → ℕ` is valid in the sense of the paper if `k ≥ 1`, `s` is
non-increasing (`Antitone s`), and every entry is a positive integer (`1 ≤ s i`). -/
def IsValidFinSeq {k : ℕ} (s : Fin k → ℕ) : Prop :=
  0 < k ∧ Antitone s ∧ ∀ i : Fin k, 1 ≤ s i

lemma isValidFinSeq_def {k : ℕ} (s : Fin k → ℕ) :
    IsValidFinSeq s = (0 < k ∧ Antitone s ∧ ∀ i : Fin k, 1 ≤ s i) := by rfl

@[simp, grind =]
lemma isValidFinSeq_iff {k : ℕ} {s : Fin k → ℕ} :
    IsValidFinSeq s ↔ 0 < k ∧ Antitone s ∧ ∀ i : Fin k, 1 ≤ s i := by rfl

/-- An infinite sequence `s : ℕ → ℕ` is valid in the sense of the paper if it is non-increasing
(`Antitone s`) and every term is a positive integer (`1 ≤ s i`). -/
def IsValidInfSeq (s : ℕ → ℕ) : Prop :=
  Antitone s ∧ ∀ i : ℕ, 1 ≤ s i

lemma isValidInfSeq_def (s : ℕ → ℕ) :
    IsValidInfSeq s = (Antitone s ∧ ∀ i : ℕ, 1 ≤ s i) := by rfl

@[simp, grind =]
lemma isValidInfSeq_iff {s : ℕ → ℕ} :
    IsValidInfSeq s ↔ Antitone s ∧ ∀ i : ℕ, 1 ≤ s i := by rfl

/-- The `k`-term prefix of an infinite sequence `s : ℕ → ℕ`. -/
def prefixSeq (s : ℕ → ℕ) (k : ℕ) : Fin k → ℕ :=
  fun i ↦ s i.1

lemma prefixSeq_def (s : ℕ → ℕ) (k : ℕ) : prefixSeq s k = fun i : Fin k ↦ s i.1 := by rfl

@[simp, grind =]
lemma prefixSeq_apply (s : ℕ → ℕ) (k : ℕ) (i : Fin k) : prefixSeq s k i = s i.1 := by rfl

/-- If `s : ℕ → ℕ` is valid and `0 < k`, its `k`-term prefix `prefixSeq s k` is a valid finite
sequence. -/
theorem isValidFinSeq_prefixSeq {s : ℕ → ℕ} (hs : IsValidInfSeq s) {k : ℕ} (hk : 0 < k) :
    IsValidFinSeq (prefixSeq s k) := by
  rw [isValidInfSeq_iff] at hs
  rw [isValidFinSeq_iff]
  exact ⟨hk, fun _ _ h ↦ hs.1 h, fun i ↦ hs.2 i.1⟩

/-- The constant infinite sequence `(a^∞)`. -/
def constSeq (a : ℕ) : ℕ → ℕ := fun _ ↦ a

lemma constSeq_def (a : ℕ) : constSeq a = fun _ ↦ a := by rfl

@[simp, grind =]
lemma constSeq_apply (a i : ℕ) : constSeq a i = a := by rfl

theorem isValidInfSeq_constSeq_iff {a : ℕ} : IsValidInfSeq (constSeq a) ↔ 1 ≤ a := by
  rw [isValidInfSeq_iff]
  refine ⟨fun h ↦ h.2 0, fun ha ↦ ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ha⟩⟩

/-- The constant `k`-term sequence `(a^k)`. -/
def constFinSeq (a k : ℕ) : Fin k → ℕ := fun _ ↦ a

lemma constFinSeq_def (a k : ℕ) : constFinSeq a k = fun _ : Fin k ↦ a := by rfl

@[simp, grind =]
lemma constFinSeq_apply (a k : ℕ) (i : Fin k) : constFinSeq a k i = a := by rfl

theorem isValidFinSeq_constFinSeq_iff {a k : ℕ} :
    IsValidFinSeq (constFinSeq a k) ↔ 0 < k ∧ 1 ≤ a := by
  rw [isValidFinSeq_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.2 ⟨0, h.1⟩⟩, fun ⟨hk, ha⟩ ↦ ⟨hk, fun _ _ _ ↦ le_rfl, fun _ ↦ ha⟩⟩

/-- Prepending `a` to an infinite sequence `s`. -/
def consSeq (a : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => s n

lemma consSeq_def (a : ℕ) (s : ℕ → ℕ) :
    consSeq a s = fun n ↦ match n with | 0 => a | n + 1 => s n := by rfl

@[simp]
lemma consSeq_zero (a : ℕ) (s : ℕ → ℕ) : consSeq a s 0 = a := by rfl

@[simp]
lemma consSeq_succ (a : ℕ) (s : ℕ → ℕ) (n : ℕ) : consSeq a s (n + 1) = s n := by rfl

theorem isValidInfSeq_consSeq_iff {a : ℕ} {s : ℕ → ℕ} :
    IsValidInfSeq (consSeq a s) ↔ s 0 ≤ a ∧ IsValidInfSeq s := by
  simp only [isValidInfSeq_iff]
  constructor
  · intro ⟨hant, hpos⟩
    refine ⟨hant (Nat.zero_le 1), fun i j hij ↦ hant (Nat.succ_le_succ hij), fun i ↦ hpos (i + 1)⟩
  · rintro ⟨ha, hs1, hs2⟩
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · cases i with
      | zero =>
        cases j with
        | zero => exact le_rfl
        | succ j' => exact (hs1 (Nat.zero_le j')).trans ha
      | succ i' =>
        cases j with
        | zero => exact (Nat.not_succ_le_zero i' hij).elim
        | succ j' => exact hs1 (Nat.succ_le_succ_iff.mp hij)
    · cases i with
      | zero => exact (hs2 0).trans ha
      | succ i' => exact hs2 i'

/-- Infinite sequence extending a finite list `p` with constant `1`s. -/
def appendOneSeq (p : List ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < p.length then p[i] else 1

lemma appendOneSeq_def (p : List ℕ) :
    appendOneSeq p = fun i ↦ if h : i < p.length then p[i] else 1 := by rfl

@[simp]
lemma appendOneSeq_of_lt {p : List ℕ} {i : ℕ} (hi : i < p.length) :
    appendOneSeq p i = p[i] := by simp [appendOneSeq_def, hi]

@[simp]
lemma appendOneSeq_of_ge {p : List ℕ} {i : ℕ} (hi : p.length ≤ i) :
    appendOneSeq p i = 1 := by simp [appendOneSeq_def, Nat.not_lt.mpr hi]

/-- Appending `1` to the end of a `k`-term sequence `s`. -/
def finSeqAppendOne {k : ℕ} (s : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.snoc s 1

lemma finSeqAppendOne_def {k : ℕ} (s : Fin k → ℕ) :
    finSeqAppendOne s = Fin.snoc s 1 := by rfl

@[simp]
lemma finSeqAppendOne_castSucc {k : ℕ} (s : Fin k → ℕ) (i : Fin k) :
    finSeqAppendOne s i.castSucc = s i := by
  simp only [finSeqAppendOne_def, Fin.snoc_castSucc]

@[simp]
lemma finSeqAppendOne_last {k : ℕ} (s : Fin k → ℕ) :
    finSeqAppendOne s (Fin.last k) = 1 := by
  simp only [finSeqAppendOne_def, Fin.snoc_last]

theorem isValidFinSeq_appendOne {k : ℕ} {s : Fin k → ℕ} (hs : IsValidFinSeq s) :
    IsValidFinSeq (finSeqAppendOne s) := by
  obtain ⟨hk, hant, hpos⟩ := isValidFinSeq_iff.mp hs
  refine isValidFinSeq_iff.mpr ⟨Nat.succ_pos k, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun j' h' ↦ ?_) j) i hij
    · intro hle
      obtain rfl := le_antisymm hle (Fin.le_last j)
      exact le_rfl
    · intro _
      simp only [finSeqAppendOne_castSucc, finSeqAppendOne_last]
      exact hpos i'
    · simp only [finSeqAppendOne_castSucc]
      exact hant (Fin.castSucc_le_castSucc_iff.mp h')
  · refine Fin.lastCases (by simp) (fun i' ↦ ?_) i
    simpa using hpos i'

/-- Incrementing the final term of a `k`-term sequence `s` (`0 < k`). -/
def finSeqIncLast {k : ℕ} (s : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ if i.1 + 1 = k then s i + 1 else s i

lemma finSeqIncLast_def {k : ℕ} (s : Fin k → ℕ) :
    finSeqIncLast s = fun i ↦ if i.1 + 1 = k then s i + 1 else s i := by rfl

@[simp]
lemma finSeqIncLast_of_lt {k : ℕ} (s : Fin k → ℕ) {i : Fin k} (hi : i.1 + 1 < k) :
    finSeqIncLast s i = s i := by
  simp [finSeqIncLast_def, Nat.ne_of_lt hi]

@[simp]
lemma finSeqIncLast_last {k : ℕ} (s : Fin (k + 1) → ℕ) :
    finSeqIncLast s (Fin.last k) = s (Fin.last k) + 1 := by
  simp [finSeqIncLast_def]

theorem isValidFinSeq_incLast {k : ℕ} {s : Fin k → ℕ} (hs : IsValidFinSeq s)
    (hstep : ∀ hgt : 1 < k, s ⟨k - 1, Nat.sub_lt (isValidFinSeq_iff.mp hs).1 Nat.one_pos⟩ <
      s ⟨k - 2, by omega⟩) :
    IsValidFinSeq (finSeqIncLast s) := by
  obtain ⟨hk, hant, hpos⟩ := isValidFinSeq_iff.mp hs
  refine isValidFinSeq_iff.mpr ⟨hk, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i.1 + 1 = k <;> by_cases hj : j.1 + 1 = k
    · obtain rfl : i = j := Fin.ext (by omega)
      exact le_rfl
    · exfalso; have := Fin.val_le_of_le hij; omega
    · simp only [finSeqIncLast_def, hi, hj, ↓reduceIte]
      have hile : i.1 ≤ j.1 := Fin.val_le_of_le hij
      have hne : i.1 ≠ j.1 := fun h ↦ hi (by omega)
      have hgt : 1 < k := by omega
      have hjk : j.1 = k - 1 := by omega
      have hik : i.1 ≤ k - 2 := by omega
      have hj_eq : j = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext hjk
      have hi_le : i ≤ ⟨k - 2, by omega⟩ := Fin.mk_le_mk.mpr hik
      have h1 := hstep hgt
      have h2 := hant hi_le
      rw [hj_eq]
      omega
    · simp only [finSeqIncLast_def, hi, hj, ↓reduceIte]
      exact hant hij
  · by_cases hi : i.1 + 1 = k
    · simp only [finSeqIncLast_def, hi, ↓reduceIte]
      have := hpos i
      omega
    · simp only [finSeqIncLast_def, hi, ↓reduceIte]
      exact hpos i

/-- Two-term sequence `(a, b)`. -/
def finSeq2 (a b : ℕ) : Fin 2 → ℕ
  | 0 => a
  | 1 => b

lemma finSeq2_def (a b : ℕ) : finSeq2 a b = fun | 0 => a | 1 => b := by rfl

@[simp] lemma finSeq2_zero (a b : ℕ) : finSeq2 a b 0 = a := by rfl
@[simp] lemma finSeq2_one (a b : ℕ) : finSeq2 a b 1 = b := by rfl

theorem isValidFinSeq_finSeq2_iff {a b : ℕ} :
    IsValidFinSeq (finSeq2 a b) ↔ 1 ≤ b ∧ b ≤ a := by
  rw [isValidFinSeq_iff]
  constructor
  · intro ⟨_, hant, hpos⟩
    exact ⟨hpos 1, hant (by decide : (0 : Fin 2) ≤ 1)⟩
  · rintro ⟨hb, hba⟩
    refine ⟨by decide, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> [exact le_trans hb hba; exact hb]

/-- Three-term sequence `(a, b, c)`. -/
def finSeq3 (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

lemma finSeq3_def (a b c : ℕ) : finSeq3 a b c = fun | 0 => a | 1 => b | 2 => c := by rfl

@[simp] lemma finSeq3_zero (a b c : ℕ) : finSeq3 a b c 0 = a := by rfl
@[simp] lemma finSeq3_one (a b c : ℕ) : finSeq3 a b c 1 = b := by rfl
@[simp] lemma finSeq3_two (a b c : ℕ) : finSeq3 a b c 2 = c := by rfl

theorem isValidFinSeq_finSeq3_iff {a b c : ℕ} :
    IsValidFinSeq (finSeq3 a b c) ↔ 1 ≤ c ∧ c ≤ b ∧ b ≤ a := by
  rw [isValidFinSeq_iff]
  constructor
  · intro ⟨_, hant, hpos⟩
    exact ⟨hpos 2, hant (by decide : (1 : Fin 3) ≤ 2), hant (by decide : (0 : Fin 3) ≤ 1)⟩
  · rintro ⟨hc, hcb, hba⟩
    refine ⟨by decide, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all; omega
    · fin_cases i
      · exact le_trans hc (le_trans hcb hba)
      · exact le_trans hc hcb
      · exact hc

/-- The `k`-term sequence `(2, 1^{k-1})` (`(2)` when `k = 1`). -/
def oneAddFinSeq (k : ℕ) : Fin k → ℕ :=
  fun i ↦ if i.1 = 0 then 2 else 1

lemma oneAddFinSeq_def (k : ℕ) :
    oneAddFinSeq k = fun i : Fin k ↦ if i.1 = 0 then 2 else 1 := by rfl

@[simp, grind =]
lemma oneAddFinSeq_apply (k : ℕ) (i : Fin k) :
    oneAddFinSeq k i = if i.1 = 0 then 2 else 1 := by rfl

theorem isValidFinSeq_oneAddFinSeq {k : ℕ} (hk : 0 < k) :
    IsValidFinSeq (oneAddFinSeq k) := by
  rw [isValidFinSeq_iff]
  refine ⟨hk, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [oneAddFinSeq_apply]
    have : i.1 ≤ j.1 := hij
    split_ifs <;> omega
  · simp only [oneAddFinSeq_apply]
    split_ifs <;> omega

/-- `(2, 1^{k-1})` agrees with the `k`-term prefix of `(2, 1^∞)`. -/
theorem prefixSeq_cons_two_one (k : ℕ) :
    prefixSeq (consSeq 2 (constSeq 1)) k = oneAddFinSeq k := by
  ext i
  cases h : i.1 with
  | zero => simp [h]
  | succ m => simp [h]

/-- The `(d + 1)`-term sequence `(d^d, 1)` appearing in girth-`8` regular graphs. -/
def regularGoalSeq (d : ℕ) : Fin (d + 1) → ℕ :=
  fun i ↦ if i.1 < d then d else 1

lemma regularGoalSeq_def (d : ℕ) :
    regularGoalSeq d = fun i : Fin (d + 1) ↦ if i.1 < d then d else 1 := by rfl

@[simp, grind =]
lemma regularGoalSeq_apply (d : ℕ) (i : Fin (d + 1)) :
    regularGoalSeq d i = if i.1 < d then d else 1 := by rfl

theorem isValidFinSeq_regularGoalSeq {d : ℕ} (hd : 1 ≤ d) :
    IsValidFinSeq (regularGoalSeq d) := by
  rw [isValidFinSeq_iff]
  refine ⟨Nat.succ_pos d, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [regularGoalSeq_apply]
    have hij' : i.1 ≤ j.1 := hij
    split_ifs <;> omega
  · simp only [regularGoalSeq_apply]
    split_ifs <;> omega

end Sequences

/-! ### 2. Color-Dominating Vertices, b-Colorings, and Sequence Realization -/

section BColoring

variable {V W α β : Type*}

/-- A vertex `v` is **color-dominating** (a CDV) under coloring `c : G.Coloring α` if its closed
neighborhood `N[v]` meets every color appearing in `Set.range c`. -/
def IsCDV (G : SimpleGraph V) (c : G.Coloring α) (v : V) : Prop :=
  ∀ a ∈ Set.range c, a = c v ∨ ∃ u : V, G.Adj v u ∧ c u = a

lemma isCDV_def (G : SimpleGraph V) (c : G.Coloring α) (v : V) :
    IsCDV G c v = (∀ a ∈ Set.range c, a = c v ∨ ∃ u : V, G.Adj v u ∧ c u = a) := by rfl

@[simp, grind =]
lemma isCDV_iff {G : SimpleGraph V} {c : G.Coloring α} {v : V} :
    IsCDV G c v ↔ ∀ a ∈ Set.range c, a = c v ∨ ∃ u : V, G.Adj v u ∧ c u = a := by rfl

/-- When `c : G.Coloring α` is surjective, `v` is a CDV iff `N[v]` meets every `a : α`. -/
theorem isCDV_iff_of_surjective {G : SimpleGraph V} {c : G.Coloring α}
    (hc : Function.Surjective c) {v : V} :
    IsCDV G c v ↔ ∀ a : α, a = c v ∨ ∃ u : V, G.Adj v u ∧ c u = a := by
  simp only [isCDV_iff, hc.range_eq, Set.mem_univ, true_implies]

/-- Recoloring along an equivalence `e : α ≃ β` preserves CDVs. -/
theorem isCDV_recolorOfEquiv {G : SimpleGraph V} {c : G.Coloring α} (e : α ≃ β) {v : V} :
    IsCDV G (G.recolorOfEquiv e c) v ↔ IsCDV G c v := by
  simp only [isCDV_iff]
  constructor
  · intro h a ⟨w, hw⟩
    rcases h (e a) ⟨w, by simp [SimpleGraph.coe_recolorOfEquiv, hw]⟩ with heq | ⟨u, hadj, hu⟩
    · exact Or.inl (e.injective heq)
    · exact Or.inr ⟨u, hadj, e.injective (by simpa [SimpleGraph.coe_recolorOfEquiv] using hu)⟩
  · intro h b ⟨w, hw⟩
    have hw' : e (c w) = b := by simpa [SimpleGraph.coe_recolorOfEquiv] using hw
    subst hw'
    rcases h (c w) ⟨w, rfl⟩ with heq | ⟨u, hadj, hu⟩
    · exact Or.inl (by simp [SimpleGraph.coe_recolorOfEquiv, heq])
    · exact Or.inr ⟨u, hadj, by simp [SimpleGraph.coe_recolorOfEquiv, hu]⟩

/-- Graph isomorphisms preserve CDVs under coloring pullback. -/
theorem iso_isCDV_comap_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {c : H.Coloring α} {v : V} :
    IsCDV G (c.comap f.toHom) v ↔ IsCDV H c (f v) := by
  simp only [isCDV_iff]
  constructor
  · intro h a ⟨w, hw⟩
    rcases h a ⟨f.symm w, by simp [hw]⟩ with heq | ⟨u, hadj, hu⟩
    · exact Or.inl heq
    · exact Or.inr ⟨f u, f.map_adj_iff.mpr hadj, hu⟩
  · intro h a ⟨u, hu⟩
    rcases h a ⟨f u, hu⟩ with heq | ⟨w, hadj, hw⟩
    · exact Or.inl heq
    · exact Or.inr ⟨f.symm w, f.map_adj_iff.mp (by simpa using hadj), by simpa using hw⟩

/-- A proper coloring `c : G.Coloring α` is a **b-coloring** if every color appearing in `c`
has at least one color-dominating vertex. -/
def IsBColoring (G : SimpleGraph V) (c : G.Coloring α) : Prop :=
  ∀ a ∈ Set.range c, ∃ v : V, c v = a ∧ IsCDV G c v

lemma isBColoring_def (G : SimpleGraph V) (c : G.Coloring α) :
    IsBColoring G c = (∀ a ∈ Set.range c, ∃ v : V, c v = a ∧ IsCDV G c v) := by rfl

@[simp, grind =]
lemma isBColoring_iff {G : SimpleGraph V} {c : G.Coloring α} :
    IsBColoring G c ↔ ∀ a ∈ Set.range c, ∃ v : V, c v = a ∧ IsCDV G c v := by rfl

theorem isBColoring_recolorOfEquiv {G : SimpleGraph V} {c : G.Coloring α} (e : α ≃ β) :
    IsBColoring G (G.recolorOfEquiv e c) ↔ IsBColoring G c := by
  simp only [isBColoring_iff]
  constructor
  · intro h a ⟨w, hw⟩
    rcases h (e a) ⟨w, by simp [SimpleGraph.coe_recolorOfEquiv, hw]⟩ with ⟨v, hv, hcdv⟩
    exact ⟨v, e.injective (by simpa [SimpleGraph.coe_recolorOfEquiv] using hv),
      (isCDV_recolorOfEquiv e).mp hcdv⟩
  · intro h b ⟨w, hw⟩
    have hw' : e (c w) = b := by simpa [SimpleGraph.coe_recolorOfEquiv] using hw
    subst hw'
    rcases h (c w) ⟨w, rfl⟩ with ⟨v, hv, hcdv⟩
    exact ⟨v, by simp [SimpleGraph.coe_recolorOfEquiv, hv], (isCDV_recolorOfEquiv e).mpr hcdv⟩

theorem iso_isBColoring_comap_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {c : H.Coloring α} :
    IsBColoring G (c.comap f.toHom) ↔ IsBColoring H c := by
  simp only [isBColoring_iff]
  constructor
  · intro h a ⟨w, hw⟩
    rcases h a ⟨f.symm w, by simp [hw]⟩ with ⟨v, hv, hcdv⟩
    exact ⟨f v, hv, (iso_isCDV_comap_iff f).mp hcdv⟩
  · intro h a ⟨u, hu⟩
    rcases h a ⟨f u, hu⟩ with ⟨w, hw, hcdv⟩
    exact ⟨f.symm w, by simpa using hw, (iso_isCDV_comap_iff f).mpr (by simpa using hcdv)⟩

/-- The **b-chromatic number** $\varphi(G)$: the maximum `k ≥ 1` for which `G` admits a
surjective `Fin k` b-coloring (returns `0` on empty graphs). -/
noncomputable def bChromaticNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | 0 < k ∧ ∃ c : G.Coloring (Fin k), Function.Surjective c ∧ IsBColoring G c}

lemma bChromaticNumber_def (G : SimpleGraph V) :
    bChromaticNumber G =
      sSup {k : ℕ | 0 < k ∧ ∃ c : G.Coloring (Fin k), Function.Surjective c ∧ IsBColoring G c} :=
  by rfl

theorem bddAbove_bChromaticNumberSet [Finite V] (G : SimpleGraph V) :
    BddAbove
      {k : ℕ | 0 < k ∧ ∃ c : G.Coloring (Fin k), Function.Surjective c ∧ IsBColoring G c} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨_, c, hsurj, _⟩
  simpa using Nat.card_le_card_of_surjective c hsurj

theorem bChromaticNumber_le_card [Finite V] (G : SimpleGraph V) :
    bChromaticNumber G ≤ Nat.card V := by
  rw [bChromaticNumber_def]
  refine csSup_le' ?_
  rintro k ⟨_, c, hsurj, _⟩
  simpa using Nat.card_le_card_of_surjective c hsurj

theorem le_bChromaticNumber [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (c : G.Coloring (Fin k)) (hsurj : Function.Surjective c) (hc : IsBColoring G c) :
    k ≤ bChromaticNumber G := by
  rw [bChromaticNumber_def]
  exact le_csSup (bddAbove_bChromaticNumberSet G) ⟨hk, c, hsurj, hc⟩

theorem bChromaticNumber_le_of_forall {G : SimpleGraph V} {b : ℕ}
    (h : ∀ k : ℕ, b < k → ∀ c : G.Coloring (Fin k), Function.Surjective c → ¬ IsBColoring G c) :
    bChromaticNumber G ≤ b := by
  rw [bChromaticNumber_def]
  refine csSup_le' ?_
  rintro k ⟨_, c, hsurj, hc⟩
  by_contra! hlt
  exact h k hlt c hsurj hc

theorem iso_bChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    bChromaticNumber G = bChromaticNumber H := by
  simp only [bChromaticNumber_def]
  congr 1
  ext k
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hsurj, hb⟩
    refine ⟨c.comap f.symm.toHom, ?_, (iso_isBColoring_comap_iff f.symm).mpr hb⟩
    intro a
    obtain ⟨v, rfl⟩ := hsurj a
    exact ⟨f v, by simp⟩
  · rintro ⟨c, hsurj, hb⟩
    refine ⟨c.comap f.toHom, ?_, (iso_isBColoring_comap_iff f).mpr hb⟩
    intro a
    obtain ⟨w, rfl⟩ := hsurj a
    exact ⟨f.symm w, by simp⟩

/-- Number of CDVs of color `a` in coloring `c`. -/
noncomputable def cdvCount (G : SimpleGraph V) (c : G.Coloring α) (a : α) : ℕ :=
  ({v : V | c v = a ∧ IsCDV G c v}).ncard

lemma cdvCount_def (G : SimpleGraph V) (c : G.Coloring α) (a : α) :
    cdvCount G c a = ({v : V | c v = a ∧ IsCDV G c v}).ncard := by rfl

theorem cdvCount_eq_finset_card [Fintype V] (G : SimpleGraph V) (c : G.Coloring α)
    [DecidableEq α] [DecidablePred (IsCDV G c)] (a : α) :
    cdvCount G c a = (Finset.univ.filter fun v : V ↦ c v = a ∧ IsCDV G c v).card := by
  rw [cdvCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

theorem cdvCount_recolorOfEquiv {G : SimpleGraph V} {c : G.Coloring α} (e : α ≃ β) (a : α) :
    cdvCount G (G.recolorOfEquiv e c) (e a) = cdvCount G c a := by
  simp only [cdvCount_def]
  congr 1
  ext v
  simp [SimpleGraph.coe_recolorOfEquiv]

theorem iso_cdvCount_comap_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (c : H.Coloring α) (a : α) :
    cdvCount G (c.comap f.toHom) a = cdvCount H c a := by
  simp only [cdvCount_def]
  refine Set.ncard_congr (fun v _ ↦ f v) ?_ ?_ ?_
  · rintro v ⟨hcv, hcdv⟩
    exact ⟨hcv, (iso_isCDV_comap_iff f).mp hcdv⟩
  · intro u _ v _ h
    exact f.injective h
  · rintro w ⟨hcw, hcdv⟩
    refine ⟨f.symm w, ⟨by simpa using hcw, (iso_isCDV_comap_iff f).mpr (by simpa using hcdv)⟩,
      by simp⟩

/-- A `Fin k`-coloring `c` **realizes** finite sequence `s : Fin k → ℕ` if every color class `i`
contains at least `s i` CDVs. -/
def ColoringRealizes (G : SimpleGraph V) {k : ℕ} (c : G.Coloring (Fin k))
    (s : Fin k → ℕ) : Prop :=
  ∀ i : Fin k, s i ≤ cdvCount G c i

lemma coloringRealizes_def (G : SimpleGraph V) {k : ℕ} (c : G.Coloring (Fin k))
    (s : Fin k → ℕ) :
    ColoringRealizes G c s = (∀ i : Fin k, s i ≤ cdvCount G c i) := by rfl

@[simp, grind =]
lemma coloringRealizes_iff {G : SimpleGraph V} {k : ℕ} {c : G.Coloring (Fin k)}
    {s : Fin k → ℕ} :
    ColoringRealizes G c s ↔ ∀ i : Fin k, s i ≤ cdvCount G c i := by rfl

theorem ColoringRealizes.mono {G : SimpleGraph V} {k : ℕ} {c : G.Coloring (Fin k)}
    {s t : Fin k → ℕ} (hst : s ≤ t) (hc : ColoringRealizes G c t) :
    ColoringRealizes G c s :=
  fun i ↦ (hst i).trans ((coloringRealizes_iff.mp hc) i)

theorem ColoringRealizes.surjective {G : SimpleGraph V} {k : ℕ} {c : G.Coloring (Fin k)}
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (hc : ColoringRealizes G c s) :
    Function.Surjective c := by
  intro i
  have hpos : 0 < cdvCount G c i := Nat.lt_of_lt_of_le (hs i) ((coloringRealizes_iff.mp hc) i)
  rw [cdvCount_def] at hpos
  obtain ⟨v, hv, _⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  exact ⟨v, hv⟩

theorem ColoringRealizes.isBColoring {G : SimpleGraph V} {k : ℕ} {c : G.Coloring (Fin k)}
    {s : Fin k → ℕ} (hs : ∀ i, 1 ≤ s i) (hc : ColoringRealizes G c s) :
    IsBColoring G c := by
  rw [isBColoring_iff]
  intro a _
  have hpos : 0 < cdvCount G c a := Nat.lt_of_lt_of_le (hs a) ((coloringRealizes_iff.mp hc) a)
  rw [cdvCount_def] at hpos
  exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)

/-- A graph `G` **realizes** the finite sequence `s : Fin k → ℕ` if some `Fin k`-coloring realizes
`s`. -/
def RealizesFinSeq (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ) : Prop :=
  ∃ c : G.Coloring (Fin k), ColoringRealizes G c s

lemma realizesFinSeq_def (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ) :
    RealizesFinSeq G s = (∃ c : G.Coloring (Fin k), ColoringRealizes G c s) := by rfl

@[simp, grind =]
lemma realizesFinSeq_iff {G : SimpleGraph V} {k : ℕ} {s : Fin k → ℕ} :
    RealizesFinSeq G s ↔ ∃ c : G.Coloring (Fin k), ColoringRealizes G c s := by rfl

theorem RealizesFinSeq.mono {G : SimpleGraph V} {k : ℕ} {s t : Fin k → ℕ}
    (hst : s ≤ t) (ht : RealizesFinSeq G t) : RealizesFinSeq G s := by
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp ht
  exact realizesFinSeq_iff.mpr ⟨c, hc.mono hst⟩

theorem iso_realizesFinSeq_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} (s : Fin k → ℕ) :
    RealizesFinSeq G s ↔ RealizesFinSeq H s := by
  simp only [realizesFinSeq_iff, coloringRealizes_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c.comap f.symm.toHom, fun i ↦ ?_⟩
    rw [iso_cdvCount_comap_eq f.symm]
    exact hc i
  · rintro ⟨c, hc⟩
    refine ⟨c.comap f.toHom, fun i ↦ ?_⟩
    rw [iso_cdvCount_comap_eq f]
    exact hc i

/-- A realization of a valid finite sequence `s` is **maximal** if `G` does not realize any valid
sequence `t` strictly dominating `s` (`s < t`, meaning `s ≤ t ∧ s ≠ t`). -/
def IsMaximalRealization (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ) : Prop :=
  IsValidFinSeq s ∧ RealizesFinSeq G s ∧
    ∀ t : Fin k → ℕ, IsValidFinSeq t → s < t → ¬ RealizesFinSeq G t

lemma isMaximalRealization_def (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ) :
    IsMaximalRealization G s = (IsValidFinSeq s ∧ RealizesFinSeq G s ∧
      ∀ t : Fin k → ℕ, IsValidFinSeq t → s < t → ¬ RealizesFinSeq G t) := by rfl

@[simp, grind =]
lemma isMaximalRealization_iff {G : SimpleGraph V} {k : ℕ} {s : Fin k → ℕ} :
    IsMaximalRealization G s ↔ IsValidFinSeq s ∧ RealizesFinSeq G s ∧
      ∀ t : Fin k → ℕ, IsValidFinSeq t → s < t → ¬ RealizesFinSeq G t := by rfl

/-- A valid finite sequence `s` is a **minimal non-realization** if `G` does not realize `s`, but
does realize every valid sequence `t < s`. -/
def IsMinimalNonRealization (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ) : Prop :=
  IsValidFinSeq s ∧ ¬ RealizesFinSeq G s ∧
    ∀ t : Fin k → ℕ, IsValidFinSeq t → t < s → RealizesFinSeq G t

lemma isMinimalNonRealization_def (G : SimpleGraph V) {k : ℕ} (s : Fin k → ℕ) :
    IsMinimalNonRealization G s = (IsValidFinSeq s ∧ ¬ RealizesFinSeq G s ∧
      ∀ t : Fin k → ℕ, IsValidFinSeq t → t < s → RealizesFinSeq G t) := by rfl

@[simp, grind =]
lemma isMinimalNonRealization_iff {G : SimpleGraph V} {k : ℕ} {s : Fin k → ℕ} :
    IsMinimalNonRealization G s ↔ IsValidFinSeq s ∧ ¬ RealizesFinSeq G s ∧
      ∀ t : Fin k → ℕ, IsValidFinSeq t → t < s → RealizesFinSeq G t := by rfl

/-- A graph `G` **realizes** an infinite sequence `s : ℕ → ℕ` if it realizes its `k`-term prefix
for at least one integer `k ≥ 1`. -/
def RealizesInfSeq (G : SimpleGraph V) (s : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ RealizesFinSeq G (prefixSeq s k)

lemma realizesInfSeq_def (G : SimpleGraph V) (s : ℕ → ℕ) :
    RealizesInfSeq G s = (∃ k : ℕ, 0 < k ∧ RealizesFinSeq G (prefixSeq s k)) := by rfl

@[simp, grind =]
lemma realizesInfSeq_iff {G : SimpleGraph V} {s : ℕ → ℕ} :
    RealizesInfSeq G s ↔ ∃ k : ℕ, 0 < k ∧ RealizesFinSeq G (prefixSeq s k) := by rfl

theorem RealizesInfSeq.mono {G : SimpleGraph V} {s t : ℕ → ℕ}
    (hst : s ≤ t) (ht : RealizesInfSeq G t) : RealizesInfSeq G s := by
  obtain ⟨k, hk, hreal⟩ := realizesInfSeq_iff.mp ht
  exact realizesInfSeq_iff.mpr ⟨k, hk, hreal.mono (fun i ↦ hst i.1)⟩

theorem iso_realizesInfSeq_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (s : ℕ → ℕ) :
    RealizesInfSeq G s ↔ RealizesInfSeq H s := by
  simp only [realizesInfSeq_iff]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦ iso_realizesFinSeq_iff f (prefixSeq s k)

/-- The **$S$-spectrum** of `G`: the set of positive integers `k` for which `G` realizes the
`k`-term prefix of `s`. -/
def seqSpectrum (G : SimpleGraph V) (s : ℕ → ℕ) : Set ℕ :=
  {k : ℕ | 0 < k ∧ RealizesFinSeq G (prefixSeq s k)}

lemma seqSpectrum_def (G : SimpleGraph V) (s : ℕ → ℕ) :
    seqSpectrum G s = {k : ℕ | 0 < k ∧ RealizesFinSeq G (prefixSeq s k)} := by rfl

@[simp, grind =]
lemma mem_seqSpectrum_iff {G : SimpleGraph V} {s : ℕ → ℕ} {k : ℕ} :
    k ∈ seqSpectrum G s ↔ 0 < k ∧ RealizesFinSeq G (prefixSeq s k) := by rfl

theorem RealizesInfSeq.nonempty_seqSpectrum {G : SimpleGraph V} {s : ℕ → ℕ}
    (h : RealizesInfSeq G s) : (seqSpectrum G s).Nonempty := by
  rw [realizesInfSeq_iff] at h
  exact h

theorem seqSpectrum_mono_antitone {G : SimpleGraph V} {s t : ℕ → ℕ} (hst : s ≤ t) :
    seqSpectrum G t ⊆ seqSpectrum G s := by
  intro k hk
  rw [mem_seqSpectrum_iff] at hk ⊢
  exact ⟨hk.1, hk.2.mono (fun i ↦ hst i.1)⟩

theorem mem_seqSpectrum_le_card [Finite V] {G : SimpleGraph V} {s : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) {k : ℕ} (hk : k ∈ seqSpectrum G s) : k ≤ Nat.card V := by
  rw [mem_seqSpectrum_iff, realizesFinSeq_iff] at hk
  rcases hk with ⟨_, c, hc⟩
  have hsurj := hc.surjective (fun i ↦ hs i.1)
  simpa using Nat.card_le_card_of_surjective c hsurj

theorem bddAbove_seqSpectrum [Finite V] (G : SimpleGraph V) {s : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) : BddAbove (seqSpectrum G s) :=
  ⟨Nat.card V, fun _ hk ↦ mem_seqSpectrum_le_card hs hk⟩

/-- The minimum element $\chi_S(G)$ of the `S`-spectrum of `G` (defaults to `0` when the
`S`-spectrum is empty). -/
noncomputable def seqChromaticNumber (G : SimpleGraph V) (s : ℕ → ℕ) : ℕ :=
  sInf (seqSpectrum G s)

lemma seqChromaticNumber_def (G : SimpleGraph V) (s : ℕ → ℕ) :
    seqChromaticNumber G s = sInf (seqSpectrum G s) := by rfl

/-- The maximum element $\varphi_S(G)$ of the `S`-spectrum of `G` (defaults to `0` when the
`S`-spectrum is empty). -/
noncomputable def seqBChromaticNumber (G : SimpleGraph V) (s : ℕ → ℕ) : ℕ :=
  sSup (seqSpectrum G s)

lemma seqBChromaticNumber_def (G : SimpleGraph V) (s : ℕ → ℕ) :
    seqBChromaticNumber G s = sSup (seqSpectrum G s) := by rfl

theorem iso_seqSpectrum_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (s : ℕ → ℕ) :
    seqSpectrum G s = seqSpectrum H s := by
  ext k
  simp only [mem_seqSpectrum_iff, iso_realizesFinSeq_iff f]

theorem iso_seqChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (s : ℕ → ℕ) :
    seqChromaticNumber G s = seqChromaticNumber H s := by
  simp only [seqChromaticNumber_def, iso_seqSpectrum_eq f]

theorem iso_seqBChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (s : ℕ → ℕ) :
    seqBChromaticNumber G s = seqBChromaticNumber H s := by
  simp only [seqBChromaticNumber_def, iso_seqSpectrum_eq f]

theorem le_seqBChromaticNumber [Finite V] {G : SimpleGraph V} {s : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) {k : ℕ} (hk : k ∈ seqSpectrum G s) :
    k ≤ seqBChromaticNumber G s := by
  rw [seqBChromaticNumber_def]
  exact le_csSup (bddAbove_seqSpectrum G hs) hk

theorem seqBChromaticNumber_le_of_forall {G : SimpleGraph V} {s : ℕ → ℕ} {b : ℕ}
    (h : ∀ k : ℕ, b < k → ¬ RealizesFinSeq G (prefixSeq s k)) :
    seqBChromaticNumber G s ≤ b := by
  rw [seqBChromaticNumber_def]
  refine csSup_le' ?_
  rintro k hk
  rw [mem_seqSpectrum_iff] at hk
  by_contra! hlt
  exact h k hlt hk.2

theorem seqBChromaticNumber_mem_seqSpectrum [Finite V] {G : SimpleGraph V} {s : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hreal : RealizesInfSeq G s) :
    seqBChromaticNumber G s ∈ seqSpectrum G s := by
  rw [seqBChromaticNumber_def]
  exact Nat.sSup_mem hreal.nonempty_seqSpectrum (bddAbove_seqSpectrum G hs)

theorem seqChromaticNumber_mem_seqSpectrum {G : SimpleGraph V} {s : ℕ → ℕ}
    (hreal : RealizesInfSeq G s) :
    seqChromaticNumber G s ∈ seqSpectrum G s := by
  rw [seqChromaticNumber_def]
  exact Nat.sInf_mem hreal.nonempty_seqSpectrum

theorem seqChromaticNumber_le_of_mem {G : SimpleGraph V} {s : ℕ → ℕ} {k : ℕ}
    (hk : k ∈ seqSpectrum G s) :
    seqChromaticNumber G s ≤ k := by
  rw [seqChromaticNumber_def]
  exact Nat.sInf_le hk

theorem seqChromaticNumber_le_seqBChromaticNumber [Finite V] {G : SimpleGraph V} {s : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) (hreal : RealizesInfSeq G s) :
    seqChromaticNumber G s ≤ seqBChromaticNumber G s :=
  Nat.sInf_le (seqBChromaticNumber_mem_seqSpectrum hs hreal)

end BColoring

/-! ### 3. Degree Counts `n_k(G)` and Sequential `m`-Degree `m_S(G)` -/

section MDegree

variable {V W : Type*}

/-- Number of vertices of `G` with degree at least `k - 1`, denoted `n_k(G)` in the paper. -/
noncomputable def numDegGe (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ({v : V | k - 1 ≤ (G.neighborSet v).ncard}).ncard

lemma numDegGe_def (G : SimpleGraph V) (k : ℕ) :
    numDegGe G k = ({v : V | k - 1 ≤ (G.neighborSet v).ncard}).ncard := by rfl

theorem numDegGe_eq_finset_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    numDegGe G k = (Finset.univ.filter fun v : V ↦ k - 1 ≤ G.degree v).card := by
  rw [numDegGe_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [SimpleGraph.ncard_neighborSet]

theorem numDegGe_le_card [Finite V] (G : SimpleGraph V) (k : ℕ) :
    numDegGe G k ≤ Nat.card V := by
  rw [numDegGe_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

theorem numDegGe_anti (G : SimpleGraph V) [Finite V] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    numDegGe G k₂ ≤ numDegGe G k₁ := by
  rw [numDegGe_def, numDegGe_def]
  refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
  exact le_trans (Nat.sub_le_sub_right hle 1) hv

theorem iso_numDegGe_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) :
    numDegGe G k = numDegGe H k := by
  simp only [numDegGe_def]
  refine Set.ncard_congr (fun v _ ↦ f v) ?_ (fun _ _ _ _ h ↦ f.injective h) ?_
  · intro v hv
    have heq : (G.neighborSet v).ncard = (H.neighborSet (f v)).ncard :=
      Set.ncard_congr (fun u _ ↦ f u) (fun _ hu ↦ f.map_adj_iff.mpr hu)
        (fun _ _ _ _ h ↦ f.injective h)
        (fun w hw ↦ ⟨f.symm w, f.map_adj_iff.mp (by simpa using hw), by simp⟩)
    simpa [Set.mem_ofPred_eq, heq] using hv
  · intro w hw
    have heq : (G.neighborSet (f.symm w)).ncard = (H.neighborSet w).ncard :=
      Set.ncard_congr (fun u _ ↦ f u)
        (fun u hu ↦ by simpa using f.map_adj_iff.mpr hu)
        (fun _ _ _ _ h ↦ f.injective h)
        (fun y hy ↦ ⟨f.symm y, f.map_adj_iff.mp (by simpa using hy), by simp⟩)
    refine ⟨f.symm w, ?_, by simp⟩
    simpa [Set.mem_ofPred_eq, heq] using hw

/-- The **sequential `m`-degree** $m_S(G) = \max\{k \ge 1 : \sum_{i=1}^k s_i \le n_k(G)\}$
(defaults to `0` if the set is empty, i.e., if `s 0 > |V|`). -/
noncomputable def seqMDegree (G : SimpleGraph V) (s : ℕ → ℕ) : ℕ :=
  sSup {k : ℕ | 0 < k ∧ (∑ i ∈ Finset.range k, s i) ≤ numDegGe G k}

lemma seqMDegree_def (G : SimpleGraph V) (s : ℕ → ℕ) :
    seqMDegree G s =
      sSup {k : ℕ | 0 < k ∧ (∑ i ∈ Finset.range k, s i) ≤ numDegGe G k} := by rfl

theorem bddAbove_seqMDegreeSet [Finite V] (G : SimpleGraph V) {s : ℕ → ℕ}
    (hs : ∀ i, 1 ≤ s i) :
    BddAbove {k : ℕ | 0 < k ∧ (∑ i ∈ Finset.range k, s i) ≤ numDegGe G k} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨_, hsum⟩
  have hle : k ≤ ∑ i ∈ Finset.range k, s i := by
    calc k = ∑ _ ∈ Finset.range k, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range k, s i := Finset.sum_le_sum fun i _ ↦ hs i
  exact le_trans hle (hsum.trans (numDegGe_le_card G k))

theorem le_seqMDegree [Finite V] {G : SimpleGraph V} {s : ℕ → ℕ} (hs : ∀ i, 1 ≤ s i)
    {k : ℕ} (hk : 0 < k) (hsum : (∑ i ∈ Finset.range k, s i) ≤ numDegGe G k) :
    k ≤ seqMDegree G s := by
  rw [seqMDegree_def]
  exact le_csSup (bddAbove_seqMDegreeSet G hs) ⟨hk, hsum⟩

theorem seqMDegree_le_of_lt {G : SimpleGraph V} {s : ℕ → ℕ} {b : ℕ}
    (h : ∀ k : ℕ, b < k → numDegGe G k < ∑ i ∈ Finset.range k, s i) :
    seqMDegree G s ≤ b := by
  rw [seqMDegree_def]
  refine csSup_le' ?_
  rintro k ⟨_, hsum⟩
  by_contra! hlt
  exact Nat.not_le_of_lt (h k hlt) hsum

theorem iso_seqMDegree_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (s : ℕ → ℕ) :
    seqMDegree G s = seqMDegree H s := by
  simp only [seqMDegree_def, iso_numDegGe_eq f]

end MDegree

end Papers.arxiv_2609_08484
