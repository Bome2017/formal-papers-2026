module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Dedup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Position Counter Automaton Construction for Flat C-Regexes

This module constructs the Glushkov / position symbolic counter automaton `positionCA B r` of a
flat c-regex `r` (`main.tex:613-766`, following Gelade–Gyssens–Martens 2012 and Holík et al.
2023) and establishes its structural, language, and replication properties.

## Main definitions

- `CRegex.Pos`, `CRegex.PosState`, `CRegex.CounterVar`: computable position states (cardinality
  `|r|_Σ + 1`) and counter variables of a c-regex `r`.
- `CRegex.nullable`, `CRegex.firstList`, `CRegex.lastList`, `CRegex.owner`, `CRegex.effLow`,
  `CRegex.effHigh`, `CRegex.followList`: Glushkov functions and counter-scope ownership.
- `CRegex.positionCA`: the computable symbolic position counter automaton of `r`.

## Main results

- `CRegex.card_posState`: the position CA has `|r|_Σ + 1` states (`main.tex:619-620`, `762-763`).
- `CRegex.positionCA_transitions_length_le`: the position CA has at most `3 * (|r|_Σ + 1)^2`
  transitions (`main.tex:620-621`, `1187-1192`).
- `CRegex.positionCA_inScope_iff`: exact equality of the inductive counter scope
  (`main.tex:625-631`) with syntactic counter ownership for flat c-regexes.
- `CRegex.positionCA_isFlat`, `CRegex.positionCA_transitionProperty`,
  `CRegex.positionCA_scopeProperty`: flatness and Properties 1–2 (`main.tex:656-681`).
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib Cslib.Automata

universe u v

namespace CRegex

variable {A : Type u} {P : Type v}

/-! ### Positions, Counter Variables, and Glushkov Functions -/

/-- Predicate occurrences (positions) in a c-regex `r`. -/
@[expose]
def Pos : CRegex P → Type
  | .eps => Empty
  | .pred _ => Unit
  | .concat r₁ r₂ => Pos r₁ ⊕ Pos r₂
  | .alt r₁ r₂ => Pos r₁ ⊕ Pos r₂
  | .star r => Pos r
  | .plus r => Pos r
  | .opt r => Pos r
  | .count r _ _ _ => Pos r

/-- Computable `DecidableEq` on `Pos r`. -/
instance instDecidableEqPos : (r : CRegex P) → DecidableEq (Pos r)
  | .eps => inferInstanceAs (DecidableEq Empty)
  | .pred _ => inferInstanceAs (DecidableEq Unit)
  | .concat r₁ r₂ =>
    let _ := instDecidableEqPos r₁
    let _ := instDecidableEqPos r₂
    inferInstanceAs (DecidableEq (Pos r₁ ⊕ Pos r₂))
  | .alt r₁ r₂ =>
    let _ := instDecidableEqPos r₁
    let _ := instDecidableEqPos r₂
    inferInstanceAs (DecidableEq (Pos r₁ ⊕ Pos r₂))
  | .star r => instDecidableEqPos r
  | .plus r => instDecidableEqPos r
  | .opt r => instDecidableEqPos r
  | .count r _ _ _ => instDecidableEqPos r

/-- Computable `Fintype` on `Pos r`. -/
instance instFintypePos : (r : CRegex P) → Fintype (Pos r)
  | .eps => inferInstanceAs (Fintype Empty)
  | .pred _ => inferInstanceAs (Fintype Unit)
  | .concat r₁ r₂ =>
    let _ := instFintypePos r₁
    let _ := instFintypePos r₂
    inferInstanceAs (Fintype (Pos r₁ ⊕ Pos r₂))
  | .alt r₁ r₂ =>
    let _ := instFintypePos r₁
    let _ := instFintypePos r₂
    inferInstanceAs (Fintype (Pos r₁ ⊕ Pos r₂))
  | .star r => instFintypePos r
  | .plus r => instFintypePos r
  | .opt r => instFintypePos r
  | .count r _ _ _ => instFintypePos r

/-- Complete duplicate-free list of all positions of `r`. -/
@[expose]
def allPosList : (r : CRegex P) → List (Pos r)
  | .eps => []
  | .pred _ => [()]
  | .concat r₁ r₂ => (allPosList r₁).map Sum.inl ++ (allPosList r₂).map Sum.inr
  | .alt r₁ r₂ => (allPosList r₁).map Sum.inl ++ (allPosList r₂).map Sum.inr
  | .star r => allPosList r
  | .plus r => allPosList r
  | .opt r => allPosList r
  | .count r _ _ _ => allPosList r

theorem mem_allPosList (r : CRegex P) (p : Pos r) : p ∈ allPosList r := by
  induction r with
  | eps => exact p.elim
  | pred _ =>
    cases p
    change () ∈ [()]
    simp
  | concat r₁ r₂ ih₁ ih₂ =>
    cases p with
    | inl p₁ => exact List.mem_append_left _ (List.mem_map_of_mem (ih₁ p₁))
    | inr p₂ => exact List.mem_append_right _ (List.mem_map_of_mem (ih₂ p₂))
  | alt r₁ r₂ ih₁ ih₂ =>
    cases p with
    | inl p₁ => exact List.mem_append_left _ (List.mem_map_of_mem (ih₁ p₁))
    | inr p₂ => exact List.mem_append_right _ (List.mem_map_of_mem (ih₂ p₂))
  | star _ ih | plus _ ih | opt _ ih | count _ _ _ _ ih => exact ih p

theorem nodup_allPosList (r : CRegex P) : (allPosList r).Nodup := by
  induction r with
  | eps => exact List.nodup_nil
  | pred _ => exact List.nodup_singleton ()
  | concat r₁ r₂ ih₁ ih₂ | alt r₁ r₂ ih₁ ih₂ =>
    change ((allPosList r₁).map Sum.inl ++ (allPosList r₂).map Sum.inr).Nodup
    rw [List.nodup_append]
    refine ⟨ih₁.map Sum.inl_injective, ih₂.map Sum.inr_injective, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    cases hxy
  | star _ ih | plus _ ih | opt _ ih | count _ _ _ _ ih => exact ih

theorem length_allPosList (r : CRegex P) : (allPosList r).length = r.predCount := by
  induction r with
  | eps => rfl
  | pred _ => rfl
  | concat r₁ r₂ ih₁ ih₂ | alt r₁ r₂ ih₁ ih₂ =>
    change ((allPosList r₁).map Sum.inl ++ (allPosList r₂).map Sum.inr).length =
      r₁.predCount + r₂.predCount
    simp [ih₁, ih₂]
  | star _ ih | plus _ ih | opt _ ih | count _ _ _ _ ih => exact ih

/-- Number of positions equals `|r|_Σ` (`main.tex:404`). -/
theorem card_pos (r : CRegex P) : Fintype.card (Pos r) = r.predCount := by
  induction r with
  | eps =>
    change Fintype.card Empty = 0
    simp
  | pred _ =>
    change Fintype.card Unit = 1
    simp
  | concat r₁ r₂ ih₁ ih₂ =>
    change Fintype.card (Pos r₁ ⊕ Pos r₂) = r₁.predCount + r₂.predCount
    rw [Fintype.card_sum, ih₁, ih₂]
  | alt r₁ r₂ ih₁ ih₂ =>
    change Fintype.card (Pos r₁ ⊕ Pos r₂) = r₁.predCount + r₂.predCount
    rw [Fintype.card_sum, ih₁, ih₂]
  | star _ ih | plus _ ih | opt _ ih | count _ _ _ _ ih => exact ih

/-- States of the position CA: `none` is the initial state `q_init`, and `some p` is the state
for predicate occurrence `p` (`main.tex:619-620`, `762-763`). -/
abbrev PosState (r : CRegex P) := Option (Pos r)

/-- Computable complete duplicate-free list of all states of `positionCA B r`. -/
@[expose]
def allPosStateList (r : CRegex P) : List (PosState r) :=
  none :: (allPosList r).map some

theorem mem_allPosStateList (r : CRegex P) (q : PosState r) : q ∈ allPosStateList r := by
  cases q with
  | none => simp [allPosStateList]
  | some p => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_allPosList r p))

theorem nodup_allPosStateList (r : CRegex P) : (allPosStateList r).Nodup := by
  rw [allPosStateList, List.nodup_cons]
  refine ⟨?_, (nodup_allPosList r).map (Option.some_injective _)⟩
  simp only [List.mem_map]
  rintro ⟨p, _, hp⟩
  cases hp

theorem length_allPosStateList (r : CRegex P) : (allPosStateList r).length = r.predCount + 1 := by
  simp [allPosStateList, length_allPosList]

/-- The position CA has `|r|_Σ + 1` states (`main.tex:619-620`, `762-763`). -/
theorem card_posState (r : CRegex P) : Fintype.card (PosState r) = r.predCount + 1 := by
  rw [Fintype.card_option, card_pos]

/-- Counter variables of a c-regex `r`, one per counting subexpression. -/
@[expose]
def CounterVar : CRegex P → Type
  | .eps => Empty
  | .pred _ => Empty
  | .concat r₁ r₂ => CounterVar r₁ ⊕ CounterVar r₂
  | .alt r₁ r₂ => CounterVar r₁ ⊕ CounterVar r₂
  | .star r => CounterVar r
  | .plus r => CounterVar r
  | .opt r => CounterVar r
  | .count r _ _ _ => Unit ⊕ CounterVar r

/-- Computable `DecidableEq` on `CounterVar r`. -/
instance instDecidableEqCounterVar : (r : CRegex P) → DecidableEq (CounterVar r)
  | .eps => inferInstanceAs (DecidableEq Empty)
  | .pred _ => inferInstanceAs (DecidableEq Empty)
  | .concat r₁ r₂ =>
    let _ := instDecidableEqCounterVar r₁
    let _ := instDecidableEqCounterVar r₂
    inferInstanceAs (DecidableEq (CounterVar r₁ ⊕ CounterVar r₂))
  | .alt r₁ r₂ =>
    let _ := instDecidableEqCounterVar r₁
    let _ := instDecidableEqCounterVar r₂
    inferInstanceAs (DecidableEq (CounterVar r₁ ⊕ CounterVar r₂))
  | .star r => instDecidableEqCounterVar r
  | .plus r => instDecidableEqCounterVar r
  | .opt r => instDecidableEqCounterVar r
  | .count r _ _ _ =>
    let _ := instDecidableEqCounterVar r
    inferInstanceAs (DecidableEq (Unit ⊕ CounterVar r))

/-- Computable `Fintype` on `CounterVar r`. -/
instance instFintypeCounterVar : (r : CRegex P) → Fintype (CounterVar r)
  | .eps => inferInstanceAs (Fintype Empty)
  | .pred _ => inferInstanceAs (Fintype Empty)
  | .concat r₁ r₂ =>
    let _ := instFintypeCounterVar r₁
    let _ := instFintypeCounterVar r₂
    inferInstanceAs (Fintype (CounterVar r₁ ⊕ CounterVar r₂))
  | .alt r₁ r₂ =>
    let _ := instFintypeCounterVar r₁
    let _ := instFintypeCounterVar r₂
    inferInstanceAs (Fintype (CounterVar r₁ ⊕ CounterVar r₂))
  | .star r => instFintypeCounterVar r
  | .plus r => instFintypeCounterVar r
  | .opt r => instFintypeCounterVar r
  | .count r _ _ _ =>
    let _ := instFintypeCounterVar r
    inferInstanceAs (Fintype (Unit ⊕ CounterVar r))

theorem isEmpty_counterVar_of_height_zero {r : CRegex P} (h : r.countingHeight = 0) :
    IsEmpty (CounterVar r) := by
  induction r with
  | eps => exact inferInstanceAs (IsEmpty Empty)
  | pred _ => exact inferInstanceAs (IsEmpty Empty)
  | concat r₁ r₂ ih₁ ih₂ =>
    simp only [countingHeight_concat] at h
    have h₁ : r₁.countingHeight = 0 := by omega
    have h₂ : r₂.countingHeight = 0 := by omega
    exact ⟨fun c ↦ c.elim (ih₁ h₁).false (ih₂ h₂).false⟩
  | alt r₁ r₂ ih₁ ih₂ =>
    simp only [countingHeight_alt] at h
    have h₁ : r₁.countingHeight = 0 := by omega
    have h₂ : r₂.countingHeight = 0 := by omega
    exact ⟨fun c ↦ c.elim (ih₁ h₁).false (ih₂ h₂).false⟩
  | star _ ih | plus _ ih | opt _ ih => exact ih h
  | count _ _ _ _ => simp [countingHeight_count] at h

/-- Predicate label `σ` attached to position `p` of `r`. -/
@[expose]
def predOf : (r : CRegex P) → Pos r → P
  | .eps, p => p.elim
  | .pred σ, _ => σ
  | .concat r₁ r₂, p => p.elim (predOf r₁) (predOf r₂)
  | .alt r₁ r₂, p => p.elim (predOf r₁) (predOf r₂)
  | .star r, p => predOf r p
  | .plus r, p => predOf r p
  | .opt r, p => predOf r p
  | .count r _ _ _, p => predOf r p

/-- Nullability predicate: `nullable r = true` iff `ε ∈ L(r)`. -/
@[expose]
def nullable : CRegex P → Bool
  | .eps => true
  | .pred _ => false
  | .concat r₁ r₂ => nullable r₁ && nullable r₂
  | .alt r₁ r₂ => nullable r₁ || nullable r₂
  | .star _ => true
  | .plus r => nullable r
  | .opt _ => true
  | .count r l _ _ => decide (l = 0) || nullable r

@[simp] theorem nullable_eps : nullable (.eps : CRegex P) = true := rfl
@[simp] theorem nullable_pred (σ : P) : nullable (.pred σ) = false := rfl
@[simp] theorem nullable_concat (r₁ r₂ : CRegex P) :
    nullable (.concat r₁ r₂) = (nullable r₁ && nullable r₂) := rfl
@[simp] theorem nullable_alt (r₁ r₂ : CRegex P) :
    nullable (.alt r₁ r₂) = (nullable r₁ || nullable r₂) := rfl
@[simp] theorem nullable_star (r : CRegex P) : nullable (.star r) = true := rfl
@[simp] theorem nullable_plus (r : CRegex P) : nullable (.plus r) = nullable r := rfl
@[simp] theorem nullable_opt (r : CRegex P) : nullable (.opt r) = true := rfl
@[simp] theorem nullable_count (r : CRegex P) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) :
    nullable (.count r l h hlh) = (decide (l = 0) || nullable r) := rfl

theorem nil_mem_pow_iff {L : Language A} {i : ℕ} :
    [] ∈ L ^ i ↔ i = 0 ∨ [] ∈ L := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Language.mem_mul]
    constructor
    · rintro ⟨u, _, v, hv, heq⟩
      have hv0 : v = [] := (List.append_eq_nil_iff.mp heq).2
      subst hv0
      exact Or.inr hv
    · rintro (h | h)
      · cases h
      · exact ⟨[], ih.mpr (Or.inr h), [], h, rfl⟩

/-- `nullable r = true` iff the empty string belongs to `L(r)`. -/
theorem nullable_iff_nil_mem (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    nullable r = true ↔ [] ∈ r.language B := by
  induction r with
  | eps => simp [nullable]
  | pred σ =>
    simp only [nullable, language_pred, Bool.false_eq_true, false_iff]
    rintro ⟨a, _, ha⟩
    cases ha
  | concat r₁ r₂ ih₁ ih₂ =>
    simp only [nullable, Bool.and_eq_true, ih₁, ih₂, language_concat, Language.mem_mul]
    constructor
    · rintro ⟨h₁, h₂⟩; exact ⟨[], h₁, [], h₂, rfl⟩
    · rintro ⟨u, hu, v, hv, heq⟩
      have hu0 : u = [] := (List.append_eq_nil_iff.mp heq).1
      have hv0 : v = [] := (List.append_eq_nil_iff.mp heq).2
      subst hu0; subst hv0; exact ⟨hu, hv⟩
  | alt r₁ r₂ ih₁ ih₂ =>
    simp [nullable, Bool.or_eq_true, ih₁, ih₂, Language.mem_add]
  | star r _ =>
    simp [nullable, Language.nil_mem_kstar]
  | plus r ih =>
    simp only [nullable, ih, mem_language_plus_iff]
    constructor
    · intro h; exact ⟨1, le_rfl, by simpa using h⟩
    · rintro ⟨i, hi, h⟩
      rcases nil_mem_pow_iff.mp h with rfl | hnil
      · omega
      · exact hnil
  | opt r _ =>
    simp [nullable, Language.mem_add]
  | count r l h hlh ih =>
    simp only [nullable, Bool.or_eq_true, decide_eq_true_eq, ih, mem_language_count_iff]
    constructor
    · rintro (rfl | hnil)
      · exact ⟨0, le_rfl, hlh, by simp⟩
      · exact ⟨l, le_rfl, hlh, nil_mem_pow_iff.mpr (Or.inr hnil)⟩
    · rintro ⟨i, hli, _, hpow⟩
      rcases nil_mem_pow_iff.mp hpow with rfl | hnil
      · exact Or.inl (Nat.eq_zero_of_le_zero hli)
      · exact Or.inr hnil

/-- Raw lower bound `l` of counter variable `c`. -/
@[expose]
def rawLow : (r : CRegex P) → CounterVar r → ℕ
  | .eps, c => c.elim
  | .pred _, c => c.elim
  | .concat r₁ r₂, c => c.elim (rawLow r₁) (rawLow r₂)
  | .alt r₁ r₂, c => c.elim (rawLow r₁) (rawLow r₂)
  | .star r, c => rawLow r c
  | .plus r, c => rawLow r c
  | .opt r, c => rawLow r c
  | .count r l _ _, c => c.elim (fun _ ↦ l) (rawLow r)

/-- Raw upper bound `h` of counter variable `c`. -/
@[expose]
def rawHigh : (r : CRegex P) → CounterVar r → ℕ∞
  | .eps, c => c.elim
  | .pred _, c => c.elim
  | .concat r₁ r₂, c => c.elim (rawHigh r₁) (rawHigh r₂)
  | .alt r₁ r₂, c => c.elim (rawHigh r₁) (rawHigh r₂)
  | .star r, c => rawHigh r c
  | .plus r, c => rawHigh r c
  | .opt r, c => rawHigh r c
  | .count r _ h _, c => c.elim (fun _ ↦ h) (rawHigh r)

/-- Effective lower bound of counter variable `c`: `0` when the counted subexpression `s` is
nullable, and `l` otherwise. -/
@[expose]
def effLow : (r : CRegex P) → CounterVar r → ℕ
  | .eps, c => c.elim
  | .pred _, c => c.elim
  | .concat r₁ r₂, c => c.elim (effLow r₁) (effLow r₂)
  | .alt r₁ r₂, c => c.elim (effLow r₁) (effLow r₂)
  | .star r, c => effLow r c
  | .plus r, c => effLow r c
  | .opt r, c => effLow r c
  | .count r l _ _, c => c.elim (fun _ ↦ if nullable r then 0 else l) (effLow r)

/-- Effective upper bound of counter variable `c` (equals `rawHigh`). -/
@[expose]
def effHigh (r : CRegex P) (c : CounterVar r) : ℕ∞ := rawHigh r c

@[simp] theorem effLow_count_inl (r : CRegex P) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) :
    effLow (.count r l h hlh) (Sum.inl ()) = if nullable r then 0 else l := rfl

theorem effLow_le_rawLow (r : CRegex P) (c : CounterVar r) : effLow r c ≤ rawLow r c := by
  induction r with
  | eps | pred _ => exact c.elim
  | concat _ _ ih₁ ih₂ | alt _ _ ih₁ ih₂ =>
    cases c with
    | inl c => exact ih₁ c
    | inr c => exact ih₂ c
  | star _ ih | plus _ ih | opt _ ih => exact ih c
  | count r l _ _ ih =>
    cases c with
    | inl _ =>
      change (if nullable r then 0 else l) ≤ l
      split_ifs <;> omega
    | inr c => exact ih c

theorem rawLow_le_rawHigh (r : CRegex P) (c : CounterVar r) : (rawLow r c : ℕ∞) ≤ rawHigh r c := by
  induction r with
  | eps | pred _ => exact c.elim
  | concat _ _ ih₁ ih₂ | alt _ _ ih₁ ih₂ =>
    cases c with
    | inl c => exact ih₁ c
    | inr c => exact ih₂ c
  | star _ ih | plus _ ih | opt _ ih => exact ih c
  | count _ _ _ hlh ih =>
    cases c with
    | inl _ => exact hlh
    | inr c => exact ih c

theorem effLow_le_effHigh (r : CRegex P) (c : CounterVar r) :
    (effLow r c : ℕ∞) ≤ effHigh r c :=
  le_trans (by exact_mod_cast effLow_le_rawLow r c) (rawLow_le_rawHigh r c)

private theorem enat_coe_le {a b : ℕ} (h : a ≤ b) : (a : ℕ∞) ≤ (b : ℕ∞) := by
  exact_mod_cast h

theorem rawHigh_le_maxFiniteBound {r : CRegex P} (c : CounterVar r) (hfin : rawHigh r c ≠ ⊤) :
    rawHigh r c ≤ (r.maxFiniteBound : ℕ∞) := by
  induction r with
  | eps | pred _ => exact c.elim
  | concat r₁ r₂ ih₁ ih₂ | alt r₁ r₂ ih₁ ih₂ =>
    cases c with
    | inl c₁ =>
      exact le_trans (ih₁ c₁ hfin) (enat_coe_le (le_max_left r₁.maxFiniteBound r₂.maxFiniteBound))
    | inr c₂ =>
      exact le_trans (ih₂ c₂ hfin) (enat_coe_le (le_max_right r₁.maxFiniteBound r₂.maxFiniteBound))
  | star _ ih | plus _ ih | opt _ ih => exact ih c hfin
  | count r l h hlh ih =>
    cases c with
    | inl _ =>
      cases h with
      | top => exact absurd rfl hfin
      | coe n =>
        change (n : ℕ∞) ≤ ((max (maxFiniteBound r) (max l n) : ℕ) : ℕ∞)
        exact enat_coe_le (le_trans (le_max_right l n)
          (le_max_right (maxFiniteBound r) (max l n)))
    | inr c' =>
      refine le_trans (ih c' hfin) ?_
      change (maxFiniteBound r : ℕ∞) ≤ ((max (maxFiniteBound r) _ : ℕ) : ℕ∞)
      exact enat_coe_le (le_max_left _ _)

theorem allFiniteBounds_effHigh_ne_top {r : CRegex P} (hfin : r.AllFiniteBounds)
    (c : CounterVar r) : effHigh r c ≠ ⊤ := by
  induction r with
  | eps | pred _ => exact c.elim
  | concat _ _ ih₁ ih₂ | alt _ _ ih₁ ih₂ =>
    cases c with
    | inl c₁ => exact ih₁ hfin.1 c₁
    | inr c₂ => exact ih₂ hfin.2 c₂
  | star _ ih | plus _ ih | opt _ ih => exact ih hfin c
  | count _ _ _ _ ih =>
    cases c with
    | inl _ => exact hfin.2
    | inr c' => exact ih hfin.1 c'

/-- Counter variable owning position `p`, or `none` if `p` lies outside every active counter scope
(`h = 0` counters have empty scope). -/
@[expose]
def owner : (r : CRegex P) → Pos r → Option (CounterVar r)
  | .eps, p => p.elim
  | .pred _, _ => none
  | .concat r₁ r₂, p =>
    p.elim (fun p₁ ↦ (owner r₁ p₁).map Sum.inl) (fun p₂ ↦ (owner r₂ p₂).map Sum.inr)
  | .alt r₁ r₂, p =>
    p.elim (fun p₁ ↦ (owner r₁ p₁).map Sum.inl) (fun p₂ ↦ (owner r₂ p₂).map Sum.inr)
  | .star r, p => owner r p
  | .plus r, p => owner r p
  | .opt r, p => owner r p
  | .count _ _ h _, _ => if h = 0 then none else some (Sum.inl ())

@[simp] theorem owner_count (r : CRegex P) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) (p : Pos r) :
    owner (.count r l h hlh) p = if h = 0 then none else some (Sum.inl ()) := rfl

theorem owner_eq_none_of_height_zero {r : CRegex P} (h : r.countingHeight = 0) (p : Pos r) :
    owner r p = none := by
  cases ho : owner r p with
  | none => rfl
  | some c => exact (isEmpty_counterVar_of_height_zero h).elim c

theorem one_le_effHigh_of_owner {r : CRegex P} {p : Pos r} {c : CounterVar r}
    (ho : owner r p = some c) : (1 : ℕ∞) ≤ effHigh r c := by
  induction r with
  | eps => exact p.elim
  | pred _ => simp [owner] at ho
  | concat r₁ r₂ ih₁ ih₂ | alt r₁ r₂ ih₁ ih₂ =>
    cases p with
    | inl p₁ =>
      change (owner r₁ p₁).map Sum.inl = some c at ho
      cases h₁ : owner r₁ p₁ with
      | none => simp [h₁] at ho
      | some c₁ =>
        simp only [h₁, Option.map_some] at ho
        injection ho with hc
        subst hc
        exact ih₁ h₁
    | inr p₂ =>
      change (owner r₂ p₂).map Sum.inr = some c at ho
      cases h₂ : owner r₂ p₂ with
      | none => simp [h₂] at ho
      | some c₂ =>
        simp only [h₂, Option.map_some] at ho
        injection ho with hc
        subst hc
        exact ih₂ h₂
  | star _ ih | plus _ ih | opt _ ih => exact ih ho
  | count _ _ h _ _ =>
    change (if h = 0 then none else some (Sum.inl ())) = some c at ho
    split_ifs at ho with h0
    injection ho with hc
    subst hc
    change (1 : ℕ∞) ≤ h
    cases h with
    | top => exact le_top
    | coe n =>
      have hn : n ≠ 0 := fun hn0 ↦ h0 (by rw [hn0]; rfl)
      exact enat_coe_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))

/-- Computable Glushkov `first` position list of `r` (empty for `count s 0 0`). -/
@[expose]
def firstList : (r : CRegex P) → List (Pos r)
  | .eps => []
  | .pred _ => [()]
  | .concat r₁ r₂ =>
    (firstList r₁).map Sum.inl ++ if nullable r₁ then (firstList r₂).map Sum.inr else []
  | .alt r₁ r₂ => (firstList r₁).map Sum.inl ++ (firstList r₂).map Sum.inr
  | .star r => firstList r
  | .plus r => firstList r
  | .opt r => firstList r
  | .count r _ h _ => if h = 0 then [] else firstList r

@[simp] theorem firstList_eps : firstList (.eps : CRegex P) = [] := rfl
@[simp] theorem firstList_count (r : CRegex P) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h) :
    firstList (.count r l h hlh) = if h = 0 then [] else firstList r := rfl

/-- Computable Glushkov `last` position list of `r` (empty for `count s 0 0`). -/
@[expose]
def lastList : (r : CRegex P) → List (Pos r)
  | .eps => []
  | .pred _ => [()]
  | .concat r₁ r₂ =>
    (if nullable r₂ then (lastList r₁).map Sum.inl else []) ++ (lastList r₂).map Sum.inr
  | .alt r₁ r₂ => (lastList r₁).map Sum.inl ++ (lastList r₂).map Sum.inr
  | .star r => lastList r
  | .plus r => lastList r
  | .opt r => lastList r
  | .count r _ h _ => if h = 0 then [] else lastList r

private theorem nodup_map_inl_inr {α β : Type*} {l₁ : List α} {l₂ : List β}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) : (l₁.map Sum.inl ++ l₂.map Sum.inr).Nodup := by
  rw [List.nodup_append]
  refine ⟨h₁.map Sum.inl_injective, h₂.map Sum.inr_injective, fun x hx y hy hxy ↦ ?_⟩
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; cases hxy

theorem nodup_firstList (r : CRegex P) : (firstList r).Nodup := by
  induction r with
  | eps => exact List.nodup_nil
  | pred _ => exact List.nodup_singleton ()
  | concat r₁ r₂ ih₁ ih₂ =>
    change ((firstList r₁).map Sum.inl ++
      if nullable r₁ then (firstList r₂).map Sum.inr else []).Nodup
    split_ifs
    · exact nodup_map_inl_inr ih₁ ih₂
    · simpa using ih₁.map Sum.inl_injective
  | alt _ _ ih₁ ih₂ => exact nodup_map_inl_inr ih₁ ih₂
  | star _ ih | plus _ ih | opt _ ih => exact ih
  | count r _ h _ ih =>
    change (if h = 0 then [] else firstList r).Nodup
    split_ifs
    · exact List.nodup_nil
    · exact ih

theorem nodup_lastList (r : CRegex P) : (lastList r).Nodup := by
  induction r with
  | eps => exact List.nodup_nil
  | pred _ => exact List.nodup_singleton ()
  | concat r₁ r₂ ih₁ ih₂ =>
    change ((if nullable r₂ then (lastList r₁).map Sum.inl else []) ++
      (lastList r₂).map Sum.inr).Nodup
    split_ifs
    · exact nodup_map_inl_inr ih₁ ih₂
    · simpa using ih₂.map Sum.inr_injective
  | alt _ _ ih₁ ih₂ => exact nodup_map_inl_inr ih₁ ih₂
  | star _ ih | plus _ ih | opt _ ih => exact ih
  | count r _ h _ ih =>
    change (if h = 0 then [] else lastList r).Nodup
    split_ifs
    · exact List.nodup_nil
    · exact ih

theorem firstList_length_le (r : CRegex P) : (firstList r).length ≤ r.predCount := by
  rw [← card_pos]
  exact (nodup_firstList r).length_le_card

theorem lastList_nonempty_of_not_nullable {r : CRegex P} (h : nullable r = false) :
    ∃ p : Pos r, p ∈ lastList r := by
  induction r with
  | eps => simp [nullable] at h
  | pred _ => exact ⟨(), by change () ∈ [()]; simp⟩
  | concat r₁ r₂ ih₁ ih₂ =>
    simp only [nullable, Bool.and_eq_false_iff] at h
    cases hn₂ : nullable r₂
    · obtain ⟨p₂, hp₂⟩ := ih₂ hn₂
      refine ⟨Sum.inr p₂, ?_⟩
      change Sum.inr p₂ ∈ (if nullable r₂ then _ else _) ++ (lastList r₂).map Sum.inr
      exact List.mem_append_right _ (List.mem_map_of_mem hp₂)
    · rcases h with hn₁ | hn₂'
      · obtain ⟨p₁, hp₁⟩ := ih₁ hn₁
        refine ⟨Sum.inl p₁, ?_⟩
        change Sum.inl p₁ ∈ (if nullable r₂ then (lastList r₁).map Sum.inl else []) ++ _
        simp only [hn₂, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_map_of_mem hp₁)
      · rw [hn₂] at hn₂'; cases hn₂'
  | alt r₁ r₂ ih₁ _ =>
    simp only [nullable, Bool.or_eq_false_iff] at h
    obtain ⟨p₁, hp₁⟩ := ih₁ h.1
    refine ⟨Sum.inl p₁, ?_⟩
    change Sum.inl p₁ ∈ (lastList r₁).map Sum.inl ++ _
    exact List.mem_append_left _ (List.mem_map_of_mem hp₁)
  | star _ _ | opt _ _ => simp [nullable] at h
  | plus _ ih => exact ih h
  | count r l hi hlh ih =>
    simp only [nullable, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    have hhi : hi ≠ 0 := by
      intro h0
      rw [h0] at hlh
      have hl0 : l ≤ 0 := by
        change (l : ℕ∞) ≤ (0 : ℕ) at hlh
        exact_mod_cast hlh
      exact h.1 (Nat.eq_zero_of_le_zero hl0)
    obtain ⟨p, hp⟩ := ih h.2
    refine ⟨p, ?_⟩
    change p ∈ if hi = 0 then [] else lastList r
    simp only [hhi, ↓reduceIte]
    exact hp

/-- Kind of Glushkov follow edge between two positions. -/
inductive EdgeKind : Type where
  /-- Standard follow edge (`T0` within a scope, `T4`/`T1` crossing scopes). -/
  | normal : EdgeKind
  /-- Counter increment back-edge (`T2`: `c < h, inc`). -/
  | incLoop : EdgeKind
  /-- Enclosing closure reset back-edge (`T3`: `l ≤ c, reset`). -/
  | resetLoop : EdgeKind
  deriving DecidableEq

/-- Computable `Fintype` instance on `EdgeKind` (cardinality `3`). -/
instance instFintypeEdgeKind : Fintype EdgeKind where
  elems := {.normal, .incLoop, .resetLoop}
  complete x := by cases x <;> simp

theorem card_edgeKind : Fintype.card EdgeKind = 3 := by decide

/-- Computable duplicate-free list of follow edges `(p, kind, q)` of a c-regex `r`. -/
@[expose]
def followList : (r : CRegex P) → List (Pos r × EdgeKind × Pos r)
  | .eps => []
  | .pred _ => []
  | .alt r₁ r₂ =>
    (((followList r₁).map (fun (e : Pos r₁ × EdgeKind × Pos r₁) ↦
        (Sum.inl e.1, e.2.1, Sum.inl e.2.2)) ++
      (followList r₂).map (fun (e : Pos r₂ × EdgeKind × Pos r₂) ↦
        (Sum.inr e.1, e.2.1, Sum.inr e.2.2))) :
      List ((Pos r₁ ⊕ Pos r₂) × EdgeKind × (Pos r₁ ⊕ Pos r₂))).dedup
  | .concat r₁ r₂ =>
    (((followList r₁).map (fun (e : Pos r₁ × EdgeKind × Pos r₁) ↦
        (Sum.inl e.1, e.2.1, Sum.inl e.2.2)) ++
      (followList r₂).map (fun (e : Pos r₂ × EdgeKind × Pos r₂) ↦
        (Sum.inr e.1, e.2.1, Sum.inr e.2.2)) ++
      ((lastList r₁).flatMap (fun p ↦
        (firstList r₂).map (fun q ↦ (Sum.inl p, EdgeKind.normal, Sum.inr q))))) :
      List ((Pos r₁ ⊕ Pos r₂) × EdgeKind × (Pos r₁ ⊕ Pos r₂))).dedup
  | .opt r => followList r
  | .star r =>
    ((followList r ++
      ((lastList r).flatMap (fun p ↦
        (firstList r).map (fun q ↦
          let k : EdgeKind :=
            if (owner r p).isSome ∧ owner r p = owner r q then .resetLoop else .normal
          (p, k, q))))) : List (Pos r × EdgeKind × Pos r)).dedup
  | .plus r =>
    ((followList r ++
      ((lastList r).flatMap (fun p ↦
        (firstList r).map (fun q ↦
          let k : EdgeKind :=
            if (owner r p).isSome ∧ owner r p = owner r q then .resetLoop else .normal
          (p, k, q))))) : List (Pos r × EdgeKind × Pos r)).dedup
  | .count r _ h _ =>
    if h = 0 then []
    else
      ((followList r ++
        ((lastList r).flatMap (fun p ↦
          (firstList r).map (fun q ↦ (p, EdgeKind.incLoop, q))))) :
        List (Pos r × EdgeKind × Pos r)).dedup

@[simp] theorem followList_eps : followList (.eps : CRegex P) = [] := rfl
@[simp] theorem followList_pred (σ : P) : followList (.pred σ) = [] := rfl

theorem nodup_followList (r : CRegex P) : (followList r).Nodup := by
  induction r with
  | eps | pred _ => exact List.nodup_nil
  | alt r₁ r₂ _ _ => exact List.nodup_dedup _
  | concat r₁ r₂ _ _ => exact List.nodup_dedup _
  | star r _ | plus r _ => exact List.nodup_dedup _
  | opt _ ih => exact ih
  | count r _ h _ _ =>
    change (if h = 0 then [] else (followList r ++ _).dedup).Nodup
    split_ifs
    · exact List.nodup_nil
    · exact List.nodup_dedup _

theorem followList_length_le (r : CRegex P) : (followList r).length ≤ 3 * r.predCount ^ 2 := by
  have h1 : (followList r).length ≤ Fintype.card (Pos r × EdgeKind × Pos r) :=
    (nodup_followList r).length_le_card
  rw [Fintype.card_prod, Fintype.card_prod, card_pos, card_edgeKind] at h1
  have h2 : r.predCount * (3 * r.predCount) = 3 * r.predCount ^ 2 := by ring
  omega

/-- Guard-action pair for a position-CA edge `(u, k, v)` on counter variable `c`, directly
implementing Property 1 (`main.tex:656-672`). -/
@[expose]
def mkGuardAction (r : CRegex P) (u : PosState r) (k : EdgeKind) (v : Pos r)
    (c : CounterVar r) : CounterPred × CounterOp :=
  let ou := u.bind (owner r)
  let ov := owner r v
  if ou = some c then
    if ov = some c then
      match k with
      | .normal => (.top, .nop)
      | .incLoop => (.ltUpper (effHigh r c), .inc)
      | .resetLoop => (.geLower (effLow r c), .reset)
    else
      (.geLower (effLow r c), .inact)
  else
    if ov = some c then
      (.top, .reset)
    else
      (.top, .nop)

theorem mkGuardAction_none (r : CRegex P) (k : EdgeKind) (v : Pos r) (c : CounterVar r) :
    mkGuardAction r none k v c = if owner r v = some c then (.top, .reset) else (.top, .nop) := rfl

theorem mkGuardAction_of_in_in (r : CRegex P) {u : PosState r} {k : EdgeKind} {v : Pos r}
    {c : CounterVar r} (hu : u.bind (owner r) = some c) (hv : owner r v = some c) :
    mkGuardAction r u k v c =
      match k with
      | .normal => (.top, .nop)
      | .incLoop => (.ltUpper (effHigh r c), .inc)
      | .resetLoop => (.geLower (effLow r c), .reset) := by
  simp [mkGuardAction, hu, hv]

theorem mkGuardAction_of_in_out (r : CRegex P) {u : PosState r} {k : EdgeKind} {v : Pos r}
    {c : CounterVar r} (hu : u.bind (owner r) = some c) (hv : owner r v ≠ some c) :
    mkGuardAction r u k v c = (.geLower (effLow r c), .inact) := by
  simp [mkGuardAction, hu, hv]

theorem mkGuardAction_of_out_in (r : CRegex P) {u : PosState r} {k : EdgeKind} {v : Pos r}
    {c : CounterVar r} (hu : u.bind (owner r) ≠ some c) (hv : owner r v = some c) :
    mkGuardAction r u k v c = (.top, .reset) := by
  simp [mkGuardAction, hu, hv]

theorem mkGuardAction_of_out_out (r : CRegex P) {u : PosState r} {k : EdgeKind} {v : Pos r}
    {c : CounterVar r} (hu : u.bind (owner r) ≠ some c) (hv : owner r v ≠ some c) :
    mkGuardAction r u k v c = (.top, .nop) := by
  simp [mkGuardAction, hu, hv]

/-- Build a CA transition from edge `(u, k, v)`. -/
@[expose]
def mkPosTransition (r : CRegex P) (u : PosState r) (k : EdgeKind) (v : Pos r) :
    Transition (PosState r) P (CounterVar r) where
  src := u
  pred := predOf r v
  guard := fun c ↦ (mkGuardAction r u k v c).1
  action := fun c ↦ (mkGuardAction r u k v c).2
  dst := some v

@[simp] theorem mkPosTransition_src (r : CRegex P) (u : PosState r) (k : EdgeKind) (v : Pos r) :
    (mkPosTransition r u k v).src = u := rfl
@[simp] theorem mkPosTransition_pred (r : CRegex P) (u : PosState r) (k : EdgeKind) (v : Pos r) :
    (mkPosTransition r u k v).pred = predOf r v := rfl
@[simp] theorem mkPosTransition_guard (r : CRegex P) (u : PosState r) (k : EdgeKind) (v : Pos r)
    (c : CounterVar r) :
    (mkPosTransition r u k v).guard c = (mkGuardAction r u k v c).1 := rfl
@[simp] theorem mkPosTransition_action (r : CRegex P) (u : PosState r) (k : EdgeKind) (v : Pos r)
    (c : CounterVar r) :
    (mkPosTransition r u k v).action c = (mkGuardAction r u k v c).2 := rfl
@[simp] theorem mkPosTransition_dst (r : CRegex P) (u : PosState r) (k : EdgeKind) (v : Pos r) :
    (mkPosTransition r u k v).dst = some v := rfl

/-- The computable Glushkov / position symbolic counter automaton `positionCA B r` of a c-regex
`r` (`main.tex:616-688`, `757-764`). -/
@[expose]
def positionCA (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    CounterAutomaton B (PosState r) (CounterVar r) where
  init := none
  transitions :=
    (firstList r).map (fun q ↦ mkPosTransition r none .normal q) ++
    (followList r).map (fun e ↦ mkPosTransition r (some e.1) e.2.1 e.2.2)
  isFinalState := fun q ↦
    match q with
    | none => nullable r
    | some p => decide (p ∈ lastList r)
  acceptGuard := fun q ↦
    match q with
    | none => if nullable r then (fun _ ↦ .top) else (fun _ ↦ .bot)
    | some p =>
      if p ∈ lastList r then
        fun c ↦ if owner r p = some c then .geLower (effLow r c) else .top
      else
        fun _ ↦ .bot

@[simp] theorem positionCA_init (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    (positionCA B r).init = none := rfl
theorem positionCA_transitions (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    (positionCA B r).transitions =
      (firstList r).map (fun q ↦ mkPosTransition r none .normal q) ++
      (followList r).map (fun e ↦ mkPosTransition r (some e.1) e.2.1 e.2.2) := rfl
@[simp] theorem positionCA_isFinalState_none (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    (positionCA B r).isFinalState none = nullable r := rfl
@[simp] theorem positionCA_isFinalState_some (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (p : Pos r) :
    (positionCA B r).isFinalState (some p) = decide (p ∈ lastList r) := rfl
@[simp] theorem positionCA_acceptGuard_none (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    (positionCA B r).acceptGuard none =
      if nullable r then (fun _ ↦ .top) else (fun _ ↦ .bot) := rfl
@[simp] theorem positionCA_acceptGuard_some (B : EffectiveBooleanAlgebra A P) (r : CRegex P)
    (p : Pos r) :
    (positionCA B r).acceptGuard (some p) =
      if p ∈ lastList r then
        fun c ↦ if owner r p = some c then .geLower (effLow r c) else .top
      else fun _ ↦ .bot := rfl

/-- Upper bound on the number of transitions of `positionCA B r` (`main.tex:620-621`,
`1187-1192`). -/
theorem positionCA_transitions_length_le (B : EffectiveBooleanAlgebra A P) (r : CRegex P) :
    (positionCA B r).transitions.length ≤ 3 * (r.predCount + 1) ^ 2 := by
  simp only [positionCA, List.length_append, List.length_map]
  have h₁ := firstList_length_le r
  have h₂ := followList_length_le r
  nlinarith

/-! ### Counter Scope Equality, Flatness, and Properties 1–2 (`main.tex:625-688`) -/

/-- Reachability inside `followList r` via `.normal` edges. -/
private inductive NormalReach (r : CRegex P) : Pos r → Pos r → Prop where
  | refl (p : Pos r) : NormalReach r p p
  | step {p q s : Pos r} (he : (p, .normal, q) ∈ followList r) (hr : NormalReach r q s) :
      NormalReach r p s

private theorem normalReach_trans {r : CRegex P} {p q s : Pos r}
    (h₁ : NormalReach r p q) (h₂ : NormalReach r q s) : NormalReach r p s := by
  induction h₁ with
  | refl => exact h₂
  | step he _ ih => exact .step he (ih h₂)

private theorem normalReach_map_inl_concat {r₁ r₂ : CRegex P} {p q : Pos r₁}
    (h : NormalReach r₁ p q) :
    NormalReach (.concat r₁ r₂) (Sum.inl p) (Sum.inl q) := by
  induction h with
  | refl => exact .refl _
  | @step x y _ he _ ih =>
    refine .step ?_ ih
    change (Sum.inl x, EdgeKind.normal, Sum.inl y) ∈
      (((followList r₁).map _ ++ (followList r₂).map _) ++ _).dedup
    rw [List.mem_dedup]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨(x, .normal, y), he, rfl⟩))

private theorem normalReach_map_inr_concat {r₁ r₂ : CRegex P} {p q : Pos r₂}
    (h : NormalReach r₂ p q) :
    NormalReach (.concat r₁ r₂) (Sum.inr p) (Sum.inr q) := by
  induction h with
  | refl => exact .refl _
  | @step x y _ he _ ih =>
    refine .step ?_ ih
    change (Sum.inr x, EdgeKind.normal, Sum.inr y) ∈
      (((followList r₁).map _ ++ (followList r₂).map _) ++ _).dedup
    rw [List.mem_dedup]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(x, .normal, y), he, rfl⟩))

private theorem normalReach_map_inl_alt {r₁ r₂ : CRegex P} {p q : Pos r₁}
    (h : NormalReach r₁ p q) :
    NormalReach (.alt r₁ r₂) (Sum.inl p) (Sum.inl q) := by
  induction h with
  | refl => exact .refl _
  | @step x y _ he _ ih =>
    refine .step ?_ ih
    change (Sum.inl x, EdgeKind.normal, Sum.inl y) ∈
      ((followList r₁).map _ ++ (followList r₂).map _).dedup
    rw [List.mem_dedup]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(x, .normal, y), he, rfl⟩)

private theorem normalReach_map_inr_alt {r₁ r₂ : CRegex P} {p q : Pos r₂}
    (h : NormalReach r₂ p q) :
    NormalReach (.alt r₁ r₂) (Sum.inr p) (Sum.inr q) := by
  induction h with
  | refl => exact .refl _
  | @step x y _ he _ ih =>
    refine .step ?_ ih
    change (Sum.inr x, EdgeKind.normal, Sum.inr y) ∈
      ((followList r₁).map _ ++ (followList r₂).map _).dedup
    rw [List.mem_dedup]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(x, .normal, y), he, rfl⟩)

private theorem normalReach_star {r : CRegex P} {p q : Pos r}
    (h : NormalReach r p q) : NormalReach (.star r) p q := by
  induction h with
  | refl => exact .refl _
  | @step x y _ he _ ih =>
    refine .step ?_ ih
    change (x, EdgeKind.normal, y) ∈ (followList r ++ _).dedup
    rw [List.mem_dedup]
    exact List.mem_append_left _ he

private theorem normalReach_plus {r : CRegex P} {p q : Pos r}
    (h : NormalReach r p q) : NormalReach (.plus r) p q := by
  induction h with
  | refl => exact .refl _
  | @step x y _ he _ ih =>
    refine .step ?_ ih
    change (x, EdgeKind.normal, y) ∈ (followList r ++ _).dedup
    rw [List.mem_dedup]
    exact List.mem_append_left _ he

private theorem normalReach_count {r : CRegex P} {l : ℕ} {h : ℕ∞} {hlh : (l : ℕ∞) ≤ h}
    (hh : h ≠ 0) {p q : Pos r} (hr : NormalReach r p q) :
    NormalReach (.count r l h hlh) p q := by
  induction hr with
  | refl => exact .refl _
  | @step x y _ he _ ih =>
    refine .step ?_ ih
    change (x, EdgeKind.normal, y) ∈ if h = 0 then [] else (followList r ++ _).dedup
    simp only [hh, ↓reduceIte, List.mem_dedup]
    exact List.mem_append_left _ he

private theorem normalReach_opt {r : CRegex P} {p q : Pos r}
    (h : NormalReach r p q) : NormalReach (.opt r) p q := by
  induction h with
  | refl => exact .refl _
  | step he _ ih => exact .step he ih

private theorem counterFree_first_reachable {s : CRegex P} (hs : s.countingHeight = 0)
    (p : Pos s) : ∃ f ∈ firstList s, NormalReach s f p := by
  induction s with
  | eps => exact p.elim
  | pred σ =>
    cases p
    refine ⟨(), ?_, NormalReach.refl (r := .pred σ) ()⟩
    change () ∈ [()]
    simp
  | concat s₁ s₂ ih₁ ih₂ =>
    simp only [countingHeight_concat] at hs
    have h₁ : s₁.countingHeight = 0 := by omega
    have h₂ : s₂.countingHeight = 0 := by omega
    cases p with
    | inl p₁ =>
      obtain ⟨f₁, hf₁, hr₁⟩ := ih₁ h₁ p₁
      refine ⟨Sum.inl f₁, ?_, normalReach_map_inl_concat hr₁⟩
      change Sum.inl f₁ ∈ (firstList s₁).map Sum.inl ++ _
      exact List.mem_append_left _ (List.mem_map_of_mem hf₁)
    | inr p₂ =>
      obtain ⟨f₂, hf₂, hr₂⟩ := ih₂ h₂ p₂
      cases hn₁ : nullable s₁
      · obtain ⟨u₁, hu₁⟩ := lastList_nonempty_of_not_nullable hn₁
        obtain ⟨f₁, hf₁, hr₁⟩ := ih₁ h₁ u₁
        have hedge : (Sum.inl u₁, EdgeKind.normal, Sum.inr f₂) ∈ followList (.concat s₁ s₂) := by
          change _ ∈ (_ ++ (lastList s₁).flatMap (fun p ↦
            (firstList s₂).map (fun q ↦ (Sum.inl p, EdgeKind.normal, Sum.inr q)))).dedup
          rw [List.mem_dedup]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u₁, hu₁, ?_⟩)
          exact List.mem_map.mpr ⟨f₂, hf₂, rfl⟩
        refine ⟨Sum.inl f₁, ?_,
          normalReach_trans (normalReach_map_inl_concat hr₁)
            (.step hedge (normalReach_map_inr_concat hr₂))⟩
        change Sum.inl f₁ ∈ (firstList s₁).map Sum.inl ++ _
        exact List.mem_append_left _ (List.mem_map_of_mem hf₁)
      · refine ⟨Sum.inr f₂, ?_, normalReach_map_inr_concat hr₂⟩
        change Sum.inr f₂ ∈ _ ++ if nullable s₁ then (firstList s₂).map Sum.inr else []
        simp only [hn₁, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_map_of_mem hf₂)
  | alt s₁ s₂ ih₁ ih₂ =>
    simp only [countingHeight_alt] at hs
    have h₁ : s₁.countingHeight = 0 := by omega
    have h₂ : s₂.countingHeight = 0 := by omega
    cases p with
    | inl p₁ =>
      obtain ⟨f₁, hf₁, hr₁⟩ := ih₁ h₁ p₁
      refine ⟨Sum.inl f₁, ?_, normalReach_map_inl_alt hr₁⟩
      change Sum.inl f₁ ∈ (firstList s₁).map Sum.inl ++ _
      exact List.mem_append_left _ (List.mem_map_of_mem hf₁)
    | inr p₂ =>
      obtain ⟨f₂, hf₂, hr₂⟩ := ih₂ h₂ p₂
      refine ⟨Sum.inr f₂, ?_, normalReach_map_inr_alt hr₂⟩
      change Sum.inr f₂ ∈ _ ++ (firstList s₂).map Sum.inr
      exact List.mem_append_right _ (List.mem_map_of_mem hf₂)
  | star _ ih =>
    obtain ⟨f, hf, hr⟩ := ih hs p
    exact ⟨f, hf, normalReach_star hr⟩
  | plus _ ih =>
    obtain ⟨f, hf, hr⟩ := ih hs p
    exact ⟨f, hf, normalReach_plus hr⟩
  | opt _ ih =>
    obtain ⟨f, hf, hr⟩ := ih hs p
    exact ⟨f, hf, normalReach_opt hr⟩
  | count _ _ _ _ => simp [countingHeight_count] at hs

private theorem exists_incoming_from_outside {r : CRegex P} (hf : r.IsFlat)
    {p : Pos r} {c : CounterVar r} (ho : owner r p = some c) :
    ∃ (u : PosState r) (f : Pos r),
      u.bind (owner r) ≠ some c ∧ owner r f = some c ∧
      (match u with
       | none => f ∈ firstList r
       | some u' => (u', .normal, f) ∈ followList r) ∧
      NormalReach r f p := by
  induction r with
  | eps => exact p.elim
  | pred _ => simp [owner] at ho
  | concat r₁ r₂ ih₁ ih₂ =>
    rw [isFlat_concat_iff] at hf
    cases p with
    | inl p₁ =>
      change (owner r₁ p₁).map Sum.inl = some c at ho
      cases h₁ : owner r₁ p₁ with
      | none => simp [h₁] at ho
      | some c₁ =>
        simp only [h₁, Option.map_some] at ho
        injection ho with hc
        subst hc
        obtain ⟨u, f, hu, hof, hedge, hreach⟩ := ih₁ hf.1 h₁
        cases u with
        | none =>
          refine ⟨none, Sum.inl f, by simp, ?_, ?_, normalReach_map_inl_concat hreach⟩
          · change (owner r₁ f).map Sum.inl = some (Sum.inl c₁); simp [hof]
          · change Sum.inl f ∈ (firstList r₁).map Sum.inl ++ _
            exact List.mem_append_left _ (List.mem_map_of_mem hedge)
        | some u' =>
          refine ⟨some (Sum.inl u'), Sum.inl f, ?_, ?_, ?_, normalReach_map_inl_concat hreach⟩
          · intro heq
            obtain ⟨c', hc', hce⟩ := Option.map_eq_some_iff.mp heq
            exact hu (by simpa [Sum.inl.inj hce] using hc')
          · change (owner r₁ f).map Sum.inl = some (Sum.inl c₁); simp [hof]
          · change (Sum.inl u', EdgeKind.normal, Sum.inl f) ∈
              (((followList r₁).map _ ++ (followList r₂).map _) ++ _).dedup
            rw [List.mem_dedup]
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨(u', .normal, f), hedge, rfl⟩))
    | inr p₂ =>
      change (owner r₂ p₂).map Sum.inr = some c at ho
      cases h₂ : owner r₂ p₂ with
      | none => simp [h₂] at ho
      | some c₂ =>
        simp only [h₂, Option.map_some] at ho
        injection ho with hc
        subst hc
        obtain ⟨u, f, hu, hof, hedge, hreach⟩ := ih₂ hf.2 h₂
        cases u with
        | none =>
          cases hn₁ : nullable r₁
          · obtain ⟨u₁, hu₁⟩ := lastList_nonempty_of_not_nullable hn₁
            refine ⟨some (Sum.inl u₁), Sum.inr f, ?_, ?_, ?_, normalReach_map_inr_concat hreach⟩
            · intro heq
              change (owner r₁ u₁).map Sum.inl = some (Sum.inr c₂) at heq
              cases hu₁' : owner r₁ u₁ with
              | none => simp [hu₁'] at heq
              | some _ => simp [hu₁'] at heq
            · change (owner r₂ f).map Sum.inr = some (Sum.inr c₂); simp [hof]
            · change (Sum.inl u₁, EdgeKind.normal, Sum.inr f) ∈
                (_ ++ (lastList r₁).flatMap (fun p ↦
                  (firstList r₂).map (fun q ↦ (Sum.inl p, EdgeKind.normal, Sum.inr q)))).dedup
              rw [List.mem_dedup]
              exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨u₁, hu₁, List.mem_map.mpr ⟨f, hedge, rfl⟩⟩)
          · refine ⟨none, Sum.inr f, by simp, ?_, ?_, normalReach_map_inr_concat hreach⟩
            · change (owner r₂ f).map Sum.inr = some (Sum.inr c₂); simp [hof]
            · change Sum.inr f ∈ _ ++ if nullable r₁ then (firstList r₂).map Sum.inr else []
              simp only [hn₁, ↓reduceIte]
              exact List.mem_append_right _ (List.mem_map_of_mem hedge)
        | some u' =>
          refine ⟨some (Sum.inr u'), Sum.inr f, ?_, ?_, ?_, normalReach_map_inr_concat hreach⟩
          · intro heq
            obtain ⟨c', hc', hce⟩ := Option.map_eq_some_iff.mp heq
            exact hu (by simpa [Sum.inr.inj hce] using hc')
          · change (owner r₂ f).map Sum.inr = some (Sum.inr c₂); simp [hof]
          · change (Sum.inr u', EdgeKind.normal, Sum.inr f) ∈
              (((followList r₁).map _ ++ (followList r₂).map _) ++ _).dedup
            rw [List.mem_dedup]
            exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨(u', .normal, f), hedge, rfl⟩))
  | alt r₁ r₂ ih₁ ih₂ =>
    rw [isFlat_alt_iff] at hf
    cases p with
    | inl p₁ =>
      change (owner r₁ p₁).map Sum.inl = some c at ho
      cases h₁ : owner r₁ p₁ with
      | none => simp [h₁] at ho
      | some c₁ =>
        simp only [h₁, Option.map_some] at ho
        injection ho with hc
        subst hc
        obtain ⟨u, f, hu, hof, hedge, hreach⟩ := ih₁ hf.1 h₁
        cases u with
        | none =>
          refine ⟨none, Sum.inl f, by simp, ?_, ?_, normalReach_map_inl_alt hreach⟩
          · change (owner r₁ f).map Sum.inl = some (Sum.inl c₁); simp [hof]
          · change Sum.inl f ∈ (firstList r₁).map Sum.inl ++ _
            exact List.mem_append_left _ (List.mem_map_of_mem hedge)
        | some u' =>
          refine ⟨some (Sum.inl u'), Sum.inl f, ?_, ?_, ?_, normalReach_map_inl_alt hreach⟩
          · intro heq
            obtain ⟨c', hc', hce⟩ := Option.map_eq_some_iff.mp heq
            exact hu (by simpa [Sum.inl.inj hce] using hc')
          · change (owner r₁ f).map Sum.inl = some (Sum.inl c₁); simp [hof]
          · change (Sum.inl u', EdgeKind.normal, Sum.inl f) ∈
              ((followList r₁).map _ ++ (followList r₂).map _).dedup
            rw [List.mem_dedup]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(u', .normal, f), hedge, rfl⟩)
    | inr p₂ =>
      change (owner r₂ p₂).map Sum.inr = some c at ho
      cases h₂ : owner r₂ p₂ with
      | none => simp [h₂] at ho
      | some c₂ =>
        simp only [h₂, Option.map_some] at ho
        injection ho with hc
        subst hc
        obtain ⟨u, f, hu, hof, hedge, hreach⟩ := ih₂ hf.2 h₂
        cases u with
        | none =>
          refine ⟨none, Sum.inr f, by simp, ?_, ?_, normalReach_map_inr_alt hreach⟩
          · change (owner r₂ f).map Sum.inr = some (Sum.inr c₂); simp [hof]
          · change Sum.inr f ∈ _ ++ (firstList r₂).map Sum.inr
            exact List.mem_append_right _ (List.mem_map_of_mem hedge)
        | some u' =>
          refine ⟨some (Sum.inr u'), Sum.inr f, ?_, ?_, ?_, normalReach_map_inr_alt hreach⟩
          · intro heq
            obtain ⟨c', hc', hce⟩ := Option.map_eq_some_iff.mp heq
            exact hu (by simpa [Sum.inr.inj hce] using hc')
          · change (owner r₂ f).map Sum.inr = some (Sum.inr c₂); simp [hof]
          · change (Sum.inr u', EdgeKind.normal, Sum.inr f) ∈
              ((followList r₁).map _ ++ (followList r₂).map _).dedup
            rw [List.mem_dedup]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨(u', .normal, f), hedge, rfl⟩)
  | star r ih =>
    obtain ⟨u, f, hu, hof, hedge, hreach⟩ := ih hf ho
    cases u with
    | none => exact ⟨none, f, hu, hof, hedge, normalReach_star hreach⟩
    | some u' =>
      refine ⟨some u', f, hu, hof, ?_, normalReach_star hreach⟩
      change (u', EdgeKind.normal, f) ∈ (followList r ++ _).dedup
      rw [List.mem_dedup]
      exact List.mem_append_left _ hedge
  | plus r ih =>
    obtain ⟨u, f, hu, hof, hedge, hreach⟩ := ih hf ho
    cases u with
    | none => exact ⟨none, f, hu, hof, hedge, normalReach_plus hreach⟩
    | some u' =>
      refine ⟨some u', f, hu, hof, ?_, normalReach_plus hreach⟩
      change (u', EdgeKind.normal, f) ∈ (followList r ++ _).dedup
      rw [List.mem_dedup]
      exact List.mem_append_left _ hedge
  | opt r ih =>
    obtain ⟨u, f, hu, hof, hedge, hreach⟩ := ih hf ho
    cases u with
    | none => exact ⟨none, f, hu, hof, hedge, normalReach_opt hreach⟩
    | some u' => exact ⟨some u', f, hu, hof, hedge, normalReach_opt hreach⟩
  | count s l hi hlh _ =>
    have hs : s.countingHeight = 0 := isFlat_count_iff.mp hf
    change (if hi = 0 then none else some (Sum.inl ())) = some c at ho
    split_ifs at ho with h0
    injection ho with hc
    subst hc
    obtain ⟨f, hf_mem, hreach⟩ := counterFree_first_reachable hs p
    refine ⟨none, f, by simp, ?_, ?_, normalReach_count h0 hreach⟩
    · change (if hi = 0 then none else some (Sum.inl ())) = some (Sum.inl ())
      simp only [h0, ↓reduceIte]
    · change f ∈ if hi = 0 then [] else firstList s
      simp only [h0, ↓reduceIte]
      exact hf_mem

/-- Exact characterization of the inductive counter scope (`main.tex:625-631`) in `positionCA B r`
for every flat c-regex `r`: `q ∈ Q_c ↔ owner r q = some c`. -/
theorem positionCA_inScope_iff (B : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat)
    (c : CounterVar r) (q : PosState r) :
    (positionCA B r).InScope c q ↔ q.bind (owner r) = some c := by
  constructor
  · intro hin
    induction hin with
    | @of_reset t ht hact =>
      simp only [positionCA, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
      · simp only [mkPosTransition, mkGuardAction, Option.bind_none, Option.bind_some,
          reduceCtorEq, ↓reduceIte] at hact ⊢
        split_ifs at hact with h3
        exact h3
      · simp only [mkPosTransition, mkGuardAction, Option.bind_some] at hact ⊢
        split_ifs at hact with h1 h2 h3
        · exact h2
        · exact h3
    | @of_step t ht hp hact ih =>
      simp only [positionCA, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
      · simp [mkPosTransition] at ih
      · simp only [mkPosTransition, Option.bind_some] at ih
        simp only [mkPosTransition, mkGuardAction, Option.bind_some, ih, ↓reduceIte] at hact ⊢
        split_ifs at hact with h2
        · exact h2
        · exact absurd rfl hact
  · intro hq
    cases q with
    | none => simp at hq
    | some p =>
      simp only [Option.bind_some] at hq
      obtain ⟨u, f, hu, hof, hedge, hreach⟩ := exists_incoming_from_outside hf hq
      have hfin : (positionCA B r).InScope c (some f) := by
        cases u with
        | none =>
          have ht : mkPosTransition r none .normal f ∈ (positionCA B r).transitions := by
            simp only [positionCA, List.mem_append, List.mem_map]
            exact Or.inl ⟨f, hedge, rfl⟩
          have hact : (mkPosTransition r none .normal f).action c = .reset := by
            simp [mkPosTransition, mkGuardAction, hof]
          exact CounterAutomaton.InScope.of_reset ht hact
        | some u' =>
          have ht : mkPosTransition r (some u') .normal f ∈ (positionCA B r).transitions := by
            simp only [positionCA, List.mem_append, List.mem_map]
            exact Or.inr ⟨(u', .normal, f), hedge, rfl⟩
          have hact : (mkPosTransition r (some u') .normal f).action c = .reset := by
            simp only [mkPosTransition, mkGuardAction, Option.bind_some, hof, ↓reduceIte]
            simp only [Option.bind_some] at hu
            simp [hu]
          exact CounterAutomaton.InScope.of_reset ht hact
      have hstep : ∀ {x y : Pos r}, NormalReach r x y →
          (owner r x = some c → (positionCA B r).InScope c (some x)) →
          owner r y = some c → (positionCA B r).InScope c (some y) := by
        intro x y hr
        induction hr with
        | refl => intro hx hy; exact hx hy
        | @step a b s he _ ih =>
          intro ha hos
          refine ih (fun hob ↦ ?_) hos
          have ht : mkPosTransition r (some a) .normal b ∈ (positionCA B r).transitions := by
            simp only [positionCA, List.mem_append, List.mem_map]
            exact Or.inr ⟨(a, .normal, b), he, rfl⟩
          by_cases hoa : owner r a = some c
          · have hact : (mkPosTransition r (some a) .normal b).action c ≠ .inact := by
              simp [mkPosTransition, mkGuardAction, hoa, hob]
            exact CounterAutomaton.InScope.of_step ht (ha hoa) hact
          · have hact : (mkPosTransition r (some a) .normal b).action c = .reset := by
              simp [mkPosTransition, mkGuardAction, hoa, hob]
            exact CounterAutomaton.InScope.of_reset ht hact
      exact hstep hreach (fun _ ↦ hfin) hq

/-- The position CA of a flat c-regex is a flat CA (`main.tex:680-681`). -/
theorem positionCA_isFlat (B : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat) :
    (positionCA B r).IsFlatCA := by
  intro q c₁ c₂ h₁ h₂
  rw [positionCA_inScope_iff B hf] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Property 1 (`property:transition`, `main.tex:656-672`) for the position CA of any flat
c-regex. -/
theorem positionCA_transitionProperty (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) :
    (positionCA B r).SatisfiesTransitionProperty (effLow r) (effHigh r) := by
  intro t ht c
  simp only [positionCA, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
  · simp only [positionCA_inScope_iff B hf, mkPosTransition_src, mkPosTransition_dst,
      mkPosTransition_guard, mkPosTransition_action, mkGuardAction, Option.bind_none,
      Option.bind_some, CounterAutomaton.TransitionType.pair_t0,
      CounterAutomaton.TransitionType.pair_t1, CounterAutomaton.TransitionType.pair_t2,
      CounterAutomaton.TransitionType.pair_t3, CounterAutomaton.TransitionType.pair_t4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, h2⟩; simp [h2]
    · rintro ⟨_, h2⟩; simp [h2]
    · rintro ⟨h1, _⟩; cases h1
    · rintro ⟨h1, _⟩; cases h1
  · simp only [positionCA_inScope_iff B hf, mkPosTransition_src, mkPosTransition_dst,
      mkPosTransition_guard, mkPosTransition_action, mkGuardAction, Option.bind_some,
      CounterAutomaton.TransitionType.pair_t0, CounterAutomaton.TransitionType.pair_t1,
      CounterAutomaton.TransitionType.pair_t2, CounterAutomaton.TransitionType.pair_t3,
      CounterAutomaton.TransitionType.pair_t4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩; simp [h1, h2]
    · rintro ⟨h1, h2⟩; simp [h1, h2]
    · rintro ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte]
      cases e.2.1 <;> simp
    · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- Property 2 (`property:scope`, `main.tex:675-678`) for all reachable configurations of the
position CA of any flat c-regex. -/
theorem positionCA_scopeProperty (B : EffectiveBooleanAlgebra A P) {r : CRegex P}
    (hf : r.IsFlat) :
    (positionCA B r).SatisfiesScopeProperty :=
  CounterAutomaton.satisfiesScopeProperty_of_transitionProperty
    (positionCA_transitionProperty B hf)
    (fun c ↦ by rw [positionCA_inScope_iff B hf]; simp [positionCA])

/-! ### Membership Characterization Lemmas for `firstList`, `lastList`, and `followList` -/

theorem mem_firstList_alt_iff (r₁ r₂ : CRegex P) (p : Pos r₁ ⊕ Pos r₂) :
    p ∈ firstList (.alt r₁ r₂) ↔
      (∃ p₁ ∈ firstList r₁, p = Sum.inl p₁) ∨ (∃ p₂ ∈ firstList r₂, p = Sum.inr p₂) := by
  suffices p ∈ ((firstList r₁).map Sum.inl ++ (firstList r₂).map Sum.inr :
      List (Pos r₁ ⊕ Pos r₂)) ↔ _ from this
  simp only [List.mem_append, List.mem_map, eq_comm]

theorem mem_lastList_alt_iff (r₁ r₂ : CRegex P) (p : Pos r₁ ⊕ Pos r₂) :
    p ∈ lastList (.alt r₁ r₂) ↔
      (∃ p₁ ∈ lastList r₁, p = Sum.inl p₁) ∨ (∃ p₂ ∈ lastList r₂, p = Sum.inr p₂) := by
  suffices p ∈ ((lastList r₁).map Sum.inl ++ (lastList r₂).map Sum.inr :
      List (Pos r₁ ⊕ Pos r₂)) ↔ _ from this
  simp only [List.mem_append, List.mem_map, eq_comm]

theorem mem_firstList_concat_iff (r₁ r₂ : CRegex P) (p : Pos r₁ ⊕ Pos r₂) :
    p ∈ firstList (.concat r₁ r₂) ↔
      (∃ p₁ ∈ firstList r₁, p = Sum.inl p₁) ∨
      (nullable r₁ = true ∧ ∃ p₂ ∈ firstList r₂, p = Sum.inr p₂) := by
  suffices p ∈ ((firstList r₁).map Sum.inl ++
      (if nullable r₁ then (firstList r₂).map Sum.inr else []) :
      List (Pos r₁ ⊕ Pos r₂)) ↔ _ from this
  by_cases hn : nullable r₁ = true
  · simp only [hn, ↓reduceIte, true_and, List.mem_append, List.mem_map, eq_comm]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, false_and, or_false, List.append_nil,
      List.mem_map, eq_comm]

theorem mem_lastList_concat_iff (r₁ r₂ : CRegex P) (p : Pos r₁ ⊕ Pos r₂) :
    p ∈ lastList (.concat r₁ r₂) ↔
      (nullable r₂ = true ∧ ∃ p₁ ∈ lastList r₁, p = Sum.inl p₁) ∨
      (∃ p₂ ∈ lastList r₂, p = Sum.inr p₂) := by
  suffices p ∈ ((if nullable r₂ then (lastList r₁).map Sum.inl else []) ++
      (lastList r₂).map Sum.inr : List (Pos r₁ ⊕ Pos r₂)) ↔ _ from this
  by_cases hn : nullable r₂ = true
  · simp only [hn, ↓reduceIte, true_and, List.mem_append, List.mem_map, eq_comm]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, false_and, false_or, List.nil_append,
      List.mem_map, eq_comm]

theorem mem_followList_alt_iff (r₁ r₂ : CRegex P)
    (e : (Pos r₁ ⊕ Pos r₂) × EdgeKind × (Pos r₁ ⊕ Pos r₂)) :
    e ∈ followList (.alt r₁ r₂) ↔
      (∃ u₁ k v₁, (u₁, k, v₁) ∈ followList r₁ ∧ e = (Sum.inl u₁, k, Sum.inl v₁)) ∨
      (∃ u₂ k v₂, (u₂, k, v₂) ∈ followList r₂ ∧ e = (Sum.inr u₂, k, Sum.inr v₂)) := by
  change e ∈ (((followList r₁).map (fun (e : Pos r₁ × EdgeKind × Pos r₁) ↦
        (Sum.inl e.1, e.2.1, Sum.inl e.2.2)) ++
      (followList r₂).map (fun (e : Pos r₂ × EdgeKind × Pos r₂) ↦
        (Sum.inr e.1, e.2.1, Sum.inr e.2.2))) :
      List ((Pos r₁ ⊕ Pos r₂) × EdgeKind × (Pos r₁ ⊕ Pos r₂))).dedup ↔ _
  rw [List.mem_dedup, List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨⟨u₁, k, v₁⟩, h, rfl⟩ | ⟨⟨u₂, k, v₂⟩, h, rfl⟩)
    · exact Or.inl ⟨u₁, k, v₁, h, rfl⟩
    · exact Or.inr ⟨u₂, k, v₂, h, rfl⟩
  · rintro (⟨u₁, k, v₁, h, rfl⟩ | ⟨u₂, k, v₂, h, rfl⟩)
    · exact Or.inl ⟨(u₁, k, v₁), h, rfl⟩
    · exact Or.inr ⟨(u₂, k, v₂), h, rfl⟩

theorem mem_followList_concat_iff (r₁ r₂ : CRegex P)
    (e : (Pos r₁ ⊕ Pos r₂) × EdgeKind × (Pos r₁ ⊕ Pos r₂)) :
    e ∈ followList (.concat r₁ r₂) ↔
      (∃ u₁ k v₁, (u₁, k, v₁) ∈ followList r₁ ∧ e = (Sum.inl u₁, k, Sum.inl v₁)) ∨
      (∃ u₂ k v₂, (u₂, k, v₂) ∈ followList r₂ ∧ e = (Sum.inr u₂, k, Sum.inr v₂)) ∨
      (∃ u₁ ∈ lastList r₁, ∃ v₂ ∈ firstList r₂, e = (Sum.inl u₁, .normal, Sum.inr v₂)) := by
  change e ∈ (((followList r₁).map (fun (e : Pos r₁ × EdgeKind × Pos r₁) ↦
        (Sum.inl e.1, e.2.1, Sum.inl e.2.2)) ++
      (followList r₂).map (fun (e : Pos r₂ × EdgeKind × Pos r₂) ↦
        (Sum.inr e.1, e.2.1, Sum.inr e.2.2)) ++
      ((lastList r₁).flatMap (fun p ↦
        (firstList r₂).map (fun q ↦ (Sum.inl p, EdgeKind.normal, Sum.inr q))))) :
      List ((Pos r₁ ⊕ Pos r₂) × EdgeKind × (Pos r₁ ⊕ Pos r₂))).dedup ↔ _
  rw [List.mem_dedup, List.mem_append, List.mem_append, List.mem_map, List.mem_map,
    List.mem_flatMap]
  constructor
  · rintro ((⟨⟨u₁, k, v₁⟩, h, rfl⟩ | ⟨⟨u₂, k, v₂⟩, h, rfl⟩) | ⟨u₁, hu₁, hm⟩)
    · exact Or.inl ⟨u₁, k, v₁, h, rfl⟩
    · exact Or.inr (Or.inl ⟨u₂, k, v₂, h, rfl⟩)
    · rw [List.mem_map] at hm
      obtain ⟨v₂, hv₂, rfl⟩ := hm
      exact Or.inr (Or.inr ⟨u₁, hu₁, v₂, hv₂, rfl⟩)
  · rintro (⟨u₁, k, v₁, h, rfl⟩ | ⟨u₂, k, v₂, h, rfl⟩ | ⟨u₁, hu₁, v₂, hv₂, rfl⟩)
    · exact Or.inl (Or.inl ⟨(u₁, k, v₁), h, rfl⟩)
    · exact Or.inl (Or.inr ⟨(u₂, k, v₂), h, rfl⟩)
    · exact Or.inr ⟨u₁, hu₁, List.mem_map.mpr ⟨v₂, hv₂, rfl⟩⟩

theorem mem_followList_star_iff (r : CRegex P) (e : Pos r × EdgeKind × Pos r) :
    e ∈ followList (.star r) ↔
      e ∈ followList r ∨
      ∃ u ∈ lastList r, ∃ v ∈ firstList r,
        e = (u, if (owner r u).isSome ∧ owner r u = owner r v then .resetLoop else .normal, v) := by
  change e ∈ ((followList r ++
      ((lastList r).flatMap (fun p ↦
        (firstList r).map (fun q ↦
          let k : EdgeKind :=
            if (owner r p).isSome ∧ owner r p = owner r q then .resetLoop else .normal
          (p, k, q))))) : List (Pos r × EdgeKind × Pos r)).dedup ↔ _
  rw [List.mem_dedup, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨u, hu, hm⟩)
    · exact Or.inl h
    · rw [List.mem_map] at hm
      obtain ⟨v, hv, rfl⟩ := hm
      exact Or.inr ⟨u, hu, v, hv, rfl⟩
  · rintro (h | ⟨u, hu, v, hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

theorem mem_followList_plus_iff (r : CRegex P) (e : Pos r × EdgeKind × Pos r) :
    e ∈ followList (.plus r) ↔
      e ∈ followList r ∨
      ∃ u ∈ lastList r, ∃ v ∈ firstList r,
        e = (u, if (owner r u).isSome ∧ owner r u = owner r v then .resetLoop else .normal, v) := by
  change e ∈ ((followList r ++
      ((lastList r).flatMap (fun p ↦
        (firstList r).map (fun q ↦
          let k : EdgeKind :=
            if (owner r p).isSome ∧ owner r p = owner r q then .resetLoop else .normal
          (p, k, q))))) : List (Pos r × EdgeKind × Pos r)).dedup ↔ _
  rw [List.mem_dedup, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨u, hu, hm⟩)
    · exact Or.inl h
    · rw [List.mem_map] at hm
      obtain ⟨v, hv, rfl⟩ := hm
      exact Or.inr ⟨u, hu, v, hv, rfl⟩
  · rintro (h | ⟨u, hu, v, hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

theorem mem_followList_count_iff (r : CRegex P) (l : ℕ) (h : ℕ∞) (hlh : (l : ℕ∞) ≤ h)
    (e : Pos r × EdgeKind × Pos r) :
    e ∈ followList (.count r l h hlh) ↔
      h ≠ 0 ∧ (e ∈ followList r ∨ ∃ u ∈ lastList r, ∃ v ∈ firstList r, e = (u, .incLoop, v)) := by
  change e ∈ (if h = 0 then [] else
      ((followList r ++
        ((lastList r).flatMap (fun p ↦
          (firstList r).map (fun q ↦ (p, EdgeKind.incLoop, q))))) :
        List (Pos r × EdgeKind × Pos r)).dedup) ↔ _
  by_cases h0 : h = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, true_and, List.mem_dedup, List.mem_append,
      List.mem_flatMap]
    constructor
    · rintro (he | ⟨u, hu, hm⟩)
      · exact Or.inl he
      · rw [List.mem_map] at hm; obtain ⟨v, hv, rfl⟩ := hm; exact Or.inr ⟨u, hu, v, hv, rfl⟩
    · rintro (he | ⟨u, hu, v, hv, rfl⟩)
      · exact Or.inl he
      · exact Or.inr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

end CRegex

end Papers.arxiv_2606_26679
