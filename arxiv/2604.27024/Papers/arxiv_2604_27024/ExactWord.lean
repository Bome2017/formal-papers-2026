module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madina Bazarova, Faruk Alpay,
   "Finite-Horizon First-Order Rank Profiles of Regular Languages", arXiv:2604.27024,
   https://arxiv.org/abs/2604.27024. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27024.RankEquiv
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List

/-!
# Balanced Distance Formulas, Exact-Word Sentences, and Formula-Tree Size Bounds

This module formalizes Section 4 (balanced distance formulas, exact-length and exact-word
sentences, finite-horizon classifiers, and Remark 4.5 on ball cardinality) and the formula-size
estimates of Section 9.1 of Madina Bazarova and Faruk Alpay, *Finite-Horizon First-Order Rank
Profiles of Regular Languages* (`arXiv:2604.27024`).

## Main definitions

* `Papers.arxiv_2604_27024.firstFormula`, `Papers.arxiv_2604_27024.lastFormula`,
  `Papers.arxiv_2604_27024.succFormula`: first-order formulas for the first position, last
  position, and immediate successor relation.
* `Papers.arxiv_2604_27024.distFormula`: balanced first-order distance formula `Dist_d(x, y)`
  (Lemma 4.1, `lem:distance`).
* `Papers.arxiv_2604_27024.exactLengthSentence`: exact-length sentence `λ_m`
  (Lemma 4.2, `lem:length`).
* `Papers.arxiv_2604_27024.exactWordSentence`: exact-word sentence `χ_w`
  (Lemma 4.3, `lem:exact-word`).
* `Papers.arxiv_2604_27024.horizonClassifierSentence`: finite-horizon classifier `φ_{L, n}`.
* `Papers.arxiv_2604_27024.formulaSize`: formula-tree size `|φ|` (Section 9.1).

## Main results

* `Papers.arxiv_2604_27024.realize_distFormula`,
  `Papers.arxiv_2604_27024.quantifierRank_distFormula_zero`,
  `Papers.arxiv_2604_27024.quantifierRank_distFormula_le`: Lemma 4.1 (`lem:distance`).
* `Papers.arxiv_2604_27024.mem_language_exactLengthSentence_iff`,
  `Papers.arxiv_2604_27024.quantifierRank_exactLengthSentence_zero`,
  `Papers.arxiv_2604_27024.quantifierRank_exactLengthSentence_le`: Lemma 4.2 (`lem:length`).
* `Papers.arxiv_2604_27024.mem_language_exactWordSentence_iff`,
  `Papers.arxiv_2604_27024.quantifierRank_exactWordSentence_zero`,
  `Papers.arxiv_2604_27024.quantifierRank_exactWordSentence_le`: Lemma 4.3 (`lem:exact-word`).
* `Papers.arxiv_2604_27024.mem_language_horizonClassifierSentence_iff`,
  `Papers.arxiv_2604_27024.quantifierRank_horizonClassifierSentence_le`: exact-word disjunction
  classifier at logarithmic rank (used in Theorem 4.4, `thm:upper`).
* `Papers.arxiv_2604_27024.card_words_le_eq_sum`,
  `Papers.arxiv_2604_27024.card_words_le_of_card_eq_one`,
  `Papers.arxiv_2604_27024.card_words_le_of_two_le_card`: Remark 4.5 (`rem:rank-versus-size`).
* `Papers.arxiv_2604_27024.formulaSize_distFormula_le`,
  `Papers.arxiv_2604_27024.formulaSize_exactWordSentence_le`,
  `Papers.arxiv_2604_27024.formulaSize_horizonClassifierSentence_le`: tree-size bounds from
  Section 9.1.
-/

public section

open FirstOrder Language Structure
open Cslib.Logic

namespace Papers.arxiv_2604_27024

universe u

section FormulaSize

/-- Formula-tree size `|φ|` of a bounded first-order formula (Section 9.1). -/
def formulaSize {L : FirstOrder.Language} {β : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula β n → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ ψ => formulaSize φ + formulaSize ψ + 1
  | _, .all φ => formulaSize φ + 1

@[simp]
theorem formulaSize_falsum {L : FirstOrder.Language} {β : Type*} {n : ℕ} :
    formulaSize (.falsum : L.BoundedFormula β n) = 1 := by
  rw [formulaSize]

@[simp]
theorem formulaSize_bot {L : FirstOrder.Language} {β : Type*} {n : ℕ} :
    formulaSize (⊥ : L.BoundedFormula β n) = 1 :=
  formulaSize_falsum

@[simp]
theorem formulaSize_equal {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (t₁ t₂ : L.Term (β ⊕ Fin n)) :
    formulaSize (.equal t₁ t₂ : L.BoundedFormula β n) = 1 := by
  rw [formulaSize]

@[simp]
theorem formulaSize_bdEqual {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (t₁ t₂ : L.Term (β ⊕ Fin n)) :
    formulaSize (t₁.bdEqual t₂) = 1 :=
  formulaSize_equal t₁ t₂

@[simp]
theorem formulaSize_rel {L : FirstOrder.Language} {β : Type*} {n l : ℕ}
    (R : L.Relations l) (ts : Fin l → L.Term (β ⊕ Fin n)) :
    formulaSize (.rel R ts : L.BoundedFormula β n) = 1 := by
  rw [formulaSize]

@[simp]
theorem formulaSize_imp {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula β n) :
    formulaSize (φ.imp ψ) = formulaSize φ + formulaSize ψ + 1 := by
  rw [formulaSize]

@[simp]
theorem formulaSize_all {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (φ : L.BoundedFormula β (n + 1)) :
    formulaSize φ.all = formulaSize φ + 1 := by
  rw [formulaSize]

@[simp]
theorem formulaSize_not {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (φ : L.BoundedFormula β n) :
    formulaSize φ.not = formulaSize φ + 2 := by
  change formulaSize (φ.imp .falsum) = _
  rw [formulaSize_imp, formulaSize_falsum]

@[simp]
theorem formulaSize_top {L : FirstOrder.Language} {β : Type*} {n : ℕ} :
    formulaSize (⊤ : L.BoundedFormula β n) = 3 := by
  change formulaSize (⊥ : L.BoundedFormula β n).not = 3
  rw [formulaSize_not, formulaSize_bot]

@[simp]
theorem formulaSize_ex {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (φ : L.BoundedFormula β (n + 1)) :
    formulaSize φ.ex = formulaSize φ + 5 := by
  change formulaSize φ.not.all.not = _
  rw [formulaSize_not, formulaSize_all, formulaSize_not]

@[simp]
theorem formulaSize_inf {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula β n) :
    formulaSize (φ ⊓ ψ) = formulaSize φ + formulaSize ψ + 5 := by
  change formulaSize ((φ.imp ψ.not).not) = _
  simp only [formulaSize_not, formulaSize_imp]
  omega

@[simp]
theorem formulaSize_sup {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (φ ψ : L.BoundedFormula β n) :
    formulaSize (φ ⊔ ψ) = formulaSize φ + formulaSize ψ + 3 := by
  change formulaSize (φ.not.imp ψ) = _
  simp only [formulaSize_imp, formulaSize_not]
  omega

/-- Every bounded formula has positive tree size. -/
theorem formulaSize_pos {L : FirstOrder.Language} {β : Type*} {n : ℕ}
    (φ : L.BoundedFormula β n) : 0 < formulaSize φ := by
  cases φ <;> simp only [formulaSize]
  all_goals omega

end FormulaSize

section ExactWord

variable {α : Type u}

/-- Atomic order formula `x < y` in `k` bound variables over `wordLanguage α`. -/
def varLt {k : ℕ} (x y : Fin k) : (WordMSO.wordLanguage α).BoundedFormula Empty k :=
  WordMSO.wordLanguage.ltSymb.boundedFormula₂ (Term.var (.inr x)) (Term.var (.inr y))

/-- Atomic letter formula `P_a(x)` in `k` bound variables over `wordLanguage α`. -/
def varLetter (a : α) {k : ℕ} (x : Fin k) : (WordMSO.wordLanguage α).BoundedFormula Empty k :=
  (WordMSO.wordLanguage.letterSymb a).boundedFormula₁ (Term.var (.inr x))

/-- First-position formula `first(x) := ¬ ∃ y, y < x`. -/
def firstFormula {k : ℕ} (x : Fin k) : (WordMSO.wordLanguage α).BoundedFormula Empty k :=
  (varLt (Fin.last k) x.castSucc).ex.not

/-- Last-position formula `last(x) := ¬ ∃ y, x < y`. -/
def lastFormula {k : ℕ} (x : Fin k) : (WordMSO.wordLanguage α).BoundedFormula Empty k :=
  (varLt x.castSucc (Fin.last k)).ex.not

/-- Immediate-successor formula `succ(x, y) := x < y ∧ ¬ ∃ z, (x < z ∧ z < y)`. -/
def succFormula {k : ℕ} (x y : Fin k) : (WordMSO.wordLanguage α).BoundedFormula Empty k :=
  varLt x y ⊓ (varLt x.castSucc (Fin.last k) ⊓ varLt (Fin.last k) y.castSucc).ex.not

private theorem realize_varLt (w : List α) {k : ℕ} (x y : Fin k) (xs : Fin k → Fin w.length) :
    (let := WordMSO.wordStructure w;
      (varLt (α := α) x y).Realize (default : Empty → Fin w.length) xs) ↔ xs x < xs y := by
  let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
  simp only [varLt, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  exact WordMSO.wordStructure.relMap_ltSymb w ![xs x, xs y]

private theorem realize_varLetter (w : List α) (a : α) {k : ℕ} (x : Fin k)
    (xs : Fin k → Fin w.length) :
    (let := WordMSO.wordStructure w;
      (varLetter a x).Realize (default : Empty → Fin w.length) xs) ↔ w[xs x] = a := by
  let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
  simp only [varLetter, BoundedFormula.realize_rel₁, Term.realize_var, Sum.elim_inr]
  exact WordMSO.wordStructure.relMap_letterSymb w a ![xs x]

@[simp]
theorem formulaSize_varLt {k : ℕ} (x y : Fin k) :
    formulaSize (varLt (α := α) x y) = 1 :=
  formulaSize_rel _ _

@[simp]
theorem formulaSize_varLetter (a : α) {k : ℕ} (x : Fin k) :
    formulaSize (varLetter a x) = 1 :=
  formulaSize_rel _ _

@[simp]
theorem quantifierRank_varLt {k : ℕ} (x y : Fin k) :
    FO.quantifierRank (varLt (α := α) x y) = 0 :=
  FO.quantifierRank_relations_boundedFormula₂ _ _ _

@[simp]
theorem quantifierRank_varLetter (a : α) {k : ℕ} (x : Fin k) :
    FO.quantifierRank (varLetter a x) = 0 :=
  FO.quantifierRank_relations_boundedFormula₁ _ _

@[simp]
theorem quantifierRank_firstFormula {k : ℕ} (x : Fin k) :
    FO.quantifierRank (firstFormula (α := α) x) = 1 := by
  simp [firstFormula]

@[simp]
theorem quantifierRank_lastFormula {k : ℕ} (x : Fin k) :
    FO.quantifierRank (lastFormula (α := α) x) = 1 := by
  simp [lastFormula]

@[simp]
theorem quantifierRank_succFormula {k : ℕ} (x y : Fin k) :
    FO.quantifierRank (succFormula (α := α) x y) = 1 := by
  simp [succFormula]

/-- Satisfaction of `firstFormula`: holds at `x` iff `x` is position `0`. -/
theorem realize_firstFormula (w : List α) {k : ℕ} (x : Fin k) (xs : Fin k → Fin w.length) :
    (let := WordMSO.wordStructure w;
      (firstFormula (α := α) x).Realize (default : Empty → Fin w.length) xs) ↔ (xs x).1 = 0 := by
  let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
  simp only [firstFormula, BoundedFormula.realize_not, BoundedFormula.realize_ex]
  have hstep : ∀ y : Fin w.length,
      (varLt (α := α) (Fin.last k) x.castSucc).Realize default (Fin.snoc xs y) ↔ y < xs x := by
    intro y
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
      realize_varLt w (Fin.last k) x.castSucc (Fin.snoc xs y)
  simp only [hstep, not_exists, not_lt]
  constructor
  · intro h
    have h0 : xs x ≤ ⟨0, Nat.pos_of_ne_zero (by
        intro hw
        exact absurd (xs x).2 (by omega))⟩ := h _
    exact Nat.le_zero.1 h0
  · intro h y
    change (xs x).1 ≤ y.1
    omega

/-- Satisfaction of `lastFormula`: holds at `x` iff `x` is the last position `|w| - 1`. -/
theorem realize_lastFormula (w : List α) {k : ℕ} (x : Fin k) (xs : Fin k → Fin w.length) :
    (let := WordMSO.wordStructure w;
      (lastFormula (α := α) x).Realize (default : Empty → Fin w.length) xs) ↔
        (xs x).1 + 1 = w.length := by
  let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
  simp only [lastFormula, BoundedFormula.realize_not, BoundedFormula.realize_ex]
  have hstep : ∀ y : Fin w.length,
      (varLt (α := α) x.castSucc (Fin.last k)).Realize default (Fin.snoc xs y) ↔ xs x < y := by
    intro y
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using
      realize_varLt w x.castSucc (Fin.last k) (Fin.snoc xs y)
  simp only [hstep, not_exists, not_lt]
  constructor
  · intro h
    have hlt := (xs x).2
    have hlast : ⟨w.length - 1, by omega⟩ ≤ xs x := h ⟨w.length - 1, by omega⟩
    change w.length - 1 ≤ (xs x).1 at hlast
    omega
  · intro h y
    have hy := y.2
    change y.1 ≤ (xs x).1
    omega

/-- Satisfaction of `succFormula`: holds at `(x, y)` iff `y = x + 1`. -/
theorem realize_succFormula (w : List α) {k : ℕ} (x y : Fin k) (xs : Fin k → Fin w.length) :
    (let := WordMSO.wordStructure w;
      (succFormula (α := α) x y).Realize (default : Empty → Fin w.length) xs) ↔
        (xs x).1 + 1 = (xs y).1 := by
  let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
  simp only [succFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex]
  have hxy := realize_varLt w x y xs
  have hmid : ∀ z : Fin w.length,
      ((varLt (α := α) x.castSucc (Fin.last k)).Realize default (Fin.snoc xs z) ∧
        (varLt (α := α) (Fin.last k) y.castSucc).Realize default (Fin.snoc xs z)) ↔
        xs x < z ∧ z < xs y := by
    intro z
    rw [realize_varLt w x.castSucc (Fin.last k) (Fin.snoc xs z),
      realize_varLt w (Fin.last k) y.castSucc (Fin.snoc xs z)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [hxy, hmid, Fin.lt_def]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hlt2 : (xs x).1 + 1 < (xs y).1 := by omega
    refine hno ⟨⟨(xs x).1 + 1, by have := (xs y).2; omega⟩, ?_, ?_⟩
    · dsimp only
      omega
    · dsimp only
      exact hlt2
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz1, hz2⟩
    omega

/-- Lemma 4.1 (`lem:distance`): balanced first-order distance formula `Dist_d(x, y)`. -/
def distFormula :
    ℕ → ∀ {k : ℕ}, Fin k → Fin k → (WordMSO.wordLanguage α).BoundedFormula Empty k
  | 0, _, x, y => Term.bdEqual (Term.var (.inr x)) (Term.var (.inr y))
  | 1, _, x, y => succFormula x y
  | d + 2, k, x, y =>
    (distFormula ((d + 2) / 2) x.castSucc (Fin.last k) ⊓
      distFormula (((d + 2) + 1) / 2) (Fin.last k) y.castSucc).ex
termination_by d => d
decreasing_by all_goals omega

/-- Lemma 4.1 (`lem:distance`, semantics): `Dist_d(x, y)` holds in `wordStructure w` iff `y` lies
exactly `d` successor-steps to the right of `x`. -/
theorem realize_distFormula (w : List α) :
    ∀ (d : ℕ) {k : ℕ} (x y : Fin k) (xs : Fin k → Fin w.length),
      (let := WordMSO.wordStructure w;
        (distFormula (α := α) d x y).Realize (default : Empty → Fin w.length) xs) ↔
          (xs x).1 + d = (xs y).1
  | 0, k, x, y, xs => by
    let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
    simp only [distFormula, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      Nat.add_zero]
    exact Fin.ext_iff
  | 1, k, x, y, xs => by
    rw [distFormula]
    exact realize_succFormula w x y xs
  | d + 2, k, x, y, xs => by
    let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
    rw [distFormula]
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    have hL : ∀ z : Fin w.length,
        (distFormula (α := α) ((d + 2) / 2) x.castSucc (Fin.last k)).Realize default
          (Fin.snoc xs z) ↔ (xs x).1 + (d + 2) / 2 = z.1 := by
      intro z
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        realize_distFormula w ((d + 2) / 2) x.castSucc (Fin.last k) (Fin.snoc xs z)
    have hR : ∀ z : Fin w.length,
        (distFormula (α := α) (((d + 2) + 1) / 2) (Fin.last k) y.castSucc).Realize default
          (Fin.snoc xs z) ↔ z.1 + ((d + 2) + 1) / 2 = (xs y).1 := by
      intro z
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
        realize_distFormula w (((d + 2) + 1) / 2) (Fin.last k) y.castSucc (Fin.snoc xs z)
    simp only [hL, hR]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      omega
    · intro h
      have hlt : (xs x).1 + (d + 2) / 2 < w.length := by
        have := (xs y).2
        omega
      refine ⟨⟨(xs x).1 + (d + 2) / 2, hlt⟩, rfl, ?_⟩
      dsimp only
      omega
termination_by d => d
decreasing_by all_goals omega

/-- Lemma 4.1 (`lem:distance`, `d = 0` rank): `Dist_0` has quantifier rank `0`. -/
@[simp]
theorem quantifierRank_distFormula_zero {k : ℕ} (x y : Fin k) :
    FO.quantifierRank (distFormula (α := α) 0 x y) = 0 := by
  simp [distFormula]

/-- Lemma 4.1 (`lem:distance`, `d ≥ 1` rank): `qr(Dist_d) ≤ ⌈log₂ d⌉ + 1`. -/
theorem quantifierRank_distFormula_le :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {k : ℕ} (x y : Fin k),
      FO.quantifierRank (distFormula (α := α) d x y) ≤ Nat.clog 2 d + 1
  | 0, hd, _, _, _ => absurd hd (by omega)
  | 1, _, k, x, y => by simp [distFormula]
  | d + 2, _, k, x, y => by
    rw [distFormula, FO.quantifierRank_ex, FO.quantifierRank_inf]
    have h1 := quantifierRank_distFormula_le (d := (d + 2) / 2) (by omega)
      x.castSucc (Fin.last k)
    have h2 := quantifierRank_distFormula_le (d := ((d + 2) + 1) / 2) (by omega)
      (Fin.last k) y.castSucc
    have hmono : Nat.clog 2 ((d + 2) / 2) ≤ Nat.clog 2 (((d + 2) + 1) / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hclog : Nat.clog 2 (((d + 2) + 1) / 2) + 1 ≤ Nat.clog 2 (d + 2) := by
      set c := Nat.clog 2 (d + 2)
      have hc1 : 1 ≤ c := by
        by_contra h0
        have hc0 : c = 0 := by omega
        have hle : d + 2 ≤ 2 ^ c := Nat.le_pow_clog (show 1 < 2 by omega) (d + 2)
        rw [hc0] at hle
        omega
      have hpow : d + 2 ≤ 2 ^ c := Nat.le_pow_clog (show 1 < 2 by omega) (d + 2)
      have hpow2 : 2 ^ c = 2 * 2 ^ (c - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hc1, pow_succ']
      have hhalf : ((d + 2) + 1) / 2 ≤ 2 ^ (c - 1) := by omega
      have hle' : Nat.clog 2 (((d + 2) + 1) / 2) ≤ c - 1 :=
        (Nat.clog_le_iff_le_pow (show 1 < 2 by omega)).2 hhalf
      omega
    omega
termination_by d => d
decreasing_by all_goals omega

/-- Lemma 4.1 (`lem:distance`, general rank bound): for every `d : ℕ`,
`qr(Dist_d) ≤ Nat.clog 2 d + 1`. -/
theorem quantifierRank_distFormula_le_all (d : ℕ) {k : ℕ} (x y : Fin k) :
    FO.quantifierRank (distFormula (α := α) d x y) ≤ Nat.clog 2 d + 1 := by
  cases d with
  | zero => simp
  | succ d => exact quantifierRank_distFormula_le (Nat.succ_pos d) x y

/-- Tree-size bound `formulaSize (distFormula d x y) ≤ 40 * d - 10` for `d ≥ 1` (Section 9.1). -/
theorem formulaSize_distFormula_le_aux :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {k : ℕ} (x y : Fin k),
      formulaSize (distFormula (α := α) d x y) ≤ 40 * d - 10
  | 0, hd, _, _, _ => absurd hd (by omega)
  | 1, _, k, x, y => by
    rw [distFormula]
    simp only [succFormula, formulaSize_inf, formulaSize_not, formulaSize_ex, formulaSize_varLt]
    omega
  | d + 2, _, k, x, y => by
    rw [distFormula, formulaSize_ex, formulaSize_inf]
    have h1 := formulaSize_distFormula_le_aux (d := (d + 2) / 2) (by omega)
      x.castSucc (Fin.last k)
    have h2 := formulaSize_distFormula_le_aux (d := ((d + 2) + 1) / 2) (by omega)
      (Fin.last k) y.castSucc
    omega
termination_by d => d
decreasing_by all_goals omega

/-- Linear formula-size bound `S(d) = O(d)` for balanced distance formulas (Section 9.1):
`formulaSize (distFormula d x y) ≤ 40 * d + 1` for all `d`. -/
theorem formulaSize_distFormula_le (d : ℕ) {k : ℕ} (x y : Fin k) :
    formulaSize (distFormula (α := α) d x y) ≤ 40 * d + 1 := by
  cases d with
  | zero => simp [distFormula]
  | succ d =>
    have h := formulaSize_distFormula_le_aux (α := α) (d := d + 1) (Nat.succ_pos d) x y
    omega

/-- Lemma 4.2 (`lem:length`): exact-length sentence `λ_m` defining words of length `m`. -/
def exactLengthSentence : ℕ → (WordMSO.wordLanguage α).Sentence
  | 0 => (Term.bdEqual (Term.var (.inr (0 : Fin 1))) (Term.var (.inr (0 : Fin 1)))).ex.not
  | m + 1 =>
    (((firstFormula (0 : Fin 2) ⊓ lastFormula (1 : Fin 2)) ⊓
      distFormula m (0 : Fin 2) (1 : Fin 2)).ex).ex

/-- Lemma 4.2 (`lem:length`, semantics): `w ⊨ λ_m` iff `|w| = m`. -/
theorem mem_language_exactLengthSentence_iff (m : ℕ) (w : List α) :
    w ∈ WordMSO.WordFO.language (exactLengthSentence (α := α) m) ↔ w.length = m := by
  let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
  change BoundedFormula.Realize (exactLengthSentence m) default default ↔ w.length = m
  cases m with
  | zero =>
    simp only [exactLengthSentence, BoundedFormula.realize_not, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
    exact ⟨fun h => Nat.eq_zero_of_not_pos fun hp => h ⟨⟨0, hp⟩, trivial⟩,
      fun h ⟨i, _⟩ => absurd i.2 (by omega)⟩
  | succ m =>
    simp only [exactLengthSentence, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
    have hstep : ∀ (f l : Fin w.length),
        let xs : Fin 2 → Fin w.length := Fin.snoc (Fin.snoc default f) l
        (((firstFormula (α := α) (0 : Fin 2)).Realize default xs ∧
          (lastFormula (α := α) (1 : Fin 2)).Realize default xs) ∧
          (distFormula (α := α) m (0 : Fin 2) (1 : Fin 2)).Realize default xs) ↔
          (f.1 = 0 ∧ l.1 + 1 = w.length) ∧ f.1 + m = l.1 := by
      intro f l
      dsimp only
      have h0 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin w.length) f) l : Fin 2 → _) 0 = f :=
        rfl
      have h1 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin w.length) f) l : Fin 2 → _) 1 = l :=
        rfl
      rw [realize_firstFormula w (0 : Fin 2), realize_lastFormula w (1 : Fin 2),
        realize_distFormula w m (0 : Fin 2) (1 : Fin 2), h0, h1]
    simp only [hstep]
    constructor
    · rintro ⟨f, l, ⟨hf, hl⟩, hd⟩
      omega
    · intro hw
      exact ⟨⟨0, by omega⟩, ⟨m, by omega⟩, ⟨rfl, by dsimp only; omega⟩, by simp⟩

/-- Lemma 4.2 (`lem:length`, `m = 0` rank): `qr(λ_0) = 1`. -/
@[simp]
theorem quantifierRank_exactLengthSentence_zero :
    FO.quantifierRank (exactLengthSentence (α := α) 0) = 1 := by
  simp [exactLengthSentence]

/-- Lemma 4.2 (`lem:length`, `m ≥ 1` rank): `qr(λ_m) ≤ ⌈log₂ m⌉ + 3`. -/
theorem quantifierRank_exactLengthSentence_le {m : ℕ} (hm : 1 ≤ m) :
    FO.quantifierRank (exactLengthSentence (α := α) m) ≤ Nat.clog 2 m + 3 := by
  cases m with
  | zero => exact absurd hm (by omega)
  | succ m =>
    simp only [exactLengthSentence, FO.quantifierRank_ex, FO.quantifierRank_inf,
      quantifierRank_firstFormula, quantifierRank_lastFormula, max_self]
    have hdist := quantifierRank_distFormula_le_all (α := α) m (0 : Fin 2) (1 : Fin 2)
    have hmono : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
    omega

/-- Explicit finite conjunction over a list of bounded formulas, preserving determinism for
formula-tree size bounds. -/
def listConj {L : FirstOrder.Language} {β : Type*} {k : ℕ} :
    List (L.BoundedFormula β k) → L.BoundedFormula β k
  | [] => ⊤
  | φ :: rest => φ ⊓ listConj rest

/-- Explicit finite disjunction over a list of bounded formulas. -/
def listDisj {L : FirstOrder.Language} {β : Type*} {k : ℕ} :
    List (L.BoundedFormula β k) → L.BoundedFormula β k
  | [] => ⊥
  | φ :: rest => φ ⊔ listDisj rest

theorem realize_listConj {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {β : Type*} {k : ℕ} (fs : List (L.BoundedFormula β k)) (v : β → M) (xs : Fin k → M) :
    (listConj fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp [listConj]
  | cons φ rest ih =>
    simp [listConj, ih]

theorem realize_listDisj {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {β : Type*} {k : ℕ} (fs : List (L.BoundedFormula β k)) (v : β → M) (xs : Fin k → M) :
    (listDisj fs).Realize v xs ↔ ∃ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp [listDisj]
  | cons φ rest ih =>
    simp [listDisj, ih]

theorem quantifierRank_listConj_le {L : FirstOrder.Language} {β : Type*} {k : ℕ}
    {fs : List (L.BoundedFormula β k)} {q : ℕ} (h : ∀ φ ∈ fs, FO.quantifierRank φ ≤ q) :
    FO.quantifierRank (listConj fs) ≤ q := by
  induction fs with
  | nil => simp [listConj]
  | cons φ rest ih =>
    simp only [listConj, FO.quantifierRank_inf, max_le_iff]
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem quantifierRank_listDisj_le {L : FirstOrder.Language} {β : Type*} {k : ℕ}
    {fs : List (L.BoundedFormula β k)} {q : ℕ} (h : ∀ φ ∈ fs, FO.quantifierRank φ ≤ q) :
    FO.quantifierRank (listDisj fs) ≤ q := by
  induction fs with
  | nil => simp [listDisj]
  | cons φ rest ih =>
    simp only [listDisj, FO.quantifierRank_sup, max_le_iff]
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem formulaSize_listConj {L : FirstOrder.Language} {β : Type*} {k : ℕ}
    (fs : List (L.BoundedFormula β k)) :
    formulaSize (listConj fs) = (fs.map (fun φ => formulaSize φ + 5)).sum + 3 := by
  induction fs with
  | nil => simp [listConj]
  | cons φ rest ih =>
    simp only [listConj, formulaSize_inf, ih, List.map_cons, List.sum_cons]
    omega

theorem formulaSize_listDisj {L : FirstOrder.Language} {β : Type*} {k : ℕ}
    (fs : List (L.BoundedFormula β k)) :
    formulaSize (listDisj fs) = (fs.map (fun φ => formulaSize φ + 3)).sum + 1 := by
  induction fs with
  | nil => simp [listDisj]
  | cons φ rest ih =>
    simp only [listDisj, formulaSize_sup, ih, List.map_cons, List.sum_cons]
    omega

/-- The `i`-th letter conjunct `∃ x, Dist_i(f, x) ∧ P_{a}(x)` inside `χ_w`. -/
private def letterAtFormula (i : ℕ) (a : α) : (WordMSO.wordLanguage α).BoundedFormula Empty 2 :=
  (distFormula i (0 : Fin 2).castSucc (Fin.last 2) ⊓ varLetter a (Fin.last 2)).ex

private theorem realize_letterAtFormula (w : List α) (i : ℕ) (a : α)
    (xs : Fin 2 → Fin w.length) :
    (let := WordMSO.wordStructure w;
      (letterAtFormula i a).Realize (default : Empty → Fin w.length) xs) ↔
        ∃ x : Fin w.length, (xs 0).1 + i = x.1 ∧ w[x] = a := by
  let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
  simp only [letterAtFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf]
  refine exists_congr fun x => ?_
  rw [realize_distFormula w i (0 : Fin 2).castSucc (Fin.last 2) (Fin.snoc xs x),
    realize_varLetter w a (Fin.last 2) (Fin.snoc xs x)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- List of letter-check conjuncts for positions `0, ..., |w| - 1` of a word `w`. -/
private def wordLetterChecks (w : List α) :
    List ((WordMSO.wordLanguage α).BoundedFormula Empty 2) :=
  (List.finRange w.length).map fun i => letterAtFormula i.1 w[i]

/-- Lemma 4.3 (`lem:exact-word`): exact-word sentence `χ_w` defining `{w}`. -/
def exactWordSentence : List α → (WordMSO.wordLanguage α).Sentence
  | [] => exactLengthSentence 0
  | w@(_ :: _) =>
    ((((firstFormula (0 : Fin 2) ⊓ lastFormula (1 : Fin 2)) ⊓
      distFormula (w.length - 1) (0 : Fin 2) (1 : Fin 2)) ⊓
      listConj (wordLetterChecks w)).ex).ex

private theorem list_sum_le_length_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hrest := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-- Lemma 4.3 (`lem:exact-word`, semantics): `v ⊨ χ_w` iff `v = w`. -/
theorem mem_language_exactWordSentence_iff (w v : List α) :
    v ∈ WordMSO.WordFO.language (exactWordSentence w) ↔ v = w := by
  cases w with
  | nil =>
    simpa only [exactWordSentence, List.length_eq_zero_iff] using
      mem_language_exactLengthSentence_iff (α := α) 0 v
  | cons a rest =>
    let : (WordMSO.wordLanguage α).Structure (Fin v.length) := WordMSO.wordStructure v
    change BoundedFormula.Realize (exactWordSentence (a :: rest)) default default ↔ v = a :: rest
    simp only [exactWordSentence, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_listConj]
    have hstep : ∀ (f l : Fin v.length),
        let xs : Fin 2 → Fin v.length := Fin.snoc (Fin.snoc default f) l
        ((((firstFormula (α := α) (0 : Fin 2)).Realize default xs ∧
          (lastFormula (α := α) (1 : Fin 2)).Realize default xs) ∧
          (distFormula (α := α) ((a :: rest).length - 1) (0 : Fin 2) (1 : Fin 2)).Realize
            default xs) ∧
          ∀ φ ∈ wordLetterChecks (a :: rest), φ.Realize default xs) ↔
          (((f.1 = 0 ∧ l.1 + 1 = v.length) ∧ f.1 + ((a :: rest).length - 1) = l.1) ∧
            ∀ i : Fin (a :: rest).length,
              ∃ x : Fin v.length, f.1 + i.1 = x.1 ∧ v[x] = (a :: rest)[i]) := by
      intro f l
      dsimp only
      have h0 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin v.length) f) l : Fin 2 → _) 0 = f :=
        rfl
      have h1 : (Fin.snoc (Fin.snoc (default : Fin 0 → Fin v.length) f) l : Fin 2 → _) 1 = l :=
        rfl
      rw [realize_firstFormula v (0 : Fin 2), realize_lastFormula v (1 : Fin 2),
        realize_distFormula v ((a :: rest).length - 1) (0 : Fin 2) (1 : Fin 2), h0, h1]
      refine and_congr Iff.rfl ?_
      simp only [wordLetterChecks, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
      refine forall_congr' fun i => ?_
      simpa only [h0] using realize_letterAtFormula v i.1 (a :: rest)[i]
        (Fin.snoc (Fin.snoc default f) l)
    simp only [hstep]
    constructor
    · rintro ⟨f, l, ⟨⟨hf, hl⟩, hd⟩, hlet⟩
      have hlen : v.length = (a :: rest).length := by
        have hwpos : 1 ≤ (a :: rest).length := by simp
        omega
      refine List.ext_getElem hlen fun i hi1 hi2 => ?_
      obtain ⟨x, hx1, hx2⟩ := hlet ⟨i, hi2⟩
      have hxi : x = ⟨i, hi1⟩ := Fin.ext (by omega)
      simpa [hxi] using hx2
    · rintro rfl
      have hwpos : 1 ≤ (a :: rest).length := by simp
      refine ⟨⟨0, by omega⟩, ⟨(a :: rest).length - 1, by omega⟩,
        ⟨⟨rfl, by dsimp only; omega⟩, by dsimp only; omega⟩, ?_⟩
      intro i
      exact ⟨i, by simp, rfl⟩

/-- Lemma 4.3 (`lem:exact-word`, `w = []` rank): `qr(χ_ε) = 1`. -/
@[simp]
theorem quantifierRank_exactWordSentence_nil :
    FO.quantifierRank (exactWordSentence ([] : List α)) = 1 :=
  quantifierRank_exactLengthSentence_zero

/-- Lemma 4.3 (`lem:exact-word`, `|w| ≥ 1` rank): `qr(χ_w) ≤ ⌈log₂ |w|⌉ + 4`. -/
theorem quantifierRank_exactWordSentence_le {w : List α} (hw : 1 ≤ w.length) :
    FO.quantifierRank (exactWordSentence w) ≤ Nat.clog 2 w.length + 4 := by
  cases w with
  | nil => exact absurd hw (by simp)
  | cons a rest =>
    simp only [exactWordSentence, FO.quantifierRank_ex, FO.quantifierRank_inf,
      quantifierRank_firstFormula, quantifierRank_lastFormula, max_self]
    have hdist := quantifierRank_distFormula_le_all (α := α)
      ((a :: rest).length - 1) (0 : Fin 2) (1 : Fin 2)
    have hmono1 : Nat.clog 2 ((a :: rest).length - 1) ≤ Nat.clog 2 (a :: rest).length :=
      Nat.clog_mono_right 2 (Nat.sub_le _ _)
    have hconj : FO.quantifierRank (listConj (wordLetterChecks (a :: rest))) ≤
        Nat.clog 2 (a :: rest).length + 2 := by
      refine quantifierRank_listConj_le fun φ hφ => ?_
      simp only [wordLetterChecks, List.mem_map, List.mem_finRange, true_and] at hφ
      obtain ⟨i, rfl⟩ := hφ
      simp only [letterAtFormula, FO.quantifierRank_ex, FO.quantifierRank_inf,
        quantifierRank_varLetter, Nat.max_zero]
      have hi := quantifierRank_distFormula_le_all (α := α) i.1 (0 : Fin 2).castSucc (Fin.last 2)
      have hmi : Nat.clog 2 i.1 ≤ Nat.clog 2 (a :: rest).length :=
        Nat.clog_mono_right 2 i.2.le
      omega
    omega

/-- Lemma 4.3 (`lem:exact-word`, unified rank bound for `|w| ≤ n`):
`qr(χ_w) ≤ ⌈log₂ n⌉ + 4`. -/
theorem quantifierRank_exactWordSentence_le_of_length_le {w : List α} {n : ℕ}
    (hw : w.length ≤ n) :
    FO.quantifierRank (exactWordSentence w) ≤ Nat.clog 2 n + 4 := by
  cases w with
  | nil =>
    rw [quantifierRank_exactWordSentence_nil]
    omega
  | cons a rest =>
    have h1 := quantifierRank_exactWordSentence_le (w := a :: rest) (by simp)
    have h2 : Nat.clog 2 (a :: rest).length ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hw
    omega

/-- Quadratic formula-size bound `|χ_w| = O(|w|^2)` for exact-word sentences (Section 9.1):
`formulaSize (exactWordSentence w) ≤ 40 * w.length ^ 2 + 120 * w.length + 80`. -/
theorem formulaSize_exactWordSentence_le (w : List α) :
    formulaSize (exactWordSentence w) ≤ 40 * w.length ^ 2 + 120 * w.length + 80 := by
  cases w with
  | nil =>
    simp [exactWordSentence, exactLengthSentence]
  | cons a rest =>
    simp only [exactWordSentence, formulaSize_ex, formulaSize_inf, formulaSize_listConj]
    have hfirst : formulaSize (firstFormula (α := α) (0 : Fin 2)) = 8 := by
      simp [firstFormula]
    have hlast : formulaSize (lastFormula (α := α) (1 : Fin 2)) = 8 := by
      simp [lastFormula]
    rw [hfirst, hlast]
    have hdist := formulaSize_distFormula_le (α := α) ((a :: rest).length - 1)
      (0 : Fin 2) (1 : Fin 2)
    have hsum : ((wordLetterChecks (a :: rest)).map fun φ => formulaSize φ + 5).sum ≤
        (a :: rest).length * (40 * (a :: rest).length + 17) := by
      have hlen : ((wordLetterChecks (a :: rest)).map fun φ => formulaSize φ + 5).length =
          (a :: rest).length := by
        simp [wordLetterChecks]
      calc
        ((wordLetterChecks (a :: rest)).map fun φ => formulaSize φ + 5).sum
            ≤ ((wordLetterChecks (a :: rest)).map fun φ => formulaSize φ + 5).length *
                (40 * (a :: rest).length + 17) := by
              refine list_sum_le_length_mul fun x hx => ?_
              simp only [wordLetterChecks, List.map_map, List.mem_map, List.mem_finRange,
                true_and, Function.comp_apply] at hx
              obtain ⟨i, rfl⟩ := hx
              simp only [letterAtFormula, formulaSize_ex, formulaSize_inf, formulaSize_varLetter]
              have hi := formulaSize_distFormula_le (α := α) i.1 (0 : Fin 2).castSucc (Fin.last 2)
              have hilt : i.1 ≤ (a :: rest).length := i.2.le
              omega
        _ = (a :: rest).length * (40 * (a :: rest).length + 17) := by rw [hlen]
    have hsq : (a :: rest).length * (40 * (a :: rest).length + 17) =
        40 * (a :: rest).length ^ 2 + 17 * (a :: rest).length := by
      ring
    have hdist' :
        formulaSize (distFormula (α := α) ((a :: rest).length - 1) (0 : Fin 2) (1 : Fin 2)) ≤
          40 * (a :: rest).length + 1 := hdist.trans (by omega)
    linarith

/-- Finite list of all words of length at most `n` over a finite alphabet `α`. -/
noncomputable def wordsUpTo [Finite α] (n : ℕ) : List (List α) :=
  let : Fintype α := Fintype.ofFinite α
  (List.range (n + 1)).flatMap fun m =>
    (Finset.univ : Finset (Fin m → α)).toList.map List.ofFn

theorem mem_wordsUpTo [Finite α] {n : ℕ} {w : List α} :
    w ∈ wordsUpTo n ↔ w.length ≤ n := by
  classical
  simp only [wordsUpTo, List.mem_flatMap, List.mem_range, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, f, rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro hw
    exact ⟨w.length, Nat.lt_succ_of_le hw, fun i => w[i], by simp⟩

/-- Finite-horizon classifier sentence `φ_{L, n} = ⋁_{w ∈ L ∩ Σ^{≤ n}} χ_w` (Theorem 4.4). -/
noncomputable def horizonClassifierSentence [Finite α] (L : _root_.Language α) (n : ℕ) :
    (WordMSO.wordLanguage α).Sentence := by
  classical
  exact listDisj (((wordsUpTo n).filter (fun w => decide (w ∈ L))).map exactWordSentence)

/-- Correctness of `φ_{L, n}` on all words of length at most `n` (Theorem 4.4). -/
theorem mem_language_horizonClassifierSentence_iff [Finite α] (L : _root_.Language α) (n : ℕ)
    {v : List α} (hv : v.length ≤ n) :
    v ∈ WordMSO.WordFO.language (horizonClassifierSentence L n) ↔ v ∈ L := by
  classical
  let : (WordMSO.wordLanguage α).Structure (Fin v.length) := WordMSO.wordStructure v
  change BoundedFormula.Realize (horizonClassifierSentence L n) default default ↔ v ∈ L
  simp only [horizonClassifierSentence, realize_listDisj, List.mem_map, List.mem_filter,
    mem_wordsUpTo, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨w, ⟨_, hwL⟩, rfl⟩, hsat⟩
    have hvEq : v = w := (mem_language_exactWordSentence_iff w v).1 hsat
    exact hvEq ▸ hwL
  · intro hvL
    exact ⟨exactWordSentence v, ⟨v, ⟨hv, hvL⟩, rfl⟩,
      (mem_language_exactWordSentence_iff v v).2 rfl⟩

/-- Quantifier rank of `φ_{L, n}` is at most `⌈log₂ n⌉ + 4` (Theorem 4.4). -/
theorem quantifierRank_horizonClassifierSentence_le [Finite α] (L : _root_.Language α) (n : ℕ) :
    FO.quantifierRank (horizonClassifierSentence L n) ≤ Nat.clog 2 n + 4 := by
  classical
  refine quantifierRank_listDisj_le fun φ hφ => ?_
  simp only [List.mem_map, List.mem_filter, mem_wordsUpTo] at hφ
  obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hφ
  exact quantifierRank_exactWordSentence_le_of_length_le hw

/-- Remark 4.5 (`rem:rank-versus-size`): exact count of words of length at most `n` over a finite
alphabet `α`. -/
theorem card_words_le_eq_sum [Fintype α] (n : ℕ) :
    Nat.card {w : List α // w.length ≤ n} = ∑ m ∈ Finset.range (n + 1), (Fintype.card α) ^ m := by
  classical
  have e : {w : List α // w.length ≤ n} ≃ Σ m : Fin (n + 1), Fin m.1 → α :=
    { toFun := fun w => ⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, fun i => w.1[i]⟩
      invFun := fun p => ⟨List.ofFn p.2, by
        simp only [List.length_ofFn]
        exact Nat.le_of_lt_succ p.1.2⟩
      left_inv := fun w => Subtype.ext (by simp)
      right_inv := fun ⟨⟨m, hm⟩, f⟩ => by
        refine Sigma.ext (Fin.ext (by simp)) ?_
        refine (Fin.heq_fun_iff (by simp)).2 fun i => ?_
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun m => (Fintype.card α) ^ m) (n + 1)]

/-- Remark 4.5 (`rem:rank-versus-size`, unary case): when `|Σ| = 1`, `|Σ^{≤ n}| = n + 1`. -/
theorem card_words_le_of_card_eq_one [Fintype α] (hcard : Fintype.card α = 1) (n : ℕ) :
    Nat.card {w : List α // w.length ≤ n} = n + 1 := by
  rw [card_words_le_eq_sum, hcard]
  simp

/-- Remark 4.5 (`rem:rank-versus-size`, `|Σ| ≥ 2` case):
`(|Σ| - 1) * |Σ^{≤ n}| = |Σ|^{n + 1} - 1`. -/
theorem card_words_le_of_two_le_card [Fintype α] (hcard : 2 ≤ Fintype.card α) (n : ℕ) :
    (Fintype.card α - 1) * Nat.card {w : List α // w.length ≤ n} =
      (Fintype.card α) ^ (n + 1) - 1 := by
  rw [card_words_le_eq_sum]
  have hgeom : ∀ k : ℕ, ((Fintype.card α : ℤ) - 1) *
      ∑ m ∈ Finset.range (k + 1), (Fintype.card α : ℤ) ^ m =
        (Fintype.card α : ℤ) ^ (k + 1) - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h1 : 1 ≤ Fintype.card α := by omega
  have h2 : 1 ≤ (Fintype.card α) ^ (n + 1) := Nat.one_le_pow _ _ h1
  zify [h1, h2]
  exact hgeom n

/-- Length of `wordsUpTo n` equals `∑_{m=0}^n |Σ|^m`. -/
private theorem length_wordsUpTo [Fintype α] (n : ℕ) :
    (wordsUpTo (α := α) n).length = ∑ m ∈ Finset.range (n + 1), (Fintype.card α) ^ m := by
  classical
  have hstep : ∀ k : ℕ,
      ((List.range k).map fun m =>
        ((Finset.univ : Finset (Fin m → α)).toList.map List.ofFn).length).sum =
        ∑ m ∈ Finset.range k, (Fintype.card α) ^ m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp [Finset.length_toList]
  have hlen : (wordsUpTo (α := α) n).length =
      ((List.range (n + 1)).map fun m =>
        ((Finset.univ : Finset (Fin m → α)).toList.map List.ofFn).length).sum := by
    simp only [wordsUpTo, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro m _
    simp only [List.length_map, Finset.length_toList, Finset.card_univ]
    exact @Fintype.card_congr _ _
      (@Pi.instFintype (Fin m) (fun _ => α) _ _ fun _ => Fintype.ofFinite α) _
      (Equiv.refl (Fin m → α))
  rw [hlen, hstep]

/-- Tree-size upper bound for the naive finite-horizon classifier `φ_{L, n}` (Section 9.1):
`|φ_{L, n}| ≤ (40 n^2 + 120 n + 83) * ∑_{m=0}^n |Σ|^m + 1`. -/
theorem formulaSize_horizonClassifierSentence_le [Fintype α] (L : _root_.Language α) (n : ℕ) :
    formulaSize (horizonClassifierSentence L n) ≤
      (40 * n ^ 2 + 120 * n + 83) * (∑ m ∈ Finset.range (n + 1), (Fintype.card α) ^ m) + 1 := by
  classical
  simp only [horizonClassifierSentence, formulaSize_listDisj]
  set ls := (wordsUpTo (α := α) n).filter (fun w => decide (w ∈ L))
  have hlen_le : ls.length ≤ ∑ m ∈ Finset.range (n + 1), (Fintype.card α) ^ m := by
    rw [← length_wordsUpTo n]
    exact List.length_filter_le _ _
  have hsum : ((ls.map exactWordSentence).map fun φ => formulaSize φ + 3).sum ≤
      ls.length * (40 * n ^ 2 + 120 * n + 83) := by
    have hmaplen : ((ls.map exactWordSentence).map fun φ => formulaSize φ + 3).length =
        ls.length := by simp
    calc
      ((ls.map exactWordSentence).map fun φ => formulaSize φ + 3).sum
          ≤ ((ls.map exactWordSentence).map fun φ => formulaSize φ + 3).length *
              (40 * n ^ 2 + 120 * n + 83) := by
            refine list_sum_le_length_mul fun x hx => ?_
            simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
            obtain ⟨w, hw, rfl⟩ := hx
            have hwle : w.length ≤ n := mem_wordsUpTo.1 (List.mem_of_mem_filter hw)
            have hsz := formulaSize_exactWordSentence_le w
            have hsq : w.length ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hwle 2
            omega
      _ = ls.length * (40 * n ^ 2 + 120 * n + 83) := by rw [hmaplen]
  have hmul : ls.length * (40 * n ^ 2 + 120 * n + 83) ≤
      (40 * n ^ 2 + 120 * n + 83) * (∑ m ∈ Finset.range (n + 1), (Fintype.card α) ^ m) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hlen_le
  omega

/-- Exponential tree-size upper bound `O(n^2 |Σ|^n)` for `|Σ| ≥ 2` and `n ≥ 1` (Section 9.1). -/
theorem formulaSize_horizonClassifierSentence_le_exp [Fintype α] (hcard : 2 ≤ Fintype.card α)
    (L : _root_.Language α) {n : ℕ} (hn : 1 ≤ n) :
    formulaSize (horizonClassifierSentence L n) ≤ 488 * n ^ 2 * (Fintype.card α) ^ n := by
  have h1 := formulaSize_horizonClassifierSentence_le L n
  have hgeom := card_words_le_of_two_le_card hcard n
  rw [card_words_le_eq_sum] at hgeom
  set S := ∑ m ∈ Finset.range (n + 1), (Fintype.card α) ^ m
  have hS : S ≤ 2 * (Fintype.card α) ^ n := by
    have hmul : (Fintype.card α - 1) * S ≤ (Fintype.card α) ^ (n + 1) := by omega
    have hpow : (Fintype.card α) ^ (n + 1) = Fintype.card α * (Fintype.card α) ^ n := by
      rw [pow_succ']
    have h2 : Fintype.card α ≤ 2 * (Fintype.card α - 1) := by omega
    have h3 : (Fintype.card α - 1) * S ≤ (Fintype.card α - 1) * (2 * (Fintype.card α) ^ n) := by
      calc
        (Fintype.card α - 1) * S ≤ Fintype.card α * (Fintype.card α) ^ n := by
          rw [← hpow]; exact hmul
        _ ≤ (2 * (Fintype.card α - 1)) * (Fintype.card α) ^ n := Nat.mul_le_mul_right _ h2
        _ = (Fintype.card α - 1) * (2 * (Fintype.card α) ^ n) := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hpoly : 40 * n ^ 2 + 120 * n + 83 ≤ 243 * n ^ 2 := by
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
    have h1n2 : 1 ≤ n ^ 2 := by nlinarith
    omega
  have hpowpos : 1 ≤ (Fintype.card α) ^ n := Nat.one_le_pow _ _ (by omega)
  have h1n2 : 1 ≤ n ^ 2 := by nlinarith
  calc
    formulaSize (horizonClassifierSentence L n)
        ≤ (40 * n ^ 2 + 120 * n + 83) * S + 1 := h1
    _ ≤ (243 * n ^ 2) * (2 * (Fintype.card α) ^ n) + 1 := by
        have := Nat.mul_le_mul hpoly hS
        omega
    _ = 486 * n ^ 2 * (Fintype.card α) ^ n + 1 := by ring
    _ ≤ 488 * n ^ 2 * (Fintype.card α) ^ n := by nlinarith

end ExactWord

end Papers.arxiv_2604_27024
