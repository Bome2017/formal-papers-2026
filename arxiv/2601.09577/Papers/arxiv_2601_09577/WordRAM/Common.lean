module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577, https://arxiv.org/abs/2601.09577.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2601_09577.Packing
public import Papers.arxiv_2601_09577.MFSP

import CslibFrontier.Computability.WordRAM.InputArray
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Shared Word-RAM Input Encoding and Alphabet Bridges

This module defines the canonical Word-RAM instance encoding `BudgetInstance` for the three
linear-time algorithms of Shanto, Rahat, and Hasan (`arXiv:2601.09577`, Theorems 2, 4, and 6),
bridges integer-coded words over `{0, ..., σ - 1}` to `List (Fin σ)` for exact functional
correspondence with `PermMatch`, `MFSP`, and `Packing`, and provides reusable `Asymptotics.IsBigO`
corollaries.

## Main definitions

* `Papers.arxiv_2601_09577.BudgetInstance`: a word-RAM input `(σ, pat, txt)` with alphabet size
  `σ`, pattern `pat : List ℕ`, and text `txt : List ℕ`.
* `Papers.arxiv_2601_09577.BudgetInstance.Valid`: validity predicate asserting all symbols of
  `pat` and `txt` lie in `{0, ..., σ - 1}`.
* `Papers.arxiv_2601_09577.BudgetInstance.encode`: flat word-list encoding
  `[σ, |pat|, |txt|] ++ pat ++ txt` placed into `Cslib.WordRAM.Data.init`.
* `Papers.arxiv_2601_09577.toFinList`: converts a list of natural numbers bounded by `σ` into
  `List (Fin σ)`.

## Main results

* `init_mem_sigma`, `init_mem_patLen`, `init_mem_txtLen`, `init_holdsList_pat`,
  `init_holdsList_txt`, `init_mem_ws_zero`: memory layout lemmas for `Data.init I.encode`.
* `freq_toFinList`, `window_toFinList`, `BudgetInstance.hasPermMatch_eq_decide`,
  `BudgetInstance.allMatches_eq_permMatchAll`: exact bridges between `List (Fin σ)` and `List ℕ`.
* `isBigO_linear_add` and `isBigO_linear_mul`: `Asymptotics.IsBigO` wrappers converting
  explicit linear resource bounds into `O(n + σ)` and `O(σ)`.
-/

public section

namespace Papers.arxiv_2601_09577

open Cslib.WordRAM

/-- A word-RAM problem instance for permutation matching, MFSP, and non-overlapping selection:
alphabet size `σ`, pattern `pat`, and text `txt` encoded over `{0, ..., σ - 1}`. -/
@[ext]
structure BudgetInstance where
  /-- Alphabet size `σ = |Σ|`. -/
  sigma : ℕ
  /-- Pattern string `P` of length `m`. -/
  pat : List ℕ
  /-- Text string `T` of length `n`. -/
  txt : List ℕ
  deriving DecidableEq, Repr

/-- Validity predicate: every symbol occurring in `pat` or `txt` is a valid index `< σ`. -/
def BudgetInstance.Valid (I : BudgetInstance) : Prop :=
  (∀ c ∈ I.pat, c < I.sigma) ∧ (∀ c ∈ I.txt, c < I.sigma)

theorem BudgetInstance.valid_iff (I : BudgetInstance) :
    I.Valid ↔ (∀ c ∈ I.pat, c < I.sigma) ∧ (∀ c ∈ I.txt, c < I.sigma) := by
  rfl

/-- Word-list layout `[σ, |pat|, |txt|] ++ pat ++ txt` for `Data.init`:
`mem[1] = σ`, `mem[2] = |pat|`, `mem[3] = |txt|`, `pat` occupies `[4, 4 + |pat|)`,
`txt` occupies `[4 + |pat|, 4 + |pat| + |txt|)`, and working memory starts at
`wsBase = 4 + |pat| + |txt|`. -/
@[expose] def BudgetInstance.encode (I : BudgetInstance) : List ℕ :=
  I.sigma :: I.pat.length :: I.txt.length :: (I.pat ++ I.txt)

/-- Starting memory address of the working-memory region (`4 + |pat| + |txt|`). -/
def BudgetInstance.wsBase (I : BudgetInstance) : ℕ :=
  4 + I.pat.length + I.txt.length

/-- Characterization of `BudgetInstance.wsBase`. -/
theorem BudgetInstance.wsBase_eq (I : BudgetInstance) :
    I.wsBase = 4 + I.pat.length + I.txt.length := by
  rfl

theorem BudgetInstance.encode_length (I : BudgetInstance) :
    I.encode.length = 3 + I.pat.length + I.txt.length := by
  simp only [BudgetInstance.encode, List.length_cons, List.length_append]
  omega

theorem init_mem_sigma {r : ℕ} (I : BudgetInstance) :
    (Data.init I.encode : Data r).mem 1 = I.sigma := by
  simp [BudgetInstance.encode]

theorem init_mem_patLen {r : ℕ} (I : BudgetInstance) :
    (Data.init I.encode : Data r).mem 2 = I.pat.length := by
  simp [BudgetInstance.encode]

theorem init_mem_txtLen {r : ℕ} (I : BudgetInstance) :
    (Data.init I.encode : Data r).mem 3 = I.txt.length := by
  simp [BudgetInstance.encode]

theorem init_holdsList_pat {r : ℕ} (I : BudgetInstance) :
    Block.HoldsList 4 I.pat (Data.init I.encode : Data r).mem := by
  have h := Data.init_realizes_append (r := r) [I.sigma, I.pat.length, I.txt.length] I.pat I.txt
  intro i
  exact h i

theorem init_holdsList_txt {r : ℕ} (I : BudgetInstance) :
    Block.HoldsList (4 + I.pat.length) I.txt (Data.init I.encode : Data r).mem := by
  have h := Data.init_realizes_append (r := r)
    ([I.sigma, I.pat.length, I.txt.length] ++ I.pat) I.txt []
  have hlen : ([I.sigma, I.pat.length, I.txt.length] ++ I.pat).length + 1 = 4 + I.pat.length := by
    simp
    omega
  have henc : ([I.sigma, I.pat.length, I.txt.length] ++ I.pat) ++ (I.txt ++ []) = I.encode := by
    simp [BudgetInstance.encode]
  rw [hlen, henc] at h
  intro i
  exact h i

theorem init_mem_ws_zero {r : ℕ} (I : BudgetInstance) {a : ℕ} (ha : I.wsBase ≤ a) :
    (Data.init I.encode : Data r).mem a = 0 := by
  apply Data.init_mem_of_length_lt
  rw [I.encode_length]
  simp only [BudgetInstance.wsBase] at ha
  omega

/-- Convert a list of natural numbers bounded by `σ` into `List (Fin σ)`. -/
def toFinList (σ : ℕ) : (L : List ℕ) → (∀ c ∈ L, c < σ) → List (Fin σ)
  | [], _ => []
  | a :: as, h =>
    ⟨a, h a (List.mem_cons_self ..)⟩ ::
      toFinList σ as (fun c hc ↦ h c (List.mem_cons_of_mem a hc))

@[simp]
theorem toFinList_length {σ : ℕ} (L : List ℕ) (h : ∀ c ∈ L, c < σ) :
    (toFinList σ L h).length = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [toFinList, ih]

theorem toFinList_map_val {σ : ℕ} (L : List ℕ) (h : ∀ c ∈ L, c < σ) :
    (toFinList σ L h).map Fin.val = L := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [toFinList, ih]

theorem toFinList_getElem {σ : ℕ} (L : List ℕ) (h : ∀ c ∈ L, c < σ) (i : ℕ)
    (hi : i < L.length) :
    ((toFinList σ L h)[i]'(by rwa [toFinList_length])).val = L[i]'hi := by
  have hmap := toFinList_map_val L h
  have := congrArg (fun xs ↦ xs[i]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show i < (toFinList σ L h).length by rwa [toFinList_length]),
    Option.map_some, Option.some.injEq] at this
  exact this

theorem freq_toFinList {σ : ℕ} (L : List ℕ) (h : ∀ c ∈ L, c < σ) (c : Fin σ) :
    freq (toFinList σ L h) c = freq L c.val := by
  induction L with
  | nil => simp [toFinList]
  | cons a as ih =>
    simp only [toFinList, freq_cons, ih]
    congr 1
    simp [Fin.ext_iff]

theorem freq_eq_zero_of_ge {σ : ℕ} {L : List ℕ} (h : ∀ c ∈ L, c < σ) {x : ℕ} (hx : σ ≤ x) :
    freq L x = 0 := by
  apply freq_eq_zero_of_notMem
  intro hmem
  have := h x hmem
  omega

theorem window_toFinList {σ : ℕ} (T : List ℕ) (h : ∀ c ∈ T, c < σ) (i m : ℕ) :
    (window (toFinList σ T h) i m).map Fin.val = window T i m := by
  rw [window_map, toFinList_map_val]

theorem freq_window_toFinList {σ : ℕ} (T : List ℕ) (h : ∀ c ∈ T, c < σ) (i m : ℕ) (c : Fin σ) :
    freq (window (toFinList σ T h) i m) c = freq (window T i m) c.val := by
  have hmap := window_toFinList T h i m
  rw [← hmap]
  generalize window (toFinList σ T h) i m = W
  induction W with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, freq_cons, ih, Fin.ext_iff]

/-- Pattern of a valid `BudgetInstance` lifted to `List (Fin I.sigma)`. -/
def BudgetInstance.patFin {I : BudgetInstance} (h : I.Valid) : List (Fin I.sigma) :=
  toFinList I.sigma I.pat h.1

/-- Text of a valid `BudgetInstance` lifted to `List (Fin I.sigma)`. -/
def BudgetInstance.txtFin {I : BudgetInstance} (h : I.Valid) : List (Fin I.sigma) :=
  toFinList I.sigma I.txt h.2

@[simp]
theorem BudgetInstance.patFin_length {I : BudgetInstance} (h : I.Valid) :
    (I.patFin h).length = I.pat.length :=
  toFinList_length I.pat h.1

@[simp]
theorem BudgetInstance.txtFin_length {I : BudgetInstance} (h : I.Valid) :
    (I.txtFin h).length = I.txt.length :=
  toFinList_length I.txt h.2

/-- Indexing into `I.patFin h` recovers the corresponding symbol value of `I.pat`. -/
theorem BudgetInstance.patFin_getElem {I : BudgetInstance} (h : I.Valid) (i : ℕ)
    (hi : i < I.pat.length) :
    ((I.patFin h)[i]'(by rwa [I.patFin_length])).val = I.pat[i]'hi :=
  toFinList_getElem I.pat h.1 i hi

/-- Indexing into `I.txtFin h` recovers the corresponding symbol value of `I.txt`. -/
theorem BudgetInstance.txtFin_getElem {I : BudgetInstance} (h : I.Valid) (i : ℕ)
    (hi : i < I.txt.length) :
    ((I.txtFin h)[i]'(by rwa [I.txtFin_length])).val = I.txt[i]'hi :=
  toFinList_getElem I.txt h.2 i hi

/-- Match predicate on `List ℕ` agrees with `List (Fin I.sigma)` for any valid `BudgetInstance`. -/
theorem freq_window_eq_iff_fin {I : BudgetInstance} (h : I.Valid) (i : ℕ) :
    freq (window (I.txtFin h) i (I.patFin h).length) = freq (I.patFin h) ↔
      freq (window I.txt i I.pat.length) = freq I.pat := by
  rw [I.patFin_length]
  constructor
  · intro heq
    funext x
    by_cases hx : x < I.sigma
    · have hc := congrFun heq ⟨x, hx⟩
      simpa only [BudgetInstance.txtFin, BudgetInstance.patFin, freq_window_toFinList,
        freq_toFinList] using hc
    · have hw : ∀ c ∈ window I.txt i I.pat.length, c < I.sigma :=
        fun c hc ↦ h.2 c ((window_isInfix I.txt i I.pat.length).subset hc)
      rw [freq_eq_zero_of_ge hw (by omega), freq_eq_zero_of_ge h.1 (by omega)]
  · intro heq
    funext c
    simp only [BudgetInstance.txtFin, BudgetInstance.patFin, freq_window_toFinList, freq_toFinList]
    exact congrFun heq c.val

/-- All-matches list directly on `BudgetInstance` (matching `permMatchAll` on `Fin I.sigma`). -/
def BudgetInstance.allMatches (I : BudgetInstance) : List ℕ :=
  if I.pat.length ≤ I.txt.length then
    (List.range (I.txt.length - I.pat.length + 1)).filter fun i ↦
      decide (∀ c ∈ I.pat ++ I.txt, freq (window I.txt i I.pat.length) c = freq I.pat c)
  else []

theorem BudgetInstance.allMatches_of_lt {I : BudgetInstance} (h : I.txt.length < I.pat.length) :
    I.allMatches = [] := by
  unfold BudgetInstance.allMatches
  rw [ite_eq_right (by omega : ¬(I.pat.length ≤ I.txt.length))]

theorem BudgetInstance.allMatches_eq_permMatchAll {I : BudgetInstance} (h : I.Valid) :
    I.allMatches = permMatchAll (I.txtFin h) (I.patFin h) := by
  have h1 : (I.allMatches).Pairwise (· < ·) := by
    unfold BudgetInstance.allMatches
    split_ifs
    · exact List.pairwise_lt_range.filter _
    · simp
  have h2 : (permMatchAll (I.txtFin h) (I.patFin h)).Pairwise (· < ·) :=
    pairwise_lt_permMatchAll _ _
  have hmem : ∀ i, i ∈ I.allMatches ↔ i ∈ permMatchAll (I.txtFin h) (I.patFin h) := by
    intro i
    rw [mem_permMatchAll_iff, I.patFin_length, I.txtFin_length]
    have hfw := freq_window_eq_iff_fin h i
    rw [I.patFin_length] at hfw
    rw [hfw]
    unfold BudgetInstance.allMatches
    split_ifs with hmn
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hi, hall⟩
        refine ⟨by omega, funext fun c ↦ ?_⟩
        by_cases hc : c ∈ I.pat ++ I.txt
        · exact hall c hc
        · have hcP : c ∉ I.pat := fun hp ↦ hc (List.mem_append_left _ hp)
          have hcT : c ∉ I.txt := fun ht ↦ hc (List.mem_append_right _ ht)
          have hcW : c ∉ window I.txt i I.pat.length :=
            fun hw ↦ hcT ((window_isInfix I.txt i I.pat.length).subset hw)
          rw [freq_eq_zero_of_notMem hcW, freq_eq_zero_of_notMem hcP]
      · rintro ⟨hi, hfreq⟩
        exact ⟨by omega, fun c _ ↦ congrFun hfreq c⟩
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hi, _⟩
      omega
  have hperm : I.allMatches.Perm (permMatchAll (I.txtFin h) (I.patFin h)) :=
    (List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)).mpr hmem
  exact hperm.eq_of_pairwise' (h1.imp fun hab ↦ le_of_lt hab) (h2.imp fun hab ↦ le_of_lt hab)

/-- Decision specification of permutation matching directly on `BudgetInstance` (`1` iff a match
exists, `0` otherwise). -/
def BudgetInstance.hasPermMatch (I : BudgetInstance) : ℕ :=
  if I.allMatches.isEmpty then 0 else 1

theorem BudgetInstance.hasPermMatch_eq_decide {I : BudgetInstance} (h : I.Valid) :
    I.hasPermMatch = if permMatchDecide (I.txtFin h) (I.patFin h) then 1 else 0 := by
  unfold BudgetInstance.hasPermMatch
  rw [I.allMatches_eq_permMatchAll h]
  have hiff :
      (permMatchAll (I.txtFin h) (I.patFin h)).isEmpty = false ↔
        permMatchDecide (I.txtFin h) (I.patFin h) = true := by
    rw [permMatchDecide_eq_true_iff, List.isEmpty_eq_false_iff_exists_mem]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, (mem_permMatchAll_iff _ _ i).mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, (mem_permMatchAll_iff _ _ i).mpr hi⟩
  cases he : (permMatchAll (I.txtFin h) (I.patFin h)).isEmpty
  · have ht : permMatchDecide (I.txtFin h) (I.patFin h) = true := hiff.mp he
    simp [ht]
  · have hf : permMatchDecide (I.txtFin h) (I.patFin h) = false := by
      cases hd : permMatchDecide (I.txtFin h) (I.patFin h)
      · rfl
      · have := hiff.mpr hd
        simp [he] at this
    simp [hf]

/-- Asymptotic `O(n + σ)` helper: any function `f(n, σ) ≤ C₁ * n + C₂ * σ + C₃` is
`O(n + σ)` on pairs `(n, σ)` with `1 ≤ n + σ`. -/
theorem isBigO_linear_add {C₁ C₂ C₃ : ℕ} {f : ℕ × ℕ → ℕ}
    (hf : ∀ p : ℕ × ℕ, f p ≤ C₁ * p.1 + C₂ * p.2 + C₃) :
    (fun p : ℕ × ℕ ↦ (f p : ℝ)) =O[Filter.principal {p : ℕ × ℕ | 1 ≤ p.1 + p.2}]
      (fun p : ℕ × ℕ ↦ ((p.1 + p.2 : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((C₁ + C₂ + C₃ : ℕ) : ℝ), ?_⟩
  rw [Filter.eventually_principal]
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  have hbound : f p ≤ (C₁ + C₂ + C₃) * (p.1 + p.2) := by
    have h1 := hf p
    have h2 : C₁ * p.1 ≤ C₁ * (p.1 + p.2) := Nat.mul_le_mul_left C₁ (Nat.le_add_right _ _)
    have h3 : C₂ * p.2 ≤ C₂ * (p.1 + p.2) := Nat.mul_le_mul_left C₂ (Nat.le_add_left _ _)
    have h4 : C₃ ≤ C₃ * (p.1 + p.2) := Nat.le_mul_of_pos_right C₃ (by omega)
    nlinarith
  simp only [Real.norm_natCast]
  exact_mod_cast hbound

/-- Asymptotic `O(σ)` helper: any function `f(σ) ≤ C * σ` is `O(σ)` everywhere (`⊤` filter). -/
theorem isBigO_linear_mul {C : ℕ} {f : ℕ → ℕ} (hf : ∀ σ : ℕ, f σ ≤ C * σ) :
    (fun σ : ℕ ↦ (f σ : ℝ)) =O[⊤] (fun σ : ℕ ↦ (σ : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), ?_⟩
  rw [Filter.eventually_top]
  intro σ
  simp only [Real.norm_natCast]
  exact_mod_cast hf σ

end Papers.arxiv_2601_09577
