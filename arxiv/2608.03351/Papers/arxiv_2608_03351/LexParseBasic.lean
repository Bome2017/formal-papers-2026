module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import CslibFrontier.Foundations.Data.List.Lex
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2608_03351.LZFactorization

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Lex-Parse Factorization and Boundary Lemma

This module formalizes the lex-parse factorization `v(S)` from Section 2.2 of Shibata and Fujie
(`arXiv:2608.03351`), reusing `List.lcpLen` from `CslibFrontier.Foundations.Data.List.CommonPrefix`
and the lexicographic order helpers from `CslibFrontier.Foundations.Data.List.Lex`, and proves
Lemma `lem:lex_parse_boundary` (`main.tex` lines 734--750).

## Main definitions

* `Papers.arxiv_2608_03351.lexLcp`: maximum LCP of suffix `S[b..]` with lexicographically
  smaller suffixes.
* `Papers.arxiv_2608_03351.lexParse`, `Papers.arxiv_2608_03351.lexParseSize`: the lex-parse
  factorization and its phrase count `v(S)`.

## Main results

* `Papers.arxiv_2608_03351.lex_parse_boundary` (Lemma `lem:lex_parse_boundary`): phrase-ending
  upper bound from a local LCP upper bound.
* `Papers.arxiv_2608_03351.lexParse_no_smaller_succ`: maximality of every non-last lex-parse
  phrase.
* `Papers.arxiv_2608_03351.lexParseSize_map_strictMono`: invariance of `v(S)` under strictly
  monotone character embeddings.
* `Papers.arxiv_2608_03351.lexParseSize_append_replicate_max`: padding `S` (with a unique last
  character) by a run of a fresh maximum character increases `v` by at most `2` and never
  decreases it.
-/

public section

namespace Papers.arxiv_2608_03351

variable {α : Type*} [LinearOrder α]

/-- Removing a common prefix of length `k` preserves strict lexicographic order of lists. -/
theorem drop_lt_drop_of_take_eq {u v : List α} {k : ℕ}
    (hlt : u < v) (heq : u.take k = v.take k) : u.drop k < v.drop k := by
  induction k generalizing u v with
  | zero => simpa using hlt
  | succ k ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact (lt_irrefl _ hlt).elim
      | cons b v => simp at heq
    | cons a u =>
      cases v with
      | nil => exact (not_lt_of_ge (List.isPrefix_le List.nil_prefix) hlt).elim
      | cons b v =>
        simp only [List.take_succ_cons, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        have hlt' : u < v := by
          rcases List.cons_le_cons_iff'.mp hlt.le with hlt_a | ⟨_, hle⟩
          · exact (lt_irrefl a hlt_a).elim
          · exact lt_of_le_of_ne hle (fun h => hlt.ne (by rw [h]))
        simpa using ih hlt' htail

/-- Maximum LCP of suffix `S[b..n-1]` with all lexicographically smaller suffixes of `S`
(`0` if no smaller suffix exists). -/
def lexLcp (S : List α) (b : ℕ) : ℕ :=
  ((Finset.range S.length).filter (fun p => S.drop p < S.drop b)).sup
    (fun p => List.lcpLen (S.drop b) (S.drop p))

theorem lcpLen_le_lexLcp {S : List α} {b p : ℕ} (hp : p < S.length)
    (hlt : S.drop p < S.drop b) :
    List.lcpLen (S.drop b) (S.drop p) ≤ lexLcp S b := by
  unfold lexLcp
  exact Finset.le_sup (f := fun p => List.lcpLen (S.drop b) (S.drop p))
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, hlt⟩)

theorem lexLcp_le_sub (S : List α) (b : ℕ) : lexLcp S b ≤ S.length - b := by
  unfold lexLcp
  refine Finset.sup_le fun p _ => ?_
  simpa using List.lcpLen_le_length_left (S.drop b) (S.drop p)

theorem exists_lt_suffix_of_pos_lexLcp {S : List α} {b : ℕ} (hpos : 0 < lexLcp S b) :
    ∃ p < S.length, S.drop p < S.drop b ∧ List.lcpLen (S.drop b) (S.drop p) = lexLcp S b := by
  set F := (Finset.range S.length).filter (fun p => S.drop p < S.drop b)
  have hne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : lexLcp S b = 0 := by simp [lexLcp, F, hemp]
    omega
  obtain ⟨p, hpF, hpeq⟩ :=
    Finset.exists_mem_eq_sup F hne (fun p => List.lcpLen (S.drop b) (S.drop p))
  rw [Finset.mem_filter, Finset.mem_range] at hpF
  exact ⟨p, hpF.1, hpF.2, hpeq.symm⟩

/-- Recursive helper constructing the lex-parse of `S` starting from offset `b`. -/
def lexParseAux (S : List α) : ℕ → ℕ → List (List α)
  | 0, _ => []
  | fuel + 1, b =>
    if b < S.length then
      let len := max (lexLcp S b) 1
      (S.drop b).take len :: lexParseAux S fuel (b + len)
    else []

private theorem lexParseAux_succ_of_lt (S : List α) (fuel : ℕ) {b : ℕ} (hb : b < S.length) :
    lexParseAux S (fuel + 1) b =
      (S.drop b).take (max (lexLcp S b) 1) ::
        lexParseAux S fuel (b + max (lexLcp S b) 1) := by
  rw [lexParseAux]
  simp only [hb, ↓reduceIte]

private theorem lexParseAux_succ_of_ge (S : List α) (fuel : ℕ) {b : ℕ} (hb : S.length ≤ b) :
    lexParseAux S (fuel + 1) b = [] := by
  have hnb : ¬ b < S.length := by omega
  rw [lexParseAux]
  simp only [hnb, ↓reduceIte]

/-- The lex-parse factorization of `S` with respect to the linear order on `α`
(Section 2.2 of `arXiv:2608.03351`). -/
def lexParse (S : List α) : List (List α) :=
  lexParseAux S S.length 0

/-- The number of phrases `v(S)` in the lex-parse of `S`. -/
def lexParseSize (S : List α) : ℕ := (lexParse S).length

theorem lexParseSize_eq_length_lexParse (S : List α) :
    lexParseSize S = (lexParse S).length := by
  rfl

private theorem flatten_lexParseAux (S : List α) :
    ∀ (fuel b : ℕ), S.length - b ≤ fuel → (lexParseAux S fuel b).flatten = S.drop b
  | 0, b, h => by
    have : S.length ≤ b := by omega
    simp [lexParseAux, List.drop_eq_nil_of_le this]
  | fuel + 1, b, h => by
    by_cases hb : b < S.length
    · rw [lexParseAux_succ_of_lt S fuel hb]
      set len := max (lexLcp S b) 1
      have hlen_le : len ≤ S.length - b := by
        have := lexLcp_le_sub S b
        omega
      rw [List.flatten_cons, flatten_lexParseAux S fuel (b + len) (by omega)]
      have hdrop : S.drop (b + len) = (S.drop b).drop len := by rw [List.drop_drop, Nat.add_comm]
      rw [hdrop, List.take_append_drop]
    · rw [lexParseAux_succ_of_ge S fuel (by omega), List.flatten_nil,
        List.drop_eq_nil_of_le (by omega)]

@[simp] theorem flatten_lexParse (S : List α) : (lexParse S).flatten = S := by
  rw [lexParse]
  simpa using flatten_lexParseAux S S.length 0 (by omega)

private theorem ne_nil_of_mem_lexParseAux (S : List α) :
    ∀ (fuel b : ℕ) (u : List α), u ∈ lexParseAux S fuel b → u ≠ []
  | 0, _, _, hu => by simp [lexParseAux] at hu
  | fuel + 1, b, u, hu => by
    unfold lexParseAux at hu
    split_ifs at hu with hb
    · rcases List.mem_cons.mp hu with rfl | hu'
      · intro h0
        have hlen := congrArg List.length h0
        simp only [List.length_take, List.length_drop, List.length_nil] at hlen
        omega
      · exact ne_nil_of_mem_lexParseAux S fuel _ u hu'
    · simp at hu

theorem ne_nil_of_mem_lexParse {S u : List α} (hu : u ∈ lexParse S) : u ≠ [] :=
  ne_nil_of_mem_lexParseAux S S.length 0 u hu

theorem lexParseSize_pos {S : List α} (hS : S ≠ []) : 0 < lexParseSize S := by
  rcases List.exists_cons_of_ne_nil hS with ⟨a, r, rfl⟩
  simp [lexParseSize, lexParse, lexParseAux]

theorem lexParseSize_le_length (S : List α) : lexParseSize S ≤ S.length := by
  have hge : ∀ ws : List (List α), (∀ u ∈ ws, u ≠ []) → ws.length ≤ ws.flatten.length := by
    intro ws
    induction ws with
    | nil => intro _; simp
    | cons u ws ih =>
      intro hne
      have hu := List.length_pos_of_ne_nil (hne u (List.mem_cons_self ..))
      have hrest := ih (fun v hv => hne v (List.mem_cons_of_mem _ hv))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  have h1 := hge (lexParse S) (fun _ hu => ne_nil_of_mem_lexParse hu)
  rwa [flatten_lexParse] at h1

private theorem lexParseAux_phrase_length (S : List α) :
    ∀ (fuel b i : ℕ), S.length - b ≤ fuel → ∀ (hi : i < (lexParseAux S fuel b).length),
      ((lexParseAux S fuel b)[i]'hi).length =
        max (lexLcp S (b + phraseStart (lexParseAux S fuel b) i)) 1
  | 0, _, _, _, hi => by simp [lexParseAux] at hi
  | fuel + 1, b, 0, h, hi => by
    have hb : b < S.length := by
      by_contra hnb
      rw [lexParseAux_succ_of_ge S fuel (by omega)] at hi
      simp at hi
    have haux := lexParseAux_succ_of_lt S fuel hb
    have hsub := lexLcp_le_sub S b
    simp only [haux, List.getElem_cons_zero, phraseStart_zero, Nat.add_zero, List.length_take,
      List.length_drop]
    omega
  | fuel + 1, b, i + 1, h, hi => by
    have hb : b < S.length := by
      by_contra hnb
      rw [lexParseAux_succ_of_ge S fuel (by omega)] at hi
      simp at hi
    set len := max (lexLcp S b) 1
    have hsub := lexLcp_le_sub S b
    have hlen_le : len ≤ S.length - b := by omega
    have hlen_take : ((S.drop b).take len).length = len := by
      rw [List.length_take, List.length_drop]; omega
    have haux : lexParseAux S (fuel + 1) b =
        (S.drop b).take len :: lexParseAux S fuel (b + len) :=
      lexParseAux_succ_of_lt S fuel hb
    have hi' : i < (lexParseAux S fuel (b + len)).length := by
      rw [haux, List.length_cons] at hi; omega
    have hih := lexParseAux_phrase_length S fuel (b + len) i (by omega) hi'
    have hps : phraseStart ((S.drop b).take len :: lexParseAux S fuel (b + len)) (i + 1) =
        len + phraseStart (lexParseAux S fuel (b + len)) i := by
      rw [phraseStart_cons_succ, hlen_take]
    simp only [haux, List.getElem_cons_succ, hps, ← Nat.add_assoc]
    exact hih

/-- Every phrase `i` of `lexParse S` has length `max (lexLcp S b_i) 1`. -/
theorem lexParse_phrase_length (S : List α) {i : ℕ} (hi : i < (lexParse S).length) :
    (lexParse S)[i].length = max (lexLcp S (phraseStart (lexParse S) i)) 1 := by
  unfold lexParse at hi ⊢
  simpa using lexParseAux_phrase_length S S.length 0 i (by omega) hi

/-- **Lemma `lem:lex_parse_boundary`** (`main.tex` lines 734--750):
Let `S` be a string of length `n`, `t < n`, and `d ≥ 1` such that `LCP(S[t..n-1], S[p..n-1]) ≤ d`
for every suffix `S[p..n-1] < S[t..n-1]`. If `F_i` is the lex-parse phrase containing `t` and
`e = b_i + |F_i| - 1` is its ending position, then `e < t + d`. -/
theorem lex_parse_boundary {S : List α} {t d : ℕ} (hd : 1 ≤ d)
    (hlcp : ∀ p < S.length, S.drop p < S.drop t → List.lcpLen (S.drop t) (S.drop p) ≤ d)
    {i : ℕ} (hi : i < (lexParse S).length)
    (ht_lo : phraseStart (lexParse S) i ≤ t)
    (ht_hi : t < phraseStart (lexParse S) i + (lexParse S)[i].length) :
    phraseStart (lexParse S) i + (lexParse S)[i].length - 1 < t + d := by
  set b := phraseStart (lexParse S) i
  set len := ((lexParse S)[i]'hi).length
  have hlo : b ≤ t := ht_lo
  have hhi : t < b + len := ht_hi
  by_contra hge
  have he_ge : t + d ≤ b + len - 1 := by omega
  have hlen_ge2 : 2 ≤ len := by omega
  have hlen_eq : len = max (lexLcp S b) 1 := lexParse_phrase_length S hi
  have hlcp_eq : lexLcp S b = len := by omega
  have hpos_lcp : 0 < lexLcp S b := by omega
  obtain ⟨p', hp', hlt_p', hlcp_p'⟩ := exists_lt_suffix_of_pos_lexLcp hpos_lcp
  rw [hlcp_eq] at hlcp_p'
  set Δ := t - b
  have hΔ_lt : Δ < len := by omega
  have hΔ_le : Δ ≤ List.lcpLen (S.drop b) (S.drop p') := by omega
  have htake : (S.drop b).take Δ = (S.drop p').take Δ :=
    (List.le_lcpLen_iff.mp hΔ_le).2.2
  have hlt_shift : S.drop (p' + Δ) < S.drop t := by
    have h1 : (S.drop p').drop Δ < (S.drop b).drop Δ := drop_lt_drop_of_take_eq hlt_p' htake.symm
    rw [List.drop_drop, List.drop_drop] at h1
    have hbt : b + Δ = t := by omega
    rwa [hbt] at h1
  have hp'_len : Δ < (S.drop p').length := by
    have := List.lcpLen_le_length_right (S.drop b) (S.drop p')
    omega
  have hp'_bound : p' + Δ < S.length := by
    simp only [List.length_drop] at hp'_len
    omega
  have hlcp_split := List.lcpLen_eq_add_lcpLen_drop hΔ_le
  rw [hlcp_p', List.drop_drop, List.drop_drop] at hlcp_split
  have hbt : b + Δ = t := by omega
  rw [hbt] at hlcp_split
  have hbound := hlcp (p' + Δ) hp'_bound hlt_shift
  omega

/-- Maximality of every non-last phrase in the lex-parse: no lexicographically smaller suffix
agrees with `S[b_i..]` on `|F_i| + 1` characters. -/
theorem lexParse_no_smaller_succ (S : List α) {i : ℕ} (hi : i + 1 < (lexParse S).length) :
    ∀ q < S.length, S.drop q < S.drop (phraseStart (lexParse S) i) →
      (S.drop q).take (((lexParse S)[i]'(by omega)).length + 1) ≠
        (S.drop (phraseStart (lexParse S) i)).take (((lexParse S)[i]'(by omega)).length + 1) := by
  intro q hq hlt heq
  set b := phraseStart (lexParse S) i
  set len := ((lexParse S)[i]'(by omega)).length
  have hblen : b + len < S.length := by
    have h1 := phraseStart_add_length_le (lexParse S) (i := i + 1) hi
    rw [phraseStart_succ (lexParse S) (by omega), flatten_lexParse] at h1
    have hpos : 0 < ((lexParse S)[i + 1]'hi).length :=
      List.length_pos_of_ne_nil (ne_nil_of_mem_lexParse (List.getElem_mem _))
    omega
  have hqlen : len + 1 ≤ (S.drop q).length := by
    by_contra hlt_q
    have hlen1 := congrArg List.length heq
    rw [List.length_take, List.length_take, List.length_drop, List.length_drop] at hlen1
    rw [List.length_drop] at hlt_q
    omega
  have hle_lcp : len + 1 ≤ List.lcpLen (S.drop b) (S.drop q) := by
    rw [List.le_lcpLen_iff]
    exact ⟨by simp; omega, hqlen, heq.symm⟩
  have hle_lex := lcpLen_le_lexLcp hq hlt
  have hlen_eq : len = max (lexLcp S b) 1 := lexParse_phrase_length S (by omega)
  omega

/-- `List.lcpLen` is invariant under injective character mapping. -/
theorem lcpLen_map_injective {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (u v : List α) : List.lcpLen (u.map f) (v.map f) = List.lcpLen u v := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [List.map_cons, List.map_cons, List.lcpLen_cons_cons, List.lcpLen_cons_cons]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · have hfab : f a ≠ f b := fun h => hab (hf h)
        simp [hab, hfab]

/-- Strict lexicographic order is preserved by strictly monotone character maps. -/
theorem map_lt_map_iff_of_strictMono {β : Type*} [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (u v : List α) : u.map f < v.map f ↔ u < v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [List.map_nil, List.map_cons]
      exact ⟨fun _ => List.Lex.nil, fun _ => List.Lex.nil⟩
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [List.map_cons, List.map_nil]
      exact ⟨fun h => (not_lt_of_ge (List.isPrefix_le List.nil_prefix) h).elim,
        fun h => (not_lt_of_ge (List.isPrefix_le List.nil_prefix) h).elim⟩
    | cons b v =>
      simp only [List.map_cons]
      change List.Lex (· < ·) (f a :: u.map f) (f b :: v.map f) ↔
        List.Lex (· < ·) (a :: u) (b :: v)
      rw [List.cons_lex_cons_iff, List.cons_lex_cons_iff, hf.lt_iff_lt, hf.injective.eq_iff]
      exact or_congr Iff.rfl (and_congr Iff.rfl (ih v))

/-- `lexParseSize` is invariant under strictly order-preserving character embeddings. -/
theorem lexParseSize_map_strictMono {β : Type*} [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (S : List α) : lexParseSize (S.map f) = lexParseSize S := by
  have hlcp : ∀ b, lexLcp (S.map f) b = lexLcp S b := by
    intro b
    unfold lexLcp
    rw [List.length_map]
    have hfilt : (Finset.range S.length).filter (fun p => (S.map f).drop p < (S.map f).drop b) =
        (Finset.range S.length).filter (fun p => S.drop p < S.drop b) := by
      ext p
      simp only [Finset.mem_filter]
      rw [← List.map_drop, ← List.map_drop, map_lt_map_iff_of_strictMono hf]
    rw [hfilt]
    refine Finset.sup_congr rfl fun p _ => ?_
    rw [← List.map_drop, ← List.map_drop, lcpLen_map_injective hf.injective]
  have haux : ∀ fuel b, (lexParseAux (S.map f) fuel b).length = (lexParseAux S fuel b).length := by
    intro fuel
    induction fuel with
    | zero => intro b; rfl
    | succ fuel ih =>
      intro b
      unfold lexParseAux
      rw [List.length_map, hlcp]
      split_ifs with hb
      · simp [ih]
      · rfl
  simp only [lexParseSize, lexParse, List.length_map, haux]

/-- Appending `c^ℓ` where `c` is strictly larger than all characters of `S` and the last
character of `S` occurs nowhere earlier in `S` increases `lexParseSize` by at most `2` and
never decreases it. Used in Theorem `thm:lex_lz_lowerbound`. -/
theorem lexParseSize_append_replicate_max {S : List α} (hS : S ≠ [])
    (hlast : ∀ i (hi : i < S.length - 1), S[i] ≠ S[S.length - 1]'(by
      have := List.length_pos_of_ne_nil hS; omega))
    {c : α} (hc : ∀ a ∈ S, a < c) (ℓ : ℕ) :
    lexParseSize S ≤ lexParseSize (S ++ List.replicate ℓ c) ∧
      lexParseSize (S ++ List.replicate ℓ c) ≤ lexParseSize S + 2 := by
  set W := S ++ List.replicate ℓ c
  have hSpos : 0 < S.length := List.length_pos_of_ne_nil hS
  have hWlen : W.length = S.length + ℓ := by simp [W]
  have hlt_char : ∀ p < S.length, ∀ q, S.length ≤ q → q < W.length → W.drop p < W.drop q := by
    intro p hp q hq1 hq2
    rw [List.drop_eq_getElem_cons (show p < W.length by omega),
      List.drop_eq_getElem_cons hq2]
    refine List.Lex.rel ?_
    have hWp : W[p]'(by omega) = S[p] := List.getElem_append_left hp
    have hWq : W[q]'hq2 = c := by
      rw [List.getElem_append_right (by omega)]
      simp [List.getElem_replicate]
    rw [hWp, hWq]
    exact hc _ (List.getElem_mem hp)
  have hno_prefix : ∀ p < S.length, ∀ q < S.length, p ≠ q →
      ∃ k, ∃ hk : k < min (S.length - p) (S.length - q),
        S[p + k]'(by omega) ≠ S[q + k]'(by omega) := by
    intro p hp q hq hpq
    by_contra h
    push Not at h
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hk : S.length - 1 - q < min (S.length - p) (S.length - q) := by omega
      have heq := h (S.length - 1 - q) hk
      have h1 : q + (S.length - 1 - q) = S.length - 1 := by omega
      have h2 : p + (S.length - 1 - q) < S.length - 1 := by omega
      simp only [h1] at heq
      exact hlast (p + (S.length - 1 - q)) h2 heq
    · have hk : S.length - 1 - p < min (S.length - p) (S.length - q) := by omega
      have heq := h (S.length - 1 - p) hk
      have h1 : p + (S.length - 1 - p) = S.length - 1 := by omega
      have h2 : q + (S.length - 1 - p) < S.length - 1 := by omega
      simp only [h1] at heq
      exact hlast (q + (S.length - 1 - p)) h2 heq.symm
  have hlcp_eq : ∀ p < S.length, ∀ q < S.length, p ≠ q →
      List.lcpLen (W.drop p) (W.drop q) = List.lcpLen (S.drop p) (S.drop q) := by
    intro p hp q hq hpq
    obtain ⟨k, hk, hne⟩ := hno_prefix p hp q hq hpq
    have hlt_S : List.lcpLen (S.drop p) (S.drop q) ≤ k := by
      by_contra hgt
      have htake := (List.le_lcpLen_iff.mp (show k + 1 ≤ List.lcpLen (S.drop p) (S.drop q) by
        omega)).2.2
      have hget := congrArg (fun l => l[k]?) htake
      simp only [List.getElem?_take_of_lt (by omega : k < k + 1), List.getElem?_drop,
        List.getElem?_eq_getElem (show p + k < S.length by omega),
        List.getElem?_eq_getElem (show q + k < S.length by omega), Option.some.injEq] at hget
      exact hne hget
    have hlt_W : List.lcpLen (W.drop p) (W.drop q) ≤ k := by
      by_contra hgt
      have htake := (List.le_lcpLen_iff.mp (show k + 1 ≤ List.lcpLen (W.drop p) (W.drop q) by
        omega)).2.2
      have hget := congrArg (fun l => l[k]?) htake
      simp only [List.getElem?_take_of_lt (by omega : k < k + 1), List.getElem?_drop,
        List.getElem?_eq_getElem (show p + k < W.length by omega),
        List.getElem?_eq_getElem (show q + k < W.length by omega), Option.some.injEq] at hget
      have hpk : p + k < S.length := by omega
      have hqk : q + k < S.length := by omega
      have hWp : W[p + k]'(by omega) = S[p + k]'hpk := List.getElem_append_left hpk
      have hWq : W[q + k]'(by omega) = S[q + k]'hqk := List.getElem_append_left hqk
      rw [hWp, hWq] at hget
      exact hne hget
    have htake_p : (W.drop p).take (k + 1) = (S.drop p).take (k + 1) := by
      rw [List.drop_append_of_le_length hp.le, List.take_append_of_le_length (by simp; omega)]
    have htake_q : (W.drop q).take (k + 1) = (S.drop q).take (k + 1) := by
      rw [List.drop_append_of_le_length hq.le, List.take_append_of_le_length (by simp; omega)]
    have h1 := List.min_lcpLen_eq_of_take_eq (W.drop p) htake_q
    have h2 := List.min_lcpLen_eq_of_take_eq (S.drop q) htake_p
    rw [List.lcpLen_comm (S.drop q) (W.drop p), List.lcpLen_comm (S.drop q) (S.drop p)] at h2
    have h3 : min (List.lcpLen (W.drop p) (W.drop q)) (k + 1) =
        min (List.lcpLen (S.drop p) (S.drop q)) (k + 1) := h1.trans h2
    omega
  have hord_iff : ∀ p < S.length, ∀ q < S.length, W.drop p < W.drop q ↔ S.drop p < S.drop q := by
    intro p hp q hq
    by_cases hpq : p = q
    · subst hpq; simp
    · obtain ⟨k, hk, hne⟩ := hno_prefix p hp q hq hpq
      set m := List.lcpLen (S.drop p) (S.drop q)
      have hm_lt : m < min (S.length - p) (S.length - q) := by
        by_contra hge
        have htake := (List.le_lcpLen_iff.mp (show k + 1 ≤ m by omega)).2.2
        have hget := congrArg (fun l => l[k]?) htake
        simp only [List.getElem?_take_of_lt (by omega : k < k + 1), List.getElem?_drop,
          List.getElem?_eq_getElem (show p + k < S.length by omega),
          List.getElem?_eq_getElem (show q + k < S.length by omega), Option.some.injEq] at hget
        exact hne hget
      have hm_W : List.lcpLen (W.drop p) (W.drop q) = m := hlcp_eq p hp q hq hpq
      have htake_S : (S.drop p).take m = (S.drop q).take m := (List.le_lcpLen_iff.mp le_rfl).2.2
      have htake_W : (W.drop p).take m = (W.drop q).take m := (List.le_lcpLen_iff.mp hm_W.ge).2.2
      have hpm_ne : S[p + m]'(by omega) ≠ S[q + m]'(by omega) := by
        intro heq_m
        have hm1 : m + 1 ≤ List.lcpLen (S.drop p) (S.drop q) := by
          rw [List.le_lcpLen_iff]
          refine ⟨by simp; omega, by simp; omega, ?_⟩
          apply List.ext_getElem (by simp; omega)
          intro j hj _
          simp only [List.length_take, List.length_drop] at hj
          by_cases hjm : j < m
          · have htj := congrArg (fun l => l[j]?) htake_S
            simp only [List.getElem?_take_of_lt hjm, List.getElem?_drop,
              List.getElem?_eq_getElem (show p + j < S.length by omega),
              List.getElem?_eq_getElem (show q + j < S.length by omega), Option.some.injEq] at htj
            simpa using htj
          · have hjm' : j = m := by omega
            subst hjm'
            simpa using heq_m
        omega
      have hcmp : ∀ (u v : List α) (hu : m < u.length) (hv : m < v.length),
          u.take m = v.take m → u[m] ≠ v[m] → (u < v ↔ u[m] < v[m]) := by
        intro u v hu hv htk hneq
        constructor
        · intro hlt
          have hd := drop_lt_drop_of_take_eq hlt htk
          rw [List.drop_eq_getElem_cons hu, List.drop_eq_getElem_cons hv] at hd
          rcases List.cons_lex_cons_iff.mp hd with hlt' | ⟨heq', _⟩
          · exact hlt'
          · exact absurd heq' hneq
        · intro hlt
          rw [← List.take_append_drop m u, ← List.take_append_drop m v, htk]
          have hdrop_lt : u.drop m < v.drop m := by
            rw [List.drop_eq_getElem_cons hu, List.drop_eq_getElem_cons hv]
            exact List.Lex.rel hlt
          clear htk hu hv hneq hlt
          induction (v.take m) with
          | nil => simpa using hdrop_lt
          | cons a t ih => exact List.Lex.cons ih
      have hS_iff := hcmp (S.drop p) (S.drop q) (by simp; omega) (by simp; omega)
        htake_S (by simpa using hpm_ne)
      have hW_iff := hcmp (W.drop p) (W.drop q) (by simp [W]; omega) (by simp [W]; omega)
        htake_W (by
          simp only [List.getElem_drop]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hpm_ne)
      rw [hW_iff, hS_iff]
      simp only [List.getElem_drop]
      have hWp : W[p + m]'(by omega) = S[p + m]'(by omega) := List.getElem_append_left (by omega)
      have hWq : W[q + m]'(by omega) = S[q + m]'(by omega) := List.getElem_append_left (by omega)
      rw [hWp, hWq]
  have hlex_eq : ∀ b < S.length, lexLcp W b = lexLcp S b := by
    intro b hb
    unfold lexLcp
    have hfilt : (Finset.range W.length).filter (fun p => W.drop p < W.drop b) =
        (Finset.range S.length).filter (fun p => S.drop p < S.drop b) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hpW, hlt⟩
        have hpS : p < S.length := by
          by_contra hge
          have hba := hlt_char b hb p (by omega) hpW
          exact (lt_asymm hlt hba).elim
        exact ⟨hpS, (hord_iff p hpS b hb).mp hlt⟩
      · rintro ⟨hpS, hlt⟩
        exact ⟨by omega, (hord_iff p hpS b hb).mpr hlt⟩
    rw [hfilt]
    refine Finset.sup_congr rfl fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hbp : b ≠ p := fun h => (lt_irrefl _ (h ▸ hp.2)).elim
    exact hlcp_eq b hb p hp.1 hbp
  have htail_len : ∀ fuel, ℓ ≤ fuel → (lexParseAux W fuel S.length).length ≤ 2 := by
    intro fuel hfuel
    cases ℓ with
    | zero =>
      cases fuel with
      | zero => simp [lexParseAux]
      | succ fuel => simp [lexParseAux, W]
    | succ k =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [lexParseAux_succ_of_lt W fuel (by omega)]
        cases k with
        | zero =>
          have hlen1 : max (lexLcp W S.length) 1 = 1 := by
            have := lexLcp_le_sub W S.length
            omega
          rw [hlen1]
          cases fuel with
          | zero => simp [lexParseAux]
          | succ fuel =>
            rw [lexParseAux_succ_of_ge W fuel (by omega)]
            simp
        | succ m =>
          have hWdrop : ∀ j ≤ m + 2, W.drop (S.length + j) = List.replicate (m + 2 - j) c := by
            intro j hj
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
              Nat.add_sub_cancel_left, List.drop_replicate]
          have hW0 : W.drop S.length = List.replicate (m + 2) c := by
            simpa using hWdrop 0 (by omega)
          have hW1 : W.drop (S.length + 1) = List.replicate (m + 1) c := by
            simpa using hWdrop 1 (by omega)
          have hlt_next : W.drop (S.length + 1) < W.drop S.length := by
            rw [hW1, hW0]
            have hpre : List.replicate (m + 1) c <+: List.replicate (m + 2) c :=
              ⟨[c], (List.replicate_succ' (n := m + 1) (a := c)).symm⟩
            exact lt_of_le_of_ne (List.isPrefix_le hpre) (by
              intro heq; have := congrArg List.length heq; simp at this)
          have hlcp_ge : m + 1 ≤ lexLcp W S.length := by
            have h1 := lcpLen_le_lexLcp (S := W) (b := S.length) (p := S.length + 1)
              (by omega) hlt_next
            have h2 : List.lcpLen (W.drop S.length) (W.drop (S.length + 1)) = m + 1 := by
              rw [hW0, hW1]
              have hle : m + 1 ≤
                  List.lcpLen (List.replicate (m + 2) c) (List.replicate (m + 1) c) := by
                rw [List.le_lcpLen_iff]
                refine ⟨by simp, by simp, ?_⟩
                simp
              have hge := List.lcpLen_le_length_right (List.replicate (m + 2) c)
                (List.replicate (m + 1) c)
              simp only [List.length_replicate] at hge
              omega
            omega
          have hstep : S.length + max (lexLcp W S.length) 1 ≥ S.length + m + 1 := by omega
          cases fuel with
          | zero => omega
          | succ fuel =>
            by_cases hb2 : S.length + max (lexLcp W S.length) 1 < W.length
            · rw [lexParseAux_succ_of_lt W fuel hb2]
              cases fuel with
              | zero => simp [lexParseAux]
              | succ fuel =>
                rw [lexParseAux_succ_of_ge W fuel (by omega)]
                simp
            · rw [lexParseAux_succ_of_ge W fuel (by omega)]
              simp
  have hmain : ∀ fuel₁ fuel₂ b, S.length - b ≤ fuel₁ → W.length - b ≤ fuel₂ → b ≤ S.length →
      (lexParseAux S fuel₁ b).length ≤ (lexParseAux W fuel₂ b).length ∧
      (lexParseAux W fuel₂ b).length ≤ (lexParseAux S fuel₁ b).length + 2 := by
    intro fuel₁
    induction fuel₁ with
    | zero =>
      intro fuel₂ b hf1 hf2 hb
      have hb_eq : b = S.length := by omega
      subst hb_eq
      simp only [lexParseAux, List.length_nil, Nat.zero_le, Nat.zero_add, true_and]
      exact htail_len fuel₂ (by omega)
    | succ fuel₁ ih =>
      intro fuel₂ b hf1 hf2 hb
      by_cases hlt : b < S.length
      · cases fuel₂ with
        | zero => omega
        | succ fuel₂ =>
          rw [lexParseAux_succ_of_lt W fuel₂ (by omega),
            lexParseAux_succ_of_lt S fuel₁ hlt, hlex_eq b hlt]
          have hlen_le : max (lexLcp S b) 1 ≤ S.length - b := by
            have := lexLcp_le_sub S b; omega
          have hih := ih fuel₂ (b + max (lexLcp S b) 1) (by omega) (by omega) (by omega)
          simp only [List.length_cons]
          omega
      · have hb_eq : b = S.length := by omega
        subst hb_eq
        rw [lexParseAux_succ_of_ge S fuel₁ le_rfl]
        simp only [List.length_nil, Nat.zero_le, Nat.zero_add, true_and]
        exact htail_len fuel₂ (by omega)
  exact hmain S.length W.length 0 (by omega) (by omega) (Nat.zero_le _)

end Papers.arxiv_2608_03351
