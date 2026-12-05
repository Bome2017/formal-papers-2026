module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, "Further Remarks on Separating
   Words", arXiv:2608.30928, https://arxiv.org/abs/2608.30928. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30928.Defs
public import Papers.arxiv_2608_30928.DelimiterAutomata

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversals and the Reversal Separation Gap

Formalization of Sections 5.2–5.3 and Theorem `thm:reversal-gap` of John W. Nicol,
"Further Remarks on Separating Words" (`arXiv:2608.30928`).

## Main definitions

* `delimK`, `TransTable`, `evalTable`, `imageTable`, `replBlockSet`, `replStar`: transition tables
  `𝒟_N` and replacement languages `ℛ_z`, `ℛ_z^*` (`main.tex:617-705`).
* `palindromicSymCode`, `palindromicEncode`: the fixed-length 3-bit palindromic binary code
  (`main.tex:896-900`).

## Main results

* `lem_replacement_word` (`lem:replacement-word`, `main.tex:630-640`): universal replacement word.
* `lem_stable_suffix` (`lem:stable-suffix`, `main.tex:715-723`): common image-minimizing suffix.
* `lem_delimiter_pair` (`lem:delimiter-pair`, `main.tex:782-793`): hard pair over `Σ`.
* `lem_palindromic_code` (`lem:palindromic-code`, `main.tex:877-890`): reduction to binary words.
* `lem_exact_length_padding` (`lem:exact-length-padding`, `main.tex:932-944`): length `L` padding.
* `thm_reversal_gap` (`thm:reversal-gap`, `main.tex:454-465`): exponential forward/reverse DFA gap.
-/

public section

namespace Papers.arxiv_2608_30928

/-! ### Section 5.2: Replacement word and common suffix -/

/-- The least integer `k` such that `2 ^ k > N ^ 2` (`main.tex:617`). -/
def delimK (N : ℕ) : ℕ :=
  Nat.log 2 (N ^ 2) + 1

theorem delimK_gt_sq (N : ℕ) : N ^ 2 < 2 ^ delimK N := by
  unfold delimK
  exact Nat.lt_pow_succ_log_self (by norm_num) (N ^ 2)

theorem delimK_minimal {N k' : ℕ} (hk' : k' < delimK N) (hN : 1 ≤ N) : 2 ^ k' ≤ N ^ 2 := by
  unfold delimK at hk'
  have hle : k' ≤ Nat.log 2 (N ^ 2) := by omega
  calc 2 ^ k' ≤ 2 ^ Nat.log 2 (N ^ 2) := Nat.pow_le_pow_right (by norm_num) hle
    _ ≤ N ^ 2 := Nat.pow_log_le_self 2 (by positivity)

theorem delimK_le_two_mul {N : ℕ} (hN : 2 ≤ N) : delimK N ≤ 2 * N := by
  unfold delimK
  have hlt : N ^ 2 < 2 ^ (2 * N) := by
    have h4 : 2 ^ (2 * N) = 4 ^ N := by
      rw [pow_mul]
      norm_num
    have hlt4 : ∀ m : ℕ, 2 ≤ m → m ^ 2 < 4 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        calc (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
          _ < 4 * 4 ^ k := by omega
          _ = 4 ^ (k + 1) := by rw [← pow_succ']
    rw [h4]
    exact hlt4 N hN
  have hlog : Nat.log 2 (N ^ 2) < 2 * N := Nat.log_lt_of_lt_pow (by positivity) hlt
  omega

theorem delimK_le_three_logb {N : ℕ} (hN : 2 ≤ N) :
    (delimK N : ℝ) ≤ 3 * Real.logb 2 N := by
  unfold delimK
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 N := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 N :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hN)
  have hpow : ((2 : ℝ) ^ Nat.log 2 (N ^ 2)) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by positivity : N ^ 2 ≠ 0)
  have hlog_le : (Nat.log 2 (N ^ 2) : ℝ) ≤ 2 * Real.logb 2 N := by
    calc (Nat.log 2 (N ^ 2) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 (N ^ 2)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 ((N : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
      _ = 2 * Real.logb 2 N := by rw [Real.logb_pow]; norm_num
  push_cast
  linarith

/-- Complete transition tables `𝒟_N` on `Q = Fin N` over `Σ` (`main.tex:619-623`). -/
abbrev TransTable (N : ℕ) : Type :=
  Fin N → DelimSym → Fin N

/-- Extension of a transition table `δ_D` to words. -/
def evalTable {N : ℕ} (D : TransTable N) (q : Fin N) (w : List DelimSym) : Fin N :=
  List.foldl D q w

private theorem evalTable_nil {N : ℕ} (D : TransTable N) (q : Fin N) :
    evalTable D q [] = q := rfl

private theorem evalTable_cons {N : ℕ} (D : TransTable N) (q : Fin N) (a : DelimSym)
    (w : List DelimSym) :
    evalTable D q (a :: w) = evalTable D (D q a) w := rfl

private theorem evalTable_append {N : ℕ} (D : TransTable N) (q : Fin N) (u v : List DelimSym) :
    evalTable D q (u ++ v) = evalTable D (evalTable D q u) v := by
  simp [evalTable, List.foldl_append]

/-- Extension of a transition table `δ_D` to subsets of states (`Finset (Fin N)`). -/
def imageTable {N : ℕ} (D : TransTable N) (S : Finset (Fin N)) (w : List DelimSym) :
    Finset (Fin N) :=
  S.image (fun q ↦ evalTable D q w)

private theorem imageTable_append {N : ℕ} (D : TransTable N) (S : Finset (Fin N))
    (u v : List DelimSym) :
    imageTable D S (u ++ v) = imageTable D (imageTable D S u) v := by
  simp only [imageTable, Finset.image_image]
  apply Finset.image_congr
  intro q _
  exact evalTable_append D q u v

private theorem card_transTable (N : ℕ) : Fintype.card (TransTable N) = N ^ (4 * N) := by
  simp only [TransTable, Fintype.card_fun, card_delimSym, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- Convert a length-`k` Boolean vector to a `{1, 2}`-word of length `k`. -/
private def boolVecToDigits {k : ℕ} (s : Fin k → Bool) : List DelimSym :=
  (List.finRange k).map (fun i ↦ if s i then .two else .one)

private theorem boolVecToDigits_length {k : ℕ} (s : Fin k → Bool) :
    (boolVecToDigits s).length = k := by
  simp [boolVecToDigits]

private theorem boolVecToDigits_isDigit {k : ℕ} (s : Fin k → Bool) :
    ∀ a ∈ boolVecToDigits s, isDigit a := by
  intro a ha
  simp only [boolVecToDigits, List.mem_map, List.mem_finRange, true_and] at ha
  rcases ha with ⟨i, rfl⟩
  cases s i
  · exact isDigit_one
  · exact isDigit_two

private theorem boolVecToDigits_getElem {k : ℕ} (s : Fin k → Bool) (i : Fin k) :
    (boolVecToDigits s)[i.val]'(by rw [boolVecToDigits_length]; exact i.isLt) =
      if s i then .two else .one := by
  simp [boolVecToDigits]

/-- One stage of the replacement-word construction (`main.tex:654-685`). -/
private theorem exists_stage_blocks {N : ℕ} (D : TransTable N) (p q : Fin N)
    (pref : List DelimSym) :
    ∃ x y : List DelimSym,
      x ∈ goodBlock (delimK N) ∧
      y ∉ goodBlock (delimK N) ∧
      (∃ u : List DelimSym, (∀ a ∈ u, isDigit a) ∧ x = u ++ [.hash]) ∧
      (∃ v : List DelimSym, (∀ a ∈ v, isDigit a) ∧ y = v ++ [.hash]) ∧
      x.length = y.length ∧
      x.length ≤ 2 * delimK N ∧
      evalTable D p (pref ++ x) = evalTable D p (pref ++ y) ∧
      evalTable D q (pref ++ x) = evalTable D q (pref ++ y) := by
  let k := delimK N
  let f : (Fin k → Bool) → Fin N × Fin N :=
    fun s ↦ (evalTable D p (pref ++ boolVecToDigits s), evalTable D q (pref ++ boolVecToDigits s))
  have hlt : Fintype.card (Fin N × Fin N) < Fintype.card (Fin k → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, ← sq]
    exact delimK_gt_sq N
  obtain ⟨s₁, s₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hdiff : ∃ l : Fin k, s₁ l ≠ s₂ l := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hdiff with ⟨l, hl⟩
  have hordered : ∃ s t : Fin k → Bool, s l = false ∧ t l = true ∧ f s = f t := by
    cases h1 : s₁ l <;> cases h2 : s₂ l
    · exact False.elim (hl (h1.trans h2.symm))
    · exact ⟨s₁, s₂, h1, h2, hfeq⟩
    · exact ⟨s₂, s₁, h2, h1, hfeq.symm⟩
    · exact False.elim (hl (h1.trans h2.symm))
  rcases hordered with ⟨s, t, hsl, htl, hfst⟩
  let suf : List DelimSym := List.replicate l.val .two ++ [.hash]
  let x : List DelimSym := boolVecToDigits s ++ suf
  let y : List DelimSym := boolVecToDigits t ++ suf
  have hx_mem : x ∈ goodBlock k := by
    let ds := boolVecToDigits s
    have hds_len : ds.length = k := boolVecToDigits_length s
    have hds_l : ds[l.val]'(by omega) = .one := by
      simp [ds, boolVecToDigits_getElem, hsl]
    have hds_split : ds = ds.take l.val ++ [.one] ++ ds.drop (l.val + 1) := by
      have h2 : ds.drop l.val = .one :: ds.drop (l.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), hds_l]
      calc ds = ds.take l.val ++ ds.drop l.val := (List.take_append_drop l.val ds).symm
        _ = ds.take l.val ++ (.one :: ds.drop (l.val + 1)) := by rw [h2]
        _ = ds.take l.val ++ [.one] ++ ds.drop (l.val + 1) := by simp
    rw [mem_goodBlock_iff]
    refine ⟨ds.take l.val, ds.drop (l.val + 1) ++ List.replicate l.val .two, ?_, ?_, ?_, ?_⟩
    · intro a ha
      exact boolVecToDigits_isDigit s a (List.mem_of_mem_take ha)
    · intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact boolVecToDigits_isDigit s a (List.mem_of_mem_drop h1)
      · rw [List.eq_of_mem_replicate h2]; exact isDigit_two
    · simp only [List.length_append, List.length_drop, hds_len, List.length_replicate]
      omega
    · change ds ++ suf = _
      conv_lhs => rw [hds_split]
      simp [suf, List.append_assoc]
  have hy_not_mem : y ∉ goodBlock k := by
    rw [mem_goodBlock_iff]
    rintro ⟨u, v, hu, hv, hvlen, hyeq⟩
    have hlen_y : y.length = k + l.val + 1 := by
      simp [y, suf, boolVecToDigits_length]; omega
    have hlen_uv :
        (u ++ [DelimSym.one] ++ v ++ [DelimSym.hash]).length = u.length + 1 + (k - 1) + 1 := by
      simp [hvlen]; omega
    have hulen : u.length = l.val := by
      have := congrArg List.length hyeq
      rw [hlen_y, hlen_uv] at this
      have hk1 : 1 ≤ k := by omega
      omega
    have hget := congrArg (fun lst ↦ lst[l.val]?) hyeq
    have hlhs : y[l.val]? = some .two := by
      have hl_lt : l.val < (boolVecToDigits t).length := by
        rw [boolVecToDigits_length]; exact l.isLt
      rw [List.getElem?_append_left hl_lt, List.getElem?_eq_getElem hl_lt,
        boolVecToDigits_getElem, htl]
      rfl
    have hrhs : (u ++ [.one] ++ v ++ [.hash])[l.val]? = some .one := by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
        hulen, Nat.sub_self]
      simp
    rw [hlhs, hrhs] at hget
    exact absurd (Option.some.inj hget) (by decide)
  have hx_form : ∃ u : List DelimSym, (∀ a ∈ u, isDigit a) ∧ x = u ++ [.hash] := by
    refine ⟨boolVecToDigits s ++ List.replicate l.val .two, ?_, by simp [x, suf, List.append_assoc]⟩
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact boolVecToDigits_isDigit s a h1
    · rw [List.eq_of_mem_replicate h2]; exact isDigit_two
  have hy_form : ∃ v : List DelimSym, (∀ a ∈ v, isDigit a) ∧ y = v ++ [.hash] := by
    refine ⟨boolVecToDigits t ++ List.replicate l.val .two, ?_, by simp [y, suf, List.append_assoc]⟩
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact boolVecToDigits_isDigit t a h1
    · rw [List.eq_of_mem_replicate h2]; exact isDigit_two
  have hp_eq : evalTable D p (pref ++ x) = evalTable D p (pref ++ y) := by
    have h1 : evalTable D p (pref ++ boolVecToDigits s) =
        evalTable D p (pref ++ boolVecToDigits t) := congrArg Prod.fst hfst
    calc evalTable D p (pref ++ x)
        = evalTable D p ((pref ++ boolVecToDigits s) ++ suf) := by
            simp only [x, List.append_assoc]
      _ = evalTable D (evalTable D p (pref ++ boolVecToDigits s)) suf := evalTable_append ..
      _ = evalTable D (evalTable D p (pref ++ boolVecToDigits t)) suf := by rw [h1]
      _ = evalTable D p ((pref ++ boolVecToDigits t) ++ suf) := (evalTable_append ..).symm
      _ = evalTable D p (pref ++ y) := by simp only [y, List.append_assoc]
  have hq_eq : evalTable D q (pref ++ x) = evalTable D q (pref ++ y) := by
    have h2 : evalTable D q (pref ++ boolVecToDigits s) =
        evalTable D q (pref ++ boolVecToDigits t) := congrArg Prod.snd hfst
    calc evalTable D q (pref ++ x)
        = evalTable D q ((pref ++ boolVecToDigits s) ++ suf) := by
            simp only [x, List.append_assoc]
      _ = evalTable D (evalTable D q (pref ++ boolVecToDigits s)) suf := evalTable_append ..
      _ = evalTable D (evalTable D q (pref ++ boolVecToDigits t)) suf := by rw [h2]
      _ = evalTable D q ((pref ++ boolVecToDigits t) ++ suf) := (evalTable_append ..).symm
      _ = evalTable D q (pref ++ y) := by simp only [y, List.append_assoc]
  refine ⟨x, y, hx_mem, hy_not_mem, hx_form, hy_form, ?_, ?_, hp_eq, hq_eq⟩
  · simp [x, y, boolVecToDigits_length]
  · simp only [x, suf, List.length_append, boolVecToDigits_length, List.length_replicate,
      List.length_singleton]
    have := l.isLt
    omega

/-- **Lemma** (`lem:replacement-word`, `main.tex:630-640`): for `N ≥ 2`, there is a nonempty word
`z ∈ G_k` of length `≤ 2 * k * N ^ (4 * N + 2)` such that for every `D ∈ 𝒟_N` and `p, q ∈ Fin N`,
some `h ∈ \overline{G_k}` with `|h| = |z|` has the same action as `z` on `p` and `q`. -/
theorem lem_replacement_word {N : ℕ} (hN : 2 ≤ N) :
    ∃ z : List DelimSym,
      z ≠ [] ∧
      z ∈ goodLang (delimK N) ∧
      z.length ≤ 2 * delimK N * N ^ (4 * N + 2) ∧
      ∀ (D : TransTable N) (p q : Fin N),
        ∃ h : List DelimSym,
          h ∈ goodLangCompl (delimK N) ∧
          h.length = z.length ∧
          evalTable D p z = evalTable D p h ∧
          evalTable D q z = evalTable D q h := by
  let triples : List (TransTable N × Fin N × Fin N) :=
    (Finset.univ : Finset (TransTable N × Fin N × Fin N)).toList
  have htriples_len : triples.length = N ^ (4 * N + 2) := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      card_transTable, Fintype.card_fin]
    ring
  have hbuild : ∀ (L : List (TransTable N × Fin N × Fin N)),
      ∃ (xs : List (List DelimSym)),
        xs.length = L.length ∧
        (∀ x ∈ xs, x ∈ goodBlock (delimK N)) ∧
        (∀ x ∈ xs, ∃ u : List DelimSym, (∀ a ∈ u, isDigit a) ∧ x = u ++ [.hash]) ∧
        (∀ x ∈ xs, x.length ≤ 2 * delimK N) ∧
        (∀ t ∈ L, ∃ hs : List (List DelimSym),
          hs ≠ [] ∧
          (∀ b ∈ hs, ∃ u : List DelimSym, (∀ a ∈ u, isDigit a) ∧ b = u ++ [.hash]) ∧
          (∃ b ∈ hs, b ∉ goodBlock (delimK N)) ∧
          hs.flatten.length = xs.flatten.length ∧
          evalTable t.1 t.2.1 xs.flatten = evalTable t.1 t.2.1 hs.flatten ∧
          evalTable t.1 t.2.2 xs.flatten = evalTable t.1 t.2.2 hs.flatten) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      exact ⟨[], rfl, by simp, by simp, by simp, by simp⟩
    | append_singleton L t ih =>
      obtain ⟨xs, hlen, hgood, hform, hblen, hmem⟩ := ih
      obtain ⟨x, y, hx_good, hy_ngood, hx_form, hy_form, hxy_len, hx_len, hp_eq, hq_eq⟩ :=
        exists_stage_blocks t.1 t.2.1 t.2.2 xs.flatten
      refine ⟨xs ++ [x], by simp [hlen], ?_, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hgood b h1
        · rw [List.mem_singleton.mp h2]; exact hx_good
      · intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hform b h1
        · rw [List.mem_singleton.mp h2]; exact hx_form
      · intro b hb
        rcases List.mem_append.mp hb with h1 | h2
        · exact hblen b h1
        · rw [List.mem_singleton.mp h2]; exact hx_len
      · intro t' ht'
        rcases List.mem_append.mp ht' with h1 | h2
        · obtain ⟨hs, _, hs_form, ⟨b₀, hb₀_mem, hb₀_ngood⟩, hs_len, hs_p, hs_q⟩ := hmem t' h1
          refine ⟨hs ++ [x], by simp, ?_, ⟨b₀, by simp [hb₀_mem], hb₀_ngood⟩, ?_, ?_, ?_⟩
          · intro b hb
            rcases List.mem_append.mp hb with hb1 | hb2
            · exact hs_form b hb1
            · rw [List.mem_singleton.mp hb2]; exact hx_form
          · simp [hs_len]
          · simp only [List.flatten_append, List.flatten_singleton, evalTable_append, hs_p]
          · simp only [List.flatten_append, List.flatten_singleton, evalTable_append, hs_q]
        · rw [List.mem_singleton.mp h2]
          refine ⟨xs ++ [y], by simp, ?_, ⟨y, by simp, hy_ngood⟩, ?_, ?_, ?_⟩
          · intro b hb
            rcases List.mem_append.mp hb with hb1 | hb2
            · exact hform b hb1
            · rw [List.mem_singleton.mp hb2]; exact hy_form
          · simp [hxy_len]
          · simpa [List.flatten_append, List.flatten_singleton] using hp_eq
          · simpa [List.flatten_append, List.flatten_singleton] using hq_eq
  obtain ⟨xs, hxs_len, hxs_good, hxs_form, hxs_blen, hxs_mem⟩ := hbuild triples
  have hxs_ne : xs ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hxs_len
    have hpos : 0 < N ^ (4 * N + 2) := by positivity
    omega
  have hz_ne : xs.flatten ≠ [] := by
    cases xs with
    | nil => exact False.elim (hxs_ne rfl)
    | cons b bs =>
      rcases hxs_form b List.mem_cons_self with ⟨u, _, rfl⟩
      simp
  have hz_len : xs.flatten.length ≤ 2 * delimK N * N ^ (4 * N + 2) := by
    have hsum : ∀ bs : List (List DelimSym), (∀ b ∈ bs, b.length ≤ 2 * delimK N) →
        bs.flatten.length ≤ bs.length * (2 * delimK N) := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons b bs' ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hb := hbs b List.mem_cons_self
        have hih := ih (fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx))
        linarith
    have h1 := hsum xs hxs_blen
    rw [hxs_len, htriples_len, mul_comm] at h1
    exact h1
  refine ⟨xs.flatten, hz_ne, mem_goodLang_iff.mpr ⟨xs, hxs_ne, hxs_good, rfl⟩, hz_len,
    fun D p q ↦ ?_⟩
  have hmem_t : (D, p, q) ∈ triples := Finset.mem_toList.mpr (Finset.mem_univ _)
  obtain ⟨hs, hs_ne, hs_form, ⟨b₀, hb₀_mem, hb₀_ngood⟩, hs_len, hs_p, hs_q⟩ :=
    hxs_mem (D, p, q) hmem_t
  refine ⟨hs.flatten, mem_goodLangCompl_iff.mpr ⟨mem_gammaLang_iff.mpr ?_, ?_⟩, hs_len, hs_p, hs_q⟩
  · intro hat
    rw [List.mem_flatten] at hat
    rcases hat with ⟨b, hb, hba⟩
    rcases hs_form b hb with ⟨u, hu, rfl⟩
    simp only [List.mem_append, List.mem_singleton] at hba
    rcases hba with h' | h'
    · exact isDigit_ne_at (hu _ h') rfl
    · exact absurd h' (by decide)
  · rw [flatten_mem_goodLang_iff hs_ne hs_form]
    intro hall
    exact hb₀_ngood (hall b₀ hb₀_mem)

/-- The replacement block language `ℛ_z = {@ h : h ∈ \overline{G_k}, |h| = |z|}`
(`main.tex:702-703`). -/
def replBlockSet (k : ℕ) (z : List DelimSym) : Set (List DelimSym) :=
  {r | ∃ h ∈ goodLangCompl k, h.length = z.length ∧ r = .atSym :: h}

/-- The Kleene star `ℛ_z^*` (`main.tex:705`). -/
def replStar (k : ℕ) (z : List DelimSym) : Set (List DelimSym) :=
  {w | ∃ cs : List (List DelimSym), (∀ r ∈ cs, r ∈ replBlockSet k z) ∧ w = cs.flatten}

private theorem replStar_nil (k : ℕ) (z : List DelimSym) : [] ∈ replStar k z :=
  ⟨[], by simp, rfl⟩

private theorem replBlockSet_subset_replStar {k : ℕ} {z r : List DelimSym}
    (hr : r ∈ replBlockSet k z) : r ∈ replStar k z :=
  ⟨[r], by simpa using hr, by simp⟩

private theorem replStar_append {k : ℕ} {z u v : List DelimSym}
    (hu : u ∈ replStar k z) (hv : v ∈ replStar k z) : u ++ v ∈ replStar k z := by
  rcases hu with ⟨cs₁, hcs₁, rfl⟩
  rcases hv with ⟨cs₂, hcs₂, rfl⟩
  refine ⟨cs₁ ++ cs₂, ?_, by simp⟩
  intro r hr
  rcases List.mem_append.mp hr with h1 | h2
  · exact hcs₁ r h1
  · exact hcs₂ r h2

private theorem replStar_subset_delimLang {k : ℕ} {z w : List DelimSym}
    (hw : w ∈ replStar k z) : w ∈ delimLang k := by
  rcases hw with ⟨cs, hcs, rfl⟩
  induction cs with
  | nil => exact delimLang_nil k
  | cons r cs' ih =>
    rcases hcs r List.mem_cons_self with ⟨h, hh, _, rfl⟩
    have hr_mem : .atSym :: h ∈ delimLang k := delimLang_cons_at hh
    have hrest := ih (fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx))
    simpa [List.flatten_cons] using delimLang_append hr_mem hrest

private theorem at_replicate_one_mem_replBlockSet (k : ℕ) (z : List DelimSym) :
    (.atSym :: List.replicate z.length .one) ∈ replBlockSet k z :=
  ⟨List.replicate z.length .one, replicate_one_mem_goodLangCompl k z.length,
    List.length_replicate, rfl⟩

/-- **Lemma** (`lem:stable-suffix`, `main.tex:715-723`): there is a word `w ∈ ℛ_z^*` beginning
with `@` of length `≤ (1 + 2 ^ N * N ^ (4 * N)) * (z.length + 1)` that minimizes
`|\delta_D(Q, w)|` stably under right-multiplication by `ℛ_z^*` for every `D ∈ 𝒟_N`. -/
theorem lem_stable_suffix {N : ℕ} (z : List DelimSym) :
    ∃ w : List DelimSym,
      w ∈ replStar (delimK N) z ∧
      w.head? = some .atSym ∧
      w.length ≤ (1 + 2 ^ N * N ^ (4 * N)) * (z.length + 1) ∧
      ∀ (D : TransTable N) (c : List DelimSym), c ∈ replStar (delimK N) z →
        (imageTable D Finset.univ w).card = (imageTable D Finset.univ (w ++ c)).card := by
  classical
  let k := delimK N
  -- For each `D ∈ 𝒟_N`, choose a block-list `cs_D` minimizing image size and then block count.
  have hex_e : ∀ D : TransTable N,
      ∃ cs : List (List DelimSym),
        (∀ r ∈ cs, r ∈ replBlockSet k z) ∧
        cs.length < 2 ^ N ∧
        ∀ c ∈ replStar k z,
          (imageTable D Finset.univ cs.flatten).card ≤ (imageTable D Finset.univ c).card := by
    intro D
    have hmin_ex : ∃ m : ℕ, ∃ c ∈ replStar k z, (imageTable D Finset.univ c).card = m :=
      ⟨(imageTable D Finset.univ []).card, [], replStar_nil k z, rfl⟩
    let m₀ := Nat.find hmin_ex
    have hm₀_min : ∀ c ∈ replStar k z, m₀ ≤ (imageTable D Finset.univ c).card := by
      intro c hc
      exact Nat.find_min' hmin_ex ⟨c, hc, rfl⟩
    have hlen_ex : ∃ len : ℕ, ∃ cs : List (List DelimSym),
        cs.length = len ∧ (∀ r ∈ cs, r ∈ replBlockSet k z) ∧
        (imageTable D Finset.univ cs.flatten).card = m₀ := by
      obtain ⟨c, hc, hcard⟩ := Nat.find_spec hmin_ex
      rcases hc with ⟨cs, hcs, rfl⟩
      exact ⟨cs.length, cs, rfl, hcs, hcard⟩
    let l₀ := Nat.find hlen_ex
    obtain ⟨cs, hcs_len, hcs_mem, hcs_card⟩ := Nat.find_spec hlen_ex
    have hl₀_lt : cs.length < 2 ^ N := by
      by_contra hge
      push Not at hge
      have hcard_lt : Fintype.card (Finset (Fin N)) < Fintype.card (Fin (2 ^ N + 1)) := by
        simp only [Fintype.card_finset, Fintype.card_fin]
        omega
      let g : Fin (2 ^ N + 1) → Finset (Fin N) :=
        fun i ↦ imageTable D Finset.univ (cs.take i.val).flatten
      obtain ⟨i₁, i₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
      have hord : ∃ a b : ℕ, a < b ∧ b ≤ 2 ^ N ∧
          imageTable D Finset.univ (cs.take a).flatten =
          imageTable D Finset.univ (cs.take b).flatten := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact ⟨i₁.val, i₂.val, h, by omega, hgeq⟩
        · exact ⟨i₂.val, i₁.val, h, by omega, hgeq.symm⟩
      rcases hord with ⟨a, b, hab, hb, himg_eq⟩
      let cs' := cs.take a ++ cs.drop b
      have hcs'_mem : ∀ r ∈ cs', r ∈ replBlockSet k z := by
        intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hcs_mem r (List.mem_of_mem_take h1)
        · exact hcs_mem r (List.mem_of_mem_drop h2)
      have hcs'_len : cs'.length < l₀ := by
        have hlen' : cs'.length = a + (cs.length - b) := by
          simp only [cs', List.length_append, List.length_take, List.length_drop]
          omega
        omega
      have hcs'_img :
          imageTable D Finset.univ cs'.flatten = imageTable D Finset.univ cs.flatten := by
        calc imageTable D Finset.univ cs'.flatten
            = imageTable D Finset.univ ((cs.take a).flatten ++ (cs.drop b).flatten) := by
              simp [cs']
          _ = imageTable D (imageTable D Finset.univ (cs.take a).flatten) (cs.drop b).flatten :=
              imageTable_append D _ _ _
          _ = imageTable D (imageTable D Finset.univ (cs.take b).flatten) (cs.drop b).flatten := by
              rw [himg_eq]
          _ = imageTable D Finset.univ ((cs.take b).flatten ++ (cs.drop b).flatten) :=
              (imageTable_append D _ _ _).symm
          _ = imageTable D Finset.univ cs.flatten := by
              rw [← List.flatten_append, List.take_append_drop]
      exact Nat.find_min hlen_ex hcs'_len ⟨cs', rfl, hcs'_mem, by rw [hcs'_img, hcs_card]⟩
    refine ⟨cs, hcs_mem, hl₀_lt, fun c hc ↦ ?_⟩
    rw [hcs_card]
    exact hm₀_min c hc
  choose csOf hcsOf_mem hcsOf_len hcsOf_min using hex_e
  let Ds : List (TransTable N) := (Finset.univ : Finset (TransTable N)).toList
  have hDs_len : Ds.length = N ^ (4 * N) := by
    rw [Finset.length_toList, Finset.card_univ, card_transTable]
  let wBlocks : List (List DelimSym) :=
    (.atSym :: List.replicate z.length .one) :: (Ds.map csOf).flatten
  let w : List DelimSym := wBlocks.flatten
  have hwBlocks_mem : ∀ r ∈ wBlocks, r ∈ replBlockSet k z := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact at_replicate_one_mem_replBlockSet k z
    · rw [List.mem_flatten] at hmem
      rcases hmem with ⟨cs, hcs, hrcs⟩
      rw [List.mem_map] at hcs
      rcases hcs with ⟨D, _, rfl⟩
      exact hcsOf_mem D r hrcs
  have hw_mem : w ∈ replStar k z := ⟨wBlocks, hwBlocks_mem, rfl⟩
  have hw_head : w.head? = some .atSym := by
    simp [w, wBlocks]
  have hwBlocks_card : wBlocks.length ≤ 1 + 2 ^ N * N ^ (4 * N) := by
    have hsum : ∀ L : List (TransTable N), (L.map csOf).flatten.length ≤ 2 ^ N * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons D L' ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          Nat.mul_succ]
        have := hcsOf_len D
        omega
    have h1 := hsum Ds
    rw [hDs_len] at h1
    simp only [wBlocks, List.length_cons]
    omega
  have hw_len : w.length ≤ (1 + 2 ^ N * N ^ (4 * N)) * (z.length + 1) := by
    have hblk_len : ∀ r ∈ wBlocks, r.length = z.length + 1 := by
      intro r hr
      rcases hwBlocks_mem r hr with ⟨h, _, hhlen, rfl⟩
      simp [hhlen]
    have hflat_len : ∀ bs : List (List DelimSym), (∀ r ∈ bs, r.length = z.length + 1) →
        bs.flatten.length = bs.length * (z.length + 1) := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons r bs' ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
        rw [hbs r List.mem_cons_self, ih (fun x hx ↦ hbs x (List.mem_cons_of_mem _ hx))]
        omega
    rw [hflat_len wBlocks hblk_len]
    exact Nat.mul_le_mul_right (z.length + 1) hwBlocks_card
  refine ⟨w, hw_mem, hw_head, hw_len, fun D c hc ↦ ?_⟩
  -- `w` contains `(csOf D).flatten` as a factor `w = a ++ (csOf D).flatten ++ b`.
  have hD_mem : D ∈ Ds := Finset.mem_toList.mpr (Finset.mem_univ D)
  obtain ⟨Ds₁, Ds₂, hDs_eq⟩ := List.append_of_mem hD_mem
  have hw_split : ∃ a b : List DelimSym, w = a ++ (csOf D).flatten ++ b := by
    refine ⟨(.atSym :: List.replicate z.length .one) ++ (Ds₁.map csOf).flatten.flatten,
      (Ds₂.map csOf).flatten.flatten, ?_⟩
    simp [w, wBlocks, hDs_eq, List.map_append, List.flatten_append, List.append_assoc]
  rcases hw_split with ⟨a, b, hw_ab⟩
  have hw_le_e : (imageTable D Finset.univ w).card ≤
      (imageTable D Finset.univ (csOf D).flatten).card := by
    rw [hw_ab, imageTable_append, imageTable_append]
    calc (imageTable D (imageTable D (imageTable D Finset.univ a) (csOf D).flatten) b).card
        ≤ (imageTable D (imageTable D Finset.univ a) (csOf D).flatten).card :=
          Finset.card_image_le
      _ ≤ (imageTable D Finset.univ (csOf D).flatten).card := by
          apply Finset.card_le_card
          apply Finset.image_subset_image
          exact Finset.subset_univ _
  have hw_eq_e : (imageTable D Finset.univ w).card =
      (imageTable D Finset.univ (csOf D).flatten).card :=
    le_antisymm hw_le_e (hcsOf_min D w hw_mem)
  have hwc_ge : (imageTable D Finset.univ w).card ≤ (imageTable D Finset.univ (w ++ c)).card := by
    rw [hw_eq_e]
    exact hcsOf_min D (w ++ c) (replStar_append hw_mem hc)
  have hwc_le : (imageTable D Finset.univ (w ++ c)).card ≤ (imageTable D Finset.univ w).card := by
    rw [imageTable_append]
    exact Finset.card_image_le
  exact le_antisymm hwc_ge hwc_le

/-! ### Section 5.3: Completing the construction -/

/-- Repeating a word `m` times by concatenation. -/
private def delimPow (w : List DelimSym) (m : ℕ) : List DelimSym :=
  (List.replicate m w).flatten

private theorem delimPow_length (w : List DelimSym) (m : ℕ) :
    (delimPow w m).length = m * w.length := by
  simp [delimPow, List.length_flatten]

private theorem delimPow_succ (w : List DelimSym) (m : ℕ) :
    delimPow w (m + 1) = w ++ delimPow w m := by
  simp [delimPow, List.replicate_succ]

private theorem replStar_delimPow {k : ℕ} {z w : List DelimSym} (hw : w ∈ replStar k z) (m : ℕ) :
    delimPow w m ∈ replStar k z := by
  induction m with
  | zero => exact replStar_nil k z
  | succ m ih =>
    rw [delimPow_succ]
    exact replStar_append hw ih

/-- If `f` maps a finite set `P` bijectively to itself, then `f^[N!]` is the identity on `P`
whenever `P.card ≤ N`. -/
private theorem iterate_factorial_eq_self {α : Type*} {P : Finset α} {N : ℕ}
    (hcard : P.card ≤ N) {f : α → α} (hmaps : ∀ x ∈ P, f x ∈ P) (hinj : Set.InjOn f P)
    {x : α} (hx : x ∈ P) :
    f^[Nat.factorial N] x = x := by
  classical
  let g : P → P := fun p ↦ ⟨f p.1, hmaps p.1 p.2⟩
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ h
    apply Subtype.ext
    exact hinj p₁.2 p₂.2 (congrArg Subtype.val h)
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  let σ : Equiv.Perm P := Equiv.ofBijective g hg_bij
  have hpow_g : ∀ m : ℕ, ∀ p : P, ((σ ^ m) p).1 = f^[m] p.1 := by
    intro m
    induction m with
    | zero => intro p; rfl
    | succ m ih =>
      intro p
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      change f (((σ ^ m) p).1) = _
      rw [ih p]
  have hord : σ ^ Nat.factorial P.card = 1 := by
    have hcard_perm : Fintype.card (Equiv.Perm P) = Nat.factorial P.card := by
      rw [Fintype.card_perm, Fintype.card_coe]
    rw [← hcard_perm]
    exact pow_card_eq_one
  have hdvd : Nat.factorial P.card ∣ Nat.factorial N := Nat.factorial_dvd_factorial hcard
  rcases hdvd with ⟨q, hq⟩
  have hpow_one : σ ^ Nat.factorial N = 1 := by
    rw [hq, pow_mul, hord, one_pow]
  have hval := hpow_g (Nat.factorial N) ⟨x, hx⟩
  rw [hpow_one, Equiv.Perm.one_apply] at hval
  exact hval.symm

private theorem evalTable_delimPow_eq_iterate {N : ℕ} (D : TransTable N) (w : List DelimSym)
    (m : ℕ) (q : Fin N) :
    evalTable D q (delimPow w m) = (fun s ↦ evalTable D s w)^[m] q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [delimPow_succ, evalTable_append, ih, Function.iterate_succ_apply]

/-- **Lemma** (`lem:delimiter-pair`, `main.tex:782-793`): for every `N ≥ 2`, there exist
equal-length words `u_N, v_N ∈ Σ*` of length `≤ N ^ (15 * N)` such that `sep u_N v_N > N`,
`u_N ∈ C_k`, and `v_N ∉ C_k`. -/
theorem lem_delimiter_pair {N : ℕ} (hN : 2 ≤ N) :
    ∃ u v : List DelimSym,
      u.length = v.length ∧
      u.length ≤ N ^ (15 * N) ∧
      N < sep u v ∧
      u ∈ delimLang (delimK N) ∧
      v ∉ delimLang (delimK N) := by
  let k := delimK N
  obtain ⟨z, _, hz_good, hz_len, hz_repl⟩ := lem_replacement_word hN
  obtain ⟨w, hw_star, hw_head, hw_len, hw_stab⟩ := lem_stable_suffix (N := N) z
  let g : List DelimSym := (.atSym :: List.replicate z.length .one) ++ w
  let b : List DelimSym := (.atSym :: z) ++ w
  have hg_star : g ∈ replStar k z :=
    replStar_append (replBlockSet_subset_replStar (at_replicate_one_mem_replBlockSet k z)) hw_star
  have hgb_len : g.length = b.length := by
    simp [g, b]
  let u : List DelimSym := w ++ delimPow g (Nat.factorial N)
  let v : List DelimSym := w ++ delimPow b (Nat.factorial N)
  have huv_len : u.length = v.length := by
    simp [u, v, delimPow_length, hgb_len]
  -- Both `u` and `v` induce the same transition from every state on every `D ∈ 𝒟_N`.
  have hsame_action : ∀ (D : TransTable N) (q : Fin N), evalTable D q u = evalTable D q v := by
    intro D q
    let P : Finset (Fin N) := imageTable D Finset.univ w
    have hP_card : P.card ≤ N := by
      have := Finset.card_le_univ P
      simpa using this
    have hg_maps : ∀ p ∈ P, evalTable D p g ∈ P := by
      intro p _
      change evalTable D p ((.atSym :: List.replicate z.length .one) ++ w) ∈
        imageTable D Finset.univ w
      rw [evalTable_append]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hb_maps : ∀ p ∈ P, evalTable D p b ∈ P := by
      intro p _
      change evalTable D p ((.atSym :: z) ++ w) ∈ imageTable D Finset.univ w
      rw [evalTable_append]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hg_inj : Set.InjOn (fun p ↦ evalTable D p g) P := by
      rw [← Finset.card_image_iff]
      have hcard_eq : (P.image (fun p ↦ evalTable D p g)).card = P.card := by
        change (imageTable D (imageTable D Finset.univ w) g).card =
          (imageTable D Finset.univ w).card
        rw [← imageTable_append]
        exact (hw_stab D g hg_star).symm
      exact hcard_eq
    have hb_inj : Set.InjOn (fun p ↦ evalTable D p b) P := by
      intro p₁ hp₁ p₂ hp₂ heq
      by_contra hne
      obtain ⟨h, hh_compl, hh_len, hp₁_eq, hp₂_eq⟩ :=
        hz_repl D (D p₁ .atSym) (D p₂ .atSym)
      let hw_word : List DelimSym := (.atSym :: h) ++ w
      have hhw_star : hw_word ∈ replStar k z :=
        replStar_append (replBlockSet_subset_replStar ⟨h, hh_compl, hh_len, rfl⟩) hw_star
      have hhw_inj : Set.InjOn (fun p ↦ evalTable D p hw_word) P := by
        rw [← Finset.card_image_iff]
        change (imageTable D (imageTable D Finset.univ w) hw_word).card =
          (imageTable D Finset.univ w).card
        rw [← imageTable_append]
        exact (hw_stab D hw_word hhw_star).symm
      have heq₁ : evalTable D p₁ b = evalTable D p₁ hw_word := by
        simp only [b, hw_word, List.cons_append, evalTable_cons, evalTable_append, hp₁_eq]
      have heq₂ : evalTable D p₂ b = evalTable D p₂ hw_word := by
        simp only [b, hw_word, List.cons_append, evalTable_cons, evalTable_append, hp₂_eq]
      exact hne (hhw_inj hp₁ hp₂ (heq₁.symm.trans (heq.trans heq₂)))
    have hqw : evalTable D q w ∈ P :=
      Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
    have hu_eq : evalTable D q u = evalTable D q w := by
      dsimp only [u]
      rw [evalTable_append, evalTable_delimPow_eq_iterate]
      exact iterate_factorial_eq_self hP_card hg_maps hg_inj hqw
    have hv_eq : evalTable D q v = evalTable D q w := by
      dsimp only [v]
      rw [evalTable_append, evalTable_delimPow_eq_iterate]
      exact iterate_factorial_eq_self hP_card hb_maps hb_inj hqw
    exact hu_eq.trans hv_eq.symm
  have hu_mem : u ∈ delimLang k :=
    replStar_subset_delimLang (replStar_append hw_star (replStar_delimPow hg_star _))
  have hv_not_mem : v ∉ delimLang k := by
    intro hmem
    have hfact_pos : 1 ≤ Nat.factorial N := Nat.factorial_pos N
    cases hw_cases : w with
    | nil => simp [hw_cases] at hw_head
    | cons a w' =>
      have ha_at : a = .atSym := by simpa [hw_cases] using hw_head
      subst ha_at
      have hpow_split : delimPow b (Nat.factorial N) = b ++ delimPow b (Nat.factorial N - 1) := by
        have h1 : Nat.factorial N = (Nat.factorial N - 1) + 1 := by omega
        conv_lhs => rw [h1, delimPow_succ]
      have hv_eq :
          v = w ++ [.atSym] ++ z ++ [.atSym] ++ (w' ++ delimPow b (Nat.factorial N - 1)) := by
        have hb_eq : b = (.atSym :: z) ++ (.atSym :: w') := by
          dsimp only [b]; rw [hw_cases]
        calc v = w ++ delimPow b (Nat.factorial N) := rfl
          _ = w ++ (b ++ delimPow b (Nat.factorial N - 1)) := by rw [hpow_split]
          _ = w ++ (((.atSym :: z) ++ (.atSym :: w')) ++ delimPow b (Nat.factorial N - 1)) :=
              congrArg (w ++ ·) (congrArg (· ++ delimPow b (Nat.factorial N - 1)) hb_eq)
          _ = w ++ [.atSym] ++ z ++ [.atSym] ++ (w' ++ delimPow b (Nat.factorial N - 1)) := by
              simp [List.append_assoc]
      rw [hv_eq] at hmem
      have hz_noat : DelimSym.atSym ∉ z := mem_gammaLang_iff.mp (goodLang_mem_gammaLang hz_good)
      have hz_compl := at_subword_mem_goodLangCompl_of_mem_delimLang hz_noat hmem
      exact (mem_goodLangCompl_iff.mp hz_compl).2 hz_good
  have huv_ne : u ≠ v := fun heq ↦ hv_not_mem (heq ▸ hu_mem)
  -- No DFA with at most `N` states separates `u` and `v`.
  have hsep_gt : N < sep u v := by
    apply lt_sep_of_forall_not_separates huv_ne
    intro m hm M hM
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Fin.elim0 M.start
    · let D : TransTable N := fun s sym ↦
        if h : s.val < m then Fin.castLE hm (M.step ⟨s.val, h⟩ sym) else s
      have heval_cast : ∀ (s : Fin m) (t : List DelimSym),
          evalTable D (Fin.castLE hm s) t = Fin.castLE hm (M.evalFrom s t) := by
        intro s t
        induction t generalizing s with
        | nil => rfl
        | cons sym t ih =>
          rw [evalTable_cons, DFA.evalFrom_cons]
          have hstep : D (Fin.castLE hm s) sym = Fin.castLE hm (M.step s sym) := by
            dsimp only [D]
            simp [s.isLt]
          rw [hstep, ih]
      have hcast_eq : Fin.castLE hm (M.eval u) = Fin.castLE hm (M.eval v) := by
        calc Fin.castLE hm (M.eval u)
            = evalTable D (Fin.castLE hm M.start) u := (heval_cast M.start u).symm
          _ = evalTable D (Fin.castLE hm M.start) v := hsame_action D (Fin.castLE hm M.start)
          _ = Fin.castLE hm (M.eval v) := heval_cast M.start v
      have heval_eq : M.eval u = M.eval v := Fin.castLE_injective hm hcast_eq
      exact (dfaSeparates_iff.mp hM) (by simp [DFA.mem_accepts, heval_eq])
  -- Elementary length bound `u.length ≤ N ^ (15 * N)`.
  have hu_len : u.length ≤ N ^ (15 * N) := by
    have hk_le : k ≤ 2 * N := delimK_le_two_mul hN
    have h4_le : 4 ≤ N ^ 2 := by nlinarith
    have hz_bound : z.length ≤ N ^ (4 * N + 5) := by
      calc z.length ≤ 2 * k * N ^ (4 * N + 2) := hz_len
        _ ≤ 2 * (2 * N) * N ^ (4 * N + 2) := by
            gcongr
        _ = 4 * N ^ (4 * N + 3) := by ring
        _ ≤ N ^ 2 * N ^ (4 * N + 3) := Nat.mul_le_mul_right _ h4_le
        _ = N ^ (4 * N + 5) := by rw [← pow_add]; congr 1; omega
    have hz1_bound : z.length + 1 ≤ N ^ (4 * N + 6) := by
      have hpos : 1 ≤ N ^ (4 * N + 5) := Nat.one_le_pow _ _ (by omega)
      calc z.length + 1 ≤ N ^ (4 * N + 5) + N ^ (4 * N + 5) := by omega
        _ = 2 * N ^ (4 * N + 5) := by ring
        _ ≤ N * N ^ (4 * N + 5) := Nat.mul_le_mul_right _ hN
        _ = N ^ (4 * N + 6) := by rw [← pow_succ']
    have h2N_le : 2 ^ N ≤ N ^ N := Nat.pow_le_pow_left hN N
    have hpref_bound : 1 + 2 ^ N * N ^ (4 * N) ≤ N ^ (5 * N + 1) := by
      have hpos : 1 ≤ N ^ (5 * N) := Nat.one_le_pow _ _ (by omega)
      calc 1 + 2 ^ N * N ^ (4 * N)
          ≤ 1 + N ^ N * N ^ (4 * N) := by gcongr
        _ = 1 + N ^ (5 * N) := by rw [← pow_add]; congr 2; omega
        _ ≤ N ^ (5 * N) + N ^ (5 * N) := by omega
        _ = 2 * N ^ (5 * N) := by ring
        _ ≤ N * N ^ (5 * N) := Nat.mul_le_mul_right _ hN
        _ = N ^ (5 * N + 1) := by rw [← pow_succ']
    have hw_bound : w.length ≤ N ^ (9 * N + 7) := by
      calc w.length ≤ (1 + 2 ^ N * N ^ (4 * N)) * (z.length + 1) := hw_len
        _ ≤ N ^ (5 * N + 1) * N ^ (4 * N + 6) := Nat.mul_le_mul hpref_bound hz1_bound
        _ = N ^ (9 * N + 7) := by rw [← pow_add]; congr 1; omega
    have hg_bound : g.length ≤ N ^ (9 * N + 8) := by
      have hglen : g.length = (z.length + 1) + w.length := by
        simp [g]; omega
      have h1 : z.length + 1 ≤ N ^ (9 * N + 7) :=
        le_trans hz1_bound (Nat.pow_le_pow_right (by omega) (by omega))
      calc g.length = (z.length + 1) + w.length := hglen
        _ ≤ N ^ (9 * N + 7) + N ^ (9 * N + 7) := Nat.add_le_add h1 hw_bound
        _ = 2 * N ^ (9 * N + 7) := by ring
        _ ≤ N * N ^ (9 * N + 7) := Nat.mul_le_mul_right _ hN
        _ = N ^ (9 * N + 8) := by rw [← pow_succ']
    have hfact_le : Nat.factorial N ≤ N ^ N := Nat.factorial_le_pow N
    calc u.length = w.length + Nat.factorial N * g.length := by
          simp [u, delimPow_length]
      _ ≤ N ^ (9 * N + 7) + N ^ N * N ^ (9 * N + 8) := by
          gcongr
      _ = N ^ (9 * N + 7) + N ^ (10 * N + 8) := by
          rw [← pow_add]; congr 2; omega
      _ ≤ N ^ (10 * N + 8) + N ^ (10 * N + 8) :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by omega)) _
      _ = 2 * N ^ (10 * N + 8) := by ring
      _ ≤ N * N ^ (10 * N + 8) := Nat.mul_le_mul_right _ hN
      _ = N ^ (10 * N + 9) := by rw [← pow_succ']
      _ ≤ N ^ (15 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨u, v, huv_len, hu_len, hsep_gt, hu_mem, hv_not_mem⟩

/-! ### Lemma (`lem:palindromic-code`, `main.tex:877-930`): Reduction to binary words -/

/-- Palindromic 3-bit binary code `γ` (`main.tex:896-900`). -/
def palindromicSymCode : DelimSym → List Bool
  | .atSym => [false, false, false]
  | .one => [false, true, false]
  | .two => [true, false, true]
  | .hash => [true, true, true]

/-- Extension of `γ` to words over `Σ` by concatenation. -/
def palindromicEncode (w : List DelimSym) : List Bool :=
  (w.map palindromicSymCode).flatten

private theorem palindromicSymCode_length (a : DelimSym) : (palindromicSymCode a).length = 3 := by
  cases a <;> rfl

private theorem palindromicSymCode_reverse (a : DelimSym) :
    (palindromicSymCode a).reverse = palindromicSymCode a := by
  cases a <;> rfl

private theorem palindromicSymCode_injective : Function.Injective palindromicSymCode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim (by cases h)

theorem palindromicEncode_length (w : List DelimSym) :
    (palindromicEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [palindromicEncode, List.map_cons, List.flatten_cons, List.length_append,
      palindromicSymCode_length, List.length_cons, Nat.mul_succ] at ih ⊢
    omega

theorem palindromicEncode_reverse (w : List DelimSym) :
    (palindromicEncode w).reverse = palindromicEncode w.reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [palindromicEncode, List.map_cons, List.flatten_cons, List.reverse_append,
      List.reverse_cons, List.map_append, List.flatten_append, List.map_nil, List.flatten_nil,
      List.append_nil, palindromicSymCode_reverse] at ih ⊢
    rw [ih]

theorem palindromicEncode_injective : Function.Injective palindromicEncode := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b w₂' =>
      have := congrArg List.length h
      rw [palindromicEncode_length, palindromicEncode_length] at this
      simp at this
  | cons a w₁' ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      have := congrArg List.length h
      rw [palindromicEncode_length, palindromicEncode_length] at this
      simp at this
    | cons b w₂' =>
      simp only [palindromicEncode, List.map_cons, List.flatten_cons] at h
      have htake := congrArg (List.take 3) h
      rw [List.take_left' (palindromicSymCode_length a),
        List.take_left' (palindromicSymCode_length b)] at htake
      have hab : a = b := palindromicSymCode_injective htake
      subst hab
      have htail : palindromicEncode w₁' = palindromicEncode w₂' := List.append_cancel_left h
      rw [ih htail]

/-- 3-bit block decoding buffer (`1 + 2 + 4 = 7` states). -/
private inductive BlockBuf : Type
  | b0
  | b1 (x : Bool)
  | b2 (x y : Bool)
  deriving DecidableEq

private def blockBufEquiv : BlockBuf ≃ Fin 7 where
  toFun
    | .b0 => 0
    | .b1 false => 1
    | .b1 true => 2
    | .b2 false false => 3
    | .b2 false true => 4
    | .b2 true false => 5
    | .b2 true true => 6
  invFun
    | ⟨0, _⟩ => .b0
    | ⟨1, _⟩ => .b1 false
    | ⟨2, _⟩ => .b1 true
    | ⟨3, _⟩ => .b2 false false
    | ⟨4, _⟩ => .b2 false true
    | ⟨5, _⟩ => .b2 true false
    | ⟨6, _⟩ => .b2 true true
  left_inv b := by
    cases b with
    | b0 => rfl
    | b1 x => cases x <;> rfl
    | b2 x y => cases x <;> cases y <;> rfl
  right_inv x := by fin_cases x <;> rfl

private instance instFintypeBlockBuf : Fintype BlockBuf :=
  Fintype.ofEquiv (Fin 7) blockBufEquiv.symm

private theorem card_blockBuf : Fintype.card BlockBuf = 7 := by
  rw [Fintype.card_congr blockBufEquiv, Fintype.card_fin]

private def decodeBlockDFA {σ : Type*} (D : DFA DelimSym σ) : DFA Bool (Option (σ × BlockBuf)) where
  step s bit :=
    match s with
    | none => none
    | some (p, .b0) => some (p, .b1 bit)
    | some (p, .b1 x) => some (p, .b2 x bit)
    | some (p, .b2 false false) => if bit = false then some (D.step p .atSym, .b0) else none
    | some (p, .b2 false true) => if bit = false then some (D.step p .one, .b0) else none
    | some (p, .b2 true false) => if bit = true then some (D.step p .two, .b0) else none
    | some (p, .b2 true true) => if bit = true then some (D.step p .hash, .b0) else none
  start := some (D.start, .b0)
  accept := {s | ∃ p ∈ D.accept, s = some (p, .b0)}

private theorem decodeBlockDFA_evalFrom {σ : Type*} (D : DFA DelimSym σ) (p : σ)
    (t : List DelimSym) :
    (decodeBlockDFA D).evalFrom (some (p, .b0)) (palindromicEncode t) =
      some (D.evalFrom p t, .b0) := by
  induction t generalizing p with
  | nil => rfl
  | cons a t ih =>
    simp only [palindromicEncode, List.map_cons, List.flatten_cons, DFA.evalFrom_of_append,
      DFA.evalFrom_cons]
    have hstep : (decodeBlockDFA D).evalFrom (some (p, .b0)) (palindromicSymCode a) =
        some (D.step p a, .b0) := by
      cases a <;> rfl
    rw [hstep]
    exact ih (D.step p a)

/-- **Lemma** (`lem:palindromic-code`, `main.tex:877-890`): for every pair of distinct words
`r, s ∈ Σ*`, the palindromic binary encodings `r' = γ(r)` and `s' = γ(s)` have lengths
`3 * |r|` and `3 * |s|` and satisfy `sep r s ≤ sep r' s'` and
`sep r'^R s'^R ≤ 7 * sep r^R s^R + 1` (hence `O(sep r^R s^R)`). -/
theorem lem_palindromic_code {r s : List DelimSym} (hne : r ≠ s) :
    ∃ r' s' : List Bool,
      r'.length = 3 * r.length ∧
      s'.length = 3 * s.length ∧
      r' ≠ s' ∧
      sep r s ≤ sep r' s' ∧
      sep r'.reverse s'.reverse ≤ 7 * sep r.reverse s.reverse + 1 := by
  let r' := palindromicEncode r
  let s' := palindromicEncode s
  have hne' : r' ≠ s' := fun h ↦ hne (palindromicEncode_injective h)
  have hlow : sep r s ≤ sep r' s' := by
    obtain ⟨E, hE⟩ := exists_dfa_separating hne'
    let E' : DFA DelimSym (Fin (sep r' s')) :=
      { step := fun q a ↦ E.evalFrom q (palindromicSymCode a)
        start := E.start
        accept := E.accept }
    have heval : ∀ (q : Fin (sep r' s')) (t : List DelimSym),
        E'.evalFrom q t = E.evalFrom q (palindromicEncode t) := by
      intro q t
      induction t generalizing q with
      | nil => rfl
      | cons a t ih =>
        simp only [palindromicEncode, List.map_cons, List.flatten_cons, DFA.evalFrom_cons,
          DFA.evalFrom_of_append]
        exact ih _
    have hsep : DFASeparates E' r s := by
      rw [dfaSeparates_iff]
      simp only [DFA.mem_accepts, DFA.eval, heval]
      exact dfaSeparates_iff.mp hE
    simpa using sep_le_card hsep
  have hrev_ne : r.reverse ≠ s.reverse := fun h ↦ hne (List.reverse_injective h)
  have hup : sep r'.reverse s'.reverse ≤ 7 * sep r.reverse s.reverse + 1 := by
    obtain ⟨D, hD⟩ := exists_dfa_separating hrev_ne
    let M := decodeBlockDFA D
    have hmem : ∀ t : List DelimSym, palindromicEncode t ∈ M.accepts ↔ t ∈ D.accepts := by
      intro t
      rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval]
      change (decodeBlockDFA D).evalFrom (some (D.start, .b0)) (palindromicEncode t) ∈
        {x | ∃ p ∈ D.accept, x = some (p, .b0)} ↔ D.evalFrom D.start t ∈ D.accept
      rw [decodeBlockDFA_evalFrom]
      simp
    have hsep : DFASeparates M r'.reverse s'.reverse := by
      rw [dfaSeparates_iff]
      simp only [r', s', palindromicEncode_reverse, hmem]
      exact dfaSeparates_iff.mp hD
    have hcard := sep_le_card hsep
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, card_blockBuf] at hcard
    omega
  exact ⟨r', s', palindromicEncode_length r, palindromicEncode_length s, hne', hlow, hup⟩

/-! ### Lemma (`lem:exact-length-padding`, `main.tex:932-944`): Padding to every target length -/

/-- **Lemma** (`lem:exact-length-padding`, `main.tex:932-944`): for distinct equal-length binary
words `x, y` and every `L ≥ x.length`, there exist distinct binary words `X, Y` of length `L` with
`sep x y ≤ sep X Y` and `sep X^R Y^R ≤ sep x^R y^R + 1`. -/
theorem lem_exact_length_padding {x y : List Bool} (hlen : x.length = y.length) (hne : x ≠ y)
    {L : ℕ} (hL : x.length ≤ L) :
    ∃ X Y : List Bool,
      X.length = L ∧
      Y.length = L ∧
      X ≠ Y ∧
      sep x y ≤ sep X Y ∧
      sep X.reverse Y.reverse ≤ sep x.reverse y.reverse + 1 := by
  let d := L - x.length
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hLx : x.length = L := by omega
    exact ⟨x, y, hLx, hlen.symm.trans hLx, hne, le_refl _, Nat.le_succ _⟩
  · let suf : List Bool := true :: List.replicate (d - 1) false
    let X := x ++ suf
    let Y := y ++ suf
    have hXlen : X.length = L := by
      simp only [X, suf, List.length_append, List.length_cons, List.length_replicate]
      omega
    have hYlen : Y.length = L := by
      simp only [Y, suf, List.length_append, List.length_cons, List.length_replicate]
      omega
    have hXY_ne : X ≠ Y := fun h ↦ hne ((List.append_left_inj suf).mp h)
    have hlow : sep x y ≤ sep X Y := sep_le_append_right hne
    have hrev_ne : x.reverse ≠ y.reverse := fun h ↦ hne (List.reverse_injective h)
    have hup : sep X.reverse Y.reverse ≤ sep x.reverse y.reverse + 1 := by
      obtain ⟨D, hD⟩ := exists_dfa_separating hrev_ne
      let D' : DFA Bool (Option (Fin (sep x.reverse y.reverse))) :=
        { step := fun s bit ↦
            match s with
            | none => if bit = true then some D.start else none
            | some q => some (D.step q bit)
          start := none
          accept := {s | ∃ q ∈ D.accept, s = some q} }
      have hzeros : ∀ m : ℕ, D'.evalFrom none (List.replicate m false) = none := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [List.replicate_succ, DFA.evalFrom_cons]
          exact ih
      have hsome : ∀ (q : Fin (sep x.reverse y.reverse)) (t : List Bool),
          D'.evalFrom (some q) t = some (D.evalFrom q t) := by
        intro q t
        induction t generalizing q with
        | nil => rfl
        | cons bit t ih =>
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
          exact ih (D.step q bit)
      have heval_pad : ∀ t : List Bool,
          D'.eval (t ++ suf).reverse = some (D.eval t.reverse) := by
        intro t
        have hrev : (t ++ suf).reverse = List.replicate (d - 1) false ++ [true] ++ t.reverse := by
          simp [suf, List.reverse_append, List.append_assoc]
        rw [hrev, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
        change D'.evalFrom (D'.evalFrom (D'.evalFrom none (List.replicate (d - 1) false)) [true])
          t.reverse = some (D.eval t.reverse)
        rw [hzeros, DFA.evalFrom_singleton]
        change D'.evalFrom (some D.start) t.reverse = some (D.eval t.reverse)
        exact hsome D.start t.reverse
      have hsep : DFASeparates D' X.reverse Y.reverse := by
        rw [dfaSeparates_iff]
        simp only [DFA.mem_accepts, X, Y, heval_pad]
        have hiff : ∀ t : List Bool,
            some (D.eval t.reverse) ∈ D'.accept ↔ t.reverse ∈ D.accepts := by
          intro t
          simp [D', DFA.mem_accepts]
        rw [hiff, hiff]
        exact dfaSeparates_iff.mp hD
      have hcard := sep_le_card hsep
      simpa [Fintype.card_option] using hcard
    exact ⟨X, Y, hXlen, hYlen, hXY_ne, hlow, hup⟩

/-! ### Theorem (`thm:reversal-gap`, `main.tex:454-465`) and Section 4.2 consequences -/

/-- **Theorem** (`thm:reversal-gap`, `main.tex:454-465`): there exist absolute constants
`c₀ > 0` and `C > 0` such that for every `N ≥ 2` and every `L ≥ N ^ (c₀ * N)`, there exist
distinct binary words `x, y` of length `L` with `sep x y > N` and
`sep x.reverse y.reverse ≤ C * Real.logb 2 N`. -/
theorem thm_reversal_gap :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (N L : ℕ), 2 ≤ N → (N : ℝ) ^ (c₀ * (N : ℝ)) ≤ (L : ℝ) →
        ∃ x y : List Bool,
          x.length = L ∧
          y.length = L ∧
          x ≠ y ∧
          N < sep x y ∧
          (sep x.reverse y.reverse : ℝ) ≤ C * Real.logb 2 N := by
  refine ⟨16, by norm_num, 52, by norm_num, fun N L hN hL ↦ ?_⟩
  obtain ⟨u, v, huv_len, hu_len, hsep_uv, hu_mem, hv_not⟩ := lem_delimiter_pair hN
  have huv_ne : u ≠ v := fun h ↦ hv_not (h ▸ hu_mem)
  have hk_ge1 : 1 ≤ delimK N := by
    have := delimK_gt_sq N
    unfold delimK
    omega
  obtain ⟨σ, hfin, M, hM_card, hM_acc⟩ := lem_delimiter_automata (delimK N) hk_ge1
  have hsep_rev_uv : sep u.reverse v.reverse ≤ delimK N + 4 := by
    have hsepM : DFASeparates M u.reverse v.reverse := by
      rw [dfaSeparates_iff, hM_acc]
      change (u.reverse.reverse ∈ delimLang (delimK N)) ≠
        (v.reverse.reverse ∈ delimLang (delimK N))
      rw [List.reverse_reverse, List.reverse_reverse]
      intro h
      exact hv_not (h.mp hu_mem)
    have hle := sep_le_card hsepM
    omega
  obtain ⟨x₀, y₀, hx₀_len, hy₀_len, hxy₀_ne, hlow₀, hup₀⟩ := lem_palindromic_code huv_ne
  have hx₀_le_L : x₀.length ≤ L := by
    have h3_le : 3 ≤ N ^ 2 := by nlinarith
    have hpow_nat : x₀.length ≤ N ^ (16 * N) := by
      calc x₀.length = 3 * u.length := hx₀_len
        _ ≤ 3 * N ^ (15 * N) := Nat.mul_le_mul_left 3 hu_len
        _ ≤ N ^ 2 * N ^ (15 * N) := Nat.mul_le_mul_right _ h3_le
        _ = N ^ (15 * N + 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ N ^ (16 * N) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_r : ((N ^ (16 * N) : ℕ) : ℝ) ≤ (L : ℝ) := by
      have heq : ((N ^ (16 * N) : ℕ) : ℝ) = (N : ℝ) ^ ((16 : ℝ) * (N : ℝ)) := by
        rw [show ((16 : ℝ) * (N : ℝ)) = ((16 * N : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, Nat.cast_pow]
      rw [heq]
      exact hL
    have hL_ge : N ^ (16 * N) ≤ L := by exact_mod_cast hpow_r
    exact le_trans hpow_nat hL_ge
  have hlen₀ : x₀.length = y₀.length := by rw [hx₀_len, hy₀_len, huv_len]
  obtain ⟨x, y, hxL, hyL, hxy_ne, hlow, hup⟩ := lem_exact_length_padding hlen₀ hxy₀_ne hx₀_le_L
  have hsep_fwd : N < sep x y := lt_of_lt_of_le hsep_uv (le_trans hlow₀ hlow)
  have hsep_rev_nat : sep x.reverse y.reverse ≤ 7 * delimK N + 30 := by
    omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 N := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 N :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hN)
  have hk_log : (delimK N : ℝ) ≤ 3 * Real.logb 2 N := delimK_le_three_logb hN
  have hsep_rev_r : (sep x.reverse y.reverse : ℝ) ≤ 52 * Real.logb 2 N := by
    have h1 : (sep x.reverse y.reverse : ℝ) ≤ 7 * (delimK N : ℝ) + 30 := by
      exact_mod_cast hsep_rev_nat
    linarith
  exact ⟨x, y, hxL, hyL, hxy_ne, hsep_fwd, hsep_rev_r⟩

end Papers.arxiv_2608_30928

end

