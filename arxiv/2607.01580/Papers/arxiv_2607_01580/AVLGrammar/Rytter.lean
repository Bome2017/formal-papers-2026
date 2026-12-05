module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Kaneda, Hiroki Arimura, Shunsuke
   Inenaga, "Fully Persistent Dynamic LCE via AVL Trees and AVL Grammars", arXiv:2607.01580,
   https://arxiv.org/abs/2607.01580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01580.AVLGrammar.Core
public import CslibFrontier.Algorithms.Lean.LempelZiv.LZ77

/-!
# Rytter's LZ77-to-AVL-Grammar Construction (`thm:rytter`, Section 2.4)

This module proves **Theorem 1 (`thm:rytter`, `main.tex:231-233`)** unconditionally under standard
Lean axioms, directly reusing `Cslib.Algorithms.Lean.LempelZiv.LZ77` (`IsHistory`, `parse`,
`complexity`, `encodeAux`, `decode`, `decodeStep`, `copyStep`):

Given any valid LZ77 factorization `ws` of a string `s` of length `n` with `z = ws.length` factors,
we construct an enhanced AVL grammar deriving `s` of total size `O(z log n)` (`≤ 109 * z * log1 n`).
Each LZ77 factor—including self-overlapping periodic copies (`len > d`)—is materialized in
`O(log n)` new grammar symbols via `grammarSplit`, repeated squaring with height-telescoping
concatenation (`grammarRepeat`), terminal allocation, and `grammarConcatOpt`.

## Main definitions

* `Papers.arxiv_2607_01580.GrammarPool.grammarRepeat`
* `Papers.arxiv_2607_01580.GrammarPool.rytterStep`,
  `Papers.arxiv_2607_01580.GrammarPool.rytterBuildFromCode`,
  `Papers.arxiv_2607_01580.GrammarPool.rytterBuild`

## Main results

* `Papers.arxiv_2607_01580.theorem_rytter`
* `Papers.arxiv_2607_01580.theorem_rytter_parse`
-/

public section

namespace Papers.arxiv_2607_01580

open Cslib.Algorithms.Lean.LempelZiv

/-! ### Periodic String Repetition and `LZ77.copyStep` Characterization -/

/-- `q`-fold repetition of a string `w`. -/
def repeatStr {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | q + 1 => repeatStr w q ++ w

private theorem repeatStr_length {α : Type*} (w : List α) :
    ∀ q, (repeatStr w q).length = q * w.length
  | 0 => by simp [repeatStr]
  | q + 1 => by
    simp only [repeatStr, List.length_append, repeatStr_length w q, Nat.add_mul, Nat.one_mul]

private theorem repeatStr_add {α : Type*} (w : List α) (q1 : ℕ) :
    ∀ q2, repeatStr w (q1 + q2) = repeatStr w q1 ++ repeatStr w q2
  | 0 => by simp [repeatStr]
  | q2 + 1 => by
    rw [← Nat.add_assoc, repeatStr, repeatStr, repeatStr_add w q1 q2, List.append_assoc]

private theorem repeatStr_two_mul {α : Type*} (w : List α) :
    ∀ q, repeatStr w (2 * q) = repeatStr (w ++ w) q
  | 0 => rfl
  | q + 1 => by
    rw [Nat.mul_add, Nat.mul_one, repeatStr_add, repeatStr_two_mul w q, repeatStr]
    simp [repeatStr]

private theorem repeatStr_getElem {α : Type*} (w : List α) (hw : 0 < w.length) :
    ∀ (q k : ℕ) (hk : k < (repeatStr w q).length),
      (repeatStr w q)[k]'hk = w[k % w.length]'(Nat.mod_lt k hw)
  | 0, k, hk => by simp [repeatStr] at hk
  | q + 1, k, hk => by
    have hlen : (repeatStr w q).length = q * w.length := repeatStr_length w q
    simp only [repeatStr]
    by_cases hlt : k < (repeatStr w q).length
    · rw [List.getElem_append_left hlt]
      exact repeatStr_getElem w hw q k hlt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hsub_lt : k - (repeatStr w q).length < w.length := by
        simp only [repeatStr, List.length_append] at hk; omega
      have hmod : k % w.length = k - (repeatStr w q).length := by
        have hdecomp : k = (k - q * w.length) + q * w.length := by omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), hlen]
      congr 1
      omega

/-- Exact periodic formula for `len` iterations of `LZ77.copyStep d` from valid distance
`0 < d ≤ h.length`: it appends `repeatStr w (len / d) ++ w.take (len % d)` where
`w = h.drop (h.length - d)`. -/
private theorem iterate_copyStep_eq_repeatStr {α : Type*} {d : ℕ} (hd : 0 < d) (h : List α)
    (hh : d ≤ h.length) :
    ∀ len : ℕ,
      let w := h.drop (h.length - d)
      (LZ77.copyStep d)^[len] h = h ++ repeatStr w (len / d) ++ w.take (len % d)
  | 0 => by simp [repeatStr]
  | len + 1 => by
    dsimp only
    set w := h.drop (h.length - d) with hw_def
    have hwlen : w.length = d := by rw [hw_def, List.length_drop]; omega
    have hwpos : 0 < w.length := by omega
    have ih := iterate_copyStep_eq_repeatStr hd h hh len
    dsimp only at ih
    rw [Function.iterate_succ_apply', ih, LZ77.copyStep]
    set pref := h ++ repeatStr w (len / d) ++ w.take (len % d)
    have hpref_len : pref.length = h.length + len := by
      simp only [pref, List.length_append, repeatStr_length, List.length_take, hwlen]
      have hmod_le : len % d ≤ d := Nat.le_of_lt (Nat.mod_lt len hd)
      have hdiv := Nat.div_add_mod len d
      rw [Nat.mul_comm] at hdiv
      omega
    have hidx_lt : pref.length - d < pref.length := by omega
    have hchar :
        pref[pref.length - d]'hidx_lt = w[len % d]'(by rw [hwlen]; exact Nat.mod_lt len hd) := by
      have hidx_eq : pref.length - d = h.length + len - d := by omega
      by_cases hsmall : len < d
      · have hlt_h : pref.length - d < h.length := by omega
        have hlt_hr : pref.length - d < (h ++ repeatStr w (len / d)).length := by
          simp only [List.length_append]; omega
        simp only [pref]
        rw [List.getElem_append_left hlt_hr, List.getElem_append_left hlt_h]
        have hmod : len % d = len := Nat.mod_eq_of_lt hsmall
        have hdrop_get : w[len % d]'(by rw [hwlen]; exact Nat.mod_lt len hd) =
            h[(h.length - d) + len % d]'(by omega) := by
          simp only [hw_def, List.getElem_drop]
        rw [hdrop_get]
        congr 1; omega
      · have hge : d ≤ len := Nat.le_of_not_lt hsmall
        have hge_h : h.length ≤ pref.length - d := by omega
        have hlt_hr : pref.length - d < (h ++ repeatStr w (len / d)).length := by
          simp only [List.length_append, repeatStr_length, hwlen]
          have hdiv := Nat.div_add_mod len d
          have hmod_lt := Nat.mod_lt len hd
          rw [Nat.mul_comm] at hdiv
          omega
        simp only [pref]
        rw [List.getElem_append_left hlt_hr, List.getElem_append_right hge_h,
          repeatStr_getElem w hwpos (len / d)]
        congr 1
        rw [hwlen]
        have hsub : pref.length - d - h.length = len - d := by omega
        rw [hsub]
        have hadd : (len - d) + d = len := by omega
        conv_rhs => rw [← hadd]
        rw [Nat.add_mod_right]
    rw [List.getElem?_eq_getElem hidx_lt, hchar]
    dsimp only [pref]
    simp only [List.append_assoc]
    congr 1
    by_cases hwrap : len % d + 1 < d
    · have hdiv1 : (len + 1) / d = len / d := by
        have h1 := Nat.div_add_mod len d
        have h2 : len + 1 = d * (len / d) + (len % d + 1) := by omega
        conv_lhs => rw [h2]
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hwrap, Nat.add_zero]
      have hmod1 : (len + 1) % d = len % d + 1 := by
        have h1 := Nat.div_add_mod len d
        have h2 : len + 1 = d * (len / d) + (len % d + 1) := by omega
        conv_lhs => rw [h2]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      rw [hdiv1, hmod1, List.take_succ_eq_append_getElem (by omega)]
    · have hmod_eq : len % d + 1 = d := by
        have := Nat.mod_lt len hd; omega
      have hdiv1 : (len + 1) / d = len / d + 1 := by
        have h1 := Nat.div_add_mod len d
        have h2 : len + 1 = d * (len / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_div_cancel_left _ hd]
      have hmod1 : (len + 1) % d = 0 := by
        have h1 := Nat.div_add_mod len d
        have h2 : len + 1 = d * (len / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h2, Nat.mul_mod_right]
      rw [hdiv1, hmod1, List.take_zero, List.append_nil, repeatStr]
      congr 1
      rw [← List.take_succ_eq_append_getElem (by omega), hmod_eq, ← hwlen, List.take_length]

/-! ### Repeated Squaring with Height-Telescoping Concatenation (`grammarRepeat`) -/

namespace GrammarPool

variable {α : Type*} {p : ℕ}

/-- Binary exponentiation helper for `q`-fold repetition of `powSym`, accumulating into `acc` in
strictly increasing height order so height differences telescope to `O(log q)` new symbols. -/
def grammarRepeatAux :
    GrammarPool α p → Option ℕ → ℕ → ℕ → GrammarPool α p × Option ℕ
  | G, acc, _, 0 => (G, acc)
  | G, acc, powSym, q =>
    let res1 : GrammarPool α p × Option ℕ :=
      if q % 2 = 1 then
        let c := G.grammarConcatOpt acc (some powSym)
        (c.1, c.2.1)
      else (G, acc)
    if q / 2 = 0 then res1
    else
      let sq := res1.1.allocBinary powSym powSym
      grammarRepeatAux sq.1 res1.2 sq.2 (q / 2)
termination_by _ _ _ q => q

/-- Create an AVL grammar root deriving `repeatStr (G.val sym) q` using at most
`5 * (Nat.log 2 q + 1)` new symbols. -/
def grammarRepeat (G : GrammarPool α p) (sym : ℕ) (q : ℕ) : GrammarPool α p × Option ℕ :=
  grammarRepeatAux G none sym q

private def repeatPot (G : GrammarPool α p) (powSym : ℕ) : Option ℕ → ℕ
  | none => G.symHeight powSym
  | some a => G.symHeight a

private theorem grammarRepeatAux_spec {enc : α → ZMod p} {b : ZMod p} :
    ∀ (q : ℕ) (G : GrammarPool α p) (acc : Option ℕ) (powSym : ℕ),
      0 < q → WellFormed enc b G → ValidRoot G acc → powSym < G.entries.length →
      (∀ a, acc = some a → G.symHeight a ≤ G.symHeight powSym) →
      let res := grammarRepeatAux G acc powSym q
      Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2 ∧
        res.1.valOpt res.2 = G.valOpt acc ++ repeatStr (G.val powSym) q ∧
        res.1.size + 3 * repeatPot G powSym acc ≤
          G.size + 3 * (G.symHeight powSym + Nat.log 2 q + 1) + 2 * (Nat.log 2 q + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro G acc powSym hq hwf hacc hpow hle
    have hunfold : grammarRepeatAux G acc powSym q =
        let res1 : GrammarPool α p × Option ℕ :=
          if q % 2 = 1 then
            let c := G.grammarConcatOpt acc (some powSym)
            (c.1, c.2.1)
          else (G, acc)
        if q / 2 = 0 then res1
        else
          let sq := res1.1.allocBinary powSym powSym
          grammarRepeatAux sq.1 res1.2 sq.2 (q / 2) := by
      cases q with
      | zero => omega
      | succ m =>
        conv_lhs => unfold grammarRepeatAux
        rfl
    dsimp only
    rw [hunfold]
    dsimp only
    -- Step 1: optional concatenation for the low bit `q % 2`
    set res1 : GrammarPool α p × Option ℕ :=
      if q % 2 = 1 then
        let c := G.grammarConcatOpt acc (some powSym)
        (c.1, c.2.1)
      else (G, acc) with hres1_def
    have hstep1 : Extends G res1.1 ∧ WellFormed enc b res1.1 ∧ ValidRoot res1.1 res1.2 ∧
        res1.1.valOpt res1.2 =
          G.valOpt acc ++ (if q % 2 = 1 then G.val powSym else []) ∧
        (∀ a, res1.2 = some a → res1.1.symHeight a ≤ G.symHeight powSym + 1) ∧
        res1.1.size + 3 * repeatPot G powSym acc ≤
          G.size + 3 * repeatPot res1.1 powSym res1.2 + 1 ∧
        (q % 2 = 1 → res1.1.size + 3 * repeatPot G powSym acc ≤
          G.size + 3 * (G.symHeight powSym + 1) + 1) := by
      by_cases hodd : q % 2 = 1
      · simp only [hres1_def, hodd, ↓reduceIte]
        obtain ⟨hextC, hwfC, hvC, hvalC, hhLo, hhHi, -, hszC⟩ :=
          grammarConcatOpt_height_spec hwf hacc (y := some powSym) (validRoot_some_iff.mpr hpow)
        cases acc with
        | none =>
          simp only [grammarConcatOpt_none_left, repeatPot, valOpt_none, List.nil_append,
            valOpt_some]
          refine ⟨extends_refl G, hwf, validRoot_some_iff.mpr hpow, trivial,
            (fun a ha => by cases ha; omega), by omega, fun _ => by omega⟩
        | some a =>
          have ha_le : G.symHeight a ≤ G.symHeight powSym := hle a rfl
          simp only [grammarConcatOpt_some_some, valOpt_some, optHeight_some]
            at hextC hwfC hvC hvalC hhLo hhHi hszC ⊢
          simp only [repeatPot]
          have hhHi' : (G.grammarConcat a powSym).1.symHeight (G.grammarConcat a powSym).2.1 ≤
              G.symHeight powSym + 1 := by
            omega
          refine ⟨hextC, hwfC, hvC, hvalC, (fun a' ha' => by cases ha'; exact hhHi'),
            by omega, fun _ => by omega⟩
      · simp only [hres1_def, hodd, ↓reduceIte, List.append_nil]
        refine ⟨extends_refl G, hwf, hacc, trivial, (fun a ha => by have := hle a ha; omega),
          by omega, fun h => nomatch h⟩
    obtain ⟨hext1, hwf1, hv1, hval1, hh1_le, hpot1, hpot1_odd⟩ := hstep1
    have hpow1 := Nat.lt_of_lt_of_le hpow (extends_entries_length_le hext1)
    have hhpow1 := symHeight_of_extends hext1 hpow
    by_cases hq2 : q / 2 = 0
    · simp only [hq2, ↓reduceIte]
      have hq1 : q = 1 := by omega
      subst hq1
      have hodd1 : 1 % 2 = 1 := by decide
      have hlog1 : Nat.log 2 1 = 0 := by decide
      refine ⟨hext1, hwf1, hv1, ?_, ?_⟩
      · simp only [hval1, hodd1, ↓reduceIte, repeatStr, List.nil_append]
      · have h := hpot1_odd hodd1
        rw [hlog1]
        omega
    · simp only [hq2, ↓reduceIte]
      have hq_ge2 : 2 ≤ q := by omega
      have hq'_pos : 0 < q / 2 := by omega
      have hq'_lt : q / 2 < q := by omega
      have hlog_eq : Nat.log 2 q = Nat.log 2 (q / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) hq_ge2
      obtain ⟨hextSq, hwfSq, hvSq, hszSq, hvalSq, hhSq⟩ :=
        allocBinary_spec hwf1 hpow1 hpow1 (by omega) (by omega)
      have hv1Sq := validRoot_of_extends hextSq hv1
      have hleSq : ∀ a, res1.2 = some a →
          (res1.1.allocBinary powSym powSym).1.symHeight a ≤
            (res1.1.allocBinary powSym powSym).1.symHeight
              (res1.1.allocBinary powSym powSym).2 := by
        intro a ha
        have ha1 : a < res1.1.entries.length := by
          rw [ha] at hv1; exact validRoot_some_iff.mp hv1
        rw [symHeight_of_extends hextSq ha1, hhSq, hhpow1]
        have := hh1_le a ha
        omega
      obtain ⟨hextR, hwfR, hvR, hvalR, hpotR⟩ :=
        ih (q / 2) hq'_lt (res1.1.allocBinary powSym powSym).1 res1.2
          (res1.1.allocBinary powSym powSym).2 hq'_pos hwfSq hv1Sq hvSq hleSq
      have hpot_sq : repeatPot res1.1 powSym res1.2 ≤
          repeatPot (res1.1.allocBinary powSym powSym).1
            (res1.1.allocBinary powSym powSym).2 res1.2 := by
        cases ha : res1.2 with
        | none =>
          simp only [repeatPot, hhSq, hhpow1]; omega
        | some a =>
          have ha1 : a < res1.1.entries.length := by
            rw [ha] at hv1; exact validRoot_some_iff.mp hv1
          simp only [repeatPot, symHeight_of_extends hextSq ha1]; exact le_rfl
      refine ⟨extends_trans hext1 (extends_trans hextSq hextR), hwfR, hvR, ?_, ?_⟩
      · rw [hvalR, valOpt_of_extends hwf1 hwfSq hextSq hv1, hval1, hvalSq,
          val_of_extends hwf hwf1 hext1 hpow, ← repeatStr_two_mul, List.append_assoc]
        congr 1
        by_cases hodd : q % 2 = 1
        · simp only [hodd, ↓reduceIte]
          have hq_eq : q = 1 + 2 * (q / 2) := by omega
          conv_rhs => rw [hq_eq, repeatStr_add]
          simp [repeatStr]
        · simp only [hodd, ↓reduceIte, List.nil_append]
          have hq_eq : q = 2 * (q / 2) := by omega
          conv_rhs => rw [hq_eq]
      · rw [hlog_eq]
        rw [hszSq, hhSq, hhpow1] at hpotR
        omega

theorem grammarRepeat_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {sym : ℕ} (hsym : sym < G.entries.length) (q : ℕ) :
    let res := G.grammarRepeat sym q
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2 ∧
      res.1.valOpt res.2 = repeatStr (G.val sym) q ∧
      res.1.size ≤ G.size + 5 * (Nat.log 2 q + 1) := by
  dsimp only [grammarRepeat]
  cases q with
  | zero =>
    simp only [grammarRepeatAux, repeatStr]
    exact ⟨extends_refl G, hwf, validRoot_none G, valOpt_none G, by omega⟩
  | succ m =>
    obtain ⟨hext, hwf', hv, hval, hpot⟩ :=
      grammarRepeatAux_spec (m + 1) G none sym (Nat.succ_pos m) hwf (validRoot_none G) hsym
        (fun _ h => nomatch h)
    simp only [repeatPot, valOpt_none, List.nil_append] at hval hpot
    exact ⟨hext, hwf', hv, hval, by omega⟩

/-! ### Rytter's LZ77 Factor Step and Full Construction (`thm:rytter`, `main.tex:231-233`) -/

/-- Materialize one LZ77 triple `(d, len, a)` onto prefix root `root` (representing `h`),
creating an AVL grammar root for `LZ77.decodeStep h (d, len, a)` in `O(log (|h| + len + 1))`
new symbols whenever `len = 0 ∨ (0 < d ∧ d ≤ |h|)`. -/
def rytterStep (enc : α → ZMod p) (b : ZMod p) (G : GrammarPool α p) (root : Option ℕ)
    (t : ℕ × ℕ × α) : GrammarPool α p × Option ℕ :=
  let (d, len, a) := t
  let hlen := G.optLen root
  if len = 0 ∨ d = 0 ∨ hlen < d then
    let aRes := G.allocTerminal enc b a
    let cRes := aRes.1.grammarConcatOpt root (some aRes.2)
    (cRes.1, cRes.2.1)
  else
    -- Extract period `w = h.drop (|h| - d)` via one `grammarSplit`
    let s1 := G.grammarSplit root (hlen - d)
    match s1.2.2.1 with
    | none =>
      let aRes := s1.1.allocTerminal enc b a
      let cRes := aRes.1.grammarConcatOpt root (some aRes.2)
      (cRes.1, cRes.2.1)
    | some idW =>
      -- Build `w ^ (len / d)` via height-telescoping repeated squaring
      let rep := s1.1.grammarRepeat idW (len / d)
      -- Extract remainder prefix `w.take (len % d)` via one `grammarSplit`
      let s2 := rep.1.grammarSplit (some idW) (len % d)
      -- Concatenate `w ^ (len / d) ++ w.take (len % d)`
      let c1 := s2.1.grammarConcatOpt rep.2 s2.2.1
      -- Allocate terminal `a` and append `copy ++ [a]` onto `root`
      let aRes := c1.1.allocTerminal enc b a
      let c2 := aRes.1.grammarConcatOpt c1.2.1 (some aRes.2)
      let c3 := c2.1.grammarConcatOpt root c2.2.1
      (c3.1, c3.2.1)

theorem rytterStep_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {root : Option ℕ} (hv : ValidRoot G root)
    (t : ℕ × ℕ × α) (ht : t.1 ≤ (G.valOpt root).length) :
    let res := G.rytterStep enc b root t
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2 ∧
      res.1.valOpt res.2 = LZ77.decodeStep (G.valOpt root) t ∧
      res.1.size ≤ G.size + 109 * log1 ((LZ77.decodeStep (G.valOpt root) t).length) := by
  rcases t with ⟨d, len, a⟩
  have hlen_eq := optLen_eq_valOpt_length hwf hv
  dsimp only [rytterStep]
  by_cases htriv : len = 0 ∨ d = 0 ∨ G.optLen root < d
  · simp only [htriv, ↓reduceIte]
    have hcopy_id : (LZ77.copyStep d)^[len] (G.valOpt root) = G.valOpt root := by
      rcases htriv with h0 | hd0 | hgt
      · subst h0; rfl
      · subst hd0
        have hstep0 : ∀ l : List α, LZ77.copyStep 0 l = l := by
          intro l; simp [LZ77.copyStep]
        clear * - hstep0
        induction len with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hstep0]
      · omega
    obtain ⟨hextA, hwfA, hvA, hszA, hvalA, -, hlenA⟩ := allocTerminal_spec hwf a
    have hvRootA := validRoot_of_extends hextA hv
    obtain ⟨hextC, hwfC, hvC, hvalC, -, hszC⟩ :=
      grammarConcatOpt_spec hwfA hvRootA (y := some (G.allocTerminal enc b a).2)
        (validRoot_some_iff.mpr hvA)
    have hstep_eq : LZ77.decodeStep (G.valOpt root) (d, len, a) = G.valOpt root ++ [a] := by
      simp [LZ77.decodeStep, hcopy_id]
    have hopt_sum : (G.allocTerminal enc b a).1.optLen root +
        (G.allocTerminal enc b a).1.optLen (some (G.allocTerminal enc b a).2) =
        (LZ77.decodeStep (G.valOpt root) (d, len, a)).length := by
      rw [optLen_of_extends hextA hv, optLen_some, hlenA, hlen_eq, hstep_eq, List.length_append,
        List.length_singleton]
    have hpos := one_le_log1 (LZ77.decodeStep (G.valOpt root) (d, len, a)).length
    refine ⟨extends_trans hextA hextC, hwfC, hvC, ?_, ?_⟩
    · rw [hvalC, valOpt_of_extends hwf hwfA hextA hv, valOpt_some, hvalA, hstep_eq]
    · rw [hopt_sum] at hszC; omega
  · simp only [htriv, ↓reduceIte]
    have hlen_pos : 0 < len := by omega
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ (G.valOpt root).length := by omega
    have hstep_eq : LZ77.decodeStep (G.valOpt root) (d, len, a) =
        G.valOpt root ++
          (repeatStr ((G.valOpt root).drop ((G.valOpt root).length - d)) (len / d) ++
            ((G.valOpt root).drop ((G.valOpt root).length - d)).take (len % d) ++ [a]) := by
      simp only [LZ77.decodeStep, iterate_copyStep_eq_repeatStr hd_pos (G.valOpt root) hd_le,
        List.append_assoc]
    have htarget_len : (LZ77.decodeStep (G.valOpt root) (d, len, a)).length =
        (G.valOpt root).length + len + 1 := by
      rw [hstep_eq]
      simp only [List.length_append, repeatStr_length, List.length_take, List.length_drop,
        List.length_singleton]
      have hwlen : (G.valOpt root).length - ((G.valOpt root).length - d) = d := by omega
      rw [hwlen]
      have hmod_lt := Nat.mod_lt len hd_pos
      have hdiv := Nat.div_add_mod len d
      rw [Nat.mul_comm] at hdiv
      omega
    set N := (LZ77.decodeStep (G.valOpt root) (d, len, a)).length
    have hN_pos := one_le_log1 N
    obtain ⟨hextS1, hwfS1, -, hvW, -, hvalW, -, hszS1⟩ :=
      grammarSplit_spec hwf hv (G.optLen root - d)
    set s1 := G.grammarSplit root (G.optLen root - d)
    cases hw_eq : s1.2.2.1 with
    | none =>
      rw [hw_eq, valOpt_none] at hvalW
      have hlenW := congrArg List.length hvalW
      rw [List.length_nil, List.length_drop, hlen_eq] at hlenW
      omega
    | some idW =>
      dsimp only
      have hidW : idW < s1.1.entries.length := by rw [hw_eq] at hvW; exact validRoot_some_iff.mp hvW
      have hvalW' : s1.1.val idW = (G.valOpt root).drop ((G.valOpt root).length - d) := by
        simpa [hw_eq, hlen_eq] using hvalW
      have hlenW' : (s1.1.val idW).length = d := by rw [hvalW', List.length_drop]; omega
      -- Step 2: repeated squaring `w ^ (len / d)`
      obtain ⟨hextRep, hwfRep, hvRep, hvalRep, hszRep⟩ :=
        grammarRepeat_spec hwfS1 hidW (len / d)
      set rep := s1.1.grammarRepeat idW (len / d)
      -- Step 3: remainder prefix `w.take (len % d)`
      have hidW_rep : idW < rep.1.entries.length :=
        Nat.lt_of_lt_of_le hidW (extends_entries_length_le hextRep)
      obtain ⟨hextS2, hwfS2, hvRem, -, hvalRem, -, -, hszS2⟩ :=
        grammarSplit_spec hwfRep (root := some idW) (validRoot_some_iff.mpr hidW_rep) (len % d)
      set s2 := rep.1.grammarSplit (some idW) (len % d)
      -- Step 4: concatenate `w ^ (len / d) ++ w.take (len % d)`
      have hvRep_s2 := validRoot_of_extends hextS2 hvRep
      obtain ⟨hextC1, hwfC1, hvC1, hvalC1, -, hszC1⟩ :=
        grammarConcatOpt_spec hwfS2 hvRep_s2 hvRem
      set c1 := s2.1.grammarConcatOpt rep.2 s2.2.1
      -- Step 5: allocate terminal `a` and concatenate onto `c1`
      obtain ⟨hextA, hwfA, hvA, hszA, hvalA, -, hlenA⟩ := allocTerminal_spec hwfC1 a
      set aRes := c1.1.allocTerminal enc b a
      have hvC1_a := validRoot_of_extends hextA hvC1
      obtain ⟨hextC2, hwfC2, hvC2, hvalC2, -, hszC2⟩ :=
        grammarConcatOpt_spec hwfA hvC1_a (y := some aRes.2) (validRoot_some_iff.mpr hvA)
      set c2 := aRes.1.grammarConcatOpt c1.2.1 (some aRes.2)
      -- Step 6: concatenate onto original prefix `root`
      have hext_to_c2 : Extends G c2.1 :=
        extends_trans hextS1 (extends_trans hextRep (extends_trans hextS2
          (extends_trans hextC1 (extends_trans hextA hextC2))))
      have hvRoot_c2 := validRoot_of_extends hext_to_c2 hv
      obtain ⟨hextC3, hwfC3, hvC3, hvalC3, -, hszC3⟩ :=
        grammarConcatOpt_spec hwfC2 hvRoot_c2 hvC2
      -- Exact derived-string verification
      have hval_c1 : c1.1.valOpt c1.2.1 =
          repeatStr ((G.valOpt root).drop ((G.valOpt root).length - d)) (len / d) ++
            ((G.valOpt root).drop ((G.valOpt root).length - d)).take (len % d) := by
        rw [hvalC1, valOpt_of_extends hwfRep hwfS2 hextS2 hvRep, hvalRep, hvalRem,
          valOpt_some, val_of_extends hwfS1 hwfRep hextRep hidW, hvalW']
      have hlen_c1 : (c1.1.valOpt c1.2.1).length = len := by
        rw [hval_c1, List.length_append, repeatStr_length, List.length_take, List.length_drop]
        have hw0 : (G.valOpt root).length - ((G.valOpt root).length - d) = d := by omega
        rw [hw0]
        have hmod_lt := Nat.mod_lt len hd_pos
        have hdiv := Nat.div_add_mod len d
        rw [Nat.mul_comm] at hdiv
        omega
      have hval_c2 : c2.1.valOpt c2.2.1 = c1.1.valOpt c1.2.1 ++ [a] := by
        rw [hvalC2, valOpt_of_extends hwfC1 hwfA hextA hvC1, valOpt_some, hvalA]
      -- Logarithmic bounds on each intermediate length (all ≤ N)
      have hlog_root : log1 (G.optLen root) ≤ log1 N := by
        apply log1_mono; omega
      have hlog_q : Nat.log 2 (len / d) ≤ log1 N := by
        calc Nat.log 2 (len / d)
            ≤ log1 (len / d) := natLog_le_log1 (len / d)
          _ ≤ log1 N := log1_mono (Nat.le_trans (Nat.div_le_self len d) (by omega))
      have hlog_w : log1 (rep.1.optLen (some idW)) ≤ log1 N := by
        apply log1_mono
        rw [optLen_some, symLen_of_extends hextRep hidW, (symFields_spec hwfS1 hidW).1, hlenW']
        omega
      have hlog_c1 : log1 (s2.1.optLen rep.2 + s2.1.optLen s2.2.1) ≤ log1 N := by
        apply log1_mono
        rw [optLen_eq_valOpt_length hwfS2 hvRep_s2, optLen_eq_valOpt_length hwfS2 hvRem,
          ← List.length_append, ← hvalC1, hlen_c1]
        omega
      have hlog_c2 : log1 (aRes.1.optLen c1.2.1 + aRes.1.optLen (some aRes.2)) ≤ log1 N := by
        apply log1_mono
        rw [optLen_of_extends hextA hvC1, optLen_eq_valOpt_length hwfC1 hvC1, hlen_c1,
          optLen_some, hlenA]
        omega
      have hlog_c3 : log1 (c2.1.optLen root + c2.1.optLen c2.2.1) ≤ log1 N := by
        apply log1_mono
        rw [optLen_of_extends hext_to_c2 hv, hlen_eq, optLen_eq_valOpt_length hwfC2 hvC2,
          hval_c2, List.length_append, hlen_c1, List.length_singleton]
        omega
      refine ⟨extends_trans hext_to_c2 hextC3, hwfC3, hvC3, ?_, by omega⟩
      rw [hvalC3, valOpt_of_extends hwf hwfC2 hext_to_c2 hv, hval_c2, hval_c1, hstep_eq]

/-- Build an enhanced AVL grammar from a list of LZ77 `(d, len, a)` triples. -/
def rytterBuildFromCode (enc : α → ZMod p) (b : ZMod p) :
    GrammarPool α p → Option ℕ → List (ℕ × ℕ × α) → GrammarPool α p × Option ℕ
  | G, root, [] => (G, root)
  | G, root, t :: rest =>
    let res := G.rytterStep enc b root t
    rytterBuildFromCode enc b res.1 res.2 rest

/-- Valid LZ77 code invariant: every triple `(d, len, a)` has `d ≤ |h|`. -/
def ValidLZ77Code (h : List α) : List (ℕ × ℕ × α) → Prop
  | [] => True
  | t :: rest => t.1 ≤ h.length ∧ ValidLZ77Code (LZ77.decodeStep h t) rest

private theorem bestDist_le_length {α : Type*} [DecidableEq α] (W : ℕ) (h u : List α) :
    LZ77.bestDist W h u ≤ h.length := by
  unfold LZ77.bestDist
  split_ifs with h0
  · exact Nat.zero_le _
  · cases hf : (List.range' 1 (min W h.length)).find?
        (fun d => decide (u <+: (h ++ u).drop (h.length - d))) with
    | none => exact Nat.zero_le _
    | some e =>
      have hmem := List.mem_range'_1.1 (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]
      omega

private theorem isHistory_append_left {α : Type*} {W : ℕ} :
    ∀ (h : List α) (ws1 ws2 : List (List α)),
      LZ77.IsHistory W h (ws1 ++ ws2) → LZ77.IsHistory W h ws1
  | h, [], _, _ => LZ77.isHistory_nil W h
  | h, u :: ws1, ws2, hhist => by
    rw [List.cons_append, LZ77.isHistory_cons] at hhist
    rw [LZ77.isHistory_cons]
    exact ⟨hhist.1, hhist.2.1, isHistory_append_left (h ++ u) ws1 ws2 hhist.2.2⟩

private theorem encodeAux_append {α : Type*} [DecidableEq α] (W : ℕ) :
    ∀ (h : List α) (ws1 ws2 : List (List α)),
      LZ77.encodeAux W h (ws1 ++ ws2) =
        LZ77.encodeAux W h ws1 ++ LZ77.encodeAux W (h ++ ws1.flatten) ws2
  | h, [], ws2 => by simp [LZ77.encodeAux]
  | h, u :: ws1, ws2 => by
    simp only [List.cons_append, LZ77.encodeAux, List.flatten_cons, ← List.append_assoc]
    cases u.getLast? with
    | none => exact encodeAux_append W (h ++ u) ws1 ws2
    | some a => simp only [List.cons_append, encodeAux_append W (h ++ u) ws1 ws2]

private theorem encodeAux_length_le {α : Type*} [DecidableEq α] (W : ℕ) :
    ∀ (h : List α) (ws : List (List α)),
      (LZ77.encodeAux W h ws).length ≤ ws.length
  | _, [] => by simp [LZ77.encodeAux]
  | h, u :: ws => by
    simp only [LZ77.encodeAux, List.length_cons]
    have ih := encodeAux_length_le W (h ++ u) ws
    cases u.getLast? <;> simp <;> omega

private theorem validLZ77Code_encodeAux_of_prefix {α : Type*} [DecidableEq α] (W : ℕ) :
    ∀ (suff pref : List (List α)),
      LZ77.IsHistory W [] (pref ++ suff) →
      ValidLZ77Code pref.flatten (LZ77.encodeAux W pref.flatten suff)
  | [], _, _ => by simp [LZ77.encodeAux, ValidLZ77Code]
  | u :: rest, pref, hhist => by
    have hpref : LZ77.IsHistory W [] pref := isHistory_append_left [] pref (u :: rest) hhist
    have hpref_u : LZ77.IsHistory W [] (pref ++ [u]) :=
      isHistory_append_left [] (pref ++ [u]) rest (by simpa [List.append_assoc] using hhist)
    have hdec_pref : (LZ77.encodeAux W [] pref).foldl LZ77.decodeStep [] = pref.flatten :=
      LZ77.decode_encodeAux hpref
    have hdec_pref_u :
        (LZ77.encodeAux W [] (pref ++ [u])).foldl LZ77.decodeStep [] = pref.flatten ++ u := by
      simpa [LZ77.decode, List.flatten_append, List.flatten_singleton] using
        LZ77.decode_encodeAux hpref_u
    rw [encodeAux_append W [] pref [u], List.nil_append, List.foldl_append, hdec_pref]
      at hdec_pref_u
    simp only [LZ77.encodeAux] at hdec_pref_u ⊢
    cases hlast : u.getLast? with
    | none =>
      have hu_nil : u = [] := List.getLast?_eq_none_iff.mp hlast
      subst hu_nil
      have htail := validLZ77Code_encodeAux_of_prefix W rest (pref ++ [[]])
        (by simpa [List.append_assoc] using hhist)
      simpa using htail
    | some a =>
      simp only [hlast, List.foldl_cons, List.foldl_nil] at hdec_pref_u
      refine ⟨bestDist_le_length W pref.flatten u.dropLast, ?_⟩
      rw [hdec_pref_u]
      have htail := validLZ77Code_encodeAux_of_prefix W rest (pref ++ [u])
        (by simpa [List.append_assoc] using hhist)
      simpa [List.flatten_append, List.flatten_singleton] using htail

/-- Full Rytter construction taking any LZ77 history `ws` (with window `W`) and returning an
enhanced AVL grammar pool and root deriving `ws.flatten`. -/
def rytterBuild [DecidableEq α] (enc : α → ZMod p) (b : ZMod p) (W : ℕ) (ws : List (List α)) :
    GrammarPool α p × Option ℕ :=
  rytterBuildFromCode enc b GrammarPool.empty none (LZ77.encodeAux W [] ws)

private theorem rytterBuildFromCode_spec {enc : α → ZMod p} {b : ZMod p} :
    ∀ (ts : List (ℕ × ℕ × α)) (G : GrammarPool α p) (root : Option ℕ),
      WellFormed enc b G → ValidRoot G root → ValidLZ77Code (G.valOpt root) ts →
      let res := rytterBuildFromCode enc b G root ts
      Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2 ∧
        res.1.valOpt res.2 = ts.foldl LZ77.decodeStep (G.valOpt root) ∧
        res.1.size ≤ G.size +
          109 * ts.length * log1 ((ts.foldl LZ77.decodeStep (G.valOpt root)).length) := by
  have hdecodeStep_len_mono : ∀ (h : List α) (t : ℕ × ℕ × α),
      h.length ≤ (LZ77.decodeStep h t).length := by
    intro h t
    have hcopy : ∀ n (l : List α), l.length ≤ ((LZ77.copyStep t.1)^[n] l).length := by
      intro n
      induction n with
      | zero => intro l; exact le_rfl
      | succ n ih =>
        intro l
        rw [Function.iterate_succ_apply']
        have h1 : ∀ l' : List α, l'.length ≤ (LZ77.copyStep t.1 l').length := by
          intro l'
          unfold LZ77.copyStep
          cases l'[l'.length - t.1]? <;> simp
        exact Nat.le_trans (ih l) (h1 _)
    simp only [LZ77.decodeStep, List.length_append, List.length_singleton]
    have := hcopy t.2.1 h
    omega
  have hfold_len_mono : ∀ (ts : List (ℕ × ℕ × α)) (h : List α),
      h.length ≤ (ts.foldl LZ77.decodeStep h).length := by
    intro ts
    induction ts with
    | nil => intro h; exact le_rfl
    | cons t rest ih =>
      intro h
      simp only [List.foldl_cons]
      exact Nat.le_trans (hdecodeStep_len_mono h t) (ih _)
  intro ts
  induction ts with
  | nil =>
    intro G root hwf hv _
    simp only [rytterBuildFromCode, List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.zero_mul,
      Nat.add_zero]
    exact ⟨extends_refl G, hwf, hv, trivial, le_rfl⟩
  | cons t rest ih =>
    intro G root hwf hv hvalid
    obtain ⟨ht_ok, hrest_ok⟩ := hvalid
    dsimp only [rytterBuildFromCode]
    obtain ⟨hext1, hwf1, hv1, hval1, hsz1⟩ := rytterStep_spec hwf hv t ht_ok
    have hrest_ok' : ValidLZ77Code ((G.rytterStep enc b root t).1.valOpt
        (G.rytterStep enc b root t).2) rest := by
      rw [hval1]; exact hrest_ok
    obtain ⟨hext2, hwf2, hv2, hval2, hsz2⟩ := ih _ _ hwf1 hv1 hrest_ok'
    have hlen_le : (LZ77.decodeStep (G.valOpt root) t).length ≤
        (rest.foldl LZ77.decodeStep (LZ77.decodeStep (G.valOpt root) t)).length :=
      hfold_len_mono rest _
    have hlog_le := log1_mono hlen_le
    refine ⟨extends_trans hext1 hext2, hwf2, hv2, ?_, ?_⟩
    · simp only [List.foldl_cons]; rw [hval2, hval1]
    · simp only [List.length_cons, List.foldl_cons] at hsz2 ⊢
      rw [hval1] at hsz2
      have hdist : 109 * (rest.length + 1) *
          log1 (rest.foldl LZ77.decodeStep (LZ77.decodeStep (G.valOpt root) t)).length =
          109 * rest.length *
            log1 (rest.foldl LZ77.decodeStep (LZ77.decodeStep (G.valOpt root) t)).length +
          109 * log1 (rest.foldl LZ77.decodeStep (LZ77.decodeStep (G.valOpt root) t)).length := by
        ring
      omega

end GrammarPool

/-! ### Headline Theorem 1 (`thm:rytter`, `main.tex:231-233`) -/

/-- **Theorem 1 (`thm:rytter`, `main.tex:231-233`)**: given any valid LZ77 factorization `ws`
(`LZ77.IsHistory W [] ws`) of a string `s = ws.flatten` of length `n` with `z = ws.length` factors,
Rytter's construction builds a well-formed enhanced AVL grammar for `s` of size at most
`109 * z * log1 n = O(z log n)`. -/
theorem theorem_rytter {α : Type*} [DecidableEq α] {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (W : ℕ) (ws : List (List α)),
        LZ77.IsHistory W [] ws →
        let res := GrammarPool.rytterBuild enc b W ws
        res.1.WellFormed enc b ∧ res.1.ValidRoot res.2 ∧
          res.1.valOpt res.2 = ws.flatten ∧
          res.1.size ≤ C * ws.length * log1 ws.flatten.length := by
  refine ⟨109, by decide, fun W ws hhist => ?_⟩
  dsimp only [GrammarPool.rytterBuild]
  have hval_enc : GrammarPool.ValidLZ77Code [] (LZ77.encodeAux W [] ws) :=
    GrammarPool.validLZ77Code_encodeAux_of_prefix W ws [] (by simpa using hhist)
  have hdec_enc : (LZ77.encodeAux W [] ws).foldl LZ77.decodeStep [] = ws.flatten :=
    LZ77.decode_encodeAux hhist
  have hlen_enc : (LZ77.encodeAux W [] ws).length ≤ ws.length :=
    GrammarPool.encodeAux_length_le W [] ws
  obtain ⟨-, hwf, hv, hval, hsz⟩ :=
    GrammarPool.rytterBuildFromCode_spec (enc := enc) (b := b) (LZ77.encodeAux W [] ws)
      GrammarPool.empty none (GrammarPool.wellFormed_empty enc b)
      (GrammarPool.validRoot_none GrammarPool.empty) (by simpa using hval_enc)
  simp only [GrammarPool.valOpt_none] at hval hsz
  refine ⟨hwf, hv, by rw [hval, hdec_enc], ?_⟩
  rw [hdec_enc, GrammarPool.size_empty, Nat.zero_add] at hsz
  have hmul : 109 * (LZ77.encodeAux W [] ws).length * log1 ws.flatten.length ≤
      109 * ws.length * log1 ws.flatten.length := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 109 hlen_enc)
  exact Nat.le_trans hsz hmul

/-- Specialization of **Theorem 1 (`thm:rytter`)** to the canonical exhaustive LZ77 parse
`LZ77.parse s.length s` achieving optimal LZ77 complexity `z = LZ77.complexity s`. -/
theorem theorem_rytter_parse {α : Type*} [DecidableEq α] {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (s : List α),
        let res := GrammarPool.rytterBuild enc b s.length (LZ77.parse s.length s)
        res.1.WellFormed enc b ∧ res.1.ValidRoot res.2 ∧
          res.1.valOpt res.2 = s ∧
          res.1.size ≤ C * LZ77.complexity s * log1 s.length := by
  obtain ⟨C, hC, hmain⟩ := theorem_rytter enc b
  refine ⟨C, hC, fun s => ?_⟩
  have hhist := LZ77.isHistory_parse s.length s
  have hflat := LZ77.flatten_parse s.length s
  obtain ⟨hwf, hv, hval, hsz⟩ := hmain s.length (LZ77.parse s.length s) hhist
  rw [hflat] at hval hsz
  exact ⟨hwf, hv, hval, hsz⟩

end Papers.arxiv_2607_01580
