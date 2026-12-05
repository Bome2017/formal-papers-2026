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

public import Papers.arxiv_2607_01580.LCE
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Enhanced AVL Grammars: Core Pool, Concatenation, and Split (Sections 2.4 & 5.1)

This module formalizes **Definition 2** (`main.tex:223-225`, `main.tex:455-477`) and Section 5.1
(`lem:grammarconcat`, `lem:grammarsplit`) of `arXiv:2607.01580`:

* An append-only pool `GrammarPool α p` of immutable enhanced AVL grammar symbols (terminal rules
  `X → a` of height `0` and binary rules `X → Y Z` with `|h(Y) - h(Z)| ≤ 1`), each caching
  `|val(X)|`, `h(X)`, `fp(X)`, and `pow(X)` updated in `O(1)` time.
* Fibonacci height bound `Nat.fib (h(X) + 2) ≤ |val(X)|` yielding `h(X) ≤ 2 * log1 |val(X)|`.
* Functional AVL-grammar rebalancing (`grammarBalance`), Rytter's concatenation (`grammarConcat`
  and `grammarConcatOpt`), and `O(log n)` interval-splitting (`grammarSplit`), all extending the
  grammar pool append-only so every existing grammar root remains completely immutable.
* Balanced initial grammar construction `buildBalancedGrammar` of exact size `2 * |s| - 1`
  (`O(|s|)`).

## Main definitions

* `Papers.arxiv_2607_01580.GrammarRule`, `Papers.arxiv_2607_01580.GrammarEntry`,
  `Papers.arxiv_2607_01580.GrammarPool`
* `Papers.arxiv_2607_01580.GrammarPool.grammarConcat`,
  `Papers.arxiv_2607_01580.GrammarPool.grammarConcatOpt`,
  `Papers.arxiv_2607_01580.GrammarPool.grammarSplit`,
  `Papers.arxiv_2607_01580.GrammarPool.buildBalancedGrammar`

## Main results

* `Papers.arxiv_2607_01580.GrammarPool.val_of_extends`
* `Papers.arxiv_2607_01580.GrammarPool.fib_height_le_val_length`,
  `Papers.arxiv_2607_01580.GrammarPool.symHeight_le_two_mul_log1`
* `Papers.arxiv_2607_01580.lemma_grammarconcat`
* `Papers.arxiv_2607_01580.lemma_grammarsplit`
-/

public section

namespace Papers.arxiv_2607_01580

/-! ### Definition 2: Enhanced AVL Grammar Pool (`main.tex:223-225, 455-477`) -/

/-- Grammar production rule in Chomsky normal form: either a terminal `X → a` or a binary
concatenation `X → Y Z` (`main.tex:223-225`). -/
inductive GrammarRule (α : Type*) where
  /-- Terminal production `X → a` of height `0` and derived length `1`. -/
  | terminal (a : α)
  /-- Binary production `X → Y Z` referencing earlier symbols `left` and `right`. -/
  | binary (left right : ℕ)
  deriving DecidableEq

/-- An immutable enhanced AVL grammar symbol entry storing its production rule and the four
constant-time cached fields `|val(X)|`, `h(X)`, `fp(X)`, and `pow(X)` (`main.tex:456-475`). -/
@[ext]
structure GrammarEntry (α : Type*) (p : ℕ) where
  /-- Production rule defining this symbol. -/
  rule : GrammarRule α
  /-- Cached length `|val(X)|`. -/
  len : ℕ
  /-- Cached parse-tree height `h(X)` (`0` for terminals, `1 + max h(Y) h(Z)` for binary). -/
  height : ℕ
  /-- Cached Karp--Rabin fingerprint `fp(X)` modulo `p`. -/
  fp : ZMod p
  /-- Cached base power `pow(X) = b ^ |val(X)|` modulo `p`. -/
  pow : ZMod p

/-- An append-only pool of immutable enhanced AVL grammar symbols (**Definition 2**,
`main.tex:223-225, 477`). Symbols are indexed `0, ..., entries.length - 1`; each binary rule
references strictly earlier symbols, forming an acyclic SLP DAG whose old roots remain immutable
forever. -/
@[ext]
structure GrammarPool (α : Type*) (p : ℕ) where
  /-- Append-only list of grammar symbol entries. -/
  entries : List (GrammarEntry α p)

namespace GrammarPool

variable {α : Type*} {p : ℕ}

/-- Empty grammar pool. -/
def empty : GrammarPool α p := ⟨[]⟩

/-- Total number of symbols (`|G|`) in the grammar pool. -/
def size (G : GrammarPool α p) : ℕ := G.entries.length

theorem size_empty : (empty : GrammarPool α p).size = 0 := by simp [empty, size]

/-- Append-only extension relation: `G2` retains every existing symbol of `G1` unchanged. -/
def Extends (G1 G2 : GrammarPool α p) : Prop :=
  G1.entries.length ≤ G2.entries.length ∧
    ∀ (i : ℕ) (h1 : i < G1.entries.length) (h2 : i < G2.entries.length),
      G2.entries[i] = G1.entries[i]

theorem extends_refl (G : GrammarPool α p) : Extends G G :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

theorem extends_trans {G1 G2 G3 : GrammarPool α p}
    (h12 : Extends G1 G2) (h23 : Extends G2 G3) : Extends G1 G3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i h1 h3 =>
    (h23.2 i (Nat.lt_of_lt_of_le h1 h12.1) h3).trans
      (h12.2 i h1 (Nat.lt_of_lt_of_le h1 h12.1))⟩

theorem extends_size_le {G1 G2 : GrammarPool α p} (h : Extends G1 G2) : G1.size ≤ G2.size :=
  h.1

theorem extends_entries_length_le {G1 G2 : GrammarPool α p} (h : Extends G1 G2) :
    G1.entries.length ≤ G2.entries.length :=
  h.1

/-- Validity of a possibly-empty grammar root (`none` represents the empty string `""`). -/
def ValidRoot (G : GrammarPool α p) : Option ℕ → Prop
  | none => True
  | some id => id < G.entries.length

theorem validRoot_none (G : GrammarPool α p) : ValidRoot G none := trivial

theorem validRoot_some_iff {G : GrammarPool α p} {id : ℕ} :
    G.ValidRoot (some id) ↔ id < G.entries.length := by
  simp [ValidRoot]

theorem validRoot_of_extends {G1 G2 : GrammarPool α p} (h : Extends G1 G2)
    {r : Option ℕ} (hv : ValidRoot G1 r) : ValidRoot G2 r := by
  cases r with
  | none => trivial
  | some id => exact Nat.lt_of_lt_of_le hv h.1

/-- Cached length lookup `|val(X)|` for symbol `id`. -/
def symLen (G : GrammarPool α p) (id : ℕ) : ℕ :=
  match G.entries[id]? with | none => 0 | some e => e.len

/-- Cached height lookup `h(X)` for symbol `id`. -/
def symHeight (G : GrammarPool α p) (id : ℕ) : ℕ :=
  match G.entries[id]? with | none => 0 | some e => e.height

/-- Cached fingerprint lookup `fp(X)` for symbol `id`. -/
def symFp (G : GrammarPool α p) (id : ℕ) : ZMod p :=
  match G.entries[id]? with | none => 0 | some e => e.fp

/-- Cached base-power lookup `pow(X)` for symbol `id`. -/
def symPow (G : GrammarPool α p) (id : ℕ) : ZMod p :=
  match G.entries[id]? with | none => 1 | some e => e.pow

/-- Cached length lookup for a possibly-empty root (`0` for `none`). -/
def optLen (G : GrammarPool α p) : Option ℕ → ℕ
  | none => 0
  | some id => G.symLen id

/-- Shifted height for a possibly-empty root: `0` for `none`, `h(X) + 1` for `some X`. -/
def optHeight (G : GrammarPool α p) : Option ℕ → ℕ
  | none => 0
  | some id => G.symHeight id + 1

/-- Cached fingerprint lookup for a possibly-empty root (`0` for `none`). -/
def optFp (G : GrammarPool α p) : Option ℕ → ZMod p
  | none => 0
  | some id => G.symFp id

@[simp] theorem optLen_none (G : GrammarPool α p) : G.optLen none = 0 := by simp [optLen]
@[simp] theorem optHeight_none (G : GrammarPool α p) : G.optHeight none = 0 := by simp [optHeight]
@[simp] theorem optFp_none (G : GrammarPool α p) : G.optFp none = 0 := by simp [optFp]

@[simp] theorem optLen_some (G : GrammarPool α p) (id : ℕ) : G.optLen (some id) = G.symLen id := by
  simp [optLen]
@[simp] theorem optHeight_some (G : GrammarPool α p) (id : ℕ) :
    G.optHeight (some id) = G.symHeight id + 1 := by
  simp [optHeight]
@[simp] theorem optFp_some (G : GrammarPool α p) (id : ℕ) : G.optFp (some id) = G.symFp id := by
  simp [optFp]

theorem symLen_eq {G : GrammarPool α p} {id : ℕ} (h : id < G.entries.length) :
    G.symLen id = (G.entries[id]'h).len := by
  simp [symLen, List.getElem?_eq_getElem h]

theorem symHeight_eq {G : GrammarPool α p} {id : ℕ} (h : id < G.entries.length) :
    G.symHeight id = (G.entries[id]'h).height := by
  simp [symHeight, List.getElem?_eq_getElem h]

theorem symFp_eq {G : GrammarPool α p} {id : ℕ} (h : id < G.entries.length) :
    G.symFp id = (G.entries[id]'h).fp := by
  simp [symFp, List.getElem?_eq_getElem h]

theorem symPow_eq {G : GrammarPool α p} {id : ℕ} (h : id < G.entries.length) :
    G.symPow id = (G.entries[id]'h).pow := by
  simp [symPow, List.getElem?_eq_getElem h]

theorem symLen_of_extends {G1 G2 : GrammarPool α p} (h : Extends G1 G2)
    {id : ℕ} (hid : id < G1.entries.length) : G2.symLen id = G1.symLen id := by
  have h2 := Nat.lt_of_lt_of_le hid h.1
  rw [symLen_eq h2, symLen_eq hid, h.2 id hid h2]

theorem symHeight_of_extends {G1 G2 : GrammarPool α p} (h : Extends G1 G2)
    {id : ℕ} (hid : id < G1.entries.length) : G2.symHeight id = G1.symHeight id := by
  have h2 := Nat.lt_of_lt_of_le hid h.1
  rw [symHeight_eq h2, symHeight_eq hid, h.2 id hid h2]

theorem symFp_of_extends {G1 G2 : GrammarPool α p} (h : Extends G1 G2)
    {id : ℕ} (hid : id < G1.entries.length) : G2.symFp id = G1.symFp id := by
  have h2 := Nat.lt_of_lt_of_le hid h.1
  rw [symFp_eq h2, symFp_eq hid, h.2 id hid h2]

theorem symPow_of_extends {G1 G2 : GrammarPool α p} (h : Extends G1 G2)
    {id : ℕ} (hid : id < G1.entries.length) : G2.symPow id = G1.symPow id := by
  have h2 := Nat.lt_of_lt_of_le hid h.1
  rw [symPow_eq h2, symPow_eq hid, h.2 id hid h2]

theorem optLen_of_extends {G1 G2 : GrammarPool α p} (h : Extends G1 G2)
    {r : Option ℕ} (hv : ValidRoot G1 r) : G2.optLen r = G1.optLen r := by
  cases r with | none => simp | some id => simp [symLen_of_extends h hv]

theorem optHeight_of_extends {G1 G2 : GrammarPool α p} (h : Extends G1 G2)
    {r : Option ℕ} (hv : ValidRoot G1 r) : G2.optHeight r = G1.optHeight r := by
  cases r with | none => simp | some id => simp [symHeight_of_extends h hv]

/-- **AVL grammar well-formedness** (**Definition 2**, `main.tex:223-225, 470-476`):
every symbol is acyclic, AVL-balanced (`|h(Y) - h(Z)| ≤ 1`), and stores exact `len`, `height`,
`fp`, and `pow` fields. -/
def WellFormed (enc : α → ZMod p) (b : ZMod p) (G : GrammarPool α p) : Prop :=
  ∀ (id : ℕ) (hid : id < G.entries.length),
    let e := G.entries[id]
    match e.rule with
    | .terminal a =>
        e.len = 1 ∧ e.height = 0 ∧ e.fp = enc a ∧ e.pow = b
    | .binary l r =>
        l < id ∧ r < id ∧
        e.len = G.symLen l + G.symLen r ∧
        e.height = 1 + max (G.symHeight l) (G.symHeight r) ∧
        e.fp = G.symFp l * G.symPow r + G.symFp r ∧
        e.pow = G.symPow l * G.symPow r ∧
        G.symHeight l ≤ G.symHeight r + 1 ∧
        G.symHeight r ≤ G.symHeight l + 1

theorem wellFormed_empty (enc : α → ZMod p) (b : ZMod p) :
    WellFormed enc b (empty : GrammarPool α p) := by
  intro id hid; cases hid

/-- Fuel-indexed string derivation `val(X)` of symbol `id` in `G`. -/
def valAux (G : GrammarPool α p) : ℕ → ℕ → List α
  | 0, _ => []
  | fuel + 1, id =>
    match G.entries[id]? with
    | none => []
    | some e =>
      match e.rule with
      | .terminal a => [a]
      | .binary l r => valAux G fuel l ++ valAux G fuel r

/-- Derived string `val(X)` of grammar symbol `id` (`main.tex:223`). -/
def val (G : GrammarPool α p) (id : ℕ) : List α :=
  valAux G G.entries.length id

/-- Derived string of a possibly-empty grammar root (`[]` for `none`). -/
def valOpt (G : GrammarPool α p) : Option ℕ → List α
  | none => []
  | some id => G.val id

@[simp] theorem valOpt_none (G : GrammarPool α p) : G.valOpt none = [] := by simp [valOpt]
@[simp] theorem valOpt_some (G : GrammarPool α p) (id : ℕ) : G.valOpt (some id) = G.val id := by
  simp [valOpt]

private theorem valAux_eq_of_lt {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) :
    ∀ (f1 f2 id : ℕ), id < f1 → id < f2 → valAux G f1 id = valAux G f2 id
  | 0, _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, id, h1, h2 => by
    simp only [valAux]
    by_cases hid : id < G.entries.length
    · rw [List.getElem?_eq_getElem hid]
      dsimp only
      have hw := hwf id hid
      dsimp only at hw
      cases hrule : (G.entries[id]'hid).rule with
      | terminal a => rfl
      | binary l r =>
        rw [hrule] at hw
        dsimp only
        obtain ⟨hl, hr, -⟩ := hw
        have h1' : id ≤ f1 := Nat.le_of_lt_succ h1
        have h2' : id ≤ f2 := Nat.le_of_lt_succ h2
        congr 1
        · exact valAux_eq_of_lt hwf f1 f2 l (Nat.lt_of_lt_of_le hl h1')
            (Nat.lt_of_lt_of_le hl h2')
        · exact valAux_eq_of_lt hwf f1 f2 r (Nat.lt_of_lt_of_le hr h1')
            (Nat.lt_of_lt_of_le hr h2')
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hid)]

theorem val_terminal {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {id : ℕ} (hid : id < G.entries.length) {a : α}
    (hrule : (G.entries[id]'hid).rule = .terminal a) :
    G.val id = [a] := by
  have hstep : G.val id = valAux G (id + 1) id :=
    valAux_eq_of_lt hwf G.entries.length (id + 1) id hid (Nat.lt_succ_self _)
  rw [hstep]
  simp only [valAux, List.getElem?_eq_getElem hid, hrule]

theorem val_binary {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {id l r : ℕ} (hid : id < G.entries.length)
    (hrule : (G.entries[id]'hid).rule = .binary l r) :
    G.val id = G.val l ++ G.val r := by
  have hw := hwf id hid
  dsimp only at hw
  rw [hrule] at hw
  obtain ⟨hl, hr, -⟩ := hw
  have hstep : G.val id = valAux G (id + 1) id :=
    valAux_eq_of_lt hwf G.entries.length (id + 1) id hid (Nat.lt_succ_self _)
  rw [hstep]
  simp only [valAux, List.getElem?_eq_getElem hid, hrule]
  congr 1
  · exact valAux_eq_of_lt hwf id G.entries.length l hl (Nat.lt_trans hl hid)
  · exact valAux_eq_of_lt hwf id G.entries.length r hr (Nat.lt_trans hr hid)

/-- **Full-persistence immutability for AVL grammars**: extending `G1` append-only never alters
the derived string of any existing symbol. -/
theorem val_of_extends {enc : α → ZMod p} {b : ZMod p} {G1 G2 : GrammarPool α p}
    (hwf1 : WellFormed enc b G1) (hwf2 : WellFormed enc b G2) (hext : Extends G1 G2)
    {id : ℕ} (hid : id < G1.entries.length) :
    G2.val id = G1.val id := by
  induction id using Nat.strong_induction_on with
  | ind id ih =>
    have hid2 : id < G2.entries.length := Nat.lt_of_lt_of_le hid hext.1
    have hent := hext.2 id hid hid2
    have hw := hwf1 id hid
    dsimp only at hw
    cases hrule : (G1.entries[id]'hid).rule with
    | terminal a =>
      have hrule2 : (G2.entries[id]'hid2).rule = .terminal a := by rw [hent, hrule]
      rw [val_terminal hwf2 hid2 hrule2, val_terminal hwf1 hid hrule]
    | binary l r =>
      rw [hrule] at hw
      obtain ⟨hl, hr, -⟩ := hw
      have hrule2 : (G2.entries[id]'hid2).rule = .binary l r := by rw [hent, hrule]
      rw [val_binary hwf2 hid2 hrule2, val_binary hwf1 hid hrule,
        ih l hl (Nat.lt_trans hl hid), ih r hr (Nat.lt_trans hr hid)]

theorem valOpt_of_extends {enc : α → ZMod p} {b : ZMod p} {G1 G2 : GrammarPool α p}
    (hwf1 : WellFormed enc b G1) (hwf2 : WellFormed enc b G2) (hext : Extends G1 G2)
    {r : Option ℕ} (hv : ValidRoot G1 r) :
    G2.valOpt r = G1.valOpt r := by
  cases r with
  | none => simp
  | some id => simp [val_of_extends hwf1 hwf2 hext hv]

/-! ### Exact Semantics and Fibonacci Height Bound (`h(X) ≤ 2 * log1 |val(X)|`) -/

theorem symFields_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {id : ℕ} (hid : id < G.entries.length) :
    G.symLen id = (G.val id).length ∧
      1 ≤ (G.val id).length ∧
      G.symPow id = b ^ (G.val id).length ∧
      G.symFp id = krFingerprint b ((G.val id).map enc) := by
  induction id using Nat.strong_induction_on with
  | ind id ih =>
    have hw := hwf id hid
    dsimp only at hw
    cases hrule : (G.entries[id]'hid).rule with
    | terminal a =>
      rw [hrule] at hw
      obtain ⟨hlen, -, hfp, hpw⟩ := hw
      rw [val_terminal hwf hid hrule, symLen_eq hid, symPow_eq hid, symFp_eq hid]
      refine ⟨by simp [hlen], by simp, by simp [hpw], ?_⟩
      simp [hfp]
    | binary l r =>
      rw [hrule] at hw
      obtain ⟨hl, hr, hlen, -, hfp, hpw, -, -⟩ := hw
      have hl' := Nat.lt_trans hl hid
      have hr' := Nat.lt_trans hr hid
      obtain ⟨hlenL, hposL, hpwL, hfpL⟩ := ih l hl hl'
      obtain ⟨hlenR, hposR, hpwR, hfpR⟩ := ih r hr hr'
      rw [val_binary hwf hid hrule, symLen_eq hid, symPow_eq hid, symFp_eq hid]
      refine ⟨by rw [hlen, hlenL, hlenR, List.length_append],
        by rw [List.length_append]; omega,
        by rw [hpw, hpwL, hpwR, List.length_append, pow_add], ?_⟩
      rw [hfp, hfpL, hfpR, hpwR, List.map_append, krFingerprint_append,
        List.length_map]

theorem optLen_eq_valOpt_length {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {r : Option ℕ} (hv : ValidRoot G r) :
    G.optLen r = (G.valOpt r).length := by
  cases r with
  | none => simp
  | some id => simp [(symFields_spec hwf hv).1]

theorem optFp_eq_krFingerprint {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {r : Option ℕ} (hv : ValidRoot G r) :
    G.optFp r = krFingerprint b ((G.valOpt r).map enc) := by
  cases r with
  | none => simp
  | some id => simp [(symFields_spec hwf hv).2.2.2]

private theorem two_pow_half_succ_le_fib : ∀ h : ℕ, 2 ^ ((h + 1) / 2) ≤ Nat.fib (h + 2)
  | 0 => by decide
  | 1 => by decide
  | h + 2 => by
    have ih := two_pow_half_succ_le_fib h
    have hmono : Nat.fib (h + 2) ≤ Nat.fib (h + 2 + 1) := Nat.fib_le_fib_succ
    rw [show h + 2 + 1 = (h + 1) + 2 by omega, Nat.add_div_right _ (by decide : 0 < 2),
      pow_succ, Nat.fib_add_two]
    omega

/-- Fibonacci lower bound on the derived string length of any AVL grammar symbol:
`Nat.fib (h(X) + 2) ≤ |val(X)|`. -/
theorem fib_height_le_val_length {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {id : ℕ} (hid : id < G.entries.length) :
    Nat.fib (G.symHeight id + 2) ≤ (G.val id).length := by
  induction id using Nat.strong_induction_on with
  | ind id ih =>
    have hw := hwf id hid
    dsimp only at hw
    cases hrule : (G.entries[id]'hid).rule with
    | terminal a =>
      rw [hrule] at hw
      obtain ⟨-, hh, -, -⟩ := hw
      rw [symHeight_eq hid, hh, val_terminal hwf hid hrule]
      simp
    | binary l r =>
      rw [hrule] at hw
      obtain ⟨hl, hr, -, hh, -, -, hbl, hbr⟩ := hw
      have hfibL := ih l hl (Nat.lt_trans hl hid)
      have hfibR := ih r hr (Nat.lt_trans hr hid)
      rw [symHeight_eq hid, hh, val_binary hwf hid hrule, List.length_append]
      have hstep : Nat.fib (1 + max (G.symHeight l) (G.symHeight r) + 2) ≤
          Nat.fib (G.symHeight l + 2) + Nat.fib (G.symHeight r + 2) := by
        have h1 : 1 + max (G.symHeight l) (G.symHeight r) + 2 =
            (max (G.symHeight l) (G.symHeight r) + 1) + 2 := by omega
        have h2 : max (G.symHeight l) (G.symHeight r) + 1 + 1 =
            max (G.symHeight l) (G.symHeight r) + 2 := by omega
        rw [h1, Nat.fib_add_two, h2]
        have hle1 : Nat.fib (max (G.symHeight l) (G.symHeight r) + 1) ≤
            Nat.fib (min (G.symHeight l) (G.symHeight r) + 2) :=
          Nat.fib_mono (by omega)
        have hle2 : Nat.fib (max (G.symHeight l) (G.symHeight r) + 2) +
            Nat.fib (min (G.symHeight l) (G.symHeight r) + 2) =
            Nat.fib (G.symHeight l + 2) + Nat.fib (G.symHeight r + 2) := by
          rcases le_total (G.symHeight l) (G.symHeight r) with h | h
          · simp [max_eq_right h, min_eq_left h, Nat.add_comm]
          · simp [max_eq_left h, min_eq_right h]
        omega
      omega

/-- Logarithmic height bound for every symbol in a well-formed AVL grammar:
`h(X) ≤ 2 * log1 |val(X)|`. -/
theorem symHeight_le_two_mul_log1 {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {id : ℕ} (hid : id < G.entries.length) :
    G.symHeight id ≤ 2 * log1 (G.symLen id) := by
  have hfib := fib_height_le_val_length hwf hid
  have hlen := (symFields_spec hwf hid).1
  rw [← hlen] at hfib
  have hpow := (two_pow_half_succ_le_fib (G.symHeight id)).trans hfib
  have hlog : (G.symHeight id + 1) / 2 ≤ Nat.log 2 (G.symLen id) :=
    Nat.le_log_of_pow_le (by decide) hpow
  have hlog1 := natLog_le_log1 (G.symLen id)
  omega

theorem optHeight_le_three_mul_log1 {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {r : Option ℕ} (hv : ValidRoot G r) :
    G.optHeight r ≤ 3 * log1 (G.optLen r) := by
  cases r with
  | none => simp
  | some id =>
    simp only [optHeight_some, optLen_some]
    have h1 := symHeight_le_two_mul_log1 hwf hv
    have h2 := one_le_log1 (G.symLen id)
    omega

/-! ### Symbol Allocation (`allocTerminal`, `allocBinary`) and Rebalancing (`grammarBalance`) -/

/-- Allocate one terminal symbol `X → a` in `G` (`1` new symbol, `height = 0`). -/
def allocTerminal (enc : α → ZMod p) (b : ZMod p) (G : GrammarPool α p) (a : α) :
    GrammarPool α p × ℕ :=
  let e : GrammarEntry α p :=
    { rule := .terminal a, len := 1, height := 0, fp := enc a, pow := b }
  (⟨G.entries ++ [e]⟩, G.entries.length)

theorem allocTerminal_size (enc : α → ZMod p) (b : ZMod p) (G : GrammarPool α p) (a : α) :
    (G.allocTerminal enc b a).1.size = G.size + 1 := by
  simp [allocTerminal, size]

theorem allocTerminal_extends (enc : α → ZMod p) (b : ZMod p) (G : GrammarPool α p) (a : α) :
    Extends G (G.allocTerminal enc b a).1 := by
  refine ⟨by simp [allocTerminal], fun i h1 h2 => ?_⟩
  simp only [allocTerminal]
  exact List.getElem_append_left h1

theorem allocTerminal_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) (a : α) :
    let res := G.allocTerminal enc b a
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ res.2 < res.1.entries.length ∧
      res.1.size = G.size + 1 ∧ res.1.val res.2 = [a] ∧
      res.1.symHeight res.2 = 0 ∧ res.1.symLen res.2 = 1 := by
  have hext := allocTerminal_extends enc b G a
  have hltNew : (G.allocTerminal enc b a).2 < (G.allocTerminal enc b a).1.entries.length := by
    simp [allocTerminal]
  have hwf' : WellFormed enc b (G.allocTerminal enc b a).1 := by
    intro id hid
    by_cases hlt : id < G.entries.length
    · have hent := hext.2 id hlt hid
      have hw := hwf id hlt
      dsimp only at hw ⊢
      rw [hent]
      cases hrule : (G.entries[id]'hlt).rule with
      | terminal c => rw [hrule] at hw; exact hw
      | binary l r =>
        rw [hrule] at hw
        dsimp only
        obtain ⟨hl, hr, hlen, hh, hfp, hpw, hbl, hbr⟩ := hw
        have hl' := Nat.lt_trans hl hlt
        have hr' := Nat.lt_trans hr hlt
        rw [symLen_of_extends hext hl', symLen_of_extends hext hr',
          symHeight_of_extends hext hl', symHeight_of_extends hext hr',
          symFp_of_extends hext hl', symFp_of_extends hext hr',
          symPow_of_extends hext hl', symPow_of_extends hext hr']
        exact ⟨hl, hr, hlen, hh, hfp, hpw, hbl, hbr⟩
    · have hid_eq : id = G.entries.length := by
        simp only [allocTerminal, List.length_append, List.length_singleton] at hid; omega
      subst hid_eq
      have hent : ((G.allocTerminal enc b a).1.entries[G.entries.length]'hid) =
          { rule := .terminal a, len := 1, height := 0, fp := enc a, pow := b } := by
        simp [allocTerminal]
      dsimp only
      rw [hent]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hruleNew :
      ((G.allocTerminal enc b a).1.entries[(G.allocTerminal enc b a).2]'hltNew).rule =
        .terminal a := by
    simp [allocTerminal]
  refine ⟨hext, hwf', hltNew, allocTerminal_size enc b G a,
    val_terminal hwf' hltNew hruleNew, ?_, ?_⟩
  · rw [symHeight_eq hltNew]; simp [allocTerminal]
  · rw [symLen_eq hltNew]; simp [allocTerminal]

/-- Allocate one AVL-balanced binary symbol `X → l r` in `G` (`1` new symbol, `O(1)` fields). -/
def allocBinary (G : GrammarPool α p) (l r : ℕ) :
    GrammarPool α p × ℕ :=
  let e : GrammarEntry α p :=
    { rule := .binary l r
      len := G.symLen l + G.symLen r
      height := 1 + max (G.symHeight l) (G.symHeight r)
      fp := G.symFp l * G.symPow r + G.symFp r
      pow := G.symPow l * G.symPow r }
  (⟨G.entries ++ [e]⟩, G.entries.length)

theorem allocBinary_size (G : GrammarPool α p) (l r : ℕ) :
    (G.allocBinary l r).1.size = G.size + 1 := by
  simp [allocBinary, size]

theorem allocBinary_extends (G : GrammarPool α p) (l r : ℕ) :
    Extends G (G.allocBinary l r).1 := by
  refine ⟨by simp [allocBinary], fun i h1 h2 => ?_⟩
  simp only [allocBinary]
  exact List.getElem_append_left h1

theorem allocBinary_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {l r : ℕ}
    (hl : l < G.entries.length) (hr : r < G.entries.length)
    (hlr : G.symHeight l ≤ G.symHeight r + 1)
    (hrl : G.symHeight r ≤ G.symHeight l + 1) :
    let res := G.allocBinary l r
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ res.2 < res.1.entries.length ∧
      res.1.size = G.size + 1 ∧ res.1.val res.2 = G.val l ++ G.val r ∧
      res.1.symHeight res.2 = 1 + max (G.symHeight l) (G.symHeight r) := by
  have hext := allocBinary_extends G l r
  have hltNew : (G.allocBinary l r).2 < (G.allocBinary l r).1.entries.length := by
    simp [allocBinary]
  have hwf' : WellFormed enc b (G.allocBinary l r).1 := by
    intro id hid
    by_cases hlt : id < G.entries.length
    · have hent := hext.2 id hlt hid
      have hw := hwf id hlt
      dsimp only at hw ⊢
      rw [hent]
      cases hrule : (G.entries[id]'hlt).rule with
      | terminal c => rw [hrule] at hw; exact hw
      | binary l0 r0 =>
        rw [hrule] at hw
        dsimp only
        obtain ⟨hl0, hr0, hlen, hh, hfp, hpw, hbl, hbr⟩ := hw
        have hl0' := Nat.lt_trans hl0 hlt
        have hr0' := Nat.lt_trans hr0 hlt
        rw [symLen_of_extends hext hl0', symLen_of_extends hext hr0',
          symHeight_of_extends hext hl0', symHeight_of_extends hext hr0',
          symFp_of_extends hext hl0', symFp_of_extends hext hr0',
          symPow_of_extends hext hl0', symPow_of_extends hext hr0']
        exact ⟨hl0, hr0, hlen, hh, hfp, hpw, hbl, hbr⟩
    · have hid_eq : id = G.entries.length := by
        simp only [allocBinary, List.length_append, List.length_singleton] at hid; omega
      subst hid_eq
      have hent : ((G.allocBinary l r).1.entries[G.entries.length]'hid) =
          { rule := .binary l r
            len := G.symLen l + G.symLen r
            height := 1 + max (G.symHeight l) (G.symHeight r)
            fp := G.symFp l * G.symPow r + G.symFp r
            pow := G.symPow l * G.symPow r } := by
        simp [allocBinary]
      dsimp only
      rw [hent]
      dsimp only
      rw [symLen_of_extends hext hl, symLen_of_extends hext hr,
        symHeight_of_extends hext hl, symHeight_of_extends hext hr,
        symFp_of_extends hext hl, symFp_of_extends hext hr,
        symPow_of_extends hext hl, symPow_of_extends hext hr]
      exact ⟨hl, hr, rfl, rfl, rfl, rfl, hlr, hrl⟩
  have hruleNew :
      ((G.allocBinary l r).1.entries[(G.allocBinary l r).2]'hltNew).rule =
        .binary l r := by
    simp [allocBinary]
  refine ⟨hext, hwf', hltNew, allocBinary_size G l r, ?_, ?_⟩
  · rw [val_binary hwf' hltNew hruleNew,
      val_of_extends hwf hwf' hext hl, val_of_extends hwf hwf' hext hr]
  · rw [symHeight_eq hltNew]; simp [allocBinary]

/-- Functional AVL-grammar rebalancing for two symbols whose heights differ by at most `2`.
Returns `(newG, newRootId, steps)` adding at most `3` binary symbols in `≤ 3` steps. -/
def grammarBalance (G : GrammarPool α p) (l r : ℕ) :
    GrammarPool α p × ℕ × ℕ :=
  if G.symHeight r + 1 < G.symHeight l then
    match G.entries[l]? with
    | none => let a := G.allocBinary l r; (a.1, a.2, 1)
    | some el =>
      match el.rule with
      | .terminal _ => let a := G.allocBinary l r; (a.1, a.2, 1)
      | .binary ll lr =>
        if G.symHeight lr ≤ G.symHeight ll then
          let a1 := G.allocBinary lr r
          let a2 := a1.1.allocBinary ll a1.2
          (a2.1, a2.2, 2)
        else
          match G.entries[lr]? with
          | none => let a := G.allocBinary l r; (a.1, a.2, 1)
          | some elr =>
            match elr.rule with
            | .terminal _ => let a := G.allocBinary l r; (a.1, a.2, 1)
            | .binary lrl lrr =>
              let a1 := G.allocBinary ll lrl
              let a2 := a1.1.allocBinary lrr r
              let a3 := a2.1.allocBinary a1.2 a2.2
              (a3.1, a3.2, 3)
  else if G.symHeight l + 1 < G.symHeight r then
    match G.entries[r]? with
    | none => let a := G.allocBinary l r; (a.1, a.2, 1)
    | some er =>
      match er.rule with
      | .terminal _ => let a := G.allocBinary l r; (a.1, a.2, 1)
      | .binary rl rr =>
        if G.symHeight rl ≤ G.symHeight rr then
          let a1 := G.allocBinary l rl
          let a2 := a1.1.allocBinary a1.2 rr
          (a2.1, a2.2, 2)
        else
          match G.entries[rl]? with
          | none => let a := G.allocBinary l r; (a.1, a.2, 1)
          | some erl =>
            match erl.rule with
            | .terminal _ => let a := G.allocBinary l r; (a.1, a.2, 1)
            | .binary rll rlr =>
              let a1 := G.allocBinary l rll
              let a2 := a1.1.allocBinary rlr rr
              let a3 := a2.1.allocBinary a1.2 a2.2
              (a3.1, a3.2, 3)
  else
    let a := G.allocBinary l r; (a.1, a.2, 1)

theorem grammarBalance_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {l r : ℕ}
    (hl : l < G.entries.length) (hr : r < G.entries.length)
    (hlr : G.symHeight l ≤ G.symHeight r + 2)
    (hrl : G.symHeight r ≤ G.symHeight l + 2) :
    let res := G.grammarBalance l r
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ res.2.1 < res.1.entries.length ∧
      res.1.val res.2.1 = G.val l ++ G.val r ∧
      max (G.symHeight l) (G.symHeight r) ≤ res.1.symHeight res.2.1 ∧
      res.1.symHeight res.2.1 ≤ 1 + max (G.symHeight l) (G.symHeight r) ∧
      (G.symHeight l ≤ G.symHeight r + 1 → G.symHeight r ≤ G.symHeight l + 1 →
        res.1.symHeight res.2.1 = 1 + max (G.symHeight l) (G.symHeight r)) ∧
      res.2.2 ≤ 3 ∧ res.1.size ≤ G.size + 3 := by
  dsimp only [grammarBalance]
  by_cases hleft : G.symHeight r + 1 < G.symHeight l
  · simp only [hleft, ↓reduceIte, List.getElem?_eq_getElem hl]
    have hwl := hwf l hl
    dsimp only at hwl
    cases hruleL : (G.entries[l]'hl).rule with
    | terminal a =>
      rw [hruleL] at hwl
      rw [symHeight_eq hl, hwl.2.1] at hleft
      omega
    | binary ll lr =>
      rw [hruleL] at hwl
      obtain ⟨hll_lt, hlr_lt, -, hlh, -, -, hll_lr, hlr_ll⟩ := hwl
      have hll := Nat.lt_trans hll_lt hl
      have hlr' := Nat.lt_trans hlr_lt hl
      have hvalL := val_binary hwf hl hruleL
      rw [symHeight_eq hl] at hleft hlr hrl ⊢
      dsimp only
      by_cases hsingle : G.symHeight lr ≤ G.symHeight ll
      · simp only [hsingle, ↓reduceIte]
        obtain ⟨hext1, hwf1, hv1, hsz1, hval1, hh1⟩ :=
          allocBinary_spec hwf hlr' hr (by omega) (by omega)
        have hll1 := Nat.lt_of_lt_of_le hll hext1.1
        have hhll1 := symHeight_of_extends hext1 hll
        obtain ⟨hext2, hwf2, hv2, hsz2, hval2, hh2⟩ :=
          allocBinary_spec hwf1 hll1 hv1 (by omega) (by omega)
        refine ⟨extends_trans hext1 hext2, hwf2, hv2, ?_, by omega, by omega,
          fun h1 _ => by omega, by omega, by omega⟩
        rw [hval2, val_of_extends hwf hwf1 hext1 hll, hval1, hvalL, List.append_assoc]
      · simp only [hsingle, ↓reduceIte, List.getElem?_eq_getElem hlr']
        have hwlr := hwf lr hlr'
        dsimp only at hwlr
        cases hruleLR : (G.entries[lr]'hlr').rule with
        | terminal a =>
          rw [hruleLR] at hwlr
          rw [symHeight_eq hlr', hwlr.2.1] at hsingle
          omega
        | binary lrl lrr =>
          rw [hruleLR] at hwlr
          obtain ⟨hlrl_lt, hlrr_lt, -, hlrh, -, -, hlrl_lrr, hlrr_lrl⟩ := hwlr
          have hlrl := Nat.lt_trans hlrl_lt hlr'
          have hlrr := Nat.lt_trans hlrr_lt hlr'
          have hvalLR := val_binary hwf hlr' hruleLR
          rw [symHeight_eq hlr'] at hlh hll_lr hlr_ll hsingle
          dsimp only
          obtain ⟨hext1, hwf1, hv1, hsz1, hval1, hh1⟩ :=
            allocBinary_spec hwf hll hlrl (by omega) (by omega)
          have hlrr1 := Nat.lt_of_lt_of_le hlrr hext1.1
          have hr1 := Nat.lt_of_lt_of_le hr hext1.1
          have hhlrr1 := symHeight_of_extends hext1 hlrr
          have hhr1 := symHeight_of_extends hext1 hr
          obtain ⟨hext2, hwf2, hv2, hsz2, hval2, hh2⟩ :=
            allocBinary_spec hwf1 hlrr1 hr1 (by omega) (by omega)
          have hv12 := Nat.lt_of_lt_of_le hv1 hext2.1
          have hh12 := symHeight_of_extends hext2 hv1
          obtain ⟨hext3, hwf3, hv3, hsz3, hval3, hh3⟩ :=
            allocBinary_spec hwf2 hv12 hv2 (by omega) (by omega)
          refine ⟨extends_trans hext1 (extends_trans hext2 hext3), hwf3, hv3, ?_,
            by omega, by omega, fun h1 _ => by omega, by omega, by omega⟩
          rw [hval3, val_of_extends hwf1 hwf2 hext2 hv1, hval1, hval2,
            val_of_extends hwf hwf1 hext1 hlrr, val_of_extends hwf hwf1 hext1 hr,
            hvalL, hvalLR]
          simp [List.append_assoc]
  · simp only [hleft, ↓reduceIte]
    by_cases hright : G.symHeight l + 1 < G.symHeight r
    · simp only [hright, ↓reduceIte, List.getElem?_eq_getElem hr]
      have hwr := hwf r hr
      dsimp only at hwr
      cases hruleR : (G.entries[r]'hr).rule with
      | terminal a =>
        rw [hruleR] at hwr
        rw [symHeight_eq hr, hwr.2.1] at hright
        omega
      | binary rl rr =>
        rw [hruleR] at hwr
        obtain ⟨hrl_lt, hrr_lt, -, hrh, -, -, hrl_rr, hrr_rl⟩ := hwr
        have hrl' := Nat.lt_trans hrl_lt hr
        have hrr := Nat.lt_trans hrr_lt hr
        have hvalR := val_binary hwf hr hruleR
        rw [symHeight_eq hr] at hleft hright hlr hrl ⊢
        dsimp only
        by_cases hsingle : G.symHeight rl ≤ G.symHeight rr
        · simp only [hsingle, ↓reduceIte]
          obtain ⟨hext1, hwf1, hv1, hsz1, hval1, hh1⟩ :=
            allocBinary_spec hwf hl hrl' (by omega) (by omega)
          have hrr1 := Nat.lt_of_lt_of_le hrr hext1.1
          have hhrr1 := symHeight_of_extends hext1 hrr
          obtain ⟨hext2, hwf2, hv2, hsz2, hval2, hh2⟩ :=
            allocBinary_spec hwf1 hv1 hrr1 (by omega) (by omega)
          refine ⟨extends_trans hext1 hext2, hwf2, hv2, ?_, by omega, by omega,
            fun _ h2 => by omega, by omega, by omega⟩
          rw [hval2, hval1, val_of_extends hwf hwf1 hext1 hrr, hvalR, List.append_assoc]
        · simp only [hsingle, ↓reduceIte, List.getElem?_eq_getElem hrl']
          have hwrl := hwf rl hrl'
          dsimp only at hwrl
          cases hruleRL : (G.entries[rl]'hrl').rule with
          | terminal a =>
            rw [hruleRL] at hwrl
            rw [symHeight_eq hrl', hwrl.2.1] at hsingle
            omega
          | binary rll rlr =>
            rw [hruleRL] at hwrl
            obtain ⟨hrll_lt, hrlr_lt, -, hrlh, -, -, hrll_rlr, hrlr_rll⟩ := hwrl
            have hrll := Nat.lt_trans hrll_lt hrl'
            have hrlr := Nat.lt_trans hrlr_lt hrl'
            have hvalRL := val_binary hwf hrl' hruleRL
            rw [symHeight_eq hrl'] at hrh hrl_rr hrr_rl hsingle
            dsimp only
            obtain ⟨hext1, hwf1, hv1, hsz1, hval1, hh1⟩ :=
              allocBinary_spec hwf hl hrll (by omega) (by omega)
            have hrlr1 := Nat.lt_of_lt_of_le hrlr hext1.1
            have hrr1 := Nat.lt_of_lt_of_le hrr hext1.1
            have hhrlr1 := symHeight_of_extends hext1 hrlr
            have hhrr1 := symHeight_of_extends hext1 hrr
            obtain ⟨hext2, hwf2, hv2, hsz2, hval2, hh2⟩ :=
              allocBinary_spec hwf1 hrlr1 hrr1 (by omega) (by omega)
            have hv12 := Nat.lt_of_lt_of_le hv1 hext2.1
            have hh12 := symHeight_of_extends hext2 hv1
            obtain ⟨hext3, hwf3, hv3, hsz3, hval3, hh3⟩ :=
              allocBinary_spec hwf2 hv12 hv2 (by omega) (by omega)
            refine ⟨extends_trans hext1 (extends_trans hext2 hext3), hwf3, hv3, ?_,
              by omega, by omega, fun _ h2 => by omega, by omega, by omega⟩
            rw [hval3, val_of_extends hwf1 hwf2 hext2 hv1, hval1, hval2,
              val_of_extends hwf hwf1 hext1 hrlr, val_of_extends hwf hwf1 hext1 hrr,
              hvalR, hvalRL]
            simp [List.append_assoc]
    · simp only [hright, ↓reduceIte]
      obtain ⟨hext1, hwf1, hv1, hsz1, hval1, hh1⟩ :=
        allocBinary_spec hwf hl hr (by omega) (by omega)
      exact ⟨hext1, hwf1, hv1, hval1, by omega, by omega, fun _ _ => hh1, by omega, by omega⟩

/-! ### Rytter's AVL-Grammar Concatenation (`lem:grammarconcat`, `main.tex:486-490`) -/

/-- Fuel-indexed AVL-grammar concatenation (`grammarConcatAux`).
Returns `(newG, mergedRootId, steps)`. -/
def grammarConcatAux :
    ℕ → GrammarPool α p → ℕ → ℕ → GrammarPool α p × ℕ × ℕ
  | 0, G, x, y => let a := G.allocBinary x y; (a.1, a.2, 1)
  | fuel + 1, G, x, y =>
    if G.symHeight y + 1 < G.symHeight x then
      match G.entries[x]? with
      | none => let a := G.allocBinary x y; (a.1, a.2, 1)
      | some ex =>
        match ex.rule with
        | .terminal _ => let a := G.allocBinary x y; (a.1, a.2, 1)
        | .binary xl xr =>
          let cRes := grammarConcatAux fuel G xr y
          let bRes := cRes.1.grammarBalance xl cRes.2.1
          (bRes.1, bRes.2.1, cRes.2.2 + bRes.2.2 + 1)
    else if G.symHeight x + 1 < G.symHeight y then
      match G.entries[y]? with
      | none => let a := G.allocBinary x y; (a.1, a.2, 1)
      | some ey =>
        match ey.rule with
        | .terminal _ => let a := G.allocBinary x y; (a.1, a.2, 1)
        | .binary yl yr =>
          let cRes := grammarConcatAux fuel G x yl
          let bRes := cRes.1.grammarBalance cRes.2.1 yr
          (bRes.1, bRes.2.1, cRes.2.2 + bRes.2.2 + 1)
    else
      let a := G.allocBinary x y; (a.1, a.2, 1)

/-- Rytter's AVL-grammar concatenation of two nonempty grammar roots `x` and `y`.
Runs in `O(|h(x) - h(y)| + 1)` time and creates `O(|h(x) - h(y)| + 1)` new symbols. -/
def grammarConcat (G : GrammarPool α p) (x y : ℕ) :
    GrammarPool α p × ℕ × ℕ :=
  grammarConcatAux (G.symHeight x + G.symHeight y + 1) G x y

private theorem grammarConcatAux_spec {enc : α → ZMod p} {b : ZMod p} :
    ∀ (fuel : ℕ) (G : GrammarPool α p) (x y : ℕ),
      WellFormed enc b G → x < G.entries.length → y < G.entries.length →
      G.symHeight x + G.symHeight y < fuel →
      let res := grammarConcatAux fuel G x y
      Extends G res.1 ∧ WellFormed enc b res.1 ∧ res.2.1 < res.1.entries.length ∧
        res.1.val res.2.1 = G.val x ++ G.val y ∧
        max (G.symHeight x) (G.symHeight y) ≤ res.1.symHeight res.2.1 ∧
        res.1.symHeight res.2.1 ≤ 1 + max (G.symHeight x) (G.symHeight y) ∧
        res.2.2 ≤ 4 * (G.symHeight x - G.symHeight y + (G.symHeight y - G.symHeight x)) + 1 ∧
        res.1.size ≤ G.size +
          3 * (G.symHeight x - G.symHeight y + (G.symHeight y - G.symHeight x)) + 1
  | 0, _, _, _, _, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, G, x, y, hwf, hx, hy, hfuel => by
    dsimp only [grammarConcatAux]
    by_cases hleft : G.symHeight y + 1 < G.symHeight x
    · simp only [hleft, ↓reduceIte, List.getElem?_eq_getElem hx]
      have hwx := hwf x hx
      dsimp only at hwx
      cases hruleX : (G.entries[x]'hx).rule with
      | terminal a =>
        rw [hruleX] at hwx
        rw [symHeight_eq hx, hwx.2.1] at hleft
        omega
      | binary xl xr =>
        rw [hruleX] at hwx
        obtain ⟨hxl_lt, hxr_lt, -, hxh, -, -, hxl_xr, hxr_xl⟩ := hwx
        have hxl := Nat.lt_trans hxl_lt hx
        have hxr := Nat.lt_trans hxr_lt hx
        have hvalX := val_binary hwf hx hruleX
        rw [symHeight_eq hx] at hleft hfuel ⊢
        dsimp only
        obtain ⟨hextC, hwfC, hvC, hvalC, hhC_lo, hhC_hi, htC, hszC⟩ :=
          grammarConcatAux_spec fuel G xr y hwf hxr hy (by omega)
        have hxlC := Nat.lt_of_lt_of_le hxl hextC.1
        have hhxlC := symHeight_of_extends hextC hxl
        obtain ⟨hextB, hwfB, hvB, hvalB, hhB_lo, hhB_hi, hhB_eq, htB, hszB⟩ :=
          grammarBalance_spec hwfC hxlC hvC (by omega) (by omega)
        have hlo : (G.entries[x]'hx).height ≤
            ((grammarConcatAux fuel G xr y).1.grammarBalance xl
              (grammarConcatAux fuel G xr y).2.1).1.symHeight
              ((grammarConcatAux fuel G xr y).1.grammarBalance xl
                (grammarConcatAux fuel G xr y).2.1).2.1 := by
          by_cases hdiff :
              (grammarConcatAux fuel G xr y).1.symHeight
                (grammarConcatAux fuel G xr y).2.1 ≤ G.symHeight xl + 1
          · have heq := hhB_eq (by omega) (by omega); omega
          · omega
        refine ⟨extends_trans hextC hextB, hwfB, hvB, ?_, by omega, by omega,
          by omega, by omega⟩
        rw [hvalB, val_of_extends hwf hwfC hextC hxl, hvalC, hvalX, List.append_assoc]
    · simp only [hleft, ↓reduceIte]
      by_cases hright : G.symHeight x + 1 < G.symHeight y
      · simp only [hright, ↓reduceIte, List.getElem?_eq_getElem hy]
        have hwy := hwf y hy
        dsimp only at hwy
        cases hruleY : (G.entries[y]'hy).rule with
        | terminal a =>
          rw [hruleY] at hwy
          rw [symHeight_eq hy, hwy.2.1] at hright
          omega
        | binary yl yr =>
          rw [hruleY] at hwy
          obtain ⟨hyl_lt, hyr_lt, -, hyh, -, -, hyl_yr, hyr_yl⟩ := hwy
          have hyl := Nat.lt_trans hyl_lt hy
          have hyr := Nat.lt_trans hyr_lt hy
          have hvalY := val_binary hwf hy hruleY
          rw [symHeight_eq hy] at hleft hright hfuel ⊢
          dsimp only
          obtain ⟨hextC, hwfC, hvC, hvalC, hhC_lo, hhC_hi, htC, hszC⟩ :=
            grammarConcatAux_spec fuel G x yl hwf hx hyl (by omega)
          have hyrC := Nat.lt_of_lt_of_le hyr hextC.1
          have hhyrC := symHeight_of_extends hextC hyr
          obtain ⟨hextB, hwfB, hvB, hvalB, hhB_lo, hhB_hi, hhB_eq, htB, hszB⟩ :=
            grammarBalance_spec hwfC hvC hyrC (by omega) (by omega)
          have hlo : (G.entries[y]'hy).height ≤
              ((grammarConcatAux fuel G x yl).1.grammarBalance
                (grammarConcatAux fuel G x yl).2.1 yr).1.symHeight
                ((grammarConcatAux fuel G x yl).1.grammarBalance
                  (grammarConcatAux fuel G x yl).2.1 yr).2.1 := by
            by_cases hdiff :
                (grammarConcatAux fuel G x yl).1.symHeight
                  (grammarConcatAux fuel G x yl).2.1 ≤ G.symHeight yr + 1
            · have heq := hhB_eq (by omega) (by omega); omega
            · omega
          refine ⟨extends_trans hextC hextB, hwfB, hvB, ?_, by omega, by omega,
            by omega, by omega⟩
          rw [hvalB, hvalC, val_of_extends hwf hwfC hextC hyr, hvalY, List.append_assoc]
      · simp only [hright, ↓reduceIte]
        obtain ⟨hextA, hwfA, hvA, hszA, hvalA, hhA⟩ :=
          allocBinary_spec hwf hx hy (by omega) (by omega)
        exact ⟨hextA, hwfA, hvA, hvalA, by omega, by omega, by omega, by omega⟩

theorem grammarConcat_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {x y : ℕ}
    (hx : x < G.entries.length) (hy : y < G.entries.length) :
    let res := G.grammarConcat x y
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ res.2.1 < res.1.entries.length ∧
      res.1.val res.2.1 = G.val x ++ G.val y ∧
      max (G.symHeight x) (G.symHeight y) ≤ res.1.symHeight res.2.1 ∧
      res.1.symHeight res.2.1 ≤ 1 + max (G.symHeight x) (G.symHeight y) ∧
      res.2.2 ≤ 4 * (G.symHeight x - G.symHeight y + (G.symHeight y - G.symHeight x)) + 1 ∧
      res.1.size ≤ G.size +
        3 * (G.symHeight x - G.symHeight y + (G.symHeight y - G.symHeight x)) + 1 :=
  grammarConcatAux_spec (G.symHeight x + G.symHeight y + 1) G x y hwf hx hy (Nat.lt_succ_self _)

/-- Concatenation for possibly-empty AVL grammar roots (`Option ℕ`). -/
def grammarConcatOpt (G : GrammarPool α p) :
    Option ℕ → Option ℕ → GrammarPool α p × Option ℕ × ℕ
  | none, y => (G, y, 1)
  | x, none => (G, x, 1)
  | some x, some y =>
    let res := G.grammarConcat x y
    (res.1, some res.2.1, res.2.2)

theorem grammarConcatOpt_none_left (G : GrammarPool α p) (y : Option ℕ) :
    G.grammarConcatOpt none y = (G, y, 1) := by
  simp [grammarConcatOpt]

theorem grammarConcatOpt_some_some (G : GrammarPool α p) (x y : ℕ) :
    G.grammarConcatOpt (some x) (some y) =
      let res := G.grammarConcat x y
      (res.1, some res.2.1, res.2.2) := by
  simp [grammarConcatOpt]

theorem grammarConcatOpt_height_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {x y : Option ℕ} (hx : ValidRoot G x) (hy : ValidRoot G y) :
    let res := G.grammarConcatOpt x y
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2.1 ∧
      res.1.valOpt res.2.1 = G.valOpt x ++ G.valOpt y ∧
      max (G.optHeight x) (G.optHeight y) ≤ res.1.optHeight res.2.1 ∧
      res.1.optHeight res.2.1 ≤ 1 + max (G.optHeight x) (G.optHeight y) ∧
      res.2.2 ≤ 4 * (G.optHeight x - G.optHeight y + (G.optHeight y - G.optHeight x)) + 1 ∧
      res.1.size ≤ G.size +
        3 * (G.optHeight x - G.optHeight y + (G.optHeight y - G.optHeight x)) + 1 := by
  cases x with
  | none =>
    simp only [grammarConcatOpt, valOpt_none, List.nil_append, optHeight_none]
    exact ⟨extends_refl G, hwf, hy, trivial, by omega, by omega, by omega, by omega⟩
  | some ix =>
    cases y with
    | none =>
      simp only [grammarConcatOpt, valOpt_none, List.append_nil, optHeight_none]
      exact ⟨extends_refl G, hwf, hx, trivial, by omega, by omega, by omega, by omega⟩
    | some iy =>
      simp only [grammarConcatOpt, valOpt_some, optHeight_some]
      obtain ⟨hext, hwf', hv, hval, hlo, hhi, ht, hsz⟩ := grammarConcat_spec hwf hx hy
      exact ⟨hext, hwf', hv, hval, by omega, by omega, by omega, by omega⟩

theorem grammarConcatOpt_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {x y : Option ℕ} (hx : ValidRoot G x) (hy : ValidRoot G y) :
    let res := G.grammarConcatOpt x y
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2.1 ∧
      res.1.valOpt res.2.1 = G.valOpt x ++ G.valOpt y ∧
      res.2.2 ≤ 13 * log1 (G.optLen x + G.optLen y) ∧
      res.1.size ≤ G.size + 10 * log1 (G.optLen x + G.optLen y) := by
  obtain ⟨hext, hwf', hv, hval, -, -, ht, hsz⟩ := grammarConcatOpt_height_spec hwf hx hy
  have hhx := optHeight_le_three_mul_log1 hwf hx
  have hhy := optHeight_le_three_mul_log1 hwf hy
  have hlogx := log1_mono (Nat.le_add_right (G.optLen x) (G.optLen y))
  have hlogy := log1_mono (Nat.le_add_left (G.optLen y) (G.optLen x))
  have h1 := one_le_log1 (G.optLen x + G.optLen y)
  exact ⟨hext, hwf', hv, hval, by omega, by omega⟩

/-! ### AVL-Grammar Splitting (`lem:grammarsplit`, `main.tex:508-512`) -/

/-- Fuel-indexed AVL-grammar split (`grammarSplitAux`).
Returns `(newG, leftRoot, rightRoot, steps)`. -/
def grammarSplitAux :
    ℕ → GrammarPool α p → Option ℕ → ℕ → GrammarPool α p × Option ℕ × Option ℕ × ℕ
  | 0, G, _, _ => (G, none, none, 1)
  | _, G, none, _ => (G, none, none, 1)
  | fuel + 1, G, some id, i =>
    match G.entries[id]? with
    | none => (G, none, none, 1)
    | some e =>
      match e.rule with
      | .terminal _ =>
        if i = 0 then (G, none, some id, 1) else (G, some id, none, 1)
      | .binary l r =>
        let lsz := G.symLen l
        if i ≤ lsz then
          let sRes := grammarSplitAux fuel G (some l) i
          let cRes := sRes.1.grammarConcatOpt sRes.2.2.1 (some r)
          (cRes.1, sRes.2.1, cRes.2.1, sRes.2.2.2 + cRes.2.2 + 1)
        else
          let sRes := grammarSplitAux fuel G (some r) (i - lsz)
          let cRes := sRes.1.grammarConcatOpt (some l) sRes.2.1
          (cRes.1, cRes.2.1, sRes.2.2.1, sRes.2.2.2 + cRes.2.2 + 1)

/-- AVL-grammar split of `root` at position `i` (`lem:grammarsplit`, `main.tex:508-512`).
Returns `(newG, leftRoot, rightRoot, steps)` in `O(log n)` time and `O(log n)` new symbols. -/
def grammarSplit (G : GrammarPool α p)
    (root : Option ℕ) (i : ℕ) : GrammarPool α p × Option ℕ × Option ℕ × ℕ :=
  grammarSplitAux (G.optHeight root + 1) G root i

/-- Telescoping potential invariant for `grammarSplit` matching Rytter's bitonic-height analysis:
`time ≤ 6 * oh(X) + 4 * oh(L) + 4 * oh(R) + 1` and
`newSymbols ≤ 4 * oh(X) + 3 * oh(L) + 3 * oh(R)`. -/
private theorem grammarSplitAux_potential {enc : α → ZMod p} {b : ZMod p} :
    ∀ (fuel : ℕ) (G : GrammarPool α p) (root : Option ℕ) (i : ℕ),
      WellFormed enc b G → ValidRoot G root → G.optHeight root < fuel →
      let res := grammarSplitAux fuel G root i
      Extends G res.1 ∧ WellFormed enc b res.1 ∧
        ValidRoot res.1 res.2.1 ∧ ValidRoot res.1 res.2.2.1 ∧
        res.1.valOpt res.2.1 = (G.valOpt root).take i ∧
        res.1.valOpt res.2.2.1 = (G.valOpt root).drop i ∧
        res.1.optHeight res.2.1 ≤ G.optHeight root ∧
        res.1.optHeight res.2.2.1 ≤ G.optHeight root ∧
        res.2.2.2 ≤ 6 * G.optHeight root + 4 * res.1.optHeight res.2.1 +
          4 * res.1.optHeight res.2.2.1 + 1 ∧
        res.1.size ≤ G.size + 4 * G.optHeight root + 3 * res.1.optHeight res.2.1 +
          3 * res.1.optHeight res.2.2.1
  | 0, _, _, _, _, _, hfuel => absurd hfuel (Nat.not_lt_zero _)
  | _ + 1, G, none, _, hwf, _, _ => by
    simp only [grammarSplitAux, valOpt_none, List.take_nil, List.drop_nil, optHeight_none]
    exact ⟨extends_refl G, hwf, trivial, trivial, trivial, trivial, le_rfl, le_rfl,
      by omega, by omega⟩
  | fuel + 1, G, some id, i, hwf, hv, hfuel => by
    have hid : id < G.entries.length := hv
    have hw := hwf id hid
    dsimp only at hw
    simp only [grammarSplitAux, List.getElem?_eq_getElem hid]
    cases hrule : (G.entries[id]'hid).rule with
    | terminal a =>
      rw [hrule] at hw
      have hvalT := val_terminal hwf hid hrule
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte, valOpt_none, valOpt_some, hvalT, List.take_zero, List.drop_zero,
          optHeight_none, optHeight_some]
        exact ⟨extends_refl G, hwf, trivial, hid, trivial, trivial, by omega, le_rfl,
          by omega, by omega⟩
      · simp only [hi0, ↓reduceIte, valOpt_none, valOpt_some, hvalT, optHeight_none,
          optHeight_some]
        refine ⟨extends_refl G, hwf, hid, trivial, ?_, ?_, le_rfl, by omega,
          by omega, by omega⟩
        · rw [List.take_of_length_le (by simp; omega)]
        · rw [List.drop_eq_nil_of_le (by simp; omega)]
    | binary l r =>
      rw [hrule] at hw
      obtain ⟨hl_lt, hr_lt, -, hh, -, -, hbl, hbr⟩ := hw
      have hl := Nat.lt_trans hl_lt hid
      have hr := Nat.lt_trans hr_lt hid
      have hvalB := val_binary hwf hid hrule
      have hllen := (symFields_spec hwf hl).1
      have hoh : G.optHeight (some id) = 1 + max (G.optHeight (some l)) (G.optHeight (some r)) := by
        simp only [optHeight_some, symHeight_eq hid, hh]; omega
      dsimp only
      by_cases hle : i ≤ G.symLen l
      · simp only [hle, ↓reduceIte]
        obtain ⟨hextS, hwfS, hvL, hvM, hvalL, hvalM, hhL, hhM, htS, hszS⟩ :=
          grammarSplitAux_potential fuel G (some l) i hwf hl (by omega)
        have hvrS : ValidRoot (grammarSplitAux fuel G (some l) i).1 (some r) :=
          Nat.lt_of_lt_of_le hr hextS.1
        have hhrS := optHeight_of_extends hextS (r := some r) hr
        obtain ⟨hextC, hwfC, hvR, hvalR, hhR_lo, hhR_hi, htC, hszC⟩ :=
          grammarConcatOpt_height_spec hwfS hvM hvrS
        have hvLC := validRoot_of_extends hextC hvL
        have hhLC := optHeight_of_extends hextC hvL
        have htake : (G.valOpt (some id)).take i = (G.valOpt (some l)).take i := by
          simp only [valOpt_some, hvalB]
          rw [List.take_append_of_le_length (by omega)]
        have hdrop : (G.valOpt (some id)).drop i =
            (G.valOpt (some l)).drop i ++ G.valOpt (some r) := by
          simp only [valOpt_some, hvalB]
          rw [List.drop_append_of_le_length (by omega)]
        have hbal_oh : G.optHeight (some l) ≤ G.optHeight (some r) + 1 := by
          simp only [optHeight_some]; omega
        refine ⟨extends_trans hextS hextC, hwfC, hvLC, hvR, ?_, ?_, by omega, by omega,
          by omega, by omega⟩
        · rw [valOpt_of_extends hwfS hwfC hextC hvL, hvalL, htake]
        · rw [hvalR, hvalM, valOpt_of_extends hwf hwfS hextS (r := some r) hr, hdrop]
      · simp only [hle, ↓reduceIte]
        obtain ⟨hextS, hwfS, hvM, hvR, hvalM, hvalR, hhM, hhR, htS, hszS⟩ :=
          grammarSplitAux_potential fuel G (some r) (i - G.symLen l) hwf hr (by omega)
        have hvlS : ValidRoot (grammarSplitAux fuel G (some r) (i - G.symLen l)).1 (some l) :=
          Nat.lt_of_lt_of_le hl hextS.1
        have hhlS := optHeight_of_extends hextS (r := some l) hl
        obtain ⟨hextC, hwfC, hvL, hvalL, hhL_lo, hhL_hi, htC, hszC⟩ :=
          grammarConcatOpt_height_spec hwfS hvlS hvM
        have hvRC := validRoot_of_extends hextC hvR
        have hhRC := optHeight_of_extends hextC hvR
        have htake : (G.valOpt (some id)).take i =
            G.valOpt (some l) ++ (G.valOpt (some r)).take (i - G.symLen l) := by
          simp only [valOpt_some, hvalB]
          rw [List.take_append, List.take_of_length_le (by omega), hllen]
        have hdrop : (G.valOpt (some id)).drop i = (G.valOpt (some r)).drop (i - G.symLen l) := by
          simp only [valOpt_some, hvalB]
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hllen]
        have hbal_oh : G.optHeight (some r) ≤ G.optHeight (some l) + 1 := by
          simp only [optHeight_some]; omega
        refine ⟨extends_trans hextS hextC, hwfC, hvL, hvRC, ?_, ?_, by omega, by omega,
          by omega, by omega⟩
        · rw [hvalL, valOpt_of_extends hwf hwfS hextS (r := some l) hl, hvalM, htake]
        · rw [valOpt_of_extends hwfS hwfC hextC hvR, hvalR, hdrop]

theorem grammarSplit_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {root : Option ℕ} (hv : ValidRoot G root) (i : ℕ) :
    let res := G.grammarSplit root i
    Extends G res.1 ∧ WellFormed enc b res.1 ∧
      ValidRoot res.1 res.2.1 ∧ ValidRoot res.1 res.2.2.1 ∧
      res.1.valOpt res.2.1 = (G.valOpt root).take i ∧
      res.1.valOpt res.2.2.1 = (G.valOpt root).drop i ∧
      res.2.2.2 ≤ 43 * log1 (G.optLen root) ∧
      res.1.size ≤ G.size + 30 * log1 (G.optLen root) := by
  dsimp only [grammarSplit]
  obtain ⟨hext, hwf', hvL, hvR, hvalL, hvalR, hhL, hhR, ht, hsz⟩ :=
    grammarSplitAux_potential (G.optHeight root + 1) G root i hwf hv (Nat.lt_succ_self _)
  have hh := optHeight_le_three_mul_log1 hwf hv
  have h1 := one_le_log1 (G.optLen root)
  exact ⟨hext, hwf', hvL, hvR, hvalL, hvalR, by omega, by omega⟩

/-! ### Read-Only Rank Access (`0` New Symbols, `O(log n)` Time) -/

/-- Read-only rank access inside an AVL grammar (`0` new symbols, `O(log n)` worst-case time). -/
def grammarAccessAux (G : GrammarPool α p) : ℕ → Option ℕ → ℕ → Option α × ℕ
  | 0, _, _ => (none, 1)
  | _, none, _ => (none, 1)
  | fuel + 1, some id, i =>
    match G.entries[id]? with
    | none => (none, 1)
    | some e =>
      match e.rule with
      | .terminal a => if i = 0 then (some a, 1) else (none, 1)
      | .binary l r =>
        let lsz := G.symLen l
        if i < lsz then
          let res := grammarAccessAux G fuel (some l) i
          (res.1, res.2 + 1)
        else
          let res := grammarAccessAux G fuel (some r) (i - lsz)
          (res.1, res.2 + 1)

/-- Read-only rank access from root `root` at position `i`. -/
def grammarAccess (G : GrammarPool α p) (root : Option ℕ) (i : ℕ) : Option α × ℕ :=
  grammarAccessAux G (G.optHeight root + 1) root i

private theorem grammarAccessAux_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) :
    ∀ (fuel : ℕ) (root : Option ℕ) (i : ℕ),
      ValidRoot G root → G.optHeight root < fuel →
      let res := grammarAccessAux G fuel root i
      res.1 = (G.valOpt root)[i]? ∧ res.2 ≤ G.optHeight root + 1
  | 0, _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, none, _, _, _ => by simp [grammarAccessAux]
  | fuel + 1, some id, i, hv, hlt => by
    have hid : id < G.entries.length := hv
    have hw := hwf id hid
    dsimp only at hw
    simp only [grammarAccessAux, List.getElem?_eq_getElem hid]
    cases hrule : (G.entries[id]'hid).rule with
    | terminal a =>
      have hvalT := val_terminal hwf hid hrule
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0; simp [hvalT]
      · simp only [hi0, ↓reduceIte, valOpt_some, hvalT]
        refine ⟨?_, by omega⟩
        symm
        exact List.getElem?_eq_none (by simp; omega)
    | binary l r =>
      rw [hrule] at hw
      obtain ⟨hl_lt, hr_lt, -, hh, -, -, -, -⟩ := hw
      have hl := Nat.lt_trans hl_lt hid
      have hr := Nat.lt_trans hr_lt hid
      have hvalB := val_binary hwf hid hrule
      have hllen := (symFields_spec hwf hl).1
      have hoh : G.optHeight (some id) = 1 + max (G.optHeight (some l)) (G.optHeight (some r)) := by
        simp only [optHeight_some, symHeight_eq hid, hh]; omega
      dsimp only
      by_cases hlt_l : i < G.symLen l
      · simp only [hlt_l, ↓reduceIte]
        obtain ⟨hacc, ht⟩ := grammarAccessAux_spec hwf fuel (some l) i hl (by omega)
        refine ⟨?_, by omega⟩
        rw [hacc, valOpt_some, valOpt_some, hvalB, List.getElem?_append_left (by omega)]
      · simp only [hlt_l, ↓reduceIte]
        obtain ⟨hacc, ht⟩ :=
          grammarAccessAux_spec hwf fuel (some r) (i - G.symLen l) hr (by omega)
        refine ⟨?_, by omega⟩
        rw [hacc, valOpt_some, valOpt_some, hvalB, List.getElem?_append_right (by omega), hllen]

theorem grammarAccess_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {root : Option ℕ} (hv : ValidRoot G root) (i : ℕ) :
    let res := G.grammarAccess root i
    res.1 = (G.valOpt root)[i]? ∧ res.2 ≤ 4 * log1 (G.optLen root) := by
  dsimp only [grammarAccess]
  obtain ⟨hacc, ht⟩ :=
    grammarAccessAux_spec hwf (G.optHeight root + 1) root i hv (Nat.lt_succ_self _)
  have hh := optHeight_le_three_mul_log1 hwf hv
  have h1 := one_le_log1 (G.optLen root)
  exact ⟨hacc, by omega⟩

/-! ### Balanced Uncompressed AVL Grammar (`O(|s|)` Size for `cor:mininitial`) -/

/-- Build a balanced binary AVL grammar for a string `w` using at most `2 * |w|` symbols
(exact size `2 * |w| - 1` when `w ≠ []`) and exact height `Nat.clog 2 |w|`. -/
def buildBalancedGrammar (enc : α → ZMod p) (b : ZMod p) :
    GrammarPool α p → List α → GrammarPool α p × Option ℕ × ℕ
  | G, [] => (G, none, 1)
  | G, [a] =>
    let res := G.allocTerminal enc b a
    (res.1, some res.2, 1)
  | G, a :: b0 :: rest =>
    let w := a :: b0 :: rest
    let k := w.length / 2
    have hleft_lt : (w.take k).length < w.length := by
      rw [List.length_take]; simp only [k, w, List.length_cons]; omega
    have hright_lt : (w.drop k).length < w.length := by
      rw [List.length_drop]; simp only [k, w, List.length_cons]; omega
    let resL := buildBalancedGrammar enc b G (w.take k)
    let resR := buildBalancedGrammar enc b resL.1 (w.drop k)
    let cRes := resR.1.grammarConcatOpt resL.2.1 resR.2.1
    (cRes.1, cRes.2.1, resL.2.2 + resR.2.2 + cRes.2.2)
termination_by _ w => w.length

private theorem clog2_div_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) ∧
    Nat.clog 2 (n - n / 2) ≤ Nat.clog 2 (n / 2) + 1 ∧
    1 + max (Nat.clog 2 (n / 2)) (Nat.clog 2 (n - n / 2)) = Nat.clog 2 n := by
  have hle1 : n / 2 ≤ n - n / 2 := by omega
  have hle2 : n - n / 2 ≤ 2 * (n / 2) := by omega
  have h1 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 (n - n / 2) := Nat.clog_mono_right 2 hle1
  have h2 : Nat.clog 2 (n - n / 2) ≤ Nat.clog 2 (n / 2) + 1 := by
    calc Nat.clog 2 (n - n / 2)
        ≤ Nat.clog 2 (2 * (n / 2)) := Nat.clog_mono_right 2 hle2
      _ ≤ Nat.clog 2 (n / 2) + 1 := by
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) (n / 2))
  have h3 : 1 + Nat.clog 2 (n - n / 2) = Nat.clog 2 n := by
    have hdiv : (n + 2 - 1) / 2 = n - n / 2 := by omega
    rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n), hdiv]
    omega
  omega

theorem buildBalancedGrammar_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) (w : List α) :
    let res := G.buildBalancedGrammar enc b w
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2.1 ∧
      res.1.valOpt res.2.1 = w ∧
      (∀ (id : ℕ), res.2.1 = some id → res.1.symHeight id = Nat.clog 2 w.length) ∧
      (w ≠ [] → ∃ id, res.2.1 = some id) ∧
      res.1.size ≤ G.size + (2 * w.length - 1) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w G with
  | ind n ih =>
    cases w with
    | nil =>
      have hn0 : n = 0 := by simpa using hn.symm
      subst hn0
      simp only [buildBalancedGrammar]
      exact ⟨extends_refl G, hwf, trivial, valOpt_none G, (fun _ h => nomatch h),
        (fun h => absurd rfl h), Nat.le_add_right _ _⟩
    | cons a rest =>
      cases rest with
      | nil =>
        have hn1 : n = 1 := by simpa using hn.symm
        subst hn1
        simp only [buildBalancedGrammar]
        obtain ⟨hext, hwf', hv, hsz, hval, hh, -⟩ := allocTerminal_spec hwf a
        refine ⟨hext, hwf', hv, by simp [hval], ?_, (fun _ => ⟨_, rfl⟩), by omega⟩
        intro id hid
        cases hid
        simp [hh]
      | cons b0 rest2 =>
        let w := a :: b0 :: rest2
        have hwlen : w.length = n := hn
        have hn2 : 2 ≤ n := by rw [← hwlen]; simp [w]
        have hlenL : (w.take (w.length / 2)).length = n / 2 := by
          rw [List.length_take, hwlen]; omega
        have hlenR : (w.drop (w.length / 2)).length = n - n / 2 := by
          rw [List.length_drop, hwlen]
        obtain ⟨hextL, hwfL, hvL, hvalL, hhL, hneL, hszL⟩ :=
          ih (n / 2) (by omega) hwf (w.take (w.length / 2)) hlenL
        obtain ⟨hextR, hwfR, hvR, hvalR, hhR, hneR, hszR⟩ :=
          ih (n - n / 2) (by omega) hwfL (w.drop (w.length / 2)) hlenR
        obtain ⟨idL, hidL⟩ := hneL (by intro h; rw [h, List.length_nil] at hlenL; omega)
        obtain ⟨idR, hidR⟩ := hneR (by intro h; rw [h, List.length_nil] at hlenR; omega)
        set resL := G.buildBalancedGrammar enc b (w.take (w.length / 2)) with hresL_def
        set resR := resL.1.buildBalancedGrammar enc b (w.drop (w.length / 2)) with hresR_def
        have hvL_id : idL < resL.1.entries.length := by rw [hidL] at hvL; exact hvL
        have hvR_id : idR < resR.1.entries.length := by rw [hidR] at hvR; exact hvR
        have hvLR : idL < resR.1.entries.length := Nat.lt_of_lt_of_le hvL_id hextR.1
        have hhL_eq : resR.1.symHeight idL = Nat.clog 2 (n / 2) := by
          rw [symHeight_of_extends hextR hvL_id, hhL idL hidL]
        have hhR_eq : resR.1.symHeight idR = Nat.clog 2 (n - n / 2) := hhR idR hidR
        obtain ⟨hcl1, hcl2, hcl3⟩ := clog2_div_two n hn2
        have hconcat_eq :
            resR.1.grammarConcatOpt (some idL) (some idR) =
            let aRes := resR.1.allocBinary idL idR
            (aRes.1, some aRes.2, 1) := by
          simp only [grammarConcatOpt, grammarConcat, grammarConcatAux]
          have h1 : ¬(resR.1.symHeight idR + 1 < resR.1.symHeight idL) := by omega
          have h2 : ¬(resR.1.symHeight idL + 1 < resR.1.symHeight idR) := by omega
          simp only [h1, h2, ↓reduceIte]
        obtain ⟨hextA, hwfA, hvA, hszA, hvalA, hhA⟩ :=
          allocBinary_spec hwfR hvLR hvR_id (by omega) (by omega)
        have hunfold : G.buildBalancedGrammar enc b w =
            let cRes := resR.1.grammarConcatOpt resL.2.1 resR.2.1
            (cRes.1, cRes.2.1, resL.2.2 + resR.2.2 + cRes.2.2) := by
          conv_lhs => unfold buildBalancedGrammar
        dsimp only
        rw [hunfold]
        dsimp only
        rw [hidL, hidR, hconcat_eq]
        dsimp only
        refine ⟨extends_trans hextL (extends_trans hextR hextA), hwfA, hvA, ?_, ?_,
          (fun _ => ⟨_, rfl⟩), by omega⟩
        · rw [valOpt_some, hvalA, val_of_extends hwfL hwfR hextR hvL_id]
          have hL' : resL.1.val idL = w.take (w.length / 2) := by simpa [hidL] using hvalL
          have hR' : resR.1.val idR = w.drop (w.length / 2) := by simpa [hidR] using hvalR
          rw [hL', hR', List.take_append_drop]
        · intro id hid_eq
          cases hid_eq
          rw [hhA, hhL_eq, hhR_eq, hcl3]

end GrammarPool

/-! ### Headline Section 5.1 Lemmas (`lem:grammarconcat`, `lem:grammarsplit`) -/

/-- **Lemma 5 (`lem:grammarconcat`, `main.tex:486-490`)**: given two AVL grammar roots `x` and `y`
deriving strings of total length `n`, one can create an AVL grammar root for `val(x) ++ val(y)` in
`O(log n)` worst-case time using `O(log n)` new symbols, leaving all existing grammar symbols
completely unmodified. -/
theorem lemma_grammarconcat {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (G : GrammarPool α p) (x y : Option ℕ),
        G.WellFormed enc b → G.ValidRoot x → G.ValidRoot y →
        let res := G.grammarConcatOpt x y
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧ res.1.ValidRoot res.2.1 ∧
          (∀ oldRoot, G.ValidRoot oldRoot → res.1.valOpt oldRoot = G.valOpt oldRoot) ∧
          res.1.valOpt res.2.1 = G.valOpt x ++ G.valOpt y ∧
          res.2.2 ≤ C * log1 (G.optLen x + G.optLen y) ∧
          res.1.size - G.size ≤ C * log1 (G.optLen x + G.optLen y) := by
  refine ⟨13, by decide, fun G x y hwf hx hy => ?_⟩
  obtain ⟨hext, hwf', hv, hval, ht, hsz⟩ := GrammarPool.grammarConcatOpt_spec hwf hx hy
  exact ⟨hext, hwf', hv,
    fun oldRoot hold => GrammarPool.valOpt_of_extends hwf hwf' hext hold,
    hval, ht, by omega⟩

/-- **Lemma 6 (`lem:grammarsplit`, `main.tex:508-512`)**: given an AVL grammar root `x` deriving a
string of length `n` and any `0 ≤ i ≤ n`, one can create AVL grammar roots for `val(x).take i` and
`val(x).drop i` in `O(log n)` worst-case time using `O(log n)` new symbols, leaving the input
grammar completely unmodified. -/
theorem lemma_grammarsplit {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (G : GrammarPool α p) (root : Option ℕ) (i : ℕ),
        G.WellFormed enc b → G.ValidRoot root →
        let res := G.grammarSplit root i
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidRoot res.2.1 ∧ res.1.ValidRoot res.2.2.1 ∧
          (∀ oldRoot, G.ValidRoot oldRoot → res.1.valOpt oldRoot = G.valOpt oldRoot) ∧
          res.1.valOpt res.2.1 = (G.valOpt root).take i ∧
          res.1.valOpt res.2.2.1 = (G.valOpt root).drop i ∧
          res.2.2.2 ≤ C * log1 (G.optLen root) ∧
          res.1.size - G.size ≤ C * log1 (G.optLen root) := by
  refine ⟨43, by decide, fun G root i hwf hv => ?_⟩
  obtain ⟨hext, hwf', hvL, hvR, hvalL, hvalR, ht, hsz⟩ := GrammarPool.grammarSplit_spec hwf hv i
  exact ⟨hext, hwf', hvL, hvR,
    fun oldRoot hold => GrammarPool.valOpt_of_extends hwf hwf' hext hold,
    hvalL, hvalR, ht, by omega⟩

end Papers.arxiv_2607_01580
