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

public import Papers.arxiv_2607_01580.AVLGrammar.Rytter

/-!
# Fully Persistent Grammar-Compressed Dynamic LCE (Section 5.2)

This module builds on `AVLGrammar.Core` and `AVLGrammar.Rytter` to formalize Section 5.2 of
`arXiv:2607.01580`:

* Functional grammar updates (`grammarAccess`, `grammarInsertChar`, `grammarDeleteChar`,
  `grammarSubstChar`, `grammarExtract`, `buildBalancedGrammar`) in `O(log n)` worst-case time and
  `O(log n)` new permanent symbols while keeping all prior symbols immutable.
* Non-destructive equality (`grammarEqual`) and LCE (`grammarLce`) queries via `FPSeqFamily`,
  creating `0` permanent symbols and `O(log n)` / `O(log n + log² ℓ)` temporary symbols w.h.p.
* Full-persistence version DAG (`PersistentGrammarState`, `GrammarUpdateOp`) starting from any
  initial AVL grammar of size `g_0`.
* **Theorem 4 (`thm:grammarpersistent`, `main.tex:543-547`)**: fully persistent grammar-compressed
  dynamic LCE with `O(g_0 + I + U log n_max)` permanent grammar size.
* **Corollary 2 (`cor:mininitial`, `main.tex:558-561`)**: choosing the smaller of the uncompressed
  balanced AVL grammar (`O(n_0)`) and Rytter's LZ77 AVL grammar (`O(z_0 log n_0)`) achieves
  initial size `O(min {n_0, z_0 log n_0})` and permanent size
  `O(min {n_0, z_0 log n_0} + I + U log n_max)`.

## Main definitions

* `Papers.arxiv_2607_01580.grammarEqual`, `Papers.arxiv_2607_01580.grammarLce`
* `Papers.arxiv_2607_01580.PersistentGrammarState`,
  `Papers.arxiv_2607_01580.GrammarUpdateOp`
* `Papers.arxiv_2607_01580.minInitialGrammar`

## Main results

* `Papers.arxiv_2607_01580.theorem_grammarpersistent`
* `Papers.arxiv_2607_01580.corollary_mininitial`
* `Papers.arxiv_2607_01580.corollary_mininitial_parse`
-/

public section

namespace Papers.arxiv_2607_01580

open scoped ENNReal
open Cslib.Probability
open Cslib.Algorithms.Lean.LempelZiv

namespace GrammarPool

variable {α : Type*} {p : ℕ}

/-! ### Functional Single-Character and Substring Updates -/

/-- Persistent character insertion in an AVL grammar (`s.take i ++ a :: s.drop i`). -/
def grammarInsertChar (enc : α → ZMod p) (b : ZMod p) (G : GrammarPool α p)
    (root : Option ℕ) (i : ℕ) (a : α) : GrammarPool α p × Option ℕ × ℕ :=
  let sRes := G.grammarSplit root i
  let aRes := sRes.1.allocTerminal enc b a
  let c1 := aRes.1.grammarConcatOpt sRes.2.1 (some aRes.2)
  let c2 := c1.1.grammarConcatOpt c1.2.1 sRes.2.2.1
  (c2.1, c2.2.1, sRes.2.2.2 + 1 + c1.2.2 + c2.2.2)

theorem grammarInsertChar_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {root : Option ℕ} (hv : ValidRoot G root) (i : ℕ) (a : α) :
    let res := G.grammarInsertChar enc b root i a
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2.1 ∧
      res.1.valOpt res.2.1 = (G.valOpt root).take i ++ a :: (G.valOpt root).drop i ∧
      res.2.2 ≤ 96 * log1 (G.optLen root) ∧
      res.1.size ≤ G.size + 1 + 70 * log1 (G.optLen root) := by
  dsimp only [grammarInsertChar]
  obtain ⟨hextS, hwfS, hvL, hvR, hvalL, hvalR, htS, hszS⟩ := grammarSplit_spec hwf hv i
  set sRes := G.grammarSplit root i
  obtain ⟨hextA, hwfA, hvA, hszA, hvalA, -, hlenA⟩ := allocTerminal_spec hwfS a
  set aRes := sRes.1.allocTerminal enc b a
  have hvLA := validRoot_of_extends hextA hvL
  obtain ⟨hextC1, hwfC1, hvC1, hvalC1, htC1, hszC1⟩ :=
    grammarConcatOpt_spec hwfA hvLA (y := some aRes.2) (validRoot_some_iff.mpr hvA)
  set c1 := aRes.1.grammarConcatOpt sRes.2.1 (some aRes.2)
  have hextSR : Extends sRes.1 c1.1 := extends_trans hextA hextC1
  have hvRC1 := validRoot_of_extends hextSR hvR
  obtain ⟨hextC2, hwfC2, hvC2, hvalC2, htC2, hszC2⟩ :=
    grammarConcatOpt_spec hwfC1 hvC1 hvRC1
  have hlenRoot := optLen_eq_valOpt_length hwf hv
  have hlenL : aRes.1.optLen sRes.2.1 = ((G.valOpt root).take i).length := by
    rw [optLen_of_extends hextA hvL, optLen_eq_valOpt_length hwfS hvL, hvalL]
  have hval_c1 : c1.1.valOpt c1.2.1 = (G.valOpt root).take i ++ [a] := by
    rw [hvalC1, valOpt_of_extends hwfS hwfA hextA hvL, hvalL, valOpt_some, hvalA]
  have hlen_c1 : c1.1.optLen c1.2.1 = ((G.valOpt root).take i).length + 1 := by
    rw [optLen_eq_valOpt_length hwfC1 hvC1, hval_c1, List.length_append, List.length_singleton]
  have hlen_r : c1.1.optLen sRes.2.2.1 = ((G.valOpt root).drop i).length := by
    rw [optLen_of_extends hextSR hvR, optLen_eq_valOpt_length hwfS hvR, hvalR]
  have hlog1_step := log1_add_one_le (G.optLen root)
  have h1 := one_le_log1 (G.optLen root)
  have hlogC1 : log1 (aRes.1.optLen sRes.2.1 + aRes.1.optLen (some aRes.2)) ≤
      log1 (G.optLen root + 1) := by
    apply log1_mono
    rw [hlenL, optLen_some, hlenA, hlenRoot, List.length_take]; omega
  have hlogC2 : log1 (c1.1.optLen c1.2.1 + c1.1.optLen sRes.2.2.1) ≤
      log1 (G.optLen root + 1) := by
    apply log1_mono
    rw [hlen_c1, hlen_r, hlenRoot, List.length_take, List.length_drop]; omega
  refine ⟨extends_trans hextS (extends_trans hextSR hextC2), hwfC2, hvC2, ?_,
    by omega, by omega⟩
  rw [hvalC2, hval_c1, valOpt_of_extends hwfS hwfC1 hextSR hvR, hvalR, List.append_assoc,
    List.singleton_append]

/-- Persistent character deletion in an AVL grammar (`s.take i ++ s.drop (i + 1)`). -/
def grammarDeleteChar (G : GrammarPool α p) (root : Option ℕ) (i : ℕ) :
    GrammarPool α p × Option ℕ × ℕ :=
  let s1 := G.grammarSplit root i
  let s2 := s1.1.grammarSplit s1.2.2.1 1
  let cRes := s2.1.grammarConcatOpt s1.2.1 s2.2.2.1
  (cRes.1, cRes.2.1, s1.2.2.2 + s2.2.2.2 + cRes.2.2)

theorem grammarDeleteChar_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {root : Option ℕ} (hv : ValidRoot G root) (i : ℕ) :
    let res := G.grammarDeleteChar root i
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2.1 ∧
      res.1.valOpt res.2.1 = (G.valOpt root).take i ++ (G.valOpt root).drop (i + 1) ∧
      res.2.2 ≤ 99 * log1 (G.optLen root) ∧
      res.1.size ≤ G.size + 70 * log1 (G.optLen root) := by
  dsimp only [grammarDeleteChar]
  obtain ⟨hext1, hwf1, hvL, hvR1, hvalL, hvalR1, ht1, hsz1⟩ := grammarSplit_spec hwf hv i
  set s1 := G.grammarSplit root i
  obtain ⟨hext2, hwf2, -, hvR2, -, hvalR2, ht2, hsz2⟩ := grammarSplit_spec hwf1 hvR1 1
  set s2 := s1.1.grammarSplit s1.2.2.1 1
  have hvL2 := validRoot_of_extends hext2 hvL
  obtain ⟨hextC, hwfC, hvC, hvalC, htC, hszC⟩ := grammarConcatOpt_spec hwf2 hvL2 hvR2
  have hlenRoot := optLen_eq_valOpt_length hwf hv
  have hlogR1 : log1 (s1.1.optLen s1.2.2.1) ≤ log1 (G.optLen root) := by
    apply log1_mono
    rw [optLen_eq_valOpt_length hwf1 hvR1, hvalR1, hlenRoot, List.length_drop]; omega
  have hlogSum : log1 (s2.1.optLen s1.2.1 + s2.1.optLen s2.2.2.1) ≤ log1 (G.optLen root) := by
    apply log1_mono
    rw [optLen_of_extends hext2 hvL, optLen_eq_valOpt_length hwf1 hvL, hvalL,
      optLen_eq_valOpt_length hwf2 hvR2, hvalR2, hvalR1, List.drop_drop, hlenRoot,
      List.length_take, List.length_drop]
    omega
  refine ⟨extends_trans hext1 (extends_trans hext2 hextC), hwfC, hvC, ?_, by omega, by omega⟩
  rw [hvalC, valOpt_of_extends hwf1 hwf2 hext2 hvL, hvalL, hvalR2, hvalR1, List.drop_drop,
    Nat.add_comm]

/-- Persistent character substitution in an AVL grammar (`s.take i ++ a :: s.drop (i + 1)`). -/
def grammarSubstChar (enc : α → ZMod p) (b : ZMod p) (G : GrammarPool α p)
    (root : Option ℕ) (i : ℕ) (a : α) : GrammarPool α p × Option ℕ × ℕ :=
  let s1 := G.grammarSplit root i
  let s2 := s1.1.grammarSplit s1.2.2.1 1
  let aRes := s2.1.allocTerminal enc b a
  let c1 := aRes.1.grammarConcatOpt s1.2.1 (some aRes.2)
  let c2 := c1.1.grammarConcatOpt c1.2.1 s2.2.2.1
  (c2.1, c2.2.1, s1.2.2.2 + s2.2.2.2 + 1 + c1.2.2 + c2.2.2)

theorem grammarSubstChar_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {root : Option ℕ} (hv : ValidRoot G root) (i : ℕ) (a : α) :
    let res := G.grammarSubstChar enc b root i a
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2.1 ∧
      res.1.valOpt res.2.1 = (G.valOpt root).take i ++ a :: (G.valOpt root).drop (i + 1) ∧
      res.2.2 ≤ 139 * log1 (G.optLen root) ∧
      res.1.size ≤ G.size + 1 + 100 * log1 (G.optLen root) := by
  dsimp only [grammarSubstChar]
  obtain ⟨hext1, hwf1, hvL, hvR1, hvalL, hvalR1, ht1, hsz1⟩ := grammarSplit_spec hwf hv i
  set s1 := G.grammarSplit root i
  obtain ⟨hext2, hwf2, -, hvR2, -, hvalR2, ht2, hsz2⟩ := grammarSplit_spec hwf1 hvR1 1
  set s2 := s1.1.grammarSplit s1.2.2.1 1
  obtain ⟨hextA, hwfA, hvA, hszA, hvalA, -, hlenA⟩ := allocTerminal_spec hwf2 a
  set aRes := s2.1.allocTerminal enc b a
  have hvLA := validRoot_of_extends (extends_trans hext2 hextA) hvL
  obtain ⟨hextC1, hwfC1, hvC1, hvalC1, htC1, hszC1⟩ :=
    grammarConcatOpt_spec hwfA hvLA (y := some aRes.2) (validRoot_some_iff.mpr hvA)
  set c1 := aRes.1.grammarConcatOpt s1.2.1 (some aRes.2)
  have hext2C1 : Extends s2.1 c1.1 := extends_trans hextA hextC1
  have hvR2C1 := validRoot_of_extends hext2C1 hvR2
  obtain ⟨hextC2, hwfC2, hvC2, hvalC2, htC2, hszC2⟩ :=
    grammarConcatOpt_spec hwfC1 hvC1 hvR2C1
  have hlenRoot := optLen_eq_valOpt_length hwf hv
  have hval_c1 : c1.1.valOpt c1.2.1 = (G.valOpt root).take i ++ [a] := by
    rw [hvalC1, valOpt_of_extends hwf1 hwfA (extends_trans hext2 hextA) hvL, hvalL,
      valOpt_some, hvalA]
  have hlogR1 : log1 (s1.1.optLen s1.2.2.1) ≤ log1 (G.optLen root) := by
    apply log1_mono
    rw [optLen_eq_valOpt_length hwf1 hvR1, hvalR1, hlenRoot, List.length_drop]; omega
  have hlog1_step := log1_add_one_le (G.optLen root)
  have h1 := one_le_log1 (G.optLen root)
  have hlogC1 : log1 (aRes.1.optLen s1.2.1 + aRes.1.optLen (some aRes.2)) ≤
      log1 (G.optLen root + 1) := by
    apply log1_mono
    rw [optLen_of_extends (extends_trans hext2 hextA) hvL, optLen_eq_valOpt_length hwf1 hvL,
      hvalL, optLen_some, hlenA, hlenRoot, List.length_take]
    omega
  have hlogC2 : log1 (c1.1.optLen c1.2.1 + c1.1.optLen s2.2.2.1) ≤
      log1 (G.optLen root + 1) := by
    apply log1_mono
    rw [optLen_eq_valOpt_length hwfC1 hvC1, hval_c1, List.length_append, List.length_singleton,
      optLen_of_extends hext2C1 hvR2, optLen_eq_valOpt_length hwf2 hvR2, hvalR2, hvalR1,
      List.drop_drop, hlenRoot, List.length_take, List.length_drop]
    omega
  refine ⟨extends_trans hext1 (extends_trans hext2 (extends_trans hext2C1 hextC2)),
    hwfC2, hvC2, ?_, by omega, by omega⟩
  rw [hvalC2, hval_c1, valOpt_of_extends hwf2 hwfC1 hext2C1 hvR2, hvalR2, hvalR1,
    List.drop_drop, Nat.add_comm, List.append_assoc, List.singleton_append]

/-- Persistent substring extraction in an AVL grammar (`substr s i len`). -/
def grammarExtract (G : GrammarPool α p) (root : Option ℕ) (i len : ℕ) :
    GrammarPool α p × Option ℕ × ℕ :=
  let s1 := G.grammarSplit root i
  let s2 := s1.1.grammarSplit s1.2.2.1 len
  (s2.1, s2.2.1, s1.2.2.2 + s2.2.2.2)

theorem grammarExtract_spec {enc : α → ZMod p} {b : ZMod p} {G : GrammarPool α p}
    (hwf : WellFormed enc b G) {root : Option ℕ} (hv : ValidRoot G root) (i len : ℕ) :
    let res := G.grammarExtract root i len
    Extends G res.1 ∧ WellFormed enc b res.1 ∧ ValidRoot res.1 res.2.1 ∧
      res.1.valOpt res.2.1 = substr (G.valOpt root) i len ∧
      res.2.2 ≤ 86 * log1 (G.optLen root) ∧
      res.1.size ≤ G.size + 60 * log1 (G.optLen root) := by
  dsimp only [grammarExtract]
  obtain ⟨hext1, hwf1, -, hvR1, -, hvalR1, ht1, hsz1⟩ := grammarSplit_spec hwf hv i
  set s1 := G.grammarSplit root i
  obtain ⟨hext2, hwf2, hvM, -, hvalM, -, ht2, hsz2⟩ := grammarSplit_spec hwf1 hvR1 len
  have hlenRoot := optLen_eq_valOpt_length hwf hv
  have hlogR1 : log1 (s1.1.optLen s1.2.2.1) ≤ log1 (G.optLen root) := by
    apply log1_mono
    rw [optLen_eq_valOpt_length hwf1 hvR1, hvalR1, hlenRoot, List.length_drop]; omega
  refine ⟨extends_trans hext1 hext2, hwf2, hvM, ?_, by omega, by omega⟩
  rw [hvalM, hvalR1, take_drop_eq_substr]

end GrammarPool

/-! ### Non-Destructive Grammar Equality and LCE Queries (`0` Permanent Symbols) -/

/-- `FPSeqFamily` instance for persistent `(GrammarPool, root)` handles (`main.tex:531-533`).
Temporary grammar splits extend only local copies of the pool, adding `0` permanent symbols. -/
def grammarFPSeqFamily {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    FPSeqFamily α p enc b where
  Seq := GrammarPool α p × Option ℕ
  Valid gr := gr.1.WellFormed enc b ∧ gr.1.ValidRoot gr.2
  str gr := gr.1.valOpt gr.2
  len gr := gr.1.optLen gr.2
  fp gr := gr.1.optFp gr.2
  takePrefix gr k :=
    let res := gr.1.grammarSplit gr.2 k
    ((res.1, res.2.1), res.2.2.2, res.1.size - gr.1.size)
  dropPrefix gr i :=
    let res := gr.1.grammarSplit gr.2 i
    ((res.1, res.2.2.1), res.2.2.2, res.1.size - gr.1.size)
  cTime := 43
  cSpace := 30
  cTime_pos := by decide
  len_eq _ h := GrammarPool.optLen_eq_valOpt_length h.1 h.2
  fp_eq _ h := GrammarPool.optFp_eq_krFingerprint h.1 h.2
  takePrefix_spec gr k h := by
    dsimp only
    obtain ⟨_, hwf', hvL, -, hvalL, -, ht, hsz⟩ := GrammarPool.grammarSplit_spec h.1 h.2 k
    exact ⟨⟨hwf', hvL⟩, hvalL, ht, by omega⟩
  dropPrefix_spec gr i h := by
    dsimp only
    obtain ⟨_, hwf', -, hvR, -, hvalR, ht, hsz⟩ := GrammarPool.grammarSplit_spec h.1 h.2 i
    exact ⟨⟨hwf', hvR⟩, hvalR, ht, by omega⟩

/-- Grammar-compressed substring equality query (`thm:grammarpersistent`): returns
`(ans, steps, tempSymbols)` and adds `0` permanent symbols to `G`. -/
def grammarEqual {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (G : GrammarPool α p) (r1 : Option ℕ) (i : ℕ) (r2 : Option ℕ) (j len : ℕ) :
    Bool × ℕ × ℕ :=
  fpEqual (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j len

/-- Grammar-compressed LCE query (`thm:grammarpersistent`): returns `(ans, steps, tempSymbols)`
and adds `0` permanent symbols to `G`. -/
def grammarLce {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (G : GrammarPool α p) (r1 : Option ℕ) (i : ℕ) (r2 : Option ℕ) (j : ℕ) :
    ℕ × ℕ × ℕ :=
  fpLce (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j

/-! ### Full-Persistence AVL Grammar Version DAG (`thm:grammarpersistent`) -/

/-- A fully persistent enhanced AVL grammar state: one shared append-only immutable symbol pool
together with all version root lists (`main.tex:477, 526-528`). -/
@[ext]
structure PersistentGrammarState (α : Type*) (p : ℕ) where
  /-- Shared append-only AVL grammar symbol pool. -/
  pool : GrammarPool α p
  /-- List of versions; each version stores root symbols for its represented strings. -/
  versions : List (List (Option ℕ))

/-- Every symbol in the grammar pool is well-formed and every version root is valid. -/
def PersistentGrammarState.Valid {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (st : PersistentGrammarState α p) : Prop :=
  st.pool.WellFormed enc b ∧ ∀ ver ∈ st.versions, ∀ root ∈ ver, st.pool.ValidRoot root

/-- Derived string list of version `v`. -/
def PersistentGrammarState.versionStrings {α : Type*} {p : ℕ}
    (st : PersistentGrammarState α p) (v : ℕ) : List (List α) :=
  (st.versions[v]?.getD []).map st.pool.valOpt

/-- Read root symbol `(ver, idx)` from `st`, returning `none` if out of range. -/
def PersistentGrammarState.getRoot {α : Type*} {p : ℕ}
    (st : PersistentGrammarState α p) (ver idx : ℕ) : Option ℕ :=
  ((st.versions[ver]?.getD [])[idx]?).join

theorem PersistentGrammarState.validRoot_getRoot {α : Type*} {p : ℕ} {enc : α → ZMod p}
    {b : ZMod p} {st : PersistentGrammarState α p} (hst : st.Valid enc b) (ver idx : ℕ) :
    st.pool.ValidRoot (st.getRoot ver idx) := by
  unfold getRoot
  cases hv : st.versions[ver]? with
  | none => exact GrammarPool.validRoot_none st.pool
  | some roots =>
    have hmemV : roots ∈ st.versions := List.mem_of_getElem? hv
    simp only [Option.getD_some]
    cases hr : roots[idx]? with
    | none => exact GrammarPool.validRoot_none st.pool
    | some root => exact hst.2 roots hmemV root (List.mem_of_getElem? hr)

/-- Fully persistent grammar update operations acting on any existing version(s). -/
inductive GrammarUpdateOp (α : Type*) where
  /-- Split string `idx` of version `ver` at position `pos`. -/
  | split (ver idx pos : ℕ)
  /-- Concatenate string `idx1` of version `ver1` with string `idx2` of version `ver2`. -/
  | concat (ver1 idx1 ver2 idx2 : ℕ)
  /-- Insert fresh character `a` at position `pos` of string `idx` in version `ver`. -/
  | insertChar (ver idx pos : ℕ) (a : α)
  /-- Delete character at position `pos` of string `idx` in version `ver`. -/
  | deleteChar (ver idx pos : ℕ)
  /-- Substitute fresh character `a` at position `pos` of string `idx` in version `ver`. -/
  | substChar (ver idx pos : ℕ) (a : α)
  /-- Extract substring `[pos, pos + len)` of string `idx` in version `ver`. -/
  | extract (ver idx pos len : ℕ)
  /-- Introduce a fresh string `w` as a new version. -/
  | introduce (w : List α)

/-- Number of explicitly inserted fresh characters contributed to `I` (`main.tex:546`). -/
@[expose] def GrammarUpdateOp.freshChars {α : Type*} : GrammarUpdateOp α → ℕ
  | .insertChar _ _ _ _ => 1
  | .substChar _ _ _ _ => 1
  | .introduce w => w.length
  | _ => 0

/-- Total length of the string(s) involved in `op`. -/
def PersistentGrammarState.involvedLength {α : Type*} {p : ℕ}
    (st : PersistentGrammarState α p) : GrammarUpdateOp α → ℕ
  | .split ver idx _ => st.pool.optLen (st.getRoot ver idx)
  | .concat ver1 idx1 ver2 idx2 =>
    st.pool.optLen (st.getRoot ver1 idx1) + st.pool.optLen (st.getRoot ver2 idx2)
  | .insertChar ver idx _ _ => st.pool.optLen (st.getRoot ver idx)
  | .deleteChar ver idx _ => st.pool.optLen (st.getRoot ver idx)
  | .substChar ver idx _ _ => st.pool.optLen (st.getRoot ver idx)
  | .extract ver idx _ _ => st.pool.optLen (st.getRoot ver idx)
  | .introduce w => w.length

/-- Apply one persistent grammar update, appending a new version while leaving all old versions
intact. -/
def PersistentGrammarState.applyUpdate {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (st : PersistentGrammarState α p) (op : GrammarUpdateOp α) :
    PersistentGrammarState α p × ℕ :=
  match op with
  | .split ver idx pos =>
    let res := st.pool.grammarSplit (st.getRoot ver idx) pos
    (⟨res.1, st.versions ++ [[res.2.1, res.2.2.1]]⟩, res.2.2.2)
  | .concat ver1 idx1 ver2 idx2 =>
    let res := st.pool.grammarConcatOpt (st.getRoot ver1 idx1) (st.getRoot ver2 idx2)
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .insertChar ver idx pos a =>
    let res := st.pool.grammarInsertChar enc b (st.getRoot ver idx) pos a
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .deleteChar ver idx pos =>
    let res := st.pool.grammarDeleteChar (st.getRoot ver idx) pos
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .substChar ver idx pos a =>
    let res := st.pool.grammarSubstChar enc b (st.getRoot ver idx) pos a
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .extract ver idx pos len =>
    let res := st.pool.grammarExtract (st.getRoot ver idx) pos len
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .introduce w =>
    let res := st.pool.buildBalancedGrammar enc b w
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)

theorem PersistentGrammarState.applyUpdate_spec {α : Type*} {p : ℕ} {enc : α → ZMod p}
    {b : ZMod p} {st : PersistentGrammarState α p} (hst : st.Valid enc b)
    (op : GrammarUpdateOp α) :
    let res := st.applyUpdate enc b op
    res.1.Valid enc b ∧
      GrammarPool.Extends st.pool res.1.pool ∧
      res.1.versions.length = st.versions.length + 1 ∧
      (∀ v < st.versions.length, res.1.versionStrings v = st.versionStrings v) ∧
      res.1.pool.size ≤ st.pool.size + 2 * op.freshChars + 100 * log1 (st.involvedLength op) := by
  have hpres : ∀ (pool' : GrammarPool α p) (newVer : List (Option ℕ)),
      GrammarPool.Extends st.pool pool' → pool'.WellFormed enc b →
      (∀ r ∈ newVer, pool'.ValidRoot r) →
      (PersistentGrammarState.mk pool' (st.versions ++ [newVer])).Valid enc b ∧
        (∀ v < st.versions.length,
          (PersistentGrammarState.mk pool' (st.versions ++ [newVer])).versionStrings v =
            st.versionStrings v) := by
    intro pool' newVer hext hwf' hvNew
    refine ⟨⟨hwf', fun ver hver => ?_⟩, fun v hv => ?_⟩
    · rcases List.mem_append.mp hver with hold | hnew
      · exact fun r hr => GrammarPool.validRoot_of_extends hext (hst.2 ver hold r hr)
      · rw [List.mem_singleton] at hnew; subst hnew; exact hvNew
    · simp only [PersistentGrammarState.versionStrings, List.getElem?_append_left hv,
        List.getElem?_eq_getElem hv, Option.getD_some]
      refine List.map_congr_left fun r hr => ?_
      exact GrammarPool.valOpt_of_extends hst.1 hwf' hext
        (hst.2 (st.versions[v]'hv) (List.getElem_mem hv) r hr)
  have hsing : ∀ (pool' : GrammarPool α p) (r' : Option ℕ),
      pool'.ValidRoot r' → ∀ r ∈ [r'], pool'.ValidRoot r := by
    intro pool' r' h r hr; rw [List.mem_singleton] at hr; subst hr; exact h
  have hpair : ∀ (pool' : GrammarPool α p) (r1 r2 : Option ℕ),
      pool'.ValidRoot r1 → pool'.ValidRoot r2 → ∀ r ∈ [r1, r2], pool'.ValidRoot r := by
    intro pool' r1 r2 h1 h2 r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1
    · rw [List.mem_singleton] at hr; subst hr; exact h2
  cases op with
  | split ver idx pos =>
    obtain ⟨hext, hwf', hvL, hvR, -, -, -, hsz⟩ :=
      GrammarPool.grammarSplit_spec hst.1 (PersistentGrammarState.validRoot_getRoot hst ver idx) pos
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hpair _ _ _ hvL hvR)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, GrammarUpdateOp.freshChars, involvedLength]; omega⟩
  | concat ver1 idx1 ver2 idx2 =>
    obtain ⟨hext, hwf', hvC, -, -, hsz⟩ :=
      GrammarPool.grammarConcatOpt_spec hst.1
        (PersistentGrammarState.validRoot_getRoot hst ver1 idx1)
        (PersistentGrammarState.validRoot_getRoot hst ver2 idx2)
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvC)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, GrammarUpdateOp.freshChars, involvedLength]; omega⟩
  | insertChar ver idx pos a =>
    obtain ⟨hext, hwf', hvI, -, -, hsz⟩ :=
      GrammarPool.grammarInsertChar_spec hst.1
        (PersistentGrammarState.validRoot_getRoot hst ver idx) pos a
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvI)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, GrammarUpdateOp.freshChars, involvedLength]; omega⟩
  | deleteChar ver idx pos =>
    obtain ⟨hext, hwf', hvD, -, -, hsz⟩ :=
      GrammarPool.grammarDeleteChar_spec hst.1
        (PersistentGrammarState.validRoot_getRoot hst ver idx) pos
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvD)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, GrammarUpdateOp.freshChars, involvedLength]; omega⟩
  | substChar ver idx pos a =>
    obtain ⟨hext, hwf', hvS, -, -, hsz⟩ :=
      GrammarPool.grammarSubstChar_spec hst.1
        (PersistentGrammarState.validRoot_getRoot hst ver idx) pos a
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvS)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, GrammarUpdateOp.freshChars, involvedLength]; omega⟩
  | extract ver idx pos len =>
    obtain ⟨hext, hwf', hvE, -, -, hsz⟩ :=
      GrammarPool.grammarExtract_spec hst.1
        (PersistentGrammarState.validRoot_getRoot hst ver idx) pos len
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvE)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, GrammarUpdateOp.freshChars, involvedLength]; omega⟩
  | introduce w =>
    obtain ⟨hext, hwf', hvM, -, -, -, hsz⟩ := GrammarPool.buildBalancedGrammar_spec hst.1 w
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvM)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, GrammarUpdateOp.freshChars, involvedLength]; omega⟩

/-- Execute a sequence of `U` persistent grammar updates, tracking maximum involved string length
`n_max`. -/
def PersistentGrammarState.runUpdates {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    PersistentGrammarState α p → List (GrammarUpdateOp α) →
      PersistentGrammarState α p × ℕ
  | st, [] => (st, 0)
  | st, op :: rest =>
    let n_u := st.involvedLength op
    let st1 := (st.applyUpdate enc b op).1
    let (stFinal, nRest) := runUpdates enc b st1 rest
    (stFinal, max n_u nRest)

theorem PersistentGrammarState.runUpdates_spec {α : Type*} {p : ℕ} {enc : α → ZMod p}
    {b : ZMod p} :
    ∀ (ops : List (GrammarUpdateOp α)) (st : PersistentGrammarState α p),
      st.Valid enc b →
      let res := st.runUpdates enc b ops
      res.1.Valid enc b ∧
        res.1.versions.length = st.versions.length + ops.length ∧
        (∀ v < st.versions.length, res.1.versionStrings v = st.versionStrings v) ∧
        res.1.pool.size ≤ st.pool.size + 2 * (ops.map GrammarUpdateOp.freshChars).sum +
          100 * ops.length * log1 res.2
  | [], st, hst => by
    simp only [PersistentGrammarState.runUpdates, List.length_nil, Nat.add_zero, List.map_nil,
      List.sum_nil, Nat.mul_zero, Nat.zero_mul]
    exact ⟨hst, trivial, fun _ _ => trivial, le_rfl⟩
  | op :: rest, st, hst => by
    dsimp only [PersistentGrammarState.runUpdates]
    obtain ⟨hst1, -, hlen1, hvers1, hsz1⟩ := st.applyUpdate_spec hst op
    obtain ⟨hstF, hlenF, hversF, hszF⟩ :=
      PersistentGrammarState.runUpdates_spec rest (st.applyUpdate enc b op).1 hst1
    set nMax := max (st.involvedLength op)
      (PersistentGrammarState.runUpdates enc b (st.applyUpdate enc b op).1 rest).2
    have hlog1 : log1 (st.involvedLength op) ≤ log1 nMax := log1_mono (le_max_left _ _)
    have hlog2 : log1 (PersistentGrammarState.runUpdates enc b
        (st.applyUpdate enc b op).1 rest).2 ≤ log1 nMax := log1_mono (le_max_right _ _)
    have hmul : 100 * rest.length * log1 (PersistentGrammarState.runUpdates enc b
          (st.applyUpdate enc b op).1 rest).2 ≤
        100 * rest.length * log1 nMax := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left rest.length hlog2)
    refine ⟨hstF, by simp [hlenF, hlen1]; omega, fun v hv => ?_, ?_⟩
    · rw [hversF v (by omega), hvers1 v hv]
    · simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hdist : 100 * (rest.length + 1) * log1 nMax =
          100 * rest.length * log1 nMax + 100 * log1 nMax := by ring
      omega

/-! ### Headline Theorem 4 (`thm:grammarpersistent`) and Corollary 2 (`cor:mininitial`) -/

/-- **Theorem 4 (`thm:grammarpersistent`, `main.tex:543-547`)**: starting from any initial AVL
grammar of total size `g_0`, there is a fully persistent grammar-compressed dynamic LCE data
structure supporting `access`, `split`, `concat`, `insertChar`, `deleteChar`, `substChar`, and
`extract` in `O(log n)` worst-case time, `equal` in `O(log n)` worst-case time w.h.p. (`0`
permanent symbols), and `lce` in `O(log n + log² ℓ)` worst-case time w.h.p. (`0` permanent
symbols). After `U` updates with `I` explicitly inserted fresh characters and maximum involved
string length `n_max`, all `U + 1` versions remain valid and intact and the total permanent
grammar size is `O(g_0 + I + U log n_max)`. -/
theorem theorem_grammarpersistent {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    {enc : α → ZMod p} (henc : Function.Injective enc) :
    ∃ C : ℕ, 0 < C ∧
      -- `access`, `split`, `concat`, `insertChar`, `deleteChar`, `substChar`, `extract` in
      -- `O(log n)` worst-case time preserving all existing grammar symbols
      (∀ (b : ZMod p) (G : GrammarPool α p) (root : Option ℕ) (i : ℕ),
        G.WellFormed enc b → G.ValidRoot root →
        (G.grammarAccess root i).1 = (G.valOpt root)[i]? ∧
          (G.grammarAccess root i).2 ≤ C * log1 (G.optLen root)) ∧
      (∀ (b : ZMod p) (G : GrammarPool α p) (root : Option ℕ) (i : ℕ),
        G.WellFormed enc b → G.ValidRoot root →
        let res := G.grammarSplit root i
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidRoot res.2.1 ∧ res.1.ValidRoot res.2.2.1 ∧
          res.1.valOpt res.2.1 = (G.valOpt root).take i ∧
          res.1.valOpt res.2.2.1 = (G.valOpt root).drop i ∧
          res.2.2.2 ≤ C * log1 (G.optLen root) ∧
          res.1.size - G.size ≤ C * log1 (G.optLen root)) ∧
      (∀ (b : ZMod p) (G : GrammarPool α p) (r1 r2 : Option ℕ),
        G.WellFormed enc b → G.ValidRoot r1 → G.ValidRoot r2 →
        let res := G.grammarConcatOpt r1 r2
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧ res.1.ValidRoot res.2.1 ∧
          res.1.valOpt res.2.1 = G.valOpt r1 ++ G.valOpt r2 ∧
          res.2.2 ≤ C * log1 (G.optLen r1 + G.optLen r2) ∧
          res.1.size - G.size ≤ C * log1 (G.optLen r1 + G.optLen r2)) ∧
      (∀ (b : ZMod p) (G : GrammarPool α p) (root : Option ℕ) (i : ℕ) (a : α),
        G.WellFormed enc b → G.ValidRoot root →
        let res := G.grammarInsertChar enc b root i a
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧ res.1.ValidRoot res.2.1 ∧
          res.1.valOpt res.2.1 = (G.valOpt root).take i ++ a :: (G.valOpt root).drop i ∧
          res.2.2 ≤ C * log1 (G.optLen root)) ∧
      (∀ (b : ZMod p) (G : GrammarPool α p) (root : Option ℕ) (i : ℕ),
        G.WellFormed enc b → G.ValidRoot root →
        let res := G.grammarDeleteChar root i
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧ res.1.ValidRoot res.2.1 ∧
          res.1.valOpt res.2.1 = (G.valOpt root).take i ++ (G.valOpt root).drop (i + 1) ∧
          res.2.2 ≤ C * log1 (G.optLen root)) ∧
      (∀ (b : ZMod p) (G : GrammarPool α p) (root : Option ℕ) (i : ℕ) (a : α),
        G.WellFormed enc b → G.ValidRoot root →
        let res := G.grammarSubstChar enc b root i a
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧ res.1.ValidRoot res.2.1 ∧
          res.1.valOpt res.2.1 = (G.valOpt root).take i ++ a :: (G.valOpt root).drop (i + 1) ∧
          res.2.2 ≤ C * log1 (G.optLen root)) ∧
      (∀ (b : ZMod p) (G : GrammarPool α p) (root : Option ℕ) (i len : ℕ),
        G.WellFormed enc b → G.ValidRoot root →
        let res := G.grammarExtract root i len
        GrammarPool.Extends G res.1 ∧ res.1.WellFormed enc b ∧ res.1.ValidRoot res.2.1 ∧
          res.1.valOpt res.2.1 = substr (G.valOpt root) i len ∧
          res.2.2 ≤ C * log1 (G.optLen root) ∧
          res.1.size - G.size ≤ C * log1 (G.optLen root)) ∧
      -- Non-destructive `equal` in `O(log n)` worst-case time & temporary symbols w.h.p.
      (∀ (b : ZMod p) (G : GrammarPool α p) (r1 r2 : Option ℕ) (i j len : ℕ),
        G.WellFormed enc b → G.ValidRoot r1 → G.ValidRoot r2 →
        let res := grammarEqual enc b G r1 i r2 j len
        res.1 = krEqualPure enc b (G.valOpt r1) i (G.valOpt r2) j len ∧
          res.2.1 ≤ C * log1 (G.optLen r1 + G.optLen r2) ∧
          res.2.2 ≤ C * log1 (G.optLen r1 + G.optLen r2)) ∧
      (∀ (s t : List α) (i j len : ℕ), i + len ≤ s.length → j + len ≤ t.length →
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krEqualPure enc b.val s i t j len ≠ decide (substr s i len = substr t j len) } ≤
          ((len - 1 : ℕ) : ℝ≥0∞) / (p - 1 : ℕ)) ∧
      -- Non-destructive `lce` in `O(log n + log² ℓ)` worst-case time & temp symbols w.h.p.
      (∀ (b : ZMod p) (G : GrammarPool α p) (r1 r2 : Option ℕ) (i j : ℕ),
        G.WellFormed enc b → G.ValidRoot r1 → G.ValidRoot r2 →
        let res := grammarLce enc b G r1 i r2 j
        res.1 = krLcePure enc b (G.valOpt r1) i (G.valOpt r2) j ∧
          res.2.1 ≤ C * (log1 (G.optLen r1 + G.optLen r2) + (log1 res.1) ^ 2) ∧
          res.2.2 ≤ C * (log1 (G.optLen r1 + G.optLen r2) + (log1 res.1) ^ 2)) ∧
      (∀ (s t : List α) (i j : ℕ),
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krLcePure enc b.val s i t j ≠ lce s i t j } ≤
          (((2 * log1 (s.length + t.length) + 3) * (s.length + t.length) : ℕ) : ℝ≥0∞) /
            (p - 1 : ℕ)) ∧
      -- Permanent grammar size `O(g_0 + I + U log n_max)` over any `U` persistent updates
      (∀ (b : ZMod p) (G0 : GrammarPool α p) (roots0 : List (Option ℕ))
          (ops : List (GrammarUpdateOp α)),
        G0.WellFormed enc b → (∀ r ∈ roots0, G0.ValidRoot r) →
        let st0 : PersistentGrammarState α p := ⟨G0, [roots0]⟩
        let res := st0.runUpdates enc b ops
        let I := (ops.map GrammarUpdateOp.freshChars).sum
        res.1.Valid enc b ∧
          res.1.versions.length = ops.length + 1 ∧
          res.1.versionStrings 0 = roots0.map G0.valOpt ∧
          res.1.pool.size ≤ C * (G0.size + I + ops.length * log1 res.2)) := by
  refine ⟨2816, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b G root i hwf hv
    obtain ⟨hacc, ht⟩ := GrammarPool.grammarAccess_spec hwf hv i
    exact ⟨hacc, by omega⟩
  · intro b G root i hwf hv
    obtain ⟨hext, hwf', hvL, hvR, hvalL, hvalR, ht, hsz⟩ := GrammarPool.grammarSplit_spec hwf hv i
    exact ⟨hext, hwf', hvL, hvR, hvalL, hvalR, by omega, by omega⟩
  · intro b G r1 r2 hwf hv1 hv2
    obtain ⟨hext, hwf', hvC, hvalC, ht, hsz⟩ := GrammarPool.grammarConcatOpt_spec hwf hv1 hv2
    exact ⟨hext, hwf', hvC, hvalC, by omega, by omega⟩
  · intro b G root i a hwf hv
    obtain ⟨hext, hwf', hvI, hvalI, ht, -⟩ := GrammarPool.grammarInsertChar_spec hwf hv i a
    exact ⟨hext, hwf', hvI, hvalI, by omega⟩
  · intro b G root i hwf hv
    obtain ⟨hext, hwf', hvD, hvalD, ht, -⟩ := GrammarPool.grammarDeleteChar_spec hwf hv i
    exact ⟨hext, hwf', hvD, hvalD, by omega⟩
  · intro b G root i a hwf hv
    obtain ⟨hext, hwf', hvS, hvalS, ht, -⟩ := GrammarPool.grammarSubstChar_spec hwf hv i a
    exact ⟨hext, hwf', hvS, hvalS, by omega⟩
  · intro b G root i len hwf hv
    obtain ⟨hext, hwf', hvE, hvalE, ht, hsz⟩ := GrammarPool.grammarExtract_spec hwf hv i len
    exact ⟨hext, hwf', hvE, hvalE, by omega, by omega⟩
  · intro b G r1 r2 i j len hwf hv1 hv2
    dsimp only [grammarEqual]
    obtain ⟨heq, ht, hsp⟩ :=
      fpEqual_spec (grammarFPSeqFamily enc b) (s := (G, r1)) (t := (G, r2))
        ⟨hwf, hv1⟩ ⟨hwf, hv2⟩ i j len
    have hpos := one_le_log1 (G.optLen r1 + G.optLen r2)
    have ht' : (fpEqual (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j len).2.1 ≤
        4 * 43 * log1 (G.optLen r1 + G.optLen r2) + 3 := ht
    have hsp' : (fpEqual (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j len).2.2 ≤
        4 * 30 * log1 (G.optLen r1 + G.optLen r2) := hsp
    exact ⟨heq, by omega, by omega⟩
  · intro s t i j len hs ht
    exact krEqualPure_error_prob_le henc hs ht
  · intro b G r1 r2 i j hwf hv1 hv2
    dsimp only [grammarLce]
    obtain ⟨heq, ht, hsp⟩ :=
      fpLce_spec (grammarFPSeqFamily enc b) (s := (G, r1)) (t := (G, r2))
        ⟨hwf, hv1⟩ ⟨hwf, hv2⟩ i j
    have ht' : (fpLce (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j).2.1 ≤
        (16 * 43 + 10) * log1 (G.optLen r1 + G.optLen r2) +
          (64 * 43 + 64) *
            (log1 (fpLce (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j).1) ^ 2 := ht
    have hsp' : (fpLce (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j).2.2 ≤
        16 * 30 * log1 (G.optLen r1 + G.optLen r2) +
          64 * 30 *
            (log1 (fpLce (grammarFPSeqFamily enc b) (G, r1) i (G, r2) j).1) ^ 2 := hsp
    exact ⟨heq, by omega, by omega⟩
  · intro s t i j
    exact krLcePure_error_prob_le henc s i t j
  · intro b G0 roots0 ops hwf0 hroots0
    have hst0 : (PersistentGrammarState.mk G0 [roots0]).Valid enc b :=
      ⟨hwf0, fun ver hver => by simp only [List.mem_singleton] at hver; subst hver; exact hroots0⟩
    obtain ⟨hvF, hlenF, hversF, hszF⟩ :=
      PersistentGrammarState.runUpdates_spec ops ⟨G0, [roots0]⟩ hst0
    dsimp only at hlenF hszF
    simp only [List.length_singleton] at hlenF
    rw [Nat.mul_assoc] at hszF
    refine ⟨hvF, by omega, ?_, by omega⟩
    have hv0 := hversF 0 (by simp)
    simpa [PersistentGrammarState.versionStrings] using hv0

/-- Choose the smaller of the uncompressed balanced AVL grammar (`O(n_0)`) and Rytter's LZ77 AVL
grammar (`O(z_0 log n_0)`) for the initial representation (`cor:mininitial`, `main.tex:558-568`). -/
def minInitialGrammar {α : Type*} [DecidableEq α] {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (W : ℕ) (ws : List (List α)) : GrammarPool α p × Option ℕ :=
  let bal := GrammarPool.empty.buildBalancedGrammar enc b ws.flatten
  let ryt := GrammarPool.rytterBuild enc b W ws
  if bal.1.size ≤ ryt.1.size then (bal.1, bal.2.1) else ryt

/-- **Corollary 2 (`cor:mininitial`, `main.tex:558-561`)**: for an initial string `s = ws.flatten`
of length `n_0` with any LZ77 factorization `ws` of size `z_0 = ws.length`, the initial AVL
grammar `minInitialGrammar` has size `O(min {n_0, z_0 log n_0})`, and after any `U` persistent
updates with `I` fresh characters and maximum involved length `n_max`, all `U + 1` versions remain
valid and intact and the total permanent grammar size is
`O(min {n_0, z_0 log n_0} + I + U log n_max)`. -/
theorem corollary_mininitial {α : Type*} [DecidableEq α] {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (W : ℕ) (ws : List (List α)) (ops : List (GrammarUpdateOp α)),
        LZ77.IsHistory W [] ws →
        let init := minInitialGrammar enc b W ws
        let st0 : PersistentGrammarState α p := ⟨init.1, [[init.2]]⟩
        let res := st0.runUpdates enc b ops
        let n0 := ws.flatten.length
        let z0 := ws.length
        let I := (ops.map GrammarUpdateOp.freshChars).sum
        init.1.WellFormed enc b ∧ init.1.ValidRoot init.2 ∧
          init.1.valOpt init.2 = ws.flatten ∧
          init.1.size ≤ C * min n0 (z0 * log1 n0) ∧
          res.1.Valid enc b ∧
          res.1.versions.length = ops.length + 1 ∧
          res.1.versionStrings 0 = [ws.flatten] ∧
          res.1.pool.size ≤ C * (min n0 (z0 * log1 n0) + I + ops.length * log1 res.2) := by
  obtain ⟨C_ryt, hCryt_pos, hryt⟩ := theorem_rytter (α := α) (p := p) enc b
  refine ⟨max 100 (max 2 C_ryt), by omega, fun W ws ops hhist => ?_⟩
  obtain ⟨-, hwfB, hvB, hvalB, -, -, hszB⟩ :=
    GrammarPool.buildBalancedGrammar_spec (GrammarPool.wellFormed_empty enc b) ws.flatten
  obtain ⟨hwfR, hvR, hvalR, hszR⟩ := hryt W ws hhist
  have hszB' : (GrammarPool.empty.buildBalancedGrammar enc b ws.flatten).1.size ≤
      2 * ws.flatten.length := by
    rw [GrammarPool.size_empty, Nat.zero_add] at hszB
    omega
  set C := max 100 (max 2 C_ryt)
  have hinit :
      (minInitialGrammar enc b W ws).1.WellFormed enc b ∧
      (minInitialGrammar enc b W ws).1.ValidRoot (minInitialGrammar enc b W ws).2 ∧
      (minInitialGrammar enc b W ws).1.valOpt (minInitialGrammar enc b W ws).2 = ws.flatten ∧
      (minInitialGrammar enc b W ws).1.size ≤
        C * min ws.flatten.length (ws.length * log1 ws.flatten.length) := by
    dsimp only [minInitialGrammar]
    by_cases hle :
        (GrammarPool.empty.buildBalancedGrammar enc b ws.flatten).1.size ≤
          (GrammarPool.rytterBuild enc b W ws).1.size
    · simp only [hle, ↓reduceIte]
      refine ⟨hwfB, hvB, hvalB, ?_⟩
      have h1 : (GrammarPool.empty.buildBalancedGrammar enc b ws.flatten).1.size ≤
          C * ws.flatten.length :=
        Nat.le_trans hszB' (Nat.mul_le_mul_right _ (by omega))
      have h2 : (GrammarPool.empty.buildBalancedGrammar enc b ws.flatten).1.size ≤
          C * (ws.length * log1 ws.flatten.length) := by
        calc (GrammarPool.empty.buildBalancedGrammar enc b ws.flatten).1.size
            ≤ (GrammarPool.rytterBuild enc b W ws).1.size := hle
          _ ≤ C_ryt * ws.length * log1 ws.flatten.length := hszR
          _ = C_ryt * (ws.length * log1 ws.flatten.length) := by ring
          _ ≤ C * (ws.length * log1 ws.flatten.length) := Nat.mul_le_mul_right _ (by omega)
      rw [← Nat.mul_min_mul_left]
      exact le_min h1 h2
    · simp only [hle, ↓reduceIte]
      refine ⟨hwfR, hvR, hvalR, ?_⟩
      have h1 : (GrammarPool.rytterBuild enc b W ws).1.size ≤ C * ws.flatten.length := by
        have hlt : (GrammarPool.rytterBuild enc b W ws).1.size ≤
            (GrammarPool.empty.buildBalancedGrammar enc b ws.flatten).1.size := by omega
        exact Nat.le_trans hlt (Nat.le_trans hszB' (Nat.mul_le_mul_right _ (by omega)))
      have h2 : (GrammarPool.rytterBuild enc b W ws).1.size ≤
          C * (ws.length * log1 ws.flatten.length) := by
        calc (GrammarPool.rytterBuild enc b W ws).1.size
            ≤ C_ryt * ws.length * log1 ws.flatten.length := hszR
          _ = C_ryt * (ws.length * log1 ws.flatten.length) := by ring
          _ ≤ C * (ws.length * log1 ws.flatten.length) := Nat.mul_le_mul_right _ (by omega)
      rw [← Nat.mul_min_mul_left]
      exact le_min h1 h2
  obtain ⟨hwf0, hv0, hval0, hsz0⟩ := hinit
  set init := minInitialGrammar enc b W ws
  have hst0 : (PersistentGrammarState.mk init.1 [[init.2]]).Valid enc b :=
    ⟨hwf0, fun ver hver => by
      simp only [List.mem_singleton] at hver; subst hver
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hv0⟩
  obtain ⟨hvF, hlenF, hversF, hszF⟩ :=
    PersistentGrammarState.runUpdates_spec ops ⟨init.1, [[init.2]]⟩ hst0
  dsimp only at hlenF hszF
  simp only [List.length_singleton] at hlenF
  refine ⟨hwf0, hv0, hval0, hsz0, hvF, by omega, ?_, ?_⟩
  · have hv0' := hversF 0 (by simp)
    simpa [PersistentGrammarState.versionStrings, hval0] using hv0'
  · have hI : 2 * (ops.map GrammarUpdateOp.freshChars).sum ≤
        C * (ops.map GrammarUpdateOp.freshChars).sum :=
      Nat.mul_le_mul_right _ (by omega)
    have hU : 100 * ops.length *
        log1 (PersistentGrammarState.runUpdates enc b ⟨init.1, [[init.2]]⟩ ops).2 ≤
        C * (ops.length *
          log1 (PersistentGrammarState.runUpdates enc b ⟨init.1, [[init.2]]⟩ ops).2) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hdist : C * (min ws.flatten.length (ws.length * log1 ws.flatten.length) +
        (ops.map GrammarUpdateOp.freshChars).sum +
        ops.length * log1 (PersistentGrammarState.runUpdates enc b ⟨init.1, [[init.2]]⟩ ops).2) =
        C * min ws.flatten.length (ws.length * log1 ws.flatten.length) +
        C * (ops.map GrammarUpdateOp.freshChars).sum +
        C * (ops.length *
          log1 (PersistentGrammarState.runUpdates enc b ⟨init.1, [[init.2]]⟩ ops).2) := by
      ring
    omega

/-- Specialization of **Corollary 2 (`cor:mininitial`)** to the canonical LZ77 parse
`LZ77.parse s.length s` of size `z_0 = LZ77.complexity s`. -/
theorem corollary_mininitial_parse {α : Type*} [DecidableEq α] {p : ℕ}
    (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (s : List α) (ops : List (GrammarUpdateOp α)),
        let init := minInitialGrammar enc b s.length (LZ77.parse s.length s)
        let st0 : PersistentGrammarState α p := ⟨init.1, [[init.2]]⟩
        let res := st0.runUpdates enc b ops
        let n0 := s.length
        let z0 := LZ77.complexity s
        let I := (ops.map GrammarUpdateOp.freshChars).sum
        init.1.WellFormed enc b ∧ init.1.ValidRoot init.2 ∧
          init.1.valOpt init.2 = s ∧
          init.1.size ≤ C * min n0 (z0 * log1 n0) ∧
          res.1.Valid enc b ∧
          res.1.versions.length = ops.length + 1 ∧
          res.1.versionStrings 0 = [s] ∧
          res.1.pool.size ≤ C * (min n0 (z0 * log1 n0) + I + ops.length * log1 res.2) := by
  obtain ⟨C, hC, hmain⟩ := corollary_mininitial (α := α) (p := p) enc b
  refine ⟨C, hC, fun s ops => ?_⟩
  have hhist := LZ77.isHistory_parse s.length s
  have hflat := LZ77.flatten_parse s.length s
  simpa only [hflat, LZ77.complexity] using hmain s.length (LZ77.parse s.length s) ops hhist

end Papers.arxiv_2607_01580
