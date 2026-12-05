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

public import Papers.arxiv_2607_01580.PersistentFeAVL.Pool

/-!
# Fully Persistent Path-Copied Enhanced AVL Trees: Updates, Queries, and Space Accounting

This module builds on `PersistentFeAVL.Pool` to formalize the full-persistence theorems of
Section 4 of `arXiv:2607.01580`:

* Persistent single-character and substring updates (`poolInsertChar`, `poolDeleteChar`,
  `poolSubstChar`, `poolExtract`, `poolMakeString`).
* Non-destructive equality (`persistentFeAVLEqual`) and LCE (`persistentFeAVLLce`) queries via
  `FPSeqFamily` adding `0` permanent nodes.
* Full-persistence version DAG (`PersistentFeAVLState`, `PersistentUpdateOp`) and the
  `O(n_0 + I + U log n_max)` permanent space accounting bound (`main.tex:408-416`).
* **Lemma 4 (`lem:pathcopy`, `main.tex:381-383`)** and
  **Theorem 3 (`thm:persistent`, `main.tex:396-400`)**.

## Main definitions

* `Papers.arxiv_2607_01580.PersistentFeAVLState`,
  `Papers.arxiv_2607_01580.PersistentUpdateOp`
* `Papers.arxiv_2607_01580.persistentFeAVLEqual`,
  `Papers.arxiv_2607_01580.persistentFeAVLLce`

## Main results

* `Papers.arxiv_2607_01580.lemma_pathcopy`
* `Papers.arxiv_2607_01580.theorem_persistent`
* `Papers.arxiv_2607_01580.persistent_space_accounting`
-/

public section

namespace Papers.arxiv_2607_01580

open scoped ENNReal
open Cslib.Probability

namespace FeAVLNodePool

variable {α : Type*} {p : ℕ}

/-! ### Persistent Single-Character and Substring Updates -/

/-- Persistent character insertion: inserts `a` at index `i` (`s.take i ++ [a] ++ s.drop i`). -/
def poolInsertChar (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (root : Option ℕ) (i : ℕ) (a : α) : FeAVLNodePool α p × Option ℕ × ℕ :=
  let sRes := pool.poolSplit enc b root i
  let jRes := sRes.1.poolJoin enc b sRes.2.1 a sRes.2.2.1
  (jRes.1, some jRes.2.1, sRes.2.2.2 + jRes.2.2)

theorem poolInsertChar_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {root : Option ℕ} (hv : ValidPtr pool root) (i : ℕ) (a : α) :
    let res := pool.poolInsertChar enc b root i a
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 res.2.1 ∧
      res.1.str res.2.1 = (pool.str root).take i ++ a :: (pool.str root).drop i ∧
      res.2.2 ≤ 90 * log1 (pool.nodeSize root) ∧
      res.1.size ≤ pool.size + 65 * log1 (pool.nodeSize root) := by
  dsimp only [poolInsertChar]
  obtain ⟨hextS, hwfS, hvL, hvR, hstrL, hstrR, htS, hszS⟩ := poolSplit_spec hwf hv i
  obtain ⟨hextJ, hwfJ, hvJ, hstrJ, -, -, htJ, hszJ⟩ := poolJoin_spec hwfS a hvL hvR
  have hlenS := nodeSize_eq_str_length hwf hv
  have hhL := nodeHeight_le_four_mul_log1 hwfS hvL
  have hhR := nodeHeight_le_four_mul_log1 hwfS hvR
  have hszL_le : (pool.poolSplit enc b root i).1.nodeSize (pool.poolSplit enc b root i).2.1 ≤
      pool.nodeSize root := by
    rw [nodeSize_eq_str_length hwfS hvL, hstrL, hlenS, List.length_take]; omega
  have hszR_le : (pool.poolSplit enc b root i).1.nodeSize (pool.poolSplit enc b root i).2.2.1 ≤
      pool.nodeSize root := by
    rw [nodeSize_eq_str_length hwfS hvR, hstrR, hlenS, List.length_drop]; omega
  have hlogL := log1_mono hszL_le
  have hlogR := log1_mono hszR_le
  have h1 := one_le_log1 (pool.nodeSize root)
  refine ⟨extends_trans hextS hextJ, hwfJ, hvJ, ?_, by omega, by omega⟩
  rw [hstrJ, hstrL, hstrR]

/-- Persistent character deletion at index `i` (`s.take i ++ s.drop (i + 1)`). -/
def poolDeleteChar (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (root : Option ℕ) (i : ℕ) : FeAVLNodePool α p × Option ℕ × ℕ :=
  let s1 := pool.poolSplit enc b root i
  let s2 := s1.1.poolSplit enc b s1.2.2.1 1
  let cRes := s2.1.poolConcat enc b s1.2.1 s2.2.2.1
  (cRes.1, cRes.2.1, s1.2.2.2 + s2.2.2.2 + cRes.2.2)

theorem poolDeleteChar_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {root : Option ℕ} (hv : ValidPtr pool root) (i : ℕ) :
    let res := pool.poolDeleteChar enc b root i
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 res.2.1 ∧
      res.1.str res.2.1 = (pool.str root).take i ++ (pool.str root).drop (i + 1) ∧
      res.2.2 ≤ 149 * log1 (pool.nodeSize root) ∧
      res.1.size ≤ pool.size + 106 * log1 (pool.nodeSize root) := by
  dsimp only [poolDeleteChar]
  obtain ⟨hext1, hwf1, hvL, hvR1, hstrL, hstrR1, ht1, hsz1⟩ := poolSplit_spec hwf hv i
  obtain ⟨hext2, hwf2, -, hvR2, -, hstrR2, ht2, hsz2⟩ := poolSplit_spec hwf1 hvR1 1
  have hvL2 := validPtr_of_extends hext2 hvL
  obtain ⟨hextC, hwfC, hvC, hstrC, htC, hszC⟩ := poolConcat_spec hwf2 hvL2 hvR2
  have hlen := nodeSize_eq_str_length hwf hv
  have hszL : (pool.poolSplit enc b root i).1.nodeSize (pool.poolSplit enc b root i).2.1 =
      ((pool.str root).take i).length := by
    rw [nodeSize_eq_str_length hwf1 hvL, hstrL]
  have hszR1 : (pool.poolSplit enc b root i).1.nodeSize (pool.poolSplit enc b root i).2.2.1 =
      ((pool.str root).drop i).length := by
    rw [nodeSize_eq_str_length hwf1 hvR1, hstrR1]
  have hszR2 : ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).1.nodeSize
      ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).2.2.1 =
      ((pool.str root).drop (i + 1)).length := by
    rw [nodeSize_eq_str_length hwf2 hvR2, hstrR2, hstrR1, List.drop_drop, Nat.add_comm]
  have hszL2 : ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).1.nodeSize
      (pool.poolSplit enc b root i).2.1 = ((pool.str root).take i).length := by
    rw [nodeSize_of_extends hext2 hvL, hszL]
  have hlogR1 : log1 ((pool.poolSplit enc b root i).1.nodeSize
      (pool.poolSplit enc b root i).2.2.1) ≤ log1 (pool.nodeSize root) := by
    apply log1_mono; rw [hszR1, hlen, List.length_drop]; omega
  have hlogSum : log1 (((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).1.nodeSize (pool.poolSplit enc b root i).2.1 +
      ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).1.nodeSize
      ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).2.2.1) ≤ log1 (pool.nodeSize root) := by
    apply log1_mono; rw [hszL2, hszR2, hlen, List.length_take, List.length_drop]; omega
  refine ⟨extends_trans hext1 (extends_trans hext2 hextC), hwfC, hvC, ?_, by omega, by omega⟩
  rw [hstrC, str_of_extends hwf1 hwf2 hext2 hvL, hstrL, hstrR2, hstrR1, List.drop_drop,
    Nat.add_comm]

/-- Persistent character substitution at index `i` (`s.take i ++ a :: s.drop (i + 1)`). -/
def poolSubstChar (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (root : Option ℕ) (i : ℕ) (a : α) : FeAVLNodePool α p × Option ℕ × ℕ :=
  let s1 := pool.poolSplit enc b root i
  let s2 := s1.1.poolSplit enc b s1.2.2.1 1
  let jRes := s2.1.poolJoin enc b s1.2.1 a s2.2.2.1
  (jRes.1, some jRes.2.1, s1.2.2.2 + s2.2.2.2 + jRes.2.2)

theorem poolSubstChar_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {root : Option ℕ} (hv : ValidPtr pool root) (i : ℕ) (a : α) :
    let res := pool.poolSubstChar enc b root i a
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 res.2.1 ∧
      res.1.str res.2.1 = (pool.str root).take i ++ a :: (pool.str root).drop (i + 1) ∧
      res.2.2 ≤ 147 * log1 (pool.nodeSize root) ∧
      res.1.size ≤ pool.size + 105 * log1 (pool.nodeSize root) := by
  dsimp only [poolSubstChar]
  obtain ⟨hext1, hwf1, hvL, hvR1, hstrL, hstrR1, ht1, hsz1⟩ := poolSplit_spec hwf hv i
  obtain ⟨hext2, hwf2, -, hvR2, -, hstrR2, ht2, hsz2⟩ := poolSplit_spec hwf1 hvR1 1
  have hvL2 := validPtr_of_extends hext2 hvL
  obtain ⟨hextJ, hwfJ, hvJ, hstrJ, -, -, htJ, hszJ⟩ := poolJoin_spec hwf2 a hvL2 hvR2
  have hlen := nodeSize_eq_str_length hwf hv
  have hszR1_le : (pool.poolSplit enc b root i).1.nodeSize (pool.poolSplit enc b root i).2.2.1 ≤
      pool.nodeSize root := by
    rw [nodeSize_eq_str_length hwf1 hvR1, hstrR1, hlen, List.length_drop]; omega
  have hszL2_le : ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).1.nodeSize (pool.poolSplit enc b root i).2.1 ≤
      pool.nodeSize root := by
    rw [nodeSize_of_extends hext2 hvL, nodeSize_eq_str_length hwf1 hvL, hstrL, hlen,
      List.length_take]
    omega
  have hszR2_le : ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).1.nodeSize
      ((pool.poolSplit enc b root i).1.poolSplit enc b
        (pool.poolSplit enc b root i).2.2.1 1).2.2.1 ≤ pool.nodeSize root := by
    rw [nodeSize_eq_str_length hwf2 hvR2, hstrR2, hstrR1, hlen, List.drop_drop, List.length_drop]
    omega
  have hhL2 := nodeHeight_le_four_mul_log1 hwf2 hvL2
  have hhR2 := nodeHeight_le_four_mul_log1 hwf2 hvR2
  have hlogR1 := log1_mono hszR1_le
  have hlogL2 := log1_mono hszL2_le
  have hlogR2 := log1_mono hszR2_le
  have h1 := one_le_log1 (pool.nodeSize root)
  refine ⟨extends_trans hext1 (extends_trans hext2 hextJ), hwfJ, hvJ, ?_, by omega, by omega⟩
  rw [hstrJ, str_of_extends hwf1 hwf2 hext2 hvL, hstrL, hstrR2, hstrR1, List.drop_drop,
    Nat.add_comm]

/-- Persistent substring extraction (`substr s i len`). -/
def poolExtract (enc : α → ZMod p) (b : ZMod p) (pool : FeAVLNodePool α p)
    (root : Option ℕ) (i len : ℕ) : FeAVLNodePool α p × Option ℕ × ℕ :=
  let s1 := pool.poolSplit enc b root i
  let s2 := s1.1.poolSplit enc b s1.2.2.1 len
  (s2.1, s2.2.1, s1.2.2.2 + s2.2.2.2)

theorem poolExtract_spec {enc : α → ZMod p} {b : ZMod p} {pool : FeAVLNodePool α p}
    (hwf : WellFormed enc b pool) {root : Option ℕ} (hv : ValidPtr pool root) (i len : ℕ) :
    let res := pool.poolExtract enc b root i len
    Extends pool res.1 ∧ WellFormed enc b res.1 ∧ ValidPtr res.1 res.2.1 ∧
      res.1.str res.2.1 = substr (pool.str root) i len ∧
      res.2.2 ≤ 114 * log1 (pool.nodeSize root) ∧
      res.1.size ≤ pool.size + 80 * log1 (pool.nodeSize root) := by
  dsimp only [poolExtract]
  obtain ⟨hext1, hwf1, -, hvR1, -, hstrR1, ht1, hsz1⟩ := poolSplit_spec hwf hv i
  obtain ⟨hext2, hwf2, hvM, -, hstrM, -, ht2, hsz2⟩ := poolSplit_spec hwf1 hvR1 len
  have hlen := nodeSize_eq_str_length hwf hv
  have hszR1_le : (pool.poolSplit enc b root i).1.nodeSize (pool.poolSplit enc b root i).2.2.1 ≤
      pool.nodeSize root := by
    rw [nodeSize_eq_str_length hwf1 hvR1, hstrR1, hlen, List.length_drop]; omega
  have hlogR1 := log1_mono hszR1_le
  refine ⟨extends_trans hext1 hext2, hwf2, hvM, ?_, by omega, by omega⟩
  rw [hstrM, hstrR1, take_drop_eq_substr]

end FeAVLNodePool

/-! ### Non-Destructive Equality and LCE Queries on Persistent Pools (`0` Permanent Nodes) -/

/-- `FPSeqFamily` instance for persistent `(pool, root)` handles. Temporary path-copied splits
extend only ephemeral local copies of the pool, adding `0` permanent nodes to the persistent
state while tracking exact temporary-node allocations. -/
def persistentFeAVLFPSeqFamily {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    FPSeqFamily α p enc b where
  Seq := FeAVLNodePool α p × Option ℕ
  Valid pr := pr.1.WellFormed enc b ∧ pr.1.ValidPtr pr.2
  str pr := pr.1.str pr.2
  len pr := pr.1.nodeSize pr.2
  fp pr := pr.1.nodeFp pr.2
  takePrefix pr k :=
    let res := pr.1.poolSplit enc b pr.2 k
    ((res.1, res.2.1), res.2.2.2, res.1.size - pr.1.size)
  dropPrefix pr i :=
    let res := pr.1.poolSplit enc b pr.2 i
    ((res.1, res.2.2.1), res.2.2.2, res.1.size - pr.1.size)
  cTime := 57
  cSpace := 40
  cTime_pos := by decide
  len_eq _ h := FeAVLNodePool.nodeSize_eq_str_length h.1 h.2
  fp_eq _ h := FeAVLNodePool.nodeFp_eq_krFingerprint h.1 h.2
  takePrefix_spec pr k h := by
    dsimp only
    obtain ⟨_, hwf', hvL, -, hstrL, -, ht, hsz⟩ := FeAVLNodePool.poolSplit_spec h.1 h.2 k
    exact ⟨⟨hwf', hvL⟩, hstrL, ht, by omega⟩
  dropPrefix_spec pr i h := by
    dsimp only
    obtain ⟨_, hwf', -, hvR, -, hstrR, ht, hsz⟩ := FeAVLNodePool.poolSplit_spec h.1 h.2 i
    exact ⟨⟨hwf', hvR⟩, hstrR, ht, by omega⟩

/-- Persistent substring equality query (`thm:persistent`): returns `(ans, steps, tempNodes)` and
adds `0` permanent nodes to `pool`. -/
def persistentFeAVLEqual {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (pool : FeAVLNodePool α p) (r1 : Option ℕ) (i : ℕ) (r2 : Option ℕ) (j len : ℕ) :
    Bool × ℕ × ℕ :=
  fpEqual (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j len

/-- Persistent LCE query (`thm:persistent`): returns `(ans, steps, tempNodes)` and adds `0`
permanent nodes to `pool`. -/
def persistentFeAVLLce {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (pool : FeAVLNodePool α p) (r1 : Option ℕ) (i : ℕ) (r2 : Option ℕ) (j : ℕ) :
    ℕ × ℕ × ℕ :=
  fpLce (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j

/-! ### Full-Persistence Version Graph and Space Accounting (`main.tex:375, 408-416`) -/

/-- A fully persistent enhanced AVL state: one shared append-only immutable node pool together with
the history of all versions, where each version is a list of root pointers (`main.tex:375`). -/
@[ext]
structure PersistentFeAVLState (α : Type*) (p : ℕ) where
  /-- Shared append-only node pool. -/
  pool : FeAVLNodePool α p
  /-- List of versions; each version stores root pointers for its string objects. -/
  versions : List (List (Option ℕ))

/-- Every node in the pool is well-formed and every root pointer in every version is valid. -/
def PersistentFeAVLState.Valid {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (st : PersistentFeAVLState α p) : Prop :=
  st.pool.WellFormed enc b ∧ ∀ ver ∈ st.versions, ∀ root ∈ ver, st.pool.ValidPtr root

theorem PersistentFeAVLState.wellFormed_of_valid {α : Type*} {p : ℕ} {enc : α → ZMod p}
    {b : ZMod p} {st : PersistentFeAVLState α p} (hst : st.Valid enc b) :
    st.pool.WellFormed enc b :=
  hst.1

/-- Logical string table of a version `v` inside `st`. -/
def PersistentFeAVLState.versionStrings {α : Type*} {p : ℕ}
    (st : PersistentFeAVLState α p) (v : ℕ) : List (List α) :=
  (st.versions[v]?.getD []).map st.pool.str

/-- Build initial version `0` from an initial list of strings `ws`, allocating exactly `n_0`
nodes where `n_0 = (ws.map List.length).sum`. -/
def PersistentFeAVLState.init {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (ws : List (List α)) : PersistentFeAVLState α p :=
  let rec build (pool : FeAVLNodePool α p) :
      List (List α) → FeAVLNodePool α p × List (Option ℕ)
    | [] => (pool, [])
    | w :: rest =>
      let res := pool.poolMakeString enc b w
      let tail := build res.1 rest
      (tail.1, res.2.1 :: tail.2)
  let res := build FeAVLNodePool.empty ws
  ⟨res.1, [res.2]⟩

private theorem init_build_spec {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∀ (ws : List (List α)) (pool : FeAVLNodePool α p),
      pool.WellFormed enc b →
      let res := PersistentFeAVLState.init.build enc b pool ws
      FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
        (∀ r ∈ res.2, res.1.ValidPtr r) ∧
        res.2.map res.1.str = ws ∧
        res.1.size = pool.size + (ws.map List.length).sum
  | [], pool, hwf => by
    simp only [PersistentFeAVLState.init.build, List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨FeAVLNodePool.extends_refl pool, hwf, by simp, trivial, trivial⟩
  | w :: rest, pool, hwf => by
    simp only [PersistentFeAVLState.init.build, List.map_cons, List.sum_cons]
    obtain ⟨hext1, hwf1, hv1, hstr1, -, hsz1, -⟩ := FeAVLNodePool.poolMakeString_spec hwf w
    obtain ⟨hext2, hwf2, hv2, hstr2, hsz2⟩ := init_build_spec enc b rest _ hwf1
    refine ⟨FeAVLNodePool.extends_trans hext1 hext2, hwf2, ?_, ?_, by omega⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact FeAVLNodePool.validPtr_of_extends hext2 hv1
      · exact hv2 r hr
    · rw [FeAVLNodePool.str_of_extends hwf1 hwf2 hext2 hv1, hstr1, hstr2]

theorem PersistentFeAVLState.init_spec {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (ws : List (List α)) :
    let st := PersistentFeAVLState.init enc b ws
    st.Valid enc b ∧ st.versions.length = 1 ∧ st.versionStrings 0 = ws ∧
      st.pool.size = (ws.map List.length).sum := by
  dsimp only [PersistentFeAVLState.init]
  obtain ⟨-, hwf, hv, hstr, hsz⟩ :=
    init_build_spec enc b ws FeAVLNodePool.empty (FeAVLNodePool.wellFormed_empty enc b)
  refine ⟨⟨hwf, fun ver hver => by
      simp only [List.mem_singleton] at hver; subst hver; exact hv⟩,
    rfl, ?_, ?_⟩
  · simp [PersistentFeAVLState.versionStrings, hstr]
  · rw [FeAVLNodePool.size_empty, Nat.zero_add] at hsz; exact hsz

/-- Fully persistent update operations acting on any existing version(s) in the version DAG
(`main.tex:392`). Every update preserves all prior versions and appends a new version. -/
inductive PersistentUpdateOp (α : Type*) where
  /-- Split string `idx` of version `ver` at position `pos` into two pieces. -/
  | split (ver idx pos : ℕ)
  /-- Concatenate string `idx1` of version `ver1` with string `idx2` of version `ver2`. -/
  | concat (ver1 idx1 ver2 idx2 : ℕ)
  /-- Insert fresh character `a` at position `pos` of string `idx` in version `ver`. -/
  | insertChar (ver idx pos : ℕ) (a : α)
  /-- Delete the character at position `pos` of string `idx` in version `ver`. -/
  | deleteChar (ver idx pos : ℕ)
  /-- Substitute character `a` at position `pos` of string `idx` in version `ver`. -/
  | substChar (ver idx pos : ℕ) (a : α)
  /-- Extract substring `[pos, pos + len)` of string `idx` in version `ver`. -/
  | extract (ver idx pos len : ℕ)
  /-- Introduce a fresh string `w` of length `|w|` as a new version. -/
  | introduce (w : List α)

/-- Number of explicitly inserted fresh characters contributed to `I` by an update
(`main.tex:409`). -/
@[expose] def PersistentUpdateOp.freshChars {α : Type*} : PersistentUpdateOp α → ℕ
  | .insertChar _ _ _ _ => 1
  | .substChar _ _ _ _ => 1
  | .introduce w => w.length
  | _ => 0

/-- Helper to read root pointer `(ver, idx)` from `st`, returning `none` if out of range. -/
def PersistentFeAVLState.getRoot {α : Type*} {p : ℕ}
    (st : PersistentFeAVLState α p) (ver idx : ℕ) : Option ℕ :=
  ((st.versions[ver]?.getD [])[idx]?).join

theorem PersistentFeAVLState.validPtr_getRoot {α : Type*} {p : ℕ} {enc : α → ZMod p}
    {b : ZMod p} {st : PersistentFeAVLState α p} (hst : st.Valid enc b) (ver idx : ℕ) :
    st.pool.ValidPtr (st.getRoot ver idx) := by
  unfold getRoot
  cases hv : st.versions[ver]? with
  | none => exact FeAVLNodePool.validPtr_none st.pool
  | some roots =>
    have hmemV : roots ∈ st.versions := List.mem_of_getElem? hv
    simp only [Option.getD_some]
    cases hr : roots[idx]? with
    | none => exact FeAVLNodePool.validPtr_none st.pool
    | some root => exact hst.2 roots hmemV root (List.mem_of_getElem? hr)

/-- Total length of the string(s) involved in `op` when executed on `st`. -/
def PersistentFeAVLState.involvedLength {α : Type*} {p : ℕ}
    (st : PersistentFeAVLState α p) : PersistentUpdateOp α → ℕ
  | .split ver idx _ => st.pool.nodeSize (st.getRoot ver idx)
  | .concat ver1 idx1 ver2 idx2 =>
    st.pool.nodeSize (st.getRoot ver1 idx1) + st.pool.nodeSize (st.getRoot ver2 idx2)
  | .insertChar ver idx _ _ => st.pool.nodeSize (st.getRoot ver idx)
  | .deleteChar ver idx _ => st.pool.nodeSize (st.getRoot ver idx)
  | .substChar ver idx _ _ => st.pool.nodeSize (st.getRoot ver idx)
  | .extract ver idx _ _ => st.pool.nodeSize (st.getRoot ver idx)
  | .introduce w => w.length

/-- Apply one fully persistent update operation to `st`, returning `(newState, steps)`. -/
def PersistentFeAVLState.applyUpdate {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (st : PersistentFeAVLState α p) (op : PersistentUpdateOp α) :
    PersistentFeAVLState α p × ℕ :=
  match op with
  | .split ver idx pos =>
    let res := st.pool.poolSplit enc b (st.getRoot ver idx) pos
    (⟨res.1, st.versions ++ [[res.2.1, res.2.2.1]]⟩, res.2.2.2)
  | .concat ver1 idx1 ver2 idx2 =>
    let res := st.pool.poolConcat enc b (st.getRoot ver1 idx1) (st.getRoot ver2 idx2)
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .insertChar ver idx pos a =>
    let res := st.pool.poolInsertChar enc b (st.getRoot ver idx) pos a
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .deleteChar ver idx pos =>
    let res := st.pool.poolDeleteChar enc b (st.getRoot ver idx) pos
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .substChar ver idx pos a =>
    let res := st.pool.poolSubstChar enc b (st.getRoot ver idx) pos a
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .extract ver idx pos len =>
    let res := st.pool.poolExtract enc b (st.getRoot ver idx) pos len
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)
  | .introduce w =>
    let res := st.pool.poolMakeString enc b w
    (⟨res.1, st.versions ++ [[res.2.1]]⟩, res.2.2)

/-- Specification of a single fully persistent update: preserves every old version identically,
appends one new valid version, and allocates at most `op.freshChars + 106 * log1 n` permanent
nodes. -/
theorem PersistentFeAVLState.applyUpdate_spec {α : Type*} {p : ℕ} {enc : α → ZMod p}
    {b : ZMod p} {st : PersistentFeAVLState α p} (hst : st.Valid enc b)
    (op : PersistentUpdateOp α) :
    let res := st.applyUpdate enc b op
    res.1.Valid enc b ∧
      FeAVLNodePool.Extends st.pool res.1.pool ∧
      res.1.versions.length = st.versions.length + 1 ∧
      (∀ v < st.versions.length, res.1.versionStrings v = st.versionStrings v) ∧
      res.1.pool.size ≤ st.pool.size + op.freshChars + 106 * log1 (st.involvedLength op) := by
  have hpres : ∀ (pool' : FeAVLNodePool α p) (newVer : List (Option ℕ)),
      FeAVLNodePool.Extends st.pool pool' → pool'.WellFormed enc b →
      (∀ r ∈ newVer, pool'.ValidPtr r) →
      (PersistentFeAVLState.mk pool' (st.versions ++ [newVer])).Valid enc b ∧
        (∀ v < st.versions.length,
          (PersistentFeAVLState.mk pool' (st.versions ++ [newVer])).versionStrings v =
            st.versionStrings v) := by
    intro pool' newVer hext hwf' hvNew
    refine ⟨⟨hwf', fun ver hver => ?_⟩, fun v hv => ?_⟩
    · rcases List.mem_append.mp hver with hold | hnew
      · exact fun r hr => FeAVLNodePool.validPtr_of_extends hext (hst.2 ver hold r hr)
      · rw [List.mem_singleton] at hnew; subst hnew; exact hvNew
    · simp only [PersistentFeAVLState.versionStrings, List.getElem?_append_left hv,
        List.getElem?_eq_getElem hv, Option.getD_some]
      refine List.map_congr_left fun r hr => ?_
      exact FeAVLNodePool.str_of_extends hst.1 hwf' hext
        (hst.2 (st.versions[v]'hv) (List.getElem_mem hv) r hr)
  have hsing : ∀ (pool' : FeAVLNodePool α p) (r' : Option ℕ),
      pool'.ValidPtr r' → ∀ r ∈ [r'], pool'.ValidPtr r := by
    intro pool' r' h r hr; rw [List.mem_singleton] at hr; subst hr; exact h
  have hpair : ∀ (pool' : FeAVLNodePool α p) (r1 r2 : Option ℕ),
      pool'.ValidPtr r1 → pool'.ValidPtr r2 → ∀ r ∈ [r1, r2], pool'.ValidPtr r := by
    intro pool' r1 r2 h1 h2 r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1
    · rw [List.mem_singleton] at hr; subst hr; exact h2
  cases op with
  | split ver idx pos =>
    obtain ⟨hext, hwf', hvL, hvR, -, -, -, hsz⟩ :=
      FeAVLNodePool.poolSplit_spec hst.1 (PersistentFeAVLState.validPtr_getRoot hst ver idx) pos
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hpair _ _ _ hvL hvR)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, PersistentUpdateOp.freshChars, involvedLength]; omega⟩
  | concat ver1 idx1 ver2 idx2 =>
    obtain ⟨hext, hwf', hvC, -, -, hsz⟩ :=
      FeAVLNodePool.poolConcat_spec hst.1
        (PersistentFeAVLState.validPtr_getRoot hst ver1 idx1)
        (PersistentFeAVLState.validPtr_getRoot hst ver2 idx2)
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvC)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, PersistentUpdateOp.freshChars, involvedLength]; omega⟩
  | insertChar ver idx pos a =>
    obtain ⟨hext, hwf', hvI, -, -, hsz⟩ :=
      FeAVLNodePool.poolInsertChar_spec hst.1
        (PersistentFeAVLState.validPtr_getRoot hst ver idx) pos a
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvI)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, PersistentUpdateOp.freshChars, involvedLength]; omega⟩
  | deleteChar ver idx pos =>
    obtain ⟨hext, hwf', hvD, -, -, hsz⟩ :=
      FeAVLNodePool.poolDeleteChar_spec hst.1
        (PersistentFeAVLState.validPtr_getRoot hst ver idx) pos
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvD)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, PersistentUpdateOp.freshChars, involvedLength]; omega⟩
  | substChar ver idx pos a =>
    obtain ⟨hext, hwf', hvS, -, -, hsz⟩ :=
      FeAVLNodePool.poolSubstChar_spec hst.1
        (PersistentFeAVLState.validPtr_getRoot hst ver idx) pos a
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvS)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, PersistentUpdateOp.freshChars, involvedLength]; omega⟩
  | extract ver idx pos len =>
    obtain ⟨hext, hwf', hvE, -, -, hsz⟩ :=
      FeAVLNodePool.poolExtract_spec hst.1
        (PersistentFeAVLState.validPtr_getRoot hst ver idx) pos len
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvE)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, PersistentUpdateOp.freshChars, involvedLength]; omega⟩
  | introduce w =>
    obtain ⟨hext, hwf', hvM, -, -, hsz, -⟩ := FeAVLNodePool.poolMakeString_spec hst.1 w
    obtain ⟨hval, hvers⟩ := hpres _ _ hext hwf' (hsing _ _ hvM)
    exact ⟨hval, hext, by simp [applyUpdate], hvers, by
      simp only [applyUpdate, PersistentUpdateOp.freshChars, involvedLength]; omega⟩

/-- Execute a sequence of `U` fully persistent updates starting from `st`, tracking the maximum
involved string length `n_max`. -/
def PersistentFeAVLState.runUpdates {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    PersistentFeAVLState α p → List (PersistentUpdateOp α) →
      PersistentFeAVLState α p × ℕ
  | st, [] => (st, 0)
  | st, op :: rest =>
    let n_u := st.involvedLength op
    let st1 := (st.applyUpdate enc b op).1
    let (stFinal, nRest) := runUpdates enc b st1 rest
    (stFinal, max n_u nRest)

/-- **Space accounting (`main.tex:408-416`)**: starting from initial strings `ws` of total length
`n_0`, after any sequence `ops` of `U = ops.length` fully persistent updates (with `I` explicitly
inserted fresh characters and `n_max` the maximum length of strings involved in any update), all
`U + 1` versions remain valid and intact and the total permanent pool size is at most
`n_0 + I + 106 * U * log1 n_max = O(n_0 + I + U log n_max)`. -/
theorem persistent_space_accounting {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p)
    (ws : List (List α)) (ops : List (PersistentUpdateOp α)) :
    let st0 := PersistentFeAVLState.init enc b ws
    let res := st0.runUpdates enc b ops
    let n0 := (ws.map List.length).sum
    let I := (ops.map PersistentUpdateOp.freshChars).sum
    let U := ops.length
    let nMax := res.2
    res.1.Valid enc b ∧
      res.1.versions.length = U + 1 ∧
      res.1.versionStrings 0 = ws ∧
      res.1.pool.size ≤ n0 + I + 106 * U * log1 nMax := by
  have hrun : ∀ (ops : List (PersistentUpdateOp α)) (st : PersistentFeAVLState α p),
      st.Valid enc b →
      let res := st.runUpdates enc b ops
      res.1.Valid enc b ∧
        res.1.versions.length = st.versions.length + ops.length ∧
        (∀ v < st.versions.length, res.1.versionStrings v = st.versionStrings v) ∧
        res.1.pool.size ≤ st.pool.size + (ops.map PersistentUpdateOp.freshChars).sum +
          106 * ops.length * log1 res.2 := by
    intro ops
    induction ops with
    | nil =>
      intro st hst
      simp only [PersistentFeAVLState.runUpdates, List.length_nil, Nat.add_zero, List.map_nil,
        List.sum_nil, Nat.mul_zero, Nat.zero_mul]
      exact ⟨hst, trivial, fun _ _ => trivial, le_rfl⟩
    | cons op rest ih =>
      intro st hst
      dsimp only [PersistentFeAVLState.runUpdates]
      obtain ⟨hst1, -, hlen1, hvers1, hsz1⟩ := st.applyUpdate_spec hst op
      obtain ⟨hstF, hlenF, hversF, hszF⟩ := ih (st.applyUpdate enc b op).1 hst1
      have hlog1 : log1 (st.involvedLength op) ≤
          log1 (max (st.involvedLength op) (PersistentFeAVLState.runUpdates enc b
            (st.applyUpdate enc b op).1 rest).2) :=
        log1_mono (le_max_left _ _)
      have hlog2 : log1 (PersistentFeAVLState.runUpdates enc b
            (st.applyUpdate enc b op).1 rest).2 ≤
          log1 (max (st.involvedLength op) (PersistentFeAVLState.runUpdates enc b
            (st.applyUpdate enc b op).1 rest).2) :=
        log1_mono (le_max_right _ _)
      have hmul : rest.length * log1 (PersistentFeAVLState.runUpdates enc b
            (st.applyUpdate enc b op).1 rest).2 ≤
          rest.length * log1 (max (st.involvedLength op) (PersistentFeAVLState.runUpdates enc b
            (st.applyUpdate enc b op).1 rest).2) :=
        Nat.mul_le_mul_left rest.length hlog2
      refine ⟨hstF, by simp [hlenF, hlen1]; omega, fun v hv => ?_, ?_⟩
      · rw [hversF v (by omega), hvers1 v hv]
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hdist : 106 * (rest.length + 1) *
            log1 (max (st.involvedLength op) (PersistentFeAVLState.runUpdates enc b
              (st.applyUpdate enc b op).1 rest).2) =
            106 * rest.length * log1 (max (st.involvedLength op)
              (PersistentFeAVLState.runUpdates enc b (st.applyUpdate enc b op).1 rest).2) +
            106 * log1 (max (st.involvedLength op) (PersistentFeAVLState.runUpdates enc b
              (st.applyUpdate enc b op).1 rest).2) := by
          ring
        have hmul2 : 106 * rest.length * log1 (PersistentFeAVLState.runUpdates enc b
              (st.applyUpdate enc b op).1 rest).2 ≤
            106 * rest.length * log1 (max (st.involvedLength op)
              (PersistentFeAVLState.runUpdates enc b (st.applyUpdate enc b op).1 rest).2) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]
          exact Nat.mul_le_mul_left 106 hmul
        omega
  obtain ⟨hst0, hlen0, hstr0, hsz0⟩ := PersistentFeAVLState.init_spec enc b ws
  obtain ⟨hstF, hlenF, hversF, hszF⟩ := hrun ops (PersistentFeAVLState.init enc b ws) hst0
  refine ⟨hstF, by omega, ?_, by omega⟩
  rw [hversF 0 (by omega), hstr0]

/-! ### Headline Section 4 Theorems (`lem:pathcopy`, `thm:persistent`) -/

/-- **Lemma 4 (`lem:pathcopy`, `main.tex:381-383`)**: a path-copied split or concatenate on an
enhanced AVL tree runs in `O(log n)` worst-case time and allocates `O(log n)` new permanent nodes
in the append-only pool, while leaving every existing version root completely unmodified. -/
theorem lemma_pathcopy {α : Type*} {p : ℕ} (enc : α → ZMod p) (b : ZMod p) :
    ∃ C : ℕ, 0 < C ∧
      (∀ (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ),
        pool.WellFormed enc b → pool.ValidPtr root →
        let res := pool.poolSplit enc b root i
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧ res.1.ValidPtr res.2.2.1 ∧
          (∀ oldRoot, pool.ValidPtr oldRoot → res.1.decode oldRoot = pool.decode oldRoot) ∧
          res.1.str res.2.1 = (pool.str root).take i ∧
          res.1.str res.2.2.1 = (pool.str root).drop i ∧
          res.2.2.2 ≤ C * log1 (pool.nodeSize root) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize root)) ∧
      (∀ (pool : FeAVLNodePool α p) (r1 r2 : Option ℕ),
        pool.WellFormed enc b → pool.ValidPtr r1 → pool.ValidPtr r2 →
        let res := pool.poolConcat enc b r1 r2
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧
          (∀ oldRoot, pool.ValidPtr oldRoot → res.1.decode oldRoot = pool.decode oldRoot) ∧
          res.1.str res.2.1 = pool.str r1 ++ pool.str r2 ∧
          res.2.2 ≤ C * log1 (pool.nodeSize r1 + pool.nodeSize r2) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize r1 + pool.nodeSize r2)) := by
  refine ⟨57, by decide, ?_, ?_⟩
  · intro pool root i hwf hv
    obtain ⟨hext, hwf', hvL, hvR, hstrL, hstrR, ht, hsz⟩ := FeAVLNodePool.poolSplit_spec hwf hv i
    exact ⟨hext, hwf', hvL, hvR,
      fun oldRoot hold => FeAVLNodePool.decode_of_extends hwf hwf' hext hold,
      hstrL, hstrR, ht, by omega⟩
  · intro pool r1 r2 hwf hv1 hv2
    obtain ⟨hext, hwf', hvC, hstrC, ht, hsz⟩ := FeAVLNodePool.poolConcat_spec hwf hv1 hv2
    exact ⟨hext, hwf', hvC,
      fun oldRoot hold => FeAVLNodePool.decode_of_extends hwf hwf' hext hold,
      hstrC, by omega, by omega⟩

/-- **Theorem 3 (`thm:persistent`, `main.tex:396-400`)**: there is a fully persistent dynamic LCE
data structure with the same worst-case query and update time bounds as Theorem 2 (`thm:dynamic`),
creating `O(log n)` new permanent nodes per update (`makeString`, `split`, `concat`, `insertChar`,
`deleteChar`, `substChar`, `extract`), while preserving every old version root unchanged;
non-destructive equality queries create `0` permanent nodes and `O(log n)` temporary nodes in
`O(log n)` worst-case time w.h.p., and LCE queries create `0` permanent nodes and
`O(log n + log² ℓ)` temporary nodes in `O(log n + log² ℓ)` worst-case time w.h.p. -/
theorem theorem_persistent {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    {enc : α → ZMod p} (henc : Function.Injective enc) :
    ∃ C : ℕ, 0 < C ∧
      -- `makeString` in `O(|w|)` worst-case time and `|w|` permanent nodes
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (w : List α),
        pool.WellFormed enc b →
        let res := pool.poolMakeString enc b w
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧ res.1.str res.2.1 = w ∧
          res.1.size = pool.size + w.length ∧ res.2.2 ≤ C * (w.length + 1)) ∧
      -- Read-only `access` in `O(log n)` worst-case time (`0` new nodes)
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ),
        pool.WellFormed enc b → pool.ValidPtr root →
        (pool.poolAccess root i).1 = (pool.str root)[i]? ∧
          (pool.poolAccess root i).2 ≤ C * log1 (pool.nodeSize root)) ∧
      -- Persistent `split`, `concat`, `insertChar`, `deleteChar`, `substChar`, `extract`
      -- in `O(log n)` time and `O(log n)` permanent nodes (preserving every old version)
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ),
        pool.WellFormed enc b → pool.ValidPtr root →
        let res := pool.poolSplit enc b root i
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧ res.1.ValidPtr res.2.2.1 ∧
          res.1.str res.2.1 = (pool.str root).take i ∧
          res.1.str res.2.2.1 = (pool.str root).drop i ∧
          res.2.2.2 ≤ C * log1 (pool.nodeSize root) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize root)) ∧
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (r1 r2 : Option ℕ),
        pool.WellFormed enc b → pool.ValidPtr r1 → pool.ValidPtr r2 →
        let res := pool.poolConcat enc b r1 r2
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧ res.1.str res.2.1 = pool.str r1 ++ pool.str r2 ∧
          res.2.2 ≤ C * log1 (pool.nodeSize r1 + pool.nodeSize r2) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize r1 + pool.nodeSize r2)) ∧
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ) (a : α),
        pool.WellFormed enc b → pool.ValidPtr root →
        let res := pool.poolInsertChar enc b root i a
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧
          res.1.str res.2.1 = (pool.str root).take i ++ a :: (pool.str root).drop i ∧
          res.2.2 ≤ C * log1 (pool.nodeSize root) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize root)) ∧
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ),
        pool.WellFormed enc b → pool.ValidPtr root →
        let res := pool.poolDeleteChar enc b root i
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧
          res.1.str res.2.1 = (pool.str root).take i ++ (pool.str root).drop (i + 1) ∧
          res.2.2 ≤ C * log1 (pool.nodeSize root) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize root)) ∧
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (root : Option ℕ) (i : ℕ) (a : α),
        pool.WellFormed enc b → pool.ValidPtr root →
        let res := pool.poolSubstChar enc b root i a
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧
          res.1.str res.2.1 = (pool.str root).take i ++ a :: (pool.str root).drop (i + 1) ∧
          res.2.2 ≤ C * log1 (pool.nodeSize root) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize root)) ∧
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (root : Option ℕ) (i len : ℕ),
        pool.WellFormed enc b → pool.ValidPtr root →
        let res := pool.poolExtract enc b root i len
        FeAVLNodePool.Extends pool res.1 ∧ res.1.WellFormed enc b ∧
          res.1.ValidPtr res.2.1 ∧
          res.1.str res.2.1 = substr (pool.str root) i len ∧
          res.2.2 ≤ C * log1 (pool.nodeSize root) ∧
          res.1.size - pool.size ≤ C * log1 (pool.nodeSize root)) ∧
      -- Non-destructive `equal`: `O(log n)` time and `O(log n)` temporary nodes (`0` permanent),
      -- correct w.h.p.
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (r1 r2 : Option ℕ) (i j len : ℕ),
        pool.WellFormed enc b → pool.ValidPtr r1 → pool.ValidPtr r2 →
        let res := persistentFeAVLEqual enc b pool r1 i r2 j len
        res.1 = krEqualPure enc b (pool.str r1) i (pool.str r2) j len ∧
          res.2.1 ≤ C * log1 (pool.nodeSize r1 + pool.nodeSize r2) ∧
          res.2.2 ≤ C * log1 (pool.nodeSize r1 + pool.nodeSize r2)) ∧
      (∀ (s t : List α) (i j len : ℕ), i + len ≤ s.length → j + len ≤ t.length →
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krEqualPure enc b.val s i t j len ≠ decide (substr s i len = substr t j len) } ≤
          ((len - 1 : ℕ) : ℝ≥0∞) / (p - 1 : ℕ)) ∧
      -- Non-destructive `lce`: `O(log n + log² ℓ)` time and temporary nodes (`0` permanent),
      -- correct w.h.p.
      (∀ (b : ZMod p) (pool : FeAVLNodePool α p) (r1 r2 : Option ℕ) (i j : ℕ),
        pool.WellFormed enc b → pool.ValidPtr r1 → pool.ValidPtr r2 →
        let res := persistentFeAVLLce enc b pool r1 i r2 j
        res.1 = krLcePure enc b (pool.str r1) i (pool.str r2) j ∧
          res.2.1 ≤ C * (log1 (pool.nodeSize r1 + pool.nodeSize r2) + (log1 res.1) ^ 2) ∧
          res.2.2 ≤ C * (log1 (pool.nodeSize r1 + pool.nodeSize r2) + (log1 res.1) ^ 2)) ∧
      (∀ (s t : List α) (i j : ℕ),
        (PMF.uniformOfFintype (KRBase p)).toOuterMeasure
          { b | krLcePure enc b.val s i t j ≠ lce s i t j } ≤
          (((2 * log1 (s.length + t.length) + 3) * (s.length + t.length) : ℕ) : ℝ≥0∞) /
            (p - 1 : ℕ)) := by
  refine ⟨3712, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b pool w hwf
    obtain ⟨hext, hwf', hv, hstr, -, hsz, ht⟩ := FeAVLNodePool.poolMakeString_spec hwf w
    exact ⟨hext, hwf', hv, hstr, hsz, by omega⟩
  · intro b pool root i hwf hv
    obtain ⟨hacc, ht⟩ := FeAVLNodePool.poolAccess_spec hwf hv i
    exact ⟨hacc, by omega⟩
  · intro b pool root i hwf hv
    obtain ⟨hext, hwf', hvL, hvR, hstrL, hstrR, ht, hsz⟩ := FeAVLNodePool.poolSplit_spec hwf hv i
    exact ⟨hext, hwf', hvL, hvR, hstrL, hstrR, by omega, by omega⟩
  · intro b pool r1 r2 hwf hv1 hv2
    obtain ⟨hext, hwf', hvC, hstrC, ht, hsz⟩ := FeAVLNodePool.poolConcat_spec hwf hv1 hv2
    exact ⟨hext, hwf', hvC, hstrC, by omega, by omega⟩
  · intro b pool root i a hwf hv
    obtain ⟨hext, hwf', hvI, hstrI, ht, hsz⟩ := FeAVLNodePool.poolInsertChar_spec hwf hv i a
    exact ⟨hext, hwf', hvI, hstrI, by omega, by omega⟩
  · intro b pool root i hwf hv
    obtain ⟨hext, hwf', hvD, hstrD, ht, hsz⟩ := FeAVLNodePool.poolDeleteChar_spec hwf hv i
    exact ⟨hext, hwf', hvD, hstrD, by omega, by omega⟩
  · intro b pool root i a hwf hv
    obtain ⟨hext, hwf', hvS, hstrS, ht, hsz⟩ := FeAVLNodePool.poolSubstChar_spec hwf hv i a
    exact ⟨hext, hwf', hvS, hstrS, by omega, by omega⟩
  · intro b pool root i len hwf hv
    obtain ⟨hext, hwf', hvE, hstrE, ht, hsz⟩ := FeAVLNodePool.poolExtract_spec hwf hv i len
    exact ⟨hext, hwf', hvE, hstrE, by omega, by omega⟩
  · intro b pool r1 r2 i j len hwf hv1 hv2
    dsimp only [persistentFeAVLEqual]
    obtain ⟨heq, ht, hsp⟩ :=
      fpEqual_spec (persistentFeAVLFPSeqFamily enc b) (s := (pool, r1)) (t := (pool, r2))
        ⟨hwf, hv1⟩ ⟨hwf, hv2⟩ i j len
    have hpos := one_le_log1 (pool.nodeSize r1 + pool.nodeSize r2)
    have ht' : (fpEqual (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j len).2.1 ≤
        4 * 57 * log1 (pool.nodeSize r1 + pool.nodeSize r2) + 3 := ht
    have hsp' : (fpEqual (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j len).2.2 ≤
        4 * 40 * log1 (pool.nodeSize r1 + pool.nodeSize r2) := hsp
    exact ⟨heq, by omega, by omega⟩
  · intro s t i j len hs ht
    exact krEqualPure_error_prob_le henc hs ht
  · intro b pool r1 r2 i j hwf hv1 hv2
    dsimp only [persistentFeAVLLce]
    obtain ⟨heq, ht, hsp⟩ :=
      fpLce_spec (persistentFeAVLFPSeqFamily enc b) (s := (pool, r1)) (t := (pool, r2))
        ⟨hwf, hv1⟩ ⟨hwf, hv2⟩ i j
    have ht' : (fpLce (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j).2.1 ≤
        (16 * 57 + 10) * log1 (pool.nodeSize r1 + pool.nodeSize r2) +
          (64 * 57 + 64) *
            (log1 (fpLce (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j).1) ^ 2 := ht
    have hsp' : (fpLce (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j).2.2 ≤
        16 * 40 * log1 (pool.nodeSize r1 + pool.nodeSize r2) +
          64 * 40 *
            (log1 (fpLce (persistentFeAVLFPSeqFamily enc b) (pool, r1) i (pool, r2) j).1) ^ 2 := hsp
    exact ⟨heq, by omega, by omega⟩
  · intro s t i j
    exact krLcePure_error_prob_le henc s i t j

end Papers.arxiv_2607_01580
