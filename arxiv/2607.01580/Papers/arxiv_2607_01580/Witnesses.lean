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

public import Papers.arxiv_2607_01580.FeAVLTree
public import Papers.arxiv_2607_01580.PersistentFeAVL
public import Papers.arxiv_2607_01580.SplayBad
public import Papers.arxiv_2607_01580.AVLGrammar

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate witnesses inhabiting the joint hypotheses of
every main structure and headline theorem in `Papers.arxiv_2607_01580`, confirming that no
statement is vacuously true:

* Nontrivial alphabet `Fin 16`, prime modulus `p = 101`, injective encoding
  `witnessEnc : Fin 16 → ZMod 101`, and nonzero Karp--Rabin base `b = 7 ∈ KRBase 101`.
* Concrete strings of length `≥ 8` with nontrivial LCE (`lce s 0 t 1 = 4`) and a periodic
  length-`9` string whose LZ77 parse has `3 < 9` factors with a genuine self-overlapping copy.
* End-to-end joint witnesses for Sections 2–5 (`feAVL_hasLogUpdatePath`, `theorem_dynamic`,
  `lemma_pathcopy`, `theorem_persistent`, `persistent_space_accounting`, `proposition_splaybad`,
  `lemma_grammarconcat`, `lemma_grammarsplit`, `theorem_rytter`, `theorem_grammarpersistent`,
  `corollary_mininitial`).

## Main results

* `Papers.arxiv_2607_01580.witness_dynamic_nonvacuous`
* `Papers.arxiv_2607_01580.witness_persistent_branching_nonvacuous`
* `Papers.arxiv_2607_01580.witness_splaybad_nonvacuous`
* `Papers.arxiv_2607_01580.witness_grammar_rytter_nonvacuous`
-/

public section

namespace Papers.arxiv_2607_01580

open Cslib.Algorithms.Lean.LempelZiv

/-- Concrete injective character encoding `Fin 16 → ZMod 101` for witness instances. -/
def witnessEnc : Fin 16 → ZMod 101 := fun c => (c.val : ZMod 101)

private theorem witnessEnc_injective : Function.Injective witnessEnc := by
  intro a b h
  have ha : a.val < 101 := Nat.lt_trans a.isLt (by decide)
  have hb : b.val < 101 := Nat.lt_trans b.isLt (by decide)
  have hval : (a.val : ZMod 101).val = (b.val : ZMod 101).val := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact Fin.ext hval

/-- Concrete nonzero Karp--Rabin base `7 ∈ KRBase 101`. -/
def witnessBase : KRBase 101 := ⟨7, by decide⟩

/-- First concrete length-8 test string over `Fin 16`. -/
def witnessStrA : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Second concrete length-8 test string over `Fin 16` (`lce witnessStrA 0 witnessStrB 1 = 4`). -/
def witnessStrB : List (Fin 16) := [9, 0, 1, 2, 3, 8, 6, 7]

/-- Concrete length-9 periodic string over `Fin 16` with LZ77 complexity `3`. -/
def witnessPeriodic : List (Fin 16) := [0, 1, 0, 1, 0, 1, 0, 1, 2]

/-- Joint non-vacuity witness for Sections 2–3 (`def:logpath`, `lem:splitconcat`, `lem:rangefp`,
`cor:equal`, `lem:lce`, `thm:dynamic`): nontrivial alphabet `Fin 16`, prime `p = 101`, length-8
strings with exact `lce = 4`, valid balanced `FeAVLTree`s, and concrete `theorem_dynamic`
instantiation. -/
theorem witness_dynamic_nonvacuous :
    lce witnessStrA 0 witnessStrB 1 = 4 ∧
      ∃ C : ℕ, 0 < C ∧
        let tA := (FeAVLTree.makeString witnessEnc witnessBase.val witnessStrA).1
        let tB := (FeAVLTree.makeString witnessEnc witnessBase.val witnessStrB).1
        FeAVLTree.Valid witnessEnc witnessBase.val tA ∧
          FeAVLTree.Valid witnessEnc witnessBase.val tB ∧
          tA.toList = witnessStrA ∧ tB.toList = witnessStrB ∧
          tA.size = 8 ∧ tB.size = 8 ∧
          HasLogUpdatePath (feAVLSequenceTreeFamily witnessEnc witnessBase.val) ∧
          (feAVLLce witnessEnc witnessBase.val tA 0 tB 1).2.1 ≤
            C * (log1 (tA.size + tB.size) +
              (log1 (feAVLLce witnessEnc witnessBase.val tA 0 tB 1).1) ^ 2) := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hlce : lce witnessStrA 0 witnessStrB 1 = 4 := by
    apply Nat.le_antisymm
    · by_contra h
      have h5 : 5 ≤ lce witnessStrA 0 witnessStrB 1 := by omega
      have heq := ((le_lce_iff (by decide : 0 ≤ witnessStrA.length)
        (by decide : 1 ≤ witnessStrB.length)).mp h5).2.2
      exact absurd heq (by decide)
    · exact (le_lce_iff (by decide : 0 ≤ witnessStrA.length)
        (by decide : 1 ≤ witnessStrB.length)).mpr ⟨by decide, by decide, by decide⟩
  obtain ⟨C, hC, -, hmk, -, -, -, -, -, hlceSpec, -⟩ :=
    theorem_dynamic (p := 101) witnessEnc_injective
  obtain ⟨hvA, hstrA, -⟩ := hmk witnessBase.val witnessStrA
  obtain ⟨hvB, hstrB, -⟩ := hmk witnessBase.val witnessStrB
  obtain ⟨-, htime⟩ := hlceSpec witnessBase.val _ _ 0 1 hvA hvB
  refine ⟨hlce, C, hC, hvA, hvB, hstrA, hstrB, ?_, ?_,
    feAVL_hasLogUpdatePath witnessEnc witnessBase.val, htime⟩
  · rw [hvA.size_eq_length, hstrA]; rfl
  · rw [hvB.size_eq_length, hstrB]; rfl

/-- Joint non-vacuity witness for Section 4 (`lem:pathcopy`, `thm:persistent`,
`persistent_space_accounting`): constructs a branching 4-version DAG from two length-8 strings,
where later versions branch repeatedly off untouched version `0`, and confirms version `0` remains
completely unmodified while satisfying the `O(n_0 + I + U log n_max)` permanent node bound. -/
theorem witness_persistent_branching_nonvacuous :
    let ws : List (List (Fin 16)) := [witnessStrA, witnessStrB]
    let ops : List (PersistentUpdateOp (Fin 16)) :=
      [ .insertChar 0 0 2 10,
        .concat 0 0 1 0,
        .split 0 1 4 ]
    let st0 := PersistentFeAVLState.init witnessEnc witnessBase.val ws
    let res := st0.runUpdates witnessEnc witnessBase.val ops
    res.1.Valid witnessEnc witnessBase.val ∧
      res.1.versions.length = 4 ∧
      res.1.versionStrings 0 = ws ∧
      res.1.pool.size ≤ 16 + 1 + 106 * 3 * log1 res.2 ∧
      (∃ C : ℕ, 0 < C ∧
        (persistentFeAVLLce witnessEnc witnessBase.val res.1.pool
            (res.1.getRoot 0 0) 0 (res.1.getRoot 0 1) 1).2.1 ≤
          C * (log1 (res.1.pool.nodeSize (res.1.getRoot 0 0) +
              res.1.pool.nodeSize (res.1.getRoot 0 1)) +
            (log1 (persistentFeAVLLce witnessEnc witnessBase.val res.1.pool
              (res.1.getRoot 0 0) 0 (res.1.getRoot 0 1) 1).1) ^ 2)) := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  let ws : List (List (Fin 16)) := [witnessStrA, witnessStrB]
  let ops : List (PersistentUpdateOp (Fin 16)) :=
    [ .insertChar 0 0 2 10,
      .concat 0 0 1 0,
      .split 0 1 4 ]
  obtain ⟨hv, hlen, hv0, hsz⟩ :=
    persistent_space_accounting witnessEnc witnessBase.val ws ops
  obtain ⟨C, hC, -, -, -, -, -, -, -, -, -, -, hlceSpec, -⟩ :=
    theorem_persistent (p := 101) witnessEnc_injective
  have hwf := PersistentFeAVLState.wellFormed_of_valid hv
  have hr0 := PersistentFeAVLState.validPtr_getRoot hv 0 0
  have hr1 := PersistentFeAVLState.validPtr_getRoot hv 0 1
  obtain ⟨-, htime, -⟩ := hlceSpec witnessBase.val _ _ _ 0 1 hwf hr0 hr1
  have hsz' :
      ((PersistentFeAVLState.init witnessEnc witnessBase.val ws).runUpdates
          witnessEnc witnessBase.val ops).1.pool.size ≤
        16 + 1 + 106 * 3 * log1
          ((PersistentFeAVLState.init witnessEnc witnessBase.val ws).runUpdates
            witnessEnc witnessBase.val ops).2 := by
    have hn0 : (ws.map List.length).sum = 16 := rfl
    have hI : (ops.map PersistentUpdateOp.freshChars).sum = 1 := rfl
    have hU : ops.length = 3 := rfl
    rw [hn0, hI, hU] at hsz
    exact hsz
  exact ⟨hv, hlen, hv0, hsz', C, hC, htime⟩

/-- Joint non-vacuity witness for Section 4.3 (`prop:splaybad`): at `n = 5` characters and `q = 3`
independent persistent accesses from the same left-chain version, each access takes `5` visits
(`4` rotations) and allocates `5` new nodes, totaling `15` visits and `15` new nodes. -/
theorem witness_splaybad_nonvacuous :
    ∃ (pool : SplayPool ℕ) (ver : Option ℕ) (pos : Fin 5),
      pool.WellFormed ∧ pool.ValidPtr ver ∧
      Cslib.DataStructure.SearchTree.Ordered (pool.decode ver) ∧
      (pool.decode ver).numNodes = 5 ∧
      (pool.pathCopyAccess ver pos.val).2.2 = 5 ∧
      (pool.pathCopyAccess ver pos.val).1.size - pool.size = 5 ∧
      (pool.repeatPersistentAccess ver pos.val 3).2 = 15 ∧
      (pool.repeatPersistentAccess ver pos.val 3).1.size - pool.size = 15 := by
  obtain ⟨pool, ver, pos, hwf, hptr, hord, hnum, -, ⟨hvis, halloc, -⟩, ⟨hqvis, hqalloc, -⟩⟩ :=
    proposition_splaybad 5 (by decide) 3
  exact ⟨pool, ver, pos, hwf, hptr, hord, hnum, hvis, halloc, hqvis, hqalloc⟩

/-- Joint non-vacuity witness for Sections 2.4 & 5 (`thm:rytter`, `lem:grammarconcat`,
`lem:grammarsplit`, `thm:grammarpersistent`, `cor:mininitial`): on the length-`9` periodic string
`[0, 1, 0, 1, 0, 1, 0, 1, 2]` whose canonical LZ77 parse has `3` factors (including a genuine
self-overlapping periodic factor), builds the minimum initial AVL grammar, applies `3` branching
persistent grammar updates, and verifies exact version preservation and permanent size bounds. -/
theorem witness_grammar_rytter_nonvacuous :
    witnessPeriodic.length = 9 ∧
      LZ77.complexity witnessPeriodic = 3 ∧
      ∃ C : ℕ, 0 < C ∧
        let init :=
          minInitialGrammar witnessEnc witnessBase.val witnessPeriodic.length
            (LZ77.parse witnessPeriodic.length witnessPeriodic)
        let ops : List (GrammarUpdateOp (Fin 16)) :=
          [ .insertChar 0 0 3 11,
            .concat 0 0 1 0,
            .deleteChar 0 0 2 ]
        let st0 : PersistentGrammarState (Fin 16) 101 := ⟨init.1, [[init.2]]⟩
        let res := st0.runUpdates witnessEnc witnessBase.val ops
        init.1.WellFormed witnessEnc witnessBase.val ∧
          init.1.ValidRoot init.2 ∧
          init.1.valOpt init.2 = witnessPeriodic ∧
          init.1.size ≤ C * min 9 (3 * log1 9) ∧
          res.1.Valid witnessEnc witnessBase.val ∧
          res.1.versions.length = 4 ∧
          res.1.versionStrings 0 = [witnessPeriodic] ∧
          res.1.pool.size ≤ C * (min 9 (3 * log1 9) + 1 + 3 * log1 res.2) := by
  have hlen : witnessPeriodic.length = 9 := rfl
  have hcomp : LZ77.complexity witnessPeriodic = 3 := by decide
  obtain ⟨C, hC, hcor⟩ :=
    corollary_mininitial_parse (α := Fin 16) (p := 101) witnessEnc witnessBase.val
  let ops : List (GrammarUpdateOp (Fin 16)) :=
    [ .insertChar 0 0 3 11,
      .concat 0 0 1 0,
      .deleteChar 0 0 2 ]
  obtain ⟨hwf0, hv0, hval0, hsz0, hwfF, hlenF, hversF, hszF⟩ := hcor witnessPeriodic ops
  have hI : (ops.map GrammarUpdateOp.freshChars).sum = 1 := rfl
  have hU : ops.length = 3 := rfl
  have hsz0' : (minInitialGrammar witnessEnc witnessBase.val witnessPeriodic.length
      (LZ77.parse witnessPeriodic.length witnessPeriodic)).1.size ≤ C * min 9 (3 * log1 9) := by
    have hmin : min witnessPeriodic.length (LZ77.complexity witnessPeriodic *
        log1 witnessPeriodic.length) = min 9 (3 * log1 9) := by rw [hlen, hcomp]
    rw [← hmin]; exact hsz0
  have hszF' : (PersistentGrammarState.runUpdates witnessEnc witnessBase.val
      ⟨(minInitialGrammar witnessEnc witnessBase.val witnessPeriodic.length
          (LZ77.parse witnessPeriodic.length witnessPeriodic)).1,
        [[(minInitialGrammar witnessEnc witnessBase.val witnessPeriodic.length
          (LZ77.parse witnessPeriodic.length witnessPeriodic)).2]]⟩ ops).1.pool.size ≤
      C * (min 9 (3 * log1 9) + 1 + 3 * log1
        (PersistentGrammarState.runUpdates witnessEnc witnessBase.val
          ⟨(minInitialGrammar witnessEnc witnessBase.val witnessPeriodic.length
              (LZ77.parse witnessPeriodic.length witnessPeriodic)).1,
            [[(minInitialGrammar witnessEnc witnessBase.val witnessPeriodic.length
              (LZ77.parse witnessPeriodic.length witnessPeriodic)).2]]⟩ ops).2) := by
    have hmin : min witnessPeriodic.length (LZ77.complexity witnessPeriodic *
        log1 witnessPeriodic.length) = min 9 (3 * log1 9) := by rw [hlen, hcomp]
    rw [← hmin, ← hI, ← hU]
    exact hszF
  exact ⟨hlen, hcomp, C, hC, hwf0, hv0, hval0, hsz0', hwfF, hlenF, hversF, hszF'⟩

end Papers.arxiv_2607_01580
