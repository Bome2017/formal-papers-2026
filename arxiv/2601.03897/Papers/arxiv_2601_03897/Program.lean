module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Implementing Binary Search Trees in GP 2 (Extended Abstract)", arXiv:2601.03897v1,
   https://arxiv.org/abs/2601.03897v1, DOI: https://doi.org/10.4204/EPTCS.440.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03897.GP2
public import Papers.arxiv_2601_03897.BSTSpec
import Mathlib.Tactic.Simps.Basic

/-!
# The GP 2 Program `bst`: Literal Rules, Minimal Repair, and Discrepancy Counterexamples

This module encodes every GP 2 transformation rule and procedure of the program `bst` from
Figures 2 and 3 of `arXiv:2601.03897` (`main.tex:109-601`), together with its minimal repair
`repairedMainProg` addressing four concrete presentation discrepancies in the printed figures.

## Main definitions

- Shared rules (`ruleInsert`, `ruleSearch`, `ruleDelete`, `ruleNextOp`, `ruleAddLeaf`,
  `ruleMatch`, `ruleGoRight1`, `ruleGoLeft1`, `ruleGoLeft2`, `ruleGoRight2`, `ruleSaveNode`,
  `ruleSwap1`–`ruleSwap6`): identical between the literal figures and the repaired program.
- Literal Figure 2–3 rules and program (`ruleMakeRootLiteral`, `ruleRootLiteral`,
  `ruleAddRootLiteral`, `ruleDeleteLeafLiteral`, `ruleDeleteMidlLiteral`, `literalMainProg`,
  `literalInsertProg`, `literalSearchProg`, `literalDeleteProg`).
- Minimal repaired rules and program (`ruleMakeRoot`, `ruleRoot`, `ruleAddRoot`, `ruleDeleteLeaf`,
  `ruleDeleteMidl`, `ruleUnrootGrey`, `repairedMainProg`, `repairedInsertProg`,
  `repairedSearchProg`, `repairedDeleteProg`).

## Main results

- `wellFormed_repairedRules`, `sizeBounds_repairedRules`: well-formedness and uniform rule-size
  bounds for all 23 rules of `repairedMainProg`.
- `wellFormed_literalRules`: well-formedness of the five literal Figure 2–3 rules that differ
  from `allRepairedRules`.
-/

public section

namespace Papers.arxiv_2601_03897

/-! ### Helper constructors for rule nodes and edges -/

/-- Shorthand constructor for a GP 2 rule node. -/
public abbrev rNode (id : ℕ) (lbl : LabelExpr) (m : NodeMarkPat) (r : Bool) : RuleNode :=
  ⟨id, lbl, m, r⟩

/-- Shorthand constructor for an unlabelled GP 2 rule edge with optional mark. -/
public abbrev rEdge (id s t : ℕ) (m : EdgeMark := .none) : RuleEdge :=
  ⟨id, s, t, [], m⟩

/-! ### Shared GP 2 Rules (Figures 2 & 3, `main.tex:129-597`) -/

/-- `insert(n:int)` (`main.tex:132-139`): tests whether the current rooted instruction node is
`"i":n`. -/
@[expose, simps] public def ruleInsert : Rule where
  name := "insert"
  lhsNodes := [rNode 1 [.litChar 'i', .intVar "n"] (.exact .none) true]
  lhsEdges := []
  rhsNodes := [rNode 1 [.litChar 'i', .intVar "n"] (.exact .none) true]
  rhsEdges := []

/-- `search(n:int)` (`main.tex:145-152`): tests whether the current rooted instruction node is
`"s":n`. -/
@[expose, simps] public def ruleSearch : Rule where
  name := "search"
  lhsNodes := [rNode 1 [.litChar 's', .intVar "n"] (.exact .none) true]
  lhsEdges := []
  rhsNodes := [rNode 1 [.litChar 's', .intVar "n"] (.exact .none) true]
  rhsEdges := []

/-- `delete(n:int)` (`main.tex:158-165`): tests whether the current rooted instruction node is
`"d":n`. -/
@[expose, simps] public def ruleDelete : Rule where
  name := "delete"
  lhsNodes := [rNode 1 [.litChar 'd', .intVar "n"] (.exact .none) true]
  lhsEdges := []
  rhsNodes := [rNode 1 [.litChar 'd', .intVar "n"] (.exact .none) true]
  rhsEdges := []

/-- `next_op(x,y:list)` (`main.tex:172-184`): advances the instruction root along an unmarked
linked-list edge. -/
@[expose, simps] public def ruleNextOp : Rule where
  name := "next_op"
  lhsNodes :=
    [ rNode 1 [.listVar "x"] (.exact .none) true
    , rNode 2 [.listVar "y"] (.exact .none) false ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [.listVar "x"] (.exact .none) false
    , rNode 2 [.listVar "y"] (.exact .none) true ]
  rhsEdges := [rEdge 1 1 2]

/-- `add_leaf(a,x:int)` (`main.tex:231-241`): attaches a new unrooted grey child labelled `a` to
the rooted grey node `x` and unroots `x`. -/
@[expose, simps] public def ruleAddLeaf : Rule where
  name := "add_leaf"
  lhsNodes :=
    [ rNode 1 [.intVar "x"] (.exact .grey) true
    , rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true ]
  lhsEdges := []
  rhsNodes :=
    [ rNode 1 [.intVar "x"] (.exact .grey) false
    , rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true
    , rNode 3 [.intVar "a"] (.exact .grey) false ]
  rhsEdges := [rEdge 1 1 3]

/-- `match(o:char;a:int)` (`main.tex:247-256`): matches equal keys between the rooted grey BST
node and the rooted instruction node, adding a dashed edge from instruction to BST node. -/
@[expose, simps] public def ruleMatch : Rule where
  name := "match"
  lhsNodes :=
    [ rNode 1 [.intVar "a"] (.exact .grey) true
    , rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true ]
  lhsEdges := []
  rhsNodes :=
    [ rNode 1 [.intVar "a"] (.exact .grey) true
    , rNode 2 [.charVar "o", .intVar "a"] (.exact .none) true ]
  rhsEdges := [rEdge 1 2 1 .dashed]

/-- `go_right1(o:char;x,n,m:int)` (`main.tex:262-275`): moves the grey root down to a child with
`m > n` when the instruction key satisfies `x > n`. -/
@[expose, simps] public def ruleGoRight1 : Rule where
  name := "go_right1"
  lhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) true
    , rNode 2 [.intVar "m"] (.exact .grey) false
    , rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) false
    , rNode 2 [.intVar "m"] (.exact .grey) true
    , rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true ]
  rhsEdges := [rEdge 1 1 2]
  cond := .and (.intGt "m" "n") (.intGt "x" "n")

/-- `go_left1(o:char;x,n,m:int)` (`main.tex:281-294`): moves the grey root down to a child with
`m < n` when the instruction key satisfies `x < n`. -/
@[expose, simps] public def ruleGoLeft1 : Rule where
  name := "go_left1"
  lhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) true
    , rNode 2 [.intVar "m"] (.exact .grey) false
    , rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) false
    , rNode 2 [.intVar "m"] (.exact .grey) true
    , rNode 3 [.charVar "o", .intVar "x"] (.exact .none) true ]
  rhsEdges := [rEdge 1 1 2]
  cond := .and (.intLt "m" "n") (.intLt "x" "n")

/-- `go_left2(n,m:int)` (`main.tex:300-311`): moves the grey root to its left child (`m < n`). -/
@[expose, simps] public def ruleGoLeft2 : Rule where
  name := "go_left2"
  lhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) true
    , rNode 2 [.intVar "m"] (.exact .grey) false ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) false
    , rNode 2 [.intVar "m"] (.exact .grey) true ]
  rhsEdges := [rEdge 1 1 2]
  cond := .intLt "m" "n"

/-- `go_right2(n,m:int)` (`main.tex:317-328`): moves the grey root to its right child (`m > n`). -/
@[expose, simps] public def ruleGoRight2 : Rule where
  name := "go_right2"
  lhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) true
    , rNode 2 [.intVar "m"] (.exact .grey) false ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [.intVar "n"] (.exact .grey) false
    , rNode 2 [.intVar "m"] (.exact .grey) true ]
  rhsEdges := [rEdge 1 1 2]
  cond := .intGt "m" "n"

/-- `save_node(x:list)` (`main.tex:396-404`): attaches a fresh rooted red marker node with a red
edge pointing to the rooted grey node to be deleted. -/
@[expose, simps] public def ruleSaveNode : Rule where
  name := "save_node"
  lhsNodes := [rNode 1 [.listVar "x"] (.exact .grey) true]
  lhsEdges := []
  rhsNodes :=
    [ rNode 1 [.listVar "x"] (.exact .grey) true
    , rNode 2 [] (.exact .red) true ]
  rhsEdges := [rEdge 1 2 1 .red]

/-- `swap1(a,b,c,d,e,f,g:list)` (`main.tex:410-442`): swaps saved node `5` (`e`) with LKCLS
`2` (`b`) at depth ≥ 3 when `2` has a left child `3` (`c`), deleting the red marker `8`. -/
@[expose, simps] public def ruleSwap1 : Rule where
  name := "swap1"
  lhsNodes :=
    [ rNode 1 [.listVar "a"] (.exact .grey) false
    , rNode 2 [.listVar "b"] (.exact .grey) true
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 4 [.listVar "d"] .any false
    , rNode 5 [.listVar "e"] (.exact .grey) false
    , rNode 6 [.listVar "f"] (.exact .grey) false
    , rNode 7 [.listVar "g"] (.exact .grey) false
    , rNode 8 [] (.exact .red) true ]
  lhsEdges :=
    [ rEdge 1 1 2, rEdge 2 2 3, rEdge 3 4 5, rEdge 4 8 5 .red, rEdge 5 5 6, rEdge 6 5 7 ]
  rhsNodes :=
    [ rNode 1 [.listVar "a"] (.exact .grey) false
    , rNode 5 [.listVar "e"] (.exact .grey) true
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 4 [.listVar "d"] .any false
    , rNode 2 [.listVar "b"] (.exact .grey) false
    , rNode 6 [.listVar "f"] (.exact .grey) false
    , rNode 7 [.listVar "g"] (.exact .grey) false ]
  rhsEdges :=
    [ rEdge 11 1 5, rEdge 12 5 3, rEdge 13 4 2, rEdge 14 2 6, rEdge 15 2 7 ]

/-- `swap2(a,b,d,e,f,g:list)` (`main.tex:447-478`): swaps saved node `5` (`e`) with leaf LKCLS
`2` (`b`) at depth ≥ 3 (`outdeg(2) = 0`), deleting the red marker `8`. -/
@[expose, simps] public def ruleSwap2 : Rule where
  name := "swap2"
  lhsNodes :=
    [ rNode 1 [.listVar "a"] (.exact .grey) false
    , rNode 2 [.listVar "b"] (.exact .grey) true
    , rNode 4 [.listVar "d"] .any false
    , rNode 5 [.listVar "e"] (.exact .grey) false
    , rNode 6 [.listVar "f"] (.exact .grey) false
    , rNode 7 [.listVar "g"] (.exact .grey) false
    , rNode 8 [] (.exact .red) true ]
  lhsEdges :=
    [ rEdge 1 1 2, rEdge 3 4 5, rEdge 4 8 5 .red, rEdge 5 5 6, rEdge 6 5 7 ]
  rhsNodes :=
    [ rNode 1 [.listVar "a"] (.exact .grey) false
    , rNode 5 [.listVar "e"] (.exact .grey) true
    , rNode 4 [.listVar "d"] .any false
    , rNode 2 [.listVar "b"] (.exact .grey) false
    , rNode 6 [.listVar "f"] (.exact .grey) false
    , rNode 7 [.listVar "g"] (.exact .grey) false ]
  rhsEdges :=
    [ rEdge 11 1 5, rEdge 13 4 2, rEdge 14 2 6, rEdge 15 2 7 ]
  cond := .outdegEq 2 0

/-- `swap3(a,b,c,d,e,f:list)` (`main.tex:483-509`): swaps saved node `2` (`b`) with depth-2 LKCLS
`5` (`e`) having left child `6` (`f`), deleting the red marker `7`. -/
@[expose, simps] public def ruleSwap3 : Rule where
  name := "swap3"
  lhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 2 [.listVar "b"] (.exact .grey) false
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 4 [.listVar "d"] (.exact .grey) false
    , rNode 5 [.listVar "e"] (.exact .grey) true
    , rNode 6 [.listVar "f"] (.exact .grey) false
    , rNode 7 [] (.exact .red) true ]
  lhsEdges :=
    [ rEdge 1 1 2, rEdge 2 7 2 .red, rEdge 3 2 3, rEdge 4 2 4, rEdge 5 3 5, rEdge 6 5 6 ]
  rhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 5 [.listVar "e"] (.exact .grey) false
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 4 [.listVar "d"] (.exact .grey) false
    , rNode 2 [.listVar "b"] (.exact .grey) true
    , rNode 6 [.listVar "f"] (.exact .grey) false ]
  rhsEdges :=
    [ rEdge 11 1 5, rEdge 12 5 3, rEdge 13 5 4, rEdge 14 3 2, rEdge 15 2 6 ]

/-- `swap4(a,b,c,d,e:list)` (`main.tex:514-540`): swaps saved node `2` (`b`) with depth-2 leaf
LKCLS `5` (`e`) (`outdeg(5) = 0`), deleting the red marker `7`. -/
@[expose, simps] public def ruleSwap4 : Rule where
  name := "swap4"
  lhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 2 [.listVar "b"] (.exact .grey) false
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 4 [.listVar "d"] (.exact .grey) false
    , rNode 5 [.listVar "e"] (.exact .grey) true
    , rNode 7 [] (.exact .red) true ]
  lhsEdges :=
    [ rEdge 1 1 2, rEdge 2 7 2 .red, rEdge 3 2 3, rEdge 4 2 4, rEdge 5 3 5 ]
  rhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 5 [.listVar "e"] (.exact .grey) false
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 4 [.listVar "d"] (.exact .grey) false
    , rNode 2 [.listVar "b"] (.exact .grey) true ]
  rhsEdges :=
    [ rEdge 11 1 5, rEdge 12 5 3, rEdge 13 5 4, rEdge 14 3 2 ]
  cond := .outdegEq 5 0

/-- `swap5(a,b,c,d,e:list)` (`main.tex:545-569`): swaps saved node `2` (`b`) with depth-1 LKCLS
`3` (`c`) having left child `5` (`e`), deleting the red marker `6`. -/
@[expose, simps] public def ruleSwap5 : Rule where
  name := "swap5"
  lhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 2 [.listVar "b"] (.exact .grey) false
    , rNode 3 [.listVar "c"] (.exact .grey) true
    , rNode 4 [.listVar "d"] (.exact .grey) false
    , rNode 5 [.listVar "e"] (.exact .grey) false
    , rNode 6 [] (.exact .red) true ]
  lhsEdges :=
    [ rEdge 1 1 2, rEdge 2 6 2 .red, rEdge 3 2 3, rEdge 4 2 4, rEdge 5 3 5 ]
  rhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 2 [.listVar "b"] (.exact .grey) true
    , rNode 4 [.listVar "d"] (.exact .grey) false
    , rNode 5 [.listVar "e"] (.exact .grey) false ]
  rhsEdges :=
    [ rEdge 11 1 3, rEdge 12 3 2, rEdge 13 3 4, rEdge 14 2 5 ]

/-- `swap6(a,b,c,d:list)` (`main.tex:574-596`): swaps saved node `2` (`b`) with depth-1 leaf
LKCLS `3` (`c`) (`outdeg(3) = 0`), deleting the red marker `6`. -/
@[expose, simps] public def ruleSwap6 : Rule where
  name := "swap6"
  lhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 2 [.listVar "b"] (.exact .grey) false
    , rNode 3 [.listVar "c"] (.exact .grey) true
    , rNode 4 [.listVar "d"] (.exact .grey) false
    , rNode 6 [] (.exact .red) true ]
  lhsEdges :=
    [ rEdge 1 1 2, rEdge 2 6 2 .red, rEdge 3 2 3, rEdge 4 2 4 ]
  rhsNodes :=
    [ rNode 1 [.listVar "a"] .any false
    , rNode 3 [.listVar "c"] (.exact .grey) false
    , rNode 2 [.listVar "b"] (.exact .grey) true
    , rNode 4 [.listVar "d"] (.exact .grey) false ]
  rhsEdges :=
    [ rEdge 11 1 3, rEdge 12 3 2, rEdge 13 3 4 ]
  cond := .outdegEq 3 0

/-! ### Literal Figure 2 & 3 Rules and Program (`main.tex:113-391`) -/

/-- Literal `make_root()` (`main.tex:190-195`): creates an unrooted green node. -/
@[expose, simps] public def ruleMakeRootLiteral : Rule where
  name := "make_root_literal"
  lhsNodes := []
  lhsEdges := []
  rhsNodes := [rNode 1 [] (.exact .green) false]
  rhsEdges := []

/-- Literal `root(a:int)` (`main.tex:201-209`): roots the top BST node from an unrooted green
parent. -/
@[expose, simps] public def ruleRootLiteral : Rule where
  name := "root_literal"
  lhsNodes :=
    [ rNode 1 [] (.exact .green) false
    , rNode 2 [.intVar "a"] (.exact .grey) false ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [] (.exact .green) false
    , rNode 2 [.intVar "a"] (.exact .grey) true ]
  rhsEdges := [rEdge 1 1 2]

/-- Literal `add_root(a:int)` (`main.tex:215-225`): adds a top BST node to an unrooted green
parent. -/
@[expose, simps] public def ruleAddRootLiteral : Rule where
  name := "add_root_literal"
  lhsNodes :=
    [ rNode 1 [] (.exact .green) false
    , rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true ]
  lhsEdges := []
  rhsNodes :=
    [ rNode 1 [] (.exact .green) false
    , rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true
    , rNode 3 [.intVar "a"] (.exact .grey) false ]
  rhsEdges := [rEdge 1 1 3]

/-- Literal `delete_leaf(x,y:list)` (`main.tex:360-370`): disconnects leaf `2` while leaving it
rooted. -/
@[expose, simps] public def ruleDeleteLeafLiteral : Rule where
  name := "delete_leaf_literal"
  lhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) true ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) true ]
  rhsEdges := []
  cond := .outdegEq 2 0

/-- Literal `delete_midl(x,y,z:list)` (`main.tex:376-390`): disconnects one-child node `2`,
leaving `2` rooted and overwriting node `3`'s label with `y` (`main.tex:384`). -/
@[expose, simps] public def ruleDeleteMidlLiteral : Rule where
  name := "delete_midl_literal"
  lhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) true
    , rNode 3 [.listVar "z"] (.exact .grey) false ]
  lhsEdges := [rEdge 1 1 2, rEdge 2 2 3]
  rhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) true
    , rNode 3 [.listVar "y"] (.exact .grey) false ]
  rhsEdges := [rEdge 3 1 3]
  cond := .outdegEq 2 1

/-- Literal `Case1 = try delete_leaf else fail` (`main.tex:122`). -/
@[expose] public def literalCase1Prog : Prog :=
  .tryElse (.rule ruleDeleteLeafLiteral) .fail

/-- Literal `Case2 = try delete_midl else fail` (`main.tex:123`). -/
@[expose] public def literalCase2Prog : Prog :=
  .tryElse (.rule ruleDeleteMidlLiteral) .fail

/-- Literal `Case3` (`main.tex:124-126`). -/
@[expose] public def literalCase3Prog : Prog :=
  .seq (.rule ruleSaveNode) <|
  .seq (.rule ruleGoLeft2) <|
  .seq
    (.ifThenElse (.rule ruleGoRight2)
      (.seq (.loop (.rule ruleGoRight2))
        (.ruleSet [ruleSwap1, ruleSwap2, ruleSwap3, ruleSwap4]))
      (.ruleSet [ruleSwap5, ruleSwap6]))
    (.tryElse literalCase1Prog literalCase2Prog)

/-- Literal `Insert` (`main.tex:117-118`). -/
@[expose] public def literalInsertProg : Prog :=
  .tryThenElse (.rule ruleRootLiteral)
    (.seq (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1]))
      (.ifThenElse (.rule ruleMatch) .brk (.rule ruleAddLeaf)))
    (.rule ruleAddRootLiteral)

/-- Literal `Search` (`main.tex:119`). -/
@[expose] public def literalSearchProg : Prog :=
  .seq (.tryElse (.rule ruleRootLiteral) .brk) <|
  .seq (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1]))
    (.tryOnly (.rule ruleMatch))

/-- Literal `Delete` (`main.tex:120-121`). -/
@[expose] public def literalDeleteProg : Prog :=
  .seq (.tryElse (.rule ruleRootLiteral) .brk) <|
  .seq (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1]))
    (.tryElse literalCase1Prog (.tryElse literalCase2Prog literalCase3Prog))

/-- Literal `Main` (`main.tex:113-116`). -/
@[expose] public def literalMainProg : Prog :=
  .seq (.rule ruleMakeRootLiteral) <|
  .loop <|
    .seq
      (.tryThenElse (.rule ruleInsert) literalInsertProg
        (.tryThenElse (.rule ruleSearch) literalSearchProg
          (.tryThenElse (.rule ruleDelete) literalDeleteProg .fail)))
      (.tryElse (.rule ruleNextOp) .brk)

/-! ### Minimal Repaired GP 2 Rules and Program -/

/-- Repaired `make_root()`: creates a rooted green dummy parent so every LHS component of `root`
and `add_root` contains a root (satisfying Bak–Plump's fast rooted matching condition). -/
@[expose, simps] public def ruleMakeRoot : Rule where
  name := "make_root"
  lhsNodes := []
  lhsEdges := []
  rhsNodes := [rNode 1 [] (.exact .green) true]
  rhsEdges := []

/-- Repaired `root(a:int)`: roots the top BST node starting from the rooted green dummy node. -/
@[expose, simps] public def ruleRoot : Rule where
  name := "root"
  lhsNodes :=
    [ rNode 1 [] (.exact .green) true
    , rNode 2 [.intVar "a"] (.exact .grey) false ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [] (.exact .green) true
    , rNode 2 [.intVar "a"] (.exact .grey) true ]
  rhsEdges := [rEdge 1 1 2]

/-- Repaired `add_root(a:int)`: attaches a new top BST node to the rooted green dummy node. -/
@[expose, simps] public def ruleAddRoot : Rule where
  name := "add_root"
  lhsNodes :=
    [ rNode 1 [] (.exact .green) true
    , rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true ]
  lhsEdges := []
  rhsNodes :=
    [ rNode 1 [] (.exact .green) true
    , rNode 2 [.litChar 'i', .intVar "a"] (.exact .none) true
    , rNode 3 [.intVar "a"] (.exact .grey) false ]
  rhsEdges := [rEdge 1 1 3]

/-- Repaired `delete_leaf(x,y:list)`: disconnects leaf `2` and unroots it. -/
@[expose, simps] public def ruleDeleteLeaf : Rule where
  name := "delete_leaf"
  lhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) true ]
  lhsEdges := [rEdge 1 1 2]
  rhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) false ]
  rhsEdges := []
  cond := .outdegEq 2 0

/-- Repaired `delete_midl(x,y,z:list)`: disconnects one-child node `2`, unroots `2`, and preserves
the surviving child's label `z`. -/
@[expose, simps] public def ruleDeleteMidl : Rule where
  name := "delete_midl"
  lhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) true
    , rNode 3 [.listVar "z"] (.exact .grey) false ]
  lhsEdges := [rEdge 1 1 2, rEdge 2 2 3]
  rhsNodes :=
    [ rNode 1 [.listVar "x"] .any false
    , rNode 2 [.listVar "y"] (.exact .grey) false
    , rNode 3 [.listVar "z"] (.exact .grey) false ]
  rhsEdges := [rEdge 3 1 3]
  cond := .outdegEq 2 1

/-- Repaired `unroot_grey(x:list)`: unroots the grey BST cursor node when an operation finishes
without invoking `add_leaf`, `delete_leaf`, or `delete_midl`. -/
@[expose, simps] public def ruleUnrootGrey : Rule where
  name := "unroot_grey"
  lhsNodes := [rNode 1 [.listVar "x"] (.exact .grey) true]
  lhsEdges := []
  rhsNodes := [rNode 1 [.listVar "x"] (.exact .grey) false]
  rhsEdges := []

/-- Repaired `Case1 = try delete_leaf else fail`. -/
@[expose] public def repairedCase1Prog : Prog :=
  .tryElse (.rule ruleDeleteLeaf) .fail

/-- Repaired `Case2 = try delete_midl else fail`. -/
@[expose] public def repairedCase2Prog : Prog :=
  .tryElse (.rule ruleDeleteMidl) .fail

/-- Repaired `Case3` (identical structure and swap rules to `main.tex:124-126`). -/
@[expose] public def repairedCase3Prog : Prog :=
  .seq (.rule ruleSaveNode) <|
  .seq (.rule ruleGoLeft2) <|
  .seq
    (.ifThenElse (.rule ruleGoRight2)
      (.seq (.loop (.rule ruleGoRight2))
        (.ruleSet [ruleSwap1, ruleSwap2, ruleSwap3, ruleSwap4]))
      (.ruleSet [ruleSwap5, ruleSwap6]))
    (.tryElse repairedCase1Prog repairedCase2Prog)

/-- Repaired `Insert`: unroots the matched grey node instead of breaking out of `Main`'s loop. -/
@[expose] public def repairedInsertProg : Prog :=
  .tryThenElse (.rule ruleRoot)
    (.seq (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1]))
      (.ifThenElse (.rule ruleMatch) (.rule ruleUnrootGrey) (.rule ruleAddLeaf)))
    (.rule ruleAddRoot)

/-- Repaired `Search`: skips cleanly on an empty BST and unroots the grey cursor afterwards. -/
@[expose] public def repairedSearchProg : Prog :=
  .tryThen (.rule ruleRoot)
    (.seq (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1]))
      (.seq (.tryOnly (.rule ruleMatch)) (.rule ruleUnrootGrey)))

/-- Repaired `Delete`: skips cleanly on an empty BST and verifies key equality via `if match`
before running `Case1`/`Case2`/`Case3`, otherwise unrooting the grey cursor. -/
@[expose] public def repairedDeleteProg : Prog :=
  .tryThen (.rule ruleRoot)
    (.seq (.loop (.ruleSet [ruleGoRight1, ruleGoLeft1]))
      (.ifThenElse (.rule ruleMatch)
        (.tryElse repairedCase1Prog (.tryElse repairedCase2Prog repairedCase3Prog))
        (.rule ruleUnrootGrey)))

/-- Repaired `Main`: identical outer loop to `main.tex:113-116` invoking the repaired procedures. -/
@[expose] public def repairedMainProg : Prog :=
  .seq (.rule ruleMakeRoot) <|
  .loop <|
    .seq
      (.tryThenElse (.rule ruleInsert) repairedInsertProg
        (.tryThenElse (.rule ruleSearch) repairedSearchProg
          (.tryThenElse (.rule ruleDelete) repairedDeleteProg .fail)))
      (.tryElse (.rule ruleNextOp) .brk)

/-- Complete list of all 23 GP 2 rules used by `repairedMainProg`. -/
@[expose] public def allRepairedRules : List Rule :=
  [ ruleInsert, ruleSearch, ruleDelete, ruleNextOp, ruleMakeRoot, ruleRoot, ruleAddRoot,
    ruleAddLeaf, ruleMatch, ruleGoRight1, ruleGoLeft1, ruleGoLeft2, ruleGoRight2,
    ruleDeleteLeaf, ruleDeleteMidl, ruleSaveNode, ruleUnrootGrey,
    ruleSwap1, ruleSwap2, ruleSwap3, ruleSwap4, ruleSwap5, ruleSwap6 ]

/-- `ruleInsert` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleInsert_mem_allRepairedRules : ruleInsert ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleSearch` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSearch_mem_allRepairedRules : ruleSearch ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleDelete` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleDelete_mem_allRepairedRules : ruleDelete ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleNextOp` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleNextOp_mem_allRepairedRules : ruleNextOp ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleMakeRoot` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleMakeRoot_mem_allRepairedRules : ruleMakeRoot ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleRoot` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleRoot_mem_allRepairedRules : ruleRoot ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleAddRoot` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleAddRoot_mem_allRepairedRules : ruleAddRoot ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleAddLeaf` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleAddLeaf_mem_allRepairedRules : ruleAddLeaf ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleMatch` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleMatch_mem_allRepairedRules : ruleMatch ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleGoRight1` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleGoRight1_mem_allRepairedRules : ruleGoRight1 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleGoLeft1` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleGoLeft1_mem_allRepairedRules : ruleGoLeft1 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleGoLeft2` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleGoLeft2_mem_allRepairedRules : ruleGoLeft2 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleGoRight2` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleGoRight2_mem_allRepairedRules : ruleGoRight2 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleDeleteLeaf` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleDeleteLeaf_mem_allRepairedRules :
    ruleDeleteLeaf ∈ allRepairedRules := by simp [allRepairedRules]
/-- `ruleDeleteMidl` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleDeleteMidl_mem_allRepairedRules :
    ruleDeleteMidl ∈ allRepairedRules := by simp [allRepairedRules]
/-- `ruleSaveNode` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSaveNode_mem_allRepairedRules : ruleSaveNode ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleUnrootGrey` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleUnrootGrey_mem_allRepairedRules :
    ruleUnrootGrey ∈ allRepairedRules := by simp [allRepairedRules]
/-- `ruleSwap1` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSwap1_mem_allRepairedRules : ruleSwap1 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleSwap2` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSwap2_mem_allRepairedRules : ruleSwap2 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleSwap3` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSwap3_mem_allRepairedRules : ruleSwap3 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleSwap4` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSwap4_mem_allRepairedRules : ruleSwap4 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleSwap5` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSwap5_mem_allRepairedRules : ruleSwap5 ∈ allRepairedRules := by
  simp [allRepairedRules]
/-- `ruleSwap6` belongs to `allRepairedRules`. -/
@[simp] public theorem ruleSwap6_mem_allRepairedRules : ruleSwap6 ∈ allRepairedRules := by
  simp [allRepairedRules]

private theorem wellFormedRule_of_decide (r : Rule)
    (h1 : r.lhsNodeIds.Nodup) (h2 : r.rhsNodeIds.Nodup)
    (h3 : r.lhsEdgeIds.Nodup) (h4 : r.rhsEdgeIds.Nodup)
    (h5 : ∀ e ∈ r.rhsEdges, e.src ∈ r.rhsNodeIds)
    (h6 : ∀ e ∈ r.rhsEdges, e.tgt ∈ r.rhsNodeIds) : WellFormedRule r :=
  ⟨h1, h2, h3, h4, h5, h6⟩

/-- Every rule in `allRepairedRules` is well-formed. -/
public theorem wellFormed_repairedRules : ∀ r ∈ allRepairedRules, WellFormedRule r := by
  intro r hr
  simp only [allRepairedRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact wellFormedRule_of_decide _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

/-- Uniform size bounds for every rule in `allRepairedRules`:
at most 2 rooted LHS nodes, at most 8 LHS nodes, and at most 13 RHS nodes + edges. -/
public theorem sizeBounds_repairedRules :
    ∀ r ∈ allRepairedRules,
      r.lhsRootCount ≤ 2 ∧ r.lhsNodes.length ≤ 8 ∧ r.rhsNodes.length + r.rhsEdges.length ≤ 13 := by
  intro r hr
  simp only [allRepairedRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Well-formedness of the five literal Figure 2–3 rules that differ from `allRepairedRules`. -/
public theorem wellFormed_literalRules :
    WellFormedRule ruleMakeRootLiteral ∧ WellFormedRule ruleRootLiteral ∧
    WellFormedRule ruleAddRootLiteral ∧ WellFormedRule ruleDeleteLeafLiteral ∧
    WellFormedRule ruleDeleteMidlLiteral := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact wellFormedRule_of_decide _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

end Papers.arxiv_2601_03897

end
