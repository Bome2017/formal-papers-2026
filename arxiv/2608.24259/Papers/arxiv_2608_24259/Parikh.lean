module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Papers.arxiv_2608_24259.CFG
public import Papers.arxiv_2608_24259.PresburgerDec

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Effective Parikh's Theorem for Context-Free Grammars and Pushdown Automata

This module provides a self-contained, fully computable proof of Parikh's Theorem (1966) for
finite context-free grammars `FinCFG (Fin m) NT` and empty-store pushdown automata `PDA`:

- `PTree` and `PCtx`: concrete derivation trees and single-hole pump contexts for `FinCFG`,
  with exact equivalence to `FinCFG.langFrom`.
- `exists_bounded_pump`: height-bounded pumping decomposition preserving the exact set of used
  nonterminals (`ntSet`), proved via a clean two-level pigeonhole argument on `Fin (k + 1) × NT`
  at height threshold `H = k * (k + 1)`.
- `baseTable`, `baseTableIn`, `pumpTable`: computable bounded-height dynamic-programming tables
  for base Parikh vectors and pump period vectors.
- `cfgParikhRep`: computable procedure producing an explicit `SemilinearRep m` whose evaluation
  `evalSemilinearRep (cfgParikhRep G)` equals `parikhImage G.toCFG.language`
  (`evalSemilinearRep_cfgParikhRep`).
- `PDA.parikhImage_isSemilinearSet`: every empty-store PDA over a finite alphabet has a semilinear
  Parikh image (`Mathlib`'s `IsSemilinearSet`).
-/

public section

namespace Papers.arxiv_2608_24259

/-! ### Concrete parse trees and single-hole pump contexts -/

/-- A concrete parse tree whose leaves are terminals `T` and internal nodes are nonterminals `NT`.
-/
inductive PTree (T NT : Type) where
  /-- Terminal leaf node. -/
  | leaf (a : T)
  /-- Internal nonterminal node with ordered list of child subtrees. -/
  | node (A : NT) (children : List (PTree T NT))

namespace PTree

variable {T NT : Type}

/-- The grammar symbol at the root of a parse tree. -/
def rootSym : PTree T NT → Symbol T NT
  | .leaf a => .terminal a
  | .node A _ => .nonterminal A

/-- Total number of nodes (leaves and internal nodes) in a parse tree. -/
def size : PTree T NT → ℕ
  | .leaf _ => 1
  | .node _ cs => 1 + sizeList cs
where
  /-- Sum of sizes over a list of subtrees. -/
  sizeList : List (PTree T NT) → ℕ
    | [] => 0
    | c :: cs => c.size + sizeList cs

private lemma sizeList_eq_sum (cs : List (PTree T NT)) :
    size.sizeList cs = (cs.map size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [size.sizeList, ih]

private lemma sizeList_append (l r : List (PTree T NT)) :
    size.sizeList (l ++ r) = size.sizeList l + size.sizeList r := by
  simp [sizeList_eq_sum]

private lemma size_pos (t : PTree T NT) : 0 < t.size := by
  cases t <;> simp [size]

private lemma size_lt_of_mem_children (A : NT) {cs : List (PTree T NT)} {c : PTree T NT}
    (hc : c ∈ cs) : c.size < (PTree.node A cs).size := by
  simp only [size, sizeList_eq_sum]
  have hle : c.size ≤ (cs.map size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  omega

/-- Structural induction principle for `PTree T NT`. -/
theorem ind {motive : PTree T NT → Prop}
    (hleaf : ∀ a, motive (.leaf a))
    (hnode : ∀ A cs, (∀ c ∈ cs, motive c) → motive (.node A cs)) :
    ∀ t, motive t := by
  intro t
  have haux : ∀ n t, t.size ≤ n → motive t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have := size_pos t
      omega
    | succ n ih =>
      intro t ht
      cases t with
      | leaf a => exact hleaf a
      | node A cs =>
        refine hnode A cs fun c hc ↦ ih c ?_
        have hlt := size_lt_of_mem_children A hc
        omega
  exact haux t.size t le_rfl

/-- Height of a parse tree (`0` for a terminal leaf, `1 + max child height` for a node). -/
def height : PTree T NT → ℕ
  | .leaf _ => 0
  | .node _ cs => 1 + heightList cs
where
  /-- Maximum height over a list of subtrees (`0` for empty list). -/
  heightList : List (PTree T NT) → ℕ
    | [] => 0
    | c :: cs => max c.height (heightList cs)

private lemma heightList_le_iff {cs : List (PTree T NT)} {h : ℕ} :
    height.heightList cs ≤ h ↔ ∀ c ∈ cs, c.height ≤ h := by
  induction cs with
  | nil => simp [height.heightList]
  | cons c cs ih =>
    simp only [height.heightList, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma exists_mem_height_ge_of_heightList_ge {cs : List (PTree T NT)} {d : ℕ}
    (hd : 1 ≤ d) (h : d ≤ height.heightList cs) : ∃ c ∈ cs, d ≤ c.height := by
  induction cs with
  | nil => simp [height.heightList] at h; omega
  | cons c cs ih =>
    simp only [height.heightList, le_max_iff] at h
    rcases h with h1 | h2
    · exact ⟨c, List.mem_cons_self, h1⟩
    · rcases ih h2 with ⟨c', hc', hge⟩
      exact ⟨c', List.mem_cons_of_mem _ hc', hge⟩

private lemma heightList_append (l r : List (PTree T NT)) :
    height.heightList (l ++ r) = max (height.heightList l) (height.heightList r) := by
  induction l with
  | nil => simp [height.heightList]
  | cons c l ih => simp [height.heightList, ih, Nat.max_assoc]

/-- Terminal yield (frontier word) of a parse tree. -/
def yield : PTree T NT → List T
  | .leaf a => [a]
  | .node _ cs => yieldList cs
where
  /-- Concatenated yields of a list of subtrees. -/
  yieldList : List (PTree T NT) → List T
    | [] => []
    | c :: cs => c.yield ++ yieldList cs

private lemma yieldList_append (l r : List (PTree T NT)) :
    yield.yieldList (l ++ r) = yield.yieldList l ++ yield.yieldList r := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [yield.yieldList, ih, List.append_assoc]

/-- Finite set of all nonterminals appearing in a parse tree. -/
def ntSet [DecidableEq NT] : PTree T NT → Finset NT
  | .leaf _ => ∅
  | .node A cs => insert A (ntSetList cs)
where
  /-- Union of nonterminal sets over a list of subtrees. -/
  ntSetList : List (PTree T NT) → Finset NT
    | [] => ∅
    | c :: cs => c.ntSet ∪ ntSetList cs

private lemma ntSetList_append [DecidableEq NT] (l r : List (PTree T NT)) :
    ntSet.ntSetList (l ++ r) = ntSet.ntSetList l ∪ ntSet.ntSetList r := by
  induction l with
  | nil => simp [ntSet.ntSetList]
  | cons c l ih => simp [ntSet.ntSetList, ih, Finset.union_assoc]

private lemma ntSetList_subset_iff [DecidableEq NT] {cs : List (PTree T NT)} {U : Finset NT} :
    ntSet.ntSetList cs ⊆ U ↔ ∀ c ∈ cs, c.ntSet ⊆ U := by
  induction cs with
  | nil => simp [ntSet.ntSetList]
  | cons c cs ih =>
    simp only [ntSet.ntSetList, Finset.union_subset_iff, ih, List.mem_cons, forall_eq_or_imp]

private lemma mem_ntSetList_iff [DecidableEq NT] {cs : List (PTree T NT)} {A : NT} :
    A ∈ ntSet.ntSetList cs ↔ ∃ c ∈ cs, A ∈ c.ntSet := by
  induction cs with
  | nil => simp [ntSet.ntSetList]
  | cons c cs ih =>
    simp only [ntSet.ntSetList, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- Validity of a parse tree with respect to a grammar `G`. -/
def Valid (G : FinCFG T NT) : PTree T NT → Prop
  | .leaf _ => True
  | .node A cs => ⟨A, cs.map rootSym⟩ ∈ G.rules ∧ ValidList G cs
where
  /-- Pointwise validity over a list of child subtrees. -/
  ValidList (G : FinCFG T NT) : List (PTree T NT) → Prop
    | [] => True
    | c :: cs => c.Valid G ∧ ValidList G cs

private lemma validList_iff (G : FinCFG T NT) (cs : List (PTree T NT)) :
    Valid.ValidList G cs ↔ ∀ c ∈ cs, c.Valid G := by
  induction cs with
  | nil => simp [Valid.ValidList]
  | cons c cs ih => simp [Valid.ValidList, ih]

private lemma validList_append (G : FinCFG T NT) (l r : List (PTree T NT)) :
    Valid.ValidList G (l ++ r) ↔ Valid.ValidList G l ∧ Valid.ValidList G r := by
  simp [validList_iff, or_imp, forall_and]

private lemma derives_of_valid (G : FinCFG T NT) (t : PTree T NT) (ht : t.Valid G) :
    G.toCFG.Derives [t.rootSym] (t.yield.map .terminal) := by
  induction t using PTree.ind with
  | hleaf a => exact .refl _
  | hnode A cs ih =>
    rcases ht with ⟨hrule, hcs⟩
    rw [validList_iff] at hcs
    have hstep : G.toCFG.Derives [.nonterminal A] (cs.map rootSym) :=
      Relation.ReflTransGen.single ⟨⟨A, cs.map rootSym⟩, hrule,
        ContextFreeRule.Rewrites.input_output⟩
    have hlist : ∀ l : List (PTree T NT),
        (∀ c ∈ l, G.toCFG.Derives [c.rootSym] (c.yield.map .terminal)) →
        G.toCFG.Derives (l.map rootSym) ((yield.yieldList l).map .terminal) := by
      intro l hl
      induction l with
      | nil => exact .refl _
      | cons c rest ihr =>
        have hc := hl c List.mem_cons_self
        have hr := ihr fun c' hmem ↦ hl c' (List.mem_cons_of_mem _ hmem)
        have happ := ContextFreeGrammar.Derives.append hc hr
        simpa only [List.map_cons, List.singleton_append, yield.yieldList, List.map_append]
          using happ
    exact hstep.trans (hlist cs fun c hc ↦ ih c hc (hcs c hc))

/-- Parse-tree characterization of `G.langFrom A`. -/
theorem mem_langFrom_iff_exists_ptree (G : FinCFG T NT) (A : NT) (w : List T) :
    w ∈ G.langFrom A ↔
      ∃ t : PTree T NT, t.Valid G ∧ t.rootSym = .nonterminal A ∧ t.yield = w := by
  rw [FinCFG.mem_langFrom_iff]
  constructor
  · intro hw
    rcases FinCFG.derives_iff_exists_derivesN.1 hw with ⟨n, hn⟩
    clear hw
    revert A w
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A w hn
      generalize hu_eq : [Symbol.nonterminal A] = u at hn
      generalize hv_eq : w.map Symbol.terminal = target at hn
      cases hn with
      | refl =>
        rw [← hu_eq] at hv_eq
        cases w <;> simp at hv_eq
      | @step m _ mid _ h1 h2 =>
        subst hu_eq hv_eq
        rcases h1 with ⟨r, hr, hrw⟩
        rcases hrw.exists_parts with ⟨l₁, l₂, hEq, hOut⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hEq
          rcases hEq with ⟨rfl, hnil⟩
          have hl2 : l₂ = [] := hnil.symm
          subst hl2
          simp only [List.nil_append, List.append_nil] at hOut
          rw [hOut] at h2
          have hbuild : ∀ (s : List (Symbol T NT)) (k : ℕ), k ≤ m → ∀ v : List T,
              G.DerivesN k s (v.map .terminal) →
              ∃ cs : List (PTree T NT), Valid.ValidList G cs ∧ cs.map rootSym = s ∧
                yield.yieldList cs = v := by
            intro s
            induction s with
            | nil =>
              intro k _ v hder
              have hv := (ContextFreeGrammar.derives_map_terminal_iff
                (g := G.toCFG) (w := [])).1 hder.derives
              have hnilv : v = [] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hv
              subst hnilv
              exact ⟨[], trivial, rfl, rfl⟩
            | cons sym rest ihs =>
              intro k hk v hder
              have hsplit : sym :: rest = [sym] ++ rest := rfl
              rw [hsplit] at hder
              rcases FinCFG.derivesN_append_split hder with ⟨n₁, n₂, x, y, hsum, hxy, hx, hy⟩
              obtain ⟨u, v', rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hxy
              rcases ihs n₂ (by omega) v' hy with ⟨cs', hcs'v, hcs'm, hcs'y⟩
              cases sym with
              | terminal a =>
                have hu := (ContextFreeGrammar.derives_map_terminal_iff
                  (g := G.toCFG) (w := [a])).1 hx.derives
                have hua : u = [a] := List.map_injective_iff.2 (fun _ _ ↦ Symbol.terminal.inj) hu
                subst hua
                refine ⟨.leaf a :: cs', ⟨trivial, hcs'v⟩, ?_, ?_⟩
                · simp [rootSym, hcs'm]
                · simp [yield.yieldList, yield, hcs'y]
              | nonterminal B =>
                rcases ih n₁ (by omega) B u hx with ⟨tB, htBv, htBr, htBy⟩
                refine ⟨tB :: cs', ⟨htBv, hcs'v⟩, ?_, ?_⟩
                · simp [htBr, hcs'm]
                · simp [yield.yieldList, htBy, hcs'y]
          rcases hbuild r.output m le_rfl w h2 with ⟨cs, hcsv, hcsm, hcsy⟩
          refine ⟨.node r.input cs, ?_, rfl, hcsy⟩
          refine ⟨?_, hcsv⟩
          rw [hcsm]
          exact hr
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
          simp at this
  · rintro ⟨t, htv, htr, rfl⟩
    have hd := derives_of_valid G t htv
    rwa [htr] at hd

end PTree

/-- A single-hole parse-tree context whose root and hole are labeled by nonterminals. -/
inductive PCtx (T NT : Type) where
  /-- The empty context consisting of a single hole labeled `H`. -/
  | hole (H : NT)
  /-- An internal node `A` with left sibling subtrees, a recursive context, and right siblings. -/
  | node (A : NT) (left : List (PTree T NT)) (mid : PCtx T NT) (right : List (PTree T NT))

namespace PCtx

variable {T NT : Type}

/-- Root nonterminal of a context. -/
def rootNT : PCtx T NT → NT
  | .hole H => H
  | .node A _ _ _ => A

/-- Hole nonterminal of a context. -/
def holeNT : PCtx T NT → NT
  | .hole H => H
  | .node _ _ m _ => m.holeNT

/-- Plug a parse tree `t` into the unique hole of `C`. -/
def plug : PCtx T NT → PTree T NT → PTree T NT
  | .hole _, t => t
  | .node A l m r, t => .node A (l ++ m.plug t :: r)

/-- Compose two contexts `C₁` and `C₂` by plugging `C₂` into `C₁`'s hole. -/
def comp : PCtx T NT → PCtx T NT → PCtx T NT
  | .hole _, C₂ => C₂
  | .node A l m r, C₂ => .node A l (m.comp C₂) r

/-- Number of nodes belonging to the context (excluding the hole). -/
def size : PCtx T NT → ℕ
  | .hole _ => 0
  | .node _ l m r => 1 + PTree.size.sizeList l + m.size + PTree.size.sizeList r

/-- Height of a context (`0` for a bare hole). -/
def height : PCtx T NT → ℕ
  | .hole _ => 0
  | .node _ l m r =>
      1 + max (max (PTree.height.heightList l) m.height) (PTree.height.heightList r)

/-- Set of nonterminals appearing in `C` (including the hole label). -/
def ntSet [DecidableEq NT] : PCtx T NT → Finset NT
  | .hole H => {H}
  | .node A l m r =>
      insert A (PTree.ntSet.ntSetList l ∪ m.ntSet ∪ PTree.ntSet.ntSetList r)

/-- Validity of a context with respect to a grammar `G`. -/
def Valid (G : FinCFG T NT) : PCtx T NT → Prop
  | .hole _ => True
  | .node A l m r =>
      ⟨A, l.map PTree.rootSym ++ .nonterminal m.rootNT :: r.map PTree.rootSym⟩ ∈ G.rules ∧
        PTree.Valid.ValidList G l ∧ m.Valid G ∧ PTree.Valid.ValidList G r

/-- Parikh vector of all terminal leaves occurring outside the hole of `C`. -/
def parikh {m : ℕ} : PCtx (Fin m) NT → (Fin m → ℕ)
  | .hole _ => 0
  | .node _ l mid r =>
      parikhWord (PTree.yield.yieldList l) + mid.parikh + parikhWord (PTree.yield.yieldList r)

private lemma plug_comp (C₁ C₂ : PCtx T NT) (t : PTree T NT) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with
  | hole _ => rfl
  | node A l m r ih => simp [comp, plug, ih]

private lemma comp_assoc (C₁ C₂ C₃ : PCtx T NT) :
    (C₁.comp C₂).comp C₃ = C₁.comp (C₂.comp C₃) := by
  induction C₁ with
  | hole _ => rfl
  | node A l m r ih => simp [comp, ih]

private lemma rootNT_comp {C₁ C₂ : PCtx T NT} (h : C₁.holeNT = C₂.rootNT) :
    (C₁.comp C₂).rootNT = C₁.rootNT := by
  cases C₁ with
  | hole H => exact h.symm
  | node A _ _ _ => rfl

private lemma holeNT_comp (C₁ C₂ : PCtx T NT) :
    (C₁.comp C₂).holeNT = C₂.holeNT := by
  induction C₁ with
  | hole _ => rfl
  | node _ _ _ _ ih => exact ih

private lemma size_comp (C₁ C₂ : PCtx T NT) :
    (C₁.comp C₂).size = C₁.size + C₂.size := by
  induction C₁ with
  | hole _ => simp [comp, size]
  | node _ l m r ih => simp [comp, size, ih]; omega

private lemma size_plug (C : PCtx T NT) (t : PTree T NT) :
    (C.plug t).size = C.size + t.size := by
  induction C with
  | hole _ => simp [plug, size]
  | node _ l m r ih =>
    simp only [plug, size, PTree.size, PTree.sizeList_append, PTree.size.sizeList, ih]
    omega

private lemma rootSym_plug {C : PCtx T NT} {t : PTree T NT}
    (ht : t.rootSym = .nonterminal C.holeNT) :
    (C.plug t).rootSym = .nonterminal C.rootNT := by
  cases C with
  | hole _ => exact ht
  | node _ _ _ _ => rfl

private lemma valid_plug_iff (G : FinCFG T NT) {C : PCtx T NT} {t : PTree T NT}
    (ht : t.rootSym = .nonterminal C.holeNT) :
    (C.plug t).Valid G ↔ C.Valid G ∧ t.Valid G := by
  induction C with
  | hole _ => simp [plug, Valid]
  | node A l m r ih =>
    have hrm : (m.plug t).rootSym = .nonterminal m.rootNT := rootSym_plug ht
    simp only [plug, Valid, PTree.Valid, List.map_append, List.map_cons, hrm,
      PTree.validList_append, PTree.Valid.ValidList, ih ht]
    tauto

private lemma valid_comp_iff (G : FinCFG T NT) {C₁ C₂ : PCtx T NT}
    (h : C₁.holeNT = C₂.rootNT) :
    (C₁.comp C₂).Valid G ↔ C₁.Valid G ∧ C₂.Valid G := by
  induction C₁ with
  | hole _ => simp [comp, Valid]
  | node A l m r ih =>
    have hrm : (m.comp C₂).rootNT = m.rootNT := rootNT_comp h
    simp only [comp, Valid, hrm, ih h]
    tauto

private lemma holeNT_mem_ntSet [DecidableEq NT] (C : PCtx T NT) :
    C.holeNT ∈ C.ntSet := by
  induction C with
  | hole _ => simp [holeNT, ntSet]
  | node _ _ _ _ ih =>
    simp only [holeNT, ntSet, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Or.inr ih))

private lemma rootNT_mem_ntSet [DecidableEq NT] (C : PCtx T NT) :
    C.rootNT ∈ C.ntSet := by
  cases C <;> simp [rootNT, ntSet]

private lemma ntSet_plug [DecidableEq NT] {C : PCtx T NT} {t : PTree T NT}
    (ht : t.rootSym = .nonterminal C.holeNT) :
    (C.plug t).ntSet = C.ntSet ∪ t.ntSet := by
  induction C with
  | hole H =>
    cases t with
    | leaf _ => cases ht
    | node B cs =>
      have hBH : B = H := Symbol.nonterminal.inj ht
      subst hBH
      simp only [plug, ntSet, PTree.ntSet, Finset.singleton_union, Finset.insert_eq_of_mem
        (Finset.mem_insert_self B _)]
  | node A l m r ih =>
    simp only [plug, ntSet, PTree.ntSet, PTree.ntSetList_append, PTree.ntSet.ntSetList, ih ht]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

private lemma ntSet_comp [DecidableEq NT] {C₁ C₂ : PCtx T NT} (h : C₁.holeNT = C₂.rootNT) :
    (C₁.comp C₂).ntSet = C₁.ntSet ∪ C₂.ntSet := by
  induction C₁ with
  | hole H =>
    change H = C₂.rootNT at h
    have hmem : H ∈ C₂.ntSet := h ▸ rootNT_mem_ntSet C₂
    simp [comp, ntSet, Finset.insert_eq_of_mem hmem]
  | node A l m r ih =>
    simp only [comp, ntSet, ih h]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

private lemma height_le_plug (C : PCtx T NT) (t : PTree T NT) :
    C.height ≤ (C.plug t).height := by
  induction C with
  | hole _ => simp [height]
  | node _ l m r ih =>
    simp only [height, plug, PTree.height, PTree.heightList_append, PTree.height.heightList]
    omega

private lemma tree_height_le_plug (C : PCtx T NT) (t : PTree T NT) :
    t.height ≤ (C.plug t).height := by
  induction C with
  | hole _ => exact le_rfl
  | node _ l m r ih =>
    simp only [plug, PTree.height, PTree.heightList_append, PTree.height.heightList]
    omega

private lemma parikh_plug {m : ℕ} (C : PCtx (Fin m) NT) (t : PTree (Fin m) NT) :
    parikhWord (C.plug t).yield = C.parikh + parikhWord t.yield := by
  induction C with
  | hole _ => simp [plug, parikh]
  | node _ l mid r ih =>
    simp only [plug, parikh, PTree.yield, PTree.yieldList_append, PTree.yield.yieldList,
      parikhWord_append, ih]
    abel

/-- Any nonterminal `A ∈ t.ntSet` splits `t = C.plug s` at an occurrence of `A`. -/
private lemma exists_split_of_mem_ntSet [DecidableEq NT] (G : FinCFG T NT)
    (t : PTree T NT) (ht : t.Valid G) {A : NT} (hA : A ∈ t.ntSet) :
    ∃ (C : PCtx T NT) (s : PTree T NT),
      C.Valid G ∧ s.Valid G ∧ C.holeNT = A ∧ s.rootSym = .nonterminal A ∧ C.plug s = t := by
  induction t using PTree.ind with
  | hleaf _ => simp [PTree.ntSet] at hA
  | hnode B cs ih =>
    simp only [PTree.ntSet, Finset.mem_insert] at hA
    rcases hA with rfl | hmem
    · exact ⟨.hole A, .node A cs, trivial, ht, rfl, rfl, rfl⟩
    · rcases PTree.mem_ntSetList_iff.1 hmem with ⟨c, hc, hAc⟩
      rcases List.append_of_mem hc with ⟨l, r, rfl⟩
      rcases ht with ⟨hrule, hcs⟩
      rw [PTree.validList_append, PTree.Valid.ValidList] at hcs
      rcases hcs with ⟨hlv, hcv, hrv⟩
      rcases ih c hc hcv hAc with ⟨C', s, hC'v, hsv, hC'h, hsr, hplug⟩
      have hroot : c.rootSym = .nonterminal C'.rootNT :=
        hplug ▸ rootSym_plug (hC'h.symm ▸ hsr)
      refine ⟨.node B l C' r, s, ?_, hsv, hC'h, hsr, ?_⟩
      · refine ⟨?_, hlv, hC'v, hrv⟩
        simpa [hroot] using hrule
      · simp [plug, hplug]

end PCtx

/-! ### Height-bounded `O_T`-pigeonhole pumping lemma -/

section Pumping

/-- Height bound `k * (k + 1)` where `k = Fintype.card NT` for Effective Parikh's Theorem. -/
@[expose] def parikhHeight (NT : Type) [Fintype NT] : ℕ :=
  Fintype.card NT * (Fintype.card NT + 1)

/-- A valid tree of height `≥ d + 1` contains a chain of `d + 1` strictly nested internal nodes. -/
private lemma exists_chain_of_height {T NT : Type} (G : FinCFG T NT) :
    ∀ (d : ℕ) (t : PTree T NT) (A : NT),
      t.Valid G → t.rootSym = .nonterminal A → d + 1 ≤ t.height →
      ∃ (C : Fin (d + 1) → PCtx T NT) (s : Fin (d + 1) → PTree T NT) (lbl : Fin (d + 1) → NT),
        (∀ i, (C i).Valid G ∧ (s i).Valid G ∧ (C i).rootNT = A ∧ (C i).holeNT = lbl i ∧
          (s i).rootSym = .nonterminal (lbl i) ∧ (C i).plug (s i) = t) ∧
        (∀ i j : Fin (d + 1), i < j →
          ∃ P : PCtx T NT, P.Valid G ∧ 1 ≤ P.size ∧ P.rootNT = lbl i ∧ P.holeNT = lbl j ∧
            P.plug (s j) = s i ∧ C j = (C i).comp P)
  | 0, t, A, htv, htr, _ =>
    ⟨fun _ ↦ .hole A, fun _ ↦ t, fun _ ↦ A,
      fun _ ↦ ⟨trivial, htv, rfl, rfl, htr, rfl⟩,
      fun i j hij ↦ by omega⟩
  | d + 1, t, A, htv, htr, hht => by
    cases t with
    | leaf _ => cases htr
    | node B cs =>
      have hBA : B = A := Symbol.nonterminal.inj htr
      subst hBA
      rcases htv with ⟨hrule, hcs⟩
      have hge : d + 1 ≤ PTree.height.heightList cs := by
        simp only [PTree.height] at hht
        omega
      rcases PTree.exists_mem_height_ge_of_heightList_ge (by omega) hge with ⟨c, hc, hcht⟩
      rcases List.append_of_mem hc with ⟨l, r, rfl⟩
      rw [PTree.validList_append, PTree.Valid.ValidList] at hcs
      rcases hcs with ⟨hlv, hcv, hrv⟩
      cases c with
      | leaf _ => simp [PTree.height] at hcht
      | node D ccs =>
        let outer : PCtx T NT := .node B l (.hole D) r
        have houter_v : outer.Valid G := ⟨by simpa [PTree.rootSym, PCtx.rootNT] using hrule,
          hlv, trivial, hrv⟩
        have houter_plug : outer.plug (.node D ccs) = .node B (l ++ .node D ccs :: r) := rfl
        rcases exists_chain_of_height G d (.node D ccs) D hcv rfl hcht with
          ⟨C', s', lbl', hspec', hlink'⟩
        refine ⟨Fin.cons (.hole B) (fun k ↦ outer.comp (C' k)),
          Fin.cons (.node B (l ++ .node D ccs :: r)) s',
          Fin.cons B lbl', ?_, ?_⟩
        · intro i
          cases i using Fin.cases with
          | zero =>
            exact ⟨trivial,
              ⟨hrule, by rw [PTree.validList_append, PTree.Valid.ValidList]; exact ⟨hlv, hcv, hrv⟩⟩,
              rfl, rfl, rfl, rfl⟩
          | succ k =>
            rcases hspec' k with ⟨hCv, hsv, hCr, hCh, hsr, hplug⟩
            have hlink : outer.holeNT = (C' k).rootNT := hCr.symm
            refine ⟨(PCtx.valid_comp_iff G hlink).2 ⟨houter_v, hCv⟩, hsv,
              PCtx.rootNT_comp hlink, (PCtx.holeNT_comp outer (C' k)).trans hCh, hsr, ?_⟩
            rw [Fin.cons_succ, Fin.cons_succ, PCtx.plug_comp, hplug, houter_plug]
        · intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ k =>
              rcases hspec' k with ⟨hCv, _, hCr, hCh, _, hplug⟩
              have hlink : outer.holeNT = (C' k).rootNT := hCr.symm
              refine ⟨outer.comp (C' k), (PCtx.valid_comp_iff G hlink).2 ⟨houter_v, hCv⟩, ?_,
                PCtx.rootNT_comp hlink, (PCtx.holeNT_comp outer (C' k)).trans hCh, ?_, rfl⟩
              · rw [PCtx.size_comp]
                simp [outer, PCtx.size]
                omega
              · rw [Fin.cons_succ, Fin.cons_zero, PCtx.plug_comp, hplug, houter_plug]
          | succ k₁ =>
            cases j using Fin.cases with
            | zero => exact absurd hij (Nat.not_lt_zero _)
            | succ k₂ =>
              have hk : k₁ < k₂ := Fin.succ_lt_succ_iff.1 hij
              rcases hlink' k₁ k₂ hk with ⟨P, hPv, hPsize, hPr, hPh, hPplug, hCeq⟩
              refine ⟨P, hPv, hPsize, hPr, hPh, hPplug, ?_⟩
              simp only [Fin.cons_succ, hCeq, PCtx.comp_assoc]

variable {T NT : Type} [Fintype NT] [DecidableEq NT]

/-- Exact height `H + 1` pigeonhole pump extraction preserving `t.ntSet`. -/
private lemma exists_pump_of_height_eq (G : FinCFG T NT) (t : PTree T NT) (A : NT)
    (htv : t.Valid G) (htr : t.rootSym = .nonterminal A)
    (hht : t.height = parikhHeight NT + 1) :
    ∃ (C P : PCtx T NT) (s : PTree T NT),
      C.Valid G ∧ P.Valid G ∧ s.Valid G ∧ 1 ≤ P.size ∧
      P.rootNT = P.holeNT ∧ C.holeNT = P.rootNT ∧ s.rootSym = .nonterminal P.holeNT ∧
      C.plug (P.plug s) = t ∧ (C.plug s).ntSet = t.ntSet ∧ P.height ≤ parikhHeight NT + 1 := by
  let H := parikhHeight NT
  rcases exists_chain_of_height G H t A htv htr (le_of_eq hht.symm) with
    ⟨C, s, lbl, hspec, hlink⟩
  let f : Fin (H + 1) → Fin (Fintype.card NT + 1) × NT :=
    fun i ↦ (⟨(C i).ntSet.card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩, lbl i)
  have hcard : Fintype.card (Fin (Fintype.card NT + 1) × NT) < Fintype.card (Fin (H + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, H, parikhHeight]
    nlinarith
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hne, hfeq⟩
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm hfeq.symm (lt_of_le_of_ne (le_of_not_gt hij) hne.symm)
  have hcard_eq : (C i).ntSet.card = (C j).ntSet.card := by
    have := congrArg (fun x ↦ x.1.val) hfeq
    simpa [f] using this
  have hlbl_eq : lbl i = lbl j := congrArg Prod.snd hfeq
  rcases hspec i with ⟨hCiv, _, _, hCih, _, hCiplug⟩
  rcases hspec j with ⟨_, hsjv, _, hCjh, hsjr, hCjplug⟩
  rcases hlink i j hij with ⟨P, hPv, hPsize, hPr, hPh, hPplug, hCjeq⟩
  have hnt_sub : (C i).ntSet ⊆ (C j).ntSet := by
    rw [hCjeq, PCtx.ntSet_comp (hCih.trans hPr.symm)]
    exact Finset.subset_union_left
  have hnt_eq : (C i).ntSet = (C j).ntSet :=
    Finset.eq_of_subset_of_card_le hnt_sub (le_of_eq hcard_eq.symm)
  have hPht : P.height ≤ H + 1 := by
    calc P.height ≤ (P.plug (s j)).height := PCtx.height_le_plug P (s j)
      _ = (s i).height := by rw [hPplug]
      _ ≤ ((C i).plug (s i)).height := PCtx.tree_height_le_plug (C i) (s i)
      _ = t.height := by rw [hCiplug]
      _ = H + 1 := hht
  have hplug_nt : ((C i).plug (s j)).ntSet = t.ntSet := by
    have h1 : (s j).rootSym = .nonterminal (C i).holeNT := by
      rw [hsjr, hCih, hlbl_eq]
    have h2 : (s j).rootSym = .nonterminal (C j).holeNT := by
      rw [hsjr, hCjh]
    rw [PCtx.ntSet_plug h1, hnt_eq, ← PCtx.ntSet_plug h2, hCjplug]
  refine ⟨C i, P, s j, hCiv, hPv, hsjv, hPsize, hPr.trans (hlbl_eq.trans hPh.symm),
    hCih.trans hPr.symm, hPh.symm ▸ hsjr, ?_, hplug_nt, hPht⟩
  rw [hPplug, hCiplug]

/-- Height-bounded pumping extraction for ANY valid tree of height `> parikhHeight NT`. -/
private lemma exists_bounded_pump (G : FinCFG T NT) (t : PTree T NT) (A : NT)
    (htv : t.Valid G) (htr : t.rootSym = .nonterminal A) (hht : parikhHeight NT < t.height) :
    ∃ (C P : PCtx T NT) (s : PTree T NT),
      C.Valid G ∧ P.Valid G ∧ s.Valid G ∧ 1 ≤ P.size ∧
      P.rootNT = P.holeNT ∧ C.holeNT = P.rootNT ∧ s.rootSym = .nonterminal P.holeNT ∧
      C.plug (P.plug s) = t ∧ (C.plug s).ntSet = t.ntSet ∧ P.height ≤ parikhHeight NT + 1 := by
  have haux : ∀ n (t : PTree T NT) (A : NT), t.size ≤ n →
      t.Valid G → t.rootSym = .nonterminal A → parikhHeight NT < t.height →
      ∃ (C P : PCtx T NT) (s : PTree T NT),
        C.Valid G ∧ P.Valid G ∧ s.Valid G ∧ 1 ≤ P.size ∧
        P.rootNT = P.holeNT ∧ C.holeNT = P.rootNT ∧ s.rootSym = .nonterminal P.holeNT ∧
        C.plug (P.plug s) = t ∧ (C.plug s).ntSet = t.ntSet ∧ P.height ≤ parikhHeight NT + 1 := by
    intro n
    induction n with
    | zero =>
      intro t _ hsz
      have := PTree.size_pos t
      omega
    | succ n ih =>
      intro t A hsz htv htr hht
      cases t with
      | leaf _ => cases htr
      | node B cs =>
        have hBA : B = A := Symbol.nonterminal.inj htr
        subst hBA
        by_cases hall : ∀ c ∈ cs, c.height ≤ parikhHeight NT
        · have hle : (PTree.node B cs).height ≤ parikhHeight NT + 1 := by
            simp only [PTree.height]
            have := PTree.heightList_le_iff.2 hall
            omega
          exact exists_pump_of_height_eq G (.node B cs) B htv rfl (by omega)
        · push Not at hall
          rcases hall with ⟨c, hc, hcht⟩
          rcases List.append_of_mem hc with ⟨l, r, rfl⟩
          rcases htv with ⟨hrule, hcs⟩
          rw [PTree.validList_append, PTree.Valid.ValidList] at hcs
          rcases hcs with ⟨hlv, hcv, hrv⟩
          cases c with
          | leaf _ => simp [PTree.height] at hcht
          | node D ccs =>
            have hcsz : (PTree.node D ccs).size ≤ n := by
              have hlt := PTree.size_lt_of_mem_children B hc
              omega
            rcases ih (.node D ccs) D hcsz hcv rfl hcht with
              ⟨C', P, s, hC'v, hPv, hsv, hPsize, hPrh, hC'h, hsr, hplug, hnt, hPht⟩
            let outer : PCtx T NT := .node B l (.hole D) r
            have houter_v : outer.Valid G :=
              ⟨by simpa [PTree.rootSym, PCtx.rootNT] using hrule, hlv, trivial, hrv⟩
            have hC'r : C'.rootNT = D := by
              have h1 : (P.plug s).rootSym = .nonterminal C'.holeNT := by
                rw [PCtx.rootSym_plug hsr, hC'h]
              have h2 := PCtx.rootSym_plug h1
              rw [hplug] at h2
              exact (Symbol.nonterminal.inj h2).symm
            have hlink : outer.holeNT = C'.rootNT := hC'r.symm
            have hCs_root : (C'.plug s).rootSym = .nonterminal D := by
              rw [PCtx.rootSym_plug (by rw [hsr, hC'h, hPrh]), hC'r]
            refine ⟨outer.comp C', P, s,
              (PCtx.valid_comp_iff G hlink).2 ⟨houter_v, hC'v⟩, hPv, hsv, hPsize, hPrh,
              (PCtx.holeNT_comp outer C').trans hC'h, hsr, ?_, ?_, hPht⟩
            · rw [PCtx.plug_comp, hplug]; rfl
            · rw [PCtx.plug_comp, PCtx.ntSet_plug (C := outer)
                (by simpa [outer, PCtx.holeNT] using hCs_root), hnt,
                ← PCtx.ntSet_plug (C := outer) (t := .node D ccs) rfl]
              rfl
  exact haux t.size t A le_rfl htv htr hht

end Pumping

/-! ### Computable bounded-height Parikh tables and sorting -/

section ComputableParikh

variable {m : ℕ} {NT : Type} [DecidableEq NT]

/-- Computable lexicographic order on `Fin m → ℕ` via `List.ofFn`. -/
def vecLe (u v : Fin m → ℕ) : Prop :=
  List.ofFn u ≤ List.ofFn v

/-- Decidability of the lexicographic order `vecLe` on `Fin m → ℕ`. -/
local instance instDecidableRelVecLe : DecidableRel (@vecLe m) :=
  fun u v ↦ inferInstanceAs (Decidable (List.ofFn u ≤ List.ofFn v))

local instance instIsTransVecLe : IsTrans (Fin m → ℕ) (@vecLe m) where
  trans _ _ _ := le_trans

local instance instStdAntisymmVecLe : Std.Antisymm (@vecLe m) where
  antisymm _ _ h₁ h₂ := List.ofFn_injective (le_antisymm h₁ h₂)

local instance instStdTotalVecLe : Std.Total (@vecLe m) where
  total u v := le_total (List.ofFn u) (List.ofFn v)

/-- Computable lexicographic order on `LinearRep m` via `List (List ℕ)`. -/
def linearRepLe (L₁ L₂ : LinearRep m) : Prop :=
  (List.ofFn L₁.1 :: L₁.2.map List.ofFn) ≤ (List.ofFn L₂.1 :: L₂.2.map List.ofFn)

/-- Decidability of the lexicographic order `linearRepLe` on `LinearRep m`. -/
local instance instDecidableRelLinearRepLe : DecidableRel (@linearRepLe m) :=
  fun L₁ L₂ ↦ inferInstanceAs (Decidable
    ((List.ofFn L₁.1 :: L₁.2.map List.ofFn) ≤ (List.ofFn L₂.1 :: L₂.2.map List.ofFn)))

local instance instIsTransLinearRepLe : IsTrans (LinearRep m) (@linearRepLe m) where
  trans _ _ _ := le_trans

local instance instStdAntisymmLinearRepLe : Std.Antisymm (@linearRepLe m) where
  antisymm L₁ L₂ h₁ h₂ := by
    have hEq := le_antisymm h₁ h₂
    simp only [List.cons.injEq] at hEq
    rcases L₁ with ⟨b₁, p₁⟩
    rcases L₂ with ⟨b₂, p₂⟩
    dsimp only at hEq
    have hb : b₁ = b₂ := List.ofFn_injective hEq.1
    have hp : p₁ = p₂ := List.map_injective_iff.2 List.ofFn_injective hEq.2
    rw [hb, hp]

local instance instStdTotalLinearRepLe : Std.Total (@linearRepLe m) where
  total _ _ := le_total _ _

/-- Combine a list of symbols into all `(ntSet, parikhVector)` pairs using table `f`. -/
def evalRhsBase (f : NT → Finset (Finset NT × (Fin m → ℕ))) :
    List (Symbol (Fin m) NT) → Finset (Finset NT × (Fin m → ℕ))
  | [] => {(∅, 0)}
  | .terminal a :: rest =>
      (evalRhsBase f rest).image fun x ↦ (x.1, Pi.single a 1 + x.2)
  | .nonterminal B :: rest =>
      (f B).biUnion fun x ↦
        (evalRhsBase f rest).image fun y ↦ (x.1 ∪ y.1, x.2 + y.2)

/-- Bounded-height DP table computing `(t.ntSet, parikhWord t.yield)` for valid trees rooted at `A`
of height `≤ h`. -/
def baseTable (G : FinCFG (Fin m) NT) : ℕ → NT → Finset (Finset NT × (Fin m → ℕ))
  | 0, _ => ∅
  | h + 1, A =>
      baseTable G h A ∪
      (G.rules.filter fun r ↦ r.input = A).biUnion fun r ↦
        (evalRhsBase (baseTable G h) r.output).image fun x ↦ (insert A x.1, x.2)

/-- Combine a list of symbols into all Parikh vectors using a subset-restricted table `f`. -/
def evalRhsIn (f : NT → Finset (Fin m → ℕ)) :
    List (Symbol (Fin m) NT) → Finset (Fin m → ℕ)
  | [] => {0}
  | .terminal a :: rest => (evalRhsIn f rest).image fun v ↦ Pi.single a 1 + v
  | .nonterminal B :: rest =>
      (f B).biUnion fun u ↦ (evalRhsIn f rest).image fun v ↦ u + v

/-- Bounded-height DP table computing `parikhWord t.yield` for valid trees rooted at `A`
with `t.ntSet ⊆ U` and `t.height ≤ h`. -/
def baseTableIn (G : FinCFG (Fin m) NT) (U : Finset NT) : ℕ → NT → Finset (Fin m → ℕ)
  | 0, _ => ∅
  | h + 1, A =>
      if A ∈ U then
        baseTableIn G U h A ∪
        (G.rules.filter fun r ↦ r.input = A).biUnion fun r ↦
          evalRhsIn (baseTableIn G U h) r.output
      else ∅

/-- Evaluate all single-hole splits of a right-hand side `s`: one nonterminal `C` is replaced by a
context from `fCtx C` and all sibling symbols are evaluated via `fTree`. -/
def evalRhsCtx (fTree : NT → Finset (Fin m → ℕ)) (fCtx : NT → Finset (Fin m → ℕ)) :
    List (Symbol (Fin m) NT) → Finset (Fin m → ℕ)
  | [] => ∅
  | .terminal a :: rest =>
      (evalRhsCtx fTree fCtx rest).image fun v ↦ Pi.single a 1 + v
  | .nonterminal B :: rest =>
      ((fCtx B).biUnion fun u ↦ (evalRhsIn fTree rest).image fun v ↦ u + v) ∪
      ((fTree B).biUnion fun u ↦ (evalRhsCtx fTree fCtx rest).image fun v ↦ u + v)

/-- Bounded-height DP table computing `P.parikh` for valid pump contexts `P` rooted at `B` with
hole `A`, `P.ntSet ⊆ U`, and `P.height ≤ h`. -/
def pumpTable (G : FinCFG (Fin m) NT) (U : Finset NT) (A : NT) : ℕ → NT → Finset (Fin m → ℕ)
  | 0, B => if B = A ∧ A ∈ U then {0} else ∅
  | h + 1, B =>
      if B ∈ U then
        pumpTable G U A h B ∪
        (G.rules.filter fun r ↦ r.input = B).biUnion fun r ↦
          evalRhsCtx (baseTableIn G U h) (pumpTable G U A h) r.output
      else ∅

/-- Computable Effective Parikh algorithm: builds an explicit `SemilinearRep m` for `ψ(L(G))`. -/
def cfgParikhRep [Fintype NT] (G : FinCFG (Fin m) NT) : SemilinearRep m :=
  let H := parikhHeight NT
  let reps : Finset (LinearRep m) :=
    (baseTable G H G.initial).image fun x ↦
      let periods : Finset (Fin m → ℕ) := x.1.biUnion fun A ↦ pumpTable G x.1 A (H + 1) A
      (x.2, periods.sort vecLe)
  reps.sort linearRepLe

/-! ### Correctness of DP tables -/

private lemma mem_evalRhsBase_iff (G : FinCFG (Fin m) NT)
    (f : NT → Finset (Finset NT × (Fin m → ℕ))) (h : ℕ)
    (hf : ∀ B U v, (U, v) ∈ f B ↔
      ∃ t : PTree (Fin m) NT, t.Valid G ∧ t.rootSym = .nonterminal B ∧ t.height ≤ h ∧
        t.ntSet = U ∧ parikhWord t.yield = v)
    (s : List (Symbol (Fin m) NT)) (U : Finset NT) (v : Fin m → ℕ) :
    (U, v) ∈ evalRhsBase f s ↔
      ∃ cs : List (PTree (Fin m) NT), PTree.Valid.ValidList G cs ∧ cs.map PTree.rootSym = s ∧
        PTree.height.heightList cs ≤ h ∧ PTree.ntSet.ntSetList cs = U ∧
        parikhWord (PTree.yield.yieldList cs) = v := by
  induction s generalizing U v with
  | nil =>
    simp only [evalRhsBase, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], trivial, rfl, Nat.zero_le _, rfl, by simp [PTree.yield.yieldList]⟩
    · rintro ⟨cs, _, hmap, _, hU, hv⟩
      have hnil : cs = [] := List.map_eq_nil_iff.1 hmap
      subst hnil
      simp only [PTree.ntSet.ntSetList, PTree.yield.yieldList, parikhWord_nil] at hU hv
      exact ⟨hU.symm, hv.symm⟩
  | cons sym rest ih =>
    cases sym with
    | terminal a =>
      simp only [evalRhsBase, Finset.mem_image]
      constructor
      · rintro ⟨⟨U', v'⟩, hmem, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        rcases (ih U' v').1 hmem with ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        refine ⟨.leaf a :: cs, ⟨trivial, hcsv⟩, by simp [PTree.rootSym, hcsm], ?_, ?_, ?_⟩
        · simp [PTree.height.heightList, PTree.height, hcsht]
        · simp [PTree.ntSet.ntSetList, PTree.ntSet, hcsU]
        · change parikhWord ([a] ++ PTree.yield.yieldList cs) = Pi.single a 1 + v'
          rw [parikhWord_append, parikhWord_singleton, hcsvy]
      · rintro ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        cases cs with
        | nil => simp at hcsm
        | cons c cs' =>
          simp only [List.map_cons, List.cons.injEq] at hcsm
          cases c with
          | node _ _ => cases hcsm.1
          | leaf b =>
            cases Symbol.terminal.inj hcsm.1
            simp only [PTree.Valid.ValidList] at hcsv
            simp only [PTree.height.heightList, PTree.height, max_le_iff] at hcsht
            simp only [PTree.ntSet.ntSetList, PTree.ntSet, Finset.empty_union] at hcsU
            simp only [PTree.yield.yieldList, PTree.yield, parikhWord_append,
              parikhWord_singleton] at hcsvy
            refine ⟨(PTree.ntSet.ntSetList cs', parikhWord (PTree.yield.yieldList cs')), ?_,
              by simp [hcsU, hcsvy]⟩
            exact (ih _ _).2 ⟨cs', hcsv.2, hcsm.2, hcsht.2, rfl, rfl⟩
    | nonterminal B =>
      simp only [evalRhsBase, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨U₁, v₁⟩, hx, ⟨U₂, v₂⟩, hy, hpair⟩
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        rcases (hf B U₁ v₁).1 hx with ⟨t, htv, htr, htht, htU, hty⟩
        rcases (ih U₂ v₂).1 hy with ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        refine ⟨t :: cs, ⟨htv, hcsv⟩, by simp [htr, hcsm], ?_, ?_, ?_⟩
        · simp [PTree.height.heightList, htht, hcsht]
        · simp [PTree.ntSet.ntSetList, htU, hcsU]
        · simp [PTree.yield.yieldList, hty, hcsvy]
      · rintro ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        cases cs with
        | nil => simp at hcsm
        | cons c cs' =>
          simp only [List.map_cons, List.cons.injEq] at hcsm
          simp only [PTree.Valid.ValidList] at hcsv
          simp only [PTree.height.heightList, max_le_iff] at hcsht
          simp only [PTree.ntSet.ntSetList] at hcsU
          simp only [PTree.yield.yieldList, parikhWord_append] at hcsvy
          refine ⟨(c.ntSet, parikhWord c.yield),
            (hf B _ _).2 ⟨c, hcsv.1, hcsm.1, hcsht.1, rfl, rfl⟩,
            (PTree.ntSet.ntSetList cs', parikhWord (PTree.yield.yieldList cs')),
            (ih _ _).2 ⟨cs', hcsv.2, hcsm.2, hcsht.2, rfl, rfl⟩, by simp [hcsU, hcsvy]⟩

private lemma mem_baseTable_iff (G : FinCFG (Fin m) NT) :
    ∀ (h : ℕ) (A : NT) (U : Finset NT) (v : Fin m → ℕ),
      (U, v) ∈ baseTable G h A ↔
        ∃ t : PTree (Fin m) NT, t.Valid G ∧ t.rootSym = .nonterminal A ∧ t.height ≤ h ∧
          t.ntSet = U ∧ parikhWord t.yield = v
  | 0, A, U, v => by
    simp only [baseTable, Finset.notMem_empty, false_iff, not_exists, not_and]
    intro t _ htr hht _ _
    cases t with
    | leaf _ => cases htr
    | node _ _ => simp [PTree.height] at hht
  | h + 1, A, U, v => by
    simp only [baseTable, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (hprev | ⟨r, ⟨hr, rfl⟩, ⟨U', v'⟩, hev, hpair⟩)
      · rcases (mem_baseTable_iff G h A U v).1 hprev with ⟨t, htv, htr, htht, htU, htv'⟩
        exact ⟨t, htv, htr, Nat.le_succ_of_le htht, htU, htv'⟩
      · simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        rcases (mem_evalRhsBase_iff G (baseTable G h) h (mem_baseTable_iff G h) r.output U' v').1
          hev with ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        refine ⟨.node r.input cs, ⟨hcsm.symm ▸ hr, hcsv⟩, rfl, ?_, ?_, hcsvy⟩
        · simp only [PTree.height]; omega
        · simp [PTree.ntSet, hcsU]
    · rintro ⟨t, htv, htr, htht, rfl, rfl⟩
      cases t with
      | leaf _ => cases htr
      | node B cs =>
        have hBA : B = A := Symbol.nonterminal.inj htr
        subst hBA
        rcases htv with ⟨hrule, hcsv⟩
        right
        refine ⟨⟨B, cs.map PTree.rootSym⟩, ⟨hrule, rfl⟩,
          (PTree.ntSet.ntSetList cs, parikhWord (PTree.yield.yieldList cs)), ?_, rfl⟩
        refine (mem_evalRhsBase_iff G (baseTable G h) h (mem_baseTable_iff G h) _ _ _).2
          ⟨cs, hcsv, rfl, ?_, rfl, rfl⟩
        simp only [PTree.height] at htht
        omega

private lemma mem_evalRhsIn_iff (G : FinCFG (Fin m) NT) (U : Finset NT)
    (f : NT → Finset (Fin m → ℕ)) (h : ℕ)
    (hf : ∀ B v, v ∈ f B ↔
      ∃ t : PTree (Fin m) NT, t.Valid G ∧ t.rootSym = .nonterminal B ∧ t.height ≤ h ∧
        t.ntSet ⊆ U ∧ parikhWord t.yield = v)
    (s : List (Symbol (Fin m) NT)) (v : Fin m → ℕ) :
    v ∈ evalRhsIn f s ↔
      ∃ cs : List (PTree (Fin m) NT), PTree.Valid.ValidList G cs ∧ cs.map PTree.rootSym = s ∧
        PTree.height.heightList cs ≤ h ∧ PTree.ntSet.ntSetList cs ⊆ U ∧
        parikhWord (PTree.yield.yieldList cs) = v := by
  induction s generalizing v with
  | nil =>
    simp only [evalRhsIn, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], trivial, rfl, Nat.zero_le _, Finset.empty_subset _,
        by simp [PTree.yield.yieldList]⟩
    · rintro ⟨cs, _, hmap, _, _, hv⟩
      have hnil : cs = [] := List.map_eq_nil_iff.1 hmap
      subst hnil
      simpa [PTree.yield.yieldList] using hv.symm
  | cons sym rest ih =>
    cases sym with
    | terminal a =>
      simp only [evalRhsIn, Finset.mem_image]
      constructor
      · rintro ⟨v', hv', rfl⟩
        rcases (ih v').1 hv' with ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        refine ⟨.leaf a :: cs, ⟨trivial, hcsv⟩, by simp [PTree.rootSym, hcsm], ?_, ?_, ?_⟩
        · simp [PTree.height.heightList, PTree.height, hcsht]
        · simp [PTree.ntSet.ntSetList, PTree.ntSet, hcsU]
        · change parikhWord ([a] ++ PTree.yield.yieldList cs) = Pi.single a 1 + v'
          rw [parikhWord_append, parikhWord_singleton, hcsvy]
      · rintro ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        cases cs with
        | nil => simp at hcsm
        | cons c cs' =>
          simp only [List.map_cons, List.cons.injEq] at hcsm
          cases c with
          | node _ _ => cases hcsm.1
          | leaf b =>
            cases Symbol.terminal.inj hcsm.1
            simp only [PTree.Valid.ValidList] at hcsv
            simp only [PTree.height.heightList, PTree.height, max_le_iff] at hcsht
            simp only [PTree.ntSet.ntSetList, PTree.ntSet, Finset.empty_union] at hcsU
            simp only [PTree.yield.yieldList, PTree.yield, parikhWord_append,
              parikhWord_singleton] at hcsvy
            exact ⟨parikhWord (PTree.yield.yieldList cs'),
              (ih _).2 ⟨cs', hcsv.2, hcsm.2, hcsht.2, hcsU, rfl⟩, hcsvy⟩
    | nonterminal B =>
      simp only [evalRhsIn, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        rcases (hf B u₁).1 hu₁ with ⟨t, htv, htr, htht, htU, hty⟩
        rcases (ih u₂).1 hu₂ with ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        refine ⟨t :: cs, ⟨htv, hcsv⟩, by simp [htr, hcsm], ?_, ?_, ?_⟩
        · simp [PTree.height.heightList, htht, hcsht]
        · simp [PTree.ntSet.ntSetList, Finset.union_subset_iff, htU, hcsU]
        · simp [PTree.yield.yieldList, hty, hcsvy]
      · rintro ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
        cases cs with
        | nil => simp at hcsm
        | cons c cs' =>
          simp only [List.map_cons, List.cons.injEq] at hcsm
          simp only [PTree.Valid.ValidList] at hcsv
          simp only [PTree.height.heightList, max_le_iff] at hcsht
          simp only [PTree.ntSet.ntSetList, Finset.union_subset_iff] at hcsU
          simp only [PTree.yield.yieldList, parikhWord_append] at hcsvy
          exact ⟨parikhWord c.yield, (hf B _).2 ⟨c, hcsv.1, hcsm.1, hcsht.1, hcsU.1, rfl⟩,
            parikhWord (PTree.yield.yieldList cs'),
            (ih _).2 ⟨cs', hcsv.2, hcsm.2, hcsht.2, hcsU.2, rfl⟩, hcsvy⟩

private lemma mem_baseTableIn_iff (G : FinCFG (Fin m) NT) (U : Finset NT) :
    ∀ (h : ℕ) (A : NT) (v : Fin m → ℕ),
      v ∈ baseTableIn G U h A ↔
        ∃ t : PTree (Fin m) NT, t.Valid G ∧ t.rootSym = .nonterminal A ∧ t.height ≤ h ∧
          t.ntSet ⊆ U ∧ parikhWord t.yield = v
  | 0, A, v => by
    simp only [baseTableIn, Finset.notMem_empty, false_iff, not_exists, not_and]
    intro t _ htr hht _ _
    cases t with
    | leaf _ => cases htr
    | node _ _ => simp [PTree.height] at hht
  | h + 1, A, v => by
    unfold baseTableIn
    split_ifs with hAU
    · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro (hprev | ⟨r, ⟨hr, rfl⟩, hev⟩)
        · rcases (mem_baseTableIn_iff G U h A v).1 hprev with ⟨t, htv, htr, htht, htU, htv'⟩
          exact ⟨t, htv, htr, Nat.le_succ_of_le htht, htU, htv'⟩
        · rcases (mem_evalRhsIn_iff G U (baseTableIn G U h) h (mem_baseTableIn_iff G U h)
            r.output v).1 hev with ⟨cs, hcsv, hcsm, hcsht, hcsU, hcsvy⟩
          refine ⟨.node r.input cs, ⟨hcsm.symm ▸ hr, hcsv⟩, rfl, ?_, ?_, hcsvy⟩
          · simp only [PTree.height]; omega
          · exact Finset.insert_subset hAU hcsU
      · rintro ⟨t, htv, htr, htht, htU, rfl⟩
        cases t with
        | leaf _ => cases htr
        | node B cs =>
          have hBA : B = A := Symbol.nonterminal.inj htr
          subst hBA
          rcases htv with ⟨hrule, hcsv⟩
          right
          refine ⟨⟨B, cs.map PTree.rootSym⟩, ⟨hrule, rfl⟩, ?_⟩
          refine (mem_evalRhsIn_iff G U (baseTableIn G U h) h (mem_baseTableIn_iff G U h) _ _).2
            ⟨cs, hcsv, rfl, ?_, ?_, rfl⟩
          · simp only [PTree.height] at htht; omega
          · exact (Finset.insert_subset_iff.1 htU).2
    · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro t _ htr _ htU _
      cases t with
      | leaf _ => cases htr
      | node B cs =>
        have hBA : B = A := Symbol.nonterminal.inj htr
        subst hBA
        exact hAU (htU (Finset.mem_insert_self B _))

private lemma mem_evalRhsCtx_iff (G : FinCFG (Fin m) NT) (U : Finset NT) (A : NT)
    (fTree fCtx : NT → Finset (Fin m → ℕ)) (h : ℕ)
    (hfTree : ∀ B v, v ∈ fTree B ↔
      ∃ t : PTree (Fin m) NT, t.Valid G ∧ t.rootSym = .nonterminal B ∧ t.height ≤ h ∧
        t.ntSet ⊆ U ∧ parikhWord t.yield = v)
    (hfCtx : ∀ B v, v ∈ fCtx B ↔
      ∃ P : PCtx (Fin m) NT, P.Valid G ∧ P.rootNT = B ∧ P.holeNT = A ∧ P.height ≤ h ∧
        P.ntSet ⊆ U ∧ P.parikh = v)
    (s : List (Symbol (Fin m) NT)) (v : Fin m → ℕ) :
    v ∈ evalRhsCtx fTree fCtx s ↔
      ∃ (l : List (PTree (Fin m) NT)) (mid : PCtx (Fin m) NT) (r : List (PTree (Fin m) NT)),
        PTree.Valid.ValidList G l ∧ mid.Valid G ∧ PTree.Valid.ValidList G r ∧
        mid.holeNT = A ∧
        l.map PTree.rootSym ++ .nonterminal mid.rootNT :: r.map PTree.rootSym = s ∧
        PTree.height.heightList l ≤ h ∧ mid.height ≤ h ∧ PTree.height.heightList r ≤ h ∧
        PTree.ntSet.ntSetList l ⊆ U ∧ mid.ntSet ⊆ U ∧ PTree.ntSet.ntSetList r ⊆ U ∧
        parikhWord (PTree.yield.yieldList l) + mid.parikh +
          parikhWord (PTree.yield.yieldList r) = v := by
  induction s generalizing v with
  | nil =>
    simp only [evalRhsCtx, Finset.notMem_empty, false_iff, not_exists, not_and]
    intro l mid r _ _ _ _ hEq
    have := congrArg List.length hEq
    simp at this
  | cons sym rest ih =>
    cases sym with
    | terminal a =>
      simp only [evalRhsCtx, Finset.mem_image]
      constructor
      · rintro ⟨v', hv', rfl⟩
        rcases (ih v').1 hv' with
          ⟨l, mid, r, hlv, hmv, hrv, hmh, hEq, hlht, hmht, hrht, hlU, hmU, hrU, hpar⟩
        refine ⟨.leaf a :: l, mid, r, ⟨trivial, hlv⟩, hmv, hrv, hmh, ?_, ?_, hmht, hrht,
          ?_, hmU, hrU, ?_⟩
        · simpa [PTree.rootSym] using hEq
        · simp [PTree.height.heightList, PTree.height, hlht]
        · simp [PTree.ntSet.ntSetList, PTree.ntSet, hlU]
        · simp only [PTree.yield.yieldList, PTree.yield, parikhWord_append, parikhWord_singleton]
          rw [← hpar]; abel
      · rintro ⟨l, mid, r, hlv, hmv, hrv, hmh, hEq, hlht, hmht, hrht, hlU, hmU, hrU, hpar⟩
        cases l with
        | nil => simp at hEq
        | cons c l' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hEq
          cases c with
          | node _ _ => cases hEq.1
          | leaf b =>
            cases Symbol.terminal.inj hEq.1
            simp only [PTree.Valid.ValidList] at hlv
            simp only [PTree.height.heightList, PTree.height, max_le_iff] at hlht
            simp only [PTree.ntSet.ntSetList, PTree.ntSet, Finset.empty_union] at hlU
            simp only [PTree.yield.yieldList, PTree.yield, parikhWord_append,
              parikhWord_singleton] at hpar
            refine ⟨parikhWord (PTree.yield.yieldList l') + mid.parikh +
                parikhWord (PTree.yield.yieldList r),
              (ih _).2 ⟨l', mid, r, hlv.2, hmv, hrv, hmh, hEq.2, hlht.2, hmht, hrht,
                hlU, hmU, hrU, rfl⟩, ?_⟩
            rw [← hpar]; abel
    | nonterminal B =>
      simp only [evalRhsCtx, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro (⟨u₁, hu₁, u₂, hu₂, rfl⟩ | ⟨u₁, hu₁, u₂, hu₂, rfl⟩)
        · rcases (hfCtx B u₁).1 hu₁ with ⟨mid, hmv, hmr, hmh, hmht, hmU, hmpar⟩
          rcases (mem_evalRhsIn_iff G U fTree h hfTree rest u₂).1 hu₂ with
            ⟨r, hrv, hrm, hrht, hrU, hrpar⟩
          refine ⟨[], mid, r, trivial, hmv, hrv, hmh, ?_, Nat.zero_le _, hmht, hrht,
            Finset.empty_subset _, hmU, hrU, ?_⟩
          · simp [hmr, hrm]
          · simp [PTree.yield.yieldList, hmpar, hrpar]
        · rcases (hfTree B u₁).1 hu₁ with ⟨t, htv, htr, htht, htU, hty⟩
          rcases (ih u₂).1 hu₂ with
            ⟨l, mid, r, hlv, hmv, hrv, hmh, hEq, hlht, hmht, hrht, hlU, hmU, hrU, hpar⟩
          refine ⟨t :: l, mid, r, ⟨htv, hlv⟩, hmv, hrv, hmh, ?_, ?_, hmht, hrht, ?_, hmU, hrU, ?_⟩
          · simp [htr, hEq]
          · simp [PTree.height.heightList, htht, hlht]
          · simp [PTree.ntSet.ntSetList, Finset.union_subset_iff, htU, hlU]
          · simp only [PTree.yield.yieldList, parikhWord_append, hty]
            rw [← hpar]; abel
      · rintro ⟨l, mid, r, hlv, hmv, hrv, hmh, hEq, hlht, hmht, hrht, hlU, hmU, hrU, hpar⟩
        cases l with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, Symbol.nonterminal.injEq]
            at hEq
          simp only [PTree.yield.yieldList, parikhWord_nil, zero_add] at hpar
          left
          exact ⟨mid.parikh, (hfCtx B _).2 ⟨mid, hmv, hEq.1, hmh, hmht, hmU, rfl⟩,
            parikhWord (PTree.yield.yieldList r),
            (mem_evalRhsIn_iff G U fTree h hfTree rest _).2 ⟨r, hrv, hEq.2, hrht, hrU, rfl⟩, hpar⟩
        | cons c l' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hEq
          simp only [PTree.Valid.ValidList] at hlv
          simp only [PTree.height.heightList, max_le_iff] at hlht
          simp only [PTree.ntSet.ntSetList, Finset.union_subset_iff] at hlU
          simp only [PTree.yield.yieldList, parikhWord_append] at hpar
          right
          refine ⟨parikhWord c.yield, (hfTree B _).2 ⟨c, hlv.1, hEq.1, hlht.1, hlU.1, rfl⟩,
            parikhWord (PTree.yield.yieldList l') + mid.parikh +
              parikhWord (PTree.yield.yieldList r),
            (ih _).2 ⟨l', mid, r, hlv.2, hmv, hrv, hmh, hEq.2, hlht.2, hmht, hrht,
              hlU.2, hmU, hrU, rfl⟩, ?_⟩
          rw [← hpar]; abel

private lemma mem_pumpTable_iff (G : FinCFG (Fin m) NT) (U : Finset NT) (A : NT) :
    ∀ (h : ℕ) (B : NT) (v : Fin m → ℕ),
      v ∈ pumpTable G U A h B ↔
        ∃ P : PCtx (Fin m) NT, P.Valid G ∧ P.rootNT = B ∧ P.holeNT = A ∧ P.height ≤ h ∧
          P.ntSet ⊆ U ∧ P.parikh = v
  | 0, B, v => by
    unfold pumpTable
    split_ifs with hBA
    · simp only [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨.hole A, trivial, hBA.1.symm, rfl, le_rfl, Finset.singleton_subset_iff.2 hBA.2, rfl⟩
      · rintro ⟨P, _, hPr, hPh, hPht, _, rfl⟩
        cases P with
        | hole _ => rfl
        | node _ _ _ _ => simp [PCtx.height] at hPht
    · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro P _ hPr hPh hPht hPU _
      cases P with
      | hole H =>
        simp only [PCtx.rootNT, PCtx.holeNT, PCtx.ntSet, Finset.singleton_subset_iff] at hPr hPh hPU
        exact hBA ⟨hPr.symm.trans hPh, hPh ▸ hPU⟩
      | node _ _ _ _ => simp [PCtx.height] at hPht
  | h + 1, B, v => by
    unfold pumpTable
    split_ifs with hBU
    · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro (hprev | ⟨r, ⟨hr, rfl⟩, hev⟩)
        · rcases (mem_pumpTable_iff G U A h B v).1 hprev with
            ⟨P, hPv, hPr, hPh, hPht, hPU, hPpar⟩
          exact ⟨P, hPv, hPr, hPh, Nat.le_succ_of_le hPht, hPU, hPpar⟩
        · rcases (mem_evalRhsCtx_iff G U A (baseTableIn G U h) (pumpTable G U A h) h
            (mem_baseTableIn_iff G U h) (mem_pumpTable_iff G U A h) r.output v).1 hev with
            ⟨l, mid, rs, hlv, hmv, hrv, hmh, hEq, hlht, hmht, hrht, hlU, hmU, hrU, hpar⟩
          refine ⟨.node r.input l mid rs, ⟨hEq.symm ▸ hr, hlv, hmv, hrv⟩, rfl, hmh, ?_, ?_, hpar⟩
          · simp only [PCtx.height]; omega
          · simp only [PCtx.ntSet]
            exact Finset.insert_subset hBU (Finset.union_subset (Finset.union_subset hlU hmU) hrU)
      · rintro ⟨P, hPv, hPr, hPh, hPht, hPU, rfl⟩
        cases P with
        | hole H =>
          simp only [PCtx.rootNT, PCtx.holeNT, PCtx.ntSet,
            Finset.singleton_subset_iff] at hPr hPh hPU
          left
          exact (mem_pumpTable_iff G U A h B 0).2
            ⟨.hole H, trivial, hPr, hPh, Nat.zero_le _, Finset.singleton_subset_iff.2 hPU, rfl⟩
        | node B' l mid rs =>
          simp only [PCtx.rootNT] at hPr
          subst hPr
          rcases hPv with ⟨hrule, hlv, hmv, hrv⟩
          simp only [PCtx.height] at hPht
          simp only [PCtx.ntSet, Finset.insert_subset_iff, Finset.union_subset_iff] at hPU
          right
          refine ⟨⟨B', l.map PTree.rootSym ++ .nonterminal mid.rootNT :: rs.map PTree.rootSym⟩,
            ⟨hrule, rfl⟩, ?_⟩
          exact (mem_evalRhsCtx_iff G U A (baseTableIn G U h) (pumpTable G U A h) h
            (mem_baseTableIn_iff G U h) (mem_pumpTable_iff G U A h) _ _).2
            ⟨l, mid, rs, hlv, hmv, hrv, hPh, rfl, by omega, by omega, by omega,
              hPU.2.1.1, hPU.2.1.2, hPU.2.2, rfl⟩
    · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro P _ hPr _ _ hPU _
      exact hBU (hPU (hPr ▸ PCtx.rootNT_mem_ntSet P))

/-! ### Main Effective Parikh Theorem -/

private lemma exists_tree_of_add_pumps (G : FinCFG (Fin m) NT) {U : Finset NT}
    {ps : List (Fin m → ℕ)}
    (hps : ∀ p ∈ ps, ∃ A ∈ U, ∃ P : PCtx (Fin m) NT,
      P.Valid G ∧ P.rootNT = A ∧ P.holeNT = A ∧ P.ntSet ⊆ U ∧ P.parikh = p)
    {t₀ : PTree (Fin m) NT} (ht₀v : t₀.Valid G) (ht₀r : t₀.rootSym = .nonterminal G.initial)
    (ht₀U : t₀.ntSet = U) :
    ∀ (c : Fin ps.length → ℕ),
      ∃ t : PTree (Fin m) NT, t.Valid G ∧ t.rootSym = .nonterminal G.initial ∧ t.ntSet = U ∧
        parikhWord t.yield = parikhWord t₀.yield + ∑ j : Fin ps.length, c j • ps.get j := by
  have hadd1 : ∀ (t : PTree (Fin m) NT) (p : Fin m → ℕ),
      t.Valid G → t.rootSym = .nonterminal G.initial → t.ntSet = U → p ∈ ps →
      ∃ t' : PTree (Fin m) NT, t'.Valid G ∧ t'.rootSym = .nonterminal G.initial ∧ t'.ntSet = U ∧
        parikhWord t'.yield = parikhWord t.yield + p := by
    intro t p htv htr htU hp
    rcases hps p hp with ⟨A, hAU, P, hPv, hPr, hPh, hPU, rfl⟩
    rcases PCtx.exists_split_of_mem_ntSet G t htv (htU.symm ▸ hAU) with
      ⟨C, s, hCv, hsv, hCh, hsr, hplug⟩
    have hPs_root : (P.plug s).rootSym = .nonterminal C.holeNT := by
      rw [PCtx.rootSym_plug (hPh.symm ▸ hsr), hPr, hCh]
    have hCr : C.rootNT = G.initial := by
      have h1 := PCtx.rootSym_plug (hCh.symm ▸ hsr)
      rw [hplug, htr] at h1
      exact (Symbol.nonterminal.inj h1).symm
    refine ⟨C.plug (P.plug s), ?_, ?_, ?_, ?_⟩
    · exact (PCtx.valid_plug_iff G hPs_root).2
        ⟨hCv, (PCtx.valid_plug_iff G (hPh.symm ▸ hsr)).2 ⟨hPv, hsv⟩⟩
    · rw [PCtx.rootSym_plug hPs_root, hCr]
    · rw [PCtx.ntSet_plug hPs_root, PCtx.ntSet_plug (hPh.symm ▸ hsr)]
      have hC_s : C.ntSet ∪ s.ntSet = U := by
        rw [← PCtx.ntSet_plug (hCh.symm ▸ hsr), hplug, htU]
      calc C.ntSet ∪ (P.ntSet ∪ s.ntSet) = (C.ntSet ∪ s.ntSet) ∪ P.ntSet := by
            ext x; simp only [Finset.mem_union]; tauto
        _ = U ∪ P.ntSet := by rw [hC_s]
        _ = U := Finset.union_eq_left.2 hPU
    · rw [PCtx.parikh_plug, PCtx.parikh_plug, ← hplug, PCtx.parikh_plug]
      abel
  have hadd_nsmul : ∀ (k : ℕ) (t : PTree (Fin m) NT) (p : Fin m → ℕ),
      t.Valid G → t.rootSym = .nonterminal G.initial → t.ntSet = U → p ∈ ps →
      ∃ t' : PTree (Fin m) NT, t'.Valid G ∧ t'.rootSym = .nonterminal G.initial ∧ t'.ntSet = U ∧
        parikhWord t'.yield = parikhWord t.yield + k • p := by
    intro k
    induction k with
    | zero =>
      intro t _ htv htr htU _
      exact ⟨t, htv, htr, htU, by simp⟩
    | succ k ih =>
      intro t p htv htr htU hp
      rcases ih t p htv htr htU hp with ⟨t₁, ht₁v, ht₁r, ht₁U, ht₁par⟩
      rcases hadd1 t₁ p ht₁v ht₁r ht₁U hp with ⟨t₂, ht₂v, ht₂r, ht₂U, ht₂par⟩
      refine ⟨t₂, ht₂v, ht₂r, ht₂U, ?_⟩
      rw [ht₂par, ht₁par, add_assoc, add_nsmul, one_nsmul]
  intro c
  suffices h : ∀ (S : Finset (Fin ps.length)),
      ∃ t : PTree (Fin m) NT, t.Valid G ∧ t.rootSym = .nonterminal G.initial ∧ t.ntSet = U ∧
        parikhWord t.yield = parikhWord t₀.yield + ∑ j ∈ S, c j • ps.get j from h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨t₀, ht₀v, ht₀r, ht₀U, by simp⟩
  | @insert j S' hj ih =>
    rcases ih with ⟨t₁, ht₁v, ht₁r, ht₁U, ht₁par⟩
    rcases hadd_nsmul (c j) t₁ (ps.get j) ht₁v ht₁r ht₁U (List.get_mem ps j) with
      ⟨t₂, ht₂v, ht₂r, ht₂U, ht₂par⟩
    refine ⟨t₂, ht₂v, ht₂r, ht₂U, ?_⟩
    rw [ht₂par, ht₁par, Finset.sum_insert hj]
    abel

/-- **Effective Parikh's Theorem**: `evalSemilinearRep (cfgParikhRep G)` is the exact Parikh image
of `G.toCFG.language`. -/
theorem evalSemilinearRep_cfgParikhRep [Fintype NT] (G : FinCFG (Fin m) NT) :
    evalSemilinearRep (cfgParikhRep G) = parikhImage G.toCFG.language := by
  let H := parikhHeight NT
  ext v
  rw [mem_evalSemilinearRep_iff, mem_parikhImage_iff]
  constructor
  · rintro ⟨L, hLmem, hvL⟩
    rw [mem_evalLinearRep_iff] at hvL
    rcases hvL with ⟨c, rfl⟩
    simp only [cfgParikhRep, Finset.mem_sort, Finset.mem_image] at hLmem
    rcases hLmem with ⟨⟨U, b⟩, hbase, rfl⟩
    rcases (mem_baseTable_iff G H G.initial U b).1 hbase with ⟨t₀, ht₀v, ht₀r, _, ht₀U, rfl⟩
    have hps : ∀ p ∈ (U.biUnion fun A ↦ pumpTable G U A (H + 1) A).sort vecLe,
        ∃ A ∈ U, ∃ P : PCtx (Fin m) NT,
          P.Valid G ∧ P.rootNT = A ∧ P.holeNT = A ∧ P.ntSet ⊆ U ∧ P.parikh = p := by
      intro p hp
      rw [Finset.mem_sort, Finset.mem_biUnion] at hp
      rcases hp with ⟨A, hAU, hpm⟩
      rcases (mem_pumpTable_iff G U A (H + 1) A p).1 hpm with
        ⟨P, hPv, hPr, hPh, _, hPU, hPpar⟩
      exact ⟨A, hAU, P, hPv, hPr, hPh, hPU, hPpar⟩
    rcases exists_tree_of_add_pumps G hps ht₀v ht₀r ht₀U c with ⟨t, htv, htr, _, htpar⟩
    refine ⟨t.yield, ?_, htpar⟩
    rw [FinCFG.mem_language_iff_mem_langFrom, PTree.mem_langFrom_iff_exists_ptree]
    exact ⟨t, htv, htr, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [FinCFG.mem_language_iff_mem_langFrom, PTree.mem_langFrom_iff_exists_ptree] at hw
    rcases hw with ⟨t, htv, htr, rfl⟩
    have haux : ∀ n (t : PTree (Fin m) NT), t.size ≤ n →
        t.Valid G → t.rootSym = .nonterminal G.initial →
        ∃ b : Fin m → ℕ, (t.ntSet, b) ∈ baseTable G H G.initial ∧
          parikhWord t.yield ∈ evalLinearRep
            (b, (t.ntSet.biUnion fun A ↦ pumpTable G t.ntSet A (H + 1) A).sort vecLe) := by
      intro n
      induction n with
      | zero =>
        intro t hsz
        have := PTree.size_pos t
        omega
      | succ n ih =>
        intro t hsz htv htr
        by_cases hht : t.height ≤ H
        · refine ⟨parikhWord t.yield,
            (mem_baseTable_iff G H G.initial t.ntSet _).2 ⟨t, htv, htr, hht, rfl, rfl⟩,
            (mem_evalLinearRep_iff _ _).2 ⟨fun _ ↦ 0, by simp⟩⟩
        · rcases exists_bounded_pump G t G.initial htv htr (Nat.lt_of_not_ge hht) with
            ⟨C, P, s, hCv, hPv, hsv, hPsize, hPrh, hCh, hsr, hplug, hnt, hPht⟩
          let t' := C.plug s
          have hsrC : s.rootSym = .nonterminal C.holeNT := by rw [hsr, hCh, hPrh]
          have hPs_root : (P.plug s).rootSym = .nonterminal C.holeNT := by
            rw [PCtx.rootSym_plug hsr, hCh]
          have ht'v : t'.Valid G := (PCtx.valid_plug_iff G hsrC).2 ⟨hCv, hsv⟩
          have ht'r : t'.rootSym = .nonterminal G.initial := by
            have h1 := PCtx.rootSym_plug hPs_root
            rw [hplug, htr] at h1
            rw [PCtx.rootSym_plug hsrC, h1]
          have ht'sz : t'.size ≤ n := by
            have h1 : t.size = C.size + P.size + s.size := by
              rw [← hplug, PCtx.size_plug, PCtx.size_plug]; omega
            have h2 : t'.size = C.size + s.size := PCtx.size_plug C s
            omega
          rcases ih t' ht'sz ht'v ht'r with ⟨b, hbase, hmem'⟩
          have hnt' : t'.ntSet = t.ntSet := hnt
          rw [hnt'] at hbase hmem'
          rw [mem_evalLinearRep_iff] at hmem'
          rcases hmem' with ⟨c, hce⟩
          have hPnt : P.ntSet ⊆ t.ntSet := by
            rw [← hplug, PCtx.ntSet_plug hPs_root, PCtx.ntSet_plug hsr]
            exact Finset.subset_union_left.trans Finset.subset_union_right
          have hA_mem : P.rootNT ∈ t.ntSet := hPnt (PCtx.rootNT_mem_ntSet P)
          have hP_in_sort : P.parikh ∈
              (t.ntSet.biUnion fun A ↦ pumpTable G t.ntSet A (H + 1) A).sort vecLe := by
            rw [Finset.mem_sort, Finset.mem_biUnion]
            exact ⟨P.rootNT, hA_mem,
              (mem_pumpTable_iff G t.ntSet P.rootNT (H + 1) P.rootNT P.parikh).2
                ⟨P, hPv, rfl, hPrh.symm, hPht, hPnt, rfl⟩⟩
          rcases List.mem_iff_get.1 hP_in_sort with ⟨j₀, hj₀⟩
          refine ⟨b, hbase, (mem_evalLinearRep_iff _ _).2
            ⟨fun j ↦ c j + if j = j₀ then 1 else 0, ?_⟩⟩
          have hpar_eq : parikhWord t.yield = parikhWord t'.yield + P.parikh := by
            rw [← hplug, PCtx.parikh_plug, PCtx.parikh_plug]
            change C.parikh + (P.parikh + parikhWord s.yield) =
              parikhWord (C.plug s).yield + P.parikh
            rw [PCtx.parikh_plug]
            abel
          rw [hpar_eq, hce, ← hj₀]
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          abel
    rcases haux t.size t le_rfl htv htr with ⟨b, hbase, hmem⟩
    refine ⟨(b, (t.ntSet.biUnion fun A ↦ pumpTable G t.ntSet A (H + 1) A).sort vecLe), ?_, hmem⟩
    simp only [cfgParikhRep, Finset.mem_sort, Finset.mem_image]
    exact ⟨(t.ntSet, b), hbase, rfl⟩

/-- Computable `SemilinearRep m` for the Parikh image of an empty-store PDA over `Fin m`. -/
def pdaParikhRep {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : PDA Q (Fin m) Γ) : SemilinearRep m :=
  cfgParikhRep M.pdaToCFG

/-- Exact soundness and completeness of `pdaParikhRep`. -/
theorem evalSemilinearRep_pdaParikhRep {Q Γ : Type}
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] (M : PDA Q (Fin m) Γ) :
    evalSemilinearRep (pdaParikhRep M) = parikhImage M.language := by
  rw [pdaParikhRep, evalSemilinearRep_cfgParikhRep, PDA.pdaToCFG_language]

end ComputableParikh

/-- Parikh's Theorem for finite context-free grammars: `parikhImage G.toCFG.language` is a
Mathlib `IsSemilinearSet`. -/
theorem cfg_parikhImage_isSemilinearSet {m : ℕ} {NT : Type} [Finite NT] (G : FinCFG (Fin m) NT) :
    IsSemilinearSet (parikhImage G.toCFG.language) := by
  classical
  let _ : Fintype NT := Fintype.ofFinite NT
  rw [← evalSemilinearRep_cfgParikhRep G]
  exact isSemilinearSet_evalSemilinearRep (cfgParikhRep G)

/-- Parikh's Theorem for empty-store PDAs over `Fin m`: `parikhImage M.language` is semilinear. -/
theorem pda_parikhImage_isSemilinearSet {m : ℕ} {Q Γ : Type} [Finite Q] [Finite Γ]
    (M : PDA Q (Fin m) Γ) :
    IsSemilinearSet (parikhImage M.language) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Γ := Fintype.ofFinite Γ
  rw [← evalSemilinearRep_pdaParikhRep M]
  exact isSemilinearSet_evalSemilinearRep (pdaParikhRep M)

end Papers.arxiv_2608_24259
