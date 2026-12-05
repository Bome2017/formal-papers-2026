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

public import Papers.arxiv_2608_24259.CountTurns

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2608_24259.CFG
import Papers.arxiv_2608_24259.WordCombinatorics

/-!
# Counterexample to the Literal Universal Bijection in `Lemma \ref{lemma:countTurns}`

The paper states `Lemma \ref{lemma:countTurns}` (`main.tex:507–511`) as a literal universal
biconditional over all strings `w ∈ (Σ ∪ {a₀})*`:
> "a string `w ∈ (Σ ∪ {a₀})*` is accepted by `M₀` if and only if the string `π_Σ(w)` is accepted
> by a computation of `M` that makes exactly `|w|_{a₀}` turns."

This literal universal biconditional over arbitrary interleavings of `a₀` is **false** for general
PDAs under all standing assumptions of Section 2 (`main.tex:270–296`): for the 3-state deterministic
empty-store PDA `counterexPDA` accepting `{aⁿ bⁿ | n ≥ 1}` in exactly `n` turns, any PDA `M₀`
satisfying the literal biconditional would satisfy
`L(M₀) ∩ a₀* a* b* = {a₀ⁿ aⁿ bⁿ | n ≥ 1}`, contradicting the context-free pumping lemma.

The paper's actual proof (`main.tex:515–573`, formalized in `CountTurns.lean`) establishes the
exact existential / Parikh-preserving form (`lemma_countTurns`), under which all downstream results
in the paper hold unmodified.

## Main results

- `counterexPDA`: 3-state deterministic empty-store PDA accepting `{falseⁿ ++ trueⁿ | n ≥ 1}` with
  exact turn count `n`.
- `counterexPDA_nonvacuous`: concrete witness that `counterexPDA` accepts `[false, true]` in `1`
  turn.
- `lemma_countTurns_literal_counterexample`: no finite-state empty-store PDA `M₀` over `Option Bool`
  satisfies the literal universal biconditional for `counterexPDA`.
-/

public section

namespace Papers.arxiv_2608_24259

/-! ### Context-free pumping lemma for `FinCFG` -/

section Pumping

private inductive PTreeD (T NT : Type) where
  | leaf (a : T)
  | node (A : NT) (children : List (PTreeD T NT))

private def PTreeD.rootSym {T NT : Type} : PTreeD T NT → Symbol T NT
  | .leaf a => .terminal a
  | .node A _ => .nonterminal A

private def PTreeD.size {T NT : Type} : PTreeD T NT → ℕ
  | .leaf _ => 1
  | .node _ cs => 1 + go cs
where
  go : List (PTreeD T NT) → ℕ
    | [] => 0
    | c :: cs => c.size + go cs

private lemma size_pos_dis {T NT : Type} (t : PTreeD T NT) : 0 < t.size := by
  cases t <;> simp [PTreeD.size]

private lemma sizeList_eq_sum_dis {T NT : Type} (cs : List (PTreeD T NT)) :
    PTreeD.size.go cs = (cs.map PTreeD.size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [PTreeD.size.go, ih]

private lemma size_lt_of_mem_children_dis {T NT : Type} (A : NT) {cs : List (PTreeD T NT)}
    {c : PTreeD T NT} (hc : c ∈ cs) : c.size < (PTreeD.node A cs).size := by
  simp only [PTreeD.size, sizeList_eq_sum_dis]
  have hle : c.size ≤ (cs.map PTreeD.size).sum := List.le_sum_of_mem (List.mem_map_of_mem hc)
  omega

private lemma ptreeD_ind {T NT : Type} {motive : PTreeD T NT → Prop}
    (hleaf : ∀ a, motive (.leaf a))
    (hnode : ∀ A cs, (∀ c ∈ cs, motive c) → motive (.node A cs)) :
    ∀ t, motive t := by
  intro t
  have haux : ∀ n t, t.size ≤ n → motive t := by
    intro n
    induction n with
    | zero => intro t ht; have := size_pos_dis t; omega
    | succ n ih =>
      intro t ht
      cases t with
      | leaf a => exact hleaf a
      | node A cs =>
        refine hnode A cs fun c hc ↦ ih c ?_
        have hlt := size_lt_of_mem_children_dis A hc
        omega
  exact haux t.size t le_rfl

private def PTreeD.height {T NT : Type} : PTreeD T NT → ℕ
  | .leaf _ => 0
  | .node _ cs => 1 + go cs
where
  go : List (PTreeD T NT) → ℕ
    | [] => 0
    | c :: cs => max c.height (go cs)

private def PTreeD.yield {T NT : Type} : PTreeD T NT → List T
  | .leaf a => [a]
  | .node _ cs => go cs
where
  go : List (PTreeD T NT) → List T
    | [] => []
    | c :: cs => c.yield ++ go cs

private def PTreeD.Valid {T NT : Type} (G : FinCFG T NT) : PTreeD T NT → Prop
  | .leaf _ => True
  | .node A cs => ⟨A, cs.map PTreeD.rootSym⟩ ∈ G.rules ∧ go G cs
where
  go (G : FinCFG T NT) : List (PTreeD T NT) → Prop
    | [] => True
    | c :: cs => c.Valid G ∧ go G cs

private lemma yieldList_append_dis {T NT : Type} (l r : List (PTreeD T NT)) :
    PTreeD.yield.go (l ++ r) = PTreeD.yield.go l ++ PTreeD.yield.go r := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [PTreeD.yield.go, ih, List.append_assoc]

private lemma validList_iff_dis {T NT : Type} (G : FinCFG T NT) (cs : List (PTreeD T NT)) :
    PTreeD.Valid.go G cs ↔ ∀ c ∈ cs, c.Valid G := by
  induction cs with
  | nil => simp [PTreeD.Valid.go]
  | cons c cs ih => simp [PTreeD.Valid.go, ih]

private lemma validList_append_dis {T NT : Type} (G : FinCFG T NT) (l r : List (PTreeD T NT)) :
    PTreeD.Valid.go G (l ++ r) ↔ PTreeD.Valid.go G l ∧ PTreeD.Valid.go G r := by
  simp [validList_iff_dis, or_imp, forall_and]

private lemma heightList_append_dis {T NT : Type} (l r : List (PTreeD T NT)) :
    PTreeD.height.go (l ++ r) = max (PTreeD.height.go l) (PTreeD.height.go r) := by
  induction l with
  | nil => simp [PTreeD.height.go]
  | cons c l ih => simp [PTreeD.height.go, ih, Nat.max_assoc]

private lemma sizeList_append_dis {T NT : Type} (l r : List (PTreeD T NT)) :
    PTreeD.size.go (l ++ r) = PTreeD.size.go l + PTreeD.size.go r := by
  induction l with
  | nil => simp [PTreeD.size.go]
  | cons c l ih => simp [PTreeD.size.go, ih, Nat.add_assoc]

private lemma derives_of_valid_dis {T NT : Type} (G : FinCFG T NT) (t : PTreeD T NT)
    (ht : t.Valid G) : G.toCFG.Derives [t.rootSym] (t.yield.map .terminal) := by
  induction t using ptreeD_ind with
  | hleaf a => exact .refl _
  | hnode A cs ih =>
    rcases ht with ⟨hrule, hcs⟩
    rw [validList_iff_dis] at hcs
    have hstep : G.toCFG.Derives [.nonterminal A] (cs.map PTreeD.rootSym) :=
      Relation.ReflTransGen.single ⟨⟨A, cs.map PTreeD.rootSym⟩, hrule,
        ContextFreeRule.Rewrites.input_output⟩
    have hlist : ∀ l : List (PTreeD T NT),
        (∀ c ∈ l, G.toCFG.Derives [c.rootSym] (c.yield.map .terminal)) →
        G.toCFG.Derives (l.map PTreeD.rootSym) ((PTreeD.yield.go l).map .terminal) := by
      intro l hl
      induction l with
      | nil => exact .refl _
      | cons c rest ihr =>
        have hc := hl c List.mem_cons_self
        have hr := ihr fun c' hmem ↦ hl c' (List.mem_cons_of_mem _ hmem)
        have happ := ContextFreeGrammar.Derives.append hc hr
        simpa only [List.map_cons, List.singleton_append, PTreeD.yield.go, List.map_append]
          using happ
    exact hstep.trans (hlist cs fun c hc ↦ ih c hc (hcs c hc))

private lemma mem_langFrom_iff_exists_ptreeD {T NT : Type} (G : FinCFG T NT) (A : NT)
    (w : List T) :
    w ∈ G.langFrom A ↔
      ∃ t : PTreeD T NT, t.Valid G ∧ t.rootSym = .nonterminal A ∧ t.yield = w := by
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
              ∃ cs : List (PTreeD T NT), PTreeD.Valid.go G cs ∧ cs.map PTreeD.rootSym = s ∧
                PTreeD.yield.go cs = v := by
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
                · simp [PTreeD.rootSym, hcs'm]
                · simp [PTreeD.yield.go, PTreeD.yield, hcs'y]
              | nonterminal B =>
                rcases ih n₁ (by omega) B u hx with ⟨tB, htBv, htBr, htBy⟩
                refine ⟨tB :: cs', ⟨htBv, hcs'v⟩, ?_, ?_⟩
                · simp [htBr, hcs'm]
                · simp [PTreeD.yield.go, htBy, hcs'y]
          rcases hbuild r.output m le_rfl w h2 with ⟨cs, hcsv, hcsm, hcsy⟩
          refine ⟨.node r.input cs, ⟨?_, hcsv⟩, rfl, hcsy⟩
          rw [hcsm]; exact hr
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          have : xs ++ [Symbol.nonterminal r.input] ++ l₂ = [] := hEq.2.symm
          simp at this
  · rintro ⟨t, htv, htr, rfl⟩
    have hd := derives_of_valid_dis G t htv
    rwa [htr] at hd

private inductive PCtxD (T NT : Type) where
  | hole (H : NT)
  | node (A : NT) (left : List (PTreeD T NT)) (mid : PCtxD T NT) (right : List (PTreeD T NT))

private def PCtxD.rootNT {T NT : Type} : PCtxD T NT → NT
  | .hole H => H
  | .node A _ _ _ => A

private def PCtxD.holeNT {T NT : Type} : PCtxD T NT → NT
  | .hole H => H
  | .node _ _ m _ => m.holeNT

private def PCtxD.plug {T NT : Type} : PCtxD T NT → PTreeD T NT → PTreeD T NT
  | .hole _, t => t
  | .node A l m r, t => .node A (l ++ m.plug t :: r)

private def PCtxD.comp {T NT : Type} : PCtxD T NT → PCtxD T NT → PCtxD T NT
  | .hole _, C₂ => C₂
  | .node A l m r, C₂ => .node A l (m.comp C₂) r

private def PCtxD.size {T NT : Type} : PCtxD T NT → ℕ
  | .hole _ => 0
  | .node _ l m r => 1 + PTreeD.size.go l + m.size + PTreeD.size.go r

private def PCtxD.Valid {T NT : Type} (G : FinCFG T NT) : PCtxD T NT → Prop
  | .hole _ => True
  | .node A l m r =>
      ⟨A, l.map PTreeD.rootSym ++ .nonterminal m.rootNT :: r.map PTreeD.rootSym⟩ ∈ G.rules ∧
        PTreeD.Valid.go G l ∧ m.Valid G ∧ PTreeD.Valid.go G r

private def ctxLeftYield {T NT : Type} : PCtxD T NT → List T
  | .hole _ => []
  | .node _ l m _ => PTreeD.yield.go l ++ ctxLeftYield m

private def ctxRightYield {T NT : Type} : PCtxD T NT → List T
  | .hole _ => []
  | .node _ _ m r => ctxRightYield m ++ PTreeD.yield.go r

private lemma yield_plug_dis {T NT : Type} (C : PCtxD T NT) (t : PTreeD T NT) :
    (C.plug t).yield = ctxLeftYield C ++ t.yield ++ ctxRightYield C := by
  induction C with
  | hole _ => simp [PCtxD.plug, ctxLeftYield, ctxRightYield]
  | node A l m r ih =>
    simp [PCtxD.plug, PTreeD.yield, yieldList_append_dis, PTreeD.yield.go,
      ctxLeftYield, ctxRightYield, ih, List.append_assoc]

private lemma size_plug_dis {T NT : Type} (C : PCtxD T NT) (t : PTreeD T NT) :
    (C.plug t).size = C.size + t.size := by
  induction C with
  | hole _ => simp [PCtxD.plug, PCtxD.size]
  | node _ l m r ih =>
    simp only [PCtxD.plug, PCtxD.size, PTreeD.size, sizeList_append_dis, PTreeD.size.go, ih]
    omega

private lemma tree_height_le_plug_dis {T NT : Type} (C : PCtxD T NT) (t : PTreeD T NT) :
    t.height ≤ (C.plug t).height := by
  induction C with
  | hole _ => exact le_rfl
  | node _ l m r ih =>
    simp only [PCtxD.plug, PTreeD.height, heightList_append_dis, PTreeD.height.go]
    omega

private lemma plug_comp_dis {T NT : Type} (C₁ C₂ : PCtxD T NT) (t : PTreeD T NT) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with
  | hole _ => rfl
  | node _ _ _ _ ih => simp [PCtxD.comp, PCtxD.plug, ih]

private lemma rootNT_comp_dis {T NT : Type} {C₁ C₂ : PCtxD T NT} (h : C₁.holeNT = C₂.rootNT) :
    (C₁.comp C₂).rootNT = C₁.rootNT := by
  cases C₁ with
  | hole _ => exact h.symm
  | node _ _ _ _ => rfl

private lemma holeNT_comp_dis {T NT : Type} (C₁ C₂ : PCtxD T NT) :
    (C₁.comp C₂).holeNT = C₂.holeNT := by
  induction C₁ with
  | hole _ => rfl
  | node _ _ _ _ ih => exact ih

private lemma rootSym_plug_dis {T NT : Type} {C : PCtxD T NT} {t : PTreeD T NT}
    (ht : t.rootSym = .nonterminal C.holeNT) :
    (C.plug t).rootSym = .nonterminal C.rootNT := by
  cases C with
  | hole _ => exact ht
  | node _ _ _ _ => rfl

private lemma valid_plug_iff_dis {T NT : Type} (G : FinCFG T NT) {C : PCtxD T NT}
    {t : PTreeD T NT} (ht : t.rootSym = .nonterminal C.holeNT) :
    (C.plug t).Valid G ↔ C.Valid G ∧ t.Valid G := by
  induction C with
  | hole _ => simp [PCtxD.plug, PCtxD.Valid]
  | node A l m r ih =>
    have hrm : (m.plug t).rootSym = .nonterminal m.rootNT := rootSym_plug_dis ht
    simp only [PCtxD.plug, PCtxD.Valid, PTreeD.Valid, List.map_append, List.map_cons, hrm,
      validList_append_dis, PTreeD.Valid.go, ih ht]
    tauto

private def ctxIter {T NT : Type} (C : PCtxD T NT) : ℕ → PCtxD T NT
  | 0 => .hole C.holeNT
  | k + 1 => C.comp (ctxIter C k)

private lemma ctxIter_rootNT {T NT : Type} {C : PCtxD T NT} (h : C.rootNT = C.holeNT) (k : ℕ) :
    (ctxIter C k).rootNT = C.holeNT := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ctxIter, rootNT_comp_dis (by rw [ih]), h]

private lemma ctxIter_holeNT {T NT : Type} (C : PCtxD T NT) (k : ℕ) :
    (ctxIter C k).holeNT = C.holeNT := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ctxIter, holeNT_comp_dis, ih]

private lemma ctxIter_valid {T NT : Type} {G : FinCFG T NT} {C : PCtxD T NT}
    (h : C.rootNT = C.holeNT) (hv : C.Valid G) (k : ℕ) :
    (ctxIter C k).Valid G := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hcomp : ∀ (C₁ C₂ : PCtxD T NT), C₁.holeNT = C₂.rootNT →
        C₁.Valid G → C₂.Valid G → (C₁.comp C₂).Valid G := by
      intro C₁ C₂ h12 hv1 hv2
      induction C₁ with
      | hole _ => exact hv2
      | node A l m r ihm =>
        rcases hv1 with ⟨hrule, hl, hm, hr⟩
        dsimp only [PCtxD.comp, PCtxD.Valid]
        refine ⟨?_, hl, ihm h12 hm, hr⟩
        rw [rootNT_comp_dis (C₁ := m) h12]
        exact hrule
    exact hcomp C (ctxIter C k) (ctxIter_rootNT h k).symm hv ih

private lemma ctxIter_yield {T NT : Type} (C : PCtxD T NT) (t : PTreeD T NT) (k : ℕ) :
    ((ctxIter C k).plug t).yield =
      wordPow (ctxLeftYield C) k ++ t.yield ++ wordPow (ctxRightYield C) k := by
  induction k with
  | zero => simp [ctxIter, PCtxD.plug, wordPow_zero]
  | succ k ih =>
    rw [ctxIter, plug_comp_dis, yield_plug_dis, ih, wordPow_succ]
    have hr : wordPow (ctxRightYield C) k ++ ctxRightYield C =
        wordPow (ctxRightYield C) (k + 1) := by
      rw [wordPow_add, wordPow_one]
    simp only [List.append_assoc, hr]

private lemma length_yield_le_pow_height {T NT : Type} (G : FinCFG T NT) :
    let b := max 2 (G.rules.sup fun r ↦ r.output.length)
    ∀ t : PTreeD T NT, t.Valid G → t.yield.length ≤ b ^ t.height := by
  intro b t
  have hb2 : 2 ≤ b := le_max_left _ _
  induction t using ptreeD_ind with
  | hleaf a =>
    intro _
    simp [PTreeD.yield, PTreeD.height]
  | hnode A cs ih =>
    rintro ⟨hrule, hvalid⟩
    rw [validList_iff_dis] at hvalid
    have hcs_le : cs.length ≤ b := by
      have hsup : (⟨A, cs.map PTreeD.rootSym⟩ : ContextFreeRule T NT).output.length ≤
          G.rules.sup (fun r ↦ r.output.length) := Finset.le_sup (f :=
            fun r ↦ r.output.length) hrule
      simp only [List.length_map] at hsup
      exact hsup.trans (le_max_right _ _)
    have hlist : ∀ l : List (PTreeD T NT),
        (∀ c ∈ l, c.yield.length ≤ b ^ PTreeD.height.go cs) →
        (PTreeD.yield.go l).length ≤ l.length * b ^ PTreeD.height.go cs := by
      intro l hl
      induction l with
      | nil => simp [PTreeD.yield.go]
      | cons c l ihl =>
        simp only [PTreeD.yield.go, List.length_append, List.length_cons, Nat.succ_mul]
        have hc := hl c List.mem_cons_self
        have hr := ihl fun c' hm ↦ hl c' (List.mem_cons_of_mem _ hm)
        omega
    have hch : ∀ c ∈ cs, c.yield.length ≤ b ^ PTreeD.height.go cs := by
      intro c hc
      have h1 := ih c hc (hvalid c hc)
      have hle_h : c.height ≤ PTreeD.height.go cs := by
        clear h1 hrule hvalid ih hcs_le hlist
        induction cs with
        | nil => cases hc
        | cons x xs ihx =>
          simp only [PTreeD.height.go]
          rcases List.mem_cons.1 hc with rfl | hmem
          · exact le_max_left _ _
          · exact (ihx hmem).trans (le_max_right _ _)
      exact h1.trans (Nat.pow_le_pow_right (by omega) hle_h)
    have hsum := hlist cs hch
    calc (PTreeD.node A cs).yield.length
        = (PTreeD.yield.go cs).length := rfl
      _ ≤ cs.length * b ^ PTreeD.height.go cs := hsum
      _ ≤ b * b ^ PTreeD.height.go cs := Nat.mul_le_mul_right _ hcs_le
      _ = b ^ (1 + PTreeD.height.go cs) := by rw [Nat.add_comm 1, Nat.pow_succ']
      _ = b ^ (PTreeD.node A cs).height := rfl

private lemma exists_split_height_ge {T NT : Type} {cs : List (PTreeD T NT)} {d : ℕ}
    (hd : 1 ≤ d) (h : d ≤ PTreeD.height.go cs) :
    ∃ l c r, cs = l ++ c :: r ∧ d ≤ c.height := by
  induction cs with
  | nil => simp [PTreeD.height.go] at h; omega
  | cons c cs ih =>
    simp only [PTreeD.height.go, le_max_iff] at h
    rcases h with hc | hcs
    · exact ⟨[], c, cs, rfl, hc⟩
    · rcases ih hcs with ⟨l, c', r, rfl, hc'⟩
      exact ⟨c :: l, c', r, rfl, hc'⟩

private lemma exists_subtree_of_height {T NT : Type} (d : ℕ) (hd : 1 ≤ d) :
    ∀ t : PTreeD T NT, d ≤ t.height →
      ∃ (C : PCtxD T NT) (s : PTreeD T NT),
        t = C.plug s ∧ s.rootSym = .nonterminal C.holeNT ∧
        t.rootSym = .nonterminal C.rootNT ∧ s.height = d := by
  intro t
  induction t using ptreeD_ind with
  | hleaf _ =>
    intro h; simp [PTreeD.height] at h; omega
  | hnode A cs ih =>
    intro h
    by_cases heq : (PTreeD.node A cs).height = d
    · exact ⟨.hole A, .node A cs, rfl, rfl, rfl, heq⟩
    · have hgt : d ≤ PTreeD.height.go cs := by
        simp only [PTreeD.height] at h heq; omega
      rcases exists_split_height_ge hd hgt with ⟨l, c, r, rfl, hc⟩
      rcases ih c (by simp) hc with ⟨C', s, rfl, hs, _, hsh⟩
      refine ⟨.node A l C' r, s, rfl, hs, rfl, hsh⟩

private lemma exists_descendant_chain {T NT : Type} :
    ∀ (k : ℕ) (s : PTreeD T NT), k ≤ s.height → 1 ≤ k →
      ∃ (nts : Fin k → NT) (ctxs : Fin k → PCtxD T NT) (subs : Fin k → PTreeD T NT),
        (∀ i, s = (ctxs i).plug (subs i) ∧ (subs i).rootSym = .nonterminal (nts i) ∧
          (ctxs i).holeNT = nts i ∧ s.rootSym = .nonterminal (ctxs i).rootNT) ∧
        (∀ i j : Fin k, i < j →
          ∃ Cmid : PCtxD T NT, 1 ≤ Cmid.size ∧
            Cmid.rootNT = nts i ∧ Cmid.holeNT = nts j ∧
            subs i = Cmid.plug (subs j)) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro s hs _
    cases s with
    | leaf _ => simp [PTreeD.height] at hs
    | node A cs =>
      cases k with
      | zero =>
        refine ⟨fun _ ↦ A, fun _ ↦ .hole A, fun _ ↦ .node A cs, ?_, ?_⟩
        · intro i; exact ⟨rfl, rfl, rfl, rfl⟩
        · intro i j hij; omega
      | succ k' =>
        have hcs : k' + 1 ≤ PTreeD.height.go cs := by
          simp only [PTreeD.height] at hs; omega
        rcases exists_split_height_ge (by omega) hcs with ⟨l, c, r, rfl, hc⟩
        rcases ih c hc (by omega) with ⟨nts', ctxs', subs', hprops, hchain⟩
        refine ⟨Fin.cons A nts',
          Fin.cons (.hole A) (fun i ↦ .node A l (ctxs' i) r),
          Fin.cons (.node A (l ++ c :: r)) subs', ?_, ?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨rfl, rfl, rfl, rfl⟩
          | succ j =>
            rcases hprops j with ⟨heq, hsub, hhole, _⟩
            refine ⟨?_, hsub, hhole, rfl⟩
            simp only [Fin.cons_succ, PCtxD.plug, ← heq]
        · intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => omega
            | succ j' =>
              rcases hprops j' with ⟨heq, _, hhole, _⟩
              refine ⟨.node A l (ctxs' j') r, by simp [PCtxD.size]; omega, rfl, hhole, ?_⟩
              simp only [Fin.cons_zero, Fin.cons_succ, PCtxD.plug, ← heq]
          | succ i' =>
            cases j using Fin.cases with
            | zero => exact absurd hij (Fin.not_lt_zero _)
            | succ j' =>
              exact hchain i' j' (by simpa using hij)

/-- Context-free pumping lemma for any finite context-free grammar `FinCFG T NT` with `[Fintype NT]`
(requiring no Chomsky normal form or `ε`-elimination, proved via minimum-size parse trees). -/
private lemma cfg_pumping_lemma {T NT : Type} [Finite NT] (G : FinCFG T NT) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ w ∈ G.toCFG.language, p ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        v ++ y ≠ [] ∧
        (v ++ x ++ y).length ≤ p ∧
        ∀ k : ℕ, u ++ wordPow v k ++ x ++ wordPow y k ++ z ∈ G.toCFG.language := by
  have hFT : Fintype NT := Fintype.ofFinite NT
  let b := max 2 (G.rules.sup fun r ↦ r.output.length)
  let N := @Fintype.card NT hFT
  have hb2 : 2 ≤ b := le_max_left _ _
  refine ⟨b ^ (N + 1), Nat.one_le_pow _ _ (by omega), ?_⟩
  intro w hw hlen
  have hw' : w ∈ G.langFrom G.initial := (FinCFG.mem_language_iff_mem_langFrom G w).1 hw
  have hex : ∃ n : ℕ, ∃ t : PTreeD T NT,
      t.size = n ∧ t.Valid G ∧ t.rootSym = .nonterminal G.initial ∧ t.yield = w := by
    rcases (mem_langFrom_iff_exists_ptreeD G G.initial w).1 hw' with ⟨t, hv, hr, hy⟩
    exact ⟨t.size, t, rfl, hv, hr, hy⟩
  classical
  let n₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨t, htsize, htvalid, htroot, htyield⟩
  have htmin : ∀ t' : PTreeD T NT,
      t'.Valid G → t'.rootSym = .nonterminal G.initial → t'.yield = w → t.size ≤ t'.size := by
    intro t' hv' hr' hy'
    rw [htsize]
    exact Nat.find_min' hex ⟨t', rfl, hv', hr', hy'⟩
  have hht : N + 1 ≤ t.height := by
    by_contra hlt
    push Not at hlt
    have hle_b := length_yield_le_pow_height G t htvalid
    rw [htyield] at hle_b
    have hpow : b ^ t.height < b ^ (N + 1) := by
      have : t.height < N + 1 := hlt
      exact Nat.pow_lt_pow_right (by omega) this
    exact absurd (hlen.trans hle_b) (not_le_of_gt hpow)
  rcases exists_subtree_of_height (N + 1) (by omega) t hht with
    ⟨Ctop, s, ht_eq, hs_root, _, hs_height⟩
  rcases exists_descendant_chain (N + 1) s (le_of_eq hs_height.symm) (by omega) with
    ⟨nts, ctxs, subs, hprops, hchain⟩
  have hcard : @Fintype.card NT hFT < Fintype.card (Fin (N + 1)) := by simp [N]
  rcases @Fintype.exists_ne_map_eq_of_card_lt _ _ _ hFT nts hcard with ⟨i₀, j₀, hne, heq⟩
  have hex_ord : ∃ i j : Fin (N + 1), i < j ∧ nts i = nts j := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i₀, j₀, hlt, heq⟩
    · exact ⟨j₀, i₀, hgt, heq.symm⟩
  rcases hex_ord with ⟨i, j, hij, hnt_eq⟩
  rcases hchain i j hij with ⟨Cmid, hCmid_sz, hCmid_r, hCmid_h, hsubi_eq⟩
  rcases hprops i with ⟨hs_eq_i, hsubi_r, hctxi_h, hctxi_r⟩
  rcases hprops j with ⟨_, hsubj_r, _, _⟩
  let Cout := Ctop.comp (ctxs i)
  have hCtop_hole : Ctop.holeNT = (ctxs i).rootNT := by
    rw [hs_root] at hctxi_r
    exact Symbol.nonterminal.inj hctxi_r
  have hCout_hole : Cout.holeNT = nts i := by
    rw [holeNT_comp_dis, hctxi_h]
  have hCout_root : Cout.rootNT = G.initial := by
    have h1 : t.rootSym = .nonterminal Ctop.rootNT := by
      rw [ht_eq]; exact rootSym_plug_dis hs_root
    rw [htroot] at h1
    rw [rootNT_comp_dis hCtop_hole]
    exact (Symbol.nonterminal.inj h1).symm
  have ht_decomp : t = Cout.plug (Cmid.plug (subs j)) := by
    rw [ht_eq, hs_eq_i, hsubi_eq, plug_comp_dis]
  have hCmid_rh : Cmid.rootNT = Cmid.holeNT := by rw [hCmid_r, hCmid_h, hnt_eq]
  have hCmid_plug_root : (Cmid.plug (subs j)).rootSym = .nonterminal Cout.holeNT := by
    rw [rootSym_plug_dis (by rw [hsubj_r, hCmid_h]), hCmid_r, hCout_hole]
  have hv_all : Cout.Valid G ∧ Cmid.Valid G ∧ (subs j).Valid G := by
    rw [ht_decomp] at htvalid
    rcases (valid_plug_iff_dis G hCmid_plug_root).1 htvalid with ⟨hvOut, hvMidIn⟩
    rcases (valid_plug_iff_dis G (by rw [hsubj_r, hCmid_h])).1 hvMidIn with ⟨hvMid, hvIn⟩
    exact ⟨hvOut, hvMid, hvIn⟩
  refine ⟨ctxLeftYield Cout, ctxLeftYield Cmid, (subs j).yield, ctxRightYield Cmid,
    ctxRightYield Cout, ?_, ?_, ?_, ?_⟩
  · rw [← htyield, ht_decomp, yield_plug_dis, yield_plug_dis]
    simp [List.append_assoc]
  · intro hemp
    rcases List.append_eq_nil_iff.1 hemp with ⟨hl, hr⟩
    let t' := Cout.plug (subs j)
    have hsubj_hole : (subs j).rootSym = .nonterminal Cout.holeNT := by
      rw [hsubj_r, hCout_hole, hnt_eq]
    have ht'_valid : t'.Valid G := (valid_plug_iff_dis G hsubj_hole).2 ⟨hv_all.1, hv_all.2.2⟩
    have ht'_root : t'.rootSym = .nonterminal G.initial := by
      rw [rootSym_plug_dis hsubj_hole, hCout_root]
    have ht'_yield : t'.yield = w := by
      rw [← htyield, ht_decomp, yield_plug_dis, yield_plug_dis, yield_plug_dis, hl, hr]
      simp [List.append_assoc]
    have hle := htmin t' ht'_valid ht'_root ht'_yield
    have hsz1 : t.size = Cout.size + (Cmid.size + (subs j).size) := by
      rw [ht_decomp, size_plug_dis, size_plug_dis]
    have hsz2 : t'.size = Cout.size + (subs j).size := size_plug_dis Cout (subs j)
    omega
  · have hsubi_ht : (Cmid.plug (subs j)).height ≤ N + 1 := by
      rw [← hsubi_eq, ← hs_height, hs_eq_i]
      exact tree_height_le_plug_dis (ctxs i) (subs i)
    have hsubi_val : (Cmid.plug (subs j)).Valid G :=
      (valid_plug_iff_dis G (by rw [hsubj_r, hCmid_h])).2 ⟨hv_all.2.1, hv_all.2.2⟩
    have hlen_sub := length_yield_le_pow_height G (Cmid.plug (subs j)) hsubi_val
    rw [yield_plug_dis] at hlen_sub
    exact hlen_sub.trans (Nat.pow_le_pow_right (by omega) hsubi_ht)
  · intro k
    let tk := Cout.plug ((ctxIter Cmid k).plug (subs j))
    have htk_sub_r : ((ctxIter Cmid k).plug (subs j)).rootSym = .nonterminal Cout.holeNT := by
      rw [rootSym_plug_dis (by rw [hsubj_r, ctxIter_holeNT, hCmid_h]),
        ctxIter_rootNT hCmid_rh, hCmid_h, hCout_hole, hnt_eq]
    have htk_valid : tk.Valid G := by
      refine (valid_plug_iff_dis G htk_sub_r).2 ⟨hv_all.1, ?_⟩
      exact (valid_plug_iff_dis G (by rw [hsubj_r, ctxIter_holeNT, hCmid_h])).2
        ⟨ctxIter_valid hCmid_rh hv_all.2.1 k, hv_all.2.2⟩
    have htk_root : tk.rootSym = .nonterminal G.initial := by
      rw [rootSym_plug_dis htk_sub_r, hCout_root]
    have htk_yield : tk.yield =
        ctxLeftYield Cout ++ wordPow (ctxLeftYield Cmid) k ++ (subs j).yield ++
          wordPow (ctxRightYield Cmid) k ++ ctxRightYield Cout := by
      rw [yield_plug_dis, ctxIter_yield]
      simp [List.append_assoc]
    rw [FinCFG.mem_language_iff_mem_langFrom, mem_langFrom_iff_exists_ptreeD]
    exact ⟨tk, htk_valid, htk_root, htk_yield⟩

/-- The classic non-context-free language `{noneⁿ ++ (some false)ⁿ ++ (some true)ⁿ | n ≥ 1}` is
not generated by any finite context-free grammar `FinCFG (Option Bool) NT`. -/
private lemma not_cfg_abc {NT : Type} [Finite NT] (G : FinCFG (Option Bool) NT) :
    ¬ (∀ w : List (Option Bool), w ∈ G.toCFG.language ↔
        ∃ n : ℕ, 1 ≤ n ∧
          w = List.replicate n none ++ List.replicate n (some false) ++
            List.replicate n (some true)) := by
  intro hL
  rcases cfg_pumping_lemma G with ⟨p, hp, hpump⟩
  let w : List (Option Bool) :=
    List.replicate p none ++ List.replicate p (some false) ++ List.replicate p (some true)
  have hw_mem : w ∈ G.toCFG.language := (hL w).2 ⟨p, hp, rfl⟩
  have hw_len : p ≤ w.length := by simp [w]
  rcases hpump w hw_mem hw_len with ⟨u, v, x, y, z, hw_eq, hvy_ne, hvxy_le, hiter⟩
  have hw0 : u ++ x ++ z ∈ G.toCFG.language := by
    simpa [wordPow_zero] using hiter 0
  rcases (hL (u ++ x ++ z)).1 hw0 with ⟨m, hm, hw0_eq⟩
  have hcount : ∀ a : Option Bool, w.count a = (u ++ x ++ z).count a + (v ++ y).count a := by
    intro a
    rw [hw_eq]
    simp only [List.count_append]
    omega
  have hc_none : (v ++ y).count none = p - m := by
    have h1 := hcount none
    have hw_c : w.count none = p := by simp [w, List.count_replicate]
    have hw0_c : (u ++ x ++ z).count none = m := by rw [hw0_eq]; simp [List.count_replicate]
    omega
  have hc_false : (v ++ y).count (some false) = p - m := by
    have h1 := hcount (some false)
    have hw_c : w.count (some false) = p := by simp [w, List.count_replicate]
    have hw0_c : (u ++ x ++ z).count (some false) = m := by rw [hw0_eq]; simp [List.count_replicate]
    omega
  have hc_true : (v ++ y).count (some true) = p - m := by
    have h1 := hcount (some true)
    have hw_c : w.count (some true) = p := by simp [w, List.count_replicate]
    have hw0_c : (u ++ x ++ z).count (some true) = m := by rw [hw0_eq]; simp [List.count_replicate]
    omega
  have hlen_vy : (v ++ y).length =
      (v ++ y).count none + (v ++ y).count (some false) + (v ++ y).count (some true) := by
    have haux : ∀ l : List (Option Bool),
        l.length = l.count none + l.count (some false) + l.count (some true) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        cases a with
        | none => simp [ihl]; omega
        | some b => cases b <;> (simp [ihl]; omega)
    exact haux (v ++ y)
  have hvy_pos : 0 < (v ++ y).length := List.length_pos_of_ne_nil hvy_ne
  have hdiff_pos : 1 ≤ p - m := by omega
  have hnone_mem : none ∈ v ++ x ++ y := by
    have h1 : none ∈ v ++ y := List.count_pos_iff.1 (by omega)
    simp only [List.mem_append] at h1 ⊢
    tauto
  have htrue_mem : some true ∈ v ++ x ++ y := by
    have h1 : some true ∈ v ++ y := List.count_pos_iff.1 (by omega)
    simp only [List.mem_append] at h1 ⊢
    tauto
  rcases List.getElem_of_mem hnone_mem with ⟨i, hi, hget_i⟩
  rcases List.getElem_of_mem htrue_mem with ⟨j, hj, hget_j⟩
  have hw_split : w = u ++ (v ++ x ++ y) ++ z := by
    rw [hw_eq]; simp [List.append_assoc]
  have hwl : w.length = 3 * p := by simp [w]; omega
  have hws : w.length = u.length + (v ++ x ++ y).length + z.length := by
    rw [hw_split]; simp only [List.length_append]
  have hw_i : w[u.length + i]'(by omega) = none := by
    have h1 : (u ++ (v ++ x ++ y) ++ z)[u.length + i]'(by rw [← hw_split]; omega) =
        (v ++ x ++ y)[i]'hi := by
      have hi' : u.length + i < (u ++ (v ++ x ++ y)).length := by
        rw [List.length_append]; omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      simp
    have h2 : w[u.length + i]'(by omega) =
        (u ++ (v ++ x ++ y) ++ z)[u.length + i]'(by rw [← hw_split]; omega) := by
      congr 1
    rw [h2, h1, hget_i]
  have hw_j : w[u.length + j]'(by omega) = some true := by
    have h1 : (u ++ (v ++ x ++ y) ++ z)[u.length + j]'(by rw [← hw_split]; omega) =
        (v ++ x ++ y)[j]'hj := by
      have hj' : u.length + j < (u ++ (v ++ x ++ y)).length := by
        rw [List.length_append]; omega
      rw [List.getElem_append_left hj', List.getElem_append_right (by omega)]
      simp
    have h2 : w[u.length + j]'(by omega) =
        (u ++ (v ++ x ++ y) ++ z)[u.length + j]'(by rw [← hw_split]; omega) := by
      congr 1
    rw [h2, h1, hget_j]
  have hui_lt : u.length + i < p := by
    by_contra hge
    push Not at hge
    have hne : w[u.length + i]'(by omega) ≠ none := by
      by_cases h2 : u.length + i < 2 * p
      · have he : w[u.length + i]'(by omega) = some false := by
          dsimp only [w]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        rw [he]; simp
      · have he : w[u.length + i]'(by omega) = some true := by
          dsimp only [w]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        rw [he]; simp
    exact hne hw_i
  have huj_ge : 2 * p ≤ u.length + j := by
    by_contra hlt
    push Not at hlt
    have hne : w[u.length + j]'(by omega) ≠ some true := by
      by_cases h1 : u.length + j < p
      · have he : w[u.length + j]'(by omega) = none := by
          dsimp only [w]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega)]
          simp
        rw [he]; simp
      · have he : w[u.length + j]'(by omega) = some false := by
          dsimp only [w]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        rw [he]; simp
    exact hne hw_j
  omega

end Pumping

/-! ### The 3-state deterministic counterexample PDA `counterexPDA` -/

/-- A 3-state deterministic empty-store PDA over `Bool` (`false = a`, `true = b`) accepting
`{falseⁿ ++ trueⁿ | n ≥ 1}` with a unique accepting computation making exactly `n` turns:
each `false` pushes two symbols `[2, 1]` and immediately pops `2` (`ε`-move), contributing one
stack turn while growing the `1`-stack by one; each `true` pops one `1` while staying in the
decreasing phase; finally `0` (`Z₀`) is popped by an `ε`-move. -/
def counterexPDA : PDA (Fin 3) Bool (Fin 3) where
  start := 0
  bottom := 0
  transition := fun q a? A ↦
    match q, a?, A with
    | 0, some false, 0 => {(1, [2, 1, 0])}
    | 0, some false, 1 => {(1, [2, 1, 1])}
    | 1, none, 2 => {(0, [])}
    | 0, some true, 1 => {(2, [])}
    | 2, some true, 1 => {(2, [])}
    | 2, none, 0 => {(2, [])}
    | _, _, _ => ∅

/-- `counterexPDA` is deterministic (every state-symbol-stack triple has at most one move, with no
`ε`/input conflicts). -/
theorem counterexPDA_isDeterministic : counterexPDA.IsDeterministic := by
  rw [PDA.isDeterministic_iff]
  refine ⟨fun q a? A ↦ ?_, fun q A a hne ↦ ?_⟩
  · fin_cases q <;> fin_cases A <;> cases a? with
    | none => simp [counterexPDA]
    | some b => cases b <;> simp [counterexPDA]
  · fin_cases q <;> fin_cases A <;> cases a <;> simp [counterexPDA] at hne ⊢

/-- Canonical configuration trace of `counterexPDA` reading `k` copies of `false` starting with
`r` copies of `1` already above `0` on the stack (`r ≥ 1`), followed by `m` copies of `true`. -/
private def cxPhaseA (m : ℕ) : ℕ → ℕ → List (PDA.Config (Fin 3) Bool (Fin 3))
  | 0, _ => []
  | k + 1, r =>
    let restIn := List.replicate k false ++ List.replicate m true
    let stk := List.replicate r 1 ++ [0]
    ⟨0, false :: restIn, stk⟩ ::
    ⟨1, restIn, 2 :: 1 :: stk⟩ ::
    cxPhaseA m k (r + 1)

/-- Canonical configuration trace of `counterexPDA` reading `m` copies of `true` from state `2`
(after the first `true` has already been read), then popping `0`. -/
private def cxPhaseB : ℕ → List (PDA.Config (Fin 3) Bool (Fin 3))
  | 0 => [⟨2, [], [0]⟩, ⟨2, [], []⟩]
  | k + 1 => ⟨2, List.replicate (k + 1) true, List.replicate (k + 1) 1 ++ [0]⟩ :: cxPhaseB k

/-- Complete canonical accepting configuration trace of `counterexPDA` on
`false^(k+1) ++ true^(k+1)`. -/
private def cxRunConfigs (k : ℕ) : List (PDA.Config (Fin 3) Bool (Fin 3)) :=
  ⟨0, List.replicate (k + 1) false ++ List.replicate (k + 1) true, [0]⟩ ::
  ⟨1, List.replicate k false ++ List.replicate (k + 1) true, [2, 1, 0]⟩ ::
  cxPhaseA (k + 1) k 1 ++
  ⟨0, List.replicate (k + 1) true, List.replicate (k + 1) 1 ++ [0]⟩ ::
  cxPhaseB k

private lemma cxPhaseB_spec (k : ℕ) :
    ∃ hne : cxPhaseB k ≠ [],
      (cxPhaseB k).head hne = ⟨2, List.replicate k true, List.replicate k 1 ++ [0]⟩ ∧
      (cxPhaseB k).getLast hne = ⟨2, [], []⟩ ∧
      (cxPhaseB k).IsChain counterexPDA.Step ∧
      phaseCountAux .dec (k + 1) ((cxPhaseB k).tail.map fun c ↦ c.stack.length) = (.dec, 0) := by
  induction k with
  | zero =>
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, ?_, ?_⟩
    · rw [cxPhaseB, List.isChain_cons_cons]
      refine ⟨?_, List.isChain_singleton _⟩
      exact PDA.Step.eps (M := counterexPDA) (input := []) (rest := [])
        (by decide : (2, ([] : List (Fin 3))) ∈ counterexPDA.transition 2 none 0)
    · simp [cxPhaseB, phaseCountAux_cons, phaseCountAux_nil, isTurnStep_dec,
        updatePhase_dec_of_ge (Nat.zero_le 1)]
  | succ k ih =>
    rcases ih with ⟨hne, hhd, hlt, hch, hph⟩
    refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
    · simp [cxPhaseB, List.getLast_cons hne, hlt]
    · rw [cxPhaseB]
      cases hcb : cxPhaseB k with
      | nil => exact absurd hcb hne
      | cons c cs =>
        have hc : c = ⟨2, List.replicate k true, List.replicate k 1 ++ [0]⟩ := by
          simpa [hcb] using hhd
        rw [List.isChain_cons_cons]
        refine ⟨?_, hcb ▸ hch⟩
        rw [hc]
        simpa [List.replicate_succ] using
          (PDA.Step.sym (M := counterexPDA) (input := List.replicate k true)
            (rest := List.replicate k 1 ++ [0])
            (by decide : (2, ([] : List (Fin 3))) ∈ counterexPDA.transition 2 (some true) 1))
    · cases hcb : cxPhaseB k with
      | nil => exact absurd hcb hne
      | cons c cs =>
        have hc : c = ⟨2, List.replicate k true, List.replicate k 1 ++ [0]⟩ := by
          simpa [hcb] using hhd
        have hlen : c.stack.length = k + 1 := by simp [hc]
        simp only [cxPhaseB, List.tail_cons, hcb, List.map_cons, hlen, phaseCountAux_cons]
        have hlt_k : k + 1 < k + 2 := by omega
        have h1 : isTurnStep .dec (k + 2) (k + 1) = false := isTurnStep_dec _ _
        have h2 : updatePhase .dec (k + 2) (k + 1) = .dec := updatePhase_of_gt_dec hlt_k
        rw [h1, h2]
        simpa [hcb] using hph

private lemma cxPhaseA_spec (m : ℕ) :
    ∀ k r, 1 ≤ r →
      ∀ (tail : List (PDA.Config (Fin 3) Bool (Fin 3))) (hne : tail ≠ []),
        tail.head hne = ⟨0, List.replicate m true, List.replicate (r + k) 1 ++ [0]⟩ →
        tail.IsChain counterexPDA.Step →
        ∃ hne' : (cxPhaseA m k r ++ tail) ≠ [],
          (cxPhaseA m k r ++ tail).head hne' =
            ⟨0, List.replicate k false ++ List.replicate m true, List.replicate r 1 ++ [0]⟩ ∧
          (cxPhaseA m k r ++ tail).getLast hne' = tail.getLast hne ∧
          (cxPhaseA m k r ++ tail).IsChain counterexPDA.Step ∧
          (phaseCountAux .dec (r + 1)
              ((cxPhaseA m k r ++ tail).tail.map fun c ↦ c.stack.length)).2 =
            k + (phaseCountAux .dec (r + k + 1) (tail.tail.map fun c ↦ c.stack.length)).2 := by
  intro k
  induction k with
  | zero =>
    intro r _ tail hne hhd hch
    refine ⟨hne, by simpa [cxPhaseA] using hhd, rfl, hch, by simp [cxPhaseA]⟩
  | succ k ih =>
    intro r hr tail hne hhd hch
    have hhd' : tail.head hne =
        ⟨0, List.replicate m true, List.replicate ((r + 1) + k) 1 ++ [0]⟩ := by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hhd
    rcases ih (r + 1) (by omega) tail hne hhd' hch with ⟨hne1, hhd1, hlt1, hch1, hph1⟩
    have hne' : (cxPhaseA m (k + 1) r ++ tail) ≠ [] := by simp [cxPhaseA]
    refine ⟨hne', ?_, ?_, ?_, ?_⟩
    · simp [cxPhaseA, List.replicate_succ]
    · simp only [cxPhaseA, List.cons_append, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_cons hne1, hlt1]
    · simp only [cxPhaseA, List.cons_append]
      cases hrest : cxPhaseA m k (r + 1) ++ tail with
      | nil => exact absurd hrest hne1
      | cons c cs =>
        have hc : c = ⟨0, List.replicate k false ++ List.replicate m true,
            List.replicate (r + 1) 1 ++ [0]⟩ := by
          simpa [hrest] using hhd1
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨?_, ?_, hrest ▸ hch1⟩
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
          simpa [List.replicate_succ] using
            (PDA.Step.sym (M := counterexPDA)
              (input := List.replicate k false ++ List.replicate m true)
              (rest := List.replicate r' 1 ++ [0])
              (by decide : (1, ([2, 1, 1] : List (Fin 3))) ∈
                counterexPDA.transition 0 (some false) 1))
        · rw [hc]
          simpa [List.replicate_succ] using
            (PDA.Step.eps (M := counterexPDA)
              (input := List.replicate k false ++ List.replicate m true)
              (rest := 1 :: (List.replicate r 1 ++ [0]))
              (by decide : (0, ([] : List (Fin 3))) ∈ counterexPDA.transition 1 none 2))
    · cases hrest : cxPhaseA m k (r + 1) ++ tail with
      | nil => exact absurd hrest hne1
      | cons c cs =>
        have hc : c = ⟨0, List.replicate k false ++ List.replicate m true,
            List.replicate (r + 1) 1 ++ [0]⟩ := by
          simpa [hrest] using hhd1
        have hlen_c : c.stack.length = r + 2 := by simp [hc]
        simp only [cxPhaseA, List.cons_append, List.tail_cons, hrest, List.map_cons,
          List.length_cons, List.length_append, List.length_replicate, List.length_nil,
          hlen_c, phaseCountAux_cons]
        have h1 : isTurnStep .dec (r + 1) (r + 1 + 1 + 1) = false := isTurnStep_dec _ _
        have h2 : updatePhase .dec (r + 1) (r + 1 + 1 + 1) = .inc :=
          updatePhase_of_lt .dec (by omega)
        have h3 : isTurnStep .inc (r + 1 + 1 + 1) (r + 2) = true :=
          isTurnStep_inc_of_gt (by omega)
        have h4 : updatePhase .inc (r + 1 + 1 + 1) (r + 2) = .dec :=
          updatePhase_of_gt_inc (by omega)
        rw [h1, h2, h3, h4]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hph1' : (phaseCountAux .dec (r + 2) (cs.map fun c ↦ c.stack.length)).2 =
            k + (phaseCountAux .dec (r + (k + 1) + 1)
              (tail.tail.map fun c ↦ c.stack.length)).2 := by
          simpa [hrest, Nat.add_assoc, Nat.add_comm 1 k] using hph1
        rw [hph1']
        omega

/-- For every `n ≥ 1`, `counterexPDA` has an accepting run on `falseⁿ ++ trueⁿ` making exactly
`n` turns. -/
theorem counterexPDA_accepts_ab (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : counterexPDA.AcceptingRun (List.replicate n false ++ List.replicate n true),
      r.numTurns = n := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  rcases cxPhaseB_spec k with ⟨hneB, hhdB, hltB, hchB, hphB⟩
  let tail := ⟨0, List.replicate (k + 1) true, List.replicate (k + 1) 1 ++ [0]⟩ :: cxPhaseB k
  have htail_ch : tail.IsChain counterexPDA.Step := by
    cases hcb : cxPhaseB k with
    | nil => exact absurd hcb hneB
    | cons c cs =>
      have hc : c = ⟨2, List.replicate k true, List.replicate k 1 ++ [0]⟩ := by
        simpa [hcb] using hhdB
      simp only [tail, hcb, List.isChain_cons_cons]
      refine ⟨?_, hcb ▸ hchB⟩
      rw [hc]
      simpa [List.replicate_succ] using
        (PDA.Step.sym (M := counterexPDA) (input := List.replicate k true)
          (rest := List.replicate k 1 ++ [0])
          (by decide : (2, ([] : List (Fin 3))) ∈ counterexPDA.transition 0 (some true) 1))
  have htail_ph :
      (phaseCountAux .dec (k + 2) (tail.tail.map fun c ↦ c.stack.length)).2 = 0 := by
    cases hcb : cxPhaseB k with
    | nil => exact absurd hcb hneB
    | cons c cs =>
      have hc : c = ⟨2, List.replicate k true, List.replicate k 1 ++ [0]⟩ := by
        simpa [hcb] using hhdB
      have hlen_c : c.stack.length = k + 1 := by simp [hc]
      simp only [tail, List.tail_cons, hcb, List.map_cons, hlen_c, phaseCountAux_cons]
      have h1 : isTurnStep .dec (k + 2) (k + 1) = false := isTurnStep_dec _ _
      have h2 : updatePhase .dec (k + 2) (k + 1) = .dec := updatePhase_of_gt_dec (by omega)
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hphB' : phaseCountAux .dec (k + 1) (cs.map fun c ↦ c.stack.length) = (.dec, 0) := by
        simpa [hcb] using hphB
      rw [hphB']
  have htail_hd : tail.head (List.cons_ne_nil _ _) =
      ⟨0, List.replicate (k + 1) true, List.replicate (1 + k) 1 ++ [0]⟩ := by
    simp [tail, Nat.add_comm]
  rcases cxPhaseA_spec (k + 1) k 1 le_rfl tail (List.cons_ne_nil _ _) htail_hd htail_ch with
    ⟨hneA, hhdA, hltA, hchA, hphA⟩
  have hne_full : cxRunConfigs k ≠ [] := List.cons_ne_nil _ _
  have hhd_full : (cxRunConfigs k).head hne_full =
      counterexPDA.initial (List.replicate (k + 1) false ++ List.replicate (k + 1) true) := rfl
  have hlt_full : (cxRunConfigs k).getLast hne_full = ⟨2, [], []⟩ := by
    change (⟨0, _, [0]⟩ :: ⟨1, _, [2, 1, 0]⟩ :: (cxPhaseA (k + 1) k 1 ++ tail)).getLast _ = _
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hneA, hltA]
    simp [tail, List.getLast_cons hneB, hltB]
  have hch_full : (cxRunConfigs k).IsChain counterexPDA.Step := by
    change (⟨0, _, [0]⟩ :: ⟨1, _, [2, 1, 0]⟩ :: (cxPhaseA (k + 1) k 1 ++ tail)).IsChain _
    cases hrest : cxPhaseA (k + 1) k 1 ++ tail with
    | nil => exact absurd hrest hneA
    | cons c cs =>
      have hc : c = ⟨0, List.replicate k false ++ List.replicate (k + 1) true,
          List.replicate 1 1 ++ [0]⟩ := by
        simpa [hrest] using hhdA
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨?_, ?_, hrest ▸ hchA⟩
      · simpa [List.replicate_succ] using
          (PDA.Step.sym (M := counterexPDA)
            (input := List.replicate k false ++ List.replicate (k + 1) true)
            (rest := [])
            (by decide : (1, ([2, 1, 0] : List (Fin 3))) ∈
              counterexPDA.transition 0 (some false) 0))
      · rw [hc]
        exact PDA.Step.eps (M := counterexPDA)
          (input := List.replicate k false ++ List.replicate (k + 1) true)
          (rest := [1, 0])
          (by decide : (0, ([] : List (Fin 3))) ∈ counterexPDA.transition 1 none 2)
  refine ⟨⟨2, ⟨cxRunConfigs k, hne_full, hhd_full, hlt_full, hch_full⟩⟩, ?_⟩
  rw [PDA.AcceptingRun.numTurns_eq, PDA.Run.numTurns_eq, PDA.Run.heights_eq,
    ← countTurnsPhase_eq_countTurns, countTurnsPhase_eq]
  change (phaseCount ((⟨0, _, [0]⟩ :: ⟨1, _, [2, 1, 0]⟩ :: (cxPhaseA (k + 1) k 1 ++ tail)).map
    fun c ↦ c.stack.length)).2 = k + 1
  cases hrest : cxPhaseA (k + 1) k 1 ++ tail with
  | nil => exact absurd hrest hneA
  | cons c cs =>
    have hc : c = ⟨0, List.replicate k false ++ List.replicate (k + 1) true,
        List.replicate 1 1 ++ [0]⟩ := by
      simpa [hrest] using hhdA
    have hlen_c : c.stack.length = 2 := by simp [hc]
    simp only [List.map_cons, hlen_c, phaseCount_cons, phaseCountAux_cons]
    have h1 : ([0] : List (Fin 3)).length = 1 := rfl
    have h2 : ([2, 1, 0] : List (Fin 3)).length = 3 := rfl
    rw [h1, h2]
    change ((phaseCountAux .dec 2 (cs.map fun c ↦ c.stack.length)).2 + 1) + 0 = k + 1
    have hphA' : (phaseCountAux .dec 2 (cs.map fun c ↦ c.stack.length)).2 =
        k + (phaseCountAux .dec (1 + k + 1) (tail.tail.map fun c ↦ c.stack.length)).2 := by
      simpa [hrest] using hphA
    rw [hphA', show 1 + k + 1 = k + 2 by omega, htail_ph]

/-- Non-vacuity witness: `counterexPDA` accepts `[false, true]` in `1` turn. -/
theorem counterexPDA_nonvacuous :
    ∃ r : counterexPDA.AcceptingRun [false, true], r.numTurns = 1 :=
  counterexPDA_accepts_ab 1 le_rfl

private lemma counterexPDA_phaseB_only :
    ∀ (l : List (PDA.Config (Fin 3) Bool (Fin 3))) (hne : l ≠ [])
      (w : List Bool) (r : ℕ) (q_end : Fin 3),
      l.head hne = ⟨2, w, List.replicate r 1 ++ [0]⟩ →
      l.getLast hne = ⟨q_end, [], []⟩ →
      l.IsChain counterexPDA.Step →
      w = List.replicate r true := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons c₀ rest ih =>
    intro hne w r q_end hhd hlt hch
    simp only [List.head_cons] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlt
      have := congrArg PDA.Config.stack hlt
      simp at this
    | cons c₁ rest' =>
      rw [List.isChain_cons_cons] at hch
      have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
      have hlt1 : (c₁ :: rest').getLast hne1 = ⟨q_end, [], []⟩ := by
        simpa [List.getLast_cons hne1] using hlt
      cases r with
      | zero =>
        simp only [List.replicate_zero, List.nil_append] at hch
        cases hstep : hch.1 with
        | @eps _ q' _ _ _ γ htr =>
          simp only [counterexPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          cases rest' with
          | nil =>
            simp only [List.getLast_singleton] at hlt1
            exact congrArg PDA.Config.input hlt1
          | cons c₂ rest'' =>
            have h2 := hch.2
            rw [List.isChain_cons_cons] at h2
            cases h2.1
        | sym htr => simp [counterexPDA] at htr
      | succ r =>
        simp only [List.replicate_succ, List.cons_append] at hch
        cases hstep : hch.1 with
        | eps htr => simp [counterexPDA] at htr
        | @sym _ q' a w' _ _ γ htr =>
          cases a with
          | false => simp [counterexPDA] at htr
          | true =>
            simp only [counterexPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            have hw' := ih hne1 w' r q_end (by simp) hlt1 hch.2
            simp [hw', List.replicate_succ]

private lemma counterexPDA_phaseA_only :
    ∀ (n : ℕ) (l : List (PDA.Config (Fin 3) Bool (Fin 3))) (hne : l ≠ [])
      (w : List Bool) (r : ℕ) (q_end : Fin 3),
      l.length ≤ n →
      1 ≤ r →
      l.head hne = ⟨0, w, List.replicate r 1 ++ [0]⟩ →
      l.getLast hne = ⟨q_end, [], []⟩ →
      l.IsChain counterexPDA.Step →
      ∃ k : ℕ, w = List.replicate k false ++ List.replicate (r + k) true := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hne w r q_end hlen hr hhd hlt hch
    cases l with
    | nil => exact absurd rfl hne
    | cons c₀ rest =>
      simp only [List.head_cons] at hhd
      subst hhd
      cases rest with
      | nil =>
        simp only [List.getLast_singleton] at hlt
        have := congrArg PDA.Config.stack hlt
        simp at this
      | cons c₁ rest' =>
        rw [List.isChain_cons_cons] at hch
        have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
        have hlt1 : (c₁ :: rest').getLast hne1 = ⟨q_end, [], []⟩ := by
          simpa [List.getLast_cons hne1] using hlt
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
        simp only [List.replicate_succ, List.cons_append] at hch
        cases hstep : hch.1 with
        | eps htr => simp [counterexPDA] at htr
        | @sym _ q' a w' _ _ γ htr =>
          cases a with
          | true =>
            simp only [counterexPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            have hw' := counterexPDA_phaseB_only _ hne1 w' r' q_end (by simp) hlt1 hch.2
            exact ⟨0, by simp [hw', List.replicate_succ]⟩
          | false =>
            simp only [counterexPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            cases rest' with
            | nil =>
              simp only [List.getLast_singleton] at hlt1
              have := congrArg PDA.Config.stack hlt1
              simp at this
            | cons c₂ rest'' =>
              have hch2 := hch.2
              rw [List.isChain_cons_cons] at hch2
              have hne2 : c₂ :: rest'' ≠ [] := List.cons_ne_nil _ _
              have hlt2 : (c₂ :: rest'').getLast hne2 = ⟨q_end, [], []⟩ := by
                simpa [List.getLast_cons hne2] using hlt1
              cases hstep2 : hch2.1 with
              | sym htr2 => simp [counterexPDA] at htr2
              | @eps _ q'' _ _ _ γ₂ htr2 =>
                simp only [counterexPDA, Finset.mem_singleton, Prod.mk.injEq] at htr2
                rcases htr2 with ⟨rfl, rfl⟩
                have hhd2 : (⟨0, w', [] ++ 1 :: 1 :: (List.replicate r' 1 ++ [0])⟩ ::
                    rest'').head hne2 =
                    ⟨0, w', List.replicate (r' + 2) 1 ++ [0]⟩ := by
                  simp [List.replicate_succ]
                have hlen2 : (⟨0, w', [] ++ 1 :: 1 :: (List.replicate r' 1 ++ [0])⟩ ::
                    rest'').length < n := by
                  simp only [List.length_cons] at hlen ⊢; omega
                rcases ih _ hlen2 _ hne2 w' (r' + 2) q_end le_rfl (by omega) hhd2 hlt2
                    hch2.2 with ⟨k, hk⟩
                refine ⟨k + 1, ?_⟩
                rw [hk, List.replicate_succ, List.cons_append,
                  show r' + 2 + k = r' + 1 + (k + 1) by omega]

/-- Every accepting run of `counterexPDA` reads a word `falseⁿ ++ trueⁿ` (`n ≥ 1`) and makes
exactly `n` turns. -/
theorem counterexPDA_acceptingRun_spec (w : List Bool) (r : counterexPDA.AcceptingRun w) :
    ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n false ++ List.replicate n true ∧ r.numTurns = n := by
  have hw_form : ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n false ++ List.replicate n true := by
    have hch := r.run.chain_step
    have hhd := r.run.head_eq
    have hlt := r.run.last_eq
    cases hc : r.run.configs with
    | nil => exact absurd hc r.run.ne_nil
    | cons c₀ rest =>
      have hc0 : c₀ = ⟨0, w, [0]⟩ := by simpa [hc, PDA.initial_eq, counterexPDA] using hhd
      subst hc0
      cases rest with
      | nil =>
        simp [hc] at hlt
      | cons c₁ rest' =>
        rw [hc, List.isChain_cons_cons] at hch
        have hne1 : c₁ :: rest' ≠ [] := List.cons_ne_nil _ _
        have hlt1 : (c₁ :: rest').getLast hne1 = ⟨r.endState, [], []⟩ := by
          simpa [hc, List.getLast_cons hne1] using hlt
        cases hstep : hch.1 with
        | eps htr => simp [counterexPDA] at htr
        | @sym _ q' a w' _ _ γ htr =>
          cases a with
          | true => simp [counterexPDA] at htr
          | false =>
            simp only [counterexPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            cases rest' with
            | nil =>
              simp only [List.getLast_singleton] at hlt1
              have := congrArg PDA.Config.stack hlt1
              simp at this
            | cons c₂ rest'' =>
              have hch2 := hch.2
              rw [List.isChain_cons_cons] at hch2
              have hne2 : c₂ :: rest'' ≠ [] := List.cons_ne_nil _ _
              have hlt2 : (c₂ :: rest'').getLast hne2 = ⟨r.endState, [], []⟩ := by
                simpa [List.getLast_cons hne2] using hlt1
              cases hstep2 : hch2.1 with
              | sym htr2 => simp [counterexPDA] at htr2
              | @eps _ q'' _ _ _ γ₂ htr2 =>
                simp only [counterexPDA, Finset.mem_singleton, Prod.mk.injEq] at htr2
                rcases htr2 with ⟨rfl, rfl⟩
                rcases counterexPDA_phaseA_only _ _ hne2 w' 1 r.endState le_rfl le_rfl (by simp)
                    hlt2 hch2.2 with ⟨k, hk⟩
                refine ⟨k + 1, by omega, ?_⟩
                rw [hk, List.replicate_succ, List.cons_append, Nat.add_comm 1 k]
  rcases hw_form with ⟨n, hn, rfl⟩
  rcases counterexPDA_accepts_ab n hn with ⟨r₀, hr₀⟩
  have heq : r = r₀ :=
    Subsingleton.elim (α := counterexPDA.AcceptingRun _)
      (h := counterexPDA_isDeterministic.subsingleton_acceptingRun _) r r₀
  exact ⟨n, hn, rfl, heq ▸ hr₀⟩

/-! ### Disproof of the literal universal `↔` in `Lemma \ref{lemma:countTurns}` -/

/-- Reindexing a PDA along bijections on states and stack symbols preserves its language. -/
private def reindexPDA {Q₁ Q₂ α Γ₁ Γ₂ : Type*} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (M : PDA Q₁ α Γ₁) : PDA Q₂ α Γ₂ where
  start := eQ M.start
  bottom := eΓ M.bottom
  transition := fun q a? A ↦
    (M.transition (eQ.symm q) a? (eΓ.symm A)).map
      ⟨fun p ↦ (eQ p.1, p.2.map eΓ), fun ⟨q₁, γ₁⟩ ⟨q₂, γ₂⟩ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (eQ.injective h.1) (List.map_injective_iff.2 eΓ.injective h.2)⟩

private lemma reindexPDA_step_iff {Q₁ Q₂ α Γ₁ Γ₂ : Type*} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (M : PDA Q₁ α Γ₁) (c₁ c₂ : PDA.Config Q₁ α Γ₁) :
    (reindexPDA eQ eΓ M).Step
        ⟨eQ c₁.state, c₁.input, c₁.stack.map eΓ⟩
        ⟨eQ c₂.state, c₂.input, c₂.stack.map eΓ⟩ ↔
      M.Step c₁ c₂ := by
  constructor
  · intro h
    cases c₁ with
    | mk q₁ w₁ s₁ =>
      cases c₂ with
      | mk q₂ w₂ s₂ =>
        cases s₁ with
        | nil => cases h
        | cons A s₁' =>
          simp only [List.map_cons] at h
          generalize hs2_eq : s₂.map eΓ = s₂' at h
          cases h with
          | @eps _ _ _ _ _ γ htr =>
            simp only [reindexPDA, Finset.mem_map, Equiv.symm_apply_apply] at htr
            rcases htr with ⟨⟨p, γ₀⟩, hM, hpair⟩
            have hp : eQ p = eQ q₂ := congrArg Prod.fst hpair
            have hγ : γ₀.map eΓ = γ := congrArg Prod.snd hpair
            have hq2 : q₂ = p := eQ.injective hp.symm
            subst hq2 hγ
            have hs2 : s₂ = γ₀ ++ s₁' := by
              have hmap : s₂.map eΓ = (γ₀ ++ s₁').map eΓ := by
                rw [hs2_eq, List.map_append]
              exact List.map_injective_iff.2 eΓ.injective hmap
            subst hs2
            exact PDA.Step.eps hM
          | @sym _ _ a w' _ _ γ htr =>
            simp only [reindexPDA, Finset.mem_map, Equiv.symm_apply_apply] at htr
            rcases htr with ⟨⟨p, γ₀⟩, hM, hpair⟩
            have hp : eQ p = eQ q₂ := congrArg Prod.fst hpair
            have hγ : γ₀.map eΓ = γ := congrArg Prod.snd hpair
            have hq2 : q₂ = p := eQ.injective hp.symm
            subst hq2 hγ
            have hs2 : s₂ = γ₀ ++ s₁' := by
              have hmap : s₂.map eΓ = (γ₀ ++ s₁').map eΓ := by
                rw [hs2_eq, List.map_append]
              exact List.map_injective_iff.2 eΓ.injective hmap
            subst hs2
            exact PDA.Step.sym hM
  · intro h
    cases h with
    | @eps q p w A s γ htr =>
      have htr' : (eQ p, γ.map eΓ) ∈ (reindexPDA eQ eΓ M).transition (eQ q) none (eΓ A) := by
        simp only [reindexPDA, Finset.mem_map, Equiv.symm_apply_apply]
        exact ⟨(p, γ), htr, rfl⟩
      simpa [List.map_append] using PDA.Step.eps (input := w) (rest := s.map eΓ) htr'
    | @sym q p a w A s γ htr =>
      have htr' : (eQ p, γ.map eΓ) ∈ (reindexPDA eQ eΓ M).transition (eQ q) (some a) (eΓ A) := by
        simp only [reindexPDA, Finset.mem_map, Equiv.symm_apply_apply]
        exact ⟨(p, γ), htr, rfl⟩
      simpa [List.map_append] using PDA.Step.sym (input := w) (rest := s.map eΓ) htr'

private lemma reindexPDA_language {Q₁ Q₂ α Γ₁ Γ₂ : Type*} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (M : PDA Q₁ α Γ₁) :
    (reindexPDA eQ eΓ M).language = M.language := by
  ext w
  rw [PDA.mem_language_iff, PDA.mem_language_iff]
  let f : PDA.Config Q₁ α Γ₁ → PDA.Config Q₂ α Γ₂ := fun c ↦ ⟨eQ c.state, c.input, c.stack.map eΓ⟩
  let g : PDA.Config Q₂ α Γ₂ → PDA.Config Q₁ α Γ₁ :=
    fun c ↦ ⟨eQ.symm c.state, c.input, c.stack.map eΓ.symm⟩
  have hfg : ∀ c, f (g c) = c := fun ⟨q, u, s⟩ ↦ by simp [f, g]
  constructor
  · rintro ⟨⟨q_end, ⟨cs, hne, hhd, hlt, hch⟩⟩⟩
    refine ⟨⟨eQ.symm q_end, ⟨cs.map g, by simpa using hne, ?_, ?_, ?_⟩⟩⟩
    · rw [List.head_map, hhd]; simp [g, PDA.initial_eq, reindexPDA]
    · rw [List.getLast_map, hlt]; simp [g]
    · rw [List.isChain_map]
      exact hch.imp fun {c₁ c₂} hstep ↦
        (reindexPDA_step_iff eQ eΓ M (g c₁) (g c₂)).1 (by simpa [f, hfg] using hstep)
  · rintro ⟨⟨q_end, ⟨cs, hne, hhd, hlt, hch⟩⟩⟩
    refine ⟨⟨eQ q_end, ⟨cs.map f, by simpa using hne, ?_, ?_, ?_⟩⟩⟩
    · rw [List.head_map, hhd]; simp [f, PDA.initial_eq, reindexPDA]
    · rw [List.getLast_map, hlt]; simp [f]
    · rw [List.isChain_map]
      exact hch.imp fun {c₁ c₂} hstep ↦ (reindexPDA_step_iff eQ eΓ M c₁ c₂).2 hstep

/-- **Disproof of the literal universal `↔` in `Lemma \ref{lemma:countTurns}`**
(`main.tex:509–511`, `arXiv:2608.24259`): for `counterexPDA`, there is **no** finite-state
empty-store PDA `M₀` over `Option Bool` (where `none` is the marker `a₀`) accepting a string `w`
if and only if `projSigma w` is accepted by a computation of `counterexPDA` making `w.count none`
turns. -/
theorem lemma_countTurns_literal_counterexample {Q' Γ' : Type*}
    [Finite Q'] [Finite Γ'] (M₀ : PDA Q' (Option Bool) Γ') :
    ¬ (∀ w : List (Option Bool),
        w ∈ M₀.language ↔
          ∃ r : counterexPDA.AcceptingRun (projSigma w),
            r.numTurns = w.count none) := by
  intro hM₀
  classical
  have hFQ : Fintype Q' := Fintype.ofFinite Q'
  have hFΓ : Fintype Γ' := Fintype.ofFinite Γ'
  let eQ : Q' ≃ Fin (@Fintype.card Q' hFQ) := @Fintype.equivFin Q' hFQ
  let eΓ : Γ' ≃ Fin (@Fintype.card Γ' hFΓ) := @Fintype.equivFin Γ' hFΓ
  let M₁ : PDA (Fin (@Fintype.card Q' hFQ)) (Option Bool) (Fin (@Fintype.card Γ' hFΓ)) :=
    reindexPDA eQ eΓ M₀
  have hM₁ : ∀ w : List (Option Bool),
      w ∈ M₁.language ↔
        ∃ r : counterexPDA.AcceptingRun (projSigma w), r.numTurns = w.count none := by
    intro w
    rw [reindexPDA_language]
    exact hM₀ w
  let as : List (Option Bool) := [none, some false, some true]
  let G := FinCFG.interDFA M₁.pdaToCFG (letterBoundedDFA as)
  apply not_cfg_abc G
  intro w
  rw [FinCFG.mem_interDFA_language, PDA.pdaToCFG_language, hM₁, mem_letterBoundedDFA_accepts]
  constructor
  · rintro ⟨⟨r, hr_turns⟩, hw_lb⟩
    rcases (mem_letterBoundedLang_iff as w).1 hw_lb with ⟨e, rfl⟩
    have hlw : letterWord as e =
        List.replicate (e 0) none ++ List.replicate (e 1) (some false) ++
          List.replicate (e 2) (some true) := by
      simp [as, letterWord_cons, letterWord_nil, List.append_assoc]
    have hproj : projSigma (letterWord as e) =
        List.replicate (e 1) false ++ List.replicate (e 2) true := by
      rw [hlw]
      simp
    have hcnt : (letterWord as e).count none = e 0 := by
      rw [hlw]
      simp [List.count_replicate]
    rcases counterexPDA_acceptingRun_spec _ r with ⟨n, hn, hrep, hturns⟩
    rw [hproj] at hrep
    rw [hcnt] at hr_turns
    have he1 : e 1 = n := by
      have hcf := congrArg (List.count false) hrep
      simpa [List.count_replicate] using hcf
    have he2 : e 2 = n := by
      have hct := congrArg (List.count true) hrep
      simpa [List.count_replicate] using hct
    have he0 : e 0 = n := by omega
    exact ⟨n, hn, by rw [hlw, he0, he1, he2]⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨?_, ?_⟩
    · have hproj : projSigma (List.replicate n none ++ List.replicate n (some false) ++
          List.replicate n (some true)) =
          List.replicate n false ++ List.replicate n true := by
        simp
      have hcnt : (List.replicate n none ++ List.replicate n (some false) ++
          List.replicate n (some true)).count none = n := by
        simp [List.count_replicate]
      rw [hproj, hcnt]
      exact counterexPDA_accepts_ab n hn
    · rw [mem_letterBoundedLang_iff]
      refine ⟨fun _ ↦ n, ?_⟩
      simp [as, letterWord_cons, letterWord_nil, List.append_assoc]

end Papers.arxiv_2608_24259
