module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Glover, Jan Hoffmann, "LFPL:
   Revisited and Mechanized", arXiv:2605.12893, https://arxiv.org/abs/2605.12893. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12893.Examples
import Mathlib.Tactic

/-!
# LFPL⁺: Extended Syntax, Typing, Denotational Semantics, and Embedding (Section 4)

This module formalizes the extended language `LFPLPlus` (`LFPL⁺`) from Section 4
(`sec:soundness`, Figures 4–5) of Glover and Hoffmann, *"LFPL: Revisited and Mechanized"*
(`arXiv:2605.12893`), under standard Lean axioms:

* Binary tree carrier `BinTree` and structural tree iterator `treeIter`.
* Extended types `LFPLPlus.Ty` adding lazy products `A × B`, unbounded stacks `S(A)`, and
  diamond-controlled binary trees `T(A)`.
* Extended de Bruijn terms `LFPLPlus.Term`, syntax-directed affine typing `LFPLPlus.Typing`
  (`Subsingleton`) and `LFPLPlus.HasType`, and denotational semantics `LFPLPlus.tpSem`,
  `LFPLPlus.ctxSem`, `LFPLPlus.termSem`.
* Syntactic, typing, and denotational embedding of minimal `LFPL` into `LFPL⁺`
  (`ofLFPLTy`, `ofLFPLTerm`, `ofLFPLTyping`, `ofLFPLHasType`, `ofLFPLTpEquiv`,
  `ofLFPLTyping_sem_eq`).
-/

public section

namespace Papers.arxiv_2605_12893

/-- Node-labeled binary tree carrier used for the denotational semantics of `T(A)`
(`sections/soundness.tex:15-16`). -/
inductive BinTree (α : Type*) : Type _
  | leaf : BinTree α
  | node : α → BinTree α → BinTree α → BinTree α
  deriving DecidableEq, Repr

/-- Structural binary-tree recursion `treeIter` for `T(A)`. -/
@[expose] def treeIter {α β : Type*} : BinTree α → β → (α → β → β → β) → β
  | .leaf, b, _ => b
  | .node x l r, b, f => f x (treeIter l b f) (treeIter r b f)

@[simp]
theorem treeIter_leaf {α β : Type*} (b : β) (f : α → β → β → β) :
    treeIter (.leaf : BinTree α) b f = b := rfl

@[simp]
theorem treeIter_node {α β : Type*} (x : α) (l r : BinTree α) (b : β) (f : α → β → β → β) :
    treeIter (.node x l r) b f = f x (treeIter l b f) (treeIter r b f) := rfl

namespace LFPLPlus

/-- Syntax of `LFPL⁺` types (`figures/syntax-tp-tm.tex` + `figures/ext-syntax-tp-tm.tex`). -/
inductive Ty : Type
  | diam : Ty
  | unit : Ty
  | sum : Ty → Ty → Ty
  | tensor : Ty → Ty → Ty
  | arrow : Ty → Ty → Ty
  | list : Ty → Ty
  /-- Lazy (additive) product `A × B`. -/
  | prod : Ty → Ty → Ty
  /-- Unbounded stack `S(A)` supporting case-analysis `pop` without recursion. -/
  | stack : Ty → Ty
  /-- Diamond-controlled binary tree `T(A)` supporting structural recursion. -/
  | tree : Ty → Ty
  deriving DecidableEq, Repr

/-- Typing contexts in `LFPL⁺`. -/
abbrev Ctx : Type := List Ty

/-- Diamond-free judgement `A ⋄-free` on `LFPL⁺` types (`sections/lfpl.tex:183-189`). -/
inductive DiamFree : Ty → Prop
  | unit : DiamFree .unit
  | sum {A B : Ty} : DiamFree A → DiamFree B → DiamFree (.sum A B)
  | tensor {A B : Ty} : DiamFree A → DiamFree B → DiamFree (.tensor A B)

/-- Embedding of minimal `LFPL` types into `LFPL⁺`. -/
@[reducible, expose] def ofLFPLTy : LFPL.Ty → Ty
  | .diam => .diam
  | .unit => .unit
  | .sum A B => .sum (ofLFPLTy A) (ofLFPLTy B)
  | .tensor A B => .tensor (ofLFPLTy A) (ofLFPLTy B)
  | .arrow A B => .arrow (ofLFPLTy A) (ofLFPLTy B)
  | .list A => .list (ofLFPLTy A)

theorem ofLFPLTy_diamFree {A : LFPL.Ty} (h : LFPL.DiamFree A) : DiamFree (ofLFPLTy A) := by
  induction h with
  | unit => exact .unit
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂

/-- Set-theoretic denotation `⟦A⟧` of an `LFPL⁺` type (`sections/soundness.tex:15-17`). -/
@[reducible, expose] def tpSem : Ty → Type
  | .diam => Unit
  | .unit => Unit
  | .sum A B => tpSem A ⊕ tpSem B
  | .tensor A B => tpSem A × tpSem B
  | .arrow A B => tpSem A → tpSem B
  | .list A => List (tpSem A)
  | .prod A B => tpSem A × tpSem B
  | .stack A => List (tpSem A)
  | .tree A => BinTree (tpSem A)

/-- Canonical bijection between `LFPL.tpSem A` and `LFPLPlus.tpSem (ofLFPLTy A)`. -/
def ofLFPLTpEquiv : ∀ (A : LFPL.Ty), LFPL.tpSem A ≃ tpSem (ofLFPLTy A)
  | .diam => Equiv.refl Unit
  | .unit => Equiv.refl Unit
  | .sum A B => Equiv.sumCongr (ofLFPLTpEquiv A) (ofLFPLTpEquiv B)
  | .tensor A B => Equiv.prodCongr (ofLFPLTpEquiv A) (ofLFPLTpEquiv B)
  | .arrow A B => Equiv.arrowCongr (ofLFPLTpEquiv A) (ofLFPLTpEquiv B)
  | .list A =>
      let e := ofLFPLTpEquiv A
      { toFun := List.map e
        invFun := List.map e.symm
        left_inv := fun xs => by simp
        right_inv := fun ys => by simp }

/-- Semantic environments `ρ ∈ ⟦Γ⟧` for `LFPL⁺`. -/
@[reducible, expose] def ctxSem : Ctx → Type
  | [] => Unit
  | A :: Γ => tpSem A × ctxSem Γ

/-- Canonical map from `LFPL.ctxSem Γ` to `LFPLPlus.ctxSem (Γ.map ofLFPLTy)`. -/
@[expose] def ofLFPLCtxMap : ∀ (Γ : LFPL.Ctx), LFPL.ctxSem Γ → ctxSem (Γ.map ofLFPLTy)
  | [], () => ()
  | A :: Γ, (v, ρ) => (ofLFPLTpEquiv A v, ofLFPLCtxMap Γ ρ)

@[simp]
theorem ofLFPLCtxMap_nil (u : LFPL.ctxSem []) :
    ofLFPLCtxMap [] u = () := by
  rfl

@[simp]
theorem ofLFPLCtxMap_cons (A : LFPL.Ty) (Γ : LFPL.Ctx) (v : LFPL.tpSem A)
    (ρ : LFPL.ctxSem Γ) :
    ofLFPLCtxMap (A :: Γ) (v, ρ) = (ofLFPLTpEquiv A v, ofLFPLCtxMap Γ ρ) := by
  rfl

/-- Variable lookup in `ctxSem Γ`. -/
@[expose] def ctxSemGet : ∀ {Γ : Ctx} {i : ℕ} {A : Ty}, ctxSem Γ → Γ[i]? = some A → tpSem A
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ p.1
  | _ :: _, i + 1, _, p, h => by
    simp only [List.getElem?_cons_succ] at h
    exact ctxSemGet p.2 h

@[simp]
theorem ctxSemGet_zero {A : Ty} {Γ : Ctx} (v : tpSem A) (ρ : ctxSem Γ)
    (h : (A :: Γ)[0]? = some A) :
    ctxSemGet (Γ := A :: Γ) (i := 0) (v, ρ) h = v := rfl

/-- Binary split of `ctxSem Γ` along `SplitBy`. -/
def ctxSemSplit : ∀ {ds : List Bool} {Γ Γ₁ Γ₂ : Ctx},
    SplitBy ds Γ Γ₁ Γ₂ → ctxSem Γ → ctxSem Γ₁ × ctxSem Γ₂
  | [], [], [], [], _, () => ((), ())
  | [], _ :: _, _, _, h, _ => nomatch h
  | [], [], _ :: _, _, h, _ => nomatch h
  | [], [], [], _ :: _, h, _ => nomatch h
  | _ :: _, [], _, _, h, _ => nomatch h
  | false :: _, _ :: _, [], _, h, _ => nomatch h
  | false :: _, _ :: _, _ :: _, _, h, ρ =>
      let hInv := h.keepLeft_inv
      let q := ctxSemSplit hInv.2 ρ.2
      ((hInv.1 ▸ ρ.1, q.1), q.2)
  | true :: _, _ :: _, _, [], h, _ => nomatch h
  | true :: _, _ :: _, _, _ :: _, h, ρ =>
      let hInv := h.keepRight_inv
      let q := ctxSemSplit hInv.2 ρ.2
      (q.1, (hInv.1 ▸ ρ.1, q.2))

@[simp]
theorem ctxSemSplit_keepLeft {ds : List Bool} {A : Ty} {Γ Γ₁ Γ₂ : Ctx}
    (h : SplitBy ds Γ Γ₁ Γ₂) (p : ctxSem (A :: Γ)) :
    ctxSemSplit (.keepLeft h) p = ((p.1, (ctxSemSplit h p.2).1), (ctxSemSplit h p.2).2) := by
  rfl

@[simp]
theorem ctxSemSplit_keepRight {ds : List Bool} {A : Ty} {Γ Γ₁ Γ₂ : Ctx}
    (h : SplitBy ds Γ Γ₁ Γ₂) (p : ctxSem (A :: Γ)) :
    ctxSemSplit (.keepRight h) p = ((ctxSemSplit h p.2).1, (p.1, (ctxSemSplit h p.2).2)) := by
  rfl

/-- Ternary split of `ctxSem Γ` along `Split3By`. -/
def ctxSemSplit3 {m : Split3Mask} {Γ Γ₁ Γ₂ Γ₃ : Ctx}
    (h : Split3By m Γ Γ₁ Γ₂ Γ₃) (ρ : ctxSem Γ) : ctxSem Γ₁ × ctxSem Γ₂ × ctxSem Γ₃ :=
  let Γ₂₃ := maskRightList m.outer Γ
  have h₁ : SplitBy m.outer Γ Γ₁ Γ₂₃ := by
    rcases h with ⟨w, hw₁, _⟩
    have hw : w = Γ₂₃ := hw₁.right_eq_maskRightList
    exact hw ▸ hw₁
  have h₂ : SplitBy m.inner Γ₂₃ Γ₂ Γ₃ := by
    rcases h with ⟨w, hw₁, hw₂⟩
    have hw : w = Γ₂₃ := hw₁.right_eq_maskRightList
    exact hw ▸ hw₂
  let p₁ := ctxSemSplit h₁ ρ
  let p₂ := ctxSemSplit h₂ p₁.2
  (p₁.1, p₂.1, p₂.2)

theorem ctxSemSplit3_eq {m : Split3Mask} {Γ Γ₁ Γ₂ Γ₃ Γ₂₃ : Ctx}
    (h₁ : SplitBy m.outer Γ Γ₁ Γ₂₃) (h₂ : SplitBy m.inner Γ₂₃ Γ₂ Γ₃) (ρ : ctxSem Γ) :
    ctxSemSplit3 ⟨Γ₂₃, h₁, h₂⟩ ρ =
      let p₁ := ctxSemSplit h₁ ρ
      let p₂ := ctxSemSplit h₂ p₁.2
      (p₁.1, p₂.1, p₂.2) := by
  unfold ctxSemSplit3
  have hEq : Γ₂₃ = maskRightList m.outer Γ := h₁.right_eq_maskRightList
  subst hEq
  rfl

/-- Quaternary split of `ctxSem Γ` along `Split4By`. -/
def ctxSemSplit4 {m : Split4Mask} {Γ Γ₁ Γ₂ Γ₃ Γ₄ : Ctx}
    (h : Split4By m Γ Γ₁ Γ₂ Γ₃ Γ₄) (ρ : ctxSem Γ) :
    ctxSem Γ₁ × ctxSem Γ₂ × ctxSem Γ₃ × ctxSem Γ₄ :=
  let Γ₂₃₄ := maskRightList m.m1 Γ
  have h₁ : SplitBy m.m1 Γ Γ₁ Γ₂₃₄ := by
    rcases h with ⟨w, hw₁, _⟩
    have hw : w = Γ₂₃₄ := hw₁.right_eq_maskRightList
    exact hw ▸ hw₁
  have h₂ : Split3By m.m234 Γ₂₃₄ Γ₂ Γ₃ Γ₄ := by
    rcases h with ⟨w, hw₁, hw₂⟩
    have hw : w = Γ₂₃₄ := hw₁.right_eq_maskRightList
    exact hw ▸ hw₂
  let p₁ := ctxSemSplit h₁ ρ
  let p₂ := ctxSemSplit3 h₂ p₁.2
  (p₁.1, p₂.1, p₂.2.1, p₂.2.2)

theorem ctxSemSplit4_eq {m : Split4Mask} {Γ Γ₁ Γ₂ Γ₃ Γ₄ Γ₂₃₄ : Ctx}
    (h₁ : SplitBy m.m1 Γ Γ₁ Γ₂₃₄) (h₂ : Split3By m.m234 Γ₂₃₄ Γ₂ Γ₃ Γ₄) (ρ : ctxSem Γ) :
    ctxSemSplit4 ⟨Γ₂₃₄, h₁, h₂⟩ ρ =
      let p₁ := ctxSemSplit h₁ ρ
      let p₂ := ctxSemSplit3 h₂ p₁.2
      (p₁.1, p₂.1, p₂.2.1, p₂.2.2) := by
  unfold ctxSemSplit4
  have hEq : Γ₂₃₄ = maskRightList m.m1 Γ := h₁.right_eq_maskRightList
  subst hEq
  rfl

/-- Term syntax of `LFPL⁺` (`figures/syntax-tp-tm.tex` + `figures/ext-syntax-tp-tm.tex`). -/
inductive Term : Type
  | var : ℕ → Term
  | null : Term
  | inj1 : Ty → Term → Term
  | inj2 : Ty → Term → Term
  | case : List Bool → Term → Term → Term → Term
  | pair : List Bool → Term → Term → Term
  | letp : List Bool → Term → Term → Term
  | lam : Ty → Term → Term
  | app : List Bool → Term → Term → Term
  | nil : Ty → Term
  | cons : Split3Mask → Term → Term → Term → Term
  | lrec : List Bool → Term → Term → Term → Term
  /-- Lazy product introduction `(M₁, M₂)`. -/
  | record : Term → Term → Term
  /-- First lazy projection `M · 1`. -/
  | proj1 : Term → Term
  /-- Second lazy projection `M · 2`. -/
  | proj2 : Term → Term
  /-- Empty unbounded stack `empty : S(A)`. -/
  | empty : Ty → Term
  /-- Unbounded stack push `push(M_h; M_t)` (requires zero diamonds). -/
  | push : List Bool → Term → Term → Term
  /-- Unbounded stack case-analysis `pop M {N₁ | x_h. x_t. N₂}` (`var 0 = x_h`, `var 1 = x_t`). -/
  | pop : List Bool → Term → Term → Term → Term
  /-- Empty binary tree leaf `leaf : T(A)`. -/
  | leaf : Ty → Term
  /-- Diamond-paying binary tree node `node(M_d; M_x; M_l; M_r)`. -/
  | node : Split4Mask → Term → Term → Term → Term → Term
  /-- Binary tree structural recursor `trec M {N₁ | x_d. x. x_l. x_r. N₂}`
  (`N₁` typed in `[]`; `N₂` typed in `[⋄, A, B, B]`). -/
  | trec : Term → Term → Term → Term
  deriving DecidableEq, Repr

/-- Embedding of minimal `LFPL` terms into `LFPL⁺`. -/
@[expose] def ofLFPLTerm : LFPL.Term → Term
  | .var i => .var i
  | .null => .null
  | .inj1 A₂ M => .inj1 (ofLFPLTy A₂) (ofLFPLTerm M)
  | .inj2 A₁ M => .inj2 (ofLFPLTy A₁) (ofLFPLTerm M)
  | .case sp M N₁ N₂ => .case sp (ofLFPLTerm M) (ofLFPLTerm N₁) (ofLFPLTerm N₂)
  | .pair sp M₁ M₂ => .pair sp (ofLFPLTerm M₁) (ofLFPLTerm M₂)
  | .letp sp M N => .letp sp (ofLFPLTerm M) (ofLFPLTerm N)
  | .lam A M => .lam (ofLFPLTy A) (ofLFPLTerm M)
  | .app sp M N => .app sp (ofLFPLTerm M) (ofLFPLTerm N)
  | .nil A => .nil (ofLFPLTy A)
  | .cons sp Md Mh Mt => .cons sp (ofLFPLTerm Md) (ofLFPLTerm Mh) (ofLFPLTerm Mt)
  | .lrec sp M N₁ N₂ => .lrec sp (ofLFPLTerm M) (ofLFPLTerm N₁) (ofLFPLTerm N₂)

@[simp]
theorem ofLFPLTerm_var (i : ℕ) : ofLFPLTerm (.var i) = .var i := rfl

@[simp]
theorem ofLFPLTerm_lam (A : LFPL.Ty) (M : LFPL.Term) :
    ofLFPLTerm (.lam A M) = .lam (ofLFPLTy A) (ofLFPLTerm M) := rfl

@[simp]
theorem ofLFPLTerm_app (sp : List Bool) (M N : LFPL.Term) :
    ofLFPLTerm (.app sp M N) = .app sp (ofLFPLTerm M) (ofLFPLTerm N) := rfl

@[simp]
theorem ofLFPLTerm_nil (A : LFPL.Ty) : ofLFPLTerm (.nil A) = .nil (ofLFPLTy A) := rfl

@[simp]
theorem ofLFPLTerm_cons (sp : Split3Mask) (Md Mh Mt : LFPL.Term) :
    ofLFPLTerm (.cons sp Md Mh Mt) =
      .cons sp (ofLFPLTerm Md) (ofLFPLTerm Mh) (ofLFPLTerm Mt) := rfl

@[simp]
theorem ofLFPLTerm_lrec (sp : List Bool) (M N₁ N₂ : LFPL.Term) :
    ofLFPLTerm (.lrec sp M N₁ N₂) =
      .lrec sp (ofLFPLTerm M) (ofLFPLTerm N₁) (ofLFPLTerm N₂) := rfl

/-- Syntax-directed typing derivation `Typing Γ M A` for `LFPL⁺`
(`figures/jmt-ty.tex` + `figures/ext-jmt-ty.tex`). -/
inductive Typing : Ctx → Term → Ty → Type
  | var {Γ : Ctx} {i : ℕ} {A : Ty} :
      Γ[i]? = some A → Typing Γ (.var i) A
  | unitI {Γ : Ctx} :
      Typing Γ .null .unit
  | arrowI {Γ : Ctx} {A B : Ty} {M : Term} :
      Typing (A :: Γ) M B → Typing Γ (.lam A M) (.arrow A B)
  | arrowE {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {A B : Ty} {M N : Term} :
      SplitBy sp Γ Γ₁ Γ₂ → Typing Γ₁ M (.arrow A B) → Typing Γ₂ N A →
        Typing Γ (.app sp M N) B
  | sumI1 {Γ : Ctx} {A₁ : Ty} (A₂ : Ty) {M : Term} :
      Typing Γ M A₁ → Typing Γ (.inj1 A₂ M) (.sum A₁ A₂)
  | sumI2 {Γ : Ctx} (A₁ : Ty) {A₂ : Ty} {M : Term} :
      Typing Γ M A₂ → Typing Γ (.inj2 A₁ M) (.sum A₁ A₂)
  | sumE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A₁ A₂ B : Ty} {M N₁ N₂ : Term} :
      SplitBy sp Γ Γ_M Γ' → Typing Γ_M M (.sum A₁ A₂) →
        Typing (A₁ :: Γ') N₁ B → Typing (A₂ :: Γ') N₂ B →
          Typing Γ (.case sp M N₁ N₂) B
  | tensorI {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {A₁ A₂ : Ty} {M₁ M₂ : Term} :
      SplitBy sp Γ Γ₁ Γ₂ → Typing Γ₁ M₁ A₁ → Typing Γ₂ M₂ A₂ →
        Typing Γ (.pair sp M₁ M₂) (.tensor A₁ A₂)
  | tensorE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A₁ A₂ B : Ty} {M N : Term} :
      SplitBy sp Γ Γ_M Γ' → Typing Γ_M M (.tensor A₁ A₂) →
        Typing (A₁ :: A₂ :: Γ') N B →
          Typing Γ (.letp sp M N) B
  | listI1 {Γ : Ctx} (A : Ty) :
      Typing Γ (.nil A) (.list A)
  | listI2 {sp : Split3Mask} {Γ Γ_d Γ_h Γ_t : Ctx} {A : Ty} {Md Mh Mt : Term} :
      Split3By sp Γ Γ_d Γ_h Γ_t → Typing Γ_d Md .diam → Typing Γ_h Mh A →
        Typing Γ_t Mt (.list A) → Typing Γ (.cons sp Md Mh Mt) (.list A)
  | listE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A B : Ty} {M N₁ N₂ : Term} :
      SplitBy sp Γ Γ_M Γ' → Typing Γ_M M (.list A) → Typing Γ' N₁ B →
        Typing [.diam, A, B] N₂ B → Typing Γ (.lrec sp M N₁ N₂) B
  | prodI {Γ : Ctx} {A₁ A₂ : Ty} {M₁ M₂ : Term} :
      Typing Γ M₁ A₁ → Typing Γ M₂ A₂ → Typing Γ (.record M₁ M₂) (.prod A₁ A₂)
  | prodE1 {Γ : Ctx} {A₁ A₂ : Ty} {M : Term} :
      Typing Γ M (.prod A₁ A₂) → Typing Γ (.proj1 M) A₁
  | prodE2 {Γ : Ctx} {A₁ A₂ : Ty} {M : Term} :
      Typing Γ M (.prod A₁ A₂) → Typing Γ (.proj2 M) A₂
  | stackI1 {Γ : Ctx} (A : Ty) :
      Typing Γ (.empty A) (.stack A)
  | stackI2 {sp : List Bool} {Γ Γ_h Γ_t : Ctx} {A : Ty} {Mh Mt : Term} :
      SplitBy sp Γ Γ_h Γ_t → Typing Γ_h Mh A → Typing Γ_t Mt (.stack A) →
        Typing Γ (.push sp Mh Mt) (.stack A)
  | stackE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A B : Ty} {M N₁ N₂ : Term} :
      SplitBy sp Γ Γ_M Γ' → Typing Γ_M M (.stack A) → Typing Γ' N₁ B →
        Typing (A :: .stack A :: Γ') N₂ B → Typing Γ (.pop sp M N₁ N₂) B
  | treeI1 {Γ : Ctx} (A : Ty) :
      Typing Γ (.leaf A) (.tree A)
  | treeI2 {sp : Split4Mask} {Γ Γ_d Γ_x Γ_l Γ_r : Ctx} {A : Ty} {Md Mx Ml Mr : Term} :
      Split4By sp Γ Γ_d Γ_x Γ_l Γ_r → Typing Γ_d Md .diam → Typing Γ_x Mx A →
        Typing Γ_l Ml (.tree A) → Typing Γ_r Mr (.tree A) →
          Typing Γ (.node sp Md Mx Ml Mr) (.tree A)
  | treeE {Γ : Ctx} {A B : Ty} {M N₁ N₂ : Term} :
      Typing Γ M (.tree A) → Typing [] N₁ B → Typing [.diam, A, B, B] N₂ B →
        Typing Γ (.trec M N₁ N₂) B

/-- Unique typing and proof irrelevance (`Subsingleton`) for `LFPL⁺` typing derivations. -/
theorem Typing.unique_and_eq {Γ : Ctx} {M : Term} {A₁ A₂ : Ty}
    (d₁ : Typing Γ M A₁) (d₂ : Typing Γ M A₂) : A₁ = A₂ ∧ HEq d₁ d₂ := by
  induction d₁ generalizing A₂ with
  | @var _ _ B₁ h₁ =>
    cases d₂ with
    | var h₂ =>
      have hB : B₁ = A₂ := Option.some.inj (h₁.symm.trans h₂)
      subst hB; exact ⟨rfl, HEq.rfl⟩
  | unitI => cases d₂; exact ⟨rfl, HEq.rfl⟩
  | arrowI dM₁ ih =>
    cases d₂ with
    | arrowI dM₂ =>
      obtain ⟨rfl, hM⟩ := ih dM₂; cases eq_of_heq hM; exact ⟨rfl, HEq.rfl⟩
  | arrowE hsp₁ dM₁ dN₁ ihM ihN =>
    cases d₂ with
    | arrowE hsp₂ dM₂ dN₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hArr, hM⟩ := ihM dM₂
      injection hArr with hDom hCod; subst hDom hCod
      obtain ⟨_, hN⟩ := ihN dN₂
      cases eq_of_heq hM; cases eq_of_heq hN; exact ⟨rfl, HEq.rfl⟩
  | sumI1 _ dM₁ ih =>
    cases d₂ with
    | sumI1 _ dM₂ =>
      obtain ⟨rfl, hM⟩ := ih dM₂; cases eq_of_heq hM; exact ⟨rfl, HEq.rfl⟩
  | sumI2 _ dM₁ ih =>
    cases d₂ with
    | sumI2 _ dM₂ =>
      obtain ⟨rfl, hM⟩ := ih dM₂; cases eq_of_heq hM; exact ⟨rfl, HEq.rfl⟩
  | sumE hsp₁ dM₁ dN₁₁ dN₂₁ ihM ihN₁ ihN₂ =>
    cases d₂ with
    | sumE hsp₂ dM₂ dN₁₂ dN₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hSum, hM⟩ := ihM dM₂
      injection hSum with hL hR; subst hL hR
      obtain ⟨rfl, hN₁⟩ := ihN₁ dN₁₂; obtain ⟨_, hN₂⟩ := ihN₂ dN₂₂
      cases eq_of_heq hM; cases eq_of_heq hN₁; cases eq_of_heq hN₂; exact ⟨rfl, HEq.rfl⟩
  | tensorI hsp₁ dM₁₁ dM₂₁ ih₁ ih₂ =>
    cases d₂ with
    | tensorI hsp₂ dM₁₂ dM₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, h₁⟩ := ih₁ dM₁₂; obtain ⟨rfl, h₂⟩ := ih₂ dM₂₂
      cases eq_of_heq h₁; cases eq_of_heq h₂; exact ⟨rfl, HEq.rfl⟩
  | tensorE hsp₁ dM₁ dN₁ ihM ihN =>
    cases d₂ with
    | tensorE hsp₂ dM₂ dN₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hTens, hM⟩ := ihM dM₂
      injection hTens with hL hR; subst hL hR
      obtain ⟨rfl, hN⟩ := ihN dN₂
      cases eq_of_heq hM; cases eq_of_heq hN; exact ⟨rfl, HEq.rfl⟩
  | listI1 _ => cases d₂; exact ⟨rfl, HEq.rfl⟩
  | listI2 hsp₁ dD₁ dH₁ dT₁ ihD ihH ihT =>
    cases d₂ with
    | listI2 hsp₂ dD₂ dH₂ dT₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := Split3By.unique hsp₁ hsp₂
      obtain ⟨_, hD⟩ := ihD dD₂; obtain ⟨rfl, hH⟩ := ihH dH₂; obtain ⟨_, hT⟩ := ihT dT₂
      cases eq_of_heq hD; cases eq_of_heq hH; cases eq_of_heq hT; exact ⟨rfl, HEq.rfl⟩
  | listE hsp₁ dM₁ dN₁₁ dN₂₁ ihM ihN₁ ihN₂ =>
    cases d₂ with
    | listE hsp₂ dM₂ dN₁₂ dN₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hList, hM⟩ := ihM dM₂
      injection hList with hElem; subst hElem
      obtain ⟨rfl, hN₁⟩ := ihN₁ dN₁₂; obtain ⟨_, hN₂⟩ := ihN₂ dN₂₂
      cases eq_of_heq hM; cases eq_of_heq hN₁; cases eq_of_heq hN₂; exact ⟨rfl, HEq.rfl⟩
  | prodI dM₁₁ dM₂₁ ih₁ ih₂ =>
    cases d₂ with
    | prodI dM₁₂ dM₂₂ =>
      obtain ⟨rfl, h₁⟩ := ih₁ dM₁₂; obtain ⟨rfl, h₂⟩ := ih₂ dM₂₂
      cases eq_of_heq h₁; cases eq_of_heq h₂; exact ⟨rfl, HEq.rfl⟩
  | prodE1 dM₁ ih =>
    cases d₂ with
    | prodE1 dM₂ =>
      obtain ⟨hProd, hM⟩ := ih dM₂
      injection hProd with hL hR; subst hL hR
      cases eq_of_heq hM; exact ⟨rfl, HEq.rfl⟩
  | prodE2 dM₁ ih =>
    cases d₂ with
    | prodE2 dM₂ =>
      obtain ⟨hProd, hM⟩ := ih dM₂
      injection hProd with hL hR; subst hL hR
      cases eq_of_heq hM; exact ⟨rfl, HEq.rfl⟩
  | stackI1 _ => cases d₂; exact ⟨rfl, HEq.rfl⟩
  | stackI2 hsp₁ dH₁ dT₁ ihH ihT =>
    cases d₂ with
    | stackI2 hsp₂ dH₂ dT₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, hH⟩ := ihH dH₂; obtain ⟨_, hT⟩ := ihT dT₂
      cases eq_of_heq hH; cases eq_of_heq hT; exact ⟨rfl, HEq.rfl⟩
  | stackE hsp₁ dM₁ dN₁₁ dN₂₁ ihM ihN₁ ihN₂ =>
    cases d₂ with
    | stackE hsp₂ dM₂ dN₁₂ dN₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hSt, hM⟩ := ihM dM₂
      injection hSt with hElem; subst hElem
      obtain ⟨rfl, hN₁⟩ := ihN₁ dN₁₂; obtain ⟨_, hN₂⟩ := ihN₂ dN₂₂
      cases eq_of_heq hM; cases eq_of_heq hN₁; cases eq_of_heq hN₂; exact ⟨rfl, HEq.rfl⟩
  | treeI1 _ => cases d₂; exact ⟨rfl, HEq.rfl⟩
  | treeI2 hsp₁ dD₁ dX₁ dL₁ dR₁ ihD ihX ihL ihR =>
    cases d₂ with
    | treeI2 hsp₂ dD₂ dX₂ dL₂ dR₂ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Split4By.unique hsp₁ hsp₂
      obtain ⟨_, hD⟩ := ihD dD₂; obtain ⟨rfl, hX⟩ := ihX dX₂
      obtain ⟨_, hL⟩ := ihL dL₂; obtain ⟨_, hR⟩ := ihR dR₂
      cases eq_of_heq hD; cases eq_of_heq hX; cases eq_of_heq hL; cases eq_of_heq hR
      exact ⟨rfl, HEq.rfl⟩
  | treeE dM₁ dN₁₁ dN₂₁ ihM ihN₁ ihN₂ =>
    cases d₂ with
    | treeE dM₂ dN₁₂ dN₂₂ =>
      obtain ⟨hTr, hM⟩ := ihM dM₂
      injection hTr with hElem; subst hElem
      obtain ⟨rfl, hN₁⟩ := ihN₁ dN₁₂; obtain ⟨_, hN₂⟩ := ihN₂ dN₂₂
      cases eq_of_heq hM; cases eq_of_heq hN₁; cases eq_of_heq hN₂; exact ⟨rfl, HEq.rfl⟩

instance instSubsingletonTyping {Γ : Ctx} {M : Term} {A : Ty} :
    Subsingleton (Typing Γ M A) :=
  ⟨fun d₁ d₂ => eq_of_heq (Typing.unique_and_eq d₁ d₂).2⟩

/-- Extrinsic affine typing judgement `Γ ⊢ M : A` in `LFPL⁺`
(`figures/jmt-ty.tex` + `figures/ext-jmt-ty.tex`). -/
abbrev HasType (Γ : Ctx) (M : Term) (A : Ty) : Prop :=
  Nonempty (Typing Γ M A)

theorem map_splitBy {α β : Type*} (f : α → β) {ds : List Bool} {xs xs₁ xs₂ : List α}
    (h : SplitBy ds xs xs₁ xs₂) :
    SplitBy ds (xs.map f) (xs₁.map f) (xs₂.map f) := by
  induction h with
  | nil => exact .nil
  | keepLeft _ ih => exact .keepLeft ih
  | keepRight _ ih => exact .keepRight ih

theorem map_split3By {α β : Type*} (f : α → β) {m : Split3Mask} {xs xs₁ xs₂ xs₃ : List α}
    (h : Split3By m xs xs₁ xs₂ xs₃) :
    Split3By m (xs.map f) (xs₁.map f) (xs₂.map f) (xs₃.map f) := by
  rcases h with ⟨w, h₁, h₂⟩
  exact ⟨w.map f, map_splitBy f h₁, map_splitBy f h₂⟩

/-- Typing preservation of the syntactic embedding `LFPL → LFPL⁺`. -/
def ofLFPLTyping : ∀ {Γ : LFPL.Ctx} {M : LFPL.Term} {A : LFPL.Ty},
    LFPL.Typing Γ M A → Typing (Γ.map ofLFPLTy) (ofLFPLTerm M) (ofLFPLTy A)
  | _, _, _, .var h => .var (by simp [h])
  | _, _, _, .unitI => .unitI
  | _, _, _, .arrowI dM => .arrowI (ofLFPLTyping dM)
  | _, _, _, .arrowE hsp dM dN =>
      .arrowE (map_splitBy ofLFPLTy hsp) (ofLFPLTyping dM) (ofLFPLTyping dN)
  | _, _, _, .sumI1 A₂ dM => .sumI1 (ofLFPLTy A₂) (ofLFPLTyping dM)
  | _, _, _, .sumI2 A₁ dM => .sumI2 (ofLFPLTy A₁) (ofLFPLTyping dM)
  | _, _, _, .sumE hsp dM dN₁ dN₂ =>
      .sumE (map_splitBy ofLFPLTy hsp) (ofLFPLTyping dM) (ofLFPLTyping dN₁) (ofLFPLTyping dN₂)
  | _, _, _, .tensorI hsp dM₁ dM₂ =>
      .tensorI (map_splitBy ofLFPLTy hsp) (ofLFPLTyping dM₁) (ofLFPLTyping dM₂)
  | _, _, _, .tensorE hsp dM dN =>
      .tensorE (map_splitBy ofLFPLTy hsp) (ofLFPLTyping dM) (ofLFPLTyping dN)
  | _, _, _, .listI1 A => .listI1 (ofLFPLTy A)
  | _, _, _, .listI2 hsp dD dH dT =>
      .listI2 (map_split3By ofLFPLTy hsp)
        (ofLFPLTyping dD) (ofLFPLTyping dH) (ofLFPLTyping dT)
  | _, _, _, .listE hsp dM dN₁ dN₂ =>
      .listE (map_splitBy ofLFPLTy hsp) (ofLFPLTyping dM) (ofLFPLTyping dN₁) (ofLFPLTyping dN₂)

theorem ofLFPLHasType {Γ : LFPL.Ctx} {M : LFPL.Term} {A : LFPL.Ty}
    (h : LFPL.HasType Γ M A) : HasType (Γ.map ofLFPLTy) (ofLFPLTerm M) (ofLFPLTy A) := by
  rcases h with ⟨d⟩
  exact ⟨ofLFPLTyping d⟩

/-- Computable denotational semantics `⟦M⟧(ρ)` on `LFPL⁺` typing derivations. -/
@[expose] def Typing.sem : ∀ {Γ : Ctx} {M : Term} {A : Ty},
    Typing Γ M A → ctxSem Γ → tpSem A
  | _, _, _, .var h, ρ => ctxSemGet ρ h
  | _, _, _, .unitI, _ => ()
  | _, _, _, .arrowI dM, ρ => fun v => dM.sem (v, ρ)
  | _, _, _, .arrowE hsp dM dN, ρ =>
      let p := ctxSemSplit hsp ρ
      (dM.sem p.1) (dN.sem p.2)
  | _, _, _, .sumI1 _ dM, ρ => Sum.inl (dM.sem ρ)
  | _, _, _, .sumI2 _ dM, ρ => Sum.inr (dM.sem ρ)
  | _, _, _, .sumE hsp dM dN₁ dN₂, ρ =>
      let p := ctxSemSplit hsp ρ
      match dM.sem p.1 with
      | Sum.inl v₁ => dN₁.sem (v₁, p.2)
      | Sum.inr v₂ => dN₂.sem (v₂, p.2)
  | _, _, _, .tensorI hsp dM₁ dM₂, ρ =>
      let p := ctxSemSplit hsp ρ
      (dM₁.sem p.1, dM₂.sem p.2)
  | _, _, _, .tensorE hsp dM dN, ρ =>
      let p := ctxSemSplit hsp ρ
      let q := dM.sem p.1
      dN.sem (q.1, (q.2, p.2))
  | _, _, _, .listI1 _, _ => []
  | _, _, _, .listI2 hsp _ dMh dMt, ρ =>
      let p := ctxSemSplit3 hsp ρ
      dMh.sem p.2.1 :: dMt.sem p.2.2
  | _, _, _, .listE hsp dM dN₁ dN₂, ρ =>
      let p := ctxSemSplit hsp ρ
      LFPL.listIter (dM.sem p.1) (dN₁.sem p.2) (fun v w => dN₂.sem ((), (v, (w, ()))))
  | _, _, _, .prodI dM₁ dM₂, ρ => (dM₁.sem ρ, dM₂.sem ρ)
  | _, _, _, .prodE1 dM, ρ => (dM.sem ρ).1
  | _, _, _, .prodE2 dM, ρ => (dM.sem ρ).2
  | _, _, _, .stackI1 _, _ => []
  | _, _, _, .stackI2 hsp dMh dMt, ρ =>
      let p := ctxSemSplit hsp ρ
      dMh.sem p.1 :: dMt.sem p.2
  | _, _, _, .stackE hsp dM dN₁ dN₂, ρ =>
      let p := ctxSemSplit hsp ρ
      match dM.sem p.1 with
      | [] => dN₁.sem p.2
      | vh :: vt => dN₂.sem (vh, (vt, p.2))
  | _, _, _, .treeI1 _, _ => .leaf
  | _, _, _, .treeI2 hsp _ dMx dMl dMr, ρ =>
      let p := ctxSemSplit4 hsp ρ
      .node (dMx.sem p.2.1) (dMl.sem p.2.2.1) (dMr.sem p.2.2.2)
  | _, _, _, .treeE dM dN₁ dN₂, ρ =>
      treeIter (dM.sem ρ) (dN₁.sem ()) (fun vx vl vr => dN₂.sem ((), (vx, (vl, (vr, ())))))

theorem Typing.sem_var {Γ : Ctx} {i : ℕ} {A : Ty} (h : Γ[i]? = some A) (ρ : ctxSem Γ) :
    (Typing.var h).sem ρ = ctxSemGet ρ h := rfl

theorem Typing.sem_arrowE {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {M N : Term} {A B : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (dM : Typing Γ₁ M (.arrow A B)) (dN : Typing Γ₂ N A)
    (ρ : ctxSem Γ) :
    (Typing.arrowE hsp dM dN).sem ρ =
      (dM.sem (ctxSemSplit hsp ρ).1) (dN.sem (ctxSemSplit hsp ρ).2) := rfl

theorem Typing.sem_sumE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {M N₁ N₂ : Term} {A₁ A₂ B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (dM : Typing Γ_M M (.sum A₁ A₂))
    (dN₁ : Typing (A₁ :: Γ') N₁ B) (dN₂ : Typing (A₂ :: Γ') N₂ B) (ρ : ctxSem Γ) :
    (Typing.sumE hsp dM dN₁ dN₂).sem ρ =
      match dM.sem (ctxSemSplit hsp ρ).1 with
      | Sum.inl v₁ => dN₁.sem (v₁, (ctxSemSplit hsp ρ).2)
      | Sum.inr v₂ => dN₂.sem (v₂, (ctxSemSplit hsp ρ).2) := rfl

theorem Typing.sem_tensorI {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {M₁ M₂ : Term} {A₁ A₂ : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (dM₁ : Typing Γ₁ M₁ A₁) (dM₂ : Typing Γ₂ M₂ A₂) (ρ : ctxSem Γ) :
    (Typing.tensorI hsp dM₁ dM₂).sem ρ =
      (dM₁.sem (ctxSemSplit hsp ρ).1, dM₂.sem (ctxSemSplit hsp ρ).2) := rfl

theorem Typing.sem_tensorE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {M N : Term} {A₁ A₂ B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (dM : Typing Γ_M M (.tensor A₁ A₂))
    (dN : Typing (A₁ :: A₂ :: Γ') N B) (ρ : ctxSem Γ) :
    (Typing.tensorE hsp dM dN).sem ρ =
      let q := dM.sem (ctxSemSplit hsp ρ).1
      dN.sem (q.1, (q.2, (ctxSemSplit hsp ρ).2)) := rfl

theorem Typing.sem_listI2 {sp : Split3Mask} {Γ Γ_d Γ_h Γ_t : Ctx} {Md Mh Mt : Term} {A : Ty}
    (hsp : Split3By sp Γ Γ_d Γ_h Γ_t) (dMd : Typing Γ_d Md .diam) (dMh : Typing Γ_h Mh A)
    (dMt : Typing Γ_t Mt (.list A)) (ρ : ctxSem Γ) :
    (Typing.listI2 hsp dMd dMh dMt).sem ρ =
      dMh.sem (ctxSemSplit3 hsp ρ).2.1 :: dMt.sem (ctxSemSplit3 hsp ρ).2.2 := rfl

theorem Typing.sem_listE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {M N₁ N₂ : Term} {A B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (dM : Typing Γ_M M (.list A))
    (dN₁ : Typing Γ' N₁ B) (dN₂ : Typing [.diam, A, B] N₂ B) (ρ : ctxSem Γ) :
    (Typing.listE hsp dM dN₁ dN₂).sem ρ =
      LFPL.listIter (dM.sem (ctxSemSplit hsp ρ).1) (dN₁.sem (ctxSemSplit hsp ρ).2)
        (fun v w => dN₂.sem ((), (v, (w, ())))) := rfl

theorem Typing.sem_prodE1 {Γ : Ctx} {M : Term} {A₁ A₂ : Ty}
    (dM : Typing Γ M (.prod A₁ A₂)) (ρ : ctxSem Γ) :
    (Typing.prodE1 dM).sem ρ = (dM.sem ρ).1 := rfl

theorem Typing.sem_prodE2 {Γ : Ctx} {M : Term} {A₁ A₂ : Ty}
    (dM : Typing Γ M (.prod A₁ A₂)) (ρ : ctxSem Γ) :
    (Typing.prodE2 dM).sem ρ = (dM.sem ρ).2 := rfl

theorem Typing.sem_stackI2 {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {Mh Mt : Term} {A : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (dMh : Typing Γ₁ Mh A) (dMt : Typing Γ₂ Mt (.stack A))
    (ρ : ctxSem Γ) :
    (Typing.stackI2 hsp dMh dMt).sem ρ =
      dMh.sem (ctxSemSplit hsp ρ).1 :: dMt.sem (ctxSemSplit hsp ρ).2 := rfl

theorem Typing.sem_stackE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {M N₁ N₂ : Term} {A B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (dM : Typing Γ_M M (.stack A))
    (dN₁ : Typing Γ' N₁ B) (dN₂ : Typing (A :: .stack A :: Γ') N₂ B) (ρ : ctxSem Γ) :
    (Typing.stackE hsp dM dN₁ dN₂).sem ρ =
      match dM.sem (ctxSemSplit hsp ρ).1 with
      | [] => dN₁.sem (ctxSemSplit hsp ρ).2
      | vh :: vt => dN₂.sem (vh, (vt, (ctxSemSplit hsp ρ).2)) := rfl

theorem Typing.sem_treeI2 {sp : Split4Mask} {Γ Γ_d Γ_x Γ_l Γ_r : Ctx}
    {Md Mx Ml Mr : Term} {A : Ty}
    (hsp : Split4By sp Γ Γ_d Γ_x Γ_l Γ_r) (dMd : Typing Γ_d Md .diam) (dMx : Typing Γ_x Mx A)
    (dMl : Typing Γ_l Ml (.tree A)) (dMr : Typing Γ_r Mr (.tree A)) (ρ : ctxSem Γ) :
    (Typing.treeI2 hsp dMd dMx dMl dMr).sem ρ =
      let p := ctxSemSplit4 hsp ρ
      .node (dMx.sem p.2.1) (dMl.sem p.2.2.1) (dMr.sem p.2.2.2) := rfl

theorem Typing.sem_treeE {Γ : Ctx} {M N₁ N₂ : Term} {A B : Ty}
    (dM : Typing Γ M (.tree A)) (dN₁ : Typing [] N₁ B) (dN₂ : Typing [.diam, A, B, B] N₂ B)
    (ρ : ctxSem Γ) :
    (Typing.treeE dM dN₁ dN₂).sem ρ =
      treeIter (dM.sem ρ) (dN₁.sem ())
        (fun vx vl vr => dN₂.sem ((), (vx, (vl, (vr, ()))))) := rfl

/-- Denotational semantics `⟦M⟧(ρ) ∈ ⟦A⟧` of a well-typed `LFPL⁺` term. -/
noncomputable def termSem {Γ : Ctx} {M : Term} {A : Ty}
    (h : HasType Γ M A) (ρ : ctxSem Γ) : tpSem A :=
  (Classical.choice h).sem ρ

theorem termSem_eq_typing_sem {Γ : Ctx} {M : Term} {A : Ty}
    (d : Typing Γ M A) (ρ : ctxSem Γ) :
    termSem ⟨d⟩ ρ = d.sem ρ := by
  unfold termSem
  congr 1
  exact Subsingleton.elim _ _

/-- Compatibility of `ofLFPLCtxMap` with variable lookup. -/
theorem ofLFPLCtxMap_get {Γ : LFPL.Ctx} {i : ℕ} {A : LFPL.Ty}
    (ρ : LFPL.ctxSem Γ) (h : Γ[i]? = some A) :
    ctxSemGet (i := i) (ofLFPLCtxMap Γ ρ) (by simp [h]) =
      ofLFPLTpEquiv A (LFPL.ctxSemGet ρ h) := by
  induction Γ generalizing i with
  | nil => cases h
  | cons B Γ ih =>
    rcases ρ with ⟨v, ρ⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rfl
    | succ i =>
      have h' : Γ[i]? = some A := by simpa using h
      exact ih ρ h'

/-- Compatibility of `ofLFPLCtxMap` with `ctxSemSplit`. -/
theorem ofLFPLCtxMap_split {ds : List Bool} {Γ Γ₁ Γ₂ : LFPL.Ctx}
    (hsp : SplitBy ds Γ Γ₁ Γ₂) (ρ : LFPL.ctxSem Γ) :
    ctxSemSplit (map_splitBy ofLFPLTy hsp) (ofLFPLCtxMap Γ ρ) =
      (ofLFPLCtxMap Γ₁ (LFPL.ctxSemSplit hsp ρ).1,
        ofLFPLCtxMap Γ₂ (LFPL.ctxSemSplit hsp ρ).2) := by
  induction hsp with
  | nil =>
    cases ρ
    rfl
  | @keepLeft ds' B xs xs₁ xs₂ hsp' ih =>
    rcases ρ with ⟨v, ρ⟩
    have hm : map_splitBy ofLFPLTy (SplitBy.keepLeft (x := B) hsp') =
        SplitBy.keepLeft (x := ofLFPLTy B) (map_splitBy ofLFPLTy hsp') := rfl
    rw [hm, ofLFPLCtxMap_cons, ctxSemSplit_keepLeft (map_splitBy ofLFPLTy hsp'),
      LFPL.ctxSemSplit_keepLeft hsp', ih ρ]
    rfl
  | @keepRight ds' B xs xs₁ xs₂ hsp' ih =>
    rcases ρ with ⟨v, ρ⟩
    have hm : map_splitBy ofLFPLTy (SplitBy.keepRight (x := B) hsp') =
        SplitBy.keepRight (x := ofLFPLTy B) (map_splitBy ofLFPLTy hsp') := rfl
    rw [hm, ofLFPLCtxMap_cons, ctxSemSplit_keepRight (map_splitBy ofLFPLTy hsp'),
      LFPL.ctxSemSplit_keepRight hsp', ih ρ]
    rfl

/-- Semantic preservation of the embedding `LFPL → LFPL⁺`:
`⟦ofLFPLTerm M⟧(ofLFPLCtxMap ρ) = ofLFPLTpEquiv (⟦M⟧(ρ))`. -/
theorem ofLFPLTyping_sem_eq {Γ : LFPL.Ctx} {M : LFPL.Term} {A : LFPL.Ty}
    (d : LFPL.Typing Γ M A) (ρ : LFPL.ctxSem Γ) :
    (ofLFPLTyping d).sem (ofLFPLCtxMap Γ ρ) = ofLFPLTpEquiv A (d.sem ρ) := by
  induction d with
  | var h => exact ofLFPLCtxMap_get ρ h
  | unitI => rfl
  | @arrowI Γ' Dom Cod Body dM ih =>
    funext x
    simp only [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_arrowI, ofLFPLTpEquiv,
      Equiv.arrowCongr_apply, Function.comp_apply]
    have h1 := ih ((ofLFPLTpEquiv Dom).symm x, ρ)
    simpa [ofLFPLCtxMap_cons] using h1
  | @arrowE _ _ _ _ Dom _ _ _ hsp dM dN ihM ihN =>
    simp [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_arrowE, ofLFPLCtxMap_split hsp ρ, ihM, ihN,
      ofLFPLTpEquiv]
  | sumI1 _ _ ih =>
    simp [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_sumI1, ih, ofLFPLTpEquiv]
  | sumI2 _ _ ih =>
    simp [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_sumI2, ih, ofLFPLTpEquiv]
  | sumE hsp dM dN₁ dN₂ ihM ihN₁ ihN₂ =>
    simp only [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_sumE, ofLFPLCtxMap_split hsp ρ, ihM]
    cases dM.sem (LFPL.ctxSemSplit hsp ρ).1 with
    | inl v₁ =>
      simpa [ofLFPLTpEquiv] using ihN₁ (v₁, (LFPL.ctxSemSplit hsp ρ).2)
    | inr v₂ =>
      simpa [ofLFPLTpEquiv] using ihN₂ (v₂, (LFPL.ctxSemSplit hsp ρ).2)
  | tensorI hsp _ _ ih₁ ih₂ =>
    simp [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_tensorI, ofLFPLCtxMap_split hsp ρ, ih₁, ih₂,
      ofLFPLTpEquiv]
  | tensorE hsp dM dN ihM ihN =>
    simp only [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_tensorE, ofLFPLCtxMap_split hsp ρ, ihM]
    have h1 := ihN ((dM.sem (LFPL.ctxSemSplit hsp ρ).1).1,
      ((dM.sem (LFPL.ctxSemSplit hsp ρ).1).2, (LFPL.ctxSemSplit hsp ρ).2))
    rw [ofLFPLCtxMap_cons, ofLFPLCtxMap_cons] at h1
    simpa [ofLFPLTpEquiv] using h1
  | listI1 _ => rfl
  | listI2 hsp _ dMh dMt _ ihH ihT =>
    rcases hsp with ⟨w, h₁, h₂⟩
    simp only [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_listI2,
      ctxSemSplit3_eq (map_splitBy ofLFPLTy h₁) (map_splitBy ofLFPLTy h₂),
      LFPL.ctxSemSplit3_eq h₁ h₂,
      ofLFPLCtxMap_split h₁ ρ, ofLFPLCtxMap_split h₂ (LFPL.ctxSemSplit h₁ ρ).2,
      ihH, ihT, ofLFPLTpEquiv]
    rfl
  | @listE _ _ _ _ elemTy resTy _ _ _ hsp dM dN₁ dN₂ ihM ihN₁ ihN₂ =>
    simp only [ofLFPLTyping, Typing.sem, LFPL.Typing.sem_listE, ofLFPLCtxMap_split hsp ρ, ihM, ihN₁]
    suffices ∀ xs : List (LFPL.tpSem elemTy),
        LFPL.listIter (ofLFPLTpEquiv (.list elemTy) xs)
          (ofLFPLTpEquiv resTy (dN₁.sem (LFPL.ctxSemSplit hsp ρ).2))
          (fun v w => (ofLFPLTyping dN₂).sem ((), (v, (w, ())))) =
        ofLFPLTpEquiv resTy
          (LFPL.listIter xs (dN₁.sem (LFPL.ctxSemSplit hsp ρ).2)
            (fun v w => dN₂.sem ((), (v, (w, ()))))) by
      exact this (dM.sem (LFPL.ctxSemSplit hsp ρ).1)
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ihxs =>
      change (ofLFPLTyping dN₂).sem
          ((), (ofLFPLTpEquiv elemTy x,
            (LFPL.listIter (ofLFPLTpEquiv (.list elemTy) xs)
              (ofLFPLTpEquiv resTy (dN₁.sem (LFPL.ctxSemSplit hsp ρ).2))
              (fun v w => (ofLFPLTyping dN₂).sem ((), (v, (w, ())))), ()))) = _
      rw [ihxs]
      exact ihN₂ ((), (x, (LFPL.listIter xs (dN₁.sem (LFPL.ctxSemSplit hsp ρ).2)
        (fun v w => dN₂.sem ((), (v, (w, ())))), ())))

end LFPLPlus

end Papers.arxiv_2605_12893
