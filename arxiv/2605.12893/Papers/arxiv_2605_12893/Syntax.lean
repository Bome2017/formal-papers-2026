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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# LFPL: Syntax, Affine Typing, and Denotational Semantics

This module formalizes Sections 2.1–2.3 (`sec:lfpl`, `sec:lfpl-definition`,
`sec:denotational-semantics`, Figures 1–3) of Glover and Hoffmann,
*"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`), under standard Lean axioms:

* Context and environment bipartition (`SplitBy`), tripartition (`Split3By`), and
  quadripartition (`Split4By`) relations with deterministic routing masks.
* Minimal `LFPL` types (`LFPL.Ty`), diamond-free predicate (`LFPL.DiamFree`), de Bruijn terms
  (`LFPL.Term`), affine typing rules (`LFPL.Typing`, `LFPL.HasType`), set-theoretic
  denotational semantics (`LFPL.tpSem`, `LFPL.ctxSem`, `LFPL.listIter`, `LFPL.termSem`), and
  ergonomic typed combinators (`LFPL.TypedTerm`).
-/

public section

namespace Papers.arxiv_2605_12893

/-! ## Deterministic Context and Environment Partitioning -/

/-- Binary partition of a list `xs` into `xs₁` and `xs₂` guided by a boolean mask `ds`
(`false` routes an entry to `xs₁`; `true` routes it to `xs₂`). -/
inductive SplitBy {α : Type*} : List Bool → List α → List α → List α → Prop
  | nil : SplitBy [] [] [] []
  | keepLeft {ds : List Bool} {x : α} {xs xs₁ xs₂ : List α} :
      SplitBy ds xs xs₁ xs₂ → SplitBy (false :: ds) (x :: xs) (x :: xs₁) xs₂
  | keepRight {ds : List Bool} {x : α} {xs xs₁ xs₂ : List α} :
      SplitBy ds xs xs₁ xs₂ → SplitBy (true :: ds) (x :: xs) xs₁ (x :: xs₂)

/-- Inversion lemma for `SplitBy` when the head routing bit is `false`. -/
theorem SplitBy.keepLeft_inv {α : Type*} {ds : List Bool} {x y : α} {xs ys₁ xs₂ : List α}
    (h : SplitBy (false :: ds) (x :: xs) (y :: ys₁) xs₂) :
    x = y ∧ SplitBy ds xs ys₁ xs₂ := by
  cases h with
  | keepLeft h' => exact ⟨rfl, h'⟩

/-- Inversion lemma for `SplitBy` when the head routing bit is `true`. -/
theorem SplitBy.keepRight_inv {α : Type*} {ds : List Bool} {x y : α} {xs xs₁ ys₂ : List α}
    (h : SplitBy (true :: ds) (x :: xs) xs₁ (y :: ys₂)) :
    x = y ∧ SplitBy ds xs xs₁ ys₂ := by
  cases h with
  | keepRight h' => exact ⟨rfl, h'⟩

/-- Computable right-sublist selected by a boolean mask `ds`. -/
@[reducible, expose] def maskRightList {α : Type*} : List Bool → List α → List α
  | false :: ds, _ :: xs => maskRightList ds xs
  | true :: ds, x :: xs => x :: maskRightList ds xs
  | _, _ => []

theorem maskRightList_nil_left {α : Type*} (xs : List α) :
    maskRightList [] xs = [] := by
  cases xs <;> rfl

theorem maskRightList_nil_right {α : Type*} (ds : List Bool) :
    maskRightList ds ([] : List α) = [] := by
  cases ds with
  | nil => rfl
  | cons b ds => cases b <;> rfl

theorem maskRightList_cons_false {α : Type*} (ds : List Bool) (x : α) (xs : List α) :
    maskRightList (false :: ds) (x :: xs) = maskRightList ds xs := rfl

theorem maskRightList_cons_true {α : Type*} (ds : List Bool) (x : α) (xs : List α) :
    maskRightList (true :: ds) (x :: xs) = x :: maskRightList ds xs := rfl

/-- The right output of `SplitBy ds xs xs₁ xs₂` equals `maskRightList ds xs`. -/
theorem SplitBy.right_eq_maskRightList {α : Type*} {ds : List Bool} {xs xs₁ xs₂ : List α}
    (h : SplitBy ds xs xs₁ xs₂) : xs₂ = maskRightList ds xs := by
  induction h with
  | nil => rfl
  | keepLeft _ ih => exact ih
  | keepRight _ ih => exact congrArg (_ :: ·) ih

/-- `SplitBy` deterministically determines both output lists from `(ds, xs)`. -/
theorem SplitBy.unique {α : Type*} {ds : List Bool} {xs xs₁ xs₂ ys₁ ys₂ : List α}
    (h₁ : SplitBy ds xs xs₁ xs₂) (h₂ : SplitBy ds xs ys₁ ys₂) :
    xs₁ = ys₁ ∧ xs₂ = ys₂ := by
  induction h₁ generalizing ys₁ ys₂ with
  | nil =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | keepLeft _ ih =>
    cases h₂ with
    | keepLeft h₂' =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl⟩
  | keepRight _ ih =>
    cases h₂ with
    | keepRight h₂' =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl⟩

/-- Length conservation for `SplitBy`. -/
theorem SplitBy.length_eq {α : Type*} {ds : List Bool} {xs xs₁ xs₂ : List α}
    (h : SplitBy ds xs xs₁ xs₂) :
    ds.length = xs.length ∧ xs.length = xs₁.length + xs₂.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | keepLeft _ ih =>
    simp only [List.length_cons]
    omega
  | keepRight _ ih =>
    simp only [List.length_cons]
    omega

/-- Routing every element of `xs` to the left subcontext. -/
theorem SplitBy.allLeft {α : Type*} (xs : List α) :
    SplitBy (List.replicate xs.length false) xs xs [] := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .keepLeft ih

/-- Routing every element of `xs` to the right subcontext. -/
theorem SplitBy.allRight {α : Type*} (xs : List α) :
    SplitBy (List.replicate xs.length true) xs [] xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .keepRight ih

/-- Splitting `xs₁ ++ xs₂` cleanly into `xs₁` and `xs₂`. -/
theorem SplitBy.append {α : Type*} (xs₁ xs₂ : List α) :
    SplitBy (List.replicate xs₁.length false ++ List.replicate xs₂.length true)
      (xs₁ ++ xs₂) xs₁ xs₂ := by
  induction xs₁ with
  | nil => simpa using SplitBy.allRight xs₂
  | cons _ _ ih => exact .keepLeft ih

/-- Transporting `SplitBy` across `List.Forall₂`. -/
theorem SplitBy.forall₂ {α β : Type*} {R : α → β → Prop} {ds : List Bool}
    {xs : List α} {ys ys₁ ys₂ : List β}
    (hsp : SplitBy ds ys ys₁ ys₂) (hrel : List.Forall₂ R xs ys) :
    ∃ xs₁ xs₂, SplitBy ds xs xs₁ xs₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction hsp generalizing xs with
  | nil =>
    cases hrel
    exact ⟨[], [], .nil, .nil, .nil⟩
  | keepLeft _ ih =>
    cases hrel with
    | cons hxy hrest =>
      obtain ⟨xs₁, xs₂, hsp', hr₁, hr₂⟩ := ih hrest
      exact ⟨_ :: xs₁, xs₂, .keepLeft hsp', .cons hxy hr₁, hr₂⟩
  | keepRight _ ih =>
    cases hrel with
    | cons hxy hrest =>
      obtain ⟨xs₁, xs₂, hsp', hr₁, hr₂⟩ := ih hrest
      exact ⟨xs₁, _ :: xs₂, .keepRight hsp', hr₁, .cons hxy hr₂⟩

/-- Additive conservation of a weight function across `SplitBy`. -/
theorem SplitBy.sum_map {α M : Type*} [AddCommMonoid M] (f : α → M) {ds : List Bool}
    {xs xs₁ xs₂ : List α} (h : SplitBy ds xs xs₁ xs₂) :
    (xs.map f).sum = (xs₁.map f).sum + (xs₂.map f).sum := by
  induction h with
  | nil => simp
  | keepLeft _ ih => simp [ih, add_assoc]
  | keepRight _ ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

/-- Ternary partition of a list `xs` into `xs₁`, `xs₂`, `xs₃` via two binary masks. -/
structure Split3Mask where
  /-- Outer mask splitting `xs` into `xs₁` and an intermediate list `xs₂₃`. -/
  outer : List Bool
  /-- Inner mask splitting `xs₂₃` into `xs₂` and `xs₃`. -/
  inner : List Bool
  deriving DecidableEq, Repr

/-- Ternary partition relation `Split3By m xs xs₁ xs₂ xs₃`. -/
inductive Split3By {α : Type*} (m : Split3Mask) (xs xs₁ xs₂ xs₃ : List α) : Prop
  | mk (xs₂₃ : List α) (h₁ : SplitBy m.outer xs xs₁ xs₂₃) (h₂ : SplitBy m.inner xs₂₃ xs₂ xs₃) :
      Split3By m xs xs₁ xs₂ xs₃

/-- `Split3By` deterministically determines all three output lists. -/
theorem Split3By.unique {α : Type*} {m : Split3Mask}
    {xs xs₁ xs₂ xs₃ ys₁ ys₂ ys₃ : List α}
    (h₁ : Split3By m xs xs₁ xs₂ xs₃) (h₂ : Split3By m xs ys₁ ys₂ ys₃) :
    xs₁ = ys₁ ∧ xs₂ = ys₂ ∧ xs₃ = ys₃ := by
  rcases h₁ with ⟨_, hu₁, hu₂⟩
  rcases h₂ with ⟨_, hv₁, hv₂⟩
  obtain ⟨rfl, rfl⟩ := SplitBy.unique hu₁ hv₁
  obtain ⟨rfl, rfl⟩ := SplitBy.unique hu₂ hv₂
  exact ⟨rfl, rfl, rfl⟩

/-- Transporting `Split3By` across `List.Forall₂`. -/
theorem Split3By.forall₂ {α β : Type*} {R : α → β → Prop} {m : Split3Mask}
    {xs : List α} {ys ys₁ ys₂ ys₃ : List β}
    (hsp : Split3By m ys ys₁ ys₂ ys₃) (hrel : List.Forall₂ R xs ys) :
    ∃ xs₁ xs₂ xs₃, Split3By m xs xs₁ xs₂ xs₃ ∧
      List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ ∧ List.Forall₂ R xs₃ ys₃ := by
  rcases hsp with ⟨_, h₁, h₂⟩
  obtain ⟨xs₁, xs₂₃, hs₁, hr₁, hr₂₃⟩ := h₁.forall₂ hrel
  obtain ⟨xs₂, xs₃, hs₂, hr₂, hr₃⟩ := h₂.forall₂ hr₂₃
  exact ⟨xs₁, xs₂, xs₃, ⟨xs₂₃, hs₁, hs₂⟩, hr₁, hr₂, hr₃⟩

/-- Additive conservation of a weight function across `Split3By`. -/
theorem Split3By.sum_map {α M : Type*} [AddCommMonoid M] (f : α → M) {m : Split3Mask}
    {xs xs₁ xs₂ xs₃ : List α} (h : Split3By m xs xs₁ xs₂ xs₃) :
    (xs.map f).sum = (xs₁.map f).sum + (xs₂.map f).sum + (xs₃.map f).sum := by
  rcases h with ⟨_, h₁, h₂⟩
  rw [h₁.sum_map f, h₂.sum_map f, add_assoc]

/-- Canonical `Split3Mask` splitting `xs₁ ++ (xs₂ ++ xs₃)`. -/
@[reducible, expose] def Split3Mask.ofLists {α : Type*} (xs₁ xs₂ xs₃ : List α) : Split3Mask where
  outer := List.replicate xs₁.length false ++ List.replicate (xs₂ ++ xs₃).length true
  inner := List.replicate xs₂.length false ++ List.replicate xs₃.length true

theorem Split3Mask.ofLists_outer {α : Type*} (xs₁ xs₂ xs₃ : List α) :
    (Split3Mask.ofLists xs₁ xs₂ xs₃).outer =
      List.replicate xs₁.length false ++ List.replicate (xs₂ ++ xs₃).length true := rfl

theorem Split3Mask.ofLists_inner {α : Type*} (xs₁ xs₂ xs₃ : List α) :
    (Split3Mask.ofLists xs₁ xs₂ xs₃).inner =
      List.replicate xs₂.length false ++ List.replicate xs₃.length true := rfl

/-- Splitting `xs₁ ++ (xs₂ ++ xs₃)` into `xs₁`, `xs₂`, `xs₃`. -/
theorem Split3By.append {α : Type*} (xs₁ xs₂ xs₃ : List α) :
    Split3By (Split3Mask.ofLists xs₁ xs₂ xs₃)
      (xs₁ ++ (xs₂ ++ xs₃)) xs₁ xs₂ xs₃ :=
  ⟨xs₂ ++ xs₃, SplitBy.append xs₁ (xs₂ ++ xs₃), SplitBy.append xs₂ xs₃⟩

/-- Quaternary partition mask for 4-premise rules (`TreeI_2`). -/
structure Split4Mask where
  /-- First mask splitting `xs` into `xs₁` and `xs₂₃₄`. -/
  m1 : List Bool
  /-- Ternary mask splitting `xs₂₃₄` into `xs₂`, `xs₃`, `xs₄`. -/
  m234 : Split3Mask
  deriving DecidableEq, Repr

/-- Quaternary partition relation `Split4By m xs xs₁ xs₂ xs₃ xs₄`. -/
inductive Split4By {α : Type*} (m : Split4Mask) (xs xs₁ xs₂ xs₃ xs₄ : List α) : Prop
  | mk (xs₂₃₄ : List α) (h₁ : SplitBy m.m1 xs xs₁ xs₂₃₄)
      (h₂ : Split3By m.m234 xs₂₃₄ xs₂ xs₃ xs₄) :
      Split4By m xs xs₁ xs₂ xs₃ xs₄

/-- `Split4By` deterministically determines all four output lists. -/
theorem Split4By.unique {α : Type*} {m : Split4Mask}
    {xs xs₁ xs₂ xs₃ xs₄ ys₁ ys₂ ys₃ ys₄ : List α}
    (h₁ : Split4By m xs xs₁ xs₂ xs₃ xs₄) (h₂ : Split4By m xs ys₁ ys₂ ys₃ ys₄) :
    xs₁ = ys₁ ∧ xs₂ = ys₂ ∧ xs₃ = ys₃ ∧ xs₄ = ys₄ := by
  rcases h₁ with ⟨_, hu₁, hu₂⟩
  rcases h₂ with ⟨_, hv₁, hv₂⟩
  obtain ⟨rfl, rfl⟩ := SplitBy.unique hu₁ hv₁
  obtain ⟨rfl, rfl, rfl⟩ := Split3By.unique hu₂ hv₂
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Transporting `Split4By` across `List.Forall₂`. -/
theorem Split4By.forall₂ {α β : Type*} {R : α → β → Prop} {m : Split4Mask}
    {xs : List α} {ys ys₁ ys₂ ys₃ ys₄ : List β}
    (hsp : Split4By m ys ys₁ ys₂ ys₃ ys₄) (hrel : List.Forall₂ R xs ys) :
    ∃ xs₁ xs₂ xs₃ xs₄, Split4By m xs xs₁ xs₂ xs₃ xs₄ ∧
      List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ ∧
      List.Forall₂ R xs₃ ys₃ ∧ List.Forall₂ R xs₄ ys₄ := by
  rcases hsp with ⟨_, h₁, h₂⟩
  obtain ⟨xs₁, xs₂₃₄, hs₁, hr₁, hr₂₃₄⟩ := h₁.forall₂ hrel
  obtain ⟨xs₂, xs₃, xs₄, hs₂, hr₂, hr₃, hr₄⟩ := h₂.forall₂ hr₂₃₄
  exact ⟨xs₁, xs₂, xs₃, xs₄, ⟨xs₂₃₄, hs₁, hs₂⟩, hr₁, hr₂, hr₃, hr₄⟩

/-- Additive conservation of a weight function across `Split4By`. -/
theorem Split4By.sum_map {α M : Type*} [AddCommMonoid M] (f : α → M) {m : Split4Mask}
    {xs xs₁ xs₂ xs₃ xs₄ : List α} (h : Split4By m xs xs₁ xs₂ xs₃ xs₄) :
    (xs.map f).sum =
      (xs₁.map f).sum + (xs₂.map f).sum + (xs₃.map f).sum + (xs₄.map f).sum := by
  rcases h with ⟨_, h₁, h₂⟩
  rw [h₁.sum_map f, h₂.sum_map f]
  ac_rfl

/-! ## Minimal LFPL Syntax, Typing, and Denotational Semantics (Section 2) -/

namespace LFPL

/-- Syntax of minimal `LFPL` types (`figures/syntax-tp-tm.tex`). -/
inductive Ty : Type
  /-- The resource diamond type `⋄`. -/
  | diam : Ty
  /-- The unit type `1`. -/
  | unit : Ty
  /-- Disjoint sum type `A + B`. -/
  | sum : Ty → Ty → Ty
  /-- Multiplicative tensor pair type `A ⊗ B`. -/
  | tensor : Ty → Ty → Ty
  /-- Affine function type `A ⊸ B`. -/
  | arrow : Ty → Ty → Ty
  /-- Diamond-controlled inductive list type `L(A)`. -/
  | list : Ty → Ty
  deriving DecidableEq, Repr

/-- Typing contexts `Γ` represented as de Bruijn lists of `LFPL` types (`0` = head). -/
abbrev Ctx : Type := List Ty

/-- Diamond-free judgement `A ⋄-free` (`sections/lfpl.tex:183-189`), characterizing types that
admit contraction. -/
inductive DiamFree : Ty → Prop
  | unit : DiamFree .unit
  | sum {A B : Ty} : DiamFree A → DiamFree B → DiamFree (.sum A B)
  | tensor {A B : Ty} : DiamFree A → DiamFree B → DiamFree (.tensor A B)

/-- Inversion for `DiamFree (.sum A B)`. -/
theorem DiamFree.sum_inv {A B : Ty} (h : DiamFree (.sum A B)) : DiamFree A ∧ DiamFree B := by
  cases h with
  | sum hA hB => exact ⟨hA, hB⟩

/-- Inversion for `DiamFree (.tensor A B)`. -/
theorem DiamFree.tensor_inv {A B : Ty} (h : DiamFree (.tensor A B)) : DiamFree A ∧ DiamFree B := by
  cases h with
  | tensor hA hB => exact ⟨hA, hB⟩

/-- Set-theoretic denotation `⟦A⟧` of an `LFPL` type (`figures/sem-tp-tm.tex`).
Note `⟦⋄⟧` is a one-element set `{⧫}` represented by `Unit`. -/
@[reducible, expose] def tpSem : Ty → Type
  | .diam => Unit
  | .unit => Unit
  | .sum A B => tpSem A ⊕ tpSem B
  | .tensor A B => tpSem A × tpSem B
  | .arrow A B => tpSem A → tpSem B
  | .list A => List (tpSem A)

/-- Canonical `Inhabited` instance on `tpSem A` for diamond-free `A`. -/
@[instance_reducible]
def DiamFree.inhabitedTpSem : ∀ {A : Ty}, DiamFree A → Inhabited (tpSem A)
  | .diam, h => nomatch h
  | .unit, _ => ⟨()⟩
  | .sum _ _, h => ⟨Sum.inl h.sum_inv.1.inhabitedTpSem.default⟩
  | .tensor _ _, h =>
      ⟨(h.tensor_inv.1.inhabitedTpSem.default, h.tensor_inv.2.inhabitedTpSem.default)⟩
  | .arrow _ _, h => nomatch h
  | .list _, h => nomatch h

/-- Computable `DecidableEq` on `tpSem A` for diamond-free `A`. -/
@[instance_reducible]
def DiamFree.decidableEqTpSem : ∀ {A : Ty}, DiamFree A → DecidableEq (tpSem A)
  | .diam, h => nomatch h
  | .unit, _ => inferInstanceAs (DecidableEq Unit)
  | .sum A B, h =>
      let _ := h.sum_inv.1.decidableEqTpSem
      let _ := h.sum_inv.2.decidableEqTpSem
      inferInstanceAs (DecidableEq (tpSem A ⊕ tpSem B))
  | .tensor A B, h =>
      let _ := h.tensor_inv.1.decidableEqTpSem
      let _ := h.tensor_inv.2.decidableEqTpSem
      inferInstanceAs (DecidableEq (tpSem A × tpSem B))
  | .arrow _ _, h => nomatch h
  | .list _, h => nomatch h

/-- Canonical `Fintype` structure on `tpSem A` for diamond-free `A`. -/
@[instance_reducible]
def DiamFree.fintypeTpSem : ∀ {A : Ty}, DiamFree A → Fintype (tpSem A)
  | .diam, h => nomatch h
  | .unit, _ => inferInstanceAs (Fintype Unit)
  | .sum A B, h =>
      let _ := h.sum_inv.1.decidableEqTpSem
      let _ := h.sum_inv.2.decidableEqTpSem
      let _ := h.sum_inv.1.fintypeTpSem
      let _ := h.sum_inv.2.fintypeTpSem
      inferInstanceAs (Fintype (tpSem A ⊕ tpSem B))
  | .tensor A B, h =>
      let _ := h.tensor_inv.1.decidableEqTpSem
      let _ := h.tensor_inv.2.decidableEqTpSem
      let _ := h.tensor_inv.1.fintypeTpSem
      let _ := h.tensor_inv.2.fintypeTpSem
      inferInstanceAs (Fintype (tpSem A × tpSem B))
  | .arrow _ _, h => nomatch h
  | .list _, h => nomatch h

/-- Set-theoretic environment `ρ ∈ ⟦Γ⟧` (`sections/lfpl.tex:60-62`). -/
@[reducible, expose] def ctxSem : Ctx → Type
  | [] => Unit
  | A :: Γ => tpSem A × ctxSem Γ

/-- Lookup in a semantic environment `ρ ∈ ⟦Γ⟧` from `Γ[i]? = some A`. -/
@[expose] def ctxSemGet : ∀ {Γ : Ctx} {i : ℕ} {A : Ty}, ctxSem Γ → Γ[i]? = some A → tpSem A
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ p.1
  | _ :: _, i + 1, _, p, h => by
    simp only [List.getElem?_cons_succ] at h
    exact ctxSemGet p.2 h

@[simp]
theorem ctxSemGet_zero {A : Ty} {Γ : Ctx} (p : ctxSem (A :: Γ)) :
    ctxSemGet (Γ := A :: Γ) (i := 0) p rfl = p.1 := by
  rfl

@[simp]
theorem ctxSemGet_succ {B A : Ty} {Γ : Ctx} {i : ℕ} (p : ctxSem (B :: Γ))
    (h : (B :: Γ)[i + 1]? = some A) :
    ctxSemGet (Γ := B :: Γ) (i := i + 1) p h =
      ctxSemGet (i := i) p.2 (by simpa using h) := by
  rfl

/-- Splitting a semantic environment `ρ ∈ ⟦Γ⟧` along `SplitBy ds Γ Γ₁ Γ₂` by structural
recursion on `ds` and `Γ`. -/
@[expose] def ctxSemSplit : ∀ {ds : List Bool} {Γ Γ₁ Γ₂ : Ctx},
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
theorem ctxSemSplit_empty (h : SplitBy [] ([] : Ctx) [] []) (u : ctxSem []) :
    ctxSemSplit h u = ((), ()) := by
  cases h
  cases u
  rfl

@[simp]
theorem ctxSemSplit_cons_false {ds : List Bool} {A : Ty} {Γ Γ₁ Γ₂ : Ctx}
    (h : SplitBy (false :: ds) (A :: Γ) (A :: Γ₁) Γ₂) (p : ctxSem (A :: Γ)) :
    ctxSemSplit h p =
      ((p.1, (ctxSemSplit h.keepLeft_inv.2 p.2).1),
        (ctxSemSplit h.keepLeft_inv.2 p.2).2) := by
  cases h with
  | keepLeft _ => rfl

@[simp]
theorem ctxSemSplit_cons_true {ds : List Bool} {A : Ty} {Γ Γ₁ Γ₂ : Ctx}
    (h : SplitBy (true :: ds) (A :: Γ) Γ₁ (A :: Γ₂)) (p : ctxSem (A :: Γ)) :
    ctxSemSplit h p =
      ((ctxSemSplit h.keepRight_inv.2 p.2).1,
        (p.1, (ctxSemSplit h.keepRight_inv.2 p.2).2)) := by
  cases h with
  | keepRight _ => rfl

theorem ctxSemSplit_keepLeft {ds : List Bool} {A : Ty} {Γ Γ₁ Γ₂ : Ctx}
    (h : SplitBy ds Γ Γ₁ Γ₂) (p : ctxSem (A :: Γ)) :
    ctxSemSplit (.keepLeft h) p = ((p.1, (ctxSemSplit h p.2).1), (ctxSemSplit h p.2).2) := by
  rfl

theorem ctxSemSplit_keepRight {ds : List Bool} {A : Ty} {Γ Γ₁ Γ₂ : Ctx}
    (h : SplitBy ds Γ Γ₁ Γ₂) (p : ctxSem (A :: Γ)) :
    ctxSemSplit (.keepRight h) p = ((ctxSemSplit h p.2).1, (p.1, (ctxSemSplit h p.2).2)) := by
  rfl

@[simp]
theorem ctxSemSplit_allLeft : ∀ (Γ : Ctx) (ρ : ctxSem Γ),
    ctxSemSplit (SplitBy.allLeft Γ) ρ = (ρ, ())
  | [], () => rfl
  | _ :: Γ, (_, ρ) => by
      simp [ctxSemSplit_allLeft Γ ρ]

@[simp]
theorem ctxSemSplit_allRight : ∀ (Γ : Ctx) (ρ : ctxSem Γ),
    ctxSemSplit (SplitBy.allRight Γ) ρ = ((), ρ)
  | [], () => rfl
  | _ :: Γ, (_, ρ) => by
      simp [ctxSemSplit_allRight Γ ρ]

/-- Appending two semantic environments `ρ₁ ∈ ⟦Γ₁⟧` and `ρ₂ ∈ ⟦Γ₂⟧`. -/
def ctxSemAppend : ∀ {Γ₁ Γ₂ : Ctx}, ctxSem Γ₁ → ctxSem Γ₂ → ctxSem (Γ₁ ++ Γ₂)
  | [], _, (), ρ₂ => ρ₂
  | _ :: _, _, (v, ρ₁), ρ₂ => (v, ctxSemAppend ρ₁ ρ₂)

@[simp]
theorem ctxSemSplit_append : ∀ (Γ₁ Γ₂ : Ctx) (ρ₁ : ctxSem Γ₁) (ρ₂ : ctxSem Γ₂),
    ctxSemSplit (SplitBy.append Γ₁ Γ₂) (ctxSemAppend ρ₁ ρ₂) = (ρ₁, ρ₂)
  | [], Γ₂, (), ρ₂ => by
      change ctxSemSplit (SplitBy.append ([] : Ctx) Γ₂) ρ₂ = ((), ρ₂)
      have hp : SplitBy.append ([] : Ctx) Γ₂ = SplitBy.allRight Γ₂ := Subsingleton.elim _ _
      rw [hp, ctxSemSplit_allRight]
  | B :: Γ₁, Γ₂, (v, ρ₁), ρ₂ => by
      have hp : SplitBy.append (B :: Γ₁) Γ₂ = SplitBy.keepLeft (SplitBy.append Γ₁ Γ₂) :=
        Subsingleton.elim _ _
      change ctxSemSplit (SplitBy.append (B :: Γ₁) Γ₂) (v, ctxSemAppend ρ₁ ρ₂) = ((v, ρ₁), ρ₂)
      rw [hp, ctxSemSplit_keepLeft (SplitBy.append Γ₁ Γ₂), ctxSemSplit_append Γ₁ Γ₂ ρ₁ ρ₂]

/-- Computable ternary environment split `ctxSemSplit3` using deterministic `maskRightList`. -/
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

/-- Unfolding characterization of `ctxSemSplit3` on an explicit witness `⟨Γ₂₃, h₁, h₂⟩`. -/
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

@[simp]
theorem ctxSemSplit3_mk_simp {outer inner : List Bool} {Γ Γ₁ Γ₂ Γ₃ : Ctx}
    (h : Split3By ⟨outer, inner⟩ Γ Γ₁ Γ₂ Γ₃) (ρ : ctxSem Γ) :
    ctxSemSplit3 h ρ =
      ((ctxSemSplit (ds := outer) (Γ₁ := Γ₁) (Γ₂ := maskRightList outer Γ)
          (by rcases h with ⟨w, hw₁, _⟩; exact hw₁.right_eq_maskRightList ▸ hw₁) ρ).1,
        (ctxSemSplit (ds := inner) (Γ₁ := Γ₂) (Γ₂ := Γ₃)
          (by rcases h with ⟨w, hw₁, hw₂⟩; exact hw₁.right_eq_maskRightList ▸ hw₂)
          (ctxSemSplit (ds := outer) (Γ₁ := Γ₁) (Γ₂ := maskRightList outer Γ)
            (by rcases h with ⟨w, hw₁, _⟩; exact hw₁.right_eq_maskRightList ▸ hw₁) ρ).2).1,
        (ctxSemSplit (ds := inner) (Γ₁ := Γ₂) (Γ₂ := Γ₃)
          (by rcases h with ⟨w, hw₁, hw₂⟩; exact hw₁.right_eq_maskRightList ▸ hw₂)
          (ctxSemSplit (ds := outer) (Γ₁ := Γ₁) (Γ₂ := maskRightList outer Γ)
            (by rcases h with ⟨w, hw₁, _⟩; exact hw₁.right_eq_maskRightList ▸ hw₁) ρ).2).2) := by
  rfl

theorem ctxSemSplit3_append {Γ₁ Γ₂ Γ₃ : Ctx}
    (ρ₁ : ctxSem Γ₁) (ρ₂ : ctxSem Γ₂) (ρ₃ : ctxSem Γ₃) :
    ctxSemSplit3 (Split3By.append Γ₁ Γ₂ Γ₃)
      (ctxSemAppend ρ₁ (ctxSemAppend ρ₂ ρ₃)) = (ρ₁, ρ₂, ρ₃) := by
  have h₁ : SplitBy (Split3Mask.ofLists Γ₁ Γ₂ Γ₃).outer (Γ₁ ++ (Γ₂ ++ Γ₃)) Γ₁ (Γ₂ ++ Γ₃) :=
    SplitBy.append Γ₁ (Γ₂ ++ Γ₃)
  have h₂ : SplitBy (Split3Mask.ofLists Γ₁ Γ₂ Γ₃).inner (Γ₂ ++ Γ₃) Γ₂ Γ₃ :=
    SplitBy.append Γ₂ Γ₃
  have hsp : Split3By.append Γ₁ Γ₂ Γ₃ = ⟨Γ₂ ++ Γ₃, h₁, h₂⟩ := Subsingleton.elim _ _
  rw [hsp, ctxSemSplit3_eq h₁ h₂ (ctxSemAppend ρ₁ (ctxSemAppend ρ₂ ρ₃))]
  change (
    let p₁ := ctxSemSplit (SplitBy.append Γ₁ (Γ₂ ++ Γ₃))
      (ctxSemAppend ρ₁ (ctxSemAppend ρ₂ ρ₃))
    let p₂ := ctxSemSplit (SplitBy.append Γ₂ Γ₃) p₁.2
    (p₁.1, p₂.1, p₂.2)) = (ρ₁, ρ₂, ρ₃)
  simp only [ctxSemSplit_append]

/-- Structural list iteration operator `iter(ℓ, b, f)` (`sections/lfpl.tex:67-70`). -/
@[expose] def listIter {α β : Type*} : List α → β → (α → β → β) → β
  | [], b, _ => b
  | x :: ℓ, b, f => f x (listIter ℓ b f)

@[simp]
theorem listIter_nil {α β : Type*} (b : β) (f : α → β → β) :
    listIter ([] : List α) b f = b := rfl

@[simp]
theorem listIter_cons {α β : Type*} (x : α) (ℓ : List α) (b : β) (f : α → β → β) :
    listIter (x :: ℓ) b f = f x (listIter ℓ b f) := rfl

/-- Term syntax of minimal `LFPL` (`figures/syntax-tp-tm.tex`), represented with de Bruijn
variable indices, Church binder/constructor type annotations for unique typing, and explicit
context-partitioning masks on multi-premise affine forms (`sections/mechanization.tex:8-15`). -/
inductive Term : Type
  /-- Variable reference `x` (de Bruijn index `i`). -/
  | var : ℕ → Term
  /-- Unit introduction `⟨⟩`. -/
  | null : Term
  /-- Left sum injection `1 · M` into `A₁ + A₂` (annotated with right summand `A₂`). -/
  | inj1 : Ty → Term → Term
  /-- Right sum injection `2 · M` into `A₁ + A₂` (annotated with left summand `A₁`). -/
  | inj2 : Ty → Term → Term
  /-- Sum elimination `case M {x₁. N₁ | x₂. N₂}` (`var 0` binds `xᵢ` in `Nᵢ`). -/
  | case : List Bool → Term → Term → Term → Term
  /-- Multiplicative pair introduction `⟨M₁, M₂⟩`. -/
  | pair : List Bool → Term → Term → Term
  /-- Multiplicative pair elimination `letp ⟨x₁, x₂⟩ = M in N` (`var 0 = x₁`, `var 1 = x₂`). -/
  | letp : List Bool → Term → Term → Term
  /-- Affine lambda abstraction `λ (x : A). M` (`var 0 = x`). -/
  | lam : Ty → Term → Term
  /-- Affine application `M N`. -/
  | app : List Bool → Term → Term → Term
  /-- Empty list `nil : L(A)`. -/
  | nil : Ty → Term
  /-- Diamond-paying list cons `cons(M_d; M_h; M_t)`. -/
  | cons : Split3Mask → Term → Term → Term → Term
  /-- Structural list recursor `lrec M {N₁ | x_d. x_h. x_t. N₂}`
  (`N₂` typed in `[⋄, A, B]` with `var 0 = x_d`, `var 1 = x_h`, `var 2 = x_t`). -/
  | lrec : List Bool → Term → Term → Term → Term
  deriving DecidableEq, Repr

/-- Syntax-directed typing derivation `Typing Γ M A` (`figures/jmt-ty.tex`). -/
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

/-- Every well-typed `LFPL` term under `Γ` has a unique type `A` and unique derivation. -/
theorem Typing.unique_and_eq {Γ : Ctx} {M : Term} {A₁ A₂ : Ty}
    (d₁ : Typing Γ M A₁) (d₂ : Typing Γ M A₂) : A₁ = A₂ ∧ HEq d₁ d₂ := by
  induction d₁ generalizing A₂ with
  | @var _ i B₁ h₁ =>
    cases d₂ with
    | var h₂ =>
      have hB : B₁ = A₂ := Option.some.inj (h₁.symm.trans h₂)
      subst hB
      exact ⟨rfl, HEq.rfl⟩
  | unitI =>
    cases d₂
    exact ⟨rfl, HEq.rfl⟩
  | arrowI dM₁ ih =>
    cases d₂ with
    | arrowI dM₂ =>
      obtain ⟨rfl, hM⟩ := ih dM₂
      cases eq_of_heq hM
      exact ⟨rfl, HEq.rfl⟩
  | arrowE hsp₁ dM₁ dN₁ ihM ihN =>
    cases d₂ with
    | arrowE hsp₂ dM₂ dN₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hArr, hM⟩ := ihM dM₂
      injection hArr with hDom hCod
      subst hDom hCod
      obtain ⟨_, hN⟩ := ihN dN₂
      cases eq_of_heq hM
      cases eq_of_heq hN
      exact ⟨rfl, HEq.rfl⟩
  | sumI1 _ dM₁ ih =>
    cases d₂ with
    | sumI1 _ dM₂ =>
      obtain ⟨rfl, hM⟩ := ih dM₂
      cases eq_of_heq hM
      exact ⟨rfl, HEq.rfl⟩
  | sumI2 _ dM₁ ih =>
    cases d₂ with
    | sumI2 _ dM₂ =>
      obtain ⟨rfl, hM⟩ := ih dM₂
      cases eq_of_heq hM
      exact ⟨rfl, HEq.rfl⟩
  | sumE hsp₁ dM₁ dN₁₁ dN₂₁ ihM ihN₁ ihN₂ =>
    cases d₂ with
    | sumE hsp₂ dM₂ dN₁₂ dN₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hSum, hM⟩ := ihM dM₂
      injection hSum with hL hR
      subst hL hR
      obtain ⟨rfl, hN₁⟩ := ihN₁ dN₁₂
      obtain ⟨_, hN₂⟩ := ihN₂ dN₂₂
      cases eq_of_heq hM
      cases eq_of_heq hN₁
      cases eq_of_heq hN₂
      exact ⟨rfl, HEq.rfl⟩
  | tensorI hsp₁ dM₁₁ dM₂₁ ih₁ ih₂ =>
    cases d₂ with
    | tensorI hsp₂ dM₁₂ dM₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨rfl, h₁⟩ := ih₁ dM₁₂
      obtain ⟨rfl, h₂⟩ := ih₂ dM₂₂
      cases eq_of_heq h₁
      cases eq_of_heq h₂
      exact ⟨rfl, HEq.rfl⟩
  | tensorE hsp₁ dM₁ dN₁ ihM ihN =>
    cases d₂ with
    | tensorE hsp₂ dM₂ dN₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hTens, hM⟩ := ihM dM₂
      injection hTens with hL hR
      subst hL hR
      obtain ⟨rfl, hN⟩ := ihN dN₂
      cases eq_of_heq hM
      cases eq_of_heq hN
      exact ⟨rfl, HEq.rfl⟩
  | listI1 _ =>
    cases d₂
    exact ⟨rfl, HEq.rfl⟩
  | listI2 hsp₁ dD₁ dH₁ dT₁ ihD ihH ihT =>
    cases d₂ with
    | listI2 hsp₂ dD₂ dH₂ dT₂ =>
      obtain ⟨rfl, rfl, rfl⟩ := Split3By.unique hsp₁ hsp₂
      obtain ⟨_, hD⟩ := ihD dD₂
      obtain ⟨rfl, hH⟩ := ihH dH₂
      obtain ⟨_, hT⟩ := ihT dT₂
      cases eq_of_heq hD
      cases eq_of_heq hH
      cases eq_of_heq hT
      exact ⟨rfl, HEq.rfl⟩
  | listE hsp₁ dM₁ dN₁₁ dN₂₁ ihM ihN₁ ihN₂ =>
    cases d₂ with
    | listE hsp₂ dM₂ dN₁₂ dN₂₂ =>
      obtain ⟨rfl, rfl⟩ := SplitBy.unique hsp₁ hsp₂
      obtain ⟨hList, hM⟩ := ihM dM₂
      injection hList with hElem
      subst hElem
      obtain ⟨rfl, hN₁⟩ := ihN₁ dN₁₂
      obtain ⟨_, hN₂⟩ := ihN₂ dN₂₂
      cases eq_of_heq hM
      cases eq_of_heq hN₁
      cases eq_of_heq hN₂
      exact ⟨rfl, HEq.rfl⟩

instance instSubsingletonTyping {Γ : Ctx} {M : Term} {A : Ty} :
    Subsingleton (Typing Γ M A) :=
  ⟨fun d₁ d₂ => eq_of_heq (Typing.unique_and_eq d₁ d₂).2⟩

/-- Extrinsic affine typing judgement `Γ ⊢ M : A` (`figures/jmt-ty.tex`). -/
abbrev HasType (Γ : Ctx) (M : Term) (A : Ty) : Prop :=
  Nonempty (Typing Γ M A)

/-- Unique typing for `HasType`. -/
theorem HasType.unique {Γ : Ctx} {M : Term} {A₁ A₂ : Ty}
    (h₁ : HasType Γ M A₁) (h₂ : HasType Γ M A₂) : A₁ = A₂ := by
  rcases h₁ with ⟨d₁⟩
  rcases h₂ with ⟨d₂⟩
  exact (Typing.unique_and_eq d₁ d₂).1

/-- Computable denotation `⟦M⟧(ρ)` on `Typing Γ M A` (`figures/sem-tp-tm.tex`). -/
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
      listIter (dM.sem p.1) (dN₁.sem p.2) (fun v w => dN₂.sem ((), (v, (w, ()))))

theorem Typing.sem_var {Γ : Ctx} {i : ℕ} {A : Ty} (h : Γ[i]? = some A) (ρ : ctxSem Γ) :
    (Typing.var h).sem ρ = ctxSemGet ρ h := rfl

theorem Typing.sem_unitI {Γ : Ctx} (ρ : ctxSem Γ) :
    (Typing.unitI (Γ := Γ)).sem ρ = () := rfl

theorem Typing.sem_arrowI {Γ : Ctx} {M : Term} {A B : Ty} (dM : Typing (A :: Γ) M B)
    (ρ : ctxSem Γ) :
    (Typing.arrowI dM).sem ρ = fun v => dM.sem (v, ρ) := rfl

theorem Typing.sem_arrowE {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {M N : Term} {A B : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (dM : Typing Γ₁ M (.arrow A B)) (dN : Typing Γ₂ N A)
    (ρ : ctxSem Γ) :
    (Typing.arrowE hsp dM dN).sem ρ =
      (dM.sem (ctxSemSplit hsp ρ).1) (dN.sem (ctxSemSplit hsp ρ).2) := rfl

theorem Typing.sem_sumI1 {Γ : Ctx} {M : Term} {A : Ty} (B : Ty) (dM : Typing Γ M A)
    (ρ : ctxSem Γ) :
    (Typing.sumI1 B dM).sem ρ = Sum.inl (dM.sem ρ) := rfl

theorem Typing.sem_sumI2 {Γ : Ctx} {M : Term} (A : Ty) {B : Ty} (dM : Typing Γ M B)
    (ρ : ctxSem Γ) :
    (Typing.sumI2 A dM).sem ρ = Sum.inr (dM.sem ρ) := rfl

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

theorem Typing.sem_listI1 {Γ : Ctx} (A : Ty) (ρ : ctxSem Γ) :
    (Typing.listI1 (Γ := Γ) A).sem ρ = [] := rfl

theorem Typing.sem_listI2 {sp : Split3Mask} {Γ Γ_d Γ_h Γ_t : Ctx} {Md Mh Mt : Term} {A : Ty}
    (hsp : Split3By sp Γ Γ_d Γ_h Γ_t) (dMd : Typing Γ_d Md .diam) (dMh : Typing Γ_h Mh A)
    (dMt : Typing Γ_t Mt (.list A)) (ρ : ctxSem Γ) :
    (Typing.listI2 hsp dMd dMh dMt).sem ρ =
      dMh.sem (ctxSemSplit3 hsp ρ).2.1 :: dMt.sem (ctxSemSplit3 hsp ρ).2.2 := rfl

theorem Typing.sem_listE {sp : List Bool} {Γ Γ_M Γ' : Ctx} {M N₁ N₂ : Term} {A B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (dM : Typing Γ_M M (.list A))
    (dN₁ : Typing Γ' N₁ B) (dN₂ : Typing [.diam, A, B] N₂ B) (ρ : ctxSem Γ) :
    (Typing.listE hsp dM dN₁ dN₂).sem ρ =
      listIter (dM.sem (ctxSemSplit hsp ρ).1) (dN₁.sem (ctxSemSplit hsp ρ).2)
        (fun v w => dN₂.sem ((), (v, (w, ())))) := rfl

/-- Denotational semantics `⟦M⟧(ρ) ∈ ⟦A⟧` of a well-typed `LFPL` term `Γ ⊢ M : A`
(`figures/sem-tp-tm.tex`). Well-defined independently of proof witness by `Subsingleton`. -/
noncomputable def termSem {Γ : Ctx} {M : Term} {A : Ty}
    (h : HasType Γ M A) (ρ : ctxSem Γ) : tpSem A :=
  (Classical.choice h).sem ρ

theorem termSem_eq_typing_sem {Γ : Ctx} {M : Term} {A : Ty}
    (d : Typing Γ M A) (ρ : ctxSem Γ) :
    termSem ⟨d⟩ ρ = d.sem ρ := by
  unfold termSem
  congr 1
  exact Subsingleton.elim _ _

/-! ## Ergonomic Typed Combinators and Weakening -/

/-- Bundled well-typed `LFPL` term in context `Γ` of type `A`. -/
structure TypedTerm (Γ : Ctx) (A : Ty) where
  /-- Underlying `LFPL` syntax tree. -/
  term : Term
  /-- Typing derivation. -/
  typing : Typing Γ term A

/-- Associated `HasType` witness of a `TypedTerm`. -/
theorem TypedTerm.hasType {Γ : Ctx} {A : Ty} (t : TypedTerm Γ A) :
    HasType Γ t.term A := ⟨t.typing⟩

/-- Computable semantic evaluation of a `TypedTerm` directly via `t.typing.sem`. -/
def TypedTerm.sem {Γ : Ctx} {A : Ty} (t : TypedTerm Γ A) (ρ : ctxSem Γ) :
    tpSem A :=
  t.typing.sem ρ

/-- Agreement between `termSem` and `TypedTerm.sem`. -/
theorem TypedTerm.termSem_eq {Γ : Ctx} {A : Ty} (t : TypedTerm Γ A) (ρ : ctxSem Γ) :
    termSem t.hasType ρ = t.sem ρ :=
  termSem_eq_typing_sem t.typing ρ

/-- Variable combinator at index `i`. -/
def TypedTerm.var {Γ : Ctx} (i : ℕ) {A : Ty} (h : Γ[i]? = some A) : TypedTerm Γ A :=
  ⟨.var i, .var h⟩

/-- Variable `0` combinator (`var 0`). -/
def TypedTerm.var0 (A : Ty) (Γ : Ctx) : TypedTerm (A :: Γ) A :=
  TypedTerm.var 0 rfl

@[simp]
theorem TypedTerm.sem_var0 (A : Ty) (Γ : Ctx) (p : ctxSem (A :: Γ)) :
    (TypedTerm.var0 A Γ).sem p = p.1 := by
  rfl

/-- Variable `1` combinator (`var 1`). -/
def TypedTerm.var1 (B A : Ty) (Γ : Ctx) : TypedTerm (B :: A :: Γ) A :=
  TypedTerm.var 1 rfl

@[simp]
theorem TypedTerm.sem_var1 (B A : Ty) (Γ : Ctx) (p : ctxSem (B :: A :: Γ)) :
    (TypedTerm.var1 B A Γ).sem p = p.2.1 := by
  rfl

/-- Variable `2` combinator (`var 2`). -/
def TypedTerm.var2 (C B A : Ty) (Γ : Ctx) : TypedTerm (C :: B :: A :: Γ) A :=
  TypedTerm.var 2 rfl

@[simp]
theorem TypedTerm.sem_var2 (C B A : Ty) (Γ : Ctx) (p : ctxSem (C :: B :: A :: Γ)) :
    (TypedTerm.var2 C B A Γ).sem p = p.2.2.1 := by
  rfl

/-- Unit combinator `⟨⟩`. -/
def TypedTerm.null (Γ : Ctx) : TypedTerm Γ .unit :=
  ⟨.null, .unitI⟩

@[simp]
theorem TypedTerm.sem_null (Γ : Ctx) (ρ : ctxSem Γ) :
    (TypedTerm.null Γ).sem ρ = () := by
  rfl

/-- Left injection combinator `1 · M`. -/
def TypedTerm.inj1 {Γ : Ctx} {A₁ : Ty} (A₂ : Ty) (t : TypedTerm Γ A₁) :
    TypedTerm Γ (.sum A₁ A₂) :=
  ⟨.inj1 A₂ t.term, .sumI1 A₂ t.typing⟩

@[simp]
theorem TypedTerm.sem_inj1 {Γ : Ctx} {A₁ : Ty} (A₂ : Ty) (t : TypedTerm Γ A₁) (ρ : ctxSem Γ) :
    (TypedTerm.inj1 A₂ t).sem ρ = Sum.inl (t.sem ρ) := by
  rfl

/-- Right injection combinator `2 · M`. -/
def TypedTerm.inj2 {Γ : Ctx} (A₁ : Ty) {A₂ : Ty} (t : TypedTerm Γ A₂) :
    TypedTerm Γ (.sum A₁ A₂) :=
  ⟨.inj2 A₁ t.term, .sumI2 A₁ t.typing⟩

@[simp]
theorem TypedTerm.sem_inj2 {Γ : Ctx} (A₁ : Ty) {A₂ : Ty} (t : TypedTerm Γ A₂) (ρ : ctxSem Γ) :
    (TypedTerm.inj2 A₁ t).sem ρ = Sum.inr (t.sem ρ) := by
  rfl

/-- Sum case combinator `case M {x₁. N₁ | x₂. N₂}`. -/
def TypedTerm.case {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A₁ A₂ B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (scrut : TypedTerm Γ_M (.sum A₁ A₂))
    (leftBr : TypedTerm (A₁ :: Γ') B) (rightBr : TypedTerm (A₂ :: Γ') B) :
    TypedTerm Γ B :=
  ⟨.case sp scrut.term leftBr.term rightBr.term,
    .sumE hsp scrut.typing leftBr.typing rightBr.typing⟩

@[simp]
theorem TypedTerm.sem_case {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A₁ A₂ B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (scrut : TypedTerm Γ_M (.sum A₁ A₂))
    (leftBr : TypedTerm (A₁ :: Γ') B) (rightBr : TypedTerm (A₂ :: Γ') B) (ρ : ctxSem Γ) :
    (TypedTerm.case hsp scrut leftBr rightBr).sem ρ =
      match scrut.sem (ctxSemSplit hsp ρ).1 with
      | Sum.inl v₁ => leftBr.sem (v₁, (ctxSemSplit hsp ρ).2)
      | Sum.inr v₂ => rightBr.sem (v₂, (ctxSemSplit hsp ρ).2) := by
  rfl

/-- Tensor pair combinator `⟨M₁, M₂⟩`. -/
def TypedTerm.pair {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {A₁ A₂ : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (t₁ : TypedTerm Γ₁ A₁) (t₂ : TypedTerm Γ₂ A₂) :
    TypedTerm Γ (.tensor A₁ A₂) :=
  ⟨.pair sp t₁.term t₂.term, .tensorI hsp t₁.typing t₂.typing⟩

@[simp]
theorem TypedTerm.sem_pair {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {A₁ A₂ : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (t₁ : TypedTerm Γ₁ A₁) (t₂ : TypedTerm Γ₂ A₂) (ρ : ctxSem Γ) :
    (TypedTerm.pair hsp t₁ t₂).sem ρ =
      (t₁.sem (ctxSemSplit hsp ρ).1, t₂.sem (ctxSemSplit hsp ρ).2) := by
  rfl

/-- Tensor elimination combinator `letp ⟨x₁, x₂⟩ = M in N`. -/
def TypedTerm.letp {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A₁ A₂ B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (scrut : TypedTerm Γ_M (.tensor A₁ A₂))
    (body : TypedTerm (A₁ :: A₂ :: Γ') B) : TypedTerm Γ B :=
  ⟨.letp sp scrut.term body.term, .tensorE hsp scrut.typing body.typing⟩

@[simp]
theorem TypedTerm.sem_letp {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A₁ A₂ B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (scrut : TypedTerm Γ_M (.tensor A₁ A₂))
    (body : TypedTerm (A₁ :: A₂ :: Γ') B) (ρ : ctxSem Γ) :
    (TypedTerm.letp hsp scrut body).sem ρ =
      let p := scrut.sem (ctxSemSplit hsp ρ).1
      body.sem (p.1, (p.2, (ctxSemSplit hsp ρ).2)) := by
  rfl

/-- Lambda combinator `λ (x : A). M`. -/
def TypedTerm.lam {Γ : Ctx} (A : Ty) {B : Ty} (body : TypedTerm (A :: Γ) B) :
    TypedTerm Γ (.arrow A B) :=
  ⟨.lam A body.term, .arrowI body.typing⟩

@[simp]
theorem TypedTerm.sem_lam {Γ : Ctx} (A : Ty) {B : Ty} (body : TypedTerm (A :: Γ) B)
    (ρ : ctxSem Γ) (v : tpSem A) :
    (TypedTerm.lam A body).sem ρ v = body.sem (v, ρ) := by
  rfl

/-- Application combinator `M N` along `SplitBy sp Γ Γ₁ Γ₂`. -/
def TypedTerm.app {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {A B : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (fn : TypedTerm Γ₁ (.arrow A B)) (arg : TypedTerm Γ₂ A) :
    TypedTerm Γ B :=
  ⟨.app sp fn.term arg.term, .arrowE hsp fn.typing arg.typing⟩

@[simp]
theorem TypedTerm.sem_app {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {A B : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (fn : TypedTerm Γ₁ (.arrow A B)) (arg : TypedTerm Γ₂ A)
    (ρ : ctxSem Γ) :
    (TypedTerm.app hsp fn arg).sem ρ =
      (fn.sem (ctxSemSplit hsp ρ).1) (arg.sem (ctxSemSplit hsp ρ).2) := by
  rfl

/-- Application of a closed function term `[] ⊢ fn : A ⊸ B` to `Γ ⊢ arg : A`. -/
def TypedTerm.appClosed {Γ : Ctx} {A B : Ty}
    (fn : TypedTerm [] (.arrow A B)) (arg : TypedTerm Γ A) : TypedTerm Γ B :=
  TypedTerm.app (SplitBy.allRight Γ) fn arg

@[simp]
theorem TypedTerm.sem_appClosed {Γ : Ctx} {A B : Ty}
    (fn : TypedTerm [] (.arrow A B)) (arg : TypedTerm Γ A) (ρ : ctxSem Γ) :
    (TypedTerm.appClosed fn arg).sem ρ = (fn.sem ()) (arg.sem ρ) := by
  simp [TypedTerm.appClosed]

/-- Empty list combinator `nil : L(A)`. -/
def TypedTerm.nil (A : Ty) (Γ : Ctx) : TypedTerm Γ (.list A) :=
  ⟨.nil A, .listI1 A⟩

@[simp]
theorem TypedTerm.sem_nil (A : Ty) (Γ : Ctx) (ρ : ctxSem Γ) :
    (TypedTerm.nil A Γ).sem ρ = [] := by
  rfl

/-- List `cons` combinator along `Split3By`. -/
def TypedTerm.cons {sp : Split3Mask} {Γ Γ_d Γ_h Γ_t : Ctx} {A : Ty}
    (hsp : Split3By sp Γ Γ_d Γ_h Γ_t) (td : TypedTerm Γ_d .diam)
    (th : TypedTerm Γ_h A) (tt : TypedTerm Γ_t (.list A)) : TypedTerm Γ (.list A) :=
  ⟨.cons sp td.term th.term tt.term, .listI2 hsp td.typing th.typing tt.typing⟩

@[simp]
theorem TypedTerm.sem_cons {sp : Split3Mask} {Γ Γ_d Γ_h Γ_t : Ctx} {A : Ty}
    (hsp : Split3By sp Γ Γ_d Γ_h Γ_t) (td : TypedTerm Γ_d .diam)
    (th : TypedTerm Γ_h A) (tt : TypedTerm Γ_t (.list A)) (ρ : ctxSem Γ) :
    (TypedTerm.cons hsp td th tt).sem ρ =
      let p := ctxSemSplit3 hsp ρ
      th.sem p.2.1 :: tt.sem p.2.2 := by
  rfl

/-- Structural list recursor combinator `lrec M {N₁ | x_d. x_h. x_t. N₂}`. -/
def TypedTerm.lrec {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (scrut : TypedTerm Γ_M (.list A))
    (base : TypedTerm Γ' B) (step : TypedTerm [.diam, A, B] B) : TypedTerm Γ B :=
  ⟨.lrec sp scrut.term base.term step.term,
    .listE hsp scrut.typing base.typing step.typing⟩

@[simp]
theorem TypedTerm.sem_lrec {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (scrut : TypedTerm Γ_M (.list A))
    (base : TypedTerm Γ' B) (step : TypedTerm [.diam, A, B] B) (ρ : ctxSem Γ) :
    (TypedTerm.lrec hsp scrut base step).sem ρ =
      listIter (scrut.sem (ctxSemSplit hsp ρ).1) (base.sem (ctxSemSplit hsp ρ).2)
        (fun v w => step.sem ((), (v, (w, ())))) := by
  rfl

/-- Affine weakening along any `SplitBy sp Γ Γ_drop Γ_keep`, discarding `Γ_drop` via a trivial
empty-list elimination so no de Bruijn index shifting is required. -/
def TypedTerm.weakenSplit {sp : List Bool} {Γ Γ_drop Γ_keep : Ctx} {A : Ty}
    (hsp : SplitBy sp Γ Γ_drop Γ_keep) (t : TypedTerm Γ_keep A) : TypedTerm Γ A :=
  TypedTerm.lrec hsp (TypedTerm.nil .unit Γ_drop) t (TypedTerm.var2 .diam .unit A [])

@[simp]
theorem TypedTerm.sem_weakenSplit {sp : List Bool} {Γ Γ_drop Γ_keep : Ctx} {A : Ty}
    (hsp : SplitBy sp Γ Γ_drop Γ_keep) (t : TypedTerm Γ_keep A) (ρ : ctxSem Γ) :
    (TypedTerm.weakenSplit hsp t).sem ρ = t.sem (ctxSemSplit hsp ρ).2 := by
  rfl

/-- Weakening a closed term `[] ⊢ t : A` to an arbitrary context `Γ`. -/
def TypedTerm.ofClosed {A : Ty} (t : TypedTerm [] A) (Γ : Ctx) : TypedTerm Γ A :=
  TypedTerm.weakenSplit (SplitBy.allLeft Γ) t

@[simp]
theorem TypedTerm.sem_ofClosed {A : Ty} (t : TypedTerm [] A) (Γ : Ctx) (ρ : ctxSem Γ) :
    (TypedTerm.ofClosed t Γ).sem ρ = t.sem () := by
  simp [TypedTerm.ofClosed]

/-- Dropping the head variable `B` from `(B :: Γ)`. -/
def TypedTerm.dropHead (B : Ty) {Γ : Ctx} {A : Ty} (t : TypedTerm Γ A) :
    TypedTerm (B :: Γ) A :=
  TypedTerm.weakenSplit (.keepLeft (SplitBy.allRight Γ)) t

@[simp]
theorem TypedTerm.sem_dropHead (B : Ty) {Γ : Ctx} {A : Ty} (t : TypedTerm Γ A)
    (p : ctxSem (B :: Γ)) :
    (TypedTerm.dropHead B t).sem p = t.sem p.2 := by
  rw [TypedTerm.dropHead, TypedTerm.sem_weakenSplit,
    ctxSemSplit_keepLeft (SplitBy.allRight Γ), ctxSemSplit_allRight]

@[simp]
theorem TypedTerm.term_var {Γ : Ctx} (i : ℕ) {A : Ty} (h : Γ[i]? = some A) :
    (TypedTerm.var i h).term = .var i := by rfl

@[simp]
theorem TypedTerm.term_var0 (A : Ty) (Γ : Ctx) :
    (TypedTerm.var0 A Γ).term = .var 0 := by rfl

@[simp]
theorem TypedTerm.term_lam {Γ : Ctx} (A : Ty) {B : Ty} (body : TypedTerm (A :: Γ) B) :
    (TypedTerm.lam A body).term = .lam A body.term := by rfl

@[simp]
theorem TypedTerm.term_app {sp : List Bool} {Γ Γ₁ Γ₂ : Ctx} {A B : Ty}
    (hsp : SplitBy sp Γ Γ₁ Γ₂) (fn : TypedTerm Γ₁ (.arrow A B)) (arg : TypedTerm Γ₂ A) :
    (TypedTerm.app hsp fn arg).term = .app sp fn.term arg.term := by rfl

@[simp]
theorem TypedTerm.term_appClosed {Γ : Ctx} {A B : Ty}
    (fn : TypedTerm [] (.arrow A B)) (arg : TypedTerm Γ A) :
    (TypedTerm.appClosed fn arg).term =
      .app (List.replicate Γ.length true) fn.term arg.term := by rfl

@[simp]
theorem TypedTerm.term_nil (A : Ty) (Γ : Ctx) :
    (TypedTerm.nil A Γ).term = .nil A := by rfl

@[simp]
theorem TypedTerm.term_cons {sp : Split3Mask} {Γ Γ_d Γ_h Γ_t : Ctx} {A : Ty}
    (hsp : Split3By sp Γ Γ_d Γ_h Γ_t) (td : TypedTerm Γ_d .diam)
    (th : TypedTerm Γ_h A) (tt : TypedTerm Γ_t (.list A)) :
    (TypedTerm.cons hsp td th tt).term = .cons sp td.term th.term tt.term := by rfl

@[simp]
theorem TypedTerm.term_lrec {sp : List Bool} {Γ Γ_M Γ' : Ctx} {A B : Ty}
    (hsp : SplitBy sp Γ Γ_M Γ') (scrut : TypedTerm Γ_M (.list A))
    (base : TypedTerm Γ' B) (step : TypedTerm [.diam, A, B] B) :
    (TypedTerm.lrec hsp scrut base step).term =
      .lrec sp scrut.term base.term step.term := by rfl

end LFPL

end Papers.arxiv_2605_12893
