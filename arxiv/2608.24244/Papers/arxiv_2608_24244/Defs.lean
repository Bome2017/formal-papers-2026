module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Matthias Wendlandt,
   "Subregular Expressions and Their Expressive Power", arXiv:2608.24244,
   https://arxiv.org/abs/2608.24244, DOI: https://doi.org/10.4204/EPTCS.451.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Languages.StarFree
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic

import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Subregular Expressions: Core Definitions and Elementary Collapses

This module formalizes the unified subregular expression framework of Section 2 of
Martin Kutrib and Matthias Wendlandt, *Subregular Expressions and Their Expressive Power*
(`arXiv:2608.24244`, `main.tex`, Section `sec:prelim`,
lines 175–315 and 843–865).

## Main definitions

* `Op`: the five regularity-preserving operations (`union`, `inter`, `compl`, `concat`, `star`).
* `SubregularExpr α Φ`: expressions built from arbitrary finite language literals using only
  operations in `Φ ⊆ Op`.
* `SubregularExpr.eval`: the formal language `L(e) : Language α` denoted by `e`.
* `SubregularExpr.concatCount`, `starCount`, `complCount`: operation-occurrence counts.
* `langClass α Φ`: the language family `ℒ_Φ` induced by `Φ` over alphabet `α`.
* `concatBoundedClass α k`: the family of languages described by `{∪, ·, *}`-expressions using
  at most `k` concatenation operations.
* `finLangs α`, `cofinLangs α`: the families of finite and cofinite languages (`FIN`, `COFIN`).
* `pullback f L`: preimage of `L : Language β` along a symbol map `f : α → β`.

## Main results

* `pullback_mem_langClass`: subalphabet restriction along an injective map preserves every
  subregular class `ℒ_Φ`.
* `langClass_union_concat_star_eq_regular` and its extensions by `∩` and/or complement
  (`main.tex:256-266`): equality with `Language.IsRegular` over finite alphabets.
* `langClass_union_concat_compl_eq_starFree` (`main.tex:226-229`): equality with
  `Cslib.Language.IsStarFree` over finite alphabets.
* `langClass_union_concat_eq_fin`, `langClass_union_inter_eq_fin`,
  `langClass_concat_inter_eq_fin`, `langClass_union_concat_inter_eq_fin` (`main.tex:280-288`,
  `main.tex:846-849`): collapse to `FIN`.
* `langClass_union_compl_eq_fin_union_cofin`, `langClass_inter_compl_eq_fin_union_cofin`,
  `langClass_union_inter_compl_eq_fin_union_cofin` (`main.tex:301-306`, `main.tex:850-857`):
  collapse to `FIN ∪ COFIN`.
* De Morgan equalities `langClass_union_concat_compl_eq_inter_concat_compl` and
  `langClass_union_star_compl_eq_inter_star_compl`
  (`main.tex:860-862`, Fig. 2 `main.tex:1196-1205`).
* Shared `Language` membership utilities used across downstream modules: `mem_lang_compl`,
  `mem_lang_singleton`, `mem_lang_iInf`, `mem_kstar_of_mem`, and `flatten_replicate_mem_kstar`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_24244

universe u v

/-- Membership in the complement of a language `Lᶜ`. -/
theorem mem_lang_compl {α : Type u} {L : Language α} {x : List α} :
    x ∈ Lᶜ ↔ x ∉ L := Iff.rfl

/-- Membership in a singleton language `{w}`. -/
theorem mem_lang_singleton {α : Type u} {w x : List α} :
    x ∈ ({w} : Language α) ↔ x = w := Iff.rfl

/-- Every word belongs to the universal language `⊤`. -/
theorem mem_lang_top {α : Type u} (x : List α) :
    x ∈ (⊤ : Language α) := trivial

/-- Membership in an indexed intersection `⨅ i, L i` of languages. -/
theorem mem_lang_iInf {α : Type u} {ι : Sort*} {L : ι → Language α} {x : List α} :
    x ∈ (⨅ i, L i) ↔ ∀ i, x ∈ L i := Set.mem_iInter

/-- Kleene star monotonicity characterization: `A∗ ≤ B∗ ↔ A ≤ B∗`. -/
theorem kstar_le_kstar_iff {α : Type u} {A B : Language α} :
    A∗ ≤ B∗ ↔ A ≤ B∗ :=
  ⟨le_trans le_kstar, fun h => (kstar_idem B) ▸ kstar_mono h⟩

/-- Membership in `L` implies membership in `L∗`. -/
theorem mem_kstar_of_mem {α : Type u} {L : Language α} {x : List α} (hx : x ∈ L) :
    x ∈ L∗ :=
  Language.mem_kstar.mpr ⟨[x], by simp, by simp [hx]⟩

/-- A language `L` is closed under Kleene star iff `[] ∈ L` and `L * L ≤ L`. -/
theorem kstar_eq_self_iff {α : Type u} {L : Language α} :
    L∗ = L ↔ [] ∈ L ∧ ∀ x ∈ L, ∀ y ∈ L, x ++ y ∈ L := by
  constructor
  · intro h
    refine ⟨h ▸ Language.nil_mem_kstar L, fun x hx y hy => ?_⟩
    rw [← h]
    exact Language.mem_kstar.mpr ⟨[x, y], by simp, by simp [hx, hy]⟩
  · rintro ⟨hnil, hmul⟩
    apply le_antisymm
    · intro x hx
      obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hx
      clear hx
      induction S with
      | nil => exact hnil
      | cons w ws ih =>
        rw [List.flatten_cons]
        exact hmul w (hS w (List.mem_cons_self ..)) ws.flatten
          (ih fun z hz => hS z (List.mem_cons_of_mem w hz))
    · exact le_kstar

/-- Every word `w ∈ L` generates `(List.replicate n w).flatten ∈ L∗`. -/
theorem flatten_replicate_mem_kstar {α : Type u} {L : Language α} {w : List α}
    (hw : w ∈ L) (n : ℕ) :
    (List.replicate n w).flatten ∈ L∗ :=
  Language.join_mem_kstar fun _ hy => (List.eq_of_mem_replicate hy) ▸ hw

/-- Repeated replication `a^(k*m)` equals `(List.replicate m (List.replicate k a)).flatten`. -/
theorem replicate_mul_eq_flatten_replicate {α : Type u} (a : α) (k m : ℕ) :
    List.replicate (k * m) a = (List.replicate m (List.replicate k a)).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, add_comm, List.replicate_add, List.replicate_succ, List.flatten_cons, ← ih]

/-- Last element of `c :: (u ++ [d])` is `some d`. -/
theorem getLast?_cons_append_singleton {α : Type u} (c d : α) (u : List α) :
    (c :: (u ++ [d])).getLast? = some d := by
  rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d []),
    List.getLast?_singleton]

/-- The five regularity-preserving operations considered for subregular expressions:
union (`∪`), intersection (`∩`), complementation (`ᶜ`), concatenation (`·`), and Kleene star (`*`).
-/
inductive Op : Type
  /-- Language union (`∪`). -/
  | union : Op
  /-- Language intersection (`∩`). -/
  | inter : Op
  /-- Language complementation (`ᶜ`, relative to `Σ*`). -/
  | compl : Op
  /-- Language concatenation (`·`). -/
  | concat : Op
  /-- Kleene star (`*`). -/
  | star : Op
  deriving DecidableEq, Repr

/-- Subregular expressions over alphabet `α` using finite subsets of words as atomic literals and
only operations from `Φ : Set Op` (`main.tex:202-241`). -/
inductive SubregularExpr (α : Type u) (Φ : Set Op) : Type u
  /-- Atomic literal denoting a finite language of words. -/
  | lit (F : Finset (List α)) : SubregularExpr α Φ
  /-- Union of two expressions (permitted when `Op.union ∈ Φ`). -/
  | union (h : Op.union ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) : SubregularExpr α Φ
  /-- Intersection of two expressions (permitted when `Op.inter ∈ Φ`). -/
  | inter (h : Op.inter ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) : SubregularExpr α Φ
  /-- Complement of an expression (permitted when `Op.compl ∈ Φ`). -/
  | compl (h : Op.compl ∈ Φ) (e : SubregularExpr α Φ) : SubregularExpr α Φ
  /-- Concatenation of two expressions (permitted when `Op.concat ∈ Φ`). -/
  | concat (h : Op.concat ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) : SubregularExpr α Φ
  /-- Kleene star of an expression (permitted when `Op.star ∈ Φ`). -/
  | star (h : Op.star ∈ Φ) (e : SubregularExpr α Φ) : SubregularExpr α Φ

namespace SubregularExpr

variable {α : Type u} {β : Type v} {Φ Ψ : Set Op}

/-- The formal language denoted by a subregular expression (`main.tex:192-214`). -/
def eval : SubregularExpr α Φ → Language α
  | lit F => (F : Set (List α))
  | union _ e₁ e₂ => e₁.eval + e₂.eval
  | inter _ e₁ e₂ => e₁.eval ⊓ e₂.eval
  | compl _ e => (e.eval)ᶜ
  | concat _ e₁ e₂ => e₁.eval * e₂.eval
  | star _ e => (e.eval)∗

@[simp]
theorem eval_lit (F : Finset (List α)) :
    (lit F : SubregularExpr α Φ).eval = (F : Set (List α)) := by rfl

@[simp]
theorem eval_union (h : Op.union ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (union h e₁ e₂).eval = e₁.eval + e₂.eval := by rfl

@[simp]
theorem eval_inter (h : Op.inter ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (inter h e₁ e₂).eval = e₁.eval ⊓ e₂.eval := by rfl

@[simp]
theorem eval_compl (h : Op.compl ∈ Φ) (e : SubregularExpr α Φ) :
    (compl h e).eval = (e.eval)ᶜ := by rfl

@[simp]
theorem eval_concat (h : Op.concat ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (concat h e₁ e₂).eval = e₁.eval * e₂.eval := by rfl

@[simp]
theorem eval_star (h : Op.star ∈ Φ) (e : SubregularExpr α Φ) :
    (star h e).eval = (e.eval)∗ := by rfl

/-- Number of concatenation operators occurring in a subregular expression. -/
def concatCount : SubregularExpr α Φ → ℕ
  | lit _ => 0
  | union _ e₁ e₂ => e₁.concatCount + e₂.concatCount
  | inter _ e₁ e₂ => e₁.concatCount + e₂.concatCount
  | compl _ e => e.concatCount
  | concat _ e₁ e₂ => e₁.concatCount + e₂.concatCount + 1
  | star _ e => e.concatCount

@[simp]
theorem concatCount_lit (F : Finset (List α)) :
    (lit F : SubregularExpr α Φ).concatCount = 0 := by rfl

@[simp]
theorem concatCount_union (h : Op.union ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (union h e₁ e₂).concatCount = e₁.concatCount + e₂.concatCount := by rfl

@[simp]
theorem concatCount_inter (h : Op.inter ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (inter h e₁ e₂).concatCount = e₁.concatCount + e₂.concatCount := by rfl

@[simp]
theorem concatCount_compl (h : Op.compl ∈ Φ) (e : SubregularExpr α Φ) :
    (compl h e).concatCount = e.concatCount := by rfl

@[simp]
theorem concatCount_concat (h : Op.concat ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (concat h e₁ e₂).concatCount = e₁.concatCount + e₂.concatCount + 1 := by rfl

@[simp]
theorem concatCount_star (h : Op.star ∈ Φ) (e : SubregularExpr α Φ) :
    (star h e).concatCount = e.concatCount := by rfl

/-- Number of Kleene star operators occurring in a subregular expression. -/
def starCount : SubregularExpr α Φ → ℕ
  | lit _ => 0
  | union _ e₁ e₂ => e₁.starCount + e₂.starCount
  | inter _ e₁ e₂ => e₁.starCount + e₂.starCount
  | compl _ e => e.starCount
  | concat _ e₁ e₂ => e₁.starCount + e₂.starCount
  | star _ e => e.starCount + 1

@[simp]
theorem starCount_lit (F : Finset (List α)) :
    (lit F : SubregularExpr α Φ).starCount = 0 := by rfl

@[simp]
theorem starCount_union (h : Op.union ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (union h e₁ e₂).starCount = e₁.starCount + e₂.starCount := by rfl

@[simp]
theorem starCount_inter (h : Op.inter ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (inter h e₁ e₂).starCount = e₁.starCount + e₂.starCount := by rfl

@[simp]
theorem starCount_compl (h : Op.compl ∈ Φ) (e : SubregularExpr α Φ) :
    (compl h e).starCount = e.starCount := by rfl

@[simp]
theorem starCount_concat (h : Op.concat ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (concat h e₁ e₂).starCount = e₁.starCount + e₂.starCount := by rfl

@[simp]
theorem starCount_star (h : Op.star ∈ Φ) (e : SubregularExpr α Φ) :
    (star h e).starCount = e.starCount + 1 := by rfl

/-- Number of complementation operators occurring in a subregular expression. -/
def complCount : SubregularExpr α Φ → ℕ
  | lit _ => 0
  | union _ e₁ e₂ => e₁.complCount + e₂.complCount
  | inter _ e₁ e₂ => e₁.complCount + e₂.complCount
  | compl _ e => e.complCount + 1
  | concat _ e₁ e₂ => e₁.complCount + e₂.complCount
  | star _ e => e.complCount

@[simp]
theorem complCount_lit (F : Finset (List α)) :
    (lit F : SubregularExpr α Φ).complCount = 0 := by rfl

@[simp]
theorem complCount_union (h : Op.union ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (union h e₁ e₂).complCount = e₁.complCount + e₂.complCount := by rfl

@[simp]
theorem complCount_inter (h : Op.inter ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (inter h e₁ e₂).complCount = e₁.complCount + e₂.complCount := by rfl

@[simp]
theorem complCount_compl (h : Op.compl ∈ Φ) (e : SubregularExpr α Φ) :
    (compl h e).complCount = e.complCount + 1 := by rfl

@[simp]
theorem complCount_concat (h : Op.concat ∈ Φ) (e₁ e₂ : SubregularExpr α Φ) :
    (concat h e₁ e₂).complCount = e₁.complCount + e₂.complCount := by rfl

@[simp]
theorem complCount_star (h : Op.star ∈ Φ) (e : SubregularExpr α Φ) :
    (star h e).complCount = e.complCount := by rfl

/-- Embed an expression over operator set `Φ` into any larger operator set `Ψ ⊇ Φ`. -/
def lift (hsub : Φ ⊆ Ψ) : SubregularExpr α Φ → SubregularExpr α Ψ
  | lit F => lit F
  | union h e₁ e₂ => union (hsub h) (e₁.lift hsub) (e₂.lift hsub)
  | inter h e₁ e₂ => inter (hsub h) (e₁.lift hsub) (e₂.lift hsub)
  | compl h e => compl (hsub h) (e.lift hsub)
  | concat h e₁ e₂ => concat (hsub h) (e₁.lift hsub) (e₂.lift hsub)
  | star h e => star (hsub h) (e.lift hsub)

@[simp]
theorem eval_lift (hsub : Φ ⊆ Ψ) (e : SubregularExpr α Φ) :
    (e.lift hsub).eval = e.eval := by
  induction e with
  | lit _ => rfl
  | union _ _ _ ih₁ ih₂ => simp only [lift, eval_union, ih₁, ih₂]
  | inter _ _ _ ih₁ ih₂ => simp only [lift, eval_inter, ih₁, ih₂]
  | compl _ _ ih => simp only [lift, eval_compl, ih]
  | concat _ _ _ ih₁ ih₂ => simp only [lift, eval_concat, ih₁, ih₂]
  | star _ _ ih => simp only [lift, eval_star, ih]

end SubregularExpr

/-- The language class `ℒ_Φ` over alphabet `α` induced by operator set `Φ` (`main.tex:209-214`). -/
def langClass (α : Type u) (Φ : Set Op) : Set (Language α) :=
  { L | ∃ e : SubregularExpr α Φ, e.eval = L }

/-- The family of languages described by `{∪, ·, *}`-expressions using at most `k` concatenation
operations (`main.tex:366-371`). -/
def concatBoundedClass (α : Type u) (k : ℕ) : Set (Language α) :=
  { L | ∃ e : SubregularExpr α {Op.union, Op.concat, Op.star},
    e.concatCount ≤ k ∧ e.eval = L }

/-- The family `FIN` of finite languages over `α` (`main.tex:184`). -/
def finLangs (α : Type u) : Set (Language α) :=
  { L | Set.Finite (L : Set (List α)) }

/-- The family `COFIN` of cofinite languages over `α` (`main.tex:185`). -/
def cofinLangs (α : Type u) : Set (Language α) :=
  { L | Set.Finite (Lᶜ : Set (List α)) }

/-- Pullback (preimage along `List.map f`) of a language along a symbol map `f : α → β`. -/
def pullback {α : Type u} {β : Type v} (f : α → β) (L : Language β) : Language α :=
  { w : List α | w.map f ∈ L }

section BasicAPI

variable {α : Type u} {β : Type v} {Φ Ψ : Set Op}

/-- Membership in `langClass α Φ` unfolds to existence of an expression denoting `L`. -/
theorem mem_langClass_iff {L : Language α} :
    L ∈ langClass α Φ ↔ ∃ e : SubregularExpr α Φ, e.eval = L := by rfl

/-- Membership in `concatBoundedClass α k` unfolds to existence of a `{∪, ·, *}`-expression
with at most `k` concatenations denoting `L`. -/
theorem mem_concatBoundedClass_iff {k : ℕ} {L : Language α} :
    L ∈ concatBoundedClass α k ↔
      ∃ e : SubregularExpr α {Op.union, Op.concat, Op.star},
        e.concatCount ≤ k ∧ e.eval = L := by rfl

/-- Membership in `finLangs α` is finiteness of the underlying set of words. -/
theorem mem_finLangs_iff {L : Language α} :
    L ∈ finLangs α ↔ Set.Finite (L : Set (List α)) := by rfl

/-- Membership in `cofinLangs α` is finiteness of the complement language. -/
theorem mem_cofinLangs_iff {L : Language α} :
    L ∈ cofinLangs α ↔ Set.Finite (Lᶜ : Set (List α)) := by rfl

/-- Monotonicity of `langClass` in the operator set `Φ`. -/
theorem langClass_mono (hsub : Φ ⊆ Ψ) : langClass α Φ ⊆ langClass α Ψ := by
  rintro L ⟨e, rfl⟩
  exact ⟨e.lift hsub, e.eval_lift hsub⟩

/-- Every finite language belongs to every subregular language class `ℒ_Φ`. -/
theorem mem_langClass_of_finite {L : Language α} (hL : Set.Finite (L : Set (List α))) :
    L ∈ langClass α Φ :=
  ⟨SubregularExpr.lit hL.toFinset, Set.Finite.coe_toFinset hL⟩

/-- Every `Finset` of words denotes a language in every `ℒ_Φ`. -/
theorem finset_mem_langClass (F : Finset (List α)) :
    ((F : Set (List α)) : Language α) ∈ langClass α Φ :=
  ⟨SubregularExpr.lit F, by rfl⟩

/-- The empty language belongs to every `ℒ_Φ`. -/
theorem zero_mem_langClass : (0 : Language α) ∈ langClass α Φ :=
  mem_langClass_of_finite Set.finite_empty

/-- The unit language `{λ}` belongs to every `ℒ_Φ`. -/
theorem one_mem_langClass : (1 : Language α) ∈ langClass α Φ :=
  mem_langClass_of_finite (Set.finite_singleton [])

/-- Every singleton language `{w}` belongs to every `ℒ_Φ`. -/
theorem singleton_mem_langClass (w : List α) : ({w} : Language α) ∈ langClass α Φ :=
  mem_langClass_of_finite (Set.finite_singleton w)

/-- Closure of `langClass α Φ` under union when `Op.union ∈ Φ`. -/
theorem mem_langClass_union (h : Op.union ∈ Φ) {L₁ L₂ : Language α}
    (h₁ : L₁ ∈ langClass α Φ) (h₂ : L₂ ∈ langClass α Φ) :
    L₁ + L₂ ∈ langClass α Φ := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨SubregularExpr.union h e₁ e₂, rfl⟩

/-- Closure of `langClass α Φ` under intersection when `Op.inter ∈ Φ`. -/
theorem mem_langClass_inter (h : Op.inter ∈ Φ) {L₁ L₂ : Language α}
    (h₁ : L₁ ∈ langClass α Φ) (h₂ : L₂ ∈ langClass α Φ) :
    L₁ ⊓ L₂ ∈ langClass α Φ := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨SubregularExpr.inter h e₁ e₂, rfl⟩

/-- Closure of `langClass α Φ` under complementation when `Op.compl ∈ Φ`. -/
theorem mem_langClass_compl (h : Op.compl ∈ Φ) {L : Language α}
    (hL : L ∈ langClass α Φ) :
    Lᶜ ∈ langClass α Φ := by
  obtain ⟨e, rfl⟩ := hL
  exact ⟨SubregularExpr.compl h e, rfl⟩

/-- Closure of `langClass α Φ` under concatenation when `Op.concat ∈ Φ`. -/
theorem mem_langClass_concat (h : Op.concat ∈ Φ) {L₁ L₂ : Language α}
    (h₁ : L₁ ∈ langClass α Φ) (h₂ : L₂ ∈ langClass α Φ) :
    L₁ * L₂ ∈ langClass α Φ := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨SubregularExpr.concat h e₁ e₂, rfl⟩

/-- Closure of `langClass α Φ` under Kleene star when `Op.star ∈ Φ`. -/
theorem mem_langClass_star (h : Op.star ∈ Φ) {L : Language α}
    (hL : L ∈ langClass α Φ) :
    L∗ ∈ langClass α Φ := by
  obtain ⟨e, rfl⟩ := hL
  exact ⟨SubregularExpr.star h e, rfl⟩

/-- The universal language `⊤` belongs to `ℒ_Φ` whenever `Op.compl ∈ Φ`. -/
theorem top_mem_langClass (h : Op.compl ∈ Φ) : (⊤ : Language α) ∈ langClass α Φ := by
  have htop : (0 : Language α)ᶜ = ⊤ := by
    ext x
    exact iff_of_true (Language.notMem_zero x) (mem_lang_top x)
  rw [← htop]
  exact mem_langClass_compl h zero_mem_langClass

/-- Closure of `langClass α Φ` under finite unions (`Finset.sup`) when `Op.union ∈ Φ`. -/
theorem mem_langClass_finset_sup (h : Op.union ∈ Φ) {ι : Type*} (s : Finset ι)
    (f : ι → Language α) (hf : ∀ i ∈ s, f i ∈ langClass α Φ) :
    s.sup f ∈ langClass α Φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero_mem_langClass
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    exact mem_langClass_union h (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `langClass α Φ` under indexed finite unions `⨆` when `Op.union ∈ Φ`. -/
theorem mem_langClass_iSup (h : Op.union ∈ Φ) {ι : Type*} [Finite ι]
    (f : ι → Language α) (hf : ∀ i, f i ∈ langClass α Φ) :
    (⨆ i, f i) ∈ langClass α Φ := by
  classical
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup]
  exact mem_langClass_finset_sup h Finset.univ f (fun i _ => hf i)

/-- Closure of `langClass α Φ` under union via De Morgan when `Op.inter, Op.compl ∈ Φ`. -/
theorem mem_langClass_union_of_inter_compl (hi : Op.inter ∈ Φ) (hc : Op.compl ∈ Φ)
    {L₁ L₂ : Language α} (h₁ : L₁ ∈ langClass α Φ) (h₂ : L₂ ∈ langClass α Φ) :
    L₁ + L₂ ∈ langClass α Φ := by
  have heq : L₁ + L₂ = (L₁ᶜ ⊓ L₂ᶜ)ᶜ := by
    ext x
    simp only [Language.mem_add, mem_lang_compl, Language.mem_inf]
    tauto
  rw [heq]
  exact mem_langClass_compl hc (mem_langClass_inter hi
    (mem_langClass_compl hc h₁) (mem_langClass_compl hc h₂))

/-- Closure of `langClass α Φ` under intersection via De Morgan when `Op.union, Op.compl ∈ Φ`. -/
theorem mem_langClass_inter_of_union_compl (hu : Op.union ∈ Φ) (hc : Op.compl ∈ Φ)
    {L₁ L₂ : Language α} (h₁ : L₁ ∈ langClass α Φ) (h₂ : L₂ ∈ langClass α Φ) :
    L₁ ⊓ L₂ ∈ langClass α Φ := by
  have heq : L₁ ⊓ L₂ = (L₁ᶜ + L₂ᶜ)ᶜ := by
    ext x
    simp only [Language.mem_inf, mem_lang_compl, Language.mem_add]
    tauto
  rw [heq]
  exact mem_langClass_compl hc (mem_langClass_union hu
    (mem_langClass_compl hc h₁) (mem_langClass_compl hc h₂))

/-- Closure of `langClass α Φ` under set difference when `Op.union, Op.compl ∈ Φ`. -/
theorem mem_langClass_sdiff_of_union_compl (hu : Op.union ∈ Φ) (hc : Op.compl ∈ Φ)
    {L₁ L₂ : Language α} (h₁ : L₁ ∈ langClass α Φ) (h₂ : L₂ ∈ langClass α Φ) :
    L₁ - L₂ ∈ langClass α Φ := by
  have heq : L₁ - L₂ = L₁ ⊓ L₂ᶜ := by
    ext x
    simp only [Language.mem_sub, Language.mem_inf, mem_lang_compl]
  rw [heq]
  exact mem_langClass_inter_of_union_compl hu hc h₁ (mem_langClass_compl hc h₂)

/-- Induction principle for membership in `langClass α Φ`. -/
theorem langClass_induction {P : Language α → Prop}
    (hlit : ∀ L : Language α, Set.Finite (L : Set (List α)) → P L)
    (hunion : Op.union ∈ Φ → ∀ L₁ L₂, P L₁ → P L₂ → P (L₁ + L₂))
    (hinter : Op.inter ∈ Φ → ∀ L₁ L₂, P L₁ → P L₂ → P (L₁ ⊓ L₂))
    (hcompl : Op.compl ∈ Φ → ∀ L, P L → P Lᶜ)
    (hconcat : Op.concat ∈ Φ → ∀ L₁ L₂, P L₁ → P L₂ → P (L₁ * L₂))
    (hstar : Op.star ∈ Φ → ∀ L, P L → P L∗)
    {L : Language α} (hL : L ∈ langClass α Φ) : P L := by
  obtain ⟨e, rfl⟩ := hL
  induction e with
  | lit F => exact hlit _ F.finite_toSet
  | union h _ _ ih₁ ih₂ => exact hunion h _ _ ih₁ ih₂
  | inter h _ _ ih₁ ih₂ => exact hinter h _ _ ih₁ ih₂
  | compl h _ ih => exact hcompl h _ ih
  | concat h _ _ ih₁ ih₂ => exact hconcat h _ _ ih₁ ih₂
  | star h _ ih => exact hstar h _ ih

end BasicAPI

/-! ### Pullback / Subalphabet Restriction -/

section Pullback

variable {α : Type u} {β : Type v}

@[simp]
theorem mem_pullback {f : α → β} {L : Language β} {w : List α} :
    w ∈ pullback f L ↔ w.map f ∈ L := by rfl

@[simp]
theorem pullback_add (f : α → β) (L₁ L₂ : Language β) :
    pullback f (L₁ + L₂) = pullback f L₁ + pullback f L₂ := by rfl

@[simp]
theorem pullback_inf (f : α → β) (L₁ L₂ : Language β) :
    pullback f (L₁ ⊓ L₂) = pullback f L₁ ⊓ pullback f L₂ := by rfl

@[simp]
theorem pullback_compl (f : α → β) (L : Language β) :
    pullback f Lᶜ = (pullback f L)ᶜ := by rfl

/-- Pulling back a concatenation along an arbitrary map `f` commutes with `*`. -/
theorem pullback_mul (f : α → β) (L₁ L₂ : Language β) :
    pullback f (L₁ * L₂) = pullback f L₁ * pullback f L₂ := by
  ext w
  simp only [mem_pullback, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, hmap⟩
    refine ⟨w.take u.length, ?_, w.drop u.length, ?_, List.take_append_drop u.length w⟩
    · have htake : (w.take u.length).map f = u := by
        rw [List.map_take, ← hmap, List.take_left]
      rw [htake]
      exact hu
    · have hdrop : (w.drop u.length).map f = v := by
        rw [List.map_drop, ← hmap, List.drop_left]
      rw [hdrop]
      exact hv
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u.map f, hu, v.map f, hv, (List.map_append).symm⟩

/-- Pulling back a Kleene star along an arbitrary map `f` commutes with `∗`. -/
theorem pullback_kstar (f : α → β) (L : Language β) :
    pullback f L∗ = (pullback f L)∗ := by
  ext w
  simp only [mem_pullback, Language.mem_kstar]
  constructor
  · rintro ⟨S, hS, hmem⟩
    suffices ∀ (S : List (List β)) (w : List α), w.map f = S.flatten →
        (∀ y ∈ S, y ∈ L) → ∃ T : List (List α), w = T.flatten ∧ ∀ z ∈ T, z.map f ∈ L by
      exact this S w hS hmem
    intro S'
    induction S' with
    | nil =>
      intro w' hw' _
      have hw0 : w' = [] := List.map_eq_nil_iff.mp hw'
      exact ⟨[], hw0, fun _ h => nomatch h⟩
    | cons y ys ih =>
      intro w' hw' hmem'
      simp only [List.flatten_cons] at hw'
      have htake : (w'.take y.length).map f = y := by
        rw [List.map_take, hw', List.take_left]
      have hdrop : (w'.drop y.length).map f = ys.flatten := by
        rw [List.map_drop, hw', List.drop_left]
      obtain ⟨T, hT, hTmem⟩ := ih (w'.drop y.length) hdrop
        (fun z hz => hmem' z (List.mem_cons_of_mem y hz))
      refine ⟨w'.take y.length :: T, ?_, ?_⟩
      · rw [List.flatten_cons, ← hT, List.take_append_drop]
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · rw [htake]
          exact hmem' y (List.mem_cons_self ..)
        · exact hTmem z hz'
  · rintro ⟨T, rfl, hmem⟩
    refine ⟨T.map (List.map f), ?_, ?_⟩
    · rw [List.map_flatten]
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hmem z hz

/-- Pulling back a finite language along an injective map yields a finite language. -/
theorem pullback_finite {f : α → β} (hf : Function.Injective f) {L : Language β}
    (hL : Set.Finite (L : Set (List β))) :
    Set.Finite (pullback f L : Set (List α)) :=
  hL.preimage (List.map_injective_iff.mpr hf).injOn

/-- **Subalphabet Restriction Lemma**: pulling back along an injective map `f : α → β`
preserves membership in every subregular language class `ℒ_Φ`. -/
theorem pullback_mem_langClass {f : α → β} (hf : Function.Injective f) {Φ : Set Op}
    {L : Language β} (hL : L ∈ langClass β Φ) :
    pullback f L ∈ langClass α Φ := by
  refine langClass_induction
    (P := fun M => pullback f M ∈ langClass α Φ)
    (fun M hM => mem_langClass_of_finite (pullback_finite hf hM))
    (fun h _ _ ih₁ ih₂ => by rw [pullback_add]; exact mem_langClass_union h ih₁ ih₂)
    (fun h _ _ ih₁ ih₂ => by rw [pullback_inf]; exact mem_langClass_inter h ih₁ ih₂)
    (fun h _ ih => by rw [pullback_compl]; exact mem_langClass_compl h ih)
    (fun h _ _ ih₁ ih₂ => by rw [pullback_mul]; exact mem_langClass_concat h ih₁ ih₂)
    (fun h _ ih => by rw [pullback_kstar]; exact mem_langClass_star h ih)
    hL

end Pullback

/-! ### Regularity, Star-Free Equivalence, De Morgan Identities, and Elementary Collapses -/

section Collapses

variable {α : Type u}

/-- Every singleton word language `{w}` is regular. -/
theorem isRegular_singleton (w : List α) : ({w} : Language α).IsRegular := by
  induction w with
  | nil => exact Cslib.Language.IsRegular.one
  | cons a w ih =>
    have heq : ({a :: w} : Language α) = {[a]} * {w} := by
      ext x
      simp only [mem_lang_singleton, Language.mem_mul]
      constructor
      · rintro rfl
        exact ⟨[a], rfl, w, rfl, rfl⟩
      · rintro ⟨_, rfl, _, rfl, rfl⟩
        rfl
    rw [heq]
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a) ih

/-- Every finite language is regular. -/
theorem isRegular_of_finite {L : Language α} (hL : Set.Finite (L : Set (List α))) :
    L.IsRegular := by
  classical
  have hsub : Finite {w // w ∈ L} := hL.to_subtype
  have heq : (⨆ v : {w // w ∈ L}, ({v.1} : Language α)) = L := by
    ext x
    simp only [Language.mem_iSup, mem_lang_singleton, Subtype.exists, exists_prop,
      exists_eq_right']
  rw [← heq]
  exact Cslib.Language.IsRegular.iSup (s := Set.univ)
    (l := fun v : {w // w ∈ L} => ({v.1} : Language α))
    (fun v _ => isRegular_singleton v.1) |> fun h => by
      simpa only [Set.mem_univ, iSup_pos] using h

/-- Every language in any subregular class `ℒ_Φ` is regular (`main.tex:204, 253-266`). -/
theorem mem_langClass_isRegular {Φ : Set Op} {L : Language α}
    (hL : L ∈ langClass α Φ) : L.IsRegular :=
  langClass_induction
    (P := fun M => M.IsRegular)
    (fun _ hM => isRegular_of_finite hM)
    (fun _ _ _ ih₁ ih₂ => Cslib.Language.IsRegular.add ih₁ ih₂)
    (fun _ _ _ ih₁ ih₂ => Cslib.Language.IsRegular.inf ih₁ ih₂)
    (fun _ _ ih => Cslib.Language.IsRegular.compl ih)
    (fun _ _ _ ih₁ ih₂ => Cslib.Language.IsRegular.mul ih₁ ih₂)
    (fun _ _ ih => Cslib.Language.IsRegular.kstar ih)
    hL

/-- Every classical regular expression denotes a language in `ℒ_{(∪, ·, *)}`. -/
theorem regularExpression_mem_unionConcatStar (r : RegularExpression α) :
    r.matches' ∈ langClass α {Op.union, Op.concat, Op.star} := by
  induction r with
  | zero => exact zero_mem_langClass
  | epsilon => exact one_mem_langClass
  | char a => exact singleton_mem_langClass [a]
  | plus r₁ r₂ ih₁ ih₂ =>
    exact mem_langClass_union (by simp) ih₁ ih₂
  | comp r₁ r₂ ih₁ ih₂ =>
    exact mem_langClass_concat (by simp) ih₁ ih₂
  | star r ih =>
    exact mem_langClass_star (by simp) ih

/-- Over a finite alphabet, `ℒ_{(∪, ·, *)} = REG` (`main.tex:256-266`). -/
theorem langClass_union_concat_star_eq_regular [Finite α] :
    langClass α {Op.union, Op.concat, Op.star} = { L : Language α | L.IsRegular } := by
  ext L
  constructor
  · exact mem_langClass_isRegular
  · intro hL
    obtain ⟨r, rfl⟩ := Cslib.Language.IsRegular.iff_regex.mp hL
    exact regularExpression_mem_unionConcatStar r

/-- Over a finite alphabet, `ℒ_{(∪, ·, *, ∩)} = REG` (`main.tex:256-266`). -/
theorem langClass_union_concat_star_inter_eq_regular [Finite α] :
    langClass α {Op.union, Op.concat, Op.star, Op.inter} =
      { L : Language α | L.IsRegular } := by
  refine Set.Subset.antisymm (fun _ h => mem_langClass_isRegular h) ?_
  rw [← langClass_union_concat_star_eq_regular]
  exact langClass_mono (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

/-- Over a finite alphabet, `ℒ_{(∪, ·, *, ᶜ)} = REG` (`main.tex:256-266`). -/
theorem langClass_union_concat_star_compl_eq_regular [Finite α] :
    langClass α {Op.union, Op.concat, Op.star, Op.compl} =
      { L : Language α | L.IsRegular } := by
  refine Set.Subset.antisymm (fun _ h => mem_langClass_isRegular h) ?_
  rw [← langClass_union_concat_star_eq_regular]
  exact langClass_mono (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

/-- Over a finite alphabet, `ℒ_{(∪, ·, *, ∩, ᶜ)} = REG` (`main.tex:256-266`). -/
theorem langClass_all_ops_eq_regular [Finite α] :
    langClass α {Op.union, Op.concat, Op.star, Op.inter, Op.compl} =
      { L : Language α | L.IsRegular } := by
  refine Set.Subset.antisymm (fun _ h => mem_langClass_isRegular h) ?_
  rw [← langClass_union_concat_star_eq_regular]
  exact langClass_mono (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto)

/-- Every star-free language in `Cslib.Language.IsStarFree` belongs to `ℒ_{(∪, ·, ᶜ)}`. -/
theorem isStarFree_mem_unionConcatCompl {L : Language α} (hL : Cslib.Language.IsStarFree L) :
    L ∈ langClass α {Op.union, Op.concat, Op.compl} := by
  obtain ⟨e, rfl⟩ := hL
  induction e with
  | zero => exact zero_mem_langClass
  | char a => exact singleton_mem_langClass [a]
  | plus e₁ e₂ ih₁ ih₂ => exact mem_langClass_union (by simp) ih₁ ih₂
  | compl e ih => exact mem_langClass_compl (by simp) ih
  | comp e₁ e₂ ih₁ ih₂ => exact mem_langClass_concat (by simp) ih₁ ih₂

/-- Over a finite alphabet, `ℒ_{(∪, ·, ᶜ)}` coincides with `Cslib.Language.IsStarFree`
(`main.tex:226-229`). -/
theorem langClass_union_concat_compl_eq_starFree [Finite α] :
    langClass α {Op.union, Op.concat, Op.compl} =
      { L : Language α | Cslib.Language.IsStarFree L } := by
  ext L
  constructor
  · intro hL
    exact langClass_induction
      (P := Cslib.Language.IsStarFree)
      (fun _ hM => Cslib.Language.IsStarFree.of_finite hM)
      (fun _ _ _ ih₁ ih₂ => ih₁.add ih₂)
      (fun h => by simp at h)
      (fun _ _ ih => ih.compl)
      (fun _ _ _ ih₁ ih₂ => ih₁.mul ih₂)
      (fun h => by simp at h)
      hL
  · exact isStarFree_mem_unionConcatCompl

/-! #### Finite language collapses (`main.tex:280-288`, `main.tex:846-849`) -/

private theorem langClass_subset_fin_of_no_compl_star {Φ : Set Op}
    (hc : Op.compl ∉ Φ) (hs : Op.star ∉ Φ) :
    langClass α Φ ⊆ finLangs α := by
  intro L hL
  refine langClass_induction
    (P := fun M => Set.Finite (M : Set (List α)))
    (fun _ hM => hM)
    (fun _ _ _ ih₁ ih₂ => ih₁.union ih₂)
    (fun _ _ _ ih₁ _ => ih₁.subset Set.inter_subset_left)
    (fun h => absurd h hc)
    (fun _ _ _ ih₁ ih₂ => ih₁.image2 (· ++ ·) ih₂)
    (fun h => absurd h hs)
    hL

/-- `ℒ_{(∪, ·)} = FIN` (`main.tex:280-288`). -/
theorem langClass_union_concat_eq_fin :
    langClass α {Op.union, Op.concat} = finLangs α :=
  Set.Subset.antisymm
    (langClass_subset_fin_of_no_compl_star (by simp) (by simp))
    (fun _ h => mem_langClass_of_finite h)

/-- `ℒ_{(∪, ∩)} = FIN` (`main.tex:280-288`). -/
theorem langClass_union_inter_eq_fin :
    langClass α {Op.union, Op.inter} = finLangs α :=
  Set.Subset.antisymm
    (langClass_subset_fin_of_no_compl_star (by simp) (by simp))
    (fun _ h => mem_langClass_of_finite h)

/-- `ℒ_{(·, ∩)} = FIN` (`main.tex:280-288`). -/
theorem langClass_concat_inter_eq_fin :
    langClass α {Op.concat, Op.inter} = finLangs α :=
  Set.Subset.antisymm
    (langClass_subset_fin_of_no_compl_star (by simp) (by simp))
    (fun _ h => mem_langClass_of_finite h)

/-- `ℒ_{(∪, ·, ∩)} = FIN` (`main.tex:846-849`). -/
theorem langClass_union_concat_inter_eq_fin :
    langClass α {Op.union, Op.concat, Op.inter} = finLangs α :=
  Set.Subset.antisymm
    (langClass_subset_fin_of_no_compl_star (by simp) (by simp))
    (fun _ h => mem_langClass_of_finite h)

/-! #### Finite-or-cofinite collapses (`main.tex:301-306`, `main.tex:850-857`) -/

private theorem langClass_subset_fin_union_cofin_of_boolean {Φ : Set Op}
    (hcat : Op.concat ∉ Φ) (hstar : Op.star ∉ Φ) :
    langClass α Φ ⊆ finLangs α ∪ cofinLangs α := by
  intro L hL
  refine langClass_induction
    (P := fun M => Set.Finite (M : Set (List α)) ∨ Set.Finite (Mᶜ : Set (List α)))
    (fun _ hM => Or.inl hM)
    (fun _ M₁ M₂ ih₁ ih₂ => by
      rcases ih₁ with h₁ | h₁
      · rcases ih₂ with h₂ | h₂
        · exact Or.inl (h₁.union h₂)
        · refine Or.inr (h₂.subset ?_)
          intro x hx
          exact fun h2 => hx (Or.inr h2)
      · refine Or.inr (h₁.subset ?_)
        intro x hx
        exact fun h1 => hx (Or.inl h1))
    (fun _ M₁ M₂ ih₁ ih₂ => by
      rcases ih₁ with h₁ | h₁
      · exact Or.inl (h₁.subset Set.inter_subset_left)
      · rcases ih₂ with h₂ | h₂
        · exact Or.inl (h₂.subset Set.inter_subset_right)
        · refine Or.inr ((h₁.union h₂).subset ?_)
          intro x hx
          change x ∉ (M₁ ⊓ M₂) at hx
          change x ∉ M₁ ∨ x ∉ M₂
          rw [Language.mem_inf] at hx
          tauto)
    (fun _ M ih => by
      rcases ih with h | h
      · refine Or.inr ?_
        have hcc : ((Mᶜ : Language α)ᶜ : Set (List α)) = (M : Set (List α)) :=
          Language.compl_compl M
        rw [hcc]
        exact h
      · exact Or.inl h)
    (fun h => absurd h hcat)
    (fun h => absurd h hstar)
    hL

private theorem fin_union_cofin_subset_of_compl {Φ : Set Op} (hc : Op.compl ∈ Φ) :
    finLangs α ∪ cofinLangs α ⊆ langClass α Φ := by
  rintro L (hL | hL)
  · exact mem_langClass_of_finite hL
  · rw [← Language.compl_compl L]
    exact mem_langClass_compl hc (mem_langClass_of_finite hL)

/-- `ℒ_{(∪, ᶜ)} = FIN ∪ COFIN` (`main.tex:301-306`). -/
theorem langClass_union_compl_eq_fin_union_cofin :
    langClass α {Op.union, Op.compl} = finLangs α ∪ cofinLangs α :=
  Set.Subset.antisymm
    (langClass_subset_fin_union_cofin_of_boolean (by simp) (by simp))
    (fin_union_cofin_subset_of_compl (by simp))

/-- `ℒ_{(∩, ᶜ)} = FIN ∪ COFIN` (`main.tex:301-306`). -/
theorem langClass_inter_compl_eq_fin_union_cofin :
    langClass α {Op.inter, Op.compl} = finLangs α ∪ cofinLangs α :=
  Set.Subset.antisymm
    (langClass_subset_fin_union_cofin_of_boolean (by simp) (by simp))
    (fin_union_cofin_subset_of_compl (by simp))

/-- `ℒ_{(∪, ∩, ᶜ)} = FIN ∪ COFIN` (`main.tex:850-857`). -/
theorem langClass_union_inter_compl_eq_fin_union_cofin :
    langClass α {Op.union, Op.inter, Op.compl} = finLangs α ∪ cofinLangs α :=
  Set.Subset.antisymm
    (langClass_subset_fin_union_cofin_of_boolean (by simp) (by simp))
    (fin_union_cofin_subset_of_compl (by simp))

/-! #### De Morgan equalities (`main.tex:860-862`, Fig. 2 `main.tex:1196-1205`) -/

/-- De Morgan equivalence: `ℒ_{(∪, ·, ᶜ)} = ℒ_{(∩, ·, ᶜ)}` (`main.tex:860-861`). -/
theorem langClass_union_concat_compl_eq_inter_concat_compl :
    langClass α {Op.union, Op.concat, Op.compl} =
      langClass α {Op.inter, Op.concat, Op.compl} := by
  ext L
  constructor
  · intro hL
    exact langClass_induction
      (P := fun M => M ∈ langClass α {Op.inter, Op.concat, Op.compl})
      (fun _ hM => mem_langClass_of_finite hM)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_union_of_inter_compl (by simp) (by simp) ih₁ ih₂)
      (fun h => by simp at h)
      (fun _ _ ih => mem_langClass_compl (by simp) ih)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_concat (by simp) ih₁ ih₂)
      (fun h => by simp at h)
      hL
  · intro hL
    exact langClass_induction
      (P := fun M => M ∈ langClass α {Op.union, Op.concat, Op.compl})
      (fun _ hM => mem_langClass_of_finite hM)
      (fun h => by simp at h)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_inter_of_union_compl (by simp) (by simp) ih₁ ih₂)
      (fun _ _ ih => mem_langClass_compl (by simp) ih)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_concat (by simp) ih₁ ih₂)
      (fun h => by simp at h)
      hL

/-- De Morgan equivalence: `ℒ_{(∪, *, ᶜ)} = ℒ_{(∩, *, ᶜ)}`
(Figure 2 `main.tex:1196-1198`; cf. the typographical slip at `main.tex:861`). -/
theorem langClass_union_star_compl_eq_inter_star_compl :
    langClass α {Op.union, Op.star, Op.compl} =
      langClass α {Op.inter, Op.star, Op.compl} := by
  ext L
  constructor
  · intro hL
    exact langClass_induction
      (P := fun M => M ∈ langClass α {Op.inter, Op.star, Op.compl})
      (fun _ hM => mem_langClass_of_finite hM)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_union_of_inter_compl (by simp) (by simp) ih₁ ih₂)
      (fun h => by simp at h)
      (fun _ _ ih => mem_langClass_compl (by simp) ih)
      (fun h => by simp at h)
      (fun _ _ ih => mem_langClass_star (by simp) ih)
      hL
  · intro hL
    exact langClass_induction
      (P := fun M => M ∈ langClass α {Op.union, Op.star, Op.compl})
      (fun _ hM => mem_langClass_of_finite hM)
      (fun h => by simp at h)
      (fun _ _ _ ih₁ ih₂ => mem_langClass_inter_of_union_compl (by simp) (by simp) ih₁ ih₂)
      (fun _ _ ih => mem_langClass_compl (by simp) ih)
      (fun h => by simp at h)
      (fun _ _ ih => mem_langClass_star (by simp) ih)
      hL

end Collapses

end Papers.arxiv_2608_24244
