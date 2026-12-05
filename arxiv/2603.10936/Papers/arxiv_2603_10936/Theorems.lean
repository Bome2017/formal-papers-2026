module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Arkle, Andrew Polonsky, "A
   Formalization of Abstract Rewriting in Agda", arXiv:2603.10936 (v1),
   https://arxiv.org/abs/2603.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2603_10936.Defs
public import Papers.arxiv_2603_10936.SequenceDefs

import PaperLib.Meta.Linter.ForbidAxioms
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Countable

/-!
# Convergent Quotients, Newman's Lemma, and Theorems 1.2.2 and 1.2.3

Formalizes Example 2 (quotients by convergent rewriting systems) from Section 1 and Section 3
(Newman's Lemma, Terese Theorem 1.2.2, and Terese Theorem 1.2.3) of Sam Arkle and Andrew
Polonsky, *A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`).

Constructive declarations are verified free of `Classical.choice` via `@[constructive_zf]`.
Since Mathlib's `Relation.ReflTransGen.cases_head` and
`Relation.isConfluent_of_isTerminating_of_isLocallyConfluent` depend internally on
`Classical.choice`, we prove constructive `reflTransGen_cases_head`, local and global Newman's
Lemma (`@[constructive_zf]`), and an agreement lemma with
`PaperLib.Logic.ProofTheory.Rewriting`.

## Main declarations & source correspondence

* `Introduction.tex:61-62` (Example 1, subject reduction):
  `isConfluent_subtype_of_closed`.
* `Introduction.tex:68-100` (Example 2, convergent quotients):
  `convergentQuotEquivNormalForms`, `convergentQuotEqvGenEquivNormalForms`,
  `convergentQuotFunEquivNormalFormFun`, `convergentQuotEqvGenFunEquivNormalFormFun`,
  `decidableEqQuot_of_isTerminating_of_isConfluent`, `decidableEqQuot_of_decidableEq`,
  `decidableEqQuotEqvGen_of_isTerminating_of_isConfluent`, `normalFormOfStep`,
  `convergentQuotEquivNormalFormsOfStep`, `convergentQuotEqvGenEquivNormalFormsOfStep`,
  `decidableEqQuotOfStep`, `decidableEqQuotEqvGenOfStep`,
  `eq_of_isWeaklyNormalizing_of_eq_on_normalForm`,
  `existsUnique_value_of_isWeaklyNormalizing_of_hasUniqueNormalFormConv`.
* `Formalization.tex:32-42` (Newman's Lemma): `reflTransGen_cases_head`,
  `isConfluentAt_of_isStronglyNormalizingAt`, `newmans_lemma`, `newmans_lemma_eq_paperLib`.
* `Formalization.tex:47-66` (Theorem 1.2.2) & `Definitions.tex:67-68`:
  `isConfluent_imp_hasConvNormalFormProp`, `hasConvNormalFormProp_imp_hasUniqueNormalFormConv`,
  `isConfluent_imp_hasUniqueNormalFormConv`, `isConfluentAt_imp_hasRedNormalFormPropAt`,
  `hasRedNormalFormPropAt_imp_hasUniqueNormalFormRedAt`,
  `isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_isConfluent`,
  `isWeaklyNormalizing_and_hasUniqueNormalFormConv_imp_isConfluent`,
  `isSubcommutative_imp_isConfluent`, `isLiteralSubcommutative_imp_isConfluent`.
* `Formalization.tex:69-93` (Theorem 1.2.3):
  `isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_bp`,
  `isWeaklyNormalizing_and_hasUniqueNormalFormConv_imp_bp`, `iiSeq`, `iiSeq_decreasing`,
  `hasBoundednessProperty_and_isIncreasingRel_imp_not_increasingSeq`,
  `hasBoundednessProperty_and_isIncreasingRel_imp_isTerminating`,
  `isLocallyConfluent_and_wn_and_isIncreasingRel_imp_isTerminating`, `iii`,
  `isTerminating_of_isLocallyConfluent_of_wn_of_rpm`,
  `hasCofinalityProperty_imp_isConfluent`, `countable_isConfluent_imp_hasCofinalityProperty`,
  `countable_isConfluent_iff_hasCofinalityProperty`,
  `exists_isConfluent_not_hasCofinalityProperty`.
-/

public section

namespace Papers.arxiv_2603_10936

universe u v

section ConstructiveHelpers

variable {α : Type u}

/-- Constructive head decomposition of `Relation.ReflTransGen r a b` via `head_induction_on`,
avoiding `Classical.choice` in Mathlib's `Relation.ReflTransGen.cases_head`. -/
@[constructive_zf]
theorem reflTransGen_cases_head {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    a = b ∨ ∃ c, r a c ∧ Relation.ReflTransGen r c b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head hac hcb _ => exact Or.inr ⟨_, hac, hcb⟩

@[constructive_zf]
private theorem eq_of_joinable_isNormalForm {r : α → α → Prop} {a b : α}
    (hj : Relation.Joinable r a b) (ha : Relation.IsNormalForm r a)
    (hb : Relation.IsNormalForm r b) : a = b := by
  rcases hj with ⟨d, had, hbd⟩
  exact (isNormalForm_reflTransGen_eq ha had).trans (isNormalForm_reflTransGen_eq hb hbd).symm

@[constructive_zf]
private theorem eqvGen_imp_joinable_of_isConfluent {r : α → α → Prop}
    (hconf : Relation.IsConfluent r) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.Joinable r a b := by
  induction h with
  | rel _ y hxy => exact ⟨y, .single hxy, .refl⟩
  | refl x => exact ⟨x, .refl, .refl⟩
  | symm _ _ _ ih => rcases ih with ⟨d, hxd, hyd⟩; exact ⟨d, hyd, hxd⟩
  | trans _ y _ _ _ ihxy ihyz =>
    rcases ihxy with ⟨d₁, hxd₁, hyd₁⟩; rcases ihyz with ⟨d₂, hyd₂, hzd₂⟩
    rcases hconf y d₁ d₂ hyd₁ hyd₂ with ⟨e, hd₁e, hd₂e⟩
    exact ⟨e, hxd₁.trans hd₁e, hzd₂.trans hd₂e⟩

private theorem reflTransGen_of_isChain {r : α → α → Prop} {a : α} {l : List α}
    (h : List.IsChain r (a :: l)) :
    Relation.ReflTransGen r a (l.foldl (fun _ b ↦ b) a) := by
  induction l generalizing a with
  | nil => exact .refl
  | cons y _ ih => exact .head ((List.isChain_cons.mp h).1 y rfl) (ih (List.IsChain.tail h))

private theorem isChain_snoc_exists {r : α → α → Prop} {a b c : α} {l : List α}
    (h : List.IsChain r (a :: l)) (hlast : l.foldl (fun _ x ↦ x) a = b) (hbc : r b c) :
    ∃ y l', r a y ∧ List.IsChain r (y :: l') ∧ l'.foldl (fun _ x ↦ x) y = c := by
  induction l generalizing a with
  | nil => change a = b at hlast; exact ⟨c, [], hlast ▸ hbc, List.isChain_singleton c, rfl⟩
  | cons y _ ih =>
    rcases ih (List.IsChain.tail h) hlast with ⟨z, l', hyz, hzl', hlast'⟩
    exact ⟨y, z :: l', (List.isChain_cons.mp h).1 y rfl,
      List.IsChain.cons_of_ne_nil (List.cons_ne_nil z l') hzl' hyz, hlast'⟩

private theorem exists_isChain_of_reflTransGen {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, List.IsChain r (a :: l) ∧ l.foldl (fun _ x ↦ x) a = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.isChain_singleton _, rfl⟩
  | head hab _ ih =>
    rcases ih with ⟨l, hl, hlast⟩
    exact ⟨_ :: l, List.IsChain.cons_of_ne_nil (List.cons_ne_nil _ l) hl hab, hlast⟩

private theorem exists_reflStep_isChain {r : α → α → Prop} {a b : α}
    (hab : Relation.ReflTransGen r a b) :
    ∃ (cur : α) (rest : List α),
      Relation.ReflGen r a cur ∧ List.IsChain r (cur :: rest) ∧
        rest.foldl (fun _ x ↦ x) cur = b := by
  rcases exists_isChain_of_reflTransGen hab with ⟨l, hl, hlast⟩
  cases l with
  | nil => exact ⟨a, [], .refl, hl, hlast⟩
  | cons y ys => exact ⟨y, ys, .single ((List.isChain_cons.mp hl).1 y rfl), hl.tail, hlast⟩

end ConstructiveHelpers

section ConvergentQuotients

variable {α : Type u}

private theorem quot_mk_eq_of_reflTransGen {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : Quot.mk r a = Quot.mk r b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (Quot.sound hbc)

private theorem eq_of_invariant_reflTransGen {β : Type v} {r : α → α → Prop} {f : α → β}
    (hf : ∀ x y, r x y → f x = f y) {a b : α} (h : Relation.ReflTransGen r a b) : f a = f b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc)

private def quotEqvGenEquivQuot (r : α → α → Prop) : Quot (Relation.EqvGen r) ≃ Quot r where
  toFun := Quot.lift (Quot.mk r) fun _ _ hab ↦ by
    induction hab with
    | rel _ _ hxy => exact Quot.sound hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  invFun := Quot.lift (Quot.mk (Relation.EqvGen r)) fun _ _ hab ↦
    Quot.sound (Relation.EqvGen.rel _ _ hab)
  left_inv q := Quot.inductionOn q fun _ ↦ rfl
  right_inv q := Quot.inductionOn q fun _ ↦ rfl

/-- For a terminating confluent ARS `(α, r)`, `Quot r` is equivalent to the subtype of
`r`-normal forms `{n : α // Relation.IsNormalForm r n}`. -/
noncomputable def convergentQuotEquivNormalForms {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r) :
    Quot r ≃ {n : α // Relation.IsNormalForm r n} where
  toFun := Quot.lift
    (fun a ↦ ⟨hterm.normalForm a, (hterm.hasNormalForm_normalForm a).2⟩)
    fun _ _ hab ↦ Subtype.ext ((hterm.eqvGen_iff_normalForm_eq hconf).mp (.rel _ _ hab))
  invFun n := Quot.mk r n.1
  left_inv q := Quot.inductionOn q fun a ↦
    (quot_mk_eq_of_reflTransGen (hterm.hasNormalForm_normalForm a).1).symm
  right_inv n := Subtype.ext
    (isNormalForm_reflTransGen_eq n.2 (hterm.hasNormalForm_normalForm n.1).1).symm

/-- Equivalence between `Quot (Relation.EqvGen r)` and the subtype of `r`-normal forms for a
terminating confluent ARS. -/
noncomputable def convergentQuotEqvGenEquivNormalForms {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r) :
    Quot (Relation.EqvGen r) ≃ {n : α // Relation.IsNormalForm r n} :=
  Equiv.trans (quotEqvGenEquivQuot r) (convergentQuotEquivNormalForms hterm hconf)

/-- Universal property identifying functions `Quot r → β` with functions
`{n : α // Relation.IsNormalForm r n} → β` for a terminating confluent ARS. -/
noncomputable def convergentQuotFunEquivNormalFormFun {β : Type v} {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r) :
    (Quot r → β) ≃ ({n : α // Relation.IsNormalForm r n} → β) where
  toFun f n := f (Quot.mk r n.1)
  invFun g q := g (convergentQuotEquivNormalForms hterm hconf q)
  left_inv f := funext fun q ↦ Quot.inductionOn q fun a ↦ congrArg f
    ((convergentQuotEquivNormalForms hterm hconf).symm_apply_apply (Quot.mk r a))
  right_inv g := funext fun n ↦ congrArg g
    ((convergentQuotEquivNormalForms hterm hconf).apply_symm_apply n)

/-- Universal property identifying functions `Quot (Relation.EqvGen r) → β` with functions
`{n : α // Relation.IsNormalForm r n} → β` for a terminating confluent ARS. -/
noncomputable def convergentQuotEqvGenFunEquivNormalFormFun {β : Type v} {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r) :
    (Quot (Relation.EqvGen r) → β) ≃ ({n : α // Relation.IsNormalForm r n} → β) where
  toFun f n := f (Quot.mk (Relation.EqvGen r) n.1)
  invFun g q := g (convergentQuotEqvGenEquivNormalForms hterm hconf q)
  left_inv f := funext fun q ↦ Quot.inductionOn q fun a ↦ congrArg f
    ((convergentQuotEqvGenEquivNormalForms hterm hconf).symm_apply_apply
      (Quot.mk (Relation.EqvGen r) a))
  right_inv g := funext fun n ↦ congrArg g
    ((convergentQuotEqvGenEquivNormalForms hterm hconf).apply_symm_apply n)

/-- If equality on `r`-normal forms is decidable and `r` is terminating and confluent, then
equality on `Quot r` is decidable. -/
noncomputable def decidableEqQuot_of_isTerminating_of_isConfluent {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r)
    [DecidableEq {n : α // Relation.IsNormalForm r n}] : DecidableEq (Quot r) :=
  (convergentQuotEquivNormalForms hterm hconf).decidableEq

/-- Decidable equality on `Quot r` when `α` has decidable equality and `r` is terminating and
confluent. -/
noncomputable def decidableEqQuot_of_decidableEq {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r)
    [DecidableEq α] : DecidableEq (Quot r) :=
  decidableEqQuot_of_isTerminating_of_isConfluent hterm hconf

/-- Decidable equality on `Quot (Relation.EqvGen r)` when equality on `r`-normal forms is
decidable and `r` is terminating and confluent. -/
noncomputable def decidableEqQuotEqvGen_of_isTerminating_of_isConfluent {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r)
    [DecidableEq {n : α // Relation.IsNormalForm r n}] :
    DecidableEq (Quot (Relation.EqvGen r)) :=
  (convergentQuotEqvGenEquivNormalForms hterm hconf).decidableEq

/-- Computably normalize an element `a` to an `r`-normal form along a constructive one-step
decision procedure `step` when `r` is terminating. -/
@[constructive_zf]
def normalFormOfStep {r : α → α → Prop} (hterm : Relation.IsTerminating r)
    (step : ∀ a : α, {b : α // r a b} ⊕' Relation.IsNormalForm r a) (a : α) :
    {n : α // Relation.HasNormalForm r a n} :=
  WellFounded.fix (r := flip r) (C := fun x ↦ {n : α // Relation.HasNormalForm r x n}) hterm
    (fun x rec ↦
      match step x with
      | .inl ⟨y, hxy⟩ =>
        let ⟨n, hyn, hn⟩ := rec y hxy
        ⟨n, .head hxy hyn, hn⟩
      | .inr hx => ⟨x, .refl, hx⟩)
    a

/-- Constructive equivalence `Quot r ≃ {n : α // Relation.IsNormalForm r n}` for a terminating
confluent ARS equipped with a constructive one-step reduction-or-normal-form procedure. -/
@[constructive_zf]
def convergentQuotEquivNormalFormsOfStep {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r)
    (step : ∀ a : α, {b : α // r a b} ⊕' Relation.IsNormalForm r a) :
    Quot r ≃ {n : α // Relation.IsNormalForm r n} where
  toFun := Quot.lift
    (fun a ↦ ⟨(normalFormOfStep hterm step a).1, (normalFormOfStep hterm step a).2.2⟩)
    fun a b hab ↦ Subtype.ext <| eq_of_joinable_isNormalForm
      (eqvGen_imp_joinable_of_isConfluent hconf
        (.trans _ a _ (.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen r a _
          (normalFormOfStep hterm step a).2.1))
          (.trans a b _ (Relation.EqvGen.rel a b hab)
            (Relation.EqvGen.reflTransGen_le_eqvGen r b _
              (normalFormOfStep hterm step b).2.1))))
      (normalFormOfStep hterm step a).2.2
      (normalFormOfStep hterm step b).2.2
  invFun n := Quot.mk r n.1
  left_inv q := Quot.inductionOn q fun a ↦
    (quot_mk_eq_of_reflTransGen (normalFormOfStep hterm step a).2.1).symm
  right_inv n := Subtype.ext
    (isNormalForm_reflTransGen_eq n.2 (normalFormOfStep hterm step n.1).2.1).symm

/-- Constructive equivalence `Quot (Relation.EqvGen r) ≃ {n : α // Relation.IsNormalForm r n}`
for a terminating confluent ARS equipped with a constructive one-step reduction-or-normal-form
procedure. -/
@[constructive_zf]
def convergentQuotEqvGenEquivNormalFormsOfStep {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r)
    (step : ∀ a : α, {b : α // r a b} ⊕' Relation.IsNormalForm r a) :
    Quot (Relation.EqvGen r) ≃ {n : α // Relation.IsNormalForm r n} :=
  Equiv.trans (quotEqvGenEquivQuot r) (convergentQuotEquivNormalFormsOfStep hterm hconf step)

/-- Constructively decidable equality on `Quot r` when equality on `r`-normal forms is decidable
and `r` is terminating, confluent, and has a constructive one-step decision procedure. -/
@[constructive_zf]
def decidableEqQuotOfStep {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r)
    (step : ∀ a : α, {b : α // r a b} ⊕' Relation.IsNormalForm r a)
    [DecidableEq {n : α // Relation.IsNormalForm r n}] : DecidableEq (Quot r) :=
  (convergentQuotEquivNormalFormsOfStep hterm hconf step).decidableEq

/-- Constructively decidable equality on `Quot (Relation.EqvGen r)` when equality on `r`-normal
forms is decidable and `r` is terminating, confluent, and has a constructive one-step decision
procedure. -/
@[constructive_zf]
def decidableEqQuotEqvGenOfStep {r : α → α → Prop}
    (hterm : Relation.IsTerminating r) (hconf : Relation.IsConfluent r)
    (step : ∀ a : α, {b : α // r a b} ⊕' Relation.IsNormalForm r a)
    [DecidableEq {n : α // Relation.IsNormalForm r n}] :
    DecidableEq (Quot (Relation.EqvGen r)) :=
  (convergentQuotEqvGenEquivNormalFormsOfStep hterm hconf step).decidableEq

/-- Under weak normalization, any two `r`-invariant functions agreeing on all normal forms agree
everywhere. -/
@[constructive_zf]
theorem eq_of_isWeaklyNormalizing_of_eq_on_normalForm {β : Type v} {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) {f g : α → β}
    (hf : ∀ a b, r a b → f a = f b) (hg : ∀ a b, r a b → g a = g b)
    (hfg : ∀ n, Relation.IsNormalForm r n → f n = g n) : ∀ a, f a = g a := fun a ↦ by
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn a) with ⟨n, han, hn⟩
  exact (eq_of_invariant_reflTransGen hf han).trans
    ((hfg n hn).trans (eq_of_invariant_reflTransGen hg han).symm)

/-- Under `WN` and `UN^=`, any function on normal forms determines a unique normal-form value at
each element. -/
@[constructive_zf]
theorem existsUnique_value_of_isWeaklyNormalizing_of_hasUniqueNormalFormConv {β : Type v}
    {r : α → α → Prop} (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormConv r)
    (φ : {n : α // Relation.IsNormalForm r n} → β) (a : α) :
    ∃! y : β, ∃ (n : α) (hn : Relation.IsNormalForm r n),
      Relation.HasNormalForm r a n ∧ y = φ ⟨n, hn⟩ := by
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn a) with ⟨n, han, hn⟩
  refine ⟨φ ⟨n, hn⟩, ⟨n, hn, ⟨han, hn⟩, rfl⟩, ?_⟩
  rintro y ⟨m, hm, ⟨ham, _⟩, rfl⟩
  have hconv : Relation.EqvGen r m n := .trans m a n
    (.symm a m (Relation.EqvGen.reflTransGen_le_eqvGen r a m ham))
    (Relation.EqvGen.reflTransGen_le_eqvGen r a n han)
  have heq : m = n := (hasUniqueNormalFormConvAt_iff.mp
    (hasUniqueNormalFormConv_iff.mp hun m)) hm n hn hconv
  subst heq; rfl

end ConvergentQuotients

section NewmansLemma

variable {α : Type u}

/-- Constructive local **Newman's Lemma**: if `a` is strongly normalizing and every multi-step
reduct of `a` is locally confluent, then `a` is confluent. -/
@[constructive_zf]
theorem isConfluentAt_of_isStronglyNormalizingAt {r : α → α → Prop} {a : α}
    (hloc : ∀ b, Relation.ReflTransGen r a b → IsLocallyConfluentAt r b)
    (hsn : IsStronglyNormalizingAt r a) : IsConfluentAt r a := by
  rw [isStronglyNormalizingAt_iff] at hsn
  refine @Acc.rec α (flip r)
    (fun x _ ↦ (∀ b, Relation.ReflTransGen r x b → IsLocallyConfluentAt r b) →
      IsConfluentAt r x)
    (fun x _ ih hxloc ↦ isConfluentAt_iff.mpr fun b c hxc hxb ↦ ?_) a hsn hloc
  rcases reflTransGen_cases_head hxc with rfl | ⟨c₁, hxc₁, hc₁c⟩
  · exact ⟨b, hxb, .refl⟩
  · rcases reflTransGen_cases_head hxb with rfl | ⟨b₁, hxb₁, hb₁b⟩
    · exact ⟨c, .refl, hxc⟩
    · rcases isLocallyConfluentAt_iff.mp (hxloc x .refl) b₁ c₁ hxc₁ hxb₁ with ⟨d, hc₁d, hb₁d⟩
      have ihc₁ := ih c₁ hxc₁ fun z hcz ↦ hxloc z (.head hxc₁ hcz)
      rcases isConfluentAt_iff.mp ihc₁ d c hc₁c hc₁d with ⟨e₁, hce₁, hde₁⟩
      have ihb₁ := ih b₁ hxb₁ fun z hbz ↦ hxloc z (.head hxb₁ hbz)
      rcases isConfluentAt_iff.mp ihb₁ e₁ b hb₁b (hb₁d.trans hde₁) with ⟨e, hbe, he₁e⟩
      exact ⟨e, hce₁.trans he₁e, hbe⟩

/-- Constructive global **Newman's Lemma**: every terminating and locally confluent ARS is
confluent. -/
@[constructive_zf]
theorem newmans_lemma {r : α → α → Prop} (hterm : Relation.IsTerminating r)
    (hloc : Relation.IsLocallyConfluent r) : Relation.IsConfluent r :=
  isConfluent_iff_forall_at.mpr fun a ↦
    isConfluentAt_of_isStronglyNormalizingAt
      (fun _ _ ↦ isLocallyConfluent_iff_forall_at.mp hloc _)
      (forall_isStronglyNormalizingAt_iff_isTerminating.mpr hterm a)

/-- Agreement between constructive `newmans_lemma` and
`Relation.isConfluent_of_isTerminating_of_isLocallyConfluent`. -/
theorem newmans_lemma_eq_paperLib {r : α → α → Prop} (hterm : Relation.IsTerminating r)
    (hloc : Relation.IsLocallyConfluent r) :
    newmans_lemma hterm hloc =
      Relation.isConfluent_of_isTerminating_of_isLocallyConfluent hterm hloc := rfl

end NewmansLemma

section Theorem122

variable {α : Type u}

/-- Global confluence implies the global conversion normal form property (`CR(R) → NP^=(R)`). -/
@[constructive_zf]
theorem isConfluent_imp_hasConvNormalFormProp {r : α → α → Prop}
    (hconf : Relation.IsConfluent r) : HasConvNormalFormProp r :=
  hasConvNormalFormProp_iff.mpr fun _ ↦ hasConvNormalFormPropAt_iff.mpr fun _ hnb hab ↦
    let ⟨_, had, hbd⟩ := eqvGen_imp_joinable_of_isConfluent hconf hab
    (isNormalForm_reflTransGen_eq hnb hbd) ▸ had

/-- The global conversion normal form property implies unique normal forms up to conversion
(`NP^=(R) → UN^=(R)`). -/
@[constructive_zf]
theorem hasConvNormalFormProp_imp_hasUniqueNormalFormConv {r : α → α → Prop}
    (hnp : HasConvNormalFormProp r) : HasUniqueNormalFormConv r :=
  hasUniqueNormalFormConv_iff.mpr fun a ↦ hasUniqueNormalFormConvAt_iff.mpr fun hna b hnb hab ↦
    isNormalForm_reflTransGen_eq hna
      (hasConvNormalFormPropAt_iff.mp (hasConvNormalFormProp_iff.mp hnp a) b hnb hab)

/-- Global confluence implies conversion unique normal forms (`CR(R) → UN^=(R)`). -/
@[constructive_zf]
theorem isConfluent_imp_hasUniqueNormalFormConv {r : α → α → Prop}
    (hconf : Relation.IsConfluent r) : HasUniqueNormalFormConv r :=
  hasConvNormalFormProp_imp_hasUniqueNormalFormConv (isConfluent_imp_hasConvNormalFormProp hconf)

/-- Local confluence implies the local reduction normal form property (`CR_a → NP^→_a`). -/
@[constructive_zf]
theorem isConfluentAt_imp_hasRedNormalFormPropAt {r : α → α → Prop} {a : α}
    (hconf : IsConfluentAt r a) : HasRedNormalFormPropAt r a :=
  hasRedNormalFormPropAt_iff.mpr fun b c hnb hac hab ↦
    let ⟨_, hcd, hbd⟩ := isConfluentAt_iff.mp hconf b c hac hab
    (isNormalForm_reflTransGen_eq hnb hbd) ▸ hcd

/-- The local reduction normal form property implies local reduction unique normal forms
(`NP^→_a → UN^→_a`). -/
@[constructive_zf]
theorem hasRedNormalFormPropAt_imp_hasUniqueNormalFormRedAt {r : α → α → Prop} {a : α}
    (hnp : HasRedNormalFormPropAt r a) : HasUniqueNormalFormRedAt r a :=
  hasUniqueNormalFormRedAt_iff.mpr fun b c hnb hnc hac hab ↦
    (isNormalForm_reflTransGen_eq hnc (hasRedNormalFormPropAt_iff.mp hnp b c hnb hac hab)).symm

/-- Global weak normalization and reduction unique normal forms imply global confluence
(`WN(R) ∧ UN^→(R) → CR(R)`). -/
@[constructive_zf]
theorem isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_isConfluent {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormRed r) : Relation.IsConfluent r := by
  intro a b c hab hac
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn b) with ⟨nb, hbnb, hnb⟩
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn c) with ⟨nc, hcnc, hnc⟩
  have heq : nb = nc := hasUniqueNormalFormRedAt_iff.mp (hasUniqueNormalFormRed_iff.mp hun a)
    nb nc hnb hnc (hac.trans hcnc) (hab.trans hbnb)
  exact ⟨nb, hbnb, heq ▸ hcnc⟩

/-- Global weak normalization and conversion unique normal forms imply global confluence
(`WN(R) ∧ UN^=(R) → CR(R)`). -/
@[constructive_zf]
theorem isWeaklyNormalizing_and_hasUniqueNormalFormConv_imp_isConfluent {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormConv r) : Relation.IsConfluent r :=
  isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_isConfluent
    hwn (hasUniqueNormalFormConv_imp_red hun)

@[constructive_zf]
private theorem reflGen_diamond_of_isSubcommutative {r : α → α → Prop}
    (hsub : IsSubcommutative r) {a b c : α}
    (hab : Relation.ReflGen r a b) (hac : Relation.ReflGen r a c) :
    ∃ d, Relation.ReflGen r b d ∧ Relation.ReflGen r c d := by
  cases hab with
  | refl => exact ⟨c, hac, .refl⟩
  | single hab' =>
    cases hac with
    | refl => exact ⟨b, .refl, .single hab'⟩
    | single hac' =>
      exact isSubcommutativeAt_iff.mp (isSubcommutative_iff.mp hsub a) c b hab' hac'

@[constructive_zf]
private theorem subcommutative_strip {r : α → α → Prop} (hsub : IsSubcommutative r)
    {a b c : α} (hab : Relation.ReflGen r a b) (hac : Relation.ReflTransGen r a c) :
    ∃ d, Relation.ReflTransGen r b d ∧ Relation.ReflGen r c d := by
  induction hac generalizing b with
  | refl => exact ⟨b, .refl, hab⟩
  | tail _ hcc' ih =>
    rcases ih hab with ⟨d₁, hbd₁, hcd₁⟩
    rcases reflGen_diamond_of_isSubcommutative hsub (.single hcc') hcd₁ with ⟨d, hc'd, hd₁d⟩
    exact ⟨d, hbd₁.trans hd₁d.to_reflTransGen, hc'd⟩

/-- Global one-step subcommutativity implies global confluence. -/
@[constructive_zf]
theorem isSubcommutative_imp_isConfluent {r : α → α → Prop} (hsub : IsSubcommutative r) :
    Relation.IsConfluent r := by
  intro a b c hab hac
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl⟩
  | tail _ hbb' ih =>
    rcases ih c hac with ⟨d₁, hbd₁, hcd₁⟩
    rcases subcommutative_strip hsub (.single hbb') hbd₁ with ⟨d, hb'd, hd₁d⟩
    exact ⟨d, hb'd, hcd₁.trans hd₁d.to_reflTransGen⟩

/-- Global literal multi-step subcommutativity implies global confluence. -/
@[constructive_zf]
theorem isLiteralSubcommutative_imp_isConfluent {r : α → α → Prop}
    (hlit : IsLiteralSubcommutative r) : Relation.IsConfluent r :=
  isSubcommutative_imp_isConfluent (isSubcommutative_of_literal hlit)

/-- Subject-reduction confluence (`Introduction.tex:61-62`): if `r` is confluent and `P` is closed
under one-step reductions, then the restriction of `r` to `{x : α // P x}` is confluent. -/
@[constructive_zf]
theorem isConfluent_subtype_of_closed {r : α → α → Prop} {P : α → Prop}
    (hconf : Relation.IsConfluent r) (hclosed : ∀ x y, P x → r x y → P y) :
    Relation.IsConfluent (fun x y : {x : α // P x} ↦ r x.1 y.1) := by
  have hrtg : ∀ x y, P x → Relation.ReflTransGen r x y → P y := by
    intro x y hx hxy
    induction hxy with
    | refl => exact hx
    | tail _ hbc ih => exact hclosed _ _ ih hbc
  have hlift : ∀ x y : {x : α // P x},
      Relation.ReflTransGen (fun u v : {x : α // P x} ↦ r u.1 v.1) x y →
        Relation.ReflTransGen r x.1 y.1 := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail hbc
  have hdown : ∀ (x : {x : α // P x}) (d : α), Relation.ReflTransGen r x.1 d →
      ∃ hd : P d, Relation.ReflTransGen (fun u v : {x : α // P x} ↦ r u.1 v.1) x ⟨d, hd⟩ := by
    intro x d hxd
    induction hxd with
    | refl => exact ⟨x.2, .refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hxb⟩ := ih
      exact ⟨hclosed b c hb hbc, hxb.tail hbc⟩
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := hconf a.1 b.1 c.1 (hlift a b hab) (hlift a c hac)
  obtain ⟨hd, hbd'⟩ := hdown b d hbd
  obtain ⟨_, hcd'⟩ := hdown c d hcd
  exact ⟨⟨d, hd⟩, hbd', hcd'⟩

end Theorem122

section Theorem123

variable {α : Type u}

@[constructive_zf]
private theorem le_of_reflTransGen_of_inc {r : α → α → Prop} {f : α → ℕ}
    (hf : ∀ a b, r a b → f a < f b) {a b : α} (hab : Relation.ReflTransGen r a b) :
    f a ≤ f b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | tail _ hbc ih => exact Nat.le_trans ih (Nat.le_of_lt (hf _ _ hbc))

@[constructive_zf]
private theorem add_le_of_isIncreasingSeq_of_inc {r : α → α → Prop} {f : α → ℕ}
    (hf : ∀ a b, r a b → f a < f b) {s : ℕ → α} (hs : IsIncreasingSeq r s) :
    ∀ i : ℕ, f (s 0) + i ≤ f (s i)
  | 0 => Nat.le_refl _
  | i + 1 => Nat.le_trans (Nat.succ_le_succ (add_le_of_isIncreasingSeq_of_inc hf hs i))
      (hf _ _ ((isIncreasingSeq_iff.mp hs) i))

@[constructive_zf]
private theorem isSeqBound_normalForm_of_wn_un_red {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormRed r) {s : ℕ → α}
    (hs : IsIncreasingSeq r s) {n : α} (hs0n : Relation.ReflTransGen r (s 0) n)
    (hn : Relation.IsNormalForm r n) : IsSeqBound r s n := by
  refine isSeqBound_iff.mpr fun i ↦ ?_
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn (s i)) with ⟨m, hsim, hm⟩
  have hs0m : Relation.ReflTransGen r (s 0) m :=
    (hs.reflTransGen_of_le (Nat.zero_le i)).trans hsim
  have heq : n = m :=
    hasUniqueNormalFormRedAt_iff.mp (hasUniqueNormalFormRed_iff.mp hun (s 0))
      n m hn hm hs0m hs0n
  exact heq ▸ hsim

/-- Global weak normalization and reduction unique normal forms imply the boundedness property
(`WN(R) ∧ UN^→(R) → BP(R)`). -/
@[constructive_zf]
theorem isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_bp {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormRed r) :
    HasBoundednessProperty r := by
  refine hasBoundednessProperty_iff.mpr fun s hs ↦ isBoundedSeq_iff.mpr ?_
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn (s 0)) with ⟨n, hs0n, hn⟩
  exact ⟨n, isSeqBound_normalForm_of_wn_un_red hwn hun hs hs0n hn⟩

/-- Global weak normalization and conversion unique normal forms imply the boundedness property
(`WN(R) ∧ UN^=(R) → BP(R)`). -/
@[constructive_zf]
theorem isWeaklyNormalizing_and_hasUniqueNormalFormConv_imp_bp {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hun : HasUniqueNormalFormConv r) :
    HasBoundednessProperty r :=
  isWeaklyNormalizing_and_hasUniqueNormalFormRed_imp_bp hwn (hasUniqueNormalFormConv_imp_red hun)

/-- Under `WN(R)`, `UN^=(R)`, and `RP(R)`, no infinite `r`-increasing sequence exists. -/
@[constructive_zf]
theorem iiSeq {r : α → α → Prop} (hwn : IsWeaklyNormalizing r)
    (hun : HasUniqueNormalFormConv r) (hrp : HasRecurrenceProperty r) :
    ∀ s : ℕ → α, IsIncreasingSeq r s → False := by
  intro s hs
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn (s 0)) with ⟨n, hs0n, hn⟩
  have hbn : IsSeqBound r s n :=
    isSeqBound_normalForm_of_wn_un_red hwn (hasUniqueNormalFormConv_imp_red hun) hs hs0n hn
  obtain ⟨i, hi⟩ := hasRecurrenceProperty_iff.mp hrp s hs (isBoundedSeq_iff.mpr ⟨n, hbn⟩)
  exact hn (s (i + 1)) ((isNormalForm_reflTransGen_eq hn (hi n (isSeqBound_iff.mp hbn i))) ▸
    (isIncreasingSeq_iff.mp hs) i)

/-- Under `WN(R)`, `UN^=(R)`, and `RP(R)`, no sequence is `(flip r)`-decreasing. -/
@[constructive_zf]
theorem iiSeq_decreasing {r : α → α → Prop} (hwn : IsWeaklyNormalizing r)
    (hun : HasUniqueNormalFormConv r) (hrp : HasRecurrenceProperty r) :
    ∀ s : ℕ → α, ¬ IsDecreasingSeq (flip r) s :=
  fun s hs ↦ iiSeq hwn hun hrp s (isIncreasingSeq_iff.mpr (isDecreasingSeq_iff.mp hs))

/-- Constructively, `BP(R)` and `Inc(R)` rule out all `r`-increasing sequences. -/
@[constructive_zf]
theorem hasBoundednessProperty_and_isIncreasingRel_imp_not_increasingSeq {r : α → α → Prop}
    (hbp : HasBoundednessProperty r) (hinc : IsIncreasingRel r) :
    ∀ s : ℕ → α, ¬ IsIncreasingSeq r s := by
  rcases isIncreasingRel_iff.mp hinc with ⟨f, hf⟩
  intro s hs
  rcases isBoundedSeq_iff.mp (hasBoundednessProperty_iff.mp hbp s hs) with ⟨b, hb⟩
  have h1 := add_le_of_isIncreasingSeq_of_inc hf hs (f b + 1)
  have h2 := le_of_reflTransGen_of_inc hf (isSeqBound_iff.mp hb (f b + 1))
  omega

/-- Classical termination criterion from boundedness and an increasing size function:
`BP(R) ∧ Inc(R) → SN(R)`. -/
theorem hasBoundednessProperty_and_isIncreasingRel_imp_isTerminating {r : α → α → Prop}
    (hbp : HasBoundednessProperty r) (hinc : IsIncreasingRel r) : Relation.IsTerminating r := by
  classical
  refine WellFounded.intro fun a ↦ Classical.byContradiction fun hna ↦ ?_
  have hstep : ∀ x : α, ¬ Acc (flip r) x → ∃ y : α, r x y ∧ ¬ Acc (flip r) y := fun x hnx ↦
    Classical.byContradiction fun hnex ↦
      hnx (Acc.intro x fun y hxy ↦ Classical.byContradiction fun hny ↦ hnex ⟨y, hxy, hny⟩)
  let seq : ℕ → {x : α // ¬ Acc (flip r) x} := Nat.rec ⟨a, hna⟩ fun _ x ↦
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).2⟩
  exact hasBoundednessProperty_and_isIncreasingRel_imp_not_increasingSeq hbp hinc
    (fun k ↦ (seq k).1)
    (isIncreasingSeq_iff.mpr fun k ↦ (Classical.choose_spec (hstep (seq k).1 (seq k).2)).1)

/-- Constructive termination criterion from local confluence, weak normalization, and an
increasing size function: `WCR(R) ∧ WN(R) ∧ Inc(R) → SN(R)`. -/
@[constructive_zf]
theorem isLocallyConfluent_and_wn_and_isIncreasingRel_imp_isTerminating {r : α → α → Prop}
    (hwcr : Relation.IsLocallyConfluent r) (hwn : IsWeaklyNormalizing r)
    (hinc : IsIncreasingRel r) : Relation.IsTerminating r := by
  rcases isIncreasingRel_iff.mp hinc with ⟨f, hf⟩
  have hacc_nf : ∀ (n : α), Relation.IsNormalForm r n →
      ∀ (d : ℕ) (x : α), Relation.ReflTransGen r x n → f n - f x ≤ d → Acc (flip r) x := by
    intro n hn d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hxn hd
      rcases reflTransGen_cases_head hxn with rfl | ⟨z, hxz, hzn⟩
      · exact Acc.intro x fun y hxy ↦ False.elim (hn y hxy)
      · have hfz_le : f z ≤ f n := le_of_reflTransGen_of_inc hf hzn
        have hfx_lt : f x < f z := hf x z hxz
        have hconf_z : IsConfluentAt r z := isConfluentAt_of_isStronglyNormalizingAt
          (fun _ _ ↦ isLocallyConfluent_iff_forall_at.mp hwcr _)
          (isStronglyNormalizingAt_iff.mpr (ih (f n - f z) (by omega) z hzn (Nat.le_refl _)))
        refine Acc.intro x fun y hxy ↦ ?_
        rcases hwcr x y z hxy hxz with ⟨u, hyu, hzu⟩
        rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn u) with ⟨m, hum, hm⟩
        have hmn : m = n := eq_of_joinable_isNormalForm
          (isConfluentAt_iff.mp hconf_z n m (hzu.trans hum) hzn) hm hn
        have hyn : Relation.ReflTransGen r y n := hyu.trans (hmn ▸ hum)
        have hfy_le : f y ≤ f n := le_of_reflTransGen_of_inc hf hyn
        have hfx_lt_y : f x < f y := hf x y hxy
        exact ih (f n - f y) (by omega) y hyn (Nat.le_refl _)
  refine WellFounded.intro fun a ↦ ?_
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn a) with ⟨n, han, hn⟩
  exact hacc_nf n hn (f n - f a) a han (Nat.le_refl _)

private theorem exists_adjacent_not_sn_sn {r : α → α → Prop} (hdec : DecSN r)
    {x n : α} (hn : Relation.IsNormalForm r n)
    (hx : ¬ IsStronglyNormalizingAt r x) (hxn : Relation.ReflTransGen r x n) :
    ∃ (l : List α) (u v : α),
      List.IsChain r (x :: l) ∧ l.foldl (fun _ z ↦ z) x = u ∧ ¬ IsStronglyNormalizingAt r u ∧
        r u v ∧ IsStronglyNormalizingAt r v ∧ Relation.ReflTransGen r v n := by
  revert hx
  induction hxn using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hx ↦ False.elim (hx (isStronglyNormalizingAt_of_isNormalForm hn))
  | head hxy hyn ih =>
    intro hx
    rcases decSN_iff.mp hdec _ with hy | hny
    · exact ⟨[], _, _, List.isChain_singleton _, rfl, hx, hxy, hy, hyn⟩
    · rcases ih hny with ⟨l, u, v, hl, hlast, hu, huv, hv, hvn⟩
      exact ⟨_ :: l, u, v, List.IsChain.cons_of_ne_nil (List.cons_ne_nil _ l) hl hxy,
        hlast, hu, huv, hv, hvn⟩

/-- Refined termination criterion using weak recurrence and decidable strong normalization:
`WN(R) → WCR(R) → RP^-(R) → dec(SN) → SN(R)`. -/
theorem iii {r : α → α → Prop} (hwn : IsWeaklyNormalizing r)
    (hwcr : Relation.IsLocallyConfluent r) (hrpm : HasWeakRecurrenceProperty r)
    (hdec : DecSN r) : Relation.IsTerminating r := by
  classical
  refine WellFounded.intro fun a ↦ Classical.byContradiction fun hna ↦ ?_
  have ha : ¬ IsStronglyNormalizingAt r a := fun h ↦ hna (isStronglyNormalizingAt_iff.mp h)
  rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn a) with ⟨n, han, hn⟩
  have hblock : ∀ x : α, ¬ IsStronglyNormalizingAt r x → Relation.ReflTransGen r x n →
      ∃ (y : α) (l : List α),
        r x y ∧ List.IsChain r (y :: l) ∧
          ¬ IsStronglyNormalizingAt r (l.foldl (fun _ z ↦ z) y) ∧
          Relation.ReflTransGen r (l.foldl (fun _ z ↦ z) y) n := by
    intro x hx hxn
    obtain ⟨l, u, v, hxu, hlast, hu, huv, hv, hvn⟩ := exists_adjacent_not_sn_sn hdec hn hx hxn
    have hw_ex : ∃ w : α, r u w ∧ ¬ IsStronglyNormalizingAt r w :=
      Classical.byContradiction fun hnex ↦ hu (isStronglyNormalizingAt_iff_forall.mpr fun w huw ↦
        Classical.byContradiction fun hnw ↦ hnex ⟨w, huw, hnw⟩)
    rcases hw_ex with ⟨w, huw, hnw⟩
    rcases hwcr u v w huv huw with ⟨d, hvd, hwd⟩
    rcases isWeaklyNormalizingAt_iff.mp (isWeaklyNormalizing_iff.mp hwn d) with ⟨m, hdm, hm⟩
    have hconf_v : IsConfluentAt r v := isConfluentAt_of_isStronglyNormalizingAt
      (fun _ _ ↦ isLocallyConfluent_iff_forall_at.mp hwcr _) hv
    have hmn : m = n := eq_of_joinable_isNormalForm
      (isConfluentAt_iff.mp hconf_v n m (hvd.trans hdm) hvn) hm hn
    rcases isChain_snoc_exists hxu hlast huw with ⟨y, l', hxy, hl', hlast'⟩
    exact ⟨y, l', hxy, hl', hlast' ▸ hnw, hlast' ▸ hwd.trans (hmn ▸ hdm)⟩
  let State := Σ' (cur : α) (rest : List α),
    List.IsChain r (cur :: rest) ∧ ¬ IsStronglyNormalizingAt r (rest.foldl (fun _ z ↦ z) cur) ∧
      Relation.ReflTransGen r (rest.foldl (fun _ z ↦ z) cur) n
  let step : State → State
    | ⟨_, y :: ys, hch, hnsn, htn⟩ => ⟨y, ys, List.IsChain.tail hch, hnsn, htn⟩
    | ⟨cur, [], _, hnsn, htn⟩ =>
      let h := hblock cur hnsn htn
      ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
        (Classical.choose_spec (Classical.choose_spec h)).2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2.2⟩
  let seq : ℕ → State := Nat.rec ⟨a, [], List.isChain_singleton a, ha, han⟩ fun _ st ↦ step st
  let s : ℕ → α := fun k ↦ (seq k).1
  have hinc : IsIncreasingSeq r s := isIncreasingSeq_iff.mpr fun k ↦ by
    change r (seq k).1 (step (seq k)).1
    rcases seq k with ⟨cur, rest, hch, hnsn, htn⟩
    cases rest with
    | cons y ys => exact (List.isChain_cons.mp hch).1 y rfl
    | nil => exact (Classical.choose_spec (Classical.choose_spec (hblock cur hnsn htn))).1
  have hbound : IsSeqBound r s n := isSeqBound_iff.mpr fun k ↦
    (reflTransGen_of_isChain (seq k).2.2.1).trans (seq k).2.2.2.2
  obtain ⟨i, hi⟩ := hasWeakRecurrenceProperty_iff.mp hrpm s n hinc hbound
  exact hn (s (i + 1)) ((isNormalForm_reflTransGen_eq hn hi) ▸ (isIncreasingSeq_iff.mp hinc) i)

/-- Classical termination criterion from weak normalization, local confluence, and the weak
recurrence property (`WN(R) → WCR(R) → RP^-(R) → SN(R)`). -/
theorem isTerminating_of_isLocallyConfluent_of_wn_of_rpm {r : α → α → Prop}
    (hwn : IsWeaklyNormalizing r) (hwcr : Relation.IsLocallyConfluent r)
    (hrpm : HasWeakRecurrenceProperty r) : Relation.IsTerminating r :=
  iii hwn hwcr hrpm (decSN_iff.mpr fun _ ↦ Classical.em _)

/-- The global cofinality property implies global confluence (`CP(R) → CR(R)`). -/
@[constructive_zf]
theorem hasCofinalityProperty_imp_isConfluent {r : α → α → Prop}
    (hcp : HasCofinalityProperty r) : Relation.IsConfluent r := by
  intro a b c hab hac
  rcases hasCofinalityAt_iff.mp (hasCofinalityProperty_iff.mp hcp a) with ⟨s, _, hs, hcof⟩
  obtain ⟨i, hbi⟩ := hcof b hab; obtain ⟨j, hcj⟩ := hcof c hac
  exact ⟨s (max i j), hbi.trans (hs.reflTransGen_of_le (Nat.le_max_left i j)),
    hcj.trans (hs.reflTransGen_of_le (Nat.le_max_right i j))⟩

private theorem exists_reflInc_of_reflTransGen_seq {r : α → α → Prop} (c : ℕ → α)
    (hc_step : ∀ k, Relation.ReflTransGen r (c k) (c (k + 1))) :
    ∃ s : ℕ → α, s 0 = c 0 ∧ IsReflIncreasingSeq r s ∧ ∀ k, ∃ i, s i = c k := by
  classical
  let State := Σ' (st : ℕ) (cur : α) (rest : List α),
    List.IsChain r (cur :: rest) ∧ rest.foldl (fun _ z ↦ z) cur = c st
  let step : State → State
    | ⟨st, _, y :: ys, hch, hlast⟩ => ⟨st, y, ys, List.IsChain.tail hch, hlast⟩
    | ⟨st, _, [], _, _⟩ =>
      let h := exists_reflStep_isChain (hc_step st)
      ⟨st + 1, Classical.choose h, Classical.choose (Classical.choose_spec h),
        (Classical.choose_spec (Classical.choose_spec h)).2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2⟩
  let seq : ℕ → State :=
    Nat.rec ⟨0, c 0, [], List.isChain_singleton (c 0), rfl⟩ fun _ st ↦ step st
  let s : ℕ → α := fun i ↦ (seq i).2.1
  have hs_inc : IsReflIncreasingSeq r s := isReflIncreasingSeq_iff.mpr fun i ↦ by
    change Relation.ReflGen r (seq i).2.1 (step (seq i)).2.1
    rcases seq i with ⟨st, cur, rest, hch, hlast⟩
    cases rest with
    | cons y ys => exact .single ((List.isChain_cons.mp hch).1 y rfl)
    | nil =>
      change cur = c st at hlast
      change Relation.ReflGen r cur (Classical.choose (exists_reflStep_isChain (hc_step st)))
      rw [hlast]
      exact (Classical.choose_spec
        (Classical.choose_spec (exists_reflStep_isChain (hc_step st)))).1
  have hdrain : ∀ (m i st : ℕ), (seq i).1 = st → (seq i).2.2.1.length = m →
      (seq (i + m)).1 = st ∧ (seq (i + m)).2.2.1 = [] := by
    intro m; induction m with
    | zero => exact fun i st hist hlen ↦ ⟨hist, List.length_eq_zero_iff.mp hlen⟩
    | succ m ih =>
      intro i st hist hlen
      have hnxt : seq (i + 1) = step (seq i) := rfl
      rcases hseq : seq i with ⟨st0, cur0, rest0, hch0, hlast0⟩; rw [hseq] at hist hlen
      cases rest0 with
      | nil => cases hlen
      | cons y ys =>
        have hres := ih (i + 1) st (by rw [hnxt, hseq]; exact hist)
          (by rw [hnxt, hseq]; simpa using hlen)
        rwa [Nat.add_right_comm i 1 m, Nat.add_assoc] at hres
  have hreach : ∀ k, ∃ i, (seq i).1 = k ∧ (seq i).2.2.1 = [] := by
    intro k; induction k with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨i, hi_st, hi_rest⟩
      have hst1 : (seq (i + 1)).1 = k + 1 := by
        change (step (seq i)).1 = k + 1
        rcases hseq : seq i with ⟨st, cur, rest, hch, hlast⟩; rw [hseq] at hi_st hi_rest
        subst hi_st; subst hi_rest; rfl
      exact ⟨i + 1 + (seq (i + 1)).2.2.1.length, hdrain _ (i + 1) (k + 1) hst1 rfl⟩
  refine ⟨s, rfl, hs_inc, fun k ↦ ?_⟩
  obtain ⟨i, hist, hirest⟩ := hreach k
  refine ⟨i, ?_⟩
  change (seq i).2.1 = c k
  rcases hseqi : seq i with ⟨st, cur, rest, hch, hlast⟩
  rw [hseqi] at hist hirest; dsimp only at hist hirest hlast
  rw [hirest] at hlast; rw [← hist]; exact hlast

/-- On a countable carrier, every confluent ARS satisfies the cofinality property (`CP(R)`). -/
theorem countable_isConfluent_imp_hasCofinalityProperty {r : α → α → Prop}
    [Countable α] (hconf : Relation.IsConfluent r) : HasCofinalityProperty r := by
  classical
  refine hasCofinalityProperty_iff.mpr fun x ↦ ?_
  have : Nonempty α := ⟨x⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  have hstep : ∀ (k : ℕ) (u : α), Relation.ReflTransGen r x u →
      ∃ v, Relation.ReflTransGen r u v ∧
        (Relation.ReflTransGen r x (e k) → Relation.ReflTransGen r (e k) v) := by
    intro k u hxu
    by_cases hxe : Relation.ReflTransGen r x (e k)
    · rcases hconf x u (e k) hxu hxe with ⟨d, hud, hed⟩; exact ⟨d, hud, fun _ ↦ hed⟩
    · exact ⟨u, .refl, fun h ↦ absurd h hxe⟩
  let cSig : ℕ → {u : α // Relation.ReflTransGen r x u} := Nat.rec ⟨x, .refl⟩ fun k cur ↦
    ⟨Classical.choose (hstep k cur.1 cur.2),
      cur.2.trans (Classical.choose_spec (hstep k cur.1 cur.2)).1⟩
  let c : ℕ → α := fun k ↦ (cSig k).1
  have hc_step : ∀ k, Relation.ReflTransGen r (c k) (c (k + 1)) := fun k ↦
    (Classical.choose_spec (hstep k (cSig k).1 (cSig k).2)).1
  obtain ⟨s, hs0, hs_inc, hsc⟩ := exists_reflInc_of_reflTransGen_seq c hc_step
  refine hasCofinalityAt_iff.mpr ⟨s, hs0, hs_inc, fun y hxy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he y
  obtain ⟨i, hsi⟩ := hsc (k + 1)
  exact ⟨i, hsi ▸ (Classical.choose_spec (hstep k (cSig k).1 (cSig k).2)).2 hxy⟩

/-- On a countable carrier, global confluence is equivalent to the cofinality property
(`CR(R) ↔ CP(R)`). -/
theorem countable_isConfluent_iff_hasCofinalityProperty {r : α → α → Prop} [Countable α] :
    Relation.IsConfluent r ↔ HasCofinalityProperty r :=
  ⟨countable_isConfluent_imp_hasCofinalityProperty, hasCofinalityProperty_imp_isConfluent⟩

private theorem not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro h; obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hf (fun n ↦ !(f n n)); have hk' := congrFun hk k
  cases hkk : f k k <;> simp [hkk] at hk'

/-- Countability is necessary for `CR(R) → CP(R)`, witnessed by strict inclusion `(· ⊂ ·)` on
`Finset (ℕ → Bool)`. -/
theorem exists_isConfluent_not_hasCofinalityProperty :
    ∃ (α : Type) (r : α → α → Prop), Relation.IsConfluent r ∧ ¬ HasCofinalityProperty r := by
  classical
  let α : Type := Finset (ℕ → Bool)
  let r : α → α → Prop := fun a b ↦ a ⊂ b
  have hsub : ∀ {a b : α}, Relation.ReflTransGen r a b → a ⊆ b := fun hab ↦ by
    induction hab with
    | refl => exact Finset.Subset.refl _
    | tail _ hbc ih => exact ih.trans hbc.1
  have hconf : Relation.IsConfluent r := fun a b c _ _ ↦ ⟨b ∪ c,
    if hbe : b ∪ c = b then by rw [hbe] else .single ⟨Finset.subset_union_left,
      fun h ↦ hbe (Finset.Subset.antisymm h Finset.subset_union_left)⟩,
    if hce : b ∪ c = c then by rw [hce] else .single ⟨Finset.subset_union_right,
      fun h ↦ hce (Finset.Subset.antisymm h Finset.subset_union_right)⟩⟩
  refine ⟨α, r, hconf, fun hcp ↦ ?_⟩
  rcases hasCofinalityAt_iff.mp (hasCofinalityProperty_iff.mp hcp (∅ : α)) with ⟨s, _, _, hcof⟩
  have hcu : (⋃ i : ℕ, (s i : Set (ℕ → Bool))).Countable :=
    Set.countable_iUnion fun i ↦ (s i).countable_toSet
  have hex : ∃ x : ℕ → Bool, x ∉ ⋃ i : ℕ, (s i : Set (ℕ → Bool)) := by
    by_contra hno
    exact not_countable_nat_to_bool (Set.countable_univ_iff.mp
      ((by ext x; simp only [Set.mem_univ, iff_true]
           exact Classical.byContradiction fun hx ↦ hno ⟨x, hx⟩ :
        (⋃ i : ℕ, (s i : Set (ℕ → Bool))) = Set.univ) ▸ hcu))
  rcases hex with ⟨x, hx⟩
  obtain ⟨i, hxi⟩ := hcof {x} (.single ⟨Finset.empty_subset {x},
    fun h ↦ (Finset.notMem_empty x) (h (Finset.mem_singleton_self x))⟩)
  exact hx (Set.mem_iUnion.mpr ⟨i, (hsub hxi) (Finset.mem_singleton_self x)⟩)

end Theorem123

end Papers.arxiv_2603_10936
