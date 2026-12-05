module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernardo Alonso, "Four Paradoxes and a
   Proof Assistant: Burali-Forti, Diaconescu, Reynolds, and Hurkens in the coq-paradoxes
   library", arXiv:2605.27633, https://arxiv.org/abs/2605.27633. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Shared Well-Foundedness Machinery (`Logics.v`)

This module formalizes Section 2 (`sec:shared`, `main.tex:84–111`) of `arXiv:2605.27633`,
corresponding to `Logics.v` in `coq-paradoxes`.

We use Lean's canonical core carriers `Acc`, `WellFounded`, and `InvImage` directly (matching
Coq's `ACC`, `WF`, and `Rof`), proving irreflexivity of accessible elements (`acc_nonreflexive`)
and well-foundedness preservation under inverse images (`acc_invImage`, `wf_invImage`)
constructively with zero axioms.

## Main results

- `Papers.arxiv_2605_27633.acc_nonreflexive`: No `Acc`-accessible element is reflexively related
  to itself (`ACC_nonreflexive`, `main.tex:103–106`).
- `Papers.arxiv_2605_27633.wf_nonreflexive`: Every well-founded relation is irreflexive.
- `Papers.arxiv_2605_27633.acc_invImage`: Accessibility pulls back along `InvImage R f`.
- `Papers.arxiv_2605_27633.wf_invImage`: Well-foundedness pulls back along `InvImage R f`
  (`main.tex:110`).
-/

public section

namespace Papers.arxiv_2605_27633

universe u v

/-- Accessibility predicate (`ACC` in `Logics.v`, `main.tex:91–94`), realized directly by Lean's
canonical inductive accessibility predicate `Acc`. -/
public abbrev AccRel {A : Type u} (R : A → A → Prop) : A → Prop := Acc R

/-- Well-foundedness predicate (`WF` in `Logics.v`, `main.tex:98`), realized directly by Lean's
canonical `WellFounded`. -/
public abbrev WFRel {A : Type u} (R : A → A → Prop) : Prop := WellFounded R

/-- Inverse-image relation (`Rof` in `Logics.v`, `main.tex:110`), realized directly by Lean's
canonical `InvImage`. -/
public abbrev InvRel {A : Type u} {B : Type v} (R : B → B → Prop) (f : A → B) : A → A → Prop :=
  InvImage R f

/-- No accessible element is reflexively related to itself (`ACC_nonreflexive` in `Logics.v`,
`main.tex:103–106`). Proved directly by induction on the accessibility derivation. -/
public theorem acc_nonreflexive {A : Type u} {R : A → A → Prop} {x : A}
    (hacc : Acc R x) (hrr : R x x) : False := by
  induction hacc with
  | intro y _ ih => exact ih y hrr hrr

/-- Every well-founded relation is irreflexive. -/
public theorem wf_nonreflexive {A : Type u} {R : A → A → Prop}
    (hwf : WellFounded R) (x : A) (hrr : R x x) : False :=
  acc_nonreflexive (hwf.apply x) hrr

/-- Accessibility is preserved under taking the inverse image `InvImage R f` (`main.tex:110`). -/
public theorem acc_invImage {A : Type u} {B : Type v} {R : B → B → Prop} (f : A → B) {x : A}
    (hacc : Acc R (f x)) : Acc (InvImage R f) x := by
  generalize hy : f x = y at hacc
  induction hacc generalizing x with
  | intro z _ ih =>
    subst hy
    exact Acc.intro x fun w hw ↦ ih (f w) hw rfl

/-- Well-foundedness is preserved under taking the inverse image `InvImage R f`
(`WF B R → WF A Rof` in `Logics.v`, `main.tex:110`). -/
public theorem wf_invImage {A : Type u} {B : Type v} {R : B → B → Prop} (f : A → B)
    (hwf : WellFounded R) : WellFounded (InvImage R f) :=
  InvImage.wf f hwf

/-- Non-degenerate ground witness: strict order on `Nat` is well-founded, and its inverse image
along `Int.natAbs : Int → Nat` is a well-founded relation on `Int`. -/
public theorem wf_invImage_natAbs_witness :
    WellFounded (InvImage (· < · : Nat → Nat → Prop) Int.natAbs) :=
  wf_invImage Int.natAbs Nat.lt_wfRel.wf

end Papers.arxiv_2605_27633

end
