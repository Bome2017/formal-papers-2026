module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Trélat, Matteo Pouillat, "ZFLean: a
   framework for set-level mathematics in Lean", arXiv:2604.24195,
   https://arxiv.org/abs/2604.24195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24195.Booleans
public import Papers.arxiv_2604_24195.Pairs

/-!
# Set-Theoretic Coproducts (`ZFSum`) and Options (`ZFOption`)

This module formalizes the set-theoretic disjoint union (coproduct) and option constructions and
their type-level bridges from Sections 4.1 and 4.2 of Vincent Trélat and Matteo Pouillat,
"ZFLean: a framework for set-level mathematics in Lean" (`arXiv:2604.24195`).

## Main definitions

* `Papers.arxiv_2604_24195.zfSumSet`: the disjoint union set
  $(\{\bot\} \times A) \cup (\{\top\} \times B)$.
* `Papers.arxiv_2604_24195.ZFSum`: the subtype
  $\{ x : \mathsf{ZFSet} // x \in (\{\bot\} \times A) \cup (\{\top\} \times B) \}$, with
  canonical injections `ZFSum.inl`, `ZFSum.inr`, and eliminator `ZFSum.casesOn`.
* `Papers.arxiv_2604_24195.ZFOption`: the option type `ZFSum {∅} A`, with `ZFOption.none`,
  `ZFOption.some`, and eliminator `ZFOption.casesOn`.

## Main results

* `Papers.arxiv_2604_24195.zfSumEquivSum`: equivalence
  `ZFSum A B ≃ { x // x ∈ A } ⊕ { y // y ∈ B }`.
* `Papers.arxiv_2604_24195.zfOptionEquivOption`: equivalence
  `ZFOption A ≃ Option { x // x ∈ A }`.
-/

public section

namespace Papers.arxiv_2604_24195

open scoped ZFSet

universe u v

/-- Disjoint union set $(\{\bot\} \times A) \cup (\{\top\} \times B)$ (Section 4.1). -/
def zfSumSet (A B : ZFSet.{u}) : ZFSet.{u} :=
  ({zfBoolFalse} : ZFSet.{u}).prod A ∪ ({zfBoolTrue} : ZFSet.{u}).prod B

/-- Set-theoretic sum (coproduct) type $A \uplus B$ (Section 4.1 Definition). -/
@[expose]
def ZFSum (A B : ZFSet.{u}) : Type (u + 1) :=
  { x : ZFSet.{u} // x ∈ zfSumSet A B }

namespace ZFSum

/-- Extensionality for `ZFSum`. -/
@[ext]
theorem ext {A B : ZFSet.{u}} {x y : ZFSum A B} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Left canonical injection $\mathsf{inl} : A \to A \uplus B$. -/
def inl {A B : ZFSet.{u}} (a : { x : ZFSet.{u} // x ∈ A }) : ZFSum A B :=
  ⟨zfBoolFalse.pair a.1, ZFSet.mem_union.mpr (Or.inl
    (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, a.2⟩))⟩

/-- Right canonical injection $\mathsf{inr} : B \to A \uplus B$. -/
def inr {A B : ZFSet.{u}} (b : { y : ZFSet.{u} // y ∈ B }) : ZFSum A B :=
  ⟨zfBoolTrue.pair b.1, ZFSet.mem_union.mpr (Or.inr
    (ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, b.2⟩))⟩

/-- Injectivity of `ZFSum.inl`. -/
theorem inl_injective {A B : ZFSet.{u}} : Function.Injective (@inl A B) := by
  intro a₁ a₂ h
  apply Subtype.ext
  exact (ZFSet.pair_inj.mp (congrArg Subtype.val h)).2

/-- Injectivity of `ZFSum.inr`. -/
theorem inr_injective {A B : ZFSet.{u}} : Function.Injective (@inr A B) := by
  intro b₁ b₂ h
  apply Subtype.ext
  exact (ZFSet.pair_inj.mp (congrArg Subtype.val h)).2

/-- Images of `ZFSum.inl` and `ZFSum.inr` are disjoint. -/
theorem inl_ne_inr {A B : ZFSet.{u}}
    (a : { x : ZFSet.{u} // x ∈ A }) (b : { y : ZFSet.{u} // y ∈ B }) :
    inl (B := B) a ≠ inr (A := A) b := fun h ↦
  zfBoolFalse_ne_zfBoolTrue (ZFSet.pair_inj.mp (congrArg Subtype.val h)).1

/-- Every element of `ZFSum A B` lies in the image of `inl` or `inr`. -/
theorem eq_inl_or_eq_inr {A B : ZFSet.{u}} (z : ZFSum A B) :
    (∃ a : { x : ZFSet.{u} // x ∈ A }, z = inl a) ∨
    (∃ b : { y : ZFSet.{u} // y ∈ B }, z = inr b) := by
  rcases ZFSet.mem_union.mp z.2 with h | h
  · obtain ⟨t, ht, a, ha, hpair⟩ := ZFSet.mem_prod.mp h
    rw [ZFSet.mem_singleton.mp ht] at hpair
    exact Or.inl ⟨⟨a, ha⟩, ZFSum.ext hpair⟩
  · obtain ⟨t, ht, b, hb, hpair⟩ := ZFSet.mem_prod.mp h
    rw [ZFSet.mem_singleton.mp ht] at hpair
    exact Or.inr ⟨⟨b, hb⟩, ZFSum.ext hpair⟩

/-- Case eliminator for `ZFSum`. -/
@[cases_eliminator]
noncomputable def casesOn {A B : ZFSet.{u}} {motive : ZFSum A B → Sort v} (z : ZFSum A B)
    (inl : ∀ a : { x : ZFSet.{u} // x ∈ A }, motive (ZFSum.inl a))
    (inr : ∀ b : { y : ZFSet.{u} // y ∈ B }, motive (ZFSum.inr b)) : motive z :=
  let _ : Decidable (fst z.1 = zfBoolFalse) := Classical.propDecidable _
  if h : fst z.1 = zfBoolFalse then
    have hmem : z.1 ∈ ({zfBoolFalse} : ZFSet.{u}).prod A := by
      rcases ZFSet.mem_union.mp z.2 with hl | hr
      · exact hl
      · exfalso
        have hfst := ZFSet.mem_singleton.mp (fst_mem_of_mem_prod hr)
        exact zfBoolFalse_ne_zfBoolTrue (h.symm.trans hfst)
    have hsnd : snd z.1 ∈ A := snd_mem_of_mem_prod hmem
    have heq : ZFSum.inl ⟨snd z.1, hsnd⟩ = z := by
      apply ZFSum.ext
      calc zfBoolFalse.pair (snd z.1) = (fst z.1).pair (snd z.1) := by rw [h]
        _ = z.1 := (pair_eta hmem).symm
    heq ▸ inl ⟨snd z.1, hsnd⟩
  else
    have hmem : z.1 ∈ ({zfBoolTrue} : ZFSet.{u}).prod B := by
      rcases ZFSet.mem_union.mp z.2 with hl | hr
      · exact (h (ZFSet.mem_singleton.mp (fst_mem_of_mem_prod hl))).elim
      · exact hr
    have hfst : fst z.1 = zfBoolTrue := ZFSet.mem_singleton.mp (fst_mem_of_mem_prod hmem)
    have hsnd : snd z.1 ∈ B := snd_mem_of_mem_prod hmem
    have heq : ZFSum.inr ⟨snd z.1, hsnd⟩ = z := by
      apply ZFSum.ext
      calc zfBoolTrue.pair (snd z.1) = (fst z.1).pair (snd z.1) := by rw [hfst]
        _ = z.1 := (pair_eta hmem).symm
    heq ▸ inr ⟨snd z.1, hsnd⟩

/-- Computation rule for `ZFSum.casesOn` on `inl`. -/
@[simp]
theorem casesOn_inl {A B : ZFSet.{u}} {motive : ZFSum A B → Sort v}
    (a : { x : ZFSet.{u} // x ∈ A })
    (f : ∀ a : { x : ZFSet.{u} // x ∈ A }, motive (ZFSum.inl a))
    (g : ∀ b : { y : ZFSet.{u} // y ∈ B }, motive (ZFSum.inr b)) :
    ZFSum.casesOn (ZFSum.inl a) f g = f a := by
  unfold casesOn
  have hfst : fst (ZFSum.inl (B := B) a).1 = zfBoolFalse := fst_pair _ _
  simp only [hfst, ↓reduceDIte]
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ?_
  have hsnd : ∀ (h : snd (ZFSum.inl (B := B) a).1 ∈ A),
      (⟨snd (ZFSum.inl (B := B) a).1, h⟩ : { x // x ∈ A }) = a := fun _ ↦
    Subtype.ext (snd_pair _ _)
  rw [hsnd]

/-- Computation rule for `ZFSum.casesOn` on `inr`. -/
@[simp]
theorem casesOn_inr {A B : ZFSet.{u}} {motive : ZFSum A B → Sort v}
    (b : { y : ZFSet.{u} // y ∈ B })
    (f : ∀ a : { x : ZFSet.{u} // x ∈ A }, motive (ZFSum.inl a))
    (g : ∀ b : { y : ZFSet.{u} // y ∈ B }, motive (ZFSum.inr b)) :
    ZFSum.casesOn (ZFSum.inr b) f g = g b := by
  unfold casesOn
  have hfst : fst (ZFSum.inr (A := A) b).1 = zfBoolTrue := fst_pair _ _
  have hne : ¬ fst (ZFSum.inr (A := A) b).1 = zfBoolFalse := by
    rw [hfst]
    exact zfBoolFalse_ne_zfBoolTrue.symm
  simp only [hne, ↓reduceDIte]
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ?_
  have hsnd : ∀ (h : snd (ZFSum.inr (A := A) b).1 ∈ B),
      (⟨snd (ZFSum.inr (A := A) b).1, h⟩ : { y // y ∈ B }) = b := fun _ ↦
    Subtype.ext (snd_pair _ _)
  rw [hsnd]

end ZFSum

/-- Type-level bridge $A \uplus B \simeq \{ x // x \in A \} \oplus \{ y // y \in B \}$
(Section 4.2). -/
noncomputable def zfSumEquivSum (A B : ZFSet.{u}) :
    ZFSum A B ≃ { x : ZFSet.{u} // x ∈ A } ⊕ { y : ZFSet.{u} // y ∈ B } where
  toFun z := ZFSum.casesOn (motive := fun _ ↦ _) z Sum.inl Sum.inr
  invFun s := Sum.casesOn s ZFSum.inl ZFSum.inr
  left_inv z := by
    rcases ZFSum.eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp
  right_inv s := by
    cases s <;> simp

/-- Set-theoretic option type $\mathsf{Option}\, A \triangleq \{\varnothing\} \uplus A$
(Section 4.1). -/
@[expose]
def ZFOption (A : ZFSet.{u}) : Type (u + 1) :=
  ZFSum ({∅} : ZFSet.{u}) A

namespace ZFOption

/-- Canonical `none` constructor $\mathsf{none} \triangleq \mathsf{inl}(\varnothing)$. -/
def none {A : ZFSet.{u}} : ZFOption A :=
  ZFSum.inl ⟨∅, ZFSet.mem_singleton.mpr rfl⟩

/-- Canonical `some` constructor $\mathsf{some} \triangleq \mathsf{inr}$. -/
def some {A : ZFSet.{u}} (a : { x : ZFSet.{u} // x ∈ A }) : ZFOption A :=
  ZFSum.inr a

/-- Every element of `ZFOption A` is either `none` or `some a`. -/
theorem eq_none_or_eq_some {A : ZFSet.{u}} (o : ZFOption A) :
    o = none ∨ ∃ a : { x : ZFSet.{u} // x ∈ A }, o = some a := by
  rcases ZFSum.eq_inl_or_eq_inr o with ⟨⟨x, hx⟩, rfl⟩ | ⟨a, rfl⟩
  · have hx0 : x = ∅ := ZFSet.mem_singleton.mp hx
    subst hx0
    exact Or.inl rfl
  · exact Or.inr ⟨a, rfl⟩

/-- Case eliminator for `ZFOption` (Section 4.1). -/
@[cases_eliminator]
noncomputable def casesOn {A : ZFSet.{u}} {motive : ZFOption A → Sort v} (o : ZFOption A)
    (none : motive ZFOption.none)
    (some : ∀ a : { x : ZFSet.{u} // x ∈ A }, motive (ZFOption.some a)) : motive o :=
  ZFSum.casesOn o
    (fun ⟨x, hx⟩ ↦
      have hx0 : (⟨x, hx⟩ : { z : ZFSet.{u} // z ∈ ({∅} : ZFSet.{u}) }) =
          ⟨∅, ZFSet.mem_singleton.mpr rfl⟩ := Subtype.ext (ZFSet.mem_singleton.mp hx)
      hx0.symm ▸ none)
    some

/-- Computation rule for `ZFOption.casesOn` on `none`. -/
@[simp]
theorem casesOn_none {A : ZFSet.{u}} {motive : ZFOption A → Sort v}
    (hnone : motive ZFOption.none)
    (hsome : ∀ a : { x : ZFSet.{u} // x ∈ A }, motive (ZFOption.some a)) :
    ZFOption.casesOn ZFOption.none hnone hsome = hnone := by
  unfold casesOn none
  exact ZFSum.casesOn_inl (motive := motive) ⟨∅, ZFSet.mem_singleton.mpr rfl⟩ _ hsome

/-- Computation rule for `ZFOption.casesOn` on `some`. -/
@[simp]
theorem casesOn_some {A : ZFSet.{u}} {motive : ZFOption A → Sort v}
    (a : { x : ZFSet.{u} // x ∈ A })
    (hnone : motive ZFOption.none)
    (hsome : ∀ a : { x : ZFSet.{u} // x ∈ A }, motive (ZFOption.some a)) :
    ZFOption.casesOn (ZFOption.some a) hnone hsome = hsome a := by
  unfold casesOn some
  exact ZFSum.casesOn_inr (motive := motive) a _ hsome

end ZFOption

/-- Type-level bridge $\mathsf{ZFSet.Option}\, A \simeq \mathsf{Option}\, \{ x // x \in A \}$
(Section 4.2). -/
noncomputable def zfOptionEquivOption (A : ZFSet.{u}) :
    ZFOption A ≃ Option { x : ZFSet.{u} // x ∈ A } where
  toFun o := ZFOption.casesOn (motive := fun _ ↦ _) o Option.none Option.some
  invFun o := Option.casesOn o ZFOption.none ZFOption.some
  left_inv o := by
    rcases ZFOption.eq_none_or_eq_some o with rfl | ⟨a, rfl⟩ <;> simp
  right_inv o := by
    cases o <;> simp

end Papers.arxiv_2604_24195

end
