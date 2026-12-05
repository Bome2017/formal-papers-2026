module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A
   generalization of pseudocomplementation in semilattices, lattices and posets with 0",
   arXiv:2610.35988, https://arxiv.org/abs/2610.35988. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.CongruenceQuotient
public import Papers.arxiv_2610_35988.Operator

/-!
# Glivenko Equivalence and Generalized Glivenko Quotients

This module formalizes Section 4 of Ivan Chajda and Helmut Länger, *"A generalization of
pseudocomplementation in semilattices, lattices and posets with 0"* (`arXiv:2610.35988`), under
standard Lean axioms.

On any poset `(P, ≤, ⊥)` with bottom `⊥`, the generalized Glivenko relation `glivenkoRel x y`
(`x Θ_p y`) holds when `elemPOp x = elemPOp y`. Under the Ascending Chain Condition
(`[WellFoundedGT P]`), `glivenkoRel x y` is equivalent to `perpElem x = perpElem y`, and on a
classical `ComplPseudocomplementedLattice` it reduces to `xᶜ = yᶜ` with quotient order-isomorphic to
the Glivenko–Frink Boolean skeleton. We prove that `Θ_p` is always a meet-semilattice congruence
under ACC (`glivenkoInfCon`), exhibit a 7-element bounded lattice where `Θ_p` fails to be a lattice
congruence (`Fig3Lattice`), establish the necessary and sufficient annihilator-join condition for
`Θ_p` to be a lattice congruence (`isGlivenkoCongruence_iff_forall_sup_inf_eq_bot`), and prove the
operator characterizations of when the quotient lattice `L / Θ_p` is complemented
(`complementedLattice_glivenkoQuotient_iff`) or modular
(`isModularLattice_glivenkoQuotient_iff`), accompanied by all six finite lattice models and factor
isomorphisms (`Fig3Lattice` through `Fig8Lattice`).

## Main declarations

- `Papers.arxiv_2610_35988.glivenkoRel`, `Papers.arxiv_2610_35988.glivenkoSetoid`,
  `Papers.arxiv_2610_35988.glivenkoRel_iff_perpElem_eq`,
  `Papers.arxiv_2610_35988.glivenkoRel_iff_compl_eq`: the Glivenko equivalence relation `Θ_p`,
  its annihilator characterization under ACC, and its classical `xᶜ = yᶜ` specialization.
- `Papers.arxiv_2610_35988.InfCon`, `Papers.arxiv_2610_35988.glivenkoRel_inf`,
  `Papers.arxiv_2610_35988.glivenkoInfCon`: bundled meet-semilattice congruences and universal
  meet-compatibility of `Θ_p` on meet-semilattices with `⊥` satisfying ACC.
- `Papers.arxiv_2610_35988.IsGlivenkoCongruence`, `Papers.arxiv_2610_35988.glivenkoLatticeCon`,
  `Papers.arxiv_2610_35988.isGlivenkoCongruence_iff_forall_sup_inf_eq_bot`,
  `Papers.arxiv_2610_35988.isGlivenkoCongruence_of_pseudocomplementedLattice`,
  `Papers.arxiv_2610_35988.glivenkoQuotientOrderIsoSkeleton`: the lattice-congruence predicate
  `Θ_p ∈ Con L`, the induced `LatticeCon L`, its first-order characterization under ACC, and the
  order isomorphism `(L / Θ_p) ≃o Skeleton L` on pseudocomplemented lattices.
- `Papers.arxiv_2610_35988.complementedLattice_glivenkoQuotient_iff`,
  `Papers.arxiv_2610_35988.isModularLattice_glivenkoQuotient_iff`: characterizations of bounded
  lattices with ACC whose Glivenko quotient `L / Θ_p` is complemented or modular.
- `Papers.arxiv_2610_35988.Fig3Lattice`, `Papers.arxiv_2610_35988.Fig4Lattice`,
  `Papers.arxiv_2610_35988.Fig5Lattice`, `Papers.arxiv_2610_35988.Fig6Lattice`,
  `Papers.arxiv_2610_35988.Fig7Lattice`, `Papers.arxiv_2610_35988.Fig8Lattice`: concrete
  finite bounded lattices and explicit quotient `OrderIso` witnesses illustrating every regime of
  `Θ_p` and `L / Θ_p`.

## Source correspondence

Formalizes `Cha_Lae_Pseudocomplementation.tex` (`arXiv:2610.35988`,
Section 4, lines 408–752):

- Glivenko equivalence definition and classical motivation (lines 410–420): `glivenkoRel`,
  `equivalence_glivenkoRel`, `glivenkoSetoid`, `glivenkoRel_iff_perpElem_eq`,
  `glivenkoRel_iff_compl_eq`, `glivenkoRel_iff_toSkeleton_eq`,
  `isGlivenkoCongruence_of_pseudocomplementedLattice`, `glivenkoQuotientOrderIsoSkeleton`.
- `\label{lem3}` (Lemma 4.1, lines 422–432): `InfCon`, `glivenkoRel_inf_right`,
  `glivenkoRel_inf_left`, `glivenkoRel_inf`, `glivenkoInfCon`.
- Remark 4.2 and Figure 3 (lines 434–478): `Fig3Lattice`, `Fig3Lattice.elemPOp_zero` through
  `Fig3Lattice.elemPOp_one`, `Fig3Lattice.elemPOp_b_ne_singleton_c`, `Fig3Lattice.glivenkoRel_a_d`,
  `Fig3Lattice.not_glivenkoRel_sup_b`, `Fig3Lattice.not_isGlivenkoCongruence`.
- Theorem 4.3 (lines 480–492): `IsGlivenkoCongruence`, `glivenkoLatticeCon`,
  `isGlivenkoCongruence_iff_exists_latticeCon`, `isGlivenkoCongruence_iff_sup`,
  `isGlivenkoCongruence_iff_forall_sup_inf_eq_bot`.
- Example 4.4 and Figure 4 (lines 496–542): `Fig4Lattice`,
  `Fig4Lattice.not_exists_isPseudocomplementOf_b`, `Fig4Lattice.not_isPseudocomplementedPoset`,
  `Fig4Lattice.not_complementedLattice`, `Fig4Lattice.pentagonSublattice`,
  `Fig4Lattice.pentagonSublatticeOrderIsoFig1`, `Fig4Lattice.not_isModularLattice`,
  `Fig4Lattice.glivenkoRel_iff_eq`, `Fig4Lattice.isGlivenkoCongruence`,
  `Fig4Lattice.glivenkoQuotientOrderIso`, `Fig4Lattice.not_complementedLattice_quotient`,
  `Fig4Lattice.not_isModularLattice_quotient`.
- `\label{th1}` (Theorem 4.5, lines 546–568): `complementedLattice_glivenkoQuotient_iff`.
- Example 4.6 and Figures 5–6 (lines 570–647): `Fig4Lattice.elemPOp_b_sup_a`,
  `Fig4Lattice.elemPOp_b_sup_c`, `Fig4Lattice.not_exists_mem_elemPOp_b_sup_eq_singleton_bot`,
  `Fig5Lattice`, `Fig6Lattice`, `Fig5Lattice.toFig6`, `Fig5Lattice.glivenkoRel_iff_toFig6_eq`,
  `Fig5Lattice.glivenkoRel_iff_blocks`, `Fig5Lattice.isGlivenkoCongruence`,
  `Fig5Lattice.glivenkoQuotientOrderIsoFig6`, `Fig5Lattice.not_isPseudocomplementedPoset`,
  `Fig5Lattice.not_complementedLattice`, `Fig6Lattice.instComplementedLattice`,
  `Fig5Lattice.instComplementedLatticeQuotient`.
- Theorem 4.7 (lines 653–671): `isModularLattice_glivenkoQuotient_iff_perpElem`,
  `isModularLattice_glivenkoQuotient_iff`.
- Example 4.8 and Figures 7–8 (lines 673–751): `Fig7Lattice`, `Fig8Lattice`,
  `Fig7Lattice.toFig8`, `Fig7Lattice.glivenkoRel_iff_toFig8_eq`,
  `Fig7Lattice.glivenkoRel_iff_blocks`, `Fig7Lattice.isGlivenkoCongruence`,
  `Fig7Lattice.glivenkoQuotientOrderIsoFig8`, `Fig7Lattice.not_isPseudocomplementedPoset`,
  `Fig7Lattice.not_isModularLattice`, `Fig8Lattice.instIsModularLattice`,
  `Fig7Lattice.instIsModularLatticeQuotient`.

## Formalization Notes

In Remark 4.2's value table for Figure 3 (`Cha_Lae_Pseudocomplementation.tex`, line 474), the
column `x = b` lists `b^p = c`, whereas in the Hasse diagram of Figure 3 (lines 441–464) one has
`b ⊓ d = 0` with `c` and `d` incomparable maximal elements of `b^\perp = {0, a, c, d}`, so
`b^p = {c, d}` (`Fig3Lattice.elemPOp_b` and `Fig3Lattice.elemPOp_b_ne_singleton_c`). Remark 4.2's
main non-congruence assertion `(a, d) ∈ Θ_p` and `(a ⊔ b, d ⊔ b) ∉ Θ_p` holds verbatim
(`Fig3Lattice.glivenkoRel_a_d`, `Fig3Lattice.not_glivenkoRel_sup_b`, and
`Fig3Lattice.not_isGlivenkoCongruence`).
-/

@[expose] public section

namespace Papers.arxiv_2610_35988

open PaperLib (ComplPseudocomplementedLattice)

/-! ### Glivenko Equivalence `Θ_p` and Classical Pseudocomplemented Bridge -/

section GlivenkoEquivalence

section Poset

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- The generalized Glivenko equivalence relation `x Θ_p y` on a poset `P` with bottom `⊥`, holding
when `x` and `y` have equal generalized pseudocomplements (`elemPOp x = elemPOp y`). -/
def glivenkoRel (x y : P) : Prop := elemPOp x = elemPOp y

lemma glivenkoRel_def (x y : P) : glivenkoRel x y = (elemPOp x = elemPOp y) := rfl

@[simp, grind =]
theorem glivenkoRel_iff {x y : P} : glivenkoRel x y ↔ elemPOp x = elemPOp y := Iff.rfl

/-- Reflexivity of the Glivenko relation `glivenkoRel`. -/
theorem glivenkoRel_refl (x : P) : glivenkoRel x x := rfl

/-- Symmetry of the Glivenko relation `glivenkoRel`. -/
theorem glivenkoRel_symm {x y : P} (h : glivenkoRel x y) : glivenkoRel y x := h.symm

/-- Symmetry equivalence `glivenkoRel x y ↔ glivenkoRel y x`. -/
theorem glivenkoRel_comm {x y : P} : glivenkoRel x y ↔ glivenkoRel y x := eq_comm

/-- Transitivity of the Glivenko relation `glivenkoRel`. -/
theorem glivenkoRel_trans {x y z : P} (hxy : glivenkoRel x y) (hyz : glivenkoRel y z) :
    glivenkoRel x z :=
  hxy.trans hyz

variable (P) in
/-- `glivenkoRel` is an equivalence relation on any poset `P` with bottom `⊥`. -/
theorem equivalence_glivenkoRel : Equivalence (@glivenkoRel P _ _) :=
  ⟨glivenkoRel_refl, glivenkoRel_symm, glivenkoRel_trans⟩

variable (P) in
/-- Setoid packaging the Glivenko equivalence relation `glivenkoRel` on `P`. -/
def glivenkoSetoid : Setoid P :=
  ⟨glivenkoRel, equivalence_glivenkoRel P⟩

variable (P) in
lemma glivenkoSetoid_def :
    glivenkoSetoid P = ⟨glivenkoRel, equivalence_glivenkoRel P⟩ := rfl

theorem glivenkoSetoid_r {x y : P} : (glivenkoSetoid P).r x y ↔ glivenkoRel x y := Iff.rfl

end Poset

/-- Under the Ascending Chain Condition (`WellFoundedGT P`), two elements are Glivenko-equivalent
if and only if they have the same orthogonal annihilator (`perpElem x = perpElem y`). -/
theorem glivenkoRel_iff_perpElem_eq {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedGT P]
    {x y : P} : glivenkoRel x y ↔ perpElem x = perpElem y := by
  rw [glivenkoRel_iff, elemPOp_eq_elemPOp_iff]

/-- On any `ComplPseudocomplementedLattice`, the generalized Glivenko relation `glivenkoRel x y`
coincides with the classical Glivenko relation `xᶜ = yᶜ`. -/
theorem glivenkoRel_iff_compl_eq {L : Type*} [ComplPseudocomplementedLattice L] {x y : L} :
    glivenkoRel x y ↔ xᶜ = yᶜ := by
  rw [glivenkoRel_iff, elemPOp_eq_singleton_compl, elemPOp_eq_singleton_compl,
    Set.singleton_eq_singleton_iff]

/-- On any `ComplPseudocomplementedLattice`, `glivenkoRel x y` holds if and only if `x` and `y` map
to the same regular element in `ComplPseudocomplementedLattice.Skeleton L`. -/
theorem glivenkoRel_iff_toSkeleton_eq {L : Type*} [ComplPseudocomplementedLattice L] {x y : L} :
    glivenkoRel x y ↔
      ComplPseudocomplementedLattice.toSkeleton x =
        ComplPseudocomplementedLattice.toSkeleton y := by
  rw [glivenkoRel_iff_compl_eq]
  refine ⟨fun h ↦ Subtype.ext (congrArg Compl.compl h), fun h ↦ ?_⟩
  have hval : xᶜᶜ = yᶜᶜ := by
    rw [← ComplPseudocomplementedLattice.Skeleton.coe_toSkeleton,
      ← ComplPseudocomplementedLattice.Skeleton.coe_toSkeleton, h]
  simpa only [ComplPseudocomplementedLattice.compl_compl_compl] using congrArg Compl.compl hval

end GlivenkoEquivalence

/-! ### Meet-Semilattice Congruences and Meet-Compatibility of `Θ_p` -/

section MeetSemilatticeCongruence

/-- A congruence relation on a meet-semilattice `S`: an equivalence relation compatible with binary
meets `⊓`. -/
structure InfCon (S : Type*) [SemilatticeInf S] extends Setoid S where
  /-- Compatibility of the underlying equivalence relation with binary meets. -/
  inf' : ∀ {a₁ b₁ a₂ b₂ : S}, r a₁ b₁ → r a₂ b₂ → r (a₁ ⊓ a₂) (b₁ ⊓ b₂)

namespace InfCon

variable {S : Type*} [SemilatticeInf S]

/-- `FunLike` coercion sending a meet-semilattice congruence `c : InfCon S` to its binary
relation. -/
instance instFunLike : FunLike (InfCon S) S (S → Prop) where
  coe c := c.r
  coe_injective c₁ c₂ h := by
    rcases c₁ with ⟨⟨r₁, _⟩, _⟩; rcases c₂ with ⟨⟨r₂, _⟩, _⟩; subst h; rfl

@[simp] lemma rel_eq_coe (c : InfCon S) : c.r = c := rfl

/-- Two meet-semilattice congruences are equal iff they relate the same pairs of elements. -/
@[ext]
theorem ext {c₁ c₂ : InfCon S} (h : ∀ x y : S, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun x ↦ funext fun y ↦ propext (h x y)

/-- Reflexivity of `c : InfCon S`. -/
theorem refl (c : InfCon S) (x : S) : c x x := c.iseqv.refl x

/-- Symmetry of `c : InfCon S`. -/
theorem symm (c : InfCon S) {x y : S} (h : c x y) : c y x := c.iseqv.symm h

/-- Transitivity of `c : InfCon S`. -/
theorem trans (c : InfCon S) {x y z : S} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.iseqv.trans h₁ h₂

/-- Binary meet compatibility of `c : InfCon S`. -/
theorem inf (c : InfCon S) {a₁ b₁ a₂ b₂ : S} (h₁ : c a₁ b₁) (h₂ : c a₂ b₂) :
    c (a₁ ⊓ a₂) (b₁ ⊓ b₂) :=
  c.inf' h₁ h₂

end InfCon

section SemilatticeWithACC

variable {S : Type*} [SemilatticeInf S] [OrderBot S] [WellFoundedGT S]

/-- Right meet-compatibility of the Glivenko equivalence `Θ_p` on a meet-semilattice with `⊥`
satisfying ACC: `a Θ_p b → (a ⊓ c) Θ_p (b ⊓ c)`. -/
theorem glivenkoRel_inf_right {a b : S} (h : glivenkoRel a b) (c : S) :
    glivenkoRel (a ⊓ c) (b ⊓ c) := by
  rw [glivenkoRel_iff_perpElem_eq] at h ⊢
  ext d
  have hd : ∀ x : S, d ∈ perpElem (x ⊓ c) ↔ d ⊓ c ∈ perpElem x := fun x ↦ by
    rw [mem_perpElem_iff_inf_eq_bot, mem_perpElem_iff_inf_eq_bot, ← inf_assoc d x c,
      inf_right_comm d x c]
  rw [hd a, h, ← hd b]

/-- Left meet-compatibility of the Glivenko equivalence `Θ_p` on a meet-semilattice with `⊥`
satisfying ACC: `a Θ_p b → (c ⊓ a) Θ_p (c ⊓ b)`. -/
theorem glivenkoRel_inf_left {a b : S} (c : S) (h : glivenkoRel a b) :
    glivenkoRel (c ⊓ a) (c ⊓ b) := by
  rw [inf_comm c a, inf_comm c b]; exact glivenkoRel_inf_right h c

/-- Full binary meet-compatibility of the Glivenko equivalence `Θ_p` on a meet-semilattice with `⊥`
satisfying ACC. -/
theorem glivenkoRel_inf {a₁ b₁ a₂ b₂ : S} (h₁ : glivenkoRel a₁ b₁) (h₂ : glivenkoRel a₂ b₂) :
    glivenkoRel (a₁ ⊓ a₂) (b₁ ⊓ b₂) :=
  glivenkoRel_trans (glivenkoRel_inf_right h₁ a₂) (glivenkoRel_inf_left b₁ h₂)

variable (S) in
/-- On every meet-semilattice `S` with `⊥` satisfying ACC, the Glivenko equivalence `Θ_p` forms a
meet-semilattice congruence `InfCon S`. -/
def glivenkoInfCon : InfCon S where
  toSetoid := glivenkoSetoid S
  inf' h₁ h₂ := glivenkoRel_inf h₁ h₂

variable (S) in
lemma glivenkoInfCon_def : (glivenkoInfCon S).toSetoid = glivenkoSetoid S := rfl

@[simp, grind =]
theorem glivenkoInfCon_apply {x y : S} : glivenkoInfCon S x y ↔ glivenkoRel x y := Iff.rfl

end SemilatticeWithACC

end MeetSemilatticeCongruence

/-! ### Glivenko Lattice Congruences, Quotient API, and Annihilator-Join Characterization -/

section GlivenkoLatticeCongruence

/-- Predicate asserting that the Glivenko equivalence `glivenkoRel` (`Θ_p`) is a lattice congruence
on `L` (`Θ_p ∈ Con L`). -/
def IsGlivenkoCongruence (L : Type*) [Lattice L] [OrderBot L] : Prop :=
  (∀ ⦃w x y z : L⦄, glivenkoRel w x → glivenkoRel y z → glivenkoRel (w ⊓ y) (x ⊓ z)) ∧
    (∀ ⦃w x y z : L⦄, glivenkoRel w x → glivenkoRel y z → glivenkoRel (w ⊔ y) (x ⊔ z))

lemma isGlivenkoCongruence_def (L : Type*) [Lattice L] [OrderBot L] :
    IsGlivenkoCongruence L =
      ((∀ ⦃w x y z : L⦄, glivenkoRel w x → glivenkoRel y z → glivenkoRel (w ⊓ y) (x ⊓ z)) ∧
        (∀ ⦃w x y z : L⦄, glivenkoRel w x → glivenkoRel y z → glivenkoRel (w ⊔ y) (x ⊔ z))) :=
  rfl

section LatticeWithBot

variable {L : Type*} [Lattice L] [OrderBot L]

/-- Bundled `LatticeCon L` associated with a proof `h : IsGlivenkoCongruence L`. -/
def glivenkoLatticeCon (h : IsGlivenkoCongruence L) : LatticeCon L where
  toSetoid := glivenkoSetoid L
  inf h₁ h₂ := h.1 h₁ h₂
  sup h₁ h₂ := h.2 h₁ h₂

lemma glivenkoLatticeCon_def (h : IsGlivenkoCongruence L) :
    glivenkoLatticeCon h =
      { toSetoid := glivenkoSetoid L, inf := fun h₁ h₂ ↦ h.1 h₁ h₂,
        sup := fun h₁ h₂ ↦ h.2 h₁ h₂ } :=
  rfl

lemma glivenkoLatticeCon_toSetoid (h : IsGlivenkoCongruence L) :
    (glivenkoLatticeCon h).toSetoid = glivenkoSetoid L := rfl

@[simp, grind =]
theorem glivenkoLatticeCon_apply (h : IsGlivenkoCongruence L) {x y : L} :
    glivenkoLatticeCon h x y ↔ glivenkoRel x y := Iff.rfl

/-- Equality of classes in `(glivenkoLatticeCon h).Quotient` in terms of `glivenkoRel`. -/
theorem mkQuotient_glivenkoLatticeCon_eq_iff_glivenkoRel (h : IsGlivenkoCongruence L) {x y : L} :
    (glivenkoLatticeCon h).mkQuotient x = (glivenkoLatticeCon h).mkQuotient y ↔ glivenkoRel x y :=
  LatticeCon.mkQuotient_eq_iff

/-- Equality of classes in `(glivenkoLatticeCon h).Quotient` in terms of `elemPOp`. -/
theorem mkQuotient_glivenkoLatticeCon_eq_iff (h : IsGlivenkoCongruence L) {x y : L} :
    (glivenkoLatticeCon h).mkQuotient x = (glivenkoLatticeCon h).mkQuotient y ↔
      elemPOp x = elemPOp y :=
  LatticeCon.mkQuotient_eq_iff

/-- Quotient order on `(glivenkoLatticeCon h).Quotient` in terms of `elemPOp`. -/
theorem mkQuotient_glivenkoLatticeCon_le_iff (h : IsGlivenkoCongruence L) {x y : L} :
    (glivenkoLatticeCon h).mkQuotient x ≤ (glivenkoLatticeCon h).mkQuotient y ↔
      elemPOp (x ⊔ y) = elemPOp y :=
  LatticeCon.mkQuotient_le_iff

/-- `mkQuotient` sends `⊥ : L` to `⊥` in `(glivenkoLatticeCon h).Quotient`. -/
theorem mkQuotient_glivenkoLatticeCon_bot (h : IsGlivenkoCongruence L) :
    (glivenkoLatticeCon h).mkQuotient ⊥ = ⊥ :=
  LatticeCon.mkQuotient_bot (glivenkoLatticeCon h)

/-- On a bounded lattice `B`, `mkQuotient` sends `⊤ : B` to `⊤` in
`(glivenkoLatticeCon h).Quotient`. -/
theorem mkQuotient_glivenkoLatticeCon_top {B : Type*} [Lattice B] [BoundedOrder B]
    (h : IsGlivenkoCongruence B) :
    (glivenkoLatticeCon h).mkQuotient ⊤ = ⊤ :=
  LatticeCon.mkQuotient_top (glivenkoLatticeCon h)

/-- `IsGlivenkoCongruence L` holds if and only if `glivenkoSetoid L` underlies some lattice
congruence `c : LatticeCon L`. -/
theorem isGlivenkoCongruence_iff_exists_latticeCon :
    IsGlivenkoCongruence L ↔ ∃ c : LatticeCon L, c.toSetoid = glivenkoSetoid L := by
  refine ⟨fun h ↦ ⟨glivenkoLatticeCon h, rfl⟩, ?_⟩
  rintro ⟨c, hc⟩
  have hrel : ∀ u v : L, c u v ↔ glivenkoRel u v := fun u v ↦ by
    rw [← c.rel_eq_coe]; exact Setoid.ext_iff.mp hc u v
  exact ⟨fun _ _ _ _ h₁ h₂ ↦ (hrel _ _).mp (c.inf ((hrel _ _).mpr h₁) ((hrel _ _).mpr h₂)),
    fun _ _ _ _ h₁ h₂ ↦ (hrel _ _).mp (c.sup ((hrel _ _).mpr h₁) ((hrel _ _).mpr h₂))⟩

/-- If `f : LatticeHom L M` has kernel equal to `glivenkoRel`, then `IsGlivenkoCongruence L`
holds. -/
theorem isGlivenkoCongruence_of_latticeHom {M : Type*} [Lattice M] (f : LatticeHom L M)
    (hf : ∀ x y : L, glivenkoRel x y ↔ f x = f y) : IsGlivenkoCongruence L := by
  refine ⟨fun w x y z hwx hyz ↦ ?_, fun w x y z hwx hyz ↦ ?_⟩
  · rw [hf] at hwx hyz ⊢; rw [map_inf, map_inf, hwx, hyz]
  · rw [hf] at hwx hyz ⊢; rw [map_sup, map_sup, hwx, hyz]

/-- Explicit computable order isomorphism `(glivenkoLatticeCon hcon).Quotient ≃o M` induced by a
lattice homomorphism `f : LatticeHom L M` with kernel `glivenkoRel` and right inverse `s : M → L`.
-/
def glivenkoQuotientOrderIsoOfRightInverse {M : Type*} [Lattice M]
    (hcon : IsGlivenkoCongruence L) (f : LatticeHom L M)
    (hf : ∀ x y : L, glivenkoRel x y ↔ f x = f y)
    (s : M → L) (hs : Function.RightInverse s f) :
    (glivenkoLatticeCon hcon).Quotient ≃o M where
  toFun := _root_.Quotient.lift f fun _ _ h ↦ (hf _ _).mp h
  invFun y := (glivenkoLatticeCon hcon).mkQuotient (s y)
  left_inv q := LatticeCon.Quotient.ind (fun x ↦ by
    rw [LatticeCon.mkQuotient_eq_iff, glivenkoLatticeCon_apply, hf]
    exact hs (f x)) q
  right_inv y := hs y
  map_rel_iff' {q₁ q₂} := LatticeCon.Quotient.ind (fun a ↦ LatticeCon.Quotient.ind (fun b ↦ by
    change f a ≤ f b ↔
      (glivenkoLatticeCon hcon).mkQuotient a ≤ (glivenkoLatticeCon hcon).mkQuotient b
    rw [LatticeCon.mkQuotient_le_iff, glivenkoLatticeCon_apply, hf, ← sup_eq_right, ← map_sup])
      q₂) q₁

@[simp, grind =]
theorem glivenkoQuotientOrderIsoOfRightInverse_mkQuotient {M : Type*} [Lattice M]
    (hcon : IsGlivenkoCongruence L) (f : LatticeHom L M)
    (hf : ∀ x y : L, glivenkoRel x y ↔ f x = f y)
    (s : M → L) (hs : Function.RightInverse s f) (x : L) :
    glivenkoQuotientOrderIsoOfRightInverse hcon f hf s hs
      ((glivenkoLatticeCon hcon).mkQuotient x) = f x :=
  rfl

@[simp, grind =]
theorem glivenkoQuotientOrderIsoOfRightInverse_symm {M : Type*} [Lattice M]
    (hcon : IsGlivenkoCongruence L) (f : LatticeHom L M)
    (hf : ∀ x y : L, glivenkoRel x y ↔ f x = f y)
    (s : M → L) (hs : Function.RightInverse s f) (y : M) :
    (glivenkoQuotientOrderIsoOfRightInverse hcon f hf s hs).symm y =
      (glivenkoLatticeCon hcon).mkQuotient (s y) :=
  rfl

end LatticeWithBot

/-- On every `ComplPseudocomplementedLattice`, the Glivenko equivalence `Θ_p` is a lattice
congruence. -/
theorem isGlivenkoCongruence_of_pseudocomplementedLattice
    (L : Type*) [ComplPseudocomplementedLattice L] : IsGlivenkoCongruence L :=
  isGlivenkoCongruence_of_latticeHom ComplPseudocomplementedLattice.toSkeletonLatticeHom
    fun _ _ ↦ glivenkoRel_iff_toSkeleton_eq

/-- Classical Glivenko–Frink quotient isomorphism: for every `ComplPseudocomplementedLattice L`, the
quotient `L / Θ_p` is order-isomorphic to the Boolean algebra
`ComplPseudocomplementedLattice.Skeleton L`. -/
def glivenkoQuotientOrderIsoSkeleton (L : Type*) [ComplPseudocomplementedLattice L] :
    (glivenkoLatticeCon (isGlivenkoCongruence_of_pseudocomplementedLattice L)).Quotient ≃o
      ComplPseudocomplementedLattice.Skeleton L :=
  glivenkoQuotientOrderIsoOfRightInverse
    (isGlivenkoCongruence_of_pseudocomplementedLattice L)
    ComplPseudocomplementedLattice.toSkeletonLatticeHom
    (fun _ _ ↦ glivenkoRel_iff_toSkeleton_eq)
    Subtype.val
    ComplPseudocomplementedLattice.Skeleton.toSkeleton_coe

section LatticeWithACC

variable {L : Type*} [Lattice L] [OrderBot L] [WellFoundedGT L]

/-- Because `Θ_p` is automatically compatible with `⊓` under ACC, `IsGlivenkoCongruence L` is
equivalent to compatibility of `glivenkoRel` with binary joins `⊔`. -/
theorem isGlivenkoCongruence_iff_sup :
    IsGlivenkoCongruence L ↔
      ∀ ⦃a₁ b₁ a₂ b₂ : L⦄,
        glivenkoRel a₁ b₁ → glivenkoRel a₂ b₂ → glivenkoRel (a₁ ⊔ a₂) (b₁ ⊔ b₂) :=
  ⟨fun h ↦ h.2, fun hsup ↦ ⟨fun _ _ _ _ h₁ h₂ ↦ glivenkoRel_inf h₁ h₂, hsup⟩⟩

/-- Under ACC, `IsGlivenkoCongruence L` is equivalent to right join-compatibility
`glivenkoRel a b → glivenkoRel (a ⊔ c) (b ⊔ c)`. -/
theorem isGlivenkoCongruence_iff_sup_right :
    IsGlivenkoCongruence L ↔
      ∀ ⦃a b : L⦄ (c : L), glivenkoRel a b → glivenkoRel (a ⊔ c) (b ⊔ c) := by
  rw [isGlivenkoCongruence_iff_sup]
  refine ⟨fun h a b c hab ↦ h hab (glivenkoRel_refl c), fun h a₁ b₁ a₂ b₂ h₁ h₂ ↦ ?_⟩
  have hleft : glivenkoRel (a₁ ⊔ a₂) (b₁ ⊔ a₂) := h a₂ h₁
  have hright : glivenkoRel (b₁ ⊔ a₂) (b₁ ⊔ b₂) := by
    rw [sup_comm b₁ a₂, sup_comm b₁ b₂]
    exact h b₁ h₂
  exact glivenkoRel_trans hleft hright

/-- First-order characterization of lattices with `⊥` satisfying ACC on which the Glivenko
equivalence `Θ_p` is a lattice congruence: `IsGlivenkoCongruence L` holds if and only if whenever
`a` and `b` annihilate the same elements and `(a ⊔ c) ⊓ d = ⊥`, one also has `(b ⊔ c) ⊓ d = ⊥`. -/
theorem isGlivenkoCongruence_iff_forall_sup_inf_eq_bot :
    IsGlivenkoCongruence L ↔
      ∀ a b c d : L,
        (∀ x : L, a ⊓ x = ⊥ ↔ b ⊓ x = ⊥) →
        (a ⊔ c) ⊓ d = ⊥ →
        (b ⊔ c) ⊓ d = ⊥ := by
  have hperp : ∀ u v : L, perpElem u = perpElem v ↔ ∀ x : L, u ⊓ x = ⊥ ↔ v ⊓ x = ⊥ := fun u v ↦ by
    rw [Set.ext_iff]
    refine forall_congr' fun x ↦ ?_
    rw [mem_perpElem_iff_inf_eq_bot, mem_perpElem_iff_inf_eq_bot, inf_comm x u, inf_comm x v]
  rw [isGlivenkoCongruence_iff_sup_right]
  refine ⟨fun h a b c d hab hacd ↦ ?_, fun h a b c hab ↦ ?_⟩
  · have hrel : glivenkoRel (a ⊔ c) (b ⊔ c) :=
      h c (glivenkoRel_iff_perpElem_eq.mpr ((hperp a b).mpr hab))
    have hmem : d ∈ perpElem (a ⊔ c) := by
      rw [mem_perpElem_iff_inf_eq_bot, inf_comm]
      exact hacd
    have hmem' : d ∈ perpElem (b ⊔ c) := glivenkoRel_iff_perpElem_eq.mp hrel ▸ hmem
    rw [mem_perpElem_iff_inf_eq_bot, inf_comm] at hmem'
    exact hmem'
  · rw [glivenkoRel_iff_perpElem_eq] at hab ⊢
    have hab' : ∀ x : L, a ⊓ x = ⊥ ↔ b ⊓ x = ⊥ := (hperp a b).mp hab
    have hba' : ∀ x : L, b ⊓ x = ⊥ ↔ a ⊓ x = ⊥ := fun x ↦ (hab' x).symm
    exact (hperp (a ⊔ c) (b ⊔ c)).mpr fun d ↦ ⟨h a b c d hab', h b a c d hba'⟩

end LatticeWithACC

end GlivenkoLatticeCongruence

/-! ### Shared Helpers for Concrete Finite Lattice Evaluations and Quotient Transport -/

private lemma elemPOp_eq_singleton_of_forall {M : Type*} [SemilatticeInf M] [OrderBot M] {u v : M}
    (h : ∀ x : M,
      (x ⊓ u = ⊥ ∧ ∀ y : M, y ⊓ u = ⊥ → x ≤ y → y ≤ x) ↔ x = v) :
    elemPOp u = {v} := by
  ext x
  rw [mem_elemPOp_iff, Set.mem_singleton_iff, ← h x]
  exact ⟨fun ⟨hx, hmax⟩ ↦ ⟨mem_perpElem_iff_inf_eq_bot.mp hx,
      fun y hy hxy ↦ hmax (mem_perpElem_iff_inf_eq_bot.mpr hy) hxy⟩,
    fun ⟨hx, hmax⟩ ↦ ⟨mem_perpElem_iff_inf_eq_bot.mpr hx,
      fun y hy hxy ↦ hmax y (mem_perpElem_iff_inf_eq_bot.mp hy) hxy⟩⟩

private lemma elemPOp_eq_pair_of_forall {M : Type*} [SemilatticeInf M] [OrderBot M] {u v w : M}
    (h : ∀ x : M,
      (x ⊓ u = ⊥ ∧ ∀ y : M, y ⊓ u = ⊥ → x ≤ y → y ≤ x) ↔ x = v ∨ x = w) :
    elemPOp u = {v, w} := by
  ext x
  rw [mem_elemPOp_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ← h x]
  exact ⟨fun ⟨hx, hmax⟩ ↦ ⟨mem_perpElem_iff_inf_eq_bot.mp hx,
      fun y hy hxy ↦ hmax (mem_perpElem_iff_inf_eq_bot.mpr hy) hxy⟩,
    fun ⟨hx, hmax⟩ ↦ ⟨mem_perpElem_iff_inf_eq_bot.mpr hx,
      fun y hy hxy ↦ hmax y (mem_perpElem_iff_inf_eq_bot.mp hy) hxy⟩⟩

private lemma complementedLattice_of_orderIso {α β : Type*} [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (e : α ≃o β) [ComplementedLattice β] :
    ComplementedLattice α := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_isCompl (e a)
  refine ⟨e.symm b, IsCompl.of_eq ?_ ?_⟩
  · apply e.injective
    rw [map_inf, OrderIso.apply_symm_apply, hb.inf_eq_bot, map_bot]
  · apply e.injective
    rw [map_sup, OrderIso.apply_symm_apply, hb.sup_eq_top, map_top]

private lemma isModularLattice_of_orderIso {α β : Type*} [Lattice α] [Lattice β]
    (e : α ≃o β) [IsModularLattice β] : IsModularLattice α where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    rw [← e.le_iff_le, map_inf, map_sup, map_sup, map_inf]
    exact sup_inf_le_assoc_of_le (e y) (e.le_iff_le.mpr hxz)

private lemma glivenkoRel_iff_forall_inf_eq_bot {M : Type*} [SemilatticeInf M] [OrderBot M]
    [WellFoundedGT M] {x y : M} :
    glivenkoRel x y ↔ ∀ z : M, z ⊓ x = ⊥ ↔ z ⊓ y = ⊥ := by
  rw [glivenkoRel_iff_perpElem_eq, Set.ext_iff]
  refine forall_congr' fun z ↦ ?_
  rw [mem_perpElem_iff_inf_eq_bot, mem_perpElem_iff_inf_eq_bot]

/-! ### Finite Bounded Lattice Where `Θ_p` Is Not a Lattice Congruence (`Fig3Lattice`) -/

/-- Seven-element bounded lattice with atoms `a, b, c`, coatoms `c, d, e`, and covering relations
`zero < a, b, c`, `a < d < one`, `a < e < one`, `b < e`, and `c < one`, on which `glivenkoRel` is
not compatible with binary joins. -/
inductive Fig3Lattice : Type
  | zero | a | b | c | d | e | one
  deriving DecidableEq, Repr

namespace Fig3Lattice

/-- Explicit `Fintype` enumeration of `Fig3Lattice`. -/
instance instFintype : Fintype Fig3Lattice where
  elems := {.zero, .a, .b, .c, .d, .e, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig3Lattice`. -/
def supFun : Fig3Lattice → Fig3Lattice → Fig3Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d | .e, .e => .e
  | .a, .d => .d | .d, .a => .d
  | .a, .b => .e | .b, .a => .e | .a, .e => .e | .e, .a => .e | .b, .e => .e | .e, .b => .e
  | _, _ => .one

/-- Binary meet operation on `Fig3Lattice`. -/
def infFun : Fig3Lattice → Fig3Lattice → Fig3Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d | .e, .e => .e
  | .a, .d => .a | .d, .a => .a | .a, .e => .a | .e, .a => .a | .d, .e => .a | .e, .d => .a
  | .b, .e => .b | .e, .b => .b
  | _, _ => .zero

/-- Lattice structure on `Fig3Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig3Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x := by cases x <;> decide
  le_antisymm x := by cases x <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x := by cases x <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x := by cases x <;> decide

/-- Decidable order relation `≤` on `Fig3Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig3Lattice → Fig3Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig3Lattice`. -/
instance instOrderBot : OrderBot Fig3Lattice :=
  { bot := .zero, bot_le := fun x ↦ by cases x <;> rfl }

/-- Top element `one` on `Fig3Lattice`. -/
instance instOrderTop : OrderTop Fig3Lattice :=
  { top := .one, le_top := fun x ↦ by cases x <;> rfl }

/-- Bounded-order structure on `Fig3Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig3Lattice := { instOrderBot, instOrderTop with }

@[simp, grind =] theorem elemPOp_zero : elemPOp Fig3Lattice.zero = {.one} :=
  elemPOp_bot_eq_singleton_top
@[simp, grind =] theorem elemPOp_a : elemPOp Fig3Lattice.a = {.b, .c} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_b : elemPOp Fig3Lattice.b = {.c, .d} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_c : elemPOp Fig3Lattice.c = {.d, .e} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_d : elemPOp Fig3Lattice.d = {.b, .c} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_e : elemPOp Fig3Lattice.e = {.c} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_one : elemPOp Fig3Lattice.one = {.zero} :=
  elemPOp_top_eq_singleton_bot

/-- Because `d ⊓ b = zero` and `c, d` are incomparable maximal elements of `b^\perp`, `elemPOp b`
equals `{c, d}` rather than `{c}`. -/
theorem elemPOp_b_ne_singleton_c : elemPOp Fig3Lattice.b ≠ {.c} := by
  rw [elemPOp_b]; intro h
  have hd : Fig3Lattice.d ∈ ({Fig3Lattice.c} : Set Fig3Lattice) := h ▸ Or.inr rfl
  revert hd; decide

/-- In `Fig3Lattice`, `a` and `d` are Glivenko-equivalent (`a^p = {b, c} = d^p`). -/
theorem glivenkoRel_a_d : glivenkoRel Fig3Lattice.a .d := by simp

/-- Joining with `b` breaks Glivenko equivalence in `Fig3Lattice`: `(a ⊔ b)^p = {c}` whereas
`(d ⊔ b)^p = {zero}`. -/
theorem not_glivenkoRel_sup_b : ¬ glivenkoRel (Fig3Lattice.a ⊔ .b) (.d ⊔ .b) := by
  have hab : Fig3Lattice.a ⊔ .b = .e := rfl
  have hdb : Fig3Lattice.d ⊔ .b = .one := rfl
  rw [glivenkoRel_iff, hab, hdb, elemPOp_e, elemPOp_one]; intro h
  have hc : Fig3Lattice.c ∈ ({Fig3Lattice.zero} : Set Fig3Lattice) := h ▸ Set.mem_singleton _
  revert hc; decide

/-- The Glivenko equivalence `Θ_p` is not a lattice congruence on `Fig3Lattice`. -/
theorem not_isGlivenkoCongruence : ¬ IsGlivenkoCongruence Fig3Lattice :=
  fun h ↦ not_glivenkoRel_sup_b (h.2 glivenkoRel_a_d (glivenkoRel_refl Fig3Lattice.b))

end Fig3Lattice

/-! ### Non-Modular Non-Complemented Quotient `L / Θ_p ≅ L` (`Fig4Lattice`) -/

/-- Seven-element bounded lattice with atoms `a, b, c`, coatoms `d, e`, and covering relations
`zero < a, b, c`, `a < d`, `b < d`, `b < e`, `c < e`, and `d, e < one`, for which `Θ_p` is the
identity congruence so `L / Θ_p ≅ L` is neither complemented nor modular. -/
inductive Fig4Lattice : Type
  | zero | a | b | c | d | e | one
  deriving DecidableEq, Repr

namespace Fig4Lattice

/-- Explicit `Fintype` enumeration of `Fig4Lattice`. -/
instance instFintype : Fintype Fig4Lattice where
  elems := {.zero, .a, .b, .c, .d, .e, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig4Lattice`. -/
def supFun : Fig4Lattice → Fig4Lattice → Fig4Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d | .e, .e => .e
  | .a, .b => .d | .b, .a => .d | .a, .d => .d | .d, .a => .d | .b, .d => .d | .d, .b => .d
  | .b, .c => .e | .c, .b => .e | .b, .e => .e | .e, .b => .e | .c, .e => .e | .e, .c => .e
  | _, _ => .one

/-- Binary meet operation on `Fig4Lattice`. -/
def infFun : Fig4Lattice → Fig4Lattice → Fig4Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d | .e, .e => .e
  | .a, .d => .a | .d, .a => .a
  | .b, .d => .b | .d, .b => .b | .b, .e => .b | .e, .b => .b | .d, .e => .b | .e, .d => .b
  | .c, .e => .c | .e, .c => .c
  | _, _ => .zero

/-- Lattice structure on `Fig4Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig4Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x := by cases x <;> decide
  le_antisymm x := by cases x <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x := by cases x <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x := by cases x <;> decide

/-- Decidable order relation `≤` on `Fig4Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig4Lattice → Fig4Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig4Lattice`. -/
instance instOrderBot : OrderBot Fig4Lattice :=
  { bot := .zero, bot_le := fun x ↦ by cases x <;> rfl }

/-- Top element `one` on `Fig4Lattice`. -/
instance instOrderTop : OrderTop Fig4Lattice :=
  { top := .one, le_top := fun x ↦ by cases x <;> rfl }

/-- Bounded-order structure on `Fig4Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig4Lattice := { instOrderBot, instOrderTop with }

/-- In `Fig4Lattice`, the element `b` has no pseudocomplement (`a` and `c` both annihilate `b`,
while `a ⊔ c = one` satisfies `one ⊓ b = b ≠ zero`). -/
theorem not_exists_isPseudocomplementOf_b :
    ¬ ∃ z : Fig4Lattice, IsPseudocomplementOf z .b := by
  rintro ⟨z, hz⟩
  rw [isPseudocomplementOf_iff] at hz
  have ha : Fig4Lattice.a ≤ z := (hz .a).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have hc : Fig4Lattice.c ≤ z := (hz .c).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have h1b : Fig4Lattice.one ⊓ .b = ⊥ :=
    isOrthogonal_iff_inf_eq_bot.mp ((hz .one).mpr (sup_le ha hc))
  revert h1b; decide

/-- `Fig4Lattice` is not pseudocomplemented. -/
theorem not_isPseudocomplementedPoset : ¬ IsPseudocomplementedPoset Fig4Lattice :=
  fun h ↦ not_exists_isPseudocomplementOf_b (h .b)

/-- In `Fig4Lattice`, the element `b` has no complement. -/
theorem not_exists_isCompl_b : ¬ ∃ y : Fig4Lattice, IsCompl .b y := by
  rintro ⟨y, hy⟩
  have hinf : Fig4Lattice.b ⊓ y = ⊥ := hy.inf_eq_bot
  have hsup : Fig4Lattice.b ⊔ y = ⊤ := hy.sup_eq_top
  cases y <;> revert hinf hsup <;> decide

/-- `Fig4Lattice` is not a complemented lattice. -/
theorem not_complementedLattice : ¬ ComplementedLattice Fig4Lattice :=
  fun _ ↦ not_exists_isCompl_b (exists_isCompl Fig4Lattice.b)

/-- The five-element pentagon sublattice `{zero, a, c, d, one}` of `Fig4Lattice`. -/
def pentagonSublattice : Sublattice Fig4Lattice where
  carrier := {.zero, .a, .c, .d, .one}
  supClosed' x hx y hy := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    cases x <;> cases y <;> revert hx hy <;> decide
  infClosed' x hx y hy := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    cases x <;> cases y <;> revert hx hy <;> decide

@[simp, grind =]
theorem mem_pentagonSublattice {x : Fig4Lattice} :
    x ∈ pentagonSublattice ↔ x = .zero ∨ x = .a ∨ x = .c ∨ x = .d ∨ x = .one :=
  Iff.rfl

/-- Auxiliary map sending `{zero, a, c, d, one} ⊆ Fig4Lattice` onto `Fig1Lattice`. -/
def pentagonToFig1 : Fig4Lattice → Fig1Lattice
  | .zero => .zero | .a => .a | .c => .b | .d => .c | .one => .one
  | .b | .e => .zero

/-- Explicit order isomorphism between the sublattice `{zero, a, c, d, one}` of `Fig4Lattice` and
the pentagon lattice `Fig1Lattice` (`N₅`). -/
def pentagonSublatticeOrderIsoFig1 : pentagonSublattice ≃o Fig1Lattice where
  toFun u := pentagonToFig1 u.1
  invFun
    | .zero => ⟨.zero, by simp⟩ | .a => ⟨.a, by simp⟩ | .b => ⟨.c, by simp⟩
    | .c => ⟨.d, by simp⟩ | .one => ⟨.one, by simp⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rw [mem_pentagonSublattice] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv y := by cases y <;> rfl
  map_rel_iff' {u v} := by
    rcases u with ⟨x, hx⟩; rcases v with ⟨y, hy⟩
    change pentagonToFig1 x ≤ pentagonToFig1 y ↔ x ≤ y
    rw [mem_pentagonSublattice] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `Fig4Lattice` is not modular, witnessed by its pentagon sublattice `{zero, a, c, d, one} ≃o N₅`
(`a ≤ d`, yet `(a ⊔ c) ⊓ d = d ≠ a = a ⊔ (c ⊓ d)`). -/
theorem not_isModularLattice : ¬ IsModularLattice Fig4Lattice := fun h ↦ by
  let _ : IsModularLattice pentagonSublattice :=
    { sup_inf_le_assoc_of_le := fun {x} y {z} hxz ↦
        @IsModularLattice.sup_inf_le_assoc_of_le Fig4Lattice _ h x y z hxz }
  exact Fig1Lattice.not_isModularLattice
    (isModularLattice_of_orderIso pentagonSublatticeOrderIsoFig1.symm)

@[simp, grind =] theorem elemPOp_zero : elemPOp Fig4Lattice.zero = {.one} :=
  elemPOp_bot_eq_singleton_top
@[simp, grind =] theorem elemPOp_a : elemPOp Fig4Lattice.a = {.e} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_b : elemPOp Fig4Lattice.b = {.a, .c} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_c : elemPOp Fig4Lattice.c = {.d} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_d : elemPOp Fig4Lattice.d = {.c} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_e : elemPOp Fig4Lattice.e = {.a} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_one : elemPOp Fig4Lattice.one = {.zero} :=
  elemPOp_top_eq_singleton_bot

/-- On `Fig4Lattice`, all seven generalized pseudocomplements `x^p` are pairwise distinct, so
`glivenkoRel` reduces to equality (`Θ_p = Δ`). -/
theorem glivenkoRel_iff_eq {x y : Fig4Lattice} : glivenkoRel x y ↔ x = y := by
  rw [glivenkoRel_iff_forall_inf_eq_bot]
  cases x <;> cases y <;> decide

/-- `Θ_p` is a lattice congruence on `Fig4Lattice`. -/
theorem isGlivenkoCongruence : IsGlivenkoCongruence Fig4Lattice :=
  isGlivenkoCongruence_of_latticeHom (LatticeHom.id Fig4Lattice) fun _ _ ↦ glivenkoRel_iff_eq

/-- On `Fig4Lattice`, `glivenkoLatticeCon` equals the diagonal congruence `⊥`. -/
theorem glivenkoLatticeCon_eq_bot :
    glivenkoLatticeCon isGlivenkoCongruence = (⊥ : LatticeCon Fig4Lattice) :=
  LatticeCon.ext fun _ _ ↦ glivenkoRel_iff_eq

/-- Order isomorphism `(Fig4Lattice / Θ_p) ≃o Fig4Lattice` induced by `Θ_p = Δ`. -/
def glivenkoQuotientOrderIso :
    (glivenkoLatticeCon isGlivenkoCongruence).Quotient ≃o Fig4Lattice :=
  glivenkoQuotientOrderIsoOfRightInverse isGlivenkoCongruence (LatticeHom.id Fig4Lattice)
    (fun _ _ ↦ glivenkoRel_iff_eq) id (fun _ ↦ rfl)

/-- The Glivenko quotient `Fig4Lattice / Θ_p` is not complemented. -/
theorem not_complementedLattice_quotient :
    ¬ ComplementedLattice (glivenkoLatticeCon isGlivenkoCongruence).Quotient :=
  fun _ ↦ not_complementedLattice (complementedLattice_of_orderIso glivenkoQuotientOrderIso.symm)

/-- The Glivenko quotient `Fig4Lattice / Θ_p` is not modular. -/
theorem not_isModularLattice_quotient :
    ¬ IsModularLattice (glivenkoLatticeCon isGlivenkoCongruence).Quotient :=
  fun _ ↦ not_isModularLattice (isModularLattice_of_orderIso glivenkoQuotientOrderIso.symm)

end Fig4Lattice

/-! ### Characterization of Complemented Glivenko Quotients and `Fig5Lattice` / `Fig6Lattice` -/

section ComplementedQuotient

/-- Let `L` be a bounded lattice satisfying ACC on which `Θ_p` is a lattice congruence. Then the
quotient lattice `L / Θ_p` is complemented if and only if for every `x : L` there exists
`y ∈ elemPOp x` such that `elemPOp (x ⊔ y) = {⊥}`. -/
theorem complementedLattice_glivenkoQuotient_iff
    {L : Type*} [Lattice L] [BoundedOrder L] [WellFoundedGT L]
    (hcon : IsGlivenkoCongruence L) :
    ComplementedLattice (glivenkoLatticeCon hcon).Quotient ↔
      ∀ x : L, ∃ y ∈ elemPOp x, elemPOp (x ⊔ y) = {⊥} := by
  set c := glivenkoLatticeCon hcon
  rw [complementedLattice_iff]
  have hsurj :
      (∀ q : c.Quotient, ∃ r : c.Quotient, IsCompl q r) ↔
        ∀ x : L, ∃ z : L, IsCompl (c.mkQuotient x) (c.mkQuotient z) :=
    ⟨fun h x ↦ let ⟨r, hr⟩ := h (c.mkQuotient x)
      let ⟨z, hz⟩ := c.mkQuotient_surjective r
      ⟨z, hz ▸ hr⟩,
      fun h q ↦ LatticeCon.Quotient.ind (fun x ↦
        let ⟨z, hz⟩ := h x
        ⟨c.mkQuotient z, hz⟩) q⟩
  rw [hsurj]
  refine forall_congr' fun x ↦ ?_
  have hcompl : ∀ z : L,
      IsCompl (c.mkQuotient x) (c.mkQuotient z) ↔
        z ∈ perpElem x ∧ elemPOp (x ⊔ z) = {⊥} := fun z ↦ by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← c.mkQuotient_inf, ← c.mkQuotient_bot,
      ← c.mkQuotient_sup, ← c.mkQuotient_top, LatticeCon.mkQuotient_eq_iff,
      LatticeCon.mkQuotient_eq_iff, glivenkoLatticeCon_apply, glivenkoLatticeCon_apply,
      glivenkoRel_iff, glivenkoRel_iff, elemPOp_bot_eq_singleton_top,
      elemPOp_eq_singleton_top_iff, elemPOp_top_eq_singleton_bot, inf_comm x z,
      ← mem_perpElem_iff_inf_eq_bot]
  simp_rw [hcompl]
  refine ⟨?_, fun ⟨y, hy, hsup⟩ ↦ ⟨y, elemPOp_subset_perpElem x hy, hsup⟩⟩
  rintro ⟨z, hz, hsup⟩
  obtain ⟨y, hy, hzy⟩ := exists_mem_elemPOp_ge_iff_isOrthogonal.mpr (mem_perpElem_iff.mp hz)
  exact ⟨y, hy, elemPOp_eq_singleton_bot_of_le (sup_le_sup_left hzy x) hsup⟩

namespace Fig4Lattice

/-- In `Fig4Lattice`, `(b ⊔ a)^p = d^p = {c}`. -/
theorem elemPOp_b_sup_a : elemPOp (Fig4Lattice.b ⊔ .a) = {.c} := elemPOp_d

/-- In `Fig4Lattice`, `(b ⊔ c)^p = e^p = {a}`. -/
theorem elemPOp_b_sup_c : elemPOp (Fig4Lattice.b ⊔ .c) = {.a} := elemPOp_e

/-- Direct operator witness that `Fig4Lattice` fails the complemented-quotient condition at `x = b`:
no `y ∈ b^p = {a, c}` satisfies `(b ⊔ y)^p = {⊥}`. -/
theorem not_exists_mem_elemPOp_b_sup_eq_singleton_bot :
    ¬ ∃ y ∈ elemPOp Fig4Lattice.b, elemPOp (Fig4Lattice.b ⊔ y) = {⊥} := by
  rintro ⟨y, hy, hbot⟩
  rw [elemPOp_b, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · rw [elemPOp_b_sup_a] at hbot
    have hc : Fig4Lattice.c ∈ ({⊥} : Set Fig4Lattice) := hbot ▸ Set.mem_singleton _
    revert hc; decide
  · rw [elemPOp_b_sup_c] at hbot
    have ha : Fig4Lattice.a ∈ ({⊥} : Set Fig4Lattice) := hbot ▸ Set.mem_singleton _
    revert ha; decide

end Fig4Lattice

/-- Six-element complemented bounded lattice with atoms `a, b, c`, coatom `d` above `a` and `b`,
and top `one` covering `c` and `d`, realizing the Glivenko quotient `Fig5Lattice / Θ_p`. -/
inductive Fig6Lattice : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

namespace Fig6Lattice

/-- Explicit `Fintype` enumeration of `Fig6Lattice`. -/
instance instFintype : Fintype Fig6Lattice where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig6Lattice`. -/
def supFun : Fig6Lattice → Fig6Lattice → Fig6Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d
  | .a, .b => .d | .b, .a => .d | .a, .d => .d | .d, .a => .d | .b, .d => .d | .d, .b => .d
  | _, _ => .one

/-- Binary meet operation on `Fig6Lattice`. -/
def infFun : Fig6Lattice → Fig6Lattice → Fig6Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d
  | .a, .d => .a | .d, .a => .a | .b, .d => .b | .d, .b => .b
  | _, _ => .zero

/-- Lattice structure on `Fig6Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig6Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x := by cases x <;> decide
  le_antisymm x := by cases x <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x := by cases x <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x := by cases x <;> decide

/-- Decidable order relation `≤` on `Fig6Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig6Lattice → Fig6Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig6Lattice`. -/
instance instOrderBot : OrderBot Fig6Lattice where
  bot := .zero
  bot_le x := by cases x <;> rfl

/-- Top element `one` on `Fig6Lattice`. -/
instance instOrderTop : OrderTop Fig6Lattice where
  top := .one
  le_top x := by cases x <;> rfl

/-- Bounded-order structure on `Fig6Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig6Lattice := { instOrderBot, instOrderTop with }

/-- `Fig6Lattice` is a complemented lattice. -/
instance instComplementedLattice : ComplementedLattice Fig6Lattice where
  exists_isCompl
    | .zero => ⟨.one, IsCompl.of_eq rfl rfl⟩ | .a => ⟨.c, IsCompl.of_eq rfl rfl⟩
    | .b => ⟨.c, IsCompl.of_eq rfl rfl⟩ | .c => ⟨.d, IsCompl.of_eq rfl rfl⟩
    | .d => ⟨.c, IsCompl.of_eq rfl rfl⟩ | .one => ⟨.zero, IsCompl.of_eq rfl rfl⟩

end Fig6Lattice

/-- Seven-element non-complemented, non-pseudocomplemented bounded lattice obtained by topping
`Fig6Lattice` above a coatom `e` (`zero < a, b, c`, `a, b < d < e`, `c < e < one`), whose Glivenko
quotient `Fig5Lattice / Θ_p ≃o Fig6Lattice` is complemented. -/
inductive Fig5Lattice : Type
  | zero | a | b | c | d | e | one
  deriving DecidableEq, Repr

namespace Fig5Lattice

/-- Explicit `Fintype` enumeration of `Fig5Lattice`. -/
instance instFintype : Fintype Fig5Lattice where
  elems := {.zero, .a, .b, .c, .d, .e, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig5Lattice`. -/
def supFun : Fig5Lattice → Fig5Lattice → Fig5Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .e, _ => .e | _, .e => .e
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d
  | .a, .b => .d | .b, .a => .d | .a, .d => .d | .d, .a => .d | .b, .d => .d | .d, .b => .d
  | _, _ => .e

/-- Binary meet operation on `Fig5Lattice`. -/
def infFun : Fig5Lattice → Fig5Lattice → Fig5Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .e, y => y | x, .e => x
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d
  | .a, .d => .a | .d, .a => .a | .b, .d => .b | .d, .b => .b
  | _, _ => .zero

/-- Lattice structure on `Fig5Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig5Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x := by cases x <;> decide
  le_antisymm x := by cases x <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x := by cases x <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x := by cases x <;> decide

/-- Decidable order relation `≤` on `Fig5Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig5Lattice → Fig5Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig5Lattice`. -/
instance instOrderBot : OrderBot Fig5Lattice where
  bot := .zero
  bot_le x := by cases x <;> rfl

/-- Top element `one` on `Fig5Lattice`. -/
instance instOrderTop : OrderTop Fig5Lattice where
  top := .one
  le_top x := by cases x <;> rfl

/-- Bounded-order structure on `Fig5Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig5Lattice := { instOrderBot, instOrderTop with }

/-- Surjective projection `Fig5Lattice → Fig6Lattice` collapsing `{e, one}` to `one`. -/
def toFig6 : Fig5Lattice → Fig6Lattice
  | .zero => .zero | .a => .a | .b => .b | .c => .c | .d => .d | .e | .one => .one

/-- Right-inverse section `Fig6Lattice → Fig5Lattice` of `toFig6`. -/
def ofFig6 : Fig6Lattice → Fig5Lattice
  | .zero => .zero | .a => .a | .b => .b | .c => .c | .d => .d | .one => .one

/-- `toFig6` preserves binary joins. -/
theorem toFig6_sup (x y : Fig5Lattice) : toFig6 (x ⊔ y) = toFig6 x ⊔ toFig6 y := by
  cases x <;> cases y <;> rfl

/-- `toFig6` preserves binary meets. -/
theorem toFig6_inf (x y : Fig5Lattice) : toFig6 (x ⊓ y) = toFig6 x ⊓ toFig6 y := by
  cases x <;> cases y <;> rfl

/-- `toFig6` bundled as a surjective `LatticeHom Fig5Lattice Fig6Lattice`. -/
def toFig6LatticeHom : LatticeHom Fig5Lattice Fig6Lattice where
  toFun := toFig6
  map_sup' := toFig6_sup
  map_inf' := toFig6_inf

@[simp, grind =]
theorem toFig6LatticeHom_apply (x : Fig5Lattice) : toFig6LatticeHom x = toFig6 x := rfl

/-- `ofFig6` is a right inverse to `toFig6`. -/
theorem rightInverse_ofFig6_toFig6 : Function.RightInverse ofFig6 toFig6 :=
  fun y ↦ by cases y <;> rfl

/-- In `Fig5Lattice`, the atom `a` has no pseudocomplement (`b` and `c` annihilate `a`, while
`b ⊔ c = e` satisfies `e ⊓ a = a ≠ zero`). -/
theorem not_exists_isPseudocomplementOf_a :
    ¬ ∃ z : Fig5Lattice, IsPseudocomplementOf z .a := by
  rintro ⟨z, hz⟩
  rw [isPseudocomplementOf_iff] at hz
  have hb : Fig5Lattice.b ≤ z := (hz .b).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have hc : Fig5Lattice.c ≤ z := (hz .c).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have hea : Fig5Lattice.e ⊓ .a = ⊥ :=
    isOrthogonal_iff_inf_eq_bot.mp ((hz .e).mpr (sup_le hb hc))
  revert hea; decide

/-- `Fig5Lattice` is not pseudocomplemented. -/
theorem not_isPseudocomplementedPoset : ¬ IsPseudocomplementedPoset Fig5Lattice :=
  fun h ↦ not_exists_isPseudocomplementOf_a (h .a)

/-- In `Fig5Lattice`, the coatom `e` has no complement (`e ⊓ y = zero` forces `y = zero`, while
`e ⊔ zero = e ≠ one`). -/
theorem not_exists_isCompl_e : ¬ ∃ y : Fig5Lattice, IsCompl .e y := by
  rintro ⟨y, hy⟩
  have hinf : Fig5Lattice.e ⊓ y = ⊥ := hy.inf_eq_bot
  have hsup : Fig5Lattice.e ⊔ y = ⊤ := hy.sup_eq_top
  cases y <;> revert hinf hsup <;> decide

/-- `Fig5Lattice` is not a complemented lattice. -/
theorem not_complementedLattice : ¬ ComplementedLattice Fig5Lattice :=
  fun _ ↦ not_exists_isCompl_e (exists_isCompl Fig5Lattice.e)

@[simp, grind =] theorem elemPOp_zero : elemPOp Fig5Lattice.zero = {.one} :=
  elemPOp_bot_eq_singleton_top
@[simp, grind =] theorem elemPOp_a : elemPOp Fig5Lattice.a = {.b, .c} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_b : elemPOp Fig5Lattice.b = {.a, .c} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_c : elemPOp Fig5Lattice.c = {.d} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_d : elemPOp Fig5Lattice.d = {.c} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_e : elemPOp Fig5Lattice.e = {.zero} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_one : elemPOp Fig5Lattice.one = {.zero} :=
  elemPOp_top_eq_singleton_bot

/-- On `Fig5Lattice`, `glivenkoRel x y` holds if and only if `toFig6 x = toFig6 y`. -/
theorem glivenkoRel_iff_toFig6_eq {x y : Fig5Lattice} :
    glivenkoRel x y ↔ toFig6 x = toFig6 y := by
  rw [glivenkoRel_iff_forall_inf_eq_bot]
  cases x <;> cases y <;> decide

/-- Block decomposition `Θ_p = Δ ∪ {e, one}²` on `Fig5Lattice`. -/
theorem glivenkoRel_iff_blocks {x y : Fig5Lattice} :
    glivenkoRel x y ↔
      x = y ∨ (x ∈ ({.e, .one} : Set Fig5Lattice) ∧ y ∈ ({.e, .one} : Set Fig5Lattice)) := by
  rw [glivenkoRel_iff_toFig6_eq]
  cases x <;> cases y <;> decide

/-- `Θ_p` is a lattice congruence on `Fig5Lattice`. -/
theorem isGlivenkoCongruence : IsGlivenkoCongruence Fig5Lattice :=
  isGlivenkoCongruence_of_latticeHom toFig6LatticeHom fun _ _ ↦ glivenkoRel_iff_toFig6_eq

/-- Explicit order isomorphism `(Fig5Lattice / Θ_p) ≃o Fig6Lattice`. -/
def glivenkoQuotientOrderIsoFig6 :
    (glivenkoLatticeCon isGlivenkoCongruence).Quotient ≃o Fig6Lattice :=
  glivenkoQuotientOrderIsoOfRightInverse isGlivenkoCongruence toFig6LatticeHom
    (fun _ _ ↦ glivenkoRel_iff_toFig6_eq) ofFig6 rightInverse_ofFig6_toFig6

/-- Although `Fig5Lattice` is not complemented, its Glivenko quotient `Fig5Lattice / Θ_p` is a
complemented lattice. -/
instance instComplementedLatticeQuotient :
    ComplementedLattice (glivenkoLatticeCon isGlivenkoCongruence).Quotient :=
  complementedLattice_of_orderIso glivenkoQuotientOrderIsoFig6

end Fig5Lattice

end ComplementedQuotient

/-! ### Characterization of Modular Glivenko Quotients and `Fig7Lattice` / `Fig8Lattice` -/

section ModularQuotient

/-- Annihilator characterization of lattices with `⊥` satisfying ACC whose Glivenko quotient
`L / Θ_p` is modular: `perpElem (x ⊔ z) = perpElem z` implies
`perpElem ((x ⊔ y) ⊓ z) = perpElem (x ⊔ (y ⊓ z))` for all `x, y, z : L`. -/
theorem isModularLattice_glivenkoQuotient_iff_perpElem
    {L : Type*} [Lattice L] [OrderBot L] [WellFoundedGT L]
    (hcon : IsGlivenkoCongruence L) :
    IsModularLattice (glivenkoLatticeCon hcon).Quotient ↔
      ∀ x y z : L,
        perpElem (x ⊔ z) = perpElem z →
          perpElem ((x ⊔ y) ⊓ z) = perpElem (x ⊔ (y ⊓ z)) := by
  set c := glivenkoLatticeCon hcon
  have hmod :
      IsModularLattice c.Quotient ↔
        ∀ q₁ q₂ q₃ : c.Quotient, q₁ ≤ q₃ → (q₁ ⊔ q₂) ⊓ q₃ = q₁ ⊔ (q₂ ⊓ q₃) :=
    ⟨fun h q₁ q₂ q₃ hle ↦ @sup_inf_assoc_of_le c.Quotient _ h q₁ q₂ q₃ hle,
      fun h ↦ ⟨fun {q₁} q₂ {q₃} hle ↦ (h q₁ q₂ q₃ hle).le⟩⟩
  rw [hmod]
  refine ⟨fun h x y z hxz ↦ ?_, fun h q₁ q₂ q₃ ↦
    LatticeCon.Quotient.ind (fun x ↦ LatticeCon.Quotient.ind (fun y ↦
      LatticeCon.Quotient.ind (fun z hxz ↦ ?_) q₃) q₂) q₁⟩
  · have hle : c.mkQuotient x ≤ c.mkQuotient z := by
      rw [LatticeCon.mkQuotient_le_iff, glivenkoLatticeCon_apply, glivenkoRel_iff_perpElem_eq]
      exact hxz
    have heq := h (c.mkQuotient x) (c.mkQuotient y) (c.mkQuotient z) hle
    rw [← c.mkQuotient_sup, ← c.mkQuotient_inf, ← c.mkQuotient_inf, ← c.mkQuotient_sup,
      LatticeCon.mkQuotient_eq_iff, glivenkoLatticeCon_apply, glivenkoRel_iff_perpElem_eq] at heq
    exact heq
  · rw [LatticeCon.mkQuotient_le_iff, glivenkoLatticeCon_apply,
      glivenkoRel_iff_perpElem_eq] at hxz
    rw [← c.mkQuotient_sup, ← c.mkQuotient_inf, ← c.mkQuotient_inf, ← c.mkQuotient_sup,
      LatticeCon.mkQuotient_eq_iff, glivenkoLatticeCon_apply, glivenkoRel_iff_perpElem_eq]
    exact h x y z hxz

/-- Let `L` be a lattice with `⊥` satisfying ACC on which `Θ_p` is a lattice congruence. Then the
quotient lattice `L / Θ_p` is modular if and only if `elemPOp (x ⊔ z) = elemPOp z` implies
`elemPOp ((x ⊔ y) ⊓ z) = elemPOp (x ⊔ (y ⊓ z))` for all `x, y, z : L`. -/
theorem isModularLattice_glivenkoQuotient_iff
    {L : Type*} [Lattice L] [OrderBot L] [WellFoundedGT L]
    (hcon : IsGlivenkoCongruence L) :
    IsModularLattice (glivenkoLatticeCon hcon).Quotient ↔
      ∀ x y z : L,
        elemPOp (x ⊔ z) = elemPOp z →
          elemPOp ((x ⊔ y) ⊓ z) = elemPOp (x ⊔ (y ⊓ z)) := by
  simp_rw [isModularLattice_glivenkoQuotient_iff_perpElem hcon, ← elemPOp_eq_elemPOp_iff]

/-- Five-element modular diamond lattice `M₃` (`zero < a, b, c < one`) realizing the Glivenko
quotient `Fig7Lattice / Θ_p`. -/
inductive Fig8Lattice : Type
  | zero | a | b | c | one
  deriving DecidableEq, Repr

namespace Fig8Lattice

/-- Explicit `Fintype` enumeration of `Fig8Lattice`. -/
instance instFintype : Fintype Fig8Lattice where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig8Lattice`. -/
def supFun : Fig8Lattice → Fig8Lattice → Fig8Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .a, .a => .a | .b, .b => .b | .c, .c => .c
  | _, _ => .one

/-- Binary meet operation on `Fig8Lattice`. -/
def infFun : Fig8Lattice → Fig8Lattice → Fig8Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .a, .a => .a | .b, .b => .b | .c, .c => .c
  | _, _ => .zero

/-- Lattice structure on `Fig8Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig8Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x := by cases x <;> decide
  le_antisymm x := by cases x <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x := by cases x <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x := by cases x <;> decide

/-- Decidable order relation `≤` on `Fig8Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig8Lattice → Fig8Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig8Lattice`. -/
instance instOrderBot : OrderBot Fig8Lattice where
  bot := .zero
  bot_le x := by cases x <;> rfl

/-- Top element `one` on `Fig8Lattice`. -/
instance instOrderTop : OrderTop Fig8Lattice where
  top := .one
  le_top x := by cases x <;> rfl

/-- Bounded-order structure on `Fig8Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig8Lattice := { instOrderBot, instOrderTop with }

/-- Modularity of the five-element diamond lattice `Fig8Lattice`. -/
instance instIsModularLattice : IsModularLattice Fig8Lattice where
  sup_inf_le_assoc_of_le {x} := by cases x <;> decide

end Fig8Lattice

/-- Ten-element non-modular, non-pseudocomplemented bounded lattice consisting of three disjoint
chains `a < d < e`, `b < f`, and `c < g` between `zero` and `h` topped by `h < one`, whose Glivenko
quotient `Fig7Lattice / Θ_p ≃o Fig8Lattice` is the modular diamond `M₃`. -/
inductive Fig7Lattice : Type
  | zero | a | b | c | d | e | f | g | h | one
  deriving DecidableEq, Repr

namespace Fig7Lattice

/-- Explicit `Fintype` enumeration of `Fig7Lattice`. -/
instance instFintype : Fintype Fig7Lattice where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .h, .one}
  complete x := by cases x <;> decide

/-- Binary join operation on `Fig7Lattice`. -/
def supFun : Fig7Lattice → Fig7Lattice → Fig7Lattice
  | .zero, y => y | x, .zero => x
  | .one, _ => .one | _, .one => .one
  | .h, _ => .h | _, .h => .h
  | .a, .a => .a | .a, .d => .d | .d, .a => .d | .a, .e => .e | .e, .a => .e
  | .d, .d => .d | .d, .e => .e | .e, .d => .e | .e, .e => .e
  | .b, .b => .b | .b, .f => .f | .f, .b => .f | .f, .f => .f
  | .c, .c => .c | .c, .g => .g | .g, .c => .g | .g, .g => .g
  | _, _ => .h

/-- Binary meet operation on `Fig7Lattice`. -/
def infFun : Fig7Lattice → Fig7Lattice → Fig7Lattice
  | .one, y => y | x, .one => x
  | .zero, _ => .zero | _, .zero => .zero
  | .h, y => y | x, .h => x
  | .a, .a => .a | .a, .d => .a | .d, .a => .a | .a, .e => .a | .e, .a => .a
  | .d, .d => .d | .d, .e => .d | .e, .d => .d | .e, .e => .e
  | .b, .b => .b | .b, .f => .b | .f, .b => .b | .f, .f => .f
  | .c, .c => .c | .c, .g => .c | .g, .c => .c | .g, .g => .g
  | _, _ => .zero

/-- Lattice structure on `Fig7Lattice` with order `x ≤ y ↔ supFun x y = y`. -/
instance instLattice : Lattice Fig7Lattice where
  le x y := supFun x y = y
  le_refl x := by cases x <;> rfl
  le_trans x := by cases x <;> decide
  le_antisymm x := by cases x <;> decide
  sup := supFun
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x := by cases x <;> decide
  inf := infFun
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x := by cases x <;> decide

/-- Decidable order relation `≤` on `Fig7Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig7Lattice → Fig7Lattice → Prop) :=
  fun x y ↦ decEq (supFun x y) y

/-- Bottom element `zero` on `Fig7Lattice`. -/
instance instOrderBot : OrderBot Fig7Lattice where
  bot := .zero
  bot_le x := by cases x <;> rfl

/-- Top element `one` on `Fig7Lattice`. -/
instance instOrderTop : OrderTop Fig7Lattice where
  top := .one
  le_top x := by cases x <;> rfl

/-- Bounded-order structure on `Fig7Lattice`. -/
instance instBoundedOrder : BoundedOrder Fig7Lattice := { instOrderBot, instOrderTop with }

/-- Surjective lattice projection `Fig7Lattice → Fig8Lattice` collapsing `{a, d, e} ↦ a`,
`{b, f} ↦ b`, `{c, g} ↦ c`, and `{h, one} ↦ one`. -/
def toFig8 : Fig7Lattice → Fig8Lattice
  | .zero => .zero | .a | .d | .e => .a | .b | .f => .b | .c | .g => .c | .h | .one => .one

/-- Right-inverse section `Fig8Lattice → Fig7Lattice` of `toFig8`. -/
def ofFig8 : Fig8Lattice → Fig7Lattice
  | .zero => .zero | .a => .a | .b => .b | .c => .c | .one => .one

/-- `toFig8` preserves binary joins. -/
theorem toFig8_sup (x y : Fig7Lattice) : toFig8 (x ⊔ y) = toFig8 x ⊔ toFig8 y := by
  cases x <;> cases y <;> rfl

/-- `toFig8` preserves binary meets. -/
theorem toFig8_inf (x y : Fig7Lattice) : toFig8 (x ⊓ y) = toFig8 x ⊓ toFig8 y := by
  cases x <;> cases y <;> rfl

/-- `toFig8` bundled as a surjective `LatticeHom Fig7Lattice Fig8Lattice`. -/
def toFig8LatticeHom : LatticeHom Fig7Lattice Fig8Lattice where
  toFun := toFig8
  map_sup' := toFig8_sup
  map_inf' := toFig8_inf

@[simp, grind =]
theorem toFig8LatticeHom_apply (x : Fig7Lattice) : toFig8LatticeHom x = toFig8 x := rfl

/-- `ofFig8` is a right inverse to `toFig8`. -/
theorem rightInverse_ofFig8_toFig8 : Function.RightInverse ofFig8 toFig8 :=
  fun y ↦ by cases y <;> rfl

/-- In `Fig7Lattice`, the atom `a` has no pseudocomplement (`f` and `g` annihilate `a`, while
`f ⊔ g = h` satisfies `h ⊓ a = a ≠ zero`). -/
theorem not_exists_isPseudocomplementOf_a :
    ¬ ∃ z : Fig7Lattice, IsPseudocomplementOf z .a := by
  rintro ⟨z, hz⟩
  rw [isPseudocomplementOf_iff] at hz
  have hf : Fig7Lattice.f ≤ z := (hz .f).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have hg : Fig7Lattice.g ≤ z := (hz .g).mp (isOrthogonal_iff_inf_eq_bot.mpr rfl)
  have hha : Fig7Lattice.h ⊓ .a = ⊥ :=
    isOrthogonal_iff_inf_eq_bot.mp ((hz .h).mpr (sup_le hf hg))
  revert hha; decide

/-- `Fig7Lattice` is not pseudocomplemented. -/
theorem not_isPseudocomplementedPoset : ¬ IsPseudocomplementedPoset Fig7Lattice :=
  fun h ↦ not_exists_isPseudocomplementOf_a (h .a)

/-- `Fig7Lattice` is not modular (`a ≤ d`, yet `(a ⊔ b) ⊓ d = d ≠ a = a ⊔ (b ⊓ d)`). -/
theorem not_isModularLattice : ¬ IsModularLattice Fig7Lattice := fun h ↦ by
  have had : Fig7Lattice.a ≤ .d := by decide
  have hmod : (Fig7Lattice.a ⊔ .b) ⊓ .d ≤ .a ⊔ (.b ⊓ .d) :=
    @IsModularLattice.sup_inf_le_assoc_of_le Fig7Lattice _ h .a .b .d had
  revert hmod; decide

@[simp, grind =] theorem elemPOp_zero : elemPOp Fig7Lattice.zero = {.one} :=
  elemPOp_bot_eq_singleton_top
@[simp, grind =] theorem elemPOp_a : elemPOp Fig7Lattice.a = {.f, .g} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_b : elemPOp Fig7Lattice.b = {.e, .g} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_c : elemPOp Fig7Lattice.c = {.e, .f} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_d : elemPOp Fig7Lattice.d = {.f, .g} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_e : elemPOp Fig7Lattice.e = {.f, .g} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_f : elemPOp Fig7Lattice.f = {.e, .g} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_g : elemPOp Fig7Lattice.g = {.e, .f} :=
  elemPOp_eq_pair_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_h : elemPOp Fig7Lattice.h = {.zero} :=
  elemPOp_eq_singleton_of_forall fun x ↦ by cases x <;> decide
@[simp, grind =] theorem elemPOp_one : elemPOp Fig7Lattice.one = {.zero} :=
  elemPOp_top_eq_singleton_bot

/-- On `Fig7Lattice`, `glivenkoRel x y` holds if and only if `toFig8 x = toFig8 y`. -/
theorem glivenkoRel_iff_toFig8_eq {x y : Fig7Lattice} :
    glivenkoRel x y ↔ toFig8 x = toFig8 y := by
  rw [glivenkoRel_iff_forall_inf_eq_bot]
  cases x <;> cases y <;> decide

/-- Five-block partition formula
`Θ_p = {zero}² ∪ {a, d, e}² ∪ {b, f}² ∪ {c, g}² ∪ {h, one}²` on `Fig7Lattice`. -/
theorem glivenkoRel_iff_blocks {x y : Fig7Lattice} :
    glivenkoRel x y ↔
      (x ∈ ({.zero} : Set Fig7Lattice) ∧ y ∈ ({.zero} : Set Fig7Lattice)) ∨
      (x ∈ ({.a, .d, .e} : Set Fig7Lattice) ∧ y ∈ ({.a, .d, .e} : Set Fig7Lattice)) ∨
      (x ∈ ({.b, .f} : Set Fig7Lattice) ∧ y ∈ ({.b, .f} : Set Fig7Lattice)) ∨
      (x ∈ ({.c, .g} : Set Fig7Lattice) ∧ y ∈ ({.c, .g} : Set Fig7Lattice)) ∨
      (x ∈ ({.h, .one} : Set Fig7Lattice) ∧ y ∈ ({.h, .one} : Set Fig7Lattice)) := by
  rw [glivenkoRel_iff_toFig8_eq]
  cases x <;> cases y <;> decide

/-- `Θ_p` is a lattice congruence on `Fig7Lattice`. -/
theorem isGlivenkoCongruence : IsGlivenkoCongruence Fig7Lattice :=
  isGlivenkoCongruence_of_latticeHom toFig8LatticeHom fun _ _ ↦ glivenkoRel_iff_toFig8_eq

/-- Explicit order isomorphism `(Fig7Lattice / Θ_p) ≃o Fig8Lattice`. -/
def glivenkoQuotientOrderIsoFig8 :
    (glivenkoLatticeCon isGlivenkoCongruence).Quotient ≃o Fig8Lattice :=
  glivenkoQuotientOrderIsoOfRightInverse isGlivenkoCongruence toFig8LatticeHom
    (fun _ _ ↦ glivenkoRel_iff_toFig8_eq) ofFig8 rightInverse_ofFig8_toFig8

/-- Although `Fig7Lattice` is not modular, its Glivenko quotient `Fig7Lattice / Θ_p` is a modular
lattice. -/
instance instIsModularLatticeQuotient :
    IsModularLattice (glivenkoLatticeCon isGlivenkoCongruence).Quotient :=
  isModularLattice_of_orderIso glivenkoQuotientOrderIsoFig8

end Fig7Lattice

end ModularQuotient

end Papers.arxiv_2610_35988
