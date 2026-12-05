module

/- Source paper attribution (adapted work):
Title: The Cayley graph of a quandle
Authors: David Dolžan, Bogdana Oliynyk
Source: arXiv:2604.17011 (v1), https://arxiv.org/abs/2604.17011
Copyright: Copyright (c) 2026 David Dolžan, Bogdana Oliynyk
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2604_17011.Defs

/-!
# Cayley Digraphs of Conjugation Quandles

This module characterizes the right Cayley digraph `Γ_Q` of conjugation quandles
`Quandle.Conj G` and `(Quandle.Conj G)ᵐᵒᵖ` (matching `x ▷ y = y⁻¹ * x * y`) from Section 3 of
`arXiv:2604.17011v1` (Proposition 3.2), including both strongly connected component (SCC) and
weakly connected component (WCC) characterizations, together with a concrete non-abelian witness
on `Equiv.Perm (Fin 3)`.

## Main declarations

- `Papers.arxiv_2604_17011.cayleyDigraph_conj_adj_iff`,
  `cayleyDigraph_conjOpposite_adj_op_iff`, `cayleyDigraph_conjOpposite_adj_iff`,
  `cayleyDigraphConjIsoOpposite`: adjacency is group conjugacy `IsConj`, and the Cayley digraphs
  of `Quandle.Conj G` and `(Quandle.Conj G)ᵐᵒᵖ` are canonically isomorphic.
- `isSymmetric_cayleyDigraph_conj`, `isSymmetric_cayleyDigraph_conjOpposite`: symmetry of the
  Cayley digraph for every group `G`.
- `toSCC_cayleyDigraph_conj_eq_iff`, `toSCC_cayleyDigraph_conjOpposite_eq_iff`,
  `toWCC_cayleyDigraph_conj_eq_iff`, `toWCC_cayleyDigraph_conjOpposite_eq_iff`,
  `carrier_toSCC_cayleyDigraph_conj`, `carrier_toWCC_cayleyDigraph_conj`,
  `carrier_toSCC_cayleyDigraph_conjOpposite`, `carrier_toWCC_cayleyDigraph_conjOpposite`:
  identification of strong and weak component carriers with conjugacy classes.
- `sccEquivConjClasses`, `wccEquivConjClasses`, `sccEquivConjClassesOpposite`,
  `wccEquivConjClassesOpposite`: canonical bijections between SCCs/WCCs and `ConjClasses G`.
- `isCompleteDirected_induce_scc_cayleyDigraph_conj`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_conj`,
  `isCompleteDirected_induce_scc_cayleyDigraph_conjOpposite`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_conjOpposite`: every connected component induces a
  complete directed subgraph.
- `conj_perm_fin3_witness`: concrete non-abelian instantiation on `Equiv.Perm (Fin 3)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2604.17011v1`, Section 3):
- Proposition 3.2: `cayleyDigraph_conj_adj_iff`,
  `cayleyDigraph_conjOpposite_adj_op_iff`, `cayleyDigraph_conjOpposite_adj_iff`,
  `cayleyDigraphConjIsoOpposite`, `isSymmetric_cayleyDigraph_conj`,
  `isSymmetric_cayleyDigraph_conjOpposite`, `toSCC_cayleyDigraph_conj_eq_iff`,
  `toSCC_cayleyDigraph_conjOpposite_eq_iff`, `toWCC_cayleyDigraph_conj_eq_iff`,
  `toWCC_cayleyDigraph_conjOpposite_eq_iff`, `carrier_toSCC_cayleyDigraph_conj`,
  `carrier_toWCC_cayleyDigraph_conj`, `carrier_toSCC_cayleyDigraph_conjOpposite`,
  `carrier_toWCC_cayleyDigraph_conjOpposite`, `sccEquivConjClasses`, `wccEquivConjClasses`,
  `sccEquivConjClassesOpposite`, `wccEquivConjClassesOpposite`,
  `isReflexiveCompleteOn_scc_cayleyDigraph_conj`,
  `isCompleteDirected_induce_scc_cayleyDigraph_conj`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_conj`,
  `isReflexiveCompleteOn_scc_cayleyDigraph_conjOpposite`,
  `isCompleteDirected_induce_scc_cayleyDigraph_conjOpposite`,
  `isCompleteDirected_induce_wcc_cayleyDigraph_conjOpposite`, `conj_perm_fin3_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quandles Papers.arxiv_2604_17011

namespace Papers.arxiv_2604_17011

/-! ### Conjugation Quandles -/

section Conjugation

variable {G : Type*} [Group G]

/-- In the Cayley digraph of `Quandle.Conj G`, there is a directed arc `a → c` if and only if
`a` and `c` are conjugate in `G`. -/
theorem cayleyDigraph_conj_adj_iff (a c : Quandle.Conj G) :
    (cayleyDigraph (Quandle.Conj G)).Adj a c ↔ IsConj (a : G) (c : G) := by
  rw [cayleyDigraph_adj]
  simp only [conj_rightAct]
  exact isConj_iff.symm

/-- In the Cayley digraph of the opposite conjugation quandle `(Quandle.Conj G)ᵐᵒᵖ` (matching
`x ▷ y = y⁻¹ * x * y`), there is a directed arc `.op a → .op c` if and only if `a` and `c` are
conjugate in `G`. -/
theorem cayleyDigraph_conjOpposite_adj_op_iff (a c : G) :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).Adj
        (MulOpposite.op (a : Quandle.Conj G)) (MulOpposite.op (c : Quandle.Conj G)) ↔
      IsConj a c := by
  rw [cayleyDigraph_adj, MulOpposite.exists]
  constructor
  · rintro ⟨b, hb⟩
    rw [conjOpposite_rightAct, MulOpposite.op_inj] at hb
    exact isConj_iff.mpr ⟨b⁻¹, by simpa only [inv_inv] using hb⟩
  · intro h
    obtain ⟨b, hb⟩ := isConj_iff.mp h
    refine ⟨b⁻¹, ?_⟩
    rw [conjOpposite_rightAct, MulOpposite.op_inj, inv_inv]
    exact hb

/-- General adjacency characterization for `cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ`: `x → y` holds
if and only if `MulOpposite.unop x` and `MulOpposite.unop y` are conjugate in `G`. -/
theorem cayleyDigraph_conjOpposite_adj_iff (x y : (Quandle.Conj G)ᵐᵒᵖ) :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).Adj x y ↔
      IsConj (MulOpposite.unop x : G) (MulOpposite.unop y : G) := by
  induction x using MulOpposite.rec' with
  | h a =>
    induction y using MulOpposite.rec' with
    | h c => exact cayleyDigraph_conjOpposite_adj_op_iff a c

variable (G) in
/-- Canonical digraph isomorphism between `cayleyDigraph (Quandle.Conj G)` and
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ`, induced by the inversion equivalence
`Quandle.conjEquivOpposite G`. -/
def cayleyDigraphConjIsoOpposite :
    (cayleyDigraph (Quandle.Conj G)).Iso (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ) :=
  cayleyDigraphIsoOfShelfEquiv (Quandle.conjEquivOpposite G)

/-- Forward evaluation of `cayleyDigraphConjIsoOpposite G`. -/
@[simp] theorem cayleyDigraphConjIsoOpposite_apply (x : Quandle.Conj G) :
    cayleyDigraphConjIsoOpposite G x = MulOpposite.op ((x : G)⁻¹ : Quandle.Conj G) := rfl

/-- Inverse evaluation of `cayleyDigraphConjIsoOpposite G`. -/
@[simp] theorem cayleyDigraphConjIsoOpposite_symm_apply (y : (Quandle.Conj G)ᵐᵒᵖ) :
    (cayleyDigraphConjIsoOpposite G).symm y = (((MulOpposite.unop y : Quandle.Conj G) : G)⁻¹ :
      Quandle.Conj G) := rfl

variable (G) in
/-- For every group `G`, the Cayley digraph of `Quandle.Conj G` is symmetric. -/
theorem isSymmetric_cayleyDigraph_conj :
    (cayleyDigraph (Quandle.Conj G)).IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  intro a c hac
  exact (cayleyDigraph_conj_adj_iff c a).mpr ((cayleyDigraph_conj_adj_iff a c).mp hac).symm

variable (G) in
/-- For every group `G`, the Cayley digraph of `(Quandle.Conj G)ᵐᵒᵖ` is symmetric. -/
theorem isSymmetric_cayleyDigraph_conjOpposite :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).IsSymmetric := by
  rw [Digraph.isSymmetric_iff]
  intro x y hxy
  exact (cayleyDigraph_conjOpposite_adj_iff y x).mpr
    ((cayleyDigraph_conjOpposite_adj_iff x y).mp hxy).symm

private lemma isConj_of_reflTransGen_conj {a c : Quandle.Conj G}
    (h : Relation.ReflTransGen (cayleyDigraph (Quandle.Conj G)).Adj a c) :
    IsConj (a : G) (c : G) := by
  induction h with
  | refl => exact IsConj.refl _
  | tail _ hbc ih => exact ih.trans ((cayleyDigraph_conj_adj_iff _ _).mp hbc)

private lemma isConj_of_reflTransGen_conjOpposite {x y : (Quandle.Conj G)ᵐᵒᵖ}
    (h : Relation.ReflTransGen (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).Adj x y) :
    IsConj (MulOpposite.unop x : G) (MulOpposite.unop y : G) := by
  induction h with
  | refl => exact IsConj.refl _
  | tail _ hbc ih => exact ih.trans ((cayleyDigraph_conjOpposite_adj_iff _ _).mp hbc)

/-- Two elements of `Quandle.Conj G` lie in the same strongly connected component of
`cayleyDigraph (Quandle.Conj G)` if and only if they are conjugate in `G`. -/
theorem toSCC_cayleyDigraph_conj_eq_iff {a c : Quandle.Conj G} :
    (cayleyDigraph (Quandle.Conj G)).toSCC a = (cayleyDigraph (Quandle.Conj G)).toSCC c ↔
      IsConj (a : G) (c : G) := by
  rw [Digraph.toSCC_eq_iff]
  refine ⟨fun ⟨hac, _⟩ ↦ isConj_of_reflTransGen_conj hac, fun h ↦ ?_⟩
  exact ⟨.single ((cayleyDigraph_conj_adj_iff a c).mpr h),
    .single ((cayleyDigraph_conj_adj_iff c a).mpr h.symm)⟩

/-- Two elements of `(Quandle.Conj G)ᵐᵒᵖ` lie in the same strongly connected component of
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` if and only if their unwrapped values are conjugate in `G`. -/
theorem toSCC_cayleyDigraph_conjOpposite_eq_iff {x y : (Quandle.Conj G)ᵐᵒᵖ} :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC x =
        (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC y ↔
      IsConj (MulOpposite.unop x : G) (MulOpposite.unop y : G) := by
  rw [Digraph.toSCC_eq_iff]
  refine ⟨fun ⟨hxy, _⟩ ↦ isConj_of_reflTransGen_conjOpposite hxy, fun h ↦ ?_⟩
  exact ⟨.single ((cayleyDigraph_conjOpposite_adj_iff x y).mpr h),
    .single ((cayleyDigraph_conjOpposite_adj_iff y x).mpr h.symm)⟩

/-- Two elements of `Quandle.Conj G` lie in the same weakly connected component of
`cayleyDigraph (Quandle.Conj G)` if and only if they are conjugate in `G`. -/
theorem toWCC_cayleyDigraph_conj_eq_iff {a c : Quandle.Conj G} :
    (cayleyDigraph (Quandle.Conj G)).toWCC a = (cayleyDigraph (Quandle.Conj G)).toWCC c ↔
      IsConj (a : G) (c : G) :=
  (isSymmetric_toWCC_eq_iff_toSCC_eq (isSymmetric_cayleyDigraph_conj G)).trans
    toSCC_cayleyDigraph_conj_eq_iff

/-- Two elements of `(Quandle.Conj G)ᵐᵒᵖ` lie in the same weakly connected component of
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` if and only if their unwrapped values are conjugate in `G`. -/
theorem toWCC_cayleyDigraph_conjOpposite_eq_iff {x y : (Quandle.Conj G)ᵐᵒᵖ} :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toWCC x =
        (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toWCC y ↔
      IsConj (MulOpposite.unop x : G) (MulOpposite.unop y : G) :=
  (isSymmetric_toWCC_eq_iff_toSCC_eq (isSymmetric_cayleyDigraph_conjOpposite G)).trans
    toSCC_cayleyDigraph_conjOpposite_eq_iff

/-- The carrier of the strongly connected component of `a` in `cayleyDigraph (Quandle.Conj G)`
equals the conjugacy class carrier `(ConjClasses.mk (a : G)).carrier`. -/
theorem carrier_toSCC_cayleyDigraph_conj (a : Quandle.Conj G) :
    ((cayleyDigraph (Quandle.Conj G)).toSCC a).carrier = (ConjClasses.mk (a : G)).carrier := by
  ext c
  rw [Digraph.SCC.mem_carrier, toSCC_cayleyDigraph_conj_eq_iff,
    ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]

/-- The carrier of the weakly connected component of `a` in `cayleyDigraph (Quandle.Conj G)`
equals the conjugacy class carrier `(ConjClasses.mk (a : G)).carrier`. -/
theorem carrier_toWCC_cayleyDigraph_conj (a : Quandle.Conj G) :
    ((cayleyDigraph (Quandle.Conj G)).toWCC a).carrier = (ConjClasses.mk (a : G)).carrier := by
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_conj G),
    carrier_toSCC_cayleyDigraph_conj]

/-- Membership characterization for the carrier of a strongly connected component in
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ`. -/
theorem mem_carrier_toSCC_cayleyDigraph_conjOpposite_iff (a : G) (x : (Quandle.Conj G)ᵐᵒᵖ) :
    x ∈ ((cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC
        (MulOpposite.op (a : Quandle.Conj G))).carrier ↔
      (MulOpposite.unop x : G) ∈ (ConjClasses.mk a).carrier := by
  rw [Digraph.SCC.mem_carrier, toSCC_cayleyDigraph_conjOpposite_eq_iff,
    MulOpposite.unop_op, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]

/-- The carrier of the strongly connected component of `.op a` in
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` is the image of `(ConjClasses.mk a).carrier` under
`MulOpposite.op`. -/
theorem carrier_toSCC_cayleyDigraph_conjOpposite (a : G) :
    ((cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC
        (MulOpposite.op (a : Quandle.Conj G))).carrier =
      MulOpposite.op '' (ConjClasses.mk a).carrier := by
  ext x
  rw [mem_carrier_toSCC_cayleyDigraph_conjOpposite_iff]
  constructor
  · intro hx
    exact ⟨MulOpposite.unop x, hx, MulOpposite.op_unop x⟩
  · rintro ⟨g, hg, rfl⟩
    exact hg

/-- The carrier of the weakly connected component of `.op a` in
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` is the image of `(ConjClasses.mk a).carrier` under
`MulOpposite.op`. -/
theorem carrier_toWCC_cayleyDigraph_conjOpposite (a : G) :
    ((cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toWCC
        (MulOpposite.op (a : Quandle.Conj G))).carrier =
      MulOpposite.op '' (ConjClasses.mk a).carrier := by
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_conjOpposite G),
    carrier_toSCC_cayleyDigraph_conjOpposite]

variable (G) in
/-- Canonical bijection between the strongly connected components of
`cayleyDigraph (Quandle.Conj G)` and `ConjClasses G`. -/
def sccEquivConjClasses :
    (cayleyDigraph (Quandle.Conj G)).SCC ≃ ConjClasses G where
  toFun C := Quotient.liftOn C (fun a : Quandle.Conj G ↦ ConjClasses.mk (a : G)) fun a b h ↦
    ConjClasses.mk_eq_mk_iff_isConj.mpr
      (toSCC_cayleyDigraph_conj_eq_iff.mp
        (Digraph.toSCC_eq_iff.mpr
          ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
           Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩))
  invFun K := Quotient.liftOn K
    (fun a : G ↦ (cayleyDigraph (Quandle.Conj G)).toSCC (a : Quandle.Conj G))
    fun _ _ h ↦ toSCC_cayleyDigraph_conj_eq_iff.mpr h
  left_inv C := by
    obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.Conj G)).toSCC_surjective C
    rfl
  right_inv K := by
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
    rfl

/-- Evaluation of `sccEquivConjClasses G` on `toSCC a`. -/
@[simp, grind =] theorem sccEquivConjClasses_toSCC (a : Quandle.Conj G) :
    sccEquivConjClasses G ((cayleyDigraph (Quandle.Conj G)).toSCC a) =
      ConjClasses.mk (a : G) := rfl

/-- Evaluation of `(sccEquivConjClasses G).symm` on `ConjClasses.mk a`. -/
@[simp, grind =] theorem sccEquivConjClasses_symm_mk (a : G) :
    (sccEquivConjClasses G).symm (ConjClasses.mk a) =
      (cayleyDigraph (Quandle.Conj G)).toSCC (a : Quandle.Conj G) := rfl

/-- Under `(sccEquivConjClasses G).symm`, the SCC carrier of `K : ConjClasses G` coincides with
`K.carrier`. -/
theorem carrier_sccEquivConjClasses_symm (K : ConjClasses G) :
    ((sccEquivConjClasses G).symm K).carrier = K.carrier := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
  exact carrier_toSCC_cayleyDigraph_conj a

variable (G) in
/-- Canonical bijection between the weakly connected components of
`cayleyDigraph (Quandle.Conj G)` and `ConjClasses G`. -/
def wccEquivConjClasses :
    (cayleyDigraph (Quandle.Conj G)).WCC ≃ ConjClasses G :=
  (sccEquivWCCOfIsSymmetric (isSymmetric_cayleyDigraph_conj G)).symm.trans
    (sccEquivConjClasses G)

/-- Evaluation of `wccEquivConjClasses G` on `toWCC a`. -/
@[simp, grind =] theorem wccEquivConjClasses_toWCC (a : Quandle.Conj G) :
    wccEquivConjClasses G ((cayleyDigraph (Quandle.Conj G)).toWCC a) =
      ConjClasses.mk (a : G) := by
  simp only [wccEquivConjClasses, Equiv.trans_apply,
    sccEquivWCCOfIsSymmetric_symm_toWCC, sccEquivConjClasses_toSCC]

/-- Evaluation of `(wccEquivConjClasses G).symm` on `ConjClasses.mk a`. -/
@[simp, grind =] theorem wccEquivConjClasses_symm_mk (a : G) :
    (wccEquivConjClasses G).symm (ConjClasses.mk a) =
      (cayleyDigraph (Quandle.Conj G)).toWCC (a : Quandle.Conj G) := by
  simp only [wccEquivConjClasses, Equiv.symm_trans_apply, Equiv.symm_symm,
    sccEquivConjClasses_symm_mk, sccEquivWCCOfIsSymmetric_toSCC]

/-- Under `(wccEquivConjClasses G).symm`, the WCC carrier of `K : ConjClasses G` coincides with
`K.carrier`. -/
theorem carrier_wccEquivConjClasses_symm (K : ConjClasses G) :
    ((wccEquivConjClasses G).symm K).carrier = K.carrier := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
  rw [wccEquivConjClasses_symm_mk]
  exact carrier_toWCC_cayleyDigraph_conj a

variable (G) in
/-- Canonical bijection between the strongly connected components of
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` and `ConjClasses G`. -/
def sccEquivConjClassesOpposite :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).SCC ≃ ConjClasses G where
  toFun C := Quotient.liftOn C
    (fun x : (Quandle.Conj G)ᵐᵒᵖ ↦ ConjClasses.mk (MulOpposite.unop x : G)) fun x y h ↦
    ConjClasses.mk_eq_mk_iff_isConj.mpr
      (toSCC_cayleyDigraph_conjOpposite_eq_iff.mp
        (Digraph.toSCC_eq_iff.mpr
          ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.1,
           Digraph.nonempty_arrowWalk_iff_reflTransGen.mp h.2⟩))
  invFun K := Quotient.liftOn K
    (fun a : G ↦ (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC (MulOpposite.op (a : Quandle.Conj G)))
    fun _ _ h ↦ toSCC_cayleyDigraph_conjOpposite_eq_iff.mpr h
  left_inv C := by
    obtain ⟨x, rfl⟩ := (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC_surjective C
    induction x using MulOpposite.rec' with
    | h a => rfl
  right_inv K := by
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
    rfl

/-- Evaluation of `sccEquivConjClassesOpposite G` on `toSCC x`. -/
@[simp, grind =] theorem sccEquivConjClassesOpposite_toSCC (x : (Quandle.Conj G)ᵐᵒᵖ) :
    sccEquivConjClassesOpposite G ((cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC x) =
      ConjClasses.mk (MulOpposite.unop x : G) := rfl

/-- Evaluation of `(sccEquivConjClassesOpposite G).symm` on `ConjClasses.mk a`. -/
@[simp, grind =] theorem sccEquivConjClassesOpposite_symm_mk (a : G) :
    (sccEquivConjClassesOpposite G).symm (ConjClasses.mk a) =
      (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toSCC (MulOpposite.op (a : Quandle.Conj G)) := rfl

/-- Under `(sccEquivConjClassesOpposite G).symm`, the SCC carrier of `K : ConjClasses G` is
`MulOpposite.op '' K.carrier`. -/
theorem carrier_sccEquivConjClassesOpposite_symm (K : ConjClasses G) :
    ((sccEquivConjClassesOpposite G).symm K).carrier = MulOpposite.op '' K.carrier := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
  exact carrier_toSCC_cayleyDigraph_conjOpposite a

variable (G) in
/-- Canonical bijection between the weakly connected components of
`cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` and `ConjClasses G`. -/
def wccEquivConjClassesOpposite :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).WCC ≃ ConjClasses G :=
  (sccEquivWCCOfIsSymmetric (isSymmetric_cayleyDigraph_conjOpposite G)).symm.trans
    (sccEquivConjClassesOpposite G)

/-- Evaluation of `wccEquivConjClassesOpposite G` on `toWCC x`. -/
@[simp, grind =] theorem wccEquivConjClassesOpposite_toWCC (x : (Quandle.Conj G)ᵐᵒᵖ) :
    wccEquivConjClassesOpposite G ((cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toWCC x) =
      ConjClasses.mk (MulOpposite.unop x : G) := by
  simp only [wccEquivConjClassesOpposite, Equiv.trans_apply,
    sccEquivWCCOfIsSymmetric_symm_toWCC, sccEquivConjClassesOpposite_toSCC]

/-- Evaluation of `(wccEquivConjClassesOpposite G).symm` on `ConjClasses.mk a`. -/
@[simp, grind =] theorem wccEquivConjClassesOpposite_symm_mk (a : G) :
    (wccEquivConjClassesOpposite G).symm (ConjClasses.mk a) =
      (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toWCC (MulOpposite.op (a : Quandle.Conj G)) := by
  simp only [wccEquivConjClassesOpposite, Equiv.symm_trans_apply, Equiv.symm_symm,
    sccEquivConjClassesOpposite_symm_mk, sccEquivWCCOfIsSymmetric_toSCC]

/-- Under `(wccEquivConjClassesOpposite G).symm`, the WCC carrier of `K : ConjClasses G` is
`MulOpposite.op '' K.carrier`. -/
theorem carrier_wccEquivConjClassesOpposite_symm (K : ConjClasses G) :
    ((wccEquivConjClassesOpposite G).symm K).carrier = MulOpposite.op '' K.carrier := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective K
  rw [wccEquivConjClassesOpposite_symm_mk]
  exact carrier_toWCC_cayleyDigraph_conjOpposite a

/-- Every strongly connected component of `cayleyDigraph (Quandle.Conj G)` is reflexively
complete on its carrier. -/
theorem isReflexiveCompleteOn_scc_cayleyDigraph_conj
    (C : (cayleyDigraph (Quandle.Conj G)).SCC) :
    (cayleyDigraph (Quandle.Conj G)).IsReflexiveCompleteOn C.carrier := by
  rw [Digraph.isReflexiveCompleteOn_iff]
  intro u hu v hv
  rw [Digraph.SCC.mem_carrier] at hu hv
  exact (cayleyDigraph_conj_adj_iff u v).mpr
    (toSCC_cayleyDigraph_conj_eq_iff.mp (hu.trans hv.symm))

/-- Every strongly connected component of `cayleyDigraph (Quandle.Conj G)` induces a complete
directed subgraph. -/
theorem isCompleteDirected_induce_scc_cayleyDigraph_conj
    (C : (cayleyDigraph (Quandle.Conj G)).SCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.Conj G)).induce C.carrier) :=
  isCompleteDirected_induce_iff.mpr (isReflexiveCompleteOn_scc_cayleyDigraph_conj C)

/-- Every weakly connected component of `cayleyDigraph (Quandle.Conj G)` induces a complete
directed subgraph. -/
theorem isCompleteDirected_induce_wcc_cayleyDigraph_conj
    (W : (cayleyDigraph (Quandle.Conj G)).WCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.Conj G)).induce W.carrier) := by
  obtain ⟨a, rfl⟩ := (cayleyDigraph (Quandle.Conj G)).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_conj G)]
  exact isCompleteDirected_induce_scc_cayleyDigraph_conj _

/-- Every strongly connected component of `cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` is reflexively
complete on its carrier. -/
theorem isReflexiveCompleteOn_scc_cayleyDigraph_conjOpposite
    (C : (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).SCC) :
    (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).IsReflexiveCompleteOn C.carrier := by
  rw [Digraph.isReflexiveCompleteOn_iff]
  intro x hx y hy
  rw [Digraph.SCC.mem_carrier] at hx hy
  exact (cayleyDigraph_conjOpposite_adj_iff x y).mpr
    (toSCC_cayleyDigraph_conjOpposite_eq_iff.mp (hx.trans hy.symm))

/-- Every strongly connected component of `cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` induces a
complete directed subgraph. -/
theorem isCompleteDirected_induce_scc_cayleyDigraph_conjOpposite
    (C : (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).SCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).induce C.carrier) :=
  isCompleteDirected_induce_iff.mpr (isReflexiveCompleteOn_scc_cayleyDigraph_conjOpposite C)

/-- Every weakly connected component of `cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ` induces a complete
directed subgraph. -/
theorem isCompleteDirected_induce_wcc_cayleyDigraph_conjOpposite
    (W : (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).WCC) :
    IsCompleteDirected ((cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).induce W.carrier) := by
  obtain ⟨x, rfl⟩ := (cayleyDigraph (Quandle.Conj G)ᵐᵒᵖ).toWCC_surjective W
  rw [isSymmetric_carrier_toWCC_eq (isSymmetric_cayleyDigraph_conjOpposite G)]
  exact isCompleteDirected_induce_scc_cayleyDigraph_conjOpposite _

/-- Concrete non-abelian witness on `Equiv.Perm (Fin 3)`: in
`cayleyDigraph (Quandle.Conj (Equiv.Perm (Fin 3)))ᵐᵒᵖ`, the transpositions `(0 1)` and `(0 2)`
are distinct and joined by a directed arc `(0 1) → (0 2)`, the identity `1` is not adjacent to
`(0 1)`, and every strongly connected component induces a complete directed subgraph. -/
theorem conj_perm_fin3_witness :
    MulOpposite.op ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) :
        Quandle.Conj (Equiv.Perm (Fin 3))) ≠
      MulOpposite.op ((Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3)) :
        Quandle.Conj (Equiv.Perm (Fin 3))) ∧
    (cayleyDigraph (Quandle.Conj (Equiv.Perm (Fin 3)))ᵐᵒᵖ).Adj
      (MulOpposite.op ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) :
        Quandle.Conj (Equiv.Perm (Fin 3))))
      (MulOpposite.op ((Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3)) :
        Quandle.Conj (Equiv.Perm (Fin 3)))) ∧
    ¬ (cayleyDigraph (Quandle.Conj (Equiv.Perm (Fin 3)))ᵐᵒᵖ).Adj
      (MulOpposite.op ((1 : Equiv.Perm (Fin 3)) :
        Quandle.Conj (Equiv.Perm (Fin 3))))
      (MulOpposite.op ((Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) :
        Quandle.Conj (Equiv.Perm (Fin 3)))) ∧
    ∀ C : (cayleyDigraph (Quandle.Conj (Equiv.Perm (Fin 3)))ᵐᵒᵖ).SCC,
      IsCompleteDirected
        ((cayleyDigraph (Quandle.Conj (Equiv.Perm (Fin 3)))ᵐᵒᵖ).induce C.carrier) := by
  refine ⟨?_, ?_, ?_, isCompleteDirected_induce_scc_cayleyDigraph_conjOpposite⟩
  · intro h
    have h0 := DFunLike.congr_fun (MulOpposite.op_inj.mp h) (0 : Fin 3)
    exact absurd h0 (by decide)
  · rw [cayleyDigraph_conjOpposite_adj_op_iff, isConj_iff]
    refine ⟨Equiv.swap (1 : Fin 3) 2, ?_⟩
    ext i
    fin_cases i <;> decide
  · rw [cayleyDigraph_conjOpposite_adj_op_iff, isConj_iff]
    rintro ⟨c, hc⟩
    simp only [mul_one, mul_inv_cancel] at hc
    have h0 := DFunLike.congr_fun hc (0 : Fin 3)
    exact absurd h0 (by decide)

end Conjugation

end Papers.arxiv_2604_17011
