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
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Tactic.Group

/-!
# Regularity of Generalized Alexander Cayley Digraphs and the `S_4` Example

This module formalizes Lemma 4.1, Theorem 4.2, and
Example 4.3 with Figure 2 from Section 4 of `arXiv:2604.17011v1`:

1. **Fixed-point subgroup and right-translation fibers** (Lemma 4.1):
   `fixedPointsSubgroup φ` (`{g : G | φ g = g}` via `MonoidHom.eqLocus`), characterization
   `genAlexander_rightAct_eq_iff` (`x ▷ y = x ▷ z ↔ φ (y * z⁻¹) = y * z⁻¹`), and the dual
   preimage map `genAlexanderLeftPreimage` (`g_z(y) = φ⁻¹(z * y⁻¹) * y`).
2. **Regularity of `cayleyDigraph (Quandle.GenAlexander G φ)`** (Theorem 4.2):
   explicit bijections from `outNeighborSet x` and `inNeighborSet z` to `G ⧸ fixedPointsSubgroup φ`
   for arbitrary groups `G`, cardinal and `Nat.card` index identities, and finite regularity
   `(cayleyDigraph (Quandle.GenAlexander G φ)).IsRegularOfDegree (fixedPointsSubgroup φ).index`
   for `[Fintype G]`, together with a repaired right-coset fiber statement and a
   `Equiv.Perm (Fin 3)` counterexample witnessing that fibers are right cosets rather than left
   cosets.
3. **Example 4.3 and Figure 2 on `S_4`**:
   `s4Swap := Equiv.swap (0 : Fin 4) 1`, order `4` of the fixed-point subgroup, `6`-regularity and
   symmetry of `cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) (MulAut.conj s4Swap))`,
   identification of the connected component of `1` with `alternatingGroup (Fin 4)`, complete
   verification of all `72` directed arcs (loops and `30` bidirectional edges) in Figure 2, and a
   witness that the component is not complete.

## Main declarations

- `Papers.arxiv_2604_17011.fixedPointsSubgroup`, `fixedPointsSubgroup_def`,
  `mem_fixedPointsSubgroup`, `fixedPointsSubgroup_symm`, `genAlexander_rightAct_eq_iff`,
  `genAlexander_rightAct_eq_iff_mem_fixedPointsSubgroup`,
  `genAlexander_rightAct_eq_iff_rightRel`: fixed-point subgroup `H = {g | φ g = g}` and right-coset
  fiber criterion.
- `genAlexanderLeftPreimage`, `genAlexanderLeftPreimage_def`, `genAlexanderLeftPreimage_rightAct`,
  `genAlexanderLeftPreimage_eq_iff`, `genAlexanderLeftPreimage_of_act`,
  `fiber_rightAct_eq_rightCoset`, `outNeighborEquivQuotient`, `inNeighborEquivQuotient`,
  `outNeighborSet_equiv_inNeighborSet_genAlexander`, `mk_outNeighborSet_genAlexander`,
  `mk_inNeighborSet_genAlexander`, `ncard_outNeighborSet_genAlexander`,
  `ncard_inNeighborSet_genAlexander`, `isRegularOfDegree_cayleyDigraph_genAlexander`,
  `thm42_fiber_ne_leftCoset_witness`: right-coset fibers, neighborhood bijections, cardinal and
  finite regularity via `Digraph.IsRegularOfDegree`, and `S_3` left-coset counterexample.
- `s4Swap`, `s4ConjAut`, `s4_fixedPointsSubgroup_card`, `s4_fixedPointsSubgroup_index`,
  `s4_cayleyDigraph_isRegular`, `s4_genAlexander_isInvolutory`, `s4_cayleyDigraph_isSymmetric`,
  `s4_cayleyDigraph_adj_iff_exists_swap`, `s4Fig2Vertex`, `s4Fig2Adj`, `s4_fig2_adj_iff`,
  `s4_carrier_toSCC_one_eq_alternatingGroup`, `s4_carrier_toWCC_one_eq_alternatingGroup`,
  `s4_card_carrier_toSCC_one`, `s4_fig2_not_isCompleteDirected`: `S_4` conjugation generalized
  Alexander quandle, `6`-regularity, `A_4` component, all `72` arcs of Figure 2, and
  non-completeness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2604.17011v1`, Section 4):
- Lemma 4.1: `fixedPointsSubgroup`, `genAlexander_rightAct_eq_iff`,
  `genAlexander_rightAct_eq_iff_mem_fixedPointsSubgroup`.
- Theorem 4.2: `outNeighborEquivQuotient`, `inNeighborEquivQuotient`,
  `mk_outNeighborSet_genAlexander`, `mk_inNeighborSet_genAlexander`,
  `ncard_outNeighborSet_genAlexander`, `ncard_inNeighborSet_genAlexander`,
  `isRegularOfDegree_cayleyDigraph_genAlexander`, `fiber_rightAct_eq_rightCoset`,
  `thm42_fiber_ne_leftCoset_witness`.
- Example 4.3 & Figure 2: `s4_fixedPointsSubgroup_card`,
  `s4_cayleyDigraph_isRegular`, `s4_cayleyDigraph_isSymmetric`,
  `s4_carrier_toSCC_one_eq_alternatingGroup`, `s4_fig2_adj_iff`, `s4_fig2_not_isCompleteDirected`.

## Formalization Notes

In `main.tex` (`arXiv:2604.17011v1`, Section 4, proof of Theorem 4.2,
line 490), the equivalence `f_x(y) = f_x(z) ↔ y * z⁻¹ ∈ H` is stated to show that the fibers of
`f_x(y) = x ▷ y` are *left* cosets of `H`. Because `y * z⁻¹ ∈ H` defines membership in the *right*
coset `H * z` (`QuotientGroup.rightRel H`) rather than the left coset `z * H`, the fibers are right
cosets of `H` (`fiber_rightAct_eq_rightCoset`); the degree formula `[G : H]` remains valid. On
`Equiv.Perm (Fin 3)` with `h = Equiv.swap 0 1`, `thm42_fiber_ne_leftCoset_witness` exhibits a fiber
that is equal to no left coset of `H`.
-/

@[expose] public section

open scoped Pointwise Quandles Papers.arxiv_2604_17011

namespace Papers.arxiv_2604_17011

/-! ### Fixed-Point Subgroup and Right-Action Fiber Criterion -/

section Lemma41

/-- The subgroup `H = {g : G | φ g = g}` of elements fixed by an automorphism `φ : MulAut G`. -/
def fixedPointsSubgroup {G : Type*} [Group G] (φ : MulAut G) : Subgroup G :=
  φ.toMonoidHom.eqLocus (MonoidHom.id G)

/-- Definitional unfolding of `fixedPointsSubgroup`. -/
theorem fixedPointsSubgroup_def {G : Type*} [Group G] (φ : MulAut G) :
    fixedPointsSubgroup φ = φ.toMonoidHom.eqLocus (MonoidHom.id G) := rfl

/-- Membership characterization for `fixedPointsSubgroup φ`. -/
@[simp, grind =] theorem mem_fixedPointsSubgroup {G : Type*} [Group G] {φ : MulAut G} {g : G} :
    g ∈ fixedPointsSubgroup φ ↔ φ g = g := .rfl

/-- An automorphism and its inverse have the same fixed-point subgroup. -/
theorem fixedPointsSubgroup_symm {G : Type*} [Group G] (φ : MulAut G) :
    fixedPointsSubgroup φ.symm = fixedPointsSubgroup φ := by
  ext g
  rw [mem_fixedPointsSubgroup, mem_fixedPointsSubgroup, MulEquiv.symm_apply_eq, eq_comm]

/-- In `Quandle.GenAlexander G φ`, `x ▷ y = x ▷ z` holds if and only if
`φ (y.val * z.val⁻¹) = y.val * z.val⁻¹`. -/
theorem genAlexander_rightAct_eq_iff {G : Type*} [Group G] (φ : MulAut G)
    (x y z : Quandle.GenAlexander G φ) :
    x ▷ y = x ▷ z ↔ φ (y.val * z.val⁻¹) = y.val * z.val⁻¹ := by
  simp only [genAlexander_rightAct, Quandle.GenAlexander.ext_iff, map_mul, map_inv]
  constructor
  · intro h
    have hmul : (φ y.val)⁻¹ * y.val = (φ z.val)⁻¹ * z.val := by
      have h1 := congrArg (fun t ↦ (φ x.val)⁻¹ * t) h
      simpa only [mul_assoc, inv_mul_cancel_left] using h1
    have h2 : y.val * z.val⁻¹ = φ y.val * (φ z.val)⁻¹ := by
      calc y.val * z.val⁻¹
          = φ y.val * ((φ y.val)⁻¹ * y.val) * z.val⁻¹ := by group
        _ = φ y.val * ((φ z.val)⁻¹ * z.val) * z.val⁻¹ := by rw [hmul]
        _ = φ y.val * (φ z.val)⁻¹ := by group
    exact h2.symm
  · intro h
    have h2 : (φ y.val)⁻¹ * y.val = (φ z.val)⁻¹ * z.val := by
      calc (φ y.val)⁻¹ * y.val
          = (φ y.val)⁻¹ * (y.val * z.val⁻¹) * z.val := by group
        _ = (φ y.val)⁻¹ * (φ y.val * (φ z.val)⁻¹) * z.val := by rw [← h]
        _ = (φ z.val)⁻¹ * z.val := by group
    calc φ x.val * (φ y.val)⁻¹ * y.val
        = φ x.val * ((φ y.val)⁻¹ * y.val) := by group
      _ = φ x.val * ((φ z.val)⁻¹ * z.val) := by rw [h2]
      _ = φ x.val * (φ z.val)⁻¹ * z.val := by group

/-- In `Quandle.GenAlexander G φ`, `x ▷ y = x ▷ z` holds if and only if
`y.val * z.val⁻¹ ∈ fixedPointsSubgroup φ`. -/
theorem genAlexander_rightAct_eq_iff_mem_fixedPointsSubgroup {G : Type*} [Group G] (φ : MulAut G)
    (x y z : Quandle.GenAlexander G φ) :
    x ▷ y = x ▷ z ↔ y.val * z.val⁻¹ ∈ fixedPointsSubgroup φ :=
  genAlexander_rightAct_eq_iff φ x y z

/-- In `Quandle.GenAlexander G φ`, `x ▷ y = x ▷ z` holds if and only if `z.val` and `y.val` lie
in the same right coset of `fixedPointsSubgroup φ`. -/
theorem genAlexander_rightAct_eq_iff_rightRel {G : Type*} [Group G] (φ : MulAut G)
    (x y z : Quandle.GenAlexander G φ) :
    x ▷ y = x ▷ z ↔ QuotientGroup.rightRel (fixedPointsSubgroup φ) z.val y.val := by
  rw [genAlexander_rightAct_eq_iff_mem_fixedPointsSubgroup, QuotientGroup.rightRel_apply]

end Lemma41

/-! ### Regularity and Right-Coset Fibers -/

section Theorem42

/-- Left-preimage map `g_z(y) = φ⁻¹(z * y⁻¹) * y` solving `x ▷ y = z` in
`Quandle.GenAlexander G φ`. -/
def genAlexanderLeftPreimage {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) (y : G) : Quandle.GenAlexander G φ :=
  .ofVal (φ.symm (z.val * y⁻¹) * y)

/-- Definitional unfolding of `genAlexanderLeftPreimage`. -/
theorem genAlexanderLeftPreimage_def {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) (y : G) :
    genAlexanderLeftPreimage φ z y = .ofVal (φ.symm (z.val * y⁻¹) * y) := rfl

/-- Applying `▷ (.ofVal y)` to `genAlexanderLeftPreimage φ z y` recovers `z`. -/
theorem genAlexanderLeftPreimage_rightAct {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) (y : G) :
    genAlexanderLeftPreimage φ z y ▷ .ofVal y = z := by
  apply Quandle.GenAlexander.ext
  rw [genAlexander_rightAct, Quandle.GenAlexander.val_ofVal, genAlexanderLeftPreimage_def,
    Quandle.GenAlexander.val_ofVal]
  simp only [mul_inv_cancel_right, MulEquiv.apply_symm_apply, inv_mul_cancel_right]

/-- Fiber criterion for `genAlexanderLeftPreimage φ z`: `g_z(y) = g_z(w)` iff `y` and `w` lie in
the same right coset of `fixedPointsSubgroup φ`. -/
theorem genAlexanderLeftPreimage_eq_iff {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) (y w : G) :
    genAlexanderLeftPreimage φ z y = genAlexanderLeftPreimage φ z w ↔
      QuotientGroup.rightRel (fixedPointsSubgroup φ) w y := by
  rw [QuotientGroup.rightRel_apply, mem_fixedPointsSubgroup]
  simp only [genAlexanderLeftPreimage_def, Quandle.GenAlexander.ext_iff]
  constructor
  · intro h
    rw [map_mul, map_inv, map_mul, map_inv] at h
    have hmul : (φ.symm y)⁻¹ * y = (φ.symm w)⁻¹ * w := by
      have h1 := congrArg (fun t ↦ (φ.symm z.val)⁻¹ * t) h
      simpa only [mul_assoc, inv_mul_cancel_left] using h1
    have h2 : y * w⁻¹ = φ.symm (y * w⁻¹) := by
      calc y * w⁻¹
          = φ.symm y * ((φ.symm y)⁻¹ * y) * w⁻¹ := by group
        _ = φ.symm y * ((φ.symm w)⁻¹ * w) * w⁻¹ := by rw [hmul]
        _ = φ.symm y * (φ.symm w)⁻¹ := by group
        _ = φ.symm (y * w⁻¹) := by rw [map_mul, map_inv]
    exact (φ.symm_apply_eq.mp h2.symm).symm
  · intro h
    have hsymm : φ.symm (y * w⁻¹) = y * w⁻¹ := φ.symm_apply_eq.mpr h.symm
    have h1 : φ.symm y * (φ.symm w)⁻¹ = y * w⁻¹ := by
      simpa only [map_mul, map_inv] using hsymm
    have h2 : (φ.symm y)⁻¹ * y = (φ.symm w)⁻¹ * w := by
      calc (φ.symm y)⁻¹ * y
          = (φ.symm y)⁻¹ * (y * w⁻¹) * w := by group
        _ = (φ.symm y)⁻¹ * (φ.symm y * (φ.symm w)⁻¹) * w := by rw [← h1]
        _ = (φ.symm w)⁻¹ * w := by group
    rw [map_mul, map_inv, map_mul, map_inv]
    calc φ.symm z.val * (φ.symm y)⁻¹ * y
        = φ.symm z.val * ((φ.symm y)⁻¹ * y) := by group
      _ = φ.symm z.val * ((φ.symm w)⁻¹ * w) := by rw [h2]
      _ = φ.symm z.val * (φ.symm w)⁻¹ * w := by group

/-- Whenever `x ▷ y = z`, `genAlexanderLeftPreimage φ z y.val = x`. -/
theorem genAlexanderLeftPreimage_of_act {G : Type*} [Group G] (φ : MulAut G)
    {x y z : Quandle.GenAlexander G φ} (hxy : x ▷ y = z) :
    genAlexanderLeftPreimage φ z y.val = x := by
  apply Quandle.GenAlexander.ext
  rw [genAlexanderLeftPreimage_def, Quandle.GenAlexander.val_ofVal]
  have hval : φ (x.val * y.val⁻¹) * y.val = z.val := by
    simpa only [genAlexander_rightAct, Quandle.GenAlexander.val_ofVal] using
      congrArg Quandle.GenAlexander.val hxy
  rw [← hval, mul_inv_cancel_right, MulEquiv.symm_apply_apply, inv_mul_cancel_right]

/-- The fibers of `y ↦ x ▷ y` in `Quandle.GenAlexander G φ` are the right cosets
`H * z` (`MulOpposite.op z.val • (fixedPointsSubgroup φ : Set G)`). -/
theorem fiber_rightAct_eq_rightCoset {G : Type*} [Group G] (φ : MulAut G)
    (x z : Quandle.GenAlexander G φ) :
    {y : Quandle.GenAlexander G φ | x ▷ y = x ▷ z} =
      Quandle.GenAlexander.ofVal ''
        (MulOpposite.op z.val • (fixedPointsSubgroup φ : Set G)) := by
  ext y
  simp only [Set.mem_ofPred_eq, genAlexander_rightAct_eq_iff_mem_fixedPointsSubgroup,
    Set.mem_image, Set.mem_smul_set, op_smul_eq_mul, SetLike.mem_coe]
  refine ⟨fun h ↦ ⟨y.val, ⟨y.val * z.val⁻¹, h, inv_mul_cancel_right y.val z.val⟩,
    Quandle.GenAlexander.ofVal_val y⟩, ?_⟩
  rintro ⟨_, ⟨h', hh', rfl⟩, hy⟩
  have hy' : h' * z.val = y.val := by
    simpa only [Quandle.GenAlexander.val_ofVal] using congrArg Quandle.GenAlexander.val hy
  rw [← hy', mul_inv_cancel_right]
  exact hh'

/-- Canonical bijection between the out-neighborhood of `x` in
`cayleyDigraph (Quandle.GenAlexander G φ)` and `G ⧸ fixedPointsSubgroup φ`, valid for any group
`G` (finite or infinite). -/
noncomputable def outNeighborEquivQuotient {G : Type*} [Group G] (φ : MulAut G)
    (x : Quandle.GenAlexander G φ) :
    (cayleyDigraph (Quandle.GenAlexander G φ)).outNeighborSet x ≃
      G ⧸ fixedPointsSubgroup φ :=
  let toOut : Quotient (QuotientGroup.rightRel (fixedPointsSubgroup φ)) →
      (cayleyDigraph (Quandle.GenAlexander G φ)).outNeighborSet x :=
    Quotient.lift
      (fun y : G ↦ ⟨x ▷ .ofVal y, cayleyDigraph_adj_of_act x (.ofVal y)⟩)
      fun _ _ h ↦ Subtype.ext ((genAlexander_rightAct_eq_iff_rightRel φ x _ _).mpr h).symm
  have hbij : Function.Bijective toOut := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · induction q₁ using Quotient.inductionOn' with | h y =>
      induction q₂ using Quotient.inductionOn' with | h z =>
      have heq : x ▷ .ofVal y = x ▷ .ofVal z := congrArg Subtype.val hq
      exact Quotient.sound' ((genAlexander_rightAct_eq_iff_rightRel φ x _ _).mp heq.symm)
    · obtain ⟨y, hy⟩ := (cayleyDigraph_adj x w).mp hw
      refine ⟨Quotient.mk'' y.val, Subtype.ext ?_⟩
      simpa only [toOut, Quotient.lift_mk, Quandle.GenAlexander.ofVal_val] using hy
  (Equiv.ofBijective toOut hbij).symm.trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (fixedPointsSubgroup φ))

/-- Inverse evaluation of `outNeighborEquivQuotient` on a left coset `(g : G ⧸ H)`. -/
@[simp] theorem outNeighborEquivQuotient_symm_mk {G : Type*} [Group G] (φ : MulAut G)
    (x : Quandle.GenAlexander G φ) (g : G) :
    ((outNeighborEquivQuotient φ x).symm (g : G ⧸ fixedPointsSubgroup φ) :
        Quandle.GenAlexander G φ) =
      x ▷ .ofVal g⁻¹ := rfl

/-- Forward evaluation of `outNeighborEquivQuotient` on an out-neighbor `x ▷ .ofVal y`. -/
theorem outNeighborEquivQuotient_act {G : Type*} [Group G] (φ : MulAut G)
    (x : Quandle.GenAlexander G φ) (y : G) :
    outNeighborEquivQuotient φ x ⟨x ▷ .ofVal y, cayleyDigraph_adj_of_act x (.ofVal y)⟩ =
      ((y⁻¹ : G) : G ⧸ fixedPointsSubgroup φ) := by
  rw [← Equiv.eq_symm_apply]
  apply Subtype.ext
  rw [outNeighborEquivQuotient_symm_mk, inv_inv]

/-- Canonical bijection between the in-neighborhood of `z` in
`cayleyDigraph (Quandle.GenAlexander G φ)` and `G ⧸ fixedPointsSubgroup φ`, valid for any group
`G` (finite or infinite). -/
noncomputable def inNeighborEquivQuotient {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) :
    (cayleyDigraph (Quandle.GenAlexander G φ)).inNeighborSet z ≃
      G ⧸ fixedPointsSubgroup φ :=
  let toIn : Quotient (QuotientGroup.rightRel (fixedPointsSubgroup φ)) →
      (cayleyDigraph (Quandle.GenAlexander G φ)).inNeighborSet z :=
    Quotient.lift
      (fun y : G ↦ ⟨genAlexanderLeftPreimage φ z y,
        (cayleyDigraph_adj _ z).mpr ⟨.ofVal y, genAlexanderLeftPreimage_rightAct φ z y⟩⟩)
      fun _ _ h ↦ Subtype.ext ((genAlexanderLeftPreimage_eq_iff φ z _ _).mpr h).symm
  have hbij : Function.Bijective toIn := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · induction q₁ using Quotient.inductionOn' with | h y =>
      induction q₂ using Quotient.inductionOn' with | h w =>
      have heq : genAlexanderLeftPreimage φ z y = genAlexanderLeftPreimage φ z w :=
        congrArg Subtype.val hq
      exact Quotient.sound' ((genAlexanderLeftPreimage_eq_iff φ z _ _).mp heq.symm)
    · obtain ⟨y, hy⟩ := (cayleyDigraph_adj x z).mp hx
      exact ⟨Quotient.mk'' y.val, Subtype.ext (genAlexanderLeftPreimage_of_act φ hy)⟩
  (Equiv.ofBijective toIn hbij).symm.trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (fixedPointsSubgroup φ))

/-- Inverse evaluation of `inNeighborEquivQuotient` on a left coset `(g : G ⧸ H)`. -/
@[simp] theorem inNeighborEquivQuotient_symm_mk {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) (g : G) :
    ((inNeighborEquivQuotient φ z).symm (g : G ⧸ fixedPointsSubgroup φ) :
        Quandle.GenAlexander G φ) =
      genAlexanderLeftPreimage φ z g⁻¹ := rfl

/-- Forward evaluation of `inNeighborEquivQuotient` on `genAlexanderLeftPreimage φ z y`. -/
@[simp] theorem inNeighborEquivQuotient_leftPreimage {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) (y : G) :
    inNeighborEquivQuotient φ z
        ⟨genAlexanderLeftPreimage φ z y,
          (cayleyDigraph_adj _ z).mpr ⟨.ofVal y, genAlexanderLeftPreimage_rightAct φ z y⟩⟩ =
      ((y⁻¹ : G) : G ⧸ fixedPointsSubgroup φ) := by
  rw [← Equiv.eq_symm_apply]
  apply Subtype.ext
  rw [inNeighborEquivQuotient_symm_mk, inv_inv]

/-- For any group `G` and `φ : MulAut G`, the out-neighborhood of any `x` and the in-neighborhood
of any `z` in `cayleyDigraph (Quandle.GenAlexander G φ)` are in bijection. -/
theorem outNeighborSet_equiv_inNeighborSet_genAlexander {G : Type*} [Group G] (φ : MulAut G)
    (x z : Quandle.GenAlexander G φ) :
    Nonempty ((cayleyDigraph (Quandle.GenAlexander G φ)).outNeighborSet x ≃
      (cayleyDigraph (Quandle.GenAlexander G φ)).inNeighborSet z) :=
  ⟨(outNeighborEquivQuotient φ x).trans (inNeighborEquivQuotient φ z).symm⟩

/-- Cardinal out-degree identity (valid for arbitrary finite or infinite groups `G`):
`#(outNeighborSet x) = #(G ⧸ fixedPointsSubgroup φ)`. -/
theorem mk_outNeighborSet_genAlexander {G : Type*} [Group G] (φ : MulAut G)
    (x : Quandle.GenAlexander G φ) :
    Cardinal.mk ((cayleyDigraph (Quandle.GenAlexander G φ)).outNeighborSet x) =
      Cardinal.mk (G ⧸ fixedPointsSubgroup φ) :=
  Cardinal.mk_congr (outNeighborEquivQuotient φ x)

/-- Cardinal in-degree identity (valid for arbitrary finite or infinite groups `G`):
`#(inNeighborSet z) = #(G ⧸ fixedPointsSubgroup φ)`. -/
theorem mk_inNeighborSet_genAlexander {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) :
    Cardinal.mk ((cayleyDigraph (Quandle.GenAlexander G φ)).inNeighborSet z) =
      Cardinal.mk (G ⧸ fixedPointsSubgroup φ) :=
  Cardinal.mk_congr (inNeighborEquivQuotient φ z)

/-- For any group `G` and `φ : MulAut G`, `(outNeighborSet x).ncard = (fixedPointsSubgroup φ).index`
at every vertex `x`. -/
theorem ncard_outNeighborSet_genAlexander {G : Type*} [Group G] (φ : MulAut G)
    (x : Quandle.GenAlexander G φ) :
    ((cayleyDigraph (Quandle.GenAlexander G φ)).outNeighborSet x).ncard =
      (fixedPointsSubgroup φ).index := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (outNeighborEquivQuotient φ x),
    Subgroup.index_eq_card]

/-- For any group `G` and `φ : MulAut G`, `(inNeighborSet z).ncard = (fixedPointsSubgroup φ).index`
at every vertex `z`. -/
theorem ncard_inNeighborSet_genAlexander {G : Type*} [Group G] (φ : MulAut G)
    (z : Quandle.GenAlexander G φ) :
    ((cayleyDigraph (Quandle.GenAlexander G φ)).inNeighborSet z).ncard =
      (fixedPointsSubgroup φ).index := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (inNeighborEquivQuotient φ z),
    Subgroup.index_eq_card]

/-- For any finite group `G` and `φ : MulAut G`, `cayleyDigraph (Quandle.GenAlexander G φ)` is
regular of in-degree and out-degree `(fixedPointsSubgroup φ).index`. -/
theorem isRegularOfDegree_cayleyDigraph_genAlexander {G : Type*} [Group G] [Fintype G]
    (φ : MulAut G) :
    (cayleyDigraph (Quandle.GenAlexander G φ)).IsRegularOfDegree
      (fixedPointsSubgroup φ).index := by
  rw [Digraph.isRegularOfDegree_iff]
  intro x
  exact ⟨by rw [Digraph.outDegree_def, ncard_outNeighborSet_genAlexander],
    by rw [Digraph.inDegree_def, ncard_inNeighborSet_genAlexander]⟩

/-- Witness on `Equiv.Perm (Fin 3)` with `φ = MulAut.conj (Equiv.swap 0 1)` showing that the
right-action fiber `{w | .ofVal 1 ▷ .ofVal w = .ofVal 1 ▷ .ofVal (Equiv.swap 0 2)}` is a right
coset of `fixedPointsSubgroup φ` and equals no left coset of `fixedPointsSubgroup φ`. -/
theorem thm42_fiber_ne_leftCoset_witness :
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let φ : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj h
    let H := fixedPointsSubgroup φ
    let x : Quandle.GenAlexander (Equiv.Perm (Fin 3)) φ := .ofVal 1
    let z : Quandle.GenAlexander (Equiv.Perm (Fin 3)) φ := .ofVal (Equiv.swap 0 2)
    let y : Quandle.GenAlexander (Equiv.Perm (Fin 3)) φ := .ofVal (h * Equiv.swap 0 2)
    x ▷ y = x ▷ z ∧ y.val ∉ z.val • (H : Set (Equiv.Perm (Fin 3))) ∧
      ∀ g : Equiv.Perm (Fin 3),
        {w : Equiv.Perm (Fin 3) | x ▷ .ofVal w = x ▷ z} ≠ g • (H : Set (Equiv.Perm (Fin 3))) := by
  intro h φ H x z y
  have hact : x ▷ y = x ▷ z := by
    rw [genAlexander_rightAct_eq_iff_mem_fixedPointsSubgroup]
    change φ ((h * Equiv.swap 0 2) * (Equiv.swap 0 2)⁻¹) =
      (h * Equiv.swap 0 2) * (Equiv.swap 0 2)⁻¹
    rw [mul_inv_cancel_right]
    simp [φ, MulAut.conj_apply]
  have hnotin : y.val ∉ z.val • (H : Set (Equiv.Perm (Fin 3))) := by
    intro hy
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
      mem_fixedPointsSubgroup] at hy
    have heq : φ (z.val⁻¹ * y.val) = z.val⁻¹ * y.val := hy
    have hfalse : h * (Equiv.swap (0 : Fin 3) 2 * (h * Equiv.swap 0 2)) * h⁻¹ =
        Equiv.swap 0 2 * (h * Equiv.swap 0 2) := by
      simpa only [φ, MulAut.conj_apply, y, z, Quandle.GenAlexander.val_ofVal,
        Equiv.swap_inv] using heq
    exact absurd hfalse (by decide)
  refine ⟨hact, hnotin, fun g hset ↦ ?_⟩
  have hzmem₀ : z.val ∈ g • (H : Set (Equiv.Perm (Fin 3))) := hset ▸ rfl
  have hymem₀ : y.val ∈ g • (H : Set (Equiv.Perm (Fin 3))) := hset ▸ hact
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe] at hzmem₀
  have hzcoset : g • (H : Set (Equiv.Perm (Fin 3))) = z.val • (H : Set (Equiv.Perm (Fin 3))) := by
    ext w
    simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hid : z.val⁻¹ * w = (g⁻¹ * z.val)⁻¹ * (g⁻¹ * w) := by group
      rw [hid]
      exact H.mul_mem (H.inv_mem hzmem₀) hw
    · have hid : g⁻¹ * w = (g⁻¹ * z.val) * (z.val⁻¹ * w) := by group
      rw [hid]
      exact H.mul_mem hzmem₀ hw
  exact hnotin (hzcoset ▸ hymem₀)

end Theorem42

/-! ### Conjugation Generalized Alexander Quandle on `S_4` -/

section Example43

/-- The transposition `(0 1)` in `Equiv.Perm (Fin 4)` (corresponding to `(1 2)` in `S_4`). -/
def s4Swap : Equiv.Perm (Fin 4) := Equiv.swap 0 1

/-- Definitional unfolding of `s4Swap`. -/
theorem s4Swap_def : s4Swap = Equiv.swap (0 : Fin 4) 1 := rfl

/-- The inner conjugation automorphism `φ(g) = (0 1) g (0 1)⁻¹` of `Equiv.Perm (Fin 4)`. -/
def s4ConjAut : MulAut (Equiv.Perm (Fin 4)) := MulAut.conj s4Swap

/-- Definitional unfolding of `s4ConjAut`. -/
theorem s4ConjAut_def : s4ConjAut = MulAut.conj s4Swap := rfl

private theorem s4_fixedPointsSubgroup_eq :
    (fixedPointsSubgroup s4ConjAut : Set (Equiv.Perm (Fin 4))) =
      ({1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} :
        Finset (Equiv.Perm (Fin 4))) := by
  ext g
  simp only [SetLike.mem_coe, mem_fixedPointsSubgroup, s4ConjAut_def, MulAut.conj_apply,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hg
    have hcomm : s4Swap * g = g * s4Swap := by
      have h1 := congrArg (fun t ↦ t * s4Swap) hg
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h1
    have h01 : s4Swap (g 0) = g 1 := by
      have h := DFunLike.congr_fun hcomm 0
      simpa only [Equiv.Perm.mul_apply, s4Swap_def, Equiv.swap_apply_left] using h
    have hg0 : g 0 = 0 ∨ g 0 = 1 := by
      rcases eq_or_ne (g 0) 0 with h | h0
      · exact .inl h
      · rcases eq_or_ne (g 0) 1 with h | h1
        · exact .inr h
        · have hfix : s4Swap (g 0) = g 0 := Equiv.swap_apply_of_ne_of_ne h0 h1
          exact absurd (hfix.symm.trans h01) (g.injective.ne (by decide))
    have hg1 : (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0) := by
      rcases hg0 with h | h
      · exact .inl ⟨h, by simpa only [← h01, h, s4Swap_def] using by decide⟩
      · exact .inr ⟨h, by simpa only [← h01, h, s4Swap_def] using by decide⟩
    have hg23 : (g 2 = 2 ∧ g 3 = 3) ∨ (g 2 = 3 ∧ g 3 = 2) := by
      have h20 : g 2 ≠ g 0 := g.injective.ne (by decide)
      have h21 : g 2 ≠ g 1 := g.injective.ne (by decide)
      have h30 : g 3 ≠ g 0 := g.injective.ne (by decide)
      have h31 : g 3 ≠ g 1 := g.injective.ne (by decide)
      have h32 : g 3 ≠ g 2 := g.injective.ne (by decide)
      rcases hg1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
    rcases hg1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hg23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inl (Equiv.ext fun i ↦ by fin_cases i <;>
        first | exact h0.trans (by decide) | exact h1.trans (by decide)
              | exact h2.trans (by decide) | exact h3.trans (by decide))
    · exact .inr (.inr (.inl (Equiv.ext fun i ↦ by fin_cases i <;>
        first | exact h0.trans (by decide) | exact h1.trans (by decide)
              | exact h2.trans (by decide) | exact h3.trans (by decide))))
    · exact .inr (.inl (Equiv.ext fun i ↦ by fin_cases i <;>
        first | exact h0.trans (by decide) | exact h1.trans (by decide)
              | exact h2.trans (by decide) | exact h3.trans (by decide)))
    · exact .inr (.inr (.inr (Equiv.ext fun i ↦ by fin_cases i <;>
        first | exact h0.trans (by decide) | exact h1.trans (by decide)
              | exact h2.trans (by decide) | exact h3.trans (by decide))))
  · rintro (rfl | rfl | rfl | rfl) <;> · rw [s4Swap_def]; decide

/-- In `Equiv.Perm (Fin 4)` with `s4ConjAut`, the fixed-point subgroup has order `4`. -/
theorem s4_fixedPointsSubgroup_card :
    Nat.card (fixedPointsSubgroup s4ConjAut) = 4 := by
  change Nat.card (fixedPointsSubgroup s4ConjAut : Set (Equiv.Perm (Fin 4))) = 4
  rw [Nat.card_coe_set_eq, s4_fixedPointsSubgroup_eq, Set.ncard_coe_finset]
  decide

/-- The fixed-point subgroup of `s4ConjAut` has index `6` in `Equiv.Perm (Fin 4)`. -/
theorem s4_fixedPointsSubgroup_index :
    (fixedPointsSubgroup s4ConjAut).index = 6 := by
  have hmul := (fixedPointsSubgroup s4ConjAut).index_mul_card
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [s4_fixedPointsSubgroup_card, hcard] at hmul
  omega

/-- `cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)` is `6`-regular
(`outDegree = inDegree = 6` at every vertex). -/
theorem s4_cayleyDigraph_isRegular :
    (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).IsRegularOfDegree 6 := by
  rw [← s4_fixedPointsSubgroup_index]
  exact isRegularOfDegree_cayleyDigraph_genAlexander s4ConjAut

private theorem s4_rightAct_val
    (a b : Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut) :
    (a ▷ b).val = s4Swap * a.val * b.val⁻¹ * s4Swap * b.val := by
  change s4Swap * (a.val * b.val⁻¹) * s4Swap⁻¹ * b.val = s4Swap * a.val * b.val⁻¹ * s4Swap * b.val
  have hinv : s4Swap⁻¹ = s4Swap := Equiv.swap_inv 0 1
  rw [hinv]
  group

/-- The generalized Alexander quandle `Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut` is
involutory. -/
theorem s4_genAlexander_isInvolutory :
    Rack.IsInvolutory (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut) := by
  rw [isInvolutory_iff_rightAct]
  intro x y
  apply Quandle.GenAlexander.ext
  rw [s4_rightAct_val (x ▷ y) y, s4_rightAct_val x y]
  have hsq : s4Swap * s4Swap = 1 := Equiv.swap_mul_self 0 1
  calc s4Swap * (s4Swap * x.val * y.val⁻¹ * s4Swap * y.val) * y.val⁻¹ * s4Swap * y.val
      = (s4Swap * s4Swap) * x.val * (y.val⁻¹ * (s4Swap * s4Swap) * y.val) := by group
    _ = x.val := by simp [hsq]

/-- The Cayley digraph of `Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut` is symmetric. -/
theorem s4_cayleyDigraph_isSymmetric :
    (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).IsSymmetric := by
  intro x y hxy
  obtain ⟨z, hz⟩ := (cayleyDigraph_adj x y).mp hxy
  exact (cayleyDigraph_adj y x).mpr
    ⟨z, hz ▸ isInvolutory_iff_rightAct.mp s4_genAlexander_isInvolutory x z⟩

private theorem s4_exists_conj_swap_eq {a b : Fin 4} (hab : a ≠ b) :
    ∃ y : Equiv.Perm (Fin 4), y⁻¹ * s4Swap * y = Equiv.swap a b := by
  let y₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
  have hy1a : y₁ a = 0 := Equiv.swap_apply_right 0 a
  have hy1b0 : y₁ b ≠ 0 := by
    intro h
    exact hab (y₁.injective (h.trans hy1a.symm)).symm
  let y₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 (y₁ b)
  have hy20 : y₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hy1b0.symm
  have hy21 : y₂ (y₁ b) = 1 := Equiv.swap_apply_right 1 (y₁ b)
  let y : Equiv.Perm (Fin 4) := y₂ * y₁
  refine ⟨y, ?_⟩
  have hya : y a = 0 := by simp [y, hy1a, hy20]
  have hyb : y b = 1 := by simp [y, hy21]
  have hinv0 : y⁻¹ 0 = a := by simp [← hya]
  have hinv1 : y⁻¹ 1 = b := by simp [← hyb]
  calc y⁻¹ * s4Swap * y
      = y⁻¹ * Equiv.swap 0 1 * (y⁻¹)⁻¹ := by simp [s4Swap_def]
    _ = Equiv.swap (y⁻¹ 0) (y⁻¹ 1) := (Equiv.swap_apply_apply y⁻¹ 0 1).symm
    _ = Equiv.swap a b := by rw [hinv0, hinv1]

/-- Algebraic transposition characterization of arcs in
`cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)`. -/
theorem s4_cayleyDigraph_adj_iff_exists_swap (x z : Equiv.Perm (Fin 4)) :
    (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).Adj
        (.ofVal x) (.ofVal z) ↔
      ∃ a b : Fin 4, a ≠ b ∧ z = s4Swap * x * Equiv.swap a b := by
  rw [cayleyDigraph_adj]
  constructor
  · rintro ⟨y, hy⟩
    have hy' : s4Swap * x * (y.val⁻¹ * s4Swap * y.val) = z := by
      have h := congrArg Quandle.GenAlexander.val hy
      rw [s4_rightAct_val (.ofVal x) y, Quandle.GenAlexander.val_ofVal,
        Quandle.GenAlexander.val_ofVal] at h
      simpa only [mul_assoc] using h
    have hswap : y.val⁻¹ * s4Swap * y.val = Equiv.swap (y.val⁻¹ 0) (y.val⁻¹ 1) := by
      simpa only [s4Swap_def, inv_inv] using (Equiv.swap_apply_apply y.val⁻¹ 0 1).symm
    refine ⟨y.val⁻¹ 0, y.val⁻¹ 1, y.val⁻¹.injective.ne (by decide), ?_⟩
    rw [← hy', hswap]
  · rintro ⟨a, b, hab, rfl⟩
    obtain ⟨y, hy⟩ := s4_exists_conj_swap_eq hab
    refine ⟨.ofVal y, Quandle.GenAlexander.ext ?_⟩
    rw [s4_rightAct_val (.ofVal x) (.ofVal y), Quandle.GenAlexander.val_ofVal,
      Quandle.GenAlexander.val_ofVal, Quandle.GenAlexander.val_ofVal]
    rw [← hy]
    group

/-- Enumeration `v0, …, v11` of the `12` elements of `alternatingGroup (Fin 4)`:
`0 ↦ id`, `1 ↦ (123)`, `2 ↦ (132)`, `3 ↦ (124)`, `4 ↦ (142)`, `5 ↦ (134)`, `6 ↦ (143)`,
`7 ↦ (234)`, `8 ↦ (243)`, `9 ↦ (12)(34)`, `10 ↦ (13)(24)`, `11 ↦ (14)(23)`. -/
def s4Fig2Vertex : Fin 12 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 2 => Equiv.swap 0 2 * Equiv.swap 2 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 3
  | 4 => Equiv.swap 0 3 * Equiv.swap 3 1
  | 5 => Equiv.swap 0 2 * Equiv.swap 2 3
  | 6 => Equiv.swap 0 3 * Equiv.swap 3 2
  | 7 => Equiv.swap 1 2 * Equiv.swap 2 3
  | 8 => Equiv.swap 1 3 * Equiv.swap 3 2
  | 9 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 10 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 11 => Equiv.swap 0 3 * Equiv.swap 1 2

/-- Boolean adjacency predicate on `Fin 12` encoding the `12` loops and `30` bidirectional edges of
the identity component in `cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)`. -/
def s4Fig2Adj (i j : Fin 12) : Bool :=
  i == j ||
    (i == 0 && (j == 1 || j == 2 || j == 3 || j == 4 || j == 9)) ||
    (i == 1 && (j == 0 || j == 2 || j == 7 || j == 8 || j == 11)) ||
    (i == 2 && (j == 0 || j == 1 || j == 5 || j == 6 || j == 10)) ||
    (i == 3 && (j == 0 || j == 4 || j == 7 || j == 8 || j == 10)) ||
    (i == 4 && (j == 0 || j == 3 || j == 5 || j == 6 || j == 11)) ||
    (i == 5 && (j == 2 || j == 4 || j == 7 || j == 9 || j == 10)) ||
    (i == 6 && (j == 2 || j == 4 || j == 8 || j == 9 || j == 11)) ||
    (i == 7 && (j == 1 || j == 3 || j == 5 || j == 9 || j == 11)) ||
    (i == 8 && (j == 1 || j == 3 || j == 6 || j == 9 || j == 10)) ||
    (i == 9 && (j == 0 || j == 5 || j == 6 || j == 7 || j == 8)) ||
    (i == 10 && (j == 2 || j == 3 || j == 5 || j == 8 || j == 11)) ||
    (i == 11 && (j == 1 || j == 4 || j == 6 || j == 7 || j == 10))

private theorem s4Fig2Vertex_injective : Function.Injective s4Fig2Vertex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem s4Fig2Vertex_mem_alternatingGroup (i : Fin 12) :
    s4Fig2Vertex i ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  fin_cases i <;> decide

private theorem s4Fig2Vertex_range_eq_alternatingGroup :
    Set.range s4Fig2Vertex = (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨i, rfl⟩
    exact s4Fig2Vertex_mem_alternatingGroup i
  · have h1 : (Set.range s4Fig2Vertex).ncard = 12 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ s4Fig2Vertex_injective,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h2 : (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))).ncard = 12 := by
      rw [← Nat.card_coe_set_eq]
      change Nat.card (alternatingGroup (Fin 4)) = 12
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide
    rw [h1, h2]

private theorem s4_adj_of_fin_pair (i j : Fin 12) :
    (∃ a b : Fin 4, a ≠ b ∧ s4Fig2Vertex j = s4Swap * s4Fig2Vertex i * Equiv.swap a b) ↔
      s4Fig2Adj i j = true := by
  fin_cases i <;> fin_cases j <;> decide

/-- For all `i, j : Fin 12`, there is a directed arc `v_i → v_j` in
`cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)` if and only if
`s4Fig2Adj i j = true` (`12` loops and `30` bidirectional edges). -/
theorem s4_fig2_adj_iff (i j : Fin 12) :
    (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).Adj
        (.ofVal (s4Fig2Vertex i)) (.ofVal (s4Fig2Vertex j)) ↔
      s4Fig2Adj i j = true :=
  (s4_cayleyDigraph_adj_iff_exists_swap _ _).trans (s4_adj_of_fin_pair i j)

private theorem s4_reachable_from_one (i : Fin 12) :
    Relation.ReflTransGen
        (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).Adj
      (.ofVal 1) (.ofVal (s4Fig2Vertex i)) := by
  have hadj : ∀ p q : Fin 12, s4Fig2Adj p q = true →
      (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).Adj
        (.ofVal (s4Fig2Vertex p)) (.ofVal (s4Fig2Vertex q)) :=
    fun p q h ↦ (s4_fig2_adj_iff p q).mpr h
  have h01 : Relation.ReflTransGen
      (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).Adj
      (.ofVal 1) (.ofVal (s4Fig2Vertex 1)) := .single (hadj 0 1 rfl)
  have h02 : Relation.ReflTransGen
      (cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).Adj
      (.ofVal 1) (.ofVal (s4Fig2Vertex 2)) := .single (hadj 0 2 rfl)
  fin_cases i
  · exact .refl
  · exact h01
  · exact h02
  · exact .single (hadj 0 3 rfl)
  · exact .single (hadj 0 4 rfl)
  · exact h02.tail (hadj 2 5 rfl)
  · exact h02.tail (hadj 2 6 rfl)
  · exact h01.tail (hadj 1 7 rfl)
  · exact h01.tail (hadj 1 8 rfl)
  · exact .single (hadj 0 9 rfl)
  · exact h02.tail (hadj 2 10 rfl)
  · exact h01.tail (hadj 1 11 rfl)

/-- The strongly connected component (`toSCC`) containing `1` in
`cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)` has carrier
`alternatingGroup (Fin 4)`. -/
theorem s4_carrier_toSCC_one_eq_alternatingGroup :
    let D := cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)
    (D.toSCC (.ofVal 1)).carrier =
      Quandle.GenAlexander.ofVal '' (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) := by
  intro D
  ext z
  rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_image]
  constructor
  · rintro ⟨hz, -⟩
    have hsign : ∀ {u v : Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut},
        Relation.ReflTransGen D.Adj u v →
          Equiv.Perm.sign v.val = Equiv.Perm.sign u.val := by
      intro u v h
      induction h with
      | refl => rfl
      | @tail a b _ hab ih =>
        obtain ⟨y, hy⟩ := (cayleyDigraph_adj a b).mp hab
        have hval : b.val = s4Swap * a.val * y.val⁻¹ * s4Swap * y.val :=
          hy ▸ s4_rightAct_val a y
        have hsq : Equiv.Perm.sign s4Swap * Equiv.Perm.sign s4Swap = 1 :=
          Int.units_sq (Equiv.Perm.sign s4Swap)
        rw [hval, map_mul, map_mul, map_mul, map_mul, Equiv.Perm.sign.map_inv, ih]
        have hrearr :
            Equiv.Perm.sign s4Swap * Equiv.Perm.sign u.val * (Equiv.Perm.sign y.val)⁻¹ *
                Equiv.Perm.sign s4Swap * Equiv.Perm.sign y.val =
              (Equiv.Perm.sign s4Swap * Equiv.Perm.sign s4Swap) * Equiv.Perm.sign u.val *
                ((Equiv.Perm.sign y.val)⁻¹ * Equiv.Perm.sign y.val) := by
          ac_rfl
        rw [hrearr, hsq, inv_mul_cancel, one_mul, mul_one]
    refine ⟨z.val, Equiv.Perm.mem_alternatingGroup.mpr ?_, Quandle.GenAlexander.ofVal_val z⟩
    simpa only [Quandle.GenAlexander.val_ofVal, Equiv.Perm.sign.map_one] using (hsign hz).symm
  · rintro ⟨g, hg, rfl⟩
    rw [← s4Fig2Vertex_range_eq_alternatingGroup, Set.mem_range] at hg
    obtain ⟨i, rfl⟩ := hg
    have hreach := s4_reachable_from_one i
    have hrev : ∀ {u v : Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut},
        Relation.ReflTransGen D.Adj u v → Relation.ReflTransGen D.Adj v u := by
      intro u v h
      induction h with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        exact (Relation.ReflTransGen.single (s4_cayleyDigraph_isSymmetric hab)).trans ih
    exact ⟨hrev hreach, hreach⟩

/-- Weak-component equality form of `s4_carrier_toSCC_one_eq_alternatingGroup`. -/
theorem s4_carrier_toWCC_one_eq_alternatingGroup :
    let D := cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)
    (D.toWCC (.ofVal 1)).carrier =
      Quandle.GenAlexander.ofVal '' (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) := by
  intro D
  rw [isSymmetric_carrier_toWCC_eq s4_cayleyDigraph_isSymmetric]
  exact s4_carrier_toSCC_one_eq_alternatingGroup

/-- The strongly connected component containing `1` in
`cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)` has cardinality `12`. -/
theorem s4_card_carrier_toSCC_one :
    Nat.card ((cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)).toSCC
      (.ofVal 1)).carrier = 12 := by
  rw [s4_carrier_toSCC_one_eq_alternatingGroup]
  let eImg := Equiv.Set.image
    (Quandle.GenAlexander.ofVal (G := Equiv.Perm (Fin 4)) (φ := s4ConjAut))
    (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4)))
    (fun _ _ h ↦ congrArg Quandle.GenAlexander.val h)
  rw [Nat.card_congr eImg.symm]
  change Nat.card (alternatingGroup (Fin 4)) = 12
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- The induced subdigraph on the strongly connected component of `1` in
`cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)` is not complete directed
(witnessing that `s4Fig2Vertex 0` and `s4Fig2Vertex 5`, i.e., `1` and `(134)`, are non-adjacent). -/
theorem s4_fig2_not_isCompleteDirected :
    let D := cayleyDigraph (Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut)
    ¬ IsCompleteDirected (D.induce (D.toSCC (.ofVal 1)).carrier) := by
  intro D hcomp
  rw [isCompleteDirected_induce_iff, Digraph.isReflexiveCompleteOn_iff] at hcomp
  have h0mem : (.ofVal (s4Fig2Vertex 0) : Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut) ∈
      (D.toSCC (.ofVal 1)).carrier := by
    rw [s4_carrier_toSCC_one_eq_alternatingGroup]
    exact ⟨s4Fig2Vertex 0, s4Fig2Vertex_mem_alternatingGroup 0, rfl⟩
  have h5mem : (.ofVal (s4Fig2Vertex 5) : Quandle.GenAlexander (Equiv.Perm (Fin 4)) s4ConjAut) ∈
      (D.toSCC (.ofVal 1)).carrier := by
    rw [s4_carrier_toSCC_one_eq_alternatingGroup]
    exact ⟨s4Fig2Vertex 5, s4Fig2Vertex_mem_alternatingGroup 5, rfl⟩
  have hadj := (s4_fig2_adj_iff 0 5).mp (hcomp h0mem h5mem)
  exact absurd hadj (by decide)

end Example43

end Papers.arxiv_2604_17011
