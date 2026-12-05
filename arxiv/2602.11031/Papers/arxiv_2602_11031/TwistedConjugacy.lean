module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FixedSubgroup.Lang

/-!
# Endo-Twisted Conjugacy and Outer / Weakly Fixed Points

This module formalizes the general group-theoretic twisted conjugacy and fixed-point notions
underlying `arXiv:2602.11031` (*Endo-Twisted Conjugacy and Outer Fixed Points in Solvable
Baumslag--Solitar Groups*):

1. **Right-conjugating endo-twisted conjugacy (`Papers.arxiv_2602_11031.RightTwistedConj`)**: for
   a group endomorphism `ψ : G →* G`, two elements `u, v : G` satisfy `RightTwistedConj ψ u v` when
   `v = (ψ g)⁻¹ * u * g` for some `g : G`. This is an equivalence relation on `G`, reduces to
   ordinary conjugacy `IsConj` at `MonoidHom.id G`, and for automorphisms `φ : MulAut G` agrees
   with `MonoidHom.IsTwistedConj (φ.symm : G →* G)`.
2. **Right conjugation and conjugation/translation invariance of twisted conjugacy**: the right
   conjugation automorphism `Papers.arxiv_2602_11031.rightConjAut g = MulAut.conj g⁻¹`
   (`x ↦ g⁻¹ * x * g`) and the four-way equivalence
   (`Papers.arxiv_2602_11031.rightTwistedConj_tfae`) relating `RightTwistedConj` to automorphism
   conjugation and left/right translation by `w : G`.
3. **Outer fixed points, weakly fixed points, and weakly outer fixed points**:
   `Papers.arxiv_2602_11031.IsOuterFixedElement`, `Papers.arxiv_2602_11031.IsOuterFixedPoint` on
   `ConjClasses G` (with conjugacy-class invariance and set-image inclusion under `φ`),
   `Papers.arxiv_2602_11031.IsWeaklyFixedPoint`,
   `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPointRel`,
   `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPoint`, the implication from weakly outer fixed
   points to weakly fixed points, and concrete `[Nontrivial]` witnesses on `Equiv.Perm (Fin 3)` and
   `Multiplicative ℤ`.

## Main declarations

- `Papers.arxiv_2602_11031.RightTwistedConj`,
  `Papers.arxiv_2602_11031.rightTwistedConj_def`,
  `Papers.arxiv_2602_11031.rightTwistedConj_iff`
- `Papers.arxiv_2602_11031.RightTwistedConj.refl`,
  `Papers.arxiv_2602_11031.RightTwistedConj.symm`,
  `Papers.arxiv_2602_11031.RightTwistedConj.trans`,
  `Papers.arxiv_2602_11031.equivalence_rightTwistedConj`
- `Papers.arxiv_2602_11031.rightTwistedConj_id_iff_isConj`,
  `Papers.arxiv_2602_11031.rightTwistedConj_iff_exists_mul`,
  `Papers.arxiv_2602_11031.rightTwistedConj_mulAut_iff_isTwistedConj`
- `Papers.arxiv_2602_11031.rightConjAut`,
  `Papers.arxiv_2602_11031.rightConjAut_def`,
  `Papers.arxiv_2602_11031.rightConjAut_apply`,
  `Papers.arxiv_2602_11031.rightConjAut_symm_apply`
- `Papers.arxiv_2602_11031.rightTwistedConj_conj_iff`,
  `Papers.arxiv_2602_11031.rightTwistedConj_mul_left_iff`,
  `Papers.arxiv_2602_11031.rightTwistedConj_mul_right_iff`,
  `Papers.arxiv_2602_11031.rightTwistedConj_tfae`
- `Papers.arxiv_2602_11031.IsOuterFixedElement`,
  `Papers.arxiv_2602_11031.isOuterFixedElement_def`,
  `Papers.arxiv_2602_11031.isOuterFixedElement_iff`,
  `Papers.arxiv_2602_11031.isOuterFixedElement_of_mem_fixedSubgroup`,
  `Papers.arxiv_2602_11031.conjClass_invariant_of_isOuterFixedElement`,
  `Papers.arxiv_2602_11031.conjClass_image_subset_of_isOuterFixedElement`
- `Papers.arxiv_2602_11031.IsOuterFixedPoint`,
  `Papers.arxiv_2602_11031.isOuterFixedPoint_def`,
  `Papers.arxiv_2602_11031.isOuterFixedPoint_iff`,
  `Papers.arxiv_2602_11031.isOuterFixedPoint_mk_iff`,
  `Papers.arxiv_2602_11031.isOuterFixedPoint_iff_map_eq`
- `Papers.arxiv_2602_11031.IsWeaklyFixedPoint`,
  `Papers.arxiv_2602_11031.isWeaklyFixedPoint_def`,
  `Papers.arxiv_2602_11031.isWeaklyFixedPoint_iff`,
  `Papers.arxiv_2602_11031.isWeaklyFixedPoint_of_mem_fixedSubgroup`
- `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPointRel`,
  `Papers.arxiv_2602_11031.isWeaklyOuterFixedPointRel_def`,
  `Papers.arxiv_2602_11031.isWeaklyOuterFixedPointRel_iff`
- `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPoint`,
  `Papers.arxiv_2602_11031.isWeaklyOuterFixedPoint_def`,
  `Papers.arxiv_2602_11031.isWeaklyOuterFixedPoint_iff`
- `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPointRel.isWeaklyFixedPoint`,
  `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPoint.isWeaklyFixedPoint`
- `Papers.arxiv_2602_11031.rightTwistedConj_ne_isTwistedConj_perm_fin_three_witness`,
  `Papers.arxiv_2602_11031.rightTwistedConj_inv_multiplicative_int_witness`,
  `Papers.arxiv_2602_11031.isOuterFixedElement_not_isWeaklyFixedPoint_perm_fin_three_witness`,
  `Papers.arxiv_2602_11031`
  `.isWeaklyOuterFixedPoint_not_isOuterFixedElement_perm_fin_three_witness`,
  `Papers.arxiv_2602_11031.not_isWeaklyFixedPoint_inv_multiplicative_int_witness`

## Source correspondence

- `main.tex` (`arXiv:2602.11031`):
  - Section 1 (definition of `u ~_\psi v`): `Papers.arxiv_2602_11031.RightTwistedConj`,
    `Papers.arxiv_2602_11031.equivalence_rightTwistedConj`,
    `Papers.arxiv_2602_11031.rightTwistedConj_id_iff_isConj`
  - Section 3, `\label{lem: twisted endos}`: `Papers.arxiv_2602_11031.rightConjAut`,
    `Papers.arxiv_2602_11031.rightTwistedConj_conj_iff`,
    `Papers.arxiv_2602_11031.rightTwistedConj_mul_left_iff`,
    `Papers.arxiv_2602_11031.rightTwistedConj_mul_right_iff`,
    `Papers.arxiv_2602_11031.rightTwistedConj_tfae`
  - Section 4 (outer fixed elements/points, conjugacy class invariance, weakly fixed points,
    weakly outer fixed points): `Papers.arxiv_2602_11031.IsOuterFixedElement`,
    `Papers.arxiv_2602_11031.IsOuterFixedPoint`,
    `Papers.arxiv_2602_11031.conjClass_invariant_of_isOuterFixedElement`,
    `Papers.arxiv_2602_11031.conjClass_image_subset_of_isOuterFixedElement`,
    `Papers.arxiv_2602_11031.IsWeaklyFixedPoint`,
    `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPointRel`,
    `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPoint`
  - Section 4, `\label{obs: WFOP}`:
    `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPointRel.isWeaklyFixedPoint`,
    `Papers.arxiv_2602_11031.IsWeaklyOuterFixedPoint.isWeaklyFixedPoint`

## Formalization Notes

- In the introduction of `main.tex`, the displayed defining
  equations for `\sim_\varphi` and `\sim_\psi` print `u` on the left-hand side
  (`u = (x\varphi)^{-1} u x` and `u = (x\psi)^{-1} u x`); this module formalizes the intended
  relation `v = (\psi g)^{-1} u g` appearing in the abstract and in the proof of
  `\label{lem: twisted endos}`.
- In `\label{lem: twisted endos}`, compositions are written in left-argument order
  (`g (\alpha \beta) = \beta(\alpha(g))`), so `\varphi^{-1} \psi \varphi`, `\psi \gamma_{w^{-1}}`,
  and `\gamma_{w^{-1}} \psi` correspond to `φ ∘ ψ ∘ φ⁻¹`, `(rightConjAut w⁻¹) ∘ ψ`, and
  `ψ ∘ (rightConjAut w⁻¹)` under Lean's `MonoidHom.comp`.
- In the introduction of Section 4, the prose writes `([g])\varphi \subseteq [g]`; this is
  formalized both as set-image inclusion
  `Papers.arxiv_2602_11031.conjClass_image_subset_of_isOuterFixedElement` and pointwise as
  `Papers.arxiv_2602_11031.conjClass_invariant_of_isOuterFixedElement`.
- In the definition of outer fixed points and weakly (outer) fixed points in Section 4, the source
  uses ordinary conjugacy `h \sim k` (equivalent to `IsConj k h` by symmetry).
- Formalization note: no mathematical errors found in the formalized statements.
-/

@[expose] public section

namespace Papers.arxiv_2602_11031

open MonoidHom TauCeti

section RightTwistedConj

variable {G : Type*} [Group G]

/-- Right-conjugating `ψ`-twisted conjugacy on a group `G`: `RightTwistedConj ψ u v` holds
when there exists `g : G` such that `v = (ψ g)⁻¹ * u * g`. -/
def RightTwistedConj (ψ : G →* G) (u v : G) : Prop :=
  ∃ g : G, v = (ψ g)⁻¹ * u * g

/-- Definitional unfolding of `RightTwistedConj`. -/
theorem rightTwistedConj_def (ψ : G →* G) (u v : G) :
    RightTwistedConj ψ u v ↔ ∃ g : G, v = (ψ g)⁻¹ * u * g :=
  Iff.rfl

/-- Unfolding characterization of `RightTwistedConj ψ u v`. -/
@[simp, grind =]
theorem rightTwistedConj_iff (ψ : G →* G) {u v : G} :
    RightTwistedConj ψ u v ↔ ∃ g : G, v = (ψ g)⁻¹ * u * g :=
  Iff.rfl

/-- Reflexivity of right-conjugating `ψ`-twisted conjugacy. -/
@[refl]
theorem RightTwistedConj.refl (ψ : G →* G) (u : G) :
    RightTwistedConj ψ u u :=
  ⟨1, by simp⟩

/-- Symmetry of right-conjugating `ψ`-twisted conjugacy. -/
@[symm]
theorem RightTwistedConj.symm {ψ : G →* G} {u v : G} (h : RightTwistedConj ψ u v) :
    RightTwistedConj ψ v u := by
  rcases h with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  simp [mul_assoc]

/-- Transitivity of right-conjugating `ψ`-twisted conjugacy. -/
@[trans]
theorem RightTwistedConj.trans {ψ : G →* G} {u v w : G}
    (huv : RightTwistedConj ψ u v) (hvw : RightTwistedConj ψ v w) :
    RightTwistedConj ψ u w := by
  rcases huv with ⟨g, rfl⟩
  rcases hvw with ⟨h, rfl⟩
  refine ⟨g * h, ?_⟩
  simp [mul_assoc]

/-- `RightTwistedConj ψ` is an equivalence relation on `G`. -/
theorem equivalence_rightTwistedConj (ψ : G →* G) :
    Equivalence (RightTwistedConj ψ) :=
  ⟨RightTwistedConj.refl ψ, RightTwistedConj.symm, RightTwistedConj.trans⟩

/-- For the identity endomorphism `MonoidHom.id G`, `RightTwistedConj (MonoidHom.id G)` coincides
with ordinary conjugacy `IsConj`. -/
theorem rightTwistedConj_id_iff_isConj {u v : G} :
    RightTwistedConj (MonoidHom.id G) u v ↔ IsConj u v := by
  rw [rightTwistedConj_iff, isConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa using hg.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by simpa using hc.symm⟩⟩

/-- Equivalent formulation of `RightTwistedConj ψ u v` clearing the inverse on the left:
`ψ g * v * g⁻¹ = u`. -/
theorem rightTwistedConj_iff_exists_mul (ψ : G →* G) {u v : G} :
    RightTwistedConj ψ u v ↔ ∃ g : G, ψ g * v * g⁻¹ = u := by
  rw [rightTwistedConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
  · rw [hg]
    simp [mul_assoc]
  · rw [← hg]
    simp [mul_assoc]

/-- For an automorphism `φ : MulAut G`, right-conjugating `φ`-twisted conjugacy coincides with
`MonoidHom.IsTwistedConj (φ.symm : G →* G)`. -/
theorem rightTwistedConj_mulAut_iff_isTwistedConj (φ : MulAut G) {u v : G} :
    RightTwistedConj (φ : G →* G) u v ↔ IsTwistedConj (φ.symm : G →* G) u v := by
  rw [rightTwistedConj_iff, isTwistedConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨(φ g)⁻¹, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨(φ.symm h)⁻¹, ?_⟩⟩
  · rw [twistedConj_def]
    simpa [mul_assoc] using hg.symm
  · rw [twistedConj_def] at hh
    simpa [mul_assoc] using hh.symm

end RightTwistedConj

section RightConjAndEquivalences

variable {G : Type*} [Group G]

/-- Right conjugation automorphism `x ↦ g⁻¹ * x * g` on a group `G`. -/
def rightConjAut (g : G) : MulAut G :=
  MulAut.conj g⁻¹

/-- Definitional unfolding of `rightConjAut`. -/
theorem rightConjAut_def (g : G) :
    rightConjAut g = MulAut.conj g⁻¹ :=
  rfl

/-- Applying `rightConjAut g` to `x : G` returns `g⁻¹ * x * g`. -/
@[simp, grind =]
theorem rightConjAut_apply (g x : G) :
    rightConjAut g x = g⁻¹ * x * g := by
  rw [rightConjAut_def, MulAut.conj_apply, inv_inv]

/-- Applying `(rightConjAut g).symm` to `x : G` returns `g * x * g⁻¹`. -/
@[simp, grind =]
theorem rightConjAut_symm_apply (g x : G) :
    (rightConjAut g).symm x = g * x * g⁻¹ := by
  rw [rightConjAut_def, MulAut.conj_symm_apply, inv_inv]

/-- Conjugating an endomorphism `ψ` and the elements `u, v` by an automorphism `φ : MulAut G`
preserves `RightTwistedConj`. -/
theorem rightTwistedConj_conj_iff (ψ : G →* G) (φ : MulAut G) {u v : G} :
    RightTwistedConj ψ u v ↔
      RightTwistedConj ((φ : G →* G).comp (ψ.comp (φ.symm : G →* G))) (φ u) (φ v) := by
  rw [rightTwistedConj_iff, rightTwistedConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨φ g, ?_⟩, fun ⟨g', hg'⟩ ↦ ⟨φ.symm g', ?_⟩⟩
  · have hstep := congrArg φ hg
    simpa [map_mul, map_inv] using hstep
  · apply φ.injective
    simpa [map_mul, map_inv] using hg'

/-- Left-multiplying both elements by `w : G` transforms `ψ`-twisted conjugacy into twisted
conjugacy with respect to `(rightConjAut w⁻¹).toMonoidHom.comp ψ`. -/
theorem rightTwistedConj_mul_left_iff (ψ : G →* G) (w : G) {u v : G} :
    RightTwistedConj ψ u v ↔
      RightTwistedConj ((rightConjAut w⁻¹).toMonoidHom.comp ψ) (w * u) (w * v) := by
  rw [rightTwistedConj_iff, rightTwistedConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
  · simp only [comp_apply, MulEquiv.coe_toMonoidHom, rightConjAut_apply, inv_inv, mul_inv_rev]
    rw [hg]
    simp [mul_assoc]
  · simp only [comp_apply, MulEquiv.coe_toMonoidHom, rightConjAut_apply, inv_inv,
      mul_inv_rev] at hg
    apply mul_left_cancel (a := w)
    simpa [mul_assoc] using hg

/-- Right-multiplying both elements by `w : G` transforms `ψ`-twisted conjugacy into twisted
conjugacy with respect to `ψ.comp (rightConjAut w⁻¹).toMonoidHom`. -/
theorem rightTwistedConj_mul_right_iff (ψ : G →* G) (w : G) {u v : G} :
    RightTwistedConj ψ u v ↔
      RightTwistedConj (ψ.comp (rightConjAut w⁻¹).toMonoidHom) (u * w) (v * w) := by
  rw [rightTwistedConj_iff, rightTwistedConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨w⁻¹ * g * w, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨w * g * w⁻¹, ?_⟩⟩
  · simp only [comp_apply, MulEquiv.coe_toMonoidHom, rightConjAut_apply, inv_inv]
    have hconj : w * (w⁻¹ * g * w) * w⁻¹ = g := by simp [mul_assoc]
    rw [hconj, hg]
    simp [mul_assoc]
  · simp only [comp_apply, MulEquiv.coe_toMonoidHom, rightConjAut_apply, inv_inv] at hg
    apply mul_right_cancel (b := w)
    simpa [mul_assoc] using hg

/-- Four-way equivalence relating `RightTwistedConj ψ u v` to automorphism conjugation and left or
right multiplication by `w : G`. -/
theorem rightTwistedConj_tfae (ψ : G →* G) (φ : MulAut G) (u v w : G) :
    List.TFAE
      [ RightTwistedConj ψ u v,
        RightTwistedConj ((φ : G →* G).comp (ψ.comp (φ.symm : G →* G))) (φ u) (φ v),
        RightTwistedConj ((rightConjAut w⁻¹).toMonoidHom.comp ψ) (w * u) (w * v),
        RightTwistedConj (ψ.comp (rightConjAut w⁻¹).toMonoidHom) (u * w) (v * w) ] := by
  tfae_have 1 ↔ 2 := rightTwistedConj_conj_iff ψ φ
  tfae_have 1 ↔ 3 := rightTwistedConj_mul_left_iff ψ w
  tfae_have 1 ↔ 4 := rightTwistedConj_mul_right_iff ψ w
  tfae_finish

end RightConjAndEquivalences

section OuterAndWeaklyFixedPoints

variable {G : Type*} [Group G]

/-- An element `g : G` is an outer fixed element of an endomorphism `φ : G →* G` when `g` is
conjugate to `φ g`. -/
def IsOuterFixedElement (φ : G →* G) (g : G) : Prop :=
  IsConj g (φ g)

/-- Definitional unfolding of `IsOuterFixedElement`. -/
theorem isOuterFixedElement_def (φ : G →* G) (g : G) :
    IsOuterFixedElement φ g ↔ IsConj g (φ g) :=
  Iff.rfl

/-- Unfolding characterization of `IsOuterFixedElement φ g`. -/
@[simp, grind =]
theorem isOuterFixedElement_iff (φ : G →* G) {g : G} :
    IsOuterFixedElement φ g ↔ IsConj g (φ g) :=
  Iff.rfl

/-- Every fixed point of `φ : G →* G` is an outer fixed element of `φ`. -/
theorem isOuterFixedElement_of_mem_fixedSubgroup {φ : G →* G} {g : G}
    (hg : g ∈ fixedSubgroup φ) : IsOuterFixedElement φ g := by
  rw [isOuterFixedElement_iff, mem_fixedSubgroup.mp hg]

/-- If `g : G` is an outer fixed element of `φ : G →* G`, then the conjugacy class of `g` is
preserved by `φ`. -/
theorem conjClass_invariant_of_isOuterFixedElement {φ : G →* G} {g : G}
    (hg : IsOuterFixedElement φ g) :
    ∀ x : G, ConjClasses.mk x = ConjClasses.mk g → ConjClasses.mk (φ x) = ConjClasses.mk g := by
  intro x hx
  rw [ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
  exact (φ.map_isConj hx).trans ((isOuterFixedElement_iff φ).mp hg).symm

/-- If `g : G` is an outer fixed element of `φ : G →* G`, then `φ` maps the conjugacy class of `g`
into itself. -/
theorem conjClass_image_subset_of_isOuterFixedElement {φ : G →* G} {g : G}
    (hg : IsOuterFixedElement φ g) :
    (fun x ↦ φ x) '' {x | ConjClasses.mk x = ConjClasses.mk g} ⊆
      {x | ConjClasses.mk x = ConjClasses.mk g} := by
  rintro _ ⟨x, hx, rfl⟩
  exact conjClass_invariant_of_isOuterFixedElement hg x hx

/-- A conjugacy class `C : ConjClasses G` is an outer fixed point of `φ : G →* G` when `C` is
the conjugacy class of an outer fixed element of `φ`. -/
def IsOuterFixedPoint (φ : G →* G) (C : ConjClasses G) : Prop :=
  ∃ g : G, ConjClasses.mk g = C ∧ IsOuterFixedElement φ g

/-- Definitional unfolding of `IsOuterFixedPoint`. -/
theorem isOuterFixedPoint_def (φ : G →* G) (C : ConjClasses G) :
    IsOuterFixedPoint φ C ↔ ∃ g : G, ConjClasses.mk g = C ∧ IsOuterFixedElement φ g :=
  Iff.rfl

/-- Unfolding characterization of `IsOuterFixedPoint φ C`. -/
@[simp, grind =]
theorem isOuterFixedPoint_iff (φ : G →* G) {C : ConjClasses G} :
    IsOuterFixedPoint φ C ↔ ∃ g : G, ConjClasses.mk g = C ∧ IsOuterFixedElement φ g :=
  Iff.rfl

/-- The conjugacy class `ConjClasses.mk g` is an outer fixed point of `φ : G →* G` if and only if
`g` is an outer fixed element of `φ`. -/
theorem isOuterFixedPoint_mk_iff (φ : G →* G) {g : G} :
    IsOuterFixedPoint φ (ConjClasses.mk g) ↔ IsOuterFixedElement φ g := by
  refine ⟨?_, fun hg ↦ ⟨g, rfl, hg⟩⟩
  rintro ⟨g', hmk, hg'⟩
  rw [ConjClasses.mk_eq_mk_iff_isConj] at hmk
  rw [isOuterFixedElement_iff] at hg' ⊢
  exact hmk.symm.trans (hg'.trans (φ.map_isConj hmk))

/-- A conjugacy class `C : ConjClasses G` is an outer fixed point of `φ : G →* G` if and only if
`ConjClasses.map φ C = C`. -/
theorem isOuterFixedPoint_iff_map_eq (φ : G →* G) {C : ConjClasses G} :
    IsOuterFixedPoint φ C ↔ ConjClasses.map φ C = C := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [isOuterFixedPoint_mk_iff, isOuterFixedElement_iff]
  change (IsConj g (φ g)) ↔ ConjClasses.mk (φ g) = ConjClasses.mk g
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]

/-- An element `g : G` is a weakly fixed point of `φ : G →* G` when `φ g` is conjugate to some
fixed point `f ∈ TauCeti.fixedSubgroup φ`. -/
def IsWeaklyFixedPoint (φ : G →* G) (g : G) : Prop :=
  ∃ f ∈ fixedSubgroup φ, IsConj f (φ g)

/-- Definitional unfolding of `IsWeaklyFixedPoint`. -/
theorem isWeaklyFixedPoint_def (φ : G →* G) (g : G) :
    IsWeaklyFixedPoint φ g ↔ ∃ f ∈ fixedSubgroup φ, IsConj f (φ g) :=
  Iff.rfl

/-- Unfolding characterization of `IsWeaklyFixedPoint φ g`. -/
@[simp, grind =]
theorem isWeaklyFixedPoint_iff (φ : G →* G) {g : G} :
    IsWeaklyFixedPoint φ g ↔ ∃ f ∈ fixedSubgroup φ, IsConj f (φ g) :=
  Iff.rfl

/-- Every fixed point of `φ : G →* G` is a weakly fixed point of `φ`. -/
theorem isWeaklyFixedPoint_of_mem_fixedSubgroup {φ : G →* G} {g : G}
    (hg : g ∈ fixedSubgroup φ) : IsWeaklyFixedPoint φ g :=
  ⟨g, hg, by rw [mem_fixedSubgroup.mp hg]⟩

/-- An element `x : G` is a weakly outer fixed point of `φ : G →* G` relative to `f : G` when
`f ∈ TauCeti.fixedSubgroup φ` and `φ (g⁻¹ * x * g) = g⁻¹ * f * g` for some `g : G`. -/
def IsWeaklyOuterFixedPointRel (φ : G →* G) (f x : G) : Prop :=
  f ∈ fixedSubgroup φ ∧ ∃ g : G, φ (g⁻¹ * x * g) = g⁻¹ * f * g

/-- Definitional unfolding of `IsWeaklyOuterFixedPointRel`. -/
theorem isWeaklyOuterFixedPointRel_def (φ : G →* G) (f x : G) :
    IsWeaklyOuterFixedPointRel φ f x ↔
      f ∈ fixedSubgroup φ ∧ ∃ g : G, φ (g⁻¹ * x * g) = g⁻¹ * f * g :=
  Iff.rfl

/-- Unfolding characterization of `IsWeaklyOuterFixedPointRel φ f x`. -/
@[simp, grind =]
theorem isWeaklyOuterFixedPointRel_iff (φ : G →* G) {f x : G} :
    IsWeaklyOuterFixedPointRel φ f x ↔
      f ∈ fixedSubgroup φ ∧ ∃ g : G, φ (g⁻¹ * x * g) = g⁻¹ * f * g :=
  Iff.rfl

/-- An element `x : G` is a weakly outer fixed point of `φ : G →* G` when it is a weakly outer
fixed point relative to some `f : G`. -/
def IsWeaklyOuterFixedPoint (φ : G →* G) (x : G) : Prop :=
  ∃ f : G, IsWeaklyOuterFixedPointRel φ f x

/-- Definitional unfolding of `IsWeaklyOuterFixedPoint`. -/
theorem isWeaklyOuterFixedPoint_def (φ : G →* G) (x : G) :
    IsWeaklyOuterFixedPoint φ x ↔ ∃ f : G, IsWeaklyOuterFixedPointRel φ f x :=
  Iff.rfl

/-- Unfolding characterization of `IsWeaklyOuterFixedPoint φ x`. -/
@[simp, grind =]
theorem isWeaklyOuterFixedPoint_iff (φ : G →* G) {x : G} :
    IsWeaklyOuterFixedPoint φ x ↔ ∃ f : G, IsWeaklyOuterFixedPointRel φ f x :=
  Iff.rfl

/-- Every weakly outer fixed point of `φ : G →* G` relative to `f` is a weakly fixed point of `φ`.
-/
theorem IsWeaklyOuterFixedPointRel.isWeaklyFixedPoint {φ : G →* G} {f x : G}
    (hx : IsWeaklyOuterFixedPointRel φ f x) : IsWeaklyFixedPoint φ x := by
  obtain ⟨hf, g, hg⟩ := (isWeaklyOuterFixedPointRel_iff φ).mp hx
  refine (isWeaklyFixedPoint_iff φ).mpr ⟨f, hf, isConj_iff.mpr ⟨φ g * g⁻¹, ?_⟩⟩
  have hconj : (φ g)⁻¹ * φ x * φ g = g⁻¹ * f * g := by
    simpa only [map_mul, map_inv] using hg
  calc (φ g * g⁻¹) * f * (φ g * g⁻¹)⁻¹
      = φ g * (g⁻¹ * f * g) * (φ g)⁻¹ := by simp [mul_assoc]
    _ = φ g * ((φ g)⁻¹ * φ x * φ g) * (φ g)⁻¹ := by rw [← hconj]
    _ = φ x := by simp [mul_assoc]

/-- Every weakly outer fixed point of an endomorphism `φ : G →* G` is a weakly fixed point of `φ`.
-/
theorem IsWeaklyOuterFixedPoint.isWeaklyFixedPoint {φ : G →* G} {x : G}
    (hx : IsWeaklyOuterFixedPoint φ x) : IsWeaklyFixedPoint φ x :=
  let ⟨_, hrel⟩ := (isWeaklyOuterFixedPoint_iff φ).mp hx
  hrel.isWeaklyFixedPoint

end OuterAndWeaklyFixedPoints

section Witnesses

/-- Non-vacuity and convention-separation witness on the nontrivial non-abelian group
`Equiv.Perm (Fin 3)`: for the inner conjugation automorphism `φ = MulAut.conj c` by the `3`-cycle
`c = Equiv.swap 0 1 * Equiv.swap 1 2`, `RightTwistedConj (φ : _ →* _) (Equiv.swap 0 1)
(Equiv.swap 0 2)` holds while `RightTwistedConj (φ : _ →* _) c 1` fails (in contrast with
`IsTwistedConj (φ : _ →* _) c 1`). -/
theorem rightTwistedConj_ne_isTwistedConj_perm_fin_three_witness :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let φ : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj c
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      RightTwistedConj (φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
        (Equiv.swap 0 1) (Equiv.swap 0 2) ∧
      ¬ RightTwistedConj (φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) c 1 ∧
      IsTwistedConj (φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) c 1 := by
  intro c φ
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨1, Equiv.swap 0 1, by decide⟩
  have hpos : RightTwistedConj (φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
      (Equiv.swap 0 1) (Equiv.swap 0 2) := by
    refine ⟨Equiv.swap 0 2, ?_⟩
    decide
  have hneg : ¬ RightTwistedConj (φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) c 1 := by
    rintro ⟨g, hg⟩
    have hval : ((φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) g)⁻¹ * c * g = c := by
      simp [φ, MulAut.conj_apply, mul_assoc]
    rw [hval] at hg
    exact absurd hg (by decide)
  have htw : IsTwistedConj (φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) c 1 := by
    refine ⟨Equiv.swap 0 1, ?_⟩
    rw [twistedConj_def]
    decide
  exact ⟨hnt, hpos, hneg, htw⟩

/-- Nontrivial abelian witness on `Multiplicative ℤ` with inversion `invMonoidHom`:
`Multiplicative.ofAdd 0` and `Multiplicative.ofAdd 2` are right-twisted conjugate, while
`Multiplicative.ofAdd 0` and `Multiplicative.ofAdd 1` are not. -/
theorem rightTwistedConj_inv_multiplicative_int_witness :
    let ψ : Multiplicative ℤ →* Multiplicative ℤ := invMonoidHom
    Nontrivial (Multiplicative ℤ) ∧
      RightTwistedConj ψ (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 2) ∧
      ¬ RightTwistedConj ψ (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) := by
  intro ψ
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, ?_, ?_⟩
  · refine ⟨Multiplicative.ofAdd 1, ?_⟩
    apply Multiplicative.toAdd.injective
    simp [ψ]
  · rintro ⟨g, hg⟩
    have hadd := congrArg Multiplicative.toAdd hg
    simp [ψ] at hadd
    omega

/-- Separation witness on `Equiv.Perm (Fin 3)` showing that an outer fixed element need not be a
weakly fixed point: for `φ = (MulAut.conj (Equiv.swap 0 1 * Equiv.swap 1 2)).toMonoidHom`, the
transposition `Equiv.swap 0 1` is an outer fixed element (and its class is an outer fixed point),
yet it is neither a weakly fixed point nor a weakly outer fixed point. -/
theorem isOuterFixedElement_not_isWeaklyFixedPoint_perm_fin_three_witness :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) := (MulAut.conj c).toMonoidHom
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsOuterFixedElement φ (Equiv.swap 0 1) ∧
      IsOuterFixedPoint φ (ConjClasses.mk (Equiv.swap 0 1)) ∧
      ¬ IsWeaklyFixedPoint φ (Equiv.swap 0 1) ∧
      ¬ IsWeaklyOuterFixedPoint φ (Equiv.swap 0 1) := by
  intro c φ
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨1, Equiv.swap 0 1, by decide⟩
  have hofe : IsOuterFixedElement φ (Equiv.swap 0 1) :=
    isConj_iff.mpr ⟨c, rfl⟩
  have hofp : IsOuterFixedPoint φ (ConjClasses.mk (Equiv.swap 0 1)) :=
    (isOuterFixedPoint_mk_iff φ).mpr hofe
  have hnwf : ¬ IsWeaklyFixedPoint φ (Equiv.swap 0 1) := by
    rintro ⟨f, hf, hconj⟩
    rw [mem_fixedSubgroup] at hf
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    have hbot : ∀ f g : Equiv.Perm (Fin 3),
        c * f * c⁻¹ = f → g * f * g⁻¹ ≠ c * Equiv.swap 0 1 * c⁻¹ := by
      decide
    exact hbot f g hf hg
  exact ⟨hnt, hofe, hofp, hnwf, fun h ↦ hnwf h.isWeaklyFixedPoint⟩

/-- Separation witness on `Equiv.Perm (Fin 3)` using the non-injective sign endomorphism
`σ ↦ if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1`: the `3`-cycle
`c = Equiv.swap 0 1 * Equiv.swap 1 2` is a weakly outer fixed point relative to `1` (hence a weakly
fixed point) without being an outer fixed element, while `Equiv.swap 0 2` is a weakly outer fixed
point relative to the nontrivial fixed point `Equiv.swap 0 1` via `Equiv.swap 0 1`. -/
theorem isWeaklyOuterFixedPoint_not_isOuterFixedElement_perm_fin_three_witness :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) :=
      { toFun := fun σ ↦ if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1
        map_one' := by simp
        map_mul' := fun σ τ ↦ by
          rw [Equiv.Perm.sign_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
            simp [hσ, hτ] }
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsWeaklyOuterFixedPointRel φ 1 c ∧
      IsWeaklyOuterFixedPoint φ c ∧
      IsWeaklyFixedPoint φ c ∧
      ¬ IsOuterFixedElement φ c ∧
      IsWeaklyOuterFixedPointRel φ (Equiv.swap 0 1) (Equiv.swap 0 2) := by
  intro c φ
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨1, Equiv.swap 0 1, by decide⟩
  have hsign_01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hsign_12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hsign_c : Equiv.Perm.sign c = 1 := by
    simp [c, Equiv.Perm.sign_mul, hsign_01, hsign_12]
  have hrel1 : IsWeaklyOuterFixedPointRel φ 1 c := by
    refine ⟨Subgroup.one_mem _, 1, ?_⟩
    simp [φ, hsign_c]
  have hwo1 : IsWeaklyOuterFixedPoint φ c := ⟨1, hrel1⟩
  have hwf1 : IsWeaklyFixedPoint φ c := hwo1.isWeaklyFixedPoint
  have hnofe : ¬ IsOuterFixedElement φ c := by
    rw [isOuterFixedElement_iff]
    have hfc : φ c = 1 := by simp [φ, hsign_c]
    rw [hfc, isConj_one_left]
    decide
  have hf_mem : Equiv.swap (0 : Fin 3) 1 ∈ fixedSubgroup φ := by
    rw [mem_fixedSubgroup]
    simp [φ, hsign_01]
  have hconj_02 :
      (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 2 * Equiv.swap 0 1 = Equiv.swap 1 2 := by
    decide
  have hconj_01 :
      (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 1 = Equiv.swap 0 1 := by
    decide
  have hrel2 : IsWeaklyOuterFixedPointRel φ (Equiv.swap 0 1) (Equiv.swap 0 2) := by
    refine ⟨hf_mem, Equiv.swap 0 1, ?_⟩
    rw [hconj_02, hconj_01]
    simp [φ, hsign_12]
  exact ⟨hnt, hrel1, hwo1, hwf1, hnofe, hrel2⟩

/-- Non-vacuity and negative benchmark witness on `Multiplicative ℤ` with inversion `invMonoidHom`:
`1` is both an outer fixed element and a weakly fixed point, whereas `Multiplicative.ofAdd 1` is
neither an outer fixed element, a weakly fixed point, nor a weakly outer fixed point. -/
theorem not_isWeaklyFixedPoint_inv_multiplicative_int_witness :
    let φ : Multiplicative ℤ →* Multiplicative ℤ := invMonoidHom
    Nontrivial (Multiplicative ℤ) ∧
      fixedSubgroup φ = ⊥ ∧
      IsOuterFixedElement φ 1 ∧
      IsWeaklyFixedPoint φ 1 ∧
      ¬ IsOuterFixedElement φ (Multiplicative.ofAdd 1) ∧
      ¬ IsWeaklyFixedPoint φ (Multiplicative.ofAdd 1) ∧
      ¬ IsWeaklyOuterFixedPoint φ (Multiplicative.ofAdd 1) := by
  intro φ
  have hnt : Nontrivial (Multiplicative ℤ) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩
  have hbot : fixedSubgroup φ = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    rw [mem_fixedSubgroup] at hg
    apply Multiplicative.toAdd.injective
    have hneg := congrArg Multiplicative.toAdd hg
    simp [φ] at hneg
    rw [toAdd_one]
    omega
  have hofe1 : IsOuterFixedElement φ 1 := by
    rw [isOuterFixedElement_iff, map_one]
    exact IsConj.refl 1
  have hwf1 : IsWeaklyFixedPoint φ 1 :=
    isWeaklyFixedPoint_of_mem_fixedSubgroup (Subgroup.one_mem _)
  have hnofe : ¬ IsOuterFixedElement φ (Multiplicative.ofAdd 1) := by
    rw [isOuterFixedElement_iff, isConj_iff_eq]
    intro h
    have hadd := congrArg Multiplicative.toAdd h
    simp [φ] at hadd
  have hnwf : ¬ IsWeaklyFixedPoint φ (Multiplicative.ofAdd 1) := by
    rintro ⟨f, hf, hconj⟩
    have hf1 : f = 1 := Subgroup.mem_bot.mp (hbot ▸ hf)
    rw [hf1, isConj_one_right] at hconj
    have hadd := congrArg Multiplicative.toAdd hconj
    simp [φ] at hadd
  exact ⟨hnt, hbot, hofe1, hwf1, hnofe, hnwf, fun h ↦ hnwf h.isWeaklyFixedPoint⟩

end Witnesses

end Papers.arxiv_2602_11031
