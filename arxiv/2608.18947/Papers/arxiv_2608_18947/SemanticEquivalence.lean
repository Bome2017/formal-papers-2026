module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliel Minatti Andrade and Rogério Augusto
   dos Santos Fajardo, "Translations between interior preorder structures and coherent
   neighbourhood systems for intuitionist modal logic", arXiv:2608.18947 (v1),
   https://arxiv.org/abs/2608.18947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2608_18947.NeighbourhoodSemantics
public import Papers.arxiv_2608_18947.UpsetTopology
import Mathlib.Data.Fintype.EquivFin

/-!
# Transitive Equivalence Between Up-Spaces and Coherent Neighbourhood Spaces

This module formalizes Section 6 (`Final remarks`, `template-sajl.tex`, lines 149–152) of Andrade
and Fajardo (`arXiv:2608.18947v1`), composing the bijective structure translations and semantic
consequence equivalences of Sections 3–5 to establish direct structural, valuation-level, and
deductive equivalences between up-spaces and coherent neighbourhood spaces for the intuitionistic
modal calculus `iS4h` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.18947».UpSpace.toCoherentNeighbourhoodSpace` and
  `Papers.«arxiv-2608.18947».CoherentNeighbourhoodSpace.toUpSpace`: direct composite translations
  between up-spaces and coherent neighbourhood spaces on a preordered set `X`.
* `Papers.«arxiv-2608.18947».upSpaceEquivCoherentNeighbourhoodSpace` and
  `Papers.«arxiv-2608.18947».sigmaUpSpaceEquivCoherentNeighbourhoodSpace`: fiberwise and global
  class-level bijections between up-spaces `(X, ≤, τ)` and coherent neighbourhood spaces
  `(X, ≤, N)`.
* `Papers.«arxiv-2608.18947».evalUp_eq_evalNeighbourhood` and
  `Papers.«arxiv-2608.18947».evalNeighbourhood_eq_evalUp`: coincidence of recursive formula
  valuations across associated up-spaces and coherent neighbourhood spaces, together with
  `forcesUp_iff_forcesNeighbourhood` and `validOnUpSpace_iff_validOnCoherentNeighbourhoodSpace`.
* `Papers.«arxiv-2608.18947».upEntails_iff_coherentNeighbourhoodEntails`: unconditional semantic
  equivalence `Γ ⊩_T A ↔ Γ ⊩_S A` over arbitrary propositional variable types.
* `Papers.«arxiv-2608.18947».is4h_consequence_tfae` and
  `Papers.«arxiv-2608.18947».is4h_consequence_tfae_nat`: four-way equivalence (`List.TFAE`) of
  `Derivable Γ A`, `InteriorEntails Γ A`, `UpEntails Γ A`, and
  `CoherentNeighbourhoodEntails Γ A`.

## Source correspondence

* Section 6 (`template-sajl.tex`, lines 149–152):
  `UpSpace.toCoherentNeighbourhoodSpace`, `CoherentNeighbourhoodSpace.toUpSpace`,
  `upSpaceEquivCoherentNeighbourhoodSpace`, `sigmaUpSpaceEquivCoherentNeighbourhoodSpace`,
  `evalUp_eq_evalNeighbourhood`, `evalNeighbourhood_eq_evalUp`,
  `forcesUp_iff_forcesNeighbourhood`, `validOnUpSpace_iff_validOnCoherentNeighbourhoodSpace`,
  `upEntails_iff_coherentNeighbourhoodEntails`, `is4h_consequence_tfae`,
  `is4h_consequence_tfae_nat`, `fin3_three_way_eval_coincide`
-/

@[expose] public section

namespace Papers.arxiv_2608_18947

universe u w

/-! ### Composite Translations Between Up-Spaces and Coherent Neighbourhood Spaces -/

/-- Direct translation sending an up-space `(X, ≤, τ)` to its associated coherent neighbourhood
space `(X, ≤, N^{i_τ})` via the induced topological interior operator. -/
def UpSpace.toCoherentNeighbourhoodSpace {X : Type u} [Preorder X] (C : UpSpace X) :
    CoherentNeighbourhoodSpace X :=
  C.toInteriorPreorderFrame.toCoherentNeighbourhoodSpace

/-- Unfolding equation for `UpSpace.toCoherentNeighbourhoodSpace`. -/
theorem UpSpace.toCoherentNeighbourhoodSpace_def {X : Type u} [Preorder X] (C : UpSpace X) :
    C.toCoherentNeighbourhoodSpace = C.toInteriorPreorderFrame.toCoherentNeighbourhoodSpace :=
  rfl

/-- Direct translation sending a coherent neighbourhood space `(X, ≤, N)` to its associated
up-space `(X, ≤, τ_{i_N})` via the induced neighbourhood interior operator. -/
def CoherentNeighbourhoodSpace.toUpSpace {X : Type u} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) : UpSpace X :=
  S.toInteriorPreorderFrame.toUpSpace

/-- Unfolding equation for `CoherentNeighbourhoodSpace.toUpSpace`. -/
theorem CoherentNeighbourhoodSpace.toUpSpace_def {X : Type u} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) :
    S.toUpSpace = S.toInteriorPreorderFrame.toUpSpace :=
  rfl

/-- Converting an up-space to a coherent neighbourhood space and back recovers the original
up-space. -/
@[simp, grind =]
theorem toUpSpace_toCoherentNeighbourhoodSpace {X : Type u} [Preorder X] (C : UpSpace X) :
    C.toCoherentNeighbourhoodSpace.toUpSpace = C := by
  rw [CoherentNeighbourhoodSpace.toUpSpace_def, UpSpace.toCoherentNeighbourhoodSpace_def,
    toInteriorPreorderFrame_toCoherentNeighbourhoodSpace, toUpSpace_toInteriorPreorderFrame]

/-- Converting a coherent neighbourhood space to an up-space and back recovers the original
coherent neighbourhood space. -/
@[simp, grind =]
theorem toCoherentNeighbourhoodSpace_toUpSpace {X : Type u} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) :
    S.toUpSpace.toCoherentNeighbourhoodSpace = S := by
  rw [UpSpace.toCoherentNeighbourhoodSpace_def, CoherentNeighbourhoodSpace.toUpSpace_def,
    toInteriorPreorderFrame_toUpSpace, toCoherentNeighbourhoodSpace_toInteriorPreorderFrame]

/-- Fiberwise bijection between up-spaces and coherent neighbourhood spaces on any preordered set
`(X, ≤)`, obtained by composing `(interiorPreorderFrameEquivUpSpace X).symm` with
`interiorPreorderFrameEquivCoherentNeighbourhoodSpace X`. -/
def upSpaceEquivCoherentNeighbourhoodSpace (X : Type u) [Preorder X] :
    UpSpace X ≃ CoherentNeighbourhoodSpace X :=
  (interiorPreorderFrameEquivUpSpace X).symm.trans
    (interiorPreorderFrameEquivCoherentNeighbourhoodSpace X)

/-- Forward evaluation of `upSpaceEquivCoherentNeighbourhoodSpace`. -/
@[simp, grind =]
theorem upSpaceEquivCoherentNeighbourhoodSpace_apply {X : Type u} [Preorder X] (C : UpSpace X) :
    upSpaceEquivCoherentNeighbourhoodSpace X C = C.toCoherentNeighbourhoodSpace :=
  rfl

/-- Inverse evaluation of `upSpaceEquivCoherentNeighbourhoodSpace`. -/
@[simp, grind =]
theorem upSpaceEquivCoherentNeighbourhoodSpace_symm_apply {X : Type u} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) :
    (upSpaceEquivCoherentNeighbourhoodSpace X).symm S = S.toUpSpace :=
  rfl

/-- Global class-level bijection across all preordered sets `(X, ≤)` in `Type u` between up-spaces
and coherent neighbourhood spaces. -/
def sigmaUpSpaceEquivCoherentNeighbourhoodSpace :
    (Σ (X : Type u) (_ : Preorder X), UpSpace X) ≃
      (Σ (X : Type u) (_ : Preorder X), CoherentNeighbourhoodSpace X) :=
  sigmaInteriorPreorderFrameEquivUpSpace.symm.trans
    sigmaInteriorPreorderFrameEquivCoherentNeighbourhoodSpace

/-! ### Valuation, Forcing, Validity, and Semantic Consequence Equivalence -/

/-- For any up-space `C`, valuation `v`, and formula `A`, the up-space extension `evalUp C v A`
coincides with `evalNeighbourhood` on the associated coherent neighbourhood space. -/
theorem evalUp_eq_evalNeighbourhood {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (A : Formula P) :
    evalUp C v A = evalNeighbourhood C.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace v A := by
  rw [evalUp_eq_evalInterior, UpSpace.toCoherentNeighbourhoodSpace_def,
    evalInterior_eq_evalNeighbourhood]

/-- For any coherent neighbourhood space `S`, valuation `v`, and formula `A`, the neighbourhood
extension `evalNeighbourhood S.toNeighbourhoodSpace v A` coincides with `evalUp` on
`S.toUpSpace`. -/
theorem evalNeighbourhood_eq_evalUp {P : Type u} {X : Type w} [Preorder X]
    (S : CoherentNeighbourhoodSpace X) (v : P → Upset X) (A : Formula P) :
    evalNeighbourhood S.toNeighbourhoodSpace v A = evalUp S.toUpSpace v A := by
  rw [evalNeighbourhood_eq_evalInterior, CoherentNeighbourhoodSpace.toUpSpace_def,
    evalInterior_eq_evalUp]

/-- Worldwise forcing on an up-space `C` coincides with worldwise forcing on its associated
coherent neighbourhood space. -/
theorem forcesUp_iff_forcesNeighbourhood {P : Type u} {X : Type w} [Preorder X] (C : UpSpace X)
    (v : P → Upset X) (x : X) (A : Formula P) :
    ForcesUp C v x A ↔
      ForcesNeighbourhood C.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace v x A := by
  rw [forcesUp_iff_forcesInterior, UpSpace.toCoherentNeighbourhoodSpace_def,
    forcesInterior_iff_forcesNeighbourhood]

/-- Frame validity on an up-space `C` coincides with frame validity on its associated coherent
neighbourhood space. -/
theorem validOnUpSpace_iff_validOnCoherentNeighbourhoodSpace {P : Type u} {X : Type w} [Preorder X]
    (C : UpSpace X) (A : Formula P) :
    ValidOnUpSpace C A ↔
      ValidOnNeighbourhoodSpace C.toCoherentNeighbourhoodSpace.toNeighbourhoodSpace A := by
  rw [validOnUpSpace_iff_validOnInteriorFrame, UpSpace.toCoherentNeighbourhoodSpace_def,
    validOnInteriorFrame_iff_validOnCoherentNeighbourhoodSpace]

/-- Transitivity of semantic equivalence: over any propositional variable type `P`, up-semantic
consequence coincides with coherent-neighbourhood semantic consequence (`Γ ⊩_T A ↔ Γ ⊩_S A`). -/
theorem upEntails_iff_coherentNeighbourhoodEntails {P : Type u} {Γ : Set (Formula P)}
    {A : Formula P} :
    UpEntails Γ A ↔ CoherentNeighbourhoodEntails Γ A :=
  interiorEntails_iff_upEntails.symm.trans interiorEntails_iff_coherentNeighbourhoodEntails

/-- Over an infinite supply of propositional variables, syntactic `iS4h` derivability and semantic
consequence across interior preorder frames, up-spaces, and coherent neighbourhood spaces are all
equivalent. -/
theorem is4h_consequence_tfae {P : Type u} [Infinite P] (Γ : Set (Formula P)) (A : Formula P) :
    List.TFAE
      [Derivable Γ A,
       InteriorEntails Γ A,
       UpEntails Γ A,
       CoherentNeighbourhoodEntails Γ A] := by
  tfae_have 1 ↔ 2 := derivable_iff_interiorEntails
  tfae_have 2 ↔ 3 := interiorEntails_iff_upEntails
  tfae_have 2 ↔ 4 := interiorEntails_iff_coherentNeighbourhoodEntails
  tfae_finish

/-- Unconditional four-way equivalence on `Formula ℕ` between `iS4h` syntactic consequence,
interior preorder consequence, up-space consequence, and coherent neighbourhood consequence. -/
theorem is4h_consequence_tfae_nat (Γ : Set (Formula ℕ)) (A : Formula ℕ) :
    List.TFAE
      [Derivable Γ A,
       InteriorEntails Γ A,
       UpEntails Γ A,
       CoherentNeighbourhoodEntails Γ A] :=
  is4h_consequence_tfae Γ A

/-- Joint non-Boolean, non-discrete benchmark verification across all three semantic structures on
the three-element chain `Fin 3`: `fin3InteriorFrame`, `fin3UpSpace`, and
`fin3CoherentNeighbourhoodSpace` correspond under all pairwise translations and evaluate every
formula identically, while refuting both excluded middle (`p ∨ ¬p`) and modal collapse
(`p → □p`). -/
theorem fin3_three_way_eval_coincide (v : ℕ → Upset (Fin 3)) (A : Formula ℕ) :
    fin3UpSpace.toCoherentNeighbourhoodSpace = fin3CoherentNeighbourhoodSpace ∧
      evalInterior fin3InteriorFrame v A = evalUp fin3UpSpace v A ∧
      evalUp fin3UpSpace v A =
        evalNeighbourhood fin3CoherentNeighbourhoodSpace.toNeighbourhoodSpace v A ∧
      ¬ ValidOnUpSpace fin3UpSpace (.or (.var (0 : ℕ)) (.neg (.var 0))) ∧
      ¬ ValidOnUpSpace fin3UpSpace (.imp (.var (0 : ℕ)) (.box (.var 0))) := by
  have hBridge : fin3UpSpace.toCoherentNeighbourhoodSpace = fin3CoherentNeighbourhoodSpace := by
    rw [fin3UpSpace_def, fin3CoherentNeighbourhoodSpace_def,
      UpSpace.toCoherentNeighbourhoodSpace_def, toInteriorPreorderFrame_toUpSpace]
  refine ⟨hBridge, ?_, ?_, ?_, ?_⟩
  · rw [fin3UpSpace_def]
    exact evalInterior_eq_evalUp fin3InteriorFrame v A
  · rw [← hBridge]
    exact evalUp_eq_evalNeighbourhood fin3UpSpace v A
  · intro hEM
    have hAt : evalInterior fin3InteriorFrame (fun _ => fin3MidUpset)
        (.or (.var (0 : ℕ)) (.neg (.var 0))) = ⊤ := by
      rw [evalInterior_eq_evalUp, ← fin3UpSpace_def]
      exact hEM (fun _ => fin3MidUpset)
    simp only [evalInterior_or, evalInterior_var, evalInterior_neg] at hAt
    exact fin3MidUpset_sup_compl_ne_top hAt
  · intro hCol
    have hAt : evalInterior fin3InteriorFrame (fun _ => fin3MidUpset)
        (.imp (.var (0 : ℕ)) (.box (.var 0))) = ⊤ := by
      rw [evalInterior_eq_evalUp, ← fin3UpSpace_def]
      exact hCol (fun _ => fin3MidUpset)
    simp only [evalInterior_imp, evalInterior_var, evalInterior_box,
      fin3InteriorFrame_apply_mid.1, himp_bot] at hAt
    have hBot : fin3MidUpset = ⊥ := by
      have hSub : fin3MidUpset ≤ fin3MidUpsetᶜᶜ := le_compl_compl
      rw [hAt, compl_top] at hSub
      exact le_bot_iff.mp hSub
    exact fin3MidUpset_ne_bot hBot

end Papers.arxiv_2608_18947
