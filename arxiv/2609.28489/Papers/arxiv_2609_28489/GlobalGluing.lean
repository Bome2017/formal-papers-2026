module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Projective blowups: a formal
   and multicentered proof", arXiv:2609.28489, https://arxiv.org/abs/2609.28489. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28489.AffineUniversal

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Local Chart Blowups, Overlap Isomorphisms, Cocycle, and Global Gluing (`BlGlob`)

For a presented centre `Z : PreClos X` with finite index type `Z.indnumb`, this module constructs
the local affine chart blowups `projLoc Z γ := BlMu (idealLoc Z γ)`, their pairwise overlap
preimages `projLocPair Z γ δ`, the canonical overlap swap isomorphism `projLocPairSwap Z γ δ`
over `openPair Z γ δ`, the triple overlap transition maps `projLocPairT' Z i j k` and their
cocycle identity, and the glued global blowup scheme `BlGlob Z` over `X`, proved under standard
Lean axioms.

## Main declarations

* `idealLoc`, `locToClos_idealLoc`: chart ideals `(Z.ideal i γ)_i` and identification of
  `locToClos (Z.cov.X γ) (idealLoc Z γ)` with the pullback of `[Z]` along `Z.cov.f γ`.
* `projLoc`, `projLocToX`, `openPair`, `projLocPair`, `projLocPairMor`, `projLocPairIncl`:
  local chart blowups, chart overlaps, and open preimages in each local blowup.
* `isCars_projLocPair_snd`, `projLocPairOpenIso`, `idealLoc_map_eq_on_openPair`: Cartier property
  of the opposite chart ideals on `projLocPair Z γ δ` and affine-open base-change identification
  with `BlMu`.
* `projLocPairSwap`, `projLocPairSwapIso`, `projLocPair_swap_existsUnique`,
  `projLocPair_swap_existsUnique_over`, `projLocPairSwap_restrict_open`: canonical unique swap
  isomorphism `projLocPair Z γ δ ≅ projLocPair Z δ γ` over `openPair Z γ δ` and its compatibility
  with affine-open base change.
* `projLocTriple`, `projLocPairT'`, `projLocPairT'_snd`, `projLocPairT'_cocycle`: triple overlap
  fibre products, universal-property transition morphisms, and the triple cocycle identity.
* `preBlGlob`, `BlGlob`, `BlGlob.iota`, `BlGlob.toBase`, `instOverBlGlobX`, `BlGlob.iota_over`,
  `BlGlob.range_iota_eq_preimage`: gluing datum, global blowup scheme over `X`, chart open
  immersions, and identification of `Set.range (BlGlob.iota Z γ)` with the preimage of
  `Set.range (Z.cov.f γ)`.

## Source correspondence

* `blowups.tex` (`arXiv:2609.28489`):
  `ssec:overlaps` (`ideal_loc`, `Proj_loc`, `open_pair`, `Proj_loc_pair`, `Proj_loc_pair_mor`,
  `prop:swap`, `Proj_loc_pair_lemm`, `Proj_loc_pair_swap`), `ssec:cocycle` (`Proj_loc_pair_t'`,
  cocycle identity), and `ssec:global` (`PreBlGlob`, `BlGlob`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_28489

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u w

/-! ### 1. Local blowups, chart-centre identification, and overlaps -/

section LocalOverlaps

variable {X : Scheme.{u}}

/-- The family of ideals `(Z.ideal i γ)_i` cutting out a presented centre `Z` on the `γ`-th
affine chart `Spec (Z.cov.X γ)`. -/
@[expose] def idealLoc (Z : PreClos.{u, w} X) (γ : Z.cov.I₀) : Z.indnumb → Ideal (Z.cov.X γ) :=
  fun i ↦ Z.ideal i γ

/-- Evaluation of `idealLoc Z γ` at a component index `i : Z.indnumb`. -/
theorem idealLoc_apply (Z : PreClos.{u, w} X) (γ : Z.cov.I₀) (i : Z.indnumb) :
    idealLoc Z γ i = Z.ideal i γ := rfl

/-- On each chart `γ : Z.cov.I₀`, the affine centre `locToClos (Z.cov.X γ) (idealLoc Z γ)` agrees
with the pullback of `[Z]` along `Z.cov.f γ : Spec (Z.cov.X γ) ⟶ X`. -/
theorem locToClos_idealLoc (Z : PreClos.{u, w} X) (γ : Z.cov.I₀) :
    locToClos (Z.cov.X γ) (idealLoc Z γ) =
      pullbackClos (Z.cov.f γ) (Quotient.mk (relSetoid X) Z) := by
  apply Quotient.sound
  refine ⟨⟨Equiv.refl Z.indnumb, fun i ↦ Z.condiso i γ, fun i ↦ ⟨?_⟩⟩⟩
  let i₀ : Z.indnumb := i
  change (Z.condiso i₀ γ).hom ≫ pullback.snd (Z.subscheme i₀ ↘ X) (Z.cov.f γ) =
    Spec (.of (Z.cov.X γ ⧸ idealLoc Z γ i₀)) ↘ Spec (Z.cov.X γ)
  rw [Z.condiso_hom_comp_snd i₀ γ, AlgebraicGeometry.specOverSpec_over]; rfl

/-- The affine blowup `B_γ := BlMu (idealLoc Z γ)` of the `γ`-th chart of `Z`. -/
@[reducible, expose] noncomputable def projLoc (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ : Z.cov.I₀) : Scheme.{u} :=
  BlMu (idealLoc Z γ)

/-- Composite morphism `projLoc Z γ ⟶ Spec (Z.cov.X γ) ⟶ X` from the `γ`-th local blowup to `X`. -/
@[expose] noncomputable def projLocToX (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ : Z.cov.I₀) : projLoc Z γ ⟶ X :=
  (projLoc Z γ ↘ Spec (Z.cov.X γ)) ≫ Z.cov.f γ

/-- Chart overlap `U_{γδ} := U_γ ×_X U_δ` for two charts `γ, δ : Z.cov.I₀`. -/
@[reducible, expose] noncomputable def openPair (Z : PreClos.{u, w} X)
    (γ δ : Z.cov.I₀) : Scheme.{u} :=
  pullback (Z.cov.f γ) (Z.cov.f δ)

/-- Preimage `V_{γδ} := U_{γδ} ×_{Spec A_γ} B_γ` of `openPair Z γ δ` inside `projLoc Z γ`. -/
@[reducible, expose] noncomputable def projLocPair (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) : Scheme.{u} :=
  pullback (pullback.fst (Z.cov.f γ) (Z.cov.f δ)) (projLoc Z γ ↘ Spec (Z.cov.X γ))

/-- Projection morphism `π_{γδ} : projLocPair Z γ δ ⟶ openPair Z γ δ`. -/
@[expose] noncomputable def projLocPairMor (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) : projLocPair Z γ δ ⟶ openPair Z γ δ :=
  pullback.fst (pullback.fst (Z.cov.f γ) (Z.cov.f δ)) (projLoc Z γ ↘ Spec (Z.cov.X γ))

/-- Canonical open inclusion `f_{γδ} : projLocPair Z γ δ ⟶ projLoc Z γ`. -/
@[expose] noncomputable def projLocPairIncl (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) : projLocPair Z γ δ ⟶ projLoc Z γ :=
  pullback.snd (pullback.fst (Z.cov.f γ) (Z.cov.f δ)) (projLoc Z γ ↘ Spec (Z.cov.X γ))

/-- The inclusion `projLocPairIncl Z γ δ` is an open immersion, being a base change of `Z.cov.f δ`.
-/
instance instIsOpenImmersionProjLocPairIncl (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) : IsOpenImmersion (projLocPairIncl Z γ δ) := by
  dsimp only [projLocPairIncl]; infer_instance

/-- Commutativity of the defining pullback square of `projLocPair Z γ δ` over `Spec (Z.cov.X γ)`. -/
@[reassoc] theorem projLocPair_condition (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) :
    projLocPairMor Z γ δ ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ) =
      projLocPairIncl Z γ δ ≫ projLoc Z γ ↘ Spec (Z.cov.X γ) :=
  pullback.condition

/-- On the self-overlap `(γ, γ)`, the two projections `openPair Z γ γ ⟶ Spec (Z.cov.X γ)` coincide.
-/
theorem openPair_fst_eq_snd_self (Z : PreClos.{u, w} X) (γ : Z.cov.I₀) :
    pullback.fst (Z.cov.f γ) (Z.cov.f γ) = pullback.snd (Z.cov.f γ) (Z.cov.f γ) :=
  (cancel_mono (Z.cov.f γ)).mp pullback.condition

/-- On the self-overlap `openPair Z γ γ`, the pullback symmetry isomorphism is the identity. -/
theorem openPair_pullbackSymmetry_self (Z : PreClos.{u, w} X) (γ : Z.cov.I₀) :
    (pullbackSymmetry (Z.cov.f γ) (Z.cov.f γ)).hom = 𝟙 (openPair Z γ γ) := by
  apply pullback.hom_ext
  · rw [pullbackSymmetry_hom_comp_fst, Category.id_comp, openPair_fst_eq_snd_self]
  · rw [pullbackSymmetry_hom_comp_snd, Category.id_comp, ← openPair_fst_eq_snd_self]

/-- On the diagonal `(γ, γ)`, the overlap inclusion `projLocPairIncl Z γ γ` is an isomorphism. -/
instance instIsIsoProjLocPairInclSelf (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ : Z.cov.I₀) : IsIso (projLocPairIncl Z γ γ) := by
  have : IsIso (pullback.fst (Z.cov.f γ) (Z.cov.f γ)) :=
    ⟨⟨pullback.lift (𝟙 _) (𝟙 _) rfl, by
      apply pullback.hom_ext
      · simp
      · simp [← openPair_fst_eq_snd_self Z γ],
      by simp⟩⟩
  exact Limits.pullback_snd_iso_of_left_iso _ _

end LocalOverlaps

/-! ### 2. Overlap comparison isomorphism (`projLocPairSwap`) -/

section OverlapSwap

variable {X : Scheme.{u}}

@[reassoc]
private theorem pullbackSymmetry_comp_swap {A B S : Scheme.{u}} (f : A ⟶ S) (g : B ⟶ S) :
    (pullbackSymmetry f g).hom ≫ (pullbackSymmetry g f).hom = 𝟙 (pullback f g) := by
  apply pullback.hom_ext <;> simp

/-- On `projLocPair Z γ δ`, pulling back `idealLoc Z γ` along
`projLocPairMor Z γ δ ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ)` yields a Cartier centre. -/
theorem isCars_projLocPair_fst (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    IsCars (pullbackClos (projLocPairMor Z γ δ ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ))
      (locToClos (Z.cov.X γ) (idealLoc Z γ))) := by
  rw [projLocPair_condition]
  exact isCars_pullback_flat_blMu (idealLoc Z γ) (projLocPairIncl Z γ δ)

/-- On `projLocPair Z γ δ`, pulling back the opposite chart's affine centre `idealLoc Z δ` along
`projLocPairMor Z γ δ ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ)` yields a Cartier centre. -/
theorem isCars_projLocPair_snd (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    IsCars (pullbackClos (projLocPairMor Z γ δ ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ))
      (locToClos (Z.cov.X δ) (idealLoc Z δ))) := by
  have h1 := isCars_projLocPair_fst Z γ δ
  let Zc : Clos.{u, w} X := Quotient.mk (relSetoid X) Z
  have heq :
      pullbackClos (projLocPairMor Z γ δ ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ))
        (locToClos (Z.cov.X γ) (idealLoc Z γ)) =
      pullbackClos (projLocPairMor Z γ δ ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ))
        (locToClos (Z.cov.X δ) (idealLoc Z δ)) := by
    rw [show locToClos (Z.cov.X γ) (idealLoc Z γ) = pullbackClos (Z.cov.f γ) Zc from
        locToClos_idealLoc Z γ,
      show locToClos (Z.cov.X δ) (idealLoc Z δ) = pullbackClos (Z.cov.f δ) Zc from
        locToClos_idealLoc Z δ,
      ← pullbackClos_comp, ← pullbackClos_comp, Category.assoc, pullback.condition,
      ← Category.assoc]
  exact heq ▸ h1

/-- Canonical base-change isomorphism identifying the restriction of `projLocPair Z γ δ` to any
affine open `i : Spec C ⟶ openPair Z γ δ` with `BlMu` of the extended ideals of `idealLoc Z γ`. -/
noncomputable def projLocPairOpenIso (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) {C : CommRingCat.{u}} (i : Spec C ⟶ openPair Z γ δ) [IsOpenImmersion i] :
    pullback (projLocPairMor Z γ δ) i ≅
      BlMu (fun k ↦
        (idealLoc Z γ k).map (Spec.preimage (i ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ))).hom) :=
  let f₁ := pullback.fst (Z.cov.f γ) (Z.cov.f δ)
  let φ := Spec.preimage (i ≫ f₁)
  have : IsOpenImmersion (Spec.map φ) := by
    dsimp only [φ]; rw [Spec.map_preimage]; exact IsOpenImmersion.comp i f₁
  pullbackSymmetry (projLocPairMor Z γ δ) i ≪≫
    pullbackRightPullbackFstIso f₁ (projLoc Z γ ↘ Spec (Z.cov.X γ)) i ≪≫
    pullbackSymmetry (i ≫ f₁) (projLoc Z γ ↘ Spec (Z.cov.X γ)) ≪≫
    pullback.congrHom rfl (Spec.map_preimage (i ≫ f₁)).symm ≪≫
    baseChangeBlMuOpenIso φ (idealLoc Z γ)

/-- The forward direction of `projLocPairOpenIso Z γ δ i` commutes with the projections to
`Spec C`. -/
@[simp, reassoc]
theorem projLocPairOpenIso_hom_over (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) {C : CommRingCat.{u}} (i : Spec C ⟶ openPair Z γ δ) [IsOpenImmersion i] :
    (projLocPairOpenIso Z γ δ i).hom ≫
        BlMu (fun k ↦ (idealLoc Z γ k).map
          (Spec.preimage (i ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ))).hom) ↘ Spec C =
      pullback.snd (projLocPairMor Z γ δ) i := by
  dsimp only [projLocPairOpenIso, projLocPairMor]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom]
  simp only [Category.assoc, baseChangeBlMuOpenIso_hom_over, pullback.congrHom_hom,
    pullback.lift_snd, Category.comp_id, pullbackSymmetry_hom_comp_snd,
    pullbackRightPullbackFstIso_hom_fst]
  exact pullbackSymmetry_hom_comp_fst _ i

/-- On any affine scheme mapping to `openPair Z γ δ`, the extensions of `idealLoc Z γ` and
`idealLoc Z δ` along the two overlap projections agree in `C`. -/
theorem idealLoc_map_eq_on_openPair (Z : PreClos.{u, w} X) (γ δ : Z.cov.I₀)
    {C : CommRingCat.{u}} (i : Spec C ⟶ openPair Z γ δ) :
    (fun k ↦ (idealLoc Z γ k).map
        (Spec.preimage (i ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ))).hom) =
      (fun k ↦ (idealLoc Z δ k).map
        (Spec.preimage (i ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ))).hom) := by
  funext k
  exact preClos_ideal_eq_of_rel_of_ringHom
    ⟨Equiv.refl Z.indnumb, fun _ ↦ Iso.refl _, fun _ ↦ ⟨Category.id_comp _⟩⟩ k γ δ
    (Spec.preimage (i ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ)))
    (Spec.preimage (i ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ)))
    (by rw [Spec.map_preimage, Spec.map_preimage, Category.assoc, Category.assoc,
      pullback.condition])

/-- Canonical overlap transition morphism `t_{γδ} : projLocPair Z γ δ ⟶ projLocPair Z δ γ`
induced by the affine universal property of `projLoc Z δ = BlMu (idealLoc Z δ)`. -/
noncomputable def projLocPairSwap (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) : projLocPair Z γ δ ⟶ projLocPair Z δ γ :=
  pullback.lift
    (projLocPairMor Z γ δ ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom)
    (existsUnique_blMu_hom_of_comp (idealLoc Z δ)
      (projLocPairMor Z γ δ ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ))
      (isCars_projLocPair_snd Z γ δ)).choose
    (by
      rw [Category.assoc, pullbackSymmetry_hom_comp_fst,
        (existsUnique_blMu_hom_of_comp (idealLoc Z δ)
          (projLocPairMor Z γ δ ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ))
          (isCars_projLocPair_snd Z γ δ)).choose_spec.1])

/-- `projLocPairSwap Z γ δ` commutes with the overlap projections up to `pullbackSymmetry`. -/
@[simp, reassoc]
theorem projLocPairSwap_mor (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    projLocPairSwap Z γ δ ≫ projLocPairMor Z δ γ =
      projLocPairMor Z γ δ ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom :=
  pullback.lift_fst _ _ _

/-- Composing `projLocPairSwap Z γ δ ≫ projLocPairIncl Z δ γ` with `projLoc Z δ ↘ Spec (Z.cov.X δ)`
yields `projLocPairMor Z γ δ ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ)`. -/
@[reassoc]
theorem projLocPairSwap_incl_over (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    projLocPairSwap Z γ δ ≫ projLocPairIncl Z δ γ ≫ projLoc Z δ ↘ Spec (Z.cov.X δ) =
      projLocPairMor Z γ δ ≫ pullback.snd (Z.cov.f γ) (Z.cov.f δ) := by
  rw [← projLocPair_condition, projLocPairSwap_mor_assoc, pullbackSymmetry_hom_comp_fst]

/-- Extensionality of morphisms `W ⟶ projLocPair Z δ γ` from their projection
`q : W ⟶ openPair Z δ γ` whenever `locToClos (Z.cov.X δ) (idealLoc Z δ)` pulls back to a Cartier
centre along `q ≫ pullback.fst (Z.cov.f δ) (Z.cov.f γ)`. -/
theorem projLocPair_hom_ext_of_mor (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) {W : Scheme.{u}} (q : W ⟶ openPair Z δ γ)
    (hq : IsCars (pullbackClos (q ≫ pullback.fst (Z.cov.f δ) (Z.cov.f γ))
      (locToClos (Z.cov.X δ) (idealLoc Z δ))))
    {f₁ f₂ : W ⟶ projLocPair Z δ γ}
    (hf₁ : f₁ ≫ projLocPairMor Z δ γ = q) (hf₂ : f₂ ≫ projLocPairMor Z δ γ = q) :
    f₁ = f₂ := by
  apply pullback.hom_ext
  · exact hf₁.trans hf₂.symm
  · refine blMu_hom_ext_of_comp (idealLoc Z δ) (q ≫ pullback.fst (Z.cov.f δ) (Z.cov.f γ)) hq ?_ ?_
    · change f₁ ≫ projLocPairIncl Z δ γ ≫ projLoc Z δ ↘ Spec (Z.cov.X δ) = _
      rw [← projLocPair_condition, ← Category.assoc, hf₁]
    · change f₂ ≫ projLocPairIncl Z δ γ ≫ projLoc Z δ ↘ Spec (Z.cov.X δ) = _
      rw [← projLocPair_condition, ← Category.assoc, hf₂]

/-- Uniqueness of `projLocPairSwap Z γ δ` among morphisms `projLocPair Z γ δ ⟶ projLocPair Z δ γ`
intertwining `projLocPairMor` with `pullbackSymmetry`. -/
theorem projLocPairSwap_unique (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) {f : projLocPair Z γ δ ⟶ projLocPair Z δ γ}
    (hf : f ≫ projLocPairMor Z δ γ =
      projLocPairMor Z γ δ ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom) :
    f = projLocPairSwap Z γ δ := by
  refine projLocPair_hom_ext_of_mor Z γ δ
    (projLocPairMor Z γ δ ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom) ?_
    hf (projLocPairSwap_mor Z γ δ)
  rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
  exact isCars_projLocPair_snd Z γ δ

/-- On the diagonal `(γ, γ)`, the overlap swap morphism is the identity. -/
@[simp]
theorem projLocPairSwap_id (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ : Z.cov.I₀) :
    projLocPairSwap Z γ γ = 𝟙 (projLocPair Z γ γ) := by
  symm; apply projLocPairSwap_unique
  rw [Category.id_comp, openPair_pullbackSymmetry_self, Category.comp_id]

/-- Performing `projLocPairSwap` twice yields the identity on `projLocPair Z γ δ`. -/
@[simp, reassoc]
theorem projLocPairSwap_comp_swap (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    projLocPairSwap Z γ δ ≫ projLocPairSwap Z δ γ = 𝟙 (projLocPair Z γ δ) := by
  refine projLocPair_hom_ext_of_mor Z δ γ (projLocPairMor Z γ δ)
    (isCars_projLocPair_fst Z γ δ) ?_ (Category.id_comp _)
  rw [Category.assoc, projLocPairSwap_mor, projLocPairSwap_mor_assoc,
    pullbackSymmetry_comp_swap, Category.comp_id]

/-- Canonical swap isomorphism `projLocPair Z γ δ ≅ projLocPair Z δ γ` over `openPair Z γ δ`. -/
@[expose] noncomputable def projLocPairSwapIso (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) : projLocPair Z γ δ ≅ projLocPair Z δ γ where
  hom := projLocPairSwap Z γ δ
  inv := projLocPairSwap Z δ γ
  hom_inv_id := projLocPairSwap_comp_swap Z γ δ
  inv_hom_id := projLocPairSwap_comp_swap Z δ γ

@[simp] theorem projLocPairSwapIso_hom (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    (projLocPairSwapIso Z γ δ).hom = projLocPairSwap Z γ δ := rfl

@[simp] theorem projLocPairSwapIso_inv (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    (projLocPairSwapIso Z γ δ).inv = projLocPairSwap Z δ γ := rfl

/-- Unique existence of the overlap swap isomorphism `projLocPair Z γ δ ≅ projLocPair Z δ γ`
compatible with the projections to `openPair Z γ δ` and `openPair Z δ γ`. -/
theorem projLocPair_swap_existsUnique (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) :
    ∃! e : projLocPair Z γ δ ≅ projLocPair Z δ γ,
      e.hom ≫ projLocPairMor Z δ γ =
        projLocPairMor Z γ δ ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom :=
  ⟨projLocPairSwapIso Z γ δ, projLocPairSwap_mor Z γ δ,
    fun _ he ↦ Iso.ext (projLocPairSwap_unique Z γ δ he)⟩

/-- `Over`-form of `projLocPair_swap_existsUnique`: viewing both `projLocPair Z γ δ` and
`projLocPair Z δ γ` as schemes over `openPair Z γ δ`, there is a unique isomorphism between them
over `openPair Z γ δ`. -/
theorem projLocPair_swap_existsUnique_over (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) :
    let _ : (projLocPair Z γ δ).Over (openPair Z γ δ) := ⟨projLocPairMor Z γ δ⟩
    let _ : (projLocPair Z δ γ).Over (openPair Z γ δ) :=
      ⟨projLocPairMor Z δ γ ≫ (pullbackSymmetry (Z.cov.f δ) (Z.cov.f γ)).hom⟩
    ∃! e : projLocPair Z γ δ ≅ projLocPair Z δ γ, e.hom.IsOver (openPair Z γ δ) := by
  let _ : (projLocPair Z γ δ).Over (openPair Z γ δ) := ⟨projLocPairMor Z γ δ⟩
  let _ : (projLocPair Z δ γ).Over (openPair Z γ δ) :=
    ⟨projLocPairMor Z δ γ ≫ (pullbackSymmetry (Z.cov.f δ) (Z.cov.f γ)).hom⟩
  refine ⟨projLocPairSwapIso Z γ δ, ⟨?_⟩, fun e he ↦ Iso.ext (projLocPairSwap_unique Z γ δ ?_)⟩
  · change projLocPairSwap Z γ δ ≫
        projLocPairMor Z δ γ ≫ (pullbackSymmetry (Z.cov.f δ) (Z.cov.f γ)).hom =
      projLocPairMor Z γ δ
    rw [projLocPairSwap_mor_assoc, pullbackSymmetry_comp_swap, Category.comp_id]
  · have h := congrArg (· ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom) he.1
    change (e.hom ≫ projLocPairMor Z δ γ ≫ (pullbackSymmetry (Z.cov.f δ) (Z.cov.f γ)).hom) ≫
        (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom =
      projLocPairMor Z γ δ ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom at h
    rwa [Category.assoc, Category.assoc, pullbackSymmetry_comp_swap, Category.comp_id] at h

private theorem eqToHom_blMu_over {A : CommRingCat.{u}} {ι : Type w} [Finite ι]
    {L₁ L₂ : ι → Ideal A} (h : L₁ = L₂) :
    eqToHom (congrArg BlMu h) ≫ BlMu L₂ ↘ Spec A = BlMu L₁ ↘ Spec A := by
  subst h; exact Category.id_comp _

/-- Affine chart morphism `Spec C ⟶ openPair Z δ γ` obtained by composing `i : Spec C ⟶
openPair Z γ δ` with `(pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom`. -/
@[expose] noncomputable def openPairSymmOpen (Z : PreClos.{u, w} X) (γ δ : Z.cov.I₀)
    {C : CommRingCat.{u}} (i : Spec C ⟶ openPair Z γ δ) : Spec C ⟶ openPair Z δ γ :=
  i ≫ (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom

/-- `openPairSymmOpen Z γ δ i` is an open immersion whenever `i` is an open immersion. -/
instance instIsOpenImmersionOpenPairSymmOpen (Z : PreClos.{u, w} X) (γ δ : Z.cov.I₀)
    {C : CommRingCat.{u}} (i : Spec C ⟶ openPair Z γ δ) [IsOpenImmersion i] :
    IsOpenImmersion (openPairSymmOpen Z γ δ i) :=
  IsOpenImmersion.comp i (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom

/-- Equality of the extended ideals on an affine open `i : Spec C ⟶ openPair Z γ δ` after
rewriting the second projection through `openPairSymmOpen`. -/
theorem idealLoc_map_eq_on_openPair_symm (Z : PreClos.{u, w} X) (γ δ : Z.cov.I₀)
    {C : CommRingCat.{u}} (i : Spec C ⟶ openPair Z γ δ) :
    (fun k ↦ (idealLoc Z γ k).map
        (Spec.preimage (i ≫ pullback.fst (Z.cov.f γ) (Z.cov.f δ))).hom) =
      (fun k ↦ (idealLoc Z δ k).map
        (Spec.preimage (openPairSymmOpen Z γ δ i ≫
          pullback.fst (Z.cov.f δ) (Z.cov.f γ))).hom) := by
  dsimp only [openPairSymmOpen]
  rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
  exact idealLoc_map_eq_on_openPair Z γ δ i

/-- Restriction of `projLocPairSwap Z γ δ` to any affine open `i : Spec C ⟶ openPair Z γ δ`
agrees with the composite of the affine base-change isomorphisms `projLocPairOpenIso` and the
chart-ideal identification `idealLoc_map_eq_on_openPair_symm`. -/
theorem projLocPairSwap_restrict_open (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ δ : Z.cov.I₀) {C : CommRingCat.{u}} (i : Spec C ⟶ openPair Z γ δ) [IsOpenImmersion i] :
    pullback.map (projLocPairMor Z γ δ) i (projLocPairMor Z δ γ)
        (openPairSymmOpen Z γ δ i) (projLocPairSwap Z γ δ) (𝟙 (Spec C))
        (pullbackSymmetry (Z.cov.f γ) (Z.cov.f δ)).hom
        (projLocPairSwap_mor Z γ δ).symm (Category.id_comp (openPairSymmOpen Z γ δ i)).symm =
      (projLocPairOpenIso Z γ δ i ≪≫
        eqToIso (congrArg BlMu (idealLoc_map_eq_on_openPair_symm Z γ δ i)) ≪≫
        (projLocPairOpenIso Z δ γ (openPairSymmOpen Z γ δ i)).symm).hom := by
  let i' : Spec C ⟶ openPair Z δ γ := openPairSymmOpen Z γ δ i
  let L_δ : Z.indnumb → Ideal C :=
    fun k ↦ (idealLoc Z δ k).map (Spec.preimage (i' ≫ pullback.fst (Z.cov.f δ) (Z.cov.f γ))).hom
  let φ_C : pullback (projLocPairMor Z γ δ) i ⟶ BlMu L_δ :=
    (projLocPairOpenIso Z γ δ i).hom ≫
      eqToHom (congrArg BlMu (idealLoc_map_eq_on_openPair_symm Z γ δ i))
  have : IsOpenImmersion φ_C := IsOpenImmersion.of_isIso φ_C
  have hφ_C_over : φ_C ≫ BlMu L_δ ↘ Spec C = pullback.snd (projLocPairMor Z γ δ) i := by
    dsimp only [φ_C]
    rw [Category.assoc, eqToHom_blMu_over (idealLoc_map_eq_on_openPair_symm Z γ δ i),
      projLocPairOpenIso_hom_over]
  have hCars : IsCars (pullbackClos (pullback.snd (projLocPairMor Z γ δ) i)
      (locToClos C L_δ)) := by
    rw [← hφ_C_over]; exact isCars_pullback_flat_blMu L_δ φ_C
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.eq_comp_inv]
  refine blMu_hom_ext_of_comp L_δ (pullback.snd (projLocPairMor Z γ δ) i) hCars ?_ hφ_C_over
  rw [Category.assoc, projLocPairOpenIso_hom_over, pullback.lift_snd, Category.comp_id]

end OverlapSwap

/-! ### 3. Triple overlaps and the cocycle condition -/

section TripleCocycle

variable {X : Scheme.{u}}

/-- Triple overlap preimage `P_{ijk} := V_{ij} ×_{B_i} V_{ik}` inside `projLoc Z i`. -/
@[reducible, expose] noncomputable def projLocTriple (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (i j k : Z.cov.I₀) : Scheme.{u} :=
  pullback (projLocPairIncl Z i j) (projLocPairIncl Z i k)

private theorem projLocTriple_comm_X (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (i j k : Z.cov.I₀) :
    (pullback.fst (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
        projLocPairSwap Z i j ≫ projLocPairIncl Z j i ≫ projLoc Z j ↘ Spec (Z.cov.X j)) ≫
        Z.cov.f j =
      (pullback.snd (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
        projLocPairSwap Z i k ≫ projLocPairIncl Z k i ≫ projLoc Z k ↘ Spec (Z.cov.X k)) ≫
        Z.cov.f k := by
  simp only [Category.assoc, projLocPairSwap_incl_over_assoc]
  rw [← pullback.condition, projLocPair_condition_assoc,
    ← pullback.condition (f := Z.cov.f i) (g := Z.cov.f k), projLocPair_condition_assoc,
    pullback.condition_assoc]

private noncomputable def projLocTripleToOpenPair (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (i j k : Z.cov.I₀) : projLocTriple Z i j k ⟶ openPair Z j k :=
  pullback.lift
    (pullback.fst (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
      projLocPairSwap Z i j ≫ projLocPairIncl Z j i ≫ projLoc Z j ↘ Spec (Z.cov.X j))
    (pullback.snd (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
      projLocPairSwap Z i k ≫ projLocPairIncl Z k i ≫ projLoc Z k ↘ Spec (Z.cov.X k))
    (projLocTriple_comm_X Z i j k)

private noncomputable def projLocTripleToPair (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (i j k : Z.cov.I₀) : projLocTriple Z i j k ⟶ projLocPair Z j k :=
  pullback.lift (projLocTripleToOpenPair Z i j k)
    (pullback.fst (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
      projLocPairSwap Z i j ≫ projLocPairIncl Z j i)
    ((pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm)

/-- Triple overlap transition morphism `t'_{ijk} : projLocTriple Z i j k ⟶ projLocTriple Z j k i`
assembled via three nested fibre-product lifts. -/
noncomputable def projLocPairT' (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (i j k : Z.cov.I₀) : projLocTriple Z i j k ⟶ projLocTriple Z j k i :=
  pullback.lift (projLocTripleToPair Z i j k)
    (pullback.fst (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫ projLocPairSwap Z i j)
    (show projLocTripleToPair Z i j k ≫ projLocPairIncl Z j k = _ from
      (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm)

/-- Factorization `t'_{ijk} ≫ pr₂ = pr₁ ≫ t_{ij}` for the triple overlap transition morphism. -/
@[simp, reassoc]
theorem projLocPairT'_snd (Z : PreClos.{u, w} X) [Finite Z.indnumb] (i j k : Z.cov.I₀) :
    projLocPairT' Z i j k ≫ pullback.snd (projLocPairIncl Z j k) (projLocPairIncl Z j i) =
      pullback.fst (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫ projLocPairSwap Z i j :=
  pullback.lift_snd _ _ _

@[reassoc]
private theorem projLocPairT'_fst_mor_snd (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (i j k : Z.cov.I₀) :
    projLocPairT' Z i j k ≫
        pullback.fst (projLocPairIncl Z j k) (projLocPairIncl Z j i) ≫
        projLocPairMor Z j k ≫ pullback.snd (Z.cov.f j) (Z.cov.f k) =
      pullback.snd (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
        projLocPairSwap Z i k ≫ projLocPairIncl Z k i ≫ projLoc Z k ↘ Spec (Z.cov.X k) := by
  have h1 : projLocPairT' Z i j k ≫
      pullback.fst (projLocPairIncl Z j k) (projLocPairIncl Z j i) =
      projLocTripleToPair Z i j k := pullback.lift_fst _ _ _
  have h2 : projLocTripleToPair Z i j k ≫ projLocPairMor Z j k =
      projLocTripleToOpenPair Z i j k := pullback.lift_fst _ _ _
  have h3 : projLocTripleToOpenPair Z i j k ≫ pullback.snd (Z.cov.f j) (Z.cov.f k) =
      pullback.snd (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
        projLocPairSwap Z i k ≫ projLocPairIncl Z k i ≫ projLoc Z k ↘ Spec (Z.cov.X k) :=
    pullback.lift_snd _ _ _
  rw [reassoc_of% h1, reassoc_of% h2, h3]

/-- Triple cocycle identity `t'_{ijk} ≫ t'_{jki} ≫ t'_{kij} = 𝟙` on `projLocTriple Z i j k`,
proved via monomorphicity of the open inclusion into `projLoc Z i` and affine uniqueness on
`projLoc Z i`. -/
@[reassoc]
theorem projLocPairT'_cocycle (Z : PreClos.{u, w} X) [Finite Z.indnumb] (i j k : Z.cov.I₀) :
    projLocPairT' Z i j k ≫ projLocPairT' Z j k i ≫ projLocPairT' Z k i j =
      𝟙 (projLocTriple Z i j k) := by
  let m : projLocTriple Z i j k ⟶ projLoc Z i :=
    pullback.fst (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫ projLocPairIncl Z i j
  rw [← cancel_mono m, Category.id_comp]
  refine blMu_hom_ext_of_comp (idealLoc Z i) (m ≫ projLoc Z i ↘ Spec (Z.cov.X i))
    (isCars_pullback_flat_blMu (idealLoc Z i) m) ?_ rfl
  have hm_snd : m =
      pullback.snd (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫ projLocPairIncl Z i k :=
    pullback.condition
  calc
    ((projLocPairT' Z i j k ≫ projLocPairT' Z j k i ≫ projLocPairT' Z k i j) ≫ m) ≫
        projLoc Z i ↘ Spec (Z.cov.X i)
      = projLocPairT' Z i j k ≫ projLocPairT' Z j k i ≫ projLocPairT' Z k i j ≫
          pullback.snd (projLocPairIncl Z i j) (projLocPairIncl Z i k) ≫
          projLocPairIncl Z i k ≫ projLoc Z i ↘ Spec (Z.cov.X i) := by
        rw [hm_snd]; simp only [Category.assoc]
    _ = projLocPairT' Z i j k ≫ projLocPairT' Z j k i ≫
          pullback.fst (projLocPairIncl Z k i) (projLocPairIncl Z k j) ≫
          projLocPairMor Z k i ≫ pullback.snd (Z.cov.f k) (Z.cov.f i) := by
        rw [projLocPairT'_snd_assoc, projLocPairSwap_incl_over]
    _ = projLocPairT' Z i j k ≫
          pullback.snd (projLocPairIncl Z j k) (projLocPairIncl Z j i) ≫
          projLocPairSwap Z j i ≫ projLocPairIncl Z i j ≫ projLoc Z i ↘ Spec (Z.cov.X i) := by
        rw [projLocPairT'_fst_mor_snd]
    _ = m ≫ projLoc Z i ↘ Spec (Z.cov.X i) := by
        rw [projLocPairT'_snd_assoc, projLocPairSwap_comp_swap_assoc]; rfl

end TripleCocycle

/-! ### 4. Gluing datum `preBlGlob` and global blowup `BlGlob` -/

section GlobalGlue

variable {X : Scheme.{u}}

/-- Scheme gluing datum `(B_γ, V_{γδ}, f_{γδ}, t_{γδ}, t'_{ijk})` assembling the local affine
blowups `projLoc Z γ` of a presented centre `Z` on `X`. -/
@[expose] noncomputable def preBlGlob (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    Scheme.GlueData.{u} where
  J := Z.cov.I₀
  U γ := projLoc Z γ
  V p := projLocPair Z p.1 p.2
  f γ δ := projLocPairIncl Z γ δ
  f_id γ := instIsIsoProjLocPairInclSelf Z γ
  t γ δ := projLocPairSwap Z γ δ
  t_id γ := projLocPairSwap_id Z γ
  t' i j k := projLocPairT' Z i j k
  t_fac i j k := projLocPairT'_snd Z i j k
  cocycle i j k := projLocPairT'_cocycle Z i j k
  f_open γ δ := instIsOpenImmersionProjLocPairIncl Z γ δ

@[simp] theorem preBlGlob_J (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    (preBlGlob Z).J = Z.cov.I₀ := rfl

@[simp] theorem preBlGlob_U (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ : Z.cov.I₀) :
    (preBlGlob Z).U γ = projLoc Z γ := rfl

@[simp] theorem preBlGlob_V (Z : PreClos.{u, w} X) [Finite Z.indnumb] (p : Z.cov.I₀ × Z.cov.I₀) :
    (preBlGlob Z).V p = projLocPair Z p.1 p.2 := rfl

@[simp] theorem preBlGlob_f (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    (preBlGlob Z).f γ δ = projLocPairIncl Z γ δ := rfl

@[simp] theorem preBlGlob_t (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    (preBlGlob Z).t γ δ = projLocPairSwap Z γ δ := rfl

/-- Global blowup scheme `Bl_Z X` associated to a presented centre `Z` on `X`, constructed by
gluing the chart blowups `projLoc Z γ` along `projLocPairSwap Z γ δ`. -/
noncomputable abbrev BlGlob (Z : PreClos.{u, w} X) [Finite Z.indnumb] : Scheme.{u} :=
  (preBlGlob Z).glued

namespace BlGlob

/-- Canonical open immersion `ι_γ : projLoc Z γ ⟶ BlGlob Z` of the `γ`-th local blowup into the
glued global blowup. -/
@[expose] noncomputable def iota (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ : Z.cov.I₀) : projLoc Z γ ⟶ BlGlob Z :=
  (preBlGlob Z).ι γ

/-- Every chart map `BlGlob.iota Z γ` is an open immersion. -/
instance instIsOpenImmersionIota (Z : PreClos.{u, w} X) [Finite Z.indnumb]
    (γ : Z.cov.I₀) : IsOpenImmersion (iota Z γ) :=
  Scheme.GlueData.ι_isOpenImmersion (preBlGlob Z) γ

/-- Joint surjectivity of the local-blowup open immersions `BlGlob.iota Z γ`. -/
theorem iota_jointly_surjective (Z : PreClos.{u, w} X) [Finite Z.indnumb] (b : BlGlob Z) :
    ∃ (γ : Z.cov.I₀) (y : projLoc Z γ), iota Z γ y = b :=
  (preBlGlob Z).ι_jointly_surjective b

/-- Canonical open cover of `BlGlob Z` by the local chart blowups `projLoc Z γ`. -/
@[reducible, expose] noncomputable def openCover (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    (BlGlob Z).OpenCover :=
  (preBlGlob Z).openCover

/-- Gluing compatibility `t_{γδ} ≫ f_{δγ} ≫ ι_δ = f_{γδ} ≫ ι_γ` on `projLocPair Z γ δ`. -/
@[reassoc]
theorem glue_condition (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    projLocPairSwap Z γ δ ≫ projLocPairIncl Z δ γ ≫ iota Z δ =
      projLocPairIncl Z γ δ ≫ iota Z γ :=
  (preBlGlob Z).glue_condition γ δ

/-- Canonical isomorphism identifying `pullback (BlGlob.iota Z γ) (BlGlob.iota Z δ)` with the
overlap preimage `projLocPair Z γ δ`. -/
noncomputable def pullbackIotaIso (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    pullback (iota Z γ) (iota Z δ) ≅ projLocPair Z γ δ :=
  IsLimit.conePointUniqueUpToIso
    (pullback.isLimit (iota Z γ) (iota Z δ))
    ((preBlGlob Z).vPullbackConeIsLimit γ δ)

@[simp, reassoc]
theorem pullbackIotaIso_hom_incl (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    (pullbackIotaIso Z γ δ).hom ≫ projLocPairIncl Z γ δ = pullback.fst (iota Z γ) (iota Z δ) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (pullback.isLimit (iota Z γ) (iota Z δ))
    ((preBlGlob Z).vPullbackConeIsLimit γ δ) WalkingCospan.left

@[simp, reassoc]
theorem pullbackIotaIso_inv_fst (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    (pullbackIotaIso Z γ δ).inv ≫ pullback.fst (iota Z γ) (iota Z δ) = projLocPairIncl Z γ δ :=
  IsLimit.conePointUniqueUpToIso_inv_comp
    (pullback.isLimit (iota Z γ) (iota Z δ))
    ((preBlGlob Z).vPullbackConeIsLimit γ δ) WalkingCospan.left

@[simp, reassoc]
theorem pullbackIotaIso_inv_snd (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ δ : Z.cov.I₀) :
    (pullbackIotaIso Z γ δ).inv ≫ pullback.snd (iota Z γ) (iota Z δ) =
      projLocPairSwap Z γ δ ≫ projLocPairIncl Z δ γ :=
  IsLimit.conePointUniqueUpToIso_inv_comp
    (pullback.isLimit (iota Z γ) (iota Z δ))
    ((preBlGlob Z).vPullbackConeIsLimit γ δ) WalkingCospan.right

/-- Canonical projection morphism `BlGlob Z ⟶ X` glued from `projLocToX Z γ : projLoc Z γ ⟶ X`. -/
@[expose] noncomputable def toBase (Z : PreClos.{u, w} X) [Finite Z.indnumb] : BlGlob Z ⟶ X :=
  (openCover Z).glueMorphisms (projLocToX Z) fun γ' δ' ↦ by
    let γ : Z.cov.I₀ := γ'; let δ : Z.cov.I₀ := δ'
    change pullback.fst (iota Z γ) (iota Z δ) ≫ projLocToX Z γ =
      pullback.snd (iota Z γ) (iota Z δ) ≫ projLocToX Z δ
    rw [← cancel_epi (pullbackIotaIso Z γ δ).inv, pullbackIotaIso_inv_fst_assoc,
      pullbackIotaIso_inv_snd_assoc]
    dsimp only [projLocToX]
    rw [← projLocPair_condition_assoc, projLocPairSwap_incl_over_assoc, pullback.condition]

/-- Restricting `BlGlob.toBase Z` to `projLoc Z γ` yields `projLocToX Z γ`. -/
@[reassoc]
theorem iota_toBase (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ : Z.cov.I₀) :
    iota Z γ ≫ toBase Z = (projLoc Z γ ↘ Spec (Z.cov.X γ)) ≫ Z.cov.f γ :=
  (openCover Z).ι_glueMorphisms _ _ γ

end BlGlob

/-- Canonical `X`-scheme structure on the global blowup `BlGlob Z`. -/
noncomputable instance instOverBlGlobX (Z : PreClos.{u, w} X) [Finite Z.indnumb] :
    (BlGlob Z).Over X :=
  ⟨BlGlob.toBase Z⟩

namespace BlGlob

/-- Compatibility of `BlGlob.iota Z γ` with the structure morphism `BlGlob Z ↘ X`. -/
@[simp, reassoc]
theorem iota_over (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ : Z.cov.I₀) :
    iota Z γ ≫ BlGlob Z ↘ X = (projLoc Z γ ↘ Spec (Z.cov.X γ)) ≫ Z.cov.f γ :=
  iota_toBase Z γ

/-- Set-theoretic range of `BlGlob.iota Z γ`: the open subscheme `projLoc Z γ` inside `BlGlob Z`
is the exact preimage under `BlGlob Z ↘ X` of the chart open `Set.range (Z.cov.f γ)`. -/
theorem range_iota_eq_preimage (Z : PreClos.{u, w} X) [Finite Z.indnumb] (γ : Z.cov.I₀) :
    Set.range (iota Z γ) = (BlGlob Z ↘ X) ⁻¹' Set.range (Z.cov.f γ) := by
  ext b
  constructor
  · rintro ⟨y, rfl⟩
    change (iota Z γ ≫ BlGlob Z ↘ X) y ∈ Set.range (Z.cov.f γ)
    rw [iota_over Z γ, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · intro hb
    obtain ⟨δ, y, rfl⟩ := iota_jointly_surjective Z b
    have hy_chart : (projLoc Z δ ↘ Spec (Z.cov.X δ)) y ∈
        Set.range (pullback.fst (Z.cov.f δ) (Z.cov.f γ)) := by
      rw [IsOpenImmersion.range_pullbackFst]
      change Z.cov.f δ ((projLoc Z δ ↘ Spec (Z.cov.X δ)) y) ∈ Set.range (Z.cov.f γ)
      rw [← Scheme.Hom.comp_apply, ← iota_over Z δ, Scheme.Hom.comp_apply]
      exact hb
    have hy_pair : y ∈ Set.range (projLocPairIncl Z δ γ) := by
      dsimp only [projLocPairIncl]; rw [IsOpenImmersion.range_pullbackSnd]; exact hy_chart
    obtain ⟨z, rfl⟩ := hy_pair
    refine ⟨(projLocPairSwap Z δ γ ≫ projLocPairIncl Z γ δ) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, glue_condition Z δ γ, Scheme.Hom.comp_apply]

end BlGlob

end GlobalGlue

end Papers.arxiv_2609_28489
