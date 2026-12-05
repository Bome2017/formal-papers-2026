module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingsong Wang, Jiaxing He, Bingzhe Hou,
   Tieru Wu, Yang Cao, Cailing Yao, "G-LoG Bi-filtration for Medical Image Classification",
   arXiv:2602.18329 (v1), https://arxiv.org/abs/2602.18329v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.SublevelStability
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Preliminaries on Multi-Parameter Persistence Modules and Sublevel Stability

This module formalizes the foundational definitions and stability theorem of Section 2 of
Qingsong Wang, Jiaxing He, Bingzhe Hou, Tieru Wu, Yang Cao, and Cailing Yao,
*G-LoG Bi-filtration for Medical Image Classification* (`arXiv:2602.18329v1`) under standard Lean
axioms:

1. **Multi-parameter sublevel set filtrations and persistent homology**:
   coordinatewise partial order on `Fin m → ℝ`, sublevel set inclusions
   `{x : X | γ x ≤ s} ⊆ {x : X | γ x ≤ t}` assembled into `TauCeti.sublevelFunctor γ`, and the
   multi-parameter sublevel persistent singular homology module `sublevelPersistenceModule R k γ`
   satisfying the persistence module identity and composition axioms.
2. **Persistence morphisms, isomorphisms, direct sums, shifts, and interleavings**:
   naturality squares for persistence morphisms, componentwise characterization of mutual inverse
   persistence morphisms and persistence isomorphisms, objectwise direct sum persistence diagrams
   `directSumDiagram M M'` and their binary biproduct universal property, shift persistence
   modules `Preorder.shiftFunctor ε ⋙ M` and canonical shift morphisms `shiftPersistenceHom M hε`,
   characterization of diagonal `ε`-interleavings, and equality of
   `CategoryTheory.diagInterleavingDist` with the infimum over strictly positive `ε > 0`.
3. **Supremum norm `‖γ‖_∞` and multi-parameter sublevel interleaving stability**:
   the totalized supremum norm `filterSupNorm γ = ⨆ x : X, ⨆ i : Fin m, |γ x i|` (taking value `0`
   when `X` is empty), its norm and order properties, explicit diagonal interleavings between
   sublevel persistent homology modules of bounded-difference filter functions, and the stability
   inequality
   `diagInterleavingDist (sublevelPersistenceModule R k γ₁) (sublevelPersistenceModule R k γ₂) ≤
     ENNReal.ofReal (filterSupNorm (γ₁ - γ₂))`.

## Main declarations

- `Papers.arxiv_2602_18329.sublevelPersistenceModule`,
  `Papers.arxiv_2602_18329.sublevelPersistenceModule_obj`,
  `Papers.arxiv_2602_18329.sublevelPersistenceModule_map`,
  `Papers.arxiv_2602_18329.persistence_map_refl`,
  `Papers.arxiv_2602_18329.persistence_map_trans`: multi-parameter sublevel persistent singular
  homology module and transition map functoriality.
- `Papers.arxiv_2602_18329.persistence_hom_naturality`,
  `Papers.arxiv_2602_18329.persistence_comp_eq_id_iff`,
  `Papers.arxiv_2602_18329.persistenceIsoOfInversePair`,
  `Papers.arxiv_2602_18329.nonempty_persistence_iso_iff`: persistence morphisms and
  componentwise characterization of persistence isomorphisms.
- `Papers.arxiv_2602_18329.directSumDiagram`,
  `Papers.arxiv_2602_18329.directSumDiagramIso`,
  `Papers.arxiv_2602_18329.directSumDiagramBiprodCone`,
  `Papers.arxiv_2602_18329.isBilimit_directSumDiagramBiprodCone`: direct sum of persistence
  modules and its binary biproduct bilimit structure.
- `Papers.arxiv_2602_18329.shiftPersistenceHom`,
  `Papers.arxiv_2602_18329.shiftPersistenceHom_naturality`,
  `Papers.arxiv_2602_18329.shiftPersistenceHom_add`,
  `Papers.arxiv_2602_18329.interleaving_φNatTrans_comp_whiskerLeft_ψNatTrans_app`,
  `Papers.arxiv_2602_18329.interleaving_ψNatTrans_comp_whiskerLeft_φNatTrans_app`,
  `Papers.arxiv_2602_18329.nonempty_diagInterleaving_iff`,
  `Papers.arxiv_2602_18329.diagInterleavingDist_eq_sInf_pos`: shift persistence morphisms,
  bundled natural-transformation characterization of diagonal `ε`-interleavings, and strict
  positivity equivalence for `d_I`.
- `Papers.arxiv_2602_18329.filterSupNorm`,
  `Papers.arxiv_2602_18329.filterSupNorm_of_isEmpty`,
  `Papers.arxiv_2602_18329.filterSupNorm_nonneg`,
  `Papers.arxiv_2602_18329.abs_apply_le_filterSupNorm`,
  `Papers.arxiv_2602_18329.abs_sub_le_filterSupNorm_sub`,
  `Papers.arxiv_2602_18329.filterSupNorm_le`,
  `Papers.arxiv_2602_18329.filterSupNorm_sub_le`: totalized `L^∞` supremum norm on
  `X → Fin m → ℝ`.
- `Papers.arxiv_2602_18329.sublevelPersistenceModuleInterleaving`,
  `Papers.arxiv_2602_18329.sublevelPersistenceModuleInterleavingOfBounded`,
  `Papers.arxiv_2602_18329.diagInterleavingDist_sublevelFunctor_le_filterSupNorm`,
  `Papers.arxiv_2602_18329.diagInterleavingDist_sublevelPersistenceModule_le_filterSupNorm`,
  `Papers.arxiv_2602_18329.diagInterleavingDist_sublevelPersistenceModule_le_of_bound`:
  multi-parameter sublevel interleaving stability under `‖γ₁ - γ₂‖_∞`.

## Source correspondence

* Source file: `G-LoG_ams_arxiv.tex` (Section 2, lines 208–267):
  - Lines 212–216 (coordinatewise order $\boldsymbol{s} \le_m \boldsymbol{t}$, sublevel set
    filtration $X^{\vec{\gamma}}_{\boldsymbol{s}}$, and homology modules
    $M_{\boldsymbol{s}} = H_*(X_{\boldsymbol{s}}; \mathbb{F})$):
    `sublevelFunctor_map_refl`, `sublevelFunctor_map_trans`,
    `sublevelPersistenceModule`, `sublevelPersistenceModule_def`,
    `sublevelPersistenceModule_obj`, `sublevelPersistenceModule_map`.
  - Definition 2.1 (lines 217–220, persistence module $(M, \pi)$ and transition map axioms
    $\pi_{\boldsymbol{s}, \boldsymbol{u}} = \pi_{\boldsymbol{t}, \boldsymbol{u}} \circ
    \pi_{\boldsymbol{s}, \boldsymbol{t}}$ and $\pi_{\boldsymbol{s}, \boldsymbol{s}} = \mathrm{id}$):
    `persistence_map_refl`, `persistence_map_trans`, `sublevelPersistenceModule_map_refl`,
    `sublevelPersistenceModule_map_trans`.
  - Definition 2.2 and line 232 (lines 221–232, persistence morphism commutative square and
    persistence isomorphism via mutual inverse morphisms $h_1, h_2$):
    `persistence_hom_naturality`, `persistence_comp_eq_id_iff`, `persistenceIsoOfInversePair`,
    `persistenceIsoOfInversePair_hom`, `persistenceIsoOfInversePair_inv`,
    `nonempty_persistence_iso_iff`.
  - Definition 2.3 (lines 234–236, direct sum $(N, \theta)$ with
    $N_{\boldsymbol{t}} = M_{\boldsymbol{t}} \oplus M'_{\boldsymbol{t}}$ and
    $\theta_{\boldsymbol{s}, \boldsymbol{t}} = \pi_{\boldsymbol{s}, \boldsymbol{t}} \oplus
    \pi'_{\boldsymbol{s}, \boldsymbol{t}}$):
    `directSumDiagram`, `directSumDiagram_def`, `directSumDiagram_obj`, `directSumDiagram_map`,
    `directSumDiagramIso`, `directSumDiagramIso_hom_app`, `directSumDiagramIso_inv_app`,
    `directSumDiagramBiprodCone`, `isBilimit_directSumDiagramBiprodCone`.
  - Lines 238–240 ($\boldsymbol{\epsilon}$-shift persistence module $M[\boldsymbol{\epsilon}]$,
    shift morphism $\Phi^{\boldsymbol{\epsilon}}_{\boldsymbol{t}} =
    \pi_{\boldsymbol{t}, \boldsymbol{t}+\boldsymbol{\epsilon}}$, and shifted homomorphism
    $h(\boldsymbol{\epsilon})$):
    `shiftPersistenceHom`, `shiftPersistenceHom_def`, `shiftPersistenceHom_app`,
    `shiftPersistenceHom_zero`, `shiftPersistenceHom_naturality`, `shiftPersistenceHom_add`.
  - Definition 2.4 (lines 242–249, $\boldsymbol{\epsilon}$-interleaving and interleaving distance
    $d_I(\mathbb{M}, \mathbb{M}') = \inf \{\epsilon > 0 \mid \dots\}$):
    `interleaving_φNatTrans_comp_whiskerLeft_ψNatTrans_app`,
    `interleaving_ψNatTrans_comp_whiskerLeft_φNatTrans_app`,
    `nonempty_interleaving_iff`, `nonempty_diagInterleaving_iff`,
    `diagInterleavingDist_eq_sInf_pos`.
  - Lines 251–266 and Theorem 2.5 (`\label{stable_di}`, supremum norm $\|\vec{\gamma}\|_\infty$
    and stability inequality
    $d_I(\mathbb{M}(\vec{\gamma}_1), \mathbb{M}(\vec{\gamma}_2)) \le
    \|\vec{\gamma}_1 - \vec{\gamma}_2\|_\infty$):
    `filterSupNorm`, `filterSupNorm_def`, `filterSupNorm_of_isEmpty`, `filterSupNorm_zero`,
    `filterSupNorm_nonneg`, `filterSupNorm_neg`, `filterSupNorm_sub_comm`,
    `filterSupNorm_le`, `filterSupNorm_sub_le`, `abs_apply_le_filterSupNorm`,
    `abs_sub_le_filterSupNorm_sub`, `filterSupNorm_add_le`,
    `sublevelPersistenceModuleInterleaving`,
    `sublevelPersistenceModuleInterleavingOfBounded`,
    `diagInterleavingDist_sublevelFunctor_le_filterSupNorm`,
    `diagInterleavingDist_sublevelPersistenceModule_le_filterSupNorm`,
    `diagInterleavingDist_sublevelPersistenceModule_le_of_bound`.

## Formalization Notes

None.
-/

public section

open scoped NNReal ENNReal
open CategoryTheory PaperLib.CategoryTheory

universe w v u

namespace Papers.arxiv_2602_18329

/-! ### Multi-parameter sublevel set filtrations and persistent singular homology -/

section SublevelFiltration

variable {X : Type w} [TopologicalSpace X] {m : ℕ}

attribute [local instance 10] CategoryTheory.pi

/-- Identity transition law for the multi-parameter sublevel filtration functor
`TauCeti.sublevelFunctor γ` at threshold `s : Fin m → ℝ`. -/
theorem sublevelFunctor_map_refl (γ : X → Fin m → ℝ) (s : Fin m → ℝ) :
    (TauCeti.sublevelFunctor γ).map (homOfLE (le_refl s)) =
      𝟙 ((TauCeti.sublevelFunctor γ).obj s) :=
  (TauCeti.sublevelFunctor γ).map_id s

/-- Composition transition law for the multi-parameter sublevel filtration functor
`TauCeti.sublevelFunctor γ` across comparable thresholds `s ≤ t ≤ w` in `Fin m → ℝ`. -/
theorem sublevelFunctor_map_trans (γ : X → Fin m → ℝ) {s t p : Fin m → ℝ}
    (hst : s ≤ t) (htp : t ≤ p) :
    (TauCeti.sublevelFunctor γ).map (homOfLE hst) ≫
      (TauCeti.sublevelFunctor γ).map (homOfLE htp) =
      (TauCeti.sublevelFunctor γ).map (homOfLE (hst.trans htp)) :=
  ((TauCeti.sublevelFunctor γ).map_comp (homOfLE hst) (homOfLE htp)).symm

/-- Multi-parameter sublevel persistent singular homology module `s ↦ H_k({x : X | γ x ≤ s}; R)`
associated with a filter function `γ : X → Fin m → ℝ`, homological degree `k : ℕ`, and coefficient
ring `R`. -/
@[expose] noncomputable def sublevelPersistenceModule (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ)
    (γ : X → Fin m → ℝ) : Preorder.Diagram (Fin m → ℝ) (ModuleCat.{u} R) :=
  PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor γ
    (ModuleCat.{u} R) (ModuleCat.of R R) k

/-- Definitional unfolding of `sublevelPersistenceModule`. -/
lemma sublevelPersistenceModule_def (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ) (γ : X → Fin m → ℝ) :
    sublevelPersistenceModule R k γ =
      PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor γ
        (ModuleCat.{u} R) (ModuleCat.of R R) k := by
  rfl

/-- Object evaluation of `sublevelPersistenceModule R k γ` at threshold `s : Fin m → ℝ`. -/
@[simp]
lemma sublevelPersistenceModule_obj (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ)
    (γ : X → Fin m → ℝ) (s : Fin m → ℝ) :
    (sublevelPersistenceModule R k γ).obj s =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj (TopCat.of {x : X | γ x ≤ s}) := by
  rfl

/-- Transition homomorphism of `sublevelPersistenceModule R k γ` induced by `h : s ⟶ t`. -/
@[simp]
lemma sublevelPersistenceModule_map (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ)
    (γ : X → Fin m → ℝ) {s t : Fin m → ℝ} (h : s ⟶ t) :
    (sublevelPersistenceModule R k γ).map h =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).map ((TauCeti.sublevelPair γ (leOfHom h)).map) := by
  rfl

/-- Identity transition axiom `π_{s, s} = 𝟙 (M.obj s)` for any persistence module
`M : Preorder.Diagram P C`. -/
theorem persistence_map_refl {P : Type*} [Preorder P] {C : Type*} [Category* C]
    (M : Preorder.Diagram P C) (s : P) :
    M.map (homOfLE (le_refl s)) = 𝟙 (M.obj s) :=
  M.map_id s

/-- Transitive composition axiom `π_{s, t} ≫ π_{t, p} = π_{s, p}` for any persistence module
`M : Preorder.Diagram P C` and `s ≤ t ≤ p`. -/
theorem persistence_map_trans {P : Type*} [Preorder P] {C : Type*} [Category* C]
    (M : Preorder.Diagram P C) {s t p : P} (hst : s ≤ t) (htp : t ≤ p) :
    M.map (homOfLE hst) ≫ M.map (homOfLE htp) = M.map (homOfLE (hst.trans htp)) :=
  (M.map_comp (homOfLE hst) (homOfLE htp)).symm

/-- Identity transition map `π_{s, s} = 𝟙 _` for `sublevelPersistenceModule R k γ`. -/
theorem sublevelPersistenceModule_map_refl (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ)
    (γ : X → Fin m → ℝ) (s : Fin m → ℝ) :
    (sublevelPersistenceModule R k γ).map (homOfLE (le_refl s)) =
      𝟙 ((sublevelPersistenceModule R k γ).obj s) :=
  (sublevelPersistenceModule R k γ).map_id s

/-- Transition composition law `π_{s, t} ≫ π_{t, p} = π_{s, p}` for
`sublevelPersistenceModule R k γ` across `s ≤ t ≤ p`. -/
theorem sublevelPersistenceModule_map_trans (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ)
    (γ : X → Fin m → ℝ) {s t p : Fin m → ℝ} (hst : s ≤ t) (htp : t ≤ p) :
    (sublevelPersistenceModule R k γ).map (homOfLE hst) ≫
      (sublevelPersistenceModule R k γ).map (homOfLE htp) =
      (sublevelPersistenceModule R k γ).map (homOfLE (hst.trans htp)) :=
  ((sublevelPersistenceModule R k γ).map_comp (homOfLE hst) (homOfLE htp)).symm

end SublevelFiltration

/-! ### Persistence morphisms, isomorphisms, direct sums, shifts, and interleavings -/

section PersistenceMorphismsAndDirectSum

variable {P : Type*} [Preorder P] {C : Type*} [Category* C]

/-- Commutative square `π_{s, t} ≫ h_t = h_s ≫ π'_{s, t}` for a persistence morphism
`h : M ⟶ M'` and any comparable indices `s ≤ t`. -/
@[reassoc]
theorem persistence_hom_naturality {M M' : Preorder.Diagram P C} (h : M ⟶ M')
    {s t : P} (hst : s ≤ t) :
    M.map (homOfLE hst) ≫ h.app t = h.app s ≫ M'.map (homOfLE hst) :=
  h.naturality (homOfLE hst)

/-- Two persistence morphisms `h₁ : M ⟶ M'` and `h₂ : M' ⟶ M` satisfy `h₁ ≫ h₂ = 𝟙 M` and
`h₂ ≫ h₁ = 𝟙 M'` if and only if their components `h₁.app t` and `h₂.app t` are mutual inverses at
every index `t : P`. -/
theorem persistence_comp_eq_id_iff {M M' : Preorder.Diagram P C}
    (h₁ : M ⟶ M') (h₂ : M' ⟶ M) :
    (h₁ ≫ h₂ = 𝟙 M ∧ h₂ ≫ h₁ = 𝟙 M') ↔
      (∀ t : P, h₁.app t ≫ h₂.app t = 𝟙 (M.obj t)) ∧
        (∀ t : P, h₂.app t ≫ h₁.app t = 𝟙 (M'.obj t)) := by
  refine ⟨fun ⟨h₁₂, h₂₁⟩ ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩, fun ⟨h₁₂, h₂₁⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa only [NatTrans.comp_app, NatTrans.id_app] using congrArg (fun η ↦ η.app t) h₁₂
  · simpa only [NatTrans.comp_app, NatTrans.id_app] using congrArg (fun η ↦ η.app t) h₂₁
  · ext t; exact h₁₂ t
  · ext t; exact h₂₁ t

/-- Persistence isomorphism `M ≅ M'` constructed from a pair of persistence morphisms
`h₁ : M ⟶ M'` and `h₂ : M' ⟶ M` whose components are mutual inverses at every index `t : P`. -/
def persistenceIsoOfInversePair {M M' : Preorder.Diagram P C}
    (h₁ : M ⟶ M') (h₂ : M' ⟶ M)
    (h₁₂ : ∀ t : P, h₁.app t ≫ h₂.app t = 𝟙 (M.obj t))
    (h₂₁ : ∀ t : P, h₂.app t ≫ h₁.app t = 𝟙 (M'.obj t)) : M ≅ M' where
  hom := h₁
  inv := h₂
  hom_inv_id := by ext t; exact h₁₂ t
  inv_hom_id := by ext t; exact h₂₁ t

/-- Forward morphism of `persistenceIsoOfInversePair`. -/
@[simp, grind =]
lemma persistenceIsoOfInversePair_hom {M M' : Preorder.Diagram P C}
    (h₁ : M ⟶ M') (h₂ : M' ⟶ M)
    (h₁₂ : ∀ t : P, h₁.app t ≫ h₂.app t = 𝟙 (M.obj t))
    (h₂₁ : ∀ t : P, h₂.app t ≫ h₁.app t = 𝟙 (M'.obj t)) :
    (persistenceIsoOfInversePair h₁ h₂ h₁₂ h₂₁).hom = h₁ := by
  rfl

/-- Inverse morphism of `persistenceIsoOfInversePair`. -/
@[simp, grind =]
lemma persistenceIsoOfInversePair_inv {M M' : Preorder.Diagram P C}
    (h₁ : M ⟶ M') (h₂ : M' ⟶ M)
    (h₁₂ : ∀ t : P, h₁.app t ≫ h₂.app t = 𝟙 (M.obj t))
    (h₂₁ : ∀ t : P, h₂.app t ≫ h₁.app t = 𝟙 (M'.obj t)) :
    (persistenceIsoOfInversePair h₁ h₂ h₁₂ h₂₁).inv = h₂ := by
  rfl

/-- Two persistence modules `M` and `M'` are isomorphic (`Nonempty (M ≅ M')`) if and only if there
exist persistence morphisms `h₁ : M ⟶ M'` and `h₂ : M' ⟶ M` that are componentwise mutual inverses
at every `t : P`. -/
theorem nonempty_persistence_iso_iff (M M' : Preorder.Diagram P C) :
    Nonempty (M ≅ M') ↔
      ∃ (h₁ : M ⟶ M') (h₂ : M' ⟶ M),
        (∀ t : P, h₁.app t ≫ h₂.app t = 𝟙 (M.obj t)) ∧
          (∀ t : P, h₂.app t ≫ h₁.app t = 𝟙 (M'.obj t)) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.hom, e.inv, e.hom_inv_id_app, e.inv_hom_id_app⟩, ?_⟩
  rintro ⟨h₁, h₂, h₁₂, h₂₁⟩
  exact ⟨persistenceIsoOfInversePair h₁ h₂ h₁₂ h₂₁⟩

section DirectSum

variable [Preadditive C] [Limits.HasBinaryBiproducts C]

/-- Direct sum of two persistence modules `M M' : Preorder.Diagram P C`, whose underlying object
at `t : P` is `M.obj t ⊞ M'.obj t` and whose transition morphism for `f : s ⟶ t` is
`Limits.biprod.map (M.map f) (M'.map f)`. -/
@[expose] noncomputable def directSumDiagram (M M' : Preorder.Diagram P C) :
    Preorder.Diagram P C where
  obj t := M.obj t ⊞ M'.obj t
  map f := Limits.biprod.map (M.map f) (M'.map f)
  map_id t := by
    ext <;> simp
  map_comp f g := by
    ext <;> simp

/-- Definitional unfolding of `directSumDiagram`. -/
lemma directSumDiagram_def (M M' : Preorder.Diagram P C) :
    directSumDiagram M M' =
      { obj := fun t ↦ M.obj t ⊞ M'.obj t
        map := fun f ↦ Limits.biprod.map (M.map f) (M'.map f)
        map_id := fun t ↦ by ext <;> simp
        map_comp := fun f g ↦ by ext <;> simp } := by
  rfl

/-- Object evaluation of `directSumDiagram M M'` at `t : P`. -/
@[simp, grind =]
lemma directSumDiagram_obj (M M' : Preorder.Diagram P C) (t : P) :
    (directSumDiagram M M').obj t = (M.obj t ⊞ M'.obj t) := by
  rfl

/-- Transition morphism of `directSumDiagram M M'` on `f : s ⟶ t`. -/
@[simp]
lemma directSumDiagram_map (M M' : Preorder.Diagram P C) {s t : P} (f : s ⟶ t) :
    (directSumDiagram M M').map f = Limits.biprod.map (M.map f) (M'.map f) := by
  rfl

/-- Persistence isomorphism between direct sum persistence modules induced by componentwise
persistence isomorphisms `e₁ : M₁ ≅ M₂` and `e₂ : N₁ ≅ N₂`. -/
noncomputable def directSumDiagramIso {M₁ M₂ N₁ N₂ : Preorder.Diagram P C}
    (e₁ : M₁ ≅ M₂) (e₂ : N₁ ≅ N₂) :
    directSumDiagram M₁ N₁ ≅ directSumDiagram M₂ N₂ :=
  NatIso.ofComponents (fun t ↦ Limits.biprod.mapIso (e₁.app t) (e₂.app t)) fun {s t} f ↦ by
    change Limits.biprod.map (M₁.map f) (N₁.map f) ≫
        Limits.biprod.map (e₁.hom.app t) (e₂.hom.app t) =
      Limits.biprod.map (e₁.hom.app s) (e₂.hom.app s) ≫
        Limits.biprod.map (M₂.map f) (N₂.map f)
    ext <;> simp

/-- Forward component at `t : P` of `directSumDiagramIso e₁ e₂`. -/
@[simp, grind =]
lemma directSumDiagramIso_hom_app {M₁ M₂ N₁ N₂ : Preorder.Diagram P C}
    (e₁ : M₁ ≅ M₂) (e₂ : N₁ ≅ N₂) (t : P) :
    (directSumDiagramIso e₁ e₂).hom.app t =
      Limits.biprod.map (e₁.hom.app t) (e₂.hom.app t) := by
  rfl

/-- Inverse component at `t : P` of `directSumDiagramIso e₁ e₂`. -/
@[simp, grind =]
lemma directSumDiagramIso_inv_app {M₁ M₂ N₁ N₂ : Preorder.Diagram P C}
    (e₁ : M₁ ≅ M₂) (e₂ : N₁ ≅ N₂) (t : P) :
    (directSumDiagramIso e₁ e₂).inv.app t =
      Limits.biprod.map (e₁.inv.app t) (e₂.inv.app t) := by
  rfl

/-- Canonical binary bicone exhibiting `directSumDiagram M M'` as the binary biproduct of `M` and
`M'` in `Preorder.Diagram P C`. -/
noncomputable def directSumDiagramBiprodCone (M M' : Preorder.Diagram P C) :
    Limits.BinaryBicone M M' where
  pt := directSumDiagram M M'
  fst :=
    { app := fun _ ↦ Limits.biprod.fst
      naturality := fun {_ _} f ↦ Limits.biprod.map_fst (M.map f) (M'.map f) }
  snd :=
    { app := fun _ ↦ Limits.biprod.snd
      naturality := fun {_ _} f ↦ Limits.biprod.map_snd (M.map f) (M'.map f) }
  inl :=
    { app := fun _ ↦ Limits.biprod.inl
      naturality := fun {_ _} f ↦ (Limits.biprod.inl_map (M.map f) (M'.map f)).symm }
  inr :=
    { app := fun _ ↦ Limits.biprod.inr
      naturality := fun {_ _} f ↦ (Limits.biprod.inr_map (M.map f) (M'.map f)).symm }
  inl_fst := by ext t; exact Limits.biprod.inl_fst
  inl_snd := by ext t; exact Limits.biprod.inl_snd
  inr_fst := by ext t; exact Limits.biprod.inr_fst
  inr_snd := by ext t; exact Limits.biprod.inr_snd

/-- The binary bicone `directSumDiagramBiprodCone M M'` is a bilimit in `Preorder.Diagram P C`. -/
noncomputable def isBilimit_directSumDiagramBiprodCone (M M' : Preorder.Diagram P C) :
    (directSumDiagramBiprodCone M M').IsBilimit :=
  Limits.isBinaryBilimitOfTotal (directSumDiagramBiprodCone M M')
    (by ext t; exact Limits.biprod.total)

end DirectSum

end PersistenceMorphismsAndDirectSum

/-! ### Shift persistence morphisms and characterization of vector/diagonal interleavings -/

section ShiftsAndInterleavings

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C]

/-- Canonical `ε`-shift morphism `Φ^ε : M ⟶ Preorder.shiftFunctor ε ⋙ M` of a persistence module
`M : Preorder.Diagram P C` for `0 ≤ ε`, defined componentwise by the internal transition morphism
`Φ^ε_t = M.map (homOfLE (le_add_of_nonneg_right hε)) : M.obj t ⟶ M.obj (t + ε)`. -/
def shiftPersistenceHom (M : Preorder.Diagram P C) {ε : P} (hε : 0 ≤ ε) :
    M ⟶ Preorder.shiftFunctor ε ⋙ M where
  app t := M.map (homOfLE (le_add_of_nonneg_right hε : t ≤ t + ε))
  naturality {_ _} f := by
    change M.map f ≫ M.map (homOfLE (le_add_of_nonneg_right hε)) =
      M.map (homOfLE (le_add_of_nonneg_right hε)) ≫
        M.map (homOfLE (add_le_add_left f.le ε))
    rw [← M.map_comp, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

/-- Definitional unfolding of `shiftPersistenceHom`. -/
lemma shiftPersistenceHom_def (M : Preorder.Diagram P C) {ε : P} (hε : 0 ≤ ε) :
    shiftPersistenceHom M hε =
      { app := fun t ↦ M.map (homOfLE (le_add_of_nonneg_right hε : t ≤ t + ε))
        naturality := fun {_ _} f ↦ by
          change M.map f ≫ M.map (homOfLE (le_add_of_nonneg_right hε)) =
            M.map (homOfLE (le_add_of_nonneg_right hε)) ≫
              M.map (homOfLE (add_le_add_left f.le ε))
          rw [← M.map_comp, ← M.map_comp]
          exact congrArg M.map (Subsingleton.elim _ _) } := by
  rfl

/-- Component at `t : P` of `shiftPersistenceHom M hε`. -/
@[simp, grind =]
lemma shiftPersistenceHom_app (M : Preorder.Diagram P C) {ε : P} (hε : 0 ≤ ε) (t : P) :
    (shiftPersistenceHom M hε).app t =
      M.map (homOfLE (le_add_of_nonneg_right hε : t ≤ t + ε)) := by
  rfl

/-- At shift `0`, `shiftPersistenceHom M (le_refl 0)` evaluates at `t` to
`M.map (homOfLE (add_zero t).symm.le)`. -/
lemma shiftPersistenceHom_zero (M : Preorder.Diagram P C) (t : P) :
    (shiftPersistenceHom M (le_refl (0 : P))).app t =
      M.map (homOfLE (add_zero t).symm.le) := by
  rfl

/-- Naturality of the shift morphism `Φ^ε` with respect to any persistence morphism `h : M ⟶ M'`
and its shifted morphism `h(ε) = Functor.whiskerLeft (Preorder.shiftFunctor ε) h`:
`Φ^ε_M ≫ h(ε) = h ≫ Φ^ε_{M'}`. -/
@[reassoc (attr := simp)]
theorem shiftPersistenceHom_naturality {M M' : Preorder.Diagram P C} (h : M ⟶ M')
    {ε : P} (hε : 0 ≤ ε) :
    shiftPersistenceHom M hε ≫ Functor.whiskerLeft (Preorder.shiftFunctor ε) h =
      h ≫ shiftPersistenceHom M' hε := by
  ext t
  change M.map (homOfLE (le_add_of_nonneg_right hε)) ≫ h.app (t + ε) =
    h.app t ≫ M'.map (homOfLE (le_add_of_nonneg_right hε))
  exact h.naturality (homOfLE (le_add_of_nonneg_right hε))

/-- Two-step shift composition law at index `t : P`: composing `Φ^{ε₁}_t` with `Φ^{ε₂}_{t + ε₁}`
equals the transition map from `t` to `t + ε₁ + ε₂`. -/
theorem shiftPersistenceHom_add (M : Preorder.Diagram P C) {ε₁ ε₂ : P}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (t : P) :
    (shiftPersistenceHom M hε₁ ≫
      Functor.whiskerLeft (Preorder.shiftFunctor ε₁) (shiftPersistenceHom M hε₂)).app t =
      M.map (homOfLE ((le_add_of_nonneg_right hε₁).trans (le_add_of_nonneg_right hε₂))) := by
  change M.map (homOfLE (le_add_of_nonneg_right hε₁)) ≫
      M.map (homOfLE (le_add_of_nonneg_right hε₂)) =
    M.map (homOfLE ((le_add_of_nonneg_right hε₁).trans (le_add_of_nonneg_right hε₂)))
  rw [← M.map_comp, homOfLE_comp]

/-- Left interleaving triangle identity in terms of bundled persistence morphisms: for any
`I : Interleaving M M' hv`, the composite `h₁ ≫ h₂(v)` of `h₁ = I.φNatTrans` and
`h₂ = I.ψNatTrans` agrees at every index `p : P` with the two-step shift morphism `Φ^{2v}_M`. -/
theorem interleaving_φNatTrans_comp_whiskerLeft_ψNatTrans_app
    {M M' : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving M M' hv) (p : P) :
    (I.φNatTrans ≫ Functor.whiskerLeft (Preorder.shiftFunctor v) I.ψNatTrans).app p =
      (shiftPersistenceHom M hv ≫
        Functor.whiskerLeft (Preorder.shiftFunctor v) (shiftPersistenceHom M hv)).app p := by
  change I.φ p ≫ I.ψ (p + v) =
    M.map (homOfLE (le_add_of_nonneg_right hv)) ≫
      M.map (homOfLE (le_add_of_nonneg_right hv))
  rw [I.φ_ψ p, ← M.map_comp, homOfLE_comp]

/-- Right interleaving triangle identity in terms of bundled persistence morphisms: for any
`I : Interleaving M M' hv`, the composite `h₂ ≫ h₁(v)` of `h₂ = I.ψNatTrans` and
`h₁ = I.φNatTrans` agrees at every index `p : P` with the two-step shift morphism `Φ^{2v}_{M'}`. -/
theorem interleaving_ψNatTrans_comp_whiskerLeft_φNatTrans_app
    {M M' : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving M M' hv) (p : P) :
    (I.ψNatTrans ≫ Functor.whiskerLeft (Preorder.shiftFunctor v) I.φNatTrans).app p =
      (shiftPersistenceHom M' hv ≫
        Functor.whiskerLeft (Preorder.shiftFunctor v) (shiftPersistenceHom M' hv)).app p := by
  change I.ψ p ≫ I.φ (p + v) =
    M'.map (homOfLE (le_add_of_nonneg_right hv)) ≫
      M'.map (homOfLE (le_add_of_nonneg_right hv))
  rw [I.ψ_φ p, ← M'.map_comp, homOfLE_comp]

/-- Equivalence between `Nonempty (Interleaving M M' hv)` and the existence of persistence
morphisms `h₁ : M ⟶ Preorder.shiftFunctor v ⋙ M'` and `h₂ : M' ⟶ Preorder.shiftFunctor v ⋙ M`
satisfying the two interleaving triangle identities `h₂(v) ∘ h₁ = Φ_M^{2v}` and
`h₁(v) ∘ h₂ = Φ_{M'}^{2v}`. -/
theorem nonempty_interleaving_iff (M M' : Preorder.Diagram P C) {v : P} (hv : 0 ≤ v) :
    Nonempty (Interleaving M M' hv) ↔
      ∃ (h₁ : M ⟶ Preorder.shiftFunctor v ⋙ M')
        (h₂ : M' ⟶ Preorder.shiftFunctor v ⋙ M),
        (∀ p : P, h₁.app p ≫ h₂.app (p + v) =
          M.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))) ∧
        (∀ p : P, h₂.app p ≫ h₁.app (p + v) =
          M'.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)))) := by
  refine ⟨fun ⟨I⟩ ↦ ⟨I.φNatTrans, I.ψNatTrans, I.φ_ψ, I.ψ_φ⟩, ?_⟩
  rintro ⟨h₁, h₂, h₁₂, h₂₁⟩
  exact ⟨Interleaving.ofNatTransPair hv h₁ h₂ h₁₂ h₂₁⟩

section
attribute [local instance 10] CategoryTheory.pi

/-- Diagonal `ε`-interleaving characterization on `Fin m → ℝ`: two persistence modules
`M M' : Preorder.Diagram (Fin m → ℝ) C` are `ε`-interleaved along the diagonal shift vector
`Preorder.diagShiftRay (Fin m) ε = fun _ ↦ (ε : ℝ)` if and only if there exist persistence
morphisms `h₁ : M ⟶ Preorder.shiftFunctor (Preorder.diagShiftRay (Fin m) ε) ⋙ M'` and
`h₂ : M' ⟶ Preorder.shiftFunctor (Preorder.diagShiftRay (Fin m) ε) ⋙ M` whose two-step composites
equal the `2ε`-shift transition maps of `M` and `M'`. -/
theorem nonempty_diagInterleaving_iff {m : ℕ}
    (M M' : Preorder.Diagram (Fin m → ℝ) C) (ε : ℝ≥0) :
    Nonempty (Interleaving M M'
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε)) ↔
      ∃ (h₁ : M ⟶ Preorder.shiftFunctor (Preorder.diagShiftRay (Fin m) ε) ⋙ M')
        (h₂ : M' ⟶ Preorder.shiftFunctor (Preorder.diagShiftRay (Fin m) ε) ⋙ M),
        (∀ p : Fin m → ℝ,
          h₁.app p ≫ h₂.app (p + Preorder.diagShiftRay (Fin m) ε) =
            M.map (homOfLE
              ((le_add_of_nonneg_right
                (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε)).trans
                (le_add_of_nonneg_right
                  (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε))))) ∧
        (∀ p : Fin m → ℝ,
          h₂.app p ≫ h₁.app (p + Preorder.diagShiftRay (Fin m) ε) =
            M'.map (homOfLE
              ((le_add_of_nonneg_right
                (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε)).trans
                (le_add_of_nonneg_right
                  (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε))))) :=
  nonempty_interleaving_iff M M'
    (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε)

end

/-- The diagonal interleaving distance `diagInterleavingDist M M'` coincides with the infimum over
strictly positive `ε > 0` admitting a diagonal `ε`-interleaving between `M` and `M'`. -/
theorem diagInterleavingDist_eq_sInf_pos {m : ℕ}
    (M M' : Preorder.Diagram (Fin m → ℝ) C) :
    diagInterleavingDist M M' =
      sInf ((fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) ''
        {ε : ℝ≥0 | 0 < ε ∧ Nonempty (Interleaving M M'
          (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε))}) := by
  rw [diagInterleavingDist_def, interleavingDist_def]
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro _ ⟨ε, ⟨_, hI⟩, rfl⟩
    exact ⟨ε, hI, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨ε, hI, rfl⟩
    by_cases hε : 0 < ε
    · exact sInf_le ⟨ε, ⟨hε, hI⟩, rfl⟩
    · have hε0 : ε = 0 := le_antisymm (not_lt.mp hε) (zero_le : (0 : ℝ≥0) ≤ ε)
      subst hε0
      have hpos : ∀ δ : ℝ≥0, 0 < δ →
          sInf ((fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) ''
            {ε : ℝ≥0 | 0 < ε ∧ Nonempty (Interleaving M M'
              (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε))}) ≤
            (δ : ℝ≥0∞) := by
        intro δ hδ
        refine sInf_le ⟨δ, ⟨hδ, ?_⟩, rfl⟩
        rcases hI with ⟨I⟩
        exact ⟨I.mono (Preorder.monotone_diagShiftRay (Fin m) (zero_le : (0 : ℝ≥0) ≤ δ))⟩
      dsimp only
      rw [ENNReal.coe_zero, nonpos_iff_eq_zero]
      by_contra hne
      have hgt : 0 < sInf ((fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) ''
          {ε : ℝ≥0 | 0 < ε ∧ Nonempty (Interleaving M M'
            (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε))}) :=
        pos_iff_ne_zero.mpr hne
      obtain ⟨δ, hδpos, hδlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
      exact (not_le_of_gt hδlt) (hpos δ (ENNReal.coe_pos.mp hδpos))

end ShiftsAndInterleavings

/-! ### Supremum norm `‖γ‖_∞` and multi-parameter sublevel interleaving stability -/

section FilterSupNormAndStability

variable {X : Type w} {m : ℕ}

/-- Totalized uniform (`L^∞`) supremum norm `‖γ‖_∞ = ⨆ x : X, ⨆ i : Fin m, |γ x i|` of a
multi-parameter filter function `γ : X → Fin m → ℝ`, taking value `0` when `X` is empty. -/
noncomputable def filterSupNorm (γ : X → Fin m → ℝ) : ℝ :=
  ⨆ x : X, ⨆ i : Fin m, |γ x i|

/-- Definitional unfolding of `filterSupNorm`. -/
lemma filterSupNorm_def (γ : X → Fin m → ℝ) :
    filterSupNorm γ = ⨆ x : X, ⨆ i : Fin m, |γ x i| := by
  rfl

/-- When the domain `X` is empty (`IsEmpty X`), `filterSupNorm γ = 0`. -/
@[simp]
theorem filterSupNorm_of_isEmpty [IsEmpty X] (γ : X → Fin m → ℝ) :
    filterSupNorm γ = 0 := by
  simp [filterSupNorm]

/-- When the parameter dimension is `m = 0`, `filterSupNorm γ = 0`. -/
@[simp]
theorem filterSupNorm_of_zero {Y : Type*} (γ : Y → Fin 0 → ℝ) :
    filterSupNorm γ = 0 := by
  simp [filterSupNorm]

/-- The supremum norm of the zero filter function `0 : X → Fin m → ℝ` is `0`. -/
@[simp]
theorem filterSupNorm_zero : filterSupNorm (0 : X → Fin m → ℝ) = 0 := by
  simp [filterSupNorm]

/-- Nonnegativity of `filterSupNorm γ` for any filter function `γ : X → Fin m → ℝ`. -/
theorem filterSupNorm_nonneg (γ : X → Fin m → ℝ) : 0 ≤ filterSupNorm γ := by
  rw [filterSupNorm_def]
  exact Real.iSup_nonneg fun x ↦ Real.iSup_nonneg fun i ↦ abs_nonneg (γ x i)

/-- Negation invariance of `filterSupNorm`: `filterSupNorm (-γ) = filterSupNorm γ`. -/
@[simp]
theorem filterSupNorm_neg (γ : X → Fin m → ℝ) :
    filterSupNorm (-γ) = filterSupNorm γ := by
  simp only [filterSupNorm_def, Pi.neg_apply, abs_neg]

/-- Symmetry of `filterSupNorm` on differences:
`filterSupNorm (γ₁ - γ₂) = filterSupNorm (γ₂ - γ₁)`. -/
theorem filterSupNorm_sub_comm (γ₁ γ₂ : X → Fin m → ℝ) :
    filterSupNorm (γ₁ - γ₂) = filterSupNorm (γ₂ - γ₁) := by
  rw [← filterSupNorm_neg (γ₁ - γ₂), neg_sub]

/-- Upper bound for `filterSupNorm γ`: if `0 ≤ C` and `|γ x i| ≤ C` for all `x : X` and
`i : Fin m`, then `filterSupNorm γ ≤ C`. -/
theorem filterSupNorm_le {γ : X → Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (x : X) (i : Fin m), |γ x i| ≤ C) :
    filterSupNorm γ ≤ C := by
  rw [filterSupNorm_def]
  exact Real.iSup_le (fun x ↦ Real.iSup_le (fun i ↦ h x i) hC) hC

/-- Upper bound for `filterSupNorm (γ₁ - γ₂)`: if `0 ≤ C` and `|γ₁ x i - γ₂ x i| ≤ C` for all
`x : X` and `i : Fin m`, then `filterSupNorm (γ₁ - γ₂) ≤ C`. -/
theorem filterSupNorm_sub_le {γ₁ γ₂ : X → Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (x : X) (i : Fin m), |γ₁ x i - γ₂ x i| ≤ C) :
    filterSupNorm (γ₁ - γ₂) ≤ C :=
  filterSupNorm_le hC h

/-- Coordinatewise pointwise bound `|γ x i| ≤ filterSupNorm γ` for any bounded multi-parameter
filter function `γ : X → Fin m → ℝ` (`∃ C : ℝ, ∀ x i, |γ x i| ≤ C`). -/
theorem abs_apply_le_filterSupNorm {γ : X → Fin m → ℝ}
    (h : ∃ C : ℝ, ∀ (x : X) (i : Fin m), |γ x i| ≤ C) (x : X) (i : Fin m) :
    |γ x i| ≤ filterSupNorm γ := by
  rcases h with ⟨C, hC⟩
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hM : ∀ (y : X) (j : Fin m), |γ y j| ≤ M :=
    fun y j ↦ (hC y j).trans (le_max_left C 0)
  have hinner : |γ x i| ≤ ⨆ j : Fin m, |γ x j| :=
    le_ciSup (f := fun j : Fin m ↦ |γ x j|) (Set.Finite.bddAbove (Set.finite_range _)) i
  have houter_bdd : BddAbove (Set.range fun y : X ↦ ⨆ j : Fin m, |γ y j|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact Real.iSup_le (fun j ↦ hM y j) hM0
  exact hinner.trans (le_ciSup houter_bdd x)

/-- Coordinatewise difference bound `|γ₁ x i - γ₂ x i| ≤ filterSupNorm (γ₁ - γ₂)` whenever
`γ₁ - γ₂` is bounded on `X × Fin m`. -/
theorem abs_sub_le_filterSupNorm_sub {γ₁ γ₂ : X → Fin m → ℝ}
    (h : ∃ C : ℝ, ∀ (x : X) (i : Fin m), |γ₁ x i - γ₂ x i| ≤ C) (x : X) (i : Fin m) :
    |γ₁ x i - γ₂ x i| ≤ filterSupNorm (γ₁ - γ₂) :=
  abs_apply_le_filterSupNorm h x i

/-- Triangle inequality for `filterSupNorm` on bounded filter functions `γ₁, γ₂ : X → Fin m → ℝ`. -/
theorem filterSupNorm_add_le {γ₁ γ₂ : X → Fin m → ℝ}
    (h₁ : ∃ C : ℝ, ∀ (x : X) (i : Fin m), |γ₁ x i| ≤ C)
    (h₂ : ∃ C : ℝ, ∀ (x : X) (i : Fin m), |γ₂ x i| ≤ C) :
    filterSupNorm (γ₁ + γ₂) ≤ filterSupNorm γ₁ + filterSupNorm γ₂ := by
  refine filterSupNorm_le (add_nonneg (filterSupNorm_nonneg γ₁) (filterSupNorm_nonneg γ₂))
    fun x i ↦ ?_
  calc
    |(γ₁ + γ₂) x i| = |γ₁ x i + γ₂ x i| := rfl
    _ ≤ |γ₁ x i| + |γ₂ x i| := abs_add_le (γ₁ x i) (γ₂ x i)
    _ ≤ filterSupNorm γ₁ + filterSupNorm γ₂ :=
      add_le_add (abs_apply_le_filterSupNorm h₁ x i) (abs_apply_le_filterSupNorm h₂ x i)

variable [TopologicalSpace X]

/-- Explicit diagonal `ε`-interleaving between `sublevelPersistenceModule R k γ₁` and
`sublevelPersistenceModule R k γ₂` whenever `|γ₁ x i - γ₂ x i| ≤ ε` for all `x : X` and
`i : Fin m`. -/
noncomputable def sublevelPersistenceModuleInterleaving (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ)
    {γ₁ γ₂ : X → Fin m → ℝ} {ε : ℝ≥0}
    (hε : ∀ (x : X) (i : Fin m), |γ₁ x i - γ₂ x i| ≤ (ε : ℝ)) :
    Interleaving (sublevelPersistenceModule R k γ₁) (sublevelPersistenceModule R k γ₂)
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m)) ε) :=
  (PaperLib.CategoryTheory.sublevelDiagInterleaving hε).whiskerRight
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R))

/-- Explicit diagonal `‖γ₁ - γ₂‖_∞`-interleaving between `sublevelPersistenceModule R k γ₁` and
`sublevelPersistenceModule R k γ₂` for any pair of filter functions `γ₁, γ₂ : X → Fin m → ℝ` with
bounded difference (`∃ C : ℝ, ∀ x i, |γ₁ x i - γ₂ x i| ≤ C`). -/
noncomputable def sublevelPersistenceModuleInterleavingOfBounded (R : Type u) [CommRing R]
    [Limits.HasCoproducts.{w} (ModuleCat.{u} R)] (k : ℕ)
    {γ₁ γ₂ : X → Fin m → ℝ}
    (h : ∃ C : ℝ, ∀ (x : X) (i : Fin m), |γ₁ x i - γ₂ x i| ≤ C) :
    Interleaving (sublevelPersistenceModule R k γ₁) (sublevelPersistenceModule R k γ₂)
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin m))
        ⟨filterSupNorm (γ₁ - γ₂), filterSupNorm_nonneg (γ₁ - γ₂)⟩) :=
  sublevelPersistenceModuleInterleaving R k (fun x i ↦ abs_sub_le_filterSupNorm_sub h x i)

/-- Topological sublevel filtration stability under the supremum norm `filterSupNorm`: for any
`γ₁, γ₂ : X → Fin m → ℝ` with bounded difference, the diagonal interleaving distance between
`TauCeti.sublevelFunctor γ₁` and `TauCeti.sublevelFunctor γ₂` is at most
`ENNReal.ofReal (filterSupNorm (γ₁ - γ₂))`. -/
theorem diagInterleavingDist_sublevelFunctor_le_filterSupNorm
    {γ₁ γ₂ : X → Fin m → ℝ}
    (h : ∃ C : ℝ, ∀ (x : X) (i : Fin m), |γ₁ x i - γ₂ x i| ≤ C) :
    diagInterleavingDist (TauCeti.sublevelFunctor γ₁) (TauCeti.sublevelFunctor γ₂) ≤
      ENNReal.ofReal (filterSupNorm (γ₁ - γ₂)) := by
  let ε : ℝ≥0 := ⟨filterSupNorm (γ₁ - γ₂), filterSupNorm_nonneg (γ₁ - γ₂)⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (filterSupNorm_nonneg (γ₁ - γ₂))]
  exact PaperLib.CategoryTheory.diagInterleavingDist_sublevelFunctor_le (ε := ε)
    (fun x i ↦ abs_sub_le_filterSupNorm_sub h x i)

/-- Multi-parameter sublevel persistent homology stability under the supremum norm `filterSupNorm`:
for any filter functions `γ₁, γ₂ : X → Fin m → ℝ` with bounded difference,
`d_I(M(γ₁), M(γ₂)) ≤ ‖γ₁ - γ₂‖_∞`. -/
theorem diagInterleavingDist_sublevelPersistenceModule_le_filterSupNorm
    (R : Type u) [CommRing R] [Limits.HasCoproducts.{w} (ModuleCat.{u} R)]
    (k : ℕ) {γ₁ γ₂ : X → Fin m → ℝ}
    (h : ∃ C : ℝ, ∀ (x : X) (i : Fin m), |γ₁ x i - γ₂ x i| ≤ C) :
    diagInterleavingDist
      (sublevelPersistenceModule R k γ₁) (sublevelPersistenceModule R k γ₂) ≤
      ENNReal.ofReal (filterSupNorm (γ₁ - γ₂)) := by
  let ε : ℝ≥0 := ⟨filterSupNorm (γ₁ - γ₂), filterSupNorm_nonneg (γ₁ - γ₂)⟩
  rw [ENNReal.ofReal_eq_coe_nnreal (filterSupNorm_nonneg (γ₁ - γ₂))]
  exact PaperLib.AlgebraicTopology.diagInterleavingDist_sublevelPersistentHomology_le
    (ModuleCat.{u} R) (ModuleCat.of R R) k (ε := ε)
    (fun x i ↦ abs_sub_le_filterSupNorm_sub h x i)

/-- Multi-parameter sublevel persistent homology stability with an explicit uniform bound `C : ℝ`:
if `0 ≤ C` and `|γ₁ x i - γ₂ x i| ≤ C` for all `x : X` and `i : Fin m`, then
`d_I(M(γ₁), M(γ₂)) ≤ ENNReal.ofReal C`. -/
theorem diagInterleavingDist_sublevelPersistenceModule_le_of_bound
    (R : Type u) [CommRing R] [Limits.HasCoproducts.{w} (ModuleCat.{u} R)]
    (k : ℕ) {γ₁ γ₂ : X → Fin m → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (x : X) (i : Fin m), |γ₁ x i - γ₂ x i| ≤ C) :
    diagInterleavingDist
      (sublevelPersistenceModule R k γ₁) (sublevelPersistenceModule R k γ₂) ≤
      ENNReal.ofReal C :=
  (diagInterleavingDist_sublevelPersistenceModule_le_filterSupNorm R k ⟨C, h⟩).trans
    (ENNReal.ofReal_le_ofReal (filterSupNorm_sub_le hC h))

end FilterSupNormAndStability

end Papers.arxiv_2602_18329
