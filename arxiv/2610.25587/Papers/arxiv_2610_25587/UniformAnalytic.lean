module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Miller, "Two Generalizations of the G_0
   Dichotomy", arXiv:2610.25587, https://arxiv.org/abs/2610.25587. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.KappaSouslin
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.Descriptive.QuasiBorel
public import TauCeti.SetTheory.Descriptive.GSGraph

import PaperLib.Topology.Instances.SequenceMetric
import TauCeti.Topology.Instances.CantorSpace

/-!
# Uniformly Analytic Sections and Digraph Preliminaries

This module formalizes the Introduction definitions and Section 1 (*Sets with uniformly analytic
sections*) of B. Miller, *"Two Generalizations of the $\mathbb{G}_0$ Dichotomy"*
(`arXiv:2610.25587`):

1. **Digraphs, homomorphisms, colorings, and $\mathbb{G}_0$**:
   irreflexive relations `IsDigraph`, edge-preserving maps `IsDigraphHom`, inequality digraphs
   `neDigraph`, proper `Y`-colorings `IsColoring`, and the canonical directed graph `gZero` on
   Cantor space `ℕ → Bool` (defined via `TauCeti.orientedGS TauCeti.canonicalWords`), together with
   its irreflexivity and absence of quasi-Borel `ℕ`-colorings.
2. **Parameter-preserving maps and sets with uniformly analytic sections**:
   `IsParameterPreserving` and `HasUniformlyAnalyticSections`, along with basic witnesses for
   the empty set, closed subsets of `(ℕ → K) × (ℕ → ℕ)`, product word cylinders, and closed
   rectangles.
3. **Closure properties**:
   closure under countable unions and nonempty countable intersections
   (`HasUniformlyAnalyticSections.iUnion_nat`, `HasUniformlyAnalyticSections.iUnion`,
   `HasUniformlyAnalyticSections.union`, `HasUniformlyAnalyticSections.iInter_nat`,
   `HasUniformlyAnalyticSections.iInter`, `HasUniformlyAnalyticSections.inter`,
   `uniformlyAnalyticSections_closure`), continuous parameter-preserving images and preimages
   (`HasUniformlyAnalyticSections.image_subtype`, `HasUniformlyAnalyticSections.preimage_subtype`,
   `HasUniformlyAnalyticSections.image_of_continuousOn`,
   `HasUniformlyAnalyticSections.inter_preimage`), localized unions over word cylinders
   (`HasUniformlyAnalyticSections.iUnion_of_subset_wordCylinder_prod`), and containment of all
   quasi-Borel subsets of `(ℕ → K) × (ℕ → ℕ)` and relatively quasi-Borel subsets
   (`HasUniformlyAnalyticSections.of_isQuasiBorel_piNat`,
   `HasUniformlyAnalyticSections.of_isQuasiBorel_subtype`,
   `HasUniformlyAnalyticSections.inter_isQuasiBorel`).

## Main declarations

- `Papers.arxiv_2610_25587.IsDigraph`, `Papers.arxiv_2610_25587.IsDigraphHom`,
  `Papers.arxiv_2610_25587.neDigraph`, `Papers.arxiv_2610_25587.IsColoring`,
  `Papers.arxiv_2610_25587.gZero`, `Papers.arxiv_2610_25587.isDigraph_gZero`,
  `Papers.arxiv_2610_25587.exists_prefix_canonicalWord`,
  `Papers.arxiv_2610_25587.not_exists_isQuasiBorelMap_isColoring_gZero`.
- `Papers.arxiv_2610_25587.IsParameterPreserving`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections`,
  `Papers.arxiv_2610_25587.hasUniformlyAnalyticSections_empty`,
  `Papers.arxiv_2610_25587.hasUniformlyAnalyticSections_of_isClosed_piNat`,
  `Papers.arxiv_2610_25587.hasUniformlyAnalyticSections_wordCylinder_prod`,
  `Papers.arxiv_2610_25587.hasUniformlyAnalyticSections_isClosed_prod_univ_piNat`,
  `Papers.arxiv_2610_25587.hasUniformlyAnalyticSections_of_isClosed_prod_univ`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.inter_isClosed_prod_univ`.
- `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.iUnion_nat`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.iUnion`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.union`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.iInter_nat`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.iInter`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.inter`,
  `Papers.arxiv_2610_25587.uniformlyAnalyticSections_closure`.
- `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.image_subtype`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.preimage_subtype`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.image_of_continuousOn`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.inter_preimage`.
- `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.iUnion_of_subset_wordCylinder_prod`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.of_isQuasiBorel_piNat`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.of_isQuasiBorel_subtype`,
  `Papers.arxiv_2610_25587.HasUniformlyAnalyticSections.inter_isQuasiBorel`,
  `Papers.arxiv_2610_25587.exists_not_hasUniformlyAnalyticSections_univ_prod_univ`.

## Source correspondence

- `uniformgzero.tex` (`arXiv:2610.25587`):
  - Introduction: `IsParameterPreserving`, `HasUniformlyAnalyticSections`, `IsDigraph`,
    `IsDigraphHom`, `neDigraph`, `IsColoring`, `gZero`.
  - `\label{uniformseparation:analyticclosure:sets}`:
    `HasUniformlyAnalyticSections.iUnion_nat`, `HasUniformlyAnalyticSections.iUnion`,
    `HasUniformlyAnalyticSections.union`, `HasUniformlyAnalyticSections.iInter_nat`,
    `HasUniformlyAnalyticSections.iInter`, `HasUniformlyAnalyticSections.inter`,
    `uniformlyAnalyticSections_closure`.
  - `\label{uniformseparation:analyticclosure:functions}`:
    `HasUniformlyAnalyticSections.image_subtype`,
    `HasUniformlyAnalyticSections.preimage_subtype`,
    `HasUniformlyAnalyticSections.image_of_continuousOn`,
    `HasUniformlyAnalyticSections.inter_preimage`.
  - `\label{uniformseparation:analyticclosure:localized}`:
    `HasUniformlyAnalyticSections.iUnion_of_subset_wordCylinder_prod`.
  - `\label{uniformseparation:quasiborelpullback}`:
    `HasUniformlyAnalyticSections.of_isQuasiBorel_piNat`.
  - `\label{uniformseparation:analytic}`:
    `HasUniformlyAnalyticSections.of_isQuasiBorel_subtype`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2610_25587

/-! ### Digraphs, Homomorphisms, Colorings, and `G₀` -/

section Digraphs

/-- A **digraph** on `X` is an irreflexive subset `G ⊆ X × X`. -/
def IsDigraph {X : Type*} (G : Set (X × X)) : Prop :=
  ∀ x : X, (x, x) ∉ G

/-- Definitional unfolding of `IsDigraph`. -/
lemma isDigraph_def {X : Type*} (G : Set (X × X)) :
    IsDigraph G = ∀ x : X, (x, x) ∉ G :=
  rfl

/-- Elementwise characterization of `IsDigraph`. -/
@[simp, grind =]
theorem isDigraph_iff {X : Type*} {G : Set (X × X)} :
    IsDigraph G ↔ ∀ x : X, (x, x) ∉ G :=
  Iff.rfl

/-- A **homomorphism** from `G ⊆ X × X` to `H ⊆ Y × Y` is a map `π : X → Y` satisfying
`(π × π) '' G ⊆ H`. -/
def IsDigraphHom {X Y : Type*} (G : Set (X × X)) (H : Set (Y × Y)) (π : X → Y) : Prop :=
  Prod.map π π '' G ⊆ H

/-- Definitional unfolding of `IsDigraphHom`. -/
lemma isDigraphHom_def {X Y : Type*} (G : Set (X × X)) (H : Set (Y × Y)) (π : X → Y) :
    IsDigraphHom G H π = (Prod.map π π '' G ⊆ H) :=
  rfl

/-- Elementwise characterization of `IsDigraphHom`. -/
@[simp, grind =]
theorem isDigraphHom_iff {X Y : Type*} {G : Set (X × X)} {H : Set (Y × Y)} {π : X → Y} :
    IsDigraphHom G H π ↔ ∀ ⦃x y : X⦄, (x, y) ∈ G → (π x, π y) ∈ H := by
  refine ⟨fun h x y hxy ↦ h ⟨(x, y), hxy, rfl⟩, ?_⟩
  rintro h _ ⟨⟨x, y⟩, hxy, rfl⟩
  exact h hxy

/-- The identity map is a digraph homomorphism on every relation `G`. -/
theorem isDigraphHom_id {X : Type*} (G : Set (X × X)) : IsDigraphHom G G id := by
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  exact hxy

/-- Composition of digraph homomorphisms is a digraph homomorphism. -/
theorem IsDigraphHom.comp {X Y Z : Type*} {G : Set (X × X)} {H : Set (Y × Y)}
    {K : Set (Z × Z)} {f : Y → Z} {g : X → Y} (hf : IsDigraphHom H K f)
    (hg : IsDigraphHom G H g) : IsDigraphHom G K (f ∘ g) :=
  isDigraphHom_iff.mpr fun _ _ hxy ↦ isDigraphHom_iff.mp hf (isDigraphHom_iff.mp hg hxy)

/-- The inequality digraph `{p : Y × Y | p.1 ≠ p.2}` on `Y`. -/
def neDigraph (Y : Type*) : Set (Y × Y) :=
  {p : Y × Y | p.1 ≠ p.2}

/-- Definitional unfolding of `neDigraph`. -/
lemma neDigraph_def (Y : Type*) : neDigraph Y = {p : Y × Y | p.1 ≠ p.2} :=
  rfl

/-- Membership in `neDigraph Y`. -/
@[simp, grind =]
theorem mem_neDigraph_iff {Y : Type*} {y₁ y₂ : Y} : (y₁, y₂) ∈ neDigraph Y ↔ y₁ ≠ y₂ :=
  Iff.rfl

/-- The inequality relation `neDigraph Y` is a digraph on `Y`. -/
theorem isDigraph_neDigraph (Y : Type*) : IsDigraph (neDigraph Y) :=
  fun _ h ↦ h rfl

/-- A **`Y`-coloring** of `G ⊆ X × X` is a homomorphism `c : X → Y` from `G` to inequality. -/
def IsColoring {X Y : Type*} (G : Set (X × X)) (c : X → Y) : Prop :=
  IsDigraphHom G (neDigraph Y) c

/-- Definitional unfolding of `IsColoring`. -/
lemma isColoring_def {X Y : Type*} (G : Set (X × X)) (c : X → Y) :
    IsColoring G c = IsDigraphHom G (neDigraph Y) c :=
  rfl

/-- Elementwise characterization of `IsColoring`. -/
@[simp, grind =]
theorem isColoring_iff {X Y : Type*} {G : Set (X × X)} {c : X → Y} :
    IsColoring G c ↔ ∀ ⦃x y : X⦄, (x, y) ∈ G → c x ≠ c y := by
  rw [isColoring_def, isDigraphHom_iff]
  simp only [mem_neDigraph_iff]

/-- Any relation admitting a coloring is a digraph. -/
theorem IsColoring.isDigraph {X Y : Type*} {G : Set (X × X)} {c : X → Y}
    (hc : IsColoring G c) : IsDigraph G :=
  fun x hxx ↦ isColoring_iff.mp hc hxx (Eq.refl (c x))

/-- The Kechris–Solecki–Todorcevic directed graph `G₀` on Cantor space `ℕ → Bool`, defined as
`TauCeti.orientedGS TauCeti.canonicalWords`. -/
def gZero : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  TauCeti.orientedGS TauCeti.canonicalWords

/-- Definitional unfolding of `gZero`. -/
lemma gZero_def : gZero = TauCeti.orientedGS TauCeti.canonicalWords :=
  rfl

/-- Edge characterization of `gZero`: `(a, b) ∈ gZero` if and only if `a` and `b` extend
`TauCeti.canonicalWord n ++ [false]` and `TauCeti.canonicalWord n ++ [true]` by a common tail
`c : ℕ → Bool`. -/
@[simp, grind =]
theorem mem_gZero_iff {a b : ℕ → Bool} :
    (a, b) ∈ gZero ↔
      ∃ n : ℕ, ∃ c : ℕ → Bool,
        a = PiNat.prependWord (TauCeti.canonicalWord n ++ [false]) c ∧
        b = PiNat.prependWord (TauCeti.canonicalWord n ++ [true]) c := by
  rw [gZero_def, TauCeti.mem_orientedGS_iff]
  simp only [TauCeti.mem_canonicalWords_iff, exists_exists_eq_and]

/-- `gZero` is a digraph on Cantor space `ℕ → Bool`. -/
theorem isDigraph_gZero : IsDigraph gZero := by
  intro x hx
  rw [gZero_def] at hx
  exact (TauCeti.ne_of_mem_orientedGS hx) (Eq.refl x)

/-- Every finite binary word `s : List Bool` is a prefix of `TauCeti.canonicalWord n` for some
`n : ℕ` with `(TauCeti.canonicalWord n).length = n`. -/
theorem exists_prefix_canonicalWord (s : List Bool) :
    ∃ n : ℕ, (TauCeti.canonicalWord n).length = n ∧ s <+: TauCeti.canonicalWord n := by
  obtain ⟨w, hw, hsw⟩ := TauCeti.denseWords_iff.mp TauCeti.denseWords_canonicalWords s
  obtain ⟨n, rfl⟩ := TauCeti.mem_canonicalWords_iff.mp hw
  exact ⟨n, TauCeti.length_canonicalWord n, hsw⟩

/-- `gZero` admits no quasi-Borel `ℕ`-coloring. -/
theorem not_exists_isQuasiBorelMap_isColoring_gZero :
    ¬ ∃ c : (ℕ → Bool) → ℕ, Descriptive.IsQuasiBorelMap c ∧ IsColoring gZero c := by
  rintro ⟨c, hc_qb, hc_col⟩
  refine TauCeti.not_hasCountableBorelColoring_orientedGS TauCeti.denseWords_canonicalWords ?_
  refine SetRel.hasCountableBorelColoring_iff.mpr
    ⟨c, hc_qb.measurable_of_secondCountable, fun x y hxy ↦ ?_⟩
  rw [← gZero_def] at hxy
  exact isColoring_iff.mp hc_col hxy

end Digraphs

/-! ### Parameter-Preserving Maps and Uniformly Analytic Sections -/

section UniformlyAnalyticDefs

/-- A map `φ : C → (ℕ → K) × Y` on a subset `C ⊆ (ℕ → K) × X` is **parameter preserving** if
its first coordinate agrees with the first coordinate of `p.1` for all `p : C`. -/
def IsParameterPreserving {K X Y : Type*} {C : Set ((ℕ → K) × X)}
    (φ : C → (ℕ → K) × Y) : Prop :=
  ∀ p : C, (φ p).1 = p.1.1

/-- Definitional unfolding of `IsParameterPreserving`. -/
lemma isParameterPreserving_def {K X Y : Type*} {C : Set ((ℕ → K) × X)}
    (φ : C → (ℕ → K) × Y) :
    IsParameterPreserving φ = ∀ p : C, (φ p).1 = p.1.1 :=
  rfl

/-- Elementwise characterization of `IsParameterPreserving`. -/
@[simp, grind =]
theorem isParameterPreserving_iff {K X Y : Type*} {C : Set ((ℕ → K) × X)}
    {φ : C → (ℕ → K) × Y} :
    IsParameterPreserving φ ↔ ∀ p : C, (φ p).1 = p.1.1 :=
  Iff.rfl

/-- Restriction of a map `f : (ℕ → K) × X → (ℕ → K) × Y` to `A` is parameter preserving if and
only if `(f p).1 = p.1` for all `p ∈ A`. -/
@[grind =]
theorem isParameterPreserving_domRestrict_iff {K X Y : Type*} {A : Set ((ℕ → K) × X)}
    {f : (ℕ → K) × X → (ℕ → K) × Y} :
    IsParameterPreserving (A.domRestrict f) ↔ ∀ p ∈ A, (f p).1 = p.1 :=
  ⟨fun h p hp ↦ h ⟨p, hp⟩, fun h p ↦ h p.1 p.2⟩

/-- Composition of parameter-preserving maps is parameter preserving. -/
theorem IsParameterPreserving.comp {K X Y Z : Type*}
    {C : Set ((ℕ → K) × X)} {A : Set ((ℕ → K) × Y)}
    {f : A → (ℕ → K) × Z} (hf : IsParameterPreserving f)
    {φ : C → (ℕ → K) × Y} (hφ : IsParameterPreserving φ)
    (hsub : Set.range φ ⊆ A) :
    IsParameterPreserving (fun p : C ↦ f ⟨φ p, hsub ⟨p, rfl⟩⟩) := by
  intro p
  rw [hf ⟨φ p, hsub ⟨p, rfl⟩⟩, hφ p]

/-- A subset `A ⊆ (ℕ → K) × X` has **uniformly analytic sections** if there exist a closed set
`C ⊆ (ℕ → K) × (ℕ → ℕ)` and a continuous parameter-preserving map `φ : C → (ℕ → K) × X` with
`Set.range φ = A`. -/
def HasUniformlyAnalyticSections {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    (A : Set ((ℕ → K) × X)) : Prop :=
  ∃ C : Set ((ℕ → K) × (ℕ → ℕ)), IsClosed C ∧
    ∃ φ : C → (ℕ → K) × X, Continuous φ ∧ IsParameterPreserving φ ∧ Set.range φ = A

/-- Definitional unfolding of `HasUniformlyAnalyticSections`. -/
lemma hasUniformlyAnalyticSections_def {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    (A : Set ((ℕ → K) × X)) :
    HasUniformlyAnalyticSections A =
      (∃ C : Set ((ℕ → K) × (ℕ → ℕ)), IsClosed C ∧
        ∃ φ : C → (ℕ → K) × X, Continuous φ ∧ IsParameterPreserving φ ∧ Set.range φ = A) :=
  rfl

/-- Logical equivalence unfolding `HasUniformlyAnalyticSections`. -/
@[simp, grind =]
theorem hasUniformlyAnalyticSections_iff {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    {A : Set ((ℕ → K) × X)} :
    HasUniformlyAnalyticSections A ↔
      ∃ C : Set ((ℕ → K) × (ℕ → ℕ)), IsClosed C ∧
        ∃ φ : C → (ℕ → K) × X, Continuous φ ∧ IsParameterPreserving φ ∧ Set.range φ = A :=
  Iff.rfl

/-- The empty subset of `(ℕ → K) × X` has uniformly analytic sections. -/
theorem hasUniformlyAnalyticSections_empty {K X : Type*} [TopologicalSpace K] [TopologicalSpace X] :
    HasUniformlyAnalyticSections (∅ : Set ((ℕ → K) × X)) :=
  ⟨∅, isClosed_empty,
    ⟨fun p ↦ False.elim p.2, continuous_of_discreteTopology, fun p ↦ False.elim p.2,
      Set.range_eq_empty _⟩⟩

/-- Every closed subset of `(ℕ → K) × (ℕ → ℕ)` has uniformly analytic sections. -/
theorem hasUniformlyAnalyticSections_of_isClosed_piNat {K : Type*} [TopologicalSpace K]
    {C : Set ((ℕ → K) × (ℕ → ℕ))} (hC : IsClosed C) :
    HasUniformlyAnalyticSections C :=
  ⟨C, hC, Subtype.val, continuous_subtype_val, fun _ ↦ rfl, Subtype.range_val⟩

/-- Over a `T₁` alphabet `K`, every product of word cylinders
`PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t` in `(ℕ → K) × (ℕ → ℕ)` has uniformly analytic
sections. -/
theorem hasUniformlyAnalyticSections_wordCylinder_prod {K : Type*} [TopologicalSpace K]
    [T1Space K] (s : List K) (t : List ℕ) :
    HasUniformlyAnalyticSections (PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t) :=
  hasUniformlyAnalyticSections_of_isClosed_piNat
    ((PiNat.isClosed_wordCylinder s).prod (PiNat.isClosed_wordCylinder t))

/-- For any closed `F : Set (ℕ → K)`, the rectangle `F ×ˢ (Set.univ : Set (ℕ → ℕ))` has uniformly
analytic sections. -/
theorem hasUniformlyAnalyticSections_isClosed_prod_univ_piNat {K : Type*} [TopologicalSpace K]
    {F : Set (ℕ → K)} (hF : IsClosed F) :
    HasUniformlyAnalyticSections (F ×ˢ (Set.univ : Set (ℕ → ℕ))) :=
  hasUniformlyAnalyticSections_of_isClosed_piNat (hF.prod isClosed_univ)

/-- If `Set.univ : Set X` is `ℕ`-Souslin and `F : Set (ℕ → K)` is closed, then
`F ×ˢ (Set.univ : Set X)` has uniformly analytic sections. -/
theorem hasUniformlyAnalyticSections_of_isClosed_prod_univ {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] (hX : Descriptive.IsKappaSouslin ℕ (Set.univ : Set X))
    {F : Set (ℕ → K)} (hF : IsClosed F) :
    HasUniformlyAnalyticSections (F ×ˢ (Set.univ : Set X)) := by
  obtain ⟨D, hD, g, hg_cont, hg_range⟩ := (Descriptive.isKappaSouslin_iff ℕ).mp hX
  refine ⟨F ×ˢ D, hF.prod hD, fun p ↦ (p.1.1, g ⟨p.1.2, p.2.2⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (hg_cont.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)),
    fun _ ↦ rfl, ?_⟩
  ext ⟨σ, x⟩
  simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, and_true, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨σ', α, ⟨hσ'F, _⟩, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    exact hσ'F
  · intro hσF
    have hx : x ∈ Set.range g := hg_range ▸ Set.mem_univ x
    obtain ⟨⟨α, hαD⟩, rfl⟩ := hx
    exact ⟨σ, α, ⟨hσF, hαD⟩, rfl⟩

/-- If `X` is a Polish space and `F : Set (ℕ → K)` is closed, then `F ×ˢ (Set.univ : Set X)` has
uniformly analytic sections. -/
theorem hasUniformlyAnalyticSections_of_isClosed_prod_univ_polish {K X : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [PolishSpace X]
    {F : Set (ℕ → K)} (hF : IsClosed F) :
    HasUniformlyAnalyticSections (F ×ˢ (Set.univ : Set X)) := by
  refine hasUniformlyAnalyticSections_of_isClosed_prod_univ ?_ hF
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Set.univ_eq_empty_iff.mpr hX]
    exact Descriptive.isKappaSouslin_empty ℕ
  · obtain ⟨g, hg, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective X
    refine (Descriptive.isKappaSouslin_iff ℕ).mpr
      ⟨Set.univ, isClosed_univ, fun α : (Set.univ : Set (ℕ → ℕ)) ↦ g α.1,
        hg.comp continuous_subtype_val, ?_⟩
    ext x
    simp only [Set.mem_range, Subtype.exists, Set.mem_univ, exists_true_left, iff_true]
    exact hsurj x

/-- Intersecting a set with uniformly analytic sections with `F ×ˢ Set.univ` for closed
`F : Set (ℕ → K)` preserves uniformly analytic sections. -/
theorem HasUniformlyAnalyticSections.inter_isClosed_prod_univ {K X : Type*}
    [TopologicalSpace K] [TopologicalSpace X] {A : Set ((ℕ → K) × X)}
    (hA : HasUniformlyAnalyticSections A) {F : Set (ℕ → K)} (hF : IsClosed F) :
    HasUniformlyAnalyticSections (A ∩ (F ×ˢ (Set.univ : Set X))) := by
  obtain ⟨C, hC, φ, hφ_cont, hφ_pp, hφ_range⟩ := hA
  refine ⟨C ∩ (F ×ˢ (Set.univ : Set (ℕ → ℕ))), hC.inter (hF.prod isClosed_univ),
    fun p ↦ φ ⟨p.1, p.2.1⟩, hφ_cont.comp (continuous_subtype_val.subtype_mk _),
    fun p ↦ hφ_pp ⟨p.1, p.2.1⟩, ?_⟩
  ext ⟨σ, x⟩
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨σ', α, ⟨hCmem, hσ'F⟩, hφeq⟩
    have hσeq : σ' = σ := by
      have h1 := congrArg Prod.fst hφeq
      rw [hφ_pp ⟨(σ', α), hCmem⟩] at h1
      exact h1
    rcases hσeq with rfl
    exact ⟨hφ_range ▸ ⟨⟨(σ', α), hCmem⟩, hφeq⟩, hσ'F⟩
  · rintro ⟨hxA, hσF⟩
    rw [← hφ_range] at hxA
    obtain ⟨⟨⟨σ', α⟩, hCmem⟩, hφeq⟩ := hxA
    have hσeq : σ' = σ := by
      have h1 := congrArg Prod.fst hφeq
      rw [hφ_pp ⟨(σ', α), hCmem⟩] at h1
      exact h1
    rcases hσeq with rfl
    exact ⟨σ', α, ⟨hCmem, hσF⟩, hφeq⟩

end UniformlyAnalyticDefs

/-! ### Proposition 1.1: Countable Unions and Nonempty Countable Intersections -/

section ClosureSets

/-- **Countable union closure** (`ℕ`-indexed): if each `A n ⊆ (ℕ → K) × X` has uniformly analytic
sections, then so does `⋃ n, A n`. -/
theorem HasUniformlyAnalyticSections.iUnion_nat {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] {A : ℕ → Set ((ℕ → K) × X)}
    (hA : ∀ n, HasUniformlyAnalyticSections (A n)) :
    HasUniformlyAnalyticSections (⋃ n, A n) := by
  classical
  choose C hC φ hφ_cont hφ_pp hφ_range using hA
  let tail : (ℕ → ℕ) → (ℕ → ℕ) := fun α k ↦ α (k + 1)
  have htail : Continuous tail := continuous_pi fun k ↦ continuous_apply (k + 1)
  have hhead : Continuous (fun p : (ℕ → K) × (ℕ → ℕ) ↦ p.2 0) :=
    (continuous_apply 0).comp continuous_snd
  let Ctot : Set ((ℕ → K) × (ℕ → ℕ)) :=
    ⋂ n : ℕ, ({p : (ℕ → K) × (ℕ → ℕ) | p.2 0 = n}ᶜ ∪
      {p : (ℕ → K) × (ℕ → ℕ) | (p.1, tail p.2) ∈ C n})
  have hCtot : IsClosed Ctot := by
    refine isClosed_iInter fun n ↦ IsClosed.union ?_ ?_
    · exact ((isOpen_discrete ({n} : Set ℕ)).preimage hhead).isClosed_compl
    · exact (hC n).preimage (continuous_fst.prodMk (htail.comp continuous_snd))
  have hmem : ∀ (p : Ctot) (n : ℕ), p.1.2 0 = n → (p.1.1, tail p.1.2) ∈ C n := by
    intro p n hn
    have hp := Set.mem_iInter.mp p.2 n
    rcases hp with hne | hCn
    · exact False.elim (hne hn)
    · exact hCn
  let φtot : Ctot → (ℕ → K) × X :=
    fun p ↦ φ (p.1.2 0) ⟨(p.1.1, tail p.1.2), hmem p (p.1.2 0) rfl⟩
  have hφ_eq : ∀ (p : Ctot) (n : ℕ) (hn : p.1.2 0 = n),
      φtot p = φ n ⟨(p.1.1, tail p.1.2), hmem p n hn⟩ := by
    intro p n hn
    subst hn
    rfl
  refine ⟨Ctot, hCtot, φtot, continuous_iff_continuousAt.mpr fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · set n := p.1.2 0
    let V : Set Ctot := {q : Ctot | q.1.2 0 = n}
    have hVo : IsOpen V :=
      (isOpen_discrete ({n} : Set ℕ)).preimage (hhead.comp continuous_subtype_val)
    let ψ : V → C n := fun q ↦ ⟨(q.1.1.1, tail q.1.1.2), hmem q.1 n q.2⟩
    have hψ : Continuous ψ :=
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (htail.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
    have hcomp : φtot ∘ (Subtype.val : V → Ctot) = (φ n) ∘ ψ :=
      funext fun q ↦ hφ_eq q.1 n q.2
    have hAt : ContinuousAt (φtot ∘ (Subtype.val : V → Ctot)) ⟨p, rfl⟩ := by
      rw [hcomp]
      exact (hφ_cont n).continuousAt.comp hψ.continuousAt
    exact (hVo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, rfl⟩)).mp hAt
  · exact hφ_pp (p.1.2 0) ⟨(p.1.1, tail p.1.2), hmem p (p.1.2 0) rfl⟩
  · ext x
    simp only [Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.2 0, hφ_range (p.1.2 0) ▸ Set.mem_range_self _⟩
    · rintro ⟨n, hxn⟩
      rw [← hφ_range n] at hxn
      obtain ⟨⟨⟨σ, α⟩, hCn⟩, rfl⟩ := hxn
      let β : ℕ → ℕ := fun k ↦ match k with
        | 0 => n
        | k + 1 => α k
      have hβ0 : β 0 = n := rfl
      have hβtail : tail β = α := rfl
      have hβCtot : (σ, β) ∈ Ctot := by
        refine Set.mem_iInter.mpr fun m ↦ ?_
        by_cases hm : m = n
        · subst hm
          exact Or.inr hCn
        · exact Or.inl (fun h ↦ hm (h.symm.trans hβ0))
      refine ⟨⟨(σ, β), hβCtot⟩, ?_⟩
      exact hφ_eq ⟨(σ, β), hβCtot⟩ n hβ0

/-- **Countable union closure** (`Countable ι`-indexed): if `[Countable ι]` and each
`A i ⊆ (ℕ → K) × X` has uniformly analytic sections, then so does `⋃ i, A i`. -/
theorem HasUniformlyAnalyticSections.iUnion {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] {ι : Type*} [Countable ι] {A : ι → Set ((ℕ → K) × X)}
    (hA : ∀ i, HasUniformlyAnalyticSections (A i)) :
    HasUniformlyAnalyticSections (⋃ i, A i) := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  let B : ℕ → Set ((ℕ → K) × X) := fun n ↦
    match Encodable.decode (α := ι) n with
    | some i => A i
    | none => ∅
  have hB : ∀ n, HasUniformlyAnalyticSections (B n) := by
    intro n
    dsimp only [B]
    cases Encodable.decode (α := ι) n with
    | some i => exact hA i
    | none => exact hasUniformlyAnalyticSections_empty
  have hEq : (⋃ i, A i) = ⋃ n, B n := by
    ext x
    simp only [Set.mem_iUnion, B]
    constructor
    · rintro ⟨i, hxi⟩
      refine ⟨Encodable.encode i, ?_⟩
      simpa [Encodable.encodek] using hxi
    · rintro ⟨n, hxn⟩
      cases hdec : Encodable.decode (α := ι) n with
      | some i =>
        rw [hdec] at hxn
        exact ⟨i, hxn⟩
      | none =>
        rw [hdec] at hxn
        exact False.elim hxn
  rw [hEq]
  exact HasUniformlyAnalyticSections.iUnion_nat hB

/-- **Binary union closure**: if `A, B ⊆ (ℕ → K) × X` have uniformly analytic sections, then so
does `A ∪ B`. -/
theorem HasUniformlyAnalyticSections.union {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] {A B : Set ((ℕ → K) × X)}
    (hA : HasUniformlyAnalyticSections A) (hB : HasUniformlyAnalyticSections B) :
    HasUniformlyAnalyticSections (A ∪ B) := by
  rw [Set.union_eq_iUnion]
  exact HasUniformlyAnalyticSections.iUnion (Bool.forall_bool.mpr ⟨hB, hA⟩)

/-- **Countable intersection closure** (`ℕ`-indexed): if `X` is Hausdorff and each
`A n ⊆ (ℕ → K) × X` has uniformly analytic sections, then so does `⋂ n, A n`. -/
theorem HasUniformlyAnalyticSections.iInter_nat {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] [T2Space X] {A : ℕ → Set ((ℕ → K) × X)}
    (hA : ∀ n, HasUniformlyAnalyticSections (A n)) :
    HasUniformlyAnalyticSections (⋂ n, A n) := by
  classical
  choose C hC φ hφ_cont hφ_pp hφ_range using hA
  let proj : ℕ → (ℕ → K) × (ℕ → ℕ) → (ℕ → K) × (ℕ → ℕ) :=
    fun n p ↦ (p.1, Descriptive.bairePiHomeomorph.symm p.2 n)
  have hproj : ∀ n, Continuous (proj n) := fun n ↦
    continuous_fst.prodMk ((continuous_apply n).comp
      (Descriptive.bairePiHomeomorph.symm.continuous.comp continuous_snd))
  let D : Set ((ℕ → K) × (ℕ → ℕ)) := ⋂ n : ℕ, proj n ⁻¹' C n
  have hD : IsClosed D := isClosed_iInter fun n ↦ (hC n).preimage (hproj n)
  let g : ℕ → D → X := fun n p ↦ (φ n ⟨proj n p.1, Set.mem_iInter.mp p.2 n⟩).2
  have hg : ∀ n, Continuous (g n) := fun n ↦
    continuous_snd.comp
      ((hφ_cont n).comp ((hproj n).comp continuous_subtype_val |>.subtype_mk _))
  let E : Set D := ⋂ n : ℕ, {p : D | g n p = g 0 p}
  have hE : IsClosed E := isClosed_iInter fun n ↦ isClosed_eq (hg n) (hg 0)
  let Ctot : Set ((ℕ → K) × (ℕ → ℕ)) := Subtype.val '' E
  have hCtot : IsClosed Ctot := hD.isClosedEmbedding_subtypeVal.isClosedMap E hE
  have hmemD : ∀ p : Ctot, p.1 ∈ D := fun p ↦ p.2.choose_spec.2 ▸ p.2.choose.2
  have heq_g : ∀ (p : Ctot) (n : ℕ),
      g n ⟨p.1, hmemD p⟩ = g 0 ⟨p.1, hmemD p⟩ := by
    intro p n
    have hpE : p.2.choose ∈ E := p.2.choose_spec.1
    have h_sub : p.2.choose = ⟨p.1, hmemD p⟩ := Subtype.ext p.2.choose_spec.2
    have hn := Set.mem_iInter.mp hpE n
    rw [h_sub] at hn
    exact hn
  let φtot : Ctot → (ℕ → K) × X :=
    fun p ↦ φ 0 ⟨proj 0 p.1, Set.mem_iInter.mp (hmemD p) 0⟩
  refine ⟨Ctot, hCtot, φtot, ?_, fun p ↦ hφ_pp 0 _, ?_⟩
  · exact (hφ_cont 0).comp ((hproj 0).comp continuous_subtype_val |>.subtype_mk _)
  · ext ⟨σ, x⟩
    simp only [Set.mem_range, Set.mem_iInter]
    constructor
    · rintro ⟨p, hp_eq⟩ n
      rw [← hp_eq, ← hφ_range n]
      refine ⟨⟨proj n p.1, Set.mem_iInter.mp (hmemD p) n⟩, Prod.ext ?_ ?_⟩
      · rw [hφ_pp n _, hφ_pp 0 _]
      · exact heq_g p n
    · intro hx
      have hex : ∀ n : ℕ, ∃ α : ℕ → ℕ, ∃ hCn : (σ, α) ∈ C n,
          φ n ⟨(σ, α), hCn⟩ = (σ, x) := by
        intro n
        obtain ⟨⟨⟨σ', α⟩, hCn⟩, hφeq⟩ := (hφ_range n).symm ▸ hx n
        have hσeq : σ' = σ := by
          have h1 := congrArg Prod.fst hφeq
          rw [hφ_pp n ⟨(σ', α), hCn⟩] at h1
          exact h1
        subst hσeq
        exact ⟨α, hCn, hφeq⟩
      choose α hCn hφeq using hex
      let β : ℕ → ℕ := Descriptive.bairePiHomeomorph α
      have hproj_eq : ∀ n, proj n (σ, β) = (σ, α n) := by
        intro n
        ext i
        · rfl
        · simp [proj, β]
      have hD_mem : (σ, β) ∈ D := by
        refine Set.mem_iInter.mpr fun n ↦ ?_
        rw [Set.mem_preimage, hproj_eq n]
        exact hCn n
      have hE_mem : (⟨(σ, β), hD_mem⟩ : D) ∈ E := by
        refine Set.mem_iInter.mpr fun n ↦ ?_
        have hn : φ n ⟨proj n (σ, β), Set.mem_iInter.mp hD_mem n⟩ = (σ, x) := by
          have hsub : (⟨proj n (σ, β), Set.mem_iInter.mp hD_mem n⟩ : C n) =
              ⟨(σ, α n), hCn n⟩ := Subtype.ext (hproj_eq n)
          rw [hsub]
          exact hφeq n
        have h0 : φ 0 ⟨proj 0 (σ, β), Set.mem_iInter.mp hD_mem 0⟩ = (σ, x) := by
          have hsub : (⟨proj 0 (σ, β), Set.mem_iInter.mp hD_mem 0⟩ : C 0) =
              ⟨(σ, α 0), hCn 0⟩ := Subtype.ext (hproj_eq 0)
          rw [hsub]
          exact hφeq 0
        change (φ n ⟨proj n (σ, β), _⟩).2 = (φ 0 ⟨proj 0 (σ, β), _⟩).2
        rw [hn, h0]
      have hCtot_mem : (σ, β) ∈ Ctot := ⟨⟨(σ, β), hD_mem⟩, hE_mem, rfl⟩
      refine ⟨⟨(σ, β), hCtot_mem⟩, ?_⟩
      have h0 : (⟨proj 0 (σ, β), Set.mem_iInter.mp (hmemD ⟨(σ, β), hCtot_mem⟩) 0⟩ : C 0) =
          ⟨(σ, α 0), hCn 0⟩ := Subtype.ext (hproj_eq 0)
      change φ 0 ⟨proj 0 (σ, β), _⟩ = (σ, x)
      rw [h0]
      exact hφeq 0

/-- **Countable intersection closure** (`Countable ι`, `[Nonempty ι]`): if `X` is Hausdorff, `ι`
is countable and nonempty, and each `A i ⊆ (ℕ → K) × X` has uniformly analytic sections, then so
does `⋂ i, A i`. Note `[Nonempty ι]` is required because an empty intersection equals `Set.univ`,
which need not have uniformly analytic sections for non-separable Hausdorff `X`. -/
theorem HasUniformlyAnalyticSections.iInter {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] [T2Space X] {ι : Type*} [Countable ι] [Nonempty ι]
    {A : ι → Set ((ℕ → K) × X)} (hA : ∀ i, HasUniformlyAnalyticSections (A i)) :
    HasUniformlyAnalyticSections (⋂ i, A i) := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  let i₀ : ι := Classical.arbitrary ι
  let B : ℕ → Set ((ℕ → K) × X) := fun n ↦
    match Encodable.decode (α := ι) n with
    | some i => A i
    | none => A i₀
  have hB : ∀ n, HasUniformlyAnalyticSections (B n) := by
    intro n
    dsimp only [B]
    cases Encodable.decode (α := ι) n with
    | some i => exact hA i
    | none => exact hA i₀
  have hEq : (⋂ i, A i) = ⋂ n, B n := by
    ext x
    simp only [Set.mem_iInter, B]
    constructor
    · intro hx n
      cases Encodable.decode (α := ι) n with
      | some i => exact hx i
      | none => exact hx i₀
    · intro hx i
      have h := hx (Encodable.encode i)
      simpa [Encodable.encodek] using h
  rw [hEq]
  exact HasUniformlyAnalyticSections.iInter_nat hB

/-- **Binary intersection closure**: if `X` is Hausdorff and `A, B ⊆ (ℕ → K) × X` have uniformly
analytic sections, then so does `A ∩ B`. -/
theorem HasUniformlyAnalyticSections.inter {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] [T2Space X] {A B : Set ((ℕ → K) × X)}
    (hA : HasUniformlyAnalyticSections A) (hB : HasUniformlyAnalyticSections B) :
    HasUniformlyAnalyticSections (A ∩ B) := by
  rw [Set.inter_eq_iInter]
  exact HasUniformlyAnalyticSections.iInter (Bool.forall_bool.mpr ⟨hB, hA⟩)

/-- **Closure under countable unions and nonempty countable intersections**: for any topological
space `K` and Hausdorff space `X`, the collection of subsets of `(ℕ → K) × X` with uniformly
analytic sections is closed under countable unions and nonempty countable intersections. -/
theorem uniformlyAnalyticSections_closure {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] [T2Space X] :
    (∀ {ι : Type*} [Countable ι] {A : ι → Set ((ℕ → K) × X)},
      (∀ i, HasUniformlyAnalyticSections (A i)) →
      HasUniformlyAnalyticSections (⋃ i, A i)) ∧
    (∀ {ι : Type*} [Countable ι] [Nonempty ι] {A : ι → Set ((ℕ → K) × X)},
      (∀ i, HasUniformlyAnalyticSections (A i)) →
      HasUniformlyAnalyticSections (⋂ i, A i)) :=
  ⟨fun hA ↦ HasUniformlyAnalyticSections.iUnion hA,
    fun hA ↦ HasUniformlyAnalyticSections.iInter hA⟩

end ClosureSets

/-! ### Proposition 1.2: Images and Preimages Under Continuous Parameter-Preserving Maps -/

section ClosureFunctions

/-- **Image under a continuous parameter-preserving map** (subtype domain): if `A` has uniformly
analytic sections and `f : A → (ℕ → K) × Y` is continuous and parameter preserving, then
`Set.range f` has uniformly analytic sections. -/
theorem HasUniformlyAnalyticSections.image_subtype {K X Y : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set ((ℕ → K) × X)} (hA : HasUniformlyAnalyticSections A)
    {f : A → (ℕ → K) × Y} (hf_cont : Continuous f) (hf_pp : IsParameterPreserving f) :
    HasUniformlyAnalyticSections (Set.range f) := by
  obtain ⟨C, hC, φ, hφ_cont, hφ_pp, hφ_range⟩ := hA
  let ψ : C → (ℕ → K) × Y := fun p ↦ f ⟨φ p, hφ_range ▸ Set.mem_range_self p⟩
  refine ⟨C, hC, ψ, hf_cont.comp (hφ_cont.subtype_mk _),
    hf_pp.comp hφ_pp (hφ_range ▸ Subset.rfl), ?_⟩
  ext y
  simp only [Set.mem_range, Subtype.exists, ψ]
  constructor
  · rintro ⟨p, hpC, rfl⟩
    exact ⟨φ ⟨p, hpC⟩, hφ_range ▸ Set.mem_range_self (⟨p, hpC⟩ : C), rfl⟩
  · rintro ⟨x, hxA, rfl⟩
    obtain ⟨⟨p, hpC⟩, rfl⟩ := hφ_range.symm ▸ hxA
    exact ⟨p, hpC, rfl⟩

/-- **Preimage under a continuous parameter-preserving map** (subtype domain): if `Y` is
Hausdorff, `A` and `B` have uniformly analytic sections, and `f : A → (ℕ → K) × Y` is continuous
and parameter preserving, then `Subtype.val '' (f ⁻¹' B)` has uniformly analytic sections. -/
theorem HasUniformlyAnalyticSections.preimage_subtype {K X Y : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {A : Set ((ℕ → K) × X)} {B : Set ((ℕ → K) × Y)}
    (hA : HasUniformlyAnalyticSections A) (hB : HasUniformlyAnalyticSections B)
    {f : A → (ℕ → K) × Y} (hf_cont : Continuous f) (hf_pp : IsParameterPreserving f) :
    HasUniformlyAnalyticSections (Subtype.val '' (f ⁻¹' B)) := by
  classical
  obtain ⟨C₁, hC₁, φ₁, hφ₁_cont, hφ₁_pp, hφ₁_range⟩ := hA
  obtain ⟨C₂, hC₂, φ₂, hφ₂_cont, hφ₂_pp, hφ₂_range⟩ := hB
  let π₁ : (ℕ → K) × (ℕ → ℕ) → (ℕ → K) × (ℕ → ℕ) :=
    fun p ↦ (p.1, (Descriptive.baireProdHomeomorph.symm p.2).1)
  let π₂ : (ℕ → K) × (ℕ → ℕ) → (ℕ → K) × (ℕ → ℕ) :=
    fun p ↦ (p.1, (Descriptive.baireProdHomeomorph.symm p.2).2)
  have hπ₁ : Continuous π₁ :=
    continuous_fst.prodMk
      (continuous_fst.comp (Descriptive.baireProdHomeomorph.symm.continuous.comp continuous_snd))
  have hπ₂ : Continuous π₂ :=
    continuous_fst.prodMk
      (continuous_snd.comp (Descriptive.baireProdHomeomorph.symm.continuous.comp continuous_snd))
  let D : Set ((ℕ → K) × (ℕ → ℕ)) := π₁ ⁻¹' C₁ ∩ π₂ ⁻¹' C₂
  have hD : IsClosed D := (hC₁.preimage hπ₁).inter (hC₂.preimage hπ₂)
  let g₁ : D → Y :=
    fun p ↦ (f ⟨φ₁ ⟨π₁ p.1, p.2.1⟩, hφ₁_range ▸ Set.mem_range_self _⟩).2
  let g₂ : D → Y := fun p ↦ (φ₂ ⟨π₂ p.1, p.2.2⟩).2
  have hg₁ : Continuous g₁ :=
    continuous_snd.comp
      (hf_cont.comp ((hφ₁_cont.comp ((hπ₁.comp continuous_subtype_val).subtype_mk _)).subtype_mk _))
  have hg₂ : Continuous g₂ :=
    continuous_snd.comp (hφ₂_cont.comp ((hπ₂.comp continuous_subtype_val).subtype_mk _))
  let E : Set D := {p : D | g₁ p = g₂ p}
  have hE : IsClosed E := isClosed_eq hg₁ hg₂
  let C : Set ((ℕ → K) × (ℕ → ℕ)) := Subtype.val '' E
  have hC : IsClosed C := hD.isClosedEmbedding_subtypeVal.isClosedMap E hE
  have hmemD : ∀ p : C, p.1 ∈ D := fun p ↦ p.2.choose_spec.2 ▸ p.2.choose.2
  have heq_g : ∀ p : C, g₁ ⟨p.1, hmemD p⟩ = g₂ ⟨p.1, hmemD p⟩ := by
    intro p
    have hpE : p.2.choose ∈ E := p.2.choose_spec.1
    have h_sub : p.2.choose = ⟨p.1, hmemD p⟩ := Subtype.ext p.2.choose_spec.2
    rw [h_sub] at hpE
    exact hpE
  let φ : C → (ℕ → K) × X := fun p ↦ φ₁ ⟨π₁ p.1, (hmemD p).1⟩
  refine ⟨C, hC, φ, (hφ₁_cont.comp ((hπ₁.comp continuous_subtype_val).subtype_mk _)),
    fun p ↦ hφ₁_pp _, ?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨p, hpC, rfl⟩
    let a : A := ⟨φ₁ ⟨π₁ p, (hmemD ⟨p, hpC⟩).1⟩, hφ₁_range ▸ Set.mem_range_self _⟩
    refine ⟨a.1, a.2, ?_, rfl⟩
    rw [← hφ₂_range]
    refine ⟨⟨π₂ p, (hmemD ⟨p, hpC⟩).2⟩, Prod.ext ?_ (heq_g ⟨p, hpC⟩).symm⟩
    rw [hφ₂_pp _, hf_pp a, hφ₁_pp _]
  · rintro ⟨x', hx'A, hx'B, rfl⟩
    obtain ⟨q₁, hq₁⟩ := hφ₁_range.symm ▸ hx'A
    obtain ⟨q₂, hq₂⟩ := hφ₂_range.symm ▸ hx'B
    have hσ₁ : q₁.1.1 = x'.1 := by
      have h1 := congrArg Prod.fst hq₁
      rwa [hφ₁_pp q₁] at h1
    have hσ₂ : q₂.1.1 = x'.1 := by
      have h1 := congrArg Prod.fst hq₂
      rw [hφ₂_pp q₂, hf_pp ⟨x', hx'A⟩] at h1
      exact h1
    let γ : ℕ → ℕ := Descriptive.baireProdHomeomorph (q₁.1.2, q₂.1.2)
    have hπ₁_eq : π₁ (x'.1, γ) = q₁.1 :=
      Prod.ext hσ₁.symm (funext fun i ↦ by simp [π₁, γ])
    have hπ₂_eq : π₂ (x'.1, γ) = q₂.1 :=
      Prod.ext hσ₂.symm (funext fun i ↦ by simp [π₂, γ])
    have hD_mem : (x'.1, γ) ∈ D :=
      ⟨by rw [Set.mem_preimage, hπ₁_eq]; exact q₁.2,
       by rw [Set.mem_preimage, hπ₂_eq]; exact q₂.2⟩
    have hE_mem : (⟨(x'.1, γ), hD_mem⟩ : D) ∈ E := by
      have hsub₁ : (⟨π₁ (x'.1, γ), hD_mem.1⟩ : C₁) = q₁ := Subtype.ext hπ₁_eq
      have hsub₂ : (⟨π₂ (x'.1, γ), hD_mem.2⟩ : C₂) = q₂ := Subtype.ext hπ₂_eq
      change (f ⟨φ₁ ⟨π₁ (x'.1, γ), hD_mem.1⟩, _⟩).2 = (φ₂ ⟨π₂ (x'.1, γ), hD_mem.2⟩).2
      rw [hsub₁, hsub₂]
      have ha_eq : (⟨φ₁ q₁, hφ₁_range ▸ Set.mem_range_self q₁⟩ : A) = ⟨x', hx'A⟩ :=
        Subtype.ext hq₁
      rw [ha_eq, hq₂]
    have hC_mem : (x'.1, γ) ∈ C := ⟨⟨(x'.1, γ), hD_mem⟩, hE_mem, rfl⟩
    refine ⟨(x'.1, γ), hC_mem, ?_⟩
    have hsub₁ : (⟨π₁ (x'.1, γ), (hmemD ⟨(x'.1, γ), hC_mem⟩).1⟩ : C₁) = q₁ :=
      Subtype.ext hπ₁_eq
    change φ₁ ⟨π₁ (x'.1, γ), (hmemD ⟨(x'.1, γ), hC_mem⟩).1⟩ = x'
    rw [hsub₁]
    exact hq₁

/-- **Image under a continuous parameter-preserving map** (total map restricted to `A`): if `A`
has uniformly analytic sections and `f : (ℕ → K) × X → (ℕ → K) × Y` is continuous and parameter
preserving on `A`, then `f '' A` has uniformly analytic sections. -/
theorem HasUniformlyAnalyticSections.image_of_continuousOn {K X Y : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set ((ℕ → K) × X)} (hA : HasUniformlyAnalyticSections A)
    {f : (ℕ → K) × X → (ℕ → K) × Y} (hf_cont : ContinuousOn f A)
    (hf_pp : ∀ p ∈ A, (f p).1 = p.1) :
    HasUniformlyAnalyticSections (f '' A) := by
  rw [← Set.range_domRestrict f A]
  exact hA.image_subtype (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    (isParameterPreserving_domRestrict_iff.mpr hf_pp)

/-- **Preimage under a continuous parameter-preserving map** (total map restricted to `A`): if
`Y` is Hausdorff, `A` and `B` have uniformly analytic sections, and
`f : (ℕ → K) × X → (ℕ → K) × Y` is continuous and parameter preserving on `A`, then `A ∩ f ⁻¹' B`
has uniformly analytic sections. -/
theorem HasUniformlyAnalyticSections.inter_preimage {K X Y : Type*}
    [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {A : Set ((ℕ → K) × X)} {B : Set ((ℕ → K) × Y)}
    (hA : HasUniformlyAnalyticSections A) (hB : HasUniformlyAnalyticSections B)
    {f : (ℕ → K) × X → (ℕ → K) × Y} (hf_cont : ContinuousOn f A)
    (hf_pp : ∀ p ∈ A, (f p).1 = p.1) :
    HasUniformlyAnalyticSections (A ∩ f ⁻¹' B) := by
  have hEq : Subtype.val '' ((A.domRestrict f) ⁻¹' B) = A ∩ f ⁻¹' B := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
    exact ⟨fun ⟨y, hyA, hyB, hyx⟩ ↦ hyx ▸ ⟨hyA, hyB⟩, fun ⟨hxA, hxB⟩ ↦ ⟨x, hxA, hxB, rfl⟩⟩
  rw [← hEq]
  exact hA.preimage_subtype hB (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    (isParameterPreserving_domRestrict_iff.mpr hf_pp)

end ClosureFunctions

/-! ### Proposition 1.3: Localized Unions Over Word Cylinders -/

section LocalizedUnions

private lemma eq_of_mem_wordCylinder_of_length_eq {K : Type*} {σ : ℕ → K} {s₁ s₂ : List K}
    (h₁ : σ ∈ PiNat.wordCylinder s₁) (h₂ : σ ∈ PiNat.wordCylinder s₂)
    (hlen : s₁.length = s₂.length) : s₁ = s₂ := by
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder h₁ h₂ with h | h
  · exact h.eq_of_length_le hlen.ge
  · exact (h.eq_of_length_le hlen.le).symm

private lemma hasUniformlyAnalyticSections_iUnion_fixed_length {K X : Type*}
    [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X]
    {A : List K → Set ((ℕ → K) × X)}
    (hsub : ∀ s, A s ⊆ PiNat.wordCylinder s ×ˢ (Set.univ : Set X))
    (hA : ∀ s, HasUniformlyAnalyticSections (A s)) (n : ℕ) :
    HasUniformlyAnalyticSections (⋃ s : {s : List K // s.length = n}, A s.1) := by
  classical
  choose C hC φ hφ_cont hφ_pp hφ_range using hA
  have hC_sub : ∀ (s : List K) (p : C s), p.1.1 ∈ PiNat.wordCylinder s := by
    intro s p
    have hpA : φ s p ∈ A s := hφ_range s ▸ Set.mem_range_self p
    have hp_cyl : (φ s p).1 ∈ PiNat.wordCylinder s := (hsub s hpA).1
    rwa [hφ_pp s p] at hp_cyl
  let Cn : Set ((ℕ → K) × (ℕ → ℕ)) := ⋃ s : {s : List K // s.length = n}, C s.1
  have hCn : IsClosed Cn := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨σ, α⟩ hnot
    let s₀ : List K := (PiNat.res σ n).reverse
    have hs₀_len : s₀.length = n := by simp [s₀]
    have hσ_s₀ : σ ∈ PiNat.wordCylinder s₀ := by
      rw [PiNat.wordCylinder_reverse_res]
      exact PiNat.self_mem_cylinder σ n
    have hnot_s₀ : (σ, α) ∉ C s₀ := fun h ↦
      hnot (Set.mem_iUnion.mpr ⟨⟨s₀, hs₀_len⟩, h⟩)
    let U : Set ((ℕ → K) × (ℕ → ℕ)) :=
      (PiNat.wordCylinder s₀ ×ˢ (Set.univ : Set (ℕ → ℕ))) ∩ (C s₀)ᶜ
    have hUo : IsOpen U :=
      ((PiNat.isOpen_wordCylinder s₀).prod isOpen_univ).inter (hC s₀).isOpen_compl
    have hmemU : (σ, α) ∈ U := ⟨⟨hσ_s₀, trivial⟩, hnot_s₀⟩
    refine Filter.mem_of_superset (hUo.mem_nhds hmemU) ?_
    rintro ⟨τ, β⟩ ⟨⟨hτ_s₀, _⟩, hnot_Cs₀⟩ hmemCn
    obtain ⟨⟨s, hs_len⟩, hmemCs⟩ := Set.mem_iUnion.mp hmemCn
    have hτ_s : τ ∈ PiNat.wordCylinder s := hC_sub s ⟨(τ, β), hmemCs⟩
    have hs_eq : s = s₀ :=
      eq_of_mem_wordCylinder_of_length_eq hτ_s hτ_s₀ (hs_len.trans hs₀_len.symm)
    subst hs_eq
    exact hnot_Cs₀ hmemCs
  have hmem_res : ∀ p : Cn, p.1 ∈ C (PiNat.res p.1.1 n).reverse := by
    intro p
    obtain ⟨⟨s, hs_len⟩, hpCs⟩ := Set.mem_iUnion.mp p.2
    have hp_s : p.1.1 ∈ PiNat.wordCylinder s := hC_sub s ⟨p.1, hpCs⟩
    have hp_res : p.1.1 ∈ PiNat.wordCylinder (PiNat.res p.1.1 n).reverse := by
      rw [PiNat.wordCylinder_reverse_res]
      exact PiNat.self_mem_cylinder p.1.1 n
    have hres_len : ((PiNat.res p.1.1 n).reverse).length = n := by simp
    have hs_eq : s = (PiNat.res p.1.1 n).reverse :=
      eq_of_mem_wordCylinder_of_length_eq hp_s hp_res (hs_len.trans hres_len.symm)
    rwa [← hs_eq]
  let φn : Cn → (ℕ → K) × X :=
    fun p ↦ φ (PiNat.res p.1.1 n).reverse ⟨p.1, hmem_res p⟩
  have hφn_eq : ∀ (p : Cn) (s : List K) (hs : (PiNat.res p.1.1 n).reverse = s),
      φn p = φ s ⟨p.1, hs ▸ hmem_res p⟩ := by
    intro p s hs
    subst hs
    rfl
  refine ⟨Cn, hCn, φn, continuous_iff_continuousAt.mpr fun p ↦ ?_,
    fun p ↦ hφ_pp (PiNat.res p.1.1 n).reverse _, ?_⟩
  · set s₀ : List K := (PiNat.res p.1.1 n).reverse
    have hs₀_len : s₀.length = n := by simp [s₀]
    let V : Set Cn := {q : Cn | q.1.1 ∈ PiNat.wordCylinder s₀}
    have hVo : IsOpen V :=
      (PiNat.isOpen_wordCylinder s₀).preimage (continuous_fst.comp continuous_subtype_val)
    have hpV : p ∈ V := by
      change p.1.1 ∈ PiNat.wordCylinder (PiNat.res p.1.1 n).reverse
      rw [PiNat.wordCylinder_reverse_res]
      exact PiNat.self_mem_cylinder p.1.1 n
    have hq_res : ∀ q : V, (PiNat.res q.1.1.1 n).reverse = s₀ := by
      intro q
      have hq1 : q.1.1.1 ∈ PiNat.wordCylinder (PiNat.res q.1.1.1 n).reverse := by
        rw [PiNat.wordCylinder_reverse_res]
        exact PiNat.self_mem_cylinder q.1.1.1 n
      exact eq_of_mem_wordCylinder_of_length_eq hq1 q.2 (by simpa using hs₀_len.symm)
    let ψ : V → C s₀ := fun q ↦ ⟨q.1.1, hq_res q ▸ hmem_res q.1⟩
    have hψ : Continuous ψ :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hcomp : φn ∘ (Subtype.val : V → Cn) = (φ s₀) ∘ ψ :=
      funext fun q ↦ hφn_eq q.1 s₀ (hq_res q)
    have hAt : ContinuousAt (φn ∘ (Subtype.val : V → Cn)) ⟨p, hpV⟩ := by
      rw [hcomp]
      exact (hφ_cont s₀).continuousAt.comp hψ.continuousAt
    exact (hVo.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨p, hpV⟩)).mp hAt
  · ext x
    simp only [Set.mem_range, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨p, hpCn, rfl⟩
      refine ⟨(PiNat.res p.1 n).reverse, by simp, ?_⟩
      exact hφ_range (PiNat.res p.1 n).reverse ▸ Set.mem_range_self _
    · rintro ⟨s, hs_len, hxA⟩
      obtain ⟨q, rfl⟩ := (hφ_range s).symm ▸ hxA
      have hqCn : q.1 ∈ Cn := Set.mem_iUnion.mpr ⟨⟨s, hs_len⟩, q.2⟩
      have hq_res : (PiNat.res q.1.1 n).reverse = s := by
        have hq1 : q.1.1 ∈ PiNat.wordCylinder (PiNat.res q.1.1 n).reverse := by
          rw [PiNat.wordCylinder_reverse_res]
          exact PiNat.self_mem_cylinder q.1.1 n
        exact eq_of_mem_wordCylinder_of_length_eq hq1 (hC_sub s q) (by simpa using hs_len.symm)
      refine ⟨q.1, hqCn, ?_⟩
      rw [hφn_eq ⟨q.1, hqCn⟩ s hq_res]

/-- **Localized union closure**: if `K` is discrete and `A : List K → Set ((ℕ → K) × X)` is a
family of sets with uniformly analytic sections such that `A s ⊆ PiNat.wordCylinder s ×ˢ Set.univ`
for every `s : List K`, then `⋃ s, A s` has uniformly analytic sections. -/
theorem HasUniformlyAnalyticSections.iUnion_of_subset_wordCylinder_prod {K X : Type*}
    [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X]
    {A : List K → Set ((ℕ → K) × X)}
    (hsub : ∀ s, A s ⊆ PiNat.wordCylinder s ×ˢ (Set.univ : Set X))
    (hA : ∀ s, HasUniformlyAnalyticSections (A s)) :
    HasUniformlyAnalyticSections (⋃ s, A s) := by
  have hEq : (⋃ s : List K, A s) = ⋃ n : ℕ, ⋃ s : {s : List K // s.length = n}, A s.1 := by
    ext x
    simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨s, hxs⟩ ↦ ⟨s.length, s, rfl, hxs⟩, fun ⟨_, s, _, hxs⟩ ↦ ⟨s, hxs⟩⟩
  rw [hEq]
  exact HasUniformlyAnalyticSections.iUnion_nat
    (hasUniformlyAnalyticSections_iUnion_fixed_length hsub hA)

end LocalizedUnions

/-! ### Proposition 1.4: Quasi-Borel Subsets of `(ℕ → K) × (ℕ → ℕ)` -/

section QuasiBorelPullback

private lemma prod_wordCylinder_basis_mem_open {K : Type*} [TopologicalSpace K]
    [DiscreteTopology K] {U : Set ((ℕ → K) × (ℕ → ℕ))} (hU : IsOpen U)
    {p : (ℕ → K) × (ℕ → ℕ)} (hp : p ∈ U) :
    ∃ (s : List K) (t : List ℕ),
      p ∈ PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t ∧
      PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t ⊆ U := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hp₁, hp₂, hVsub⟩ := isOpen_prod_iff.mp hU p.1 p.2 hp
  obtain ⟨_, ⟨s, rfl⟩, hps, hsV⟩ :=
    (PiNat.isTopologicalBasis_wordCylinder K).exists_subset_of_mem_open hp₁ hV₁
  obtain ⟨_, ⟨t, rfl⟩, hpt, htV⟩ :=
    (PiNat.isTopologicalBasis_wordCylinder ℕ).exists_subset_of_mem_open hp₂ hV₂
  exact ⟨s, t, ⟨hps, hpt⟩, (Set.prod_mono hsV htV).trans hVsub⟩

private lemma hasUniformlyAnalyticSections_isOpen_piNat {K : Type*} [TopologicalSpace K]
    [DiscreteTopology K] {U : Set ((ℕ → K) × (ℕ → ℕ))} (hU : IsOpen U) :
    HasUniformlyAnalyticSections U := by
  classical
  let F : List ℕ → List K → Set ((ℕ → K) × (ℕ → ℕ)) := fun t s ↦
    if PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t ⊆ U
    then PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t
    else ∅
  have hEq : U = ⋃ t : List ℕ, ⋃ s : List K, F t s := by
    ext p
    simp only [Set.mem_iUnion, F]
    constructor
    · intro hp
      obtain ⟨s, t, hps, hsub⟩ := prod_wordCylinder_basis_mem_open hU hp
      exact ⟨t, s, by simpa [hsub] using hps⟩
    · rintro ⟨t, s, hpt⟩
      split_ifs at hpt with hsub
      · exact hsub hpt
      · exact False.elim hpt
  rw [hEq]
  refine HasUniformlyAnalyticSections.iUnion fun t ↦ ?_
  refine HasUniformlyAnalyticSections.iUnion_of_subset_wordCylinder_prod (fun s ↦ ?_) (fun s ↦ ?_)
  · dsimp only [F]
    split_ifs
    · exact Set.prod_mono Subset.rfl (Set.subset_univ _)
    · exact Set.empty_subset _
  · dsimp only [F]
    split_ifs
    · exact hasUniformlyAnalyticSections_wordCylinder_prod s t
    · exact hasUniformlyAnalyticSections_empty

private lemma hasUniformlyAnalyticSections_iUnion_of_subset_pairwiseDisjoint_isOpen
    {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    {I : Type*} {U E : I → Set ((ℕ → K) × (ℕ → ℕ))}
    (hUo : ∀ i, IsOpen (U i)) (hUd : Pairwise (Disjoint on U))
    (hEU : ∀ i, E i ⊆ U i) (hE : ∀ i, HasUniformlyAnalyticSections (E i)) :
    HasUniformlyAnalyticSections (⋃ i, E i) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · have hEmpty : (⋃ i, E i) = ∅ := Set.eq_empty_of_isEmpty _
    rw [hEmpty]
    exact hasUniformlyAnalyticSections_empty
  · let J : List ℕ → List K → Type _ := fun t s ↦
      {i : I // PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t ⊆ U i}
    have hJ_sub : ∀ t s, Subsingleton (J t s) := by
      intro t s
      refine ⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ ?_⟩
      by_contra hne
      have hne' : i₁ ≠ i₂ := fun h ↦ hne (Subtype.ext h)
      obtain ⟨σ, hσ⟩ := PiNat.wordCylinder_nonempty s
      obtain ⟨α, hα⟩ := PiNat.wordCylinder_nonempty t
      exact Set.disjoint_left.mp (hUd hne')
        (hi₁ (Set.mk_mem_prod hσ hα)) (hi₂ (Set.mk_mem_prod hσ hα))
    let G : List ℕ → List K → Set ((ℕ → K) × (ℕ → ℕ)) := fun t s ↦
      ⋃ j : J t s, E j.1 ∩ (PiNat.wordCylinder s ×ˢ PiNat.wordCylinder t)
    have hEq : (⋃ i, E i) = ⋃ t : List ℕ, ⋃ s : List K, G t s := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_inter_iff, G]
      constructor
      · rintro ⟨i, hpi⟩
        obtain ⟨s, t, hpst, hsub⟩ := prod_wordCylinder_basis_mem_open (hUo i) (hEU i hpi)
        exact ⟨t, s, ⟨i, hsub⟩, hpi, hpst⟩
      · rintro ⟨t, s, ⟨i, _⟩, hpi, _⟩
        exact ⟨i, hpi⟩
    rw [hEq]
    refine HasUniformlyAnalyticSections.iUnion fun t ↦ ?_
    refine HasUniformlyAnalyticSections.iUnion_of_subset_wordCylinder_prod (fun s ↦ ?_) (fun s ↦ ?_)
    · exact Set.iUnion_subset fun _ ↦
        Set.inter_subset_right.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
    · have _ : Subsingleton (J t s) := hJ_sub t s
      exact HasUniformlyAnalyticSections.iUnion fun j ↦
        (hE j.1).inter (hasUniformlyAnalyticSections_wordCylinder_prod s t)

/-- **Quasi-Borel subsets of `(ℕ → K) × (ℕ → ℕ)` have uniformly analytic sections**: for any
discrete topological space `K`, every quasi-Borel subset of `(ℕ → K) × (ℕ → ℕ)` has uniformly
analytic sections. -/
theorem HasUniformlyAnalyticSections.of_isQuasiBorel_piNat {K : Type*} [TopologicalSpace K]
    [DiscreteTopology K] {B : Set ((ℕ → K) × (ℕ → ℕ))} (hB : Descriptive.IsQuasiBorel B) :
    HasUniformlyAnalyticSections B := by
  suffices h : HasUniformlyAnalyticSections B ∧ HasUniformlyAnalyticSections Bᶜ from h.1
  induction hB with
  | @isOpen U hU =>
    exact ⟨hasUniformlyAnalyticSections_isOpen_piNat hU,
      hasUniformlyAnalyticSections_of_isClosed_piNat hU.isClosed_compl⟩
  | compl _ ih =>
    exact ⟨ih.2, by simpa only [compl_compl] using ih.1⟩
  | @iUnion_nat A _ ih =>
    refine ⟨HasUniformlyAnalyticSections.iUnion_nat (fun n ↦ (ih n).1), ?_⟩
    rw [Set.compl_iUnion]
    exact HasUniformlyAnalyticSections.iInter_nat (fun n ↦ (ih n).2)
  | @sUnion_openSeparated 𝒜 hsep _ ih =>
    obtain ⟨U, hUo, hUd, hAU⟩ := Descriptive.isOpenSeparated_iff.mp hsep
    refine ⟨?_, ?_⟩
    · rw [Set.sUnion_eq_iUnion]
      exact hasUniformlyAnalyticSections_iUnion_of_subset_pairwiseDisjoint_isOpen
        hUo hUd hAU (fun A ↦ (ih A.1 A.2).1)
    · have hCompl : (⋃₀ 𝒜)ᶜ = (⋃ A : 𝒜, U A)ᶜ ∪ (⋃ A : 𝒜, U A \ A.1) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_union, Set.mem_iUnion,
          Set.mem_sdiff, Subtype.exists, not_exists, not_and]
        constructor
        · intro hx
          by_cases hxU : ∃ A, ∃ hA : A ∈ 𝒜, x ∈ U ⟨A, hA⟩
          · obtain ⟨A, hA, hxUA⟩ := hxU
            exact Or.inr ⟨A, hA, hxUA, hx A hA⟩
          · push Not at hxU
            exact Or.inl hxU
        · rintro (hxNotU | ⟨A, hA, hxUA, hxNotA⟩) B hB hxB
          · exact hxNotU B hB (hAU ⟨B, hB⟩ hxB)
          · have hBA : (⟨B, hB⟩ : 𝒜) = ⟨A, hA⟩ := by
              by_contra hne
              exact Set.disjoint_left.mp (hUd hne) (hAU ⟨B, hB⟩ hxB) hxUA
            have hEq : B = A := congrArg Subtype.val hBA
            subst hEq
            exact hxNotA hxB
      rw [hCompl]
      refine HasUniformlyAnalyticSections.union
        (hasUniformlyAnalyticSections_of_isClosed_piNat (isOpen_iUnion hUo).isClosed_compl) ?_
      refine hasUniformlyAnalyticSections_iUnion_of_subset_pairwiseDisjoint_isOpen
        hUo hUd (fun _ ↦ Set.sdiff_subset) (fun A ↦ ?_)
      rw [Set.sdiff_eq]
      exact (hasUniformlyAnalyticSections_isOpen_piNat (hUo A)).inter (ih A.1 A.2).2

end QuasiBorelPullback

/-! ### Proposition 1.5: Relatively Quasi-Borel Subsets -/

section RelativeQuasiBorel

private lemma pseudoMetrizableSpace_piNat_prod (K : Type*) [TopologicalSpace K]
    [DiscreteTopology K] :
    PseudoMetrizableSpace ((ℕ → K) × (ℕ → ℕ)) := by
  let _ : MetricSpace (ℕ → K) := PiNat.invFirstDiffMetricSpace K
  let _ : MetricSpace (ℕ → ℕ) := PiNat.invFirstDiffMetricSpace ℕ
  infer_instance

/-- **Relatively quasi-Borel subsets preserve uniformly analytic sections**: if `K` is discrete,
`A ⊆ (ℕ → K) × X` has uniformly analytic sections, and `B ⊆ A` is relatively quasi-Borel in `A`,
then `Subtype.val '' B` has uniformly analytic sections. -/
theorem HasUniformlyAnalyticSections.of_isQuasiBorel_subtype {K X : Type*}
    [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X]
    {A : Set ((ℕ → K) × X)} (hA : HasUniformlyAnalyticSections A)
    {B : Set A} (hB : Descriptive.IsQuasiBorel B) :
    HasUniformlyAnalyticSections (Subtype.val '' B) := by
  obtain ⟨C, hC, φ, hφ_cont, hφ_pp, hφ_range⟩ := hA
  let φ' : C → A := fun p ↦ ⟨φ p, hφ_range ▸ Set.mem_range_self p⟩
  have hE : Descriptive.IsQuasiBorel (φ' ⁻¹' B) :=
    hB.preimage (hφ_cont.subtype_mk _)
  have _ : PseudoMetrizableSpace ((ℕ → K) × (ℕ → ℕ)) :=
    pseudoMetrizableSpace_piNat_prod K
  let E' : Set ((ℕ → K) × (ℕ → ℕ)) := Subtype.val '' (φ' ⁻¹' B)
  have hE'_qb : Descriptive.IsQuasiBorel E' := by
    refine Descriptive.IsQuasiBorel.of_isClosed_subset hC (Subtype.coe_image_subset C _) ?_
    rwa [Set.preimage_image_eq _ Subtype.coe_injective]
  have hE'_ua : HasUniformlyAnalyticSections E' :=
    HasUniformlyAnalyticSections.of_isQuasiBorel_piNat hE'_qb
  let f : E' → (ℕ → K) × X := fun p ↦ φ ⟨p.1, Subtype.coe_image_subset C _ p.2⟩
  have hf_cont : Continuous f := hφ_cont.comp (continuous_subtype_val.subtype_mk _)
  have hf_pp : IsParameterPreserving f := fun p ↦ hφ_pp ⟨p.1, _⟩
  have hRange : Set.range f = Subtype.val '' B := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_preimage, Subtype.exists, f, E', φ']
    constructor
    · rintro ⟨p, ⟨q, hqC, hqB, rfl⟩, rfl⟩
      exact ⟨φ ⟨q, hqC⟩, hφ_range ▸ Set.mem_range_self (⟨q, hqC⟩ : C), hqB, rfl⟩
    · rintro ⟨x', hx'A, hx'B, rfl⟩
      obtain ⟨⟨q, hqC⟩, hq⟩ := hφ_range.symm ▸ hx'A
      have hqB : (⟨φ ⟨q, hqC⟩, hφ_range ▸ Set.mem_range_self (⟨q, hqC⟩ : C)⟩ : A) ∈ B := by
        have hsub :
            (⟨φ ⟨q, hqC⟩, hφ_range ▸ Set.mem_range_self (⟨q, hqC⟩ : C)⟩ : A) = ⟨x', hx'A⟩ :=
          Subtype.ext hq
        rwa [hsub]
      exact ⟨q, ⟨q, hqC, hqB, rfl⟩, hq⟩
  rw [← hRange]
  exact hE'_ua.image_subtype hf_cont hf_pp

/-- Intersecting a set with uniformly analytic sections with a quasi-Borel set preserves uniformly
analytic sections. -/
theorem HasUniformlyAnalyticSections.inter_isQuasiBorel {K X : Type*}
    [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X]
    {A : Set ((ℕ → K) × X)} (hA : HasUniformlyAnalyticSections A)
    {Q : Set ((ℕ → K) × X)} (hQ : Descriptive.IsQuasiBorel Q) :
    HasUniformlyAnalyticSections (A ∩ Q) := by
  have hEq : Subtype.val '' ((Subtype.val : A → (ℕ → K) × X) ⁻¹' Q) = A ∩ Q := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_inter_iff]
    exact ⟨fun ⟨y, hyA, hyQ, hyx⟩ ↦ hyx ▸ ⟨hyA, hyQ⟩, fun ⟨hxA, hxQ⟩ ↦ ⟨x, hxA, hxQ, rfl⟩⟩
  rw [← hEq]
  exact hA.of_isQuasiBorel_subtype (hQ.preimage continuous_subtype_val)

/-- For `K = Bool` and the uncountable discrete space `X = Cardinal.Discrete (Cardinal.aleph 1)`,
`(Set.univ : Set (ℕ → Bool)) ×ˢ (Set.univ : Set X)` does not have uniformly analytic sections,
showing that the `ℕ`-Souslin hypothesis on `X` in
`hasUniformlyAnalyticSections_of_isClosed_prod_univ` cannot be dropped. -/
theorem exists_not_hasUniformlyAnalyticSections_univ_prod_univ :
    ¬ HasUniformlyAnalyticSections
      ((Set.univ : Set (ℕ → Bool)) ×ˢ
        (Set.univ : Set (Cardinal.Discrete (Cardinal.aleph 1)))) := by
  rintro ⟨C, _, φ, hφ_cont, hφ_pp, hφ_range⟩
  let X := Cardinal.Discrete (Cardinal.aleph 1)
  let σ₀ : ℕ → Bool := fun _ ↦ false
  let D : Set (ℕ → ℕ) := {α : ℕ → ℕ | (σ₀, α) ∈ C}
  let f : D → X := fun α ↦ (φ ⟨(σ₀, α.1), α.2⟩).2
  have hf_cont : Continuous f :=
    continuous_snd.comp
      (hφ_cont.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _))
  have hf_surj : Function.Surjective f := by
    intro x
    have hx : (σ₀, x) ∈ Set.range φ := hφ_range ▸ ⟨trivial, trivial⟩
    obtain ⟨p, hp⟩ := hx
    have hp1 : p.1.1 = σ₀ := by
      have h1 := congrArg Prod.fst hp
      rw [hφ_pp p] at h1
      exact h1
    have hpD : p.1.2 ∈ D := by
      change (σ₀, p.1.2) ∈ C
      rw [← hp1]
      exact p.2
    refine ⟨⟨p.1.2, hpD⟩, ?_⟩
    have hp_sub : (⟨(σ₀, p.1.2), hpD⟩ : C) = p := Subtype.ext (Prod.ext hp1.symm rfl)
    dsimp only [f]
    rw [hp_sub, hp]
  have _ : TopologicalSpace.SeparableSpace X :=
    hf_surj.denseRange.separableSpace hf_cont
  have hCount : Countable X := by
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense X
    have hs_univ : s = Set.univ :=
      (isClosed_discrete s).closure_eq.symm.trans hs_dense.closure_eq
    have _ : Countable s := hs_cnt.to_subtype
    exact (Equiv.Set.univ X).countable_iff.mp (hs_univ ▸ inferInstance)
  have hle : Cardinal.mk X ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.card_discrete] at hle
  exact (Cardinal.aleph0_lt_aleph_one.not_ge) hle

end RelativeQuasiBorel

end Papers.arxiv_2610_25587
