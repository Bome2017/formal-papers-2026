module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Band.Quotient
public import PaperLib.Algebra.Band.Tower
public import Papers.arxiv_2609_00820.NullLocus

/-!
# Filtered Bands, Krasner Completions, and Filtration Topologies

This module formalizes the filtered-band structures, projective Krasner completions, and
filtration topologies from Section 2.2 of Toshiro Hiranouchi,
*"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **Band filtrations (`BandFiltration`)**: decreasing families
   $\mathcal{U} = (U_i)_{i \in \Lambda}$ of subgroups of `Bˣ` indexed by a preorder `Λ`
   (representing a filtered band when `Λ` is nonempty and directed, and a filtered idyll when
   `[Band.IsIdyll B]`).
2. **Krasner completion (`BandFiltration.KrasnerCompletion`)**: the projective limit
   $\widehat{B}_{\mathcal{U}} = \varprojlim_{i \in \Lambda} B / U_i$ (`U.quotientTower.Limit`),
   projections `U.proj i`, canonical morphism `U.canonicalHom : B →ᵇ U.KrasnerCompletion`,
   functoriality (`U.mapKrasnerCompletion`, `U.equivKrasnerCompletion`, `U.equivTowerLimit`),
   reindexing (`U.reindexOrderIsoEquiv`, `U.reindexCofinalEquiv`), and categorical limit cone
   (`U.limitCone`, `U.limitConeIsLimit`).
3. **Filtration and product topologies (`BandFiltration.orbitSet`, `BandFiltration.topology`,
   `BandFiltration.prodTopology`)**: the orbit neighborhoods $a U_i$, isolation of `0`,
   neighborhood bases, fineness criterion `topology_le_iff_forall_ne_zero`, and uniform-index
   product neighborhood bases on `Fin r → B`.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - `\label{lem:transition}`: `QuotientBand.transition` (`PaperLib.Algebra.Band.Quotient`).
  - `\label{dfn:filtered-band}`: `Papers.arxiv_2609_00820.BandFiltration`,
    `Papers.arxiv_2609_00820.BandFiltration.quotientTower`,
    `Papers.arxiv_2609_00820.BandFiltration.KrasnerCompletion`,
    `Papers.arxiv_2609_00820.BandFiltration.canonicalHom`,
    `Papers.arxiv_2609_00820.BandFiltration.orbitSet`,
    `Papers.arxiv_2609_00820.BandFiltration.topology`,
    `Papers.arxiv_2609_00820.BandFiltration.prodTopology`.
-/

public section

namespace Papers.arxiv_2609_00820

open CategoryTheory
open scoped Band Topology

universe u u' v v' w

section TopologyHelpers

private lemma nhds_induced_bot {X Y : Type*} (f : X → Y) (x : X) :
    @nhds X (TopologicalSpace.induced f ⊥) x = Filter.principal (f ⁻¹' {f x}) := by
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  rw [nhds_induced, nhds_discrete, Filter.comap_pure]

private lemma isOpen_induced_bot {X Y : Type*} (f : X → Y) (s : Set Y) :
    @IsOpen X (TopologicalSpace.induced f ⊥) (f ⁻¹' s) := by
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  exact isOpen_induced (isOpen_discrete s)

private lemma isClosed_of_le_induced_bot {X Y : Type*} [tX : TopologicalSpace X] (f : X → Y)
    (hle : tX ≤ TopologicalSpace.induced f ⊥) (s : Set Y) : IsClosed (f ⁻¹' s) := by
  let _ : TopologicalSpace Y := ⊥
  have _ : DiscreteTopology Y := ⟨rfl⟩
  exact (isClosed_discrete s).preimage (continuous_iff_le_induced.mpr hle)

private lemma nhds_eq_pure_of_isOpen_singleton {X : Type*} [TopologicalSpace X] {x : X}
    (hx : IsOpen {x}) : nhds x = pure x :=
  le_antisymm (Filter.le_pure_iff.mpr (hx.mem_nhds rfl)) (pure_le_nhds x)

private lemma hasBasis_nhds_pi_fin {X ι : Type*} [TopologicalSpace X] {s : X → ι → Set X}
    (hs : ∀ x : X, (nhds x).HasBasis (fun _ : ι ↦ True) (s x)) (r : ℕ) (a : Fin r → X) :
    (nhds a).HasBasis (fun _ : Fin r → ι ↦ True)
      (fun idx ↦ Set.pi Set.univ fun k ↦ s (a k) (idx k)) := by
  refine ⟨fun T ↦ ?_⟩
  rw [nhds_pi, (Filter.hasBasis_pi fun k : Fin r ↦ hs (a k)).mem_iff]
  simp only [true_and]
  refine ⟨fun ⟨⟨_, idx⟩, _, hsub⟩ ↦ ⟨idx, fun b hb ↦ hsub fun k _ ↦ hb k trivial⟩,
    fun ⟨idx, hsub⟩ ↦ ⟨(Set.univ, idx), ⟨Set.finite_univ, fun _ _ ↦ trivial⟩, hsub⟩⟩

end TopologyHelpers

/-- A decreasing filtration $\mathcal{U} = (U_i)_{i \in \Lambda}$ of a band `B` by subgroups of
its unit group `Bˣ`, satisfying $U_j \le U_i$ whenever $i \le j$. When `Λ` is nonempty and
directed (`[IsDirected Λ (· ≤ ·)] [Nonempty Λ]`), `(B, U)` represents a filtered band (and a
filtered idyll when `[Band.IsIdyll B]`). -/
structure BandFiltration (B : Type u) [Band B] (Λ : Type v) [Preorder Λ] where
  /-- Unit subgroup $U_i \le B^\times$ at filtration index `i : Λ`. -/
  subgroup : Λ → Subgroup Bˣ
  /-- Antitonicity $i \le j \implies U_j \le U_i$ of the subgroup family. -/
  antitone' : Antitone subgroup

namespace BandFiltration

section Basic
variable {B : Type u} [Band B] {Λ : Type v} [Preorder Λ]

/-- `FunLike` coercion evaluating `U : BandFiltration B Λ` at `i : Λ` to `U i : Subgroup Bˣ`. -/
instance instFunLike : FunLike (BandFiltration B Λ) Λ (Subgroup Bˣ) where
  coe U := U.subgroup
  coe_injective U₁ U₂ h := by cases U₁; cases U₂; congr

/-- Coercing `U : BandFiltration B Λ` equals `U.subgroup`. -/
@[simp] lemma subgroup_eq_coe (U : BandFiltration B Λ) : U.subgroup = ⇑U := by rfl

/-- Evaluating `BandFiltration.mk subgroup h` recovers `subgroup`. -/
@[simp] lemma coe_mk (subgroup : Λ → Subgroup Bˣ) (h : Antitone subgroup) :
    ⇑(BandFiltration.mk subgroup h) = subgroup := by rfl

/-- Pointwise evaluation of `BandFiltration.mk`. -/
@[simp, grind =] lemma mk_apply (subgroup : Λ → Subgroup Bˣ) (h : Antitone subgroup) (i : Λ) :
    BandFiltration.mk subgroup h i = subgroup i := by rfl

/-- Two filtrations of `B` indexed by `Λ` are equal if they agree at every index `i : Λ`. -/
@[ext] theorem ext {U₁ U₂ : BandFiltration B Λ} (h : ∀ i : Λ, U₁ i = U₂ i) : U₁ = U₂ :=
  DFunLike.ext U₁ U₂ h

/-- Antitonicity of a band filtration: `i ≤ j → U j ≤ U i`. -/
theorem antitone (U : BandFiltration B Λ) ⦃i j : Λ⦄ (hij : i ≤ j) : U j ≤ U i := U.antitone' hij

/-- Pull back a band filtration along an order homomorphism `g : Λ' →o Λ`. -/
@[expose] def comap {Λ' : Type v'} [Preorder Λ'] (U : BandFiltration B Λ) (g : Λ' →o Λ) :
    BandFiltration B Λ' where
  subgroup k := U (g k)
  antitone' _ _ h := U.antitone (g.monotone h)

/-- Pointwise evaluation of `BandFiltration.comap`. -/
@[simp, grind =] lemma comap_apply {Λ' : Type v'} [Preorder Λ'] (U : BandFiltration B Λ)
    (g : Λ' →o Λ) (k : Λ') : U.comap g k = U (g k) := by rfl

end Basic

/-! ### Quotient Tower, Krasner Completion, and Canonical Morphism -/

section KrasnerCompletion
variable {B : Type u} [Band B] {Λ : Type v} [Preorder Λ]

/-- Projective tower $(B / U_i)_{i \in \Lambda}$ of quotient bands associated with
`U : BandFiltration B Λ`, with transition morphisms `QuotientBand.transition (U.antitone hij)`. -/
@[expose] noncomputable def quotientTower (U : BandFiltration B Λ) : BandTower.{v, u} Λ where
  obj i := QuotientBand B (U i)
  map {_ _} hij := QuotientBand.transition (U.antitone hij)
  map_refl i _ := QuotientBand.transition_refl (U i)
  map_comp {_ _ _} hij hjk := QuotientBand.transition_comp (U.antitone hij) (U.antitone hjk)

/-- Objects of `U.quotientTower` are the quotient bands `QuotientBand B (U i)`. -/
@[simp] lemma quotientTower_obj (U : BandFiltration B Λ) (i : Λ) :
    U.quotientTower.obj i = QuotientBand B (U i) := by rfl

/-- Transition morphisms of `U.quotientTower` are `QuotientBand.transition (U.antitone hij)`. -/
@[simp, grind =] lemma quotientTower_map (U : BandFiltration B Λ) {i j : Λ} (hij : i ≤ j) :
    U.quotientTower.map hij = QuotientBand.transition (U.antitone hij) := by rfl

/-- When `B` satisfies `Band.IsIdyll`, every level `U.quotientTower.obj i` satisfies
`Band.IsIdyll`. -/
instance instIsIdyllQuotientTowerObj [Band.IsIdyll B] (U : BandFiltration B Λ) (i : Λ) :
    Band.IsIdyll (U.quotientTower.obj i) :=
  inferInstanceAs (Band.IsIdyll (QuotientBand B (U i)))

/-- The Krasner completion $\widehat{B}_{\mathcal{U}} = \varprojlim_{i \in \Lambda} B / U_i$ of
a band `B` with respect to a filtration `U : BandFiltration B Λ`. -/
abbrev KrasnerCompletion (U : BandFiltration B Λ) : Type (max v u) := U.quotientTower.Limit

/-- Two elements of `U.KrasnerCompletion` are equal if all of their quotient coordinates agree. -/
@[ext] theorem KrasnerCompletion.ext {U : BandFiltration B Λ} {x y : U.KrasnerCompletion}
    (h : ∀ i : Λ, x i = y i) : x = y := BandTower.Limit.ext h

/-- Compatibility of coordinates of `x : U.KrasnerCompletion` with `QuotientBand.transition`. -/
@[simp, grind =] theorem KrasnerCompletion.transition_apply (U : BandFiltration B Λ)
    (x : U.KrasnerCompletion) {i j : Λ} (hij : i ≤ j) :
    QuotientBand.transition (U.antitone hij) (x j) = x i := x.2 hij

end KrasnerCompletion

section KrasnerCompletionAPI
variable {B : Type u} [Band B] {Λ : Type v} [Preorder Λ]

/-- Zero in `U.KrasnerCompletion` evaluates to `0` at every level. -/
@[simp] lemma KrasnerCompletion.zero_apply (U : BandFiltration B Λ) (i : Λ) :
    (0 : U.KrasnerCompletion) i = 0 := BandTower.Limit.zero_apply U.quotientTower i

/-- One in `U.KrasnerCompletion` evaluates to `1` at every level. -/
@[simp] lemma KrasnerCompletion.one_apply (U : BandFiltration B Λ) (i : Λ) :
    (1 : U.KrasnerCompletion) i = 1 := BandTower.Limit.one_apply U.quotientTower i

/-- Multiplication in `U.KrasnerCompletion` is coordinatewise. -/
@[simp, grind =] lemma KrasnerCompletion.mul_apply {U : BandFiltration B Λ}
    (x y : U.KrasnerCompletion) (i : Λ) :
    (x * y) i = x i * y i := BandTower.Limit.mul_apply x y i

/-- Natural-number powers in `U.KrasnerCompletion` are coordinatewise. -/
@[simp, grind =] lemma KrasnerCompletion.pow_apply {U : BandFiltration B Λ}
    (x : U.KrasnerCompletion) (n : ℕ) (i : Λ) :
    (x ^ n) i = x i ^ n := BandTower.Limit.pow_apply x n i

/-- Additive band inversion `Band.addInv` in `U.KrasnerCompletion` is coordinatewise. -/
@[grind =] lemma KrasnerCompletion.addInv_apply {U : BandFiltration B Λ}
    (x : U.KrasnerCompletion) (i : Λ) :
    Band.addInv x i = Band.addInv (x i) :=
  BandTower.addInv_apply x i

/-- Distinguished additive sign `Band.eps` in `U.KrasnerCompletion` is coordinatewise. -/
lemma KrasnerCompletion.eps_apply (U : BandFiltration B Λ) (i : Λ) :
    Band.eps U.KrasnerCompletion i = Band.eps (QuotientBand B (U i)) :=
  BandTower.eps_apply U.quotientTower i

/-- Canonical level-`i` band projection $\pi_i : \widehat{B}_{\mathcal{U}} \to B / U_i$. -/
noncomputable def proj (U : BandFiltration B Λ) (i : Λ) :
    U.KrasnerCompletion →ᵇ QuotientBand B (U i) := U.quotientTower.proj i

/-- Unfolding lemma for `BandFiltration.proj`. -/
lemma proj_def (U : BandFiltration B Λ) (i : Λ) : U.proj i = U.quotientTower.proj i := by rfl

/-- Pointwise evaluation of `BandFiltration.proj`. -/
@[simp, grind =] lemma proj_apply (U : BandFiltration B Λ) (i : Λ) (x : U.KrasnerCompletion) :
    U.proj i x = x i := by
  dsimp only [proj]
  exact BandTower.proj_apply U.quotientTower i x

/-- Compatibility of canonical projections with subgroup-inclusion transition morphisms. -/
@[simp] theorem transition_comp_proj (U : BandFiltration B Λ) {i j : Λ} (hij : i ≤ j) :
    (QuotientBand.transition (U.antitone hij)).comp (U.proj j) = U.proj i :=
  U.quotientTower.map_comp_proj hij

/-- A pointed formal sum in `U.KrasnerCompletion` lies in `Band.nullIdeal` iff its projection to
`QuotientBand B (U i)` lies in `Band.nullIdeal` at every index `i : Λ`. -/
@[grind =] theorem mem_nullIdeal_krasnerCompletion_iff {U : BandFiltration B Λ}
    {s : PointedFormalSum U.KrasnerCompletion} :
    s ∈ Band.nullIdeal U.KrasnerCompletion ↔ ∀ i : Λ,
      PointedFormalSum.map (U.proj i).toMonoidWithZeroHom s ∈
        Band.nullIdeal (QuotientBand B (U i)) :=
  BandTower.mem_nullIdeal_iff

/-- A finite family in `U.KrasnerCompletion` is null iff its coordinate projections are null in
`QuotientBand B (U i)` for every `i : Λ`. -/
theorem isNullFamily_krasnerCompletion_iff (U : BandFiltration B Λ) {ι : Type*}
    (s : Finset ι) (x : ι → U.KrasnerCompletion) :
    Band.IsNullFamily s x ↔ ∀ i : Λ, Band.IsNullFamily s (fun k ↦ x k i) :=
  BandTower.isNullFamily_iff s x

/-- Universal lift `C →ᵇ U.KrasnerCompletion` of a transition-compatible family of band morphisms
`f : ∀ i : Λ, C →ᵇ QuotientBand B (U i)`. -/
noncomputable def lift (U : BandFiltration B Λ) {C : Type w} [Band C]
    (f : ∀ i : Λ, C →ᵇ QuotientBand B (U i))
    (hf : ∀ ⦃i j : Λ⦄ (hij : i ≤ j),
      (QuotientBand.transition (U.antitone hij)).comp (f j) = f i) :
    C →ᵇ U.KrasnerCompletion := U.quotientTower.lift f hf

/-- Pointwise evaluation of `BandFiltration.lift`. -/
@[simp, grind =] lemma lift_apply (U : BandFiltration B Λ) {C : Type w} [Band C]
    (f : ∀ i : Λ, C →ᵇ QuotientBand B (U i))
    (hf : ∀ ⦃i j : Λ⦄ (hij : i ≤ j),
      (QuotientBand.transition (U.antitone hij)).comp (f j) = f i) (c : C) (i : Λ) :
    U.lift f hf c i = f i c := by
  dsimp only [lift]
  exact U.quotientTower.lift_apply f hf c i

/-- Composition of `BandFiltration.proj` with `BandFiltration.lift`. -/
@[simp] lemma proj_comp_lift (U : BandFiltration B Λ) {C : Type w} [Band C]
    (f : ∀ i : Λ, C →ᵇ QuotientBand B (U i))
    (hf : ∀ ⦃i j : Λ⦄ (hij : i ≤ j),
      (QuotientBand.transition (U.antitone hij)).comp (f j) = f i) (i : Λ) :
    (U.proj i).comp (U.lift f hf) = f i := by
  dsimp only [proj, lift]
  exact U.quotientTower.proj_comp_lift f hf i

/-- Two band morphisms into `U.KrasnerCompletion` are equal if all projections `(U.proj i).comp _`
agree. -/
@[ext] theorem hom_ext {U : BandFiltration B Λ} {C : Type w} [Band C]
    {g₁ g₂ : C →ᵇ U.KrasnerCompletion}
    (h : ∀ i : Λ, (U.proj i).comp g₁ = (U.proj i).comp g₂) : g₁ = g₂ := BandTower.hom_ext h

/-- Canonical band morphism $\eta_B : B \to \widehat{B}_{\mathcal{U}}$ sending `a : B` to the
compatible family `(QuotientBand.mk (U i) a)_i`. -/
noncomputable def canonicalHom (U : BandFiltration B Λ) : B →ᵇ U.KrasnerCompletion :=
  U.lift (fun i ↦ QuotientBand.mkBandHom (U i)) fun _ _ hij ↦
    QuotientBand.transition_comp_mkBandHom (U.antitone hij)

/-- Unfolding lemma for `BandFiltration.canonicalHom`. -/
lemma canonicalHom_def (U : BandFiltration B Λ) :
    U.canonicalHom = U.lift (fun i ↦ QuotientBand.mkBandHom (U i)) (fun _ _ hij ↦
      QuotientBand.transition_comp_mkBandHom (U.antitone hij)) := by rfl

/-- Pointwise evaluation of `BandFiltration.canonicalHom`. -/
@[simp, grind =] theorem canonicalHom_apply (U : BandFiltration B Λ) (a : B) (i : Λ) :
    U.canonicalHom a i = QuotientBand.mk (U i) a := by
  rw [canonicalHom_def, lift_apply, QuotientBand.mkBandHom_apply]

/-- Composition of `U.proj i` with `U.canonicalHom` equals `QuotientBand.mkBandHom (U i)`. -/
@[simp] theorem proj_comp_canonicalHom (U : BandFiltration B Λ) (i : Λ) :
    (U.proj i).comp U.canonicalHom = QuotientBand.mkBandHom (U i) := by
  rw [canonicalHom_def, proj_comp_lift]

/-- Two elements of `B` have the same image under `U.canonicalHom` iff they agree in
`QuotientBand B (U i)` for every `i : Λ`. -/
theorem canonicalHom_eq_iff (U : BandFiltration B Λ) {a b : B} :
    U.canonicalHom a = U.canonicalHom b ↔
      ∀ i : Λ, QuotientBand.mk (U i) a = QuotientBand.mk (U i) b := by
  refine ⟨fun h i ↦ ?_, fun h ↦ KrasnerCompletion.ext fun i ↦ ?_⟩
  · have hi : U.canonicalHom a i = U.canonicalHom b i := congrArg (fun x ↦ x i) h
    rwa [canonicalHom_apply, canonicalHom_apply] at hi
  · rw [canonicalHom_apply, canonicalHom_apply]
    exact h i

/-- Tautological band equivalence identifying `U.KrasnerCompletion` with `U.quotientTower.Limit`.
-/
noncomputable def krasnerCompletionEquivTowerLimit (U : BandFiltration B Λ) :
    U.KrasnerCompletion ≃ᵇ U.quotientTower.Limit := BandEquiv.refl U.quotientTower.Limit

/-- Forward evaluation of `krasnerCompletionEquivTowerLimit`. -/
@[simp, grind =] lemma krasnerCompletionEquivTowerLimit_apply (U : BandFiltration B Λ)
    (x : U.KrasnerCompletion) (i : Λ) :
    U.krasnerCompletionEquivTowerLimit x i = x i := by
  rw [krasnerCompletionEquivTowerLimit, BandEquiv.refl_apply]

/-- Inverse evaluation of `krasnerCompletionEquivTowerLimit`. -/
@[simp, grind =] lemma krasnerCompletionEquivTowerLimit_symm_apply (U : BandFiltration B Λ)
    (x : U.quotientTower.Limit) (i : Λ) :
    U.krasnerCompletionEquivTowerLimit.symm x i = x i := by
  rw [krasnerCompletionEquivTowerLimit]; rfl

/-- Canonical band equivalence between `U.KrasnerCompletion` and categorical sections of
`U.quotientTower.diagram`. -/
noncomputable def krasnerCompletionEquivSections (U : BandFiltration B Λ) :
    U.KrasnerCompletion ≃ᵇ BandCat.Sections U.quotientTower.diagram :=
  U.quotientTower.limitBandEquivSections

/-- Induced morphism `U.KrasnerCompletion →ᵇ V.KrasnerCompletion` from a transition-compatible
family of quotient-band morphisms `φ : ∀ i : Λ, QuotientBand B (U i) →ᵇ QuotientBand C (V i)`. -/
noncomputable def mapKrasnerCompletion {C : Type u'} [Band C] (U : BandFiltration B Λ)
    (V : BandFiltration C Λ) (φ : ∀ i : Λ, QuotientBand B (U i) →ᵇ QuotientBand C (V i))
    (hφ : ∀ ⦃i j : Λ⦄ (hij : i ≤ j),
      (QuotientBand.transition (V.antitone hij)).comp (φ j) =
        (φ i).comp (QuotientBand.transition (U.antitone hij))) :
    U.KrasnerCompletion →ᵇ V.KrasnerCompletion :=
  BandTower.mapLimit (S₁ := U.quotientTower) (S₂ := V.quotientTower) φ hφ

/-- Pointwise evaluation of `BandFiltration.mapKrasnerCompletion`. -/
@[simp, grind =] lemma mapKrasnerCompletion_apply {C : Type u'} [Band C] (U : BandFiltration B Λ)
    (V : BandFiltration C Λ) (φ : ∀ i : Λ, QuotientBand B (U i) →ᵇ QuotientBand C (V i))
    (hφ : ∀ ⦃i j : Λ⦄ (hij : i ≤ j),
      (QuotientBand.transition (V.antitone hij)).comp (φ j) =
        (φ i).comp (QuotientBand.transition (U.antitone hij)))
    (x : U.KrasnerCompletion) (i : Λ) : U.mapKrasnerCompletion V φ hφ x i = φ i (x i) := by
  dsimp only [mapKrasnerCompletion]
  exact BandTower.mapLimit_apply (S₁ := U.quotientTower) (S₂ := V.quotientTower) φ hφ x i

/-- If every levelwise morphism `φ i` is injective, then `U.mapKrasnerCompletion V φ hφ` is
injective. -/
theorem mapKrasnerCompletion_injective {C : Type u'} [Band C] {U : BandFiltration B Λ}
    {V : BandFiltration C Λ} {φ : ∀ i : Λ, QuotientBand B (U i) →ᵇ QuotientBand C (V i)}
    {hφ : ∀ ⦃i j : Λ⦄ (hij : i ≤ j),
      (QuotientBand.transition (V.antitone hij)).comp (φ j) =
        (φ i).comp (QuotientBand.transition (U.antitone hij))}
    (hinj : ∀ i : Λ, Function.Injective (φ i)) :
    Function.Injective (U.mapKrasnerCompletion V φ hφ) :=
  BandTower.mapLimit_injective (S₁ := U.quotientTower) (S₂ := V.quotientTower) hinj

/-- If every levelwise morphism `φ i` reflects null relations, then `U.mapKrasnerCompletion V φ hφ`
reflects null relations. -/
theorem mapKrasnerCompletion_reflectsNull {C : Type u'} [Band C] {U : BandFiltration B Λ}
    {V : BandFiltration C Λ} {φ : ∀ i : Λ, QuotientBand B (U i) →ᵇ QuotientBand C (V i)}
    {hφ : ∀ ⦃i j : Λ⦄ (hij : i ≤ j),
      (QuotientBand.transition (V.antitone hij)).comp (φ j) =
        (φ i).comp (QuotientBand.transition (U.antitone hij))}
    (hrefl : ∀ i : Λ, (φ i).ReflectsNull) : (U.mapKrasnerCompletion V φ hφ).ReflectsNull :=
  BandTower.mapLimit_reflectsNull (S₁ := U.quotientTower) (S₂ := V.quotientTower) hrefl

/-- Induced band equivalence `U.KrasnerCompletion ≃ᵇ V.KrasnerCompletion` from compatible
finite-level equivalences `e : ∀ i : Λ, QuotientBand B (U i) ≃ᵇ QuotientBand C (V i)`. -/
noncomputable def equivKrasnerCompletion {C : Type u'} [Band C] (U : BandFiltration B Λ)
    (V : BandFiltration C Λ) (e : ∀ i : Λ, QuotientBand B (U i) ≃ᵇ QuotientBand C (V i))
    (he : ∀ ⦃i j : Λ⦄ (hij : i ≤ j) (x : QuotientBand B (U j)),
      QuotientBand.transition (V.antitone hij) (e j x) =
        e i (QuotientBand.transition (U.antitone hij) x)) :
    U.KrasnerCompletion ≃ᵇ V.KrasnerCompletion :=
  BandTower.equivLimit (S₁ := U.quotientTower) (S₂ := V.quotientTower) e he

/-- Forward evaluation of `BandFiltration.equivKrasnerCompletion`. -/
@[simp, grind =] lemma equivKrasnerCompletion_apply {C : Type u'} [Band C] (U : BandFiltration B Λ)
    (V : BandFiltration C Λ) (e : ∀ i : Λ, QuotientBand B (U i) ≃ᵇ QuotientBand C (V i))
    (he : ∀ ⦃i j : Λ⦄ (hij : i ≤ j) (x : QuotientBand B (U j)),
      QuotientBand.transition (V.antitone hij) (e j x) =
        e i (QuotientBand.transition (U.antitone hij) x))
    (x : U.KrasnerCompletion) (i : Λ) : U.equivKrasnerCompletion V e he x i = e i (x i) := by
  dsimp only [equivKrasnerCompletion]
  exact BandTower.equivLimit_apply (S₁ := U.quotientTower) (S₂ := V.quotientTower) e he x i

/-- Inverse evaluation of `BandFiltration.equivKrasnerCompletion`. -/
@[simp, grind =] lemma equivKrasnerCompletion_symm_apply {C : Type u'} [Band C]
    (U : BandFiltration B Λ) (V : BandFiltration C Λ)
    (e : ∀ i : Λ, QuotientBand B (U i) ≃ᵇ QuotientBand C (V i))
    (he : ∀ ⦃i j : Λ⦄ (hij : i ≤ j) (x : QuotientBand B (U j)),
      QuotientBand.transition (V.antitone hij) (e j x) =
        e i (QuotientBand.transition (U.antitone hij) x))
    (y : V.KrasnerCompletion) (i : Λ) :
    (U.equivKrasnerCompletion V e he).symm y i = (e i).symm (y i) := by
  dsimp only [equivKrasnerCompletion]
  exact BandTower.equivLimit_symm_apply (S₁ := U.quotientTower) (S₂ := V.quotientTower) e he y i

/-- Induced band equivalence `U.KrasnerCompletion ≃ᵇ S.Limit` from compatible levelwise
equivalences between `QuotientBand B (U i)` and an arbitrary projective tower `S : BandTower Λ`. -/
noncomputable def equivTowerLimit {S : BandTower.{v, u'} Λ} (U : BandFiltration B Λ)
    (e : ∀ i : Λ, QuotientBand B (U i) ≃ᵇ S.obj i)
    (he : ∀ ⦃i j : Λ⦄ (hij : i ≤ j) (x : QuotientBand B (U j)),
      S.map hij (e j x) = e i (QuotientBand.transition (U.antitone hij) x)) :
    U.KrasnerCompletion ≃ᵇ S.Limit :=
  BandTower.equivLimit (S₁ := U.quotientTower) (S₂ := S) e he

/-- Forward evaluation of `BandFiltration.equivTowerLimit`. -/
@[simp, grind =] lemma equivTowerLimit_apply {S : BandTower.{v, u'} Λ} (U : BandFiltration B Λ)
    (e : ∀ i : Λ, QuotientBand B (U i) ≃ᵇ S.obj i)
    (he : ∀ ⦃i j : Λ⦄ (hij : i ≤ j) (x : QuotientBand B (U j)),
      S.map hij (e j x) = e i (QuotientBand.transition (U.antitone hij) x))
    (x : U.KrasnerCompletion) (i : Λ) : U.equivTowerLimit e he x i = e i (x i) := by
  dsimp only [equivTowerLimit]
  exact BandTower.equivLimit_apply (S₁ := U.quotientTower) (S₂ := S) e he x i

/-- Inverse evaluation of `BandFiltration.equivTowerLimit`. -/
@[simp, grind =] lemma equivTowerLimit_symm_apply {S : BandTower.{v, u'} Λ} (U : BandFiltration B Λ)
    (e : ∀ i : Λ, QuotientBand B (U i) ≃ᵇ S.obj i)
    (he : ∀ ⦃i j : Λ⦄ (hij : i ≤ j) (x : QuotientBand B (U j)),
      S.map hij (e j x) = e i (QuotientBand.transition (U.antitone hij) x))
    (y : S.Limit) (i : Λ) : (U.equivTowerLimit e he).symm y i = (e i).symm (y i) := by
  dsimp only [equivTowerLimit]
  exact BandTower.equivLimit_symm_apply (S₁ := U.quotientTower) (S₂ := S) e he y i

/-- Reindexing equivalence `(U.comap ⟨e, e.monotone⟩).KrasnerCompletion ≃ᵇ U.KrasnerCompletion`
along an order isomorphism `e : Λ' ≃o Λ`. -/
noncomputable def reindexOrderIsoEquiv {Λ' : Type v'} [Preorder Λ'] (U : BandFiltration B Λ)
    (e : Λ' ≃o Λ) : (U.comap ⟨e, e.monotone⟩).KrasnerCompletion ≃ᵇ U.KrasnerCompletion :=
  U.quotientTower.reindexOrderIsoLimitEquiv e

/-- Inverse evaluation of `BandFiltration.reindexOrderIsoEquiv`. -/
@[simp, grind =] lemma reindexOrderIsoEquiv_symm_apply {Λ' : Type v'} [Preorder Λ']
    (U : BandFiltration B Λ) (e : Λ' ≃o Λ) (y : U.KrasnerCompletion) (k : Λ') :
    (U.reindexOrderIsoEquiv e).symm y k = y (e k) :=
  BandTower.reindexOrderIsoLimitEquiv_symm_apply U.quotientTower e y k

/-- Cofinal reindexing equivalence `(U.comap g).KrasnerCompletion ≃ᵇ U.KrasnerCompletion` along a
cofinal monotone map `g : Λ' →o Λ` from a directed preorder `Λ'`. -/
noncomputable def reindexCofinalEquiv {Λ' : Type v'} [Preorder Λ'] [IsDirected Λ' (· ≤ ·)]
    (U : BandFiltration B Λ) (g : Λ' →o Λ) (hcof : ∀ i : Λ, ∃ k : Λ', i ≤ g k) :
    (U.comap g).KrasnerCompletion ≃ᵇ U.KrasnerCompletion :=
  U.quotientTower.reindexCofinalEquiv g hcof

/-- Inverse evaluation of `BandFiltration.reindexCofinalEquiv`. -/
@[simp, grind =] lemma reindexCofinalEquiv_symm_apply {Λ' : Type v'} [Preorder Λ']
    [IsDirected Λ' (· ≤ ·)] (U : BandFiltration B Λ) (g : Λ' →o Λ)
    (hcof : ∀ i : Λ, ∃ k : Λ', i ≤ g k) (y : U.KrasnerCompletion) (k : Λ') :
    (U.reindexCofinalEquiv g hcof).symm y k = y (g k) :=
  BandTower.reindexCofinalEquiv_symm_apply U.quotientTower g hcof y k

end KrasnerCompletionAPI

section CategoricalCone
variable {B : Type u} [Band B] {Λ : Type u} [Preorder Λ]

/-- Canonical limit cone in `BandCat.{u}` with apex `BandCat.of U.KrasnerCompletion` for
`U : BandFiltration B Λ` in the same universe `u`. -/
@[expose] noncomputable def limitCone (U : BandFiltration B Λ) :
    CategoryTheory.Limits.Cone U.quotientTower.diagram := U.quotientTower.cone

/-- Point of `U.limitCone`. -/
lemma limitCone_pt (U : BandFiltration B Λ) :
    U.limitCone.pt = BandCat.of U.KrasnerCompletion := by rfl

/-- Projection maps of `U.limitCone`. -/
@[simp, grind =] lemma limitCone_π_app (U : BandFiltration B Λ) (X : Opposite Λ) :
    U.limitCone.π.app X = BandCat.ofHom (U.proj X.unop) := by
  dsimp only [limitCone]
  rw [BandTower.cone_π_app]; rfl

/-- `U.limitCone` is a categorical limit cone for `U.quotientTower.diagram` in `BandCat.{u}`. -/
noncomputable def limitConeIsLimit (U : BandFiltration B Λ) :
    CategoryTheory.Limits.IsLimit U.limitCone := U.quotientTower.coneIsLimit

end CategoricalCone

/-! ### Orbit Neighborhoods and Filtration Topology -/

section FiltrationTopology
variable {B : Type u} [Band B] {Λ : Type v} [Preorder Λ]

/-- Multiplicative `U i`-orbit neighborhood $a U_i = \{b \in B \mid \exists u \in U_i,\; b = a u\}$
of `a : B` at filtration level `i : Λ`. -/
def orbitSet (U : BandFiltration B Λ) (i : Λ) (a : B) : Set B :=
  {b : B | ∃ u ∈ U i, b = a * (u : B)}

/-- Unfolding lemma for `BandFiltration.orbitSet`. -/
lemma orbitSet_def (U : BandFiltration B Λ) (i : Λ) (a : B) :
    U.orbitSet i a = {b : B | ∃ u ∈ U i, b = a * (u : B)} := by rfl

/-- Membership characterization for `BandFiltration.orbitSet`. -/
@[simp, grind =] theorem mem_orbitSet_iff {U : BandFiltration B Λ} {i : Λ} {a b : B} :
    b ∈ U.orbitSet i a ↔ ∃ u ∈ U i, b = a * (u : B) := by rfl

/-- Every element `a : B` lies in its own orbit neighborhood `U.orbitSet i a`. -/
theorem self_mem_orbitSet (U : BandFiltration B Λ) (i : Λ) (a : B) : a ∈ U.orbitSet i a :=
  ⟨1, (U i).one_mem, by simp⟩

/-- The orbit neighborhood of `0` at any level `i : Λ` is the singleton `{0}`. -/
@[simp] theorem orbitSet_zero (U : BandFiltration B Λ) (i : Λ) : U.orbitSet i 0 = {0} := by
  ext b; simp only [mem_orbitSet_iff, zero_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦ ⟨1, (U i).one_mem, hb⟩⟩

/-- `U.orbitSet i a` equals the fiber of `QuotientBand.mk (U i)` over `QuotientBand.mk (U i) a`. -/
theorem orbitSet_eq_preimage_mk (U : BandFiltration B Λ) (i : Λ) (a : B) :
    U.orbitSet i a = QuotientBand.mk (U i) ⁻¹' {QuotientBand.mk (U i) a} := by
  ext b
  rw [mem_orbitSet_iff, Set.mem_preimage, Set.mem_singleton_iff, eq_comm,
    QuotientBand.mk_eq_mk_iff]

/-- Orbit neighborhoods shrink as the filtration index grows (`i ≤ j → a U_j ⊆ a U_i`). -/
theorem orbitSet_mono (U : BandFiltration B Λ) {i j : Λ} (hij : i ≤ j) (a : B) :
    U.orbitSet j a ⊆ U.orbitSet i a := by
  rintro b ⟨u, hu, rfl⟩; exact ⟨u, U.antitone hij hu, rfl⟩

/-- Filtration topology on `B` induced by `U : BandFiltration B Λ`, defined as the infimum over
`i : Λ` of the pullback of the discrete topology `⊥` along `QuotientBand.mk (U i)`. -/
@[instance_reducible]
def topology (U : BandFiltration B Λ) : TopologicalSpace B :=
  ⨅ i : Λ, TopologicalSpace.induced (QuotientBand.mk (U i)) ⊥

/-- Unfolding lemma for `BandFiltration.topology`. -/
lemma topology_def (U : BandFiltration B Λ) :
    U.topology = ⨅ i : Λ, TopologicalSpace.induced (QuotientBand.mk (U i)) ⊥ := by rfl

/-- Explicit filter formula for neighborhoods in `U.topology` as the infimum of principal filters
on `U.orbitSet i a`. -/
theorem nhds_eq_iInf_principal (U : BandFiltration B Λ) (a : B) :
    @nhds B U.topology a = ⨅ i : Λ, Filter.principal (U.orbitSet i a) := by
  rw [topology_def, nhds_iInf]; refine iInf_congr fun i ↦ ?_
  rw [nhds_induced_bot, orbitSet_eq_preimage_mk]

/-- Every orbit set `U.orbitSet i a` is open in the filtration topology `U.topology`. -/
theorem isOpen_orbitSet (U : BandFiltration B Λ) (i : Λ) (a : B) :
    @IsOpen B U.topology (U.orbitSet i a) := by
  have hle : U.topology ≤ TopologicalSpace.induced (QuotientBand.mk (U i)) ⊥ := by
    rw [topology_def]
    exact iInf_le _ i
  rw [orbitSet_eq_preimage_mk]; exact hle _ (isOpen_induced_bot _ _)

/-- Every orbit set `U.orbitSet i a` is closed in the filtration topology `U.topology`. -/
theorem isClosed_orbitSet (U : BandFiltration B Λ) (i : Λ) (a : B) :
    @IsClosed B U.topology (U.orbitSet i a) := by
  have hle : U.topology ≤ TopologicalSpace.induced (QuotientBand.mk (U i)) ⊥ := by
    rw [topology_def]
    exact iInf_le _ i
  rw [orbitSet_eq_preimage_mk]
  exact @isClosed_of_le_induced_bot B _ U.topology (QuotientBand.mk (U i)) hle _

/-- Over any nonempty index set `Λ`, `{0}` is open (isolated) in `U.topology`. -/
theorem isOpen_singleton_zero [Nonempty Λ] (U : BandFiltration B Λ) :
    @IsOpen B U.topology {(0 : B)} := by
  obtain ⟨i₀⟩ := ‹Nonempty Λ›; rw [← U.orbitSet_zero i₀]; exact U.isOpen_orbitSet i₀ 0

/-- Over any nonempty index set `Λ`, the neighborhood filter of `0` in `U.topology` is `pure 0`. -/
theorem nhds_zero [Nonempty Λ] (U : BandFiltration B Λ) : @nhds B U.topology 0 = pure 0 :=
  @nhds_eq_pure_of_isOpen_singleton B U.topology 0 U.isOpen_singleton_zero

/-- Over a nonempty directed index set `Λ`, the orbit neighborhoods `U.orbitSet i a` (`i : Λ`) form
a neighborhood basis of `a` in `U.topology`. -/
theorem hasBasis_nhds [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration B Λ) (a : B) :
    (@nhds B U.topology a).HasBasis (fun _ : Λ ↦ True) (fun i ↦ U.orbitSet i a) := by
  rw [nhds_eq_iInf_principal]
  have hDir : Directed (· ≥ ·) (fun i : Λ ↦ Filter.principal (U.orbitSet i a)) := fun i j ↦
    let ⟨k, hik, hjk⟩ := exists_ge_ge i j
    ⟨k, Filter.principal_mono.mpr (U.orbitSet_mono hik a),
      Filter.principal_mono.mpr (U.orbitSet_mono hjk a)⟩
  refine ⟨fun s ↦ ?_⟩
  rw [Filter.mem_iInf_of_directed hDir]; simp only [Filter.mem_principal, true_and]

/-- Characterization of open sets in `U.topology` when `Λ` is nonempty and directed: `s` is open
iff every `a ∈ s` admits some `i : Λ` with `U.orbitSet i a ⊆ s`. -/
theorem isOpen_iff [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration B Λ) {s : Set B} :
    @IsOpen B U.topology s ↔ ∀ a ∈ s, ∃ i : Λ, U.orbitSet i a ⊆ s := by
  rw [@isOpen_iff_mem_nhds B U.topology s]
  exact forall₂_congr fun a _ ↦ by simpa using (U.hasBasis_nhds a).mem_iff

/-- Because `0` is isolated in `U.topology` whenever `[Nonempty Λ]`, `U.topology` is finer than
`t` iff `@nhds B U.topology a ≤ @nhds B t a` for all nonzero `a ≠ 0`. -/
theorem topology_le_iff_nhds_ne_zero [Nonempty Λ] (U : BandFiltration B Λ)
    (t : TopologicalSpace B) :
    U.topology ≤ t ↔ ∀ a : B, a ≠ 0 → @nhds B U.topology a ≤ @nhds B t a := by
  rw [le_iff_nhds]; refine ⟨fun h a _ ↦ h a, fun h a ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; rw [U.nhds_zero]; exact @pure_le_nhds B t 0
  · exact h a ha

/-- Basis criterion for `U.topology ≤ t` over a nonempty directed index set `Λ`: every
`t`-neighborhood of any nonzero `a ≠ 0` contains some orbit `U.orbitSet i a`. -/
theorem topology_le_iff_forall_ne_zero [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (U : BandFiltration B Λ) (t : TopologicalSpace B) :
    U.topology ≤ t ↔ ∀ a : B, a ≠ 0 → ∀ s ∈ @nhds B t a, ∃ i : Λ, U.orbitSet i a ⊆ s := by
  rw [U.topology_le_iff_nhds_ne_zero t]
  refine forall₂_congr fun a _ ↦ ⟨fun hle s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · simpa using (U.hasBasis_nhds a).mem_iff.mp (hle hs)
  · exact (U.hasBasis_nhds a).mem_iff.mpr (by simpa using h s hs)

/-- Product filtration topology on `Fin r → B`, equipping each coordinate with `U.topology`. -/
@[instance_reducible]
def prodTopology (U : BandFiltration B Λ) (r : ℕ) : TopologicalSpace (Fin r → B) :=
  @Pi.topologicalSpace (Fin r) (fun _ ↦ B) (fun _ ↦ U.topology)

/-- Unfolding lemma for `BandFiltration.prodTopology`. -/
lemma prodTopology_def (U : BandFiltration B Λ) (r : ℕ) :
    U.prodTopology r = @Pi.topologicalSpace (Fin r) (fun _ ↦ B) (fun _ ↦ U.topology) := by rfl

private lemma exists_forall_fin_le [IsDirected Λ (· ≤ ·)] [Nonempty Λ] :
    ∀ {r : ℕ} (idx : Fin r → Λ), ∃ m : Λ, ∀ k : Fin r, idx k ≤ m
  | 0, _ => let ⟨i₀⟩ := ‹Nonempty Λ›; ⟨i₀, fun k ↦ k.elim0⟩
  | r + 1, idx => by
      obtain ⟨m', hm'⟩ := exists_forall_fin_le (fun k : Fin r ↦ idx k.succ)
      obtain ⟨m, h0, h1⟩ := exists_ge_ge (idx 0) m'
      exact ⟨m, Fin.forall_fin_succ.mpr ⟨h0, fun k ↦ (hm' k).trans h1⟩⟩

/-- Coordinatewise neighborhood basis of `a : Fin r → B` in `U.prodTopology r` indexed by tuples
`idx : Fin r → Λ`. -/
theorem hasBasis_nhds_prod_family [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration B Λ)
    (r : ℕ) (a : Fin r → B) :
    (@nhds (Fin r → B) (U.prodTopology r) a).HasBasis (fun _ : Fin r → Λ ↦ True)
      (fun idx ↦ Set.pi Set.univ fun k ↦ U.orbitSet (idx k) (a k)) := by
  rw [prodTopology_def]
  exact @hasBasis_nhds_pi_fin B Λ U.topology (fun x i ↦ U.orbitSet i x) U.hasBasis_nhds r a

/-- Uniform-index neighborhood basis of `a : Fin r → B` in `U.prodTopology r`: the product sets
`Set.pi Set.univ fun k ↦ U.orbitSet i (a k)` (`i : Λ`) form a neighborhood basis of `a`. -/
theorem hasBasis_nhds_prod [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (U : BandFiltration B Λ)
    (r : ℕ) (a : Fin r → B) :
    (@nhds (Fin r → B) (U.prodTopology r) a).HasBasis (fun _ : Λ ↦ True)
      (fun i ↦ Set.pi Set.univ fun k ↦ U.orbitSet i (a k)) := by
  refine ⟨fun S ↦ ?_⟩
  rw [(U.hasBasis_nhds_prod_family r a).mem_iff]; simp only [true_and]
  refine ⟨fun ⟨idx, hidx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, hi⟩⟩
  obtain ⟨m, hm⟩ := exists_forall_fin_le idx
  exact ⟨m, fun b hb ↦ hidx fun k _ ↦ U.orbitSet_mono (hm k) (a k) (hb k trivial)⟩

end FiltrationTopology

end BandFiltration

end Papers.arxiv_2609_00820

end
