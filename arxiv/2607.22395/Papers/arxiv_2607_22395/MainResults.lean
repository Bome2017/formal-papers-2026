module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Effective codescent
   morphisms of Hausdorff topological spaces", arXiv:2607.22395,
   https://arxiv.org/abs/2607.22395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2607_22395.HausdorffCategory

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Topology.Category.TopCat.ClosedEmbedding

/-!
# Characterizations and Sufficient Conditions for Effective Codescent Morphisms in `HausCat`

Formalizes the main characterization theorems, topological sufficient conditions, intended-domain
benchmarks, and sharpness counterexamples for universal regular monomorphisms, codescent morphisms,
and effective codescent morphisms in the category `HausCat` of Hausdorff topological spaces from
Dali Zangurashvili, *"Effective codescent morphisms of Hausdorff topological spaces"*
(`arXiv:2607.22395`), under standard Lean axioms:

- **Hausdorff pushout preservation**: `HausCat.PreservesHausdorffPushouts p` expresses that pushing
  out `p : B ⟶ E` along any morphism `f : B ⟶ A` in `HausCat` within `TopCat` produces a Hausdorff
  pushout space.
- **General implications and compact-domain equivalence**: For a closed embedding `p : B ⟶ E` in
  `HausCat`, `PreservesHausdorffPushouts p` implies `IsUniversalRegularMono p`, which implies
  `ExtendsCompletelySeparableOpens p` (also implied by `ExtendsDisjointOpens p`). When `E` is
  regular, `ExtendsDisjointOpens p` implies `PreservesHausdorffPushouts p`; when `B` is compact,
  `IsUniversalRegularMono p`, `ExtendsCompletelySeparableOpens p`, `PreservesHausdorffPushouts p`,
  `IsCodescent p`, and `IsEffectiveCodescent p` are all equivalent (`HausCat.tfae_of_compactSpace`).
- **Sufficient conditions for effective codescent**: Clopen embeddings when `B` is compact or `E` is
  regular, closed (or arbitrary topological) embeddings with compact `B` and normal `E`, and closed
  embeddings into compact Hausdorff spaces `E` are effective codescent morphisms in `HausCat`.
- **Benchmarks and sharpness**: The inclusion of the compact unit interval `[0, 1]` into `ℝ` is a
  non-clopen effective codescent morphism into a non-compact normal Hausdorff space, whereas the
  closed embedding of the discrete real line into the Niemytzki tangent-disc half-plane is a regular
  monomorphism in `HausCat` that is neither a codescent nor an effective codescent morphism.

## Main declarations

- `Papers.arxiv_2607_22395.HausCat.PreservesHausdorffPushouts`,
  `Papers.arxiv_2607_22395.HausCat.preservesHausdorffPushouts_iff_pushout`: condition that every
  `TopCat` pushout of `p : B ⟶ E` along a morphism into a Hausdorff space is Hausdorff.
- `Papers.arxiv_2607_22395.HausCat.isUniversalRegularMono_of_preservesHausdorffPushouts`,
  `Papers.arxiv_2607_22395.HausCat.extendsCompletelySeparableOpens_of_isUniversalRegularMono`,
  `Papers.arxiv_2607_22395.HausCat.extendsCompletelySeparableOpens_of_extendsDisjointOpens`,
  `Papers.arxiv_2607_22395.HausCat.preservesHausdorffPushouts_of_extendsDisjointOpens`: general
  implications between universal regular monomorphicity, open-extension properties, and Hausdorff
  pushout preservation.
- `Papers.arxiv_2607_22395.HausCat.t2Space_pushout_of_normalSpace`,
  `Papers.arxiv_2607_22395.HausCat.preservesHausdorffPushouts_of_extendsCompletelySeparableOpens`,
  `Papers.arxiv_2607_22395.HausCat.tfae_universalRegularMono_of_compactSpace`,
  `Papers.arxiv_2607_22395.HausCat.tfae_of_compactSpace`: Hausdorffness of pushouts along closed
  embeddings with compact domain, first for normal targets and then for arbitrary Hausdorff targets
  via compact-range factorization, yielding full equivalence of the codescent conditions.
- `Papers.arxiv_2607_22395.extendsDisjointOpens_of_isOpenEmbedding`,
  `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_of_isClopenEmbedding`,
  `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_subtypeVal_of_isClopen`: effective
  codescent for clopen embeddings when the domain is compact or the codomain is regular.
- `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_of_compactSpace_of_normalSpace`,
  `HausCat.isEffectiveCodescent_of_isEmbedding_of_compactSpace_of_normalSpace`,
  `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_of_compactSpace`: effective codescent for
  embeddings from compact Hausdorff spaces into normal Hausdorff spaces and for closed embeddings
  into compact Hausdorff spaces.
- `Papers.arxiv_2607_22395.HausCat.unitIntervalInclusion`,
  `Papers.arxiv_2607_22395.HausCat.isEffectiveCodescent_unitIntervalInclusion`,
  `Papers.arxiv_2607_22395.HausCat.exists_isRegularMono_not_isCodescent`,
  `Papers.arxiv_2607_22395.exists_isRegularMono_not_isCodescent_hausCat`: intended-domain
  non-vacuity witness `[0, 1] ↪ ℝ` and Niemytzki half-plane counterexample showing that regular
  monomorphisms in `HausCat` need not be codescent morphisms.

## Source correspondence

- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Abstract (line 53):
  `HausCat.isEffectiveCodescent_of_isEmbedding_of_compactSpace_of_normalSpace`.
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Section 1 (line 68):
  `HausCat.exists_isRegularMono_not_isCodescent`, `exists_isRegularMono_not_isCodescent_hausCat`.
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Theorem 2.6 and
  Diagram (2.4) (lines 164–205): `HausCat.PreservesHausdorffPushouts`,
  `HausCat.isUniversalRegularMono_of_preservesHausdorffPushouts`,
  `HausCat.extendsCompletelySeparableOpens_of_isUniversalRegularMono`,
  `HausCat.extendsCompletelySeparableOpens_of_extendsDisjointOpens`,
  `HausCat.preservesHausdorffPushouts_of_extendsDisjointOpens`,
  `HausCat.t2Space_pushout_of_normalSpace`,
  `HausCat.preservesHausdorffPushouts_of_extendsCompletelySeparableOpens`,
  `HausCat.tfae_universalRegularMono_of_compactSpace`, `HausCat.tfae_of_compactSpace`.
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Corollary 2.7
  (lines 207–213): `extendsDisjointOpens_of_isOpenEmbedding`,
  `HausCat.isEffectiveCodescent_of_isClopenEmbedding`,
  `HausCat.isEffectiveCodescent_subtypeVal_of_isClopen`.
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Corollary 2.9
  (lines 226–228): `HausCat.isEffectiveCodescent_of_compactSpace_of_normalSpace`.
- `Hausdorff_spaces.tex` (`arXiv:2607.22395`), Corollary 2.10
  (lines 234–236): `HausCat.isEffectiveCodescent_of_compactSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22395

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Topology

universe u

/-! ### 1. Open embeddings extend disjoint open subsets -/

/-- Every open embedding between topological spaces extends disjoint open subsets via direct
images. -/
theorem extendsDisjointOpens_of_isOpenEmbedding {B E : Type*} [TopologicalSpace B]
    [TopologicalSpace E] {p : B → E} (hp : IsOpenEmbedding p) :
    ExtendsDisjointOpens p := by
  intro U₁ U₂ hU₁ hU₂ hU
  refine ⟨p '' U₁, p '' U₂, hp.isOpenMap U₁ hU₁, hp.isOpenMap U₂ hU₂,
    Set.disjoint_image_of_injective hp.injective hU, hp.injective.preimage_image U₁,
    hp.injective.preimage_image U₂⟩

namespace HausCat

/-! ### 2. Preservation of Hausdorff pushouts in `TopCat` -/

/-- A morphism `p : B ⟶ E` in `HausCat` *preserves Hausdorff pushouts* in `TopCat` if for every
morphism `f : B ⟶ A` in `HausCat` and every pushout square
`IsPushout (hausToTop.map p) (hausToTop.map f) f' p'` in `TopCat`, the pushout apex `D` is
Hausdorff (`T2Space D`). -/
def PreservesHausdorffPushouts {B E : HausCat.{u}} (p : B ⟶ E) : Prop :=
  ∀ ⦃A : HausCat.{u}⦄ (f : B ⟶ A) ⦃D : TopCat.{u}⦄
    (f' : hausToTop.obj E ⟶ D) (p' : hausToTop.obj A ⟶ D),
    IsPushout (hausToTop.map p) (hausToTop.map f) f' p' → T2Space D

/-- Definitional unfolding of `HausCat.PreservesHausdorffPushouts`. -/
theorem preservesHausdorffPushouts_def {B E : HausCat.{u}} (p : B ⟶ E) :
    PreservesHausdorffPushouts p =
      ∀ ⦃A : HausCat.{u}⦄ (f : B ⟶ A) ⦃D : TopCat.{u}⦄
        (f' : hausToTop.obj E ⟶ D) (p' : hausToTop.obj A ⟶ D),
        IsPushout (hausToTop.map p) (hausToTop.map f) f' p' → T2Space D :=
  rfl

/-- Logical characterization of `HausCat.PreservesHausdorffPushouts`. -/
@[simp, grind =]
theorem preservesHausdorffPushouts_iff {B E : HausCat.{u}} (p : B ⟶ E) :
    PreservesHausdorffPushouts p ↔
      ∀ ⦃A : HausCat.{u}⦄ (f : B ⟶ A) ⦃D : TopCat.{u}⦄
        (f' : hausToTop.obj E ⟶ D) (p' : hausToTop.obj A ⟶ D),
        IsPushout (hausToTop.map p) (hausToTop.map f) f' p' → T2Space D :=
  Iff.rfl

/-- `PreservesHausdorffPushouts p` holds if and only if for every morphism `f : B ⟶ A` in `HausCat`,
the canonical `TopCat` pushout `Limits.pushout (hausToTop.map p) (hausToTop.map f)` is Hausdorff. -/
theorem preservesHausdorffPushouts_iff_pushout {B E : HausCat.{u}} (p : B ⟶ E) :
    PreservesHausdorffPushouts p ↔
      ∀ (A : HausCat.{u}) (f : B ⟶ A),
        T2Space (pushout (hausToTop.map p) (hausToTop.map f) : TopCat.{u}) := by
  refine ⟨fun h A f ↦ h f _ _ (IsPushout.of_hasPushout (hausToTop.map p) (hausToTop.map f)),
    fun h A f D f' p' sq ↦ ?_⟩
  have : T2Space (pushout (hausToTop.map p) (hausToTop.map f) : TopCat.{u}) := h A f
  let sq₀ := IsPushout.of_hasPushout (hausToTop.map p) (hausToTop.map f)
  let e : D ≃ₜ (pushout (hausToTop.map p) (hausToTop.map f) : TopCat.{u}) :=
    TopCat.homeoOfIso (sq.isoIsPushout _ _ sq₀)
  exact e.symm.t2Space

/-! ### 3. General implications for closed embeddings in `HausCat` -/

/-- If `p : B ⟶ E` is a closed embedding in `HausCat` whose `TopCat` pushouts along morphisms into
Hausdorff spaces remain Hausdorff, then `p` is a universal regular monomorphism in `HausCat`. -/
theorem isUniversalRegularMono_of_preservesHausdorffPushouts {B E : HausCat.{u}} {p : B ⟶ E}
    (hp : IsClosedEmbedding p) (h : PreservesHausdorffPushouts p) :
    IsUniversalRegularMono p := by
  refine (isUniversalRegularMono_iff_isClosedEmbedding p).mpr ⟨hp, fun A D'' f p'' f'' sq ↦ ?_⟩
  let D_T : TopCat.{u} := pushout (hausToTop.map p) (hausToTop.map f)
  let inl_T : hausToTop.obj E ⟶ D_T := pushout.inl (hausToTop.map p) (hausToTop.map f)
  let inr_T : hausToTop.obj A ⟶ D_T := pushout.inr (hausToTop.map p) (hausToTop.map f)
  have sq_T : IsPushout (hausToTop.map p) (hausToTop.map f) inl_T inr_T :=
    IsPushout.of_hasPushout (hausToTop.map p) (hausToTop.map f)
  have : T2Space D_T := h f inl_T inr_T sq_T
  have hinr_ce : IsClosedEmbedding inr_T :=
    TauCeti.TopCat.isClosedEmbedding_of_isPushout sq_T.flip hp
  have sq_H : IsPushout p f (InducedCategory.homMk inl_T : E ⟶ ⟨D_T⟩)
      (InducedCategory.homMk inr_T : A ⟶ ⟨D_T⟩) :=
    isPushout_hausCat_of_t2Space_topCat sq_T
  let isoD : (⟨D_T⟩ : HausCat.{u}) ≅ D'' := sq_H.isoIsPushout E A sq
  have hp''_eq : (p'' : A → D'') = homeoOfIso isoD ∘ inr_T := by
    funext a
    exact (ConcreteCategory.congr_hom (sq_H.inr_isoIsPushout_hom E A sq) a).symm
  rw [hp''_eq]
  exact (homeoOfIso isoD).isClosedEmbedding.comp hinr_ce

/-- Every universal regular monomorphism `p : B ⟶ E` in `HausCat` extends completely separable open
subsets of `B` to disjoint open subsets of `E`. -/
theorem extendsCompletelySeparableOpens_of_isUniversalRegularMono {B E : HausCat.{u}} {p : B ⟶ E}
    (hp : IsUniversalRegularMono p) :
    ExtendsCompletelySeparableOpens p := by
  obtain ⟨hp_ce, hp_all⟩ := (isUniversalRegularMono_iff_isClosedEmbedding p).mp hp
  intro U₁ U₂ hU₁ hU₂ ⟨f₀, hf₀, hf₁⟩
  let A : HausCat.{u} := of (ULift.{u} unitInterval)
  let f : B ⟶ A :=
    ConcreteCategory.ofHom ⟨fun b ↦ ULift.up (f₀ b), continuous_uliftUp.comp f₀.continuous⟩
  let D : TopCat.{u} := pushout (hausToTop.map p) (hausToTop.map f)
  let f' : hausToTop.obj E ⟶ D := pushout.inl (hausToTop.map p) (hausToTop.map f)
  let p' : hausToTop.obj A ⟶ D := pushout.inr (hausToTop.map p) (hausToTop.map f)
  have sq_T : IsPushout (hausToTop.map p) (hausToTop.map f) f' p' :=
    IsPushout.of_hasPushout (hausToTop.map p) (hausToTop.map f)
  let f'' : E ⟶ topToHaus.obj D := InducedCategory.homMk (f' ≫ hausReflectionUnit D)
  let p'' : A ⟶ topToHaus.obj D := InducedCategory.homMk (p' ≫ hausReflectionUnit D)
  have sq_H : IsPushout p f f'' p'' := isPushout_topToHaus_of_isPushout_topCat sq_T
  have hp''_ce : IsClosedEmbedding p'' := hp_all f p'' f'' sq_H
  have hne : p'' (ULift.up 0) ≠ p'' (ULift.up 1) :=
    hp''_ce.injective.ne (ULift.up_injective.ne zero_ne_one)
  obtain ⟨W'₁, W'₂, hW'₁, hW'₂, hx₁, hx₂, hW'⟩ := t2_separation hne
  let W₁ : Set D := hausReflectionUnit D ⁻¹' W'₁
  let W₂ : Set D := hausReflectionUnit D ⁻¹' W'₂
  have hW₁ : IsOpen W₁ := hW'₁.preimage (hausReflectionUnit D).hom.continuous
  have hW₂ : IsOpen W₂ := hW'₂.preimage (hausReflectionUnit D).hom.continuous
  have hW_disj : Disjoint W₁ W₂ := hW'.preimage (hausReflectionUnit D)
  obtain ⟨O₁, hO₁, hpO₁⟩ := hp_ce.isInducing.isOpen_iff.mp hU₁
  obtain ⟨O₂, hO₂, hpO₂⟩ := hp_ce.isInducing.isOpen_iff.mp hU₂
  refine ⟨O₁ ∩ f' ⁻¹' W₁, O₂ ∩ f' ⁻¹' W₂, hO₁.inter (hW₁.preimage f'.hom.continuous),
    hO₂.inter (hW₂.preimage f'.hom.continuous),
    (hW_disj.preimage f').mono Set.inter_subset_right Set.inter_subset_right, ?_, ?_⟩
  · rw [Set.preimage_inter, hpO₁, Set.inter_eq_self_of_subset_left]
    intro b hb
    have hcomm : f' (p b) = p' (f b) := ConcreteCategory.congr_hom sq_T.w b
    have hfb : f b = ULift.up 0 := congrArg ULift.up (hf₀ b hb)
    change hausReflectionUnit D (f' (p b)) ∈ W'₁
    rw [hcomm, hfb]
    exact hx₁
  · rw [Set.preimage_inter, hpO₂, Set.inter_eq_self_of_subset_left]
    intro b hb
    have hcomm : f' (p b) = p' (f b) := ConcreteCategory.congr_hom sq_T.w b
    have hfb : f b = ULift.up 1 := congrArg ULift.up (hf₁ b hb)
    change hausReflectionUnit D (f' (p b)) ∈ W'₂
    rw [hcomm, hfb]
    exact hx₂

/-- Every morphism in `HausCat` that extends disjoint open subsets also extends completely separable
open subsets. -/
theorem extendsCompletelySeparableOpens_of_extendsDisjointOpens {B E : HausCat.{u}} {p : B ⟶ E}
    (hp : ExtendsDisjointOpens p) :
    ExtendsCompletelySeparableOpens p :=
  hp.extendsCompletelySeparableOpens

/-- If `E` is a regular Hausdorff space and `p : B ⟶ E` is a closed embedding that extends disjoint
open subsets, then `p` preserves Hausdorff pushouts in `TopCat`. -/
theorem preservesHausdorffPushouts_of_extendsDisjointOpens {B E : HausCat.{u}} [RegularSpace E]
    {p : B ⟶ E} (hp : IsClosedEmbedding p) (hext : ExtendsDisjointOpens p) :
    PreservesHausdorffPushouts p := by
  have : RegularSpace (hausToTop.obj E) := ‹RegularSpace E›
  intro A f D f' p' sq
  exact TauCeti.TopCat.t2Space_of_isPushout sq.flip
    ((extendsDisjointOpens_topCat_iff (hausToTop.map p)).mp hext) hp.isClosed_range

/-! ### 4. Equivalence of codescent conditions when `B` is compact -/

/-- If `p : B ⟶ E` is a closed embedding in `HausCat` with compact `B` that extends completely
separable open subsets, then pushing out `p` in `TopCat` along any morphism `f : B ⟶ A` into a
normal Hausdorff space `A` yields a Hausdorff space `D`. -/
theorem t2Space_pushout_of_normalSpace {B E A : HausCat.{u}} [CompactSpace B] [NormalSpace A]
    {p : B ⟶ E} {f : B ⟶ A} (hp : IsClosedEmbedding p) (hext : ExtendsCompletelySeparableOpens p)
    {D : TopCat.{u}} {f' : hausToTop.obj E ⟶ D} {p' : hausToTop.obj A ⟶ D}
    (sq : IsPushout (hausToTop.map p) (hausToTop.map f) f' p') :
    T2Space D := by
  have hB : CompactSpace (hausToTop.obj B) := ‹CompactSpace B›
  have : NormalSpace (hausToTop.obj A) := ‹NormalSpace A›
  refine t2Space_of_isPushout_of_inl_separated sq hp (Or.inl hB) fun a₁ a₂ hne ↦ ?_
  obtain ⟨U₁, hU₁, ha₁U₁, hcl₁⟩ :=
    normal_exists_closure_subset isClosed_singleton isClosed_singleton.isOpen_compl
      (Set.singleton_subset_iff.mpr hne)
  obtain ⟨U₂, hU₂, ha₂U₂, hcl₂⟩ :=
    normal_exists_closure_subset isClosed_singleton isClosed_closure.isOpen_compl
      (Set.singleton_subset_iff.mpr fun ha₂ ↦ hcl₁ ha₂ rfl)
  have hcl_disj : Disjoint (closure U₁) (closure U₂) := Set.disjoint_right.mpr hcl₂
  have hU_disj : Disjoint U₁ U₂ := hcl_disj.mono subset_closure subset_closure
  have hsep : AreCompletelySeparable (f ⁻¹' U₁) (f ⁻¹' U₂) :=
    (areCompletelySeparable_of_disjoint_closure hcl_disj).preimage (continuous f)
  obtain ⟨V₁, V₂, hV₁, hV₂, hV_disj, hpV₁, hpV₂⟩ :=
    hext (hU₁.preimage (continuous f)) (hU₂.preimage (continuous f)) hsep
  exact exists_disjoint_isOpen_pushout_inl sq hp hU₁ hU₂ (ha₁U₁ rfl) (ha₂U₂ rfl) hU_disj
    hV₁ hV₂ hV_disj hpV₁ hpV₂

/-- If `p : B ⟶ E` is a closed embedding in `HausCat` with compact `B` that extends completely
separable open subsets, then `p` preserves Hausdorff pushouts in `TopCat` along arbitrary morphisms
into Hausdorff spaces. -/
theorem preservesHausdorffPushouts_of_extendsCompletelySeparableOpens {B E : HausCat.{u}}
    [CompactSpace B] {p : B ⟶ E} (hp : IsClosedEmbedding p)
    (hext : ExtendsCompletelySeparableOpens p) :
    PreservesHausdorffPushouts p := by
  intro A f D f' p' sq
  let K : Set A := Set.range f
  have hK_compact : IsCompact K := isCompact_range (continuous f)
  have hK_closed : IsClosed K := hK_compact.isClosed
  let C : HausCat.{u} := of K
  have : CompactSpace C := isCompact_iff_compactSpace.mp hK_compact
  let e : B ⟶ C :=
    ConcreteCategory.ofHom ⟨Set.rangeFactorization f, (continuous f).subtype_mk _⟩
  let m : C ⟶ A := ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hem : hausToTop.map e ≫ hausToTop.map m = hausToTop.map f := by
    ext b
    rfl
  have hm : IsClosedEmbedding (hausToTop.map m) := hK_closed.isClosedEmbedding_subtypeVal
  let F : TopCat.{u} := pushout (hausToTop.map p) (hausToTop.map e)
  let f'_F : hausToTop.obj E ⟶ F := pushout.inl (hausToTop.map p) (hausToTop.map e)
  let g : hausToTop.obj C ⟶ F := pushout.inr (hausToTop.map p) (hausToTop.map e)
  have sq₁ : IsPushout (hausToTop.map p) (hausToTop.map e) f'_F g :=
    IsPushout.of_hasPushout (hausToTop.map p) (hausToTop.map e)
  have : T2Space F := t2Space_pushout_of_normalSpace hp hext sq₁
  have hg : IsClosedEmbedding g := TauCeti.TopCat.isClosedEmbedding_of_isPushout sq₁.flip hp
  let D₀ : TopCat.{u} := pushout g (hausToTop.map m)
  let f'_D : F ⟶ D₀ := pushout.inl g (hausToTop.map m)
  let p'_D : hausToTop.obj A ⟶ D₀ := pushout.inr g (hausToTop.map m)
  have sq₂ : IsPushout g (hausToTop.map m) f'_D p'_D :=
    IsPushout.of_hasPushout g (hausToTop.map m)
  have : T2Space D₀ := t2Space_of_isPushout_of_isClosedEmbedding sq₂ hg hm
  have sq_paste : IsPushout (hausToTop.map p) (hausToTop.map f) (f'_F ≫ f'_D) p'_D := by
    rw [← hem]
    exact sq₁.paste_vert sq₂
  let isoD : D ≅ D₀ := sq.isoIsPushout _ _ sq_paste
  exact (TopCat.homeoOfIso isoD).symm.t2Space

/-- For a closed embedding `p : B ⟶ E` in `HausCat` with compact `B`, being a universal regular
monomorphism, extending completely separable open subsets, and preserving Hausdorff pushouts in
`TopCat` are mutually equivalent. -/
theorem tfae_universalRegularMono_of_compactSpace {B E : HausCat.{u}} [CompactSpace B] {p : B ⟶ E}
    (hp : IsClosedEmbedding p) :
    [IsUniversalRegularMono p,
      ExtendsCompletelySeparableOpens p,
      PreservesHausdorffPushouts p].TFAE := by
  tfae_have 1 → 2 := extendsCompletelySeparableOpens_of_isUniversalRegularMono
  tfae_have 2 → 3 := preservesHausdorffPushouts_of_extendsCompletelySeparableOpens hp
  tfae_have 3 → 1 := isUniversalRegularMono_of_preservesHausdorffPushouts hp
  tfae_finish

/-- For a closed embedding `p : B ⟶ E` in `HausCat` with compact `B`, being a universal regular
monomorphism, extending completely separable open subsets, preserving Hausdorff pushouts in
`TopCat`, being a codescent morphism, and being an effective codescent morphism are all
equivalent. -/
theorem tfae_of_compactSpace {B E : HausCat.{u}} [CompactSpace B] {p : B ⟶ E}
    (hp : IsClosedEmbedding p) :
    [IsUniversalRegularMono p,
      ExtendsCompletelySeparableOpens p,
      PreservesHausdorffPushouts p,
      IsCodescent p,
      IsEffectiveCodescent p].TFAE := by
  tfae_have 1 → 2 := extendsCompletelySeparableOpens_of_isUniversalRegularMono
  tfae_have 2 → 3 := preservesHausdorffPushouts_of_extendsCompletelySeparableOpens hp
  tfae_have 3 → 4 := fun h ↦
    (isCodescent_iff_isUniversalRegularMono p).mpr
      (isUniversalRegularMono_of_preservesHausdorffPushouts hp h)
  tfae_have 4 → 5 := isEffectiveCodescent_of_isCodescent
  tfae_have 5 → 1 := (isEffectiveCodescent_iff_isUniversalRegularMono p).mp
  tfae_finish

/-- For a closed embedding `p : B ⟶ E` in `HausCat` with compact `B`, `p` is a universal regular
monomorphism if and only if `p` extends completely separable open subsets. -/
theorem isUniversalRegularMono_iff_extendsCompletelySeparableOpens {B E : HausCat.{u}}
    [CompactSpace B] {p : B ⟶ E} (hp : IsClosedEmbedding p) :
    IsUniversalRegularMono p ↔ ExtendsCompletelySeparableOpens p :=
  (tfae_universalRegularMono_of_compactSpace hp).out 1 2

/-- For a closed embedding `p : B ⟶ E` in `HausCat` with compact `B`, `p` is a universal regular
monomorphism if and only if `p` preserves Hausdorff pushouts in `TopCat`. -/
theorem isUniversalRegularMono_iff_preservesHausdorffPushouts {B E : HausCat.{u}}
    [CompactSpace B] {p : B ⟶ E} (hp : IsClosedEmbedding p) :
    IsUniversalRegularMono p ↔ PreservesHausdorffPushouts p :=
  (tfae_universalRegularMono_of_compactSpace hp).out 1 3

/-- For a closed embedding `p : B ⟶ E` in `HausCat` with compact `B`, `p` is an effective codescent
morphism if and only if `p` extends completely separable open subsets. -/
theorem isEffectiveCodescent_iff_extendsCompletelySeparableOpens {B E : HausCat.{u}}
    [CompactSpace B] {p : B ⟶ E} (hp : IsClosedEmbedding p) :
    IsEffectiveCodescent p ↔ ExtendsCompletelySeparableOpens p :=
  (tfae_of_compactSpace hp).out 5 2

/-- For a closed embedding `p : B ⟶ E` in `HausCat` with compact `B`, `p` is an effective codescent
morphism if and only if `p` preserves Hausdorff pushouts in `TopCat`. -/
theorem isEffectiveCodescent_iff_preservesHausdorffPushouts {B E : HausCat.{u}}
    [CompactSpace B] {p : B ⟶ E} (hp : IsClosedEmbedding p) :
    IsEffectiveCodescent p ↔ PreservesHausdorffPushouts p :=
  (tfae_of_compactSpace hp).out 5 3

/-! ### 5. Sufficient conditions for effective codescent morphisms -/

/-- If `p : B ⟶ E` is a closed embedding in `HausCat` that extends disjoint open subsets and either
`B` is compact or `E` is regular, then `p` preserves Hausdorff pushouts in `TopCat`. -/
theorem preservesHausdorffPushouts_of_extendsDisjointOpens_of_compact_or_regular {B E : HausCat.{u}}
    {p : B ⟶ E} (hp : IsClosedEmbedding p) (hext : ExtendsDisjointOpens p)
    (hBE : CompactSpace B ∨ RegularSpace E) :
    PreservesHausdorffPushouts p := by
  rcases hBE with _ | _
  · exact preservesHausdorffPushouts_of_extendsCompletelySeparableOpens hp
      hext.extendsCompletelySeparableOpens
  · exact preservesHausdorffPushouts_of_extendsDisjointOpens hp hext

/-- Every closed embedding `p : B ⟶ E` into a regular Hausdorff space `E` that extends disjoint open
subsets is an effective codescent morphism in `HausCat`. -/
theorem isEffectiveCodescent_of_extendsDisjointOpens {B E : HausCat.{u}} [RegularSpace E]
    {p : B ⟶ E} (hp : IsClosedEmbedding p) (hext : ExtendsDisjointOpens p) :
    IsEffectiveCodescent p :=
  (isEffectiveCodescent_iff_isUniversalRegularMono p).mpr
    (isUniversalRegularMono_of_preservesHausdorffPushouts hp
      (preservesHausdorffPushouts_of_extendsDisjointOpens hp hext))

/-- Every closed embedding `p : B ⟶ E` in `HausCat` that extends disjoint open subsets, with `B`
compact or `E` regular, is an effective codescent morphism in `HausCat`. -/
theorem isEffectiveCodescent_of_extendsDisjointOpens_of_compact_or_regular {B E : HausCat.{u}}
    {p : B ⟶ E} (hp : IsClosedEmbedding p) (hext : ExtendsDisjointOpens p)
    (hBE : CompactSpace B ∨ RegularSpace E) :
    IsEffectiveCodescent p :=
  (isEffectiveCodescent_iff_isUniversalRegularMono p).mpr
    (isUniversalRegularMono_of_preservesHausdorffPushouts hp
      (preservesHausdorffPushouts_of_extendsDisjointOpens_of_compact_or_regular hp hext hBE))

/-- Any closed embedding `p : B ⟶ E` in `HausCat` with open range (i.e. clopen embedding) is an
effective codescent morphism provided `B` is compact or `E` is regular. -/
theorem isEffectiveCodescent_of_isClopenEmbedding {B E : HausCat.{u}} {p : B ⟶ E}
    (hp_closed : IsClosedEmbedding p) (hp_open : IsOpen (Set.range p))
    (hBE : CompactSpace B ∨ RegularSpace E) :
    IsEffectiveCodescent p := by
  have hp_openEmb : IsOpenEmbedding p := ⟨hp_closed.isEmbedding, hp_open⟩
  exact isEffectiveCodescent_of_extendsDisjointOpens_of_compact_or_regular hp_closed
    (extendsDisjointOpens_of_isOpenEmbedding hp_openEmb) hBE

/-- For any clopen subset `B` of a Hausdorff space `E` such that `B` is compact or `E` is regular,
the subspace inclusion `HausCat.of B ⟶ E` is an effective codescent morphism in `HausCat`. -/
theorem isEffectiveCodescent_subtypeVal_of_isClopen {E : HausCat.{u}} {B : Set E}
    (hB : IsClopen B) (hBE : IsCompact B ∨ RegularSpace E) :
    IsEffectiveCodescent (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of B ⟶ E) := by
  let ι : of B ⟶ E := ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hι_closed : IsClosedEmbedding ι := hB.isClosed.isClosedEmbedding_subtypeVal
  have hι_open : IsOpen (Set.range ι) := by
    change IsOpen (Set.range (Subtype.val : B → E))
    rw [Subtype.range_coe]
    exact hB.isOpen
  have hBE' : CompactSpace (of B) ∨ RegularSpace E :=
    hBE.imp isCompact_iff_compactSpace.mp id
  exact isEffectiveCodescent_of_isClopenEmbedding hι_closed hι_open hBE'

/-- Every closed embedding `p : B ⟶ E` in `HausCat` with compact `B` and normal `E` is an effective
codescent morphism in `HausCat`. -/
theorem isEffectiveCodescent_of_compactSpace_of_normalSpace {B E : HausCat.{u}} [CompactSpace B]
    [NormalSpace E] {p : B ⟶ E} (hp : IsClosedEmbedding p) :
    IsEffectiveCodescent p :=
  (isEffectiveCodescent_iff_extendsCompletelySeparableOpens hp).mpr
    (extendsCompletelySeparableOpens_of_normalSpace hp)

/-- Every topological embedding `p : B ⟶ E` in `HausCat` with compact `B` and normal `E` is an
effective codescent morphism in `HausCat`. -/
theorem isEffectiveCodescent_of_isEmbedding_of_compactSpace_of_normalSpace {B E : HausCat.{u}}
    [CompactSpace B] [NormalSpace E] {p : B ⟶ E} (hp : IsEmbedding p) :
    IsEffectiveCodescent p :=
  isEffectiveCodescent_of_compactSpace_of_normalSpace ⟨hp, (isCompact_range hp.continuous).isClosed⟩

/-- Every closed embedding `p : B ⟶ E` into a compact Hausdorff space `E` is an effective codescent
morphism in `HausCat`. -/
theorem isEffectiveCodescent_of_compactSpace {B E : HausCat.{u}} [CompactSpace E] {p : B ⟶ E}
    (hp : IsClosedEmbedding p) :
    IsEffectiveCodescent p := by
  have : CompactSpace B := hp.compactSpace
  exact isEffectiveCodescent_of_compactSpace_of_normalSpace hp

/-! ### 6. Intended-domain benchmark: `[0, 1] ↪ ℝ` -/

/-- The canonical closed inclusion of the compact unit interval `unitInterval` into `ℝ` as a
morphism in `HausCat`. -/
def unitIntervalInclusion : of unitInterval ⟶ of ℝ :=
  ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Pointwise evaluation of `HausCat.unitIntervalInclusion`. -/
@[simp, grind =]
theorem unitIntervalInclusion_apply (x : unitInterval) :
    unitIntervalInclusion x = (x : ℝ) :=
  rfl

/-- Range of `HausCat.unitIntervalInclusion` is `Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =]
theorem range_unitIntervalInclusion :
    Set.range unitIntervalInclusion = Set.Icc (0 : ℝ) 1 :=
  Subtype.range_coe

/-- `HausCat.unitIntervalInclusion` is a closed embedding. -/
theorem isClosedEmbedding_unitIntervalInclusion :
    IsClosedEmbedding unitIntervalInclusion :=
  isClosed_Icc.isClosedEmbedding_subtypeVal

/-- `HausCat.unitIntervalInclusion` is an effective codescent morphism in `HausCat`, while its
range `[0, 1]` is not clopen in `ℝ` and its codomain `ℝ` is not compact. -/
theorem isEffectiveCodescent_unitIntervalInclusion :
    IsEffectiveCodescent unitIntervalInclusion ∧
      ¬IsClopen (Set.range unitIntervalInclusion) ∧
      ¬CompactSpace (of ℝ) := by
  refine ⟨isEffectiveCodescent_of_compactSpace_of_normalSpace
    isClosedEmbedding_unitIntervalInclusion, ?_, not_compactSpace_iff.mpr inferInstance⟩
  rw [range_unitIntervalInclusion]
  intro hclopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclopen.isOpen 0
    ⟨le_rfl, zero_le_one⟩
  have hmem : -ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith
  have hnonneg : (0 : ℝ) ≤ -ε / 2 := (hball hmem).1
  linarith

end HausCat

/-! ### 7. Sharpness counterexample: closed embedding in `HausCat` that is not codescent -/

section NiemytzkiCounterexample

/-- Underlying set `{z : ℝ × ℝ // 0 ≤ z.2}` of the Niemytzki tangent-disc upper half-plane. -/
private structure NiemytzkiPlane where
  /-- Coordinates in `ℝ × ℝ`. -/
  coord : ℝ × ℝ
  /-- Nonnegativity of the vertical coordinate. -/
  snd_nonneg : 0 ≤ coord.2

/-- Basic tangent-disc neighborhood of the boundary point `(x, 0)` of radius `r` in the Niemytzki
upper half-plane. -/
private def niemytzkiDisc (x r : ℝ) : Set NiemytzkiPlane :=
  {w | w.coord = (x, 0) ∨ (w.coord.1 - x) ^ 2 + (w.coord.2 - r) ^ 2 < r ^ 2}

private theorem niemytzkiDisc_mono {x r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    niemytzkiDisc x r₁ ⊆ niemytzkiDisc x r₂ := by
  rintro w (hw | hw)
  · exact Or.inl hw
  · right
    nlinarith [w.snd_nonneg, hr]

/-- The Niemytzki tangent-disc topology on the closed upper half-plane: Euclidean open balls at
strictly positive height and open discs tangent to the horizontal axis at boundary points. -/
private instance : TopologicalSpace NiemytzkiPlane where
  IsOpen s :=
    (∀ z ∈ s, 0 < z.coord.2 → ∃ r > 0, ∀ w : NiemytzkiPlane, dist w.coord z.coord < r → w ∈ s) ∧
      ∀ x : ℝ, (⟨(x, 0), le_rfl⟩ : NiemytzkiPlane) ∈ s → ∃ r > 0, niemytzkiDisc x r ⊆ s
  isOpen_univ :=
    ⟨fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩,
      fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun z hz hz_pos ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨r₁, hr₁, h₁⟩ := hs.1 z hz.1 hz_pos
      obtain ⟨r₂, hr₂, h₂⟩ := ht.1 z hz.2 hz_pos
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦
        ⟨h₁ w (hw.trans_le (min_le_left _ _)), h₂ w (hw.trans_le (min_le_right _ _))⟩⟩
    · obtain ⟨r₁, hr₁, h₁⟩ := hs.2 x hx.1
      obtain ⟨r₂, hr₂, h₂⟩ := ht.2 x hx.2
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦
        ⟨h₁ (niemytzkiDisc_mono (min_le_left _ _) hw),
          h₂ (niemytzkiDisc_mono (min_le_right _ _) hw)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun z ⟨t, htS, hzt⟩ hz_pos ↦ ?_, fun x ⟨t, htS, hxt⟩ ↦ ?_⟩
    · obtain ⟨r, hr, hsub⟩ := (hS t htS).1 z hzt hz_pos
      exact ⟨r, hr, fun w hw ↦ Set.mem_sUnion.mpr ⟨t, htS, hsub w hw⟩⟩
    · obtain ⟨r, hr, hsub⟩ := (hS t htS).2 x hxt
      exact ⟨r, hr, fun w hw ↦ Set.mem_sUnion.mpr ⟨t, htS, hsub hw⟩⟩

private theorem niemytzkiCoord_injective :
    Function.Injective NiemytzkiPlane.coord := by
  intro a b h
  cases a
  cases b
  congr

private theorem continuous_niemytzkiCoord :
    Continuous NiemytzkiPlane.coord := by
  rw [continuous_def]
  intro U hU
  refine ⟨fun z hz _ ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z.coord hz
    exact ⟨ε, hε, fun w hw ↦ hball hw⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (x, 0) hx
    refine ⟨ε / 3, by linarith, fun w hw ↦ hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    rcases hw with hw_eq | hw_disc
    · rw [hw_eq]
      exact ⟨by simpa using hε, by simpa using hε⟩
    · have h₁ : (w.coord.1 - x) ^ 2 < (ε / 3) ^ 2 := by
        nlinarith [sq_nonneg (w.coord.2 - ε / 3)]
      have h₂ : (w.coord.2 - ε / 3) ^ 2 < (ε / 3) ^ 2 := by
        nlinarith [sq_nonneg (w.coord.1 - x)]
      have habs₁ : |w.coord.1 - x| < ε := by
        rw [abs_lt]
        constructor <;> nlinarith [w.snd_nonneg]
      have habs₂ : |w.coord.2| < ε := by
        rw [abs_of_nonneg w.snd_nonneg]
        nlinarith [w.snd_nonneg]
      simpa [Real.dist_eq] using ⟨habs₁, habs₂⟩

private instance : T2Space NiemytzkiPlane :=
  T2Space.of_injective_continuous niemytzkiCoord_injective continuous_niemytzkiCoord

private theorem isOpen_niemytzkiDisc (x : ℝ) {r : ℝ} (hr : 0 < r) :
    IsOpen (niemytzkiDisc x r) := by
  refine ⟨fun z hz hz_pos ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hz with hz_eq | hz_lt
    · exfalso
      have : z.coord.2 = 0 := congrArg Prod.snd hz_eq
      linarith
    · have hopen_eucl : IsOpen {p : ℝ × ℝ | (p.1 - x) ^ 2 + (p.2 - r) ^ 2 < r ^ 2} :=
        isOpen_lt (by fun_prop) continuous_const
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_eucl z.coord hz_lt
      exact ⟨δ, hδ, fun w hw ↦ Or.inr (hball hw)⟩
  · rcases hy with hy_eq | hy_lt
    · have hyx : y = x := congrArg Prod.fst hy_eq
      subst hyx
      exact ⟨r, hr, Set.Subset.rfl⟩
    · exfalso
      nlinarith [sq_nonneg (y - x)]

/-- The horizontal boundary `{z : NiemytzkiPlane | z.coord.2 = 0}` of the Niemytzki plane. -/
private def niemytzkiAxis : Set NiemytzkiPlane :=
  {z | z.coord.2 = 0}

private theorem isClosed_niemytzkiAxis : IsClosed niemytzkiAxis :=
  isClosed_singleton.preimage (continuous_snd.comp continuous_niemytzkiCoord)

private instance : DiscreteTopology niemytzkiAxis := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro b
  let x : ℝ := b.1.coord.1
  have hb_coord : b.1.coord = (x, 0) := Prod.ext rfl b.2
  have hsingle : ({b} : Set niemytzkiAxis) = Subtype.val ⁻¹' niemytzkiDisc x 1 := by
    ext b'
    simp only [Set.mem_singleton_iff, Set.mem_preimage, niemytzkiDisc, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact Or.inl hb_coord
    · rintro (heq | hlt)
      · exact Subtype.ext (niemytzkiCoord_injective (heq.trans hb_coord.symm))
      · exfalso
        have hb'₂ : b'.1.coord.2 = 0 := b'.2
        nlinarith [sq_nonneg (b'.1.coord.1 - x)]
  rw [hsingle]
  exact (isOpen_niemytzkiDisc x zero_lt_one).preimage continuous_subtype_val

private def niemytzkiAxisEquivReal : ℝ ≃ niemytzkiAxis where
  toFun x := ⟨⟨(x, 0), le_rfl⟩, rfl⟩
  invFun b := b.1.coord.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨x, y⟩, _⟩, hy₀ : y = 0⟩
    subst hy₀
    rfl

private def niemytzkiRatPoint (q : ℚ × {q : ℚ // 0 < q}) : NiemytzkiPlane :=
  ⟨(q.1, q.2.1), le_of_lt (Rat.cast_pos.mpr q.2.2)⟩

private theorem denseRange_niemytzkiRatPoint :
    Dense (Set.range niemytzkiRatPoint) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨z₀, hz₀⟩
  have hex_pos : ∃ z ∈ U, 0 < z.coord.2 := by
    rcases lt_or_eq_of_le z₀.snd_nonneg with hz_pos | hz_eq
    · exact ⟨z₀, hz₀, hz_pos⟩
    · have hz₀_mk : (⟨(z₀.coord.1, 0), le_rfl⟩ : NiemytzkiPlane) = z₀ :=
        niemytzkiCoord_injective (Prod.ext rfl hz_eq)
      obtain ⟨r, hr, hdisc⟩ := hU.2 z₀.coord.1 (hz₀_mk.symm ▸ hz₀)
      refine ⟨⟨(z₀.coord.1, r), hr.le⟩, hdisc (Or.inr ?_), hr⟩
      nlinarith
  obtain ⟨z, hzU, hz_pos⟩ := hex_pos
  obtain ⟨r, hr, hball⟩ := hU.1 z hzU hz_pos
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (lt_add_of_pos_right z.coord.1 hr)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right z.coord.2 hr)
  have hq₂_pos : 0 < q₂ := Rat.cast_pos.mp (hz_pos.trans hq₂_lo)
  refine ⟨niemytzkiRatPoint (q₁, ⟨q₂, hq₂_pos⟩), hball _ ?_, ⟨(q₁, ⟨q₂, hq₂_pos⟩), rfl⟩⟩
  rw [Prod.dist_eq, max_lt_iff]
  have hd₁ : |(q₁ : ℝ) - z.coord.1| < r := by
    rw [abs_of_pos (sub_pos.mpr hq₁_lo)]
    linarith
  have hd₂ : |(q₂ : ℝ) - z.coord.2| < r := by
    rw [abs_of_pos (sub_pos.mpr hq₂_lo)]
    linarith
  simpa [Real.dist_eq] using ⟨hd₁, hd₂⟩

private theorem not_extendsCompletelySeparableOpens_niemytzkiAxis :
    ¬ExtendsCompletelySeparableOpens (Subtype.val : niemytzkiAxis → NiemytzkiPlane) := by
  classical
  intro hext
  have hsep (S : Set niemytzkiAxis) : AreCompletelySeparable S Sᶜ :=
    ⟨⟨fun b ↦ if b ∈ S then 0 else 1, continuous_of_discreteTopology⟩,
      fun _ hb ↦ by simp [hb], fun _ (hb : _ ∉ S) ↦ by simp [hb]⟩
  choose U V hU hV hUV hpU hpV using fun S : Set niemytzkiAxis ↦
    hext (isOpen_discrete S) (isOpen_discrete Sᶜ) (hsep S)
  let D₀ : Set NiemytzkiPlane := Set.range niemytzkiRatPoint
  have hD₀_dense : Dense D₀ := denseRange_niemytzkiRatPoint
  have hD₀_count : D₀.Countable := Set.countable_range niemytzkiRatPoint
  have hsub {S₁ S₂ : Set niemytzkiAxis} (h : U S₁ ∩ D₀ = U S₂ ∩ D₀) : S₁ ⊆ S₂ := by
    intro b hb₁
    by_contra hb₂
    have hb_mem : (b : NiemytzkiPlane) ∈ U S₁ ∩ V S₂ := by
      have h₁ : b ∈ Subtype.val ⁻¹' U S₁ := (hpU S₁).symm ▸ hb₁
      have h₂ : b ∈ Subtype.val ⁻¹' V S₂ := (hpV S₂).symm ▸ hb₂
      exact ⟨h₁, h₂⟩
    obtain ⟨d, ⟨hdU₁, hdV₂⟩, hdD₀⟩ :=
      hD₀_dense.inter_open_nonempty (U S₁ ∩ V S₂) ((hU S₁).inter (hV S₂)) ⟨b, hb_mem⟩
    have hdU₂ : d ∈ U S₂ := by
      have hd_inter : d ∈ U S₁ ∩ D₀ := ⟨hdU₁, hdD₀⟩
      rw [h] at hd_inter
      exact hd_inter.1
    exact Set.disjoint_left.mp (hUV S₂) hdU₂ hdV₂
  let φ : Set niemytzkiAxis → 𝒫 D₀ := fun S ↦ ⟨U S ∩ D₀, Set.inter_subset_right⟩
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ h
    have h' : U S₁ ∩ D₀ = U S₂ ∩ D₀ := congrArg Subtype.val h
    exact (hsub h').antisymm (hsub h'.symm)
  have hcard_axis : Cardinal.mk niemytzkiAxis = Cardinal.continuum := by
    rw [← Cardinal.mk_congr niemytzkiAxisEquivReal, Cardinal.mk_real]
  have hle : (2 : Cardinal) ^ Cardinal.continuum ≤ Cardinal.continuum := by
    calc
      (2 : Cardinal) ^ Cardinal.continuum = (2 : Cardinal) ^ Cardinal.mk niemytzkiAxis := by
        rw [hcard_axis]
      _ = Cardinal.mk (Set niemytzkiAxis) := (Cardinal.mk_set).symm
      _ ≤ Cardinal.mk (𝒫 D₀) := Cardinal.mk_le_of_injective hφ_inj
      _ = (2 : Cardinal) ^ Cardinal.mk D₀ := Cardinal.mk_powerset D₀
      _ ≤ (2 : Cardinal) ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left (by norm_num) hD₀_count.le_aleph0
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  exact (Cardinal.cantor Cardinal.continuum).not_ge hle

/-- Not every regular monomorphism in `HausCat` is a codescent morphism: the closed embedding of
the discrete horizontal axis into the Niemytzki tangent-disc upper half-plane is a regular
monomorphism in `HausCat` that fails to extend completely separable open subsets and is neither a
codescent morphism nor an effective codescent morphism. -/
theorem HausCat.exists_isRegularMono_not_isCodescent :
    ∃ (B E : HausCat.{0}) (p : B ⟶ E),
      IsRegularMono p ∧ IsClosedEmbedding p ∧ ¬ExtendsCompletelySeparableOpens p ∧
        ¬IsUniversalRegularMono p ∧ ¬IsCodescent p ∧ ¬IsEffectiveCodescent p := by
  let B : HausCat.{0} := HausCat.of niemytzkiAxis
  let E : HausCat.{0} := HausCat.of NiemytzkiPlane
  let p : B ⟶ E := HausCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hp_ce : IsClosedEmbedding p := isClosed_niemytzkiAxis.isClosedEmbedding_subtypeVal
  have hp_reg : IsRegularMono p := (HausCat.isRegularMono_iff_isClosedEmbedding p).mpr hp_ce
  have hnot_ext : ¬ExtendsCompletelySeparableOpens p :=
    not_extendsCompletelySeparableOpens_niemytzkiAxis
  have hnot_urm : ¬IsUniversalRegularMono p :=
    fun h ↦ hnot_ext (HausCat.extendsCompletelySeparableOpens_of_isUniversalRegularMono h)
  have hnot_codesc : ¬IsCodescent p :=
    fun h ↦ hnot_urm ((isCodescent_iff_isUniversalRegularMono p).mp h)
  have hnot_eff : ¬IsEffectiveCodescent p :=
    fun h ↦ hnot_codesc h.isCodescent
  exact ⟨B, E, p, hp_reg, hp_ce, hnot_ext, hnot_urm, hnot_codesc, hnot_eff⟩

/-- Existence of a regular monomorphism in `HausCat` that is not a codescent morphism. -/
theorem exists_isRegularMono_not_isCodescent_hausCat :
    ∃ (B E : HausCat.{0}) (p : B ⟶ E), IsRegularMono p ∧ ¬IsCodescent p := by
  obtain ⟨B, E, p, hreg, _, _, _, hnot, _⟩ := HausCat.exists_isRegularMono_not_isCodescent
  exact ⟨B, E, p, hreg, hnot⟩

end NiemytzkiCounterexample

end Papers.arxiv_2607_22395
