module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.OrderedRamsey
public import Papers.arxiv_2606_16955.PicturesAmalg

/-!
# Clean Partite Lemma and Clean Ramsey Conglomerate Warm-Up

Formalization of the finite picture-iteration engine, the Clean Partite Lemma (`prop:CPL`), and
the Clean Ramsey Conglomerate warm-up (`prop:warmup`) from Section 5 of
Azócar Carvajal–Basu–Reiher–Rödl–Santos–Schacht, *Canonical Ramsey theorem for graphs with clean
intersections* (`arXiv:2606.16955`), verified under standard Lean axioms.

## Main declarations

* `WeakMonoArrow`: monochromaticity partition arrow for weak conglomerates.
* `Picture.mapEquiv`, `pictureZeroFin`: transport of a picture along a vertex equivalence and the
  finite-universe version of picture zero.
* `AmalgStepSpec`, `IsAmalgClosure`, `exists_amalgClosure`, `exists_picture_iter_conglomerate`:
  inductive picture amalgamation tower over a weak conglomerate and its invariants (cleanliness,
  clique number, and monochromaticity).
* `exists_clean_partite_conglomerate` (`prop:CPL`): every finite partite `F`-system with clean
  intersections admits a clean partite `(L, ℒ_F)`-conglomerate with the monochromaticity arrow,
  distance-preserving copies of `L`, and preserved clique number and extended odd girth.
* `exists_clean_ordered_conglomerate_warmup` (`prop:warmup`): every finite ordered `F`-system with
  clean intersections admits a clean ordered `(B, ℬ_F)`-conglomerate with the monochromaticity
  arrow and preserved clique number.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

private lemma weakConglomerate_ext {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    {c₁ c₂ : WeakConglomerate F B G ℬ_F}
    (hF : c₁.copiesF = c₂.copiesF) (hB : c₁.copiesB = c₂.copiesB) : c₁ = c₂ := by
  rcases c₁ with ⟨f₁, b₁, _⟩
  rcases c₂ with ⟨f₂, b₂, _⟩
  dsimp at hF hB
  subst hF
  subst hB
  rfl

/-! ### 1. Weak Monochromaticity Partition Arrow -/

section WeakMono

variable {W V₁ V₂ : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}

/-- Monochromaticity partition arrow for a weak `(B, ℬ_F)`-conglomerate `cg`: every `r`-coloring
of `cg.copiesF` admits a copy `ι ∈ cg.copiesB` monochromatic on `{ι.comp f | f ∈ ℬ_F}`. -/
def WeakMonoArrow (cg : WeakConglomerate F B G ℬ_F) (r : ℕ) : Prop :=
  ∀ φ : cg.copiesF → Fin r, ∃ (ι : B ↪g G) (hι : ι ∈ cg.copiesB),
    ∀ (f₁ : F ↪g B) (hf₁ : f₁ ∈ ℬ_F) (f₂ : F ↪g B) (hf₂ : f₂ ∈ ℬ_F),
      φ ⟨ι.comp f₁, cg.isSemiInduced ι hι f₁ hf₁⟩ =
      φ ⟨ι.comp f₂, cg.isSemiInduced ι hι f₂ hf₂⟩

/-- Definitional unfolding of `WeakMonoArrow`. -/
theorem weakMonoArrow_def (cg : WeakConglomerate F B G ℬ_F) (r : ℕ) :
    WeakMonoArrow cg r =
      (∀ φ : cg.copiesF → Fin r, ∃ (ι : B ↪g G) (hι : ι ∈ cg.copiesB),
        ∀ (f₁ : F ↪g B) (hf₁ : f₁ ∈ ℬ_F) (f₂ : F ↪g B) (hf₂ : f₂ ∈ ℬ_F),
          φ ⟨ι.comp f₁, cg.isSemiInduced ι hι f₁ hf₁⟩ =
          φ ⟨ι.comp f₂, cg.isSemiInduced ι hι f₂ hf₂⟩) :=
  rfl

@[simp]
theorem weakMonoArrow_iff {cg : WeakConglomerate F B G ℬ_F} {r : ℕ} :
    WeakMonoArrow cg r ↔
      ∀ φ : cg.copiesF → Fin r, ∃ (ι : B ↪g G) (hι : ι ∈ cg.copiesB),
        ∀ (f₁ : F ↪g B) (hf₁ : f₁ ∈ ℬ_F) (f₂ : F ↪g B) (hf₂ : f₂ ∈ ℬ_F),
          φ ⟨ι.comp f₁, cg.isSemiInduced ι hι f₁ hf₁⟩ =
          φ ⟨ι.comp f₂, cg.isSemiInduced ι hι f₂ hf₂⟩ :=
  Iff.rfl

end WeakMono

/-! ### 2. Transport of Pictures Along Vertex Equivalences -/

namespace Picture

variable {W V₁ V₂ VP VP' : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}

/-- Transport a picture along a vertex equivalence `e : VP ≃ VP'`. -/
def mapEquiv (P : Picture cg VP) (e : VP ≃ VP') : Picture cg VP' where
  graph := P.graph.mapEquiv e
  copiesF := (P.graph.isoMapEquiv e).toEmbedding.comp '' P.copiesF
  copiesB := (P.graph.isoMapEquiv e).toEmbedding.comp '' P.copiesB
  isInducedSubsystem := by
    rintro _ ⟨j, hj, rfl⟩ f
    have hcomp : ((P.graph.isoMapEquiv e).toEmbedding.comp j).comp f =
        (P.graph.isoMapEquiv e).toEmbedding.comp (j.comp f) := rfl
    have hinj : Function.Injective
        (fun f : F ↪g P.graph.graph => (P.graph.isoMapEquiv e).toEmbedding.comp f) :=
      fun _ _ h => DFunLike.ext _ _ fun x =>
        (P.graph.isoMapEquiv e).injective (DFunLike.congr_fun h x)
    rw [hcomp, hinj.mem_set_image]
    exact P.isInducedSubsystem j hj f
  projF_mem := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := P.projF_mem f hf
    exact ⟨g, hg, fun x => by simp [hfg x]⟩
  projB_mem := by
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨j₀, hj₀, hjj₀⟩ := P.projB_mem j hj
    exact ⟨j₀, hj₀, fun v => by simp [hjj₀ v]⟩

@[simp]
theorem mapEquiv_graph (P : Picture cg VP) (e : VP ≃ VP') :
    (P.mapEquiv e).graph = P.graph.mapEquiv e := rfl

@[simp]
theorem mapEquiv_copiesF (P : Picture cg VP) (e : VP ≃ VP') :
    (P.mapEquiv e).copiesF = (P.graph.isoMapEquiv e).toEmbedding.comp '' P.copiesF := rfl

@[simp]
theorem mapEquiv_copiesB (P : Picture cg VP) (e : VP ≃ VP') :
    (P.mapEquiv e).copiesB = (P.graph.isoMapEquiv e).toEmbedding.comp '' P.copiesB := rfl

/-- Canonical picture embedding `P → P.mapEquiv e`. -/
def toPictureCopyMapEquiv (P : Picture cg VP) (e : VP ≃ VP') :
    PictureCopy P (P.mapEquiv e) where
  toPartiteEmbedding := P.graph.embMapEquiv e
  mapF := fun f hf => ⟨f, hf, rfl⟩
  mapB := fun j hj => ⟨j, hj, rfl⟩

/-- Inverse picture embedding `P.mapEquiv e → P`. -/
def fromPictureCopyMapEquiv (P : Picture cg VP) (e : VP ≃ VP') :
    PictureCopy (P.mapEquiv e) P :=
  let φ : PartiteEmbedding (P.mapEquiv e).graph P.graph :=
    { toEmbedding := (P.graph.isoMapEquiv e).symm.toEmbedding
      part_comp := fun _ => rfl }
  { toPartiteEmbedding := φ
    mapF := by
      rw [mapEquiv_copiesF]
      rintro _ ⟨f, hf, rfl⟩
      have h : φ.toEmbedding.comp ((P.graph.isoMapEquiv e).toEmbedding.comp f) = f :=
        DFunLike.ext _ _ fun x => e.symm_apply_apply (f x)
      rwa [h]
    mapB := by
      rw [mapEquiv_copiesB]
      rintro _ ⟨j, hj, rfl⟩
      have h : φ.toEmbedding.comp ((P.graph.isoMapEquiv e).toEmbedding.comp j) = j :=
        DFunLike.ext _ _ fun v => e.symm_apply_apply (j v)
      rwa [h] }

theorem mapEquiv_copiesB_nonempty {P : Picture cg VP} (e : VP ≃ VP')
    (hne : P.copiesB.Nonempty) : (P.mapEquiv e).copiesB.Nonempty :=
  hne.image _

theorem mapEquiv_cliqueNum [Finite VP] [Finite VP'] (P : Picture cg VP) (e : VP ≃ VP') :
    (P.mapEquiv e).graph.graph.cliqueNum = P.graph.graph.cliqueNum :=
  cliqueNum_eq_of_copy_of_hom (P.graph.isoMapEquiv e).toCopy (P.graph.isoMapEquiv e).symm.toHom

theorem mapEquiv_isClean {P : Picture cg VP} (e : VP ≃ VP') (hP : P.IsClean) :
    (P.mapEquiv e).IsClean := by
  let eIso : P.graph.graph ≃g (P.mapEquiv e).graph.graph := P.graph.isoMapEquiv e
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
    have hfne : f₁ ≠ f₂ := fun h => hne (congrArg (P.graph.isoMapEquiv e).toEmbedding.comp h)
    have hr : ∀ f : F ↪g P.graph.graph,
        Set.range (eIso.toEmbedding.comp f) = eIso.toEmbedding '' Set.range f := fun f =>
      Set.ext fun v => ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩
    change HasCleanIntersection _
      (Set.range (eIso.toEmbedding.comp f₁)) (Set.range (eIso.toEmbedding.comp f₂))
    rw [hr f₁, hr f₂]
    exact (hasCleanIntersection_image_iff eIso.toEmbedding).mpr (hP.cleanF hf₁ hf₂ hfne)
  · rintro _ ⟨j, hj, rfl⟩ _ ⟨f, hf, rfl⟩ hnot
    have hnot' : ¬ ∃ f₀ ∈ ℬ_F, j.comp f₀ = f := by
      rintro ⟨f₀, hf₀, heq⟩
      exact hnot ⟨f₀, hf₀, congrArg (P.graph.isoMapEquiv e).toEmbedding.comp heq⟩
    have hrj : Set.range (eIso.toEmbedding.comp j) = eIso.toEmbedding '' Set.range j :=
      Set.ext fun v => ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩
    have hrf : Set.range (eIso.toEmbedding.comp f) = eIso.toEmbedding '' Set.range f :=
      Set.ext fun v => ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩
    change HasCleanIntersection _
      (Set.range (eIso.toEmbedding.comp j)) (Set.range (eIso.toEmbedding.comp f))
    rw [hrj, hrf]
    exact (hasCleanIntersection_image_iff eIso.toEmbedding).mpr (hP.cleanBF j hj f hf hnot')
  · rintro _ ⟨j₁, hj₁, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ hne
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg (P.graph.isoMapEquiv e).toEmbedding.comp h)
    have hrj : ∀ j : B ↪g P.graph.graph,
        Set.range (eIso.toEmbedding.comp j) = eIso.toEmbedding '' Set.range j := fun j =>
      Set.ext fun v => ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩
    have hrf : ∀ f : F ↪g P.graph.graph,
        Set.range (eIso.toEmbedding.comp f) = eIso.toEmbedding '' Set.range f := fun f =>
      Set.ext fun v => ⟨fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩, fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩
    rcases hP.cleanBB hj₁ hj₂ hjne with hcl | ⟨f₁, hf₁, f₂, hf₂, heq, hr⟩
    · refine Or.inl ?_
      change HasCleanIntersection _
        (Set.range (eIso.toEmbedding.comp j₁)) (Set.range (eIso.toEmbedding.comp j₂))
      rw [hrj j₁, hrj j₂]
      exact (hasCleanIntersection_image_iff eIso.toEmbedding).mpr hcl
    · refine Or.inr ⟨f₁, hf₁, f₂, hf₂, congrArg (P.graph.isoMapEquiv e).toEmbedding.comp heq, ?_⟩
      change Set.range (eIso.toEmbedding.comp j₁) ∩ Set.range (eIso.toEmbedding.comp j₂) =
        Set.range (eIso.toEmbedding.comp (j₁.comp f₁))
      rw [hrj j₁, hrj j₂, hrf (j₁.comp f₁), ← Set.image_inter eIso.toEmbedding.injective, hr]

end Picture

/-! ### 3. Inductive Picture Amalgamation Tower -/

section PictureIteration

/-- Finiteness of the vertex type of `pictureZero cg`. -/
theorem finite_copiesB_prod {W V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    (cg : WeakConglomerate F B G ℬ_F) : Finite (cg.copiesB × V₁) := by
  have : Finite (B ↪g G) := DFunLike.finite _
  infer_instance

/-- Universe-shrunk version of `pictureZero cg` with vertex type `Fin _ : Type`. -/
noncomputable def pictureZeroFin {W V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    (cg : WeakConglomerate F B G ℬ_F) :
    Picture cg (Fin (@Fintype.card (cg.copiesB × V₁)
      (@Fintype.ofFinite _ (finite_copiesB_prod cg)))) :=
  (pictureZero cg).mapEquiv
    (@Fintype.equivFin (cg.copiesB × V₁) (@Fintype.ofFinite _ (finite_copiesB_prod cg)))

/-- Step specification parameterizing horizontal amalgamations in `IsAmalgClosure`. -/
structure AmalgStepSpec {W V₁ V₂ : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
    {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} (cg : WeakConglomerate F B G ℬ_F) where
  /-- Invariant required of each horizontal amalgamation step. -/
  pred : ∀ {VP : Type} (P : Picture cg VP) (g : F ↪g G),
    g ∈ cg.copiesF → ∀ {VH : Type} (H : PartiteGraph F VH),
    PartiteConglomerate (P.constituentSys g) H → Prop

/-- Inductive finite picture-amalgamation tower starting from `pictureZeroFin` and amalgamating
successively over copies `g ∈ S` of `F` in `G`. -/
inductive IsAmalgClosure {W V₁ V₂ : Type*} [Finite W] [Finite V₁] [Finite V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    (cg : WeakConglomerate F B G ℬ_F)
    (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    (r : ℕ) (StepSpec : AmalgStepSpec cg) :
    ∀ (VP : Type), Picture cg VP → Set (F ↪g G) → Prop
  | base :
      IsAmalgClosure cg hru r StepSpec _ (pictureZeroFin cg) ∅
  | step {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
      (hP : IsAmalgClosure cg hru r StepSpec VP P S) (g : F ↪g G) (hg : g ∈ cg.copiesF)
      (VH : Type) [Finite VH] (H : PartiteGraph F VH)
      (cong : PartiteConglomerate (P.constituentSys g) H)
      (hne : cong.copiesL.Nonempty)
      (hmono : PartiteMonoArrow cong r)
      (hclq : H.graph.cliqueNum = (P.constituentGraph g).graph.cliqueNum)
      (hstep : StepSpec.pred P g hg H cong) :
      IsAmalgClosure cg hru r StepSpec (AmalgVert P g H cong) (P.amalg g hg hru H cong)
        (insert g S)

namespace IsAmalgClosure

variable {W V₁ V₂ : Type*} [Finite W] [Finite V₁] [Finite V₂]
  {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
  {cg : WeakConglomerate F B G ℬ_F}
  {hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF}
  {r : ℕ} {StepSpec : AmalgStepSpec cg}

/-- Every picture in `IsAmalgClosure` has a finite vertex type. -/
theorem finite {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S) : Finite VP := by
  induction h with
  | base => infer_instance
  | @step VP₀ P₀ _ _ g _ VH hVH H cong _ _ _ _ ih =>
    have : Finite VP₀ := ih
    have : Finite VH := hVH
    have : Finite (ConstituentVert P₀ g) := Subtype.finite
    have : Finite (PartiteEmbedding (P₀.constituentGraph g) H) := DFunLike.finite _
    have : Fintype VH := Fintype.ofFinite _
    have : Fintype cong.copiesL := Fintype.ofFinite _
    have : Fintype { v : VP₀ // P₀.graph.part v ∉ Set.range g } := Fintype.ofFinite _
    infer_instance

/-- If `cg.copiesB` is nonempty, every picture in `IsAmalgClosure` has nonempty `copiesB`. -/
theorem copiesB_nonempty {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S) (hBne : cg.copiesB.Nonempty) :
    P.copiesB.Nonempty := by
  induction h with
  | base =>
    obtain ⟨j₀, hj₀⟩ := hBne
    exact Picture.mapEquiv_copiesB_nonempty _ ⟨pictureZeroCopyB cg ⟨j₀, hj₀⟩, ⟨j₀, hj₀⟩, rfl⟩
  | step _ _ _ _ _ _ hne _ _ _ ih =>
    obtain ⟨ι₀, hι₀⟩ := hne
    obtain ⟨j₀, hj₀⟩ := ih
    exact ⟨_, ⟨⟨ι₀, hι₀⟩, j₀, hj₀, rfl⟩⟩

/-- If `cg.copiesB` is nonempty, every picture in `IsAmalgClosure` preserves `B.cliqueNum`. -/
theorem cliqueNum_eq {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S) (hBne : cg.copiesB.Nonempty) :
    P.graph.graph.cliqueNum = B.cliqueNum := by
  induction h with
  | base =>
    have : Finite (cg.copiesB × V₁) := finite_copiesB_prod cg
    exact (Picture.mapEquiv_cliqueNum (pictureZero cg) _).trans (pictureZero_cliqueNum hBne)
  | step hP g hg _ H cong hne _ hclq _ ih =>
    have : Finite _ := hP.finite
    exact (amalg_cliqueNum_eq _ g hg hru H cong hne hclq).trans ih

/-- Cleanliness along `IsAmalgClosure` when `cg` satisfies weak `(F, F)` and `(B, F)` cleanliness
and each horizontal step has pairwise clean `copiesF` (`lem:pict-cl`). -/
theorem isClean_of_weak {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S)
    (hℬclean : ℬ_F.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂))
    (hcgF : cg.copiesF.Pairwise fun f₁ f₂ => HasCleanIntersection G (Set.range f₁) (Set.range f₂))
    (hcgBF : ∀ j ∈ cg.copiesB, ∀ fs ∈ cg.copiesF,
      (¬ ∃ f ∈ ℬ_F, j.comp f = fs) → HasCleanIntersection G (Set.range j) (Set.range fs))
    (hstepClean : ∀ {VP₀ : Type} (P₀ : Picture cg VP₀) (g : F ↪g G) (hg : g ∈ cg.copiesF)
      {VH : Type} (H : PartiteGraph F VH) (cong : PartiteConglomerate (P₀.constituentSys g) H),
      P₀.IsClean → StepSpec.pred P₀ g hg H cong →
      cong.copiesF.Pairwise fun k₁ k₂ =>
        HasCleanIntersection H.graph (Set.range k₁) (Set.range k₂)) :
    P.IsClean := by
  induction h with
  | base => exact Picture.mapEquiv_isClean _ (pictureZero_isClean cg hℬclean)
  | step _ g hg _ H cong _ _ _ hstep ih =>
    exact amalg_isClean_of_clean_weak _ g hg hru H cong ih
      (hstepClean _ g hg H cong ih hstep) hcgF hcgBF

/-- Cleanliness along `IsAmalgClosure` when each horizontal conglomerate is clean (`lem:1738`),
requiring no cleanliness hypothesis on `cg`. -/
theorem isClean_of_clean_cong {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S)
    (hℬclean : ℬ_F.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂))
    (hstepClean : ∀ {VP₀ : Type} (P₀ : Picture cg VP₀) (g : F ↪g G) (hg : g ∈ cg.copiesF)
      {VH : Type} (H : PartiteGraph F VH) (cong : PartiteConglomerate (P₀.constituentSys g) H),
      P₀.IsClean → StepSpec.pred P₀ g hg H cong → cong.toWeakConglomerate.IsClean) :
    P.IsClean := by
  induction h with
  | base => exact Picture.mapEquiv_isClean _ (pictureZero_isClean cg hℬclean)
  | step _ g hg _ H cong _ _ _ hstep ih =>
    exact amalg_isClean_of_clean_cong _ g hg hru H cong ih (hstepClean _ g hg H cong ih hstep)

/-- Monochromaticity lifting from `pictureZero cg` across all processed constituents `S`. -/
theorem mono_pictureZero {VP : Type} {P : Picture cg VP} {S : Set (F ↪g G)}
    (h : IsAmalgClosure cg hru r StepSpec VP P S) (φ : P.copiesF → Fin r) :
    ∃ em : PictureCopy (pictureZero cg) P,
      ∀ β ∈ S, ∀ (f₁ : F ↪g (pictureZero cg).graph.graph) (hf₁ : f₁ ∈ (pictureZero cg).copiesF)
        (f₂ : F ↪g (pictureZero cg).graph.graph) (hf₂ : f₂ ∈ (pictureZero cg).copiesF),
        (pictureZero cg).projF f₁ hf₁ = β → (pictureZero cg).projF f₂ hf₂ = β →
        φ ⟨em.toEmbedding.comp f₁, em.mapF f₁ hf₁⟩ =
          φ ⟨em.toEmbedding.comp f₂, em.mapF f₂ hf₂⟩ := by
  induction h with
  | base =>
    exact ⟨Picture.toPictureCopyMapEquiv (pictureZero cg) _, fun _ hβ => False.elim hβ⟩
  | step _ g hg _ H cong _ hmono _ _ ih =>
    exact amalg_mono_step (pictureZero cg) _ g hg hru H cong _ hmono ih φ

/-- Terminal monochromaticity partition arrow `WeakMonoArrow P.toWeakConglomerate r` when
`S = cg.copiesF`. -/
theorem weakMonoArrow {VP : Type} {P : Picture cg VP}
    (h : IsAmalgClosure cg hru r StepSpec VP P cg.copiesF)
    (hcgBne : cg.copiesB.Nonempty) (hcgMono : WeakMonoArrow cg r) :
    WeakMonoArrow P.toWeakConglomerate r := by
  classical
  intro φ
  by_cases hℬne : ℬ_F.Nonempty
  · obtain ⟨em, hem⟩ := h.mono_pictureZero φ
    obtain ⟨j₀, hj₀⟩ := hcgBne
    obtain ⟨f₀, hf₀⟩ := hℬne
    let k₀ : F ↪g (pictureZero cg).graph.graph := (pictureZeroCopyB cg ⟨j₀, hj₀⟩).comp f₀
    have hk₀ : k₀ ∈ (pictureZero cg).copiesF := ⟨⟨j₀, hj₀⟩, f₀, hf₀, rfl⟩
    let c₀ : Fin r := φ ⟨em.toEmbedding.comp k₀, em.mapF k₀ hk₀⟩
    let χ : cg.copiesF → Fin r := fun ⟨β, _⟩ =>
      if hex : ∃ (j : cg.copiesB) (f : F ↪g B) (hf : f ∈ ℬ_F),
          (pictureZero cg).projF ((pictureZeroCopyB cg j).comp f) ⟨j, f, hf, rfl⟩ = β then
        let j := Classical.choose hex
        let f := Classical.choose (Classical.choose_spec hex)
        let hf := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
        φ ⟨em.toEmbedding.comp ((pictureZeroCopyB cg j).comp f), em.mapF _ ⟨j, f, hf, rfl⟩⟩
      else c₀
    obtain ⟨j, hj, hjmono⟩ := hcgMono χ
    have hχ_eq : ∀ (f : F ↪g B) (hf : f ∈ ℬ_F),
        χ ⟨j.comp f, cg.isSemiInduced j hj f hf⟩ =
          φ ⟨em.toEmbedding.comp ((pictureZeroCopyB cg ⟨j, hj⟩).comp f),
            em.mapF _ ⟨⟨j, hj⟩, f, hf, rfl⟩⟩ := by
      intro f hf
      have hex : ∃ (j' : cg.copiesB) (f' : F ↪g B) (hf' : f' ∈ ℬ_F),
          (pictureZero cg).projF ((pictureZeroCopyB cg j').comp f') ⟨j', f', hf', rfl⟩ =
            j.comp f :=
        ⟨⟨j, hj⟩, f, hf, (pictureZero cg).projF_eq_of_part _ fun _ => rfl⟩
      dsimp only [χ]
      split_ifs
      exact hem (j.comp f) (cg.isSemiInduced j hj f hf)
        _ ⟨_, _, (Classical.choose_spec (Classical.choose_spec hex)).1, rfl⟩
        _ ⟨⟨j, hj⟩, f, hf, rfl⟩
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
        ((pictureZero cg).projF_eq_of_part _ fun _ => rfl)
    refine ⟨em.toEmbedding.comp (pictureZeroCopyB cg ⟨j, hj⟩),
      em.mapB _ ⟨⟨j, hj⟩, rfl⟩, fun f₁ hf₁ f₂ hf₂ => ?_⟩
    have hcomp1 : (em.toEmbedding.comp (pictureZeroCopyB cg ⟨j, hj⟩)).comp f₁ =
        em.toEmbedding.comp ((pictureZeroCopyB cg ⟨j, hj⟩).comp f₁) := rfl
    have hcomp2 : (em.toEmbedding.comp (pictureZeroCopyB cg ⟨j, hj⟩)).comp f₂ =
        em.toEmbedding.comp ((pictureZeroCopyB cg ⟨j, hj⟩).comp f₂) := rfl
    have h1 : φ ⟨(em.toEmbedding.comp (pictureZeroCopyB cg ⟨j, hj⟩)).comp f₁,
        (P.isInducedSubsystem _ (em.mapB _ ⟨⟨j, hj⟩, rfl⟩) f₁).mpr hf₁⟩ =
        χ ⟨j.comp f₁, cg.isSemiInduced j hj f₁ hf₁⟩ :=
      (congrArg φ (Subtype.ext hcomp1)).trans (hχ_eq f₁ hf₁).symm
    have h2 : φ ⟨(em.toEmbedding.comp (pictureZeroCopyB cg ⟨j, hj⟩)).comp f₂,
        (P.isInducedSubsystem _ (em.mapB _ ⟨⟨j, hj⟩, rfl⟩) f₂).mpr hf₂⟩ =
        χ ⟨j.comp f₂, cg.isSemiInduced j hj f₂ hf₂⟩ :=
      (congrArg φ (Subtype.ext hcomp2)).trans (hχ_eq f₂ hf₂).symm
    exact h1.trans ((hjmono f₁ hf₁ f₂ hf₂).trans h2.symm)
  · obtain ⟨j₀, hj₀⟩ := hcgBne
    obtain ⟨ι₀, hι₀, _⟩ := pictureZero_copy_exists cg hj₀
    obtain ⟨em, _⟩ := h.mono_pictureZero φ
    exact ⟨em.toEmbedding.comp ι₀, em.mapB ι₀ hι₀, fun f₁ hf₁ => (hℬne ⟨f₁, hf₁⟩).elim⟩

end IsAmalgClosure

/-- Existence of a complete `IsAmalgClosure` over `cg.copiesF` whenever every constituent
admits a step conglomerate satisfying `StepSpec`. -/
theorem exists_amalgClosure {W V₁ V₂ : Type*} [Finite W] [Finite V₁] [Finite V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}
    (cg : WeakConglomerate F B G ℬ_F)
    (hru : Set.InjOn (fun h : F ↪g G => Set.range h) cg.copiesF)
    (r : ℕ) (StepSpec : AmalgStepSpec cg)
    (hstep : ∀ {VP : Type} [Finite VP] (P : Picture cg VP) (g : F ↪g G) (hg : g ∈ cg.copiesF),
      ∃ (VH : Type) (_ : Finite VH) (H : PartiteGraph F VH)
        (cong : PartiteConglomerate (P.constituentSys g) H),
        cong.copiesL.Nonempty ∧ PartiteMonoArrow cong r ∧
        H.graph.cliqueNum = (P.constituentGraph g).graph.cliqueNum ∧
        StepSpec.pred P g hg H cong) :
    ∃ (VP : Type) (P : Picture cg VP), IsAmalgClosure cg hru r StepSpec VP P cg.copiesF := by
  classical
  have : Finite (F ↪g G) := DFunLike.finite _
  have : Fintype cg.copiesF := Fintype.ofFinite _
  have hlist : ∀ (L : List (F ↪g G)), (∀ g ∈ L, g ∈ cg.copiesF) →
      ∃ (VP : Type) (P : Picture cg VP),
        IsAmalgClosure cg hru r StepSpec VP P { g | g ∈ L } := by
    intro L
    induction L with
    | nil =>
      intro _
      have hemp : ({ g | g ∈ ([] : List (F ↪g G)) } : Set (F ↪g G)) = ∅ := by ext; simp
      rw [hemp]
      exact ⟨_, _, IsAmalgClosure.base⟩
    | cons g L' ih =>
      intro hL
      obtain ⟨VP, P, hP⟩ := ih fun h hh => hL h (List.mem_cons_of_mem g hh)
      have : Finite VP := hP.finite
      have hg : g ∈ cg.copiesF := hL g (List.mem_cons_self ..)
      obtain ⟨VH, _, H, cong, hne, hmono, hclq, hsp⟩ := hstep P g hg
      have hset : { h | h ∈ g :: L' } = insert g { h | h ∈ L' } := by ext; simp
      rw [hset]
      exact ⟨_, _, IsAmalgClosure.step hP g hg VH H cong hne hmono hclq hsp⟩
  let L : List (F ↪g G) := cg.copiesF.toFinset.toList
  have hLmem : ∀ g ∈ L, g ∈ cg.copiesF := fun g hg =>
    Set.mem_toFinset.mp (Finset.mem_toList.mp hg)
  have hLeq : { g | g ∈ L } = cg.copiesF := by
    ext g; simp [L]
  obtain ⟨VP, P, hP⟩ := hlist L hLmem
  exact ⟨VP, P, hLeq ▸ hP⟩

/-- Finite picture-iteration theorem over an arbitrary clean weak conglomerate. -/
theorem exists_picture_iter_conglomerate {W V₁ V₂ : Type*} [Finite W] [Finite V₁] [Finite V₂]
    {F : SimpleGraph W} {B : SimpleGraph V₁} {G : SimpleGraph V₂}
    {ℬ_F : Set (F ↪g B)} (cg : WeakConglomerate F B G ℬ_F)
    (hℬclean : ℬ_F.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂))
    (hcgClean : cg.IsClean)
    (hcgRu : Set.InjOn (fun g : F ↪g G => Set.range g) cg.copiesF)
    (hcgBne : cg.copiesB.Nonempty) {r : ℕ}
    (hcgMono : WeakMonoArrow cg r) :
    ∃ (VP : Type) (_ : Fintype VP) (P : Picture cg VP),
      P.copiesB.Nonempty ∧ P.IsClean ∧ P.graph.graph.cliqueNum = B.cliqueNum ∧
      WeakMonoArrow P.toWeakConglomerate r := by
  let StepSpec : AmalgStepSpec cg :=
    ⟨fun {VP} P _ _ {VH} H cong => P.IsClean →
      cong.copiesF.Pairwise fun k₁ k₂ =>
        HasCleanIntersection H.graph (Set.range k₁) (Set.range k₂)⟩
  obtain ⟨VP, P, hclosed⟩ := exists_amalgClosure cg hcgRu r StepSpec fun P g _ => by
    obtain ⟨VH, _, H, cong, hne, hmono, _, hclq, _, _, hcleanF, _⟩ :=
      exists_hj_conglomerate_fin (P.constituentSys g) r
    exact ⟨VH, inferInstance, H, cong, hne, hmono, hclq,
      fun hP => hcleanF (P.constituentSys_hasCleanIntersections g hP)⟩
  have : Finite VP := hclosed.finite
  exact ⟨VP, Fintype.ofFinite VP, P,
    hclosed.copiesB_nonempty hcgBne,
    hclosed.isClean_of_weak hℬclean hcgClean.cleanF hcgClean.cleanBF
      fun {VP₀} P₀ g hg {VH} H cong hP hsp => hsp hP,
    hclosed.cliqueNum_eq hcgBne,
    hclosed.weakMonoArrow hcgBne hcgMono⟩

end PictureIteration

/-! ### 4. Clean Partite Lemma -/

section CleanPartiteLemma

/-- Clean Partite Lemma: for every finite `F`-partite `F`-system `(L, ℒ_F)`
with clean intersections and every `r : ℕ`, there exists a finite clean partite
`(L, ℒ_F)`-conglomerate `(N, 𝒩_L, 𝒩_F)` satisfying `𝒩_L ⟶ (L, ℒ_F)^F_r`, distance preservation
for every copy in `𝒩_L`, `ω(N) = ω(L)`, and `og(N) = og(L)`. -/
theorem exists_clean_partite_conglomerate {W V₁ : Type*} [Finite W] [Finite V₁]
    {F : SimpleGraph W} {L : PartiteGraph F V₁} (sys : PartiteFSystem F L)
    (hclean : sys.HasCleanIntersections) (r : ℕ) :
    ∃ (V₂ : Type) (_ : Fintype V₂) (N : PartiteGraph F V₂)
      (cong : PartiteConglomerate sys N),
      cong.copiesL.Nonempty ∧
      cong.toWeakConglomerate.IsClean ∧
      PartiteMonoArrow cong r ∧
      (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
      N.graph.cliqueNum = L.graph.cliqueNum ∧
      N.graph.eoddGirth = L.graph.eoddGirth := by
  obtain ⟨VG, hVGfin, G, congG, hGne, hGmono, hGdist, hGclq, hGgirth, _, hGcleanF, hGcleanBF⟩ :=
    exists_hj_conglomerate_fin sys r
  let cg : WeakConglomerate F L.graph G.graph sys.toFSystem.copies := congG.toWeakConglomerate
  have hℬclean : sys.toFSystem.copies.Pairwise fun f₁ f₂ =>
      HasCleanIntersection L.graph (Set.range f₁) (Set.range f₂) :=
    sys.toFSystem_hasCleanIntersections_iff.mpr hclean
  have hcgF : cg.copiesF.Pairwise fun f₁ f₂ =>
      HasCleanIntersection G.graph (Set.range f₁) (Set.range f₂) :=
    (congG.toWeakConglomerate_cleanF_iff).mpr (hGcleanF hclean)
  have hcgBF : ∀ j ∈ cg.copiesB, ∀ fs ∈ cg.copiesF,
      (¬ ∃ f ∈ sys.toFSystem.copies, j.comp f = fs) →
      HasCleanIntersection G.graph (Set.range j) (Set.range fs) :=
    (congG.toWeakConglomerate_cleanBF_iff).mpr (hGcleanBF hclean)
  have hcgRu : Set.InjOn (fun g : F ↪g G.graph => Set.range g) cg.copiesF :=
    congG.rangeUnique
  have hcgBne : cg.copiesB.Nonempty := hGne.image _
  have hcgMono : WeakMonoArrow cg r := by
    intro φ
    obtain ⟨ι, hι, hιmono⟩ := hGmono fun ⟨k, hk⟩ => φ ⟨k.toEmbedding, ⟨k, hk, rfl⟩⟩
    refine ⟨ι.toEmbedding, ⟨ι, hι, rfl⟩, ?_⟩
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    exact hιmono f₁ hf₁ f₂ hf₂
  let StepSpec : AmalgStepSpec cg :=
    ⟨fun {VP} P _ _ {VH} H cong => P.IsClean →
      cong.copiesF.Pairwise fun k₁ k₂ =>
        HasCleanIntersection H.graph (Set.range k₁) (Set.range k₂)⟩
  obtain ⟨VP, P, hclosed⟩ := exists_amalgClosure cg hcgRu r StepSpec fun P g _ => by
    obtain ⟨VH, _, H, cong, hne, hmono, _, hclq, _, _, hcleanH, _⟩ :=
      exists_hj_conglomerate_fin (P.constituentSys g) r
    exact ⟨VH, inferInstance, H, cong, hne, hmono, hclq,
      fun hP => hcleanH (P.constituentSys_hasCleanIntersections g hP)⟩
  have : Finite VP := hclosed.finite
  have hPBne : P.copiesB.Nonempty := hclosed.copiesB_nonempty hcgBne
  have hPclean : P.IsClean :=
    hclosed.isClean_of_weak hℬclean hcgF hcgBF fun {VP₀} P₀ g hg {VH} H cong hP hsp => hsp hP
  have hPclq : P.graph.graph.cliqueNum = L.graph.cliqueNum := hclosed.cliqueNum_eq hcgBne
  have hPmono : WeakMonoArrow P.toWeakConglomerate r := hclosed.weakMonoArrow hcgBne hcgMono
  let N : PartiteGraph F VP :=
    { graph := P.graph.graph
      part := fun v => G.part (P.graph.part v)
      map_adj := fun {_ _} h => G.map_adj (P.graph.map_adj h) }
  let cong : PartiteConglomerate sys N :=
    { copiesF := { f : PartiteFCopy F N | f.toEmbedding ∈ P.copiesF }
      copiesL := { ι : PartiteEmbedding L N | ι.toEmbedding ∈ P.copiesB }
      isInducedSubsystem := fun ι hι f =>
        (P.isInducedSubsystem ι.toEmbedding hι f.toEmbedding).trans
          PartiteFCopy.toEmbedding_injective.mem_set_image }
  have hliftF : ∀ {f : F ↪g P.graph.graph} (hf : f ∈ P.copiesF),
      ∃ f' : PartiteFCopy F N, f' ∈ cong.copiesF ∧ f'.toEmbedding = f := by
    intro f hf
    obtain ⟨k₀, _, hk₀⟩ := P.projF_mem_copies f hf
    refine ⟨⟨f, fun x => ?_⟩, hf, rfl⟩
    change G.part (P.graph.part (f x)) = x
    rw [← P.projF_apply f hf x, ← hk₀]
    exact k₀.part_coe x
  have hliftB : ∀ {j : L.graph ↪g P.graph.graph} (hj : j ∈ P.copiesB),
      ∃ (ι : PartiteEmbedding L N) (ι₀ : PartiteEmbedding L G),
        ι ∈ cong.copiesL ∧ ι₀ ∈ congG.copiesL ∧
          ι.toEmbedding = j ∧ P.projB j hj = ι₀.toEmbedding := by
    intro j hj
    obtain ⟨ι₀, hι₀, hι₀eq⟩ := P.projB_mem_copies j hj
    refine ⟨⟨j, fun v => ?_⟩, ι₀, hj, hι₀, rfl, hι₀eq.symm⟩
    change G.part (P.graph.part (j v)) = L.part v
    rw [← P.projB_apply j hj v, ← hι₀eq]
    exact ι₀.part_coe v
  have hweakEq : cong.toWeakConglomerate = P.toWeakConglomerate := by
    refine weakConglomerate_ext ?_ ?_
    · ext f
      refine ⟨?_, fun hf => ?_⟩
      · rintro ⟨f', hf', rfl⟩; exact hf'
      · obtain ⟨f', hf', rfl⟩ := hliftF hf
        exact ⟨f', hf', rfl⟩
    · ext j
      refine ⟨?_, fun hj => ?_⟩
      · rintro ⟨ι, hι, rfl⟩; exact hι
      · obtain ⟨ι, _, hι, _, rfl, _⟩ := hliftB hj
        exact ⟨ι, hι, rfl⟩
  refine ⟨VP, Fintype.ofFinite VP, N, cong, ?_, ?_, ?_, ?_, hPclq, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hPBne
    obtain ⟨ι, _, hι, _, _, _⟩ := hliftB hj₀
    exact ⟨ι, hι⟩
  · rw [hweakEq]
    exact hPclean
  · intro φ
    let ψ : P.copiesF → Fin r := fun ⟨f, hf⟩ =>
      let f' := Classical.choose (hliftF hf)
      have hf' : f' ∈ cong.copiesF := (Classical.choose_spec (hliftF hf)).1
      φ ⟨f', hf'⟩
    have hψ_eq : ∀ (f' : PartiteFCopy F N) (hf' : f' ∈ cong.copiesF),
        ψ ⟨f'.toEmbedding, hf'⟩ = φ ⟨f', hf'⟩ := by
      intro f' hf'
      dsimp only [ψ]
      congr 1
      exact Subtype.ext (PartiteFCopy.toEmbedding_injective
        (Classical.choose_spec (hliftF hf')).2)
    obtain ⟨j, hj, hjmono⟩ := hPmono ψ
    obtain ⟨ι, _, hι, _, rfl, _⟩ := hliftB hj
    refine ⟨ι, hι, fun f₁ hf₁ f₂ hf₂ => ?_⟩
    rw [← hψ_eq _ ((cong.isInducedSubsystem ι hι f₁).mpr hf₁),
      ← hψ_eq _ ((cong.isInducedSubsystem ι hι f₂).mpr hf₂)]
    exact hjmono f₁.toEmbedding ⟨f₁, hf₁, rfl⟩ f₂.toEmbedding ⟨f₂, hf₂, rfl⟩
  · intro ι hι u v
    obtain ⟨ι₀, hι₀, hproj⟩ := P.projB_mem_copies ι.toEmbedding hι
    have hdist0 : G.graph.edist (ι₀ u) (ι₀ v) = L.graph.edist u v := hGdist ι₀ hι₀ u v
    have hle1 : N.graph.edist (ι u) (ι v) ≤ L.graph.edist u v :=
      ι.toEmbedding.toHom.edist_le u v
    have hle2 : G.graph.edist (P.graph.part (ι u)) (P.graph.part (ι v)) ≤
        N.graph.edist (ι u) (ι v) :=
      P.graph.proj.edist_le (ι u) (ι v)
    have hpart_eq : ∀ w : V₁, P.graph.part (ι w) = ι₀ w := fun w => by
      change P.graph.part (ι.toEmbedding w) = ι₀ w
      rw [← P.projB_apply ι.toEmbedding hι w, ← hproj]
      rfl
    rw [hpart_eq u, hpart_eq v, hdist0] at hle2
    exact le_antisymm hle1 hle2
  · obtain ⟨j₀, hj₀⟩ := hPBne
    obtain ⟨ι, _, _, _, rfl, _⟩ := hliftB hj₀
    exact le_antisymm ι.toEmbedding.isContained.eoddGirth_le
      (hGgirth ▸ eoddGirth_le_of_hom P.graph.proj)

end CleanPartiteLemma

/-! ### 5. Clean Ramsey Conglomerate Warm-Up -/

section CleanWarmup

/-- Clean Ramsey Conglomerate warm-up: for every finite ordered
`F`-system `(B, ℬ_F)` with clean intersections and every `r : ℕ`, there exists a finite clean
ordered `(B, ℬ_F)`-conglomerate `(H, ℋ_B, ℋ_F)` satisfying `ℋ_B ⟶ (B, ℬ_F)^F_r` and
`ω(H) = ω(B)`. -/
theorem exists_clean_ordered_conglomerate_warmup {W V₁ : Type*} [Finite W] [LinearOrder W]
    [Finite V₁] [LinearOrder V₁] {F : SimpleGraph W} {B : SimpleGraph V₁}
    (sys : OrderedFSystem F B) (hclean : sys.toFSystem.HasCleanIntersections) (r : ℕ) :
    ∃ (V₂ : Type) (_ : Fintype V₂) (_ : LinearOrder V₂) (H : SimpleGraph V₂)
      (cong : OrderedConglomerate F B H sys.copies),
      cong.copiesB.Nonempty ∧
      IsCleanConglomerate cong ∧
      MonoArrow cong r ∧
      H.cliqueNum = B.cliqueNum := by
  obtain ⟨VG, hVGfin, hVGord, G, hG⟩ := exists_ordered_graph_ramsey F B (r + 1)
  let cg : WeakConglomerate F B G sys.toFSystem.copies :=
    { copiesF := Set.range (OrderedIndCopy.toGraphEmbedding (F := F) (G := G))
      copiesB := Set.range (OrderedIndCopy.toGraphEmbedding (F := B) (G := G))
      isSemiInduced := by
        rintro _ ⟨ι, rfl⟩ _ ⟨f, _, rfl⟩
        exact ⟨ι.comp f, rfl⟩ }
  have hcgRu : Set.InjOn (fun g : F ↪g G => Set.range g) cg.copiesF := by
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ hr
    exact congrArg OrderedIndCopy.toGraphEmbedding (OrderedIndCopy.ext_range hr)
  have hcgBne : cg.copiesB.Nonempty := by
    obtain ⟨ι₀, _⟩ := hG fun _ => ⟨0, Nat.zero_lt_succ r⟩
    exact ⟨ι₀.toGraphEmbedding, ι₀, rfl⟩
  have hcgMono : WeakMonoArrow cg r := by
    intro φ
    obtain ⟨ι, hιmono⟩ := hG fun f => Fin.castSucc (φ ⟨f.toGraphEmbedding, f, rfl⟩)
    refine ⟨ι.toGraphEmbedding, ⟨ι, rfl⟩, ?_⟩
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
    exact Fin.castSucc_injective r (hιmono f₁ f₂)
  let StepSpec : AmalgStepSpec cg :=
    ⟨fun {VP} P _ _ {VH} _ cong => P.IsClean → cong.toWeakConglomerate.IsClean⟩
  obtain ⟨VP, P, hclosed⟩ := exists_amalgClosure cg hcgRu r StepSpec fun P g _ => by
    by_cases hP : P.IsClean
    · obtain ⟨VH, _, H, cong, hne, hcleanH, hmonoH, _, hclqH, _⟩ :=
        exists_clean_partite_conglomerate (P.constituentSys g)
          (P.constituentSys_hasCleanIntersections g hP) r
      exact ⟨VH, inferInstance, H, cong, hne, hmonoH, hclqH, fun _ => hcleanH⟩
    · obtain ⟨VH, _, H, cong, hne, hmonoH, _, hclqH, _, _, _, _⟩ :=
        exists_hj_conglomerate_fin (P.constituentSys g) r
      exact ⟨VH, inferInstance, H, cong, hne, hmonoH, hclqH, fun hP' => (hP hP').elim⟩
  have : Finite VP := hclosed.finite
  have : Fintype VP := Fintype.ofFinite VP
  have hPBne : P.copiesB.Nonempty := hclosed.copiesB_nonempty hcgBne
  have hPclean : P.IsClean :=
    hclosed.isClean_of_clean_cong hclean fun {VP₀} P₀ g hg {VH} H cong hP hsp => hsp hP
  have hPclq : P.graph.graph.cliqueNum = B.cliqueNum := hclosed.cliqueNum_eq hcgBne
  have hPmono : WeakMonoArrow P.toWeakConglomerate r := hclosed.weakMonoArrow hcgBne hcgMono
  let eVP : VP ≃ Fin (Fintype.card VP) := Fintype.equivFin VP
  let ordKey : VP → VG ×ₗ Fin (Fintype.card VP) := fun v => toLex (P.graph.part v, eVP v)
  have hordInj : Function.Injective ordKey := fun u v h => by
    have heq : (P.graph.part u, eVP u) = (P.graph.part v, eVP v) := ofLex.injective h
    exact eVP.injective (Prod.mk.inj heq).2
  let instVPOrd : LinearOrder VP := LinearOrder.lift' ordKey hordInj
  let _ : LinearOrder VP := instVPOrd
  let cong : OrderedConglomerate F B P.graph.graph sys.copies :=
    { copiesF := { f : OrderedIndCopy F P.graph.graph | f.toGraphEmbedding ∈ P.copiesF }
      copiesB := { ι : OrderedIndCopy B P.graph.graph | ι.toGraphEmbedding ∈ P.copiesB }
      isInducedSubsystem := fun ι hι f =>
        (P.isInducedSubsystem ι.toGraphEmbedding hι f.toGraphEmbedding).trans
          OrderedIndCopy.toGraphEmbedding_injective.mem_set_image }
  have hliftF : ∀ {f : F ↪g P.graph.graph} (hf : f ∈ P.copiesF),
      ∃ f' : OrderedIndCopy F P.graph.graph, f' ∈ cong.copiesF ∧ f'.toGraphEmbedding = f := by
    intro f hf
    obtain ⟨f₀, hf₀⟩ := P.projF_mem_copies f hf
    refine ⟨⟨f, fun x y hxy => ?_⟩, hf, rfl⟩
    have hlt : f₀ x < f₀ y := f₀.strictMono hxy
    have hpart : P.graph.part (f x) < P.graph.part (f y) := by
      rw [← P.projF_apply f hf x, ← P.projF_apply f hf y, ← hf₀]
      exact hlt
    exact Prod.Lex.left _ _ hpart
  have hliftB : ∀ {j : B ↪g P.graph.graph} (hj : j ∈ P.copiesB),
      ∃ ι : OrderedIndCopy B P.graph.graph, ι ∈ cong.copiesB ∧ ι.toGraphEmbedding = j := by
    intro j hj
    obtain ⟨ι₀, hι₀⟩ := P.projB_mem_copies j hj
    refine ⟨⟨j, fun u v huv => ?_⟩, hj, rfl⟩
    have hlt : ι₀ u < ι₀ v := ι₀.strictMono huv
    have hpart : P.graph.part (j u) < P.graph.part (j v) := by
      rw [← P.projB_apply j hj u, ← P.projB_apply j hj v, ← hι₀]
      exact hlt
    exact Prod.Lex.left _ _ hpart
  have hweakEq : cong.toWeakConglomerate = P.toWeakConglomerate := by
    refine weakConglomerate_ext ?_ ?_
    · ext f
      refine ⟨?_, fun hf => ?_⟩
      · rintro ⟨f', hf', rfl⟩; exact hf'
      · obtain ⟨f', hf', rfl⟩ := hliftF hf
        exact ⟨f', hf', rfl⟩
    · ext j
      refine ⟨?_, fun hj => ?_⟩
      · rintro ⟨ι, hι, rfl⟩; exact hι
      · obtain ⟨ι, hι, rfl⟩ := hliftB hj
        exact ⟨ι, hι, rfl⟩
  refine ⟨VP, inferInstance, instVPOrd, P.graph.graph, cong, ?_, ?_, ?_, hPclq⟩
  · obtain ⟨j₀, hj₀⟩ := hPBne
    obtain ⟨ι, hι, _⟩ := hliftB hj₀
    exact ⟨ι, hι⟩
  · rw [← cong.isClean_iff, hweakEq]
    exact hPclean
  · intro φ
    let ψ : P.copiesF → Fin r := fun ⟨f, hf⟩ =>
      let f' := Classical.choose (hliftF hf)
      have hf' : f' ∈ cong.copiesF := (Classical.choose_spec (hliftF hf)).1
      φ ⟨f', hf'⟩
    have hψ_eq : ∀ (f' : OrderedIndCopy F P.graph.graph) (hf' : f' ∈ cong.copiesF),
        ψ ⟨f'.toGraphEmbedding, hf'⟩ = φ ⟨f', hf'⟩ := by
      intro f' hf'
      dsimp only [ψ]
      congr 1
      exact Subtype.ext (OrderedIndCopy.toGraphEmbedding_injective
        (Classical.choose_spec (hliftF hf')).2)
    obtain ⟨j, hj, hjmono⟩ := hPmono ψ
    obtain ⟨ι, hι, rfl⟩ := hliftB hj
    refine ⟨ι, hι, fun f₁ hf₁ f₂ hf₂ => ?_⟩
    rw [← hψ_eq _ ((cong.isInducedSubsystem ι hι f₁).mpr hf₁),
      ← hψ_eq _ ((cong.isInducedSubsystem ι hι f₂).mpr hf₂)]
    exact hjmono f₁.toGraphEmbedding ⟨f₁, hf₁, rfl⟩ f₂.toGraphEmbedding ⟨f₂, hf₂, rfl⟩

end CleanWarmup

end Papers.arxiv_2606_16955
