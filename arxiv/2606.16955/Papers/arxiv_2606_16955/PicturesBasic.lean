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

public import Papers.arxiv_2606_16955.HalesJewett

/-!
# Universe Transport, Unordered Weak Conglomerates, Pictures, and Picture Zero

Formalization of finite partite universe shrinking, unordered `F`-systems and weak
conglomerates, pictures, clean pictures,
constituents, and picture zero from Section 5 of Azócar Carvajal–Basu–Reiher–Rödl–Santos–
Schacht, *Canonical Ramsey theorem for graphs with clean intersections* (`arXiv:2606.16955`).

## Main declarations

* `PartiteGraph.mapEquiv`, `PartiteConglomerate.mapEquiv`, `exists_hj_conglomerate_fin`:
  transport of partite structures across vertex equivalences, giving a finite Hales–Jewett
  conglomerate with vertex type in `Type`.
* `FSystem`, `WeakConglomerate`, `WeakConglomerate.IsClean`: unordered `F`-systems, weak
  `(B, ℬ_F)`-conglomerates, and clean conglomerates, with conversions from
  `PartiteFSystem`, `PartiteConglomerate`, `OrderedFSystem`, and `OrderedConglomerate`.
* `Picture`, `Picture.IsClean`, `Picture.projF`, `Picture.projB`, `PictureCopy`: pictures over
  weak conglomerates, canonical projections, and picture embeddings.
* `ConstituentVert`, `Picture.constituentGraph`, `Picture.constituentSys`: the constituent
  partite `F`-system of a picture over a copy `g`.
* `pictureZero`: the initial disjoint-union picture over a weak conglomerate.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Clean Intersection, Inducedness, and Finite Partite Transport -/

section TransportHelpers

/-- Graph embeddings preserve and reflect clean intersections of vertex subsets. -/
theorem hasCleanIntersection_image_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ↪g G') {S₁ S₂ : Set V} :
    HasCleanIntersection G' (e '' S₁) (e '' S₂) ↔ HasCleanIntersection G S₁ S₂ := by
  have hinter : e '' S₁ ∩ e '' S₂ = e '' (S₁ ∩ S₂) := (Set.image_inter e.injective).symm
  constructor
  · rintro (hs | ⟨u', v', huv', heq⟩)
    · refine Or.inl fun x hx y hy => e.injective ?_
      exact hs ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩ ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
    · obtain ⟨u, hu, rfl⟩ : u' ∈ e '' (S₁ ∩ S₂) := by rw [← hinter, heq]; simp
      obtain ⟨v, hv, rfl⟩ : v' ∈ e '' (S₁ ∩ S₂) := by rw [← hinter, heq]; simp
      refine Or.inr ⟨u, v, e.map_adj_iff.mp huv', Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        have hz' : e z ∈ ({e u, e v} : Set V') := by
          rw [← heq, hinter]; exact Set.mem_image_of_mem e hz
        rcases hz' with hzu | hzv
        · exact Or.inl (e.injective hzu)
        · exact Or.inr (e.injective hzv)
      · rintro z (rfl | rfl) <;> assumption
  · rintro (hs | ⟨u, v, huv, heq⟩)
    · refine Or.inl ?_
      rw [hinter]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact congrArg e (hs hx hy)
    · refine Or.inr ⟨e u, e v, e.map_adj_iff.mpr huv, ?_⟩
      rw [hinter, heq, Set.image_pair]

/-- If `e.comp k` is `m`-induced in `G₂`, then `k` is `m`-induced in `G₁`. -/
theorem isNInduced_of_comp {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ↪g G₂) {k : F ↪g G₁} {m : ℕ}
    (hk : IsNInduced (e.comp k) m) : IsNInduced k m := by
  rw [isNInduced_iff_walk] at hk ⊢
  intro x y p ⟨v, hv, hvn⟩ hlen
  let q := p.map e.toHom
  have hmem : e v ∈ q.support := by rw [Walk.support_map]; exact List.mem_map_of_mem hv
  have hnot : e v ∉ Set.range (e.comp k) := fun ⟨z, hz⟩ => hvn ⟨z, e.injective hz⟩
  have hqlen : q.length = p.length := p.length_map e.toHom
  exact hqlen ▸ hk q ⟨e v, hmem, hnot⟩ (hqlen.symm ▸ hlen)

/-- Graph isomorphisms preserve `m`-inducedness of embeddings. -/
theorem isNInduced_comp_of_iso {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {f : F ↪g G₁} {m : ℕ}
    (hf : IsNInduced f m) : IsNInduced (e.toEmbedding.comp f) m := by
  have heq : e.symm.toEmbedding.comp (e.toEmbedding.comp f) = f := by ext x; simp
  exact isNInduced_of_comp e.symm.toEmbedding (heq.symm ▸ hf)

end TransportHelpers

namespace PartiteGraph

variable {W V V' : Type*} {F : SimpleGraph W}

/-- Transport an `F`-partite graph along a vertex equivalence `e : V ≃ V'`. -/
def mapEquiv (N : PartiteGraph F V) (e : V ≃ V') : PartiteGraph F V' where
  graph :=
    { Adj := fun u v => N.graph.Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => N.graph.irrefl h⟩ }
  part v := N.part (e.symm v)
  map_adj _ _ h := N.map_adj h

@[simp] theorem mapEquiv_adj (N : PartiteGraph F V) (e : V ≃ V') (u v : V') :
    (N.mapEquiv e).graph.Adj u v ↔ N.graph.Adj (e.symm u) (e.symm v) := Iff.rfl

@[simp] theorem mapEquiv_part (N : PartiteGraph F V) (e : V ≃ V') (v : V') :
    (N.mapEquiv e).part v = N.part (e.symm v) := rfl

/-- Graph isomorphism between `N.graph` and `(N.mapEquiv e).graph`. -/
def isoMapEquiv (N : PartiteGraph F V) (e : V ≃ V') : N.graph ≃g (N.mapEquiv e).graph where
  toEquiv := e
  map_rel_iff' := by simp

@[simp] theorem isoMapEquiv_apply (N : PartiteGraph F V) (e : V ≃ V') (v : V) :
    N.isoMapEquiv e v = e v := rfl

/-- `F`-partite embedding from `N` to `N.mapEquiv e`. -/
def embMapEquiv (N : PartiteGraph F V) (e : V ≃ V') : PartiteEmbedding N (N.mapEquiv e) where
  toEmbedding := (N.isoMapEquiv e).toEmbedding
  part_comp v := by simp

@[simp] theorem embMapEquiv_apply (N : PartiteGraph F V) (e : V ≃ V') (v : V) :
    N.embMapEquiv e v = e v := rfl

end PartiteGraph

namespace PartiteConglomerate

variable {W V₁ V₂ V₂' : Type*} {F : SimpleGraph W} {L : PartiteGraph F V₁}
  {sys : PartiteFSystem F L} {N : PartiteGraph F V₂}

/-- Transport a partite `(L, sys)`-conglomerate along a vertex equivalence `e : V₂ ≃ V₂'`. -/
def mapEquiv (cong : PartiteConglomerate sys N) (e : V₂ ≃ V₂') :
    PartiteConglomerate sys (N.mapEquiv e) where
  copiesF := (N.embMapEquiv e).compFCopy '' cong.copiesF
  copiesL := (N.embMapEquiv e).comp '' cong.copiesL
  isInducedSubsystem := by
    rintro _ ⟨ι, hι, rfl⟩ f
    have hcomp : ((N.embMapEquiv e).comp ι).compFCopy f =
        (N.embMapEquiv e).compFCopy (ι.compFCopy f) := rfl
    rw [hcomp, (N.embMapEquiv e).compFCopy_injective.mem_set_image]
    exact cong.isInducedSubsystem ι hι f

end PartiteConglomerate

/-- Universe-shrunk version of the finite partite Hales–Jewett conglomerate existence theorem with
ambient vertex type in `Type`. -/
theorem exists_hj_conglomerate_fin {W V₁ : Type*} [Finite W] [Finite V₁]
    {F : SimpleGraph W} {L : PartiteGraph F V₁} (sys : PartiteFSystem F L) (r : ℕ) :
    ∃ (V₂ : Type) (_ : Fintype V₂) (N : PartiteGraph F V₂)
      (cong : PartiteConglomerate sys N),
      cong.copiesL.Nonempty ∧ PartiteMonoArrow cong r ∧
      (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
      N.graph.cliqueNum = L.graph.cliqueNum ∧ N.graph.eoddGirth = L.graph.eoddGirth ∧
      (∀ m : ℕ, (∀ f ∈ sys.copies, IsNInduced f.toEmbedding m) →
        (∀ f ∈ cong.copiesF, IsNInduced f.toEmbedding m)) ∧
      (sys.HasCleanIntersections → cong.copiesF.Pairwise fun f₁ f₂ =>
        HasCleanIntersection N.graph (Set.range f₁) (Set.range f₂)) ∧
      (sys.HasCleanIntersections → ∀ ι ∈ cong.copiesL, ∀ f₀ ∈ cong.copiesF,
        (¬ ∃ f ∈ sys.copies, ι.compFCopy f = f₀) →
        HasCleanIntersection N.graph (Set.range ι) (Set.range f₀)) := by
  obtain ⟨Vraw, hVrawFin, Nraw, congraw, hne, hmono, hdist, hclq, hgirth, hind, hcleanF,
    hcleanLF⟩ := exists_hj_conglomerate sys r
  have : Fintype Vraw := hVrawFin
  let e : Vraw ≃ Fin (Fintype.card Vraw) := Fintype.equivFin Vraw
  let V₂ : Type := Fin (Fintype.card Vraw)
  let N : PartiteGraph F V₂ := Nraw.mapEquiv e
  let cong : PartiteConglomerate sys N := congraw.mapEquiv e
  let eIso : Nraw.graph ≃g N.graph := Nraw.isoMapEquiv e
  let φ : PartiteEmbedding Nraw N := Nraw.embMapEquiv e
  have hrangeF : ∀ f : PartiteFCopy F Nraw, Set.range (φ.compFCopy f) = e '' Set.range f :=
    fun f => Set.ext fun w => ⟨fun ⟨x, hx⟩ => ⟨f x, ⟨x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, hx⟩⟩
  have hrangeL : ∀ ι : PartiteEmbedding L Nraw, Set.range (φ.comp ι) = e '' Set.range ι :=
    fun ι => Set.ext fun w => ⟨fun ⟨x, hx⟩ => ⟨ι x, ⟨x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, hx⟩⟩
  refine ⟨V₂, inferInstance, N, cong, hne.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ
    obtain ⟨ι, hι, hιmono⟩ := hmono fun ⟨f, hf⟩ => ψ ⟨φ.compFCopy f, ⟨f, hf, rfl⟩⟩
    exact ⟨φ.comp ι, ⟨ι, hι, rfl⟩, fun f₁ hf₁ f₂ hf₂ => hιmono f₁ hf₁ f₂ hf₂⟩
  · rintro _ ⟨ι, hι, rfl⟩
    have hφdist : IsDistancePreserving φ.toEmbedding := by
      rw [isDistancePreserving_iff]; intro x y; exact eIso.edist_eq x y
    exact hφdist.comp (hdist ι hι)
  · exact (cliqueNum_eq_of_copy_of_hom eIso.toCopy eIso.symm.toHom).trans hclq
  · exact (eoddGirth_eq_of_copy_of_hom eIso.toCopy eIso.symm.toHom).trans hgirth
  · rintro m hm _ ⟨f, hf, rfl⟩; exact isNInduced_comp_of_iso eIso (hind m hm f hf)
  · rintro hsys _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne'
    have hfne : f₁ ≠ f₂ := fun h => hne' (congrArg φ.compFCopy h)
    rw [hrangeF f₁, hrangeF f₂]
    exact (hasCleanIntersection_image_iff eIso.toEmbedding).mpr (hcleanF hsys hf₁ hf₂ hfne)
  · rintro hsys _ ⟨ι, hι, rfl⟩ _ ⟨f₀, hf₀, rfl⟩ hnot
    have hnot' : ¬ ∃ f ∈ sys.copies, ι.compFCopy f = f₀ := by
      rintro ⟨f, hf, heq⟩; apply hnot; refine ⟨f, hf, PartiteFCopy.ext fun x => ?_⟩
      simpa only [PartiteEmbedding.compFCopy_apply, PartiteEmbedding.comp_apply,
        PartiteGraph.embMapEquiv_apply] using congrArg e (DFunLike.congr_fun heq x)
    rw [hrangeL ι, hrangeF f₀]
    exact (hasCleanIntersection_image_iff eIso.toEmbedding).mpr
      (hcleanLF hsys ι hι f₀ hf₀ hnot')

/-! ### 2. Unordered `F`-Systems and Weak Conglomerates -/

section UnorderedSystems

/-- An unordered `F`-system `(B, copies)` consisting of a simple graph `B` and a collection of
induced copies of `F` in `B`. -/
structure FSystem {W V : Type*} (F : SimpleGraph W) (B : SimpleGraph V) where
  /-- The distinguished collection of induced copies of `F` in `B`. -/
  copies : Set (F ↪g B)

namespace FSystem

variable {W V : Type*} {F : SimpleGraph W} {B : SimpleGraph V}

/-- An unordered `F`-system has clean intersections if distinct copies intersect cleanly. -/
def HasCleanIntersections (sys : FSystem F B) : Prop :=
  sys.copies.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂)

theorem hasCleanIntersections_def (sys : FSystem F B) :
    sys.HasCleanIntersections =
      sys.copies.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂) := rfl

@[simp] theorem hasCleanIntersections_iff {sys : FSystem F B} :
    sys.HasCleanIntersections ↔
      sys.copies.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂) :=
  Iff.rfl

/-- An unordered `F`-system is range-unique if every copy is determined by its vertex range. -/
def RangeUnique (sys : FSystem F B) : Prop :=
  Set.InjOn (fun f : F ↪g B => Set.range f) sys.copies

theorem rangeUnique_def (sys : FSystem F B) :
    sys.RangeUnique = Set.InjOn (fun f : F ↪g B => Set.range f) sys.copies := rfl

@[simp] theorem rangeUnique_iff {sys : FSystem F B} :
    sys.RangeUnique ↔ Set.InjOn (fun f : F ↪g B => Set.range f) sys.copies := Iff.rfl

end FSystem

/-- A weak `(B, ℬ_F)`-conglomerate `(G, copiesB, copiesF)`. -/
structure WeakConglomerate {W V₁ V₂ : Type*} (F : SimpleGraph W) (B : SimpleGraph V₁)
    (G : SimpleGraph V₂) (ℬ_F : Set (F ↪g B)) where
  /-- Copies of `F` in `G`. -/
  copiesF : Set (F ↪g G)
  /-- Semi-induced copies of `(B, ℬ_F)` in `(G, copiesF)`. -/
  copiesB : Set (B ↪g G)
  /-- Every `f ∈ ℬ_F` pushed forward by `ι ∈ copiesB` belongs to `copiesF`. -/
  isSemiInduced : ∀ ι ∈ copiesB, ∀ f ∈ ℬ_F, ι.comp f ∈ copiesF

namespace WeakConglomerate

/-- A weak `(B, ℬ_F)`-conglomerate is clean if copies in `copiesF` have clean intersections,
every `ι ∈ copiesB` and external `g ∈ copiesF` intersect cleanly, and distinct `ι₁, ι₂ ∈ copiesB`
intersect cleanly or in a shared copy from `ℬ_F`. -/
structure IsClean {W V₁ V₂ : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
    {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} (cg : WeakConglomerate F B G ℬ_F) : Prop where
  /-- Pairwise intersections of copies in `copiesF` are clean. -/
  cleanF : cg.copiesF.Pairwise fun f₁ f₂ =>
    HasCleanIntersection G (Set.range f₁) (Set.range f₂)
  /-- `ι ∈ copiesB` and `g ∈ copiesF` not induced from `ℬ_F` via `ι` intersect cleanly. -/
  cleanBF : ∀ ι ∈ cg.copiesB, ∀ g ∈ cg.copiesF,
    (¬ ∃ f ∈ ℬ_F, ι.comp f = g) → HasCleanIntersection G (Set.range ι) (Set.range g)
  /-- Distinct `ι₁, ι₂ ∈ copiesB` intersect cleanly or in a shared copy from `ℬ_F`. -/
  cleanBB : cg.copiesB.Pairwise fun ι₁ ι₂ =>
    HasCleanIntersection G (Set.range ι₁) (Set.range ι₂) ∨
      ∃ f₁ ∈ ℬ_F, ∃ f₂ ∈ ℬ_F, ι₁.comp f₁ = ι₂.comp f₂ ∧
        Set.range ι₁ ∩ Set.range ι₂ = Set.range (ι₁.comp f₁)

end WeakConglomerate

theorem PartiteFCopy.toEmbedding_injective {W V : Type*} {F : SimpleGraph W}
    {L : PartiteGraph F V} : Function.Injective (PartiteFCopy.toEmbedding (F := F) (L := L)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

theorem PartiteEmbedding.toEmbedding_injective {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {L : PartiteGraph F V₁} {N : PartiteGraph F V₂} :
    Function.Injective (PartiteEmbedding.toEmbedding (L := L) (N := N)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

theorem OrderedIndCopy.toGraphEmbedding_injective {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {B : SimpleGraph V} :
    Function.Injective (OrderedIndCopy.toGraphEmbedding (F := F) (G := B)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

/-- Forget the vertex partition of a `PartiteFSystem` to obtain an unordered `FSystem`. -/
def PartiteFSystem.toFSystem {W V : Type*} {F : SimpleGraph W} {L : PartiteGraph F V}
    (sys : PartiteFSystem F L) : FSystem F L.graph where
  copies := PartiteFCopy.toEmbedding '' sys.copies

theorem PartiteFSystem.toFSystem_hasCleanIntersections_iff {W V : Type*} {F : SimpleGraph W}
    {L : PartiteGraph F V} (sys : PartiteFSystem F L) :
    sys.toFSystem.HasCleanIntersections ↔ sys.HasCleanIntersections := by
  constructor
  · intro h f₁ hf₁ f₂ hf₂ hne
    exact h ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩ fun heq => hne (PartiteFCopy.toEmbedding_injective heq)
  · rintro h _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
    exact h hf₁ hf₂ fun heq => hne (congrArg PartiteFCopy.toEmbedding heq)

theorem PartiteFSystem.toFSystem_rangeUnique {W V : Type*} {F : SimpleGraph W}
    {L : PartiteGraph F V} (sys : PartiteFSystem F L) : sys.toFSystem.RangeUnique := by
  rintro _ ⟨f₁, _, rfl⟩ _ ⟨f₂, _, rfl⟩ hr
  exact congrArg PartiteFCopy.toEmbedding (PartiteFCopy.ext_range hr)

/-- Forget the vertex partition of a `PartiteConglomerate` to obtain a `WeakConglomerate`. -/
def PartiteConglomerate.toWeakConglomerate {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {L : PartiteGraph F V₁} {sys : PartiteFSystem F L} {N : PartiteGraph F V₂}
    (cong : PartiteConglomerate sys N) :
    WeakConglomerate F L.graph N.graph sys.toFSystem.copies where
  copiesF := PartiteFCopy.toEmbedding '' cong.copiesF
  copiesB := PartiteEmbedding.toEmbedding '' cong.copiesL
  isSemiInduced := by
    rintro _ ⟨ι, hι, rfl⟩ _ ⟨f, hf, rfl⟩
    exact ⟨ι.compFCopy f, (cong.isInducedSubsystem ι hι f).mpr hf, rfl⟩

theorem PartiteConglomerate.rangeUnique {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {L : PartiteGraph F V₁} {sys : PartiteFSystem F L} {N : PartiteGraph F V₂}
    (cong : PartiteConglomerate sys N) :
    Set.InjOn (fun f : F ↪g N.graph => Set.range f) cong.toWeakConglomerate.copiesF := by
  rintro _ ⟨f₁, _, rfl⟩ _ ⟨f₂, _, rfl⟩ hr
  exact congrArg PartiteFCopy.toEmbedding (PartiteFCopy.ext_range hr)

theorem PartiteConglomerate.toWeakConglomerate_cleanF_iff {W V₁ V₂ : Type*}
    {F : SimpleGraph W} {L : PartiteGraph F V₁} {sys : PartiteFSystem F L}
    {N : PartiteGraph F V₂} (cong : PartiteConglomerate sys N) :
    (cong.toWeakConglomerate.copiesF.Pairwise fun f₁ f₂ =>
      HasCleanIntersection N.graph (Set.range f₁) (Set.range f₂)) ↔
      (cong.copiesF.Pairwise fun f₁ f₂ =>
        HasCleanIntersection N.graph (Set.range f₁) (Set.range f₂)) := by
  constructor
  · intro h f₁ hf₁ f₂ hf₂ hne
    exact h ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩ fun heq => hne (PartiteFCopy.toEmbedding_injective heq)
  · rintro h _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
    exact h hf₁ hf₂ fun heq => hne (congrArg PartiteFCopy.toEmbedding heq)

theorem PartiteConglomerate.toWeakConglomerate_cleanBF_iff {W V₁ V₂ : Type*}
    {F : SimpleGraph W} {L : PartiteGraph F V₁} {sys : PartiteFSystem F L}
    {N : PartiteGraph F V₂} (cong : PartiteConglomerate sys N) :
    (∀ ι ∈ cong.toWeakConglomerate.copiesB, ∀ g ∈ cong.toWeakConglomerate.copiesF,
      (¬ ∃ f ∈ sys.toFSystem.copies, ι.comp f = g) →
      HasCleanIntersection N.graph (Set.range ι) (Set.range g)) ↔
      (∀ ι ∈ cong.copiesL, ∀ g ∈ cong.copiesF,
        (¬ ∃ f ∈ sys.copies, ι.compFCopy f = g) →
        HasCleanIntersection N.graph (Set.range ι) (Set.range g)) := by
  constructor
  · intro h ι hι g hg hnot
    refine h ι.toEmbedding ⟨ι, hι, rfl⟩ g.toEmbedding ⟨g, hg, rfl⟩ ?_
    rintro ⟨_, ⟨f, hf, rfl⟩, heq⟩; exact hnot ⟨f, hf, PartiteFCopy.toEmbedding_injective heq⟩
  · rintro h _ ⟨ι, hι, rfl⟩ _ ⟨g, hg, rfl⟩ hnot
    refine h ι hι g hg ?_
    rintro ⟨f, hf, heq⟩
    exact hnot ⟨f.toEmbedding, ⟨f, hf, rfl⟩, congrArg PartiteFCopy.toEmbedding heq⟩

/-- Forget the vertex orders of an `OrderedFSystem` to obtain an unordered `FSystem`. -/
def OrderedFSystem.toFSystem {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {B : SimpleGraph V} (sys : OrderedFSystem F B) : FSystem F B where
  copies := OrderedIndCopy.toGraphEmbedding '' sys.copies

theorem OrderedFSystem.toFSystem_hasCleanIntersections_iff {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {B : SimpleGraph V} (sys : OrderedFSystem F B) :
    sys.toFSystem.HasCleanIntersections ↔
      sys.copies.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂) := by
  constructor
  · intro h f₁ hf₁ f₂ hf₂ hne
    exact h ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩ fun heq =>
      hne (OrderedIndCopy.toGraphEmbedding_injective heq)
  · rintro h _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
    exact h hf₁ hf₂ fun heq => hne (congrArg OrderedIndCopy.toGraphEmbedding heq)

theorem OrderedFSystem.toFSystem_rangeUnique {W V : Type*} [Finite W] [LinearOrder W] [Preorder V]
    {F : SimpleGraph W} {B : SimpleGraph V} (sys : OrderedFSystem F B) :
    sys.toFSystem.RangeUnique := by
  rintro _ ⟨f₁, _, rfl⟩ _ ⟨f₂, _, rfl⟩ hr
  exact congrArg OrderedIndCopy.toGraphEmbedding (OrderedIndCopy.ext_range hr)

/-- Forget the vertex orders of an `OrderedConglomerate` to obtain a `WeakConglomerate`. -/
def OrderedConglomerate.toWeakConglomerate {W V₁ V₂ : Type*} [LinearOrder W] [LinearOrder V₁]
    [LinearOrder V₂] {F : SimpleGraph W} {B : SimpleGraph V₁} {H : SimpleGraph V₂}
    {ℬ_F : Set (OrderedIndCopy F B)} (cong : OrderedConglomerate F B H ℬ_F) :
    WeakConglomerate F B H (OrderedIndCopy.toGraphEmbedding '' ℬ_F) where
  copiesF := OrderedIndCopy.toGraphEmbedding '' cong.copiesF
  copiesB := OrderedIndCopy.toGraphEmbedding '' cong.copiesB
  isSemiInduced := by
    rintro _ ⟨ι, hι, rfl⟩ _ ⟨f, hf, rfl⟩
    exact ⟨ι.comp f, (cong.isInducedSubsystem ι hι f).mpr hf, rfl⟩

theorem OrderedConglomerate.isClean_iff {W V₁ V₂ : Type*} [LinearOrder W] [LinearOrder V₁]
    [LinearOrder V₂] {F : SimpleGraph W} {B : SimpleGraph V₁} {H : SimpleGraph V₂}
    {ℬ_F : Set (OrderedIndCopy F B)} (cong : OrderedConglomerate F B H ℬ_F) :
    cong.toWeakConglomerate.IsClean ↔ IsCleanConglomerate cong := by
  constructor
  · rintro ⟨hF, hBF, hBB⟩
    refine ⟨?_, ?_, ?_⟩
    · intro f₁ hf₁ f₂ hf₂ hne
      exact hF ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩ fun heq =>
        hne (OrderedIndCopy.toGraphEmbedding_injective heq)
    · intro ι hι g hg hnot
      refine hBF ι.toGraphEmbedding ⟨ι, hι, rfl⟩ g.toGraphEmbedding ⟨g, hg, rfl⟩ ?_
      rintro ⟨_, ⟨f, hf, rfl⟩, heq⟩
      exact hnot ⟨f, hf, OrderedIndCopy.toGraphEmbedding_injective heq⟩
    · intro ι₁ hι₁ ι₂ hι₂ hne
      rcases hBB ⟨ι₁, hι₁, rfl⟩ ⟨ι₂, hι₂, rfl⟩ fun heq =>
          hne (OrderedIndCopy.toGraphEmbedding_injective heq) with
        hcl | ⟨_, ⟨f₁, hf₁, rfl⟩, _, ⟨f₂, hf₂, rfl⟩, heq, hr⟩
      · exact Or.inl hcl
      · exact Or.inr ⟨f₁, hf₁, f₂, hf₂, OrderedIndCopy.toGraphEmbedding_injective heq, hr⟩
  · rintro ⟨hF, hBF, hBB⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
      exact hF hf₁ hf₂ fun heq => hne (congrArg OrderedIndCopy.toGraphEmbedding heq)
    · rintro _ ⟨ι, hι, rfl⟩ _ ⟨g, hg, rfl⟩ hnot
      refine hBF ι hι g hg ?_
      rintro ⟨f, hf, heq⟩
      exact hnot ⟨f.toGraphEmbedding, ⟨f, hf, rfl⟩, congrArg OrderedIndCopy.toGraphEmbedding heq⟩
    · rintro _ ⟨ι₁, hι₁, rfl⟩ _ ⟨ι₂, hι₂, rfl⟩ hne
      rcases hBB hι₁ hι₂ fun heq => hne (congrArg OrderedIndCopy.toGraphEmbedding heq) with
        hcl | ⟨f₁, hf₁, f₂, hf₂, heq, hr⟩
      · exact Or.inl hcl
      · exact Or.inr ⟨f₁.toGraphEmbedding, ⟨f₁, hf₁, rfl⟩, f₂.toGraphEmbedding, ⟨f₂, hf₂, rfl⟩,
          congrArg OrderedIndCopy.toGraphEmbedding heq, hr⟩

theorem OrderedConglomerate.rangeUnique {W V₁ V₂ : Type*} [Finite W] [LinearOrder W]
    [LinearOrder V₁] [LinearOrder V₂] {F : SimpleGraph W} {B : SimpleGraph V₁}
    {H : SimpleGraph V₂} {ℬ_F : Set (OrderedIndCopy F B)}
    (cong : OrderedConglomerate F B H ℬ_F) :
    Set.InjOn (fun f : F ↪g H => Set.range f) cong.toWeakConglomerate.copiesF := by
  rintro _ ⟨f₁, _, rfl⟩ _ ⟨f₂, _, rfl⟩ hr
  exact congrArg OrderedIndCopy.toGraphEmbedding (OrderedIndCopy.ext_range hr)

end UnorderedSystems

/-! ### 3. Pictures and Picture Embeddings -/

section Pictures

/-- A picture `(P, copiesB, copiesF)` over a weak `(B, ℬ_F)`-conglomerate `cg`. -/
structure Picture {W V₁ V₂ : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
    {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} (cg : WeakConglomerate F B G ℬ_F)
    (VP : Type*) where
  /-- The underlying `G`-partite graph on `VP`. -/
  graph : PartiteGraph G VP
  /-- Copies of `F` in `graph.graph`. -/
  copiesF : Set (F ↪g graph.graph)
  /-- Copies of `(B, ℬ_F)` forming induced `F`-subsystems of `(graph.graph, copiesF)`. -/
  copiesB : Set (B ↪g graph.graph)
  /-- Induced subsystem property for every `ι ∈ copiesB`. -/
  isInducedSubsystem : ∀ ι ∈ copiesB, ∀ f : F ↪g B, ι.comp f ∈ copiesF ↔ f ∈ ℬ_F
  /-- Canonical projection of every `f ∈ copiesF` belongs to `cg.copiesF`. -/
  projF_mem : ∀ f ∈ copiesF, ∃ g ∈ cg.copiesF, ∀ x : W, graph.part (f x) = g x
  /-- Canonical projection of every `ι ∈ copiesB` belongs to `cg.copiesB`. -/
  projB_mem : ∀ ι ∈ copiesB, ∃ j ∈ cg.copiesB, ∀ v : V₁, graph.part (ι v) = j v

namespace Picture

variable {W V₁ V₂ VP : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}

/-- Forget the `G`-partite structure of a picture to view it as a `WeakConglomerate`. -/
def toWeakConglomerate (P : Picture cg VP) : WeakConglomerate F B P.graph.graph ℬ_F where
  copiesF := P.copiesF
  copiesB := P.copiesB
  isSemiInduced := fun ι hι f hf => (P.isInducedSubsystem ι hι f).mpr hf

/-- A picture is clean if its underlying weak conglomerate is clean. -/
def IsClean (P : Picture cg VP) : Prop := P.toWeakConglomerate.IsClean

theorem isClean_def (P : Picture cg VP) : P.IsClean = P.toWeakConglomerate.IsClean := rfl

@[simp] theorem isClean_iff {P : Picture cg VP} :
    P.IsClean ↔ P.toWeakConglomerate.IsClean := Iff.rfl

/-- Canonical projection of a copy `f ∈ P.copiesF` into `cg.copiesF`. -/
noncomputable def projF (P : Picture cg VP) (f : F ↪g P.graph.graph) (hf : f ∈ P.copiesF) :
    F ↪g G := Classical.choose (P.projF_mem f hf)

theorem projF_mem_copies (P : Picture cg VP) (f : F ↪g P.graph.graph) (hf : f ∈ P.copiesF) :
    P.projF f hf ∈ cg.copiesF := (Classical.choose_spec (P.projF_mem f hf)).1

@[simp] theorem projF_apply (P : Picture cg VP) (f : F ↪g P.graph.graph)
    (hf : f ∈ P.copiesF) (x : W) : P.projF f hf x = P.graph.part (f x) :=
  ((Classical.choose_spec (P.projF_mem f hf)).2 x).symm

theorem projF_eq_of_part (P : Picture cg VP) {f : F ↪g P.graph.graph} (hf : f ∈ P.copiesF)
    {g : F ↪g G} (hg : ∀ x : W, P.graph.part (f x) = g x) : P.projF f hf = g := by
  ext x; exact (P.projF_apply f hf x).trans (hg x)

/-- Canonical projection of a copy `ι ∈ P.copiesB` into `cg.copiesB`. -/
noncomputable def projB (P : Picture cg VP) (ι : B ↪g P.graph.graph) (hι : ι ∈ P.copiesB) :
    B ↪g G := Classical.choose (P.projB_mem ι hι)

theorem projB_mem_copies (P : Picture cg VP) (ι : B ↪g P.graph.graph) (hι : ι ∈ P.copiesB) :
    P.projB ι hι ∈ cg.copiesB := (Classical.choose_spec (P.projB_mem ι hι)).1

@[simp] theorem projB_apply (P : Picture cg VP) (ι : B ↪g P.graph.graph) (hι : ι ∈ P.copiesB)
    (v : V₁) : P.projB ι hι v = P.graph.part (ι v) :=
  ((Classical.choose_spec (P.projB_mem ι hι)).2 v).symm

theorem projB_eq_of_part (P : Picture cg VP) {ι : B ↪g P.graph.graph} (hι : ι ∈ P.copiesB)
    {j : B ↪g G} (hj : ∀ v : V₁, P.graph.part (ι v) = j v) : P.projB ι hι = j := by
  ext v; exact (P.projB_apply ι hι v).trans (hj v)

/-- The canonical projection `P.graph.part` is injective on `Set.range f` for `f ∈ P.copiesF`. -/
theorem proj_injOn_range_F (P : Picture cg VP) {f : F ↪g P.graph.graph} (hf : f ∈ P.copiesF) :
    Set.InjOn P.graph.part (Set.range f) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  have hproj : P.projF f hf x = P.projF f hf y := by simpa using hxy
  exact congrArg f ((P.projF f hf).injective hproj)

/-- The canonical projection `P.graph.part` is injective on `Set.range ι` for `ι ∈ P.copiesB`. -/
theorem proj_injOn_range_B (P : Picture cg VP) {ι : B ↪g P.graph.graph} (hι : ι ∈ P.copiesB) :
    Set.InjOn P.graph.part (Set.range ι) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv
  have hproj : P.projB ι hι u = P.projB ι hι v := by simpa using huv
  exact congrArg ι ((P.projB ι hι).injective hproj)

/-- Range-uniqueness of `cg.copiesF` lifts to `P.copiesF`. -/
theorem rangeUnique_of (P : Picture cg VP)
    (hcg : Set.InjOn (fun g : F ↪g G => Set.range g) cg.copiesF) :
    Set.InjOn (fun f : F ↪g P.graph.graph => Set.range f) P.copiesF := by
  intro f₁ hf₁ f₂ hf₂ hr
  dsimp only at hr
  have him : P.graph.part '' Set.range f₁ = P.graph.part '' Set.range f₂ := by rw [hr]
  have hrf : ∀ (f : F ↪g P.graph.graph) (hf : f ∈ P.copiesF),
      P.graph.part '' Set.range f = Set.range (P.projF f hf) := fun f hf => by ext z; simp
  rw [hrf f₁ hf₁, hrf f₂ hf₂] at him
  have hproj_eq : P.projF f₁ hf₁ = P.projF f₂ hf₂ :=
    hcg (P.projF_mem_copies f₁ hf₁) (P.projF_mem_copies f₂ hf₂) him
  ext x
  obtain ⟨y, hy⟩ : f₁ x ∈ Set.range f₂ := hr ▸ Set.mem_range_self x
  have hxy_proj : P.projF f₁ hf₁ x = P.projF f₂ hf₂ y := by simp [← hy]
  rw [← hproj_eq] at hxy_proj
  exact ((P.projF f₁ hf₁).injective hxy_proj) ▸ hy.symm

end Picture

/-- An embedding of pictures `P₀` into `P` over `cg`: a `G`-partite embedding preserving
`copiesF` and `copiesB`. -/
structure PictureCopy {W V₁ V₂ V₀ V : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
    {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}
    (P₀ : Picture cg V₀) (P : Picture cg V) where
  /-- The underlying `G`-partite embedding `P₀.graph ↪g P.graph`. -/
  toPartiteEmbedding : PartiteEmbedding P₀.graph P.graph
  /-- Every copy in `P₀.copiesF` maps into `P.copiesF`. -/
  mapF : ∀ f ∈ P₀.copiesF, toPartiteEmbedding.toEmbedding.comp f ∈ P.copiesF
  /-- Every copy in `P₀.copiesB` maps into `P.copiesB`. -/
  mapB : ∀ ι ∈ P₀.copiesB, toPartiteEmbedding.toEmbedding.comp ι ∈ P.copiesB

namespace PictureCopy

variable {W V₁ V₂ V₀ V V' : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}
  {P₀ : Picture cg V₀} {P : Picture cg V} {P' : Picture cg V'}

instance : FunLike (PictureCopy P₀ P) V₀ V where
  coe em := DFunLike.coe em.toPartiteEmbedding
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by congr; exact DFunLike.coe_injective h

@[ext] theorem ext {em₁ em₂ : PictureCopy P₀ P} (h : ∀ v, em₁ v = em₂ v) : em₁ = em₂ :=
  DFunLike.ext _ _ h

/-- The underlying graph embedding `P₀.graph.graph ↪g P.graph.graph`. -/
def toEmbedding (em : PictureCopy P₀ P) : P₀.graph.graph ↪g P.graph.graph :=
  em.toPartiteEmbedding.toEmbedding

@[simp] theorem coe_toPartiteEmbedding (em : PictureCopy P₀ P) : ⇑em.toPartiteEmbedding = em := rfl
@[simp] theorem coe_toEmbedding (em : PictureCopy P₀ P) : ⇑em.toEmbedding = em := rfl
@[simp] theorem part_coe (em : PictureCopy P₀ P) (v : V₀) :
    P.graph.part (em v) = P₀.graph.part v := em.toPartiteEmbedding.part_comp v
theorem injective (em : PictureCopy P₀ P) : Function.Injective em := em.toPartiteEmbedding.injective
@[simp] theorem map_adj_iff (em : PictureCopy P₀ P) {u v : V₀} :
    P.graph.graph.Adj (em u) (em v) ↔ P₀.graph.graph.Adj u v := em.toPartiteEmbedding.map_adj_iff

/-- Identity picture embedding. -/
@[refl] def refl (P : Picture cg V) : PictureCopy P P where
  toPartiteEmbedding := PartiteEmbedding.id P.graph
  mapF := fun f hf => by
    have h : (PartiteEmbedding.id P.graph).toEmbedding.comp f = f := by ext x; rfl
    exact h ▸ hf
  mapB := fun ι hι => by
    have h : (PartiteEmbedding.id P.graph).toEmbedding.comp ι = ι := by ext v; rfl
    exact h ▸ hι

@[simp] theorem refl_apply (P : Picture cg V) (v : V) : refl P v = v := rfl

/-- Composition of picture embeddings. -/
def comp (em₂ : PictureCopy P P') (em₁ : PictureCopy P₀ P) : PictureCopy P₀ P' where
  toPartiteEmbedding := em₂.toPartiteEmbedding.comp em₁.toPartiteEmbedding
  mapF := fun f hf => by
    have h : (em₂.toPartiteEmbedding.comp em₁.toPartiteEmbedding).toEmbedding.comp f =
        em₂.toPartiteEmbedding.toEmbedding.comp (em₁.toPartiteEmbedding.toEmbedding.comp f) := by
      ext x; rfl
    exact h ▸ em₂.mapF _ (em₁.mapF f hf)
  mapB := fun ι hι => by
    have h : (em₂.toPartiteEmbedding.comp em₁.toPartiteEmbedding).toEmbedding.comp ι =
        em₂.toPartiteEmbedding.toEmbedding.comp (em₁.toPartiteEmbedding.toEmbedding.comp ι) := by
      ext v; rfl
    exact h ▸ em₂.mapB _ (em₁.mapB ι hι)

@[simp] theorem comp_apply (em₂ : PictureCopy P P') (em₁ : PictureCopy P₀ P) (v : V₀) :
    em₂.comp em₁ v = em₂ (em₁ v) := rfl

theorem projF_comp (em : PictureCopy P₀ P) {f : F ↪g P₀.graph.graph} (hf : f ∈ P₀.copiesF) :
    P.projF (em.toEmbedding.comp f) (em.mapF f hf) = P₀.projF f hf := by
  ext x; simp [toEmbedding]

theorem projB_comp (em : PictureCopy P₀ P) {ι : B ↪g P₀.graph.graph} (hι : ι ∈ P₀.copiesB) :
    P.projB (em.toEmbedding.comp ι) (em.mapB ι hι) = P₀.projB ι hι := by
  ext v; simp [toEmbedding]

end PictureCopy

end Pictures

/-! ### 4. Constituents of a Picture -/

section Constituents

variable {W V₁ V₂ VP : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)} {cg : WeakConglomerate F B G ℬ_F}

/-- Vertex type of the constituent of `P` over a copy `g : F ↪g G`. -/
abbrev ConstituentVert (P : Picture cg VP) (g : F ↪g G) : Type _ :=
  { v : VP // P.graph.part v ∈ Set.range g }

namespace Picture

/-- The `F`-partite graph of the constituent of `P` over `g : F ↪g G`. -/
noncomputable def constituentGraph (P : Picture cg VP) (g : F ↪g G) :
    PartiteGraph F (ConstituentVert P g) where
  graph := P.graph.graph.induce { v : VP | P.graph.part v ∈ Set.range g }
  part v := Classical.choose v.2
  map_adj {u v} h := by
    have hu : g (Classical.choose u.2) = P.graph.part u.1 := Classical.choose_spec u.2
    have hv : g (Classical.choose v.2) = P.graph.part v.1 := Classical.choose_spec v.2
    rw [← g.map_adj_iff, hu, hv]; exact P.graph.map_adj h

@[simp] theorem constituentGraph_part_spec (P : Picture cg VP) (g : F ↪g G)
    (v : ConstituentVert P g) : g ((P.constituentGraph g).part v) = P.graph.part v.1 :=
  Classical.choose_spec v.2

/-- Canonical graph embedding of `(P.constituentGraph g).graph` into `P.graph.graph`. -/
def constituentEmb (P : Picture cg VP) (g : F ↪g G) :
    (P.constituentGraph g).graph ↪g P.graph.graph :=
  SimpleGraph.Embedding.induce { v : VP | P.graph.part v ∈ Set.range g }

@[simp] theorem constituentEmb_apply (P : Picture cg VP) (g : F ↪g G)
    (v : ConstituentVert P g) : P.constituentEmb g v = v.1 := rfl

/-- The constituent partite `F`-system of `P` over `g : F ↪g G`. -/
noncomputable def constituentSys (P : Picture cg VP) (g : F ↪g G) :
    PartiteFSystem F (P.constituentGraph g) where
  copies :=
    { k : PartiteFCopy F (P.constituentGraph g) |
      (P.constituentEmb g).comp k.toEmbedding ∈ P.copiesF }

/-- Lift a copy `f : F ↪g P.graph.graph` projecting onto `g` to a `PartiteFCopy` in the
constituent over `g`. -/
noncomputable def toConstituentFCopy (P : Picture cg VP) (g : F ↪g G)
    (f : F ↪g P.graph.graph) (hfg : ∀ x : W, P.graph.part (f x) = g x) :
    PartiteFCopy F (P.constituentGraph g) where
  toEmbedding :=
    { toFun := fun x => ⟨f x, ⟨x, (hfg x).symm⟩⟩
      inj' := fun _ _ h => f.injective (congrArg Subtype.val h)
      map_rel_iff' := fun {_ _} => f.map_adj_iff }
  part_apply := fun x => g.injective <|
    (P.constituentGraph_part_spec g ⟨f x, ⟨x, (hfg x).symm⟩⟩).trans (hfg x)

@[simp] theorem toConstituentFCopy_coe (P : Picture cg VP) (g : F ↪g G)
    (f : F ↪g P.graph.graph) (hfg : ∀ x : W, P.graph.part (f x) = g x) (x : W) :
    (P.toConstituentFCopy g f hfg x).1 = f x := rfl

theorem toConstituentFCopy_mem_iff (P : Picture cg VP) (g : F ↪g G)
    (f : F ↪g P.graph.graph) (hfg : ∀ x : W, P.graph.part (f x) = g x) :
    P.toConstituentFCopy g f hfg ∈ (P.constituentSys g).copies ↔ f ∈ P.copiesF := by
  have heq : (P.constituentEmb g).comp (P.toConstituentFCopy g f hfg).toEmbedding = f := by
    ext x; rfl
  simp [constituentSys, heq]

/-- Project a `PartiteFCopy` in the constituent over `g` back to `F ↪g P.graph.graph`. -/
noncomputable def fromConstituentFCopy (P : Picture cg VP) (g : F ↪g G)
    (k : PartiteFCopy F (P.constituentGraph g)) : F ↪g P.graph.graph :=
  (P.constituentEmb g).comp k.toEmbedding

@[simp] theorem fromConstituentFCopy_apply (P : Picture cg VP) (g : F ↪g G)
    (k : PartiteFCopy F (P.constituentGraph g)) (x : W) :
    P.fromConstituentFCopy g k x = (k x).1 := rfl

theorem fromConstituentFCopy_part (P : Picture cg VP) (g : F ↪g G)
    (k : PartiteFCopy F (P.constituentGraph g)) (x : W) :
    P.graph.part (P.fromConstituentFCopy g k x) = g x := by
  rw [fromConstituentFCopy_apply, ← P.constituentGraph_part_spec g (k x), k.part_coe]

theorem fromConstituentFCopy_mem_iff (P : Picture cg VP) (g : F ↪g G)
    (k : PartiteFCopy F (P.constituentGraph g)) :
    P.fromConstituentFCopy g k ∈ P.copiesF ↔ k ∈ (P.constituentSys g).copies := Iff.rfl

@[simp] theorem fromConstituentFCopy_toConstituentFCopy (P : Picture cg VP) (g : F ↪g G)
    (f : F ↪g P.graph.graph) (hfg : ∀ x : W, P.graph.part (f x) = g x) :
    P.fromConstituentFCopy g (P.toConstituentFCopy g f hfg) = f := by ext x; rfl

@[simp] theorem toConstituentFCopy_fromConstituentFCopy (P : Picture cg VP) (g : F ↪g G)
    (k : PartiteFCopy F (P.constituentGraph g)) :
    P.toConstituentFCopy g (P.fromConstituentFCopy g k)
      (P.fromConstituentFCopy_part g k) = k := by ext x; rfl

/-- If `P` is clean, then every constituent `(P.constituentGraph g, P.constituentSys g)` has
clean intersections. -/
theorem constituentSys_hasCleanIntersections (P : Picture cg VP) (g : F ↪g G)
    (hclean : P.IsClean) : (P.constituentSys g).HasCleanIntersections := by
  intro k₁ hk₁ k₂ hk₂ hne
  have hfne : P.fromConstituentFCopy g k₁ ≠ P.fromConstituentFCopy g k₂ := fun h =>
    hne (PartiteFCopy.ext fun x => Subtype.ext (DFunLike.congr_fun h x))
  have hcl : HasCleanIntersection P.graph.graph
      (Set.range (P.fromConstituentFCopy g k₁))
      (Set.range (P.fromConstituentFCopy g k₂)) := hclean.cleanF hk₁ hk₂ hfne
  have hrange : ∀ k : PartiteFCopy F (P.constituentGraph g),
      Set.range (P.fromConstituentFCopy g k) = P.constituentEmb g '' Set.range k :=
    fun k => by ext v; simp [fromConstituentFCopy]
  rw [hrange k₁, hrange k₂] at hcl
  exact (hasCleanIntersection_image_iff (P.constituentEmb g)).mp hcl

/-- If every copy in `P.copiesF` is `m`-induced, then every copy in `(P.constituentSys g).copies`
is `m`-induced. -/
theorem constituentSys_nInduced (P : Picture cg VP) (g : F ↪g G) {m : ℕ}
    (hm : ∀ f ∈ P.copiesF, IsNInduced f m) :
    ∀ k ∈ (P.constituentSys g).copies, IsNInduced k.toEmbedding m :=
  fun _ hk => isNInduced_of_comp (P.constituentEmb g) (hm _ hk)

end Picture

end Constituents

/-! ### 5. Picture Zero -/

section PictureZero

variable {W V₁ V₂ : Type*} {F : SimpleGraph W} {B : SimpleGraph V₁}
  {G : SimpleGraph V₂} {ℬ_F : Set (F ↪g B)}

/-- The underlying `G`-partite graph of picture zero over `cg`: vertex-disjoint copies of `B`,
one for each `j ∈ cg.copiesB`. -/
def pictureZeroGraph (cg : WeakConglomerate F B G ℬ_F) :
    PartiteGraph G (cg.copiesB × V₁) where
  graph :=
    { Adj := fun a b => a.1 = b.1 ∧ B.Adj a.2 b.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => B.irrefl h.2⟩ }
  part a := a.1.1 a.2
  map_adj {u v} h := by
    rcases h with ⟨h1, h2⟩; rw [h1]; exact v.1.1.map_rel_iff.mpr h2

@[simp] theorem pictureZeroGraph_adj (cg : WeakConglomerate F B G ℬ_F) (a b : cg.copiesB × V₁) :
    (pictureZeroGraph cg).graph.Adj a b ↔ a.1 = b.1 ∧ B.Adj a.2 b.2 := Iff.rfl

@[simp] theorem pictureZeroGraph_part (cg : WeakConglomerate F B G ℬ_F) (a : cg.copiesB × V₁) :
    (pictureZeroGraph cg).part a = a.1.1 a.2 := rfl

/-- Canonical embedding of `B` into the `j`-th component of `pictureZeroGraph cg`. -/
def pictureZeroCopyB (cg : WeakConglomerate F B G ℬ_F) (j : cg.copiesB) :
    B ↪g (pictureZeroGraph cg).graph where
  toFun v := ⟨j, v⟩
  inj' {_ _} h := congrArg Prod.snd h
  map_rel_iff' := ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

@[simp] theorem pictureZeroCopyB_apply (cg : WeakConglomerate F B G ℬ_F) (j : cg.copiesB)
    (v : V₁) : pictureZeroCopyB cg j v = ⟨j, v⟩ := rfl

/-- Picture zero over a weak `(B, ℬ_F)`-conglomerate `cg`: vertex-disjoint copies of `(B, ℬ_F)`
indexed by `cg.copiesB`. -/
def pictureZero (cg : WeakConglomerate F B G ℬ_F) : Picture cg (cg.copiesB × V₁) where
  graph := pictureZeroGraph cg
  copiesF :=
    { g : F ↪g (pictureZeroGraph cg).graph |
      ∃ (j : cg.copiesB) (f : F ↪g B), f ∈ ℬ_F ∧ (pictureZeroCopyB cg j).comp f = g }
  copiesB := Set.range (pictureZeroCopyB cg)
  isInducedSubsystem := by
    rintro _ ⟨j, rfl⟩ f
    refine ⟨?_, fun hf => ⟨j, f, hf, rfl⟩⟩
    rintro ⟨j', f', hf', heq⟩
    have hfeq : f' = f := by ext x; exact congrArg Prod.snd (DFunLike.congr_fun heq x)
    exact hfeq ▸ hf'
  projF_mem := by
    rintro _ ⟨j, f, hf, rfl⟩
    exact ⟨j.1.comp f, cg.isSemiInduced j.1 j.2 f hf, fun _ => rfl⟩
  projB_mem := by
    rintro _ ⟨j, rfl⟩
    exact ⟨j.1, j.2, fun _ => rfl⟩

@[simp] theorem pictureZero_graph (cg : WeakConglomerate F B G ℬ_F) :
    (pictureZero cg).graph = pictureZeroGraph cg := rfl

@[simp] theorem pictureZero_copiesF (cg : WeakConglomerate F B G ℬ_F) :
    (pictureZero cg).copiesF =
      { g : F ↪g (pictureZeroGraph cg).graph |
        ∃ (j : cg.copiesB) (f : F ↪g B), f ∈ ℬ_F ∧ (pictureZeroCopyB cg j).comp f = g } := rfl

@[simp] theorem pictureZero_copiesB (cg : WeakConglomerate F B G ℬ_F) :
    (pictureZero cg).copiesB = Set.range (pictureZeroCopyB cg) := rfl

/-- If `ℬ_F` has clean intersections in `B`, then `pictureZero cg` is a clean picture. -/
theorem pictureZero_isClean (cg : WeakConglomerate F B G ℬ_F)
    (hℬ : ℬ_F.Pairwise fun f₁ f₂ => HasCleanIntersection B (Set.range f₁) (Set.range f₂)) :
    (pictureZero cg).IsClean := by
  dsimp only [Picture.IsClean, Picture.toWeakConglomerate, pictureZero]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨j₁, f₁, hf₁, rfl⟩ _ ⟨j₂, f₂, hf₂, rfl⟩ hne
    by_cases hj : j₁ = j₂
    · subst hj
      have hfne : f₁ ≠ f₂ := fun h => hne (congrArg (pictureZeroCopyB cg j₁).comp h)
      have him : ∀ f : F ↪g B,
          Set.range ((pictureZeroCopyB cg j₁).comp f) = pictureZeroCopyB cg j₁ '' Set.range f :=
        fun f => by ext v; simp
      rw [him f₁, him f₂]
      exact (hasCleanIntersection_image_iff (pictureZeroCopyB cg j₁)).mpr (hℬ hf₁ hf₂ hfne)
    · refine Or.inl ?_
      rintro ⟨j, v⟩ ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      exact (hj ((congrArg Prod.fst hx₁).trans (congrArg Prod.fst hx₂).symm)).elim
  · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, f, hf, rfl⟩ hnot
    have hj : j₁ ≠ j₂ := by rintro rfl; exact hnot ⟨f, hf, rfl⟩
    refine Or.inl ?_
    rintro ⟨j, v⟩ ⟨⟨v₁, hv₁⟩, ⟨x₂, hx₂⟩⟩
    exact (hj ((congrArg Prod.fst hv₁).trans (congrArg Prod.fst hx₂).symm)).elim
  · rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne
    have hj : j₁ ≠ j₂ := fun h => hne (congrArg (pictureZeroCopyB cg) h)
    refine Or.inl (Or.inl ?_)
    rintro ⟨j, v⟩ ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    exact (hj ((congrArg Prod.fst hv₁).trans (congrArg Prod.fst hv₂).symm)).elim

/-- If `cg.copiesB` is nonempty and `V₁, V₂` are finite, `pictureZero cg` has the same clique
number as `B`. -/
theorem pictureZero_cliqueNum [Finite V₁] [Finite V₂] {cg : WeakConglomerate F B G ℬ_F}
    (hne : cg.copiesB.Nonempty) :
    (pictureZero cg).graph.graph.cliqueNum = B.cliqueNum := by
  have : Finite (B ↪g G) := DFunLike.finite _
  obtain ⟨j₀, hj₀⟩ := hne
  exact cliqueNum_eq_of_copy_of_hom (pictureZeroCopyB cg ⟨j₀, hj₀⟩).toCopy ⟨Prod.snd, fun h => h.2⟩

/-- If `cg.copiesB` is nonempty, `pictureZero cg` has the same extended odd girth as `B`. -/
theorem pictureZero_eoddGirth {cg : WeakConglomerate F B G ℬ_F} (hne : cg.copiesB.Nonempty) :
    (pictureZero cg).graph.graph.eoddGirth = B.eoddGirth := by
  obtain ⟨j₀, hj₀⟩ := hne
  exact eoddGirth_eq_of_copy_of_hom (pictureZeroCopyB cg ⟨j₀, hj₀⟩).toCopy
    ⟨Prod.snd, fun h => h.2⟩

private lemma pictureZero_walk_fst_eq {cg : WeakConglomerate F B G ℬ_F} {j : cg.copiesB}
    {u : V₁} {w : cg.copiesB × V₁} (p : (pictureZeroGraph cg).graph.Walk ⟨j, u⟩ w) :
    ∀ z ∈ p.support, z.1 = j := by
  have hgen : ∀ {a b : cg.copiesB × V₁} (q : (pictureZeroGraph cg).graph.Walk a b),
      ∀ z ∈ q.support, z.1 = a.1 := by
    intro a b q
    induction q with
    | nil => intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]
    | @cons a b c hadj q' ih =>
      intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · rfl
      · exact (ih z hz').trans hadj.1.symm
  exact hgen p

/-- If every copy in `ℬ_F` is `m`-induced in `B`, then every copy in `(pictureZero cg).copiesF`
is `m`-induced in `pictureZero cg`. -/
theorem pictureZero_nInduced {cg : WeakConglomerate F B G ℬ_F} {m : ℕ}
    (hm : ∀ f ∈ ℬ_F, IsNInduced f m) :
    ∀ g ∈ (pictureZero cg).copiesF, IsNInduced g m := by
  dsimp only [pictureZero]
  rintro _ ⟨j, f, hf, rfl⟩
  rw [isNInduced_iff_walk]
  intro x y p ⟨v, hv, hvn⟩ hlen
  let π : (pictureZeroGraph cg).graph →g B := ⟨Prod.snd, fun h => h.2⟩
  let q := p.map π
  have hvfst : v.1 = j := pictureZero_walk_fst_eq p v hv
  have hvmem : v.2 ∈ q.support := by rw [Walk.support_map]; exact List.mem_map_of_mem hv
  have hvnot : v.2 ∉ Set.range f := fun ⟨z, hz⟩ => hvn ⟨z, Prod.ext hvfst.symm hz⟩
  have hqlen : q.length = p.length := p.length_map π
  exact hqlen ▸ (isNInduced_iff_walk f m).mp (hm f hf) q ⟨v.2, hvmem, hvnot⟩
    (hqlen.symm ▸ hlen)

/-- Every `j ∈ cg.copiesB` lifts to a copy `ι ∈ (pictureZero cg).copiesB` whose canonical
projection is `j`. -/
theorem pictureZero_copy_exists (cg : WeakConglomerate F B G ℬ_F) {j : B ↪g G}
    (hj : j ∈ cg.copiesB) :
    ∃ (ι : B ↪g (pictureZero cg).graph.graph) (hι : ι ∈ (pictureZero cg).copiesB),
      (pictureZero cg).projB ι hι = j :=
  ⟨pictureZeroCopyB cg ⟨j, hj⟩, ⟨⟨j, hj⟩, rfl⟩,
    (pictureZero cg).projB_eq_of_part ⟨⟨j, hj⟩, rfl⟩ fun _ => rfl⟩

end PictureZero

end Papers.arxiv_2606_16955
