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

public import Papers.arxiv_2606_16955.Defs
public import Mathlib.Combinatorics.HalesJewett

/-!
# Partite Graphs, Conglomerates, and the Hales–Jewett Construction

Formalization of the partite Hales–Jewett construction and its structural properties from
Azócar Carvajal–Basu–Reiher–Rödl–Santos–Schacht, *Canonical Ramsey theorem for graphs with clean
intersections* (`arXiv:2606.16955`):

## Main declarations

* `PartiteGraph`, `PartiteGraph.proj`: `F`-partite graphs and their canonical graph homomorphism
  to `F`.
* `PartiteFCopy`: `F`-partite copies of `F` in an `F`-partite graph `L`, determined uniquely by
  their vertex range (`PartiteFCopy.ext_range`).
* `PartiteEmbedding`: `F`-partite embeddings `L ↪g N` preserving vertex classes, with identity,
  composition, and pushforward on `PartiteFCopy`.
* `PartiteFSystem`, `PartiteFSystem.HasCleanIntersections`: partite `F`-systems and pairwise clean
  intersections.
* `PartiteConglomerate`, `PartiteMonoArrow`: partite `(L, ℒ_F)`-conglomerates and the partition
  arrow `𝒩_L ⟶ (L, ℒ_F)^F_r`.
* `HJVertex`, `hjPartiteGraph`, `hjProj`, `hjCopyMap`, `hjLineEmb`: the Hales–Jewett power
  construction `HJ_r(L, ℒ_F)`.
* `hjLineEmb_clm`, `exists_hj_conglomerate`: distance preservation, intersection bounds,
  induced subsystem property, clique number and odd girth preservation, `m`-inducedness transfer,
  and clean intersections for `HJ_r(L, ℒ_F)`.

## Source correspondence

* `canonical-clean.tex`:
  * Partite graphs, systems, and conglomerates: `PartiteGraph`, `PartiteFCopy`,
    `PartiteEmbedding`, `PartiteFSystem`, `PartiteConglomerate`, `PartiteMonoArrow`.
  * Steps 1–5 of `HJ_r(L, ℒ_F)`: `HJVertex`, `hjPartiteGraph`, `hjCopyMap`, `hjLineEmb`.
  * `\label{clm:HJlines}`: `hjLineEmb_clm`.
  * `\label{lem:HJconstr}`: `exists_hj_conglomerate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Partite Graphs, Copies, Embeddings, Systems, and Conglomerates -/

section PartiteStructures

/-- An `F`-partite graph on vertex type `V`: a simple graph `graph` equipped with a vertex
partition `part : V → W` such that every edge of `graph` projects to an edge of `F`. -/
structure PartiteGraph {W : Type*} (F : SimpleGraph W) (V : Type*) where
  /-- The underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- The vertex-class map `V → W` partitioning `V` into independent sets. -/
  part : V → W
  /-- Adjacency in `graph` projects to adjacency in `F`. -/
  map_adj : ∀ ⦃u v : V⦄, graph.Adj u v → F.Adj (part u) (part v)

namespace PartiteGraph

variable {W V : Type*} {F : SimpleGraph W}

/-- The canonical graph homomorphism from an `F`-partite graph `L` to `F`. -/
def proj (L : PartiteGraph F V) : L.graph →g F :=
  ⟨L.part, fun h => L.map_adj h⟩

@[simp]
theorem proj_apply (L : PartiteGraph F V) (v : V) : L.proj v = L.part v :=
  rfl

end PartiteGraph

/-- An `F`-partite copy of `F` in an `F`-partite graph `L`: an induced graph embedding
`F ↪g L.graph` sending each vertex `x` of `F` into the vertex class `L.part ⁻¹' {x}`. -/
structure PartiteFCopy {W V : Type*} (F : SimpleGraph W) (L : PartiteGraph F V) where
  /-- The underlying graph embedding `F ↪g L.graph`. -/
  toEmbedding : F ↪g L.graph
  /-- Each vertex `x` of `F` maps into the `x`-th vertex class of `L`. -/
  part_apply : ∀ x : W, L.part (toEmbedding x) = x

namespace PartiteFCopy

variable {W V : Type*} {F : SimpleGraph W} {L : PartiteGraph F V}

instance : FunLike (PartiteFCopy F L) W V where
  coe f := DFunLike.coe f.toEmbedding
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

/-- Two `F`-partite copies of `F` in `L` are equal iff they agree on every vertex. -/
@[ext]
theorem ext {f₁ f₂ : PartiteFCopy F L} (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toEmbedding (f : PartiteFCopy F L) : ⇑f.toEmbedding = f :=
  rfl

@[simp]
theorem coe_mk (f : F ↪g L.graph) (hf : ∀ x : W, L.part (f x) = x) :
    ⇑(PartiteFCopy.mk f hf) = f :=
  rfl

@[simp]
theorem part_coe (f : PartiteFCopy F L) (x : W) : L.part (f x) = x :=
  f.part_apply x

/-- The underlying vertex map of a `PartiteFCopy` is injective. -/
theorem injective (f : PartiteFCopy F L) : Function.Injective f :=
  f.toEmbedding.injective

@[simp]
theorem map_adj_iff (f : PartiteFCopy F L) {x y : W} : L.graph.Adj (f x) (f y) ↔ F.Adj x y :=
  f.toEmbedding.map_adj_iff

/-- A `PartiteFCopy` is uniquely determined whenever its vertex range is contained in another's. -/
theorem ext_of_range_subset {f₁ f₂ : PartiteFCopy F L} (h : Set.range f₁ ⊆ Set.range f₂) :
    f₁ = f₂ := by
  ext x
  obtain ⟨y, hy⟩ := h (Set.mem_range_self x)
  have hyx : y = x := by rw [← f₂.part_coe y, hy, f₁.part_coe x]
  exact hyx ▸ hy.symm

/-- A `PartiteFCopy` is uniquely determined by its vertex range (without needing a vertex order). -/
theorem ext_range {f₁ f₂ : PartiteFCopy F L} (h : Set.range f₁ = Set.range f₂) : f₁ = f₂ :=
  ext_of_range_subset h.subset

instance [Finite W] [Finite V] : Finite (PartiteFCopy F L) :=
  DFunLike.finite _

end PartiteFCopy

/-- An `F`-partite embedding of an `F`-partite graph `L` into an `F`-partite graph `N`: a graph
embedding `L.graph ↪g N.graph` preserving vertex classes. -/
structure PartiteEmbedding {W V₁ V₂ : Type*} {F : SimpleGraph W}
    (L : PartiteGraph F V₁) (N : PartiteGraph F V₂) where
  /-- The underlying graph embedding `L.graph ↪g N.graph`. -/
  toEmbedding : L.graph ↪g N.graph
  /-- The embedding maps each vertex class of `L` into the corresponding vertex class of `N`. -/
  part_comp : ∀ v : V₁, N.part (toEmbedding v) = L.part v

namespace PartiteEmbedding

section Basic

variable {W V₁ V₂ : Type*} {F : SimpleGraph W}
  {L : PartiteGraph F V₁} {N : PartiteGraph F V₂}

instance : FunLike (PartiteEmbedding L N) V₁ V₂ where
  coe ι := DFunLike.coe ι.toEmbedding
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

/-- Two `F`-partite embeddings are equal iff they agree on every vertex. -/
@[ext]
theorem ext {ι₁ ι₂ : PartiteEmbedding L N} (h : ∀ v, ι₁ v = ι₂ v) : ι₁ = ι₂ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toEmbedding (ι : PartiteEmbedding L N) : ⇑ι.toEmbedding = ι :=
  rfl

@[simp]
theorem coe_mk (ι : L.graph ↪g N.graph) (hι : ∀ v : V₁, N.part (ι v) = L.part v) :
    ⇑(PartiteEmbedding.mk ι hι) = ι :=
  rfl

@[simp]
theorem part_coe (ι : PartiteEmbedding L N) (v : V₁) : N.part (ι v) = L.part v :=
  ι.part_comp v

/-- The underlying vertex map of a `PartiteEmbedding` is injective. -/
theorem injective (ι : PartiteEmbedding L N) : Function.Injective ι :=
  ι.toEmbedding.injective

@[simp]
theorem map_adj_iff (ι : PartiteEmbedding L N) {u v : V₁} :
    N.graph.Adj (ι u) (ι v) ↔ L.graph.Adj u v :=
  ι.toEmbedding.map_adj_iff

/-- The identity `F`-partite embedding. -/
@[refl]
def id (L : PartiteGraph F V₁) : PartiteEmbedding L L where
  toEmbedding := SimpleGraph.Embedding.refl
  part_comp := fun _ => rfl

@[simp]
theorem id_apply (L : PartiteGraph F V₁) (v : V₁) : id L v = v :=
  rfl

/-- Push forward a `PartiteFCopy F L` along a `PartiteEmbedding L N`. -/
def compFCopy (ι : PartiteEmbedding L N) (f : PartiteFCopy F L) : PartiteFCopy F N where
  toEmbedding := ι.toEmbedding.comp f.toEmbedding
  part_apply := fun x => by simp

@[simp]
theorem compFCopy_apply (ι : PartiteEmbedding L N) (f : PartiteFCopy F L) (x : W) :
    ι.compFCopy f x = ι (f x) :=
  rfl

theorem compFCopy_injective (ι : PartiteEmbedding L N) : Function.Injective ι.compFCopy := by
  intro f₁ f₂ h
  ext x
  exact ι.injective (DFunLike.congr_fun h x)

end Basic

section Comp

variable {W V₁ V₂ V₃ : Type*} {F : SimpleGraph W}
  {L : PartiteGraph F V₁} {M : PartiteGraph F V₂} {N : PartiteGraph F V₃}

/-- Composition of `F`-partite embeddings. -/
def comp (ι₂ : PartiteEmbedding M N) (ι₁ : PartiteEmbedding L M) : PartiteEmbedding L N where
  toEmbedding := ι₂.toEmbedding.comp ι₁.toEmbedding
  part_comp := fun v => by simp

@[simp]
theorem comp_apply (ι₂ : PartiteEmbedding M N) (ι₁ : PartiteEmbedding L M) (v : V₁) :
    ι₂.comp ι₁ v = ι₂ (ι₁ v) :=
  rfl

end Comp

end PartiteEmbedding

/-- A partite `F`-system `(L, ℒ_F)` consists of an `F`-partite graph `L` and a family of
`F`-partite copies of `F` in `L`. -/
structure PartiteFSystem {W V : Type*} (F : SimpleGraph W) (L : PartiteGraph F V) where
  /-- The distinguished collection of `F`-partite copies of `F` in `L`. -/
  copies : Set (PartiteFCopy F L)

namespace PartiteFSystem

variable {W V : Type*} {F : SimpleGraph W} {L : PartiteGraph F V}

/-- A partite `F`-system has clean intersections if any two distinct copies in `sys.copies`
intersect cleanly in `L.graph`. -/
def HasCleanIntersections (sys : PartiteFSystem F L) : Prop :=
  sys.copies.Pairwise fun f₁ f₂ => HasCleanIntersection L.graph (Set.range f₁) (Set.range f₂)

/-- Definitional unfolding of `PartiteFSystem.HasCleanIntersections`. -/
theorem hasCleanIntersections_def (sys : PartiteFSystem F L) :
    sys.HasCleanIntersections =
      sys.copies.Pairwise fun f₁ f₂ => HasCleanIntersection L.graph (Set.range f₁) (Set.range f₂) :=
  rfl

@[simp]
theorem hasCleanIntersections_iff {sys : PartiteFSystem F L} :
    sys.HasCleanIntersections ↔
      sys.copies.Pairwise fun f₁ f₂ => HasCleanIntersection L.graph (Set.range f₁) (Set.range f₂) :=
  Iff.rfl

end PartiteFSystem

/-- A partite `(L, ℒ_F)`-conglomerate `(N, 𝒩_L, 𝒩_F)` over an `F`-partite graph `N`: `copiesF`
is a set of `F`-partite copies of `F` in `N`, and every `ι ∈ copiesL` embeds `(L, sys.copies)` as
an induced `F`-partite subsystem of `(N, copiesF)`. -/
structure PartiteConglomerate {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {L : PartiteGraph F V₁} (sys : PartiteFSystem F L) (N : PartiteGraph F V₂) where
  /-- The family `𝒩_F` of `F`-partite copies of `F` in `N`. -/
  copiesF : Set (PartiteFCopy F N)
  /-- The family `𝒩_L` of `F`-partite embeddings of `L` in `N`. -/
  copiesL : Set (PartiteEmbedding L N)
  /-- Induced subsystem condition: `ι.compFCopy f ∈ copiesF ↔ f ∈ sys.copies`. -/
  isInducedSubsystem :
    ∀ ι ∈ copiesL, ∀ f : PartiteFCopy F L, ι.compFCopy f ∈ copiesF ↔ f ∈ sys.copies

/-- Partite monochromaticity partition arrow `𝒩_L ⟶ (L, ℒ_F)^F_r`: every `r`-coloring of
`cong.copiesF` yields a copy `ι ∈ cong.copiesL` whose pushforward copies `{ι.compFCopy f | f ∈ ℒ_F}`
are monochromatic. -/
def PartiteMonoArrow {W V₁ V₂ : Type*} {F : SimpleGraph W} {L : PartiteGraph F V₁}
    {sys : PartiteFSystem F L} {N : PartiteGraph F V₂}
    (cong : PartiteConglomerate sys N) (r : ℕ) : Prop :=
  ∀ φ : cong.copiesF → Fin r, ∃ (ι : PartiteEmbedding L N) (hι : ι ∈ cong.copiesL),
    ∀ (f₁ : PartiteFCopy F L) (hf₁ : f₁ ∈ sys.copies)
      (f₂ : PartiteFCopy F L) (hf₂ : f₂ ∈ sys.copies),
      φ ⟨ι.compFCopy f₁, (cong.isInducedSubsystem ι hι f₁).mpr hf₁⟩ =
      φ ⟨ι.compFCopy f₂, (cong.isInducedSubsystem ι hι f₂).mpr hf₂⟩

/-- Definitional unfolding of `PartiteMonoArrow`. -/
theorem partiteMonoArrow_def {W V₁ V₂ : Type*} {F : SimpleGraph W} {L : PartiteGraph F V₁}
    {sys : PartiteFSystem F L} {N : PartiteGraph F V₂}
    (cong : PartiteConglomerate sys N) (r : ℕ) :
    PartiteMonoArrow cong r =
      (∀ φ : cong.copiesF → Fin r, ∃ (ι : PartiteEmbedding L N) (hι : ι ∈ cong.copiesL),
        ∀ (f₁ : PartiteFCopy F L) (hf₁ : f₁ ∈ sys.copies)
          (f₂ : PartiteFCopy F L) (hf₂ : f₂ ∈ sys.copies),
          φ ⟨ι.compFCopy f₁, (cong.isInducedSubsystem ι hι f₁).mpr hf₁⟩ =
          φ ⟨ι.compFCopy f₂, (cong.isInducedSubsystem ι hι f₂).mpr hf₂⟩) :=
  rfl

@[simp]
theorem partiteMonoArrow_iff {W V₁ V₂ : Type*} {F : SimpleGraph W} {L : PartiteGraph F V₁}
    {sys : PartiteFSystem F L} {N : PartiteGraph F V₂}
    {cong : PartiteConglomerate sys N} {r : ℕ} :
    PartiteMonoArrow cong r ↔
      ∀ φ : cong.copiesF → Fin r, ∃ (ι : PartiteEmbedding L N) (hι : ι ∈ cong.copiesL),
        ∀ (f₁ : PartiteFCopy F L) (hf₁ : f₁ ∈ sys.copies)
          (f₂ : PartiteFCopy F L) (hf₂ : f₂ ∈ sys.copies),
          φ ⟨ι.compFCopy f₁, (cong.isInducedSubsystem ι hι f₁).mpr hf₁⟩ =
          φ ⟨ι.compFCopy f₂, (cong.isInducedSubsystem ι hι f₂).mpr hf₂⟩ :=
  Iff.rfl

end PartiteStructures

/-! ### 2. The Hales–Jewett Power Construction `HJ_r(L, ℒ_F)` and `clm:HJlines` -/

section HJConstruction

variable {W V₁ ι : Type*} {F : SimpleGraph W}

/-- Vertex type of the Hales–Jewett `ι`-fold partite power of `L`: each vertex class `x : W`
becomes `ι → { v : V₁ // L.part v = x }`. -/
abbrev HJVertex (L : PartiteGraph F V₁) (ι : Type*) : Type _ :=
  Σ x : W, (ι → { v : V₁ // L.part v = x })

private lemma hjVertex_ext {L : PartiteGraph F V₁} {a b : HJVertex L ι}
    (h1 : a.1 = b.1) (h2 : ∀ i, (a.2 i).1 = (b.2 i).1) : a = b := by
  rcases a with ⟨xa, ua⟩
  rcases b with ⟨xb, ub⟩
  dsimp only at h1 h2
  subst h1
  congr 1
  funext i
  exact Subtype.ext (h2 i)

/-- The `F`-partite power graph `N` on `HJVertex L ι`: two vertices `⟨x, u⟩` and `⟨y, v⟩` are
adjacent iff `F.Adj x y` and `(u i).1`, `(v i).1` are adjacent in `L` for every coordinate `i`. -/
def hjPartiteGraph (L : PartiteGraph F V₁) (ι : Type*) : PartiteGraph F (HJVertex L ι) where
  graph :=
    { Adj := fun a b => F.Adj a.1 b.1 ∧ ∀ i, L.graph.Adj (a.2 i).1 (b.2 i).1
      symm := ⟨fun _ _ ⟨hxy, huv⟩ => ⟨hxy.symm, fun i => (huv i).symm⟩⟩
      loopless := ⟨fun _ ⟨hxx, _⟩ => F.irrefl hxx⟩ }
  part := fun a => a.1
  map_adj := fun _ _ h => h.1

@[simp]
theorem hjPartiteGraph_adj (L : PartiteGraph F V₁) (ι : Type*) (a b : HJVertex L ι) :
    (hjPartiteGraph L ι).graph.Adj a b ↔
      F.Adj a.1 b.1 ∧ ∀ i, L.graph.Adj (a.2 i).1 (b.2 i).1 :=
  Iff.rfl

@[simp]
theorem hjPartiteGraph_part (L : PartiteGraph F V₁) (ι : Type*) (a : HJVertex L ι) :
    (hjPartiteGraph L ι).part a = a.1 :=
  rfl

/-- Projection from the Hales–Jewett power graph `hjPartiteGraph L ι` onto the `i`-th coordinate
copy of `L.graph`. -/
def hjProj (L : PartiteGraph F V₁) (i : ι) : (hjPartiteGraph L ι).graph →g L.graph where
  toFun v := (v.2 i).1
  map_rel' h := ((hjPartiteGraph_adj L _ _ _).mp h).2 i

@[simp]
theorem hjProj_apply (L : PartiteGraph F V₁) (i : ι) (v : HJVertex L ι) :
    hjProj L i v = (v.2 i).1 :=
  rfl

/-- Canonical bijection `λ` sending a tuple `Fvec : ι → sys.copies` to its product `F`-partite
copy in `hjPartiteGraph L ι`. -/
def hjCopyMap (L : PartiteGraph F V₁) {sys : PartiteFSystem F L} (Fvec : ι → sys.copies) :
    PartiteFCopy F (hjPartiteGraph L ι) where
  toEmbedding :=
    { toFun := fun x => ⟨x, fun i => ⟨(Fvec i).1 x, (Fvec i).1.part_coe x⟩⟩
      inj' := by
        intro _ _ h
        cases h
        rfl
      map_rel_iff' := by
        intro x y
        rw [Function.Embedding.coeFn_mk, hjPartiteGraph_adj]
        exact ⟨fun h => h.1, fun h => ⟨h, fun i => (Fvec i).1.map_adj_iff.mpr h⟩⟩ }
  part_apply := fun _ => rfl

@[simp]
theorem hjCopyMap_apply (L : PartiteGraph F V₁) {sys : PartiteFSystem F L}
    (Fvec : ι → sys.copies) (x : W) :
    hjCopyMap L Fvec x = ⟨x, fun i => ⟨(Fvec i).1 x, (Fvec i).1.part_coe x⟩⟩ :=
  rfl

@[simp]
theorem hjProj_hjCopyMap (L : PartiteGraph F V₁) {sys : PartiteFSystem F L}
    (Fvec : ι → sys.copies) (i : ι) (x : W) :
    hjProj L i (hjCopyMap L Fvec x) = (Fvec i).1 x :=
  rfl

/-- The canonical bijection `hjCopyMap` is injective on `ι → sys.copies`. -/
theorem hjCopyMap_injective (L : PartiteGraph F V₁) {sys : PartiteFSystem F L} :
    Function.Injective (hjCopyMap L (ι := ι) (sys := sys)) := by
  intro F₁ F₂ h
  funext i
  apply Subtype.ext
  ext x
  exact congrArg (hjProj L i) (DFunLike.congr_fun h x)

/-- The `F`-partite embedding `L ↪g hjPartiteGraph L ι` associated to a combinatorial line
`l : Combinatorics.Line sys.copies ι`. -/
def hjLineEmb (L : PartiteGraph F V₁) {sys : PartiteFSystem F L}
    (l : Combinatorics.Line sys.copies ι) : PartiteEmbedding L (hjPartiteGraph L ι) where
  toEmbedding :=
    { toFun := fun v =>
        ⟨L.part v, fun i =>
          (l.idxFun i).elim ⟨v, rfl⟩ fun f => ⟨f.1 (L.part v), f.1.part_coe (L.part v)⟩⟩
      inj' := by
        obtain ⟨i₀, hi₀⟩ := l.proper
        intro u v huv
        have hproj := congrArg (hjProj L i₀) huv
        simpa [hjProj_apply, hi₀] using hproj
      map_rel_iff' := by
        intro u v
        obtain ⟨i₀, hi₀⟩ := l.proper
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hproj := (hjProj L i₀).map_adj h
          simpa [hjProj_apply, hi₀] using hproj
        · rw [hjPartiteGraph_adj]
          refine ⟨L.map_adj h, fun i => ?_⟩
          cases hli : l.idxFun i with
          | none => simpa [hli] using h
          | some f => simpa [hli] using f.1.map_adj_iff.mpr (L.map_adj h) }
  part_comp := fun _ => rfl

@[simp]
theorem hjLineEmb_apply (L : PartiteGraph F V₁) {sys : PartiteFSystem F L}
    (l : Combinatorics.Line sys.copies ι) (v : V₁) :
    hjLineEmb L l v =
      ⟨L.part v, fun i =>
        (l.idxFun i).elim ⟨v, rfl⟩ fun f => ⟨f.1 (L.part v), f.1.part_coe (L.part v)⟩⟩ :=
  rfl

theorem hjProj_hjLineEmb_of_none (L : PartiteGraph F V₁) {sys : PartiteFSystem F L}
    {l : Combinatorics.Line sys.copies ι} {i : ι} (hi : l.idxFun i = none) (v : V₁) :
    hjProj L i (hjLineEmb L l v) = v := by
  simp [hi]

/-- Pushing `f ∈ sys.copies` forward along `hjLineEmb L l` yields `hjCopyMap L (l ⟨f, hf⟩)`. -/
theorem hjLineEmb_compFCopy_eq (L : PartiteGraph F V₁) {sys : PartiteFSystem F L}
    (l : Combinatorics.Line sys.copies ι) {f : PartiteFCopy F L} (hf : f ∈ sys.copies) :
    (hjLineEmb L l).compFCopy f = hjCopyMap L (l ⟨f, hf⟩) := by
  apply PartiteFCopy.ext
  intro x
  refine hjVertex_ext ?_ fun i => ?_
  · simp
  · simp only [PartiteEmbedding.compFCopy_apply, hjLineEmb_apply, hjCopyMap_apply,
      Combinatorics.Line.coe_apply]
    cases hli : l.idxFun i with
    | none => simp
    | some g => simp

/-- Structural properties of the combinatorial-line embedding `hjLineEmb L l` (`clm:HJlines`):
(1) `hjLineEmb L l` is distance preserving in `hjPartiteGraph L ι`;
(2) every copy `hjCopyMap L F₀` intersects the image of `hjLineEmb L l` inside the pushforward
    of some copy `F' ∈ sys.copies`;
(3) `(hjLineEmb L l).compFCopy f` belongs to `Set.range (hjCopyMap L)` iff `f ∈ sys.copies`. -/
theorem hjLineEmb_clm (L : PartiteGraph F V₁) {sys : PartiteFSystem F L}
    (l : Combinatorics.Line sys.copies ι) :
    IsDistancePreserving (hjLineEmb L l).toEmbedding ∧
    (∀ F₀ : ι → sys.copies, ∃ F' ∈ sys.copies,
      Set.range (hjLineEmb L l) ∩ Set.range (hjCopyMap L F₀) ⊆
        Set.range ((hjLineEmb L l).compFCopy F')) ∧
    (∀ f : PartiteFCopy F L,
      (hjLineEmb L l).compFCopy f ∈ Set.range (hjCopyMap L (ι := ι) (sys := sys)) ↔
        f ∈ sys.copies) := by
  obtain ⟨i₀, hi₀⟩ := l.proper
  have hpart2 : ∀ F₀ : ι → sys.copies, ∃ F' ∈ sys.copies,
      Set.range (hjLineEmb L l) ∩ Set.range (hjCopyMap L F₀) ⊆
        Set.range ((hjLineEmb L l).compFCopy F') := by
    intro F₀
    refine ⟨(F₀ i₀).1, (F₀ i₀).2, ?_⟩
    rintro w ⟨⟨v, rfl⟩, ⟨x, hwx⟩⟩
    have hv_eq : v = (F₀ i₀).1 x := by
      have hproj := congrArg (hjProj L i₀) hwx
      simpa [hi₀] using hproj.symm
    exact ⟨x, by simp [hv_eq]⟩
  refine ⟨?_, hpart2, ?_⟩
  · rw [isDistancePreserving_iff]
    intro x y
    refine le_antisymm ((hjLineEmb L l).toEmbedding.toHom.edist_le x y) ?_
    have hproj := (hjProj L i₀).edist_le (hjLineEmb L l x) (hjLineEmb L l y)
    simpa [hi₀] using hproj
  · intro f
    refine ⟨?_, fun hf => ⟨l ⟨f, hf⟩, (hjLineEmb_compFCopy_eq L l hf).symm⟩⟩
    rintro ⟨F₀, hF₀⟩
    obtain ⟨F', hF', hsub⟩ := hpart2 F₀
    have hrange : Set.range ((hjLineEmb L l).compFCopy f) ⊆
        Set.range ((hjLineEmb L l).compFCopy F') := by
      rintro w ⟨x, rfl⟩
      refine hsub ⟨⟨f x, rfl⟩, ?_⟩
      rw [← hF₀]
      exact ⟨x, rfl⟩
    have heq := PartiteFCopy.ext_of_range_subset hrange
    have hf_eq : f = F' := (hjLineEmb L l).compFCopy_injective heq
    exact hf_eq ▸ hF'

end HJConstruction

/-! ### 3. Properties of `HJ_r(L, ℒ_F)` (`lem:HJconstr`) -/

section HJProperties

universe u v

private lemma isNInduced_comp_of_iso {W V₁ V₂ : Type*} {F : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {f : F ↪g G₁} {m : ℕ} (hf : IsNInduced f m) :
    IsNInduced (e.toEmbedding.comp f) m := by
  rw [isNInduced_iff_walk] at hf ⊢
  intro x y p ⟨v, hv, hvn⟩ hlen
  let q : G₁.Walk (f x) (f y) := (p.map e.symm.toHom).copy (by simp) (by simp)
  have hmem : e.symm v ∈ q.support := by
    rw [Walk.support_copy]
    exact Walk.support_map _ _ ▸ List.mem_map_of_mem hv
  have hnot : e.symm v ∉ Set.range f := by
    rintro ⟨z, hz⟩
    apply hvn ⟨z, ?_⟩
    calc (e.toEmbedding.comp f) z = e (f z) := rfl
      _ = e (e.symm v) := by rw [hz]
      _ = v := e.apply_symm_apply v
  have hqlen : q.length = p.length := by
    simp only [q, Walk.length_copy, Walk.length_map]
  have hlt := hf q ⟨e.symm v, hmem, hnot⟩ (hqlen.symm ▸ hlen)
  exact hqlen ▸ hlt

private lemma exists_hj_conglomerate_subsingleton {W : Type u} {V₁ : Type v}
    [Finite V₁] {F : SimpleGraph W} {L : PartiteGraph F V₁}
    (sys : PartiteFSystem F L) (hsub : Subsingleton sys.copies) (r : ℕ) :
    ∃ (V₂ : Type (max u v)) (_ : Fintype V₂) (N : PartiteGraph F V₂)
      (cong : PartiteConglomerate sys N),
      cong.copiesL.Nonempty ∧
      PartiteMonoArrow cong r ∧
      (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
      N.graph.cliqueNum = L.graph.cliqueNum ∧
      N.graph.eoddGirth = L.graph.eoddGirth ∧
      (∀ m : ℕ, (∀ f ∈ sys.copies, IsNInduced f.toEmbedding m) →
        (∀ f ∈ cong.copiesF, IsNInduced f.toEmbedding m)) ∧
      (sys.HasCleanIntersections →
        cong.copiesF.Pairwise fun f₁ f₂ =>
          HasCleanIntersection N.graph (Set.range f₁) (Set.range f₂)) ∧
      (sys.HasCleanIntersections →
        ∀ ι ∈ cong.copiesL, ∀ f₀ ∈ cong.copiesF,
          (¬ ∃ f ∈ sys.copies, ι.compFCopy f = f₀) →
          HasCleanIntersection N.graph (Set.range ι) (Set.range f₀)) := by
  classical
  have : Fintype V₁ := Fintype.ofFinite V₁
  let V₂ : Type (max u v) := ULift.{u, v} V₁
  have hV₂fin : Fintype V₂ := Fintype.ofEquiv V₁ Equiv.ulift.symm
  let N : PartiteGraph F V₂ :=
    { graph := L.graph.comap ULift.down
      part := fun v => L.part v.down
      map_adj := fun _ _ h => L.map_adj h }
  let e : L.graph ≃g N.graph := (SimpleGraph.Iso.comap Equiv.ulift L.graph).symm
  let ι₀ : PartiteEmbedding L N :=
    { toEmbedding := e.toEmbedding
      part_comp := fun _ => rfl }
  let cong : PartiteConglomerate sys N :=
    { copiesF := ι₀.compFCopy '' sys.copies
      copiesL := {ι₀}
      isInducedSubsystem := by
        intro ι hι f
        rw [Set.mem_singleton_iff] at hι
        subst hι
        exact ι₀.compFCopy_injective.mem_set_image }
  refine ⟨V₂, hV₂fin, N, cong, ⟨ι₀, Set.mem_singleton ι₀⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    refine ⟨ι₀, Set.mem_singleton ι₀, fun f₁ hf₁ f₂ hf₂ => ?_⟩
    have heq : (⟨f₁, hf₁⟩ : sys.copies) = ⟨f₂, hf₂⟩ := hsub.elim _ _
    cases heq
    rfl
  · intro ι hι
    rw [Set.mem_singleton_iff] at hι
    subst hι
    rw [isDistancePreserving_iff]
    intro x y
    exact e.edist_eq x y
  · exact cliqueNum_eq_of_copy_of_hom ι₀.toEmbedding.toCopy e.symm.toHom
  · exact eoddGirth_eq_of_copy_of_hom ι₀.toEmbedding.toCopy e.symm.toHom
  · rintro m hm f ⟨g, hg, rfl⟩
    exact isNInduced_comp_of_iso e (hm g hg)
  · rintro _ f₁ ⟨g₁, hg₁, rfl⟩ f₂ ⟨g₂, hg₂, rfl⟩ hne
    have heq : (⟨g₁, hg₁⟩ : sys.copies) = ⟨g₂, hg₂⟩ := hsub.elim _ _
    exact (hne (congrArg (ι₀.compFCopy ∘ Subtype.val) heq)).elim
  · rintro _ ι hι f₀ ⟨g, hg, rfl⟩ hnot
    rw [Set.mem_singleton_iff] at hι
    subst hι
    exact (hnot ⟨g, hg, rfl⟩).elim

private lemma hj_nInduced {W V₁ ι : Type*} {F : SimpleGraph W} {L : PartiteGraph F V₁}
    {sys : PartiteFSystem F L} {m : ℕ}
    (hm : ∀ f ∈ sys.copies, IsNInduced f.toEmbedding m)
    (Fvec : ι → sys.copies) :
    IsNInduced (hjCopyMap L Fvec).toEmbedding m := by
  rw [isNInduced_iff_walk]
  intro x y p ⟨v, hv, hvn⟩ hlen
  have hex : ∃ i : ι, (v.2 i).1 ∉ Set.range (Fvec i).1 := by
    by_contra hnone
    push Not at hnone
    apply hvn
    refine ⟨v.1, hjVertex_ext rfl fun i => ?_⟩
    obtain ⟨z, hz⟩ := hnone i
    have hzx : z = v.1 := by
      rw [← (Fvec i).1.part_coe z, hz, (v.2 i).2]
    exact hz ▸ hzx ▸ rfl
  obtain ⟨i, hi⟩ := hex
  let q := p.map (hjProj L i)
  have hmem : (v.2 i).1 ∈ q.support := by
    simpa [q] using Walk.support_map (hjProj L i) p ▸ List.mem_map_of_mem hv
  have hqlen : q.length = p.length := p.length_map (hjProj L i)
  have hF := (isNInduced_iff_walk (Fvec i).1.toEmbedding m).mp (hm (Fvec i).1 (Fvec i).2)
  have hlt := hF q ⟨(v.2 i).1, hmem, hi⟩ (hqlen.symm ▸ hlen)
  exact hqlen ▸ hlt

private lemma hj_cleanF {W V₁ ι : Type*} {F : SimpleGraph W} {L : PartiteGraph F V₁}
    {sys : PartiteFSystem F L} (hclean : sys.HasCleanIntersections) :
    (Set.range (hjCopyMap L (ι := ι) (sys := sys))).Pairwise fun f₁ f₂ =>
      HasCleanIntersection (hjPartiteGraph L ι).graph (Set.range f₁) (Set.range f₂) := by
  rintro f₁ ⟨F₁, rfl⟩ f₂ ⟨F₂, rfl⟩ hne
  have hFne : F₁ ≠ F₂ := fun h => hne (congrArg (hjCopyMap L) h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hFne
  have hFi_ne : (F₁ i).1 ≠ (F₂ i).1 := fun h => hi (Subtype.ext h)
  have hclean_i := hclean (F₁ i).2 (F₂ i).2 hFi_ne
  let S := Set.range (hjCopyMap L F₁) ∩ Set.range (hjCopyMap L F₂)
  have hS_char : ∀ w ∈ S, ∃ z : W,
      hjCopyMap L F₁ z = hjCopyMap L F₂ z ∧ hjCopyMap L F₁ z = w ∧
      (F₁ i).1 z ∈ Set.range (F₁ i).1 ∩ Set.range (F₂ i).1 := by
    rintro w ⟨⟨z₁, rfl⟩, ⟨z₂, hw₂⟩⟩
    have hz : z₁ = z₂ := by
      have := congrArg (hjPartiteGraph L ι).part hw₂
      simpa using this.symm
    rcases hz with rfl
    refine ⟨z₁, hw₂.symm, rfl, ⟨z₁, rfl⟩, ⟨z₁, ?_⟩⟩
    simpa using congrArg (hjProj L i) hw₂
  rcases hclean_i with hs | ⟨a, b, hab, heq⟩
  · refine Or.inl fun w₁ hw₁ w₂ hw₂ => ?_
    obtain ⟨z₁, _, hw1, hz₁⟩ := hS_char w₁ hw₁
    obtain ⟨z₂, _, hw2, hz₂⟩ := hS_char w₂ hw₂
    have hfz : z₁ = z₂ := (F₁ i).1.injective (hs hz₁ hz₂)
    rw [← hw1, ← hw2, hfz]
  · let x := L.part a
    let y := L.part b
    have ha : a ∈ Set.range (F₁ i).1 ∩ Set.range (F₂ i).1 := by rw [heq]; simp
    have hb : b ∈ Set.range (F₁ i).1 ∩ Set.range (F₂ i).1 := by rw [heq]; simp
    have hax : (F₁ i).1 x = a := by
      obtain ⟨z, hz⟩ := ha.1
      have hzx : z = x := by simp [x, ← hz]
      exact hzx ▸ hz
    have hby : (F₁ i).1 y = b := by
      obtain ⟨z, hz⟩ := hb.1
      have hzy : z = y := by simp [y, ← hz]
      exact hzy ▸ hz
    have hS_sub : ∀ w ∈ S, w = hjCopyMap L F₁ x ∨ w = hjCopyMap L F₁ y := by
      intro w hw
      obtain ⟨z, _, hwz, hmem⟩ := hS_char w hw
      have hmem' : (F₁ i).1 z ∈ ({a, b} : Set V₁) := heq ▸ hmem
      rcases hmem' with hz | hz
      · left
        exact hwz.symm.trans (congrArg (hjCopyMap L F₁) ((F₁ i).1.injective (hz.trans hax.symm)))
      · right
        exact hwz.symm.trans (congrArg (hjCopyMap L F₁) ((F₁ i).1.injective (hz.trans hby.symm)))
    by_cases hx : hjCopyMap L F₁ x = hjCopyMap L F₂ x
    · by_cases hy : hjCopyMap L F₁ y = hjCopyMap L F₂ y
      · refine Or.inr ⟨hjCopyMap L F₁ x, hjCopyMap L F₁ y, ?_, ?_⟩
        · rw [(hjCopyMap L F₁).map_adj_iff, ← (F₁ i).1.map_adj_iff, hax, hby]
          exact hab
        · refine Set.Subset.antisymm hS_sub ?_
          rintro w (rfl | rfl)
          · exact ⟨⟨x, rfl⟩, ⟨x, hx.symm⟩⟩
          · exact ⟨⟨y, rfl⟩, ⟨y, hy.symm⟩⟩
      · refine Or.inl fun w₁ hw₁ w₂ hw₂ => ?_
        have hnoty : ∀ w ∈ S, w = hjCopyMap L F₁ x := fun w hw => by
          rcases hS_sub w hw with hwx | hwy
          · exact hwx
          · rw [hwy] at hw
            obtain ⟨z, hz, hzw, _⟩ := hS_char (hjCopyMap L F₁ y) hw
            have hzy : z = y := (hjCopyMap L F₁).injective hzw
            exact (hy (hzy ▸ hz)).elim
        rw [hnoty w₁ hw₁, hnoty w₂ hw₂]
    · refine Or.inl fun w₁ hw₁ w₂ hw₂ => ?_
      have hnotx : ∀ w ∈ S, w = hjCopyMap L F₁ y := fun w hw => by
        rcases hS_sub w hw with hwx | hwy
        · rw [hwx] at hw
          obtain ⟨z, hz, hzw, _⟩ := hS_char (hjCopyMap L F₁ x) hw
          have hzx : z = x := (hjCopyMap L F₁).injective hzw
          exact (hx (hzx ▸ hz)).elim
        · exact hwy
      rw [hnotx w₁ hw₁, hnotx w₂ hw₂]

private lemma hj_cleanLF {W V₁ ι : Type*} {F : SimpleGraph W} {L : PartiteGraph F V₁}
    {sys : PartiteFSystem F L} (hclean : sys.HasCleanIntersections)
    (l : Combinatorics.Line sys.copies ι) (F₀ : ι → sys.copies)
    (hnot : ¬ ∃ f ∈ sys.copies, (hjLineEmb L l).compFCopy f = hjCopyMap L F₀) :
    HasCleanIntersection (hjPartiteGraph L ι).graph
      (Set.range (hjLineEmb L l)) (Set.range (hjCopyMap L F₀)) := by
  obtain ⟨_, hclm2, hclm3⟩ := hjLineEmb_clm L l
  obtain ⟨F', hF', hsub⟩ := hclm2 F₀
  let fη := (hjLineEmb L l).compFCopy F'
  have hfη_mem : fη ∈ Set.range (hjCopyMap L (ι := ι) (sys := sys)) := (hclm3 F').mpr hF'
  have hfη_ne : fη ≠ hjCopyMap L F₀ := fun h => hnot ⟨F', hF', h⟩
  have hpair := hj_cleanF (L := L) (ι := ι) hclean hfη_mem ⟨F₀, rfl⟩ hfη_ne
  have hmono := hpair.mono_left hsub
  rw [hasCleanIntersection_iff, Set.inter_assoc, Set.inter_self] at hmono
  exact hasCleanIntersection_iff.mpr hmono

/-- The Hales–Jewett construction (`lem:HJconstr`): for every finite partite `F`-system
`(L, sys)` and `r : ℕ`, there exists a finite partite `(L, sys)`-conglomerate `(N, cong)` with
`cong.copiesL.Nonempty` satisfying:
(a) `PartiteMonoArrow cong r`;
(b) every `ι ∈ cong.copiesL` is distance preserving;
(c) `N.graph.cliqueNum = L.graph.cliqueNum`;
(d) `N.graph.eoddGirth = L.graph.eoddGirth`;
(e) `m`-inducedness of all copies in `sys.copies` passes to all copies in `cong.copiesF`;
(f) if `sys` has clean intersections, so does `cong.copiesF`;
(g) if `sys` has clean intersections, then every `ι ∈ cong.copiesL` and `f₀ ∈ cong.copiesF`
    not in `ι`'s subsystem intersect cleanly. -/
theorem exists_hj_conglomerate {W : Type u} {V₁ : Type v} [Finite W] [Finite V₁]
    {F : SimpleGraph W} {L : PartiteGraph F V₁} (sys : PartiteFSystem F L) (r : ℕ) :
    ∃ (V₂ : Type (max u v)) (_ : Fintype V₂) (N : PartiteGraph F V₂)
      (cong : PartiteConglomerate sys N),
      cong.copiesL.Nonempty ∧
      PartiteMonoArrow cong r ∧
      (∀ ι ∈ cong.copiesL, IsDistancePreserving ι.toEmbedding) ∧
      N.graph.cliqueNum = L.graph.cliqueNum ∧
      N.graph.eoddGirth = L.graph.eoddGirth ∧
      (∀ m : ℕ, (∀ f ∈ sys.copies, IsNInduced f.toEmbedding m) →
        (∀ f ∈ cong.copiesF, IsNInduced f.toEmbedding m)) ∧
      (sys.HasCleanIntersections →
        cong.copiesF.Pairwise fun f₁ f₂ =>
          HasCleanIntersection N.graph (Set.range f₁) (Set.range f₂)) ∧
      (sys.HasCleanIntersections →
        ∀ ι ∈ cong.copiesL, ∀ f₀ ∈ cong.copiesF,
          (¬ ∃ f ∈ sys.copies, ι.compFCopy f = f₀) →
          HasCleanIntersection N.graph (Set.range ι) (Set.range f₀)) := by
  classical
  by_cases hsub : Subsingleton sys.copies
  · exact exists_hj_conglomerate_subsingleton sys hsub r
  · have hnontriv : Nontrivial sys.copies := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨f₀, _⟩ := hnontriv.exists_pair_ne
    obtain ⟨ι, hι_fin, hHJ⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension.{max u v, 0} sys.copies (Fin (max r 1))
    have hι_ne : Nonempty ι := by
      obtain ⟨l, _, _⟩ := hHJ (fun _ => ⟨0, by omega⟩)
      exact ⟨l.proper.choose⟩
    have : Fintype W := Fintype.ofFinite W
    have : Fintype V₁ := Fintype.ofFinite V₁
    let V₂ : Type (max u v) := HJVertex L ι
    have hV₂fin : Fintype V₂ := inferInstance
    let N : PartiteGraph F V₂ := hjPartiteGraph L ι
    let cong : PartiteConglomerate sys N :=
      { copiesF := Set.range (hjCopyMap L (ι := ι) (sys := sys))
        copiesL := Set.range (hjLineEmb L (ι := ι) (sys := sys))
        isInducedSubsystem := by
          rintro _ ⟨l, rfl⟩ f
          exact (hjLineEmb_clm L l).2.2 f }
    let l₀ : Combinatorics.Line sys.copies ι := Combinatorics.Line.diagonal sys.copies ι
    let ι₀ : PartiteEmbedding L N := hjLineEmb L l₀
    have hι₀_mem : ι₀ ∈ cong.copiesL := ⟨l₀, rfl⟩
    let i₀ : ι := Classical.arbitrary ι
    refine ⟨V₂, hV₂fin, N, cong, ⟨ι₀, hι₀_mem⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro φ
      by_cases hr : r = 0
      · subst hr
        exact (φ ⟨hjCopyMap L (fun _ => f₀), Set.mem_range_self _⟩).elim0
      · let C : (ι → sys.copies) → Fin (max r 1) :=
          fun Fvec => Fin.castLE (le_max_left r 1) (φ ⟨hjCopyMap L Fvec, Set.mem_range_self _⟩)
        obtain ⟨l, c, hc⟩ := hHJ C
        refine ⟨hjLineEmb L l, ⟨l, rfl⟩, fun f₁ hf₁ f₂ hf₂ => ?_⟩
        apply Fin.castLE_injective (le_max_left r 1)
        have h1 : φ ⟨(hjLineEmb L l).compFCopy f₁,
            (cong.isInducedSubsystem _ ⟨l, rfl⟩ f₁).mpr hf₁⟩ =
            φ ⟨hjCopyMap L (l ⟨f₁, hf₁⟩), Set.mem_range_self _⟩ :=
          congrArg φ (Subtype.ext (hjLineEmb_compFCopy_eq L l hf₁))
        have h2 : φ ⟨(hjLineEmb L l).compFCopy f₂,
            (cong.isInducedSubsystem _ ⟨l, rfl⟩ f₂).mpr hf₂⟩ =
            φ ⟨hjCopyMap L (l ⟨f₂, hf₂⟩), Set.mem_range_self _⟩ :=
          congrArg φ (Subtype.ext (hjLineEmb_compFCopy_eq L l hf₂))
        change Fin.castLE (le_max_left r 1) _ = Fin.castLE (le_max_left r 1) _
        rw [h1, h2]
        exact (hc ⟨f₁, hf₁⟩).trans (hc ⟨f₂, hf₂⟩).symm
    · rintro _ ⟨l, rfl⟩
      exact (hjLineEmb_clm L l).1
    · exact cliqueNum_eq_of_copy_of_hom ι₀.toEmbedding.toCopy (hjProj L i₀)
    · exact eoddGirth_eq_of_copy_of_hom ι₀.toEmbedding.toCopy (hjProj L i₀)
    · rintro m hm _ ⟨Fvec, rfl⟩
      exact hj_nInduced hm Fvec
    · exact hj_cleanF
    · rintro hclean _ ⟨l, rfl⟩ _ ⟨F₀, rfl⟩ hnot
      exact hj_cleanLF hclean l F₀ hnot

end HJProperties

end Papers.arxiv_2606_16955
