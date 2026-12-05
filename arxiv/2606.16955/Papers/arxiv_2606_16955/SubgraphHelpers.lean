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
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Subgraph Copies, Distances, and Walk Excursions

Shared subgraph infrastructure for Section 3 of `arXiv:2606.16955`:

* `copySubgraph`, `IsIndCopyIn`, `copySet`: ordered graph copies realized as subgraphs of
  `(⊤ : SimpleGraph V)` and bridged to `OrderedIndCopy`.
* `hasCleanIntersection_coe_iff`, `hasCleanIntersection_of_inter_subset`,
  `hasCleanIntersection_spanningCoe_of_conform`: clean-intersection transfer helpers.
* `subgraphEdistSet`: extended graph distance between vertex subsets of a subgraph.
* `walkPullSubgraph`, `findLastMem`, `findFirstMem`, `extractExcursion`,
  `excursion_darts_in_right_of_sup`: walk pulling and boundary excursion extraction.
-/

@[expose] public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Subgraph Copies, Induced Copies, and Distances -/

section SubgraphCopies

variable {W V : Type*}

section CopyDef

variable [Preorder W] [Preorder V]

/-- The subgraph of `(⊤ : SimpleGraph V)` corresponding to an order embedding `φ : W ↪o V`
equipped with the edges of `F`. -/
def copySubgraph (F : SimpleGraph W) (φ : W ↪o V) : Subgraph (⊤ : SimpleGraph V) where
  verts := Set.range φ
  Adj u v := ∃ a b : W, φ a = u ∧ φ b = v ∧ F.Adj a b
  adj_sub := by
    rintro u v ⟨a, b, rfl, rfl, hab⟩ h
    exact F.ne_of_adj hab (φ.injective h)
  edge_vert := by
    rintro u v ⟨a, _, rfl, _, _⟩
    exact Set.mem_range_self a
  symm := ⟨fun _ _ ⟨a, b, ha, hb, hab⟩ => ⟨b, a, hb, ha, hab.symm⟩⟩

@[simp]
theorem copySubgraph_verts (F : SimpleGraph W) (φ : W ↪o V) :
    (copySubgraph F φ).verts = Set.range φ := rfl

theorem copySubgraph_adj (F : SimpleGraph W) (φ : W ↪o V) (u v : V) :
    (copySubgraph F φ).Adj u v ↔ ∃ a b : W, φ a = u ∧ φ b = v ∧ F.Adj a b := Iff.rfl

@[simp]
theorem copySubgraph_adj_apply (F : SimpleGraph W) (φ : W ↪o V) (a b : W) :
    (copySubgraph F φ).Adj (φ a) (φ b) ↔ F.Adj a b :=
  ⟨fun ⟨_, _, ha, hb, hab⟩ => φ.injective ha ▸ φ.injective hb ▸ hab,
   fun hab => ⟨a, b, rfl, rfl, hab⟩⟩

/-- Graph isomorphism between `F` and `(copySubgraph F φ).coe`. -/
noncomputable def isoCopySubgraphCoe (F : SimpleGraph W) (φ : W ↪o V) :
    F ≃g (copySubgraph F φ).coe where
  toFun a := ⟨φ a, Set.mem_range_self a⟩
  invFun v := Classical.choose v.2
  left_inv a := φ.injective (Classical.choose_spec (Set.mem_range_self a))
  right_inv v := Subtype.ext (Classical.choose_spec v.2)
  map_rel_iff' := by
    intro a b
    exact copySubgraph_adj_apply F φ a b

theorem isoCopySubgraphCoe_apply (F : SimpleGraph W) (φ : W ↪o V) (a : W) :
    (isoCopySubgraphCoe F φ a : V) = φ a := rfl

instance finite_copySubgraph_verts [Finite W] (F : SimpleGraph W) (φ : W ↪o V) :
    Finite (copySubgraph F φ).verts :=
  Set.Finite.to_subtype (Set.finite_range φ)

theorem copySubgraph_cliqueNum [Finite W] (F : SimpleGraph W) (φ : W ↪o V) :
    (copySubgraph F φ).coe.cliqueNum = F.cliqueNum :=
  cliqueNum_eq_of_copy_of_hom (isoCopySubgraphCoe F φ).toCopy
    (isoCopySubgraphCoe F φ).symm.toHom

theorem copySubgraph_eoddGirth (F : SimpleGraph W) (φ : W ↪o V) :
    (copySubgraph F φ).coe.eoddGirth = F.eoddGirth :=
  (isoCopySubgraphCoe F φ).symm.eoddGirth_eq

/-- Predicate stating that `φ : W ↪o V` is an ordered induced copy of `F` in `B`. -/
structure IsIndCopyIn (B : Subgraph (⊤ : SimpleGraph V)) (F : SimpleGraph W)
    (φ : W ↪o V) : Prop where
  /-- Every vertex in the image of `φ` belongs to `B.verts`. -/
  mem_verts : ∀ w : W, φ w ∈ B.verts
  /-- `φ` preserves and reflects adjacency in `B`. -/
  map_adj_iff : ∀ u v : W, B.Adj (φ u) (φ v) ↔ F.Adj u v

theorem IsIndCopyIn.range_subset {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {φ : W ↪o V} (h : IsIndCopyIn B F φ) : Set.range φ ⊆ B.verts := by
  rintro _ ⟨w, rfl⟩
  exact h.mem_verts w

theorem IsIndCopyIn.copySubgraph_le {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {φ : W ↪o V} (h : IsIndCopyIn B F φ) : copySubgraph F φ ≤ B := by
  refine ⟨h.range_subset, ?_⟩
  rintro u v ⟨a, b, rfl, rfl, hab⟩
  exact (h.map_adj_iff a b).mpr hab

theorem isIndCopyIn_copySubgraph (F : SimpleGraph W) (φ : W ↪o V) :
    IsIndCopyIn (copySubgraph F φ) F φ where
  mem_verts a := Set.mem_range_self a
  map_adj_iff a b := copySubgraph_adj_apply F φ a b

/-- Package `IsIndCopyIn B F φ` as an `OrderedIndCopy F B.coe`. -/
def IsIndCopyIn.toOrderedIndCopy {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {φ : W ↪o V} (h : IsIndCopyIn B F φ) : OrderedIndCopy F B.coe where
  toGraphEmbedding :=
    { toFun := fun w => ⟨φ w, h.mem_verts w⟩
      inj' := fun _ _ hab => φ.injective (congrArg Subtype.val hab)
      map_rel_iff' := fun {u v} => h.map_adj_iff u v }
  strictMono' := fun _ _ hab => φ.lt_iff_lt.mpr hab

@[simp]
theorem IsIndCopyIn.toOrderedIndCopy_apply {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {φ : W ↪o V} (h : IsIndCopyIn B F φ) (w : W) :
    (h.toOrderedIndCopy w : V) = φ w := rfl

end CopyDef

section LinearCopyDef

variable [LinearOrder W] [Preorder V]

/-- Extract the underlying `W ↪o V` order embedding from an `OrderedIndCopy F B.coe`. -/
def OrderedIndCopy.valOrderEmbedding {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    (f : OrderedIndCopy F B.coe) : W ↪o V where
  toFun := fun w => (f w : V)
  inj' := fun _ _ hab => f.injective (Subtype.ext hab)
  map_rel_iff' := fun {_ _} => f.strictMono.le_iff_le

@[simp]
theorem OrderedIndCopy.valOrderEmbedding_apply {B : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} (f : OrderedIndCopy F B.coe) (w : W) :
    f.valOrderEmbedding w = (f w : V) := rfl

theorem OrderedIndCopy.valOrderEmbedding_injective {B : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} :
    Function.Injective
      (OrderedIndCopy.valOrderEmbedding (W := W) (V := V) (F := F) (B := B)) :=
  fun _ _ h => OrderedIndCopy.ext fun w => Subtype.ext (congrArg (fun g => g w) h)

theorem OrderedIndCopy.valOrderEmbedding_isIndCopyIn {B : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} (f : OrderedIndCopy F B.coe) :
    IsIndCopyIn B F f.valOrderEmbedding where
  mem_verts w := (f w).2
  map_adj_iff _ _ := f.map_adj_iff

@[simp]
theorem IsIndCopyIn.valOrderEmbedding_toOrderedIndCopy {B : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} {φ : W ↪o V} (h : IsIndCopyIn B F φ) :
    h.toOrderedIndCopy.valOrderEmbedding = φ := rfl

@[simp]
theorem OrderedIndCopy.range_valOrderEmbedding {B : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} (f : OrderedIndCopy F B.coe) :
    Set.range f.valOrderEmbedding = Subtype.val '' Set.range f := by
  ext v
  exact ⟨fun ⟨a, ha⟩ => ⟨f a, Set.mem_range_self a, ha⟩,
    fun ⟨_, ⟨a, rfl⟩, ha⟩ => ⟨a, ha⟩⟩

/-- Lift a set of `W ↪o V` embeddings into `Set (OrderedIndCopy F B.coe)`. -/
def copySet (B : Subgraph (⊤ : SimpleGraph V)) (F : SimpleGraph W) (ℬ : Set (W ↪o V)) :
    Set (OrderedIndCopy F B.coe) :=
  { f | f.valOrderEmbedding ∈ ℬ }

@[simp]
theorem mem_copySet_iff {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {ℬ : Set (W ↪o V)} {f : OrderedIndCopy F B.coe} :
    f ∈ copySet B F ℬ ↔ f.valOrderEmbedding ∈ ℬ := Iff.rfl

theorem copySet_union (B : Subgraph (⊤ : SimpleGraph V)) (F : SimpleGraph W)
    (ℬ₁ ℬ₂ : Set (W ↪o V)) :
    copySet B F (ℬ₁ ∪ ℬ₂) = copySet B F ℬ₁ ∪ copySet B F ℬ₂ := rfl

theorem copySet_insert (B : Subgraph (⊤ : SimpleGraph V)) (F : SimpleGraph W)
    (φ : W ↪o V) (ℬ : Set (W ↪o V)) :
    copySet B F (insert φ ℬ) = { f | f.valOrderEmbedding = φ ∨ f ∈ copySet B F ℬ } := rfl

theorem IsIndCopyIn.toOrderedIndCopy_mem_copySet {B : Subgraph (⊤ : SimpleGraph V)}
    {F : SimpleGraph W} {ℬ : Set (W ↪o V)} {φ : W ↪o V}
    (h : IsIndCopyIn B F φ) (hφ : φ ∈ ℬ) :
    h.toOrderedIndCopy ∈ copySet B F ℬ := hφ

theorem copySet_singleton_copySubgraph (F : SimpleGraph W) (φ : W ↪o V) :
    copySet (copySubgraph F φ) F {φ} = {(isIndCopyIn_copySubgraph F φ).toOrderedIndCopy} := by
  ext f
  simp only [mem_copySet_iff, Set.mem_singleton_iff]
  constructor
  · intro hf
    exact OrderedIndCopy.valOrderEmbedding_injective
      (hf.trans (isIndCopyIn_copySubgraph F φ).valOrderEmbedding_toOrderedIndCopy.symm)
  · intro hf
    rw [hf]
    rfl

/-- A single copy `copySubgraph F φ` with `{φ}` is `n`-conform for all `n`. -/
theorem isConform_singleton_copySubgraph [Finite W] (F : SimpleGraph W) (φ : W ↪o V) (n : ℕ) :
    IsConform F (copySubgraph F φ).coe (copySet (copySubgraph F φ) F {φ}) n := by
  rw [copySet_singleton_copySubgraph]
  refine ⟨?_, copySubgraph_cliqueNum F φ, ?_, ?_⟩
  · intro f₁ h₁ f₂ h₂ hne
    rw [Set.mem_singleton_iff] at h₁ h₂
    exact (hne (h₁.trans h₂.symm)).elim
  · rw [copySubgraph_eoddGirth]
    exact min_le_left _ _
  · intro f hf x y _ p _ ⟨v, _, hvn⟩ _
    rw [Set.mem_singleton_iff] at hf
    subst hf
    obtain ⟨w, hw⟩ := v.2
    exact (hvn ⟨w, Subtype.ext hw⟩).elim

end LinearCopyDef

section CleanTransfer

/-- Transfer `HasCleanIntersection` between `B.coe` and `B.spanningCoe`. -/
theorem hasCleanIntersection_coe_iff {B : Subgraph (⊤ : SimpleGraph V)}
    {S₁ S₂ : Set B.verts} :
    HasCleanIntersection B.coe S₁ S₂ ↔
      HasCleanIntersection B.spanningCoe (Subtype.val '' S₁) (Subtype.val '' S₂) := by
  have himg : Subtype.val '' (S₁ ∩ S₂) = (Subtype.val '' S₁) ∩ (Subtype.val '' S₂) :=
    Set.image_inter Subtype.val_injective
  constructor
  · rintro (hs | ⟨u, v, huv, heq⟩)
    · refine Or.inl ?_
      rw [← himg]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg Subtype.val (hs ha hb)
    · refine Or.inr ⟨u.1, v.1, huv, ?_⟩
      rw [← himg, heq]
      ext z
      simp
  · rintro (hs | ⟨u, v, huv, heq⟩)
    · refine Or.inl fun a ha b hb => Subtype.ext (hs ?_ ?_) <;>
        rw [← himg] <;> exact Set.mem_image_of_mem _ (by assumption)
    · have hu : u ∈ B.verts := B.edge_vert huv
      have hv : v ∈ B.verts := B.edge_vert huv.symm
      refine Or.inr ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, ?_⟩
      ext ⟨z, hz⟩
      have hmem : z ∈ (Subtype.val '' S₁) ∩ (Subtype.val '' S₂) ↔ z = u ∨ z = v := by
        rw [heq]
        simp
      rw [← himg] at hmem
      constructor
      · intro hzx
        exact (hmem.mp ⟨⟨z, hz⟩, hzx, rfl⟩).imp Subtype.ext Subtype.ext
      · rintro (hzu | hzv)
        · have hz' : z ∈ Subtype.val '' (S₁ ∩ S₂) :=
            hmem.mpr (Or.inl (congrArg Subtype.val hzu))
          obtain ⟨⟨w, hw⟩, hwmem, hweq⟩ := hz'
          have hzw : (⟨z, hz⟩ : B.verts) = ⟨w, hw⟩ := Subtype.ext hweq.symm
          exact hzw ▸ hwmem
        · have hz' : z ∈ Subtype.val '' (S₁ ∩ S₂) :=
            hmem.mpr (Or.inr (congrArg Subtype.val hzv))
          obtain ⟨⟨w, hw⟩, hwmem, hweq⟩ := hz'
          have hzw : (⟨z, hz⟩ : B.verts) = ⟨w, hw⟩ := Subtype.ext hweq.symm
          exact hzw ▸ hwmem

/-- Lift clean intersection of vertex sets along `B ≤ C`. -/
theorem hasCleanIntersection_spanningCoe_of_le {B C : Subgraph (⊤ : SimpleGraph V)}
    (hBC : B ≤ C) {S₁ S₂ : Set V}
    (h : HasCleanIntersection B.spanningCoe S₁ S₂) :
    HasCleanIntersection C.spanningCoe S₁ S₂ :=
  HasCleanIntersection.of_le (Subgraph.spanningCoe_le_of_le hBC) h

/-- Shrink a clean intersection whenever `S₁' ∩ S₂' ⊆ S₁ ∩ S₂`. -/
theorem hasCleanIntersection_of_inter_subset {H : SimpleGraph V} {S₁ S₂ S₁' S₂' : Set V}
    (hsub : S₁' ∩ S₂' ⊆ S₁ ∩ S₂) (h : HasCleanIntersection H S₁ S₂) :
    HasCleanIntersection H S₁' S₂' := by
  rcases h with hs | ⟨u, v, huv, heq⟩
  · exact Or.inl fun x hx y hy => hs (hsub hx) (hsub hy)
  · have hsub2 : S₁' ∩ S₂' ⊆ {u, v} := heq ▸ hsub
    by_cases hu : u ∈ S₁' ∩ S₂' <;> by_cases hv : v ∈ S₁' ∩ S₂'
    · refine Or.inr ⟨u, v, huv, Set.Subset.antisymm hsub2 ?_⟩
      intro z hz
      rcases hz with rfl | rfl <;> assumption
    · refine Or.inl fun x hx y hy => ?_
      rcases hsub2 hx with rfl | rfl
      · rcases hsub2 hy with rfl | rfl
        · rfl
        · exact (hv hy).elim
      · exact (hv hx).elim
    · refine Or.inl fun x hx y hy => ?_
      rcases hsub2 hx with rfl | rfl
      · exact (hu hx).elim
      · rcases hsub2 hy with rfl | rfl
        · exact (hu hy).elim
        · rfl
    · refine Or.inl fun x hx => ?_
      rcases hsub2 hx with rfl | rfl
      · exact (hu hx).elim
      · exact (hv hx).elim

/-- Extract pairwise clean intersection on `Set.range φ` from `IsConform`. -/
theorem hasCleanIntersection_spanningCoe_of_conform [LinearOrder W] [Preorder V]
    {B : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W} {ℬ : Set (W ↪o V)} {n : ℕ}
    (hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ) (hconf : IsConform F B.coe (copySet B F ℬ) n)
    {φ₁ φ₂ : W ↪o V} (h₁ : φ₁ ∈ ℬ) (h₂ : φ₂ ∈ ℬ) (hne : φ₁ ≠ φ₂) :
    HasCleanIntersection B.spanningCoe (Set.range φ₁) (Set.range φ₂) := by
  let g₁ := (hB φ₁ h₁).toOrderedIndCopy
  let g₂ := (hB φ₂ h₂).toOrderedIndCopy
  have hgne : g₁ ≠ g₂ := fun h => hne (congrArg OrderedIndCopy.valOrderEmbedding h)
  have hcl := hconf.clean ((hB φ₁ h₁).toOrderedIndCopy_mem_copySet h₁)
    ((hB φ₂ h₂).toOrderedIndCopy_mem_copySet h₂) hgne
  dsimp only at hcl
  rw [hasCleanIntersection_coe_iff, ← g₁.range_valOrderEmbedding, ← g₂.range_valOrderEmbedding]
    at hcl
  exact hcl

end CleanTransfer

section SubgraphDistance

/-- Extended graph distance in `B.coe` between two vertex subsets `X, Y ⊆ V`. -/
noncomputable def subgraphEdistSet (B : Subgraph (⊤ : SimpleGraph V))
    (X Y : Set V) : ℕ∞ :=
  ⨅ (x : B.verts) (_ : (x : V) ∈ X) (y : B.verts) (_ : (y : V) ∈ Y), B.coe.edist x y

theorem subgraphEdistSet_le_edist {B : Subgraph (⊤ : SimpleGraph V)} {X Y : Set V}
    {x y : B.verts} (hx : (x : V) ∈ X) (hy : (y : V) ∈ Y) :
    subgraphEdistSet B X Y ≤ B.coe.edist x y :=
  iInf₂_le_of_le x hx (iInf₂_le y hy)

theorem subgraphEdistSet_le_length {B : Subgraph (⊤ : SimpleGraph V)} {X Y : Set V}
    {x y : B.verts} (hx : (x : V) ∈ X) (hy : (y : V) ∈ Y) (p : B.coe.Walk x y) :
    subgraphEdistSet B X Y ≤ p.length :=
  (subgraphEdistSet_le_edist hx hy).trans p.edist_le

theorem subgraphEdistSet_comm (B : Subgraph (⊤ : SimpleGraph V)) (X Y : Set V) :
    subgraphEdistSet B X Y = subgraphEdistSet B Y X := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y => le_iInf fun hy => le_iInf fun x => le_iInf fun hx => ?_
    simpa [B.coe.edist_comm] using subgraphEdistSet_le_edist hx hy
  · refine le_iInf fun x => le_iInf fun hx => le_iInf fun y => le_iInf fun hy => ?_
    simpa [B.coe.edist_comm] using subgraphEdistSet_le_edist hy hx

theorem subgraphEdistSet_eq_zero_of_mem_inter {B : Subgraph (⊤ : SimpleGraph V)}
    {X Y : Set V} {v : V} (hvB : v ∈ B.verts) (hvX : v ∈ X) (hvY : v ∈ Y) :
    subgraphEdistSet B X Y = 0 :=
  le_antisymm
    ((subgraphEdistSet_le_edist (x := ⟨v, hvB⟩) (y := ⟨v, hvB⟩) hvX hvY).trans_eq
      (by simp))
    (by simp)

end SubgraphDistance

end SubgraphCopies

/-! ### 2. Walk Pulling and Excursion Extraction -/

section WalkExcursions

variable {V : Type*}

/-- Pull back a walk in `C.coe` whose every dart is an edge of `B` into `B.coe`. -/
def walkPullSubgraph {B C : Subgraph (⊤ : SimpleGraph V)} :
    ∀ {x y : C.verts} (p : C.coe.Walk x y) (hx : x.1 ∈ B.verts) (hy : y.1 ∈ B.verts),
      (∀ d ∈ p.darts, B.Adj d.fst.1 d.snd.1) →
      { q : B.coe.Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩ //
        q.length = p.length ∧
        ∀ z : V, (∃ hz : z ∈ B.verts, ⟨z, hz⟩ ∈ q.support) ↔
          (∃ hz' : z ∈ C.verts, ⟨z, hz'⟩ ∈ p.support) }
  | x, _, .nil, hx, _, _ =>
    ⟨.nil, rfl, fun z => by
      refine ⟨fun ⟨_, hz⟩ => ?_, fun ⟨_, hz⟩ => ?_⟩
      · rw [Walk.support_nil, List.mem_singleton] at hz
        have hzx : z = x.1 := congrArg Subtype.val hz
        subst hzx
        exact ⟨x.2, by simp⟩
      · rw [Walk.support_nil, List.mem_singleton] at hz
        have hzx : z = x.1 := congrArg Subtype.val hz
        subst hzx
        exact ⟨hx, by simp⟩⟩
  | x, _, @Walk.cons _ _ _ w _ hadj p', hx, hy, hdarts => by
    have hhead_adj : B.Adj x.1 w.1 := hdarts ⟨(x, w), hadj⟩ (by simp)
    have hzB : w.1 ∈ B.verts := hhead_adj.snd_mem
    have hhead : B.coe.Adj ⟨x.1, hx⟩ ⟨w.1, hzB⟩ := hhead_adj
    have hdarts' : ∀ d ∈ p'.darts, B.Adj d.fst.1 d.snd.1 :=
      fun d hd => hdarts d (by simp [hd])
    obtain ⟨q', hqlen, hqsupp⟩ := walkPullSubgraph p' hzB hy hdarts'
    refine ⟨Walk.cons hhead q', by rw [Walk.length_cons, Walk.length_cons, hqlen], fun z => ?_⟩
    constructor
    · rintro ⟨hz, hmem⟩
      rw [Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · have hzx : z = x.1 := congrArg Subtype.val hmem
        subst hzx
        exact ⟨x.2, by simp⟩
      · obtain ⟨hzC, hmem'⟩ := (hqsupp z).mp ⟨hz, hmem⟩
        exact ⟨hzC, by simp [hmem']⟩
    · rintro ⟨hzC, hmem⟩
      rw [Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · have hzx : z = x.1 := congrArg Subtype.val hmem
        subst hzx
        exact ⟨hx, by simp⟩
      · obtain ⟨hzB', hmem'⟩ := (hqsupp z).mpr ⟨hzC, hmem⟩
        exact ⟨hzB', by simp [hmem']⟩

/-- If `B` is induced in `C`, any walk in `C.coe` supported on `B.verts` has all darts in `B`. -/
theorem darts_adj_in_of_induced {B C : Subgraph (⊤ : SimpleGraph V)}
    (hind : ∀ u v : V, u ∈ B.verts → v ∈ B.verts → C.Adj u v → B.Adj u v)
    {x y : C.verts} (p : C.coe.Walk x y) (hsupp : ∀ z ∈ p.support, z.1 ∈ B.verts) :
    ∀ d ∈ p.darts, B.Adj d.fst.1 d.snd.1 := by
  intro d hd
  exact hind d.fst.1 d.snd.1
    (hsupp d.fst (Walk.dart_fst_mem_support_of_mem_darts p hd))
    (hsupp d.snd (Walk.dart_snd_mem_support_of_mem_darts p hd))
    d.adj

/-- Find the last vertex in `S` along a walk `p : G.Walk u w`. -/
theorem findLastMem {α : Type*} {G : SimpleGraph α} (S : Set α)
    {u w : α} (p : G.Walk u w) :
    (∀ z ∈ p.support, z ∉ S) ∨
      ∃ (b : α) (_ : b ∈ S) (pL : G.Walk u b) (pR : G.Walk b w),
        p = pL.append pR ∧
          (pR.length = 0 ∨ ∃ (b' : α) (h : G.Adj b b') (q : G.Walk b' w),
            pR = Walk.cons h q ∧ ∀ z ∈ q.support, z ∉ S) := by
  classical
  induction p with
  | @nil u =>
    by_cases hu : u ∈ S
    · exact Or.inr ⟨u, hu, .nil, .nil, rfl, Or.inl Walk.length_nil⟩
    · refine Or.inl fun z hz => ?_
      rw [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hu
  | @cons u z w hadj q ih =>
    rcases ih with hno | ⟨b, hb, qL, qR, hq, htail⟩
    · by_cases hu : u ∈ S
      · exact Or.inr ⟨u, hu, .nil, Walk.cons hadj q, rfl, Or.inr ⟨z, hadj, q, rfl, hno⟩⟩
      · refine Or.inl fun t ht => ?_
        rw [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact hu
        · exact hno t ht'
    · exact Or.inr ⟨b, hb, Walk.cons hadj qL, qR, by simp [hq], htail⟩

/-- Find the first vertex in `S` along a walk `p : G.Walk u w`. -/
theorem findFirstMem {α : Type*} {G : SimpleGraph α} (S : Set α)
    {u w : α} (p : G.Walk u w) :
    (∀ z ∈ p.support, z ∉ S) ∨
      ∃ (c : α) (_ : c ∈ S) (pL : G.Walk u c) (pR : G.Walk c w),
        p = pL.append pR ∧
          (pL.length = 0 ∨ ∃ (b' : α) (h : G.Adj b' c) (q : G.Walk u b'),
            pL = q.concat h ∧ ∀ z ∈ q.support, z ∉ S) := by
  classical
  induction p with
  | @nil u =>
    by_cases hu : u ∈ S
    · exact Or.inr ⟨u, hu, .nil, .nil, rfl, Or.inl Walk.length_nil⟩
    · refine Or.inl fun z hz => ?_
      rw [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hu
  | @cons u z w hadj q ih =>
    by_cases hu : u ∈ S
    · exact Or.inr ⟨u, hu, .nil, Walk.cons hadj q, rfl, Or.inl Walk.length_nil⟩
    · rcases ih with hno | ⟨c, hc, qL, qR, hq, hleft⟩
      · refine Or.inl fun t ht => ?_
        rw [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact hu
        · exact hno t ht'
      · refine Or.inr ⟨c, hc, Walk.cons hadj qL, qR, by simp [hq], Or.inr ?_⟩
        rcases hleft with hlen | ⟨b', hb', q', rfl, hq'⟩
        · cases qL with
          | nil =>
            exact ⟨u, hadj, .nil, rfl, fun t ht => by
              rw [Walk.support_nil, List.mem_singleton] at ht
              exact ht ▸ hu⟩
          | cons _ _ => simp at hlen
        · refine ⟨b', hb', Walk.cons hadj q', rfl, fun t ht => ?_⟩
          rw [Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht'
          · exact hu
          · exact hq' t ht'

/-- Given a walk `p : G.Walk u v` between endpoints in `S` visiting `w₀ ∉ S`, extract an
excursion `E : G.Walk b c` through `w₀` with `b, c ∈ S`, `2 ≤ E.length`, and all internal
vertices outside `S`. -/
theorem extractExcursion {α : Type*} {G : SimpleGraph α} (S : Set α)
    {u v w₀ : α} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S)
    (hw₀ : w₀ ∈ p.support) (hw₀S : w₀ ∉ S) :
    ∃ (b c : α) (_ : b ∈ S) (_ : c ∈ S) (pL : G.Walk u b) (E : G.Walk b c) (pR : G.Walk c v),
      p = pL.append (E.append pR) ∧ 2 ≤ E.length ∧ w₀ ∈ E.support ∧
        ∃ (b₁ c₁ : α) (h₁ : G.Adj b b₁) (q₁ : G.Walk b₁ w₀)
          (q₂ : G.Walk w₀ c₁) (h₂ : G.Adj c₁ c),
          E = (Walk.cons h₁ q₁).append (q₂.concat h₂) ∧
            (∀ z ∈ q₁.support, z ∉ S) ∧ (∀ z ∈ q₂.support, z ∉ S) := by
  classical
  have ht := findLastMem S (p.takeUntil w₀ hw₀)
  rcases ht with hno | ⟨b, hb, pL, pR₁, hp₁, htail⟩
  · exact absurd (hno u (Walk.start_mem_support _)) (not_not.mpr hu)
  have hpR₁_ne : ∃ (b₁ : α) (h₁ : G.Adj b b₁) (q₁ : G.Walk b₁ w₀),
      pR₁ = Walk.cons h₁ q₁ ∧ ∀ z ∈ q₁.support, z ∉ S := by
    rcases htail with hlen | res
    · cases pR₁ with
      | nil => exact absurd hb hw₀S
      | cons _ _ => simp at hlen
    · exact res
  obtain ⟨b₁, h₁, q₁, rfl, hq₁⟩ := hpR₁_ne
  have hd := findFirstMem S (p.dropUntil w₀ hw₀)
  rcases hd with hno | ⟨c, hc, pL₂, pR, hp₂, hleft⟩
  · exact absurd (hno v (Walk.end_mem_support _)) (not_not.mpr hv)
  have hpL₂_ne : ∃ (c₁ : α) (h₂ : G.Adj c₁ c) (q₂ : G.Walk w₀ c₁),
      pL₂ = q₂.concat h₂ ∧ ∀ z ∈ q₂.support, z ∉ S := by
    rcases hleft with hlen | res
    · cases pL₂ with
      | nil => exact absurd hc hw₀S
      | cons _ _ => simp at hlen
    · exact res
  obtain ⟨c₁, h₂, q₂, rfl, hq₂⟩ := hpL₂_ne
  refine ⟨b, c, hb, hc, pL, (Walk.cons h₁ q₁).append (q₂.concat h₂), pR, ?_, ?_, ?_,
    b₁, c₁, h₁, q₁, q₂, h₂, rfl, hq₁, hq₂⟩
  · calc p = (p.takeUntil w₀ hw₀).append (p.dropUntil w₀ hw₀) := (p.take_spec hw₀).symm
      _ = (pL.append (Walk.cons h₁ q₁)).append ((q₂.concat h₂).append pR) := by rw [hp₁, hp₂]
      _ = pL.append (((Walk.cons h₁ q₁).append (q₂.concat h₂)).append pR) := by
        simp only [Walk.append_assoc]
  · simp only [Walk.length_append, Walk.length_cons, Walk.length_concat]
    omega
  · simp [Walk.mem_support_append_iff]

/-- If an excursion `E` in `(B₁ ⊔ B₂).coe` between vertices of `B₁.verts` has all internal
vertices outside `B₁.verts`, then all its darts lie in `B₂` and both endpoints lie in `B₂.verts`.
-/
theorem excursion_darts_in_right_of_sup {B₁ B₂ : Subgraph (⊤ : SimpleGraph V)}
    {b c w₀ b₁ c₁ : (B₁ ⊔ B₂).verts}
    {h₁ : (B₁ ⊔ B₂).coe.Adj b b₁} {q₁ : (B₁ ⊔ B₂).coe.Walk b₁ w₀}
    {q₂ : (B₁ ⊔ B₂).coe.Walk w₀ c₁} {h₂ : (B₁ ⊔ B₂).coe.Adj c₁ c}
    (hq₁ : ∀ z ∈ q₁.support, z.1 ∉ B₁.verts)
    (hq₂ : ∀ z ∈ q₂.support, z.1 ∉ B₁.verts) :
    b.1 ∈ B₂.verts ∧ c.1 ∈ B₂.verts ∧
      ∀ d ∈ ((Walk.cons h₁ q₁).append (q₂.concat h₂)).darts, B₂.Adj d.fst.1 d.snd.1 := by
  have hb₁ : b₁.1 ∉ B₁.verts := hq₁ b₁ (Walk.start_mem_support _)
  have hc₁ : c₁.1 ∉ B₁.verts := hq₂ c₁ (Walk.end_mem_support _)
  have hhead : B₂.Adj b.1 b₁.1 := by
    rcases h₁ with hadj1 | hadj2
    · exact (hb₁ hadj1.snd_mem).elim
    · exact hadj2
  have hlast : B₂.Adj c₁.1 c.1 := by
    rcases h₂ with hadj1 | hadj2
    · exact (hc₁ hadj1.fst_mem).elim
    · exact hadj2
  refine ⟨hhead.fst_mem, hlast.snd_mem, ?_⟩
  intro d hd
  rw [Walk.darts_append, List.mem_append] at hd
  rcases hd with hd1 | hd2
  · rw [Walk.darts_cons, List.mem_cons] at hd1
    rcases hd1 with rfl | hdq1
    · exact hhead
    · have hnotin := hq₁ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₁ hdq1)
      rcases d.adj with hadj1 | hadj2
      · exact (hnotin hadj1.fst_mem).elim
      · exact hadj2
  · rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd2
    rcases hd2 with hdq2 | rfl
    · have hnotin := hq₂ d.fst (Walk.dart_fst_mem_support_of_mem_darts q₂ hdq2)
      rcases d.adj with hadj1 | hadj2
      · exact (hnotin hadj1.fst_mem).elim
      · exact hadj2
    · exact hlast

end WalkExcursions

end Papers.arxiv_2606_16955
