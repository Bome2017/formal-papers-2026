module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Areias, Jorge Picado, "Continuity and
   openness of maps on locales by way of Galois adjunctions", arXiv:2603.27330,
   https://arxiv.org/abs/2603.27330v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.ExtremallyDisconnected
public import PaperLib.Order.Frame.Nucleus
public import PaperLib.Order.Frame.Subframe
public import Mathlib.Topology.Order.Basic

/-!
# Sublocale Closure, Interior, Meet-Subsets, and Localic Map Adjunctions

Foundational definitions and preliminary results from Sections 1 and 2 (and the subset-level
closure/interior setup of Section 3) of Areias and Picado (`arXiv:2603.27330v1`).

## Main declarations

- `ClosedSets`, `topClosedTo`, `topClosedFrom`, `continuous_iff_galoisConnection_closed`:
  Section 1 motivating Galois connection between closed-set lattices characterizing continuity
  of maps between topological spaces.
- `MeetSubset`, `meetClosure`: the complete lattice `𝔐(L)` of meet-closed subsets of a complete
  lattice `L` and the meet-closure operator `S ↦ S^∧`.
- `ClosedSublocales`, `OpenSublocales`, `closedSublocalesOrderIsoDual`, `openSublocalesOrderIso`:
  the posets `𝔠 L` and `𝔬 L` of closed and open sublocales of a frame `L`.
- `setClosure`, `setInterior`: subset-level closure `cl S` and interior `int S` mapping `Set L`
  into `Sublocale L`, with Proposition 3.2.1 (`setInterior_subset_meetClosure`), coframe join
  formula `(2.4.1)`, and coframe difference/supplement laws.
- `PreservesAllInf`, `leftAdjoint`, `IsLocalicMap`, `leftAdjointFrameHom`,
  `isLocalicMap_iff_preservesAllInf_and_L1_L2`, `preimage_closedSublocale_of_galoisConnection`,
  `preservesAllInf_iff_preimage_closedSublocale`: Section 2.3 and 2.6 characterizations of
  meet-preserving and localic maps.
- `localicImage`, `localicPreimage`, `localicImage_gc_localicPreimage`,
  `localicPreimage_closedSublocale`, `localicPreimage_openSublocale`, `meetSubsetImage`,
  `meetSubsetPreimage`, `meetSubsetImage_gc_meetSubsetPreimage`: Section 2.7 localic image/preimage
  adjunctions and Lemma 3.2.2 meet-subset adjunction.

## Source correspondence

- `LocalicViaAdjunctions.tex`:
  - Section 1 (`lines 148–164`): `continuous_iff_galoisConnection_closed`.
  - Section 2.3 (`lines 217–230`): `IsLocalicMap`,
    `isLocalicMap_iff_preservesAllInf_and_L1_L2`.
  - Section 2.4 (`lines 231–258`): `mem_sSup_sublocale_iff`.
  - Section 2.5 (`lines 261–293`): `setClosure`, `setInterior`, `coframe_sdiff_compl_laws`.
  - Section 2.6 (`lines 294–320`):
    `preimage_closedSublocale_of_galoisConnection`, `preservesAllInf_iff_preimage_closedSublocale`.
  - Section 2.7 (`lines 321–350`): `localicImage`, `localicPreimage`,
    `localicImage_gc_localicPreimage`, `localicPreimage_closedSublocale`,
    `localicPreimage_openSublocale`.
  - Section 3.1–3.2 (`lines 361–373`, `481–530`): `MeetSubset`, `meetClosure`,
    `setInterior_subset_meetClosure`, `meetSubsetImage_gc_meetSubsetPreimage`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_27330

/-! ### Section 1: Classical topological closed-set adjunction -/

section TopologicalMotivation

/-- The poset of closed subsets of a topological space `X`. -/
abbrev ClosedSets (X : Type*) [TopologicalSpace X] : Type _ :=
  {A : Set X // IsClosed A}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Direct closed image `A ↦ cl(f[A])` between lattices of closed sets. -/
def topClosedTo (f : X → Y) (A : ClosedSets X) : ClosedSets Y :=
  ⟨closure (f '' (A : Set X)), isClosed_closure⟩

@[simp]
lemma coe_topClosedTo (f : X → Y) (A : ClosedSets X) :
    ((topClosedTo f A : ClosedSets Y) : Set Y) = closure (f '' (A : Set X)) := rfl

/-- Inverse closed preimage `B ↦ cl(f⁻¹[B])` between lattices of closed sets. -/
def topClosedFrom (f : X → Y) (B : ClosedSets Y) : ClosedSets X :=
  ⟨closure (f ⁻¹' (B : Set Y)), isClosed_closure⟩

@[simp]
lemma coe_topClosedFrom (f : X → Y) (B : ClosedSets Y) :
    ((topClosedFrom f B : ClosedSets X) : Set X) = closure (f ⁻¹' (B : Set Y)) := rfl

/-- Section 1 motivational characterization: a map `f : X → Y` between topological spaces is
continuous if and only if `(topClosedTo f, topClosedFrom f)` is a Galois connection. -/
theorem continuous_iff_galoisConnection_closed (f : X → Y) :
    Continuous f ↔ GaloisConnection (topClosedTo f) (topClosedFrom f) where
  mp hf A B := by
    change closure (f '' (A : Set X)) ⊆ (B : Set Y) ↔ (A : Set X) ⊆ closure (f ⁻¹' (B : Set Y))
    rw [B.2.closure_subset_iff, Set.image_subset_iff, (B.2.preimage hf).closure_eq]
  mpr hgc := by
    rw [continuous_iff_isClosed]
    intro B hB
    let B' : ClosedSets Y := ⟨B, hB⟩
    let A' : ClosedSets X := topClosedFrom f B'
    have hle : topClosedTo f A' ≤ B' := hgc.l_u_le B'
    have hsub : f ⁻¹' B ⊆ (A' : Set X) := subset_closure
    have hsup : (A' : Set X) ⊆ f ⁻¹' B := by
      rw [← Set.image_subset_iff]
      exact subset_closure.trans hle
    have heq : (A' : Set X) = f ⁻¹' B := le_antisymm hsup hsub
    exact heq ▸ A'.2

end TopologicalMotivation

/-! ### Meet-subsets `𝔐(L)` and coframe join formula -/

/-- A subset `S` of a complete lattice `L` closed under arbitrary infima (`𝔐(L)`). -/
structure MeetSubset (L : Type*) [CompleteLattice L] where
  /-- Underlying set of the meet-subset. -/
  carrier : Set L
  /-- Closure under arbitrary infima. -/
  sInf_mem' : ∀ s ⊆ carrier, sInf s ∈ carrier

namespace MeetSubset

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

instance instSetLike : SetLike (MeetSubset L) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

instance instPartialOrder : PartialOrder (MeetSubset L) :=
  .ofSetLike (MeetSubset L)

@[ext]
lemma ext {S T : MeetSubset L} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

lemma sInf_mem {S : MeetSubset L} {s : Set L} (hs : s ⊆ S) : sInf s ∈ S :=
  S.sInf_mem' s hs

lemma iInf_mem {ι : Sort*} {S : MeetSubset L} {f : ι → L} (hf : ∀ i, f i ∈ S) :
    (⨅ i, f i) ∈ S :=
  S.sInf_mem (Set.range_subset_iff.mpr hf)

lemma top_mem (S : MeetSubset L) : (⊤ : L) ∈ S := by
  simpa using S.sInf_mem (Set.empty_subset _)

lemma inf_mem {S : MeetSubset L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S := by
  rw [← sInf_pair]
  exact S.sInf_mem (Set.pair_subset ha hb)

lemma sInf_iUnion_mem_aux {U : Set L} {s : Set L}
    (hs : ∀ x ∈ s, ∃ M : Set L, M ⊆ U ∧ sInf M = x) :
    ∃ M : Set L, M ⊆ U ∧ sInf M = sInf s := by
  choose M hMsub hMeq using hs
  refine ⟨⋃ (a : L) (ha : a ∈ s), M a ha, Set.iUnion₂_subset fun a ha ↦ hMsub a ha, ?_⟩
  refine le_antisymm (le_sInf fun a ha ↦ ?_) (le_sInf fun x hx ↦ ?_)
  · exact (sInf_le_sInf (Set.subset_iUnion₂ a ha)).trans_eq (hMeq a ha)
  · rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, hxM⟩
    exact (sInf_le ha).trans ((hMeq a ha).symm.trans_le (sInf_le hxM))

instance instCompleteLattice : CompleteLattice (MeetSubset L) where
  __ := instPartialOrder
  sInf 𝒜 :=
    { carrier := ⋂ S ∈ 𝒜, (S : Set L)
      sInf_mem' := fun s hs ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.sInf_mem fun y hy ↦ Set.mem_iInter₂.mp (hs hy) S hS }
  isGLB_sInf 𝒜 :=
    ⟨fun S hS _ hx ↦ Set.mem_iInter₂.mp hx S hS,
     fun _ hS _ hx ↦ Set.mem_iInter₂.mpr fun T hT ↦ hS hT hx⟩
  sSup 𝒜 :=
    { carrier := {x : L | ∃ M : Set L, M ⊆ (⋃ S ∈ 𝒜, (S : Set L)) ∧ sInf M = x}
      sInf_mem' := fun _ hs ↦ sInf_iUnion_mem_aux hs }
  isLUB_sSup 𝒜 :=
    ⟨fun S hS x hx ↦ ⟨{x}, Set.singleton_subset_iff.mpr (Set.mem_biUnion hS hx), sInf_singleton⟩,
     fun S hS ↦ by
      rintro _ ⟨M, hM, rfl⟩
      exact S.sInf_mem fun x hx ↦ by
        rcases Set.mem_iUnion₂.mp (hM hx) with ⟨T, hT, hxT⟩
        exact hS hT hxT⟩
  top :=
    { carrier := Set.univ
      sInf_mem' := fun _ _ ↦ Set.mem_univ _ }
  le_top _ _ _ := Set.mem_univ _
  bot :=
    { carrier := {(⊤ : L)}
      sInf_mem' := fun s hs ↦ by
        rcases s.eq_empty_or_nonempty with rfl | _
        · simp
        · refine le_antisymm le_top (le_sInf fun x hx ↦ ?_)
          rw [Set.mem_singleton_iff.mp (hs hx)] }
  bot_le S _ hx := by
    rw [Set.mem_singleton_iff.mp hx]
    exact S.top_mem
  inf S T :=
    { carrier := (S : Set L) ∩ (T : Set L)
      sInf_mem' := fun s hs ↦ ⟨S.sInf_mem (hs.trans Set.inter_subset_left),
        T.sInf_mem (hs.trans Set.inter_subset_right)⟩ }
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup S T :=
    { carrier := {x : L | ∃ M : Set L, M ⊆ ((S : Set L) ∪ (T : Set L)) ∧ sInf M = x}
      sInf_mem' := fun _ hs ↦ sInf_iUnion_mem_aux hs }
  le_sup_left _ _ x hx := ⟨{x}, Set.singleton_subset_iff.mpr (Or.inl hx), sInf_singleton⟩
  le_sup_right _ _ x hx := ⟨{x}, Set.singleton_subset_iff.mpr (Or.inr hx), sInf_singleton⟩
  sup_le _ _ _ h₁ h₂ := by
    rintro _ ⟨M, hM, rfl⟩
    exact ‹MeetSubset L›.sInf_mem fun x hx ↦ (hM hx).elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)

@[simp]
lemma mem_bot_iff {x : L} : x ∈ (⊥ : MeetSubset L) ↔ x = ⊤ :=
  Set.mem_singleton_iff

@[simp, norm_cast]
lemma coe_bot : ((⊥ : MeetSubset L) : Set L) = {⊤} := rfl

@[simp]
lemma mem_top (x : L) : x ∈ (⊤ : MeetSubset L) :=
  Set.mem_univ x

@[simp, norm_cast]
lemma coe_top : ((⊤ : MeetSubset L) : Set L) = Set.univ := rfl

@[simp]
lemma mem_sInf {𝒜 : Set (MeetSubset L)} {x : L} : x ∈ sInf 𝒜 ↔ ∀ S ∈ 𝒜, x ∈ S :=
  Set.mem_iInter₂

@[simp]
lemma mem_inf {S T : MeetSubset L} {x : L} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T :=
  Iff.rfl

/-- Convert a sublocale to its underlying meet-subset. -/
def ofSublocale {F : Type*} [Order.Frame F] (S : Sublocale F) : MeetSubset F where
  carrier := (S : Set F)
  sInf_mem' _ hs := S.sInf_mem hs

@[simp]
lemma coe_ofSublocale {F : Type*} [Order.Frame F] (S : Sublocale F) :
    (ofSublocale S : Set F) = (S : Set F) := rfl

@[simp]
lemma mem_ofSublocale {F : Type*} [Order.Frame F] {S : Sublocale F} {x : F} :
    x ∈ ofSublocale S ↔ x ∈ S := Iff.rfl

end CompleteLattice

end MeetSubset

section MeetClosure

variable {L : Type*} [CompleteLattice L]

/-- The meet-closure `S^∧` of a subset `S ⊆ L`, the smallest meet-subset containing `S`. -/
def meetClosure (S : Set L) : MeetSubset L :=
  sInf {T : MeetSubset L | S ⊆ (T : Set L)}

lemma subset_meetClosure (S : Set L) : S ⊆ (meetClosure S : Set L) :=
  fun _ hx ↦ MeetSubset.mem_sInf.mpr fun _ hT ↦ hT hx

lemma meetClosure_le_iff {S : Set L} {T : MeetSubset L} :
    meetClosure S ≤ T ↔ S ⊆ (T : Set L) :=
  ⟨(subset_meetClosure S).trans, fun h ↦ sInf_le h⟩

lemma meetClosure_eq_self (S : MeetSubset L) :
    meetClosure (S : Set L) = S :=
  le_antisymm (sInf_le (Set.Subset.refl _)) (subset_meetClosure (S : Set L))

lemma mem_meetClosure_iff {S : Set L} {x : L} :
    x ∈ meetClosure S ↔ ∃ M : Set L, M ⊆ S ∧ sInf M = x := by
  let T : MeetSubset L :=
    { carrier := {y : L | ∃ M : Set L, M ⊆ S ∧ sInf M = y}
      sInf_mem' := fun _ hs ↦ MeetSubset.sInf_iUnion_mem_aux hs }
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hle : meetClosure S ≤ T := meetClosure_le_iff.mpr fun y hy ↦
      ⟨{y}, Set.singleton_subset_iff.mpr hy, sInf_singleton⟩
    exact hle hx
  · rintro ⟨M, hM, rfl⟩
    exact (meetClosure S).sInf_mem (hM.trans (subset_meetClosure S))

end MeetClosure

/-! ### Coframe join formula `(2.4.1)` for sublocales -/

section SublocaleSup

variable {L : Type*} [Order.Frame L]

lemma himp_sInf_eq_sInf_image (a : L) (M : Set L) :
    a ⇨ sInf M = sInf ((fun m ↦ a ⇨ m) '' M) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨m, hm, rfl⟩
    exact himp_le_himp_left (sInf_le hm)
  · rw [le_himp_iff]
    refine le_sInf fun m hm ↦ ?_
    rw [← le_himp_iff]
    exact sInf_le ⟨m, hm, rfl⟩

/-- Formula `(2.4.1)`: elements of the supremum `sSup 𝒜` in `Sublocale L` are precisely arbitrary
infima of subsets of `⋃ S ∈ 𝒜, (S : Set L)`. -/
theorem mem_sSup_sublocale_iff {𝒜 : Set (Sublocale L)} {x : L} :
    x ∈ sSup 𝒜 ↔ ∃ M : Set L, M ⊆ (⋃ S ∈ 𝒜, (S : Set L)) ∧ sInf M = x := by
  let U : Sublocale L :=
    { carrier := {y : L | ∃ M : Set L, M ⊆ (⋃ S ∈ 𝒜, (S : Set L)) ∧ sInf M = y}
      sInf_mem' := fun _ hs ↦ MeetSubset.sInf_iUnion_mem_aux hs
      himp_mem' := fun a b hb ↦ by
        rcases hb with ⟨M, hM, rfl⟩
        refine ⟨(fun m ↦ a ⇨ m) '' M, ?_, (himp_sInf_eq_sInf_image a M).symm⟩
        rintro _ ⟨m, hm, rfl⟩
        rcases Set.mem_iUnion₂.mp (hM hm) with ⟨S, hS, hmS⟩
        exact Set.mem_iUnion₂.mpr ⟨S, hS, S.himp_mem hmS⟩ }
  have hle : sSup 𝒜 ≤ U := sSup_le fun S hS y hy ↦
    ⟨{y}, Set.singleton_subset_iff.mpr (Set.mem_biUnion hS hy), sInf_singleton⟩
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro ⟨M, hM, rfl⟩
  exact (sSup 𝒜).sInf_mem fun y hy ↦ by
    rcases Set.mem_iUnion₂.mp (hM hy) with ⟨S, hS, hyS⟩
    exact le_sSup hS hyS

end SublocaleSup

/-! ### Posets `𝔠 L` and `𝔬 L`, subset closure `cl S`, and subset interior `int S` -/

section SublocalePosets

/-- The poset `𝔠 L` of closed sublocales of a frame `L`. -/
abbrev ClosedSublocales (L : Type*) [Order.Frame L] : Type _ :=
  {S : Sublocale L // ∃ a : L, S = Sublocale.closedSublocale a}

/-- The poset `𝔬 L` of open sublocales of a frame `L`. -/
abbrev OpenSublocales (L : Type*) [Order.Frame L] : Type _ :=
  {S : Sublocale L // ∃ a : L, S = Sublocale.openSublocale a}

variable {L : Type*} [Order.Frame L]

/-- View `a : L` as an element of `ClosedSublocales L`. -/
def toClosedSublocales (a : L) : ClosedSublocales L :=
  ⟨Sublocale.closedSublocale a, a, rfl⟩

@[simp]
lemma coe_toClosedSublocales (a : L) :
    (toClosedSublocales a : Sublocale L) = Sublocale.closedSublocale a := rfl

/-- View `a : L` as an element of `OpenSublocales L`. -/
def toOpenSublocales (a : L) : OpenSublocales L :=
  ⟨Sublocale.openSublocale a, a, rfl⟩

@[simp]
lemma coe_toOpenSublocales (a : L) :
    (toOpenSublocales a : Sublocale L) = Sublocale.openSublocale a := rfl

lemma sInf_coe_closedSublocale (a : L) :
    sInf (Sublocale.closedSublocale a : Set L) = a := by
  rw [Sublocale.coe_closedSublocale]
  exact le_antisymm (sInf_le le_rfl) (le_sInf fun _ hx ↦ hx)

/-- Order isomorphism `Lᵒᵈ ≃o ClosedSublocales L` sending `OrderDual.toDual a ↦ 𝔠(a)`. -/
def closedSublocalesOrderIsoDual : Lᵒᵈ ≃o ClosedSublocales L where
  toFun a := toClosedSublocales (OrderDual.ofDual a)
  invFun S := OrderDual.toDual (sInf ((S.1 : Set L)))
  left_inv a := by
    apply OrderDual.ofDual.injective
    dsimp [toClosedSublocales]
    exact sInf_coe_closedSublocale (OrderDual.ofDual a)
  right_inv S := by
    rcases S with ⟨S, a, rfl⟩
    apply Subtype.ext
    dsimp [toClosedSublocales]
    congr 1
    exact sInf_coe_closedSublocale a
  map_rel_iff' := Sublocale.closedSublocale_le_closedSublocale_iff

/-- Order isomorphism `L ≃o OpenSublocales L` sending `a ↦ 𝔬(a)`. -/
def openSublocalesOrderIso : L ≃o OpenSublocales L where
  toFun a := toOpenSublocales a
  invFun U := sSup {a : L | Sublocale.openSublocale a ≤ (U : Sublocale L)}
  left_inv a := by
    dsimp [toOpenSublocales]
    refine le_antisymm ?_ (le_sSup (le_rfl : Sublocale.openSublocale a ≤ Sublocale.openSublocale a))
    exact sSup_le fun _ hx ↦ Sublocale.openSublocale_le_openSublocale_iff.mp hx
  right_inv U := by
    rcases U with ⟨U, a, rfl⟩
    apply Subtype.ext
    dsimp [toOpenSublocales]
    congr 1
    refine le_antisymm ?_ (le_sSup (le_rfl : Sublocale.openSublocale a ≤ Sublocale.openSublocale a))
    exact sSup_le fun _ hx ↦ Sublocale.openSublocale_le_openSublocale_iff.mp hx
  map_rel_iff' := Sublocale.openSublocale_le_openSublocale_iff

/-- Subset-level closure `cl S` (`setClosure S`), the smallest closed sublocale containing `S`. -/
def setClosure (S : Set L) : Sublocale L :=
  Sublocale.closedSublocale (sInf S)

lemma setClosure_def (S : Set L) : setClosure S = Sublocale.closedSublocale (sInf S) := rfl

lemma subset_setClosure (S : Set L) : S ⊆ (setClosure S : Set L) := by
  intro x hx
  rw [setClosure_def, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff]
  exact sInf_le hx

lemma setClosure_mono {S T : Set L} (hST : S ⊆ T) : setClosure S ≤ setClosure T := by
  rw [setClosure_def, setClosure_def, Sublocale.closedSublocale_le_closedSublocale_iff]
  exact sInf_le_sInf hST

lemma setClosure_le_closedSublocale_iff {S : Set L} {a : L} :
    setClosure S ≤ Sublocale.closedSublocale a ↔ S ⊆ (Sublocale.closedSublocale a : Set L) := by
  rw [setClosure_def, Sublocale.closedSublocale_le_closedSublocale_iff, le_sInf_iff]
  exact ⟨fun h x hx ↦ Sublocale.mem_closedSublocale_iff.mpr (h x hx),
    fun h x hx ↦ Sublocale.mem_closedSublocale_iff.mp (h hx)⟩

lemma subset_setClosure_iff_setClosure_le {S T : Set L} :
    S ⊆ (setClosure T : Set L) ↔ setClosure S ≤ setClosure T := by
  rw [setClosure_def (S := T), ← setClosure_le_closedSublocale_iff]

@[simp]
lemma setClosure_idem (S : Set L) :
    setClosure (setClosure S : Set L) = setClosure S := by
  rw [setClosure_def, setClosure_def, sInf_coe_closedSublocale]

lemma setClosure_closedSublocale (a : L) :
    setClosure (Sublocale.closedSublocale a : Set L) = Sublocale.closedSublocale a := by
  rw [setClosure_def, sInf_coe_closedSublocale]

lemma setClosure_coe_sublocale (S : Sublocale L) :
    setClosure (S : Set L) = S.closure := by
  rw [setClosure_def, S.closure_eq_closedSublocale_sInf]

lemma setClosure_eq_sInf_closedSublocales (S : Set L) :
    setClosure S = sInf {C : Sublocale L | (∃ a : L, C = Sublocale.closedSublocale a) ∧
      S ⊆ (C : Set L)} := by
  have hmem : setClosure S ∈
      {C : Sublocale L | (∃ a : L, C = Sublocale.closedSublocale a) ∧ S ⊆ (C : Set L)} :=
    ⟨⟨sInf S, rfl⟩, subset_setClosure S⟩
  refine le_antisymm (le_sInf ?_) (sInf_le hmem)
  rintro _ ⟨⟨a, rfl⟩, hS⟩
  exact setClosure_le_closedSublocale_iff.mpr hS

/-- Subset-level interior `int S` (`setInterior S`), the largest open sublocale contained in `S`. -/
def setInterior (S : Set L) : Sublocale L :=
  Sublocale.openSublocale (sSup {a : L | (Sublocale.openSublocale a : Set L) ⊆ S})

lemma setInterior_def (S : Set L) :
    setInterior S =
      Sublocale.openSublocale (sSup {a : L | (Sublocale.openSublocale a : Set L) ⊆ S}) :=
  rfl

lemma setInterior_eq_sSup_openSublocales (S : Set L) :
    setInterior S = sSup {U : Sublocale L | (∃ a : L, U = Sublocale.openSublocale a) ∧
      (U : Set L) ⊆ S} := by
  rw [setInterior_def, Sublocale.openSublocale_sSup]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨a, ha, rfl⟩
    exact le_sSup ⟨⟨a, rfl⟩, ha⟩
  · rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact le_sSup ⟨a, ha, rfl⟩

lemma openSublocale_le_setInterior_of_subset {S : Set L} {a : L}
    (ha : (Sublocale.openSublocale a : Set L) ⊆ S) :
    Sublocale.openSublocale a ≤ setInterior S := by
  rw [setInterior_def, Sublocale.openSublocale_le_openSublocale_iff]
  exact le_sSup ha

lemma setInterior_mono {S T : Set L} (hST : S ⊆ T) : setInterior S ≤ setInterior T := by
  rw [setInterior_def, setInterior_def, Sublocale.openSublocale_le_openSublocale_iff]
  exact sSup_le_sSup fun _ ha ↦ ha.trans hST

/-- Proposition 3.2.1: for every subset `S ⊆ L`, `int S ⊆ S^∧`. -/
theorem setInterior_subset_meetClosure (S : Set L) :
    (setInterior S : Set L) ⊆ (meetClosure S : Set L) := by
  intro x hx
  rw [setInterior_eq_sSup_openSublocales, SetLike.mem_coe, mem_sSup_sublocale_iff] at hx
  rcases hx with ⟨M, hM, rfl⟩
  rw [SetLike.mem_coe, mem_meetClosure_iff]
  refine ⟨M, fun m hm ↦ ?_, rfl⟩
  rcases Set.mem_iUnion₂.mp (hM hm) with ⟨U, ⟨_, hUS⟩, hmU⟩
  exact hUS hmU

/-- Consequence of Proposition 3.2.1: if `S ∈ 𝔐(L)`, then `int S ⊆ S`. -/
theorem setInterior_subset_of_meetSubset (S : MeetSubset L) :
    (setInterior (S : Set L) : Set L) ⊆ (S : Set L) := by
  have h := setInterior_subset_meetClosure (S : Set L)
  rwa [meetClosure_eq_self] at h

/-- For a meet-subset `S ∈ 𝔐(L)`, `𝔬(a) ⊆ S ↔ 𝔬(a) ≤ int S`. -/
theorem openSublocale_subset_iff_le_setInterior_of_meetSubset (S : MeetSubset L) (a : L) :
    (Sublocale.openSublocale a : Set L) ⊆ (S : Set L) ↔
      Sublocale.openSublocale a ≤ setInterior (S : Set L) :=
  ⟨openSublocale_le_setInterior_of_subset,
    fun h ↦ (SetLike.coe_subset_coe.mpr h).trans (setInterior_subset_of_meetSubset S)⟩

@[simp]
lemma setInterior_openSublocale (a : L) :
    setInterior (Sublocale.openSublocale a : Set L) = Sublocale.openSublocale a := by
  refine le_antisymm ?_ (openSublocale_le_setInterior_of_subset (Set.Subset.refl _))
  rw [setInterior_def, Sublocale.openSublocale_le_openSublocale_iff]
  refine sSup_le fun x hx ↦ ?_
  exact Sublocale.openSublocale_le_openSublocale_iff.mp (SetLike.coe_subset_coe.mp hx)

@[simp]
lemma setInterior_idem (S : Set L) :
    setInterior (setInterior S : Set L) = setInterior S := by
  rw [setInterior_def (S := S), setInterior_openSublocale]

/-- Formula `(2.5.2)` for the interior of a sublocale `S : Sublocale L`:
`int S = 𝔬(⋀ S^#)` where `S^# = ⊤ \ S = ￢ S`. -/
theorem setInterior_sublocale_eq_openSublocale_sInf_hnot (S : Sublocale L) :
    setInterior (S : Set L) = Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L)) := by
  rw [setInterior_def]
  congr 1
  refine le_antisymm (sSup_le fun a ha ↦ ?_) (le_sSup ?_)
  · have hle : Sublocale.openSublocale a ≤ S := SetLike.coe_subset_coe.mp ha
    have hcomp : Sublocale.closedSublocale a ⊔ S = ⊤ := by
      rw [eq_top_iff, ← Sublocale.closedSublocale_sup_openSublocale a]
      exact sup_le_sup_left hle _
    have hnot : ￢ S ≤ Sublocale.closedSublocale a := by
      change ⊤ \ S ≤ Sublocale.closedSublocale a
      rw [sdiff_le_iff, sup_comm]
      exact le_of_eq hcomp.symm
    exact le_sInf fun x hx ↦ Sublocale.mem_closedSublocale_iff.mp (hnot hx)
  · change (Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L)) : Set L) ⊆ (S : Set L)
    rw [SetLike.coe_subset_coe]
    have hnot : ￢ S ≤ Sublocale.closedSublocale (sInf ((￢ S : Sublocale L) : Set L)) :=
      fun _ hx ↦ Sublocale.mem_closedSublocale_iff.mpr (sInf_le hx)
    have hsup : S ⊔ Sublocale.closedSublocale (sInf ((￢ S : Sublocale L) : Set L)) = ⊤ := by
      change ⊤ \ S ≤ Sublocale.closedSublocale (sInf ((￢ S : Sublocale L) : Set L)) at hnot
      rw [sdiff_le_iff] at hnot
      exact top_le_iff.mp hnot
    have hdisj : Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L)) ⊓
        Sublocale.closedSublocale (sInf ((￢ S : Sublocale L) : Set L)) = ⊥ := by
      rw [inf_comm]
      exact Sublocale.closedSublocale_inf_openSublocale _
    calc Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L))
      _ = Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L)) ⊓ ⊤ := (inf_top_eq _).symm
      _ = Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L)) ⊓
            (S ⊔ Sublocale.closedSublocale (sInf ((￢ S : Sublocale L) : Set L))) := by rw [hsup]
      _ = (Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L)) ⊓ S) ⊔
            (Sublocale.openSublocale (sInf ((￢ S : Sublocale L) : Set L)) ⊓
              Sublocale.closedSublocale (sInf ((￢ S : Sublocale L) : Set L))) := inf_sup_left _ _ _
      _ ≤ S := by
        rw [hdisj, sup_bot_eq]
        exact inf_le_right

/-- Section 2.5 coframe difference laws (line 291):
`cl(L \ A) = L \ int A` and `L \ cl A ≤ int(L \ A)` for every `A : Sublocale L`. -/
theorem coframe_sdiff_compl_laws (A : Sublocale L) :
    setClosure ((⊤ \ A : Sublocale L) : Set L) = ⊤ \ setInterior (A : Set L) ∧
      ⊤ \ setClosure (A : Set L) ≤ setInterior ((⊤ \ A : Sublocale L) : Set L) := by
  have h1 : setClosure ((⊤ \ A : Sublocale L) : Set L) = ⊤ \ setInterior (A : Set L) := by
    rw [setClosure_def, setInterior_sublocale_eq_openSublocale_sInf_hnot]
    change Sublocale.closedSublocale (sInf ((￢ A : Sublocale L) : Set L)) =
      ￢ Sublocale.openSublocale (sInf ((￢ A : Sublocale L) : Set L))
    exact (Sublocale.isCompl_closedSublocale_openSublocale
      (sInf ((￢ A : Sublocale L) : Set L))).symm.hnot_eq.symm
  refine ⟨h1, ?_⟩
  have hcl : ⊤ \ setClosure (A : Set L) = Sublocale.openSublocale (sInf (A : Set L)) := by
    rw [setClosure_def]
    change ￢ Sublocale.closedSublocale (sInf (A : Set L)) =
      Sublocale.openSublocale (sInf (A : Set L))
    exact (Sublocale.isCompl_closedSublocale_openSublocale (sInf (A : Set L))).hnot_eq
  rw [hcl]
  refine openSublocale_le_setInterior_of_subset ?_
  rw [SetLike.coe_subset_coe, ← hcl]
  have hle : A ≤ Sublocale.closedSublocale (sInf (A : Set L)) :=
    fun _ hx ↦ Sublocale.mem_closedSublocale_iff.mpr (sInf_le hx)
  exact sdiff_le_sdiff_left (c := ⊤) hle

end SublocalePosets

/-! ### Sections 2.3, 2.6, 2.7: Meet-preserving maps, localic maps, images & preimages -/

section LocalicMaps

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- A map `f : L → M` between locales preserves arbitrary meets (`sInf`). -/
def PreservesAllInf (f : L → M) : Prop :=
  ∀ S : Set L, f (sInf S) = sInf (f '' S)

/-- Canonical candidate left adjoint `f^*(b) = ⋀ {a ∈ L | b ≤ f(a)}` of a map `f : L → M`. -/
noncomputable def leftAdjoint (f : L → M) (b : M) : L :=
  sInf {a : L | b ≤ f a}

lemma leftAdjoint_def (f : L → M) (b : M) :
    leftAdjoint f b = sInf {a : L | b ≤ f a} := rfl

/-- If `f` preserves arbitrary infima, then `leftAdjoint f ⊣ f`. -/
theorem galoisConnection_leftAdjoint_of_preservesAllInf {f : L → M} (hf : PreservesAllInf f) :
    GaloisConnection (leftAdjoint f) f := by
  intro b a
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le h⟩
  have hmono : Monotone f := fun x y hxy ↦ by
    have hpair : f (x ⊓ y) = f x ⊓ f y := by
      have := hf {x, y}
      simpa [sInf_pair, Set.image_pair] using this
    rw [inf_eq_left.mpr hxy] at hpair
    exact inf_eq_left.mp hpair.symm
  have hle : b ≤ f (leftAdjoint f b) := by
    rw [leftAdjoint_def, hf {x : L | b ≤ f x}]
    exact le_sInf fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hx
  exact hle.trans (hmono h)

/-- Any right adjoint `f` preserves arbitrary infima. -/
theorem preservesAllInf_of_galoisConnection {g : M → L} {f : L → M} (hgc : GaloisConnection g f) :
    PreservesAllInf f := fun S ↦ by
  rw [hgc.u_sInf, sInf_image]

/-- If `g ⊣ f`, then `g` coincides with `leftAdjoint f`. -/
theorem leftAdjoint_eq_of_galoisConnection {g : M → L} {f : L → M} (hgc : GaloisConnection g f) :
    g = leftAdjoint f :=
  funext fun _ ↦ hgc.l_unique
    (galoisConnection_leftAdjoint_of_preservesAllInf (preservesAllInf_of_galoisConnection hgc))
    (fun _ ↦ rfl)

/-- Proposition 2.6.1: if `f : L → M` is a right adjoint with left adjoint `f^*`,
then `f⁻¹[𝔠(b)] = 𝔠(f^*(b))` for every `b ∈ M`. -/
theorem preimage_closedSublocale_of_galoisConnection {g : M → L} {f : L → M}
    (hgc : GaloisConnection g f) (b : M) :
    f ⁻¹' (Sublocale.closedSublocale b : Set M) =
      (Sublocale.closedSublocale (g b) : Set L) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff]
  exact (hgc b x).symm

/-- Corollary 2.6.2: a map `f : L → M` between locales is a right adjoint
(equivalently preserves arbitrary meets) if and only if `∀ b ∈ M, ∃ a ∈ L, f⁻¹[𝔠(b)] = 𝔠(a)`. -/
theorem preservesAllInf_iff_preimage_closedSublocale (f : L → M) :
    PreservesAllInf f ↔
      ∀ b : M, ∃ a : L, f ⁻¹' (Sublocale.closedSublocale b : Set M) =
        (Sublocale.closedSublocale a : Set L) where
  mp hf b := ⟨leftAdjoint f b,
    preimage_closedSublocale_of_galoisConnection
      (galoisConnection_leftAdjoint_of_preservesAllInf hf) b⟩
  mpr h := by
    choose g hg using h
    have hgc : GaloisConnection g f := fun b x ↦ by
      have hx : x ∈ f ⁻¹' (Sublocale.closedSublocale b : Set M) ↔
          x ∈ (Sublocale.closedSublocale (g b) : Set L) := by rw [hg b]
      simp only [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff] at hx
      exact hx.symm
    exact preservesAllInf_of_galoisConnection hgc

/-- A map `f : L → M` between locales is a *localic map* if it is the right adjoint of a
frame homomorphism `h : FrameHom M L`. -/
def IsLocalicMap (f : L → M) : Prop :=
  ∃ h : FrameHom M L, GaloisConnection h f

/-- When `IsLocalicMap f`, bundle its canonical left adjoint `leftAdjoint f` as a `FrameHom M L`. -/
noncomputable def leftAdjointFrameHom (f : L → M) (hf : IsLocalicMap f) : FrameHom M L where
  toFun := leftAdjoint f
  map_inf' a b := by
    rcases hf with ⟨h, hgc⟩
    rw [← leftAdjoint_eq_of_galoisConnection hgc]
    exact map_inf h a b
  map_top' := by
    rcases hf with ⟨h, hgc⟩
    rw [← leftAdjoint_eq_of_galoisConnection hgc]
    exact map_top h
  map_sSup' S := by
    rcases hf with ⟨h, hgc⟩
    rw [← leftAdjoint_eq_of_galoisConnection hgc]
    exact map_sSup h S

@[simp]
lemma coe_leftAdjointFrameHom (f : L → M) (hf : IsLocalicMap f) :
    (leftAdjointFrameHom f hf : M → L) = leftAdjoint f := rfl

lemma isLocalicMap_galoisConnection {f : L → M} (hf : IsLocalicMap f) :
    GaloisConnection (leftAdjoint f) f := by
  rcases hf with ⟨h, hgc⟩
  rw [← leftAdjoint_eq_of_galoisConnection hgc]
  exact hgc

lemma isLocalicMap_preservesAllInf {f : L → M} (hf : IsLocalicMap f) :
    PreservesAllInf f :=
  preservesAllInf_of_galoisConnection (isLocalicMap_galoisConnection hf)

/-- Section 2.3 characterization: `f : L → M` is a localic map if and only if
`f` preserves arbitrary meets and satisfies `(L1)` (`f a = ⊤ → a = ⊤`) and `(L2)`
(`f (f^*(a) ⇨ b) = a ⇨ f(b)`). -/
theorem isLocalicMap_iff_preservesAllInf_and_L1_L2 (f : L → M) :
    IsLocalicMap f ↔
      PreservesAllInf f ∧
        (∀ a : L, f a = ⊤ → a = ⊤) ∧
        (∀ (a : M) (b : L), f (leftAdjoint f a ⇨ b) = a ⇨ f b) where
  mp hf := by
    have hgc := isLocalicMap_galoisConnection hf
    let h := leftAdjointFrameHom f hf
    have hh : (h : M → L) = leftAdjoint f := rfl
    refine ⟨isLocalicMap_preservesAllInf hf, ?_, ?_⟩
    · intro a ha
      rw [← top_le_iff, ← map_top h, hh, hgc.le_iff_le, ha]
    · intro a b
      refine le_antisymm ?_ ?_
      · rw [le_himp_iff, ← hgc.le_iff_le]
        calc leftAdjoint f (f (leftAdjoint f a ⇨ b) ⊓ a)
          _ = h (f (leftAdjoint f a ⇨ b) ⊓ a) := rfl
          _ = h (f (leftAdjoint f a ⇨ b)) ⊓ h a := map_inf h _ _
          _ ≤ (leftAdjoint f a ⇨ b) ⊓ leftAdjoint f a := inf_le_inf_right _ (hgc.l_u_le _)
          _ ≤ b := himp_inf_le
      · rw [← hgc.le_iff_le, le_himp_iff]
        calc leftAdjoint f (a ⇨ f b) ⊓ leftAdjoint f a
          _ = h (a ⇨ f b) ⊓ h a := rfl
          _ = h ((a ⇨ f b) ⊓ a) := (map_inf h _ _).symm
          _ ≤ h (f b) := OrderHomClass.mono h himp_inf_le
          _ ≤ b := hgc.l_u_le b
  mpr := by
    rintro ⟨hinf, hL1, hL2⟩
    have hgc := galoisConnection_leftAdjoint_of_preservesAllInf hinf
    refine ⟨{
      toFun := leftAdjoint f
      map_inf' := fun a b ↦ by
        refine le_antisymm (hgc.monotone_l.map_inf_le a b) ?_
        refine le_himp_iff.mp ((hgc a (leftAdjoint f b ⇨ leftAdjoint f (a ⊓ b))).mpr ?_)
        rw [hL2, le_himp_iff, ← hgc.le_iff_le]
      map_top' := hL1 (leftAdjoint f ⊤) (top_le_iff.mp (hgc.le_u_l ⊤))
      map_sSup' := fun S ↦ by rw [hgc.l_sSup, sSup_image]
    }, hgc⟩

/-- Localic image `f[S]` of a sublocale `S : Sublocale L` under a localic map `f : L → M`. -/
def localicImage (f : L → M) (hf : IsLocalicMap f) (S : Sublocale L) : Sublocale M where
  carrier := f '' (S : Set L)
  sInf_mem' := by
    intro A hA
    have hinf := isLocalicMap_preservesAllInf hf
    refine ⟨sInf ((S : Set L) ∩ f ⁻¹' A), S.sInf_mem Set.inter_subset_left, ?_⟩
    rw [hinf]
    refine le_antisymm ?_ ?_
    · refine le_sInf fun y hyA ↦ ?_
      rcases hA hyA with ⟨s, hsS, rfl⟩
      exact sInf_le ⟨s, ⟨hsS, hyA⟩, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨s, ⟨_, hsA⟩, rfl⟩
      exact sInf_le hsA
  himp_mem' := by
    rintro b _ ⟨s, hs, rfl⟩
    have hL2 := (isLocalicMap_iff_preservesAllInf_and_L1_L2 f).mp hf |>.2.2 b s
    exact ⟨leftAdjoint f b ⇨ s, S.himp_mem hs, hL2⟩

@[simp, norm_cast]
lemma coe_localicImage (f : L → M) (hf : IsLocalicMap f) (S : Sublocale L) :
    ((localicImage f hf S : Sublocale M) : Set M) = f '' (S : Set L) := rfl

omit [Order.Frame M] in
/-- Localic preimage `f_{-1}[T]` of a subset `T : Set M`, defined as the largest sublocale
contained in `f⁻¹[T]`. -/
def localicPreimage (f : L → M) (T : Set M) : Sublocale L :=
  sSup {S : Sublocale L | (S : Set L) ⊆ f ⁻¹' T}

omit [Order.Frame M] in
lemma localicPreimage_def (f : L → M) (T : Set M) :
    localicPreimage f T = sSup {S : Sublocale L | (S : Set L) ⊆ f ⁻¹' T} := rfl

omit [Order.Frame M] in
lemma le_localicPreimage_of_subset {f : L → M} {T : Set M} {S : Sublocale L}
    (h : (S : Set L) ⊆ f ⁻¹' T) : S ≤ localicPreimage f T :=
  le_sSup h

omit [Order.Frame M] in
/-- Whenever `f⁻¹[T]` is closed under arbitrary meets, `f_{-1}[T] ⊆ f⁻¹[T]` and
`S ≤ f_{-1}[T] ↔ S ⊆ f⁻¹[T]`. -/
theorem coe_localicPreimage_subset_of_sInfClosed {f : L → M} {T : Set M}
    (hT : ∀ s ⊆ f ⁻¹' T, sInf s ∈ f ⁻¹' T) :
    (localicPreimage f T : Set L) ⊆ f ⁻¹' T := by
  intro x hx
  rw [localicPreimage_def, SetLike.mem_coe, mem_sSup_sublocale_iff] at hx
  rcases hx with ⟨M, hM, rfl⟩
  refine hT M fun y hy ↦ ?_
  rcases Set.mem_iUnion₂.mp (hM hy) with ⟨S, hS, hyS⟩
  exact hS hyS

omit [Order.Frame M] in
theorem le_localicPreimage_iff_of_sInfClosed {f : L → M} {T : Set M}
    (hT : ∀ s ⊆ f ⁻¹' T, sInf s ∈ f ⁻¹' T) (S : Sublocale L) :
    S ≤ localicPreimage f T ↔ (S : Set L) ⊆ f ⁻¹' T :=
  ⟨fun h ↦ (SetLike.coe_subset_coe.mpr h).trans (coe_localicPreimage_subset_of_sInfClosed hT),
    le_localicPreimage_of_subset⟩

lemma preimage_sInfClosed_of_preservesAllInf {f : L → M} (hf : PreservesAllInf f)
    {T : Set M} (hT : ∀ s ⊆ T, sInf s ∈ T) :
    ∀ s ⊆ f ⁻¹' T, sInf s ∈ f ⁻¹' T := by
  intro s hs
  change f (sInf s) ∈ T
  rw [hf s]
  exact hT (f '' s) (Set.image_subset_iff.mpr hs)

/-- Section 2.7 adjunction (`line 327`): for a localic map `f : L → M`,
`f[S] ≤ T ↔ S ≤ f_{-1}[T]`. -/
theorem localicImage_gc_localicPreimage (f : L → M) (hf : IsLocalicMap f) :
    GaloisConnection (localicImage f hf) (fun T : Sublocale M ↦ localicPreimage f (T : Set M)) := by
  intro S T
  have hcl := preimage_sInfClosed_of_preservesAllInf (isLocalicMap_preservesAllInf hf)
    (fun _ hs ↦ T.sInf_mem hs)
  rw [le_localicPreimage_iff_of_sInfClosed hcl, ← SetLike.coe_subset_coe, coe_localicImage,
    Set.image_subset_iff]

/-- Equation `(2.7.1)` (first half): `f_{-1}[𝔠(b)] = 𝔠(f^*(b))` for a localic map `f`. -/
theorem localicPreimage_closedSublocale (f : L → M) (hf : IsLocalicMap f) (b : M) :
    localicPreimage f (Sublocale.closedSublocale b : Set M) =
      Sublocale.closedSublocale (leftAdjoint f b) := by
  have hgc := isLocalicMap_galoisConnection hf
  have hpre := preimage_closedSublocale_of_galoisConnection hgc b
  refine le_antisymm ?_ ?_
  · rw [← SetLike.coe_subset_coe]
    refine (coe_localicPreimage_subset_of_sInfClosed ?_).trans_eq hpre
    exact preimage_sInfClosed_of_preservesAllInf (isLocalicMap_preservesAllInf hf)
      (fun _ hs ↦ (Sublocale.closedSublocale b).sInf_mem hs)
  · refine le_localicPreimage_of_subset ?_
    rw [hpre]

/-- Equation `(2.7.1)` (second half): `f_{-1}[𝔬(b)] = 𝔬(f^*(b))` for a localic map `f`. -/
theorem localicPreimage_openSublocale (f : L → M) (hf : IsLocalicMap f) (b : M) :
    localicPreimage f (Sublocale.openSublocale b : Set M) =
      Sublocale.openSublocale (leftAdjoint f b) := by
  have hL2 := (isLocalicMap_iff_preservesAllInf_and_L1_L2 f).mp hf |>.2.2
  have hL1 := (isLocalicMap_iff_preservesAllInf_and_L1_L2 f).mp hf |>.2.1
  have hle₁ : Sublocale.openSublocale (leftAdjoint f b) ≤
      localicPreimage f (Sublocale.openSublocale b : Set M) := by
    refine le_localicPreimage_of_subset ?_
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_openSublocale_iff,
      Nucleus.openNucleus_apply, hL2 b x, himp_himp, inf_idem]
  have hcl := preimage_sInfClosed_of_preservesAllInf (isLocalicMap_preservesAllInf hf)
    (fun _ hs ↦ (Sublocale.openSublocale b).sInf_mem hs)
  have hdisj : localicPreimage f (Sublocale.openSublocale b : Set M) ⊓
      Sublocale.closedSublocale (leftAdjoint f b) = ⊥ := by
    ext x
    simp only [Sublocale.mem_inf, Sublocale.mem_bot_iff]
    refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨(localicPreimage _ _).top_mem,
      (Sublocale.closedSublocale _).top_mem⟩⟩
    have hx₁' : f x ∈ Sublocale.openSublocale b :=
      coe_localicPreimage_subset_of_sInfClosed hcl hx₁
    have hx₂' : f x ∈ Sublocale.closedSublocale b := by
      rw [Sublocale.mem_closedSublocale_iff, ← (isLocalicMap_galoisConnection hf).le_iff_le]
      exact Sublocale.mem_closedSublocale_iff.mp hx₂
    have hbot : f x ∈ (⊥ : Sublocale M) := by
      rw [← Sublocale.closedSublocale_inf_openSublocale b, Sublocale.mem_inf]
      exact ⟨hx₂', hx₁'⟩
    exact hL1 x (Sublocale.mem_bot_iff.mp hbot)
  refine le_antisymm ?_ hle₁
  have hcompl := Sublocale.isCompl_closedSublocale_openSublocale (leftAdjoint f b)
  calc localicPreimage f (Sublocale.openSublocale b : Set M)
    _ = localicPreimage f (Sublocale.openSublocale b : Set M) ⊓ ⊤ := (inf_top_eq _).symm
    _ = localicPreimage f (Sublocale.openSublocale b : Set M) ⊓
          (Sublocale.closedSublocale (leftAdjoint f b) ⊔
            Sublocale.openSublocale (leftAdjoint f b)) := by rw [hcompl.sup_eq_top]
    _ = (localicPreimage f (Sublocale.openSublocale b : Set M) ⊓
          Sublocale.closedSublocale (leftAdjoint f b)) ⊔
        (localicPreimage f (Sublocale.openSublocale b : Set M) ⊓
          Sublocale.openSublocale (leftAdjoint f b)) := inf_sup_left _ _ _
    _ ≤ Sublocale.openSublocale (leftAdjoint f b) := by
      rw [hdisj, bot_sup_eq]
      exact inf_le_right

/-- Image of a meet-subset under a meet-preserving map `f : L → M`. -/
def meetSubsetImage (f : L → M) (hf : PreservesAllInf f) (S : MeetSubset L) : MeetSubset M where
  carrier := f '' (S : Set L)
  sInf_mem' := by
    intro A hA
    refine ⟨sInf ((S : Set L) ∩ f ⁻¹' A), S.sInf_mem Set.inter_subset_left, ?_⟩
    rw [hf]
    refine le_antisymm ?_ ?_
    · refine le_sInf fun y hyA ↦ ?_
      rcases hA hyA with ⟨s, hsS, rfl⟩
      exact sInf_le ⟨s, ⟨hsS, hyA⟩, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨s, ⟨_, hsA⟩, rfl⟩
      exact sInf_le hsA

@[simp]
lemma coe_meetSubsetImage (f : L → M) (hf : PreservesAllInf f) (S : MeetSubset L) :
    (meetSubsetImage f hf S : Set M) = f '' (S : Set L) := rfl

/-- Preimage of a meet-subset under a meet-preserving map `f : L → M`. -/
def meetSubsetPreimage (f : L → M) (hf : PreservesAllInf f) (T : MeetSubset M) : MeetSubset L where
  carrier := f ⁻¹' (T : Set M)
  sInf_mem' := preimage_sInfClosed_of_preservesAllInf hf (fun _ hs ↦ T.sInf_mem hs)

@[simp]
lemma coe_meetSubsetPreimage (f : L → M) (hf : PreservesAllInf f) (T : MeetSubset M) :
    (meetSubsetPreimage f hf T : Set L) = f ⁻¹' (T : Set M) := rfl

/-- Lemma 3.2.2: for any meet-preserving map `f : L → M`,
`f[-]` and `f⁻¹[-]` form an adjoint pair between `𝔐(L)` and `𝔐(M)`. -/
theorem meetSubsetImage_gc_meetSubsetPreimage (f : L → M) (hf : PreservesAllInf f) :
    GaloisConnection (meetSubsetImage f hf) (meetSubsetPreimage f hf) :=
  fun _ _ ↦ Set.image_subset_iff

/-- A map `f : L → M` between locales is *open* (in the broad sense of Section 3.3) if the image
`f[𝔬(a)]` of every open sublocale is open. -/
def IsOpenMap (f : L → M) : Prop :=
  ∀ a : L, ∃ b : M, f '' (Sublocale.openSublocale a : Set L) = (Sublocale.openSublocale b : Set M)

/-- A map `f : L → M` between locales is *closed* (Section 6) if the image `f[𝔠(a)]` of every
closed sublocale is closed. -/
def IsClosedMap (f : L → M) : Prop :=
  ∀ a : L, ∃ b : M, f '' (Sublocale.closedSublocale a : Set L) =
    (Sublocale.closedSublocale b : Set M)

end LocalicMaps

end Papers.arxiv_2603_27330
