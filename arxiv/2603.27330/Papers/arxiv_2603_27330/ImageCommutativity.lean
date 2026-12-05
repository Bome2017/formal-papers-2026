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

public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2603_27330.SublocaleOperators

/-!
# Commutativity of Images with Closure and Interior

Formalization of Section 6 of Areias and Picado (`arXiv:2603.27330v1`), characterizing closed
meet-preserving maps between frames and establishing the exact relationship between image-closure
and image-interior commutation, meet preservation, closedness, and openness, together with
non-degenerate finite-chain frame witnesses on `Fin 3`.

## Main declarations

- `isClosedMap_tfae_of_preservesAllInf`: five-way equivalence characterizing closedness of a
  meet-preserving map `f : L → M` via `f[𝔠(a)] = 𝔠(f(a))`, `f(a ⊔ f^*(b)) = f(a) ⊔ b`, and join
  inequality/equality cancellation with `leftAdjoint f`.
- `forall_image_setClosure_subset_iff_preservesAllInf`: Lemma 6.1, showing that `f[cl X] ⊆ cl f[X]`
  for all subsets `X ⊆ L` if and only if `f` preserves arbitrary infima.
- `forall_sublocale_image_setClosure_subset_iff_preservesSublocaleInf`: Lemma 6.2, showing that a
  monotone map `f : L → M` satisfies `f[cl S] ⊆ cl f[S]` for all sublocales `S : Sublocale L` if
  and only if `f` preserves infima of sublocales.
- `setClosure_image_subset_tfae`: Proposition 6.3, showing the equivalence of `cl f[S] ⊆ f[cl S]`
  for all sublocales `S`, `cl f[X] ⊆ f[cl X]` for all subsets `X`, and `IsClosedMap f`.
- `forall_image_setClosure_eq_iff_isClosedMap_and_preservesAllInf`: Corollary 6.4, showing that
  `f[cl X] = cl f[X]` for all subsets `X ⊆ L` if and only if `f` is closed and preserves
  arbitrary infima.
- `image_setClosure_eq_tfae_of_preservesAllInf`: Corollary 6.5, specializing the commutation of
  images with closure to meet-preserving maps.
- `isOpenMap_iff_forall_image_setInterior_subset`: Proposition 6.6, showing that a meet-preserving
  map `f : L → M` is open if and only if `f[int S] ⊆ int f[S]` for every sublocale `S`.
- `isLocalicMap_id_fin_three`, `isOpenMap_id_fin_three`, `isClosedMap_id_fin_three`,
  `isLocalicMap_coe_openSublocale_one_fin_three`, `isOpenMap_coe_openSublocale_one_fin_three`,
  `not_isClosedMap_coe_openSublocale_one_fin_three`: concrete intended-domain witnesses on `Fin 3`.

## Source correspondence

- `LocalicViaAdjunctions.tex`:
  - Section 6 (`lines 1148–1156`): `isClosedMap_tfae_of_preservesAllInf`.
  - Section 6, Lemma 6.1 (`lines 1159–1166`): `forall_image_setClosure_subset_iff_preservesAllInf`.
  - Section 6, Lemma 6.2 (`lines 1168–1174`):
    `forall_sublocale_image_setClosure_subset_iff_preservesSublocaleInf`.
  - Section 6, Proposition 6.3 (`lines 1176–1195`): `setClosure_image_subset_tfae`.
  - Section 6, Corollary 6.4 (`lines 1199–1201`):
    `forall_image_setClosure_eq_iff_isClosedMap_and_preservesAllInf`.
  - Section 6, Corollary 6.5 (`lines 1203–1210`): `image_setClosure_eq_tfae_of_preservesAllInf`.
  - Section 6, Proposition 6.6 (`lines 1214–1220`): `isOpenMap_iff_forall_image_setInterior_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27330

section ImageCommutativity

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Section 6 (`lines 1148–1156`): for a meet-preserving map `f : L → M` between frames,
closedness (`IsClosedMap f`) is equivalent to each of the four algebraic conditions
`f[𝔠(a)] = 𝔠(f(a))`, `f(a ⊔ f^*(b)) = f(a) ⊔ b`, `c ≤ f(a) ⊔ b ↔ f^*(c) ≤ a ⊔ f^*(b)`, and
`f(a) ⊔ b = f(a) ⊔ c ↔ a ⊔ f^*(b) = a ⊔ f^*(c)`. -/
theorem isClosedMap_tfae_of_preservesAllInf {f : L → M} (hf : PreservesAllInf f) :
    List.TFAE [
      IsClosedMap f,
      ∀ a : L, f '' (Sublocale.closedSublocale a : Set L) =
        (Sublocale.closedSublocale (f a) : Set M),
      ∀ (a : L) (b : M), f (a ⊔ leftAdjoint f b) = f a ⊔ b,
      ∀ (a : L) (b c : M), c ≤ f a ⊔ b ↔ leftAdjoint f c ≤ a ⊔ leftAdjoint f b,
      ∀ (a : L) (b c : M), f a ⊔ b = f a ⊔ c ↔ a ⊔ leftAdjoint f b = a ⊔ leftAdjoint f c
    ] := by
  have hgc : GaloisConnection (leftAdjoint f) f :=
    galoisConnection_leftAdjoint_of_preservesAllInf hf
  have hmono : Monotone f := hgc.monotone_u
  tfae_have 1 ↔ 2 := by
    refine ⟨fun hclosed a ↦ ?_, fun h a ↦ ⟨f a, h a⟩⟩
    rcases hclosed a with ⟨b, hb⟩
    have hba : b = f a := by
      refine le_antisymm ?_ ?_
      · have hmem : f a ∈ (Sublocale.closedSublocale b : Set M) := by
          rw [← hb]
          exact ⟨a, Sublocale.mem_closedSublocale_iff.mpr le_rfl, rfl⟩
        exact Sublocale.mem_closedSublocale_iff.mp hmem
      · have hbmem : b ∈ f '' (Sublocale.closedSublocale a : Set L) := by
          rw [hb]
          exact Sublocale.mem_closedSublocale_iff.mpr le_rfl
        rcases hbmem with ⟨x, hx, rfl⟩
        exact hmono (Sublocale.mem_closedSublocale_iff.mp hx)
    rwa [hba] at hb
  tfae_have 2 ↔ 3 := by
    refine ⟨fun h a b ↦ ?_, fun h a ↦ ?_⟩
    · refine le_antisymm ?_ (sup_le (hmono le_sup_left) ((hgc b _).mp le_sup_right))
      have hmem : f a ⊔ b ∈ f '' (Sublocale.closedSublocale a : Set L) := by
        rw [h a, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff]
        exact le_sup_left
      rcases hmem with ⟨x, hx, hxeq⟩
      have hax : a ≤ x := Sublocale.mem_closedSublocale_iff.mp hx
      have hbx : leftAdjoint f b ≤ x := (hgc b x).mpr (hxeq ▸ le_sup_right)
      exact (hmono (sup_le hax hbx)).trans_eq hxeq
    · ext y
      simp only [Set.mem_image, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff]
      refine ⟨?_, fun hy ↦ ⟨a ⊔ leftAdjoint f y, le_sup_left, ?_⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact hmono hx
      · rw [h a y, sup_eq_right.mpr hy]
  tfae_have 3 ↔ 4 := by
    refine ⟨fun h a b c ↦ ?_, fun h a b ↦ ?_⟩
    · rw [hgc c (a ⊔ leftAdjoint f b), h a b]
    · refine le_antisymm ?_ (sup_le (hmono le_sup_left) ((hgc b _).mp le_sup_right))
      exact (h a b (f (a ⊔ leftAdjoint f b))).mpr (hgc.l_u_le _)
  tfae_have 4 ↔ 5 := by
    refine ⟨fun h a b c ↦ ?_, fun h a b c ↦ ?_⟩
    · simp only [le_antisymm_iff, sup_le_iff, le_sup_left, true_and]
      rw [h a c b, h a b c]
    · have h1 : c ≤ f a ⊔ b ↔ f a ⊔ (b ⊔ c) = f a ⊔ b := by
        rw [← sup_assoc, sup_eq_left]
      have h2 : leftAdjoint f c ≤ a ⊔ leftAdjoint f b ↔
          a ⊔ leftAdjoint f (b ⊔ c) = a ⊔ leftAdjoint f b := by
        rw [hgc.l_sup, ← sup_assoc, sup_eq_left]
      rw [h1, h2, h a (b ⊔ c) b]
  tfae_finish

/-- Lemma 6.1 (`lines 1159–1166`): a plain map `f : L → M` between frames satisfies
`f[cl X] ⊆ cl f[X]` for every subset `X ⊆ L` if and only if `f` preserves arbitrary infima. -/
theorem forall_image_setClosure_subset_iff_preservesAllInf (f : L → M) :
    (∀ X : Set L, f '' (setClosure X : Set L) ⊆ (setClosure (f '' X) : Set M)) ↔
      PreservesAllInf f where
  mp h := by
    rw [preservesAllInf_iff_preimage_closedSublocale]
    intro b
    let X : Set L := f ⁻¹' (Sublocale.closedSublocale b : Set M)
    refine ⟨sInf X, ?_⟩
    change X = (setClosure X : Set L)
    refine le_antisymm (subset_setClosure X) ?_
    rw [← Set.image_subset_iff]
    refine (h X).trans (SetLike.coe_subset_coe.mpr ?_)
    have hsub : f '' X ⊆ (Sublocale.closedSublocale b : Set M) := Set.image_preimage_subset f _
    exact (setClosure_mono hsub).trans_eq (setClosure_closedSublocale b)
  mpr hf X := by
    have hmono : Monotone f := (galoisConnection_leftAdjoint_of_preservesAllInf hf).monotone_u
    rintro _ ⟨x, hx, rfl⟩
    rw [setClosure_def, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff] at hx ⊢
    rw [← hf X]
    exact hmono hx

/-- Lemma 6.2 (`lines 1168–1174`): a monotone map `f : L → M` between frames satisfies
`f[cl S] ⊆ cl f[S]` for every sublocale `S : Sublocale L` if and only if `f` preserves the
infimum of every sublocale `S`. -/
theorem forall_sublocale_image_setClosure_subset_iff_preservesSublocaleInf {f : L → M}
    (hf : Monotone f) :
    (∀ S : Sublocale L, f '' (setClosure (S : Set L) : Set L) ⊆
        (setClosure (f '' (S : Set L)) : Set M)) ↔
      ∀ S : Sublocale L, f (sInf (S : Set L)) = sInf (f '' (S : Set L)) where
  mp h S := by
    refine le_antisymm (le_sInf ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hf (sInf_le hx)
    · have hmem : f (sInf (S : Set L)) ∈ f '' (setClosure (S : Set L) : Set L) :=
        ⟨sInf (S : Set L), Sublocale.mem_closedSublocale_iff.mpr le_rfl, rfl⟩
      exact Sublocale.mem_closedSublocale_iff.mp (h S hmem)
  mpr h S := by
    rintro _ ⟨x, hx, rfl⟩
    rw [setClosure_def, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff] at hx ⊢
    rw [← h S]
    exact hf hx

/-- Proposition 6.3 (`lines 1176–1195`): for a plain map `f : L → M` between frames,
`cl f[S] ⊆ f[cl S]` for every sublocale `S`, `cl f[X] ⊆ f[cl X]` for every subset `X`, and
`IsClosedMap f` are equivalent. -/
theorem setClosure_image_subset_tfae (f : L → M) :
    List.TFAE [
      ∀ S : Sublocale L, (setClosure (f '' (S : Set L)) : Set M) ⊆
        f '' (setClosure (S : Set L) : Set L),
      ∀ X : Set L, (setClosure (f '' X) : Set M) ⊆ f '' (setClosure X : Set L),
      IsClosedMap f
    ] := by
  tfae_have 1 → 2 := fun h X ↦ by
    have hsub : f '' X ⊆ f '' (setClosure X : Set L) := Set.image_mono (subset_setClosure X)
    have hcl : (setClosure (f '' X) : Set M) ⊆
        (setClosure (f '' (setClosure X : Set L)) : Set M) :=
      SetLike.coe_subset_coe.mpr (setClosure_mono hsub)
    refine hcl.trans ((h (setClosure X)).trans_eq ?_)
    rw [setClosure_idem]
  tfae_have 2 → 3 := fun h a ↦ by
    let X : Set L := (Sublocale.closedSublocale a : Set L)
    have heq : f '' X = (setClosure (f '' X) : Set M) := by
      refine le_antisymm (subset_setClosure (f '' X)) ?_
      have h' := h X
      rwa [setClosure_closedSublocale] at h'
    exact ⟨sInf (f '' X), heq⟩
  tfae_have 3 → 1 := fun hclosed S ↦ by
    rcases hclosed (sInf (S : Set L)) with ⟨b, hb⟩
    have himg : f '' (setClosure (S : Set L) : Set L) = (Sublocale.closedSublocale b : Set M) := hb
    rw [himg]
    refine SetLike.coe_subset_coe.mpr (setClosure_le_closedSublocale_iff.mpr ?_)
    rw [← himg]
    exact Set.image_mono (subset_setClosure (S : Set L))
  tfae_finish

/-- Corollary 6.4 (`lines 1199–1201`): a plain map `f : L → M` between frames satisfies
`f[cl X] = cl f[X]` for every subset `X ⊆ L` if and only if `f` is closed and preserves arbitrary
infima. -/
theorem forall_image_setClosure_eq_iff_isClosedMap_and_preservesAllInf (f : L → M) :
    (∀ X : Set L, f '' (setClosure X : Set L) = (setClosure (f '' X) : Set M)) ↔
      IsClosedMap f ∧ PreservesAllInf f := by
  simp only [Set.Subset.antisymm_iff, forall_and]
  rw [and_comm]
  exact and_congr ((setClosure_image_subset_tfae f).out 2 3)
    (forall_image_setClosure_subset_iff_preservesAllInf f)

/-- Corollary 6.5 (`lines 1203–1210`): for a meet-preserving map `f : L → M` between frames,
`cl f[S] = f[cl S]` for all sublocales `S`, `cl f[X] = f[cl X]` for all subsets `X`, and
`IsClosedMap f` are equivalent. -/
theorem image_setClosure_eq_tfae_of_preservesAllInf {f : L → M} (hf : PreservesAllInf f) :
    List.TFAE [
      ∀ S : Sublocale L, (setClosure (f '' (S : Set L)) : Set M) =
        f '' (setClosure (S : Set L) : Set L),
      ∀ X : Set L, (setClosure (f '' X) : Set M) = f '' (setClosure X : Set L),
      IsClosedMap f
    ] := by
  have hsub := (forall_image_setClosure_subset_iff_preservesAllInf f).mpr hf
  have h1 :
      (∀ S : Sublocale L, (setClosure (f '' (S : Set L)) : Set M) =
        f '' (setClosure (S : Set L) : Set L)) ↔
      ∀ S : Sublocale L, (setClosure (f '' (S : Set L)) : Set M) ⊆
        f '' (setClosure (S : Set L) : Set L) :=
    ⟨fun h S ↦ (h S).subset, fun h S ↦ le_antisymm (h S) (hsub (S : Set L))⟩
  have h2 :
      (∀ X : Set L, (setClosure (f '' X) : Set M) = f '' (setClosure X : Set L)) ↔
      ∀ X : Set L, (setClosure (f '' X) : Set M) ⊆ f '' (setClosure X : Set L) :=
    ⟨fun h X ↦ (h X).subset, fun h X ↦ le_antisymm (h X) (hsub X)⟩
  tfae_have 1 ↔ 2 := h1.trans (((setClosure_image_subset_tfae f).out 1 2).trans h2.symm)
  tfae_have 2 ↔ 3 := h2.trans ((setClosure_image_subset_tfae f).out 2 3)
  tfae_finish

/-- Proposition 6.6 (`lines 1214–1220`): a meet-preserving map `f : L → M` between frames is open
(`IsOpenMap f`) if and only if `f[int S] ⊆ int f[S]` for every sublocale `S : Sublocale L`. -/
theorem isOpenMap_iff_forall_image_setInterior_subset {f : L → M} (hf : PreservesAllInf f) :
    IsOpenMap f ↔
      ∀ S : Sublocale L, f '' (setInterior (S : Set L) : Set L) ⊆
        (setInterior (f '' (S : Set L)) : Set M) where
  mp hopen S := by
    let a : L := sSup {x : L | (Sublocale.openSublocale x : Set L) ⊆ (S : Set L)}
    rcases hopen a with ⟨b, hb⟩
    have hsub : (Sublocale.openSublocale b : Set M) ⊆ f '' (S : Set L) := by
      rw [← hb]
      exact Set.image_mono (setInterior_subset_of_meetSubset (MeetSubset.ofSublocale S))
    have hle : Sublocale.openSublocale b ≤ setInterior (f '' (S : Set L)) :=
      openSublocale_le_setInterior_of_subset hsub
    change f '' (Sublocale.openSublocale a : Set L) ⊆ (setInterior (f '' (S : Set L)) : Set M)
    rw [hb]
    exact SetLike.coe_subset_coe.mpr hle
  mpr h a := by
    have hsub := h (Sublocale.openSublocale a)
    rw [setInterior_openSublocale] at hsub
    let T : MeetSubset M :=
      meetSubsetImage f hf (MeetSubset.ofSublocale (Sublocale.openSublocale a))
    have hsup : (setInterior (f '' (Sublocale.openSublocale a : Set L)) : Set M) ⊆
        f '' (Sublocale.openSublocale a : Set L) :=
      setInterior_subset_of_meetSubset T
    refine ⟨sSup {b : M | (Sublocale.openSublocale b : Set M) ⊆
        f '' (Sublocale.openSublocale a : Set L)}, ?_⟩
    exact le_antisymm hsub hsup

end ImageCommutativity

/-! ### Intended-domain witnesses on `Fin 3` and open sublocale inclusions -/

section OpenSublocaleWitnesses

variable {L : Type*} [Order.Frame L]

/-- The open sublocale inclusion `Subtype.val : Sublocale.openSublocale a → L` is a localic map
with left adjoint `x ↦ ⟨a ⇨ x, _⟩`. -/
theorem isLocalicMap_coe_openSublocale (a : L) :
    IsLocalicMap (Subtype.val : ↥(Sublocale.openSublocale a) → L) := by
  let toOpen : L → ↥(Sublocale.openSublocale a) :=
    fun x ↦ ⟨a ⇨ x, Sublocale.mem_openSublocale_iff.mpr (by rw [himp_himp, inf_idem])⟩
  have hgc : GaloisConnection toOpen Subtype.val := by
    intro x s
    have hs : a ⇨ s.1 = s.1 := Sublocale.mem_openSublocale_iff.mp s.2
    change a ⇨ x ≤ s.1 ↔ x ≤ s.1
    calc a ⇨ x ≤ s.1
      _ ↔ a ⇨ x ≤ a ⇨ s.1 := by rw [hs]
      _ ↔ (a ⇨ x) ⊓ a ≤ s.1 := le_himp_iff
      _ ↔ x ⊓ a ≤ s.1 := by rw [himp_inf_self]
      _ ↔ x ≤ a ⇨ s.1 := le_himp_iff.symm
      _ ↔ x ≤ s.1 := by rw [hs]
  refine ⟨{
    toFun := toOpen
    map_inf' := fun x y ↦ by
      ext
      exact himp_inf_distrib a x y
    map_top' := by
      ext
      exact himp_top
    map_sSup' := fun S ↦ by
      rw [hgc.l_sSup, sSup_image]
  }, hgc⟩

/-- The open sublocale inclusion `Subtype.val : Sublocale.openSublocale a → L` is an open map,
sending `𝔬(u)` to `𝔬(u.1 ⊓ a)`. -/
theorem isOpenMap_coe_openSublocale (a : L) :
    IsOpenMap (Subtype.val : ↥(Sublocale.openSublocale a) → L) := by
  intro u
  refine ⟨u.1 ⊓ a, ?_⟩
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, Sublocale.mem_openSublocale_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨s, hs, rfl⟩
    have hsu : u.1 ⇨ s.1 = s.1 := congrArg Subtype.val hs
    have hsa : a ⇨ s.1 = s.1 := Sublocale.mem_openSublocale_iff.mp s.2
    rw [← himp_himp, hsa, hsu]
  · have hxa : a ⇨ x = x := by
      calc a ⇨ x
        _ = a ⇨ ((u.1 ⊓ a) ⇨ x) := by rw [hx]
        _ = (a ⊓ (u.1 ⊓ a)) ⇨ x := himp_himp a (u.1 ⊓ a) x
        _ = (u.1 ⊓ a) ⇨ x := by rw [inf_left_comm, inf_idem]
        _ = x := hx
    have hxu : u.1 ⇨ x = x := by
      calc u.1 ⇨ x
        _ = u.1 ⇨ ((u.1 ⊓ a) ⇨ x) := by rw [hx]
        _ = (u.1 ⊓ (u.1 ⊓ a)) ⇨ x := himp_himp u.1 (u.1 ⊓ a) x
        _ = (u.1 ⊓ a) ⇨ x := by rw [← inf_assoc, inf_idem]
        _ = x := hx
    refine ⟨⟨x, Sublocale.mem_openSublocale_iff.mpr hxa⟩, ?_, rfl⟩
    ext
    exact hxu

end OpenSublocaleWitnesses

section FinThreeWitnesses

/-- The identity map on the non-degenerate 3-element chain frame `Fin 3` is a localic map. -/
theorem isLocalicMap_id_fin_three : IsLocalicMap (id : Fin 3 → Fin 3) :=
  ⟨FrameHom.id (Fin 3), GaloisConnection.id⟩

/-- The identity map on the non-degenerate 3-element chain frame `Fin 3` is an open map. -/
theorem isOpenMap_id_fin_three : IsOpenMap (id : Fin 3 → Fin 3) :=
  fun a ↦ ⟨a, Set.image_id _⟩

/-- The identity map on the non-degenerate 3-element chain frame `Fin 3` is a closed map. -/
theorem isClosedMap_id_fin_three : IsClosedMap (id : Fin 3 → Fin 3) :=
  fun a ↦ ⟨a, Set.image_id _⟩

/-- On the 3-element chain frame `Fin 3`, the open sublocale inclusion
`Subtype.val : Sublocale.openSublocale (1 : Fin 3) → Fin 3` is a localic map. -/
theorem isLocalicMap_coe_openSublocale_one_fin_three :
    IsLocalicMap (Subtype.val : ↥(Sublocale.openSublocale (1 : Fin 3)) → Fin 3) :=
  isLocalicMap_coe_openSublocale 1

/-- On the 3-element chain frame `Fin 3`, the open sublocale inclusion
`Subtype.val : Sublocale.openSublocale (1 : Fin 3) → Fin 3` is an open map. -/
theorem isOpenMap_coe_openSublocale_one_fin_three :
    IsOpenMap (Subtype.val : ↥(Sublocale.openSublocale (1 : Fin 3)) → Fin 3) :=
  isOpenMap_coe_openSublocale 1

/-- On the 3-element chain frame `Fin 3`, the open sublocale inclusion
`Subtype.val : Sublocale.openSublocale (1 : Fin 3) → Fin 3` is not a closed map, witnessing that
open localic maps need not be closed. -/
theorem not_isClosedMap_coe_openSublocale_one_fin_three :
    ¬ IsClosedMap (Subtype.val : ↥(Sublocale.openSublocale (1 : Fin 3)) → Fin 3) := by
  intro hclosed
  rcases hclosed (⊥ : ↥(Sublocale.openSublocale (1 : Fin 3))) with ⟨b, hb⟩
  have h0_mem : (0 : Fin 3) ∈ Sublocale.openSublocale (1 : Fin 3) := by
    rw [Sublocale.mem_openSublocale_iff]
    decide
  have h0_img : (0 : Fin 3) ∈ Subtype.val ''
      (Sublocale.closedSublocale (⊥ : ↥(Sublocale.openSublocale (1 : Fin 3))) :
        Set ↥(Sublocale.openSublocale (1 : Fin 3))) :=
    ⟨⟨0, h0_mem⟩, Sublocale.mem_closedSublocale_iff.mpr bot_le, rfl⟩
  rw [hb, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff] at h0_img
  have hb0 : b = 0 := le_antisymm h0_img bot_le
  have h1_closed : (1 : Fin 3) ∈ (Sublocale.closedSublocale b : Set (Fin 3)) := by
    rw [hb0, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff]
    decide
  rw [← hb] at h1_closed
  rcases h1_closed with ⟨s, _, hs1⟩
  have hs2 := s.2
  rw [hs1, Sublocale.mem_openSublocale_iff] at hs2
  exact absurd hs2 (by decide)

end FinThreeWitnesses

end Papers.arxiv_2603_27330
