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
# Galois Adjunctions via Closure and Interior Operators

Formalization of Section 3 (Subsections 3.1–3.4) of Areias and Picado (`arXiv:2603.27330v1`),
characterizing meet-preserving maps, localic maps, open maps, and open localic maps between
locales via four Galois adjunctions between closed and open sublocale posets.

## Main declarations

- **Subsection 3.1 (Type I — Preservation of meets)**:
  `closedMapTo`, `closedMapFrom`, `closedSublocale_apply_le_closedMapTo`,
  `image_closedSublocale_subset_iff`, `monotone_iff_forall_image_closedSublocale_subset`,
  `setClosure_image_closedSublocale_of_monotone`,
  `closedSublocale_apply_le_iff_image_subset_of_monotone`,
  `closedSublocale_apply_subset_image_iff`, `typeI_adjunction_tfae`,
  `typeI_adjunction_tfae_of_monotone`, `typeI_adjunction_iff_preservesAllInf`,
  `typeI_adjunction_coro`, `typeI_adjunction_leftAdjoint_spec`, `isLocalicMap_iff_typeI`.
- **Subsection 3.2 (Type II — Continuity / localic maps)**:
  `preimage_bot_eq_bot_iff`, `isLocalicMap_iff_hnot_setInterior_preimage_open`,
  `setInterior_preimage_bot_eq_bot_iff`, `openMapTo`, `openMapFrom`,
  `openMapFrom_toOpenSublocales_of_isLocalicMap`, `typeII_adjunction_iff_isLocalicMap`,
  `isLocalicMap_iff_monotone_and_typeII`.
- **Subsection 3.3 (Type III — Openness)**:
  `openMapDirect`, `typeIII_adjunction_tfae`, `typeIII_adjunction_iff_isOpenMap`,
  `isOpenLocalicMap_iff_typeIII_and_typeII`.
- **Subsection 3.4 (Type IV — Open localic maps)**:
  `closedMapDirect`, `closedMapFrom_toClosedSublocales_of_preservesAllInf`,
  `openInteriorElement`, `typeIV_adjunction_tfae`, `typeIV_adjunction_iff_isOpenLocalicMap`,
  `isOpenLocalicMap_iff_typeI_and_typeIV`.

## Source correspondence

- `LocalicViaAdjunctions.tex`:
  - Section 3.1 (`lines 358–477`, `(3.1.1)`):
    `closedMapTo`, `closedMapFrom`, Remark 3.1.1 lemmas, `typeI_adjunction_tfae`,
    `typeI_adjunction_tfae_of_monotone`, `typeI_adjunction_iff_preservesAllInf`,
    `typeI_adjunction_coro`, `typeI_adjunction_leftAdjoint_spec`, `isLocalicMap_iff_typeI`.
  - Section 3.2 (`lines 533–648`):
    `preimage_bot_eq_bot_iff`, `isLocalicMap_iff_hnot_setInterior_preimage_open`,
    `setInterior_preimage_bot_eq_bot_iff`, `openMapTo`, `openMapFrom`,
    `openMapFrom_toOpenSublocales_of_isLocalicMap`, `typeII_adjunction_iff_isLocalicMap`,
    `isLocalicMap_iff_monotone_and_typeII`.
  - Section 3.3 (`lines 650–717`):
    `openMapDirect`, `typeIII_adjunction_tfae`, `typeIII_adjunction_iff_isOpenMap`,
    `isOpenLocalicMap_iff_typeIII_and_typeII`.
  - Section 3.4 (`lines 720–791`):
    `closedMapDirect`, `closedMapFrom_toClosedSublocales_of_preservesAllInf`,
    `openInteriorElement`, `typeIV_adjunction_tfae`, `typeIV_adjunction_iff_isOpenLocalicMap`,
    `isOpenLocalicMap_iff_typeI_and_typeIV`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27330

open Sublocale (closedSublocale openSublocale)

section Helpers

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

private lemma sublocale_coe_subset_coe {S T : Sublocale L} : (S : Set L) ⊆ (T : Set L) ↔ S ≤ T :=
  SetLike.coe_subset_coe

private lemma sublocale_coe_set_eq {S T : Sublocale L} : (S : Set L) = (T : Set L) ↔ S = T :=
  SetLike.coe_set_eq

private lemma closedSublocale_top : closedSublocale (⊤ : L) = ⊥ := by ext x; simp
private lemma openSublocale_top : openSublocale (⊤ : L) = ⊤ := by ext x; simp

private lemma hnot_closedSublocale (a : L) : ￢ closedSublocale a = openSublocale a :=
  (Sublocale.isCompl_closedSublocale_openSublocale a).hnot_eq

private lemma hnot_openSublocale (a : L) : ￢ openSublocale a = closedSublocale a :=
  (Sublocale.isCompl_closedSublocale_openSublocale a).symm.hnot_eq

private lemma hnot_top_eq_bot : ￢ (⊤ : Sublocale L) = ⊥ := by
  rw [← closedSublocale_top, ← openSublocale_top, hnot_openSublocale]

private lemma monotone_of_preservesAllInf {f : L → M} (hf : PreservesAllInf f) : Monotone f :=
  (galoisConnection_leftAdjoint_of_preservesAllInf hf).monotone_u

private lemma map_top_of_preservesAllInf {f : L → M} (hf : PreservesAllInf f) : f ⊤ = ⊤ :=
  (galoisConnection_leftAdjoint_of_preservesAllInf hf).u_top

private lemma le_hnot_openSublocale_of_disjoint {S : Sublocale L} {a : L}
    (h : S ⊓ openSublocale a = ⊥) : S ≤ ￢ openSublocale a := by
  calc S
    _ = S ⊓ ⊤ := (inf_top_eq S).symm
    _ = S ⊓ (closedSublocale a ⊔ openSublocale a) := by
          rw [Sublocale.closedSublocale_sup_openSublocale]
    _ = (S ⊓ closedSublocale a) ⊔ (S ⊓ openSublocale a) := inf_sup_left _ _ _
    _ ≤ closedSublocale a := by rw [h, sup_bot_eq]; exact inf_le_right
    _ = ￢ openSublocale a := (hnot_openSublocale a).symm

private lemma himp_law_of_openSublocale_subset {f : L → M} (hf : PreservesAllInf f)
    (hopen : ∀ b : M, (openSublocale (leftAdjoint f b) : Set L) ⊆
      f ⁻¹' (openSublocale b : Set M)) (a : M) (b : L) :
    f (leftAdjoint f a ⇨ b) = a ⇨ f b := by
  have hgc := galoisConnection_leftAdjoint_of_preservesAllInf hf
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, ← hgc.le_iff_le]
    calc leftAdjoint f (f (leftAdjoint f a ⇨ b) ⊓ a)
      _ ≤ leftAdjoint f (f (leftAdjoint f a ⇨ b)) ⊓ leftAdjoint f a :=
            hgc.monotone_l.map_inf_le _ _
      _ ≤ (leftAdjoint f a ⇨ b) ⊓ leftAdjoint f a := inf_le_inf_right _ (hgc.l_u_le _)
      _ ≤ b := himp_inf_le
  · have hmem : leftAdjoint f a ⇨ b ∈ openSublocale (leftAdjoint f a) :=
      Sublocale.mem_openSublocale_iff.mpr (by rw [himp_himp, inf_idem])
    have hfix : a ⇨ f (leftAdjoint f a ⇨ b) = f (leftAdjoint f a ⇨ b) :=
      Sublocale.mem_openSublocale_iff.mp (hopen a hmem)
    calc a ⇨ f b
      _ ≤ a ⇨ f (leftAdjoint f a ⇨ b) := himp_le_himp_left (hgc.monotone_u le_himp)
      _ = f (leftAdjoint f a ⇨ b) := hfix

end Helpers

/-! ### Subsection 3.1: Type I — Characterizing the preservation of meets -/

section TypeI

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Direct closed sublocale map `f_𝔠^→ : 𝔠 L → 𝔠 M` sending `A ↦ cl(f[A])`. -/
@[expose] def closedMapTo (f : L → M) (A : ClosedSublocales L) : ClosedSublocales M :=
  ⟨setClosure (f '' (A : Set L)), sInf (f '' (A : Set L)), rfl⟩

@[simp]
lemma coe_closedMapTo (f : L → M) (A : ClosedSublocales L) :
    ((closedMapTo f A : ClosedSublocales M) : Sublocale M) = setClosure (f '' (A : Set L)) := rfl

/-- Inverse closed sublocale map `f_𝔠^← : 𝔠 M → 𝔠 L` sending `B ↦ cl(f⁻¹[B])`. -/
@[expose] def closedMapFrom (f : L → M) (B : ClosedSublocales M) : ClosedSublocales L :=
  ⟨setClosure (f ⁻¹' (B : Set M)), sInf (f ⁻¹' (B : Set M)), rfl⟩

@[simp]
lemma coe_closedMapFrom (f : L → M) (B : ClosedSublocales M) :
    ((closedMapFrom f B : ClosedSublocales L) : Sublocale L) =
      setClosure (f ⁻¹' (B : Set M)) := rfl

/-- Remark 3.1.1 (first observation): `𝔠(f(a)) ≤ cl(f[𝔠(a)])` holds for every map `f` and `a`. -/
theorem closedSublocale_apply_le_closedMapTo (f : L → M) (a : L) :
    closedSublocale (f a) ≤ setClosure (f '' (closedSublocale a : Set L)) := by
  rw [setClosure_def, Sublocale.closedSublocale_le_closedSublocale_iff]
  exact sInf_le ⟨a, Sublocale.mem_closedSublocale_iff.mpr le_rfl, rfl⟩

/-- Remark 3.1.1 (second observation): `f[𝔠(a)] ⊆ 𝔠(f(a))` iff `a ≤ x → f(a) ≤ f(x)` for all `x`. -/
theorem image_closedSublocale_subset_iff (f : L → M) (a : L) :
    f '' (closedSublocale a : Set L) ⊆ (closedSublocale (f a) : Set M) ↔
      ∀ x : L, a ≤ x → f a ≤ f x := by
  rw [Set.image_subset_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · exact Sublocale.mem_closedSublocale_iff.mp (h (Sublocale.mem_closedSublocale_iff.mpr hx))
  · exact Sublocale.mem_closedSublocale_iff.mpr (h x (Sublocale.mem_closedSublocale_iff.mp hx))

/-- Remark 3.1.1 (third observation): `f` is order-preserving iff `f[𝔠(a)] ⊆ 𝔠(f(a))` for every
`a : L`. -/
theorem monotone_iff_forall_image_closedSublocale_subset (f : L → M) :
    Monotone f ↔ ∀ a : L, f '' (closedSublocale a : Set L) ⊆ (closedSublocale (f a) : Set M) :=
  ⟨fun hf a ↦ (image_closedSublocale_subset_iff f a).mpr fun _ hx ↦ hf hx,
   fun h a _ hax ↦ (image_closedSublocale_subset_iff f a).mp (h a) _ hax⟩

/-- Remark 3.1.1 (fourth observation): when `f` is order-preserving, `cl(f[𝔠(a)]) = 𝔠(f(a))`. -/
theorem setClosure_image_closedSublocale_of_monotone {f : L → M} (hf : Monotone f) (a : L) :
    setClosure (f '' (closedSublocale a : Set L)) = closedSublocale (f a) :=
  le_antisymm
    (setClosure_le_closedSublocale_iff.mpr
      ((monotone_iff_forall_image_closedSublocale_subset f).mp hf a))
    (closedSublocale_apply_le_closedMapTo f a)

/-- Equation `(3.1.1)` in Remark 3.1.1: for order-preserving `f`, `𝔠(f(a)) ≤ 𝔠(b)` iff
`f[𝔠(a)] ⊆ 𝔠(b)`. -/
theorem closedSublocale_apply_le_iff_image_subset_of_monotone {f : L → M} (hf : Monotone f)
    (a : L) (b : M) :
    closedSublocale (f a) ≤ closedSublocale b ↔
      f '' (closedSublocale a : Set L) ⊆ (closedSublocale b : Set M) := by
  rw [← setClosure_image_closedSublocale_of_monotone hf a, setClosure_le_closedSublocale_iff]

/-- Remark 3.1.1 (fifth observation): `𝔠(f(a)) ⊆ f[𝔠(a)]` iff every `y ≥ f(a)` is `f(x)` for
some `x ≥ a`. -/
theorem closedSublocale_apply_subset_image_iff (f : L → M) (a : L) :
    (closedSublocale (f a) : Set M) ⊆ f '' (closedSublocale a : Set L) ↔
      ∀ y : M, f a ≤ y → ∃ x : L, a ≤ x ∧ f x = y := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · rcases h (Sublocale.mem_closedSublocale_iff.mpr hy) with ⟨x, hx, rfl⟩
    exact ⟨x, Sublocale.mem_closedSublocale_iff.mp hx, rfl⟩
  · rcases h y (Sublocale.mem_closedSublocale_iff.mp hy) with ⟨x, hx, rfl⟩
    exact ⟨x, Sublocale.mem_closedSublocale_iff.mpr hx, rfl⟩

/-- Lemma 3.1.2 (`\label{lemadj1}`, items `(i)`–`(iv)`): equivalent conditions for
`(f_𝔠^→, f_𝔠^←)` to form a Galois connection for a plain map `f : L → M`. -/
theorem typeI_adjunction_tfae (f : L → M) :
    [ GaloisConnection (closedMapTo f) (closedMapFrom f),
      ∀ (a : L) (b : M), setClosure (f '' (closedSublocale a : Set L)) ≤ closedSublocale b ↔
        (closedSublocale a : Set L) ⊆ (setClosure (f ⁻¹' (closedSublocale b : Set M)) : Set L),
      ∀ (a : L) (b : M), f '' (closedSublocale a : Set L) ⊆ (closedSublocale b : Set M) ↔
        (closedSublocale a : Set L) ⊆ (setClosure (f ⁻¹' (closedSublocale b : Set M)) : Set L),
      ∀ (a : L) (b : M), (closedSublocale a : Set L) ⊆ f ⁻¹' (closedSublocale b : Set M) ↔
        (closedSublocale a : Set L) ⊆ (setClosure (f ⁻¹' (closedSublocale b : Set M)) : Set L)
    ].TFAE := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun hgc a b ↦ ?_, fun h A B ↦ ?_⟩
    · exact (hgc (toClosedSublocales a) (toClosedSublocales b)).trans sublocale_coe_subset_coe.symm
    · rcases A with ⟨_, a, rfl⟩; rcases B with ⟨_, b, rfl⟩
      exact (h a b).trans sublocale_coe_subset_coe
  tfae_have 2 ↔ 3 := forall₂_congr fun a b ↦ by rw [setClosure_le_closedSublocale_iff]
  tfae_have 3 ↔ 4 := forall₂_congr fun a b ↦ by rw [Set.image_subset_iff]
  tfae_finish

/-- Lemma 3.1.2 (`\label{lemadj1}`, items `(i)`–`(viii)`): when `f : L → M` is order-preserving,
the Type I adjunction conditions `(i)`–`(iv)` are also equivalent to `(v)`–`(viii)`. -/
theorem typeI_adjunction_tfae_of_monotone {f : L → M} (hf : Monotone f) :
    [ GaloisConnection (closedMapTo f) (closedMapFrom f),
      ∀ (a : L) (b : M), setClosure (f '' (closedSublocale a : Set L)) ≤ closedSublocale b ↔
        (closedSublocale a : Set L) ⊆ (setClosure (f ⁻¹' (closedSublocale b : Set M)) : Set L),
      ∀ (a : L) (b : M), f '' (closedSublocale a : Set L) ⊆ (closedSublocale b : Set M) ↔
        (closedSublocale a : Set L) ⊆ (setClosure (f ⁻¹' (closedSublocale b : Set M)) : Set L),
      ∀ (a : L) (b : M), (closedSublocale a : Set L) ⊆ f ⁻¹' (closedSublocale b : Set M) ↔
        (closedSublocale a : Set L) ⊆ (setClosure (f ⁻¹' (closedSublocale b : Set M)) : Set L),
      ∀ (a : L) (b : M), b ≤ f a ↔
        (closedSublocale a : Set L) ⊆ (setClosure (f ⁻¹' (closedSublocale b : Set M)) : Set L),
      ∀ (a : L) (b : M), b ≤ f a ↔ a ∈ setClosure (f ⁻¹' (closedSublocale b : Set M)),
      ∀ (a : L) (b : M), a ∈ f ⁻¹' (closedSublocale b : Set M) ↔
        a ∈ setClosure (f ⁻¹' (closedSublocale b : Set M)),
      ∀ (a : L) (b : M), a ∈ setClosure (f ⁻¹' (closedSublocale b : Set M)) →
        a ∈ f ⁻¹' (closedSublocale b : Set M)
    ].TFAE := by
  have h14 := typeI_adjunction_tfae f
  tfae_have 1 ↔ 2 := h14.out 1 2
  tfae_have 2 ↔ 3 := h14.out 2 3
  tfae_have 3 ↔ 4 := h14.out 3 4
  tfae_have 3 ↔ 5 := forall₂_congr fun a b ↦ by
    rw [← closedSublocale_apply_le_iff_image_subset_of_monotone hf,
      Sublocale.closedSublocale_le_closedSublocale_iff]
  tfae_have 5 ↔ 6 := forall₂_congr fun a b ↦ by
    rw [sublocale_coe_subset_coe, setClosure_def,
      Sublocale.closedSublocale_le_closedSublocale_iff, Sublocale.mem_closedSublocale_iff]
  tfae_have 6 ↔ 7 := forall₂_congr fun a b ↦ by
    rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff]
  tfae_have 7 ↔ 8 := forall₂_congr fun a b ↦
    ⟨fun h ↦ h.mpr, fun h ↦ ⟨fun ha ↦ subset_setClosure _ ha, h⟩⟩
  tfae_finish

/-- Proposition 3.1.3: for a plain map `f : L → M`, `(f_𝔠^→, f_𝔠^←)` is an
adjoint pair if and only if `f` preserves arbitrary meets. -/
theorem typeI_adjunction_iff_preservesAllInf (f : L → M) :
    GaloisConnection (closedMapTo f) (closedMapFrom f) ↔ PreservesAllInf f := by
  have h14 := (typeI_adjunction_tfae f).out 1 4
  rw [h14, preservesAllInf_iff_preimage_closedSublocale]
  refine ⟨fun h b ↦ ?_, fun h a b ↦ ?_⟩
  · refine ⟨sInf (f ⁻¹' (closedSublocale b : Set M)), le_antisymm (subset_setClosure _) ?_⟩
    exact (h (sInf (f ⁻¹' (closedSublocale b : Set M))) b).mpr Set.Subset.rfl
  · rcases h b with ⟨c, hc⟩
    rw [hc, setClosure_closedSublocale]

/-- Corollary 3.1.4 (`\label{coradj1}`, equivalence `(i) ↔ (ii) ↔ (iii)`): the Type I Galois
adjunction, preservation of arbitrary meets, and closedness of preimages of closed sublocales are
all equivalent. -/
theorem typeI_adjunction_coro (f : L → M) :
    [ GaloisConnection (closedMapTo f) (closedMapFrom f),
      PreservesAllInf f,
      ∀ b : M, ∃ a : L, f ⁻¹' (closedSublocale b : Set M) = (closedSublocale a : Set L)
    ].TFAE := by
  tfae_have 1 ↔ 2 := typeI_adjunction_iff_preservesAllInf f
  tfae_have 2 ↔ 3 := preservesAllInf_iff_preimage_closedSublocale f
  tfae_finish

/-- Corollary 3.1.4 (`\label{coradj1}`, item `(iv)`): when `(f_𝔠^→, f_𝔠^←)` is an adjoint pair,
`f` has left adjoint `leftAdjoint f` satisfying `f⁻¹[𝔠(b)] = 𝔠(f^*(b))` for all `b : M`. -/
theorem typeI_adjunction_leftAdjoint_spec {f : L → M}
    (hgc : GaloisConnection (closedMapTo f) (closedMapFrom f)) :
    GaloisConnection (leftAdjoint f) f ∧
      ∀ b : M, f ⁻¹' (closedSublocale b : Set M) = (closedSublocale (leftAdjoint f b) : Set L) := by
  have hgc' := galoisConnection_leftAdjoint_of_preservesAllInf
    ((typeI_adjunction_iff_preservesAllInf f).mp hgc)
  exact ⟨hgc', preimage_closedSublocale_of_galoisConnection hgc'⟩

/-- Theorem 3.1.5: a plain map `f : L → M` between locales is a localic map if and only if
`(1)` `(f_𝔠^→, f_𝔠^←)` is an adjoint pair, `(2)` `f_𝔠^←(𝔬) = 𝔬`, and `(3)`
`f_𝔠^←(𝔠(b))^c ⊆ f⁻¹[𝔬(b)]` for every `b : M`. -/
theorem isLocalicMap_iff_typeI (f : L → M) :
    IsLocalicMap f ↔
      GaloisConnection (closedMapTo f) (closedMapFrom f) ∧
        (closedMapFrom f (toClosedSublocales (⊤ : M)) : Sublocale L) = ⊥ ∧
        ∀ b : M,
          ((￢ (closedMapFrom f (toClosedSublocales b) : Sublocale L) : Sublocale L) : Set L) ⊆
            f ⁻¹' (openSublocale b : Set M) := by
  rw [isLocalicMap_iff_preservesAllInf_and_L1_L2, ← typeI_adjunction_iff_preservesAllInf]
  refine ⟨fun ⟨hgc, hL1, hL2⟩ ↦ ⟨hgc, ?_, ?_⟩, fun ⟨hgc, hbot, hopen⟩ ↦ ⟨hgc, ?_, ?_⟩⟩
  · have hset : f ⁻¹' (closedSublocale (⊤ : M) : Set M) = ((⊥ : Sublocale L) : Set L) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff, top_le_iff,
        Sublocale.mem_bot_iff]
      exact ⟨hL1 x, fun hx ↦ hx ▸ map_top_of_preservesAllInf
        ((typeI_adjunction_iff_preservesAllInf f).mp hgc)⟩
    rw [coe_closedMapFrom, coe_toClosedSublocales, hset, setClosure_def, Sublocale.coe_bot,
      sInf_singleton, closedSublocale_top]
  · intro b
    rw [coe_closedMapFrom, coe_toClosedSublocales,
      (typeI_adjunction_leftAdjoint_spec hgc).2 b, setClosure_closedSublocale,
      hnot_closedSublocale (leftAdjoint f b)]
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_openSublocale_iff,
      Nucleus.openNucleus_apply, hL2 b x, himp_himp, inf_idem]
  · intro a ha
    have hmem : a ∈ (closedMapFrom f (toClosedSublocales (⊤ : M)) : Sublocale L) := by
      rw [coe_closedMapFrom, coe_toClosedSublocales]
      apply subset_setClosure
      rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff, top_le_iff]
      exact ha
    rw [hbot] at hmem
    exact Sublocale.mem_bot_iff.mp hmem
  · refine himp_law_of_openSublocale_subset
      ((typeI_adjunction_iff_preservesAllInf f).mp hgc) fun b ↦ ?_
    have hb := hopen b
    rwa [coe_closedMapFrom, coe_toClosedSublocales,
      (typeI_adjunction_leftAdjoint_spec hgc).2 b, setClosure_closedSublocale,
      hnot_closedSublocale (leftAdjoint f b)] at hb

end TypeI

/-! ### Subsection 3.2: Type II — Characterizing continuity -/

section TypeII

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Lemma 3.2.3: for a meet-preserving map `f : L → M`, `f⁻¹[𝔬] = 𝔬` if and
only if `f⁻¹[𝔠(b)] ⊆ (int(f⁻¹[𝔬(b)]))^c` for every `b : M`. -/
theorem preimage_bot_eq_bot_iff {f : L → M} (hf : PreservesAllInf f) :
    f ⁻¹' ((⊥ : Sublocale M) : Set M) = ((⊥ : Sublocale L) : Set L) ↔
      ∀ b : M, f ⁻¹' (closedSublocale b : Set M) ⊆
        ((￢ setInterior (f ⁻¹' (openSublocale b : Set M)) : Sublocale L) : Set L) := by
  refine ⟨fun hbot b ↦ ?_, fun h ↦ ?_⟩
  · have hpre := preimage_closedSublocale_of_galoisConnection
      (galoisConnection_leftAdjoint_of_preservesAllInf hf) b
    rw [hpre, sublocale_coe_subset_coe]
    refine le_hnot_openSublocale_of_disjoint ?_
    ext x
    simp only [Sublocale.mem_inf, Sublocale.mem_bot_iff]
    refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨(closedSublocale _).top_mem,
      (setInterior _).top_mem⟩⟩
    have hx₂' : f x ∈ openSublocale b := setInterior_subset_of_meetSubset
      (meetSubsetPreimage f hf (MeetSubset.ofSublocale (openSublocale b))) hx₂
    have hx₁' : f x ∈ closedSublocale b := by
      rw [Sublocale.mem_closedSublocale_iff,
        ← (galoisConnection_leftAdjoint_of_preservesAllInf hf).le_iff_le]
      exact Sublocale.mem_closedSublocale_iff.mp hx₁
    have hfx : f x ∈ (⊥ : Sublocale M) := by
      rw [← Sublocale.closedSublocale_inf_openSublocale b]
      exact Sublocale.mem_inf.mpr ⟨hx₁', hx₂'⟩
    have hfx' : x ∈ f ⁻¹' ((⊥ : Sublocale M) : Set M) := hfx
    rw [hbot] at hfx'
    exact Sublocale.mem_bot_iff.mp hfx'
  · ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_bot_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ map_top_of_preservesAllInf hf⟩
    have hx' : x ∈ f ⁻¹' (closedSublocale (⊤ : M) : Set M) := by
      rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff, top_le_iff]
      exact hx
    have hmem := h ⊤ hx'
    have huniv : f ⁻¹' (openSublocale (⊤ : M) : Set M) = Set.univ := by
      rw [openSublocale_top, Sublocale.coe_top, Set.preimage_univ]
    have hint : setInterior (Set.univ : Set L) = ⊤ := by
      rw [← Sublocale.coe_top, ← openSublocale_top, setInterior_openSublocale, openSublocale_top]
    rw [huniv, hint, hnot_top_eq_bot] at hmem
    exact Sublocale.mem_bot_iff.mp hmem

/-- Proposition 3.2.4: a plain map `f : L → M` between locales is a
localic map if and only if `(int(f⁻¹[𝔬(b)]))^c = f⁻¹[𝔠(b)]` for every `b : M`. -/
theorem isLocalicMap_iff_hnot_setInterior_preimage_open (f : L → M) :
    IsLocalicMap f ↔
      ∀ b : M, ((￢ setInterior (f ⁻¹' (openSublocale b : Set M)) : Sublocale L) : Set L) =
        f ⁻¹' (closedSublocale b : Set M) := by
  refine ⟨fun hf b ↦ ?_, fun h ↦ ?_⟩
  · have hinf := isLocalicMap_preservesAllInf hf
    have hgc := isLocalicMap_galoisConnection hf
    have hbot : f ⁻¹' ((⊥ : Sublocale M) : Set M) = ((⊥ : Sublocale L) : Set L) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_bot_iff]
      exact ⟨(isLocalicMap_iff_preservesAllInf_and_L1_L2 f).mp hf |>.2.1 x,
        fun hx ↦ hx ▸ map_top_of_preservesAllInf hinf⟩
    refine subset_antisymm ?_ ((preimage_bot_eq_bot_iff hinf).mp hbot b)
    have hsub : (openSublocale (leftAdjoint f b) : Set L) ⊆
        f ⁻¹' (openSublocale b : Set M) := by
      rw [← localicPreimage_openSublocale f hf b]
      exact coe_localicPreimage_subset_of_sInfClosed
        (preimage_sInfClosed_of_preservesAllInf hinf
          (fun _ hs ↦ (openSublocale b).sInf_mem hs))
    have hle : openSublocale (leftAdjoint f b) ≤
        setInterior (f ⁻¹' (openSublocale b : Set M)) :=
      openSublocale_le_setInterior_of_subset hsub
    rw [preimage_closedSublocale_of_galoisConnection hgc b, sublocale_coe_subset_coe]
    exact (hnot_le_hnot hle).trans_eq (hnot_openSublocale (leftAdjoint f b))
  · have hinf : PreservesAllInf f := by
      rw [preservesAllInf_iff_preimage_closedSublocale]
      intro b
      refine ⟨sSup {a : L | (openSublocale a : Set L) ⊆ f ⁻¹' (openSublocale b : Set M)}, ?_⟩
      rw [← h b, setInterior_def, hnot_openSublocale]
    have hbot : f ⁻¹' ((⊥ : Sublocale M) : Set M) = ((⊥ : Sublocale L) : Set L) :=
      (preimage_bot_eq_bot_iff hinf).mpr fun b ↦ (h b).ge
    have hL1 : ∀ a : L, f a = ⊤ → a = ⊤ := by
      intro a ha
      have hmem : a ∈ f ⁻¹' ((⊥ : Sublocale M) : Set M) := by
        rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_bot_iff]; exact ha
      rw [hbot, SetLike.mem_coe, Sublocale.mem_bot_iff] at hmem
      exact hmem
    have hgc := galoisConnection_leftAdjoint_of_preservesAllInf hinf
    rw [isLocalicMap_iff_preservesAllInf_and_L1_L2]
    refine ⟨hinf, hL1, himp_law_of_openSublocale_subset hinf fun b ↦ ?_⟩
    set c := sSup {a : L | (openSublocale a : Set L) ⊆ f ⁻¹' (openSublocale b : Set M)}
    have hc_closed : closedSublocale c = closedSublocale (leftAdjoint f b) := by
      rw [← sublocale_coe_set_eq, ← hnot_openSublocale c]
      exact (h b).trans (preimage_closedSublocale_of_galoisConnection hgc b)
    have hc_eq : c = leftAdjoint f b :=
      le_antisymm (Sublocale.closedSublocale_le_closedSublocale_iff.mp hc_closed.ge)
        (Sublocale.closedSublocale_le_closedSublocale_iff.mp hc_closed.le)
    rw [← hc_eq]
    exact setInterior_subset_of_meetSubset
      (meetSubsetPreimage f hinf (MeetSubset.ofSublocale (openSublocale b)))

/-- Proposition 3.2.5: for a meet-preserving map `f : L → M`, `int(f⁻¹[𝔬]) = 𝔬` if and only if
`int(f⁻¹[𝔠(b)]) ≤ (int(f⁻¹[𝔬(b)]))^c` for every `b : M`. -/
theorem setInterior_preimage_bot_eq_bot_iff {f : L → M} (hf : PreservesAllInf f) :
    setInterior (f ⁻¹' ((⊥ : Sublocale M) : Set M)) = ⊥ ↔
      ∀ b : M, setInterior (f ⁻¹' (closedSublocale b : Set M)) ≤
        ￢ setInterior (f ⁻¹' (openSublocale b : Set M)) := by
  refine ⟨fun hbot b ↦ ?_, fun h ↦ ?_⟩
  · refine le_hnot_openSublocale_of_disjoint ?_
    have hsub : ((setInterior (f ⁻¹' (closedSublocale b : Set M)) ⊓
        setInterior (f ⁻¹' (openSublocale b : Set M)) : Sublocale L) : Set L) ⊆
          f ⁻¹' ((⊥ : Sublocale M) : Set M) := by
      intro x hx
      rcases Sublocale.mem_inf.mp hx with ⟨hx₁, hx₂⟩
      rw [Set.mem_preimage, SetLike.mem_coe, ← Sublocale.closedSublocale_inf_openSublocale b,
        Sublocale.mem_inf]
      exact ⟨setInterior_subset_of_meetSubset
          (meetSubsetPreimage f hf (MeetSubset.ofSublocale (closedSublocale b))) hx₁,
        setInterior_subset_of_meetSubset
          (meetSubsetPreimage f hf (MeetSubset.ofSublocale (openSublocale b))) hx₂⟩
    have hopen : setInterior (f ⁻¹' (closedSublocale b : Set M)) ⊓
        setInterior (f ⁻¹' (openSublocale b : Set M)) =
          openSublocale
            (sSup {a : L | (openSublocale a : Set L) ⊆ f ⁻¹' (closedSublocale b : Set M)} ⊓
             sSup {a : L | (openSublocale a : Set L) ⊆ f ⁻¹' (openSublocale b : Set M)}) := by
      rw [setInterior_def, setInterior_def, Sublocale.openSublocale_inf]
    rw [← le_bot_iff, ← hbot]
    calc setInterior (f ⁻¹' (closedSublocale b : Set M)) ⊓
          setInterior (f ⁻¹' (openSublocale b : Set M))
      _ = openSublocale
            (sSup {a : L | (openSublocale a : Set L) ⊆ f ⁻¹' (closedSublocale b : Set M)} ⊓
             sSup {a : L | (openSublocale a : Set L) ⊆ f ⁻¹' (openSublocale b : Set M)}) := hopen
      _ ≤ setInterior (f ⁻¹' ((⊥ : Sublocale M) : Set M)) :=
            openSublocale_le_setInterior_of_subset (hopen ▸ hsub)
  · have huniv : f ⁻¹' (openSublocale (⊤ : M) : Set M) = Set.univ := by
      rw [openSublocale_top, Sublocale.coe_top, Set.preimage_univ]
    have hint : setInterior (Set.univ : Set L) = ⊤ := by
      rw [← Sublocale.coe_top, ← openSublocale_top, setInterior_openSublocale, openSublocale_top]
    rw [← le_bot_iff, ← closedSublocale_top]
    calc setInterior (f ⁻¹' (closedSublocale (⊤ : M) : Set M))
      _ ≤ ￢ setInterior (f ⁻¹' (openSublocale (⊤ : M) : Set M)) := h ⊤
      _ = ⊥ := by rw [huniv, hint, hnot_top_eq_bot]

/-- Direct open sublocale map `f_𝔬^→ : 𝔬 L → 𝔬 M` sending `U ↦ (cl(f[U^c]))^c`. -/
@[expose] def openMapTo (f : L → M) (U : OpenSublocales L) : OpenSublocales M :=
  ⟨￢ setClosure (f '' ((￢ (U : Sublocale L) : Sublocale L) : Set L)),
    sInf (f '' ((￢ (U : Sublocale L) : Sublocale L) : Set L)),
    (Sublocale.isCompl_closedSublocale_openSublocale _).hnot_eq⟩

@[simp]
lemma coe_openMapTo (f : L → M) (U : OpenSublocales L) :
    ((openMapTo f U : OpenSublocales M) : Sublocale M) =
      ￢ setClosure (f '' ((￢ (U : Sublocale L) : Sublocale L) : Set L)) := rfl

/-- Inverse open sublocale map `f_𝔬^← : 𝔬 M → 𝔬 L` sending `V ↦ int(f⁻¹[V])`. -/
@[expose] def openMapFrom (f : L → M) (V : OpenSublocales M) : OpenSublocales L :=
  ⟨setInterior (f ⁻¹' (V : Set M)),
    sSup {a : L | (openSublocale a : Set L) ⊆ f ⁻¹' (V : Set M)}, rfl⟩

@[simp]
lemma coe_openMapFrom (f : L → M) (V : OpenSublocales M) :
    ((openMapFrom f V : OpenSublocales L) : Sublocale L) = setInterior (f ⁻¹' (V : Set M)) := rfl

/-- Remark 3.2.6: when `f : L → M` is a localic map, `f_𝔬^←(𝔬(b)) = 𝔬(f^*(b))` for every
`b : M`. -/
theorem openMapFrom_toOpenSublocales_of_isLocalicMap {f : L → M} (hf : IsLocalicMap f) (b : M) :
    openMapFrom f (toOpenSublocales b) = toOpenSublocales (leftAdjoint f b) := by
  apply Subtype.ext
  rw [coe_openMapFrom, coe_toOpenSublocales, coe_toOpenSublocales]
  have hsub : (openSublocale (leftAdjoint f b) : Set L) ⊆ f ⁻¹' (openSublocale b : Set M) := by
    rw [← localicPreimage_openSublocale f hf b]
    exact coe_localicPreimage_subset_of_sInfClosed
      (preimage_sInfClosed_of_preservesAllInf (isLocalicMap_preservesAllInf hf)
        (fun _ hs ↦ (openSublocale b).sInf_mem hs))
  refine le_antisymm ?_ (openSublocale_le_setInterior_of_subset hsub)
  rw [← localicPreimage_openSublocale f hf b]
  exact le_localicPreimage_of_subset (setInterior_subset_of_meetSubset
    (meetSubsetPreimage f (isLocalicMap_preservesAllInf hf)
      (MeetSubset.ofSublocale (openSublocale b))))

/-- Theorem 3.2.7: for an order-preserving map `f : L → M` between locales,
`(f_𝔬^←, f_𝔬^→)` is an adjoint pair if and only if `f` is a localic map. -/
theorem typeII_adjunction_iff_isLocalicMap {f : L → M} (hf : Monotone f) :
    GaloisConnection (openMapFrom f) (openMapTo f) ↔ IsLocalicMap f := by
  rw [isLocalicMap_iff_hnot_setInterior_preimage_open]
  have hstep : ∀ (a : L) (b : M),
      (openMapFrom f (toOpenSublocales b) ≤ toOpenSublocales a ↔
        toOpenSublocales b ≤ openMapTo f (toOpenSublocales a)) ↔
      (a ∈ ((￢ setInterior (f ⁻¹' (openSublocale b : Set M)) : Sublocale L) : Set L) ↔
        a ∈ f ⁻¹' (closedSublocale b : Set M)) := by
    intro a b
    have hlhs : openMapFrom f (toOpenSublocales b) ≤ toOpenSublocales a ↔
        a ∈ ((￢ setInterior (f ⁻¹' (openSublocale b : Set M)) : Sublocale L) : Set L) := by
      rw [← Subtype.coe_le_coe, coe_openMapFrom, coe_toOpenSublocales, coe_toOpenSublocales,
        setInterior_def, Sublocale.openSublocale_le_openSublocale_iff,
        ← Sublocale.closedSublocale_le_closedSublocale_iff,
        Sublocale.closedSublocale_le_closedSublocale_iff, ← Sublocale.mem_closedSublocale_iff,
        ← hnot_openSublocale, ← setInterior_def]
      rfl
    have hrhs : toOpenSublocales b ≤ openMapTo f (toOpenSublocales a) ↔
        a ∈ f ⁻¹' (closedSublocale b : Set M) := by
      rw [← Subtype.coe_le_coe, coe_openMapTo, coe_toOpenSublocales, coe_toOpenSublocales,
        hnot_openSublocale a, setClosure_def, hnot_closedSublocale,
        Sublocale.openSublocale_le_openSublocale_iff,
        ← Sublocale.closedSublocale_le_closedSublocale_iff, ← setClosure_def,
        setClosure_le_closedSublocale_iff,
        ← closedSublocale_apply_le_iff_image_subset_of_monotone hf,
        Sublocale.closedSublocale_le_closedSublocale_iff, ← Sublocale.mem_closedSublocale_iff]
      rfl
    rw [hlhs, hrhs]
  refine ⟨fun hgc b ↦ Set.ext fun a ↦ (hstep a b).mp (hgc _ _), fun h U V ↦ ?_⟩
  rcases U with ⟨_, b, rfl⟩; rcases V with ⟨_, a, rfl⟩
  exact (hstep a b).mpr (by rw [h b])

/-- Corollary 3.2.8: a plain map `f : L → M` between locales is a localic map if and only if
`f` is order-preserving and `(f_𝔬^←, f_𝔬^→)` is an adjoint pair. -/
theorem isLocalicMap_iff_monotone_and_typeII (f : L → M) :
    IsLocalicMap f ↔ Monotone f ∧ GaloisConnection (openMapFrom f) (openMapTo f) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hf, hgc⟩ ↦ (typeII_adjunction_iff_isLocalicMap hf).mp hgc⟩
  have hmono := monotone_of_preservesAllInf (isLocalicMap_preservesAllInf hf)
  exact ⟨hmono, (typeII_adjunction_iff_isLocalicMap hmono).mpr hf⟩

end TypeII

/-! ### Subsection 3.3: Type III — Characterizing openness -/

section TypeIII

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Direct open sublocale map `f_𝔬^⇒ : 𝔬 L → 𝔬 M` sending `U ↦ int(f[U])`. -/
@[expose] def openMapDirect (f : L → M) (U : OpenSublocales L) : OpenSublocales M :=
  ⟨setInterior (f '' (U : Set L)),
    sSup {b : M | (openSublocale b : Set M) ⊆ f '' (U : Set L)}, rfl⟩

@[simp]
lemma coe_openMapDirect (f : L → M) (U : OpenSublocales L) :
    ((openMapDirect f U : OpenSublocales M) : Sublocale M) = setInterior (f '' (U : Set L)) := rfl

/-- Lemma 3.3.1: equivalent conditions for `(f_𝔬^⇒, f_𝔬^←)` to be an adjoint
pair when `f : L → M` preserves arbitrary meets. -/
theorem typeIII_adjunction_tfae {f : L → M} (hf : PreservesAllInf f) :
    [ GaloisConnection (openMapDirect f) (openMapFrom f),
      ∀ (a : L) (b : M), setInterior (f '' (openSublocale a : Set L)) ≤ openSublocale b ↔
        (openSublocale a : Set L) ⊆ (setInterior (f ⁻¹' (openSublocale b : Set M)) : Set L),
      ∀ (a : L) (b : M), setInterior (f '' (openSublocale a : Set L)) ≤ openSublocale b ↔
        (openSublocale a : Set L) ⊆ f ⁻¹' (openSublocale b : Set M),
      ∀ (a : L) (b : M), setInterior (f '' (openSublocale a : Set L)) ≤ openSublocale b ↔
        f '' (openSublocale a : Set L) ⊆ (openSublocale b : Set M)
    ].TFAE := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun hgc a b ↦ ?_, fun h U V ↦ ?_⟩
    · exact (hgc (toOpenSublocales a) (toOpenSublocales b)).trans sublocale_coe_subset_coe.symm
    · rcases U with ⟨_, a, rfl⟩; rcases V with ⟨_, b, rfl⟩
      exact (h a b).trans sublocale_coe_subset_coe
  tfae_have 2 ↔ 3 := forall₂_congr fun a b ↦ by
    have h := openSublocale_subset_iff_le_setInterior_of_meetSubset
      (meetSubsetPreimage f hf (MeetSubset.ofSublocale (openSublocale b))) a
    rw [sublocale_coe_subset_coe]
    exact ⟨fun h1 ↦ h1.trans h.symm, fun h1 ↦ h1.trans h⟩
  tfae_have 3 ↔ 4 := forall₂_congr fun a b ↦ by rw [Set.image_subset_iff]
  tfae_finish

/-- Theorem 3.3.2: for a meet-preserving map `f : L → M`, `(f_𝔬^⇒, f_𝔬^←)`
is an adjunction if and only if `f` is an open map. -/
theorem typeIII_adjunction_iff_isOpenMap {f : L → M} (hf : PreservesAllInf f) :
    GaloisConnection (openMapDirect f) (openMapFrom f) ↔ IsOpenMap f := by
  have h14 := (typeIII_adjunction_tfae hf).out 1 4
  rw [h14]
  refine ⟨fun h a ↦ ?_, fun h a b ↦ ?_⟩
  · set b := sSup {c : M | (openSublocale c : Set M) ⊆ f '' (openSublocale a : Set L)}
    have hint : setInterior (f '' (openSublocale a : Set L)) = openSublocale b := rfl
    refine ⟨b, subset_antisymm ((h a b).mp (hint ▸ le_rfl)) ?_⟩
    rw [← hint]
    exact setInterior_subset_of_meetSubset
      (meetSubsetImage f hf (MeetSubset.ofSublocale (openSublocale a)))
  · rcases h a with ⟨c, hc⟩
    rw [hc, setInterior_openSublocale, sublocale_coe_subset_coe]

/-- Corollary 3.3.3: an order-preserving map `f : L → M` is an open localic map if and only if
`f_𝔬^⇒ ⊣ f_𝔬^← ⊣ f_𝔬^→`. -/
theorem isOpenLocalicMap_iff_typeIII_and_typeII {f : L → M} (hf : Monotone f) :
    IsOpenMap f ∧ IsLocalicMap f ↔
      GaloisConnection (openMapDirect f) (openMapFrom f) ∧
        GaloisConnection (openMapFrom f) (openMapTo f) := by
  refine ⟨fun ⟨hopen, hloc⟩ ↦ ?_, fun ⟨hIII, hII⟩ ↦ ?_⟩
  · exact ⟨(typeIII_adjunction_iff_isOpenMap (isLocalicMap_preservesAllInf hloc)).mpr hopen,
      (typeII_adjunction_iff_isLocalicMap hf).mpr hloc⟩
  · have hloc := (typeII_adjunction_iff_isLocalicMap hf).mp hII
    exact ⟨(typeIII_adjunction_iff_isOpenMap (isLocalicMap_preservesAllInf hloc)).mp hIII, hloc⟩

end TypeIII

/-! ### Subsection 3.4: Type IV — Characterizing openness combined with continuity -/

section TypeIV

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- Direct closed sublocale map `f_𝔠^⇒ : 𝔠 L → 𝔠 M` sending `A ↦ (int(f[A^c]))^c`. -/
@[expose] def closedMapDirect (f : L → M) (A : ClosedSublocales L) : ClosedSublocales M :=
  ⟨￢ setInterior (f '' ((￢ (A : Sublocale L) : Sublocale L) : Set L)),
    sSup {b : M | (openSublocale b : Set M) ⊆
      f '' ((￢ (A : Sublocale L) : Sublocale L) : Set L)},
    (Sublocale.isCompl_closedSublocale_openSublocale _).symm.hnot_eq⟩

@[simp]
lemma coe_closedMapDirect (f : L → M) (A : ClosedSublocales L) :
    ((closedMapDirect f A : ClosedSublocales M) : Sublocale M) =
      ￢ setInterior (f '' ((￢ (A : Sublocale L) : Sublocale L) : Set L)) := rfl

/-- Remark 3.4.1: when `f : L → M` preserves arbitrary meets, `f_𝔠^←(𝔠(b)) = 𝔠(f^*(b))` for
every `b : M`. -/
theorem closedMapFrom_toClosedSublocales_of_preservesAllInf {f : L → M} (hf : PreservesAllInf f)
    (b : M) :
    closedMapFrom f (toClosedSublocales b) = toClosedSublocales (leftAdjoint f b) := by
  apply Subtype.ext
  rw [coe_closedMapFrom, coe_toClosedSublocales, coe_toClosedSublocales,
    preimage_closedSublocale_of_galoisConnection
      (galoisConnection_leftAdjoint_of_preservesAllInf hf) b,
    setClosure_closedSublocale]

/-- The element `φ(a) ∈ M` characterized by `int(f[𝔬(a)]) = 𝔬(φ(a))`, i.e.,
`(int(f[𝔬(a)]))^c = 𝔠(φ(a))`. -/
@[expose] noncomputable def openInteriorElement (f : L → M) (a : L) : M :=
  sSup {b : M | (openSublocale b : Set M) ⊆ f '' (openSublocale a : Set L)}

lemma setInterior_image_openSublocale_eq (f : L → M) (a : L) :
    setInterior (f '' (openSublocale a : Set L)) = openSublocale (openInteriorElement f a) := rfl

lemma hnot_setInterior_image_openSublocale_eq (f : L → M) (a : L) :
    ￢ setInterior (f '' (openSublocale a : Set L)) =
      closedSublocale (openInteriorElement f a) :=
  hnot_openSublocale (openInteriorElement f a)

/-- Lemma 3.4.2: equivalent conditions for `(f_𝔠^←, f_𝔠^⇒)` to be an
adjunction when `f : L → M` preserves arbitrary meets. -/
theorem typeIV_adjunction_tfae {f : L → M} (hf : PreservesAllInf f) :
    [ GaloisConnection (closedMapFrom f) (closedMapDirect f),
      ∀ (a : L) (b : M),
        setClosure (f ⁻¹' (closedSublocale b : Set M)) ≤ closedSublocale a ↔
          closedSublocale b ≤ ￢ setInterior (f '' (openSublocale a : Set L)),
      ∀ (a : L) (b : M),
        closedSublocale (leftAdjoint f b) ≤ closedSublocale a ↔
          closedSublocale b ≤ closedSublocale (openInteriorElement f a),
      ∀ (a : L) (b : M), a ≤ leftAdjoint f b ↔ openInteriorElement f a ≤ b
    ].TFAE := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun hgc a b ↦ ?_, fun h B A ↦ ?_⟩
    · have h0 := hgc (toClosedSublocales b) (toClosedSublocales a)
      rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, coe_closedMapFrom, coe_closedMapDirect,
        coe_toClosedSublocales, coe_toClosedSublocales, hnot_closedSublocale a] at h0
      exact h0
    · rcases B with ⟨_, b, rfl⟩; rcases A with ⟨_, a, rfl⟩
      rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, coe_closedMapFrom, coe_closedMapDirect,
        hnot_closedSublocale a]
      exact h a b
  tfae_have 2 ↔ 3 := forall₂_congr fun a b ↦ by
    have hfrom := congrArg Subtype.val (closedMapFrom_toClosedSublocales_of_preservesAllInf hf b)
    rw [coe_closedMapFrom, coe_toClosedSublocales, coe_toClosedSublocales] at hfrom
    rw [hfrom, hnot_setInterior_image_openSublocale_eq]
  tfae_have 3 ↔ 4 := forall₂_congr fun a b ↦ by
    rw [Sublocale.closedSublocale_le_closedSublocale_iff,
      Sublocale.closedSublocale_le_closedSublocale_iff]
  tfae_finish

/-- Theorem 3.4.3: for a meet-preserving map `f : L → M`, `(f_𝔠^←, f_𝔠^⇒)`
is an adjunction if and only if `f` is an open localic map. -/
theorem typeIV_adjunction_iff_isOpenLocalicMap {f : L → M} (hf : PreservesAllInf f) :
    GaloisConnection (closedMapFrom f) (closedMapDirect f) ↔ IsOpenMap f ∧ IsLocalicMap f := by
  refine ⟨fun hgc ↦ ?_, fun ⟨hopen, hloc⟩ ↦ ?_⟩
  · have h4 : ∀ (a : L) (b : M), a ≤ leftAdjoint f b ↔ openInteriorElement f a ≤ b :=
      ((typeIV_adjunction_tfae hf).out 1 4).mp hgc
    have hgc_phi : GaloisConnection (openInteriorElement f) (leftAdjoint f) :=
      fun a b ↦ (h4 a b).symm
    have hcond2 := ((typeIV_adjunction_tfae hf).out 1 2).mp hgc
    have hL1 : ∀ a : L, f a = ⊤ → a = ⊤ := by
      intro a ha
      have htop_le : setClosure (f ⁻¹' (closedSublocale (⊤ : M) : Set M)) ≤
          closedSublocale (⊤ : L) :=
        (hcond2 ⊤ ⊤).mpr (closedSublocale_top (L := M) ▸ bot_le)
      have hmem : a ∈ closedSublocale (⊤ : L) := by
        apply htop_le
        apply subset_setClosure
        rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff, top_le_iff]
        exact ha
      exact top_le_iff.mp (Sublocale.mem_closedSublocale_iff.mp hmem)
    have hgc_f := galoisConnection_leftAdjoint_of_preservesAllInf hf
    have hL2 : ∀ (a : M) (b : L), f (leftAdjoint f a ⇨ b) = a ⇨ f b := by
      intro a b
      refine le_antisymm ?_ ?_
      · rw [le_himp_iff, ← hgc_f.le_iff_le, hgc_phi.u_inf]
        exact (inf_le_inf_right _ (hgc_f.l_u_le _)).trans himp_inf_le
      · rw [← hgc_f.le_iff_le, le_himp_iff, ← hgc_phi.u_inf]
        exact (hgc_phi.monotone_u himp_inf_le).trans (hgc_f.l_u_le b)
    have hloc : IsLocalicMap f :=
      (isLocalicMap_iff_preservesAllInf_and_L1_L2 f).mpr ⟨hf, hL1, hL2⟩
    refine ⟨?_, hloc⟩
    have hIII14 := (typeIII_adjunction_tfae hf).out 1 4
    rw [← typeIII_adjunction_iff_isOpenMap hf, hIII14]
    intro a b
    have h1 : setInterior (f '' (openSublocale a : Set L)) ≤ openSublocale b ↔
        closedSublocale b ≤ ￢ setInterior (f '' (openSublocale a : Set L)) := by
      rw [setInterior_image_openSublocale_eq, hnot_openSublocale,
        Sublocale.openSublocale_le_openSublocale_iff,
        Sublocale.closedSublocale_le_closedSublocale_iff]
    have h2 : setClosure (f ⁻¹' (closedSublocale b : Set M)) ≤ closedSublocale a ↔
        f '' (openSublocale a : Set L) ⊆ (openSublocale b : Set M) := by
      have hfrom := congrArg Subtype.val (closedMapFrom_toClosedSublocales_of_preservesAllInf hf b)
      rw [coe_closedMapFrom, coe_toClosedSublocales, coe_toClosedSublocales] at hfrom
      rw [hfrom, Sublocale.closedSublocale_le_closedSublocale_iff,
        ← Sublocale.openSublocale_le_openSublocale_iff, ← localicPreimage_openSublocale f hloc b,
        (localicImage_gc_localicPreimage f hloc _ _).symm,
        ← sublocale_coe_subset_coe (S := localicImage f hloc (openSublocale a))
          (T := openSublocale b), coe_localicImage]
    rw [h1, ← hcond2 a b, h2]
  · have hIV12 := (typeIV_adjunction_tfae hf).out 1 2
    rw [hIV12]
    have hIII := ((typeIII_adjunction_tfae hf).out 1 2).mp
      ((typeIII_adjunction_iff_isOpenMap hf).mpr hopen)
    have hpre_open := (isLocalicMap_iff_hnot_setInterior_preimage_open f).mp hloc
    intro a b
    have h1 : setClosure (f ⁻¹' (closedSublocale b : Set M)) ≤ closedSublocale a ↔
        (openSublocale a : Set L) ⊆ (setInterior (f ⁻¹' (openSublocale b : Set M)) : Set L) := by
      have hfrom := congrArg Subtype.val (closedMapFrom_toClosedSublocales_of_preservesAllInf hf b)
      rw [coe_closedMapFrom, coe_toClosedSublocales, coe_toClosedSublocales] at hfrom
      have hpre_cl := preimage_closedSublocale_of_galoisConnection
        (galoisConnection_leftAdjoint_of_preservesAllInf hf) b
      have hsub_eq : ￢ setInterior (f ⁻¹' (openSublocale b : Set M)) =
          closedSublocale (leftAdjoint f b) := by
        rw [← sublocale_coe_set_eq, hpre_open b, hpre_cl]
      rw [hfrom, ← hsub_eq, setInterior_def, hnot_openSublocale,
        Sublocale.closedSublocale_le_closedSublocale_iff,
        ← Sublocale.openSublocale_le_openSublocale_iff, ← setInterior_def,
        sublocale_coe_subset_coe]
    have h2 : setInterior (f '' (openSublocale a : Set L)) ≤ openSublocale b ↔
        closedSublocale b ≤ ￢ setInterior (f '' (openSublocale a : Set L)) := by
      rw [setInterior_image_openSublocale_eq, hnot_openSublocale,
        Sublocale.openSublocale_le_openSublocale_iff,
        Sublocale.closedSublocale_le_closedSublocale_iff]
    rw [h1, ← hIII a b, h2]

/-- Corollary 3.4.4: a plain map `f : L → M` between locales is an open localic map if and only if
`f_𝔠^→ ⊣ f_𝔠^← ⊣ f_𝔠^⇒`. -/
theorem isOpenLocalicMap_iff_typeI_and_typeIV (f : L → M) :
    IsOpenMap f ∧ IsLocalicMap f ↔
      GaloisConnection (closedMapTo f) (closedMapFrom f) ∧
        GaloisConnection (closedMapFrom f) (closedMapDirect f) := by
  refine ⟨fun ⟨hopen, hloc⟩ ↦ ?_, fun ⟨hI, hIV⟩ ↦ ?_⟩
  · have hinf := isLocalicMap_preservesAllInf hloc
    exact ⟨(typeI_adjunction_iff_preservesAllInf f).mpr hinf,
      (typeIV_adjunction_iff_isOpenLocalicMap hinf).mpr ⟨hopen, hloc⟩⟩
  · have hinf := (typeI_adjunction_iff_preservesAllInf f).mp hI
    exact (typeIV_adjunction_iff_isOpenLocalicMap hinf).mp hIV

end TypeIV

end Papers.arxiv_2603_27330
