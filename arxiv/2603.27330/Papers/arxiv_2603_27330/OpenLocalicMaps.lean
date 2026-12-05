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

public import Papers.arxiv_2603_27330.SublocaleOperators
public import PaperLib.Order.Frame.Regular
public import Mathlib.Tactic.TFAE

/-!
# Open Localic Maps and the Joyal–Tierney Open Mapping Theorem

Formalization of Section 4 ("Open localic maps revisited") of Areias and Picado
(`arXiv:2603.27330v1`), giving a direct sublocale-theoretic proof of the Joyal–Tierney open
mapping theorem, its adjoint-factorization and subfit-locale remarks, and the hull property for
images of sublocales under the left adjoint `f^*`.

## Main declarations

- `image_coe_openSublocale_inf_openSublocale_leftAdjoint`,
  `localicImage_openSublocale_inf_openSublocale_leftAdjoint`: Lemma 4.1, the
  Frobenius-type intersection formula `f[𝔬(a) ∩ 𝔬(f^*(b))] = f[𝔬(a)] ∩ 𝔬(b)` for a localic map `f`.
- `IsCompleteHeytingHom`, `isCompleteHeytingHom_leftAdjoint_iff`, `openLowerAdjoint`,
  `image_openSublocale_eq_openSublocale_openLowerAdjoint`,
  `localicImage_openSublocale_eq_openSublocale_openLowerAdjoint`: complete Heyting homomorphism
  predicate and canonical lower adjoint `f_!(a) = ⋁ {b ∈ M | 𝔬(b) ⊆ f[𝔬(a)]}`.
- `joyal_tierney_open_mapping_tfae`: Theorem 4.2, the Joyal–Tierney open
  mapping theorem characterizing openness of a localic map `f : L → M` via complete Heyting
  preservation of `f^*`, Frobenius reciprocity for `f_! ⊣ f^*`, and the Heyting–adjoint identity
  `f(a ⇨ f^*(b)) = f_!(a) ⇨ b`.
- `galoisConnection_leftAdjoint_iff_forall_exists_least_open_factor`,
  `isOpenMap_iff_preservesAllInf_leftAdjoint_of_isSubfitFrame`: Remarks 4.3,
  characterizing left adjoints to `f^*` via smallest open factorizations and showing that for
  subfit `M`, openness of `f` reduces to `f^*` preserving arbitrary infima.
- `leastSublocaleContaining`, `leastSublocaleContaining_leftAdjoint_image_le_localicPreimage`:
  Proposition 4.4, showing that for an open localic map `f : L → M` and
  `T : Sublocale M`, the least sublocale of `L` containing `f^*[T]` is contained in `f⁻¹[T]` and
  hence in `f_{-1}[T]`.

## Source correspondence

- `LocalicViaAdjunctions.tex`:
  - Section 4 (`lines 801–811`):
    `image_coe_openSublocale_inf_openSublocale_leftAdjoint`,
    `localicImage_openSublocale_inf_openSublocale_leftAdjoint`.
  - Section 4 (`lines 815–877`): `IsCompleteHeytingHom`,
    `isCompleteHeytingHom_leftAdjoint_iff`, `openLowerAdjoint`,
    `image_openSublocale_eq_openSublocale_openLowerAdjoint`,
    `localicImage_openSublocale_eq_openSublocale_openLowerAdjoint`,
    `joyal_tierney_open_mapping_tfae`.
  - Section 4 (`lines 879–918`):
    `galoisConnection_leftAdjoint_iff_forall_exists_least_open_factor`,
    `isOpenMap_iff_preservesAllInf_leftAdjoint_of_isSubfitFrame`.
  - Section 4 (`lines 923–934`): `leastSublocaleContaining`,
    `leastSublocaleContaining_leftAdjoint_image_le_localicPreimage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27330

section OpenLocalicMaps

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-! ### Lemma 4.1: Open-sublocale intersection image identity -/

/-- Set-level form of Lemma 4.1: for a localic map `f : L → M` with left adjoint
`f^* = leftAdjoint f`, `f[𝔬(a) ∩ 𝔬(f^*(b))] = f[𝔬(a)] ∩ 𝔬(b)` for all `a : L` and `b : M`. -/
theorem image_coe_openSublocale_inf_openSublocale_leftAdjoint {f : L → M} (hf : IsLocalicMap f)
    (a : L) (b : M) :
    f '' ((Sublocale.openSublocale a ⊓ Sublocale.openSublocale (leftAdjoint f b) :
      Sublocale L) : Set L) =
      f '' (Sublocale.openSublocale a : Set L) ∩ (Sublocale.openSublocale b : Set M) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Sublocale.mem_inf, Sublocale.mem_openSublocale_iff,
    Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
    refine ⟨⟨x, hxa, rfl⟩, ?_⟩
    have hle : localicImage f hf (Sublocale.openSublocale (leftAdjoint f b)) ≤
        Sublocale.openSublocale b :=
      (localicImage_gc_localicPreimage f hf _ _).mpr
        (le_of_eq (localicPreimage_openSublocale f hf b).symm)
    exact Sublocale.mem_openSublocale_iff.mp (hle ⟨x, Sublocale.mem_openSublocale_iff.mpr hxb, rfl⟩)
  · rintro ⟨⟨x, hxa, rfl⟩, hyb⟩
    have hL2 := (isLocalicMap_iff_preservesAllInf_and_L1_L2 f).mp hf |>.2.2 b x
    refine ⟨leftAdjoint f b ⇨ x, ⟨?_, ?_⟩, hL2.trans hyb⟩
    · calc a ⇨ (leftAdjoint f b ⇨ x)
        _ = (a ⊓ leftAdjoint f b) ⇨ x := himp_himp a (leftAdjoint f b) x
        _ = (leftAdjoint f b ⊓ a) ⇨ x := by rw [inf_comm]
        _ = leftAdjoint f b ⇨ (a ⇨ x) := (himp_himp (leftAdjoint f b) a x).symm
        _ = leftAdjoint f b ⇨ x := by rw [hxa]
    · calc leftAdjoint f b ⇨ (leftAdjoint f b ⇨ x)
        _ = (leftAdjoint f b ⊓ leftAdjoint f b) ⇨ x := himp_himp _ _ _
        _ = leftAdjoint f b ⇨ x := by rw [inf_idem]

/-- Sublocale-level form of Lemma 4.1: for a localic map `f : L → M`,
`localicImage f hf (𝔬(a) ⊓ 𝔬(f^*(b))) = localicImage f hf (𝔬(a)) ⊓ 𝔬(b)`. -/
theorem localicImage_openSublocale_inf_openSublocale_leftAdjoint {f : L → M} (hf : IsLocalicMap f)
    (a : L) (b : M) :
    localicImage f hf (Sublocale.openSublocale a ⊓ Sublocale.openSublocale (leftAdjoint f b)) =
      localicImage f hf (Sublocale.openSublocale a) ⊓ Sublocale.openSublocale b := by
  apply SetLike.coe_injective
  calc ((localicImage f hf (Sublocale.openSublocale a ⊓
          Sublocale.openSublocale (leftAdjoint f b)) : Sublocale M) : Set M)
    _ = f '' ((Sublocale.openSublocale a ⊓
          Sublocale.openSublocale (leftAdjoint f b) : Sublocale L) : Set L) := rfl
    _ = f '' (Sublocale.openSublocale a : Set L) ∩ (Sublocale.openSublocale b : Set M) :=
        image_coe_openSublocale_inf_openSublocale_leftAdjoint hf a b
    _ = ((localicImage f hf (Sublocale.openSublocale a) : Sublocale M) : Set M) ∩
          (Sublocale.openSublocale b : Set M) := by rw [coe_localicImage]
    _ = ((localicImage f hf (Sublocale.openSublocale a) ⊓
          Sublocale.openSublocale b : Sublocale M) : Set M) :=
        (Sublocale.coe_inf_set _ _).symm

/-! ### Complete Heyting homomorphisms and lower adjoint `f_!` -/

/-- A map `h : M → L` between frames is a *complete Heyting homomorphism* if it preserves
arbitrary suprema, arbitrary infima, and the Heyting implication `⇨`. -/
@[expose] def IsCompleteHeytingHom (h : M → L) : Prop :=
  (∀ S : Set M, h (sSup S) = sSup (h '' S)) ∧
    (∀ S : Set M, h (sInf S) = sInf (h '' S)) ∧
    (∀ b c : M, h (b ⇨ c) = h b ⇨ h c)

/-- Definitional formula for `IsCompleteHeytingHom`. -/
lemma isCompleteHeytingHom_def (h : M → L) :
    IsCompleteHeytingHom h =
      ((∀ S : Set M, h (sSup S) = sSup (h '' S)) ∧
        (∀ S : Set M, h (sInf S) = sInf (h '' S)) ∧
        (∀ b c : M, h (b ⇨ c) = h b ⇨ h c)) := rfl

@[simp]
lemma isCompleteHeytingHom_iff {h : M → L} :
    IsCompleteHeytingHom h ↔
      (∀ S : Set M, h (sSup S) = sSup (h '' S)) ∧
        (∀ S : Set M, h (sInf S) = sInf (h '' S)) ∧
        (∀ b c : M, h (b ⇨ c) = h b ⇨ h c) := Iff.rfl

/-- For a localic map `f : L → M`, `leftAdjoint f` automatically preserves arbitrary suprema, so
`IsCompleteHeytingHom (leftAdjoint f)` holds if and only if `leftAdjoint f` preserves arbitrary
infima and the Heyting operation. -/
theorem isCompleteHeytingHom_leftAdjoint_iff {f : L → M} (hf : IsLocalicMap f) :
    IsCompleteHeytingHom (leftAdjoint f) ↔
      PreservesAllInf (leftAdjoint f) ∧
        ∀ b c : M, leftAdjoint f (b ⇨ c) = leftAdjoint f b ⇨ leftAdjoint f c :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩,
    fun ⟨hinf, hhimp⟩ ↦ ⟨fun S ↦ map_sSup (leftAdjointFrameHom f hf) S, hinf, hhimp⟩⟩

/-- Canonical candidate lower adjoint `f_! : L → M` of `leftAdjoint f` on open sublocales, defined
by `f_!(a) = ⋁ {b ∈ M | 𝔬(b) ⊆ f[𝔬(a)]}`. -/
@[expose] noncomputable def openLowerAdjoint (f : L → M) (a : L) : M :=
  sSup {b : M | (Sublocale.openSublocale b : Set M) ⊆ f '' (Sublocale.openSublocale a : Set L)}

/-- Definitional formula for `openLowerAdjoint`. -/
lemma openLowerAdjoint_def (f : L → M) (a : L) :
    openLowerAdjoint f a =
      sSup {b : M | (Sublocale.openSublocale b : Set M) ⊆
        f '' (Sublocale.openSublocale a : Set L)} := rfl

/-- When `f : L → M` is an open map, `f[𝔬(a)] = 𝔬(openLowerAdjoint f a)` for every `a : L`. -/
theorem image_openSublocale_eq_openSublocale_openLowerAdjoint {f : L → M} (hopen : IsOpenMap f)
    (a : L) :
    f '' (Sublocale.openSublocale a : Set L) =
      (Sublocale.openSublocale (openLowerAdjoint f a) : Set M) := by
  rcases hopen a with ⟨b₀, hb₀⟩
  have heq : openLowerAdjoint f a = b₀ := by
    refine le_antisymm (sSup_le fun b hb ↦ ?_) (le_sSup (hb₀.symm.subset))
    rw [hb₀] at hb
    exact Sublocale.openSublocale_le_openSublocale_iff.mp (SetLike.coe_subset_coe.mp hb)
  rwa [heq]

/-- Sublocale-level image formula for an open localic map `f : L → M`:
`localicImage f hf (𝔬(a)) = 𝔬(openLowerAdjoint f a)` for every `a : L`. -/
theorem localicImage_openSublocale_eq_openSublocale_openLowerAdjoint {f : L → M}
    (hf : IsLocalicMap f) (hopen : IsOpenMap f) (a : L) :
    localicImage f hf (Sublocale.openSublocale a) =
      Sublocale.openSublocale (openLowerAdjoint f a) :=
  SetLike.coe_injective (image_openSublocale_eq_openSublocale_openLowerAdjoint hopen a)

/-! ### Theorem 4.2: Joyal–Tierney Open Mapping Theorem -/

/-- **Joyal–Tierney Open Mapping Theorem**: for a localic map `f : L → M`,
the following are equivalent:
1. `f` is open (`IsOpenMap f`);
2. `leftAdjoint f : M → L` is a complete Heyting homomorphism;
3. `leftAdjoint f` admits a left adjoint `f_! : L → M` satisfying the Frobenius reciprocity
   identity `f_!(a ⊓ leftAdjoint f b) = f_!(a) ⊓ b` for all `a : L` and `b : M`;
4. `leftAdjoint f` admits a left adjoint `f_! : L → M` satisfying
   `f(a ⇨ leftAdjoint f b) = f_!(a) ⇨ b` for all `a : L` and `b : M`. -/
theorem joyal_tierney_open_mapping_tfae {f : L → M} (hf : IsLocalicMap f) :
    [IsOpenMap f,
     IsCompleteHeytingHom (leftAdjoint f),
     ∃ f_bang : L → M, GaloisConnection f_bang (leftAdjoint f) ∧
       ∀ (a : L) (b : M), f_bang (a ⊓ leftAdjoint f b) = f_bang a ⊓ b,
     ∃ f_bang : L → M, GaloisConnection f_bang (leftAdjoint f) ∧
       ∀ (a : L) (b : M), f (a ⇨ leftAdjoint f b) = f_bang a ⇨ b].TFAE := by
  have hgc₂ : GaloisConnection (leftAdjoint f) f := isLocalicMap_galoisConnection hf
  tfae_have 1 → 3 := by
    intro hopen
    refine ⟨openLowerAdjoint f, fun a c ↦ ?_, fun a b ↦ ?_⟩
    · rw [← Sublocale.openSublocale_le_openSublocale_iff,
        ← localicImage_openSublocale_eq_openSublocale_openLowerAdjoint hf hopen a,
        localicImage_gc_localicPreimage f hf]
      dsimp only
      rw [localicPreimage_openSublocale f hf c, Sublocale.openSublocale_le_openSublocale_iff]
    · have heq : Sublocale.openSublocale (openLowerAdjoint f (a ⊓ leftAdjoint f b)) =
          Sublocale.openSublocale (openLowerAdjoint f a ⊓ b) :=
        calc Sublocale.openSublocale (openLowerAdjoint f (a ⊓ leftAdjoint f b))
          _ = localicImage f hf (Sublocale.openSublocale (a ⊓ leftAdjoint f b)) :=
              (localicImage_openSublocale_eq_openSublocale_openLowerAdjoint hf hopen _).symm
          _ = localicImage f hf (Sublocale.openSublocale a ⊓
                Sublocale.openSublocale (leftAdjoint f b)) := by rw [Sublocale.openSublocale_inf]
          _ = localicImage f hf (Sublocale.openSublocale a) ⊓ Sublocale.openSublocale b :=
              localicImage_openSublocale_inf_openSublocale_leftAdjoint hf a b
          _ = Sublocale.openSublocale (openLowerAdjoint f a) ⊓ Sublocale.openSublocale b := by
              rw [localicImage_openSublocale_eq_openSublocale_openLowerAdjoint hf hopen a]
          _ = Sublocale.openSublocale (openLowerAdjoint f a ⊓ b) :=
              (Sublocale.openSublocale_inf _ _).symm
      exact le_antisymm
        (Sublocale.openSublocale_le_openSublocale_iff.mp heq.le)
        (Sublocale.openSublocale_le_openSublocale_iff.mp heq.ge)
  tfae_have 3 → 2 := by
    rintro ⟨f_bang, hgc₁, hfrob⟩
    rw [isCompleteHeytingHom_leftAdjoint_iff hf]
    refine ⟨preservesAllInf_of_galoisConnection hgc₁, fun b c ↦ le_antisymm ?_ ?_⟩
    · rw [le_himp_iff, ← hgc₁.le_iff_le, hfrob, ← le_himp_iff, hgc₁.le_iff_le]
    · rw [← hgc₁.le_iff_le, le_himp_iff, ← hfrob, hgc₁.le_iff_le, ← le_himp_iff]
  tfae_have 2 → 3 := by
    intro hch
    rcases (isCompleteHeytingHom_leftAdjoint_iff hf).mp hch with ⟨hinf, hhimp⟩
    have hgc₁ := galoisConnection_leftAdjoint_of_preservesAllInf hinf
    refine ⟨leftAdjoint (leftAdjoint f), hgc₁, fun a b ↦ le_antisymm ?_ ?_⟩
    · rw [hgc₁.le_iff_le, ← le_himp_iff, ← hhimp, ← hgc₁.le_iff_le, le_himp_iff]
    · rw [← le_himp_iff, hgc₁.le_iff_le, hhimp, le_himp_iff, ← hgc₁.le_iff_le]
  tfae_have 3 → 4 := by
    rintro ⟨f_bang, hgc₁, hfrob⟩
    refine ⟨f_bang, hgc₁, fun a b ↦ le_antisymm ?_ ?_⟩
    · rw [le_himp_iff, inf_comm, ← hfrob, hgc₁.le_iff_le, inf_comm, ← le_himp_iff,
        hgc₂.le_iff_le]
    · rw [← hgc₂.le_iff_le, le_himp_iff, inf_comm, ← hgc₁.le_iff_le, hfrob, inf_comm,
        ← le_himp_iff]
  tfae_have 4 → 3 := by
    rintro ⟨f_bang, hgc₁, himp_eq⟩
    refine ⟨f_bang, hgc₁, fun a c ↦ le_antisymm ?_ ?_⟩
    · rw [hgc₁.le_iff_le, inf_comm, ← le_himp_iff, hgc₂.le_iff_le, himp_eq, le_himp_iff,
        inf_comm]
    · rw [inf_comm, ← le_himp_iff, ← himp_eq, ← hgc₂.le_iff_le, le_himp_iff, inf_comm,
        ← hgc₁.le_iff_le]
  tfae_have 4 → 1 := by
    rintro ⟨f_bang, hgc₁, himp_eq⟩ a
    refine ⟨f_bang a, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hle : Sublocale.openSublocale a ≤
          localicPreimage f (Sublocale.openSublocale (f_bang a) : Set M) := by
        rw [localicPreimage_openSublocale f hf (f_bang a),
          Sublocale.openSublocale_le_openSublocale_iff]
        exact hgc₁.le_u_l a
      have himg : localicImage f hf (Sublocale.openSublocale a) ≤
          Sublocale.openSublocale (f_bang a) :=
        (localicImage_gc_localicPreimage f hf _ _).mpr hle
      exact himg ⟨x, hx, rfl⟩
    · intro y hy
      have hy' : f_bang a ⇨ y = y := Sublocale.mem_openSublocale_iff.mp hy
      refine ⟨a ⇨ leftAdjoint f y, ?_, (himp_eq a y).trans hy'⟩
      rw [SetLike.mem_coe, Sublocale.mem_openSublocale_iff, himp_himp, inf_idem]
  tfae_finish

/-! ### Remarks 4.3: Left-adjoint factorization and subfit target frames -/

/-- Remark 4.3(1): for a localic map `f : L → M`, a map `φ : L → M` is
left adjoint to `leftAdjoint f` if and only if for every `a : L`, `φ a` is the least element `b : M`
such that `localicImage f hf (𝔬(a)) ≤ 𝔬(b)`. -/
theorem galoisConnection_leftAdjoint_iff_forall_exists_least_open_factor {f : L → M}
    (hf : IsLocalicMap f) (φ : L → M) :
    GaloisConnection φ (leftAdjoint f) ↔
      ∀ a : L, IsLeast {b : M | localicImage f hf (Sublocale.openSublocale a) ≤
        Sublocale.openSublocale b} (φ a) := by
  have hiff : ∀ (a : L) (b : M),
      localicImage f hf (Sublocale.openSublocale a) ≤ Sublocale.openSublocale b ↔
        a ≤ leftAdjoint f b := fun a b ↦ by
    rw [localicImage_gc_localicPreimage f hf]
    dsimp only
    rw [localicPreimage_openSublocale f hf b, Sublocale.openSublocale_le_openSublocale_iff]
  refine ⟨fun hgc a ↦ ⟨(hiff a (φ a)).mpr (hgc.le_u_l a), fun b hb ↦ ?_⟩,
    fun hleast a b ↦ ?_⟩
  · exact (hgc a b).mpr ((hiff a b).mp hb)
  · exact ⟨fun h ↦ (hiff a b).mp ((hleast a).1.trans
        (Sublocale.openSublocale_le_openSublocale_iff.mpr h)),
      fun h ↦ (hleast a).2 ((hiff a b).mpr h)⟩

/-- Any frame homomorphism `h : FrameHom M L` out of a subfit frame `M` that preserves arbitrary
infima also preserves the Heyting operation `⇨` (and is therefore a complete Heyting
homomorphism). -/
theorem isCompleteHeytingHom_of_isSubfitFrame_of_preservesAllInf [Order.IsSubfitFrame M]
    (h : FrameHom M L) (hinf : PreservesAllInf h) :
    IsCompleteHeytingHom h := by
  refine ⟨fun S ↦ map_sSup h S, hinf, fun b c ↦ le_antisymm ?_ ?_⟩
  · rw [le_himp_iff, ← map_inf h]
    exact OrderHomClass.mono h himp_inf_le
  · let S : Set M := {x : M | ∃ d : M, d ⊔ b = ⊤ ∧ x = d ⊔ c}
    have hbc_eq : b ⇨ c = sInf S := by
      refine le_antisymm (le_sInf ?_) (le_himp_iff.mpr ?_)
      · rintro _ ⟨d, hdb, rfl⟩
        calc b ⇨ c
          _ = (d ⊔ b) ⊓ (b ⇨ c) := by rw [hdb, top_inf_eq]
          _ = (d ⊓ (b ⇨ c)) ⊔ (b ⊓ (b ⇨ c)) := inf_sup_right d b (b ⇨ c)
          _ ≤ d ⊔ c := sup_le_sup inf_le_left inf_himp_le
      · refine Order.IsSubfitFrame.le_of_forall_sup_eq_top fun e he ↦ ?_
        have hse : sInf S ⊔ e = ⊤ := eq_top_iff.mpr (he ▸ sup_le_sup_right inf_le_left e)
        have heb : e ⊔ b = ⊤ :=
          sup_comm b e ▸ eq_top_iff.mpr (he ▸ sup_le_sup_right inf_le_right e)
        have hle : sInf S ≤ e ⊔ c := sInf_le ⟨e, heb, rfl⟩
        exact top_unique (hse ▸ (sup_le_sup_right hle e).trans_eq (by ac_rfl))
    rw [hbc_eq, hinf S]
    refine le_sInf ?_
    rintro _ ⟨_, ⟨d, hdb, rfl⟩, rfl⟩
    have htop : h d ⊔ h b = ⊤ := by rw [← map_sup h, hdb, map_top h]
    calc h b ⇨ h c
      _ = (h d ⊔ h b) ⊓ (h b ⇨ h c) := by rw [htop, top_inf_eq]
      _ = (h d ⊓ (h b ⇨ h c)) ⊔ (h b ⊓ (h b ⇨ h c)) := inf_sup_right _ _ _
      _ ≤ h d ⊔ h c := sup_le_sup inf_le_left inf_himp_le
      _ = h (d ⊔ c) := (map_sup h d c).symm

/-- Remark 4.3(2): when `M` is a subfit frame, a localic map `f : L → M`
is open if and only if its left adjoint `leftAdjoint f : M → L` preserves arbitrary infima. -/
theorem isOpenMap_iff_preservesAllInf_leftAdjoint_of_isSubfitFrame [Order.IsSubfitFrame M]
    {f : L → M} (hf : IsLocalicMap f) :
    IsOpenMap f ↔ PreservesAllInf (leftAdjoint f) := by
  have h12 : IsOpenMap f ↔ IsCompleteHeytingHom (leftAdjoint f) :=
    (joyal_tierney_open_mapping_tfae hf).out 1 2
  rw [h12]
  exact ⟨fun h ↦ h.2.1,
    fun hinf ↦ isCompleteHeytingHom_of_isSubfitFrame_of_preservesAllInf
      (leftAdjointFrameHom f hf) hinf⟩

/-! ### Proposition 4.4: Least sublocale containing `f^*[T]` -/

/-- The least sublocale of `L` containing a subset `S : Set L`. -/
@[expose] def leastSublocaleContaining (S : Set L) : Sublocale L :=
  sInf {R : Sublocale L | S ⊆ (R : Set L)}

/-- Definitional formula for `leastSublocaleContaining`. -/
lemma leastSublocaleContaining_def (S : Set L) :
    leastSublocaleContaining S = sInf {R : Sublocale L | S ⊆ (R : Set L)} := rfl

/-- Any subset `S : Set L` is contained in `leastSublocaleContaining S`. -/
lemma subset_leastSublocaleContaining (S : Set L) :
    S ⊆ (leastSublocaleContaining S : Set L) :=
  fun _ hx ↦ Sublocale.mem_sInf.mpr fun _ hR ↦ hR hx

/-- `leastSublocaleContaining S ≤ R` holds if and only if `S ⊆ R`. -/
lemma leastSublocaleContaining_le_iff {S : Set L} {R : Sublocale L} :
    leastSublocaleContaining S ≤ R ↔ S ⊆ (R : Set L) :=
  ⟨(subset_leastSublocaleContaining S).trans, fun h ↦ sInf_le h⟩

/-- Proposition 4.4: if `f : L → M` is an open localic map and
`T : Sublocale M`, then the least sublocale of `L` containing `f^*[T]` is contained in `f⁻¹[T]`
and hence in `f_{-1}[T]`. In particular, `f^*[T] ⊆ f_{-1}[T]`. -/
theorem leastSublocaleContaining_leftAdjoint_image_le_localicPreimage {f : L → M}
    (hf : IsLocalicMap f) (hopen : IsOpenMap f) (T : Sublocale M) :
    ((leastSublocaleContaining (leftAdjoint f '' (T : Set M)) : Sublocale L) : Set L) ⊆
      f ⁻¹' (T : Set M) ∧
    leastSublocaleContaining (leftAdjoint f '' (T : Set M)) ≤
      localicPreimage f (T : Set M) ∧
    leftAdjoint f '' (T : Set M) ⊆ (localicPreimage f (T : Set M) : Set L) := by
  let G : Set L := {x : L | ∃ (a : L) (t : M), t ∈ T ∧ x = a ⇨ leftAdjoint f t}
  let S_sub : Sublocale L :=
    { carrier := (meetClosure G : Set L)
      sInf_mem' := fun _ hs ↦ (meetClosure G).sInf_mem hs
      himp_mem' := fun b _ hx ↦ by
        rw [SetLike.mem_coe, mem_meetClosure_iff] at hx ⊢
        rcases hx with ⟨K, hK, rfl⟩
        refine ⟨(fun m ↦ b ⇨ m) '' K, ?_, (himp_sInf_eq_sInf_image b K).symm⟩
        rintro _ ⟨m, hm, rfl⟩
        rcases hK hm with ⟨a, t, ht, rfl⟩
        exact ⟨b ⊓ a, t, ht, himp_himp b a (leftAdjoint f t)⟩ }
  have hle_S : leastSublocaleContaining (leftAdjoint f '' (T : Set M)) ≤ S_sub := by
    refine leastSublocaleContaining_le_iff.mpr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact subset_meetClosure G ⟨⊤, t, ht, top_himp.symm⟩
  have hS_sub : (S_sub : Set L) ⊆ f ⁻¹' (T : Set M) := by
    have h4 : ∃ f_bang : L → M, GaloisConnection f_bang (leftAdjoint f) ∧
        ∀ (a : L) (b : M), f (a ⇨ leftAdjoint f b) = f_bang a ⇨ b :=
      ((joyal_tierney_open_mapping_tfae hf).out 1 4).mp hopen
    rcases h4 with ⟨f_bang, _, himp_eq⟩
    intro x hx
    change x ∈ meetClosure G at hx
    rcases mem_meetClosure_iff.mp hx with ⟨K, hK, rfl⟩
    change f (sInf K) ∈ T
    rw [isLocalicMap_preservesAllInf hf K]
    refine T.sInf_mem ?_
    rintro _ ⟨k, hk, rfl⟩
    rcases hK hk with ⟨a, t, ht, rfl⟩
    rw [himp_eq a t]
    exact T.himp_mem ht
  have hpart1 :
      ((leastSublocaleContaining (leftAdjoint f '' (T : Set M)) : Sublocale L) : Set L) ⊆
        f ⁻¹' (T : Set M) :=
    (SetLike.coe_subset_coe.mpr hle_S).trans hS_sub
  have hpart2 :
      leastSublocaleContaining (leftAdjoint f '' (T : Set M)) ≤
        localicPreimage f (T : Set M) :=
    le_localicPreimage_of_subset hpart1
  exact ⟨hpart1, hpart2,
    (subset_leastSublocaleContaining _).trans (SetLike.coe_subset_coe.mpr hpart2)⟩

end OpenLocalicMaps

end Papers.arxiv_2603_27330
