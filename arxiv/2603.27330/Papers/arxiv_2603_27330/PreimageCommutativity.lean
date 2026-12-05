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

public import Papers.arxiv_2603_27330.OpenLocalicMaps
public import Mathlib.Tactic.TFAE

/-!
# Commutativity of Preimages with Closure and Interior

Formalization of Section 5 ("Commutativity of preimages with closure and interior",
lines 938–1141) of Areias and Picado (`arXiv:2603.27330v1`), characterizing openness and
hereditary skeletality via preimage commutativity with sublocale interior and closure, and
interpreting hereditary skeletality via the dissolution functor `𝒯 : Loc → Loc`.

## Main declarations & source correspondence (`LocalicViaAdjunctions.tex`, Section 5)

- `(C1)`/`(C2)` (`lines 941–944`): `localicPreimage_setInterior_le`,
  `localicPreimage_setInterior_le_of_sublocale`, `setClosure_localicPreimage_le`,
  `setClosure_localicPreimage_le_of_sublocale`.
- Prop 5.1 & Cor 5.2 (`lines 949–995`):
  `isOpenMap_iff_setInterior_localicPreimage_meetSubset`,
  `isOpenMap_iff_commutes_setInterior_localicPreimage`,
  `commutes_setClosure_localicPreimage_of_isOpenMap`.
- Remarks 5.3 (`lines 998–1046`): `IsHereditarilySkeletal`, `IsNearlyOpen`, `IsSkeletal`,
  `IsSubOpen`, `isHereditarilySkeletal_iff_himp`, `IsOpenMap.isSubOpen`,
  `IsSubOpen.isHereditarilySkeletal`, `IsHereditarilySkeletal.isNearlyOpen`,
  `IsNearlyOpen.isSkeletal`, `booleanizationEmbedding`, `isLocalicMap_booleanizationEmbedding`,
  `isHereditarilySkeletal_booleanizationEmbedding`,
  `not_isOpenMap_booleanizationEmbedding_cofinite_nat`,
  `isOpenMap_iff_sSup_leftAdjoint_eq_sSup_open_factor`.
- Lem 5.4, Prop 5.5, Prop 5.6 (`lines 1048–1116`):
  `setInterior_preimage_eq_setInterior_localicPreimage`,
  `isOpenLocalicMap_iff_hnot_setInterior_preimage_eq_preimage_hnot`, `isHereditarilySkeletal_tfae`.
- Remark 5.7 (`lines 1118–1140`): `DissolutionFrame`, `dissolutionMap`,
  `dissolvingMap`, `isLocalicMap_dissolvingMap`, `dissolvingMap_naturality`,
  `dissolvingMap_leftAdjoint_ineq`, `dissolvingMap_leftAdjoint_eq_iff_isHereditarilySkeletal`,
  `dissolvingMap_open_ineq`.

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2603_27330

section PreimageCommutativity

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

omit [Order.Frame M] in
private lemma localicPreimage_mono {f : L → M} {S T : Set M} (hST : S ⊆ T) :
    localicPreimage f S ≤ localicPreimage f T :=
  sSup_le_sSup fun _ hR ↦ hR.trans (Set.preimage_mono hST)

private lemma sInf_coe_openSublocale (b : M) : sInf (Sublocale.openSublocale b : Set M) = bᶜ := by
  refine le_antisymm (sInf_le ?_) (le_sInf fun x hx ↦ ?_)
  · rw [SetLike.mem_coe, Sublocale.mem_openSublocale_iff, ← himp_bot, himp_himp, inf_idem]
  · rw [SetLike.mem_coe, Sublocale.mem_openSublocale_iff] at hx
    rw [← himp_bot, ← hx]; exact himp_le_himp_left bot_le

private lemma setClosure_coe_openSublocale (b : M) :
    setClosure (Sublocale.openSublocale b : Set M) = Sublocale.closedSublocale (bᶜ) :=
  (setClosure_def _).trans (congrArg _ (sInf_coe_openSublocale b))

private lemma hnot_setInterior (S : Set M) : (￢ setInterior S : Sublocale M) =
    Sublocale.closedSublocale (sSup {b : M | (Sublocale.openSublocale b : Set M) ⊆ S}) :=
  (congrArg (fun X : Sublocale M ↦ (￢ X : Sublocale M)) (setInterior_def S)).trans
    (Sublocale.isCompl_closedSublocale_openSublocale _).symm.hnot_eq

private lemma sublocale_toNucleus_apply_of_mem {S : Sublocale M} {x : M} (hx : x ∈ S) :
    S.toNucleus x = x := by
  rw [← Sublocale.toSublocale_toNucleus S] at hx; exact S.toNucleus.mem_range.mp hx

private lemma toNucleus_apply_mem (S : Sublocale M) (x : M) : S.toNucleus x ∈ S := by
  have hx : S.toNucleus x ∈ S.toNucleus.toSublocale :=
    S.toNucleus.mem_range.mpr (S.toNucleus.idempotent x)
  rwa [Sublocale.toSublocale_toNucleus] at hx

private lemma inf_toSublocale_eq_sup (j₁ j₂ : Nucleus M) :
    (j₁ ⊓ j₂).toSublocale = j₁.toSublocale ⊔ j₂.toSublocale := by
  refine le_antisymm ?_ (sup_le (Nucleus.toSublocale_le_toSublocale.mpr inf_le_left)
    (Nucleus.toSublocale_le_toSublocale.mpr inf_le_right))
  rw [← Sublocale.toNucleus_le_toNucleus, Nucleus.toNucleus_toSublocale]
  refine le_inf ?_ ?_
  · rw [← Nucleus.toSublocale_le_toSublocale, Sublocale.toSublocale_toNucleus]; exact le_sup_left
  · rw [← Nucleus.toSublocale_le_toSublocale, Sublocale.toSublocale_toNucleus]; exact le_sup_right

private lemma openSublocale_sup_closedSublocale_toNucleus (b d : M) :
    (Sublocale.openSublocale b ⊔ Sublocale.closedSublocale d).toNucleus =
      Nucleus.openNucleus b ⊓ Nucleus.closedNucleus d := by
  rw [Sublocale.openSublocale_def, Sublocale.closedSublocale_def, ← inf_toSublocale_eq_sup,
    Nucleus.toNucleus_toSublocale]

private lemma sublocale_eq_sInf_openSublocale_sup_closedSublocale (T : Sublocale M) :
    T = sInf {R : Sublocale M | (∃ b d : M, R = Sublocale.openSublocale b ⊔
      Sublocale.closedSublocale d) ∧ T ≤ R} := by
  refine le_antisymm (le_sInf fun _ hR ↦ hR.2) fun y hy ↦ ?_; by_contra hyT
  let d : M := T.toNucleus y; let b : M := d ⇨ y
  have hle : T ≤ Sublocale.openSublocale b ⊔ Sublocale.closedSublocale d := by
    rw [← Sublocale.toNucleus_le_toNucleus, openSublocale_sup_closedSublocale_toNucleus]; intro x
    refine (inf_le_inf (himp_le_himp_left T.toNucleus.le_apply)
      (sup_le_sup_left T.toNucleus.le_apply d)).trans ?_
    set t : M := T.toNucleus x; rw [inf_sup_left]; refine sup_le ?_ inf_le_right
    set w : M := (b ⇨ t) ⊓ d
    have hwy : w ⊓ y ≤ t :=
      calc w ⊓ y = (b ⇨ t) ⊓ (d ⊓ y) := inf_assoc _ _ _
        _ ≤ (b ⇨ t) ⊓ b := inf_le_inf_left _ (le_himp_iff.mpr (inf_le_left.trans inf_le_right))
        _ ≤ t := himp_inf_le
    calc w = w ⊓ d := (inf_eq_left.mpr inf_le_right).symm
      _ ≤ T.toNucleus w ⊓ T.toNucleus y := inf_le_inf_right d T.toNucleus.le_apply
      _ = T.toNucleus (w ⊓ y) := (T.toNucleus.map_inf).symm
      _ ≤ T.toNucleus t := T.toNucleus.monotone hwy
      _ = t := sublocale_toNucleus_apply_of_mem (toNucleus_apply_mem T x)
  have hfix : (Sublocale.openSublocale b ⊔ Sublocale.closedSublocale d).toNucleus y = y :=
    sublocale_toNucleus_apply_of_mem (Sublocale.mem_sInf.mp hy _ ⟨⟨b, d, rfl⟩, hle⟩)
  have hd_le : d ≤ (Sublocale.openSublocale b ⊔ Sublocale.closedSublocale d).toNucleus y := by
    rw [openSublocale_sup_closedSublocale_toNucleus, Nucleus.inf_apply, Nucleus.openNucleus_apply,
      Nucleus.closedNucleus_apply]
    exact le_inf (by rw [le_himp_iff, inf_comm, ← le_himp_iff]) le_sup_left
  exact hyT ((le_antisymm (hd_le.trans_eq hfix) T.toNucleus.le_apply) ▸ toNucleus_apply_mem T y)

/-! ### Laws `(C1)` and `(C2)` -/

/-- Containment law `(C1)` (`line 942`): `f_{-1}[int T] ≤ int(f_{-1}[T])` for `T : MeetSubset M`. -/
theorem localicPreimage_setInterior_le {f : L → M} (hf : IsLocalicMap f) (T : MeetSubset M) :
    localicPreimage f (setInterior (T : Set M) : Set M) ≤
      setInterior (localicPreimage f (T : Set M) : Set L) := by
  rw [setInterior_def (T : Set M), localicPreimage_openSublocale f hf]
  refine openSublocale_le_setInterior_of_subset (SetLike.coe_subset_coe.mpr ?_)
  rw [← localicPreimage_openSublocale f hf, ← setInterior_def]
  exact localicPreimage_mono (setInterior_subset_of_meetSubset T)

/-- Containment law `(C1)` specialized to a sublocale `T : Sublocale M`. -/
theorem localicPreimage_setInterior_le_of_sublocale {f : L → M} (hf : IsLocalicMap f)
    (T : Sublocale M) : localicPreimage f (setInterior (T : Set M) : Set M) ≤
      setInterior (localicPreimage f (T : Set M) : Set L) :=
  localicPreimage_setInterior_le hf (MeetSubset.ofSublocale T)

/-- Containment law `(C2)` (`line 943`): `cl(f_{-1}[T]) ≤ f_{-1}[cl T]` for `T : MeetSubset M`. -/
theorem setClosure_localicPreimage_le {f : L → M} (hf : IsLocalicMap f) (T : MeetSubset M) :
    setClosure (localicPreimage f (T : Set M) : Set L) ≤
      localicPreimage f (setClosure (T : Set M) : Set M) := by
  rw [setClosure_def (T : Set M), localicPreimage_closedSublocale f hf,
    setClosure_le_closedSublocale_iff, ← localicPreimage_closedSublocale f hf, ← setClosure_def]
  exact SetLike.coe_subset_coe.mpr (localicPreimage_mono (subset_setClosure (T : Set M)))

/-- Containment law `(C2)` specialized to a sublocale `T : Sublocale M`. -/
theorem setClosure_localicPreimage_le_of_sublocale {f : L → M} (hf : IsLocalicMap f)
    (T : Sublocale M) : setClosure (localicPreimage f (T : Set M) : Set L) ≤
      localicPreimage f (setClosure (T : Set M) : Set M) :=
  setClosure_localicPreimage_le hf (MeetSubset.ofSublocale T)

/-! ### Proposition 5.1 and Corollary 5.2 -/

/-- **Proposition 5.1** (`lines 949–968`): a meet-preserving map `f : L → M` is open if and only
if `int(f_{-1}[T]) ≤ f_{-1}[int T]` for every meet-subset `T : MeetSubset M`. -/
theorem isOpenMap_iff_setInterior_localicPreimage_meetSubset {f : L → M}
    (hf : PreservesAllInf f) :
    IsOpenMap f ↔
      ∀ T : MeetSubset M,
        setInterior (localicPreimage f (T : Set M) : Set L) ≤
          localicPreimage f (setInterior (T : Set M) : Set M) where
  mp hopen T := by
    rw [setInterior_def, Sublocale.openSublocale_sSup]; refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
    have himg : (Sublocale.openSublocale (openLowerAdjoint f a) : Set M) ⊆ (T : Set M) := by
      rw [← image_openSublocale_eq_openSublocale_openLowerAdjoint hopen a, Set.image_subset_iff]
      exact (SetLike.coe_subset_coe.mpr ha).trans (coe_localicPreimage_subset_of_sInfClosed
        (preimage_sInfClosed_of_preservesAllInf hf fun _ hs ↦ T.sInf_mem hs))
    refine le_localicPreimage_of_subset ?_
    rw [← Set.image_subset_iff, image_openSublocale_eq_openSublocale_openLowerAdjoint hopen a]
    exact SetLike.coe_subset_coe.mpr (openSublocale_le_setInterior_of_subset himg)
  mpr h a := by
    let T : MeetSubset M := meetSubsetImage f hf
      ⟨(Sublocale.openSublocale a : Set L), fun _ hs ↦ (Sublocale.openSublocale a).sInf_mem hs⟩
    have ha_int : Sublocale.openSublocale a ≤ localicPreimage f (setInterior (T : Set M) : Set M) :=
      (openSublocale_le_setInterior_of_subset (SetLike.coe_subset_coe.mpr
        (le_localicPreimage_of_subset
          (Set.subset_preimage_image f (Sublocale.openSublocale a : Set L))))).trans (h T)
    refine ⟨sSup {b : M | (Sublocale.openSublocale b : Set M) ⊆ (T : Set M)},
      Set.Subset.antisymm ?_ (setInterior_subset_of_meetSubset T)⟩
    change f '' (Sublocale.openSublocale a : Set L) ⊆ (setInterior (T : Set M) : Set M)
    rw [Set.image_subset_iff]
    exact (SetLike.coe_subset_coe.mpr ha_int).trans (coe_localicPreimage_subset_of_sInfClosed
      (preimage_sInfClosed_of_preservesAllInf hf fun _ hs ↦ (setInterior (T : Set M)).sInf_mem hs))

/-- **Corollary 5.2** (`\label{propfopen}`, `(a) ↔ (b)`, `lines 972–990`): for a localic map
`f : L → M`, `f` is open if and only if `int(f_{-1}[T]) = f_{-1}[int T]` for every sublocale
`T : Sublocale M`. -/
theorem isOpenMap_iff_commutes_setInterior_localicPreimage {f : L → M}
    (hf : IsLocalicMap f) :
    IsOpenMap f ↔
      ∀ T : Sublocale M,
        setInterior (localicPreimage f (T : Set M) : Set L) =
          localicPreimage f (setInterior (T : Set M) : Set M) where
  mp hopen T := le_antisymm
    ((isOpenMap_iff_setInterior_localicPreimage_meetSubset (isLocalicMap_preservesAllInf hf)).mp
      hopen (MeetSubset.ofSublocale T)) (localicPreimage_setInterior_le_of_sublocale hf T)
  mpr h a := by
    let T : Sublocale M := localicImage f hf (Sublocale.openSublocale a)
    have ha_int : Sublocale.openSublocale a ≤ localicPreimage f (setInterior (T : Set M) : Set M) :=
      (openSublocale_le_setInterior_of_subset (SetLike.coe_subset_coe.mpr
        ((localicImage_gc_localicPreimage f hf _ _).mp le_rfl))).trans (le_of_eq (h T))
    refine ⟨sSup {b : M | (Sublocale.openSublocale b : Set M) ⊆ (T : Set M)},
      Set.Subset.antisymm ?_ (setInterior_subset_of_meetSubset (MeetSubset.ofSublocale T))⟩
    change f '' (Sublocale.openSublocale a : Set L) ⊆ (setInterior (T : Set M) : Set M)
    rw [Set.image_subset_iff]
    exact (SetLike.coe_subset_coe.mpr ha_int).trans (coe_localicPreimage_subset_of_sInfClosed
      (preimage_sInfClosed_of_preservesAllInf (isLocalicMap_preservesAllInf hf)
        fun _ hs ↦ (setInterior (T : Set M)).sInf_mem hs))

/-- **Corollary 5.2** (`\label{propfopen}`, `(a) → (c)`, `lines 992–995`): every open localic map
`f : L → M` satisfies `cl(f_{-1}[T]) = f_{-1}[cl T]` for every sublocale `T : Sublocale M`. -/
theorem commutes_setClosure_localicPreimage_of_isOpenMap {f : L → M}
    (hf : IsLocalicMap f) (hopen : IsOpenMap f) (T : Sublocale M) :
    setClosure (localicPreimage f (T : Set M) : Set L) =
      localicPreimage f (setClosure (T : Set M) : Set M) := by
  refine le_antisymm (setClosure_localicPreimage_le_of_sublocale hf T) ?_
  rw [setClosure_def (T : Set M), localicPreimage_closedSublocale f hf (sInf (T : Set M)),
    setClosure_def, Sublocale.closedSublocale_le_closedSublocale_iff]
  exact sInf_le ((leastSublocaleContaining_leftAdjoint_image_le_localicPreimage hf hopen T).2.2
    ⟨sInf (T : Set M), T.sInf_mem Set.Subset.rfl, rfl⟩)

/-! ### Remarks 5.3 and Proposition 5.6 -/

/-- A map `f : L → M` between locales is *hereditarily skeletal* (Remark 5.3(1)) if
`cl(f_{-1}[T]) = f_{-1}[cl T]` for every sublocale `T : Sublocale M`. -/
def IsHereditarilySkeletal (f : L → M) : Prop := ∀ T : Sublocale M,
  setClosure (localicPreimage f (T : Set M) : Set L) =
    localicPreimage f (setClosure (T : Set M) : Set M)

/-- A map `f : L → M` between locales is *nearly open* (Remark 5.3(3)) if
`f^*(bᶜ) = (f^*(b))ᶜ` for every `b : M`. -/
def IsNearlyOpen (f : L → M) : Prop := ∀ b : M, leftAdjoint f (bᶜ) = (leftAdjoint f b)ᶜ

/-- A map `f : L → M` between locales is *skeletal* (or *weakly open*, Remark 5.3(3)) if
`(f^*(bᶜ))ᶜ = (f^*(b))ᶜᶜ` for every `b : M`. -/
def IsSkeletal (f : L → M) : Prop := ∀ b : M, (leftAdjoint f (bᶜ))ᶜ = (leftAdjoint f b)ᶜᶜ

/-- A map `f : L → M` between locales is *sub-open* (Remark 5.3(3)) if `f^*` preserves `⇨`. -/
def IsSubOpen (f : L → M) : Prop :=
  ∀ b c : M, leftAdjoint f (b ⇨ c) = leftAdjoint f b ⇨ leftAdjoint f c

/-- **Proposition 5.6** (`\label{hskeletal1}`, `lines 1087–1116`): for a localic map `f : L → M`,
`IsHereditarilySkeletal f`, `⋀ f_{-1}[T] ≤ f^*(⋀ T)` for all `T`, and `f^*(⋀ T) ∈ f_{-1}[T]`
for all `T` are equivalent. -/
theorem isHereditarilySkeletal_tfae {f : L → M} (hf : IsLocalicMap f) :
    [IsHereditarilySkeletal f,
     ∀ T : Sublocale M,
       sInf (localicPreimage f (T : Set M) : Set L) ≤ leftAdjoint f (sInf (T : Set M)),
     ∀ T : Sublocale M, leftAdjoint f (sInf (T : Set M)) ∈ localicPreimage f (T : Set M)].TFAE := by
  have hgc := isLocalicMap_galoisConnection hf; have hinf := isLocalicMap_preservesAllInf hf
  tfae_have 1 → 2 := fun h T ↦ by
    have heq := h T
    rw [setClosure_def (T : Set M), localicPreimage_closedSublocale f hf (sInf (T : Set M)),
      setClosure_def] at heq
    exact Sublocale.closedSublocale_le_closedSublocale_iff.mp heq.ge
  tfae_have 2 → 3 := fun h T ↦ by
    rw [le_antisymm (hgc.le_iff_le.mpr (sInf_le (coe_localicPreimage_subset_of_sInfClosed
      (preimage_sInfClosed_of_preservesAllInf hinf fun _ hs ↦ T.sInf_mem hs)
      ((localicPreimage f (T : Set M)).sInf_mem Set.Subset.rfl)))) (h T)]
    exact (localicPreimage f (T : Set M)).sInf_mem Set.Subset.rfl
  tfae_have 3 → 1 := fun h T ↦ by
    refine le_antisymm (setClosure_localicPreimage_le_of_sublocale hf T) ?_
    rw [setClosure_def (T : Set M), localicPreimage_closedSublocale f hf (sInf (T : Set M)),
      setClosure_def, Sublocale.closedSublocale_le_closedSublocale_iff]; exact sInf_le (h T)
  tfae_finish

/-- Johnstone's Heyting characterization (Remark 5.3(1), `lines 1001–1004`): a localic map
`f : L → M` is hereditarily skeletal if and only if
`f^*(b ⇨ c) ⇨ f^*(c) = (f^*(b) ⇨ f^*(c)) ⇨ f^*(c)` for all `b, c : M`. -/
theorem isHereditarilySkeletal_iff_himp {f : L → M} (hf : IsLocalicMap f) :
    IsHereditarilySkeletal f ↔
      ∀ b c : M,
        (leftAdjoint f (b ⇨ c)) ⇨ leftAdjoint f c =
          ((leftAdjoint f b) ⇨ leftAdjoint f c) ⇨ leftAdjoint f c := by
  have h13 : IsHereditarilySkeletal f ↔ ∀ T : Sublocale M,
      leftAdjoint f (sInf (T : Set M)) ∈ localicPreimage f (T : Set M) :=
    (isHereditarilySkeletal_tfae hf).out 1 3
  rw [h13]; have hinf := isLocalicMap_preservesAllInf hf; let h := leftAdjointFrameHom f hf
  refine ⟨fun hmem b c ↦ le_antisymm ?_ ?_, fun hhimp T ↦ ?_⟩
  · rw [le_himp_iff, ← sup_himp_distrib]
    change (h (b ⇨ c) ⊔ h b) ⇨ h c ≤ h c; rw [← map_sup h]
    let d : M := (b ⇨ c) ⊔ b
    let U : Sublocale M := Sublocale.openSublocale d ⊓ Sublocale.closedSublocale c
    have hcU : c ∈ U := by
      rw [Sublocale.mem_inf, Sublocale.mem_openSublocale_iff, Sublocale.mem_closedSublocale_iff,
        sup_himp_distrib]
      exact ⟨le_antisymm himp_inf_le (le_inf le_himp le_himp), le_rfl⟩
    have hinfU : sInf (U : Set M) = c := le_antisymm (sInf_le hcU)
      (le_sInf fun x hx ↦ Sublocale.mem_closedSublocale_iff.mp (Sublocale.mem_inf.mp hx).2)
    have hpre : leftAdjoint f c ∈ localicPreimage f (U : Set M) := by rw [← hinfU]; exact hmem U
    have hmem_open : leftAdjoint f c ∈ Sublocale.openSublocale (leftAdjoint f d) := by
      rw [← localicPreimage_openSublocale f hf d]
      exact localicPreimage_mono (SetLike.coe_subset_coe.mpr inf_le_left) hpre
    exact le_of_eq (Sublocale.mem_openSublocale_iff.mp hmem_open)
  · rw [le_himp_iff, inf_comm, ← le_himp_iff]
    have htriple : ((leftAdjoint f b ⇨ leftAdjoint f c) ⇨ leftAdjoint f c) ⇨ leftAdjoint f c =
        leftAdjoint f b ⇨ leftAdjoint f c :=
      le_antisymm (himp_le_himp_right (le_himp_iff.mpr inf_himp_le)) (le_himp_iff.mpr inf_himp_le)
    rw [htriple, le_himp_iff]; change h (b ⇨ c) ⊓ h b ≤ h c
    rw [← map_inf h]; exact OrderHomClass.mono h himp_inf_le
  · let c : M := sInf (T : Set M); have hcT : c ∈ T := T.sInf_mem Set.Subset.rfl
    let 𝒜 : Set (Sublocale M) :=
      {R : Sublocale M | (∃ b d : M, R = Sublocale.openSublocale b ⊔ Sublocale.closedSublocale d) ∧
        T ≤ R}
    have hmem_sInf : leftAdjoint f c ∈ localicPreimage f ((sInf 𝒜 : Sublocale M) : Set M) := by
      refine (le_localicPreimage_of_subset fun x hx ↦ ?_ :
        sInf {S : Sublocale L | ∃ R ∈ 𝒜, S = localicPreimage f (R : Set M)} ≤ _)
        (Sublocale.mem_sInf.mpr ?_)
      · rw [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_sInf]; intro R hR
        exact coe_localicPreimage_subset_of_sInfClosed
          (preimage_sInfClosed_of_preservesAllInf hinf fun _ hs ↦ R.sInf_mem hs)
          (Sublocale.mem_sInf.mp hx _ ⟨R, ⟨hR, rfl⟩⟩)
      rintro _ ⟨R, ⟨⟨b, d, hR⟩, hTR⟩, rfl⟩; subst hR
      have hcR : (b ⇨ c) ⊓ (d ⊔ c) = c := by
        have htmp := sublocale_toNucleus_apply_of_mem (hTR hcT)
        rwa [openSublocale_sup_closedSublocale_toNucleus] at htmp
      have hle_e : leftAdjoint f (d ⊔ c) ≤
          (leftAdjoint f b ⇨ leftAdjoint f c) ⇨ leftAdjoint f c := by
        rw [← hhimp b c, le_himp_iff]; change h (d ⊔ c) ⊓ h (b ⇨ c) ≤ h c
        rw [← map_inf h, inf_comm, hcR]
      have hfix_L : (leftAdjoint f b ⇨ leftAdjoint f c) ⊓ (leftAdjoint f d ⊔ leftAdjoint f c) =
          leftAdjoint f c := by
        change (leftAdjoint f b ⇨ leftAdjoint f c) ⊓ (h d ⊔ h c) = leftAdjoint f c; rw [← map_sup h]
        exact le_antisymm (by rw [inf_comm]; exact le_himp_iff.mp hle_e)
          (le_inf le_himp (OrderHomClass.mono h le_sup_right))
      refine (sup_le
        ((localicPreimage_openSublocale f hf b).symm.trans_le
          (localicPreimage_mono (SetLike.coe_subset_coe.mpr le_sup_left)))
        ((localicPreimage_closedSublocale f hf d).symm.trans_le
          (localicPreimage_mono (SetLike.coe_subset_coe.mpr le_sup_right))) :
        Sublocale.openSublocale (leftAdjoint f b) ⊔
          Sublocale.closedSublocale (leftAdjoint f d) ≤ _) ?_
      rw [← Sublocale.toSublocale_toNucleus
        (Sublocale.openSublocale (leftAdjoint f b) ⊔ Sublocale.closedSublocale (leftAdjoint f d)),
        Nucleus.mem_toSublocale]
      refine ⟨leftAdjoint f c, ?_⟩; rw [openSublocale_sup_closedSublocale_toNucleus]; exact hfix_L
    rwa [← sublocale_eq_sInf_openSublocale_sup_closedSublocale T] at hmem_sInf

/-- Remark 5.3 hierarchy (`lines 1024–1025`): every open localic map is sub-open. -/
theorem IsOpenMap.isSubOpen {f : L → M} (hf : IsLocalicMap f) (hopen : IsOpenMap f) :
    IsSubOpen f :=
  (((joyal_tierney_open_mapping_tfae hf).out 1 2 :
    IsOpenMap f ↔ IsCompleteHeytingHom (leftAdjoint f)).mp hopen).2.2

/-- Remark 5.3 hierarchy (`lines 1023–1024`): every sub-open localic map is hereditarily
skeletal. -/
theorem IsSubOpen.isHereditarilySkeletal {f : L → M} (hf : IsLocalicMap f)
    (hsub : IsSubOpen f) : IsHereditarilySkeletal f :=
  (isHereditarilySkeletal_iff_himp hf).mpr fun b c ↦ by rw [hsub b c]

/-- Remark 5.3 hierarchy (`lines 1022–1023`): every hereditarily skeletal localic map is nearly
open. -/
theorem IsHereditarilySkeletal.isNearlyOpen {f : L → M} (hf : IsLocalicMap f)
    (hhs : IsHereditarilySkeletal f) : IsNearlyOpen f := fun b ↦ by
  have heq := hhs (Sublocale.openSublocale b)
  rw [setClosure_coe_openSublocale b, localicPreimage_openSublocale f hf b,
    localicPreimage_closedSublocale f hf (bᶜ), setClosure_coe_openSublocale] at heq
  exact le_antisymm (Sublocale.closedSublocale_le_closedSublocale_iff.mp heq.le)
    (Sublocale.closedSublocale_le_closedSublocale_iff.mp heq.ge)

/-- Remark 5.3 hierarchy (`lines 1021–1022`): every nearly open map is skeletal. -/
theorem IsNearlyOpen.isSkeletal {f : L → M} (hno : IsNearlyOpen f) : IsSkeletal f :=
  fun b ↦ hno b ▸ rfl

/-- **Remark 5.3(4)** (`lines 1037–1045`): `f` is open iff
`⋁ {f^*(b) | 𝔬(b) ≤ T} = ⋁ {a | f[𝔬(a)] ≤ T}` for all `T : Sublocale M`. -/
theorem isOpenMap_iff_sSup_leftAdjoint_eq_sSup_open_factor {f : L → M}
    (hf : IsLocalicMap f) :
    IsOpenMap f ↔
      ∀ T : Sublocale M,
        sSup {a : L | ∃ b : M, Sublocale.openSublocale b ≤ T ∧ leftAdjoint f b = a} =
          sSup {a : L | localicImage f hf (Sublocale.openSublocale a) ≤ T} := by
  rw [isOpenMap_iff_commutes_setInterior_localicPreimage hf]; refine forall_congr' fun T ↦ ?_
  have hlhs : setInterior (localicPreimage f (T : Set M) : Set L) = Sublocale.openSublocale
      (sSup {a : L | localicImage f hf (Sublocale.openSublocale a) ≤ T}) := by
    rw [setInterior_def]; congr 2; ext a
    exact SetLike.coe_subset_coe.trans (localicImage_gc_localicPreimage f hf _ _).symm
  have hrhs : localicPreimage f (setInterior (T : Set M) : Set M) = Sublocale.openSublocale
      (sSup {a : L | ∃ b : M, Sublocale.openSublocale b ≤ T ∧ leftAdjoint f b = a}) := by
    rw [setInterior_def, localicPreimage_openSublocale f hf]; congr 1
    exact map_sSup (leftAdjointFrameHom f hf) _
  rw [hlhs, hrhs]; exact ⟨fun h ↦ le_antisymm (Sublocale.openSublocale_le_openSublocale_iff.mp h.ge)
    (Sublocale.openSublocale_le_openSublocale_iff.mp h.le), fun h ↦ by rw [h]⟩

/-! ### Lemma 5.4 and Proposition 5.5 -/

/-- **Lemma 5.4** (`lines 1048–1058`): for a meet-preserving map `f : L → M` and every
meet-subset `T : MeetSubset M`, `int(f⁻¹[T]) = int(f_{-1}[T])`. -/
theorem setInterior_preimage_eq_setInterior_localicPreimage {f : L → M}
    (hf : PreservesAllInf f) (T : MeetSubset M) :
    setInterior (f ⁻¹' (T : Set M)) =
      setInterior (localicPreimage f (T : Set M) : Set L) := by
  refine le_antisymm ?_ (setInterior_mono (coe_localicPreimage_subset_of_sInfClosed
    (preimage_sInfClosed_of_preservesAllInf hf fun _ hs ↦ T.sInf_mem hs)))
  rw [setInterior_def, setInterior_def, Sublocale.openSublocale_le_openSublocale_iff]
  exact sSup_le_sSup fun a ha ↦ SetLike.coe_subset_coe.mpr (le_localicPreimage_of_subset ha)

/-- **Proposition 5.5** (`lines 1061–1082`): a plain map `f : L → M` between locales is an open
localic map if and only if `(int(f⁻¹[T]))^# = f⁻¹[(int T)^#]` for every sublocale
`T : Sublocale M`. -/
theorem isOpenLocalicMap_iff_hnot_setInterior_preimage_eq_preimage_hnot (f : L → M) :
    IsOpenMap f ∧ IsLocalicMap f ↔
      ∀ T : Sublocale M,
        ((￢ setInterior (f ⁻¹' (T : Set M)) : Sublocale L) : Set L) =
          f ⁻¹' (((￢ setInterior (T : Set M)) : Sublocale M) : Set M) where
  mp := by
    rintro ⟨hopen, hf⟩ T
    have hint : setInterior (f ⁻¹' (T : Set M)) =
        localicPreimage f (setInterior (T : Set M) : Set M) :=
      (setInterior_preimage_eq_setInterior_localicPreimage
        (isLocalicMap_preservesAllInf hf) (MeetSubset.ofSublocale T)).trans
        ((isOpenMap_iff_commutes_setInterior_localicPreimage hf).mp hopen T)
    rw [hint, hnot_setInterior (T : Set M), setInterior_def (T : Set M),
      localicPreimage_openSublocale f hf,
      (Sublocale.isCompl_closedSublocale_openSublocale _).symm.hnot_eq,
      preimage_closedSublocale_of_galoisConnection (isLocalicMap_galoisConnection hf)]
  mpr h := by
    have hcl_pre : ∀ b : M, f ⁻¹' (Sublocale.closedSublocale b : Set M) =
        (Sublocale.closedSublocale (sSup {a : L | (Sublocale.openSublocale a : Set L) ⊆
          f ⁻¹' (Sublocale.openSublocale b : Set M)}) : Set L) := fun b ↦ by
      have hb := h (Sublocale.openSublocale b)
      rw [setInterior_openSublocale b,
        (Sublocale.isCompl_closedSublocale_openSublocale b).symm.hnot_eq, hnot_setInterior] at hb
      exact hb.symm
    have hinf : PreservesAllInf f :=
      (preservesAllInf_iff_preimage_closedSublocale f).mpr fun b ↦ ⟨_, hcl_pre b⟩
    have hgc := galoisConnection_leftAdjoint_of_preservesAllInf hinf
    have hint_open : ∀ b : M,
        setInterior (f ⁻¹' (Sublocale.openSublocale b : Set M)) =
          Sublocale.openSublocale (leftAdjoint f b) := fun b ↦ by
      have hgc' : GaloisConnection
          (fun y : M ↦ sSup {a : L | (Sublocale.openSublocale a : Set L) ⊆
            f ⁻¹' (Sublocale.openSublocale y : Set M)}) f := fun y x ↦ by
        have hx : x ∈ f ⁻¹' (Sublocale.closedSublocale y : Set M) ↔
            x ∈ (Sublocale.closedSublocale (sSup {a : L | (Sublocale.openSublocale a : Set L) ⊆
              f ⁻¹' (Sublocale.openSublocale y : Set M)}) : Set L) := by rw [hcl_pre y]
        simpa only [Set.mem_preimage, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff]
          using hx.symm
      rw [setInterior_def, congrFun (leftAdjoint_eq_of_galoisConnection hgc') b]
    have hf : IsLocalicMap f := by
      refine (isLocalicMap_iff_preservesAllInf_and_L1_L2 f).mpr ⟨hinf, ?_, ?_⟩
      · intro a ha
        have hmem : a ∈ f ⁻¹' (Sublocale.closedSublocale (⊤ : M) : Set M) := by simp [ha]
        rw [hcl_pre ⊤, SetLike.mem_coe, Sublocale.mem_closedSublocale_iff] at hmem
        exact top_unique ((le_sSup (show (⊤ : L) ∈ {x : L | (Sublocale.openSublocale x : Set L) ⊆
          f ⁻¹' (Sublocale.openSublocale (⊤ : M) : Set M)} from fun _ _ ↦ by simp)).trans hmem)
      · intro b x; let z : L := leftAdjoint f b ⇨ x
        have hz_sub : (Sublocale.openSublocale (leftAdjoint f b) : Set L) ⊆
            f ⁻¹' (Sublocale.openSublocale b : Set M) := hint_open b ▸
          setInterior_subset_of_meetSubset
            (meetSubsetPreimage f hinf (MeetSubset.ofSublocale (Sublocale.openSublocale b)))
        have hfz : b ⇨ f z = f z := Sublocale.mem_openSublocale_iff.mp
          (hz_sub (Sublocale.mem_openSublocale_iff.mpr (by rw [himp_himp, inf_idem])))
        refine le_antisymm ?_ (by rw [← hfz]; exact himp_le_himp_left (hgc.monotone_u le_himp))
        rw [le_himp_iff]
        have hpair : f (z ⊓ leftAdjoint f b) = f z ⊓ f (leftAdjoint f b) := by
          simpa [sInf_pair, Set.image_pair] using hinf {z, leftAdjoint f b}
        calc f z ⊓ b ≤ f z ⊓ f (leftAdjoint f b) := inf_le_inf_left (f z) (hgc.le_u_l b)
          _ = f (z ⊓ leftAdjoint f b) := hpair.symm
          _ ≤ f x := hgc.monotone_u himp_inf_le
    refine ⟨?_, hf⟩; rw [isOpenMap_iff_commutes_setInterior_localicPreimage hf]; intro T
    have hL : (￢ setInterior (f ⁻¹' (T : Set M)) : Sublocale L) =
        ￢ setInterior (localicPreimage f (T : Set M) : Set L) :=
      congrArg (fun S ↦ (￢ S : Sublocale L))
        (setInterior_preimage_eq_setInterior_localicPreimage hinf (MeetSubset.ofSublocale T))
    have hR : (￢ localicPreimage f (setInterior (T : Set M) : Set M) : Sublocale L) =
        ￢ setInterior (localicPreimage f (T : Set M) : Set L) := by
      apply SetLike.coe_injective
      rw [setInterior_def (T : Set M), localicPreimage_openSublocale f hf,
        (Sublocale.isCompl_closedSublocale_openSublocale _).symm.hnot_eq,
        ← preimage_closedSublocale_of_galoisConnection (isLocalicMap_galoisConnection hf),
        ← (Sublocale.isCompl_closedSublocale_openSublocale _).symm.hnot_eq,
        ← setInterior_def (T : Set M), ← h T, ← hL]
    let a : L := sSup {x : L | (Sublocale.openSublocale x : Set L) ⊆
      (localicPreimage f (T : Set M) : Set L)}
    let b : M := sSup {y : M | (Sublocale.openSublocale y : Set M) ⊆ (T : Set M)}
    have hcl_eq : Sublocale.closedSublocale (leftAdjoint f b) = Sublocale.closedSublocale a := by
      have h1 : (￢ localicPreimage f (setInterior (T : Set M) : Set M) : Sublocale L) =
          Sublocale.closedSublocale (leftAdjoint f b) := by
        rw [setInterior_def (T : Set M), localicPreimage_openSublocale f hf]
        exact (Sublocale.isCompl_closedSublocale_openSublocale _).symm.hnot_eq
      rwa [h1, hnot_setInterior _] at hR
    have hab : leftAdjoint f b = a := le_antisymm
      (Sublocale.closedSublocale_le_closedSublocale_iff.mp hcl_eq.ge)
      (Sublocale.closedSublocale_le_closedSublocale_iff.mp hcl_eq.le)
    rw [setInterior_def (localicPreimage f (T : Set M) : Set L),
      setInterior_def (T : Set M), localicPreimage_openSublocale f hf, hab]

end PreimageCommutativity

section SingleLocale

/-! ### Booleanization counterexample (Remark 5.3(1)) and Dissolution functor (Remark 5.7) -/

/-- The Booleanization embedding `ℬ(M) ↪ M` of a frame `M` (Remark 5.3(1), `line 998`). -/
def booleanizationEmbedding (M : Type*) [Order.Frame M] :
    ↥(Sublocale.booleanization : Sublocale M) → M := Subtype.val

/-- The Booleanization embedding `ℬ(M) ↪ M` is a localic map with left adjoint
`Sublocale.booleanization.restrict`. -/
theorem isLocalicMap_booleanizationEmbedding (M : Type*) [Order.Frame M] :
    IsLocalicMap (booleanizationEmbedding M) := by
  refine ⟨(Sublocale.booleanization : Sublocale M).restrict, fun b s ↦ ?_⟩
  rw [← Subtype.coe_le_coe]
  change (Sublocale.booleanization : Sublocale M).toNucleus b ≤ s.1 ↔ b ≤ s.1
  rw [Sublocale.toNucleus_booleanization, Nucleus.doubleNegation_apply]
  refine ⟨le_compl_compl.trans, fun h ↦ ?_⟩
  rw [← Sublocale.mem_booleanization_iff.mp s.2]; exact compl_le_compl (compl_le_compl h)

private lemma compl_compl_eq_compl_himp {M : Type*} [Order.Frame M] (x : M) : xᶜᶜ = xᶜ ⇨ x := by
  refine le_antisymm
    (le_himp_iff.mpr (((inf_comm xᶜᶜ xᶜ).trans (inf_compl_eq_bot (a := xᶜ))).trans_le bot_le)) ?_
  rw [← himp_bot (a := xᶜ), le_himp_iff]
  exact (le_inf himp_inf_le inf_le_right).trans ((inf_compl_eq_bot (a := x)).trans_le bot_le)

/-- Remark 5.3(1) (`line 998`): the Booleanization embedding `ℬ(M) ↪ M` is hereditarily
skeletal for every frame `M`. -/
theorem isHereditarilySkeletal_booleanizationEmbedding (M : Type*) [Order.Frame M] :
    IsHereditarilySkeletal (booleanizationEmbedding M) := by
  have h13 : IsHereditarilySkeletal (booleanizationEmbedding M) ↔ ∀ T : Sublocale M,
      leftAdjoint (booleanizationEmbedding M) (sInf (T : Set M)) ∈
        localicPreimage (booleanizationEmbedding M) (T : Set M) :=
    (isHereditarilySkeletal_tfae (isLocalicMap_booleanizationEmbedding M)).out 1 3
  rw [h13]; intro T; let b₀ : M := sInf (T : Set M)
  have hb₀cc : b₀ᶜᶜ ∈ T := by
    rw [compl_compl_eq_compl_himp]; exact T.himp_mem (T.sInf_mem Set.Subset.rfl)
  have hval : ((leftAdjoint (booleanizationEmbedding M) b₀ :
      (Sublocale.booleanization : Sublocale M)) : M) = b₀ᶜᶜ := by
    change (Sublocale.booleanization : Sublocale M).toNucleus b₀ = b₀ᶜᶜ
    rw [Sublocale.toNucleus_booleanization, Nucleus.doubleNegation_apply]
  refine le_localicPreimage_of_subset (fun s hs ↦ ?_) (Sublocale.mem_closedSublocale_iff.mpr le_rfl)
  have hle : b₀ᶜᶜ ≤ s.1 := hval ▸ Subtype.coe_le_coe.mpr (Sublocale.mem_closedSublocale_iff.mp hs)
  have hseq : s.1ᶜ ⇨ b₀ᶜᶜ = s.1 := by
    refine le_antisymm ?_ (le_himp_iff.mpr ((inf_compl_eq_bot (a := s.1)).trans_le bot_le))
    have h1 : (s.1ᶜ ⇨ b₀ᶜᶜ) ≤ s.1ᶜᶜ := by
      rw [← himp_bot (a := s.1ᶜ), le_himp_iff]
      calc (s.1ᶜ ⇨ b₀ᶜᶜ) ⊓ s.1ᶜ ≤ b₀ᶜᶜ ⊓ s.1ᶜ := le_inf himp_inf_le inf_le_right
        _ ≤ s.1 ⊓ s.1ᶜ := inf_le_inf_right s.1ᶜ hle
        _ = ⊥ := inf_compl_eq_bot
    exact h1.trans_eq (Sublocale.mem_booleanization_iff.mp s.2)
  change s.1 ∈ T; rw [← hseq]; exact T.himp_mem hb₀cc

private abbrev CofiniteOpens := TopologicalSpace.Opens (CofiniteTopology ℕ)

private def cofiniteComplOpen (p : CofiniteTopology ℕ) : CofiniteOpens :=
  ⟨{p}ᶜ, CofiniteTopology.isOpen_iff'.mpr (Or.inr (by simp))⟩

private lemma cofiniteComplOpen_not_mem_booleanization (p : CofiniteTopology ℕ) :
    cofiniteComplOpen p ∉ (Sublocale.booleanization : Sublocale CofiniteOpens) := by
  have hZc : ((cofiniteComplOpen p)ᶜ : CofiniteOpens) = ⊥ := by
    refine TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
    let X : CofiniteOpens := (cofiniteComplOpen p)ᶜ
    have hdisj : {p}ᶜ ∩ (X : Set (CofiniteTopology ℕ)) = ∅ := congrArg
      (fun S : CofiniteOpens ↦ (S : Set (CofiniteTopology ℕ)))
      (inf_compl_eq_bot (a := cofiniteComplOpen p))
    have hsub : (X : Set (CofiniteTopology ℕ)) ⊆ {p} := fun y hy ↦ by_contra fun hyp ↦ by
      have : y ∈ {p}ᶜ ∩ (X : Set (CofiniteTopology ℕ)) := ⟨hyp, hy⟩; rw [hdisj] at this; exact this
    rcases CofiniteTopology.isOpen_iff'.mp X.isOpen with hemp | hfin
    · have hx' : x ∈ (X : Set (CofiniteTopology ℕ)) := hx; rw [hemp] at hx'; exact hx'
    · exact @Set.infinite_univ (CofiniteTopology ℕ)
        (CofiniteTopology.of.infinite_iff.mp inferInstance)
        (((Set.finite_singleton p).union hfin).subset (by
          rw [← Set.union_compl_self (X : Set (CofiniteTopology ℕ))]
          exact Set.union_subset (hsub.trans Set.subset_union_left) Set.subset_union_right))
  rw [Sublocale.mem_booleanization_iff, hZc, compl_bot]; intro htop
  have hmem : p ∈ ((⊤ : CofiniteOpens) : Set (CofiniteTopology ℕ)) := trivial
  rw [htop] at hmem; exact hmem rfl

/-- Remark 5.3(1) (`line 999`): on `M = TopologicalSpace.Opens (CofiniteTopology ℕ)`, the
Booleanization embedding `ℬ(M) ↪ M` is not open. -/
theorem not_isOpenMap_booleanizationEmbedding_cofinite_nat :
    ¬ IsOpenMap (booleanizationEmbedding (TopologicalSpace.Opens (CofiniteTopology ℕ))) := by
  intro hopen; rcases hopen ⊤ with ⟨U, hU⟩
  have hrange : (booleanizationEmbedding CofiniteOpens) ''
      (Sublocale.openSublocale (⊤ : (Sublocale.booleanization : Sublocale CofiniteOpens)) :
        Set _) = ((Sublocale.booleanization : Sublocale CofiniteOpens) : Set CofiniteOpens) := by
    ext x; simp [booleanizationEmbedding]
  rw [hrange] at hU
  have heq : ∀ X : CofiniteOpens,
      X ∈ (Sublocale.booleanization : Sublocale CofiniteOpens) ↔ U ⇨ X = X := fun X ↦ by
    rw [← SetLike.mem_coe, hU, SetLike.mem_coe, Sublocale.mem_openSublocale_iff]
  have hUc : Uᶜ = ⊥ := by
    rw [← himp_bot]
    exact (heq ⊥).mp (Sublocale.mem_booleanization_iff.mpr (by rw [compl_bot, compl_top]))
  have hUne : (U : Set (CofiniteTopology ℕ)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    have hUbot : U = ⊥ := TopologicalSpace.Opens.ext hemp
    rw [hUbot, compl_bot] at hUc; exact bot_ne_top hUc.symm
  rcases hUne with ⟨p, hpU⟩
  refine cofiniteComplOpen_not_mem_booleanization p ((heq (cofiniteComplOpen p)).mpr ?_)
  refine le_antisymm (fun x hx hxp ↦ ?_) le_himp; rw [hxp] at hx
  exact (inf_himp_le (a := U) (b := cofiniteComplOpen p)
    (⟨hpU, hx⟩ : p ∈ (U ⊓ (U ⇨ cofiniteComplOpen p) : CofiniteOpens))) rfl

/-- The dissolution frame `𝒯(L) = 𝒮(L)ᵒᵈ` of a locale `L` (Remark 5.7, `line 1118`). -/
abbrev DissolutionFrame (L : Type*) [Order.Frame L] : Type _ := (Sublocale L)ᵒᵈ

/-- Action `𝒯(f) = f[-]` of the dissolution functor `𝒯 : Loc → Loc` on a localic map
`f : L → M`. -/
def dissolutionMap {L M : Type*} [Order.Frame L] [Order.Frame M] (f : L → M)
    (hf : IsLocalicMap f) : DissolutionFrame L → DissolutionFrame M :=
  fun S ↦ OrderDual.toDual (localicImage f hf (OrderDual.ofDual S))

/-- The dissolving map `γ_L : 𝒯(L) → L` sending `S ↦ ⋀ S` (Remark 5.7, `line 1118`). -/
def dissolvingMap (L : Type*) [Order.Frame L] : DissolutionFrame L → L :=
  fun S ↦ sInf ((OrderDual.ofDual S : Sublocale L) : Set L)

/-- Remark 5.7 (`lines 1118–1129`): each dissolving map `γ_L : 𝒯(L) → L` is a localic map,
being right adjoint to the closed-sublocale frame embedding `𝔠_L : a ↦ 𝔠(a)`. -/
theorem isLocalicMap_dissolvingMap (L : Type*) [Order.Frame L] :
    IsLocalicMap (dissolvingMap L) := by
  let cfL : FrameHom L (DissolutionFrame L) :=
    { toFun := fun a ↦ OrderDual.toDual (Sublocale.closedSublocale a)
      map_inf' := fun a b ↦ OrderDual.ofDual.injective <| by
        change Sublocale.closedSublocale (a ⊓ b) =
          Sublocale.closedSublocale a ⊔ Sublocale.closedSublocale b
        rw [Sublocale.closedSublocale_def, Sublocale.closedSublocale_def,
          Sublocale.closedSublocale_def, Nucleus.closedNucleus_inf, inf_toSublocale_eq_sup]
      map_top' := OrderDual.ofDual.injective <| by
        change Sublocale.closedSublocale (⊤ : L) = ⊥
        rw [Sublocale.closedSublocale_def, Nucleus.closedNucleus_top]
        refine le_antisymm ?_ bot_le
        rw [← Sublocale.toNucleus_le_toNucleus, Nucleus.toNucleus_toSublocale]; exact le_top
      map_sSup' := fun s ↦ OrderDual.ofDual.injective <| by
        change Sublocale.closedSublocale (sSup s) =
          sInf ((fun a ↦ Sublocale.closedSublocale a) '' s)
        rw [Sublocale.closedSublocale_def, Nucleus.closedNucleus_sSup]
        refine le_antisymm (le_sInf ?_) ?_
        · rintro _ ⟨a, ha, rfl⟩; dsimp only
          rw [Sublocale.closedSublocale_def, Nucleus.toSublocale_le_toSublocale]
          exact le_sSup ⟨a, ha, rfl⟩
        · rw [← Sublocale.toNucleus_le_toNucleus, Nucleus.toNucleus_toSublocale]
          refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
          rw [← Sublocale.toNucleus_closedSublocale, Sublocale.toNucleus_le_toNucleus]
          exact sInf_le ⟨a, ha, rfl⟩ }
  refine ⟨cfL, fun a S ↦ ?_⟩
  change OrderDual.ofDual S ≤ Sublocale.closedSublocale a ↔
    a ≤ sInf ((OrderDual.ofDual S : Sublocale L) : Set L)
  rw [le_sInf_iff]; exact ⟨fun h x hx ↦ Sublocale.mem_closedSublocale_iff.mp (h hx),
    fun h x hx ↦ Sublocale.mem_closedSublocale_iff.mpr (h x hx)⟩

/-- Remark 5.7 (`lines 1119–1123`): naturality square `f ∘ γ_L = γ_M ∘ 𝒯(f)`. -/
theorem dissolvingMap_naturality {L M : Type*} [Order.Frame L] [Order.Frame M] {f : L → M}
    (hf : IsLocalicMap f) (S : DissolutionFrame L) :
    f (dissolvingMap L S) = dissolvingMap M (dissolutionMap f hf S) := by
  dsimp [dissolvingMap, dissolutionMap]; rw [isLocalicMap_preservesAllInf hf]

/-- Remark 5.7 (`line 1132`): for every localic map `f : L → M`,
`f^* ∘ γ_M ≤ γ_L ∘ f_{-1}[-]` (i.e. `γ_L(f_{-1}[T]) ≥ f^*(γ_M(T))` in `L`). -/
theorem dissolvingMap_leftAdjoint_ineq {L M : Type*} [Order.Frame L] [Order.Frame M] {f : L → M}
    (hf : IsLocalicMap f) (T : DissolutionFrame M) :
    leftAdjoint f (dissolvingMap M T) ≤
      dissolvingMap L
        (OrderDual.toDual (localicPreimage f ((OrderDual.ofDual T : Sublocale M) : Set M))) :=
  (isLocalicMap_galoisConnection hf).le_iff_le.mpr (sInf_le
    (coe_localicPreimage_subset_of_sInfClosed
      (preimage_sInfClosed_of_preservesAllInf (isLocalicMap_preservesAllInf hf)
        fun _ hs ↦ (OrderDual.ofDual T).sInf_mem hs)
      ((localicPreimage f ((OrderDual.ofDual T : Sublocale M) : Set M)).sInf_mem Set.Subset.rfl)))

/-- Remark 5.7 (`lines 1133–1136`): `f` is hereditarily skeletal if and only
if `γ_L ∘ f_{-1}[-] = f^* ∘ γ_M`. -/
theorem dissolvingMap_leftAdjoint_eq_iff_isHereditarilySkeletal {L M : Type*} [Order.Frame L]
    [Order.Frame M] {f : L → M} (hf : IsLocalicMap f) :
    (∀ T : DissolutionFrame M,
      leftAdjoint f (dissolvingMap M T) =
        dissolvingMap L
          (OrderDual.toDual (localicPreimage f ((OrderDual.ofDual T : Sublocale M) : Set M)))) ↔
      IsHereditarilySkeletal f := by
  have h21 : (∀ T : Sublocale M,
      sInf (localicPreimage f (T : Set M) : Set L) ≤ leftAdjoint f (sInf (T : Set M))) ↔
      IsHereditarilySkeletal f := (isHereditarilySkeletal_tfae hf).out 2 1
  rw [← h21]; exact ⟨fun h S ↦ le_of_eq (h (OrderDual.toDual S)).symm, fun h T ↦ le_antisymm
    (dissolvingMap_leftAdjoint_ineq hf T) (h (OrderDual.ofDual T))⟩

/-- Remark 5.7 (`lines 1138–1140`): when `f` is open with `f_! ⊣ f^*`,
`f_!(γ_L(f_{-1}[T])) ≤ γ_M(T)` for every `T : DissolutionFrame M`. -/
theorem dissolvingMap_open_ineq {L M : Type*} [Order.Frame L] [Order.Frame M] {f : L → M}
    (hf : IsLocalicMap f) (hopen : IsOpenMap f) {f_bang : L → M}
    (hgc : GaloisConnection f_bang (leftAdjoint f)) (T : DissolutionFrame M) :
    f_bang (dissolvingMap L
      (OrderDual.toDual (localicPreimage f ((OrderDual.ofDual T : Sublocale M) : Set M)))) ≤
      dissolvingMap M T := by
  rw [hgc.le_iff_le, (dissolvingMap_leftAdjoint_eq_iff_isHereditarilySkeletal hf).mpr
    (commutes_setClosure_localicPreimage_of_isOpenMap hf hopen) T]

end SingleLocale

end Papers.arxiv_2603_27330
