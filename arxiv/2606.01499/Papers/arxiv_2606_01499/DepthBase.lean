module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.CantorBendixson
public import Papers.arxiv_2606_01499.Recurrence

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Transfinite Depth Hierarchies and Countable Stabilization

This module formalizes the general transfinite depth hierarchies and stabilization theory from
Section 1 and the opening of Section 4 of Ethan Akin, *Realizing Arbitrary Depth*
(`arXiv:2606.01499v2`):

1. The transfinite decreasing sequence `transfiniteSet z α` starting from `Set.univ` for an
   arbitrary set operator `z : Set X → Set X`, its basic structural properties (antitonicity,
   closedness, forward invariance, $f$-invariance), countable stabilization `ordinalDepth` on
   second-countable spaces, and specializations `transfiniteCB`, `transfiniteBN`, `transfiniteBL`,
   `transfiniteBLPM` with depths `depthCB`, `depthBN`, `depthBL`, `depthBLPM`.
2. Comparison with Mathlib's `Dynamics.transfiniteNonwanderingSet` and
   `iteratedDerivedSet`, the inequality `depthBL f ≤ depthBN f` via Birkhoff's
   center theorem, and emptiness and non-limit depth properties of `depthCB X` for countable
   compact Hausdorff spaces.

## Main declarations

- `transfiniteSet`, `ordinalDepth`: transfinite operator iteration from `Set.univ` and
  stabilization ordinal.
- `transfiniteCB`, `transfiniteBN`, `transfiniteBL`, `transfiniteBLPM`, `depthCB`, `depthBN`,
  `depthBL`, `depthBLPM`: Cantor--Bendixson and Birkhoff hierarchies and depths.
- `transfiniteBN_eq_transfiniteNonwanderingSet`, `transfiniteCB_eq_iteratedDerivedSet`,
  `depthBL_le_depthBN`, `transfiniteCB_depthCB_eq_empty`, `not_isSuccLimit_depthCB`:
  hierarchy bridges, Birkhoff center comparison, and countable Cantor--Bendixson properties.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex`:

- `eq0.01`, Section 1 (lines 130–160) & `eq3.01`–`eq3.02`: `transfiniteSet`, `ordinalDepth`,
  `transfiniteCB`, `transfiniteBN`, `transfiniteBL`, `transfiniteBLPM`, `depthCB`, `depthBN`,
  `depthBL`, `depthBLPM`, `depthBL_le_depthBN`, `transfiniteCB_depthCB_eq_empty`,
  `not_isSuccLimit_depthCB`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Ordinal Cardinal
open scoped Topology

universe u

section TransfiniteHierarchy

/-- The transfinite decreasing sequence starting from `Set.univ` for an operator
$z : \mathcal{P}(X) \to \mathcal{P}(X)$, defined by $X_0 = X$, $X_{\alpha + 1} = z(X_\alpha)$,
and $X_\alpha = \bigcap_{\beta < \alpha} X_\beta$ at limit ordinals $\alpha$. -/
noncomputable def transfiniteSet {X : Type u} (z : Set X → Set X) (α : Ordinal.{u}) : Set X :=
  Ordinal.limitRecOn α Set.univ (fun _ S ↦ z S)
    (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.1 β.2)

/-- Definitional unfolding of `transfiniteSet` via `Ordinal.limitRecOn`. -/
lemma transfiniteSet_def {X : Type u} (z : Set X → Set X) (α : Ordinal.{u}) :
    transfiniteSet z α =
      Ordinal.limitRecOn (motive := fun _ ↦ Set X) α Set.univ (fun _ S ↦ z S)
        (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.1 β.2) :=
  rfl

/-- Stage zero of `transfiniteSet` is `Set.univ`. -/
@[simp, grind =]
theorem transfiniteSet_zero {X : Type u} (z : Set X → Set X) :
    transfiniteSet z 0 = Set.univ :=
  Ordinal.limitRecOn_zero ..

/-- Successor stage $\alpha + 1$ of `transfiniteSet`. -/
@[simp, grind =]
theorem transfiniteSet_add_one {X : Type u} (z : Set X → Set X) (α : Ordinal.{u}) :
    transfiniteSet z (α + 1) = z (transfiniteSet z α) :=
  Ordinal.limitRecOn_add_one ..

/-- `Order.succ` characterization of successor stages of `transfiniteSet`. -/
theorem transfiniteSet_succ {X : Type u} (z : Set X → Set X) (α : Ordinal.{u}) :
    transfiniteSet z (Order.succ α) = z (transfiniteSet z α) :=
  Ordinal.limitRecOn_add_one ..

/-- Limit-ordinal characterization of `transfiniteSet`. -/
theorem transfiniteSet_limit {X : Type u} (z : Set X → Set X) {α : Ordinal.{u}}
    (hα : Order.IsSuccLimit α) :
    transfiniteSet z α = ⋂ β < α, transfiniteSet z β := by
  have h := Ordinal.limitRecOn_limit (motive := fun _ ↦ Set X) α Set.univ
    (fun _ S ↦ z S) (fun o _ ih ↦ ⋂ β : Set.Iio o, ih β.1 β.2) hα
  exact h.trans (biInter_eq_iInter (Set.Iio α) (fun β _ ↦ transfiniteSet z β)).symm

/-- For any contracting operator (`∀ S, z S ⊆ S`), `transfiniteSet z` is antitone. -/
theorem antitone_transfiniteSet {X : Type u} {z : Set X → Set X} (hz : ∀ S : Set X, z S ⊆ S) :
    Antitone (transfiniteSet z) := by
  intro β α hβα
  induction α using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hβα]
  | add_one γ ih =>
    rcases Order.le_succ_iff_eq_or_le.mp hβα with rfl | hβγ
    · exact Subset.rfl
    · rw [transfiniteSet_add_one]
      exact (hz _).trans (ih hβγ)
  | limit γ hγ _ =>
    rcases hβα.eq_or_lt with rfl | hβγ
    · exact Subset.rfl
    · rw [transfiniteSet_limit z hγ]
      exact iInter₂_subset β hβγ

/-- If $z$ preserves closedness, then every stage `transfiniteSet z α` is closed. -/
theorem isClosed_transfiniteSet {X : Type u} [TopologicalSpace X] {z : Set X → Set X}
    (hz : ∀ S : Set X, IsClosed S → IsClosed (z S)) (α : Ordinal.{u}) :
    IsClosed (transfiniteSet z α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [transfiniteSet_zero]; exact isClosed_univ
  | add_one γ ih => rw [transfiniteSet_add_one]; exact hz _ ih
  | limit γ hγ ih =>
    rw [transfiniteSet_limit z hγ]
    exact isClosed_iInter fun β ↦ isClosed_iInter fun hβ ↦ ih β hβ

/-- If $z$ preserves forward $f$-invariance (`MapsTo f S S`), then every stage
`transfiniteSet z α` is forward $f$-invariant. -/
theorem mapsTo_transfiniteSet {X : Type u} {f : X → X} {z : Set X → Set X}
    (hz : ∀ S : Set X, MapsTo f S S → MapsTo f (z S) (z S)) (α : Ordinal.{u}) :
    MapsTo f (transfiniteSet z α) (transfiniteSet z α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [transfiniteSet_zero]; exact mapsTo_univ f Set.univ
  | add_one γ ih => rw [transfiniteSet_add_one]; exact hz _ ih
  | limit γ hγ ih =>
    rw [transfiniteSet_limit z hγ]
    intro x hx
    rw [mem_iInter₂] at hx ⊢
    exact fun β hβ ↦ ih β hβ (hx β hβ)

/-- If $f$ is a bijection and $z$ preserves $f'' S = S$, then `f '' transfiniteSet z α` equals
`transfiniteSet z α`. -/
theorem image_transfiniteSet_eq {X : Type u} {f : X → X} (hf : Function.Bijective f)
    {z : Set X → Set X} (hz : ∀ S : Set X, f '' S = S → f '' z S = z S) (α : Ordinal.{u}) :
    f '' transfiniteSet z α = transfiniteSet z α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [transfiniteSet_zero, Set.image_univ, hf.surjective.range_eq]
  | add_one γ ih =>
    rw [transfiniteSet_add_one]
    exact hz _ ih
  | limit γ hγ ih =>
    rw [transfiniteSet_limit z hγ]
    ext y
    obtain ⟨x, rfl⟩ := hf.surjective y
    simp only [mem_image, mem_iInter, hf.injective.eq_iff, exists_eq_right]
    refine forall₂_congr fun β hβ ↦ ?_
    have hmem := Set.ext_iff.mp (ih β hβ) (f x)
    simpa only [mem_image, hf.injective.eq_iff, exists_eq_right] using hmem

/-- Existence of a stabilization ordinal for any contracting operator (`∀ S, z S ⊆ S`). -/
theorem exists_stabilization_transfiniteSet {X : Type u} {z : Set X → Set X}
    (hz : ∀ S : Set X, z S ⊆ S) :
    ∃ γ : Ordinal.{u}, transfiniteSet z (γ + 1) = transfiniteSet z γ := by
  have h_ninj := Cardinal.not_injective_limitation_set (α := Set X) (transfiniteSet z)
  rw [Set.injOn_iff_injective, Function.not_injective_iff] at h_ninj
  rcases h_ninj with ⟨a, b, hab, hne⟩
  change transfiniteSet z a.1 = transfiniteSet z b.1 at hab
  have hanti := antitone_transfiniteSet hz
  rcases lt_or_gt_of_ne (fun heq ↦ hne (Subtype.ext heq)) with hlt | hlt
  · refine ⟨a.1, Subset.antisymm (hanti le_self_add) ?_⟩
    have h1 : transfiniteSet z b.1 ⊆ transfiniteSet z (a.1 + 1) :=
      hanti (Order.add_one_le_of_lt hlt)
    rwa [← hab] at h1
  · refine ⟨b.1, Subset.antisymm (hanti le_self_add) ?_⟩
    have h1 : transfiniteSet z a.1 ⊆ transfiniteSet z (b.1 + 1) :=
      hanti (Order.add_one_le_of_lt hlt)
    rwa [hab] at h1

private lemma transfiniteSet_eq_of_succ_eq {X : Type u} {z : Set X → Set X}
    (hz : ∀ S : Set X, z S ⊆ S) {γ : Ordinal.{u}}
    (hγ : transfiniteSet z (γ + 1) = transfiniteSet z γ)
    {δ : Ordinal.{u}} (hγδ : γ ≤ δ) :
    transfiniteSet z δ = transfiniteSet z γ := by
  induction δ using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hγδ]
  | add_one β ih =>
    rcases Order.le_succ_iff_eq_or_le.mp hγδ with rfl | hγβ
    · rfl
    · rw [transfiniteSet_add_one z β, ih hγβ, ← transfiniteSet_add_one z γ, hγ]
  | limit β hβ ih =>
    rcases hγδ.eq_or_lt with rfl | _
    · rfl
    · refine Subset.antisymm (antitone_transfiniteSet hz hγδ) ?_
      rw [transfiniteSet_limit z hβ]
      exact subset_iInter₂ fun α hα ↦ by
        rcases le_or_gt γ α with hγα | hαγ
        · exact (ih α hα hγα).symm.subset
        · exact antitone_transfiniteSet hz hαγ.le

/-- **Countable Stabilization**: on any second-countable topological space $X$, for any contracting
closed-preserving operator $z$, there exists $\gamma < \omega_1$ such that
`transfiniteSet z (γ + 1) = transfiniteSet z γ`. -/
theorem exists_countable_stabilization_transfiniteSet {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] {z : Set X → Set X}
    (hz_sub : ∀ S : Set X, z S ⊆ S) (hz_cl : ∀ S : Set X, IsClosed S → IsClosed (z S)) :
    ∃ γ : Ordinal.{u}, γ < (Cardinal.aleph 1).ord ∧
      transfiniteSet z (γ + 1) = transfiniteSet z γ := by
  by_contra! h
  let B := TopologicalSpace.countableBasis X
  have hBbasis : IsTopologicalBasis B := isBasis_countableBasis X
  have _ : Countable B := (countable_countableBasis X).to_subtype
  let omega1 : Ordinal.{u} := (Cardinal.aleph 1).ord
  have hdrop : ∀ α : Set.Iio omega1, ∃ b : B,
      ((b : Set X) ∩ transfiniteSet z α.1).Nonempty ∧
      Disjoint (b : Set X) (transfiniteSet z (α.1 + 1)) := by
    intro α
    have hne : transfiniteSet z (α.1 + 1) ≠ transfiniteSet z α.1 := h α.1 α.2
    have hsub : transfiniteSet z (α.1 + 1) ⊆ transfiniteSet z α.1 :=
      antitone_transfiniteSet hz_sub (Order.le_succ α.1)
    rcases Set.exists_of_ssubset (ssubset_of_subset_of_ne hsub hne) with ⟨x, hxα, hxα1⟩
    have hopen : IsOpen (transfiniteSet z (α.1 + 1))ᶜ :=
      (isClosed_transfiniteSet hz_cl (α.1 + 1)).isOpen_compl
    rcases hBbasis.mem_nhds_iff.mp (hopen.mem_nhds hxα1) with ⟨b, hbB, hxb, hbsub⟩
    exact ⟨⟨b, hbB⟩, ⟨x, hxb, hxα⟩, Set.disjoint_left.mpr fun _ hyb hyP ↦ hbsub hyb hyP⟩
  choose φ hφ using hdrop
  have hφ_inj : Function.Injective φ := by
    intro α β hαβ
    rcases lt_trichotomy α β with hlt | heq | hgt
    · exfalso
      have hsub : transfiniteSet z β.1 ⊆ transfiniteSet z (α.1 + 1) :=
        antitone_transfiniteSet hz_sub (Order.succ_le_of_lt hlt)
      rcases (hφ β).1 with ⟨x, hxb, hxβ⟩
      have hxb' : x ∈ (φ α : Set X) := by rwa [hαβ]
      exact Set.disjoint_left.mp (hφ α).2 hxb' (hsub hxβ)
    · exact heq
    · exfalso
      have hsub : transfiniteSet z α.1 ⊆ transfiniteSet z (β.1 + 1) :=
        antitone_transfiniteSet hz_sub (Order.succ_le_of_lt hgt)
      rcases (hφ α).1 with ⟨x, hxa, hxα⟩
      have hxa' : x ∈ (φ β : Set X) := by rwa [← hαβ]
      exact Set.disjoint_left.mp (hφ β).2 hxa' (hsub hxα)
  have hcount_Iio : Countable (Set.Iio omega1) := Function.Injective.countable hφ_inj
  have hcard_Iio : Cardinal.mk.{u + 1} (Set.Iio omega1) ≤ Cardinal.aleph0.{u + 1} :=
    Cardinal.mk_le_aleph0_iff.mpr hcount_Iio
  have hcard_eq : Cardinal.mk.{u + 1} (Set.Iio omega1) =
      Cardinal.lift.{u + 1} (Cardinal.aleph 1 : Cardinal.{u}) := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  rw [hcard_eq, Cardinal.lift_le_aleph0] at hcard_Iio
  exact not_lt_of_ge hcard_Iio Cardinal.aleph0_lt_aleph_one

/-- Stabilization ordinal (associated depth) $\theta(X)$ of an operator $z : \mathcal{P}(X) \to
\mathcal{P}(X)$, defined as the least ordinal $\alpha$ such that
`transfiniteSet z (α + 1) = transfiniteSet z α`. -/
noncomputable def ordinalDepth {X : Type u} (z : Set X → Set X) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | transfiniteSet z (α + 1) = transfiniteSet z α}

/-- Definitional unfolding of `ordinalDepth`. -/
lemma ordinalDepth_def {X : Type u} (z : Set X → Set X) :
    ordinalDepth z = sInf {α : Ordinal.{u} | transfiniteSet z (α + 1) = transfiniteSet z α} :=
  rfl

/-- At `ordinalDepth z`, the sequence stabilizes:
`transfiniteSet z (ordinalDepth z + 1) = transfiniteSet z (ordinalDepth z)`. -/
theorem transfiniteSet_add_one_ordinalDepth {X : Type u} {z : Set X → Set X}
    (hz : ∀ S : Set X, z S ⊆ S) :
    transfiniteSet z (ordinalDepth z + 1) = transfiniteSet z (ordinalDepth z) :=
  csInf_mem (show {α : Ordinal.{u} | transfiniteSet z (α + 1) = transfiniteSet z α}.Nonempty from
    exists_stabilization_transfiniteSet hz)

/-- Beyond `ordinalDepth z`, all stages agree with the stage at `ordinalDepth z`. -/
theorem transfiniteSet_eq_of_ordinalDepth_le {X : Type u} {z : Set X → Set X}
    (hz : ∀ S : Set X, z S ⊆ S) {α : Ordinal.{u}} (hα : ordinalDepth z ≤ α) :
    transfiniteSet z α = transfiniteSet z (ordinalDepth z) :=
  transfiniteSet_eq_of_succ_eq hz (transfiniteSet_add_one_ordinalDepth hz) hα

/-- Characterization of `ordinalDepth z ≤ α`: an ordinal $\alpha$ is at least `ordinalDepth z` if
and only if `transfiniteSet z (α + 1) = transfiniteSet z α`. -/
theorem ordinalDepth_le_iff {X : Type u} {z : Set X → Set X}
    (hz : ∀ S : Set X, z S ⊆ S) {α : Ordinal.{u}} :
    ordinalDepth z ≤ α ↔ transfiniteSet z (α + 1) = transfiniteSet z α := by
  refine ⟨fun h ↦ ?_, fun h ↦ csInf_le' h⟩
  rw [transfiniteSet_eq_of_ordinalDepth_le hz (le_trans h le_self_add),
    transfiniteSet_eq_of_ordinalDepth_le hz h]

/-- Strict-descent characterization below `ordinalDepth z`. -/
theorem transfiniteSet_add_one_ne_of_lt_ordinalDepth {X : Type u} {z : Set X → Set X}
    (hz : ∀ S : Set X, z S ⊆ S) {α : Ordinal.{u}} (hα : α < ordinalDepth z) :
    transfiniteSet z (α + 1) ≠ transfiniteSet z α := by
  intro heq
  exact not_le_of_gt hα ((ordinalDepth_le_iff hz).mpr heq)

/-- On any second-countable space $X$, `ordinalDepth z < ω₁` for every contracting
closed-preserving operator $z$. -/
theorem lt_omega_one_ordinalDepth {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    {z : Set X → Set X} (hz_sub : ∀ S : Set X, z S ⊆ S)
    (hz_cl : ∀ S : Set X, IsClosed S → IsClosed (z S)) :
    ordinalDepth z < (Cardinal.aleph 1).ord := by
  rcases exists_countable_stabilization_transfiniteSet hz_sub hz_cl with ⟨γ, hγ, hstab⟩
  exact lt_of_le_of_lt ((ordinalDepth_le_iff hz_sub).mpr hstab) hγ

/-- On any second-countable space $X$, `ordinalDepth z` is a countable ordinal
(`(ordinalDepth z).card ≤ ℵ₀`). -/
theorem ordinalDepth_card_le_aleph0 {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    {z : Set X → Set X} (hz_sub : ∀ S : Set X, z S ⊆ S)
    (hz_cl : ∀ S : Set X, IsClosed S → IsClosed (z S)) :
    (ordinalDepth z).card ≤ ℵ₀ := by
  have hlt := lt_omega_one_ordinalDepth hz_sub hz_cl
  rw [Cardinal.ord_aleph, ← zero_add (1 : Ordinal)] at hlt
  simpa using (Ordinal.card_le_aleph_iff (x := ordinalDepth z) (y := 0)).mpr hlt

end TransfiniteHierarchy

section Specializations

/-- Transfinite Cantor--Bendixson hierarchy $(X_\alpha^{\mathrm{CB}})_\alpha$. -/
noncomputable def transfiniteCB (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) : Set X :=
  transfiniteSet cbStep α

/-- Definitional unfolding of `transfiniteCB`. -/
lemma transfiniteCB_def (X : Type u) [TopologicalSpace X] (α : Ordinal.{u}) :
    transfiniteCB X α = transfiniteSet cbStep α :=
  rfl

/-- Transfinite Birkhoff nonwandering hierarchy $(X_\alpha^{\mathrm{BN}})_\alpha$. -/
noncomputable def transfiniteBN {X : Type u} [TopologicalSpace X] (f : X → X)
    (α : Ordinal.{u}) : Set X :=
  transfiniteSet (nwStep f) α

/-- Definitional unfolding of `transfiniteBN`. -/
lemma transfiniteBN_def {X : Type u} [TopologicalSpace X] (f : X → X) (α : Ordinal.{u}) :
    transfiniteBN f α = transfiniteSet (nwStep f) α :=
  rfl

/-- Transfinite Birkhoff $\omega$-limit hierarchy $(X_\alpha^{\mathrm{BL}})_\alpha$. -/
noncomputable def transfiniteBL {X : Type u} [TopologicalSpace X] (f : X → X)
    (α : Ordinal.{u}) : Set X :=
  transfiniteSet (blStep f) α

/-- Definitional unfolding of `transfiniteBL`. -/
lemma transfiniteBL_def {X : Type u} [TopologicalSpace X] (f : X → X) (α : Ordinal.{u}) :
    transfiniteBL f α = transfiniteSet (blStep f) α :=
  rfl

/-- Transfinite symmetric Birkhoff limit hierarchy $(X_\alpha^{\mathrm{BL}\pm})_\alpha$. -/
noncomputable def transfiniteBLPM {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X)
    (α : Ordinal.{u}) : Set X :=
  transfiniteSet (blPMStep f) α

/-- Definitional unfolding of `transfiniteBLPM`. -/
lemma transfiniteBLPM_def {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) (α : Ordinal.{u}) :
    transfiniteBLPM f α = transfiniteSet (blPMStep f) α :=
  rfl

/-- Cantor--Bendixson depth $\theta_{\mathrm{CB}}(X)$. -/
noncomputable def depthCB (X : Type u) [TopologicalSpace X] : Ordinal.{u} :=
  ordinalDepth (cbStep (X := X))

/-- Definitional unfolding of `depthCB`. -/
lemma depthCB_def (X : Type u) [TopologicalSpace X] :
    depthCB X = ordinalDepth (cbStep (X := X)) :=
  rfl

/-- Birkhoff nonwandering depth $\theta_{\mathrm{BN}}(X, f)$. -/
noncomputable def depthBN {X : Type u} [TopologicalSpace X] (f : X → X) : Ordinal.{u} :=
  ordinalDepth (nwStep f)

/-- Definitional unfolding of `depthBN`. -/
lemma depthBN_def {X : Type u} [TopologicalSpace X] (f : X → X) :
    depthBN f = ordinalDepth (nwStep f) :=
  rfl

/-- Birkhoff $\omega$-limit depth $\theta_{\mathrm{BL}}(X, f)$. -/
noncomputable def depthBL {X : Type u} [TopologicalSpace X] (f : X → X) : Ordinal.{u} :=
  ordinalDepth (blStep f)

/-- Definitional unfolding of `depthBL`. -/
lemma depthBL_def {X : Type u} [TopologicalSpace X] (f : X → X) :
    depthBL f = ordinalDepth (blStep f) :=
  rfl

/-- Symmetric Birkhoff limit depth $\theta_{\mathrm{BL}\pm}(X, f)$. -/
noncomputable def depthBLPM {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) : Ordinal.{u} :=
  ordinalDepth (blPMStep f)

/-- Definitional unfolding of `depthBLPM`. -/
lemma depthBLPM_def {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) :
    depthBLPM f = ordinalDepth (blPMStep f) :=
  rfl

/-- `transfiniteBN` agrees with `Dynamics.transfiniteNonwanderingSet`. -/
theorem transfiniteBN_eq_transfiniteNonwanderingSet {X : Type u} [TopologicalSpace X] (f : X → X)
    (α : Ordinal.{u}) : transfiniteBN f α = Dynamics.transfiniteNonwanderingSet f α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [transfiniteBN_def]
  | add_one γ ih =>
    rw [transfiniteBN_def, transfiniteSet_add_one, Dynamics.transfiniteNonwanderingSet_add_one,
      nwStep_def, ← transfiniteBN_def, ih]
  | limit γ hγ ih =>
    rw [transfiniteBN_def, transfiniteSet_limit _ hγ,
      Dynamics.transfiniteNonwanderingSet_limit f hγ]
    refine iInter₂_congr fun β hβ ↦ ih β hβ

/-- `transfiniteCB` agrees with `iteratedDerivedSet Set.univ`. -/
theorem transfiniteCB_eq_iteratedDerivedSet {X : Type u} [TopologicalSpace X] (α : Ordinal.{u}) :
    transfiniteCB X α = iteratedDerivedSet Set.univ α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [transfiniteCB_def]
  | add_one γ ih =>
    erw [transfiniteCB_def, transfiniteSet_add_one, iteratedDerivedSet_succ,
      cbStep_def, ← transfiniteCB_def, ih]
  | limit γ hγ ih =>
    erw [transfiniteCB_def, transfiniteSet_limit _ hγ, iteratedDerivedSet_limit hγ]
    ext x
    simp only [mem_iInter]
    exact forall₂_congr fun β hβ ↦ by erw [← transfiniteCB_def, ih β hβ]

/-- Every stage of `transfiniteBL` is closed. -/
theorem isClosed_transfiniteBL {X : Type u} [TopologicalSpace X] (f : X → X) (α : Ordinal.{u}) :
    IsClosed (transfiniteBL f α) :=
  isClosed_transfiniteSet (fun _ hS ↦ isClosed_blStep f hS) α

/-- Every stage of `transfiniteBLPM` is closed. -/
theorem isClosed_transfiniteBLPM {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) (α : Ordinal.{u}) :
    IsClosed (transfiniteBLPM f α) :=
  isClosed_transfiniteSet (fun _ hS ↦ isClosed_blPMStep f hS) α

/-- Every stage of `transfiniteBN` is closed. -/
theorem isClosed_transfiniteBN {X : Type u} [TopologicalSpace X] (f : X → X) (α : Ordinal.{u}) :
    IsClosed (transfiniteBN f α) :=
  isClosed_transfiniteSet (fun _ hS ↦ isClosed_nwStep f hS) α

/-- Every stage of `transfiniteCB` in a $T_1$ space is closed. -/
theorem isClosed_transfiniteCB {X : Type u} [TopologicalSpace X] [T1Space X] (α : Ordinal.{u}) :
    IsClosed (transfiniteCB X α) :=
  isClosed_transfiniteSet (fun _ hS ↦ isClosed_cbStep hS) α

private lemma mapsTo_blStep {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f)
    {S : Set X} (hS : MapsTo f S S) : MapsTo f (blStep f S) (blStep f S) := by
  rintro y ⟨hyS, hycl⟩
  refine ⟨hS hyS, ?_⟩
  have himg := image_closure_subset_closure_image hf (mem_image_of_mem f hycl)
  have hsub : f '' (⋃ x ∈ S, omegaLimitSet f x) ⊆ ⋃ x ∈ S, omegaLimitSet f x := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_iUnion₂] at hw ⊢
    rcases hw with ⟨x, hxS, hwx⟩
    exact ⟨x, hxS, mapsTo_omegaLimitSet hf x hwx⟩
  exact closure_mono hsub himg

/-- For continuous $f$, every stage `transfiniteBL f α` is forward $f$-invariant. -/
theorem mapsTo_transfiniteBL {X : Type u} [TopologicalSpace X] {f : X → X} (hf : Continuous f)
    (α : Ordinal.{u}) : MapsTo f (transfiniteBL f α) (transfiniteBL f α) :=
  mapsTo_transfiniteSet (fun _ hS ↦ mapsTo_blStep hf hS) α

private lemma image_blStep_eq {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {S : Set X}
    (hS : f '' S = S) : f '' blStep f S = blStep f S := by
  rw [blStep_def, Set.image_inter f.injective, hS, f.image_closure]
  congr 2
  ext y
  simp only [mem_image, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨z, ⟨x, hxS, hzx⟩, rfl⟩
    refine ⟨x, hxS, ?_⟩
    rw [← image_omegaLimitSet_eq f x]
    exact mem_image_of_mem f hzx
  · rintro ⟨x, hxS, hy⟩
    rw [← image_omegaLimitSet_eq f x] at hy
    rcases hy with ⟨z, hzx, rfl⟩
    exact ⟨z, ⟨x, hxS, hzx⟩, rfl⟩

private lemma image_blPMStep_eq {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {S : Set X}
    (hS : f '' S = S) : f '' blPMStep f S = blPMStep f S := by
  rw [blPMStep_def, Set.image_inter f.injective, hS, f.image_closure]
  congr 2
  ext y
  simp only [mem_image, mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨z, ⟨x, hxS, hzx | hzx⟩, rfl⟩
    · refine ⟨x, hxS, Or.inl ?_⟩
      rw [← image_alphaLimitSet_eq f x]
      exact mem_image_of_mem f hzx
    · refine ⟨x, hxS, Or.inr ?_⟩
      rw [← image_omegaLimitSet_eq f x]
      exact mem_image_of_mem f hzx
  · rintro ⟨x, hxS, hy | hy⟩
    · rw [← image_alphaLimitSet_eq f x] at hy
      rcases hy with ⟨z, hzx, rfl⟩
      exact ⟨z, ⟨x, hxS, Or.inl hzx⟩, rfl⟩
    · rw [← image_omegaLimitSet_eq f x] at hy
      rcases hy with ⟨z, hzx, rfl⟩
      exact ⟨z, ⟨x, hxS, Or.inr hzx⟩, rfl⟩

private lemma image_nwStep_eq {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) {S : Set X}
    (hS : f '' S = S) : f '' nwStep f S = nwStep f S := by
  have hmaps : MapsTo f S S := fun _ hx ↦ hS.subset (mem_image_of_mem f hx)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Dynamics.mapsTo_restrictedNonwanderingSet f.continuous hmaps hx
  · intro hy
    have hyS : y ∈ S := nwStep_subset f S hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    have hinv : MapsTo f.symm S S := fun _ hz ↦ mapsTo_symm_of_image_eq f hS hz
    have hnw1 : (⟨y, hyS⟩ : S) ∈ Dynamics.nonwanderingSet (restrictHomeo f hS) :=
      (Dynamics.mem_restrictedNonwanderingSet_iff_mem_nonwanderingSet_restrict hmaps ⟨y, hyS⟩).mp
        hy
    have hnw2 : (⟨y, hyS⟩ : S) ∈ Dynamics.nonwanderingSet (restrictHomeo f hS).symm :=
      (isNonwanderingPt_symm_iff (restrictHomeo f hS) ⟨y, hyS⟩).mpr hnw1
    have hnw3 : (restrictHomeo f hS).symm ⟨y, hyS⟩ ∈
        Dynamics.nonwanderingSet (restrictHomeo f hS).symm :=
      Dynamics.mapsTo_nonwanderingSet (restrictHomeo f hS).symm.continuous hnw2
    have hnw4 : (⟨f.symm y, hinv hyS⟩ : S) ∈ Dynamics.nonwanderingSet (restrictHomeo f hS) :=
      (isNonwanderingPt_symm_iff (restrictHomeo f hS) ⟨f.symm y, hinv hyS⟩).mp hnw3
    exact (Dynamics.mem_restrictedNonwanderingSet_iff_mem_nonwanderingSet_restrict
      hmaps ⟨f.symm y, hinv hyS⟩).mpr hnw4

/-- For a homeomorphism $f$, every stage `transfiniteBL f α` is closed and $f$-invariant. -/
theorem isClosedInvariant_transfiniteBL {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X)
    (α : Ordinal.{u}) : IsClosedInvariant f (transfiniteBL f α) :=
  ⟨isClosed_transfiniteBL f α, image_transfiniteSet_eq f.bijective (fun _ ↦ image_blStep_eq f) α⟩

/-- For a homeomorphism $f$, every stage `transfiniteBLPM f α` is closed and $f$-invariant. -/
theorem isClosedInvariant_transfiniteBLPM {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X)
    (α : Ordinal.{u}) : IsClosedInvariant f (transfiniteBLPM f α) :=
  ⟨isClosed_transfiniteBLPM f α,
    image_transfiniteSet_eq f.bijective (fun _ ↦ image_blPMStep_eq f) α⟩

/-- For a homeomorphism $f$, every stage `transfiniteBN f α` is closed and $f$-invariant. -/
theorem isClosedInvariant_transfiniteBN {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X)
    (α : Ordinal.{u}) : IsClosedInvariant f (transfiniteBN f α) :=
  ⟨isClosed_transfiniteBN f α, image_transfiniteSet_eq f.bijective (fun _ ↦ image_nwStep_eq f) α⟩

/-- If $S$ is closed and forward $f$-invariant, then `blStep f S ⊆ nwStep f S`. -/
theorem blStep_subset_nwStep_of_isClosed {X : Type*} [TopologicalSpace X] {f : X → X}
    {S : Set X} (hScl : IsClosed S) (hSinv : MapsTo f S S) : blStep f S ⊆ nwStep f S := by
  intro y ⟨_, hycl⟩
  have hsub : (⋃ x ∈ S, omegaLimitSet f x) ⊆ nwStep f S := by
    rintro z hz
    rw [mem_iUnion₂] at hz
    rcases hz with ⟨x, hxS, hzx⟩
    have hzS : z ∈ S := by
      have horb : {w | ∃ n ≥ 0, f^[n] x = w} ⊆ S := by
        rintro _ ⟨n, _, rfl⟩; exact hSinv.iterate n hxS
      have hcl := omegaLimitSet_eq_iInter f x ▸ hzx
      exact hScl.closure_eq ▸ closure_mono horb (mem_iInter.mp hcl 0)
    refine ⟨hzS, fun U hU ↦ ?_⟩
    have hfreq := mem_omegaLimitSet_iff_frequently.mp hzx U hU
    rcases hfreq.forall_exists_of_atTop 0 with ⟨k₁, _, hk₁U⟩
    rcases hfreq.forall_exists_of_atTop (k₁ + 1) with ⟨k₂, hk₂, hk₂U⟩
    refine ⟨k₂ - k₁, by omega, f^[k₁] x, ⟨hk₁U, hSinv.iterate k₁ hxS⟩, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      exact hk₂U
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      exact hSinv.iterate k₂ hxS
  exact (isClosed_nwStep f hScl).closure_eq ▸ closure_mono hsub hycl

/-- For continuous $f$, `transfiniteBL f α ⊆ transfiniteBN f α` for every ordinal $\alpha$. -/
theorem transfiniteBL_subset_transfiniteBN {X : Type u} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) (α : Ordinal.{u}) : transfiniteBL f α ⊆ transfiniteBN f α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [transfiniteBL_def, transfiniteBN_def]
  | add_one γ ih =>
    rw [transfiniteBL_def, transfiniteBN_def, transfiniteSet_add_one, transfiniteSet_add_one]
    exact (blStep_subset_nwStep_of_isClosed (isClosed_transfiniteBL f γ)
      (mapsTo_transfiniteBL hf γ)).trans (nwStep_mono f ih)
  | limit γ hγ ih =>
    rw [transfiniteBL_def, transfiniteBN_def, transfiniteSet_limit _ hγ,
      transfiniteSet_limit _ hγ]
    exact iInter₂_mono fun β hβ ↦ ih β hβ

/-- Every recurrent point belongs to `transfiniteBL f α`. -/
theorem recurrentSet_subset_transfiniteBL {X : Type u} [TopologicalSpace X] (f : X → X)
    (α : Ordinal.{u}) : Dynamics.recurrentSet f ⊆ transfiniteBL f α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [transfiniteBL_def, transfiniteSet_zero]; exact subset_univ _
  | add_one γ ih =>
    rw [transfiniteBL_def, transfiniteSet_add_one]
    intro x hx
    refine ⟨ih hx, subset_closure (mem_iUnion₂.mpr ⟨x, ih hx, hx⟩)⟩
  | limit γ hγ ih =>
    rw [transfiniteBL_def, transfiniteSet_limit _ hγ]
    exact subset_iInter₂ ih

/-- Birkhoff's center is contained in every stage `transfiniteBL f α`. -/
theorem birkhoffCenter_subset_transfiniteBL {X : Type u} [TopologicalSpace X] (f : X → X)
    (α : Ordinal.{u}) : Dynamics.birkhoffCenter f ⊆ transfiniteBL f α :=
  closure_minimal (recurrentSet_subset_transfiniteBL f α) (isClosed_transfiniteBL f α)

/-- On any compact metrizable space $X$ and for any continuous $f : X \to X$, the Birkhoff
nonwandering hierarchy stabilizes at Birkhoff's center:
`transfiniteBN f (depthBN f) = Dynamics.birkhoffCenter f`. -/
theorem transfiniteBN_depthBN_eq_birkhoffCenter {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X → X} (hf : Continuous f) :
    transfiniteBN f (depthBN f) = Dynamics.birkhoffCenter f := by
  let β := depthBN f
  have heq1 : transfiniteBN f β = Dynamics.transfiniteNonwanderingSet f β :=
    transfiniteBN_eq_transfiniteNonwanderingSet f β
  have hcore_eq : Dynamics.transfiniteNonwanderingSet f β =
      Dynamics.transfiniteNonwanderingCore f := by
    refine Subset.antisymm (subset_iInter fun δ ↦ ?_) (iInter_subset _ β)
    rcases le_total β δ with hβδ | hδβ
    · rw [← transfiniteBN_eq_transfiniteNonwanderingSet,
        ← transfiniteBN_eq_transfiniteNonwanderingSet]
      exact (transfiniteSet_eq_of_ordinalDepth_le (nwStep_subset f) hβδ).symm.subset
    · exact Dynamics.antitone_transfiniteNonwanderingSet f hδβ
  rw [heq1, hcore_eq]
  exact Dynamics.transfiniteNonwanderingCore_eq_birkhoffCenter_of_compactSpace hf

/-- On any compact metrizable space $X$ and for any continuous $f : X \to X$,
$\theta_{\mathrm{BL}}(X, f) \le \theta_{\mathrm{BN}}(X, f)$. -/
theorem depthBL_le_depthBN {X : Type u} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    {f : X → X} (hf : Continuous f) : depthBL f ≤ depthBN f := by
  rw [depthBL_def, ordinalDepth_le_iff (blStep_subset f)]
  let β := depthBN f
  have hcore : transfiniteBN f β = Dynamics.birkhoffCenter f :=
    transfiniteBN_depthBN_eq_birkhoffCenter hf
  have hsub1 : Dynamics.birkhoffCenter f ⊆ transfiniteBL f (β + 1) :=
    birkhoffCenter_subset_transfiniteBL f (β + 1)
  have hsub2 : transfiniteBL f (β + 1) ⊆ transfiniteBL f β :=
    antitone_transfiniteSet (blStep_subset f) (Order.le_succ β)
  have hsub3 : transfiniteBL f β ⊆ Dynamics.birkhoffCenter f :=
    hcore ▸ transfiniteBL_subset_transfiniteBN hf β
  exact Subset.antisymm hsub2 (hsub3.trans hsub1)

/-- For a homeomorphism $f$ on a compact metrizable space $X$, `blStep f Set.univ = Set.univ`
if and only if $(X, f)$ is central (`IsCentral f`). -/
theorem blStep_eq_univ_iff_isCentral {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) : blStep f Set.univ = Set.univ ↔ IsCentral f := by
  constructor
  · intro hbl
    rw [isCentral_iff_nonwanderingSet_eq_univ, ← nwStep_univ]
    have hsub := blStep_subset_nwStep_of_isClosed (f := f) isClosed_univ (mapsTo_univ _ _)
    rw [hbl] at hsub
    exact Subset.antisymm (subset_univ _) hsub
  · intro hcent
    rw [isCentral_iff_dense_recurrentSet] at hcent
    have hbc : Dynamics.birkhoffCenter f = Set.univ := by
      rw [Dynamics.birkhoffCenter_def, hcent.closure_eq]
    have hsub := birkhoffCenter_subset_transfiniteBL f 1
    rw [hbc, transfiniteBL_def, ← zero_add (1 : Ordinal.{u}), transfiniteSet_add_one,
      transfiniteSet_zero] at hsub
    exact Subset.antisymm (subset_univ _) hsub

/-- On a compact metrizable space $X$, `blStep f Set.univ = Set.univ` if and only if
`nwStep f Set.univ = Set.univ`. -/
theorem blStep_eq_univ_iff_nwStep_eq_univ {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) :
    blStep f Set.univ = Set.univ ↔ nwStep f Set.univ = Set.univ := by
  rw [blStep_eq_univ_iff_isCentral, isCentral_iff_nonwanderingSet_eq_univ, nwStep_univ]

/-- In a second-countable space $X$, `depthBL f < ω₁`. -/
theorem lt_omega_one_depthBL {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (f : X → X) : depthBL f < (Cardinal.aleph 1).ord :=
  lt_omega_one_ordinalDepth (blStep_subset f) (fun _ hS ↦ isClosed_blStep f hS)

/-- In a second-countable space $X$, `depthBN f < ω₁`. -/
theorem lt_omega_one_depthBN {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (f : X → X) : depthBN f < (Cardinal.aleph 1).ord :=
  lt_omega_one_ordinalDepth (nwStep_subset f) (fun _ hS ↦ isClosed_nwStep f hS)

/-- In a second-countable space $X$, `depthBLPM f < ω₁`. -/
theorem lt_omega_one_depthBLPM {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (f : X ≃ₜ X) : depthBLPM f < (Cardinal.aleph 1).ord :=
  lt_omega_one_ordinalDepth (blPMStep_subset f) (fun _ hS ↦ isClosed_blPMStep f hS)

/-- In a second-countable $T_1$ space $X$, `depthCB X < ω₁`. -/
theorem lt_omega_one_depthCB {X : Type u} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] : depthCB X < (Cardinal.aleph 1).ord :=
  lt_omega_one_ordinalDepth (fun _ ↦ relDerivedSet_subset) (fun _ hS ↦ isClosed_cbStep hS)

/-- On any countable compact Hausdorff space $X$, the Cantor--Bendixson sequence stabilizes at
the empty set: `transfiniteCB X (depthCB X) = ∅`. -/
theorem transfiniteCB_depthCB_eq_empty {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Countable X] : transfiniteCB X (depthCB X) = ∅ := by
  let K : Set X := transfiniteCB X (depthCB X)
  have hKcl : IsClosed K := isClosed_transfiniteCB (depthCB X)
  have hKstab : cbStep K = K := by
    change cbStep (transfiniteSet cbStep (depthCB X)) = transfiniteSet cbStep (depthCB X)
    rw [← transfiniteSet_add_one cbStep (depthCB X)]
    exact transfiniteSet_add_one_ordinalDepth (fun _ ↦ relDerivedSet_subset)
  by_contra hne
  rw [← ne_eq, ← Set.nonempty_iff_ne_empty] at hne
  let _ : Nonempty K := hne.to_subtype
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
  have hK_no_iso : ∀ y : K, ¬ IsOpen ({y} : Set K) := by
    intro ⟨y, hyK⟩ hy_open
    rw [isOpen_induced_iff] at hy_open
    rcases hy_open with ⟨U, hUo, hUeq⟩
    have hyU : y ∈ U := by
      have : (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' U := hUeq ▸ mem_singleton _
      exact this
    have hy_acc : AccPt y (𝓟 K) := by
      have hy' : y ∈ cbStep K := by rwa [hKstab]
      exact hy'.1
    rw [AccPt, Filter.neBot_iff] at hy_acc
    apply hy_acc
    rw [← Filter.empty_mem_iff_bot]
    refine Filter.mem_inf_of_inter (s := U \ {y}) (t := K) ?_ (Filter.mem_principal_self K) ?_
    · rw [mem_nhdsWithin]
      exact ⟨U, hUo, hyU, Subset.rfl⟩
    · intro z ⟨⟨hzU, hzne⟩, hzK⟩
      have hz_sub : (⟨z, hzK⟩ : K) ∈ Subtype.val ⁻¹' U := hzU
      rw [hUeq, mem_singleton_iff] at hz_sub
      exact hzne (congrArg Subtype.val hz_sub)
  have hcompl_open : ∀ y : K, IsOpen (({y} : Set K)ᶜ) := fun y ↦ isClosed_singleton.isOpen_compl
  have hcompl_dense : ∀ y : K, Dense (({y} : Set K)ᶜ) := by
    intro y
    rw [dense_compl_singleton_iff_not_open]
    exact hK_no_iso y
  have hinter_dense : Dense (⋂ y : K, ({y} : Set K)ᶜ) :=
    dense_iInter_of_isOpen hcompl_open hcompl_dense
  rcases hinter_dense.nonempty with ⟨z, hz⟩
  rw [mem_iInter] at hz
  exact hz z (mem_singleton z)

/-- On any countable compact Hausdorff space $X$, `depthCB X` is not a limit ordinal. -/
theorem not_isSuccLimit_depthCB {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Countable X] : ¬ Order.IsSuccLimit (depthCB X) := by
  intro hlim
  have hne : ∀ β : Set.Iio (depthCB X), (transfiniteCB X β.1).Nonempty := by
    intro ⟨β, hβ⟩
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : transfiniteCB X (β + 1) = transfiniteCB X β := by
      rw [transfiniteCB_def, transfiniteSet_add_one, ← transfiniteCB_def, hem]
      ext x; simp [cbStep_def]
    exact transfiniteSet_add_one_ne_of_lt_ordinalDepth (fun _ ↦ relDerivedSet_subset) hβ h1
  have _ : Nonempty (Set.Iio (depthCB X)) := ⟨⟨0, hlim.bot_lt⟩⟩
  have hdir : Directed (· ⊇ ·) (fun β : Set.Iio (depthCB X) ↦ transfiniteCB X β.1) := by
    intro a b
    refine ⟨⟨max a.1 b.1, Set.mem_Iio.mpr (max_lt a.2 b.2)⟩, ?_, ?_⟩
    · exact antitone_transfiniteSet (fun _ ↦ relDerivedSet_subset) (le_max_left _ _)
    · exact antitone_transfiniteSet (fun _ ↦ relDerivedSet_subset) (le_max_right _ _)
  have hinter : (⋂ β : Set.Iio (depthCB X), transfiniteCB X β.1).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun β : Set.Iio (depthCB X) ↦ transfiniteCB X β.1) hdir hne
      (fun β ↦ (isClosed_transfiniteCB β.1).isCompact) (fun β ↦ isClosed_transfiniteCB β.1)
  have heq : (⋂ β : Set.Iio (depthCB X), transfiniteCB X β.1) = transfiniteCB X (depthCB X) := by
    rw [transfiniteCB_def, transfiniteSet_limit _ hlim]
    ext x
    simp only [mem_iInter, Subtype.forall, Set.mem_Iio]
    rfl
  rw [heq, transfiniteCB_depthCB_eq_empty] at hinter
  exact Set.not_nonempty_empty hinter

end Specializations

end Papers.arxiv_2606_01499
