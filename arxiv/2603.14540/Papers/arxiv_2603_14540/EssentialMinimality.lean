module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Minimal.Gottschalk
public import Mathlib.Data.Int.Interval
public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2603_14540.HDiagramPaths

/-!
# Essentially Minimal Dynamical Systems and `h`-Diagrams

This module formalizes the characterization of essentially minimal and minimal dynamical systems
via two-colored separated Bratteli $h$-diagrams from Section 4.2 of Joan Claramunt, *Combinatorial
approximations of dynamical systems: a separated graph approach* (`arXiv:2603.14540v1`), lines
1739–1880, using standard Lean axioms only.

Minimal invariant subsets are modeled directly on canonical `AddAction.IsMinimalSet` for the
discrete $\mathbb{Z}$-flow `h.flow : Flow ℤ X` induced by a homeomorphism `h : X ≃ₜ X`, reusing
`AddAction.exists_isMinimalSet_of_isCompact_isClosed`, `AddAction.IsMinimalSet.closure_orbit_eq`,
`AddAction.isMinimalSet_univ_iff`, and `AddAction.IsMinimal` from
`PaperLib.Dynamics.Minimal.Gottschalk` and `Mathlib.Dynamics.Flow`.

## Main declarations

* `Papers.arxiv_2603_14540.IsMinimalInvariantSet`,
  `Papers.arxiv_2603_14540.IsEssentiallyMinimal`,
  `Papers.arxiv_2603_14540.IsMinimalSystem`: minimal closed invariant subsets, essential
  minimality, minimality, and their orbit-closure and compactness properties.
* `Papers.arxiv_2603_14540.HasPropertyEM`,
  `Papers.arxiv_2603_14540.IsEssentiallyMinimalDiagram`: property `(EM)` for infinite blue
  paths and essentially minimal $h$-diagrams.
* `Papers.arxiv_2603_14540.connected_translates_tfae`: equivalence between $2i$-step quiver
  reachability $Z_2 \leadsto Z_1$, non-empty intersection $Z_2 \cap h^j(Z_1) \neq \emptyset$,
  and inclusion $Z_2 \subseteq h^j(Z_1)$ for $|j| \le i$.
* `Papers.arxiv_2603_14540.reachableBlockUnion`,
  `Papers.arxiv_2603_14540.reachableBlockUnion_eq_biUnion`: the truncated-orbit formula
  $W(Z; m, i) = \bigcup_{|j| \le i} h^j(Z)$.
* `Papers.arxiv_2603_14540.isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram`,
  `Papers.arxiv_2603_14540.uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM`,
  `Papers.arxiv_2603_14540.isMinimalSystem_iff_forall_hasPropertyEM`: the main essential
  minimality theorem and its corollaries.
* `Papers.arxiv_2603_14540.isMinimalSystem_boolNotHomeomorph`,
  `Papers.arxiv_2603_14540.exists_boolNot_essentiallyMinimalDiagram_witness`,
  `Papers.arxiv_2603_14540.not_isEssentiallyMinimal_refl_bool`,
  `Papers.arxiv_2603_14540.exists_boolRefl_not_essentiallyMinimalDiagram_witness`: positive and
  negative witnesses on `Bool`.

## Source correspondence

* `sep_graphs_dynam_syst.tex`, Section 4.2:
  - `\label{definition:ess_min}` and L1749: `IsMinimalInvariantSet`, `IsEssentiallyMinimal`,
    `IsMinimalSystem`, `exists_isMinimalInvariantSet_subset`,
    `minimalSet_subset_of_isEssentiallyMinimal`.
  - `\label{definition:property_em}`: `HasPropertyEM`, `IsEssentiallyMinimalDiagram`.
  - `\label{lemma-connected.translates}`: `connected_translates_tfae`,
    `reachable_iff_exists_zpow_inter_nonempty`, `reachable_iff_exists_zpow_subset`.
  - `\label{proposition-nice.formula}`: `reachableBlockUnion`, `reachableBlockUnion_eq_biUnion`,
    `isClopen_reachableBlockUnion`, `reachableBlockUnion_mono`.
  - `\label{theorem:ess_min}`: `isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram`.
  - `\label{corollary-unique.minimal.set}`: `uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM`.
  - `\label{corollary-minimality}`: `isMinimalSystem_iff_forall_hasPropertyEM`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14540

open Filter Function Set TopologicalSpace
open scoped Finset Pointwise

universe u

/-! ### 1. Minimal invariant sets, essential minimality, and minimal systems -/

section MinimalSets
variable {X : Type u} [TopologicalSpace X]

private theorem flow_vadd_set_eq (h : X ≃ₜ X) (n : ℤ) (Z : Set X) :
    @VAdd.vadd ℤ (Set X) (@Set.vaddSet ℤ X h.flow.toAddAction.toVAdd) n Z = (h ^ n) '' Z :=
  rfl

private theorem flow_image_eq_self_iff (h : X ≃ₜ X) (Z : Set X) :
    (∀ n : ℤ, (h ^ n) '' Z ⊆ Z) ↔ h '' Z = Z := by
  refine ⟨fun hsub ↦ ?_, fun heq ↦ ?_⟩
  · have h1 : h '' Z ⊆ Z := by simpa only [zpow_one] using hsub 1
    have hneg : h.symm '' Z ⊆ Z := by
      have hneg1 : (h ^ (-1 : ℤ)) '' Z ⊆ Z := hsub (-1)
      rwa [zpow_neg_one] at hneg1
    exact Subset.antisymm h1 fun x hx ↦ ⟨h.symm x, hneg ⟨x, hx, rfl⟩, h.apply_symm_apply x⟩
  · have hsymm : h.symm '' Z = Z := (congrArg (h.symm '' ·) heq).symm.trans (h.symm_image_image Z)
    have hinv : _root_.IsInvariant h.flow Z := fun n ↦ by
      rw [mapsTo_iff_image_subset]
      change (h ^ n) '' Z ⊆ Z
      induction n using Int.induction_on with
      | zero => rw [zpow_zero]; rintro _ ⟨x, hx, rfl⟩; exact hx
      | succ k ih =>
        rw [add_comm, zpow_add, zpow_one]
        change (fun x ↦ h ((h ^ (k : ℤ)) x)) '' Z ⊆ Z
        rw [← Set.image_image]
        exact (image_mono ih).trans_eq heq
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
        change (fun x ↦ h.symm ((h ^ (-k : ℤ)) x)) '' Z ⊆ Z
        rw [← Set.image_image]
        exact (image_mono ih).trans_eq hsymm
    exact fun n ↦ ((Flow.isInvariant_iff_image_eq h.flow Z).mp hinv n).subset

private theorem flow_forall_vadd_subset_iff (h : X ≃ₜ X) (Z : Set X) :
    (∀ n : ℤ, @VAdd.vadd ℤ (Set X) (@Set.vaddSet ℤ X h.flow.toAddAction.toVAdd) n Z ⊆ Z) ↔
      h '' Z = Z := by
  simp_rw [flow_vadd_set_eq]; exact flow_image_eq_self_iff h Z

private theorem zpow_image_eq_of_image_eq {h : X ≃ₜ X} {C : Set X} (hC : h '' C = C) (n : ℤ) :
    (h ^ n) '' C = C := by
  have hinv : _root_.IsInvariant h.flow C := fun m ↦
    mapsTo_iff_image_subset.mpr ((flow_image_eq_self_iff h C).mpr hC m)
  exact (Flow.isInvariant_iff_image_eq h.flow C).mp hinv n

/-- A subset `Z ⊆ X` is a *minimal invariant set* for a homeomorphism `h : X ≃ₜ X` if it is a
minimal closed invariant set (`AddAction.IsMinimalSet`) for the discrete flow `h.flow`. -/
def IsMinimalInvariantSet (h : X ≃ₜ X) (Z : Set X) : Prop :=
  @AddAction.IsMinimalSet ℤ X _ h.flow.toAddAction.toVAdd Z

theorem isMinimalInvariantSet_def (h : X ≃ₜ X) (Z : Set X) :
    IsMinimalInvariantSet h Z =
      @AddAction.IsMinimalSet ℤ X _ h.flow.toAddAction.toVAdd Z := by rfl

@[grind =] theorem isMinimalInvariantSet_iff {h : X ≃ₜ X} {Z : Set X} :
    IsMinimalInvariantSet h Z ↔
      @AddAction.IsMinimalSet ℤ X _ h.flow.toAddAction.toVAdd Z := Iff.rfl

/-- Characterization of `IsMinimalInvariantSet h Z` in terms of `h '' Z = Z` and minimal closed
`h`-invariant subsets. -/
theorem isMinimalInvariantSet_iff_image_eq {h : X ≃ₜ X} {Z : Set X} :
    IsMinimalInvariantSet h Z ↔
      Z.Nonempty ∧ IsClosed Z ∧ h '' Z = Z ∧
        ∀ ⦃Z' : Set X⦄, Z' ⊆ Z → Z'.Nonempty → IsClosed Z' → h '' Z' = Z' → Z' = Z := by
  rw [isMinimalInvariantSet_def, @AddAction.isMinimalSet_iff ℤ X _ h.flow.toAddAction.toVAdd]
  refine and_congr_right' <| and_congr_right' <| and_congr (flow_forall_vadd_subset_iff h Z) ?_
  exact forall_congr' fun Z' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_left (flow_forall_vadd_subset_iff h Z')

namespace IsMinimalInvariantSet

theorem nonempty {h : X ≃ₜ X} {Z : Set X} (hZ : IsMinimalInvariantSet h Z) : Z.Nonempty :=
  (isMinimalInvariantSet_iff_image_eq.mp hZ).1

theorem isClosed {h : X ≃ₜ X} {Z : Set X} (hZ : IsMinimalInvariantSet h Z) : IsClosed Z :=
  (isMinimalInvariantSet_iff_image_eq.mp hZ).2.1

theorem image_eq {h : X ≃ₜ X} {Z : Set X} (hZ : IsMinimalInvariantSet h Z) : h '' Z = Z :=
  (isMinimalInvariantSet_iff_image_eq.mp hZ).2.2.1

theorem zpow_image_eq {h : X ≃ₜ X} {Z : Set X} (hZ : IsMinimalInvariantSet h Z) (n : ℤ) :
    (h ^ n) '' Z = Z := zpow_image_eq_of_image_eq hZ.image_eq n

theorem eq_of_subset {h : X ≃ₜ X} {Z Z' : Set X} (hZ : IsMinimalInvariantSet h Z)
    (hZ'sub : Z' ⊆ Z) (hZ'ne : Z'.Nonempty) (hZ'cl : IsClosed Z') (hZ'inv : h '' Z' = Z') :
    Z' = Z :=
  (isMinimalInvariantSet_iff_image_eq.mp hZ).2.2.2 hZ'sub hZ'ne hZ'cl hZ'inv

theorem eq_or_disjoint {h : X ≃ₜ X} {Z₁ Z₂ : Set X} (hZ₁ : IsMinimalInvariantSet h Z₁)
    (hZ₂ : IsMinimalInvariantSet h Z₂) : Z₁ = Z₂ ∨ Disjoint Z₁ Z₂ :=
  @AddAction.IsMinimalSet.eq_or_disjoint ℤ X _ h.flow.toAddAction.toVAdd _ _ hZ₁ hZ₂

/-- Every point `y ∈ Y` in a minimal `h`-invariant set `Y` has orbit closure equal to `Y`. -/
theorem closure_orbit_eq {h : X ≃ₜ X} {Y : Set X} (hY : IsMinimalInvariantSet h Y) {y : X}
    (hy : y ∈ Y) : closure (h.flow.orbit y) = Y := by
  let _ : AddAction ℤ X := h.flow.toAddAction
  let _ : ContinuousConstVAdd ℤ X := ⟨fun t ↦ h.flow.continuous_toFun t⟩
  exact AddAction.IsMinimalSet.closure_orbit_eq hY hy

end IsMinimalInvariantSet

/-- If `Y` is nonempty, closed, `h`-invariant, and `closure (h.flow.orbit y) = Y` for all `y ∈ Y`,
then `Y` is a minimal invariant set for `h`. -/
theorem isMinimalInvariantSet_of_forall_closure_orbit_eq {h : X ≃ₜ X} {Y : Set X}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYinv : h '' Y = Y)
    (horb : ∀ y ∈ Y, closure (h.flow.orbit y) = Y) : IsMinimalInvariantSet h Y := by
  let _ : AddAction ℤ X := h.flow.toAddAction
  exact AddAction.isMinimalSet_of_forall_closure_orbit_eq hYne hYcl
    ((flow_forall_vadd_subset_iff h Y).mpr hYinv) horb

/-- A dynamical system `(X, h)` is *essentially minimal* if it possesses a unique minimal closed
`h`-invariant set. -/
def IsEssentiallyMinimal (h : X ≃ₜ X) : Prop :=
  ∃! Y : Set X, IsMinimalInvariantSet h Y

theorem isEssentiallyMinimal_def (h : X ≃ₜ X) :
    IsEssentiallyMinimal h = (∃! Y : Set X, IsMinimalInvariantSet h Y) := by rfl

@[grind =] theorem isEssentiallyMinimal_iff {h : X ≃ₜ X} :
    IsEssentiallyMinimal h ↔ ∃! Y : Set X, IsMinimalInvariantSet h Y := Iff.rfl

/-- A dynamical system `(X, h)` is *minimal* if `Set.univ` is a minimal invariant set for `h`. -/
def IsMinimalSystem (h : X ≃ₜ X) : Prop :=
  IsMinimalInvariantSet h (Set.univ : Set X)

theorem isMinimalSystem_def (h : X ≃ₜ X) :
    IsMinimalSystem h = IsMinimalInvariantSet h (Set.univ : Set X) := by rfl

@[grind =] theorem isMinimalSystem_iff {h : X ≃ₜ X} :
    IsMinimalSystem h ↔ IsMinimalInvariantSet h (Set.univ : Set X) := Iff.rfl

/-- Every minimal system is essentially minimal with unique minimal set `Set.univ`. -/
theorem IsMinimalSystem.isEssentiallyMinimal {h : X ≃ₜ X} (hmin : IsMinimalSystem h) :
    IsEssentiallyMinimal h :=
  ⟨Set.univ, hmin, fun _ hY ↦ hmin.eq_of_subset (Set.subset_univ _) hY.nonempty hY.isClosed
    hY.image_eq⟩

theorem isMinimalSystem_iff_isEssentiallyMinimal_and_univ {h : X ≃ₜ X} :
    IsMinimalSystem h ↔ IsEssentiallyMinimal h ∧ IsMinimalInvariantSet h (Set.univ : Set X) :=
  ⟨fun hmin ↦ ⟨hmin.isEssentiallyMinimal, hmin⟩, fun ⟨_, hu⟩ ↦ hu⟩

theorem isMinimalSystem_iff_addAction_isMinimal [Nonempty X] {h : X ≃ₜ X} :
    IsMinimalSystem h ↔ @AddAction.IsMinimal ℤ X _ _ h.flow.toAddAction := by
  let _ : AddAction ℤ X := h.flow.toAddAction
  let _ : ContinuousConstVAdd ℤ X := ⟨fun t ↦ h.flow.continuous_toFun t⟩
  rw [isMinimalSystem_def, isMinimalInvariantSet_def, AddAction.isMinimalSet_univ_iff]
  exact and_iff_right inferInstance

theorem isMinimalSystem_iff_forall_closure_orbit_eq {h : X ≃ₜ X} :
    IsMinimalSystem h ↔ Nonempty X ∧ ∀ x : X, closure (h.flow.orbit x) = Set.univ := by
  let _ : AddAction ℤ X := h.flow.toAddAction
  let _ : ContinuousConstVAdd ℤ X := ⟨fun t ↦ h.flow.continuous_toFun t⟩
  rw [isMinimalSystem_def, isMinimalInvariantSet_def,
    AddAction.isMinimalSet_iff_forall_closure_orbit_eq]
  simp only [Set.nonempty_iff_univ_nonempty, isClosed_univ, Set.subset_univ, implies_true,
    Set.mem_univ, forall_const, true_and]
  exact and_congr_right' Iff.rfl

private theorem image_closure_orbit_eq (h : X ≃ₜ X) (z : X) :
    h '' closure (h.flow.orbit z) = closure (h.flow.orbit z) := by
  have h1 : h '' h.flow.orbit z = h.flow.orbit z := by
    simpa only [Homeomorph.flow_apply, zpow_one] using
      (Flow.isInvariant_iff_image_eq h.flow (h.flow.orbit z)).mp (h.flow.isInvariant_orbit z) 1
  rw [h.image_closure, h1]

end MinimalSets

section CompactMinimalSets
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]

/-- On a compact space `X`, every nonempty closed `h`-invariant subset `C ⊆ X` contains a minimal
invariant set `K ⊆ C`. -/
theorem exists_isMinimalInvariantSet_subset {h : X ≃ₜ X} {C : Set X} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hCinv : h '' C = C) :
    ∃ K ⊆ C, IsMinimalInvariantSet h K := by
  let _ : AddAction ℤ X := h.flow.toAddAction
  exact @AddAction.exists_isMinimalSet_of_isCompact_isClosed ℤ X _ _ C hCne hCcl.isCompact hCcl
    ((flow_forall_vadd_subset_iff h C).mpr hCinv)

/-- In an essentially minimal compact system `(X, h)` with unique minimal set `Y`, `Y` is
contained in every nonempty closed `h`-invariant subset `C ⊆ X`. -/
theorem minimalSet_subset_of_isEssentiallyMinimal {h : X ≃ₜ X}
    (hEss : IsEssentiallyMinimal h) {Y C : Set X} (hY : IsMinimalInvariantSet h Y)
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hCinv : h '' C = C) : Y ⊆ C := by
  obtain ⟨K, hKC, hK⟩ := exists_isMinimalInvariantSet_subset hCne hCcl hCinv
  rwa [hEss.unique hK hY] at hKC

/-- In an essentially minimal compact system `(X, h)` with unique minimal set `Y`, `Y` is
contained in the orbit closure `closure (h.flow.orbit z)` of every point `z : X`. -/
theorem minimalSet_subset_closure_orbit_of_isEssentiallyMinimal {h : X ≃ₜ X}
    (hEss : IsEssentiallyMinimal h) {Y : Set X} (hY : IsMinimalInvariantSet h Y) (z : X) :
    Y ⊆ closure (h.flow.orbit z) :=
  minimalSet_subset_of_isEssentiallyMinimal hEss hY (h.flow.nonempty_orbit z).closure
    isClosed_closure (image_closure_orbit_eq h z)

end CompactMinimalSets

/-! ### 2. Property (EM) and essentially minimal `h`-diagrams -/

section PropertyEM
variable {X : Type u} [TopologicalSpace X]

/-- An infinite blue path `γ` in an $h$-diagram satisfies *property (EM)* if for every `i : ℕ`,
there exists a level `n_i : ℕ` such that every level-`n_i` vertex is connected to
`(γ.edge i).right`. -/
def HasPropertyEM {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (γ : InfPath (HDiagramVertex h P)) : Prop :=
  IsBlueInfPath γ ∧
    ∀ i : ℕ, ∃ n_i : ℕ, ∀ v : HDiagramVertex h P,
      v.level = n_i → Quiver.Reachable v (γ.edge i).right

theorem hasPropertyEM_def {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (γ : InfPath (HDiagramVertex h P)) :
    HasPropertyEM γ =
      (IsBlueInfPath γ ∧
        ∀ i : ℕ, ∃ n_i : ℕ, ∀ v : HDiagramVertex h P,
          v.level = n_i → Quiver.Reachable v (γ.edge i).right) := by rfl

@[simp, grind =] theorem hasPropertyEM_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {γ : InfPath (HDiagramVertex h P)} :
    HasPropertyEM γ ↔
      IsBlueInfPath γ ∧
        ∀ i : ℕ, ∃ n_i : ℕ, ∀ v : HDiagramVertex h P,
          v.level = n_i → Quiver.Reachable v (γ.edge i).right := Iff.rfl

/-- An $h$-diagram is *essentially minimal* if there exists an infinite blue path satisfying
property (EM). -/
def IsEssentiallyMinimalDiagram (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) : Prop :=
  ∃ γ : InfPath (HDiagramVertex h P), HasPropertyEM γ

theorem isEssentiallyMinimalDiagram_def (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    IsEssentiallyMinimalDiagram h P =
      (∃ γ : InfPath (HDiagramVertex h P), HasPropertyEM γ) := by rfl

@[simp, grind =] theorem isEssentiallyMinimalDiagram_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} :
    IsEssentiallyMinimalDiagram h P ↔
      ∃ γ : InfPath (HDiagramVertex h P), HasPropertyEM γ := Iff.rfl

end PropertyEM

/-! ### 3. Connected translates and the truncated-orbit formula -/

section ConnectedTranslates
variable {X : Type u} [TopologicalSpace X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

private theorem clopens_le_zpow_zero_iff (u v : TopologicalSpace.Clopens X) :
    u ≤ clopensOrderIso (h ^ (0 : ℤ)) v ↔ u ≤ v := by
  have hz : clopensOrderIso (h ^ (0 : ℤ)) = OrderIso.refl (TopologicalSpace.Clopens X) := by
    rw [zpow_zero]; exact clopensOrderIso_refl
  rw [hz, OrderIso.refl_apply]

/-- Any $2$-step path `w → c → v` in the $h$-diagram yields an inclusion
`w.part ≤ clopensOrderIso (h ^ δ) v.part` for some `|δ| ≤ 1`. -/
theorem two_step_part_le_of_path {w c v : HDiagramVertex h P}
    (e₁ : w ⟶ c) (e₀ : c ⟶ v) :
    ∃ δ : ℤ, |δ| ≤ 1 ∧ w.part ≤ clopensOrderIso (h ^ δ) v.part := by
  cases hc₁ : e₁.color <;> cases hc₀ : e₀.color
  · exact ⟨0, by norm_num, (clopens_le_zpow_zero_iff w.part v.part).mpr
      ((e₁.le_part_of_blue hc₁).trans (e₀.le_part_of_blue hc₀))⟩
  · refine ⟨(-1 : ℤ) ^ v.level, ?_, (e₁.le_part_of_blue hc₁).trans (e₀.le_target_of_red hc₀)⟩
    rcases neg_one_pow_eq_or ℤ v.level with hm | hm <;> simp [hm]
  · refine ⟨(-1 : ℤ) ^ c.level, ?_, (e₁.le_target_of_red hc₁).trans
        ((clopensOrderIso (h ^ ((-1 : ℤ) ^ c.level))).monotone (e₀.le_part_of_blue hc₀))⟩
    rcases neg_one_pow_eq_or ℤ c.level with hm | hm <;> simp [hm]
  · refine ⟨0, by norm_num, (clopens_le_zpow_zero_iff w.part v.part).mpr ?_⟩
    have hle := (e₁.le_target_of_red hc₁).trans
      ((clopensOrderIso (h ^ ((-1 : ℤ) ^ c.level))).monotone (e₀.le_target_of_red hc₀))
    rw [e₀.level_eq, clopensOrderIso_zpow, clopensOrderIso_zpow] at hle
    have hmul : ((clopensOrderIso h) ^ ((-1 : ℤ) ^ (v.level + 1)))
        (((clopensOrderIso h) ^ ((-1 : ℤ) ^ v.level)) v.part) =
        ((clopensOrderIso h) ^ ((-1 : ℤ) ^ (v.level + 1) + (-1 : ℤ) ^ v.level)) v.part := by
      rw [zpow_add]; rfl
    have hexp : (-1 : ℤ) ^ (v.level + 1) + (-1 : ℤ) ^ v.level = 0 := by rw [pow_succ]; ring
    rwa [hmul, hexp, zpow_zero] at hle

/-- Every $2i$-step path in the $h$-diagram yields an inclusion $s(\mu) \subseteq h^j(r(\mu))$
for some $|j| \le i$. -/
theorem part_le_zpow_of_reachable (i : ℕ) :
    ∀ {m : ℕ} {u v : HDiagramVertex h P}, u.level = m + 2 * i → v.level = m →
      Quiver.Reachable u v →
      ∃ j : ℤ, |j| ≤ i ∧ u.part ≤ clopensOrderIso (h ^ j) v.part := by
  induction i with
  | zero =>
    intro m u v hu hv hr
    obtain rfl := eq_of_reachable_of_level_eq hr (by omega)
    exact ⟨0, by norm_num, (clopens_le_zpow_zero_iff u.part u.part).mpr le_rfl⟩
  | succ i ih =>
    intro m u v hu hv ⟨p⟩
    have hlen : v.level + p.length = u.level := level_add_length_path p
    cases p with
    | nil => simp at hlen; omega
    | cons q e₀ =>
      cases q with
      | nil => simp at hlen; omega
      | cons r e₁ =>
        rename_i c w
        have hw_lvl : w.level = m + 2 := by have := e₁.level_eq; have := e₀.level_eq; omega
        obtain ⟨j₂, hj₂, hle₂⟩ := ih (m := m + 2) (by omega) hw_lvl r.reachable
        obtain ⟨δ, hδ, hle₁⟩ := two_step_part_le_of_path e₁ e₀
        refine ⟨j₂ + δ, (abs_add_le j₂ δ).trans (by omega), ?_⟩
        refine (hle₂.trans ((clopensOrderIso (h ^ j₂)).monotone hle₁)).trans_eq ?_
        rw [clopensOrderIso_zpow, clopensOrderIso_zpow, clopensOrderIso_zpow, zpow_add]; rfl

private theorem two_step_blue_then_red (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m : ℕ} {u : HDiagramVertex h P} (hu : u.level = m + 2) :
    ∃ v : HDiagramVertex h P, v.level = m ∧ Quiver.Reachable u v ∧
      u.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ m)) v.part := by
  have hu1 : 1 ≤ u.level := by omega
  let g₁ := uniqueBlueOutgoing hstep hu1
  have hc1 : 1 ≤ g₁.right.level := by rw [uniqueBlueOutgoing_right_level]; omega
  let g₀ := uniqueRedOutgoing hdyn hc1
  refine ⟨g₀.right, by rw [uniqueRedOutgoing_right_level, uniqueBlueOutgoing_right_level]; omega,
    (uniqueBlueOutgoing_left hstep hu1 ▸ g₁.hom.reachable).trans
      (uniqueRedOutgoing_left hdyn hc1 ▸ g₀.hom.reachable), ?_⟩
  have hred := le_uniqueRedOutgoing_target hdyn hc1
  rw [show g₁.right.level - 1 = m by rw [uniqueBlueOutgoing_right_level]; omega] at hred
  exact (le_uniqueBlueOutgoing_right_part hstep hu1).trans hred

private theorem two_step_red_then_blue (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m : ℕ} {u : HDiagramVertex h P} (hu : u.level = m + 2) :
    ∃ v : HDiagramVertex h P, v.level = m ∧ Quiver.Reachable u v ∧
      u.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ (m + 1))) v.part := by
  have hu1 : 1 ≤ u.level := by omega
  let g₁ := uniqueRedOutgoing hdyn hu1
  have hc1 : 1 ≤ g₁.right.level := by rw [uniqueRedOutgoing_right_level]; omega
  let g₀ := uniqueBlueOutgoing hstep hc1
  refine ⟨g₀.right, by rw [uniqueBlueOutgoing_right_level, uniqueRedOutgoing_right_level]; omega,
    (uniqueRedOutgoing_left hdyn hu1 ▸ g₁.hom.reachable).trans
      (uniqueBlueOutgoing_left hstep hc1 ▸ g₀.hom.reachable), ?_⟩
  have hred := le_uniqueRedOutgoing_target hdyn hu1
  rw [show u.level - 1 = m + 1 by omega] at hred
  exact hred.trans ((clopensOrderIso (h ^ ((-1 : ℤ) ^ (m + 1)))).monotone
    (le_uniqueBlueOutgoing_right_part hstep hc1))

/-- For any vertex `u` at level `m + 2` and any shift `δ ∈ {-1, 0, 1}`, there is a $2$-step
reachable vertex `v` at level `m` with `u.part ≤ clopensOrderIso (h ^ δ) v.part`. -/
theorem exists_two_step_reachable_zpow
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m : ℕ} {u : HDiagramVertex h P} (hu : u.level = m + 2) {δ : ℤ}
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) :
    ∃ v : HDiagramVertex h P, v.level = m ∧ Quiver.Reachable u v ∧
      u.part ≤ clopensOrderIso (h ^ δ) v.part := by
  have hu1 : 1 ≤ u.level := by omega
  rcases hδ with rfl | rfl | rfl
  · rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨v, hv, hrv, hle⟩ := two_step_red_then_blue hstep hdyn hu
      exact ⟨v, hv, hrv, (hm.add_one.neg_one_pow (α := ℤ)) ▸ hle⟩
    · obtain ⟨v, hv, hrv, hle⟩ := two_step_blue_then_red hstep hdyn hu
      exact ⟨v, hv, hrv, (hm.neg_one_pow (α := ℤ)) ▸ hle⟩
  · let g₁ := uniqueBlueOutgoing hstep hu1
    have hc1 : 1 ≤ g₁.right.level := by rw [uniqueBlueOutgoing_right_level]; omega
    let g₀ := uniqueBlueOutgoing hstep hc1
    exact ⟨g₀.right,
      by rw [uniqueBlueOutgoing_right_level, uniqueBlueOutgoing_right_level]; omega,
      (uniqueBlueOutgoing_left hstep hu1 ▸ g₁.hom.reachable).trans
        (uniqueBlueOutgoing_left hstep hc1 ▸ g₀.hom.reachable),
      (clopens_le_zpow_zero_iff _ _).mpr ((le_uniqueBlueOutgoing_right_part hstep hu1).trans
        (le_uniqueBlueOutgoing_right_part hstep hc1))⟩
  · rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨v, hv, hrv, hle⟩ := two_step_blue_then_red hstep hdyn hu
      exact ⟨v, hv, hrv, (hm.neg_one_pow (α := ℤ)) ▸ hle⟩
    · obtain ⟨v, hv, hrv, hle⟩ := two_step_red_then_blue hstep hdyn hu
      exact ⟨v, hv, hrv, (hm.add_one.neg_one_pow (α := ℤ)) ▸ hle⟩

private theorem reachable_of_zpow_inter_nonempty
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m : ℕ} {Z₁ : TopologicalSpace.Clopens X} (hZ₁ : Z₁ ∈ (P m).parts) :
    ∀ i : ℕ, ∀ (u : HDiagramVertex h P), u.level = m + 2 * i →
      ∀ j : ℤ, |j| ≤ i → ((u.part : Set X) ∩ (h ^ j) '' (Z₁ : Set X)).Nonempty →
        Quiver.Reachable u ⟨m, Z₁, hZ₁⟩ := by
  intro i
  induction i with
  | zero =>
    intro u hu j hj ⟨x, hxu, y, hyZ₁, hyx⟩
    rw [Int.ofNat_zero, abs_le] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [zpow_zero, Homeomorph.one_apply] at hyx
    have heq : u.part = Z₁ := Clopens.eq_of_mem_parts (by simpa [hu] using u.part_mem) hZ₁ hxu
      (hyx ▸ hyZ₁)
    obtain rfl : u = ⟨m, Z₁, hZ₁⟩ := HDiagramVertex.ext (by omega) heq
    exact Quiver.Reachable.refl _
  | succ i ih =>
    intro u hu j hj ⟨x, hxu, y, hyZ₁, hxy⟩
    rw [abs_le] at hj
    let δ : ℤ := if j = (i : ℤ) + 1 then 1 else if j = -((i : ℤ) + 1) then -1 else 0
    let j' : ℤ := j - δ
    have hδ : δ = -1 ∨ δ = 0 ∨ δ = 1 := by dsimp only [δ]; split_ifs <;> simp
    have hj' : |j'| ≤ i := by rw [abs_le]; dsimp only [j', δ]; split_ifs <;> omega
    obtain ⟨w, hw, huw, hle⟩ :=
      exists_two_step_reachable_zpow hstep hdyn (m := m + 2 * i) (by omega) hδ
    have hxw : (h ^ δ).symm x ∈ w.part := mem_clopensOrderIso_iff.mp (hle hxu)
    have hsymm_eq : (h ^ δ).symm x = (h ^ j') y := by
      have hinv : (h ^ δ).symm = h ^ (-δ) := by rw [zpow_neg]; rfl
      rw [hinv, ← hxy, ← Homeomorph.mul_apply, ← zpow_add,
        show -δ + j = j' by dsimp only [j']; ring]
    exact huw.trans (ih w hw j' hj' ⟨(h ^ δ).symm x, hxw, y, hyZ₁, hsymm_eq.symm⟩)

/-- Equivalence between $2i$-step reachability $Z_2 \leadsto Z_1$, non-empty intersection
$Z_2 \cap h^j(Z_1) \neq \emptyset$, and inclusion $Z_2 \subseteq h^j(Z_1)$ for $|j| \le i$. -/
theorem connected_translates_tfae
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m i : ℕ} {Z₂ Z₁ : TopologicalSpace.Clopens X}
    (hZ₂ : Z₂ ∈ (P (m + 2 * i)).parts) (hZ₁ : Z₁ ∈ (P m).parts) :
    [ Quiver.Reachable (⟨m + 2 * i, Z₂, hZ₂⟩ : HDiagramVertex h P) ⟨m, Z₁, hZ₁⟩,
      ∃ j : ℤ, |j| ≤ i ∧ ((Z₂ : Set X) ∩ (h ^ j) '' (Z₁ : Set X)).Nonempty,
      ∃ j : ℤ, |j| ≤ i ∧ (Z₂ : Set X) ⊆ (h ^ j) '' (Z₁ : Set X) ].TFAE := by
  tfae_have 1 → 3 := fun hr ↦
    let ⟨j, hj, hle⟩ := part_le_zpow_of_reachable i rfl rfl hr
    ⟨j, hj, (SetLike.coe_subset_coe.mpr hle).trans_eq (coe_clopensOrderIso (h ^ j) Z₁)⟩
  tfae_have 3 → 2 := fun ⟨j, hj, hsub⟩ ↦
    let ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts hZ₂
    ⟨j, hj, x, hx, hsub hx⟩
  tfae_have 2 → 1 := fun ⟨j, hj, hne⟩ ↦
    reachable_of_zpow_inter_nonempty hstep hdyn hZ₁ i ⟨m + 2 * i, Z₂, hZ₂⟩ rfl j hj hne
  tfae_finish

/-- Equivalence between $2i$-step reachability $Z_2 \leadsto Z_1$ and non-empty intersection
$Z_2 \cap h^j(Z_1) \neq \emptyset$ for some $|j| \le i$. -/
theorem reachable_iff_exists_zpow_inter_nonempty
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m i : ℕ} {Z₂ Z₁ : TopologicalSpace.Clopens X}
    (hZ₂ : Z₂ ∈ (P (m + 2 * i)).parts) (hZ₁ : Z₁ ∈ (P m).parts) :
    Quiver.Reachable (⟨m + 2 * i, Z₂, hZ₂⟩ : HDiagramVertex h P) ⟨m, Z₁, hZ₁⟩ ↔
      ∃ j : ℤ, |j| ≤ i ∧ ((Z₂ : Set X) ∩ (h ^ j) '' (Z₁ : Set X)).Nonempty :=
  (connected_translates_tfae hstep hdyn hZ₂ hZ₁).out 1 2

/-- Equivalence between $2i$-step reachability $Z_2 \leadsto Z_1$ and inclusion
$Z_2 \subseteq h^j(Z_1)$ for some $|j| \le i$. -/
theorem reachable_iff_exists_zpow_subset
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m i : ℕ} {Z₂ Z₁ : TopologicalSpace.Clopens X}
    (hZ₂ : Z₂ ∈ (P (m + 2 * i)).parts) (hZ₁ : Z₁ ∈ (P m).parts) :
    Quiver.Reachable (⟨m + 2 * i, Z₂, hZ₂⟩ : HDiagramVertex h P) ⟨m, Z₁, hZ₁⟩ ↔
      ∃ j : ℤ, |j| ≤ i ∧ (Z₂ : Set X) ⊆ (h ^ j) '' (Z₁ : Set X) :=
  (connected_translates_tfae hstep hdyn hZ₂ hZ₁).out 1 3

/-- Equivalence between non-empty intersection $Z_2 \cap h^j(Z_1) \neq \emptyset$ and inclusion
$Z_2 \subseteq h^j(Z_1)$ for some $|j| \le i$. -/
theorem exists_zpow_inter_nonempty_iff_exists_zpow_subset
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    {m i : ℕ} {Z₂ Z₁ : TopologicalSpace.Clopens X}
    (hZ₂ : Z₂ ∈ (P (m + 2 * i)).parts) (hZ₁ : Z₁ ∈ (P m).parts) :
    (∃ j : ℤ, |j| ≤ i ∧ ((Z₂ : Set X) ∩ (h ^ j) '' (Z₁ : Set X)).Nonempty) ↔
      ∃ j : ℤ, |j| ≤ i ∧ (Z₂ : Set X) ⊆ (h ^ j) '' (Z₁ : Set X) :=
  (connected_translates_tfae hstep hdyn hZ₂ hZ₁).out 2 3

end ConnectedTranslates

section NiceFormula
variable {X : Type u} [TopologicalSpace X]

/-- The union $W(Z; m, i)$ of all level-$(m + 2i)$ blocks $Z' \in \mathcal{P}_{m+2i}$ reachable
to $Z \in \mathcal{P}_m$ in the $h$-diagram. -/
def reachableBlockUnion (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X))
    (m i : ℕ) (Z : TopologicalSpace.Clopens X) (hZ : Z ∈ (P m).parts) : Set X :=
  ⋃ (Z' : TopologicalSpace.Clopens X) (hZ' : Z' ∈ (P (m + 2 * i)).parts)
    (_ : Quiver.Reachable (⟨m + 2 * i, Z', hZ'⟩ : HDiagramVertex h P) ⟨m, Z, hZ⟩),
    (Z' : Set X)

theorem reachableBlockUnion_def (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X))
    (m i : ℕ) (Z : TopologicalSpace.Clopens X) (hZ : Z ∈ (P m).parts) :
    reachableBlockUnion h P m i Z hZ =
      ⋃ (Z' : TopologicalSpace.Clopens X) (hZ' : Z' ∈ (P (m + 2 * i)).parts)
        (_ : Quiver.Reachable (⟨m + 2 * i, Z', hZ'⟩ : HDiagramVertex h P) ⟨m, Z, hZ⟩),
        (Z' : Set X) := by rfl

@[simp, grind =] theorem mem_reachableBlockUnion_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    {m i : ℕ} {Z : TopologicalSpace.Clopens X} {hZ : Z ∈ (P m).parts} {x : X} :
    x ∈ reachableBlockUnion h P m i Z hZ ↔
      ∃ (Z' : TopologicalSpace.Clopens X) (hZ' : Z' ∈ (P (m + 2 * i)).parts),
        Quiver.Reachable (⟨m + 2 * i, Z', hZ'⟩ : HDiagramVertex h P) ⟨m, Z, hZ⟩ ∧
          x ∈ Z' := by
  simp [reachableBlockUnion_def]

/-- Truncated-orbit formula: $W(Z; m, i) = \bigcup_{|j| \le i} h^j(Z)$. -/
theorem reachableBlockUnion_eq_biUnion {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    (m i : ℕ) (Z : TopologicalSpace.Clopens X) (hZ : Z ∈ (P m).parts) :
    reachableBlockUnion h P m i Z hZ =
      ⋃ j ∈ Finset.Icc (-(i : ℤ)) i, (h ^ j) '' (Z : Set X) := by
  ext x
  simp only [mem_reachableBlockUnion_iff, mem_iUnion, Finset.mem_Icc, exists_prop]
  constructor
  · rintro ⟨Z', hZ', hr, hx⟩
    obtain ⟨j, hj, hsub⟩ := (reachable_iff_exists_zpow_subset hstep hdyn hZ' hZ).mp hr
    exact ⟨j, abs_le.mp hj, hsub hx⟩
  · rintro ⟨j, hj, hx⟩
    let Z' := Clopens.partOf (P (m + 2 * i)) x
    have hZ' : Z' ∈ (P (m + 2 * i)).parts := Clopens.partOf_mem_parts (P (m + 2 * i)) x
    have hxZ' : x ∈ Z' := Clopens.mem_partOf (P (m + 2 * i)) x
    have hr := (reachable_iff_exists_zpow_inter_nonempty hstep hdyn hZ' hZ).mpr
      ⟨j, abs_le.mpr hj, ⟨x, hxZ', hx⟩⟩
    exact ⟨Z', hZ', hr, hxZ'⟩

/-- Each `reachableBlockUnion h P m i Z hZ` is a clopen subset of `X`. -/
theorem isClopen_reachableBlockUnion (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X))
    (m i : ℕ) (Z : TopologicalSpace.Clopens X) (hZ : Z ∈ (P m).parts) :
    IsClopen (reachableBlockUnion h P m i Z hZ) := by
  classical
  let S : Finset (TopologicalSpace.Clopens X) := (P (m + 2 * i)).parts.filter fun Z' ↦
    ∃ hZ' : Z' ∈ (P (m + 2 * i)).parts,
      Quiver.Reachable (⟨m + 2 * i, Z', hZ'⟩ : HDiagramVertex h P) ⟨m, Z, hZ⟩
  have heq : reachableBlockUnion h P m i Z hZ = ⋃ Z' ∈ S, (Z' : Set X) := by
    ext x
    simp only [mem_reachableBlockUnion_iff, mem_iUnion, Finset.mem_filter, exists_prop, S]
    exact ⟨fun ⟨Z', hZ', hr, hx⟩ ↦ ⟨Z', ⟨hZ', hZ', hr⟩, hx⟩,
      fun ⟨Z', ⟨hZ', _, hr⟩, hx⟩ ↦ ⟨Z', hZ', hr, hx⟩⟩
  rw [heq]
  exact ⟨S.finite_toSet.isClosed_biUnion fun Z' _ ↦ Z'.isClosed,
    isOpen_biUnion fun Z' _ ↦ Z'.isOpen⟩

/-- Monotonicity of `reachableBlockUnion` in `i`: if `i ≤ k`, then
`reachableBlockUnion h P m i Z hZ ⊆ reachableBlockUnion h P m k Z hZ`. -/
theorem reachableBlockUnion_mono {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
    (m : ℕ) {i k : ℕ} (hik : i ≤ k) (Z : TopologicalSpace.Clopens X) (hZ : Z ∈ (P m).parts) :
    reachableBlockUnion h P m i Z hZ ⊆ reachableBlockUnion h P m k Z hZ := by
  intro x hx
  obtain ⟨Z', hZ', hr', hxZ'⟩ := mem_reachableBlockUnion_iff.mp hx
  let Z'' := Clopens.partOf (P (m + 2 * k)) x
  have hZ'' : Z'' ∈ (P (m + 2 * k)).parts := Clopens.partOf_mem_parts (P (m + 2 * k)) x
  have hxZ'' : x ∈ Z'' := Clopens.mem_partOf (P (m + 2 * k)) x
  obtain ⟨W, hW, hle⟩ := antitone_nat_of_succ_le hstep (by omega : m + 2 * i ≤ m + 2 * k) hZ''
  have hWZ' : W = Z' := Clopens.eq_of_mem_parts hW hZ' (hle hxZ'') hxZ'
  exact mem_reachableBlockUnion_iff.mpr ⟨Z'', hZ'',
    (reachable_of_part_le hstep (by dsimp only; omega) (hWZ' ▸ hle)).trans hr', hxZ''⟩

end NiceFormula

/-! ### 4. Essential minimality theorem and corollaries -/

section EssentialMinimalityTheorem
variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

private theorem hasPropertyEM_of_forall_mem_closure_orbit
    (hP : IsHRefinedPartitionSeq h P) {γ : InfPath (HDiagramVertex h P)}
    (hγ : IsBlueInfPath γ)
    (hy_orb : ∀ z : X, blueInfPathLimit hP.toIsRefinedPartitionSeq γ ∈ closure (h.flow.orbit z)) :
    HasPropertyEM γ := by
  refine ⟨hγ, fun i ↦ ?_⟩
  let m : ℕ := (γ.edge i).right.level
  let Z : TopologicalSpace.Clopens X := (γ.edge i).right.part
  have hZ : Z ∈ (P m).parts := (γ.edge i).right.part_mem
  have hyZ : blueInfPathLimit hP.toIsRefinedPartitionSeq γ ∈ (Z : Set X) :=
    mem_blueInfPathLimit hP.toIsRefinedPartitionSeq hγ i
  by_contra hnot
  push Not at hnot
  have hne : ∀ k : ℕ, (reachableBlockUnion h P m k Z hZ)ᶜ.Nonempty := fun k ↦ by
    obtain ⟨v, hvl, hnr⟩ := hnot (m + 2 * k)
    obtain ⟨w, hw⟩ := Clopens.nonempty_of_mem_parts v.part_mem
    refine ⟨w, fun hmem ↦ ?_⟩
    obtain ⟨Z', hZ', hr', hwZ'⟩ := mem_reachableBlockUnion_iff.mp hmem
    have hv : v = ⟨m + 2 * k, Z', hZ'⟩ := HDiagramVertex.ext hvl
      (Clopens.eq_of_mem_parts (by simpa [hvl] using v.part_mem) hZ' hw hwZ')
    exact hnr (hv ▸ hr')
  have hanti : ∀ k : ℕ,
      (reachableBlockUnion h P m (k + 1) Z hZ)ᶜ ⊆ (reachableBlockUnion h P m k Z hZ)ᶜ :=
    fun k ↦ compl_subset_compl.mpr
      (reachableBlockUnion_mono hP.toIsRefinedPartitionSeq.step_le m (Nat.le_succ k) Z hZ)
  have hcl : ∀ k : ℕ, IsClosed (reachableBlockUnion h P m k Z hZ)ᶜ := fun k ↦
    (isClopen_reachableBlockUnion h P m k Z hZ).isOpen.isClosed_compl
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k ↦ (reachableBlockUnion h P m k Z hZ)ᶜ) hanti hne (hcl 0).isCompact hcl
  rw [mem_iInter] at hz
  have hdisj : h.flow.orbit z ⊆ (Z : Set X)ᶜ := by
    rintro _ ⟨t, rfl⟩ hz_mem
    have hreach : z ∈ (h ^ (-t)) '' (Z : Set X) := ⟨h.flow t z, hz_mem, by
      rw [Homeomorph.flow_apply, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Homeomorph.one_apply]⟩
    refine hz t.natAbs ?_
    rw [reachableBlockUnion_eq_biUnion hP.toIsRefinedPartitionSeq.step_le hP.le_wedge_map]
    exact mem_iUnion₂.mpr ⟨-t, Finset.mem_Icc.mpr (by omega), hreach⟩
  exact closure_minimal hdisj Z.isOpen.isClosed_compl (hy_orb z) hyZ

private theorem mem_of_hasPropertyEM_of_isClosed_invariant
    (hP : IsHRefinedPartitionSeq h P) {γ : InfPath (HDiagramVertex h P)}
    (hγ : HasPropertyEM γ) {C : Set X} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCinv : h '' C = C) :
    blueInfPathLimit hP.toIsRefinedPartitionSeq γ ∈ C := by
  have hne : ∀ i : ℕ, (((γ.edge i).right.part : Set X) ∩ C).Nonempty := fun i ↦ by
    obtain ⟨n_i, hn_i⟩ := hγ.2 i
    obtain ⟨v₀, hv₀⟩ := nonempty_hDiagramVertexLevel h P n_i
    rw [mem_hDiagramVertexLevel_iff] at hv₀
    have hle : (γ.edge i).right.level ≤ n_i := hv₀ ▸ level_le_of_reachable (hn_i v₀ hv₀)
    obtain ⟨k, hreach⟩ : ∃ k : ℕ, ∀ w : HDiagramVertex h P,
        w.level = (γ.edge i).right.level + 2 * k → Quiver.Reachable w (γ.edge i).right := by
      rcases Nat.even_or_odd (n_i - (γ.edge i).right.level) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, fun w hw ↦ hn_i w (by omega)⟩
      · refine ⟨k + 1, fun w hw ↦ ?_⟩
        have hw1 : 1 ≤ w.level := by omega
        let g := uniqueBlueOutgoing hP.toIsRefinedPartitionSeq.step_le hw1
        exact (uniqueBlueOutgoing_left hP.toIsRefinedPartitionSeq.step_le hw1 ▸
          g.hom.reachable).trans (hn_i g.right (by rw [uniqueBlueOutgoing_right_level]; omega))
    obtain ⟨c₀, hc₀⟩ := hCne
    let m_i := (γ.edge i).right.level
    let Z' := Clopens.partOf (P (m_i + 2 * k)) c₀
    have hZ' : Z' ∈ (P (m_i + 2 * k)).parts := Clopens.partOf_mem_parts (P (m_i + 2 * k)) c₀
    obtain ⟨j, _, hsub⟩ := (reachable_iff_exists_zpow_subset hP.toIsRefinedPartitionSeq.step_le
      hP.le_wedge_map hZ' (γ.edge i).right.part_mem).mp
      (hreach ⟨m_i + 2 * k, Z', hZ'⟩ rfl)
    obtain ⟨z_i, hz_i_mem, hzj⟩ := hsub (Clopens.mem_partOf (P (m_i + 2 * k)) c₀)
    refine ⟨(h ^ (-j)) c₀, ?_, zpow_image_eq_of_image_eq hCinv (-j) ▸ ⟨c₀, hc₀, rfl⟩⟩
    rw [← hzj, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
      Homeomorph.one_apply]
    exact hz_i_mem
  have hanti : ∀ i : ℕ,
      (((γ.edge (i + 1)).right.part : Set X) ∩ C) ⊆ (((γ.edge i).right.part : Set X) ∩ C) :=
    fun i ↦ inter_subset_inter_left C (hγ.1.part_succ_le i)
  have hcl : ∀ i : ℕ, IsClosed (((γ.edge i).right.part : Set X) ∩ C) := fun i ↦
    (γ.edge i).right.part.isClosed.inter hCcl
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i ↦ ((γ.edge i).right.part : Set X) ∩ C) hanti hne (hcl 0).isCompact hcl
  simp only [mem_iInter, mem_inter_iff] at hz
  have hz_mem : z ∈ ⋂ i : ℕ, ((γ.edge i).right.part : Set X) := mem_iInter.mpr fun i ↦ (hz i).1
  rw [iInter_part_eq_singleton_blueInfPathLimit hP.toIsRefinedPartitionSeq hγ.1,
    mem_singleton_iff] at hz_mem
  exact hz_mem ▸ (hz 0).2

private theorem closure_orbit_subset_of_hasPropertyEM
    (hP : IsHRefinedPartitionSeq h P) {γ : InfPath (HDiagramVertex h P)}
    (hγ : HasPropertyEM γ) {C : Set X} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCinv : h '' C = C) :
    closure (h.flow.orbit (blueInfPathLimit hP.toIsRefinedPartitionSeq γ)) ⊆ C := by
  have hyC := mem_of_hasPropertyEM_of_isClosed_invariant hP hγ hCne hCcl hCinv
  refine closure_minimal (fun w hw ↦ ?_) hCcl
  obtain ⟨n, rfl⟩ := (Flow.mem_orbit_iff h.flow).mp hw
  rw [Homeomorph.flow_apply, ← zpow_image_eq_of_image_eq hCinv n]
  exact ⟨_, hyC, rfl⟩

/-- **Corollary** (`corollary-unique.minimal.set`): if an infinite blue path `γ` satisfies
property `(EM)`, then `closure (h.flow.orbit (blueInfPathLimit _ γ))` is the unique minimal
closed `h`-invariant set of `(X, h)`, and `(X, h)` is essentially minimal. -/
theorem uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM
    (hP : IsHRefinedPartitionSeq h P) {γ : InfPath (HDiagramVertex h P)}
    (hγ : HasPropertyEM γ) :
    IsMinimalInvariantSet h
        (closure (h.flow.orbit (blueInfPathLimit hP.toIsRefinedPartitionSeq γ))) ∧
      (∀ Y : Set X, IsMinimalInvariantSet h Y →
        Y = closure (h.flow.orbit (blueInfPathLimit hP.toIsRefinedPartitionSeq γ))) ∧
      IsEssentiallyMinimal h := by
  let y := blueInfPathLimit hP.toIsRefinedPartitionSeq γ
  let Y := closure (h.flow.orbit y)
  have hYne : Y.Nonempty := (h.flow.nonempty_orbit y).closure
  have hYcl : IsClosed Y := isClosed_closure
  have hYinv : h '' Y = Y := image_closure_orbit_eq h y
  have hYmin : IsMinimalInvariantSet h Y :=
    isMinimalInvariantSet_iff_image_eq.mpr ⟨hYne, hYcl, hYinv, fun Z' hZ'Y hZ'ne hZ'cl hZ'inv ↦
      Subset.antisymm hZ'Y (closure_orbit_subset_of_hasPropertyEM hP hγ hZ'ne hZ'cl hZ'inv)⟩
  have huniq : ∀ Z : Set X, IsMinimalInvariantSet h Z → Z = Y := fun Z hZ ↦
    (hZ.eq_of_subset
      (closure_orbit_subset_of_hasPropertyEM hP hγ hZ.nonempty hZ.isClosed hZ.image_eq)
      hYne hYcl hYinv).symm
  exact ⟨hYmin, huniq, ⟨Y, hYmin, huniq⟩⟩

/-- **Theorem** (`theorem:ess_min`): `(X, h)` is essentially minimal if and only if its
$h$-diagram is essentially minimal (admits an infinite blue path satisfying property `(EM)`). -/
theorem isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram
    (hP : IsHRefinedPartitionSeq h P) :
    IsEssentiallyMinimal h ↔ IsEssentiallyMinimalDiagram h P := by
  refine ⟨?_, fun ⟨γ, hγ⟩ ↦ (uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM hP hγ).2.2⟩
  rintro ⟨Y, hY, huniq⟩
  obtain ⟨y, hy⟩ := hY.nonempty
  refine ⟨pointToBlueInfPath h hP.toIsRefinedPartitionSeq.step_le y,
    hasPropertyEM_of_forall_mem_closure_orbit hP
      (isBlueInfPath_pointToBlueInfPath h hP.toIsRefinedPartitionSeq.step_le y) fun z ↦ ?_⟩
  rw [blueInfPathLimit_pointToBlueInfPath]
  exact minimalSet_subset_closure_orbit_of_isEssentiallyMinimal ⟨Y, hY, huniq⟩ hY z hy

/-- **Corollary** (`corollary-minimality`): `(X, h)` is minimal if and only if every infinite blue
path in its $h$-diagram satisfies property `(EM)`. -/
theorem isMinimalSystem_iff_forall_hasPropertyEM (hP : IsHRefinedPartitionSeq h P) :
    IsMinimalSystem h ↔
      ∀ γ : InfPath (HDiagramVertex h P), IsBlueInfPath γ → HasPropertyEM γ := by
  constructor
  · intro hmin γ hγ
    exact hasPropertyEM_of_forall_mem_closure_orbit hP hγ fun z ↦ by
      rw [(isMinimalSystem_iff_forall_closure_orbit_eq.mp hmin).2 z]; exact Set.mem_univ _
  · intro hall
    rw [isMinimalSystem_iff_forall_closure_orbit_eq]
    refine ⟨inferInstance, fun x ↦ ?_⟩
    obtain ⟨-, huniqₓ, _⟩ := uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM hP
      (hall _ (isBlueInfPath_pointToBlueInfPath h hP.toIsRefinedPartitionSeq.step_le x))
    rw [blueInfPathLimit_pointToBlueInfPath] at huniqₓ
    refine Set.eq_univ_of_forall fun z ↦ ?_
    obtain ⟨hY_z, -, -⟩ := uniqueMinimalSet_eq_closure_orbit_of_hasPropertyEM hP
      (hall _ (isBlueInfPath_pointToBlueInfPath h hP.toIsRefinedPartitionSeq.step_le z))
    rw [blueInfPathLimit_pointToBlueInfPath] at hY_z
    rw [← huniqₓ _ hY_z]; exact subset_closure (h.flow.mem_orbit_self z)

end EssentialMinimalityTheorem

/-! ### 5. Positive and negative non-vacuity witnesses on `Bool` -/

section BoolWitnesses

private theorem boolNotHomeomorph_ne_self (b : Bool) : boolNotHomeomorph b ≠ b := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  obtain ⟨_, _, hne, -⟩ := exists_two_part_isRefinedPartitionSeq_boolNot
  intro hfix; apply hne; ext y
  by_cases hy : y = b
  · exact hy ▸ hfix
  · have hyb : boolNotHomeomorph y ≠ b :=
      fun h ↦ hy (boolNotHomeomorph.injective (h.trans hfix.symm))
    cases b <;> cases y <;> cases hval : boolNotHomeomorph _ <;> simp_all

private theorem boolNotHomeomorph_orbit_eq_univ (b : Bool) :
    boolNotHomeomorph.flow.orbit b = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases hbx : x = b
  · subst hbx; exact boolNotHomeomorph.flow.mem_orbit_self x
  · refine (Flow.mem_orbit_iff boolNotHomeomorph.flow).mpr ⟨1, ?_⟩
    rw [Homeomorph.flow_apply, zpow_one]
    have hne := boolNotHomeomorph_ne_self b
    cases b <;> cases x <;> cases hval : boolNotHomeomorph _ <;> simp_all

/-- Positive witness: `boolNotHomeomorph` on `Bool` is a minimal dynamical system. -/
theorem isMinimalSystem_boolNotHomeomorph : IsMinimalSystem boolNotHomeomorph :=
  isMinimalSystem_iff_forall_closure_orbit_eq.mpr
    ⟨inferInstance, fun b ↦ by rw [boolNotHomeomorph_orbit_eq_univ b, closure_univ]⟩

/-- Positive witness: `boolNotHomeomorph` on `Bool` is essentially minimal. -/
theorem isEssentiallyMinimal_boolNotHomeomorph : IsEssentiallyMinimal boolNotHomeomorph :=
  isMinimalSystem_boolNotHomeomorph.isEssentiallyMinimal

/-- Concrete positive witness on `Bool` (`boolDiscreteMetric`): `boolNotHomeomorph` admits an
$h$-refined partition sequence whose $h$-diagram is essentially minimal and has property `(EM)` on
every infinite blue path. -/
theorem exists_boolNot_essentiallyMinimalDiagram_witness :
    let _ : MetricSpace Bool := boolDiscreteMetric
    ∃ (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens Bool))
      (_ : IsHRefinedPartitionSeq boolNotHomeomorph P),
      IsMinimalSystem boolNotHomeomorph ∧ IsEssentiallyMinimal boolNotHomeomorph ∧
        IsEssentiallyMinimalDiagram boolNotHomeomorph P ∧
        ∀ γ : InfPath (HDiagramVertex boolNotHomeomorph P),
          IsBlueInfPath γ → HasPropertyEM γ := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  obtain ⟨Q, -, -, hQref⟩ := exists_two_part_isRefinedPartitionSeq_boolNot
  exact ⟨fun _ ↦ Q, hQref, isMinimalSystem_boolNotHomeomorph,
    isEssentiallyMinimal_boolNotHomeomorph,
    (isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram hQref).mp
      isEssentiallyMinimal_boolNotHomeomorph,
    (isMinimalSystem_iff_forall_hasPropertyEM hQref).mp isMinimalSystem_boolNotHomeomorph⟩

private theorem isMinimalInvariantSet_refl_bool_singleton (b : Bool) :
    IsMinimalInvariantSet (Homeomorph.refl Bool) ({b} : Set Bool) := by
  rw [isMinimalInvariantSet_iff_image_eq]
  refine ⟨⟨b, rfl⟩, isClosed_discrete _, by simp, fun Z' hZ'sub ⟨x, hx⟩ _ _ ↦ ?_⟩
  exact Subset.antisymm hZ'sub (singleton_subset_iff.mpr ((hZ'sub hx : x = b) ▸ hx))

/-- Negative witness: `Homeomorph.refl Bool` is not essentially minimal, since `{false}` and
`{true}` are distinct minimal invariant sets. -/
theorem not_isEssentiallyMinimal_refl_bool :
    ¬ IsEssentiallyMinimal (Homeomorph.refl Bool) := by
  rintro ⟨Y, -, huniq⟩
  have hft : ({false} : Set Bool) = {true} :=
    (huniq _ (isMinimalInvariantSet_refl_bool_singleton false)).trans
      (huniq _ (isMinimalInvariantSet_refl_bool_singleton true)).symm
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp (hft ▸ rfl))

/-- Concrete negative witness on `Bool` (`boolDiscreteMetric`): `Homeomorph.refl Bool` admits an
$h$-refined partition sequence whose $h$-diagram is not essentially minimal. -/
theorem exists_boolRefl_not_essentiallyMinimalDiagram_witness :
    let _ : MetricSpace Bool := boolDiscreteMetric
    ∃ (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens Bool))
      (_ : IsHRefinedPartitionSeq (Homeomorph.refl Bool) P),
      ¬ IsEssentiallyMinimal (Homeomorph.refl Bool) ∧
        ¬ IsEssentiallyMinimalDiagram (Homeomorph.refl Bool) P := by
  let _ : MetricSpace Bool := boolDiscreteMetric
  obtain ⟨P, hP⟩ := exists_isHRefinedPartitionSeq (Homeomorph.refl Bool)
  exact ⟨P, hP, not_isEssentiallyMinimal_refl_bool,
    (isEssentiallyMinimal_iff_isEssentiallyMinimalDiagram hP).not.mp
      not_isEssentiallyMinimal_refl_bool⟩

end BoolWitnesses

end Papers.arxiv_2603_14540
