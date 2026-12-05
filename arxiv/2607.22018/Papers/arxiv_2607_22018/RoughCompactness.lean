module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Mandal, Lakshmi Kanta Dey,
   Pratikshan Mondal, "Unlocking novel topological structures via rough families",
   arXiv:2607.22018, https://arxiv.org/abs/2607.22018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.MooreSmithNet
public import Papers.arxiv_2607_22018.RoughTopology

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Real

/-!
# Rough Compactness and Rough Connectedness

This module formalizes Section 5 of Sourav Mandal, Lakshmi Kanta Dey, and Pratikshan Mondal,
*Unlocking Novel Topological Structures via Rough Families* (`arXiv:2607.22018`), in Lean with
standard axioms.

## Main declarations

- `IsRoughCompact`, `IsRoughCompactSpace`, `IsRoughPreconnected`, `IsRoughConnected`,
  `IsRoughConnectedSpace`: rough compactness and rough connectedness with roughness
  $\mathscr{F}$, together with singleton-family characterizations and equivalence with compactness
  and connectedness of `(X, roughTopology ℱ)`.
- `IsRoughClosed.isRoughCompact`, `isClosed_and_not_isRoughCompact_sorgenfrey_Ico_two_three`,
  `counterexample_remark5_ii_Icc_two_four_not_roughCompact`, `witness_remark5_ii_nat_discrete`,
  `witness_remark5_ii_sorgenfrey`: hereditary properties for rough closed sets and sharp
  counterexamples for ordinary closed subsets.
- `example9Map`, `not_isRoughCompact_realHalf_Ico_one_fifth_one`,
  `counterexample_example9_Ioc_not_roughCompact`,
  `repaired_example9_continuous_not_preserves_isRoughCompact`: failure of continuous maps to
  preserve rough compactness, erratum witness for $(0, 4]$ in `SorgenfreyLine`, and repaired
  Euclidean witness.
- `IsRoughContinuous.isRoughCompact_image`, `IsRoughContinuous.isRoughConnected_image`,
  `RoughHomeomorph.isRoughCompactSpace_iff`, `RoughHomeomorph.isRoughConnectedSpace_iff`,
  `areRoughHomeomorphic_isRoughCompactSpace_congr`,
  `areRoughHomeomorphic_isRoughConnectedSpace_congr`: preservation under rough continuity and
  invariance under rough homeomorphisms.
- `IsRoughNetClusterPt`, `IsRoughNetClusterPt.isNetClusterPt_roughTopology`,
  `counterexample_isNetClusterPt_roughTopology_not_isRoughNetClusterPt`,
  `isRoughCompactSpace_of_forall_net_clusterPt`: Moore--Smith net cluster points with roughness
  $\mathscr{F}$ and the net compactness criterion via finite intersections of $\mathscr{F}$-closed
  sets.
- `IsRoughT2Space`, `isRoughT2Space_iff_t2Space_roughTopology`, `IsRoughT2Space.t2Space`,
  `example7_t2_not_isRoughT2Space_and_compact_not_roughClosed`,
  `IsRoughCompact.isRoughClosed_of_isRoughT2Space`: $\mathscr{F}$-$T_2$ separation and rough
  closedness of $\mathscr{F}$-compact subsets.
- `isRoughCompact_mono_topologicalSpace`, `isRoughConnected_mono_topologicalSpace`,
  `IsRoughCompact.mono_roughFamily`, `IsRoughConnected.mono_roughFamily`: monotonicity with
  respect to coarsening the topology and enlarging the rough family.

## Source correspondence

- Section 5, Def. 5.1: `IsRoughCompact`, `isRoughCompact_def`,
  `isRoughCompact_iff`, `IsRoughCompact.elim_finite_subcover`,
  `isRoughCompact_of_elim_finite_subcover`, `isRoughCompact_iff_finite_subcover`,
  `IsRoughCompactSpace`, `isRoughCompactSpace_def`, `isRoughCompactSpace_iff`,
  `IsRoughPreconnected`, `isRoughPreconnected_def`, `isRoughPreconnected_iff`,
  `IsRoughConnected`, `isRoughConnected_def`, `isRoughConnected_iff`, `IsRoughConnectedSpace`,
  `isRoughConnectedSpace_def`, `isRoughConnectedSpace_iff`,
  `isRoughConnectedSpace_iff_isRoughConnected_univ`, `isRoughCompact_bot_iff`,
  `isRoughCompactSpace_bot_iff`, `isRoughConnected_bot_iff`, `isRoughConnectedSpace_bot_iff`.
- Section 5, Thm. 5.3: `isRoughCompact_iff_isCompact_roughTopology`,
  `isRoughCompactSpace_iff_compactSpace_roughTopology`,
  `isRoughConnected_iff_isConnected_roughTopology`,
  `isRoughConnectedSpace_iff_connectedSpace_roughTopology`.
- Section 5, Remark 5(i)–(ii): `IsCompact.isRoughCompact`, `CompactSpace.isRoughCompactSpace`,
  `IsConnected.isRoughConnected`, `ConnectedSpace.isRoughConnectedSpace`,
  `not_isCompact_and_isRoughCompactSpace_nat_discrete`,
  `not_isConnected_and_isRoughConnectedSpace_sorgenfrey`, `IsRoughClosed.isRoughCompact`,
  `isClosed_and_not_isRoughCompact_sorgenfrey_Ico_two_three`,
  `counterexample_remark5_ii_Icc_two_four_not_roughCompact`, `witness_remark5_ii_nat_discrete`,
  `witness_remark5_ii_sorgenfrey`.
- Section 5, Ex. 9: `example9Map`, `example9Map_def`, `example9Map_apply`,
  `continuous_example9Map`, `example9Map_image_Ioc`,
  `not_isRoughCompact_realHalf_Ico_one_fifth_one`,
  `counterexample_example9_Ioc_not_roughCompact`,
  `repaired_example9_continuous_not_preserves_isRoughCompact`.
- Section 5, Thm. 5.1 & Cor. 5: `IsRoughContinuous.isRoughCompact_image`,
  `IsRoughContinuous.isRoughCompact_range`, `IsRoughContinuous.isRoughConnected_image`,
  `IsRoughContinuous.isRoughConnected_range`, `RoughHomeomorph.isRoughCompactSpace_iff`,
  `RoughHomeomorph.isRoughConnectedSpace_iff`,
  `areRoughHomeomorphic_isRoughCompactSpace_congr`,
  `areRoughHomeomorphic_isRoughConnectedSpace_congr`.
- Section 5, Def. 5.2 & Thm. 5.2: `IsRoughNetClusterPt`, `isRoughNetClusterPt_def`,
  `isRoughNetClusterPt_iff`, `IsRoughNetClusterPt.isNetClusterPt_roughTopology`,
  `counterexample_isNetClusterPt_roughTopology_not_isRoughNetClusterPt`,
  `isRoughCompactSpace_of_forall_net_clusterPt`.
- Section 5, $\mathscr{F}$-$T_2$ & Thm. 5.4: `IsRoughT2Space`, `isRoughT2Space_def`,
  `isRoughT2Space_iff`, `isRoughT2Space_iff_t2Space_roughTopology`, `IsRoughT2Space.t2Space`,
  `isRoughT2Space_iff_eq_bot_and_t2Space`,
  `example7_t2_not_isRoughT2Space_and_compact_not_roughClosed`,
  `IsRoughCompact.isRoughClosed_of_isRoughT2Space`, `IsRoughCompact.isClosed_of_isRoughT2Space`.
- Section 5, Thm. 5.5: `isRoughCompact_mono_topologicalSpace`,
  `isRoughCompactSpace_mono_topologicalSpace`, `isRoughConnected_mono_topologicalSpace`,
  `isRoughConnectedSpace_mono_topologicalSpace`, `IsRoughCompact.mono_roughFamily`,
  `IsRoughCompactSpace.mono_roughFamily`, `IsRoughConnected.mono_roughFamily`,
  `IsRoughConnectedSpace.mono_roughFamily`.

## Formalization Notes

- **Remark 5(ii)**: On `SorgenfreyLine` with $\mathscr{F}(x) = \{x, x / 2\}$, the closed interval
  $[2, 4]$ is not $\mathscr{F}$-compact (`counterexample_remark5_ii_Icc_two_four_not_roughCompact`),
  contrary to the remark's statement. Genuine witnesses separating ordinary closedness from
  $\mathscr{F}$-compactness inside $\mathscr{F}$-compact spaces are given on discrete `ℕ`
  (`witness_remark5_ii_nat_discrete`) and on `SorgenfreyLine` (`witness_remark5_ii_sorgenfrey`).
- **Example 9**: On `SorgenfreyLine` with $\mathscr{F}(x) = \{x, x / 2\}$, the half-open interval
  $(0, 4]$ is not $\mathscr{F}$-compact (`counterexample_example9_Ioc_not_roughCompact`). A
  repaired witness showing that continuous maps need not preserve rough compactness holds with
  the same map $x \mapsto \frac{1}{1 + |x|}$ on $(0, 4] \subseteq \mathbb{R}$ under $\mathscr{F} =
  \top$ and $\mathscr{L}(y) = \{y, y / 2\}$
  (`repaired_example9_continuous_not_preserves_isRoughCompact`).
- **Section 5 ($\mathscr{F}$-compact vs. $\mathscr{F}$-closed in $T_2$ spaces)**: Since $[2, 4]$ is
  not $\mathscr{F}$-compact in `SorgenfreyLine`, the singleton $\{4\}$ gives a genuine
  $\mathscr{F}$-compact subset of the $T_2$ space `SorgenfreyLine` that fails to be
  $\mathscr{F}$-closed (`example7_t2_not_isRoughT2Space_and_compact_not_roughClosed`).
-/

public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2607_22018

/-! ### Definition 5.1: Rough compactness and rough connectedness -/

section Definition5_1

variable {X : Type*} [TopologicalSpace X]

/-- A subset `A ⊆ X` is **rough compact** with roughness `ℱ` (`ℱ`-compact) if every cover of `A`
by `ℱ`-open subsets of `X` admits a finite subcover. -/
@[expose] def IsRoughCompact (ℱ : RoughFamily X) (A : Set X) : Prop :=
  ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsRoughOpen ℱ U) → A ⊆ ⋃₀ 𝒞 →
    ∃ ℱ₀ : Finset (Set X), (ℱ₀ : Set (Set X)) ⊆ 𝒞 ∧ A ⊆ ⋃₀ (ℱ₀ : Set (Set X))

/-- Definitional equation for `IsRoughCompact`. -/
lemma isRoughCompact_def (ℱ : RoughFamily X) (A : Set X) :
    IsRoughCompact ℱ A =
      (∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsRoughOpen ℱ U) → A ⊆ ⋃₀ 𝒞 →
        ∃ ℱ₀ : Finset (Set X), (ℱ₀ : Set (Set X)) ⊆ 𝒞 ∧ A ⊆ ⋃₀ (ℱ₀ : Set (Set X))) :=
  rfl

/-- Unfolding characterization of `IsRoughCompact` in terms of set families. -/
theorem isRoughCompact_iff {ℱ : RoughFamily X} {A : Set X} :
    IsRoughCompact ℱ A ↔
      ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsRoughOpen ℱ U) → A ⊆ ⋃₀ 𝒞 →
        ∃ ℱ₀ : Finset (Set X), (ℱ₀ : Set (Set X)) ⊆ 𝒞 ∧ A ⊆ ⋃₀ (ℱ₀ : Set (Set X)) :=
  Iff.rfl

/-- Extract a finite subcover from any indexed `ℱ`-open cover of an `ℱ`-compact set. -/
theorem IsRoughCompact.elim_finite_subcover {ℱ : RoughFamily X} {A : Set X}
    (hA : IsRoughCompact ℱ A) {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsRoughOpen ℱ (U i)) (hcov : A ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, U i := by
  classical
  rcases hA (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hU i)
    (by rwa [sUnion_range]) with ⟨ℱ₀, hℱ₀, hsub⟩
  have hex : ∀ V : ℱ₀, ∃ i : ι, U i = V.1 := fun V ↦ by
    rcases hℱ₀ V.2 with ⟨i, hi⟩; exact ⟨i, hi⟩
  let t : Finset ι := ℱ₀.attach.image fun V ↦ Classical.choose (hex V)
  refine ⟨t, hsub.trans fun x hx ↦ ?_⟩
  rcases mem_sUnion.mp hx with ⟨V, hVℱ₀, hxV⟩
  refine mem_iUnion₂.mpr ⟨Classical.choose (hex ⟨V, hVℱ₀⟩), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨⟨V, hVℱ₀⟩, Finset.mem_attach _ _, rfl⟩
  · rwa [Classical.choose_spec (hex ⟨V, hVℱ₀⟩)]

end Definition5_1

/-- Establish `IsRoughCompact ℱ A` from finite subcovers of indexed `ℱ`-open covers. -/
theorem isRoughCompact_of_elim_finite_subcover.{u} {X : Type u} [TopologicalSpace X]
    {ℱ : RoughFamily X} {A : Set X}
    (hA : ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsRoughOpen ℱ (U i)) → A ⊆ ⋃ i, U i →
      ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, U i) :
    IsRoughCompact ℱ A := by
  intro 𝒞 h𝒞 hcov
  have hcov' : A ⊆ ⋃ U : ↥𝒞, U.1 := by
    intro x hx
    rcases mem_sUnion.mp (hcov hx) with ⟨U, hU𝒞, hxU⟩
    exact mem_iUnion.mpr ⟨⟨U, hU𝒞⟩, hxU⟩
  rcases hA (↥𝒞) (fun U : ↥𝒞 ↦ U.1) (fun U ↦ h𝒞 U.1 U.2) hcov' with ⟨t, hsub⟩
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨V, _, rfl⟩
    exact V.2
  · intro x hx
    rcases mem_iUnion₂.mp (hsub hx) with ⟨V, hVt, hxV⟩
    exact mem_sUnion.mpr ⟨V.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hVt), hxV⟩

/-- Indexed finite-subcover characterization of `IsRoughCompact`. -/
theorem isRoughCompact_iff_finite_subcover.{u} {X : Type u} [TopologicalSpace X]
    {ℱ : RoughFamily X} {A : Set X} :
    IsRoughCompact ℱ A ↔
      ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsRoughOpen ℱ (U i)) → A ⊆ ⋃ i, U i →
        ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, U i :=
  ⟨fun hA _ U hU hcov ↦ hA.elim_finite_subcover U hU hcov,
   fun hA ↦ isRoughCompact_of_elim_finite_subcover fun ι U hU hcov ↦ @hA ι U hU hcov⟩

section Definition5_1_SpaceAndConnected

variable {X : Type*} [TopologicalSpace X]

/-- A topological space `(X, τ)` is **rough compact** with roughness `ℱ` (`ℱ`-compact) if
`Set.univ` is `ℱ`-compact. -/
@[expose] def IsRoughCompactSpace (ℱ : RoughFamily X) : Prop := IsRoughCompact ℱ Set.univ
lemma isRoughCompactSpace_def (ℱ : RoughFamily X) :
    IsRoughCompactSpace ℱ = IsRoughCompact ℱ Set.univ := rfl
theorem isRoughCompactSpace_iff {ℱ : RoughFamily X} :
    IsRoughCompactSpace ℱ ↔ IsRoughCompact ℱ Set.univ := Iff.rfl

/-- A subset `A ⊆ X` is **rough preconnected** with roughness `ℱ` if it cannot be separated by
two `ℱ`-open sets meeting `A`. -/
@[expose] def IsRoughPreconnected (ℱ : RoughFamily X) (A : Set X) : Prop :=
  ∀ U V : Set X, IsRoughOpen ℱ U → IsRoughOpen ℱ V → A ⊆ U ∪ V →
    (A ∩ U).Nonempty → (A ∩ V).Nonempty → (A ∩ (U ∩ V)).Nonempty
lemma isRoughPreconnected_def (ℱ : RoughFamily X) (A : Set X) :
    IsRoughPreconnected ℱ A =
      (∀ U V : Set X, IsRoughOpen ℱ U → IsRoughOpen ℱ V → A ⊆ U ∪ V →
        (A ∩ U).Nonempty → (A ∩ V).Nonempty → (A ∩ (U ∩ V)).Nonempty) := rfl
theorem isRoughPreconnected_iff {ℱ : RoughFamily X} {A : Set X} :
    IsRoughPreconnected ℱ A ↔
      ∀ U V : Set X, IsRoughOpen ℱ U → IsRoughOpen ℱ V → A ⊆ U ∪ V →
        (A ∩ U).Nonempty → (A ∩ V).Nonempty → (A ∩ (U ∩ V)).Nonempty := Iff.rfl

/-- A subset `A ⊆ X` is **rough connected** with roughness `ℱ` (`ℱ`-connected) if it is nonempty
and `ℱ`-preconnected. -/
@[expose] def IsRoughConnected (ℱ : RoughFamily X) (A : Set X) : Prop :=
  A.Nonempty ∧ IsRoughPreconnected ℱ A
lemma isRoughConnected_def (ℱ : RoughFamily X) (A : Set X) :
    IsRoughConnected ℱ A = (A.Nonempty ∧ IsRoughPreconnected ℱ A) := rfl
theorem isRoughConnected_iff {ℱ : RoughFamily X} {A : Set X} :
    IsRoughConnected ℱ A ↔ A.Nonempty ∧ IsRoughPreconnected ℱ A := Iff.rfl

/-- A topological space `(X, τ)` is **rough connected** with roughness `ℱ` (`ℱ`-connected) if `X`
is nonempty and cannot be expressed as a union of two disjoint nonempty `ℱ`-open sets. -/
@[expose] def IsRoughConnectedSpace (ℱ : RoughFamily X) : Prop :=
  Nonempty X ∧ ¬ ∃ U V : Set X,
    IsRoughOpen ℱ U ∧ IsRoughOpen ℱ V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ U ∪ V = Set.univ
lemma isRoughConnectedSpace_def (ℱ : RoughFamily X) :
    IsRoughConnectedSpace ℱ =
      (Nonempty X ∧ ¬ ∃ U V : Set X,
        IsRoughOpen ℱ U ∧ IsRoughOpen ℱ V ∧ U.Nonempty ∧ V.Nonempty ∧
          Disjoint U V ∧ U ∪ V = Set.univ) := rfl
theorem isRoughConnectedSpace_iff {ℱ : RoughFamily X} :
    IsRoughConnectedSpace ℱ ↔
      Nonempty X ∧ ¬ ∃ U V : Set X,
        IsRoughOpen ℱ U ∧ IsRoughOpen ℱ V ∧ U.Nonempty ∧ V.Nonempty ∧
          Disjoint U V ∧ U ∪ V = Set.univ := Iff.rfl

/-- `IsRoughConnectedSpace ℱ` is equivalent to `IsRoughConnected ℱ Set.univ`. -/
theorem isRoughConnectedSpace_iff_isRoughConnected_univ {ℱ : RoughFamily X} :
    IsRoughConnectedSpace ℱ ↔ IsRoughConnected ℱ Set.univ := by
  rw [isRoughConnectedSpace_iff, isRoughConnected_iff]
  have huniv : Nonempty X ↔ (Set.univ : Set X).Nonempty :=
    ⟨fun ⟨x⟩ ↦ ⟨x, mem_univ x⟩, fun ⟨x, _⟩ ↦ ⟨x⟩⟩
  rw [huniv]
  refine and_congr_right fun _ ↦ ⟨fun hnot U V hU hV hsub hneU hneV ↦ ?_, fun hpre hex ↦ ?_⟩
  · by_contra hemp
    rw [not_nonempty_iff_eq_empty, univ_inter, ← Set.disjoint_iff_inter_eq_empty] at hemp
    exact hnot ⟨U, V, hU, hV, by simpa using hneU, by simpa using hneV, hemp,
      Set.univ_subset_iff.mp hsub⟩
  · rcases hex with ⟨U, V, hU, hV, hneU, hneV, hdisj, hunion⟩
    have hne := hpre U V hU hV (by rw [hunion]) (by simpa using hneU) (by simpa using hneV)
    rw [univ_inter, ← Set.not_disjoint_iff_nonempty_inter] at hne
    exact hne hdisj

end Definition5_1_SpaceAndConnected

/-! ### Theorem 5.3: Characterization via `roughTopology` and `ℱ = ⊥` -/

section Theorem5_3

variable {X : Type*} [TopologicalSpace X]

/-- Theorem 5.3 (subset compactness): `A` is `ℱ`-compact in `(X, τ)` iff `A` is compact in
`(X, roughTopology ℱ)`. -/
theorem isRoughCompact_iff_isCompact_roughTopology {ℱ : RoughFamily X} {A : Set X} :
    IsRoughCompact ℱ A ↔ @IsCompact X (roughTopology ℱ) A := by
  rw [isRoughCompact_iff_finite_subcover, @isCompact_iff_finite_subcover X (roughTopology ℱ) A]
  rfl

/-- Theorem 5.3 (space compactness): `(X, τ)` is `ℱ`-compact iff `(X, roughTopology ℱ)` is
compact. -/
theorem isRoughCompactSpace_iff_compactSpace_roughTopology {ℱ : RoughFamily X} :
    IsRoughCompactSpace ℱ ↔ @CompactSpace X (roughTopology ℱ) := by
  rw [isRoughCompactSpace_iff, isRoughCompact_iff_isCompact_roughTopology,
    @isCompact_univ_iff X (roughTopology ℱ)]

/-- Theorem 5.3 (subset connectedness): `A` is `ℱ`-connected in `(X, τ)` iff `A` is connected
in `(X, roughTopology ℱ)`. -/
theorem isRoughConnected_iff_isConnected_roughTopology {ℱ : RoughFamily X} {A : Set X} :
    IsRoughConnected ℱ A ↔ @IsConnected X (roughTopology ℱ) A :=
  Iff.rfl

/-- Theorem 5.3 (space connectedness): `(X, τ)` is `ℱ`-connected iff `(X, roughTopology ℱ)` is
connected. -/
theorem isRoughConnectedSpace_iff_connectedSpace_roughTopology {ℱ : RoughFamily X} :
    IsRoughConnectedSpace ℱ ↔ @ConnectedSpace X (roughTopology ℱ) := by
  rw [isRoughConnectedSpace_iff_isRoughConnected_univ,
    isRoughConnected_iff_isConnected_roughTopology,
    @connectedSpace_iff_univ X (roughTopology ℱ)]

@[simp] theorem isRoughCompact_bot_iff {A : Set X} :
    IsRoughCompact (⊥ : RoughFamily X) A ↔ IsCompact A := by
  rw [isRoughCompact_iff_isCompact_roughTopology, roughTopology_bot]
@[simp] theorem isRoughCompactSpace_bot_iff :
    IsRoughCompactSpace (⊥ : RoughFamily X) ↔ CompactSpace X := by
  rw [isRoughCompactSpace_iff_compactSpace_roughTopology, roughTopology_bot]
@[simp] theorem isRoughConnected_bot_iff {A : Set X} :
    IsRoughConnected (⊥ : RoughFamily X) A ↔ IsConnected A := by
  rw [isRoughConnected_iff_isConnected_roughTopology, roughTopology_bot]
@[simp] theorem isRoughConnectedSpace_bot_iff :
    IsRoughConnectedSpace (⊥ : RoughFamily X) ↔ ConnectedSpace X := by
  rw [isRoughConnectedSpace_iff_connectedSpace_roughTopology, roughTopology_bot]

end Theorem5_3

/-! ### Remark 5: Comparison with ordinary compactness/connectedness and closed subsets -/

section Remark5

variable {X : Type*} [TopologicalSpace X]

/-- Remark 5(i) (subset compactness): every compact subset is `ℱ`-compact. -/
theorem IsCompact.isRoughCompact {A : Set X} (hA : IsCompact A) (ℱ : RoughFamily X) :
    IsRoughCompact ℱ A :=
  isRoughCompact_of_elim_finite_subcover fun _ U hU hcov ↦
    hA.elim_finite_subcover U (fun i ↦ (hU i).isOpen) hcov

/-- Remark 5(i) (space compactness): every compact space is `ℱ`-compact. -/
theorem CompactSpace.isRoughCompactSpace [CompactSpace X] (ℱ : RoughFamily X) :
    IsRoughCompactSpace ℱ :=
  isRoughCompactSpace_iff_compactSpace_roughTopology.mpr (compactSpace_roughTopology ℱ)

/-- Remark 5(i) (subset connectedness): every connected subset is `ℱ`-connected. -/
theorem IsConnected.isRoughConnected {A : Set X} (hA : IsConnected A) (ℱ : RoughFamily X) :
    IsRoughConnected ℱ A :=
  ⟨hA.1, fun U V hU hV hsub hneU hneV ↦
    hA.2 U V hU.isOpen hV.isOpen hsub hneU hneV⟩

/-- Remark 5(i) (space connectedness): every connected space is `ℱ`-connected. -/
theorem ConnectedSpace.isRoughConnectedSpace [ConnectedSpace X] (ℱ : RoughFamily X) :
    IsRoughConnectedSpace ℱ :=
  isRoughConnectedSpace_iff_connectedSpace_roughTopology.mpr (connectedSpace_roughTopology ℱ)

/-- Remark 5(i) non-converse for compactness: `(ℕ, ⊥)` is not compact, yet is `natIciRoughFamily`-
compact. -/
theorem not_isCompact_and_isRoughCompactSpace_nat_discrete :
    ¬ @CompactSpace ℕ ⊥ ∧ @IsRoughCompactSpace ℕ ⊥ natIciRoughFamily :=
  ⟨counterexample_thm4_6_compact_nat_discrete.1,
    (@isRoughCompactSpace_iff_compactSpace_roughTopology ℕ ⊥ natIciRoughFamily).mpr
      counterexample_thm4_6_compact_nat_discrete.2⟩

/-- Remark 5(i) non-converse for connectedness: `SorgenfreyLine` is not connected, yet is
`sorgenfreyTwoAbsRoughFamily`-connected. -/
theorem not_isConnected_and_isRoughConnectedSpace_sorgenfrey :
    ¬ ConnectedSpace SorgenfreyLine ∧ IsRoughConnectedSpace sorgenfreyTwoAbsRoughFamily :=
  ⟨counterexample_thm4_6_connected_sorgenfrey.1,
    isRoughConnectedSpace_iff_connectedSpace_roughTopology.mpr
      counterexample_thm4_6_connected_sorgenfrey.2⟩

/-- Remark 5(ii) (hereditary property): an `ℱ`-closed subset of an `ℱ`-compact space is
`ℱ`-compact. -/
theorem IsRoughClosed.isRoughCompact {ℱ : RoughFamily X} (hX : IsRoughCompactSpace ℱ)
    {A : Set X} (hA : IsRoughClosed ℱ A) :
    IsRoughCompact ℱ A := by
  have _ : @CompactSpace X (roughTopology ℱ) :=
    isRoughCompactSpace_iff_compactSpace_roughTopology.mp hX
  exact isRoughCompact_iff_isCompact_roughTopology.mpr
    (@IsClosed.isCompact X (roughTopology ℱ) _ inferInstance (isClosed_roughTopology_iff.mpr hA))

open TopologicalSpace.SorgenfreyLine

private lemma mem_sorgenfreyIco_iff' {x : SorgenfreyLine} {a b : ℝ} :
    x ∈ Set.Ico (ofReal a) (ofReal b) ↔ a ≤ x.toReal ∧ x.toReal < b := by
  rw [Set.mem_Ico, ← toReal_le_toReal, ← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]

private lemma mem_sorgenfreyIcc_iff' {x : SorgenfreyLine} {a b : ℝ} :
    x ∈ Set.Icc (ofReal a) (ofReal b) ↔ a ≤ x.toReal ∧ x.toReal ≤ b := by
  rw [Set.mem_Icc, ← toReal_le_toReal, ← toReal_le_toReal, toReal_ofReal, toReal_ofReal]

private lemma mem_sorgenfreyIoc_iff' {x : SorgenfreyLine} {a b : ℝ} :
    x ∈ Set.Ioc (ofReal a) (ofReal b) ↔ a < x.toReal ∧ x.toReal ≤ b := by
  rw [Set.mem_Ioc, ← toReal_lt_toReal, ← toReal_le_toReal, toReal_ofReal, toReal_ofReal]

private noncomputable def dyadicHalfHull (x y : ℝ) : Set SorgenfreyLine :=
  ⋃ k : ℕ, Set.Ico (ofReal (x / (2 : ℝ) ^ k)) (ofReal (y / (2 : ℝ) ^ k))

private lemma isRoughOpen_dyadicHalfHull (x y : ℝ) :
    IsRoughOpen sorgenfreyHalfRoughFamily (dyadicHalfHull x y) := by
  rw [isRoughOpen_iff]
  refine ⟨isOpen_iUnion fun k ↦ SorgenfreyLine.isOpen_Ico _ _, fun z hz ↦ ?_⟩
  rcases mem_iUnion.mp hz with ⟨k, hzk⟩
  rw [mem_sorgenfreyIco_iff'] at hzk
  rw [sorgenfreyHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff]
  refine ⟨hz, mem_iUnion.mpr ⟨k + 1, mem_sorgenfreyIco_iff'.mpr ?_⟩⟩
  rw [toReal_ofReal, pow_succ, ← div_div, ← div_div]
  exact ⟨by linarith [hzk.1], by linarith [hzk.2]⟩

/-- Remark 5(ii) calculation: in `SorgenfreyLine` with `sorgenfreyHalfRoughFamily`, the closed
interval `[2, 3)` is not `ℱ`-compact, as `{[0, 3 - 1/(n+1)) : n ∈ ℕ}` covers `[2, 3)` with no
finite subcover. -/
theorem isClosed_and_not_isRoughCompact_sorgenfrey_Ico_two_three :
    IsClosed (Set.Ico (ofReal 2) (ofReal 3)) ∧
      ¬ IsRoughCompact sorgenfreyHalfRoughFamily (Set.Ico (ofReal 2) (ofReal 3)) := by
  refine ⟨SorgenfreyLine.isClosed_Ico _ _, fun hcomp ↦ ?_⟩
  let U : ℕ → Set SorgenfreyLine :=
    fun n ↦ Set.Ico (ofReal 0) (ofReal (3 - 1 / ((n : ℝ) + 1)))
  have hU : ∀ n : ℕ, IsRoughOpen sorgenfreyHalfRoughFamily (U n) := fun n ↦ by
    have hpos : (0 : ℝ) < 3 - 1 / ((n : ℝ) + 1) := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    exact isRoughOpen_sorgenfreyHalf_Ico_zero_pos hpos
  have hcov : Set.Ico (ofReal 2) (ofReal 3) ⊆ ⋃ n : ℕ, U n := by
    intro x hx
    rw [mem_sorgenfreyIco_iff'] at hx
    rcases exists_nat_gt (1 / (3 - x.toReal)) with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, mem_sorgenfreyIco_iff'.mpr ⟨by linarith [hx.1], ?_⟩⟩
    have hdiff : 0 < 3 - x.toReal := by linarith [hx.2]
    have h1 : 1 < (n : ℝ) * (3 - x.toReal) := (div_lt_iff₀ hdiff).mp hn
    have h2 : 1 < (3 - x.toReal) * ((n : ℝ) + 1) := by nlinarith
    have h3 : 1 / ((n : ℝ) + 1) < 3 - x.toReal := (div_lt_iff₀ (by positivity)).mpr h2
    linarith
  rcases hcomp.elim_finite_subcover U hU hcov with ⟨t, ht⟩
  let N : ℕ := t.sup id
  let y : SorgenfreyLine := ofReal (3 - 1 / ((N : ℝ) + 1))
  have hyIco : y ∈ Set.Ico (ofReal 2) (ofReal 3) := by
    rw [mem_sorgenfreyIco_iff', toReal_ofReal]
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  rcases mem_iUnion₂.mp (ht hyIco) with ⟨n, hnt, hyn⟩
  rw [mem_sorgenfreyIco_iff', toReal_ofReal] at hyn
  have hnle : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
    have : n ≤ N := Finset.le_sup (f := id) hnt
    exact_mod_cast Nat.succ_le_succ this
  have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hnle
  linarith [hyn.2]

/-- Erratum witness for Remark 5(ii): on `SorgenfreyLine` with `sorgenfreyHalfRoughFamily`, the
closed interval `[2, 4]` is NOT `ℱ`-compact, refuting the paper's statement that `[2, 4]` is
`ℱ`-compact in Example 7. -/
theorem counterexample_remark5_ii_Icc_two_four_not_roughCompact :
    ¬ IsRoughCompact sorgenfreyHalfRoughFamily (Set.Icc (ofReal 2) (ofReal 4)) := by
  intro hcomp
  let U : ℕ → Set SorgenfreyLine := fun m ↦
    Nat.rec (dyadicHalfHull 2 (5 / 2) ∪ dyadicHalfHull 4 5)
      (fun n _ ↦ Set.Ico (ofReal 0) (ofReal (4 - 1 / ((n : ℝ) + 1)))) m
  have hU : ∀ m : ℕ, IsRoughOpen sorgenfreyHalfRoughFamily (U m) := by
    intro m; cases m with
    | zero =>
      exact (isRoughOpen_dyadicHalfHull 2 (5 / 2)).union (isRoughOpen_dyadicHalfHull 4 5)
    | succ n =>
      have hpos : (0 : ℝ) < 4 - 1 / ((n : ℝ) + 1) := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      exact isRoughOpen_sorgenfreyHalf_Ico_zero_pos hpos
  have hcov : Set.Icc (ofReal 2) (ofReal 4) ⊆ ⋃ m : ℕ, U m := by
    intro x hx
    rw [mem_sorgenfreyIcc_iff'] at hx
    rcases eq_or_lt_of_le hx.2 with hx4 | hxlt
    · refine mem_iUnion.mpr ⟨0, Or.inr (mem_iUnion.mpr ⟨0, mem_sorgenfreyIco_iff'.mpr ?_⟩)⟩
      rw [pow_zero, div_one, div_one, hx4]; norm_num
    · rcases exists_nat_gt (1 / (4 - x.toReal)) with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨n + 1, mem_sorgenfreyIco_iff'.mpr ⟨by linarith [hx.1], ?_⟩⟩
      have hdiff : 0 < 4 - x.toReal := by linarith
      have h1 : 1 < (n : ℝ) * (4 - x.toReal) := (div_lt_iff₀ hdiff).mp hn
      have h2 : 1 < (4 - x.toReal) * ((n : ℝ) + 1) := by nlinarith
      have h3 : 1 / ((n : ℝ) + 1) < 4 - x.toReal := (div_lt_iff₀ (by positivity)).mpr h2
      linarith
  rcases hcomp.elim_finite_subcover U hU hcov with ⟨t, ht⟩
  let N : ℕ := t.sup id
  let y : SorgenfreyLine := ofReal (4 - 1 / ((N : ℝ) + 1))
  have hy3 : (3 : ℝ) ≤ y.toReal := by
    rw [toReal_ofReal]
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hylt4 : y.toReal < 4 := by
    rw [toReal_ofReal]
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hyIcc : y ∈ Set.Icc (ofReal 2) (ofReal 4) :=
    mem_sorgenfreyIcc_iff'.mpr ⟨by linarith, hylt4.le⟩
  rcases mem_iUnion₂.mp (ht hyIcc) with ⟨m, hmt, hym⟩
  cases m with
  | zero =>
    rcases hym with hleft | hright
    · rcases mem_iUnion.mp hleft with ⟨k, hk⟩
      rw [mem_sorgenfreyIco_iff'] at hk
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hupper : (5 / 2 : ℝ) / (2 : ℝ) ^ k ≤ 5 / 2 := div_le_self (by norm_num) hpow
      linarith [hk.2]
    · rcases mem_iUnion.mp hright with ⟨k, hk⟩
      rw [mem_sorgenfreyIco_iff'] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [pow_zero, div_one] at hk; linarith [hk.1]
      · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
          simpa using (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hkpos) :
            (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k)
        have hupper : (5 : ℝ) / (2 : ℝ) ^ k ≤ 5 / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
        linarith [hk.2]
  | succ n =>
    rw [mem_sorgenfreyIco_iff', toReal_ofReal] at hym
    have hnle : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      have h1 : n + 1 ≤ N := Finset.le_sup (f := id) hmt
      have h2 : n + 1 ≤ N + 1 := Nat.le_succ_of_le h1
      exact_mod_cast h2
    have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hnle
    linarith [hym.2]

/-- Genuine witness for Remark 5(ii) on discrete `(ℕ, ⊥)`: with `ℱ 0 = Set.univ` and
`ℱ (n + 1) = {n + 1}`, `(ℕ, ⊥)` is `ℱ`-compact, whereas `{n : ℕ | 1 ≤ n}` is closed yet not
`ℱ`-compact. -/
theorem witness_remark5_ii_nat_discrete :
    let ℱ : RoughFamily ℕ :=
      ⟨fun n ↦ Nat.rec Set.univ (fun k _ ↦ {k + 1}) n,
       fun n ↦ by cases n <;> simp⟩
    @IsRoughCompactSpace ℕ ⊥ ℱ ∧
      @IsClosed ℕ ⊥ {n : ℕ | 1 ≤ n} ∧
      ¬ @IsRoughCompact ℕ ⊥ ℱ {n : ℕ | 1 ≤ n} := by
  intro ℱ
  refine ⟨?_, @isClosed_discrete ℕ ⊥ (@DiscreteTopology.mk ℕ ⊥ rfl) _, fun hcomp ↦ ?_⟩
  · refine @isRoughCompact_of_elim_finite_subcover ℕ ⊥ ℱ Set.univ fun _ U hU hcov ↦ ?_
    rcases mem_iUnion.mp (hcov (mem_univ (0 : ℕ))) with ⟨i₀, hi₀⟩
    have huniv : Set.univ ⊆ U i₀ := ((@isRoughOpen_iff ℕ ⊥ ℱ (U i₀)).mp (hU i₀)).2 0 hi₀
    exact ⟨{i₀}, fun n _ ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, huniv (mem_univ n)⟩⟩
  · let U : ℕ → Set ℕ := fun n ↦ {n + 1}
    have hU : ∀ n : ℕ, @IsRoughOpen ℕ ⊥ ℱ (U n) := fun n ↦ by
      rw [@isRoughOpen_iff ℕ ⊥]
      refine ⟨@isOpen_discrete ℕ ⊥ (@DiscreteTopology.mk ℕ ⊥ rfl) _, fun x hx ↦ ?_⟩
      rcases mem_singleton_iff.mp hx with rfl; exact Subset.rfl
    have hcov : {n : ℕ | 1 ≤ n} ⊆ ⋃ n : ℕ, U n := by
      intro m hm
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm) with ⟨n, rfl⟩
      exact mem_iUnion.mpr ⟨n, mem_singleton _⟩
    rcases hcomp.elim_finite_subcover U hU hcov with ⟨t, ht⟩
    let N : ℕ := t.sup id
    have hN : N + 2 ∈ {n : ℕ | 1 ≤ n} := Nat.le_add_left 1 (N + 1)
    rcases mem_iUnion₂.mp (ht hN) with ⟨n, hnt, hmem⟩
    have heq : N + 2 = n + 1 := mem_singleton_iff.mp hmem
    have hle : n ≤ N := Finset.le_sup (f := id) hnt
    omega

/-- Genuine witness for Remark 5(ii) on `SorgenfreyLine`: setting `ℱ (ofReal 0) = Set.univ` and
`ℱ x = {x, ofReal (x.toReal / 2)}` for `x ≠ ofReal 0` makes `SorgenfreyLine` `ℱ`-compact, while
`[2, 3)` is closed yet not `ℱ`-compact. -/
theorem witness_remark5_ii_sorgenfrey :
    let ℱ : RoughFamily SorgenfreyLine :=
      ⟨fun x ↦ @ite (Set SorgenfreyLine) (x = ofReal 0) (Classical.propDecidable _)
          Set.univ {x, ofReal (x.toReal / 2)},
       fun x ↦ by classical split_ifs <;> simp⟩
    IsRoughCompactSpace ℱ ∧
      IsClosed (Set.Ico (ofReal 2) (ofReal 3)) ∧
      ¬ IsRoughCompact ℱ (Set.Ico (ofReal 2) (ofReal 3)) := by
  intro ℱ
  refine ⟨?_, SorgenfreyLine.isClosed_Ico _ _, fun hcomp ↦ ?_⟩
  · refine isRoughCompact_of_elim_finite_subcover fun _ U hU hcov ↦ ?_
    rcases mem_iUnion.mp (hcov (mem_univ (ofReal 0))) with ⟨i₀, hi₀⟩
    have huniv : Set.univ ⊆ U i₀ := by
      have hsub := (hU i₀).subset_of_mem hi₀; classical
      simpa [ℱ] using hsub
    exact ⟨{i₀}, fun x _ ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, huniv (mem_univ x)⟩⟩
  · let U : ℕ → Set SorgenfreyLine :=
      fun n ↦ dyadicHalfHull 2 (3 - 1 / ((n : ℝ) + 1))
    have hU : ∀ n : ℕ, IsRoughOpen ℱ (U n) := fun n ↦ by
      have hhalf := isRoughOpen_dyadicHalfHull 2 (3 - 1 / ((n : ℝ) + 1))
      rw [isRoughOpen_iff] at hhalf ⊢
      refine ⟨hhalf.1, fun x hx ↦ ?_⟩
      have hxne : x ≠ ofReal 0 := by
        intro hx0
        rcases mem_iUnion.mp hx with ⟨k, hk⟩
        rw [hx0, mem_sorgenfreyIco_iff', toReal_ofReal] at hk
        have hpos : (0 : ℝ) < 2 / (2 : ℝ) ^ k := by positivity
        linarith [hk.1]
      have hsub := hhalf.2 x hx
      rw [sorgenfreyHalfRoughFamily_apply] at hsub
      dsimp [ℱ]
      split_ifs with hx0
      · exact absurd hx0 hxne
      · exact hsub
    have hcov : Set.Ico (ofReal 2) (ofReal 3) ⊆ ⋃ n : ℕ, U n := by
      intro x hx
      rw [mem_sorgenfreyIco_iff'] at hx
      rcases exists_nat_gt (1 / (3 - x.toReal)) with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨0, mem_sorgenfreyIco_iff'.mpr ?_⟩⟩
      rw [pow_zero, div_one, div_one]
      have hdiff : 0 < 3 - x.toReal := by linarith [hx.2]
      have h1 : 1 < (n : ℝ) * (3 - x.toReal) := (div_lt_iff₀ hdiff).mp hn
      have h2 : 1 < (3 - x.toReal) * ((n : ℝ) + 1) := by nlinarith
      have h3 : 1 / ((n : ℝ) + 1) < 3 - x.toReal := (div_lt_iff₀ (by positivity)).mpr h2
      exact ⟨hx.1, by linarith⟩
    rcases hcomp.elim_finite_subcover U hU hcov with ⟨t, ht⟩
    let N : ℕ := t.sup id
    let y : SorgenfreyLine := ofReal (3 - 1 / ((N : ℝ) + 1))
    have hyIco : y ∈ Set.Ico (ofReal 2) (ofReal 3) := by
      rw [mem_sorgenfreyIco_iff', toReal_ofReal]
      have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
    rcases mem_iUnion₂.mp (ht hyIco) with ⟨n, hnt, hyn⟩
    rcases mem_iUnion.mp hyn with ⟨k, hk⟩
    rw [mem_sorgenfreyIco_iff', toReal_ofReal] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [pow_zero, div_one] at hk
      have hnle : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have : n ≤ N := Finset.le_sup (f := id) hnt
        exact_mod_cast Nat.succ_le_succ this
      have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hnle
      linarith [hk.2]
    · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hkpos) :
          (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k)
      have h3pos : (0 : ℝ) < 3 - 1 / ((n : ℝ) + 1) := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hupper : (3 - 1 / ((n : ℝ) + 1)) / (2 : ℝ) ^ k ≤ 3 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show 1 / ((n : ℝ) + 1) > 0 by positivity]
      have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hk.2]

end Remark5

/-! ### Example 9: Continuous maps need not preserve rough compactness -/

section Example9

open TopologicalSpace.SorgenfreyLine

/-- The map $f(x) = \frac{1}{1 + |x|}$ from `SorgenfreyLine` to `ℝ` in Example 9. -/
@[expose] noncomputable def example9Map (x : SorgenfreyLine) : ℝ :=
  1 / (1 + |x.toReal|)

/-- Definitional equation for `example9Map`. -/
lemma example9Map_def :
    example9Map = fun x : SorgenfreyLine ↦ 1 / (1 + |x.toReal|) :=
  rfl

/-- Pointwise evaluation of `example9Map`. -/
@[simp, grind =] lemma example9Map_apply (x : SorgenfreyLine) :
    example9Map x = 1 / (1 + |x.toReal|) :=
  rfl

/-- `example9Map` is continuous from `SorgenfreyLine` to Euclidean `ℝ`. -/
theorem continuous_example9Map : Continuous example9Map := by
  have hcont : Continuous fun r : ℝ ↦ 1 / (1 + |r|) :=
    continuous_const.div (continuous_const.add continuous_abs) fun r ↦ by
      have : 0 ≤ |r| := abs_nonneg r; linarith
  exact hcont.comp SorgenfreyLine.continuous_toReal

/-- `example9Map` maps `(0, 4]` in `SorgenfreyLine` onto `[1 / 5, 1)` in `ℝ`. -/
theorem example9Map_image_Ioc :
    example9Map '' Set.Ioc (ofReal 0) (ofReal 4) = Set.Ico (1 / 5 : ℝ) 1 := by
  ext y
  rw [mem_image, Set.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sorgenfreyIoc_iff'] at hx
    rw [example9Map_apply, abs_of_pos hx.1]
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) (by linarith [hx.1])]; linarith [hx.2]
    · rw [div_lt_one (by linarith [hx.1])]; linarith [hx.1]
  · rintro ⟨hy1, hy2⟩
    have hypos : 0 < y := by linarith
    refine ⟨ofReal ((1 - y) / y), mem_sorgenfreyIoc_iff'.mpr ?_, ?_⟩
    · rw [toReal_ofReal]
      refine ⟨div_pos (by linarith) hypos, ?_⟩
      rw [div_le_iff₀ hypos]; linarith
    · rw [example9Map_apply, toReal_ofReal, abs_of_pos (div_pos (by linarith) hypos)]
      have hden : 1 + (1 - y) / y = 1 / y := by field_simp [hypos.ne']; ring
      rw [hden, one_div_one_div]

/-- `[1 / 5, 1)` is not `realHalfRoughFamily`-compact in Euclidean `ℝ`. -/
theorem not_isRoughCompact_realHalf_Ico_one_fifth_one :
    ¬ IsRoughCompact realHalfRoughFamily (Set.Ico (1 / 5 : ℝ) 1) := by
  intro hcomp
  let U : ℕ → Set ℝ := fun n ↦ Set.Ioo 0 (1 - 1 / ((n : ℝ) + 2))
  have hU : ∀ n : ℕ, IsRoughOpen realHalfRoughFamily (U n) := fun n ↦ by
    rw [isRoughOpen_iff]
    refine ⟨isOpen_Ioo, fun z hz ↦ ?_⟩
    rw [realHalfRoughFamily_apply, insert_subset_iff, singleton_subset_iff, Set.mem_Ioo]
    rw [Set.mem_Ioo] at hz
    exact ⟨hz, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  have hcov : Set.Ico (1 / 5 : ℝ) 1 ⊆ ⋃ n : ℕ, U n := by
    intro y hy
    rw [Set.mem_Ico] at hy
    rcases exists_nat_gt (1 / (1 - y)) with ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨n, Set.mem_Ioo.mpr ⟨by linarith [hy.1], ?_⟩⟩
    have hdiff : 0 < 1 - y := by linarith [hy.2]
    have h1 : 1 < (n : ℝ) * (1 - y) := (div_lt_iff₀ hdiff).mp hn
    have h2 : 1 < (1 - y) * ((n : ℝ) + 2) := by nlinarith
    have h3 : 1 / ((n : ℝ) + 2) < 1 - y := (div_lt_iff₀ (by positivity)).mpr h2
    linarith
  rcases hcomp.elim_finite_subcover U hU hcov with ⟨t, ht⟩
  let N : ℕ := t.sup id
  let y : ℝ := 1 - 1 / ((N : ℝ) + 2)
  have hyIco : y ∈ Set.Ico (1 / 5 : ℝ) 1 := by
    have h1 : 1 / ((N : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  rcases mem_iUnion₂.mp (ht hyIco) with ⟨n, hnt, hyn⟩
  rw [Set.mem_Ioo] at hyn
  have hnle : (n : ℝ) + 2 ≤ (N : ℝ) + 2 := by
    have : n ≤ N := Finset.le_sup (f := id) hnt
    exact_mod_cast Nat.add_le_add_right this 2
  have hdiv : 1 / ((N : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) hnle
  linarith [hyn.2]

/-- Erratum witness for Example 9: on `SorgenfreyLine` with `sorgenfreyHalfRoughFamily`, the
half-open interval `(0, 4]` is NOT `ℱ`-compact, refuting the paper's claim that `(0, 4]` is
`ℱ`-compact in `ℝ_l`. -/
theorem counterexample_example9_Ioc_not_roughCompact :
    ¬ IsRoughCompact sorgenfreyHalfRoughFamily (Set.Ioc (ofReal 0) (ofReal 4)) := by
  intro hcomp
  let U : ℕ → Set SorgenfreyLine := fun m ↦
    Nat.rec (dyadicHalfHull 4 5)
      (fun n _ ↦ dyadicHalfHull 2 (4 - 1 / ((n : ℝ) + 1))) m
  have hU : ∀ m : ℕ, IsRoughOpen sorgenfreyHalfRoughFamily (U m) := by
    intro m; cases m with
    | zero => exact isRoughOpen_dyadicHalfHull 4 5
    | succ n => exact isRoughOpen_dyadicHalfHull 2 (4 - 1 / ((n : ℝ) + 1))
  have hcov : Set.Ioc (ofReal 0) (ofReal 4) ⊆ ⋃ m : ℕ, U m := by
    intro x hx
    rw [mem_sorgenfreyIoc_iff'] at hx
    rcases eq_or_lt_of_le hx.2 with hx4 | hxlt
    · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨0, mem_sorgenfreyIco_iff'.mpr ?_⟩⟩
      rw [pow_zero, div_one, div_one, hx4]; norm_num
    · have hex : ∃ k : ℕ, 4 / (2 : ℝ) ^ k ≤ x.toReal := by
        rcases exists_nat_gt (4 / x.toReal) with ⟨k, hk⟩
        refine ⟨k, le_of_lt ?_⟩
        have hk' : 4 < (k : ℝ) * x.toReal := (div_lt_iff₀ hx.1).mp hk
        have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hx.1]
      classical
      let k₀ : ℕ := Nat.find hex
      have hk₀ : 4 / (2 : ℝ) ^ k₀ ≤ x.toReal := Nat.find_spec hex
      have hk₀_ne : k₀ ≠ 0 := by
        intro h0; rw [h0, pow_zero, div_one] at hk₀; linarith
      rcases Nat.exists_eq_succ_of_ne_zero hk₀_ne with ⟨k, hk_eq⟩
      have hmin : ¬ 4 / (2 : ℝ) ^ k ≤ x.toReal := Nat.find_min hex (by omega)
      push Not at hmin
      rw [hk_eq, pow_succ, ← div_div] at hk₀
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hmul_lt : x.toReal * (2 : ℝ) ^ k < 4 := (lt_div_iff₀ h2k_pos).mp hmin
      rcases exists_nat_gt (1 / (4 - x.toReal * (2 : ℝ) ^ k)) with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨n + 1, mem_iUnion.mpr ⟨k, mem_sorgenfreyIco_iff'.mpr ?_⟩⟩
      have hdiff : 0 < 4 - x.toReal * (2 : ℝ) ^ k := by linarith
      have h1 : 1 < (n : ℝ) * (4 - x.toReal * (2 : ℝ) ^ k) := (div_lt_iff₀ hdiff).mp hn
      have h2 : 1 < (4 - x.toReal * (2 : ℝ) ^ k) * ((n : ℝ) + 1) := by nlinarith
      have h3 : 1 / ((n : ℝ) + 1) < 4 - x.toReal * (2 : ℝ) ^ k :=
        (div_lt_iff₀ (by positivity)).mpr h2
      refine ⟨?_, ?_⟩
      · have h24 : 2 / (2 : ℝ) ^ k = 4 / (2 : ℝ) ^ k / 2 := by ring
        linarith
      · rw [lt_div_iff₀ h2k_pos]; linarith
  rcases hcomp.elim_finite_subcover U hU hcov with ⟨t, ht⟩
  let N : ℕ := t.sup id
  let y : SorgenfreyLine := ofReal (4 - 1 / ((N : ℝ) + 1))
  have hy3 : (3 : ℝ) ≤ y.toReal := by
    rw [toReal_ofReal]
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hylt4 : y.toReal < 4 := by
    rw [toReal_ofReal]
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hyIoc : y ∈ Set.Ioc (ofReal 0) (ofReal 4) :=
    mem_sorgenfreyIoc_iff'.mpr ⟨by linarith, hylt4.le⟩
  rcases mem_iUnion₂.mp (ht hyIoc) with ⟨m, hmt, hym⟩
  cases m with
  | zero =>
    rcases mem_iUnion.mp hym with ⟨k, hk⟩
    rw [mem_sorgenfreyIco_iff'] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [pow_zero, div_one] at hk; linarith [hk.1]
    · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hkpos) :
          (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k)
      have hupper : (5 : ℝ) / (2 : ℝ) ^ k ≤ 5 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
      linarith [hk.2]
  | succ n =>
    rcases mem_iUnion.mp hym with ⟨k, hk⟩
    rw [mem_sorgenfreyIco_iff'] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [pow_zero, div_one, toReal_ofReal] at hk
      have hnle : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have h1 : n + 1 ≤ N := Finset.le_sup (f := id) hmt
        have h2 : n + 1 ≤ N + 1 := Nat.le_succ_of_le h1
        exact_mod_cast h2
      have hdiv : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hnle
      linarith [hk.2]
    · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hkpos) :
          (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k)
      have h4pos : (0 : ℝ) < 4 - 1 / ((n : ℝ) + 1) := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hupper : (4 - 1 / ((n : ℝ) + 1)) / (2 : ℝ) ^ k ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show 1 / ((n : ℝ) + 1) > 0 by positivity]
      linarith [hk.2]

/-- Repaired witness for Example 9: the continuous map $f(x) = \frac{1}{1 + |x|}$ on Euclidean
`ℝ` sends the `(⊤ : RoughFamily ℝ)`-compact set `(0, 4]` onto `[1 / 5, 1)`, which is not
`realHalfRoughFamily`-compact. -/
theorem repaired_example9_continuous_not_preserves_isRoughCompact :
    let f : ℝ → ℝ := fun x ↦ 1 / (1 + |x|)
    Continuous f ∧
      IsRoughCompact (⊤ : RoughFamily ℝ) (Set.Ioc (0 : ℝ) 4) ∧
      f '' Set.Ioc (0 : ℝ) 4 = Set.Ico (1 / 5 : ℝ) 1 ∧
      ¬ IsRoughCompact realHalfRoughFamily (f '' Set.Ioc (0 : ℝ) 4) := by
  intro f
  have hfcont : Continuous f :=
    continuous_const.div (continuous_const.add continuous_abs) fun r ↦ by
      have : 0 ≤ |r| := abs_nonneg r; linarith
  have htop : IsRoughCompact (⊤ : RoughFamily ℝ) (Set.Ioc (0 : ℝ) 4) := by
    rw [isRoughCompact_iff_isCompact_roughTopology, roughTopology_top,
      @isCompact_iff_finite_subcover ℝ ⊤]
    intro ι U hU hcov
    rcases mem_iUnion.mp (hcov ⟨zero_lt_one, by norm_num⟩) with ⟨i₀, hi₀⟩
    have huniv : U i₀ = Set.univ :=
      ((@isOpen_top_iff ℝ (U i₀)).mp (hU i₀)).resolve_left fun hemp ↦ by
        rw [hemp] at hi₀; exact hi₀
    exact ⟨{i₀}, fun x _ ↦ mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, by simp [huniv]⟩⟩
  have himg : f '' Set.Ioc (0 : ℝ) 4 = Set.Ico (1 / 5 : ℝ) 1 := by
    have hcomp : f '' Set.Ioc (0 : ℝ) 4 = example9Map '' Set.Ioc (ofReal 0) (ofReal 4) := by
      ext y; simp only [mem_image, mem_sorgenfreyIoc_iff', example9Map_apply, f]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨ofReal x, by simpa using hx, by simpa using hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x.toReal, hx, hxy⟩⟩
    exact hcomp.trans example9Map_image_Ioc
  refine ⟨hfcont, htop, himg, ?_⟩
  rw [himg]
  exact not_isRoughCompact_realHalf_Ico_one_fifth_one

end Example9

/-! ### Theorem 5.1 & Corollary 5: Preservation under rough continuity -/

section Theorem5_1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Theorem 5.1(i): the image of an `ℱ`-compact set under an `(ℱ, ℒ)`-continuous map is
`ℒ`-compact. -/
theorem IsRoughContinuous.isRoughCompact_image {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f) {A : Set X} (hA : IsRoughCompact ℱ A) :
    IsRoughCompact ℒ (f '' A) := by
  rw [isRoughCompact_iff_isCompact_roughTopology] at hA ⊢
  exact @IsCompact.image X Y (roughTopology ℱ) (roughTopology ℒ) A f hA
    (isRoughContinuous_iff_continuous_roughTopology.mp hf)

/-- Theorem 5.1(i) (range form): if `(X, τ)` is `ℱ`-compact and `f : X → Y` is
`(ℱ, ℒ)`-continuous, then `Set.range f` is `ℒ`-compact. -/
theorem IsRoughContinuous.isRoughCompact_range {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f) (hX : IsRoughCompactSpace ℱ) :
    IsRoughCompact ℒ (Set.range f) := by
  rw [← Set.image_univ]; exact hf.isRoughCompact_image hX

/-- Theorem 5.1(ii): the image of an `ℱ`-connected set under an `(ℱ, ℒ)`-continuous map is
`ℒ`-connected. -/
theorem IsRoughContinuous.isRoughConnected_image {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f) {A : Set X} (hA : IsRoughConnected ℱ A) :
    IsRoughConnected ℒ (f '' A) := by
  rw [isRoughConnected_iff_isConnected_roughTopology] at hA ⊢
  exact @IsConnected.image X Y (roughTopology ℱ) (roughTopology ℒ) A hA f
    (@Continuous.continuousOn X Y (roughTopology ℱ) (roughTopology ℒ) f A
      (isRoughContinuous_iff_continuous_roughTopology.mp hf))

/-- Theorem 5.1(ii) (range form): if `(X, τ)` is `ℱ`-connected and `f : X → Y` is
`(ℱ, ℒ)`-continuous, then `Set.range f` is `ℒ`-connected. -/
theorem IsRoughContinuous.isRoughConnected_range {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    {f : X → Y} (hf : IsRoughContinuous ℱ ℒ f) (hX : IsRoughConnectedSpace ℱ) :
    IsRoughConnected ℒ (Set.range f) := by
  rw [← Set.image_univ]
  exact hf.isRoughConnected_image (isRoughConnectedSpace_iff_isRoughConnected_univ.mp hX)

/-- Corollary 5 (compactness): a rough homeomorphism preserves `IsRoughCompactSpace`. -/
theorem RoughHomeomorph.isRoughCompactSpace_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (e : RoughHomeomorph ℱ ℒ) :
    IsRoughCompactSpace ℱ ↔ IsRoughCompactSpace ℒ := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · have h := e.roughContinuous_toFun.isRoughCompact_range hX
    have hr : Set.range e.toFun = Set.univ := e.toEquiv.range_eq_univ
    rwa [hr] at h
  · have h := e.roughContinuous_invFun.isRoughCompact_range hY
    have hr : Set.range e.invFun = Set.univ := e.toEquiv.symm.range_eq_univ
    rwa [hr] at h

/-- Corollary 5 (connectedness): a rough homeomorphism preserves `IsRoughConnectedSpace`. -/
theorem RoughHomeomorph.isRoughConnectedSpace_iff {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (e : RoughHomeomorph ℱ ℒ) :
    IsRoughConnectedSpace ℱ ↔ IsRoughConnectedSpace ℒ := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · have h := e.roughContinuous_toFun.isRoughConnected_range hX
    have hr : Set.range e.toFun = Set.univ := e.toEquiv.range_eq_univ
    rw [hr] at h
    exact isRoughConnectedSpace_iff_isRoughConnected_univ.mpr h
  · have h := e.roughContinuous_invFun.isRoughConnected_range hY
    have hr : Set.range e.invFun = Set.univ := e.toEquiv.symm.range_eq_univ
    rw [hr] at h
    exact isRoughConnectedSpace_iff_isRoughConnected_univ.mpr h

/-- Corollary 5 (compactness invariance): `AreRoughHomeomorphic` spaces have equivalent
rough compactness. -/
theorem areRoughHomeomorphic_isRoughCompactSpace_congr {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (h : AreRoughHomeomorphic ℱ ℒ) :
    IsRoughCompactSpace ℱ ↔ IsRoughCompactSpace ℒ := by
  rcases h with ⟨e⟩; exact e.isRoughCompactSpace_iff

/-- Corollary 5 (connectedness invariance): `AreRoughHomeomorphic` spaces have equivalent
rough connectedness. -/
theorem areRoughHomeomorphic_isRoughConnectedSpace_congr {ℱ : RoughFamily X} {ℒ : RoughFamily Y}
    (h : AreRoughHomeomorphic ℱ ℒ) :
    IsRoughConnectedSpace ℱ ↔ IsRoughConnectedSpace ℒ := by
  rcases h with ⟨e⟩; exact e.isRoughConnectedSpace_iff

end Theorem5_1

/-! ### Definition 5.2 & Theorem 5.2: Rough net cluster points and net compactness criterion -/

section Definition5_2AndTheorem5_2

/-- A point `x : X` is a **rough cluster point** (`ℱ`-cluster point) of a net `S : D → X`
indexed by `(D, r)` if for every open set `U` containing `ℱ x` and every `α : D`, there exists
`β : D` with `r β α` and `S β ∈ U`. -/
@[expose] def IsRoughNetClusterPt {D X : Type*} [TopologicalSpace X] (r : D → D → Prop)
    (ℱ : RoughFamily X) (S : D → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → ℱ x ⊆ U → ∀ α : D, ∃ β : D, r β α ∧ S β ∈ U

/-- Definitional equation for `IsRoughNetClusterPt`. -/
lemma isRoughNetClusterPt_def {D X : Type*} [TopologicalSpace X] (r : D → D → Prop)
    (ℱ : RoughFamily X) (S : D → X) (x : X) :
    IsRoughNetClusterPt r ℱ S x =
      (∀ U : Set X, IsOpen U → ℱ x ⊆ U → ∀ α : D, ∃ β : D, r β α ∧ S β ∈ U) :=
  rfl

/-- Unfolding characterization of `IsRoughNetClusterPt`. -/
theorem isRoughNetClusterPt_iff {D X : Type*} [TopologicalSpace X] {r : D → D → Prop}
    {ℱ : RoughFamily X} {S : D → X} {x : X} :
    IsRoughNetClusterPt r ℱ S x ↔
      ∀ U : Set X, IsOpen U → ℱ x ⊆ U → ∀ α : D, ∃ β : D, r β α ∧ S β ∈ U :=
  Iff.rfl

/-- Every `ℱ`-cluster point of a net `S` is a cluster point of `S` in `(X, roughTopology ℱ)`. -/
theorem IsRoughNetClusterPt.isNetClusterPt_roughTopology {D X : Type*} [TopologicalSpace X]
    {r : D → D → Prop} {ℱ : RoughFamily X} {S : D → X} {x : X}
    (h : IsRoughNetClusterPt r ℱ S x) :
    @IsNetClusterPt D X (roughTopology ℱ) r S x := by
  intro U hU α
  rcases (@mem_nhds_iff X (roughTopology ℱ) x U).mp hU with ⟨V, hVU, hVopen, hxV⟩
  have hV' : IsRoughOpen ℱ V := hVopen
  rcases h V hV'.isOpen (hV'.subset_of_mem hxV) α with ⟨β, hβα, hSβ⟩
  exact ⟨β, hβα, hVU hSβ⟩

/-- Counterexample showing the converse of `IsRoughNetClusterPt.isNetClusterPt_roughTopology`
fails in general: on `ℝ` with `0 ↦ (-1, 1)` and `x ≠ 0 ↦ Set.univ`, `0` is a cluster point of
the constant sequence `n ↦ 2` in `roughTopology`, yet is not an `ℱ`-cluster point. -/
theorem counterexample_isNetClusterPt_roughTopology_not_isRoughNetClusterPt :
    let ℱ : RoughFamily ℝ :=
      ⟨fun x ↦ @ite (Set ℝ) (x = 0) (Classical.propDecidable _) (Set.Ioo (-1) 1) Set.univ,
       fun x ↦ by classical split_ifs with hx <;> simp [hx]⟩
    @IsNetClusterPt ℕ ℝ (roughTopology ℱ) (· ≥ ·) (fun _ : ℕ ↦ (2 : ℝ)) 0 ∧
      ¬ IsRoughNetClusterPt (· ≥ ·) ℱ (fun _ : ℕ ↦ (2 : ℝ)) 0 := by
  intro ℱ
  refine ⟨fun U hU α ↦ ?_, fun h ↦ ?_⟩
  · rcases (@mem_nhds_iff ℝ (roughTopology ℱ) 0 U).mp hU with ⟨V, hVU, hVopen, h0V⟩
    have hV' : IsRoughOpen ℱ V := hVopen
    have hIoo : Set.Ioo (-1 : ℝ) 1 ⊆ V := by
      have hsub := hV'.subset_of_mem h0V; classical
      simpa [ℱ] using hsub
    have hhalf : (1 / 2 : ℝ) ∈ V := hIoo ⟨by norm_num, by norm_num⟩
    have huniv : Set.univ ⊆ V := by
      have hsub := hV'.subset_of_mem hhalf; classical
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      simpa [ℱ, hne] using hsub
    exact ⟨α, le_rfl, hVU (huniv (mem_univ 2))⟩
  · have hsub : ℱ (0 : ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := by classical simp [ℱ]
    rcases h (Set.Ioo (-1 : ℝ) 1) isOpen_Ioo hsub 0 with ⟨β, _, hβ⟩
    norm_num at hβ

/-- Theorem 5.2: if every Moore--Smith net in `X` has an `ℱ`-cluster point, then `(X, τ)` is
`ℱ`-compact. -/
theorem isRoughCompactSpace_of_forall_net_clusterPt.{u} {X : Type u} [TopologicalSpace X]
    {ℱ : RoughFamily X}
    (hnet : ∀ (D : Type u) (r : D → D → Prop) (S : D → X),
      IsDirectedRel r → ∃ x : X, IsRoughNetClusterPt r ℱ S x) :
    IsRoughCompactSpace ℱ := by
  classical
  rw [isRoughCompactSpace_iff_compactSpace_roughTopology,
    compactSpace_roughTopology_iff_fip.{u} ℱ]
  intro ι C hC hfip
  let r : Finset ι → Finset ι → Prop := fun t₁ t₂ ↦ t₂ ⊆ t₁
  have hr : IsDirectedRel r :=
    ⟨⟨∅⟩, fun _ _ _ h₁ h₂ ↦ h₂.trans h₁,
     fun t₁ t₂ ↦ ⟨t₁ ∪ t₂, Finset.subset_union_left, Finset.subset_union_right⟩⟩
  let S : Finset ι → X := fun t ↦ (hfip t).choose
  have hS : ∀ t : Finset ι, S t ∈ ⋂ i ∈ t, C i := fun t ↦ (hfip t).choose_spec
  rcases hnet (Finset ι) r S hr with ⟨z, hz⟩
  refine ⟨z, mem_iInter.mpr fun i ↦ ?_⟩
  by_contra hzi
  have hopen : IsRoughOpen ℱ (C i)ᶜ := (hC i).isRoughOpen_compl
  rcases hz (C i)ᶜ hopen.isOpen (hopen.subset_of_mem hzi) {i} with ⟨t, hsub, hSt⟩
  have hit : i ∈ t := Finset.singleton_subset_iff.mp hsub
  exact hSt (mem_iInter₂.mp (hS t) i hit)

end Definition5_2AndTheorem5_2

/-! ### $\mathscr{F}$-$T_2$ separation and Theorem 5.4 -/

section Theorem5_4

variable {X : Type*} [TopologicalSpace X]

/-- A topological space `(X, τ)` equipped with a rough family `ℱ` is an **$\mathscr{F}$-$T_2$
space** if any two distinct points of `X` can be separated by disjoint `ℱ`-open sets. -/
@[expose] def IsRoughT2Space (ℱ : RoughFamily X) : Prop :=
  Pairwise fun x y : X ↦
    ∃ U V : Set X, IsRoughOpen ℱ U ∧ IsRoughOpen ℱ V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V
lemma isRoughT2Space_def (ℱ : RoughFamily X) :
    IsRoughT2Space ℱ =
      (Pairwise fun x y : X ↦
        ∃ U V : Set X, IsRoughOpen ℱ U ∧ IsRoughOpen ℱ V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) := rfl
theorem isRoughT2Space_iff {ℱ : RoughFamily X} :
    IsRoughT2Space ℱ ↔
      Pairwise fun x y : X ↦
        ∃ U V : Set X, IsRoughOpen ℱ U ∧ IsRoughOpen ℱ V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := Iff.rfl

/-- `(X, τ)` is an `ℱ`-$T_2$ space iff `(X, roughTopology ℱ)` is a $T_2$ space. -/
theorem isRoughT2Space_iff_t2Space_roughTopology {ℱ : RoughFamily X} :
    IsRoughT2Space ℱ ↔ @T2Space X (roughTopology ℱ) := by
  rw [isRoughT2Space_iff, @t2Space_iff X (roughTopology ℱ)]
  rfl

/-- Every `ℱ`-$T_2$ space is an ordinary $T_2$ space. -/
theorem IsRoughT2Space.t2Space {ℱ : RoughFamily X} (h : IsRoughT2Space ℱ) : T2Space X :=
  ⟨fun _ _ hxy ↦
    let ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := h hxy
    ⟨U, V, hU.isOpen, hV.isOpen, hxU, hyV, hdisj⟩⟩

/-- `(X, τ)` is an `ℱ`-$T_2$ space iff `ℱ = ⊥` and `(X, τ)` is $T_2$. -/
theorem isRoughT2Space_iff_eq_bot_and_t2Space {ℱ : RoughFamily X} :
    IsRoughT2Space ℱ ↔ ℱ = ⊥ ∧ T2Space X := by
  refine ⟨fun h ↦ ⟨?_, h.t2Space⟩, fun ⟨hbot, hT2⟩ ↦ ?_⟩
  · by_contra hne
    exact not_t2Space_roughTopology hne (isRoughT2Space_iff_t2Space_roughTopology.mp h)
  · rw [hbot, isRoughT2Space_iff_t2Space_roughTopology, roughTopology_bot]
    exact hT2

/-- Non-converse and non-closed witness in `SorgenfreyLine`: `SorgenfreyLine` is $T_2$ but not
`sorgenfreyHalfRoughFamily`-$T_2$, and `{ofReal 4}` is `sorgenfreyHalfRoughFamily`-compact yet
not `sorgenfreyHalfRoughFamily`-closed. -/
theorem example7_t2_not_isRoughT2Space_and_compact_not_roughClosed :
    T2Space SorgenfreyLine ∧
      ¬ IsRoughT2Space sorgenfreyHalfRoughFamily ∧
      IsRoughCompact sorgenfreyHalfRoughFamily ({SorgenfreyLine.ofReal 4} : Set SorgenfreyLine) ∧
      ¬ IsRoughClosed sorgenfreyHalfRoughFamily
          ({SorgenfreyLine.ofReal 4} : Set SorgenfreyLine) := by
  open TopologicalSpace.SorgenfreyLine in
  refine ⟨inferInstance, fun hT2 ↦ ?_,
    IsCompact.isRoughCompact isCompact_singleton _, fun hcl ↦ ?_⟩
  · have hne : (ofReal 2 : SorgenfreyLine) ≠ ofReal 4 := by
      intro heq
      have h24 := congrArg SorgenfreyLine.toReal heq
      rw [toReal_ofReal, toReal_ofReal] at h24
      norm_num at h24
    rcases hT2 hne with ⟨U, V, _, hV, h2U, h4V, hdisj⟩
    have h2in : ofReal 2 ∈ sorgenfreyHalfRoughFamily (ofReal 4) := by
      rw [sorgenfreyHalfRoughFamily_apply, toReal_ofReal]
      exact mem_insert_of_mem _ (mem_singleton_iff.mpr (by norm_num))
    exact Set.disjoint_left.mp hdisj h2U (hV.subset_of_mem h4V h2in)
  · have hmem : ofReal 4 ∈
        sorgenfreyHalfRoughFamily (ofReal 8) ∩ ({ofReal 4} : Set SorgenfreyLine) := by
      refine ⟨?_, mem_singleton _⟩
      rw [sorgenfreyHalfRoughFamily_apply, toReal_ofReal]
      exact mem_insert_of_mem _ (mem_singleton_iff.mpr (by norm_num))
    have h8 : ofReal 8 ∈ ({ofReal 4} : Set SorgenfreyLine) :=
      hcl.mem_of_inter_nonempty ⟨ofReal 4, hmem⟩
    have h84 := congrArg SorgenfreyLine.toReal (mem_singleton_iff.mp h8)
    rw [toReal_ofReal, toReal_ofReal] at h84
    norm_num at h84

/-- Theorem 5.4 (rough closedness): in an `ℱ`-$T_2$ space, every `ℱ`-compact subset is
`ℱ`-closed. -/
theorem IsRoughCompact.isRoughClosed_of_isRoughT2Space {ℱ : RoughFamily X}
    (hT2 : IsRoughT2Space ℱ) {A : Set X} (hA : IsRoughCompact ℱ A) :
    IsRoughClosed ℱ A :=
  isClosed_roughTopology_iff.mp
    (@IsCompact.isClosed X (roughTopology ℱ)
      (isRoughT2Space_iff_t2Space_roughTopology.mp hT2) A
      (isRoughCompact_iff_isCompact_roughTopology.mp hA))

/-- Theorem 5.4 (ordinary closedness): in an `ℱ`-$T_2$ space, every `ℱ`-compact subset is
closed. -/
theorem IsRoughCompact.isClosed_of_isRoughT2Space {ℱ : RoughFamily X}
    (hT2 : IsRoughT2Space ℱ) {A : Set X} (hA : IsRoughCompact ℱ A) :
    IsClosed A :=
  (hA.isRoughClosed_of_isRoughT2Space hT2).isClosed

end Theorem5_4

/-! ### Theorem 5.5: Monotonicity in topology and rough family -/

section Theorem5_5

/-- Theorem 5.5(i) (subset compactness): if `τ ≤ ζ` (so `ζ` is coarser than `τ`), then any
`ℱ`-compact subset in `(X, τ)` is also `ℱ`-compact in `(X, ζ)`. -/
theorem isRoughCompact_mono_topologicalSpace {X : Type*} {τ ζ : TopologicalSpace X}
    (h : τ ≤ ζ) (ℱ : RoughFamily X) {A : Set X} (hA : @IsRoughCompact X τ ℱ A) :
    @IsRoughCompact X ζ ℱ A :=
  @isRoughCompact_of_elim_finite_subcover X ζ ℱ A fun _ U hU hcov ↦
    @IsRoughCompact.elim_finite_subcover X τ ℱ A hA _ U
      (fun i ↦ IsRoughOpen.mono_topologicalSpace h (hU i)) hcov

/-- Theorem 5.5(i) (space compactness): if `τ ≤ ζ` and `(X, τ)` is `ℱ`-compact, then `(X, ζ)`
is `ℱ`-compact. -/
theorem isRoughCompactSpace_mono_topologicalSpace {X : Type*} {τ ζ : TopologicalSpace X}
    (h : τ ≤ ζ) (ℱ : RoughFamily X) (hX : @IsRoughCompactSpace X τ ℱ) :
    @IsRoughCompactSpace X ζ ℱ :=
  isRoughCompact_mono_topologicalSpace h ℱ hX

/-- Theorem 5.5(i) (subset connectedness): if `τ ≤ ζ`, then any `ℱ`-connected subset in
`(X, τ)` is also `ℱ`-connected in `(X, ζ)`. -/
theorem isRoughConnected_mono_topologicalSpace {X : Type*} {τ ζ : TopologicalSpace X}
    (h : τ ≤ ζ) (ℱ : RoughFamily X) {A : Set X} (hA : @IsRoughConnected X τ ℱ A) :
    @IsRoughConnected X ζ ℱ A :=
  ⟨hA.1, fun U V hU hV hsub hneU hneV ↦
    hA.2 U V (IsRoughOpen.mono_topologicalSpace h hU)
      (IsRoughOpen.mono_topologicalSpace h hV) hsub hneU hneV⟩

/-- Theorem 5.5(i) (space connectedness): if `τ ≤ ζ` and `(X, τ)` is `ℱ`-connected, then
`(X, ζ)` is `ℱ`-connected. -/
theorem isRoughConnectedSpace_mono_topologicalSpace {X : Type*} {τ ζ : TopologicalSpace X}
    (h : τ ≤ ζ) (ℱ : RoughFamily X) (hX : @IsRoughConnectedSpace X τ ℱ) :
    @IsRoughConnectedSpace X ζ ℱ := by
  rw [@isRoughConnectedSpace_iff_isRoughConnected_univ X ζ]
  exact isRoughConnected_mono_topologicalSpace h ℱ
    ((@isRoughConnectedSpace_iff_isRoughConnected_univ X τ ℱ).mp hX)

/-- Theorem 5.5(ii) (subset compactness): if `ℱ ≤ ℛ`, then every `ℱ`-compact subset is
`ℛ`-compact. -/
theorem IsRoughCompact.mono_roughFamily {X : Type*} [TopologicalSpace X]
    {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) {A : Set X} (hA : IsRoughCompact ℱ A) :
    IsRoughCompact ℛ A :=
  isRoughCompact_of_elim_finite_subcover fun _ U hU hcov ↦
    hA.elim_finite_subcover U (fun i ↦ (hU i).antitone_roughFamily h) hcov

/-- Theorem 5.5(ii) (space compactness): if `ℱ ≤ ℛ` and `(X, τ)` is `ℱ`-compact, then `(X, τ)`
is `ℛ`-compact. -/
theorem IsRoughCompactSpace.mono_roughFamily {X : Type*} [TopologicalSpace X]
    {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) (hX : IsRoughCompactSpace ℱ) :
    IsRoughCompactSpace ℛ :=
  IsRoughCompact.mono_roughFamily h hX

/-- Theorem 5.5(ii) (subset connectedness): if `ℱ ≤ ℛ`, then every `ℱ`-connected subset is
`ℛ`-connected. -/
theorem IsRoughConnected.mono_roughFamily {X : Type*} [TopologicalSpace X]
    {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) {A : Set X} (hA : IsRoughConnected ℱ A) :
    IsRoughConnected ℛ A :=
  ⟨hA.1, fun U V hU hV hsub hneU hneV ↦
    hA.2 U V (hU.antitone_roughFamily h) (hV.antitone_roughFamily h) hsub hneU hneV⟩

/-- Theorem 5.5(ii) (space connectedness): if `ℱ ≤ ℛ` and `(X, τ)` is `ℱ`-connected, then
`(X, τ)` is `ℛ`-connected. -/
theorem IsRoughConnectedSpace.mono_roughFamily {X : Type*} [TopologicalSpace X]
    {ℱ ℛ : RoughFamily X} (h : ℱ ≤ ℛ) (hX : IsRoughConnectedSpace ℱ) :
    IsRoughConnectedSpace ℛ := by
  rw [isRoughConnectedSpace_iff_isRoughConnected_univ]
  exact (isRoughConnectedSpace_iff_isRoughConnected_univ.mp hX).mono_roughFamily h

end Theorem5_5

end Papers.arxiv_2607_22018
