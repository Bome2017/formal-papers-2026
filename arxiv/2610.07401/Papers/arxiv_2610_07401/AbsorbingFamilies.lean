module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Evgenii Reznichenko, and
   Ol'ga Sipacheva, "$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological
   groups", arXiv:2610.07401, https://arxiv.org/abs/2610.07401 (2026). Original paper copyright
   (c) 2026 Arkady Leiderman, Evgenii Reznichenko, and Ol'ga Sipacheva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.Compactness.Hemicompact
public import Papers.arxiv_2610_07401.KappaFrechetUrysohn

import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Families Absorbing Convergent Sequences, Inductive Limits, and Precompactness

This module formalizes inductive limit topologies of countable closed covers, precompact subsets
and local precompactness in topological groups, and Section 3 of
Leiderman--Reznichenko--Sipacheva on families absorbing convergent sequences in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2610_07401.IsInductiveLimitOf`: countable closed inductive limit topology
  $Z = \varinjlim K_n$.
* `Papers.arxiv_2610_07401.IsPrecompactSet`,
  `Papers.arxiv_2610_07401.IsLocallyPrecompactGroup`: precompact subsets and locally precompact
  topological groups, together with subgroup pullback inheritance.
* `Papers.arxiv_2610_07401.AbsorbsConvergentSequences`: families of subsets absorbing all
  convergent sequences.
* `Papers.arxiv_2610_07401.AbsorbsConvergentSequences.of_le`,
  `Papers.arxiv_2610_07401.AbsorbsConvergentSequences.inter_subtype` (Remark 1): stability
  under finer topologies and passage to subspaces.
* `Papers.arxiv_2610_07401.IsInductiveLimitOf.absorbsConvergentSequences` (Lemma 3.1):
  an increasing closed inductive limit family $\{K_n : n \in \mathbb{N}\}$ absorbs convergent
  sequences.
* `Papers.arxiv_2610_07401.absorbsConvergentSequences_dense_iUnion_interior`,
  `Papers.arxiv_2610_07401.absorbsConvergentSequences_iUnion_interior_eq_univ` (Proposition 3.2):
  nonempty interior density in $\varkappa$-Fréchet--Urysohn spaces and full coverage in strongly
  $\varkappa$-Fréchet--Urysohn spaces.
* `Papers.arxiv_2610_07401.HemicompactSpace.dense_isCompact_nhds`,
  `Papers.arxiv_2610_07401.HemicompactSpace.locallyCompactSpace`,
  `Papers.arxiv_2610_07401.HemicompactSpace.locallyCompactSpace_of_homogeneous`
  (Corollaries 3.3 and 3.4): local compactness criteria for hemicompact spaces.
* `Papers.arxiv_2610_07401.KappaFrechetUrysohnSpace.exists_mem_nhds_one_of_absorbs`
  (Proposition 3.5): in a $\varkappa$-Fréchet--Urysohn topological group, some member of an
  increasing closed absorbing sequence is an identity neighborhood.
* `Papers.arxiv_2610_07401.IsLocallyPrecompactGroup.of_subgroup_absorbs` (Proposition 3.6):
  any $\varkappa$-Fréchet--Urysohn subgroup of a topological group covered by a countable closed
  precompact absorbing family is locally precompact.

## Source correspondence

* `GR-ArX.tex` (`arXiv:2610.07401`):
  - Section 1 (inductive limit topology and precompact subsets): `IsInductiveLimitOf`,
    `IsPrecompactSet`, `IsLocallyPrecompactGroup`.
  - Section 3:
    * Definition (lines 282–285): `AbsorbsConvergentSequences`.
    * Remark 1 (`\label{rem:finer}`, lines 287–293):
      `AbsorbsConvergentSequences.of_le`, `AbsorbsConvergentSequences.inter_subtype`.
    * Lemma 3.1 (`\label{lemma:ind-limit}`, lines 295–309):
      `IsInductiveLimitOf.absorbsConvergentSequences`.
    * Proposition 3.2 (`\label{p3}`, lines 311–347):
      `absorbsConvergentSequences_dense_iUnion_interior`,
      `absorbsConvergentSequences_iUnion_interior_eq_univ`.
    * Corollary 3.3 (`\label{c1}`, lines 352–367):
      `HemicompactSpace.dense_isCompact_nhds`, `HemicompactSpace.locallyCompactSpace`.
    * Corollary 3.4 (`\label{c2}`, lines 369–377):
      `IsHomogeneousSpace`, `HemicompactSpace.locallyCompactSpace_of_homogeneous`.
    * Proposition 3.5 (`\label{prop:kfu-group-as}`, lines 382–393):
      `KappaFrechetUrysohnSpace.exists_mem_nhds_one_of_absorbs`.
    * Proposition 3.6 (`\label{prop:kfu-group-loc-precomp}`, lines 396–409):
      `IsLocallyPrecompactGroup.of_subgroup_absorbs`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2610_07401

/-! ### Countable Closed Inductive Limit Topologies -/

section InductiveLimit

/-- A topological space `Z` is the **inductive limit** of a countable family `K : ℕ → Set Z` of
closed subspaces if each `K n` is closed, `⋃ n, K n = Set.univ`, and a subset `U ⊆ Z` is open in
`Z` if and only if `U ∩ K n` is open in `K n` for every `n : ℕ`. -/
def IsInductiveLimitOf {Z : Type*} [TopologicalSpace Z] (K : ℕ → Set Z) : Prop :=
  (∀ n : ℕ, IsClosed (K n)) ∧
  (⋃ n : ℕ, K n) = Set.univ ∧
  ∀ U : Set Z, IsOpen U ↔ ∀ n : ℕ, IsOpen ((Subtype.val : K n → Z) ⁻¹' U)

/-- Closed-set characterization of `IsInductiveLimitOf`: a subset `A ⊆ Z` is closed if and only
if its trace on each `K n` is closed in `K n`. -/
theorem IsInductiveLimitOf.isClosed_iff {Z : Type*} [TopologicalSpace Z] {K : ℕ → Set Z}
    (hK : IsInductiveLimitOf K) (A : Set Z) :
    IsClosed A ↔ ∀ n : ℕ, IsClosed ((Subtype.val : K n → Z) ⁻¹' A) := by
  simp only [← isOpen_compl_iff]
  exact hK.2.2 Aᶜ

end InductiveLimit

/-! ### Precompact Subsets and Locally Precompact Topological Groups -/

section Precompactness

/-- A subset `S` of a topological group `G` is **precompact** if for every neighborhood `U` of `1`,
finitely many left translates of `U` cover `S`. -/
def IsPrecompactSet {G : Type*} [Group G] [TopologicalSpace G] (S : Set G) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, S ⊆ ⋃ g ∈ F, g • U

/-- A subset `S` of a topological group `G` is precompact if and only if `S` is totally bounded in
`IsTopologicalGroup.leftUniformSpace G`. -/
theorem isPrecompactSet_iff_totallyBounded_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (S : Set G) :
    IsPrecompactSet S ↔ @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) S := by
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hbas : (𝓤 G).HasBasis (fun U : Set G ↦ U ∈ 𝓝 1)
      (fun U ↦ {p : G × G | p.1⁻¹ * p.2 ∈ U}) :=
    (𝓝 (1 : G)).basis_sets.comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  rw [IsPrecompactSet, hbas.totallyBounded_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨F, hF⟩ := h U⁻¹ (inv_mem_nhds_one G hU)
    refine ⟨(F : Set G), F.finite_toSet, fun x hxS ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hF hxS) with ⟨g, hgF, hxgU⟩
    rcases Set.mem_smul_set.mp hxgU with ⟨u, huU, rfl⟩
    refine Set.mem_biUnion hgF ?_
    change (g * u)⁻¹ * g ∈ U
    simpa [mul_assoc] using Set.mem_inv.mp huU
  · obtain ⟨t, ht, hcov⟩ := h U⁻¹ (inv_mem_nhds_one G hU)
    refine ⟨ht.toFinset, fun x hxS ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov hxS) with ⟨g, hgt, hgx⟩
    have hgxU : x⁻¹ * g ∈ U⁻¹ := hgx
    exact Set.mem_biUnion (ht.mem_toFinset.mpr hgt)
      (Set.mem_smul_set.mpr ⟨g⁻¹ * x,
        by simpa [mul_inv_rev] using Set.mem_inv.mp hgxU, mul_inv_cancel_left g x⟩)

/-- `Set.univ` is a precompact subset of `G` if and only if `G` is a precompact topological
group. -/
theorem isPrecompactSet_univ_iff (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsPrecompactSet (Set.univ : Set G) ↔ TopologicalGroup.IsPrecompact G := by
  rw [isPrecompactSet_iff_totallyBounded_left,
    TopologicalGroup.isPrecompact_iff_totallyBounded_left]

/-- Every subset of a precompact set is precompact. -/
theorem IsPrecompactSet.subset {G : Type*} [Group G] [TopologicalSpace G]
    {S T : Set G} (hT : IsPrecompactSet T) (hST : S ⊆ T) :
    IsPrecompactSet S :=
  fun U hU ↦ let ⟨F, hF⟩ := hT U hU; ⟨F, hST.trans hF⟩

/-- The union of two precompact subsets of a topological group is precompact. -/
theorem IsPrecompactSet.union {G : Type*} [Group G] [TopologicalSpace G]
    {S T : Set G} (hS : IsPrecompactSet S) (hT : IsPrecompactSet T) :
    IsPrecompactSet (S ∪ T) := by
  intro U hU
  obtain ⟨F₁, hF₁⟩ := hS U hU
  obtain ⟨F₂, hF₂⟩ := hT U hU
  classical
  refine ⟨F₁ ∪ F₂, Set.union_subset ?_ ?_⟩
  · exact hF₁.trans (Set.biUnion_mono (fun _ hg ↦ Finset.mem_union_left _ hg) fun _ _ ↦ Subset.rfl)
  · exact hF₂.trans (Set.biUnion_mono (fun _ hg ↦ Finset.mem_union_right _ hg) fun _ _ ↦ Subset.rfl)

/-- Every compact subset of a topological group is precompact. -/
theorem IsPrecompactSet.of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Set G} (hK : IsCompact K) :
    IsPrecompactSet K := by
  rw [isPrecompactSet_iff_totallyBounded_left]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  exact hK.totallyBounded

/-- If `S ⊆ G` is precompact in `G` and `H` is a subgroup of `G`, then `S ∩ H` (viewed as a
subset of `H`) is precompact in `H`. -/
theorem IsPrecompactSet.preimage_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S : Set G} (hS : IsPrecompactSet S) (H : Subgroup G) :
    IsPrecompactSet ((Subtype.val : H → G) ⁻¹' S) := by
  rw [isPrecompactSet_iff_totallyBounded_left] at hS ⊢
  let _ : UniformSpace H := IsTopologicalGroup.leftUniformSpace H
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hind : IsUniformInducing (Subtype.val : H → G) :=
    IsTopologicalGroup.isUniformInducing_left_of_isInducing (f := H.subtype) IsInducing.subtypeVal
  rw [← totallyBounded_image_iff hind]
  exact hS.subset (Set.image_preimage_subset Subtype.val S)

/-- A topological group `G` is **locally precompact** if it admits a precompact neighborhood of the
identity element `1`. -/
class IsLocallyPrecompactGroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  /-- Existence of a precompact neighborhood of `1`. -/
  exists_mem_nhds_one_isPrecompactSet : ∃ U ∈ 𝓝 (1 : G), IsPrecompactSet U

/-- Every weakly locally compact topological group is locally precompact. -/
instance (priority := 100) IsLocallyPrecompactGroup.of_weaklyLocallyCompactSpace
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [WeaklyLocallyCompactSpace G] :
    IsLocallyPrecompactGroup G where
  exists_mem_nhds_one_isPrecompactSet := by
    obtain ⟨K, hK_comp, hK_nhds⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
    exact ⟨K, hK_nhds, IsPrecompactSet.of_isCompact hK_comp⟩

end Precompactness

/-! ### Families Absorbing Convergent Sequences -/

section AbsorbingFamilies

/-- A family `ℱ` of subsets of a topological space `X` **absorbs convergent sequences** if every
convergent sequence in `X` has its entire range contained in some member `F ∈ ℱ`. -/
def AbsorbsConvergentSequences {X : Type*} [TopologicalSpace X] (ℱ : Set (Set X)) : Prop :=
  ∀ (x : ℕ → X) (a : X), Tendsto x atTop (𝓝 a) → ∃ F ∈ ℱ, Set.range x ⊆ F

/-- Every family absorbing convergent sequences covers the entire space `X`. -/
theorem AbsorbsConvergentSequences.sUnion_eq_univ {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : AbsorbsConvergentSequences ℱ) :
    ⋃₀ ℱ = Set.univ := by
  ext a
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  obtain ⟨F, hF, hsub⟩ := hℱ (fun _ ↦ a) a tendsto_const_nhds
  exact ⟨F, hF, hsub ⟨0, rfl⟩⟩

/-- **Remark 1 (part 1)**: if a family `ℱ` absorbs convergent sequences in `(X, τ)` and `τ'` is a
finer topology (`τ' ≤ τ`), then `ℱ` also absorbs convergent sequences in `(X, τ')`. -/
theorem AbsorbsConvergentSequences.of_le {X : Type*} {τ τ' : TopologicalSpace X}
    (hle : τ' ≤ τ) {ℱ : Set (Set X)} (hℱ : @AbsorbsConvergentSequences X τ ℱ) :
    @AbsorbsConvergentSequences X τ' ℱ := by
  intro x a hconv
  exact hℱ x a (hconv.mono_right (nhds_mono hle))

/-- **Remark 1 (part 2)**: if `ℱ` absorbs convergent sequences in `X` and `Y` is a subspace of
`X`, then `{F ∩ Y : F ∈ ℱ}` (expressed as preimages in `Y`) absorbs convergent sequences in
`Y`. -/
theorem AbsorbsConvergentSequences.inter_subtype {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : AbsorbsConvergentSequences ℱ) (Y : Set X) :
    AbsorbsConvergentSequences {S : Set Y | ∃ F ∈ ℱ, S = (Subtype.val : Y → X) ⁻¹' F} := by
  intro y a hconv
  have hconvX : Tendsto (fun n ↦ (y n : X)) atTop (𝓝 (a : X)) :=
    (continuous_subtype_val.tendsto a).comp hconv
  obtain ⟨F, hF, hsub⟩ := hℱ (fun n ↦ (y n : X)) a hconvX
  refine ⟨(Subtype.val : Y → X) ⁻¹' F, ⟨F, hF, rfl⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hsub ⟨n, rfl⟩

/-- **Lemma 3.1**: if a $T_1$ space `Z` is the inductive limit of an increasing sequence
`(K n)_{n ∈ ℕ}` of closed subspaces, then `{K n : n ∈ ℕ}` absorbs convergent sequences in `Z`. -/
theorem IsInductiveLimitOf.absorbsConvergentSequences {Z : Type*} [TopologicalSpace Z]
    [T1Space Z] {K : ℕ → Set Z} (hmono : Monotone K) (hK : IsInductiveLimitOf K) :
    AbsorbsConvergentSequences (Set.range K) := by
  classical
  intro x a hconv
  by_contra hnot
  push Not at hnot
  have hex_gt : ∀ j p : ℕ, ∃ k > p, x k ∉ K j := by
    intro j p
    by_contra hle
    push Not at hle
    let Ffin : Set Z := (fun i : Fin (p + 1) ↦ x i.val) '' Set.univ
    have hFfin_finite : Ffin.Finite := Set.finite_univ.image _
    have hcov_fin : ∀ z ∈ Ffin, ∃ n : ℕ, z ∈ K n := by
      intro z _
      have hz : z ∈ ⋃ n : ℕ, K n := hK.2.1.symm ▸ Set.mem_univ z
      exact Set.mem_iUnion.mp hz
    choose idx hidx using hcov_fin
    let M : ℕ := max j (Finset.sup hFfin_finite.toFinset fun z ↦
      if hz : z ∈ Ffin then idx z hz else 0)
    have hrange_sub : Set.range x ⊆ K M := by
      rintro _ ⟨k, rfl⟩
      by_cases hkp : k ≤ p
      · have hxk : x k ∈ Ffin := ⟨⟨k, Nat.lt_succ_of_le hkp⟩, Set.mem_univ _, rfl⟩
        have hle_sup : idx (x k) hxk ≤ M := by
          refine le_trans ?_ (le_max_right _ _)
          have hmem_fs : x k ∈ hFfin_finite.toFinset := hFfin_finite.mem_toFinset.mpr hxk
          have hle1 := Finset.le_sup (f := fun z ↦ if hz : z ∈ Ffin then idx z hz else 0) hmem_fs
          simpa [hxk] using hle1
        exact hmono hle_sup (hidx (x k) hxk)
      · exact hmono (le_max_left _ _) (hle k (Nat.lt_of_not_ge hkp))
    exact hnot (K M) ⟨M, rfl⟩ hrange_sub
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_gt 0 0))
    (fun j prev ↦ Classical.choose (hex_gt (j + 1) prev))
  have hstep_gt : ∀ j : ℕ, step j < step (j + 1) :=
    fun j ↦ (Classical.choose_spec (hex_gt (j + 1) (step j))).1
  have hstep_notMem : ∀ j : ℕ, x (step j) ∉ K j := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hex_gt 0 0)).2
    | succ j => exact (Classical.choose_spec (hex_gt (j + 1) (step j))).2
  have hstep_strictMono : StrictMono step := strictMono_nat_of_lt_succ hstep_gt
  obtain ⟨m, ham⟩ : ∃ m : ℕ, a ∈ K m :=
    Set.mem_iUnion.mp (hK.2.1.symm ▸ Set.mem_univ a)
  let A : Set Z := {z : Z | ∃ j ≥ m, x (step j) = z}
  have ha_notMem : a ∉ A := by
    rintro ⟨j, hjm, hj_eq⟩
    exact hstep_notMem j (hj_eq.symm ▸ hmono hjm ham)
  have ha_mem_closure : a ∈ closure A := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hev : ∀ᶠ j in atTop, x (step j) ∈ U :=
      (hconv.comp hstep_strictMono.tendsto_atTop).eventually hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let j₀ : ℕ := max m N
    exact ⟨x (step j₀), hN j₀ (le_max_right m N), ⟨j₀, le_max_left m N, rfl⟩⟩
  have hA_closed : IsClosed A := by
    rw [hK.isClosed_iff A]
    intro n
    let B_fin : Set (K n) :=
      (Subtype.val : K n → Z) ⁻¹' ((fun i : Fin (max m n) ↦ x (step i.val)) '' Set.univ)
    have hB_finite : B_fin.Finite :=
      (Set.finite_univ.image _).preimage Subtype.val_injective.injOn
    have hsub : (Subtype.val : K n → Z) ⁻¹' A ⊆ B_fin := by
      rintro ⟨z, hzn⟩ ⟨j, _, rfl⟩
      have hj_lt : j < max m n := by
        by_contra hge
        have hnj : n ≤ j := le_trans (le_max_right m n) (Nat.le_of_not_gt hge)
        exact hstep_notMem j (hmono hnj hzn)
      exact ⟨⟨j, hj_lt⟩, Set.mem_univ _, rfl⟩
    exact (hB_finite.subset hsub).isClosed
  exact ha_notMem (hA_closed.closure_subset_iff.mpr Subset.rfl ha_mem_closure)

/-- **Proposition 3.2 (i)**: if `ℱ = {F n : n ∈ ℕ}` is an increasing sequence of closed subsets of
a Hausdorff $\varkappa$-Fréchet--Urysohn space `X` absorbing convergent sequences, then
`⋃ n, interior (F n)` is dense in `X`. -/
theorem absorbsConvergentSequences_dense_iUnion_interior {X : Type*} [TopologicalSpace X]
    [T2Space X] [KappaFrechetUrysohnSpace X] {F : ℕ → Set X}
    (hclosed : ∀ n : ℕ, IsClosed (F n)) (hmono : Monotone F)
    (habs : AbsorbsConvergentSequences (Set.range F)) :
    Dense (⋃ n : ℕ, interior (F n)) := by
  by_contra hnot_dense
  let Y : Set X := (closure (⋃ n : ℕ, interior (F n)))ᶜ
  have hY_open : IsOpen Y := isClosed_closure.isOpen_compl
  have hY_nonempty : Y.Nonempty := by
    rw [Set.nonempty_compl]
    intro hcl
    exact hnot_dense fun x ↦ hcl.symm ▸ Set.mem_univ x
  obtain ⟨y, hyY⟩ := hY_nonempty
  have hy_not_isolated : y ∈ closure (Y \ {y}) := by
    rw [mem_closure_iff_nhds]
    intro W hW
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hWy : W ∩ Y ⊆ {y} := by
      intro z ⟨hzW, hzY⟩
      by_contra hzy
      have hmem : z ∈ W ∩ (Y \ {y}) := ⟨hzW, hzY, hzy⟩
      rw [hdisj] at hmem
      exact hmem
    obtain ⟨W₀, hW₀W, hW₀open, hyW₀⟩ := mem_nhds_iff.mp hW
    have hopen_sing : IsOpen ({y} : Set X) := by
      have heq₀ : W₀ ∩ Y = {y} := Set.Subset.antisymm
        ((Set.inter_subset_inter_left Y hW₀W).trans hWy)
        (Set.singleton_subset_iff.mpr ⟨hyW₀, hyY⟩)
      rw [← heq₀]
      exact hW₀open.inter hY_open
    obtain ⟨n, hyn⟩ : ∃ n : ℕ, y ∈ F n := by
      have hy_cov : y ∈ ⋃₀ Set.range F := habs.sUnion_eq_univ.symm ▸ Set.mem_univ y
      rcases Set.mem_sUnion.mp hy_cov with ⟨_, ⟨n, rfl⟩, hyn⟩
      exact ⟨n, hyn⟩
    have hy_int : y ∈ interior (F n) :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hopen_sing.mem_nhds rfl) (Set.singleton_subset_iff.mpr hyn))
    exact hyY (subset_closure (Set.mem_iUnion.mpr ⟨n, hy_int⟩))
  have hYdiff_open : IsOpen (Y \ {y}) := hY_open.sdiff isClosed_singleton
  obtain ⟨z, hz_mem, hz_conv⟩ :=
    KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt y (Y \ {y}) hYdiff_open hy_not_isolated
  have hU_ex : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ z n ∈ U ∧ U ⊆ Y ∧ y ∉ closure U := by
    intro n
    have hzne : z n ≠ y := (hz_mem n).2
    obtain ⟨U₁, U₂, hU₁, hU₂, hznU₁, hyU₂, hdisj⟩ := t2_separation hzne
    refine ⟨U₁ ∩ Y, hU₁.inter hY_open, ⟨hznU₁, (hz_mem n).1⟩, Set.inter_subset_right, ?_⟩
    intro hy_cl
    have hsub_compl : U₁ ∩ Y ⊆ U₂ᶜ := fun w hw ↦
      Set.disjoint_left.mp hdisj hw.1
    exact (hU₂.isClosed_compl.closure_subset_iff.mpr hsub_compl hy_cl) hyU₂
  choose U hU_open hznU hUY hy_not_clU using hU_ex
  let V : ℕ → Set X := fun n ↦ U n \ F n
  let V_union : Set X := ⋃ n : ℕ, V n
  have hV_open : IsOpen V_union :=
    isOpen_iUnion fun n ↦ (hU_open n).sdiff (hclosed n)
  have hy_clV : y ∈ closure V_union := by
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨W₀, hW₀W, hW₀open, hyW₀⟩ := mem_nhds_iff.mp hW
    obtain ⟨n, hznW₀⟩ := eventually_atTop.mp (hz_conv.eventually (hW₀open.mem_nhds hyW₀))
    have hznW₀_self : z n ∈ W₀ := hznW₀ n le_rfl
    have hzn_clVn : z n ∈ closure (V n) := by
      rw [mem_closure_iff_nhds]
      intro G hG
      have hGU : G ∩ U n ∈ 𝓝 (z n) := inter_mem hG ((hU_open n).mem_nhds (hznU n))
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub_Fn : G ∩ U n ⊆ F n := by
        intro w ⟨hwG, hwU⟩
        by_contra hwFn
        have hmem : w ∈ G ∩ V n := ⟨hwG, hwU, hwFn⟩
        rw [hemp] at hmem
        exact hmem
      have hzn_int : z n ∈ interior (F n) :=
        mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hGU hsub_Fn)
      exact (hUY n (hznU n)) (subset_closure (Set.mem_iUnion.mpr ⟨n, hzn_int⟩))
    obtain ⟨w, hwW₀, hwVn⟩ :=
      mem_closure_iff_nhds.mp hzn_clVn W₀ (hW₀open.mem_nhds hznW₀_self)
    exact ⟨w, hW₀W hwW₀, Set.mem_iUnion.mpr ⟨n, hwVn⟩⟩
  obtain ⟨x, hxV, hx_conv⟩ :=
    KappaFrechetUrysohnSpace.kappaFrechetUrysohnAt y V_union hV_open hy_clV
  obtain ⟨_, ⟨m, rfl⟩, hx_sub_Fm⟩ := habs x y hx_conv
  let B_union : Set X := ⋃ j ∈ Finset.range (m + 1), U j
  have hy_not_clB : y ∉ closure B_union := by
    have hcl_eq : closure B_union = ⋃ j ∈ Finset.range (m + 1), closure (U j) :=
      Finset.closure_biUnion (Finset.range (m + 1)) U
    rw [hcl_eq, Set.mem_iUnion₂]
    rintro ⟨j, _, hyj⟩
    exact hy_not_clU j hyj
  have hcompl_nhds : (closure B_union)ᶜ ∈ 𝓝 y :=
    isClosed_closure.isOpen_compl.mem_nhds hy_not_clB
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hx_conv.eventually hcompl_nhds)
  have hxK_notB : x K ∉ B_union := fun hmem ↦ hK K le_rfl (subset_closure hmem)
  obtain ⟨j, hxjVj⟩ := Set.mem_iUnion.mp (hxV K)
  have hjm : m < j := by
    by_contra hle
    exact hxK_notB (Set.mem_iUnion₂.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.not_lt.mp hle)), hxjVj.1⟩)
  exact hxjVj.2 (hmono (Nat.le_of_lt hjm) (hx_sub_Fm ⟨K, rfl⟩))

/-- **Proposition 3.2 (ii)**: if `ℱ = {F n : n ∈ ℕ}` is an increasing sequence of closed subsets of
a strongly $\varkappa$-Fréchet--Urysohn space `X` absorbing convergent sequences, then
`⋃ n, interior (F n) = Set.univ`. -/
theorem absorbsConvergentSequences_iUnion_interior_eq_univ {X : Type*} [TopologicalSpace X]
    [StronglyKappaFrechetUrysohnSpace X] {F : ℕ → Set X}
    (hclosed : ∀ n : ℕ, IsClosed (F n)) (hmono : Monotone F)
    (habs : AbsorbsConvergentSequences (Set.range F)) :
    (⋃ n : ℕ, interior (F n)) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_contra hnot
  push Not at hnot
  let V : ℕ → Set X := fun n ↦ (F n)ᶜ
  have hV_open : ∀ n : ℕ, IsOpen (V n) := fun n ↦ (hclosed n).isOpen_compl
  have hV_anti : Antitone V := fun _ _ hmn ↦ Set.compl_subset_compl.mpr (hmono hmn)
  have hy_clV : ∀ n : ℕ, y ∈ closure (V n) := by
    intro n
    rw [closure_compl, Set.mem_compl_iff]
    exact hnot n
  obtain ⟨x, hxV, hx_conv⟩ :=
    StronglyKappaFrechetUrysohnSpace.stronglyKappaFrechetUrysohnAt y V hV_anti hV_open hy_clV
  obtain ⟨_, ⟨m, rfl⟩, hx_sub⟩ := habs x y hx_conv
  exact hxV m (hx_sub ⟨m, rfl⟩)

/-- **Corollary 3.3 (i)**: every Hausdorff hemicompact $\varkappa$-Fréchet--Urysohn space has a
dense set of points admitting compact neighborhoods. -/
theorem HemicompactSpace.dense_isCompact_nhds {X : Type*} [TopologicalSpace X] [T2Space X]
    [HemicompactSpace X] [KappaFrechetUrysohnSpace X] :
    Dense {x : X | ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x} := by
  obtain ⟨K, hK_mono, hK_comp, hK_exhaust⟩ :=
    hemicompactSpace_iff_exists_monotone.mp ‹HemicompactSpace X›
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦ (hK_comp n).isClosed
  have habs : AbsorbsConvergentSequences (Set.range K) := by
    intro x a hconv
    obtain ⟨n, hn⟩ := hK_exhaust _ hconv.isCompact_insert_range
    refine ⟨K n, ⟨n, rfl⟩, ?_⟩
    exact (Set.subset_insert a (Set.range x)).trans hn
  have hdense := absorbsConvergentSequences_dense_iUnion_interior hK_closed hK_mono habs
  refine hdense.mono ?_
  rintro x hx
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
  exact ⟨K n, hK_comp n, Filter.mem_of_superset (isOpen_interior.mem_nhds hxn) interior_subset⟩

/-- **Corollary 3.3 (ii)**: every Hausdorff hemicompact strongly $\varkappa$-Fréchet--Urysohn
space is locally compact. -/
theorem HemicompactSpace.locallyCompactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [HemicompactSpace X] [StronglyKappaFrechetUrysohnSpace X] :
    LocallyCompactSpace X := by
  have hweak : WeaklyLocallyCompactSpace X := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨K, hK_mono, hK_comp, hK_exhaust⟩ :=
      hemicompactSpace_iff_exists_monotone.mp ‹HemicompactSpace X›
    have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦ (hK_comp n).isClosed
    have habs : AbsorbsConvergentSequences (Set.range K) := by
      intro seq a hconv
      obtain ⟨n, hn⟩ := hK_exhaust _ hconv.isCompact_insert_range
      exact ⟨K n, ⟨n, rfl⟩, (Set.subset_insert a (Set.range seq)).trans hn⟩
    have huniv := absorbsConvergentSequences_iUnion_interior_eq_univ hK_closed hK_mono habs
    have hx : x ∈ ⋃ n : ℕ, interior (K n) := huniv.symm ▸ Set.mem_univ x
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    exact ⟨K n, hK_comp n, Filter.mem_of_superset (isOpen_interior.mem_nhds hxn) interior_subset⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- A topological space `X` is **homogeneous** if its homeomorphism group acts transitively on
`X`. -/
class IsHomogeneousSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Transitivity of self-homeomorphisms on `X`. -/
  exists_homeomorph_apply_eq : ∀ x y : X, ∃ e : X ≃ₜ X, e x = y

/-- Every topological group is a homogeneous topological space via left multiplication. -/
instance instIsHomogeneousSpaceOfIsTopologicalGroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsHomogeneousSpace G where
  exists_homeomorph_apply_eq x y := ⟨Homeomorph.mulLeft (y * x⁻¹), by simp⟩

/-- **Corollary 3.4**: every Hausdorff hemicompact homogeneous $\varkappa$-Fréchet--Urysohn
space is locally compact. -/
theorem HemicompactSpace.locallyCompactSpace_of_homogeneous {X : Type*} [TopologicalSpace X]
    [T2Space X] [HemicompactSpace X] [IsHomogeneousSpace X] [KappaFrechetUrysohnSpace X] :
    LocallyCompactSpace X := by
  have hweak : WeaklyLocallyCompactSpace X := by
    refine ⟨fun x ↦ ?_⟩
    have hdense := HemicompactSpace.dense_isCompact_nhds (X := X)
    have hne : {y : X | ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 y}.Nonempty :=
      hdense.nonempty_iff.mpr ⟨x⟩
    obtain ⟨y, K, hK_comp, hK_nhds⟩ := hne
    obtain ⟨e, hey⟩ := IsHomogeneousSpace.exists_homeomorph_apply_eq y x
    refine ⟨e '' K, hK_comp.image e.continuous, ?_⟩
    have hmap : e '' K ∈ 𝓝 (e y) := (e.isOpenMap.image_mem_nhds hK_nhds)
    rwa [hey] at hmap
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

/-- **Proposition 3.5**: if `{F n : n ∈ ℕ}` is an increasing sequence of closed subsets of a
$\varkappa$-Fréchet--Urysohn topological group `G` absorbing convergent sequences, then `F n` is
a neighborhood of the identity element `1` for some `n : ℕ`. -/
theorem KappaFrechetUrysohnSpace.exists_mem_nhds_one_of_absorbs {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [KappaFrechetUrysohnSpace G]
    {F : ℕ → Set G} (hclosed : ∀ n : ℕ, IsClosed (F n)) (hmono : Monotone F)
    (habs : AbsorbsConvergentSequences (Set.range F)) :
    ∃ n : ℕ, F n ∈ 𝓝 (1 : G) := by
  have _ : StronglyKappaFrechetUrysohnSpace G :=
    stronglyKappaFrechetUrysohnSpace_of_isTopologicalGroup G
  have huniv := absorbsConvergentSequences_iUnion_interior_eq_univ hclosed hmono habs
  have h1 : (1 : G) ∈ ⋃ n : ℕ, interior (F n) := huniv.symm ▸ Set.mem_univ (1 : G)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h1
  exact ⟨n, mem_interior_iff_mem_nhds.mp hn⟩

/-- **Proposition 3.6**: if a family `{F n : n ∈ ℕ}` of closed precompact subsets of a
topological group `G` absorbs convergent sequences in `G`, then any $\varkappa$-Fréchet--Urysohn
subgroup `H` of `G` is locally precompact. -/
theorem IsLocallyPrecompactGroup.of_subgroup_absorbs {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {F : ℕ → Set G}
    (hclosed : ∀ n : ℕ, IsClosed (F n)) (hprecomp : ∀ n : ℕ, IsPrecompactSet (F n))
    (habs : AbsorbsConvergentSequences (Set.range F))
    (H : Subgroup G) [KappaFrechetUrysohnSpace H] :
    IsLocallyPrecompactGroup H where
  exists_mem_nhds_one_isPrecompactSet := by
    let P_G : ℕ → Set G := fun n ↦ ⋃ j ∈ Finset.range (n + 1), F j
    have hPG_closed : ∀ n : ℕ, IsClosed (P_G n) := fun n ↦
      (Finset.finite_toSet (Finset.range (n + 1))).isClosed_biUnion fun j _ ↦ hclosed j
    have hPG_precomp : ∀ n : ℕ, IsPrecompactSet (P_G n) := by
      intro n
      induction n with
      | zero =>
        have h0 : P_G 0 = F 0 := by simp [P_G]
        rw [h0]
        exact hprecomp 0
      | succ n ih =>
        have hsucc : P_G (n + 1) = P_G n ∪ F (n + 1) := by
          ext x
          simp only [P_G, Finset.range_add_one, Finset.mem_insert, Set.mem_iUnion,
            Set.mem_union, exists_prop]
          constructor
          · rintro ⟨j, rfl | hj, hxj⟩
            · exact Or.inr hxj
            · exact Or.inl ⟨j, hj, hxj⟩
          · rintro (⟨j, hj, hxj⟩ | hxn)
            · exact ⟨j, Or.inr hj, hxj⟩
            · exact ⟨n + 1, Or.inl rfl, hxn⟩
        rw [hsucc]
        exact ih.union (hprecomp (n + 1))
    let P : ℕ → Set H := fun n ↦ (Subtype.val : H → G) ⁻¹' P_G n
    have hP_closed : ∀ n : ℕ, IsClosed (P n) := fun n ↦
      (hPG_closed n).preimage continuous_subtype_val
    have hP_mono : Monotone P := by
      intro m n hmn x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
      exact Set.mem_iUnion₂.mpr
        ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj)
          (Nat.add_le_add_right hmn 1)), hxj⟩
    have hP_abs : AbsorbsConvergentSequences (Set.range P) := by
      have habs_sub := habs.inter_subtype (H : Set G)
      intro seq a hconv
      obtain ⟨_, ⟨F₀, ⟨n, rfl⟩, rfl⟩, hsub⟩ := habs_sub seq a hconv
      refine ⟨P n, ⟨n, rfl⟩, ?_⟩
      intro z hz
      have hzn : (z : G) ∈ F n := hsub hz
      exact Set.mem_iUnion₂.mpr ⟨n, Finset.self_mem_range_succ n, hzn⟩
    obtain ⟨n, hn_nhds⟩ :=
      KappaFrechetUrysohnSpace.exists_mem_nhds_one_of_absorbs hP_closed hP_mono hP_abs
    exact ⟨P n, hn_nhds, (hPG_precomp n).preimage_subgroup H⟩

end AbsorbingFamilies

end Papers.arxiv_2610_07401
