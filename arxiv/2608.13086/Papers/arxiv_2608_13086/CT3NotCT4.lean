module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.SumPermanence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Papers.arxiv_2608_13086.Basic
import Papers.arxiv_2608_13086.CT4CompactCP
import PaperLib.Topology.Compactness.Metacompact
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Non-Compact $CT_3$-Spaces and Metric Criteria ($CT_3 \not\Rightarrow CT_4$)

This module formalizes the first half of Section 4 of Yang and Wu ("Axioms of Continuous
Separation", §4a, L584–732) together with the converse of Theorem `sum` for $i = 4$ (L321–323):

- Every $CT_4$-space is countably compact (`non-T4`, `ct4Space_to_countablyCompactSpace`), and
  every $CT_4$ metric space is compact (`nocomact-no-CT_4`, `compactSpace_of_metric_ct4Space`).
- Discrete spaces are always $CT_3$, and are $CT_4$ iff finite (`discrete-space`,
  `discrete_ct3Space`, `discrete_ct4Space_iff`), completing Theorem `sum` for $i = 4$
  (`ct4Space_sigma_iff`).
- Point-to-set distance on $X \times \mathrm{Cld}(X)$ is continuous
  (`continty-map1`, `continuous_infDist_vietoris`).
- Metric spaces satisfying the spherical regularity conditions (i)–(iv) (`IsSphericalRegularMetric`)
  admit continuous outer and inner closed-ball maps (`continty-map2`, `continuous_closedGeBall`,
  `continuous_closedLeBall`) and are therefore $CT_3$ (`gener-T3`,
  `ct3Space_of_sphericalRegularMetric`).
- Every Euclidean space $\mathbb{R}^n$ is $CT_3$, and for $n \ge 1$ is not $CT_4$
  (`Euclidean-space`, `ct3Space_euclideanSpace`, `not_ct4Space_euclideanSpace`).

## Main declarations

- `Papers.arxiv_2608_13086.ct4Space_to_countablyCompactSpace`,
  `Papers.arxiv_2608_13086.compactSpace_of_metric_ct4Space`: Theorems `non-T4` and
  `nocomact-no-CT_4`.
- `Papers.arxiv_2608_13086.discrete_ct3Space`, `discrete_ct4Space_iff`, `ct4Space_sigma_iff`:
  Example `discrete-space` and the $i = 4$ topological sum characterization (`sum`).
- `Papers.arxiv_2608_13086.continuous_infDist_vietoris`: Lemma `continty-map1`.
- `Papers.arxiv_2608_13086.IsSphericalRegularMetric`, `closedGeBall`, `closedLeBall`,
  `continuous_closedGeBall`, `continuous_closedLeBall`, `ct3Space_of_sphericalRegularMetric`:
  Lemma `continty-map2` and Theorem `gener-T3`.
- `Papers.arxiv_2608_13086.isSphericalRegularMetric_euclideanSpace`,
  `ct3Space_euclideanSpace`, `not_ct4Space_euclideanSpace`: Example `Euclidean-space`.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Theorem `sum` ($i = 4$ converse, L285–323): `ct4Space_sigma_iff`.
  - Theorem `non-T4` (L588–607): `ct4Space_to_countablyCompactSpace`.
  - Corollary `nocomact-no-CT_4` (L611–612): `compactSpace_of_metric_ct4Space`.
  - Example `discrete-space` (L616–618): `discrete_ct3Space`, `discrete_ct4Space_iff`.
  - Lemma `continty-map1` (L636–654): `continuous_infDist_vietoris`.
  - Theorem `gener-T3` and Lemma `continty-map2` (L656–722): `IsSphericalRegularMetric`,
    `closedGeBall`, `closedLeBall`, `continuous_closedGeBall`, `continuous_closedLeBall`,
    `ct3Space_of_sphericalRegularMetric`.
  - Example `Euclidean-space` (L724–729): `isSphericalRegularMetric_euclideanSpace`,
    `ct3Space_euclideanSpace`, `not_ct4Space_euclideanSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Cardinal Filter Function Set TopologicalSpace Topology

/-! ### Countable Compactness of $CT_4$-Spaces (`non-T4`, `nocomact-no-CT_4`, `discrete-space`) -/

section NonCompactNotCT4

private lemma isClosed_subset_of_forall_not_accPt {X : Type*} [TopologicalSpace X]
    {D S : Set X} (hacc : ∀ x : X, ¬ AccPt x (𝓟 D)) (hSD : S ⊆ D) : IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_contra hxS
  have hsub : S ⊆ D ∩ {x}ᶜ := Set.subset_inter hSD (fun y hy hyx ↦ hxS (hyx ▸ hy))
  have hcl : ClusterPt x (𝓟 S) := mem_closure_iff_clusterPt.mp hx
  have hacc_x : AccPt x (𝓟 D) :=
    accPt_iff_clusterPt.mpr (hcl.mono (Filter.principal_mono.mpr hsub |>.trans
      (by simp [Filter.inf_principal])))
  exact hacc x hacc_x

private structure DirectedSubPair {D : Type*} (S : Set D) where
  fst : Finset D
  snd : Finset D
  fst_ne : fst.Nonempty
  snd_ne : snd.Nonempty
  fst_sub : (fst : Set D) ⊆ S
  snd_sub : (snd : Set D) ⊆ Sᶜ

private instance {D : Type*} (S : Set D) : Preorder (DirectedSubPair S) where
  le p q := p.fst ⊆ q.fst ∧ p.snd ⊆ q.snd
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private lemma directed_directedSubPair {D : Type*} (S : Set D) :
    IsDirected (DirectedSubPair S) (· ≤ ·) := by
  classical
  refine ⟨fun p q ↦ ⟨⟨p.fst ∪ q.fst, p.snd ∪ q.snd, p.fst_ne.mono Finset.subset_union_left,
    p.snd_ne.mono Finset.subset_union_left, ?_, ?_⟩,
    ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
    ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩⟩
  · simpa [Finset.coe_union] using Set.union_subset p.fst_sub q.fst_sub
  · simpa [Finset.coe_union] using Set.union_subset p.snd_sub q.snd_sub

private noncomputable def finsetPairToT4 {X : Type*} [TopologicalSpace X] [T1Space X]
    {D : Set X} (E F : Finset D) (hE : E.Nonempty) (hF : F.Nonempty)
    (hdisj : Disjoint (E : Set D) F) : T4Pairs X := by
  classical
  refine ⟨(VietorisCloseds.finset (E.image Subtype.val) (hE.image _),
    VietorisCloseds.finset (F.image Subtype.val) (hF.image _)), mem_t4Pairs_iff.mpr ?_⟩
  rw [VietorisCloseds.coe_finset, VietorisCloseds.coe_finset]
  simp only [Finset.coe_image]
  exact hdisj.image Subtype.val_injective.injOn (Set.subset_univ _) (Set.subset_univ _)

/-- Theorem `non-T4`: Every $CT_4$-space is countably compact. -/
theorem ct4Space_to_countablyCompactSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [hCT4 : CT4Space X] : CountablyCompactSpace X := by
  classical
  by_contra hnot
  have hnot_univ : ¬ IsCountablyCompact (Set.univ : Set X) := fun h ↦ hnot ⟨h⟩
  rw [isCountablyCompact_iff_infinite_subset_has_accPt] at hnot_univ
  push Not at hnot_univ
  obtain ⟨D, -, hDinf, hDacc⟩ := hnot_univ
  have hDclosed : ∀ S ⊆ D, IsClosed S :=
    fun S hSD ↦ isClosed_subset_of_forall_not_accPt (fun x ↦ hDacc x (Set.mem_univ x)) hSD
  obtain ⟨φ, hφ⟩ := (ct4Space_iff X).mp hCT4
  obtain ⟨hφ_cont, hφ_sep⟩ := isCT4Map_iff.mp hφ
  have hsurj : ∀ S : Set D, S ≠ ∅ → S ≠ Set.univ →
      ∃ p : Finset D × Finset D, ∃ (hp : p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint (p.1 : Set D) p.2),
        {d : D | d.1 ∈ ((φ (finsetPairToT4 p.1 p.2 hp.1 hp.2.1 hp.2.2)).2 : Set X)} = S := by
    intro S hSne' hScne'
    have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hSne'
    have hScne : Sᶜ.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hc ↦ hScne' (compl_empty_iff.mp hc)
    let _ := directed_directedSubPair S
    obtain ⟨d₀, hd₀⟩ := hScne
    have hne_idx : Nonempty (DirectedSubPair S) := by
      obtain ⟨d₁, hd₁⟩ := hSne
      exact ⟨⟨{d₁}, {d₀}, Finset.singleton_nonempty d₁, Finset.singleton_nonempty d₀,
        by simpa using hd₁, by simpa using hd₀⟩⟩
    let S₁ : Set X := Subtype.val '' S
    let S₂ : Set X := Subtype.val '' Sᶜ
    have hS₁_closed : IsClosed S₁ := hDclosed S₁ (Subtype.coe_image_subset D S)
    have hS₂_closed : IsClosed S₂ := hDclosed S₂ (Subtype.coe_image_subset D Sᶜ)
    let L₁ : VietorisCloseds X :=
      VietorisCloseds.ofNonemptyCloseds ⟨⟨S₁, hS₁_closed⟩, Set.Nonempty.image Subtype.val hSne⟩
    let L₂ : VietorisCloseds X :=
      VietorisCloseds.ofNonemptyCloseds ⟨⟨S₂, hS₂_closed⟩, ⟨d₀.1, d₀, hd₀, rfl⟩⟩
    have hL_disj : Disjoint (L₁ : Set X) L₂ :=
      disjoint_compl_right.image Subtype.val_injective.injOn (Set.subset_univ _) (Set.subset_univ _)
    let L : T4Pairs X := ⟨(L₁, L₂), mem_t4Pairs_iff.mpr hL_disj⟩
    let g : DirectedSubPair S → T4Pairs X := fun q ↦
      finsetPairToT4 q.fst q.snd q.fst_ne q.snd_ne (disjoint_compl_right.mono q.fst_sub q.snd_sub)
    have hg_tendsto : Tendsto g atTop (𝓝 L) := by
      rw [tendsto_subtype_rng, Prod.tendsto_iff]
      constructor
      · rw [NonemptyCloseds.VietorisSubspace.tendsto_iff]
        refine ⟨fun U _ hLU ↦ Eventually.of_forall fun q x hx ↦ ?_,
          fun V _ ⟨x, hxL, hxV⟩ ↦ ?_⟩
        · simp only [g, finsetPairToT4, VietorisCloseds.coe_finset, Finset.coe_image,
            Set.mem_image, SetLike.mem_coe] at hx
          obtain ⟨d, hd, rfl⟩ := hx; exact hLU ⟨d, q.fst_sub hd, rfl⟩
        · obtain ⟨d, hdS, rfl⟩ := hxL
          refine eventually_atTop.mpr ⟨⟨{d}, {d₀}, Finset.singleton_nonempty d,
            Finset.singleton_nonempty d₀, by simpa using hdS, by simpa using hd₀⟩,
            fun q hq ↦ ⟨d.1, ?_, hxV⟩⟩
          simp only [g, finsetPairToT4, VietorisCloseds.coe_finset, Finset.coe_image,
            Set.mem_image, SetLike.mem_coe]
          exact ⟨d, hq.1 (Finset.mem_singleton_self d), rfl⟩
      · rw [NonemptyCloseds.VietorisSubspace.tendsto_iff]
        refine ⟨fun U _ hLU ↦ Eventually.of_forall fun q x hx ↦ ?_,
          fun V _ ⟨x, hxL, hxV⟩ ↦ ?_⟩
        · simp only [g, finsetPairToT4, VietorisCloseds.coe_finset, Finset.coe_image,
            Set.mem_image, SetLike.mem_coe] at hx
          obtain ⟨d, hd, rfl⟩ := hx; exact hLU ⟨d, q.snd_sub hd, rfl⟩
        · obtain ⟨d, hdSc, rfl⟩ := hxL
          obtain ⟨d₁, hd₁⟩ := hSne
          refine eventually_atTop.mpr ⟨⟨{d₁}, {d}, Finset.singleton_nonempty d₁,
            Finset.singleton_nonempty d, by simpa using hd₁, by simpa using hdSc⟩,
            fun q hq ↦ ⟨d.1, ?_, hxV⟩⟩
          simp only [g, finsetPairToT4, VietorisCloseds.coe_finset, Finset.coe_image,
            Set.mem_image, SetLike.mem_coe]
          exact ⟨d, hq.2 (Finset.mem_singleton_self d), rfl⟩
    have hφ_tendsto : Tendsto (φ ∘ g) atTop (𝓝 (φ L)) :=
      hφ_cont.continuousAt.tendsto.comp hg_tendsto
    let W : Set (VietorisCloseds X × VietorisCloseds X) :=
      NonemptyCloseds.VietorisSubspace.upperOpen S₁ᶜ ×ˢ
        NonemptyCloseds.VietorisSubspace.upperOpen S₂ᶜ
    have hW_nhds : W ∈ 𝓝 (φ L) := IsOpen.mem_nhds
      ((NonemptyCloseds.VietorisSubspace.isOpen_upperOpen hS₁_closed.isOpen_compl).prod
        (NonemptyCloseds.VietorisSubspace.isOpen_upperOpen hS₂_closed.isOpen_compl))
      ⟨Set.subset_compl_iff_disjoint_left.mpr (hφ_sep L).2.1,
        Set.subset_compl_iff_disjoint_left.mpr (hφ_sep L).2.2⟩
    obtain ⟨q, hqW⟩ := (hφ_tendsto.eventually hW_nhds).exists
    refine ⟨(q.fst, q.snd), ⟨q.fst_ne, q.snd_ne, disjoint_compl_right.mono q.fst_sub q.snd_sub⟩,
      ?_⟩
    ext d
    simp only [Set.mem_ofPred_eq]
    have h1 : Disjoint S₁ ((φ (g q)).1 : Set X) := Set.subset_compl_iff_disjoint_left.mp hqW.1
    have h2 : Disjoint S₂ ((φ (g q)).2 : Set X) := Set.subset_compl_iff_disjoint_left.mp hqW.2
    have hcov : ((φ (g q)).1 : Set X) ∪ (φ (g q)).2 = Set.univ := (hφ_sep (g q)).1
    constructor
    · intro hd2; by_contra hdSc; exact Set.disjoint_left.mp h2 ⟨d, hdSc, rfl⟩ hd2
    · intro hdS
      have hnot1 : (d.1 : X) ∉ ((φ (g q)).1 : Set X) := Set.disjoint_left.mp h1 ⟨d, hdS, rfl⟩
      exact ((Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ _)).resolve_left hnot1
  let recover : Finset D × Finset D → Set D := fun p ↦
    if hp : p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint (p.1 : Set D) p.2 then
      {d : D | d.1 ∈ ((φ (finsetPairToT4 p.1 p.2 hp.1 hp.2.1 hp.2.2)).2 : Set X)}
    else ∅
  let enc : Set D → Option (Option (Finset D × Finset D)) := fun S ↦
    if h1 : S = ∅ then none
    else if h2 : S = Set.univ then some none
    else some (some (hsurj S h1 h2).choose)
  have henc_inj : Function.Injective enc := by
    intro S₁ S₂ hEq
    dsimp only [enc] at hEq
    by_cases h11 : S₁ = ∅ <;> by_cases h21 : S₂ = ∅
    · exact h11.trans h21.symm
    · split_ifs at hEq
    · split_ifs at hEq
    · by_cases h12 : S₁ = Set.univ <;> by_cases h22 : S₂ = Set.univ
      · exact h12.trans h22.symm
      · split_ifs at hEq; cases hEq
      · split_ifs at hEq; cases hEq
      · split_ifs at hEq
        have hrec : ∀ (S : Set D) (h1 : S ≠ ∅) (h2 : S ≠ Set.univ),
            recover (hsurj S h1 h2).choose = S := fun S h1 h2 ↦ by
          obtain ⟨hp, hs⟩ := (hsurj S h1 h2).choose_spec
          simp only [recover, hp]; exact hs
        rw [← hrec S₁ h11 h12, ← hrec S₂ h21 h22, Option.some.inj (Option.some.inj hEq)]
  have _ : Infinite D := hDinf.to_subtype
  have hcard_le : #(Set D) ≤ #(Option (Option (Finset D × Finset D))) :=
    Cardinal.mk_le_of_injective henc_inj
  have h1D : (1 : Cardinal) ≤ #D :=
    (by norm_num : (1 : Cardinal) ≤ ℵ₀).trans (Cardinal.aleph0_le_mk D)
  have hcard_rhs : #(Option (Option (Finset D × Finset D))) = #D := by
    rw [Cardinal.mk_option, Cardinal.mk_option, Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mk_finset_of_infinite D, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk D),
      Cardinal.add_eq_left (Cardinal.aleph0_le_mk D) h1D,
      Cardinal.add_eq_left (Cardinal.aleph0_le_mk D) h1D]
  rw [Cardinal.mk_set, hcard_rhs] at hcard_le
  exact (Cardinal.cantor (#D)).not_ge hcard_le

/-- Corollary `nocomact-no-CT_4`: No noncompact metric space is $CT_4$ (equivalently, every
$CT_4$ metric space is compact). -/
theorem compactSpace_of_metric_ct4Space (X : Type*) [MetricSpace X] [CT4Space X] :
    CompactSpace X :=
  have : CountablyCompactSpace X := ct4Space_to_countablyCompactSpace X
  compactSpace_iff_countablyCompactSpace_of_paracompactSpace.mpr ‹CountablyCompactSpace X›

/-- Example `discrete-space` (first part): Every discrete space is $CT_3$. -/
theorem discrete_ct3Space {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    CT3Space X := by
  rw [ct3Space_iff_pointClosed]
  simp only [isCT3MapPoint_iff]
  let φ : pointClosed X → VietorisCloseds X × VietorisCloseds X := fun q ↦
    (VietorisCloseds.ofNonemptyCloseds ⟨⟨{q.1.1}ᶜ, isClosed_discrete _⟩,
      let ⟨b, hb⟩ := q.1.2.nonempty
      ⟨b, fun hbx ↦ (mem_pointClosed_iff.mp q.2) (hbx ▸ hb)⟩⟩,
      VietorisCloseds.singleton q.1.1)
  have hcont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro q₀
    let U : Set (pointClosed X) := {q | q.1.1 = q₀.1.1}
    have hUopen : IsOpen U :=
      (isOpen_discrete {q₀.1.1}).preimage (continuous_fst.comp continuous_subtype_val)
    refine (continuousAt_const (y := φ q₀)).congr_of_eventuallyEq ?_
    filter_upwards [hUopen.mem_nhds rfl] with q hq
    change q.1.1 = q₀.1.1 at hq
    ext1 <;> apply SetLike.coe_injective <;> simp [φ, hq]
  refine ⟨φ, hcont, fun q ↦ ⟨?_, ?_, ?_⟩⟩
  · ext y
    simp only [φ, VietorisCloseds.coe_ofNonemptyCloseds, NonemptyCloseds.coe_mk, Closeds.coe_mk,
      VietorisCloseds.coe_singleton, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    exact (Classical.em (y = q.1.1)).symm
  · simp [φ]
  · simp only [φ, VietorisCloseds.coe_singleton]
    exact Set.disjoint_singleton_right.mpr (mem_pointClosed_iff.mp q.2)

/-- Example `discrete-space` (second part): A discrete space is $CT_4$ if and only if it is
finite. -/
theorem discrete_ct4Space_iff {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    CT4Space X ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ct4Space_of_finite⟩
  have hcc : CountablyCompactSpace X := ct4Space_to_countablyCompactSpace X
  by_contra hinf
  have : Infinite X := not_finite_iff_infinite.mp hinf
  obtain ⟨a, -, hacc⟩ :=
    hcc.isCountablyCompact_univ.exists_accPt_of_infinite Set.Subset.rfl Set.infinite_univ
  have hcl : ClusterPt a (𝓟 {a}ᶜ) := by
    simpa only [Filter.principal_univ, inf_top_eq] using accPt_iff_clusterPt.mp hacc
  exact hcl.ne (Filter.disjoint_iff.mpr
    ⟨{a}, (isOpen_discrete {a}).mem_nhds rfl, {a}ᶜ, Filter.mem_principal_self _,
      disjoint_compl_right⟩).eq_bot

/-- Theorem `sum` ($i = 4$, full equivalence): A topological sum $\bigoplus_{s \in S} X_s$ of
nonempty $T_1$-spaces is $CT_4$ if and only if $S$ is finite and each $X_s$ is $CT_4$. -/
theorem ct4Space_sigma_iff {S : Type*} {X : S → Type*} [∀ s, TopologicalSpace (X s)]
    [∀ s, Nonempty (X s)] [∀ s, T1Space (X s)] :
    @CT4Space (Σ s, X s) _ t1Space_sigma ↔ (Finite S ∧ ∀ s, CT4Space (X s)) := by
  classical
  refine ⟨fun h ↦ ⟨?_, fun s ↦ ct4Space_of_sigma h s⟩, fun ⟨_, hs⟩ ↦ ct4Space_sigma_of_finite hs⟩
  have : T1Space (Σ s, X s) := t1Space_sigma
  have hcc : @CountablyCompactSpace (Σ s, X s) _ :=
    @ct4Space_to_countablyCompactSpace _ _ t1Space_sigma h
  by_contra hinf
  have : Infinite S := not_finite_iff_infinite.mp hinf
  let f : S → Σ s, X s := fun s ↦ ⟨s, Classical.arbitrary (X s)⟩
  obtain ⟨p, -, hacc⟩ := hcc.isCountablyCompact_univ.exists_accPt_of_infinite
    (Set.subset_univ (Set.range f))
    (Set.infinite_range_of_injective fun s t hst ↦ (Sigma.ext_iff.mp hst).1)
  have hUopen : IsOpen (Sigma.fst ⁻¹' ({p.1} : Set S) : Set (Σ s, X s)) :=
    isOpen_sigma_iff.mpr fun t ↦ by
      by_cases ht : t = p.1
      · subst ht; convert isOpen_univ using 1; ext y; simp
      · convert isOpen_empty using 1; ext y; simp [ht]
  let V : Set (Σ s, X s) :=
    (Sigma.fst ⁻¹' ({p.1} : Set S)) ∩ (if p = f p.1 then Set.univ else {f p.1}ᶜ)
  have hVopen : IsOpen V := hUopen.inter (by
    split_ifs; exacts [isOpen_univ, (isClosed_singleton (x := f p.1)).isOpen_compl])
  have hpV : p ∈ V := ⟨rfl, by split_ifs with hp; exacts [True.intro, by simpa using hp]⟩
  have hdisj : Disjoint V ({p}ᶜ ∩ Set.range f) := by
    rw [Set.disjoint_left]
    rintro q ⟨hq1, hq2⟩ ⟨hqp, ⟨s, rfl⟩⟩
    change s = p.1 at hq1; subst hq1
    split_ifs at hq2 with hp
    · exact hqp hp.symm
    · exact hq2 rfl
  exact (accPt_iff_clusterPt.mp hacc).ne (Filter.disjoint_iff.mpr
    ⟨V, hVopen.mem_nhds hpV, {p}ᶜ ∩ Set.range f,
      by rw [Filter.inf_principal]; exact Filter.mem_principal_self _, hdisj⟩).eq_bot

end NonCompactNotCT4

/-! ### Continuity of Point-to-Set Distance (`continty-map1`) -/

section InfDistContinuity

/-- Lemma `continty-map1`: For every metric space $(X, d)$, the point-to-set distance map
$(x, A) \mapsto d(x, A)$ on $X \times \mathrm{Cld}(X)$ is continuous. -/
theorem continuous_infDist_vietoris {X : Type*} [MetricSpace X] :
    Continuous (fun p : X × VietorisCloseds X ↦ Metric.infDist p.1 (p.2 : Set X)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x, A⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, haA, hxa⟩ := (Metric.infDist_lt_iff A.nonempty).mp
    (lt_add_of_pos_right (Metric.infDist x (A : Set X)) (by positivity : (0 : ℝ) < ε / 3))
  let W : Set (X × VietorisCloseds X) :=
    Metric.ball x (ε / 3) ×ˢ
      NonemptyCloseds.VietorisSubspace.splitOpen (Metric.thickening (ε / 3) (A : Set X))
        ![Metric.ball a (ε / 3)]
  have hW_nhds : W ∈ 𝓝 (x, A) := by
    refine IsOpen.mem_nhds (Metric.isOpen_ball.prod
      (NonemptyCloseds.VietorisSubspace.isOpen_splitOpen Metric.isOpen_thickening
        fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim _ _; exact Metric.isOpen_ball))
      ⟨Metric.mem_ball_self (by positivity), ?_⟩
    rw [NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff]
    exact ⟨Metric.self_subset_thickening (by positivity) _,
      fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨a, haA, Metric.mem_ball_self (by positivity)⟩⟩
  filter_upwards [hW_nhds] with ⟨y, B⟩ ⟨hy_ball, hB_split⟩
  rw [NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff] at hB_split
  obtain ⟨b, hbB, hba⟩ := hB_split.2 0
  have hyx : dist y x < ε / 3 := hy_ball
  have hba' : dist a b < ε / 3 := by simpa [dist_comm] using hba
  have hupper : Metric.infDist y (B : Set X) < Metric.infDist x (A : Set X) + ε := by
    linarith [Metric.infDist_le_dist_of_mem (x := y) hbB,
      dist_triangle y x b, dist_triangle x a b]
  have hlower : Metric.infDist x (A : Set X) - ε < Metric.infDist y (B : Set X) := by
    have hle : Metric.infDist x (A : Set X) - 2 * (ε / 3) ≤ Metric.infDist y (B : Set X) := by
      refine (Metric.le_infDist B.nonempty).mpr fun b' hb'B ↦ ?_
      obtain ⟨a', ha'A, hb'a'⟩ := Metric.mem_thickening_iff.mp (hB_split.1 hb'B)
      have ha' : Metric.infDist x (A : Set X) ≤ dist x a' := Metric.infDist_le_dist_of_mem ha'A
      have htri1 := dist_triangle x y a'
      have htri2 := dist_triangle y b' a'
      rw [dist_comm x y] at htri1
      linarith
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

end InfDistContinuity

/-! ### Spherical Regularity and $CT_3$ Metric Criterion (`continty-map2`, `gener-T3`) -/

section SphericalRegularMetric

/-- Metric spherical regularity conditions (i)–(iv) from Theorem `gener-T3` of Yang and Wu:
for every $x \in X$ and $r > 0$, open exterior/interior balls are dense in the closed
exterior/interior balls, closed balls are compact, and points inside a shell $(r - \varepsilon, r)$
are within $\varepsilon$ of the sphere of radius $r$. -/
structure IsSphericalRegularMetric (X : Type*) [MetricSpace X] : Prop where
  /-- Condition (i): `closure {y | r < dist y x} = {y | r ≤ dist y x}` for `0 < r`. -/
  closure_gt_eq_ge :
    ∀ (x : X) {r : ℝ}, 0 < r → closure {y : X | r < dist y x} = {y : X | r ≤ dist y x}
  /-- Condition (ii): `closure {y | dist y x < r} = {y | dist y x ≤ r}` for `0 < r`. -/
  closure_lt_eq_le :
    ∀ (x : X) {r : ℝ}, 0 < r → closure {y : X | dist y x < r} = {y : X | dist y x ≤ r}
  /-- Condition (iii): every closed ball `{y | dist y x ≤ r}` (`0 < r`) is compact. -/
  isCompact_le :
    ∀ (x : X) {r : ℝ}, 0 < r → IsCompact {y : X | dist y x ≤ r}
  /-- Condition (iv): points with `r - ε < dist y x < r` lie within `ε` of the `r`-sphere. -/
  exists_sphere_dist_lt :
    ∀ (x : X) {r ε : ℝ}, 0 < r → 0 < ε → ∀ y : X,
      r - ε < dist y x → dist y x < r → ∃ y₀ : X, dist x y₀ = r ∧ dist y y₀ < ε

private lemma continuous_vietoris_of_upper_lower {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {f : Z → VietorisCloseds X}
    (hup : ∀ U : Set X, IsOpen U →
      IsOpen (f ⁻¹' NonemptyCloseds.VietorisSubspace.upperOpen U))
    (hlo : ∀ V : Set X, IsOpen V →
      IsOpen (f ⁻¹' NonemptyCloseds.VietorisSubspace.lowerOpen V)) :
    Continuous f := by
  rw [NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  rw [NonemptyCloseds.VietorisSubspace.splitOpen_def, Set.preimage_inter, Set.preimage_iInter]
  exact (hup U₀ hU₀).inter (isOpen_iInter_of_finite fun i ↦ hlo (U i) (hU i))

/-- The closed exterior ball $\{y \in X \mid d(x, y) \ge r\} \in \mathrm{Cld}(X)$ for $(x, r) \in
X \times (0, +\infty)$ under `IsSphericalRegularMetric`. -/
noncomputable def closedGeBall {X : Type*} [MetricSpace X] (hreg : IsSphericalRegularMetric X)
    (p : X × Set.Ioi (0 : ℝ)) : VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds ⟨⟨{y : X | (p.2 : ℝ) ≤ dist p.1 y},
    isClosed_le continuous_const (continuous_const.dist continuous_id)⟩,
    by
      have hr : (0 : ℝ) < (p.2 : ℝ) := Set.mem_Ioi.mp p.2.2
      obtain ⟨y₀, hy₀, -⟩ := hreg.exists_sphere_dist_lt p.1 (ε := (p.2 : ℝ) + 1) hr (by linarith)
        p.1 (by rw [dist_self]; linarith) (by rw [dist_self]; exact hr)
      exact ⟨y₀, hy₀.ge⟩⟩

@[simp]
theorem coe_closedGeBall {X : Type*} [MetricSpace X] (hreg : IsSphericalRegularMetric X)
    (p : X × Set.Ioi (0 : ℝ)) :
    (closedGeBall hreg p : Set X) = {y : X | (p.2 : ℝ) ≤ dist p.1 y} := by rfl

@[simp]
theorem mem_closedGeBall {X : Type*} [MetricSpace X] (hreg : IsSphericalRegularMetric X)
    {p : X × Set.Ioi (0 : ℝ)} {y : X} :
    y ∈ closedGeBall hreg p ↔ (p.2 : ℝ) ≤ dist p.1 y := by rfl

/-- The closed ball $\{y \in X \mid d(x, y) \le r\} \in \mathrm{Cld}(X)$ for $(x, r) \in
X \times (0, +\infty)$. -/
noncomputable def closedLeBall {X : Type*} [MetricSpace X]
    (p : X × Set.Ioi (0 : ℝ)) : VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds ⟨⟨{y : X | dist p.1 y ≤ (p.2 : ℝ)},
    isClosed_le (continuous_const.dist continuous_id) continuous_const⟩,
    ⟨p.1, by simp [(Set.mem_Ioi.mp p.2.2).le]⟩⟩

@[simp]
theorem coe_closedLeBall {X : Type*} [MetricSpace X] (p : X × Set.Ioi (0 : ℝ)) :
    (closedLeBall p : Set X) = {y : X | dist p.1 y ≤ (p.2 : ℝ)} := by rfl

@[simp]
theorem mem_closedLeBall {X : Type*} [MetricSpace X] {p : X × Set.Ioi (0 : ℝ)} {y : X} :
    y ∈ closedLeBall p ↔ dist p.1 y ≤ (p.2 : ℝ) := by rfl

/-- Lemma `continty-map2` (first map $\psi_1$): under `IsSphericalRegularMetric`, the exterior
closed-ball map $(x, r) \mapsto \{y \mid d(x, y) \ge r\}$ into $\mathrm{Cld}(X)$ is continuous.
-/
theorem continuous_closedGeBall {X : Type*} [MetricSpace X]
    (hreg : IsSphericalRegularMetric X) : Continuous (closedGeBall hreg) := by
  refine continuous_vietoris_of_upper_lower (fun U hU ↦ ?_) (fun U hU ↦ ?_)
  · rw [isOpen_iff_forall_mem_open]
    rintro ⟨x₀, r₀⟩ hx₀r₀
    have hr₀ : (0 : ℝ) < (r₀ : ℝ) := Set.mem_Ioi.mp r₀.2
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_closedGeBall] at hx₀r₀
    let F : Set X := {y : X | dist y x₀ = (r₀ : ℝ)}
    have hF_comp : IsCompact F := (hreg.isCompact_le x₀ hr₀).of_isClosed_subset
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const) fun _ hy ↦ le_of_eq hy
    obtain ⟨η, hη, hthick⟩ := hF_comp.exists_thickening_subset_open hU
      fun _ hy ↦ hx₀r₀ (by simpa [dist_comm] using hy.ge)
    let δ : ℝ := η / 2
    have hδ : 0 < δ := half_pos hη
    refine ⟨Metric.ball x₀ δ ×ˢ (Subtype.val ⁻¹' Metric.ball (r₀ : ℝ) δ), ?_,
      Metric.isOpen_ball.prod (Metric.isOpen_ball.preimage continuous_subtype_val),
      ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩⟩
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_closedGeBall]
    intro y hy
    have hy' : (r : ℝ) ≤ dist y x := by simpa [dist_comm] using hy
    have hxx₀ : dist x₀ x < δ := by rw [dist_comm]; exact hx
    have hrr₀ := abs_sub_lt_iff.mp (Real.dist_eq (r : ℝ) (r₀ : ℝ) ▸ Metric.mem_ball.mp hr)
    have htri : (r₀ : ℝ) - η < dist y x₀ := by
      have := dist_triangle y x₀ x; dsimp only [δ] at hxx₀ hrr₀; linarith
    by_cases hge : (r₀ : ℝ) ≤ dist y x₀
    · exact hx₀r₀ (by simpa [dist_comm] using hge)
    · push Not at hge
      obtain ⟨y₀, hy₀_sph, hyy₀⟩ := hreg.exists_sphere_dist_lt x₀ hr₀ hη y htri hge
      exact hthick (Metric.mem_thickening_iff.mpr
        ⟨y₀, by simpa [F, dist_comm] using hy₀_sph, hyy₀⟩)
  · rw [isOpen_iff_forall_mem_open]
    rintro ⟨x₀, r₀⟩ hx₀r₀
    have hr₀ : (0 : ℝ) < (r₀ : ℝ) := Set.mem_Ioi.mp r₀.2
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
      coe_closedGeBall] at hx₀r₀
    obtain ⟨y, hy_ge, hyU⟩ := hx₀r₀
    have hy_cl : y ∈ closure {z : X | (r₀ : ℝ) < dist z x₀} := by
      rw [hreg.closure_gt_eq_ge x₀ hr₀]; simpa [dist_comm] using hy_ge
    obtain ⟨y₀, hy₀U, hy₀_gt⟩ := mem_closure_iff.mp hy_cl U hU hyU
    change (r₀ : ℝ) < dist y₀ x₀ at hy₀_gt
    let δ : ℝ := (dist y₀ x₀ - (r₀ : ℝ)) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy₀_gt)
    refine ⟨Metric.ball x₀ δ ×ˢ (Subtype.val ⁻¹' Metric.ball (r₀ : ℝ) δ), ?_,
      Metric.isOpen_ball.prod (Metric.isOpen_ball.preimage continuous_subtype_val),
      ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩⟩
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
      coe_closedGeBall]
    refine ⟨y₀, ?_, hy₀U⟩
    have hxx₀ : dist x x₀ < δ := hx
    have hrr₀ := abs_sub_lt_iff.mp (Real.dist_eq (r : ℝ) (r₀ : ℝ) ▸ Metric.mem_ball.mp hr)
    have htri := dist_triangle y₀ x x₀; rw [dist_comm y₀ x] at htri
    dsimp only [δ] at hxx₀ hrr₀; change (r : ℝ) ≤ dist x y₀; linarith

/-- Lemma `continty-map2` (second map $\psi_2$): under `IsSphericalRegularMetric`, the closed
ball map $(x, r) \mapsto \{y \mid d(x, y) \le r\}$ into $\mathrm{Cld}(X)$ is continuous. -/
theorem continuous_closedLeBall {X : Type*} [MetricSpace X]
    (hreg : IsSphericalRegularMetric X) : Continuous (closedLeBall (X := X)) := by
  refine continuous_vietoris_of_upper_lower (fun U hU ↦ ?_) (fun U hU ↦ ?_)
  · rw [← isClosed_compl_iff]
    refine IsSeqClosed.isClosed fun p ⟨x₀, r₀⟩ hp hlim ↦ ?_
    have hr₀ : (0 : ℝ) < (r₀ : ℝ) := Set.mem_Ioi.mp r₀.2
    choose y hy_le hyU using fun n ↦ Set.not_subset.mp fun hsub ↦
      hp n (by simpa [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff] using hsub)
    have hx_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x₀) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hr_lim : Tendsto (fun n ↦ ((p n).2 : ℝ)) atTop (𝓝 (r₀ : ℝ)) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hrx_ev : ∀ᶠ n in atTop, dist (p n).1 x₀ < 1 ∧ ((p n).2 : ℝ) < (r₀ : ℝ) + 1 :=
      (Metric.tendsto_nhds.mp hx_lim 1 one_pos).and
        ((Metric.tendsto_nhds.mp hr_lim 1 one_pos).mono fun n h ↦ by
          rw [Real.dist_eq] at h; linarith [(abs_sub_lt_iff.mp h).1])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hrx_ev
    have hy_bd : ∀ k : ℕ, y (k + N) ∈ {z : X | dist z x₀ ≤ (r₀ : ℝ) + 2} := fun k ↦ by
      have hk := hN (k + N) (Nat.le_add_left N k)
      have htri := dist_triangle (y (k + N)) (p (k + N)).1 x₀
      rw [dist_comm (y (k + N)) (p (k + N)).1] at htri
      have hle : dist (p (k + N)).1 (y (k + N)) ≤ ((p (k + N)).2 : ℝ) := hy_le (k + N)
      change dist (y (k + N)) x₀ ≤ (r₀ : ℝ) + 2; linarith
    obtain ⟨y₀, -, φ, hφ_mono, hφ_lim⟩ :=
      (hreg.isCompact_le x₀ (by linarith)).tendsto_subseq hy_bd
    have hy₀_notU : y₀ ∉ U :=
      hU.isClosed_compl.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hyU (φ k + N))
    have hshift : Tendsto (fun k ↦ φ k + N) atTop atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N) hφ_mono.tendsto_atTop
    have hle₀ : dist x₀ y₀ ≤ (r₀ : ℝ) :=
      le_of_tendsto_of_tendsto' ((hx_lim.comp hshift).dist hφ_lim) (hr_lim.comp hshift)
        fun k ↦ mem_closedLeBall.mp (hy_le (φ k + N))
    intro hmem
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_closedLeBall] at hmem
    exact hy₀_notU (hmem hle₀)
  · rw [isOpen_iff_forall_mem_open]
    rintro ⟨x₀, r₀⟩ hx₀r₀
    have hr₀ : (0 : ℝ) < (r₀ : ℝ) := Set.mem_Ioi.mp r₀.2
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
      coe_closedLeBall] at hx₀r₀
    obtain ⟨y, hy_le, hyU⟩ := hx₀r₀
    have hy_cl : y ∈ closure {z : X | dist z x₀ < (r₀ : ℝ)} := by
      rw [hreg.closure_lt_eq_le x₀ hr₀]; simpa [dist_comm] using hy_le
    obtain ⟨y₀, hy₀U, hy₀_lt⟩ := mem_closure_iff.mp hy_cl U hU hyU
    change dist y₀ x₀ < (r₀ : ℝ) at hy₀_lt
    let δ : ℝ := ((r₀ : ℝ) - dist y₀ x₀) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy₀_lt)
    refine ⟨Metric.ball x₀ δ ×ˢ (Subtype.val ⁻¹' Metric.ball (r₀ : ℝ) δ), ?_,
      Metric.isOpen_ball.prod (Metric.isOpen_ball.preimage continuous_subtype_val),
      ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hδ⟩⟩
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    simp only [Set.mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
      coe_closedLeBall]
    refine ⟨y₀, ?_, hy₀U⟩
    have hxx₀ : dist x x₀ < δ := hx
    have hrr₀ := abs_sub_lt_iff.mp (Real.dist_eq (r : ℝ) (r₀ : ℝ) ▸ Metric.mem_ball.mp hr)
    have htri := dist_triangle x x₀ y₀; rw [dist_comm x₀ y₀] at htri
    dsimp only [δ] at hxx₀ hrr₀; change dist x y₀ ≤ (r : ℝ); linarith

/-- Theorem `gener-T3`: Every metric space satisfying `IsSphericalRegularMetric` is $CT_3$. -/
theorem ct3Space_of_sphericalRegularMetric {X : Type*} [MetricSpace X]
    (hreg : IsSphericalRegularMetric X) : CT3Space X := by
  rw [ct3Space_iff_pointClosed]
  simp only [isCT3MapPoint_iff]
  have hdist_pos : ∀ p : pointClosed X, 0 < Metric.infDist p.1.1 (p.1.2 : Set X) := fun p ↦
    lt_of_le_of_ne Metric.infDist_nonneg fun heq ↦ (mem_pointClosed_iff.mp p.2)
      ((p.1.2.isClosed.mem_iff_infDist_zero p.1.2.nonempty).mpr heq.symm)
  let rad : pointClosed X → Set.Ioi (0 : ℝ) := fun p ↦
    ⟨(1 / 2 : ℝ) * Metric.infDist p.1.1 (p.1.2 : Set X),
      Set.mem_Ioi.mpr (mul_pos (by norm_num) (hdist_pos p))⟩
  have hrad_cont : Continuous rad := Continuous.subtype_mk
    (continuous_const.mul (continuous_infDist_vietoris.comp continuous_subtype_val)) _
  let arg : pointClosed X → X × Set.Ioi (0 : ℝ) := fun p ↦ (p.1.1, rad p)
  have harg_cont : Continuous arg :=
    (continuous_fst.comp continuous_subtype_val).prodMk hrad_cont
  refine ⟨fun p ↦ (closedGeBall hreg (arg p), closedLeBall (arg p)),
    ((continuous_closedGeBall hreg).comp harg_cont).prodMk
      ((continuous_closedLeBall hreg).comp harg_cont), fun p ↦ ⟨?_, ?_, ?_⟩⟩
  · ext y; simp [arg, le_total]
  · simp only [arg, mem_closedGeBall, dist_self, not_le]
    exact Set.mem_Ioi.mp (rad p).2
  · rw [Set.disjoint_left]
    intro b hbB hb2
    rw [SetLike.mem_coe, mem_closedLeBall] at hb2
    have hinf := Metric.infDist_le_dist_of_mem (x := p.1.1) hbB
    have hr_lt : (rad p : ℝ) < Metric.infDist p.1.1 (p.1.2 : Set X) := by
      change (1 / 2 : ℝ) * Metric.infDist p.1.1 (p.1.2 : Set X) < _; linarith [hdist_pos p]
    change dist p.1.1 b ≤ (rad p : ℝ) at hb2; linarith

end SphericalRegularMetric

/-! ### Euclidean Spaces (`Euclidean-space`) -/

section EuclideanSpaceCT3

private lemma isSphericalRegularMetric_of_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E] : IsSphericalRegularMetric E := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let u₀ : E := ‖e‖⁻¹ • e
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x r hr
    refine Set.Subset.antisymm
      (closure_minimal (fun y (hy : r < dist y x) ↦ hy.le)
        (isClosed_le continuous_const (continuous_id.dist continuous_const))) ?_
    intro y hy
    rcases lt_or_eq_of_le (show r ≤ dist y x from hy) with hlt | heq
    · exact subset_closure hlt
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      let z : E := y + (δ / (2 * r)) • (y - x)
      have hdyx : ‖y - x‖ = r := by rw [← dist_eq_norm, heq]
      have hdzx : dist z x = r + δ / 2 := by
        rw [dist_eq_norm, show z - x = (1 + δ / (2 * r)) • (y - x) by dsimp only [z]; module,
          norm_smul, Real.norm_of_nonneg (by positivity), hdyx]; field_simp
      have hdzy : dist z y = δ / 2 := by
        rw [dist_eq_norm, show z - y = (δ / (2 * r)) • (y - x) by dsimp only [z]; module,
          norm_smul, Real.norm_of_nonneg (by positivity), hdyx]; field_simp
      exact ⟨z, show r < dist z x by linarith, by rw [dist_comm]; linarith⟩
  · intro x r hr
    refine Set.Subset.antisymm
      (closure_minimal (fun y (hy : dist y x < r) ↦ hy.le)
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)) ?_
    intro y hy
    rcases lt_or_eq_of_le (show dist y x ≤ r from hy) with hlt | heq
    · exact subset_closure hlt
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      let t : ℝ := min (1 / 2) (δ / (2 * r))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hdyx : ‖y - x‖ = r := by rw [← dist_eq_norm, heq]
      let z : E := (1 - t) • y + t • x
      have hdzx : dist z x = (1 - t) * r := by
        rw [dist_eq_norm, show z - x = (1 - t) • (y - x) by dsimp only [z]; module,
          norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht_lt1).le, hdyx]
      have hdzy : dist z y = t * r := by
        rw [dist_eq_norm, show z - y = (-t) • (y - x) by dsimp only [z]; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, hdyx]
      have htr : t * r ≤ δ / 2 := by
        calc t * r ≤ (δ / (2 * r)) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
          _ = δ / 2 := by field_simp
      exact ⟨z, show dist z x < r by rw [hdzx]; nlinarith, by rw [dist_comm]; linarith⟩
  · intro x r _
    simpa only [dist_comm, Metric.closedBall] using isCompact_closedBall x r
  · intro x r ε hr hε y hlo hhi
    by_cases hyx : y = x
    · rw [hyx, dist_self] at hlo
      have hx0 : dist x (x + r • u₀) = r := by
        rw [dist_eq_norm, show x - (x + r • u₀) = (-r) • u₀ by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr, hu₀, mul_one]
      exact ⟨x + r • u₀, hx0, by rw [hyx, hx0]; linarith⟩
    · set d : ℝ := dist y x
      have hd_pos : 0 < d := dist_pos.mpr hyx
      have hdyx : ‖y - x‖ = d := by rw [← dist_eq_norm]
      let y₀ : E := x + (r / d) • (y - x)
      refine ⟨y₀, ?_, ?_⟩
      · rw [dist_eq_norm, show x - y₀ = (-(r / d)) • (y - x) by dsimp only [y₀]; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hr hd_pos), hdyx,
          div_mul_cancel₀ _ hd_pos.ne']
      · rw [dist_eq_norm, show y - y₀ = (1 - r / d) • (y - x) by dsimp only [y₀]; module,
          norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ((one_lt_div hd_pos).mpr hhi)),
          hdyx, show -(1 - r / d) * d = r - d by field_simp; ring]
        linarith

/-- Every positive-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) satisfies
`IsSphericalRegularMetric`. -/
theorem isSphericalRegularMetric_euclideanSpace {n : ℕ} (hn : 0 < n) :
    IsSphericalRegularMetric (EuclideanSpace ℝ (Fin n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact isSphericalRegularMetric_of_normed

/-- Example `Euclidean-space` (first part): Every Euclidean space $\mathbb{R}^n$ is $CT_3$. -/
theorem ct3Space_euclideanSpace (n : ℕ) : CT3Space (EuclideanSpace ℝ (Fin n)) := by
  cases n with
  | zero => exact @ct4Space_to_ct3Space (EuclideanSpace ℝ (Fin 0)) _ _ ct4Space_of_finite
  | succ m =>
    exact ct3Space_of_sphericalRegularMetric
      (isSphericalRegularMetric_euclideanSpace (Nat.succ_pos m))

/-- Example `Euclidean-space` (second part): Every positive-dimensional Euclidean space
$\mathbb{R}^n$ ($n \ge 1$) is not $CT_4$. -/
theorem not_ct4Space_euclideanSpace {n : ℕ} (hn : 0 < n) :
    ¬ CT4Space (EuclideanSpace ℝ (Fin n)) := by
  intro hCT4
  have : NeZero n := ⟨hn.ne'⟩
  have : CompactSpace (EuclideanSpace ℝ (Fin n)) := compactSpace_of_metric_ct4Space _
  obtain ⟨e, he⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  let u₀ : EuclideanSpace ℝ (Fin n) := ‖e‖⁻¹ • e
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) |>.mp
    isCompact_univ.isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hmem : dist ((k : ℝ) • u₀) 0 ≤ C := hC (Set.mem_univ _)
  rw [dist_zero_right, norm_smul, Real.norm_natCast, hu₀, mul_one] at hmem
  linarith

end EuclideanSpaceCT3

end Papers.arxiv_2608_13086
