module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chuck Akemann,
"Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups",
arXiv:2603.27479 (v1), https://arxiv.org/abs/2603.27479.
Original paper copyright (c) 2026 Chuck Akemann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.Topology.Algebra.Group.Perm

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.Corollaries
import Papers.arxiv_2603_27479.LieCase
import Papers.arxiv_2603_27479.ProfiniteCase
import Papers.arxiv_2603_27479.PullbackNull

/-!
# Thick Difference Sets of Haar-Null Compact Sets in Locally Compact Groups

This module formalizes the main theorem (Section 2, `\label{thm:main}`, and Section 5, "Proof of
the main theorem") of Chuck Akemann, *Thick Difference Sets of Haar Null Compact Sets in Locally
Compact Groups* (`arXiv:2603.27479v1`):

For every non-discrete locally compact Hausdorff Borel topological group $G$ equipped with any left
Haar measure $m$ (requiring no second-countability or extra regularity assumptions) and every open
neighborhood $O$ of the identity $1 \in G$, there exists a compact subset $K \subseteq O$ such that
$m(K) = 0$ and $KK^{-1}$ contains a neighborhood of $1 \in G$.

Following Section 5 of the paper, we combine:
1. Yamabe's local approximation theorem
   (`TopologicalGroup.exists_openSubgroup_forall_nhds_isLieQuotientKernel`), producing an open
   subgroup $G' \le G$ and a compact normal subgroup $N \trianglelefteq G'$ inside $O \cap G'$ such
   that $H = G' / N$ is a Hausdorff finite-dimensional smooth real Lie group;
2. **Case 1 ($\dim H > 0$, i.e., $H$ non-discrete)**: the positive-dimensional Lie-group lemma from
   `Papers.«arxiv-2603.27479».LieCase` together with the compact-kernel Haar-null pullback and
   quotient neighborhood lemmas from `Papers.«arxiv-2603.27479».PullbackNull`;
3. **Case 2 ($\dim H = 0$, i.e., $H$ discrete)**: $N$ is an infinite compact open subgroup of $G'$;
   by the compact-group structure dichotomy deduced from Yamabe's compact approximation theorem,
   either $N$ is totally disconnected (handled by `Papers.«arxiv-2603.27479».ProfiniteCase`) or $N$
   admits a compact normal subgroup $M \trianglelefteq N$ with $N / M$ a positive-dimensional Lie
   group (repeating Case 1 inside $N$).

We also establish the sharp equivalence showing non-discreteness of $G$ is both necessary and
sufficient, provide solvable and commutative specializations proved under standard Lean axioms
alone (`propext`, `Classical.choice`, `Quot.sound`), and construct concrete non-abelian
non-solvable witnesses on $\prod_{n \in \mathbb{N}} S_5$ and
$\mathrm{Multiplicative}\,\mathbb{R} \times \prod_{n \in \mathbb{N}} S_5$.

## Main declarations

- `TopologicalGroup.totallyDisconnectedSpace_or_exists_isLieQuotientKernel_not_discrete`: compact
  Hausdorff topological groups are either totally disconnected or admit a compact-kernel Lie
  quotient that is non-discrete.
- `MeasureTheory.exists_compact_subset_open_haar_eq_zero_of_isLieQuotientKernel`: Lie-quotient
  pullback step (Case 1 of the main proof).
- `MeasureTheory.exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one`,
  `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`: main theorem for open
  identity neighborhoods and general identity neighborhoods $O \in \mathcal{N}(1)$.
- `MeasureTheory.exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_iff_not_discreteTopology`: sharp
  necessary-and-sufficient characterization of `¬ DiscreteTopology G`.
- `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_isSolvable`,
  `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_commGroup`: solvable
  and commutative locally compact specializations proved under standard Lean axioms.
- `MeasureTheory.not_isSolvable_and_exists_haar_null_thick_diff_pi_perm_fin_five`,
  `MeasureTheory.nonabelian_mixed_group_haar_null_thick_diff_witness`: concrete non-abelian,
  non-solvable profinite and mixed non-compact non-Lie non-profinite witnesses.

## Source correspondence

- `G_G_final.tex`, Section 2, Theorem (`\label{thm:main}`, lines
  46–54): `MeasureTheory.exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one`,
  `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one`,
  `MeasureTheory.exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_iff_not_discreteTopology`.
- `G_G_final.tex`, Section 5, "Proof of the main theorem":
  - Lines 240–246 (Case 1, $\dim H > 0$):
    `MeasureTheory.exists_compact_subset_open_haar_eq_zero_of_isLieQuotientKernel`.
  - Line 250 (compact-group dichotomy into totally disconnected or positive-dimensional Lie
    quotient):
    `TopologicalGroup.totallyDisconnectedSpace_or_exists_isLieQuotientKernel_not_discrete`.
  - Lines 232–257 (assembly across Cases 1 and 2):
    `MeasureTheory.exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one`,
    `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_isSolvable`,
    `MeasureTheory.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_commGroup`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace TopologicalGroup

/-- **Compact-group structure dichotomy.**
Every compact Hausdorff topological group $N$ is either totally disconnected or possesses a compact
normal subgroup $M \trianglelefteq N$ whose quotient $N / M$ is a non-discrete Hausdorff
finite-dimensional smooth real Lie group. -/
theorem totallyDisconnectedSpace_or_exists_isLieQuotientKernel_not_discrete
    (N : Type*) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [CompactSpace N] [T2Space N] :
    TotallyDisconnectedSpace N ∨
      ∃ M : Subgroup N, M.IsLieQuotientKernel ∧ ¬ DiscreteTopology (N ⧸ M) := by
  by_cases htd : TotallyDisconnectedSpace N
  · exact Or.inl htd
  · refine Or.inr ?_
    have hex_ne : ∃ x ∈ connectedComponent (1 : N), x ≠ (1 : N) := by
      by_contra hall
      push Not at hall
      refine htd (totallyDisconnectedSpace_iff_connectedComponent_singleton.mpr fun z ↦ ?_)
      refine Set.Subset.antisymm (fun w hw ↦ ?_)
        (Set.singleton_subset_iff.mpr mem_connectedComponent)
      have himg : z⁻¹ * w ∈ connectedComponent (1 : N) := by
        have hsub := (continuous_const_mul z⁻¹).image_connectedComponent_subset z
        simpa [inv_mul_cancel] using hsub ⟨w, hw, rfl⟩
      exact Set.mem_singleton_iff.mpr (inv_mul_eq_one.mp (hall (z⁻¹ * w) himg)).symm
    obtain ⟨x, hx_conn, hx_ne⟩ := hex_ne
    have h1_compl : ({x}ᶜ : Set N) ∈ 𝓝 (1 : N) :=
      isClosed_singleton.isOpen_compl.mem_nhds hx_ne.symm
    obtain ⟨M, hM, hMx⟩ := exists_isLieQuotientKernel_subset_nhds_of_compactSpace h1_compl
    refine ⟨M, hM, fun hdisc ↦ ?_⟩
    have hM_open : IsOpen (M : Set N) := QuotientGroup.discreteTopology_iff.mp hdisc
    have hM_closed : IsClosed (M : Set N) :=
      (isCompact_iff_compactSpace.mpr hM.compactSpace).isClosed
    have hM_clopen : IsClopen (M : Set N) := ⟨hM_closed, hM_open⟩
    have hxM : x ∈ (M : Set N) := hM_clopen.connectedComponent_subset M.one_mem hx_conn
    exact hMx hxM rfl

end TopologicalGroup

namespace MeasureTheory

section LieQuotientStep

/-- **Lie-quotient pullback reduction.**
If $G'$ is a Borel topological group with Haar measure $m_{G'}$ and $N \trianglelefteq G'$ is a
compact-kernel Lie quotient subgroup (`N.IsLieQuotientKernel`) such that $G' / N$ is non-discrete,
then every open set $O' \subseteq G'$ containing $N$ contains a compact subset $K' \subseteq O'$
with $m_{G'}(K') = 0$ and $K' K'^{-1} \in \mathcal{N}(1_{G'})$. -/
theorem exists_compact_subset_open_haar_eq_zero_of_isLieQuotientKernel
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [MeasurableSpace G'] [BorelSpace G'] (mG' : Measure G') [mG'.IsHaarMeasure]
    {N : Subgroup G'} (hN : N.IsLieQuotientKernel) (hnd : ¬ DiscreteTopology (G' ⧸ N))
    {O' : Set G'} (hO' : IsOpen O') (hNO' : (N : Set G') ⊆ O') :
    ∃ K' ⊆ O', IsCompact K' ∧ mG' K' = 0 ∧ K' * K'⁻¹ ∈ 𝓝 (1 : G') := by
  let _ : N.Normal := hN.normal
  have _ : CompactSpace N := hN.compactSpace
  let H := G' ⧸ N
  have hLieH : TopologicalGroup.IsFiniteDimRealLieGroup H := hN.isFiniteDimRealLieGroup
  have _ : T2Space H := hLieH.t2Space
  have _ : LocallyCompactSpace H := hLieH.locallyCompactSpace
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let mH : Measure H := Measure.haar
  obtain ⟨W, hWopen, h1W, hWpre⟩ :=
    TopologicalGroup.exists_open_nhds_one_quotient_preimage_subset N hO' hNO'
  obtain ⟨KH, hKHW, hKHcomp, hKHnull, hKHdiff⟩ :=
    hLieH.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one hnd mH (hWopen.mem_nhds h1W)
  let ρ : G' →* H := QuotientGroup.mk' N
  have hcont : Continuous ρ := QuotientGroup.continuous_mk
  have hopen : IsOpenMap ρ := QuotientGroup.isOpenMap_coe
  have hsurj : Function.Surjective ρ := QuotientGroup.mk'_surjective N
  have hker : IsCompact (ρ.ker : Set G') := by
    rw [QuotientGroup.ker_mk']
    exact isCompact_iff_compactSpace.mpr hN.compactSpace
  obtain ⟨hK'comp, hK'null⟩ :=
    isCompact_and_haar_preimage_eq_zero_of_isCompact_ker ρ hcont hopen hsurj hker mG' mH
      hKHcomp hKHnull
  have hK'sub : ρ ⁻¹' KH ⊆ O' := (Set.preimage_mono hKHW).trans hWpre
  have hK'diff : (ρ ⁻¹' KH) * (ρ ⁻¹' KH)⁻¹ ∈ 𝓝 (1 : G') := by
    rw [TopologicalGroup.preimage_mul_inv_preimage_eq ρ hsurj KH]
    exact hcont.continuousAt.preimage_mem_nhds (by simpa [map_one] using hKHdiff)
  exact ⟨ρ ⁻¹' KH, hK'sub, hK'comp, hK'null, hK'diff⟩

end LieQuotientStep

section MainTheoremAssembly

private lemma exists_compact_subset_open_haar_eq_zero_of_profinite_step
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hnd : ¬ DiscreteTopology G) (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : IsOpen O) (h1O : (1 : G) ∈ O)
    (hprof : ∀ (P : OpenSubgroup G) (Q : OpenSubgroup P),
      CompactSpace Q → TotallyDisconnectedSpace Q → Infinite Q →
      ∀ (mQ : Measure Q), mQ.IsHaarMeasure →
        ∃ KQ ⊆ (Set.univ : Set Q), IsCompact KQ ∧ mQ KQ = 0 ∧ KQ * KQ⁻¹ ∈ 𝓝 (1 : Q)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) := by
  obtain ⟨G', _, _, hYamabe⟩ :=
    TopologicalGroup.exists_openSubgroup_forall_nhds_isLieQuotientKernel G
  let O' : Set G' := (Subtype.val : G' → G) ⁻¹' O
  have hO'open : IsOpen O' := hO.preimage continuous_subtype_val
  have h1O' : (1 : G') ∈ O' := h1O
  obtain ⟨N, hN, hNO'⟩ := hYamabe O' (hO'open.mem_nhds h1O')
  let mG' : Measure G' := Measure.comap (Subtype.val : G' → G) m
  have _ : mG'.IsHaarMeasure := isHaarMeasure_comap_openSubgroup m G'
  by_cases hdiscQ : DiscreteTopology (G' ⧸ N)
  · have hNopen : IsOpen (N : Set G') := QuotientGroup.discreteTopology_iff.mp hdiscQ
    let N_open : OpenSubgroup G' := ⟨N, hNopen⟩
    have hN_comp_set : IsCompact (N_open : Set G') :=
      isCompact_iff_compactSpace.mpr hN.compactSpace
    have hN_comp : CompactSpace N_open := isCompact_iff_compactSpace.mp hN_comp_set
    have hndG' : ¬ DiscreteTopology G' :=
      (TopologicalGroup.not_discreteTopology_openSubgroup_iff G').mpr hnd
    have hndN : ¬ DiscreteTopology N_open :=
      (TopologicalGroup.not_discreteTopology_openSubgroup_iff N_open).mpr hndG'
    have hinfN : Infinite N_open := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      exact hndN Finite.instDiscreteTopology
    let mN : Measure N_open := Measure.comap (Subtype.val : N_open → G') mG'
    have hmN : mN.IsHaarMeasure := isHaarMeasure_comap_openSubgroup mG' N_open
    have hexKN : ∃ KN : Set N_open, IsCompact KN ∧ mN KN = 0 ∧ KN * KN⁻¹ ∈ 𝓝 (1 : N_open) := by
      rcases TopologicalGroup.totallyDisconnectedSpace_or_exists_isLieQuotientKernel_not_discrete
          N_open with htd | ⟨M, hM, hndM⟩
      · obtain ⟨KN, _, hKNcomp, hKNnull, hKNdiff⟩ :=
          hprof G' N_open hN_comp htd hinfN mN hmN
        exact ⟨KN, hKNcomp, hKNnull, hKNdiff⟩
      · obtain ⟨KN, _, hKNcomp, hKNnull, hKNdiff⟩ :=
          exists_compact_subset_open_haar_eq_zero_of_isLieQuotientKernel mN hM hndM
            isOpen_univ (Set.subset_univ _)
        exact ⟨KN, hKNcomp, hKNnull, hKNdiff⟩
    obtain ⟨KN, hKNcomp, hKNnull, hKNdiff⟩ := hexKN
    have hKNO' : KN ⊆ (Subtype.val : N_open → G') ⁻¹' O' := fun x _ ↦ hNO' x.2
    obtain ⟨hK'O', hK'comp, hK'null, hK'diff⟩ :=
      isCompact_and_haar_image_openSubgroup_subset mG' N_open hKNO' hKNcomp hKNnull hKNdiff
    obtain ⟨hKO, hKcomp, hKnull, hKdiff⟩ :=
      isCompact_and_haar_image_openSubgroup_subset m G' hK'O' hK'comp hK'null hK'diff
    exact ⟨_, hKO, hKcomp, hKnull, hKdiff⟩
  · obtain ⟨K', hK'O', hK'comp, hK'null, hK'diff⟩ :=
      exists_compact_subset_open_haar_eq_zero_of_isLieQuotientKernel mG' hN hdiscQ hO'open hNO'
    obtain ⟨hKO, hKcomp, hKnull, hKdiff⟩ :=
      isCompact_and_haar_image_openSubgroup_subset m G' hK'O' hK'comp hK'null hK'diff
    exact ⟨_, hKO, hKcomp, hKnull, hKdiff⟩

/-- **Thick Difference Sets of Haar-Null Compact Sets (Open-Neighborhood Form).**
In any non-discrete locally compact Hausdorff Borel topological group $G$ equipped with a Haar
measure $m$, every open neighborhood $O$ of $1 \in G$ contains a compact subset $K \subseteq O$
such that $m(K) = 0$ and $KK^{-1} \in \mathcal{N}(1)$. -/
theorem exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hnd : ¬ DiscreteTopology G) (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : IsOpen O) (h1O : (1 : G) ∈ O) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) :=
  exists_compact_subset_open_haar_eq_zero_of_profinite_step hnd m hO h1O
    fun _ Q _ _ _ mQ _ ↦
      TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite
        (G := Q) mQ Filter.univ_mem

/-- **Thick Difference Sets of Haar-Null Compact Sets (Neighborhood-Filter Form).**
In any non-discrete locally compact Hausdorff Borel topological group $G$ equipped with a Haar
measure $m$, every identity neighborhood $O \in \mathcal{N}(1)$ contains a compact subset
$K \subseteq O$ such that $m(K) = 0$ and $KK^{-1} \in \mathcal{N}(1)$. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hnd : ¬ DiscreteTopology G) (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) := by
  obtain ⟨U, hUO, hUo, h1U⟩ := mem_nhds_iff.mp hO
  obtain ⟨K, hKU, hKcomp, hKnull, hKdiff⟩ :=
    exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one hnd m hUo h1U
  exact ⟨K, hKU.trans hUO, hKcomp, hKnull, hKdiff⟩

/-- **Sharp characterization of non-discreteness via Haar-null compact thick difference sets.**
For a locally compact Hausdorff Borel topological group $G$ with Haar measure $m$, every open
identity neighborhood $O$ contains a compact $m$-null subset $K \subseteq O$ with
$KK^{-1} \in \mathcal{N}(1)$ if and only if $G$ is non-discrete. -/
theorem exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_iff_not_discreteTopology
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] :
    (∀ O : Set G, IsOpen O → (1 : G) ∈ O →
      ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G)) ↔
      ¬ DiscreteTopology G := by
  refine ⟨fun hex hdisc ↦ ?_,
    fun hnd O hO h1O ↦ exists_compact_subset_open_haar_eq_zero_mul_inv_mem_nhds_one hnd m hO h1O⟩
  obtain ⟨K, _, _, hmK, hdiff⟩ := hex Set.univ isOpen_univ (Set.mem_univ 1)
  have hKempty : K = ∅ := by
    refine Set.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ ↦ ?_
    have hpos : 0 < m ({x} : Set G) :=
      (isOpen_discrete ({x} : Set G)).measure_pos m (Set.singleton_nonempty x)
    have hle : m ({x} : Set G) ≤ m K := measure_mono (Set.singleton_subset_iff.mpr hx)
    exact (hpos.trans_le (hle.trans hmK.le)).false
  rw [hKempty, Set.empty_mul] at hdiff
  exact Filter.empty_notMem (𝓝 (1 : G)) hdiff

open TopologicalGroup in
/-- **Unconditional solvable locally compact specialization (under standard Lean axioms).**
In any non-discrete solvable locally compact Hausdorff Borel topological group $G$ with Haar
measure $m$, every identity neighborhood $O \in \mathcal{N}(1)$ contains a compact subset
$K \subseteq O$ with $m(K) = 0$ and $KK^{-1} \in \mathcal{N}(1)$, proved without invoking the
Classification of Finite Simple Groups. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_isSolvable
    {G : Type*} [Group G] [Group.IsSolvable G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hnd : ¬ DiscreteTopology G) (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) := by
  obtain ⟨U, hUO, hUo, h1U⟩ := mem_nhds_iff.mp hO
  obtain ⟨K, hKU, hKcomp, hKnull, hKdiff⟩ :=
    exists_compact_subset_open_haar_eq_zero_of_profinite_step hnd m hUo h1U
      (fun P Q _ _ _ mQ _ ↦ by
        have _ : Group.IsSolvable P :=
          Group.isSolvable_of_isSolvable_injective (f := SubgroupClass.subtype P)
            Subtype.val_injective
        have _ : Group.IsSolvable Q :=
          Group.isSolvable_of_isSolvable_injective (f := SubgroupClass.subtype Q)
            Subtype.val_injective
        exact exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_isSolvable
          (G := Q) mQ Filter.univ_mem)
  exact ⟨K, hKU.trans hUO, hKcomp, hKnull, hKdiff⟩

/-- **Unconditional commutative locally compact specialization (under standard Lean axioms).**
In any non-discrete locally compact Hausdorff abelian Borel topological group $G$ with Haar measure
$m$, every identity neighborhood $O \in \mathcal{N}(1)$ contains a compact subset $K \subseteq O$
with $m(K) = 0$ and $KK^{-1} \in \mathcal{N}(1)$. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_commGroup
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (hnd : ¬ DiscreteTopology G) (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) :=
  exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_isSolvable hnd m hO

end MainTheoremAssembly

section NonAbelianBenchmarks

private lemma not_isSolvable_pi_perm_fin_five :
    ¬ Group.IsSolvable (ℕ → Equiv.Perm (Fin 5)) := fun hsolv ↦
  Equiv.Perm.not_isSolvable_fin_5 <|
    @Group.isSolvable_of_surjective _ _ _ _
      (Pi.evalMonoidHom (fun _ : ℕ ↦ Equiv.Perm (Fin 5)) 0)
      (Function.surjective_eval 0) hsolv

private lemma nontrivial_perm_fin_five : Nontrivial (Equiv.Perm (Fin 5)) :=
  ⟨⟨1, Equiv.swap 0 1, fun h ↦ by
    have h0 : (1 : Equiv.Perm (Fin 5)) 0 = Equiv.swap 0 1 0 := congrArg (fun σ ↦ σ 0) h
    revert h0; decide⟩⟩

private lemma not_discreteTopology_pi_perm_fin_five :
    ¬ DiscreteTopology (ℕ → Equiv.Perm (Fin 5)) := by
  intro hdisc
  have _ : Nontrivial (Equiv.Perm (Fin 5)) := nontrivial_perm_fin_five
  have _ : Infinite (ℕ → Equiv.Perm (Fin 5)) := Pi.infinite_of_left
  exact Infinite.not_finite (finite_of_compact_of_discrete (X := ℕ → Equiv.Perm (Fin 5)))

/-- **Non-abelian, non-solvable profinite witness ($\prod_{n \in \mathbb{N}} S_5$).**
The infinite direct power `ℕ → Equiv.Perm (Fin 5)` is a non-discrete, non-solvable compact
Hausdorff topological group; equipping it with its Borel $\sigma$-algebra and canonical Haar
measure `Measure.haar`, every identity neighborhood $O$ contains a compact Haar-null subset
$K \subseteq O$ whose difference set $KK^{-1}$ is a neighborhood of $1$. -/
theorem not_isSolvable_and_exists_haar_null_thick_diff_pi_perm_fin_five
    {O : Set (ℕ → Equiv.Perm (Fin 5))}
    (hO : O ∈ 𝓝 (1 : ℕ → Equiv.Perm (Fin 5))) :
    ¬ Group.IsSolvable (ℕ → Equiv.Perm (Fin 5)) ∧
      ¬ DiscreteTopology (ℕ → Equiv.Perm (Fin 5)) ∧
      (let _ : MeasurableSpace (ℕ → Equiv.Perm (Fin 5)) := borel _
       have _ : BorelSpace (ℕ → Equiv.Perm (Fin 5)) := ⟨rfl⟩
       ∃ K ⊆ O, IsCompact K ∧
         (Measure.haar : Measure (ℕ → Equiv.Perm (Fin 5))) K = 0 ∧
         K * K⁻¹ ∈ 𝓝 (1 : ℕ → Equiv.Perm (Fin 5))) := by
  refine ⟨not_isSolvable_pi_perm_fin_five, not_discreteTopology_pi_perm_fin_five, ?_⟩
  let _ : MeasurableSpace (ℕ → Equiv.Perm (Fin 5)) := borel _
  have _ : BorelSpace (ℕ → Equiv.Perm (Fin 5)) := ⟨rfl⟩
  exact exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one
    not_discreteTopology_pi_perm_fin_five Measure.haar hO

/-- **Non-abelian mixed Lie-by-profinite locally compact witness
($\mathrm{Multiplicative}\,\mathbb{R} \times \prod_{n \in \mathbb{N}} S_5$).**
The product `Multiplicative ℝ × (ℕ → Equiv.Perm (Fin 5))` is locally compact, Hausdorff, and
non-discrete, yet is non-solvable, non-compact, not totally disconnected (so outside the profinite
lemma alone), and not a finite-dimensional real Lie group (so outside the Lie lemma alone);
nevertheless every identity neighborhood $O$ contains a compact Haar-null subset $K \subseteq O$
with $KK^{-1} \in \mathcal{N}(1)$. -/
theorem nonabelian_mixed_group_haar_null_thick_diff_witness
    {O : Set (Multiplicative ℝ × (ℕ → Equiv.Perm (Fin 5)))}
    (hO : O ∈ 𝓝 (1 : Multiplicative ℝ × (ℕ → Equiv.Perm (Fin 5)))) :
    let G := Multiplicative ℝ × (ℕ → Equiv.Perm (Fin 5))
    ¬ Group.IsSolvable G ∧
      ¬ CompactSpace G ∧
      ¬ TotallyDisconnectedSpace G ∧
      ¬ TopologicalGroup.IsFiniteDimRealLieGroup G ∧
      ¬ DiscreteTopology G ∧
      (let _ : MeasurableSpace G := borel G
       have _ : BorelSpace G := ⟨rfl⟩
       ∃ K ⊆ O, IsCompact K ∧
         (Measure.haar : Measure G) K = 0 ∧
         K * K⁻¹ ∈ 𝓝 (1 : G)) := by
  let G := Multiplicative ℝ × (ℕ → Equiv.Perm (Fin 5))
  have hnsolv : ¬ Group.IsSolvable G := fun h ↦
    not_isSolvable_pi_perm_fin_five <|
      @Group.isSolvable_of_surjective _ _ _ _
        (MonoidHom.snd (Multiplicative ℝ) (ℕ → Equiv.Perm (Fin 5))) Prod.snd_surjective h
  have hncomp : ¬ CompactSpace G := fun h ↦ by
    have hR : IsCompact (Set.univ : Set ℝ) := by
      have himg := (@isCompact_univ G _ h).image ((continuous_toAdd (X := ℝ)).comp continuous_fst)
      have hsurj : Function.Surjective ((Multiplicative.toAdd : Multiplicative ℝ → ℝ) ∘ Prod.fst
          (β := ℕ → Equiv.Perm (Fin 5))) := Multiplicative.toAdd.surjective.comp Prod.fst_surjective
      rwa [Set.image_univ, hsurj.range_eq] at himg
    exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp hR)
  have hntd : ¬ TotallyDisconnectedSpace G := fun h ↦ by
    let ι : ℝ → G := fun t ↦ (Multiplicative.ofAdd t, 1)
    have hι : Continuous ι := continuous_ofAdd.prodMk continuous_const
    have h1_conn : (1 : ℝ) ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ 0]
      trivial
    have himg : ι 1 ∈ connectedComponent (1 : G) :=
      hι.image_connectedComponent_subset 0 ⟨1, h1_conn, rfl⟩
    rw [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp h (1 : G)] at himg
    have h10 : (1 : ℝ) = 0 :=
      Multiplicative.ofAdd.injective (congrArg Prod.fst (Set.mem_singleton_iff.mp himg))
    norm_num at h10
  have hnlie : ¬ TopologicalGroup.IsFiniteDimRealLieGroup G := fun hLie ↦ by
    obtain ⟨U, hU, htriv⟩ :=
      (TopologicalGroup.hasNoSmallSubgroups_iff G).mp hLie.hasNoSmallSubgroups
    let inr : (ℕ → Equiv.Perm (Fin 5)) →* G :=
      MonoidHom.inr (Multiplicative ℝ) (ℕ → Equiv.Perm (Fin 5))
    have hinr_cont : Continuous inr := continuous_const.prodMk continuous_id
    have hpre : inr ⁻¹' U ∈ 𝓝 (1 : ℕ → Equiv.Perm (Fin 5)) :=
      hinr_cont.continuousAt.preimage_mem_nhds (by simpa [map_one] using hU)
    rw [nhds_pi, Filter.mem_pi'] at hpre
    obtain ⟨I, V, h1V, hpiU⟩ := hpre
    let k : ℕ := I.sup id + 1
    have hk_notMem : k ∉ I := fun hkI ↦ by
      have hle : k ≤ I.sup id := Finset.le_sup (f := id) hkI
      omega
    let Hsub : Subgroup (ℕ → Equiv.Perm (Fin 5)) :=
      { carrier := {f | ∀ i ≠ k, f i = 1}
        one_mem' := fun _ _ ↦ rfl
        mul_mem' := fun ha hb i hik ↦ by simp [ha i hik, hb i hik]
        inv_mem' := fun ha i hik ↦ by simp [ha i hik] }
    have hmap_sub : (Hsub.map inr : Set G) ⊆ U := by
      rintro _ ⟨f, hf, rfl⟩
      exact hpiU fun i hi ↦ by
        have hik : i ≠ k := fun h ↦ hk_notMem (h ▸ hi)
        simpa [hf i hik] using mem_of_mem_nhds (h1V i)
    have hbot : Hsub.map inr = ⊥ := htriv _ hmap_sub
    classical
    let f₀ : ℕ → Equiv.Perm (Fin 5) := Function.update 1 k (Equiv.swap 0 1)
    have hf₀ : f₀ ∈ Hsub := fun i hik ↦
      (Function.update_of_ne hik (Equiv.swap 0 1) (1 : ℕ → Equiv.Perm (Fin 5))).trans rfl
    have hinr1 : inr f₀ = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem inr hf₀)
    have hf₀1 : f₀ = 1 := congrArg Prod.snd hinr1
    have hswap : Equiv.swap (0 : Fin 5) 1 = 1 := by
      have hk : f₀ k = 1 := congrFun hf₀1 k
      rwa [show f₀ k = Equiv.swap (0 : Fin 5) 1 from Function.update_self k _ 1] at hk
    have h01 : Equiv.swap (0 : Fin 5) 1 0 = (1 : Equiv.Perm (Fin 5)) 0 :=
      congrArg (fun σ ↦ σ 0) hswap
    revert h01; decide
  have hnd : ¬ DiscreteTopology G := fun hdisc ↦ by
    apply not_discreteTopology_pi_perm_fin_five
    rw [discreteTopology_iff_isOpen_singleton_one]
    have hpre : ((MonoidHom.inr (Multiplicative ℝ) (ℕ → Equiv.Perm (Fin 5))) ⁻¹'
        ({(1 : G)} : Set G)) = {(1 : ℕ → Equiv.Perm (Fin 5))} := by
      ext f
      simp [Prod.ext_iff]
    rw [← hpre]
    have h1_open : IsOpen ({(1 : G)} : Set G) := @isOpen_discrete G _ hdisc {(1 : G)}
    exact h1_open.preimage (continuous_const.prodMk continuous_id)
  refine ⟨hnsolv, hncomp, hntd, hnlie, hnd, ?_⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  exact exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one hnd Measure.haar hO

end NonAbelianBenchmarks

end MeasureTheory
