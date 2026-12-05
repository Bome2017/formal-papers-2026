module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_14980.ConeDuality
public import Papers.arxiv_2608_14980.SoftIntersectionPrinciple

import TauCeti.Topology.OmegaLimit

/-!
# Limit-Set Dichotomy and the Intersection Principle for the Birkhoff Center

This module formalizes Subsections 4.3 (`\label{s3.3}`) and 4.4 (`\label{s3.4}`) of
`arXiv:2608.14980v1` inside `Papers.«arxiv-2608.14980»`:

* `IsHomogeneousSDPSystem.omegaLimitPt_disjoint_chronologicalBoundary_sdiff`:
  for any $x, y \in \mathcal{R}(\varphi)$, $\omega_\varphi(y) \cap (\partial I^+(x) \setminus \{x\})
  = \emptyset$ and $\omega_\varphi(y) \cap (\partial I^-(x) \setminus \{x\}) = \emptyset$
  (strictly generalizing Proposition `\ref{sep_n_1}`).
* `IsHomogeneousSDPSystem.omegaLimitPt_disjoint_chronologicalBoundary_of_mem_self`:
  if $x \in I^+(x) \cup I^-(x)$, then $\omega_\varphi(y) \cap \partial I^+(x) = \emptyset$ and
  $\omega_\varphi(y) \cap \partial I^-(x) = \emptyset$ (generalizing Proposition `\ref{sep_n_2}`).
* `IsHomogeneousSDPSystem.omegaLimitPt_subset_chronologicalFuture_of_notMem` and
  `IsHomogeneousSDPSystem.omegaLimitPt_subset_chronologicalPast_of_notMem`: Corollary `\ref{absorb}`
  (absorption of $\omega_\varphi(y)$ into $I^\pm(x)$).
* `IsHomogeneousSDPSystem.omegaLimitPt_dichotomy`: Lemma `\ref{limit_set_dichotomy}` (for any
  $x, y \in \mathcal{R}(\varphi)$, $\omega_\varphi(x)$ and $\omega_\varphi(y)$ are either pairwise
  strongly ordered or pairwise unordered).
* `IsHomogeneousSDPSystem.birkhoffCenter_inter_chronologicalBoundary`: Lemma `\ref{endpoint}`
  (the intersection principle for $\mathcal{B}(\varphi)$ on $\partial I^+(x) \cup \partial I^-(x)$).

## Main declarations

* `IsHomogeneousSDPSystem.omegaLimitPt_disjoint_chronologicalBoundary_sdiff`.
* `IsHomogeneousSDPSystem.omegaLimitPt_disjoint_chronologicalBoundary_of_mem_self`.
* `IsHomogeneousSDPSystem.omegaLimitPt_subset_chronologicalFuture_of_notMem`.
* `IsHomogeneousSDPSystem.omegaLimitPt_subset_chronologicalPast_of_notMem`.
* `IsHomogeneousSDPSystem.omegaLimitPt_dichotomy`.
* `IsHomogeneousSDPSystem.birkhoffCenter_inter_chronologicalBoundary`.

## Source correspondence

* `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`), Subsections 4.3–4.4 (`\label{s3.3}`–`\label{s3.4}`):
  * Proposition `\ref{sep_n_1}`:
    `IsHomogeneousSDPSystem.omegaLimitPt_disjoint_chronologicalBoundary_sdiff`.
  * Proposition `\ref{sep_n_2}`:
    `IsHomogeneousSDPSystem.omegaLimitPt_disjoint_chronologicalBoundary_of_mem_self`.
  * Corollary `\ref{absorb}`:
    `IsHomogeneousSDPSystem.omegaLimitPt_subset_chronologicalFuture_of_notMem`,
    `IsHomogeneousSDPSystem.omegaLimitPt_subset_chronologicalPast_of_notMem`.
  * Lemma `\ref{limit_set_dichotomy}`: `IsHomogeneousSDPSystem.omegaLimitPt_dichotomy`.
  * Lemma `\ref{endpoint}`: `IsHomogeneousSDPSystem.birkhoffCenter_inter_chronologicalBoundary`.
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

section SymmHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma arePairwiseStronglyConalOrdered_symm {C : ConeField I M} {U V : Set M}
    (h : ArePairwiseStronglyConalOrdered C U V) :
    ArePairwiseStronglyConalOrdered C V U := fun _ _ hy hx hne ↦
  (h hx hy hne.symm).symm

private lemma arePairwiseConalUnordered_symm {C : ConeField I M} {U V : Set M}
    (h : ArePairwiseConalUnordered C U V) :
    ArePairwiseConalUnordered C V U := fun _ _ hy hx hne ↦
  (h hx hy hne.symm).symm

end SymmHelpers

namespace IsHomogeneousSDPSystem

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G} [I_G.Boundaryless]
  {G : Type*} [Group G] [PseudoMetricSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G]
  [ConnectedSpace G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I_G g)] [IsRiemannianManifold I_G G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction G M] [ContMDiffSMul I_G I ∞ G M] [MulAction.IsPretransitive G M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {C : ConeField I M} {φ : Flow ℝ M}

section Helpers

private lemma disjoint_recurrentSet_chronologicalFutureBoundary_sdiff
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {p : M} (hp : p ∈ recurrentSet φ) :
    Disjoint (recurrentSet φ) (chronologicalFutureBoundary C p \ {p}) := by
  rw [disjoint_left]
  intro z hz ⟨hz_bd, hzp⟩
  rcases hs.mem_chronological_self_dichotomy p with hp_int | hp_bd
  · have hmem : z ∈ recurrentSet φ ∩
        (chronologicalFutureBoundary C p ∪ chronologicalPastBoundary C p) :=
      ⟨hz, Or.inl hz_bd⟩
    rw [(hs.recurrentSet_inter_chronologicalBoundary hp).2 (Or.inl hp_int.1)] at hmem
    exact hmem
  · have hmem : z ∈ recurrentSet φ ∩
        (chronologicalFutureBoundary C p ∪ chronologicalPastBoundary C p) :=
      ⟨hz, Or.inl hz_bd⟩
    rw [(hs.recurrentSet_inter_chronologicalBoundary hp).1 (Or.inl hp_bd.1)] at hmem
    exact hzp hmem

private lemma omegaLimitPt_both_conalSLe_of_not_unordered
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ)
    (hun : ¬ IsConalUnorderedSet C (φ.omegaLimitPt x)) :
    ∀ ⦃y₁ y₂ : M⦄, y₁ ∈ φ.omegaLimitPt x → y₂ ∈ φ.omegaLimitPt x → y₁ ≠ y₂ → ConalSLe C y₁ y₂ := by
  rw [isConalUnorderedSet_iff] at hun
  push Not at hun
  obtain ⟨a, b, ha, hb, hab_ne, hab_ord⟩ := hun
  have hab_lt : ConalLt C a b ∨ ConalLt C b a := by
    by_cases h1 : ConalLe C a b
    · exact Or.inl ⟨h1, hab_ne⟩
    · exact Or.inr ⟨hab_ord h1, hab_ne.symm⟩
  have h1_sle : ConalSLe C (φ 1 a) (φ 1 b) ∨ ConalSLe C (φ 1 b) (φ 1 a) :=
    hab_lt.imp (fun h ↦ hs.conalSLe_flow h zero_lt_one)
      (fun h ↦ hs.conalSLe_flow h zero_lt_one)
  have h1_ne : φ 1 a ≠ φ 1 b := (φ.toHomeomorph 1).injective.ne hab_ne
  obtain ⟨S₁, S₂, hS₁_open, hS₂_open, haS₁, hbS₂, hdisj⟩ := t2_separation h1_ne
  have h_pos_ord : ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ ≠ t₂ ∧ φ t₁ x ≠ φ t₂ x ∧
      (ConalLe C (φ t₁ x) (φ t₂ x) ∨ ConalLe C (φ t₂ x) (φ t₁ x)) := by
    have h1a_om : φ 1 a ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x 1 ha
    have h1b_om : φ 1 b ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x 1 hb
    rcases h1_sle with h | h
    · obtain ⟨U, V, hU, hV, haU, hbV, hsub⟩ :=
        exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous h
      obtain ⟨t₁, ht₁_ge, ht₁_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1a_om)
          (U ∩ S₁) ((hU.inter hS₁_open).mem_nhds ⟨haU, haS₁⟩)) (0 : ℝ)
      obtain ⟨t₂, ht₂_ge, ht₂_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1b_om)
          (V ∩ S₂) ((hV.inter hS₂_open).mem_nhds ⟨hbV, hbS₂⟩)) (t₁ + 1)
      have hne_pt : φ t₁ x ≠ φ t₂ x :=
        fun heq ↦ disjoint_left.mp hdisj ht₁_mem.2 (heq ▸ ht₂_mem.2)
      exact ⟨t₁, t₂, ht₁_ge, by linarith, by linarith, hne_pt,
        Or.inl (hsub (φ t₁ x) ht₁_mem.1 (φ t₂ x) ht₂_mem.1).conalLe⟩
    · obtain ⟨U, V, hU, hV, hbU, haV, hsub⟩ :=
        exists_nhds_conalSLe_of_conalSLe hs.hSolid hs.isContinuous h
      obtain ⟨t₂, ht₂_ge, ht₂_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1b_om)
          (U ∩ S₂) ((hU.inter hS₂_open).mem_nhds ⟨hbU, hbS₂⟩)) (0 : ℝ)
      obtain ⟨t₁, ht₁_ge, ht₁_mem⟩ := frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp h1a_om)
          (V ∩ S₁) ((hV.inter hS₁_open).mem_nhds ⟨haV, haS₁⟩)) (t₂ + 1)
      have hne_pt : φ t₁ x ≠ φ t₂ x :=
        fun heq ↦ disjoint_left.mp hdisj ht₁_mem.2 (heq ▸ ht₂_mem.2)
      exact ⟨t₁, t₂, by linarith, ht₂_ge, by linarith, hne_pt,
        Or.inr (hsub (φ t₂ x) ht₂_mem.1 (φ t₁ x) ht₁_mem.1).conalLe⟩
  obtain ⟨t₁, t₂, _, _, ht_ne, hne_pt, h_le_t⟩ := h_pos_ord
  have hmutual : ∀ y₁ ∈ φ.omegaLimitPt x, ∀ y₂ ∈ φ.omegaLimitPt x, ConalLe C y₁ y₂ := by
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have ht1_rec : φ t₁ x ∈ recurrentSet φ := (isRecurrentPt_apply_iff φ t₁ x).mpr hx
      have hT_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
      have h_pseudo : ConalLt C (φ t₁ x) (φ (t₂ - t₁) (φ t₁ x)) ∨
          ConalLt C (φ (t₂ - t₁) (φ t₁ x)) (φ t₁ x) := by
        rw [← φ.map_add, sub_add_cancel]
        rcases h_le_t with h12 | h21
        · exact Or.inl ⟨h12, hne_pt⟩
        · exact Or.inr ⟨h21, hne_pt.symm⟩
      have hmut := hs.omegaLimitPt_mutual_conalLe_of_pseudoordered ht1_rec hT_pos h_pseudo
      simpa [φ.omegaLimitPt_apply] using hmut
    · have ht2_rec : φ t₂ x ∈ recurrentSet φ := (isRecurrentPt_apply_iff φ t₂ x).mpr hx
      have hT_pos : 0 < t₁ - t₂ := sub_pos.mpr hgt
      have h_pseudo : ConalLt C (φ t₂ x) (φ (t₁ - t₂) (φ t₂ x)) ∨
          ConalLt C (φ (t₁ - t₂) (φ t₂ x)) (φ t₂ x) := by
        rw [← φ.map_add, sub_add_cancel]
        rcases h_le_t with h12 | h21
        · exact Or.inr ⟨h12, hne_pt⟩
        · exact Or.inl ⟨h21, hne_pt.symm⟩
      have hmut := hs.omegaLimitPt_mutual_conalLe_of_pseudoordered ht2_rec hT_pos h_pseudo
      simpa [φ.omegaLimitPt_apply] using hmut
  intro y₁ y₂ hy₁ hy₂ hne
  have hm1_y₁ : φ (-1 : ℝ) y₁ ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x (-1) hy₁
  have hm1_y₂ : φ (-1 : ℝ) y₂ ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x (-1) hy₂
  have hm1_ne : φ (-1 : ℝ) y₁ ≠ φ (-1 : ℝ) y₂ := (φ.toHomeomorph (-1)).injective.ne hne
  have hsle : ConalSLe C y₁ y₂ := by
    have h := hs.conalSLe_flow ⟨hmutual _ hm1_y₁ _ hm1_y₂, hm1_ne⟩ zero_lt_one
    simpa [← φ.map_add, add_neg_cancel, φ.map_zero_apply] using h
  exact hsle

private lemma tendsto_flow_zero (φ : Flow ℝ M) (p : M) :
    Tendsto (fun s : ℝ ↦ φ s p) (𝓝 0) (𝓝 p) := by
  have h := (φ.continuous continuous_id (continuous_const (y := p))).continuousAt (x := (0 : ℝ))
  simpa [φ.map_zero_apply] using h.tendsto

private lemma tendsto_flow_neg_zero (φ : Flow ℝ M) (p : M) :
    Tendsto (fun s : ℝ ↦ φ (-s) p) (𝓝 0) (𝓝 p) := by
  have h := (φ.continuous continuous_id.neg
    (continuous_const (y := p))).continuousAt (x := (0 : ℝ))
  simpa [φ.map_zero_apply] using h.tendsto

private lemma exists_mem_posSemiorbit_mem_open {S : Set M} (hS : IsOpen S) {y q : M}
    (hq : q ∈ φ.omegaLimitPt y) (hqS : q ∈ S) :
    ∃ z ∈ posSemiorbit φ y, z ∈ S := by
  have hfreq := mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp hq)
    S (hS.mem_nhds hqS)
  obtain ⟨t, ht0, htS⟩ := frequently_atTop.mp hfreq (0 : ℝ)
  exact ⟨φ t y, ⟨t, ht0, rfl⟩, htS⟩

private lemma exists_mem_ne_of_isConnected_nontrivial {S U : Set M}
    (hS_conn : IsConnected S) (hS_nt : S.Nontrivial) (hU : IsOpen U) {a : M}
    (haS : a ∈ S) (haU : a ∈ U) :
    ∃ b ∈ S, b ≠ a ∧ b ∈ U := by
  by_contra hnone
  push Not at hnone
  obtain ⟨u, huS, v, hvS, huv⟩ := hS_nt
  have hne_pair : (S ∩ ({a}ᶜ : Set M)).Nonempty := by
    by_cases hua : u = a
    · exact ⟨v, hvS, fun h ↦ huv (hua.trans (mem_singleton_iff.mp h).symm)⟩
    · exact ⟨u, huS, hua⟩
  have hsub : S ⊆ U ∪ {a}ᶜ := fun z _ ↦ by
    by_cases hza : z = a
    · exact Or.inl (hza ▸ haU)
    · exact Or.inr hza
  have hdisj : S ∩ (U ∩ {a}ᶜ) = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_and]
    intro hzS hzU hza
    exact hnone z hzS hza hzU
  obtain ⟨z, hz⟩ := hS_conn.isPreconnected U {a}ᶜ hU isClosed_singleton.isOpen_compl hsub
    ⟨a, haS, haU⟩ hne_pair
  rw [hdisj] at hz
  exact hz

private lemma notMem_omegaLimitPt_of_mem_posSemiorbit {x y : M}
    (hx : x ∈ recurrentSet φ) (hx_not : x ∉ φ.omegaLimitPt y)
    {u : M} (hu : u ∈ posSemiorbit φ x) :
    u ∉ φ.omegaLimitPt y := by
  intro hu_om
  rcases hu with ⟨t, _, rfl⟩
  have hsub := omegaLimitPt_subset_of_mem_of_isClosed_of_isInvariant φ
    (φ.isClosed_omegaLimitPt y) (φ.isInvariant_omegaLimitPt y) hu_om
  have hx_in : x ∈ φ.omegaLimitPt (φ t x) := by
    rw [Flow.omegaLimitPt_apply]
    exact hx
  exact hx_not (hsub hx_in)

end Helpers

/-! ### 1. Disjointness of $\omega$-limit sets from chronological boundaries and absorption -/

section Subsec4_3_Separation

private lemma omegaLimitPt_disjoint_chronologicalFutureBoundary_sdiff_aux
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ) :
    Disjoint (φ.omegaLimitPt y) (chronologicalFutureBoundary C x \ {x}) := by
  rw [disjoint_left]
  intro y₀ hy₀_om ⟨hy₀_bd, hy₀_notx⟩
  have hy₀_ne : y₀ ≠ x := hy₀_notx
  by_cases hx_om : x ∈ φ.omegaLimitPt y
  · have hun_not : ¬ IsConalUnorderedSet C (φ.omegaLimitPt y) := by
      intro hun
      have hca : ConalLe C x y₀ := closure_chronologicalFuture_subset_causalFuture
        hs.hQuasiClosed x hy₀_bd.1
      exact (hun hx_om hy₀_om hy₀_ne.symm).1 hca
    have hsle :=
      omegaLimitPt_both_conalSLe_of_not_unordered hs hy hun_not hx_om hy₀_om hy₀_ne.symm
    exact hy₀_bd.2 hsle
  · by_cases hne_fut : (φ.omegaLimitPt y ∩ chronologicalFuture C x).Nonempty
    · obtain ⟨y₁, hy₁_om, hy₁_fut⟩ := hne_fut
      have hev := tendsto_mem_chronologicalFuture hs.hSolid
        hs.isContinuous.isLowerSemicontinuous
        (tendsto_flow_neg_zero φ x) (tendsto_flow_neg_zero φ y₁) hy₁_fut
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
      let τ : ℝ := r / 2
      have hτ_pos : 0 < τ := half_pos hr
      have hτ_ball : τ ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
        exact half_lt_self hr
      have hm1 : φ (-τ) y₁ ∈ chronologicalFuture C (φ (-τ) x) := hr_sub hτ_ball
      have hm0 : φ (-τ) y₀ ∉ closure (chronologicalFuture C (φ (-τ) x)) :=
        hs.flow_neg_notMem_closure_chronologicalFuture hy₀_bd.2 hy₀_ne hτ_pos
      have hm1_om : φ (-τ) y₁ ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y (-τ) hy₁_om
      have hm0_om : φ (-τ) y₀ ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y (-τ) hy₀_om
      obtain ⟨z₁, hz₁_pos, hz₁_fut⟩ := exists_mem_posSemiorbit_mem_open
        (hs.isOpen_chronologicalFuture (φ (-τ) x)) hm1_om hm1
      obtain ⟨z₀, hz₀_pos, hz₀_not⟩ := exists_mem_posSemiorbit_mem_open
        isClosed_closure.isOpen_compl hm0_om hm0
      obtain ⟨z, hz_pos, hz_fr⟩ := isConnected_exists_mem_frontier_of_nonempty_inter
        (isConnected_posSemiorbit φ y) (hs.isOpen_chronologicalFuture (φ (-τ) x))
        ⟨z₁, hz₁_pos, hz₁_fut⟩ ⟨z₀, hz₀_pos, hz₀_not⟩
      have hz_rec : z ∈ recurrentSet φ :=
        posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hy hz_pos
      have hx_τ_rec : φ (-τ) x ∈ recurrentSet φ := isInvariant_recurrentSet φ (-τ) hx
      have hzne : z ≠ φ (-τ) x := by
        intro heq
        have hxτ_om : φ (-τ) x ∈ φ.omegaLimitPt y := by
          rw [← heq]
          exact fullOrbit_subset_omegaLimitPt_of_isRecurrentPt φ hy
            ⟨hz_pos.choose, hz_pos.choose_spec.2⟩
        exact hx_om (by simpa [← φ.map_add, add_neg_cancel, φ.map_zero_apply] using
          φ.isInvariant_omegaLimitPt y τ hxτ_om)
      exact disjoint_left.mp (disjoint_recurrentSet_chronologicalFutureBoundary_sdiff hs hx_τ_rec)
        hz_rec ⟨hz_fr, hzne⟩
    · by_cases hsub_cl : φ.omegaLimitPt y ⊆ closure (chronologicalFuture C x)
      · rw [not_nonempty_iff_eq_empty] at hne_fut
        have hy_om : y ∈ φ.omegaLimitPt y := hy
        have hy_not_fut : y ∉ chronologicalFuture C x := by
          intro hy_fut
          have : y ∈ φ.omegaLimitPt y ∩ chronologicalFuture C x := ⟨hy_om, hy_fut⟩
          rw [hne_fut] at this
          exact this
        have hy_ne : y ≠ x := fun heq ↦ hx_om (heq ▸ hy_om)
        exact disjoint_left.mp (disjoint_recurrentSet_chronologicalFutureBoundary_sdiff hs hx)
          hy ⟨⟨hsub_cl hy_om, hy_not_fut⟩, hy_ne⟩
      · rw [not_subset] at hsub_cl
        obtain ⟨y₂, hy₂_om, hy₂_not⟩ := hsub_cl
        let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
        have hev := hs.hChronoCont.tendsto_notMem_closure_chronologicalFuture
          (tendsto_flow_zero φ x) (tendsto_flow_zero φ y₂) hy₂_not
        obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
        let τ : ℝ := r / 2
        have hτ_pos : 0 < τ := half_pos hr
        have hτ_ball : τ ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
          exact half_lt_self hr
        have hp2 : φ τ y₂ ∉ closure (chronologicalFuture C (φ τ x)) := hr_sub hτ_ball
        have hp0 : φ τ y₀ ∈ chronologicalFuture C (φ τ x) :=
          conalSLe_apply_of_mem_closure_chronologicalFuture hs.hSolid hs.isContinuous
            hs.hQuasiClosed hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hy₀_bd.1 hy₀_ne hτ_pos
        have hp2_om : φ τ y₂ ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y τ hy₂_om
        have hp0_om : φ τ y₀ ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y τ hy₀_om
        obtain ⟨z₀, hz₀_pos, hz₀_fut⟩ := exists_mem_posSemiorbit_mem_open
          (hs.isOpen_chronologicalFuture (φ τ x)) hp0_om hp0
        obtain ⟨z₂, hz₂_pos, hz₂_not⟩ := exists_mem_posSemiorbit_mem_open
          isClosed_closure.isOpen_compl hp2_om hp2
        obtain ⟨z', hz'_pos, hz'_fr⟩ := isConnected_exists_mem_frontier_of_nonempty_inter
          (isConnected_posSemiorbit φ y) (hs.isOpen_chronologicalFuture (φ τ x))
          ⟨z₀, hz₀_pos, hz₀_fut⟩ ⟨z₂, hz₂_pos, hz₂_not⟩
        have hz'_rec : z' ∈ recurrentSet φ :=
          posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hy hz'_pos
        have hx_τ_rec : φ τ x ∈ recurrentSet φ := isInvariant_recurrentSet φ τ hx
        have hzne : z' ≠ φ τ x := by
          intro heq
          have hxτ_om : φ τ x ∈ φ.omegaLimitPt y := by
            rw [← heq]
            exact fullOrbit_subset_omegaLimitPt_of_isRecurrentPt φ hy
              ⟨hz'_pos.choose, hz'_pos.choose_spec.2⟩
          exact hx_om (by simpa [← φ.map_add, neg_add_cancel, φ.map_zero_apply] using
            φ.isInvariant_omegaLimitPt y (-τ) hxτ_om)
        exact disjoint_left.mp (disjoint_recurrentSet_chronologicalFutureBoundary_sdiff hs hx_τ_rec)
          hz'_rec ⟨hz'_fr, hzne⟩

/-- **Proposition `\ref{sep_n_1}`** (generalized): for any $x, y \in \mathcal{R}(\varphi)$,
$\omega_\varphi(y) \cap (\partial I^+(x) \setminus \{x\}) = \emptyset$ and
$\omega_\varphi(y) \cap (\partial I^-(x) \setminus \{x\}) = \emptyset$.

This drops the redundant hypothesis $x \in \partial I^+(x) \cup \partial I^-(x)$ (since
$x \in I^+(x) \cup I^-(x)$ forces $\partial I^\pm(x) = \emptyset$), strictly generalizing
Proposition `\ref{sep_n_1}`. -/
theorem omegaLimitPt_disjoint_chronologicalBoundary_sdiff
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ) :
    Disjoint (φ.omegaLimitPt y) (chronologicalFutureBoundary C x \ {x}) ∧
      Disjoint (φ.omegaLimitPt y) (chronologicalPastBoundary C x \ {x}) := by
  refine ⟨omegaLimitPt_disjoint_chronologicalFutureBoundary_sdiff_aux hs hx hy, ?_⟩
  have h := omegaLimitPt_disjoint_chronologicalFutureBoundary_sdiff_aux hs.negConeField hx hy
  simpa using h

/-- **Proposition `\ref{sep_n_2}`** (generalized): if $x \in I^+(x) \cup I^-(x)$, then
$\omega_\varphi(y) \cap \partial I^+(x) = \emptyset$ and
$\omega_\varphi(y) \cap \partial I^-(x) = \emptyset$ for all $y : M$. -/
theorem omegaLimitPt_disjoint_chronologicalBoundary_of_mem_self
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M}
    (hx_int : x ∈ chronologicalFuture C x ∪ chronologicalPast C x) (y : M) :
    Disjoint (φ.omegaLimitPt y) (chronologicalFutureBoundary C x) ∧
      Disjoint (φ.omegaLimitPt y) (chronologicalPastBoundary C x) := by
  obtain ⟨hf_empty, hp_empty⟩ := hs.chronologicalBoundary_eq_empty_of_mem_self hx_int
  simp [hf_empty, hp_empty]

/-- **Corollary `\ref{absorb}` (future)**: if $x, y \in \mathcal{R}(\varphi)$ satisfy
$x \notin \omega_\varphi(y)$ and $\omega_\varphi(y) \cap I^+(x) \ne \emptyset$, then
$\omega_\varphi(y) \subseteq I^+(x)$. -/
theorem omegaLimitPt_subset_chronologicalFuture_of_notMem
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hx_not : x ∉ φ.omegaLimitPt y)
    (hne : (φ.omegaLimitPt y ∩ chronologicalFuture C x).Nonempty) :
    φ.omegaLimitPt y ⊆ chronologicalFuture C x := by
  intro w hw_om
  by_contra hw_not
  have hdisj := (hs.omegaLimitPt_disjoint_chronologicalBoundary_sdiff hx hy).1
  by_cases hw_cl : w ∈ closure (chronologicalFuture C x)
  · have hw_ne : w ≠ x := fun heq ↦ hx_not (heq ▸ hw_om)
    exact disjoint_left.mp hdisj hw_om ⟨⟨hw_cl, hw_not⟩, hw_ne⟩
  · have hconn : IsConnected (φ.omegaLimitPt y) :=
      isConnected_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit y)
    obtain ⟨z, hz_om, hz_bd⟩ := isConnected_exists_mem_frontier_of_nonempty_inter
      hconn (hs.isOpen_chronologicalFuture x) hne ⟨w, hw_om, hw_cl⟩
    have hz_ne : z ≠ x := fun heq ↦ hx_not (heq ▸ hz_om)
    exact disjoint_left.mp hdisj hz_om ⟨hz_bd, hz_ne⟩

/-- **Corollary `\ref{absorb}` (past)**: if $x, y \in \mathcal{R}(\varphi)$ satisfy
$x \notin \omega_\varphi(y)$ and $\omega_\varphi(y) \cap I^-(x) \ne \emptyset$, then
$\omega_\varphi(y) \subseteq I^-(x)$. -/
theorem omegaLimitPt_subset_chronologicalPast_of_notMem
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hx_not : x ∉ φ.omegaLimitPt y)
    (hne : (φ.omegaLimitPt y ∩ chronologicalPast C x).Nonempty) :
    φ.omegaLimitPt y ⊆ chronologicalPast C x := by
  have h := hs.negConeField.omegaLimitPt_subset_chronologicalFuture_of_notMem
    hx hy hx_not (by simpa using hne)
  simpa using h

end Subsec4_3_Separation

/-! ### 2. Lemma `\ref{limit_set_dichotomy}` (Limit-Set Dichotomy for Recurrent Points) -/

section Subsec4_3_Dichotomy

private lemma omegaLimitPt_dichotomy_stationary
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ) (hstat : φ.IsStationaryPt x) :
    ArePairwiseStronglyConalOrdered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) ∨
      ArePairwiseConalUnordered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) := by
  have hox : φ.omegaLimitPt x = {x} :=
    (omegaLimitPt_eq_singleton_iff_isStationaryPt φ hx).mpr hstat
  rw [hox]
  by_cases hx_om : x ∈ φ.omegaLimitPt y
  · rcases hs.omegaLimitPt_stronglyOrdered_or_unordered hy with hstr | hun
    · left
      intro p q hp hq hpq
      rw [mem_singleton_iff] at hp
      exact hstr (hp ▸ hx_om) hq hpq
    · right
      intro p q hp hq hpq
      rw [mem_singleton_iff] at hp
      exact hun (hp ▸ hx_om) hq hpq
  · by_cases hfut : (φ.omegaLimitPt y ∩ chronologicalFuture C x).Nonempty
    · left
      have hsub := hs.omegaLimitPt_subset_chronologicalFuture_of_notMem hx hy hx_om hfut
      intro p q hp hq _
      rw [mem_singleton_iff] at hp
      exact Or.inl (hp ▸ hsub hq)
    · by_cases hpast : (φ.omegaLimitPt y ∩ chronologicalPast C x).Nonempty
      · left
        have hsub := hs.omegaLimitPt_subset_chronologicalPast_of_notMem hx hy hx_om hpast
        intro p q hp hq _
        rw [mem_singleton_iff] at hp
        exact Or.inr (hp ▸ hsub hq)
      · right
        intro p q hp hq hpq
        rw [mem_singleton_iff] at hp
        subst p
        constructor <;> intro hle
        · have hsle : ConalSLe C (φ 1 x) (φ 1 q) := hs.conalSLe_flow ⟨hle, hpq⟩ zero_lt_one
          rw [hstat 1] at hsle
          exact hfut ⟨φ 1 q, φ.isInvariant_omegaLimitPt y 1 hq, hsle⟩
        · have hsle : ConalSLe C (φ 1 q) (φ 1 x) :=
            hs.conalSLe_flow ⟨hle, hpq.symm⟩ zero_lt_one
          rw [hstat 1] at hsle
          exact hpast ⟨φ 1 q, φ.isInvariant_omegaLimitPt y 1 hq, hsle⟩

private lemma isStronglyConalOrderedSet_omegaLimitPt_of_inter
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y a : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hx_ns : ¬ φ.IsStationaryPt x) (hy_ns : ¬ φ.IsStationaryPt y)
    (hax : a ∈ φ.omegaLimitPt x) (hay : a ∈ φ.omegaLimitPt y)
    (hx_not : x ∉ φ.omegaLimitPt y)
    (hstr_x : IsStronglyConalOrderedSet C (φ.omegaLimitPt x)) :
    IsStronglyConalOrderedSet C (φ.omegaLimitPt y) := by
  rcases hs.omegaLimitPt_stronglyOrdered_or_unordered hy with hstr | hun
  · exact hstr
  · exfalso
    have hconn_x : IsConnected (φ.omegaLimitPt x) :=
      isConnected_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit x)
    have hnt_x : (φ.omegaLimitPt x).Nontrivial :=
      nontrivial_omegaLimitPt_of_not_isStationaryPt φ hx hx_ns
    have hnt_y : (φ.omegaLimitPt y).Nontrivial :=
      nontrivial_omegaLimitPt_of_not_isStationaryPt φ hy hy_ns
    obtain ⟨u, hu, v, hv, huv⟩ := hnt_y
    obtain ⟨y₁, hy₁_om, hy₁_ne⟩ : ∃ y₁ ∈ φ.omegaLimitPt y, y₁ ≠ a := by
      by_cases hua : u = a
      · exact ⟨v, hv, fun h ↦ huv (hua.trans h.symm)⟩
      · exact ⟨u, hu, hua⟩
    have hun_ay₁ := hun hay hy₁_om hy₁_ne.symm
    have ha_not_f : a ∉ closure (chronologicalFuture C y₁) := fun h ↦
      hun_ay₁.2 (closure_chronologicalFuture_subset_causalFuture hs.hQuasiClosed y₁ h)
    have ha_not_p : a ∉ closure (chronologicalPast C y₁) := fun h ↦
      hun_ay₁.1 (closure_chronologicalPast_subset_causalPast hs.hQuasiClosed y₁ h)
    let U : Set M :=
      (closure (chronologicalFuture C y₁))ᶜ ∩ (closure (chronologicalPast C y₁))ᶜ
    have hU_open : IsOpen U := isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl
    obtain ⟨x₁, hx₁_om, hx₁_ne, hx₁_U⟩ :=
      exists_mem_ne_of_isConnected_nontrivial hconn_x hnt_x hU_open hax ⟨ha_not_f, ha_not_p⟩
    have hx₁_ord : x₁ ∈ chronologicalFuture C a ∪ chronologicalPast C a :=
      hstr_x hax hx₁_om hx₁_ne.symm
    let V : Set M := (chronologicalFuture C a ∪ chronologicalPast C a) ∩ U
    have hV_open : IsOpen V :=
      ((hs.isOpen_chronologicalFuture a).union (hs.isOpen_chronologicalPast a)).inter hU_open
    obtain ⟨x_τ, hxτ_pos, hxτ_ord, hxτ_U⟩ :=
      exists_mem_posSemiorbit_mem_open hV_open hx₁_om ⟨hx₁_ord, hx₁_U⟩
    have hxτ_rec : x_τ ∈ recurrentSet φ :=
      posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hx hxτ_pos
    have hxτ_not : x_τ ∉ φ.omegaLimitPt y :=
      notMem_omegaLimitPt_of_mem_posSemiorbit hx hx_not hxτ_pos
    have hy₁_in : y₁ ∈ chronologicalFuture C x_τ ∪ chronologicalPast C x_τ := by
      rcases hxτ_ord with ha_f | ha_p
      · have hsub := hs.omegaLimitPt_subset_chronologicalPast_of_notMem hxτ_rec hy hxτ_not
          ⟨a, hay, ha_f⟩
        exact Or.inr (hsub hy₁_om)
      · have hsub := hs.omegaLimitPt_subset_chronologicalFuture_of_notMem hxτ_rec hy hxτ_not
          ⟨a, hay, ha_p⟩
        exact Or.inl (hsub hy₁_om)
    rcases hy₁_in with hy₁_f | hy₁_p
    · exact hxτ_U.2 (subset_closure hy₁_f)
    · exact hxτ_U.1 (subset_closure hy₁_p)

private lemma omegaLimitPt_dichotomy_inter_stronglyOrdered
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y a : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hax : a ∈ φ.omegaLimitPt x) (hay : a ∈ φ.omegaLimitPt y)
    (hy_not : y ∉ φ.omegaLimitPt x)
    (hstr_x : IsStronglyConalOrderedSet C (φ.omegaLimitPt x))
    (hstr_y : IsStronglyConalOrderedSet C (φ.omegaLimitPt y)) :
    ArePairwiseStronglyConalOrdered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  intro p q hp hq hpq
  by_cases hqx : q ∈ φ.omegaLimitPt x
  · exact hstr_x hp hqx hpq
  · by_contra hnot
    rw [areStronglyConalOrdered_iff, not_or] at hnot
    let p' : M := φ (-1 : ℝ) p
    let q' : M := φ (-1 : ℝ) q
    have hp'_om : p' ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x (-1) hp
    have hq'_om : q' ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y (-1) hq
    have hq'_not_x : q' ∉ φ.omegaLimitPt x := fun h ↦
      hqx (by simpa [q', ← φ.map_add, add_neg_cancel, φ.map_zero_apply] using
        φ.isInvariant_omegaLimitPt x 1 h)
    have hq'_ne_a : q' ≠ a := fun h ↦ hq'_not_x (h ▸ hax)
    have ha_ord_q' : a ∈ chronologicalFuture C q' ∪ chronologicalPast C q' :=
      hstr_y hq'_om hay hq'_ne_a
    have hp'_not_cl : p' ∉ closure (chronologicalFuture C q' ∪ chronologicalPast C q') :=
      hs.flow_neg_notMem_closure_union (by simpa [not_or] using hnot.symm) hpq zero_lt_one
    rw [closure_union, mem_union, not_or] at hp'_not_cl
    obtain ⟨U₁, hU₁, ha_ord_nhds⟩ : ∃ U ∈ 𝓝 q', ∀ v ∈ U,
        a ∈ chronologicalFuture C v ∪ chronologicalPast C v := by
      rcases ha_ord_q' with haf | hap
      · obtain ⟨U, hU, V, hV, hsub⟩ :=
          exists_nhds_mem_chronologicalFuture hs.hSolid hs.isContinuous.isLowerSemicontinuous haf
        exact ⟨U, hU, fun v hv ↦ Or.inl (hsub v hv a (mem_of_mem_nhds hV))⟩
      · obtain ⟨U, hU, V, hV, hsub⟩ :=
          exists_nhds_mem_chronologicalPast hs.hSolid hs.isContinuous.isLowerSemicontinuous hap
        exact ⟨U, hU, fun v hv ↦ Or.inr (hsub v hv a (mem_of_mem_nhds hV))⟩
    obtain ⟨U₂, hU₂, _, hV₂, hp_not_f⟩ :=
      hs.eventually_notMem_closure_chronologicalFuture hp'_not_cl.1
    obtain ⟨U₃, hU₃, _, hV₃, hp_not_p⟩ :=
      hs.eventually_notMem_closure_chronologicalPast hp'_not_cl.2
    obtain ⟨W, hW_sub, hW_open, hq'W⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hU₃))
    obtain ⟨y_τ, hyτ_pos, hyτ_W⟩ := exists_mem_posSemiorbit_mem_open hW_open hq'_om hq'W
    have hyτ_rec : y_τ ∈ recurrentSet φ :=
      posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hy hyτ_pos
    have hyτ_not : y_τ ∉ φ.omegaLimitPt x :=
      notMem_omegaLimitPt_of_mem_posSemiorbit hy hy_not hyτ_pos
    have hyτ_mem := hW_sub hyτ_W
    have hp'_in : p' ∈ chronologicalFuture C y_τ ∪ chronologicalPast C y_τ := by
      rcases ha_ord_nhds y_τ hyτ_mem.1 with haf | hap
      · exact Or.inl (hs.omegaLimitPt_subset_chronologicalFuture_of_notMem hyτ_rec hx hyτ_not
          ⟨a, hax, haf⟩ hp'_om)
      · exact Or.inr (hs.omegaLimitPt_subset_chronologicalPast_of_notMem hyτ_rec hx hyτ_not
          ⟨a, hax, hap⟩ hp'_om)
    rcases hp'_in with hpf | hpp
    · exact hp_not_f y_τ hyτ_mem.2.1 p' (mem_of_mem_nhds hV₂) (subset_closure hpf)
    · exact hp_not_p y_τ hyτ_mem.2.2 p' (mem_of_mem_nhds hV₃) (subset_closure hpp)

private lemma omegaLimitPt_dichotomy_inter_unordered
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y a : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hax : a ∈ φ.omegaLimitPt x) (hay : a ∈ φ.omegaLimitPt y)
    (hy_not : y ∉ φ.omegaLimitPt x)
    (hun_x : IsConalUnorderedSet C (φ.omegaLimitPt x))
    (hun_y : IsConalUnorderedSet C (φ.omegaLimitPt y)) :
    ArePairwiseConalUnordered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  intro p q hp hq hpq
  by_cases hqx : q ∈ φ.omegaLimitPt x
  · exact hun_x hp hqx hpq
  · rw [areConalUnordered_iff]
    by_contra hord
    have hlt : ConalLt C p q ∨ ConalLt C q p := by
      by_cases hpq_le : ConalLe C p q
      · exact Or.inl ⟨hpq_le, hpq⟩
      · exact Or.inr ⟨by tauto, hpq.symm⟩
    let p₁ : M := φ 1 p
    let q₁ : M := φ 1 q
    have hp₁_om : p₁ ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x 1 hp
    have hq₁_om : q₁ ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y 1 hq
    have hq₁_not_x : q₁ ∉ φ.omegaLimitPt x := fun h ↦
      hqx (by simpa [q₁, ← φ.map_add, neg_add_cancel, φ.map_zero_apply] using
        φ.isInvariant_omegaLimitPt x (-1) h)
    have hq₁_ne_a : q₁ ≠ a := fun h ↦ hq₁_not_x (h ▸ hax)
    have hp₁_ord_q₁ : p₁ ∈ chronologicalFuture C q₁ ∪ chronologicalPast C q₁ := by
      rcases hlt with h | h
      · exact Or.inr (hs.conalSLe_flow h zero_lt_one)
      · exact Or.inl (hs.conalSLe_flow h zero_lt_one)
    have ha_un : AreConalUnordered C q₁ a := hun_y hq₁_om hay hq₁_ne_a
    have ha_not_f : a ∉ closure (chronologicalFuture C q₁) := fun h ↦
      ha_un.1 (closure_chronologicalFuture_subset_causalFuture hs.hQuasiClosed q₁ h)
    have ha_not_p : a ∉ closure (chronologicalPast C q₁) := fun h ↦
      ha_un.2 (closure_chronologicalPast_subset_causalPast hs.hQuasiClosed q₁ h)
    obtain ⟨U₁, hU₁, hp₁_ord_nhds⟩ : ∃ U ∈ 𝓝 q₁, ∀ v ∈ U,
        p₁ ∈ chronologicalFuture C v ∪ chronologicalPast C v := by
      rcases hp₁_ord_q₁ with hpf | hpp
      · obtain ⟨U, hU, V, hV, hsub⟩ :=
          exists_nhds_mem_chronologicalFuture hs.hSolid hs.isContinuous.isLowerSemicontinuous hpf
        exact ⟨U, hU, fun v hv ↦ Or.inl (hsub v hv p₁ (mem_of_mem_nhds hV))⟩
      · obtain ⟨U, hU, V, hV, hsub⟩ :=
          exists_nhds_mem_chronologicalPast hs.hSolid hs.isContinuous.isLowerSemicontinuous hpp
        exact ⟨U, hU, fun v hv ↦ Or.inr (hsub v hv p₁ (mem_of_mem_nhds hV))⟩
    obtain ⟨U₂, hU₂, _, hV₂, ha_not_f_nhds⟩ :=
      hs.eventually_notMem_closure_chronologicalFuture ha_not_f
    obtain ⟨U₃, hU₃, _, hV₃, ha_not_p_nhds⟩ :=
      hs.eventually_notMem_closure_chronologicalPast ha_not_p
    obtain ⟨W, hW_sub, hW_open, hq₁W⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hU₃))
    obtain ⟨y_τ, hyτ_pos, hyτ_W⟩ := exists_mem_posSemiorbit_mem_open hW_open hq₁_om hq₁W
    have hyτ_rec : y_τ ∈ recurrentSet φ :=
      posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hy hyτ_pos
    have hyτ_not : y_τ ∉ φ.omegaLimitPt x :=
      notMem_omegaLimitPt_of_mem_posSemiorbit hy hy_not hyτ_pos
    have hyτ_mem := hW_sub hyτ_W
    have ha_in : a ∈ chronologicalFuture C y_τ ∪ chronologicalPast C y_τ := by
      rcases hp₁_ord_nhds y_τ hyτ_mem.1 with hpf | hpp
      · exact Or.inl (hs.omegaLimitPt_subset_chronologicalFuture_of_notMem hyτ_rec hx hyτ_not
          ⟨p₁, hp₁_om, hpf⟩ hax)
      · exact Or.inr (hs.omegaLimitPt_subset_chronologicalPast_of_notMem hyτ_rec hx hyτ_not
          ⟨p₁, hp₁_om, hpp⟩ hax)
    rcases ha_in with haf | hap
    · exact ha_not_f_nhds y_τ hyτ_mem.2.1 a (mem_of_mem_nhds hV₂) (subset_closure haf)
    · exact ha_not_p_nhds y_τ hyτ_mem.2.2 a (mem_of_mem_nhds hV₃) (subset_closure hap)

private lemma notMem_chronologicalFutureBoundary_of_disjoint_omegaLimitPt
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hdisj : Disjoint (φ.omegaLimitPt x) (φ.omegaLimitPt y))
    {x₀ y₀ : M} (hx₀ : x₀ ∈ φ.omegaLimitPt x) (hy₀ : y₀ ∈ φ.omegaLimitPt y) :
    y₀ ∉ chronologicalFutureBoundary C x₀ := by
  intro hy₀_bd
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hne : y₀ ≠ x₀ := fun h ↦ disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  have h1_fut : φ 1 y₀ ∈ chronologicalFuture C (φ 1 x₀) :=
    conalSLe_apply_of_mem_closure_chronologicalFuture hs.hSolid hs.isContinuous
      hs.hQuasiClosed hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hy₀_bd.1 hne zero_lt_one
  have hm1_not : φ (-1 : ℝ) y₀ ∉ closure (chronologicalFuture C (φ (-1 : ℝ) x₀)) :=
    hs.flow_neg_notMem_closure_chronologicalFuture hy₀_bd.2 hne zero_lt_one
  obtain ⟨U₁, hU₁, V₁, hV₁, hsub₁⟩ :=
    exists_nhds_mem_chronologicalFuture hs.hSolid hs.isContinuous.isLowerSemicontinuous h1_fut
  obtain ⟨U₂, hU₂, V₂, hV₂, hnot₂⟩ :=
    hs.eventually_notMem_closure_chronologicalFuture hm1_not
  let Ux : Set M := (φ 1) ⁻¹' U₁ ∩ (φ (-1 : ℝ)) ⁻¹' U₂
  let Vy : Set M := (φ 1) ⁻¹' V₁ ∩ (φ (-1 : ℝ)) ⁻¹' V₂
  have hUx_nhds : Ux ∈ 𝓝 x₀ := Filter.inter_mem
    ((φ.continuous_toFun 1).continuousAt.preimage_mem_nhds hU₁)
    ((φ.continuous_toFun (-1)).continuousAt.preimage_mem_nhds hU₂)
  have hVy_nhds : Vy ∈ 𝓝 y₀ := Filter.inter_mem
    ((φ.continuous_toFun 1).continuousAt.preimage_mem_nhds hV₁)
    ((φ.continuous_toFun (-1)).continuousAt.preimage_mem_nhds hV₂)
  obtain ⟨Ux', hUx'_sub, hUx'_open, hx₀_Ux'⟩ := _root_.mem_nhds_iff.mp hUx_nhds
  obtain ⟨Vy', hVy'_sub, hVy'_open, hy₀_Vy'⟩ := _root_.mem_nhds_iff.mp hVy_nhds
  obtain ⟨u₀, hu₀_pos, hu₀_mem⟩ := exists_mem_posSemiorbit_mem_open hUx'_open hx₀ hx₀_Ux'
  obtain ⟨v₀, hv₀_pos, hv₀_mem⟩ := exists_mem_posSemiorbit_mem_open hVy'_open hy₀ hy₀_Vy'
  have hu₀_rec : u₀ ∈ recurrentSet φ :=
    posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hx hu₀_pos
  have hv₀_rec : v₀ ∈ recurrentSet φ :=
    posSemiorbit_subset_recurrentSet_of_isRecurrentPt φ hy hv₀_pos
  have hu₀_om : u₀ ∈ φ.omegaLimitPt x :=
    fullOrbit_subset_omegaLimitPt_of_isRecurrentPt φ hx ⟨hu₀_pos.choose, hu₀_pos.choose_spec.2⟩
  have hv₀_om : v₀ ∈ φ.omegaLimitPt y :=
    fullOrbit_subset_omegaLimitPt_of_isRecurrentPt φ hy ⟨hv₀_pos.choose, hv₀_pos.choose_spec.2⟩
  let u : M := φ 1 u₀
  let v : M := φ 1 v₀
  let u' : M := φ (-1 : ℝ) u₀
  let v' : M := φ (-1 : ℝ) v₀
  have hu_rec : u ∈ recurrentSet φ := isInvariant_recurrentSet φ 1 hu₀_rec
  have hv'_rec : v' ∈ recurrentSet φ := isInvariant_recurrentSet φ (-1) hv₀_rec
  have hv_om : v ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y 1 hv₀_om
  have hv'_om : v' ∈ φ.omegaLimitPt y := φ.isInvariant_omegaLimitPt y (-1) hv₀_om
  have hu_om : u ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x 1 hu₀_om
  have hu'_om : u' ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x (-1) hu₀_om
  have hu_not_y : u ∉ φ.omegaLimitPt y := disjoint_left.mp hdisj hu_om
  have hv'_not_x : v' ∉ φ.omegaLimitPt x := fun h ↦ disjoint_left.mp hdisj h hv'_om
  have hv_fut_u : v ∈ chronologicalFuture C u :=
    hsub₁ u (hUx'_sub hu₀_mem).1 v (hVy'_sub hv₀_mem).1
  have hom_y_sub : φ.omegaLimitPt y ⊆ chronologicalFuture C u :=
    hs.omegaLimitPt_subset_chronologicalFuture_of_notMem hu_rec hy hu_not_y ⟨v, hv_om, hv_fut_u⟩
  have hu_past_v' : u ∈ chronologicalPast C v' := hom_y_sub hv'_om
  have hom_x_sub : φ.omegaLimitPt x ⊆ chronologicalPast C v' :=
    hs.omegaLimitPt_subset_chronologicalPast_of_notMem hv'_rec hx hv'_not_x ⟨u, hu_om, hu_past_v'⟩
  have hv'_fut_u' : v' ∈ chronologicalFuture C u' := hom_x_sub hu'_om
  exact hnot₂ u' (hUx'_sub hu₀_mem).2 v' (hVy'_sub hv₀_mem).2 (subset_closure hv'_fut_u')

private lemma notMem_chronologicalBoundary_of_disjoint_omegaLimitPt
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hdisj : Disjoint (φ.omegaLimitPt x) (φ.omegaLimitPt y))
    {x₀ y₀ : M} (hx₀ : x₀ ∈ φ.omegaLimitPt x) (hy₀ : y₀ ∈ φ.omegaLimitPt y) :
    y₀ ∉ chronologicalFutureBoundary C x₀ ∧ y₀ ∉ chronologicalPastBoundary C x₀ := by
  refine ⟨notMem_chronologicalFutureBoundary_of_disjoint_omegaLimitPt hs hx hy hdisj hx₀ hy₀, ?_⟩
  have h := notMem_chronologicalFutureBoundary_of_disjoint_omegaLimitPt hs.negConeField
    hx hy hdisj hx₀ hy₀
  simpa using h

private lemma omegaLimitPt_dichotomy_disjoint
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ)
    (hdisj : Disjoint (φ.omegaLimitPt x) (φ.omegaLimitPt y)) :
    ArePairwiseStronglyConalOrdered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) ∨
      ArePairwiseConalUnordered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) := by
  have hno_bd : ∀ ⦃x₀ y₀ : M⦄, x₀ ∈ φ.omegaLimitPt x → y₀ ∈ φ.omegaLimitPt y →
      y₀ ∉ chronologicalFutureBoundary C x₀ ∧ y₀ ∉ chronologicalPastBoundary C x₀ :=
    fun _ _ hx₀ hy₀ ↦ notMem_chronologicalBoundary_of_disjoint_omegaLimitPt hs hx hy hdisj hx₀ hy₀
  have hno_symm : ∀ ⦃x₀ y₀ : M⦄, x₀ ∈ φ.omegaLimitPt x → y₀ ∈ φ.omegaLimitPt y →
      x₀ ∉ chronologicalFutureBoundary C y₀ ∧ x₀ ∉ chronologicalPastBoundary C y₀ :=
    fun _ _ hx₀ hy₀ ↦
      notMem_chronologicalBoundary_of_disjoint_omegaLimitPt hs hy hx hdisj.symm hy₀ hx₀
  have hconn_x : IsConnected (φ.omegaLimitPt x) :=
    isConnected_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit x)
  have hconn_y : IsConnected (φ.omegaLimitPt y) :=
    isConnected_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit y)
  have hx_star : x ∈ φ.omegaLimitPt x := hx
  have hy_star : y ∈ φ.omegaLimitPt y := hy
  have hsplit_y : ∀ x' ∈ φ.omegaLimitPt x,
      φ.omegaLimitPt y ⊆ chronologicalFuture C x' ∪ chronologicalPast C x' ∨
        Disjoint (φ.omegaLimitPt y) (chronologicalFuture C x' ∪ chronologicalPast C x') := by
    intro x' hx'
    by_cases hne : (φ.omegaLimitPt y ∩ (chronologicalFuture C x' ∪ chronologicalPast C x')).Nonempty
    · left
      intro q hq
      by_contra hq_not
      have hopen : IsOpen (chronologicalFuture C x' ∪ chronologicalPast C x') :=
        (hs.isOpen_chronologicalFuture x').union (hs.isOpen_chronologicalPast x')
      by_cases hq_cl : q ∈ closure (chronologicalFuture C x' ∪ chronologicalPast C x')
      · rw [closure_union, mem_union] at hq_cl
        rw [mem_union, not_or] at hq_not
        rcases hq_cl with hcf | hcp
        · exact (hno_bd hx' hq).1 ⟨hcf, hq_not.1⟩
        · exact (hno_bd hx' hq).2 ⟨hcp, hq_not.2⟩
      · obtain ⟨z, hz_om, hz_fr⟩ := isConnected_exists_mem_frontier_of_nonempty_inter
          hconn_y hopen hne ⟨q, hq, hq_cl⟩
        rcases hz_fr with ⟨hz_cl, hz_not⟩
        rw [closure_union, mem_union] at hz_cl
        rw [mem_union, not_or] at hz_not
        rcases hz_cl with hcf | hcp
        · exact (hno_bd hx' hz_om).1 ⟨hcf, hz_not.1⟩
        · exact (hno_bd hx' hz_om).2 ⟨hcp, hz_not.2⟩
    · right
      exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
  rcases hsplit_y x hx_star with hsub_y | hdisj_y
  · left
    intro x' q hx' hq _
    rcases hsplit_y x' hx' with hsub_y' | hdisj_y'
    · exact hsub_y' hq
    · exfalso
      have hq_sub : φ.omegaLimitPt x ⊆ chronologicalFuture C q ∪ chronologicalPast C q := by
        intro p hp
        by_contra hp_not
        have hopen : IsOpen (chronologicalFuture C q ∪ chronologicalPast C q) :=
          (hs.isOpen_chronologicalFuture q).union (hs.isOpen_chronologicalPast q)
        by_cases hp_cl : p ∈ closure (chronologicalFuture C q ∪ chronologicalPast C q)
        · rw [closure_union, mem_union] at hp_cl
          rw [mem_union, not_or] at hp_not
          rcases hp_cl with hcf | hcp
          · exact (hno_symm hp hq).1 ⟨hcf, hp_not.1⟩
          · exact (hno_symm hp hq).2 ⟨hcp, hp_not.2⟩
        · obtain ⟨z, hz_om, hz_fr⟩ := isConnected_exists_mem_frontier_of_nonempty_inter
            hconn_x hopen ⟨x, hx_star, by simpa [or_comm] using hsub_y hq⟩ ⟨p, hp, hp_cl⟩
          rcases hz_fr with ⟨hz_cl, hz_not⟩
          rw [closure_union, mem_union] at hz_cl
          rw [mem_union, not_or] at hz_not
          rcases hz_cl with hcf | hcp
          · exact (hno_symm hz_om hq).1 ⟨hcf, hz_not.1⟩
          · exact (hno_symm hz_om hq).2 ⟨hcp, hz_not.2⟩
      exact disjoint_left.mp hdisj_y' hq (by simpa [or_comm] using hq_sub hx')
  · right
    have hall_disj : ∀ x' ∈ φ.omegaLimitPt x,
        Disjoint (φ.omegaLimitPt y) (chronologicalFuture C x' ∪ chronologicalPast C x') := by
      intro x' hx'
      rcases hsplit_y x' hx' with hsub_y' | hdisj_y'
      · exfalso
        let q := y
        have hq : q ∈ φ.omegaLimitPt y := hy_star
        have hopen : IsOpen (chronologicalFuture C q ∪ chronologicalPast C q) :=
          (hs.isOpen_chronologicalFuture q).union (hs.isOpen_chronologicalPast q)
        have hne_q : (φ.omegaLimitPt x ∩
            (chronologicalFuture C q ∪ chronologicalPast C q)).Nonempty :=
          ⟨x', hx', by simpa [or_comm] using hsub_y' hq⟩
        have hx_not_q : x ∉ chronologicalFuture C q ∪ chronologicalPast C q := fun h ↦
          disjoint_left.mp hdisj_y hq (by simpa [or_comm] using h)
        by_cases hx_cl : x ∈ closure (chronologicalFuture C q ∪ chronologicalPast C q)
        · rw [closure_union, mem_union] at hx_cl
          rw [mem_union, not_or] at hx_not_q
          rcases hx_cl with hcf | hcp
          · exact (hno_symm hx_star hq).1 ⟨hcf, hx_not_q.1⟩
          · exact (hno_symm hx_star hq).2 ⟨hcp, hx_not_q.2⟩
        · obtain ⟨z, hz_om, hz_fr⟩ := isConnected_exists_mem_frontier_of_nonempty_inter
            hconn_x hopen hne_q ⟨x, hx_star, hx_cl⟩
          rcases hz_fr with ⟨hz_cl, hz_not⟩
          rw [closure_union, mem_union] at hz_cl
          rw [mem_union, not_or] at hz_not
          rcases hz_cl with hcf | hcp
          · exact (hno_symm hz_om hq).1 ⟨hcf, hz_not.1⟩
          · exact (hno_symm hz_om hq).2 ⟨hcp, hz_not.2⟩
      · exact hdisj_y'
    intro p q hp hq hpq
    constructor <;> intro hle
    · have hsle : ConalSLe C (φ 1 p) (φ 1 q) := hs.conalSLe_flow ⟨hle, hpq⟩ zero_lt_one
      exact disjoint_left.mp (hall_disj (φ 1 p) (φ.isInvariant_omegaLimitPt x 1 hp))
        (φ.isInvariant_omegaLimitPt y 1 hq) (Or.inl hsle)
    · have hsle : ConalSLe C (φ 1 q) (φ 1 p) := hs.conalSLe_flow ⟨hle, hpq.symm⟩ zero_lt_one
      exact disjoint_left.mp (hall_disj (φ 1 p) (φ.isInvariant_omegaLimitPt x 1 hp))
        (φ.isInvariant_omegaLimitPt y 1 hq) (Or.inr hsle)

/-- **Lemma `\ref{limit_set_dichotomy}` (Limit-set dichotomy for recurrent points)**: for any
$x, y \in \mathcal{R}(\varphi)$, the $\omega$-limit sets $\omega_\varphi(x)$ and
$\omega_\varphi(y)$ are either pairwise strongly ordered or pairwise unordered. -/
theorem omegaLimitPt_dichotomy
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M}
    (hx : x ∈ recurrentSet φ) (hy : y ∈ recurrentSet φ) :
    ArePairwiseStronglyConalOrdered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) ∨
      ArePairwiseConalUnordered C (φ.omegaLimitPt x) (φ.omegaLimitPt y) := by
  by_cases hsx : φ.IsStationaryPt x
  · exact omegaLimitPt_dichotomy_stationary hs hx hy hsx
  by_cases hsy : φ.IsStationaryPt y
  · exact (omegaLimitPt_dichotomy_stationary hs hy hx hsy).imp
      arePairwiseStronglyConalOrdered_symm arePairwiseConalUnordered_symm
  by_cases hinter : (φ.omegaLimitPt x ∩ φ.omegaLimitPt y).Nonempty
  · obtain ⟨a, hax, hay⟩ := hinter
    by_cases hx_om : x ∈ φ.omegaLimitPt y
    · have hsub : φ.omegaLimitPt x ⊆ φ.omegaLimitPt y :=
        omegaLimitPt_subset_of_mem_of_isClosed_of_isInvariant φ (φ.isClosed_omegaLimitPt y)
          (φ.isInvariant_omegaLimitPt y) hx_om
      rcases hs.omegaLimitPt_stronglyOrdered_or_unordered hy with hstr | hun
      · exact Or.inl fun p q hp hq hpq ↦ hstr (hsub hp) hq hpq
      · exact Or.inr fun p q hp hq hpq ↦ hun (hsub hp) hq hpq
    by_cases hy_om : y ∈ φ.omegaLimitPt x
    · have hsub : φ.omegaLimitPt y ⊆ φ.omegaLimitPt x :=
        omegaLimitPt_subset_of_mem_of_isClosed_of_isInvariant φ (φ.isClosed_omegaLimitPt x)
          (φ.isInvariant_omegaLimitPt x) hy_om
      rcases hs.omegaLimitPt_stronglyOrdered_or_unordered hx with hstr | hun
      · exact Or.inl fun p q hp hq hpq ↦ hstr hp (hsub hq) hpq
      · exact Or.inr fun p q hp hq hpq ↦ hun hp (hsub hq) hpq
    rcases hs.omegaLimitPt_stronglyOrdered_or_unordered hx with hstr_x | hun_x
    · have hstr_y := isStronglyConalOrderedSet_omegaLimitPt_of_inter hs hx hy hsx hsy hax hay
        hx_om hstr_x
      exact Or.inl (omegaLimitPt_dichotomy_inter_stronglyOrdered hs hx hy hax hay hy_om
        hstr_x hstr_y)
    · have hun_y : IsConalUnorderedSet C (φ.omegaLimitPt y) := by
        rcases hs.omegaLimitPt_stronglyOrdered_or_unordered hy with hstr_y | hun_y
        · exfalso
          have hstr_x := isStronglyConalOrderedSet_omegaLimitPt_of_inter hs hy hx hsy hsx hay hax
            hy_om hstr_y
          exact hun_x.not_isStronglyConalOrderedSet
            (nontrivial_omegaLimitPt_of_not_isStationaryPt φ hx hsx) hstr_x
        · exact hun_y
      exact Or.inr (omegaLimitPt_dichotomy_inter_unordered hs hx hy hax hay hy_om hun_x hun_y)
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hinter
    exact omegaLimitPt_dichotomy_disjoint hs hx hy hinter

end Subsec4_3_Dichotomy

/-! ### 3. Lemma `\ref{endpoint}` (Intersection Principle for the Birkhoff Center) -/

section Subsec4_4_Endpoint

private lemma disjoint_birkhoffCenter_chronologicalFutureBoundary_sdiff
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ) :
    Disjoint (birkhoffCenter φ) (chronologicalFutureBoundary C x \ {x}) := by
  rw [disjoint_left]
  intro z hz_birk ⟨hz_bd, hz_notx⟩
  have hzx : z ≠ x := hz_notx
  have hx_not_self : x ∉ chronologicalFuture C x := by
    intro hx_self
    have hbd_empty := (hs.chronologicalBoundary_eq_empty_of_mem_self (Or.inl hx_self)).1
    rw [hbd_empty] at hz_bd
    exact hz_bd
  have hz_not_past : z ∉ closure (chronologicalPast C x) := by
    intro hz_cl
    have hzx_le : ConalLe C z x :=
      closure_chronologicalPast_subset_causalPast hs.hQuasiClosed x hz_cl
    have hxz_le : ConalLe C x z :=
      closure_chronologicalFuture_subset_causalFuture hs.hQuasiClosed x hz_bd.1
    have h1 : ConalSLe C (φ 1 x) (φ 1 z) := hs.conalSLe_flow ⟨hxz_le, hzx.symm⟩ zero_lt_one
    have h2 : ConalSLe C (φ 1 z) (φ 1 x) := hs.conalSLe_flow ⟨hzx_le, hzx⟩ zero_lt_one
    have hself_1 : ConalSLe C (φ 1 x) (φ 1 x) := h1.trans hs.hSolid h2
    exact hx_not_self ((hs.conalSLe_self_iff x (φ 1 x)).mpr hself_1)
  have h1_fut : φ 1 z ∈ chronologicalFuture C (φ 1 x) :=
    conalSLe_apply_of_mem_closure_chronologicalFuture hs.hSolid hs.isContinuous
      hs.hQuasiClosed hs.hSDP (fun s _ ↦ hs.hFlowC1 s) hz_bd.1 hzx zero_lt_one
  have hm1_not : φ (-1 : ℝ) z ∉ closure (chronologicalFuture C (φ (-1 : ℝ) x)) :=
    hs.flow_neg_notMem_closure_chronologicalFuture hz_bd.2 hzx zero_lt_one
  let U : Set M := ({x}ᶜ : Set M) ∩
    ((φ 1) ⁻¹' chronologicalFuture C (φ 1 x)) ∩
    ((closure (chronologicalPast C x))ᶜ ∩
      (φ (-1 : ℝ)) ⁻¹' (closure (chronologicalFuture C (φ (-1 : ℝ) x)))ᶜ)
  have hU_open : IsOpen U :=
    (isClosed_singleton.isOpen_compl.inter
      ((hs.isOpen_chronologicalFuture (φ 1 x)).preimage (φ.continuous_toFun 1))).inter
      (isClosed_closure.isOpen_compl.inter
        (isClosed_closure.isOpen_compl.preimage (φ.continuous_toFun (-1))))
  have hzU : z ∈ U := ⟨⟨hzx, h1_fut⟩, ⟨hz_not_past, hm1_not⟩⟩
  obtain ⟨w, hwU, hw_rec⟩ := mem_closure_iff.mp hz_birk U hU_open hzU
  have hwx : w ≠ x := hwU.1.1
  have hw_1 : φ 1 w ∈ chronologicalFuture C (φ 1 x) := hwU.1.2
  have hw_not_past : w ∉ closure (chronologicalPast C x) := hwU.2.1
  have hw_m1_not : φ (-1 : ℝ) w ∉ closure (chronologicalFuture C (φ (-1 : ℝ) x)) := hwU.2.2
  have hord : ArePairwiseStronglyConalOrdered C (φ.omegaLimitPt x) (φ.omegaLimitPt w) := by
    rcases hs.omegaLimitPt_dichotomy hx hw_rec with hstr | hun
    · exact hstr
    · exfalso
      have hx1_om : φ 1 x ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x 1 hx
      have hw1_om : φ 1 w ∈ φ.omegaLimitPt w := φ.isInvariant_omegaLimitPt w 1 hw_rec
      have hne1 : φ 1 x ≠ φ 1 w := (φ.toHomeomorph 1).injective.ne hwx.symm
      exact (hun hx1_om hw1_om hne1).1 hw_1.conalLe
  have hxm1_om : φ (-1 : ℝ) x ∈ φ.omegaLimitPt x := φ.isInvariant_omegaLimitPt x (-1) hx
  have hwm1_om : φ (-1 : ℝ) w ∈ φ.omegaLimitPt w := φ.isInvariant_omegaLimitPt w (-1) hw_rec
  have hne_m1 : φ (-1 : ℝ) x ≠ φ (-1 : ℝ) w := (φ.toHomeomorph (-1)).injective.ne hwx.symm
  rcases hord hxm1_om hwm1_om hne_m1 with hf | hp
  · exact hw_m1_not (subset_closure hf)
  · have hwx_fut : ConalSLe C w x := by
      have h := hs.mem_chronologicalFuture_flow_of_mem (p := φ (-1 : ℝ) w) (q := φ (-1 : ℝ) x)
        hp zero_le_one
      simpa [← φ.map_add, add_neg_cancel, φ.map_zero_apply] using h
    exact hw_not_past (subset_closure hwx_fut)

/-- **Lemma `\ref{endpoint}` (Intersection Principle)**: for any recurrent point
$x \in \mathcal{R}(\varphi)$:
1. if $x \in \partial I^+(x) \cup \partial I^-(x)$, then
   $\mathcal{B}(\varphi) \cap (\partial I^+(x) \cup \partial I^-(x)) = \{x\}$;
2. if $x \in I^+(x) \cup I^-(x)$, then
   $\mathcal{B}(\varphi) \cap (\partial I^+(x) \cup \partial I^-(x)) = \emptyset$. -/
theorem birkhoffCenter_inter_chronologicalBoundary
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ) :
    (x ∈ chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x →
      birkhoffCenter φ ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) =
        {x}) ∧
    (x ∈ chronologicalFuture C x ∪ chronologicalPast C x →
      birkhoffCenter φ ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) =
        ∅) := by
  have hf_disj := disjoint_birkhoffCenter_chronologicalFutureBoundary_sdiff hs hx
  have hp_disj : Disjoint (birkhoffCenter φ) (chronologicalPastBoundary C x \ {x}) := by
    have h := disjoint_birkhoffCenter_chronologicalFutureBoundary_sdiff hs.negConeField hx
    simpa using h
  have hsub : birkhoffCenter φ ∩
      (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) ⊆ {x} := by
    intro z ⟨hz_birk, hz_bd⟩
    by_contra hzx
    rcases hz_bd with hbd | hbd
    · exact disjoint_left.mp hf_disj hz_birk ⟨hbd, hzx⟩
    · exact disjoint_left.mp hp_disj hz_birk ⟨hbd, hzx⟩
  refine ⟨fun hx_bd ↦ subset_antisymm hsub
      (singleton_subset_iff.mpr ⟨recurrentSet_subset_birkhoffCenter φ hx, hx_bd⟩),
    fun hx_int ↦ ?_⟩
  obtain ⟨hf_empty, hp_empty⟩ := hs.chronologicalBoundary_eq_empty_of_mem_self hx_int
  simp [hf_empty, hp_empty]

end Subsec4_4_Endpoint

end IsHomogeneousSDPSystem

end Papers.arxiv_2608_14980

end
