module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lin Niu, Yi Wang, and Yufeng Zhang, "Birkhoff center and recurrent behavior of differentially
positive systems on a homogeneous space", arXiv:2608.14980 (v1), https://arxiv.org/abs/2608.14980.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_14980.LimitSetDichotomyAndIP
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Topology.Connected.Clopen

/-!
# Order Dichotomy for Connected Components of the Birkhoff Center and Invariant Measure Supports

This module formalizes Section 5 (`\label{Limit dich}`) and Subsection 3.2 (`\label{mr}`) main
results of `arXiv:2608.14980v1` inside `Papers.«arxiv-2608.14980»`:

* `IsHomogeneousSDPSystem.birkhoffCenter_connectedComponent_dichotomy` (and
  `IsHomogeneousSDPSystem.birkhoffCenter_isConnected_subset_dichotomy`): **Theorem
  `\ref{Thm_2.1}`**, proving that every connected component $B$ of the Birkhoff center
  $\mathcal{B}(\varphi)$ is either strongly ordered or unordered.
* `IsHomogeneousSDPSystem.measureSupport_connectedComponent_dichotomy` (and
  `IsHomogeneousSDPSystem.measureSupport_isConnected_subset_dichotomy`): **Corollary
  `\ref{Thm_2.2}`**, proving that every connected component $B \subseteq \mathrm{supp}(\mu)$
  of the support of a $\varphi$-invariant Borel probability measure $\mu$ is either strongly ordered
  or unordered.

## Main declarations

* `IsHomogeneousSDPSystem.birkhoffCenter_connectedComponent_dichotomy`.
* `IsHomogeneousSDPSystem.birkhoffCenter_isConnected_subset_dichotomy`.
* `IsHomogeneousSDPSystem.measureSupport_connectedComponent_dichotomy`.
* `IsHomogeneousSDPSystem.measureSupport_isConnected_subset_dichotomy`.

## Source correspondence

* `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`), Section 3.2 (`\label{mr}`) and Section 5
  (`\label{Limit dich}`):
  * Theorem `\ref{Thm_2.1}`:
    `IsHomogeneousSDPSystem.birkhoffCenter_connectedComponent_dichotomy`,
    `IsHomogeneousSDPSystem.birkhoffCenter_isConnected_subset_dichotomy`.
  * Corollary `\ref{Thm_2.2}`:
    `IsHomogeneousSDPSystem.measureSupport_connectedComponent_dichotomy`,
    `IsHomogeneousSDPSystem.measureSupport_isConnected_subset_dichotomy`.
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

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

private lemma exists_mem_ne_of_isConnected_nontrivial_bc {S U : Set M}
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

private lemma isConnected_piece_of_bridge_singleton {B P Q : Set M} {x : M}
    (hB_conn : IsConnected B) (hP_cl : IsClosed P) (hQ_cl : IsClosed Q)
    (hBPQ : B = P ∪ Q) (hPQ : P ∩ Q = {x}) :
    IsConnected P := by
  have hxP : x ∈ P := (hPQ ▸ (mem_singleton x : x ∈ {x})).1
  refine ⟨⟨x, hxP⟩, (isPreconnected_iff_subset_of_fully_disjoint_closed hP_cl).mpr ?_⟩
  intro U V hU_cl hV_cl hP_sub hUV_disj
  have hx_UV : x ∈ U ∪ V := hP_sub hxP
  suffices hmain : ∀ U' V' : Set M, IsClosed U' → IsClosed V' → P ⊆ U' ∪ V' →
      Disjoint U' V' → x ∈ U' → P ⊆ U' ∨ P ⊆ V' by
    rcases hx_UV with hxU | hxV
    · exact hmain U V hU_cl hV_cl hP_sub hUV_disj hxU
    · exact (hmain V U hV_cl hU_cl (union_comm U V ▸ hP_sub) hUV_disj.symm hxV).symm
  intro U' V' hU'_cl hV'_cl hP_sub' hUV'_disj hxU'
  let A : Set M := (P ∩ U') ∪ Q
  let B₂ : Set M := P ∩ V'
  have hA_cl : IsClosed A := (hP_cl.inter hU'_cl).union hQ_cl
  have hB₂_cl : IsClosed B₂ := hP_cl.inter hV'_cl
  have hB_cov : B ⊆ A ∪ B₂ := by
    intro z hz
    rw [hBPQ] at hz
    rcases hz with hzP | hzQ
    · rcases hP_sub' hzP with hzU' | hzV'
      · exact Or.inl (Or.inl ⟨hzP, hzU'⟩)
      · exact Or.inr ⟨hzP, hzV'⟩
    · exact Or.inl (Or.inr hzQ)
  have hAB₂_disj : Disjoint A B₂ := by
    rw [disjoint_left]
    rintro z (⟨_, hzU'⟩ | hzQ) ⟨hzP, hzV'⟩
    · exact disjoint_left.mp hUV'_disj hzU' hzV'
    · have hzx : z = x := by
        have h : z ∈ P ∩ Q := ⟨hzP, hzQ⟩
        rwa [hPQ, mem_singleton_iff] at h
      exact disjoint_left.mp hUV'_disj (hzx ▸ hxU') hzV'
  have hB_cl : IsClosed B := by rw [hBPQ]; exact hP_cl.union hQ_cl
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hB_cl).mp hB_conn.isPreconnected
      A B₂ hA_cl hB₂_cl hB_cov hAB₂_disj with hBA | hBB₂
  · left
    intro z hzP
    have hzB : z ∈ B := hBPQ ▸ Or.inl hzP
    rcases hBA hzB with ⟨_, hzU'⟩ | hzQ
    · exact hzU'
    · have hzx : z = x := by
        have h : z ∈ P ∩ Q := ⟨hzP, hzQ⟩
        rwa [hPQ, mem_singleton_iff] at h
      exact hzx ▸ hxU'
  · right
    intro z hzP
    exact (hBB₂ (hBPQ ▸ Or.inl hzP)).2

private lemma exists_mem_birkhoffCenter_component_split
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {a₀ : M}
    (hnot_str : ¬ IsStronglyConalOrderedSet C (connectedComponentIn (birkhoffCenter φ) a₀))
    (hnot_un : ¬ IsConalUnorderedSet C (connectedComponentIn (birkhoffCenter φ) a₀)) :
    ∃ a ∈ connectedComponentIn (birkhoffCenter φ) a₀,
      (connectedComponentIn (birkhoffCenter φ) a₀ ∩
        (chronologicalFuture C a ∪ chronologicalPast C a)).Nonempty ∧
      (connectedComponentIn (birkhoffCenter φ) a₀ ∩
        (closure (chronologicalFuture C a ∪ chronologicalPast C a))ᶜ).Nonempty := by
  let B : Set M := connectedComponentIn (birkhoffCenter φ) a₀
  have hB_inv : IsInvariant φ B := isInvariant_connectedComponentIn_birkhoffCenter φ a₀
  rw [isConalUnorderedSet_iff] at hnot_un
  push Not at hnot_un
  obtain ⟨b₁', b₂', hb₁', hb₂', hb₁₂_ne, hb₁₂_ord⟩ := hnot_un
  obtain ⟨b₁, hb₁, b₂, hb₂, hlt₁₂⟩ :
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, ConalLt C b₁ b₂ := by
    by_cases hle : ConalLe C b₁' b₂'
    · exact ⟨b₁', hb₁', b₂', hb₂', hle, hb₁₂_ne⟩
    · exact ⟨b₂', hb₂', b₁', hb₁', hb₁₂_ord hle, hb₁₂_ne.symm⟩
  rw [isStronglyConalOrderedSet_iff] at hnot_str
  push Not at hnot_str
  obtain ⟨b₃, b₄, hb₃, hb₄, hb₃₄_ne, hb₃₄_not_f, hb₃₄_not_p⟩ := hnot_str
  have hb₄_not : b₄ ∉ chronologicalFuture C b₃ ∪ chronologicalPast C b₃ := by
    rw [mem_union, not_or]
    exact ⟨hb₃₄_not_f, hb₃₄_not_p⟩
  by_cases hmem : φ (-1 : ℝ) b₃ ∈
      closure (chronologicalFuture C (φ 1 b₁) ∪ chronologicalPast C (φ 1 b₁))
  · let s : ℝ := 1 / 2
    have hs_pos : 0 < s := by norm_num
    have h1ms_pos : 0 < 1 - s := by norm_num
    have h1ps_pos : 0 < 1 + s := by norm_num
    let a : M := φ (-1 + s) b₃
    have ha_B : a ∈ B := hB_inv (-1 + s) hb₃
    have hd_not : φ (-1 + s) b₄ ∉
        closure (chronologicalFuture C a ∪ chronologicalPast C a) := by
      simpa only [a, show (-1 + s : ℝ) = -(1 - s) by ring] using
        hs.flow_neg_notMem_closure_union hb₄_not hb₃₄_ne.symm h1ms_pos
    have hd_B : φ (-1 + s) b₄ ∈ B := hB_inv (-1 + s) hb₄
    by_cases heq : φ (-1 : ℝ) b₃ = φ 1 b₁
    · have ha_eq : a = φ (1 + s) b₁ := by
        dsimp only [a]
        rw [add_comm (-1 : ℝ) s, φ.map_add, heq, ← φ.map_add, add_comm s 1]
      have hc_B : φ (1 + s) b₂ ∈ B := hB_inv (1 + s) hb₂
      have hc_fut : φ (1 + s) b₂ ∈ chronologicalFuture C a := by
        rw [ha_eq]
        exact hs.conalSLe_flow hlt₁₂ h1ps_pos
      exact ⟨a, ha_B, ⟨φ (1 + s) b₂, hc_B, Or.inl hc_fut⟩,
        ⟨φ (-1 + s) b₄, hd_B, hd_not⟩⟩
    · have ha_eq : a = φ s (φ (-1 : ℝ) b₃) := by
        dsimp only [a]; rw [add_comm (-1 : ℝ) s, φ.map_add]
      have h1ps_eq : φ (1 + s) b₁ = φ s (φ 1 b₁) := by
        rw [add_comm 1 s, φ.map_add]
      rw [closure_union, mem_union] at hmem
      have ha_ord : a ∈ chronologicalFuture C (φ (1 + s) b₁) ∪
          chronologicalPast C (φ (1 + s) b₁) := by
        rw [ha_eq, h1ps_eq]
        rcases hmem with hf | hp
        · exact Or.inl (conalSLe_apply_of_mem_closure_chronologicalFuture hs.hSolid
            hs.isContinuous hs.hQuasiClosed hs.hSDP (fun t _ ↦ hs.hFlowC1 t) hf heq hs_pos)
        · exact Or.inr (conalSLe_apply_of_mem_closure_chronologicalPast hs.hSolid
            hs.isContinuous hs.hQuasiClosed hs.hSDP (fun t _ ↦ hs.hFlowC1 t) hp heq hs_pos)
      have hc_ord : φ (1 + s) b₁ ∈ chronologicalFuture C a ∪ chronologicalPast C a := by
        simpa [or_comm] using ha_ord
      exact ⟨a, ha_B, ⟨φ (1 + s) b₁, hB_inv (1 + s) hb₁, hc_ord⟩,
        ⟨φ (-1 + s) b₄, hd_B, hd_not⟩⟩
  · refine ⟨φ 1 b₁, hB_inv 1 hb₁, ?_, ?_⟩
    · exact ⟨φ 1 b₂, hB_inv 1 hb₂, Or.inl (hs.conalSLe_flow hlt₁₂ zero_lt_one)⟩
    · exact ⟨φ (-1 : ℝ) b₃, hB_inv (-1) hb₃, hmem⟩

private lemma exists_recurrent_split_of_birkhoffCenter_component_split
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {B : Set M}
    (hB_sub : B ⊆ birkhoffCenter φ) {a c d : M} (haB : a ∈ B)
    (hc_ord : c ∈ chronologicalFuture C a ∪ chronologicalPast C a)
    (hd_not : d ∉ closure (chronologicalFuture C a ∪ chronologicalPast C a)) :
    ∃ x ∈ recurrentSet φ,
      c ∈ chronologicalFuture C x ∪ chronologicalPast C x ∧
      d ∉ closure (chronologicalFuture C x ∪ chronologicalPast C x) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  rw [closure_union, mem_union, not_or] at hd_not
  obtain ⟨U₁, hU₁, hc_nhds⟩ : ∃ U ∈ 𝓝 a, ∀ v ∈ U,
      c ∈ chronologicalFuture C v ∪ chronologicalPast C v := by
    rcases hc_ord with hcf | hcp
    · obtain ⟨U, hU, V, hV, hsub⟩ :=
        exists_nhds_mem_chronologicalFuture hs.hSolid hs.isContinuous.isLowerSemicontinuous hcf
      exact ⟨U, hU, fun v hv ↦ Or.inl (hsub v hv c (mem_of_mem_nhds hV))⟩
    · obtain ⟨U, hU, V, hV, hsub⟩ :=
        exists_nhds_mem_chronologicalPast hs.hSolid hs.isContinuous.isLowerSemicontinuous hcp
      exact ⟨U, hU, fun v hv ↦ Or.inr (hsub v hv c (mem_of_mem_nhds hV))⟩
  obtain ⟨U₂, hU₂, V₂, hV₂, hd_not_f⟩ :=
    hs.eventually_notMem_closure_chronologicalFuture hd_not.1
  obtain ⟨U₃, hU₃, V₃, hV₃, hd_not_p⟩ :=
    hs.eventually_notMem_closure_chronologicalPast hd_not.2
  obtain ⟨U, hU_sub, hU_open, haU⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hU₃))
  obtain ⟨x, hxU, hx_rec⟩ := mem_closure_iff.mp (hB_sub haB) U hU_open haU
  have hx_mem := hU_sub hxU
  refine ⟨x, hx_rec, hc_nhds x hx_mem.1, ?_⟩
  rw [closure_union, mem_union, not_or]
  exact ⟨hd_not_f x hx_mem.2.1 d (mem_of_mem_nhds hV₂),
    hd_not_p x hx_mem.2.2 d (mem_of_mem_nhds hV₃)⟩

end Helpers

/-! ### 1. Theorem `\ref{Thm_2.1}` (Birkhoff Center Component Dichotomy) -/

section MainResults

/-- **Theorem `\ref{Thm_2.1}`**: under hypotheses **(H1)–(H4)**, every connected component
$B = \mathrm{conn}(\mathcal{B}(\varphi), a_0)$ of the Birkhoff center $\mathcal{B}(\varphi)$ is
either strongly ordered or unordered. -/
theorem birkhoffCenter_connectedComponent_dichotomy
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (a₀ : M) :
    IsStronglyConalOrderedSet C (connectedComponentIn (birkhoffCenter φ) a₀) ∨
      IsConalUnorderedSet C (connectedComponentIn (birkhoffCenter φ) a₀) := by
  by_cases ha₀ : a₀ ∈ birkhoffCenter φ
  swap
  · right
    rw [connectedComponentIn_eq_empty ha₀]
    intro _ _ hx
    exact False.elim hx
  by_contra hneither
  rw [not_or] at hneither
  rcases hneither with ⟨hnot_str, hnot_un⟩
  let B : Set M := connectedComponentIn (birkhoffCenter φ) a₀
  have hB_sub : B ⊆ birkhoffCenter φ := connectedComponentIn_subset _ _
  have hB_cl : IsClosed B := isClosed_connectedComponentIn (isClosed_birkhoffCenter φ) a₀
  have hB_conn : IsConnected B := ⟨⟨a₀, mem_connectedComponentIn ha₀⟩,
    isPreconnected_connectedComponentIn⟩
  obtain ⟨a, haB, ⟨c, hcB, hc_ord⟩, ⟨d, hdB, hd_not⟩⟩ :=
    exists_mem_birkhoffCenter_component_split hs hnot_str hnot_un
  obtain ⟨x, hx_rec, hc_x, hd_x⟩ :=
    exists_recurrent_split_of_birkhoffCenter_component_split hs hB_sub haB hc_ord hd_not
  have hdisj_empty_contradiction :
      (B ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) = ∅) → False := by
    intro hbd_empty
    let U₁ : Set M := chronologicalFuture C x ∪ chronologicalPast C x
    let U₂ : Set M := (closure (chronologicalFuture C x ∪ chronologicalPast C x))ᶜ
    have hU₁ : IsOpen U₁ := (hs.isOpen_chronologicalFuture x).union (hs.isOpen_chronologicalPast x)
    have hU₂ : IsOpen U₂ := isClosed_closure.isOpen_compl
    have hB_cov : B ⊆ U₁ ∪ U₂ := fun z hzB ↦ by
      by_cases hz₁ : z ∈ U₁
      · exact Or.inl hz₁
      · right
        intro hz_cl
        rw [closure_union] at hz_cl
        have hz_bd : z ∈ chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x := by
          rw [mem_union] at hz_cl hz₁ ⊢
          push Not at hz₁
          rcases hz_cl with hcf | hcp
          · exact Or.inl ⟨hcf, hz₁.1⟩
          · exact Or.inr ⟨hcp, hz₁.2⟩
        have hmem : z ∈ B ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) :=
          ⟨hzB, hz_bd⟩
        rw [hbd_empty] at hmem
        exact hmem
    have hdisj_inter : B ∩ (U₁ ∩ U₂) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ hz₁ hz₂
      exact hz₂ (subset_closure hz₁)
    obtain ⟨z, hz⟩ := hB_conn.isPreconnected U₁ U₂ hU₁ hU₂ hB_cov
      ⟨c, hcB, hc_x⟩ ⟨d, hdB, hd_x⟩
    rw [hdisj_inter] at hz
    exact hz
  by_cases hxB : x ∈ B
  · rcases hs.mem_chronological_self_dichotomy x with hx_int | hx_bd
    · have hbd_full := (hs.birkhoffCenter_inter_chronologicalBoundary hx_rec).2 (Or.inl hx_int.1)
      have hbd_empty : B ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) = ∅ :=
        subset_empty_iff.mp ((inter_subset_inter_left _ hB_sub).trans hbd_full.subset)
      exact hdisj_empty_contradiction hbd_empty
    · have hbd_full :
          birkhoffCenter φ ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) =
            {x} :=
        (hs.birkhoffCenter_inter_chronologicalBoundary hx_rec).1 (Or.inl hx_bd.1)
      let B_I : Set M := B ∩ closure (chronologicalFuture C x ∪ chronologicalPast C x)
      let B_K : Set M := B ∩ (chronologicalFuture C x ∪ chronologicalPast C x)ᶜ
      have hBI_cl : IsClosed B_I := hB_cl.inter isClosed_closure
      have hBK_cl : IsClosed B_K := hB_cl.inter
        ((hs.isOpen_chronologicalFuture x).union (hs.isOpen_chronologicalPast x)).isClosed_compl
      have hB_eq : B = B_I ∪ B_K := by
        ext z
        simp only [B_I, B_K, mem_union, mem_inter_iff, mem_compl_iff]
        constructor
        · intro hzB
          by_cases hzU : z ∈ chronologicalFuture C x ∪ chronologicalPast C x
          · exact Or.inl ⟨hzB, subset_closure hzU⟩
          · exact Or.inr ⟨hzB, hzU⟩
        · rintro (⟨hzB, _⟩ | ⟨hzB, _⟩) <;> exact hzB
      have hBIK_inter : B_I ∩ B_K = {x} := by
        ext z
        simp only [B_I, B_K, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
        constructor
        · rintro ⟨⟨hzB, hz_cl⟩, ⟨_, hz_not⟩⟩
          rw [closure_union, mem_union] at hz_cl
          rw [mem_union, not_or] at hz_not
          have hz_bd : z ∈ chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x := by
            rcases hz_cl with hcf | hcp
            · exact Or.inl ⟨hcf, hz_not.1⟩
            · exact Or.inr ⟨hcp, hz_not.2⟩
          have hz_mem : z ∈ birkhoffCenter φ ∩
              (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) :=
            ⟨hB_sub hzB, hz_bd⟩
          rwa [hbd_full, mem_singleton_iff] at hz_mem
        · intro hzx
          rw [hzx]
          have hx_cl : x ∈ closure (chronologicalFuture C x ∪ chronologicalPast C x) := by
            rw [closure_union]
            exact Or.inl hx_bd.1.1
          have hx_not : x ∉ chronologicalFuture C x ∪ chronologicalPast C x := by
            rw [mem_union, not_or]
            exact ⟨hx_bd.1.2, hx_bd.2.2⟩
          exact ⟨⟨hxB, hx_cl⟩, ⟨hxB, hx_not⟩⟩
      have hBI_conn : IsConnected B_I :=
        isConnected_piece_of_bridge_singleton hB_conn hBI_cl hBK_cl hB_eq hBIK_inter
      have hBK_conn : IsConnected B_K :=
        isConnected_piece_of_bridge_singleton hB_conn hBK_cl hBI_cl
          (union_comm B_I B_K ▸ hB_eq) (inter_comm B_I B_K ▸ hBIK_inter)
      have hxBK : x ∈ B_K := (hBIK_inter ▸ (mem_singleton x : x ∈ {x})).2
      have hdBK : d ∈ B_K := ⟨hdB, fun h ↦ hd_x (subset_closure h)⟩
      have hdx : d ≠ x := fun heq ↦ hd_x (by
        rw [heq, closure_union]
        exact Or.inl hx_bd.1.1)
      have hBK_nt : B_K.Nontrivial := ⟨d, hdBK, x, hxBK, hdx⟩
      have hx_in_c : x ∈ chronologicalPast C c ∪ chronologicalFuture C c := by
        simpa [mem_union, mem_chronologicalPast_iff_mem_chronologicalFuture,
          mem_chronologicalFuture_iff] using hc_x
      have hopen_c : IsOpen (chronologicalPast C c ∪ chronologicalFuture C c) :=
        (hs.isOpen_chronologicalPast c).union (hs.isOpen_chronologicalFuture c)
      obtain ⟨x', hx'_BK, hx'_ne, hx'_ord⟩ :=
        exists_mem_ne_of_isConnected_nontrivial_bc hBK_conn hBK_nt hopen_c hxBK hx_in_c
      have hx'_not_cl : x' ∉ closure (chronologicalFuture C x ∪ chronologicalPast C x) := by
        intro hx'_cl
        have hx'_in : x' ∈ B_I ∩ B_K := ⟨⟨hx'_BK.1, hx'_cl⟩, hx'_BK⟩
        rw [hBIK_inter, mem_singleton_iff] at hx'_in
        exact hx'_ne hx'_in
      let W : Set M := ({x}ᶜ : Set M) ∩
        (chronologicalPast C c ∪ chronologicalFuture C c) ∩
        (closure (chronologicalFuture C x ∪ chronologicalPast C x))ᶜ
      have hW_open : IsOpen W :=
        (isClosed_singleton.isOpen_compl.inter hopen_c).inter isClosed_closure.isOpen_compl
      obtain ⟨x_star, hx_star_W, hx_star_rec⟩ :=
        mem_closure_iff.mp (hB_sub hx'_BK.1) W hW_open ⟨⟨hx'_ne, hx'_ord⟩, hx'_not_cl⟩
      have hx_star_ne : x_star ≠ x := hx_star_W.1.1
      have hc_xstar : c ∈ chronologicalFuture C x_star ∪ chronologicalPast C x_star := by
        simpa [mem_union, mem_chronologicalPast_iff_mem_chronologicalFuture,
          mem_chronologicalFuture_iff] using hx_star_W.1.2
      have hc_BI : c ∈ B_I := ⟨hcB, subset_closure hc_x⟩
      have hx_BI : x ∈ B_I := (hBIK_inter ▸ (mem_singleton x : x ∈ {x})).1
      have hx_not_ord : x ∉ chronologicalFuture C x_star ∪ chronologicalPast C x_star := by
        intro h
        have h' : x_star ∈ chronologicalFuture C x ∪ chronologicalPast C x := by
          simpa [mem_union, mem_chronologicalPast_iff_mem_chronologicalFuture,
            mem_chronologicalFuture_iff, or_comm] using h
        exact hx_star_W.2 (subset_closure h')
      have hx_not_bd : x ∉ chronologicalFutureBoundary C x_star ∪
          chronologicalPastBoundary C x_star := by
        intro hbd
        rcases hs.mem_chronological_self_dichotomy x_star with h_int | h_bd
        · have heq := (hs.birkhoffCenter_inter_chronologicalBoundary hx_star_rec).2 (Or.inl h_int.1)
          have hmem : x ∈ birkhoffCenter φ ∩
              (chronologicalFutureBoundary C x_star ∪ chronologicalPastBoundary C x_star) :=
            ⟨hB_sub hxB, hbd⟩
          rw [heq] at hmem
          exact hmem
        · have heq := (hs.birkhoffCenter_inter_chronologicalBoundary hx_star_rec).1 (Or.inl h_bd.1)
          have hmem : x ∈ birkhoffCenter φ ∩
              (chronologicalFutureBoundary C x_star ∪ chronologicalPastBoundary C x_star) :=
            ⟨hB_sub hxB, hbd⟩
          rw [heq, mem_singleton_iff] at hmem
          exact hx_star_ne hmem.symm
      have hx_not_cl : x ∉ closure (chronologicalFuture C x_star ∪ chronologicalPast C x_star) := by
        intro hcl
        rw [closure_union, mem_union] at hcl
        rw [mem_union, not_or] at hx_not_ord
        rcases hcl with hcf | hcp
        · exact hx_not_bd (Or.inl ⟨hcf, hx_not_ord.1⟩)
        · exact hx_not_bd (Or.inr ⟨hcp, hx_not_ord.2⟩)
      let Ustar : Set M := chronologicalFuture C x_star ∪ chronologicalPast C x_star
      have hUstar_open : IsOpen Ustar :=
        (hs.isOpen_chronologicalFuture x_star).union (hs.isOpen_chronologicalPast x_star)
      obtain ⟨z, hz_BI, hz_fr⟩ := isConnected_exists_mem_frontier_of_nonempty_inter
        hBI_conn hUstar_open ⟨c, hc_BI, hc_xstar⟩ ⟨x, hx_BI, hx_not_cl⟩
      rcases hz_fr with ⟨hz_cl, hz_not⟩
      rw [closure_union, mem_union] at hz_cl
      rw [mem_union, not_or] at hz_not
      have hz_bd : z ∈ chronologicalFutureBoundary C x_star ∪
          chronologicalPastBoundary C x_star := by
        rcases hz_cl with hcf | hcp
        · exact Or.inl ⟨hcf, hz_not.1⟩
        · exact Or.inr ⟨hcp, hz_not.2⟩
      have hz_xstar : z = x_star := by
        rcases hs.mem_chronological_self_dichotomy x_star with h_int | h_bd
        · have heq := (hs.birkhoffCenter_inter_chronologicalBoundary hx_star_rec).2 (Or.inl h_int.1)
          have hmem : z ∈ birkhoffCenter φ ∩
              (chronologicalFutureBoundary C x_star ∪ chronologicalPastBoundary C x_star) :=
            ⟨hB_sub hz_BI.1, hz_bd⟩
          rw [heq] at hmem
          exact False.elim hmem
        · have heq := (hs.birkhoffCenter_inter_chronologicalBoundary hx_star_rec).1 (Or.inl h_bd.1)
          have hmem : z ∈ birkhoffCenter φ ∩
              (chronologicalFutureBoundary C x_star ∪ chronologicalPastBoundary C x_star) :=
            ⟨hB_sub hz_BI.1, hz_bd⟩
          rwa [heq, mem_singleton_iff] at hmem
      exact hx_star_W.2 (hz_xstar ▸ hz_BI.2)
  · have hbd_empty : B ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z ⟨hzB, hz_bd⟩
      rcases hs.mem_chronological_self_dichotomy x with h_int | h_bd
      · have heq := (hs.birkhoffCenter_inter_chronologicalBoundary hx_rec).2 (Or.inl h_int.1)
        have hmem : z ∈ birkhoffCenter φ ∩
            (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) :=
          ⟨hB_sub hzB, hz_bd⟩
        rw [heq] at hmem
        exact hmem
      · have heq := (hs.birkhoffCenter_inter_chronologicalBoundary hx_rec).1 (Or.inl h_bd.1)
        have hmem : z ∈ birkhoffCenter φ ∩
            (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) :=
          ⟨hB_sub hzB, hz_bd⟩
        rw [heq, mem_singleton_iff] at hmem
        exact hxB (hmem ▸ hzB)
    exact hdisj_empty_contradiction hbd_empty

/-- Connected-subset formulation of **Theorem `\ref{Thm_2.1}`**: every connected subset
$B \subseteq \mathcal{B}(\varphi)$ of the Birkhoff center is either strongly ordered or
unordered. -/
theorem birkhoffCenter_isConnected_subset_dichotomy
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {B : Set M}
    (hB_sub : B ⊆ birkhoffCenter φ) (hB_conn : IsConnected B) :
    IsStronglyConalOrderedSet C B ∨ IsConalUnorderedSet C B := by
  obtain ⟨a₀, ha₀⟩ := hB_conn.nonempty
  have hsub : B ⊆ connectedComponentIn (birkhoffCenter φ) a₀ :=
    hB_conn.isPreconnected.subset_connectedComponentIn ha₀ hB_sub
  exact (hs.birkhoffCenter_connectedComponent_dichotomy a₀).imp
    (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub)

/-! ### 2. Corollary `\ref{Thm_2.2}` (Invariant Measure Support Dichotomy) -/

/-- **Corollary `\ref{Thm_2.2}`**: under hypotheses **(H1)–(H4)**, for any $\varphi$-invariant
Borel probability measure $\mu$ on $M$, every connected component
$B = \mathrm{conn}(\mathrm{supp}(\mu), b_0)$ of $\mathrm{supp}(\mu)$ is either
strongly ordered or unordered. -/
theorem measureSupport_connectedComponent_dichotomy
    (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    [MeasurableSpace M] (μ : Measure M) [BorelSpace M] [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, MeasurePreserving (φ t) μ μ) (b₀ : M) :
    IsStronglyConalOrderedSet C (connectedComponentIn μ.support b₀) ∨
      IsConalUnorderedSet C (connectedComponentIn μ.support b₀) := by
  let _ : SecondCountableTopology M := secondCountableTopology_of_homogeneousSpace I_G G I M
  have hsupp : μ.support ⊆ birkhoffCenter φ := support_subset_birkhoffCenter φ μ hμ
  have hcomp : connectedComponentIn μ.support b₀ ⊆ connectedComponentIn (birkhoffCenter φ) b₀ :=
    connectedComponentIn_mono b₀ hsupp
  exact (hs.birkhoffCenter_connectedComponent_dichotomy b₀).imp
    (fun h ↦ h.mono hcomp) (fun h ↦ h.mono hcomp)

/-- Connected-subset formulation of **Corollary `\ref{Thm_2.2}`**: for any $\varphi$-invariant
Borel probability measure $\mu$ on $M$, every connected subset
$B \subseteq \mathrm{supp}(\mu)$ is either strongly ordered or unordered. -/
theorem measureSupport_isConnected_subset_dichotomy
    (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    [MeasurableSpace M] (μ : Measure M) [BorelSpace M] [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, MeasurePreserving (φ t) μ μ)
    {B : Set M} (hB_sub : B ⊆ μ.support) (hB_conn : IsConnected B) :
    IsStronglyConalOrderedSet C B ∨ IsConalUnorderedSet C B := by
  let _ : SecondCountableTopology M := secondCountableTopology_of_homogeneousSpace I_G G I M
  have hsupp : μ.support ⊆ birkhoffCenter φ := support_subset_birkhoffCenter φ μ hμ
  exact hs.birkhoffCenter_isConnected_subset_dichotomy (hB_sub.trans hsupp) hB_conn

end MainResults

end IsHomogeneousSDPSystem

end Papers.arxiv_2608_14980

end
