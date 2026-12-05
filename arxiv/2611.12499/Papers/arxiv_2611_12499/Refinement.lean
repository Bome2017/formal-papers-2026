module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fern\'andez-Duque, "Dynamic
   Topological Completeness for $\mathbb R^2$", arXiv:2611.12499,
   https://arxiv.org/abs/2611.12499v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12499.DynamicSequences

/-!
# Extensions and Limits of Dynamic Sequences

Formalization of the inductive refinement, extension, and limit lemmas from Section 6 of David
Fern\'andez-Duque, *Dynamic Topological Completeness for $\mathbb R^2$* (`arXiv:2611.12499`):

- `Lemma \ref{prev}` (`exists_epsExtendibleRefinement`): adding $\varepsilon$-dense balls
  avoiding $\mathrm{im}(\Phi^{n-1})$ while preserving $\varepsilon$-extendibility.
- `Lemma \ref{next}` (`exists_epsExtension`): pinching newly added balls onto new branches of
  $\Phi^{n+1}$ inside $\Theta^{n+1}$ while extending `f` within $\varepsilon$ of the boundary
  distance.
- `Corollary \ref{cor}` (`exists_epsDense_dynSeq`): building an $\varepsilon$-dense dynamic
  sequence $\check{\Omega}$ extending $\Omega$ across all levels $n \in \mathbb{N}$.
- `Lemma \ref{isdyn}` (`dynSeqLimit_isDynamic`): taking the $m \to \infty$ uniform limit of a
  Cauchy chain of dynamic sequences to obtain a continuous limit map `f` and strong dense
  sequences at every level $n \in \mathbb{N}$.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

open DTLFormula

section RefinementHelpers

private lemma interior_axisSegment_empty (b : AxisSegment) : interior b.toSet = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hx_mem : x ∈ b.toSet := interior_subset hx
  cases hh : b.isHoriz
  · rw [b.mem_toSet_of_vert hh] at hx_mem
    let y : Plane := mkPlane (x 0 + r / 2) (x 1)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [y, Fin.sum_univ_two, PiLp.sub_apply, mkPlane_zero, mkPlane_one,
        add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by linarith : 0 ≤ r / 2)]
      linarith
    have hy_mem : y ∈ b.toSet := interior_subset (hr_sub hy_ball)
    rw [b.mem_toSet_of_vert hh] at hy_mem
    have hy0 : y 0 = x 0 + r / 2 := by simp [y]
    linarith [hy_mem.1, hx_mem.1]
  · rw [b.mem_toSet_of_horiz hh] at hx_mem
    let y : Plane := mkPlane (x 0) (x 1 + r / 2)
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [y, Fin.sum_univ_two, PiLp.sub_apply, mkPlane_zero, mkPlane_one,
        sub_self, add_sub_cancel_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by linarith : 0 ≤ r / 2)]
      linarith
    have hy_mem : y ∈ b.toSet := interior_subset (hr_sub hy_ball)
    rw [b.mem_toSet_of_horiz hh] at hy_mem
    have hy1 : y 1 = x 1 + r / 2 := by simp [y]
    linarith [hy_mem.1, hx_mem.1]

private lemma interior_union_empty_of_isClosed {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA_closed : IsClosed A) (hA_int : interior A = ∅) (hB_int : interior B = ∅) :
    interior (A ∪ B) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hnotA : ¬ (interior (A ∪ B) ⊆ A) := by
    intro hsub
    have h_empty := (interior_mono hsub).trans_eq hA_int
    rw [interior_interior] at h_empty
    exact h_empty hx
  rw [Set.not_subset] at hnotA
  obtain ⟨y, hy_int, hy_notA⟩ := hnotA
  have hy_in : y ∈ interior (A ∪ B) \ A := ⟨hy_int, hy_notA⟩
  have hopen : IsOpen (interior (A ∪ B) \ A) := isOpen_interior.sdiff hA_closed
  have hsubB : interior (A ∪ B) \ A ⊆ B := fun z ⟨hz1, hz2⟩ ↦
    (interior_subset hz1).resolve_left hz2
  have hy_intB : y ∈ interior B := (interior_maximal hsubB hopen) hy_in
  rw [hB_int] at hy_intB
  exact hy_intB

private lemma isClosed_segmentTree_im (Φ : SegmentTree) (hΦ : Φ.branches.Finite) :
    IsClosed Φ.im := by
  have hEq : Φ.im = ⋃ b ∈ hΦ.toFinset, b.toSet := by
    ext y; simp [SegmentTree.mem_im_iff]
  rw [hEq]
  exact hΦ.toFinset.finite_toSet.isClosed_biUnion fun b _ ↦ b.isClosed_toSet

private lemma interior_segmentTree_im_empty (Φ : SegmentTree) (hΦ : Φ.branches.Finite) :
    interior Φ.im = ∅ := by
  classical
  have hEq : Φ.im = ⋃ b ∈ hΦ.toFinset, b.toSet := by
    ext y; simp [SegmentTree.mem_im_iff]
  rw [hEq]
  induction hΦ.toFinset using Finset.induction_on with
  | empty => simp
  | @insert b S _ ih =>
    rw [Finset.set_biUnion_insert]
    exact interior_union_empty_of_isClosed b.isClosed_toSet (interior_axisSegment_empty b) ih

private lemma exists_epsGrid_closure_mem_avoiding {W : Type*} (lim : (ℕ → W) → W)
    {Θ : OpenBallTree} (hΘ : Θ.balls.Finite) (ω : OpenBall → W) {ε : ℝ} (hε : 0 < ε)
    {E : Set Plane} (hE_closed : IsClosed E) (hE_int : interior E = ∅)
    (hGridFin : (epsGrid ε (Θ.treeInterior \ E)).Finite)
    {x : Plane} (hx : x ∈ Θ.root.toSet) :
    ∃ (C : Set Plane) (hC : C ∈ epsGrid ε (Θ.treeInterior \ E)), x ∈ closure C ∧
      ∀ y : Plane, ∀ hy : y ∈ C,
        dotOmega lim Θ ω
          ⟨y, Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC hy).1⟩ =
          ω (Θ.minBallOfFinite hΘ x hx) := by
  classical
  let B₀ := Θ.minBallOfFinite hΘ x hx
  let U₀ : Set Plane := {z : Plane | ∃ hz : z ∈ Θ.treeInterior,
    Θ.minBallOfFinite hΘ z (Θ.treeInterior_subset_root hz) = B₀}
  have hU₀_open : IsOpen U₀ := isOpen_treeInterior_fiber hΘ B₀
  have hx_mem_cl : x ∈ closure (U₀ ∩ epsGridOpen ε (Θ.treeInterior \ E)) := by
    rw [Metric.mem_closure_iff]; intro δ hδ
    let S₁ : Finset OpenBall := hΘ.toFinset.filter (fun B ↦
      B ≠ B₀ ∧ B.toSet ⊂ B₀.toSet ∧ x ∉ closure B.toSet)
    let d₁ : ℝ := if hne : S₁.Nonempty then
      S₁.inf' hne (fun B ↦ dist x B.center - B.radius) else δ
    have hd₁ : 0 < d₁ := by
      dsimp only [d₁]; split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro B hBS
        have hnotcl : x ∉ closure B.toSet := (Finset.mem_filter.mp hBS).2.2.2
        rw [B.closure_toSet, Metric.mem_closedBall, not_le] at hnotcl
        linarith
      · exact hδ
    let S₂ : Finset OpenBall := hΘ.toFinset.filter (fun B ↦
      B ≠ B₀ ∧ B.toSet ⊂ B₀.toSet ∧ x ∈ closure B.toSet)
    have hS₂_card : S₂.card ≤ 1 := by
      rw [Finset.card_le_one]; intro B₁ hB1 B₂ hB2
      have hb1 := Finset.mem_filter.mp hB1; have hb2 := Finset.mem_filter.mp hB2
      have hx_not1 : x ∉ B₁.toSet := fun hx1 ↦ by
        have hsub := Θ.minBall_subset_of_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)
          ⟨hΘ.mem_toFinset.mp hb1.1, hx1⟩
        exact hb1.2.2.1.2 hsub
      have hx_not2 : x ∉ B₂.toSet := fun hx2 ↦ by
        have hsub := Θ.minBall_subset_of_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)
          ⟨hΘ.mem_toFinset.mp hb2.1, hx2⟩
        exact hb2.2.2.1.2 hsub
      exact Θ.disjoint_frontier B₁ (hΘ.mem_toFinset.mp hb1.1) B₂ (hΘ.mem_toFinset.mp hb2.1)
        ⟨x, ⟨hb1.2.2.2, fun hi ↦ hx_not1 (B₁.isOpen_toSet.interior_eq ▸ hi)⟩,
            ⟨hb2.2.2.2, fun hi ↦ hx_not2 (B₂.isOpen_toSet.interior_eq ▸ hi)⟩⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp B₀.isOpen_toSet x
      (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).2
    let ρ : ℝ := min (min δ r₀) d₁
    have hρ_pos : 0 < ρ := lt_min (lt_min hδ hr₀_pos) hd₁
    obtain ⟨z, hz_ball, hz_not_S₂⟩ :
        ∃ z ∈ Metric.ball x ρ, ∀ B ∈ S₂, z ∉ closure B.toSet := by
      by_cases hS₂_ne : S₂.Nonempty
      · obtain ⟨B', hB'⟩ := hS₂_ne
        have hS₂_eq : S₂ = {B'} := by
          ext B; constructor
          · intro hB; rw [Finset.mem_singleton]
            exact Finset.card_le_one.mp hS₂_card B hB B' hB'
          · intro hB; rw [Finset.mem_singleton] at hB; exact hB ▸ hB'
        have hb' := Finset.mem_filter.mp hB'
        have hx_cl' : x ∈ closure B'.toSet := hb'.2.2.2
        have hx_not' : x ∉ B'.toSet := fun hx' ↦ by
          have hsub := Θ.minBall_subset_of_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)
            ⟨hΘ.mem_toFinset.mp hb'.1, hx'⟩
          exact hb'.2.2.1.2 hsub
        have hB'_ss : B'.toSet ⊂ B₀.toSet := hb'.2.2.1
        have hEq_or_lt : dist x B'.center = B'.radius := by
          rw [B'.closure_toSet, Metric.mem_closedBall] at hx_cl'
          rw [OpenBall.mem_toSet, not_lt] at hx_not'
          exact le_antisymm hx_cl' hx_not'
        have hpos_rad : 0 < B'.radius := B'.radius_pos
        let t := min (ρ / 2) B'.radius
        have ht_pos : 0 < t := lt_min (by positivity) hpos_rad
        let u : Plane := B'.center - x
        have hu_norm : ‖u‖ = B'.radius := by rw [← dist_eq_norm, dist_comm, hEq_or_lt]
        let z : Plane := x - (t / B'.radius) • u
        have hz_dist_x : dist z x = t := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, Real.norm_eq_abs,
            abs_of_pos (div_pos ht_pos hpos_rad), div_mul_cancel₀ _ hpos_rad.ne']
        have hz_dist_c : dist z B'.center = B'.radius + t := by
          have hEq : z - B'.center = (1 + t / B'.radius) • (x - B'.center) := by
            simp only [z, u]; module
          rw [dist_eq_norm, hEq, norm_smul, ← dist_eq_norm, hEq_or_lt, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          field_simp [hpos_rad.ne']
        refine ⟨z, Metric.mem_ball.mpr (by
          rw [hz_dist_x]; linarith [min_le_left (ρ / 2) B'.radius]), fun B hB ↦ ?_⟩
        rw [hS₂_eq, Finset.mem_singleton] at hB; rw [hB]
        rw [B'.closure_toSet, Metric.mem_closedBall, not_le, hz_dist_c]
        linarith
      · exact ⟨x, Metric.mem_ball_self hρ_pos, fun B hB ↦ False.elim (hS₂_ne ⟨B, hB⟩)⟩
    have hz_U₀ : z ∈ U₀ := by
      have hz_B₀ : z ∈ B₀.toSet := hr₀_sub (Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_right _ _)) hz_ball)
      have hz_not_sub : ∀ B ∈ Θ.balls, B.toSet ⊂ B₀.toSet → z ∉ closure B.toSet := by
        intro B hB hss
        have hne : B ≠ B₀ := fun h ↦ hss.2 (h ▸ Set.Subset.rfl)
        by_cases hxcl : x ∈ closure B.toSet
        · exact hz_not_S₂ B (Finset.mem_filter.mpr ⟨hΘ.mem_toFinset.mpr hB, hne, hss, hxcl⟩)
        · rw [B.closure_toSet, Metric.mem_closedBall, not_le]
          have hS1 : B ∈ S₁ := Finset.mem_filter.mpr ⟨hΘ.mem_toFinset.mpr hB, hne, hss, hxcl⟩
          have hd_le : d₁ ≤ dist x B.center - B.radius := by
            dsimp only [d₁]; split_ifs with hne
            · exact Finset.inf'_le _ hS1
            · exact False.elim (hne ⟨B, hS1⟩)
          have hz_d : dist z x < ρ := Metric.mem_ball.mp hz_ball
          have htri := dist_triangle x z B.center
          rw [dist_comm z x] at hz_d
          have : ρ ≤ d₁ := min_le_right _ _
          linarith
      have hz_int : z ∈ Θ.treeInterior := by
        refine ⟨Θ.subset_root B₀
          (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1 hz_B₀, fun hfr ↦ ?_⟩
        simp only [Set.mem_iUnion] at hfr; obtain ⟨B', hB', hzB'⟩ := hfr
        by_cases hinter : (B'.toSet ∩ B₀.toSet).Nonempty
        · rcases Θ.nested_or_disjoint hB'
              (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1 hinter with hsub | hsub
          · by_cases hEq : B' = B₀
            · rw [hEq] at hzB'
              exact hzB'.2 (by rw [B₀.isOpen_toSet.interior_eq]; exact hz_B₀)
            · have hss : B'.toSet ⊂ B₀.toSet :=
                ⟨hsub, fun h2 ↦ hEq (OpenBall.toSet_inj (Set.Subset.antisymm hsub h2))⟩
              exact hz_not_sub B' hB' hss (frontier_subset_closure hzB')
          · have hcl := Θ.closure_subset_of_ssubset
              (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1 hB'
              (fun h ↦ by
                rw [← h] at hzB'
                exact hzB'.2 (by rw [(Θ.minBall x _).isOpen_toSet.interior_eq]; exact hz_B₀))
              hsub
            exact hzB'.2 (by rw [B'.isOpen_toSet.interior_eq]; exact hcl (subset_closure hz_B₀))
        · have hdisj : Disjoint B'.toSet B₀.toSet := Set.disjoint_left.mpr
            fun w hw1 hw2 ↦ hinter ⟨w, hw1, hw2⟩
          have hz_cl : z ∈ closure B'.toSet := frontier_subset_closure hzB'
          obtain ⟨w, hw1, hw2⟩ := Metric.mem_closure_iff.mp hz_cl
            (B₀.radius - dist z B₀.center) (sub_pos.mpr (OpenBall.mem_toSet.mp hz_B₀))
          exact Set.disjoint_left.mp hdisj hw1 (OpenBall.mem_toSet.mpr
            (lt_of_le_of_lt (dist_triangle w z B₀.center) (by rw [dist_comm w z]; linarith)))
      refine ⟨hz_int, Θ.minBall_eq_of_subset_and_mem (Θ.mem_dom_of_finite hΘ
        (Θ.treeInterior_subset_root hz_int))
        ⟨(Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1, hz_B₀⟩
        fun B' hB' ↦ ?_⟩
      rcases Θ.nested_or_disjoint hB'.1 (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx)).1
        ⟨z, hB'.2, hz_B₀⟩ with hsub | hsub
      · by_cases hEq : B' = B₀
        · rw [hEq]
        · exact False.elim (hz_not_sub B' hB'.1 ⟨hsub, fun h2 ↦
            hEq (OpenBall.toSet_inj (Set.Subset.antisymm hsub h2))⟩ (subset_closure hB'.2))
      · exact hsub
    have hV_open : IsOpen ((U₀ \ E) ∩ Metric.ball x δ) :=
      (hU₀_open.sdiff hE_closed).inter Metric.isOpen_ball
    have hV_ne : ((U₀ \ E) ∩ Metric.ball x δ).Nonempty := by
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      have hsubE : U₀ ∩ Metric.ball x δ ⊆ E := fun q ⟨hqU, hqB⟩ ↦ by
        by_contra hqE
        have : q ∈ (U₀ \ E) ∩ Metric.ball x δ := ⟨⟨hqU, hqE⟩, hqB⟩
        rw [hEmp] at this; exact this
      have hne : (U₀ ∩ Metric.ball x δ).Nonempty :=
        ⟨z, hz_U₀, Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz_ball⟩
      have hint := interior_maximal hsubE (hU₀_open.inter Metric.isOpen_ball) hne.choose_spec
      rw [hE_int] at hint
      exact hint
    have hbox_dense : Dense (⋃ (n : ℤ) (m : ℤ), gridBox ε n m) := by
      rw [dense_iff_inter_open]; intro S hSopen ⟨s, hs⟩
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hSopen s hs
      have hcoord : ∀ u : ℝ, ∃ v ∈ Set.Ioo (u - η / 2) (u + η / 2), ∃ n : ℤ,
          (n : ℝ) * ε < v ∧ v < ((n : ℝ) + 1) * ε := by
        intro u
        let k : ℤ := Int.floor (u / ε)
        have hk_le : (k : ℝ) * ε ≤ u := (le_div_iff₀ hε).mp (Int.floor_le (u / ε))
        have hk_lt : u < ((k : ℝ) + 1) * ε :=
          (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (u / ε))
        by_cases hlt : (k : ℝ) * ε < u
        · exact ⟨u, ⟨by linarith, by linarith⟩, k, hlt, hk_lt⟩
        · have heq : (k : ℝ) * ε = u := le_antisymm hk_le (not_lt.mp hlt)
          let d := min (η / 4) (ε / 2)
          have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
          exact ⟨u + d, ⟨by linarith, by linarith [min_le_left (η / 4) (ε / 2)]⟩, k,
            by linarith, by linarith [min_le_right (η / 4) (ε / 2)]⟩
      obtain ⟨x₀, hx₀_ball, n, hnx1, hnx2⟩ := hcoord (s 0)
      obtain ⟨y₀, hy₀_ball, m, hmy1, hmy2⟩ := hcoord (s 1)
      let q' : Plane := mkPlane x₀ y₀
      have hq'_S : q' ∈ S := hη_sub (Metric.mem_ball.mpr (by
        have hsq : dist q' s ^ 2 < η ^ 2 := by
          rw [dist_sq_plane]; simp only [q', mkPlane_zero, mkPlane_one]
          have h0 : (x₀ - s 0) ^ 2 < (η / 2) ^ 2 := by nlinarith [hx₀_ball.1, hx₀_ball.2]
          have h1 : (y₀ - s 1) ^ 2 < (η / 2) ^ 2 := by nlinarith [hy₀_ball.1, hy₀_ball.2]
          nlinarith
        nlinarith [dist_nonneg (x := q') (y := s), hη_pos]))
      exact ⟨q', hq'_S, Set.mem_iUnion.mpr
        ⟨n, Set.mem_iUnion.mpr ⟨m, hnx1, hnx2, hmy1, hmy2⟩⟩⟩
    obtain ⟨w', ⟨⟨hw'_U₀, hw'_notE⟩, hw'_ball⟩, hw'_grid⟩ :=
      dense_iff_inter_open.mp hbox_dense ((U₀ \ E) ∩ Metric.ball x δ) hV_open hV_ne
    exact ⟨w', ⟨hw'_U₀, ⟨hw'_U₀.1, hw'_notE⟩, hw'_grid⟩,
      by rw [dist_comm]; exact Metric.mem_ball.mp hw'_ball⟩
  let S : Finset (Set Plane) := hGridFin.toFinset.filter (fun C ↦ (C ∩ U₀).Nonempty)
  have hSub : U₀ ∩ epsGridOpen ε (Θ.treeInterior \ E) ⊆ ⋃ C ∈ S, C := by
    intro y ⟨hyU₀, hyG⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨hGridFin.mem_toFinset.mpr ⟨y, hyG, rfl⟩,
        ⟨y, mem_connectedComponentIn hyG, hyU₀⟩⟩) (mem_connectedComponentIn hyG)
  have hx_biUnion : x ∈ closure (⋃ C ∈ S, C) := closure_mono hSub hx_mem_cl
  simp_rw [← Finset.mem_coe] at hx_biUnion
  rw [S.finite_toSet.closure_biUnion] at hx_biUnion
  obtain ⟨C, hCS, hxC⟩ := Set.mem_iUnion₂.mp hx_biUnion
  have hC_grid : C ∈ epsGrid ε (Θ.treeInterior \ E) :=
    hGridFin.mem_toFinset.mp (Finset.mem_filter.mp hCS).1
  obtain ⟨y₀, hy₀C, hy₀U₀⟩ := (Finset.mem_filter.mp hCS).2
  refine ⟨C, hC_grid, hxC, fun y hyC ↦ ?_⟩
  have hC_sub_int : C ⊆ Θ.treeInterior := (mem_epsGrid_subset_left hC_grid).trans Set.sdiff_subset
  have hEq1 : dotOmega lim Θ ω ⟨y, Θ.treeInterior_subset_root (hC_sub_int hyC)⟩ =
      dotOmega lim Θ ω ⟨y₀, Θ.treeInterior_subset_root (hC_sub_int hy₀C)⟩ :=
    dotOmega_const_on_connected lim hΘ ω hC_sub_int (isConnected_mem_epsGrid hC_grid).isPreconnected
      hyC hy₀C
  have hEq2 : dotOmega lim Θ ω ⟨y₀, Θ.treeInterior_subset_root (hC_sub_int hy₀C)⟩ = ω B₀ := by
    rw [dotOmega_of_dom lim Θ ω
      (Θ.mem_dom_of_finite hΘ (Θ.treeInterior_subset_root (hC_sub_int hy₀C)))]
    congr 1
    exact hy₀U₀.2
  exact hEq1.trans hEq2

private lemma shrink_epsRefinement {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (lim : (ℕ → W) → W)
    {Θ : OpenBallTree} (hΘ : Θ.balls.Finite) (ω : OpenBall → W) (hω : IsBallTreeCont R Θ ω)
    {ε : ℝ} (hε : 0 < ε)
    {E : Set Plane} (hE_closed : IsClosed E) (hE_int : interior E = ∅)
    (hGridFin : (epsGrid (ε / 2) (Θ.treeInterior \ E)).Finite)
    {Θ₁ : OpenBallTree} {ω₁ : OpenBall → W}
    (h₁_fin : Θ₁.balls.Finite) (h₁_sub : Θ.balls ⊆ Θ₁.balls) (_h₁_root : Θ₁.root = Θ.root)
    (h₁_cell : ∀ B ∈ Θ₁.balls \ Θ.balls, ∃ C ∈ epsGrid (ε / 2) (Θ.treeInterior \ E),
      Metric.closedBall B.center (2 * B.radius) ⊆ C)
    (h₁_disj : ∀ B₀ ∈ Θ₁.balls \ Θ.balls, ∀ B₁ ∈ Θ₁.balls \ Θ.balls, B₀ ≠ B₁ →
      Disjoint (Metric.closedBall B₀.center (2 * B₀.radius))
        (Metric.closedBall B₁.center (2 * B₁.radius)))
    (h₁_cont : IsBallTreeCont R Θ₁ ω₁)
    (h₁_old : ∀ B ∈ Θ.balls, ω₁ B = ω B)
    (h₁_succ : ∀ (C : Set Plane) (hC : C ∈ epsGrid (ε / 2) (Θ.treeInterior \ E)),
      ∀ x : Plane, ∀ hx : x ∈ C, ∀ w : W,
        R (dotOmega lim Θ ω ⟨x, Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC hx).1⟩) w →
          ∃ B ∈ Θ₁.balls \ Θ.balls, Metric.closedBall B.center (2 * B.radius) ⊆ C ∧ ω₁ B = w)
    (rMax : OpenBall → ℝ) (hrMax_pos : ∀ B ∈ Θ₁.balls \ Θ.balls, 0 < rMax B)
    (hrMax_le : ∀ B ∈ Θ₁.balls \ Θ.balls, rMax B ≤ B.radius) :
    ∃ (Θ' : OpenBallTree) (ω' : OpenBall → W) (shrinkMap : OpenBall → OpenBall),
      Θ'.balls.Finite ∧
      Θ.balls ⊆ Θ'.balls ∧
      Θ'.root = Θ.root ∧
      (∀ B ∈ Θ₁.balls \ Θ.balls,
        (shrinkMap B).center = B.center ∧
        (shrinkMap B).radius = rMax B ∧
        shrinkMap B ∈ Θ'.balls \ Θ.balls ∧
        ω' (shrinkMap B) = ω₁ B) ∧
      (∀ B' ∈ Θ'.balls \ Θ.balls, ∃ B ∈ Θ₁.balls \ Θ.balls, shrinkMap B = B') ∧
      IsBallTreeCont R Θ' ω' ∧
      (∀ B ∈ Θ.balls, ω' B = ω B) ∧
      IsStrongEpsDense R Θ Θ' ω' ε := by
  classical
  let shrinkMap (B : OpenBall) : OpenBall :=
    if hB : B ∈ Θ₁.balls \ Θ.balls then ⟨B.center, rMax B, hrMax_pos B hB⟩ else B
  have hshrink_eq : ∀ B (hB : B ∈ Θ₁.balls \ Θ.balls),
      shrinkMap B = ⟨B.center, rMax B, hrMax_pos B hB⟩ := fun B hB ↦ by
    dsimp only [shrinkMap]; split_ifs; rfl
  have hshrink_cb : ∀ B ∈ Θ₁.balls \ Θ.balls,
      Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) ⊆
        Metric.closedBall B.center (2 * B.radius) := fun B hB ↦ by
    rw [hshrink_eq B hB]
    exact Metric.closedBall_subset_closedBall (by linarith [hrMax_le B hB])
  have hshrink_cl_sub_C : ∀ B ∈ Θ₁.balls \ Θ.balls,
      ∃ C ∈ epsGrid (ε / 2) (Θ.treeInterior \ E),
        Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) ⊆ C := fun B hB ↦
    let ⟨C, hC, hcb⟩ := h₁_cell B hB
    ⟨C, hC, (hshrink_cb B hB).trans hcb⟩
  have hshrink_not_old : ∀ B ∈ Θ₁.balls \ Θ.balls, shrinkMap B ∉ Θ.balls := fun B hB hmem ↦ by
    obtain ⟨C, hC, hcb⟩ := hshrink_cl_sub_C B hB
    have hcl_int : closure (shrinkMap B).toSet ⊆ Θ.treeInterior := fun z hz ↦ by
      rw [(shrinkMap B).closure_toSet] at hz
      have hcb2 : Metric.closedBall (shrinkMap B).center (shrinkMap B).radius ⊆
          Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) :=
        Metric.closedBall_subset_closedBall (by linarith [(shrinkMap B).radius_pos])
      exact (mem_epsGrid_subset_left hC (hcb (hcb2 hz))).1
    obtain ⟨z, hzfr⟩ := (shrinkMap B).nonempty_frontier
    exact (hcl_int (frontier_subset_closure hzfr)).2 (Set.mem_biUnion hmem hzfr)
  have hshrink_inj : Set.InjOn shrinkMap (Θ₁.balls \ Θ.balls) := fun B₁ h1 B₂ h2 heq ↦ by
    by_contra hne
    have hdisj := h₁_disj B₁ h1 B₂ h2 hne
    have hc1 : (shrinkMap B₁).center ∈ Metric.closedBall B₁.center (2 * B₁.radius) :=
      hshrink_cb B₁ h1 (Metric.mem_closedBall_self (by linarith [(shrinkMap B₁).radius_pos]))
    have hc2 : (shrinkMap B₂).center ∈ Metric.closedBall B₂.center (2 * B₂.radius) :=
      hshrink_cb B₂ h2 (Metric.mem_closedBall_self (by linarith [(shrinkMap B₂).radius_pos]))
    rw [heq] at hc1
    exact Set.disjoint_left.mp hdisj hc1 hc2
  let newFin : Finset OpenBall := (h₁_fin.sdiff (s := Θ₁.balls) (t := Θ.balls)).toFinset.image
    shrinkMap
  have hnewFin_mem : ∀ B', B' ∈ newFin ↔ ∃ B ∈ Θ₁.balls \ Θ.balls, shrinkMap B = B' := by
    intro B'; simp [newFin]
  let Θ' : OpenBallTree :=
    { balls := Θ.balls ∪ (newFin : Set OpenBall)
      root := Θ.root
      root_mem := Or.inl Θ.root_mem
      subset_root := by
        rintro B' (hB' | hB')
        · exact Θ.subset_root B' hB'
        · obtain ⟨B, hB, rfl⟩ := (hnewFin_mem B').mp (Finset.mem_coe.mp hB')
          obtain ⟨C, hC, hcb⟩ := hshrink_cl_sub_C B hB
          intro z hz
          have hz_cb : z ∈ Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(shrinkMap B).radius_pos])
              (Metric.ball_subset_closedBall hz)
          exact Θ.treeInterior_subset_root (mem_epsGrid_subset_left hC (hcb hz_cb)).1
      disjoint_frontier := by
        rintro B₁' (h1 | h1) B₂' (h2 | h2) ⟨z, hz1, hz2⟩
        · exact Θ.disjoint_frontier B₁' h1 B₂' h2 ⟨z, hz1, hz2⟩
        · obtain ⟨B, hB, rfl⟩ := (hnewFin_mem B₂').mp (Finset.mem_coe.mp h2)
          obtain ⟨C, hC, hcb⟩ := hshrink_cl_sub_C B hB
          exfalso
          have hz_cb : z ∈ Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(shrinkMap B).radius_pos])
              ((shrinkMap B).closure_toSet ▸ frontier_subset_closure hz2)
          exact (mem_epsGrid_subset_left hC (hcb hz_cb)).1.2 (Set.mem_biUnion h1 hz1)
        · obtain ⟨B, hB, rfl⟩ := (hnewFin_mem B₁').mp (Finset.mem_coe.mp h1)
          obtain ⟨C, hC, hcb⟩ := hshrink_cl_sub_C B hB
          exfalso
          have hz_cb : z ∈ Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) :=
            Metric.closedBall_subset_closedBall (by linarith [(shrinkMap B).radius_pos])
              ((shrinkMap B).closure_toSet ▸ frontier_subset_closure hz1)
          exact (mem_epsGrid_subset_left hC (hcb hz_cb)).1.2 (Set.mem_biUnion h2 hz2)
        · obtain ⟨B₁, hB1, rfl⟩ := (hnewFin_mem B₁').mp (Finset.mem_coe.mp h1)
          obtain ⟨B₂, hB2, rfl⟩ := (hnewFin_mem B₂').mp (Finset.mem_coe.mp h2)
          by_cases hEq : B₁ = B₂
          · subst hEq; rfl
          · exfalso
            have hz1_cb : z ∈ Metric.closedBall B₁.center (2 * B₁.radius) :=
              hshrink_cb B₁ hB1 (Metric.closedBall_subset_closedBall
                (by linarith [(shrinkMap B₁).radius_pos])
                ((shrinkMap B₁).closure_toSet ▸ frontier_subset_closure hz1))
            have hz2_cb : z ∈ Metric.closedBall B₂.center (2 * B₂.radius) :=
              hshrink_cb B₂ hB2 (Metric.closedBall_subset_closedBall
                (by linarith [(shrinkMap B₂).radius_pos])
                ((shrinkMap B₂).closure_toSet ▸ frontier_subset_closure hz2))
            exact Set.disjoint_left.mp (h₁_disj B₁ hB1 B₂ hB2 hEq) hz1_cb hz2_cb
      finite_diam_ge := fun _ _ ↦ (hΘ.union newFin.finite_toSet).subset (fun _ h ↦ h.1) }
  let ω' : OpenBall → W := fun B' ↦
    if B' ∈ Θ.balls then ω B'
    else if h : ∃ B ∈ Θ₁.balls \ Θ.balls, shrinkMap B = B' then ω₁ h.choose else ω B'
  have hω'_old : ∀ B ∈ Θ.balls, ω' B = ω B := fun B hB ↦ by
    dsimp only [ω']; split_ifs; rfl
  have hω'_new : ∀ B ∈ Θ₁.balls \ Θ.balls, ω' (shrinkMap B) = ω₁ B := fun B hB ↦ by
    dsimp only [ω']
    split_ifs with h1 h2
    · exfalso; exact hshrink_not_old B hB h1
    · have hch := h2.choose_spec
      exact congrArg ω₁ (hshrink_inj hch.1 hB hch.2)
    · exfalso; exact h2 ⟨B, hB, rfl⟩
  have hΘ'_fin : Θ'.balls.Finite := hΘ.union newFin.finite_toSet
  have hΘ'_sub : Θ.balls ⊆ Θ'.balls := Set.subset_union_left
  have hΘ'_cont : IsBallTreeCont R Θ' ω' := by
    intro B₁' hB1' B₂' hB2' hss
    rcases hB1' with h1 | h1 <;> rcases hB2' with h2 | h2
    · rw [hω'_old B₁' h1, hω'_old B₂' h2]; exact hω B₁' h1 B₂' h2 hss
    · obtain ⟨B, hB, rfl⟩ := (hnewFin_mem B₂').mp (Finset.mem_coe.mp h2)
      rw [hω'_old B₁' h1, hω'_new B hB, ← h₁_old B₁' h1]
      have hc_in : B.center ∈ B₁'.toSet := by
        have hc := hss (shrinkMap B).center_mem_toSet
        rwa [hshrink_eq B hB] at hc
      have hB_sub_B1 : B.toSet ⊆ B₁'.toSet := by
        rcases Θ₁.nested_or_disjoint hB.1 (h₁_sub h1)
            ⟨B.center, B.center_mem_toSet, hc_in⟩ with hsub | hsub
        · exact hsub
        · exfalso
          obtain ⟨C, hC, hcb⟩ := h₁_cell B hB
          obtain ⟨z, hzfr⟩ := B₁'.nonempty_frontier
          have hz_cb : z ∈ Metric.closedBall B.center (2 * B.radius) := by
            rw [Metric.mem_closedBall]
            have hcl : z ∈ closure B₁'.toSet := frontier_subset_closure hzfr
            rw [B₁'.closure_toSet, Metric.mem_closedBall] at hcl
            have hrad : B₁'.radius ≤ B.radius := by
              have hc2 : B₁'.center + B₁'.radius • mkPlane 1 0 ∈ closure B₁'.toSet := by
                rw [B₁'.closure_toSet, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
                  norm_smul, norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
                  abs_of_pos B₁'.radius_pos]
              have hc3 : B₁'.center - B₁'.radius • mkPlane 1 0 ∈ closure B₁'.toSet := by
                rw [B₁'.closure_toSet, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left,
                  norm_neg, norm_smul, norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
                  abs_of_pos B₁'.radius_pos]
              have hclB : closure B₁'.toSet ⊆ closure B.toSet := closure_mono hsub
              have hcl1 := hclB hc2
              have hcl2 := hclB hc3
              rw [B.closure_toSet, Metric.mem_closedBall] at hcl1 hcl2
              rw [dist_comm] at hcl1 hcl2
              have htri := dist_triangle (B₁'.center + B₁'.radius • mkPlane 1 0) B.center
                (B₁'.center - B₁'.radius • mkPlane 1 0)
              rw [dist_comm (B₁'.center + B₁'.radius • mkPlane 1 0) B.center] at htri
              have hdist : dist (B₁'.center + B₁'.radius • mkPlane 1 0)
                  (B₁'.center - B₁'.radius • mkPlane 1 0) = 2 * B₁'.radius := by
                rw [dist_eq_norm]
                have heq : (B₁'.center + B₁'.radius • mkPlane 1 0) -
                    (B₁'.center - B₁'.radius • mkPlane 1 0) =
                    (2 * B₁'.radius) • mkPlane 1 0 := by module
                rw [heq, norm_smul, norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
                  abs_of_pos (mul_pos zero_lt_two B₁'.radius_pos)]
              linarith
            have htri := dist_triangle z B₁'.center B.center
            have hcen := OpenBall.mem_toSet.mp (hsub B₁'.center_mem_toSet)
            linarith
          exact (mem_epsGrid_subset_left hC (hcb hz_cb)).1.2 (Set.mem_biUnion h1 hzfr)
      exact h₁_cont B₁' (h₁_sub h1) B hB.1 hB_sub_B1
    · obtain ⟨B, hB, rfl⟩ := (hnewFin_mem B₁').mp (Finset.mem_coe.mp h1)
      obtain ⟨C, hC, hcb⟩ := hshrink_cl_sub_C B hB
      exfalso
      obtain ⟨z, hzfr⟩ := B₂'.nonempty_frontier
      have hz_cl : z ∈ closure B₂'.toSet := frontier_subset_closure hzfr
      have hz_cl2 : z ∈ closure (shrinkMap B).toSet := closure_mono hss hz_cl
      have hz_cb : z ∈ Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) := by
        rw [(shrinkMap B).closure_toSet] at hz_cl2
        exact Metric.closedBall_subset_closedBall (by linarith [(shrinkMap B).radius_pos]) hz_cl2
      exact (mem_epsGrid_subset_left hC (hcb hz_cb)).1.2 (Set.mem_biUnion h2 hzfr)
    · obtain ⟨B₁, hB1, rfl⟩ := (hnewFin_mem B₁').mp (Finset.mem_coe.mp h1)
      obtain ⟨B₂, hB2, rfl⟩ := (hnewFin_mem B₂').mp (Finset.mem_coe.mp h2)
      by_cases hEq : B₁ = B₂
      · subst hEq; exact refl_of R _
      · exfalso
        have hdisj := h₁_disj B₁ hB1 B₂ hB2 hEq
        have hc1 : (shrinkMap B₂).center ∈ Metric.closedBall B₁.center (2 * B₁.radius) :=
          hshrink_cb B₁ hB1 (Metric.ball_subset_closedBall (Metric.ball_subset_ball
            (by linarith [(shrinkMap B₁).radius_pos]) (hss (shrinkMap B₂).center_mem_toSet)))
        have hc2 : (shrinkMap B₂).center ∈ Metric.closedBall B₂.center (2 * B₂.radius) :=
          hshrink_cb B₂ hB2 (Metric.mem_closedBall_self (by linarith [(shrinkMap B₂).radius_pos]))
        exact Set.disjoint_left.mp hdisj hc1 hc2
  have hdiam_new : ∀ B ∈ Θ₁.balls \ Θ.balls, (shrinkMap B).diam < ε := fun B hB ↦ by
    obtain ⟨C, hC, hcb⟩ := hshrink_cl_sub_C B hB
    rw [OpenBall.diam_def]
    obtain ⟨p, hp, rfl⟩ := hC
    obtain ⟨n, m, _, hEq⟩ := mem_epsGrid_eq_component_box (half_pos hε) hp
    have hsub_box : (shrinkMap B).toSet ⊆ gridBox (ε / 2) n m := fun z hz ↦ by
      have hzC : z ∈ connectedComponentIn (epsGridOpen (ε / 2) (Θ.treeInterior \ E)) p :=
        hcb (Metric.closedBall_subset_closedBall
          (by linarith [(shrinkMap B).radius_pos]) (Metric.ball_subset_closedBall hz))
      rw [hEq] at hzC
      exact ((connectedComponentIn_subset _ p) hzC).2
    let q₁ : Plane := (shrinkMap B).center + ((shrinkMap B).radius / 2) • mkPlane 1 0
    let q₂ : Plane := (shrinkMap B).center - ((shrinkMap B).radius / 2) • mkPlane 1 0
    have hq1_mem : q₁ ∈ (shrinkMap B).toSet := by
      rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos (shrinkMap B).radius_pos)]
      linarith [(shrinkMap B).radius_pos]
    have hq2_mem : q₂ ∈ (shrinkMap B).toSet := by
      rw [OpenBall.mem_toSet, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos (shrinkMap B).radius_pos)]
      linarith [(shrinkMap B).radius_pos]
    have hq1 := hsub_box hq1_mem; have hq2 := hsub_box hq2_mem
    have hdiff : q₁ 0 - q₂ 0 = (shrinkMap B).radius := by simp [q₁, q₂]
    have hrad_lt : (shrinkMap B).radius < ε / 2 := by
      linarith [hq1.1, hq1.2.1, hq2.1, hq2.2.1, hdiff]
    linarith
  have hdense : IsStrongEpsDense R Θ Θ' ω' ε := by
    refine ⟨hΘ'_fin, fun hfin' x hx₀ hx₁ w hRw ↦ ?_, fun B' hB' ↦ ?_⟩
    · let Bmin := Θ'.minBallOfFinite hfin' x hx₁
      let B₀ := Θ.minBallOfFinite hΘ x hx₀
      have hBmin_sub : Bmin.toSet ⊆ B₀.toSet :=
        Θ'.minBall_subset_of_mem_ancestors (Θ'.mem_dom_of_finite hfin' hx₁)
          ⟨hΘ'_sub (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx₀)).1,
            (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx₀)).2⟩
      have hRB0_min : R (ω B₀) (ω' Bmin) := by
        rw [← hω'_old B₀ (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx₀)).1]
        exact hΘ'_cont B₀ (hΘ'_sub (Θ.minBall_mem_ancestors (Θ.mem_dom_of_finite hΘ hx₀)).1)
          Bmin (Θ'.minBall_mem_ancestors (Θ'.mem_dom_of_finite hfin' hx₁)).1 hBmin_sub
      have hRB0_w : R (ω B₀) w := trans_of R hRB0_min hRw
      obtain ⟨C, hC, hxC, hdotC⟩ :=
        exists_epsGrid_closure_mem_avoiding lim hΘ ω (half_pos hε) hE_closed hE_int hGridFin hx₀
      obtain ⟨y₀, hy₀C⟩ := (isConnected_mem_epsGrid hC).nonempty
      have hRw' : R (dotOmega lim Θ ω ⟨y₀, Θ.treeInterior_subset_root
          (mem_epsGrid_subset_left hC hy₀C).1⟩) w := by
        rw [hdotC y₀ hy₀C]; exact hRB0_w
      obtain ⟨B, hB, hcb, hω1⟩ := h₁_succ C hC y₀ hy₀C w hRw'
      have hC_ball : C ⊆ Metric.ball x ε := by
        have := epsGrid_subset_ball_two_mul (half_pos hε) hC hxC
        rwa [show 2 * (ε / 2) = ε by ring] at this
      refine ⟨shrinkMap B, Or.inr (Finset.mem_coe.mpr ((hnewFin_mem _).mpr ⟨B, hB, rfl⟩)),
        (hω'_new B hB).trans hω1, fun z hz ↦ ?_⟩
      exact hC_ball (hcb (hshrink_cb B hB (Metric.closedBall_subset_closedBall
        (by linarith [(shrinkMap B).radius_pos]) (Metric.ball_subset_closedBall hz))))
    · rcases hB'.1 with h_old | h_new
      · exact False.elim (hB'.2 h_old)
      · obtain ⟨B, hB, rfl⟩ := (hnewFin_mem B').mp (Finset.mem_coe.mp h_new)
        exact hdiam_new B hB
  refine ⟨Θ', ω', shrinkMap, hΘ'_fin, hΘ'_sub, rfl, fun B hB ↦ ?_, fun B' hB' ↦ ?_,
    hΘ'_cont, hω'_old, hdense⟩
  · refine ⟨by rw [hshrink_eq B hB], by rw [hshrink_eq B hB], ?_, hω'_new B hB⟩
    exact ⟨Or.inr (Finset.mem_coe.mpr ((hnewFin_mem _).mpr ⟨B, hB, rfl⟩)), hshrink_not_old B hB⟩
  · rcases hB'.1 with h_old | h_new
    · exact False.elim (hB'.2 h_old)
    · exact (hnewFin_mem B').mp (Finset.mem_coe.mp h_new)

end RefinementHelpers

section PrevLemma

/-- Flat `Lemma \ref{prev}` (`DTLR2.tex:789–827`): refines any finite `(Θ₀, ω₀)` to
`(Θtilde, ωtilde)` which is `ε`-dense over `(Θ₀, ω₀)`, avoids `E`, and has pairwise disjoint
`2 * B` balls on which `Θ₀.minBall` is constant and `f₀` varies by `< (ε / 3) * distToBoundary`. -/
theorem exists_epsExtendibleRefinement_flat {W : Type*} {R : W → W → Prop} [IsPreorder W R]
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Θ₀ Θ₁ : OpenBallTree) (hΘ₀ : Θ₀.balls.Finite) (hΘ₁ : Θ₁.balls.Finite)
    (ω₀ : OpenBall → W) (hω₀ : IsBallTreeCont R Θ₀ ω₀)
    (f₀ : Plane → Plane) (hf₀_cont : ContinuousOn f₀ Θ₀.root.toSet)
    (hf₀_maps : Set.MapsTo f₀ Θ₀.root.toSet Θ₁.root.toSet)
    (E : Set Plane) (hE_closed : IsClosed E) (hE_int : interior E = ∅)
    {ε : ℝ} (hε : 0 < ε)
    (hGridFin : (epsGrid (ε / 2) (Θ₀.treeInterior \ E)).Finite) :
    ∃ (Θtilde : OpenBallTree) (ωtilde : OpenBall → W),
      IsStrongEpsDense R Θ₀ Θtilde ωtilde ε ∧
      Θtilde.balls.Finite ∧
      Θ₀.balls ⊆ Θtilde.balls ∧
      Θtilde.root = Θ₀.root ∧
      (∀ B ∈ Θ₀.balls, ωtilde B = ω₀ B) ∧
      IsBallTreeCont R Θtilde ωtilde ∧
      (∀ B ∈ Θtilde.balls \ Θ₀.balls, Disjoint (Metric.ball B.center (2 * B.radius)) E) ∧
      (∀ B ∈ Θtilde.balls \ Θ₀.balls, ∀ B' ∈ Θtilde.balls \ Θ₀.balls,
        (Metric.ball B.center (2 * B.radius) ∩ Metric.ball B'.center (2 * B'.radius)).Nonempty →
          B = B') ∧
      (∀ B ∈ Θtilde.balls \ Θ₀.balls, Metric.ball B.center (2 * B.radius) ⊆ Θ₀.root.toSet) ∧
      (∀ B ∈ Θtilde.balls \ Θ₀.balls,
        (∀ z ∈ Metric.ball B.center (2 * B.radius),
          ∀ (hz : z ∈ Θ₀.root.toSet) (hc : B.center ∈ Θ₀.root.toSet),
            Θ₀.minBall z (Θ₀.mem_dom_of_finite hΘ₀ hz) =
              Θ₀.minBall B.center (Θ₀.mem_dom_of_finite hΘ₀ hc)) ∧
        (∀ (hc : B.center ∈ Θ₀.root.toSet),
          f₀ '' Metric.ball B.center (2 * B.radius) ⊆
            Metric.ball (f₀ B.center)
              (ε / 3 * distToBoundary (f₀ B.center)
                (Θ₁.minBall (f₀ B.center) (Θ₁.mem_dom_of_finite hΘ₁ (hf₀_maps hc)))))) := by
  classical
  obtain ⟨Θ₁', ω₁', h₁_fin, h₁_sub, h₁_root, h₁_cell, h₁_disj, h₁_cont, h₁_old, h₁_succ⟩ :=
    exists_epsRefinement_avoiding hlf lim Θ₀ hΘ₀ ω₀ hω₀ (half_pos hε) hE_closed hGridFin
  have hB_in_root : ∀ B ∈ Θ₁'.balls \ Θ₀.balls, B.center ∈ Θ₀.root.toSet := fun B hB ↦ by
    obtain ⟨C, hC, hcb⟩ := h₁_cell B hB
    exact Θ₀.treeInterior_subset_root
      (mem_epsGrid_subset_left hC (hcb (Metric.mem_closedBall_self (by linarith [B.radius_pos])))).1
  have hr_spec : ∀ B : OpenBall, ∃ r > 0, B ∈ Θ₁'.balls \ Θ₀.balls → r ≤ B.radius ∧
      (∀ (hc : B.center ∈ Θ₀.root.toSet),
        f₀ '' Metric.ball B.center (2 * r) ⊆
          Metric.ball (f₀ B.center)
            (ε / 3 * distToBoundary (f₀ B.center)
              (Θ₁.minBall (f₀ B.center) (Θ₁.mem_dom_of_finite hΘ₁ (hf₀_maps hc))))) := by
    intro B
    by_cases hB : B ∈ Θ₁'.balls \ Θ₀.balls
    · have hc : B.center ∈ Θ₀.root.toSet := hB_in_root B hB
      let C_B := Θ₁.minBall (f₀ B.center) (Θ₁.mem_dom_of_finite hΘ₁ (hf₀_maps hc))
      have hd_pos : 0 < ε / 3 * distToBoundary (f₀ B.center) C_B := by
        have : 0 < distToBoundary (f₀ B.center) C_B :=
          distToBoundary_pos_iff.mpr (Θ₁.minBall_mem_ancestors _).2
        positivity
      have hcont : ContinuousAt f₀ B.center :=
        hf₀_cont.continuousAt (Θ₀.root.isOpen_toSet.mem_nhds hc)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.continuousAt_iff.mp hcont _ hd_pos
      let r := min (B.radius / 2) (δ / 3)
      refine ⟨r, lt_min (half_pos B.radius_pos) (by positivity),
        fun _ ↦ ⟨by linarith [B.radius_pos, min_le_left (B.radius / 2) (δ / 3)], ?_⟩⟩
      rintro hc' y ⟨z, hz, rfl⟩
      rw [Metric.mem_ball] at hz ⊢
      exact hδ_sub (by have : r ≤ δ / 3 := min_le_right _ _; linarith)
    · exact ⟨1, one_pos, fun h ↦ False.elim (hB h)⟩
  let rMax (B : OpenBall) : ℝ := (hr_spec B).choose
  have hrMax_pos : ∀ B ∈ Θ₁'.balls \ Θ₀.balls, 0 < rMax B := fun B _ ↦ (hr_spec B).choose_spec.1
  have hrMax_le : ∀ B ∈ Θ₁'.balls \ Θ₀.balls, rMax B ≤ B.radius :=
    fun B hB ↦ ((hr_spec B).choose_spec.2 hB).1
  obtain ⟨Θtilde, ωtilde, shrinkMap, hΘt_fin, hΘt_sub, hΘt_root, hshrink_info, hshrink_surj,
      hΘt_cont, hωt_old, hdense⟩ :=
    shrink_epsRefinement lim hΘ₀ ω₀ hω₀ hε hE_closed hE_int hGridFin
      h₁_fin h₁_sub h₁_root h₁_cell h₁_disj h₁_cont h₁_old h₁_succ rMax hrMax_pos hrMax_le
  have hnew_shrink_cb : ∀ B ∈ Θ₁'.balls \ Θ₀.balls,
      ∃ C ∈ epsGrid (ε / 2) (Θ₀.treeInterior \ E),
        Metric.closedBall (shrinkMap B).center (2 * (shrinkMap B).radius) ⊆ C := by
    intro B hB
    obtain ⟨C, hC, hcb⟩ := h₁_cell B hB
    rw [(hshrink_info B hB).1, (hshrink_info B hB).2.1]
    exact ⟨C, hC, (Metric.closedBall_subset_closedBall (by linarith [hrMax_le B hB])).trans hcb⟩
  have hnew_shrink_disj : ∀ B₁ ∈ Θ₁'.balls \ Θ₀.balls, ∀ B₂ ∈ Θ₁'.balls \ Θ₀.balls,
      B₁ ≠ B₂ → Disjoint (Metric.ball (shrinkMap B₁).center (2 * (shrinkMap B₁).radius))
        (Metric.ball (shrinkMap B₂).center (2 * (shrinkMap B₂).radius)) := by
    intro B₁ h1 B₂ h2 hne
    refine (h₁_disj B₁ h1 B₂ h2 hne).mono ?_ ?_
    · rw [(hshrink_info B₁ h1).1, (hshrink_info B₁ h1).2.1]
      exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hrMax_le B₁ h1]))
    · rw [(hshrink_info B₂ h2).1, (hshrink_info B₂ h2).2.1]
      exact Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hrMax_le B₂ h2]))
  refine ⟨Θtilde, ωtilde, hdense, hΘt_fin, hΘt_sub, hΘt_root, hωt_old, hΘt_cont,
    fun B' hB' ↦ ?_, fun B₁' h1 B₂' h2 ⟨z, hz1, hz2⟩ ↦ ?_, fun B' hB' z hz ↦ ?_,
    fun B' hB' ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := hshrink_surj B' hB'
    obtain ⟨C, hC, hcb⟩ := hnew_shrink_cb B hB
    rw [Set.disjoint_left]; intro z hzB hzE
    exact (mem_epsGrid_subset_left hC (hcb (Metric.ball_subset_closedBall hzB))).2 hzE
  · obtain ⟨B₁, hB1, rfl⟩ := hshrink_surj B₁' h1
    obtain ⟨B₂, hB2, rfl⟩ := hshrink_surj B₂' h2
    by_contra hne
    exact Set.disjoint_left.mp (hnew_shrink_disj B₁ hB1 B₂ hB2 (fun h ↦ hne (congrArg shrinkMap h)))
      hz1 hz2
  · obtain ⟨B, hB, rfl⟩ := hshrink_surj B' hB'
    obtain ⟨C, hC, hcb⟩ := hnew_shrink_cb B hB
    exact Θ₀.treeInterior_subset_root
      (mem_epsGrid_subset_left hC (hcb (Metric.ball_subset_closedBall hz))).1
  · obtain ⟨B, hB, rfl⟩ := hshrink_surj B' hB'
    refine ⟨fun z hz hz_root hc_root ↦ ?_, fun hc_root ↦ ?_⟩
    · obtain ⟨C, hC, hcb⟩ := hnew_shrink_cb B hB
      have hC_avoid : ∀ B_anc ∈ Θ₀.balls, ∀ q ∈ C, q ∉ frontier B_anc.toSet :=
        fun B_anc hBa q hq hfr ↦
          (mem_epsGrid_subset_left hC hq).1.2 (Set.mem_biUnion hBa hfr)
      have hconn := (isConnected_mem_epsGrid hC).isPreconnected
      have hzC : z ∈ C := hcb (Metric.ball_subset_closedBall hz)
      have hcC : (shrinkMap B).center ∈ C :=
        hcb (Metric.mem_closedBall_self (by linarith [(shrinkMap B).radius_pos]))
      let B₀ := Θ₀.minBall (shrinkMap B).center (Θ₀.mem_dom_of_finite hΘ₀ hc_root)
      have hB₀_mem := (Θ₀.minBall_mem_ancestors (Θ₀.mem_dom_of_finite hΘ₀ hc_root)).1
      have hC_sub : ∀ B_anc ∈ Θ₀.balls, C ⊆ B_anc.toSet ∨ Disjoint C B_anc.toSet := by
        intro B_anc hBa
        by_cases hhit : (C ∩ B_anc.toSet).Nonempty
        · left; by_contra hnot; rw [Set.not_subset] at hnot; obtain ⟨y, hyC, hy_not⟩ := hnot
          have hcov : C ⊆ B_anc.toSet ∪ (closure B_anc.toSet)ᶜ := fun q hq ↦ by
            by_cases hqm : q ∈ B_anc.toSet
            · exact Or.inl hqm
            · right; intro hcl
              exact hC_avoid B_anc hBa q hq
                ⟨hcl, fun hi ↦ hqm (B_anc.isOpen_toSet.interior_eq ▸ hi)⟩
          rcases hconn.subset_or_subset B_anc.isOpen_toSet isClosed_closure.isOpen_compl
              (Set.disjoint_left.mpr fun q hq1 hq2 ↦ hq2 (subset_closure hq1)) hcov with hA | hB'
          · exact hy_not (hA hyC)
          · exact hB' hhit.choose_spec.1 (subset_closure hhit.choose_spec.2)
        · right; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit)
      have hz_B₀ : z ∈ B₀.toSet := by
        rcases hC_sub B₀ hB₀_mem with hsub | hdisj
        · exact hsub hzC
        · exact False.elim (Set.disjoint_left.mp hdisj hcC
            (Θ₀.minBall_mem_ancestors (Θ₀.mem_dom_of_finite hΘ₀ hc_root)).2)
      have hmin_z : (Θ₀.minBall z (Θ₀.mem_dom_of_finite hΘ₀ hz_root)).toSet ⊆ B₀.toSet :=
        Θ₀.minBall_subset_of_mem_ancestors (Θ₀.mem_dom_of_finite hΘ₀ hz_root) ⟨hB₀_mem, hz_B₀⟩
      have hB₀_sub_z :
          B₀.toSet ⊆ (Θ₀.minBall z (Θ₀.mem_dom_of_finite hΘ₀ hz_root)).toSet := by
        let B₁ := Θ₀.minBall z (Θ₀.mem_dom_of_finite hΘ₀ hz_root)
        have hB1_mem := (Θ₀.minBall_mem_ancestors (Θ₀.mem_dom_of_finite hΘ₀ hz_root)).1
        rcases hC_sub B₁ hB1_mem with hsub1 | hdisj1
        · exact Θ₀.minBall_subset_of_mem_ancestors (Θ₀.mem_dom_of_finite hΘ₀ hc_root)
            ⟨hB1_mem, hsub1 hcC⟩
        · exact False.elim (Set.disjoint_left.mp hdisj1 hzC
            (Θ₀.minBall_mem_ancestors (Θ₀.mem_dom_of_finite hΘ₀ hz_root)).2)
      exact OpenBall.toSet_inj (Set.Subset.antisymm hmin_z hB₀_sub_z)
    · have hcen_eq : (shrinkMap B).center = B.center := (hshrink_info B hB).1
      have hrad_eq : (shrinkMap B).radius = rMax B := (hshrink_info B hB).2.1
      have hc_B : B.center ∈ Θ₀.root.toSet := hcen_eq ▸ hc_root
      simpa only [hcen_eq, hrad_eq] using ((hr_spec B).choose_spec.2 hB).2 hc_B

/-- Helper: finiteness of `(epsGrid δ (Θ.treeInterior \ Φ.im))` for finite `Θ` and `Φ`. -/
lemma epsGrid_finite_diff_segmentTree {δ : ℝ} (hδ : 0 < δ) (Θ : OpenBallTree)
    (hΘ : Θ.balls.Finite) (Φ : SegmentTree) (hΦ : Φ.branches.Finite) :
    (epsGrid δ (Θ.treeInterior \ Φ.im)).Finite := by
  let H : Set (ℝ × ℝ × ℝ) :=
    (fun b : AxisSegment ↦ (b.fixed, b.lo, b.hi)) '' {b ∈ Φ.branches | b.isHoriz = true}
  let V : Set (ℝ × ℝ × ℝ) :=
    (fun b : AxisSegment ↦ (b.fixed, b.lo, b.hi)) '' {b ∈ Φ.branches | b.isHoriz = false}
  have hH : H.Finite := (hΦ.subset fun b hb ↦ (Set.mem_sep_iff.mp hb).1).image _
  have hV : V.Finite := (hΦ.subset fun b hb ↦ (Set.mem_sep_iff.mp hb).1).image _
  have hEq : Φ.im = (⋃ s ∈ H, horizSeg s) ∪ (⋃ s ∈ V, vertSeg s) := by
    ext y
    simp only [SegmentTree.mem_im_iff, Set.mem_union, Set.mem_iUnion, Set.mem_image,
      Set.mem_ofPred_eq, H, V]
    constructor
    · rintro ⟨b, hb, hy⟩
      cases hh : b.isHoriz
      · right; refine ⟨(b.fixed, b.lo, b.hi), ⟨b, ⟨hb, hh⟩, rfl⟩, ?_⟩
        rw [mem_vertSeg_iff]; exact (b.mem_toSet_of_vert hh).mp hy
      · left; refine ⟨(b.fixed, b.lo, b.hi), ⟨b, ⟨hb, hh⟩, rfl⟩, ?_⟩
        rw [mem_horizSeg_iff]; exact (b.mem_toSet_of_horiz hh).mp hy
    · rintro (⟨s, ⟨b, ⟨hb, hh⟩, rfl⟩, hy⟩ | ⟨s, ⟨b, ⟨hb, hh⟩, rfl⟩, hy⟩)
      · exact ⟨b, hb, (b.mem_toSet_of_horiz hh).mpr (mem_horizSeg_iff.mp hy)⟩
      · exact ⟨b, hb, (b.mem_toSet_of_vert hh).mpr (mem_vertSeg_iff.mp hy)⟩
  rw [hEq]
  exact epsGrid_finite_diff_hv hδ Θ hΘ hH hV

/-- **`Lemma \ref{prev}` (`DTLR2.tex:789–827`)** for `Ω.Theta n`: returns `(Θtilde, ωtilde)` which
is `ε`-dense in `Ω.Theta n` and `IsEpsExtendible` over `(Ω.Theta n, Ω.omega)`. -/
theorem exists_epsExtendibleRefinement {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Θtilde : OpenBallTree) (ωtilde : OpenBall → W),
      IsStrongEpsDense R (Ω.Theta n) Θtilde ωtilde ε ∧
      IsEpsExtendible Ω hfin n Θtilde ωtilde ε := by
  classical
  let E : Set Plane := if 0 < n then (Ω.Phi (n - 1)).im else ∅
  have hE_closed : IsClosed E := by
    dsimp only [E]; split_ifs
    · exact isClosed_segmentTree_im _ (Ω.Phi_branches_finite hfin (n - 1))
    · exact isClosed_empty
  have hE_int : interior E = ∅ := by
    dsimp only [E]; split_ifs
    · exact interior_segmentTree_im_empty _ (Ω.Phi_branches_finite hfin (n - 1))
    · exact interior_empty
  have hGridFin : (epsGrid (ε / 2) ((Ω.Theta n).treeInterior \ E)).Finite := by
    dsimp only [E]; split_ifs with hn
    · exact epsGrid_finite_diff_segmentTree (half_pos hε) (Ω.Theta n) (hfin n)
        (Ω.Phi (n - 1)) (Ω.Phi_branches_finite hfin (n - 1))
    · simpa using epsGrid_finite (half_pos hε) (Ω.Theta n) (hfin n)
  obtain ⟨Θtilde, ωtilde, hdense, hfin_t, hsub_t, hroot_t, hω_old, hω_cont, hdisjE, hext1,
      h2root, hext3⟩ :=
    exists_epsExtendibleRefinement_flat hlf lim (Ω.Theta n) (Ω.Theta (n + 1))
      (hfin n) (hfin (n + 1)) Ω.omega (Ω.omega_cont n) Ω.f
      ((Ω.f_cont_at n).mono subset_closure)
      (fun x hx ↦ Ω.maps_root_of_finite hfin n hx) E hE_closed hE_int hε hGridFin
  refine ⟨Θtilde, ωtilde, hdense, ⟨hroot_t, hsub_t, hfin_t, hω_old, hω_cont, hext1, fun hn ↦ ?_,
    h2root, hext3⟩⟩
  refine isEmbedded_of_disjoint_new (Nat.sub_add_cancel hn ▸ Ω.embedded (n - 1))
    hroot_t hsub_t hfin_t fun B hB ↦ ?_
  have hE_eq : E = (Ω.Phi (n - 1)).im := by
    dsimp only [E]; split_ifs; rfl
  exact (hdisjE B hB).mono_left (Metric.ball_subset_ball (by linarith [B.radius_pos]))
    |>.mono_right (hE_eq ▸ Set.Subset.rfl)

end PrevLemma

end Papers.arxiv_2611_12499
