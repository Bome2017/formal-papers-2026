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

public import Papers.arxiv_2611_12499.Refinement

/-!
# Dynamic Extensions and Sequences

Formalization of `Lemma \ref{next}` from Section 6 of David Fern\'andez-Duque, *Dynamic
Topological Completeness for $\mathbb R^2$* (`arXiv:2611.12499`, `DTLR2.tex` lines 852–929):

- `Lemma \ref{next}` (`exists_epsExtension`): pinching newly added balls onto new branches of
  `\Phi^{n+1}` inside `\Theta^{n+1}` while extending `f` within `\varepsilon` of the boundary
  distance (`Lemma \ref{partial}` and `Corollary \ref{cor}` are in `SequenceLimits`).
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

open DTLFormula

section NextLemma

private lemma dist_lt_mul_distToBoundary {f₀_x f'_x c_m : Plane} {C_B : OpenBall}
    {ε r_m : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hdb_pos : 0 < distToBoundary c_m C_B)
    (hr_def : r_m = ε / 3 * distToBoundary c_m C_B)
    (hfx_bm : dist f₀_x c_m < r_m)
    (hlt : dist f'_x f₀_x < 2 * r_m) :
    dist f'_x f₀_x < ε * distToBoundary f₀_x C_B := by
  have habs := abs_distToBoundary_sub_le f₀_x c_m C_B
  set d_c : ℝ := distToBoundary c_m C_B
  set d_x : ℝ := distToBoundary f₀_x C_B
  have hdb_le : d_c ≤ d_x + dist f₀_x c_m := by
    have := (abs_le.mp habs).1; dsimp only [d_c, d_x] at *; linarith
  have hr_le_third : r_m ≤ 1 / 3 * d_c := by
    rw [hr_def]; exact mul_le_mul_of_nonneg_right (by linarith) hdb_pos.le
  have hdb_2 : (2 / 3 : ℝ) * d_c < d_x := by linarith
  have h2r : 2 * r_m = (2 / 3 : ℝ) * ε * d_c := by rw [hr_def]; ring
  have h2 : (2 / 3 : ℝ) * ε * d_c < ε * d_x := by nlinarith [hε, hdb_2]
  linarith

/-- Core construction for `exists_epsExtension_flat_avoid` valid for every `ε > 0`, returning the
repaired boundary-distance inequality `(1 - ε) * d(f₀ x, ∂ θ₁(f₀ x)) < d(f' x, ∂ θ₁(f₀ x))`
unconditionally together with `IsEpsExtension` whenever `ε ≤ 1`. -/
private lemma exists_epsExtension_flat_avoid_core {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R]
    (hg : ∀ u v, R u v → R (g u) (g v))
    (Θ₀ Θ₁ Θtilde : OpenBallTree) (Φ₁ : SegmentTree)
    (hΘ₀ : Θ₀.balls.Finite) (hΘ₁ : Θ₁.balls.Finite) (hΘ₁_root : Θ₁.root.radius = 1)
    (hΘt : Θtilde.balls.Finite) (hΦ₁ : Φ₁.branches.Finite)
    (ω₀ ω₁ ωtilde : OpenBall → W)
    (hω₁ : IsBallTreeCont R Θ₁ ω₁) (hωt : IsBallTreeCont R Θtilde ωtilde)
    (f₀ : Plane → Plane) (f₀_ : OpenBall → AxisSegment) (ι₁ : AxisSegment → OpenBall)
    (hmap₀ : IsTreeMap f₀ Θ₀ Φ₁ f₀_) (hemb₁ : IsEmbedded Φ₁ Θ₁ ι₁)
    (hinj₁ : Set.InjOn ι₁ Φ₁.branches)
    (hcomm₀ : ∀ B ∈ Θ₀.balls, g (ω₀ B) = ω₁ (ι₁ (f₀_ B)))
    (hf₀_cont : ContinuousOn f₀ (closure Θ₀.root.toSet))
    (hroot_eq : Θtilde.root = Θ₀.root) (hsub : Θ₀.balls ⊆ Θtilde.balls)
    (hω_eq : ∀ B ∈ Θ₀.balls, ωtilde B = ω₀ B)
    (hext1 : ∀ B ∈ Θtilde.balls \ Θ₀.balls, ∀ B' ∈ Θtilde.balls \ Θ₀.balls,
      (Metric.ball B.center (2 * B.radius) ∩ Metric.ball B'.center (2 * B'.radius)).Nonempty →
        B = B')
    (h2root : ∀ B ∈ Θtilde.balls \ Θ₀.balls, Metric.ball B.center (2 * B.radius) ⊆ Θ₀.root.toSet)
    {ε : ℝ} (hε : 0 < ε)
    (hext3 : ∀ B ∈ Θtilde.balls \ Θ₀.balls,
      (∀ z ∈ Metric.ball B.center (2 * B.radius),
        ∀ (hz : z ∈ Θ₀.root.toSet) (hc : B.center ∈ Θ₀.root.toSet),
          Θ₀.minBall z (Θ₀.mem_dom_of_finite hΘ₀ hz) =
            Θ₀.minBall B.center (Θ₀.mem_dom_of_finite hΘ₀ hc)) ∧
      (∀ (hc : B.center ∈ Θ₀.root.toSet),
        f₀ '' Metric.ball B.center (2 * B.radius) ⊆
          Metric.ball (f₀ B.center)
            (ε / 3 * distToBoundary (f₀ B.center)
              (Θ₁.minBall (f₀ B.center)
                (Θ₁.mem_dom_of_finite hΘ₁
                  (hemb₁.im_subset (hmap₀.maps_dom _ (Θ₀.mem_dom_of_finite hΘ₀ hc))).1)))))
    (rCap : Plane → ℝ) (hrCap : ∀ y, 0 < rCap y)
    (avoidPts : Finset Plane) (radScale : OpenBall → ℝ)
    (hrS : ∀ B, 1 < radScale B ∧ radScale B ≤ 2) :
    ∃ (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment)
      (Φ'₁ : SegmentTree) (Θ'₁ : OpenBallTree) (ι'₁ : AxisSegment → OpenBall)
      (ω'₁ : OpenBall → W),
      (Θ₀.balls ⊆ Θtilde.balls ∧ Θtilde.root = Θ₀.root ∧
        Θ₁.balls ⊆ Θ'₁.balls ∧ Θ'₁.root = Θ₁.root ∧
        Φ₁.branches ⊆ Φ'₁.branches ∧ Φ'₁.root = Φ₁.root ∧
        (∀ b ∈ Φ₁.branches, ι'₁ b = ι₁ b) ∧
        (∀ B ∈ Θ₀.balls, f'_ B = f₀_ B) ∧
        (∀ x ∈ Θ₀.root.toSet, dist (f' x) (f₀ x) < ε) ∧
        (∀ (hfin1 : Θ₁.balls.Finite), ∀ x ∈ Θ₀.root.toSet,
          ∀ (hfx : f₀ x ∈ Θ₁.root.toSet),
            (1 - ε) * distToBoundary (f₀ x) (Θ₁.minBallOfFinite hfin1 (f₀ x) hfx) <
              distToBoundary (f' x) (Θ₁.minBallOfFinite hfin1 (f₀ x) hfx))) ∧
      (ε ≤ 1 → IsEpsExtension Θ₀ Θ₁ Φ₁ f₀ f₀_ ι₁ Θtilde Θ'₁ Φ'₁ f' f'_ ι'₁ ε) ∧
      Θ'₁.balls.Finite ∧
      Φ'₁.branches.Finite ∧
      IsTreeMap f' Θtilde Φ'₁ f'_ ∧
      IsEmbedded Φ'₁ Θ'₁ ι'₁ ∧
      Set.InjOn ι'₁ Φ'₁.branches ∧
      IsBallTreeCont R Θ'₁ ω'₁ ∧
      (∀ B ∈ Θ₁.balls, ω'₁ B = ω₁ B) ∧
      (∀ B ∈ Θtilde.balls, g (ωtilde B) = ω'₁ (ι'₁ (f'_ B))) ∧
      ContinuousOn f' (closure Θ₀.root.toSet) ∧
      (∀ x ∈ (closure Θ₀.root.toSet) \ ⋃ B ∈ Θtilde.balls \ Θ₀.balls,
        Metric.ball B.center (radScale B * B.radius), f' x = f₀ x) ∧
      (∀ B' ∈ Θ'₁.balls \ Θ₁.balls,
        (∃ y, B'.radius ≤ rCap y ∧ dist B'.center y = B'.radius) ∧
        closure (Metric.ball B'.center (3 * B'.radius)) ⊆ Θ₁.root.toSet ∧
        (∀ p ∈ avoidPts, p ∉ closure (Metric.ball B'.center (3 * B'.radius))) ∧
        Disjoint B'.toSet Φ₁.im ∧
        (∀ B_old ∈ Θ₁.balls,
          closure (Metric.ball B'.center (3 * B'.radius)) ⊆ B_old.toSet ∨
            Disjoint (closure (Metric.ball B'.center (3 * B'.radius)))
              (closure B_old.toSet))) ∧
      (∀ B₁' ∈ Θ'₁.balls \ Θ₁.balls, ∀ B₂' ∈ Θ'₁.balls \ Θ₁.balls,
        (Metric.ball B₁'.center (3 * B₁'.radius) ∩
          Metric.ball B₂'.center (3 * B₂'.radius)).Nonempty → B₁' = B₂') ∧
      IsEmbedded Φ₁ Θ'₁ ι₁ ∧
      (∀ B ∈ Θtilde.balls \ Θ₀.balls, ∀ z ∈ B.toSet, ∀ (hc : B.center ∈ Θ₀.root.toSet),
        dist (f' z) (f₀ B.center) <
          ε / 3 * distToBoundary (f₀ B.center)
            (Θ₁.minBall (f₀ B.center)
              (Θ₁.mem_dom_of_finite hΘ₁
                (hemb₁.im_subset (hmap₀.maps_dom _ (Θ₀.mem_dom_of_finite hΘ₀ hc))).1))) := by
  classical
  let diffFin : Finset OpenBall := (hΘt.sdiff (s := Θtilde.balls) (t := Θ₀.balls)).toFinset
  let M : ℕ := diffFin.card
  let eFin : Fin M ≃ diffFin := (diffFin.equivFin).symm
  let B₁ (m : Fin M) : OpenBall := (eFin m).1
  have hB₁_mem : ∀ m, B₁ m ∈ Θtilde.balls \ Θ₀.balls := fun m ↦
    (hΘt.sdiff (s := Θtilde.balls) (t := Θ₀.balls)).mem_toFinset.mp (eFin m).2
  have hB₁_inj : Function.Injective B₁ := fun m₁ m₂ h ↦ eFin.injective (Subtype.ext h)
  have hB₁_surj : ∀ B ∈ Θtilde.balls \ Θ₀.balls, ∃ m, B₁ m = B := fun B hB ↦
    let ⟨m, hm⟩ := eFin.surjective
      ⟨B, (hΘt.sdiff (s := Θtilde.balls) (t := Θ₀.balls)).mem_toFinset.mpr hB⟩
    ⟨m, congrArg Subtype.val hm⟩
  have hB₁_2in_root : ∀ m, Metric.ball (B₁ m).center (2 * (B₁ m).radius) ⊆ Θ₀.root.toSet :=
    fun m ↦ h2root (B₁ m) (hB₁_mem m)
  have hB₁_c_root : ∀ m, (B₁ m).center ∈ Θ₀.root.toSet := fun m ↦
    hB₁_2in_root m (Metric.mem_ball_self (mul_pos zero_lt_two (B₁ m).radius_pos))
  let B_anc (m : Fin M) : OpenBall :=
    Θ₀.minBall (B₁ m).center (Θ₀.mem_dom_of_finite hΘ₀ (hB₁_c_root m))
  have hB_anc_mem : ∀ m, B_anc m ∈ Θ₀.balls := fun m ↦ (Θ₀.minBall_mem_ancestors _).1
  have hB₁_sub_anc : ∀ m, (B₁ m).toSet ⊂ (B_anc m).toSet := fun m ↦ by
    have hsub : (B₁ m).toSet ⊆ (B_anc m).toSet := fun z hz ↦ by
      have hz_2 : z ∈ Metric.ball (B₁ m).center (2 * (B₁ m).radius) :=
        Metric.ball_subset_ball (by linarith [(B₁ m).radius_pos]) (OpenBall.mem_toSet.mp hz)
      have hz_root := hB₁_2in_root m hz_2
      have hmin := (hext3 (B₁ m) (hB₁_mem m)).1 z hz_2 hz_root (hB₁_c_root m)
      rw [show B_anc m = Θ₀.minBall (B₁ m).center (Θ₀.mem_dom_of_finite hΘ₀ (hB₁_c_root m))
        from rfl, ← hmin]
      exact (Θ₀.minBall_mem_ancestors (Θ₀.mem_dom_of_finite hΘ₀ hz_root)).2
    refine ⟨hsub, fun hsup ↦ (hB₁_mem m).2 ?_⟩
    exact (OpenBall.toSet_inj (Set.Subset.antisymm hsub hsup)) ▸ hB_anc_mem m
  let b₀ (m : Fin M) : AxisSegment := f₀_ (B_anc m)
  have hb₀_mem : ∀ m, b₀ m ∈ Φ₁.branches := fun m ↦ hmap₀.bijOn.mapsTo (hB_anc_mem m)
  have hf_b₀_2 : ∀ m, ∀ x ∈ Metric.ball (B₁ m).center (2 * (B₁ m).radius),
      f₀ x ∈ (b₀ m).toSet := fun m x hx ↦ by
    have hx_root := hB₁_2in_root m hx
    have hx_dom := Θ₀.mem_dom_of_finite hΘ₀ hx_root
    have hmin_eq : Θ₀.minBall x hx_dom = B_anc m :=
      (hext3 (B₁ m) (hB₁_mem m)).1 x hx hx_root (hB₁_c_root m)
    have hbr := hmap₀.commutes_dom x hx_dom
    dsimp only [b₀]; rw [← hmin_eq, ← hbr]
    exact Φ₁.mem_branchAt (hmap₀.maps_dom x hx_dom)
  let c (m : Fin M) : Plane := f₀ (B₁ m).center
  have hc_dom : ∀ m, c m ∈ Θ₁.dom := fun m ↦
    hemb₁.im_subset (hmap₀.maps_dom _ (Θ₀.mem_dom_of_finite hΘ₀ (hB₁_c_root m)))
  let C_B (m : Fin M) : OpenBall := Θ₁.minBall (c m) (hc_dom m)
  have hC_B_mem : ∀ m, C_B m ∈ Θ₁.balls := fun m ↦ (Θ₁.minBall_mem_ancestors _).1
  have hC_B_eq_iota : ∀ m, C_B m = ι₁ (b₀ m) := fun m ↦ by
    dsimp only [C_B, b₀, c]
    rw [hemb₁.commutes _ (hmap₀.maps_dom _ (Θ₀.mem_dom_of_finite hΘ₀ (hB₁_c_root m))),
      hmap₀.commutes_dom _ (Θ₀.mem_dom_of_finite hΘ₀ (hB₁_c_root m))]
  have hC_B_eq_at : ∀ m, ∀ x ∈ Metric.ball (B₁ m).center (2 * (B₁ m).radius),
      ∀ (hfx : f₀ x ∈ Θ₁.root.toSet),
        Θ₁.minBall (f₀ x) (Θ₁.mem_dom_of_finite hΘ₁ hfx) = C_B m := fun m x hx hfx ↦ by
    have hx_root := hB₁_2in_root m hx
    have hx_dom := Θ₀.mem_dom_of_finite hΘ₀ hx_root
    have hmin_eq : Θ₀.minBall x hx_dom = B_anc m :=
      (hext3 (B₁ m) (hB₁_mem m)).1 x hx hx_root (hB₁_c_root m)
    rw [hC_B_eq_iota m, hemb₁.commutes _ (hmap₀.maps_dom x hx_dom), hmap₀.commutes_dom x hx_dom,
      hmin_eq]
  let r (m : Fin M) : ℝ := (ε / 3) * distToBoundary (c m) (C_B m)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by
    have : 0 < distToBoundary (c m) (C_B m) :=
      distToBoundary_pos_iff.mpr (Θ₁.minBall_mem_ancestors (hc_dom m)).2
    positivity
  let B_m (m : Fin M) : OpenBall := ⟨c m, r m, hr_pos m⟩
  have hf_ball_2 : ∀ m, ∀ x ∈ Metric.ball (B₁ m).center (2 * (B₁ m).radius),
      f₀ x ∈ (B_m m).toSet := fun m x hx ↦
    (hext3 (B₁ m) (hB₁_mem m)).2 (hB₁_c_root m) ⟨x, hx, rfl⟩
  have hinter_m : ∀ m, ((B_m m).toSet ∩ (b₀ m).toSet).Nonempty := fun m ↦
    ⟨c m, (B_m m).center_mem_toSet,
      hf_b₀_2 m _ (Metric.mem_ball_self (mul_pos zero_lt_two (B₁ m).radius_pos))⟩
  obtain ⟨Bstar, bstar, ystar, Φ'₁, Θ'₁, ι'₁, hBs_not, hbs_not, hBs_inj, hbs_inj, h3Bs_disj,
      hr_le, hcl_3Bs_sub, hdist_cy, hbs_cl, hbs_diff, hatt, hbs_inter, hystar_end, hBs_cent,
      hBs_disj_im, hBs_cond_3, hΦ'r, hΦ'b, hΘ'r, hΘ'b, hι'_old, hι'_new, hemb'₁, hinj'₁⟩ :=
    exists_addBranches_fin_avoiding hΦ₁ hΘ₁ hemb₁ hinj₁ b₀ B_m hb₀_mem
      (fun _ ↦ (avoidPts : Set Plane)) (fun _ ↦ avoidPts.finite_toSet.isClosed)
      (fun m ↦ ((b₀ m).inter_ball_infinite (by
        rw [Set.inter_comm]; exact hinter_m m)).sdiff avoidPts.finite_toSet)
      (fun _ y ↦ rCap y) (fun _ y ↦ hrCap y)
  have hcl_3Bs_sub' : ∀ m, closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)) ⊆
      (B_m m).toSet ∩ (ι₁ (b₀ m)).toSet := fun m z hz ↦
    ⟨(hcl_3Bs_sub m hz).1.1, (hcl_3Bs_sub m hz).2⟩
  let B₀ (m : Fin M) : OpenBall :=
    ⟨(B₁ m).center, radScale (B₁ m) * (B₁ m).radius,
      mul_pos (by linarith [(hrS (B₁ m)).1]) (B₁ m).radius_pos⟩
  have hB₀_sub_2 : ∀ m, (B₀ m).toSet ⊆ Metric.ball (B₁ m).center (2 * (B₁ m).radius) :=
    fun m z hz ↦ Metric.ball_subset_ball
      (by have := (hrS (B₁ m)).2; have := (B₁ m).radius_pos; nlinarith) hz
  have hB₀_disj : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → Disjoint (B₀ m₁).toSet (B₀ m₂).toSet := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]; intro z hz1 hz2
    exact hne (hB₁_inj (hext1 (B₁ m₁) (hB₁_mem m₁) (B₁ m₂) (hB₁_mem m₂)
      ⟨z, hB₀_sub_2 m₁ hz1, hB₀_sub_2 m₂ hz2⟩))
  have hB₁_cl_B₀ : ∀ m, closure (B₁ m).toSet ⊆ (B₀ m).toSet := fun m z hz ↦ by
    rw [(B₁ m).closure_toSet, Metric.mem_closedBall] at hz
    rw [OpenBall.mem_toSet]; dsimp only [B₀]
    have := (hrS (B₁ m)).1; have := (B₁ m).radius_pos; nlinarith
  have hbstar_in_Bm : ∀ m, (bstar m).toSet ⊆ (B_m m).toSet := fun m z hz ↦ by
    have hcl := hbs_cl m hz
    have h3 : z ∈ closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)) :=
      (closure_mono (OpenBall.toSet_def (Bstar m) ▸ Metric.ball_subset_ball
        (by linarith [(Bstar m).radius_pos]))) hcl
    exact (hcl_3Bs_sub' m h3).1
  have hbuild_f : ∀ (k : ℕ) (hk : k ≤ M), ∃ fk : Plane → Plane,
      ContinuousOn fk (closure Θ₀.root.toSet) ∧
      (∀ x ∈ closure Θ₀.root.toSet,
        (∀ j : Fin M, j.1 < k → x ∉ (B₀ j).toSet) → fk x = f₀ x) ∧
      (∀ j : Fin M, j.1 < k →
        (∀ x ∈ (B₀ j).toSet \ (B₁ j).toSet, fk x ∈ (b₀ j).toSet) ∧
        fk '' (B₁ j).toSet = (bstar j).toSet \ (b₀ j).toSet ∧
        (∀ x ∈ (B₀ j).toSet, dist (fk x) (f₀ x) < 2 * r j) ∧
        (∀ x ∈ (B₀ j).toSet \ (B₁ j).toSet, ∀ p ∈ (b₀ j).endpoints,
          f₀ x ≠ p → fk x ≠ p)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨f₀, hf₀_cont, fun _ _ _ ↦ rfl, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨fk, hfk_cont, hfk_out, hfk_prev⟩ := ih (Nat.le_of_succ_le hk)
      let m : Fin M := ⟨k, hk⟩
      have hfk_on_Bm : ∀ x ∈ (B₀ m).toSet, fk x = f₀ x := fun x hx ↦
        hfk_out x (subset_closure (hB₁_2in_root m (hB₀_sub_2 m hx))) fun j hj hxB ↦
          Set.disjoint_left.mp (hB₀_disj j m (fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [m] at hv; omega)) hxB hx
      obtain ⟨fk1, hpin, hball, hdist, hnotend⟩ :=
        exists_pinch hfk_cont (hB₁_cl_B₀ m)
          ⟨ystar m, hbs_inter m, (hystar_end m).1, (hystar_end m).2⟩
          (fun x hx ↦ (hfk_on_Bm x hx).symm ▸ hf_b₀_2 m x (hB₀_sub_2 m hx))
          (hr_pos m) (fun x hx ↦ (hfk_on_Bm x hx).symm ▸ hf_ball_2 m x (hB₀_sub_2 m hx))
          (hbstar_in_Bm m)
      refine ⟨fk1, hpin.pin1, fun x hx hnot ↦ ?_, fun j hj ↦ ?_⟩
      · have hnot_m : x ∉ (B₀ m).toSet := hnot m (Nat.lt_succ_self k)
        rw [hpin.pin2 x ⟨hx, hnot_m⟩]
        exact hfk_out x hx fun j hj ↦ hnot j (Nat.lt_succ_of_lt hj)
      · by_cases hjm : j.1 < k
        · have hdisj_jm : Disjoint (B₀ j).toSet (B₀ m).toSet :=
            hB₀_disj j m (fun h ↦ by
              have hv := congrArg Fin.val h; dsimp only [m] at hv; omega)
          have hsub_cl : (B₀ j).toSet ⊆ closure Θ₀.root.toSet := fun z hz ↦
            subset_closure (hB₁_2in_root j (hB₀_sub_2 j hz))
          have hfk1_eq : ∀ z ∈ (B₀ j).toSet, fk1 z = fk z := fun z hz ↦
            hpin.pin2 z ⟨hsub_cl hz, Set.disjoint_left.mp hdisj_jm hz⟩
          have hp := hfk_prev j hjm
          refine ⟨fun x hx ↦ (hfk1_eq x hx.1).symm ▸ hp.1 x hx, ?_,
            fun x hx ↦ (hfk1_eq x hx).symm ▸ hp.2.2.1 x hx,
            fun x hx p hpend hne ↦ (hfk1_eq x hx.1).symm ▸ hp.2.2.2 x hx p hpend hne⟩
          rw [← hp.2.1]
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, (hfk1_eq x (hB₁_cl_B₀ j (subset_closure hx))).symm⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x, hx, hfk1_eq x (hB₁_cl_B₀ j (subset_closure hx))⟩
        · have hjm_eq : j = m := Fin.ext (by dsimp only [m]; omega)
          subst hjm_eq
          refine ⟨hpin.pin3, hpin.pin4, fun x hx ↦ ?_, fun x hx p hpend hne ↦ ?_⟩
          · have hx_cl : x ∈ closure Θ₀.root.toSet :=
              subset_closure (hB₁_2in_root m (hB₀_sub_2 m hx))
            rw [← hfk_on_Bm x hx]
            exact hdist x hx_cl
          · rw [← hfk_on_Bm x hx.1] at hne
            exact hnotend x hx p hpend hne
  obtain ⟨f', hf'_cont, hf'_out, hf'_in_raw⟩ := hbuild_f M le_rfl
  have hf'_in := fun m : Fin M ↦ hf'_in_raw m m.2
  let f'_ : OpenBall → AxisSegment := fun B ↦
    if h : ∃ m, B₁ m = B then bstar h.choose else f₀_ B
  have hf'_old : ∀ B ∈ Θ₀.balls, f'_ B = f₀_ B := fun B hB ↦ by
    dsimp only [f'_]; split_ifs with h
    · exfalso; obtain ⟨m, rfl⟩ := h; exact (hB₁_mem m).2 hB
    · rfl
  have hf'_new : ∀ m, f'_ (B₁ m) = bstar m := fun m ↦ by
    dsimp only [f'_]; split_ifs with h
    · exact congrArg bstar (hB₁_inj h.choose_spec)
    · exfalso; exact h ⟨m, rfl⟩
  let ω'₁ : OpenBall → W := fun B ↦
    if h : ∃ m, Bstar m = B then g (ωtilde (B₁ h.choose)) else ω₁ B
  have hω'₁_old : ∀ B ∈ Θ₁.balls, ω'₁ B = ω₁ B := fun B hB ↦ by
    dsimp only [ω'₁]; split_ifs with h
    · exfalso; obtain ⟨m, rfl⟩ := h; exact hBs_not m hB
    · rfl
  have hω'₁_new : ∀ m, ω'₁ (Bstar m) = g (ωtilde (B₁ m)) := fun m ↦ by
    dsimp only [ω'₁]; split_ifs with h
    · exact congrArg (fun j ↦ g (ωtilde (B₁ j))) (hBs_inj h.choose_spec)
    · exfalso; exact h ⟨m, rfl⟩
  have hΘ'₁_fin : Θ'₁.balls.Finite := by
    rw [hΘ'b]; exact hΘ₁.union (Set.finite_range Bstar)
  have hΦ'₁_fin : Φ'₁.branches.Finite := by
    rw [hΦ'b]; exact hΦ₁.union (Set.finite_range bstar)
  have hno_old_sub_B1 : ∀ D ∈ Θ₀.balls, ∀ m, ¬ D.toSet ⊆ (B₁ m).toSet := by
    intro D hD m hsub_D
    have hD_anc : D.center ∈ (B₁ m).toSet := hsub_D D.center_mem_toSet
    have hD_root : D.center ∈ Θ₀.root.toSet := Θ₀.subset_root D hD D.center_mem_toSet
    have h2 : D.center ∈ Metric.ball (B₁ m).center (2 * (B₁ m).radius) :=
      Metric.ball_subset_ball (by linarith [(B₁ m).radius_pos]) (OpenBall.mem_toSet.mp hD_anc)
    have hmin := (hext3 (B₁ m) (hB₁_mem m)).1 D.center h2 hD_root (hB₁_c_root m)
    have hanc_sub : (B_anc m).toSet ⊆ D.toSet := by
      dsimp only [B_anc]; rw [← hmin]
      exact Θ₀.minBall_subset_of_mem_ancestors _ ⟨hD, D.center_mem_toSet⟩
    exact (hB₁_sub_anc m).2 (hanc_sub.trans hsub_D)
  have htree_map : IsTreeMap f' Θtilde Φ'₁ f'_ := by
    have liftStar : ∀ {a b : AxisSegment}, Φ₁.AttachRelStar a b → Φ'₁.AttachRelStar a b := by
      intro a b hrel
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ⟨hΦ'b ▸ Or.inl hstep.1, hΦ'b ▸ Or.inl hstep.2.1, hstep.2.2⟩
    have hno_old_to_new : ∀ {u m}, u ∈ Φ₁.branches → ¬ Φ'₁.AttachRelStar u (bstar m) := by
      intro u m hu hrel
      have hsub_iota := hemb'₁.iota_subset_of_attachRelStar hinj'₁ hrel
      rw [hι'_old u hu, hι'_new m] at hsub_iota
      obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints u
      exact Set.disjoint_left.mp (hBs_disj_im m)
        (hsub_iota (hemb₁.diff_endpoints_subset_iota hu ⟨hy1, hy2⟩))
        (SegmentTree.mem_im_iff.mpr ⟨u, hu, hy1⟩)
    refine ⟨hf'_cont.mono (by rw [hroot_eq]; exact subset_closure), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro B hB
      by_cases hB0 : B ∈ Θ₀.balls
      · rw [hf'_old B hB0, hΦ'b]; exact Or.inl (hmap₀.bijOn.mapsTo hB0)
      · obtain ⟨m, rfl⟩ := hB₁_surj B ⟨hB, hB0⟩
        rw [hf'_new m, hΦ'b]; exact Or.inr ⟨m, rfl⟩
    · intro D₁ hD1 D₂ hD2 heq
      by_cases h1 : D₁ ∈ Θ₀.balls <;> by_cases h2 : D₂ ∈ Θ₀.balls
      · rw [hf'_old D₁ h1, hf'_old D₂ h2] at heq
        exact hmap₀.bijOn.injOn h1 h2 heq
      · obtain ⟨m, rfl⟩ := hB₁_surj D₂ ⟨hD2, h2⟩
        rw [hf'_old D₁ h1, hf'_new m] at heq
        exact False.elim (hbs_not m (heq ▸ hmap₀.bijOn.mapsTo h1))
      · obtain ⟨m, rfl⟩ := hB₁_surj D₁ ⟨hD1, h1⟩
        rw [hf'_new m, hf'_old D₂ h2] at heq
        exact False.elim (hbs_not m (heq.symm ▸ hmap₀.bijOn.mapsTo h2))
      · obtain ⟨m₁, rfl⟩ := hB₁_surj D₁ ⟨hD1, h1⟩
        obtain ⟨m₂, rfl⟩ := hB₁_surj D₂ ⟨hD2, h2⟩
        rw [hf'_new m₁, hf'_new m₂] at heq
        exact congrArg B₁ (hbs_inj heq)
    · intro br hbr
      rw [hΦ'b, Set.mem_union] at hbr
      rcases hbr with hbr | ⟨m, rfl⟩
      · obtain ⟨D, hD, hDf⟩ := hmap₀.bijOn.surjOn hbr
        exact ⟨D, hsub hD, (hf'_old D hD).trans hDf⟩
      · exact ⟨B₁ m, (hB₁_mem m).1, hf'_new m⟩
    · intro D₁ hD1 D₂ hD2
      have hnew_parent_eq : ∀ {m w}, w ∈ Φ'₁.branches → AttachRel (bstar m) w → w = b₀ m := by
        intro m w hw hat
        rcases (hΦ'b ▸ hw) with hw1 | ⟨m', rfl⟩
        · obtain ⟨p, hp1, hp2⟩ := hat.2
          have hp_mem : p ∈ (bstar m).toSet := (bstar m).endpoints_subset_toSet hp1
          have hp_eq : p = ystar m := by
            by_contra hne
            exact Set.disjoint_left.mp (hBs_disj_im m) (hbs_diff m ⟨hp_mem, hne⟩)
              (SegmentTree.mem_im_iff.mpr ⟨w, hw1, hp2⟩)
          subst hp_eq
          by_contra hne_w
          rcases Φ₁.attachRel_or_symm_of_mem_inter hw1 (hb₀_mem m) hne_w hp2
              (by
                have : ystar m ∈ ({ystar m} : Set Plane) := rfl
                exact (hbs_inter m ▸ this).2) with h1 | h2
          · rcases Φ'₁.attachRel_or_symm_of_mem_inter (hΦ'b ▸ Or.inr ⟨m, rfl⟩) hw hat.1
                hp_mem hp2 with h3 | h4
            · exact h3.2.2 h1.2.1
            · exact hno_old_to_new hw1 (Relation.ReflTransGen.single
                ⟨hw, hΦ'b ▸ Or.inr ⟨m, rfl⟩, h4.1⟩)
          · exact (hystar_end m).2 h2.2.1
        · exfalso
          have hsub_iota := hemb'₁.iota_subset_of_attachRelStar hinj'₁
            (Relation.ReflTransGen.single ⟨hΦ'b ▸ Or.inr ⟨m, rfl⟩, hw, hat⟩)
          rw [hι'_new m, hι'_new m'] at hsub_iota
          have hne : m ≠ m' := fun h ↦ hat.1 (congrArg bstar h)
          exact Set.disjoint_left.mp (h3Bs_disj m m' hne)
            (Metric.ball_subset_ball (by linarith [(Bstar m).radius_pos])
              (Bstar m).center_mem_toSet)
            (Metric.ball_subset_ball (by linarith [(Bstar m').radius_pos])
              (hsub_iota (Bstar m).center_mem_toSet))
      have hnew_to_old_iff : ∀ {m br}, br ∈ Φ₁.branches →
          (Φ'₁.AttachRelStar (bstar m) br ↔ Φ₁.AttachRelStar (b₀ m) br) := by
        intro m br hbr
        constructor
        · intro hrel
          have hne : bstar m ≠ br := fun h ↦ hbs_not m (h ▸ hbr)
          rcases hrel.cases_head with rfl | ⟨w, ⟨_, hw, hat⟩, hrest⟩
          · exact (hne rfl).elim
          · rw [hnew_parent_eq hw hat] at hrest
            have hstep_old : ∀ {u v}, Φ'₁.AttachRelStar u v → u ∈ Φ₁.branches →
                v ∈ Φ₁.branches ∧ Φ₁.AttachRelStar u v := by
              intro u v huv
              induction huv with
              | refl => intro hu; exact ⟨hu, Relation.ReflTransGen.refl⟩
              | tail _ hstep ih =>
                intro hu
                obtain ⟨hw', ih1⟩ := ih hu
                rcases (hΦ'b ▸ hstep.2.1) with hv | ⟨m', rfl⟩
                · exact ⟨hv, ih1.tail ⟨hw', hv, hstep.2.2⟩⟩
                · exact False.elim (hno_old_to_new hw' (Relation.ReflTransGen.single hstep))
            exact (hstep_old hrest (hb₀_mem m)).2
        · intro hrel
          exact Relation.ReflTransGen.head
            ⟨hΦ'b ▸ Or.inr ⟨m, rfl⟩, hΦ'b ▸ Or.inl (hb₀_mem m), hatt m⟩ (liftStar hrel)
      have dropStar : ∀ {a b : AxisSegment}, a ∈ Φ₁.branches → b ∈ Φ₁.branches →
          Φ'₁.AttachRelStar a b → Φ₁.AttachRelStar a b := by
        intro a b ha hb hrel
        have hstep_old : ∀ {u v}, Φ'₁.AttachRelStar u v → u ∈ Φ₁.branches →
            v ∈ Φ₁.branches ∧ Φ₁.AttachRelStar u v := by
          intro u v huv
          induction huv with
          | refl => intro hu; exact ⟨hu, Relation.ReflTransGen.refl⟩
          | tail _ hstep ih =>
            intro hu
            obtain ⟨hw, ih1⟩ := ih hu
            rcases (hΦ'b ▸ hstep.2.1) with hv | ⟨m, rfl⟩
            · exact ⟨hv, ih1.tail ⟨hw, hv, hstep.2.2⟩⟩
            · exact False.elim (hno_old_to_new hw (Relation.ReflTransGen.single hstep))
        exact (hstep_old hrel ha).2
      by_cases h1 : D₁ ∈ Θ₀.balls <;> by_cases h2 : D₂ ∈ Θ₀.balls
      · rw [hf'_old D₁ h1, hf'_old D₂ h2]
        exact ⟨fun hsub_D ↦ liftStar ((hmap₀.order_iso D₁ h1 D₂ h2).mp hsub_D),
          fun hrel ↦ (hmap₀.order_iso D₁ h1 D₂ h2).mpr
            (dropStar (hmap₀.bijOn.mapsTo h2) (hmap₀.bijOn.mapsTo h1) hrel)⟩
      · obtain ⟨m, rfl⟩ := hB₁_surj D₂ ⟨hD2, h2⟩
        rw [hf'_old D₁ h1, hf'_new m, hnew_to_old_iff (hmap₀.bijOn.mapsTo h1)]
        constructor
        · intro hsub_D
          have hsub_anc : (B_anc m).toSet ⊆ D₁.toSet :=
            Θ₀.minBall_subset_of_mem_ancestors _ ⟨h1, hsub_D (B₁ m).center_mem_toSet⟩
          exact (hmap₀.order_iso D₁ h1 (B_anc m) (hB_anc_mem m)).mp hsub_anc
        · intro hrel
          exact (hB₁_sub_anc m).1.trans
            ((hmap₀.order_iso D₁ h1 (B_anc m) (hB_anc_mem m)).mpr hrel)
      · obtain ⟨m, rfl⟩ := hB₁_surj D₁ ⟨hD1, h1⟩
        rw [hf'_new m, hf'_old D₂ h2]
        constructor
        · intro hsub_D; exact False.elim (hno_old_sub_B1 D₂ h2 m hsub_D)
        · intro hrel; exact False.elim (hno_old_to_new (hmap₀.bijOn.mapsTo h2) hrel)
      · obtain ⟨m₁, rfl⟩ := hB₁_surj D₁ ⟨hD1, h1⟩
        obtain ⟨m₂, rfl⟩ := hB₁_surj D₂ ⟨hD2, h2⟩
        rw [hf'_new m₁, hf'_new m₂]
        constructor
        · intro hsub_D
          have heq := hext1 (B₁ m₂) (hB₁_mem m₂) (B₁ m₁) (hB₁_mem m₁)
            ⟨(B₁ m₂).center, Metric.mem_ball_self (mul_pos zero_lt_two (B₁ m₂).radius_pos),
              Metric.ball_subset_ball (by linarith [(B₁ m₁).radius_pos])
                (hsub_D (B₁ m₂).center_mem_toSet)⟩
          rw [hB₁_inj heq]; exact Relation.ReflTransGen.refl
        · intro hrel
          have hsub_iota := hemb'₁.iota_subset_of_attachRelStar hinj'₁ hrel
          rw [hι'_new m₂, hι'_new m₁] at hsub_iota
          by_cases heq : m₂ = m₁
          · rw [heq]
          · exfalso
            exact Set.disjoint_left.mp (h3Bs_disj m₂ m₁ heq)
              (Metric.ball_subset_ball (by linarith [(Bstar m₂).radius_pos])
                (Bstar m₂).center_mem_toSet)
              (Metric.ball_subset_ball (by linarith [(Bstar m₁).radius_pos])
                (hsub_iota (Bstar m₂).center_mem_toSet))
    · intro x hx
      rw [Φ'₁.mem_im_iff]
      by_cases h_in : ∃ m, x ∈ (B₀ m).toSet
      · obtain ⟨m, hxB0⟩ := h_in
        by_cases hxB1 : x ∈ (B₁ m).toSet
        · refine ⟨bstar m, hΦ'b ▸ Or.inr ⟨m, rfl⟩, ?_⟩
          have him := (hf'_in m).2.1
          have : f' x ∈ f' '' (B₁ m).toSet := ⟨x, hxB1, rfl⟩
          rw [him] at this; exact this.1
        · refine ⟨b₀ m, hΦ'b ▸ Or.inl (hb₀_mem m), (hf'_in m).1 x ⟨hxB0, hxB1⟩⟩
      · push Not at h_in
        have hx_root : x ∈ Θ₀.root.toSet := hroot_eq ▸ hx.1
        have hfx_eq : f' x = f₀ x := hf'_out x (subset_closure hx_root) (fun j _ ↦ h_in j)
        rw [hfx_eq]
        obtain ⟨b, hb, hyb⟩ := SegmentTree.mem_im_iff.mp
          (hmap₀.maps_dom x (Θ₀.mem_dom_of_finite hΘ₀ hx_root))
        exact ⟨b, hΦ'b ▸ Or.inl hb, hyb⟩
    · intro x hx
      have hx_root : x ∈ Θ₀.root.toSet := hroot_eq ▸ hx.1
      have hx_dom0 := Θ₀.mem_dom_of_finite hΘ₀ hx_root
      by_cases h_in : ∃ m, x ∈ (B₀ m).toSet
      · obtain ⟨m, hxB0⟩ := h_in
        by_cases hxB1 : x ∈ (B₁ m).toSet
        · have hmin_eq : Θtilde.minBall x hx = B₁ m := by
            refine Θtilde.minBall_eq_of_subset_and_mem hx ⟨(hB₁_mem m).1, hxB1⟩ ?_
            intro D ⟨hD, hxD⟩
            by_cases hD0 : D ∈ Θ₀.balls
            · have h_2 : x ∈ Metric.ball (B₁ m).center (2 * (B₁ m).radius) := hB₀_sub_2 m hxB0
              have hmin0 := (hext3 (B₁ m) (hB₁_mem m)).1 x h_2 hx_root (hB₁_c_root m)
              have hanc_sub : (B_anc m).toSet ⊆ D.toSet := by
                dsimp only [B_anc]; rw [← hmin0]
                exact Θ₀.minBall_subset_of_mem_ancestors hx_dom0 ⟨hD0, hxD⟩
              exact (hB₁_sub_anc m).1.trans hanc_sub
            · obtain ⟨m', rfl⟩ := hB₁_surj D ⟨hD, hD0⟩
              have heq := hext1 (B₁ m) (hB₁_mem m) (B₁ m') (hB₁_mem m')
                ⟨x, hB₀_sub_2 m hxB0,
                  Metric.ball_subset_ball (by linarith [(B₁ m').radius_pos]) hxD⟩
              rw [heq]
          rw [hmin_eq, hf'_new m]
          have him := (hf'_in m).2.1
          have hfx_mem : f' x ∈ (bstar m).toSet \ (b₀ m).toSet := by
            rw [← him]; exact ⟨x, hxB1, rfl⟩
          refine Φ'₁.branchAt_eq_of_spec ?_ (hΦ'b ▸ Or.inr ⟨m, rfl⟩) hfx_mem.1 ?_
          · rw [Φ'₁.mem_im_iff]; exact ⟨bstar m, hΦ'b ▸ Or.inr ⟨m, rfl⟩, hfx_mem.1⟩
          · intro b₁ hb1 hfx_b1 hne
            rcases (hΦ'b ▸ hb1) with hb1_old | ⟨m', rfl⟩
            · exfalso
              have hfx_not_y : f' x ≠ ystar m := fun h ↦ hfx_mem.2
                (h ▸ (by
                  have : ystar m ∈ ({ystar m} : Set Plane) := rfl
                  exact (hbs_inter m ▸ this).2))
              exact Set.disjoint_left.mp (hBs_disj_im m)
                (hbs_diff m ⟨hfx_mem.1, hfx_not_y⟩)
                (SegmentTree.mem_im_iff.mpr ⟨b₁, hb1_old, hfx_b1⟩)
            · exfalso
              have hne' : m ≠ m' := fun h ↦ hne (congrArg bstar h.symm)
              have hclm : f' x ∈ Metric.closedBall (Bstar m).center (Bstar m).radius :=
                (Bstar m).closure_toSet ▸ hbs_cl m hfx_mem.1
              have hclm' : f' x ∈ Metric.closedBall (Bstar m').center (Bstar m').radius :=
                (Bstar m').closure_toSet ▸ hbs_cl m' hfx_b1
              exact Set.disjoint_left.mp (h3Bs_disj m m' hne')
                (Metric.closedBall_subset_ball (by linarith [(Bstar m).radius_pos]) hclm)
                (Metric.closedBall_subset_ball (by linarith [(Bstar m').radius_pos]) hclm')
        · have hmin_eq : Θtilde.minBall x hx = B_anc m := by
            have hmin0 := (hext3 (B₁ m) (hB₁_mem m)).1 x (hB₀_sub_2 m hxB0)
              hx_root (hB₁_c_root m)
            refine Θtilde.minBall_eq_of_subset_and_mem hx ⟨hsub (hB_anc_mem m), ?_⟩ ?_
            · rw [show B_anc m =
                Θ₀.minBall (B₁ m).center (Θ₀.mem_dom_of_finite hΘ₀ (hB₁_c_root m)) from rfl,
                ← hmin0]
              exact (Θ₀.minBall_mem_ancestors hx_dom0).2
            · intro D ⟨hD, hxD⟩
              by_cases hD0 : D ∈ Θ₀.balls
              · rw [show B_anc m =
                  Θ₀.minBall (B₁ m).center (Θ₀.mem_dom_of_finite hΘ₀ (hB₁_c_root m)) from rfl,
                  ← hmin0]
                exact Θ₀.minBall_subset_of_mem_ancestors hx_dom0 ⟨hD0, hxD⟩
              · obtain ⟨m', rfl⟩ := hB₁_surj D ⟨hD, hD0⟩
                have heq := hext1 (B₁ m) (hB₁_mem m) (B₁ m') (hB₁_mem m')
                  ⟨x, hB₀_sub_2 m hxB0,
                    Metric.ball_subset_ball (by linarith [(B₁ m').radius_pos]) hxD⟩
                exact False.elim (hxB1 (heq ▸ hxD))
          rw [hmin_eq, hf'_old _ (hB_anc_mem m)]
          change Φ'₁.branchAt (f' x) = b₀ m
          have hfx_b0 : f' x ∈ (b₀ m).toSet := (hf'_in m).1 x ⟨hxB0, hxB1⟩
          refine Φ'₁.branchAt_eq_of_spec ?_ (hΦ'b ▸ Or.inl (hb₀_mem m)) hfx_b0 ?_
          · rw [Φ'₁.mem_im_iff]; exact ⟨b₀ m, hΦ'b ▸ Or.inl (hb₀_mem m), hfx_b0⟩
          · intro b₁ hb1 hfx_b1 hne
            rcases (hΦ'b ▸ hb1) with hb1_old | ⟨m', rfl⟩
            · rcases Φ₁.attachRel_or_symm_of_mem_inter hb1_old (hb₀_mem m) hne hfx_b1 hfx_b0 with
                  h | h
              · exact h.1
              · exfalso
                have hfx0_ne : f₀ x ≠ f' x := by
                  intro heq
                  have hbr0 := hmap₀.commutes_dom x hx_dom0
                  rw [(hext3 (B₁ m) (hB₁_mem m)).1 x (hB₀_sub_2 m hxB0)
                    hx_root (hB₁_c_root m)] at hbr0
                  have hbr1 := Φ₁.branchAt_eq_of_attach hb1_old (hb₀_mem m) h.1 hfx_b1 hfx_b0
                  rw [heq] at hbr0
                  exact hne (hbr1.symm.trans hbr0)
                exact (hf'_in m).2.2.2 x ⟨hxB0, hxB1⟩ (f' x) h.2.1 hfx0_ne rfl
            · have hne_b : bstar m' ≠ b₀ m := hne
              rcases Φ'₁.attachRel_or_symm_of_mem_inter (hΦ'b ▸ Or.inr ⟨m', rfl⟩)
                  (hΦ'b ▸ Or.inl (hb₀_mem m)) hne_b hfx_b1 hfx_b0 with h | h
              · exact h.1
              · exact False.elim (hno_old_to_new (hb₀_mem m)
                  (Relation.ReflTransGen.single ⟨hΦ'b ▸ Or.inl (hb₀_mem m),
                    hΦ'b ▸ Or.inr ⟨m', rfl⟩, h.1⟩))
      · push Not at h_in
        have hfx_eq : f' x = f₀ x := hf'_out x (subset_closure hx_root) (fun j _ ↦ h_in j)
        have hmin_eq : Θtilde.minBall x hx = Θ₀.minBall x hx_dom0 := by
          refine Θtilde.minBall_eq_of_subset_and_mem hx
            ⟨hsub (Θ₀.minBall_mem_ancestors hx_dom0).1,
              (Θ₀.minBall_mem_ancestors hx_dom0).2⟩ ?_
          intro D ⟨hD, hxD⟩
          by_cases hD0 : D ∈ Θ₀.balls
          · exact Θ₀.minBall_subset_of_mem_ancestors hx_dom0 ⟨hD0, hxD⟩
          · obtain ⟨m, rfl⟩ := hB₁_surj D ⟨hD, hD0⟩
            exact False.elim (h_in m (hB₁_cl_B₀ m (subset_closure hxD)))
        rw [hmin_eq, hfx_eq, hf'_old _ (Θ₀.minBall_mem_ancestors hx_dom0).1,
          ← hmap₀.commutes_dom x hx_dom0]
        let b_cur := Φ₁.branchAt (f₀ x)
        have hb_cur : b_cur ∈ Φ₁.branches := Φ₁.branchAt_mem (hmap₀.maps_dom x hx_dom0)
        have hfx_bcur : f₀ x ∈ b_cur.toSet := Φ₁.mem_branchAt (hmap₀.maps_dom x hx_dom0)
        refine Φ'₁.branchAt_eq_of_spec ?_ (hΦ'b ▸ Or.inl hb_cur) hfx_bcur ?_
        · rw [Φ'₁.mem_im_iff]; exact ⟨b_cur, hΦ'b ▸ Or.inl hb_cur, hfx_bcur⟩
        · intro b₁ hb1 hfx_b1 hne
          rcases (hΦ'b ▸ hb1) with hb1_old | ⟨m, rfl⟩
          · exact Φ₁.branchAt_attachRel_of_mem (hmap₀.maps_dom x hx_dom0) hb1_old hfx_b1 hne
          · rcases Φ'₁.attachRel_or_symm_of_mem_inter (hΦ'b ▸ Or.inr ⟨m, rfl⟩)
                (hΦ'b ▸ Or.inl hb_cur) hne hfx_b1 hfx_bcur with h | h
            · exact h.1
            · exact False.elim (hno_old_to_new hb_cur
                (Relation.ReflTransGen.single ⟨hΦ'b ▸ Or.inl hb_cur,
                  hΦ'b ▸ Or.inr ⟨m, rfl⟩, h.1⟩))
  have hω'₁_cont : IsBallTreeCont R Θ'₁ ω'₁ := by
    intro B₂ hB2 B₁' hB1 hsub_B
    rw [hΘ'b, Set.mem_union] at hB1 hB2
    rcases hB2 with hB2_old | ⟨m₂, rfl⟩ <;> rcases hB1 with hB1_old | ⟨m₁, rfl⟩
    · rw [hω'₁_old B₁' hB1_old, hω'₁_old B₂ hB2_old]
      exact hω₁ B₂ hB2_old B₁' hB1_old hsub_B
    · rw [hω'₁_old B₂ hB2_old, hω'₁_new m₁]
      have hsub_CB : (C_B m₁).toSet ⊆ B₂.toSet := by
        rcases hBs_cond_3 m₁ B₂ hB2_old with hsub_B2 | hdisj_B2
        · exact hC_B_eq_iota m₁ ▸ hsub_B2
        · exact False.elim (Set.disjoint_left.mp hdisj_B2
            (subset_closure (Metric.ball_subset_ball (by linarith [(Bstar m₁).radius_pos])
              (Bstar m₁).center_mem_toSet))
            (subset_closure (hsub_B (Bstar m₁).center_mem_toSet)))
      have hR1 : R (ωtilde (B_anc m₁)) (ωtilde (B₁ m₁)) :=
        hωt (B_anc m₁) (hsub (hB_anc_mem m₁)) (B₁ m₁) (hB₁_mem m₁).1 (hB₁_sub_anc m₁).1
      have hR2 : R (g (ωtilde (B_anc m₁))) (g (ωtilde (B₁ m₁))) := hg _ _ hR1
      rw [hω_eq _ (hB_anc_mem m₁), hcomm₀ _ (hB_anc_mem m₁), ← hC_B_eq_iota m₁] at hR2
      exact IsPreorder.toIsTrans.trans _ _ _ (hω₁ B₂ hB2_old (C_B m₁) (hC_B_mem m₁) hsub_CB) hR2
    · exfalso
      rcases hBs_cond_3 m₂ B₁' hB1_old with hsub_B1 | hdisj_B1
      · have hq : (Bstar m₂).center + (2 * (Bstar m₂).radius) • mkPlane 1 0 ∈
            Metric.ball (Bstar m₂).center (3 * (Bstar m₂).radius) := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
            abs_of_pos (mul_pos zero_lt_two (Bstar m₂).radius_pos)]
          linarith [(Bstar m₂).radius_pos]
        have hq_in : (Bstar m₂).center + (2 * (Bstar m₂).radius) • mkPlane 1 0 ∈
            (Bstar m₂).toSet :=
          hsub_B (hsub_B1 (hcl_3Bs_sub' m₂ (subset_closure hq)).2)
        rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
          norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
          abs_of_pos (mul_pos zero_lt_two (Bstar m₂).radius_pos)] at hq_in
        linarith [(Bstar m₂).radius_pos]
      · exact Set.disjoint_left.mp hdisj_B1
          (subset_closure (Metric.ball_subset_ball (by linarith [(Bstar m₂).radius_pos])
            (hsub_B B₁'.center_mem_toSet)))
          (subset_closure B₁'.center_mem_toSet)
    · rw [hω'₁_new m₂, hω'₁_new m₁]
      by_cases heq : m₂ = m₁
      · subst heq; exact refl_of R _
      · exfalso
        exact Set.disjoint_left.mp (h3Bs_disj m₁ m₂ (Ne.symm heq))
          (Metric.ball_subset_ball (by linarith [(Bstar m₁).radius_pos])
            (Bstar m₁).center_mem_toSet)
          (Metric.ball_subset_ball (by linarith [(Bstar m₂).radius_pos])
            (hsub_B (Bstar m₁).center_mem_toSet))
  have hbd_base : Θ₀.balls ⊆ Θtilde.balls ∧ Θtilde.root = Θ₀.root ∧
      Θ₁.balls ⊆ Θ'₁.balls ∧ Θ'₁.root = Θ₁.root ∧
      Φ₁.branches ⊆ Φ'₁.branches ∧ Φ'₁.root = Φ₁.root ∧
      (∀ b ∈ Φ₁.branches, ι'₁ b = ι₁ b) ∧
      (∀ B ∈ Θ₀.balls, f'_ B = f₀_ B) ∧
      (∀ x ∈ Θ₀.root.toSet, dist (f' x) (f₀ x) < ε) := by
    refine ⟨hsub, hroot_eq, hΘ'b ▸ Set.subset_union_left, hΘ'r, hΦ'b ▸ Set.subset_union_left,
      hΦ'r, hι'_old, fun B hB ↦ hf'_old B hB, fun x hx ↦ ?_⟩
    by_cases h_in : ∃ m, x ∈ (B₀ m).toSet
    · obtain ⟨m, hxB0⟩ := h_in
      have hlt := (hf'_in m).2.2.1 x hxB0
      have hdb_le : distToBoundary (c m) (C_B m) ≤ 1 := by
        rw [distToBoundary_def]
        have hsub_C : (C_B m).toSet ⊆ Θ₁.root.toSet := Θ₁.subset_root _ (hC_B_mem m)
        have hrad : (C_B m).radius ≤ Θ₁.root.radius :=
          OpenBall.radius_le_of_subset hsub_C
        linarith [dist_nonneg (x := c m) (y := (C_B m).center), hrad, hΘ₁_root]
      have h2r : 2 * r m ≤ 2 / 3 * ε := by dsimp only [r]; nlinarith [hdb_le, hε]
      linarith
    · push Not at h_in
      rw [hf'_out x (subset_closure hx) (fun j _ ↦ h_in j), dist_self]
      exact hε
  have hext_of_le : ε ≤ 1 → IsEpsExtension Θ₀ Θ₁ Φ₁ f₀ f₀_ ι₁ Θtilde Θ'₁ Φ'₁ f' f'_ ι'₁ ε := by
    intro hε_le
    refine ⟨hbd_base.1, hbd_base.2.1, hbd_base.2.2.1, hbd_base.2.2.2.1, hbd_base.2.2.2.2.1,
      hbd_base.2.2.2.2.2.1, hbd_base.2.2.2.2.2.2.1, hbd_base.2.2.2.2.2.2.2.1,
      hbd_base.2.2.2.2.2.2.2.2, fun hfin1 x hx hfx ↦ ?_⟩
    by_cases h_in : ∃ m, x ∈ (B₀ m).toSet
    · obtain ⟨m, hxB0⟩ := h_in
      have hlt := (hf'_in m).2.2.1 x hxB0
      have hC_eq : Θ₁.minBallOfFinite hfin1 (f₀ x) hfx = C_B m := by
        rw [OpenBallTree.minBallOfFinite_eq_minBall]
        exact hC_B_eq_at m x (hB₀_sub_2 m hxB0) hfx
      rw [hC_eq]
      have hfx_bm : dist (f₀ x) (B_m m).center < (B_m m).radius :=
        OpenBall.mem_toSet.mp (hf_ball_2 m x (hB₀_sub_2 m hxB0))
      exact dist_lt_mul_distToBoundary hε hε_le
        (distToBoundary_pos_iff.mpr (Θ₁.minBall_mem_ancestors (hc_dom m)).2)
        (rfl : (B_m m).radius = ε / 3 * distToBoundary (B_m m).center (C_B m))
        hfx_bm hlt
    · push Not at h_in
      rw [hf'_out x (subset_closure hx) (fun j _ ↦ h_in j), dist_self]
      have hdb_pos : 0 < distToBoundary (f₀ x) (Θ₁.minBallOfFinite hfin1 (f₀ x) hfx) :=
        distToBoundary_pos_iff.mpr (Θ₁.minBall_mem_ancestors _).2
      exact mul_pos hε hdb_pos
  have hdist_bd : ∀ (hfin1 : Θ₁.balls.Finite), ∀ x ∈ Θ₀.root.toSet,
      ∀ (hfx : f₀ x ∈ Θ₁.root.toSet),
        (1 - ε) * distToBoundary (f₀ x) (Θ₁.minBallOfFinite hfin1 (f₀ x) hfx) <
          distToBoundary (f' x) (Θ₁.minBallOfFinite hfin1 (f₀ x) hfx) := by
    intro hfin1 x hx hfx
    by_cases hε_le : ε ≤ 1
    · exact (hext_of_le hε_le).distToBoundary_gt hfin1 hx hfx
    · have hgt1 : 1 < ε := lt_of_not_ge hε_le
      have hdb_pos : 0 < distToBoundary (f₀ x) (Θ₁.minBallOfFinite hfin1 (f₀ x) hfx) :=
        distToBoundary_pos_iff.mpr (Θ₁.minBall_mem_ancestors _).2
      have hlhs : (1 - ε) * distToBoundary (f₀ x) (Θ₁.minBallOfFinite hfin1 (f₀ x) hfx) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hgt1) hdb_pos
      refine hlhs.trans ?_
      rw [distToBoundary_pos_iff]
      by_cases h_in : ∃ m, x ∈ (B₀ m).toSet
      · obtain ⟨m, hxB0⟩ := h_in
        have hC_eq : Θ₁.minBallOfFinite hfin1 (f₀ x) hfx = C_B m := by
          rw [OpenBallTree.minBallOfFinite_eq_minBall]
          exact hC_B_eq_at m x (hB₀_sub_2 m hxB0) hfx
        rw [hC_eq]
        by_cases hxB1 : x ∈ (B₁ m).toSet
        · have him : f' x ∈ (bstar m).toSet \ (b₀ m).toSet :=
            (hf'_in m).2.1 ▸ ⟨x, hxB1, rfl⟩
          have hcl : f' x ∈ closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)) :=
            closure_mono (OpenBall.toSet_def (Bstar m) ▸ Metric.ball_subset_ball
              (by linarith [(Bstar m).radius_pos])) (hbs_cl m him.1)
          exact hC_B_eq_iota m ▸ (hcl_3Bs_sub' m hcl).2
        · by_cases heq_fx : f' x = f₀ x
          · rw [heq_fx, ← hC_eq]
            exact (Θ₁.minBall_mem_ancestors _).2
          · have hnot_end : f' x ∉ (b₀ m).endpoints := fun hend ↦
              (hf'_in m).2.2.2 x ⟨hxB0, hxB1⟩ (f' x) hend (Ne.symm heq_fx) rfl
            exact hC_B_eq_iota m ▸ hemb₁.diff_endpoints_subset_iota (hb₀_mem m)
              ⟨(hf'_in m).1 x ⟨hxB0, hxB1⟩, hnot_end⟩
      · push Not at h_in
        rw [hf'_out x (subset_closure hx) (fun j _ ↦ h_in j)]
        exact (Θ₁.minBall_mem_ancestors _).2
  have hemb_old_new : IsEmbedded Φ₁ Θ'₁ ι₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hy_dom : y ∈ Θ₁.dom := hemb₁.im_subset hy
      exact Θ'₁.mem_dom_of_finite hΘ'₁_fin (hΘ'r.symm ▸ hy_dom.1)
    · intro y hy
      have hy_dom : y ∈ Θ₁.dom := hemb₁.im_subset hy
      have hy_mem_cb : y ∈ (ι₁ (Φ₁.branchAt y)).toSet := by
        rw [← hemb₁.commutes y hy]; exact (Θ₁.minBall_mem_ancestors hy_dom).2
      have hι_mem : ι₁ (Φ₁.branchAt y) ∈ Θ'₁.balls :=
        hbd_base.2.2.1 (hemb₁.iota_mem_balls (Φ₁.branchAt_mem hy))
      refine Θ'₁.minBall_eq_of_subset_and_mem _ ⟨hι_mem, hy_mem_cb⟩ ?_
      intro D ⟨hD, hyD⟩
      rw [hΘ'b, Set.mem_union] at hD
      rcases hD with hD1 | ⟨m, rfl⟩
      · rw [← hemb₁.commutes y hy]
        exact Θ₁.minBall_subset_of_mem_ancestors hy_dom ⟨hD1, hyD⟩
      · exact False.elim (Set.disjoint_left.mp (hBs_disj_im m) hyD hy)
    · intro b hb B hB hss
      rw [hΘ'b, Set.mem_union] at hB
      rcases hB with hB1 | ⟨m, rfl⟩
      · exact hemb₁.lift_superset b hb B hB1 hss
      · obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints b
        exact False.elim (Set.disjoint_left.mp (hBs_disj_im m)
          (hss.1 (hemb₁.diff_endpoints_subset_iota hb ⟨hy1, hy2⟩))
          (SegmentTree.mem_im_iff.mpr ⟨b, hb, hy1⟩))
  refine ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁,
    ⟨hbd_base.1, hbd_base.2.1, hbd_base.2.2.1, hbd_base.2.2.2.1, hbd_base.2.2.2.2.1,
      hbd_base.2.2.2.2.2.1, hbd_base.2.2.2.2.2.2.1, hbd_base.2.2.2.2.2.2.2.1,
      hbd_base.2.2.2.2.2.2.2.2, hdist_bd⟩,
    hext_of_le, hΘ'₁_fin, hΦ'₁_fin, htree_map, hemb'₁, hinj'₁,
    hω'₁_cont, hω'₁_old, fun B hB ↦ ?_, hf'_cont, fun x hx ↦ hf'_out x hx.1 (fun j _ hmem ↦ ?_),
    fun B' hB' ↦ ?_, fun B1' h1 B2' h2 hinter ↦ ?_, hemb_old_new, fun B hB z hz _ ↦ ?_⟩
  · by_cases hB0 : B ∈ Θ₀.balls
    · rw [hf'_old B hB0, hω_eq B hB0, hι'_old _ (hmap₀.bijOn.mapsTo hB0),
        hω'₁_old _ (hemb₁.iota_mem_balls (hmap₀.bijOn.mapsTo hB0))]
      exact hcomm₀ B hB0
    · obtain ⟨m, rfl⟩ := hB₁_surj B ⟨hB, hB0⟩
      rw [hf'_new m, hι'_new m, hω'₁_new m]
  · exact hx.2 (Set.mem_biUnion (hB₁_mem j) hmem)
  · rw [hΘ'b, Set.mem_sdiff, Set.mem_union] at hB'
    rcases hB'.1 with h_old | ⟨m, rfl⟩
    · exact False.elim (hB'.2 h_old)
    · refine ⟨⟨ystar m, hr_le m, hdist_cy m⟩, ?_, fun p hp hp_in ↦ ?_, hBs_disj_im m,
        fun B_old hBold ↦ ?_⟩
      · exact (hcl_3Bs_sub' m).trans (Set.inter_subset_right.trans
          (hC_B_eq_iota m ▸ Θ₁.subset_root _ (hC_B_mem m)))
      · exact (hcl_3Bs_sub m hp_in).1.2 hp
      · rcases hBs_cond_3 m B_old hBold with hsub_C | hdisj_C
        · left; exact (hcl_3Bs_sub' m).trans (Set.inter_subset_right.trans
            (hC_B_eq_iota m ▸ hsub_C))
        · right; exact hdisj_C
  · rw [hΘ'b, Set.mem_sdiff, Set.mem_union] at h1 h2
    rcases h1.1 with h_old | ⟨m₁, rfl⟩
    · exact False.elim (h1.2 h_old)
    · rcases h2.1 with h_old | ⟨m₂, rfl⟩
      · exact False.elim (h2.2 h_old)
      · by_contra hne
        obtain ⟨z, hz1, hz2⟩ := hinter
        exact Set.disjoint_left.mp (h3Bs_disj m₁ m₂ (fun h ↦ hne (congrArg Bstar h))) hz1 hz2
  · obtain ⟨m, rfl⟩ := hB₁_surj B hB
    have hfz : f' z ∈ f' '' (B₁ m).toSet := ⟨z, hz, rfl⟩
    rw [(hf'_in m).2.1] at hfz
    have hmem := OpenBall.mem_toSet.mp (hbstar_in_Bm m hfz.1)
    dsimp only [B_m, c, r, C_B] at hmem
    exact hmem

/-- Helper: given a finite tree map `Θ₀ → Φ₁ ↪ Θ₁` and a flat `ε`-extendible refinement
`(Θtilde, ωtilde)` of `(Θ₀, ω₀)` with `0 < ε ≤ 1`, constructs an `IsEpsExtension`
`(f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁)` with `3 * B'` pairwise disjoint, avoiding `avoidPts`, and
contained in `Θ₁.root`. -/
theorem exists_epsExtension_flat_avoid {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R]
    (hg : ∀ u v, R u v → R (g u) (g v))
    (Θ₀ Θ₁ Θtilde : OpenBallTree) (Φ₁ : SegmentTree)
    (hΘ₀ : Θ₀.balls.Finite) (hΘ₁ : Θ₁.balls.Finite) (hΘ₁_root : Θ₁.root.radius = 1)
    (hΘt : Θtilde.balls.Finite) (hΦ₁ : Φ₁.branches.Finite)
    (ω₀ ω₁ ωtilde : OpenBall → W)
    (hω₁ : IsBallTreeCont R Θ₁ ω₁) (hωt : IsBallTreeCont R Θtilde ωtilde)
    (f₀ : Plane → Plane) (f₀_ : OpenBall → AxisSegment) (ι₁ : AxisSegment → OpenBall)
    (hmap₀ : IsTreeMap f₀ Θ₀ Φ₁ f₀_) (hemb₁ : IsEmbedded Φ₁ Θ₁ ι₁)
    (hinj₁ : Set.InjOn ι₁ Φ₁.branches)
    (hcomm₀ : ∀ B ∈ Θ₀.balls, g (ω₀ B) = ω₁ (ι₁ (f₀_ B)))
    (hf₀_cont : ContinuousOn f₀ (closure Θ₀.root.toSet))
    (hroot_eq : Θtilde.root = Θ₀.root) (hsub : Θ₀.balls ⊆ Θtilde.balls)
    (hω_eq : ∀ B ∈ Θ₀.balls, ωtilde B = ω₀ B)
    (hext1 : ∀ B ∈ Θtilde.balls \ Θ₀.balls, ∀ B' ∈ Θtilde.balls \ Θ₀.balls,
      (Metric.ball B.center (2 * B.radius) ∩ Metric.ball B'.center (2 * B'.radius)).Nonempty →
        B = B')
    (h2root : ∀ B ∈ Θtilde.balls \ Θ₀.balls, Metric.ball B.center (2 * B.radius) ⊆ Θ₀.root.toSet)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hext3 : ∀ B ∈ Θtilde.balls \ Θ₀.balls,
      (∀ z ∈ Metric.ball B.center (2 * B.radius),
        ∀ (hz : z ∈ Θ₀.root.toSet) (hc : B.center ∈ Θ₀.root.toSet),
          Θ₀.minBall z (Θ₀.mem_dom_of_finite hΘ₀ hz) =
            Θ₀.minBall B.center (Θ₀.mem_dom_of_finite hΘ₀ hc)) ∧
      (∀ (hc : B.center ∈ Θ₀.root.toSet),
        f₀ '' Metric.ball B.center (2 * B.radius) ⊆
          Metric.ball (f₀ B.center)
            (ε / 3 * distToBoundary (f₀ B.center)
              (Θ₁.minBall (f₀ B.center)
                (Θ₁.mem_dom_of_finite hΘ₁
                  (hemb₁.im_subset (hmap₀.maps_dom _ (Θ₀.mem_dom_of_finite hΘ₀ hc))).1)))))
    (rCap : Plane → ℝ) (hrCap : ∀ y, 0 < rCap y)
    (avoidPts : Finset Plane) (radScale : OpenBall → ℝ)
    (hrS : ∀ B, 1 < radScale B ∧ radScale B ≤ 2) :
    ∃ (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment)
      (Φ'₁ : SegmentTree) (Θ'₁ : OpenBallTree) (ι'₁ : AxisSegment → OpenBall)
      (ω'₁ : OpenBall → W),
      IsEpsExtension Θ₀ Θ₁ Φ₁ f₀ f₀_ ι₁ Θtilde Θ'₁ Φ'₁ f' f'_ ι'₁ ε ∧
      Θ'₁.balls.Finite ∧
      Φ'₁.branches.Finite ∧
      IsTreeMap f' Θtilde Φ'₁ f'_ ∧
      IsEmbedded Φ'₁ Θ'₁ ι'₁ ∧
      Set.InjOn ι'₁ Φ'₁.branches ∧
      IsBallTreeCont R Θ'₁ ω'₁ ∧
      (∀ B ∈ Θ₁.balls, ω'₁ B = ω₁ B) ∧
      (∀ B ∈ Θtilde.balls, g (ωtilde B) = ω'₁ (ι'₁ (f'_ B))) ∧
      ContinuousOn f' (closure Θ₀.root.toSet) ∧
      (∀ x ∈ (closure Θ₀.root.toSet) \ ⋃ B ∈ Θtilde.balls \ Θ₀.balls,
        Metric.ball B.center (radScale B * B.radius), f' x = f₀ x) ∧
      (∀ B' ∈ Θ'₁.balls \ Θ₁.balls,
        (∃ y, B'.radius ≤ rCap y ∧ dist B'.center y = B'.radius) ∧
        closure (Metric.ball B'.center (3 * B'.radius)) ⊆ Θ₁.root.toSet ∧
        (∀ p ∈ avoidPts, p ∉ closure (Metric.ball B'.center (3 * B'.radius))) ∧
        Disjoint B'.toSet Φ₁.im ∧
        (∀ B_old ∈ Θ₁.balls,
          closure (Metric.ball B'.center (3 * B'.radius)) ⊆ B_old.toSet ∨
            Disjoint (closure (Metric.ball B'.center (3 * B'.radius)))
              (closure B_old.toSet))) ∧
      (∀ B₁' ∈ Θ'₁.balls \ Θ₁.balls, ∀ B₂' ∈ Θ'₁.balls \ Θ₁.balls,
        (Metric.ball B₁'.center (3 * B₁'.radius) ∩
          Metric.ball B₂'.center (3 * B₂'.radius)).Nonempty → B₁' = B₂') ∧
      IsEmbedded Φ₁ Θ'₁ ι₁ ∧
      (∀ B ∈ Θtilde.balls \ Θ₀.balls, ∀ z ∈ B.toSet, ∀ (hc : B.center ∈ Θ₀.root.toSet),
        dist (f' z) (f₀ B.center) <
          ε / 3 * distToBoundary (f₀ B.center)
            (Θ₁.minBall (f₀ B.center)
              (Θ₁.mem_dom_of_finite hΘ₁
                (hemb₁.im_subset (hmap₀.maps_dom _ (Θ₀.mem_dom_of_finite hΘ₀ hc))).1))) := by
  obtain ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, _, h_imp, rest⟩ :=
    exists_epsExtension_flat_avoid_core hg Θ₀ Θ₁ Θtilde Φ₁ hΘ₀ hΘ₁ hΘ₁_root hΘt hΦ₁ ω₀ ω₁
      ωtilde hω₁ hωt f₀ f₀_ ι₁ hmap₀ hemb₁ hinj₁ hcomm₀ hf₀_cont hroot_eq hsub hω_eq hext1
      h2root hε hext3 rCap hrCap avoidPts radScale hrS
  exact ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, h_imp hε_le, rest⟩

/-- Unavoided specialization of `exists_epsExtension_flat_avoid` with `radScale = 2`. -/
theorem exists_epsExtension_flat {W : Type*} {R : W → W → Prop} {g : W → W} [IsPreorder W R]
    (hg : ∀ u v, R u v → R (g u) (g v))
    (Θ₀ Θ₁ Θtilde : OpenBallTree) (Φ₁ : SegmentTree)
    (hΘ₀ : Θ₀.balls.Finite) (hΘ₁ : Θ₁.balls.Finite) (hΘ₁_root : Θ₁.root.radius = 1)
    (hΘt : Θtilde.balls.Finite) (hΦ₁ : Φ₁.branches.Finite)
    (ω₀ ω₁ ωtilde : OpenBall → W)
    (hω₁ : IsBallTreeCont R Θ₁ ω₁) (hωt : IsBallTreeCont R Θtilde ωtilde)
    (f₀ : Plane → Plane) (f₀_ : OpenBall → AxisSegment) (ι₁ : AxisSegment → OpenBall)
    (hmap₀ : IsTreeMap f₀ Θ₀ Φ₁ f₀_) (hemb₁ : IsEmbedded Φ₁ Θ₁ ι₁)
    (hinj₁ : Set.InjOn ι₁ Φ₁.branches)
    (hcomm₀ : ∀ B ∈ Θ₀.balls, g (ω₀ B) = ω₁ (ι₁ (f₀_ B)))
    (hf₀_cont : ContinuousOn f₀ (closure Θ₀.root.toSet))
    (hroot_eq : Θtilde.root = Θ₀.root) (hsub : Θ₀.balls ⊆ Θtilde.balls)
    (hω_eq : ∀ B ∈ Θ₀.balls, ωtilde B = ω₀ B)
    (hext1 : ∀ B ∈ Θtilde.balls \ Θ₀.balls, ∀ B' ∈ Θtilde.balls \ Θ₀.balls,
      (Metric.ball B.center (2 * B.radius) ∩ Metric.ball B'.center (2 * B'.radius)).Nonempty →
        B = B')
    (h2root : ∀ B ∈ Θtilde.balls \ Θ₀.balls, Metric.ball B.center (2 * B.radius) ⊆ Θ₀.root.toSet)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hext3 : ∀ B ∈ Θtilde.balls \ Θ₀.balls,
      (∀ z ∈ Metric.ball B.center (2 * B.radius),
        ∀ (hz : z ∈ Θ₀.root.toSet) (hc : B.center ∈ Θ₀.root.toSet),
          Θ₀.minBall z (Θ₀.mem_dom_of_finite hΘ₀ hz) =
            Θ₀.minBall B.center (Θ₀.mem_dom_of_finite hΘ₀ hc)) ∧
      (∀ (hc : B.center ∈ Θ₀.root.toSet),
        f₀ '' Metric.ball B.center (2 * B.radius) ⊆
          Metric.ball (f₀ B.center)
            (ε / 3 * distToBoundary (f₀ B.center)
              (Θ₁.minBall (f₀ B.center)
                (Θ₁.mem_dom_of_finite hΘ₁
                  (hemb₁.im_subset (hmap₀.maps_dom _ (Θ₀.mem_dom_of_finite hΘ₀ hc))).1)))))
    (rCap : Plane → ℝ) (hrCap : ∀ y, 0 < rCap y) :
    ∃ (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment)
      (Φ'₁ : SegmentTree) (Θ'₁ : OpenBallTree) (ι'₁ : AxisSegment → OpenBall)
      (ω'₁ : OpenBall → W),
      IsEpsExtension Θ₀ Θ₁ Φ₁ f₀ f₀_ ι₁ Θtilde Θ'₁ Φ'₁ f' f'_ ι'₁ ε ∧
      Θ'₁.balls.Finite ∧
      Φ'₁.branches.Finite ∧
      IsTreeMap f' Θtilde Φ'₁ f'_ ∧
      IsEmbedded Φ'₁ Θ'₁ ι'₁ ∧
      Set.InjOn ι'₁ Φ'₁.branches ∧
      IsBallTreeCont R Θ'₁ ω'₁ ∧
      (∀ B ∈ Θ₁.balls, ω'₁ B = ω₁ B) ∧
      (∀ B ∈ Θtilde.balls, g (ωtilde B) = ω'₁ (ι'₁ (f'_ B))) ∧
      ContinuousOn f' (closure Θ₀.root.toSet) ∧
      (∀ x ∈ (closure Θ₀.root.toSet) \ ⋃ B ∈ Θtilde.balls \ Θ₀.balls,
        Metric.ball B.center (2 * B.radius), f' x = f₀ x) ∧
      (∀ B' ∈ Θ'₁.balls \ Θ₁.balls,
        (∃ y, B'.radius ≤ rCap y ∧ dist B'.center y = B'.radius) ∧
        closure (Metric.ball B'.center (3 * B'.radius)) ⊆ Θ₁.root.toSet ∧
        (∀ B_old ∈ Θ₁.balls,
          closure (Metric.ball B'.center (3 * B'.radius)) ⊆ B_old.toSet ∨
            Disjoint (closure (Metric.ball B'.center (3 * B'.radius)))
              (closure B_old.toSet))) ∧
      (∀ B₁' ∈ Θ'₁.balls \ Θ₁.balls, ∀ B₂' ∈ Θ'₁.balls \ Θ₁.balls,
        (Metric.ball B₁'.center (3 * B₁'.radius) ∩
          Metric.ball B₂'.center (3 * B₂'.radius)).Nonempty → B₁' = B₂') ∧
      IsEmbedded Φ₁ Θ'₁ ι₁ := by
  obtain ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, _⟩ :=
    exists_epsExtension_flat_avoid hg Θ₀ Θ₁ Θtilde Φ₁ hΘ₀ hΘ₁ hΘ₁_root hΘt hΦ₁ ω₀ ω₁ ωtilde
      hω₁ hωt f₀ f₀_ ι₁ hmap₀ hemb₁ hinj₁ hcomm₀ hf₀_cont hroot_eq hsub hω_eq hext1 h2root hε
      hε_le hext3 rCap hrCap ∅ (fun _ ↦ 2) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
  exact ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun B hB ↦ ⟨(h12 B hB).1, (h12 B hB).2.1, (h12 B hB).2.2.2.2⟩, h13, h14⟩

/-- **`Lemma \ref{next}` (`DTLR2.tex:844–928`)**: given `Ω`, `n`, and `(Θtilde, ωtilde)` which is
`IsEpsExtendible` over `(Ω.Theta n, Ω.omega)` with `0 < ε`, constructs an extension
`(f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁)` satisfying `(etm1)`, `(etm2)`, and the repaired boundary-distance
inequality `(etm3)` for all `ε > 0` (together with `IsEpsExtension` whenever `ε ≤ 1`), whose
new balls `Θ'₁ \ Ω.Theta (n + 1)` are `IsEpsExtendible` over `(Ω.Theta (n + 1), Ω.omega)` for
`ε_next` with `3 * B'` pairwise disjoint and of radius `≤ ε_next / 16`. -/
theorem exists_epsExtension {W : Type*} {R : W → W → Prop} {g : W → W} [IsPreorder W R]
    (hg : ∀ u v, R u v → R (g u) (g v))
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    (Θtilde : OpenBallTree) (ωtilde : OpenBall → W)
    {ε ε_next : ℝ} (hε : 0 < ε) (hε_next : 0 < ε_next)
    (hext_in : IsEpsExtendible Ω hfin n Θtilde ωtilde ε) :
    ∃ (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment)
      (Φ'₁ : SegmentTree) (Θ'₁ : OpenBallTree) (ι'₁ : AxisSegment → OpenBall) (ω'₁ : OpenBall → W),
      ((Ω.Theta n).balls ⊆ Θtilde.balls ∧ Θtilde.root = (Ω.Theta n).root ∧
        (Ω.Theta (n + 1)).balls ⊆ Θ'₁.balls ∧ Θ'₁.root = (Ω.Theta (n + 1)).root ∧
        (Ω.Phi n).branches ⊆ Φ'₁.branches ∧ Φ'₁.root = (Ω.Phi n).root ∧
        (∀ b ∈ (Ω.Phi n).branches, ι'₁ b = Ω.iota n b) ∧
        (∀ B ∈ (Ω.Theta n).balls, f'_ B = Ω.f_ n B) ∧
        (∀ x ∈ (Ω.Theta n).root.toSet, dist (f' x) (Ω.f x) < ε) ∧
        (∀ (hfin1 : (Ω.Theta (n + 1)).balls.Finite), ∀ x ∈ (Ω.Theta n).root.toSet,
          ∀ (hfx : Ω.f x ∈ (Ω.Theta (n + 1)).root.toSet),
            (1 - ε) * distToBoundary (Ω.f x)
                ((Ω.Theta (n + 1)).minBallOfFinite hfin1 (Ω.f x) hfx) <
              distToBoundary (f' x)
                ((Ω.Theta (n + 1)).minBallOfFinite hfin1 (Ω.f x) hfx))) ∧
      (ε ≤ 1 → IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
        Θtilde Θ'₁ Φ'₁ f' f'_ ι'₁ ε) ∧
      IsEpsExtendible Ω hfin (n + 1) Θ'₁ ω'₁ ε_next ∧
      Θ'₁.balls.Finite ∧ Φ'₁.branches.Finite ∧
      IsTreeMap f' Θtilde Φ'₁ f'_ ∧
      IsEmbedded Φ'₁ Θ'₁ ι'₁ ∧
      Set.InjOn ι'₁ Φ'₁.branches ∧
      IsBallTreeCont R Θ'₁ ω'₁ ∧
      (∀ B ∈ (Ω.Theta (n + 1)).balls, ω'₁ B = Ω.omega B) ∧
      (∀ B ∈ Θtilde.balls, g (ωtilde B) = ω'₁ (ι'₁ (f'_ B))) ∧
      ContinuousOn f' (closure (Ω.Theta n).root.toSet) ∧
      (∀ x ∈ frontier (Ω.Theta n).root.toSet, f' x = Ω.f x) ∧
      (∀ B' ∈ Θ'₁.balls \ (Ω.Theta (n + 1)).balls,
        B'.radius ≤ ε_next / 16 ∧
        closure (Metric.ball B'.center (3 * B'.radius)) ⊆ (Ω.Theta (n + 1)).root.toSet ∧
        (∀ B_old ∈ (Ω.Theta (n + 1)).balls,
          closure (Metric.ball B'.center (3 * B'.radius)) ⊆ B_old.toSet ∨
            Disjoint (closure (Metric.ball B'.center (3 * B'.radius)))
              (closure B_old.toSet))) ∧
      (∀ B₁' ∈ Θ'₁.balls \ (Ω.Theta (n + 1)).balls,
        ∀ B₂' ∈ Θ'₁.balls \ (Ω.Theta (n + 1)).balls,
        (Metric.ball B₁'.center (3 * B₁'.radius) ∩
          Metric.ball B₂'.center (3 * B₂'.radius)).Nonempty → B₁' = B₂') := by
  classical
  have hrCap_ex : ∀ y : Plane, ∃ r > 0, r ≤ ε_next / 16 ∧ (y ∈ (Ω.Theta (n + 1)).root.toSet →
      (∀ z ∈ Metric.ball y (4 * r), z ∈ (Ω.Theta (n + 1)).root.toSet) ∧
      (∀ (hc : y ∈ (Ω.Theta (n + 1)).root.toSet),
        Ω.f '' Metric.ball y (4 * r) ⊆
          Metric.ball (Ω.f y)
            (min ε_next 1 / 12 * distToBoundary (Ω.f y)
              ((Ω.Theta (n + 2)).minBall (Ω.f y)
                ((Ω.Theta (n + 2)).mem_dom_of_finite (hfin (n + 2))
                  (Ω.maps_root_of_finite hfin (n + 1) hc)))))) := by
    intro y
    by_cases hy : y ∈ (Ω.Theta (n + 1)).root.toSet
    · obtain ⟨δ₁, hδ1_pos, hδ1_sub⟩ :=
        Metric.isOpen_iff.mp (Ω.Theta (n + 1)).root.isOpen_toSet y hy
      let C_y := (Ω.Theta (n + 2)).minBall (Ω.f y)
        ((Ω.Theta (n + 2)).mem_dom_of_finite (hfin (n + 2))
          (Ω.maps_root_of_finite hfin (n + 1) hy))
      have hd_pos : 0 < min ε_next 1 / 12 * distToBoundary (Ω.f y) C_y :=
        mul_pos (div_pos (lt_min hε_next one_pos) (by norm_num))
          (distToBoundary_pos_iff.mpr ((Ω.Theta (n + 2)).minBall_mem_ancestors _).2)
      have hcont : ContinuousAt Ω.f y :=
        (Ω.f_cont_at (n + 1)).continuousAt
          (Filter.mem_of_superset ((Ω.Theta (n + 1)).root.isOpen_toSet.mem_nhds hy) subset_closure)
      obtain ⟨δ₂, hδ2_pos, hδ2_sub⟩ := Metric.continuousAt_iff.mp hcont _ hd_pos
      let r := min (ε_next / 16) (min (δ₁ / 4) (δ₂ / 4))
      refine ⟨r, lt_min (by positivity) (lt_min (by positivity) (by positivity)),
        min_le_left _ _, fun _ ↦ ⟨fun z hz ↦ ?_, fun _ w ⟨z, hz, hw⟩ ↦ ?_⟩⟩
      · rw [Metric.mem_ball] at hz
        exact hδ1_sub (Metric.mem_ball.mpr
          (by have : r ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith))
      · subst hw; rw [Metric.mem_ball] at hz
        exact hδ2_sub (by
          have : r ≤ δ₂ / 4 := (min_le_right _ _).trans (min_le_right _ _)
          linarith)
    · exact ⟨ε_next / 16, by positivity, le_rfl, fun h ↦ False.elim (hy h)⟩
  let rCap (y : Plane) : ℝ := (hrCap_ex y).choose
  have hrCap_pos : ∀ y, 0 < rCap y := fun y ↦ (hrCap_ex y).choose_spec.1
  have hrCap_le : ∀ y, rCap y ≤ ε_next / 16 := fun y ↦ (hrCap_ex y).choose_spec.2.1
  obtain ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, hcore_ext, hext_of_le, hΘ'₁_fin, hΦ'₁_fin, htree_map,
      hemb'₁, hinj'₁, hω'₁_cont, hω'₁_old, hcomm', hf'_cont, hf'_out, hnew_info, hnew_disj,
      hemb_old_new, _⟩ :=
    exists_epsExtension_flat_avoid_core hg (Ω.Theta n) (Ω.Theta (n + 1)) Θtilde (Ω.Phi n)
      (hfin n) (hfin (n + 1)) (Ω.root_radius_one (n + 1))
      hext_in.balls_finite (Ω.Phi_branches_finite hfin n)
      Ω.omega Ω.omega ωtilde (Ω.omega_cont (n + 1)) hext_in.omega_cont
      Ω.f (Ω.f_ n) (Ω.iota n) (Ω.tree_map n) (Ω.embedded n) (Ω.injOn_iota n)
      (Ω.comm_omega n) (Ω.f_cont_at n)
      hext_in.root_eq hext_in.balls_subset hext_in.omega_eq
      hext_in.ext1 hext_in.new_double_in_root hε hext_in.ext3
      rCap hrCap_pos ∅ (fun _ ↦ 2) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
  have hnew_ext3 : ∀ B ∈ Θ'₁.balls \ (Ω.Theta (n + 1)).balls,
      (∀ z ∈ Metric.ball B.center (2 * B.radius),
        ∀ (hz : z ∈ (Ω.Theta (n + 1)).root.toSet)
          (hc : B.center ∈ (Ω.Theta (n + 1)).root.toSet),
          (Ω.Theta (n + 1)).minBall z ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hz) =
            (Ω.Theta (n + 1)).minBall B.center
              ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hc)) ∧
      (∀ (hc : B.center ∈ (Ω.Theta (n + 1)).root.toSet),
        Ω.f '' Metric.ball B.center (2 * B.radius) ⊆
          Metric.ball (Ω.f B.center)
            (ε_next / 3 * distToBoundary (Ω.f B.center)
              ((Ω.Theta (n + 2)).minBall (Ω.f B.center)
                ((Ω.Theta (n + 2)).mem_dom_of_finite (hfin (n + 2))
                  (Ω.maps_root_of_finite hfin (n + 1) hc))))) := by
    intro B hB
    obtain ⟨⟨y, hy_rad, hdist_cy⟩, h3_root, _, _, hsplit⟩ := hnew_info B hB
    have hy_root : y ∈ (Ω.Theta (n + 1)).root.toSet :=
      h3_root (subset_closure (by
        rw [Metric.mem_ball, dist_comm, hdist_cy]; linarith [B.radius_pos]))
    have hmin_3 : ∀ z ∈ Metric.ball B.center (3 * B.radius),
        ∀ (hz : z ∈ (Ω.Theta (n + 1)).root.toSet)
          (hc : B.center ∈ (Ω.Theta (n + 1)).root.toSet),
          (Ω.Theta (n + 1)).minBall z ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hz) =
            (Ω.Theta (n + 1)).minBall B.center
              ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hc) := by
      intro z hz hz_root hc_root
      have hz_m := (Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hz_root
      have hc_m := (Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hc_root
      have hz_3 : z ∈ closure (Metric.ball B.center (3 * B.radius)) := subset_closure hz
      have hc_3 : B.center ∈ closure (Metric.ball B.center (3 * B.radius)) :=
        subset_closure (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 3) B.radius_pos))
      let B_z := (Ω.Theta (n + 1)).minBall z hz_m
      let B_c := (Ω.Theta (n + 1)).minBall B.center hc_m
      have hBz_sub : B_z.toSet ⊆ B_c.toSet := by
        rcases hsplit B_c ((Ω.Theta (n + 1)).minBall_mem_ancestors hc_m).1 with h | h
        · exact (Ω.Theta (n + 1)).minBall_subset_of_mem_ancestors hz_m
            ⟨((Ω.Theta (n + 1)).minBall_mem_ancestors hc_m).1, h hz_3⟩
        · exact False.elim (Set.disjoint_left.mp h hc_3
            (subset_closure ((Ω.Theta (n + 1)).minBall_mem_ancestors hc_m).2))
      have hBc_sub : B_c.toSet ⊆ B_z.toSet := by
        rcases hsplit B_z ((Ω.Theta (n + 1)).minBall_mem_ancestors hz_m).1 with h | h
        · exact (Ω.Theta (n + 1)).minBall_subset_of_mem_ancestors hc_m
            ⟨((Ω.Theta (n + 1)).minBall_mem_ancestors hz_m).1, h hc_3⟩
        · exact False.elim (Set.disjoint_left.mp h hz_3
            (subset_closure ((Ω.Theta (n + 1)).minBall_mem_ancestors hz_m).2))
      exact OpenBall.toSet_inj (Set.Subset.antisymm hBz_sub hBc_sub)
    refine ⟨fun z hz ↦ hmin_3 z (Metric.ball_subset_ball (by linarith [B.radius_pos]) hz),
      fun hc_root ↦ ?_⟩
    have hcap := ((hrCap_ex y).choose_spec.2.2 hy_root).2 hy_root
    have h2_sub_4y : Metric.ball B.center (2 * B.radius) ⊆ Metric.ball y (4 * rCap y) := by
      intro z hz; rw [Metric.mem_ball] at hz ⊢
      have htri := dist_triangle z B.center y
      linarith [hy_rad, hdist_cy, B.radius_pos]
    have hc_4y : B.center ∈ Metric.ball y (4 * rCap y) :=
      h2_sub_4y (Metric.mem_ball_self (mul_pos zero_lt_two B.radius_pos))
    have hy_3B : y ∈ Metric.ball B.center (3 * B.radius) := by
      rw [Metric.mem_ball, dist_comm, hdist_cy]; linarith [B.radius_pos]
    have hmin_y_c := hmin_3 y hy_3B hy_root hc_root
    let C_y := (Ω.Theta (n + 2)).minBall (Ω.f y)
      ((Ω.Theta (n + 2)).mem_dom_of_finite (hfin (n + 2))
        (Ω.maps_root_of_finite hfin (n + 1) hy_root))
    let C_c := (Ω.Theta (n + 2)).minBall (Ω.f B.center)
      ((Ω.Theta (n + 2)).mem_dom_of_finite (hfin (n + 2))
        (Ω.maps_root_of_finite hfin (n + 1) hc_root))
    have hC_eq : C_c = C_y := by
      have hc_dom1 := (Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hc_root
      have hy_dom1 := (Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1)) hy_root
      dsimp only [C_c, C_y]
      rw [(Ω.embedded (n + 1)).commutes _ ((Ω.tree_map (n + 1)).maps_dom _ hc_dom1),
        (Ω.embedded (n + 1)).commutes _ ((Ω.tree_map (n + 1)).maps_dom _ hy_dom1),
        (Ω.tree_map (n + 1)).commutes_dom B.center hc_dom1,
        (Ω.tree_map (n + 1)).commutes_dom y hy_dom1, hmin_y_c]
    rw [show (Ω.Theta (n + 2)).minBall (Ω.f B.center)
      ((Ω.Theta (n + 2)).mem_dom_of_finite (hfin (n + 2))
        (Ω.maps_root_of_finite hfin (n + 1) hc_root)) = C_c from rfl, hC_eq]
    have hfc_ball :
        dist (Ω.f B.center) (Ω.f y) < min ε_next 1 / 12 * distToBoundary (Ω.f y) C_y :=
      Metric.mem_ball.mp (hcap ⟨B.center, hc_4y, rfl⟩)
    have hdb_y_pos : 0 < distToBoundary (Ω.f y) C_y :=
      distToBoundary_pos_iff.mpr ((Ω.Theta (n + 2)).minBall_mem_ancestors _).2
    have hdb_le : distToBoundary (Ω.f y) C_y ≤
        distToBoundary (Ω.f B.center) C_y + dist (Ω.f B.center) (Ω.f y) := by
      have h1 : -dist (Ω.f B.center) (Ω.f y) ≤
          distToBoundary (Ω.f B.center) C_y - distToBoundary (Ω.f y) C_y :=
        (abs_le.mp (abs_distToBoundary_sub_le (Ω.f B.center) (Ω.f y) C_y)).1
      linarith
    rintro w ⟨z, hz, rfl⟩
    have hfz_ball :
        dist (Ω.f z) (Ω.f y) < min ε_next 1 / 12 * distToBoundary (Ω.f y) C_y :=
      Metric.mem_ball.mp (hcap ⟨z, h2_sub_4y hz, rfl⟩)
    rw [Metric.mem_ball]
    have htri := dist_triangle (Ω.f z) (Ω.f y) (Ω.f B.center)
    rw [dist_comm (Ω.f y) (Ω.f B.center)] at htri
    have hm1 : min ε_next 1 ≤ ε_next := min_le_left _ _
    have hm2 : min ε_next 1 ≤ 1 := min_le_right _ _
    have hbound1 : dist (Ω.f z) (Ω.f B.center) < ε_next / 6 * distToBoundary (Ω.f y) C_y := by
      have h1 : dist (Ω.f z) (Ω.f y) < ε_next / 12 * distToBoundary (Ω.f y) C_y :=
        hfz_ball.trans_le (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm1 (by norm_num))
          hdb_y_pos.le)
      have h2 : dist (Ω.f B.center) (Ω.f y) < ε_next / 12 * distToBoundary (Ω.f y) C_y :=
        hfc_ball.trans_le (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm1 (by norm_num))
          hdb_y_pos.le)
      linarith
    have hbound2 : (11 / 12 : ℝ) * distToBoundary (Ω.f y) C_y <
        distToBoundary (Ω.f B.center) C_y := by
      have h2 : dist (Ω.f B.center) (Ω.f y) < 1 / 12 * distToBoundary (Ω.f y) C_y :=
        hfc_ball.trans_le (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm2 (by norm_num))
          hdb_y_pos.le)
      linarith
    have hbound3 : ε_next / 6 * distToBoundary (Ω.f y) C_y <
        ε_next / 3 * distToBoundary (Ω.f B.center) C_y := by
      have : distToBoundary (Ω.f y) C_y < 2 * distToBoundary (Ω.f B.center) C_y := by
        linarith
      nlinarith
    exact hbound1.trans hbound3
  refine ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, hcore_ext, hext_of_le,
    ⟨hcore_ext.2.2.2.1, hcore_ext.2.2.1, hΘ'₁_fin,
      hω'₁_old, hω'₁_cont, fun B₁ h1 B₂ h2 hinter ↦ ?_, fun _ ↦ hemb_old_new,
      fun B hB z hz ↦ ?_, hnew_ext3⟩,
    hΘ'₁_fin, hΦ'₁_fin, htree_map, hemb'₁, hinj'₁, hω'₁_cont,
    hω'₁_old, hcomm', hf'_cont, fun x hx ↦ ?_, fun B' hB' ↦ ?_, hnew_disj⟩
  · exact hnew_disj B₁ h1 B₂ h2
      ⟨hinter.choose, Metric.ball_subset_ball (by linarith [B₁.radius_pos]) hinter.choose_spec.1,
        Metric.ball_subset_ball (by linarith [B₂.radius_pos]) hinter.choose_spec.2⟩
  · exact (hnew_info B hB).2.1 (subset_closure
      (Metric.ball_subset_ball (by linarith [B.radius_pos]) hz))
  · exact hf'_out x ⟨frontier_subset_closure hx, fun hmem ↦ by
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨B, hB, hxb⟩ := hmem
      exact ((Ω.Theta n).root.isOpen_toSet.interior_eq ▸ hx.2)
        (hext_in.new_double_in_root B hB hxb)⟩
  · obtain ⟨⟨y, hy_rad, _⟩, h3_root, _, _, hsplit⟩ := hnew_info B' hB'
    exact ⟨hy_rad.trans (hrCap_le y), h3_root, hsplit⟩

/-- Specialization of `exists_epsExtension` for `0 < ε ≤ 1` yielding `IsEpsExtension` directly. -/
theorem exists_strongEpsExtension {W : Type*} {R : W → W → Prop} {g : W → W} [IsPreorder W R]
    (hg : ∀ u v, R u v → R (g u) (g v))
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    (Θtilde : OpenBallTree) (ωtilde : OpenBall → W)
    {ε ε_next : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) (hε_next : 0 < ε_next)
    (hext_in : IsEpsExtendible Ω hfin n Θtilde ωtilde ε) :
    ∃ (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment)
      (Φ'₁ : SegmentTree) (Θ'₁ : OpenBallTree) (ι'₁ : AxisSegment → OpenBall) (ω'₁ : OpenBall → W),
      IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
        Θtilde Θ'₁ Φ'₁ f' f'_ ι'₁ ε ∧
      IsEpsExtendible Ω hfin (n + 1) Θ'₁ ω'₁ ε_next ∧
      Θ'₁.balls.Finite ∧ Φ'₁.branches.Finite ∧
      IsTreeMap f' Θtilde Φ'₁ f'_ ∧
      IsEmbedded Φ'₁ Θ'₁ ι'₁ ∧
      Set.InjOn ι'₁ Φ'₁.branches ∧
      IsBallTreeCont R Θ'₁ ω'₁ ∧
      (∀ B ∈ (Ω.Theta (n + 1)).balls, ω'₁ B = Ω.omega B) ∧
      (∀ B ∈ Θtilde.balls, g (ωtilde B) = ω'₁ (ι'₁ (f'_ B))) ∧
      ContinuousOn f' (closure (Ω.Theta n).root.toSet) ∧
      (∀ x ∈ frontier (Ω.Theta n).root.toSet, f' x = Ω.f x) ∧
      (∀ B' ∈ Θ'₁.balls \ (Ω.Theta (n + 1)).balls,
        B'.radius ≤ ε_next / 16 ∧
        closure (Metric.ball B'.center (3 * B'.radius)) ⊆ (Ω.Theta (n + 1)).root.toSet ∧
        (∀ B_old ∈ (Ω.Theta (n + 1)).balls,
          closure (Metric.ball B'.center (3 * B'.radius)) ⊆ B_old.toSet ∨
            Disjoint (closure (Metric.ball B'.center (3 * B'.radius)))
              (closure B_old.toSet))) ∧
      (∀ B₁' ∈ Θ'₁.balls \ (Ω.Theta (n + 1)).balls,
        ∀ B₂' ∈ Θ'₁.balls \ (Ω.Theta (n + 1)).balls,
        (Metric.ball B₁'.center (3 * B₁'.radius) ∩
          Metric.ball B₂'.center (3 * B₂'.radius)).Nonempty → B₁' = B₂') := by
  obtain ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, _, himp, rest⟩ :=
    exists_epsExtension hg Ω hfin n Θtilde ωtilde hε hε_next hext_in
  exact ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, himp hε_le, rest⟩

end NextLemma

end Papers.arxiv_2611_12499
