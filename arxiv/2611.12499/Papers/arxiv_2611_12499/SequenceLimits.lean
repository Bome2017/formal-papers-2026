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

public import Papers.arxiv_2611_12499.LayeredExtensions

/-!
# Partial Dynamic Sequences, $\varepsilon$-Dense Extensions, and Limits

Formalizes the three sequence-level results of `arXiv:2611.12499` (`DTLR2.tex` Section 6):

- **`Lemma \ref{partial}` (`exists_partial_epsDense`)**:
  iterated partial-sequence construction up to stage `N`, with `(ε / 2)`-dense approximations,
  `ε`-extensions on `n < N`, and a `LayeredExtendible` top stage `N + 1`.
- **`Corollary \ref{cor}` (`exists_epsDense_dynamicSequence`)**:
  full infinite `ε`-dense extension `Ω'` of any finite dynamic sequence `Ω`.
- **`Lemma \ref{isdyn}` (`dynamicSequence_limit`)**: limit dynamic sequence `Ω_lim` of an
  exponentially refining sequence `(Ω_m)_{m ∈ ℕ}` with `(1 / 2) ^ (m + 1)`-density, together
  with `IsStrongDenseSeq` on each component tree `Ω_lim.Theta n`.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section Helpers

lemma locallyFinite_root_closures {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) :
    LocallyFinite (fun n : ℕ ↦ closure (Ω.Theta n).root.toSet) := by
  intro x
  refine ⟨Metric.ball x 1, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one), ?_⟩
  by_contra hinf
  have hsub : {n : ℕ | (closure (Ω.Theta n).root.toSet ∩ Metric.ball x 1).Nonempty} ⊆
      {n : ℕ | (Ω.Theta n).root.center ∈ Metric.closedBall x 2} := by
    rintro n ⟨y, hy_cl, hy_ball⟩
    rw [OpenBall.closure_toSet, Ω.root_radius_one n, Metric.mem_closedBall] at hy_cl
    rw [Metric.mem_ball, dist_comm y x] at hy_ball
    change (Ω.Theta n).root.center ∈ Metric.closedBall x 2
    rw [Metric.mem_closedBall, dist_comm]
    linarith [dist_triangle x y (Ω.Theta n).root.center]
  have hcomp : IsCompact (Metric.closedBall x 2) := isCompact_closedBall x 2
  have hinf2 : {n : ℕ | (Ω.Theta n).root.center ∈ Metric.closedBall x 2}.Infinite :=
    Set.Infinite.mono hsub hinf
  let step (m : ℕ) : {n : ℕ // m < n ∧ (Ω.Theta n).root.center ∈ Metric.closedBall x 2} :=
    let h := hinf2.exists_gt m
    ⟨h.choose, h.choose_spec.2, h.choose_spec.1⟩
  let seq : ℕ → ℕ := Nat.rec (step 0).1 (fun _ m ↦ (step m).1)
  have hseq_mem : ∀ k, (Ω.Theta (seq k)).root.center ∈ Metric.closedBall x 2 := fun k ↦ by
    cases k with
    | zero => exact (step 0).2.2
    | succ k => exact (step (seq k)).2.2
  have hseq_lt : ∀ a b, a < b → seq a < seq b := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
      · exact (ih hlt).trans (step (seq b)).2.1
      · exact (step (seq a)).2.1
  have hseq_inj : Function.Injective seq := fun a b hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (hseq_lt a b h).ne
    · rfl
    · exact absurd hab.symm (hseq_lt b a h).ne
  obtain ⟨c, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hseq_mem
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨N, hN⟩ := hφ_lim (1 / 2) (by positivity)
  have hne : seq (φ N) ≠ seq (φ (N + 1)) :=
    fun h ↦ (hφ_mono (Nat.lt_succ_self N)).ne (hseq_inj h)
  have hd1 := hN N le_rfl
  have hd2 := hN (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_apply] at hd1 hd2
  have hdist : dist (Ω.Theta (seq (φ N))).root.center
      (Ω.Theta (seq (φ (N + 1)))).root.center < 1 := by
    linarith [dist_triangle_right (Ω.Theta (seq (φ N))).root.center
      (Ω.Theta (seq (φ (N + 1)))).root.center c]
  have hc_in : (Ω.Theta (seq (φ (N + 1)))).root.center ∈
      closure (Ω.Theta (seq (φ N))).root.toSet := by
    rw [OpenBall.closure_toSet, Ω.root_radius_one, Metric.mem_closedBall, dist_comm]
    exact hdist.le
  have hc_in2 : (Ω.Theta (seq (φ (N + 1)))).root.center ∈
      closure (Ω.Theta (seq (φ (N + 1)))).root.toSet :=
    subset_closure (OpenBall.center_mem_toSet _)
  exact Set.disjoint_left.mp (Ω.root_disjoint _ _ hne) hc_in hc_in2

lemma continuousOn_of_locallyFinite_disjoint {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (S : ℕ → Set X) (hS_closed : ∀ n, IsClosed (S n))
    (hS_disj : ∀ m n, m ≠ n → Disjoint (S m) (S n)) (hS_lf : LocallyFinite S)
    (f : X → Y) (hf : ∀ n, ContinuousOn f (S n)) :
    ContinuousOn f (⋃ n, S n) := by
  intro x hx
  rw [Set.mem_iUnion] at hx
  obtain ⟨n, hxn⟩ := hx
  obtain ⟨U, hxU, hU_fin⟩ := hS_lf x
  let V : Set X := interior U \ ⋃ m ∈ hU_fin.toFinset.erase n, S m
  have hV_open : IsOpen V :=
    isOpen_interior.sdiff (isClosed_biUnion_finset fun m _ ↦ hS_closed m)
  have hxV : x ∈ V := by
    refine ⟨mem_interior_iff_mem_nhds.mpr hxU, fun hmem ↦ ?_⟩
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨m, hm, hxm⟩ := hmem
    exact Set.disjoint_left.mp (hS_disj m n (Finset.ne_of_mem_erase hm)) hxm hxn
  have hV_sub : (⋃ k, S k) ∩ V ⊆ S n := by
    rintro y ⟨hyU, hyV⟩
    rw [Set.mem_iUnion] at hyU
    obtain ⟨m, hym⟩ := hyU
    have hm_in : m ∈ hU_fin.toFinset :=
      hU_fin.mem_toFinset.mpr ⟨y, hym, interior_subset hyV.1⟩
    by_cases hmn : m = n
    · rwa [← hmn]
    · exact False.elim (hyV.2 (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hmn, hm_in⟩, hym⟩))
  have hcont_V : ContinuousWithinAt f ((⋃ k, S k) ∩ V) x :=
    (hf n x hxn).mono hV_sub
  exact (continuousWithinAt_inter (hV_open.mem_nhds hxV)).mp hcont_V

end Helpers

section PartialSequence

/-- `ε`-stage schedule for the inductive construction of `Lemma \ref{partial}`. -/
private noncomputable def stageEps (ε : ℝ) (N : ℕ) : ℝ :=
  ε / (64 * ((N : ℝ) + 4) ^ 2)

private lemma stageEps_pos {ε : ℝ} (hε : 0 < ε) (N : ℕ) : 0 < stageEps ε N := by
  dsimp only [stageEps]; positivity

private lemma stageEps_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    stageEps ε N ≤ (2 / 3 * ε) / (8 * (((N + 1 : ℕ) : ℝ) + 1)) := by
  dsimp only [stageEps]
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : 8 * ((N : ℝ) + 1 + 1) ≤ 2 / 3 * (64 * ((N : ℝ) + 4) ^ 2) := by nlinarith
  calc ε * (8 * ((N : ℝ) + 1 + 1))
      ≤ ε * (2 / 3 * (64 * ((N : ℝ) + 4) ^ 2)) := mul_le_mul_of_nonneg_left hpoly hε.le
    _ = (2 / 3 * ε) * (64 * ((N : ℝ) + 4) ^ 2) := by ring

private lemma stageEps_le_one {ε : ℝ} (_hε : 0 < ε) (hε_le : ε ≤ 1) (N : ℕ) :
    stageEps ε N ≤ 1 := by
  dsimp only [stageEps]
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [div_le_one (by positivity)]
  nlinarith

/-- State at stage `N` of the recursive partial-sequence construction (`Lemma \ref{partial}`). -/
private structure PartialStepState {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (ε : ℝ) (N : ℕ) where
  Θcheck : ℕ → OpenBallTree
  ω_at : ℕ → OpenBall → W
  Φcheck : ℕ → SegmentTree
  fcheck_at : ℕ → Plane → Plane
  fcheck_ : ℕ → OpenBall → AxisSegment
  iotacheck : ℕ → AxisSegment → OpenBall
  Θtilde_top : OpenBallTree
  ωtilde_top : OpenBall → W
  lay_top : LayeredExtendible Ω hfin (N + 1) Θtilde_top ωtilde_top (stageEps ε N) (N + 1)
  dense_at : ∀ n ≤ N, IsStrongEpsDense R (Ω.Theta n) (Θcheck n) (ω_at n) ε
  fin_at : ∀ n ≤ N, (Θcheck n).balls.Finite ∧ (Φcheck n).branches.Finite
  sub_at : ∀ n ≤ N, (Ω.Theta n).balls ⊆ (Θcheck n).balls ∧
    (Θcheck n).root = (Ω.Theta n).root ∧
    (∀ B ∈ (Ω.Theta n).balls, ω_at n B = Ω.omega B) ∧
    IsBallTreeCont R (Θcheck n) (ω_at n)
  phi_ext : ∀ n ≤ N, (Ω.Phi n).branches ⊆ (Φcheck n).branches ∧
    (Φcheck n).root = (Ω.Phi n).root ∧
    (∀ b ∈ (Ω.Phi n).branches, iotacheck n b = Ω.iota n b)
  map_at : ∀ n ≤ N, IsTreeMap (fcheck_at n) (Θcheck n) (Φcheck n) (fcheck_ n)
  inj_at : ∀ n ≤ N, Set.InjOn (iotacheck n) (Φcheck n).branches
  cont_at : ∀ n ≤ N, ContinuousOn (fcheck_at n) (closure (Ω.Theta n).root.toSet)
  front_at : ∀ n ≤ N, ∀ x ∈ frontier (Ω.Theta n).root.toSet, fcheck_at n x = Ω.f x
  emb_lt : ∀ n < N, IsEmbedded (Φcheck n) (Θcheck (n + 1)) (iotacheck n)
  comm_lt : ∀ n < N, ∀ B ∈ (Θcheck n).balls,
    g (ω_at n B) = ω_at (n + 1) (iotacheck n (fcheck_ n B))
  ext_lt : ∀ n < N, IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f
    (Ω.f_ n) (Ω.iota n) (Θcheck n) (Θcheck (n + 1)) (Φcheck n)
    (fcheck_at n) (fcheck_ n) (iotacheck n) ε
  emb_top : IsEmbedded (Φcheck N) Θtilde_top (iotacheck N)
  comm_top : ∀ B ∈ (Θcheck N).balls,
    g (ω_at N B) = ωtilde_top (iotacheck N (fcheck_ N B))
  ext_top : IsEpsExtension (Ω.Theta N) (Ω.Theta (N + 1)) (Ω.Phi N) Ω.f
    (Ω.f_ N) (Ω.iota N) (Θcheck N) Θtilde_top (Φcheck N)
    (fcheck_at N) (fcheck_ N) (iotacheck N) ε

/-- Existence of base stage `N = 0` of `PartialStepState`. -/
private lemma nonempty_partialStepBase {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) :
    Nonempty (PartialStepState Ω hfin ε 0) := by
  classical
  have hGrid0 : (epsGrid ((ε / 3) / 2) ((Ω.Theta 0).treeInterior \ ∅)).Finite := by
    simpa using epsGrid_finite (half_pos (by positivity : 0 < ε / 3)) (Ω.Theta 0) (hfin 0)
  have hmaps0 : Set.MapsTo Ω.f (Ω.Theta 0).root.toSet (Ω.Theta 1).root.toSet :=
    fun x hx ↦ Ω.maps_root_of_finite hfin 0 hx
  obtain ⟨Θ0, ω0, h0_dense, h0_fin, h0_sub, h0_root, h0_old, h0_cont, _, h0_disj,
    h0_2root, h0_ext3⟩ := exists_epsExtendibleRefinement_flat hlf lim (Ω.Theta 0) (Ω.Theta 1)
    (hfin 0) (hfin 1) Ω.omega (Ω.omega_cont 0) Ω.f
    ((Ω.f_cont_at 0).mono subset_closure) hmaps0 ∅ isClosed_empty interior_empty
    (by positivity : 0 < ε / 3) hGrid0
  have hext_in0 : IsEpsExtendible Ω hfin 0 Θ0 ω0 (ε / 3) :=
    ⟨h0_root, h0_sub, h0_fin, h0_old, h0_cont, h0_disj,
      fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), h0_2root, h0_ext3⟩
  obtain ⟨f0, f0_, Φ0, Θ1, ι0, ω1, hext0, hext1_in, hΘ1_fin, hΦ0_fin, hmap0, hemb0, hinj0,
    hω1_cont, hω1_old, hcomm0, hf0_cont, hf0_front, h1_new, h1_disj⟩ :=
    exists_strongEpsExtension hg Ω hfin 0 Θ0 ω0 (by positivity : 0 < ε / 3)
      (by linarith) (stageEps_pos hε 0) hext_in0
  have hlay0_ω1 : LayeredExtendible Ω hfin 1 (Ω.Theta 1) ω1 (stageEps ε 0) 0 :=
    { Ξ := fun _ ↦ Ω.Theta 1
      start_eq := rfl
      top_eq := rfl
      root_eq := fun _ _ ↦ rfl
      balls_mono := fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
      balls_fin := fun _ _ ↦ hfin 1
      omega_eq := hω1_old
      omega_cont := fun B₁ h1 B₂ h2 hsub ↦
        hω1_cont B₁ (hext1_in.balls_subset h1) B₂ (hext1_in.balls_subset h2) hsub
      ext2 := fun _ ↦ Ω.embedded 0
      layer_disj := fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
      layer_in_root := fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
      layer_split := fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
      layer_rad := fun _ h ↦ False.elim (Nat.not_lt_zero _ h)
      layer_ext3 := fun _ h ↦ False.elim (Nat.not_lt_zero _ h) }
  have hlay1 : LayeredExtendible Ω hfin 1 Θ1 ω1 (stageEps ε 0) 1 := by
    refine hlay0_ω1.extend_layer
      hext0.theta1_root hext1_in.balls_subset hΘ1_fin hω1_cont
      (fun _ ↦ hext1_in.ext2 Nat.zero_lt_one)
      h1_disj (fun B hB ↦ (h1_new B hB).2.1) (fun B hB ↦ (h1_new B hB).2.2)
      (fun B hB ↦ (h1_new B hB).1) (fun B hB ↦ ?_)
    have hpair := hext1_in.ext3 B hB
    refine ⟨hpair.1, fun hc ↦ ?_⟩
    have hmin_eq : min (stageEps ε 0) 1 = stageEps ε 0 :=
      min_eq_left (stageEps_le_one hε hε_le 0)
    simpa [hmin_eq] using hpair.2 hc
  have h0_dense_eps : IsStrongEpsDense R (Ω.Theta 0) Θ0 ω0 ε := by
    refine ⟨h0_dense.1, fun hfin_0 x hx₀ hx₁ w hw ↦ ?_, fun B hB ↦ ?_⟩
    · obtain ⟨B, hB, hωB, hsubB⟩ := h0_dense.2.1 hfin_0 x hx₀ hx₁ w hw
      exact ⟨B, hB, hωB, hsubB.trans (Metric.ball_subset_ball (by linarith))⟩
    · exact (h0_dense.2.2 B hB).trans (by linarith)
  have hext0_eps : IsEpsExtension (Ω.Theta 0) (Ω.Theta 1) (Ω.Phi 0) Ω.f (Ω.f_ 0) (Ω.iota 0)
      Θ0 Θ1 Φ0 f0 f0_ ι0 ε :=
    ⟨hext0.theta0_sub, hext0.theta0_root, hext0.theta1_sub, hext0.theta1_root,
      hext0.phi1_sub, hext0.phi1_root, hext0.iota_eq, hext0.etm1,
      fun x hx ↦ (hext0.etm2 x hx).trans (by linarith),
      fun hfin1 x hx hfx ↦ (hext0.etm3 hfin1 x hx hfx).trans
        (mul_lt_mul_of_pos_right (by linarith)
          (distToBoundary_pos_iff.mpr ((Ω.Theta 1).minBall_mem_ancestors _).2))⟩
  exact ⟨⟨fun _ ↦ Θ0, fun _ ↦ ω0, fun _ ↦ Φ0, fun _ ↦ f0, fun _ ↦ f0_, fun _ ↦ ι0,
    Θ1, ω1, hlay1, fun n hn ↦ by obtain rfl : n = 0 := (by omega); exact h0_dense_eps,
    fun n hn ↦ by obtain rfl : n = 0 := (by omega); exact ⟨h0_fin, hΦ0_fin⟩,
    fun n hn ↦ by obtain rfl : n = 0 := (by omega); exact ⟨h0_sub, h0_root, h0_old, h0_cont⟩,
    fun n hn ↦ by
      obtain rfl : n = 0 := (by omega)
      exact ⟨hext0.phi1_sub, hext0.phi1_root, hext0.iota_eq⟩,
    fun n hn ↦ by obtain rfl : n = 0 := (by omega); exact hmap0,
    fun n hn ↦ by obtain rfl : n = 0 := (by omega); exact hinj0,
    fun n hn ↦ by obtain rfl : n = 0 := (by omega); exact hf0_cont,
    fun n hn ↦ by obtain rfl : n = 0 := (by omega); exact hf0_front,
    fun _ h ↦ False.elim (Nat.not_lt_zero _ h),
    fun _ h ↦ False.elim (Nat.not_lt_zero _ h),
    fun _ h ↦ False.elim (Nat.not_lt_zero _ h),
    hemb0, hcomm0, hext0_eps⟩⟩

/-- Base stage `N = 0` of `PartialStepState`. -/
private noncomputable def partialStepBase {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) :
    PartialStepState Ω hfin ε 0 :=
  Classical.choice (nonempty_partialStepBase hg hlf lim Ω hfin hε hε_le)

/-- Existence of inductive step `N → N + 1` of `PartialStepState` (`Lemma \ref{partial}`). -/
private lemma exists_partialStepSucc {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) {N : ℕ}
    (st : PartialStepState Ω hfin ε N) :
    ∃ st' : PartialStepState Ω hfin ε (N + 1),
      ∀ n ≤ N, st'.Θcheck n = st.Θcheck n ∧
        st'.ω_at n = st.ω_at n ∧
        st'.Φcheck n = st.Φcheck n ∧
        st'.fcheck_at n = st.fcheck_at n ∧
        st'.fcheck_ n = st.fcheck_ n ∧
        st'.iotacheck n = st.iotacheck n := by
  classical
  -- Step 1: Extend `(st.Θtilde_top, st.ωtilde_top)` over `Ω.Theta (N + 1)` to `Θ_hat` over `N + 2`
  have h23_pos : (0 : ℝ) < 2 / 3 * ε := by positivity
  have h23_le : 2 / 3 * ε ≤ 1 := by linarith
  obtain ⟨f_hat, f_hat_, Φ_hat, Θ_hat, ι_hat, ω_hat, hext_hat, ⟨hL_hat⟩, hΘ_hat_fin,
    hΦ_hat_fin, hmap_hat, hemb_hat, hinj_hat, hω_hat_cont, hω_hat_old, hcomm_hat,
    hf_hat_cont, hf_hat_front⟩ := exists_epsExtension_of_layered hg Ω hfin (N + 1)
      h23_pos h23_le (stageEps_pos hε N) (stageEps_le hε N) (stageEps_pos hε (N + 1)) st.lay_top
  -- Step 2: Refine `st.Θtilde_top` to `Θcheck_{N+1}` avoiding `(st.Φcheck N).im`
  have hΘtilde_fin : st.Θtilde_top.balls.Finite :=
    st.lay_top.top_eq ▸ st.lay_top.balls_fin (N + 1) le_rfl
  have hΘtilde_root : st.Θtilde_top.root = (Ω.Theta (N + 1)).root :=
    (congrArg OpenBallTree.root st.lay_top.top_eq).symm.trans (st.lay_top.root_eq (N + 1) le_rfl)
  have hΦN_fin : (st.Φcheck N).branches.Finite := (st.fin_at N le_rfl).2
  let E : Set Plane := (st.Φcheck N).im
  have hE_closed : IsClosed E := by
    have hEq : E = ⋃ b ∈ hΦN_fin.toFinset, b.toSet := by
      ext y; simp [E, SegmentTree.mem_im_iff]
    rw [hEq]
    exact hΦN_fin.toFinset.finite_toSet.isClosed_biUnion fun b _ ↦ b.isClosed_toSet
  have hE_int : interior E = ∅ :=
    SegmentTree.interior_im_eq_empty_of_finite hΦN_fin
  have hGrid_step2 : (epsGrid ((ε / 3) / 2) (st.Θtilde_top.treeInterior \ E)).Finite :=
    epsGrid_finite_diff_segmentTree (half_pos (by positivity : 0 < ε / 3))
      st.Θtilde_top hΘtilde_fin (st.Φcheck N) hΦN_fin
  have hmaps_hat : Set.MapsTo f_hat st.Θtilde_top.root.toSet Θ_hat.root.toSet := by
    intro x hx
    have hx_dom : x ∈ st.Θtilde_top.dom :=
      st.Θtilde_top.mem_dom_of_finite hΘtilde_fin hx
    exact (hemb_hat.im_subset (hmap_hat.maps_dom x hx_dom)).1
  have hf_hat_cl : ContinuousOn f_hat (closure st.Θtilde_top.root.toSet) := by
    rw [hΘtilde_root]; exact hf_hat_cont
  obtain ⟨Θ_new, ω_new, h2_dense, hΘ_new_fin, h2_sub, h2_root, h2_old, h2_cont, h2_avoid,
    h2_disj, h2_2root, h2_ext3⟩ := exists_epsExtendibleRefinement_flat hlf lim st.Θtilde_top Θ_hat
      hΘtilde_fin hΘ_hat_fin st.ωtilde_top st.lay_top.omega_cont f_hat
      (hf_hat_cl.mono subset_closure) hmaps_hat E hE_closed hE_int
      (by positivity : 0 < ε / 3) hGrid_step2
  -- Step 3: Extend `(f_hat, ...)` from `st.Θtilde_top → Θ_hat` to `Θ_new → Θtilde_{N+2}`
  have hrCap_ex : ∀ y : Plane, ∃ r > 0, r ≤ stageEps ε (N + 1) / 16 ∧
      (y ∈ (Ω.Theta (N + 2)).root.toSet →
        (∀ z ∈ Metric.ball y (4 * r), z ∈ (Ω.Theta (N + 2)).root.toSet) ∧
        (∀ (hc : y ∈ (Ω.Theta (N + 2)).root.toSet),
          Ω.f '' Metric.ball y (4 * r) ⊆
            Metric.ball (Ω.f y)
              (stageEps ε (N + 1) / 12 * distToBoundary (Ω.f y)
                ((Ω.Theta (N + 3)).minBall (Ω.f y)
                  ((Ω.Theta (N + 3)).mem_dom_of_finite (hfin (N + 3))
                    (Ω.maps_root_of_finite hfin (N + 2) hc)))))) := by
    intro y
    by_cases hy : y ∈ (Ω.Theta (N + 2)).root.toSet
    · obtain ⟨δ₁, hδ1_pos, hδ1_sub⟩ :=
        Metric.isOpen_iff.mp (Ω.Theta (N + 2)).root.isOpen_toSet y hy
      let C_y := (Ω.Theta (N + 3)).minBall (Ω.f y)
        ((Ω.Theta (N + 3)).mem_dom_of_finite (hfin (N + 3))
          (Ω.maps_root_of_finite hfin (N + 2) hy))
      have hd_pos : 0 < stageEps ε (N + 1) / 12 * distToBoundary (Ω.f y) C_y := by
        have h1 := stageEps_pos hε (N + 1)
        have h2 : 0 < distToBoundary (Ω.f y) C_y :=
          distToBoundary_pos_iff.mpr ((Ω.Theta (N + 3)).minBall_mem_ancestors _).2
        positivity
      have hcont : ContinuousAt Ω.f y :=
        ((Ω.f_cont_at (N + 2)).mono subset_closure).continuousAt
          ((Ω.Theta (N + 2)).root.isOpen_toSet.mem_nhds hy)
      obtain ⟨δ₂, hδ2_pos, hδ2_sub⟩ := Metric.continuousAt_iff.mp hcont _ hd_pos
      let r := min (stageEps ε (N + 1) / 16) (min (δ₁ / 4) (δ₂ / 4))
      refine ⟨r, lt_min (by have := stageEps_pos hε (N + 1); positivity)
          (lt_min (by positivity) (by positivity)),
        min_le_left _ _, fun _ ↦ ⟨fun z hz ↦ ?_, fun _ w ⟨z, hz, hw⟩ ↦ ?_⟩⟩
      · rw [Metric.mem_ball] at hz
        exact hδ1_sub (Metric.mem_ball.mpr
          (by have : r ≤ δ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith))
      · subst hw; rw [Metric.mem_ball] at hz
        exact hδ2_sub (by
          have : r ≤ δ₂ / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith)
    · exact ⟨stageEps ε (N + 1) / 16, by have := stageEps_pos hε (N + 1); positivity,
        le_rfl, fun h ↦ False.elim (hy h)⟩
  let rCap (y : Plane) : ℝ := (hrCap_ex y).choose
  have hrCap_pos : ∀ y, 0 < rCap y := fun y ↦ (hrCap_ex y).choose_spec.1
  have hrCap_le : ∀ y, rCap y ≤ stageEps ε (N + 1) / 16 := fun y ↦ (hrCap_ex y).choose_spec.2.1
  have hΘ_hat_root : Θ_hat.root = (Ω.Theta (N + 2)).root := hext_hat.theta1_root
  have hΘ_hat_root_one : Θ_hat.root.radius = 1 := by
    rw [hΘ_hat_root]; exact Ω.root_radius_one (N + 2)
  obtain ⟨f_new, f_new_, Φ_new, Θtilde_next, ι_new, ωtilde_next, hext_step3, hΘtilde_next_fin,
    hΦ_new_fin, hmap_new, hemb_new, hinj_new, hωtilde_next_cont, hωtilde_next_old, hcomm_new,
    hf_new_cont, hf_new_out, hnew_info, hnew_disj, _, _⟩ :=
    exists_epsExtension_flat_avoid hg st.Θtilde_top Θ_hat Θ_new Φ_hat
      hΘtilde_fin hΘ_hat_fin hΘ_hat_root_one hΘ_new_fin hΦ_hat_fin
      st.ωtilde_top ω_hat ω_new hω_hat_cont h2_cont
      f_hat f_hat_ ι_hat hmap_hat hemb_hat hinj_hat hcomm_hat
      hf_hat_cl h2_root h2_sub h2_old h2_disj h2_2root
      (by positivity : 0 < ε / 3) (by linarith) h2_ext3 rCap hrCap_pos
      ∅ (fun _ ↦ 2) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
  -- Compose `hext_hat` (`(2/3 * ε) / 2 = ε / 3`) and `hext_step3` (`ε / 3`)
  have hext_new : IsEpsExtension (Ω.Theta (N + 1)) (Ω.Theta (N + 2)) (Ω.Phi (N + 1))
      Ω.f (Ω.f_ (N + 1)) (Ω.iota (N + 1)) Θ_new Θtilde_next Φ_new f_new f_new_ ι_new ε := by
    have h13_pos : (0 : ℝ) < ε / 3 := by positivity
    have hsum : (2 / 3 * ε) / 2 + ε / 3 + ((2 / 3 * ε) / 2) * (ε / 3) ≤ ε := by
      have hsq : ε * ε ≤ ε := mul_le_of_le_one_right hε.le hε_le
      linarith
    exact hext_hat.trans (by positivity) (by linarith) h13_pos hsum hΘ_hat_fin hext_step3
  -- Build `LayeredExtendible Ω hfin (N + 2) Θtilde_next ωtilde_next (stageEps ε (N + 1)) (N + 2)`
  have hext3_next : ∀ B ∈ Θtilde_next.balls \ Θ_hat.balls,
      (∀ z ∈ Metric.ball B.center (2 * B.radius),
        ∀ (hz : z ∈ (Ω.Theta (N + 2)).root.toSet)
          (hc : B.center ∈ (Ω.Theta (N + 2)).root.toSet),
          (Ω.Theta (N + 2)).minBall z ((Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hz) =
            (Ω.Theta (N + 2)).minBall B.center
              ((Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hc)) ∧
      (∀ (hc : B.center ∈ (Ω.Theta (N + 2)).root.toSet),
        Ω.f '' Metric.ball B.center (2 * B.radius) ⊆
          Metric.ball (Ω.f B.center)
            (stageEps ε (N + 1) / 3 * distToBoundary (Ω.f B.center)
              ((Ω.Theta (N + 3)).minBall (Ω.f B.center)
                ((Ω.Theta (N + 3)).mem_dom_of_finite (hfin (N + 3))
                  (Ω.maps_root_of_finite hfin (N + 2) hc))))) := by
    intro B hB
    obtain ⟨⟨y, hy_rad, hdist_cy⟩, h3_root_j, _, _, hsplit⟩ := hnew_info B hB
    have h3_root : closure (Metric.ball B.center (3 * B.radius)) ⊆
        (Ω.Theta (N + 2)).root.toSet := hΘ_hat_root ▸ h3_root_j
    have hy_root : y ∈ (Ω.Theta (N + 2)).root.toSet :=
      h3_root (subset_closure (by
        rw [Metric.mem_ball, dist_comm, hdist_cy]; linarith [B.radius_pos]))
    have hmin_3 : ∀ z ∈ Metric.ball B.center (3 * B.radius),
        ∀ (hz : z ∈ (Ω.Theta (N + 2)).root.toSet)
          (hc : B.center ∈ (Ω.Theta (N + 2)).root.toSet),
          (Ω.Theta (N + 2)).minBall z ((Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hz) =
            (Ω.Theta (N + 2)).minBall B.center
              ((Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hc) := by
      intro z hz hz_root hc_root
      have hz_m := (Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hz_root
      have hc_m := (Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hc_root
      have hz_3 : z ∈ closure (Metric.ball B.center (3 * B.radius)) := subset_closure hz
      have hc_3 : B.center ∈ closure (Metric.ball B.center (3 * B.radius)) :=
        subset_closure (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 3) B.radius_pos))
      let B_z := (Ω.Theta (N + 2)).minBall z hz_m
      let B_c := (Ω.Theta (N + 2)).minBall B.center hc_m
      have hBz_sub : B_z.toSet ⊆ B_c.toSet := by
        rcases hsplit B_c (hext_hat.theta1_sub
            ((Ω.Theta (N + 2)).minBall_mem_ancestors hc_m).1) with h | h
        · exact (Ω.Theta (N + 2)).minBall_subset_of_mem_ancestors hz_m
            ⟨((Ω.Theta (N + 2)).minBall_mem_ancestors hc_m).1, h hz_3⟩
        · exact False.elim (Set.disjoint_left.mp h hc_3
            (subset_closure ((Ω.Theta (N + 2)).minBall_mem_ancestors hc_m).2))
      have hBc_sub : B_c.toSet ⊆ B_z.toSet := by
        rcases hsplit B_z (hext_hat.theta1_sub
            ((Ω.Theta (N + 2)).minBall_mem_ancestors hz_m).1) with h | h
        · exact (Ω.Theta (N + 2)).minBall_subset_of_mem_ancestors hc_m
            ⟨((Ω.Theta (N + 2)).minBall_mem_ancestors hz_m).1, h hc_3⟩
        · exact False.elim (Set.disjoint_left.mp h hz_3
            (subset_closure ((Ω.Theta (N + 2)).minBall_mem_ancestors hz_m).2))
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
    let C_y := (Ω.Theta (N + 3)).minBall (Ω.f y)
      ((Ω.Theta (N + 3)).mem_dom_of_finite (hfin (N + 3))
        (Ω.maps_root_of_finite hfin (N + 2) hy_root))
    let C_c := (Ω.Theta (N + 3)).minBall (Ω.f B.center)
      ((Ω.Theta (N + 3)).mem_dom_of_finite (hfin (N + 3))
        (Ω.maps_root_of_finite hfin (N + 2) hc_root))
    have hC_eq : C_c = C_y := by
      have hc_dom1 := (Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hc_root
      have hy_dom1 := (Ω.Theta (N + 2)).mem_dom_of_finite (hfin (N + 2)) hy_root
      dsimp only [C_c, C_y]
      rw [(Ω.embedded (N + 2)).commutes _ ((Ω.tree_map (N + 2)).maps_dom _ hc_dom1),
        (Ω.embedded (N + 2)).commutes _ ((Ω.tree_map (N + 2)).maps_dom _ hy_dom1),
        (Ω.tree_map (N + 2)).commutes_dom B.center hc_dom1,
        (Ω.tree_map (N + 2)).commutes_dom y hy_dom1, hmin_y_c]
    rw [show (Ω.Theta (N + 3)).minBall (Ω.f B.center)
      ((Ω.Theta (N + 3)).mem_dom_of_finite (hfin (N + 3))
        (Ω.maps_root_of_finite hfin (N + 2) hc_root)) = C_c from rfl, hC_eq]
    have hfc_le : dist (Ω.f B.center) (Ω.f y) <
        stageEps ε (N + 1) / 12 * distToBoundary (Ω.f y) C_y :=
      Metric.mem_ball.mp (hcap ⟨B.center, hc_4y, rfl⟩)
    have hdb_y_pos : 0 < distToBoundary (Ω.f y) C_y :=
      distToBoundary_pos_iff.mpr ((Ω.Theta (N + 3)).minBall_mem_ancestors _).2
    have hdb_le : distToBoundary (Ω.f y) C_y ≤
        distToBoundary (Ω.f B.center) C_y + dist (Ω.f B.center) (Ω.f y) := by
      have h1 : -dist (Ω.f B.center) (Ω.f y) ≤
          distToBoundary (Ω.f B.center) C_y - distToBoundary (Ω.f y) C_y :=
        (abs_le.mp (abs_distToBoundary_sub_le (Ω.f B.center) (Ω.f y) C_y)).1
      linarith
    rintro w ⟨z, hz, rfl⟩
    have hfz_le : dist (Ω.f z) (Ω.f y) <
        stageEps ε (N + 1) / 12 * distToBoundary (Ω.f y) C_y :=
      Metric.mem_ball.mp (hcap ⟨z, h2_sub_4y hz, rfl⟩)
    rw [Metric.mem_ball]
    have htri := dist_triangle (Ω.f z) (Ω.f y) (Ω.f B.center)
    rw [dist_comm (Ω.f y) (Ω.f B.center)] at htri
    have h_le_one : stageEps ε (N + 1) ≤ 1 := stageEps_le_one hε hε_le (N + 1)
    have hbound1 : dist (Ω.f z) (Ω.f B.center) <
        stageEps ε (N + 1) / 6 * distToBoundary (Ω.f y) C_y := by linarith
    have hbound2 : (11 / 12 : ℝ) * distToBoundary (Ω.f y) C_y <
        distToBoundary (Ω.f B.center) C_y := by
      have h2 : dist (Ω.f B.center) (Ω.f y) < 1 / 12 * distToBoundary (Ω.f y) C_y :=
        hfc_le.trans_le (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right h_le_one (by norm_num)) hdb_y_pos.le)
      linarith
    have hbound3 : stageEps ε (N + 1) / 6 * distToBoundary (Ω.f y) C_y <
        stageEps ε (N + 1) / 3 * distToBoundary (Ω.f B.center) C_y := by
      have : distToBoundary (Ω.f y) C_y < 2 * distToBoundary (Ω.f B.center) C_y := by linarith
      have := stageEps_pos hε (N + 1)
      nlinarith
    exact hbound1.trans hbound3
  have hlay_next : LayeredExtendible Ω hfin (N + 2) Θtilde_next ωtilde_next
      (stageEps ε (N + 1)) (N + 2) := by
    have hL_hat_ω : LayeredExtendible Ω hfin (N + 2) Θ_hat ωtilde_next (stageEps ε (N + 1))
        (N + 1) :=
      { Ξ := hL_hat.Ξ
        start_eq := hL_hat.start_eq
        top_eq := hL_hat.top_eq
        root_eq := hL_hat.root_eq
        balls_mono := hL_hat.balls_mono
        balls_fin := hL_hat.balls_fin
        omega_eq := fun B hB ↦ by
          rw [hωtilde_next_old B (hext_hat.theta1_sub hB), hL_hat.omega_eq B hB]
        omega_cont := fun B₁ h1 B₂ h2 hsub ↦ by
          rw [hωtilde_next_old B₁ h1, hωtilde_next_old B₂ h2]
          exact hL_hat.omega_cont B₁ h1 B₂ h2 hsub
        ext2 := hL_hat.ext2
        layer_disj := hL_hat.layer_disj
        layer_in_root := hL_hat.layer_in_root
        layer_split := hL_hat.layer_split
        layer_rad := hL_hat.layer_rad
        layer_ext3 := hL_hat.layer_ext3 }
    refine hL_hat_ω.extend_layer (hext_step3.theta1_root.trans hΘ_hat_root)
      hext_step3.theta1_sub hΘtilde_next_fin hωtilde_next_cont
      (fun _ ↦ ?_) hnew_disj (fun B hB ↦ hΘ_hat_root ▸ (hnew_info B hB).2.1)
      (fun B hB ↦ (hnew_info B hB).2.2.2.2)
      (fun B hB ↦ (hnew_info B hB).1.choose_spec.1.trans (hrCap_le _)) hext3_next
    have hemb_n1 : IsEmbedded (Ω.Phi (N + 1)) Θ_hat (Ω.iota (N + 1)) :=
      hL_hat.ext2 (Nat.zero_lt_succ (N + 1))
    have hdisj_n1 : ∀ B' ∈ Θtilde_next.balls \ Θ_hat.balls,
        Disjoint B'.toSet (Ω.Phi (N + 1)).im := fun B' hB' ↦
      (hnew_info B' hB').2.2.2.1.mono_right (Set.biUnion_subset_biUnion_left hext_hat.phi1_sub)
    change IsEmbedded (Ω.Phi (N + 1)) Θtilde_next (Ω.iota (N + 1))
    refine ⟨fun y hy ↦ Θtilde_next.mem_dom_of_finite hΘtilde_next_fin
        (hext_step3.theta1_root.symm ▸ (hemb_n1.im_subset hy).1),
      fun y hy ↦ ?_, fun b hb B hB hss ↦ ?_⟩
    · have hy_dom := hemb_n1.im_subset hy
      have hmem_iota : y ∈ (Ω.iota (N + 1) ((Ω.Phi (N + 1)).branchAt y)).toSet := by
        rw [← hemb_n1.commutes y hy]; exact (Θ_hat.minBall_mem_ancestors hy_dom).2
      have hι_mem : Ω.iota (N + 1) ((Ω.Phi (N + 1)).branchAt y) ∈ Θtilde_next.balls :=
        hext_step3.theta1_sub (hemb_n1.iota_mem_balls ((Ω.Phi (N + 1)).branchAt_mem hy))
      refine Θtilde_next.minBall_eq_of_subset_and_mem _ ⟨hι_mem, hmem_iota⟩ ?_
      intro D ⟨hD, hyD⟩
      by_cases hDj : D ∈ Θ_hat.balls
      · rw [← hemb_n1.commutes y hy]
        exact Θ_hat.minBall_subset_of_mem_ancestors hy_dom ⟨hDj, hyD⟩
      · exact False.elim (Set.disjoint_left.mp (hdisj_n1 D ⟨hD, hDj⟩) hyD hy)
    · by_cases hBj : B ∈ Θ_hat.balls
      · exact hemb_n1.lift_superset b hb B hBj hss
      · obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints b
        exact False.elim (Set.disjoint_left.mp (hdisj_n1 B ⟨hB, hBj⟩)
          (hss.1 (hemb_n1.diff_endpoints_subset_iota hb ⟨hy1, hy2⟩))
          (SegmentTree.mem_im_iff.mpr ⟨b, hb, hy1⟩))
  -- Check `dense_at (N + 1)`, `emb_lt N`, `comm_lt N`, `ext_lt N`, `front_at (N + 1)`
  have hdense_next : IsStrongEpsDense R (Ω.Theta (N + 1)) Θ_new ω_new ε := by
    refine ⟨hΘ_new_fin, fun hfin_new x hx₀ hx₁ w hw ↦ ?_, fun B hB ↦ ?_⟩
    · obtain ⟨B, hB, hωB, hsubB⟩ := h2_dense.2.1 hfin_new x (hΘtilde_root ▸ hx₀) hx₁ w hw
      exact ⟨B, hB, hωB, hsubB.trans (Metric.ball_subset_ball (by linarith))⟩
    · by_cases hBt : B ∈ st.Θtilde_top.balls
      · have hB_sdiff : B ∈ st.Θtilde_top.balls \ (st.lay_top.Ξ 0).balls :=
          ⟨hBt, by rw [st.lay_top.start_eq]; exact hB.2⟩
        obtain ⟨k, _, hk2, hk3⟩ := st.lay_top.exists_layer_of_mem_sdiff (Nat.zero_le _) hB_sdiff
        have hrad := st.lay_top.layer_rad k hk2 B hk3
        have hst_le : stageEps ε N ≤ ε := by
          have h1 := stageEps_le hε N
          have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have : (2 / 3 * ε) / (8 * (((N + 1 : ℕ) : ℝ) + 1)) ≤ ε := by
            rw [Nat.cast_succ, div_le_iff₀ (by positivity)]; nlinarith
          exact h1.trans this
        rw [OpenBall.diam_def]
        linarith
      · exact (h2_dense.2.2 B ⟨hB.1, hBt⟩).trans (by linarith)
  have hemb_N : IsEmbedded (st.Φcheck N) Θ_new (st.iotacheck N) := by
    refine ⟨fun y hy ↦ Θ_new.mem_dom_of_finite hΘ_new_fin
        (h2_root.symm ▸ (st.emb_top.im_subset hy).1),
      fun y hy ↦ ?_, fun b hb B hB hss ↦ ?_⟩
    · have hy_dom := st.emb_top.im_subset hy
      have hmem_iota : y ∈ (st.iotacheck N ((st.Φcheck N).branchAt y)).toSet := by
        rw [← st.emb_top.commutes y hy]; exact (st.Θtilde_top.minBall_mem_ancestors hy_dom).2
      have hι_mem : st.iotacheck N ((st.Φcheck N).branchAt y) ∈ Θ_new.balls :=
        h2_sub (st.emb_top.iota_mem_balls ((st.Φcheck N).branchAt_mem hy))
      refine Θ_new.minBall_eq_of_subset_and_mem _ ⟨hι_mem, hmem_iota⟩ ?_
      intro D ⟨hD, hyD⟩
      by_cases hDt : D ∈ st.Θtilde_top.balls
      · rw [← st.emb_top.commutes y hy]
        exact st.Θtilde_top.minBall_subset_of_mem_ancestors hy_dom ⟨hDt, hyD⟩
      · exact False.elim (Set.disjoint_left.mp (h2_avoid D ⟨hD, hDt⟩)
          (Metric.ball_subset_ball (by linarith [D.radius_pos]) hyD) hy)
    · by_cases hBt : B ∈ st.Θtilde_top.balls
      · exact st.emb_top.lift_superset b hb B hBt hss
      · obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints b
        exact False.elim (Set.disjoint_left.mp (h2_avoid B ⟨hB, hBt⟩)
          (Metric.ball_subset_ball (by linarith [B.radius_pos])
            (hss.1 (st.emb_top.diff_endpoints_subset_iota hb ⟨hy1, hy2⟩)))
          (SegmentTree.mem_im_iff.mpr ⟨b, hb, hy1⟩))
  have hcomm_N : ∀ B ∈ (st.Θcheck N).balls,
      g (st.ω_at N B) = ω_new (st.iotacheck N (st.fcheck_ N B)) := fun B hB ↦ by
    rw [st.comm_top B hB,
      ← h2_old _ (st.emb_top.iota_mem_balls ((st.map_at N le_rfl).bijOn.mapsTo hB))]
  have hext_N : IsEpsExtension (Ω.Theta N) (Ω.Theta (N + 1)) (Ω.Phi N) Ω.f (Ω.f_ N)
      (Ω.iota N) (st.Θcheck N) Θ_new (st.Φcheck N) (st.fcheck_at N) (st.fcheck_ N)
      (st.iotacheck N) ε :=
    ⟨st.ext_top.theta0_sub, st.ext_top.theta0_root, st.ext_top.theta1_sub.trans h2_sub,
      h2_root.trans st.ext_top.theta1_root, st.ext_top.phi1_sub, st.ext_top.phi1_root,
      st.ext_top.iota_eq, st.ext_top.etm1, st.ext_top.etm2, st.ext_top.etm3⟩
  have hfront_new : ∀ x ∈ frontier (Ω.Theta (N + 1)).root.toSet, f_new x = Ω.f x := by
    intro x hx
    have hx_cl : x ∈ closure st.Θtilde_top.root.toSet := by
      rw [hΘtilde_root]; exact frontier_subset_closure hx
    have hx_not : x ∉ ⋃ B ∈ Θ_new.balls \ st.Θtilde_top.balls,
        Metric.ball B.center (2 * B.radius) := by
      intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨B, hB, hxB⟩ := hmem
      have hx_in : x ∈ (Ω.Theta (N + 1)).root.toSet := hΘtilde_root ▸ h2_2root B hB hxB
      exact ((Ω.Theta (N + 1)).root.isOpen_toSet.interior_eq ▸ hx.2) hx_in
    rw [hf_new_out x ⟨hx_cl, hx_not⟩, hf_hat_front x hx]
  refine ⟨⟨fun k ↦ if k ≤ N then st.Θcheck k else Θ_new,
    fun k ↦ if k ≤ N then st.ω_at k else ω_new,
    fun k ↦ if k ≤ N then st.Φcheck k else Φ_new,
    fun k ↦ if k ≤ N then st.fcheck_at k else f_new,
    fun k ↦ if k ≤ N then st.fcheck_ k else f_new_,
    fun k ↦ if k ≤ N then st.iotacheck k else ι_new,
    Θtilde_next, ωtilde_next, hlay_next,
    fun n hn ↦ by
      split_ifs with h
      · exact st.dense_at n h
      · obtain rfl : n = N + 1 := by omega
        exact hdense_next,
    fun n hn ↦ by
      split_ifs with h
      · exact st.fin_at n h
      · obtain rfl : n = N + 1 := by omega
        exact ⟨hΘ_new_fin, hΦ_new_fin⟩,
    fun n hn ↦ by
      split_ifs with h
      · exact st.sub_at n h
      · obtain rfl : n = N + 1 := by omega
        have hsub_tilde : (Ω.Theta (N + 1)).balls ⊆ st.Θtilde_top.balls := by
          simpa only [st.lay_top.start_eq, st.lay_top.top_eq] using
            st.lay_top.balls_mono_le (Nat.zero_le _) le_rfl
        exact ⟨hsub_tilde.trans h2_sub,
          h2_root.trans hΘtilde_root,
          fun B hB ↦ by
            rw [h2_old B (hsub_tilde hB), st.lay_top.omega_eq B hB],
          h2_cont⟩,
    fun n hn ↦ by
      split_ifs with h
      · exact st.phi_ext n h
      · obtain rfl : n = N + 1 := by omega
        exact ⟨hext_new.phi1_sub, hext_new.phi1_root, hext_new.iota_eq⟩,
    fun n hn ↦ by
      split_ifs with h
      · exact st.map_at n h
      · obtain rfl : n = N + 1 := by omega
        exact hmap_new,
    fun n hn ↦ by
      split_ifs with h
      · exact st.inj_at n h
      · obtain rfl : n = N + 1 := by omega
        exact hinj_new,
    fun n hn ↦ by
      split_ifs with h
      · exact st.cont_at n h
      · obtain rfl : n = N + 1 := by omega
        rw [← hΘtilde_root]; exact hf_new_cont,
    fun n hn ↦ by
      split_ifs with h
      · exact st.front_at n h
      · obtain rfl : n = N + 1 := by omega
        exact hfront_new,
    fun n hn ↦ by
      by_cases hn_lt : n < N
      · simp only [ite_eq_left hn_lt.le, ite_eq_left (by omega : n + 1 ≤ N)]
        exact st.emb_lt n hn_lt
      · have hn_eq : n = N := by omega
        subst n
        simp only [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self N)]
        exact hemb_N,
    fun n hn ↦ by
      by_cases hn_lt : n < N
      · simp only [ite_eq_left hn_lt.le, ite_eq_left (by omega : n + 1 ≤ N)]
        exact st.comm_lt n hn_lt
      · have hn_eq : n = N := by omega
        subst n
        simp only [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self N)]
        exact hcomm_N,
    fun n hn ↦ by
      by_cases hn_lt : n < N
      · simp only [ite_eq_left hn_lt.le, ite_eq_left (by omega : n + 1 ≤ N)]
        exact st.ext_lt n hn_lt
      · have hn_eq : n = N := by omega
        subst n
        simp only [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self N)]
        exact hext_N,
    by simp only [ite_eq_right (Nat.not_succ_le_self N)]
       exact hemb_new,
    fun B hB ↦ by
      simp only [ite_eq_right (Nat.not_succ_le_self N)] at hB ⊢
      exact hcomm_new B hB,
    by
      simp only [ite_eq_right (Nat.not_succ_le_self N)]
      exact hext_new⟩,
    fun n hn ↦ by simp [ite_eq_left hn]⟩

/-- Inductive step `N → N + 1` of `PartialStepState` (`Lemma \ref{partial}`). -/
private noncomputable def partialStepSucc {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) {N : ℕ}
    (st : PartialStepState Ω hfin ε N) :
    PartialStepState Ω hfin ε (N + 1) :=
  (exists_partialStepSucc hg hlf lim Ω hfin hε hε_le st).choose

private lemma partialStepSucc_le {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R) (lim : (ℕ → W) → W)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) {N : ℕ}
    (st : PartialStepState Ω hfin ε N) {n : ℕ} (hn : n ≤ N) :
    (partialStepSucc hg hlf lim Ω hfin hε hε_le st).Θcheck n = st.Θcheck n ∧
    (partialStepSucc hg hlf lim Ω hfin hε hε_le st).ω_at n = st.ω_at n ∧
    (partialStepSucc hg hlf lim Ω hfin hε hε_le st).Φcheck n = st.Φcheck n ∧
    (partialStepSucc hg hlf lim Ω hfin hε hε_le st).fcheck_at n = st.fcheck_at n ∧
    (partialStepSucc hg hlf lim Ω hfin hε hε_le st).fcheck_ n = st.fcheck_ n ∧
    (partialStepSucc hg hlf lim Ω hfin hε hε_le st).iotacheck n = st.iotacheck n :=
  (exists_partialStepSucc hg hlf lim Ω hfin hε hε_le st).choose_spec n hn

/-- **`Lemma \ref{partial}` (`DTLR2.tex:930–993`)**: given a finite dynamic sequence `Ω`, `ε > 0`,
and stage bound `N : ℕ`, constructs finite partial sequences `(Θcheck n, Φcheck n, ωcheck n,
fcheck_at n, fcheck_ n, iotacheck n)` for `n ≤ N` that are `(ε / 2)`-dense in `Ω`, match `Ω.omega`
on `Ω.Theta n`, yield `ε`-extensions for `n < N`, and carry a top `LayeredExtendible` stage
`Θtilde_top` over `(Ω.Theta (N + 1), Ω.omega)` with layer parameter `ε_lay ≤ ε / 2`. -/
theorem exists_partial_epsDense {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (Θcheck : ℕ → OpenBallTree) (ωcheck : ℕ → OpenBall → W)
      (Φcheck : ℕ → SegmentTree) (fcheck_at : ℕ → Plane → Plane)
      (fcheck_ : ℕ → OpenBall → AxisSegment) (iotacheck : ℕ → AxisSegment → OpenBall)
      (Θtilde_top : OpenBallTree) (ωtilde_top : OpenBall → W),
      (∀ n ≤ N, (Ω.Theta n).balls ⊆ (Θcheck n).balls ∧
        (Θcheck n).root = (Ω.Theta n).root ∧
        (Θcheck n).balls.Finite ∧ (Φcheck n).branches.Finite ∧
        (∀ B ∈ (Ω.Theta n).balls, ωcheck n B = Ω.omega B) ∧
        IsBallTreeCont R (Θcheck n) (ωcheck n) ∧
        IsStrongEpsDense R (Ω.Theta n) (Θcheck n) (ωcheck n) (ε / 2) ∧
        IsTreeMap (fcheck_at n) (Θcheck n) (Φcheck n) (fcheck_ n) ∧
        Set.InjOn (iotacheck n) (Φcheck n).branches ∧
        ContinuousOn (fcheck_at n) (closure (Ω.Theta n).root.toSet)) ∧
      (∀ n < N, IsEmbedded (Φcheck n) (Θcheck (n + 1)) (iotacheck n) ∧
        (∀ B ∈ (Θcheck n).balls, g (ωcheck n B) = ωcheck (n + 1) (iotacheck n (fcheck_ n B))) ∧
        IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
          (Θcheck n) (Θcheck (n + 1)) (Φcheck n) (fcheck_at n) (fcheck_ n)
          (iotacheck n) ε) ∧
      ∃ ε_lay > 0, ε_lay ≤ ε / 2 ∧
        Nonempty (LayeredExtendible Ω hfin (N + 1) Θtilde_top ωtilde_top ε_lay (N + 1)) := by
  classical
  let ε' : ℝ := min (ε / 2) 1
  have hε' : 0 < ε' := lt_min (half_pos hε) one_pos
  have hε'_le : ε' ≤ 1 := min_le_right _ _
  let lim : (ℕ → W) → W := fun w ↦ w 0
  let st : PartialStepState Ω hfin ε' N :=
    Nat.rec (partialStepBase hg hlf lim Ω hfin hε' hε'_le)
      (fun _ s ↦ partialStepSucc hg hlf lim Ω hfin hε' hε'_le s) N
  have hlay_le : stageEps ε' N ≤ ε / 2 := by
    have h1 := stageEps_le hε' N
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : (2 / 3 * ε') / (8 * (((N + 1 : ℕ) : ℝ) + 1)) ≤ ε' := by
      rw [Nat.cast_succ, div_le_iff₀ (by positivity)]
      nlinarith [hε']
    exact (h1.trans h2).trans (min_le_left _ _)
  refine ⟨st.Θcheck, st.ω_at, st.Φcheck, st.fcheck_at, st.fcheck_, st.iotacheck,
    st.Θtilde_top, st.ωtilde_top, fun n hn ↦ ?_, fun n hn ↦ ?_,
    stageEps ε' N, stageEps_pos hε' N, hlay_le, ⟨st.lay_top⟩⟩
  · have hsub := st.sub_at n hn
    have hfin_n := st.fin_at n hn
    exact ⟨hsub.1, hsub.2.1, hfin_n.1, hfin_n.2, hsub.2.2.1, hsub.2.2.2,
      (st.dense_at n hn).mono_eps (min_le_left _ _),
      st.map_at n hn, st.inj_at n hn, st.cont_at n hn⟩
  · have hε'_le_ε : ε' ≤ ε := (min_le_left (ε / 2) 1).trans (by linarith)
    exact ⟨st.emb_lt n hn, st.comm_lt n hn, (st.ext_lt n hn).mono_eps hε'_le_ε⟩

/-- **`Corollary \ref{cor}` (`DTLR2.tex:997–1016`)**:
given a finite dynamic sequence `Ω` and `0 < ε`, there exists a finite dynamic sequence `Ω'`
which is `IsStrongEpsDense` over `Ω` (`ε`) and an `ε`-extension of `Ω` at every index `n`,
preserving `Ω.omega` on old balls. -/
theorem exists_epsDense_dynamicSequence {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (hlf : DTLFormula.IsLocallyFinite R)
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω' : DynamicSequence W R g,
      Ω'.IsFinite ∧
      (∀ n, IsStrongEpsDense R (Ω.Theta n) (Ω'.Theta n) Ω'.omega ε) ∧
      (∀ n, ∀ B ∈ (Ω.Theta n).balls, Ω'.omega B = Ω.omega B) ∧
      (∀ n, IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
        (Ω'.Theta n) (Ω'.Theta (n + 1)) (Ω'.Phi n) Ω'.f (Ω'.f_ n) (Ω'.iota n) ε) := by
  classical
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ 1 := min_le_right _ _
  let lim : (ℕ → W) → W := fun w ↦ w 0
  let st : ∀ N : ℕ, PartialStepState Ω hfin ε' N :=
    Nat.rec (partialStepBase hg hlf lim Ω hfin hε' hε'_le)
      (fun _ s ↦ partialStepSucc hg hlf lim Ω hfin hε' hε'_le s)
  have hstab_Theta : ∀ {n M}, n ≤ M → (st M).Θcheck n = (st n).Θcheck n := by
    intro n M hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      exact ((partialStepSucc_le hg hlf lim Ω hfin hε' hε'_le (st m) hm).1).trans ih
  have hstab_omega : ∀ {n M}, n ≤ M → (st M).ω_at n = (st n).ω_at n := by
    intro n M hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      exact ((partialStepSucc_le hg hlf lim Ω hfin hε' hε'_le (st m) hm).2.1).trans ih
  have hstab_Phi : ∀ {n M}, n ≤ M → (st M).Φcheck n = (st n).Φcheck n := by
    intro n M hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      exact ((partialStepSucc_le hg hlf lim Ω hfin hε' hε'_le (st m) hm).2.2.1).trans ih
  have hstab_f : ∀ {n M}, n ≤ M → (st M).fcheck_at n = (st n).fcheck_at n := by
    intro n M hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      exact ((partialStepSucc_le hg hlf lim Ω hfin hε' hε'_le (st m) hm).2.2.2.1).trans ih
  have hstab_f_ : ∀ {n M}, n ≤ M → (st M).fcheck_ n = (st n).fcheck_ n := by
    intro n M hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      exact ((partialStepSucc_le hg hlf lim Ω hfin hε' hε'_le (st m) hm).2.2.2.2.1).trans ih
  have hstab_iota : ∀ {n M}, n ≤ M → (st M).iotacheck n = (st n).iotacheck n := by
    intro n M hle
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      exact ((partialStepSucc_le hg hlf lim Ω hfin hε' hε'_le (st m) hm).2.2.2.2.2).trans ih
  let Θ' (n : ℕ) : OpenBallTree := (st n).Θcheck n
  let Φ' (n : ℕ) : SegmentTree := (st n).Φcheck n
  let f'_ (n : ℕ) : OpenBall → AxisSegment := (st n).fcheck_ n
  let ι' (n : ℕ) : AxisSegment → OpenBall := (st n).iotacheck n
  let ω' (B : OpenBall) : W :=
    if h : ∃ n, B ∈ (Θ' n).balls then (st h.choose).ω_at h.choose B else Ω.omega B
  have hω'_eq : ∀ n B, B ∈ (Θ' n).balls → ω' B = (st n).ω_at n B := by
    intro n B hB
    have hex : ∃ k, B ∈ (Θ' k).balls := ⟨n, hB⟩
    dsimp only [ω']; rw [dite_eq_left hex]
    have hk_eq : hex.choose = n := by
      by_contra hne
      have h1 : B.center ∈ closure (Ω.Theta hex.choose).root.toSet :=
        subset_closure (((st hex.choose).sub_at hex.choose le_rfl).2.1 ▸
          (Θ' hex.choose).subset_root B hex.choose_spec B.center_mem_toSet)
      have h2 : B.center ∈ closure (Ω.Theta n).root.toSet :=
        subset_closure (((st n).sub_at n le_rfl).2.1 ▸
          (Θ' n).subset_root B hB B.center_mem_toSet)
      exact Set.disjoint_left.mp (Ω.root_disjoint _ _ hne) h1 h2
    rw [hk_eq]
  let f' (x : Plane) : Plane :=
    if h : ∃ n, x ∈ closure (Ω.Theta n).root.toSet then (st h.choose).fcheck_at h.choose x
    else Ω.f x
  have hf'_eq : ∀ n, ∀ x ∈ closure (Ω.Theta n).root.toSet, f' x = (st n).fcheck_at n x := by
    intro n x hx
    have hex : ∃ k, x ∈ closure (Ω.Theta k).root.toSet := ⟨n, hx⟩
    dsimp only [f']; rw [dite_eq_left hex]
    have hk_eq : hex.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (Ω.root_disjoint _ _ hne) hex.choose_spec hx
    rw [hk_eq]
  have hf'_cont : ContinuousOn f' (⋃ n, closure (Θ' n).root.toSet) := by
    have hEq : (⋃ n, closure (Θ' n).root.toSet) = ⋃ n, closure (Ω.Theta n).root.toSet := by
      congr 1; ext n; rw [((st n).sub_at n le_rfl).2.1]
    rw [hEq]
    refine continuousOn_of_locallyFinite_disjoint _ (fun _ ↦ isClosed_closure)
      Ω.root_disjoint (locallyFinite_root_closures Ω) f' fun n ↦ ?_
    exact ((st n).cont_at n le_rfl).congr (fun x hx ↦ hf'_eq n x hx)
  have htree_map' : ∀ n, IsTreeMap f' (Θ' n) (Φ' n) (f'_ n) := by
    intro n
    have hm := (st n).map_at n le_rfl
    have heq : Set.EqOn f' ((st n).fcheck_at n) (Θ' n).root.toSet := fun x hx ↦
      hf'_eq n x (subset_closure (((st n).sub_at n le_rfl).2.1 ▸ hx))
    refine ⟨(hm.cont.congr heq), hm.bijOn, hm.order_iso, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [heq hx.1]; exact hm.maps_dom x hx
    · rw [heq hx.1]; exact hm.commutes_dom x hx
  have hemb' : ∀ n, IsEmbedded (Φ' n) (Θ' (n + 1)) (ι' n) := by
    intro n
    have he := (st (n + 1)).emb_lt n (Nat.lt_succ_self n)
    rwa [hstab_Phi (Nat.le_succ n), hstab_iota (Nat.le_succ n)] at he
  have hcomm' : ∀ n, ∀ B ∈ (Θ' n).balls, g (ω' B) = ω' (ι' n (f'_ n B)) := by
    intro n B hB
    have hc := (st (n + 1)).comm_lt n (Nat.lt_succ_self n) B
      (by rwa [hstab_Theta (Nat.le_succ n)])
    rw [hstab_omega (Nat.le_succ n), hstab_iota (Nat.le_succ n), hstab_f_ (Nat.le_succ n)] at hc
    rw [hω'_eq n B hB, hc, hω'_eq (n + 1)]
    exact (hemb' n).iota_mem_balls ((htree_map' n).bijOn.mapsTo hB)
  have hext' : ∀ n, IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n)
      (Ω.iota n) (Θ' n) (Θ' (n + 1)) (Φ' n) f' (f'_ n) (ι' n) ε' := by
    intro n
    have he := (st (n + 1)).ext_lt n (Nat.lt_succ_self n)
    rw [hstab_Theta (Nat.le_succ n), hstab_Phi (Nat.le_succ n), hstab_f (Nat.le_succ n),
      hstab_f_ (Nat.le_succ n), hstab_iota (Nat.le_succ n)] at he
    refine ⟨he.theta0_sub, he.theta0_root, he.theta1_sub, he.theta1_root, he.phi1_sub,
      he.phi1_root, he.iota_eq, he.etm1, fun x hx ↦ ?_, fun hfin1 x hx hfx ↦ ?_⟩
    · rw [hf'_eq n x (subset_closure hx)]; exact he.etm2 x hx
    · rw [hf'_eq n x (subset_closure hx)]; exact he.etm3 hfin1 x hx hfx
  let Ω' : DynamicSequence W R g :=
    { Theta := Θ'
      Phi := Φ'
      omega := ω'
      f := f'
      f_ := f'_
      iota := ι'
      root_radius_one := fun n ↦ by
        rw [((st n).sub_at n le_rfl).2.1]; exact Ω.root_radius_one n
      root_disjoint := fun m n hmn ↦ by
        rw [((st m).sub_at m le_rfl).2.1, ((st n).sub_at n le_rfl).2.1]
        exact Ω.root_disjoint m n hmn
      f_cont := hf'_cont
      tree_map := htree_map'
      embedded := hemb'
      injOn_iota := fun n ↦ (st n).inj_at n le_rfl
      omega_cont := fun n B₁ h1 B₂ h2 hsub ↦ by
        rw [hω'_eq n B₁ h1, hω'_eq n B₂ h2]
        exact ((st n).sub_at n le_rfl).2.2.2 B₁ h1 B₂ h2 hsub
      comm_omega := hcomm' }
  refine ⟨Ω', fun n ↦ ((st n).fin_at n le_rfl).1, fun n ↦ ?_, fun n B hB ↦ ?_,
    fun n ↦ (hext' n).mono_eps (min_le_left ε 1)⟩
  · have hd := (st n).dense_at n le_rfl
    refine IsStrongEpsDense.mono_eps (min_le_left ε 1)
      ⟨hd.1, fun hfin_n x hx₀ hx₁ w hw ↦ ?_, hd.2.2⟩
    have hEq_min : Ω'.omega ((Θ' n).minBallOfFinite hfin_n x hx₁) =
        (st n).ω_at n ((Θ' n).minBallOfFinite hfin_n x hx₁) :=
      hω'_eq n _ (by rw [OpenBallTree.minBallOfFinite_eq_minBall]; exact
        ((Θ' n).minBall_mem_ancestors _).1)
    rw [hEq_min] at hw
    obtain ⟨B, hB, hωB, hsubB⟩ := hd.2.1 hfin_n x hx₀ hx₁ w hw
    exact ⟨B, hB, (hω'_eq n B hB).trans hωB, hsubB⟩
  · change ω' B = Ω.omega B
    rw [hω'_eq n B (((st n).sub_at n le_rfl).1 hB)]
    exact ((st n).sub_at n le_rfl).2.2.1 B hB

end PartialSequence

end Papers.arxiv_2611_12499
