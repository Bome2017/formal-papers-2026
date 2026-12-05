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

public import Papers.arxiv_2611_12499.DynamicExtensions

/-!
# Layered Tree Extensions and Ball-Collapsing Maps

Multi-layer generalization of `exists_epsExtension` (`Lemma \ref{next}` of `arXiv:2611.12499`,
`DTLR2.tex` Section 6) needed for the inductive construction in `Lemma \ref{partial}`:

- **Ball-collapsing maps**: `collapseOnBall` and `collapseOnList`, continuously retracting a
  closed subset `K ⊆ B` to `B.center` while acting as the identity outside `B`.
- **Layered extendibility**: `LayeredExtendible`, capturing finite towers of `3`-disjoint
  extension layers over `(Ω.Theta n, Ω.omega)`.
- **Iterated extension**: `exists_epsExtension_of_layered`, extending a `K`-layer tree over
  `Ω.Theta n` to a `K`-layer tree over `Ω.Theta (n + 1)` with explicit `IsEpsExtension` control.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section BallCollapse

/-- Continuously collapses a closed subset `K ⊆ B.toSet` to `B.center` while fixing `B.toSetᶜ`
and mapping `B.toSet` into `B.toSet`. If `K = ∅`, returns `x`. -/
noncomputable def collapseOnBall (B : OpenBall) (K : Set Plane) (x : Plane) : Plane :=
  let _ := Classical.propDecidable
  if K.Nonempty then
    let dK := Metric.infDist x K
    let dC := Metric.infDist x B.toSetᶜ
    B.center + (dK / (dK + dC)) • (x - B.center)
  else x

lemma collapseOnBall_of_empty (B : OpenBall) {K : Set Plane} (hK : ¬ K.Nonempty) (x : Plane) :
    collapseOnBall B K x = x := by
  classical
  dsimp only [collapseOnBall]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hK h)]

lemma continuous_collapseOnBall (B : OpenBall) {K : Set Plane} (hKc : IsClosed K)
    (hKsub : K ⊆ B.toSet) : Continuous (collapseOnBall B K) := by
  classical
  by_cases hK : K.Nonempty
  · have hC_ne : (B.toSetᶜ).Nonempty := by
      refine ⟨B.center + B.radius • mkPlane 1 0, fun hmem ↦ ?_⟩
      rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos B.radius_pos] at hmem
      exact lt_irrefl _ hmem
    have hC_cl : IsClosed B.toSetᶜ := B.isOpen_toSet.isClosed_compl
    have hdenom_pos : ∀ x : Plane, 0 < Metric.infDist x K + Metric.infDist x B.toSetᶜ := by
      intro x
      by_cases hxK : x ∈ K
      · have hpos : 0 < Metric.infDist x B.toSetᶜ :=
          (hC_cl.notMem_iff_infDist_pos hC_ne).mp (fun h ↦ h (hKsub hxK))
        linarith [Metric.infDist_nonneg (x := x) (s := K)]
      · have hpos : 0 < Metric.infDist x K :=
          (hKc.notMem_iff_infDist_pos hK).mp hxK
        linarith [Metric.infDist_nonneg (x := x) (s := B.toSetᶜ)]
    have hfun : collapseOnBall B K = fun x ↦
        B.center +
          (Metric.infDist x K / (Metric.infDist x K + Metric.infDist x B.toSetᶜ)) •
            (x - B.center) := by
      funext x; dsimp only [collapseOnBall]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hK)]
    have hsub_cont : Continuous (fun x : Plane ↦ x - B.center) :=
      continuous_id.sub continuous_const
    rw [hfun]
    refine continuous_const.add ((Metric.continuous_infDist_pt K |>.div
      ((Metric.continuous_infDist_pt K).add (Metric.continuous_infDist_pt B.toSetᶜ))
      (fun x ↦ ne_of_gt (hdenom_pos x))).smul hsub_cont)
  · have hfun : collapseOnBall B K = id := by
      funext x; exact collapseOnBall_of_empty B hK x
    rw [hfun]; exact continuous_id

lemma collapseOnBall_eq_center_of_mem (B : OpenBall) {K : Set Plane} {x : Plane}
    (hx : x ∈ K) : collapseOnBall B K x = B.center := by
  classical
  have hK : K.Nonempty := ⟨x, hx⟩
  dsimp only [collapseOnBall]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hK)]
  rw [Metric.infDist_zero_of_mem hx, zero_div, zero_smul, add_zero]

lemma collapseOnBall_eq_self_of_not_mem (B : OpenBall) {K : Set Plane} (hKc : IsClosed K)
    (hKsub : K ⊆ B.toSet) {x : Plane} (hx : x ∉ B.toSet) :
    collapseOnBall B K x = x := by
  classical
  by_cases hK : K.Nonempty
  · dsimp only [collapseOnBall]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hK)]
    have hxC : x ∈ B.toSetᶜ := hx
    have hK_pos : 0 < Metric.infDist x K :=
      (hKc.notMem_iff_infDist_pos hK).mp (fun hxK ↦ hx (hKsub hxK))
    rw [Metric.infDist_zero_of_mem hxC, add_zero, div_self (ne_of_gt hK_pos), one_smul,
      add_sub_cancel]
  · exact collapseOnBall_of_empty B hK x

lemma collapseOnBall_mem_ball (B : OpenBall) {K : Set Plane} {x : Plane}
    (hx : x ∈ B.toSet) : collapseOnBall B K x ∈ B.toSet := by
  classical
  by_cases hK : K.Nonempty
  · dsimp only [collapseOnBall]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hK)]
    have hC_ne : (B.toSetᶜ).Nonempty := by
      refine ⟨B.center + B.radius • mkPlane 1 0, fun hmem ↦ ?_⟩
      rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos B.radius_pos] at hmem
      exact lt_irrefl _ hmem
    have hC_pos : 0 < Metric.infDist x B.toSetᶜ :=
      (B.isOpen_toSet.isClosed_compl.notMem_iff_infDist_pos hC_ne).mp (fun h ↦ h hx)
    have hK_nn : 0 ≤ Metric.infDist x K := Metric.infDist_nonneg
    have hdenom_pos : 0 < Metric.infDist x K + Metric.infDist x B.toSetᶜ := by linarith
    have ht_nn : 0 ≤ Metric.infDist x K / (Metric.infDist x K + Metric.infDist x B.toSetᶜ) :=
      div_nonneg hK_nn hdenom_pos.le
    have ht_lt : Metric.infDist x K / (Metric.infDist x K + Metric.infDist x B.toSetᶜ) < 1 :=
      (div_lt_one hdenom_pos).mpr (by linarith)
    rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht_nn, ← dist_eq_norm]
    have hx_lt : dist x B.center < B.radius := OpenBall.mem_toSet.mp hx
    nlinarith [dist_nonneg (x := x) (y := B.center)]
  · rw [collapseOnBall_of_empty B hK x]; exact hx

/-- Fold `collapseOnBall` over a finite list of `(B, K)` pairs. -/
noncomputable def collapseOnList : List (OpenBall × Set Plane) → Plane → Plane
  | [], x => x
  | (B, K) :: L, x => collapseOnBall B K (collapseOnList L x)

lemma continuous_collapseOnList (L : List (OpenBall × Set Plane))
    (hL : ∀ p ∈ L, IsClosed p.2 ∧ p.2 ⊆ p.1.toSet) :
    Continuous (collapseOnList L) := by
  induction L with
  | nil => exact continuous_id
  | cons p L ih =>
    have hp := hL p (by simp)
    exact (continuous_collapseOnBall p.1 hp.1 hp.2).comp
      (ih fun q hq ↦ hL q (by simp [hq]))

lemma collapseOnList_eq_self_of_not_mem (L : List (OpenBall × Set Plane))
    (hL : ∀ p ∈ L, IsClosed p.2 ∧ p.2 ⊆ p.1.toSet) {x : Plane}
    (hx : ∀ p ∈ L, x ∉ p.1.toSet) :
    collapseOnList L x = x := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p (by simp)
    have hrec : collapseOnList L x = x :=
      ih (fun q hq ↦ hL q (by simp [hq])) (fun q hq ↦ hx q (by simp [hq]))
    dsimp only [collapseOnList]
    rw [hrec]
    exact collapseOnBall_eq_self_of_not_mem p.1 hp.1 hp.2 (hx p (by simp))

lemma collapseOnList_mem_ball (L : List (OpenBall × Set Plane))
    (hL : ∀ p ∈ L, IsClosed p.2 ∧ p.2 ⊆ p.1.toSet)
    (hdisj : L.Pairwise (fun p q ↦ Disjoint p.1.toSet q.1.toSet))
    {B : OpenBall} {K : Set Plane} (hBK : (B, K) ∈ L) {x : Plane} (hx : x ∈ B.toSet) :
    collapseOnList L x ∈ B.toSet := by
  induction L with
  | nil => simp at hBK
  | cons p L ih =>
    rw [List.mem_cons] at hBK
    have hp := hL p (by simp)
    have hL' : ∀ q ∈ L, IsClosed q.2 ∧ q.2 ⊆ q.1.toSet := fun q hq ↦ hL q (by simp [hq])
    have hdisj' := (List.pairwise_cons.mp hdisj).2
    rcases hBK with rfl | hBK_L
    · have hrec : collapseOnList L x = x := by
        refine collapseOnList_eq_self_of_not_mem L hL' fun q hq hxq ↦ ?_
        exact Set.disjoint_left.mp ((List.pairwise_cons.mp hdisj).1 q hq) hx hxq
      dsimp only [collapseOnList]; rw [hrec]
      exact collapseOnBall_mem_ball B hx
    · have hsub_mem : collapseOnList L x ∈ B.toSet := ih hL' hdisj' hBK_L
      have hdisj_pB : Disjoint p.1.toSet B.toSet :=
        (List.pairwise_cons.mp hdisj).1 (B, K) hBK_L
      dsimp only [collapseOnList]
      rw [collapseOnBall_eq_self_of_not_mem p.1 hp.1 hp.2
        (fun hmp ↦ Set.disjoint_left.mp hdisj_pB hmp hsub_mem)]
      exact hsub_mem

lemma collapseOnList_eq_center_of_mem (L : List (OpenBall × Set Plane))
    (hL : ∀ p ∈ L, IsClosed p.2 ∧ p.2 ⊆ p.1.toSet)
    (hdisj : L.Pairwise (fun p q ↦ Disjoint p.1.toSet q.1.toSet))
    {B : OpenBall} {K : Set Plane} (hBK : (B, K) ∈ L) {x : Plane} (hx : x ∈ K) :
    collapseOnList L x = B.center := by
  induction L with
  | nil => simp at hBK
  | cons p L ih =>
    have hp := hL p (by simp)
    have hL' : ∀ q ∈ L, IsClosed q.2 ∧ q.2 ⊆ q.1.toSet := fun q hq ↦ hL q (by simp [hq])
    have hdisj' := (List.pairwise_cons.mp hdisj).2
    have hxB : x ∈ B.toSet := (hL (B, K) hBK).2 hx
    rcases List.mem_cons.mp hBK with rfl | hBK_L
    · have hrec : collapseOnList L x = x := by
        refine collapseOnList_eq_self_of_not_mem L hL' fun q hq hxq ↦ ?_
        exact Set.disjoint_left.mp ((List.pairwise_cons.mp hdisj).1 q hq) hxB hxq
      dsimp only [collapseOnList]; rw [hrec]
      exact collapseOnBall_eq_center_of_mem B hx
    · have hrec : collapseOnList L x = B.center := ih hL' hdisj' hBK_L
      have hdisj_pB : Disjoint p.1.toSet B.toSet :=
        (List.pairwise_cons.mp hdisj).1 (B, K) hBK_L
      dsimp only [collapseOnList]; rw [hrec]
      exact collapseOnBall_eq_self_of_not_mem p.1 hp.1 hp.2
        (fun hmp ↦ Set.disjoint_left.mp hdisj_pB hmp B.center_mem_toSet)

end BallCollapse

section LayeredExtensions

/-- A `K`-layer tower `Ξ 0 ⊆ Ξ 1 ⊆ ... ⊆ Ξ K = Θ_top` over `(Ω.Theta n, Ω.omega)` in which each
layer `j → j + 1` has `3 * B` pairwise disjoint, nested-or-disjoint with `Ξ j`, radius
`≤ ε_layer / 16`, and satisfies `(ext3)` for `Ω.f` with parameter `ε_layer`. -/
structure LayeredExtendible {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    (Θ_top : OpenBallTree) (ω_top : OpenBall → W) (ε_layer : ℝ) (K : ℕ) where
  /-- Sequence of intermediate ball trees `Ξ 0 = Ω.Theta n ⊆ ... ⊆ Ξ K = Θ_top`. -/
  Ξ : ℕ → OpenBallTree
  start_eq : Ξ 0 = Ω.Theta n
  top_eq : Ξ K = Θ_top
  root_eq : ∀ j ≤ K, (Ξ j).root = (Ω.Theta n).root
  balls_mono : ∀ j < K, (Ξ j).balls ⊆ (Ξ (j + 1)).balls
  balls_fin : ∀ j ≤ K, (Ξ j).balls.Finite
  omega_eq : ∀ B ∈ (Ω.Theta n).balls, ω_top B = Ω.omega B
  omega_cont : IsBallTreeCont R Θ_top ω_top
  ext2 : 0 < n → IsEmbedded (Ω.Phi (n - 1)) Θ_top (Ω.iota (n - 1))
  layer_disj : ∀ j < K, ∀ B₁ ∈ (Ξ (j + 1)).balls \ (Ξ j).balls,
    ∀ B₂ ∈ (Ξ (j + 1)).balls \ (Ξ j).balls,
      (Metric.ball B₁.center (3 * B₁.radius) ∩
        Metric.ball B₂.center (3 * B₂.radius)).Nonempty → B₁ = B₂
  layer_in_root : ∀ j < K, ∀ B ∈ (Ξ (j + 1)).balls \ (Ξ j).balls,
    closure (Metric.ball B.center (3 * B.radius)) ⊆ (Ω.Theta n).root.toSet
  layer_split : ∀ j < K, ∀ B ∈ (Ξ (j + 1)).balls \ (Ξ j).balls,
    ∀ B_old ∈ (Ξ j).balls,
      closure (Metric.ball B.center (3 * B.radius)) ⊆ B_old.toSet ∨
        Disjoint (closure (Metric.ball B.center (3 * B.radius))) (closure B_old.toSet)
  layer_rad : ∀ j < K, ∀ B ∈ (Ξ (j + 1)).balls \ (Ξ j).balls, B.radius ≤ ε_layer / 16
  layer_ext3 : ∀ j < K, ∀ B ∈ (Ξ (j + 1)).balls \ (Ξ j).balls,
    (∀ z ∈ Metric.ball B.center (2 * B.radius),
      ∀ (hz : z ∈ (Ω.Theta n).root.toSet) (hc : B.center ∈ (Ω.Theta n).root.toSet),
        (Ω.Theta n).minBall z ((Ω.Theta n).mem_dom_of_finite (hfin n) hz) =
          (Ω.Theta n).minBall B.center ((Ω.Theta n).mem_dom_of_finite (hfin n) hc)) ∧
    (∀ (hc : B.center ∈ (Ω.Theta n).root.toSet),
      Ω.f '' Metric.ball B.center (2 * B.radius) ⊆
        Metric.ball (Ω.f B.center)
          (ε_layer / 3 * distToBoundary (Ω.f B.center)
            ((Ω.Theta (n + 1)).minBall (Ω.f B.center)
              ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
                (Ω.maps_root_of_finite hfin n hc)))))

lemma LayeredExtendible.balls_mono_le {W : Type*} {R : W → W → Prop} {g : W → W}
    {Ω : DynamicSequence W R g} {hfin : Ω.IsFinite} {n : ℕ}
    {Θ_top : OpenBallTree} {ω_top : OpenBall → W} {ε_layer : ℝ} {K : ℕ}
    (h : LayeredExtendible Ω hfin n Θ_top ω_top ε_layer K) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ K) : (h.Ξ a).balls ⊆ (h.Ξ b).balls := by
  induction hab with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact (ih (by omega)).trans (h.balls_mono m (by omega))

lemma LayeredExtendible.omega_cont_at {W : Type*} {R : W → W → Prop} {g : W → W}
    {Ω : DynamicSequence W R g} {hfin : Ω.IsFinite} {n : ℕ}
    {Θ_top : OpenBallTree} {ω_top : OpenBall → W} {ε_layer : ℝ} {K : ℕ}
    (h : LayeredExtendible Ω hfin n Θ_top ω_top ε_layer K) (j : ℕ) (hj : j ≤ K) :
    IsBallTreeCont R (h.Ξ j) ω_top := fun B₁ h1 B₂ h2 hsub ↦
  h.omega_cont B₁ (h.top_eq ▸ h.balls_mono_le hj le_rfl h1)
    B₂ (h.top_eq ▸ h.balls_mono_le hj le_rfl h2) hsub

lemma LayeredExtendible.exists_layer_of_mem_sdiff {W : Type*} {R : W → W → Prop} {g : W → W}
    {Ω : DynamicSequence W R g} {hfin : Ω.IsFinite} {n : ℕ}
    {Θ_top : OpenBallTree} {ω_top : OpenBall → W} {ε_layer : ℝ} {K : ℕ}
    (h : LayeredExtendible Ω hfin n Θ_top ω_top ε_layer K) {j : ℕ} (hj : j ≤ K)
    {B : OpenBall} (hB : B ∈ Θ_top.balls \ (h.Ξ j).balls) :
    ∃ k, j ≤ k ∧ k < K ∧ B ∈ (h.Ξ (k + 1)).balls \ (h.Ξ k).balls := by
  have hBK : B ∈ (h.Ξ K).balls := h.top_eq.symm ▸ hB.1
  have hnot : B ∉ (h.Ξ j).balls := hB.2
  clear hB
  induction K with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; exact False.elim (hnot hBK)
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm; exact False.elim (hnot hBK)
    · have hj_le : j ≤ m := by omega
      by_cases hBm : B ∈ (h.Ξ m).balls
      · -- Wait: `ih` assumed `h` for `m`; let's instead induct on `m - j`!
        exact by
          clear ih
          have hgoal : ∀ d, ∀ (k₀ : ℕ), k₀ + d ≤ m + 1 →
              B ∈ (h.Ξ (k₀ + d)).balls → B ∉ (h.Ξ k₀).balls →
              ∃ k, k₀ ≤ k ∧ k < k₀ + d ∧ B ∈ (h.Ξ (k + 1)).balls \ (h.Ξ k).balls := by
            intro d
            induction d with
            | zero => intro k₀ _ h1 h2; exact False.elim (h2 h1)
            | succ d ihd =>
              intro k₀ hle h1 h2
              by_cases hk : B ∈ (h.Ξ (k₀ + d)).balls
              · obtain ⟨k, hk1, hk2, hk3⟩ := ihd k₀ (by omega) hk h2
                exact ⟨k, hk1, by omega, hk3⟩
              · exact ⟨k₀ + d, by omega, by omega,
                  by simpa [Nat.add_assoc] using h1, hk⟩
          obtain ⟨k, hk1, hk2, hk3⟩ := hgoal (m + 1 - j) j (by omega)
            (by simpa [Nat.add_sub_of_le (by omega : j ≤ m + 1)] using hBK) hnot
          exact ⟨k, hk1, by omega, hk3⟩
      · exact ⟨m, hj_le, Nat.lt_succ_self m, hBK, hBm⟩

/-- The trivial `0`-layer extension tower over `(Ω.Theta n, Ω.omega)`. -/
def LayeredExtendible.base {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ) (ε_layer : ℝ) :
    LayeredExtendible Ω hfin n (Ω.Theta n) Ω.omega ε_layer 0 where
  Ξ := fun _ ↦ Ω.Theta n
  start_eq := rfl
  top_eq := rfl
  root_eq _ _ := rfl
  balls_mono _ h := False.elim (Nat.not_lt_zero _ h)
  balls_fin _ _ := hfin n
  omega_eq _ _ := rfl
  omega_cont := Ω.omega_cont n
  ext2 hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact Ω.embedded m
  layer_disj _ h := False.elim (Nat.not_lt_zero _ h)
  layer_in_root _ h := False.elim (Nat.not_lt_zero _ h)
  layer_split _ h := False.elim (Nat.not_lt_zero _ h)
  layer_rad _ h := False.elim (Nat.not_lt_zero _ h)
  layer_ext3 _ h := False.elim (Nat.not_lt_zero _ h)

/-- Append one `3`-disjoint extension layer `(Θ_top', ω_top')` on top of a `K`-layer tower. -/
def LayeredExtendible.extend_layer {W : Type*} {R : W → W → Prop} {g : W → W}
    {Ω : DynamicSequence W R g} {hfin : Ω.IsFinite} {n : ℕ}
    {Θ_top Θ_top' : OpenBallTree} {ω_top' : OpenBall → W} {ε_layer : ℝ} {K : ℕ}
    (h : LayeredExtendible Ω hfin n Θ_top ω_top' ε_layer K)
    (hroot' : Θ_top'.root = (Ω.Theta n).root)
    (hsub' : Θ_top.balls ⊆ Θ_top'.balls) (hfin' : Θ_top'.balls.Finite)
    (hω_cont' : IsBallTreeCont R Θ_top' ω_top')
    (hext2' : 0 < n → IsEmbedded (Ω.Phi (n - 1)) Θ_top' (Ω.iota (n - 1)))
    (hdisj' : ∀ B₁ ∈ Θ_top'.balls \ Θ_top.balls, ∀ B₂ ∈ Θ_top'.balls \ Θ_top.balls,
      (Metric.ball B₁.center (3 * B₁.radius) ∩
        Metric.ball B₂.center (3 * B₂.radius)).Nonempty → B₁ = B₂)
    (hin_root' : ∀ B ∈ Θ_top'.balls \ Θ_top.balls,
      closure (Metric.ball B.center (3 * B.radius)) ⊆ (Ω.Theta n).root.toSet)
    (hsplit' : ∀ B ∈ Θ_top'.balls \ Θ_top.balls, ∀ B_old ∈ Θ_top.balls,
      closure (Metric.ball B.center (3 * B.radius)) ⊆ B_old.toSet ∨
        Disjoint (closure (Metric.ball B.center (3 * B.radius))) (closure B_old.toSet))
    (hrad' : ∀ B ∈ Θ_top'.balls \ Θ_top.balls, B.radius ≤ ε_layer / 16)
    (hext3' : ∀ B ∈ Θ_top'.balls \ Θ_top.balls,
      (∀ z ∈ Metric.ball B.center (2 * B.radius),
        ∀ (hz : z ∈ (Ω.Theta n).root.toSet) (hc : B.center ∈ (Ω.Theta n).root.toSet),
          (Ω.Theta n).minBall z ((Ω.Theta n).mem_dom_of_finite (hfin n) hz) =
            (Ω.Theta n).minBall B.center ((Ω.Theta n).mem_dom_of_finite (hfin n) hc)) ∧
      (∀ (hc : B.center ∈ (Ω.Theta n).root.toSet),
        Ω.f '' Metric.ball B.center (2 * B.radius) ⊆
          Metric.ball (Ω.f B.center)
            (ε_layer / 3 * distToBoundary (Ω.f B.center)
              ((Ω.Theta (n + 1)).minBall (Ω.f B.center)
                ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
                  (Ω.maps_root_of_finite hfin n hc)))))) :
    LayeredExtendible Ω hfin n Θ_top' ω_top' ε_layer (K + 1) where
  Ξ := fun j ↦ if j ≤ K then h.Ξ j else Θ_top'
  start_eq := by simp [h.start_eq]
  top_eq := by simp
  root_eq j hj := by
    split_ifs with hjk
    · exact h.root_eq j hjk
    · exact hroot'
  balls_mono j hj := by
    split_ifs with hj1 hj2
    · exact h.balls_mono j (by omega)
    · have hjK : j = K := by omega
      subst hjK; rw [h.top_eq]; exact hsub'
    · omega
    · omega
  balls_fin j hj := by
    split_ifs with hjk
    · exact h.balls_fin j hjk
    · exact hfin'
  omega_eq := h.omega_eq
  omega_cont := hω_cont'
  ext2 := hext2'
  layer_disj j hj := by
    split_ifs with h1 h2
    · exact h.layer_disj j (by omega)
    · omega
    · obtain rfl : j = K := by omega
      rw [h.top_eq]; exact hdisj'
    · omega
  layer_in_root j hj := by
    split_ifs with h1 h2
    · exact h.layer_in_root j (by omega)
    · omega
    · obtain rfl : j = K := by omega
      rw [h.top_eq]; exact hin_root'
    · omega
  layer_split j hj := by
    split_ifs with h1 h2
    · exact h.layer_split j (by omega)
    · omega
    · obtain rfl : j = K := by omega
      rw [h.top_eq]; exact hsplit'
    · omega
  layer_rad j hj := by
    split_ifs with h1 h2
    · exact h.layer_rad j (by omega)
    · omega
    · obtain rfl : j = K := by omega
      rw [h.top_eq]; exact hrad'
    · omega
  layer_ext3 j hj := by
    split_ifs with h1 h2
    · exact h.layer_ext3 j (by omega)
    · omega
    · obtain rfl : j = K := by omega
      rw [h.top_eq]; exact hext3'
    · omega

/-- Helper: given a ball `B₁` and finitely many balls `B` whose `closure (2 * B)` are disjoint from
`closure B₁`, there exists `1 < s ≤ 2` so `closedBall B₁.center (s * B₁.radius)` avoids all
`closure (2 * B)`. -/
private lemma exists_radScale_avoiding (B₁ : OpenBall) (rem : List OpenBall)
    (hrem : ∀ B ∈ rem, Disjoint (closure (Metric.ball B.center (2 * B.radius)))
      (closure B₁.toSet)) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∀ B ∈ rem,
      Disjoint (Metric.closedBall B₁.center (s * B₁.radius))
        (closure (Metric.ball B.center (2 * B.radius))) := by
  induction rem with
  | nil => exact ⟨2, by norm_num, le_rfl, fun _ h ↦ False.elim (by simp at h)⟩
  | cons B rem ih =>
    obtain ⟨s₁, hs1_gt, hs1_le, hdisj₁⟩ :=
      ih (fun B' hB' ↦ hrem B' (by simp [hB']))
    have hdisjB := hrem B (by simp)
    have hcomp_B : IsCompact (closure (Metric.ball B.center (2 * B.radius))) :=
      (isCompact_closedBall B.center (2 * B.radius)).of_isClosed_subset isClosed_closure
        (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
    have hne_B : (closure (Metric.ball B.center (2 * B.radius))).Nonempty :=
      ⟨B.center, subset_closure (Metric.mem_ball_self (mul_pos zero_lt_two B.radius_pos))⟩
    obtain ⟨z, hz_mem, hz_min⟩ :=
      hcomp_B.exists_isMinOn hne_B (continuous_id.dist continuous_const).continuousOn
    have hz_gt : B₁.radius < dist z B₁.center := by
      by_contra hle; push Not at hle
      exact Set.disjoint_left.mp hdisjB hz_mem
        ((B₁.closure_toSet ▸ Metric.mem_closedBall).mpr hle)
    let s₂ := 1 + (dist z B₁.center - B₁.radius) / (2 * B₁.radius)
    have hs2_gt : 1 < s₂ := by
      dsimp only [s₂]
      linarith [div_pos (sub_pos.mpr hz_gt) (mul_pos zero_lt_two B₁.radius_pos)]
    let s := min s₁ s₂
    refine ⟨s, lt_min hs1_gt hs2_gt, (min_le_left _ _).trans hs1_le, fun B' hB' ↦ ?_⟩
    rw [List.mem_cons] at hB'
    rcases hB' with rfl | hB'_rem
    · rw [Set.disjoint_left]
      intro w hw1 hw2
      rw [Metric.mem_closedBall] at hw1
      have hzw : dist z B₁.center ≤ dist w B₁.center := hz_min hw2
      have hs_le : s ≤ s₂ := min_le_right _ _
      have hlt : s₂ * B₁.radius < dist z B₁.center := by
        dsimp only [s₂]; field_simp [B₁.radius_pos.ne']; linarith
      have : s * B₁.radius ≤ s₂ * B₁.radius :=
        mul_le_mul_of_nonneg_right hs_le B₁.radius_pos.le
      linarith
    · exact (hdisj₁ B' hB'_rem).mono_left
        (Metric.closedBall_subset_closedBall
          (mul_le_mul_of_nonneg_right (min_le_left _ _) B₁.radius_pos.le))

/-- Inductive prefix extension for `exists_epsExtension_of_layered`: extends `Ω.Theta n` up to
layer `j ≤ K` of a `K`-layer tower `hL` over `Ω.Theta n`. -/
private theorem exists_epsExtension_layered_aux {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    {Θ_top : OpenBallTree} {ω_top : OpenBall → W} {ε_in ε_step ε_next : ℝ} {K : ℕ}
    (hL : LayeredExtendible Ω hfin n Θ_top ω_top ε_in K)
    (hε_in_pos : 0 < ε_in) (hε_in_le : ε_in ≤ ε_step)
    (hε_step_pos : 0 < ε_step) (hε_step_bound : (2 * (K : ℝ) + 1) * ε_step ≤ 1 / 2)
    (hε_next : 0 < ε_next) :
    ∀ j ≤ K, ∃ (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment)
      (Φ'₁ : SegmentTree) (Θ'₁ : OpenBallTree) (ι'₁ : AxisSegment → OpenBall)
      (ω'₁ : OpenBall → W),
      IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
        (hL.Ξ j) Θ'₁ Φ'₁ f' f'_ ι'₁ ((2 * (j : ℝ) + 1) * ε_step) ∧
      Nonempty (LayeredExtendible Ω hfin (n + 1) Θ'₁ ω'₁ ε_next j) ∧
      Θ'₁.balls.Finite ∧
      Φ'₁.branches.Finite ∧
      IsTreeMap f' (hL.Ξ j) Φ'₁ f'_ ∧
      IsEmbedded Φ'₁ Θ'₁ ι'₁ ∧
      Set.InjOn ι'₁ Φ'₁.branches ∧
      IsBallTreeCont R Θ'₁ ω'₁ ∧
      (∀ B ∈ (Ω.Theta (n + 1)).balls, ω'₁ B = Ω.omega B) ∧
      (∀ B ∈ (hL.Ξ j).balls, g (ω_top B) = ω'₁ (ι'₁ (f'_ B))) ∧
      ContinuousOn f' (closure (Ω.Theta n).root.toSet) ∧
      (∀ x ∈ frontier (Ω.Theta n).root.toSet, f' x = Ω.f x) ∧
      (∀ B_rem ∈ Θ_top.balls \ (hL.Ξ j).balls,
        (∃ p : Plane, ∀ z ∈ closure (Metric.ball B_rem.center (2 * B_rem.radius)), f' z = p) ∨
        ((∀ z ∈ Metric.ball B_rem.center (2 * B_rem.radius), f' z = Ω.f z) ∧
          (∀ (hc : B_rem.center ∈ (Ω.Theta n).root.toSet),
            ∃ hdom : Ω.f B_rem.center ∈ Θ'₁.dom,
              Θ'₁.minBall (Ω.f B_rem.center) hdom =
                (Ω.Theta (n + 1)).minBall (Ω.f B_rem.center)
                  ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
                    (Ω.maps_root_of_finite hfin n hc))))) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    have h0_eq : hL.Ξ 0 = Ω.Theta n := hL.start_eq
    have hext0 : IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n)
        (Ω.iota n) (hL.Ξ 0) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
        ((2 * ((0 : ℕ) : ℝ) + 1) * ε_step) := by
      have hpos0 : (0 : ℝ) < (2 * ((0 : ℕ) : ℝ) + 1) * ε_step := by simpa using hε_step_pos
      refine ⟨h0_eq ▸ Set.Subset.rfl, hL.root_eq 0 (Nat.zero_le K), Set.Subset.rfl, rfl,
        Set.Subset.rfl, rfl, fun _ _ ↦ rfl, fun B _ ↦ rfl, fun x _ ↦ ?_,
        fun hfin1 x hx hfx ↦ ?_⟩
      · simpa using hpos0
      · rw [dist_self]
        exact mul_pos hpos0 (distToBoundary_pos_iff.mpr
          ((Ω.Theta (n + 1)).minBall_mem_ancestors _).2)
    refine ⟨Ω.f, Ω.f_ n, Ω.Phi n, Ω.Theta (n + 1), Ω.iota n, Ω.omega, hext0,
      ⟨LayeredExtendible.base Ω hfin (n + 1) ε_next⟩, hfin (n + 1),
      Ω.Phi_branches_finite hfin n, ?_, Ω.embedded n, Ω.injOn_iota n, Ω.omega_cont (n + 1),
      fun _ _ ↦ rfl, fun B hB ↦ ?_, Ω.f_cont_at n, fun _ _ ↦ rfl, fun B_rem _ ↦ ?_⟩
    · rw [h0_eq]; exact Ω.tree_map n
    · rw [h0_eq] at hB
      rw [hL.omega_eq B hB, Ω.comm_omega n B hB]
    · right
      refine ⟨fun _ _ ↦ rfl, fun hc ↦ ?_⟩
      exact ⟨(Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
        (Ω.maps_root_of_finite hfin n hc), rfl⟩
  | succ j ih =>
    intro hj
    have hj_le : j ≤ K := Nat.le_of_succ_le hj
    obtain ⟨f_j, f_j_, Φ_j, Θ_j, ι_j, ω_j, hext_j, ⟨hL_j⟩, hΘ_j_fin, hΦ_j_fin, hmap_j,
        hemb_j, hinj_j, hω_j_cont, hω_j_old, hcomm_j, hf_j_cont, hf_j_front, hrem_j⟩ :=
      ih hj_le
    have hΘj_root : Θ_j.root = (Ω.Theta (n + 1)).root := hL_j.top_eq ▸ hL_j.root_eq j le_rfl
    have hΘj_root_one : Θ_j.root.radius = 1 := by
      rw [hΘj_root]; exact Ω.root_radius_one (n + 1)
    have hΞj_fin : (hL.Ξ j).balls.Finite := hL.balls_fin j hj_le
    have hΞj1_fin : (hL.Ξ (j + 1)).balls.Finite := hL.balls_fin (j + 1) hj
    have htop_fin : Θ_top.balls.Finite := hL.top_eq ▸ hL.balls_fin K le_rfl
    let remFin : Finset OpenBall := htop_fin.toFinset \ hΞj1_fin.toFinset
    have hremFin_iff : ∀ B, B ∈ remFin ↔ B ∈ Θ_top.balls \ (hL.Ξ (j + 1)).balls := fun B ↦ by
      simp [remFin, htop_fin.mem_toFinset, hΞj1_fin.mem_toFinset]
    let avoidPts : Finset Plane := remFin.image (fun B ↦ Ω.f B.center)
    let newFin : Finset OpenBall := hΞj1_fin.toFinset \ hΞj_fin.toFinset
    have hnewFin_iff : ∀ B, B ∈ newFin ↔ B ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls := fun B ↦ by
      simp [newFin, hΞj1_fin.mem_toFinset, hΞj_fin.mem_toFinset]
    have hradScale_ex : ∀ B₁ : OpenBall, ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧
        (B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls →
          ∀ B_rem ∈ Θ_top.balls \ (hL.Ξ (j + 1)).balls,
            ¬ closure (Metric.ball B_rem.center (3 * B_rem.radius)) ⊆ B₁.toSet →
            Disjoint (Metric.closedBall B₁.center (s * B₁.radius))
              (closure (Metric.ball B_rem.center (2 * B_rem.radius)))) := by
      intro B₁
      by_cases hB1 : B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls
      · let remOut := remFin.toList.filter
          (fun B ↦ ¬ closure (Metric.ball B.center (3 * B.radius)) ⊆ B₁.toSet)
        have hremOut_disj : ∀ B ∈ remOut,
            Disjoint (closure (Metric.ball B.center (2 * B.radius))) (closure B₁.toSet) := by
          intro B hB
          rw [List.mem_filter, Finset.mem_toList, hremFin_iff, decide_eq_true_eq] at hB
          obtain ⟨k, hk1, hk2, hk3⟩ := hL.exists_layer_of_mem_sdiff hj hB.1
          have hB1_k : B₁ ∈ (hL.Ξ k).balls := hL.balls_mono_le hk1 hk2.le hB1.1
          rcases hL.layer_split k hk2 B hk3 B₁ hB1_k with hsub | hdisj
          · exact False.elim (hB.2 hsub)
          · exact hdisj.mono_left (closure_mono (Metric.ball_subset_ball
              (by linarith [B.radius_pos])))
        obtain ⟨s, hs1, hs2, hsdisj⟩ := exists_radScale_avoiding B₁ remOut hremOut_disj
        refine ⟨s, hs1, hs2, fun _ B_rem hB_rem hnot ↦ ?_⟩
        refine hsdisj B_rem ?_
        rw [List.mem_filter, Finset.mem_toList, hremFin_iff, decide_eq_true_eq]
        exact ⟨hB_rem, hnot⟩
      · exact ⟨2, by norm_num, le_rfl, fun h ↦ False.elim (hB1 h)⟩
    let radScale (B₁ : OpenBall) : ℝ := (hradScale_ex B₁).choose
    have hradScale_bnds : ∀ B₁, 1 < radScale B₁ ∧ radScale B₁ ≤ 2 := fun B₁ ↦
      ⟨(hradScale_ex B₁).choose_spec.1, (hradScale_ex B₁).choose_spec.2.1⟩
    have hradScale_disj : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
        ∀ B_rem ∈ Θ_top.balls \ (hL.Ξ (j + 1)).balls,
          ¬ closure (Metric.ball B_rem.center (3 * B_rem.radius)) ⊆ B₁.toSet →
          Disjoint (Metric.closedBall B₁.center (radScale B₁ * B₁.radius))
            (closure (Metric.ball B_rem.center (2 * B_rem.radius))) := fun B₁ hB1 ↦
      (hradScale_ex B₁).choose_spec.2.2 hB1
    -- Radius cap `rCap` for the target tree `Θ_j` with `ε_next`
    have hrCap_ex : ∀ y : Plane, ∃ r : ℝ, 0 < r ∧ r ≤ ε_next / 16 ∧
        (y ∈ (Ω.Theta (n + 1)).root.toSet →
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
        have hd_pos : 0 < min ε_next 1 / 12 * distToBoundary (Ω.f y) C_y := by
          have h1 : 0 < min ε_next 1 := lt_min hε_next zero_lt_one
          have h2 : 0 < distToBoundary (Ω.f y) C_y :=
            distToBoundary_pos_iff.mpr ((Ω.Theta (n + 2)).minBall_mem_ancestors _).2
          positivity
        have hcont : ContinuousAt Ω.f y :=
          ((Ω.f_cont_at (n + 1)).continuousWithinAt (subset_closure hy)).continuousAt
            (mem_nhds_iff.mpr ⟨(Ω.Theta (n + 1)).root.toSet, subset_closure,
              (Ω.Theta (n + 1)).root.isOpen_toSet, hy⟩)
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
    have hε_step_le_one : ε_step ≤ 1 := by
      have h1 : ε_step ≤ (2 * (K : ℝ) + 1) * ε_step :=
        le_mul_of_one_le_left hε_step_pos.le (by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith)
      linarith
    have hext1_layer : ∀ B ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
        ∀ B' ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
          (Metric.ball B.center (2 * B.radius) ∩
            Metric.ball B'.center (2 * B'.radius)).Nonempty → B = B' := by
      intro B hB B' hB' ⟨z, hz1, hz2⟩
      exact hL.layer_disj j hj B hB B' hB'
        ⟨z, Metric.ball_subset_ball (by linarith [B.radius_pos]) hz1,
          Metric.ball_subset_ball (by linarith [B'.radius_pos]) hz2⟩
    have h2root_layer : ∀ B ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
        Metric.ball B.center (2 * B.radius) ⊆ (hL.Ξ j).root.toSet := by
      intro B hB z hz
      rw [hL.root_eq j hj_le]
      exact hL.layer_in_root j hj B hB
        (subset_closure (Metric.ball_subset_ball (by linarith [B.radius_pos]) hz))
    have hext3_layer : ∀ B ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
        (∀ z ∈ Metric.ball B.center (2 * B.radius),
          ∀ (hz : z ∈ (hL.Ξ j).root.toSet) (hc : B.center ∈ (hL.Ξ j).root.toSet),
            (hL.Ξ j).minBall z ((hL.Ξ j).mem_dom_of_finite hΞj_fin hz) =
              (hL.Ξ j).minBall B.center ((hL.Ξ j).mem_dom_of_finite hΞj_fin hc)) ∧
        (∀ (hc : B.center ∈ (hL.Ξ j).root.toSet),
          f_j '' Metric.ball B.center (2 * B.radius) ⊆
            Metric.ball (f_j B.center)
              (ε_step / 3 * distToBoundary (f_j B.center)
                (Θ_j.minBall (f_j B.center)
                  (Θ_j.mem_dom_of_finite hΘ_j_fin
                    (hemb_j.im_subset
                      (hmap_j.maps_dom _ ((hL.Ξ j).mem_dom_of_finite hΞj_fin hc))).1)))) := by
      intro B hB
      have hB_sdiff : B ∈ Θ_top.balls \ (hL.Ξ j).balls :=
        ⟨hL.top_eq ▸ hL.balls_mono_le hj le_rfl hB.1, hB.2⟩
      refine ⟨fun z hz hz_r hc_r ↦ ?_, fun hc_r ↦ ?_⟩
      · have hz_m := (hL.Ξ j).mem_dom_of_finite hΞj_fin hz_r
        have hc_m := (hL.Ξ j).mem_dom_of_finite hΞj_fin hc_r
        let B_z := (hL.Ξ j).minBall z hz_m
        let B_c := (hL.Ξ j).minBall B.center hc_m
        have hz_3 : z ∈ closure (Metric.ball B.center (3 * B.radius)) :=
          subset_closure (Metric.ball_subset_ball (by linarith [B.radius_pos]) hz)
        have hc_3 : B.center ∈ closure (Metric.ball B.center (3 * B.radius)) :=
          subset_closure (Metric.mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 3) B.radius_pos))
        have hBz_sub : B_z.toSet ⊆ B_c.toSet := by
          rcases hL.layer_split j hj B hB B_c ((hL.Ξ j).minBall_mem_ancestors hc_m).1 with h | h
          · exact (hL.Ξ j).minBall_subset_of_mem_ancestors hz_m
              ⟨((hL.Ξ j).minBall_mem_ancestors hc_m).1, h hz_3⟩
          · exact False.elim (Set.disjoint_left.mp h hc_3
              (subset_closure ((hL.Ξ j).minBall_mem_ancestors hc_m).2))
        have hBc_sub : B_c.toSet ⊆ B_z.toSet := by
          rcases hL.layer_split j hj B hB B_z ((hL.Ξ j).minBall_mem_ancestors hz_m).1 with h | h
          · exact (hL.Ξ j).minBall_subset_of_mem_ancestors hc_m
              ⟨((hL.Ξ j).minBall_mem_ancestors hz_m).1, h hc_3⟩
          · exact False.elim (Set.disjoint_left.mp h hz_3
              (subset_closure ((hL.Ξ j).minBall_mem_ancestors hz_m).2))
        exact OpenBall.toSet_inj (Set.Subset.antisymm hBz_sub hBc_sub)
      · have hc_n : B.center ∈ (Ω.Theta n).root.toSet := hL.root_eq j hj_le ▸ hc_r
        have hdb_pos : 0 < distToBoundary (f_j B.center)
            (Θ_j.minBall (f_j B.center) (Θ_j.mem_dom_of_finite hΘ_j_fin
              (hemb_j.im_subset
                (hmap_j.maps_dom _ ((hL.Ξ j).mem_dom_of_finite hΞj_fin hc_r))).1)) :=
          distToBoundary_pos_iff.mpr (Θ_j.minBall_mem_ancestors _).2
        rcases hrem_j B hB_sdiff with ⟨p, hp⟩ | ⟨hf_eq, hmin_j⟩
        · rintro w ⟨z, hz, rfl⟩
          have h_eq : f_j z = f_j B.center :=
            (hp z (subset_closure hz)).trans
              (hp B.center (subset_closure (Metric.mem_ball_self
                (mul_pos zero_lt_two B.radius_pos)))).symm
          rw [h_eq, Metric.mem_ball, dist_self]
          positivity
        · obtain ⟨hdom_j, hmin_eq⟩ := hmin_j hc_n
          have hf_c : f_j B.center = Ω.f B.center :=
            hf_eq B.center (Metric.mem_ball_self (mul_pos zero_lt_two B.radius_pos))
          have him_eq : f_j '' Metric.ball B.center (2 * B.radius) =
              Ω.f '' Metric.ball B.center (2 * B.radius) := by
            ext w; constructor
            · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hf_eq z hz).symm⟩
            · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, hf_eq z hz⟩
          have hmin_same : Θ_j.minBall (f_j B.center)
              (Θ_j.mem_dom_of_finite hΘ_j_fin
                (hemb_j.im_subset (hmap_j.maps_dom _
                  ((hL.Ξ j).mem_dom_of_finite hΞj_fin hc_r))).1) =
              (Ω.Theta (n + 1)).minBall (Ω.f B.center)
                ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
                  (Ω.maps_root_of_finite hfin n hc_n)) := by
            simpa [hf_c] using hmin_eq
          rw [him_eq, hmin_same, hf_c]
          have hsub_ext := (hL.layer_ext3 j hj B hB).2 hc_n
          refine hsub_ext.trans (Metric.ball_subset_ball ?_)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_in_le (by norm_num))
            (distToBoundary_pos_iff.mpr ((Ω.Theta (n + 1)).minBall_mem_ancestors _).2).le
    obtain ⟨f_raw, f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, hext_step, hΘ'₁_fin, hΦ'₁_fin, hmap_raw,
        hemb'₁, hinj'₁, hω'₁_cont, hω'₁_old, hcomm', hf_raw_cont, hf_raw_out,
        hnew_info, hnew_disj, hemb_old_new, hf_raw_ball⟩ :=
      exists_epsExtension_flat_avoid hg (hL.Ξ j) Θ_j (hL.Ξ (j + 1)) Φ_j
        hΞj_fin hΘ_j_fin hΘj_root_one hΞj1_fin hΦ_j_fin
        ω_top ω_j ω_top hL_j.omega_cont (hL.omega_cont_at (j + 1) hj)
        f_j f_j_ ι_j hmap_j hemb_j hinj_j hcomm_j
        (by rw [hL.root_eq j hj_le]; exact hf_j_cont)
        (by rw [hL.root_eq (j + 1) hj, hL.root_eq j hj_le])
        (hL.balls_mono j hj)
        (fun _ _ ↦ rfl)
        hext1_layer h2root_layer hε_step_pos hε_step_le_one hext3_layer
        rCap hrCap_pos avoidPts radScale hradScale_bnds
    -- Build collapsing list for `B₁ ∈ (Ξ (j + 1)) \ (Ξ j)` collapsing inner `remFin` balls
    let newList : List OpenBall := newFin.toList
    have hnewList_nodup : newList.Nodup := newFin.nodup_toList
    let K_of (B₁ : OpenBall) : Set Plane :=
      ⋃ B_rem ∈ remFin.filter (fun B_rem ↦
        closure (Metric.ball B_rem.center (3 * B_rem.radius)) ⊆ B₁.toSet),
        closure (Metric.ball B_rem.center (2 * B_rem.radius))
    have hK_closed : ∀ B₁, IsClosed (K_of B₁) := fun B₁ ↦
      isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
    have hK_sub : ∀ B₁, K_of B₁ ⊆ B₁.toSet := fun B₁ z hz ↦ by
      rw [Set.mem_iUnion₂] at hz
      obtain ⟨B_rem, hB_rem, hz_cl⟩ := hz
      rw [Finset.mem_filter] at hB_rem
      exact hB_rem.2 (closure_mono (Metric.ball_subset_ball (by linarith [B_rem.radius_pos])) hz_cl)
    let colList : List (OpenBall × Set Plane) := newList.map (fun B₁ ↦ (B₁, K_of B₁))
    have hcolList_spec : ∀ p ∈ colList, IsClosed p.2 ∧ p.2 ⊆ p.1.toSet := by
      rintro p hp
      rw [List.mem_map] at hp
      obtain ⟨B₁, _, rfl⟩ := hp
      exact ⟨hK_closed B₁, hK_sub B₁⟩
    have hcolList_disj : colList.Pairwise (fun p q ↦ Disjoint p.1.toSet q.1.toSet) := by
      have hpair : newList.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.toSet B₂.toSet) := by
        refine hnewList_nodup.imp_of_mem fun {B₁ B₂} h1 h2 hne ↦ ?_
        rw [Finset.mem_toList, hnewFin_iff] at h1 h2
        rw [Set.disjoint_left]; intro z hz1 hz2
        exact hne (hL.layer_disj j hj B₁ h1 B₂ h2
          ⟨z, Metric.ball_subset_ball (by linarith [B₁.radius_pos]) hz1,
            Metric.ball_subset_ball (by linarith [B₂.radius_pos]) hz2⟩)
      exact List.pairwise_map.mpr (hpair.imp fun h ↦ h)
    let Φ_col : Plane → Plane := collapseOnList colList
    have hΦ_col_cont : Continuous Φ_col := continuous_collapseOnList colList hcolList_spec
    have hΦ_col_out : ∀ x, (∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, x ∉ B₁.toSet) →
        Φ_col x = x := fun x hx ↦ by
      refine collapseOnList_eq_self_of_not_mem colList hcolList_spec fun p hp ↦ ?_
      rw [List.mem_map] at hp
      obtain ⟨B₁, hB1, rfl⟩ := hp
      rw [Finset.mem_toList, hnewFin_iff] at hB1
      exact hx B₁ hB1
    have hΦ_col_in : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
        ∀ x ∈ B₁.toSet, Φ_col x ∈ B₁.toSet := fun B₁ hB1 x hx ↦
      collapseOnList_mem_ball colList hcolList_spec hcolList_disj
        (List.mem_map.mpr ⟨B₁, Finset.mem_toList.mpr ((hnewFin_iff B₁).mpr hB1), rfl⟩) hx
    have hΦ_col_const : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
        ∀ B_rem ∈ Θ_top.balls \ (hL.Ξ (j + 1)).balls,
          closure (Metric.ball B_rem.center (3 * B_rem.radius)) ⊆ B₁.toSet →
          ∀ z ∈ closure (Metric.ball B_rem.center (2 * B_rem.radius)),
            Φ_col z = B₁.center := by
      intro B₁ hB1 B_rem hB_rem hsub z hz
      exact collapseOnList_eq_center_of_mem colList hcolList_spec hcolList_disj
        (List.mem_map.mpr ⟨B₁, Finset.mem_toList.mpr ((hnewFin_iff B₁).mpr hB1), rfl⟩)
        (Set.mem_iUnion₂.mpr ⟨B_rem, Finset.mem_filter.mpr
          ⟨(hremFin_iff B_rem).mpr hB_rem, hsub⟩, hz⟩)
    let f' : Plane → Plane := f_raw ∘ Φ_col
    have hmin_layer : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
        ∀ z ∈ B₁.toSet, ∀ (hz : z ∈ (hL.Ξ (j + 1)).dom),
          (hL.Ξ (j + 1)).minBall z hz = B₁ := by
      intro B₁ hB1 z hz hz_dom
      refine (hL.Ξ (j + 1)).minBall_eq_of_subset_and_mem hz_dom ⟨hB1.1, hz⟩ ?_
      intro D ⟨hD, hzD⟩
      by_cases hDj : D ∈ (hL.Ξ j).balls
      · rcases hL.layer_split j hj B₁ hB1 D hDj with hsub | hdisj
        · exact (Metric.ball_subset_ball (by linarith [B₁.radius_pos])).trans
            (subset_closure.trans hsub)
        · exact False.elim (Set.disjoint_left.mp hdisj
            (subset_closure (Metric.ball_subset_ball (by linarith [B₁.radius_pos]) hz))
            (subset_closure hzD))
      · have heq : B₁ = D := hL.layer_disj j hj B₁ hB1 D ⟨hD, hDj⟩
          ⟨z, Metric.ball_subset_ball (by linarith [B₁.radius_pos]) hz,
            Metric.ball_subset_ball (by linarith [D.radius_pos]) hzD⟩
        rw [heq]
    have hΦ_col_maps_root : Set.MapsTo Φ_col (closure (hL.Ξ (j + 1)).root.toSet)
        (closure (hL.Ξ (j + 1)).root.toSet) := by
      intro x hx
      by_cases hex : ∃ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, x ∈ B₁.toSet
      · obtain ⟨B₁, hB1, hxB1⟩ := hex
        exact subset_closure ((hL.Ξ (j + 1)).subset_root B₁ hB1.1 (hΦ_col_in B₁ hB1 x hxB1))
      · push Not at hex; rw [hΦ_col_out x hex]; exact hx
    have hf'_cont_root : ContinuousOn f' (closure (Ω.Theta n).root.toSet) := by
      rw [hL.root_eq (j + 1) hj] at hΦ_col_maps_root
      rw [hL.root_eq j hj_le] at hf_raw_cont
      exact hf_raw_cont.comp hΦ_col_cont.continuousOn hΦ_col_maps_root
    have hmap' : IsTreeMap f' (hL.Ξ (j + 1)) Φ'₁ f'_ := by
      refine ⟨(hL.root_eq (j + 1) hj ▸ hf'_cont_root).mono subset_closure,
        hmap_raw.bijOn, hmap_raw.order_iso, ?_, ?_⟩
      · intro x hx
        by_cases hex : ∃ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, x ∈ B₁.toSet
        · obtain ⟨B₁, hB1, hxB1⟩ := hex
          have hcol_dom : Φ_col x ∈ (hL.Ξ (j + 1)).dom :=
            (hL.Ξ (j + 1)).mem_dom_of_finite hΞj1_fin
              ((hL.Ξ (j + 1)).subset_root B₁ hB1.1 (hΦ_col_in B₁ hB1 x hxB1))
          exact hmap_raw.maps_dom (Φ_col x) hcol_dom
        · push Not at hex
          change f_raw (Φ_col x) ∈ Φ'₁.im
          rw [hΦ_col_out x hex]
          exact hmap_raw.maps_dom x hx
      · intro x hx
        by_cases hex : ∃ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, x ∈ B₁.toSet
        · obtain ⟨B₁, hB1, hxB1⟩ := hex
          have hcol_in := hΦ_col_in B₁ hB1 x hxB1
          have hcol_dom : Φ_col x ∈ (hL.Ξ (j + 1)).dom :=
            (hL.Ξ (j + 1)).mem_dom_of_finite hΞj1_fin
              ((hL.Ξ (j + 1)).subset_root B₁ hB1.1 hcol_in)
          change Φ'₁.branchAt (f_raw (Φ_col x)) = f'_ ((hL.Ξ (j + 1)).minBall x hx)
          rw [hmap_raw.commutes_dom (Φ_col x) hcol_dom,
            hmin_layer B₁ hB1 (Φ_col x) hcol_in hcol_dom,
            hmin_layer B₁ hB1 x hxB1 hx]
        · push Not at hex
          change Φ'₁.branchAt (f_raw (Φ_col x)) = f'_ ((hL.Ξ (j + 1)).minBall x hx)
          rw [hΦ_col_out x hex]
          exact hmap_raw.commutes_dom x hx
    have hext_step' : IsEpsExtension (hL.Ξ j) Θ_j Φ_j f_j f_j_ ι_j
        (hL.Ξ (j + 1)) Θ'₁ Φ'₁ f' f'_ ι'₁ ε_step := by
      refine ⟨hext_step.theta0_sub, hext_step.theta0_root, hext_step.theta1_sub,
        hext_step.theta1_root, hext_step.phi1_sub, hext_step.phi1_root, hext_step.iota_eq,
        hext_step.etm1, fun x hx ↦ ?_, fun hfin_j x hx hfx ↦ ?_⟩
      · by_cases hex : ∃ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, x ∈ B₁.toSet
        · obtain ⟨B₁, hB1, hxB1⟩ := hex
          have hcol_in : Φ_col x ∈ B₁.toSet := hΦ_col_in B₁ hB1 x hxB1
          have hc_root : B₁.center ∈ (hL.Ξ j).root.toSet :=
            h2root_layer B₁ hB1 (Metric.mem_ball_self (mul_pos zero_lt_two B₁.radius_pos))
          have h1 := hf_raw_ball B₁ hB1 (Φ_col x) hcol_in hc_root
          have h2 : f_j x ∈ Metric.ball (f_j B₁.center) _ :=
            (hext3_layer B₁ hB1).2 hc_root ⟨x,
              Metric.ball_subset_ball (by linarith [B₁.radius_pos]) hxB1, rfl⟩
          rw [Metric.mem_ball] at h2
          let C_c := Θ_j.minBall (f_j B₁.center)
            (Θ_j.mem_dom_of_finite hΘ_j_fin
              (hemb_j.im_subset (hmap_j.maps_dom _ ((hL.Ξ j).mem_dom_of_finite hΞj_fin hc_root))).1)
          have hC_mem : C_c ∈ Θ_j.balls := (Θ_j.minBall_mem_ancestors _).1
          have hdb_le : distToBoundary (f_j B₁.center) C_c ≤ 1 := by
            rw [distToBoundary_def]
            have hrad : C_c.radius ≤ Θ_j.root.radius :=
              OpenBall.radius_le_of_subset (Θ_j.subset_root _ hC_mem)
            linarith [dist_nonneg (x := f_j B₁.center) (y := C_c.center), hrad, hΘj_root_one]
          have htri := dist_triangle (f_raw (Φ_col x)) (f_j B₁.center) (f_j x)
          rw [dist_comm (f_j B₁.center) (f_j x)] at htri
          change dist (f_raw (Φ_col x)) (f_j x) < ε_step
          have hsum : dist (f_raw (Φ_col x)) (f_j B₁.center) +
              dist (f_j x) (f_j B₁.center) < 2 / 3 * ε_step := by
            have hlt1 : dist (f_raw (Φ_col x)) (f_j B₁.center) < ε_step / 3 :=
              lt_of_lt_of_le h1 (mul_le_of_le_one_right (by positivity) hdb_le)
            have hlt2 : dist (f_j x) (f_j B₁.center) < ε_step / 3 :=
              lt_of_lt_of_le h2 (mul_le_of_le_one_right (by positivity) hdb_le)
            linarith
          linarith
        · push Not at hex
          change dist (f_raw (Φ_col x)) (f_j x) < ε_step
          rw [hΦ_col_out x hex]
          exact hext_step.etm2 x hx
      · by_cases hex : ∃ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, x ∈ B₁.toSet
        · obtain ⟨B₁, hB1, hxB1⟩ := hex
          have hcol_in : Φ_col x ∈ B₁.toSet := hΦ_col_in B₁ hB1 x hxB1
          have hc_root : B₁.center ∈ (hL.Ξ j).root.toSet :=
            h2root_layer B₁ hB1 (Metric.mem_ball_self (mul_pos zero_lt_two B₁.radius_pos))
          have h1 := hf_raw_ball B₁ hB1 (Φ_col x) hcol_in hc_root
          have h2 : dist (f_j x) (f_j B₁.center) < _ := Metric.mem_ball.mp
            ((hext3_layer B₁ hB1).2 hc_root ⟨x,
              Metric.ball_subset_ball (by linarith [B₁.radius_pos]) hxB1, rfl⟩)
          let C_c := Θ_j.minBall (f_j B₁.center)
            (Θ_j.mem_dom_of_finite hΘ_j_fin
              (hemb_j.im_subset (hmap_j.maps_dom _ ((hL.Ξ j).mem_dom_of_finite hΞj_fin hc_root))).1)
          have hmin_eq : Θ_j.minBallOfFinite hfin_j (f_j x) hfx = C_c := by
            rw [OpenBallTree.minBallOfFinite_eq_minBall]
            have hx_domj : x ∈ (hL.Ξ j).dom := (hL.Ξ j).mem_dom_of_finite hΞj_fin hx
            have hc_domj : B₁.center ∈ (hL.Ξ j).dom :=
              (hL.Ξ j).mem_dom_of_finite hΞj_fin hc_root
            dsimp only [C_c]
            rw [hemb_j.commutes (f_j x) (hmap_j.maps_dom x hx_domj),
              hemb_j.commutes (f_j B₁.center) (hmap_j.maps_dom B₁.center hc_domj),
              hmap_j.commutes_dom x hx_domj, hmap_j.commutes_dom B₁.center hc_domj,
              (hext3_layer B₁ hB1).1 x
                (Metric.ball_subset_ball (by linarith [B₁.radius_pos]) hxB1) hx hc_root]
          rw [hmin_eq]
          have hdb_c_pos : 0 < distToBoundary (f_j B₁.center) C_c :=
            distToBoundary_pos_iff.mpr (Θ_j.minBall_mem_ancestors _).2
          have hdb_sub : distToBoundary (f_j B₁.center) C_c - distToBoundary (f_j x) C_c ≤
              dist (f_j x) (f_j B₁.center) := by
            rw [dist_comm]
            exact (abs_le.mp (abs_distToBoundary_sub_le (f_j B₁.center) (f_j x) C_c)).2
          have h2_third : dist (f_j x) (f_j B₁.center) <
              1 / 3 * distToBoundary (f_j B₁.center) C_c :=
            h2.trans_le (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hε_step_le_one (by norm_num)) hdb_c_pos.le)
          have hdb_lt : distToBoundary (f_j B₁.center) C_c <
              3 / 2 * distToBoundary (f_j x) C_c := by linarith
          have htri := dist_triangle (f_raw (Φ_col x)) (f_j B₁.center) (f_j x)
          rw [dist_comm (f_j B₁.center) (f_j x)] at htri
          change dist (f_raw (Φ_col x)) (f_j x) < ε_step * distToBoundary (f_j x) C_c
          nlinarith
        · push Not at hex
          change dist (f_raw (Φ_col x)) (f_j x) <
            ε_step * distToBoundary (f_j x) (Θ_j.minBallOfFinite hfin_j (f_j x) hfx)
          rw [hΦ_col_out x hex]
          exact hext_step.etm3 hfin_j x hx hfx
    have hε_comp_le : (2 * (j : ℝ) + 1) * ε_step + ε_step +
        ((2 * (j : ℝ) + 1) * ε_step) * ε_step ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * ε_step := by
      have hj_lt : (2 * (j : ℝ) + 1) * ε_step ≤ 1 / 2 := by
        have hjk : (j : ℝ) ≤ K := Nat.cast_le.mpr hj_le
        have : (2 * (j : ℝ) + 1) * ε_step ≤ (2 * (K : ℝ) + 1) * ε_step :=
          mul_le_mul_of_nonneg_right (by linarith) hε_step_pos.le
        linarith
      have hprod : ((2 * (j : ℝ) + 1) * ε_step) * ε_step ≤ (1 / 2) * ε_step :=
        mul_le_mul_of_nonneg_right hj_lt hε_step_pos.le
      rw [Nat.cast_succ]
      linarith
    have hj_pos : (0 : ℝ) < (2 * (j : ℝ) + 1) * ε_step := by positivity
    have hj_half : (2 * (j : ℝ) + 1) * ε_step ≤ 1 / 2 := by
      have hjk : (j : ℝ) ≤ K := Nat.cast_le.mpr hj_le
      have : (2 * (j : ℝ) + 1) * ε_step ≤ (2 * (K : ℝ) + 1) * ε_step :=
        mul_le_mul_of_nonneg_right (by linarith) hε_step_pos.le
      linarith
    have hext_comp : IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n)
        (Ω.iota n) (hL.Ξ (j + 1)) Θ'₁ Φ'₁ f' f'_ ι'₁
        ((2 * ((j + 1 : ℕ) : ℝ) + 1) * ε_step) :=
      hext_j.trans hj_pos hj_half hε_step_pos hε_comp_le hΘ_j_fin hext_step'
    -- Build `LayeredExtendible Ω hfin (n + 1) Θ'₁ ω'₁ ε_next (j + 1)`
    have hext3_new : ∀ B ∈ Θ'₁.balls \ Θ_j.balls,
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
      obtain ⟨⟨y, hy_rad, hdist_cy⟩, h3_root_j, _, _, hsplit⟩ := hnew_info B hB
      have h3_root : closure (Metric.ball B.center (3 * B.radius)) ⊆ (Ω.Theta (n + 1)).root.toSet :=
        hΘj_root ▸ h3_root_j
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
          rcases hsplit B_c (hext_j.theta1_sub
              ((Ω.Theta (n + 1)).minBall_mem_ancestors hc_m).1) with h | h
          · exact (Ω.Theta (n + 1)).minBall_subset_of_mem_ancestors hz_m
              ⟨((Ω.Theta (n + 1)).minBall_mem_ancestors hc_m).1, h hz_3⟩
          · exact False.elim (Set.disjoint_left.mp h hc_3
              (subset_closure ((Ω.Theta (n + 1)).minBall_mem_ancestors hc_m).2))
        have hBc_sub : B_c.toSet ⊆ B_z.toSet := by
          rcases hsplit B_z (hext_j.theta1_sub
              ((Ω.Theta (n + 1)).minBall_mem_ancestors hz_m).1) with h | h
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
          hfz_ball.trans_le (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hm1 (by norm_num)) hdb_y_pos.le)
        have h2 : dist (Ω.f B.center) (Ω.f y) < ε_next / 12 * distToBoundary (Ω.f y) C_y :=
          hfc_ball.trans_le (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hm1 (by norm_num)) hdb_y_pos.le)
        linarith
      have hbound2 : (11 / 12 : ℝ) * distToBoundary (Ω.f y) C_y <
          distToBoundary (Ω.f B.center) C_y := by
        have h2 : dist (Ω.f B.center) (Ω.f y) < 1 / 12 * distToBoundary (Ω.f y) C_y :=
          hfc_ball.trans_le (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hm2 (by norm_num)) hdb_y_pos.le)
        linarith
      have hbound3 : ε_next / 6 * distToBoundary (Ω.f y) C_y <
          ε_next / 3 * distToBoundary (Ω.f B.center) C_y := by
        have : distToBoundary (Ω.f y) C_y < 2 * distToBoundary (Ω.f B.center) C_y := by linarith
        nlinarith
      exact hbound1.trans hbound3
    have hL'₁ : LayeredExtendible Ω hfin (n + 1) Θ'₁ ω'₁ ε_next (j + 1) := by
      have hL_j_ω : LayeredExtendible Ω hfin (n + 1) Θ_j ω'₁ ε_next j :=
        { Ξ := hL_j.Ξ
          start_eq := hL_j.start_eq
          top_eq := hL_j.top_eq
          root_eq := hL_j.root_eq
          balls_mono := hL_j.balls_mono
          balls_fin := hL_j.balls_fin
          omega_eq := fun B hB ↦ by
            rw [hω'₁_old B (hext_j.theta1_sub hB), hL_j.omega_eq B hB]
          omega_cont := fun B₁ h1 B₂ h2 hsub ↦ by
            rw [hω'₁_old B₁ (hL_j.top_eq ▸ h1), hω'₁_old B₂ (hL_j.top_eq ▸ h2)]
            exact hL_j.omega_cont B₁ h1 B₂ h2 hsub
          ext2 := hL_j.ext2
          layer_disj := hL_j.layer_disj
          layer_in_root := hL_j.layer_in_root
          layer_split := hL_j.layer_split
          layer_rad := hL_j.layer_rad
          layer_ext3 := hL_j.layer_ext3 }
      refine hL_j_ω.extend_layer (hext_step.theta1_root.trans hΘj_root)
        hext_step.theta1_sub hΘ'₁_fin hω'₁_cont
        (fun hn ↦ ?_) hnew_disj (fun B hB ↦ hΘj_root ▸ (hnew_info B hB).2.1)
        (fun B hB ↦ (hnew_info B hB).2.2.2.2)
        (fun B hB ↦ (hnew_info B hB).1.choose_spec.1.trans (hrCap_le _)) hext3_new
      have hemb_n : IsEmbedded (Ω.Phi n) Θ_j (Ω.iota n) := hL_j.ext2 (Nat.succ_pos n)
      have hdisj_n : ∀ B' ∈ Θ'₁.balls \ Θ_j.balls, Disjoint B'.toSet (Ω.Phi n).im :=
        fun B' hB' ↦ (hnew_info B' hB').2.2.2.1.mono_right
          (Set.biUnion_subset_biUnion_left hext_j.phi1_sub)
      change IsEmbedded (Ω.Phi n) Θ'₁ (Ω.iota n)
      refine ⟨fun y hy ↦ Θ'₁.mem_dom_of_finite hΘ'₁_fin
          (hext_step.theta1_root.symm ▸ (hemb_n.im_subset hy).1),
        fun y hy ↦ ?_, fun b hb B hB hss ↦ ?_⟩
      · have hy_dom_j := hemb_n.im_subset hy
        have hmem_iota : y ∈ (Ω.iota n ((Ω.Phi n).branchAt y)).toSet := by
          rw [← hemb_n.commutes y hy]; exact (Θ_j.minBall_mem_ancestors hy_dom_j).2
        have hι_mem : Ω.iota n ((Ω.Phi n).branchAt y) ∈ Θ'₁.balls :=
          hext_step.theta1_sub (hemb_n.iota_mem_balls ((Ω.Phi n).branchAt_mem hy))
        refine Θ'₁.minBall_eq_of_subset_and_mem _ ⟨hι_mem, hmem_iota⟩ ?_
        intro D ⟨hD, hyD⟩
        by_cases hDj : D ∈ Θ_j.balls
        · rw [← hemb_n.commutes y hy]
          exact Θ_j.minBall_subset_of_mem_ancestors hy_dom_j ⟨hDj, hyD⟩
        · exact False.elim (Set.disjoint_left.mp (hdisj_n D ⟨hD, hDj⟩) hyD hy)
      · by_cases hBj : B ∈ Θ_j.balls
        · exact hemb_n.lift_superset b hb B hBj hss
        · obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints b
          exact False.elim (Set.disjoint_left.mp (hdisj_n B ⟨hB, hBj⟩)
            (hss.1 (hemb_n.diff_endpoints_subset_iota hb ⟨hy1, hy2⟩))
            (SegmentTree.mem_im_iff.mpr ⟨b, hb, hy1⟩))
    have hfront' : ∀ x ∈ frontier (Ω.Theta n).root.toSet, f' x = Ω.f x := by
      intro x hx
      have hnot_in : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, x ∉ B₁.toSet := by
        intro B₁ hB1 hxB1
        have hroot_B1 : B₁.toSet ⊆ (Ω.Theta n).root.toSet :=
          hL.root_eq (j + 1) hj ▸ (hL.Ξ (j + 1)).subset_root B₁ hB1.1
        exact ((Ω.Theta n).root.isOpen_toSet.interior_eq ▸ hx.2) (hroot_B1 hxB1)
      have hnot_in_2 : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
          x ∉ Metric.ball B₁.center (radScale B₁ * B₁.radius) := by
        intro B₁ hB1 hxB1
        have hsub_r : Metric.ball B₁.center (radScale B₁ * B₁.radius) ⊆ (Ω.Theta n).root.toSet :=
          (Metric.ball_subset_ball (by
            have := (hradScale_bnds B₁).2; have := B₁.radius_pos; nlinarith)).trans
            (hL.root_eq j hj_le ▸ h2root_layer B₁ hB1)
        exact ((Ω.Theta n).root.isOpen_toSet.interior_eq ▸ hx.2) (hsub_r hxB1)
      change f_raw (Φ_col x) = Ω.f x
      rw [hΦ_col_out x hnot_in, hf_raw_out x
        ⟨by rw [hL.root_eq j hj_le]; exact frontier_subset_closure hx,
        fun hmem ↦ by
          rw [Set.mem_iUnion₂] at hmem
          obtain ⟨B₁, hB1, hxB1⟩ := hmem
          exact hnot_in_2 B₁ hB1 hxB1⟩]
      exact hf_j_front x hx
    have hrem' : ∀ B_rem ∈ Θ_top.balls \ (hL.Ξ (j + 1)).balls,
        (∃ p : Plane, ∀ z ∈ closure (Metric.ball B_rem.center (2 * B_rem.radius)), f' z = p) ∨
        ((∀ z ∈ Metric.ball B_rem.center (2 * B_rem.radius), f' z = Ω.f z) ∧
          (∀ (hc : B_rem.center ∈ (Ω.Theta n).root.toSet),
            ∃ hdom : Ω.f B_rem.center ∈ Θ'₁.dom,
              Θ'₁.minBall (Ω.f B_rem.center) hdom =
                (Ω.Theta (n + 1)).minBall (Ω.f B_rem.center)
                  ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
                    (Ω.maps_root_of_finite hfin n hc)))) := by
      intro B_rem hB_rem
      by_cases hex : ∃ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
          closure (Metric.ball B_rem.center (3 * B_rem.radius)) ⊆ B₁.toSet
      · obtain ⟨B₁, hB1, hsub⟩ := hex
        left; refine ⟨f_raw B₁.center, fun z hz ↦ ?_⟩
        change f_raw (Φ_col z) = f_raw B₁.center
        rw [hΦ_col_const B₁ hB1 B_rem hB_rem hsub z hz]
      · push Not at hex
        have hB_rem_j : B_rem ∈ Θ_top.balls \ (hL.Ξ j).balls :=
          ⟨hB_rem.1, fun h ↦ hB_rem.2 (hL.balls_mono j hj h)⟩
        have hfz_eq : ∀ z ∈ closure (Metric.ball B_rem.center (2 * B_rem.radius)),
            f' z = f_j z := by
          intro z hz
          have hdisj : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls,
              z ∉ Metric.ball B₁.center (radScale B₁ * B₁.radius) := fun B₁ hB1 hmem ↦
            Set.disjoint_left.mp (hradScale_disj B₁ hB1 B_rem hB_rem (hex B₁ hB1))
              (Metric.ball_subset_closedBall hmem) hz
          have hnot1 : ∀ B₁ ∈ (hL.Ξ (j + 1)).balls \ (hL.Ξ j).balls, z ∉ B₁.toSet :=
            fun B₁ hB1 hmem ↦ hdisj B₁ hB1
              (Metric.ball_subset_ball (by
                have := (hradScale_bnds B₁).1; have := B₁.radius_pos; nlinarith) hmem)
          have hz_root : z ∈ closure (hL.Ξ j).root.toSet := by
            obtain ⟨k, _, hk2, hk3⟩ := hL.exists_layer_of_mem_sdiff hj hB_rem
            rw [hL.root_eq j hj_le]
            exact subset_closure (hL.layer_in_root k hk2 B_rem hk3
              (closure_mono (Metric.ball_subset_ball
                (show 2 * B_rem.radius ≤ 3 * B_rem.radius by linarith [B_rem.radius_pos])) hz))
          change f_raw (Φ_col z) = f_j z
          rw [hΦ_col_out z hnot1]
          refine hf_raw_out z ⟨hz_root, fun hmem ↦ ?_⟩
          rw [Set.mem_iUnion₂] at hmem
          obtain ⟨B₁, hB1, hzB1⟩ := hmem
          exact hdisj B₁ hB1 hzB1
        rcases hrem_j B_rem hB_rem_j with ⟨p, hp⟩ | ⟨hf_eq, hmin_j⟩
        · left; exact ⟨p, fun z hz ↦ (hfz_eq z hz).trans (hp z hz)⟩
        · right
          refine ⟨fun z hz ↦ (hfz_eq z (subset_closure hz)).trans (hf_eq z hz), fun hc ↦ ?_⟩
          obtain ⟨hdom_j, hmin_j_eq⟩ := hmin_j hc
          have hdom' : Ω.f B_rem.center ∈ Θ'₁.dom :=
            Θ'₁.mem_dom_of_finite hΘ'₁_fin (hext_step.theta1_root.symm ▸ hdom_j.1)
          refine ⟨hdom', ?_⟩
          have hnot_new : ∀ B' ∈ Θ'₁.balls \ Θ_j.balls, Ω.f B_rem.center ∉ B'.toSet := by
            intro B' hB' hmem
            have hmem_av : Ω.f B_rem.center ∈ avoidPts :=
              Finset.mem_image_of_mem _ ((hremFin_iff B_rem).mpr hB_rem)
            exact (hnew_info B' hB').2.2.1 (Ω.f B_rem.center) hmem_av
              (subset_closure (Metric.ball_subset_ball (by linarith [B'.radius_pos]) hmem))
          have hmin_eq_j : Θ'₁.minBall (Ω.f B_rem.center) hdom' =
              Θ_j.minBall (Ω.f B_rem.center) hdom_j := by
            refine Θ'₁.minBall_eq_of_subset_and_mem hdom'
              ⟨hext_step.theta1_sub (Θ_j.minBall_mem_ancestors hdom_j).1,
                (Θ_j.minBall_mem_ancestors hdom_j).2⟩ ?_
            intro D ⟨hD, hyD⟩
            by_cases hDj : D ∈ Θ_j.balls
            · exact Θ_j.minBall_subset_of_mem_ancestors hdom_j ⟨hDj, hyD⟩
            · exact False.elim (hnot_new D ⟨hD, hDj⟩ hyD)
          exact hmin_eq_j.trans hmin_j_eq
    refine ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, hext_comp, ⟨hL'₁⟩, hΘ'₁_fin, hΦ'₁_fin, hmap', hemb'₁,
      hinj'₁, hω'₁_cont, fun B hB ↦ by
        rw [hω'₁_old B (hext_j.theta1_sub hB), hω_j_old B hB],
      fun B hB ↦ ?_, hf'_cont_root, hfront', hrem'⟩
    · by_cases hBj : B ∈ (hL.Ξ j).balls
      · rw [hext_step.etm1 B hBj, hext_step.iota_eq _ (hmap_j.bijOn.mapsTo hBj),
          hω'₁_old _ (hemb_j.iota_mem_balls (hmap_j.bijOn.mapsTo hBj)), hcomm_j B hBj]
      · exact hcomm' B hB

/-- Multi-layer generalization of `exists_epsExtension`: given a `K`-layer tower `(Θ_top, ω_top)`
over `(Ω.Theta n, Ω.omega)` with `0 < ε_in ≤ ε / (8 * (K + 1))` and `0 < ε ≤ 1`, constructs an
`ε`-extension `(f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁)` whose target tree `Θ'₁` is a `K`-layer tower over
`(Ω.Theta (n + 1), Ω.omega)` with arbitrary `ε_next > 0`. -/
theorem exists_epsExtension_of_layered {W : Type*} {R : W → W → Prop} {g : W → W}
    [IsPreorder W R] (hg : ∀ u v, R u v → R (g u) (g v))
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    {Θ_top : OpenBallTree} {ω_top : OpenBall → W} {ε ε_in ε_next : ℝ} {K : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ 1) (hε_in_pos : 0 < ε_in)
    (hε_in_le : ε_in ≤ ε / (8 * ((K : ℝ) + 1))) (hε_next : 0 < ε_next)
    (hL : LayeredExtendible Ω hfin n Θ_top ω_top ε_in K) :
    ∃ (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment)
      (Φ'₁ : SegmentTree) (Θ'₁ : OpenBallTree) (ι'₁ : AxisSegment → OpenBall)
      (ω'₁ : OpenBall → W),
      IsEpsExtension (Ω.Theta n) (Ω.Theta (n + 1)) (Ω.Phi n) Ω.f (Ω.f_ n) (Ω.iota n)
        Θ_top Θ'₁ Φ'₁ f' f'_ ι'₁ (ε / 2) ∧
      Nonempty (LayeredExtendible Ω hfin (n + 1) Θ'₁ ω'₁ ε_next K) ∧
      Θ'₁.balls.Finite ∧
      Φ'₁.branches.Finite ∧
      IsTreeMap f' Θ_top Φ'₁ f'_ ∧
      IsEmbedded Φ'₁ Θ'₁ ι'₁ ∧
      Set.InjOn ι'₁ Φ'₁.branches ∧
      IsBallTreeCont R Θ'₁ ω'₁ ∧
      (∀ B ∈ (Ω.Theta (n + 1)).balls, ω'₁ B = Ω.omega B) ∧
      (∀ B ∈ Θ_top.balls, g (ω_top B) = ω'₁ (ι'₁ (f'_ B))) ∧
      ContinuousOn f' (closure (Ω.Theta n).root.toSet) ∧
      (∀ x ∈ frontier (Ω.Theta n).root.toSet, f' x = Ω.f x) := by
  let ε_step := ε / (8 * ((K : ℝ) + 1))
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hε_step_pos : 0 < ε_step := by positivity
  have hε_step_bound : (2 * (K : ℝ) + 1) * ε_step ≤ 1 / 2 := by
    dsimp only [ε_step]
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (2 * (K : ℝ) + 1) / (8 * ((K : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (2 * (K : ℝ) + 1) * (ε / (8 * ((K : ℝ) + 1))) =
        ε * ((2 * (K : ℝ) + 1) / (8 * ((K : ℝ) + 1))) := by ring
    rw [h2]
    nlinarith
  obtain ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, hext, hL', hΘ'₁_fin, hΦ'₁_fin, hmap', hemb'₁, hinj'₁,
      hω'₁_cont, hω'₁_old, hcomm', hf'_cont, hf'_front, _⟩ :=
    exists_epsExtension_layered_aux hg Ω hfin n hL hε_in_pos hε_in_le hε_step_pos
      hε_step_bound hε_next K le_rfl
  have hε_half : (2 * (K : ℝ) + 1) * ε_step ≤ ε / 2 := by
    dsimp only [ε_step]
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : (2 * (K : ℝ) + 1) / (8 * ((K : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : (2 * (K : ℝ) + 1) * (ε / (8 * ((K : ℝ) + 1))) =
        ε * ((2 * (K : ℝ) + 1) / (8 * ((K : ℝ) + 1))) := by ring
    rw [h2]
    nlinarith
  rw [hL.top_eq] at hext hmap' hcomm'
  refine ⟨f', f'_, Φ'₁, Θ'₁, ι'₁, ω'₁, ?_, hL', hΘ'₁_fin, hΦ'₁_fin, hmap', hemb'₁, hinj'₁,
    hω'₁_cont, hω'₁_old, hcomm', hf'_cont, hf'_front⟩
  exact ⟨hext.theta0_sub, hext.theta0_root, hext.theta1_sub, hext.theta1_root, hext.phi1_sub,
    hext.phi1_root, hext.iota_eq, hext.etm1,
    fun x hx ↦ (hext.etm2 x hx).trans_le hε_half,
    fun hfin1 x hx hfx ↦ (hext.etm3 hfin1 x hx hfx).trans_le
      (mul_le_mul_of_nonneg_right hε_half
        (distToBoundary_pos_iff.mpr ((Ω.Theta (n + 1)).minBall_mem_ancestors _).2).le)⟩

end LayeredExtensions

end Papers.arxiv_2611_12499


