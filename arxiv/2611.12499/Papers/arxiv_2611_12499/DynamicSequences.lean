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

public import Papers.arxiv_2611_12499.OpenBallRefinement
public import Papers.arxiv_2611_12499.TreeEmbeddings

/-!
# Dynamic Sequences of Open Ball Trees and Extension Lemmas

Formalization of Section 6 (`Definition \ref{ten}` through `Lemma \ref{next}`) of
David Fern\'andez-Duque, *Dynamic Topological Completeness for $\mathbb R^2$*
(`arXiv:2611.12499`, `DTLR2.tex` lines 731–928):

- **Boundary distance**: `distToBoundary`
  (`d(x, \partial B) = B.radius - \mathrm{dist}(x, B.center)`) and its monotonicity, Lipschitz,
  and frontier `infDist` properties.
- **Dynamic sequences, $\varepsilon$-extendibility, and $\varepsilon$-extensions**:
  `DynamicSequence`, `IsExtendibleTree`, `IsEpsExtension` (`(etm1)`–`(etm3)`), and composition.
- **Simultaneous branch addition & stepwise lemmas**: `exists_addBranches_fin`,
  `exists_epsExtendibleRefinement` (`Lemma \ref{prev}`), and `exists_epsExtension`
  (`Lemma \ref{next}`).
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section BoundaryDistance

/-- Distance from `x` to the boundary `∂ B` of an open Euclidean ball `B`: for `x ∈ B.toSet`,
this equals `B.radius - dist x B.center = Metric.infDist x (frontier B.toSet)`. -/
noncomputable def distToBoundary (x : Plane) (B : OpenBall) : ℝ := B.radius - dist x B.center

lemma distToBoundary_def (x : Plane) (B : OpenBall) :
    distToBoundary x B = B.radius - dist x B.center := rfl

lemma distToBoundary_pos_iff {x : Plane} {B : OpenBall} :
    0 < distToBoundary x B ↔ x ∈ B.toSet := by
  rw [distToBoundary_def, sub_pos, OpenBall.mem_toSet]

lemma distToBoundary_le_radius (x : Plane) (B : OpenBall) :
    distToBoundary x B ≤ B.radius :=
  sub_le_self _ dist_nonneg

lemma distToBoundary_mono {x : Plane} {B₁ B₂ : OpenBall}
    (hx₁ : x ∈ B₁.toSet) (hsub : B₁.toSet ⊆ B₂.toSet) :
    distToBoundary x B₁ ≤ distToBoundary x B₂ := by
  rw [distToBoundary_def, distToBoundary_def]
  by_contra hlt
  push Not at hlt
  have hr2 : dist x B₂.center < B₂.radius := OpenBall.mem_toSet.mp (hsub hx₁)
  let r₁ := B₁.radius - dist x B₁.center
  have hr1_pos : 0 < r₁ := sub_pos.mpr (OpenBall.mem_toSet.mp hx₁)
  let dir : Plane := if x = B₂.center then mkPlane 1 0
    else (1 / dist x B₂.center) • (x - B₂.center)
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp only [dir]; split_ifs with h
    · exact norm_mkPlane_one_zero
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (dist_pos.mpr h)),
        ← dist_eq_norm, one_div_mul_cancel (dist_pos.mpr h).ne']
  let t := (B₂.radius - dist x B₂.center + r₁) / 2
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_lt_r1 : t < r₁ := by dsimp only [t, r₁]; linarith
  let z : Plane := x + t • dir
  have hz_B1 : z ∈ B₁.toSet := by
    rw [OpenBall.mem_toSet]
    have hzx : dist z x = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hdir_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos ht_pos]
    have htri := dist_triangle z x B₁.center
    linarith [ht_lt_r1]
  have hz_B2 : z ∈ B₂.toSet := hsub hz_B1
  rw [OpenBall.mem_toSet] at hz_B2
  have hz_dist : dist z B₂.center = dist x B₂.center + t := by
    dsimp only [z, dir]; split_ifs with h
    · rw [h, dist_self, zero_add, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
    · have hpos : 0 < 1 + t / dist x B₂.center :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ht_pos.le dist_nonneg)
      have hne : dist x B₂.center ≠ 0 := (dist_pos.mpr h).ne'
      have hsub_eq : x + t • ((1 / dist x B₂.center) • (x - B₂.center)) - B₂.center =
          (1 + t / dist x B₂.center) • (x - B₂.center) := by
        rw [add_sub_right_comm, smul_smul, add_smul, one_smul]
        congr 2; field_simp [hne]
      rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm,
        add_mul, one_mul, div_mul_cancel₀ _ hne]
  linarith [show B₂.radius - dist x B₂.center < t by dsimp only [t, r₁]; linarith]

lemma abs_distToBoundary_sub_le (x y : Plane) (B : OpenBall) :
    |distToBoundary x B - distToBoundary y B| ≤ dist x y := by
  rw [distToBoundary_def, distToBoundary_def,
    show B.radius - dist x B.center - (B.radius - dist y B.center) =
      dist y B.center - dist x B.center by ring]
  rw [dist_comm x y]
  exact abs_dist_sub_le y x B.center

lemma ball_distToBoundary_subset {x : Plane} {B : OpenBall} :
    Metric.ball x (distToBoundary x B) ⊆ B.toSet := by
  intro z hz
  rw [Metric.mem_ball] at hz
  rw [OpenBall.mem_toSet]
  linarith [dist_triangle z x B.center, distToBoundary_def x B]

lemma distToBoundary_eq_infDist_frontier {x : Plane} {B : OpenBall} (hx : x ∈ B.toSet) :
    distToBoundary x B = Metric.infDist x (frontier B.toSet) := by
  rw [OpenBall.toSet_def, frontier_ball B.center B.radius_pos.ne']
  have hne : (Metric.sphere B.center B.radius).Nonempty :=
    ⟨B.center + B.radius • mkPlane 1 0, by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mkPlane_one_zero,
        mul_one, Real.norm_eq_abs, abs_of_pos B.radius_pos]⟩
  apply le_antisymm
  · rw [Metric.le_infDist hne]
    intro y hy
    rw [Metric.mem_sphere] at hy
    have htri := dist_triangle y x B.center
    rw [dist_comm y x] at htri
    linarith [distToBoundary_def x B]
  · let dir : Plane := if x = B.center then mkPlane 1 0
      else (1 / dist x B.center) • (x - B.center)
    have hdir_norm : ‖dir‖ = 1 := by
      dsimp only [dir]; split_ifs with h
      · exact norm_mkPlane_one_zero
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (dist_pos.mpr h)),
          ← dist_eq_norm, one_div_mul_cancel (dist_pos.mpr h).ne']
    let y := x + distToBoundary x B • dir
    have hd_pos : 0 < distToBoundary x B := distToBoundary_pos_iff.mpr hx
    have hy_sphere : y ∈ Metric.sphere B.center B.radius := by
      rw [Metric.mem_sphere]
      dsimp only [y, dir]; split_ifs with h
      · rw [h]
        simp only [distToBoundary_def, dist_self, sub_zero, dist_eq_norm, add_sub_cancel_left,
          norm_smul, norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos B.radius_pos]
      · have hne0 : dist x B.center ≠ 0 := (dist_pos.mpr h).ne'
        have hpos : 0 < 1 + distToBoundary x B / dist x B.center :=
          add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hd_pos.le dist_nonneg)
        have hsub_eq : x + distToBoundary x B • ((1 / dist x B.center) • (x - B.center)) -
            B.center = (1 + distToBoundary x B / dist x B.center) • (x - B.center) := by
          rw [add_sub_right_comm, smul_smul, add_smul, one_smul]
          congr 2; field_simp [hne0]
        rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← dist_eq_norm,
          add_mul, one_mul, div_mul_cancel₀ _ hne0, distToBoundary_def]
        ring
    have hy_dist : dist x y = distToBoundary x B := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hdir_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos hd_pos]
    calc Metric.infDist x (Metric.sphere B.center B.radius)
        ≤ dist x y := Metric.infDist_le_dist_of_mem hy_sphere
      _ = distToBoundary x B := hy_dist

end BoundaryDistance

section Definitions

/-- A dynamic sequence of open ball trees (`DTLR2.tex:731–758`), indexed by `n : ℕ`
(where `Phi n` corresponds to `Φ^{n+1}` in the paper). -/
structure DynamicSequence (W : Type*) (R : W → W → Prop) (g : W → W) where
  /-- The open ball trees `Θ^n` (`n ≥ 0`). -/
  Theta : ℕ → OpenBallTree
  /-- The segment trees `Φ^{n+1}` (`n ≥ 0`). -/
  Phi : ℕ → SegmentTree
  /-- The continuous map `f` on `⋃ n, closure (root(Θ^n))`. -/
  f : Plane → Plane
  /-- Tree maps `f_-^n : Θ^n → Φ^{n+1}`. -/
  f_ : ℕ → OpenBall → AxisSegment
  /-- Embeddings `ι^n : Φ^{n+1} ↪ Θ^{n+1}`. -/
  iota : ℕ → AxisSegment → OpenBall
  /-- Labeling `ω : ⋃ n, Θ^n → W`. -/
  omega : OpenBall → W
  /-- Each root ball has radius `1`. -/
  root_radius_one : ∀ n, (Theta n).root.radius = 1
  /-- Root closures are pairwise disjoint. -/
  root_disjoint : ∀ m n, m ≠ n →
    Disjoint (closure (Theta m).root.toSet) (closure (Theta n).root.toSet)
  /-- `f` is continuous on the union of root closures. -/
  f_cont : ContinuousOn f (⋃ n, closure (Theta n).root.toSet)
  /-- `f` is a tree map `Θ^n → Φ^{n+1}` for every `n`. -/
  tree_map : ∀ n, IsTreeMap f (Theta n) (Phi n) (f_ n)
  /-- `Φ^{n+1}` embeds into `Θ^{n+1}` via `iota n` for every `n`. -/
  embedded : ∀ n, IsEmbedded (Phi n) (Theta (n + 1)) (iota n)
  /-- `iota n` is injective on `(Phi n).branches`. -/
  injOn_iota : ∀ n, Set.InjOn (iota n) (Phi n).branches
  /-- `omega` is continuous on every `Theta n`. -/
  omega_cont : ∀ n, IsBallTreeCont R (Theta n) omega
  /-- Commutation `g ∘ ω = ω ∘ ι^n ∘ f_-^n` on every `Theta n`. -/
  comm_omega : ∀ n, ∀ B ∈ (Theta n).balls, g (omega B) = omega (iota n (f_ n B))

/-- A dynamic sequence is finite if each `Theta n` is finite. -/
def DynamicSequence.IsFinite {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) : Prop :=
  ∀ n, (Ω.Theta n).balls.Finite

lemma DynamicSequence.f_cont_at {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (n : ℕ) :
    ContinuousOn Ω.f (closure (Ω.Theta n).root.toSet) :=
  Ω.f_cont.mono (Set.subset_iUnion (fun k ↦ closure (Ω.Theta k).root.toSet) n)

lemma DynamicSequence.maps_root_of_finite {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    {x : Plane} (hx : x ∈ (Ω.Theta n).root.toSet) :
    Ω.f x ∈ (Ω.Theta (n + 1)).root.toSet :=
  ((Ω.embedded n).im_subset ((Ω.tree_map n).maps_dom x
    ((Ω.Theta n).mem_dom_of_finite (hfin n) hx))).1

lemma DynamicSequence.Phi_branches_finite {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ) :
    (Ω.Phi n).branches.Finite :=
  (hfin n).image (Ω.f_ n) |>.subset (fun b hb ↦ by
    obtain ⟨B, hB, rfl⟩ := (Ω.tree_map n).bijOn.surjOn hb
    exact ⟨B, hB, rfl⟩)

lemma isEmbedded_of_disjoint_new {Φ : SegmentTree} {Θ Θtilde : OpenBallTree}
    {ι : AxisSegment → OpenBall} (hemb : IsEmbedded Φ Θ ι)
    (hroot : Θtilde.root = Θ.root) (hsub : Θ.balls ⊆ Θtilde.balls)
    (hfin : Θtilde.balls.Finite)
    (hdisj : ∀ B ∈ Θtilde.balls \ Θ.balls, Disjoint B.toSet Φ.im) :
    IsEmbedded Φ Θtilde ι := by
  have him : Φ.im ⊆ Θtilde.dom := fun y hy ↦
    Θtilde.mem_dom_of_finite hfin (hroot ▸ (hemb.im_subset hy).1)
  refine ⟨him, fun y hy ↦ ?_, fun b hb B' hB' hss ↦ ?_⟩
  · rw [← hemb.commutes y hy]
    refine Θtilde.minBall_eq_of_subset_and_mem (him hy)
      ⟨hsub (Θ.minBall_mem_ancestors (hemb.im_subset hy)).1,
        (Θ.minBall_mem_ancestors (hemb.im_subset hy)).2⟩
      fun B' ⟨hB', hyB'⟩ ↦ ?_
    by_cases hB'Θ : B' ∈ Θ.balls
    · exact Θ.minBall_subset_of_mem_ancestors (hemb.im_subset hy) ⟨hB'Θ, hyB'⟩
    · exact False.elim (Set.disjoint_left.mp (hdisj B' ⟨hB', hB'Θ⟩) hyB' hy)
  · by_cases hB'Θ : B' ∈ Θ.balls
    · obtain ⟨b', hb', hbiota, hrel⟩ := hemb.lift_superset b hb B' hB'Θ hss
      exact ⟨b', hb', hbiota, hrel⟩
    · exfalso
      obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints b
      have hyB' : y ∈ B'.toSet := hss.1 (hemb.diff_endpoints_subset_iota hb ⟨hy1, hy2⟩)
      exact Set.disjoint_left.mp (hdisj B' ⟨hB', hB'Θ⟩) hyB'
        (SegmentTree.mem_im_iff.mpr ⟨b, hb, hy1⟩)

/-- Nested-or-disjoint closure extendibility of `(Θtilde, ωtilde)` over `(Ω.Theta n, Ω.omega)`
(`Definition \ref{ten}` / `Lemma \ref{partial}`, `DTLR2.tex:765–785`). This generalizes
`IsEpsExtendible` so that both flat refinements (`Lemma \ref{prev}`) and multi-stage tree
extensions (`Lemma \ref{next}` + `Lemma \ref{partial}`) satisfy it uniformly. -/
structure IsExtendibleTree {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    (Θtilde : OpenBallTree) (ωtilde : OpenBall → W) (ε : ℝ) : Prop where
  root_eq : Θtilde.root = (Ω.Theta n).root
  balls_subset : (Ω.Theta n).balls ⊆ Θtilde.balls
  balls_finite : Θtilde.balls.Finite
  omega_eq : ∀ B ∈ (Ω.Theta n).balls, ωtilde B = Ω.omega B
  omega_cont : IsBallTreeCont R Θtilde ωtilde
  ext2 : 0 < n → IsEmbedded (Ω.Phi (n - 1)) Θtilde (Ω.iota (n - 1))
  tree_sep : ∀ B ∈ Θtilde.balls \ (Ω.Theta n).balls,
    ∀ B' ∈ Θtilde.balls \ (Ω.Theta n).balls,
      B ≠ B' →
        Disjoint (Metric.ball B.center (2 * B.radius))
          (Metric.ball B'.center (2 * B'.radius)) ∨
        closure (Metric.ball B.center (2 * B.radius)) ⊆ B'.toSet ∨
        closure (Metric.ball B'.center (2 * B'.radius)) ⊆ B.toSet
  new_double_in_root : ∀ B ∈ Θtilde.balls \ (Ω.Theta n).balls,
    Metric.ball B.center (2 * B.radius) ⊆ (Ω.Theta n).root.toSet
  ext3_max : ∀ B ∈ Θtilde.balls \ (Ω.Theta n).balls,
    (∀ B' ∈ Θtilde.balls \ (Ω.Theta n).balls, ¬ B.toSet ⊂ B'.toSet) →
      (∀ z ∈ Metric.ball B.center (2 * B.radius),
        ∀ (hz : z ∈ (Ω.Theta n).root.toSet) (hc : B.center ∈ (Ω.Theta n).root.toSet),
          (Ω.Theta n).minBall z ((Ω.Theta n).mem_dom_of_finite (hfin n) hz) =
            (Ω.Theta n).minBall B.center ((Ω.Theta n).mem_dom_of_finite (hfin n) hc)) ∧
      (∀ (hc : B.center ∈ (Ω.Theta n).root.toSet),
        Ω.f '' Metric.ball B.center (2 * B.radius) ⊆
          Metric.ball (Ω.f B.center)
            (ε / 3 * distToBoundary (Ω.f B.center)
              ((Ω.Theta (n + 1)).minBall (Ω.f B.center)
                ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
                  (Ω.maps_root_of_finite hfin n hc)))))
  ext3_nested : ∀ B ∈ Θtilde.balls \ (Ω.Theta n).balls,
    ∀ Bpar ∈ Θtilde.balls \ (Ω.Theta n).balls,
      B.toSet ⊂ Bpar.toSet →
        (∀ B' ∈ Θtilde.balls \ (Ω.Theta n).balls,
          B.toSet ⊂ B'.toSet → Bpar.toSet ⊆ B'.toSet) →
        closure (Metric.ball B.center (2 * B.radius)) ⊆ Bpar.toSet ∧
          2 * B.radius < ε / 3 * distToBoundary B.center Bpar

/-- **`Definition \ref{ten}` (`DTLR2.tex:765–785`)**: Flat `ε`-extendibility of `(Θtilde, ωtilde)`
over `(Ω.Theta n, Ω.omega)` where all doubled new balls `2B` are pairwise disjoint (`(ext1)`). -/
structure IsEpsExtendible {W : Type*} {R : W → W → Prop} {g : W → W}
    (Ω : DynamicSequence W R g) (hfin : Ω.IsFinite) (n : ℕ)
    (Θtilde : OpenBallTree) (ωtilde : OpenBall → W) (ε : ℝ) : Prop where
  root_eq : Θtilde.root = (Ω.Theta n).root
  balls_subset : (Ω.Theta n).balls ⊆ Θtilde.balls
  balls_finite : Θtilde.balls.Finite
  omega_eq : ∀ B ∈ (Ω.Theta n).balls, ωtilde B = Ω.omega B
  omega_cont : IsBallTreeCont R Θtilde ωtilde
  ext1 : ∀ B ∈ Θtilde.balls \ (Ω.Theta n).balls,
    ∀ B' ∈ Θtilde.balls \ (Ω.Theta n).balls,
      (Metric.ball B.center (2 * B.radius) ∩ Metric.ball B'.center (2 * B'.radius)).Nonempty →
        B = B'
  ext2 : 0 < n → IsEmbedded (Ω.Phi (n - 1)) Θtilde (Ω.iota (n - 1))
  new_double_in_root : ∀ B ∈ Θtilde.balls \ (Ω.Theta n).balls,
    Metric.ball B.center (2 * B.radius) ⊆ (Ω.Theta n).root.toSet
  ext3 : ∀ B ∈ Θtilde.balls \ (Ω.Theta n).balls,
    (∀ z ∈ Metric.ball B.center (2 * B.radius),
      ∀ (hz : z ∈ (Ω.Theta n).root.toSet) (hc : B.center ∈ (Ω.Theta n).root.toSet),
        (Ω.Theta n).minBall z ((Ω.Theta n).mem_dom_of_finite (hfin n) hz) =
          (Ω.Theta n).minBall B.center ((Ω.Theta n).mem_dom_of_finite (hfin n) hc)) ∧
    (∀ (hc : B.center ∈ (Ω.Theta n).root.toSet),
      Ω.f '' Metric.ball B.center (2 * B.radius) ⊆
        Metric.ball (Ω.f B.center)
          (ε / 3 * distToBoundary (Ω.f B.center)
            ((Ω.Theta (n + 1)).minBall (Ω.f B.center)
              ((Ω.Theta (n + 1)).mem_dom_of_finite (hfin (n + 1))
                (Ω.maps_root_of_finite hfin n hc)))))

lemma IsEpsExtendible.toExtendibleTree {W : Type*} {R : W → W → Prop} {g : W → W}
    {Ω : DynamicSequence W R g} {hfin : Ω.IsFinite} {n : ℕ}
    {Θtilde : OpenBallTree} {ωtilde : OpenBall → W} {ε : ℝ}
    (h : IsEpsExtendible Ω hfin n Θtilde ωtilde ε) :
    IsExtendibleTree Ω hfin n Θtilde ωtilde ε := by
  refine ⟨h.root_eq, h.balls_subset, h.balls_finite, h.omega_eq, h.omega_cont, h.ext2,
    fun B hB B' hB' hne ↦ ?_, h.new_double_in_root, fun B hB _ ↦ h.ext3 B hB,
    fun B hB Bpar hBpar hss _ ↦ ?_⟩
  · left
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact hne (h.ext1 B hB B' hB' ⟨z, hz1, hz2⟩)
  · exfalso
    have heq : B = Bpar := h.ext1 B hB Bpar hBpar ⟨B.center,
      Metric.mem_ball_self (mul_pos zero_lt_two B.radius_pos),
      Metric.ball_subset_ball (by linarith [Bpar.radius_pos]) (hss.1 B.center_mem_toSet)⟩
    subst heq
    exact hss.2 Set.Subset.rfl

/-- **`ε`-extension of tree maps** (`DTLR2.tex:828–843`): `(Θ'₀, f', Φ'₁, ι', Θ'₁)` is an
`ε`-extension of `(Θ₀, f, Φ₁, ι, Θ₁)` (`(etm1)`–`(etm3)`, formulated with the distance-to-boundary
ratio bound `dist (f' x) (f x) < ε * distToBoundary (f x) (θ₁(f x))` which implies both the paper's
`(1 - ε) * d(f x, ∂ θ₁(f x)) < d(f' x, ∂ θ₁(f x))` and transitivity under composition). -/
structure IsEpsExtension
    (Θ₀ Θ₁ : OpenBallTree) (Φ₁ : SegmentTree)
    (f : Plane → Plane) (f_ : OpenBall → AxisSegment) (ι : AxisSegment → OpenBall)
    (Θ'₀ Θ'₁ : OpenBallTree) (Φ'₁ : SegmentTree)
    (f' : Plane → Plane) (f'_ : OpenBall → AxisSegment) (ι' : AxisSegment → OpenBall)
    (ε : ℝ) : Prop where
  theta0_sub : Θ₀.balls ⊆ Θ'₀.balls
  theta0_root : Θ'₀.root = Θ₀.root
  theta1_sub : Θ₁.balls ⊆ Θ'₁.balls
  theta1_root : Θ'₁.root = Θ₁.root
  phi1_sub : Φ₁.branches ⊆ Φ'₁.branches
  phi1_root : Φ'₁.root = Φ₁.root
  iota_eq : ∀ b ∈ Φ₁.branches, ι' b = ι b
  etm1 : ∀ B ∈ Θ₀.balls, f'_ B = f_ B
  etm2 : ∀ x ∈ Θ₀.root.toSet, dist (f' x) (f x) < ε
  etm3 : ∀ (hfin1 : Θ₁.balls.Finite), ∀ x ∈ Θ₀.root.toSet,
    ∀ (hfx : f x ∈ Θ₁.root.toSet),
      dist (f' x) (f x) < ε * distToBoundary (f x) (Θ₁.minBallOfFinite hfin1 (f x) hfx)

lemma IsEpsExtension.distToBoundary_gt {Θ₀ Θ₁ : OpenBallTree} {Φ₁ : SegmentTree}
    {f : Plane → Plane} {f_ : OpenBall → AxisSegment} {ι : AxisSegment → OpenBall}
    {Θ'₀ Θ'₁ : OpenBallTree} {Φ'₁ : SegmentTree}
    {f' : Plane → Plane} {f'_ : OpenBall → AxisSegment} {ι' : AxisSegment → OpenBall}
    {ε : ℝ}
    (h : IsEpsExtension Θ₀ Θ₁ Φ₁ f f_ ι Θ'₀ Θ'₁ Φ'₁ f' f'_ ι' ε)
    (hfin1 : Θ₁.balls.Finite) {x : Plane} (hx : x ∈ Θ₀.root.toSet)
    (hfx : f x ∈ Θ₁.root.toSet) :
    (1 - ε) * distToBoundary (f x) (Θ₁.minBallOfFinite hfin1 (f x) hfx) <
      distToBoundary (f' x) (Θ₁.minBallOfFinite hfin1 (f x) hfx) := by
  have hlt := h.etm3 hfin1 x hx hfx
  have habs := abs_distToBoundary_sub_le (f x) (f' x) (Θ₁.minBallOfFinite hfin1 (f x) hfx)
  rw [dist_comm] at habs
  have hsub := (abs_sub_lt_iff.mp (lt_of_le_of_lt habs hlt)).1
  linarith

lemma IsEpsExtension.mono_eps {Θ₀ Θ₁ Θ'₀ Θ'₁ : OpenBallTree} {Φ₁ Φ'₁ : SegmentTree}
    {f f' : Plane → Plane} {f_ f'_ : OpenBall → AxisSegment} {ι ι' : AxisSegment → OpenBall}
    {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    (h : IsEpsExtension Θ₀ Θ₁ Φ₁ f f_ ι Θ'₀ Θ'₁ Φ'₁ f' f'_ ι' ε₁) :
    IsEpsExtension Θ₀ Θ₁ Φ₁ f f_ ι Θ'₀ Θ'₁ Φ'₁ f' f'_ ι' ε₂ := by
  refine ⟨h.theta0_sub, h.theta0_root, h.theta1_sub, h.theta1_root, h.phi1_sub, h.phi1_root,
    h.iota_eq, h.etm1, fun x hx ↦ (h.etm2 x hx).trans_le hle, fun hfin1 x hx hfx ↦ ?_⟩
  have hpos : 0 ≤ distToBoundary (f x) (Θ₁.minBallOfFinite hfin1 (f x) hfx) :=
    (distToBoundary_pos_iff.mpr (Θ₁.minBall_mem_ancestors _).2).le
  exact (h.etm3 hfin1 x hx hfx).trans_le (mul_le_mul_of_nonneg_right hle hpos)

lemma IsEpsExtension.trans {Θ₀ Θ₁ Θ'₀ Θ'₁ Θ''₀ Θ''₁ : OpenBallTree} {Φ₁ Φ'₁ Φ''₁ : SegmentTree}
    {f f' f'' : Plane → Plane} {f_ f'_ f''_ : OpenBall → AxisSegment}
    {ι ι' ι'' : AxisSegment → OpenBall} {ε₁ ε₂ ε : ℝ}
    (hε1_pos : 0 < ε₁) (hε1_half : ε₁ ≤ 1 / 2) (hε2_pos : 0 < ε₂)
    (hε_sum : ε₁ + ε₂ + ε₁ * ε₂ ≤ ε)
    (hfin1' : Θ'₁.balls.Finite)
    (h1 : IsEpsExtension Θ₀ Θ₁ Φ₁ f f_ ι Θ'₀ Θ'₁ Φ'₁ f' f'_ ι' ε₁)
    (h2 : IsEpsExtension Θ'₀ Θ'₁ Φ'₁ f' f'_ ι' Θ''₀ Θ''₁ Φ''₁ f'' f''_ ι'' ε₂) :
    IsEpsExtension Θ₀ Θ₁ Φ₁ f f_ ι Θ''₀ Θ''₁ Φ''₁ f'' f''_ ι'' ε := by
  refine ⟨h1.theta0_sub.trans h2.theta0_sub, h2.theta0_root.trans h1.theta0_root,
    h1.theta1_sub.trans h2.theta1_sub, h2.theta1_root.trans h1.theta1_root,
    h1.phi1_sub.trans h2.phi1_sub, h2.phi1_root.trans h1.phi1_root,
    fun b hb ↦ (h2.iota_eq b (h1.phi1_sub hb)).trans (h1.iota_eq b hb),
    fun B hB ↦ (h2.etm1 B (h1.theta0_sub hB)).trans (h1.etm1 B hB),
    fun x hx ↦ ?_, fun hfin1 x hx hfx ↦ ?_⟩
  · have htri := dist_triangle (f'' x) (f' x) (f x)
    have hd1 := h1.etm2 x hx
    have hd2 := h2.etm2 x (h1.theta0_root.symm ▸ hx)
    have hmul : 0 < ε₁ * ε₂ := mul_pos hε1_pos hε2_pos
    linarith
  · have hx' : x ∈ Θ'₀.root.toSet := h1.theta0_root.symm ▸ hx
    let B₀ := Θ₁.minBallOfFinite hfin1 (f x) hfx
    have hd1 : dist (f' x) (f x) < ε₁ * distToBoundary (f x) B₀ := h1.etm3 hfin1 x hx hfx
    have hd0_pos : 0 < distToBoundary (f x) B₀ :=
      distToBoundary_pos_iff.mpr (Θ₁.minBall_mem_ancestors _).2
    have hfx'_B0 : f' x ∈ B₀.toSet := ball_distToBoundary_subset (Metric.mem_ball.mpr (by
      nlinarith))
    have hfx' : f' x ∈ Θ'₁.root.toSet :=
      Θ'₁.subset_root B₀ (h1.theta1_sub (Θ₁.minBall_mem_ancestors _).1) hfx'_B0
    let B₁ := Θ'₁.minBallOfFinite hfin1' (f' x) hfx'
    have hd2 : dist (f'' x) (f' x) < ε₂ * distToBoundary (f' x) B₁ := h2.etm3 hfin1' x hx' hfx'
    have hB1_sub : B₁.toSet ⊆ B₀.toSet :=
      Θ'₁.minBall_subset_of_mem_ancestors _
        ⟨h1.theta1_sub (Θ₁.minBall_mem_ancestors _).1, hfx'_B0⟩
    have hdb_le1 : distToBoundary (f' x) B₁ ≤ distToBoundary (f' x) B₀ :=
      distToBoundary_mono (Θ'₁.minBall_mem_ancestors _).2 hB1_sub
    have habs := abs_distToBoundary_sub_le (f' x) (f x) B₀
    have hdb_le2 : distToBoundary (f' x) B₀ ≤ distToBoundary (f x) B₀ + dist (f' x) (f x) := by
      linarith [(abs_le.mp habs).2]
    have hdb_lt : distToBoundary (f' x) B₁ < (1 + ε₁) * distToBoundary (f x) B₀ := by
      linarith
    have htri := dist_triangle (f'' x) (f' x) (f x)
    have h2_lt : dist (f'' x) (f' x) < ε₂ * ((1 + ε₁) * distToBoundary (f x) B₀) :=
      hd2.trans (mul_lt_mul_of_pos_left hdb_lt hε2_pos)
    calc dist (f'' x) (f x)
        ≤ dist (f'' x) (f' x) + dist (f' x) (f x) := htri
      _ < ε₂ * ((1 + ε₁) * distToBoundary (f x) B₀) + ε₁ * distToBoundary (f x) B₀ := by linarith
      _ = (ε₁ + ε₂ + ε₁ * ε₂) * distToBoundary (f x) B₀ := by ring
      _ ≤ ε * distToBoundary (f x) B₀ := mul_le_mul_of_nonneg_right hε_sum hd0_pos.le

private lemma dist_mkPlane_horiz (a b : ℝ) :
    dist (mkPlane a 0) (mkPlane b 0) = |a - b| := by
  rw [dist_eq_norm]
  have h0 : (mkPlane a 0 - mkPlane b 0) 0 = a - b := by simp
  have h1 : (mkPlane a 0 - mkPlane b 0) 1 = 0 := by simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Open ball tree consisting of a single root ball `B₀`. -/
noncomputable def singletonBallTree (B₀ : OpenBall) : OpenBallTree where
  balls := {B₀}
  root := B₀
  root_mem := Set.mem_singleton B₀
  subset_root _ hB := by rw [Set.mem_singleton_iff.mp hB]
  disjoint_frontier B₁ h1 B₂ h2 _ := by
    rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]
  finite_diam_ge _ _ := (Set.finite_singleton B₀).subset (Set.sep_subset _ _)

/-- **Erratum counterexample for literal `(etm3)` boundary escape (`DTLR2.tex:842`,
`arXiv:2611.12499`)**: with `f` and `f_tilde` swapped as
`distToBoundary (f x) B > (1 - ε) * distToBoundary (f_tilde x) B`, the literal inequality holds
even when `f_tilde x` reaches `frontier B₀.toSet` (`f_tilde x ∉ Θ.root.toSet`). -/
theorem erratum_etm3_literal_escape :
    let B₀ : OpenBall := ⟨mkPlane 0 0, 1, one_pos⟩
    let Θ : OpenBallTree := singletonBallTree B₀
    let ε : ℝ := 3 / 4
    let f : Plane → Plane := id
    let f_tilde : Plane → Plane := fun _ ↦ mkPlane 1 0
    let x : Plane := mkPlane (1 / 2) 0
    let hfin : Θ.balls.Finite := Set.finite_singleton B₀
    x ∈ Θ.root.toSet ∧ ∃ (hfx : f x ∈ Θ.root.toSet),
      dist (f_tilde x) (f x) < ε ∧
      (1 - ε) * distToBoundary (f_tilde x) (Θ.minBallOfFinite hfin (f x) hfx) <
        distToBoundary (f x) (Θ.minBallOfFinite hfin (f x) hfx) ∧
      f_tilde x ∉ Θ.root.toSet := by
  intro B₀ Θ ε f f_tilde x hfin
  have hx : x ∈ Θ.root.toSet := by
    change x ∈ B₀.toSet
    rw [OpenBall.mem_toSet]; simp only [B₀, x, dist_mkPlane_horiz]; norm_num
  refine ⟨hx, hx, ?_, ?_, ?_⟩
  · simp only [f_tilde, f, id_eq, x, ε, dist_mkPlane_horiz]; norm_num
  · have hmin : Θ.minBallOfFinite hfin (f x) hx = B₀ := by
      rw [OpenBallTree.minBallOfFinite_eq_minBall]
      exact Set.mem_singleton_iff.mp (Θ.minBall_mem_ancestors _).1
    rw [hmin]
    simp only [distToBoundary_def, f_tilde, f, id_eq, x, B₀, ε, dist_mkPlane_horiz]
    norm_num
  · change f_tilde x ∉ B₀.toSet
    rw [OpenBall.mem_toSet]; simp only [B₀, f_tilde, dist_mkPlane_horiz]; norm_num

/-- **Erratum counterexample for literal `(etm3)` inward movement (`DTLR2.tex:842`,
`arXiv:2611.12499`)**: even when `f_tilde x` satisfies the intended inequality
`(1 - ε) * distToBoundary (f x) B < distToBoundary (f_tilde x) B` (and
`dist (f_tilde x) (f x) < ε`),
the literal swapped inequality `(1 - ε) * distToBoundary (f_tilde x) B < distToBoundary (f x) B`
can fail when `f_tilde x` moves closer to the center. -/
theorem erratum_etm3_literal_inward :
    let B₀ : OpenBall := ⟨mkPlane 0 0, 1, one_pos⟩
    let Θ : OpenBallTree := singletonBallTree B₀
    let ε : ℝ := 1 / 2
    let f : Plane → Plane := fun _ ↦ mkPlane (7 / 10) 0
    let f_tilde : Plane → Plane := fun _ ↦ mkPlane (1 / 4) 0
    let x : Plane := mkPlane 0 0
    let hfin : Θ.balls.Finite := Set.finite_singleton B₀
    x ∈ Θ.root.toSet ∧ ∃ (hfx : f x ∈ Θ.root.toSet),
      f_tilde x ∈ Θ.root.toSet ∧
      dist (f_tilde x) (f x) < ε ∧
      (1 - ε) * distToBoundary (f x) (Θ.minBallOfFinite hfin (f x) hfx) <
        distToBoundary (f_tilde x) (Θ.minBallOfFinite hfin (f x) hfx) ∧
      ¬ ((1 - ε) * distToBoundary (f_tilde x) (Θ.minBallOfFinite hfin (f x) hfx) <
        distToBoundary (f x) (Θ.minBallOfFinite hfin (f x) hfx)) := by
  intro B₀ Θ ε f f_tilde x hfin
  have hx : x ∈ Θ.root.toSet := by
    change x ∈ B₀.toSet; rw [OpenBall.mem_toSet]; simp only [B₀, x, dist_mkPlane_horiz]; norm_num
  have hfx : f x ∈ Θ.root.toSet := by
    change f x ∈ B₀.toSet; rw [OpenBall.mem_toSet]; simp only [B₀, f, dist_mkPlane_horiz]; norm_num
  have hmin : Θ.minBallOfFinite hfin (f x) hfx = B₀ := by
    rw [OpenBallTree.minBallOfFinite_eq_minBall]
    exact Set.mem_singleton_iff.mp (Θ.minBall_mem_ancestors _).1
  refine ⟨hx, hfx, ?_, ?_, ?_, ?_⟩
  · change f_tilde x ∈ B₀.toSet
    rw [OpenBall.mem_toSet]; simp only [B₀, f_tilde, dist_mkPlane_horiz]; norm_num
  · simp only [f_tilde, f, ε, dist_mkPlane_horiz]; norm_num
  · rw [hmin]; simp only [distToBoundary_def, f, f_tilde, B₀, ε, dist_mkPlane_horiz]; norm_num
  · rw [hmin]; simp only [distToBoundary_def, f, f_tilde, B₀, ε, dist_mkPlane_horiz]; norm_num

/-- **Erratum counterexample for reversed extension direction in `Lemma \ref{next}`
(`DTLR2.tex:854–857`, `arXiv:2611.12499`)**: whenever `Θtilde` strictly extends `Θ` by at least
one new ball, `Θ` cannot be an extension of `Θtilde` because `Θtilde.balls ⊆ Θ.balls` fails. -/
theorem erratum_next_direction (Θ Θtilde : OpenBallTree)
    (hnew : ∃ B ∈ Θtilde.balls, B ∉ Θ.balls) : ¬ (Θtilde.balls ⊆ Θ.balls) := by
  rintro hsub; obtain ⟨B, hB, hnB⟩ := hnew; exact hnB (hsub hB)

end Definitions

section SimultaneousAddBranches

private lemma exists_distinct_attaching_points
    {Φ : SegmentTree} {Θ : OpenBallTree} {ι : AxisSegment → OpenBall}
    (hΦ : Φ.branches.Finite) (hΘ : Θ.balls.Finite) (hemb : IsEmbedded Φ Θ ι)
    {M : ℕ} (b : Fin M → AxisSegment) (B : Fin M → OpenBall)
    (hb : ∀ m, b m ∈ Φ.branches) (avoidSet : Fin M → Set Plane)
    (havoid_inf : ∀ m, (((b m).toSet ∩ (B m).toSet) \ avoidSet m).Infinite) :
    ∃ ystar : Fin M → Plane,
      Function.Injective ystar ∧
      ∀ m : Fin M,
        let subBalls : Set OpenBall := {B' ∈ Θ.balls | closure B'.toSet ⊂ (ι (b m)).toSet}
        let otherBranches : Set AxisSegment := {b' ∈ Φ.branches | b' ≠ b m}
        let K := (⋃ B' ∈ subBalls, closure B'.toSet) ∪ ⋃ b' ∈ otherBranches, b'.toSet
        ystar m ∈ (b m).toSet ∧ ystar m ∈ (B m).toSet ∧
          ystar m ∉ K ∧ ystar m ∉ avoidSet m ∧ ystar m ∉ (b m).endpoints := by
  classical
  have hstep : ∀ (k : ℕ) (hk : k ≤ M), ∃ y : Fin k → Plane, Function.Injective y ∧
      ∀ j : Fin k,
        let m : Fin M := ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩
        let subBalls : Set OpenBall := {B' ∈ Θ.balls | closure B'.toSet ⊂ (ι (b m)).toSet}
        let otherBranches : Set AxisSegment := {b' ∈ Φ.branches | b' ≠ b m}
        let K := (⋃ B' ∈ subBalls, closure B'.toSet) ∪ ⋃ b' ∈ otherBranches, b'.toSet
        y j ∈ (b m).toSet ∧ y j ∈ (B m).toSet ∧
          y j ∉ K ∧ y j ∉ avoidSet m ∧ y j ∉ (b m).endpoints := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun a _ ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ k ih =>
      intro hk
      obtain ⟨yprev, hinj_prev, hprev⟩ := ih (Nat.le_of_succ_le hk)
      let m : Fin M := ⟨k, hk⟩
      let subBalls : Set OpenBall := {B' ∈ Θ.balls | closure B'.toSet ⊂ (ι (b m)).toSet}
      let otherBranches : Set AxisSegment := {b' ∈ Φ.branches | b' ≠ b m}
      let K := (⋃ B' ∈ subBalls, closure B'.toSet) ∪ ⋃ b' ∈ otherBranches, b'.toSet
      have hB'_disj_b : ∀ B' ∈ subBalls, Disjoint B'.toSet (b m).toSet := by
        intro B' ⟨hB'Θ, hB'ss⟩
        rw [Set.disjoint_left]
        intro z hzB' hzb
        have hcl := (b m).mem_toSet_diff_endpoints_closure hzb
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp B'.isOpen_toSet z hzB'
        obtain ⟨y, ⟨hyb, hyend⟩, hyd⟩ := Metric.mem_closure_iff.mp hcl ε hε
        rw [dist_comm] at hyd
        have hyB' : y ∈ B'.toSet := hball (Metric.mem_ball.mpr hyd)
        have hyim : y ∈ Φ.im := SegmentTree.mem_im_iff.mpr ⟨b m, hb m, hyb⟩
        have hmin : Θ.minBall y (hemb.im_subset hyim) = ι (b m) := by
          rw [hemb.commutes y hyim, Φ.branchAt_eq_of_not_endpoints (hb m) hyb hyend]
        have hsub : (ι (b m)).toSet ⊆ B'.toSet := by
          rw [← hmin]; exact Θ.minBall_subset_of_mem_ancestors (hemb.im_subset hyim) ⟨hB'Θ, hyB'⟩
        exact hB'ss.2 (hsub.trans subset_closure)
      have hbad_fin : (((b m).toSet ∩ K) ∪ (b m).endpoints ∪
          (Finset.univ.image yprev : Set Plane)).Finite := by
        have hK1 : ((b m).toSet ∩ ⋃ B' ∈ subBalls, closure B'.toSet).Finite := by
          rw [Set.inter_iUnion₂]
          refine (hΘ.subset fun B' hB' ↦ (Set.mem_sep_iff.mp hB').1).biUnion fun B' hB' ↦ ?_
          refine ((b m).inter_frontier_ball_finite B').subset fun z ⟨hzb, hzcl⟩ ↦ ?_
          refine ⟨hzb, hzcl, fun hzint ↦ ?_⟩
          rw [B'.isOpen_toSet.interior_eq] at hzint
          exact Set.disjoint_left.mp (hB'_disj_b B' hB') hzint hzb
        have hK2 : ((b m).toSet ∩ ⋃ b' ∈ otherBranches, b'.toSet).Finite := by
          rw [Set.inter_iUnion₂]
          refine (hΦ.subset fun b' hb' ↦ (Set.mem_sep_iff.mp hb').1).biUnion
            fun b' ⟨hb'Φ, hb'ne⟩ ↦ ?_
          by_cases hne : ((b m).toSet ∩ b'.toSet).Nonempty
          · obtain ⟨y, hy_eq, _⟩ := Φ.seg2 (b m) (hb m) b' hb'Φ hb'ne.symm hne
            rw [hy_eq]; exact Set.finite_singleton y
          · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
        have hK : ((b m).toSet ∩ K).Finite := by
          dsimp only [K]; rw [Set.inter_union_distrib_left]; exact hK1.union hK2
        exact (hK.union ((Set.finite_singleton (b m).p2).insert (b m).p1)).union
          (Finset.finite_toSet _)
      obtain ⟨yk, ⟨hyk_in, hyk_not_av⟩, hyk_not⟩ := ((havoid_inf m).sdiff hbad_fin).nonempty
      simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, not_or] at hyk_not
      let ynew : Fin (k + 1) → Plane := fun j ↦
        if hj : j.1 < k then yprev ⟨j.1, hj⟩ else yk
      refine ⟨ynew, ?_, fun j ↦ ?_⟩
      · intro j₁ j₂ heq
        by_cases h1 : j₁.1 < k <;> by_cases h2 : j₂.1 < k
        · simp only [ynew, h1, h2, ↓reduceDIte] at heq
          have hval : (⟨j₁.1, h1⟩ : Fin k).1 = (⟨j₂.1, h2⟩ : Fin k).1 :=
            congrArg Fin.val (hinj_prev heq)
          exact Fin.ext hval
        · simp only [ynew, h1, h2, ↓reduceDIte] at heq
          exfalso; exact hyk_not.2 ⟨⟨j₁.1, h1⟩, heq⟩
        · simp only [ynew, h1, h2, ↓reduceDIte] at heq
          exfalso; exact hyk_not.2 ⟨⟨j₂.1, h2⟩, heq.symm⟩
        · exact Fin.ext (by omega)
      · by_cases hj : j.1 < k
        · dsimp only [ynew]; split_ifs
          exact hprev ⟨j.1, hj⟩
        · have hjk : j.1 = k := by omega
          have hm_eq : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin M) = m := Fin.ext hjk
          dsimp only [ynew]; split_ifs
          rw [hm_eq]
          exact ⟨hyk_in.1, hyk_in.2, fun hk_mem ↦ hyk_not.1.1 ⟨hyk_in.1, hk_mem⟩,
            hyk_not_av, hyk_not.1.2⟩
  exact hstep M le_rfl

/-- Simultaneous finite extension of `exists_addBranch` avoiding closed sets `avoidSet`
(`DTLR2.tex:873–886`). -/
theorem exists_addBranches_fin_avoiding
    {Φ : SegmentTree} {Θ : OpenBallTree} {ι : AxisSegment → OpenBall}
    (hΦ : Φ.branches.Finite) (hΘ : Θ.balls.Finite)
    (hemb : IsEmbedded Φ Θ ι) (hinj : Set.InjOn ι Φ.branches)
    {M : ℕ} (b : Fin M → AxisSegment) (B : Fin M → OpenBall)
    (hb : ∀ m, b m ∈ Φ.branches)
    (avoidSet : Fin M → Set Plane) (havoid_closed : ∀ m, IsClosed (avoidSet m))
    (havoid_inf : ∀ m, (((b m).toSet ∩ (B m).toSet) \ avoidSet m).Infinite)
    (rmax : Fin M → Plane → ℝ) (hrmax : ∀ m y, 0 < rmax m y) :
    ∃ (Bstar : Fin M → OpenBall) (bstar : Fin M → AxisSegment) (ystar : Fin M → Plane)
      (Φ' : SegmentTree) (Θ' : OpenBallTree) (ι' : AxisSegment → OpenBall),
      (∀ m, Bstar m ∉ Θ.balls) ∧
      (∀ m, bstar m ∉ Φ.branches) ∧
      Function.Injective Bstar ∧
      Function.Injective bstar ∧
      (∀ m m', m ≠ m' →
        Disjoint (Metric.ball (Bstar m).center (3 * (Bstar m).radius))
          (Metric.ball (Bstar m').center (3 * (Bstar m').radius))) ∧
      (∀ m, (Bstar m).radius ≤ rmax m (ystar m)) ∧
      (∀ m, closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)) ⊆
        ((B m).toSet \ avoidSet m) ∩ (ι (b m)).toSet) ∧
      (∀ m, dist (Bstar m).center (ystar m) = (Bstar m).radius) ∧
      (∀ m, (bstar m).toSet ⊆ closure (Bstar m).toSet) ∧
      (∀ m, (bstar m).toSet \ {ystar m} ⊆ (Bstar m).toSet) ∧
      (∀ m, AttachRel (bstar m) (b m)) ∧
      (∀ m, (bstar m).toSet ∩ (b m).toSet = {ystar m}) ∧
      (∀ m, ystar m ∈ (bstar m).endpoints ∧ ystar m ∉ (b m).endpoints) ∧
      (∀ m, (Bstar m).center ∈ (bstar m).endpoints) ∧
      (∀ m, Disjoint (Bstar m).toSet Φ.im) ∧
      (∀ m, ∀ B' ∈ Θ.balls,
        (ι (b m)).toSet ⊆ B'.toSet ∨
          Disjoint (closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)))
            (closure B'.toSet)) ∧
      Φ'.root = Φ.root ∧
      Φ'.branches = Φ.branches ∪ Set.range bstar ∧
      Θ'.root = Θ.root ∧
      Θ'.balls = Θ.balls ∪ Set.range Bstar ∧
      (∀ br ∈ Φ.branches, ι' br = ι br) ∧
      (∀ m, ι' (bstar m) = Bstar m) ∧
      IsEmbedded Φ' Θ' ι' ∧
      Set.InjOn ι' Φ'.branches := by
  classical
  obtain ⟨ystar, hystar_inj, hystar_spec⟩ :=
    exists_distinct_attaching_points hΦ hΘ hemb b B hb avoidSet havoid_inf
  let subBalls (m : Fin M) :=
    hΘ.toFinset.filter (fun B' ↦ closure B'.toSet ⊂ (ι (b m)).toSet)
  let otherBranches (m : Fin M) := hΦ.toFinset.filter (fun b' ↦ b' ≠ b m)
  let K (m : Fin M) : Set Plane :=
    (⋃ B' ∈ subBalls m, closure B'.toSet) ∪ ⋃ b' ∈ otherBranches m, b'.toSet
  have hK_closed : ∀ m, IsClosed (K m) := fun m ↦ by
    refine IsClosed.union ?_ ?_
    · exact (subBalls m).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    · exact (otherBranches m).finite_toSet.isClosed_biUnion fun b' _ ↦ b'.isClosed_toSet
  let A (m : Fin M) : Set Plane := (B m).toSet \ (K m ∪ avoidSet m)
  have hU_open : ∀ m, IsOpen (A m ∩ (ι (b m)).toSet) := fun m ↦
    ((B m).isOpen_toSet.sdiff ((hK_closed m).union (havoid_closed m))).inter (ι (b m)).isOpen_toSet
  have hystar_U : ∀ m, ystar m ∈ A m ∩ (ι (b m)).toSet := fun m ↦ by
    have hs := hystar_spec m
    have hnotK : ystar m ∉ K m := by
      intro hmem; apply hs.2.2.1
      rcases hmem with h1 | h2
      · left; obtain ⟨B', hB', hz⟩ := Set.mem_iUnion₂.mp h1
        rw [Finset.mem_filter, hΘ.mem_toFinset] at hB'
        exact Set.mem_iUnion₂.mpr ⟨B', hB', hz⟩
      · right; obtain ⟨b', hb', hz⟩ := Set.mem_iUnion₂.mp h2
        rw [Finset.mem_filter, hΦ.mem_toFinset] at hb'
        exact Set.mem_iUnion₂.mpr ⟨b', hb', hz⟩
    exact ⟨⟨hs.2.1, fun h ↦ h.elim hnotK hs.2.2.2.1⟩,
      hemb.diff_endpoints_subset_iota (hb m) ⟨hs.1, hs.2.2.2.2⟩⟩
  have hdelta_ex : ∀ m, ∃ δ > 0, Metric.ball (ystar m) δ ⊆ A m ∩ (ι (b m)).toSet :=
    fun m ↦ Metric.isOpen_iff.mp (hU_open m) (ystar m) (hystar_U m)
  let sep (m : Fin M) : ℝ :=
    let others := Finset.univ.filter (fun m' : Fin M ↦ m' ≠ m)
    if hne : others.Nonempty then
      (others.inf' hne (fun m' ↦ dist (ystar m) (ystar m'))) / 3
    else 1
  have hsep_pos : ∀ m, 0 < sep m := fun m ↦ by
    dsimp only [sep]; split_ifs with hne
    · refine div_pos ?_ (by norm_num)
      rw [Finset.lt_inf'_iff]; intro m' hm'
      exact dist_pos.mpr (fun heq ↦ (Finset.mem_filter.mp hm').2 (hystar_inj heq).symm)
    · exact one_pos
  let δ (m : Fin M) : ℝ := min ((hdelta_ex m).choose) (sep m)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ lt_min (hdelta_ex m).choose_spec.1 (hsep_pos m)
  have hδ_sub : ∀ m, Metric.ball (ystar m) (δ m) ⊆ A m ∩ (ι (b m)).toSet := fun m ↦
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hdelta_ex m).choose_spec.2
  have hδ_sep : ∀ m m', m ≠ m' → δ m ≤ dist (ystar m) (ystar m') / 3 := fun m m' hne ↦ by
    refine (min_le_right _ _).trans ?_
    dsimp only [sep]
    have hm' : m' ∈ Finset.univ.filter (fun j : Fin M ↦ j ≠ m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
    split_ifs with hne2
    · exact div_le_div_of_nonneg_right (Finset.inf'_le _ hm') (by norm_num)
    · exact False.elim (hne2 ⟨m', hm'⟩)
  let r (m : Fin M) : ℝ := min (δ m / 12) (rmax m (ystar m))
  have hr_pos : ∀ m, 0 < r m := fun m ↦
    lt_min (div_pos (hδ_pos m) (by norm_num)) (hrmax m (ystar m))
  have hr_le_rmax : ∀ m, r m ≤ rmax m (ystar m) := fun m ↦ min_le_right _ _
  have hr_12 : ∀ m, 12 * r m ≤ δ m := fun m ↦ by
    linarith [min_le_left (δ m / 12) (rmax m (ystar m))]
  let Bstar (m : Fin M) : OpenBall :=
    if (b m).isHoriz then
      { center := mkPlane (ystar m 0) ((b m).fixed + r m), radius := r m, radius_pos := hr_pos m }
    else
      { center := mkPlane ((b m).fixed + r m) (ystar m 1), radius := r m, radius_pos := hr_pos m }
  let bstar (m : Fin M) : AxisSegment :=
    if (b m).isHoriz then
      { isHoriz := false, fixed := ystar m 0, lo := (b m).fixed, hi := (b m).fixed + r m,
        lo_lt_hi := lt_add_of_pos_right _ (hr_pos m) }
    else
      { isHoriz := true, fixed := ystar m 1, lo := (b m).fixed, hi := (b m).fixed + r m,
        lo_lt_hi := lt_add_of_pos_right _ (hr_pos m) }
  have hBstar_radius : ∀ m, (Bstar m).radius = r m := fun m ↦ by
    dsimp only [Bstar]; split_ifs <;> rfl
  have hdist_center_ystar : ∀ m, dist (Bstar m).center (ystar m) = r m := fun m ↦ by
    have hs := (hystar_spec m).1
    cases hh : (b m).isHoriz
    · rw [(b m).mem_toSet_of_vert hh] at hs
      dsimp only [Bstar]; rw [hh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : mkPlane ((b m).fixed + r m) (ystar m 1) 0 - ystar m 0 = r m := by
        simp [hs.1]
      have h1 : mkPlane ((b m).fixed + r m) (ystar m 1) 1 - ystar m 1 = 0 := by simp
      simp only [PiLp.sub_apply, h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      exact Real.sqrt_sq (hr_pos m).le
    · rw [(b m).mem_toSet_of_horiz hh] at hs
      dsimp only [Bstar]; rw [hh]
      simp only [↓reduceIte]
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : mkPlane (ystar m 0) ((b m).fixed + r m) 0 - ystar m 0 = 0 := by simp
      have h1 : mkPlane (ystar m 0) ((b m).fixed + r m) 1 - ystar m 1 = r m := by
        simp [hs.1]
      simp only [PiLp.sub_apply, h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      exact Real.sqrt_sq (hr_pos m).le
  have hcl_2Bstar_sub_delta : ∀ m,
      closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)) ⊆
        Metric.ball (ystar m) (δ m / 2) := fun m z hz ↦ by
    rw [closure_ball _ (mul_pos (by norm_num : (0 : ℝ) < 3) (Bstar m).radius_pos).ne',
      Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    have htri := dist_triangle z (Bstar m).center (ystar m)
    rw [hdist_center_ystar m] at htri
    rw [hBstar_radius m] at hz
    linarith [hr_12 m, hr_pos m]
  have hcl_2Bstar_sub_U : ∀ m,
      closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)) ⊆
        A m ∩ (ι (b m)).toSet := fun m ↦
    (hcl_2Bstar_sub_delta m).trans
      ((Metric.ball_subset_ball (by linarith [hδ_pos m])).trans (hδ_sub m))
  have hcl_Bstar_sub_U : ∀ m, closure (Bstar m).toSet ⊆ A m ∩ (ι (b m)).toSet := fun m ↦
    (closure_mono (OpenBall.toSet_def (Bstar m) ▸ Metric.ball_subset_ball
      (by linarith [(Bstar m).radius_pos]))).trans (hcl_2Bstar_sub_U m)
  have h2Bstar_disj : ∀ m m', m ≠ m' →
      Disjoint (Metric.ball (Bstar m).center (3 * (Bstar m).radius))
        (Metric.ball (Bstar m').center (3 * (Bstar m').radius)) := by
    intro m m' hne
    rw [Set.disjoint_left]; intro z hz1 hz2
    have h1 := Metric.mem_ball.mp ((hcl_2Bstar_sub_delta m) (subset_closure hz1))
    have h2 := Metric.mem_ball.mp ((hcl_2Bstar_sub_delta m') (subset_closure hz2))
    have htri := dist_triangle (ystar m) z (ystar m')
    rw [dist_comm (ystar m) z] at htri
    have hs1 := hδ_sep m m' hne
    have hs2 := hδ_sep m' m hne.symm
    rw [dist_comm (ystar m') (ystar m)] at hs2
    have hpos : 0 < dist (ystar m) (ystar m') := dist_pos.mpr (fun heq ↦ hne (hystar_inj heq))
    linarith [hδ_pos m, hδ_pos m']
  have hcl_2Bstar_disj : ∀ m m', m ≠ m' →
      Disjoint (closure (Bstar m).toSet) (closure (Bstar m').toSet) := by
    intro m m' hne
    rw [Set.disjoint_left]; intro z hz1 hz2
    have hm1 : z ∈ Metric.ball (Bstar m).center (3 * (Bstar m).radius) := by
      rw [(Bstar m).closure_toSet, Metric.mem_closedBall] at hz1
      rw [Metric.mem_ball]; linarith [(Bstar m).radius_pos]
    have hm2 : z ∈ Metric.ball (Bstar m').center (3 * (Bstar m').radius) := by
      rw [(Bstar m').closure_toSet, Metric.mem_closedBall] at hz2
      rw [Metric.mem_ball]; linarith [(Bstar m').radius_pos]
    exact Set.disjoint_left.mp (h2Bstar_disj m m' hne) hm1 hm2
  have hbstar_sub_cl : ∀ m, (bstar m).toSet ⊆ closure (Bstar m).toSet := fun m z hz ↦ by
    rw [(Bstar m).closure_toSet, Metric.mem_closedBall]
    cases hh : (b m).isHoriz
    · dsimp only [bstar] at hz; rw [hh] at hz
      simp only [Bool.false_eq_true, ↓reduceIte] at hz
      rw [AxisSegment.mem_toSet_of_horiz (b := ⟨true, ystar m 1, (b m).fixed, (b m).fixed + r m,
        by linarith [hr_pos m]⟩) rfl] at hz
      dsimp only [Bstar]; rw [hh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsq : dist z (mkPlane ((b m).fixed + r m) (ystar m 1)) ^ 2 ≤ r m ^ 2 := by
        rw [dist_sq_plane, hz.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, add_zero]
        nlinarith [hz.2.1, hz.2.2, hr_pos m]
      nlinarith [dist_nonneg (x := z) (y := mkPlane ((b m).fixed + r m) (ystar m 1)), hr_pos m]
    · dsimp only [bstar] at hz; rw [hh] at hz
      simp only [↓reduceIte] at hz
      rw [AxisSegment.mem_toSet_of_vert (b := ⟨false, ystar m 0, (b m).fixed, (b m).fixed + r m,
        by linarith [hr_pos m]⟩) rfl] at hz
      dsimp only [Bstar]; rw [hh]
      simp only [↓reduceIte]
      have hsq : dist z (mkPlane (ystar m 0) ((b m).fixed + r m)) ^ 2 ≤ r m ^ 2 := by
        rw [dist_sq_plane, hz.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, zero_add]
        nlinarith [hz.2.1, hz.2.2, hr_pos m]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (ystar m 0) ((b m).fixed + r m)), hr_pos m]
  have hbstar_diff_sub_Bstar : ∀ m, (bstar m).toSet \ {ystar m} ⊆ (Bstar m).toSet := by
    intro m z ⟨hz, hzne⟩
    have hs := (hystar_spec m).1
    rw [OpenBall.mem_toSet]
    cases hh : (b m).isHoriz
    · rw [(b m).mem_toSet_of_vert hh] at hs
      dsimp only [Bstar, bstar] at hz ⊢; rw [hh] at hz ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢
      have hz' := (AxisSegment.mem_toSet_of_horiz (b := ⟨true, ystar m 1, (b m).fixed,
        (b m).fixed + r m, by linarith [hr_pos m]⟩) rfl).mp hz
      have hz0_gt : (b m).fixed < z 0 := by
        rcases eq_or_lt_of_le hz'.2.1 with h0 | h0
        · exfalso; apply hzne
          exact PiLp.ext fun i ↦ match i with | 0 => by rw [← h0, hs.1] | 1 => hz'.1
        · exact h0
      have hsq : dist z (mkPlane ((b m).fixed + r m) (ystar m 1)) ^ 2 < r m ^ 2 := by
        rw [dist_sq_plane, hz'.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, add_zero]
        nlinarith [hz0_gt, hz'.2.2, hr_pos m]
      nlinarith [dist_nonneg (x := z) (y := mkPlane ((b m).fixed + r m) (ystar m 1)), hr_pos m]
    · rw [(b m).mem_toSet_of_horiz hh] at hs
      dsimp only [Bstar, bstar] at hz ⊢; rw [hh] at hz ⊢
      simp only [↓reduceIte] at hz ⊢
      have hz' := (AxisSegment.mem_toSet_of_vert (b := ⟨false, ystar m 0, (b m).fixed,
        (b m).fixed + r m, by linarith [hr_pos m]⟩) rfl).mp hz
      have hz1_gt : (b m).fixed < z 1 := by
        rcases eq_or_lt_of_le hz'.2.1 with h1 | h1
        · exfalso; apply hzne
          exact PiLp.ext fun i ↦ match i with | 0 => hz'.1 | 1 => by rw [← h1, hs.1]
        · exact h1
      have hsq : dist z (mkPlane (ystar m 0) ((b m).fixed + r m)) ^ 2 < r m ^ 2 := by
        rw [dist_sq_plane, hz'.1]; simp only [mkPlane_zero, mkPlane_one, sub_self,
          zero_pow two_ne_zero, zero_add]
        nlinarith [hz1_gt, hz'.2.2, hr_pos m]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (ystar m 0) ((b m).fixed + r m)), hr_pos m]
  have hbstar_inter_b : ∀ m, (bstar m).toSet ∩ (b m).toSet = {ystar m} := by
    intro m; ext z
    have hs := (hystar_spec m).1
    cases hh : (b m).isHoriz
    · rw [(b m).mem_toSet_of_vert hh] at hs
      rw [Set.mem_inter_iff, (b m).mem_toSet_of_vert hh]
      dsimp only [bstar]; rw [hh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [AxisSegment.mem_toSet_of_horiz (b := ⟨true, ystar m 1, (b m).fixed, (b m).fixed + r m,
        by linarith [hr_pos m]⟩) rfl]
      constructor
      · rintro ⟨⟨hz1, _, _⟩, hz0, _, _⟩
        exact PiLp.ext fun i ↦ match i with | 0 => hz0.trans hs.1.symm | 1 => hz1
      · rintro rfl
        exact ⟨⟨rfl, hs.1 ▸ le_rfl, by linarith [hs.1, hr_pos m]⟩, hs⟩
    · rw [(b m).mem_toSet_of_horiz hh] at hs
      rw [Set.mem_inter_iff, (b m).mem_toSet_of_horiz hh]
      dsimp only [bstar]; rw [hh]
      simp only [↓reduceIte]
      rw [AxisSegment.mem_toSet_of_vert (b := ⟨false, ystar m 0, (b m).fixed, (b m).fixed + r m,
        by linarith [hr_pos m]⟩) rfl]
      constructor
      · rintro ⟨⟨hz0, _, _⟩, hz1, _, _⟩
        exact PiLp.ext fun i ↦ match i with | 0 => hz0 | 1 => hz1.trans hs.1.symm
      · rintro rfl
        exact ⟨⟨rfl, hs.1 ▸ le_rfl, by linarith [hs.1, hr_pos m]⟩, hs⟩
  have hbstar_p1 : ∀ m, (bstar m).p1 = ystar m := fun m ↦ by
    have hs := (hystar_spec m).1
    cases hh : (b m).isHoriz
    · rw [(b m).mem_toSet_of_vert hh] at hs
      rw [AxisSegment.p1_def]
      have h1 : (bstar m).isHoriz = true := by dsimp only [bstar]; rw [hh]; simp
      have h2 : (bstar m).lo = (b m).fixed := by dsimp only [bstar]; rw [hh]; simp
      have h3 : (bstar m).fixed = ystar m 1 := by dsimp only [bstar]; rw [hh]; simp
      simp only [h1, ↓reduceIte, h2, h3]
      exact PiLp.ext fun i ↦ match i with | 0 => hs.1.symm | 1 => rfl
    · rw [(b m).mem_toSet_of_horiz hh] at hs
      rw [AxisSegment.p1_def]
      have h1 : (bstar m).isHoriz = false := by dsimp only [bstar]; rw [hh]; simp
      have h2 : (bstar m).fixed = ystar m 0 := by dsimp only [bstar]; rw [hh]; simp
      have h3 : (bstar m).lo = (b m).fixed := by dsimp only [bstar]; rw [hh]; simp
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
      exact PiLp.ext fun i ↦ match i with | 0 => rfl | 1 => hs.1.symm
  have hbstar_p2 : ∀ m, (bstar m).p2 = (Bstar m).center := fun m ↦ by
    cases hh : (b m).isHoriz
    · rw [AxisSegment.p2_def]
      have h1 : (bstar m).isHoriz = true := by dsimp only [bstar]; rw [hh]; simp
      have h2 : (bstar m).hi = (b m).fixed + r m := by dsimp only [bstar]; rw [hh]; simp
      have h3 : (bstar m).fixed = ystar m 1 := by dsimp only [bstar]; rw [hh]; simp
      simp only [h1, ↓reduceIte, h2, h3]
      dsimp only [Bstar]; rw [hh]; rfl
    · rw [AxisSegment.p2_def]
      have h1 : (bstar m).isHoriz = false := by dsimp only [bstar]; rw [hh]; simp
      have h2 : (bstar m).fixed = ystar m 0 := by dsimp only [bstar]; rw [hh]; simp
      have h3 : (bstar m).hi = (b m).fixed + r m := by dsimp only [bstar]; rw [hh]; simp
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
      dsimp only [Bstar]; rw [hh]; rfl
  have hBstar_center_mem_end : ∀ m, (Bstar m).center ∈ (bstar m).endpoints :=
    fun m ↦ Or.inr (hbstar_p2 m).symm
  have hystar_end_bstar : ∀ m, ystar m ∈ (bstar m).endpoints :=
    fun m ↦ Or.inl (hbstar_p1 m).symm
  have hBstar_disj_b : ∀ m, Disjoint (Bstar m).toSet (b m).toSet := fun m ↦ by
    rw [Set.disjoint_left]; intro z hzB hzb
    rw [OpenBall.mem_toSet] at hzB
    cases hh : (b m).isHoriz
    · rw [(b m).mem_toSet_of_vert hh] at hzb
      dsimp only [Bstar] at hzB; rw [hh] at hzB; simp only [Bool.false_eq_true, ↓reduceIte] at hzB
      have hsq : r m ^ 2 ≤ dist z (mkPlane ((b m).fixed + r m) (ystar m 1)) ^ 2 := by
        rw [dist_sq_plane, hzb.1]; simp only [mkPlane_zero, mkPlane_one]
        nlinarith [sq_nonneg (z 1 - ystar m 1)]
      nlinarith [dist_nonneg (x := z) (y := mkPlane ((b m).fixed + r m) (ystar m 1)), hr_pos m]
    · rw [(b m).mem_toSet_of_horiz hh] at hzb
      dsimp only [Bstar] at hzB; rw [hh] at hzB; simp only [↓reduceIte] at hzB
      have hsq : r m ^ 2 ≤ dist z (mkPlane (ystar m 0) ((b m).fixed + r m)) ^ 2 := by
        rw [dist_sq_plane, hzb.1]; simp only [mkPlane_zero, mkPlane_one]
        nlinarith [sq_nonneg (z 0 - ystar m 0)]
      nlinarith [dist_nonneg (x := z) (y := mkPlane (ystar m 0) ((b m).fixed + r m)), hr_pos m]
  have hBstar_disj_im : ∀ m, Disjoint (Bstar m).toSet Φ.im := fun m ↦ by
    rw [Set.disjoint_left]; intro z hzB hzim
    obtain ⟨b', hb', hzb'⟩ := SegmentTree.mem_im_iff.mp hzim
    by_cases hbb : b' = b m
    · subst hbb; exact Set.disjoint_left.mp (hBstar_disj_b m) hzB hzb'
    · have hzA : z ∈ A m := (hcl_Bstar_sub_U m (subset_closure hzB)).1
      apply hzA.2; left; right
      exact Set.mem_iUnion₂.mpr ⟨b', Finset.mem_filter.mpr ⟨hΦ.mem_toFinset.mpr hb', hbb⟩, hzb'⟩
  have hbstar_disj_other : ∀ m, ∀ b' ∈ Φ.branches, b' ≠ b m →
      Disjoint (bstar m).toSet b'.toSet := fun m b' hb' hne ↦ by
    rw [Set.disjoint_left]; intro z hzbstar hzb'
    have hzA : z ∈ A m := (hcl_Bstar_sub_U m (hbstar_sub_cl m hzbstar)).1
    apply hzA.2; left; right
    exact Set.mem_iUnion₂.mpr ⟨b', Finset.mem_filter.mpr ⟨hΦ.mem_toFinset.mpr hb', hne⟩, hzb'⟩
  have hBstar_cond_3 : ∀ m, ∀ B' ∈ Θ.balls,
      (ι (b m)).toSet ⊆ B'.toSet ∨
        Disjoint (closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)))
          (closure B'.toSet) := by
    intro m B' hB'
    by_cases hEq : B' = ι (b m)
    · subst hEq; left; exact Set.Subset.rfl
    · by_cases hinter_ib : ((ι (b m)).toSet ∩ B'.toSet).Nonempty
      · rcases Θ.ancestors_total
            ⟨hemb.iota_mem_balls (hb m), hinter_ib.choose_spec.1⟩
            ⟨hB', hinter_ib.choose_spec.2⟩ with hsub | hsub
        · left; exact hsub
        · right
          have hcl := Θ.closure_subset_of_ssubset hB' (hemb.iota_mem_balls (hb m)) hEq hsub
          have hcl_ss : closure B'.toSet ⊂ (ι (b m)).toSet := by
            refine ⟨hcl, fun hsup ↦ ?_⟩
            have hclopen : IsClopen (ι (b m)).toSet :=
              ⟨(Set.Subset.antisymm hsup hcl).symm ▸ isClosed_closure, (ι (b m)).isOpen_toSet⟩
            rcases isClopen_iff.mp hclopen with hE | hU
            · exact (ι (b m)).nonempty_toSet.ne_empty hE
            · have hnot : (ι (b m)).center + (ι (b m)).radius • mkPlane 1 0 ∉
                  (ι (b m)).toSet := by
                rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
                  abs_of_pos (ι (b m)).radius_pos]
                exact lt_irrefl _
              exact hnot (hU ▸ Set.mem_univ _)
          have hB'_sub : B' ∈ subBalls m :=
            Finset.mem_filter.mpr ⟨hΘ.mem_toFinset.mpr hB', hcl_ss⟩
          rw [Set.disjoint_left]; intro z hz3B hzB'
          exact (hcl_2Bstar_sub_U m hz3B).1.2
            (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨B', hB'_sub, hzB'⟩)))
      · right
        have hdisj : Disjoint (ι (b m)).toSet B'.toSet :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinter_ib)
        rw [Set.disjoint_left]
        intro z hz3B hzB'
        have hz_ib : z ∈ (ι (b m)).toSet :=
          ((hcl_2Bstar_sub_U m).trans Set.inter_subset_right) hz3B
        obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp (ι (b m)).isOpen_toSet z hz_ib
        obtain ⟨w, hwB', hdw⟩ := Metric.mem_closure_iff.mp hzB' r' hr'
        rw [dist_comm] at hdw
        exact Set.disjoint_left.mp hdisj (hball' (Metric.mem_ball.mpr hdw)) hwB'
  have hBstar_cond : ∀ m, ∀ B' ∈ Θ.balls,
      closure (Bstar m).toSet ⊆ B'.toSet ∨ Disjoint (Bstar m).toSet B'.toSet := fun m B' hB' ↦
    (hBstar_cond_3 m B' hB').imp
      (fun h ↦ (closure_mono (OpenBall.toSet_def (Bstar m) ▸ Metric.ball_subset_ball
        (by linarith [(Bstar m).radius_pos]))).trans
        (((hcl_2Bstar_sub_U m).trans Set.inter_subset_right).trans h))
      (fun h ↦ h.mono (subset_closure.trans (closure_mono (OpenBall.toSet_def (Bstar m) ▸
        Metric.ball_subset_ball (by linarith [(Bstar m).radius_pos])))) subset_closure)
  have hBstar_not_mem : ∀ m, Bstar m ∉ Θ.balls := fun m hmem ↦ by
    rcases hBstar_cond m (Bstar m) hmem with hsub | hdisj
    · have hclopen : IsClopen (Bstar m).toSet :=
        ⟨(Set.Subset.antisymm subset_closure hsub) ▸ isClosed_closure, (Bstar m).isOpen_toSet⟩
      rcases isClopen_iff.mp hclopen with hE | hU
      · exact (Bstar m).nonempty_toSet.ne_empty hE
      · have hnot : (Bstar m).center + (Bstar m).radius • mkPlane 1 0 ∉ (Bstar m).toSet := by
          rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
            norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs, abs_of_pos (Bstar m).radius_pos]
          exact lt_irrefl _
        exact hnot (hU ▸ Set.mem_univ _)
    · exact Set.disjoint_left.mp hdisj (Bstar m).center_mem_toSet (Bstar m).center_mem_toSet
  have hbstar_not_mem : ∀ m, bstar m ∉ Φ.branches := fun m hmem ↦ by
    have hp2_ne : (bstar m).p2 ≠ ystar m :=
      fun hp2 ↦ (bstar m).p1_ne_p2 ((hbstar_p1 m).trans hp2.symm)
    have hp2_B : (bstar m).p2 ∈ (Bstar m).toSet :=
      hbstar_diff_sub_Bstar m ⟨(bstar m).p2_mem_toSet, hp2_ne⟩
    exact Set.disjoint_left.mp (hBstar_disj_im m) hp2_B
      (SegmentTree.mem_im_iff.mpr ⟨bstar m, hmem, (bstar m).p2_mem_toSet⟩)
  have hBstar_inj : Function.Injective Bstar := fun m m' heq ↦ by
    by_contra hne
    have hdisj := hcl_2Bstar_disj m m' hne
    refine Set.disjoint_left.mp hdisj (subset_closure (Bstar m).center_mem_toSet) ?_
    rw [heq]; exact subset_closure (Bstar m').center_mem_toSet
  have hbstar_inj : Function.Injective bstar := fun m m' heq ↦ by
    by_contra hne
    have hdisj := hcl_2Bstar_disj m m' hne
    have hm1 : (bstar m).p2 ∈ closure (Bstar m).toSet := hbstar_sub_cl m (bstar m).p2_mem_toSet
    have hm2 : (bstar m).p2 ∈ closure (Bstar m').toSet :=
      heq ▸ hbstar_sub_cl m' (bstar m').p2_mem_toSet
    exact Set.disjoint_left.mp hdisj hm1 hm2
  have hBstar_root_ss : ∀ m, (Bstar m).toSet ⊂ Θ.root.toSet := fun m ↦ by
    have hsub : (Bstar m).toSet ⊆ Θ.root.toSet :=
      subset_closure.trans (((hcl_Bstar_sub_U m).trans Set.inter_subset_right).trans
        (Θ.subset_root _ (hemb.iota_mem_balls (hb m))))
    refine ⟨hsub, fun hsup ↦ hBstar_not_mem m ?_⟩
    exact (OpenBall.toSet_inj (Set.Subset.antisymm hsub hsup)) ▸ Θ.root_mem
  have hatt : ∀ m, AttachRel (bstar m) (b m) := fun m ↦
    ⟨fun h ↦ hbstar_not_mem m (h ▸ hb m), ystar m, hystar_end_bstar m, (hystar_spec m).1⟩
  let ι' : AxisSegment → OpenBall := fun s ↦
    if h : ∃ m, bstar m = s then Bstar h.choose else ι s
  have hι'_old : ∀ br ∈ Φ.branches, ι' br = ι br := fun br hbr ↦ by
    dsimp only [ι']; split_ifs with h
    · exfalso; obtain ⟨m, rfl⟩ := h; exact hbstar_not_mem m hbr
    · rfl
  have hι'_new : ∀ m, ι' (bstar m) = Bstar m := fun m ↦ by
    dsimp only [ι']; split_ifs with h
    · exact congrArg Bstar (hbstar_inj h.choose_spec)
    · exfalso; exact h ⟨m, rfl⟩
  have hbuild : ∀ (k : ℕ) (hk : k ≤ M), ∃ (Φk : SegmentTree) (Θk : OpenBallTree),
      Φk.root = Φ.root ∧
      Φk.branches = Φ.branches ∪ {s | ∃ j : Fin k, bstar ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ = s} ∧
      Θk.root = Θ.root ∧
      Θk.balls = Θ.balls ∪ {B' | ∃ j : Fin k, Bstar ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ = B'} ∧
      IsEmbedded Φk Θk ι' ∧
      Set.InjOn ι' Φk.branches := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Φ, Θ, rfl, ?_, rfl, ?_, ?_, ?_⟩
      · ext s; simp
      · ext B'; simp
      · refine ⟨hemb.im_subset, fun y hy ↦ ?_, fun br hbr B' hB' hss ↦ ?_⟩
        · rw [hι'_old _ (Φ.branchAt_mem hy)]; exact hemb.commutes y hy
        · rw [hι'_old br hbr] at hss
          obtain ⟨b'', hb'', hbiota, hrel⟩ := hemb.lift_superset br hbr B' hB' hss
          exact ⟨b'', hb'', by rw [hι'_old _ hb'']; exact hbiota, hrel⟩
      · intro s₁ hs1 s₂ hs2 heq
        rw [hι'_old s₁ hs1, hι'_old s₂ hs2] at heq
        exact hinj hs1 hs2 heq
    | succ k ih =>
      intro hk
      obtain ⟨Φk, Θk, hΦk_root, hΦk_br, hΘk_root, hΘk_balls, hemb_k, hinj_k⟩ :=
        ih (Nat.le_of_succ_le hk)
      let m : Fin M := ⟨k, hk⟩
      have hBstar_m_cond : ∀ B' ∈ Θk.balls,
          closure (Bstar m).toSet ⊆ B'.toSet ∨
            Disjoint (closure (Bstar m).toSet) (closure B'.toSet) := by
        intro B' hB'
        rw [hΘk_balls, Set.mem_union] at hB'
        rcases hB' with hB' | ⟨j, rfl⟩
        · rcases hBstar_cond_3 m B' hB' with hsub | hdisj
          · left
            exact (closure_mono (OpenBall.toSet_def (Bstar m) ▸ Metric.ball_subset_ball
              (by linarith [(Bstar m).radius_pos]))).trans
              (((hcl_2Bstar_sub_U m).trans Set.inter_subset_right).trans hsub)
          · right
            exact hdisj.mono_left (closure_mono (OpenBall.toSet_def (Bstar m) ▸
              Metric.ball_subset_ball (by linarith [(Bstar m).radius_pos])))
        · right
          have hne : m ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := by
            intro h; have h1 := Fin.val_eq_of_eq h; have h2 := j.2; dsimp [m] at h1; omega
          exact hcl_2Bstar_disj m _ hne
      have hBstar_m_ss : (Bstar m).toSet ⊂ Θk.root.toSet := hΘk_root ▸ hBstar_root_ss m
      have hΘk_fin : Θk.balls.Finite := by
        rw [hΘk_balls]
        refine hΘ.union ((Set.finite_range (fun j : Fin k ↦
          Bstar ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩)).subset ?_)
        rintro B' ⟨j, rfl⟩; exact ⟨j, rfl⟩
      obtain ⟨Θk1, hΘk1_root, hΘk1_balls⟩ :=
        openBallTree_insert hΘk_fin hBstar_m_ss hBstar_m_cond
      have hbm_mem : b m ∈ Φk.branches := hΦk_br ▸ Or.inl (hb m)
      have hbstar_m_not_mem : bstar m ∉ Φk.branches := by
        rw [hΦk_br, Set.mem_union]; rintro (h | ⟨j, heq⟩)
        · exact hbstar_not_mem m h
        · have h1 := Fin.val_eq_of_eq (hbstar_inj heq); have h2 := j.2; dsimp [m] at h1; omega
      have hbstar_m_disj_other : ∀ b' ∈ Φk.branches, b' ≠ b m →
          Disjoint (bstar m).toSet b'.toSet := by
        intro b' hb' hne
        rw [hΦk_br, Set.mem_union] at hb'
        rcases hb' with hb' | ⟨j, rfl⟩
        · exact hbstar_disj_other m b' hb' hne
        · have hne' : m ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := by
            intro h; have h1 := Fin.val_eq_of_eq h; have h2 := j.2; dsimp [m] at h1; omega
          exact (hcl_2Bstar_disj m _ hne').mono (hbstar_sub_cl m) (hbstar_sub_cl _)
      obtain ⟨Φk1, hΦk1_root, hΦk1_br⟩ :=
        segmentTree_insert hbm_mem hbstar_m_not_mem (hbstar_inter_b m)
          ⟨hystar_end_bstar m, (hystar_spec m).2.2.2.2⟩ hbstar_m_disj_other
      have hΦk1_im : Φk1.im = Φk.im ∪ (bstar m).toSet := by
        ext y; simp only [SegmentTree.mem_im_iff, hΦk1_br, Set.mem_union, Set.mem_insert_iff]
        constructor
        · rintro ⟨br, rfl | hbr, hy⟩
          · exact Or.inr hy
          · exact Or.inl ⟨br, hbr, hy⟩
        · rintro (⟨br, hbr, hy⟩ | hy)
          · exact ⟨br, Or.inr hbr, hy⟩
          · exact ⟨bstar m, Or.inl rfl, hy⟩
      have hBstar_m_not_mem : Bstar m ∉ Θk.balls := by
        rw [hΘk_balls, Set.mem_union]; rintro (h | ⟨j, heq⟩)
        · exact hBstar_not_mem m h
        · have h1 := Fin.val_eq_of_eq (hBstar_inj heq)
          have h2 := j.2; dsimp [m] at h1; omega
      have hBstar_m_disj_im : Disjoint (Bstar m).toSet Φk.im := by
        rw [Set.disjoint_left]; intro z hzB hzim
        obtain ⟨br, hbr, hzbr⟩ := SegmentTree.mem_im_iff.mp hzim
        rw [hΦk_br, Set.mem_union] at hbr
        rcases hbr with hbr | ⟨j, rfl⟩
        · exact Set.disjoint_left.mp (hBstar_disj_im m) hzB
            (SegmentTree.mem_im_iff.mpr ⟨br, hbr, hzbr⟩)
        · have hne' : m ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := by
            intro h; have h1 := Fin.val_eq_of_eq h; have h2 := j.2; dsimp [m] at h1; omega
          exact Set.disjoint_left.mp (hcl_2Bstar_disj m _ hne') (subset_closure hzB)
            (hbstar_sub_cl _ hzbr)
      have him_k1 : Φk1.im ⊆ Θk1.dom := fun y hy ↦ by
        refine Θk1.mem_dom_of_finite (hΘk1_balls ▸ hΘk_fin.insert (Bstar m)) ?_
        rw [hΘk1_root, hΘk_root]
        rcases (hΦk1_im ▸ hy) with hyk | hyb
        · rw [← hΘk_root]; exact (hemb_k.im_subset hyk).1
        · exact (Θ.subset_root _ (hemb.iota_mem_balls (hb m)))
            ((hcl_Bstar_sub_U m (hbstar_sub_cl m hyb)).2)
      have hι'_new_m : ι' (bstar m) = Bstar m := hι'_new m
      have hι'_k_mem : ∀ br ∈ Φk.branches, ι' br ∈ Θk.balls := fun br hbr ↦ by
        rw [hΦk_br, Set.mem_union] at hbr
        rcases hbr with hbr | ⟨j, rfl⟩
        · rw [hι'_old br hbr]; exact hΘk_balls ▸ Or.inl (hemb.iota_mem_balls hbr)
        · rw [hι'_new _]; exact hΘk_balls ▸ Or.inr ⟨j, rfl⟩
      have hcomm_k1 : ∀ (y : Plane) (hy : y ∈ Φk1.im),
          Θk1.minBall y (him_k1 hy) = ι' (Φk1.branchAt y) := by
        intro y hy
        by_cases hyk : y ∈ Φk.im
        · have hnot_B : y ∉ (Bstar m).toSet := fun h ↦ Set.disjoint_left.mp hBstar_m_disj_im h hyk
          have hphi_eq : Φk1.branchAt y = Φk.branchAt y := by
            have hb_mem := Φk.branchAt_mem hyk
            have hy_b := Φk.mem_branchAt hyk
            by_cases hyeq : y = ystar m
            · have hystar_not_new : ∀ j : Fin k, ystar m ∉
                  (bstar ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩).toSet := by
                intro j hyj
                have hne' : m ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := by
                  intro h; have h1 := Fin.val_eq_of_eq h; have h2 := j.2; dsimp [m] at h1; omega
                have hy_cl_m : ystar m ∈ closure (Bstar m).toSet := by
                  rw [(Bstar m).closure_toSet, Metric.mem_closedBall, dist_comm,
                    hdist_center_ystar m, hBstar_radius m]
                exact Set.disjoint_left.mp (hcl_2Bstar_disj m _ hne') hy_cl_m
                  (hbstar_sub_cl _ hyj)
              have hphi1 : Φk.branchAt (ystar m) = b m := by
                refine Φk.branchAt_eq_of_spec (hyeq ▸ hyk) hbm_mem (hystar_spec m).1 ?_
                intro b₁ hb1 hyb1 hne
                rw [hΦk_br, Set.mem_union] at hb1
                rcases hb1 with hb1 | ⟨j, rfl⟩
                · exact False.elim ((hystar_spec m).2.2.1
                    (Or.inr (Set.mem_iUnion₂.mpr ⟨b₁, ⟨hb1, hne⟩, hyb1⟩)))
                · exact False.elim (hystar_not_new j hyb1)
              have hphi2 : Φk1.branchAt (ystar m) = b m := by
                refine Φk1.branchAt_eq_of_attach (hΦk1_br ▸ Or.inr hbm_mem)
                  (hΦk1_br ▸ Or.inl rfl) (hatt m) (hystar_spec m).1 ?_
                have : ystar m ∈ ({ystar m} : Set Plane) := rfl
                exact (hbstar_inter_b m ▸ this).1
              rw [hyeq, hphi2, hphi1]
            · have hy_not_star : y ∉ (bstar m).toSet := by
                intro hys
                obtain ⟨b', hb', hyb'⟩ := SegmentTree.mem_im_iff.mp hyk
                by_cases hbb : b' = b m
                · subst hbb
                  have : y ∈ ({ystar m} : Set Plane) := hbstar_inter_b m ▸ ⟨hys, hyb'⟩
                  exact hyeq this
                · exact Set.disjoint_left.mp (hbstar_m_disj_other b' hb' hbb) hys hyb'
              refine Φk1.branchAt_eq_of_spec hy (hΦk1_br ▸ Or.inr hb_mem) hy_b ?_
              intro b₁ hb1 hyb1 hne
              rw [hΦk1_br, Set.mem_insert_iff] at hb1
              rcases hb1 with rfl | hb1
              · exact False.elim (hy_not_star hyb1)
              · exact Φk.branchAt_attachRel_of_mem hyk hb1 hyb1 hne
          rw [hphi_eq, ← hemb_k.commutes y hyk]
          refine Θk1.minBall_eq_of_subset_and_mem (him_k1 hy)
            ⟨hΘk1_balls ▸ Or.inr (Θk.minBall_mem_ancestors (hemb_k.im_subset hyk)).1,
              (Θk.minBall_mem_ancestors (hemb_k.im_subset hyk)).2⟩ ?_
          intro B' ⟨hB', hyB'⟩
          rw [hΘk1_balls, Set.mem_insert_iff] at hB'
          rcases hB' with rfl | hB'
          · exact False.elim (hnot_B hyB')
          · exact Θk.minBall_subset_of_mem_ancestors (hemb_k.im_subset hyk) ⟨hB', hyB'⟩
        · have hy_bstar : y ∈ (bstar m).toSet := (hΦk1_im ▸ hy).resolve_left hyk
          have hy_ne : y ≠ ystar m :=
            fun h ↦ hyk (h ▸ SegmentTree.mem_im_iff.mpr ⟨b m, hbm_mem, (hystar_spec m).1⟩)
          have hy_B : y ∈ (Bstar m).toSet := hbstar_diff_sub_Bstar m ⟨hy_bstar, hy_ne⟩
          have hphi_eq : Φk1.branchAt y = bstar m := by
            refine Φk1.branchAt_eq_of_mem_diff (hΦk1_br ▸ Or.inl rfl) hy_bstar ?_
            rintro b' hb' hne hyb'
            rw [hΦk1_br, Set.mem_insert_iff] at hb'
            rcases hb' with rfl | hb'
            · exact hne rfl
            · exact hyk (SegmentTree.mem_im_iff.mpr ⟨b', hb', hyb'⟩)
          rw [hphi_eq, hι'_new_m]
          refine Θk1.minBall_eq_of_subset_and_mem (him_k1 hy) ⟨hΘk1_balls ▸ Or.inl rfl, hy_B⟩ ?_
          intro B' ⟨hB', hyB'⟩
          rw [hΘk1_balls, Set.mem_insert_iff] at hB'
          rcases hB' with rfl | hB'
          · exact Set.Subset.rfl
          · rcases hBstar_m_cond B' hB' with hsub | hdisj
            · exact subset_closure.trans hsub
            · exact False.elim (Set.disjoint_left.mp hdisj (subset_closure hy_B)
                (subset_closure hyB'))
      have hlift_k1 : ∀ b' ∈ Φk1.branches, ∀ B' ∈ Θk1.balls, (ι' b').toSet ⊂ B'.toSet →
          ∃ b'' ∈ Φk1.branches, ι' b'' = B' ∧ Φk1.AttachRelStar b' b'' := by
        intro b' hb' B' hB' hss
        rw [hΦk1_br, Set.mem_insert_iff] at hb'
        rw [hΘk1_balls, Set.mem_insert_iff] at hB'
        rcases hb' with rfl | hb'
        · rw [hι'_new_m] at hss
          rcases hB' with rfl | hB'
          · exact False.elim (hss.2 Set.Subset.rfl)
          · have hiota_sub : (ι (b m)).toSet ⊆ B'.toSet := by
              rcases hBstar_m_cond B' hB' with hsub | hdisj
              · have hB'_Θ : B' ∈ Θ.balls := by
                  rw [hΘk_balls, Set.mem_union] at hB'
                  rcases hB' with hB' | ⟨j, rfl⟩
                  · exact hB'
                  · exfalso
                    have hne' : m ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := by
                      intro h; have h1 := Fin.val_eq_of_eq h; have h2 := j.2
                      dsimp [m] at h1; omega
                    exact Set.disjoint_left.mp (hcl_2Bstar_disj m _ hne')
                      (subset_closure (Bstar m).center_mem_toSet)
                      (subset_closure (hsub (subset_closure (Bstar m).center_mem_toSet)))
                have hinter_iota : ((ι (b m)).toSet ∩ B'.toSet).Nonempty :=
                  ⟨(Bstar m).center,
                    (hcl_Bstar_sub_U m (subset_closure (Bstar m).center_mem_toSet)).2,
                    hsub (subset_closure (Bstar m).center_mem_toSet)⟩
                rcases Θ.ancestors_total
                    ⟨hemb.iota_mem_balls (hb m), hinter_iota.choose_spec.1⟩
                    ⟨hB'_Θ, hinter_iota.choose_spec.2⟩ with h1 | h1
                · exact h1
                · by_cases hEq2 : B' = ι (b m)
                  · exact hEq2 ▸ Set.Subset.rfl
                  · exfalso
                    have hcl :=
                      Θ.closure_subset_of_ssubset hB'_Θ (hemb.iota_mem_balls (hb m)) hEq2 h1
                    have hB'_sub : B' ∈ subBalls m := by
                      refine Finset.mem_filter.mpr ⟨hΘ.mem_toFinset.mpr hB'_Θ, hcl, fun hsup ↦ ?_⟩
                      have hclopen : IsClopen (ι (b m)).toSet :=
                        ⟨(Set.Subset.antisymm hsup hcl).symm ▸ isClosed_closure,
                          (ι (b m)).isOpen_toSet⟩
                      rcases isClopen_iff.mp hclopen with hE | hU
                      · exact (ι (b m)).nonempty_toSet.ne_empty hE
                      · have hnot : (ι (b m)).center + (ι (b m)).radius • mkPlane 1 0 ∉
                            (ι (b m)).toSet := by
                          rw [OpenBall.mem_toSet, dist_eq_norm, add_sub_cancel_left, norm_smul,
                            norm_mkPlane_one_zero, mul_one, Real.norm_eq_abs,
                            abs_of_pos (ι (b m)).radius_pos]
                          exact lt_irrefl _
                        exact hnot (hU ▸ Set.mem_univ _)
                    have h_in_K : (Bstar m).center ∈ K m := Or.inl (Set.mem_iUnion₂.mpr
                      ⟨B', hB'_sub,
                        subset_closure (hsub (subset_closure (Bstar m).center_mem_toSet))⟩)
                    exact (hcl_Bstar_sub_U m
                      (subset_closure (Bstar m).center_mem_toSet)).1.2 (Or.inl h_in_K)
              · exact False.elim (Set.disjoint_left.mp hdisj
                  (subset_closure (Bstar m).center_mem_toSet)
                  (subset_closure (hss.1 (Bstar m).center_mem_toSet)))
            have hstep0 : Φk1.AttachRelStar (bstar m) (b m) :=
              Relation.ReflTransGen.single
                ⟨hΦk1_br ▸ Or.inl rfl, hΦk1_br ▸ Or.inr hbm_mem, hatt m⟩
            by_cases hEq : B' = ι (b m)
            · subst hEq
              exact ⟨b m, hΦk1_br ▸ Or.inr hbm_mem, hι'_old (b m) (hb m), hstep0⟩
            · have hss_b : (ι' (b m)).toSet ⊂ B'.toSet := by
                rw [hι'_old (b m) (hb m)]
                exact ⟨hiota_sub, fun hsup ↦
                  hEq (OpenBall.toSet_inj (Set.Subset.antisymm hsup hiota_sub))⟩
              obtain ⟨b'', hb'', hbiota, hrel⟩ := hemb_k.lift_superset (b m) hbm_mem B' hB' hss_b
              refine ⟨b'', hΦk1_br ▸ Or.inr hb'', hbiota, hstep0.trans ?_⟩
              clear hstep0 hbiota hb''
              induction hrel with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hstep ih =>
                exact ih.tail ⟨hΦk1_br ▸ Or.inr hstep.1, hΦk1_br ▸ Or.inr hstep.2.1,
                  hstep.2.2⟩
        · rcases hB' with rfl | hB'
          · exfalso
            obtain ⟨y, hy1, hy2⟩ := IsEmbedded.exists_mem_diff_endpoints b'
            have hy_iota : y ∈ (ι' b').toSet := hemb_k.diff_endpoints_subset_iota hb' ⟨hy1, hy2⟩
            have hy_im : y ∈ Φk.im := SegmentTree.mem_im_iff.mpr ⟨b', hb', hy1⟩
            exact Set.disjoint_left.mp hBstar_m_disj_im (hss.1 hy_iota) hy_im
          · obtain ⟨b'', hb'', hbiota, hrel⟩ := hemb_k.lift_superset b' hb' B' hB' hss
            refine ⟨b'', hΦk1_br ▸ Or.inr hb'', hbiota, ?_⟩
            clear hbiota hb''
            induction hrel with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih =>
              exact ih.tail ⟨hΦk1_br ▸ Or.inr hstep.1, hΦk1_br ▸ Or.inr hstep.2.1, hstep.2.2⟩
      have hinj_k1 : Set.InjOn ι' Φk1.branches := by
        intro s₁ hs1 s₂ hs2 heq
        rw [hΦk1_br, Set.mem_insert_iff] at hs1 hs2
        rcases hs1 with rfl | hs1 <;> rcases hs2 with rfl | hs2
        · rfl
        · exfalso; rw [hι'_new_m] at heq
          exact hBstar_m_not_mem (heq ▸ hι'_k_mem s₂ hs2)
        · exfalso; rw [hι'_new_m] at heq
          exact hBstar_m_not_mem (heq.symm ▸ hι'_k_mem s₁ hs1)
        · exact hinj_k hs1 hs2 heq
      refine ⟨Φk1, Θk1, hΦk1_root.trans hΦk_root, ?_, hΘk1_root.trans hΘk_root, ?_,
        ⟨him_k1, hcomm_k1, hlift_k1⟩, hinj_k1⟩
      · ext s
        simp only [hΦk1_br, hΦk_br, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hs | ⟨j, hj⟩)
          · exact Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
          · exact Or.inl hs
          · exact Or.inr ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hj⟩
        · rintro (hs | ⟨j, hj⟩)
          · exact Or.inr (Or.inl hs)
          · by_cases hjk : j.1 < k
            · exact Or.inr (Or.inr ⟨⟨j.1, hjk⟩, hj⟩)
            · have hj_le : j.1 ≤ k := Nat.le_of_lt_succ j.2
              have : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin M) = m :=
                Fin.ext (by dsimp [m]; omega)
              exact Or.inl (hj.symm.trans (congrArg bstar this))
      · ext B'
        simp only [hΘk1_balls, hΘk_balls, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hB | ⟨j, hj⟩)
          · exact Or.inr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
          · exact Or.inl hB
          · exact Or.inr ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hj⟩
        · rintro (hB | ⟨j, hj⟩)
          · exact Or.inr (Or.inl hB)
          · by_cases hjk : j.1 < k
            · exact Or.inr (Or.inr ⟨⟨j.1, hjk⟩, hj⟩)
            · have hj_le : j.1 ≤ k := Nat.le_of_lt_succ j.2
              have : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin M) = m :=
                Fin.ext (by dsimp [m]; omega)
              exact Or.inl (hj.symm.trans (congrArg Bstar this))
  obtain ⟨Φ', Θ', hΦ'r, hΦ'b, hΘ'r, hΘ'b, hemb', hinj'⟩ := hbuild M le_rfl
  refine ⟨Bstar, bstar, ystar, Φ', Θ', ι',
    hBstar_not_mem, hbstar_not_mem, hBstar_inj, hbstar_inj, h2Bstar_disj,
    fun m ↦ (hBstar_radius m).symm ▸ hr_le_rmax m,
    fun m z hz ↦ ⟨⟨((hcl_2Bstar_sub_U m hz).1).1,
      fun h ↦ ((hcl_2Bstar_sub_U m hz).1).2 (Or.inr h)⟩, (hcl_2Bstar_sub_U m hz).2⟩,
    fun m ↦ (hdist_center_ystar m).trans (hBstar_radius m).symm,
    hbstar_sub_cl, hbstar_diff_sub_Bstar, hatt, hbstar_inter_b,
    fun m ↦ ⟨hystar_end_bstar m, (hystar_spec m).2.2.2.2⟩, hBstar_center_mem_end,
    hBstar_disj_im, hBstar_cond_3, hΦ'r, ?_, hΘ'r, ?_, hι'_old, hι'_new, hemb', hinj'⟩
  · rw [hΦ'b]; ext s; simp [Set.mem_range]
  · rw [hΘ'b]; ext B'; simp [Set.mem_range]

/-- Simultaneous finite extension of `exists_addBranch` (`DTLR2.tex:873–886`) without an explicit
avoidance set (`avoidSet = ∅`). -/
theorem exists_addBranches_fin
    {Φ : SegmentTree} {Θ : OpenBallTree} {ι : AxisSegment → OpenBall}
    (hΦ : Φ.branches.Finite) (hΘ : Θ.balls.Finite)
    (hemb : IsEmbedded Φ Θ ι) (hinj : Set.InjOn ι Φ.branches)
    {M : ℕ} (b : Fin M → AxisSegment) (B : Fin M → OpenBall)
    (hb : ∀ m, b m ∈ Φ.branches) (hinter : ∀ m, ((B m).toSet ∩ (b m).toSet).Nonempty)
    (rmax : Fin M → Plane → ℝ) (hrmax : ∀ m y, 0 < rmax m y) :
    ∃ (Bstar : Fin M → OpenBall) (bstar : Fin M → AxisSegment) (ystar : Fin M → Plane)
      (Φ' : SegmentTree) (Θ' : OpenBallTree) (ι' : AxisSegment → OpenBall),
      (∀ m, Bstar m ∉ Θ.balls) ∧
      (∀ m, bstar m ∉ Φ.branches) ∧
      Function.Injective Bstar ∧
      Function.Injective bstar ∧
      (∀ m m', m ≠ m' →
        Disjoint (Metric.ball (Bstar m).center (3 * (Bstar m).radius))
          (Metric.ball (Bstar m').center (3 * (Bstar m').radius))) ∧
      (∀ m, (Bstar m).radius ≤ rmax m (ystar m)) ∧
      (∀ m, closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)) ⊆
        (B m).toSet ∩ (ι (b m)).toSet) ∧
      (∀ m, dist (Bstar m).center (ystar m) = (Bstar m).radius) ∧
      (∀ m, (bstar m).toSet ⊆ closure (Bstar m).toSet) ∧
      (∀ m, (bstar m).toSet \ {ystar m} ⊆ (Bstar m).toSet) ∧
      (∀ m, AttachRel (bstar m) (b m)) ∧
      (∀ m, (bstar m).toSet ∩ (b m).toSet = {ystar m}) ∧
      (∀ m, ystar m ∈ (bstar m).endpoints ∧ ystar m ∉ (b m).endpoints) ∧
      (∀ m, (Bstar m).center ∈ (bstar m).endpoints) ∧
      (∀ m, Disjoint (Bstar m).toSet Φ.im) ∧
      (∀ m, ∀ B' ∈ Θ.balls,
        (ι (b m)).toSet ⊆ B'.toSet ∨
          Disjoint (closure (Metric.ball (Bstar m).center (3 * (Bstar m).radius)))
            (closure B'.toSet)) ∧
      Φ'.root = Φ.root ∧
      Φ'.branches = Φ.branches ∪ Set.range bstar ∧
      Θ'.root = Θ.root ∧
      Θ'.balls = Θ.balls ∪ Set.range Bstar ∧
      (∀ br ∈ Φ.branches, ι' br = ι br) ∧
      (∀ m, ι' (bstar m) = Bstar m) ∧
      IsEmbedded Φ' Θ' ι' ∧
      Set.InjOn ι' Φ'.branches := by
  obtain ⟨Bstar, bstar, ystar, Φ', Θ', ι', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩ :=
    exists_addBranches_fin_avoiding hΦ hΘ hemb hinj b B hb (fun _ ↦ ∅) (fun _ ↦ isClosed_empty)
      (fun m ↦ by simpa [Set.sdiff_empty] using (b m).inter_ball_infinite (by
        rw [Set.inter_comm]; exact hinter m))
      rmax hrmax
  exact ⟨Bstar, bstar, ystar, Φ', Θ', ι', h1, h2, h3, h4, h5, h6,
    fun m ↦ (h7 m).trans (by simp), h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩

end SimultaneousAddBranches

end Papers.arxiv_2611_12499
