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
public import Papers.arxiv_2608_14980.OmegaLimitAndSoftIP

import Mathlib.Topology.Compactness.Compact

/-!
# Soft Intersection Principle for the Chronological Boundary

This module formalizes Subsection 4.2 (`\label{s3.2}`) of `arXiv:2608.14980v1` inside
`Papers.«arxiv-2608.14980»`:

* `futureSlice`, `chronologicalAnnulus`, `chronologicalFutureAnnulusBoundary`: the slice sets
  $W_y = \omega_\varphi(z) \cap \overline{I^+(y)}$, the closed annulus
  $A = \{v \in M \mid \eta_1 \le d(v, x) \le \eta_2\}$, and $\partial I^+_A(x) = \partial I^+(x)
  \cap A$.
* `IsHomogeneousSDPSystem.exists_pos_le_sepDist_shifted_futureSlice`: Proposition `\ref{R(x_t)}`
  (`\label{w}`), proving the uniform separation bound
  $\underline{\mathrm{dist}}(W_x^t, \partial I^+_A(x)) \ge \delta$ for all $t > 1$ via
  stabilizer invariance and compact-tube Hausdorff continuity on $(M, d)$.
* `IsHomogeneousSDPSystem.exists_sepDist_flow_futureSlice_gt`: Proposition `\ref{W_{x}}`,
  producing $\eta > 0$ and $t_0 > 1$ such that
  $\underline{\mathrm{dist}}(\varphi_{t_0}(W_x), \partial I^+(x)) > \eta$ and
  $\varphi_{t_0}(W_x) \subseteq W_x$.
* `IsHomogeneousSDPSystem.recurrentSet_inter_chronologicalBoundary`: Lemma `\ref{sep_n}` (the soft
  intersection principle), proving that for any recurrent point $x \in \mathcal{R}(\varphi)$,
  $\mathcal{R}(\varphi) \cap (\partial I^+(x) \cup \partial I^-(x)) = \{x\}$ when
  $x \in \partial I^+(x) \cup \partial I^-(x)$, and $\emptyset$ when $x \in I^+(x) \cup I^-(x)$.

## Main declarations

* `futureSlice`, `chronologicalAnnulus`, `chronologicalFutureAnnulusBoundary`.
* `IsHomogeneousSDPSystem.exists_pos_le_sepDist_shifted_futureSlice`.
* `IsHomogeneousSDPSystem.exists_sepDist_flow_futureSlice_gt`.
* `IsHomogeneousSDPSystem.recurrentSet_inter_chronologicalBoundary`.

## Source correspondence

* `arXiv:2608.14980v1` (`NWZ-SDP-Birk.tex`), Subsection 4.2 (`\label{s3.2}`):
  * Proposition `\ref{R(x_t)}`: `IsHomogeneousSDPSystem.exists_pos_le_sepDist_shifted_futureSlice`.
  * Proposition `\ref{W_{x}}`: `IsHomogeneousSDPSystem.exists_sepDist_flow_futureSlice_gt`.
  * Lemma `\ref{sep_n}`: `IsHomogeneousSDPSystem.recurrentSet_inter_chronologicalBoundary`.
-/

@[expose] public section

namespace Papers.arxiv_2608_14980

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

section SliceDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]

/-- The chronological future slice $W_y = S \cap \overline{I^+(y)}$ of a target set
$S \subseteq M$ (typically $\omega_\varphi(z)$) relative to a basepoint $y \in M$. -/
def futureSlice (C : ConeField I M) (S : Set M) (y : M) : Set M :=
  S ∩ closure (chronologicalFuture C y)

lemma futureSlice_def (C : ConeField I M) (S : Set M) (y : M) :
    futureSlice C S y = S ∩ closure (chronologicalFuture C y) := rfl

@[simp, grind =]
lemma mem_futureSlice_iff {C : ConeField I M} {S : Set M} {y v : M} :
    v ∈ futureSlice C S y ↔ v ∈ S ∧ v ∈ closure (chronologicalFuture C y) := Iff.rfl

/-- The closed metric annulus $\{v \in M \mid \eta_1 \le d(v, x) \le \eta_2\}$. -/
def chronologicalAnnulus (x : M) (η₁ η₂ : ℝ) : Set M :=
  {v : M | η₁ ≤ dist v x ∧ dist v x ≤ η₂}

lemma chronologicalAnnulus_def (x : M) (η₁ η₂ : ℝ) :
    chronologicalAnnulus x η₁ η₂ = {v : M | η₁ ≤ dist v x ∧ dist v x ≤ η₂} := rfl

@[simp, grind =]
lemma mem_chronologicalAnnulus_iff {x v : M} {η₁ η₂ : ℝ} :
    v ∈ chronologicalAnnulus x η₁ η₂ ↔ η₁ ≤ dist v x ∧ dist v x ≤ η₂ := Iff.rfl

/-- The open metric annulus $\{v \in M \mid \eta_1 < d(v, x) < \eta_2\}$. -/
def openChronologicalAnnulus (x : M) (η₁ η₂ : ℝ) : Set M :=
  {v : M | η₁ < dist v x ∧ dist v x < η₂}

lemma openChronologicalAnnulus_def (x : M) (η₁ η₂ : ℝ) :
    openChronologicalAnnulus x η₁ η₂ = {v : M | η₁ < dist v x ∧ dist v x < η₂} := rfl

@[simp, grind =]
lemma mem_openChronologicalAnnulus_iff {x v : M} {η₁ η₂ : ℝ} :
    v ∈ openChronologicalAnnulus x η₁ η₂ ↔ η₁ < dist v x ∧ dist v x < η₂ := Iff.rfl

/-- The chronological future boundary restricted to the closed annulus
$\partial I^+_A(x) = \partial I^+(x) \cap A$. -/
def chronologicalFutureAnnulusBoundary (C : ConeField I M) (x : M) (η₁ η₂ : ℝ) : Set M :=
  chronologicalFutureBoundary C x ∩ chronologicalAnnulus x η₁ η₂

lemma chronologicalFutureAnnulusBoundary_def (C : ConeField I M) (x : M) (η₁ η₂ : ℝ) :
    chronologicalFutureAnnulusBoundary C x η₁ η₂ =
      chronologicalFutureBoundary C x ∩ chronologicalAnnulus x η₁ η₂ := rfl

@[simp, grind =]
lemma mem_chronologicalFutureAnnulusBoundary_iff {C : ConeField I M} {x v : M} {η₁ η₂ : ℝ} :
    v ∈ chronologicalFutureAnnulusBoundary C x η₁ η₂ ↔
      v ∈ chronologicalFutureBoundary C x ∧ η₁ ≤ dist v x ∧ dist v x ≤ η₂ := Iff.rfl

private lemma isOpen_openChronologicalAnnulus (x : M) (η₁ η₂ : ℝ) :
    IsOpen (openChronologicalAnnulus x η₁ η₂) :=
  (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

private lemma isClosed_chronologicalAnnulus (x : M) (η₁ η₂ : ℝ) :
    IsClosed (chronologicalAnnulus x η₁ η₂) :=
  (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)

private lemma openChronologicalAnnulus_subset_chronologicalAnnulus (x : M) (η₁ η₂ : ℝ) :
    openChronologicalAnnulus x η₁ η₂ ⊆ chronologicalAnnulus x η₁ η₂ := fun _ h ↦
  ⟨h.1.le, h.2.le⟩

end SliceDefs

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

section SoftIPHelpers

private lemma sepDist_image_isometry {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : Isometry f) (A B : Set X) :
    sepDist (f '' A) (f '' B) = sepDist A B := by
  have him : (fun p : X × X ↦ dist p.1 p.2) '' ((f '' A) ×ˢ (f '' B)) =
      (fun p : X × X ↦ dist p.1 p.2) '' (A ×ˢ B) := by
    ext r
    simp only [mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨a', b', ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, (hf.dist_eq a b).symm⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨f a, f b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hf.dist_eq a b⟩
  rw [sepDist_def, sepDist_def, him]

private lemma exists_annulus_omegaLimitPt
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x z : M}
    (hz : z ∈ recurrentSet φ) (hz_bd : z ∈ chronologicalFutureBoundary C x) (hne : z ≠ x) :
    ∃ η₁ η₂ : ℝ, 0 < η₁ ∧ η₁ < η₂ ∧
      φ.omegaLimitPt z ⊆ openChronologicalAnnulus x η₁ η₂ := by
  have hx_not : x ∉ φ.omegaLimitPt z :=
    hs.notMem_omegaLimitPt_of_mem_chronologicalBoundary hz (Or.inl hz_bd) hne
  have hω_cpt : IsCompact (φ.omegaLimitPt z) :=
    isCompact_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit z)
  have hω_ne : (φ.omegaLimitPt z).Nonempty := ⟨z, hz⟩
  have hinf_pos : 0 < Metric.infDist x (φ.omegaLimitPt z) :=
    (Metric.infDist_pos_iff_notMem_closure hω_ne).mp
      (by rwa [hω_cpt.isClosed.closure_eq])
  obtain ⟨R, hR⟩ := hω_cpt.isBounded.subset_closedBall x
  let η₁ : ℝ := Metric.infDist x (φ.omegaLimitPt z) / 2
  let η₂ : ℝ := max (η₁ + 1) (R + 1)
  refine ⟨η₁, η₂, half_pos hinf_pos, lt_max_of_lt_left (by linarith), fun v hv ↦ ?_⟩
  have h1 : η₁ < dist v x := by
    have hle := Metric.infDist_le_dist_of_mem (x := x) hv
    rw [dist_comm] at hle
    exact (half_lt_self hinf_pos).trans_le hle
  have h2 : dist v x < η₂ := by
    have hle : dist v x ≤ R := by simpa [Metric.mem_closedBall] using hR hv
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (lt_add_one R) (le_max_right _ _))
  exact ⟨h1, h2⟩

private lemma exists_radius_omegaLimitPt_subset_ball
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (x z : M) :
    ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ closure (posSemiorbit φ x), ∀ v ∈ φ.omegaLimitPt z, v ∈ Metric.ball y r := by
  have hK1 : IsCompact (closure (posSemiorbit φ x)) := hs.hCompactOrbit x
  have hK2 : IsCompact (φ.omegaLimitPt z) :=
    isCompact_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit z)
  obtain ⟨R₁, hR₁⟩ := hK1.isBounded.subset_closedBall x
  obtain ⟨R₂, hR₂⟩ := hK2.isBounded.subset_closedBall x
  let r : ℝ := max R₁ 0 + max R₂ 0 + 1
  refine ⟨r, by positivity, fun y hy v hv ↦ ?_⟩
  have hy_le : dist y x ≤ max R₁ 0 :=
    (by simpa [Metric.mem_closedBall] using hR₁ hy : dist y x ≤ R₁).trans (le_max_left _ _)
  have hv_le : dist v x ≤ max R₂ 0 :=
    (by simpa [Metric.mem_closedBall] using hR₂ hv : dist v x ≤ R₂).trans (le_max_left _ _)
  rw [Metric.mem_ball]
  calc dist v y ≤ dist v x + dist x y := dist_triangle v x y
    _ = dist v x + dist y x := by rw [dist_comm x y]
    _ ≤ max R₂ 0 + max R₁ 0 := add_le_add hv_le hy_le
    _ < r := by dsimp [r]; linarith

private def closedFutureBall (C : ConeField I M) (y : M) (r : ℝ) : Set M :=
  closure (chronologicalFuture C y ∩ Metric.ball y r)

private lemma nonempty_closedFutureBall (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    (y : M) {r : ℝ} (hr : 0 < r) : (closedFutureBall C y r).Nonempty := by
  obtain ⟨_, ys, _, hys, _, _, hy0, _⟩ :=
    exists_conalSLe_seq_tendsto_of_isLowerSemicontinuous hs.hSolid
      hs.isContinuous.isLowerSemicontinuous y
  have hev : ∀ᶠ n in atTop, ys n ∈ Metric.ball y r := hys (Metric.ball_mem_nhds y hr)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨ys n, subset_closure ⟨hy0 n, hn⟩⟩

private lemma isCompact_closedFutureBall (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    (y : M) (r : ℝ) : IsCompact (closedFutureBall C y r) := by
  let _ : ProperSpace M := properSpace_of_isInvariantRiemannianMetric I_G hs.hMetricM
  have hsub : closedFutureBall C y r ⊆ Metric.closedBall y r :=
    isClosed_closedBall.closure_subset_iff.mpr
      (inter_subset_right.trans Metric.ball_subset_closedBall)
  exact (isCompact_closedBall y r).of_isClosed_subset isClosed_closure hsub

private lemma image_smul_closedFutureBall (hs : IsHomogeneousSDPSystem I_G G I M C φ)
    (g : G) (y : M) (r : ℝ) :
    (g • ·) '' closedFutureBall C y r = closedFutureBall C (g • y) r := by
  let _ : ContMDiffConstSMul I ∞ G M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) k⟩
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) 1
  have hcl := (Homeomorph.smul g : M ≃ₜ M).image_closure
    (chronologicalFuture C y ∩ Metric.ball y r)
  change (g • ·) '' closure (chronologicalFuture C y ∩ Metric.ball y r) =
    closure ((g • ·) '' (chronologicalFuture C y ∩ Metric.ball y r)) at hcl
  rw [closedFutureBall, closedFutureBall, hcl,
    hs.image_smul_chronologicalFuture_inter_ball g y r]

private lemma image_flow_one_closedFutureBall_subset
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x y : M} {g : G} (hg : g • φ 1 y = x)
    (r : ℝ) :
    (g • ·) '' (φ 1 '' closedFutureBall C y r) ⊆ chronologicalFuture C x ∪ {x} := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have hw_cl : w ∈ closure (chronologicalFuture C y) :=
    closure_mono inter_subset_left hw
  rcases eq_or_ne w y with rfl | hne
  · exact Or.inr (by simpa using hg)
  · left
    have h1 := conalSLe_apply_of_mem_closure_chronologicalFuture
      hs.hSolid hs.isContinuous hs.hQuasiClosed hs.hSDP (fun s _ ↦ hs.hFlowC1 s)
      hw_cl hne zero_lt_one
    rw [mem_chronologicalFuture_iff, ← hg, hs.conalSLe_smul_iff g (φ 1 y) (φ 1 w)]
    exact h1

private lemma sepDist_shifted_ball_stabilizer
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (x y : M) (η₁ η₂ r : ℝ)
    {g₁ g₂ : G} (hg₁ : g₁ • φ 1 y = x) (hg₂ : g₂ • φ 1 y = x) :
    sepDist ((g₁ • ·) '' (φ 1 '' closedFutureBall C y r))
        (chronologicalFutureAnnulusBoundary C x η₁ η₂) =
      sepDist ((g₂ • ·) '' (φ 1 '' closedFutureBall C y r))
        (chronologicalFutureAnnulusBoundary C x η₁ η₂) := by
  let k : G := g₂ * g₁⁻¹
  have hkx : k • x = x := by
    dsimp only [k]; rw [mul_smul, inv_smul_eq_iff.mpr hg₁.symm, hg₂]
  have him_L : (k • ·) '' ((g₁ • ·) '' (φ 1 '' closedFutureBall C y r)) =
      (g₂ • ·) '' (φ 1 '' closedFutureBall C y r) := by
    ext u
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by dsimp only [k]; rw [← mul_smul, inv_mul_cancel_right]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, by dsimp only [k]; rw [← mul_smul, inv_mul_cancel_right]⟩
  have him_R : (k • ·) '' chronologicalFutureAnnulusBoundary C x η₁ η₂ =
      chronologicalFutureAnnulusBoundary C x η₁ η₂ := by
    have hk_ann : (k • ·) '' chronologicalAnnulus x η₁ η₂ = chronologicalAnnulus x η₁ η₂ := by
      ext u
      simp only [mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [mem_chronologicalAnnulus_iff] at hv ⊢
        rwa [← hkx, hs.hMetricM.dist_smul I_G k v x]
      · intro hu
        refine ⟨k⁻¹ • u, ?_, smul_inv_smul k u⟩
        have hk_inv : k⁻¹ • x = x := by rw [inv_smul_eq_iff, hkx]
        rw [mem_chronologicalAnnulus_iff] at hu ⊢
        rwa [← hk_inv, hs.hMetricM.dist_smul I_G k⁻¹ u x]
    rw [chronologicalFutureAnnulusBoundary_def, Set.image_inter (MulAction.injective k),
      ← hs.chronologicalFutureBoundary_smul k x, hkx, hk_ann]
  calc sepDist ((g₁ • ·) '' (φ 1 '' closedFutureBall C y r))
        (chronologicalFutureAnnulusBoundary C x η₁ η₂)
      = sepDist ((k • ·) '' ((g₁ • ·) '' (φ 1 '' closedFutureBall C y r)))
          ((k • ·) '' chronologicalFutureAnnulusBoundary C x η₁ η₂) :=
        (sepDist_image_isometry (hs.hMetricM.isometry_smul I_G k) _ _).symm
    _ = sepDist ((g₂ • ·) '' (φ 1 '' closedFutureBall C y r))
          (chronologicalFutureAnnulusBoundary C x η₁ η₂) := by rw [him_L, him_R]

private lemma continuous_sepDist_shifted_ball
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (x : M) {η₁ η₂ r : ℝ} (hr : 0 < r)
    (hbd_ne : (chronologicalFutureAnnulusBoundary C x η₁ η₂).Nonempty) :
    Continuous fun y : M ↦
      sepDist (((MulAction.exists_smul_eq G (φ 1 y) x).choose • ·) ''
          (φ 1 '' closedFutureBall C y r))
        (chronologicalFutureAnnulusBoundary C x η₁ η₂) := by
  let _ : ContMDiffConstSMul I ∞ G M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) k⟩
  let _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I_G) (I' := I) (n := ∞)
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨g_to, _, hg_to, _, hiff_to⟩ := exists_group_map_tendsto_iff_one I hs.hMetricG y₀
  obtain ⟨h₀, g_map, hh₀, hg_map, hiff_map⟩ :=
    exists_group_map_tendsto_iff I hs.hMetricG (φ 1 y₀) x
  have hg_to_tend : Tendsto g_to (𝓝 y₀) (𝓝 (1 : G)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact (hiff_to (𝓝 y₀) id).1.mp (tendsto_iff_dist_tendsto_zero.mp tendsto_id)
  have hg_map_tend : Tendsto (fun y ↦ g_map (φ 1 y)) (𝓝 y₀) (𝓝 h₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hphi : Tendsto (fun y ↦ dist (φ 1 y) (φ 1 y₀)) (𝓝 y₀) (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (φ.continuous_toFun 1).continuousAt.tendsto
    exact (hiff_map (𝓝 y₀) (fun y ↦ φ 1 y)).mp hphi
  let K₀ : Set M := closedFutureBall C y₀ r
  have hK₀_cpt : IsCompact K₀ := isCompact_closedFutureBall hs y₀ r
  have hK₀_ne : K₀.Nonempty := nonempty_closedFutureBall hs y₀ hr
  let Φ : M × M → M := fun q ↦ g_map (φ 1 q.1) • φ 1 (g_to q.1 • q.2)
  let Ψ : M → M := fun p ↦ h₀ • φ 1 p
  let N : Set (M × M) := {q : M × M | dist (Φ q) (Ψ q.2) < ε / 2}
  have hN_sub : ({y₀} ×ˢ K₀) ⊆ interior N := by
    rintro ⟨y, p⟩ ⟨hy, hp⟩
    have hy_eq : y = y₀ := mem_singleton_iff.mp hy
    rw [mem_interior_iff_mem_nhds]
    have hΦ_tend : Tendsto Φ (𝓝 (y₀, p)) (𝓝 (h₀ • φ 1 p)) := by
      have h1 : Tendsto (fun q : M × M ↦ g_to q.1 • q.2) (𝓝 (y₀, p)) (𝓝 ((1 : G) • p)) :=
        (hg_to_tend.comp continuousAt_fst.tendsto).smul continuousAt_snd.tendsto
      rw [one_smul] at h1
      have h2 := ((φ.continuous_toFun 1).continuousAt.tendsto).comp h1
      exact (hg_map_tend.comp continuousAt_fst.tendsto).smul h2
    have hΨ_tend : Tendsto (fun q : M × M ↦ Ψ q.2) (𝓝 (y₀, p)) (𝓝 (h₀ • φ 1 p)) :=
      (((continuous_const_smul h₀).comp
        (φ.continuous_toFun 1)).continuousAt.tendsto).comp continuousAt_snd.tendsto
    have hdist : Tendsto (fun q : M × M ↦ dist (Φ q) (Ψ q.2)) (𝓝 (y₀, p))
        (𝓝 (dist (h₀ • φ 1 p) (h₀ • φ 1 p))) := hΦ_tend.dist hΨ_tend
    rw [dist_self] at hdist
    rw [hy_eq]
    exact hdist (Iio_mem_nhds (half_pos hε))
  obtain ⟨U, _, hUo, _, hy₀U, hKV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK₀_cpt isOpen_interior hN_sub
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds (hy₀U rfl))
  refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
  have hyU : y ∈ U := hball_sub (by simpa [Metric.mem_ball, dist_comm] using hy)
  let S_y : Set M := (g_map (φ 1 y) • ·) '' (φ 1 '' closedFutureBall C y r)
  let S_0 : Set M := (h₀ • ·) '' (φ 1 '' K₀)
  have hS_y_eq : S_y = (fun p ↦ Φ (y, p)) '' K₀ := by
    have hball_eq : closedFutureBall C y r = (g_to y • ·) '' K₀ := by
      rw [image_smul_closedFutureBall hs (g_to y) y₀ r, hg_to y]
    dsimp only [S_y]
    rw [hball_eq]
    ext u
    simp only [mem_image, Φ]
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨φ 1 (g_to y • p), ⟨g_to y • p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  have hS_0_eq : S_0 = (fun p ↦ Ψ p) '' K₀ := by
    ext u
    simp only [S_0, mem_image, Ψ]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨φ 1 p, ⟨p, hp, rfl⟩, rfl⟩
  have hS_y_cpt : IsCompact S_y :=
    ((isCompact_closedFutureBall hs y r).image (φ.continuous_toFun 1)).image
      (continuous_const_smul (g_map (φ 1 y)))
  have hS_0_cpt : IsCompact S_0 :=
    (hK₀_cpt.image (φ.continuous_toFun 1)).image (continuous_const_smul h₀)
  have hS_y_ne : S_y.Nonempty := ((nonempty_closedFutureBall hs y hr).image _).image _
  have hS_0_ne : S_0.Nonempty := (hK₀_ne.image _).image _
  have hfin_y0 : Metric.hausdorffEDist S_y S_0 ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hS_y_ne hS_0_ne
      hS_y_cpt.isBounded hS_0_cpt.isBounded
  have hfin_0y : Metric.hausdorffEDist S_0 S_y ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  have hH_le : Metric.hausdorffDist S_y S_0 ≤ ε / 2 := by
    rw [hS_y_eq, hS_0_eq]
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hmem : (y, p) ∈ N := interior_subset (hUV_sub (mk_mem_prod hyU (hKV hp)))
      exact ⟨Ψ p, ⟨p, hp, rfl⟩, le_of_lt hmem⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hmem : (y, p) ∈ N := interior_subset (hUV_sub (mk_mem_prod hyU (hKV hp)))
      exact ⟨Φ (y, p), ⟨p, hp, rfl⟩, by rw [dist_comm]; exact le_of_lt hmem⟩
  have h_eq_y := sepDist_shifted_ball_stabilizer hs x y η₁ η₂ r
    (MulAction.exists_smul_eq G (φ 1 y) x).choose_spec (hg_map (φ 1 y))
  have h_eq_0 := sepDist_shifted_ball_stabilizer hs x y₀ η₁ η₂ r
    (MulAction.exists_smul_eq G (φ 1 y₀) x).choose_spec hh₀
  have hbd_1 : sepDist S_y (chronologicalFutureAnnulusBoundary C x η₁ η₂) ≤
      sepDist S_0 (chronologicalFutureAnnulusBoundary C x η₁ η₂) +
        Metric.hausdorffDist S_y S_0 := by
    rw [sepDist_comm S_y _, sepDist_comm S_0 _]
    exact sepDist_le_sepDist_add_hausdorffDist hbd_ne hS_0_ne hfin_y0
  have hbd_2 : sepDist S_0 (chronologicalFutureAnnulusBoundary C x η₁ η₂) ≤
      sepDist S_y (chronologicalFutureAnnulusBoundary C x η₁ η₂) +
        Metric.hausdorffDist S_0 S_y := by
    rw [sepDist_comm S_0 _, sepDist_comm S_y _]
    exact sepDist_le_sepDist_add_hausdorffDist hbd_ne hS_y_ne hfin_0y
  rw [Metric.hausdorffDist_comm] at hbd_2
  have hdist_lt : dist (sepDist S_y (chronologicalFutureAnnulusBoundary C x η₁ η₂))
      (sepDist S_0 (chronologicalFutureAnnulusBoundary C x η₁ η₂)) < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  change dist (sepDist (((MulAction.exists_smul_eq G (φ 1 y) x).choose • ·) ''
      (φ 1 '' closedFutureBall C y r)) (chronologicalFutureAnnulusBoundary C x η₁ η₂))
    (sepDist (((MulAction.exists_smul_eq G (φ 1 y₀) x).choose • ·) ''
      (φ 1 '' closedFutureBall C y₀ r)) (chronologicalFutureAnnulusBoundary C x η₁ η₂)) < ε
  rw [h_eq_y, h_eq_0]
  exact hdist_lt

end SoftIPHelpers

/-! ### 1. Proposition `\ref{R(x_t)}` (`\label{w}`) and Proposition `\ref{W_{x}}` -/

section Subsec4_2

/-- **Proposition `\ref{R(x_t)}`** (uniform separation `\eqref{w}`): given $x, z \in M$ with
$z \in \mathcal{R}(\varphi) \cap \partial I^+(x)$ and an open annulus
$U_A = \{v \mid \eta_1 < d(v, x) < \eta_2\}$ ($\eta_1 > 0$) containing $\omega_\varphi(z)$,
there exists $\delta > 0$ such that for all $t > 1$ and all $g \in G$ with
$g \cdot \varphi_t(x) = x$,
$$\underline{\mathrm{dist}}(g \cdot \varphi_t(W_x), \partial I^+_A(x)) \ge \delta,$$
where $W_x = \omega_\varphi(z) \cap \overline{I^+(x)}$ and
$\partial I^+_A(x) = \partial I^+(x) \cap A$. -/
theorem exists_pos_le_sepDist_shifted_futureSlice
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x z : M}
    (hz : z ∈ recurrentSet φ) (hz_bd : z ∈ chronologicalFutureBoundary C x)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁)
    (hω_sub : φ.omegaLimitPt z ⊆ openChronologicalAnnulus x η₁ η₂) :
    ∃ δ > 0, ∀ t : ℝ, 1 < t → ∀ g : G, g • φ t x = x →
      δ ≤ sepDist ((g • ·) '' (φ t '' futureSlice C (φ.omegaLimitPt z) x))
        (chronologicalFutureAnnulusBoundary C x η₁ η₂) := by
  let _ : ContMDiffConstSMul I ∞ G M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) k⟩
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) 1
  let _ : ProperSpace M := properSpace_of_isInvariantRiemannianMetric I_G hs.hMetricM
  let bdA : Set M := chronologicalFutureAnnulusBoundary C x η₁ η₂
  have hz_ω : z ∈ φ.omegaLimitPt z := hz
  have hz_ann : z ∈ chronologicalAnnulus x η₁ η₂ :=
    openChronologicalAnnulus_subset_chronologicalAnnulus x η₁ η₂ (hω_sub hz_ω)
  have hbd_ne : bdA.Nonempty := ⟨z, hz_bd, hz_ann⟩
  have hbd_cl : IsClosed bdA :=
    (hs.isClosed_chronologicalFutureBoundary x).inter (isClosed_chronologicalAnnulus x η₁ η₂)
  have hx_not_bd : x ∉ bdA := by
    intro ⟨_, hx_ann⟩
    have hle : η₁ ≤ dist x x := hx_ann.1
    rw [dist_self] at hle
    linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_radius_omegaLimitPt_subset_ball hs x z
  let g_pick : M → G := fun y ↦ (MulAction.exists_smul_eq G (φ 1 y) x).choose
  have hg_pick : ∀ y : M, g_pick y • φ 1 y = x := fun y ↦
    (MulAction.exists_smul_eq G (φ 1 y) x).choose_spec
  let Rdist : M → ℝ := fun y ↦
    sepDist ((g_pick y • ·) '' (φ 1 '' closedFutureBall C y r)) bdA
  have hR_pos : ∀ y : M, 0 < Rdist y := fun y ↦ by
    have hR_cpt : IsCompact ((g_pick y • ·) '' (φ 1 '' closedFutureBall C y r)) :=
      ((isCompact_closedFutureBall hs y r).image (φ.continuous_toFun 1)).image
        (continuous_const_smul (g_pick y))
    have hR_ne : ((g_pick y • ·) '' (φ 1 '' closedFutureBall C y r)).Nonempty :=
      ((nonempty_closedFutureBall hs y hr_pos).image _).image _
    refine sepDist_pos_of_isCompact_isClosed_disjoint hR_cpt hR_ne hbd_cl hbd_ne ?_
    rw [disjoint_left]
    intro u hu hbd
    have hu' := image_flow_one_closedFutureBall_subset hs (hg_pick y) r hu
    rcases hu' with hfut | hu_eq
    · exact hbd.1.2 hfut
    · exact hx_not_bd (mem_singleton_iff.mp hu_eq ▸ hbd)
  have hR_cont : Continuous Rdist := continuous_sepDist_shifted_ball hs x hr_pos hbd_ne
  have hK_orb : IsCompact (closure (posSemiorbit φ x)) := hs.hCompactOrbit x
  have hK_ne : (closure (posSemiorbit φ x)).Nonempty :=
    ⟨x, subset_closure (mem_posSemiorbit_self φ x)⟩
  obtain ⟨y_min, -, hy_min⟩ := hK_orb.exists_isMinOn hK_ne hR_cont.continuousOn
  refine ⟨Rdist y_min, hR_pos y_min, fun t ht g hg ↦ ?_⟩
  have htm1_nonneg : 0 ≤ t - 1 := by linarith
  let y : M := φ (t - 1) x
  have hy_cl : y ∈ closure (posSemiorbit φ x) :=
    subset_closure ⟨t - 1, htm1_nonneg, rfl⟩
  have hg1 : g • φ 1 y = x := by
    dsimp only [y]; rwa [← φ.map_add, add_sub_cancel]
  have hstab := sepDist_shifted_ball_stabilizer hs x y η₁ η₂ r (hg_pick y) hg1
  have h_min_le : Rdist y_min ≤
      sepDist ((g • ·) '' (φ 1 '' closedFutureBall C y r)) bdA := by
    rw [← hstab]
    exact hy_min hy_cl
  have hW_ne : ((g • ·) '' (φ t '' futureSlice C (φ.omegaLimitPt z) x)).Nonempty :=
    Set.Nonempty.image _ (Set.Nonempty.image _ ⟨z, hz_ω, hz_bd.1⟩)
  have hW_sub : (g • ·) '' (φ t '' futureSlice C (φ.omegaLimitPt z) x) ⊆
      (g • ·) '' (φ 1 '' closedFutureBall C y r) := by
    rintro _ ⟨_, ⟨w, ⟨hw_ω, hw_cl⟩, rfl⟩, rfl⟩
    refine ⟨φ 1 (φ (t - 1) w), ⟨φ (t - 1) w, ?_, rfl⟩, by rw [← φ.map_add, add_sub_cancel]⟩
    have hw_tm1_ω : φ (t - 1) w ∈ φ.omegaLimitPt z := φ.isInvariant_omegaLimitPt z (t - 1) hw_ω
    have hw_ball : φ (t - 1) w ∈ Metric.ball y r := hr_sub y hy_cl _ hw_tm1_ω
    have hw_fut_cl : φ (t - 1) w ∈ closure (chronologicalFuture C y) := by
      have hsub_fut : φ (t - 1) '' chronologicalFuture C x ⊆ chronologicalFuture C y := by
        rintro _ ⟨u, hu, rfl⟩
        exact hs.mem_chronologicalFuture_flow_of_mem hu htm1_nonneg
      have him_cl : φ (t - 1) '' closure (chronologicalFuture C x) ⊆
          closure (φ (t - 1) '' chronologicalFuture C x) :=
        image_closure_subset_closure_image (φ.continuous_toFun (t - 1))
      exact closure_mono hsub_fut (him_cl ⟨w, hw_cl, rfl⟩)
    exact mem_closure_iff_nhds.mpr fun U hU ↦ by
      obtain ⟨v, hvU, hvI⟩ := mem_closure_iff_nhds.mp hw_fut_cl
        (U ∩ Metric.ball y r) (Filter.inter_mem hU (Metric.isOpen_ball.mem_nhds hw_ball))
      exact ⟨v, hvU.1, hvI, hvU.2⟩
  exact h_min_le.trans (sepDist_mono_left hW_ne hbd_ne hW_sub)

/-- **Proposition `\ref{W_{x}}`**: for $x, z \in \mathcal{R}(\varphi)$ with $z \ne x$ and
$z \in \partial I^+(x)$, there exist $\eta > 0$ and $t_0 > 1$ such that
$\underline{\mathrm{dist}}(\varphi_{t_0}(W_x), \partial I^+(x)) > \eta$ and
$\varphi_{t_0}(W_x) \subseteq W_x$, where $W_x = \omega_\varphi(z) \cap \overline{I^+(x)}$. -/
theorem exists_sepDist_flow_futureSlice_gt
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x z : M}
    (hx : x ∈ recurrentSet φ) (hz : z ∈ recurrentSet φ)
    (hz_bd : z ∈ chronologicalFutureBoundary C x) (hne : z ≠ x) :
    ∃ η t₀ : ℝ, 0 < η ∧ 1 < t₀ ∧
      η < sepDist (φ t₀ '' futureSlice C (φ.omegaLimitPt z) x)
        (chronologicalFutureBoundary C x) ∧
      φ t₀ '' futureSlice C (φ.omegaLimitPt z) x ⊆ futureSlice C (φ.omegaLimitPt z) x := by
  classical
  let _ : ContMDiffConstSMul I ∞ G M :=
    ⟨fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := I_G) (I' := I) k⟩
  let _ : ContinuousConstSMul G M := ContMDiffConstSMul.continuousConstSMul (I := I) 1
  let _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I_G) (I' := I) (n := ∞)
  let _ : ProperSpace M := properSpace_of_isInvariantRiemannianMetric I_G hs.hMetricM
  obtain ⟨η₁, η₂, hη₁, _, hω_sub⟩ := exists_annulus_omegaLimitPt hs hz hz_bd hne
  obtain ⟨δ, hδ, hsep⟩ :=
    hs.exists_pos_le_sepDist_shifted_futureSlice hz hz_bd hη₁ hω_sub
  let om := φ.omegaLimitPt z
  let W_x := futureSlice C om x
  have hω_cpt : IsCompact om :=
    isCompact_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit z)
  have hω_ne : om.Nonempty := ⟨z, hz⟩
  let bdA : Set M := chronologicalFutureAnnulusBoundary C x η₁ η₂
  let bdOut : Set M := chronologicalFutureBoundary C x \ openChronologicalAnnulus x η₁ η₂
  have hbdA_ne : bdA.Nonempty :=
    ⟨z, hz_bd, openChronologicalAnnulus_subset_chronologicalAnnulus x η₁ η₂ (hω_sub hz)⟩
  have hbdOut_cl : IsClosed bdOut :=
    (hs.isClosed_chronologicalFutureBoundary x).sdiff (isOpen_openChronologicalAnnulus x η₁ η₂)
  have hω_disj_out : Disjoint om bdOut := by
    rw [disjoint_left]
    intro v hv_ω hv_out
    exact hv_out.2 (hω_sub hv_ω)
  let η : ℝ := if h : bdOut.Nonempty then min (δ / 3) (sepDist om bdOut / 2) else δ / 3
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with h
    · have hpos := sepDist_pos_of_isCompact_isClosed_disjoint hω_cpt hω_ne hbdOut_cl h hω_disj_out
      exact lt_min (by positivity) (half_pos hpos)
    · positivity
  have hη_le_third : η ≤ δ / 3 := by
    dsimp only [η]
    split_ifs with h
    · exact min_le_left _ _
    · exact le_rfl
  obtain ⟨_, g_from, _, hg_from, hiff⟩ := exists_group_map_tendsto_iff_one I hs.hMetricG x
  let N : Set (G × M) := {q : G × M | dist q.2 (q.1 • q.2) < η / 2}
  have hN_open : IsOpen N :=
    isOpen_lt (continuous_snd.dist (continuous_fst.smul continuous_snd)) continuous_const
  have hN_sub : ({(1 : G)} ×ˢ om) ⊆ N := by
    rintro ⟨g, a⟩ ⟨hg, ha⟩
    have hg1 : g = 1 := mem_singleton_iff.mp hg
    change dist a (g • a) < η / 2
    rw [hg1, one_smul, dist_self]
    exact half_pos hη_pos
  obtain ⟨V_G, _, hVG_open, _, h1VG, hω_sub_V, hVG_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hω_cpt hN_open hN_sub
  have hg_from_tend : Tendsto g_from (𝓝 x) (𝓝 (1 : G)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact (hiff (𝓝 x) id).2.mp (tendsto_iff_dist_tendsto_zero.mp tendsto_id)
  have hU_nhds : g_from ⁻¹' V_G ∈ 𝓝 x := hg_from_tend (hVG_open.mem_nhds (h1VG rfl))
  have hx_freq : ∃ᶠ t in atTop, φ t x ∈ g_from ⁻¹' V_G :=
    (mapClusterPt_iff_frequently.mp (φ.mem_omegaLimitPt_iff_mapClusterPt.mp hx)) _ hU_nhds
  obtain ⟨t₀, ht₀_gt, ht₀_mem⟩ := frequently_atTop.mp hx_freq (2 : ℝ)
  have ht₀ : 1 < t₀ := by linarith
  let g₀ : G := g_from (φ t₀ x)
  have hg₀_act : g₀ • φ t₀ x = x := hg_from (φ t₀ x)
  have hg₀_dist : ∀ a ∈ om, dist a (g₀ • a) < η / 2 := fun a ha ↦
    hVG_sub (mk_mem_prod ht₀_mem (hω_sub_V ha))
  let W_img : Set M := φ t₀ '' W_x
  let W_t0 : Set M := (g₀ • ·) '' W_img
  have hW_x_ne : W_x.Nonempty := ⟨z, hz, hz_bd.1⟩
  have hW_img_ne : W_img.Nonempty := hW_x_ne.image _
  have hW_t0_ne : W_t0.Nonempty := hW_img_ne.image _
  have hW_x_cl : IsClosed W_x :=
    hω_cpt.isClosed.inter isClosed_closure
  have hW_x_cpt : IsCompact W_x := hω_cpt.of_isClosed_subset hW_x_cl inter_subset_left
  have hW_img_cpt : IsCompact W_img := hW_x_cpt.image (φ.continuous_toFun t₀)
  have hW_t0_cpt : IsCompact W_t0 :=
    hW_img_cpt.image (continuous_const_smul g₀)
  have hW_img_sub_ω : W_img ⊆ om := by
    rintro _ ⟨w, hw, rfl⟩
    exact φ.isInvariant_omegaLimitPt z t₀ hw.1
  have hH_le : Metric.hausdorffDist W_img W_t0 ≤ η / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hη_pos).le ?_ ?_
    · intro a ha
      exact ⟨g₀ • a, ⟨a, ha, rfl⟩, (hg₀_dist a (hW_img_sub_ω ha)).le⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, by rw [dist_comm]; exact (hg₀_dist a (hW_img_sub_ω ha)).le⟩
  have hfin_W : Metric.hausdorffEDist W_t0 W_img ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hW_t0_ne hW_img_ne
      hW_t0_cpt.isBounded hW_img_cpt.isBounded
  have hsep_W_t0 : δ ≤ sepDist W_t0 bdA := hsep t₀ ht₀ g₀ hg₀_act
  have hsep_bdA : η < sepDist W_img bdA := by
    have htri : sepDist W_t0 bdA ≤ sepDist W_img bdA + Metric.hausdorffDist W_t0 W_img := by
      rw [sepDist_comm W_t0 bdA, sepDist_comm W_img bdA]
      exact sepDist_le_sepDist_add_hausdorffDist hbdA_ne hW_img_ne hfin_W
    rw [Metric.hausdorffDist_comm] at htri
    linarith
  have hsep_full : η < sepDist W_img (chronologicalFutureBoundary C x) := by
    by_cases hOut : bdOut.Nonempty
    · have hsep_out : η < sepDist W_img bdOut := by
        have h1 : 2 * η ≤ sepDist om bdOut := by
          have hmin : η ≤ sepDist om bdOut / 2 := by
            dsimp only [η]
            rw [dite_eq_left_of_eq_true (eq_true hOut)]
            exact min_le_right _ _
          linarith
        have h2 : sepDist om bdOut ≤ sepDist W_img bdOut :=
          sepDist_mono_left hW_img_ne hOut hW_img_sub_ω
        linarith
      have hbd_ne : (chronologicalFutureBoundary C x).Nonempty := ⟨z, hz_bd⟩
      have hmin_gt : η < min (sepDist W_img bdA) (sepDist W_img bdOut) := lt_min hsep_bdA hsep_out
      refine lt_of_lt_of_le hmin_gt (le_sepDist_of_forall hW_img_ne hbd_ne fun u hu v hv ↦ ?_)
      by_cases hvA : v ∈ openChronologicalAnnulus x η₁ η₂
      · exact (min_le_left _ _).trans (sepDist_le_dist hu
          ⟨hv, openChronologicalAnnulus_subset_chronologicalAnnulus x η₁ η₂ hvA⟩)
      · exact (min_le_right _ _).trans (sepDist_le_dist hu ⟨hv, hvA⟩)
    · have hsub_bdA : chronologicalFutureBoundary C x ⊆ bdA := fun v hv ↦ by
        by_contra hnot
        exact hOut ⟨v, hv, fun hopen ↦ hnot ⟨hv,
          openChronologicalAnnulus_subset_chronologicalAnnulus x η₁ η₂ hopen⟩⟩
      exact hsep_bdA.trans_le
        (sepDist_mono_right hW_img_ne ⟨z, hz_bd⟩ hsub_bdA)
  refine ⟨η, t₀, hη_pos, ht₀, hsep_full, fun y hy ↦ ⟨hW_img_sub_ω hy, ?_⟩⟩
  by_contra hy_not_cl
  have hinf_eq := infDist_frontier_eq_infDist_closure_of_notMem_closure I
    (hs.isOpen_chronologicalFuture x) hy_not_cl
  rw [← chronologicalFutureBoundary_def] at hinf_eq
  have hy_inf_bd : η < Metric.infDist y (chronologicalFutureBoundary C x) := by
    rw [← sepDist_singleton_left]
    exact hsep_full.trans_le
      (sepDist_mono_left (singleton_nonempty y) ⟨z, hz_bd⟩ (singleton_subset_iff.mpr hy))
  have hy_inf_cl : η < Metric.infDist y (closure (chronologicalFuture C x)) :=
    hinf_eq ▸ hy_inf_bd
  have hWt0_sub_cl : W_t0 ⊆ closure (chronologicalFuture C x) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have htm_pos : 0 < t₀ := by linarith
    rcases eq_or_ne w x with rfl | hwx
    · change g₀ • φ t₀ w ∈ closure (chronologicalFuture C w)
      rw [hg₀_act]
      exact (mem_closure_chronologicalFuture_inter_past hs.hSolid
        hs.isContinuous.isLowerSemicontinuous w).1
    · have hlt : ConalLt C x w := ⟨closure_chronologicalFuture_subset_causalFuture
        hs.hQuasiClosed x hw.2, hwx.symm⟩
      have hsle : ConalSLe C (g₀ • φ t₀ x) (g₀ • φ t₀ w) :=
        (hs.conalSLe_smul_iff g₀ (φ t₀ x) (φ t₀ w)).mpr (hs.conalSLe_flow hlt htm_pos)
      rw [hg₀_act] at hsle
      exact subset_closure hsle
  have hle_dist : Metric.infDist y (closure (chronologicalFuture C x)) ≤ dist y (g₀ • y) :=
    Metric.infDist_le_dist_of_mem (hWt0_sub_cl ⟨y, hy, rfl⟩)
  have hdist_lt : dist y (g₀ • y) < η := (hg₀_dist y (hW_img_sub_ω hy)).trans (half_lt_self hη_pos)
  linarith

/-! ### 2. Lemma `\ref{sep_n}` (Soft Intersection Principle) -/

private lemma disjoint_recurrentSet_chronologicalFutureBoundary_sdiff
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) (x : M)
    (hx : x ∈ recurrentSet φ) :
    Disjoint (recurrentSet φ) (chronologicalFutureBoundary C x \ {x}) := by
  rw [disjoint_left]
  intro z hz_rec ⟨hz_bd, hzx⟩
  obtain ⟨η, t₀, hη, ht₀, hsep, hmaps⟩ :=
    hs.exists_sepDist_flow_futureSlice_gt hx hz_rec hz_bd hzx
  let W_x := futureSlice C (φ.omegaLimitPt z) x
  let K := φ t₀ '' W_x
  have hW_x_ne : W_x.Nonempty := ⟨z, hz_rec, hz_bd.1⟩
  have hω_cpt : IsCompact (φ.omegaLimitPt z) :=
    isCompact_omegaLimitPt_of_isCompact_closure_posSemiorbit φ (hs.hCompactOrbit z)
  have hW_x_cpt : IsCompact W_x :=
    hω_cpt.of_isClosed_subset (hω_cpt.isClosed.inter isClosed_closure) inter_subset_left
  have hK_cpt : IsCompact K := hW_x_cpt.image (φ.continuous_toFun t₀)
  let N : Set (ℝ × M) := {q : ℝ × M | dist (φ q.1 q.2) q.2 < η / 3}
  have hN_open : IsOpen N :=
    isOpen_lt ((φ.continuous continuous_fst continuous_snd).dist continuous_snd) continuous_const
  have hN_sub : ({(0 : ℝ)} ×ˢ K) ⊆ N := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    change dist (φ t u) u < η / 3
    rw [ht0, φ.map_zero_apply, dist_self]
    exact div_pos hη (by norm_num)
  obtain ⟨U_t, _, hUt_open, _, h0Ut, hKV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_cpt hN_open hN_sub
  obtain ⟨ε₀, hε₀, hball_sub⟩ := Metric.mem_nhds_iff.mp (hUt_open.mem_nhds (h0Ut rfl))
  have hz_iter : ∀ m : ℕ, φ ((m : ℝ) * t₀) z ∈ W_x := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul, φ.map_zero_apply]
      exact ⟨hz_rec, hz_bd.1⟩
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, φ.map_add]
      exact hmaps ⟨φ ((k : ℝ) * t₀) z, ih, rfl⟩
  obtain ⟨s, hs_ret, hs_win⟩ :=
    returnTimeSet_inter_periodicWindowSet_nonempty (τ := t₀) (ε := ε₀)
      φ hz_rec (half_pos hη) (by linarith) hε₀
  rcases hs_win with ⟨n, t, hn, ht_abs, rfl⟩
  let u : M := φ ((n : ℝ) * t₀) z
  have hu_K : u ∈ K := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨φ ((m : ℝ) * t₀) z, hz_iter m, ?_⟩
    dsimp only [u]
    push_cast
    rw [add_mul, one_mul, add_comm, φ.map_add]
  have hu_dist : η < dist u z :=
    hsep.trans_le (sepDist_le_dist hu_K hz_bd)
  have ht_mem : (t, u) ∈ N := by
    refine hUV_sub (mk_mem_prod (hball_sub ?_) (hKV hu_K))
    simpa [Metric.mem_ball, Real.dist_eq] using ht_abs
  have htu_dist : dist (φ ((n : ℝ) * t₀ + t) z) u < η / 3 := by
    rw [add_comm ((n : ℝ) * t₀) t, φ.map_add]
    exact ht_mem
  have hret_dist : dist (φ ((n : ℝ) * t₀ + t) z) z < η / 2 := hs_ret.2
  have htri : dist u z ≤ dist (φ ((n : ℝ) * t₀ + t) z) u + dist (φ ((n : ℝ) * t₀ + t) z) z := by
    rw [dist_comm (φ ((n : ℝ) * t₀ + t) z) u]
    exact dist_triangle u (φ ((n : ℝ) * t₀ + t) z) z
  linarith

/-- **Lemma `\ref{sep_n}` (Soft intersection principle)**: for any recurrent point
$x \in \mathcal{R}(\varphi)$:
1. if $x \in \partial I^+(x) \cup \partial I^-(x)$, then
   $\mathcal{R}(\varphi) \cap (\partial I^+(x) \cup \partial I^-(x)) = \{x\}$;
2. if $x \in I^+(x) \cup I^-(x)$, then
   $\mathcal{R}(\varphi) \cap (\partial I^+(x) \cup \partial I^-(x)) = \emptyset$. -/
theorem recurrentSet_inter_chronologicalBoundary
    (hs : IsHomogeneousSDPSystem I_G G I M C φ) {x : M} (hx : x ∈ recurrentSet φ) :
    (x ∈ chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x →
      recurrentSet φ ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) = {x}) ∧
    (x ∈ chronologicalFuture C x ∪ chronologicalPast C x →
      recurrentSet φ ∩ (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) = ∅) := by
  have hf_disj := disjoint_recurrentSet_chronologicalFutureBoundary_sdiff hs x hx
  have hp_disj : Disjoint (recurrentSet φ) (chronologicalPastBoundary C x \ {x}) := by
    have h := disjoint_recurrentSet_chronologicalFutureBoundary_sdiff hs.negConeField x hx
    simpa using h
  have hsub : recurrentSet φ ∩
      (chronologicalFutureBoundary C x ∪ chronologicalPastBoundary C x) ⊆ {x} := by
    intro z ⟨hz_rec, hz_bd⟩
    by_contra hzx
    rcases hz_bd with hbd | hbd
    · exact disjoint_left.mp hf_disj hz_rec ⟨hbd, hzx⟩
    · exact disjoint_left.mp hp_disj hz_rec ⟨hbd, hzx⟩
  refine ⟨fun hx_bd ↦ subset_antisymm hsub (singleton_subset_iff.mpr ⟨hx, hx_bd⟩),
    fun hx_int ↦ ?_⟩
  obtain ⟨hf_empty, hp_empty⟩ := hs.chronologicalBoundary_eq_empty_of_mem_self hx_int
  simp [hf_empty, hp_empty]

end Subsec4_2

end IsHomogeneousSDPSystem

end Papers.arxiv_2608_14980

end
