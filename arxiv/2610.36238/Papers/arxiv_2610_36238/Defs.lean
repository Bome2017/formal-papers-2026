module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony R. Cappello, "An approximate inner
   ball condition characterizing $C^{1,\alpha}$ convex bodies", arXiv:2610.36238,
   https://arxiv.org/abs/2610.36238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Foundational Definitions for Approximate Inner Ball Regularity

Foundational geometric and analytic definitions and APIs under standard Lean axioms for the
approximate inner ball characterization of $C^{1,\alpha}$ convex bodies, convex domains, epigraphs,
convex envelopes, and Minkowski sums.

## Main declarations

- `epigraphSpaceEquiv`, `exists_linearIsometryEquiv_toLp_zero_one`: linear isometric equivalences
  between $\mathbb{R}^n \times_2 \mathbb{R}$ and $\mathbb{R}^{n+1}$.
- `smul_ball_add_singleton`, `smul_closedBall_add_singleton`,
  `smul_closedBall_add_singleton_epigraph`: ball scaling and translation identities.
- `innerParallel`, `innerBallUnion`, `SatisfiesAIB`, `holderDualExp`: inner parallel body $K_r$,
  inner ball union $K(r)$, global $\mathrm{AIB}(r, \varepsilon)$, and dual exponent $\beta$.
- `graphPoint`, `funcGraph`, `epigraph`, `EpigraphSatisfiesAIB`: graphs, epigraphs, and local
  epigraph condition $\mathrm{AIB}_V(R, \varepsilon)$.
- `IsConvexBody`, `IsConvexDomain`, `IsClosedConvexDomain`, `IsInwardUnitNormal`,
  `supportingHyperplane`, `IsSupportingHyperplane`, `IsFuncSupportingHyperplane`: convex bodies,
  convex domains, inward unit normals, and supporting hyperplanes.
- `IsC1AlphaOn`, `IsC1AlphaLocOn`, `IsC1AlphaLoc`, `openCylinder`, `openSymmetricCylinder`,
  `HasBoundaryChartAt`, `IsHypersurfaceBoundary`, `IsConvexHypersurfaceBoundary`,
  `IsC1HypersurfaceBoundary`, `IsC1AlphaHypersurfaceBoundary`, `pos_of_mem_frontier`:
  $C^{1,\alpha}$ spaces, open cylinders, boundary charts, and hypersurface regularity classes.
- `HasAffineMinorant`, `convexEnvelope`, `IsCoercive`: affine minorants, convex envelope
  $\mathrm{conv}(f)$, and coercivity at infinity.

## Source correspondence

- Section 1 (`\eqref{eq4}`, `\eqref{eq1}`, Theorem 1.1, line 198): `innerParallel`,
  `innerBallUnion`, `SatisfiesAIB`, `holderDualExp`, `EpigraphSatisfiesAIB`.
- Section 2 (lines 228–385): `epigraphSpaceEquiv`, `smul_ball_add_singleton`,
  `smul_closedBall_add_singleton`, `graphPoint`, `funcGraph`, `epigraph`,
  `convexOn_iff_convex_epigraph`, `IsConvexBody`, `IsConvexDomain`, `IsClosedConvexDomain`,
  `IsInwardUnitNormal`, `supportingHyperplane`, `IsSupportingHyperplane`,
  `IsFuncSupportingHyperplane`, `IsC1AlphaOn`, `IsC1AlphaLocOn`, `IsC1AlphaLoc`, `openCylinder`,
  `openSymmetricCylinder`, `HasBoundaryChartAt`, `IsHypersurfaceBoundary`,
  `IsConvexHypersurfaceBoundary`, `IsC1HypersurfaceBoundary`, `IsC1AlphaHypersurfaceBoundary`.
- Section 6 (lines 715–730): `HasAffineMinorant`, `convexEnvelope`, `IsCoercive`.
-/

public section
open scoped InnerProductSpace Pointwise
namespace Papers.arxiv_2610_36238

/-! ### 1. Euclidean and Epigraph Product Splitting Isometries -/

/-- Canonical linear isometric equivalence identifying $\mathbb{R}^n \times_2 \mathbb{R}$ with
$\mathbb{R}^{n+1}$ by appending the vertical coordinate as the last coordinate. -/
noncomputable def epigraphSpaceEquiv (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p.fst i) p.snd)
  map_add' _ _ := by ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  map_smul' _ _ := by ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin n ↦ z i.castSucc), z (Fin.last n))
  left_inv _ := WithLp.ofLp_injective 2 (Prod.ext (by ext _; simp) (by simp))
  right_inv _ := by ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  norm_map' _ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_castSucc, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      Real.norm_eq_abs, sq_abs]; simp

@[simp, grind =] theorem epigraphSpaceEquiv_apply_castSucc (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) (i : Fin n) :
    epigraphSpaceEquiv n p i.castSucc = p.fst i := by
  change Fin.snoc (α := fun _ ↦ ℝ) (fun k ↦ p.fst k) p.snd i.castSucc = p.fst i
  exact Fin.snoc_castSucc _ _ i
@[simp, grind =] theorem epigraphSpaceEquiv_apply_last (n : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    epigraphSpaceEquiv n p (Fin.last n) = p.snd := by
  change Fin.snoc (α := fun _ ↦ ℝ) (fun k ↦ p.fst k) p.snd (Fin.last n) = p.snd
  exact Fin.snoc_last _ _
@[simp, grind =] theorem epigraphSpaceEquiv_symm_fst_apply (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    ((epigraphSpaceEquiv n).symm z).fst i = z i.castSucc := by rfl
@[simp, grind =] theorem epigraphSpaceEquiv_symm_snd (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ((epigraphSpaceEquiv n).symm z).snd = z (Fin.last n) := by rfl
@[simp] theorem epigraphSpaceEquiv_zero_one (n : ℕ) :
    epigraphSpaceEquiv n (WithLp.toLp 2 (0, 1)) = EuclideanSpace.single (Fin.last n) 1 := by
  ext j; exact Fin.lastCases (by simp [EuclideanSpace.single])
    (fun _ ↦ by simp [EuclideanSpace.single, Fin.castSucc_ne_last]) j

/-- Every unit vector $v \in \mathbb{R}^n$ ($n \ge 1$) is the image of $(0, 1)$ under a linear
isometric equivalence $\mathbb{R}^{n-1} \times_2 \mathbb{R} \simeq \mathbb{R}^n$. -/
theorem exists_linearIsometryEquiv_toLp_zero_one {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      Φ (WithLp.toLp 2 (0, 1)) = v := by
  have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  have hfin : Module.finrank ℝ ↥(ℝ ∙ v)ᗮ = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at hsum; omega
  let ψ : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] ↥(ℝ ∙ v)ᗮ :=
    ((stdOrthonormalBasis ℝ ↥(ℝ ∙ v)ᗮ).reindex (finCongr hfin)).repr.symm
  have hsub : ∀ z : EuclideanSpace ℝ (Fin n), z - ⟪z, v⟫_ℝ • v ∈ (ℝ ∙ v)ᗮ := fun z ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hv]; simp
  refine ⟨{
    toFun := fun p ↦ (ψ p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • v
    map_add' := fun _ _ ↦ by
      simp only [WithLp.add_fst, WithLp.add_snd, map_add, Submodule.coe_add, add_smul]; abel
    map_smul' := fun _ _ ↦ by
      simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, Submodule.coe_smul, RingHom.id_apply,
        smul_eq_mul, mul_smul, smul_add]
    invFun := fun z ↦ WithLp.toLp 2 (ψ.symm ⟨z - ⟪z, v⟫_ℝ • v, hsub z⟩, ⟪z, v⟫_ℝ)
    left_inv := fun p ↦ by
      have hp : ⟪(ψ p.fst : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ψ p.fst).2
      have hi : ⟪(ψ p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • v, v⟫_ℝ = p.snd := by
        rw [inner_add_left, hp, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hv]; simp
      exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hi]) (by simp [hi]))
    right_inv := fun _ ↦ by simp
    norm_map' := fun p ↦ by
      change ‖(ψ p.fst : EuclideanSpace ℝ (Fin n)) + p.snd • v‖ = ‖p‖
      have hp : ⟪(ψ p.fst : EuclideanSpace ℝ (Fin n)), p.snd • v⟫_ℝ = 0 := by
        rw [inner_smul_right,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ψ p.fst).2, mul_zero]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, hp, mul_zero, add_zero,
        Submodule.norm_coe, ψ.norm_map, norm_smul, hv, mul_one, WithLp.prod_norm_sq_eq_of_L2]
  }, by simp⟩

/-! ### 2. Ball Scaling and Translation Identities -/

private theorem smul_ball_add_singleton_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h x : E) :
    a • Metric.ball h r + ({x} : Set E) = Metric.ball (a • h + x) (a * r) := by
  rw [smul_ball ha.ne' h r, Real.norm_of_nonneg ha.le, ← Metric.closedBall_zero (x := x),
    ball_add_closedBall (mul_pos ha hr) le_rfl, add_zero]
private theorem smul_closedBall_add_singleton_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (h x : E) :
    a • Metric.closedBall h r + ({x} : Set E) = Metric.closedBall (a • h + x) (a * r) := by
  rw [smul_closedBall a h hr, Real.norm_of_nonneg ha.le, ← Metric.closedBall_zero (x := x),
    closedBall_add_closedBall (mul_nonneg ha.le hr) le_rfl, add_zero]

/-- Scaling and translating an open Euclidean ball: $a B(h, r) + \{x\} = B(a h + x, a r)$. -/
theorem smul_ball_add_singleton {n : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h x : EuclideanSpace ℝ (Fin n)) :
    a • Metric.ball h r + ({x} : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball (a • h + x) (a * r) := smul_ball_add_singleton_normed ha hr h x
/-- Scaling and translating a closed Euclidean ball:
$a \overline{B}(h, r) + \{x\} = \overline{B}(a h + x, a r)$. -/
theorem smul_closedBall_add_singleton {n : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (h x : EuclideanSpace ℝ (Fin n)) :
    a • Metric.closedBall h r + ({x} : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.closedBall (a • h + x) (a * r) := smul_closedBall_add_singleton_normed ha hr h x
/-- Scaling and translating a closed ball in $\mathbb{R}^n \times_2 \mathbb{R}$. -/
theorem smul_closedBall_add_singleton_epigraph {n : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (h x : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) :
    a • Metric.closedBall h r + ({x} : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))) =
      Metric.closedBall (a • h + x) (a * r) := smul_closedBall_add_singleton_normed ha hr h x

/-! ### 3. Inner Parallel Body, Union of Inner Balls, AIB, and Dual Exponent -/

/-- Inner parallel body $K_r = \{z \in K : \overline{B}(z, r) \subseteq K\}$. -/
def innerParallel {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {z ∈ K | Metric.closedBall z r ⊆ K}

/-- Union of inner closed balls $K(r) = K_r + \overline{B}(0, r)$. -/
noncomputable def innerBallUnion {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := innerParallel K r + Metric.closedBall 0 r

/-- Global approximate inner ball condition $\mathrm{AIB}(r, \varepsilon)$. -/
def SatisfiesAIB {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (r ε : ℝ) : Prop :=
  (innerParallel K r).Nonempty ∧ ∀ x ∈ K, Metric.infDist x (innerBallUnion K r) ≤ ε

alias satisfiesAIB_def := SatisfiesAIB.eq_def

section InnerParallelAPI
variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {r r₁ r₂ ε ε₁ ε₂ : ℝ}
  {x z : EuclideanSpace ℝ (Fin n)}

theorem innerParallel_def (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    innerParallel K r = {z ∈ K | Metric.closedBall z r ⊆ K} := by rfl
@[simp, grind =] theorem mem_innerParallel_iff :
    z ∈ innerParallel K r ↔ z ∈ K ∧ Metric.closedBall z r ⊆ K := Iff.rfl
theorem mem_innerParallel_iff_subset (hr : 0 ≤ r) :
    z ∈ innerParallel K r ↔ Metric.closedBall z r ⊆ K :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h (Metric.mem_closedBall_self hr), h⟩⟩
theorem innerParallel_subset : innerParallel K r ⊆ K := fun _ hz ↦ hz.1
theorem innerParallel_anti (hr : r₁ ≤ r₂) : innerParallel K r₂ ⊆ innerParallel K r₁ :=
  fun _ hz ↦ ⟨hz.1, (Metric.closedBall_subset_closedBall hr).trans hz.2⟩

theorem isClosed_innerParallel (hK : IsClosed K) : IsClosed (innerParallel K r) := by
  have heq : innerParallel K r =
      K ∩ ⋂ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r, (fun z ↦ z + w) ⁻¹' K := by
    ext z; simp only [mem_innerParallel_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Metric.mem_closedBall, dist_zero_right]
    refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ h ?_, fun h y hy ↦ ?_⟩
    · simp [Metric.mem_closedBall, dist_eq_norm, hw]
    · simpa using h (y - z) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
  exact heq ▸ hK.inter (isClosed_biInter fun _ _ ↦ hK.preimage (continuous_id.add continuous_const))

theorem isCompact_innerParallel (hK : IsCompact K) : IsCompact (innerParallel K r) :=
  hK.of_isClosed_subset (isClosed_innerParallel hK.isClosed) innerParallel_subset

theorem convex_innerParallel (hK : Convex ℝ K) (hr : 0 ≤ r) : Convex ℝ (innerParallel K r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_innerParallel_iff_subset hr] at hx hy ⊢
  intro w hw
  let u := w - (a • x + b • y)
  have hu : ‖u‖ ≤ r := by simpa [u, Metric.mem_closedBall, dist_eq_norm] using hw
  have hxu : x + u ∈ K := hx (by simp [Metric.mem_closedBall, dist_eq_norm, hu])
  have hyu : y + u ∈ K := hy (by simp [Metric.mem_closedBall, dist_eq_norm, hu])
  have hw_eq : a • (x + u) + b • (y + u) = w := by
    calc a • (x + u) + b • (y + u) = a • x + b • y + (a + b) • u := by
          simp [smul_add, add_smul]; abel
      _ = w := by simp [hab, u]
  exact hw_eq ▸ hK hxu hyu ha hb hab

theorem innerBallUnion_def (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    innerBallUnion K r = innerParallel K r + Metric.closedBall 0 r := by rfl
@[simp, grind =] theorem mem_innerBallUnion_iff :
    x ∈ innerBallUnion K r ↔ ∃ z ∈ innerParallel K r, x ∈ Metric.closedBall z r := by
  rw [innerBallUnion_def, Set.mem_add]
  refine ⟨fun ⟨z, hz, w, hw, hzw⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, hx⟩ ↦
    ⟨z, hz, x - z, by simpa [Metric.mem_closedBall, dist_eq_norm] using hx, add_sub_cancel z x⟩⟩
  subst hzw; simpa [Metric.mem_closedBall, dist_eq_norm] using hw
theorem innerBallUnion_eq_biUnion (K : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    innerBallUnion K r = ⋃ z ∈ innerParallel K r, Metric.closedBall z r := by ext; simp
theorem innerBallUnion_subset : innerBallUnion K r ⊆ K :=
  fun _ hy ↦ let ⟨_, hz, hy⟩ := mem_innerBallUnion_iff.mp hy; hz.2 hy
theorem innerBallUnion_nonempty_iff (hr : 0 ≤ r) :
    (innerBallUnion K r).Nonempty ↔ (innerParallel K r).Nonempty :=
  ⟨fun ⟨_, hy⟩ ↦ let ⟨z, hz, _⟩ := mem_innerBallUnion_iff.mp hy; ⟨z, hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, mem_innerBallUnion_iff.mpr ⟨z, hz, Metric.mem_closedBall_self hr⟩⟩⟩
theorem isClosed_innerBallUnion (hK : IsClosed K) : IsClosed (innerBallUnion K r) := by
  rw [innerBallUnion_def, add_comm]
  exact (isClosed_innerParallel hK).add_left_of_isCompact (isCompact_closedBall 0 r)
theorem isCompact_innerBallUnion (hK : IsCompact K) : IsCompact (innerBallUnion K r) :=
  hK.of_isClosed_subset (isClosed_innerBallUnion hK.isClosed) innerBallUnion_subset
theorem convex_innerBallUnion (hK : Convex ℝ K) (hr : 0 ≤ r) : Convex ℝ (innerBallUnion K r) :=
  innerBallUnion_def K r ▸ (convex_innerParallel hK hr).add (convex_closedBall 0 r)

/-- Anti-monotonicity of $K(r)$: for $0 < r_1 \le r_2$, $K(r_2) \subseteq K(r_1)$. -/
theorem innerBallUnion_anti (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    innerBallUnion K r₂ ⊆ innerBallUnion K r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  intro w hw; rcases mem_innerBallUnion_iff.mp hw with ⟨z, hz, hwz⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hwz
  let z' := z + (1 - r₁ / r₂) • (w - z)
  have hsub : 0 ≤ 1 - r₁ / r₂ := sub_nonneg.mpr ((div_le_one hr₂).mpr hr)
  have hz'_ball : Metric.closedBall z' r₁ ⊆ Metric.closedBall z r₂ := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
    have hu_eq : u - z = (u - z') + (1 - r₁ / r₂) • (w - z) := by simp only [z']; abel
    calc ‖u - z‖ ≤ ‖u - z'‖ + ‖(1 - r₁ / r₂) • (w - z)‖ := hu_eq ▸ norm_add_le _ _
      _ = ‖u - z'‖ + (1 - r₁ / r₂) * ‖w - z‖ := by rw [norm_smul, Real.norm_of_nonneg hsub]
      _ ≤ r₁ + (1 - r₁ / r₂) * r₂ := add_le_add hu (mul_le_mul_of_nonneg_left hwz hsub)
      _ = r₂ := by field_simp [hr₂.ne']; ring
  refine mem_innerBallUnion_iff.mpr
    ⟨z', (mem_innerParallel_iff_subset hr₁.le).mpr (hz'_ball.trans hz.2), ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hwz' : w - z' = (r₁ / r₂) • (w - z) := by
    calc w - z' = (1 : ℝ) • (w - z) - (1 - r₁ / r₂) • (w - z) := by simp only [z', one_smul]; abel
      _ = (r₁ / r₂) • (w - z) := by rw [← sub_smul]; ring_nf
  have hdiv : 0 ≤ r₁ / r₂ := div_nonneg hr₁.le hr₂.le
  calc ‖w - z'‖ = (r₁ / r₂) * ‖w - z‖ := by rw [hwz', norm_smul, Real.norm_of_nonneg hdiv]
    _ ≤ (r₁ / r₂) * r₂ := mul_le_mul_of_nonneg_left hwz hdiv
    _ = r₁ := div_mul_cancel₀ r₁ hr₂.ne'

@[simp, grind =] theorem satisfiesAIB_iff :
    SatisfiesAIB K r ε ↔
      (innerParallel K r).Nonempty ∧ ∀ x ∈ K, Metric.infDist x (innerBallUnion K r) ≤ ε := Iff.rfl

theorem satisfiesAIB_iff_sSup :
    SatisfiesAIB K r ε ↔ (innerParallel K r).Nonempty ∧
      BddAbove ((fun x ↦ Metric.infDist x (innerBallUnion K r)) '' K) ∧
      sSup ((fun x ↦ Metric.infDist x (innerBallUnion K r)) '' K) ≤ ε := by
  rw [satisfiesAIB_iff]; refine and_congr_right fun hne ↦ ?_
  have hImg : ((fun x ↦ Metric.infDist x (innerBallUnion K r)) '' K).Nonempty :=
    (hne.mono innerParallel_subset).image _
  exact ⟨fun h ↦ ⟨⟨ε, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩,
      csSup_le hImg (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)⟩,
    fun ⟨hbdd, hsup⟩ y hy ↦ (le_csSup hbdd (Set.mem_image_of_mem _ hy)).trans hsup⟩

theorem satisfiesAIB_iff_exists_closedBall (hK : IsClosed K) (hr : 0 ≤ r) :
    SatisfiesAIB K r ε ↔ (innerParallel K r).Nonempty ∧
      ∀ x ∈ K, ∃ z ∈ innerParallel K r, Metric.infDist x (Metric.closedBall z r) ≤ ε := by
  rw [satisfiesAIB_iff]; refine and_congr_right fun hne ↦ ?_
  have hne_u : (innerBallUnion K r).Nonempty := (innerBallUnion_nonempty_iff hr).mpr hne
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨w, hw, hdist⟩ := (isClosed_innerBallUnion hK).exists_infDist_eq_dist hne_u y
    rcases mem_innerBallUnion_iff.mp hw with ⟨z, hz, hwz⟩
    exact ⟨z, hz, (Metric.infDist_le_dist_of_mem hwz).trans (hdist.symm.trans_le (h y hy))⟩
  · obtain ⟨z, hz, hdist⟩ := h y hy
    have hsub : Metric.closedBall z r ⊆ innerBallUnion K r :=
      fun w hw ↦ mem_innerBallUnion_iff.mpr ⟨z, hz, hw⟩
    exact (Metric.infDist_le_infDist_of_subset hsub (Metric.nonempty_closedBall.mpr hr)).trans hdist

theorem SatisfiesAIB.mono_radius_anti (h : SatisfiesAIB K r₂ ε₁) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hε : ε₁ ≤ ε₂) : SatisfiesAIB K r₁ ε₂ := by
  rcases h with ⟨hne, hdist⟩
  have hne_u : (innerBallUnion K r₂).Nonempty :=
    (innerBallUnion_nonempty_iff (hr₁.trans_le hr).le).mpr hne
  exact ⟨hne.mono (innerParallel_anti hr), fun y hy ↦
    ((Metric.infDist_le_infDist_of_subset (innerBallUnion_anti hr₁ hr) hne_u).trans
      (hdist y hy)).trans hε⟩
end InnerParallelAPI

/-- Dual Hölder exponent $\beta = (1 - \alpha)/(1 + \alpha)$. -/
noncomputable def holderDualExp (α : ℝ) : ℝ := (1 - α) / (1 + α)
theorem holderDualExp_def (α : ℝ) : holderDualExp α = (1 - α) / (1 + α) := by rfl
@[simp, grind =] theorem holderDualExp_one : holderDualExp 1 = 0 := by norm_num [holderDualExp]
theorem holderDualExp_nonneg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) : 0 ≤ holderDualExp α :=
  div_nonneg (sub_nonneg.mpr hα₁) (by linarith)
theorem holderDualExp_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : 0 < holderDualExp α :=
  div_pos (sub_pos.mpr hα₁) (by linarith)
theorem one_add_holderDualExp {α : ℝ} (hα : 0 < α) : 1 + holderDualExp α = 2 / (1 + α) := by
  have h1 : 1 + α ≠ 0 := by linarith
  rw [holderDualExp]; field_simp [h1]; ring
theorem one_sub_holderDualExp {α : ℝ} (hα : 0 < α) : 1 - holderDualExp α = 2 * α / (1 + α) := by
  have h1 : 1 + α ≠ 0 := by linarith
  rw [holderDualExp]; field_simp [h1]; ring

/-! ### 4. Graphs, Epigraphs, and Local Epigraph AIB -/

/-- Graph point $\Gamma_f(x) = (x, f(x)) \in \mathbb{R}^n \times_2 \mathbb{R}$. -/
def graphPoint {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := WithLp.toLp 2 (x, f x)

/-- Graph $\mathrm{graph}(f) = \{(x, f(x)) : x \in U\}$ in $\mathbb{R}^n \times_2 \mathbb{R}$. -/
def funcGraph {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := graphPoint f '' U

/-- Epigraph $\mathrm{epi}(f) = \{(x, t) \in U \times \mathbb{R} : f(x) \le t\}$. -/
def epigraph {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := {p | p.fst ∈ U ∧ f p.fst ≤ p.snd}

/-- Local epigraph approximate inner ball condition $\mathrm{AIB}_V(R, \varepsilon)$. -/
def EpigraphSatisfiesAIB {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (V : Set (EuclideanSpace ℝ (Fin n))) (R ε : ℝ) : Prop :=
  ∀ y ∈ V, ∃ h : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ),
    Metric.closedBall h R ⊆ epigraph U f ∧
      Metric.infDist (graphPoint f y) (Metric.closedBall h R) ≤ ε

alias epigraphSatisfiesAIB_def := EpigraphSatisfiesAIB.eq_def

section EpigraphAPI
variable {n : ℕ} {U U₁ U₂ V V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {x y : EuclideanSpace ℝ (Fin n)}
  {p : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)} {R ε : ℝ}

theorem graphPoint_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    graphPoint f x = WithLp.toLp 2 (x, f x) := by rfl
@[simp, grind =] theorem graphPoint_fst (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (graphPoint f x).fst = x := by rfl
@[simp, grind =] theorem graphPoint_snd (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (graphPoint f x).snd = f x := by rfl
theorem norm_graphPoint_sub_sq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖graphPoint f x - graphPoint f y‖ ^ 2 = ‖x - y‖ ^ 2 + (f x - f y) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

theorem funcGraph_def (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    funcGraph U f = graphPoint f '' U := by rfl
@[simp, grind =] theorem mem_funcGraph_iff : p ∈ funcGraph U f ↔ p.fst ∈ U ∧ p.snd = f p.fst := by
  rw [funcGraph_def, Set.mem_image]
  exact ⟨fun ⟨_, hx, hxp⟩ ↦ hxp ▸ ⟨hx, rfl⟩,
    fun ⟨hx, hsnd⟩ ↦ ⟨p.fst, hx, WithLp.ofLp_injective 2 (Prod.ext rfl hsnd.symm)⟩⟩

theorem epigraph_def (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    epigraph U f = {p | p.fst ∈ U ∧ f p.fst ≤ p.snd} := by rfl
@[simp, grind =] theorem mem_epigraph_iff : p ∈ epigraph U f ↔ p.fst ∈ U ∧ f p.fst ≤ p.snd :=
  Iff.rfl
theorem graphPoint_mem_epigraph (hx : x ∈ U) : graphPoint f x ∈ epigraph U f := ⟨hx, le_rfl⟩
@[grind =] theorem graphPoint_mem_epigraph_iff : graphPoint f x ∈ epigraph U f ↔ x ∈ U :=
  ⟨fun h ↦ h.1, graphPoint_mem_epigraph⟩
theorem epigraph_mono_domain (hU : U₁ ⊆ U₂) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    epigraph U₁ f ⊆ epigraph U₂ f := fun _ hp ↦ ⟨hU hp.1, hp.2⟩
theorem isClosed_epigraph_univ (hf : Continuous f) : IsClosed (epigraph Set.univ f) := by
  have heq : epigraph Set.univ f = {q | f q.fst ≤ q.snd} := by ext q; simp
  exact heq ▸ isClosed_le (hf.comp (WithLp.continuous_fst 2 _ _)) (WithLp.continuous_snd 2 _ _)

/-- On a convex set $U$, $f$ is convex on $U$ if and only if $\mathrm{epi}(f)$ is convex. -/
theorem convexOn_iff_convex_epigraph (hU : Convex ℝ U) :
    ConvexOn ℝ U f ↔ Convex ℝ (epigraph U f) := by
  refine ⟨fun hf p hp q hq a b ha hb hab ↦ ⟨hf.1 hp.1 hq.1 ha hb hab, ?_⟩,
    fun hepi ↦ ⟨hU, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · calc f (a • p.fst + b • q.fst) ≤ a * f p.fst + b * f q.fst := by
          simpa [smul_eq_mul] using hf.2 hp.1 hq.1 ha hb hab
      _ ≤ a * p.snd + b * q.snd :=
          add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
      _ = (a • p + b • q).snd := by simp [smul_eq_mul]
  · simpa [smul_eq_mul] using
      (hepi (graphPoint_mem_epigraph hx) (graphPoint_mem_epigraph hy) ha hb hab).2

@[simp, grind =] theorem epigraphSatisfiesAIB_iff :
    EpigraphSatisfiesAIB U f V R ε ↔
      ∀ y ∈ V, ∃ h : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ),
        Metric.closedBall h R ⊆ epigraph U f ∧
          Metric.infDist (graphPoint f y) (Metric.closedBall h R) ≤ ε := Iff.rfl
theorem EpigraphSatisfiesAIB.mono_set (h : EpigraphSatisfiesAIB U f V₂ R ε) (hV : V₁ ⊆ V₂) :
    EpigraphSatisfiesAIB U f V₁ R ε := fun y hy ↦ h y (hV hy)
theorem EpigraphSatisfiesAIB.mono_domain (h : EpigraphSatisfiesAIB U₁ f V R ε) (hU : U₁ ⊆ U₂) :
    EpigraphSatisfiesAIB U₂ f V R ε := fun y hy ↦
  let ⟨c, hc_sub, hc_dist⟩ := h y hy; ⟨c, hc_sub.trans (epigraph_mono_domain hU f), hc_dist⟩
end EpigraphAPI

/-! ### 5. Convex Bodies, Convex Domains, Supporting Normals, and Hyperplanes -/

/-- A convex body in $\mathbb{R}^n$ is a compact convex set with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty
/-- A convex domain in $\mathbb{R}^n$ is a convex set with nonempty interior. -/
def IsConvexDomain {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ (interior K).Nonempty
/-- A closed convex domain in $\mathbb{R}^n$ is a closed convex set with nonempty interior. -/
def IsClosedConvexDomain {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (interior K).Nonempty
/-- An inward supporting unit normal $\nu \in \mathbb{S}^{n-1}$ to $K$ at $x$. -/
def IsInwardUnitNormal {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ ∀ y ∈ K, 0 ≤ ⟪y - x, ν⟫_ℝ
/-- Affine hyperplane $\{y \in \mathbb{R}^n : \langle y - x, \nu \rangle = 0\}$. -/
def supportingHyperplane {n : ℕ} (x ν : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := {y | ⟪y - x, ν⟫_ℝ = 0}
/-- Supporting hyperplane of $K$ at $x$ directed by an inward supporting unit normal. -/
def IsSupportingHyperplane {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (H : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ν, IsInwardUnitNormal K x ν ∧ H = supportingHyperplane x ν
/-- Supporting hyperplane of $f : U \to \mathbb{R}$ at $x$ (via $\mathrm{epi}(f)$ at
$\Gamma_f(x)$). -/
def IsFuncSupportingHyperplane {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (H : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))) : Prop :=
  ∃ ν : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ), ν ∈ Metric.sphere 0 1 ∧
    (∀ p ∈ epigraph U f, 0 ≤ ⟪p - graphPoint f x, ν⟫_ℝ) ∧ H = {p | ⟪p - graphPoint f x, ν⟫_ℝ = 0}

alias isConvexBody_def := IsConvexBody.eq_def
alias isConvexDomain_def := IsConvexDomain.eq_def
alias isClosedConvexDomain_def := IsClosedConvexDomain.eq_def
alias isInwardUnitNormal_def := IsInwardUnitNormal.eq_def
alias isSupportingHyperplane_def := IsSupportingHyperplane.eq_def
alias isFuncSupportingHyperplane_def := IsFuncSupportingHyperplane.eq_def

section SupportingHyperplaneAPI
variable {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))} {x y ν : EuclideanSpace ℝ (Fin n)}
  {H : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {Hf : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))}

@[simp, grind =] theorem isConvexBody_iff :
    IsConvexBody K ↔ Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty := Iff.rfl
@[simp, grind =] theorem isConvexDomain_iff :
    IsConvexDomain K ↔ Convex ℝ K ∧ (interior K).Nonempty := Iff.rfl
@[simp, grind =] theorem isClosedConvexDomain_iff :
    IsClosedConvexDomain K ↔ IsClosed K ∧ Convex ℝ K ∧ (interior K).Nonempty := Iff.rfl
theorem IsConvexBody.isClosedConvexDomain (h : IsConvexBody K) : IsClosedConvexDomain K :=
  ⟨h.2.1.isClosed, h.1, h.2.2⟩
theorem IsClosedConvexDomain.isConvexDomain (h : IsClosedConvexDomain K) : IsConvexDomain K :=
  ⟨h.2.1, h.2.2⟩
theorem IsConvexDomain.isClosedConvexDomain_closure (h : IsConvexDomain K) :
    IsClosedConvexDomain (closure K) :=
  ⟨isClosed_closure, h.1.closure, h.2.mono (interior_mono subset_closure)⟩
@[simp, grind =] theorem isInwardUnitNormal_iff :
    IsInwardUnitNormal K x ν ↔
      ν ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧ ∀ y ∈ K, 0 ≤ ⟪y - x, ν⟫_ℝ := Iff.rfl
theorem IsInwardUnitNormal.norm_eq_one (h : IsInwardUnitNormal K x ν) : ‖ν‖ = 1 := by
  simpa using h.1
theorem supportingHyperplane_def (x ν : EuclideanSpace ℝ (Fin n)) :
    supportingHyperplane x ν = {y | ⟪y - x, ν⟫_ℝ = 0} := by rfl
@[simp, grind =] theorem mem_supportingHyperplane_iff :
    y ∈ supportingHyperplane x ν ↔ ⟪y - x, ν⟫_ℝ = 0 := Iff.rfl
theorem self_mem_supportingHyperplane (x ν : EuclideanSpace ℝ (Fin n)) :
    x ∈ supportingHyperplane x ν := by simp
@[simp, grind =] theorem isSupportingHyperplane_iff :
    IsSupportingHyperplane K x H ↔ ∃ ν, IsInwardUnitNormal K x ν ∧ H = supportingHyperplane x ν :=
  Iff.rfl
@[simp, grind =] theorem isFuncSupportingHyperplane_iff :
    IsFuncSupportingHyperplane U f x Hf ↔
      ∃ ν : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ), ν ∈ Metric.sphere 0 1 ∧
        (∀ p ∈ epigraph U f, 0 ≤ ⟪p - graphPoint f x, ν⟫_ℝ) ∧
        Hf = {p | ⟪p - graphPoint f x, ν⟫_ℝ = 0} := Iff.rfl
end SupportingHyperplaneAPI

/-! ### 6. $C^{1,\alpha}$ Spaces, Open Cylinders, and Boundary Hypersurface Regularity -/

/-- $C^{1,\alpha}(U)$: $f \in C^1(U)$ with $\alpha$-Hölder gradient on $U$ ($L > 0$). -/
def IsC1AlphaOn {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 1 f U ∧
    ∃ L > 0, ∀ x ∈ U, ∀ y ∈ U, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ ^ α
/-- Local $C^{1,\alpha}$ regularity on $U$. -/
def IsC1AlphaLocOn {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ U, ∀ δ > 0, Metric.closedBall x δ ⊆ U → IsC1AlphaOn α f (Metric.ball x δ)
/-- Local $C^{1,\alpha}$ regularity on $\mathbb{R}^n$, denoted
$C^{1,\alpha}_{\mathrm{loc}}(\mathbb{R}^n)$. -/
def IsC1AlphaLoc {n : ℕ} (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsC1AlphaLocOn α f Set.univ
/-- Open bounded cylinder $C(x, v, R, M) = \{x + u + t v : u \in \{v\}^\perp, \|u\| < R,
|t| < M\}$. -/
def openCylinder {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (R M : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ u ∈ (ℝ ∙ v)ᗮ, ∃ t : ℝ, ‖u‖ < R ∧ |t| < M ∧ z = x + u + t • v}
/-- Symmetric open bounded cylinder $C(x, v, M) = C(x, v, M, M)$. -/
def openSymmetricCylinder {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := openCylinder x v M M
/-- Orthogonal boundary graph chart condition at $x$ in direction $v \in \mathbb{S}^{n-1}$. -/
def HasBoundaryChartAt {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (x v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
    (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) : Prop :=
  v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
    0 < R ∧ 0 < M ∧ Φ (WithLp.toLp 2 (0, 1)) = v ∧
    ({p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) | ‖p.fst‖ < R ∧ |p.snd| < M} ∩
        (fun z ↦ Φ.symm (z - x)) '' frontier U =
      {WithLp.toLp 2 (y', f y') | y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R}) ∧
    ({p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) | ‖p.fst‖ < R ∧ |p.snd| < M} ∩
        (fun z ↦ Φ.symm (z - x)) '' closure U =
      {WithLp.toLp 2 (y', t) | (y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
        (t : ℝ) (_ : f y' ≤ t ∧ t < M)})
/-- Topological hypersurface boundary condition for $\partial U \subseteq \mathbb{R}^n$. -/
def IsHypersurfaceBoundary {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier U, ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
    (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ), HasBoundaryChartAt U x v R M Φ f
/-- Convex hypersurface boundary condition for $\partial U \subseteq \mathbb{R}^n$. -/
def IsConvexHypersurfaceBoundary {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier U, ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
    (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    HasBoundaryChartAt U x v R M Φ f ∧ ConvexOn ℝ (Metric.ball 0 R) f
/-- $C^1$ hypersurface boundary condition for $\partial U \subseteq \mathbb{R}^n$. -/
def IsC1HypersurfaceBoundary {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier U, ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
    (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    HasBoundaryChartAt U x v R M Φ f ∧ ContDiffOn ℝ 1 f (Metric.ball 0 R)
/-- $C^{1,\alpha}$ hypersurface boundary condition for $\partial U \subseteq \mathbb{R}^n$. -/
def IsC1AlphaHypersurfaceBoundary {n : ℕ} (α : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ frontier U, ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
    (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
    HasBoundaryChartAt U x v R M Φ f ∧ IsC1AlphaOn α f (Metric.ball 0 R)

alias isC1AlphaOn_def := IsC1AlphaOn.eq_def
alias isC1AlphaLocOn_def := IsC1AlphaLocOn.eq_def
alias isC1AlphaLoc_def := IsC1AlphaLoc.eq_def
alias hasBoundaryChartAt_def := HasBoundaryChartAt.eq_def
alias isHypersurfaceBoundary_def := IsHypersurfaceBoundary.eq_def
alias isConvexHypersurfaceBoundary_def := IsConvexHypersurfaceBoundary.eq_def
alias isC1HypersurfaceBoundary_def := IsC1HypersurfaceBoundary.eq_def
alias isC1AlphaHypersurfaceBoundary_def := IsC1AlphaHypersurfaceBoundary.eq_def

section BoundaryAPI
variable {n : ℕ} {α R R' M : ℝ} {U V : Set (EuclideanSpace ℝ (Fin n))}
  {g : EuclideanSpace ℝ (Fin n) → ℝ} {x v z : EuclideanSpace ℝ (Fin n)}
  {Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}

@[simp, grind =] theorem isC1AlphaOn_iff :
    IsC1AlphaOn α g U ↔ ContDiffOn ℝ 1 g U ∧
      ∃ L > 0, ∀ x ∈ U, ∀ y ∈ U, ‖gradient g x - gradient g y‖ ≤ L * ‖x - y‖ ^ α := Iff.rfl
theorem IsC1AlphaOn.mono (hg : IsC1AlphaOn α g V) (hUV : U ⊆ V) : IsC1AlphaOn α g U :=
  let ⟨hdiff, L, hL, hhold⟩ := hg
  ⟨hdiff.mono hUV, L, hL, fun x hx y hy ↦ hhold x (hUV hx) y (hUV hy)⟩
@[simp, grind =] theorem isC1AlphaLocOn_iff :
    IsC1AlphaLocOn α g U ↔
      ∀ x ∈ U, ∀ δ > 0, Metric.closedBall x δ ⊆ U → IsC1AlphaOn α g (Metric.ball x δ) := Iff.rfl
theorem IsC1AlphaLocOn.mono (hg : IsC1AlphaLocOn α g V) (hUV : U ⊆ V) : IsC1AlphaLocOn α g U :=
  fun x hx δ hδ hsub ↦ hg x (hUV hx) δ hδ (hsub.trans hUV)
@[simp, grind =] theorem isC1AlphaLoc_iff :
    IsC1AlphaLoc α g ↔ IsC1AlphaLocOn α g Set.univ := Iff.rfl
theorem isC1AlphaLoc_iff_forall_ball :
    IsC1AlphaLoc α g ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ → IsC1AlphaOn α g (Metric.ball x δ) := by
  simp [IsC1AlphaLoc, IsC1AlphaLocOn]

theorem openCylinder_def (x v : EuclideanSpace ℝ (Fin n)) (R M : ℝ) :
    openCylinder x v R M =
      {z | ∃ u ∈ (ℝ ∙ v)ᗮ, ∃ t : ℝ, ‖u‖ < R ∧ |t| < M ∧ z = x + u + t • v} := by rfl
@[simp, grind =] theorem mem_openCylinder_iff :
    z ∈ openCylinder x v R M ↔
      ∃ u ∈ (ℝ ∙ v)ᗮ, ∃ t : ℝ, ‖u‖ < R ∧ |t| < M ∧ z = x + u + t • v := Iff.rfl
theorem openSymmetricCylinder_def (x v : EuclideanSpace ℝ (Fin n)) (M : ℝ) :
    openSymmetricCylinder x v M = openCylinder x v M M := by rfl
@[simp, grind =] theorem mem_openSymmetricCylinder_iff :
    z ∈ openSymmetricCylinder x v M ↔ z ∈ openCylinder x v M M := Iff.rfl
theorem self_mem_openCylinder (x v : EuclideanSpace ℝ (Fin n)) (hR : 0 < R) (hM : 0 < M) :
    x ∈ openCylinder x v R M :=
  ⟨0, Submodule.zero_mem _, 0, by simpa using hR, by simpa using hM, by simp⟩

theorem mem_openCylinder_iff_of_norm_eq_one (hv : ‖v‖ = 1) :
    z ∈ openCylinder x v R M ↔
      ‖(z - x) - ⟪z - x, v⟫_ℝ • v‖ < R ∧ |⟪z - x, v⟫_ℝ| < M := by
  refine ⟨?_, fun ⟨huR, htM⟩ ↦ ⟨(z - x) - ⟪z - x, v⟫_ℝ • v, ?_, ⟪z - x, v⟫_ℝ, huR, htM, by abel⟩⟩
  · rintro ⟨u, hu, t, huR, htM, rfl⟩
    have huv : ⟪u, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu
    have hsub : x + u + t • v - x = u + t • v := by abel
    have hinner : ⟪u + t • v, v⟫_ℝ = t := by
      rw [inner_add_left, huv, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hv]; simp
    rw [hsub, hinner, add_sub_cancel_right]; exact ⟨huR, htM⟩
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hv]; simp

theorem isOpen_openCylinder (hv : ‖v‖ = 1) : IsOpen (openCylinder x v R M) := by
  have heq : openCylinder x v R M =
      {z | ‖(z - x) - ⟪z - x, v⟫_ℝ • v‖ < R} ∩ {z | |⟪z - x, v⟫_ℝ| < M} :=
    Set.ext fun _ ↦ mem_openCylinder_iff_of_norm_eq_one hv
  exact heq ▸ (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- Any point on the topological frontier of a subset of $\mathbb{R}^n$ forces $n \ge 1$. -/
theorem pos_of_mem_frontier (hx : x ∈ frontier U) : 0 < n := by
  by_contra hn; have hn0 := Nat.eq_zero_of_not_pos hn; subst hn0
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ U
  · exact absurd hx (by rw [show U = Set.univ by ext y; simp [Subsingleton.elim y 0, h0]]; simp)
  · exact absurd hx (by rw [show U = ∅ by ext y; simp [Subsingleton.elim y 0, h0]]; simp)

@[simp, grind =] theorem hasBoundaryChartAt_iff :
    HasBoundaryChartAt U x v R M Φ f ↔
      v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        0 < R ∧ 0 < M ∧ Φ (WithLp.toLp 2 (0, 1)) = v ∧
        ({p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) | ‖p.fst‖ < R ∧ |p.snd| < M} ∩
            (fun z ↦ Φ.symm (z - x)) '' frontier U =
          {WithLp.toLp 2 (y', f y') |
            y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R}) ∧
        ({p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) | ‖p.fst‖ < R ∧ |p.snd| < M} ∩
            (fun z ↦ Φ.symm (z - x)) '' closure U =
          {WithLp.toLp 2 (y', t) | (y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
            (t : ℝ) (_ : f y' ≤ t ∧ t < M)}) := Iff.rfl
@[simp, grind =] theorem isHypersurfaceBoundary_iff :
    IsHypersurfaceBoundary U ↔ ∀ x ∈ frontier U, ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
      (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ), HasBoundaryChartAt U x v R M Φ f := Iff.rfl
@[simp, grind =] theorem isConvexHypersurfaceBoundary_iff :
    IsConvexHypersurfaceBoundary U ↔ ∀ x ∈ frontier U, ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
      (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      HasBoundaryChartAt U x v R M Φ f ∧ ConvexOn ℝ (Metric.ball 0 R) f := Iff.rfl
@[simp, grind =] theorem isC1HypersurfaceBoundary_iff :
    IsC1HypersurfaceBoundary U ↔ ∀ x ∈ frontier U, ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
      (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      HasBoundaryChartAt U x v R M Φ f ∧ ContDiffOn ℝ 1 f (Metric.ball 0 R) := Iff.rfl
@[simp, grind =] theorem isC1AlphaHypersurfaceBoundary_iff :
    IsC1AlphaHypersurfaceBoundary α U ↔ ∀ x ∈ frontier U,
      ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
        (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
        HasBoundaryChartAt U x v R M Φ f ∧ IsC1AlphaOn α f (Metric.ball 0 R) := Iff.rfl

theorem HasBoundaryChartAt.mem_openCylinder_iff (h : HasBoundaryChartAt U x v R M Φ f) :
    z ∈ openCylinder x v R M ↔ ‖(Φ.symm (z - x)).fst‖ < R ∧ |(Φ.symm (z - x)).snd| < M := by
  have hv : ‖v‖ = 1 := by simpa using h.1
  rw [mem_openCylinder_iff_of_norm_eq_one hv]
  set p := Φ.symm (z - x)
  have hzx : z - x = Φ p := (Φ.apply_symm_apply (z - x)).symm
  have hinner : ⟪z - x, v⟫_ℝ = p.snd := by
    rw [hzx, ← h.2.2.2.1, Φ.inner_map_map, WithLp.prod_inner_apply]; simp
  have hfst_decomp : p - p.snd • WithLp.toLp 2 (0, 1) = WithLp.toLp 2 (p.fst, 0) :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
  have hnorm : ‖(z - x) - ⟪z - x, v⟫_ℝ • v‖ = ‖p.fst‖ := by
    rw [hinner, hzx, ← h.2.2.2.1, ← map_smul, ← map_sub, Φ.norm_map, hfst_decomp,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
  rw [hnorm, hinner]

theorem HasBoundaryChartAt.image_openCylinder (h : HasBoundaryChartAt U x v R M Φ f) :
    (fun z ↦ Φ.symm (z - x)) '' openCylinder x v R M =
      {p : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) | ‖p.fst‖ < R ∧ |p.snd| < M} := by
  ext p; refine ⟨?_, fun hp ↦ ⟨x + Φ p, h.mem_openCylinder_iff.mpr (by simpa using hp), by simp⟩⟩
  rintro ⟨z, hz, rfl⟩; exact h.mem_openCylinder_iff.mp hz

private theorem eq_image_add_of_image_symm_sub {S : Set (EuclideanSpace ℝ (Fin n))}
    {T : Set (WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))}
    (heq : (fun z ↦ Φ.symm (z - x)) '' S = T) : S = (fun p ↦ x + Φ p) '' T := by
  ext z; rw [← heq]; refine ⟨fun hz ↦ ⟨_, ⟨z, hz, rfl⟩, by simp⟩, ?_⟩
  rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw

theorem HasBoundaryChartAt.openCylinder_inter_frontier (h : HasBoundaryChartAt U x v R M Φ f) :
    openCylinder x v R M ∩ frontier U =
      (fun y' ↦ x + Φ (WithLp.toLp 2 (y', f y'))) ''
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R := by
  have hinj : Function.Injective (fun z ↦ Φ.symm (z - x)) :=
    fun _ _ hz ↦ sub_left_injective (Φ.symm.injective hz)
  have himg : (fun z ↦ Φ.symm (z - x)) '' (openCylinder x v R M ∩ frontier U) =
      (fun y' ↦ WithLp.toLp 2 (y', f y')) '' Metric.ball 0 R := by
    rw [Set.image_inter hinj, h.image_openCylinder, h.2.2.2.2.1]; rfl
  rw [eq_image_add_of_image_symm_sub himg, Set.image_image]

theorem HasBoundaryChartAt.openCylinder_inter_closure (h : HasBoundaryChartAt U x v R M Φ f) :
    openCylinder x v R M ∩ closure U =
      {x + Φ (WithLp.toLp 2 (y', t)) |
        (y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
        (t : ℝ) (_ : f y' ≤ t ∧ t < M)} := by
  have hinj : Function.Injective (fun z ↦ Φ.symm (z - x)) :=
    fun _ _ hz ↦ sub_left_injective (Φ.symm.injective hz)
  have himg : (fun z ↦ Φ.symm (z - x)) '' (openCylinder x v R M ∩ closure U) =
      {WithLp.toLp 2 (y', t) | (y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R)
        (t : ℝ) (_ : f y' ≤ t ∧ t < M)} := by
    rw [Set.image_inter hinj, h.image_openCylinder, h.2.2.2.2.2]
  rw [eq_image_add_of_image_symm_sub himg]; ext z; constructor
  · rintro ⟨_, ⟨y', hy', t, ht, rfl⟩, rfl⟩; exact ⟨y', hy', t, ht, rfl⟩
  · rintro ⟨y', hy', t, ht, rfl⟩; exact ⟨_, ⟨y', hy', t, ht, rfl⟩, rfl⟩

theorem HasBoundaryChartAt.apply_zero (h : HasBoundaryChartAt U x v R M Φ f)
    (hx : x ∈ frontier U) : f 0 = 0 := by
  have h0_mem : (0 : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) ∈
      {p | ‖p.fst‖ < R ∧ |p.snd| < M} ∩ (fun z ↦ Φ.symm (z - x)) '' frontier U :=
    ⟨⟨by simpa using h.2.1, by simpa using h.2.2.1⟩, x, hx, by simp⟩
  rw [h.2.2.2.2.1] at h0_mem; rcases h0_mem with ⟨y', -, hy'0⟩
  have hy'_fst : y' = 0 := by simpa using congrArg WithLp.fst hy'0
  have hy'_snd : f y' = 0 := by simpa using congrArg WithLp.snd hy'0
  rwa [hy'_fst] at hy'_snd

theorem HasBoundaryChartAt.abs_lt (h : HasBoundaryChartAt U x v R M Φ f)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ Metric.ball 0 R) : |f y'| < M := by
  have hmem : WithLp.toLp 2 (y', f y') ∈
      {WithLp.toLp 2 (z', f z') | z' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R} :=
    ⟨y', hy', rfl⟩
  rw [← h.2.2.2.2.1] at hmem; simpa using hmem.1.2

theorem HasBoundaryChartAt.mem_frontier (h : HasBoundaryChartAt U x v R M Φ f)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ Metric.ball 0 R) :
    x + Φ (WithLp.toLp 2 (y', f y')) ∈ frontier U :=
  ((Set.ext_iff.mp h.openCylinder_inter_frontier _).mpr ⟨y', hy', rfl⟩).2
theorem HasBoundaryChartAt.mem_closure (h : HasBoundaryChartAt U x v R M Φ f)
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ Metric.ball 0 R)
    {t : ℝ} (ht₁ : f y' ≤ t) (ht₂ : t < M) :
    x + Φ (WithLp.toLp 2 (y', t)) ∈ closure U :=
  ((Set.ext_iff.mp h.openCylinder_inter_closure _).mpr ⟨y', hy', t, ⟨ht₁, ht₂⟩, rfl⟩).2

theorem HasBoundaryChartAt.mono_radius (h : HasBoundaryChartAt U x v R M Φ f)
    (hR' : 0 < R') (hle : R' ≤ R) : HasBoundaryChartAt U x v R' M Φ f := by
  refine ⟨h.1, hR', h.2.2.1, h.2.2.2.1, Set.ext fun p ↦ ⟨fun hp ↦ ?_, ?_⟩,
    Set.ext fun p ↦ ⟨fun hp ↦ ?_, ?_⟩⟩
  · rcases (Set.ext_iff.mp h.2.2.2.2.1 p).mp ⟨⟨hp.1.1.trans_le hle, hp.1.2⟩, hp.2⟩ with
      ⟨y', -, rfl⟩
    exact ⟨y', by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1, rfl⟩
  · rintro ⟨y', hy', rfl⟩
    have hpR := (Set.ext_iff.mp h.2.2.2.2.1 _).mpr ⟨y', Metric.ball_subset_ball hle hy', rfl⟩
    exact ⟨⟨by simpa [Metric.mem_ball, dist_zero_right] using hy', hpR.1.2⟩, hpR.2⟩
  · rcases (Set.ext_iff.mp h.2.2.2.2.2 p).mp ⟨⟨hp.1.1.trans_le hle, hp.1.2⟩, hp.2⟩ with
      ⟨y', -, t, ht, rfl⟩
    exact ⟨y', by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1, t, ht, rfl⟩
  · rintro ⟨y', hy', t, ht, rfl⟩
    have hpR := (Set.ext_iff.mp h.2.2.2.2.2 _).mpr ⟨y', Metric.ball_subset_ball hle hy', t, ht, rfl⟩
    exact ⟨⟨by simpa [Metric.mem_ball, dist_zero_right] using hy', hpR.1.2⟩, hpR.2⟩

theorem IsConvexHypersurfaceBoundary.isHypersurfaceBoundary
    (h : IsConvexHypersurfaceBoundary U) : IsHypersurfaceBoundary U :=
  fun x hx ↦ let ⟨v, R, M, Φ, f, hchart, _⟩ := h x hx; ⟨v, R, M, Φ, f, hchart⟩
theorem IsC1HypersurfaceBoundary.isHypersurfaceBoundary
    (h : IsC1HypersurfaceBoundary U) : IsHypersurfaceBoundary U :=
  fun x hx ↦ let ⟨v, R, M, Φ, f, hchart, _⟩ := h x hx; ⟨v, R, M, Φ, f, hchart⟩
theorem IsC1AlphaHypersurfaceBoundary.isC1HypersurfaceBoundary
    (h : IsC1AlphaHypersurfaceBoundary α U) : IsC1HypersurfaceBoundary U :=
  fun x hx ↦ let ⟨v, R, M, Φ, f, hchart, hf⟩ := h x hx; ⟨v, R, M, Φ, f, hchart, hf.1⟩
end BoundaryAPI

/-! ### 7. Convex Envelope and Coercivity -/

/-- Existence of an affine minorant $\langle a, x \rangle + b \le f(x)$ on $\mathbb{R}^n$. -/
def HasAffineMinorant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, ⟪a, x⟫_ℝ + b ≤ f x
/-- Convex envelope $\mathrm{conv}(f)(x) = \sup\{g(x) : g \le f,\; g \text{ convex}\}$. -/
noncomputable def convexEnvelope {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {y : ℝ | ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
    ConvexOn ℝ Set.univ g ∧ (∀ z, g z ≤ f z) ∧ y = g x}
/-- Coercivity at infinity: $f(x) \to +\infty$ along the cocompact filter on $\mathbb{R}^n$. -/
def IsCoercive {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop

alias hasAffineMinorant_def := HasAffineMinorant.eq_def
alias isCoercive_def := IsCoercive.eq_def

section ConvexEnvelopeAPI
variable {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}

@[simp, grind =] theorem hasAffineMinorant_iff :
    HasAffineMinorant f ↔ ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ), ∀ x, ⟪a, x⟫_ℝ + b ≤ f x :=
  Iff.rfl
theorem HasAffineMinorant.exists_convexOn_le (hf : HasAffineMinorant f) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ x, g x ≤ f x := by
  rcases hf with ⟨a, b, hab⟩
  refine ⟨fun x ↦ ⟪a, x⟫_ℝ + b, ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ ?_⟩, hab⟩
  have h1 : b = (u + v) * b := by rw [huv, one_mul]
  simp only [smul_eq_mul, inner_add_right, inner_smul_right]; linarith
theorem HasAffineMinorant.add_const (hf : HasAffineMinorant f) (c : ℝ) :
    HasAffineMinorant (fun x ↦ f x + c) :=
  let ⟨a, b, hab⟩ := hf; ⟨a, b + c, fun x ↦ by linarith [hab x]⟩
theorem convexEnvelope_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    convexEnvelope f x = sSup {y : ℝ | ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ g ∧ (∀ z, g z ≤ f z) ∧ y = g x} := by rfl

private theorem convexMinorantSet_bddAbove (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove {y : ℝ | ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ g ∧ (∀ z, g z ≤ f z) ∧ y = g x} :=
  ⟨f x, by rintro _ ⟨g, -, hg_le, rfl⟩; exact hg_le x⟩
private theorem convexMinorantSet_nonempty (hf : HasAffineMinorant f)
    (x : EuclideanSpace ℝ (Fin n)) :
    {y : ℝ | ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ g ∧ (∀ z, g z ≤ f z) ∧ y = g x}.Nonempty :=
  let ⟨g, hg_conv, hg_le⟩ := hf.exists_convexOn_le; ⟨g x, g, hg_conv, hg_le, rfl⟩

theorem convexEnvelope_le_self (hf : HasAffineMinorant f) (x : EuclideanSpace ℝ (Fin n)) :
    convexEnvelope f x ≤ f x :=
  csSup_le (convexMinorantSet_nonempty hf x) (by rintro _ ⟨g, -, hg_le, rfl⟩; exact hg_le x)
theorem le_convexEnvelope_of_convexOn (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_le : ∀ z, g z ≤ f z) (x : EuclideanSpace ℝ (Fin n)) :
    g x ≤ convexEnvelope f x :=
  le_csSup (convexMinorantSet_bddAbove f x) ⟨g, hg_conv, hg_le, rfl⟩
theorem convexOn_convexEnvelope (hf : HasAffineMinorant f) :
    ConvexOn ℝ Set.univ (convexEnvelope f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦
    csSup_le (convexMinorantSet_nonempty hf (a • x + b • y)) ?_⟩
  rintro _ ⟨g, hg_conv, hg_le, rfl⟩
  calc g (a • x + b • y) ≤ a • g x + b • g y := hg_conv.2 trivial trivial ha hb hab
    _ ≤ a • convexEnvelope f x + b • convexEnvelope f y := by
      simp only [smul_eq_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_convexEnvelope_of_convexOn hg_conv hg_le x) ha)
        (mul_le_mul_of_nonneg_left (le_convexEnvelope_of_convexOn hg_conv hg_le y) hb)

private theorem convexOn_univ_add_const (hg : ConvexOn ℝ Set.univ g) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ g z + c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hxy : g (a • x + b • y) ≤ a * g x + b * g y := by
    simpa [smul_eq_mul] using hg.2 trivial trivial ha hb hab
  have hc : c = (a + b) * c := by rw [hab, one_mul]
  simp only [smul_eq_mul]; linarith

theorem convexEnvelope_add_const (hf : HasAffineMinorant f) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    convexEnvelope (fun z ↦ f z + c) x = convexEnvelope f x + c := by
  refine le_antisymm (csSup_le (convexMinorantSet_nonempty (hf.add_const c) x) ?_)
    (le_convexEnvelope_of_convexOn (convexOn_univ_add_const (convexOn_convexEnvelope hf) c)
      (fun z ↦ by linarith [convexEnvelope_le_self hf z]) x)
  rintro _ ⟨g, hg_conv, hg_le, rfl⟩
  have hle := le_convexEnvelope_of_convexOn (f := f) (convexOn_univ_add_const hg_conv (-c))
    (fun z ↦ by linarith [hg_le z]) x
  linarith

@[simp, grind =] theorem isCoercive_iff :
    IsCoercive f ↔ Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop :=
  Iff.rfl
theorem isCoercive_iff_norm : IsCoercive f ↔ ∀ A : ℝ, ∃ M > 0, ∀ x, M ≤ ‖x‖ → A < f x := by
  rw [IsCoercive, Filter.tendsto_atTop]
  refine ⟨fun h A ↦ ?_, fun h b ↦ ?_⟩
  · have hmem : {x | A < f x} ∈ Filter.cocompact (EuclideanSpace ℝ (Fin n)) := by
      filter_upwards [h (A + 1)] with x hx; linarith
    obtain ⟨r, hr⟩ :=
      (Metric.mem_cocompact_iff_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin n))).mp hmem
    refine ⟨max r 0 + 1, by positivity, fun x hx ↦ hr ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [le_max_left r 0]
  · obtain ⟨M, -, hM⟩ := h b
    refine Metric.mem_cocompact_of_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin n)) ⟨M, ?_⟩
    intro x hx; rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact (hM x hx.le).le

theorem IsCoercive.add_const (hf : IsCoercive f) (c : ℝ) : IsCoercive (fun x ↦ f x + c) := by
  rw [isCoercive_iff_norm] at hf ⊢
  exact fun A ↦ let ⟨M, hM_pos, hM⟩ := hf (A - c); ⟨M, hM_pos, fun x hx ↦ by linarith [hM x hx]⟩
theorem IsCoercive.exists_forall_le_of_continuous (hcoer : IsCoercive f) (hcont : Continuous f) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ x, f x₀ ≤ f x := by
  obtain ⟨M, hM_pos, hM⟩ := isCoercive_iff_norm.mp hcoer (f 0)
  obtain ⟨x₀, -, hx₀_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) M).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hM_pos.le) hcont.continuousOn
  have hx₀_le_zero : f x₀ ≤ f 0 := hx₀_min (Metric.mem_closedBall_self hM_pos.le)
  refine ⟨x₀, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ M
  · exact hx₀_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  · exact hx₀_le_zero.trans (hM x (le_of_not_ge hx)).le
theorem IsCoercive.hasAffineMinorant_of_continuous (hcoer : IsCoercive f) (hcont : Continuous f) :
    HasAffineMinorant f :=
  let ⟨x₀, hx₀⟩ := hcoer.exists_forall_le_of_continuous hcont
  ⟨0, f x₀, fun x ↦ by simpa using hx₀ x⟩
end ConvexEnvelopeAPI

end Papers.arxiv_2610_36238
