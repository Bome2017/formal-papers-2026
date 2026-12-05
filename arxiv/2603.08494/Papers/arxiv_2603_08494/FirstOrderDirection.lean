module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changkai Li, "First-Order Geometry,
   Spectral Compression, and Structural Compatibility under Bounded Computation",
   arXiv:2603.08494, https://arxiv.org/abs/2603.08494. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_08494.GeometricSetting
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# First-Order Constrained Optimal Direction

Formalization of Section 4 (Theorem 1) of Changkai Li, *First-Order Geometry, Spectral Compression,
and Structural Compatibility under Bounded Computation* (`arXiv:2603.08494`).

## Main declarations

* `Papers.arxiv_2603_08494.computationalEffort`: the quadratic effort functional `⟪v, H_C v⟫`,
  with `Papers.arxiv_2603_08494.computationalEffort_def` and
  `Papers.arxiv_2603_08494.computationalEffort_apply`.
* `Papers.arxiv_2603_08494.effortInner`: the effort semi-inner product `⟪u, H_C v⟫`, with
  `Papers.arxiv_2603_08494.effortInner_def`, `Papers.arxiv_2603_08494.effortInner_apply`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.effortInner_sq_le`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.effortInner_le_mul_sqrt`, and
  `Papers.arxiv_2603_08494.IsCompGeometryOp.effortInner_eq_sqrt_mul_sqrt_iff`.
* `Papers.arxiv_2603_08494.admissibleDirections`: the unit-effort reachable set
  `{v ∈ V | computationalEffort H_C v = 1}`, with
  `Papers.arxiv_2603_08494.admissibleDirections_def` and
  `Papers.arxiv_2603_08494.mem_admissibleDirections_iff`.
* `Papers.arxiv_2603_08494.optimalDirectionNormalized`: the normalized pseudoinverse-weighted
  gradient `H_C.moorePenroseInverse g` scaled to unit computational effort, with
  `Papers.arxiv_2603_08494.optimalDirectionNormalized_def`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.optimalDirectionNormalized_mem_admissibleDirections`,
  and `Papers.arxiv_2603_08494.IsCompGeometryOp.inner_optimalDirectionNormalized`.
* `Papers.arxiv_2603_08494.IsCompGeometryOp.inner_le_inner_optimalDirectionNormalized`,
  `Papers.arxiv_2603_08494.IsCompGeometryOp.isMaximizer_admissibleDirections_iff_eq`, and
  `Papers.arxiv_2603_08494.IsCompGeometryOp.isMaximizer_admissibleDirections_iff_ray`:
  characterization of maximizers of the first-order variational problem over `admissibleDirections`.
* `Papers.arxiv_2603_08494.IsCompGeometryOp.inner_eq_zero_of_apply_eq_zero`: vanishing payoff
  variation on `admissibleDirections` when `H_C g = 0`.
* `Papers.arxiv_2603_08494.firstOrderOptimalDirection`,
  `Papers.arxiv_2603_08494.firstOrderNullDirection`, and
  `Papers.arxiv_2603_08494.exists_curve_firstOrderOptimalDirection`: Riemannian manifold versions
  of Theorem 1 with first-order payoff derivatives along curves.

## Source correspondence

Corresponds to `main.tex` (lines 250–391):
* Section 4.1 ("Computational Effort Geometry", lines 252–280): `computationalEffort`,
  `admissibleDirections`.
* Section 4.2 ("First-Order Admissible Strategy Direction Problem", lines 281–293): variational
  problem `max_{Δθ ∈ D_θ} ⟪g, Δθ⟫`.
* Section 4.3–4.4 ("Main Result" and "Proof", Theorem 1, "First-Order Constrained Optimal
  Direction", lines 294–391): `effortInner`, Cauchy–Schwarz and equality characterization in
  `effortInner`, `optimalDirectionNormalized`,
  `IsCompGeometryOp.isMaximizer_admissibleDirections_iff_eq`,
  `IsCompGeometryOp.isMaximizer_admissibleDirections_iff_ray`,
  `IsCompGeometryOp.inner_eq_zero_of_apply_eq_zero`, `firstOrderOptimalDirection`,
  `firstOrderNullDirection`, and `exists_curve_firstOrderOptimalDirection`.
-/

@[expose] public section

namespace Papers.arxiv_2603_08494

open Bundle
open scoped Manifold

section EffortGeometry

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The computational effort functional `E(v) := ⟪v, H_C v⟫` associated with an operator
`H_C : W →ₗ[ℝ] W`. -/
def computationalEffort (H_C : W →ₗ[ℝ] W) (v : W) : ℝ :=
  inner ℝ v (H_C v)

/-- Unfolding lemma for `computationalEffort`. -/
theorem computationalEffort_def (H_C : W →ₗ[ℝ] W) :
    computationalEffort H_C = fun v ↦ inner ℝ v (H_C v) :=
  rfl

/-- Evaluation formula for `computationalEffort`. -/
@[simp, grind =]
theorem computationalEffort_apply (H_C : W →ₗ[ℝ] W) (v : W) :
    computationalEffort H_C v = inner ℝ v (H_C v) :=
  rfl

/-- Effort scales quadratically under scalar multiplication. -/
theorem computationalEffort_smul (H_C : W →ₗ[ℝ] W) (c : ℝ) (v : W) :
    computationalEffort H_C (c • v) = c ^ 2 * computationalEffort H_C v := by
  simp only [computationalEffort_apply, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

/-- Effort vanishes at `0`. -/
theorem computationalEffort_zero (H_C : W →ₗ[ℝ] W) :
    computationalEffort H_C 0 = 0 := by
  simp [computationalEffort_apply]

/-- The computational effort semi-inner product `⟪u, H_C v⟫`. -/
def effortInner (H_C : W →ₗ[ℝ] W) (u v : W) : ℝ :=
  inner ℝ u (H_C v)

/-- Unfolding lemma for `effortInner`. -/
theorem effortInner_def (H_C : W →ₗ[ℝ] W) :
    effortInner H_C = fun u v ↦ inner ℝ u (H_C v) :=
  rfl

/-- Evaluation formula for `effortInner`. -/
@[simp, grind =]
theorem effortInner_apply (H_C : W →ₗ[ℝ] W) (u v : W) :
    effortInner H_C u v = inner ℝ u (H_C v) :=
  rfl

/-- Diagonal values of `effortInner` coincide with `computationalEffort`. -/
@[simp]
theorem effortInner_self (H_C : W →ₗ[ℝ] W) (v : W) :
    effortInner H_C v v = computationalEffort H_C v :=
  rfl

/-- Symmetry of `effortInner` when `H_C` is symmetric. -/
theorem effortInner_comm {H_C : W →ₗ[ℝ] W} (hSymm : H_C.IsSymmetric) (u v : W) :
    effortInner H_C u v = effortInner H_C v u := by
  rw [effortInner_apply, effortInner_apply, ← hSymm u v, real_inner_comm]

/-- `effortInner` is homogeneous in its second argument. -/
theorem effortInner_smul_right (H_C : W →ₗ[ℝ] W) (c : ℝ) (u v : W) :
    effortInner H_C u (c • v) = c * effortInner H_C u v := by
  simp [effortInner_apply, map_smul, inner_smul_right]

/-- `effortInner` is homogeneous in its first argument. -/
theorem effortInner_smul_left (H_C : W →ₗ[ℝ] W) (c : ℝ) (u v : W) :
    effortInner H_C (c • u) v = c * effortInner H_C u v := by
  simp [effortInner_apply, inner_smul_left]

/-- Bilinear expansion of `computationalEffort H_C (u + t • v)` for symmetric `H_C`. -/
theorem computationalEffort_add_smul {H_C : W →ₗ[ℝ] W} (hSymm : H_C.IsSymmetric) (u v : W)
    (t : ℝ) :
    computationalEffort H_C (u + t • v) =
      computationalEffort H_C u + 2 * t * effortInner H_C u v +
        t ^ 2 * computationalEffort H_C v := by
  have huv : inner ℝ v (H_C u) = effortInner H_C u v := by
    rw [real_inner_comm, hSymm u v, effortInner_apply]
  simp only [computationalEffort_apply, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, effortInner_apply]
  rw [show inner ℝ v (H_C u) = inner ℝ u (H_C v) from huv]
  ring

/-- The set of unit-effort admissible reachable directions
`D := {v ∈ V | computationalEffort H_C v = 1}`. -/
def admissibleDirections (V : Submodule ℝ W) (H_C : W →ₗ[ℝ] W) : Set W :=
  {v ∈ (V : Set W) | computationalEffort H_C v = 1}

/-- Unfolding lemma for `admissibleDirections`. -/
theorem admissibleDirections_def (V : Submodule ℝ W) (H_C : W →ₗ[ℝ] W) :
    admissibleDirections V H_C = {v ∈ (V : Set W) | computationalEffort H_C v = 1} :=
  rfl

/-- Membership characterization for `admissibleDirections`. -/
@[simp, grind =]
theorem mem_admissibleDirections_iff (V : Submodule ℝ W) (H_C : W →ₗ[ℝ] W) (v : W) :
    v ∈ admissibleDirections V H_C ↔ v ∈ V ∧ computationalEffort H_C v = 1 :=
  Iff.rfl

/-- Every vector in `admissibleDirections V H_C` is nonzero. -/
theorem ne_zero_of_mem_admissibleDirections {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W} {v : W}
    (hv : v ∈ admissibleDirections V H_C) : v ≠ 0 := by
  rintro rfl
  simp only [mem_admissibleDirections_iff, computationalEffort_zero] at hv
  exact zero_ne_one hv.2

end EffortGeometry

namespace IsCompGeometryOp

section General

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W}

/-- Computational effort is nonnegative everywhere. -/
theorem computationalEffort_nonneg (hOp : IsCompGeometryOp V H_C) (v : W) :
    0 ≤ computationalEffort H_C v :=
  hOp.inner_nonneg v

/-- Cauchy–Schwarz inequality for the computational effort semi-inner product:
`⟪u, H_C v⟫ ^ 2 ≤ ⟪u, H_C u⟫ * ⟪v, H_C v⟫`. -/
theorem effortInner_sq_le (hOp : IsCompGeometryOp V H_C) (u v : W) :
    effortInner H_C u v ^ 2 ≤ computationalEffort H_C u * computationalEffort H_C v := by
  rcases eq_or_ne (effortInner H_C v v) 0 with hv0 | hv0
  · have hb : effortInner H_C u v = 0 := by
      by_contra hne
      let b := effortInner H_C u v
      let a := effortInner H_C u u
      let t := -(a + 1) / (2 * b)
      have ht := hOp.computationalEffort_nonneg (u + t • v)
      rw [computationalEffort_add_smul hOp.isSymmetric, ← effortInner_self, ← effortInner_self,
        hv0, mul_zero, add_zero] at ht
      change 0 ≤ a + 2 * t * b at ht
      have halg : a + 2 * t * b = -1 := by
        dsimp [t]
        have hb0 : b ≠ 0 := hne
        field_simp [hb0]
        ring
      linarith
    rw [effortInner_self] at hv0
    rw [hb, hv0, mul_zero, sq, mul_zero]
  · rw [effortInner_self] at hv0
    have hv_pos : 0 < computationalEffort H_C v :=
      lt_of_le_of_ne (hOp.computationalEffort_nonneg v) hv0.symm
    let b := effortInner H_C u v
    let c := computationalEffort H_C v
    let t := -b / c
    have ht := hOp.computationalEffort_nonneg (u + t • v)
    rw [computationalEffort_add_smul hOp.isSymmetric] at ht
    have halg :
        computationalEffort H_C u + 2 * t * b + t ^ 2 * c =
          (computationalEffort H_C u * c - b ^ 2) / c := by
      dsimp [t]
      have hc0 : c ≠ 0 := hv_pos.ne'
      field_simp [hc0]
      ring
    change 0 ≤ computationalEffort H_C u + 2 * t * b + t ^ 2 * c at ht
    rw [halg] at ht
    have hnum := mul_nonneg ht hv_pos.le
    rw [div_mul_cancel₀ _ hv_pos.ne'] at hnum
    exact le_of_sub_nonneg hnum

/-- Square-root form of Cauchy–Schwarz for `effortInner`. -/
theorem effortInner_le_mul_sqrt (hOp : IsCompGeometryOp V H_C) (u v : W) :
    effortInner H_C u v ≤
      Real.sqrt (computationalEffort H_C u) * Real.sqrt (computationalEffort H_C v) := by
  have hsq : effortInner H_C u v ^ 2 ≤
      (Real.sqrt (computationalEffort H_C u) * Real.sqrt (computationalEffort H_C v)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hOp.computationalEffort_nonneg u),
      Real.sq_sqrt (hOp.computationalEffort_nonneg v)]
    exact hOp.effortInner_sq_le u v
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Computational effort is strictly positive on nonzero vectors in `V`. -/
theorem computationalEffort_pos_of_mem_ne_zero (hOp : IsCompGeometryOp V H_C) {v : W}
    (hv : v ∈ V) (hv0 : v ≠ 0) : 0 < computationalEffort H_C v := by
  refine lt_of_le_of_ne (hOp.computationalEffort_nonneg v) ?_
  intro heq
  have hcs := hOp.effortInner_sq_le (H_C v) v
  rw [← heq, mul_zero, effortInner_apply] at hcs
  have hnorm_sq : inner ℝ (H_C v) (H_C v) = 0 := by nlinarith [sq_nonneg (inner ℝ (H_C v) (H_C v))]
  have hker : v ∈ LinearMap.ker H_C := LinearMap.mem_ker.mpr (inner_self_eq_zero.mp hnorm_sq)
  rw [hOp.ker_eq] at hker
  exact hv0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal V v).mp hker v hv))

/-- On `V`, computational effort vanishes if and only if the vector is zero. -/
theorem computationalEffort_eq_zero_iff_of_mem (hOp : IsCompGeometryOp V H_C) {v : W}
    (hv : v ∈ V) : computationalEffort H_C v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ by_contra fun hv0 ↦ ?_, ?_⟩
  · exact (hOp.computationalEffort_pos_of_mem_ne_zero hv hv0).ne' h
  · rintro rfl
    exact computationalEffort_zero H_C

/-- Equality in Cauchy–Schwarz for `effortInner` on nonzero vectors in `V` holds if and only
if the vectors are positively colinear. -/
theorem effortInner_eq_sqrt_mul_sqrt_iff (hOp : IsCompGeometryOp V H_C) {u v : W}
    (hu : u ∈ V) (hv : v ∈ V) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    effortInner H_C u v =
      Real.sqrt (computationalEffort H_C u) * Real.sqrt (computationalEffort H_C v) ↔
        ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hEu : 0 < computationalEffort H_C u := hOp.computationalEffort_pos_of_mem_ne_zero hu hu0
  have hEv : 0 < computationalEffort H_C v := hOp.computationalEffort_pos_of_mem_ne_zero hv hv0
  have hsu : 0 < Real.sqrt (computationalEffort H_C u) := Real.sqrt_pos.mpr hEu
  have hsv : 0 < Real.sqrt (computationalEffort H_C v) := Real.sqrt_pos.mpr hEv
  constructor
  · intro heq
    let w : W := Real.sqrt (computationalEffort H_C u) • v -
      Real.sqrt (computationalEffort H_C v) • u
    have hwV : w ∈ V := V.sub_mem (V.smul_mem _ hv) (V.smul_mem _ hu)
    have hw_eff : computationalEffort H_C w = 0 := by
      have hcomm : effortInner H_C v u = effortInner H_C u v :=
        effortInner_comm hOp.isSymmetric v u
      have hw_add : w = Real.sqrt (computationalEffort H_C u) • v +
          (-Real.sqrt (computationalEffort H_C v)) • u := by
        simp [w, sub_eq_add_neg]
      rw [hw_add, computationalEffort_add_smul hOp.isSymmetric]
      simp only [computationalEffort_smul, effortInner_smul_left, hcomm, heq, neg_sq]
      rw [Real.sq_sqrt hEu.le, Real.sq_sqrt hEv.le]
      ring_nf
      rw [Real.sq_sqrt hEu.le, Real.sq_sqrt hEv.le]
      ring
    have hw0 : w = 0 := (hOp.computationalEffort_eq_zero_iff_of_mem hwV).mp hw_eff
    have hsmul : Real.sqrt (computationalEffort H_C u) • v =
        Real.sqrt (computationalEffort H_C v) • u := sub_eq_zero.mp hw0
    refine ⟨Real.sqrt (computationalEffort H_C v) / Real.sqrt (computationalEffort H_C u),
      div_pos hsv hsu, ?_⟩
    calc v = (Real.sqrt (computationalEffort H_C u))⁻¹ •
          (Real.sqrt (computationalEffort H_C u) • v) := by
          rw [smul_smul, inv_mul_cancel₀ hsu.ne', one_smul]
      _ = (Real.sqrt (computationalEffort H_C u))⁻¹ •
          (Real.sqrt (computationalEffort H_C v) • u) := by rw [hsmul]
      _ = (Real.sqrt (computationalEffort H_C v) / Real.sqrt (computationalEffort H_C u)) • u := by
          rw [smul_smul, div_eq_inv_mul]
  · rintro ⟨c, hc, rfl⟩
    rw [effortInner_smul_right, effortInner_self, computationalEffort_smul,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, ← mul_left_comm,
      Real.mul_self_sqrt hEu.le]

/-- **Theorem 1 (null-gradient case)**: when `H_C g = 0`, `⟪g, v⟫ = 0` for every admissible
direction `v ∈ admissibleDirections V H_C` (and indeed every `v ∈ V`). -/
theorem inner_eq_zero_of_apply_eq_zero (hOp : IsCompGeometryOp V H_C) {g : W}
    (hg : H_C g = 0) {v : W} (hv : v ∈ V) :
    inner ℝ g v = 0 := by
  have hker : g ∈ Vᗮ := by
    rw [← hOp.ker_eq, LinearMap.mem_ker]
    exact hg
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal V g).mp hker v hv

end General

end IsCompGeometryOp

section OptimalDirection

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The unit-effort normalized pseudoinverse-weighted gradient:
`(E(H_C† g))⁻¹/² • H_C† g`. -/
noncomputable def optimalDirectionNormalized (H_C : W →ₗ[ℝ] W) (g : W) : W :=
  (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹ •
    H_C.moorePenroseInverse g

/-- Unfolding lemma for `optimalDirectionNormalized`. -/
theorem optimalDirectionNormalized_def (H_C : W →ₗ[ℝ] W) (g : W) :
    optimalDirectionNormalized H_C g =
      (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹ •
        H_C.moorePenroseInverse g :=
  rfl

namespace IsCompGeometryOp

variable {V : Submodule ℝ W} {H_C : W →ₗ[ℝ] W}

/-- On `V`, the effort inner product with `H_C† g` equals the Euclidean inner product with `g`:
`⟪H_C† g, H_C v⟫ = ⟪g, v⟫` for all `v ∈ V`. -/
theorem effortInner_moorePenroseInverse_left (hOp : IsCompGeometryOp V H_C) (g : W) {v : W}
    (hv : v ∈ V) :
    effortInner H_C (H_C.moorePenroseInverse g) v = inner ℝ g v := by
  have hproj : V.starProjection v = v := V.starProjection_eq_self_iff.mpr hv
  calc effortInner H_C (H_C.moorePenroseInverse g) v
      = inner ℝ (H_C (H_C.moorePenroseInverse g)) v := by
        rw [effortInner_apply, hOp.isSymmetric]
    _ = inner ℝ (V.starProjection g) v := by
        rw [← LinearMap.comp_apply, hOp.comp_moorePenroseInverse_eq_starProjection]
        rfl
    _ = inner ℝ g (V.starProjection v) :=
        V.isSymmetricProjection_starProjection.isSymmetric g v
    _ = inner ℝ g v := by rw [hproj]

/-- The effort of `H_C† g` equals `⟪g, H_C† g⟫`. -/
theorem computationalEffort_moorePenroseInverse_eq_inner (hOp : IsCompGeometryOp V H_C) (g : W) :
    computationalEffort H_C (H_C.moorePenroseInverse g) =
      inner ℝ g (H_C.moorePenroseInverse g) := by
  rw [← effortInner_self]
  exact hOp.effortInner_moorePenroseInverse_left g (hOp.moorePenroseInverse_apply_mem g)

/-- When `H_C g ≠ 0`, `H_C† g` has strictly positive computational effort. -/
theorem computationalEffort_moorePenroseInverse_pos (hOp : IsCompGeometryOp V H_C) {g : W}
    (hg : H_C g ≠ 0) :
    0 < computationalEffort H_C (H_C.moorePenroseInverse g) := by
  have hmp_ne : H_C.moorePenroseInverse g ≠ 0 := by
    intro hzero
    exact hg ((hOp.apply_eq_zero_iff_moorePenroseInverse_apply_eq_zero g).mpr hzero)
  exact hOp.computationalEffort_pos_of_mem_ne_zero (hOp.moorePenroseInverse_apply_mem g) hmp_ne

/-- When `H_C g ≠ 0`, `optimalDirectionNormalized H_C g` lies in `admissibleDirections V H_C`. -/
theorem optimalDirectionNormalized_mem_admissibleDirections (hOp : IsCompGeometryOp V H_C) {g : W}
    (hg : H_C g ≠ 0) :
    optimalDirectionNormalized H_C g ∈ admissibleDirections V H_C := by
  have hpos := hOp.computationalEffort_moorePenroseInverse_pos hg
  rw [mem_admissibleDirections_iff, optimalDirectionNormalized_def]
  refine ⟨V.smul_mem _ (hOp.moorePenroseInverse_apply_mem g), ?_⟩
  rw [computationalEffort_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- When `H_C g ≠ 0`, the payoff inner product along `optimalDirectionNormalized H_C g` is
`√(E(H_C† g))` and is strictly positive. -/
theorem inner_optimalDirectionNormalized (hOp : IsCompGeometryOp V H_C) {g : W}
    (hg : H_C g ≠ 0) :
    inner ℝ g (optimalDirectionNormalized H_C g) =
      Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)) := by
  have hpos := hOp.computationalEffort_moorePenroseInverse_pos hg
  have hspos : 0 < Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)) :=
    Real.sqrt_pos.mpr hpos
  rw [optimalDirectionNormalized_def, inner_smul_right,
    ← hOp.computationalEffort_moorePenroseInverse_eq_inner]
  calc (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹ *
        computationalEffort H_C (H_C.moorePenroseInverse g)
      = (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹ *
        (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)) *
          Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g))) := by
        rw [Real.mul_self_sqrt hpos.le]
    _ = Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hspos.ne', one_mul]

/-- **Theorem 1 (upper bound)**: when `H_C g ≠ 0`, `optimalDirectionNormalized H_C g`
maximizes `v ↦ ⟪g, v⟫` over `admissibleDirections V H_C`. -/
theorem inner_le_inner_optimalDirectionNormalized (hOp : IsCompGeometryOp V H_C) {g : W}
    (hg : H_C g ≠ 0) {v : W} (hv : v ∈ admissibleDirections V H_C) :
    inner ℝ g v ≤ inner ℝ g (optimalDirectionNormalized H_C g) := by
  rw [hOp.inner_optimalDirectionNormalized hg]
  rw [← hOp.effortInner_moorePenroseInverse_left g hv.1]
  calc effortInner H_C (H_C.moorePenroseInverse g) v
      ≤ Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)) *
          Real.sqrt (computationalEffort H_C v) :=
        hOp.effortInner_le_mul_sqrt (H_C.moorePenroseInverse g) v
    _ = Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)) := by
        rw [hv.2, Real.sqrt_one, mul_one]

/-- **Theorem 1 (unique normalized maximizer)**: when `H_C g ≠ 0`, a direction `v` maximizes
`⟪g, ·⟫` over `admissibleDirections V H_C` if and only if
`v = optimalDirectionNormalized H_C g`. -/
theorem isMaximizer_admissibleDirections_iff_eq (hOp : IsCompGeometryOp V H_C) {g : W}
    (hg : H_C g ≠ 0) (v : W) :
    (v ∈ admissibleDirections V H_C ∧
        ∀ w ∈ admissibleDirections V H_C, inner ℝ g w ≤ inner ℝ g v) ↔
      v = optimalDirectionNormalized H_C g := by
  have hstar_mem := hOp.optimalDirectionNormalized_mem_admissibleDirections hg
  constructor
  · rintro ⟨hv, hmax⟩
    have hge : inner ℝ g (optimalDirectionNormalized H_C g) ≤ inner ℝ g v :=
      hmax _ hstar_mem
    have hle : inner ℝ g v ≤ inner ℝ g (optimalDirectionNormalized H_C g) :=
      hOp.inner_le_inner_optimalDirectionNormalized hg hv
    have heq : effortInner H_C (H_C.moorePenroseInverse g) v =
        Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)) *
          Real.sqrt (computationalEffort H_C v) := by
      rw [hOp.effortInner_moorePenroseInverse_left g hv.1, hv.2, Real.sqrt_one, mul_one,
        ← hOp.inner_optimalDirectionNormalized hg]
      exact le_antisymm hle hge
    have hmp_ne : H_C.moorePenroseInverse g ≠ 0 := fun hzero ↦
      hg ((hOp.apply_eq_zero_iff_moorePenroseInverse_apply_eq_zero g).mpr hzero)
    have hv_ne : v ≠ 0 := ne_zero_of_mem_admissibleDirections hv
    obtain ⟨c, hc_pos, rfl⟩ :=
      (hOp.effortInner_eq_sqrt_mul_sqrt_iff (hOp.moorePenroseInverse_apply_mem g) hv.1
        hmp_ne hv_ne).mp heq
    have hc_sq : c ^ 2 * computationalEffort H_C (H_C.moorePenroseInverse g) = 1 := by
      simpa only [computationalEffort_smul] using hv.2
    have hpos := hOp.computationalEffort_moorePenroseInverse_pos hg
    have hc_val : c = (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹ := by
      have hsq : c ^ 2 = (computationalEffort H_C (H_C.moorePenroseInverse g))⁻¹ :=
        eq_inv_of_mul_eq_one_left hc_sq
      have hsq' : c ^ 2 =
          ((Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hpos.le, hsq]
      exact (sq_eq_sq₀ hc_pos.le (by positivity)).mp hsq'
    rw [hc_val, optimalDirectionNormalized_def]
  · rintro rfl
    exact ⟨hstar_mem, fun w hw ↦ hOp.inner_le_inner_optimalDirectionNormalized hg hw⟩

/-- **Theorem 1 (positive ray characterization)**: when `H_C g ≠ 0`, the maximizers of
`⟪g, ·⟫` over `admissibleDirections V H_C` are precisely the vectors in the positive ray of
`H_C† g` normalized to unit computational effort. -/
theorem isMaximizer_admissibleDirections_iff_ray (hOp : IsCompGeometryOp V H_C) {g : W}
    (hg : H_C g ≠ 0) (v : W) :
    (v ∈ admissibleDirections V H_C ∧
        ∀ w ∈ admissibleDirections V H_C, inner ℝ g w ≤ inner ℝ g v) ↔
      (∃ c : ℝ, 0 < c ∧ v = c • H_C.moorePenroseInverse g) ∧
        computationalEffort H_C v = 1 := by
  rw [hOp.isMaximizer_admissibleDirections_iff_eq hg v]
  have hpos := hOp.computationalEffort_moorePenroseInverse_pos hg
  constructor
  · rintro rfl
    refine ⟨⟨(Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹,
      by positivity, rfl⟩, ?_⟩
    exact (hOp.optimalDirectionNormalized_mem_admissibleDirections hg).2
  · rintro ⟨⟨c, hc_pos, rfl⟩, hv_eff⟩
    rw [computationalEffort_smul] at hv_eff
    have hsq : c ^ 2 =
        ((Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hpos.le]
      exact eq_inv_of_mul_eq_one_left hv_eff
    have hc_val : c = (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g)))⁻¹ :=
      (sq_eq_sq₀ hc_pos.le (by positivity)).mp hsq
    rw [hc_val, optimalDirectionNormalized_def]

end IsCompGeometryOp

end OptimalDirection

section ManifoldTheorem1

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Θ : Type*} [TopologicalSpace Θ] [ChartedSpace H Θ] [IsManifold I 1 Θ]
  [Bundle.RiemannianBundle (fun θ : Θ ↦ TangentSpace I θ)]

/-- **Theorem 1 (Riemannian manifold form, non-vanishing constrained gradient)**: at a point
`θ ∈ Θ` where `J` is differentiable and `H_C (∇J θ) ≠ 0`, `optimalDirectionNormalized`
is the unique unit-effort maximizer of the first-order payoff variation `dJ_θ(v) = ⟪∇J θ, v⟫`
over `admissibleDirections V H_C`, and every differentiable curve with admissible velocity `v`
has payoff derivative at most `√(E(H_C† (∇J θ)))` with equality iff `v = Δθ⋆`. -/
theorem firstOrderOptimalDirection {J : Θ → ℝ} {θ : Θ}
    (hJ : MDifferentiableAt I 𝓘(ℝ) J θ) {V : Submodule ℝ (TangentSpace I θ)}
    {H_C : TangentSpace I θ →ₗ[ℝ] TangentSpace I θ} (hOp : IsCompGeometryOp V H_C)
    (hg : H_C (TauCeti.Manifold.mgradient I J θ) ≠ 0) :
    let g := TauCeti.Manifold.mgradient I J θ
    let vStar := optimalDirectionNormalized H_C g
    vStar ∈ admissibleDirections V H_C ∧
      0 < inner ℝ g vStar ∧
      (∀ v : TangentSpace I θ,
        (v ∈ admissibleDirections V H_C ∧
          ∀ w ∈ admissibleDirections V H_C, inner ℝ g w ≤ inner ℝ g v) ↔
            (∃ c : ℝ, 0 < c ∧ v = c • H_C.moorePenroseInverse g) ∧
              computationalEffort H_C v = 1) ∧
      (∀ (γ : ℝ → Θ) (v : TangentSpace I θ),
        (hγ0 : γ 0 = θ) →
        HasMFDerivAt 𝓘(ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (hγ0 ▸ v)) →
        v ∈ admissibleDirections V H_C →
        HasDerivAt (J ∘ γ) (inner ℝ g v) 0 ∧
          inner ℝ g v ≤ inner ℝ g vStar ∧
          (inner ℝ g v = inner ℝ g vStar ↔ v = vStar)) := by
  intro g vStar
  have hmem := hOp.optimalDirectionNormalized_mem_admissibleDirections hg
  have hpos : 0 < inner ℝ g vStar := by
    dsimp [vStar]
    rw [hOp.inner_optimalDirectionNormalized hg]
    exact Real.sqrt_pos.mpr (hOp.computationalEffort_moorePenroseInverse_pos hg)
  refine ⟨hmem, hpos, fun v ↦ hOp.isMaximizer_admissibleDirections_iff_ray hg v, ?_⟩
  intro γ v hγ0 hγ hv
  subst hγ0
  have hd : HasDerivAt (J ∘ γ) (inner ℝ g v) 0 := by
    rw [show inner ℝ g v = mvfderiv I J (γ 0) v from
      TauCeti.Manifold.inner_mgradient v]
    exact TauCeti.Manifold.hasDerivAt_comp_curve hJ hγ
  have hle : inner ℝ g v ≤ inner ℝ g vStar :=
    hOp.inner_le_inner_optimalDirectionNormalized hg hv
  refine ⟨hd, hle, ?_⟩
  constructor
  · intro heq
    apply (hOp.isMaximizer_admissibleDirections_iff_eq hg v).mp
    refine ⟨hv, fun w hw ↦ ?_⟩
    rw [heq]
    exact hOp.inner_le_inner_optimalDirectionNormalized hg hw
  · rintro rfl
    rfl

/-- **Theorem 1 (existence of an achieving curve on a boundaryless manifold)**: when `Θ` has no
boundary and `H_C (∇J θ) ≠ 0`, there is a `C¹` curve through `θ` whose velocity is the optimal
direction `Δθ⋆` and whose payoff derivative at `0` equals the optimal rate
`√(E(H_C† (∇J θ))) > 0`. -/
theorem exists_curve_firstOrderOptimalDirection [I.Boundaryless] {J : Θ → ℝ} {θ : Θ}
    (hJ : MDifferentiableAt I 𝓘(ℝ) J θ) {V : Submodule ℝ (TangentSpace I θ)}
    {H_C : TangentSpace I θ →ₗ[ℝ] TangentSpace I θ} (hOp : IsCompGeometryOp V H_C)
    (hg : H_C (TauCeti.Manifold.mgradient I J θ) ≠ 0) :
    let g := TauCeti.Manifold.mgradient I J θ
    let vStar := optimalDirectionNormalized H_C g
    ∃ γ : ℝ → Θ, ∃ hγ0 : γ 0 = θ,
      ContMDiffAt 𝓘(ℝ) I 1 γ 0 ∧
      TauCeti.Manifold.curveVelocity I γ 0 = hγ0 ▸ vStar ∧
      HasDerivAt (J ∘ γ) (Real.sqrt (computationalEffort H_C (H_C.moorePenroseInverse g))) 0 := by
  intro g vStar
  obtain ⟨γ, hγ0, hγ_sm, hγ_vel⟩ :=
    TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq (I := I) (n := 1) le_rfl θ vStar 0
  refine ⟨γ, hγ0, hγ_sm, ?_, ?_⟩
  · subst hγ0
    exact hγ_vel
  · have hmf : HasMFDerivAt 𝓘(ℝ) I γ 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.curveVelocity I γ 0)) :=
      TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_sm.mdifferentiableAt (by simp))
    subst hγ0
    rw [hγ_vel] at hmf
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve hJ hmf
    rwa [← TauCeti.Manifold.inner_mgradient, hOp.inner_optimalDirectionNormalized hg] at hd

/-- **Theorem 1 (Riemannian manifold form, vanishing constrained gradient)**: when
`H_C (∇J θ) = 0`, every admissible direction `v ∈ admissibleDirections V H_C` has zero inner
product with `∇J θ`, and every differentiable curve with admissible velocity `v` has zero
first-order payoff variation at `0`. -/
theorem firstOrderNullDirection {J : Θ → ℝ} {θ : Θ}
    (hJ : MDifferentiableAt I 𝓘(ℝ) J θ) {V : Submodule ℝ (TangentSpace I θ)}
    {H_C : TangentSpace I θ →ₗ[ℝ] TangentSpace I θ} (hOp : IsCompGeometryOp V H_C)
    (hg : H_C (TauCeti.Manifold.mgradient I J θ) = 0) :
    let g := TauCeti.Manifold.mgradient I J θ
    (∀ v ∈ admissibleDirections V H_C, inner ℝ g v = 0) ∧
      (∀ (γ : ℝ → Θ) (v : TangentSpace I θ),
        (hγ0 : γ 0 = θ) →
        HasMFDerivAt 𝓘(ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (hγ0 ▸ v)) →
        v ∈ admissibleDirections V H_C →
        HasDerivAt (J ∘ γ) 0 0) := by
  intro g
  refine ⟨fun v hv ↦ hOp.inner_eq_zero_of_apply_eq_zero hg hv.1, ?_⟩
  intro γ v hγ0 hγ hv
  subst hγ0
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve hJ hγ
  rw [← TauCeti.Manifold.inner_mgradient,
    hOp.inner_eq_zero_of_apply_eq_zero hg hv.1] at hd
  exact hd

end ManifoldTheorem1

end Papers.arxiv_2603_08494
