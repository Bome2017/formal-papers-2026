module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "A sharp $p$-subadditive bound
   for the $l_p$ Hausdorff distance from convex hull", arXiv:2604.20387 (v2),
   https://arxiv.org/abs/2604.20387v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LpStrongConvex
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Core Convex-Hull Hausdorff Distance Definitions and Geometric APIs

Foundational geometric objects, generalized Minkowski and $\ell_p$ Hausdorff distances from the
convex hull, and structural lemmas under standard Lean axioms for Mark Meyer, *A sharp
$p$-subadditive bound for the $\ell_p$ Hausdorff distance from convex hull* (`arXiv:2604.20387v2`):

1. **Symmetric convex bodies (`IsSymmetricConvexBody`)**: transparent alias for
   `Convex.IsCenteredSymmetricConvexBody` on `EuclideanSpace ℝ (Fin n)`, with compactness
   characterization (`isSymmetricConvexBody_iff`) and the three extra gauge/compactness helpers
   (`isCompact`, `gauge_sub_comm`, `continuous_gauge`).
2. **Generalized $K$-distances (`kPointSetDist`, `kConvHausdorffDist`)**: attainment on compact
   sets, continuity, translation and continuous linear equivalence invariance, convexity criterion,
   pair distance, and sumset $1$-subadditivity. Note: `PaperLib.Geometry.Convex.DynFarkhi.Basic`
   and `PaperLib.Analysis.PolyhedralBanach.Polytope` are intentionally not imported because
   those upstream modules currently fail to compile on Lean `v4.36.0` (upstream errors in
   `PaperLib/Geometry/Convex/DifferenceBody.lean` and `PaperLib/Geometry/Convex/Polar.lean`),
   so the generalized $K$-distances and parallelogram predicates are formalized directly here.
3. **$\ell_p$-norm, unit ball, and convex-hull distance (`lpNorm`, `lpUnitBall`,
   `lpPointSetDist`, `lpConvHausdorffDist`)**: `lpNorm` aliases `Convex.lpNorm` from
   `PaperLib.Analysis.Convex.LpStrongConvex`, paired with planar coordinate formulas
   ($p = 1$, $1 < p < \infty$, $p = \infty$), gauge identification $\|\cdot\|_{B_p^n} = \|\cdot\|_p$
   for $1 \le p \le \infty$, and $d^{(\ell_2)}(A) = d_H(A, \mathrm{conv}(A))$.
4. **Affine dimension, parallelism, parallelograms, and planar triangles**: `convexHull_add_eq`,
   `setAffineDim`, `AreParallelSets`, `parallelogram`, `IsParallelogram`,
   `parallelogram_eq_union_triangles`, and `IsPlanarTriangle` (aliasing `Convex.IsSimplex`, with
   `isPlanarTriangle_iff` and `IsPlanarTriangle.extremePoints_eq_range`).

## Main declarations

- `Papers.arxiv_2604_20387.IsSymmetricConvexBody`,
  `Papers.arxiv_2604_20387.isSymmetricConvexBody_iff`,
  `Papers.arxiv_2604_20387.IsSymmetricConvexBody.isCompact`,
  `Papers.arxiv_2604_20387.IsSymmetricConvexBody.gauge_sub_comm`,
  `Papers.arxiv_2604_20387.IsSymmetricConvexBody.continuous_gauge`
- `Papers.arxiv_2604_20387.kPointSetDist`, `Papers.arxiv_2604_20387.kConvHausdorffDist`,
  `Papers.arxiv_2604_20387.continuous_kPointSetDist`,
  `Papers.arxiv_2604_20387.kConvHausdorffDist_image_linearEquiv`,
  `Papers.arxiv_2604_20387.kConvHausdorffDist_eq_zero_iff_convex`,
  `Papers.arxiv_2604_20387.kConvHausdorffDist_pair`,
  `Papers.arxiv_2604_20387.kConvHausdorffDist_add_le_add`
- `Papers.arxiv_2604_20387.lpNorm`, `Papers.arxiv_2604_20387.lpUnitBall`,
  `Papers.arxiv_2604_20387.lpPointSetDist`, `Papers.arxiv_2604_20387.lpConvHausdorffDist`,
  `Papers.arxiv_2604_20387.gauge_lpUnitBall_eq_lpNorm`,
  `Papers.arxiv_2604_20387.lpConvHausdorffDist_two_eq_hausdorffDist`
- `Papers.arxiv_2604_20387.convexHull_add_eq`, `Papers.arxiv_2604_20387.setAffineDim`,
  `Papers.arxiv_2604_20387.AreParallelSets`, `Papers.arxiv_2604_20387.parallelogram`,
  `Papers.arxiv_2604_20387.IsParallelogram`, `Papers.arxiv_2604_20387.IsPlanarTriangle`,
  `Papers.arxiv_2604_20387.isPlanarTriangle_iff`,
  `Papers.arxiv_2604_20387.IsPlanarTriangle.extremePoints_eq_range`

## Source correspondence

Source file: `generalized_measure/v2_main.tex`.

- Section 1 (lines 36–44, 92–100): `lpNorm`, `lpUnitBall`, `lpPointSetDist`,
  `lpConvHausdorffDist`, `lpConvHausdorffDist_two_eq_hausdorffDist`.
- Section 2 (lines 110–117, 206–269, 302–312): `IsSymmetricConvexBody`, `kPointSetDist`,
  `kConvHausdorffDist`, `kConvHausdorffDist_image_linearEquiv`, `kConvHausdorffDist_add_le_add`,
  `kPointSetDist_add_le_of_mem_add_convexHull`, `kPointSetDist_add_le_of_mem_convexHull_add`,
  `convexHull_add_eq`, `setAffineDim`, `AreParallelSets`, `parallelogram`, `IsParallelogram`,
  `parallelogram_eq_union_triangles`, `IsPlanarTriangle`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_20387

open Metric Set Filter Finset
open scoped Topology Pointwise ENNReal RealInnerProductSpace

/-! ### 1. Symmetric convex bodies -/

section SymmetricConvexBody

/-- Compact convex subset $K \subseteq \mathbb{R}^n$ with nonempty interior and $K = -K$,
aliasing `Convex.IsCenteredSymmetricConvexBody`. -/
abbrev IsSymmetricConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex.IsCenteredSymmetricConvexBody K

/-- Characterization of `IsSymmetricConvexBody` via compactness, convexity, nonempty interior,
and central symmetry $K = -K$. -/
theorem isSymmetricConvexBody_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsSymmetricConvexBody K ↔ IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ K = -K := by
  constructor
  · intro h
    refine ⟨Metric.isCompact_of_isClosed_isBounded h.isClosed h.isBounded, h.convex,
      ⟨0, h.zero_mem_interior⟩, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_neg]
    exact ⟨fun hx ↦ h.neg_mem hx, fun hx ↦ by simpa using h.neg_mem hx⟩
  · rintro ⟨hcomp, hconv, ⟨x, hx⟩, hneg⟩
    have hneg_mem : ∀ z ∈ K, -z ∈ K := fun z hz ↦ hneg ▸ Set.neg_mem_neg.mpr hz
    have hnx : -x ∈ interior K := by
      let e := Homeomorph.neg (EuclideanSpace ℝ (Fin n))
      have himg : e '' K = K := Set.ext fun z ↦
        ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hneg_mem y hy, fun hz ↦ ⟨-z, hneg_mem z hz, neg_neg z⟩⟩
      have hint : e '' interior K = interior K := by rw [e.image_interior, himg]
      exact hint ▸ ⟨x, hx, rfl⟩
    have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K := by
      simpa [smul_neg] using hconv.interior hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact ⟨hconv, hcomp.isClosed, hcomp.isBounded, hzero, hneg_mem⟩

namespace IsSymmetricConvexBody

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- A symmetric convex body is compact. -/
theorem isCompact (hK : IsSymmetricConvexBody K) : IsCompact K :=
  Metric.isCompact_of_isClosed_isBounded hK.isClosed hK.isBounded

/-- Symmetry of the Minkowski gauge of differences: $\|x - y\|_K = \|y - x\|_K$. -/
theorem gauge_sub_comm (hK : IsSymmetricConvexBody K) (x y : EuclideanSpace ℝ (Fin n)) :
    gauge K (x - y) = gauge K (y - x) := by rw [← neg_sub y x, hK.gauge_neg]

/-- The Minkowski gauge of a symmetric convex body is continuous on $\mathbb{R}^n$. -/
theorem continuous_gauge (hK : IsSymmetricConvexBody K) : Continuous (gauge K) :=
  continuous_norm.comp (Convex.MinkowskiNormedSpace.continuousLinearEquiv K hK).symm.continuous

end IsSymmetricConvexBody
end SymmetricConvexBody

/-! ### 2. Generalized $K$-distance and $K$-Hausdorff distance from convex hull -/

section GeneralizedHausdorffDistance

/-- Generalized $K$-distance $d^{(K)}(x, A) = \inf_{a \in A} \|x - a\|_K$. -/
noncomputable def kPointSetDist {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun a ↦ gauge K (x - a)) '' A)

/-- Definitional unfolding of `kPointSetDist`. -/
theorem kPointSetDist_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    kPointSetDist K x A = sInf ((fun a ↦ gauge K (x - a)) '' A) := by
  rw [kPointSetDist]

/-- Generalized $K$-Hausdorff distance from convex hull $d^{(K)}(A)$. -/
noncomputable def kConvHausdorffDist {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ kPointSetDist K x A) '' convexHull ℝ A)

/-- Definitional unfolding of `kConvHausdorffDist`. -/
theorem kConvHausdorffDist_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    kConvHausdorffDist K A = sSup ((fun x ↦ kPointSetDist K x A) '' convexHull ℝ A) := by
  rw [kConvHausdorffDist]

private lemma bddBelow_image_gauge_sub {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    BddBelow ((fun a ↦ gauge K (x - a)) '' A) :=
  ⟨0, by rintro _ ⟨a, _, rfl⟩; exact gauge_nonneg _⟩

/-- The point-to-set $K$-distance is always nonnegative. -/
theorem kPointSetDist_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ kPointSetDist K x A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [kPointSetDist]
  · exact le_csInf (hA.image _) (by rintro _ ⟨a, _, rfl⟩; exact gauge_nonneg _)

section ImplicitK

variable {n : ℕ} {K A B : Set (EuclideanSpace ℝ (Fin n))}

/-- For every $a \in A$, $d^{(K)}(x, A) \le \|x - a\|_K$. -/
theorem kPointSetDist_le_of_mem {x a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ A) :
    kPointSetDist K x A ≤ gauge K (x - a) :=
  csInf_le (bddBelow_image_gauge_sub K x A) ⟨a, ha, rfl⟩

/-- Lower-bound characterization of `kPointSetDist` for nonempty `A`. -/
theorem le_kPointSetDist_iff {x : EuclideanSpace ℝ (Fin n)} (hA : A.Nonempty) {r : ℝ} :
    r ≤ kPointSetDist K x A ↔ ∀ a ∈ A, r ≤ gauge K (x - a) := by
  rw [kPointSetDist, le_csInf_iff (bddBelow_image_gauge_sub K x A) (hA.image _)]; simp

/-- Membership in $x + \mathrm{int}(r K)$ ($r > 0$) is equivalent to $\|x - a\|_K < r$. -/
theorem mem_vadd_interior_smul_iff (hK : IsSymmetricConvexBody K)
    {x a : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) :
    a ∈ x +ᵥ interior (r • K) ↔ gauge K (x - a) < r := by
  have hint_smul : interior (r • K) = r • interior K := by
    have himg : (Homeomorph.smulOfNeZero r hr.ne') '' K = r • K := by
      ext z; simp [Homeomorph.smulOfNeZero, Set.mem_smul_set]
    rw [← himg, ← (Homeomorph.smulOfNeZero r hr.ne').image_interior]
    ext z; simp [Homeomorph.smulOfNeZero, Set.mem_smul_set]
  rw [hint_smul, Set.mem_vadd_set]; simp_rw [vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rw [show x - (x + r • k) = (-r) • k by rw [neg_smul]; abel,
      hK.gauge_smul, abs_neg, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (hK.mem_interior_iff_gauge_lt_one.mp hk)
  · intro hlt
    refine ⟨r • (r⁻¹ • (a - x)), ⟨r⁻¹ • (a - x), ?_, rfl⟩, ?_⟩
    · rwa [hK.mem_interior_iff_gauge_lt_one, hK.gauge_smul, abs_of_pos (inv_pos.mpr hr),
        hK.gauge_sub_comm a x, inv_mul_lt_iff₀ hr, mul_one]
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- For nonempty $A$ and $r > 0$, $r \le d^{(K)}(x, A)$ iff $x + \mathrm{int}(r K)$ misses $A$. -/
theorem le_kPointSetDist_iff_disjoint (hK : IsSymmetricConvexBody K)
    {x : EuclideanSpace ℝ (Fin n)} (hA : A.Nonempty) {r : ℝ} (hr : 0 < r) :
    r ≤ kPointSetDist K x A ↔ Disjoint (x +ᵥ interior (r • K)) A := by
  rw [le_kPointSetDist_iff hA, Set.disjoint_left]
  exact ⟨fun h z hz ha ↦ (not_lt_of_ge (h z ha)) ((mem_vadd_interior_smul_iff hK hr).mp hz),
    fun h a ha ↦ le_of_not_gt fun hlt ↦ h ((mem_vadd_interior_smul_iff hK hr).mpr hlt) ha⟩

/-- On a nonempty compact set $A$, the infimum in $d^{(K)}(x, A)$ is attained at some $a \in A$. -/
theorem exists_mem_kPointSetDist_eq (hK : IsSymmetricConvexBody K) (hA : A.Nonempty)
    (hAc : IsCompact A) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ a ∈ A, gauge K (x - a) = kPointSetDist K x A := by
  have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦ gauge K (x - a)) :=
    hK.continuous_gauge.comp (continuous_const.sub continuous_id)
  obtain ⟨a, ha, hmin⟩ := hAc.exists_isMinOn hA hcont.continuousOn
  exact ⟨a, ha, le_antisymm ((le_kPointSetDist_iff hA).mpr fun b hb ↦ hmin hb)
    (kPointSetDist_le_of_mem ha)⟩

private lemma abs_kPointSetDist_sub_le (hK : IsSymmetricConvexBody K) (hA : A.Nonempty)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |kPointSetDist K x A - kPointSetDist K y A| ≤ gauge K (x - y) := by
  have hstep : ∀ u v : EuclideanSpace ℝ (Fin n),
      kPointSetDist K u A - gauge K (u - v) ≤ kPointSetDist K v A := fun u v ↦ by
    rw [le_kPointSetDist_iff hA]; intro a ha
    have htri : gauge K (u - a) ≤ gauge K (u - v) + gauge K (v - a) := by
      rw [show u - a = (u - v) + (v - a) by abel]; exact hK.gauge_add_le _ _
    linarith [kPointSetDist_le_of_mem (K := K) (x := u) ha]
  rw [abs_sub_le_iff]; refine ⟨by linarith [hstep x y], ?_⟩
  have h2 := hstep y x; rw [hK.gauge_sub_comm y x] at h2; linarith

/-- Continuity of $x \mapsto d^{(K)}(x, A)$ for any symmetric convex body $K$. -/
theorem continuous_kPointSetDist (hK : IsSymmetricConvexBody K)
    (A : Set (EuclideanSpace ℝ (Fin n))) : Continuous (fun x ↦ kPointSetDist K x A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ kPointSetDist K x ∅) = fun _ ↦ 0
      by ext x; simp [kPointSetDist]]
    exact continuous_const
  · obtain ⟨_, C, _, hC_pos, hle⟩ := hK.exists_gauge_equiv_norm
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x y ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC_pos.le]
    exact (abs_kPointSetDist_sub_le hK hA x y).trans (hle (x - y)).2

/-- Antitone monotonicity of `kPointSetDist` in the target set for nonempty subsets. -/
theorem kPointSetDist_mono_set (x : EuclideanSpace ℝ (Fin n)) (hA : A.Nonempty) (hAB : A ⊆ B) :
    kPointSetDist K x B ≤ kPointSetDist K x A :=
  csInf_le_csInf (bddBelow_image_gauge_sub K x B) (hA.image _) (Set.image_mono hAB)

end ImplicitK

/-- Translation invariance of `kPointSetDist` under `+ᵥ`. -/
theorem kPointSetDist_vadd {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (t x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    kPointSetDist K (t +ᵥ x) (t +ᵥ A) = kPointSetDist K x A := by
  rw [kPointSetDist, kPointSetDist]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by rw [add_sub_add_left_eq_sub]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨t + a, ⟨a, ha, rfl⟩, by rw [add_sub_add_left_eq_sub]⟩

/-- The convex-hull $K$-Hausdorff distance is always nonnegative. -/
theorem kConvHausdorffDist_nonneg {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ kConvHausdorffDist K A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp [kConvHausdorffDist]
  · by_cases hb : BddAbove ((fun x ↦ kPointSetDist K x A) '' convexHull ℝ A)
    · exact (kPointSetDist_nonneg K a A).trans (le_csSup hb ⟨a, subset_convexHull ℝ A ha, rfl⟩)
    · rw [kConvHausdorffDist, Real.sSup_of_not_bddAbove hb]

section ImplicitConv

variable {n : ℕ} {K A B : Set (EuclideanSpace ℝ (Fin n))}

private lemma bddAbove_image_kPointSetDist_convexHull (hK : IsSymmetricConvexBody K)
    (hAc : IsCompact A) : BddAbove ((fun x ↦ kPointSetDist K x A) '' convexHull ℝ A) :=
  (hAc.convexHull.image (continuous_kPointSetDist hK A)).bddAbove

/-- For $x \in \mathrm{conv}(A)$ of compact $A$, $d^{(K)}(x, A) \le d^{(K)}(A)$. -/
theorem kPointSetDist_le_kConvHausdorffDist (hK : IsSymmetricConvexBody K) (hAc : IsCompact A)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ A) :
    kPointSetDist K x A ≤ kConvHausdorffDist K A :=
  le_csSup (bddAbove_image_kPointSetDist_convexHull hK hAc) ⟨x, hx, rfl⟩

/-- Attainment of $d^{(K)}(A)$ at some $x \in \mathrm{conv}(A)$ for nonempty compact $A$. -/
theorem exists_mem_convexHull_kPointSetDist_eq (hK : IsSymmetricConvexBody K) (hA : A.Nonempty)
    (hAc : IsCompact A) :
    ∃ x ∈ convexHull ℝ A, kPointSetDist K x A = kConvHausdorffDist K A := by
  have hne : (convexHull ℝ A).Nonempty := hA.convexHull (𝕜 := ℝ)
  obtain ⟨x, hx, hmax⟩ := hAc.convexHull.exists_isMaxOn hne
    (continuous_kPointSetDist hK A).continuousOn
  refine ⟨x, hx, le_antisymm (kPointSetDist_le_kConvHausdorffDist hK hAc hx) ?_⟩
  rw [kConvHausdorffDist]; exact csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

/-- Upper-bound characterization of `kConvHausdorffDist` for nonempty compact $A$. -/
theorem kConvHausdorffDist_le_iff (hK : IsSymmetricConvexBody K) (hA : A.Nonempty)
    (hAc : IsCompact A) {c : ℝ} :
    kConvHausdorffDist K A ≤ c ↔ ∀ x ∈ convexHull ℝ A, kPointSetDist K x A ≤ c := by
  rw [kConvHausdorffDist, csSup_le_iff (bddAbove_image_kPointSetDist_convexHull hK hAc)
    ((hA.convexHull (𝕜 := ℝ)).image _)]; simp

end ImplicitConv

/-- Translation invariance of `kConvHausdorffDist` under `t +ᵥ A`. -/
theorem kConvHausdorffDist_vadd {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (t : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    kConvHausdorffDist K (t +ᵥ A) = kConvHausdorffDist K A := by
  have himg_hull : convexHull ℝ (t +ᵥ A) = t +ᵥ convexHull ℝ A := by
    have heq : ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        t +ᵥ S = (AffineEquiv.vaddConst ℝ t).toAffineMap '' S := fun S ↦ by
      ext y; simp only [Set.mem_vadd_set, Set.mem_image, AffineEquiv.coe_toAffineMap,
        AffineEquiv.vaddConst_apply, vadd_eq_add]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (add_comm x t).trans hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (add_comm t x).trans hxy⟩⟩
    rw [heq A, heq (convexHull ℝ A), ← AffineMap.image_convexHull]
  rw [kConvHausdorffDist, kConvHausdorffDist, himg_hull]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_vadd_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (kPointSetDist_vadd K t x A).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨t +ᵥ x, ⟨x, hx, rfl⟩, kPointSetDist_vadd K t x A⟩

/-- Continuous linear equivalences preserve the Minkowski gauge: $\|T z\|_{T(K)} = \|z\|_K$. -/
theorem gauge_image_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (z : EuclideanSpace ℝ (Fin n)) :
    gauge (T '' K) (T z) = gauge K z := by
  simp only [gauge]; congr 1; ext r
  simp only [Set.mem_ofPred_eq, and_congr_right_iff, Set.mem_smul_set, Set.mem_image]
  intro _
  exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hTk⟩ ↦ ⟨k, hk, T.injective ((map_smul T r k).trans hTk)⟩,
    fun ⟨k, hk, hkz⟩ ↦ ⟨T k, ⟨k, hk, rfl⟩, by rw [← map_smul T r k, hkz]⟩⟩

/-- Continuous linear equivalences preserve `kPointSetDist`. -/
theorem kPointSetDist_image_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    kPointSetDist (T '' K) (T x) (T '' S) = kPointSetDist K x S := by
  rw [kPointSetDist, kPointSetDist]; congr 1; ext r; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by rw [← map_sub T x s, gauge_image_linearEquiv]⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨T s, ⟨s, hs, rfl⟩, by rw [← map_sub T x s, gauge_image_linearEquiv]⟩

/-- Continuous linear equivalences preserve `kConvHausdorffDist`:
$d^{(T(K))}(T(S)) = d^{(K)}(S)$. -/
theorem kConvHausdorffDist_image_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (K S : Set (EuclideanSpace ℝ (Fin n))) :
    kConvHausdorffDist (T '' K) (T '' S) = kConvHausdorffDist K S := by
  have himg : convexHull ℝ (T '' S) = T '' convexHull ℝ S :=
    (T.toLinearEquiv.toLinearMap.image_convexHull S).symm
  rw [kConvHausdorffDist, kConvHausdorffDist, himg]; congr 1; ext r; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (kPointSetDist_image_linearEquiv T K x S).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨T x, ⟨x, hx, rfl⟩, kPointSetDist_image_linearEquiv T K x S⟩

section SumsetAndPairs

variable {n : ℕ} {K A B : Set (EuclideanSpace ℝ (Fin n))}

/-- For a nonempty compact set $A$, $d^{(K)}(A) = 0$ if and only if $A$ is convex. -/
theorem kConvHausdorffDist_eq_zero_iff_convex (hK : IsSymmetricConvexBody K) (hA : A.Nonempty)
    (hAc : IsCompact A) : kConvHausdorffDist K A = 0 ↔ Convex ℝ A := by
  constructor
  · intro h0
    have hsub : convexHull ℝ A ⊆ A := by
      intro x hx
      have hx0 : kPointSetDist K x A = 0 :=
        le_antisymm (h0 ▸ kPointSetDist_le_kConvHausdorffDist hK hAc hx)
          (kPointSetDist_nonneg K x A)
      obtain ⟨a, ha, hga⟩ := exists_mem_kPointSetDist_eq hK hA hAc x
      have hxa : x - a = 0 := hK.gauge_eq_zero_iff.mp (hga.trans hx0)
      rwa [sub_eq_zero.mp hxa]
    exact Subset.antisymm hsub (subset_convexHull ℝ A) ▸ convex_convexHull ℝ A
  · intro hconv
    refine le_antisymm ?_ (kConvHausdorffDist_nonneg K A)
    rw [kConvHausdorffDist_le_iff hK hA hAc, hconv.convexHull_eq]
    exact fun x hx ↦ (kPointSetDist_le_of_mem hx).trans (by simp)

/-- For any two points $u, v \in \mathbb{R}^n$, $d^{(K)}(\{u, v\}) = \|u - v\|_K / 2$. -/
theorem kConvHausdorffDist_pair (hK : IsSymmetricConvexBody K)
    (u v : EuclideanSpace ℝ (Fin n)) : kConvHausdorffDist K {u, v} = gauge K (u - v) / 2 := by
  have hne : ({u, v} : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨u, by simp⟩
  have hcomp : IsCompact ({u, v} : Set (EuclideanSpace ℝ (Fin n))) :=
    isCompact_singleton.insert u
  have hnn : 0 ≤ gauge K (u - v) := gauge_nonneg _
  refine le_antisymm ?_ ?_
  · rw [kConvHausdorffDist_le_iff hK hne hcomp, convexHull_pair]
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    rcases le_or_gt a (1 / 2) with ha_half | ha_half
    · refine (kPointSetDist_le_of_mem (by simp : v ∈ ({u, v} : Set _))).trans ?_
      rw [show a • u + b • v - v = a • (u - v) by ext i; simp [show b = 1 - a by linarith]; ring,
        hK.gauge_smul, abs_of_nonneg ha]
      linarith [mul_le_mul_of_nonneg_right ha_half hnn]
    · refine (kPointSetDist_le_of_mem (by simp : u ∈ ({u, v} : Set _))).trans ?_
      rw [show a • u + b • v - u = b • (v - u) by ext i; simp [show a = 1 - b by linarith]; ring,
        hK.gauge_smul, abs_of_nonneg hb, hK.gauge_sub_comm v u]
      linarith [mul_le_mul_of_nonneg_right (show b ≤ 1 / 2 by linarith) hnn]
  · let m : EuclideanSpace ℝ (Fin n) := midpoint ℝ u v
    have hm_mem : m ∈ convexHull ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [convexHull_pair]; exact midpoint_mem_segment u v
    refine le_trans ?_ (kPointSetDist_le_kConvHausdorffDist hK hcomp hm_mem)
    rw [le_kPointSetDist_iff hne]; intro w hw
    rcases Set.mem_insert_iff.mp hw with hwu | hwv
    · rw [hwu, show m - u = (2 : ℝ)⁻¹ • (v - u) by ext i; simp [m, midpoint_eq_smul_add]; ring,
        hK.gauge_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), hK.gauge_sub_comm v u]; linarith
    · rw [Set.mem_singleton_iff.mp hwv,
        show m - v = (2 : ℝ)⁻¹ • (u - v) by ext i; simp [m, midpoint_eq_smul_add]; ring,
        hK.gauge_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith

/-- If $x \in A + \mathrm{conv}(B)$ for nonempty compact $B$, $d^{(K)}(x, A + B) \le d^{(K)}(B)$. -/
theorem kPointSetDist_add_le_of_mem_add_convexHull (hK : IsSymmetricConvexBody K)
    (hB : B.Nonempty) (hBc : IsCompact B) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ A + convexHull ℝ B) : kPointSetDist K x (A + B) ≤ kConvHausdorffDist K B := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
  have hsub : a +ᵥ B ⊆ A + B := by rintro _ ⟨b', hb', rfl⟩; exact Set.add_mem_add ha hb'
  exact (kPointSetDist_mono_set (a + b) hB.vadd_set hsub).trans
    ((kPointSetDist_vadd K a b B).trans_le (kPointSetDist_le_kConvHausdorffDist hK hBc hb))

/-- If $x \in \mathrm{conv}(A) + B$ for nonempty compact $A$, $d^{(K)}(x, A + B) \le d^{(K)}(A)$. -/
theorem kPointSetDist_add_le_of_mem_convexHull_add (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ convexHull ℝ A + B) : kPointSetDist K x (A + B) ≤ kConvHausdorffDist K A := by
  rw [add_comm A B]; rw [add_comm (convexHull ℝ A) B] at hx
  exact kPointSetDist_add_le_of_mem_add_convexHull hK hA hAc hx

/-- $1$-subadditivity $d^{(K)}(A + B) \le d^{(K)}(A) + d^{(K)}(B)$ on nonempty compact sets. -/
theorem kConvHausdorffDist_add_le_add (hK : IsSymmetricConvexBody K)
    (hA : A.Nonempty) (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B) :
    kConvHausdorffDist K (A + B) ≤ kConvHausdorffDist K A + kConvHausdorffDist K B := by
  rw [kConvHausdorffDist_le_iff hK (hA.add hB) (hAc.add hBc), convexHull_add]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
  obtain ⟨a, ha, hga⟩ := exists_mem_kPointSetDist_eq hK hA hAc y
  obtain ⟨b, hb, hgb⟩ := exists_mem_kPointSetDist_eq hK hB hBc z
  calc kPointSetDist K (y + z) (A + B)
      ≤ gauge K (y + z - (a + b)) := kPointSetDist_le_of_mem (Set.add_mem_add ha hb)
    _ ≤ gauge K (y - a) + gauge K (z - b) := by
        rw [show y + z - (a + b) = (y - a) + (z - b) by abel]; exact hK.gauge_add_le _ _
    _ ≤ kConvHausdorffDist K A + kConvHausdorffDist K B := by
        rw [hga, hgb]
        exact add_le_add (kPointSetDist_le_kConvHausdorffDist hK hAc hy)
          (kPointSetDist_le_kConvHausdorffDist hK hBc hz)

end SumsetAndPairs
end GeneralizedHausdorffDistance

/-! ### 3. $\ell_p$-norm, $\ell_p$-unit ball, and $\ell_p$ Hausdorff distance from convex hull -/

section LpHausdorffDistance

/-- The $\ell_p$-norm $\|x\|_p$ of a vector $x \in \mathbb{R}^n$, aliasing `Convex.lpNorm`. -/
noncomputable abbrev lpNorm {n : ℕ} (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Convex.lpNorm p x

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def {n : ℕ} (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p x = ‖WithLp.toLp p (WithLp.ofLp x)‖ := rfl

/-- Point-to-set $\ell_p$-distance $d^{(l_p)}(x, A) = \inf_{a \in A} \|x - a\|_p$. -/
noncomputable def lpPointSetDist {n : ℕ} (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ := sInf ((fun a ↦ lpNorm p (x - a)) '' A)

/-- Definitional unfolding of `lpPointSetDist`. -/
theorem lpPointSetDist_def {n : ℕ} (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    lpPointSetDist p x A = sInf ((fun a ↦ lpNorm p (x - a)) '' A) := by
  rw [lpPointSetDist]

/-- $\ell_p$ Hausdorff distance from convex hull $d^{(l_p)}(A)$. -/
noncomputable def lpConvHausdorffDist {n : ℕ} (p : ℝ≥0∞)
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun x ↦ lpPointSetDist p x A) '' convexHull ℝ A)

/-- Definitional unfolding of `lpConvHausdorffDist`. -/
theorem lpConvHausdorffDist_def {n : ℕ} (p : ℝ≥0∞) (A : Set (EuclideanSpace ℝ (Fin n))) :
    lpConvHausdorffDist p A = sSup ((fun x ↦ lpPointSetDist p x A) '' convexHull ℝ A) := by
  rw [lpConvHausdorffDist]

/-- Closed unit $\ell_p$-ball $B_p^n = \{x \in \mathbb{R}^n \mid \|x\|_p \le 1\}$. -/
noncomputable def lpUnitBall (n : ℕ) (p : ℝ≥0∞) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lpNorm p x ≤ 1}

/-- Definitional unfolding of `lpUnitBall`. -/
theorem lpUnitBall_def (n : ℕ) (p : ℝ≥0∞) : lpUnitBall n p = {x | lpNorm p x ≤ 1} := by
  rw [lpUnitBall]

/-- Membership characterization for `lpUnitBall`. -/
@[simp, grind =]
theorem mem_lpUnitBall_iff {n : ℕ} {p : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpUnitBall n p ↔ lpNorm p x ≤ 1 := by
  rw [lpUnitBall]; rfl

/-- At $p = 2$, `lpNorm 2` coincides with the standard Euclidean norm. -/
theorem lpNorm_two {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : lpNorm 2 x = ‖x‖ :=
  Convex.lpNorm_two_eq x

/-- At $p = 2$, `lpUnitBall n 2` is the closed Euclidean unit ball. -/
@[simp]
theorem lpUnitBall_two (n : ℕ) :
    lpUnitBall n 2 = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x; simp [lpUnitBall, Metric.mem_closedBall, dist_zero_right]

/-- For finite $p > 0$, $\|x\|_p = (\sum_{i=0}^{n-1} |x_i|^p)^{1/p}$. -/
theorem lpNorm_ofReal_eq_rpow_sum {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm (ENNReal.ofReal p) x = (∑ i : Fin n, |x i| ^ p) ^ (1 / p) :=
  Convex.lpNorm_ofReal_eq_sum hp x

/-- For finite $p > 0$, $\|x\|_p^p = \sum_{i=0}^{n-1} |x_i|^p$. -/
theorem lpNorm_ofReal_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    (lpNorm (ENNReal.ofReal p) x) ^ p = ∑ i : Fin n, |x i| ^ p :=
  Convex.lpNorm_ofReal_rpow_eq_sum hp x

/-- Planar ($n = 2$) coordinate formula for `lpNorm (ENNReal.ofReal p)` when $p > 0$. -/
theorem lpNorm_ofReal_eq_rpow_add_two {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin 2)) :
    lpNorm (ENNReal.ofReal p) x = (|x 0| ^ p + |x 1| ^ p) ^ (1 / p) := by
  rw [lpNorm_ofReal_eq_rpow_sum hp x, Fin.sum_univ_two]

/-- Planar ($n = 2$) $p$-th power coordinate formula: $\|x\|_p^p = |x_0|^p + |x_1|^p$ ($p > 0$). -/
theorem lpNorm_ofReal_rpow_two {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin 2)) :
    (lpNorm (ENNReal.ofReal p) x) ^ p = |x 0| ^ p + |x 1| ^ p := by
  rw [lpNorm_ofReal_rpow hp x, Fin.sum_univ_two]

/-- Planar ($n = 2$) $\ell_1$-norm coordinate formula: $\|x\|_1 = |x_0| + |x_1|$. -/
theorem lpNorm_one_eq_add_two (x : EuclideanSpace ℝ (Fin 2)) :
    lpNorm 1 x = |x 0| + |x 1| :=
  (Convex.lpNorm_one_eq x).trans (Fin.sum_univ_two _)

/-- Planar ($n = 2$) $\ell_\infty$-norm coordinate formula: $\|x\|_\infty = \max(|x_0|, |x_1|)$. -/
theorem lpNorm_top_eq_max_two (x : EuclideanSpace ℝ (Fin 2)) :
    lpNorm ⊤ x = max |x 0| |x 1| := by
  refine (Convex.lpNorm_top_eq x).trans (le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_))
  · fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  · exact le_ciSup (f := fun i : Fin 2 ↦ |x i|) (Set.finite_range _).bddAbove (0 : Fin 2)
  · exact le_ciSup (f := fun i : Fin 2 ↦ |x i|) (Set.finite_range _).bddAbove (1 : Fin 2)

/-- Vanishing of `lpNorm p` at zero for $1 \le p$. -/
theorem lpNorm_zero_vec {n : ℕ} {p : ℝ≥0∞} (_hp : 1 ≤ p) :
    lpNorm p (0 : EuclideanSpace ℝ (Fin n)) = 0 :=
  Convex.lpNorm_zero p

/-- Absolute homogeneity of `lpNorm p` for $1 \le p$. -/
theorem lpNorm_smul {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (r • x) = |r| * lpNorm p x :=
  Convex.lpNorm_smul hp r x

/-- Negation invariance of `lpNorm p` for $1 \le p$. -/
theorem lpNorm_neg {n : ℕ} {p : ℝ≥0∞} (_hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (-x) = lpNorm p x :=
  Convex.lpNorm_neg p x

/-- Triangle inequality for `lpNorm p` when $1 \le p$. -/
theorem lpNorm_add_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y :=
  Convex.lpNorm_add_le hp x y

private noncomputable def euclidToPiLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] PiLp p (fun _ : Fin n ↦ ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm)

/-- For $1 \le p \le \infty$, `lpUnitBall n p` is a symmetric convex body in $\mathbb{R}^n$. -/
theorem isSymmetricConvexBody_lpUnitBall {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsSymmetricConvexBody (lpUnitBall n p) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hball : Convex.IsCenteredSymmetricConvexBody
      (Metric.closedBall (0 : PiLp p (fun _ : Fin n ↦ ℝ)) 1) :=
    Convex.isCenteredSymmetricConvexBody_closedBall zero_lt_one
  have himg : (euclidToPiLp (n := n) p).symm ''
      Metric.closedBall (0 : PiLp p (fun _ : Fin n ↦ ℝ)) 1 = lpUnitBall n p := by
    ext x; simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, mem_lpUnitBall_iff]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by simpa [euclidToPiLp, Convex.lpNorm_def] using hy,
      fun hx ↦ ⟨euclidToPiLp p x, by simpa [euclidToPiLp, Convex.lpNorm_def] using hx,
        (euclidToPiLp p).symm_apply_apply x⟩⟩
  exact himg ▸ hball.image_continuousLinearEquiv (euclidToPiLp p).symm

/-- For $1 \le p \le \infty$, the Minkowski gauge of `lpUnitBall n p` equals `lpNorm p`. -/
theorem gauge_lpUnitBall_eq_lpNorm {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin n)) : gauge (lpUnitBall n p) x = lpNorm p x := by
  have hK : IsSymmetricConvexBody (lpUnitBall n p) := isSymmetricConvexBody_lpUnitBall hp
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < lpNorm p x := (Convex.lpNorm_pos_iff p x).mpr hx
    let r : ℝ := lpNorm p x
    let y : EuclideanSpace ℝ (Fin n) := r⁻¹ • x
    have hy_norm : lpNorm p y = 1 := by
      rw [lpNorm_smul hp, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hy_not_int : y ∉ interior (lpUnitBall n p) := by
      intro hint
      have hmap : Continuous (fun t : ℝ ↦ (1 + t) • y) :=
        (continuous_const.add continuous_id).smul continuous_const
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
        (hmap.continuousAt.preimage_mem_nhds
          ((show (1 + (0 : ℝ)) • y = y by simp).symm ▸ mem_interior_iff_mem_nhds.mp hint))
      have hmem : δ / 2 ∈ (fun t : ℝ ↦ (1 + t) • y) ⁻¹' lpUnitBall n p := hball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ_pos).le]
        exact half_lt_self hδ_pos)
      rw [Set.mem_preimage, mem_lpUnitBall_iff, lpNorm_smul hp,
        abs_of_pos (by linarith : 0 < 1 + δ / 2), hy_norm, mul_one] at hmem
      linarith
    have hy_gauge : gauge (lpUnitBall n p) y = 1 := hK.mem_frontier_iff_gauge_eq_one.mp
      (by rw [frontier, hK.isClosed.closure_eq]; exact ⟨by simp [hy_norm], hy_not_int⟩)
    have hx_eq : x = r • y := by
      dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    calc gauge (lpUnitBall n p) x = gauge (lpUnitBall n p) (r • y) := by rw [← hx_eq]
      _ = r := by rw [hK.gauge_smul r y, abs_of_pos hpos, hy_gauge, mul_one]

/-- For $1 \le p \le \infty$, `lpPointSetDist p` equals `kPointSetDist (lpUnitBall n p)`. -/
theorem lpPointSetDist_eq_kPointSetDist {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    lpPointSetDist p x A = kPointSetDist (lpUnitBall n p) x A := by
  simp_rw [lpPointSetDist, kPointSetDist, gauge_lpUnitBall_eq_lpNorm hp]

/-- For $1 \le p \le \infty$, `lpConvHausdorffDist p` equals
`kConvHausdorffDist (lpUnitBall n p)`. -/
theorem lpConvHausdorffDist_eq_kConvHausdorffDist {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    lpConvHausdorffDist p A = kConvHausdorffDist (lpUnitBall n p) A := by
  simp_rw [lpConvHausdorffDist, kConvHausdorffDist, lpPointSetDist_eq_kPointSetDist hp]

/-- At $p = 2$, `lpPointSetDist 2 x A` equals `Metric.infDist x A`. -/
@[simp]
theorem lpPointSetDist_two_eq_infDist {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : lpPointSetDist 2 x A = Metric.infDist x A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [lpPointSetDist]
  · have h1 : IsGLB ((dist x ·) '' A) (lpPointSetDist 2 x A) := by
      rw [lpPointSetDist, show ((fun a ↦ lpNorm 2 (x - a)) '' A) = ((dist x ·) '' A)
        by ext r; simp [dist_eq_norm]]
      exact isGLB_csInf (hA.image _) ⟨0, by rintro _ ⟨a, _, rfl⟩; exact dist_nonneg⟩
    exact h1.unique (Metric.isGLB_infDist hA)

/-- At $p = 2$, for nonempty compact $A \subseteq \mathbb{R}^n$,
$d^{(l_2)}(A) = d_H(A, \mathrm{conv}(A))$. -/
theorem lpConvHausdorffDist_two_eq_hausdorffDist {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A.Nonempty) (hAc : IsCompact A) :
    lpConvHausdorffDist 2 A = Metric.hausdorffDist A (convexHull ℝ A) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hK : IsSymmetricConvexBody (lpUnitBall n 2) := isSymmetricConvexBody_lpUnitBall hp
  have hfin : Metric.hausdorffEDist (convexHull ℝ A) A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hA.convexHull (𝕜 := ℝ)) hA
      hAc.convexHull.isBounded hAc.isBounded
  refine le_antisymm ?_ ?_
  · rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp, kConvHausdorffDist_le_iff hK hA hAc]
    intro x hx
    rw [← lpPointSetDist_eq_kPointSetDist hp, lpPointSetDist_two_eq_infDist,
      Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hx hfin
  · refine Metric.hausdorffDist_le_of_infDist
      (by rw [lpConvHausdorffDist_eq_kConvHausdorffDist hp]; exact kConvHausdorffDist_nonneg _ A)
      (fun a ha ↦ by
        rw [Metric.infDist_zero_of_mem (subset_convexHull ℝ A ha),
          lpConvHausdorffDist_eq_kConvHausdorffDist hp]
        exact kConvHausdorffDist_nonneg _ A) fun x hx ↦ ?_
    rw [← lpPointSetDist_two_eq_infDist, lpPointSetDist_eq_kPointSetDist hp,
      lpConvHausdorffDist_eq_kConvHausdorffDist hp]
    exact kPointSetDist_le_kConvHausdorffDist hK hAc hx

end LpHausdorffDistance

/-! ### 4. Affine dimension and parallelism -/

section AffineDimAndParallelism

/-- The convex hull of a Minkowski sum equals the Minkowski sum of the convex hulls. -/
theorem convexHull_add_eq {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    convexHull ℝ (A + B) = convexHull ℝ A + convexHull ℝ B := convexHull_add A B

/-- Affine dimension $\dim(\mathrm{aff}(A))$ of $A \subseteq \mathbb{R}^n$. -/
noncomputable def setAffineDim {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ A).direction

/-- Definitional unfolding of `setAffineDim`. -/
theorem setAffineDim_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    setAffineDim A = Module.finrank ℝ (affineSpan ℝ A).direction := by
  rw [setAffineDim]

/-- For every $A \subseteq \mathbb{R}^n$, $\dim(\mathrm{aff}(A)) \le n$. -/
theorem setAffineDim_le {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : setAffineDim A ≤ n :=
  (Submodule.finrank_le (affineSpan ℝ A).direction).trans_eq finrank_euclideanSpace_fin

/-- Any set of positive affine dimension is nonempty. -/
theorem nonempty_of_one_le_setAffineDim {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : 1 ≤ setAffineDim A) : A.Nonempty := by
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; subst hempty
  simp [setAffineDim] at h

/-- Taking the convex hull preserves `setAffineDim`. -/
@[simp]
theorem setAffineDim_convexHull {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    setAffineDim (convexHull ℝ A) = setAffineDim A := by
  rw [setAffineDim, setAffineDim, affineSpan_convexHull]

/-- Translation invariance of `setAffineDim` under `t +ᵥ A`. -/
theorem setAffineDim_vadd {n : ℕ} (t : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : setAffineDim (t +ᵥ A) = setAffineDim A := by
  have hvsub : (t +ᵥ A) -ᵥ (t +ᵥ A) = A -ᵥ A := by
    ext w; simp only [Set.mem_vsub, Set.mem_vadd_set, vadd_eq_add, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, by abel⟩
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨t + x, ⟨x, hx, rfl⟩, t + y, ⟨y, hy, rfl⟩, by abel⟩
  rw [setAffineDim, setAffineDim, direction_affineSpan, direction_affineSpan,
    vectorSpan_def, vectorSpan_def, hvsub]

/-- Nonempty $A \subseteq \mathbb{R}^n$ has affine dimension $0$ iff it is a singleton. -/
theorem setAffineDim_eq_zero_iff_singleton {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A.Nonempty) : setAffineDim A = 0 ↔ ∃ x, A = {x} := by
  constructor
  · intro h0; obtain ⟨x, hx⟩ := hA
    rw [setAffineDim, direction_affineSpan, Submodule.finrank_eq_zero] at h0
    refine ⟨x, Set.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hx⟩⟩
    have hmem : y -ᵥ x ∈ vectorSpan ℝ A := vsub_mem_vectorSpan ℝ hy hx
    rw [h0, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hmem
    exact Set.mem_singleton_iff.mpr hmem
  · rintro ⟨x, rfl⟩; simp [setAffineDim]

/-- Subsets $A, B \subseteq \mathbb{R}^n$ whose affine-hull directions are comparable. -/
def AreParallelSets {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (affineSpan ℝ A).direction ≤ (affineSpan ℝ B).direction ∨
    (affineSpan ℝ B).direction ≤ (affineSpan ℝ A).direction

/-- Definitional unfolding of `AreParallelSets`. -/
theorem areParallelSets_def {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin n))) :
    AreParallelSets A B =
      ((affineSpan ℝ A).direction ≤ (affineSpan ℝ B).direction ∨
        (affineSpan ℝ B).direction ≤ (affineSpan ℝ A).direction) := by
  rw [AreParallelSets]

/-- Characterization of `AreParallelSets`. -/
@[simp, grind =]
theorem areParallelSets_iff {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))} :
    AreParallelSets A B ↔
      (affineSpan ℝ A).direction ≤ (affineSpan ℝ B).direction ∨
        (affineSpan ℝ B).direction ≤ (affineSpan ℝ A).direction := by
  rw [AreParallelSets]

/-- Symmetry of `AreParallelSets`. -/
@[symm]
theorem AreParallelSets.symm {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (h : AreParallelSets A B) : AreParallelSets B A := Or.symm h

end AffineDimAndParallelism

/-! ### 5. Parallelograms and planar triangles -/

section ParallelogramsAndTriangles

/-- Parallelogram $[p_0, p_0 + u] + [0, v]$ spanned from $p_0$ by edge vectors $u, v$. -/
def parallelogram {n : ℕ} (p₀ u v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) := segment ℝ p₀ (p₀ + u) + segment ℝ 0 v

/-- Definitional unfolding of `parallelogram`. -/
theorem parallelogram_def {n : ℕ} (p₀ u v : EuclideanSpace ℝ (Fin n)) :
    parallelogram p₀ u v = segment ℝ p₀ (p₀ + u) + segment ℝ 0 v := by
  rw [parallelogram]

/-- Non-degenerate parallelogram with linearly independent edge vectors $u, v$. -/
def IsParallelogram {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ p₀ u v : EuclideanSpace ℝ (Fin n),
    LinearIndependent ℝ ![u, v] ∧ P = parallelogram p₀ u v

/-- Definitional unfolding of `IsParallelogram`. -/
theorem isParallelogram_def {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) :
    IsParallelogram P = ∃ p₀ u v : EuclideanSpace ℝ (Fin n),
      LinearIndependent ℝ ![u, v] ∧ P = parallelogram p₀ u v := by
  rw [IsParallelogram]

/-- Characterization of `IsParallelogram`. -/
@[simp, grind =]
theorem isParallelogram_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsParallelogram P ↔ ∃ p₀ u v : EuclideanSpace ℝ (Fin n),
      LinearIndependent ℝ ![u, v] ∧ P = parallelogram p₀ u v := by
  rw [IsParallelogram]

private lemma mem_segment_iff_Icc_sub {n : ℕ} (a b y : EuclideanSpace ℝ (Fin n)) :
    y ∈ segment ℝ a b ↔ ∃ s ∈ Set.Icc (0 : ℝ) 1, a + s • (b - a) = y := by
  rw [segment_eq_image]; simp only [Set.mem_image]
  exact ⟨fun ⟨s, hs, hsy⟩ ↦ ⟨s, hs, by rw [← hsy]; ext i; simp; ring⟩,
    fun ⟨s, hs, hsy⟩ ↦ ⟨s, hs, by rw [← hsy]; ext i; simp; ring⟩⟩

/-- Coordinate parameterization of `parallelogram p₀ u v` over $(s, t) \in [0, 1]^2$. -/
theorem mem_parallelogram_iff {n : ℕ} {p₀ u v x : EuclideanSpace ℝ (Fin n)} :
    x ∈ parallelogram p₀ u v ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, p₀ + s • u + t • v = x := by
  rw [parallelogram, Set.mem_add]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (mem_segment_iff_Icc_sub p₀ (p₀ + u) y).mp hy
    obtain ⟨t, ht, rfl⟩ := (mem_segment_iff_Icc_sub 0 v z).mp hz
    exact ⟨s, hs, t, ht, by simp [add_assoc]⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨p₀ + s • u, (mem_segment_iff_Icc_sub p₀ (p₀ + u) _).mpr ⟨s, hs, by simp⟩,
      t • v, (mem_segment_iff_Icc_sub 0 v _).mpr ⟨t, ht, by simp⟩, by abel⟩

/-- Every `parallelogram p₀ u v` is convex. -/
theorem convex_parallelogram {n : ℕ} (p₀ u v : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (parallelogram p₀ u v) :=
  (convex_segment p₀ (p₀ + u)).add (convex_segment 0 v)

/-- Every Minkowski sum of two closed segments is a `parallelogram`. -/
theorem segment_add_segment_eq_parallelogram {n : ℕ}
    (a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin n)) :
    segment ℝ a₁ a₂ + segment ℝ b₁ b₂ = parallelogram (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) := by
  ext x; rw [Set.mem_add, mem_parallelogram_iff]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (mem_segment_iff_Icc_sub a₁ a₂ y).mp hy
    obtain ⟨t, ht, rfl⟩ := (mem_segment_iff_Icc_sub b₁ b₂ z).mp hz
    exact ⟨s, hs, t, ht, by abel⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨a₁ + s • (a₂ - a₁), (mem_segment_iff_Icc_sub a₁ a₂ _).mpr ⟨s, hs, rfl⟩,
      b₁ + t • (b₂ - b₁), (mem_segment_iff_Icc_sub b₁ b₂ _).mpr ⟨t, ht, rfl⟩, by abel⟩

/-- Every `parallelogram p₀ u v` equals the convex hull of its four corner points. -/
theorem parallelogram_eq_convexHull_corners {n : ℕ} (p₀ u v : EuclideanSpace ℝ (Fin n)) :
    parallelogram p₀ u v = convexHull ℝ {p₀, p₀ + u, p₀ + v, p₀ + u + v} := by
  rw [parallelogram, ← convexHull_pair, ← convexHull_pair, ← convexHull_add]; congr 1; ext x
  simp only [Set.mem_add, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha | ha, b, hb | hb, rfl⟩ <;> subst a <;> subst b
    · exact Or.inl (add_zero p₀)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl (add_zero _))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (h | h | h | h) <;> rw [h]
    · exact ⟨p₀, Or.inl rfl, 0, Or.inl rfl, add_zero p₀⟩
    · exact ⟨p₀ + u, Or.inr rfl, 0, Or.inl rfl, add_zero _⟩
    · exact ⟨p₀, Or.inl rfl, v, Or.inr rfl, rfl⟩
    · exact ⟨p₀ + u, Or.inr rfl, v, Or.inr rfl, rfl⟩

/-- Every `parallelogram p₀ u v` is compact. -/
theorem isCompact_parallelogram {n : ℕ} (p₀ u v : EuclideanSpace ℝ (Fin n)) :
    IsCompact (parallelogram p₀ u v) := by
  rw [parallelogram_eq_convexHull_corners]
  exact ((((Set.finite_singleton _).insert _).insert _).insert _).isCompact_convexHull ℝ

/-- Under linear independence of $u, v$, the extreme points of `parallelogram p₀ u v` are its four
corners. -/
theorem extremePoints_parallelogram {n : ℕ} {p₀ u v : EuclideanSpace ℝ (Fin n)}
    (huv : LinearIndependent ℝ ![u, v]) :
    extremePoints ℝ (parallelogram p₀ u v) = {p₀, p₀ + u, p₀ + v, p₀ + u + v} := by
  refine Subset.antisymm
    (parallelogram_eq_convexHull_corners p₀ u v ▸ extremePoints_convexHull_subset) ?_
  have hcorner : ∀ {s₀ t₀ : ℝ}, (s₀ = 0 ∨ s₀ = 1) → (t₀ = 0 ∨ t₀ = 1) →
      p₀ + s₀ • u + t₀ • v ∈ extremePoints ℝ (parallelogram p₀ u v) := by
    intro s₀ t₀ hs₀ ht₀
    have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := by rcases hs₀ with rfl | rfl <;> norm_num
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> norm_num
    rw [mem_extremePoints_iff_left]
    refine ⟨mem_parallelogram_iff.mpr ⟨s₀, hs₀_Icc, t₀, ht₀_Icc, rfl⟩,
      fun p hp q hq ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := mem_parallelogram_iff.mp hp
    obtain ⟨s₂, hs₂, t₂, ht₂, rfl⟩ := mem_parallelogram_iff.mp hq
    have hlin : (a * s₁ + b * s₂ - s₀) • u + (a * t₁ + b * t₂ - t₀) • v = 0 := by
      ext i; have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hcomb
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi - p₀.ofLp i * hab
    have hind := Fintype.linearIndependent_iff.mp huv
      ![a * s₁ + b * s₂ - s₀, a * t₁ + b * t₂ - t₀] (by simpa [Fin.sum_univ_two] using hlin)
    have hs_eq : a * s₁ + b * s₂ = s₀ := sub_eq_zero.mp (hind 0)
    have ht_eq : a * t₁ + b * t₂ = t₀ := sub_eq_zero.mp (hind 1)
    rw [show s₁ = s₀ by rcases hs₀ with rfl | rfl <;> nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2],
      show t₁ = t₀ by rcases ht₀ with rfl | rfl <;> nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]]
  intro x hx
  rcases Set.mem_insert_iff.mp hx with h | hx
  · rw [h]; simpa using hcorner (Or.inl rfl) (Or.inl rfl)
  rcases Set.mem_insert_iff.mp hx with h | hx
  · rw [h]; simpa using hcorner (Or.inr rfl) (Or.inl rfl)
  rcases Set.mem_insert_iff.mp hx with h | hx
  · rw [h]; simpa using hcorner (Or.inl rfl) (Or.inr rfl)
  · rw [Set.mem_singleton_iff.mp hx]; simpa using hcorner (Or.inr rfl) (Or.inr rfl)

private lemma combo_mem_convexHull_triple {n : ℕ} {a b c : EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    w₁ • a + w₂ • b + w₃ • c ∈ convexHull ℝ {a, b, c} := by
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set _) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set _) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set _) := subset_convexHull ℝ _ (by simp)
  by_cases h23 : w₂ + w₃ = 0
  · simpa [show w₁ = 1 by linarith, show w₂ = 0 by linarith, show w₃ = 0 by linarith] using ha
  · have hpos : 0 < w₂ + w₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
    have hbc := (convex_convexHull ℝ {a, b, c}) hb hc (div_nonneg hw₂ hpos.le)
      (div_nonneg hw₃ hpos.le) (by rw [← add_div, div_self hpos.ne'])
    convert (convex_convexHull ℝ {a, b, c}) ha hbc hw₁ hpos.le (by linarith) using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
      mul_div_cancel₀ _ hpos.ne', ← add_assoc]

/-- Dissection of `parallelogram p₀ u v` into two triangles along $[p_0 + u, p_0 + v]$. -/
theorem parallelogram_eq_union_triangles {n : ℕ} (p₀ u v : EuclideanSpace ℝ (Fin n)) :
    parallelogram p₀ u v =
      convexHull ℝ {p₀, p₀ + u, p₀ + v} ∪ convexHull ℝ {p₀ + u + v, p₀ + u, p₀ + v} := by
  refine Subset.antisymm ?_ ?_
  · intro x hx; obtain ⟨s, hs, t, ht, rfl⟩ := mem_parallelogram_iff.mp hx
    rcases le_or_gt (s + t) 1 with hle | hgt
    · left
      rw [show p₀ + s • u + t • v = (1 - s - t) • p₀ + s • (p₀ + u) + t • (p₀ + v)
        by ext i; simp; ring]
      exact combo_mem_convexHull_triple (by linarith) hs.1 ht.1 (by ring)
    · right
      rw [show p₀ + s • u + t • v =
          (s + t - 1) • (p₀ + u + v) + (1 - t) • (p₀ + u) + (1 - s) • (p₀ + v)
        by ext i; simp; ring]
      exact combo_mem_convexHull_triple (by linarith) (by linarith [ht.2]) (by linarith [hs.2])
        (by ring)
  · rw [parallelogram_eq_convexHull_corners]
    exact Set.union_subset (convexHull_mono (by intro z hz; simp at hz ⊢; tauto))
      (convexHull_mono (by intro z hz; simp at hz ⊢; tauto))

/-- Convex hull of three affinely independent points in $\mathbb{R}^2$, aliasing
`Convex.IsSimplex`. -/
abbrev IsPlanarTriangle (T : Set (EuclideanSpace ℝ (Fin 2))) : Prop := Convex.IsSimplex T

/-- Characterization of `IsPlanarTriangle` as the convex hull of three affinely independent
points in $\mathbb{R}^2$. -/
theorem isPlanarTriangle_iff {T : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarTriangle T ↔ ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 2),
      AffineIndependent ℝ v ∧ T = convexHull ℝ (Set.range v) := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = 3 := by
    rw [finrank_euclideanSpace_fin]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s.points ∘ Fin.cast hrank.symm,
      s.independent.comp_embedding (finCongr hrank.symm).toEmbedding, ?_⟩
    rw [Affine.Simplex.closedSimplex_def]; congr 1; ext x
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank i, by simpa using hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast hrank.symm j, hj⟩⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v ∘ Fin.cast hrank, hv.comp_embedding (finCongr hrank).toEmbedding⟩, ?_⟩
    rw [Affine.Simplex.closedSimplex_def]; congr 1; ext x
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank.symm i, by simpa using hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast hrank j, hj⟩⟩

namespace IsPlanarTriangle

/-- Extreme points of $\mathrm{conv}(\mathrm{range}(v))$ equal $\mathrm{range}(v)$ for affinely
independent $v : \mathrm{Fin}\ 3 \to \mathbb{R}^2$. -/
theorem extremePoints_eq_range {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hv : AffineIndependent ℝ v) :
    extremePoints ℝ (convexHull ℝ (Set.range v)) = Set.range v :=
  Convex.extremePoints_closedSimplex ⟨v, hv⟩

end IsPlanarTriangle

end ParallelogramsAndTriangles

end Papers.arxiv_2604_20387
