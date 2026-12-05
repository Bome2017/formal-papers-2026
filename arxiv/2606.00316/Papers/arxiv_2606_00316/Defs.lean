module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tudor Micu, Cornel Pintea, George C.
   Țurcaș, "High-level convexity for products of squared Euclidean distance functions",
   arXiv:2606.00316, https://arxiv.org/abs/2606.00316. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.Gradient

/-!
# Definitions and Core API for High-Level Convexity of Squared Distance Products

This module defines the objects studied in `arXiv:2606.00316`:

* `Papers.arxiv_2606_00316.hessPosSet`: the Hessian-positive region
  `Hess⁺(f) = {x ∈ ℝⁿ : Hf(x) is positive definite}`, together with `hessPosCompl` (`K_f`),
  openness for `C²` functions (`isOpen_hessPosSet`), and equivalence with `Matrix.PosDef`
  (`mem_hessPosSet_iff_matrixPosDef`).
* `Papers.arxiv_2606_00316.isNormCoercive`: norm-coercivity `f(x) → +∞` as `‖x‖ → ∞`, with
  equivalences to cocompact tending and compactness of sublevel sets.
* `Papers.arxiv_2606_00316.criticalSet`, `Papers.arxiv_2606_00316.hMax`,
  `Papers.arxiv_2606_00316.criticalSup`: critical locus `C(f)` and extended-real suprema
  `h_max(f)` (with `sSup ∅ = ⊥`) and `γ(f)` over `K_f` and `C(f)`.
* `Papers.arxiv_2606_00316.finiteProd`, `Papers.arxiv_2606_00316.centroidVec`,
  `Papers.arxiv_2606_00316.centeredOffsets`: finite products `F_P` of squared Euclidean distances
  with centroid centering.
* `Papers.arxiv_2606_00316.twoCentreProd`, `Papers.arxiv_2606_00316.midpointVec`,
  `Papers.arxiv_2606_00316.halfDiffVec`, `Papers.arxiv_2606_00316.twoCentreDisc`:
  the two-centre product `F_{p,q}(x) = ‖x - p‖² ‖x - q‖²`, its midpoint/half-difference
  coordinates, and its discriminant polynomial `D(y)`.
* `Papers.arxiv_2606_00316.truncFn`, `Papers.arxiv_2606_00316.infVal`,
  `Papers.arxiv_2606_00316.smallestQuasiconvexLevel`,
  `Papers.arxiv_2606_00316.smallestConvexLevel`: truncation operator `T_τ(f)` and smallest
  quasiconvexity/convexity truncation levels `sql(f)` and `scl(f)` over `τ ≥ inf f`.

## Source correspondence

* Section 2 (`Hessp(f)`, `K_f`, norm-coercive, `h_max(f)`, `C(f)`, `γ(f)`): `hessPosSet` through
  `exists_mem_criticalSet_eq_criticalSup`.
* Section 3 (`F_P`, `p̄`, `u_i`): `finiteProd` through `sum_centeredOffsets_eq_zero`.
* Section 4 (`F_{p,q}`, `c`, `u`, `D(y)`): `twoCentreProd` through `twoCentreProd_normal_form`.
* Section 5 (`T_τ(f)`, `sql(f)`, `scl(f)`): `truncFn` through
  `smallestConvexLevel_le_of_forall_gt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Metric
open scoped EuclideanSpace Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_00316

section HessianPositiveAndCoercive

variable {n : ℕ}

/-- The Hessian-positive region `Hess⁺(f)` of `f : ℝⁿ → ℝ`: points `x` where the Hessian
operator `TauCeti.hessianOperator f x` is self-adjoint and strictly positive definite. -/
def hessPosSet (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | IsSelfAdjoint (TauCeti.hessianOperator f x) ∧
    ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪TauCeti.hessianOperator f x v, v⟫_ℝ}

/-- Definitional characterization of `hessPosSet`. -/
theorem hessPosSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hessPosSet f = {x | IsSelfAdjoint (TauCeti.hessianOperator f x) ∧
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪TauCeti.hessianOperator f x v, v⟫_ℝ} :=
  rfl

/-- Membership characterization of `hessPosSet`. -/
@[simp]
theorem mem_hessPosSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hessPosSet f ↔ IsSelfAdjoint (TauCeti.hessianOperator f x) ∧
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪TauCeti.hessianOperator f x v, v⟫_ℝ :=
  Iff.rfl

/-- At a `C²` point `x`, membership in `hessPosSet f` is strict positive definiteness of the
second Fréchet derivative bilinear form `fderiv ℝ (fderiv ℝ f) x`. -/
theorem mem_hessPosSet_iff_fderiv {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) :
    x ∈ hessPosSet f ↔
      ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v := by
  simp only [mem_hessPosSet_iff, TauCeti.inner_hessianOperator_left]
  exact and_iff_right hf.isSelfAdjoint_hessianOperator

/-- In any orthonormal basis `b` of `ℝⁿ`, `x ∈ hessPosSet f` if and only if the matrix of
`TauCeti.hessianOperator f x` in `b` is `Matrix.PosDef`. -/
theorem mem_hessPosSet_iff_matrixPosDef (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ hessPosSet f ↔
      (LinearMap.toMatrix b.toBasis b.toBasis
        (TauCeti.hessianOperator f x).toLinearMap).PosDef := by
  set T := TauCeti.hessianOperator f x
  set M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap
  have hM_entry : ∀ i j : Fin n, M i j = ⟪b i, T (b j)⟫_ℝ := fun i j ↦ by
    simpa [M, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply] using
      LinearMap.toMatrix_apply b.toBasis b.toBasis T.toLinearMap i j
  have hbilin : ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪u, T v⟫_ℝ = ∑ i, ∑ j, b.repr u i * (b.repr v j * M i j) := fun u v ↦ by
    calc ⟪u, T v⟫_ℝ
        = ⟪∑ i, b.repr u i • b i, T (∑ j, b.repr v j • b j)⟫_ℝ := by
          rw [b.sum_repr u, b.sum_repr v]
      _ = ∑ i, b.repr u i * ∑ j, b.repr v j * ⟪b i, T (b j)⟫_ℝ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, starRingEnd_apply, star_trivial, map_sum, inner_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, inner_smul_right]
      _ = ∑ i, ∑ j, b.repr u i * (b.repr v j * M i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hM_entry i j]
  have hinner : ∀ c : Fin n → ℝ,
      star c ⬝ᵥ (M *ᵥ c) = ⟪T (b.repr.symm (WithLp.toLp 2 c)),
        b.repr.symm (WithLp.toLp 2 c)⟫_ℝ := fun c ↦ by
    let v : EuclideanSpace ℝ (Fin n) := b.repr.symm (WithLp.toLp 2 c)
    have hvc : ∀ i, b.repr v i = c i := fun i ↦ by simp [v]
    rw [real_inner_comm, hbilin v v]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hvc i, hvc j]
    ring
  have hsymm_iff : IsSelfAdjoint T ↔ M.IsHermitian := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    constructor
    · intro hsym
      have hsym' : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := hsym
      ext i j
      rw [Matrix.conjTranspose_apply, star_trivial, hM_entry j i, hM_entry i j]
      calc ⟪b j, T (b i)⟫_ℝ = ⟪T (b i), b j⟫_ℝ := real_inner_comm _ _
        _ = ⟪b i, T (b j)⟫_ℝ := hsym' (b i) (b j)
    · intro hH u v
      change ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ
      calc ⟪T u, v⟫_ℝ = ⟪v, T u⟫_ℝ := real_inner_comm _ _
        _ = ∑ i, ∑ j, b.repr v i * (b.repr u j * M i j) := hbilin v u
        _ = ∑ j, ∑ i, b.repr u j * (b.repr v i * M j i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hji : M i j = M j i := by
              have hcon := congrFun (congrFun hH.eq j) i
              simpa [Matrix.conjTranspose_apply] using hcon
            rw [hji]
            ring
        _ = ⟪u, T v⟫_ℝ := (hbilin u v).symm
  rw [mem_hessPosSet_iff, Matrix.posDef_iff_dotProduct_mulVec, hsymm_iff]
  refine and_congr_right fun _ ↦ ⟨fun hpos c hc ↦ ?_, fun hpos v hv ↦ ?_⟩
  · have hv0 : b.repr.symm (WithLp.toLp 2 c) ≠ 0 := by
      intro hz
      apply hc
      have hlp : WithLp.toLp 2 c = 0 := by simpa using congrArg b.repr hz
      ext i
      exact congrFun (congrArg WithLp.ofLp hlp) i
    rw [hinner c]
    exact hpos _ hv0
  · let c : Fin n → ℝ := fun i ↦ b.repr v i
    have hc : c ≠ 0 := by
      intro hz
      apply hv
      apply b.repr.injective
      ext i
      change b.repr v i = (b.repr 0) i
      rw [map_zero]
      exact congrFun hz i
    have hv_eq : b.repr.symm (WithLp.toLp 2 c) = v := b.repr.symm_apply_apply v
    have hpos_c : 0 < star c ⬝ᵥ (M *ᵥ c) := hpos hc
    rw [hinner c, hv_eq] at hpos_c
    exact hpos_c

/-- On `ℝ⁰`, every point belongs to `hessPosSet f`. -/
theorem hessPosSet_eq_univ_of_zero (f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    hessPosSet f = Set.univ := by
  ext x
  simp only [mem_hessPosSet_iff, Set.mem_univ, iff_true]
  refine ⟨?_, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
  simp

/-- The Hessian-positive region of a `C²` function on `ℝⁿ` is open. -/
theorem isOpen_hessPosSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsOpen (hessPosSet f) := by
  by_cases hn : n = 0
  · subst hn
    rw [hessPosSet_eq_univ_of_zero f]
    exact isOpen_univ
  have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
  have hcontT : Continuous (TauCeti.hessianOperator f) :=
    (hf.contDiff_hessianOperator (by norm_num : (0 : WithTop ℕ∞) + 2 ≤ 2)).continuous
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  have hSne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hpos_n⟩ 1, by simp⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ ⟪TauCeti.hessianOperator f x₀ v, v⟫_ℝ
  have hg_cont : Continuous g :=
    ((TauCeti.hessianOperator f x₀).continuous.inner continuous_id)
  obtain ⟨v₀, hv₀S, hv₀min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
    hSne hg_cont.continuousOn
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    simp [h0] at hv₀S
  let m : ℝ := g v₀
  have hm_pos : 0 < m := hx₀.2 v₀ hv₀_ne
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp hcontT x₀ (m / 2) (half_pos hm_pos)
  refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
  refine ⟨hf.contDiffAt.isSelfAdjoint_hessianOperator, fun w hw ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have huS : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hnw.ne']
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huS
  have hdiff_bound : |⟪(TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) u, u⟫_ℝ| <
      m / 2 := by
    have hcs2 := abs_real_inner_le_norm
      ((TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) u) u
    have hop := (TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀).le_opNorm u
    have hdist : ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀‖ < m / 2 := by
      simpa only [dist_eq_norm] using hδ x (Metric.mem_ball.mp hx)
    calc |⟪(TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) u, u⟫_ℝ|
        ≤ ‖(TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) u‖ * ‖u‖ := hcs2
      _ ≤ (‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hop (norm_nonneg u)
      _ = ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀‖ := by
          rw [hu_norm, mul_one, mul_one]
      _ < m / 2 := hdist
  have hu_pos : 0 < ⟪TauCeti.hessianOperator f x u, u⟫_ℝ := by
    have hsub : ⟪TauCeti.hessianOperator f x u, u⟫_ℝ =
        g u + ⟪(TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) u, u⟫_ℝ := by
      simp [g, inner_sub_left]
    have h1 : m ≤ g u := hv₀min huS
    have h2 : -(m / 2) < ⟪(TauCeti.hessianOperator f x - TauCeti.hessianOperator f x₀) u, u⟫_ℝ :=
      (abs_lt.mp hdiff_bound).1
    linarith
  have hw_eq : ⟪TauCeti.hessianOperator f x w, w⟫_ℝ =
      ‖w‖ ^ 2 * ⟪TauCeti.hessianOperator f x u, u⟫_ℝ := by
    have hwu : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnw.ne']
    conv_lhs => rw [hwu]
    simp only [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    ring
  rw [hw_eq]
  exact mul_pos (sq_pos_of_pos hnw) hu_pos

/-- The Hessian-positive complement `K_f = ℝⁿ \ Hess⁺(f)`. -/
def hessPosCompl (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (hessPosSet f)ᶜ

/-- Definitional unfolding of `hessPosCompl`. -/
theorem hessPosCompl_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hessPosCompl f = (hessPosSet f)ᶜ :=
  rfl

/-- Membership characterization of `hessPosCompl`. -/
@[simp]
theorem mem_hessPosCompl_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hessPosCompl f ↔ x ∉ hessPosSet f :=
  Iff.rfl

/-- The Hessian-positive complement of a `C²` function is closed. -/
theorem isClosed_hessPosCompl {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsClosed (hessPosCompl f) :=
  (isOpen_hessPosSet hf).isClosed_compl

/-- A bounded Hessian-positive complement of a `C²` function on `ℝⁿ` is compact. -/
theorem isCompact_hessPosCompl_of_isBounded {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hbdd : Bornology.IsBounded (hessPosCompl f)) : IsCompact (hessPosCompl f) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_hessPosCompl hf) hbdd

/-- A function `f : ℝⁿ → ℝ` is norm-coercive if `f x → +∞` as `‖x‖ → ∞`. -/
def isNormCoercive (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → M ≤ f x

/-- Definitional characterization of `isNormCoercive`. -/
theorem isNormCoercive_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    isNormCoercive f ↔ ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → M ≤ f x :=
  Iff.rfl

/-- Norm-coercivity is equivalent to tending to `+∞` along the cocompact filter of `ℝⁿ`. -/
theorem isNormCoercive_iff_tendsto_cocompact {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    isNormCoercive f ↔
      Filter.Tendsto f (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atTop := by
  rw [← comap_dist_left_atTop_eq_cocompact (0 : EuclideanSpace ℝ (Fin n))]
  simp_rw [show (dist (0 : EuclideanSpace ℝ (Fin n))) = fun x ↦ ‖x‖ from
    funext fun x ↦ dist_zero_left x, Filter.tendsto_atTop, Filter.eventually_comap,
    Filter.eventually_atTop]
  constructor
  · intro h M
    obtain ⟨R, hR⟩ := h M
    refine ⟨R, fun r hr x hxr ↦ hR x (hxr ▸ hr)⟩
  · intro h M
    obtain ⟨R, hR⟩ := h M
    exact ⟨R, fun x hx ↦ hR ‖x‖ hx x rfl⟩

/-- Sublevel sets of a norm-coercive function are bounded. -/
theorem isBounded_sublevel_of_isNormCoercive {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : isNormCoercive f) (c : ℝ) : Bornology.IsBounded {x | f x ≤ c} := by
  obtain ⟨R, hR⟩ := hf (c + 1)
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
  refine ⟨max R 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hle := hR x ((le_max_left R 0).trans hgt.le)
  have hfx : f x ≤ c := hx
  linarith

/-- Sublevel sets of a continuous norm-coercive function are compact. -/
theorem isCompact_sublevel_of_isNormCoercive {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous f) (hf : isNormCoercive f) (c : ℝ) : IsCompact {x | f x ≤ c} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const)
    (isBounded_sublevel_of_isNormCoercive hf c)

/-- The critical set `C(f) = {x ∈ ℝⁿ : ∇f(x) = 0}`. -/
def criticalSet (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∇ f x = 0}

/-- Definitional unfolding of `criticalSet`. -/
theorem criticalSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    criticalSet f = {x | ∇ f x = 0} :=
  rfl

/-- Membership characterization of `criticalSet`. -/
@[simp]
theorem mem_criticalSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ criticalSet f ↔ ∇ f x = 0 :=
  Iff.rfl

/-- Characterization of `criticalSet` in terms of the Fréchet derivative. -/
theorem mem_criticalSet_iff_fderiv {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ criticalSet f ↔ fderiv ℝ f x = 0 :=
  TauCeti.gradient_eq_zero_iff

/-- The critical set of a `C¹` function is closed. -/
theorem isClosed_criticalSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) :
    IsClosed (criticalSet f) :=
  isClosed_eq (hf.continuous_gradient one_ne_zero) continuous_const

/-- A continuous norm-coercive function attains a global minimum on `ℝⁿ`. -/
theorem exists_isMinOn_univ_of_isNormCoercive {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous f) (hf : isNormCoercive f) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), IsMinOn f Set.univ x₀ := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | f x ≤ f 0}
  have hS_cpt : IsCompact S := isCompact_sublevel_of_isNormCoercive hcont hf (f 0)
  have hS_ne : S.Nonempty := ⟨0, show f 0 ≤ f 0 from le_rfl⟩
  obtain ⟨x₀, hx₀S, hmin⟩ := hS_cpt.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ S
  · exact hmin hy
  · have hlt : f 0 < f y := lt_of_not_ge hy
    have hmin0 : f x₀ ≤ f 0 := hmin (show (0 : EuclideanSpace ℝ (Fin n)) ∈ S from
      show f 0 ≤ f 0 from le_rfl)
    exact hmin0.trans hlt.le

/-- Every global minimum of a `C¹` norm-coercive function lies in its critical set. -/
theorem exists_mem_criticalSet_isMin_of_isNormCoercive {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hcoerc : isNormCoercive f) :
    ∃ x₀ ∈ criticalSet f, IsMinOn f Set.univ x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_univ_of_isNormCoercive hf.continuous hcoerc
  refine ⟨x₀, ?_, hx₀⟩
  rw [mem_criticalSet_iff_fderiv]
  have hloc : IsLocalMin f x₀ := Filter.Eventually.of_forall fun y ↦ hx₀ (Set.mem_univ y)
  exact IsLocalMin.fderiv_eq_zero hloc

/-- The extended-real supremum `h_max(f) = sup_{x ∈ K_f} f(x)` (with `sSup ∅ = ⊥ = -∞`). -/
noncomputable def hMax (f : EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  sSup ((fun x ↦ (f x : EReal)) '' hessPosCompl f)

/-- Definitional unfolding of `hMax`. -/
theorem hMax_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    hMax f = sSup ((fun x ↦ (f x : EReal)) '' hessPosCompl f) :=
  rfl

/-- `hMax f = ⊥` if and only if the Hessian-positive complement is empty. -/
theorem hMax_eq_bot_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    hMax f = ⊥ ↔ hessPosCompl f = ∅ := by
  rw [hMax_def, sSup_eq_bot]
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hbot := h (f x : EReal) ⟨x, hx, rfl⟩
    exact EReal.coe_ne_bot (f x) hbot
  · intro he y hy
    rw [he] at hy
    simp at hy

/-- Every point `x ∈ K_f` satisfies `(f x : EReal) ≤ hMax f`. -/
theorem le_hMax_of_mem_hessPosCompl {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ hessPosCompl f) :
    (f x : EReal) ≤ hMax f :=
  le_sSup ⟨x, hx, rfl⟩

/-- If `hMax f < (c : EReal)` and `c ≤ f x`, then `x ∈ hessPosSet f`. -/
theorem mem_hessPosSet_of_hMax_lt {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hc : hMax f < (c : EReal)) {x : EuclideanSpace ℝ (Fin n)} (hx : c ≤ f x) :
    x ∈ hessPosSet f := by
  by_contra hnot
  have hle : (f x : EReal) ≤ hMax f := le_hMax_of_mem_hessPosCompl hnot
  have hcle : (c : EReal) ≤ (f x : EReal) := EReal.coe_le_coe_iff.mpr hx
  exact not_lt_of_ge (hcle.trans hle) hc

/-- Upper bound criterion for `hMax f`. -/
theorem hMax_le_of_forall_mem {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : EReal}
    (hm : ∀ x ∈ hessPosCompl f, (f x : EReal) ≤ m) : hMax f ≤ m := by
  rw [hMax_def]
  exact sSup_le fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ hm x hx

/-- When `f` is continuous and `K_f` is nonempty and compact, `hMax f` is finite and attained. -/
theorem exists_mem_hessPosCompl_eq_hMax {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hne : (hessPosCompl f).Nonempty) (hcpt : IsCompact (hessPosCompl f)) :
    ∃ m : ℝ, ∃ x ∈ hessPosCompl f, f x = m ∧ hMax f = (m : EReal) ∧
      ∀ y ∈ hessPosCompl f, f y ≤ m := by
  obtain ⟨x, hx, hmax⟩ := hcpt.exists_isMaxOn hne hf.continuousOn
  refine ⟨f x, x, hx, rfl, le_antisymm ?_ (le_hMax_of_mem_hessPosCompl hx), fun y hy ↦ hmax hy⟩
  exact hMax_le_of_forall_mem fun y hy ↦ EReal.coe_le_coe_iff.mpr (hmax hy)

/-- The extended-real critical supremum `γ(f) = sup_{x ∈ C(f)} f(x)`. -/
noncomputable def criticalSup (f : EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  sSup ((fun x ↦ (f x : EReal)) '' criticalSet f)

/-- Definitional unfolding of `criticalSup`. -/
theorem criticalSup_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    criticalSup f = sSup ((fun x ↦ (f x : EReal)) '' criticalSet f) :=
  rfl

/-- Every value strictly above `criticalSup f` is not taken at any critical point. -/
theorem notMem_criticalSet_of_criticalSup_lt {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (hc : criticalSup f < (c : EReal)) {x : EuclideanSpace ℝ (Fin n)} (hx : f x = c) :
    x ∉ criticalSet f := by
  intro hcrit
  have hle : (c : EReal) ≤ criticalSup f := by
    rw [criticalSup_def, ← hx]
    exact le_sSup ⟨x, hcrit, rfl⟩
  exact not_lt_of_ge hle hc

/-- When `f` is continuous and `C(f)` is nonempty and compact, `criticalSup f` is finite and
attained. -/
theorem exists_mem_criticalSet_eq_criticalSup {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hne : (criticalSet f).Nonempty) (hcpt : IsCompact (criticalSet f)) :
    ∃ γ : ℝ, ∃ x ∈ criticalSet f, f x = γ ∧ criticalSup f = (γ : EReal) ∧
      ∀ y ∈ criticalSet f, f y ≤ γ := by
  obtain ⟨x, hx, hmax⟩ := hcpt.exists_isMaxOn hne hf.continuousOn
  refine ⟨f x, x, hx, rfl, le_antisymm ?_ ?_, fun y hy ↦ hmax hy⟩
  · rw [criticalSup_def]
    exact sSup_le fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ EReal.coe_le_coe_iff.mpr (hmax hy)
  · rw [criticalSup_def]
    exact le_sSup ⟨x, hx, rfl⟩

end HessianPositiveAndCoercive

section FiniteAndTwoCentreProducts

variable {n : ℕ}

/-- Finite product `F_P(x) = ∏_{p ∈ P} ‖x - p‖²` of squared Euclidean distances. -/
noncomputable def finiteProd (P : List (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (P.map fun p ↦ ‖x - p‖ ^ 2).prod

/-- Definitional unfolding of `finiteProd`. -/
theorem finiteProd_def (P : List (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    finiteProd P x = (P.map fun p ↦ ‖x - p‖ ^ 2).prod :=
  rfl

@[simp]
theorem finiteProd_nil (x : EuclideanSpace ℝ (Fin n)) : finiteProd [] x = 1 :=
  rfl

@[simp]
theorem finiteProd_cons (p : EuclideanSpace ℝ (Fin n)) (P : List (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    finiteProd (p :: P) x = ‖x - p‖ ^ 2 * finiteProd P x :=
  rfl

/-- Fin-indexed product formula `finiteProd P x = ∏ i : Fin P.length, ‖x - P[i]‖ ^ 2`. -/
theorem finiteProd_eq_fin_prod (P : List (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    finiteProd P x = ∏ i : Fin P.length, ‖x - P[i]‖ ^ 2 := by
  rw [finiteProd_def, ← List.prod_ofFn]
  congr 1
  refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Nonnegativity of `finiteProd P x`. -/
theorem finiteProd_nonneg (P : List (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ finiteProd P x := by
  rw [finiteProd_eq_fin_prod]
  exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- Every `finiteProd P` is smooth (`C^∞`). -/
theorem contDiff_finiteProd {m : WithTop ℕ∞} (P : List (EuclideanSpace ℝ (Fin n))) :
    ContDiff ℝ m (finiteProd P) := by
  induction P with
  | nil =>
      rw [show finiteProd ([] : List (EuclideanSpace ℝ (Fin n))) = fun _ ↦ (1 : ℝ) from
        funext finiteProd_nil]
      exact contDiff_const
  | cons p P ih =>
      rw [show finiteProd (p :: P) = fun x ↦ ‖x - p‖ ^ 2 * finiteProd P x from
        funext (finiteProd_cons p P)]
      have hlin : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ x - p) :=
        contDiff_id.sub contDiff_const
      have hsq : ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - p‖ ^ 2) := by
        simpa only [real_inner_self_eq_norm_sq] using hlin.inner ℝ hlin
      exact hsq.mul ih

/-- The centroid `p̄ = (1 / m) ∑ pᵢ` of a finite configuration `P` in `ℝⁿ` (`0` for `[]`). -/
noncomputable def centroidVec (P : List (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) :=
  ((P.length : ℝ)⁻¹) • ∑ i : Fin P.length, P[i]

/-- Definitional unfolding of `centroidVec`. -/
theorem centroidVec_def (P : List (EuclideanSpace ℝ (Fin n))) :
    centroidVec P = ((P.length : ℝ)⁻¹) • ∑ i : Fin P.length, P[i] :=
  rfl

/-- Centered offsets `uᵢ = pᵢ - p̄` relative to the centroid. -/
noncomputable def centeredOffsets (P : List (EuclideanSpace ℝ (Fin n))) (i : Fin P.length) :
    EuclideanSpace ℝ (Fin n) :=
  P[i] - centroidVec P

/-- Definitional unfolding of `centeredOffsets`. -/
theorem centeredOffsets_def (P : List (EuclideanSpace ℝ (Fin n))) (i : Fin P.length) :
    centeredOffsets P i = P[i] - centroidVec P :=
  rfl

/-- The centered offsets of any nonempty list sum to zero. -/
theorem sum_centeredOffsets_eq_zero {P : List (EuclideanSpace ℝ (Fin n))} (hP : P ≠ []) :
    ∑ i : Fin P.length, centeredOffsets P i = 0 := by
  have hm : (P.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hP).ne'
  simp_rw [centeredOffsets_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    centroidVec_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [mul_inv_cancel₀ hm, one_smul, sub_self]

/-- The two-centre product `F_{p,q}(x) = ‖x - p‖² ‖x - q‖²`. -/
noncomputable def twoCentreProd (p q x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - p‖ ^ 2 * ‖x - q‖ ^ 2

/-- Definitional unfolding of `twoCentreProd`. -/
theorem twoCentreProd_def (p q x : EuclideanSpace ℝ (Fin n)) :
    twoCentreProd p q x = ‖x - p‖ ^ 2 * ‖x - q‖ ^ 2 :=
  rfl

@[simp]
theorem twoCentreProd_apply (p q x : EuclideanSpace ℝ (Fin n)) :
    twoCentreProd p q x = ‖x - p‖ ^ 2 * ‖x - q‖ ^ 2 :=
  rfl

/-- `twoCentreProd p q` equals `finiteProd [p, q]`. -/
theorem twoCentreProd_eq_finiteProd (p q x : EuclideanSpace ℝ (Fin n)) :
    twoCentreProd p q x = finiteProd [p, q] x := by
  rw [twoCentreProd_def, finiteProd_cons, finiteProd_cons, finiteProd_nil, mul_one]

/-- Nonnegativity of `twoCentreProd p q x`. -/
theorem twoCentreProd_nonneg (p q x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ twoCentreProd p q x :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `twoCentreProd p q` is smooth (`C^∞`). -/
theorem contDiff_twoCentreProd {m : WithTop ℕ∞} (p q : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (twoCentreProd p q) := by
  rw [show twoCentreProd p q = finiteProd [p, q] from funext (twoCentreProd_eq_finiteProd p q)]
  exact contDiff_finiteProd [p, q]

/-- Midpoint `c = (p + q) / 2` of two centres `p, q ∈ ℝⁿ`. -/
noncomputable def midpointVec (p q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (p + q)

/-- Definitional unfolding of `midpointVec`. -/
theorem midpointVec_def (p q : EuclideanSpace ℝ (Fin n)) :
    midpointVec p q = (1 / 2 : ℝ) • (p + q) :=
  rfl

/-- Half-difference `u = (p - q) / 2` of two centres `p, q ∈ ℝⁿ`. -/
noncomputable def halfDiffVec (p q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • (p - q)

/-- Definitional unfolding of `halfDiffVec`. -/
theorem halfDiffVec_def (p q : EuclideanSpace ℝ (Fin n)) :
    halfDiffVec p q = (1 / 2 : ℝ) • (p - q) :=
  rfl

/-- `p = midpointVec p q + halfDiffVec p q`. -/
theorem midpointVec_add_halfDiffVec (p q : EuclideanSpace ℝ (Fin n)) :
    midpointVec p q + halfDiffVec p q = p := by
  rw [midpointVec_def, halfDiffVec_def, ← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul]
  norm_num

/-- `q = midpointVec p q - halfDiffVec p q`. -/
theorem midpointVec_sub_halfDiffVec (p q : EuclideanSpace ℝ (Fin n)) :
    midpointVec p q - halfDiffVec p q = q := by
  rw [midpointVec_def, halfDiffVec_def, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]
  norm_num

/-- `halfDiffVec p q ≠ 0` whenever `p ≠ q`. -/
theorem halfDiffVec_ne_zero {p q : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q) :
    halfDiffVec p q ≠ 0 := by
  rw [halfDiffVec_def, smul_ne_zero_iff]
  exact ⟨by norm_num, sub_ne_zero.mpr hpq⟩

/-- Normal form of `twoCentreProd`: with `c = (p + q)/2`, `u = (p - q)/2`, and `y = x - c`,
`F_{p,q}(x) = (‖y‖² + ‖u‖²)² - 4 ⟪y, u⟫²`. -/
theorem twoCentreProd_normal_form (p q x : EuclideanSpace ℝ (Fin n)) :
    twoCentreProd p q x =
      (‖x - midpointVec p q‖ ^ 2 + ‖halfDiffVec p q‖ ^ 2) ^ 2 -
        4 * ⟪x - midpointVec p q, halfDiffVec p q⟫_ℝ ^ 2 := by
  let c := midpointVec p q
  let u := halfDiffVec p q
  let y := x - c
  have h1 : x - p = y - u := by
    rw [← midpointVec_add_halfDiffVec p q]; dsimp [c, u, y]; abel
  have h2 : x - q = y + u := by
    rw [← midpointVec_sub_halfDiffVec p q]; dsimp [c, u, y]; abel
  rw [twoCentreProd_def, h1, h2, norm_sub_sq_real, norm_add_sq_real]
  dsimp [c, u, y]
  ring

/-- The two-centre Hessian discriminant `D(y) = 3 ‖y‖⁴ + 4 ⟪y, u⟫² - 2 ‖u‖² ‖y‖² - ‖u‖⁴`. -/
noncomputable def twoCentreDisc (u y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  3 * ‖y‖ ^ 4 + 4 * ⟪y, u⟫_ℝ ^ 2 - 2 * ‖u‖ ^ 2 * ‖y‖ ^ 2 - ‖u‖ ^ 4

/-- Definitional unfolding of `twoCentreDisc`. -/
theorem twoCentreDisc_def (u y : EuclideanSpace ℝ (Fin n)) :
    twoCentreDisc u y =
      3 * ‖y‖ ^ 4 + 4 * ⟪y, u⟫_ℝ ^ 2 - 2 * ‖u‖ ^ 2 * ‖y‖ ^ 2 - ‖u‖ ^ 4 :=
  rfl

/-- `twoCentreDisc u` is continuous. -/
theorem continuous_twoCentreDisc (u : EuclideanSpace ℝ (Fin n)) :
    Continuous (twoCentreDisc u) := by
  rw [show twoCentreDisc u = fun y ↦
      3 * ‖y‖ ^ 4 + 4 * ⟪y, u⟫_ℝ ^ 2 - 2 * ‖u‖ ^ 2 * ‖y‖ ^ 2 - ‖u‖ ^ 4 from
    funext (twoCentreDisc_def u)]
  fun_prop

end FiniteAndTwoCentreProducts

section TruncationDefinitions

variable {E : Type*} {n : ℕ}

/-- Upper truncation `T_τ(f)(x) = max τ (f x)` of `f` at level `τ : ℝ`. -/
def truncFn (τ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  max τ (f x)

/-- Definitional unfolding of `truncFn`. -/
theorem truncFn_def (τ : ℝ) (f : E → ℝ) (x : E) :
    truncFn τ f x = max τ (f x) :=
  rfl

@[simp]
theorem truncFn_apply (τ : ℝ) (f : E → ℝ) (x : E) :
    truncFn τ f x = max τ (f x) :=
  rfl

/-- Extended-real global infimum `inf_{x} f(x)`. -/
noncomputable def infVal (f : E → ℝ) : EReal :=
  sInf (Set.range fun x ↦ (f x : EReal))

/-- Definitional unfolding of `infVal`. -/
theorem infVal_def (f : E → ℝ) :
    infVal f = sInf (Set.range fun x ↦ (f x : EReal)) :=
  rfl

/-- Every value `(f x : EReal)` is bounded below by `infVal f`. -/
theorem infVal_le_coe (f : E → ℝ) (x : E) : infVal f ≤ (f x : EReal) :=
  sInf_le ⟨x, rfl⟩

/-- `T_τ(f)` is globally quasiconvex if and only if every sublevel `{x | f x ≤ r}` with `τ ≤ r`
is convex. -/
theorem quasiconvexOn_truncFn_iff_convex_le [AddCommMonoid E] [Module ℝ E]
    (τ : ℝ) (f : E → ℝ) :
    QuasiconvexOn ℝ Set.univ (truncFn τ f) ↔ ∀ r : ℝ, τ ≤ r → Convex ℝ {x | f x ≤ r} := by
  rw [QuasiconvexOn]
  constructor
  · intro h r hr
    have hsub : {x | f x ≤ r} = {x ∈ Set.univ | truncFn τ f x ≤ r} := by
      ext x; simp [truncFn_apply, max_le_iff, hr]
    rw [hsub]
    exact h r
  · intro h r
    by_cases hr : τ ≤ r
    · have hsub : {x ∈ Set.univ | truncFn τ f x ≤ r} = {x | f x ≤ r} := by
        ext x; simp [truncFn_apply, max_le_iff, hr]
      rw [hsub]
      exact h r hr
    · have hsub : {x ∈ Set.univ | truncFn τ f x ≤ r} = ∅ := by
        ext x; simp [truncFn_apply, max_le_iff, hr]
      rw [hsub]
      exact convex_empty

/-- Smallest quasiconvexity truncation level `sql(f)` over `τ ≥ inf f`. -/
noncomputable def smallestQuasiconvexLevel (f : EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  sInf {τ : EReal | ∃ t : ℝ, τ = (t : EReal) ∧ infVal f ≤ τ ∧
    QuasiconvexOn ℝ Set.univ (truncFn t f)}

/-- Definitional unfolding of `smallestQuasiconvexLevel`. -/
theorem smallestQuasiconvexLevel_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    smallestQuasiconvexLevel f = sInf {τ : EReal | ∃ t : ℝ, τ = (t : EReal) ∧ infVal f ≤ τ ∧
      QuasiconvexOn ℝ Set.univ (truncFn t f)} :=
  rfl

/-- Smallest convexity truncation level `scl(f)` over `τ ≥ inf f`. -/
noncomputable def smallestConvexLevel (f : EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  sInf {τ : EReal | ∃ t : ℝ, τ = (t : EReal) ∧ infVal f ≤ τ ∧
    ConvexOn ℝ Set.univ (truncFn t f)}

/-- Definitional unfolding of `smallestConvexLevel`. -/
theorem smallestConvexLevel_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    smallestConvexLevel f = sInf {τ : EReal | ∃ t : ℝ, τ = (t : EReal) ∧ infVal f ≤ τ ∧
      ConvexOn ℝ Set.univ (truncFn t f)} :=
  rfl

/-- Always `sql(f) ≤ scl(f)`. -/
theorem smallestQuasiconvexLevel_le_smallestConvexLevel (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    smallestQuasiconvexLevel f ≤ smallestConvexLevel f := by
  rw [smallestQuasiconvexLevel_def, smallestConvexLevel_def]
  exact sInf_le_sInf fun τ ⟨t, ht, hinf, hconv⟩ ↦ ⟨t, ht, hinf, hconv.quasiconvexOn⟩

/-- Upper bound criterion for `smallestQuasiconvexLevel`: if `T_t(f)` is quasiconvex for every
`t > m` with `infVal f ≤ (t : EReal)`, then `sql(f) ≤ (m : EReal)`. -/
theorem smallestQuasiconvexLevel_le_of_forall_gt {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (h : ∀ t : ℝ, m < t → infVal f ≤ (t : EReal) ∧ QuasiconvexOn ℝ Set.univ (truncFn t f)) :
    smallestQuasiconvexLevel f ≤ (m : EReal) := by
  by_contra hgt
  push Not at hgt
  obtain ⟨t, ht₁, ht₂⟩ := EReal.exists_between_coe_real hgt
  have hmt : m < t := EReal.coe_lt_coe_iff.mp ht₁
  obtain ⟨hinf, hq⟩ := h t hmt
  have hle : smallestQuasiconvexLevel f ≤ (t : EReal) := by
    rw [smallestQuasiconvexLevel_def]
    exact sInf_le ⟨t, rfl, hinf, hq⟩
  exact not_lt_of_ge hle ht₂

/-- Upper bound criterion for `smallestConvexLevel`: if `T_t(f)` is convex for every
`t > m` with `infVal f ≤ (t : EReal)`, then `scl(f) ≤ (m : EReal)`. -/
theorem smallestConvexLevel_le_of_forall_gt {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (h : ∀ t : ℝ, m < t → infVal f ≤ (t : EReal) ∧ ConvexOn ℝ Set.univ (truncFn t f)) :
    smallestConvexLevel f ≤ (m : EReal) := by
  by_contra hgt
  push Not at hgt
  obtain ⟨t, ht₁, ht₂⟩ := EReal.exists_between_coe_real hgt
  have hmt : m < t := EReal.coe_lt_coe_iff.mp ht₁
  obtain ⟨hinf, hconv⟩ := h t hmt
  have hle : smallestConvexLevel f ≤ (t : EReal) := by
    rw [smallestConvexLevel_def]
    exact sInf_le ⟨t, rfl, hinf, hconv⟩
  exact not_lt_of_ge hle ht₂

end TruncationDefinitions

end Papers.arxiv_2606_00316

end
