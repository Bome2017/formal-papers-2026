module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14847.Defs

import PaperLib.Geometry.Convex.SmoothBody
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# John Ellipsoid Theorem and Gordon–Litvak–Meyer–Pajor Decomposition

Complete formalization under standard Lean axioms of the two introductory John-type theorems in
*John-type decompositions for affinely-optimal positions of convex bodies*
(`arXiv:2602.14847v1`): the classical John ellipsoid characterization (including weight sum,
cardinality bound `N ≤ n(n + 3) / 2`, and the origin-symmetric simplification) and the general
two-body volume-maximality decomposition of Gordon, Litvak, Meyer, and Pajor (`N ≤ n(n + 1)`).

## Main declarations

- **John ellipsoid characterization**: `thm_john_iff_isJohnEllipsoid`, `thm_john_sum_weights`,
  `thm_john_exists_card_le`, `thm_john`, `thm_john_originSymmetric`.
- **General volume-maximality decomposition**: `max_volume_affineMap_iff_affineEquiv`,
  `thm_glmp_sum_inner`, `thm_glmp`.

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`.
- `\label{thm:john}` (L117–129): `thm_john`, `thm_john_iff_isJohnEllipsoid`,
  `thm_john_sum_weights`, `thm_john_exists_card_le`.
- Origin-symmetric remark (L131–133): `thm_john_originSymmetric`.
- `\label{thm:glmp}` (L240–252): `max_volume_affineMap_iff_affineEquiv`, `thm_glmp_sum_inner`,
  `thm_glmp`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

/-! ### Carathéodory Hyperplane Bound and Upper-Triangular Counting -/

/-- If `p₀ ∈ convexHull ℝ S` in a finite-dimensional real vector space `V` and a nonzero linear
functional `φ : V →ₗ[ℝ] ℝ` is constant on `S`, Carathéodory's theorem on the hyperplane
`φ = c` expresses `p₀` as a positive convex combination of `1 ≤ N ≤ finrank ℝ V` points of `S`. -/
private theorem exists_pos_convex_combination_card_le_finrank
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} {p₀ : V} (hp₀ : p₀ ∈ convexHull ℝ S)
    (φ : V →ₗ[ℝ] ℝ) (c : ℝ) (hφS : ∀ q ∈ S, φ q = c) (v₀ : V) (hv₀ : φ v₀ ≠ 0) :
    ∃ (N : ℕ) (z : Fin N → V) (w : Fin N → ℝ),
      0 < N ∧ N ≤ Module.finrank ℝ V ∧ (∀ i, z i ∈ S) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • z i = p₀ := by
  classical
  obtain ⟨ι, _, z, w, hzs, haff, hw₀, hw₁, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hp₀
  have hne : Nonempty ι := by
    by_contra! h; simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one] at hw₁
  have hspan_le : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨q₁, ⟨i₁, rfl⟩, q₂, ⟨i₂, rfl⟩, rfl⟩; dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      hφS (z i₁) (hzs (mem_range_self i₁)), hφS (z i₂) (hzs (mem_range_self i₂)), sub_self]
  have hrange_top : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun r _ ↦
    ⟨(r / φ v₀) • v₀, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = Module.finrank ℝ V := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rwa [hrange_top, finrank_top, Module.finrank_self, add_comm] at h
  have hcard_le : Fintype.card ι ≤ Module.finrank ℝ V := by
    rw [← haff.finrank_vectorSpan_add_one, ← hker_dim]
    exact Nat.add_le_add_right (Submodule.finrank_mono hspan_le) 1
  let σ := Fintype.equivFin ι
  refine ⟨Fintype.card ι, z ∘ σ.symm, w ∘ σ.symm, Fintype.card_pos, hcard_le,
    fun j ↦ hzs (mem_range_self (σ.symm j)), fun j ↦ hw₀ (σ.symm j),
    by simpa [Function.comp_def] using (σ.symm.sum_comp w).trans hw₁,
    by simpa [Function.comp_def] using (σ.symm.sum_comp fun i ↦ w i • z i).trans hwz⟩

/-- Adding `n` to the cardinality of `{p : Fin n × Fin n // p.1 ≤ p.2}` gives `n * (n + 3) / 2`. -/
private theorem card_upperTriangular_add_eq (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} + n = n * (n + 3) / 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ ¬ p.1 ≤ p.2
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hcard : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = U.card :=
    Fintype.card_of_subtype U fun _ ↦ Finset.mem_filter_univ _
  have hUL : U.card + L.card = n * n := by
    simpa [U, L, Fintype.card_prod, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
  have hUD : U = D ∪ S := by ext p; simp [U, D, S, le_iff_eq_or_lt]
  have hdisj : Disjoint D S := Finset.disjoint_left.mpr fun p hpD hpS ↦ by
    simp only [D, S, Finset.mem_filter, Finset.mem_univ, true_and] at hpD hpS; exact hpS.ne hpD
  have hD : D.card = n := by
    have hEq : D = Finset.univ.image fun i : Fin n ↦ (i, i) := by ext ⟨i, j⟩; simp [D, eq_comm]
    rw [hEq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
      Finset.card_univ, Fintype.card_fin]
  have hSL : S.card = L.card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by
      simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢; exact hp)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) fun p hp ↦
      ⟨p.swap, by
        simp only [S, L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
        exact hp, Prod.swap_swap p⟩
  have hU_split : U.card = D.card + S.card := by rw [hUD, Finset.card_union_of_disjoint hdisj]
  have htwo : 2 * (U.card + n) = n * (n + 3) := calc
    2 * (U.card + n) = (U.card + L.card) + D.card + 2 * n := by omega
    _ = n * n + n + 2 * n := by rw [hUL, hD]
    _ = n * (n + 3) := by ring
  rw [hcard]; omega

/-! ### Trace Identities -/

section TraceIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Taking traces in `∑ i, (lam i * ⟪x, a i⟫) • y i = x` gives
`∑ i, lam i * ⟪y i, a i⟫ = finrank ℝ E`. -/
theorem thm_glmp_sum_inner {N : ℕ} {y a : Fin N → E} {lam : Fin N → ℝ}
    (hdecomp : ∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = x) :
    ∑ i, lam i * ⟪y i, a i⟫_ℝ = Module.finrank ℝ E := by
  let B := stdOrthonormalBasis ℝ E
  have hEq : ∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = ∑ k, ((1 : ℝ) * ⟪x, B k⟫_ℝ) • B k :=
    fun x ↦ (hdecomp x).trans (by simpa [one_mul, real_inner_comm] using (B.sum_repr' x).symm)
  have hB (k : Fin (Module.finrank ℝ E)) : ⟪B k, B k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, B.norm_eq_one k, one_pow]
  simpa [hB] using sum_mul_inner_eq_of_sum_rankOne_eq hEq

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem norm_eq_one_of_mem_frontier_closedBall {u : E}
    (hu : u ∈ frontier (closedBall (0 : E) 1)) : ‖u‖ = 1 := by
  have hcl := hu.1
  rw [closure_closedBall, mem_closedBall_zero_iff] at hcl
  refine le_antisymm hcl ?_
  by_contra! hlt
  exact hu.2 (interior_maximal ball_subset_closedBall isOpen_ball (by simpa using hlt))

/-- Taking traces in any John decomposition `∑ i, (lam i * ⟪x, u i⟫) • u i = x` with unit-sphere
contact vectors `u i ∈ frontier (closedBall 0 1)` yields `∑ i, lam i = finrank ℝ E`. -/
theorem thm_john_sum_weights {N : ℕ} {u : Fin N → E} {lam : Fin N → ℝ}
    (hu : ∀ i, u i ∈ frontier (closedBall (0 : E) 1))
    (hdecomp : ∀ x : E, ∑ i, (lam i * ⟪x, u i⟫_ℝ) • u i = x) :
    ∑ i, lam i = Module.finrank ℝ E := by
  have hnorm (i : Fin N) : ⟪u i, u i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_frontier_closedBall (hu i), one_pow]
  have htr := thm_glmp_sum_inner hdecomp
  simp_rw [hnorm, mul_one] at htr
  exact htr

end TraceIdentities

/-! ### John Ellipsoid Theorem -/

section JohnTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under `closedBall (0 : E) 1 ⊆ K` for a convex body `K`, the unit Euclidean ball is the unique
ellipsoid of maximal volume contained in `K` if and only if it is the John ellipsoid of `K`. -/
theorem thm_john_iff_isJohnEllipsoid [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex.IsConvexBody K) (hB : closedBall (0 : E) 1 ⊆ K) :
    ((∀ S : Set E, Convex.IsEllipsoid S → S ⊆ K →
        volume.real S ≤ volume.real (closedBall (0 : E) 1)) ∧
      (∀ S : Set E, Convex.IsEllipsoid S → S ⊆ K →
        volume.real (closedBall (0 : E) 1) ≤ volume.real S →
          S = closedBall (0 : E) 1)) ↔
    Convex.IsJohnEllipsoid K (closedBall (0 : E) 1) := by
  rw [Convex.isJohnEllipsoid_iff_maximal_volume volume K (closedBall (0 : E) 1)]
  refine ⟨fun ⟨hmax, _⟩ ↦ ⟨Convex.isEllipsoid_closedBall_one, hB, hmax⟩, ?_⟩
  rintro ⟨hEllB, _, hmax⟩
  refine ⟨hmax, fun S hS hSK hge ↦ ?_⟩
  have hJohnS := (Convex.isJohnEllipsoid_iff_maximal_volume volume K S).mpr
    ⟨hS, hSK, fun S' hS' hS'K ↦ (hmax S' hS' hS'K).trans hge⟩
  have hJohnB := (Convex.isJohnEllipsoid_iff_maximal_volume volume K (closedBall (0 : E) 1)).mpr
    ⟨hEllB, hB, hmax⟩
  exact hJohnS.eq_of_isJohnEllipsoid hK.convex hJohnB

private theorem mem_frontier_inter_iff_mem_johnContactSet
    {K : Set E} (hK : Convex.IsConvexBody K) (hB : closedBall (0 : E) 1 ⊆ K) (u : E) :
    u ∈ frontier K ∩ frontier (closedBall (0 : E) 1) ↔ u ∈ Convex.johnContactSet K := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [Convex.mem_johnContactSet_iff]
  constructor
  · rintro ⟨huK, huB⟩
    have hunorm : ‖u‖ = 1 := norm_eq_one_of_mem_frontier_closedBall huB
    obtain ⟨a, ha⟩ := hK.toConvexBody.exists_isOuterNormal hK.nonempty_interior huK
    rw [ConvexBody.isOuterNormal_iff] at ha
    have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at ha; exact zero_ne_one ha.2.1
    have hcp : IsContactPair K (closedBall (0 : E) 1) u a := by
      rw [isContactPair_iff, union_eq_left.mpr hB]; exact ⟨⟨huK, huB⟩, ha_ne, ha.2.2⟩
    obtain ⟨_, _, hle, _⟩ := (isContactPair_closedBall_zero_iff one_pos (Or.inl hB)).mp hcp
    exact ⟨hunorm, fun x hx ↦ by rw [real_inner_comm]; simpa [hunorm] using hle x hx⟩
  · rintro ⟨hunorm, hle⟩
    have huB : u ∈ frontier (closedBall (0 : E) 1) := by
      rwa [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm]
    have hu_not_int : u ∉ interior K := fun hint ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hint
      have hx_mem : (1 + δ / 2) • u ∈ K := interior_subset <| hball (by
        rw [mem_ball, dist_eq_norm, show (1 + δ / 2) • u - u = (δ / 2) • u by module,
          norm_smul, Real.norm_of_nonneg (by positivity), hunorm, mul_one]
        exact half_lt_self hδ)
      have h1 := hle ((1 + δ / 2) • u) hx_mem
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hunorm, one_pow, mul_one] at h1
      linarith
    exact ⟨⟨subset_closure (hB (by simp [hunorm])), hu_not_int⟩, huB⟩

/-- **John decomposition with sharp cardinality bound.** When `closedBall (0 : E) 1` is the John
ellipsoid of a convex body `K`, there exist `1 ≤ N ≤ n(n + 3) / 2` contact points
`u i ∈ frontier K ∩ frontier (closedBall 0 1)` and positive weights `lam i > 0` forming a
balanced John decomposition with `∑ i, lam i = finrank ℝ E`. -/
theorem thm_john_exists_card_le [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    (hJohn : Convex.IsJohnEllipsoid K (closedBall (0 : E) 1)) :
    ∃ (N : ℕ) (u : Fin N → E) (lam : Fin N → ℝ),
      0 < N ∧ N ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 3) / 2 ∧
      (∀ i, u i ∈ frontier K ∩ frontier (closedBall (0 : E) 1)) ∧ (∀ i, 0 < lam i) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, u i⟫_ℝ) • u i = x) ∧
      ∑ i, lam i • u i = 0 ∧ ∑ i, lam i = Module.finrank ℝ E := by
  classical
  have hAff : Convex.IsAffineJohnPosition K :=
    (Convex.isJohnEllipsoid_closedBall_one_iff K).mp hJohn
  have hB : closedBall (0 : E) 1 ⊆ K := hAff.closedBall_subset
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let B := stdOrthonormalBasis ℝ E
  let M : E → ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) × E :=
    fun w ↦ (fun p ↦ ⟪B p.1.1, w⟫_ℝ * ⟪w, B p.1.2⟫_ℝ, w)
  let I₀ : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ := fun p ↦ ⟪B p.1.1, B p.1.2⟫_ℝ
  obtain ⟨m, u₀, c₀, hu₀, hc₀_pos, hc₀_sum, hc₀_id, hc₀_zero⟩ :=
    hAff.exists_sum_rankOne_eq_id_and_sum_eq_zero hK.convex hK.isCompact
  have hp₀_mem : ((n : ℝ)⁻¹ • I₀, (0 : E)) ∈ convexHull ℝ (M '' Convex.johnContactSet K) := by
    let w₀ : Fin m → ℝ := fun i ↦ (n : ℝ)⁻¹ * c₀ i
    have hw₀_sum : ∑ i ∈ (Finset.univ : Finset (Fin m)), w₀ i = 1 := by
      rw [← Finset.mul_sum, hc₀_sum, inv_mul_cancel₀ hn_ne]
    have hcm := (convex_convexHull ℝ (M '' Convex.johnContactSet K)).sum_mem
      (fun i _ ↦ mul_nonneg (by positivity) (hc₀_pos i).le) hw₀_sum
      fun i _ ↦ subset_convexHull ℝ _ ⟨u₀ i, hu₀ i, rfl⟩
    have hsum_eq : ∑ i, w₀ i • M (u₀ i) = ((n : ℝ)⁻¹ • I₀, (0 : E)) := by
      refine Prod.ext (funext fun ⟨⟨j, k⟩, _⟩ ↦ ?_) ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          M, I₀, w₀]
        have hid_jk : ⟪(∑ i, c₀ i • rankOne ℝ (u₀ i) (u₀ i)) (B k), B j⟫_ℝ = ⟪B k, B j⟫_ℝ := by
          rw [hc₀_id, ContinuousLinearMap.id_apply]
        simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, sum_inner,
          real_inner_smul_left] at hid_jk
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, real_inner_comm (B k) (B j), ← hid_jk]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (u₀ i) (B j)]; ring
      · simp only [Prod.snd_sum, Prod.smul_snd, M, w₀]
        have hsmul : ∑ i, ((n : ℝ)⁻¹ * c₀ i) • u₀ i = (n : ℝ)⁻¹ • ∑ i, c₀ i • u₀ i := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
        rw [hsmul, hc₀_zero, smul_zero]
    rwa [hsum_eq] at hcm
  let φ : (({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) × E) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∑ k : Fin n, q.1 ⟨(k, k), le_rfl⟩
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hφS : ∀ q ∈ M '' Convex.johnContactSet K, φ q = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hcomm : ∑ k : Fin n, ⟪B k, w⟫_ℝ * ⟪w, B k⟫_ℝ = ∑ k : Fin n, ⟪w, B k⟫_ℝ * ⟪B k, w⟫_ℝ :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    change ∑ k : Fin n, ⟪B k, w⟫_ℝ * ⟪w, B k⟫_ℝ = 1
    rw [hcomm, B.sum_inner_mul_inner, real_inner_self_eq_norm_sq,
      (Convex.mem_johnContactSet_iff.mp hw).1, one_pow]
  have hφp₀ : φ ((n : ℝ)⁻¹ • I₀, (0 : E)) ≠ 0 := by
    have hB (k : Fin n) : ⟪B k, B k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, B.norm_eq_one k, one_pow]
    have h1 : φ ((n : ℝ)⁻¹ • I₀, (0 : E)) = 1 := by
      change ∑ k : Fin n, (n : ℝ)⁻¹ * ⟪B k, B k⟫_ℝ = 1; simp_rw [hB, mul_one]; simp [hn_ne]
    exact h1 ▸ one_ne_zero
  obtain ⟨N, z, w, hN_pos, hN_le, hzs, hw_pos, _, hwz⟩ :=
    exists_pos_convex_combination_card_le_finrank hp₀_mem φ 1 hφS _ hφp₀
  have hdimV : Module.finrank ℝ (({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) × E) =
      n * (n + 3) / 2 := by
    rw [Module.finrank_prod, Module.finrank_pi, show Module.finrank ℝ E = n from rfl,
      card_upperTriangular_add_eq n]
  choose u hu hMu using fun i ↦ hzs i
  let lam : Fin N → ℝ := fun i ↦ (n : ℝ) * w i
  have hdecomp : ∀ x : E, ∑ i, (lam i * ⟪x, u i⟫_ℝ) • u i = x := by
    suffices hL : ∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ E from fun x ↦ by
      simpa [_root_.sum_apply, _root_.smul_apply, rankOne_apply, smul_smul, real_inner_comm]
        using DFunLike.congr_fun hL x
    apply ContinuousLinearMap.coe_injective
    refine B.toBasis.ext fun k ↦ ext_inner_left_basis B.toBasis fun j ↦ ?_
    have hentry (a b : Fin n) (hab : a ≤ b) :
        ∑ i, w i * (⟪B a, u i⟫_ℝ * ⟪u i, B b⟫_ℝ) = (n : ℝ)⁻¹ * ⟪B a, B b⟫_ℝ := by
      simpa [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← hMu, M, I₀] using congrFun (congrArg Prod.fst hwz) ⟨(a, b), hab⟩
    have hentry_all : ∑ i, w i * (⟪B j, u i⟫_ℝ * ⟪u i, B k⟫_ℝ) = (n : ℝ)⁻¹ * ⟪B j, B k⟫_ℝ := by
      rcases le_total j k with hjk | hkj
      · exact hentry j k hjk
      · have hswap : ∑ i, w i * (⟪B j, u i⟫_ℝ * ⟪u i, B k⟫_ℝ) =
            ∑ i, w i * (⟪B k, u i⟫_ℝ * ⟪u i, B j⟫_ℝ) := Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_comm (B j) (u i), real_inner_comm (u i) (B k)]; ring
        rw [hswap, hentry k j hkj, real_inner_comm (B k) (B j)]
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.sum_apply,
      _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply, inner_sum,
      inner_smul_right, lam]
    have hpull : ∑ i, (n : ℝ) * w i * (⟪u i, B k⟫_ℝ * ⟪B j, u i⟫_ℝ) =
        (n : ℝ) * ∑ i, w i * (⟪B j, u i⟫_ℝ * ⟪u i, B k⟫_ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull, hentry_all, mul_inv_cancel_left₀ hn_ne]
  have hsum_zero : ∑ i, lam i • u i = 0 := by
    have hsnd := congrArg Prod.snd hwz
    simp only [Prod.snd_sum, Prod.smul_snd, ← hMu, M] at hsnd
    have hsmul : ∑ i, ((n : ℝ) * w i) • u i = (n : ℝ) • ∑ i, w i • u i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
    rw [show lam = fun i ↦ (n : ℝ) * w i from rfl, hsmul, hsnd, smul_zero]
  have hu_fr : ∀ i, u i ∈ frontier K ∩ frontier (closedBall (0 : E) 1) :=
    fun i ↦ (mem_frontier_inter_iff_mem_johnContactSet hK hB (u i)).mpr (hu i)
  exact ⟨N, u, lam, hN_pos, hdimV ▸ hN_le, hu_fr,
    fun i ↦ mul_pos (Nat.cast_pos.mpr hn_pos) (hw_pos i), hdecomp, hsum_zero,
    thm_john_sum_weights (fun i ↦ (hu_fr i).2) hdecomp⟩

private theorem isAffineJohnPosition_of_john_decomp [Nontrivial E]
    {K : Set E} (hK : Convex.IsConvexBody K) (hB : closedBall (0 : E) 1 ⊆ K)
    {N : ℕ} {u : Fin N → E} {lam : Fin N → ℝ}
    (hu : ∀ i, u i ∈ frontier K ∩ frontier (closedBall (0 : E) 1)) (hlam : ∀ i, 0 < lam i)
    (hdecomp : ∀ x : E, ∑ i, (lam i * ⟪x, u i⟫_ℝ) • u i = x) (hsum0 : ∑ i, lam i • u i = 0) :
    Convex.IsAffineJohnPosition K := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [Convex.isAffineJohnPosition_def]
  refine ⟨hB, fun S v hmaps ↦ ?_⟩
  have hu_contact (i : Fin N) : ‖u i‖ = 1 ∧ ∀ x ∈ K, ⟪x, u i⟫_ℝ ≤ 1 :=
    Convex.mem_johnContactSet_iff.mp
      ((mem_frontier_inter_iff_mem_johnContactSet hK hB (u i)).mp (hu i))
  have hsum_lam : ∑ i, lam i = Module.finrank ℝ E :=
    thm_john_sum_weights (fun i ↦ (hu i).2) hdecomp
  have hbound_i (i : Fin N) : ‖S.adjoint (u i)‖ + ⟪v, u i⟫_ℝ ≤ 1 := by
    set y := S.adjoint (u i)
    by_cases hy : y = 0
    · simpa [hy] using (hu_contact i).2 v (by simpa using hmaps (mem_closedBall_self zero_le_one))
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hw_ball : ‖y‖⁻¹ • y ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hSw := (hu_contact i).2 (S (‖y‖⁻¹ • y) + v) (hmaps hw_ball)
      rw [inner_add_left, ← ContinuousLinearMap.adjoint_inner_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, show ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ by field_simp [hy_pos.ne']] at hSw
      exact hSw
  have hsum_norm_le : ∑ i, lam i * ‖S.adjoint (u i)‖ ≤ Module.finrank ℝ E := by
    have hsum_v : ∑ i, lam i * ⟪v, u i⟫_ℝ = 0 := by
      have h1 : ⟪v, ∑ i, lam i • u i⟫_ℝ = 0 := by rw [hsum0, inner_zero_right]
      simpa [inner_sum, inner_smul_right] using h1
    have hsplit : ∑ i, lam i * ‖S.adjoint (u i)‖ =
        ∑ i, lam i * (‖S.adjoint (u i)‖ + ⟪v, u i⟫_ℝ) - ∑ i, lam i * ⟪v, u i⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hsum_v, sub_zero, ← hsum_lam]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (hbound_i i) (hlam i).le
  set n := Module.finrank ℝ E
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  let T : E →ₗ[ℝ] E := S.toLinearMap
  let Q : E →ₗ[ℝ] E := T.comp T.adjoint
  have hQ_symm : Q.IsSymmetric := fun x y ↦ by
    simp only [Q, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  have hn_eq : Module.finrank ℝ E = n := rfl
  let e := hQ_symm.eigenvectorBasis hn_eq
  let μ := hQ_symm.eigenvalues hn_eq
  have heig (k : Fin n) : Q (e k) = μ k • e k := by
    have h := hQ_symm.apply_eigenvectorBasis hn_eq k; simp [μ, e] at h ⊢
  have hμ_nonneg (k : Fin n) : 0 ≤ μ k := by
    have h1 : ⟪Q (e k), e k⟫_ℝ = μ k := by
      rw [heig k, real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one k,
        one_pow, mul_one]
    have h2 : ⟪Q (e k), e k⟫_ℝ = ‖T.adjoint (e k)‖ ^ 2 := by
      change ⟪T (T.adjoint (e k)), e k⟫_ℝ = ‖T.adjoint (e k)‖ ^ 2
      rw [← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖T.adjoint (e k)‖]
  let σ : Fin n → ℝ := fun k ↦ Real.sqrt (μ k)
  have hσ_nonneg (k : Fin n) : 0 ≤ σ k := Real.sqrt_nonneg _
  have hσ_sq (k : Fin n) : σ k ^ 2 = μ k := Real.sq_sqrt (hμ_nonneg k)
  have hdet_eq : |S.det| = ∏ k, σ k := by
    have hQ_det1 : Q.det = S.det ^ 2 := by
      change (T.comp T.adjoint).det = T.det ^ 2
      rw [LinearMap.det_comp, LinearMap.det_adjoint, RCLike.star_def, conj_trivial, sq]
    have hQ_det2 : Q.det = ∏ k, μ k := by simpa [μ] using hQ_symm.det_eq_prod_eigenvalues hn_eq
    have hprod_sq : |S.det| ^ 2 = (∏ k, σ k) ^ 2 := by
      rw [sq_abs, ← Finset.prod_pow, show (∏ k, σ k ^ 2) = ∏ k, μ k from
        Finset.prod_congr rfl fun k _ ↦ hσ_sq k, ← hQ_det2, hQ_det1]
    exact (sq_eq_sq₀ (abs_nonneg _) (Finset.prod_nonneg fun k _ ↦ hσ_nonneg k)).mp hprod_sq
  have hcs_i (i : Fin N) : ∑ k, σ k * ⟪u i, e k⟫_ℝ ^ 2 ≤ ‖S.adjoint (u i)‖ := by
    have hu_sum : ∑ k, ⟪u i, e k⟫_ℝ ^ 2 = 1 := by
      have hcomm : ∑ k, ⟪u i, e k⟫_ℝ ^ 2 = ∑ k, ⟪u i, e k⟫_ℝ * ⟪e k, u i⟫_ℝ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (e k) (u i), sq]
      rw [hcomm, e.sum_inner_mul_inner, real_inner_self_eq_norm_sq, (hu_contact i).1, one_pow]
    have hQu : ∑ k, μ k * ⟪u i, e k⟫_ℝ ^ 2 = ‖S.adjoint (u i)‖ ^ 2 := by
      have hnorm_sq : ‖S.adjoint (u i)‖ ^ 2 = ⟪u i, Q (u i)⟫_ℝ := by
        change ‖T.adjoint (u i)‖ ^ 2 = ⟪u i, T (T.adjoint (u i))⟫_ℝ
        rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left]
      have hQ_exp : Q (u i) = ∑ k, (μ k * ⟪e k, u i⟫_ℝ) • e k := by
        conv_lhs => rw [← e.sum_repr' (u i)]
        simp only [map_sum, map_smul, heig, smul_smul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
      rw [hnorm_sq, hQ_exp, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [inner_smul_right, real_inner_comm (e k) (u i)]; ring
    have hsq_le : (∑ k, σ k * ⟪u i, e k⟫_ℝ ^ 2) ^ 2 ≤ ‖S.adjoint (u i)‖ ^ 2 := by
      have hrew1 : ∑ k, σ k * ⟪u i, e k⟫_ℝ ^ 2 = ∑ k, (σ k * |⟪u i, e k⟫_ℝ|) * |⟪u i, e k⟫_ℝ| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, ← sq, sq_abs]
      have hrew2 : ∑ k, (σ k * |⟪u i, e k⟫_ℝ|) ^ 2 = ‖S.adjoint (u i)‖ ^ 2 := by
        rw [← hQu]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, hσ_sq k, sq_abs]
      have hrew3 : ∑ k, |⟪u i, e k⟫_ℝ| ^ 2 = 1 := by simpa [sq_abs] using hu_sum
      rw [hrew1]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (by rw [hrew2, hrew3, mul_one])
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)
  have hsum_σ : ∑ k, σ k ≤ n := by
    have hframe (k : Fin n) : ∑ i, lam i * ⟪u i, e k⟫_ℝ ^ 2 = 1 := by
      have h1 : ⟪e k, ∑ i, (lam i * ⟪e k, u i⟫_ℝ) • u i⟫_ℝ = ⟪e k, e k⟫_ℝ := by rw [hdecomp (e k)]
      rw [real_inner_self_eq_norm_sq, e.norm_eq_one k, one_pow, inner_sum] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_right, real_inner_comm (e k) (u i)]; ring
    calc ∑ k, σ k = ∑ k, σ k * ∑ i, lam i * ⟪u i, e k⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hframe k, mul_one]
      _ = ∑ i, lam i * ∑ k, σ k * ⟪u i, e k⟫_ℝ ^ 2 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ i, lam i * ‖S.adjoint (u i)‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcs_i i) (hlam i).le
      _ ≤ n := hsum_norm_le
  have hamgm : ∏ k, σ k ^ (n : ℝ)⁻¹ ≤ 1 := calc
    ∏ k, σ k ^ (n : ℝ)⁻¹ ≤ ∑ k, (n : ℝ)⁻¹ * σ k :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (n : ℝ)⁻¹) σ
        (fun _ _ ↦ by positivity) (by simp [hn_ne]) fun k _ ↦ hσ_nonneg k
    _ = (n : ℝ)⁻¹ * ∑ k, σ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum_σ (by positivity)
    _ = 1 := inv_mul_cancel₀ hn_ne
  have hpow_eq : (∏ k, σ k ^ (n : ℝ)⁻¹) ^ n = ∏ k, σ k := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [← Real.rpow_natCast (σ k ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (hσ_nonneg k),
        inv_mul_cancel₀ hn_ne, Real.rpow_one]
  rw [hdet_eq, ← hpow_eq]
  exact pow_le_one₀ (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hσ_nonneg k) _) hamgm

/-- **John Ellipsoid Theorem.** Let `K` be a convex body containing `closedBall (0 : E) 1`. Then
`closedBall (0 : E) 1` is the unique ellipsoid of maximal volume contained in `K` if and only if
there exist contact points `u i ∈ frontier K ∩ frontier (closedBall 0 1)` and positive weights
`lam i > 0` with `∑ i, (lam i * ⟪x, u i⟫) • u i = x` for all `x` and `∑ i, lam i • u i = 0`. -/
theorem thm_john [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex.IsConvexBody K) (hB : closedBall (0 : E) 1 ⊆ K) :
    ((∀ S : Set E, Convex.IsEllipsoid S → S ⊆ K →
        volume.real S ≤ volume.real (closedBall (0 : E) 1)) ∧
      (∀ S : Set E, Convex.IsEllipsoid S → S ⊆ K →
        volume.real (closedBall (0 : E) 1) ≤ volume.real S →
          S = closedBall (0 : E) 1)) ↔
    ∃ (N : ℕ) (u : Fin N → E) (lam : Fin N → ℝ),
      (∀ i, u i ∈ frontier K ∩ frontier (closedBall (0 : E) 1)) ∧ (∀ i, 0 < lam i) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, u i⟫_ℝ) • u i = x) ∧ ∑ i, lam i • u i = 0 := by
  rw [thm_john_iff_isJohnEllipsoid hK hB]
  refine ⟨fun hJohn ↦ ?_, fun ⟨N, u, lam, hu, hlam, hdecomp, hsum0⟩ ↦
    (Convex.isJohnEllipsoid_closedBall_one_iff K).mpr
      (isAffineJohnPosition_of_john_decomp hK hB hu hlam hdecomp hsum0)⟩
  obtain ⟨N, u, lam, _, _, hu, hlam, hdecomp, hsum0, _⟩ := thm_john_exists_card_le hK hJohn
  exact ⟨N, u, lam, hu, hlam, hdecomp, hsum0⟩

/-- **Origin-symmetric John Ellipsoid Theorem.** When `-K = K`, the centering condition
`∑ i, lam i • u i = 0` in John's characterization is redundant. -/
theorem thm_john_originSymmetric [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex.IsConvexBody K) (hB : closedBall (0 : E) 1 ⊆ K) (hsym : -K = K) :
    ((∀ S : Set E, Convex.IsEllipsoid S → S ⊆ K →
        volume.real S ≤ volume.real (closedBall (0 : E) 1)) ∧
      (∀ S : Set E, Convex.IsEllipsoid S → S ⊆ K →
        volume.real (closedBall (0 : E) 1) ≤ volume.real S →
          S = closedBall (0 : E) 1)) ↔
    ∃ (N : ℕ) (u : Fin N → E) (lam : Fin N → ℝ),
      (∀ i, u i ∈ frontier K ∩ frontier (closedBall (0 : E) 1)) ∧
      (∀ i, 0 < lam i) ∧ (∀ x : E, ∑ i, (lam i * ⟪x, u i⟫_ℝ) • u i = x) := by
  rw [thm_john hK hB]
  refine ⟨fun ⟨N, u, lam, hu, hlam, hdecomp, _⟩ ↦ ⟨N, u, lam, hu, hlam, hdecomp⟩, ?_⟩
  rintro ⟨N, u, lam, hu, hlam, hdecomp⟩
  have hneg_fr {S : Set E} (hS : -S = S) {w : E} (hw : w ∈ frontier S) : -w ∈ frontier S := by
    have himg := (Homeomorph.neg E).image_frontier S
    have hneg_eq : (Homeomorph.neg E) '' S = -S := by ext z; simp
    rw [← hS, ← hneg_eq, ← himg]; exact ⟨w, hw, rfl⟩
  have hsym_ball : -(closedBall (0 : E) 1) = closedBall (0 : E) 1 := by ext x; simp
  let u' : Fin (N + N) → E := Fin.addCases u (-u)
  let lam' : Fin (N + N) → ℝ := Fin.addCases (fun i ↦ lam i / 2) (fun i ↦ lam i / 2)
  refine ⟨N + N, u', lam', ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (motive := fun j ↦ u' j ∈ frontier K ∩ frontier (closedBall (0 : E) 1))
      (fun i ↦ by dsimp only [u']; rw [Fin.addCases_left]; exact hu i) (fun i ↦ ?_) j
    dsimp only [u']; rw [Fin.addCases_right]
    exact ⟨hneg_fr hsym (hu i).1, hneg_fr hsym_ball (hu i).2⟩
  · intro j
    exact Fin.addCases (motive := fun j ↦ 0 < lam' j)
      (fun i ↦ by dsimp only [lam']; rw [Fin.addCases_left]; exact half_pos (hlam i))
      (fun i ↦ by dsimp only [lam']; rw [Fin.addCases_right]; exact half_pos (hlam i)) j
  · intro x
    rw [Fin.sum_univ_add]
    simp only [u', lam', Fin.addCases_left, Fin.addCases_right, Pi.neg_apply,
      inner_neg_right, mul_neg, neg_smul_neg]
    have hhalf : ∑ i, (lam i / 2 * ⟪x, u i⟫_ℝ) • u i = (1 / 2 : ℝ) • x := by
      conv_rhs => rw [← hdecomp x]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring
    rw [hhalf]; module
  · rw [Fin.sum_univ_add]
    simp only [u', lam', Fin.addCases_left, Fin.addCases_right, Pi.neg_apply, smul_neg,
      Finset.sum_neg_distrib, add_neg_cancel]

end JohnTheorem

/-! ### Gordon–Litvak–Meyer–Pajor Volume-Maximality Decomposition -/

section GlmpTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem volumeReal_image_affineMap [MeasurableSpace E] [BorelSpace E]
    (f : E →ᵃ[ℝ] E) (s : Set E) :
    volume.real ((f : E → E) '' s) = |f.linear.det| * volume.real s := by
  have hf_eq (x : E) : f x = f 0 + f.linear x := by
    simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
  have himg : (f : E → E) '' s = f 0 +ᵥ (f.linear '' s) := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨f.linear x, ⟨x, hx, rfl⟩, by rw [← hxy, hf_eq x]⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, hf_eq x]⟩⟩
  rw [himg, measureReal_def, measureReal_def, measure_vadd,
    volume.addHaar_image_linearMap f.linear, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Testing maximal volume of `K` among all affine maps `f : E →ᵃ[ℝ] E` mapping `K` into `L` is
equivalent to testing over invertible affine equivalences `e : E ≃ᵃ[ℝ] E`. -/
theorem max_volume_affineMap_iff_affineEquiv [MeasurableSpace E] [BorelSpace E] {K L : Set E} :
    (∀ f : E →ᵃ[ℝ] E, (f : E → E) '' K ⊆ L →
      volume.real ((f : E → E) '' K) ≤ volume.real K) ↔
    (∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L →
      volume.real ((e : E → E) '' K) ≤ volume.real K) := by
  refine ⟨fun h e he ↦ h e.toAffineMap he, fun h f hf ↦ ?_⟩
  by_cases hdet : f.linear.det = 0
  · rw [volumeReal_image_affineMap, hdet, abs_zero, zero_mul]; exact measureReal_nonneg
  · let Teq : E ≃ₗ[ℝ] E := f.linear.equivOfDetNeZero hdet
    let e : E ≃ᵃ[ℝ] E := Teq.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (f 0))
    have he_eq : (e : E → E) = (f : E → E) := by
      ext x; change f 0 + f.linear x = f x
      simpa [vadd_eq_add, add_comm] using (f.map_vadd 0 x).symm
    rw [← he_eq] at hf ⊢
    exact h e hf

omit [FiniteDimensional ℝ E] in
private theorem isContactPair_of_mem_polar_inner_eq_one {K L : Set E} (hKL : K ⊆ L) {y a : E}
    (hyK : y ∈ K) (haL : a ∈ InnerProductSpace.oneSidedPolar L) (hya : ⟪y, a⟫_ℝ = 1) :
    IsContactPair K L y a := by
  rw [isContactPair_of_subset hKL]
  have ha_ne : a ≠ 0 := fun ha0 ↦ by rw [ha0, inner_zero_right] at hya; exact zero_ne_one hya
  have hnot_intL : y ∉ interior L := fun hint ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hint
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let t : ℝ := δ / (2 * ‖a‖)
    have ht : 0 < t := div_pos hδ (mul_pos two_pos ha_pos)
    have hmemL : y + t • a ∈ L := interior_subset <| hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        show t * ‖a‖ = δ / 2 by dsimp [t]; field_simp [ha_pos.ne']]
      exact half_lt_self hδ)
    have hle1 := InnerProductSpace.mem_oneSidedPolar.mp haL _ hmemL
    rw [inner_add_left, hya, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle1
    linarith [mul_pos ht (sq_pos_of_pos ha_pos)]
  refine ⟨⟨⟨subset_closure hyK, fun h ↦ hnot_intL (interior_mono hKL h)⟩,
    ⟨subset_closure (hKL hyK), hnot_intL⟩⟩, ha_ne, fun x hxL ↦ ?_⟩
  rw [real_inner_comm x a, real_inner_comm y a, hya]
  exact InnerProductSpace.mem_oneSidedPolar.mp haL x hxL

omit [FiniteDimensional ℝ E] in
private theorem isCompact_polarContactSet {K L : Set E} (hK : Convex.IsConvexBody K)
    (hL : Convex.IsConvexBody L) (h0L : (0 : E) ∈ interior L) :
    IsCompact
      {p : E × E | p.1 ∈ K ∧ p.2 ∈ InnerProductSpace.oneSidedPolar L ∧ ⟪p.1, p.2⟫_ℝ = 1} := by
  have hEq : {p : E × E | p.1 ∈ K ∧ p.2 ∈ InnerProductSpace.oneSidedPolar L ∧ ⟪p.1, p.2⟫_ℝ = 1} =
      (K ×ˢ InnerProductSpace.oneSidedPolar L) ∩ {p : E × E | ⟪p.1, p.2⟫_ℝ = 1} := by
    ext p; simp [mem_prod, and_assoc]
  rw [hEq]
  exact (hK.isCompact.prod (hL.toConvexBody.isCompact_oneSidedPolar h0L)).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

private theorem exists_polar_contact_inner_nonneg [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hKL : K ⊆ L) (h0K : (0 : E) ∈ interior K)
    (hmax : ∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L → volume.real ((e : E → E) '' K) ≤ volume.real K)
    (A : E →L[ℝ] E) (hA : 0 ≤ LinearMap.trace ℝ E A) (w : E) :
    ∃ p ∈ {p : E × E | p.1 ∈ K ∧ p.2 ∈ InnerProductSpace.oneSidedPolar L ∧ ⟪p.1, p.2⟫_ℝ = 1},
      0 ≤ ⟪A p.1 + w, p.2⟫_ℝ := by
  have h0L : (0 : E) ∈ interior L := interior_mono hKL h0K
  let Pset := InnerProductSpace.oneSidedPolar L
  have hKP_comp : IsCompact (K ×ˢ Pset) :=
    hK.isCompact.prod (hL.toConvexBody.isCompact_oneSidedPolar h0L)
  let Cset : Set (E × E) := {p : E × E | p.1 ∈ K ∧ p.2 ∈ Pset ∧ ⟪p.1, p.2⟫_ℝ = 1}
  have hC_comp : IsCompact Cset := isCompact_polarContactSet hK hL h0L
  have hpos_trace (Bop : E →L[ℝ] E) (hBtr : 0 < LinearMap.trace ℝ E Bop) :
      ∃ p ∈ Cset, 0 ≤ ⟪Bop p.1 + w, p.2⟫_ℝ := by
    set τ := LinearMap.trace ℝ E Bop
    obtain ⟨P, hP⟩ := ContinuousLinearMap.exists_le_norm_det_id_sub_smul (-Bop)
    let ε₀ : ℝ := min (1 / 2) (τ / (2 * (|P| + 1)))
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hBtr (mul_pos two_pos (by positivity)))
    let ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 1)
    have hstep (k : ℕ) : ∃ p ∈ K ×ˢ Pset, 0 < ⟪Bop p.1 + w, p.2⟫_ℝ ∧
        1 - ε k * ⟪Bop p.1 + w, p.2⟫_ℝ < ⟪p.1, p.2⟫_ℝ ∧ ⟪p.1, p.2⟫_ℝ ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hε_pos : 0 < ε k := div_pos hε₀_pos (by linarith)
      have hε_le_ε₀ : ε k ≤ ε₀ := div_le_self hε₀_pos.le hk1
      have hε_le_one : ε k ≤ 1 := hε_le_ε₀.trans ((min_le_left _ _).trans (by norm_num))
      have hε_bound : ε k * (|P| + 1) ≤ τ / 2 := by
        have h2 := mul_le_mul_of_nonneg_right (hε_le_ε₀.trans (min_le_right _ _))
          (by positivity : 0 ≤ |P| + 1)
        have h3 : (τ / (2 * (|P| + 1))) * (|P| + 1) = τ / 2 := by
          field_simp [(by positivity : (|P| + 1) ≠ 0)]
        linarith
      have hdet_raw : 1 + ε k * τ - P * (ε k) ^ 2 ≤
          |(ContinuousLinearMap.id ℝ E + ε k • Bop).det| := by
        have htr_neg : LinearMap.trace ℝ E (-Bop) = -τ :=
          map_neg (LinearMap.trace ℝ E) (Bop : E →ₗ[ℝ] E)
        simpa [RCLike.re_to_real, htr_neg, sub_neg_eq_add] using hP (ε k) ⟨hε_pos.le, hε_le_one⟩
      have hP_sq : P * (ε k) ^ 2 < ε k * τ := calc
        P * (ε k) ^ 2 ≤ |P| * (ε k) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self P) (sq_nonneg _)
        _ < (|P| + 1) * (ε k) ^ 2 := by gcongr; linarith
        _ = ε k * (ε k * (|P| + 1)) := by ring
        _ ≤ ε k * (τ / 2) := mul_le_mul_of_nonneg_left hε_bound hε_pos.le
        _ < ε k * τ := mul_lt_mul_of_pos_left (half_lt_self hBtr) hε_pos
      have hdet_gt : 1 < |(ContinuousLinearMap.id ℝ E + ε k • Bop).det| := by linarith
      let T : E →ₗ[ℝ] E := (ContinuousLinearMap.id ℝ E + ε k • Bop).toLinearMap
      have hT_det : |T.det| = |(ContinuousLinearMap.id ℝ E + ε k • Bop).det| := rfl
      have hT_ne : T.det ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hT_det; linarith
      let e : E ≃ᵃ[ℝ] E :=
        (T.equivOfDetNeZero hT_ne).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (ε k • w))
      have he_apply (x : E) : e x = x + ε k • (Bop x + w) := by
        change ε k • w + (x + ε k • Bop x) = x + ε k • (Bop x + w); module
      have hvol_gt : volume.real K < volume.real ((e : E → E) '' K) := by
        rw [show (e : E → E) = (e.toAffineMap : E → E) from rfl, volumeReal_image_affineMap]
        change volume.real K < |T.det| * volume.real K
        exact hT_det ▸ lt_mul_of_one_lt_left hK.volumeReal_pos hdet_gt
      obtain ⟨_, ⟨z, hzK, rfl⟩, hnotL⟩ :=
        Set.not_subset.mp (fun hsub ↦ (hmax e hsub).not_gt hvol_gt)
      have hgauge_gt : 1 < gauge L (e z) := by
        by_contra! hle
        have hmem1 := (ConvexBody.gauge_le_iff_mem_smul (K := hL.toConvexBody) h0L one_pos).mp hle
        rw [one_smul] at hmem1; exact hnotL hmem1
      obtain ⟨b, hb_pol, hb_eq⟩ :=
        (hL.toConvexBody.polarBody h0L).exists_mem_inner_eq_innerSupportFun (e z)
      have hbP : b ∈ Pset := by
        change b ∈ (hL.toConvexBody.polarBody h0L : Set E) at hb_pol
        rwa [hL.toConvexBody.coe_polarBody h0L] at hb_pol
      have hinner_ez : 1 < ⟪e z, b⟫_ℝ := by
        rwa [real_inner_comm, hb_eq, ← hL.toConvexBody.gauge_eq_innerSupportFun_polarBody h0L (e z)]
      have hzb_le : ⟪z, b⟫_ℝ ≤ 1 := InnerProductSpace.mem_oneSidedPolar.mp hbP z (hKL hzK)
      have hez_expand : ⟪e z, b⟫_ℝ = ⟪z, b⟫_ℝ + ε k * ⟪Bop z + w, b⟫_ℝ := by
        rw [he_apply z, inner_add_left, real_inner_smul_left]
      exact ⟨(z, b), ⟨hzK, hbP⟩,
        pos_of_mul_pos_right (by linarith : 0 < ε k * ⟪Bop z + w, b⟫_ℝ) hε_pos.le,
        by linarith, hzb_le⟩
    choose seq hseq_mem hseq_pos hseq_gt hseq_le using hstep
    obtain ⟨p, hp_mem, φ, hφ_mono, hφ_tend⟩ := hKP_comp.tendsto_subseq hseq_mem
    have hε_zero : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
    have htend1 : Tendsto (fun k ↦ ⟪Bop (seq (φ k)).1 + w, (seq (φ k)).2⟫_ℝ)
        atTop (𝓝 ⟪Bop p.1 + w, p.2⟫_ℝ) :=
      (((by fun_prop : Continuous fun q : E × E ↦ ⟪Bop q.1 + w, q.2⟫_ℝ).tendsto p)).comp hφ_tend
    have htend2 : Tendsto (fun k ↦ ⟪(seq (φ k)).1, (seq (φ k)).2⟫_ℝ) atTop (𝓝 ⟪p.1, p.2⟫_ℝ) :=
      (((by fun_prop : Continuous fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ).tendsto p)).comp hφ_tend
    have htend_low : Tendsto (fun k ↦ 1 - ε (φ k) * ⟪Bop (seq (φ k)).1 + w, (seq (φ k)).2⟫_ℝ)
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hε_zero.mul htend1)
    have hp_eq1 : ⟪p.1, p.2⟫_ℝ = 1 := tendsto_nhds_unique htend2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le htend_low tendsto_const_nhds
        (fun k ↦ (hseq_gt (φ k)).le) fun k ↦ hseq_le (φ k)
    exact ⟨p, ⟨hp_mem.1, hp_mem.2, hp_eq1⟩,
      ge_of_tendsto htend1 (Filter.Eventually.of_forall fun k ↦ (hseq_pos (φ k)).le)⟩
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have happrox (k : ℕ) : ∃ p ∈ Cset, 0 ≤ ⟪A p.1 + w, p.2⟫_ℝ + ((k : ℝ) + 1)⁻¹ := by
    let B_k : E →L[ℝ] E := A + ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have htr_pos : 0 < LinearMap.trace ℝ E B_k := by
      have htr_eq : LinearMap.trace ℝ E B_k =
          LinearMap.trace ℝ E A + ((k : ℝ) + 1)⁻¹ * Module.finrank ℝ E := by
        change LinearMap.trace ℝ E ((A : E →ₗ[ℝ] E) + ((k : ℝ) + 1)⁻¹ • LinearMap.id) = _
        rw [map_add, map_smul, LinearMap.trace_id, smul_eq_mul]
      linarith [mul_pos (inv_pos.mpr hk_pos) hn_pos]
    obtain ⟨p, hpC, hp_ge⟩ := hpos_trace B_k htr_pos
    have hexp : ⟪B_k p.1 + w, p.2⟫_ℝ = ⟪A p.1 + w, p.2⟫_ℝ + ((k : ℝ) + 1)⁻¹ := by
      simp only [B_k, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
      rw [show A p.1 + ((k : ℝ) + 1)⁻¹ • p.1 + w = (A p.1 + w) + ((k : ℝ) + 1)⁻¹ • p.1 by abel,
        inner_add_left, real_inner_smul_left, hpC.2.2, mul_one]
    exact ⟨p, hpC, by linarith⟩
  choose pseq hpseq_mem hpseq_ge using happrox
  obtain ⟨p, hpC, φ, hφ_mono, hφ_tend⟩ := hC_comp.tendsto_subseq hpseq_mem
  have hinv_zero : Tendsto (fun k ↦ (((φ k : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
  have htend : Tendsto (fun k ↦ ⟪A (pseq (φ k)).1 + w, (pseq (φ k)).2⟫_ℝ + ((φ k : ℝ) + 1)⁻¹)
      atTop (𝓝 ⟪A p.1 + w, p.2⟫_ℝ) := by
    simpa using (((by fun_prop : Continuous fun q : E × E ↦ ⟪A q.1 + w, q.2⟫_ℝ).tendsto p).comp
      hφ_tend).add hinv_zero
  exact ⟨p, hpC, ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ hpseq_ge (φ k))⟩

private theorem thm_glmp_of_zero_mem_interior [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hKL : K ⊆ L) (h0K : (0 : E) ∈ interior K)
    (hmax : ∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L →
      volume.real ((e : E → E) '' K) ≤ volume.real K) :
    ∃ (N : ℕ) (y a : Fin N → E) (lam : Fin N → ℝ),
      0 < N ∧ N ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 1) ∧
      (∀ i, IsContactPair K L (y i) (a i)) ∧ (∀ i, 0 < lam i) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = x) ∧
      ∑ i, lam i • a i = 0 ∧ ∑ i, lam i * ⟪y i, a i⟫_ℝ = Module.finrank ℝ E := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Cset : Set (E × E) :=
    {p : E × E | p.1 ∈ K ∧ p.2 ∈ InnerProductSpace.oneSidedPolar L ∧ ⟪p.1, p.2⟫_ℝ = 1}
  have hC_comp : IsCompact Cset := isCompact_polarContactSet hK hL (interior_mono hKL h0K)
  set n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let B := stdOrthonormalBasis ℝ E
  let M : E × E → (Fin n × Fin n → ℝ) × E :=
    fun p ↦ (fun q ↦ ⟪B q.1, p.2⟫_ℝ * ⟪p.1, B q.2⟫_ℝ, p.2)
  let I₀ : Fin n × Fin n → ℝ := fun q ↦ ⟪B q.1, B q.2⟫_ℝ
  have hp₀_mem : ((n : ℝ)⁻¹ • I₀, (0 : E)) ∈ convexHull ℝ (M '' Cset) := by
    have hQ : IsCompact (convexHull ℝ (M '' Cset)) :=
      (hC_comp.image (by fun_prop : Continuous M)).convexHull
    by_contra hx
    obtain ⟨f, t, hft, hfQ⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hQ.isClosed hx
    let f₁ : (Fin n × Fin n → ℝ) →L[ℝ] ℝ :=
      f.comp (ContinuousLinearMap.inl ℝ (Fin n × Fin n → ℝ) E)
    let f₂ : E →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inr ℝ (Fin n × Fin n → ℝ) E)
    have hf_split (X : Fin n × Fin n → ℝ) (u : E) : f (X, u) = f₁ X + f₂ u := by
      conv_lhs => rw [show (X, u) = (X, 0) + (0, u) by simp]
      rw [map_add]; rfl
    let e : Fin n × Fin n → Fin n × Fin n → ℝ := fun q r ↦ if q = r then 1 else 0
    have hf₁ (X : Fin n × Fin n → ℝ) : f₁ X = ∑ q, X q * f₁ (e q) := by
      simpa [smul_eq_mul] using (f₁ : (Fin n × Fin n → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ X
    let v₀ : E := (InnerProductSpace.toDual ℝ E).symm f₂
    have hf₂ (u : E) : f₂ u = ⟪v₀, u⟫_ℝ := by
      change f₂ u = (InnerProductSpace.toDual ℝ E) v₀ u; simp [v₀]
    let H : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E -
      ∑ q : Fin n × Fin n, f₁ (e q) • rankOne ℝ (B q.1) (B q.2)
    have hHp (p : E × E) (hp : p ∈ Cset) : ⟪H p.1 + (-v₀), p.2⟫_ℝ = t - f (M p) := by
      rw [hf_split, hf₁, hf₂]
      simp only [H, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
        _root_.sum_apply, rankOne_apply, inner_add_left, inner_sub_left,
        real_inner_smul_left, sum_inner, inner_neg_left, hp.2.2, mul_one]
      have hsum_eq : ∑ q : Fin n × Fin n, f₁ (e q) * (⟪B q.2, p.1⟫_ℝ * ⟪B q.1, p.2⟫_ℝ) =
          ∑ q : Fin n × Fin n, (M p).1 q * f₁ (e q) :=
        Finset.sum_congr rfl fun q _ ↦ by dsimp [M]; rw [real_inner_comm p.1 (B q.2)]; ring
      rw [hsum_eq, real_inner_comm p.2 v₀]; ring
    have htr : LinearMap.trace ℝ E H = t * n - f₁ I₀ := by
      have hθ : LinearMap.trace ℝ E H =
          ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)) H := rfl
      rw [hf₁ I₀, hθ]
      simp only [H, map_sub, map_smul, map_sum, LinearMap.comp_apply,
        ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_id, LinearMap.trace_id,
        trace_rankOne, smul_eq_mul]
      have hsum_tr : ∑ q : Fin n × Fin n, f₁ (e q) * ⟪B q.2, B q.1⟫_ℝ =
          ∑ q : Fin n × Fin n, I₀ q * f₁ (e q) :=
        Finset.sum_congr rfl fun q _ ↦ by dsimp [I₀]; rw [real_inner_comm (B q.1) (B q.2)]; ring
      rw [hsum_tr]
    have hfI : f ((n : ℝ)⁻¹ • I₀, (0 : E)) = (n : ℝ)⁻¹ * f₁ I₀ := by
      rw [hf_split, map_smul, smul_eq_mul, map_zero, add_zero]
    rw [hfI, inv_mul_lt_iff₀ (Nat.cast_pos.mpr hn_pos)] at hft
    obtain ⟨p, hpC, hnonneg⟩ :=
      exists_polar_contact_inner_nonneg hK hL hKL h0K hmax H (by linarith) (-v₀)
    linarith [hfQ (M p) (subset_convexHull ℝ _ ⟨p, hpC, rfl⟩), hHp p hpC]
  let φ : ((Fin n × Fin n → ℝ) × E) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∑ k : Fin n, q.1 (k, k)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hφS : ∀ q ∈ M '' Cset, φ q = 1 := by
    rintro _ ⟨p, hp, rfl⟩
    have hcomm : ∑ k : Fin n, ⟪B k, p.2⟫_ℝ * ⟪p.1, B k⟫_ℝ =
        ∑ k : Fin n, ⟪p.1, B k⟫_ℝ * ⟪B k, p.2⟫_ℝ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    change ∑ k : Fin n, ⟪B k, p.2⟫_ℝ * ⟪p.1, B k⟫_ℝ = 1
    rw [hcomm, B.sum_inner_mul_inner, hp.2.2]
  have hφp₀ : φ ((n : ℝ)⁻¹ • I₀, (0 : E)) ≠ 0 := by
    have hB (k : Fin n) : ⟪B k, B k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, B.norm_eq_one k, one_pow]
    have h1 : φ ((n : ℝ)⁻¹ • I₀, (0 : E)) = 1 := by
      change ∑ k : Fin n, (n : ℝ)⁻¹ * ⟪B k, B k⟫_ℝ = 1; simp_rw [hB, mul_one]; simp [hn_ne]
    exact h1 ▸ one_ne_zero
  obtain ⟨N, z, w, hN_pos, hN_le, hzs, hw_pos, _, hwz⟩ :=
    exists_pos_convex_combination_card_le_finrank hp₀_mem φ 1 hφS _ hφp₀
  have hdimV : Module.finrank ℝ ((Fin n × Fin n → ℝ) × E) = n * (n + 1) := by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      show Module.finrank ℝ E = n from rfl]; ring
  choose p hpC hMp using fun i ↦ hzs i
  let y : Fin N → E := fun i ↦ (p i).1
  let a : Fin N → E := fun i ↦ (p i).2
  let lam : Fin N → ℝ := fun i ↦ (n : ℝ) * w i
  have hdecomp : ∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = x := by
    suffices hLmap : ∑ i, lam i • rankOne ℝ (y i) (a i) = ContinuousLinearMap.id ℝ E from fun x ↦ by
      simpa [_root_.sum_apply, _root_.smul_apply, rankOne_apply, smul_smul, real_inner_comm]
        using DFunLike.congr_fun hLmap x
    apply ContinuousLinearMap.coe_injective
    refine B.toBasis.ext fun j ↦ ext_inner_right_basis B.toBasis fun k ↦ ?_
    have hjk := congrFun (congrArg Prod.fst hwz) (j, k)
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← hMp, M, I₀] at hjk
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, _root_.sum_apply,
      _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply, sum_inner,
      real_inner_smul_left, lam, y, a]
    have hpull : ∑ i, (n : ℝ) * w i * (⟪(p i).2, B j⟫_ℝ * ⟪(p i).1, B k⟫_ℝ) =
        (n : ℝ) * ∑ i, w i * (⟪B j, (p i).2⟫_ℝ * ⟪(p i).1, B k⟫_ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (B j) (p i).2]; ring
    rw [hpull, hjk, mul_inv_cancel_left₀ hn_ne]
  have hsum_a : ∑ i, lam i • a i = 0 := by
    have hsnd := congrArg Prod.snd hwz
    simp only [Prod.snd_sum, Prod.smul_snd, ← hMp, M] at hsnd
    have hsmul : ∑ i, ((n : ℝ) * w i) • (p i).2 = (n : ℝ) • ∑ i, w i • (p i).2 := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
    rw [show lam = fun i ↦ (n : ℝ) * w i from rfl, hsmul, hsnd, smul_zero]
  exact ⟨N, y, a, lam, hN_pos, hdimV ▸ hN_le,
    fun i ↦ isContactPair_of_mem_polar_inner_eq_one hKL (hpC i).1 (hpC i).2.1 (hpC i).2.2,
    fun i ↦ mul_pos (Nat.cast_pos.mpr hn_pos) (hw_pos i), hdecomp, hsum_a,
    thm_glmp_sum_inner hdecomp⟩

/-- **Gordon–Litvak–Meyer–Pajor decomposition.** Let `K ⊆ L` be convex bodies in a nontrivial
finite-dimensional real inner product space such that `K` has maximal volume among all its
affine images contained in `L`. Then there exist `1 ≤ N ≤ n(n + 1)` contact pairs `(y i, a i)`
of `K` and `L` and positive weights `lam i > 0` satisfying
`∑ i, (lam i * ⟪x, a i⟫) • y i = x` for all `x`, `∑ i, lam i • a i = 0`, and
`∑ i, lam i * ⟪y i, a i⟫ = finrank ℝ E`. -/
theorem thm_glmp [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L) (hKL : K ⊆ L)
    (hmax : ∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L →
      volume.real ((e : E → E) '' K) ≤ volume.real K) :
    ∃ (N : ℕ) (y a : Fin N → E) (lam : Fin N → ℝ),
      0 < N ∧ N ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 1) ∧
      (∀ i, IsContactPair K L (y i) (a i)) ∧ (∀ i, 0 < lam i) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = x) ∧
      ∑ i, lam i • a i = 0 ∧ ∑ i, lam i * ⟪y i, a i⟫_ℝ = Module.finrank ℝ E := by
  obtain ⟨p₀, _, h0K₀, hK₀⟩ := hK.exists_mem_interior_zero_mem
  let K₀ : Set E := -p₀ +ᵥ K
  let L₀ : Set E := -p₀ +ᵥ L
  have hmax₀ : ∀ e₀ : E ≃ᵃ[ℝ] E, (e₀ : E → E) '' K₀ ⊆ L₀ →
      volume.real ((e₀ : E → E) '' K₀) ≤ volume.real K₀ := fun e₀ he₀ ↦ by
    let τ : E ≃ᵃ[ℝ] E := AffineEquiv.constVAdd ℝ E p₀
    let e : E ≃ᵃ[ℝ] E := τ.symm.trans (e₀.trans τ)
    have himg : (e : E → E) '' K = p₀ +ᵥ ((e₀ : E → E) '' K₀) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨e₀ (-p₀ +ᵥ x), ⟨-p₀ +ᵥ x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    have heL : (e : E → E) '' K ⊆ L :=
      himg ▸ (Set.vadd_set_mono he₀).trans_eq (by simp [L₀, vadd_vadd])
    have hvol_e : volume.real ((e : E → E) '' K) = volume.real ((e₀ : E → E) '' K₀) := by
      rw [himg, measureReal_def, measure_vadd, ← measureReal_def]
    have hvol_K₀ : volume.real K₀ = volume.real K := by
      rw [show K₀ = -p₀ +ᵥ K from rfl, measureReal_def, measure_vadd, ← measureReal_def]
    rw [← hvol_e, hvol_K₀]; exact hmax e heL
  obtain ⟨N, y₀, a, lam, hN_pos, hN_le, hcp₀, hlam, hdecomp₀, hsum_a, _⟩ :=
    thm_glmp_of_zero_mem_interior hK₀ (hL.vadd (-p₀)) (Set.vadd_set_mono hKL) h0K₀ hmax₀
  let y : Fin N → E := fun i ↦ p₀ +ᵥ y₀ i
  have hcp (i : Fin N) : IsContactPair K L (y i) (a i) := by
    have hK_eq : p₀ +ᵥ K₀ = K := by simp [K₀, vadd_vadd]
    have hL_eq : p₀ +ᵥ L₀ = L := by simp [L₀, vadd_vadd]
    rw [← hK_eq, ← hL_eq]; exact (isContactPair_vadd_iff p₀ K₀ L₀ (y₀ i) (a i)).mpr (hcp₀ i)
  have hdecomp (x : E) : ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = x := by
    have hsum_xa : ∑ i, lam i * ⟪x, a i⟫_ℝ = 0 := by
      have h1 : ⟪x, ∑ i, lam i • a i⟫_ℝ = 0 := by rw [hsum_a, inner_zero_right]
      simpa [inner_sum, inner_smul_right] using h1
    have hsplit : ∑ i, (lam i * ⟪x, a i⟫_ℝ) • (p₀ +ᵥ y₀ i) =
        (∑ i, lam i * ⟪x, a i⟫_ℝ) • p₀ + ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y₀ i := by
      simp only [vadd_eq_add, smul_add, Finset.sum_add_distrib, Finset.sum_smul]
    rw [show y = fun i ↦ p₀ +ᵥ y₀ i from rfl, hsplit, hsum_xa, zero_smul, zero_add, hdecomp₀ x]
  exact ⟨N, y, a, lam, hN_pos, hN_le, hcp, hlam, hdecomp, hsum_a, thm_glmp_sum_inner hdecomp⟩

end GlmpTheorem

end Papers.arxiv_2602_14847
