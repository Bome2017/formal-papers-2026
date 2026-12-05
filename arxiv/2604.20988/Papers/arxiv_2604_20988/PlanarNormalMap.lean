module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.PolyhedralProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Maps.Proper.Basic
import Papers.arxiv_2604_20988.PolyhedralAVI
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Auxiliary Polyhedral Geometry and Low-Dimensional Normal-Map Bijectivity

Establishes finite-cover Baire density, piecewise-affine norm lower bounds, strict polar interior
for pointed cones, block-triangular determinant reduction, local critical-cone linearization of the
normal map, and the 1D and planar 4-cone base cases for Robinson's normal-map homeomorphism theorem,
under standard Lean axioms (`ch4.tex`).

## Main declarations

- `Papers.arxiv_2604_20988.exists_piecewise_norm_bound`: uniform coercivity lower bound for a
  continuous piecewise-affine map with nonsingular Fréchet derivatives.
- `Papers.arxiv_2604_20988.exists_strict_polar_of_pointed`: strict interior point of the polar
  cone of a closed convex pointed cone.
- `Papers.arxiv_2604_20988.linearNormalMap_polyhedral_local_criticalCone`: local shift-reduction
  of a polyhedral linear normal map to its critical-cone normal map.
- `Papers.arxiv_2604_20988.linearNormalMap_polyhedralCone_bijective_fin1`: 1D conic bijectivity.
- `Papers.arxiv_2604_20988.linearNormalMap_pointedWedge_bijective_fin2`: planar 4-cone wedge
  bijectivity.
-/

public section

open Filter Set Metric
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2604_20988

private abbrev EU (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev polySet {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) (c : ι → ℝ) : Set E := {u | ∀ i, inner ℝ (a i) u ≤ c i}
private abbrev pCone {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → E) : Set E := polySet a (fun _ ↦ 0)
private abbrev IsCoh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (s : ℝ) : Prop :=
  ∀ (ξ : E) (L : E →L[ℝ] E), HasFDerivAt f L ξ → 0 < s * LinearMap.det L.toLinearMap

private noncomputable abbrev coneProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) : E → E :=
  GameTheory.hilbertProjection (pCone a) ⟨0, fun _ ↦ by simp⟩
    (isClosed_polyhedral a (fun _ ↦ 0)).isComplete (convex_polyhedral a (fun _ ↦ 0))

private noncomputable abbrev coneMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) : E → E :=
  linearNormalMap (pCone a) ⟨0, fun _ ↦ by simp⟩
    (isClosed_polyhedral a (fun _ ↦ 0)).isComplete (convex_polyhedral a (fun _ ↦ 0)) M

private lemma coneMap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) (ξ : E) :
    coneMap a M ξ = M (coneProj a ξ) + ξ - coneProj a ξ := rfl

private lemma coneMap_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (M : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) (ξ : E) :
    coneMap a M (t • ξ) = t • coneMap a M ξ :=
  linearNormalMap_polyhedralCone_smul a _ _ _ M ht ξ

private lemma coneProj_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (ξ : E) : coneProj a ξ ∈ pCone a :=
  GameTheory.hilbertProjection_mem _ _ _ _ ξ

private lemma eq_coneProj_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) {ξ y : E} :
    y = coneProj a ξ ↔ y ∈ pCone a ∧ ∀ z ∈ pCone a, inner ℝ (ξ - y) (z - y) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff _ _ _

private lemma coneProj_le_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℓ : ℕ} (a : Fin ℓ → E) (ξ : E) {w : E} (hw : w ∈ pCone a) :
    inner ℝ (ξ - coneProj a ξ) (w - coneProj a ξ) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero _ _ _ ξ hw

/-! ### 1. Finite-Cover Density, Coercivity, Polar Interior, and Orthogonal Splitting -/
section AuxiliaryGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If a nonempty open set `U` is covered by finitely many closed sets `S k`, then `U` intersects
the interior of some `S k`. -/
theorem exists_mem_interior_closed_cover {X : Type*} [TopologicalSpace X] {r : ℕ}
    {S : Fin r → Set X} (hS : ∀ k, IsClosed (S k)) {U : Set X} (hUo : IsOpen U)
    (hUne : U.Nonempty) (hcov : U ⊆ ⋃ k, S k) : ∃ k : Fin r, (U ∩ interior (S k)).Nonempty := by
  classical
  suffices h : ∀ (T : Finset (Fin r)) (V : Set X), IsOpen V → V.Nonempty →
      (V ⊆ ⋃ k ∈ T, S k) → ∃ k ∈ T, (V ∩ interior (S k)).Nonempty by
    rcases h Finset.univ U hUo hUne (by simpa using hcov) with ⟨k, _, hk⟩; exact ⟨k, hk⟩
  intro T; induction T using Finset.induction with
  | empty => intro _ _ ⟨x, hx⟩ hV; simpa using hV hx
  | @insert k₀ T' _ ih =>
    intro V hVo hVne hVcov; by_cases hsub : V ⊆ S k₀
    · rcases hVne with ⟨x, hx⟩
      exact ⟨k₀, Finset.mem_insert_self k₀ T', x, hx, interior_maximal hsub hVo hx⟩
    · rcases Set.not_subset.mp hsub with ⟨x, hxV, hxnot⟩
      rcases ih (V \ S k₀) (hVo.sdiff (hS k₀)) ⟨x, hxV, hxnot⟩ (fun y hy ↦ by
        rcases Set.mem_iUnion₂.mp (hVcov hy.1) with ⟨k, hk, hyk⟩
        exact (Finset.mem_insert.mp hk).elim (fun h ↦ (hy.2 (h ▸ hyk)).elim)
          fun hk' ↦ Set.mem_iUnion₂.mpr ⟨k, hk', hyk⟩) with ⟨k, hkT', y, ⟨hyV, _⟩, hyint⟩
      exact ⟨k, Finset.mem_insert_of_mem hkT', y, hyV, hyint⟩

private lemma mem_closure_interior_closed_cover {X : Type*} [TopologicalSpace X] {r : ℕ}
    {S : Fin r → Set X} (hS : ∀ k, IsClosed (S k)) (hcov : ∀ x : X, ∃ k, x ∈ S k) (x : X) :
    ∃ k : Fin r, x ∈ closure (interior (S k)) := by
  have hmem : x ∈ closure (⋃ k : Fin r, interior (S k)) := _root_.mem_closure_iff.mpr
    fun U hUo hxU ↦ by
      rcases exists_mem_interior_closed_cover hS hUo ⟨x, hxU⟩
        (fun y _ ↦ Set.mem_iUnion.mpr (hcov y)) with ⟨k, y, hyU, hyint⟩
      exact ⟨y, hyU, Set.mem_iUnion.mpr ⟨k, hyint⟩⟩
  rw [closure_iUnion_of_finite] at hmem; exact Set.mem_iUnion.mp hmem

/-- A continuous linear endomorphism of a finite-dimensional real inner product space with nonzero
determinant is induced by a continuous linear equivalence. -/
theorem continuousLinearEquiv_of_det_ne_zero (A : E →L[ℝ] E)
    (hdet : LinearMap.det A.toLinearMap ≠ 0) : ∃ e : E ≃L[ℝ] E, ∀ x, e x = A x := by
  let b := Module.finBasis ℝ E; let M := LinearMap.toMatrix b b A.toLinearMap
  rcases (Matrix.isUnit_iff_isUnit_det M).mpr
      (isUnit_iff_ne_zero.mpr (by simpa [M, LinearMap.det_toMatrix] using hdet)) with ⟨u, hu⟩
  have hinj : Function.Injective A.toLinearMap := fun x y hxy ↦ by
    have hmul := congrArg (Matrix.mulVec u⁻¹.val) (show M.mulVec (⇑(b.repr x)) =
      M.mulVec (⇑(b.repr y)) by
        simpa [M, LinearMap.toMatrix_mulVec_repr] using congrArg (fun v ↦ ⇑(b.repr v)) hxy)
    simp only [Matrix.mulVec_mulVec, hu ▸ Units.inv_mul u, Matrix.one_mulVec] at hmul
    exact b.repr.injective (Finsupp.ext (congrFun hmul))
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, fun _ ↦ rfl⟩

/-- A continuous map covered by finitely many affine pieces whose Fréchet derivatives are everywhere
nonsingular satisfies a uniform linear norm lower bound on every point's active full-dimensional
piece. -/
theorem exists_piecewise_norm_bound {r : ℕ} {f : E → E} (hf : Continuous f)
    (A : Fin r → (E →L[ℝ] E)) (b : Fin r → E) (hcov : ∀ ξ, ∃ k, f ξ = A k ξ + b k)
    (hdet : ∀ (ξ : E) (L : E →L[ℝ] E), HasFDerivAt f L ξ → LinearMap.det L.toLinearMap ≠ 0) :
    ∃ c > 0, ∀ ξ : E, ∃ k : Fin r, f ξ = A k ξ + b k ∧
      (interior {x | f x = A k x + b k}).Nonempty ∧ c * ‖ξ‖ ≤ ‖A k ξ‖ := by
  classical
  let S : Fin r → Set E := fun k ↦ {x | f x = A k x + b k}
  have hS_cl : ∀ k, IsClosed (S k) := fun k ↦ isClosed_eq hf ((A k).continuous.add continuous_const)
  have hbk : ∀ k : Fin r, ∃ c > 0, (interior (S k)).Nonempty → ∀ x : E, c * ‖x‖ ≤ ‖A k x‖ := by
    intro k; by_cases hne : (interior (S k)).Nonempty
    · rcases hne with ⟨x₀, hx₀⟩
      have hfd : HasFDerivAt f (A k) x₀ := ((A k).hasFDerivAt.add_const (b k)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_interior.mem_nhds hx₀) fun _ h ↦ interior_subset h)
      rcases continuousLinearEquiv_of_det_ne_zero (A k) (hdet x₀ (A k) hfd) with ⟨e, he⟩
      refine ⟨(‖e.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity, fun _ x ↦ ?_⟩
      have h1 : ‖x‖ = ‖e.symm.toContinuousLinearMap (A k x)‖ := by
        change ‖x‖ = ‖e.symm (A k x)‖; rw [← he x]; simp
      have h2 := e.symm.toContinuousLinearMap.le_opNorm (A k x)
      rw [inv_mul_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (A k x)]
    · exact ⟨1, one_pos, fun h ↦ (hne h).elim⟩
  choose ck hck_pos hck using hbk
  rcases mem_closure_interior_closed_cover hS_cl hcov 0 with ⟨k0, _⟩
  let c : ℝ := Finset.univ.inf' ⟨k0, Finset.mem_univ k0⟩ ck
  refine ⟨c, (Finset.lt_inf'_iff _).mpr fun k _ ↦ hck_pos k, fun ξ ↦ ?_⟩
  rcases mem_closure_interior_closed_cover hS_cl hcov ξ with ⟨k, hk⟩
  have hne : (interior (S k)).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; simp [hem] at hk
  exact ⟨k, closure_minimal interior_subset (hS_cl k) hk, hne,
    (mul_le_mul_of_nonneg_right (Finset.inf'_le ck (Finset.mem_univ k)) (norm_nonneg ξ)).trans
      (hck k hne ξ)⟩

/-- A proper bijection has a continuous inverse `Function.invFun f`. -/
theorem continuous_invFun_of_isProperMap_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] {f : X → Y}
    (hprop : IsProperMap f) (hbij : Function.Bijective f) : Continuous (Function.invFun f) := by
  rw [continuous_iff_isClosed]; intro s hs
  have heq : Function.invFun f ⁻¹' s = f '' s := by
    ext y; exact ⟨fun hy ↦ ⟨Function.invFun f y, hy, Function.rightInverse_invFun hbij.2 y⟩,
      fun ⟨x, hx, h⟩ ↦ h ▸ by simpa [Function.leftInverse_invFun hbij.1 x] using hx⟩
  exact heq ▸ hprop.isClosedMap s hs

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `f x = y₀ + φ (x - x₀)` on `ball x₀ δ` for a global homeomorphism `φ`, then the restriction
of `f` to `ball x₀ δ` is an open embedding. -/
theorem isOpenEmbedding_ball_of_shifted_homeomorph {f φ : E → E} {x₀ y₀ : E} {δ : ℝ}
    (hφ : Function.Bijective φ ∧ Continuous (Function.invFun φ)) (hφc : Continuous φ)
    (heq : ∀ x ∈ ball x₀ δ, f x = y₀ + φ (x - x₀)) :
    Topology.IsOpenEmbedding ((ball x₀ δ).domRestrict f) := by
  have hsymm : (Equiv.ofBijective φ hφ.1).symm = Function.invFun φ := funext fun y ↦ hφ.1.1 (by
    have h1 : (Equiv.ofBijective φ hφ.1) ((Equiv.ofBijective φ hφ.1).symm y) = y :=
      Equiv.apply_symm_apply _ y
    exact h1.trans (Function.rightInverse_invFun hφ.1.2 y).symm)
  let hφ' : E ≃ₜ E := ⟨Equiv.ofBijective φ hφ.1, hφc,
    by change Continuous (Equiv.ofBijective φ hφ.1).symm; rw [hsymm]; exact hφ.2⟩
  let h : E ≃ₜ E := (Homeomorph.addRight (-x₀)).trans (hφ'.trans (Homeomorph.addLeft y₀))
  have hcomp : (ball x₀ δ).domRestrict f = h ∘ (Subtype.val : ball x₀ δ → E) := funext fun ⟨x, hx⟩ ↦
    (heq x hx).trans (by simp [h, hφ', sub_eq_add_neg])
  rw [hcomp]; exact h.isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal

/-- Every closed convex pointed cone `K` in a finite-dimensional real inner product space has a
strict interior point `p` in its polar cone `K°`, with a uniform margin `δ > 0`. -/
theorem exists_strict_polar_of_pointed {K : Set E} (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K) (hK_smul : ∀ (t : ℝ), 0 ≤ t → ∀ u ∈ K, t • u ∈ K)
    (hpointed : ∀ u, u ∈ K → -u ∈ K → u = 0) :
    ∃ (p : E) (δ : ℝ), 0 < δ ∧ (∀ u ∈ K, δ * ‖u‖ ≤ inner ℝ (-p) u) ∧
      (∀ z ∈ ball p (δ / 2), ∀ u ∈ K, inner ℝ z u ≤ 0) := by
  classical
  let S : Set E := K ∩ sphere (0 : E) 1; by_cases hSne : S.Nonempty
  · have hK0 : (0 : E) ∈ K := by rcases hSne with ⟨u, hu, _⟩; simpa using hK_smul 0 le_rfl u hu
    have hK_add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K := fun u hu v hv ↦ by
      simpa [smul_add, smul_smul] using hK_smul 2 (by norm_num) _ (hK_conv hu hv
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have h0notC : (0 : E) ∉ convexHull ℝ S := fun h0 ↦ by
      rcases mem_convexHull_iff_exists_fintype.mp h0 with ⟨ι, _, w, z, hw_nn, hw_sum, hzS, hsum0⟩
      have hex_pos : ∃ i, 0 < w i := by
        by_contra hnot; push Not at hnot
        have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnot i) (hw_nn i)
        linarith
      rcases hex_pos with ⟨i₀, hi₀⟩
      have hcone_sum : ∑ i ∈ Finset.univ.erase i₀, w i • z i ∈ K :=
        Finset.sum_induction _ (· ∈ K) (fun _ _ h1 h2 ↦ hK_add _ h1 _ h2) hK0
          fun i _ ↦ hK_smul _ (hw_nn i) _ (hzS i).1
      have hneg_eq : -(w i₀ • z i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum0
        exact (eq_neg_of_add_eq_zero_right hsum0).symm
      have hz0 : z i₀ = 0 := (smul_eq_zero.mp (hpointed _
        (hK_smul (w i₀) hi₀.le (z i₀) (hzS i₀).1) (hneg_eq.symm ▸ hcone_sum))).resolve_left hi₀.ne'
      have hnorm1 : ‖z i₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hzS i₀).2
      rw [hz0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
    rcases geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
        (((isCompact_sphere (0 : E) 1).inter_left hK_cl).convexHull.isClosed) h0notC with
      ⟨f, t, hf0, hft⟩
    have ht_pos : 0 < t := by simpa using hf0
    let q : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfq : ∀ x, f x = inner ℝ q x := fun x ↦ by
      have h := DFunLike.congr_fun ((InnerProductSpace.toDual ℝ E).apply_symm_apply f) x
      rw [InnerProductSpace.toDual_apply_apply] at h; exact h.symm
    have hlower : ∀ u ∈ K, t * ‖u‖ ≤ inner ℝ (-(-q)) u := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hlt := hft _ (subset_convexHull ℝ S ⟨hK_smul ‖u‖⁻¹ (inv_nonneg.mpr hu_pos.le) u hu,
          by simp [norm_smul, inv_mul_cancel₀ hu_pos.ne']⟩)
        rw [hfq, real_inner_smul_right] at hlt; rw [neg_neg]
        have hmul := mul_lt_mul_of_pos_left hlt hu_pos
        rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at hmul; linarith
    refine ⟨-q, t, ht_pos, hlower, fun z hz u hu ↦ ?_⟩
    have h1 := hlower u hu; rw [neg_neg] at h1
    have hdist : ‖z - (-q)‖ < t / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rw [show inner ℝ z u = inner ℝ (z - (-q)) u - inner ℝ q u by
      rw [inner_sub_left, inner_neg_left]; ring]
    nlinarith [real_inner_le_norm (z - (-q)) u, norm_nonneg u]
  · have hzero : ∀ u ∈ K, u = 0 := fun u hu ↦ by
      by_contra hne; have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
      exact hSne ⟨‖u‖⁻¹ • u, hK_smul ‖u‖⁻¹ (inv_nonneg.mpr hu_pos.le) u hu,
        by simp [norm_smul, inv_mul_cancel₀ hu_pos.ne']⟩
    exact ⟨0, 1, one_pos, fun u hu ↦ by simp [hzero u hu], fun _ _ u hu ↦ by simp [hzero u hu]⟩

/-- If a linear operator `T` acts as the identity on a subspace `V` and induces `B` on the
orthogonal complement `Vᗮ` via orthogonal projection, then `det T = det B`. -/
theorem det_block_triangular_orth (V : Submodule ℝ E) (T : E →L[ℝ] E) (B : Vᗮ →L[ℝ] Vᗮ)
    (hV : ∀ y ∈ V, T y = y) (hB : ∀ z : Vᗮ, Vᗮ.orthogonalProjectionOnto (T z.1) = B z) :
    LinearMap.det T.toLinearMap = LinearMap.det B.toLinearMap := by
  classical
  let eProd := Submodule.prodEquivOfIsCompl V Vᗮ V.isCompl_orthogonal
  let bV := Module.finBasis ℝ V; let bW := Module.finBasis ℝ Vᗮ
  let bSum := (bV.prod bW).map eProd
  rw [← LinearMap.det_toMatrix bSum T.toLinearMap, ← LinearMap.det_toMatrix bW B.toLinearMap]
  set M := LinearMap.toMatrix bSum bSum T.toLinearMap
  have hbInl : ∀ j, bSum (Sum.inl j) = (bV j).1 := fun _ ↦ by simp [bSum, eProd]
  have hbInr : ∀ j, bSum (Sum.inr j) = (bW j).1 := fun _ ↦ by simp [bSum, eProd]
  have hM : M = Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank ℝ V)) _ ℝ)
      M.toBlocks₁₂ 0 (LinearMap.toMatrix bW bW B.toLinearMap) := by
    ext (i | i) (j | j)
    · simp only [M, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
        ContinuousLinearMap.coe_coe]
      rw [hbInl j, hV (bV j).1 (bV j).2, ← hbInl j, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · simp [Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₂]
    · simp only [M, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        ContinuousLinearMap.coe_coe]
      rw [hbInl j, hV (bV j).1 (bV j).2, ← hbInl j, Module.Basis.repr_self, Finsupp.single_apply]
      simp
    · simp only [M, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂,
      ContinuousLinearMap.coe_coe]
      rw [hbInr j, show T (bW j).1 = eProd (V.orthogonalProjectionOnto (T (bW j).1),
          Vᗮ.orthogonalProjectionOnto (T (bW j).1)) from
        (Submodule.starProjection_add_starProjection_orthogonal (K := V) (T (bW j).1)).symm,
        hB (bW j)]; simp [bSum]
  rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Linear-isometry equivariance of conic linear normal maps and preservation of coherent
orientation. -/
theorem linearNormalMap_polyhedralCone_equiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) {ℓ : ℕ} (a : Fin ℓ → E₁) (M : E₁ →L[ℝ] E₁)
    (hne₁ : {u : E₁ | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp₁ : IsComplete {u : E₁ | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv₁ : Convex ℝ {u : E₁ | ∀ i, inner ℝ (a i) u ≤ 0})
    (hne₂ : {u : E₂ | ∀ i, inner ℝ (e (a i)) u ≤ 0}.Nonempty)
    (hcomp₂ : IsComplete {u : E₂ | ∀ i, inner ℝ (e (a i)) u ≤ 0})
    (hconv₂ : Convex ℝ {u : E₂ | ∀ i, inner ℝ (e (a i)) u ≤ 0}) :
    let M₂ : E₂ →L[ℝ] E₂ := (e.toContinuousLinearEquiv : E₁ →L[ℝ] E₂).comp
      (M.comp (e.symm.toContinuousLinearEquiv : E₂ →L[ℝ] E₁))
    let F₁ := linearNormalMap {u : E₁ | ∀ i, inner ℝ (a i) u ≤ 0} hne₁ hcomp₁ hconv₁ M
    let F₂ := linearNormalMap {u : E₂ | ∀ i, inner ℝ (e (a i)) u ≤ 0} hne₂ hcomp₂ hconv₂ M₂
    (∀ ξ : E₁, F₂ (e ξ) = e (F₁ ξ)) ∧
    (∀ (s : ℝ), (∀ (ξ : E₁) (L : E₁ →L[ℝ] E₁),
        HasFDerivAt F₁ L ξ → 0 < s * LinearMap.det L.toLinearMap) →
      ∀ (ξ : E₂) (L : E₂ →L[ℝ] E₂),
        HasFDerivAt F₂ L ξ → 0 < s * LinearMap.det L.toLinearMap) := by
  intro M₂ F₁ F₂
  change (∀ ξ : E₁, coneMap (fun i ↦ e (a i)) M₂ (e ξ) = e (coneMap a M ξ)) ∧
    (∀ (s : ℝ), IsCoh (coneMap a M) s → IsCoh (coneMap (fun i ↦ e (a i)) M₂) s)
  have hproj : ∀ ξ : E₁, coneProj (fun i ↦ e (a i)) (e ξ) = e (coneProj a ξ) := fun ξ ↦ by
    symm; rw [eq_coneProj_iff]
    refine ⟨fun i ↦ by rw [e.inner_map_map]; exact coneProj_mem a ξ i, fun z hz ↦ ?_⟩
    rw [← map_sub, ← e.apply_symm_apply z, ← map_sub, e.inner_map_map]
    exact coneProj_le_zero a ξ (fun i ↦ by
      rw [← e.inner_map_map (a i) (e.symm z), e.apply_symm_apply]; exact hz i)
  have hconj : ∀ ξ : E₁, coneMap (fun i ↦ e (a i)) M₂ (e ξ) = e (coneMap a M ξ) := fun ξ ↦ by
    rw [coneMap_eq, coneMap_eq, hproj ξ]
    change e (M (e.symm (e (coneProj a ξ)))) + e ξ - e (coneProj a ξ) = _
    rw [e.symm_apply_apply, map_sub, map_add]
  refine ⟨hconj, fun s hcoh ξ L hfd ↦ ?_⟩
  let eL : E₁ →L[ℝ] E₂ := e.toContinuousLinearEquiv
  let eS : E₂ →L[ℝ] E₁ := e.symm.toContinuousLinearEquiv
  have hF₁_eq : coneMap a M = fun x ↦ eS (coneMap (fun i ↦ e (a i)) M₂ (eL x)) :=
    funext fun x ↦ by change _ = e.symm (coneMap _ M₂ (e x)); rw [hconj x, e.symm_apply_apply]
  have hfd_at : HasFDerivAt (coneMap (fun i ↦ e (a i)) M₂) L (eL (e.symm ξ)) := by
    rwa [show eL (e.symm ξ) = ξ from e.apply_symm_apply ξ]
  have hfd₁ : HasFDerivAt (coneMap a M) (eS.comp (L.comp eL)) (e.symm ξ) := by
    rw [hF₁_eq]; exact eS.hasFDerivAt.comp (e.symm ξ) (hfd_at.comp (e.symm ξ) eL.hasFDerivAt)
  have hdet_eq : LinearMap.det (eS.comp (L.comp eL)).toLinearMap = LinearMap.det L.toLinearMap := by
    rw [show (eS.comp (L.comp eL)).toLinearMap = (e.symm.toLinearEquiv : E₂ →ₗ[ℝ] E₁) ∘ₗ
      L.toLinearMap ∘ₗ (e.symm.toLinearEquiv.symm : E₁ →ₗ[ℝ] E₂) by ext; rfl]
    exact LinearMap.det_conj L.toLinearMap e.symm.toLinearEquiv
  rw [← hdet_eq]; exact hcoh (e.symm ξ) _ hfd₁

/-- Around every point `ξ₀`, a polyhedral linear normal map `F_P` locally equals the shifted conic
normal map `F_P(ξ₀) + F_{K₀}(x - ξ₀)` for its critical cone `K₀`, and `F_{K₀}` inherits coherent
orientation. -/
theorem linearNormalMap_polyhedral_local_criticalCone {ℓ : ℕ} (a : Fin ℓ → E) (c : Fin ℓ → ℝ)
    (M : E →L[ℝ] E)
    (hne : {u : E | ∀ i, inner ℝ (a i) u ≤ c i}.Nonempty)
    (hcomp : IsComplete {u : E | ∀ i, inner ℝ (a i) u ≤ c i})
    (hconv : Convex ℝ {u : E | ∀ i, inner ℝ (a i) u ≤ c i}) (ξ₀ : E) :
    let y₀ := GameTheory.hilbertProjection {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv ξ₀
    ∃ (ℓ₀ : ℕ) (a₀ : Fin ℓ₀ → E) (δ : ℝ), 0 < δ ∧
      ({w : E | ∀ i, inner ℝ (a₀ i) w ≤ 0} =
        {w : E | (∀ i : Fin ℓ, inner ℝ (a i) y₀ = c i → inner ℝ (a i) w ≤ 0) ∧
          inner ℝ (ξ₀ - y₀) w = 0}) ∧
      (∀ x ∈ ball ξ₀ δ,
        linearNormalMap {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv M x =
          linearNormalMap {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv M ξ₀ +
            linearNormalMap {w : E | ∀ i, inner ℝ (a₀ i) w ≤ 0} ⟨0, fun _ ↦ by simp⟩
              (isClosed_polyhedral a₀ (fun _ ↦ 0)).isComplete
              (convex_polyhedral a₀ (fun _ ↦ 0)) M (x - ξ₀)) ∧
      (∀ (s : ℝ),
        (∀ (ξ : E) (L : E →L[ℝ] E),
          HasFDerivAt (linearNormalMap {u : E | ∀ i, inner ℝ (a i) u ≤ c i} hne hcomp hconv M)
            L ξ → 0 < s * LinearMap.det L.toLinearMap) →
        ∀ (ξ : E) (L : E →L[ℝ] E),
          HasFDerivAt (linearNormalMap {w : E | ∀ i, inner ℝ (a₀ i) w ≤ 0} ⟨0, fun _ ↦ by simp⟩
            (isClosed_polyhedral a₀ (fun _ ↦ 0)).isComplete
            (convex_polyhedral a₀ (fun _ ↦ 0)) M) L ξ →
          0 < s * LinearMap.det L.toLinearMap) := by
  classical
  intro y₀
  let a₀ : Fin (ℓ + 2) → E := fun j ↦
    if hj : j.1 < ℓ then (if inner ℝ (a ⟨j.1, hj⟩) y₀ = c ⟨j.1, hj⟩ then a ⟨j.1, hj⟩ else 0)
    else if j.1 = ℓ then ξ₀ - y₀ else -(ξ₀ - y₀)
  have hK₀_eq : pCone a₀ = {w : E | (∀ i : Fin ℓ, inner ℝ (a i) y₀ = c i → inner ℝ (a i) w ≤ 0) ∧
      inner ℝ (ξ₀ - y₀) w = 0} := by
    ext w; constructor
    · intro hw; refine ⟨fun i hi ↦ by simpa [a₀, i.2, hi] using hw ⟨i.1, by omega⟩, ?_⟩
      have h1 := hw ⟨ℓ, by omega⟩; have h2 := hw ⟨ℓ + 1, by omega⟩
      have hlt : ¬(ℓ + 1 < ℓ) := by omega
      have hne' : ℓ + 1 ≠ ℓ := by omega
      simp only [a₀, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at h1
      simp only [a₀, hlt, ↓reduceDIte, hne', ↓reduceIte, inner_neg_left] at h2; linarith
    · rintro ⟨h1, h2⟩ j; dsimp only [a₀]; split_ifs with hj1 hact hj2
      · exact h1 _ hact
      · simp
      · exact h2.le
      · rw [inner_neg_left]; linarith
  have hneK : (pCone a₀).Nonempty := ⟨0, fun _ ↦ by simp⟩
  have hcompK : IsComplete (pCone a₀) := (isClosed_polyhedral a₀ (fun _ ↦ 0)).isComplete
  have hconvK : Convex ℝ (pCone a₀) := convex_polyhedral a₀ (fun _ ↦ 0)
  rcases hilbertProjection_polyhedral_local_criticalCone a c hne hcomp hconv ξ₀
      (hK₀_eq ▸ hneK) (hK₀_eq ▸ hcompK) (hK₀_eq ▸ hconvK) with ⟨δ, hδ, hproj_loc⟩
  have hF_loc : ∀ x ∈ ball ξ₀ δ, linearNormalMap (polySet a c) hne hcomp hconv M x =
      linearNormalMap (polySet a c) hne hcomp hconv M ξ₀ + coneMap a₀ M (x - ξ₀) := fun x hx ↦ by
    have hp := hproj_loc (x - ξ₀) (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    rw [hilbertProjection_congr_set hK₀_eq.symm _ _ _ hneK hcompK hconvK] at hp
    conv_lhs => rw [show x = ξ₀ + (x - ξ₀) by abel]
    rw [linearNormalMap_apply, linearNormalMap_apply, coneMap_eq, hp, map_add]; abel
  refine ⟨ℓ + 2, a₀, δ, hδ, hK₀_eq, hF_loc, fun s hcoh h L hfdL ↦ ?_⟩
  set t : ℝ := δ / (2 * (‖h‖ + 1)); have ht_pos : 0 < t := by positivity
  have hth_norm : ‖t • h‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le,
      show t * ‖h‖ = (δ / 2) * (‖h‖ / (‖h‖ + 1)) by dsimp only [t]; field_simp]
    linarith [mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr
      (by linarith : ‖h‖ < ‖h‖ + 1)) (half_pos hδ)]
  have hfd_scaled : HasFDerivAt (coneMap a₀ M) L (t • h) := by
    have hteq : (t⁻¹ • ContinuousLinearMap.id ℝ E) (t • h) = h := by
      change t⁻¹ • (t • h) = h; rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [← hteq] at hfdL
    have h1 := (hfdL.comp (t • h) (t⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul t
    have hL_eq : t • L.comp (t⁻¹ • ContinuousLinearMap.id ℝ E) = L := by
      ext; simp [smul_smul, mul_inv_cancel₀ ht_pos.ne']
    have hfun_eq : (t • coneMap a₀ M ∘ ⇑(t⁻¹ • ContinuousLinearMap.id ℝ E)) = coneMap a₀ M :=
      funext fun u ↦ by
        change t • coneMap a₀ M (t⁻¹ • u) = coneMap a₀ M u
        rw [coneMap_smul a₀ M (inv_nonneg.mpr ht_pos.le), smul_smul,
          mul_inv_cancel₀ ht_pos.ne', one_smul]
    rwa [hfun_eq, hL_eq] at h1
  have hmem : ξ₀ + t • h ∈ ball ξ₀ δ := by simpa [Metric.mem_ball, dist_eq_norm] using hth_norm
  have hshift : HasFDerivAt (fun x ↦ linearNormalMap (polySet a c) hne hcomp hconv M ξ₀ +
      coneMap a₀ M (x - ξ₀)) L (ξ₀ + t • h) := by
    have hsub := ((ContinuousLinearMap.id ℝ E).hasFDerivAt.sub_const ξ₀ :
      HasFDerivAt (fun x ↦ x - ξ₀) (ContinuousLinearMap.id ℝ E) (ξ₀ + t • h))
    simpa using ((by simpa using hfd_scaled : HasFDerivAt (coneMap a₀ M) L ((ξ₀ + t • h) - ξ₀)).comp
      (ξ₀ + t • h) hsub).const_add (linearNormalMap (polySet a c) hne hcomp hconv M ξ₀)
  exact hcoh (ξ₀ + t • h) L
    (hshift.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem) hF_loc))

end AuxiliaryGeometry

/-! ### 2. Planar 4-Cone Partition and Low-Dimensional Base Cases -/
section PlanarGeometry

private abbrev E2 := EU 2
private def det2 (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0
private lemma det2_antisymm (u v : E2) : det2 u v = -det2 v u := by simp [det2]; ring
private lemma det2_self (u : E2) : det2 u u = 0 := by simp [det2]; ring
private lemma det2_smul_right (t : ℝ) (u v : E2) : det2 u (t • v) = t * det2 u v := by
  simp [det2]; ring
private lemma det2_add_right (u v w : E2) : det2 u (v + w) = det2 u v + det2 u w := by
  simp [det2]; ring
private lemma det2_cramer (u v x : E2) : det2 u v • x = det2 x v • u + det2 u x • v := by
  ext i; fin_cases i <;> simp [det2] <;> ring
private lemma det2_plucker (u v w x : E2) :
    det2 u v * det2 w x = det2 w v * det2 u x + det2 u w * det2 v x := by simp only [det2]; ring
private lemma det2_map_clm (T : E2 →L[ℝ] E2) (u v : E2) :
    det2 (T u) (T v) = LinearMap.det T.toLinearMap * det2 u v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b T.toLinearMap, Matrix.det_fin_two]
  have hrep : ∀ w : E2, T w = w 0 • T (b 0) + w 1 • T (b 1) := fun w ↦ by
    have h := (b.sum_repr w).symm; rw [Fin.sum_univ_two] at h; conv_lhs => rw [h]
    simp [b]
  have hM : ∀ i j : Fin 2, LinearMap.toMatrix b b T.toLinearMap i j = (T (b j)) i := fun _ _ ↦ by
    simp [LinearMap.toMatrix_apply, b]
  simp only [hM, det2, hrep u, hrep v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private def cone2 (u v : E2) : Set E2 := {x | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • u + β • v}
private lemma mem_cone2_iff {u v x : E2} (huv : 0 < det2 u v) :
    x ∈ cone2 u v ↔ 0 ≤ det2 u x ∧ det2 v x ≤ 0 := by
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    rw [det2_add_right, det2_smul_right, det2_smul_right, det2_self, det2_add_right,
      det2_smul_right, det2_smul_right, det2_self, det2_antisymm v u]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨-det2 v x / det2 u v, det2 u x / det2 u v, div_nonneg (by linarith) huv.le,
      div_nonneg h1 huv.le, ?_⟩
    have hc := det2_cramer u v x; rw [det2_antisymm x v] at hc
    have hinv := congrArg ((det2 u v)⁻¹ • ·) hc
    rw [smul_smul, inv_mul_cancel₀ huv.ne', one_smul, smul_add, smul_smul, smul_smul] at hinv
    simpa [div_eq_inv_mul, neg_mul] using hinv

private lemma four_cone_partition_fin2 {u₁ u₂ u₃ u₄ : E2}
    (h12 : 0 < det2 u₁ u₂) (h23 : 0 < det2 u₂ u₃)
    (h34 : 0 < det2 u₃ u₄) (h41 : 0 < det2 u₄ u₁) :
    (∀ x : E2, x ∈ cone2 u₁ u₂ ∨ x ∈ cone2 u₂ u₃ ∨ x ∈ cone2 u₃ u₄ ∨ x ∈ cone2 u₄ u₁) ∧
    (∀ x : E2, x ∈ cone2 u₁ u₂ → x ∈ cone2 u₂ u₃ → ∃ c : ℝ, 0 ≤ c ∧ x = c • u₂) ∧
    (∀ x : E2, x ∈ cone2 u₁ u₂ → x ∈ cone2 u₃ u₄ → x = 0) := by
  refine ⟨fun x ↦ ?_, fun x hx1 hx2 ↦ ?_, fun x hx1 hx3 ↦ ?_⟩
  · rw [mem_cone2_iff h12, mem_cone2_iff h23, mem_cone2_iff h34, mem_cone2_iff h41]
    set d₁ := det2 u₁ x; set d₂ := det2 u₂ x; set d₃ := det2 u₃ x; set d₄ := det2 u₄ x
    by_contra hnot
    have hsame : (0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < d₄) ∨ (d₁ < 0 ∧ d₂ < 0 ∧ d₃ < 0 ∧ d₄ < 0) := by
      push Not at hnot; rcases lt_or_ge d₁ 0 with h1 | h1
      · have h4 : d₄ < 0 := by by_contra h; exact not_lt.mpr h1.le (hnot.2.2.2 (not_lt.mp h))
        have h3 : d₃ < 0 := by by_contra h; exact not_lt.mpr h4.le (hnot.2.2.1 (not_lt.mp h))
        have h2 : d₂ < 0 := by by_contra h; exact not_lt.mpr h3.le (hnot.2.1 (not_lt.mp h))
        exact Or.inr ⟨h1, h2, h3, h4⟩
      · have h2 := hnot.1 h1; have h3 := hnot.2.1 h2.le; have h4 := hnot.2.2.1 h3.le
        exact Or.inl ⟨hnot.2.2.2 h4.le, h2, h3, h4⟩
    rcases lt_trichotomy (det2 u₁ u₃) 0 with h13 | h13 | h13
    · have hp := det2_plucker u₃ u₁ u₂ x
      rw [det2_antisymm u₃ u₁, det2_antisymm u₂ u₁, det2_antisymm u₃ u₂] at hp
      rcases hsame with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> nlinarith
    · have hp := det2_plucker u₁ u₂ u₃ x; rw [det2_antisymm u₃ u₂, h13] at hp
      rcases hsame with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> nlinarith
    · have hp := det2_plucker u₁ u₃ u₄ x; rw [det2_antisymm u₄ u₃, det2_antisymm u₁ u₄] at hp
      rcases hsame with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> nlinarith
  · rw [mem_cone2_iff h12] at hx1; rw [mem_cone2_iff h23] at hx2
    have hc := det2_cramer u₁ u₂ x
    rw [det2_antisymm x u₂, le_antisymm hx1.2 hx2.1, neg_zero, zero_smul, zero_add] at hc
    refine ⟨det2 u₁ x / det2 u₁ u₂, div_nonneg hx1.1 h12.le, ?_⟩
    have hinv := congrArg ((det2 u₁ u₂)⁻¹ • ·) hc
    rw [smul_smul, inv_mul_cancel₀ h12.ne', one_smul, smul_smul] at hinv
    simpa [div_eq_inv_mul] using hinv
  · rw [mem_cone2_iff h12] at hx1; rw [mem_cone2_iff h34] at hx3
    have h0p : ∀ {a b : E2}, 0 < det2 a b → det2 a x = 0 → det2 b x = 0 → x = 0 :=
      fun {a b} hab ha hb ↦ by
        have hc := det2_cramer a b x; rw [det2_antisymm x b, ha, hb] at hc
        simp only [neg_zero, zero_smul, add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_left hab.ne'
    rcases lt_trichotomy (det2 u₁ u₃) 0 with h13 | h13 | h13
    · have hp := det2_plucker u₃ u₁ u₄ x; rw [det2_antisymm u₃ u₁] at hp
      exact h0p h34 (by nlinarith) (by nlinarith)
    · have hp := det2_plucker u₁ u₂ u₃ x; rw [det2_antisymm u₃ u₂, h13] at hp
      have h1 : det2 u₁ x = 0 := by nlinarith
      have hc := det2_cramer u₁ u₂ x; rw [det2_antisymm x u₂, h1, zero_smul, add_zero] at hc
      have hdet4 := congrArg (det2 u₄) hc; rw [det2_smul_right, det2_smul_right] at hdet4
      exact h0p h12 h1 (by nlinarith)
    · have hp := det2_plucker u₁ u₃ u₂ x; exact h0p h12 (by nlinarith) (by nlinarith)

private lemma bijective_of_four_cones {F : E2 → E2} {v u : Fin 4 → E2} {T : Fin 4 → (E2 →L[ℝ] E2)}
    (hv : ∀ i : Fin 4, 0 < det2 (v i) (v (i + 1))) (hu : ∀ i : Fin 4, 0 < det2 (u i) (u (i + 1)))
    (hT0 : ∀ i : Fin 4, T i (v i) = u i) (hT1 : ∀ i : Fin 4, T i (v (i + 1)) = u (i + 1))
    (hFT : ∀ i : Fin 4, ∀ x ∈ cone2 (v i) (v (i + 1)), F x = T i x) : Function.Bijective F := by
  have hTinj : ∀ i : Fin 4, Function.Injective (T i) := fun i x y hxy ↦ by
    rcases continuousLinearEquiv_of_det_ne_zero (T i) (fun h0 ↦ by
      have h := det2_map_clm (T i) (v i) (v (i + 1))
      rw [hT0 i, hT1 i, h0, zero_mul] at h; linarith [hu i]) with ⟨e, he⟩
    exact e.injective (by rwa [he, he])
  have hpart : ∀ (w : Fin 4 → E2), (∀ i, 0 < det2 (w i) (w (i + 1))) →
      ∀ x : E2, ∃ i : Fin 4, x ∈ cone2 (w i) (w (i + 1)) := fun w hw x ↦ by
    rcases (four_cone_partition_fin2 (hw 0) (hw 1) (hw 2) (hw 3)).1 x with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  have himg : ∀ i : Fin 4, ∀ x ∈ cone2 (v i) (v (i + 1)), F x ∈ cone2 (u i) (u (i + 1)) := by
    rintro i x ⟨α, β, hα, hβ, rfl⟩
    rw [hFT i _ ⟨α, β, hα, hβ, rfl⟩, map_add, map_smul, map_smul, hT0 i, hT1 i]
    exact ⟨α, β, hα, hβ, rfl⟩
  have hcyc : ∀ i : Fin 4,
      (∀ x ∈ cone2 (u i) (u (i + 1)), x ∈ cone2 (u (i + 1)) (u (i + 2)) →
        ∃ c : ℝ, 0 ≤ c ∧ x = c • u (i + 1)) ∧
      (∀ x ∈ cone2 (u i) (u (i + 1)), x ∈ cone2 (u (i + 2)) (u (i + 3)) → x = 0) := fun i ↦ by
    have h2 := hu (i + 1); have h3 := hu (i + 2); have h4 := hu (i + 3)
    rw [show i + 1 + 1 = i + 2 by fin_cases i <;> decide] at h2
    rw [show i + 2 + 1 = i + 3 by fin_cases i <;> decide] at h3
    rw [show i + 3 + 1 = i by fin_cases i <;> decide] at h4
    exact (four_cone_partition_fin2 (hu i) h2 h3 h4).2
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · rcases hpart v hv x with ⟨i, hx⟩; rcases hpart v hv y with ⟨j, hy⟩
    have hzero : ∀ z : E2, F z = 0 → z = 0 := fun z hz ↦ by
      rcases hpart v hv z with ⟨k, hkz⟩; exact hTinj k (by rw [← hFT k z hkz, hz, map_zero])
    have hadj : ∀ k : Fin 4, ∀ a ∈ cone2 (v k) (v (k + 1)),
        ∀ b ∈ cone2 (v (k + 1)) (v (k + 1 + 1)), F a = F b → a = b := fun k a ha b hb hab ↦ by
      have hk2 : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
      rcases (hcyc k).1 (F a) (himg k a ha) (hk2 ▸ hab ▸ himg (k + 1) b hb) with ⟨c, _, hc⟩
      have h1 : a = c • v (k + 1) := hTinj k (by rw [← hFT k a ha, hc, map_smul, hT1 k])
      have h2 : b = c • v (k + 1) :=
        hTinj (k + 1) (by rw [← hFT (k + 1) b hb, ← hab, hc, map_smul, hT0 (k + 1)])
      rw [h1, h2]
    rcases (by fin_cases i <;> fin_cases j <;> decide :
        j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1) with rfl | rfl | rfl | rfl
    · exact hTinj j (by rw [← hFT j x hx, ← hFT j y hy, hxy])
    · exact hadj i x hx y hy hxy
    · have h23 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      have h0 := (hcyc i).2 (F x) (himg i x hx) (h23 ▸ hxy ▸ himg (i + 2) y hy)
      rw [hzero x h0, hzero y (hxy.symm.trans h0)]
    · exact (hadj j y hy x hx hxy.symm).symm
  · rcases hpart u hu y with ⟨k, α, β, hα, hβ, rfl⟩
    exact ⟨α • v k + β • v (k + 1), by
      rw [hFT k _ ⟨α, β, hα, hβ, rfl⟩, map_add, map_smul, map_smul, hT0 k, hT1 k]⟩

/-- One-dimensional conic normal-map bijectivity: a coherently oriented linear normal map on a
polyhedral cone in `EuclideanSpace ℝ (Fin 1)` is bijective. -/
theorem linearNormalMap_polyhedralCone_bijective_fin1 {ℓ : ℕ}
    (a : Fin ℓ → EuclideanSpace ℝ (Fin 1))
    (M : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hne : {u | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp : IsComplete {u | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv : Convex ℝ {u | ∀ i, inner ℝ (a i) u ≤ 0})
    (hcoh : ∀ (ξ : EuclideanSpace ℝ (Fin 1))
      (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M) L ξ →
        0 < s * LinearMap.det L.toLinearMap) :
    Function.Bijective (linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M) := by
  change Function.Bijective (coneMap a M)
  let e₀ : EU 1 := WithLp.toLp 2 ![1]
  have hsmul0 : ∀ t : ℝ, (t • e₀) 0 = t := fun t ↦ by change t * (1 : ℝ) = t; rw [mul_one]
  have hrepr : ∀ x : EU 1, x = x 0 • e₀ := fun x ↦ by ext i; fin_cases i; exact (hsmul0 (x 0)).symm
  set uP : ℝ := (coneMap a M e₀) 0; set uM : ℝ := -(coneMap a M (-e₀)) 0
  have hEval : ∀ x : EU 1, coneMap a M x = (if 0 ≤ x 0 then uP * x 0 else uM * x 0) • e₀ :=
    fun x ↦ by
    split_ifs with hx
    · conv_lhs => rw [hrepr x, coneMap_smul a M hx,
        hrepr (coneMap a M e₀), smul_smul]
      congr 1; ring
    · have hx' : x = (-x 0) • (-e₀) := by rw [smul_neg, neg_smul, neg_neg]; exact hrepr x
      conv_lhs => rw [hx', coneMap_smul a M (by linarith),
        hrepr (coneMap a M (-e₀)), smul_smul]
      congr 1; dsimp only [uM]; ring
  have hsign : ∀ (σ c : ℝ), σ = 1 ∨ σ = -1 →
      (∀ x : EU 1, 0 < σ * x 0 → coneMap a M x = (c • ContinuousLinearMap.id ℝ (EU 1)) x) →
      0 < s * c := fun σ c hσ hEq ↦ by
    have hdet1 : LinearMap.det (c • ContinuousLinearMap.id ℝ (EU 1)).toLinearMap = c := by
      let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_one]; simp [LinearMap.toMatrix_apply, b]
    have hmem : σ • e₀ ∈ {x : EU 1 | 0 < σ * x 0} := by
      change 0 < σ * (σ • e₀) 0; rw [hsmul0]; rcases hσ with rfl | rfl <;> norm_num
    simpa [hdet1] using hcoh (σ • e₀) (c • ContinuousLinearMap.id ℝ (EU 1))
      ((c • ContinuousLinearMap.id ℝ (EU 1)).hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul
          (EuclideanSpace.proj (0 : Fin 1)).continuous)).mem_nhds hmem) hEq))
  have huP : 0 < s * uP := hsign 1 uP (Or.inl rfl) fun x hx ↦ by
    rw [one_mul] at hx; rw [hEval x, ite_eq_left_iff.mpr fun h ↦ (h hx.le).elim]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
    conv_rhs => rw [hrepr x, smul_smul]
  have huM : 0 < s * uM := hsign (-1) uM (Or.inr rfl) fun x hx ↦ by
    rw [hEval x, ite_eq_right_iff.mpr fun h ↦ by linarith]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
    conv_rhs => rw [hrepr x, smul_smul]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(if 0 ≤ s * y 0 then y 0 / uP else y 0 / uM) • e₀, ?_⟩⟩
  · rw [hEval x, hEval y] at hxy
    have h0 := congrArg (fun z : EU 1 ↦ z 0) hxy; rw [hsmul0, hsmul0] at h0
    rw [hrepr x, hrepr y]; congr 1; rcases hs with rfl | rfl <;> split_ifs at h0 <;> nlinarith
  · rw [hEval, hsmul0]; (conv_rhs => rw [hrepr y]); congr 1
    have hPne : uP ≠ 0 := fun h ↦ by rw [h, mul_zero] at huP; linarith
    have hMne : uM ≠ 0 := fun h ↦ by rw [h, mul_zero] at huM; linarith
    rcases hs with rfl | rfl <;> split_ifs with h1 h2 h2
    · exact mul_div_cancel₀ _ hPne
    · exact (h2 (div_nonneg (by linarith) (by linarith))).elim
    · rcases div_nonneg_iff.mp h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
    · exact mul_div_cancel₀ _ hMne
    · exact mul_div_cancel₀ _ hPne
    · exact (h2 (div_nonneg_of_nonpos (by linarith) (by linarith))).elim
    · rcases div_nonneg_iff.mp h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
    · exact mul_div_cancel₀ _ hMne

/-- Two-dimensional pointed-wedge conic normal-map bijectivity: a coherently oriented linear normal
map on a pointed full-dimensional polyhedral cone in `EuclideanSpace ℝ (Fin 2)` is bijective. -/
theorem linearNormalMap_pointedWedge_bijective_fin2 {ℓ : ℕ}
    (a : Fin ℓ → EuclideanSpace ℝ (Fin 2))
    (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hne : {u | ∀ i, inner ℝ (a i) u ≤ 0}.Nonempty)
    (hcomp : IsComplete {u | ∀ i, inner ℝ (a i) u ≤ 0})
    (hconv : Convex ℝ {u | ∀ i, inner ℝ (a i) u ≤ 0})
    (hpointed : ∀ u : EuclideanSpace ℝ (Fin 2),
      u ∈ {u | ∀ i, inner ℝ (a i) u ≤ 0} → -u ∈ {u | ∀ i, inner ℝ (a i) u ≤ 0} → u = 0)
    (hspan : Submodule.span ℝ {u : EuclideanSpace ℝ (Fin 2) | ∀ i, inner ℝ (a i) u ≤ 0} = ⊤)
    (hcoh : ∀ (ξ : EuclideanSpace ℝ (Fin 2))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M) L ξ →
        0 < s * LinearMap.det L.toLinearMap) :
    Function.Bijective (linearNormalMap {u | ∀ i, inner ℝ (a i) u ≤ 0} hne hcomp hconv M) := by
  change Function.Bijective (coneMap a M)
  rcases exists_strict_polar_of_pointed (isClosed_polyhedral a (fun _ ↦ 0))
    (convex_polyhedral a (fun _ ↦ 0)) (fun _ ht _ hu ↦ polyhedralCone_smul a ht hu) hpointed with
    ⟨p, δ, hδ, hlower, _⟩
  have hKne0 : ∃ u ∈ pCone a, u ≠ 0 := by
    by_contra h; push Not at h; exact top_ne_bot (hspan ▸ Submodule.span_eq_bot.mpr h)
  rcases hKne0 with ⟨u₀, hu₀K, hu₀ne⟩
  set e₁ : E2 := -p; let e₂ : E2 := GameTheory.planarSkew e₁
  have he₁_pos : 0 < ‖e₁‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := hlower u₀ hu₀K; rw [h0, inner_zero_left] at this
    linarith [mul_pos hδ (norm_pos_iff.mpr hu₀ne)]
  have hskew_inner : ∀ u v : E2, inner ℝ (GameTheory.planarSkew u) v = det2 u v := fun _ _ ↦ by
    simp [det2, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  have he₁₂_orth : inner ℝ e₁ e₂ = 0 := by rw [real_inner_comm, hskew_inner, det2_self]
  have hskew_det : ∀ u : E2, det2 u (GameTheory.planarSkew u) = ‖u‖ ^ 2 := fun _ ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [det2, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one,
      Real.norm_eq_abs, sq_abs]; ring
  have hdecomp : ∀ x : E2, ‖e₁‖ ^ 2 • x = inner ℝ e₁ x • e₁ + inner ℝ e₂ x • e₂ := fun x ↦ by
    have hc := det2_cramer e₁ e₂ x
    have h1 : det2 x e₂ = inner ℝ e₁ x := by
      simp [det2, e₂, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rwa [show det2 e₁ e₂ = ‖e₁‖ ^ 2 from hskew_det e₁, h1, ← hskew_inner e₁ x] at hc
  let S : Set ℝ := {t : ℝ | e₁ + t • e₂ ∈ pCone a}
  have hS_cl : IsClosed S := (isClosed_polyhedral a (fun _ ↦ 0)).preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have hinner_e1_pos : ∀ u ∈ pCone a, u ≠ 0 → 0 < inner ℝ e₁ u := fun u hu hune ↦
    lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.mpr hune)) (hlower u hu)
  have hmemS : ∀ u ∈ pCone a, u ≠ 0 → inner ℝ e₂ u / inner ℝ e₁ u ∈ S := fun u hu hune ↦ by
    have hpos := hinner_e1_pos u hu hune
    have heq : (‖e₁‖ ^ 2 / inner ℝ e₁ u) • u = e₁ + (inner ℝ e₂ u / inner ℝ e₁ u) • e₂ := by
      rw [div_eq_inv_mul, ← smul_smul, hdecomp u, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul, div_eq_inv_mul]
    have hm := polyhedralCone_smul a (div_nonneg (sq_nonneg ‖e₁‖) hpos.le) hu; rwa [heq] at hm
  have hS_bdd : ∀ t ∈ S, |t| ≤ ‖e₁‖ / δ := fun t ht ↦ by
    have h1 : δ * ‖e₁ + t • e₂‖ ≤ ‖e₁‖ ^ 2 := by
      have h := hlower (e₁ + t • e₂) ht
      rwa [inner_add_right, real_inner_smul_right, he₁₂_orth,
        real_inner_self_eq_norm_sq, mul_zero, add_zero] at h
    have hcs := abs_real_inner_le_norm e₂ (e₁ + t • e₂)
    rw [inner_add_right, real_inner_comm e₁ e₂, he₁₂_orth, zero_add, real_inner_smul_right,
      real_inner_self_eq_norm_sq, GameTheory.norm_planarSkew, abs_mul,
      abs_of_nonneg (sq_nonneg ‖e₁‖), sq] at hcs
    have h3 : |t| * ‖e₁‖ ≤ ‖e₁ + t • e₂‖ := by nlinarith
    rw [le_div_iff₀ hδ]; nlinarith
  have hS_ba : BddAbove S := ⟨‖e₁‖ / δ, fun t ht ↦ (le_abs_self t).trans (hS_bdd t ht)⟩
  have hS_bb : BddBelow S :=
    ⟨-(‖e₁‖ / δ), fun t ht ↦ by linarith [(neg_le_abs t).trans (hS_bdd t ht)]⟩
  set t₁ := sInf S; set t₂ := sSup S
  have ht₁S : t₁ ∈ S := hS_cl.csInf_mem ⟨_, hmemS u₀ hu₀K hu₀ne⟩ hS_bb
  have ht₂S : t₂ ∈ S := hS_cl.csSup_mem ⟨_, hmemS u₀ hu₀K hu₀ne⟩ hS_ba
  have ht₁_lt_t₂ : t₁ < t₂ := (csInf_le hS_bb ht₂S).lt_of_ne fun heq ↦ by
    have hKsub : pCone a ⊆ (Submodule.span ℝ ({e₁ + t₁ • e₂} : Set E2) : Set E2) := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hpos := hinner_e1_pos u hu hu0; have htS := hmemS u hu hu0
        have ht_eq : inner ℝ e₂ u = t₁ * inner ℝ e₁ u := (div_eq_iff hpos.ne').mp
          (le_antisymm ((le_csSup hS_ba htS).trans heq.ge) (csInf_le hS_bb htS))
        have hu_eq : (inner ℝ e₁ u / ‖e₁‖ ^ 2) • (e₁ + t₁ • e₂) = u := by
          rw [div_eq_inv_mul, ← smul_smul, smul_add, smul_smul, mul_comm _ t₁, ← ht_eq,
            ← hdecomp u, smul_smul, inv_mul_cancel₀ (sq_pos_of_pos he₁_pos).ne', one_smul]
        exact hu_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hfr := Submodule.finrank_mono (hspan ▸ Submodule.span_le.mpr hKsub)
    rw [finrank_top, finrank_euclideanSpace_fin] at hfr
    have hne' : e₁ + t₁ • e₂ ≠ 0 := fun h0 ↦ by
      have := congrArg (inner ℝ e₁) h0
      rw [inner_add_right, real_inner_smul_right, he₁₂_orth, real_inner_self_eq_norm_sq,
        inner_zero_right] at this; nlinarith [sq_pos_of_pos he₁_pos]
    rw [finrank_span_singleton hne'] at hfr; omega
  let r₁ : E2 := e₁ + t₁ • e₂; let r₂ : E2 := e₁ + t₂ • e₂
  let n₁ : E2 := -GameTheory.planarSkew r₁; let n₂ : E2 := GameTheory.planarSkew r₂
  have hr12_pos : 0 < det2 r₁ r₂ := by
    rw [show det2 r₁ r₂ = (t₂ - t₁) * det2 e₁ e₂ by simp [r₁, r₂, det2]; ring, hskew_det e₁]
    exact mul_pos (sub_pos.mpr ht₁_lt_t₂) (sq_pos_of_pos he₁_pos)
  have hr1_ne : r₁ ≠ 0 :=
    fun h0 ↦ by rw [h0, det2, PiLp.zero_apply] at hr12_pos; norm_num at hr12_pos
  have hr2_ne : r₂ ≠ 0 :=
    fun h0 ↦ by rw [h0, det2, PiLp.zero_apply] at hr12_pos; norm_num at hr12_pos
  have hdet_r2n2 : 0 < det2 r₂ n₂ := by
    rw [show n₂ = GameTheory.planarSkew r₂ from rfl, hskew_det]; positivity
  have hdet_n2n1 : 0 < det2 n₂ n₁ := by
    rwa [show det2 n₂ n₁ = det2 r₁ r₂ by
      simp [det2, n₁, n₂, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]; ring]
  have hdet_n1r1 : 0 < det2 n₁ r₁ := by
    rw [show det2 n₁ r₁ = det2 r₁ (GameTheory.planarSkew r₁) by
      simp [det2, n₁, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one]; ring,
      hskew_det]; positivity
  have hK_eq : pCone a = cone2 r₁ r₂ := by
    ext u; rw [mem_cone2_iff hr12_pos]; constructor
    · intro hu; by_cases hu0 : u = 0
      · simp [hu0, det2]
      · have hpos := hinner_e1_pos u hu hu0; have htS := hmemS u hu hu0
        have hdet_r : ∀ t : ℝ, det2 (e₁ + t • e₂) u = inner ℝ e₂ u - t * inner ℝ e₁ u := fun t ↦ by
          simp [det2, e₂, GameTheory.planarSkew_apply_zero, GameTheory.planarSkew_apply_one,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
        rw [hdet_r t₁, hdet_r t₂]
        exact ⟨by linarith [(le_div_iff₀ hpos).mp (csInf_le hS_bb htS)],
          by linarith [(div_le_iff₀ hpos).mp (le_csSup hS_ba htS)]⟩
    · intro h; rcases (mem_cone2_iff hr12_pos).mpr h with ⟨α, β, hα, hβ, rfl⟩
      intro i; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_nonpos_of_nonneg_of_nonpos hα (ht₁S i),
        mul_nonpos_of_nonneg_of_nonpos hβ (ht₂S i)]
  have hn1_le : ∀ y ∈ pCone a, inner ℝ n₁ y ≤ 0 := fun y hy ↦ by
    rw [hK_eq, mem_cone2_iff hr12_pos] at hy
    rw [show inner ℝ n₁ y = -det2 r₁ y by rw [inner_neg_left, hskew_inner]]; linarith [hy.1]
  have hn2_le : ∀ y ∈ pCone a, inner ℝ n₂ y ≤ 0 := fun y hy ↦ by
    rw [hK_eq, mem_cone2_iff hr12_pos] at hy; rw [hskew_inner]; exact hy.2
  have mkRayMap : ∀ (u n : E2), u ∈ pCone a → u ≠ 0 → inner ℝ n u = 0 →
      (∀ y ∈ pCone a, inner ℝ n y ≤ 0) → ∃ T : E2 →L[ℝ] E2, T u = M u ∧ T n = n ∧
        (∀ x ∈ cone2 u n, coneMap a M x = T x) ∧ (∀ x ∈ cone2 n u, coneMap a M x = T x) :=
    fun u n hu hune hnu hny ↦ by
    let T : E2 →L[ℝ] E2 :=
      (‖u‖ ^ 2)⁻¹ • (innerSL ℝ u).smulRight (M u - u) + ContinuousLinearMap.id ℝ E2
    have hTu : T u = M u := by
      simp only [T, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
        real_inner_self_eq_norm_sq, smul_smul,
        inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hune)).ne', one_smul]; abel
    have hTn : T n = n := by
      simp only [T, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply]
      rw [real_inner_comm, hnu, zero_smul, smul_zero, zero_add]
    have hEq : ∀ x ∈ cone2 u n, coneMap a M x = T x := by
      rintro x ⟨α, β, hα, hβ, rfl⟩
      have hpr : coneProj a (α • u + β • n) = α • u := by
        symm; rw [eq_coneProj_iff]; refine ⟨polyhedralCone_smul a hα hu, fun y hy ↦ ?_⟩
        rw [show α • u + β • n - α • u = β • n by abel, real_inner_smul_left, inner_sub_right,
          real_inner_smul_right, hnu, mul_zero, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hβ (hny y hy)
      rw [coneMap_eq, hpr, map_add, map_smul, map_smul, map_smul, hTu, hTn]; abel
    exact ⟨T, hTu, hTn, hEq, fun x ⟨α, β, hα, hβ, hx⟩ ↦ hEq x ⟨β, α, hβ, hα, by rw [hx, add_comm]⟩⟩
  rcases mkRayMap r₂ n₂ ht₂S hr2_ne (by rw [hskew_inner, det2_self]) hn2_le with ⟨M₂, hM₂r, hM₂n,
    hF2, _⟩
  rcases mkRayMap r₁ n₁ ht₁S hr1_ne (by rw [inner_neg_left, hskew_inner, det2_self,
    neg_zero]) hn1_le
    with ⟨M₄, hM₄r, hM₄n, _, hF4⟩
  have hF1 : ∀ x ∈ cone2 r₁ r₂, coneMap a M x = M x := fun x hx ↦ by
    have hpr : coneProj a x = x := by
      symm; rw [eq_coneProj_iff]; exact ⟨hK_eq ▸ hx, fun _ _ ↦ by simp⟩
    rw [coneMap_eq, hpr]; abel
  have hF3 : ∀ x ∈ cone2 n₂ n₁, coneMap a M x = ContinuousLinearMap.id ℝ E2 x := by
    rintro x ⟨α, β, hα, hβ, rfl⟩
    have hpr : coneProj a (α • n₂ + β • n₁) = 0 := by
      symm; rw [eq_coneProj_iff]; refine ⟨fun _ ↦ by simp, fun y hy ↦ ?_⟩
      rw [sub_zero, sub_zero, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα (hn2_le y hy))
        (mul_nonpos_of_nonneg_of_nonpos hβ (hn1_le y hy))
    rw [coneMap_eq, hpr]; simp
  have hdet_sec : ∀ (v w : E2) (T : E2 →L[ℝ] E2), 0 < det2 v w →
      (∀ x ∈ cone2 v w, coneMap a M x = T x) → 0 < s * LinearMap.det T.toLinearMap :=
    fun v w T hvw hFT ↦ by
      have hc : ∀ u : E2, Continuous fun x : E2 ↦ det2 u x := fun _ ↦
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous).sub
          (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous)
      exact hcoh (v + w) T (T.hasFDerivAt.congr_of_eventuallyEq (Filter.eventually_of_mem
        (((isOpen_lt continuous_const (hc v)).inter (isOpen_lt (hc w) continuous_const)).mem_nhds
          ⟨show 0 < det2 v (v + w) by rw [det2_add_right, det2_self, zero_add]; exact hvw,
           show det2 w (v + w) < 0 by
            rw [det2_add_right, det2_self, add_zero, det2_antisymm w v]; linarith⟩)
        fun x hx ↦ hFT x ((mem_cone2_iff hvw).mpr ⟨hx.1.le, hx.2.le⟩)))
  have hs1 : s = 1 := by
    have h3 := hdet_sec n₂ n₁ (ContinuousLinearMap.id ℝ E2) hdet_n2n1 hF3
    rw [show (ContinuousLinearMap.id ℝ E2).toLinearMap = LinearMap.id from rfl,
      LinearMap.det_id, mul_one] at h3
    rcases hs with rfl | rfl <;> linarith
  subst hs1
  have hdetM : 0 < LinearMap.det M.toLinearMap := by simpa using hdet_sec r₁ r₂ M hr12_pos hF1
  have hdetM2 : 0 < LinearMap.det M₂.toLinearMap := by simpa using hdet_sec r₂ n₂ M₂ hdet_r2n2 hF2
  have hdetM4 : 0 < LinearMap.det M₄.toLinearMap := by simpa using hdet_sec n₁ r₁ M₄ hdet_n1r1 hF4
  refine bijective_of_four_cones (v := ![r₁, r₂, n₂, n₁]) (u := ![M r₁, M r₂, n₂, n₁])
    (T := ![M, M₂, ContinuousLinearMap.id ℝ E2, M₄]) ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i
    · change 0 < det2 (M r₁) (M r₂); rw [det2_map_clm]; exact mul_pos hdetM hr12_pos
    · change 0 < det2 (M r₂) n₂; rw [← hM₂r, ← hM₂n, det2_map_clm]; exact mul_pos hdetM2 hdet_r2n2
    · exact hdet_n2n1
    · change 0 < det2 n₁ (M r₁); rw [← hM₄n, ← hM₄r, det2_map_clm]; exact mul_pos hdetM4 hdet_n1r1
  · intro i; fin_cases i <;> simp [hM₂r, hM₄n]
  · intro i; fin_cases i <;> simp [hM₂n, hM₄r]
  · intro i; fin_cases i; exacts [hF1, hF2, hF3, hF4]

end PlanarGeometry
end Papers.arxiv_2604_20988
