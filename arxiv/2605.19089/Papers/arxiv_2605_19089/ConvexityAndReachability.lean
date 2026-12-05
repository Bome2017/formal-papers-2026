module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19089.BellmanReachability
public import PaperLib.Geometry.Convex.Zonotope
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Topology.Algebra.ContinuousAffineMap
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polytopic Backward Reachable Sets, Minkowski–Weyl Equivalence & Necessity Witness

Builds on `Papers.arxiv_2605_19089.BellmanReachability` (Sections 1–4: forward propagation,
parametric infimal convexity, Lemma 1 reachability/value-function convexity, and Bellman
optimality) to formalize the polytopic reachability claims of Lemma 1
(`lemma:convexity_reachset_valfunc`, `document.tex:421-423`) and its `v2` unit-disk necessity
witness (`arXiv:2605.19089v2`, `2026-10-30`) under standard Lean axioms:

- **Minkowski–Weyl polytopic/polyhedral characterization**:
  `isPolytope_of_isCompact_isConvexPolyhedron`, `isConvexPolyhedron_of_isPolytope`,
  `isPolytope_iff_nonempty_isCompact_isConvexPolyhedron`,
  `isConvexPolyhedron_iff_exists_strongDual_halfspace`, and `isPolytope_extremePoints_finite`.
- **Lemma 1 polytopic reachable sets**: `isPolytope_backwardReachableSet_of_affine` and
  `isCompactPolyhedron_backwardReachableSet_of_affine`.
- **Lemma 1 necessity witness**:
  `exists_copp_affine_stage_mix_not_isPolytope_backwardReachableSet`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2605_19089

/-! ### Minkowski–Weyl Equivalence & Polytope Halfspace Representation -/

section MinkowskiWeyl

private def affineToStrongDual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →ᴬ[ℝ] ℝ) : StrongDual ℝ E where
  toLinearMap := g.linear
  cont := by
    change Continuous (g.linear : E → ℝ)
    rw [show (g.linear : E → ℝ) = fun x ↦ g x - g 0 from funext fun x ↦ by
      simpa using g.toAffineMap.linear_apply_vsub x 0]
    exact g.continuous.sub continuous_const

private def strongDualSubConst {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (l : StrongDual ℝ E) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := l x - c
  linear := l.toLinearMap
  map_vadd' p v := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := l.continuous.sub continuous_const

private lemma eq_zero_of_ray_mem_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hb : Bornology.IsBounded P) {x₀ v : E}
    (hray : ∀ t : ℝ, 0 < t → x₀ + t • v ∈ P) : v = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hb
  by_contra hv0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖
  have htp : 0 < t := div_pos (by positivity) hvp
  have hbd : ‖x₀ + t • v‖ ≤ R := by simpa [dist_zero_right] using hR (hray t htp)
  have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • v) x₀
  have htv : ‖t • v‖ = max R 0 + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
  linarith [le_max_left R 0]

/-- A subset `P` of a real normed space is a convex polyhedron (`TauCeti.IsConvexPolyhedron`) iff
it is a finite intersection of closed half-spaces `{x | l i x ≤ c i}` for `l i : StrongDual ℝ E`.
-/
theorem isConvexPolyhedron_iff_exists_strongDual_halfspace {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} :
    TauCeti.IsConvexPolyhedron P ↔
      ∃ (r : ℕ) (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ), P = ⋂ i, { x | l i x ≤ c i } := by
  rw [TauCeti.isConvexPolyhedron_iff]
  refine ⟨fun ⟨r, g, h⟩ ↦ ⟨r, fun i ↦ affineToStrongDual (g i), fun i ↦ -(g i 0), by
      subst h; ext x
      simp only [mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun i ↦ ?_
      rw [show (affineToStrongDual (g i)) x = g i x - g i 0 from by
        simpa [affineToStrongDual] using (g i).toAffineMap.linear_apply_vsub x 0]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩,
    fun ⟨r, l, c, h⟩ ↦ ⟨r, fun i ↦ strongDualSubConst (l i) (c i), by
      subst h; ext x
      simp only [mem_iInter, mem_ofPred_eq]
      exact forall_congr' fun i ↦ sub_nonpos.symm⟩⟩

/-- Every convex polytope has finitely many extreme points. -/
theorem isPolytope_extremePoints_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨S, rfl⟩ := hP; exact S.finite_toSet.subset extremePoints_convexHull_subset

/-- **Minkowski–Weyl (H-to-V)**: in a finite-dimensional real normed space, every nonempty compact
convex polyhedron is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_of_isCompact_isConvexPolyhedron {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
    (hne : P.Nonempty) (hcomp : IsCompact P) (hpoly : TauCeti.IsConvexPolyhedron P) :
    Convex.IsPolytope P := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, l, c, hPeq⟩ := isConvexPolyhedron_iff_exists_strongDual_halfspace.mp hpoly
  let φ : Fin r → Module.Dual ℝ (E × ℝ) := fun i ↦
    c i • LinearMap.snd ℝ E ℝ - (l i).toLinearMap.comp (LinearMap.fst ℝ E ℝ)
  let F : Finset (Module.Dual ℝ (E × ℝ)) := insert (LinearMap.snd ℝ E ℝ) (Finset.univ.image φ)
  let C : PointedCone ℝ (E × ℝ) := PointedCone.dual LinearMap.id (F : Set _)
  have hmemC (p : E × ℝ) : p ∈ C ↔ 0 ≤ p.2 ∧ ∀ i : Fin r, l i p.1 ≤ c i * p.2 := by
    simp only [C, PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, F, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨h (Or.inl rfl), fun i ↦ by
        simpa [φ, smul_eq_mul, sub_nonneg] using h (Or.inr ⟨i, rfl⟩)⟩,
      fun ⟨hp2, hli⟩ f hf ↦ by
        rcases hf with rfl | ⟨i, rfl⟩
        · exact hp2
        · simpa [φ, smul_eq_mul, sub_nonneg] using hli i⟩
  obtain ⟨G, hG⟩ := (PointedCone.fg_iff_dualFG (C := C)).mpr
    (PointedCone.DualFG.dual_of_finset LinearMap.id F)
  have hrec (v : E) (hv : (v, (0 : ℝ)) ∈ C) : v = 0 :=
    eq_zero_of_ray_mem_isBounded hcomp.isBounded (x₀ := x₀) fun t ht ↦ by
      rw [hPeq, mem_iInter]; intro i
      have hx₀i : l i x₀ ≤ c i := by rw [hPeq, mem_iInter] at hx₀; exact hx₀ i
      have hlvi : l i v ≤ 0 := by simpa using ((hmemC (v, 0)).mp hv).2 i
      simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hlvi]
  let S : Finset E := (G.filter (fun g ↦ 0 < g.2)).image (fun g ↦ g.2⁻¹ • g.1)
  refine ⟨S, Subset.antisymm (convexHull_min (fun x hx ↦ ?_) hpoly.convex) fun x hx ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hgC : g ∈ C := hG ▸ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_filter.mp hg).1)
    rw [hPeq, mem_iInter]; intro i
    simp only [mem_ofPred_eq, map_smul, smul_eq_mul]
    rw [inv_mul_le_iff₀ (Finset.mem_filter.mp hg).2]
    simpa [mul_comm] using ((hmemC g).mp hgC).2 i
  · obtain ⟨w, hsupp, hw_nn, hsum⟩ := PointedCone.mem_hull_set.mp (hG.symm ▸ (hmemC (x, 1)).mpr
      ⟨zero_le_one, fun i ↦ by rw [hPeq, mem_iInter] at hx; simpa using hx i⟩)
    let T : Finset (E × ℝ) := w.support.filter (fun g ↦ 0 < g.2)
    have hsumT : ∑ g ∈ T, w g • g = (x, (1 : ℝ)) := by
      rw [← hsum, Finsupp.sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hgT ↦ ?_
      have hg2 : g.2 = 0 := not_ne_iff.mp fun hne0 ↦ hgT (Finset.mem_filter.mpr
        ⟨hg, lt_of_le_of_ne ((hmemC g).mp (hG ▸ Submodule.subset_span (hsupp hg))).1 hne0.symm⟩)
      have hg0 : g = 0 := Prod.ext (hrec g.1 (by
        rw [← hg2]; exact hG ▸ Submodule.subset_span (hsupp hg))) hg2
      rw [hg0, smul_zero]
    rw [show x = ∑ g ∈ T, (w g * g.2) • (g.2⁻¹ • g.1) from by
      rw [← (by simpa [Prod.fst_sum] using congrArg Prod.fst hsumT : ∑ g ∈ T, w g • g.1 = x)]
      exact Finset.sum_congr rfl fun g hg ↦ by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Finset.mem_filter.mp hg).2.ne', mul_one]]
    exact (convex_convexHull ℝ (S : Set E)).sum_mem
      (fun g hg ↦ mul_nonneg (hw_nn g) (Finset.mem_filter.mp hg).2.le)
      (by simpa [Prod.snd_sum, smul_eq_mul] using congrArg Prod.snd hsumT) fun g hg ↦
      subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hsupp (Finset.mem_filter.mp hg).1),
          (Finset.mem_filter.mp hg).2⟩, rfl⟩))

/-- **Minkowski–Weyl (V-to-H)**: in a finite-dimensional real normed space, every convex polytope
is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_of_isPolytope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) :
    TauCeti.IsConvexPolyhedron P := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let T : Finset (E × ℝ) := S.image (fun s ↦ (s, (1 : ℝ)))
  let C : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (T : Set (E × ℝ))
  obtain ⟨F, hF⟩ := (PointedCone.fg_iff_dualFG (C := C)).mp (Submodule.fg_span T.finite_toSet)
  have hmem_iff (x : E) : x ∈ convexHull ℝ (S : Set E) ↔ (x, (1 : ℝ)) ∈ C := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hx
      rw [← (Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum, smul_eq_mul] using hw_sum) :
        ∑ s ∈ S, w s • (s, (1 : ℝ)) = (∑ s ∈ S, w s • s, (1 : ℝ)))]
      exact C.sum_mem fun s hs ↦ PointedCone.smul_mem C (hw_nn s hs)
        (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs)))
    · obtain ⟨w, hsupp, hw_nn, hsum⟩ := PointedCone.mem_hull_set.mp hx
      have hsum_eq : ∑ p ∈ w.support, w p * p.2 = ∑ p ∈ w.support, w p :=
        Finset.sum_congr rfl fun p hp ↦ by
          obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hp))
          rw [congrArg Prod.snd hs.symm, mul_one]
      rw [← (by simpa [Finsupp.sum, Prod.fst_sum] using congrArg Prod.fst hsum :
        ∑ p ∈ w.support, w p • p.1 = x)]
      refine (convex_convexHull ℝ (S : Set E)).sum_mem (fun p _ ↦ hw_nn p)
        (by simpa [Finsupp.sum, Prod.snd_sum, smul_eq_mul, hsum_eq] using congrArg Prod.snd hsum)
        fun p hp ↦ ?_
      obtain ⟨s, hsS, hsp⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hp))
      rw [show p.1 = s from congrArg Prod.fst hsp.symm]
      exact subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr hsS)
  rw [show convexHull ℝ (S : Set E) = {x : E | ∀ φ : F, strongDualSubConst
      (-(φ.1.comp (LinearMap.inl ℝ E ℝ))).toContinuousLinearMap (φ.1 (0, 1)) x ≤ 0} from by
    ext x; rw [hmem_iff, ← hF]
    simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, mem_ofPred_eq]
    have hdec (φ : Module.Dual ℝ (E × ℝ)) : φ (x, (1 : ℝ)) = φ (x, 0) + φ (0, 1) := by
      rw [← map_add]; simp
    exact ⟨fun hx ⟨φ, hφ⟩ ↦ by
        have h0 := hx hφ; rw [hdec] at h0; change -(φ (x, 0)) - φ (0, 1) ≤ 0; linarith,
      fun hx φ hφ ↦ by have h0 : -(φ (x, 0)) - φ (0, 1) ≤ 0 := hx ⟨φ, hφ⟩; rw [hdec]; linarith⟩]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- **Minkowski–Weyl equivalence**: in a finite-dimensional real normed space, `P` is a nonempty
convex polytope if and only if it is nonempty, compact, and a convex polyhedron. -/
theorem isPolytope_iff_nonempty_isCompact_isConvexPolyhedron {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} :
    (P.Nonempty ∧ Convex.IsPolytope P) ↔ P.Nonempty ∧ IsCompact P ∧ TauCeti.IsConvexPolyhedron P :=
  ⟨fun ⟨hne, hpoly⟩ ↦ ⟨hne, hpoly.isCompact, isConvexPolyhedron_of_isPolytope hpoly⟩,
   fun ⟨hne, hcomp, hpoly⟩ ↦ ⟨hne, isPolytope_of_isCompact_isConvexPolyhedron hne hcomp hpoly⟩⟩

end MinkowskiWeyl

/-! ### 5. Polytopic Backward Reachable Sets & Necessity Witness -/

section PolytopicReachableSet

private lemma isConvexPolyhedron_iInter {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] {S : ι → Set E} (hS : ∀ i, TauCeti.IsConvexPolyhedron (S i)) :
    TauCeti.IsConvexPolyhedron (⋂ i : ι, S i) := by
  classical
  cases nonempty_fintype ι
  rw [show (⋂ i : ι, S i) = ⋂ i ∈ (Finset.univ : Finset ι), S i by simp]
  refine Finset.induction_on Finset.univ (by simpa using TauCeti.isConvexPolyhedron_univ (E := E))
    fun a s _ ih ↦ ?_
  rw [Finset.set_biInter_insert]; exact (hS a).inter ih

private lemma isConvexPolyhedron_ker_dual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (l : E →L[ℝ] ℝ) : TauCeti.IsConvexPolyhedron { z : E | l z = 0 } := by
  have heq : { z : E | l z = 0 } =
      { z : E | l.toContinuousAffineMap z ≤ 0 } ∩ { z : E | (-l).toContinuousAffineMap z ≤ 0 } := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, ContinuousLinearMap.coe_toContinuousAffineMap,
      neg_apply]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [heq]
  exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)

private def euclidCoordCLM (d : ℕ) (m : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ v.ofLp m, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma isConvexPolyhedron_ker_euclid {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} (L : E →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    TauCeti.IsConvexPolyhedron { z : E | L z = 0 } := by
  have heq : { z : E | L z = 0 } =
      ⋂ m : Fin d, { z : E | ((euclidCoordCLM d m).comp L) z = 0 } := by
    ext z; simp only [mem_ofPred_eq, mem_iInter, ContinuousLinearMap.comp_apply]
    exact ⟨fun h m ↦ by simp [h, euclidCoordCLM], fun h ↦ by ext m; exact h m⟩
  rw [heq]; exact isConvexPolyhedron_iInter fun _ ↦ isConvexPolyhedron_ker_dual _

private lemma isConvexPolyhedron_imp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Prop) {S : Set E} (hS : TauCeti.IsConvexPolyhedron S) :
    TauCeti.IsConvexPolyhedron { z : E | Q → z ∈ S } := by
  by_cases hQ : Q <;> simp [hQ, hS, TauCeti.isConvexPolyhedron_univ]

private lemma isConvexPolyhedron_tailFeasibleSet_of_affine {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    {P : OppProgram d N ιf ιh}
    (hstate_aff : ∀ (k : Fin N) (i : ιf k),
      ∃ g : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x)
    (hmix_aff : ∀ (k : Fin N) (j : ιh k),
      ∃ g : (EuclideanSpace ℝ (Fin d) × ℝ) →ᴬ[ℝ] ℝ, ∀ x u, P.mixCon k x u j = g (x, u))
    (hterm_poly : TauCeti.IsConvexPolyhedron P.termSet) (k : Fin (N + 1)) :
    TauCeti.IsConvexPolyhedron (P.tailFeasibleSet k) := by
  have hdyn : TauCeti.IsConvexPolyhedron
      { z : JointTrajSpace d N | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
        jointTrajState z j.succ =
          P.dynMat j (jointTrajState z j.castSucc) + jointTrajControl z j • P.dynVec j } := by
    have heq : { z : JointTrajSpace d N | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
        jointTrajState z j.succ =
          P.dynMat j (jointTrajState z j.castSucc) + jointTrajControl z j • P.dynVec j } =
      ⋂ j : Fin N, { z : JointTrajSpace d N | (k : ℕ) ≤ (j : ℕ) →
        (jointTrajStateCLM d N j.succ - (P.dynMat j).comp (jointTrajStateCLM d N j.castSucc) -
          ContinuousLinearMap.smulRight (jointTrajControlCLM d N j) (P.dynVec j)) z = 0 } := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, jointTrajStateCLM_apply, jointTrajControlCLM_apply]
      exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by rw [sub_sub, sub_eq_zero]
    rw [heq]
    exact isConvexPolyhedron_iInter fun _ ↦
      isConvexPolyhedron_imp _ (isConvexPolyhedron_ker_euclid _)
  have hstate : TauCeti.IsConvexPolyhedron { z : JointTrajSpace d N |
      ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
        ∀ i : ιf j, P.stateCon j (jointTrajState z j.castSucc) i ≤ 0 } := by
    choose gf hgf using hstate_aff
    have heq : { z : JointTrajSpace d N | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
        ∀ i : ιf j, P.stateCon j (jointTrajState z j.castSucc) i ≤ 0 } =
      ⋂ j : Fin N, { z : JointTrajSpace d N | (k : ℕ) ≤ (j : ℕ) →
        z ∈ { w | ∀ i : ιf j,
          ((gf j i).comp (jointTrajStateCLM d N j.castSucc).toContinuousAffineMap) w ≤ 0 } } := by
      ext z; simp [hgf]
    rw [heq]
    exact isConvexPolyhedron_iInter fun _ ↦
      isConvexPolyhedron_imp _ (TauCeti.isConvexPolyhedron_setOf_forall _)
  have hmix : TauCeti.IsConvexPolyhedron { z : JointTrajSpace d N |
      ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
        ∀ m : ιh j, P.mixCon j (jointTrajState z j.castSucc) (jointTrajControl z j) m ≤ 0 } := by
    choose gh hgh using hmix_aff
    have heq : { z : JointTrajSpace d N | ∀ j : Fin N, (k : ℕ) ≤ (j : ℕ) →
        ∀ m : ιh j, P.mixCon j (jointTrajState z j.castSucc) (jointTrajControl z j) m ≤ 0 } =
      ⋂ j : Fin N, { z : JointTrajSpace d N | (k : ℕ) ≤ (j : ℕ) →
        z ∈ { w | ∀ m : ιh j, ((gh j m).comp
          ((jointTrajStateCLM d N j.castSucc).prod
            (jointTrajControlCLM d N j)).toContinuousAffineMap) w ≤ 0 } } := by
      ext z; simp [hgh]
    rw [heq]
    exact isConvexPolyhedron_iInter fun _ ↦
      isConvexPolyhedron_imp _ (TauCeti.isConvexPolyhedron_setOf_forall _)
  have hterm : TauCeti.IsConvexPolyhedron
      { z : JointTrajSpace d N | jointTrajState z (Fin.last N) ∈ P.termSet } := by
    rw [show { z : JointTrajSpace d N | jointTrajState z (Fin.last N) ∈ P.termSet } =
      (jointTrajStateCLM d N (Fin.last N)).toContinuousAffineMap ⁻¹' P.termSet by ext z; simp]
    exact hterm_poly.preimage _
  have hpad : TauCeti.IsConvexPolyhedron { z : JointTrajSpace d N |
      ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
        jointTrajState z j.castSucc = 0 ∧ jointTrajControl z j = 0 } := by
    rw [show { z : JointTrajSpace d N | ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
        jointTrajState z j.castSucc = 0 ∧ jointTrajControl z j = 0 } =
      ⋂ j : Fin N, { z : JointTrajSpace d N | (j : ℕ) < (k : ℕ) →
        z ∈ { w | jointTrajStateCLM d N j.castSucc w = 0 } ∩
          { w | jointTrajControlCLM d N j w = 0 } } by ext z; simp]
    exact isConvexPolyhedron_iInter fun _ ↦ isConvexPolyhedron_imp _
      ((isConvexPolyhedron_ker_euclid _).inter (isConvexPolyhedron_ker_dual _))
  rw [tailFeasibleSet_eq_inter P k]
  exact (((hdyn.inter hstate).inter hmix).inter hterm).inter hpad

/-- **Lemma 1 (polytopic reachable sets, `lemma:convexity_reachset_valfunc`,
`document.tex:421-423`)**: in COPP with finitely many affine stage state and mixed constraints and
polyhedral terminal set `P.termSet`, every stage backward reachable set `P.backwardReachableSet k`
is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_backwardReachableSet_of_affine {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hstate_aff : ∀ (k : Fin N) (i : ιf k),
      ∃ g : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x)
    (hmix_aff : ∀ (k : Fin N) (j : ιh k),
      ∃ g : (EuclideanSpace ℝ (Fin d) × ℝ) →ᴬ[ℝ] ℝ, ∀ x u, P.mixCon k x u j = g (x, u))
    (hterm_poly : TauCeti.IsConvexPolyhedron P.termSet) (k : Fin (N + 1)) :
    Convex.IsPolytope (P.backwardReachableSet k) := by
  have hne_tail : (P.tailFeasibleSet k).Nonempty := by
    rcases backwardReachableSet_nonempty hcopp k with ⟨z, hz⟩
    rcases P.mem_backwardReachableSet_iff.1 hz with ⟨x, u, _, htail⟩
    rcases lift_to_tailFeasibleSet htail with ⟨w, hw, _, _⟩
    exact ⟨w, hw⟩
  have hpoly_tail : Convex.IsPolytope (P.tailFeasibleSet k) :=
    isPolytope_of_isCompact_isConvexPolyhedron hne_tail
      (isCompact_tailFeasibleSet hcopp.toHasSmoothCompactAssumptions k)
      (isConvexPolyhedron_tailFeasibleSet_of_affine hstate_aff hmix_aff hterm_poly k)
  rw [backwardReachableSet_eq_image_tailFeasibleSet P k]
  exact hpoly_tail.image_linearMap (jointTrajStateCLM d N k).toLinearMap

/-- **Lemma 1 (compact polyhedron reachable sets)**: under the hypotheses of
`isPolytope_backwardReachableSet_of_affine`, `P.backwardReachableSet k` is nonempty, compact, and
a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isCompactPolyhedron_backwardReachableSet_of_affine {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} [∀ k, Finite (ιf k)] [∀ k, Finite (ιh k)]
    {P : OppProgram d N ιf ιh} (hcopp : IsCOPP P)
    (hstate_aff : ∀ (k : Fin N) (i : ιf k),
      ∃ g : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x)
    (hmix_aff : ∀ (k : Fin N) (j : ιh k),
      ∃ g : (EuclideanSpace ℝ (Fin d) × ℝ) →ᴬ[ℝ] ℝ, ∀ x u, P.mixCon k x u j = g (x, u))
    (hterm_poly : TauCeti.IsConvexPolyhedron P.termSet) (k : Fin (N + 1)) :
    (P.backwardReachableSet k).Nonempty ∧ IsCompact (P.backwardReachableSet k) ∧
      TauCeti.IsConvexPolyhedron (P.backwardReachableSet k) :=
  (isPolytope_iff_nonempty_isCompact_isConvexPolyhedron.1
    ⟨backwardReachableSet_nonempty hcopp k,
      isPolytope_backwardReachableSet_of_affine hcopp hstate_aff hmix_aff hterm_poly k⟩)

private lemma convexOn_sq_real : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * t₁ ^ 2 + b * t₂ ^ 2 - (a * t₁ + b * t₂) ^ 2 = a * b * (t₁ - t₂) ^ 2 := by
    calc a * t₁ ^ 2 + b * t₂ ^ 2 - (a * t₁ + b * t₂) ^ 2
        = (a + b) * (a * t₁ ^ 2 + b * t₂ ^ 2) - (a * t₁ + b * t₂) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (t₁ - t₂) ^ 2 := by ring
  nlinarith [sq_nonneg (t₁ - t₂), mul_nonneg ha hb]

private lemma convexOn_continuousAffineMap {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E →ᴬ[ℝ] ℝ) : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hb' : 1 - a = b := by linarith
  have hcomb : a • x + b • y = AffineMap.lineMap y x a := by
    rw [AffineMap.lineMap_apply_module, hb', add_comm]
  have hlin : g.toAffineMap (AffineMap.lineMap y x a) = AffineMap.lineMap (g y) (g x) a :=
    g.toAffineMap.apply_lineMap y x a
  change g.toAffineMap (a • x + b • y) ≤ a • g x + b • g y
  rw [hcomb, hlin, AffineMap.lineMap_apply_module, hb']
  simp only [smul_eq_mul]; linarith

private lemma mem_extremePoints_closedBall_of_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    v ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨by simp [hv], fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hcomb⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx₁ hx₂
  have hcs₁ : ⟪x₁, v⟫_ℝ ≤ 1 := (real_inner_le_norm x₁ v).trans (by rw [hv, mul_one]; exact hx₁)
  have hcs₂ : ⟪x₂, v⟫_ℝ ≤ 1 := (real_inner_le_norm x₂ v).trans (by rw [hv, mul_one]; exact hx₂)
  have hsum_inner : a * ⟪x₁, v⟫_ℝ + b * ⟪x₂, v⟫_ℝ = 1 := by
    calc a * ⟪x₁, v⟫_ℝ + b * ⟪x₂, v⟫_ℝ
        = ⟪a • x₁ + b • x₂, v⟫_ℝ := by
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = 1 := by rw [hcomb, real_inner_self_eq_norm_sq, hv, one_pow]
  have heq_v : ∀ {w : E}, ‖w‖ ≤ 1 → ⟪w, v⟫_ℝ ≤ 1 → 1 ≤ ⟪w, v⟫_ℝ → w = v :=
    fun {w} hw hle hge ↦ by
      have hsq : ‖w - v‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, le_antisymm hle hge, hv]; nlinarith [norm_nonneg w, hw]
      exact sub_eq_zero.1 (norm_eq_zero.1
        (le_antisymm (by nlinarith [norm_nonneg (w - v)]) (norm_nonneg _)))
  refine ⟨heq_v hx₁ hcs₁ (by by_contra hlt; linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hlt) ha,
    mul_le_mul_of_nonneg_left hcs₂ hb.le]),
    heq_v hx₂ hcs₂ (by by_contra hlt; linarith [mul_le_mul_of_nonneg_left hcs₁ ha.le,
      mul_lt_mul_of_pos_left (lt_of_not_ge hlt) hb])⟩

private lemma not_isPolytope_closedBall_fin_two :
    ¬ Convex.IsPolytope (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro hpoly
  let circlePt : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    WithLp.toLp 2 ![(1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2), 2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)]
  have hinj : Function.Injective circlePt := fun m n hmn ↦ by
    have h0 : (circlePt m).ofLp 0 = (circlePt n).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) hmn
    simp only [circlePt, Matrix.cons_val_zero] at h0
    have hm_pos : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
    have hn_pos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    rw [div_eq_div_iff hm_pos.ne' hn_pos.ne'] at h0
    have hsq : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      have hid : (1 - (m : ℝ) ^ 2) * (1 + (n : ℝ) ^ 2) -
          (1 - (n : ℝ) ^ 2) * (1 + (m : ℝ) ^ 2) = 2 * ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) := by ring
      linarith
    exact Nat.cast_injective (R := ℝ)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n])
  have hrange_sub : Set.range circlePt ⊆
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).extremePoints ℝ := by
    rintro _ ⟨n, rfl⟩
    refine mem_extremePoints_closedBall_of_norm_eq_one ?_
    have hn_pos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    have hnsq : ‖circlePt n‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [circlePt, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      field_simp [hn_pos.ne']; ring
    nlinarith [norm_nonneg (circlePt n)]
  exact (Set.infinite_range_of_injective hinj)
    ((isPolytope_extremePoints_finite hpoly).subset hrange_sub)

private def diskCounterexampleStateCon (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ
  | 0 => x.ofLp 0 - 4 | 1 => -x.ofLp 0 - 4 | 2 => x.ofLp 1 - 4 | 3 => -x.ofLp 1 - 4

private def diskCounterexampleMixCon (u : ℝ) : Fin 2 → ℝ
  | 0 => u - 1 | 1 => -u - 1

private lemma exists_affine_diskCounterexampleStateCon (i : Fin 4) :
    ∃ g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ, ∀ x, diskCounterexampleStateCon x i = g x := by
  let c0 := (euclidCoordCLM 2 0).toContinuousAffineMap
  let c1 := (euclidCoordCLM 2 1).toContinuousAffineMap
  let k4 := ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (4 : ℝ)
  fin_cases i <;> [exact ⟨c0 - k4, fun _ ↦ rfl⟩; exact ⟨-c0 - k4, fun _ ↦ rfl⟩;
    exact ⟨c1 - k4, fun _ ↦ rfl⟩; exact ⟨-c1 - k4, fun _ ↦ rfl⟩]

private lemma exists_affine_diskCounterexampleMixCon (j : Fin 2) :
    ∃ g : (EuclideanSpace ℝ (Fin 2) × ℝ) →ᴬ[ℝ] ℝ,
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ), diskCounterexampleMixCon u j = g (x, u) := by
  let cu := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).toContinuousAffineMap
  let k1 := ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) (1 : ℝ)
  fin_cases j <;> [exact ⟨cu - k1, fun _ _ ↦ rfl⟩; exact ⟨-cu - k1, fun _ _ ↦ rfl⟩]

/-- **Sharpness / necessity witness for Lemma 1 (`lemma:convexity_reachset_valfunc`,
`document.tex:421-423`)**: there exists a genuine third-order (`d = 2, N = 1, \Delta = 1`)
chain-of-integrators COPP program whose stage state and mixed constraints are finite affine box
inequalities (`|x_0| \le 4, |x_1| \le 4, |u| \le 1`), yet whose terminal backward reachable set
`\mathcal{B}_1 = \mathcal{X}_{\mathrm{f}}` (the closed unit Euclidean disk in `\mathbb{R}^2`)
is not a polytope, demonstrating that the `v2` polytopicity hypothesis on `\mathcal{X}_{\mathrm{f}}`
(`TauCeti.IsConvexPolyhedron P.termSet`) in `isPolytope_backwardReachableSet_of_affine` is
necessary. -/
theorem exists_copp_affine_stage_mix_not_isPolytope_backwardReachableSet :
    ∃ P : OppProgram 2 1 (fun _ ↦ Fin 4) (fun _ ↦ Fin 2),
      (∀ k, P.dynMat k = chainIntegratorCLM 2 1) ∧
      (∀ k, P.dynVec k = chainIntegratorVec 2 1) ∧
      IsCOPP P ∧
      (∀ (k : Fin 1) (i : Fin 4),
        ∃ g : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ, ∀ x, P.stateCon k x i = g x) ∧
      (∀ (k : Fin 1) (j : Fin 2),
        ∃ g : (EuclideanSpace ℝ (Fin 2) × ℝ) →ᴬ[ℝ] ℝ, ∀ x u, P.mixCon k x u j = g (x, u)) ∧
      ¬ Convex.IsPolytope (P.backwardReachableSet (Fin.last 1)) := by
  let P : OppProgram 2 1 (fun _ ↦ Fin 4) (fun _ ↦ Fin 2) :=
    { dynMat := fun _ ↦ chainIntegratorCLM 2 1, dynVec := fun _ ↦ chainIntegratorVec 2 1
      stageCost := fun _ x u ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + u ^ 2
      termCost := fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
      stateCon := fun _ x i ↦ diskCounterexampleStateCon x i
      mixCon := fun _ _ u j ↦ diskCounterexampleMixCon u j
      initSet := {0}, termSet := Metric.closedBall 0 1 }
  have hterm_conv : ConvexOn ℝ Set.univ P.termCost :=
    (convexOn_sq_real.comp_linearMap (euclidCoordCLM 2 0).toLinearMap).add
      (convexOn_sq_real.comp_linearMap (euclidCoordCLM 2 1).toLinearMap)
  have hstage_conv : ∀ k : Fin 1, ConvexOn ℝ Set.univ
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P.stageCost k q.1 q.2) := fun _ ↦
    ((convexOn_sq_real.comp_linearMap
        ((euclidCoordCLM 2 0).comp (ContinuousLinearMap.fst ℝ _ ℝ)).toLinearMap).add
      (convexOn_sq_real.comp_linearMap
        ((euclidCoordCLM 2 1).comp (ContinuousLinearMap.fst ℝ _ ℝ)).toLinearMap)).add
      (convexOn_sq_real.comp_linearMap (ContinuousLinearMap.snd ℝ _ ℝ).toLinearMap)
  have hstate_conv : ∀ (k : Fin 1) (i : Fin 4),
      ConvexOn ℝ Set.univ (fun z ↦ P.stateCon k z i) := fun k i ↦ by
    rcases exists_affine_diskCounterexampleStateCon i with ⟨g, hg⟩
    simpa only [show (fun z ↦ P.stateCon k z i) = g from funext hg] using
      convexOn_continuousAffineMap g
  have hmix_conv : ∀ (k : Fin 1) (j : Fin 2),
      ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P.mixCon k q.1 q.2 j) :=
    fun k j ↦ by
      rcases exists_affine_diskCounterexampleMixCon j with ⟨g, hg⟩
      simpa only [show (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P.mixCon k q.1 q.2 j) = g from
        funext fun q ↦ hg q.1 q.2] using convexOn_continuousAffineMap g
  have hstage_cont : ∀ k : Fin 1,
      Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P.stageCost k q.1 q.2) := fun _ ↦
    ((((euclidCoordCLM 2 0).continuous.comp continuous_fst).pow 2).add
      (((euclidCoordCLM 2 1).continuous.comp continuous_fst).pow 2)).add (continuous_snd.pow 2)
  have hterm_cont : Continuous P.termCost :=
    (((euclidCoordCLM 2 0).continuous).pow 2).add (((euclidCoordCLM 2 1).continuous).pow 2)
  have hstate_cont : ∀ (k : Fin 1) (i : Fin 4), Continuous (fun z ↦ P.stateCon k z i) :=
    fun k i ↦ by
      rcases exists_affine_diskCounterexampleStateCon i with ⟨g, hg⟩
      simpa only [show (fun z ↦ P.stateCon k z i) = g from funext hg] using g.continuous
  have hmix_cont : ∀ (k : Fin 1) (j : Fin 2),
      Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P.mixCon k q.1 q.2 j) := fun k j ↦ by
    rcases exists_affine_diskCounterexampleMixCon j with ⟨g, hg⟩
    simpa only [show (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ P.mixCon k q.1 q.2 j) = g from
      funext fun q ↦ hg q.1 q.2] using g.continuous
  have hstage_comp : ∀ k : Fin 1, IsCompact { q : EuclideanSpace ℝ (Fin 2) × ℝ |
      (∀ i : Fin 4, P.stateCon k q.1 i ≤ 0) ∧ (∀ j : Fin 2, P.mixCon k q.1 q.2 j ≤ 0) } := by
    intro k
    have hcl : IsClosed { q : EuclideanSpace ℝ (Fin 2) × ℝ |
        (∀ i : Fin 4, P.stateCon k q.1 i ≤ 0) ∧ (∀ j : Fin 2, P.mixCon k q.1 q.2 j ≤ 0) } := by
      rw [show { q : EuclideanSpace ℝ (Fin 2) × ℝ |
          (∀ i : Fin 4, P.stateCon k q.1 i ≤ 0) ∧ (∀ j : Fin 2, P.mixCon k q.1 q.2 j ≤ 0) } =
        (⋂ i : Fin 4, { q | P.stateCon k q.1 i ≤ 0 }) ∩
          (⋂ j : Fin 2, { q | P.mixCon k q.1 q.2 j ≤ 0 }) by ext q; simp]
      exact (isClosed_iInter fun i ↦
          isClosed_le ((hstate_cont k i).comp continuous_fst) continuous_const).inter
        (isClosed_iInter fun j ↦ isClosed_le (hmix_cont k j) continuous_const)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ) 6)
      hcl ?_
    rintro ⟨x, u⟩ ⟨hs, hm⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have hs0 := hs 0; have hs1 := hs 1; have hs2 := hs 2; have hs3 := hs 3
    have hm0 := hm 0; have hm1 := hm 1
    simp only [P, diskCounterexampleStateCon, diskCounterexampleMixCon] at hs0 hs1 hs2 hs3 hm0 hm1
    refine ⟨?_, ?_⟩
    · have hnsq : ‖x‖ ^ 2 ≤ (6 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg x]
    · rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hfeas0 : P.IsFeasibleTrajectory (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [P.isFeasibleTrajectory_iff]
    refine ⟨fun _ ↦ by simp [P], fun _ i ↦ ?_, fun _ j ↦ ?_, rfl, by simp [P]⟩
    · fin_cases i <;> simp [P, diskCounterexampleStateCon]
    · fin_cases j <;> simp [P, diskCounterexampleMixCon]
  have hcopp : IsCOPP P :=
    { stageCost_locLip := fun k _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          (hstage_conv k) (hstage_cont k).continuousAt
      termCost_locLip := fun _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          hterm_conv hterm_cont.continuousAt
      stateCon_locLip := fun k i _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          (hstate_conv k i) (hstate_cont k i).continuousAt
      mixCon_locLip := fun k j _ ↦
        VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          (hmix_conv k j) (hmix_cont k j).continuousAt
      initSet_compact := isCompact_singleton, termSet_compact := isCompact_closedBall 0 1
      stageSet_compact := hstage_comp, stageCost_convex := hstage_conv
      termCost_convex := hterm_conv, stateCon_convex := hstate_conv, mixCon_convex := hmix_conv
      initSet_convex := convex_singleton 0, termSet_convex := convex_closedBall 0 1
      feasible := ⟨fun _ ↦ 0, fun _ ↦ 0, hfeas0⟩ }
  refine ⟨P, fun _ ↦ rfl, fun _ ↦ rfl, hcopp,
    fun _ i ↦ exists_affine_diskCounterexampleStateCon i,
    fun _ j ↦ exists_affine_diskCounterexampleMixCon j, ?_⟩
  rw [P.backwardReachableSet_last]; exact not_isPolytope_closedBall_fin_two

end PolytopicReachableSet

end Papers.arxiv_2605_19089

end
