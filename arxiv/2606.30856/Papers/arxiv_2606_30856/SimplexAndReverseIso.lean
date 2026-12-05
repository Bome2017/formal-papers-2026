module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30856.Basic
public import PaperLib.Geometry.Convex.NonSymmetricJohn
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Basic

/-!
# Lattice Simplex Volumes, Lattice-Point Lower Bounds, and Reverse Isoperimetry

Analytic and convex-geometric ingredients for Travis Dillon's note *Small lattice polytopes have
few vertices* (`arXiv:2606.30856`):

- **Lattice simplex volume lower bound**
  (`Papers.«arxiv-2606.30856».volume_lattice_simplex_ge`): every nondegenerate `d`-simplex with
  vertices in `zLattice d` has Lebesgue volume at least `(d!)⁻¹`.
- **Volume vs. total lattice points**
  (`Papers.«arxiv-2606.30856».volume_convexHull_zLattice_ge`): every full-dimensional finite set
  `X ⊆ zLattice d` satisfies `(|X| - d) / d! ≤ volume.real (convexHull ℝ X)` via inductive
  triangulation into `|X| - d` lattice `d`-simplices.
- **Ordered norm lower bound** (`Papers.«arxiv-2606.30856».volume_convexHull_insert_zero_le`,
  `Papers.«arxiv-2606.30856».norm_ordered_ge_of_span_top`): ball containment upper bound and
  polynomial lower bound `((ℓ + 2 - d) / (d! · ω_d)) ^ (1 / d) ≤ ‖h ℓ‖` when `h 0, …, h ℓ` are
  nondecreasing, nonzero, distinct lattice vectors spanning `ℝ^d`.
- **Reverse isoperimetric inequality & facet surface area**
  (`Papers.«arxiv-2606.30856».reverseIsoperimetricConst`,
  `Papers.«arxiv-2606.30856».exists_volumePreserving_surfaceArea_le`,
  `Papers.«arxiv-2606.30856».sum_facets_hausdorffMeasure_le_frontier`): volume-preserving linear
  normalization via John's ellipsoid theorem and additivity of `(d - 1)`-dimensional Hausdorff
  measure across facets of a full-dimensional polytope.

## Main declarations

- `Papers.«arxiv-2606.30856».volume_lattice_simplex_ge`
- `Papers.«arxiv-2606.30856».volume_convexHull_zLattice_ge`
- `Papers.«arxiv-2606.30856».volume_convexHull_insert_zero_le`
- `Papers.«arxiv-2606.30856».norm_ordered_ge_of_span_top`
- `Papers.«arxiv-2606.30856».reverseIsoperimetricConst`
- `Papers.«arxiv-2606.30856».exists_volumePreserving_surfaceArea_le`
- `Papers.«arxiv-2606.30856».sum_facets_hausdorffMeasure_le_frontier`

## Source correspondence

- `main.tex`:
  - Section 1 & Appendix A.1 (lines 57–62, 216–220): `reverseIsoperimetricConst`,
    `exists_volumePreserving_surfaceArea_le`, `sum_facets_hausdorffMeasure_le_frontier`.
  - Section 2.1 (lines 84–100): `volume_convexHull_insert_zero_le`,
    `norm_ordered_ge_of_span_top`.
  - Section 2.1 & Appendix A.4 (lines 90–95, 268–281): `volume_lattice_simplex_ge`,
    `volume_convexHull_zLattice_ge`.
-/

@[expose] public section

open Convex MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2606_30856

/-! ### 1. Lattice simplex volume lower bound -/

section LatticeSimplex

/-- The standard `d`-simplex `{x : Fin d → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}`. -/
private def stdSimplex (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}
private lemma convex_stdSimplex (d : ℕ) : Convex ℝ (stdSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx.2, hy.2]
private lemma volume_real_stdSimplex (d : ℕ) :
    volume.real (stdSimplex d) = ((Nat.factorial d : ℝ))⁻¹ := by
  have heq : stdSimplex d = Icc (0 : Fin d → ℝ) 1 ∩ {x | ∑ j, x j ≤ 1} := by
    ext x; simp only [stdSimplex, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun ⟨h0, hs⟩ ↦ ⟨⟨h0, fun j ↦
      (Finset.single_le_sum (fun i _ ↦ h0 i) (Finset.mem_univ j)).trans hs⟩, hs⟩,
      fun ⟨⟨h0, _⟩, hs⟩ ↦ ⟨h0, hs⟩⟩
  rw [heq, ← TauCeti.simplexVolume_def]
  rcases d with _ | m
  · rw [TauCeti.simplexVolume_eq_one_of_le (by norm_num)]; norm_num
  · rw [TauCeti.simplexVolume_eq_cdf_irwinHallMeasure,
      TauCeti.Probability.cdf_irwinHallMeasure_eq (Nat.succ_pos m)]
    have hsum : (∑ k ∈ Finset.range (m + 2),
        (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) * max (1 - (k : ℝ)) 0 ^ (m + 1)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · norm_num
      · intro k _ hk0
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        rw [max_eq_right (by linarith), zero_pow (Nat.succ_ne_zero m), mul_zero]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos _)))
    rw [hsum, one_div]
private lemma image_stdSimplex_eq_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    {d : ℕ} (u : Fin d → V) :
    (fun x : Fin d → ℝ ↦ ∑ j, x j • u j) '' stdSimplex d =
      convexHull ℝ (insert 0 (Set.range u)) := by
  let φ : (Fin d → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ u
  change φ '' stdSimplex d = convexHull ℝ (insert 0 (Set.range u))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hfin : ∀ (s : Finset (Fin d)) (y : Fin d → ℝ),
        (∀ j ∈ s, 0 ≤ y j) → ∑ j ∈ s, y j ≤ 1 →
        ∑ j ∈ s, y j • u j ∈ convexHull ℝ (insert 0 (Set.range u)) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _ _ _; simpa using subset_convexHull ℝ _ (mem_insert (0 : V) (Set.range u))
      | @insert a s' ha ih =>
        intro y hy0 hysum; rw [Finset.sum_insert ha] at hysum ⊢
        set t : ℝ := ∑ j ∈ s', y j
        have ht0 : 0 ≤ t := Finset.sum_nonneg fun j hj ↦ hy0 j (Finset.mem_insert_of_mem hj)
        have hya : 0 ≤ y a := hy0 a (Finset.mem_insert_self a s')
        have ha_mem : u a ∈ convexHull ℝ (insert 0 (Set.range u)) :=
          subset_convexHull ℝ _ (mem_insert_of_mem 0 (mem_range_self a))
        have h0_mem : (0 : V) ∈ convexHull ℝ (insert 0 (Set.range u)) :=
          subset_convexHull ℝ _ (mem_insert 0 _)
        rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
        · have hzero : ∀ j ∈ s', y j = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
            hy0 j (Finset.mem_insert_of_mem hj)).mp ht_eq.symm
          rw [Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, zero_smul], add_zero,
            show y a • u a = (1 - y a) • (0 : V) + y a • u a by simp]
          exact (convex_convexHull ℝ _) h0_mem ha_mem (by linarith) hya (sub_add_cancel 1 (y a))
        · let z : V := ∑ j ∈ s', (y j / t) • u j
          have hz : z ∈ convexHull ℝ (insert 0 (Set.range u)) := ih (fun j ↦ y j / t)
            (fun j hj ↦ div_nonneg (hy0 j (Finset.mem_insert_of_mem hj)) ht_pos.le)
            (by rw [← Finset.sum_div, div_self ht_pos.ne'])
          rw [show y a • u a + ∑ j ∈ s', y j • u j =
              (1 - y a - t) • (0 : V) + (y a • u a + t • z) by
            simp only [z, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ ht_pos.ne', smul_zero,
              zero_add]]
          by_cases hrem : 1 - y a - t = 0
          · rw [hrem, zero_smul, zero_add]
            exact (convex_convexHull ℝ _) ha_mem hz hya ht_pos.le (by linarith)
          · have hrem_pos : 0 < 1 - y a - t := lt_of_le_of_ne (by linarith) (Ne.symm hrem)
            have h1ya_pos : 0 < y a + t := by linarith
            rw [show y a • u a + t • z =
                (y a + t) • ((y a / (y a + t)) • u a + (t / (y a + t)) • z) by
              simp only [smul_add, smul_smul, mul_div_cancel₀ _ h1ya_pos.ne']]
            refine (convex_convexHull ℝ _) h0_mem
              ((convex_convexHull ℝ _) ha_mem hz (div_nonneg hya h1ya_pos.le)
                (div_nonneg ht_pos.le h1ya_pos.le) (by rw [← add_div, div_self h1ya_pos.ne']))
              hrem_pos.le h1ya_pos.le (by ring)
    exact hfin Finset.univ x (fun j _ ↦ hx.1 j) hx.2
  · refine convexHull_min ?_ ((convex_stdSimplex d).linear_image φ)
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨0, ⟨fun _ ↦ le_rfl, by simp⟩, map_zero φ⟩
    · exact ⟨Pi.single j 1, ⟨fun i ↦ by by_cases hij : i = j <;> simp [hij], by simp⟩,
        by simp [φ, Fintype.linearCombination_apply]⟩

/-- Every nondegenerate lattice `d`-simplex in `EuclideanSpace ℝ (Fin d)` has volume at least
`(d!)⁻¹` (`\label{thm:volume-of-simplex}`). -/
theorem volume_lattice_simplex_ge {d : ℕ} {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hv_ind : AffineIndependent ℝ v)
    (hv_lat : ∀ j, v j ∈ (zLattice d : Set (EuclideanSpace ℝ (Fin d)))) :
    ((Nat.factorial d : ℝ))⁻¹ ≤ volume.real (convexHull ℝ (Set.range v)) := by
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ v j.succ - v 0
  have hrange : insert (0 : EuclideanSpace ℝ (Fin d)) (Set.range u) = (-v 0) +ᵥ Set.range v := by
    ext x; simp only [mem_insert_iff, mem_range, mem_vadd_set, vadd_eq_add, neg_add_eq_sub, u]
    exact ⟨by rintro (rfl | ⟨j, rfl⟩); · exact ⟨v 0, ⟨0, rfl⟩, sub_self _⟩
              · exact ⟨v j.succ, ⟨j.succ, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨k, rfl⟩, rfl⟩
         exact Fin.cases (Or.inl (sub_self _)) (fun j ↦ Or.inr ⟨j, rfl⟩) k⟩
  have hv_vol : volume.real (convexHull ℝ (Set.range v)) =
      volume.real (convexHull ℝ (insert 0 (Set.range u))) := by
    rw [hrange, convexHull_vadd, measureReal_def, measureReal_def, measure_vadd]
  have hu_li : LinearIndependent ℝ u := by
    have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv_ind
    let emb : Fin d → {x : Fin (d + 1) // x ≠ 0} := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
    have hemb : Function.Injective emb := fun i j h ↦ Fin.succ_injective d (Subtype.ext_iff.mp h)
    rw [show u = (fun i : {x : Fin (d + 1) // x ≠ 0} ↦ v i.1 -ᵥ v 0) ∘ emb by
      ext j; simp [u, emb, vsub_eq_sub]]
    exact hli0.comp emb hemb
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank' u hu_li (by simp)
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := b.equivFun.symm
  have he_apply (x : Fin d → ℝ) : e x = ∑ j, x j • u j := by
    simp [e, b, coe_basisOfLinearIndependentOfCardEqFinrank', Basis.equivFun_symm_apply]
  have hhull_eq : convexHull ℝ (insert 0 (Set.range u)) = e '' stdSimplex d := by
    rw [← image_stdSimplex_eq_convexHull u]; ext y; simp only [mem_image, he_apply]
  let e₀ : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  have he₀_vol : volume.real (e₀ '' stdSimplex d) = volume.real (stdSimplex d) := by
    have hpre : e₀ '' stdSimplex d =
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' stdSimplex d := by
      ext x; simp only [mem_image, e₀, WithLp.linearEquiv_symm_apply, mem_preimage,
        MeasurableEquiv.coe_toLp_symm]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩
    have hmeas : MeasurableSet (stdSimplex d) := by
      have h1 : MeasurableSet {x : Fin d → ℝ | ∀ j, 0 ≤ x j} := by
        rw [show {x : Fin d → ℝ | ∀ j, 0 ≤ x j} = ⋂ j : Fin d, {x : Fin d → ℝ | 0 ≤ x j} by
          ext x; simp]
        exact MeasurableSet.iInter fun j ↦
          (isClosed_le continuous_const (continuous_apply j)).measurableSet
      have hsum_cont : Continuous fun x : Fin d → ℝ ↦ ∑ j, x j := by
        have hfin : ∀ s : Finset (Fin d), Continuous fun x : Fin d → ℝ ↦ ∑ j ∈ s, x j := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s' ha ih =>
            have hadd : Continuous fun x : Fin d → ℝ ↦ x a + ∑ j ∈ s', x j :=
              (continuous_apply a).add ih
            simpa [Finset.sum_insert ha] using hadd
        exact hfin Finset.univ
      exact h1.inter (isClosed_le hsum_cont continuous_const).measurableSet
    rw [hpre, measureReal_def,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
        hmeas.nullMeasurableSet]; rfl
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (e₀.symm.trans e).toLinearMap
  have himgL : e '' stdSimplex d = L '' (e₀ '' stdSimplex d) := by
    ext y; simp only [mem_image, L, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨e₀ x, ⟨x, hx, rfl⟩, by simp⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by simp⟩⟩
  have hvolL : volume.real (e '' stdSimplex d) =
      |LinearMap.det L| * volume.real (e₀ '' stdSimplex d) := by
    rw [himgL, measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), measureReal_def]
  choose k_of hk_of using fun j : Fin (d + 1) ↦ hv_lat j
  let Mℤ : Matrix (Fin d) (Fin d) ℤ := fun i j ↦ k_of j.succ i - k_of 0 i
  let stdB := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hmat : LinearMap.toMatrix stdB stdB L = Mℤ.map (Int.cast : ℤ → ℝ) := by
    ext i j
    have hej : e (Pi.single j 1) = u j := by
      rw [he_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    have h0 : e₀.symm (stdB j) = Pi.single j 1 := by
      ext l; simp [e₀, stdB, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply,
        eq_comm]
    have hLstd : L (stdB j) = u j := by dsimp [L]; rw [h0, hej]
    rw [LinearMap.toMatrix_apply, hLstd, Matrix.map_apply]
    simp only [stdB, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, u,
      PiLp.sub_apply, ← hk_of, zLatticeVec_apply, Mℤ, Int.cast_sub]
  have hdet_eq : LinearMap.det L = (Mℤ.det : ℝ) := by
    rw [← LinearMap.det_toMatrix stdB L, hmat]; exact ((Int.castRingHom ℝ).map_det Mℤ).symm
  have hdet_ne : Mℤ.det ≠ 0 := by
    intro h0; have hL0 : LinearMap.det L = 0 := by rw [hdet_eq, h0, Int.cast_zero]
    have hmul : LinearMap.det L * LinearMap.det (e.symm.trans e₀).toLinearMap = 1 := by
      rw [← LinearMap.det_comp, show L.comp (e.symm.trans e₀).toLinearMap = LinearMap.id by
        ext x; simp [L], LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul hL0
  have habs_ge : (1 : ℝ) ≤ |LinearMap.det L| := by
    rw [hdet_eq, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hdet_ne
  rw [hv_vol, hhull_eq, hvolL, he₀_vol, volume_real_stdSimplex]
  exact le_mul_of_one_le_left (by positivity) habs_ge
end LatticeSimplex

/-! ### 2. Volume vs. total lattice points -/
section LatticePointsBound

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) ⟨0, hd⟩; norm_num at this⟩⟩
private lemma volume_setOf_strongDual_eq_zero {d : ℕ}
    (l : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (hl : l ≠ 0) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | l x = c} = 0 := by
  have ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra hall; push Not at hall; exact hl (ContinuousLinearMap.ext hall)
  let x₀ : EuclideanSpace ℝ (Fin d) := (c / l v) • v
  have hx₀ : l x₀ = c := by simp [x₀, div_mul_cancel₀ _ hv]
  have heq : {x : EuclideanSpace ℝ (Fin d) | l x = c} =
      x₀ +ᵥ (LinearMap.ker l.toLinearMap : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp only [mem_ofPred_eq, mem_vadd_set, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, vadd_eq_add]
    exact ⟨fun h ↦ ⟨x - x₀, by rw [map_sub, h, hx₀, sub_self], add_sub_cancel _ _⟩,
      by rintro ⟨w, hw, rfl⟩; rw [map_add, hx₀, hw, add_zero]⟩
  rw [heq, measure_vadd]
  refine Measure.addHaar_submodule volume _ fun htop ↦ hv ?_
  have : v ∈ LinearMap.ker l.toLinearMap := htop ▸ trivial; simpa using this
private lemma euclideanHausdorffMeasure_affineSubspace_eq_zero {d k : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) (hdim : Module.finrank ℝ A.direction < k) :
    μHE[k] (A : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  rcases Set.eq_empty_or_nonempty (A : Set (EuclideanSpace ℝ (Fin d))) with hemp | ⟨p, hp⟩
  · simp [hemp]
  · have hA : (A : Set (EuclideanSpace ℝ (Fin d))) =
        (fun w : A.direction ↦ p + (w : EuclideanSpace ℝ (Fin d))) '' Set.univ := by
      ext x; simp only [mem_image, mem_univ, true_and, Subtype.exists]
      refine ⟨fun hx ↦ ⟨x -ᵥ p, AffineSubspace.vsub_mem_direction hx hp, ?_⟩, ?_⟩
      · rw [add_comm, ← vadd_eq_add]; exact vsub_vadd x p
      · rintro ⟨w, hw, rfl⟩; rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction hw hp
    have hiso : Isometry (fun w : A.direction ↦ p + (w : EuclideanSpace ℝ (Fin d))) :=
      (isometry_add_left p).comp (Isometry.of_dist_eq fun _ _ ↦ rfl)
    rw [hA, hiso.euclideanHausdorffMeasure_image, ← iUnion_closedBall_nat (0 : A.direction)]
    refine measure_iUnion_null fun n ↦ ?_
    set m := Module.finrank ℝ A.direction
    have hm_lt : μHE[m] (Metric.closedBall (0 : A.direction) n) < ⊤ := by
      rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]; exact measure_closedBall_lt_top
    exact (Measure.euclideanHausdorffMeasure_zero_or_top hdim
      (Metric.closedBall (0 : A.direction) n)).resolve_right hm_lt.ne
private lemma nonempty_interior_of_affineDim_eq {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP_conv : Convex ℝ P) (hPne : P.Nonempty) (hdim : affineDim P = d) :
    (interior P).Nonempty := by
  have hspan : affineSpan ℝ P = ⊤ := by
    have hvsp : vectorSpan ℝ P = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [← affineDim_def, hdim, finrank_euclideanSpace_fin])
    obtain ⟨p₁, hp₁⟩ := hPne
    exact AffineSubspace.ext_of_direction_eq
      (by rw [direction_affineSpan, hvsp, AffineSubspace.direction_top])
      ⟨p₁, subset_affineSpan ℝ P hp₁, trivial⟩
  obtain ⟨p₀, hp₀_int⟩ := hPne.intrinsicInterior hP_conv
  obtain ⟨⟨p₀', hp₀'⟩, hp₀_i, rfl⟩ := mem_intrinsicInterior.mp hp₀_int
  obtain ⟨U, hUopen, hUp⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := ((↑) ⁻¹' P : Set (affineSpan ℝ P))))
  have hUsub : U ⊆ P := fun x hx ↦ by
    have hxA : x ∈ affineSpan ℝ P := by rw [hspan]; trivial
    have hmem : (⟨x, hxA⟩ : affineSpan ℝ P) ∈ (↑) ⁻¹' U := hx; rw [hUp] at hmem
    exact @interior_subset _ _ (((↑) : affineSpan ℝ P → EuclideanSpace ℝ (Fin d)) ⁻¹' P)
      ⟨x, hxA⟩ hmem
  have hp₀U : p₀' ∈ U := by
    change (⟨p₀', hp₀'⟩ : affineSpan ℝ P) ∈ (↑) ⁻¹' U; rw [hUp]; exact hp₀_i
  exact ⟨p₀', mem_interior.mpr ⟨U, hUsub, hUopen, hp₀U⟩⟩
private lemma affineIndependent_cons_of_strongDual {d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin d)} (hu_aff : AffineIndependent ℝ u)
    (l : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) {c : ℝ}
    (hu_eq : ∀ k, l (u k) = c) {v : EuclideanSpace ℝ (Fin d)} (hv_ne : l v ≠ c) :
    AffineIndependent ℝ (Fin.cons v u) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact affineIndependent_of_subsingleton (ι := Fin 1) ℝ _
  have : NeZero d := ⟨hd_pos.ne'⟩
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons v u
  rw [affineIndependent_iff_linearIndependent_vsub ℝ w (Fin.succ 0)]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ u 0] at hu_aff
  rw [Fintype.linearIndependent_iff] at hu_aff ⊢
  intro g hg
  have h0 : g ⟨0, by simp⟩ = 0 := by
    have hlg := congrArg l hg; rw [map_sum, map_zero] at hlg
    have hterms : ∀ i : {x : Fin (d + 1) // x ≠ Fin.succ 0},
        g i * l (w i.1 -ᵥ w (Fin.succ 0)) =
          if i = ⟨0, by simp⟩ then g i * (l v - c) else 0 := by
      rintro ⟨m, hm⟩
      induction m using Fin.cases with
      | zero =>
        simp only [↓reduceIte, w, vsub_eq_sub, Fin.cons_zero, Fin.cons_succ, map_sub, hu_eq 0]
      | succ k =>
        have hne0 : (⟨k.succ, hm⟩ : {x : Fin (d + 1) // x ≠ Fin.succ 0}) ≠ ⟨0, by simp⟩ :=
          fun h ↦ Fin.succ_ne_zero k (congrArg Subtype.val h)
        simp only [hne0, ↓reduceIte, w, vsub_eq_sub, Fin.cons_succ, map_sub,
          hu_eq k, hu_eq 0, sub_self, mul_zero]
    simp only [map_smul, smul_eq_mul, hterms, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hlg
    exact (mul_eq_zero.mp hlg).resolve_right (sub_ne_zero.mpr hv_ne)
  rintro ⟨m, hm⟩; induction m using Fin.cases with
  | zero => exact h0
  | succ k =>
    have hk0 : k ≠ 0 := fun hk ↦ hm (by simp [hk])
    let g' : {x : Fin d // x ≠ 0} → ℝ := fun j ↦ g ⟨j.1.succ, fun h ↦ j.2 (Fin.succ_injective d h)⟩
    have hsum' : ∑ j : {x : Fin d // x ≠ 0}, g' j • (u j.1 -ᵥ u 0) = 0 := by
      let emb : {x : Fin d // x ≠ 0} → {x : Fin (d + 1) // x ≠ Fin.succ 0} :=
        fun j ↦ ⟨j.1.succ, fun h ↦ j.2 (Fin.succ_injective d h)⟩
      have hemb : Function.Injective emb := fun a b h ↦
        Subtype.ext (Fin.succ_injective d (congrArg Subtype.val h))
      have hterm : ∀ j : {x : Fin d // x ≠ 0},
          g' j • (u j.1 -ᵥ u 0) = g (emb j) • (w (emb j).1 -ᵥ w (Fin.succ 0)) := fun j ↦ by
        dsimp only [g', emb, w]; rw [vsub_eq_sub, vsub_eq_sub, Fin.cons_succ, Fin.cons_succ]
      simp_rw [hterm]
      let F : {x : Fin (d + 1) // x ≠ Fin.succ 0} → EuclideanSpace ℝ (Fin d) :=
        fun x ↦ g x • (w x.1 -ᵥ w (Fin.succ 0))
      change ∑ j : {x : Fin d // x ≠ 0}, F (emb j) = 0
      rw [← Finset.sum_image (fun a _ b _ h ↦ hemb h), ← hg]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rcases x with ⟨m', hm'⟩
      induction m' using Fin.cases with
      | zero => dsimp only [F]; rw [h0, zero_smul]
      | succ k' =>
        exfalso; apply hx; rw [Finset.mem_image]
        have hk'0 : k' ≠ 0 := fun h ↦ hm' (by simp [h])
        exact ⟨⟨k', hk'0⟩, Finset.mem_univ _, rfl⟩
    simpa [g'] using hu_aff g' hsum' ⟨k, hk0⟩

private lemma det_matrix_ne_zero_of_linearIndependent_int {d : ℕ}
    {b : Fin d → Fin d → ℤ} (hb : LinearIndependent ℤ b) :
    (Matrix.of fun i j ↦ b j i).det ≠ 0 := by
  intro hdet0
  let Mℤ : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j ↦ b j i
  let Mℚ : Matrix (Fin d) (Fin d) ℚ := Mℤ.map (Int.cast : ℤ → ℚ)
  have hdetℚ : Mℚ.det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix Mℤ).det = 0; rw [← RingHom.map_det, hdet0, map_zero]
  obtain ⟨q, hq_ne, hq_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetℚ
  let D : ℕ := ∏ j : Fin d, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (q j).pos
  let z : Fin d → ℤ := fun j ↦ (q j).num * ((D / (q j).den : ℕ) : ℤ)
  have hz_ne : z ≠ 0 := by
    intro hz0; apply hq_ne; ext j
    have hzj := congrFun hz0 j; dsimp [z] at hzj
    have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hdiv_ne : ((D / (q j).den : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (q j).pos).ne'
    exact Rat.num_eq_zero.mp ((mul_eq_zero.mp hzj).resolve_right hdiv_ne)
  have hlin0 : ∑ j : Fin d, z j • b j = 0 := by
    ext i; have hi := congrFun hq_mul i
    simp only [Mℚ, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
    have hcast : (((∑ j : Fin d, (z j • b j) i) : ℤ) : ℚ) = (D : ℚ) * ∑ j, (Mℤ i j : ℚ) * q j := by
      simp only [Pi.smul_apply, zsmul_eq_mul, z, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum, Mℤ, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hD_eq : (D : ℚ) = ((D / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hdvd).symm
      have hq_eq : q j * ((q j).den : ℚ) = ((q j).num : ℚ) := Rat.mul_den_eq_num (q j)
      calc ((q j).num : ℚ) * (((D / (q j).den : ℕ) : ℤ) : ℚ) * (b j i : ℚ)
          = ((D / (q j).den : ℕ) : ℚ) * (b j i : ℚ) * ((q j).num : ℚ) := by
            rw [Int.cast_natCast]; ring
        _ = ((D / (q j).den : ℕ) : ℚ) * (b j i : ℚ) * (q j * ((q j).den : ℚ)) := by rw [hq_eq]
        _ = ((D / (q j).den : ℕ) : ℚ) * ((q j).den : ℚ) * ((b j i : ℚ) * q j) := by ring
        _ = (D : ℚ) * ((b j i : ℚ) * q j) := by rw [← hD_eq]
    rw [hi, mul_zero] at hcast; simp only [Finset.sum_apply] at hcast ⊢
    exact Int.cast_eq_zero.mp hcast
  exact hz_ne (funext fun j ↦ Fintype.linearIndependent_iff.mp hb z hlin0 j)

private lemma isFacet_of_irredundant_halfspace {d r : ℕ}
    {l : Fin r → StrongDual ℝ (EuclideanSpace ℝ (Fin d))} (hl : ∀ j, l j ≠ 0)
    {c : Fin r → ℝ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {J : Finset (Fin r)} {j₀ : Fin r} (hj₀ : j₀ ∈ J)
    (hPJ : P = ⋂ j ∈ J, (l j).supportingHalfspace (c j))
    (hp₀_int : ∃ p₀ ∈ P, ∀ j ∈ J, l j p₀ < c j)
    (hz_ex : ∃ z : EuclideanSpace ℝ (Fin d), (∀ j ∈ J.erase j₀, l j z ≤ c j) ∧ c j₀ < l j₀ z) :
    IsFacet P {x ∈ P | l j₀ x = c j₀} := by
  obtain ⟨p₀, hp₀P, hp₀_lt⟩ := hp₀_int
  obtain ⟨z, hzerase, hzj₀⟩ := hz_ex
  have hdenom : 0 < l j₀ z - l j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (c j₀ - l j₀ p₀) / (l j₀ z - l j₀ p₀)
  let y : EuclideanSpace ℝ (Fin d) := (1 - t) • p₀ + t • z
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hly (j : Fin r) : l j y = (1 - t) * l j p₀ + t * l j z := by
    simp [y, map_add, map_smul, smul_eq_mul]
  have hly₀ : l j₀ y = c j₀ := by rw [hly j₀]; dsimp [t]; field_simp; ring
  have hyP : y ∈ P := by
    rw [hPJ, mem_iInter₂]; intro j hj; rw [ContinuousLinearMap.mem_supportingHalfspace_iff]
    by_cases hjj₀ : j = j₀
    · subst hjj₀; exact hly₀.le
    · rw [hly j]; nlinarith [hp₀_lt j hj, hzerase j (Finset.mem_erase.mpr ⟨hjj₀, hj⟩)]
  have hpert : ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (K : Finset (Fin r))
      (q : EuclideanSpace ℝ (Fin d)) (hqS : q ∈ S) (_hqK : ∀ j ∈ K, l j q < c j)
      (w : EuclideanSpace ℝ (Fin d)),
      (∃ s : ℝ, 0 < s ∧ q + s • w ∈ S ∧ ∀ j ∈ K, l j (q + s • w) ≤ c j) → w ∈ vectorSpan ℝ S := by
    intro S K q hqS _hqK w ⟨s, hs, hqs, _⟩
    have hsub := vsub_mem_vectorSpan ℝ hqs hqS; rw [vsub_eq_sub, add_sub_cancel_left] at hsub
    simpa [inv_smul_smul₀ hs.ne'] using (vectorSpan ℝ S).smul_mem s⁻¹ hsub
  have hex_step : ∀ (K : Finset (Fin r)) (q : EuclideanSpace ℝ (Fin d)),
      (∀ j ∈ K, l j q < c j) → ∀ w : EuclideanSpace ℝ (Fin d),
      ∃ s : ℝ, 0 < s ∧ ∀ j ∈ K, l j (q + s • w) ≤ c j := by
    intro K q hqK w
    have hopen : IsOpen (⋂ j ∈ K, {x : EuclideanSpace ℝ (Fin d) | l j x < c j}) :=
      isOpen_biInter_finset fun j _ ↦ isOpen_lt (l j).continuous continuous_const
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (mem_iInter₂.mpr hqK))
    refine ⟨δ / (2 * (‖w‖ + 1)), div_pos hδ (by positivity), fun j hj ↦ ?_⟩
    have hdist : q + (δ / (2 * (‖w‖ + 1))) • w ∈ ball q δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hδ (by positivity)).le, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg w]
    exact (show l j _ < c j from mem_iInter₂.mp (hball hdist) j hj).le
  have hspanP : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]; intro w _
    obtain ⟨s, hs, hle⟩ := hex_step J p₀ hp₀_lt w
    exact hpert P J p₀ hp₀P hp₀_lt w ⟨s, hs, by rw [hPJ, mem_iInter₂]; exact hle, hle⟩
  have hspanF : vectorSpan ℝ {x ∈ P | l j₀ x = c j₀} = LinearMap.ker (l j₀).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
        map_sub, ha.2, hb.2, sub_self]
    · intro w hw
      have hly_erase : ∀ j ∈ J.erase j₀, l j y < c j := fun j hj ↦ by
        rw [hly j]; nlinarith [hp₀_lt j (Finset.mem_of_mem_erase hj), hzerase j hj]
      obtain ⟨s, hs, hle⟩ := hex_step (J.erase j₀) y hly_erase w
      have hyw_eq : l j₀ (y + s • w) = c j₀ := by
        simp [map_add, hly₀, show l j₀ w = 0 from hw]
      refine hpert {x ∈ P | l j₀ x = c j₀} (J.erase j₀) y ⟨hyP, hly₀⟩ hly_erase w
        ⟨s, hs, ⟨?_, hyw_eq⟩, hle⟩
      rw [hPJ, mem_iInter₂]; intro j hj; by_cases hjj₀ : j = j₀
      · subst hjj₀; exact hyw_eq.le
      · exact hle j (Finset.mem_erase.mpr ⟨hjj₀, hj⟩)
  have hface : IsFace P {x ∈ P | l j₀ x = c j₀} := by
    rintro ⟨x₀, hx₀P, hx₀eq⟩; refine ⟨l j₀, ?_⟩
    ext x; simp only [mem_ofPred_eq, and_congr_right_iff]; intro hxP
    have hle : l j₀ x ≤ c j₀ :=
      ContinuousLinearMap.mem_supportingHalfspace_iff.mp (mem_iInter₂.mp (hPJ ▸ hxP) j₀ hj₀)
    exact ⟨fun h y hyP ↦ by
        have hy_le : l j₀ y ≤ c j₀ :=
          ContinuousLinearMap.mem_supportingHalfspace_iff.mp (mem_iInter₂.mp (hPJ ▸ hyP) j₀ hj₀)
        linarith,
      fun hmax ↦ le_antisymm hle (hx₀eq ▸ hmax x₀ hx₀P)⟩
  have hl_ne : (l j₀).toLinearMap ≠ 0 :=
    fun h ↦ hl j₀ (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun h x)
  refine ⟨hface, ⟨y, hyP, hly₀⟩, fun hFP ↦ (hp₀_lt j₀ hj₀).ne (hFP ▸ hp₀P).2, ?_⟩
  rw [affineDim_def, affineDim_def, hspanF, hspanP, finrank_top]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hl_ne

private lemma cone_inter_volume_eq_zero {m d : ℕ} (hm : m + 1 = d)
    (v : EuclideanSpace ℝ (Fin d))
    (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (hT_inj : Function.Injective T)
    (x₁ : EuclideanSpace ℝ (Fin d))
    (h_func : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (hh_phi : ∀ y : EuclideanSpace ℝ (Fin m), h_func (x₁ + T y) = h_func x₁)
    (hh_v : h_func v = h_func x₁ + 1)
    {Δ₁ Δ₂ : Set (EuclideanSpace ℝ (Fin m))}
    (hΔ₁_conv : Convex ℝ Δ₁) (hΔ₁_comp : IsCompact Δ₁) (hΔ₁_ne : Δ₁.Nonempty)
    (hΔ₂_conv : Convex ℝ Δ₂) (hΔ₂_ne : Δ₂.Nonempty)
    (hdisj : volume (Δ₁ ∩ Δ₂) = 0) :
    let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) := fun y ↦ x₁ + T y
    volume (convexHull ℝ (insert v (φ '' Δ₁)) ∩ convexHull ℝ (insert v (φ '' Δ₂))) = 0 := by
  intro φ
  have := nontrivial_euclideanSpace (d := d) (by omega)
  let tail : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ WithLp.toLp 2 (fun j : Fin m ↦ w j.succ)
  let Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ (1 - w 0) • φ (tail w) + w 0 • v
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {w | w 0 ∈ Icc (0 : ℝ) 1 ∧ tail w ∈ Δ₁ ∩ Δ₂}
  have hcov : convexHull ℝ (insert v (φ '' Δ₁)) ∩ convexHull ℝ (insert v (φ '' Δ₂)) ⊆
      {v} ∪ Ψ '' S := by
    intro z ⟨hzi, hzj⟩
    have h₁_conv : Convex ℝ (φ '' Δ₁) := by
      have heq : φ '' Δ₁ = (fun y ↦ x₁ + y) '' (T '' Δ₁) := by
        ext w; simp only [φ, mem_image]
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩,
          by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩⟩
      rw [heq]; exact (hΔ₁_conv.linear_image T).translate x₁
    have h₂_conv : Convex ℝ (φ '' Δ₂) := by
      have heq : φ '' Δ₂ = (fun y ↦ x₁ + y) '' (T '' Δ₂) := by
        ext w; simp only [φ, mem_image]
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩,
          by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩⟩
      rw [heq]; exact (hΔ₂_conv.linear_image T).translate x₁
    obtain ⟨t₁, ht₁, _, ⟨y₁, hy₁, rfl⟩, hzeq₁⟩ :=
      (mem_pyramid_iff h₁_conv (hΔ₁_ne.image φ)).mp hzi
    obtain ⟨t₂, ht₂, _, ⟨y₂, hy₂, rfl⟩, hzeq₂⟩ :=
      (mem_pyramid_iff h₂_conv (hΔ₂_ne.image φ)).mp hzj
    have ht_eq : t₁ = t₂ := by
      have h1 := congrArg h_func hzeq₁; have h2 := congrArg h_func hzeq₂
      simp only [φ, map_add, map_smul, smul_eq_mul, hh_phi y₁, hh_phi y₂, hh_v] at h1 h2; linarith
    subst ht_eq
    by_cases ht1 : t₁ = 1
    · subst ht1; simp [hzeq₁]
    · have hy_eq : y₁ = y₂ := ((add_right_injective x₁).comp hT_inj)
        (smul_right_injective (EuclideanSpace ℝ (Fin d)) (sub_ne_zero.mpr (Ne.symm ht1))
          (add_right_cancel (hzeq₁.symm.trans hzeq₂)))
      subst hy_eq
      let w : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.cons t₁ y₁.ofLp)
      have hw0 : w 0 = t₁ := rfl
      have hwtail : tail w = y₁ := by ext j; rfl
      refine Or.inr ⟨w, ⟨?_, ?_⟩, ?_⟩
      · rw [hw0]; exact ht₁
      · rw [hwtail]; exact ⟨hy₁, hy₂⟩
      · dsimp only [Ψ]; rw [hw0, hwtail]; exact hzeq₁.symm
  refine measure_mono_null hcov (measure_union_null (measure_singleton v) ?_)
  have hS_vol : volume S = 0 := by
    let e_split : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))))
    have he_mp : MeasurePreserving e_split volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
        ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
          ((MeasurePreserving.id volume).prod
            (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm))
    have hpre : S = e_split ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (Δ₁ ∩ Δ₂)) := by
      ext w; simp [S, e_split, tail, MeasurableEquiv.piFinSuccAbove_apply]; rfl
    rw [hpre, he_mp.measure_preimage_emb e_split.measurableEmbedding,
      Measure.volume_eq_prod, Measure.prod_prod, hdisj, mul_zero]
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R₀, hR₀⟩ := hΔ₁_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    refine isBounded_iff_forall_norm_le.mpr ⟨1 + max R₀ 0, fun w hw ↦ ?_⟩
    have hw0 : |w 0| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1.1], hw.1.2⟩
    have hwt : ‖tail w‖ ≤ max R₀ 0 :=
      (mem_closedBall_zero_iff.mp (hR₀ hw.2.1)).trans (le_max_left R₀ 0)
    have hsq : ‖w‖ ^ 2 ≤ (1 + max R₀ 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
        show ∑ j : Fin m, ‖w j.succ‖ ^ 2 = ‖tail w‖ ^ 2 from
          (EuclideanSpace.norm_sq_eq (tail w)).symm, Real.norm_eq_abs]
      nlinarith [sq_abs (w 0), abs_nonneg (w 0), norm_nonneg (tail w), le_max_right R₀ 0]
    nlinarith [norm_nonneg w, le_max_right R₀ 0]
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let T_clm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) := T.toContinuousLinearMap
  let K : NNReal := Real.toNNReal (‖v‖ + ‖x₁‖ + ‖T_clm‖ * (max R 0 + 1))
  have htail_norm : ∀ u : EuclideanSpace ℝ (Fin (m + 1)), ‖tail u‖ ≤ ‖u‖ := fun u ↦ by
    have hsq : ‖tail u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [norm_nonneg (tail u), norm_nonneg u]
  have hlip : LipschitzOnWith K Ψ S := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    have hp_norm : ‖p‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hp)).trans (le_max_left R 0)
    have hdiff : Ψ p - Ψ q =
        (p 0 - q 0) • (v - φ (tail p)) + (1 - q 0) • T_clm (tail (p - q)) := by
      have htsub : tail p - tail q = tail (p - q) := by ext j; rfl
      simp only [Ψ, φ, T_clm, LinearMap.coe_toContinuousLinearMap', ← htsub, map_sub,
        sub_smul, one_smul, smul_add, smul_sub]; abel
    have hφp : ‖φ (tail p)‖ ≤ ‖x₁‖ + ‖T_clm‖ * max R 0 := by
      calc ‖x₁ + T_clm (tail p)‖ ≤ ‖x₁‖ + ‖T_clm (tail p)‖ := norm_add_le _ _
        _ ≤ ‖x₁‖ + ‖T_clm‖ * ‖tail p‖ := by gcongr; exact T_clm.le_opNorm _
        _ ≤ ‖x₁‖ + ‖T_clm‖ * max R 0 := by gcongr; exact (htail_norm p).trans hp_norm
    have h1q : |1 - q 0| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
    calc ‖Ψ p - Ψ q‖
        ≤ ‖(p 0 - q 0) • (v - φ (tail p))‖ + ‖(1 - q 0) • T_clm (tail (p - q))‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ = |p 0 - q 0| * ‖v - φ (tail p)‖ + |1 - q 0| * ‖T_clm (tail (p - q))‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖p - q‖ * (‖v‖ + ‖φ (tail p)‖) + 1 * (‖T_clm‖ * ‖p - q‖) := by
          gcongr
          · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) 0
          · exact norm_sub_le _ _
          · exact (T_clm.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (htail_norm (p - q)) (norm_nonneg _))
      _ ≤ (‖v‖ + ‖x₁‖ + ‖T_clm‖ * (max R 0 + 1)) * dist p q := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (p - q), norm_nonneg T_clm]
  have hS_he : μHE[d] S = 0 := by
    subst hm; rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m + 1), hS_vol]
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]
  have hle := hlip.euclideanHausdorffMeasure_image_le d
  rw [hS_he, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle

/-- Inductive triangulation of a full-dimensional lattice point set `X ⊆ zLattice d` into
`X.card - d` pairwise a.e.-disjoint lattice `d`-simplices. -/
private theorem exists_lattice_simplex_decomposition :
    ∀ (d n : ℕ) (X : Finset (EuclideanSpace ℝ (Fin d))),
      X.card = n →
      (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ (zLattice d : Set (EuclideanSpace ℝ (Fin d))) →
      affineDim (X : Set (EuclideanSpace ℝ (Fin d))) = d →
      ∃ verts : Fin (X.card - d) → Fin (d + 1) → EuclideanSpace ℝ (Fin d),
        (∀ i j, verts i j ∈ (X : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ i, AffineIndependent ℝ (verts i)) ∧
        (∀ i j, i ≠ j →
          volume (convexHull ℝ (Set.range (verts i)) ∩
            convexHull ℝ (Set.range (verts j))) = 0) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih_d =>
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih_n =>
      intro X hcard hX_lat hX_dim
      rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · have hd0 : 0 = d := by simpa using hX_dim
        subst hd0; exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      have hcard_ge : d + 1 ≤ X.card := by
        have hsp : vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) =
            Submodule.span ℝ ((((X.erase x₀).image (fun x ↦ x - x₀) : Finset _) : Set _)) := by
          rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀]
          have hset : insert 0 ((((X.erase x₀).image (fun x ↦ x - x₀) : Finset _) : Set _)) =
              (fun x ↦ x -ᵥ x₀) '' (X : Set (EuclideanSpace ℝ (Fin d))) := by
            ext y
            rw [mem_insert_iff, Finset.mem_coe, Finset.mem_image, mem_image]
            refine ⟨?_, ?_⟩
            · rintro (rfl | ⟨x, hx, rfl⟩)
              · exact ⟨x₀, Finset.mem_coe.mpr hx₀, vsub_self x₀⟩
              · exact ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mp hx).2, vsub_eq_sub x x₀⟩
            · rintro ⟨x, hx, rfl⟩
              by_cases h : x = x₀
              · subst h; exact Or.inl (vsub_self x)
              · exact Or.inr ⟨x, Finset.mem_erase.mpr ⟨h, Finset.mem_coe.mp hx⟩, vsub_eq_sub x x₀⟩
          rw [← hset, Submodule.span_insert_zero]
        have hfin : d ≤ (X.erase x₀).card := by
          calc d = Module.finrank ℝ (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) := by
                rw [← affineDim_def, hX_dim]
            _ = Module.finrank ℝ (Submodule.span ℝ
                  ((((X.erase x₀).image (fun x ↦ x - x₀) : Finset _) : Set _))) := by rw [hsp]
            _ ≤ ((X.erase x₀).image (fun x ↦ x - x₀)).card :=
                (finrank_span_le_card _).trans_eq (congrArg Finset.card (Finset.toFinset_coe _))
            _ ≤ (X.erase x₀).card := Finset.card_image_le
        have herase := Finset.card_erase_add_one hx₀; omega
      rcases eq_or_lt_of_le hcard_ge with hbase | hstep
      · let e : Fin (d + 1) ≃ X := (X.equivFinOfCardEq hbase.symm).symm
        let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ (e j).1
        have hrange : Set.range v = (X : Set (EuclideanSpace ℝ (Fin d))) := by
          ext x; simp only [mem_range, Finset.mem_coe, v]
          exact ⟨by rintro ⟨j, rfl⟩; exact (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        have hv_ind : AffineIndependent ℝ v := by
          rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
          let u : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ v j.succ - v 0
          have hsp_u : Submodule.span ℝ (Set.range u) = vectorSpan ℝ (Set.range v) := by
            rw [← Submodule.span_insert_zero,
              vectorSpan_eq_span_vsub_set_right ℝ (mem_range_self (0 : Fin (d + 1)))]
            congr 1; ext y; simp only [mem_insert_iff, mem_range, mem_image, vsub_eq_sub, u]
            exact ⟨by rintro (rfl | ⟨j, rfl⟩); · exact ⟨v 0, ⟨0, rfl⟩, sub_self _⟩
                      · exact ⟨v j.succ, ⟨j.succ, rfl⟩, rfl⟩,
              by rintro ⟨_, ⟨k, rfl⟩, rfl⟩
                 exact Fin.cases (Or.inl (sub_self _)) (fun j ↦ Or.inr ⟨j, rfl⟩) k⟩
          have hu_li : LinearIndependent ℝ u := linearIndependent_iff_card_eq_finrank_span.mpr
            (by rw [Set.finrank, hsp_u, hrange, ← affineDim_def, hX_dim, Fintype.card_fin])
          let emb : {x : Fin (d + 1) // x ≠ 0} → Fin d := fun j ↦ j.1.pred j.2
          rw [show (fun j : {x : Fin (d + 1) // x ≠ 0} ↦ v j.1 -ᵥ v 0) = u ∘ emb by
            ext j; simp [u, emb, vsub_eq_sub]]
          exact hu_li.comp emb fun i j h ↦ Subtype.ext
            (by have := congrArg Fin.succ h; simpa [emb] using this)
        exact ⟨fun _ ↦ v, fun _ j ↦ (e j).2, fun _ ↦ hv_ind,
          fun i j hij ↦ False.elim (hij (by omega))⟩
      · have hd_pos : 1 ≤ d := by
          by_cases hd0 : d = 0
          · subst hd0
            have h1 : X.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
            omega
          · omega
        have : NeZero d := ⟨by omega⟩; have := nontrivial_euclideanSpace hd_pos
        let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (X : Set _)
        have hP : IsPolytope P := ⟨X, rfl⟩
        have hPne : P.Nonempty := ⟨x₀, subset_convexHull ℝ _ hx₀⟩
        obtain ⟨v, hv_ext⟩ : (P.extremePoints ℝ).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, hemp, convexHull_empty])
        have hvX : v ∈ X := extremePoints_convexHull_subset hv_ext
        let X' : Finset (EuclideanSpace ℝ (Fin d)) := X.erase v
        let P' : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (X' : Set _)
        have hX'_card : X'.card = X.card - 1 := Finset.card_erase_of_mem hvX
        have hX'_lat : (X' : Set (EuclideanSpace ℝ (Fin d))) ⊆ (zLattice d : Set _) := fun y hy ↦
          hX_lat (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy)))
        have hPdiff_conv : Convex ℝ (P \ {v}) := by
          rintro x ⟨hxP, hxv⟩ y ⟨hyP, hyv⟩ a b ha hb hab
          refine ⟨hP.convex hxP hyP ha hb hab, fun hmem ↦ ?_⟩
          simp only [mem_singleton_iff] at hxv hyv hmem
          by_cases ha0 : a = 0
          · simp [ha0] at hab; simp [ha0, hab, hyv] at hmem
          · by_cases hb0 : b = 0
            · simp [hb0] at hab; simp [hb0, hab, hxv] at hmem
            · exact hxv (hv_ext.2 hxP hyP ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0),
                lt_of_le_of_ne hb (Ne.symm hb0), hab, hmem⟩)
        have hv_not_P' : v ∉ P' := fun hvP' ↦ (convexHull_min (fun y hy ↦ by
          simp only [X', Finset.coe_erase, mem_sdiff, Finset.mem_coe, mem_singleton_iff] at hy
          exact ⟨subset_convexHull ℝ _ hy.1, hy.2⟩) hPdiff_conv hvP').2 rfl
        have hdim_le : affineDim (X' : Set (EuclideanSpace ℝ (Fin d))) ≤ d :=
          (affineDim_mono (Finset.coe_subset.mpr (Finset.erase_subset v X))).trans_eq hX_dim
        have hdim_ge : d ≤ affineDim (X' : Set (EuclideanSpace ℝ (Fin d))) + 1 := by
          obtain ⟨x₁, hx₁⟩ : X'.Nonempty := Finset.card_pos.mp (by omega)
          have hins : (X : Set (EuclideanSpace ℝ (Fin d))) =
              insert v (X' : Set (EuclideanSpace ℝ (Fin d))) := by ext y; simp [X', hvX]
          have hvec : vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) ≤
              vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))) ⊔
                Submodule.span ℝ {v - x₁} := by
            rw [hins, vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
            rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
            · simp
            · rw [show a -ᵥ b = (x₁ - b) + (a - x₁) by simp [vsub_eq_sub]]
              exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hx₁ hb'))
                (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _)))
            · rw [show a -ᵥ b = (a - x₁) + -(b - x₁) by simp [vsub_eq_sub]]
              exact Submodule.add_mem _ (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ha' hx₁))
                (Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.subset_span
                  (mem_singleton _))))
            · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ha' hb')
          have hsp1 : Module.finrank ℝ (Submodule.span ℝ ({v - x₁} : Set _)) ≤ 1 :=
            (finrank_span_le_card ({v - x₁} : Set _)).trans_eq (by simp)
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq
            (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))))
            (Submodule.span ℝ ({v - x₁} : Set _))
          have hle1 := Submodule.finrank_mono hvec
          have hX_fin : Module.finrank ℝ (vectorSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) = d :=
            (affineDim_def (X : Set (EuclideanSpace ℝ (Fin d)))).symm.trans hX_dim
          have hX'_fin :
              Module.finrank ℝ (vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d)))) ≤ d :=
            (affineDim_def (X' : Set (EuclideanSpace ℝ (Fin d)))).symm.trans_le hdim_le
          rw [affineDim_def]; omega
        rcases eq_or_lt_of_le hdim_le with hdim_eq | hdim_lt
        · obtain ⟨verts', hverts'_mem, hverts'_ind, hverts'_disj⟩ :=
            ih_n X'.card (by omega) X' rfl hX'_lat hdim_eq
          have hP'_ne : P'.Nonempty :=
            let ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < X'.card)
            ⟨y, subset_convexHull ℝ _ hy⟩
          have hP'_poly : IsPolytope P' := ⟨X', rfl⟩
          obtain ⟨_, _, r, l, c, _, hl_ne, hP'_eq⟩ :=
            isCompactPolyhedron_iff_exists_ne_zero_supportingHalfspace.mp
              (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hP'_ne, hP'_poly⟩)
          let valid := Finset.univ.powerset.filter fun J : Finset (Fin r) ↦
            P' = ⋂ j ∈ J, (l j).supportingHalfspace (c j)
          obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
            ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, by simpa using hP'_eq⟩⟩
          have hPJ : P' = ⋂ j ∈ J, (l j).supportingHalfspace (c j) :=
            (Finset.mem_filter.mp hJvalid).2
          obtain ⟨j₀, hj₀, hlv⟩ : ∃ j₀ ∈ J, c j₀ < l j₀ v := by
            by_contra hall; push Not at hall; exact hv_not_P' (by rw [hPJ, mem_iInter₂]; exact hall)
          have hz_ex : ∃ z : EuclideanSpace ℝ (Fin d),
              (∀ j ∈ J.erase j₀, l j z ≤ c j) ∧ c j₀ < l j₀ z := by
            by_contra hall; push Not at hall
            have hmem_v : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Subset.antisymm
                (fun x hx ↦ by rw [hPJ, mem_iInter₂] at hx
                               exact mem_iInter₂.mpr fun j hj ↦ hx j (Finset.mem_of_mem_erase hj))
                (fun x hx ↦ by
                  rw [hPJ, mem_iInter₂]; intro j hj; by_cases hjj₀ : j = j₀
                  · subst hjj₀; exact hall x (mem_iInter₂.mp hx)
                  · exact mem_iInter₂.mp hx j (Finset.mem_erase.mpr ⟨hjj₀, hj⟩))⟩
            linarith [hJmin (J.erase j₀) hmem_v, Finset.card_erase_lt_of_mem hj₀]
          have hP'_dim : affineDim P' = d := by
            dsimp only [P']; rw [affineDim_def, ← direction_affineSpan, affineSpan_convexHull,
              direction_affineSpan, ← affineDim_def, hdim_eq]
          obtain ⟨p₀, hp₀_real_int⟩ :=
            nonempty_interior_of_affineDim_eq hP'_poly.convex hP'_ne hP'_dim
          have hp₀_lt : ∀ j ∈ J, l j p₀ < c j := fun j hj ↦ lt_of_le_of_ne (by
            have h := interior_subset hp₀_real_int; rw [hPJ, mem_iInter₂] at h; exact h j hj)
            fun heq ↦ by
              have hfr : p₀ ∈ frontier ((l j).supportingHalfspace (c j)) := by
                rw [ContinuousLinearMap.frontier_supportingHalfspace (hl_ne j)]; exact heq
              exact hfr.2 (interior_mono (fun x hx ↦ by
                rw [hPJ, mem_iInter₂] at hx; exact hx j hj) hp₀_real_int)
          let F : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ P' | l j₀ x = c j₀}
          have hF : IsFacet P' F := isFacet_of_irredundant_halfspace hl_ne hj₀ hPJ
            ⟨p₀, interior_subset hp₀_real_int, hp₀_lt⟩ hz_ex
          have hF_eq : F = convexHull ℝ ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F) := by
            have hF_poly : IsPolytope F := hP'_poly.of_isFace hF.1
            refine Subset.antisymm ?_
              (convexHull_min inter_subset_right (hF.1.convex hP'_poly.convex))
            calc F = convexHull ℝ (F.extremePoints ℝ) := hF_poly.convexHull_extremePoints
              _ = convexHull ℝ (P'.extremePoints ℝ ∩ F) := by rw [hF.1.extremePoints_eq]
              _ ⊆ convexHull ℝ ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F) :=
                  convexHull_mono (inter_subset_inter_left _ extremePoints_convexHull_subset)
          have hXF_dim : affineDim ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F) = d - 1 := by
            have h1 : affineDim ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F) = affineDim F := by
              rw [affineDim_def, ← direction_affineSpan, ← affineSpan_convexHull, ← hF_eq,
                direction_affineSpan, ← affineDim_def]
            rw [h1]; have := hF.2.2.2; omega
          obtain ⟨u₀, hu₀⟩ : ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, convexHull_empty] at hF_eq; exact hF.2.1.ne_empty hF_eq
          have hsp_XF : vectorSpan ℝ ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F) =
              Submodule.span ℝ ((fun u ↦ u - u₀) '' ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F)) :=
            (vectorSpan_eq_span_vsub_set_right ℝ hu₀).trans rfl
          obtain ⟨w₀, hw₀_li, hw₀_mem⟩ :=
            (Submodule.le_finrank_span_iff_exists_linearIndependent (𝕜 := ℝ)
              (s := (fun u ↦ u - u₀) '' ((X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F))
              (n := d - 1)).mp (by rw [← hsp_XF, ← affineDim_def, hXF_dim])
          choose u_tail hu_tail hu_eq using fun k : Fin (d - 1) ↦ hw₀_mem k
          let u : Fin d → EuclideanSpace ℝ (Fin d) :=
            fun i ↦ (Fin.cons u₀ u_tail : Fin ((d - 1) + 1) → _) ⟨i.val, by omega⟩
          have hu_mem : ∀ k, u k ∈ (X' : Set (EuclideanSpace ℝ (Fin d))) ∩ F := fun k ↦ by
            dsimp only [u]; rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
            · rw [show (⟨k.val, by omega⟩ : Fin ((d - 1) + 1)) = 0 from Fin.ext hk0,
                Fin.cons_zero]; exact hu₀
            · rw [show (⟨k.val, by omega⟩ : Fin ((d - 1) + 1)) =
                Fin.succ ⟨k.val - 1, by omega⟩ from Fin.ext (by simp; omega), Fin.cons_succ]
              exact hu_tail _
          let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons v u
          have hw_ind : AffineIndependent ℝ w := by
            have hu_aff : AffineIndependent ℝ u := by
              rw [affineIndependent_iff_linearIndependent_vsub ℝ u 0]
              let emb : {x : Fin d // x ≠ 0} → Fin (d - 1) := fun j ↦ ⟨j.1.val - 1, by omega⟩
              have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (Fin.ext (by
                have h1 := congrArg Fin.val h; dsimp [emb] at h1
                have ha' : a.1.val ≠ 0 := fun h0 ↦ a.2 (Fin.ext h0)
                have hb' : b.1.val ≠ 0 := fun h0 ↦ b.2 (Fin.ext h0); omega))
              have hcomp : (fun j : {x : Fin d // x ≠ 0} ↦ u j.1 -ᵥ u 0) = w₀ ∘ emb := by
                ext j; have hj0 : j.1.val ≠ 0 := fun h0 ↦ j.2 (Fin.ext h0)
                have hj_eq : (⟨j.1.val, by omega⟩ : Fin ((d - 1) + 1)) =
                    Fin.succ ⟨j.1.val - 1, by omega⟩ := Fin.ext (by simp; omega)
                have h0_eq : (⟨(0 : Fin d).val, by omega⟩ : Fin ((d - 1) + 1)) = 0 := Fin.ext rfl
                simp only [Function.comp_apply, u, vsub_eq_sub, hj_eq, h0_eq, Fin.cons_succ,
                  Fin.cons_zero, emb]
                exact congrFun (congrArg WithLp.ofLp (hu_eq ⟨j.1.val - 1, by omega⟩)) _
              rw [hcomp]; exact hw₀_li.comp emb hemb
            exact affineIndependent_cons_of_strongDual hu_aff (l j₀)
              (fun k ↦ (hu_mem k).2.2) (ne_of_gt hlv)
          have hΔnew_P' : volume (convexHull ℝ (Set.range w) ∩ P') = 0 := by
            refine measure_mono_null (fun x ⟨hxw, hxP'⟩ ↦ ?_)
              (volume_setOf_strongDual_eq_zero (l j₀) (hl_ne j₀) (c j₀))
            change l j₀ x = c j₀
            have hle_c : l j₀ x ≤ c j₀ :=
              ContinuousLinearMap.mem_supportingHalfspace_iff.mp
                (mem_iInter₂.mp (hPJ ▸ hxP') j₀ hj₀)
            have hge_c : c j₀ ≤ l j₀ x := convexHull_min
              (by rintro _ ⟨k, rfl⟩; exact Fin.cases hlv.le (fun m ↦ (hu_mem m).2.2.ge) k)
              ((convex_Ici (c j₀)).linear_preimage (l j₀).toLinearMap) hxw
            exact le_antisymm hle_c hge_c
          let e_idx : Fin (X.card - d) ≃ Fin ((X'.card - d) + 1) := finCongr (by omega)
          let verts_raw : Fin ((X'.card - d) + 1) → Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
            Fin.cons w verts'
          refine ⟨fun i ↦ verts_raw (e_idx i), fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
          · dsimp only [verts_raw]; generalize e_idx i = ki
            induction ki using Fin.cases with
            | zero =>
              simp only [Fin.cons_zero]; refine Fin.cases (Finset.mem_coe.mpr hvX) (fun k ↦
                Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp (hu_mem k).1))) j
            | succ i' =>
              simp only [Fin.cons_succ]; exact Finset.mem_coe.mpr
                (Finset.mem_of_mem_erase (Finset.mem_coe.mp (hverts'_mem i' j)))
          · dsimp only [verts_raw]; generalize e_idx i = ki
            induction ki using Fin.cases with
            | zero => simp only [Fin.cons_zero]; exact hw_ind
            | succ i' => simp only [Fin.cons_succ]; exact hverts'_ind i'
          · have hij' : e_idx i ≠ e_idx j := e_idx.injective.ne hij
            dsimp only [verts_raw]
            generalize e_idx i = ki at hij' ⊢; generalize e_idx j = kj at hij' ⊢
            induction ki using Fin.cases with
            | zero =>
              induction kj using Fin.cases with
              | zero => exact False.elim (hij' rfl)
              | succ j' =>
                simp only [Fin.cons_zero, Fin.cons_succ]
                exact measure_mono_null (inter_subset_inter_right _ (convexHull_min
                  (Set.range_subset_iff.mpr fun k ↦ subset_convexHull ℝ _ (hverts'_mem j' k))
                  (convex_convexHull ℝ _))) hΔnew_P'
            | succ i' =>
              induction kj using Fin.cases with
              | zero =>
                simp only [Fin.cons_zero, Fin.cons_succ]; rw [inter_comm]
                exact measure_mono_null (inter_subset_inter_right _ (convexHull_min
                  (Set.range_subset_iff.mpr fun k ↦ subset_convexHull ℝ _ (hverts'_mem i' k))
                  (convex_convexHull ℝ _))) hΔnew_P'
              | succ j' =>
                simp only [Fin.cons_succ]
                exact hverts'_disj i' j' (fun h ↦ hij' (by simp [h]))
        · have hdim_m : affineDim (X' : Set (EuclideanSpace ℝ (Fin d))) = d - 1 := by omega
          set m := d - 1
          have hm_succ : m + 1 = d := by omega
          obtain ⟨x₁, hx₁⟩ : X'.Nonempty := Finset.card_pos.mp (by omega)
          let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
            vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d)))
          have hW_dim : Module.finrank ℝ W = m := by rw [← affineDim_def, hdim_m]
          let zMap : (Fin d → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin d) :=
            { toFun := zLatticeVec, map_add' := zLatticeVec_add,
              map_smul' := fun c k ↦ by ext i; simp [zLatticeVec_apply, zsmul_eq_mul] }
          let L₀ : Submodule ℤ (Fin d → ℤ) := (W.restrictScalars ℤ).comap zMap
          set n₀ := Module.finrank ℤ L₀
          let bL : Module.Basis (Fin n₀) ℤ L₀ := Module.finBasis ℤ L₀
          let uL : Fin n₀ → EuclideanSpace ℝ (Fin d) := fun j ↦ zLatticeVec (bL j).1
          have hW_le_span : W ≤ Submodule.span ℝ (Set.range uL) := by
            dsimp only [W]
            rw [vectorSpan_eq_span_vsub_set_right ℝ hx₁, Submodule.span_le]
            rintro _ ⟨x, hx, rfl⟩; simp only [vsub_eq_sub]
            obtain ⟨k, hk⟩ := (zLattice d).sub_mem (hX'_lat hx) (hX'_lat hx₁)
            have hkL : k ∈ L₀ := by
              change zLatticeVec k ∈ W; rw [hk]; exact vsub_mem_vectorSpan ℝ hx hx₁
            have hk_sum : k = ∑ j, (bL.repr ⟨k, hkL⟩ j • (bL j).1) := by
              have h1 := congrArg Subtype.val (bL.sum_repr ⟨k, hkL⟩).symm
              simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
            rw [← hk, hk_sum]; change zMap (∑ j, (bL.repr ⟨k, hkL⟩ j • (bL j).1)) ∈ _
            rw [map_sum]
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            rw [show zMap (bL.repr ⟨k, hkL⟩ j • (bL j).1) =
                ((bL.repr ⟨k, hkL⟩ j : ℤ) : ℝ) • uL j by
              ext i; simp [zMap, uL, zLatticeVec_apply, zsmul_eq_mul]]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
          have hm_le_n₀ : m ≤ n₀ := by
            rw [← hW_dim]; exact (Submodule.finrank_mono hW_le_span).trans
              ((finrank_span_le_card (Set.range uL)).trans
                (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)))
          have hn₀_le_d : n₀ ≤ d := by
            simpa using (bL.linearIndependent.map' L₀.subtype
              (Submodule.ker_subtype L₀)).fintype_card_le_finrank
          have hn₀_ne_d : n₀ ≠ d := by
            intro hn₀d
            have hli : LinearIndependent ℤ (fun j : Fin d ↦ (bL ⟨j.val, by omega⟩).1) :=
              (bL.linearIndependent.map' L₀.subtype (Submodule.ker_subtype L₀)).comp
                (fun j : Fin d ↦ (⟨j.val, by omega⟩ : Fin n₀)) (fun a b h ↦ Fin.ext (Fin.mk.inj h))
            let Mℝ : Matrix (Fin d) (Fin d) ℝ :=
              (Matrix.of fun i j ↦ (bL ⟨j.val, by omega⟩).1 i).map (Int.cast : ℤ → ℝ)
            have hdetℝ : Mℝ.det ≠ 0 := by
              have hmap : Mℝ = (Int.castRingHom ℝ).mapMatrix
                  (Matrix.of fun i j ↦ (bL ⟨j.val, by omega⟩).1 i) := rfl
              rw [hmap, ← RingHom.map_det]
              exact Int.cast_ne_zero.mpr (det_matrix_ne_zero_of_linearIndependent_int hli)
            let e_lin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' Mℝ |>.linearEquivOfInjective
              (Matrix.mulVec_injective_of_isUnit
                ((Matrix.isUnit_iff_isUnit_det Mℝ).mpr (isUnit_iff_ne_zero.mpr hdetℝ))) rfl
            have hW_top : W = ⊤ := by
              rw [eq_top_iff]; intro w _
              let c : Fin d → ℝ := e_lin.symm (WithLp.ofLp w)
              have hc : w = ∑ j : Fin d, c j • uL ⟨j.val, by omega⟩ := by
                ext i
                have h1 : (Matrix.mulVec Mℝ c) i = (WithLp.ofLp w) i :=
                  congrFun (e_lin.apply_symm_apply (WithLp.ofLp w)) i
                rw [← h1]
                simp [Matrix.mulVec, dotProduct, Mℝ, uL, zLatticeVec_apply, mul_comm]
              rw [hc]; exact W.sum_mem fun j _ ↦ W.smul_mem _ (bL ⟨j.val, by omega⟩).2
            have : m = d := by rw [← hW_dim, hW_top, finrank_top, finrank_euclideanSpace_fin]
            omega
          have hn₀_eq_m : n₀ = m := by omega
          let b_emb : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ uL ⟨j.val, by omega⟩
          have hb_emb_li : LinearIndependent ℝ b_emb := by
            refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
            have hsp_eq : Submodule.span ℝ (Set.range b_emb) = W := le_antisymm
              (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (bL ⟨j.val, by omega⟩).2))
              (hW_le_span.trans (Submodule.span_le.mpr (by
                rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨(⟨j.val, by omega⟩ : Fin m), rfl⟩)))
            rw [Set.finrank, hsp_eq, hW_dim, Fintype.card_fin]
          let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
            { toFun := fun y ↦ ∑ j : Fin m, y j • b_emb j,
              map_add' := fun y₁ y₂ ↦ by simp [add_smul, Finset.sum_add_distrib],
              map_smul' := fun r y ↦ by simp [mul_smul, Finset.smul_sum] }
          have hT_inj : Function.Injective T := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
            rw [LinearMap.mem_ker] at hy; ext j
            exact Fintype.linearIndependent_iff.mp hb_emb_li y hy j
          let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) := fun y ↦ x₁ + T y
          have hφ_inj : Function.Injective φ := (add_right_injective x₁).comp hT_inj
          have hX'_pre : ∀ x ∈ X', ∃ k : Fin m → ℤ, φ (zLatticeVec k) = x := by
            intro x hx
            obtain ⟨k, hk⟩ := (zLattice d).sub_mem (hX'_lat hx) (hX'_lat hx₁)
            have hkL : k ∈ L₀ := by
              change zLatticeVec k ∈ W; rw [hk]; exact vsub_mem_vectorSpan ℝ hx hx₁
            refine ⟨fun j ↦ bL.repr ⟨k, hkL⟩ ⟨j.val, by omega⟩, ?_⟩
            have hk_rep : k = ∑ j : Fin m,
                bL.repr ⟨k, hkL⟩ ⟨j.val, by omega⟩ • (bL ⟨j.val, by omega⟩).1 := by
              have hsum := congrArg Subtype.val (bL.sum_repr ⟨k, hkL⟩).symm
              dsimp only at hsum; conv_lhs => rw [hsum]
              simp only [Submodule.coe_sum, SetLike.val_smul]
              exact Finset.sum_nbij (fun j : Fin n₀ ↦ (⟨j.val, by omega⟩ : Fin m))
                (fun _ _ ↦ Finset.mem_univ _) (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
                (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
            have hzk : zLatticeVec (∑ j : Fin m,
                bL.repr ⟨k, hkL⟩ ⟨j.val, by omega⟩ • (bL ⟨j.val, by omega⟩).1) = x - x₁ := by
              rw [← hk_rep, hk]
            have hT_val : T (zLatticeVec fun j ↦ bL.repr ⟨k, hkL⟩ ⟨j.val, by omega⟩) = x - x₁ := by
              rw [← hzk]; change ∑ j : Fin m, _ • b_emb j =
                zMap (∑ j : Fin m, bL.repr ⟨k, hkL⟩ ⟨j.val, by omega⟩ • (bL ⟨j.val, by omega⟩).1)
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              ext i; simp [zMap, b_emb, uL, zLatticeVec_apply, zsmul_eq_mul]
            simp [φ, hT_val]
          choose kY hkY using fun x : {x // x ∈ X'} ↦ hX'_pre x.1 x.2
          let Y : Finset (EuclideanSpace ℝ (Fin m)) := X'.attach.image fun x ↦ zLatticeVec (kY x)
          have hY_img : φ '' (Y : Set (EuclideanSpace ℝ (Fin m))) =
              (X' : Set (EuclideanSpace ℝ (Fin d))) := by
            ext x; simp only [Y, Finset.coe_image, Finset.coe_attach, mem_image, mem_univ, true_and,
              Subtype.exists, Finset.mem_coe]
            exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [hkY ⟨z, hz⟩]; exact hz,
              fun hx ↦ ⟨zLatticeVec (kY ⟨x, hx⟩), ⟨x, hx, rfl⟩, hkY ⟨x, hx⟩⟩⟩
          have hY_card : Y.card = X'.card := by
            rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset X', ← hY_img,
              Set.ncard_image_of_injective _ hφ_inj]
          have hY_lat : (Y : Set (EuclideanSpace ℝ (Fin m))) ⊆
              (zLattice m : Set (EuclideanSpace ℝ (Fin m))) := by
            intro y hy
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            exact ⟨kY x, rfl⟩
          have hY_dim : affineDim (Y : Set (EuclideanSpace ℝ (Fin m))) = m := by
            have hmap_sp : (vectorSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin m)))).map T =
                vectorSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))) := by
              rw [← hY_img, vectorSpan_def, vectorSpan_def, Submodule.map_span]
              congr 1; ext z; simp only [mem_image, mem_vsub, vsub_eq_sub, φ]
              exact ⟨by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
                        exact ⟨x₁ + T a, ⟨a, ha, rfl⟩, x₁ + T b, ⟨b, hb, rfl⟩, by simp [map_sub]⟩,
                by rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
                   exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by simp [map_sub]⟩⟩
            have hfin_eq : Module.finrank ℝ (vectorSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin m)))) =
                Module.finrank ℝ ((vectorSpan ℝ (Y : Set (EuclideanSpace ℝ (Fin m)))).map T) :=
              (Submodule.equivMapOfInjective T hT_inj _).finrank_eq
            rw [affineDim_def, hfin_eq, hmap_sp, ← affineDim_def, hdim_m]
          obtain ⟨vertsY, hvertsY_mem, hvertsY_ind, hvertsY_disj⟩ :=
            ih_d m (by omega) Y.card Y rfl hY_lat hY_dim
          have hv_not_W : v - x₁ ∉ W := fun hmem ↦ by
            have hv_in : v ∈ affineSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))) := by
              dsimp only [W] at hmem
              have h := AffineSubspace.vadd_mem_of_mem_direction
                (direction_affineSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))) ▸ hmem)
                (subset_affineSpan ℝ _ hx₁)
              rwa [vadd_eq_add, sub_add_cancel] at h
            have hspan_eq : affineSpan ℝ (X : Set (EuclideanSpace ℝ (Fin d))) =
                affineSpan ℝ (X' : Set (EuclideanSpace ℝ (Fin d))) := by
              have hins : (X : Set (EuclideanSpace ℝ (Fin d))) =
                  insert v (X' : Set (EuclideanSpace ℝ (Fin d))) := by ext y; simp [X', hvX]
              rw [hins]; exact le_antisymm (affineSpan_le.mpr (Set.insert_subset hv_in
                (subset_affineSpan ℝ _))) (affineSpan_mono ℝ (Set.subset_insert v _))
            have hdim_eq' : affineDim (X : Set (EuclideanSpace ℝ (Fin d))) =
                affineDim (X' : Set (EuclideanSpace ℝ (Fin d))) := by
              rw [affineDim_def, ← direction_affineSpan, hspan_eq,
                direction_affineSpan, ← affineDim_def]
            omega
          obtain ⟨f_sep, hfv_sep, hfW_sep⟩ := Submodule.exists_le_ker_of_notMem hv_not_W
          let h_func : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
            ((f_sep (v - x₁))⁻¹ • f_sep).toContinuousLinearMap
          have hh_v : h_func v = h_func x₁ + 1 := by
            have h1 : h_func (v - x₁) = 1 := by
              change (f_sep (v - x₁))⁻¹ * f_sep (v - x₁) = 1; exact inv_mul_cancel₀ hfv_sep
            rw [map_sub] at h1; linarith
          have hh_phi : ∀ y : EuclideanSpace ℝ (Fin m), h_func (x₁ + T y) = h_func x₁ := fun y ↦ by
            have hf0 : f_sep (T y) = 0 := LinearMap.mem_ker.mp (hfW_sep (by
              change ∑ j : Fin m, y j • b_emb j ∈ W
              exact W.sum_mem fun j _ ↦ W.smul_mem _ (bL ⟨j.val, by omega⟩).2))
            have h0 : h_func (T y) = 0 := by
              change (f_sep (v - x₁))⁻¹ * f_sep (T y) = 0; rw [hf0, mul_zero]
            simp [map_add, h0]
          let e_idx : Fin (X.card - d) ≃ Fin (Y.card - m) := finCongr (by omega)
          let mkVerts : Fin (Y.card - m) → Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
            fun i ↦ Fin.cons v (fun k : Fin d ↦ φ (vertsY i ⟨k.val, by omega⟩))
          refine ⟨fun i ↦ mkVerts (e_idx i), fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
          · refine Fin.cases (Finset.mem_coe.mpr hvX) (fun k ↦ ?_) j
            have hy_mem : φ (vertsY (e_idx i) ⟨k.val, by omega⟩) ∈ (X' : Set _) :=
              hY_img ▸ mem_image_of_mem φ (hvertsY_mem (e_idx i) ⟨k.val, by omega⟩)
            exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hy_mem))
          · set i' := e_idx i
            have hindY : AffineIndependent ℝ (fun k : Fin d ↦ φ (vertsY i' ⟨k.val, by omega⟩)) := by
              rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
              have h0 := (affineIndependent_iff_linearIndependent_vsub ℝ (vertsY i') 0).mp
                (hvertsY_ind i')
              let emb : {x : Fin d // x ≠ 0} → {x : Fin (m + 1) // x ≠ 0} :=
                fun x ↦ ⟨⟨x.1.val, by omega⟩, fun h ↦ x.2 (Fin.ext (Fin.mk.inj h))⟩
              have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (Fin.ext (by
                have := congrArg (fun z : {x : Fin (m + 1) // x ≠ 0} ↦ z.1.val) h
                simpa [emb] using this))
              simp only [show (⟨(0 : Fin d).val, by omega⟩ : Fin (m + 1)) = 0 from Fin.ext rfl]
              have hcomp : (fun x : {x : Fin d // x ≠ 0} ↦
                  φ (vertsY i' ⟨x.1.val, by omega⟩) -ᵥ φ (vertsY i' 0)) =
                  T ∘ (fun y : {x : Fin (m + 1) // x ≠ 0} ↦
                    vertsY i' y.1 -ᵥ vertsY i' 0) ∘ emb := by
                ext x; simp [φ, emb, vsub_eq_sub, map_sub]
              rw [hcomp]; exact (h0.comp emb hemb).map' T (LinearMap.ker_eq_bot.mpr hT_inj)
            exact affineIndependent_cons_of_strongDual hindY h_func (fun _ ↦ hh_phi _) (by linarith)
          · set i' := e_idx i; set j' := e_idx j; have hij' : i' ≠ j' := e_idx.injective.ne hij
            have hrange_cone (a : Fin (Y.card - m)) : convexHull ℝ (Set.range (mkVerts a)) =
                convexHull ℝ (insert v (φ '' convexHull ℝ (Set.range (vertsY a)))) := by
              have hset : Set.range (mkVerts a) = insert v (φ '' Set.range (vertsY a)) := by
                ext z; simp only [mem_range, mem_insert_iff, mem_image, mkVerts]
                exact ⟨by rintro ⟨k, rfl⟩
                          exact Fin.cases (Or.inl rfl) (fun l ↦ Or.inr ⟨vertsY a ⟨l.val, by omega⟩,
                            ⟨⟨l.val, by omega⟩, rfl⟩, rfl⟩) k,
                  by rintro (rfl | ⟨_, ⟨l, rfl⟩, rfl⟩); · exact ⟨0, rfl⟩
                     · exact ⟨Fin.succ ⟨l.val, by omega⟩, rfl⟩⟩
              let φA : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
                { toFun := φ, linear := T,
                  map_vadd' := fun p w ↦ by simp only [φ, vadd_eq_add, map_add]; abel }
              have himgA : φ '' convexHull ℝ (Set.range (vertsY a)) =
                  convexHull ℝ (φ '' Set.range (vertsY a)) :=
                AffineMap.image_convexHull φA (Set.range (vertsY a))
              rw [hset, himgA]
              exact Subset.antisymm
                (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ _)))
                (convexHull_min (Set.insert_subset (subset_convexHull ℝ _ (mem_insert v _))
                  (convexHull_mono (Set.subset_insert v _))) (convex_convexHull ℝ _))
            rw [hrange_cone i', hrange_cone j']
            exact cone_inter_volume_eq_zero hm_succ v T hT_inj x₁ h_func hh_phi hh_v
              (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull ℝ)
              ⟨vertsY i' 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
              (convex_convexHull ℝ _) ⟨vertsY j' 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
              (hvertsY_disj i' j' hij')

/-- Volume lower bound in terms of total lattice points (`\label{thm:volume-lattice_point}`). -/
theorem volume_convexHull_zLattice_ge {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_lat : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆ (zLattice d : Set (EuclideanSpace ℝ (Fin d))))
    (hX_dim : affineDim (X : Set (EuclideanSpace ℝ (Fin d))) = d) :
    ((X.card - d : ℕ) : ℝ) / (Nat.factorial d : ℝ) ≤
      volume.real (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨verts, hverts_mem, hverts_ind, hverts_disj⟩ :=
    exists_lattice_simplex_decomposition d X.card X rfl hX_lat hX_dim
  let Δ : Fin (X.card - d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ convexHull ℝ (Set.range (verts i))
  have hΔ_sub : ∀ i, Δ i ⊆ convexHull ℝ (X : Set _) := fun i ↦ convexHull_min
    (Set.range_subset_iff.mpr fun j ↦ subset_convexHull ℝ _ (hverts_mem i j))
    (convex_convexHull ℝ _)
  have hΔ_meas : ∀ i, MeasurableSet (Δ i) := fun i ↦
    ((Set.finite_range (verts i)).isCompact_convexHull ℝ).measurableSet
  have hΔ_fin : ∀ i, volume (Δ i) ≠ ⊤ := fun i ↦
    ((Set.finite_range (verts i)).isCompact_convexHull ℝ).measure_lt_top.ne
  have hunion_vol : volume (⋃ i, Δ i) = ∑ i, volume (Δ i) := by
    have hfin : ∀ s : Finset (Fin (X.card - d)), volume (⋃ i ∈ s, Δ i) = ∑ i ∈ s, volume (Δ i) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
        have hinter0 : volume (Δ a ∩ ⋃ b ∈ s'.val, Δ b) = 0 := by
          change volume (Δ a ∩ ⋃ i ∈ s', Δ i) = 0; rw [Set.inter_iUnion₂]
          exact (measure_biUnion_null_iff s'.countable_toSet).mpr fun i hi ↦
            hverts_disj a i (fun h ↦ ha (h ▸ hi))
        have hadd := measure_union_add_inter (μ := volume) (Δ a)
          (MeasurableSet.biUnion s'.countable_toSet fun i _ ↦ hΔ_meas i)
        rwa [hinter0, add_zero] at hadd
    simpa using hfin Finset.univ
  have hconv_fin : volume (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ :=
    ((Finset.finite_toSet X).isCompact_convexHull ℝ).measure_lt_top.ne
  calc ((X.card - d : ℕ) : ℝ) / (Nat.factorial d : ℝ)
      = ∑ _ : Fin (X.card - d), ((Nat.factorial d : ℝ))⁻¹ := by simp [div_eq_mul_inv]
    _ ≤ ∑ i : Fin (X.card - d), volume.real (Δ i) :=
        Finset.sum_le_sum fun i _ ↦
          volume_lattice_simplex_ge (hverts_ind i) fun j ↦ hX_lat (hverts_mem i j)
    _ = volume.real (⋃ i, Δ i) := by
        rw [measureReal_def, hunion_vol, ENNReal.toReal_sum fun i _ ↦ hΔ_fin i]; rfl
    _ ≤ volume.real (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin d)))) :=
        measureReal_mono (Set.iUnion_subset hΔ_sub) hconv_fin
end LatticePointsBound

/-! ### 3. Ball volume upper bound and ordered norm lower bound -/
section OrderedNormBound

/-- Volume upper bound for `convexHull ℝ (insert 0 (Set.range h))` inside a ball of radius `R`. -/
theorem volume_convexHull_insert_zero_le {d k : ℕ}
    (h : Fin k → EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) (hbd : ∀ i, ‖h i‖ ≤ R) :
    volume.real (convexHull ℝ (insert 0 (Set.range h))) ≤
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ d := by
  have hsub : convexHull ℝ (insert 0 (Set.range h)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    refine convexHull_min ?_ (convex_closedBall 0 R)
    rintro _ (rfl | ⟨i, rfl⟩); · exact Metric.mem_closedBall_self hR
    · simpa [dist_zero_right] using hbd i
  have hball_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · congr 1; ext x; simp [Subsingleton.elim x 0]
    · have := nontrivial_euclideanSpace hd_pos
      refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
      rw [← Metric.ball_union_sphere]
      exact (measure_union_le _ _).trans_eq (by rw [Measure.addHaar_sphere volume _ _, add_zero])
  calc volume.real (convexHull ℝ (insert 0 (Set.range h)))
      ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
        measureReal_mono hsub measure_closedBall_lt_top.ne
    _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ d := by
        rw [measureReal_def, Measure.addHaar_closedBall volume _ hR, hball_eq,
          finrank_euclideanSpace_fin, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hR d), mul_comm]; rfl

/-- Lower bound on `‖h ℓ‖` when `h 0, …, h ℓ` are nondecreasing, nonzero, distinct lattice
vectors spanning `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_ordered_ge_of_span_top {d k ℓ : ℕ} (hd : 1 ≤ d) (hℓ : ℓ < k)
    (h : Fin k → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective h)
    (hlat : ∀ i, h i ∈ (zLattice d : Set (EuclideanSpace ℝ (Fin d))))
    (hne : ∀ i, h i ≠ 0) (hmono : Monotone (fun i ↦ ‖h i‖))
    (hspan : Submodule.span ℝ (Set.range (fun j : Fin (ℓ + 1) ↦ h ⟨j.val, by omega⟩)) = ⊤) :
    (((ℓ + 2 - d : ℕ) : ℝ) / ((Nat.factorial d : ℝ) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ ((1 : ℝ) / d) ≤
      ‖h ⟨ℓ, hℓ⟩‖ := by
  classical
  let f : Fin (ℓ + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ h ⟨j.val, by omega⟩
  have hfinj : Function.Injective f := fun i j hij ↦ Fin.ext (Fin.mk.inj (hinj hij))
  let X : Finset (EuclideanSpace ℝ (Fin d)) := insert 0 (Finset.univ.image f)
  have h0_not : (0 : EuclideanSpace ℝ (Fin d)) ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro j; exact hne _
  have hX_card : X.card = ℓ + 2 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hfinj,
      Finset.card_fin]
  have hX_coe : (X : Set (EuclideanSpace ℝ (Fin d))) = insert 0 (Set.range f) := by ext x; simp [X]
  have hX_lat : (X : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hX_coe]; rintro _ (rfl | ⟨j, rfl⟩); · exact (zLattice d).zero_mem
    · exact hlat _
  have hX_dim : affineDim (X : Set (EuclideanSpace ℝ (Fin d))) = d := by
    rw [affineDim_def, hX_coe, vectorSpan_eq_span_vsub_set_right ℝ (mem_insert 0 _),
      show (fun x ↦ x -ᵥ (0 : EuclideanSpace ℝ (Fin d))) '' insert 0 (Set.range f) =
        insert 0 (Set.range f) by ext x; simp [vsub_eq_sub],
      Submodule.span_insert_zero, hspan, finrank_top, finrank_euclideanSpace_fin]
  have hlow := volume_convexHull_zLattice_ge hX_lat hX_dim; rw [hX_card, hX_coe] at hlow
  have hup := volume_convexHull_insert_zero_le f (norm_nonneg (h ⟨ℓ, hℓ⟩)) fun j ↦
    hmono (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.2))
  have hvolB_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hchain : ((ℓ + 2 - d : ℕ) : ℝ) / ((Nat.factorial d : ℝ) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤ ‖h ⟨ℓ, hℓ⟩‖ ^ d := by
    rw [div_mul_eq_div_div, div_le_iff₀ hvolB_pos, mul_comm]; exact hlow.trans hup
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (((ℓ + 2 - d : ℕ) : ℝ) / ((Nat.factorial d : ℝ) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) ^ ((1 : ℝ) / d)
      ≤ (‖h ⟨ℓ, hℓ⟩‖ ^ d) ^ ((1 : ℝ) / d) :=
        Real.rpow_le_rpow (by positivity) hchain (by positivity)
    _ = ‖h ⟨ℓ, hℓ⟩‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
          mul_inv_cancel₀ hd_ne, Real.rpow_one]

end OrderedNormBound

/-! ### 4. Reverse isoperimetric inequality and facet surface area -/

section ReverseIsoperimetric

/-- Dimensional constant `d^d · Vol(B_1)^{1/d}` in the reverse isoperimetric inequality
(`\label{sec:reverse-isoperimetric}`). -/
noncomputable def reverseIsoperimetricConst (d : ℕ) : ℝ :=
  (d : ℝ) ^ d * (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((1 : ℝ) / d)

/-- Definitional unfolding of `reverseIsoperimetricConst`. -/
theorem reverseIsoperimetricConst_def (d : ℕ) :
    reverseIsoperimetricConst d = (d : ℝ) ^ d *
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((1 : ℝ) / d) := rfl

/-- Reverse isoperimetric inequality via John's ellipsoid theorem
(`\label{sec:reverse-isoperimetric}`). -/
theorem exists_volumePreserving_surfaceArea_le {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_conv : Convex ℝ C) (hC_comp : IsCompact C) (hC_int : (interior C).Nonempty) :
    ∃ A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      |LinearMap.det A.toLinearMap| = 1 ∧
      (μHE[d - 1] (frontier (A '' C))).toReal ≤
        reverseIsoperimetricConst d * (volume.real (A '' C)) ^ (((d : ℝ) - 1) / d) := by
  have := nontrivial_euclideanSpace hd
  obtain ⟨e, hinner, houter, _⟩ := exists_affineEquiv_john_ellipsoid hC_conv hC_comp hC_int
  rw [finrank_euclideanSpace_fin] at houter
  let L₀ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := e.linear
  have he_img : e '' C = (fun x ↦ e 0 + x) '' (L₀ '' C) := by
    have he_eq (x : EuclideanSpace ℝ (Fin d)) : e x = e 0 + e.linear x := by
      simpa [vadd_eq_add, add_comm] using e.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
    ext y; simp only [mem_image, L₀]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨e.linear x, ⟨x, hx, rfl⟩, (he_eq x).symm⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, he_eq x⟩⟩
  have he_conv : Convex ℝ (e '' C) := hC_conv.affine_image e.toAffineMap
  have he_int : (interior (e '' C)).Nonempty :=
    ⟨0, interior_mono (ball_subset_closedBall.trans hinner)
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self one_pos)⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have he_front : μHE[d - 1] (frontier (e '' C)) ≤
      μHE[d - 1] (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) d)) := by
    have hle := he_conv.euclideanHausdorffMeasure_frontier_le_of_subset
      (convex_closedBall 0 (d : ℝ)) he_int isBounded_closedBall houter
    rwa [finrank_euclideanSpace_fin] at hle
  have hball_front :
      μHE[d - 1] (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) d)) =
        ENNReal.ofReal ((d : ℝ) ^ d *
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
    have hfr_eq : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) d) =
        frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) d) := by
      rw [frontier_closedBall _ hd_pos.ne', frontier_ball _ hd_pos.ne']
    have hper := (convex_ball (0 : EuclideanSpace ℝ (Fin d))
      (d : ℝ)).perimeter_eq_euclideanHausdorffMeasure_frontier isOpen_ball
    rw [finrank_euclideanSpace_fin] at hper
    have hball_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      le_antisymm (measure_mono Metric.ball_subset_closedBall) (by
        rw [← Metric.ball_union_sphere]
        exact (measure_union_le _ _).trans_eq (by rw [Measure.addHaar_sphere volume _ _, add_zero]))
    have hpow_eq :
        (d : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) ^ (d - 1)) = ENNReal.ofReal ((d : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
        ← pow_succ', Nat.sub_add_cancel hd]
    rw [hfr_eq, ← hper,
      TauCeti.perimeter_ball (μ := volume) (E := EuclideanSpace ℝ (Fin d)) (c := 0) hd_pos,
      finrank_euclideanSpace_fin, hball_eq, hpow_eq, measureReal_def,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have hL₀_front : μHE[d - 1] (frontier (L₀ '' C)) = μHE[d - 1] (frontier (e '' C)) := by
    have hfr : (Homeomorph.addLeft (e 0)) '' frontier (L₀ '' C) = frontier (e '' C) := by
      rw [(Homeomorph.addLeft (e 0)).image_frontier]; congr 1; exact he_img.symm
    rw [← hfr]; exact ((isometry_add_left (e 0)).euclideanHausdorffMeasure_image _).symm
  have hL₀_vol : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume.real (L₀ '' C) := by
    have he_vol : volume.real (e '' C) = volume.real (L₀ '' C) := by
      have hvadd : e '' C = e 0 +ᵥ (L₀ '' C) := by
        rw [he_img]; ext z; simp only [mem_image, mem_vadd_set, vadd_eq_add]
      rw [hvadd, measureReal_def, measure_vadd]; rfl
    rw [← he_vol]
    exact measureReal_mono hinner
      (hC_comp.image e.toContinuousAffineEquiv.continuous).measure_lt_top.ne
  have hL₀_ineq : (μHE[d - 1] (frontier (L₀ '' C))).toReal ≤
      reverseIsoperimetricConst d * (volume.real (L₀ '' C)) ^ (((d : ℝ) - 1) / d) := by
    have h1 : (μHE[d - 1] (frontier (L₀ '' C))).toReal ≤
        (d : ℝ) ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [hL₀_front]
      have hto := ENNReal.toReal_mono (hball_front ▸ ENNReal.ofReal_ne_top)
        (he_front.trans_eq hball_front)
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto
    have hvolB_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    have hpow_mono : (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
        (((d : ℝ) - 1) / d) ≤ (volume.real (L₀ '' C)) ^ (((d : ℝ) - 1) / d) :=
      Real.rpow_le_rpow hvolB_pos.le hL₀_vol
        (div_nonneg (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]) hd_pos.le)
    calc (μHE[d - 1] (frontier (L₀ '' C))).toReal
        ≤ (d : ℝ) ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := h1
      _ = reverseIsoperimetricConst d *
            (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^
              (((d : ℝ) - 1) / d) := by
          rw [reverseIsoperimetricConst_def, mul_assoc, ← Real.rpow_add hvolB_pos,
            show (1 : ℝ) / d + ((d : ℝ) - 1) / d = 1 by field_simp [hd_pos.ne']; ring,
            Real.rpow_one]
      _ ≤ reverseIsoperimetricConst d * (volume.real (L₀ '' C)) ^ (((d : ℝ) - 1) / d) := by
          gcongr; rw [reverseIsoperimetricConst_def]; positivity
  set δ : ℝ := |LinearMap.det L₀.toLinearMap|
  have hδ_pos : 0 < δ := abs_pos.mpr (left_ne_zero_of_mul_eq_one (by
    rw [← LinearMap.det_comp, show L₀.toLinearMap.comp L₀.symm.toLinearMap = LinearMap.id by
      ext x; simp, LinearMap.det_id]))
  let s : ℝ := δ ^ (-(1 : ℝ) / d); have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ_pos _
  let A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    L₀.trans (LinearEquiv.smulOfNeZero _ _ _ hs_pos.ne')
  have hA_det : |LinearMap.det A.toLinearMap| = 1 := by
    have hcomp : A.toLinearMap = (s • LinearMap.id) ∘ₗ L₀.toLinearMap := by ext x; simp [A]
    rw [hcomp, LinearMap.det_comp, LinearMap.det_smul, finrank_euclideanSpace_fin,
      LinearMap.det_id, mul_one, abs_mul, abs_pow, abs_of_pos hs_pos]
    have hsd : s ^ d = δ⁻¹ := by
      dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ_pos.le, neg_div, one_div,
        neg_mul, inv_mul_cancel₀ hd_pos.ne', Real.rpow_neg_one]
    rw [hsd, inv_mul_cancel₀ hδ_pos.ne']
  have hA_img : A '' C = s • (L₀ '' C) := by
    ext y; simp only [mem_image, mem_smul_set, A, LinearEquiv.trans_apply,
      LinearEquiv.smulOfNeZero_apply]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨L₀ x, ⟨x, hx, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩⟩
  have hA_vol : volume.real (A '' C) = s ^ d * volume.real (L₀ '' C) := by
    rw [hA_img, measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_pow, abs_of_pos hs_pos]; rfl
  have hA_front : (μHE[d - 1] (frontier (A '' C))).toReal =
      s ^ (d - 1) * (μHE[d - 1] (frontier (L₀ '' C))).toReal := by
    have hfr : frontier (A '' C) = s • frontier (L₀ '' C) := by
      rw [hA_img]; exact ((Homeomorph.smulOfNeZero s hs_pos.ne').image_frontier (L₀ '' C)).symm
    rw [hfr, Measure.euclideanHausdorffMeasure_smul₀ (d - 1) hs_pos.ne', ENNReal.smul_def,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_pow, ENNReal.toReal_pow, ENNReal.coe_toReal,
      coe_nnNorm, Real.norm_of_nonneg hs_pos.le]
  refine ⟨A, hA_det, ?_⟩
  rw [hA_front, hA_vol, Real.mul_rpow (pow_nonneg hs_pos.le d) measureReal_nonneg,
    show (s ^ d) ^ (((d : ℝ) - 1) / d) = s ^ (d - 1) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
        mul_div_cancel₀ _ hd_pos.ne', ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]]
  calc s ^ (d - 1) * (μHE[d - 1] (frontier (L₀ '' C))).toReal
      ≤ s ^ (d - 1) * (reverseIsoperimetricConst d *
          (volume.real (L₀ '' C)) ^ (((d : ℝ) - 1) / d)) := by gcongr
    _ = reverseIsoperimetricConst d *
          (s ^ (d - 1) * (volume.real (L₀ '' C)) ^ (((d : ℝ) - 1) / d)) := by ring

/-- The sum of `d`-dimensional Hausdorff measures of the facets of a full-dimensional polytope
`Q ⊆ EuclideanSpace ℝ (Fin (d + 1))` is at most the `d`-dimensional Hausdorff measure of
`frontier Q`. -/
theorem sum_facets_hausdorffMeasure_le_frontier {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hQ : IsPolytope Q) (hdim : affineDim Q = d + 1) :
    ∑ F ∈ facetsFinset hQ, (μHE[d] F).toReal ≤ (μHE[d] (frontier Q)).toReal := by
  classical
  have hQne : Q.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hdim
  have hQ_int : (interior Q).Nonempty := nonempty_interior_of_affineDim_eq hQ.convex hQne hdim
  obtain ⟨R, hR⟩ := hQ.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
  have hR_pos : 0 < max R 1 := by positivity
  have hfront_lt : μHE[d] (frontier Q) < ⊤ := by
    have hle := hQ.convex.euclideanHausdorffMeasure_frontier_le_of_subset
      (E := EuclideanSpace ℝ (Fin (d + 1))) (convex_closedBall 0 (max R 1)) hQ_int
      isBounded_closedBall (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1)))
    have h2 := (convex_ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
      (max R 1)).euclideanHausdorffMeasure_frontier_lt_top_of_isOpen
      (E := EuclideanSpace ℝ (Fin (d + 1))) isOpen_ball isBounded_ball
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hle h2
    rw [frontier_closedBall _ hR_pos.ne'] at hle; rw [frontier_ball _ hR_pos.ne'] at h2
    exact hle.trans_lt h2
  have hF_sub_front : ∀ F ∈ facetsFinset hQ, F ⊆ frontier Q := by
    intro F hF x hxF; have hF_fac : IsFacet Q F := (mem_facetsFinset_iff hQ).mp hF
    refine ⟨subset_closure (hF_fac.1.subset hxF), fun hxint ↦ hF_fac.2.2.1 ?_⟩
    refine Subset.antisymm hF_fac.1.subset fun y hyQ ↦ ?_
    by_cases hyx : y = x
    · exact hyx ▸ hxF
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxint)
      let t : ℝ := δ / (2 * (‖x - y‖ + 1)); have ht : 0 < t := div_pos hδ (by positivity)
      let z : EuclideanSpace ℝ (Fin (d + 1)) := x + t • (x - y)
      have hzQ : z ∈ Q := interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (x - y)]))
      have h1t : 0 < 1 + t := by linarith
      exact hF_fac.1.isExtreme.right_mem_of_mem_openSegment hzQ hyQ hxF
        ⟨(1 + t)⁻¹, t * (1 + t)⁻¹, inv_pos.mpr h1t, mul_pos ht (inv_pos.mpr h1t), by field_simp,
          by simp only [z, smul_add, smul_sub, smul_smul]
             rw [← add_sub_assoc, ← add_smul, show (1 + t)⁻¹ + (1 + t)⁻¹ * t = 1 by field_simp,
               one_smul, mul_comm (1 + t)⁻¹ t, sub_add_cancel]⟩
  have hF_null_bdry : ∀ F ∈ facetsFinset hQ, μHE[d] (F \ intrinsicInterior ℝ F) = 0 := by
    intro F hF; have hF_fac : IsFacet Q F := (mem_facetsFinset_iff hQ).mp hF
    have hF_cp : IsCompactPolyhedron F :=
      isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hF_fac.2.1, hQ.of_isFace hF_fac.1⟩
    have hF_closed : IsClosed F := by
      obtain ⟨SF, rfl⟩ := hQ.of_isFace hF_fac.1
      exact ((Finset.finite_toSet SF).isCompact_convexHull ℝ).isClosed
    have hcl : intrinsicClosure ℝ F = F :=
      (hF_closed.preimage continuous_subtype_val).intrinsicClosure
    rw [show F \ intrinsicInterior ℝ F = intrinsicClosure ℝ F \ intrinsicInterior ℝ F by rw [hcl],
      intrinsicClosure_sdiff_intrinsicInterior]
    obtain ⟨S, hcov, hS⟩ := hF_cp.isConvexPolyhedron.exists_finite_intrinsicFrontier_cover_codim_two
      (by rw [direction_affineSpan, ← affineDim_def, show affineDim F = d by
            have := hF_fac.2.2.2; omega, finrank_euclideanSpace_fin])
    refine measure_mono_null hcov ((measure_biUnion_null_iff S.countable_toSet).mpr fun A hA ↦ ?_)
    exact euclideanHausdorffMeasure_affineSubspace_eq_zero A (by
      have := hS A hA; rw [finrank_euclideanSpace_fin] at this; omega)
  have hF_meas_int : ∀ F ∈ facetsFinset hQ, MeasurableSet (intrinsicInterior ℝ F) := fun F _ ↦
    ((AffineSubspace.isClosed_of_finiteDimensional
      (affineSpan ℝ F)).isClosedEmbedding_subtypeVal).measurableEmbedding.measurableSet_image.mpr
      isOpen_interior.measurableSet
  have hF_eq_int : ∀ F ∈ facetsFinset hQ, μHE[d] F = μHE[d] (intrinsicInterior ℝ F) := fun F hF ↦
    le_antisymm ((measure_mono (s := F) (t := intrinsicInterior ℝ F ∪ (F \ intrinsicInterior ℝ F))
      fun x hx ↦ by by_cases hxi : x ∈ intrinsicInterior ℝ F; · exact Or.inl hxi
                    · exact Or.inr ⟨hx, hxi⟩).trans
      ((measure_union_le _ _).trans_eq (by rw [hF_null_bdry F hF, add_zero])))
      (measure_mono intrinsicInterior_subset)
  have hF_fin : ∀ F ∈ facetsFinset hQ, μHE[d] F ≠ ⊤ := fun F hF ↦
    ((measure_mono (hF_sub_front F hF)).trans_lt hfront_lt).ne
  have hdisj : (facetsFinset hQ : Set (Set (EuclideanSpace ℝ (Fin (d + 1))))).PairwiseDisjoint
      (fun F ↦ intrinsicInterior ℝ F) := fun F₁ hF₁ F₂ hF₂ hne ↦
    disjoint_intrinsicInterior_of_isFace_ne
      ((mem_facetsFinset_iff hQ).mp hF₁).1 ((mem_facetsFinset_iff hQ).mp hF₂).1 hne
  have hsum_enn : ∑ F ∈ facetsFinset hQ, μHE[d] F ≤ μHE[d] (frontier Q) := by
    rw [Finset.sum_congr rfl hF_eq_int, ← measure_biUnion_finset hdisj hF_meas_int]
    exact measure_mono
      (iUnion₂_subset fun F hF ↦ intrinsicInterior_subset.trans (hF_sub_front F hF))
  rw [← ENNReal.toReal_sum hF_fin]; exact ENNReal.toReal_mono hfront_lt.ne hsum_enn
end ReverseIsoperimetric
end Papers.arxiv_2606_30856
