module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.Defs
public import TauCeti.Probability.Moments.Covariance

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Unregularized Gaussian Graphical Optimal Transport Reduction

This module proves the reduction of the unregularized multi-marginal graphical optimal transport
problem with centered Gaussian marginals (`prop:unregularized-ot-gaussian`) to linear-trace
covariance minimization over `CovConstraintSet S`, together with product-Gaussian identifications,
Laplacian block structure lemmas, and compactness/attainability of `CovConstraintSet S`.

## Main declarations

* `prodBlockEquiv`, `coordProj_prodBlockEquiv`, `posSemidef_blockDiagAdj_iff`,
  `map_pi_multivariateGaussian_eq_blockDiagAdj`, `multivariateGaussian_mem_couplingSet`:
  product centered Gaussian measures and covariance admissibility.
* `graphLaplacian_apply`, `tensorLaplacian_apply`, `tensorLaplacian_blockOffDiag`,
  `weightedLaplacian_defaultGraphWeights`, `weightedLaplacian_isSymm`, `tensorLaplacian_isSymm`,
  `tensorLaplacian_posSemidef`, `frobInner_tensorLaplacian_eq`, `frobInner_weightedLaplacian_eq`:
  Laplacian matrix properties and blockwise Frobenius inner products.
* `memLp_two_of_mem_couplingSet`, `integral_of_mem_couplingSet`, `covMatrix_mem_covConstraintSet`,
  `coupling_memLp_two_and_covMatrix`: moments, admissibility, and expectation reduction for
  `graphGroundCost`.
* `covConstraintSet_convex`, `covConstraintSet_isClosed`, `covConstraintSet_isCompact`,
  `blockDiagAdj_mem_covConstraintSet`, `blockDiagAdj_posDef`, `unregularizedOTValue`,
  `unregularizedCovValue`, `exists_isLeast_unregularizedCovValue`, `unregularizedOT_eq_cov`:
  convexity, compactness, existence of a minimizer, and unregularized covariance reduction.

## Source correspondence

* Section 2.1 (`multimargins_main.tex:90-109`) and Appendix A.2 (`appendix.tex:155-212`):
  `prop:unregularized-ot-gaussian`, `eq:unregularized-ot-gaussian`, `eq:graph_ot_correlation_max`.
* Section 2.4 (`multimargins_main.tex:195-205`): `weightedLaplacian_isSymm`,
  `frobInner_weightedLaplacian_eq`.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Topology
open scoped Kronecker ENNReal RealInnerProductSpace

public section

/-! ### Product Gaussian Measures and Block Equivalence -/

section ProductGaussian

/-- Continuous linear equivalence identifying `(Fin p → EuclideanSpace ℝ (Fin d))` with
`EuclideanSpace ℝ (Fin p × Fin d)`. Note that `Fin p → EuclideanSpace ℝ (Fin d)` carries the
product sup norm rather than the `L²` norm, so this is a `ContinuousLinearEquiv`. -/
noncomputable def prodBlockEquiv (p d : ℕ) :
    (Fin p → EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin p × Fin d) where
  toFun x := WithLp.toLp 2 fun q : Fin p × Fin d ↦ (x q.1).ofLp q.2
  invFun y i := WithLp.toLp 2 fun a : Fin d ↦ y.ofLp (i, a)
  left_inv x := by ext i a; rfl
  right_inv y := by ext ⟨i, a⟩; rfl
  map_add' _ _ := by ext ⟨i, a⟩; rfl
  map_smul' _ _ := by ext ⟨i, a⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
lemma prodBlockEquiv_apply (p d : ℕ) (x : Fin p → EuclideanSpace ℝ (Fin d))
    (q : Fin p × Fin d) :
    (prodBlockEquiv p d x).ofLp q = (x q.1).ofLp q.2 := by
  dsimp [prodBlockEquiv]

@[simp]
lemma prodBlockEquiv_symm_apply (p d : ℕ) (y : EuclideanSpace ℝ (Fin p × Fin d))
    (i : Fin p) (a : Fin d) :
    ((prodBlockEquiv p d).symm y i).ofLp a = y.ofLp (i, a) := by
  rfl

@[simp]
lemma coordProj_prodBlockEquiv {p d : ℕ} (i : Fin p)
    (x : Fin p → EuclideanSpace ℝ (Fin d)) :
    coordProj i (prodBlockEquiv p d x) = x i := by
  ext a
  simp

private noncomputable def prodBlockL2Equiv (p d : ℕ) :
    PiLp 2 (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p × Fin d) where
  toFun x := WithLp.toLp 2 fun q : Fin p × Fin d ↦ (x.ofLp q.1).ofLp q.2
  invFun y := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun a ↦ y.ofLp (i, a)
  left_inv x := by ext i a; rfl
  right_inv y := by ext ⟨i, a⟩; rfl
  map_add' _ _ := by ext ⟨i, a⟩; rfl
  map_smul' _ _ := by ext ⟨i, a⟩; rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]

/-- The block-diagonal adjoint embedding `blockDiagAdj S` is positive semidefinite whenever every
marginal block `S i` is positive semidefinite. -/
theorem posSemidef_blockDiagAdj_iff {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    (blockDiagAdj S).PosSemidef ↔ ∀ i, (S i).PosSemidef := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  constructor
  · rintro ⟨hsymm, hpos⟩ i
    refine ⟨(isSymm_blockDiagAdj_iff S).mp hsymm i, fun x ↦ ?_⟩
    let y : Fin p × Fin d → ℝ := fun q ↦ if q.1 = i then x q.2 else 0
    have hcalc : y ⬝ᵥ (blockDiagAdj S).mulVec y = x ⬝ᵥ (S i).mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, y, blockDiagAdj_apply]
      rw [Finset.sum_eq_single i]
      · simp [Finset.mul_sum]
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simpa only [star_trivial, hcalc] using hpos y
  · intro hS
    refine ⟨(isSymm_blockDiagAdj_iff S).mpr fun i ↦ (hS i).1, fun y ↦ ?_⟩
    have hsum : star y ⬝ᵥ (blockDiagAdj S).mulVec y =
        ∑ i, star (fun a ↦ y (i, a)) ⬝ᵥ (S i).mulVec (fun a ↦ y (i, a)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagAdj_apply,
        star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    exact Finset.sum_nonneg fun i _ ↦ (hS i).2 _

/-- Pushing forward the product of centered multivariate Gaussian measures `N(0, S i)` along
`prodBlockEquiv p d` yields the joint centered Gaussian `N(0, blockDiagAdj S)`. -/
theorem map_pi_multivariateGaussian_eq_blockDiagAdj {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef) :
    (Measure.pi fun i ↦ multivariateGaussian 0 (S i)).map (prodBlockEquiv p d) =
      multivariateGaussian 0 (blockDiagAdj S) := by
  have hS_block : (blockDiagAdj S).PosSemidef := (posSemidef_blockDiagAdj_iff S).mpr hS
  let μpi : Measure (Fin p → EuclideanSpace ℝ (Fin d)) :=
    Measure.pi fun i ↦ multivariateGaussian 0 (S i)
  let e := prodBlockL2Equiv p d
  have hcomp : (prodBlockEquiv p d : (Fin p → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin p × Fin d)) = fun x ↦ e (WithLp.toLp 2 x) := by
    ext x q; simp [e, prodBlockL2Equiv]
  have hmap_comp : μpi.map (prodBlockEquiv p d) = (μpi.map (WithLp.toLp 2)).map e := by
    rw [hcomp, Measure.map_map e.continuous.measurable (by fun_prop)]
    rfl
  have : IsProbabilityMeasure (μpi.map (prodBlockEquiv p d)) :=
    (Measure.isProbabilityMeasure_map_iff
      (prodBlockEquiv p d).continuous.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  ext t
  rw [hmap_comp]
  simp_rw [charFun_apply]
  rw [integral_map e.continuous.measurable.aemeasurable (by fun_prop)]
  have hinner : ∀ y, ⟪e y, t⟫ = ⟪y, e.symm t⟫ := fun y ↦ by
    rw [← e.inner_map_map y (e.symm t), e.apply_symm_apply]
  simp_rw [hinner, ← charFun_apply]
  rw [charFun_pi, charFun_multivariateGaussian hS_block]
  have hcf_i : ∀ i : Fin p, charFun (multivariateGaussian 0 (S i)) ((e.symm t).ofLp i) =
      Complex.exp
        (-(↑(((e.symm t).ofLp i).ofLp ⬝ᵥ (S i) *ᵥ ((e.symm t).ofLp i).ofLp) / 2)) := by
    intro i
    rw [charFun_multivariateGaussian (hS i)]
    simp
  simp_rw [hcf_i, ← Complex.exp_sum]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (blockDiagAdj S) *ᵥ t.ofLp =
      ∑ i : Fin p, ((e.symm t).ofLp i).ofLp ⬝ᵥ (S i) *ᵥ ((e.symm t).ofLp i).ofLp := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagAdj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have he : ∀ x, ((e.symm t).ofLp i).ofLp x = t.ofLp (i, x) := fun _ ↦ rfl
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [he a, he x]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hquad]
  push_cast
  simp [inner_zero_right, Finset.sum_div, Finset.sum_neg_distrib]

/-- Any covariance matrix `C ∈ CovConstraintSet S` defines an admissible centered Gaussian coupling
`multivariateGaussian 0 C ∈ CouplingSet (fun i ↦ multivariateGaussian 0 (S i))`. -/
theorem multivariateGaussian_mem_couplingSet {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : C ∈ CovConstraintSet S) :
    multivariateGaussian 0 C ∈ CouplingSet (fun i ↦ multivariateGaussian 0 (S i)) := by
  rcases mem_covConstraintSet_iff.mp hC with ⟨hC_psd, hC_diag⟩
  refine mem_couplingSet_iff.mpr ⟨inferInstance, fun j ↦ ?_⟩
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p × Fin d)) hC_psd (Prod.mk j : Fin d → Fin p × Fin d)
  have hproj : (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦
      WithLp.toLp 2 fun a : Fin d ↦ x (j, a)) = coordProj j := by
    ext x a; exact (coordProj_apply j x a).symm
  have hzero : (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin d)) := by
    ext a; rfl
  have hsub : C.submatrix (Prod.mk j) (Prod.mk j) = S j := by rw [← blockDiag_def, hC_diag]
  simpa only [hproj, PiLp.zero_apply, hzero, hsub] using hmap

end ProductGaussian

/-! ### Graph Laplacians, Symmetry, PSD, and Gaussian Expectation Reduction -/

section LaplacianAndReduction

@[simp]
lemma graphLaplacian_apply {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (i j : Fin p) :
    graphLaplacian G i j =
      if i = j then (G.degree i : ℝ) else if G.Adj i j then -1 else 0 := by
  rw [graphLaplacian_def, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  split_ifs with hij hadj
  · subst hij; exact absurd hadj (G.loopless.irrefl i)
  · simp
  · simp
  · simp

@[simp]
lemma tensorLaplacian_apply {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) (i j : Fin p) (a b : Fin d) :
    tensorLaplacian G d (i, a) (j, b) =
      if i = j then if a = b then (G.degree i : ℝ) else 0
      else if G.Adj i j then if a = b then -1 else 0 else 0 := by
  rw [tensorLaplacian_def, Matrix.kroneckerMap_apply, graphLaplacian_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma tensorLaplacian_blockOffDiag {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) (i j : Fin p) :
    blockOffDiag (tensorLaplacian G d) i j =
      if i = j then (G.degree i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)
      else if G.Adj i j then -1 else 0 := by
  ext a b
  simp only [blockOffDiag_apply, tensorLaplacian_apply]
  split_ifs <;> simp [*]

lemma weightedLaplacian_defaultGraphWeights {p : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (d : ℕ) :
    weightedLaplacian (defaultGraphWeights G d) = tensorLaplacian G d := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [weightedLaplacian_apply, defaultGraphWeights_val, tensorLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [SimpleGraph.degree_eq_sum_if_adj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> norm_num
    · simp only [↓reduceIte, hab]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp [Matrix.one_apply_ne, hab, Ne.symm hab]
  · simp only [hij, ↓reduceIte]
    by_cases hadj : G.Adj i j
    · by_cases hab : a = b <;> simp [hadj, hab, Matrix.one_apply]
    · simp [hadj]

theorem weightedLaplacian_isSymm {p d : ℕ} (w : WeightTuple p d) :
    (weightedLaplacian w).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, weightedLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, hji, neg_inj]
    simpa [Matrix.transpose_apply] using congrFun (congrFun (w.symm i j) b) a

theorem tensorLaplacian_isSymm {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (d : ℕ) :
    (tensorLaplacian G d).IsSymm := by
  rw [← weightedLaplacian_defaultGraphWeights G d]
  exact weightedLaplacian_isSymm _

theorem tensorLaplacian_posSemidef {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) :
    (tensorLaplacian G d).PosSemidef := by
  rw [tensorLaplacian_def, graphLaplacian_def]
  exact (G.posSemidef_lapMatrix (R := ℝ)).kronecker Matrix.PosSemidef.one

private lemma graphGroundCost_eq_inner_tensorLaplacian {p d : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    graphGroundCost G x = ⟪x, (tensorLaplacian G d).toEuclideanLin x⟫ := by
  have hinner : ⟪x, (tensorLaplacian G d).toEuclideanLin x⟫ =
      ∑ a : Fin d, (fun i : Fin p ↦ x.ofLp (i, a)) ⬝ᵥ
        (G.lapMatrix ℝ) *ᵥ (fun i : Fin p ↦ x.ofLp (i, a)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    calc (∑ j : Fin p, ∑ b : Fin d, tensorLaplacian G d (i, a) (j, b) * x.ofLp (j, b)) *
          x.ofLp (i, a)
        = (∑ j : Fin p, graphLaplacian G i j * x.ofLp (j, a)) * x.ofLp (i, a) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single a]
          · simp [tensorLaplacian_apply]
          · intro b _ hba
            simp [tensorLaplacian_apply, hba.symm]
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = x.ofLp (i, a) * ∑ j : Fin p, G.lapMatrix ℝ i j * x.ofLp (j, a) := by
          rw [mul_comm, graphLaplacian_def]
  have hcost : graphGroundCost G x = ∑ a : Fin d,
      2⁻¹ * ∑ i : Fin p, ∑ j : Fin p,
        if G.Adj i j then (x.ofLp (i, a) - x.ofLp (j, a)) ^ 2 else 0 := by
    rw [graphGroundCost_def]
    simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, coordProj_apply]
    have hsplit : ∀ i j : Fin p,
        (if G.Adj i j then ∑ a : Fin d, (x.ofLp (i, a) - x.ofLp (j, a)) ^ 2 else 0) =
          ∑ a : Fin d, if G.Adj i j then (x.ofLp (i, a) - x.ofLp (j, a)) ^ 2 else 0 := by
      intro i j; split_ifs <;> simp
    simp_rw [hsplit]
    have hswap : (∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin d,
          if G.Adj i j then (x.ofLp (i, a) - x.ofLp (j, a)) ^ 2 else 0) =
        ∑ a : Fin d, ∑ i : Fin p, ∑ j : Fin p,
          if G.Adj i j then (x.ofLp (i, a) - x.ofLp (j, a)) ^ 2 else 0 := by
      calc (∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin d,
            if G.Adj i j then (x.ofLp (i, a) - x.ofLp (j, a)) ^ 2 else 0)
          = ∑ i : Fin p, ∑ a : Fin d, ∑ j : Fin p,
            if G.Adj i j then (x.ofLp (i, a) - x.ofLp (j, a)) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap, Finset.mul_sum]
  rw [hinner, hcost]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hlap := G.lapMatrix_toLinearMap₂' ℝ (fun i : Fin p ↦ x.ofLp (i, a))
  have hquad : Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (fun i ↦ x.ofLp (i, a))
      (fun i ↦ x.ofLp (i, a)) =
      (fun i : Fin p ↦ x.ofLp (i, a)) ⬝ᵥ (G.lapMatrix ℝ) *ᵥ (fun i : Fin p ↦ x.ofLp (i, a)) := by
    simp [Matrix.toLinearMap₂'_apply', dotProduct, mulVec]
  rw [← hquad, hlap]
  ring

lemma frobInner_tensorLaplacian_eq {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :
    frobInner (tensorLaplacian G d) C =
      (∑ i : Fin p, (G.degree i : ℝ) * (blockDiag C i).trace) -
        ∑ i : Fin p, ∑ j : Fin p, if G.Adj i j then (blockOffDiag C i j).trace else 0 := by
  simp only [frobInner_apply, Fintype.sum_prod_type, tensorLaplacian_apply, Matrix.trace,
    Matrix.diag_apply, blockDiag_apply, blockOffDiag_apply]
  have hj : ∀ i j : Fin p,
      (∑ a : Fin d, ∑ b : Fin d,
        (if i = j then if a = b then (G.degree i : ℝ) else 0
          else if G.Adj i j then if a = b then -1 else 0 else 0) * C (i, a) (j, b)) =
        if j = i then (G.degree i : ℝ) * ∑ a : Fin d, C (i, a) (i, a)
        else if G.Adj i j then -(∑ a : Fin d, C (i, a) (j, a)) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, ↓reduceIte, hji]
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp [hadj]
  have hrow : ∀ i : Fin p,
      (∑ j : Fin p, ∑ a : Fin d, ∑ b : Fin d,
        (if i = j then if a = b then (G.degree i : ℝ) else 0
          else if G.Adj i j then if a = b then -1 else 0 else 0) * C (i, a) (j, b)) =
        (G.degree i : ℝ) * (∑ a : Fin d, C (i, a) (i, a)) -
          ∑ j : Fin p, if G.Adj i j then ∑ a : Fin d, C (i, a) (j, a) else 0 := by
    intro i
    simp_rw [hj i]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase i,
        (if x = i then (G.degree i : ℝ) * ∑ a : Fin d, C (i, a) (i, a)
          else if G.Adj i x then -∑ a : Fin d, C (i, a) (x, a) else 0) =
        -∑ j : Fin p, if G.Adj i j then ∑ a : Fin d, C (i, a) (j, a) else 0 := by
      rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [G.loopless.irrefl i, ↓reduceIte, neg_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj' ↦ ?_
      simp [Finset.ne_of_mem_erase hj']
      split_ifs <;> simp
    rw [hrest, sub_eq_add_neg]
  calc ∑ i : Fin p, ∑ a : Fin d, ∑ j : Fin p, ∑ b : Fin d, _
      = ∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin d, ∑ b : Fin d,
          (if i = j then if a = b then (G.degree i : ℝ) else 0
            else if G.Adj i j then if a = b then -1 else 0 else 0) * C (i, a) (j, b) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ i : Fin p, ((G.degree i : ℝ) * (∑ a : Fin d, C (i, a) (i, a)) -
          ∑ j : Fin p, if G.Adj i j then ∑ a : Fin d, C (i, a) (j, a) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ hrow i
    _ = _ := Finset.sum_sub_distrib _ _

private lemma sum_offDiag_split {p : ℕ} (f : Fin p → Fin p → ℝ) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin p, ∑ j : Fin p, f i j) =
      (∑ i : Fin p, ∑ j : Fin p, if i < j then f i j else 0) +
        (∑ i : Fin p, ∑ j : Fin p, if j < i then f i j else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt]
  · simp [hdiag i]
  · simp [hij, hij.not_gt]

lemma frobInner_weightedLaplacian_eq {p d : ℕ} (w : WeightTuple p d)
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.IsSymm) :
    frobInner (weightedLaplacian w) C =
      (∑ i : Fin p, ∑ k : Fin p, frobInner (w.val i k) (blockDiag C i)) -
        2 * ∑ i : Fin p, ∑ j : Fin p,
          if i < j then frobInner (w.val i j) (blockOffDiag C i j) else 0 := by
  have hsym_diag : ∀ i k : Fin p,
      ∑ a : Fin d, ∑ b : Fin d,
        2⁻¹ * (w.val i k a b + w.val i k b a) * C (i, a) (i, b) =
        frobInner (w.val i k) (blockDiag C i) := fun i k ↦ by
    simp only [frobInner_apply, blockDiag_apply]
    have hsw : ∑ a : Fin d, ∑ b : Fin d, w.val i k b a * C (i, a) (i, b) =
        ∑ a : Fin d, ∑ b : Fin d, w.val i k a b * C (i, a) (i, b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show C (i, b) (i, a) = C (i, a) (i, b) from
        by simpa [Matrix.transpose_apply] using congrFun (congrFun hC (i, a)) (i, b)]
    have hterm : ∀ a b : Fin d, 2⁻¹ * (w.val i k a b + w.val i k b a) * C (i, a) (i, b) =
        2⁻¹ * (w.val i k a b * C (i, a) (i, b)) +
          2⁻¹ * (w.val i k b a * C (i, a) (i, b)) := fun a b ↦ by ring
    calc ∑ a : Fin d, ∑ b : Fin d, 2⁻¹ * (w.val i k a b + w.val i k b a) * C (i, a) (i, b)
        = (∑ a : Fin d, ∑ b : Fin d, 2⁻¹ * (w.val i k a b * C (i, a) (i, b))) +
            (∑ a : Fin d, ∑ b : Fin d, 2⁻¹ * (w.val i k b a * C (i, a) (i, b))) := by
          simp_rw [hterm, Finset.sum_add_distrib]
      _ = 2⁻¹ * ((∑ a : Fin d, ∑ b : Fin d, w.val i k a b * C (i, a) (i, b)) +
            (∑ a : Fin d, ∑ b : Fin d, w.val i k b a * C (i, a) (i, b))) := by
          simp_rw [← Finset.mul_sum]; ring
      _ = _ := by rw [hsw]; ring
  have hj : ∀ i j : Fin p,
      (∑ a : Fin d, ∑ b : Fin d,
        (if i = j then ∑ k : Fin p, 2⁻¹ * (w.val i k a b + w.val i k b a)
          else -w.val i j a b) * C (i, a) (j, b)) =
        if j = i then ∑ k : Fin p, frobInner (w.val i k) (blockDiag C i)
        else -frobInner (w.val i j) (blockOffDiag C i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finset.sum_mul]
      calc (∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin p,
            2⁻¹ * (w.val i k a b + w.val i k b a) * C (i, a) (i, b))
          = ∑ a : Fin d, ∑ k : Fin p, ∑ b : Fin d,
            2⁻¹ * (w.val i k a b + w.val i k b a) * C (i, a) (i, b) := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ k : Fin p, ∑ a : Fin d, ∑ b : Fin d,
            2⁻¹ * (w.val i k a b + w.val i k b a) * C (i, a) (i, b) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ ↦ hsym_diag i k
    · simp [hij, Ne.symm hij, frobInner_apply, blockOffDiag_apply, Finset.sum_neg_distrib]
  have hrow : ∀ i : Fin p,
      (∑ j : Fin p, ∑ a : Fin d, ∑ b : Fin d,
        (if i = j then ∑ k : Fin p, 2⁻¹ * (w.val i k a b + w.val i k b a)
          else -w.val i j a b) * C (i, a) (j, b)) =
        (∑ k : Fin p, frobInner (w.val i k) (blockDiag C i)) -
          ∑ j : Fin p, if i = j then 0 else frobInner (w.val i j) (blockOffDiag C i j) := by
    intro i
    simp_rw [hj i]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        (if j = i then ∑ k : Fin p, frobInner (w.val i k) (blockDiag C i)
          else -frobInner (w.val i j) (blockOffDiag C i j)) =
        -∑ j : Fin p, if i = j then 0 else frobInner (w.val i j) (blockOffDiag C i j) := by
      conv_rhs => rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, neg_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj' ↦ ?_
      have hji := Finset.ne_of_mem_erase hj'
      simp [hji, hji.symm]
    rw [hrest, sub_eq_add_neg]
  have hoff : (∑ i : Fin p, ∑ j : Fin p,
        if i = j then 0 else frobInner (w.val i j) (blockOffDiag C i j)) =
      2 * ∑ i : Fin p, ∑ j : Fin p,
        if i < j then frobInner (w.val i j) (blockOffDiag C i j) else 0 := by
    rw [sum_offDiag_split _ (fun i ↦ by simp)]
    have hsw : (∑ i : Fin p, ∑ j : Fin p,
        if j < i then (if i = j then 0 else frobInner (w.val i j) (blockOffDiag C i j)) else 0) =
        ∑ j : Fin p, ∑ i : Fin p,
          if j < i then frobInner (w.val j i) (blockOffDiag C j i) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hji : j < i
      · simp only [hji, ↓reduceIte, hji.ne', frobInner_apply, blockOffDiag_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hw : w.val i j a b = w.val j i b a := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun (w.symm j i) a) b
        have hCsym : C (i, a) (j, b) = C (j, b) (i, a) := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hC (j, b)) (i, a)
        rw [hw, hCsym]
      · simp [hji]
    rw [hsw]
    have hlt : (∑ i : Fin p, ∑ j : Fin p,
        if i < j then (if i = j then 0 else frobInner (w.val i j) (blockOffDiag C i j)) else 0) =
        ∑ i : Fin p, ∑ j : Fin p,
          if i < j then frobInner (w.val i j) (blockOffDiag C i j) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> simp [hij, ne_of_lt]
    rw [hlt, two_mul]
  calc frobInner (weightedLaplacian w) C
      = ∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin d, ∑ b : Fin d,
          (if i = j then ∑ k : Fin p, 2⁻¹ * (w.val i k a b + w.val i k b a)
            else -w.val i j a b) * C (i, a) (j, b) := by
        simp only [frobInner_apply, Fintype.sum_prod_type, weightedLaplacian_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (a : Fin d)
          (j : Fin p) ↦ ∑ b : Fin d, _ * C (i, a) (j, b))]
    _ = (∑ i : Fin p, ∑ k : Fin p, frobInner (w.val i k) (blockDiag C i)) -
          ∑ i : Fin p, ∑ j : Fin p,
            if i = j then 0 else frobInner (w.val i j) (blockOffDiag C i j) := by
        simp_rw [hrow, Finset.sum_sub_distrib]
    _ = _ := by rw [hoff]

theorem memLp_two_of_mem_couplingSet {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i))
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} (hπ : π ∈ CouplingSet μ) :
    MemLp id 2 π := by
  rcases mem_couplingSet_iff.mp hπ with ⟨_, hmarg⟩
  have hcoord : ∀ i : Fin p, MemLp (coordProj i) 2 π := fun i ↦ by
    have hmem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (π.map (coordProj i)) := by
      rw [hmarg i, hμ i]
      exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_coordProj i).aemeasurable).mp hmem
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hnorm : (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦ ‖id x‖ ^ 2) =
      fun x ↦ ∑ i : Fin p, ‖coordProj i x‖ ^ 2 := by
    ext x
    simp only [id_eq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs,
      coordProj_apply]
  rw [hnorm]
  exact integrable_finsetSum _ fun i _ ↦
    (memLp_two_iff_integrable_sq_norm (hcoord i).aestronglyMeasurable).mp (hcoord i)

theorem integral_of_mem_couplingSet {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i))
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} (hπ : π ∈ CouplingSet μ) :
    ∫ x, x ∂π = 0 := by
  rcases mem_couplingSet_iff.mp hπ with ⟨_, hmarg⟩
  have hmem := memLp_two_of_mem_couplingSet hμ hπ
  have hint := hmem.integrable one_le_two
  ext ⟨i, a⟩
  have hproj : (∫ x, x ∂π).ofLp (i, a) =
      ∫ x : EuclideanSpace ℝ (Fin p × Fin d), (coordProj i x).ofLp a ∂π := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (i, a)).integral_comp_comm hint).symm
  rw [hproj]
  have haes : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp a)
      (π.map (coordProj i)) := by fun_prop
  rw [← integral_map (measurable_coordProj i).aemeasurable haes, hmarg i, hμ i]
  simp [TauCeti.Probability.integral_eval_multivariateGaussian]

theorem covMatrix_mem_covConstraintSet {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i))
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} (hπ : π ∈ CouplingSet μ) :
    TauCeti.covMatrix π ∈ CovConstraintSet S := by
  rcases mem_couplingSet_iff.mp hπ with ⟨_, hmarg⟩
  have hmem := memLp_two_of_mem_couplingSet hμ hπ
  refine mem_covConstraintSet_iff.mpr ⟨TauCeti.posSemidef_covMatrix π hmem, ?_⟩
  ext i a b
  rw [blockDiag_apply, TauCeti.covMatrix_apply]
  have hcov : cov[fun z : EuclideanSpace ℝ (Fin p × Fin d) ↦ z.ofLp (i, a),
      fun z : EuclideanSpace ℝ (Fin p × Fin d) ↦ z.ofLp (i, b); π] =
      cov[fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp a,
        fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp b; π.map (coordProj i)] := by
    have hcomp_a : ((fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp a) ∘ coordProj i) =
        fun z : EuclideanSpace ℝ (Fin p × Fin d) ↦ z.ofLp (i, a) := by ext z; simp
    have hcomp_b : ((fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp b) ∘ coordProj i) =
        fun z : EuclideanSpace ℝ (Fin p × Fin d) ↦ z.ofLp (i, b) := by ext z; simp
    rw [← hcomp_a, ← hcomp_b]
    exact (covariance_map
      (X := fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp a)
      (Y := fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp b)
      (Z := coordProj i)
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.aestronglyMeasurable
      (measurable_coordProj i).aemeasurable).symm
  rw [hcov, hmarg i, hμ i]
  simpa [TauCeti.covMatrix_apply] using
    congrFun (congrFun (TauCeti.Probability.covMatrix_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) (hS i)) a) b

/-- Combined second-moment, zero-mean, covariance-admissibility, and expectation reduction for any
coupling `π ∈ CouplingSet μ` with centered Gaussian marginals `μ i = N(0, S i)`. -/
theorem coupling_memLp_two_and_covMatrix {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i))
    {π : Measure (EuclideanSpace ℝ (Fin p × Fin d))} (hπ : π ∈ CouplingSet μ) :
    MemLp id 2 π ∧
      (∫ x, x ∂π = 0) ∧
      TauCeti.covMatrix π ∈ CovConstraintSet S ∧
      Integrable (graphGroundCost G) π ∧
      ∫ x, graphGroundCost G x ∂π =
        frobInner (tensorLaplacian G d) (TauCeti.covMatrix π) ∧
      ∫ x, graphGroundCost G x ∂π =
        (∑ i : Fin p, (G.degree i : ℝ) * (S i).trace) -
          ∑ i : Fin p, ∑ j : Fin p,
            if G.Adj i j then (blockOffDiag (TauCeti.covMatrix π) i j).trace else 0 := by
  have : IsProbabilityMeasure π := (mem_couplingSet_iff.mp hπ).1
  have hmem := memLp_two_of_mem_couplingSet hμ hπ
  have hm0 := integral_of_mem_couplingSet hμ hπ
  have hcov := covMatrix_mem_covConstraintSet hS hμ hπ
  have hpt : (graphGroundCost G : EuclideanSpace ℝ (Fin p × Fin d) → ℝ) =
      fun x ↦ ⟪x - 0, (tensorLaplacian G d).toEuclideanLin (x - 0)⟫ := by
    ext x
    rw [sub_zero, graphGroundCost_eq_inner_tensorLaplacian]
  have hint : Integrable (graphGroundCost G) π := by
    rw [hpt]
    exact integrable_inner_toEuclideanLin_sub_of_memLp_two hmem (tensorLaplacian G d) 0
  have heq : ∫ x, graphGroundCost G x ∂π =
      frobInner (tensorLaplacian G d) (TauCeti.covMatrix π) := by
    rw [hpt, integral_inner_toEuclideanLin_sub_eq_trace_add hmem
        (Matrix.isHermitian_iff_isSymm.mpr (tensorLaplacian_isSymm G d)) 0,
      hm0, sub_zero, map_zero, inner_zero_right, add_zero,
      frobInner_eq_trace_mul_of_isSymm (TauCeti.isHermitian_covMatrix π).isSymm]
  have hcorr : ∫ x, graphGroundCost G x ∂π =
      (∑ i : Fin p, (G.degree i : ℝ) * (S i).trace) -
        ∑ i : Fin p, ∑ j : Fin p,
          if G.Adj i j then (blockOffDiag (TauCeti.covMatrix π) i j).trace else 0 := by
    rw [heq, frobInner_tensorLaplacian_eq, (mem_covConstraintSet_iff.mp hcov).2]
  exact ⟨hmem, hm0, hcov, hint, heq, hcorr⟩

end LaplacianAndReduction

/-! ### Convexity, Compactness, and Unregularized OT Reduction -/

section UnregularizedReduction

theorem covConstraintSet_convex {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    Convex ℝ (CovConstraintSet S) := by
  intro C₁ hC₁ C₂ hC₂ a b ha hb hab
  rcases mem_covConstraintSet_iff.mp hC₁ with ⟨hC₁_psd, hC₁_diag⟩
  rcases mem_covConstraintSet_iff.mp hC₂ with ⟨hC₂_psd, hC₂_diag⟩
  refine mem_covConstraintSet_iff.mpr ⟨(hC₁_psd.smul ha).add (hC₂_psd.smul hb), ?_⟩
  rw [blockDiag_add, blockDiag_smul, blockDiag_smul, hC₁_diag, hC₂_diag, ← add_smul, hab, one_smul]

theorem covConstraintSet_isClosed {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    IsClosed (CovConstraintSet S) := by
  have hfun : (blockDiag : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ →
      Fin p → Matrix (Fin d) (Fin d) ℝ) = fun C i a b ↦ C (i, a) (i, b) := by
    ext C i a b
    exact blockDiag_apply C i a b
  have hcont : Continuous (blockDiag : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ →
      Fin p → Matrix (Fin d) (Fin d) ℝ) := by
    rw [hfun]
    fun_prop
  rw [covConstraintSet_def]
  exact isClosed_setOfPred_posSemidef.inter (isClosed_eq hcont continuous_const)

lemma posSemidef_entry_sq_le {n : Type*} [Finite n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) (q r : n) :
    C q r ^ 2 ≤ C q q * C r r := by
  classical
  cases nonempty_fintype n
  let u : n → ℝ := Pi.single q 1
  let v : n → ℝ := Pi.single r 1
  have huC : u ⬝ᵥ C *ᵥ u = C q q := by simp [u, dotProduct, mulVec, Pi.single_apply]
  have hvC : v ⬝ᵥ C *ᵥ v = C r r := by simp [v, dotProduct, mulVec, Pi.single_apply]
  have huvC : u ⬝ᵥ C *ᵥ v = C q r := by simp [u, v, dotProduct, mulVec, Pi.single_apply]
  have hvuC : v ⬝ᵥ C *ᵥ u = C r q := by simp [u, v, dotProduct, mulVec, Pi.single_apply]
  have hsym : C r q = C q r :=
    (congrFun (congrFun hC.1 r) q).symm
  have hquad (t : ℝ) : 0 ≤ C r r * t ^ 2 + 2 * C q r * t + C q q := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 (u + t • v)
    simp only [star_trivial] at h0
    have hexp : (u + t • v) ⬝ᵥ C *ᵥ (u + t • v) =
        C r r * t ^ 2 + 2 * C q r * t + C q q := by
      rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        huC, hvC, huvC, hvuC, hsym]
      simp only [smul_eq_mul]
      ring
    linarith
  have hqq : 0 ≤ C q q := by
    simpa [huC] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 u
  have hrr : 0 ≤ C r r := by
    simpa [hvC] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 v
  rcases eq_or_lt_of_le hrr with hr0 | hrpos
  · have hqr0 : C q r = 0 := by
      by_contra hne
      have hneg := hquad (-(C q q + 1) / (2 * C q r))
      rw [← hr0, zero_mul, zero_add] at hneg
      have hcancel : 2 * C q r * (-(C q q + 1) / (2 * C q r)) = -(C q q + 1) :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
      linarith
    rw [hqr0, ← hr0]; norm_num
  · have hmin := hquad (-C q r / C r r)
    have hid : C r r * (-C q r / C r r) ^ 2 + 2 * C q r * (-C q r / C r r) + C q q =
        C q q - C q r ^ 2 / C r r := by
      field_simp [hrpos.ne']
      ring
    rw [hid, sub_nonneg, div_le_iff₀ hrpos] at hmin
    linarith

theorem covConstraintSet_isCompact {p d : ℕ} (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    IsCompact (CovConstraintSet S) := by
  let R : ℝ := ∑ i : Fin p, ∑ a : Fin d, |S i a a|
  have hR : 0 ≤ R :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  let B : Set (Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-R) R
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : CovConstraintSet S ⊆ B := by
    intro C hC ⟨i, a⟩ _ ⟨j, b⟩ _
    rcases mem_covConstraintSet_iff.mp hC with ⟨hC_psd, hC_diag⟩
    have hsq := posSemidef_entry_sq_le hC_psd (i, a) (j, b)
    have hia : C (i, a) (i, a) = S i a a := by
      simpa [blockDiag_apply] using congrFun (congrFun (congrFun hC_diag i) a) a
    have hjb : C (j, b) (j, b) = S j b b := by
      simpa [blockDiag_apply] using congrFun (congrFun (congrFun hC_diag j) b) b
    have hdiag_le : ∀ k : Fin p, ∀ c : Fin d, 0 ≤ S k c c → S k c c ≤ R := fun k c _ ↦
      (le_abs_self _).trans
        ((Finset.single_le_sum (f := fun c' ↦ |S k c' c'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)).trans
          (Finset.single_le_sum (f := fun k' ↦ ∑ c', |S k' c' c'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)))
    have h0ia : 0 ≤ C (i, a) (i, a) := by
      simpa [dotProduct, mulVec, Pi.single_apply, star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (Pi.single (i, a) 1)
    have h0jb : 0 ≤ C (j, b) (j, b) := by
      simpa [dotProduct, mulVec, Pi.single_apply, star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC_psd).2 (Pi.single (j, b) 1)
    have habs : |C (i, a) (j, b)| ≤ R := by
      rw [← sq_le_sq₀ (abs_nonneg _) hR, sq_abs]
      exact hsq.trans (mul_le_mul (hia ▸ hdiag_le i a (hia ▸ h0ia))
        (hjb ▸ hdiag_le j b (hjb ▸ h0jb)) h0jb hR |>.trans_eq (sq R).symm)
    exact abs_le.mp habs
  exact hB.of_isClosed_subset (covConstraintSet_isClosed S) hsub

theorem blockDiagAdj_mem_covConstraintSet {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosSemidef) :
    blockDiagAdj S ∈ CovConstraintSet S :=
  mem_covConstraintSet_iff.mpr ⟨(posSemidef_blockDiagAdj_iff S).mpr hS, blockDiag_blockDiagAdj S⟩

theorem blockDiagAdj_posDef {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosDef) :
    (blockDiagAdj S).PosDef :=
  (posDef_blockDiagAdj_iff S).mpr hS

/-- Unregularized multi-marginal graphical optimal transport value `W_G(μ)`. -/
noncomputable def unregularizedOTValue {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { v : ℝ | ∃ π ∈ CouplingSet μ, v = ∫ x, graphGroundCost G x ∂π }

lemma unregularizedOTValue_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))) :
    unregularizedOTValue G μ =
      sInf { v : ℝ | ∃ π ∈ CouplingSet μ, v = ∫ x, graphGroundCost G x ∂π } := by rfl

/-- Unregularized covariance value `\inf_{C \in \Pi(\Sigma)} \langle L, C \rangle_F`. -/
noncomputable def unregularizedCovValue {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (S : Fin p → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf { frobInner (tensorLaplacian G d) C | C ∈ CovConstraintSet S }

lemma unregularizedCovValue_def {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (S : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    unregularizedCovValue G S =
      sInf { frobInner (tensorLaplacian G d) C | C ∈ CovConstraintSet S } := by rfl

lemma continuous_frobInner_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    Continuous (fun C : Matrix m n ℝ ↦ frobInner A C) := by
  simp_rw [frobInner_apply]
  fun_prop

theorem exists_isLeast_unregularizedCovValue {p d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    (hS : ∀ i, (S i).PosSemidef) :
    ∃ Copt ∈ CovConstraintSet S,
      IsLeast { frobInner (tensorLaplacian G d) C | C ∈ CovConstraintSet S }
        (frobInner (tensorLaplacian G d) Copt) := by
  obtain ⟨Copt, hCopt, hmin⟩ := (covConstraintSet_isCompact S).exists_isMinOn
    ⟨blockDiagAdj S, blockDiagAdj_mem_covConstraintSet hS⟩
    (continuous_frobInner_left (tensorLaplacian G d)).continuousOn
  refine ⟨Copt, hCopt, ⟨Copt, hCopt, rfl⟩, ?_⟩
  rintro v ⟨C, hC, rfl⟩
  exact hmin hC

/-- Reduction of the unregularized multi-marginal graphical optimal transport problem with
centered Gaussian marginals to covariance minimization (`prop:unregularized-ot-gaussian`). -/
theorem unregularizedOT_eq_cov {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} (hS : ∀ i, (S i).PosSemidef)
    {μ : Fin p → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i = multivariateGaussian 0 (S i)) :
    unregularizedOTValue G μ = unregularizedCovValue G S ∧
      ∀ Copt ∈ CovConstraintSet S,
        frobInner (tensorLaplacian G d) Copt = unregularizedCovValue G S →
          multivariateGaussian 0 Copt ∈ CouplingSet μ ∧
            ∫ x, graphGroundCost G x ∂(multivariateGaussian 0 Copt) =
              unregularizedOTValue G μ := by
  have hset : { v : ℝ | ∃ π ∈ CouplingSet μ, v = ∫ x, graphGroundCost G x ∂π } =
      { frobInner (tensorLaplacian G d) C | C ∈ CovConstraintSet S } := by
    ext v
    constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨_, _, hcov, _, heq, _⟩ := coupling_memLp_two_and_covMatrix G hS hμ hπ
      exact ⟨TauCeti.covMatrix π, hcov, heq.symm⟩
    · rintro ⟨C, hC, rfl⟩
      have hπ : multivariateGaussian 0 C ∈ CouplingSet μ := by
        simpa only [← funext hμ] using multivariateGaussian_mem_couplingSet hC
      obtain ⟨_, _, _, _, heq, _⟩ := coupling_memLp_two_and_covMatrix G hS hμ hπ
      rw [TauCeti.Probability.covMatrix_multivariateGaussian 0
        (mem_covConstraintSet_iff.mp hC).1] at heq
      exact ⟨multivariateGaussian 0 C, hπ, heq.symm⟩
  have hval : unregularizedOTValue G μ = unregularizedCovValue G S := by
    rw [unregularizedOTValue_def, unregularizedCovValue_def, hset]
  refine ⟨hval, fun Copt hCopt hmin ↦ ?_⟩
  have hπopt : multivariateGaussian 0 Copt ∈ CouplingSet μ := by
    simpa only [← funext hμ] using multivariateGaussian_mem_couplingSet hCopt
  obtain ⟨_, _, _, _, heq, _⟩ := coupling_memLp_two_and_covMatrix G hS hμ hπopt
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0
    (mem_covConstraintSet_iff.mp hCopt).1] at heq
  exact ⟨hπopt, heq.trans (hmin.trans hval.symm)⟩

end UnregularizedReduction

end

end Papers.arxiv_2610_40070
