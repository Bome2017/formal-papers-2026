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

public import Papers.arxiv_2610_40070.GaussianMarkov
public import Papers.arxiv_2610_40070.KKT

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Markov, Banded, Weighted, and Repulsive Path Corollaries

This module derives the probabilistic independence and conditional-independence corollaries of the
KKT optimality characterization for Gaussian entropic multi-marginal optimal transport, together
with the sign-flip symmetry for repulsive path weights:

* Disconnected-graph component independence (`multimargins_main.tex:143`): covariance blocks and
  marginal components in distinct connected components of `G` vanish and are independent.
* Conditional independence graph of entropic OT (`cor:conditional_indep_eot`,
  `multimargins_main.tex:158-160`) and specialization to `b`-banded graphs (`ex:banded_graph`,
  `multimargins_main.tex:177-180`).
* Weighted conditional independence graph characterization (`subsec:weighted`,
  `multimargins_main.tex:205`).
* Repulsive path weights `w_{k, k+1} = -I_d` (`multimargins_main.tex:207-209`): the weighted
  solution and Gaussian law equal the alternating sign-flip congruence / pushforward of the
  default path-graph solution.

## Main declarations

* `graphSolution_blockOffDiag_eq_zero_of_connectedComponent_ne`,
  `indepFun_coordProj_multivariateGaussian_iff`,
  `indepFun_of_connectedComponent_ne_graphSolution`: disconnected-component covariance block
  vanishing and marginal independence.
* `condIndepFun_graphSolution`, `condIndepFun_graphSolution_iff`: conditional independence graph of
  `graphSolution G S ε`.
* `condIndepFun_bandedGraphSolution`: Markov band conditional independence for `bandedGraph p b`.
* `condIndepFun_weightedSolution_iff`: conditional independence equivalence `↔ w.val i j = 0` for
  `weightedSolution w S ε`.
* `pathRepulsiveWeights`, `altSignEquiv`, `altSignMat`, `weightedSolution_pathRepulsiveWeights`,
  `multivariateGaussian_pathRepulsiveWeights`: repulsive path weights and alternating sign-flip law.

## Source correspondence

* Section 2.3 (`multimargins_main.tex:143,158-180`): component independence,
  `cor:conditional_indep_eot`, `ex:banded_graph`.
* Section 2.4 (`multimargins_main.tex:205,207-209`): `subsec:weighted` Markov characterization and
  repulsive path remark.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

public section

/-! ### Disconnected-Graph Component Independence -/

/-- For the graph entropic OT covariance solution, off-diagonal covariance blocks between vertices
in distinct connected components of `G` vanish (`multimargins_main.tex:143`). -/
theorem graphSolution_blockOffDiag_eq_zero_of_connectedComponent_ne {p d : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {i j : Fin p} (hne : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
    blockOffDiag (graphSolution G S ε) i j = 0 := by
  classical
  set C := graphSolution G S ε
  have hC_pd : C.PosDef := graphSolution_posDef G hε hS
  let c := G.connectedComponentMk i
  let V₁ := {k : Fin p // G.connectedComponentMk k = c}
  let V₂ := {k : Fin p // G.connectedComponentMk k ≠ c}
  let e : (V₁ × Fin d) ⊕ (V₂ × Fin d) ≃ Fin p × Fin d :=
    { toFun := fun x ↦ match x with | .inl (k, a) => (k.1, a) | .inr (k, a) => (k.1, a)
      invFun := fun q ↦
        if hq : G.connectedComponentMk q.1 = c then .inl (⟨q.1, hq⟩, q.2)
        else .inr (⟨q.1, hq⟩, q.2)
      left_inv := fun x ↦ by rcases x with ⟨⟨k, hk⟩, a⟩ | ⟨⟨k, hk⟩, a⟩ <;> simp [hk]
      right_inv := fun ⟨k, a⟩ ↦ by dsimp only; split_ifs <;> rfl }
  let M : Matrix ((V₁ × Fin d) ⊕ (V₂ × Fin d)) ((V₁ × Fin d) ⊕ (V₂ × Fin d)) ℝ :=
    C⁻¹.submatrix e e
  have hM_pd : M.PosDef := hC_pd.inv.submatrix e.injective
  have hΘ₁_pd : M.toBlocks₁₁.PosDef :=
    (show M.toBlocks₁₁ = M.submatrix Sum.inl Sum.inl from rfl) ▸ hM_pd.submatrix Sum.inl_injective
  have hΘ₂_pd : M.toBlocks₂₂.PosDef :=
    (show M.toBlocks₂₂ = M.submatrix Sum.inr Sum.inr from rfl) ▸ hM_pd.submatrix Sum.inr_injective
  have hM₁₂ : M.toBlocks₁₂ = 0 := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩
    have hcomp : G.connectedComponentMk k₁.1 ≠ G.connectedComponentMk k₂.1 := by
      rw [k₁.2]; exact k₂.2.symm
    have hne_k : k₁.1 ≠ k₂.1 := fun heq ↦ hcomp (by rw [heq])
    have hnadj : ¬ G.Adj k₁.1 k₂.1 := fun hadj ↦
      hcomp (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    simpa [M, Matrix.toBlocks₁₂, e, blockOffDiag_apply] using
      congrFun (congrFun (blockOffDiag_inv_graphSolution_eq_zero G hε hS hne_k hnadj) a) b
  have hM₂₁ : M.toBlocks₂₁ = 0 := by
    ext ⟨k₁, a⟩ ⟨k₂, b⟩
    have hcomp : G.connectedComponentMk k₁.1 ≠ G.connectedComponentMk k₂.1 := by
      rw [k₂.2]; exact k₁.2
    have hne_k : k₁.1 ≠ k₂.1 := fun heq ↦ hcomp (by rw [heq])
    have hnadj : ¬ G.Adj k₁.1 k₂.1 := fun hadj ↦
      hcomp (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    simpa [M, Matrix.toBlocks₂₁, e, blockOffDiag_apply] using
      congrFun (congrFun (blockOffDiag_inv_graphSolution_eq_zero G hε hS hne_k hnadj) a) b
  have hM_eq : M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, hM₁₂, hM₂₁]
  have hM_inv : M⁻¹ = Matrix.fromBlocks M.toBlocks₁₁⁻¹ 0 0 M.toBlocks₂₂⁻¹ := by
    rw [hM_eq, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _
      (iff_of_true hΘ₁_pd.isUnit hΘ₂_pd.isUnit)]
    simp
  have hMC : M⁻¹ = C.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet : IsUnit C.det := isUnit_iff_ne_zero.mpr hC_pd.det_pos.ne'
    calc
      M * C.submatrix e e = (C⁻¹ * C).submatrix e e :=
        Matrix.submatrix_mul_equiv C⁻¹ C e e e
      _ = (1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix e e := by
        rw [Matrix.nonsing_inv_mul C hdet]
      _ = 1 := by ext x y; simp [Matrix.one_apply]
  ext a b
  have hentry := congrFun (congrFun (hMC.symm.trans hM_inv)
    (.inl (⟨i, rfl⟩, a))) (.inr (⟨j, hne.symm⟩, b))
  simpa [e, blockOffDiag_apply] using hentry

private lemma coordProj_eq_toEuclideanLin {p d : ℕ} (i : Fin p) :
    (coordProj i : EuclideanSpace ℝ (Fin p × Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ ((1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix
        (Prod.mk i) id).toEuclideanLin x := by
  funext x
  ext a
  simp only [coordProj_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  symm
  rw [Finset.sum_eq_single (i, a)]
  · simp
  · intro q _ hq; simp [hq.symm]
  · intro hi; exact absurd (Finset.mem_univ (i, a)) hi

private lemma submatrix_one_mul_mul_transpose {p d : ℕ}
    (C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i j : Fin p) :
    ((1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix (Prod.mk i) id) * C *
      ((1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix (Prod.mk j) id)ᵀ =
      blockOffDiag C i j := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, blockOffDiag_apply]
  rw [Finset.sum_eq_single (j, b)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (i, a)]
    · simp
    · intro q _ hq; simp [hq.symm]
    · intro hi; exact absurd (Finset.mem_univ (i, a)) hi
  · intro q _ hq; simp [hq.symm]
  · intro hj; exact absurd (Finset.mem_univ (j, b)) hj

/-- Marginal coordinate blocks `coordProj i` and `coordProj j` are independent under a centered
multivariate Gaussian `N(m, C)` if and only if the covariance block `blockOffDiag C i j` vanishes.
-/
theorem indepFun_coordProj_multivariateGaussian_iff {p d : ℕ} (i j : Fin p)
    (m : EuclideanSpace ℝ (Fin p × Fin d)) {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ}
    (hC : C.PosSemidef) :
    IndepFun (coordProj i) (coordProj j) (multivariateGaussian m C) ↔
      blockOffDiag C i j = 0 := by
  let Ai := (1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix (Prod.mk i) id
  let Aj := (1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ).submatrix (Prod.mk j) id
  rw [coordProj_eq_toEuclideanLin i, coordProj_eq_toEuclideanLin j,
    TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff m hC Ai Aj,
    submatrix_one_mul_mul_transpose]

/-- Variables in distinct connected components of `G` are independent under the graph entropic OT
Gaussian solution (`multimargins_main.tex:143`). -/
theorem indepFun_of_connectedComponent_ne_graphSolution {p d : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {i j : Fin p} (hne : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
    IndepFun (coordProj i) (coordProj j) (multivariateGaussian 0 (graphSolution G S ε)) :=
  (indepFun_coordProj_multivariateGaussian_iff i j 0
    (graphSolution_posDef G hε hS).posSemidef).mpr
    (graphSolution_blockOffDiag_eq_zero_of_connectedComponent_ne G hε hS hne)

/-! ### Conditional Independence Graph and Banded Graph Corollaries -/

/-- If `i` and `j` are not adjacent in `G`, then `coordProj i` and `coordProj j` are
conditionally independent given `coordRest i j` under `multivariateGaussian 0 (graphSolution G S ε)`
(`cor:conditional_indep_eot`, `multimargins_main.tex:158-160`). -/
theorem condIndepFun_graphSolution {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {i j : Fin p} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) :
    CondIndepFun (MeasurableSpace.comap (coordRest i j) inferInstance)
      (measurable_coordRest i j).comap_le (coordProj i) (coordProj j)
      (multivariateGaussian 0 (graphSolution G S ε)) := by
  rw [gaussian_condIndepFun_iff_precision_zero hij 0 (graphSolution_posDef G hε hS)]
  exact blockOffDiag_inv_graphSolution_eq_zero G hε hS hij hnadj

/-- When `0 < d`, `G` is the exact conditional independence graph of the entropic OT solution
`multivariateGaussian 0 (graphSolution G S ε)` (`cor:conditional_indep_eot`,
`multimargins_main.tex:158-160`). -/
theorem condIndepFun_graphSolution_iff {p d : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (hd : 0 < d) {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ i, (S i).PosDef) {i j : Fin p} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (coordRest i j) inferInstance)
      (measurable_coordRest i j).comap_le (coordProj i) (coordProj j)
      (multivariateGaussian 0 (graphSolution G S ε)) ↔ ¬ G.Adj i j := by
  rw [gaussian_condIndepFun_iff_precision_zero hij 0 (graphSolution_posDef G hε hS),
    blockOffDiag_inv_graphSolution G hε hS hij]
  constructor
  · intro h0 hadj
    simp only [hadj, ↓reduceIte] at h0
    have h00 := congrFun (congrFun h0 ⟨0, hd⟩) ⟨0, hd⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one,
      Matrix.zero_apply, neg_eq_zero, inv_eq_zero] at h00
    exact hε.ne' h00
  · intro hnadj
    simp only [hnadj, ↓reduceIte]

/-- For the `b`-banded graph with `0 < d`, `coordProj i` and `coordProj j` (`i ≠ j`) are
conditionally independent given `coordRest i j` if and only if `b < Nat.dist i.1 j.1`
(`ex:banded_graph`, `multimargins_main.tex:177-180`). -/
theorem condIndepFun_bandedGraphSolution {p d b : ℕ} (hd : 0 < d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {i j : Fin p} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (coordRest i j) inferInstance)
      (measurable_coordRest i j).comap_le (coordProj i) (coordProj j)
      (multivariateGaussian 0 (graphSolution (bandedGraph p b) S ε)) ↔
      b < Nat.dist i.1 j.1 := by
  rw [condIndepFun_graphSolution_iff (bandedGraph p b) hd hε hS hij, bandedGraph_adj]
  simp [hij]

/-! ### Weighted Conditional Independence Graph -/

/-- For general pairwise matrix weights `w : WeightTuple p d`, `coordProj i` and `coordProj j`
(`i ≠ j`) are conditionally independent given `coordRest i j` under
`multivariateGaussian 0 (weightedSolution w S ε)` if and only if `w.val i j = 0`
(`subsec:weighted`, `multimargins_main.tex:205`). -/
theorem condIndepFun_weightedSolution_iff {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef)
    {i j : Fin p} (hij : i ≠ j) :
    CondIndepFun (MeasurableSpace.comap (coordRest i j) inferInstance)
      (measurable_coordRest i j).comap_le (coordProj i) (coordProj j)
      (multivariateGaussian 0 (weightedSolution w S ε)) ↔ w.val i j = 0 := by
  rw [gaussian_condIndepFun_iff_precision_zero hij 0 (weightedSolution_posDef w hε hS),
    blockOffDiag_inv_weightedSolution w hε hS hij, smul_eq_zero]
  simp [hε.ne']

/-! ### Repulsive Path Weights and Alternating Sign-Flip Law -/

/-- Repulsive weights `w_{k, k+1} = -I_d` supported on the path graph `bandedGraph p 1`
(`multimargins_main.tex:207-209`). -/
def pathRepulsiveWeights (p d : ℕ) : WeightTuple p d where
  val i j := if (bandedGraph p 1).Adj i j then -(1 : Matrix (Fin d) (Fin d) ℝ) else 0
  diag_zero i := by simp
  symm i j := by
    have hiff : (bandedGraph p 1).Adj j i ↔ (bandedGraph p 1).Adj i j :=
      (bandedGraph p 1).adj_comm j i
    by_cases hij : (bandedGraph p 1).Adj i j
    · simp only [hiff, hij, ↓reduceIte, Matrix.transpose_neg, Matrix.transpose_one]
    · simp only [hiff, hij, ↓reduceIte, Matrix.transpose_zero]

lemma pathRepulsiveWeights_def (p d : ℕ) :
    pathRepulsiveWeights p d =
      { val := fun i j ↦ if (bandedGraph p 1).Adj i j then -(1 : Matrix (Fin d) (Fin d) ℝ) else 0
        diag_zero := fun i ↦ by simp
        symm := fun i j ↦ by
          have hiff : (bandedGraph p 1).Adj j i ↔ (bandedGraph p 1).Adj i j :=
            (bandedGraph p 1).adj_comm j i
          by_cases hij : (bandedGraph p 1).Adj i j
          · simp only [hiff, hij, ↓reduceIte, Matrix.transpose_neg, Matrix.transpose_one]
          · simp only [hiff, hij, ↓reduceIte, Matrix.transpose_zero] } := by
  rfl

@[simp]
lemma pathRepulsiveWeights_val (p d : ℕ) (i j : Fin p) :
    (pathRepulsiveWeights p d).val i j =
      if (bandedGraph p 1).Adj i j then -(1 : Matrix (Fin d) (Fin d) ℝ) else 0 := by
  rfl

/-- Alternating sign-flip linear isometry `(x_k)_k ↦ ((-1)^k x_k)_k` on
`EuclideanSpace ℝ (Fin p × Fin d)`. -/
noncomputable def altSignEquiv (p d : ℕ) :
    EuclideanSpace ℝ (Fin p × Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p × Fin d) where
  toFun x := WithLp.toLp 2 fun q ↦ ((-1 : ℝ) ^ q.1.1) * x.ofLp q
  invFun x := WithLp.toLp 2 fun q ↦ ((-1 : ℝ) ^ q.1.1) * x.ofLp q
  map_add' x y := by ext q; simp [mul_add]
  map_smul' c x := by
    ext q; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by ext q; simp only; rw [← mul_assoc, ← mul_pow]; norm_num
  right_inv x := by ext q; simp only; rw [← mul_assoc, ← mul_pow]; norm_num
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Real.norm_eq_abs]

lemma altSignEquiv_def (p d : ℕ) (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    altSignEquiv p d x = WithLp.toLp 2 fun q ↦ ((-1 : ℝ) ^ q.1.1) * x.ofLp q := by
  rfl

@[simp]
lemma altSignEquiv_apply (p d : ℕ) (x : EuclideanSpace ℝ (Fin p × Fin d)) (k : Fin p) (a : Fin d) :
    (altSignEquiv p d x).ofLp (k, a) = ((-1 : ℝ) ^ k.1) * x.ofLp (k, a) := by
  rfl

/-- Block-diagonal alternating sign-flip matrix `\mathrm{diag}^*((-1)^k I_d)`. -/
def altSignMat (p d : ℕ) : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ :=
  blockDiagAdj (fun k : Fin p ↦ ((-1 : ℝ) ^ k.1) • (1 : Matrix (Fin d) (Fin d) ℝ))

lemma altSignMat_def (p d : ℕ) :
    altSignMat p d =
      blockDiagAdj (fun k : Fin p ↦ ((-1 : ℝ) ^ k.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

@[simp]
lemma altSignMat_apply (p d : ℕ) (i j : Fin p) (a b : Fin d) :
    altSignMat p d (i, a) (j, b) =
      if i = j then ((-1 : ℝ) ^ i.1) * (1 : Matrix (Fin d) (Fin d) ℝ) a b else 0 := by
  simp [altSignMat_def]

lemma altSignMat_isSymm (p d : ℕ) : (altSignMat p d).IsSymm := by
  rw [altSignMat_def, isSymm_blockDiagAdj_iff]
  intro k
  exact Matrix.isSymm_one.smul ((-1 : ℝ) ^ k.1)

lemma altSignMat_mul_self (p d : ℕ) : altSignMat p d * altSignMat p d = 1 := by
  rw [altSignMat_def, blockDiagAdj_mul_blockDiagAdj]
  have h1 : (fun k : Fin p ↦ (((-1 : ℝ) ^ k.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (((-1 : ℝ) ^ k.1) • (1 : Matrix (Fin d) (Fin d) ℝ))) = fun _ ↦ 1 := by
    funext k
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, ← mul_pow]
    norm_num
  rw [h1, blockDiagAdj_one]

private lemma altSignMat_toEuclideanLin (p d : ℕ) (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    (altSignMat p d).toEuclideanLin x = altSignEquiv p d x := by
  ext ⟨i, a⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, altSignEquiv_apply,
    Fintype.sum_prod_type, altSignMat_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma neg_one_pow_mul_of_dist_eq_one {m n : ℕ} (h : Nat.dist m n = 1) :
    (-1 : ℝ) ^ m * (-1 : ℝ) ^ n = -1 := by
  rw [Nat.dist_eq_max_sub_min] at h
  rcases le_total m n with hmn | hnm
  · have hn : n = m + 1 := by omega
    subst hn; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  · have hm : m = n + 1 := by omega
    subst hm; rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ) ((-1 : ℝ) ^ n), ← mul_assoc, ← mul_pow]
    norm_num

/-- The covariance solution for repulsive path weights equals the alternating sign-flip
congruence of the default path-graph entropic OT covariance solution
(`multimargins_main.tex:207-209`). -/
theorem weightedSolution_pathRepulsiveWeights {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    weightedSolution (pathRepulsiveWeights p d) S ε =
      altSignMat p d * graphSolution (bandedGraph p 1) S ε * altSignMat p d := by
  symm
  let G := bandedGraph p 1
  set C₀ := graphSolution G S ε
  set D := altSignMat p d
  set C₁ := D * C₀ * D
  have hC₀_pd : C₀.PosDef := graphSolution_posDef G hε hS
  have hC₀_diag : blockDiag C₀ = S := graphSolution_blockDiag G hε hS
  have hD_symm : D.IsSymm := altSignMat_isSymm p d
  have hD_sq : D * D = 1 := altSignMat_mul_self p d
  have hC₁_symm : C₁.IsSymm := by
    rw [Matrix.IsSymm, show C₁ = D * C₀ * D from rfl, Matrix.transpose_mul, Matrix.transpose_mul,
      hD_symm.eq, (Matrix.isHermitian_iff_isSymm.mp hC₀_pd.isHermitian).eq, Matrix.mul_assoc]
  have hC₁_pd : C₁.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hC₁_symm, fun {v} hv ↦ ?_⟩
    have hDv : D *ᵥ v ≠ 0 := fun h0 ↦ hv (by
      calc
        v = (1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (D * D) *ᵥ v := by rw [hD_sq]
        _ = D *ᵥ (D *ᵥ v) := (Matrix.mulVec_mulVec v D D).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    have hquad : v ⬝ᵥ C₁ *ᵥ v = (D *ᵥ v) ⬝ᵥ C₀ *ᵥ (D *ᵥ v) := by
      calc
        v ⬝ᵥ (D * C₀ * D) *ᵥ v = v ⬝ᵥ D *ᵥ (C₀ *ᵥ (D *ᵥ v)) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = (v ᵥ* D) ⬝ᵥ C₀ *ᵥ (D *ᵥ v) := Matrix.dotProduct_mulVec v D _
        _ = (v ᵥ* Dᵀ) ⬝ᵥ C₀ *ᵥ (D *ᵥ v) := by rw [hD_symm.eq]
        _ = (D *ᵥ v) ⬝ᵥ C₀ *ᵥ (D *ᵥ v) := by rw [Matrix.vecMul_transpose]
    simpa [star_trivial, hquad] using (Matrix.posDef_iff_dotProduct_mulVec.mp hC₀_pd).2 hDv
  have hconj_blk : ∀ (M : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) (i j : Fin p),
      blockOffDiag (D * M * D) i j = ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ j.1) • blockOffDiag M i j := by
    intro M i j
    rw [show D = blockDiagAdj (fun k : Fin p ↦ ((-1 : ℝ) ^ k.1) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) from altSignMat_def p d,
      Matrix.mul_assoc, blockDiag_mul_blockDiagAdj, blockOffDiag_mul_blockDiagAdj]
    simp [smul_smul, mul_comm]
  have hC₁_diag : blockDiag C₁ = S := by
    ext i a b
    have hbi := hconj_blk C₀ i i
    rw [blockOffDiag_self, blockOffDiag_self, ← mul_pow] at hbi
    have hbi' : blockDiag C₁ i = blockDiag C₀ i := by simpa [C₁] using hbi
    rw [hbi', hC₀_diag]
  have hC₁_mem : C₁ ∈ CovConstraintSet S :=
    mem_covConstraintSet_iff.mpr ⟨hC₁_pd.posSemidef, hC₁_diag⟩
  obtain ⟨Λ₀, hΛ₀_symm, _, hkkt₀, _, _⟩ := exists_kkt_graphSolution G hε hS
  rw [← weightedLaplacian_defaultGraphWeights G d] at hkkt₀
  let L₀ := weightedLaplacian (defaultGraphWeights G d)
  let L₁ := weightedLaplacian (pathRepulsiveWeights p d)
  let Δ : Fin p → Matrix (Fin d) (Fin d) ℝ := blockDiag (D * L₀ * D - L₁)
  let Λ₁ : Fin p → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Δ i + Λ₀ i
  have hL₀_symm : L₀.IsSymm := weightedLaplacian_isSymm (defaultGraphWeights G d)
  have hL₁_symm : L₁.IsSymm := weightedLaplacian_isSymm (pathRepulsiveWeights p d)
  have hDL₀D_symm : (D * L₀ * D).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hD_symm.eq, hL₀_symm.eq,
      Matrix.mul_assoc]
  have hΔ_symm : ∀ i, (Δ i).IsSymm := fun i ↦ by
    rw [show Δ i = (D * L₀ * D - L₁).submatrix (Prod.mk i) (Prod.mk i) from blockDiag_def _ i]
    exact (hDL₀D_symm.sub hL₁_symm).submatrix (Prod.mk i)
  have hΛ₁_symm : ∀ i, (Λ₁ i).IsSymm := fun i ↦ (hΔ_symm i).add (hΛ₀_symm i)
  have hC₁_inv : C₁⁻¹ = D * C₀⁻¹ * D := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet₀ : IsUnit C₀.det := isUnit_iff_ne_zero.mpr hC₀_pd.det_pos.ne'
    calc
      (D * C₀ * D) * (D * C₀⁻¹ * D) = D * (C₀ * ((D * D) * (C₀⁻¹ * D))) := by
        simp only [Matrix.mul_assoc]
      _ = D * ((C₀ * C₀⁻¹) * D) := by rw [hD_sq, Matrix.one_mul, Matrix.mul_assoc]
      _ = D * D := by rw [Matrix.mul_nonsing_inv C₀ hdet₀, Matrix.one_mul]
      _ = 1 := hD_sq
  have hDΛ₀D : D * blockDiagAdj Λ₀ * D = blockDiagAdj Λ₀ := by
    rw [show D = blockDiagAdj (fun k : Fin p ↦ ((-1 : ℝ) ^ k.1) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) from altSignMat_def p d,
      blockDiagAdj_mul_blockDiagAdj, blockDiagAdj_mul_blockDiagAdj]
    congr 1; funext k
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← mul_pow]
    norm_num
  have hL_diff : D * L₀ * D - L₁ = blockDiagAdj Δ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij; simp [Δ]
    · have h0 : blockOffDiag (D * L₀ * D - L₁) i j = 0 := by
        rw [blockOffDiag_sub, hconj_blk L₀ i j,
          blockOffDiag_weightedLaplacian_of_ne (defaultGraphWeights G d) hij,
          blockOffDiag_weightedLaplacian_of_ne (pathRepulsiveWeights p d) hij,
          defaultGraphWeights_val, pathRepulsiveWeights_val]
        by_cases hadj : (bandedGraph p 1).Adj i j
        · have hdist : Nat.dist i.1 j.1 = 1 := (bandedGraph_one_eq_path p i j).mp hadj
          simp only [G, hadj, ↓reduceIte, neg_one_pow_mul_of_dist_eq_one hdist, neg_smul, one_smul,
            neg_neg, sub_self]
        · simp only [G, hadj, ↓reduceIte, smul_zero, neg_zero, sub_self]
      have h0ab := congrFun (congrFun h0 a) b
      simpa [hij, blockOffDiag_apply] using h0ab
  refine weightedSolution_of_kkt (pathRepulsiveWeights p d) hε hS hC₁_mem hC₁_pd ⟨Λ₁, hΛ₁_symm, ?_⟩
  have hΛ₁_eq : blockDiagAdj Λ₁ = blockDiagAdj Δ + blockDiagAdj Λ₀ := by
    rw [← blockDiagAdj_add]; rfl
  calc
    ε • C₁⁻¹ = ε • (D * C₀⁻¹ * D) := by rw [hC₁_inv]
    _ = D * (ε • C₀⁻¹) * D := by rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    _ = D * (L₀ + blockDiagAdj Λ₀) * D := by rw [hkkt₀]
    _ = D * L₀ * D + D * blockDiagAdj Λ₀ * D := by rw [Matrix.mul_add, Matrix.add_mul]
    _ = (L₁ + blockDiagAdj Δ) + blockDiagAdj Λ₀ := by rw [eq_add_of_sub_eq' hL_diff, hDΛ₀D]
    _ = L₁ + blockDiagAdj Λ₁ := by rw [add_assoc, hΛ₁_eq]

/-- The Gaussian law for repulsive path weights equals the pushforward of the default path-graph
entropic OT Gaussian law under the alternating sign-flip `altSignEquiv p d`
(`multimargins_main.tex:207-209`). -/
theorem multivariateGaussian_pathRepulsiveWeights {p d : ℕ}
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hε : 0 < ε) (hS : ∀ i, (S i).PosDef) :
    multivariateGaussian 0 (weightedSolution (pathRepulsiveWeights p d) S ε) =
      (multivariateGaussian 0 (graphSolution (bandedGraph p 1) S ε)).map (altSignEquiv p d) := by
  rw [weightedSolution_pathRepulsiveWeights hε hS]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p × Fin d))
    (graphSolution_posDef (bandedGraph p 1) hε hS).posSemidef (altSignMat p d) 0
  have hfun : (fun x : EuclideanSpace ℝ (Fin p × Fin d) ↦
      (altSignMat p d).toEuclideanLin x + 0) = altSignEquiv p d := by
    ext x q
    simp [altSignMat_toEuclideanLin]
  rw [hfun, map_zero, add_zero, (altSignMat_isSymm p d).eq] at hmap
  exact hmap.symm

end

end Papers.arxiv_2610_40070
