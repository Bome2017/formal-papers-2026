module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07459.MatrixConcentration
public import Papers.arxiv_2606_07459.SparsifierDefs

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Matrix Bernstein Operator Norm Bound and Second-Order Resolvent Remainder

Probabilistic bounds via matrix concentration of Joshua Steier,
*Adjacency Spectral Radius Under Laplacian Sparsification: Deterministic and Probabilistic Bounds*
(`arXiv:2606.07459v1`), formalized in Lean under standard Lean axioms.

## Main declarations
- **Edge perturbation bridges and centered sample summands**:
  `edgeAdjMatrix_eq_symmPairMatrix`, `isSymm_edgeAdjMatrix`, `isHermitian_edgeAdjMatrix`,
  `opNorm_edgeAdjMatrix_of_ne`, `opNorm_edgeAdjMatrix_of_adj`, `sq_edgeAdjMatrix_of_ne`,
  `dotProduct_edgeAdjMatrix_mulVec_of_ne`, `opNorm_adjMatrixReal_eq_adjSpectralRadius`,
  `opNorm_adjMatrixReal_le_maxDegreeNat`, `inv_ssEdgeProb_le`, `ssSampleTerm`,
  `sum_ssSampleTerm_eq_perturbationMatrix`, `iIndepFun_ssSampleTerm`, `isSymm_ssSampleTerm`,
  `integral_ssSampleTerm_eq_zero`, `opNorm_ssSampleTerm_le`, `sum_integral_sq_ssSampleTerm_le`.
- **Universal operator norm and Weyl eigenvalue distortion bounds**:
  `ssSparsifier_opNorm_perturbation_probReal_le_of_budget_le`,
  `ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le`,
  `ssSparsifier_opNorm_perturbation_probReal_le`,
  `ssSparsifier_opNorm_perturbation_probReal_ge`,
  `abs_adjSpectralRadius_sub_le_opNorm_perturbation`,
  `ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge_of_budget_le`,
  `ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge`.
- **Second-order resolvent remainder and expected perturbation variance**:
  `rayleigh_adjSpectralRadius_ge_add_firstOrder`,
  `resolvent_adjSpectralRadius_remainder_bounds`,
  `ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge_of_budget_le`,
  `ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge`,
  `integral_perturbationMatrix_mulVec_perronVec_sq_le_div_q`,
  `integral_perturbationMatrix_mulVec_perronVec_sq_le_of_budget_le`,
  `integral_perturbationMatrix_mulVec_perronVec_sq_le`,
  `completeGraph_fin_five_bernstein_resolvent_benchmark`.

## Source correspondence
- `\label{lem:re-bounds}`: proved in `Papers.arxiv_2606_07459.SparsifierDefs` as
  `effectiveResistance_le_one`, `inv_min_degree_le_effectiveResistance`, and
  `inv_maxDegree_le_effectiveResistance`.
- `\label{thm:bernstein}`: `ssSampleTerm`, `sum_ssSampleTerm_eq_perturbationMatrix`,
  `iIndepFun_ssSampleTerm`, `integral_ssSampleTerm_eq_zero`, `opNorm_ssSampleTerm_le`,
  `sum_integral_sq_ssSampleTerm_le`, `ssSparsifier_opNorm_perturbation_probReal_le_of_budget_le`,
  `ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le`,
  `ssSparsifier_opNorm_perturbation_probReal_le`,
  `ssSparsifier_opNorm_perturbation_probReal_ge`.
- `\label{cor:weyl}`: `abs_adjSpectralRadius_sub_le_opNorm_perturbation`,
  `ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge_of_budget_le`,
  `ssSparsifier_abs_adjSpectralRadius_sub_probReal_le_of_budget_le`,
  `ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge`,
  `ssSparsifier_abs_adjSpectralRadius_sub_probReal_le`.
- `\label{thm:resolvent}`: `rayleigh_adjSpectralRadius_ge_add_firstOrder`,
  `resolvent_adjSpectralRadius_remainder_bounds`,
  `ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge_of_budget_le`,
  `ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge`.
- `\label{prop:variance}`: `integral_perturbationMatrix_mulVec_perronVec_sq_le_div_q`,
  `integral_perturbationMatrix_mulVec_perronVec_sq_le_of_budget_le`,
  `integral_perturbationMatrix_mulVec_perronVec_sq_le`.

## Formalization Notes
None.
-/

public section

open ElectricalNetwork Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Edge Perturbation Matrices and Centered Sample Summands -/

section EdgePerturbationBridges

/-- For any distinct vertices `u ≠ v`, `edgeAdjMatrix s(u, v)` agrees with `symmPairMatrix u v`. -/
theorem edgeAdjMatrix_eq_symmPairMatrix {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    edgeAdjMatrix s(u, v) = symmPairMatrix u v := by
  rw [edgeAdjMatrix_eq_vecMulVec_add huv, symmPairMatrix_def,
    Matrix.single_eq_single_vecMulVec_single, Matrix.single_eq_single_vecMulVec_single]

/-- Every edge adjacency matrix `edgeAdjMatrix e` is symmetric. -/
theorem isSymm_edgeAdjMatrix {V : Type*} (e : Sym2 V) : (edgeAdjMatrix e).IsSymm := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv; rw [edgeAdjMatrix_self]; exact Matrix.isSymm_zero
    · rw [edgeAdjMatrix_eq_symmPairMatrix huv]; exact isSymm_symmPairMatrix u v

/-- Every edge adjacency matrix `edgeAdjMatrix e` is Hermitian. -/
theorem isHermitian_edgeAdjMatrix {V : Type*} (e : Sym2 V) : (edgeAdjMatrix e).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_edgeAdjMatrix e)

/-- Exact Euclidean operator norm `‖edgeAdjMatrix s(u, v)‖ = 1` for distinct vertices `u ≠ v`. -/
theorem opNorm_edgeAdjMatrix_of_ne {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) : ‖edgeAdjMatrix s(u, v)‖ = 1 := by
  rw [edgeAdjMatrix_eq_symmPairMatrix huv, opNorm_symmPairMatrix huv]

/-- Exact Euclidean operator norm `‖edgeAdjMatrix s(u, v)‖ = 1` for every edge `G.Adj u v`. -/
theorem opNorm_edgeAdjMatrix_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) : ‖edgeAdjMatrix s(u, v)‖ = 1 :=
  opNorm_edgeAdjMatrix_of_ne (G.ne_of_adj hadj)

/-- For distinct vertices `u ≠ v`,
`(edgeAdjMatrix s(u, v)) ^ 2 = Matrix.single u u 1 + Matrix.single v v 1`. -/
theorem sq_edgeAdjMatrix_of_ne {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) :
    (edgeAdjMatrix s(u, v)) ^ 2 = Matrix.single u u 1 + Matrix.single v v 1 := by
  rw [edgeAdjMatrix_eq_symmPairMatrix huv, sq_symmPairMatrix huv]

/-- Quadratic form of `edgeAdjMatrix s(u, v)` for distinct vertices `u ≠ v`:
`x ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ x) = 2 * x u * x v`. -/
theorem dotProduct_edgeAdjMatrix_mulVec_of_ne {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (x : V → ℝ) :
    x ⬝ᵥ (edgeAdjMatrix s(u, v) *ᵥ x) = 2 * x u * x v := by
  classical
  rw [edgeAdjMatrix_eq_symmPairMatrix huv, dotProduct_symmPairMatrix_mulVec]

/-- The Euclidean operator norm of `adjMatrixReal G` equals `G.adjSpectralRadius`. -/
theorem opNorm_adjMatrixReal_eq_adjSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ‖adjMatrixReal G‖ = G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [SimpleGraph.adjSpectralRadius_isEmpty, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_eq_of_bounds le_rfl (fun x ↦ ?_) fun _ h _ ↦ h
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · let hH := isHermitian_adjMatrixReal G
    let hS := isSymm_adjMatrixReal G
    have hrad : (adjMatrixReal G).realSpectralRadius = G.adjSpectralRadius := by
      rw [← resistorNetwork_one_networkAdjMatrix, ← networkAdjSpectralRadius_def,
        resistorNetwork_one_networkAdjSpectralRadius]
    rw [hH.l2_opNorm_eq_norm_eigenvalues, ← hrad, hS.realSpectralRadius_eq_max_abs_eigenvalues]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
      · obtain ⟨i₀⟩ := ‹Nonempty V›
        exact (abs_nonneg _).trans
          (Finset.le_sup' (fun j : V ↦ |hH.eigenvalues j|) (Finset.mem_univ i₀))
      · rw [Real.norm_eq_abs]
        exact Finset.le_sup' (fun j : V ↦ |hH.eigenvalues j|) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i

/-- Maximum-degree upper bound `‖adjMatrixReal G‖ ≤ maxDegreeNat G` on the Euclidean operator
norm of `adjMatrixReal G`. -/
theorem opNorm_adjMatrixReal_le_maxDegreeNat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ‖adjMatrixReal G‖ ≤ (maxDegreeNat G : ℝ) := by
  classical
  rw [opNorm_adjMatrixReal_eq_adjSpectralRadius]
  exact adjSpectralRadius_le_maxDegreeNat G

/-- Upper bound `1 / ssEdgeProb G s(u, v) ≤ (|V| - 1) * maxDegreeNat G` on the inverse
Spielman–Srivastava sampling probability of any edge `G.Adj u v`. -/
theorem inv_ssEdgeProb_le {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hadj : G.Adj u v) :
    1 / ssEdgeProb G s(u, v) ≤ ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) := by
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have hΔ : 0 < (maxDegreeNat G : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hRe_pos : 0 < G.effectiveResistance 1 u v := effectiveResistance_pos hG hadj
  have hRe_ge : 1 / (maxDegreeNat G : ℝ) ≤ G.effectiveResistance 1 u v :=
    inv_maxDegree_le_effectiveResistance hG hadj
  have hinv_Re : 1 / G.effectiveResistance 1 u v ≤ (maxDegreeNat G : ℝ) := by
    rw [div_le_iff₀ hRe_pos]
    have hmul := mul_le_mul_of_nonneg_left hRe_ge hΔ.le
    rwa [mul_one_div_cancel hΔ.ne'] at hmul
  rw [ssEdgeProb_mk_of_connected hG u v, one_div_div]
  calc ((Fintype.card V : ℝ) - 1) / G.effectiveResistance 1 u v
      = ((Fintype.card V : ℝ) - 1) * (1 / G.effectiveResistance 1 u v) :=
          div_eq_mul_one_div _ _
    _ ≤ ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) :=
        mul_le_mul_of_nonneg_left hinv_Re hn1.le

end EdgePerturbationBridges

section SampleTerms

variable {V : Type*} [Fintype V]

/-- Single-sample centered adjacency matrix summand
$X_k(\omega) = \frac{1}{q \, p_{\omega(k)}} P_{\omega(k)} - \frac{1}{q} A_G$
associated with the $k$-th i.i.d. Spielman–Srivastava edge draw. -/
noncomputable def ssSampleTerm {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) : Matrix V V ℝ :=
  (1 / ((q : ℝ) * ssEdgeProb G (ω k).val)) • edgeAdjMatrix (ω k).val -
    (1 / (q : ℝ)) • adjMatrixReal G

/-- Definitional unfolding of `ssSampleTerm`. -/
theorem ssSampleTerm_def {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) :
    ssSampleTerm ω k =
      (1 / ((q : ℝ) * ssEdgeProb G (ω k).val)) • edgeAdjMatrix (ω k).val -
        (1 / (q : ℝ)) • adjMatrixReal G := by rfl

/-- Entrywise evaluation of `ssSampleTerm`. -/
@[simp, grind =]
theorem ssSampleTerm_apply {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) (u v : V) :
    ssSampleTerm ω k u v =
      (1 / ((q : ℝ) * ssEdgeProb G (ω k).val)) * edgeAdjMatrix (ω k).val u v -
        (1 / (q : ℝ)) * adjMatrixReal G u v := by rfl

/-- Each centered sample summand `ssSampleTerm ω k` is symmetric. -/
theorem isSymm_ssSampleTerm {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) : (ssSampleTerm ω k).IsSymm :=
  ((isSymm_edgeAdjMatrix (ω k).val).smul _).sub ((isSymm_adjMatrixReal G).smul _)

/-- Each centered sample summand `ssSampleTerm ω k` is Hermitian. -/
theorem isHermitian_ssSampleTerm {G : SimpleGraph V} {q : ℕ}
    (ω : Fin q → GraphEdge G) (k : Fin q) : (ssSampleTerm ω k).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_ssSampleTerm ω k)

/-- Exact sum decomposition $\sum_{k=1}^q X_k(\omega) = A_{H(\omega)} - A_G$ for `0 < q`. -/
theorem sum_ssSampleTerm_eq_perturbationMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (hq : 0 < q) (ω : Fin q → GraphEdge G) :
    ∑ k : Fin q, ssSampleTerm ω k = perturbationMatrix G (ssSparsifier hG ω) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp_rw [ssSampleTerm_def]
  rw [Finset.sum_sub_distrib, ← ssSparsifier_networkAdjMatrix_eq_sum hG ω, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
    mul_inv_cancel₀ hq0, one_smul, perturbationMatrix_def]

/-- Mutual independence of the sample summands `k ↦ ssSampleTerm · k` under
`ssSampleMeasure hG q`. -/
theorem iIndepFun_ssSampleTerm [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (q : ℕ) :
    iIndepFun (fun k ω ↦ ssSampleTerm ω k) (ssSampleMeasure hG q) := by
  rw [ssSampleMeasure_def]
  exact (iIndepFun_pi (X := fun _ : Fin q ↦ (id : GraphEdge G → GraphEdge G))
    (fun _ ↦ aemeasurable_id)).comp
    (fun _ e ↦ (1 / ((q : ℝ) * ssEdgeProb G e.val)) • edgeAdjMatrix e.val -
      (1 / (q : ℝ)) • adjMatrixReal G)
    (fun _ ↦ measurable_of_finite _)

private lemma ssEdgeProb_pos_of_graphEdge [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    (e : GraphEdge G) : 0 < ssEdgeProb G e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact ssEdgeProb_pos hG (mem_edgeFinsetClassical.mp he)

/-- Entrywise centering $\mathbb{E}[(X_k)_{uv}] = 0$ of `ssSampleTerm ω k`. -/
theorem integral_ssSampleTerm_apply_eq_zero [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (k : Fin q) (u v : V) :
    ∫ ω, ssSampleTerm ω k u v ∂(ssSampleMeasure hG q) = 0 := by
  let g : GraphEdge G → ℝ := fun e ↦
    (1 / ((q : ℝ) * ssEdgeProb G e.val)) * edgeAdjMatrix e.val u v -
      (1 / (q : ℝ)) * adjMatrixReal G u v
  have hmp := measurePreserving_eval (fun _ : Fin q ↦ (ssEdgePMF hG).toMeasure) k
  have heval : ∫ ω, ssSampleTerm ω k u v ∂(ssSampleMeasure hG q) =
      ∫ e, g e ∂(ssEdgePMF hG).toMeasure := by
    change ∫ ω, g (ω k) ∂(ssSampleMeasure hG q) = ∫ e, g e ∂(ssEdgePMF hG).toMeasure
    rw [← hmp.map_eq, ssSampleMeasure_def]
    exact (integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable).symm
  rw [heval, PMF.integral_eq_sum]
  simp only [g, ssEdgePMF_toReal, smul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib]
  have hterm1 : ∑ e : GraphEdge G,
      ssEdgeProb G e.val * ((1 / ((q : ℝ) * ssEdgeProb G e.val)) * edgeAdjMatrix e.val u v) =
      (1 / (q : ℝ)) * adjMatrixReal G u v := by
    have hpt : ∀ e : GraphEdge G,
        ssEdgeProb G e.val * ((1 / ((q : ℝ) * ssEdgeProb G e.val)) * edgeAdjMatrix e.val u v) =
          (1 / (q : ℝ)) * edgeAdjMatrix e.val u v := fun e ↦ by
      have hp : ssEdgeProb G e.val ≠ 0 := (ssEdgeProb_pos_of_graphEdge hG e).ne'
      field_simp [hp]
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    have hmat := congrFun (congrFun (sum_edgeAdjMatrix_eq_adjMatrixReal G) u) v
    rw [← hmat, ← GraphEdge.sum_eq_sum_edgeFinsetClassical G edgeAdjMatrix, Matrix.sum_apply]
  have hterm2 : ∑ e : GraphEdge G,
      ssEdgeProb G e.val * ((1 / (q : ℝ)) * adjMatrixReal G u v) =
      (1 / (q : ℝ)) * adjMatrixReal G u v := by
    rw [← Finset.sum_mul, GraphEdge.sum_eq_sum_edgeFinsetClassical G (fun e ↦ ssEdgeProb G e),
      sum_ssEdgeProb_eq_one hG, one_mul]
  rw [hterm1, hterm2, sub_self]

/-- Matrix-valued centering $\mathbb{E}[X_k] = 0$ of `ssSampleTerm ω k`. -/
theorem integral_ssSampleTerm_eq_zero [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (k : Fin q) :
    ∫ ω, ssSampleTerm ω k ∂(ssSampleMeasure hG q) = 0 := by
  ext u v
  let ev : Matrix V V ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (ev.integral_comp_comm
    (Integrable.of_finite (f := fun ω ↦ ssSampleTerm ω k))).symm.trans
    ((integral_ssSampleTerm_apply_eq_zero hG k u v).trans (Matrix.zero_apply u v).symm)

/-- Bilinear-form centering $\mathbb{E}[x^\top X_k y] = 0$ for any vectors `x, y : V → ℝ`. -/
theorem integral_dotProduct_ssSampleTerm_mulVec_eq_zero [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (k : Fin q) (x y : V → ℝ) :
    ∫ ω, (x ⬝ᵥ (ssSampleTerm ω k *ᵥ y)) ∂(ssSampleMeasure hG q) = 0 := by
  simp only [dotProduct, Matrix.mulVec]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hlin : (fun ω : Fin q → GraphEdge G ↦ x u * (ssSampleTerm ω k u v * y v)) =
      fun ω ↦ (x u * y v) * ssSampleTerm ω k u v := by ext ω; ring
  rw [hlin, integral_const_mul, integral_ssSampleTerm_apply_eq_zero hG k u v, mul_zero]

/-- Almost-sure operator norm bound
`‖ssSampleTerm ω k‖ ≤ 2 * (|V| - 1) * maxDegreeNat G / q`. -/
theorem opNorm_ssSampleTerm_le [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (ω : Fin q → GraphEdge G) (k : Fin q) :
    ‖ssSampleTerm ω k‖ ≤ 2 * ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) / (q : ℝ) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr k.pos
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1 : 1 ≤ (Fintype.card V : ℝ) - 1 := by linarith
  rcases hωk : ω k with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := mem_edgeFinsetClassical.mp he
    have hp_pos : 0 < ssEdgeProb G s(u, v) := ssEdgeProb_pos hG hadj
    have hY_norm :
        ‖(1 / ((q : ℝ) * ssEdgeProb G s(u, v))) • edgeAdjMatrix s(u, v)‖ ≤
          ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) / (q : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), opNorm_edgeAdjMatrix_of_adj hadj,
        mul_one, one_div, mul_inv, mul_comm ((q : ℝ)⁻¹), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right
        ((one_div (ssEdgeProb G s(u, v))) ▸ inv_ssEdgeProb_le hG hadj) hq.le
    have hA_norm :
        ‖(1 / (q : ℝ)) • adjMatrixReal G‖ ≤
          ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) / (q : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ hq.le
      calc ‖adjMatrixReal G‖ ≤ (maxDegreeNat G : ℝ) := opNorm_adjMatrixReal_le_maxDegreeNat G
        _ = 1 * (maxDegreeNat G : ℝ) := (one_mul _).symm
        _ ≤ ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) :=
            mul_le_mul_of_nonneg_right hn1 (Nat.cast_nonneg _)
    calc ‖ssSampleTerm ω k‖
        = ‖(1 / ((q : ℝ) * ssEdgeProb G s(u, v))) • edgeAdjMatrix s(u, v) -
            (1 / (q : ℝ)) • adjMatrixReal G‖ := by rw [ssSampleTerm_def, hωk]
      _ ≤ ‖(1 / ((q : ℝ) * ssEdgeProb G s(u, v))) • edgeAdjMatrix s(u, v)‖ +
            ‖(1 / (q : ℝ)) • adjMatrixReal G‖ := norm_sub_le _ _
      _ ≤ ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) / (q : ℝ) +
            ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) / (q : ℝ) :=
          add_le_add hY_norm hA_norm
      _ = 2 * ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) / (q : ℝ) := by ring

private lemma sum_adj_pairs_eq_two_mul_edgeFinset (G : SimpleGraph V) (g : Sym2 V → ℝ) :
    (∑ u : V, ∑ v : V, let _ := Classical.decRel G.Adj; if G.Adj u v then g s(u, v) else 0) =
      2 * ∑ e ∈ edgeFinsetClassical G, g e := by
  classical
  rw [edgeFinsetClassical_eq]
  let S : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hlhs : (∑ u : V, ∑ v : V, if G.Adj u v then g s(u, v) else 0) =
      ∑ p ∈ S, g s(p.1, p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact (Finset.mem_filter.mp hp).2
  rw [hlhs, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    have hfib : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ huv (Prod.mk.inj h).1), Sym2.eq_swap]; ring

private lemma isHermitian_integral_sq_ssSampleTerm [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {q : ℕ} (k : Fin q) :
    (∫ ω, (ssSampleTerm ω k) ^ 2 ∂(ssSampleMeasure hG q)).IsHermitian := by
  refine Matrix.isHermitian_iff_isSymm.mpr ?_
  let T : Matrix V V ℝ →L[ℝ] Matrix V V ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }
  have hT : (∫ ω, (ssSampleTerm ω k) ^ 2 ∂(ssSampleMeasure hG q))ᵀ =
      ∫ ω, ((ssSampleTerm ω k) ^ 2)ᵀ ∂(ssSampleMeasure hG q) :=
    (T.integral_comp_comm Integrable.of_finite).symm
  change (∫ ω, (ssSampleTerm ω k) ^ 2 ∂(ssSampleMeasure hG q))ᵀ =
    ∫ ω, (ssSampleTerm ω k) ^ 2 ∂(ssSampleMeasure hG q)
  rw [hT]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [sq, Matrix.transpose_mul, (isSymm_ssSampleTerm ω k).eq]

/-- Loewner matrix variance bound
$\sum_{k=1}^q \mathbb{E}[X_k^2] \preceq \frac{(|V| - 1) \Delta(G)^2}{q} I$ for `0 < q`. -/
theorem sum_integral_sq_ssSampleTerm_le [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℕ} (hq : 0 < q) :
    ∑ k : Fin q, ∫ ω, (ssSampleTerm ω k) ^ 2 ∂(ssSampleMeasure hG q) ≤
      (((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 / (q : ℝ)) • (1 : Matrix V V ℝ) := by
  classical
  set μ := ssSampleMeasure hG q
  set v_proxy : ℝ := ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 / (q : ℝ)
  have hsum_herm : (∑ k : Fin q, ∫ ω, (ssSampleTerm ω k) ^ 2 ∂μ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (isHermitian_integral_sq_ssSampleTerm hG k).eq
  have hrhs_herm : (v_proxy • (1 : Matrix V V ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hrhs_herm.sub hsum_herm) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg, Matrix.sum_mulVec, dotProduct_sum]
  have hsingle : ∀ k : Fin q,
      x ⬝ᵥ ((∫ ω, (ssSampleTerm ω k) ^ 2 ∂μ) *ᵥ x) ≤
        (((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 / (q : ℝ) ^ 2) * (x ⬝ᵥ x) := by
    intro k
    let Lx : Matrix V V ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
        map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hcomm : x ⬝ᵥ ((∫ ω, (ssSampleTerm ω k) ^ 2 ∂μ) *ᵥ x) =
        ∫ ω, (x ⬝ᵥ ((ssSampleTerm ω k) ^ 2 *ᵥ x)) ∂μ :=
      (Lx.integral_comp_comm Integrable.of_finite).symm
    rw [hcomm]
    let Y : (Fin q → GraphEdge G) → Matrix V V ℝ :=
      fun ω ↦ (1 / ((q : ℝ) * ssEdgeProb G (ω k).val)) • edgeAdjMatrix (ω k).val
    have hsq_X : ∀ ω : Fin q → GraphEdge G, x ⬝ᵥ ((ssSampleTerm ω k) ^ 2 *ᵥ x) =
        ∑ i : V, ((ssSampleTerm ω k *ᵥ x) i) ^ 2 := fun ω ↦ by
      rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, (isSymm_ssSampleTerm ω k).eq]
      simp [dotProduct, sq]
    have hsq_Y : ∀ ω : Fin q → GraphEdge G,
        x ⬝ᵥ ((Y ω) ^ 2 *ᵥ x) = ∑ i : V, ((Y ω *ᵥ x) i) ^ 2 := fun ω ↦ by
      have hYs : (Y ω).IsSymm := (isSymm_edgeAdjMatrix (ω k).val).smul _
      rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, hYs.eq]
      simp [dotProduct, sq]
    have hle_Y : ∫ ω, (x ⬝ᵥ ((ssSampleTerm ω k) ^ 2 *ᵥ x)) ∂μ ≤
        ∫ ω, (x ⬝ᵥ ((Y ω) ^ 2 *ᵥ x)) ∂μ := by
      simp_rw [hsq_X, hsq_Y]
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite,
        integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      set a : ℝ := (((1 / (q : ℝ)) • adjMatrixReal G) *ᵥ x) i
      have hYi : ∀ ω : Fin q → GraphEdge G, ((Y ω *ᵥ x) i) ^ 2 =
          ((ssSampleTerm ω k *ᵥ x) i) ^ 2 + 2 * a * (ssSampleTerm ω k *ᵥ x) i + a ^ 2 := fun ω ↦ by
        have hrel : (Y ω *ᵥ x) i = (ssSampleTerm ω k *ᵥ x) i + a := by
          simp [Y, a, ssSampleTerm_def, Matrix.sub_mulVec]
        rw [hrel]; ring
      simp_rw [hYi]
      rw [integral_add
          (Integrable.of_finite (f := fun ω : Fin q → GraphEdge G ↦
            ((ssSampleTerm ω k *ᵥ x) i) ^ 2 + 2 * a * (ssSampleTerm ω k *ᵥ x) i))
          (integrable_const _),
        integral_add
          (Integrable.of_finite (f := fun ω : Fin q → GraphEdge G ↦
            ((ssSampleTerm ω k *ᵥ x) i) ^ 2))
          (Integrable.of_finite (f := fun ω : Fin q → GraphEdge G ↦
            2 * a * (ssSampleTerm ω k *ᵥ x) i)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      have hmean_i : ∫ ω, (ssSampleTerm ω k *ᵥ x) i ∂μ = 0 := by
        have hdot : ∀ ω : Fin q → GraphEdge G,
            (ssSampleTerm ω k *ᵥ x) i = (Pi.single i 1 : V → ℝ) ⬝ᵥ (ssSampleTerm ω k *ᵥ x) :=
          fun ω ↦ by rw [single_dotProduct, one_mul]
        simp_rw [hdot]
        exact integral_dotProduct_ssSampleTerm_mulVec_eq_zero hG k (Pi.single i 1) x
      rw [hmean_i, mul_zero, add_zero]
      linarith [sq_nonneg a]
    refine hle_Y.trans ?_
    let gY : GraphEdge G → ℝ :=
      fun e ↦ (1 / ((q : ℝ) * ssEdgeProb G e.val)) ^ 2 * (x ⬝ᵥ ((edgeAdjMatrix e.val) ^ 2 *ᵥ x))
    have hY_eq : ∀ ω, x ⬝ᵥ ((Y ω) ^ 2 *ᵥ x) = gY (ω k) := fun ω ↦ by
      dsimp [Y, gY]
      rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [hY_eq]
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ (ssEdgePMF hG).toMeasure) k
    have heval : ∫ ω, gY (ω k) ∂μ = ∫ e, gY e ∂(ssEdgePMF hG).toMeasure := by
      dsimp only [μ]
      rw [← hmp.map_eq, ssSampleMeasure_def]
      exact (integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite gY).aestronglyMeasurable).symm
    rw [heval, PMF.integral_eq_sum]
    have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
    have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    let f_edge : Sym2 V → ℝ := fun e ↦
      (1 / (G.resistorNetwork 1).mpEffectiveResistanceSym2 e) *
        (x ⬝ᵥ ((edgeAdjMatrix e) ^ 2 *ᵥ x))
    have hterm_e : ∀ e : GraphEdge G,
        (ssEdgePMF hG e).toReal • gY e =
          (((Fintype.card V : ℝ) - 1) / (q : ℝ) ^ 2) * f_edge e.val := fun e ↦ by
      rcases e with ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := mem_edgeFinsetClassical.mp he₀
        have hRe : G.effectiveResistance 1 u v ≠ 0 := (effectiveResistance_pos hG hadj).ne'
        rw [ssEdgePMF_toReal, smul_eq_mul]
        dsimp [gY, f_edge]
        rw [ssEdgeProb_mk_of_connected hG u v, ← ResistorNetwork.mpEffectiveResistanceSym2_mk,
          mpEffectiveResistanceSym2_mk_eq_effectiveResistance hG u v]
        field_simp [hq_ne, hRe, hn1_pos.ne']
    simp_rw [hterm_e, ← Finset.mul_sum, GraphEdge.sum_eq_sum_edgeFinsetClassical G f_edge]
    have hsum_f : ∑ e ∈ edgeFinsetClassical G, f_edge e ≤
        (maxDegreeNat G : ℝ) ^ 2 * (x ⬝ᵥ x) := by
      have hdouble := sum_adj_pairs_eq_two_mul_edgeFinset G f_edge
      have hpair_le : (∑ u : V, ∑ v : V, if G.Adj u v then f_edge s(u, v) else 0) ≤
          2 * (maxDegreeNat G : ℝ) ^ 2 * (x ⬝ᵥ x) := by
        have hΔ : 0 < (maxDegreeNat G : ℝ) := by
          exact_mod_cast (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
        have hcell : ∀ u v : V,
            (if G.Adj u v then f_edge s(u, v) else 0) ≤
              if G.Adj u v then (maxDegreeNat G : ℝ) * ((x u) ^ 2 + (x v) ^ 2) else 0 := by
          intro u v; split_ifs with hadj
          · have huv : u ≠ v := G.ne_of_adj hadj
            have hquad : x ⬝ᵥ ((edgeAdjMatrix s(u, v)) ^ 2 *ᵥ x) = (x u) ^ 2 + (x v) ^ 2 := by
              rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
              nth_rw 1 [← (isSymm_edgeAdjMatrix s(u, v)).eq]
              rw [Matrix.vecMul_transpose, edgeAdjMatrix_eq_symmPairMatrix huv,
                symmPairMatrix_mulVec]
              simp [huv, huv.symm]; ring
            have hRe_pos := effectiveResistance_pos hG hadj
            have hinv_Re : 1 / G.effectiveResistance 1 u v ≤ (maxDegreeNat G : ℝ) := by
              rw [div_le_iff₀ hRe_pos]
              have hm := mul_le_mul_of_nonneg_left
                (inv_maxDegree_le_effectiveResistance hG hadj) hΔ.le
              rwa [mul_one_div_cancel hΔ.ne'] at hm
            dsimp [f_edge]
            rw [← ResistorNetwork.mpEffectiveResistanceSym2_mk,
              mpEffectiveResistanceSym2_mk_eq_effectiveResistance hG u v, hquad]
            exact mul_le_mul_of_nonneg_right hinv_Re (add_nonneg (sq_nonneg _) (sq_nonneg _))
          · exact le_rfl
        refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hcell u v).trans ?_
        have hsplit : (∑ u : V, ∑ v : V,
            if G.Adj u v then (maxDegreeNat G : ℝ) * ((x u) ^ 2 + (x v) ^ 2) else 0) =
            (maxDegreeNat G : ℝ) * ((∑ u : V, ∑ v : V, if G.Adj u v then (x u) ^ 2 else 0) +
              (∑ u : V, ∑ v : V, if G.Adj u v then (x v) ^ 2 else 0)) := by
          have hite : ∀ u v : V,
              (if G.Adj u v then (maxDegreeNat G : ℝ) * ((x u) ^ 2 + (x v) ^ 2) else 0) =
                (maxDegreeNat G : ℝ) * (if G.Adj u v then (x u) ^ 2 else 0) +
                  (maxDegreeNat G : ℝ) * (if G.Adj u v then (x v) ^ 2 else 0) :=
            fun _ _ ↦ by split_ifs <;> ring
          simp_rw [hite, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        have hdeg1 : (∑ u : V, ∑ v : V, if G.Adj u v then (x u) ^ 2 else 0) ≤
            (maxDegreeNat G : ℝ) * (x ⬝ᵥ x) := by
          have hu_eq : ∀ u : V, (∑ v : V, if G.Adj u v then (x u) ^ 2 else 0) =
              (degreeNat G u : ℝ) * (x u) ^ 2 := fun u ↦ by
            have hite : ∀ v : V, (if G.Adj u v then (x u) ^ 2 else 0) =
                (if G.Adj u v then (1 : ℝ) else 0) * (x u) ^ 2 := fun _ ↦ by split_ifs <;> ring
            simp_rw [hite, ← Finset.sum_mul]
            congr 1
            rw [degreeNat_eq, G.degree_eq_sum_if_adj]
          simp_rw [hu_eq]
          calc ∑ u : V, (degreeNat G u : ℝ) * (x u) ^ 2
              ≤ ∑ u : V, (maxDegreeNat G : ℝ) * (x u) ^ 2 :=
                Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G u)) (sq_nonneg _)
            _ = (maxDegreeNat G : ℝ) * (x ⬝ᵥ x) := by
                rw [← Finset.mul_sum]; congr 1; simp [dotProduct, sq]
        have hdeg2 : (∑ u : V, ∑ v : V, if G.Adj u v then (x v) ^ 2 else 0) =
            (∑ v : V, ∑ u : V, if G.Adj v u then (x v) ^ 2 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [G.adj_comm]
        rw [hsplit, hdeg2]
        nlinarith [hdeg1]
      linarith
    calc (((Fintype.card V : ℝ) - 1) / (q : ℝ) ^ 2) * ∑ e ∈ edgeFinsetClassical G, f_edge e
        ≤ (((Fintype.card V : ℝ) - 1) / (q : ℝ) ^ 2) * ((maxDegreeNat G : ℝ) ^ 2 * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ = (((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 / (q : ℝ) ^ 2) * (x ⬝ᵥ x) := by
          ring
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  calc ∑ k : Fin q, x ⬝ᵥ ((∫ ω, (ssSampleTerm ω k) ^ 2 ∂μ) *ᵥ x)
      ≤ ∑ _k : Fin q,
          (((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 / (q : ℝ) ^ 2) * (x ⬝ᵥ x) :=
        Finset.sum_le_sum fun k _ ↦ hsingle k
    _ = v_proxy * (x ⬝ᵥ x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [v_proxy]; field_simp [hq_ne]

end SampleTerms

/-! ### 2. Universal Matrix Bernstein Operator Norm Bound and Weyl Corollary -/

section MatrixBernsteinBound

private lemma budget_pos_of_ge {V : Type*} [Fintype V] [Nontrivial V]
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    0 < q := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hlog : 0 < Real.log (Fintype.card V : ℝ) := Real.log_pos (by linarith)
  have hpos : 0 < c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 := by
    positivity
  exact Nat.cast_pos.mp (hpos.trans_le hq)

private lemma variance_proxy_le_of_budget_le {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 / (q : ℝ) ≤
      ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * Real.log (Fintype.card V : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (budget_pos_of_ge (V := V) hc hε0 hq)
  have hclog_pos : 0 < c * Real.log n := mul_pos hc hlog
  rw [div_le_div_iff₀ hq_pos hclog_pos]
  have hqε : c * n * Real.log n ≤ (q : ℝ) * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε0)).mp hq
  have hn1_le : c * (n - 1) * Real.log n ≤ (q : ℝ) * ε ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hn1_le (sq_nonneg (maxDegreeNat G : ℝ))
  linarith

/-- **Universal Matrix Bernstein operator norm tail bound (`≤` event, general sample budget)**:
for any connected simple graph `G` on `n = |V| ≥ 2` vertices, `4 ≤ c`, `0 < ε ≤ 1 / 2`, and
`c * n * log n / ε ^ 2 ≤ q`, the upper tail `{ω | 2 * ε * Δ / √c ≤ ‖A_H - A_G‖}` has probability
at most `2 * n ^ (-1 / 2)`. -/
theorem ssSparsifier_opNorm_perturbation_ge_probReal_le_of_budget_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    (ssSampleMeasure hG q).real
        {ω | 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤
          ‖perturbationMatrix G (ssSparsifier hG ω)‖} ≤
      2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : Nonempty V := hG.nonempty
  set n : ℝ := (Fintype.card V : ℝ)
  set Δ : ℝ := (maxDegreeNat G : ℝ)
  have hc_pos : 0 < c := by linarith
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn_pos : 0 < n := by linarith
  have hn1_pos : 0 < n - 1 := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (one_le_maxDegreeNat hG))
  have hq_pos : 0 < q := budget_pos_of_ge (V := V) hc_pos hε0 hq
  have hq_rpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hsqrt_c_ge : 2 ≤ Real.sqrt c := by
    have hs4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hs4]
    exact Real.sqrt_le_sqrt hc
  have hsqrt_c_pos : 0 < Real.sqrt c := by linarith
  set B : ℝ := 2 * (n - 1) * Δ / (q : ℝ)
  set v₀ : ℝ := (n - 1) * Δ ^ 2 / (q : ℝ)
  set σ_sq : ℝ := ε ^ 2 * Δ ^ 2 / (c * Real.log n)
  set t : ℝ := 2 * ε * Δ / Real.sqrt c
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hv0_nn : 0 ≤ v₀ := by dsimp [v₀]; positivity
  have hσ_pos : 0 < σ_sq := by dsimp [σ_sq]; positivity
  have ht_nn : 0 ≤ t := by dsimp [t]; positivity
  have hv_le_σ : v₀ ≤ σ_sq := variance_proxy_le_of_budget_le G hc_pos hε0 hq
  have hV_le : ∑ k ∈ (Finset.univ : Finset (Fin q)),
      ∫ ω, (ssSampleTerm ω k) ^ 2 ∂(ssSampleMeasure hG q) ≤ σ_sq • (1 : Matrix V V ℝ) := by
    refine (sum_integral_sq_ssSampleTerm_le hG hq_pos).trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hv_le_σ)
  have hmb := probReal_opNorm_sum_ge_le_two_mul_card_mul_exp
    (iIndepFun_ssSampleTerm hG q)
    (fun k ↦ (measurable_of_finite (fun ω ↦ ssSampleTerm ω k)).aemeasurable)
    hB_nn hσ_pos.le ht_nn
    (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ isSymm_ssSampleTerm ω k)
    (fun k _ ↦ integral_ssSampleTerm_eq_zero hG k)
    (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ opNorm_ssSampleTerm_le hG ω k)
    hV_le
  have hset : {ω | t ≤ ‖∑ k ∈ (Finset.univ : Finset (Fin q)), ssSampleTerm ω k‖} =
      {ω | t ≤ ‖perturbationMatrix G (ssSparsifier hG ω)‖} := by
    ext ω; simp only [Set.mem_ofPred_eq, sum_ssSampleTerm_eq_perturbationMatrix hG hq_pos ω]
  rw [hset] at hmb
  refine hmb.trans ?_
  have hBt_eq : B * t / 3 = v₀ * (4 * ε / (3 * Real.sqrt c)) := by
    dsimp [B, t, v₀]; field_simp [hq_rpos.ne', hsqrt_c_pos.ne']; ring
  have hfrac_le : 4 * ε / (3 * Real.sqrt c) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hBt_le : B * t / 3 ≤ σ_sq / 3 := by
    rw [hBt_eq]
    calc v₀ * (4 * ε / (3 * Real.sqrt c)) ≤ v₀ * (1 / 3) :=
          mul_le_mul_of_nonneg_left hfrac_le hv0_nn
      _ ≤ σ_sq * (1 / 3) := mul_le_mul_of_nonneg_right hv_le_σ (by norm_num)
      _ = σ_sq / 3 := by ring
  have hdenom_pos : 0 < σ_sq + B * t / 3 := by positivity
  have hdenom_le : σ_sq + B * t / 3 ≤ (4 / 3) * σ_sq := by linarith
  have hratio_eq : (t ^ 2 / 2) / ((4 / 3) * σ_sq) = (3 / 2 : ℝ) * Real.log n := by
    have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    dsimp [t, σ_sq]
    rw [div_pow, hsq_c]
    field_simp [hc_pos.ne', hε0.ne', hΔ_pos.ne', hlog_pos.ne']
    ring
  have hexp_arg : -(t ^ 2 / 2) / (σ_sq + B * t / 3) ≤ -((3 / 2 : ℝ) * Real.log n) := by
    have hge : (3 / 2 : ℝ) * Real.log n ≤ (t ^ 2 / 2) / (σ_sq + B * t / 3) := by
      rw [← hratio_eq]
      exact div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
    rw [neg_div]
    exact neg_le_neg hge
  have hexp_n : n * Real.exp (-((3 / 2 : ℝ) * Real.log n)) = n ^ (-(1 / 2 : ℝ)) := by
    nth_rw 1 [← Real.exp_log hn_pos]
    rw [← Real.exp_add, Real.rpow_def_of_pos hn_pos]
    congr 1; ring
  calc 2 * n * Real.exp (-(t ^ 2 / 2) / (σ_sq + B * t / 3))
      ≤ 2 * n * Real.exp (-((3 / 2 : ℝ) * Real.log n)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    _ = 2 * n ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hexp_n]

/-- **Universal Matrix Bernstein operator norm tail bound (general sample budget)**:
for any connected simple graph `G` on `n = |V| ≥ 2` vertices, `4 ≤ c`, `0 < ε ≤ 1 / 2`, and
`c * n * log n / ε ^ 2 ≤ q`, the strict upper tail `{ω | 2 * ε * Δ / √c < ‖A_H - A_G‖}` has
probability at most `2 * n ^ (-1 / 2)`. -/
theorem ssSparsifier_opNorm_perturbation_probReal_le_of_budget_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    (ssSampleMeasure hG q).real
        {ω | 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c <
          ‖perturbationMatrix G (ssSparsifier hG ω)‖} ≤
      2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine (measureReal_mono ?_).trans
    (ssSparsifier_opNorm_perturbation_ge_probReal_le_of_budget_le hG hc hε0 hε hq)
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-- **Universal Matrix Bernstein operator norm high-probability bound (general sample budget)**:
for any connected simple graph `G` on `n = |V| ≥ 2` vertices, `4 ≤ c`, `0 < ε ≤ 1 / 2`, and
`c * n * log n / ε ^ 2 ≤ q`, `‖A_H - A_G‖ ≤ 2 * ε * Δ / √c` holds with probability at least
`1 - 2 * n ^ (-1 / 2)`. -/
theorem ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | ‖perturbationMatrix G (ssSparsifier hG ω)‖ ≤
          2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c} := by
  set E : Set (Fin q → GraphEdge G) :=
    {ω | ‖perturbationMatrix G (ssSparsifier hG ω)‖ ≤
      2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c}
  have hcompl : Eᶜ = {ω | 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c <
      ‖perturbationMatrix G (ssSparsifier hG ω)‖} := by
    ext ω; simp [E, not_le]
  have hbad := ssSparsifier_opNorm_perturbation_probReal_le_of_budget_le hG hc hε0 hε hq
  rw [← hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ] at hbad
  linarith

/-- **Universal Matrix Bernstein operator norm tail bound (`≤` event)** at sample budget
`q = ssSampleBudget c (Fintype.card V) ε`. -/
theorem ssSparsifier_opNorm_perturbation_ge_probReal_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c ≤
          ‖perturbationMatrix G (ssSparsifier hG ω)‖} ≤
      2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) :=
  ssSparsifier_opNorm_perturbation_ge_probReal_le_of_budget_le hG hc hε0 hε
    (le_ssSampleBudget c (Fintype.card V) ε)

/-- **Universal Matrix Bernstein operator norm tail bound** at sample budget
`q = ssSampleBudget c (Fintype.card V) ε`. -/
theorem ssSparsifier_opNorm_perturbation_probReal_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c <
          ‖perturbationMatrix G (ssSparsifier hG ω)‖} ≤
      2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) :=
  ssSparsifier_opNorm_perturbation_probReal_le_of_budget_le hG hc hε0 hε
    (le_ssSampleBudget c (Fintype.card V) ε)

/-- **Universal Matrix Bernstein operator norm high-probability bound** at sample budget
`q = ssSampleBudget c (Fintype.card V) ε`: with probability at least `1 - 2 * n ^ (-1 / 2)`,
`‖A_H - A_G‖ ≤ 2 * ε * Δ / √c`. -/
theorem ssSparsifier_opNorm_perturbation_probReal_ge
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | ‖perturbationMatrix G (ssSparsifier hG ω)‖ ≤
          2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c} :=
  ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le hG hc hε0 hε
    (le_ssSampleBudget c (Fintype.card V) ε)

private lemma maxEigenvalue_adjMatrixReal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (isHermitian_adjMatrixReal G).maxEigenvalue = G.adjSpectralRadius := by
  rw [isHermitian_maxEigenvalue_eq_lambdaMax (isHermitian_adjMatrixReal G),
    ← resistorNetwork_one_networkAdjMatrix G,
    ← isHermitian_maxEigenvalue_eq_lambdaMax (isHermitian_networkAdjMatrix (G.resistorNetwork 1)),
    ← networkAdjSpectralRadius_eq_hermitian_maxEigenvalue (G.resistorNetwork 1),
    resistorNetwork_one_networkAdjSpectralRadius]

/-- **Deterministic Weyl inequality for the adjacency spectral radius**:
`|networkAdjSpectralRadius H - G.adjSpectralRadius| ≤ ‖perturbationMatrix G H‖`. -/
theorem abs_adjSpectralRadius_sub_le_opNorm_perturbation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ResistorNetwork V) :
    |networkAdjSpectralRadius H - G.adjSpectralRadius| ≤ ‖perturbationMatrix G H‖ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [networkAdjSpectralRadius_isEmpty H, SimpleGraph.adjSpectralRadius_isEmpty, sub_self,
      abs_zero]
    exact norm_nonneg _
  · rw [networkAdjSpectralRadius_eq_hermitian_maxEigenvalue H, ← maxEigenvalue_adjMatrixReal G,
      perturbationMatrix_def]
    exact (isHermitian_networkAdjMatrix H).abs_maxEigenvalue_sub_le_l2_opNorm
      (isHermitian_adjMatrixReal G)

/-- **High-probability eigenvalue distortion bound (general sample budget)**:
under `4 ≤ c`, `0 < ε ≤ 1 / 2`, and `c * n * log n / ε ^ 2 ≤ q`,
`|networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤ 2 * ε * Δ / √c`
holds with probability at least `1 - 2 * n ^ (-1 / 2)`. -/
theorem ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c} := by
  classical
  refine (ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le hG hc hε0 hε hq).trans
    (measureReal_mono ?_)
  intro ω hω
  exact (abs_adjSpectralRadius_sub_le_opNorm_perturbation G (ssSparsifier hG ω)).trans hω

/-- **Eigenvalue distortion tail bound (general sample budget)**:
under `4 ≤ c`, `0 < ε ≤ 1 / 2`, and `c * n * log n / ε ^ 2 ≤ q`,
`{ω | 2 * ε * Δ / √c < |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius|}`
has probability at most `2 * n ^ (-1 / 2)`. -/
theorem ssSparsifier_abs_adjSpectralRadius_sub_probReal_le_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    (ssSampleMeasure hG q).real
        {ω | 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c <
          |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius|} ≤
      2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  refine (measureReal_mono ?_).trans
    (ssSparsifier_opNorm_perturbation_probReal_le_of_budget_le hG hc hε0 hε hq)
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_lt_of_le hω (abs_adjSpectralRadius_sub_le_opNorm_perturbation G (ssSparsifier hG ω))

/-- **High-probability eigenvalue distortion bound** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε`. -/
theorem ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius| ≤
          2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c} :=
  ssSparsifier_abs_adjSpectralRadius_sub_probReal_ge_of_budget_le hG hc hε0 hε
    (le_ssSampleBudget c (Fintype.card V) ε)

/-- **Eigenvalue distortion tail bound** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε`. -/
theorem ssSparsifier_abs_adjSpectralRadius_sub_probReal_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c <
          |networkAdjSpectralRadius (ssSparsifier hG ω) - G.adjSpectralRadius|} ≤
      2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) :=
  ssSparsifier_abs_adjSpectralRadius_sub_probReal_le_of_budget_le hG hc hε0 hε
    (le_ssSampleBudget c (Fintype.card V) ε)

end MatrixBernsteinBound

/-! ### 3. Second-Order Resolvent Remainder Bound and Expected Perturbation Variance -/

section ResolventAndVariance

/-- **First-order Rayleigh lower bound for the adjacency spectral radius**:
for any connected simple graph `G` and any resistor network `H`,
`G.adjSpectralRadius + v₁(G)ᵀ (A_H - A_G) v₁(G) ≤ networkAdjSpectralRadius H`. -/
theorem rayleigh_adjSpectralRadius_ge_add_firstOrder
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (H : ResistorNetwork V) :
    G.adjSpectralRadius + perronVec G ⬝ᵥ (perturbationMatrix G H *ᵥ perronVec G) ≤
      networkAdjSpectralRadius H := by
  have hray := dotProduct_networkAdjMatrix_mulVec_le_networkAdjSpectralRadius H (perronVec G)
  rw [perronVec_dotProduct_self hG, mul_one] at hray
  have hsplit : networkAdjMatrix H = adjMatrixReal G + perturbationMatrix G H := by
    rw [perturbationMatrix_def, add_sub_cancel]
  rw [hsplit, Matrix.add_mulVec, dotProduct_add, adjMatrixReal_mulVec_perronVec hG,
    dotProduct_smul, smul_eq_mul, perronVec_dotProduct_self hG, mul_one] at hray
  exact hray

/-- **Two-sided second-order resolvent remainder bound for the adjacency spectral radius**:
for any connected simple graph `G` on at least two vertices and any resistor network `H` satisfying
`‖perturbationMatrix G H‖ < adjSpectralGap G / 2`,
`0 ≤ (λ₁(A_H) - λ₁(A_G)) - v₁ᵀ Φ v₁ ≤ ‖Φ v₁‖² / (δ_gap - 2 ‖Φ‖)`. -/
theorem resolvent_adjSpectralRadius_remainder_bounds
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (H : ResistorNetwork V)
    (hΦ : ‖perturbationMatrix G H‖ < adjSpectralGap G / 2) :
    0 ≤ (networkAdjSpectralRadius H - G.adjSpectralRadius) -
          perronVec G ⬝ᵥ (perturbationMatrix G H *ᵥ perronVec G) ∧
      (networkAdjSpectralRadius H - G.adjSpectralRadius) -
          perronVec G ⬝ᵥ (perturbationMatrix G H *ᵥ perronVec G) ≤
        ((perturbationMatrix G H *ᵥ perronVec G) ⬝ᵥ
          (perturbationMatrix G H *ᵥ perronVec G)) /
          (adjSpectralGap G - 2 * ‖perturbationMatrix G H‖) := by
  have : Nonempty V := hG.nonempty
  let hA := isHermitian_adjMatrixReal G
  let hB := isHermitian_networkAdjMatrix H
  have hmaxA : hA.maxEigenvalue = G.adjSpectralRadius := maxEigenvalue_adjMatrixReal G
  have hmaxB : hB.maxEigenvalue = networkAdjSpectralRadius H :=
    (networkAdjSpectralRadius_eq_hermitian_maxEigenvalue H).symm
  have hAv₁ : adjMatrixReal G *ᵥ perronVec G = hA.maxEigenvalue • perronVec G := by
    rw [hmaxA]; exact adjMatrixReal_mulVec_perronVec hG
  have hlam₂ : ∀ w : V → ℝ, perronVec G ⬝ᵥ w = 0 →
      w ⬝ᵥ (adjMatrixReal G *ᵥ w) ≤ secondAdjEigenvalue G * (w ⬝ᵥ w) :=
    fun _ hw ↦ dotProduct_adjMatrixReal_mulVec_le_secondAdjEigenvalue_of_orth hG hw
  have hgap_eq : hA.maxEigenvalue - secondAdjEigenvalue G = adjSpectralGap G := by
    rw [hmaxA, adjSpectralGap_def]
  have hΦ' : ‖networkAdjMatrix H - adjMatrixReal G‖ <
      (hA.maxEigenvalue - secondAdjEigenvalue G) / 2 := by
    rwa [← perturbationMatrix_def, hgap_eq]
  have hres := resolvent_maxEigenvalue_remainder_bounds hA hB (perronVec_dotProduct_self hG)
    hAv₁ hlam₂ hΦ'
  rwa [hgap_eq, hmaxB, hmaxA, ← perturbationMatrix_def] at hres

/-- **High-probability resolvent applicability (general sample budget)**:
whenever `4 * ε * Δ / √c < adjSpectralGap G`, `4 ≤ c`, `0 < ε ≤ 1 / 2`, and
`c * n * log n / ε ^ 2 ≤ q`, the small-perturbation condition
`‖perturbationMatrix G (ssSparsifier hG ω)‖ < adjSpectralGap G / 2` holds with probability at
least `1 - 2 * n ^ (-1 / 2)`. -/
theorem ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge_of_budget_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 4 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c < adjSpectralGap G) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG q).real
        {ω | ‖perturbationMatrix G (ssSparsifier hG ω)‖ < adjSpectralGap G / 2} := by
  have hhalf : 2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c < adjSpectralGap G / 2 := by
    have h4 : (4 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c) / 2 =
        2 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c := by ring
    linarith [div_lt_div_of_pos_right hgap (by norm_num : (0 : ℝ) < 2)]
  refine (ssSparsifier_opNorm_perturbation_probReal_ge_of_budget_le hG hc hε0 hε hq).trans
    (measureReal_mono fun ω hω ↦ ?_)
  exact lt_of_le_of_lt hω hhalf

/-- **High-probability resolvent applicability** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε`. -/
theorem ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {c ε : ℝ} (hc : 4 ≤ c) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hgap : 4 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c < adjSpectralGap G) :
    1 - 2 * (Fintype.card V : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)).real
        {ω | ‖perturbationMatrix G (ssSparsifier hG ω)‖ < adjSpectralGap G / 2} :=
  ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge_of_budget_le hG hc hε0 hε hgap
    (le_ssSampleBudget c (Fintype.card V) ε)

/-- **Expected perturbation variance bound in terms of sample count `q > 0`**:
$\mathbb{E}[\|\Phi v_1(G)\|^2] \le \frac{(|V| - 1) \Delta(G)^2}{q}$. -/
theorem integral_perturbationMatrix_mulVec_perronVec_sq_le_div_q
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {q : ℕ} (hq : 0 < q) :
    ∫ ω, ((perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ⬝ᵥ
        (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)) ∂(ssSampleMeasure hG q) ≤
      ((Fintype.card V : ℝ) - 1) * (maxDegreeNat G : ℝ) ^ 2 / (q : ℝ) := by
  classical
  set μ := ssSampleMeasure hG q
  set v₁ := perronVec G
  let ξ : Fin q → V → (Fin q → GraphEdge G) → ℝ :=
    fun k i ω ↦ (ssSampleTerm ω k *ᵥ v₁) i
  have hξ_mean : ∀ (k : Fin q) (i : V), ∫ ω, ξ k i ω ∂μ = 0 := fun k i ↦ by
    have hdot : ∀ ω : Fin q → GraphEdge G,
        ξ k i ω = (Pi.single i 1 : V → ℝ) ⬝ᵥ (ssSampleTerm ω k *ᵥ v₁) := fun ω ↦ by
      rw [single_dotProduct, one_mul]
    simp_rw [hdot]
    exact integral_dotProduct_ssSampleTerm_mulVec_eq_zero hG k (Pi.single i 1) v₁
  have hξ_ind : ∀ i : V, iIndepFun (fun k ↦ ξ k i) μ := fun i ↦ by
    dsimp only [μ]
    rw [ssSampleMeasure_def]
    exact (iIndepFun_pi (X := fun _ : Fin q ↦ (id : GraphEdge G → GraphEdge G))
      (fun _ ↦ aemeasurable_id)).comp
      (fun _ e ↦ (((1 / ((q : ℝ) * ssEdgeProb G e.val)) • edgeAdjMatrix e.val -
        (1 / (q : ℝ)) • adjMatrixReal G) *ᵥ v₁) i)
      (fun _ ↦ measurable_of_finite _)
  have hexpand : ∀ ω : Fin q → GraphEdge G,
      (perturbationMatrix G (ssSparsifier hG ω) *ᵥ v₁) ⬝ᵥ
          (perturbationMatrix G (ssSparsifier hG ω) *ᵥ v₁) =
        ∑ i : V, ∑ k : Fin q, ∑ l : Fin q, ξ k i ω * ξ l i ω := fun ω ↦ by
    rw [← sum_ssSampleTerm_eq_perturbationMatrix hG hq ω, Matrix.sum_mulVec]
    simp only [dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hi_sum : ∀ i : V,
      ∫ ω, (∑ k : Fin q, ∑ l : Fin q, ξ k i ω * ξ l i ω) ∂μ =
        ∑ k : Fin q, ∫ ω, (ξ k i ω) ^ 2 ∂μ := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.sum_eq_single k]
    · simp only [sq]
    · intro l _ hlk
      have hind : IndepFun (ξ k i) (ξ l i) μ := (hξ_ind i).indepFun hlk.symm
      rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable,
        hξ_mean k i, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hi_sum]
  rw [Finset.sum_comm]
  have hk_quad : ∀ k : Fin q,
      (∑ i : V, ∫ ω, (ξ k i ω) ^ 2 ∂μ) =
        v₁ ⬝ᵥ ((∫ ω, (ssSampleTerm ω k) ^ 2 ∂μ) *ᵥ v₁) := fun k ↦ by
    rw [← integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    let Lv : Matrix V V ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ v₁ ⬝ᵥ (M *ᵥ v₁)
        map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hLv : v₁ ⬝ᵥ ((∫ ω, (ssSampleTerm ω k) ^ 2 ∂μ) *ᵥ v₁) =
        ∫ ω, (v₁ ⬝ᵥ ((ssSampleTerm ω k) ^ 2 *ᵥ v₁)) ∂μ :=
      (Lv.integral_comp_comm Integrable.of_finite).symm
    rw [hLv]
    congr 1; ext ω
    dsimp only [ξ]
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, (isSymm_ssSampleTerm ω k).eq]
    simp [dotProduct, sq]
  simp_rw [hk_quad, ← dotProduct_sum, ← Matrix.sum_mulVec]
  have hloew := Matrix.le_iff.mp (sum_integral_sq_ssSampleTerm_le hG hq)
  have hnn := hloew.dotProduct_mulVec_nonneg v₁
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, perronVec_dotProduct_self hG, mul_one, sub_nonneg] at hnn
  exact hnn

/-- **Expected perturbation variance bound (general sample budget)**:
when `0 < c`, `0 < ε`, and `c * n * log n / ε ^ 2 ≤ q`,
$\mathbb{E}[\|\Phi v_1(G)\|^2] \le \frac{\varepsilon^2 \Delta(G)^2}{c \log |V|}$. -/
theorem integral_perturbationMatrix_mulVec_perronVec_sq_le_of_budget_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    ∫ ω, ((perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ⬝ᵥ
        (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G)) ∂(ssSampleMeasure hG q) ≤
      ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * Real.log (Fintype.card V : ℝ)) :=
  (integral_perturbationMatrix_mulVec_perronVec_sq_le_div_q hG
    (budget_pos_of_ge (V := V) hc hε0 hq)).trans
    (variance_proxy_le_of_budget_le G hc hε0 hq)

/-- **Expected perturbation variance bound** at canonical sample budget
`q = ssSampleBudget c (Fintype.card V) ε`:
$\mathbb{E}[\|\Phi v_1(G)\|^2] \le \frac{\varepsilon^2 \Delta(G)^2}{c \log |V|}$. -/
theorem integral_perturbationMatrix_mulVec_perronVec_sq_le
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) :
    ∫ ω, ((perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ⬝ᵥ
        (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G))
        ∂(ssSampleMeasure hG (ssSampleBudget c (Fintype.card V) ε)) ≤
      ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * Real.log (Fintype.card V : ℝ)) :=
  integral_perturbationMatrix_mulVec_perronVec_sq_le_of_budget_le hG hc hε0
    (le_ssSampleBudget c (Fintype.card V) ε)

end ResolventAndVariance

/-! ### 4. Intended-Domain Non-Vacuity Benchmark (`K_5`) -/

section Benchmark

/-- Non-vacuity benchmark on the complete graph `K_5 = (⊤ : SimpleGraph (Fin 5))` with `c = 16`
and `ε = 1 / 4`: the failure complement `1 - 2 * 5 ^ (-1 / 2)` is strictly positive, the spectral
gap condition `4 * ε * Δ / √c < adjSpectralGap K_5` holds, and the high-probability operator-norm,
Weyl distortion, resolvent-applicability, and variance bounds all instantiate simultaneously. -/
theorem completeGraph_fin_five_bernstein_resolvent_benchmark :
    let G : SimpleGraph (Fin 5) := ⊤
    let hG : G.Connected := SimpleGraph.connected_top
    let c : ℝ := 16
    let ε : ℝ := 1 / 4
    0 < 1 - 2 * (Fintype.card (Fin 5) : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      4 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c < adjSpectralGap G ∧
      1 - 2 * (Fintype.card (Fin 5) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (ssSampleMeasure hG (ssSampleBudget c (Fintype.card (Fin 5)) ε)).real
          {ω | ‖perturbationMatrix G (ssSparsifier hG ω)‖ < adjSpectralGap G / 2} ∧
      ∫ ω, ((perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G) ⬝ᵥ
          (perturbationMatrix G (ssSparsifier hG ω) *ᵥ perronVec G))
          ∂(ssSampleMeasure hG (ssSampleBudget c (Fintype.card (Fin 5)) ε)) ≤
        ε ^ 2 * (maxDegreeNat G : ℝ) ^ 2 / (c * Real.log (Fintype.card (Fin 5) : ℝ)) := by
  intro G hG c ε
  have hprob_pos : 0 < 1 - 2 * (Fintype.card (Fin 5) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    have hrpow : (5 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 5)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    rw [hrpow]
    have hs5 : (2 : ℝ) < Real.sqrt 5 := by
      have hs4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [hs4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt1 : 2 * (Real.sqrt 5)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      exact hs5
    linarith
  have hmaxD : maxDegreeNat G = 4 := by
    rw [maxDegreeNat_eq]
    apply le_antisymm
    · exact G.maxDegree_le_of_forall_degree_le 4 fun v ↦ by simp [G]
    · exact (by simp [G] : 4 ≤ G.degree 0).trans (G.degree_le_maxDegree 0)
  have hrad : G.adjSpectralRadius = 4 := by
    rw [SimpleGraph.adjSpectralRadius_top]; norm_num
  have hgap_ge : 4 ≤ adjSpectralGap G := by
    rw [adjSpectralGap_def, hrad, secondAdjEigenvalue_def]
    split_ifs with hcard2
    · have hsupp : G.support.Nonempty := ⟨0, 1, by decide⟩
      have hcm : (G.induce G.support).IsCompleteMultipartite := by
        rw [SimpleGraph.isCompleteMultipartite_iff_forall]
        intro u v w huv hvw
        have heq1 : u = v := Subtype.ext (not_ne_iff.mp huv)
        have heq2 : v = w := Subtype.ext (not_ne_iff.mp hvw)
        subst heq1; subst heq2; exact huv
      have hcard1 : (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card = 1 :=
        (G.card_pos_adjEigenvalues_eq_one_iff).mpr ⟨hsupp, hcm⟩
      have hle0 : G.adjEigenvalues ⟨1, by omega⟩ ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hm0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 5))) ∈
            Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, hrad]; norm_num
        have hm1 : (⟨1, by omega⟩ : Fin (Fintype.card (Fin 5))) ∈
            Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have h2le : 2 ≤ (Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i).card := by
          have hsub : ({⟨0, Fintype.card_pos⟩, ⟨1, by omega⟩} :
              Finset (Fin (Fintype.card (Fin 5)))) ⊆
                Finset.univ.filter fun i ↦ 0 < G.adjEigenvalues i := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpair : ({⟨0, Fintype.card_pos⟩, ⟨1, by omega⟩} :
              Finset (Fin (Fintype.card (Fin 5)))).card = 2 :=
            Finset.card_pair (by simp [Fin.ext_iff])
          exact hpair ▸ Finset.card_le_card hsub
        omega
      linarith
    · linarith
  have hcond : 4 * ε * (maxDegreeNat G : ℝ) / Real.sqrt c < adjSpectralGap G := by
    have hsc : Real.sqrt c = 4 := by
      dsimp [c]
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hmaxD, hsc]
    dsimp [ε]
    linarith
  exact ⟨hprob_pos, hcond,
    ssSparsifier_opNorm_lt_half_adjSpectralGap_probReal_ge hG
      (by dsimp [c]; norm_num) (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) hcond,
    integral_perturbationMatrix_mulVec_perronVec_sq_le hG
      (by dsimp [c]; norm_num) (by dsimp [ε]; norm_num)⟩

end Benchmark

end Papers.arxiv_2606_07459
