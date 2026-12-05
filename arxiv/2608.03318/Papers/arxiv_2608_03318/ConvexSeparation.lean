module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import PaperLib.Optimization.Conic.CuttingPlane
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2608_03318.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Convex Joint-Range Separation and Spectrahedral Shadows

Formalization of Section 4.3 of Liding Xu and Sebastian Pokutta,
*Joint-Range Inequalities for Nonconvex QCQPs* (`arXiv:2608.03318`).

## Main declarations

- `supportFn_jointRange_eq_top`, `supportFn_jointRange_eq_of_domain`, `supportFn_jointRange_eq`,
  `supportFn_jointRange_attained`: closed-form Moore--Penrose formula and attainment set for the
  support function $\sigma(\mu)$ of $S_{\mathrm{JR}}$ (Lemma `lem:sigma-formula`,
  `eq:sigma_formula`).
- `sdp_lmi_iff`, `sdp_domain_iff_exists_lmi`, `mem_dom_supportFn_iff`,
  `sdp_separation_equivalence`: semidefinite reformulation of the support-function domain and
  separation optimization problem via Albert's generalized Schur complement criterion
  (Theorem `thm:sdp-separation`, `eq:sdp-domain`, `eq:separation-problem`, `eq:sdp-separation`).
- `affineJR_outerSelf`, `lifted_convex_jointRange_valid`, `affineJR_agg_eq`,
  `aggQuad_mem_sparseSymmSubmodule`, `aggQuad_support_subset`,
  `closure_jointRange_eq_closure_sdpShadow`, `affineJR_mem_convexHull_jointRange_of_sdpShadow`,
  `sdpShadow_eq_jointRange_of_convex`, `shor_sdp_implies_lifted_jointRange_ineq`: lifted convex
  joint-range inequalities, Shor spectrahedral shadow closure, unclosed finite-moment convex-hull
  equivalence, and Shor SDP implication with sparsity/support preservation
  (`eq:lifted-joint-range-inequality`, Corollary `cor:sdp-lifted-joint-range`,
  `eq:sdp-lifted-joint-range`, Remark "A sparse outer approximation of Shor's SDP relaxation").

## Source correspondence

- `main.tex`, Section 4.3
  (`lem:sigma-formula`, `eq:sigma_formula`, `thm:sdp-separation`, `eq:sdp-domain`,
  `eq:separation-problem`, `eq:sdp-separation`, `eq:lifted-joint-range-inequality`,
  `cor:sdp-lifted-joint-range`, `eq:sdp-lifted-joint-range`, and the unlabeled Remark
  "A sparse outer approximation of Shor's SDP relaxation").

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open scoped InnerProductSpace RealInnerProductSpace ENNReal Matrix

noncomputable section

public section

/-! ### Section 4.3: Convex Joint-Range Separation and Spectrahedral Shadow -/

private lemma inner_eq_quadEval_of_isSparseLifted {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ X : Matrix.SymmFrobenius (Fin n)} (hΘ : Θ ∈ sparseSymmSubmodule E)
    (θ : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hX : IsSparseLifted E X x) :
    inner ℝ Θ X + inner ℝ θ x = quadEval Θ θ x := by
  rw [inner_eq_quadHomogEval_of_isSparseLifted hΘ hX, quadEval_def, quadHomogEval_def]

/-- Evaluation of $\mathcal{A}_{\mathrm{JR}}$ on the rank-one outer product $(xx^\top, x)$
recovers $F(x)$. -/
theorem affineJR_outerSelf {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    affineJR Θ₁ Θ₂ θ₁ θ₂ (Matrix.SymmFrobenius.outerSelf x, x) =
      quadMap Θ₁ Θ₂ θ₁ θ₂ x := by
  ext <;> simp [affineJR_apply, quadMap_apply, quadEval_def, PiLp.inner_apply, dotProduct, mul_comm]

private lemma linear_dot_quadMap_eq {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 =
      quadHomogEval (aggQuad Θ₁ Θ₂ μ) x + inner ℝ (aggLin θ₁ θ₂ μ) x := by
  have hQ : (aggQuad Θ₁ Θ₂ μ).toMatrix = μ.1 • Θ₁.toMatrix + μ.2 • Θ₂.toMatrix := by
    rw [aggQuad_def]; rfl
  simp only [quadMap_apply, quadEval_def, quadHomogEval_def, aggLin_def, hQ, Matrix.add_mulVec,
    Matrix.smul_mulVec, WithLp.toLp_add, WithLp.toLp_smul, inner_add_right, inner_smul_right,
    inner_add_left, real_inner_smul_left]
  ring

private lemma linear_dot_quadMap {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 =
      -dotProduct x.ofLp ((-aggQuad Θ₁ Θ₂ μ).toMatrix *ᵥ x.ofLp) +
        dotProduct (aggLin θ₁ θ₂ μ).ofLp x.ofLp := by
  rw [linear_dot_quadMap_eq, quadHomogEval_def, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, map_neg, Matrix.neg_apply,
    Matrix.mulVec, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma range_toEuclideanLin_aggQuad_iff {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ) :
    aggLin θ₁ θ₂ μ ∈ LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix) ↔
      ∃ w : Fin n → ℝ, (-aggQuad Θ₁ Θ₂ μ).toMatrix *ᵥ w = (aggLin θ₁ θ₂ μ).ofLp := by
  simp only [LinearMap.mem_range, map_neg, Matrix.neg_mulVec]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨-u.ofLp, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨WithLp.toLp 2 (-w), ?_⟩⟩
  · have h : (aggQuad Θ₁ Θ₂ μ).toMatrix *ᵥ u.ofLp = (aggLin θ₁ θ₂ μ).ofLp :=
      congrArg WithLp.ofLp hu
    simpa [Matrix.mulVec_neg] using h
  · apply WithLp.ofLp_injective
    change (aggQuad Θ₁ Θ₂ μ).toMatrix *ᵥ (-w) = (aggLin θ₁ θ₂ μ).ofLp
    simpa [Matrix.mulVec_neg] using hw

private lemma quad_complete_square_of_pinv_eq {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) {ϱ : Fin n → ℝ}
    (hϱ : P *ᵥ (P.pinv *ᵥ ϱ) = ϱ) (v : Fin n → ℝ) :
    let vStar : Fin n → ℝ := (1 / 2 : ℝ) • (P.pinv *ᵥ ϱ);
    -dotProduct v (P *ᵥ v) + dotProduct ϱ v =
      (1 / 4 : ℝ) * dotProduct ϱ (P.pinv *ᵥ ϱ) -
        dotProduct (v - vStar) (P *ᵥ (v - vStar)) := by
  intro vStar
  have hPvStar : P *ᵥ vStar = (1 / 2 : ℝ) • ϱ := by dsimp [vStar]; rw [Matrix.mulVec_smul, hϱ]
  have hsymm : dotProduct v (P *ᵥ vStar) = dotProduct vStar (P *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
  have hquad_star : dotProduct vStar (P *ᵥ vStar) = (1 / 4 : ℝ) * dotProduct ϱ (P.pinv *ᵥ ϱ) := by
    rw [hPvStar]; dsimp [vStar]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm]; ring
  have hlinear : dotProduct ϱ v = 2 * dotProduct vStar (P *ᵥ v) := by
    have h1 : dotProduct (P *ᵥ vStar) v = (1 / 2 : ℝ) * dotProduct ϱ v := by
      rw [hPvStar, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm, hsymm] at h1; linarith
  have hexp : dotProduct (v - vStar) (P *ᵥ (v - vStar)) =
      dotProduct v (P *ᵥ v) - 2 * dotProduct vStar (P *ᵥ v) + dotProduct vStar (P *ᵥ vStar) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm]; ring
  linarith

private lemma exists_gt_of_not_posSemidef {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    (hnot : ¬ (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef) (M : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      M < μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 := by
  let P := (-aggQuad Θ₁ Θ₂ μ).toMatrix
  let ϱ := (aggLin θ₁ θ₂ μ).ofLp
  obtain ⟨lam, v, hlam, _, _, hquad⟩ :=
    Matrix.exists_unit_eigenvector_neg_eigenvalue_of_not_posSemidef
      (-aggQuad Θ₁ Θ₂ μ).isSymm_toMatrix hnot
  have hpos : 0 < -lam := neg_pos.mpr hlam
  set t : ℝ := max 1 ((|M| + |dotProduct ϱ v| + 1) / (-lam))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht2 : (|M| + |dotProduct ϱ v| + 1) / (-lam) ≤ t := le_max_right _ _
  have ht3 : |M| + |dotProduct ϱ v| + 1 ≤ (-lam) * t := by rw [div_le_iff₀ hpos] at ht2; linarith
  refine ⟨WithLp.toLp 2 (t • v), ?_⟩
  rw [linear_dot_quadMap]
  change -dotProduct (t • v) (P *ᵥ (t • v)) + dotProduct ϱ (t • v) > M
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hquad]
  have hsq : t ≤ t * t := by nlinarith
  have h1 : (-lam) * t ≤ (-lam) * (t * t) := mul_le_mul_of_nonneg_left hsq hpos.le
  have h2 : (-lam) * t + dotProduct ϱ v ≤ ((-lam) * t + dotProduct ϱ v) * t := by
    have hpos2 : 0 ≤ (-lam) * t + dotProduct ϱ v := by
      linarith [neg_abs_le (dotProduct ϱ v), abs_nonneg M]
    nlinarith
  have h3 : -(t * (t * lam)) + t * dotProduct ϱ v = (-lam) * (t * t) + (dotProduct ϱ v) * t := by
    ring
  have h4 : ((-lam) * t + dotProduct ϱ v) * t = (-lam) * (t * t) + (dotProduct ϱ v) * t := by
    ring
  linarith [le_abs_self M, neg_abs_le (dotProduct ϱ v)]

/-- Unbounded regime of the support function $\sigma(\mu) = +\infty$ when $Q(\mu) \not\preceq 0$
or $\varrho(\mu) \notin \mathrm{range}(Q(\mu))$ (Lemma `lem:sigma-formula`, `eq:sigma_formula`). -/
theorem supportFn_jointRange_eq_top {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    (h : ¬ (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef ∨
      aggLin θ₁ θ₂ μ ∉ LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix)) :
    supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  suffices hfin : ∃ x : EuclideanSpace ℝ (Fin n),
      M < μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 by
    obtain ⟨x, hx⟩ := hfin
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hx) ?_
    rw [supportFn_def]
    exact le_iSup₂ (f := fun y (_ : y ∈ jointRange Θ₁ Θ₂ θ₁ θ₂) ↦
      ((μ.1 * y.1 + μ.2 * y.2 : ℝ) : EReal))
      (quadMap Θ₁ Θ₂ θ₁ θ₂ x) (mem_jointRange_iff.mpr ⟨x, rfl⟩)
  let P := (-aggQuad Θ₁ Θ₂ μ).toMatrix
  let ϱ := (aggLin θ₁ θ₂ μ).ofLp
  rcases h with hnot | hnr
  · exact exists_gt_of_not_posSemidef Θ₁ Θ₂ θ₁ θ₂ μ hnot M
  · by_cases hnot : ¬ P.PosSemidef
    · exact exists_gt_of_not_posSemidef Θ₁ Θ₂ θ₁ θ₂ μ hnot M
    · push Not at hnot
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        LinearMap.range (Matrix.toEuclideanLin P)
      have : CompleteSpace U := (Submodule.isComplete_of_finiteDimensional U).completeSpace_coe
      let uProj : EuclideanSpace ℝ (Fin n) := U.starProjection (aggLin θ₁ θ₂ μ)
      let z : EuclideanSpace ℝ (Fin n) := aggLin θ₁ θ₂ μ - uProj
      have hz_orth : z ∈ Uᗮ := U.sub_starProjection_mem_orthogonal (aggLin θ₁ θ₂ μ)
      have hz_ne : z ≠ 0 := by
        intro hz0
        have heq : aggLin θ₁ θ₂ μ = uProj := sub_eq_zero.mp hz0
        have hmemU : aggLin θ₁ θ₂ μ ∈ U := heq ▸ U.starProjection_apply_mem (aggLin θ₁ θ₂ μ)
        obtain ⟨u, hu⟩ := hmemU
        apply hnr
        rw [range_toEuclideanLin_aggQuad_iff]
        exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩
      have hPz : P *ᵥ z.ofLp = 0 := by
        have horth_self := U.inner_right_of_mem_orthogonal
          (LinearMap.mem_range_self _ (Matrix.toEuclideanLin P z)) hz_orth
        have hsymm_lin : inner ℝ (Matrix.toEuclideanLin P (Matrix.toEuclideanLin P z)) z =
            inner ℝ (Matrix.toEuclideanLin P z) (Matrix.toEuclideanLin P z) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          change dotProduct z.ofLp (P *ᵥ (P *ᵥ z.ofLp)) = dotProduct (P *ᵥ z.ofLp) (P *ᵥ z.ofLp)
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            (-aggQuad Θ₁ Θ₂ μ).isSymm_toMatrix.eq]
        rw [hsymm_lin, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at horth_self
        exact congrArg WithLp.ofLp horth_self
      have hdot_pos : 0 < dotProduct ϱ z.ofLp := by
        have hinner : dotProduct ϱ z.ofLp = inner ℝ (aggLin θ₁ θ₂ μ) z := by
          simp only [ϱ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
        have hdecomp : aggLin θ₁ θ₂ μ = uProj + z := (add_sub_cancel uProj _).symm
        have huProj_mem : uProj ∈ U := U.starProjection_apply_mem (aggLin θ₁ θ₂ μ)
        rw [hinner, hdecomp, inner_add_left,
          U.inner_right_of_mem_orthogonal huProj_mem hz_orth,
          zero_add, real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz_ne)
      set t : ℝ := (|M| + 1) / dotProduct ϱ z.ofLp
      refine ⟨t • z, ?_⟩
      rw [linear_dot_quadMap]
      dsimp [P, ϱ] at hPz hdot_pos t ⊢
      change -dotProduct (t • z.ofLp) (P *ᵥ (t • z.ofLp)) + dotProduct ϱ (t • z.ofLp) > M
      dsimp [P, ϱ, t]
      rw [Matrix.mulVec_smul, hPz, smul_zero, dotProduct_zero, neg_zero, zero_add,
        dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hdot_pos.ne']
      linarith [le_abs_self M]

/-- Finite Moore--Penrose closed form for $\sigma(\mu)$ when $Q(\mu) \preceq 0$ and
$\varrho(\mu) \in \mathrm{range}(Q(\mu))$ (Lemma `lem:sigma-formula`, `eq:sigma_formula`). -/
theorem supportFn_jointRange_eq_of_domain {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    (hpsd : (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef)
    (hrange : aggLin θ₁ θ₂ μ ∈
      LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix)) :
    supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ =
      (((1 / 4 : ℝ) * dotProduct (aggLin θ₁ θ₂ μ).ofLp
        ((-aggQuad Θ₁ Θ₂ μ).toMatrix.pinv *ᵥ (aggLin θ₁ θ₂ μ).ofLp) : ℝ) : EReal) := by
  let P := (-aggQuad Θ₁ Θ₂ μ).toMatrix
  let ϱ := (aggLin θ₁ θ₂ μ).ofLp
  obtain ⟨w, hw⟩ := (range_toEuclideanLin_aggQuad_iff Θ₁ Θ₂ θ₁ θ₂ μ).mp hrange
  have hϱ : P *ᵥ (P.pinv *ᵥ ϱ) = ϱ := by
    calc P *ᵥ (P.pinv *ᵥ ϱ) = (P * P.pinv) *ᵥ (P *ᵥ w) := by rw [Matrix.mulVec_mulVec, hw]
      _ = (P * P.pinv * P) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = P *ᵥ w := by rw [P.mul_pinv_mul_self]
      _ = ϱ := hw
  let vStar : Fin n → ℝ := (1 / 2 : ℝ) • (P.pinv *ᵥ ϱ)
  let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 vStar
  apply le_antisymm
  · rw [supportFn_def]
    refine iSup₂_le fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := mem_jointRange_iff.mp hy
    rw [EReal.coe_le_coe_iff, linear_dot_quadMap]
    have hcs := quad_complete_square_of_pinv_eq (-aggQuad Θ₁ Θ₂ μ).isSymm_toMatrix hϱ x.ofLp
    have hnn : 0 ≤ dotProduct (x.ofLp - vStar) (P *ᵥ (x.ofLp - vStar)) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (x.ofLp - vStar)
    dsimp [P, ϱ, vStar] at hcs hnn ⊢
    change -dotProduct x.ofLp (P *ᵥ x.ofLp) + dotProduct ϱ x.ofLp ≤
      (1 / 4 : ℝ) * dotProduct ϱ (P.pinv *ᵥ ϱ)
    dsimp [P, ϱ]
    linarith
  · have hat : μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).1 + μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).2 =
        (1 / 4 : ℝ) * dotProduct ϱ (P.pinv *ᵥ ϱ) := by
      rw [linear_dot_quadMap]
      have hcs := quad_complete_square_of_pinv_eq (-aggQuad Θ₁ Θ₂ μ).isSymm_toMatrix hϱ vStar
      have h0 : dotProduct (vStar - vStar) (P *ᵥ (vStar - vStar)) = 0 := by simp
      dsimp [P, ϱ, vStar] at hcs h0 ⊢
      change -dotProduct vStar (P *ᵥ vStar) + dotProduct ϱ vStar = _
      dsimp [P, ϱ]
      linarith
    rw [← hat, supportFn_def]
    exact le_iSup₂ (f := fun y (_ : y ∈ jointRange Θ₁ Θ₂ θ₁ θ₂) ↦
      ((μ.1 * y.1 + μ.2 * y.2 : ℝ) : EReal))
      (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar) (mem_jointRange_iff.mpr ⟨xStar, rfl⟩)

/-- Complete piecewise formula for the support function $\sigma(\mu)$ of $S_{\mathrm{JR}}$
(Lemma `lem:sigma-formula`, `eq:sigma_formula`). -/
theorem supportFn_jointRange_eq {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ) :
    (¬ (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef ∨
        aggLin θ₁ θ₂ μ ∉
          LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix) →
      supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ = ⊤) ∧
    ((-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef ∧
        aggLin θ₁ θ₂ μ ∈
          LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix) →
      supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ =
        (((1 / 4 : ℝ) * dotProduct (aggLin θ₁ θ₂ μ).ofLp
          ((-aggQuad Θ₁ Θ₂ μ).toMatrix.pinv *ᵥ (aggLin θ₁ θ₂ μ).ofLp) : ℝ) : EReal)) :=
  ⟨supportFn_jointRange_eq_top Θ₁ Θ₂ θ₁ θ₂ μ,
   fun ⟨hpsd, hrange⟩ ↦ supportFn_jointRange_eq_of_domain Θ₁ Θ₂ θ₁ θ₂ μ hpsd hrange⟩

/-- Attainment of the support function supremum at
$x^\star(\mu) = \frac{1}{2}(-Q(\mu))^\dagger \varrho(\mu) + z$ for every
$z \in \ker Q(\mu)$ (Lemma `lem:sigma-formula`). -/
theorem supportFn_jointRange_attained {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    (hpsd : (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef)
    (hrange : aggLin θ₁ θ₂ μ ∈
      LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix))
    {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ LinearMap.ker (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix)) :
    let xStar : EuclideanSpace ℝ (Fin n) :=
      (1 / 2 : ℝ) • WithLp.toLp 2
        ((-aggQuad Θ₁ Θ₂ μ).toMatrix.pinv *ᵥ (aggLin θ₁ θ₂ μ).ofLp) + z
    μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).1 + μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).2 =
      (1 / 4 : ℝ) * dotProduct (aggLin θ₁ θ₂ μ).ofLp
        ((-aggQuad Θ₁ Θ₂ μ).toMatrix.pinv *ᵥ (aggLin θ₁ θ₂ μ).ofLp) ∧
    ((μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).1 +
        μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).2 : ℝ) : EReal) =
      supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ := by
  intro xStar
  let P := (-aggQuad Θ₁ Θ₂ μ).toMatrix
  let ϱ := (aggLin θ₁ θ₂ μ).ofLp
  obtain ⟨w, hw⟩ := (range_toEuclideanLin_aggQuad_iff Θ₁ Θ₂ θ₁ θ₂ μ).mp hrange
  have hϱ : P *ᵥ (P.pinv *ᵥ ϱ) = ϱ := by
    calc P *ᵥ (P.pinv *ᵥ ϱ) = (P * P.pinv) *ᵥ (P *ᵥ w) := by rw [Matrix.mulVec_mulVec, hw]
      _ = (P * P.pinv * P) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = P *ᵥ w := by rw [P.mul_pinv_mul_self]
      _ = ϱ := hw
  have hPz : P *ᵥ z.ofLp = 0 := by
    rw [LinearMap.mem_ker] at hz
    have h0 : (aggQuad Θ₁ Θ₂ μ).toMatrix *ᵥ z.ofLp = 0 := congrArg WithLp.ofLp hz
    simpa [P, Matrix.neg_mulVec] using h0
  have hdiff : xStar.ofLp - (1 / 2 : ℝ) • (P.pinv *ᵥ ϱ) = z.ofLp := by
    dsimp [xStar, P, ϱ]; ext i; simp
  have hat : μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).1 + μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ xStar).2 =
      (1 / 4 : ℝ) * dotProduct ϱ (P.pinv *ᵥ ϱ) := by
    rw [linear_dot_quadMap]
    have hcs := quad_complete_square_of_pinv_eq (-aggQuad Θ₁ Θ₂ μ).isSymm_toMatrix hϱ xStar.ofLp
    dsimp only at hcs
    change -dotProduct xStar.ofLp (P *ᵥ xStar.ofLp) + dotProduct ϱ xStar.ofLp = _
    rw [hdiff, hPz, dotProduct_zero, sub_zero] at hcs
    exact hcs
  refine ⟨hat, ?_⟩
  rw [hat, supportFn_jointRange_eq_of_domain Θ₁ Θ₂ θ₁ θ₂ μ hpsd hrange]

/-- Generalized Schur complement characterization of the linear matrix inequality
$\begin{pmatrix} -Q(\mu) & \frac{1}{2}\varrho(\mu) \\
\frac{1}{2}\varrho(\mu)^\top & \zeta \end{pmatrix} \succeq 0$
(Theorem `thm:sdp-separation`, `eq:sdp-domain`). -/
theorem sdp_lmi_iff {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ) (ζ : ℝ) :
    (Matrix.fromBlocks (-(aggQuad Θ₁ Θ₂ μ).toMatrix)
      (Matrix.replicateCol (Fin 1) ((1 / 2 : ℝ) • (aggLin θ₁ θ₂ μ).ofLp))
      (Matrix.replicateCol (Fin 1) ((1 / 2 : ℝ) • (aggLin θ₁ θ₂ μ).ofLp))ᵀ
      (Matrix.of fun _ _ : Fin 1 ↦ ζ)).PosSemidef ↔
    (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef ∧
      aggLin θ₁ θ₂ μ ∈
        LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix) ∧
      (1 / 4 : ℝ) * dotProduct (aggLin θ₁ θ₂ μ).ofLp
        ((-aggQuad Θ₁ Θ₂ μ).toMatrix.pinv *ᵥ (aggLin θ₁ θ₂ μ).ofLp) ≤ ζ := by
  let P := (-aggQuad Θ₁ Θ₂ μ).toMatrix
  let ϱ := (aggLin θ₁ θ₂ μ).ofLp
  let Y : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) ((1 / 2 : ℝ) • ϱ)
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ : Fin 1 ↦ ζ
  have hPeq : -(aggQuad Θ₁ Θ₂ μ).toMatrix = P := by simp [P]
  rw [hPeq, Matrix.posSemidef_fromBlocks_transpose_iff_pinv₁₁ P Y S]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [range_toEuclideanLin_aggQuad_iff]
    constructor
    · intro hrange
      dsimp [Y] at hrange
      rw [← Matrix.replicateCol_mulVec] at hrange
      have hvec : (1 - P * P.pinv) *ᵥ ((1 / 2 : ℝ) • ϱ) = 0 :=
        funext fun i ↦ by simpa using congrFun (congrFun hrange i) 0
      rw [Matrix.mulVec_smul, smul_eq_zero] at hvec
      have hvec' : (1 - P * P.pinv) *ᵥ ϱ = 0 := hvec.resolve_left (by norm_num)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hvec'
      exact ⟨P.pinv *ᵥ ϱ, hvec'.symm⟩
    · rintro ⟨w, hw⟩
      have hϱ : P *ᵥ (P.pinv *ᵥ ϱ) = ϱ := by
        dsimp [ϱ]
        calc P *ᵥ (P.pinv *ᵥ (aggLin θ₁ θ₂ μ).ofLp) = (P * P.pinv * P) *ᵥ w := by
              rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = P *ᵥ w := by rw [P.mul_pinv_mul_self]
          _ = (aggLin θ₁ θ₂ μ).ofLp := hw
      have h0 : (1 - P * P.pinv) *ᵥ ((1 / 2 : ℝ) • ϱ) = 0 := by
        rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hϱ,
          sub_self, smul_zero]
      dsimp [Y]
      rw [← Matrix.replicateCol_mulVec, h0, Matrix.replicateCol_zero]
  · let M := S - Yᵀ * P.pinv * Y
    have hM00 : M 0 0 = ζ - (1 / 4 : ℝ) * dotProduct ϱ (P.pinv *ᵥ ϱ) := by
      have hquad : Yᵀ * P.pinv * Y =
          Matrix.of fun _ _ : Fin 1 ↦ (1 / 4 : ℝ) * dotProduct ϱ (P.pinv *ᵥ ϱ) := by
        dsimp [Y]
        rw [Matrix.transpose_replicateCol, Matrix.mul_assoc, ← Matrix.replicateCol_mulVec,
          Matrix.replicateRow_mul_replicateCol]
        ext i j
        simp only [Matrix.of_apply, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
          smul_eq_mul]
        ring
      simp [M, S, hquad]
    have hMsymm : M.IsHermitian := by
      refine Matrix.isHermitian_iff_isSymm.mpr ?_
      ext i j; fin_cases i; fin_cases j; rfl
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨_, hnonneg⟩
      have h0 := hnonneg (fun _ : Fin 1 ↦ 1)
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, one_mul, mul_one] at h0
      linarith [hM00]
    · intro hle
      refine ⟨hMsymm, fun v ↦ ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
      have hM0 : 0 ≤ M 0 0 := by linarith [hM00]
      nlinarith [sq_nonneg (v 0)]

/-- Equivalence between the support-function domain condition and feasibility of the
$(n+1) \times (n+1)$ linear matrix inequality (Theorem `thm:sdp-separation`, `eq:sdp-domain`). -/
theorem sdp_domain_iff_exists_lmi {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ) :
    ((-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef ∧
      aggLin θ₁ θ₂ μ ∈
        LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix)) ↔
    ∃ ζ : ℝ,
      (Matrix.fromBlocks (-(aggQuad Θ₁ Θ₂ μ).toMatrix)
        (Matrix.replicateCol (Fin 1) ((1 / 2 : ℝ) • (aggLin θ₁ θ₂ μ).ofLp))
        (Matrix.replicateCol (Fin 1) ((1 / 2 : ℝ) • (aggLin θ₁ θ₂ μ).ofLp))ᵀ
        (Matrix.of fun _ _ : Fin 1 ↦ ζ)).PosSemidef := by
  constructor
  · rintro ⟨hpsd, hrange⟩
    refine ⟨(1 / 4 : ℝ) * dotProduct (aggLin θ₁ θ₂ μ).ofLp
      ((-aggQuad Θ₁ Θ₂ μ).toMatrix.pinv *ᵥ (aggLin θ₁ θ₂ μ).ofLp), ?_⟩
    exact (sdp_lmi_iff Θ₁ Θ₂ θ₁ θ₂ μ _).mpr ⟨hpsd, hrange, le_rfl⟩
  · rintro ⟨ζ, hlmi⟩
    obtain ⟨hpsd, hrange, _⟩ := (sdp_lmi_iff Θ₁ Θ₂ θ₁ θ₂ μ ζ).mp hlmi
    exact ⟨hpsd, hrange⟩

/-- Membership in the effective domain $\mathrm{dom}(\sigma) = \{\mu : \sigma(\mu) < \top\}$ is
equivalent to $Q(\mu) \preceq 0$ and $\varrho(\mu) \in \mathrm{range}(Q(\mu))$
(Lemma `lem:sigma-formula`, Theorem `thm:sdp-separation`). -/
theorem mem_dom_supportFn_iff {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ) :
    supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ < ⊤ ↔
      (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef ∧
        aggLin θ₁ θ₂ μ ∈ LinearMap.range (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ μ).toMatrix) := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_, fun ⟨hpsd, hrange⟩ ↦ ?_⟩
  · exact hlt.ne (supportFn_jointRange_eq_top Θ₁ Θ₂ θ₁ θ₂ μ (not_and_or.mp hnot))
  · rw [supportFn_jointRange_eq_of_domain Θ₁ Θ₂ θ₁ θ₂ μ hpsd hrange]
    exact EReal.coe_lt_top _

/-- Equivalence between the normalized separation problem
$\inf_{\mu \in \mathrm{dom}(\sigma) \cap B} (\sigma(\mu) - \mu^\top y^*)$ (`eq:separation-problem`)
and the semidefinite program $\min_{\mu \in B,\, \zeta} (\zeta - \mu^\top y^*)$ subject to
`eq:sdp-domain` (`eq:sdp-separation`, Theorem `thm:sdp-separation`). -/
theorem sdp_separation_equivalence {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (B : Set (ℝ × ℝ)) (yStar : ℝ × ℝ) :
    let sepObj : Set ℝ :=
      {v | ∃ μ ∈ {μ | supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ < ⊤} ∩ B,
        v = (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal - (μ.1 * yStar.1 + μ.2 * yStar.2)}
    let sdpFeas : Set ((ℝ × ℝ) × ℝ) :=
      {p | p.1 ∈ B ∧
        (Matrix.fromBlocks (-(aggQuad Θ₁ Θ₂ p.1).toMatrix)
          (Matrix.replicateCol (Fin 1) ((1 / 2 : ℝ) • (aggLin θ₁ θ₂ p.1).ofLp))
          (Matrix.replicateCol (Fin 1) ((1 / 2 : ℝ) • (aggLin θ₁ θ₂ p.1).ofLp))ᵀ
          (Matrix.of fun _ _ : Fin 1 ↦ p.2)).PosSemidef}
    let sdpObj : Set ℝ :=
      {v | ∃ p ∈ sdpFeas, v = p.2 - (p.1.1 * yStar.1 + p.1.2 * yStar.2)}
    (sdpObj.Nonempty ↔ sepObj.Nonempty) ∧
    (BddBelow sdpObj ↔ BddBelow sepObj) ∧
    sInf sdpObj = sInf sepObj ∧
    (∀ (μ : ℝ × ℝ) (ζ : ℝ),
      ((μ, ζ) ∈ sdpFeas ∧ IsLeast sdpObj (ζ - (μ.1 * yStar.1 + μ.2 * yStar.2))) ↔
      (μ ∈ {μ | supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ < ⊤} ∩ B ∧
        ζ = (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal ∧
        IsLeast sepObj ((supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal -
          (μ.1 * yStar.1 + μ.2 * yStar.2)))) := by
  intro sepObj sdpFeas sdpObj
  have hfeas_of_dom : ∀ {μ : ℝ × ℝ},
      μ ∈ {μ | supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ < ⊤} ∩ B →
      (μ, (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal) ∈ sdpFeas := by
    rintro μ ⟨hdom, hB⟩
    obtain ⟨hpsd, hrange⟩ := (mem_dom_supportFn_iff Θ₁ Θ₂ θ₁ θ₂ μ).mp hdom
    have hsig := supportFn_jointRange_eq_of_domain Θ₁ Θ₂ θ₁ θ₂ μ hpsd hrange
    refine ⟨hB, (sdp_lmi_iff Θ₁ Θ₂ θ₁ θ₂ μ _).mpr ⟨hpsd, hrange, ?_⟩⟩
    rw [hsig, EReal.toReal_coe]
  have hdom_of_feas : ∀ {μ : ℝ × ℝ} {ζ : ℝ}, (μ, ζ) ∈ sdpFeas →
      μ ∈ {μ | supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ < ⊤} ∩ B ∧
      (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal ≤ ζ := by
    rintro μ ζ ⟨hB, hlmi⟩
    obtain ⟨hpsd, hrange, hle⟩ := (sdp_lmi_iff Θ₁ Θ₂ θ₁ θ₂ μ ζ).mp hlmi
    have hdom := (mem_dom_supportFn_iff Θ₁ Θ₂ θ₁ θ₂ μ).mpr ⟨hpsd, hrange⟩
    have hsig := supportFn_jointRange_eq_of_domain Θ₁ Θ₂ θ₁ θ₂ μ hpsd hrange
    exact ⟨⟨hdom, hB⟩, by rw [hsig, EReal.toReal_coe]; exact hle⟩
  have hsub : sepObj ⊆ sdpObj := by
    rintro v ⟨μ, hμ, rfl⟩
    exact ⟨(μ, (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal), hfeas_of_dom hμ, rfl⟩
  have hlow : ∀ w ∈ sdpObj, ∃ v ∈ sepObj, v ≤ w := by
    rintro _ ⟨⟨μ, ζ⟩, hfeas, rfl⟩
    obtain ⟨hμ, hle⟩ := hdom_of_feas hfeas
    exact ⟨_, ⟨μ, hμ, rfl⟩, sub_le_sub_right hle _⟩
  have hne : sdpObj.Nonempty ↔ sepObj.Nonempty :=
    ⟨fun ⟨w, hw⟩ ↦ let ⟨v, hv, _⟩ := hlow w hw; ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, hsub hv⟩⟩
  have hbdd : BddBelow sdpObj ↔ BddBelow sepObj :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun _ hv ↦ hm (hsub hv)⟩,
     fun ⟨m, hm⟩ ↦ ⟨m, fun w hw ↦ let ⟨_, hv, hvw⟩ := hlow w hw; le_trans (hm hv) hvw⟩⟩
  have hinf : sInf sdpObj = sInf sepObj := by
    by_cases hne_s : sepObj.Nonempty
    · by_cases hbdd_s : BddBelow sepObj
      · refine le_antisymm (csInf_le_csInf (hbdd.mpr hbdd_s) hne_s hsub) ?_
        refine le_csInf (hne.mpr hne_s) fun w hw ↦ ?_
        obtain ⟨v, hv, hvw⟩ := hlow w hw
        exact le_trans (csInf_le hbdd_s hv) hvw
      · rw [Real.sInf_of_not_bddBelow (mt hbdd.mp hbdd_s), Real.sInf_of_not_bddBelow hbdd_s]
    · rw [Set.not_nonempty_iff_eq_empty.mp (mt hne.mp hne_s),
          Set.not_nonempty_iff_eq_empty.mp hne_s]
  refine ⟨hne, hbdd, hinf, fun μ ζ ↦ ⟨fun ⟨hfeas, hleast⟩ ↦ ?_, fun ⟨hμ, hζ, hleast⟩ ↦ ?_⟩⟩
  · obtain ⟨hμ, hge⟩ := hdom_of_feas hfeas
    have hopt_feas := hfeas_of_dom hμ
    have hle : ζ - (μ.1 * yStar.1 + μ.2 * yStar.2) ≤
        (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal - (μ.1 * yStar.1 + μ.2 * yStar.2) :=
      hleast.2 ⟨(μ, (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal), hopt_feas, rfl⟩
    have hζ_eq : ζ = (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal := le_antisymm (by linarith) hge
    refine ⟨hμ, hζ_eq, ⟨μ, hμ, rfl⟩, fun v hv ↦ hζ_eq ▸ hleast.2 (hsub hv)⟩
  · subst hζ
    refine ⟨hfeas_of_dom hμ, ⟨(μ, (supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ).toReal),
      hfeas_of_dom hμ, rfl⟩, fun w hw ↦ ?_⟩
    obtain ⟨v, hv, hvw⟩ := hlow w hw
    exact le_trans (hleast.2 hv) hvw

/-- Validity of the lifted convex joint-range inequality
$\mu^\top \mathcal{A}_{\mathrm{JR}}(X, x) \le \sigma(\mu)$ on sparsely lifted points
(`eq:lifted-joint-range-inequality`). -/
theorem lifted_convex_jointRange_valid {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : IsSparseLifted E X x) :
    ((μ.1 * (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)).1 +
        μ.2 * (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)).2 : ℝ) : EReal) ≤
      supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ := by
  rw [affineJR_eq_quadMap_of_isSparseLifted hΘ₁ hΘ₂ θ₁ θ₂ hX, supportFn_def]
  exact le_iSup₂ (f := fun y (_ : y ∈ jointRange Θ₁ Θ₂ θ₁ θ₂) ↦
    ((μ.1 * y.1 + μ.2 * y.2 : ℝ) : EReal))
    (quadMap Θ₁ Θ₂ θ₁ θ₂ x) (mem_jointRange_iff.mpr ⟨x, rfl⟩)

/-- Aggregation form of the lifted joint-range linear functional
$\mu^\top \mathcal{A}_{\mathrm{JR}}(X, x) = \langle Q(\mu), X \rangle + \varrho(\mu)^\top x$
(Remark "A sparse outer approximation of Shor's SDP relaxation"). -/
theorem affineJR_agg_eq {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    μ.1 * (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)).1 + μ.2 * (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)).2 =
      inner ℝ (aggQuad Θ₁ Θ₂ μ) X + inner ℝ (aggLin θ₁ θ₂ μ) x := by
  simp only [affineJR_apply, aggQuad_def, aggLin_def, inner_add_left, real_inner_smul_left]
  ring

/-- Aggregation preserves matrix sparsity $\mathcal{E}$: if
$\Theta_1, \Theta_2 \in \mathbb{S}^n_{\mathcal{E}}$, then
$Q(\mu) \in \mathbb{S}^n_{\mathcal{E}}$
(Remark "A sparse outer approximation of Shor's SDP relaxation"). -/
theorem aggQuad_mem_sparseSymmSubmodule {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    (μ : ℝ × ℝ) :
    aggQuad Θ₁ Θ₂ μ ∈ sparseSymmSubmodule E := by
  rw [aggQuad_def]
  exact (sparseSymmSubmodule E).add_mem
    ((sparseSymmSubmodule E).smul_mem μ.1 hΘ₁)
    ((sparseSymmSubmodule E).smul_mem μ.2 hΘ₂)

/-- Aggregation preserves quadratic support $J$: if $\Theta_1$ and $\Theta_2$ vanish outside
$J \times J$, then so does $Q(\mu)$
(Remark "A sparse outer approximation of Shor's SDP relaxation"). -/
theorem aggQuad_support_subset {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {J : Set (Fin n)}
    (hSupp₁ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₁.toMatrix i j = 0)
    (hSupp₂ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₂.toMatrix i j = 0)
    (μ : ℝ × ℝ) (i j : Fin n) (hij : i ∉ J ∨ j ∉ J) :
    (aggQuad Θ₁ Θ₂ μ).toMatrix i j = 0 := by
  rw [aggQuad_def]
  change μ.1 * Θ₁.toMatrix i j + μ.2 * Θ₂.toMatrix i j = 0
  rw [hSupp₁ i j hij, hSupp₂ i j hij, mul_zero, mul_zero, add_zero]

private lemma sum_eq_subtype_sum {n : ℕ} {J : Set (Fin n)} [Fintype J]
    (g : Fin n → Fin n → ℝ) (hg : ∀ i j, (i ∉ J ∨ j ∉ J) → g i j = 0) :
    ∑ i : Fin n, ∑ j : Fin n, g i j = ∑ i : J, ∑ j : J, g i.1 j.1 := by
  classical
  have hrow : ∀ i : Fin n, ∑ j : Fin n, g i j = ∑ j : J, g i j.1 := by
    intro i
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ J)) (fun _ ↦ by simp) (fun j ↦ g i j)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    exact hg i j (Or.inr (by simpa using hj))
  simp_rw [hrow]
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ J)) (fun _ ↦ by simp)
    (fun i ↦ ∑ j : J, g i j.1)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  exact Finset.sum_eq_zero fun j _ ↦ hg i j.1 (Or.inl (by simpa using hi))

private lemma quadEval_add_smul_add_sub_smul {n : ℕ}
    (Θ : Matrix.SymmFrobenius (Fin n)) (θ : EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    quadEval Θ θ (x + s • u) + quadEval Θ θ (x - s • u) =
      2 * quadEval Θ θ x + 2 * s ^ 2 * quadHomogEval Θ u := by
  simp only [quadEval_def, quadHomogEval_def, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : ∑ i : Fin n, (x.ofLp i + s * u.ofLp i) * θ.ofLp i +
      ∑ i : Fin n, (x.ofLp i - s * u.ofLp i) * θ.ofLp i =
      2 * ∑ i : Fin n, x.ofLp i * θ.ofLp i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad : ∑ i : Fin n, (∑ j : Fin n, Θ.toMatrix i j * (x.ofLp j + s * u.ofLp j)) *
        (x.ofLp i + s * u.ofLp i) +
      ∑ i : Fin n, (∑ j : Fin n, Θ.toMatrix i j * (x.ofLp j - s * u.ofLp j)) *
        (x.ofLp i - s * u.ofLp i) =
      2 * ∑ i : Fin n, (∑ j : Fin n, Θ.toMatrix i j * x.ofLp j) * x.ofLp i +
        2 * s ^ 2 * ∑ i : Fin n, (∑ j : Fin n, Θ.toMatrix i j * u.ofLp j) * u.ofLp i := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma quadMap_mem_sdpShadow {n : ℕ}
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (J : Set (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (X : Matrix.SymmFrobenius (Fin n)) (x' : EuclideanSpace ℝ (Fin n)),
      (Matrix.fromBlocks (X.toMatrix.submatrix Subtype.val Subtype.val)
        (Matrix.replicateCol (Fin 1) (fun j : J ↦ x'.ofLp j.1))
        (Matrix.replicateCol (Fin 1) (fun j : J ↦ x'.ofLp j.1))ᵀ 1).PosSemidef ∧
      affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x') = quadMap Θ₁ Θ₂ θ₁ θ₂ x := by
  refine ⟨Matrix.SymmFrobenius.outerSelf x, x, ?_, affineJR_outerSelf Θ₁ Θ₂ θ₁ θ₂ x⟩
  let w : J ⊕ Fin 1 → ℝ := Sum.elim (fun j : J ↦ x.ofLp j.1) (fun _ ↦ 1)
  have hblock : Matrix.fromBlocks
      ((Matrix.SymmFrobenius.outerSelf x).toMatrix.submatrix Subtype.val Subtype.val)
      (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))
      (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))ᵀ 1 =
      Matrix.vecMulVec w w := by
    ext (i | i) (j | j)
    · simp [w, Matrix.vecMulVec_apply]
    · simp [w, Matrix.vecMulVec_apply, Matrix.replicateCol_apply]
    · simp [w, Matrix.vecMulVec_apply]
    · fin_cases i; fin_cases j; simp [w, Matrix.vecMulVec_apply]
  rw [hblock]
  exact Matrix.posSemidef_vecMulVec_self w

/-- Shor spectrahedral shadow representation of the closure of a convex joint range
(Corollary `cor:sdp-lifted-joint-range`, `eq:sdp-lifted-joint-range`). -/
theorem closure_jointRange_eq_closure_sdpShadow {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (hConv : Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂))
    {J : Set (Fin n)}
    (hSupp₁ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₁.toMatrix i j = 0)
    (hSupp₂ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₂.toMatrix i j = 0) :
    closure (jointRange Θ₁ Θ₂ θ₁ θ₂) =
      closure {y | ∃ (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
        (Matrix.fromBlocks (X.toMatrix.submatrix Subtype.val Subtype.val)
          (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))
          (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))ᵀ 1).PosSemidef ∧
        affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) = y} := by
  classical
  apply le_antisymm
  · refine closure_mono fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := mem_jointRange_iff.mp hy
    exact quadMap_mem_sdpShadow Θ₁ Θ₂ θ₁ θ₂ J x
  · refine closure_minimal ?_ isClosed_closure
    rintro y ⟨X, x, hpsdBlock, rfl⟩
    by_contra hnotMem
    obtain ⟨f, u, hf_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hConv.closure isClosed_closure hnotMem
    let μ : ℝ × ℝ := (f (1, 0), f (0, 1))
    have hf_eq : ∀ z : ℝ × ℝ, f z = μ.1 * z.1 + μ.2 * z.2 := by
      intro z
      have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
      conv_lhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hsup_le : supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ ≤ (u : EReal) := by
      rw [supportFn_def]
      refine iSup₂_le fun z hz ↦ ?_
      rw [EReal.coe_le_coe_iff, ← hf_eq]
      exact (hf_lt z (subset_closure hz)).le
    have hnotTop : supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ ≠ ⊤ := by
      intro htop
      rw [htop] at hsup_le
      exact not_le_of_gt (EReal.coe_lt_top u) hsup_le
    have hP_psd : (-aggQuad Θ₁ Θ₂ μ).toMatrix.PosSemidef := by
      by_contra hnotP
      exact hnotTop (supportFn_jointRange_eq_top Θ₁ Θ₂ θ₁ θ₂ μ (Or.inl hnotP))
    let X_J : Matrix J J ℝ := X.toMatrix.submatrix Subtype.val Subtype.val
    let v_J : J → ℝ := fun j : J ↦ x.ofLp j.1
    let Y_J : Matrix J (Fin 1) ℝ := Matrix.replicateCol (Fin 1) v_J
    have hschur : (X_J - Y_J * (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv * Y_Jᵀ).PosSemidef :=
      ((Matrix.posSemidef_fromBlocks_transpose_iff_pinv₂₂ X_J Y_J 1).mp hpsdBlock).2.2
    have hX_sub : X_J - Matrix.vecMulVec v_J v_J =
        X_J - Y_J * (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv * Y_Jᵀ := by
      congr 1; ext i j
      simp [Y_J, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol_apply]
    rw [← hX_sub] at hschur
    let P_J : Matrix J J ℝ := (-aggQuad Θ₁ Θ₂ μ).toMatrix.submatrix Subtype.val Subtype.val
    have htrace_nn : 0 ≤ (P_J * (X_J - Matrix.vecMulVec v_J v_J)).trace :=
      (hP_psd.submatrix Subtype.val).trace_mul_nonneg hschur
    let hQ_supp := aggQuad_support_subset hSupp₁ hSupp₂ μ
    have hinner_sub : inner ℝ (aggQuad Θ₁ Θ₂ μ) X -
        quadHomogEval (aggQuad Θ₁ Θ₂ μ) x =
        -(P_J * (X_J - Matrix.vecMulVec v_J v_J)).trace := by
      rw [Matrix.SymmFrobenius.inner_eq_sum, quadHomogEval_def, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, P_J, X_J,
        v_J, Matrix.submatrix_apply, map_neg, Matrix.neg_apply]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, (aggQuad Θ₁ Θ₂ μ).toMatrix i j * X.toMatrix i j =
          ∑ i : J, ∑ j : J, (aggQuad Θ₁ Θ₂ μ).toMatrix i.1 j.1 * X.toMatrix i.1 j.1 :=
        sum_eq_subtype_sum (fun i j ↦ (aggQuad Θ₁ Θ₂ μ).toMatrix i j * X.toMatrix i j)
          (fun i j hij ↦ by rw [hQ_supp i j hij, zero_mul])
      have h2 : ∑ i : Fin n, (∑ j : Fin n, (aggQuad Θ₁ Θ₂ μ).toMatrix i j * x.ofLp j) * x.ofLp i =
          ∑ i : J, ∑ j : J, (aggQuad Θ₁ Θ₂ μ).toMatrix i.1 j.1 * (x.ofLp i.1 * x.ofLp j.1) := by
        simp_rw [Finset.sum_mul]
        rw [sum_eq_subtype_sum (fun i j ↦ (aggQuad Θ₁ Θ₂ μ).toMatrix i j * x.ofLp j * x.ofLp i)
          (fun i j hij ↦ by rw [hQ_supp i j hij, zero_mul, zero_mul])]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hXsymm : ∀ a b : Fin n, X.toMatrix b a = X.toMatrix a b :=
        fun a b ↦ X.isSymm_toMatrix.apply a b
      rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hXsymm]; ring
    have hfy_le : f (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)) ≤ f (quadMap Θ₁ Θ₂ θ₁ θ₂ x) := by
      rw [hf_eq, hf_eq, affineJR_agg_eq, linear_dot_quadMap_eq]
      linarith
    have hq_lt : f (quadMap Θ₁ Θ₂ θ₁ θ₂ x) < u :=
      hf_lt _ (subset_closure (mem_jointRange_iff.mpr ⟨x, rfl⟩))
    linarith

private lemma inner_eq_quadHomogEval_add_sum {n : ℕ} {J : Set (Fin n)} [Fintype J]
    {Θ X : Matrix.SymmFrobenius (Fin n)}
    (hSupp : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ.toMatrix i j = 0)
    (x : EuclideanSpace ℝ (Fin n)) (u : J → EuclideanSpace ℝ (Fin n))
    (hu : ∀ i j : J, ∑ k : J, (u k).ofLp i.1 * (u k).ofLp j.1 =
      X.toMatrix i.1 j.1 - x.ofLp i.1 * x.ofLp j.1) :
    quadHomogEval Θ x + ∑ k : J, quadHomogEval Θ (u k) = inner ℝ Θ X := by
  have hq : ∀ z : EuclideanSpace ℝ (Fin n),
      quadHomogEval Θ z = ∑ i : J, ∑ j : J, Θ.toMatrix i.1 j.1 * (z.ofLp i.1 * z.ofLp j.1) := by
    intro z
    rw [quadHomogEval_def, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [sum_eq_subtype_sum (fun i j ↦ Θ.toMatrix i j * z.ofLp j * z.ofLp i)
      (fun i j hij ↦ by rw [hSupp i j hij, zero_mul, zero_mul])]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner : inner ℝ Θ X = ∑ i : J, ∑ j : J, Θ.toMatrix i.1 j.1 * X.toMatrix i.1 j.1 := by
    rw [Matrix.SymmFrobenius.inner_eq_sum]
    exact sum_eq_subtype_sum (fun i j ↦ Θ.toMatrix i j * X.toMatrix i j)
      (fun i j hij ↦ by rw [hSupp i j hij, zero_mul])
  rw [hq x, hinner]
  simp_rw [hq (u _)]
  have hswap : ∑ k : J, ∑ i : J, ∑ j : J, Θ.toMatrix i.1 j.1 * ((u k).ofLp i.1 * (u k).ofLp j.1) =
      ∑ i : J, ∑ j : J, Θ.toMatrix i.1 j.1 * ∑ k : J, (u k).ofLp i.1 * (u k).ofLp j.1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hu i j]
  ring

/-- Finite-moment representation of Shor's spectrahedral shadow: every point in the
$(J \times J)$-block PSD shadow belongs to $\mathrm{conv}(S_{\mathrm{JR}})$, unconditionally
without assuming convexity or closedness of $S_{\mathrm{JR}}$. -/
theorem affineJR_mem_convexHull_jointRange_of_sdpShadow {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    {J : Set (Fin n)}
    (hSupp₁ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₁.toMatrix i j = 0)
    (hSupp₂ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₂.toMatrix i j = 0)
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hpsdBlock : (Matrix.fromBlocks (X.toMatrix.submatrix Subtype.val Subtype.val)
      (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))
      (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))ᵀ 1).PosSemidef) :
    affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) ∈ convexHull ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) := by
  classical
  by_cases hJ_empty : IsEmpty J
  · have haff : affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) = quadMap Θ₁ Θ₂ θ₁ θ₂ x := by
      have hzero : ∀ Θ : Matrix.SymmFrobenius (Fin n),
          (∀ i j, (i ∉ J ∨ j ∉ J) → Θ.toMatrix i j = 0) →
          inner ℝ Θ X = quadHomogEval Θ x := by
        intro Θ hS
        have hΘ0 : ∀ i j : Fin n, Θ.toMatrix i j = 0 := fun i j ↦
          hS i j (Or.inl fun hi ↦ hJ_empty.false ⟨i, hi⟩)
        rw [Matrix.SymmFrobenius.inner_eq_sum, quadHomogEval_def, PiLp.inner_apply]
        simp [Matrix.mulVec, dotProduct, hΘ0]
      simp only [affineJR_apply, quadMap_apply, quadEval_def, ← quadHomogEval_def]
      rw [hzero Θ₁ hSupp₁, hzero Θ₂ hSupp₂]
    rw [haff]
    exact subset_convexHull ℝ _ (mem_jointRange_iff.mpr ⟨x, rfl⟩)
  · have : Nonempty J := not_isEmpty_iff.mp hJ_empty
    let X_J : Matrix J J ℝ := X.toMatrix.submatrix Subtype.val Subtype.val
    let v_J : J → ℝ := fun j : J ↦ x.ofLp j.1
    let Y_J : Matrix J (Fin 1) ℝ := Matrix.replicateCol (Fin 1) v_J
    have hschur : (X_J - Y_J * (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv * Y_Jᵀ).PosSemidef :=
      ((Matrix.posSemidef_fromBlocks_transpose_iff_pinv₂₂ X_J Y_J 1).mp hpsdBlock).2.2
    have hX_sub : X_J - Matrix.vecMulVec v_J v_J =
        X_J - Y_J * (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv * Y_Jᵀ := by
      congr 1; ext i j
      simp [Y_J, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.replicateCol_apply]
    let Δ_J : Matrix J J ℝ := X_J - Matrix.vecMulVec v_J v_J
    have hΔ_psd : Δ_J.PosSemidef := by simpa [Δ_J, hX_sub] using hschur
    let U : Matrix J J ℝ := (Matrix.IsHermitian.eigenvectorUnitary hΔ_psd.1 : Matrix J J ℝ)
    let ev : J → ℝ := Matrix.IsHermitian.eigenvalues hΔ_psd.1
    have hΔ_entry : ∀ i j : J, Δ_J i j = ∑ k : J, ev k * (U i k * U j k) := by
      intro i j
      have hspec := Matrix.IsHermitian.spectral_theorem hΔ_psd.1
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hcell := congrFun (congrFun hspec i) j
      rw [hcell, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.mul_diagonal, RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq,
        Matrix.star_apply, star_trivial, U, ev]
      ring
    let u : J → EuclideanSpace ℝ (Fin n) := fun k ↦
      WithLp.toLp 2 fun i : Fin n ↦ if hi : i ∈ J then Real.sqrt (ev k) * U ⟨i, hi⟩ k else 0
    have hu_sum : ∀ i j : J, ∑ k : J, (u k).ofLp i.1 * (u k).ofLp j.1 =
        X.toMatrix i.1 j.1 - x.ofLp i.1 * x.ofLp j.1 := by
      intro i j
      change ∑ k : J, (u k).ofLp i.1 * (u k).ofLp j.1 = Δ_J i j
      rw [hΔ_entry i j]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [u, i.2, j.2, ↓reduceDIte]
      have hsq : Real.sqrt (ev k) * Real.sqrt (ev k) = ev k :=
        Real.mul_self_sqrt (Matrix.PosSemidef.eigenvalues_nonneg hΔ_psd k)
      calc (Real.sqrt (ev k) * U i k) * (Real.sqrt (ev k) * U j k)
          = (Real.sqrt (ev k) * Real.sqrt (ev k)) * (U i k * U j k) := by ring
        _ = ev k * (U i k * U j k) := by rw [hsq]
    let m : ℝ := (Fintype.card J : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
    let s : ℝ := Real.sqrt m
    have hs_sq : s ^ 2 = m := Real.sq_sqrt hm_pos.le
    let mid : J → ℝ × ℝ := fun k ↦
      (1 / 2 : ℝ) • quadMap Θ₁ Θ₂ θ₁ θ₂ (x + s • u k) +
      (1 / 2 : ℝ) • quadMap Θ₁ Θ₂ θ₁ θ₂ (x - s • u k)
    have hmid_mem : ∀ k : J, mid k ∈ convexHull ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) := fun k ↦
      convex_convexHull ℝ _
        (subset_convexHull ℝ _ (mem_jointRange_iff.mpr ⟨x + s • u k, rfl⟩))
        (subset_convexHull ℝ _ (mem_jointRange_iff.mpr ⟨x - s • u k, rfl⟩))
        (by norm_num) (by norm_num) (by norm_num)
    have havg_mem : ∑ k : J, (1 / m) • mid k ∈ convexHull ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) := by
      refine (convex_convexHull ℝ _).sum_mem (fun k _ ↦ by positivity) ?_ (fun k _ ↦ hmid_mem k)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hm_pos.ne']
    have havg_eq : ∑ k : J, (1 / m) • mid k = affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) := by
      have hmid_val : ∀ k : J, mid k =
          (quadEval Θ₁ θ₁ x + m * quadHomogEval Θ₁ (u k),
           quadEval Θ₂ θ₂ x + m * quadHomogEval Θ₂ (u k)) := by
        intro k
        ext
        · simp only [mid, Prod.fst_add, Prod.smul_fst, smul_eq_mul, quadMap_apply]
          have hq := quadEval_add_smul_add_sub_smul Θ₁ θ₁ x (u k) s
          rw [hs_sq] at hq; linarith
        · simp only [mid, Prod.snd_add, Prod.smul_snd, smul_eq_mul, quadMap_apply]
          have hq := quadEval_add_smul_add_sub_smul Θ₂ θ₂ x (u k) s
          rw [hs_sq] at hq; linarith
      have hi1 := inner_eq_quadHomogEval_add_sum hSupp₁ x u hu_sum
      have hi2 := inner_eq_quadHomogEval_add_sum hSupp₂ x u hu_sum
      ext
      · simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, hmid_val, mul_add,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          affineJR_apply]
        have hconst : m * (1 / m * quadEval Θ₁ θ₁ x) = quadEval Θ₁ θ₁ x := by
          field_simp [hm_pos.ne']
        have hterm : ∑ k : J, 1 / m * (m * quadHomogEval Θ₁ (u k)) =
            ∑ k : J, quadHomogEval Θ₁ (u k) :=
          Finset.sum_congr rfl fun k _ ↦ by field_simp [hm_pos.ne']
        rw [hconst, hterm, quadEval_def, ← quadHomogEval_def]; linarith
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, hmid_val, mul_add,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          affineJR_apply]
        have hconst : m * (1 / m * quadEval Θ₂ θ₂ x) = quadEval Θ₂ θ₂ x := by
          field_simp [hm_pos.ne']
        have hterm : ∑ k : J, 1 / m * (m * quadHomogEval Θ₂ (u k)) =
            ∑ k : J, quadHomogEval Θ₂ (u k) :=
          Finset.sum_congr rfl fun k _ ↦ by field_simp [hm_pos.ne']
        rw [hconst, hterm, quadEval_def, ← quadHomogEval_def]; linarith
    rwa [← havg_eq]

/-- When $S_{\mathrm{JR}}$ is convex, the unclosed Shor spectrahedral shadow coincides exactly
with $S_{\mathrm{JR}}$ (Corollary `cor:sdp-lifted-joint-range`, unclosed form). -/
theorem sdpShadow_eq_jointRange_of_convex {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (hConv : Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂))
    {J : Set (Fin n)}
    (hSupp₁ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₁.toMatrix i j = 0)
    (hSupp₂ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₂.toMatrix i j = 0) :
    {y | ∃ (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
      (Matrix.fromBlocks (X.toMatrix.submatrix Subtype.val Subtype.val)
        (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))
        (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))ᵀ 1).PosSemidef ∧
      affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) = y} =
      jointRange Θ₁ Θ₂ θ₁ θ₂ := by
  apply Set.Subset.antisymm
  · rintro y ⟨X, x, hpsdBlock, rfl⟩
    rw [← hConv.convexHull_eq]
    exact affineJR_mem_convexHull_jointRange_of_sdpShadow θ₁ θ₂ hSupp₁ hSupp₂ hpsdBlock
  · intro y hy
    obtain ⟨x, rfl⟩ := mem_jointRange_iff.mp hy
    exact quadMap_mem_sdpShadow Θ₁ Θ₂ θ₁ θ₂ J x

/-- Any point in Shor's $(J \times J)$-block SDP relaxation satisfies the lifted convex
joint-range inequality $\mu^\top \mathcal{A}_{\mathrm{JR}}(X, x) \le \sigma(\mu)$
(`eq:lifted-joint-range-inequality`, Remark "A sparse outer approximation of Shor's SDP
relaxation"). -/
theorem shor_sdp_implies_lifted_jointRange_ineq {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ)
    {J : Set (Fin n)}
    (hSupp₁ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₁.toMatrix i j = 0)
    (hSupp₂ : ∀ i j, (i ∉ J ∨ j ∉ J) → Θ₂.toMatrix i j = 0)
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hpsdBlock : (Matrix.fromBlocks (X.toMatrix.submatrix Subtype.val Subtype.val)
      (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))
      (Matrix.replicateCol (Fin 1) (fun j : J ↦ x.ofLp j.1))ᵀ 1).PosSemidef) :
    ((μ.1 * (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)).1 +
        μ.2 * (affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x)).2 : ℝ) : EReal) ≤
      supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ := by
  have hmem := affineJR_mem_convexHull_jointRange_of_sdpShadow θ₁ θ₂ hSupp₁ hSupp₂ hpsdBlock
  cases hsig : supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ with
  | top => exact le_top
  | bot =>
    exfalso
    have hle : ((μ.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ 0).1 +
        μ.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ 0).2 : ℝ) : EReal) ≤
        supportFn (jointRange Θ₁ Θ₂ θ₁ θ₂) μ := by
      rw [supportFn_def]
      exact le_iSup₂ (f := fun y (_ : y ∈ jointRange Θ₁ Θ₂ θ₁ θ₂) ↦
        ((μ.1 * y.1 + μ.2 * y.2 : ℝ) : EReal))
        (quadMap Θ₁ Θ₂ θ₁ θ₂ 0) (mem_jointRange_iff.mpr ⟨0, rfl⟩)
    rw [hsig] at hle
    exact (EReal.coe_ne_bot _) (le_bot_iff.mp hle)
  | coe r =>
    have hsub : jointRange Θ₁ Θ₂ θ₁ θ₂ ⊆ {y : ℝ × ℝ | μ.1 * y.1 + μ.2 * y.2 ≤ r} := by
      intro y hy
      have hle : ((μ.1 * y.1 + μ.2 * y.2 : ℝ) : EReal) ≤ (r : EReal) := by
        rw [← hsig, supportFn_def]
        exact le_iSup₂ (f := fun z (_ : z ∈ jointRange Θ₁ Θ₂ θ₁ θ₂) ↦
          ((μ.1 * z.1 + μ.2 * z.2 : ℝ) : EReal)) y hy
      exact EReal.coe_le_coe_iff.mp hle
    have hconv : Convex ℝ {y : ℝ × ℝ | μ.1 * y.1 + μ.2 * y.2 ≤ r} := by
      intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hu hv ⊢
      have hr : r = (a + b) * r := by rw [hab, one_mul]
      nlinarith
    exact EReal.coe_le_coe_iff.mpr ((convexHull_min hsub hconv) hmem)

end

end

end Papers.arxiv_2608_03318
