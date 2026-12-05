module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2609_00946.CondIndepTools
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.CondVar
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Matrix.PosDef

/-!
# Categorical Covariance Matrices, Ridge Directions, and PCM Test Statistics

Subsections D.1 and D.2 (`\label{app:catpcm:test}`, L1336–1385,
L1412–1415) of `cit_for_llms.tex`: reduced categorical covariance matrix `catCovMatrix`,
conditional covariance identity, ridge-regularized direction `catPCMDirection` and Remark 23,
evaluation-half test statistic `catPCMStat`, null conditional mean-zero property, conditional
variance `catPCMCondVar`, and Assumption 21 (`CatPCMAssumption`).

## Main declarations

* `Papers.arxiv_2609_00946.catQuadForm`, `catCovMatrix`, `posSemidef_catCovMatrix`,
  `posDef_catCovMatrix`, `posDef_catCovMatrix_reducedFloorRenorm`, `condExp_catIndicatorVec_cov`
* `Papers.arxiv_2609_00946.catPCMDirection`, `posDef_catCovMatrix_add_smul_one`,
  `inner_catPCMDirection_nonneg`
* `Papers.arxiv_2609_00946.catPCMStat`, `condExp_inner_residual_eq_zero`,
  `catPCMCondVar`, `CatPCMAssumption`, `catPCMAssumption_nontrivial_witness`

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Appendix D (`\label{app:catpcm}`, L1336–1385,
  L1412–1415): Eqs. (21)–(22) (`eq:catpcm:direction`, `eq:catpcm:stat`), Assumption 21
  (`ass:catpcm`), and Remark 23 (`rem:catpcm:ridge`).

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_00946


/-! ### 1. Reduced Categorical Covariance Matrix (`L1339–1356`) -/

section CatCovMatrix

/-- Quadratic form `vᵀ M v = ⟪v, M v⟫` on `EuclideanSpace ℝ (Fin K)`. -/
@[expose] noncomputable def catQuadForm {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) : ℝ := inner ℝ v (Matrix.toEuclideanLin M v)

/-- Unfolding equation for `catQuadForm`. -/
lemma catQuadForm_apply {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) :
    catQuadForm M v = inner ℝ v (Matrix.toEuclideanLin M v) := rfl

/-- Bridge between `catQuadForm` and raw matrix-vector dot products. -/
@[simp] lemma catQuadForm_eq_dotProduct {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) : catQuadForm M v = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp only [catQuadForm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.ofLp_toLpLin]; exact dotProduct_comm _ _

lemma catQuadForm_nonneg_of_posSemidef {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin K)) : 0 ≤ catQuadForm M v := by
  rw [catQuadForm_eq_dotProduct]; simpa using hM.dotProduct_mulVec_nonneg v.ofLp

lemma catQuadForm_pos_of_posDef {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosDef) {v : EuclideanSpace ℝ (Fin K)} (hv : v ≠ 0) : 0 < catQuadForm M v := by
  rw [catQuadForm_eq_dotProduct]
  simpa using hM.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

lemma catQuadForm_smul_right {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (κ : ℝ)
    (v : EuclideanSpace ℝ (Fin K)) : catQuadForm M (κ • v) = κ ^ 2 * catQuadForm M v := by
  simp only [catQuadForm_eq_dotProduct, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]; ring

/-- Reduced categorical covariance matrix $\Sigma(g) = \mathrm{diag}\{g\} - g g^\top$
(`cit_for_llms.tex` L1345). -/
@[expose] noncomputable def catCovMatrix {K : ℕ} (g : EuclideanSpace ℝ (Fin K)) :
    Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal g.ofLp - Matrix.vecMulVec g.ofLp g.ofLp

lemma catCovMatrix_apply {K : ℕ} (g : EuclideanSpace ℝ (Fin K)) (j k : Fin K) :
    catCovMatrix g j k = (if j = k then g j else 0) - g j * g k := by
  simp [catCovMatrix, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

lemma isSymm_catCovMatrix {K : ℕ} (g : EuclideanSpace ℝ (Fin K)) : (catCovMatrix g).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, catCovMatrix_apply]
  by_cases hjk : j = k
  · subst hjk; ring
  · simp [hjk, ne_comm.mp hjk, mul_comm]

lemma isHermitian_catCovMatrix {K : ℕ} (g : EuclideanSpace ℝ (Fin K)) :
    (catCovMatrix g).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_catCovMatrix g

/-- Exact variance-decomposition identity for `catCovMatrix g`. -/
theorem catQuadForm_catCovMatrix {K : ℕ} (g v : EuclideanSpace ℝ (Fin K)) :
    catQuadForm (catCovMatrix g) v =
      (∑ k : Fin K, g k * (v k - ∑ j : Fin K, g j * v j) ^ 2) +
        (1 - ∑ k : Fin K, g k) * (∑ k : Fin K, g k * v k) ^ 2 := by
  set S : ℝ := ∑ k : Fin K, g k * v k
  have h_lhs : catQuadForm (catCovMatrix g) v = (∑ k : Fin K, g k * v k ^ 2) - S ^ 2 := by
    rw [catQuadForm_eq_dotProduct]
    simp only [catCovMatrix, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply]
    have h_inner : ∀ i : Fin K,
        (∑ j : Fin K, ((if i = j then g.ofLp i else 0) - g.ofLp i * g.ofLp j) * v.ofLp j) =
          g i * v i - g i * S := fun i ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      rw [show (∑ j : Fin K, if i = j then g.ofLp i * v.ofLp j else 0) = g i * v i by simp,
        show (∑ j : Fin K, g.ofLp i * g.ofLp j * v.ofLp j) = g i * S by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; ring]
    calc ∑ i : Fin K, v.ofLp i *
            (∑ j : Fin K, ((if i = j then g.ofLp i else 0) - g.ofLp i * g.ofLp j) * v.ofLp j)
        = ∑ i : Fin K, (g i * v i ^ 2 - (g i * v i) * S) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [h_inner i]; change v i * (g i * v i - g i * S) = _; ring
      _ = (∑ i : Fin K, g i * v i ^ 2) - S ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have h_rhs : (∑ k : Fin K, g k * (v k - S) ^ 2) + (1 - ∑ k : Fin K, g k) * S ^ 2 =
      (∑ k : Fin K, g k * v k ^ 2) - S ^ 2 := by
    have h1 : ∀ k : Fin K, g k * (v k - S) ^ 2 =
        g k * v k ^ 2 - 2 * ((g k * v k) * S) + g k * S ^ 2 := fun _ ↦ by ring
    simp_rw [h1]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ x : Fin K, 2 * (g x * v x * S) = 2 * (S * S) by
      rw [show (fun x : Fin K ↦ 2 * (g x * v x * S)) = fun x ↦ (g x * v x) * (2 * S) by
        ext; ring, ← Finset.sum_mul]; ring]; ring
  rw [h_lhs, h_rhs]

theorem posSemidef_catCovMatrix {K : ℕ} {g : EuclideanSpace ℝ (Fin K)}
    (hg_nonneg : ∀ k : Fin K, 0 ≤ g k) (hg_sum : ∑ k : Fin K, g k ≤ 1) :
    (catCovMatrix g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_catCovMatrix g) fun x ↦ ?_
  have hq : 0 ≤ catQuadForm (catCovMatrix g) (WithLp.toLp 2 x) := by
    rw [catQuadForm_catCovMatrix]
    exact add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hg_nonneg k) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hg_sum) (sq_nonneg _))
  simpa only [catQuadForm_eq_dotProduct, star_trivial] using hq

/-- **Uniform lower quadratic-form bound** (`L1355`, `ass:catpcm`(c) `L1377–1382`):
`catQuadForm (catCovMatrix g) v ≥ (ε / (2 * (K + 1))) * ‖v‖ ^ 2` when all class probs `≥ ε`. -/
theorem catQuadForm_catCovMatrix_ge {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {ε : ℝ}
    (hε : 0 < ε) (hg_low : ∀ k : Fin K, ε ≤ g k) (hg_base : ε ≤ 1 - ∑ k : Fin K, g k)
    (v : EuclideanSpace ℝ (Fin K)) :
    (ε / (2 * ((K : ℝ) + 1))) * ‖v‖ ^ 2 ≤ catQuadForm (catCovMatrix g) v := by
  set S : ℝ := ∑ k : Fin K, g k * v k
  have h_sum_v : ‖v‖ ^ 2 ≤ 2 * ((K : ℝ) + 1) * ((∑ k : Fin K, (v k - S) ^ 2) + S ^ 2) := by
    rw [show ‖v‖ ^ 2 = ∑ k : Fin K, v k ^ 2 by simp [EuclideanSpace.norm_sq_eq, sq_abs]]
    have h1 : ∑ k : Fin K, v k ^ 2 ≤
        2 * (∑ k : Fin K, (v k - S) ^ 2) + 2 * (K : ℝ) * S ^ 2 := by
      calc ∑ k : Fin K, v k ^ 2
          ≤ ∑ k : Fin K, (2 * (v k - S) ^ 2 + 2 * S ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (v k - 2 * S)]
        _ = 2 * (∑ k : Fin K, (v k - S) ^ 2) + 2 * (K : ℝ) * S ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    nlinarith [Nat.cast_nonneg (α := ℝ) K,
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg (v k - S), sq_nonneg S]
  have h_quad_ge : ε * ((∑ k : Fin K, (v k - S) ^ 2) + S ^ 2) ≤
      catQuadForm (catCovMatrix g) v := by
    rw [catQuadForm_catCovMatrix]
    have h1 : ε * (∑ k : Fin K, (v k - S) ^ 2) ≤ ∑ k : Fin K, g k * (v k - S) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hg_low k) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hg_base (sq_nonneg S)]
  have hdenom : 0 < 2 * ((K : ℝ) + 1) := by positivity
  calc (ε / (2 * ((K : ℝ) + 1))) * ‖v‖ ^ 2
      ≤ (ε / (2 * ((K : ℝ) + 1))) *
          (2 * ((K : ℝ) + 1) * ((∑ k : Fin K, (v k - S) ^ 2) + S ^ 2)) :=
        mul_le_mul_of_nonneg_left h_sum_v (div_nonneg hε.le hdenom.le)
    _ = ε * ((∑ k : Fin K, (v k - S) ^ 2) + S ^ 2) := by field_simp [hdenom.ne']
    _ ≤ catQuadForm (catCovMatrix g) v := h_quad_ge

theorem posSemidef_catCovMatrix_sub_smul_one {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {ε : ℝ}
    (hε : 0 < ε) (hg_low : ∀ k : Fin K, ε ≤ g k) (hg_base : ε ≤ 1 - ∑ k : Fin K, g k) :
    (catCovMatrix g - (ε / (2 * ((K : ℝ) + 1))) • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef := by
  set c₀ : ℝ := ε / (2 * ((K : ℝ) + 1))
  have hherm : (catCovMatrix g - c₀ • (1 : Matrix (Fin K) (Fin K) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, (isSymm_catCovMatrix g).eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin K))‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hbound := catQuadForm_catCovMatrix_ge hε hg_low hg_base (WithLp.toLp 2 x)
  rw [catQuadForm_eq_dotProduct] at hbound
  have hdot : star x ⬝ᵥ ((catCovMatrix g - c₀ • (1 : Matrix (Fin K) (Fin K) ℝ)) *ᵥ x) =
      x ⬝ᵥ (catCovMatrix g *ᵥ x) - c₀ * (x ⬝ᵥ x) := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  rw [hdot, ← hnorm]; linarith

theorem posDef_catCovMatrix {K : ℕ} {g : EuclideanSpace ℝ (Fin K)}
    (hg_pos : ∀ k : Fin K, 0 < g k) (hg_sum : ∑ k : Fin K, g k < 1) :
    (catCovMatrix g).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_catCovMatrix g) fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have h_base : 0 < 1 - ∑ k : Fin K, g k := sub_pos.mpr hg_sum
  let f : Fin (K + 1) → ℝ := Fin.cases (1 - ∑ k : Fin K, g k) (fun k ↦ g k)
  let ε : ℝ := min (1 - ∑ k : Fin K, g k) (Finset.inf' Finset.univ Finset.univ_nonempty f)
  have hε_pos : 0 < ε := lt_min h_base ((Finset.lt_inf'_iff _).mpr fun y _ ↦ by
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨k, rfl⟩
    · exact h_base
    · exact hg_pos k)
  have hbound := catQuadForm_catCovMatrix_ge hε_pos
    (fun k ↦ (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ k.succ)))
    (min_le_left _ _) v
  rw [catQuadForm_eq_dotProduct] at hbound
  have hpos : 0 < (ε / (2 * ((K : ℝ) + 1))) * ‖v‖ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  simpa only [star_trivial] using lt_of_lt_of_le hpos hbound

/-- Probability vector flooring at `ε` and renormalization (`cit_for_llms.tex` L1355). -/
@[expose] noncomputable def floorRenormProb {K : ℕ} (ε : ℝ) (p : Fin (K + 1) → ℝ)
    (y : Fin (K + 1)) : ℝ := max ε (p y) / ∑ z : Fin (K + 1), max ε (p z)

/-- Reduced `K`-vector obtained from `floorRenormProb ε` by dropping baseline `0` (`L1355`). -/
@[expose] noncomputable def reducedFloorRenorm {K : ℕ} (ε : ℝ) (p : Fin (K + 1) → ℝ) :
    EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun k : Fin K ↦ floorRenormProb ε p k.succ

lemma floorRenormProb_pos {K : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin (K + 1) → ℝ) (y : Fin (K + 1)) :
    0 < floorRenormProb ε p y :=
  div_pos (lt_of_lt_of_le hε (le_max_left _ _))
    (Finset.sum_pos (fun _ _ ↦ lt_of_lt_of_le hε (le_max_left _ _)) Finset.univ_nonempty)

lemma sum_floorRenormProb {K : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin (K + 1) → ℝ) :
    ∑ y : Fin (K + 1), floorRenormProb ε p y = 1 := by
  have hden : (∑ z : Fin (K + 1), max ε (p z)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ lt_of_lt_of_le hε (le_max_left _ _)) Finset.univ_nonempty).ne'
  simp only [floorRenormProb, ← Finset.sum_div]; exact div_self hden

lemma reducedFloorRenorm_pos {K : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin (K + 1) → ℝ) (k : Fin K) :
    0 < reducedFloorRenorm ε p k := floorRenormProb_pos hε p k.succ

lemma sum_reducedFloorRenorm_lt_one {K : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, reducedFloorRenorm ε p k < 1 := by
  have hsum := sum_floorRenormProb hε p; rw [Fin.sum_univ_succ] at hsum
  have h0 : 0 < floorRenormProb ε p 0 := floorRenormProb_pos hε p 0
  linarith [show (∑ k : Fin K, reducedFloorRenorm ε p k) =
    ∑ k : Fin K, floorRenormProb ε p k.succ from rfl]

/-- Flooring all `(K + 1)` probabilities at `ε > 0` and renormalizing guarantees
`catCovMatrix (reducedFloorRenorm ε p)` is positive definite (`L1355`). -/
theorem posDef_catCovMatrix_reducedFloorRenorm {K : ℕ} {ε : ℝ} (hε : 0 < ε)
    (p : Fin (K + 1) → ℝ) : (catCovMatrix (reducedFloorRenorm ε p)).PosDef :=
  posDef_catCovMatrix (reducedFloorRenorm_pos hε p) (sum_reducedFloorRenorm_lt_one hε p)

private lemma integrable_mul_of_ae_bdd_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfb : ∀ᵐ ω ∂μ, |f ω| ≤ 1) (hgb : ∀ᵐ ω ∂μ, |g ω| ≤ 1) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (hf.mul hg) ?_
  filter_upwards [hfb, hgb] with ω h1 h2
  rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (f ω), abs_nonneg (g ω)]

/-- **Population conditional covariance identity (`L1345`)**: for a categorical outcome
`Y : Ω → Fin (K + 1)` with reduced indicator `Ỹ = catIndicatorVec K ∘ Y` and conditional mean
`g = μ[Ỹ | m]`, the conditional covariance matrix satisfies
`𝔼[(Ỹ_j - g_j)(Ỹ_k - g_k) | m] = (diag{g} - g gᵀ)_{j,k}` almost everywhere. -/
theorem condExp_catIndicatorVec_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {K : ℕ} {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (j k : Fin K) :
    μ[fun ω ↦
        (catIndicatorVec K (Y ω) j - μ[fun ω' ↦ catIndicatorVec K (Y ω') | m] ω j) *
          (catIndicatorVec K (Y ω) k - μ[fun ω' ↦ catIndicatorVec K (Y ω') | m] ω k) | m]
      =ᵐ[μ] fun ω ↦ catCovMatrix (μ[fun ω' ↦ catIndicatorVec K (Y ω') | m] ω) j k := by
  let Yt : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ catIndicatorVec K (Y ω)
  let g : Ω → EuclideanSpace ℝ (Fin K) := μ[Yt | m]
  have hYt_int : Integrable Yt μ := @integrable_catIndicatorVec_comp Ω mΩ μ _ K Y hY
  have hg_coord_sm : ∀ i : Fin K, StronglyMeasurable[m] (fun ω ↦ g ω i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin K) →L[ℝ]
      ℝ).continuous.comp_stronglyMeasurable stronglyMeasurable_condExp
  have hg_coord_ae : ∀ i : Fin K, (fun ω ↦ g ω i) =ᵐ[μ] μ[fun ω ↦ Yt ω i | m] := fun i ↦
    ContinuousLinearMap.comp_condExp_comm (m := m) hYt_int
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)
  have hYt_coord_bdd : ∀ i : Fin K, ∀ ω, |Yt ω i| ≤ 1 := fun i ω ↦ by
    simp only [Yt, catIndicatorVec_apply]; split_ifs <;> norm_num
  have hYt_coord_int : ∀ i : Fin K, Integrable (fun ω ↦ Yt ω i) μ := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).integrable_comp hYt_int
  have hg_coord_bdd : ∀ i : Fin K, ∀ᵐ ω ∂μ, |g ω i| ≤ 1 := fun i ↦ by
    have hbdd := ae_bdd_abs_condExp_of_ae_bdd_abs (m := m) (m0 := mΩ) (μ := μ) (R := (1 : ℝ))
      (f := fun ω ↦ Yt ω i) (Eventually.of_forall (hYt_coord_bdd i))
    filter_upwards [hg_coord_ae i, hbdd] with ω hω1 hω2; rwa [hω1]
  have h_prod_YY_eq : (fun ω ↦ Yt ω j * Yt ω k) = if j = k then (fun ω ↦ Yt ω j) else 0 := by
    ext ω; by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, Yt, catIndicatorVec_apply]; split_ifs <;> ring
    · simp only [hjk, ↓reduceIte, Pi.zero_apply, Yt, catIndicatorVec_apply]
      by_cases h1 : Y ω = j.succ
      · simp [h1, Fin.succ_inj.ne.mpr hjk]
      · simp [h1]
  have h_int_YY : Integrable (fun ω ↦ Yt ω j * Yt ω k) μ := by
    rw [h_prod_YY_eq]; split_ifs
    · exact hYt_coord_int j
    · exact integrable_zero Ω ℝ μ
  have h_int_Yg : Integrable (fun ω ↦ Yt ω j * g ω k) μ :=
    integrable_mul_of_ae_bdd_one (hYt_coord_int j).aestronglyMeasurable
      ((hg_coord_sm k).mono hm).aestronglyMeasurable
      (Eventually.of_forall (hYt_coord_bdd j)) (hg_coord_bdd k)
  have h_int_gY : Integrable (fun ω ↦ g ω j * Yt ω k) μ :=
    integrable_mul_of_ae_bdd_one ((hg_coord_sm j).mono hm).aestronglyMeasurable
      (hYt_coord_int k).aestronglyMeasurable
      (hg_coord_bdd j) (Eventually.of_forall (hYt_coord_bdd k))
  have h_int_gg : Integrable (fun ω ↦ g ω j * g ω k) μ :=
    integrable_mul_of_ae_bdd_one ((hg_coord_sm j).mono hm).aestronglyMeasurable
      ((hg_coord_sm k).mono hm).aestronglyMeasurable (hg_coord_bdd j) (hg_coord_bdd k)
  have h_ce_YY : μ[fun ω ↦ Yt ω j * Yt ω k | m] =ᵐ[μ] fun ω ↦ if j = k then g ω j else 0 := by
    rw [h_prod_YY_eq]; split_ifs with hjk
    · exact (hg_coord_ae j).symm
    · rw [condExp_zero]; rfl
  have h_ce_Yg : μ[fun ω ↦ Yt ω j * g ω k | m] =ᵐ[μ] fun ω ↦ g ω j * g ω k := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (mΩ := mΩ) (hg_coord_sm k) h_int_Yg
      (hYt_coord_int j), hg_coord_ae j] with ω hω1 hω2
    have h1 : μ[fun ω' ↦ Yt ω' j * g ω' k | m] ω = μ[fun ω' ↦ Yt ω' j | m] ω * g ω k := hω1
    rw [h1, ← hω2]
  have h_ce_gY : μ[fun ω ↦ g ω j * Yt ω k | m] =ᵐ[μ] fun ω ↦ g ω j * g ω k := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (mΩ := mΩ) (hg_coord_sm j) h_int_gY
      (hYt_coord_int k), hg_coord_ae k] with ω hω1 hω2
    have h1 : μ[fun ω' ↦ g ω' j * Yt ω' k | m] ω = g ω j * μ[fun ω' ↦ Yt ω' k | m] ω := hω1
    rw [h1, ← hω2]
  have h_ce_gg : μ[fun ω ↦ g ω j * g ω k | m] = fun ω ↦ g ω j * g ω k :=
    condExp_of_stronglyMeasurable (m₀ := mΩ) hm ((hg_coord_sm j).mul (hg_coord_sm k)) h_int_gg
  rw [show (fun ω ↦ (Yt ω j - g ω j) * (Yt ω k - g ω k)) =
      (fun ω ↦ Yt ω j * Yt ω k) - (fun ω ↦ Yt ω j * g ω k) -
        (fun ω ↦ g ω j * Yt ω k) + (fun ω ↦ g ω j * g ω k) by
      ext ω; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  filter_upwards [condExp_add ((h_int_YY.sub h_int_Yg).sub h_int_gY) h_int_gg m,
    condExp_sub (h_int_YY.sub h_int_Yg) h_int_gY m, condExp_sub h_int_YY h_int_Yg m,
    h_ce_YY, h_ce_Yg, h_ce_gY] with ω h1 h2 h3 h4 h5 h6
  simp only [Pi.add_apply, Pi.sub_apply, h_ce_gg] at h1 h2 h3 ⊢
  rw [h1, h2, h3, h4, h5, h6, catCovMatrix_apply]; ring

/-- The conditional covariance matrix `catCovMatrix (μ[catIndicatorVec K ∘ Y | m])` is almost
everywhere positive semidefinite. -/
theorem ae_posSemidef_catCovMatrix_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    {K : ℕ} {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    ∀ᵐ ω ∂μ, (catCovMatrix (μ[fun ω' ↦ catIndicatorVec K (Y ω') | m] ω)).PosSemidef := by
  let Yt : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ catIndicatorVec K (Y ω)
  let g : Ω → EuclideanSpace ℝ (Fin K) := μ[Yt | m]
  have hYt_int : Integrable Yt μ := @integrable_catIndicatorVec_comp Ω mΩ μ _ K Y hY
  have hg_coord_ae : ∀ k : Fin K, (fun ω ↦ g ω k) =ᵐ[μ] μ[fun ω ↦ Yt ω k | m] := fun k ↦
    ContinuousLinearMap.comp_condExp_comm (m := m) hYt_int
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)
  have h_nonneg_k : ∀ k : Fin K, ∀ᵐ ω ∂μ, 0 ≤ g ω k := fun k ↦ by
    have h0 : 0 ≤ᵐ[μ] μ[fun ω ↦ Yt ω k | m] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.zero_apply, Yt]; rw [catIndicatorVec_apply]; split_ifs <;> norm_num)
    filter_upwards [hg_coord_ae k, h0] with ω h1 h2; rwa [h1]
  have h_sum_le : ∀ᵐ ω ∂μ, ∑ k : Fin K, g ω k ≤ 1 := by
    have h_int_k : ∀ k : Fin K, Integrable (fun ω ↦ Yt ω k) μ := fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).integrable_comp hYt_int
    have h_int_sum : Integrable (∑ k : Fin K, fun ω ↦ Yt ω k) μ := by
      rw [show (∑ k : Fin K, fun ω ↦ Yt ω k) = fun ω ↦ ∑ k : Fin K, Yt ω k by ext ω; simp]
      exact integrable_finsetSum Finset.univ fun k _ ↦ h_int_k k
    have h_le_one : μ[∑ k : Fin K, fun ω ↦ Yt ω k | m] ≤ᵐ[μ] μ[fun _ : Ω ↦ (1 : ℝ) | m] :=
      condExp_mono h_int_sum (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ by
        simp only [Finset.sum_apply, Yt, catIndicatorVec_apply]
        rcases Fin.eq_zero_or_eq_succ (Y ω) with h0 | ⟨k₀, hk₀⟩
        · simp [h0, (Fin.succ_ne_zero _).symm]
        · rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro k _ hk; simp [hk₀, Fin.succ_inj.ne.mpr hk.symm]
          · intro hk0; exact absurd (Finset.mem_univ k₀) hk0)
    filter_upwards [ae_all_iff.mpr hg_coord_ae,
      condExp_finsetSum (μ := μ) (s := Finset.univ) (f := fun k ω ↦ Yt ω k) (fun k _ ↦ h_int_k k) m,
      h_le_one] with ω hω1 hω2 hω3
    have hsum_eq : ∑ k : Fin K, g ω k = (∑ k : Fin K, μ[fun ω' ↦ Yt ω' k | m]) ω := by
      simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ hω1 k
    rw [hsum_eq, ← hω2]; simpa only [condExp_const hm (1 : ℝ)] using hω3
  filter_upwards [ae_all_iff.mpr h_nonneg_k, h_sum_le] with ω h1 h2
  exact posSemidef_catCovMatrix h1 h2

end CatCovMatrix

/-! ### 2. Ridge-Regularized Direction & Remark 23 (`eq:catpcm:direction`, `rem:catpcm:ridge`) -/

section RidgeDirection

/-- Ridge-regularized direction $\hat{f}(x,z) = (\hat{\Sigma}(x,z) + \hat{c} I_K)^{-1} \hat{h}(x,z)$
(Eq. (21), `eq:catpcm:direction`, `cit_for_llms.tex` L1352–1354). -/
@[expose] noncomputable def catPCMDirection {K : ℕ} (g h : EuclideanSpace ℝ (Fin K)) (c : ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  Matrix.toEuclideanLin (catCovMatrix g + c • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ h

/-- `catCovMatrix g + c • I_K` is positive definite for PSD `catCovMatrix g` and `c > 0`. -/
theorem posDef_catCovMatrix_add_smul_one {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {c : ℝ}
    (hpsd : (catCovMatrix g).PosSemidef) (hc : 0 < c) :
    (catCovMatrix g + c • (1 : Matrix (Fin K) (Fin K) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hpsd (Matrix.PosDef.one.smul hc)

theorem isUnit_catCovMatrix_add_smul_one {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {c : ℝ}
    (hpsd : (catCovMatrix g).PosSemidef) (hc : 0 < c) :
    IsUnit (catCovMatrix g + c • (1 : Matrix (Fin K) (Fin K) ℝ)) :=
  (posDef_catCovMatrix_add_smul_one hpsd hc).isUnit

theorem posDef_catCovMatrix_add_smul_one_of_prob {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {c : ℝ}
    (hg_nonneg : ∀ k : Fin K, 0 ≤ g k) (hg_sum : ∑ k : Fin K, g k ≤ 1) (hc : 0 < c) :
    (catCovMatrix g + c • (1 : Matrix (Fin K) (Fin K) ℝ)).PosDef :=
  posDef_catCovMatrix_add_smul_one (posSemidef_catCovMatrix hg_nonneg hg_sum) hc

/-- **Remark 23 (`rem:catpcm:ridge`, L1414–1415)**: $\langle \hat{h}, \hat{f} \rangle \ge 0$. -/
theorem inner_catPCMDirection_nonneg {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {c : ℝ}
    (hpsd : (catCovMatrix g).PosSemidef) (hc : 0 < c) (h : EuclideanSpace ℝ (Fin K)) :
    0 ≤ inner ℝ h (catPCMDirection g h c) :=
  catQuadForm_nonneg_of_posSemidef (posDef_catCovMatrix_add_smul_one hpsd hc).inv.posSemidef h

/-- Strict positivity characterization of Remark 23: `0 < ⟪h, catPCMDirection g h c⟫ ↔ h ≠ 0`. -/
theorem inner_catPCMDirection_pos_iff {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {c : ℝ}
    (hpsd : (catCovMatrix g).PosSemidef) (hc : 0 < c) (h : EuclideanSpace ℝ (Fin K)) :
    0 < inner ℝ h (catPCMDirection g h c) ↔ h ≠ 0 :=
  ⟨fun hpos h0 ↦ by subst h0; simp at hpos,
    fun hne ↦ catQuadForm_pos_of_posDef (posDef_catCovMatrix_add_smul_one hpsd hc).inv hne⟩

theorem inner_catPCMDirection_nonneg_of_prob {K : ℕ} {g : EuclideanSpace ℝ (Fin K)} {c : ℝ}
    (hg_nonneg : ∀ k : Fin K, 0 ≤ g k) (hg_sum : ∑ k : Fin K, g k ≤ 1) (hc : 0 < c)
    (h : EuclideanSpace ℝ (Fin K)) : 0 ≤ inner ℝ h (catPCMDirection g h c) :=
  inner_catPCMDirection_nonneg (posSemidef_catCovMatrix hg_nonneg hg_sum) hc h

end RidgeDirection

/-! ### 3. Categorical PCM Test Statistic, Null Mean-Zero, & Assumption 21 (`L1361–1384`) -/

section TestStatAndAssumption

/-- Evaluation-half score $\ell_i = \langle \hat{r}^Y_i, \hat{r}^f_i \rangle$
(Eq. (22), `eq:catpcm:stat`). -/
@[expose] noncomputable def catPCMScores {n₂ K : ℕ}
    (rY rf : Fin n₂ → EuclideanSpace ℝ (Fin K)) (i : Fin n₂) : ℝ := inner ℝ (rY i) (rf i)

/-- Evaluation-half mean score $\bar{\ell}$ (Eq. (22), `eq:catpcm:stat`, L1364). -/
@[expose] noncomputable def catPCMMean {n₂ K : ℕ} (rY rf : Fin n₂ → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (n₂ : ℝ)⁻¹ * ∑ i : Fin n₂, catPCMScores rY rf i

/-- Evaluation-half empirical variance $\hat{\sigma}_\ell^2$ (Eq. (22), `eq:catpcm:stat`, L1365). -/
@[expose] noncomputable def catPCMVar {n₂ K : ℕ} (rY rf : Fin n₂ → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (n₂ : ℝ)⁻¹ * ∑ i : Fin n₂, (catPCMScores rY rf i - catPCMMean rY rf) ^ 2

/-- Categorical PCM test statistic $T = \sqrt{n_2}\,\bar{\ell}/\hat{\sigma}_\ell$
(Eq. (22), `L1362`). -/
@[expose] noncomputable def catPCMStat {n₂ K : ℕ} (rY rf : Fin n₂ → EuclideanSpace ℝ (Fin K)) : ℝ :=
  Real.sqrt n₂ * catPCMMean rY rf / Real.sqrt (catPCMVar rY rf)

lemma catPCMVar_nonneg {n₂ K : ℕ} (rY rf : Fin n₂ → EuclideanSpace ℝ (Fin K)) :
    0 ≤ catPCMVar rY rf :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n₂)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Null conditional mean-zero property (`L1373`, `L1425`)**: if
`ε : Ω → EuclideanSpace ℝ (Fin K)` satisfies `P[ε | m] =ᵐ[P] 0` and
`ξ : Ω → EuclideanSpace ℝ (Fin K)` is `m`-strongly measurable with coordinate products
`ε · k * ξ · k` integrable, then `P[fun ω ↦ ⟪ε ω, ξ ω⟫ | m] =ᵐ[P] 0`. -/
theorem condExp_inner_eq_zero_of_condExp_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {K : ℕ} {m : MeasurableSpace Ω}
    {ε ξ : Ω → EuclideanSpace ℝ (Fin K)}
    (hε_int : Integrable ε P) (hε_ce : P[ε | m] =ᵐ[P] 0)
    (hξ_sm : StronglyMeasurable[m] ξ)
    (hprod_int : ∀ k : Fin K, Integrable (fun ω ↦ ε ω k * ξ ω k) P) :
    P[fun ω ↦ inner ℝ (ε ω) (ξ ω) | m] =ᵐ[P] 0 := by
  have hε_k_int : ∀ k : Fin K, Integrable (fun ω ↦ ε ω k) P := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).integrable_comp hε_int
  have hξ_k_sm : ∀ k : Fin K, StronglyMeasurable[m] (fun ω ↦ ξ ω k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ]
      ℝ).continuous.comp_stronglyMeasurable hξ_sm
  have hε_k_ce : ∀ k : Fin K, P[fun ω ↦ ε ω k | m] =ᵐ[P] 0 := fun k ↦ by
    filter_upwards [ContinuousLinearMap.comp_condExp_comm (m := m) hε_int
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ), hε_ce] with ω hω1 hω2
    change (EuclideanSpace.proj (𝕜 := ℝ) k) (P[ε | m] ω) =
      P[fun ω' ↦ (ε ω').ofLp k | m] ω at hω1
    simp only [Pi.zero_apply] at hω2 ⊢; rw [← hω1, hω2, map_zero]
  have h_term_ce : ∀ k : Fin K, P[fun ω ↦ ε ω k * ξ ω k | m] =ᵐ[P] 0 := fun k ↦ by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (mΩ := mΩ) (hξ_k_sm k) (hprod_int k)
      (hε_k_int k), hε_k_ce k] with ω hω1 hω2
    have h1 : P[fun ω' ↦ ε ω' k * ξ ω' k | m] ω = P[fun ω' ↦ ε ω' k | m] ω * ξ ω k := hω1
    simp only [Pi.zero_apply] at hω2 ⊢; rw [h1, hω2, zero_mul]
  rw [show (fun ω ↦ inner ℝ (ε ω) (ξ ω)) = ∑ k : Fin K, fun ω ↦ ε ω k * ξ ω k by
    ext ω; simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  filter_upwards [condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun k ω ↦ ε ω k * ξ ω k) (fun k _ ↦ hprod_int k) m,
    ae_all_iff.mpr h_term_ce] with ω hω1 hω2
  simp only [Pi.zero_apply]; rw [hω1]; simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ hω2 k

/-- Specialized null conditional mean-zero property for categorical residual
`ε = catIndicatorVec K ∘ Y - P[catIndicatorVec K ∘ Y | m]` (`L1373`, `L1425`): because `ε` is
bounded almost surely, integrability of `ξ` alone implies `P[fun ω ↦ ⟪ε ω, ξ ω⟫ | m] =ᵐ[P] 0`. -/
theorem condExp_inner_residual_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {K : ℕ} {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ξ : Ω → EuclideanSpace ℝ (Fin K)}
    (hξ_sm : StronglyMeasurable[m] ξ) (hξ_int : Integrable ξ P) :
    P[fun ω ↦
        inner ℝ (catIndicatorVec K (Y ω) - P[fun ω' ↦ catIndicatorVec K (Y ω') | m] ω)
          (ξ ω) | m] =ᵐ[P] 0 := by
  let Yt : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ catIndicatorVec K (Y ω)
  let g : Ω → EuclideanSpace ℝ (Fin K) := P[Yt | m]
  let ε : Ω → EuclideanSpace ℝ (Fin K) := Yt - g
  have hYt_int : Integrable Yt P := @integrable_catIndicatorVec_comp Ω mΩ P _ K Y hY
  have hg_int : Integrable g P := integrable_condExp
  have hε_int : Integrable ε P := hYt_int.sub hg_int
  have hε_ce : P[ε | m] =ᵐ[P] 0 := by
    have hg_ce : P[g | m] = g :=
      condExp_of_stronglyMeasurable (m₀ := mΩ) hm stronglyMeasurable_condExp hg_int
    filter_upwards [condExp_sub hYt_int hg_int m] with ω hω
    simp only [ε, Pi.sub_apply, Pi.zero_apply] at hω ⊢; rw [hω, hg_ce, sub_self]
  have hε_coord_bdd : ∀ k : Fin K, ∀ᵐ ω ∂P, |ε ω k| ≤ 2 := fun k ↦ by
    have hg_k_ae : (fun ω ↦ g ω k) =ᵐ[P] P[fun ω ↦ Yt ω k | m] :=
      ContinuousLinearMap.comp_condExp_comm (m := m) hYt_int
        (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)
    filter_upwards [hg_k_ae,
      ae_bdd_abs_condExp_of_ae_bdd_abs (m := m) (m0 := mΩ) (μ := P) (R := (1 : ℝ))
        (f := fun ω ↦ Yt ω k) (Eventually.of_forall fun ω ↦ by
          simp only [Yt, catIndicatorVec_apply]; split_ifs <;> norm_num)] with ω hω1 hω2
    have hg1 : |g ω k| ≤ 1 := by rwa [hω1]
    have hYt_k : |Yt ω k| ≤ 1 := by simp only [Yt, catIndicatorVec_apply]; split_ifs <;> norm_num
    change |Yt ω k - g ω k| ≤ 2; exact (abs_sub _ _).trans (by linarith)
  have hprod_int : ∀ k : Fin K, Integrable (fun ω ↦ ε ω k * ξ ω k) P := fun k ↦ by
    have hξ_k_int : Integrable (fun ω ↦ ξ ω k) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).integrable_comp hξ_int
    refine Integrable.mono' (hξ_k_int.norm.const_mul 2)
      (((EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).integrable_comp
        hε_int).aestronglyMeasurable.mul hξ_k_int.aestronglyMeasurable) ?_
    filter_upwards [hε_coord_bdd k] with ω hω
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
  exact condExp_inner_eq_zero_of_condExp_eq_zero hε_int hε_ce hξ_sm hprod_int

/-- Unconditional expectation of `⟪Ỹ - P[Ỹ | m], ξ⟫` is zero when `ξ` is `m`-strongly
measurable and integrable (`L1373`, `L1425`). -/
theorem integral_inner_residual_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P]
    {K : ℕ} {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ξ : Ω → EuclideanSpace ℝ (Fin K)}
    (hξ_sm : StronglyMeasurable[m] ξ) (hξ_int : Integrable ξ P) :
    ∫ ω, inner ℝ (catIndicatorVec K (Y ω) - P[fun ω' ↦ catIndicatorVec K (Y ω') | m] ω)
      (ξ ω) ∂P = 0 := by
  rw [← integral_condExp hm,
    integral_congr_ae (condExp_inner_residual_eq_zero hY hm hξ_sm hξ_int)]; simp

/-- Conditional variance
$\sigma^2 = \mathrm{Var}(\langle \epsilon, \hat{f}(X,Z) - m_f(Z) \rangle \mid D_1)$
from Assumption 21 (`\label{ass:catpcm}`, `cit_for_llms.tex` L1377), defined via
`ProbabilityTheory.condVar`. -/
@[expose] noncomputable def catPCMCondVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (K : ℕ) (mD₁ mXZ mZ : MeasurableSpace Ω) (Y : Ω → Fin (K + 1))
    (fHat : Ω → EuclideanSpace ℝ (Fin K)) : Ω → ℝ :=
  Var[fun ω ↦ inner ℝ (catIndicatorVec K (Y ω) -
      P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω)
    (fHat ω - P[fHat | mZ ⊔ mD₁] ω); P | mD₁]

/-- Unfolding equation for `catPCMCondVar`. -/
lemma catPCMCondVar_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (K : ℕ) (mD₁ mXZ mZ : MeasurableSpace Ω) (Y : Ω → Fin (K + 1))
    (fHat : Ω → EuclideanSpace ℝ (Fin K)) :
    catPCMCondVar P K mD₁ mXZ mZ Y fHat =
      Var[fun ω ↦ inner ℝ (catIndicatorVec K (Y ω) -
          P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω)
        (fHat ω - P[fHat | mZ ⊔ mD₁] ω); P | mD₁] := rfl

lemma stronglyMeasurable_catPCMCondVar {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (K : ℕ) (mD₁ mXZ mZ : MeasurableSpace Ω) (Y : Ω → Fin (K + 1))
    (fHat : Ω → EuclideanSpace ℝ (Fin K)) :
    StronglyMeasurable[mD₁] (catPCMCondVar P K mD₁ mXZ mZ Y fHat) :=
  stronglyMeasurable_condVar

lemma measurable_catPCMCondVar {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (K : ℕ) {mD₁ : MeasurableSpace Ω} (hmD₁ : mD₁ ≤ mΩ)
    (mXZ mZ : MeasurableSpace Ω) (Y : Ω → Fin (K + 1))
    (fHat : Ω → EuclideanSpace ℝ (Fin K)) :
    @Measurable Ω ℝ mΩ _ (catPCMCondVar P K mD₁ mXZ mZ Y fHat) :=
  (stronglyMeasurable_catPCMCondVar P K mD₁ mXZ mZ Y fHat).measurable.mono hmD₁ le_rfl

lemma catPCMCondVar_ae_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (K : ℕ) (mD₁ mXZ mZ : MeasurableSpace Ω) (Y : Ω → Fin (K + 1))
    (fHat : Ω → EuclideanSpace ℝ (Fin K)) :
    0 ≤ᵐ[P] catPCMCondVar P K mD₁ mXZ mZ Y fHat := by
  rw [catPCMCondVar_apply]
  exact condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)

private lemma memLp_catPCMInner_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    {K : ℕ} {mD₁ mXZ mZ : MeasurableSpace Ω} (hmXZ : mXZ ≤ mΩ)
    {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {fHat : Ω → EuclideanSpace ℝ (Fin K)}
    (hfHat : @Measurable Ω (EuclideanSpace ℝ (Fin K)) mΩ _ fHat)
    (h_int : Integrable[mΩ] (fun ω ↦ ‖fHat ω - P[fHat | mZ ⊔ mD₁] ω‖ ^ 2) P) :
    MemLp (fun ω ↦ inner ℝ (catIndicatorVec K (Y ω) -
      P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω)
      (fHat ω - P[fHat | mZ ⊔ mD₁] ω)) 2 P := by
  let Yt : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ catIndicatorVec K (Y ω)
  let ε : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ Yt ω - P[Yt | mXZ] ω
  let mf : Ω → EuclideanSpace ℝ (Fin K) := P[fHat | mZ ⊔ mD₁]
  have hYt_sm : StronglyMeasurable[mΩ] Yt :=
    ((measurable_catIndicatorVec K).comp hY).stronglyMeasurable
  have hg_sm : StronglyMeasurable[mΩ] P[Yt | mXZ] :=
    (stronglyMeasurable_condExp (m := mXZ) (μ := P)).mono hmXZ
  have hmf_aesm : AEStronglyMeasurable[mΩ] mf P :=
    (integrable_condExp (m := mZ ⊔ mD₁) (μ := P) (f := fHat)).aestronglyMeasurable
  have hX_aesm : AEStronglyMeasurable[mΩ] (fun ω ↦ inner ℝ (ε ω) (fHat ω - mf ω)) P :=
    (hYt_sm.sub hg_sm).aestronglyMeasurable.inner
      (hfHat.stronglyMeasurable.aestronglyMeasurable.sub hmf_aesm)
  have h_bdd : ∀ᵐ ω ∂P, ‖ε ω‖ ≤ 2 := by
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := mXZ) (m0 := mΩ) (μ := P)
      (R := (1 : ℝ)) (Eventually.of_forall fun ω ↦ norm_catIndicatorVec_le_one K (Y ω))]
      with ω hω
    exact (norm_sub_le _ _).trans (by linarith [norm_catIndicatorVec_le_one K (Y ω)])
  have h_sq_int : Integrable (fun ω ↦ inner ℝ (ε ω) (fHat ω - mf ω) ^ 2) P := by
    refine Integrable.mono' (h_int.const_mul 4) (hX_aesm.pow 2) ?_
    filter_upwards [h_bdd] with ω hω
    have habs : |inner ℝ (ε ω) (fHat ω - mf ω)| ≤ 2 * ‖fHat ω - mf ω‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (inner ℝ (ε ω) (fHat ω - mf ω))]
    nlinarith [abs_nonneg (inner ℝ (ε ω) (fHat ω - mf ω)), norm_nonneg (fHat ω - mf ω)]
  exact (memLp_two_iff_integrable_sq hX_aesm).mpr h_sq_int

/-- Almost-everywhere equality equating `catPCMCondVar` with the conditional expectation of the
centered inner-product square under square-integrability of `fHat - mf`. -/
theorem catPCMCondVar_ae_eq_condExp_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ}
    [IsFiniteMeasure P] {K : ℕ} {mD₁ mXZ mZ : MeasurableSpace Ω}
    (hmD₁ : mD₁ ≤ mΩ) (hmXZ : mXZ ≤ mΩ)
    {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {fHat : Ω → EuclideanSpace ℝ (Fin K)}
    (hfHat : @Measurable Ω (EuclideanSpace ℝ (Fin K)) mΩ _ fHat)
    (h_int : Integrable[mΩ] (fun ω ↦ ‖fHat ω - P[fHat | mZ ⊔ mD₁] ω‖ ^ 2) P) :
    let ε : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦
      catIndicatorVec K (Y ω) - P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω
    let mf : Ω → EuclideanSpace ℝ (Fin K) := P[fHat | mZ ⊔ mD₁]
    catPCMCondVar P K mD₁ mXZ mZ Y fHat =ᵐ[P]
      P[fun ω ↦ (inner ℝ (ε ω) (fHat ω - mf ω) -
          P[fun ω' ↦ inner ℝ (ε ω') (fHat ω' - mf ω') | mD₁] ω) ^ 2 | mD₁] := by
  let ε : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦
    catIndicatorVec K (Y ω) - P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω
  let mf : Ω → EuclideanSpace ℝ (Fin K) := P[fHat | mZ ⊔ mD₁]
  let X : Ω → ℝ := fun ω ↦ inner ℝ (ε ω) (fHat ω - mf ω)
  have hX_memLp : MemLp X 2 P := memLp_catPCMInner_two hmXZ hY hfHat h_int
  have h_sq_int : Integrable (fun ω ↦ (X ω - P[X | mD₁] ω) ^ 2) P :=
    (hX_memLp.sub (hX_memLp.condExp one_le_two)).integrable_sq
  have h_sq_int' : Integrable ((X - P[X | mD₁]) ^ 2) P := h_sq_int
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hmD₁
    (fun _ _ _ ↦ (integrable_condExp (m := mD₁) (μ := P)).integrableOn)
    (fun _ _ _ ↦ (integrable_condExp (m := mD₁) (μ := P)).integrableOn)
    (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condVar (m := mD₁) (μ := P)).aestronglyMeasurable
    (stronglyMeasurable_condExp (m := mD₁) (μ := P)).aestronglyMeasurable
  change ∫ ω in s, (Var[X; P | mD₁]) ω ∂P = ∫ ω in s, P[(X - P[X | mD₁]) ^ 2 | mD₁] ω ∂P
  rw [setIntegral_condVar (hm := hmD₁) h_sq_int' hs,
    setIntegral_condExp (m₀ := mΩ) hmD₁ h_sq_int' hs]; rfl

/-- Conditional variance decomposition `catPCMCondVar =ᵐ[P] P[X^2 | mD₁] - P[X | mD₁]^2`
under square-integrability of `fHat - mf`. -/
theorem catPCMCondVar_ae_eq_condExp_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsFiniteMeasure P] {K : ℕ} {mD₁ mXZ mZ : MeasurableSpace Ω}
    (hmD₁ : mD₁ ≤ mΩ) (hmXZ : mXZ ≤ mΩ)
    {Y : Ω → Fin (K + 1)} (hY : @Measurable Ω (Fin (K + 1)) mΩ _ Y)
    {fHat : Ω → EuclideanSpace ℝ (Fin K)}
    (hfHat : @Measurable Ω (EuclideanSpace ℝ (Fin K)) mΩ _ fHat)
    (h_int : Integrable[mΩ] (fun ω ↦ ‖fHat ω - P[fHat | mZ ⊔ mD₁] ω‖ ^ 2) P) :
    let ε : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦
      catIndicatorVec K (Y ω) - P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω
    let mf : Ω → EuclideanSpace ℝ (Fin K) := P[fHat | mZ ⊔ mD₁]
    let X : Ω → ℝ := fun ω ↦ inner ℝ (ε ω) (fHat ω - mf ω)
    catPCMCondVar P K mD₁ mXZ mZ Y fHat =ᵐ[P]
      P[fun ω ↦ (X ω) ^ 2 | mD₁] - fun ω ↦ (P[X | mD₁] ω) ^ 2 := by
  rw [catPCMCondVar_apply]
  exact condVar_ae_eq_condExp_sq_sub_sq_condExp hmD₁ (memLp_catPCMInner_two hmXZ hY hfHat h_int)

/-- **Assumption 21 (`ass:catpcm`, `cit_for_llms.tex` L1375–1378)**: regularity and nuisance-rate
conditions along a sequence of evaluation-half sample sizes `n₂ : ℕ → ℕ` on `(Ω, P)` with
training-half σ-algebra `mD₁ ≤ mΩ`, joint predictor σ-algebra `mXZ ≤ mΩ`, conditioning σ-algebra
`mZ ≤ mXZ`, categorical outcome `Y : Ω → Fin (K + 1)`, stage-`m` nuisance estimates
`fHat m`, `mYHat m`, `mfHat m`, and canonical conditional variance
`catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) > 0`:
* (a) $E_1 E_2 = o_{\mathbb{P}}(n_2^{-1})$, i.e., `n₂(m) * E₁(m) * E₂(m) → 0` in probability,
  with $m_f = \mathbb{E}[\hat{f}(X, Z) \mid Z, D_1]$ (`P[fHat m | mZ ⊔ mD₁]`);
* (b) $\sigma^{-(2+\delta)} \mathbb{E}[\lVert \hat{f}(X,Z) - m_f(Z) \rVert_2^{2+\delta} \mid D_1]
  = O_{\mathbb{P}}(1)$ for some $\delta > 0$;
* (c) $\Sigma(X,Z) - c_0 I_K \succeq 0$ almost surely for some $c_0 > 0$. -/
structure CatPCMAssumption {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (K : ℕ) (n₂ : ℕ → ℕ)
    (mD₁ mXZ mZ : MeasurableSpace Ω)
    (Y : Ω → Fin (K + 1))
    (fHat mYHat mfHat : ℕ → Ω → EuclideanSpace ℝ (Fin K)) : Prop where
  P_prob : @IsProbabilityMeasure Ω mΩ P
  K_pos : 0 < K
  mD₁_le : mD₁ ≤ mΩ
  mXZ_le : mXZ ≤ mΩ
  mZ_le : mZ ≤ mXZ
  Y_meas : @Measurable Ω (Fin (K + 1)) mΩ _ Y
  fHat_meas : ∀ m, @Measurable Ω (EuclideanSpace ℝ (Fin K)) mΩ _ (fHat m)
  mYHat_meas : ∀ m, @Measurable Ω (EuclideanSpace ℝ (Fin K)) mΩ _ (mYHat m)
  mfHat_meas : ∀ m, @Measurable Ω (EuclideanSpace ℝ (Fin K)) mΩ _ (mfHat m)
  fHat_int : ∀ m, Integrable[mΩ] (fHat m) P
  fHat_sub_mf_sq_int : ∀ m,
    Integrable[mΩ] (fun ω ↦ ‖fHat m ω - P[fHat m | mZ ⊔ mD₁] ω‖ ^ 2) P
  mYHat_sub_mY_sq_int : ∀ m,
    Integrable[mΩ]
      (fun ω ↦ ‖mYHat m ω - P[fun ω' ↦ catIndicatorVec K (Y ω') | mZ] ω‖ ^ 2) P
  mfHat_sub_mf_sq_int : ∀ m,
    Integrable[mΩ] (fun ω ↦ ‖mfHat m ω - P[fHat m | mZ ⊔ mD₁] ω‖ ^ 2) P
  σSq_pos : ∀ m, ∀ᵐ ω ∂P, 0 < catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω
  delta_pos : ∃ δ : ℝ, 0 < δ ∧
    (∀ m, Integrable[mΩ] (fun ω ↦ ‖fHat m ω - P[fHat m | mZ ⊔ mD₁] ω‖ ^ (2 + δ)) P) ∧
    @IsBigOInProbability ℕ (fun _ ↦ Ω) (fun _ ↦ mΩ) (fun _ : ℕ ↦ P)
      (fun m ω ↦ (catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω) ^ (-(2 + δ) / 2) *
        P[fun ω' ↦ ‖fHat m ω' - P[fHat m | mZ ⊔ mD₁] ω'‖ ^ (2 + δ) | mD₁] ω)
      (fun _ ↦ 1)
  nuisance_rate_oP :
    let mY : Ω → EuclideanSpace ℝ (Fin K) := P[fun ω' ↦ catIndicatorVec K (Y ω') | mZ]
    let mf : ℕ → Ω → EuclideanSpace ℝ (Fin K) := fun m ↦ P[fHat m | mZ ⊔ mD₁]
    let E₁ : ℕ → Ω → ℝ := fun m ↦ P[fun ω' ↦ ‖mYHat m ω' - mY ω'‖ ^ 2 | mD₁]
    let E₂ : ℕ → Ω → ℝ := fun m ω ↦
      (catPCMCondVar P K mD₁ mXZ mZ Y (fHat m) ω)⁻¹ *
        P[fun ω' ↦ ‖mfHat m ω' - mf m ω'‖ ^ 2 | mD₁] ω
    TendstoInMeasure P (fun m ω ↦ (n₂ m : ℝ) * (E₁ m ω * E₂ m ω)) atTop 0
  min_eigenvalue_pos : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ᵐ ω ∂P,
      (catCovMatrix (P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω) -
        c₀ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef

/-- **Boundedness of `Ỹ` simplifies Lyapunov moment condition (b) (`L1382`)**:
since `‖Ỹ - g‖ ≤ 2` almost surely, `|⟨ε, ξ⟩|^{2+δ} ≤ 2^{2+δ} ‖ξ‖^{2+δ}` almost surely, reducing
the `(2+δ)`-moment of `⟨ε, ξ⟩` to the `(2+δ)`-moment of `‖ξ‖` alone. -/
theorem catPCM_moment_bound_of_bounded_Y {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} {K : ℕ} (Y : Ω → Fin (K + 1)) {mXZ : MeasurableSpace Ω}
    (ξ : Ω → EuclideanSpace ℝ (Fin K)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P,
      |inner ℝ (catIndicatorVec K (Y ω) - P[fun ω' ↦ catIndicatorVec K (Y ω') | mXZ] ω)
        (ξ ω)| ^ (2 + δ) ≤ (2 : ℝ) ^ (2 + δ) * ‖ξ ω‖ ^ (2 + δ) := by
  let Yt : Ω → EuclideanSpace ℝ (Fin K) := fun ω ↦ catIndicatorVec K (Y ω)
  filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := mXZ) (m0 := mΩ) (μ := P) (R := (1 : ℝ))
    (Eventually.of_forall fun ω ↦ norm_catIndicatorVec_le_one K (Y ω))] with ω hω
  have hcs : |inner ℝ (Yt ω - P[Yt | mXZ] ω) (ξ ω)| ≤ 2 * ‖ξ ω‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by linarith [norm_catIndicatorVec_le_one K (Y ω)])) (norm_nonneg _))
  calc |inner ℝ (Yt ω - P[Yt | mXZ] ω) (ξ ω)| ^ (2 + δ)
      ≤ (2 * ‖ξ ω‖) ^ (2 + δ) := Real.rpow_le_rpow (abs_nonneg _) hcs (by linarith)
    _ = (2 : ℝ) ^ (2 + δ) * ‖ξ ω‖ ^ (2 + δ) := Real.mul_rpow (by norm_num) (norm_nonneg _)

/-- **Equivalence of Assumption 21(c) with bounded-away class probabilities (`L1382`)**:
for a probability vector `g` (`0 ≤ g k`, `∑ k, g k ≤ 1`), `catCovMatrix g - c₀ • I_K ⪰ 0` for
some `c₀ > 0` if and only if every class probability `g k` and the baseline probability
`1 - ∑ k, g k` are bounded away from `0` and `1`. -/
theorem catCovMatrix_lower_bound_iff_probs_bounded_away {K : ℕ} {g : EuclideanSpace ℝ (Fin K)}
    (hg_nonneg : ∀ k : Fin K, 0 ≤ g k) (hg_sum : ∑ k : Fin K, g k ≤ 1) :
    (∃ c₀ : ℝ, 0 < c₀ ∧
        (catCovMatrix g - c₀ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef) ↔
      ∃ ε : ℝ, 0 < ε ∧ (∀ k : Fin K, ε ≤ g k ∧ g k ≤ 1 - ε) ∧
        ε ≤ 1 - ∑ k : Fin K, g k ∧ ∑ k : Fin K, g k ≤ 1 - ε := by
  constructor
  · rintro ⟨c₀, hc₀, hpsd⟩
    have hdiag : ∀ k : Fin K, c₀ ≤ g k * (1 - g k) := fun k ↦ by
      have h0 := hpsd.diag_nonneg (i := k)
      simp only [Matrix.sub_apply, catCovMatrix_apply, ↓reduceIte, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_one] at h0
      linarith [show g k * (1 - g k) = g k - g k * g k by ring]
    let S : ℝ := ∑ k : Fin K, g k
    have hS_bound : c₀ * (K : ℝ) ≤ S * (1 - S) := by
      let ones : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      have hdot := hpsd.dotProduct_mulVec_nonneg ones.ofLp
      have hq : catQuadForm (catCovMatrix g) ones = S * (1 - S) := by
        rw [catQuadForm_eq_dotProduct]
        simp only [catCovMatrix, dotProduct, Matrix.mulVec, Matrix.sub_apply,
          Matrix.diagonal_apply, Matrix.vecMulVec_apply, ones]
        have h_row : ∀ i : Fin K,
            (∑ j : Fin K, ((if i = j then g.ofLp i else 0) - g.ofLp i * g.ofLp j) * 1) =
              g i * (1 - S) := fun i ↦ by
          simp only [mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [show (∑ j : Fin K, if i = j then g.ofLp i else 0) = g i by simp]
          change g i - g i * S = g i * (1 - S); ring
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [one_mul, h_row i], ← Finset.sum_mul]
      have hsub : star ones.ofLp ⬝ᵥ
          ((catCovMatrix g - c₀ • (1 : Matrix (Fin K) (Fin K) ℝ)) *ᵥ ones.ofLp) =
          catQuadForm (catCovMatrix g) ones - c₀ * (K : ℝ) := by
        rw [catQuadForm_eq_dotProduct]
        simp [dotProduct, Matrix.sub_mulVec, Matrix.smul_mulVec, ones, mul_comm]
      rw [hsub, hq] at hdot; linarith
    have hmin_le : min c₀ (1 / 2) ≤ c₀ := min_le_left _ _
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hg_nonneg k
    have h1S_nonneg : 0 ≤ 1 - S := sub_nonneg.mpr hg_sum
    have hbase_bound : min c₀ (1 / 2) ≤ 1 - S := by
      by_cases hK : K = 0
      · subst hK; simp only [S, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
        exact (min_le_right c₀ (1 / 2)).trans (by norm_num)
      · have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
        have hc₀_le : c₀ ≤ S * (1 - S) := by nlinarith
        have hS1 : S ≤ 1 := hg_sum
        exact hmin_le.trans (by nlinarith)
    refine ⟨min c₀ (1 / 2), lt_min hc₀ (by norm_num), fun k ↦ ?_, hbase_bound, by linarith⟩
    have hk_prod : c₀ ≤ g k * (1 - g k) := hdiag k
    have hk1 : g k ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hg_nonneg j) (Finset.mem_univ k)).trans hg_sum
    exact ⟨hmin_le.trans (by nlinarith [hg_nonneg k]),
      (show g k ≤ 1 - c₀ by nlinarith [show 0 ≤ 1 - g k by linarith]).trans (by linarith)⟩
  · rintro ⟨ε, hε, hk, hbase, -⟩
    exact ⟨ε / (2 * ((K : ℝ) + 1)), by positivity,
      posSemidef_catCovMatrix_sub_smul_one hε (fun k ↦ (hk k).1) hbase⟩

private lemma bool_uniform_apply (P0 : Measure Bool)
    (hP0 : P0 = (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false)
    (b : Bool) : P0 {b} = (1 / 2 : ℝ≥0∞) := by
  subst hP0
  cases b <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma bool_sum_three_prod {E : Type*} [AddCommMonoid E] (f : Bool × Bool × Bool → E) :
    ∑ ω : Bool × Bool × Bool, f ω =
      ∑ d₁ : Bool, ∑ x : Bool, ∑ y : Bool, f (d₁, x, y) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Non-vacuity witness showing `CatPCMAssumption` is jointly inhabited on a genuine
non-degenerate sample-split binary categorical product space `Ω = Bool × Bool × Bool`
representing `(d₁, x, y)` (`K = 1`, `L = 2`), with `mD₁ ≠ ⊤`,
`P[fHat 0 | mZ] ≠ᵐ[P] P[fHat 0 | mZ ⊔ mD₁]`, and `catPCMCondVar =ᵐ[P] 1 / 4`. -/
theorem catPCMAssumption_nontrivial_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      Nontrivial Ω ∧ IsProbabilityMeasure P ∧
      ∃ (mD₁ mXZ mZ : MeasurableSpace Ω) (Y : Ω → Fin 2)
        (fHat mYHat mfHat : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
        mD₁ ≠ ⊤ ∧
        ¬ (P[fHat 0 | mZ] =ᵐ[P] P[fHat 0 | mZ ⊔ mD₁]) ∧
        catPCMCondVar P 1 mD₁ mXZ mZ Y (fHat 0) =ᵐ[P] (fun _ ↦ 1 / 4) ∧
        CatPCMAssumption P 1 (fun m ↦ m + 1) mD₁ mXZ mZ Y fHat mYHat mfHat := by
  classical
  let Ω := Bool × Bool × Bool
  let P0 : Measure Bool := (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false
  have hP0_prob : IsProbabilityMeasure P0 := ⟨by
    simp only [P0, add_apply, Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.coe_add]; norm_num⟩
  let P : Measure Ω := P0.prod (P0.prod P0)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP_sing : ∀ ω : Ω, P {ω} = (1 / 8 : ℝ≥0∞) := fun ⟨d₁, x, y⟩ ↦ by
    have hs1 : ({(d₁, x, y)} : Set Ω) = ({d₁} : Set Bool) ×ˢ ({(x, y)} : Set (Bool × Bool)) := by
      ext ⟨a, b, c⟩; simp
    have hs2 : ({(x, y)} : Set (Bool × Bool)) = ({x} : Set Bool) ×ˢ ({y} : Set Bool) := by
      ext ⟨b, c⟩; simp
    rw [hs1, Measure.prod_prod, hs2, Measure.prod_prod, bool_uniform_apply P0 rfl d₁,
      bool_uniform_apply P0 rfl x, bool_uniform_apply P0 rfl y]
    rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hP_real_sing : ∀ ω : Ω, P.real {ω} = 1 / 8 := fun ω ↦ by
    rw [measureReal_def, hP_sing ω]; norm_num
  have h_ae_eq_iff : ∀ {α : Type} {f g : Ω → α}, f =ᵐ[P] g → f = g := fun {α f g} hae ↦ by
    ext ω; by_contra hne
    have hnull : P {ω} = 0 :=
      measure_mono_null (fun ω' hω' ↦ by rwa [Set.mem_singleton_iff.mp hω']) (ae_iff.mp hae)
    rw [hP_sing ω] at hnull; norm_num at hnull
  have h_fin_int : ∀ {E : Type} [NormedAddCommGroup E] (φ : Ω → E), Integrable φ P :=
    fun _ ↦ Integrable.of_finite
  have h_sing_meas : ∀ ω : Ω, MeasurableSet[Prod.instMeasurableSpace] ({ω} : Set Ω) :=
    fun ⟨a, b, c⟩ ↦ by
      rw [show ({(a, b, c)} : Set Ω) = ({a} : Set Bool) ×ˢ (({b} : Set Bool) ×ˢ ({c} : Set Bool))
        from by ext ⟨x, y, z⟩; simp]
      exact (measurableSet_singleton a).prod
        ((measurableSet_singleton b).prod (measurableSet_singleton c))
  have h_meas_all : ∀ s : Set Ω, MeasurableSet[Prod.instMeasurableSpace] s := fun s ↦ by
    have hs : s = ⋃ ω ∈ (s.toFinite.toFinset : Finset Ω), ({ω} : Set Ω) := by ext ω; simp
    rw [hs]; exact Finset.measurableSet_biUnion _ fun ω _ ↦ h_sing_meas ω
  have h_fin_meas : ∀ {E : Type} [MeasurableSpace E] (φ : Ω → E),
      Measurable[Prod.instMeasurableSpace] φ := fun φ _ _ ↦ h_meas_all _
  have h_ms_le : ∀ m : MeasurableSpace Ω, m ≤ Prod.instMeasurableSpace := fun _ s _ ↦ h_meas_all s
  have h_int_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (φ : Ω → E),
      ∫ ω, φ ω ∂P = (1 / 8 : ℝ) • ∑ d₁ : Bool, ∑ x : Bool, ∑ y : Bool, φ (d₁, x, y) := by
    intro E _ _ _ φ
    rw [integral_fintype (Integrable.of_finite (μ := P) (f := φ))]
    simp_rw [hP_real_sing]; rw [← Finset.smul_sum, bool_sum_three_prod]
  have h_setInt_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (s : Set Ω) (φ : Ω → E),
      ∫ ω in s, φ ω ∂P =
        (1 / 8 : ℝ) • ∑ d₁ : Bool, ∑ x : Bool, ∑ y : Bool,
          if (d₁, x, y) ∈ s then φ (d₁, x, y) else 0 := by
    intro E _ _ _ s φ
    rw [← integral_indicator (h_meas_all s), h_int_eq]; rfl
  let mD₁ : MeasurableSpace Ω := MeasurableSpace.comap Prod.fst inferInstance
  let mXZ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω : Ω ↦ ω.2.1) inferInstance
  let mZ : MeasurableSpace Ω := ⊥
  let Y : Ω → Fin 2 := fun ω ↦ cond ω.2.2 1 0
  let fHat : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun _ ω ↦
    WithLp.toLp 2 fun _ ↦ cond ω.2.1 (1 : ℝ) (-1) + cond ω.1 (1 : ℝ) 0
  let mYHat : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun m _ ↦
    WithLp.toLp 2 fun _ ↦ 1 / 2 + ((m : ℝ) + 1)⁻¹
  let mfHat : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun m ω ↦
    WithLp.toLp 2 fun _ ↦ cond ω.1 (1 : ℝ) 0 + ((m : ℝ) + 1)⁻¹
  have hmD₁_ne_top : mD₁ ≠ ⊤ := by
    intro htop
    have hm : MeasurableSet[mD₁] ({(true, true, true)} : Set Ω) := by rw [htop]; trivial
    rcases hm with ⟨u, -, hu⟩
    have h1 : (true, true, true) ∈ Prod.fst ⁻¹' u := by rw [hu]; simp
    have h2 : (true, false, true) ∈ ({(true, true, true)} : Set Ω) := by rw [← hu]; exact h1
    simp at h2
  have hD₁_meas : ∀ {E : Type} [MeasurableSpace E] (ψ : Bool → E),
      Measurable[mD₁] (fun ω : Ω ↦ ψ ω.1) := fun ψ ↦
    (measurable_of_countable ψ).comp (Measurable.of_comap_le le_rfl)
  have hY_meas : Measurable[Prod.instMeasurableSpace] Y := h_fin_meas Y
  have hmY_XZ : P[fun ω ↦ catIndicatorVec 1 (Y ω) | mXZ] =
      fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := by
    refine (h_ae_eq_iff (ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (h_ms_le mXZ)
      (h_fin_int _) (fun _ _ _ ↦ (h_fin_int _).integrableOn) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable)).symm
    rcases hs with ⟨u, -, rfl⟩
    rw [h_setInt_eq, h_setInt_eq]; congr 1
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    conv_rhs => rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ u
    · ext k; fin_cases k
      simp [hx, Y, catIndicatorVec_apply]
    · simp [hx]
  have hmY_Z : P[fun ω ↦ catIndicatorVec 1 (Y ω) | mZ] =
      fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := by
    rw [condExp_bot (μ := P) (fun ω ↦ catIndicatorVec 1 (Y ω))]
    have hint : ∫ ω : Ω, catIndicatorVec 1 (Y ω) ∂P = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := by
      rw [h_int_eq]; ext k; fin_cases k
      simp [Y, catIndicatorVec_apply]; norm_num
    ext ω k; fin_cases k; rw [hint]
  have hmf_Z : ∀ m, P[fHat m | mZ] = fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := fun m ↦ by
    rw [condExp_bot (μ := P) (fHat m)]
    have hint : ∫ ω : Ω, fHat m ω ∂P = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := by
      rw [h_int_eq]; ext k; fin_cases k
      simp [fHat]; norm_num
    ext ω k; fin_cases k; rw [hint]
  have hmf_ZD₁ : ∀ m, P[fHat m | mZ ⊔ mD₁] =
      fun ω ↦ WithLp.toLp 2 fun _ ↦ cond ω.1 (1 : ℝ) 0 := fun m ↦ by
    have hsup : mZ ⊔ mD₁ = mD₁ := bot_sup_eq mD₁
    rw [hsup]
    have hsm : StronglyMeasurable[mD₁] (fun ω : Ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        cond ω.1 (1 : ℝ) 0) :=
      (hD₁_meas fun d₁ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ cond d₁ (1 : ℝ) 0).stronglyMeasurable
    refine (h_ae_eq_iff (ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (h_ms_le mD₁)
      (h_fin_int _) (fun _ _ _ ↦ (h_fin_int _).integrableOn) (fun s hs _ ↦ ?_)
      hsm.aestronglyMeasurable)).symm
    rcases hs with ⟨u, -, rfl⟩
    rw [h_setInt_eq, h_setInt_eq]; congr 1
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    by_cases hd₁ : d₁ ∈ u
    · ext k; fin_cases k; cases d₁ <;> simp [hd₁, fHat]; norm_num
    · simp [hd₁]
  have hmf_ne : ¬ (P[fHat 0 | mZ] =ᵐ[P] P[fHat 0 | mZ ⊔ mD₁]) := fun hae ↦ by
    have heq := h_ae_eq_iff (f := P[fHat 0 | mZ]) (g := P[fHat 0 | mZ ⊔ mD₁]) hae
    have hval := congrFun heq (true, true, true)
    rw [hmf_Z 0, hmf_ZD₁ 0] at hval
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hval
    norm_num at h0
  have hcondVar : ∀ m, catPCMCondVar P 1 mD₁ mXZ mZ Y (fHat m) = fun _ ↦ 1 / 4 := fun m ↦ by
    let X : Ω → ℝ := fun ω ↦
      inner ℝ (catIndicatorVec 1 (Y ω) - P[fun ω' ↦ catIndicatorVec 1 (Y ω') | mXZ] ω)
        (fHat m ω - P[fHat m | mZ ⊔ mD₁] ω)
    have hX_eq : X = fun ω ↦ cond ω.2.2 (1 / 2 : ℝ) (-1 / 2) * cond ω.2.1 (1 : ℝ) (-1) := by
      ext ⟨d₁, x, y⟩
      simp only [X, hmY_XZ, hmf_ZD₁ m, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        star_trivial, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      cases x <;> cases y <;> simp [Y, fHat, catIndicatorVec_apply] <;> norm_num
    have hce_X : P[X | mD₁] = fun _ ↦ (0 : ℝ) := by
      refine (h_ae_eq_iff (ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (h_ms_le mD₁)
        (h_fin_int X) (fun _ _ _ ↦ (h_fin_int _).integrableOn) (fun s hs _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable)).symm
      rcases hs with ⟨u, -, rfl⟩
      rw [h_setInt_eq, h_setInt_eq, hX_eq]; congr 1
      simp only [ite_self, Finset.sum_const_zero]; symm
      refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
      by_cases hd₁ : d₁ ∈ u
      · simp [hd₁]
      · simp [hd₁]
    have hsq_const : (X - P[X | mD₁]) ^ 2 = fun _ ↦ (1 / 4 : ℝ) := by
      ext ⟨d₁, x, y⟩
      change (X (d₁, x, y) - P[X | mD₁] (d₁, x, y)) ^ 2 = 1 / 4
      rw [hce_X, hX_eq]
      cases x <;> cases y <;> norm_num
    change Var[X; P | mD₁] = fun _ ↦ 1 / 4
    rw [condVar, hsq_const]
    exact condExp_const (μ := P) (h_ms_le mD₁) (1 / 4 : ℝ)
  refine ⟨Ω, Prod.instMeasurableSpace, P, inferInstance, hP_prob, mD₁, mXZ, mZ, Y, fHat, mYHat,
    mfHat, hmD₁_ne_top, hmf_ne, Eventually.of_forall (congrFun (hcondVar 0)), ?_⟩
  refine ⟨hP_prob, zero_lt_one, h_ms_le mD₁, h_ms_le mXZ, bot_le, hY_meas,
    fun _ ↦ h_fin_meas _, fun _ ↦ h_fin_meas _, fun _ ↦ h_fin_meas _,
    fun _ ↦ h_fin_int _, fun _ ↦ h_fin_int _, fun _ ↦ h_fin_int _, fun _ ↦ h_fin_int _,
    fun m ↦ Eventually.of_forall fun _ ↦ by rw [hcondVar m]; norm_num, ?_, ?_, ?_⟩
  · refine ⟨1, zero_lt_one, fun _ ↦ h_fin_int _,
      @isBigOInProbability_of_le_const ℕ (fun _ ↦ Ω) (fun _ ↦ Prod.instMeasurableSpace)
        (fun _ : ℕ ↦ P) _ _ 8 fun m ω ↦ ?_⟩
    rw [hmf_ZD₁ m, hcondVar m]
    have hnorm : ∀ ω' : Ω,
        ‖fHat m ω' - WithLp.toLp 2 (fun _ : Fin 1 ↦ cond ω'.1 (1 : ℝ) 0)‖ ^ (2 + (1 : ℝ)) =
          1 := fun ⟨d₁, x, y⟩ ↦ by
      have hsq : ‖fHat m (d₁, x, y) - WithLp.toLp 2 (fun _ : Fin 1 ↦ cond d₁ (1 : ℝ) 0)‖ ^ 2 =
          1 := by
        rw [EuclideanSpace.norm_sq_eq]; cases x <;> simp [fHat]
      have h1 :
          ‖fHat m (d₁, x, y) - WithLp.toLp 2 (fun _ : Fin 1 ↦ cond d₁ (1 : ℝ) 0)‖ = 1 := by
        nlinarith [norm_nonneg
          (fHat m (d₁, x, y) - WithLp.toLp 2 (fun _ : Fin 1 ↦ cond d₁ (1 : ℝ) 0))]
      rw [h1, Real.one_rpow]
    have hce1 : P[fun ω' ↦ ‖fHat m ω' -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ cond ω'.1 (1 : ℝ) 0)‖ ^ (2 + (1 : ℝ)) | mD₁] =
        fun _ ↦ (1 : ℝ) := by
      simp only [hnorm]; exact condExp_const (μ := P) (h_ms_le mD₁) (1 : ℝ)
    rw [hce1]; simp only [abs_one, mul_one]
    have hpow : ((1 / 4 : ℝ)) ^ (-(2 + (1 : ℝ)) / 2) = 8 := by
      rw [show -(2 + (1 : ℝ)) / 2 = (-(3 : ℝ)) / 2 by norm_num,
        show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow, abs_of_nonneg (by norm_num)]
  · dsimp only
    have hE₁ : ∀ m, P[fun ω' ↦ ‖mYHat m ω' - P[fun ω'' ↦ catIndicatorVec 1 (Y ω'') | mZ] ω'‖ ^ 2 |
        mD₁] = fun _ ↦ ((m : ℝ) + 1)⁻¹ ^ 2 := fun m ↦ by
      rw [hmY_Z]
      have hconst : (fun ω' : Ω ↦
          ‖mYHat m ω' - WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))‖ ^ 2) =
          fun _ ↦ ((m : ℝ) + 1)⁻¹ ^ 2 := by
        ext ω'; rw [EuclideanSpace.norm_sq_eq]; simp [mYHat, sq_abs]
      rw [hconst]; exact condExp_const (μ := P) (h_ms_le mD₁) _
    have hE₂_num : ∀ m, P[fun ω' ↦ ‖mfHat m ω' - P[fHat m | mZ ⊔ mD₁] ω'‖ ^ 2 | mD₁] =
        fun _ ↦ ((m : ℝ) + 1)⁻¹ ^ 2 := fun m ↦ by
      rw [hmf_ZD₁ m]
      have hconst : (fun ω' : Ω ↦
          ‖mfHat m ω' - WithLp.toLp 2 (fun _ : Fin 1 ↦ cond ω'.1 (1 : ℝ) 0)‖ ^ 2) =
          fun _ ↦ ((m : ℝ) + 1)⁻¹ ^ 2 := by
        ext ω'; rw [EuclideanSpace.norm_sq_eq]; simp [mfHat, sq_abs]
      rw [hconst]; exact condExp_const (μ := P) (h_ms_le mD₁) _
    have h_eq : (fun m (ω : Ω) ↦ ((m + 1 : ℕ) : ℝ) * (P[fun ω' ↦ ‖mYHat m ω' -
          P[fun ω'' ↦ catIndicatorVec 1 (Y ω'') | mZ] ω'‖ ^ 2 | mD₁] ω *
          ((catPCMCondVar P 1 mD₁ mXZ mZ Y (fHat m) ω)⁻¹ *
            P[fun ω' ↦ ‖mfHat m ω' - P[fHat m | mZ ⊔ mD₁] ω'‖ ^ 2 | mD₁] ω))) =
        fun (m : ℕ) (_ : Ω) ↦ 4 * ((m : ℝ) + 1)⁻¹ ^ 3 := by
      ext m ω; rw [hE₁ m, hE₂_num m, hcondVar m]
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    rw [h_eq, tendstoInMeasure_iff_norm]
    intro ε hε
    have h_lim : Tendsto (fun m : ℕ ↦ 4 * ((m : ℝ) + 1)⁻¹ ^ 3) atTop (𝓝 0) := by
      have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (ht.pow 3)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_lim) ε hε
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
    have hlt : ‖4 * ((m : ℝ) + 1)⁻¹ ^ 3 - 0‖ < ε := by
      simpa [Real.dist_eq] using hN m hm
    have hempty : {ω : Ω | ε ≤ ‖4 * ((m : ℝ) + 1)⁻¹ ^ 3 - (0 : Ω → ℝ) ω‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Pi.zero_apply]
      exact not_le_of_gt hlt
    rw [hempty, measure_empty]
  · refine ⟨1 / 8, by norm_num, Eventually.of_forall fun ω ↦ ?_⟩
    rw [hmY_XZ, show (1 / 8 : ℝ) = (1 / 2 : ℝ) / (2 * ((1 : ℕ) + 1)) by norm_num]
    exact posSemidef_catCovMatrix_sub_smul_one (by norm_num : (0 : ℝ) < 1 / 2)
      (fun _ ↦ le_rfl) (show (1 / 2 : ℝ) ≤
        1 - ∑ k : Fin 1, (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) k by simp; norm_num)

end TestStatAndAssumption

end Papers.arxiv_2609_00946
