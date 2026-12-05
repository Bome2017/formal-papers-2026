module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2610_08152.Defs
public import Papers.arxiv_2610_08152.MatchingMetric
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Movement Stability Under Projector Perturbations

Establishes the core stability results of Section 3 for undersampled D-optimal sensor placement
(`m ≤ K`): submatrix operator-norm contraction, log-determinant stability under positive-definite
perturbations, the automatic smallest-eigenvalue lower bound `λ_min(C) ≥ det C` for compressed
orthogonal projectors, the main distance-margin stability theorem, its determinant-only corollary,
and deterministic and probabilistic persistence bounds from the second-best gap.

## Main declarations

- `compression_opNorm_le`: Lemma 3.1 (`\label{lem:compression}`),
  `‖C_t(S) - C_{t+1}(S)‖_2 ≤ ρ_t`.
- `abs_log_one_add_le_two_mul_abs`, `logdet_stability`: Lemma 3.2 (`\label{lem:logdet}`),
  `|log det Y - log det X| ≤ 2 m r / c`.
- `compressedProj_loewner_bounds`, `minEigenvalue_ge_det_of_orthProj`: Proposition 3.3
  (`\label{prop:auto}`), `0 ⪯ C ⪯ I_m` and `λ_min(C) ≥ det C` when `det C > 0`.
- `perturbationTermOne`, `perturbationTermTwo`, `perturbationBudget`,
  `distance_margin_stability`: Theorem 3.4 (`\label{thm:main}`), objective-loss and bottleneck
  movement bounds under projector drift and distance margin.
- `determinant_movement_bound`: Corollary 3.5 (`\label{cor:simple}`), determinant-only stability
  with budget bound `6 m r / d_t^★`.
- `secondBestGap`, `second_best_gap_le_budget`, `prob_argmax_ne_le`: Corollary 3.6
  (`\label{cor:average_case}`), deterministic and probabilistic persistence from the second-best
  objective gap.

## Source correspondence

`ArXivPaper1_Final.tex`, Section 3 (`\label{sec:main}`):
- Lemma 3.1 (`\label{lem:compression}`): `compression_opNorm_le`.
- Lemma 3.2 (`\label{lem:logdet}`): `logdet_stability`.
- Proposition 3.3 (`\label{prop:auto}`): `compressedProj_loewner_bounds`,
  `minEigenvalue_ge_det_of_orthProj`.
- Theorem 3.4 (`\label{thm:main}`): `distance_margin_stability`.
- Corollary 3.5 (`\label{cor:simple}`): `determinant_movement_bound`.
- Corollary 3.6 (`\label{cor:average_case}`): `secondBestGap`, `second_best_gap_le_budget`,
  `prob_argmax_ne_le`.
-/

public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2610_08152

/-! ### 2. Compression and Log-Determinant Stability (Lemmas 3.1 & 3.2) -/

section CompressionAndLogDet

/-- Lemma 3.1 (`\label{lem:compression}`): For every `m`-subset `S`,
`‖C_t(S) - C_{t+1}(S)‖_2 ≤ ρ_t`. -/
theorem compression_opNorm_le {V : Type*} [Fintype V] [DecidableEq V]
    (Proj_t Proj_next : Matrix V V ℝ) (S : Finset V) :
    ‖compressedProj Proj_t S - compressedProj Proj_next S‖ ≤ ‖Proj_t - Proj_next‖ := by
  have hsub : compressedProj Proj_t S - compressedProj Proj_next S =
      (Proj_t - Proj_next).submatrix (fun s : S ↦ s.1) (fun s : S ↦ s.1) := by
    ext s₁ s₂; rfl
  rw [hsub]
  exact Matrix.l2_opNorm_submatrix_le (Proj_t - Proj_next) Subtype.val_injective
    Subtype.val_injective

/-- Equation \eqref{eq:scalar_log}: For `|x| ≤ 1 / 2`, `|log (1 + x)| ≤ 2 |x|`. -/
theorem abs_log_one_add_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  by_cases hx0 : 0 ≤ x
  · have hpos : 0 < 1 + x := by linarith
    have hlog_nonneg : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [abs_of_nonneg hlog_nonneg, abs_of_nonneg hx0]
    linarith
  · push Not at hx0
    have hpos : 0 < 1 + x := by linarith
    have hlog_neg : Real.log (1 + x) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr hpos
    have hlog_inv : -Real.log (1 + x) = Real.log ((1 + x)⁻¹) := (Real.log_inv (1 + x)).symm
    have hinv_le : (1 + x)⁻¹ - 1 ≤ 2 * (-x) := by
      have h1 : (1 + x)⁻¹ - 1 = (-x) / (1 + x) := by
        field_simp [hpos.ne']
        ring
      rw [h1, div_le_iff₀ hpos]
      nlinarith
    rw [abs_of_nonpos hlog_neg, abs_of_neg hx0, hlog_inv]
    exact (Real.log_le_sub_one_of_pos hinv_pos).trans hinv_le

/-- Helper: every eigenvalue of a real Hermitian matrix `B` satisfies `|λ_i(B)| ≤ ‖B‖`. -/
private lemma abs_eigenvalues_le_l2OpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) (i : ι) :
    |hB.eigenvalues i| ≤ ‖B‖ := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hB]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm hB.eigenvalues i

/-- Helper: Euclidean inner-product identity `‖S⁻¹ x‖^2 = dotProduct (X⁻¹ *ᵥ x.ofLp) x.ofLp` when
`S⁻¹` is symmetric and `S⁻¹ * S⁻¹ = X⁻¹`. -/
private lemma l2OpNorm_inv_apply_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S X : Matrix ι ι ℝ} (hS_symm : S⁻¹.IsSymm) (hXinv : S⁻¹ * S⁻¹ = X⁻¹)
    (x : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanLin S⁻¹ x‖ ^ 2 = dotProduct (X⁻¹ *ᵥ x.ofLp) x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hxS : (Matrix.toEuclideanLin S⁻¹ x).ofLp = S⁻¹ *ᵥ x.ofLp := rfl
  rw [hxS]
  calc dotProduct (S⁻¹ *ᵥ x.ofLp) (S⁻¹ *ᵥ x.ofLp)
      = dotProduct (S⁻¹ᵀ *ᵥ x.ofLp) (S⁻¹ *ᵥ x.ofLp) := by rw [hS_symm.eq]
    _ = dotProduct (x.ofLp ᵥ* S⁻¹) (S⁻¹ *ᵥ x.ofLp) := by rw [Matrix.mulVec_transpose]
    _ = dotProduct x.ofLp (S⁻¹ *ᵥ (S⁻¹ *ᵥ x.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = dotProduct x.ofLp ((S⁻¹ * S⁻¹) *ᵥ x.ofLp) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct x.ofLp (X⁻¹ *ᵥ x.ofLp) := by rw [hXinv]
    _ = dotProduct (X⁻¹ *ᵥ x.ofLp) x.ofLp := dotProduct_comm _ _

/-- Lemma 3.2 (`\label{lem:logdet}`): Let `X, Y : Matrix ι ι ℝ` be symmetric with `X.PosDef` and
`c := hX.isHermitian.minEigenvalue > 0`. If `‖Y - X‖ ≤ r` and `r ≤ c / 2` in the Euclidean spectral
norm, then `Y.PosDef` and
`|Real.log Y.det - Real.log X.det| ≤ 2 * (Fintype.card ι : ℝ) * r / c`. -/
theorem logdet_stability {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hYsymm : Y.IsSymm)
    {r : ℝ} (hr_norm : ‖Y - X‖ ≤ r) (hr_le : r ≤ hX.isHermitian.minEigenvalue / 2) :
    Y.PosDef ∧
      |Real.log Y.det - Real.log X.det| ≤
        2 * (Fintype.card ι : ℝ) * r / hX.isHermitian.minEigenvalue := by
  set c := hX.isHermitian.minEigenvalue
  have hc_pos : 0 < c := hX.minEigenvalue_pos
  have hr_nonneg : 0 ≤ r := (norm_nonneg (Y - X)).trans hr_norm
  have hYherm : Y.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hYsymm
  have hY_c : c / 2 ≤ hYherm.minEigenvalue := by
    have hweyl := hX.isHermitian.abs_minEigenvalue_sub_le_l2_opNorm hYherm
    rw [norm_sub_rev] at hweyl
    linarith [(abs_le.mp (hweyl.trans hr_norm)).2]
  have hYpos : Y.PosDef := hYherm.posDef_iff_minEigenvalue_pos.mpr (by linarith)
  refine ⟨hYpos, ?_⟩
  let S : Matrix ι ι ℝ := CFC.sqrt X
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)
  have hS_sq : S * S = X := CFC.sqrt_mul_sqrt_self X (Matrix.PosDef.posSemidef hX).nonneg
  have hS_pos : S.PosDef := by
    rw [Matrix.IsHermitian.posDef_iff_eigenvalues_pos hS_psd.isHermitian]
    intro i
    refine lt_of_le_of_ne (hS_psd.eigenvalues_nonneg i) (Ne.symm ?_)
    intro h0
    have hdet0 : S.det = 0 := by
      rw [Matrix.IsHermitian.det_eq_prod_eigenvalues hS_psd.isHermitian]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have hXdet0 : X.det = 0 := by rw [← hS_sq, Matrix.det_mul, hdet0, mul_zero]
    exact (Matrix.PosDef.det_pos hX).ne' hXdet0
  have hS_det_ne : S.det ≠ 0 := (Matrix.PosDef.det_pos hS_pos).ne'
  let E : Matrix ι ι ℝ := Y - X
  let B : Matrix ι ι ℝ := S⁻¹ * E * S⁻¹
  have hB_symm : B.IsSymm := by
    have hEsymm : E.IsSymm := hYsymm.sub (Matrix.PosDef.isHermitian hX).isSymm
    have hSinv_symm : S⁻¹.IsSymm := (Matrix.PosDef.isHermitian (Matrix.PosDef.inv hS_pos)).isSymm
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hSinv_symm.eq, hEsymm.eq,
      ← Matrix.mul_assoc]
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_det_ne
  have hY_fac : Y = S * (1 + B) * S := by
    calc Y = X + E := by simp [E]
      _ = S * S + (S * S⁻¹) * E * (S⁻¹ * S) := by
          rw [hS_sq, Matrix.mul_nonsing_inv S hS_unit, Matrix.nonsing_inv_mul S hS_unit,
            Matrix.one_mul, Matrix.mul_one]
      _ = S * S + S * B * S := by
          simp only [B, Matrix.mul_assoc]
      _ = S * (1 + B) * S := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_one]
  have hXinv_eq : S⁻¹ * S⁻¹ = X⁻¹ := by
    have hmul : (S * S) * (S⁻¹ * S⁻¹) = 1 := by
      calc (S * S) * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv S hS_unit, Matrix.mul_one,
            Matrix.mul_nonsing_inv S hS_unit]
    rw [hS_sq] at hmul
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hSinv_sq : ‖S⁻¹‖ ^ 2 ≤ c⁻¹ := by
    have hSinv_symm : S⁻¹.IsSymm :=
      (Matrix.PosDef.isHermitian (Matrix.PosDef.inv hS_pos)).isSymm
    have h1 : ‖S⁻¹‖ ≤ Real.sqrt c⁻¹ := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
      have hsq : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) S⁻¹) x‖ ^ 2 ≤
          (Real.sqrt c⁻¹ * ‖x‖) ^ 2 := by
        change ‖Matrix.toEuclideanLin S⁻¹ x‖ ^ 2 ≤ (Real.sqrt c⁻¹ * ‖x‖) ^ 2
        rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc_pos.le),
          l2OpNorm_inv_apply_sq hSinv_symm hXinv_eq x, dotProduct_comm]
        have hdot_norm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simpa only [hdot_norm] using (hX.inv_dotProduct_bounds x.ofLp).2
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq
      (Real.sq_sqrt (inv_nonneg.mpr hc_pos.le))
  have hB_norm : ‖B‖ ≤ r / c := by
    calc ‖B‖ = ‖S⁻¹ * E * S⁻¹‖ := rfl
      _ ≤ ‖S⁻¹ * E‖ * ‖S⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖S⁻¹‖ * ‖E‖) * ‖S⁻¹‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖S⁻¹‖ ^ 2 * ‖E‖ := by ring
      _ ≤ c⁻¹ * r :=
          mul_le_mul hSinv_sq hr_norm (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)
      _ = r / c := by ring
  have hrc_half : r / c ≤ 1 / 2 := (div_le_iff₀ hc_pos).mpr (by linarith)
  let e : Fin (Fintype.card ι) ≃ ι :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have h1B_herm : ((1 : ℝ) • (1 : Matrix ι ι ℝ) + (1 : ℝ) • B).IsHermitian := by
    simpa using Matrix.isHermitian_one.add hB_herm
  have h1B_det : (1 + B).det =
      ∏ k : Fin (Fintype.card ι), (1 + Matrix.IsHermitian.eigenvaluesInc hB_herm k) := by
    have h1B_eq : (1 + B) = (1 : ℝ) • (1 : Matrix ι ι ℝ) + (1 : ℝ) • B := by simp
    rw [h1B_eq, Matrix.IsHermitian.det_eq_prod_eigenvalues h1B_herm, ← Equiv.prod_comp e]
    change (∏ k : Fin (Fintype.card ι), h1B_herm.eigenvalues (e k)) = _
    have hrev_prod :
        (∏ k : Fin (Fintype.card ι), h1B_herm.eigenvalues (e k)) =
          ∏ k : Fin (Fintype.card ι), (1 + Matrix.IsHermitian.eigenvaluesInc hB_herm k.rev) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have heig : h1B_herm.eigenvalues (e k) =
          Matrix.IsHermitian.eigenvaluesInc h1B_herm k.rev := by
        rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev,
          Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
      rw [heig, Matrix.IsHermitian.eigenvaluesInc_smul_one_add_of_nonneg hB_herm 1 zero_le_one
        h1B_herm k.rev, one_mul]
    rw [hrev_prod]
    exact Fintype.prod_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun _ ↦ rfl
  have hY_det : Y.det = X.det * (1 + B).det := by
    calc Y.det = (S * (1 + B) * S).det := by rw [hY_fac]
      _ = S.det * (1 + B).det * S.det := by simp [Matrix.det_mul]
      _ = (S * S).det * (1 + B).det := by simp [Matrix.det_mul, mul_comm, mul_assoc]
      _ = X.det * (1 + B).det := by rw [hS_sq]
  have h1B_det_pos : 0 < (1 + B).det := by
    have hmul_pos : 0 < X.det * (1 + B).det := hY_det ▸ Matrix.PosDef.det_pos hYpos
    exact pos_of_mul_pos_right hmul_pos (Matrix.PosDef.det_pos hX).le
  have hlog_sub : Real.log Y.det - Real.log X.det =
      ∑ k : Fin (Fintype.card ι), Real.log (1 + Matrix.IsHermitian.eigenvaluesInc hB_herm k) := by
    rw [hY_det, Real.log_mul (Matrix.PosDef.det_pos hX).ne' h1B_det_pos.ne',
      add_sub_cancel_left, h1B_det]
    refine Real.log_prod fun k _ ↦ ?_
    have hk_abs : |Matrix.IsHermitian.eigenvaluesInc hB_herm k| ≤ 1 / 2 := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def,
        ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB_herm]
      exact (abs_eigenvalues_le_l2OpNorm hB_herm _).trans (hB_norm.trans hrc_half)
    linarith [(abs_le.mp hk_abs).1]
  rw [hlog_sub]
  calc |∑ k : Fin (Fintype.card ι),
          Real.log (1 + Matrix.IsHermitian.eigenvaluesInc hB_herm k)|
      ≤ ∑ k : Fin (Fintype.card ι),
          |Real.log (1 + Matrix.IsHermitian.eigenvaluesInc hB_herm k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (Fintype.card ι), 2 * |Matrix.IsHermitian.eigenvaluesInc hB_herm k| := by
        refine Finset.sum_le_sum fun k _ ↦ abs_log_one_add_le_two_mul_abs ?_
        rw [Matrix.IsHermitian.eigenvaluesInc_def,
          ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB_herm]
        exact (abs_eigenvalues_le_l2OpNorm hB_herm _).trans (hB_norm.trans hrc_half)
    _ ≤ ∑ _k : Fin (Fintype.card ι), 2 * (r / c) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Matrix.IsHermitian.eigenvaluesInc_def,
          ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB_herm]
        exact mul_le_mul_of_nonneg_left
          ((abs_eigenvalues_le_l2OpNorm hB_herm _).trans hB_norm) zero_le_two
    _ = 2 * (Fintype.card ι : ℝ) * r / c := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end CompressionAndLogDet

/-! ### 3. Automatic Smallest-Eigenvalue Lower Bound (Proposition 3.3) -/

section AutoConditioning

/-- Proposition 3.3 (`\label{prop:auto}`), Loewner sandwich: for an orthogonal projector `Proj`
and any `S : Finset V`, `0 ⪯ compressedProj Proj S` and `0 ⪯ 1 - compressedProj Proj S`. -/
theorem compressedProj_loewner_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {Proj : Matrix V V ℝ} {K : ℕ} (hProj : IsRankKOrthProj Proj K) (S : Finset V) :
    (compressedProj Proj S).PosSemidef ∧ (1 - compressedProj Proj S).PosSemidef := by
  refine ⟨compressedProj_posSemidef hProj.posSemidef S, ?_⟩
  have hsub : (1 - compressedProj Proj S) =
      (1 - Proj).submatrix (fun s : S ↦ s.1) (fun s : S ↦ s.1) := by
    ext s₁ s₂
    by_cases h : s₁ = s₂
    · subst h; simp [compressedProj_apply]
    · have hne : s₁.1 ≠ s₂.1 := fun hv ↦ h (Subtype.ext hv)
      simp [compressedProj_apply, h, hne]
  rw [hsub]
  exact hProj.one_sub_posSemidef.submatrix (fun s : S ↦ s.1)

/-- Proposition 3.3 (`\label{prop:auto}`), determinant lower bound: if `Proj` is an orthogonal
projector, `S` is nonempty, and `0 < (compressedProj Proj S).det`, then
`(compressedProj Proj S).det ≤ minEigenvalue`. -/
theorem minEigenvalue_ge_det_of_orthProj {V : Type*} [Fintype V] [DecidableEq V]
    {Proj : Matrix V V ℝ} {K : ℕ} (hProj : IsRankKOrthProj Proj K)
    {S : Finset V} [Nonempty S] (hdet : 0 < (compressedProj Proj S).det) :
    (compressedProj Proj S).det ≤
      (Matrix.isHermitian_iff_isSymm.mpr (compressedProj_isSymm hProj.1 S)).minEigenvalue := by
  set C := compressedProj Proj S
  obtain ⟨hC_psd, h1C_psd⟩ := compressedProj_loewner_bounds hProj S
  have hC_herm : C.IsHermitian := hC_psd.isHermitian
  have hC_pos : C.PosDef := by
    rw [Matrix.IsHermitian.posDef_iff_eigenvalues_pos hC_herm]
    intro i
    refine lt_of_le_of_ne (hC_psd.eigenvalues_nonneg i) (Ne.symm ?_)
    intro h0
    have hdet0 : C.det = 0 := by
      rw [Matrix.IsHermitian.det_eq_prod_eigenvalues hC_herm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    exact hdet.ne' hdet0
  have heig_le_one : ∀ i : S, hC_herm.eigenvalues i ≤ 1 := by
    intro i
    let b := hC_psd.isHermitian.eigenvectorBasis
    have hbi : C *ᵥ (b i).ofLp = (hC_psd.isHermitian.eigenvalues i) • (b i).ofLp :=
      Matrix.IsHermitian.mulVec_eigenvectorBasis hC_psd.isHermitian i
    have hnn : 0 ≤ dotProduct (b i).ofLp ((1 - C) *ᵥ (b i).ofLp) :=
      Matrix.PosSemidef.dotProduct_mulVec_nonneg h1C_psd (b i).ofLp
    have hnorm_sq : dotProduct (b i).ofLp (b i).ofLp = 1 := by
      have hin : inner ℝ (b i) (b i) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hin
      exact hin
    have hdot1 : dotProduct (b i).ofLp ((1 : Matrix S S ℝ) *ᵥ (b i).ofLp) = 1 := by
      rw [Matrix.one_mulVec, hnorm_sq]
    have hdotC :
        dotProduct (b i).ofLp (C *ᵥ (b i).ofLp) = hC_psd.isHermitian.eigenvalues i := by
      rw [hbi, dotProduct_smul, hnorm_sq, smul_eq_mul, mul_one]
    rw [Matrix.sub_mulVec, dotProduct_sub, hdot1, hdotC] at hnn
    linarith
  obtain ⟨i₀, hi₀⟩ := hC_herm.isLeast_range_eigenvalues_minEigenvalue.1
  rw [Matrix.IsHermitian.det_eq_prod_eigenvalues hC_herm, ← hi₀,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hprod_le : (∏ i ∈ Finset.univ.erase i₀, hC_herm.eigenvalues i) ≤ 1 := by
    refine Finset.induction_on (Finset.univ.erase i₀) (by simp) fun a s ha ih ↦ ?_
    rw [Finset.prod_insert ha]
    calc hC_herm.eigenvalues a * ∏ i ∈ s, hC_herm.eigenvalues i
        ≤ 1 * 1 := mul_le_mul (heig_le_one a) ih
            (Finset.prod_nonneg fun i _ ↦ (Matrix.PosDef.eigenvalues_pos hC_pos i).le) zero_le_one
      _ = 1 := mul_one 1
  exact mul_le_of_le_one_right (Matrix.PosDef.eigenvalues_pos hC_pos i₀).le hprod_le

end AutoConditioning

/-! ### 4. Main Distance-Margin Stability Theorem and Corollaries (Theorem 3.4, Corollaries 3.5–3.6)
-/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- First perturbation term `η_{t,1} = 2 m r / λ_t^★`. -/
def perturbationTermOne (m : ℕ) (r lamStar : ℝ) : ℝ :=
  2 * (m : ℝ) * r / lamStar

/-- Second perturbation term `η_{t,2} = 2 m r exp(η_{t,1}) / d_t^★`. -/
def perturbationTermTwo (m : ℕ) (r lamStar dStar : ℝ) : ℝ :=
  2 * (m : ℝ) * r * Real.exp (perturbationTermOne m r lamStar) / dStar

/-- Objective perturbation budget `B_t = η_{t,1} + η_{t,2}` in Theorem 3.4. -/
def perturbationBudget (m : ℕ) (r lamStar dStar : ℝ) : ℝ :=
  perturbationTermOne m r lamStar + perturbationTermTwo m r lamStar dStar

/-- Theorem 3.4 (`\label{thm:main}`): Distance margin stability under projector perturbation.
Under `1 ≤ m`, `m ≤ K`, rank-`K` orthogonal projectors `Proj_t, Proj_next`, reference maximizer
`S_star ∈ argmaxConfig (undersampledObj Proj_t) m`, drift upper bound `‖Proj_t - Proj_next‖ ≤ r`,
and the two smallness conditions `r ≤ λ_t^★ / 2` and `r ≤ d_t^★ exp(-η_{t,1}) / 2`:
(a) every `S ∈ argmaxConfig (undersampledObj Proj_next) m` has `0 < det C_t(S)` and
    `F_t(S_star) - F_t(S) ≤ B_t`;
(b) for every `P : ℕ`, `M_t(P) > B_t` implies `d_match(S_star, S) ≤ P` for every
    `S ∈ argmaxConfig (undersampledObj Proj_next) m`. -/
theorem distance_margin_stability {G_mv : SimpleGraph V} {Proj_t Proj_next : Matrix V V ℝ}
    {K m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ K)
    (hProj_t : IsRankKOrthProj Proj_t K) (hProj_next : IsRankKOrthProj Proj_next K)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) m)
    {r : ℝ} (hr_norm : ‖Proj_t - Proj_next‖ ≤ r)
    (hsmall1 : r ≤
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue / 2)
    (hsmall2 :
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
      let dStar := (compressedProj Proj_t S_star).det
      r ≤ dStar * Real.exp (-perturbationTermOne m r lamStar) / 2) :
    have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
    let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
      (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
    let dStar := (compressedProj Proj_t S_star).det
    let B_t := perturbationBudget m r lamStar dStar
    (∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
      0 < (compressedProj Proj_t S).det ∧
      Real.log dStar - Real.log (compressedProj Proj_t S).det ≤ B_t) ∧
    (∀ P : ℕ, (B_t : EReal) < distanceMargin G_mv (undersampledObj Proj_t) m S_star P →
      ∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
        bottleneckDist G_mv S_star S ≤ P) := by
  have hne_star : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
  set lamStar := (Matrix.isHermitian_iff_isSymm.mpr
    (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
  set dStar := (compressedProj Proj_t S_star).det
  set eta1 := perturbationTermOne m r lamStar
  set eta2 := perturbationTermTwo m r lamStar dStar
  set B_t := perturbationBudget m r lamStar dStar
  have hr_nonneg : 0 ≤ r := (norm_nonneg _).trans hr_norm
  have hdStar_pos : 0 < dStar := (nondegenerate_undersampled hProj_t hmk).2 S_star hS_star |>.1
  have hlamStar_ge : dStar ≤ lamStar :=
    minEigenvalue_ge_det_of_orthProj hProj_t hdStar_pos
  have hlamStar_pos : 0 < lamStar := lt_of_lt_of_le hdStar_pos hlamStar_ge
  have hCstar_psd : (compressedProj Proj_t S_star).PosSemidef :=
    compressedProj_posSemidef hProj_t.posSemidef S_star
  have hCstar_pos : (compressedProj Proj_t S_star).PosDef :=
    hCstar_psd.isHermitian.posDef_iff_minEigenvalue_pos.mpr hlamStar_pos
  have hcard_star : (Fintype.card S_star : ℝ) = (m : ℝ) := by simp [hS_star.1]
  -- Step 1: control drift at `S_star`.
  have hstep1_norm : ‖compressedProj Proj_next S_star - compressedProj Proj_t S_star‖ ≤ r := by
    rw [norm_sub_rev]
    exact (compression_opNorm_le Proj_t Proj_next S_star).trans hr_norm
  obtain ⟨hCstar_next_pos, hlog_star⟩ := logdet_stability hCstar_pos
    (compressedProj_isSymm hProj_next.1 S_star) hstep1_norm hsmall1
  rw [hcard_star] at hlog_star
  have ha : ∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
      0 < (compressedProj Proj_t S).det ∧
      Real.log dStar - Real.log (compressedProj Proj_t S).det ≤ B_t := by
    intro S hS
    have hne_S : Nonempty S := (Finset.card_pos.mp (hS.1 ▸ hm)).coe_sort
    have hcard_S : (Fintype.card S : ℝ) = (m : ℝ) := by simp [hS.1]
    -- Step 2: optimality at time `t + 1` bounds `det C_{t+1}(S)` from below.
    have hopt_next : undersampledObj Proj_next S_star ≤ undersampledObj Proj_next S :=
      hS.2 S_star hS_star.1
    rw [undersampledObj_of_det_pos hCstar_next_pos.det_pos] at hopt_next
    have hCS_next_det_pos : 0 < (compressedProj Proj_next S).det := by
      by_contra hnp
      rw [undersampledObj_of_det_nonpos (not_lt.mp hnp)] at hopt_next
      exact not_le_of_gt (EReal.bot_lt_coe _) hopt_next
    rw [undersampledObj_of_det_pos hCS_next_det_pos] at hopt_next
    norm_cast at hopt_next
    have hlogS_next_ge : Real.log dStar - eta1 ≤ Real.log (compressedProj Proj_next S).det := by
      have h1 := (abs_le.mp hlog_star).1
      dsimp only [eta1, perturbationTermOne]
      linarith
    have hdetS_next_ge : dStar * Real.exp (-eta1) ≤ (compressedProj Proj_next S).det := by
      calc dStar * Real.exp (-eta1)
          = Real.exp (Real.log dStar - eta1) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hdStar_pos]
        _ ≤ Real.exp (Real.log (compressedProj Proj_next S).det) :=
            Real.exp_le_exp.mpr hlogS_next_ge
        _ = (compressedProj Proj_next S).det := Real.exp_log hCS_next_det_pos
    have hCS_next_psd : (compressedProj Proj_next S).PosSemidef :=
      compressedProj_posSemidef hProj_next.posSemidef S
    have hlamS_next_ge : dStar * Real.exp (-eta1) ≤ hCS_next_psd.isHermitian.minEigenvalue :=
      hdetS_next_ge.trans (minEigenvalue_ge_det_of_orthProj hProj_next hCS_next_det_pos)
    have hlamS_next_pos : 0 < hCS_next_psd.isHermitian.minEigenvalue :=
      lt_of_lt_of_le (by positivity) hlamS_next_ge
    -- Step 3: compare `S` back to time `t`.
    have hCS_next_pos : (compressedProj Proj_next S).PosDef :=
      hCS_next_psd.isHermitian.posDef_iff_minEigenvalue_pos.mpr hlamS_next_pos
    have hstep3_norm : ‖compressedProj Proj_t S - compressedProj Proj_next S‖ ≤ r :=
      (compression_opNorm_le Proj_t Proj_next S).trans hr_norm
    have hstep3_small : r ≤ hCS_next_pos.isHermitian.minEigenvalue / 2 :=
      hsmall2.trans (div_le_div_of_nonneg_right hlamS_next_ge zero_le_two)
    obtain ⟨hCS_t_pos, hlog_S⟩ := logdet_stability hCS_next_pos
      (compressedProj_isSymm hProj_t.1 S) hstep3_norm hstep3_small
    rw [hcard_S] at hlog_S
    have hstep3_bound :
        Real.log (compressedProj Proj_next S).det - Real.log (compressedProj Proj_t S).det ≤
          eta2 := by
      have h1 : Real.log (compressedProj Proj_next S).det - Real.log (compressedProj Proj_t S).det ≤
          2 * (m : ℝ) * r / hCS_next_pos.isHermitian.minEigenvalue := by
        linarith [(abs_le.mp hlog_S).1]
      have h2 : 2 * (m : ℝ) * r / hCS_next_pos.isHermitian.minEigenvalue ≤ eta2 := by
        have hnum_nonneg : 0 ≤ 2 * (m : ℝ) * r := by positivity
        have hdenom_pos : 0 < dStar * Real.exp (-eta1) := by positivity
        calc 2 * (m : ℝ) * r / hCS_next_pos.isHermitian.minEigenvalue
            ≤ 2 * (m : ℝ) * r / (dStar * Real.exp (-eta1)) :=
              div_le_div_of_nonneg_left hnum_nonneg hdenom_pos hlamS_next_ge
          _ = eta2 := by
              simp only [eta2, eta1, perturbationTermTwo, Real.exp_neg]
              field_simp [hdStar_pos.ne', (Real.exp_pos _).ne']
      exact h1.trans h2
    refine ⟨hCS_t_pos.det_pos, ?_⟩
    have h1 := (abs_le.mp hlog_star).1
    have h3 := hstep3_bound
    simp only [B_t, perturbationBudget]
    linarith
  refine ⟨ha, fun P hmargin S hS ↦ ?_⟩
  by_contra hfar
  push Not at hfar
  obtain ⟨hCS_t_pos, hloss⟩ := ha S hS
  have hfar' : P < bottleneckDist G_mv S S_star :=
    bottleneckDist_comm G_mv S_star S ▸ hfar
  have hM_le := distanceMargin_le_of_far (undersampledObj Proj_t) S_star hS.1 hfar'
  rw [undersampledObj_of_det_pos hdStar_pos, undersampledObj_of_det_pos hCS_t_pos,
    ← EReal.coe_sub] at hM_le
  have hlt : (B_t : EReal) < ((Real.log dStar - Real.log (compressedProj Proj_t S).det : ℝ) :
      EReal) := lt_of_lt_of_le hmargin hM_le
  norm_cast at hlt
  linarith

/-- Corollary 3.5 (`\label{cor:simple}`): Determinant-based movement bound. Under `1 ≤ m`, `m ≤ K`,
`r ≤ d_t^★ / 4`, and `2 m r / d_t^★ ≤ log 2`, both smallness conditions of Theorem 3.4 hold,
`B_t ≤ 6 m r / d_t^★`, and `M_t(P) > 6 m r / d_t^★` implies `d_match(S_star, S) ≤ P` for every
`S ∈ argmaxConfig (undersampledObj Proj_next) m`. -/
theorem determinant_movement_bound {G_mv : SimpleGraph V} {Proj_t Proj_next : Matrix V V ℝ}
    {K m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ K)
    (hProj_t : IsRankKOrthProj Proj_t K) (hProj_next : IsRankKOrthProj Proj_next K)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) m)
    {r : ℝ} (hr_norm : ‖Proj_t - Proj_next‖ ≤ r)
    (hdet1 : r ≤ (compressedProj Proj_t S_star).det / 4)
    (hdet2 : 2 * (m : ℝ) * r / (compressedProj Proj_t S_star).det ≤ Real.log 2) :
    have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
    let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
      (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
    let dStar := (compressedProj Proj_t S_star).det
    r ≤ lamStar / 2 ∧
    r ≤ dStar * Real.exp (-perturbationTermOne m r lamStar) / 2 ∧
    perturbationBudget m r lamStar dStar ≤ 6 * (m : ℝ) * r / dStar ∧
    ∀ P : ℕ, ((6 * (m : ℝ) * r / dStar : ℝ) : EReal) <
        distanceMargin G_mv (undersampledObj Proj_t) m S_star P →
      ∀ S ∈ argmaxConfig (undersampledObj Proj_next) m,
        bottleneckDist G_mv S_star S ≤ P := by
  have hne_star : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
  set lamStar := (Matrix.isHermitian_iff_isSymm.mpr
    (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
  set dStar := (compressedProj Proj_t S_star).det
  have hr_nonneg : 0 ≤ r := (norm_nonneg _).trans hr_norm
  have hdStar_pos : 0 < dStar := (nondegenerate_undersampled hProj_t hmk).2 S_star hS_star |>.1
  have hlamStar_ge : dStar ≤ lamStar :=
    minEigenvalue_ge_det_of_orthProj hProj_t hdStar_pos
  have hsmall1 : r ≤ lamStar / 2 := by linarith
  have heta1_le : perturbationTermOne m r lamStar ≤ Real.log 2 := by
    have hdiv : 2 * (m : ℝ) * r / lamStar ≤ 2 * (m : ℝ) * r / dStar :=
      div_le_div_of_nonneg_left (by positivity) hdStar_pos hlamStar_ge
    exact hdiv.trans hdet2
  have hexp_le_two : Real.exp (perturbationTermOne m r lamStar) ≤ 2 := by
    calc Real.exp (perturbationTermOne m r lamStar)
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr heta1_le
      _ = 2 := Real.exp_log zero_lt_two
  have hexp_neg_ge : 1 / 2 ≤ Real.exp (-perturbationTermOne m r lamStar) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hexp_le_two
  have hsmall2 : r ≤ dStar * Real.exp (-perturbationTermOne m r lamStar) / 2 := by
    nlinarith
  have hB_le : perturbationBudget m r lamStar dStar ≤ 6 * (m : ℝ) * r / dStar := by
    have heta1_bound : perturbationTermOne m r lamStar ≤ 2 * (m : ℝ) * r / dStar :=
      div_le_div_of_nonneg_left (by positivity) hdStar_pos hlamStar_ge
    have heta2_bound : perturbationTermTwo m r lamStar dStar ≤ 4 * (m : ℝ) * r / dStar := by
      simp only [perturbationTermTwo]
      rw [div_le_div_iff_of_pos_right hdStar_pos]
      have hmul := mul_le_mul_of_nonneg_left hexp_le_two (show 0 ≤ 2 * (m : ℝ) * r by positivity)
      linarith
    simp only [perturbationBudget]
    have hsum : 2 * (m : ℝ) * r / dStar + 4 * (m : ℝ) * r / dStar = 6 * (m : ℝ) * r / dStar := by
      ring
    linarith
  obtain ⟨_, hmov⟩ := distance_margin_stability (G_mv := G_mv) hm hmk hProj_t hProj_next hS_star
    hr_norm hsmall1 hsmall2
  refine ⟨hsmall1, hsmall2, hB_le, fun P hmargin S hS ↦ ?_⟩
  exact hmov P (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hB_le) hmargin) S hS

/-- Second-best objective gap `g_t = F_t(S_star) - max_{|S| = m, S ≠ S_star} F_t(S)` in `EReal`
(with `⊤` when `S_star` is the unique `m`-subset). -/
def secondBestGap (f : Finset V → EReal) (m : ℕ) (S_star : Finset V) : EReal :=
  ⨅ (S : Finset V) (_ : S.card = m) (_ : S ≠ S_star), (f S_star - f S)

/-- Corollary 3.6 (`\label{cor:average_case}`), deterministic gap bound: under the hypotheses of
Theorem 3.4, if `argmaxConfig (undersampledObj Proj_next) m ≠ {S_star}`, then
`secondBestGap (undersampledObj Proj_t) m S_star ≤ (B_t : EReal)`. -/
theorem second_best_gap_le_budget {Proj_t Proj_next : Matrix V V ℝ}
    {K m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ K) (hmn : m ≤ Fintype.card V)
    (hProj_t : IsRankKOrthProj Proj_t K) (hProj_next : IsRankKOrthProj Proj_next K)
    {S_star : Finset V} (hS_star : S_star ∈ argmaxConfig (undersampledObj Proj_t) m)
    {r : ℝ} (hr_norm : ‖Proj_t - Proj_next‖ ≤ r)
    (hsmall1 : r ≤
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue / 2)
    (hsmall2 :
      have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
      let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
        (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
      let dStar := (compressedProj Proj_t S_star).det
      r ≤ dStar * Real.exp (-perturbationTermOne m r lamStar) / 2)
    (hne_singleton : argmaxConfig (undersampledObj Proj_next) m ≠ {S_star}) :
    have : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
    let lamStar := (Matrix.isHermitian_iff_isSymm.mpr
      (compressedProj_isSymm hProj_t.1 S_star)).minEigenvalue
    let dStar := (compressedProj Proj_t S_star).det
    secondBestGap (undersampledObj Proj_t) m S_star ≤
      (perturbationBudget m r lamStar dStar : EReal) := by
  have hne_star : Nonempty S_star := (Finset.card_pos.mp (hS_star.1 ▸ hm)).coe_sort
  have hdStar_pos : 0 < (compressedProj Proj_t S_star).det :=
    (nondegenerate_undersampled hProj_t hmk).2 S_star hS_star |>.1
  obtain ⟨ha, _⟩ := distance_margin_stability (G_mv := (⊤ : SimpleGraph V)) hm hmk
    hProj_t hProj_next hS_star hr_norm hsmall1 hsmall2
  obtain ⟨S₀, hS₀⟩ := argmaxConfig_nonempty (undersampledObj Proj_next) hmn
  have hex_ne : ∃ S ∈ argmaxConfig (undersampledObj Proj_next) m, S ≠ S_star := by
    by_contra hall
    push Not at hall
    apply hne_singleton
    ext S
    simp only [Set.mem_singleton_iff]
    refine ⟨hall S, fun h ↦ ?_⟩
    subst h
    have hS₀_eq : S₀ = S := hall S₀ hS₀
    exact hS₀_eq ▸ hS₀
  obtain ⟨S, hS, hS_ne⟩ := hex_ne
  obtain ⟨hCS_pos, hloss⟩ := ha S hS
  have hgap_le : secondBestGap (undersampledObj Proj_t) m S_star ≤
      undersampledObj Proj_t S_star - undersampledObj Proj_t S :=
    iInf_le_of_le S (iInf_le_of_le hS.1 (iInf_le_of_le hS_ne le_rfl))
  rw [undersampledObj_of_det_pos hdStar_pos, undersampledObj_of_det_pos hCS_pos,
    ← EReal.coe_sub] at hgap_le
  exact hgap_le.trans (EReal.coe_le_coe_iff.mpr hloss)

/-- Corollary 3.6 (`\label{cor:average_case}`), probabilistic persistence bound: on a probability
space `(Ω, ℙ)`, if the hypotheses of Theorem 3.4 hold almost surely with `B_t ≤ L * ε` almost
surely and `ℙ {ω | g_t(ω) ≤ x} ≤ ENNReal.ofReal (C * x ^ c)` for `0 ≤ x ≤ x₀`, then for
`0 < ε ≤ x₀ / L` (with `0 < L`), `ℙ {ω | argmax F_{t+1}(ω) ≠ {S_star(ω)}} ≤
ENNReal.ofReal (C * (L * ε) ^ c)`. -/
theorem prob_argmax_ne_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.ProbabilityMeasure Ω)
    {Proj_t Proj_next : Ω → Matrix V V ℝ} {S_star : Ω → Finset V} {r : Ω → ℝ}
    {K m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ K) (hmn : m ≤ Fintype.card V)
    {C c L x₀ ε : ℝ} (hL : 0 < L) (hε_pos : 0 < ε) (hε_le : ε ≤ x₀ / L)
    (ha_proj_t : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω), IsRankKOrthProj (Proj_t ω) K)
    (ha_proj_next : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω), IsRankKOrthProj (Proj_next ω) K)
    (ha_star : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω),
      S_star ω ∈ argmaxConfig (undersampledObj (Proj_t ω)) m)
    (ha_norm : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω), ‖Proj_t ω - Proj_next ω‖ ≤ r ω)
    (ha_small1 : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω), ∀ hcard : (S_star ω).card = m,
      ∀ hHerm : (compressedProj (Proj_t ω) (S_star ω)).IsHermitian,
      have : Nonempty (S_star ω) := (Finset.card_pos.mp (hcard ▸ hm)).coe_sort
      r ω ≤ hHerm.minEigenvalue / 2)
    (ha_small2 : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω), ∀ hcard : (S_star ω).card = m,
      ∀ hHerm : (compressedProj (Proj_t ω) (S_star ω)).IsHermitian,
      have : Nonempty (S_star ω) := (Finset.card_pos.mp (hcard ▸ hm)).coe_sort
      let lamStar := hHerm.minEigenvalue
      let dStar := (compressedProj (Proj_t ω) (S_star ω)).det
      r ω ≤ dStar * Real.exp (-perturbationTermOne m (r ω) lamStar) / 2)
    (ha_budget : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω), ∀ hcard : (S_star ω).card = m,
      ∀ hHerm : (compressedProj (Proj_t ω) (S_star ω)).IsHermitian,
      have : Nonempty (S_star ω) := (Finset.card_pos.mp (hcard ▸ hm)).coe_sort
      let lamStar := hHerm.minEigenvalue
      let dStar := (compressedProj (Proj_t ω) (S_star ω)).det
      perturbationBudget m (r ω) lamStar dStar ≤ L * ε)
    (htail : ∀ x : ℝ, 0 ≤ x → x ≤ x₀ →
      (ℙ : MeasureTheory.Measure Ω)
          {ω | secondBestGap (undersampledObj (Proj_t ω)) m (S_star ω) ≤ (x : EReal)} ≤
        ENNReal.ofReal (C * x ^ c)) :
    (ℙ : MeasureTheory.Measure Ω)
        {ω | argmaxConfig (undersampledObj (Proj_next ω)) m ≠ {S_star ω}} ≤
      ENNReal.ofReal (C * (L * ε) ^ c) := by
  have hLe_nonneg : 0 ≤ L * ε := mul_nonneg hL.le hε_pos.le
  have hLe_le : L * ε ≤ x₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp hε_le
  have ha_impl : ∀ᵐ ω ∂(ℙ : MeasureTheory.Measure Ω),
      argmaxConfig (undersampledObj (Proj_next ω)) m ≠ {S_star ω} →
        secondBestGap (undersampledObj (Proj_t ω)) m (S_star ω) ≤ ((L * ε : ℝ) : EReal) := by
    filter_upwards [ha_proj_t, ha_proj_next, ha_star, ha_norm, ha_small1, ha_small2, ha_budget]
      with ω hPt hPn hS hnorm hs1 hs2 hb hne
    have hgap := second_best_gap_le_budget hm hmk hmn hPt hPn hS hnorm (hs1 hS.1 _) (hs2 hS.1 _)
      hne
    exact hgap.trans (EReal.coe_le_coe_iff.mpr (hb hS.1 _))
  have hsub : (ℙ : MeasureTheory.Measure Ω)
      {ω | argmaxConfig (undersampledObj (Proj_next ω)) m ≠ {S_star ω}} ≤
      (ℙ : MeasureTheory.Measure Ω)
        {ω | secondBestGap (undersampledObj (Proj_t ω)) m (S_star ω) ≤ ((L * ε : ℝ) : EReal)} :=
    MeasureTheory.measure_mono_ae ha_impl
  exact hsub.trans (htail (L * ε) hLe_nonneg hLe_le)

end MainTheorem

end Papers.arxiv_2610_08152
