module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, "Non-Intrusive Balancing
   for Data-Driven Model Reduction with Oblique Projections", arXiv:2610.15219 (v1),
   https://arxiv.org/abs/2610.15219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Papers.arxiv_2610_15219.LinearGramians

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Balanced Truncation Deviation Bounds, Residual Wedin Inequality, and Encoder Duality

Formalizes Subsection 2.1.1 and Appendix A of Padovan (2026, `arXiv:2610.15219v1`) under standard
Lean axioms:
* **Gramian residuals & Weyl bounds (`L443–451`, `L485`, `L1035–1041`)**: `gramianResidualSq`,
  `gramianResidual`, `gramianResidual_orthProjRange_mul_transpose`,
  `gramianResidual_eq_zero_iff_range_le`, `hankel_perturbation_spectralNorm_le`,
  `weyl_hankel_singularValue_bound`, and `weyl_hankel_singularValue_bound_of_factor`.
* **Residual Wedin & Theorem 1 (`L439–486`, `L1044–1077`)**: `residual_wedin_sinTheta_bound`,
  `hankel_singularSubspace_sinTheta_bound`, `balanced_truncation_bounds`,
  `exact_balanced_truncation_recovery`, `weightedNorm_dual_isGreatest`, and
  `balanced_truncation_bounds_fin_two_witness`.

## Source correspondence
* `manuscript.tex`: `Theorem 1`, `\eqref{eq:weyl_bound}`,
  `\eqref{eq:sin_theta_bound}`, dual norm (`L439–486`), and `Appendix A`, `\eqref{eq:wedin}`
  (`L1032–1077`).
-/

public section

namespace Papers.arxiv_2610_15219

open scoped InnerProductSpace Matrix

/-! ### 1. Gramian Projection Residuals and Hankel Weyl Bounds (`L443–451`, `L485`) -/

section GramianResidualsAndWeyl

variable {n l q qR qO qO' : ℕ}

/-- Squared Gramian projection residual `δ² = ‖(I - P) W (I - P)‖` in spectral norm. -/
noncomputable def gramianResidualSq (P W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.spectralNorm ((1 - P) * W * (1 - P))

/-- Definitional expansion of `gramianResidualSq`. -/
theorem gramianResidualSq_def (P W : Matrix (Fin n) (Fin n) ℝ) :
    gramianResidualSq P W = Matrix.spectralNorm ((1 - P) * W * (1 - P)) := by rfl

/-- Nonnegativity of `gramianResidualSq`. -/
theorem gramianResidualSq_nonneg (P W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ gramianResidualSq P W := Matrix.spectralNorm_nonneg _

/-- Gramian projection residual `δ = ‖(I - P) W (I - P)‖^{1/2}`. -/
noncomputable def gramianResidual (P W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (gramianResidualSq P W)

/-- Definitional expansion of `gramianResidual`. -/
theorem gramianResidual_def (P W : Matrix (Fin n) (Fin n) ℝ) :
    gramianResidual P W = Real.sqrt (gramianResidualSq P W) := by rfl

/-- Nonnegativity of `gramianResidual`. -/
theorem gramianResidual_nonneg (P W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ gramianResidual P W := Real.sqrt_nonneg _

/-- Factorized Gramian residual: `gramianResidual (orthProjRange X₀) (Z Zᵀ) = ‖(I - Π) Z‖`. -/
theorem gramianResidual_orthProjRange_mul_transpose (X₀ : Matrix (Fin n) (Fin l) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) : gramianResidual (orthProjRange X₀) (Z * Zᵀ) =
      Matrix.spectralNorm ((1 - orthProjRange X₀) * Z) := by
  let P := orthProjRange X₀
  have hprod : (1 - P) * (Z * Zᵀ) * (1 - P) = ((1 - P) * Z) * ((1 - P) * Z)ᵀ := by
    rw [Matrix.transpose_mul, (isSymm_one_sub_orthProjRange X₀).eq]; simp only [P, Matrix.mul_assoc]
  rw [gramianResidual_def, gramianResidualSq_def, hprod, Matrix.spectralNorm_mul_transpose_self,
    Real.sqrt_sq (Matrix.spectralNorm_nonneg _)]

/-- Vanishing-residual characterization: `gramianResidual (orthProjRange X₀) (Z Zᵀ) = 0` holds if
and only if `range(Z Zᵀ) ≤ range(X₀)`. -/
theorem gramianResidual_eq_zero_iff_range_le (X₀ : Matrix (Fin n) (Fin l) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) : gramianResidual (orthProjRange X₀) (Z * Zᵀ) = 0 ↔
      LinearMap.range (Z * Zᵀ).mulVecLin ≤ LinearMap.range X₀.mulVecLin := by
  rw [gramianResidual_orthProjRange_mul_transpose, Matrix.spectralNorm_eq_zero_iff]
  refine ⟨fun hZ ↦ ?_, fun hsub ↦ ?_⟩
  · have hPZ : Z = X₀ * (X₀.pinv * Z) :=
      (sub_eq_zero.mp (by simpa only [Matrix.sub_mul, Matrix.one_mul] using hZ)).trans
        (by rw [orthProjRange_def, Matrix.mul_assoc])
    rintro _ ⟨v, rfl⟩; refine ⟨(X₀.pinv * Z * Zᵀ) *ᵥ v, ?_⟩
    change X₀ *ᵥ ((X₀.pinv * Z * Zᵀ) *ᵥ v) = (Z * Zᵀ) *ᵥ v
    calc X₀ *ᵥ ((X₀.pinv * Z * Zᵀ) *ᵥ v)
        = ((X₀ * (X₀.pinv * Z)) * Zᵀ) *ᵥ v := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Z * Zᵀ) *ᵥ v := by rw [← hPZ]
  · let P := 1 - orthProjRange X₀
    have hPZZ : P * (Z * Zᵀ) = 0 := by
      rw [← Matrix.ext_iff]; intro i j
      obtain ⟨c, hc⟩ := hsub ⟨Pi.single j (1 : ℝ), rfl⟩
      change X₀ *ᵥ c = (Z * Zᵀ) *ᵥ Pi.single j 1 at hc
      have hcol : ((P * (Z * Zᵀ)) *ᵥ Pi.single j (1 : ℝ)) i = 0 := by
        rw [← Matrix.mulVec_mulVec, ← hc, Matrix.mulVec_mulVec,
          one_sub_orthProjRange_mul_eq_zero X₀, Matrix.zero_mulVec, Pi.zero_apply]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
    have hgram : (P * Z) * (P * Z)ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc (P * Z), Matrix.mul_assoc P Z Zᵀ, hPZZ,
        Matrix.zero_mul]
    have hsq : Matrix.spectralNorm (P * Z) ^ 2 = 0 := by
      rw [← Matrix.spectralNorm_mul_transpose_self, hgram, Matrix.spectralNorm_zero]
    exact (Matrix.spectralNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hsq)

/-- Hankel perturbation spectral-norm bound `‖(Π Y)ᵀ X - Yᵀ X‖ ≤ δ_O δ_R`. -/
theorem hankel_perturbation_spectralNorm_le (X : Matrix (Fin n) (Fin qR) ℝ)
    (Y : Matrix (Fin n) (Fin qO) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ) :
    Matrix.spectralNorm ((orthProjRange X₀ * Y)ᵀ * X - Yᵀ * X) ≤
      gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
        gramianResidual (orthProjRange X₀) (X * Xᵀ) := by
  let Q := 1 - orthProjRange X₀
  have hdiff : (orthProjRange X₀ * Y)ᵀ * X - Yᵀ * X = -((Q * Y)ᵀ * (Q * X)) := by
    dsimp only [Q]; rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_orthProjRange X₀).eq,
      (isSymm_one_sub_orthProjRange X₀).eq, Matrix.mul_assoc Yᵀ (1 - orthProjRange X₀),
      ← Matrix.mul_assoc (1 - orthProjRange X₀), one_sub_orthProjRange_mul_self X₀]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc, neg_sub]
  rw [hdiff, Matrix.spectralNorm_neg, gramianResidual_orthProjRange_mul_transpose,
    gramianResidual_orthProjRange_mul_transpose]
  exact (Matrix.spectralNorm_mul_le _ _).trans_eq (by rw [Matrix.spectralNorm_transpose])

/-- Weyl Hankel singular-value perturbation bound `|σ_k((Π Y)ᵀ X) - σ_k(Yᵀ X)| ≤ δ_O δ_R`. -/
theorem weyl_hankel_singularValue_bound (X : Matrix (Fin n) (Fin qR) ℝ)
    (Y : Matrix (Fin n) (Fin qO) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) :
    |((orthProjRange X₀ * Y)ᵀ * X).singularValue k - (Yᵀ * X).singularValue k| ≤
      gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
        gramianResidual (orthProjRange X₀) (X * Xᵀ) :=
  (Matrix.abs_singularValue_sub_le _ _ k).trans (hankel_perturbation_spectralNorm_le X Y X₀)

/-- Weyl Hankel singular-value bound for any projected-Gramian factor `Y'` satisfying
`Y' Y'ᵀ = Π (Y Yᵀ) Π`. -/
theorem weyl_hankel_singularValue_bound_of_factor (X : Matrix (Fin n) (Fin qR) ℝ)
    (Y : Matrix (Fin n) (Fin qO) ℝ) (X₀ : Matrix (Fin n) (Fin l) ℝ)
    {Y' : Matrix (Fin n) (Fin qO') ℝ}
    (hY' : Y' * Y'ᵀ = orthProjRange X₀ * (Y * Yᵀ) * orthProjRange X₀) (k : ℕ) :
    |(Y'ᵀ * X).singularValue k - (Yᵀ * X).singularValue k| ≤
      gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
        gramianResidual (orthProjRange X₀) (X * Xᵀ) := by
  have hgram : Y' * Y'ᵀ = (orthProjRange X₀ * Y) * (orthProjRange X₀ * Y)ᵀ := by
    rw [Matrix.transpose_mul, (isSymm_orthProjRange X₀).eq]; simpa only [Matrix.mul_assoc] using hY'
  rw [singularValue_hankel_eq_of_mul_transpose_eq X hgram k]
  exact weyl_hankel_singularValue_bound X Y X₀ k

end GramianResidualsAndWeyl

/-! ### 2. Residual Wedin `sin θ` Theorem (`eq:wedin`, `L1044–1050`) -/

private lemma mul_toEuclideanLin_apply' {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply' {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma spectralNorm_mul_orth_le {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin r) ℝ} (hQ : Q.IsOrthonormalCols) :
    Matrix.spectralNorm (M * Q) ≤ Matrix.spectralNorm M :=
  (Matrix.spectralNorm_mul_le M Q).trans <|
    (mul_le_mul_of_nonneg_left hQ.spectralNorm_le_one (Matrix.spectralNorm_nonneg M)).trans_eq
      (mul_one _)

private lemma spectralNorm_transpose_orth_mul_le {m n r : ℕ} {Q : Matrix (Fin m) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.spectralNorm (Qᵀ * M) ≤ Matrix.spectralNorm M := by
  rw [← Matrix.spectralNorm_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact (spectralNorm_mul_orth_le Mᵀ hQ).trans_eq (Matrix.spectralNorm_transpose M)

private lemma spectralNorm_diagonal_le {m : ℕ} {d : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ k : Fin m, |d k| ≤ c) : Matrix.spectralNorm (Matrix.diagonal d) ≤ c := by
  rw [Matrix.spectralNorm_le_iff hc]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
  have hk : ((Matrix.diagonal d).toEuclideanLin x).ofLp k = d k * x.ofLp k :=
    Matrix.mulVec_diagonal d x.ofLp k
  change ‖((Matrix.diagonal d).toEuclideanLin x).ofLp k‖ ^ 2 ≤ c ^ 2 * ‖x.ofLp k‖ ^ 2
  rw [hk, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hc] using hd k))
    (sq_nonneg _)

private lemma diagonal_mul_inv_eq_one {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; exact mul_inv_cancel₀ (hd i).ne'

private lemma sin_maxPrincipalAngleMat_of_isOrthonormalCols {m r : ℕ}
    {A B : Matrix (Fin m) (Fin r) ℝ} (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) :
    Real.sin (maxPrincipalAngleMat A B) = Matrix.spectralNorm ((1 - A * Aᵀ) * B) := by
  rw [sin_maxPrincipalAngleMat_eq_spectralNorm hA.mulVec_injective hB.mulVec_injective,
    orthProjRange_eq_mul_transpose_of_isOrthonormalCols hA, Matrix.isOrthonormalCols_iff.mp hB,
    Matrix.posSemidefRpow_one_matrix, Matrix.mul_one]

private lemma eval_mul_topColumns_V {qO qR k₀ r : ℕ} {D : Matrix.CompactSVD qO qR k₀}
    (hr : r ≤ k₀) (hDV : D.V.IsOrthonormalCols) : D.eval * topColumns r hr D.V =
      topColumns r hr D.U * Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
  have hV := Matrix.isOrthonormalCols_iff.mp hDV
  have hR : ∀ (k : Fin k₀) (j₀ : Fin r),
      (D.Vᵀ * topColumns r hr D.V) k j₀ = if k = Fin.castLE hr j₀ then 1 else 0 := fun k j₀ ↦ by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, topColumns_apply, Matrix.one_apply] using
      congrFun (congrFun hV k) (Fin.castLE hr j₀)
  rw [Matrix.CompactSVD.eval_def, Matrix.mul_assoc, ← Matrix.ext_iff]; intro a j₀
  rw [Matrix.mul_diagonal, topColumns_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, hR, mul_ite, mul_one, mul_zero]; simp

private lemma transpose_eval_mul_topColumns_U {qO qR k₀ r : ℕ} {D : Matrix.CompactSVD qO qR k₀}
    (hr : r ≤ k₀) (hDU : D.U.IsOrthonormalCols) : D.evalᵀ * topColumns r hr D.U =
      topColumns r hr D.V * Matrix.diagonal fun i : Fin r ↦ D.s (Fin.castLE hr i) := by
  rw [← Matrix.CompactSVD.transpose_eval]
  simpa only [Matrix.CompactSVD.transpose_V, Matrix.CompactSVD.transpose_U,
    Matrix.CompactSVD.transpose_s] using eval_mul_topColumns_V (D := D.transpose) hr hDU

private lemma singularValue_sub_one_le_top_s {m k r : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    {D : Matrix.CompactSVD m k (min m k)} (hD : D.IsOrderedThinSVD A)
    (hr_pos : 1 ≤ r) (hr : r ≤ min m k) (i : Fin r) :
    A.singularValue (r - 1) ≤ D.s (Fin.castLE hr i) := by
  have hDc := (Matrix.CompactSVD.isOrderedThinSVD_def D A).mp hD
  let i_last : Fin r := ⟨r - 1, Nat.sub_lt hr_pos zero_lt_one⟩
  have hlast : D.s (Fin.castLE hr i_last) = A.singularValue (r - 1) := by
    rw [hD.singularValues_eq (Fin.castLE hr i_last), Matrix.singularValue_def]; rfl
  exact hlast ▸ hDc.2 (Nat.le_sub_one_of_lt i.isLt)

/-- Residual Wedin `sin θ` theorem: for ordered thin SVDs of `H` and `H'` with positive
singular-value gap `ε = σ_{r-1}(H') - σ_r(H) > 0`, the maximum principal-angle sines of the
leading `r` left and right singular subspaces satisfy
`max(sin θ_max(U_r, U'_r), sin θ_max(V_r, V'_r)) ≤ ε⁻¹ * max(‖(H - H') V'_r‖, ‖(H - H')ᵀ U'_r‖)`.
-/
theorem residual_wedin_sinTheta_bound {qO qR r : ℕ} {H H' : Matrix (Fin qO) (Fin qR) ℝ}
    {D D' : Matrix.CompactSVD qO qR (min qO qR)} (hD : D.IsOrderedThinSVD H)
    (hD' : D'.IsOrderedThinSVD H') (hr_pos : 1 ≤ r) (hr : r ≤ min qO qR)
    (hε : 0 < H'.singularValue (r - 1) - H.singularValue r) :
    max (Real.sin (maxPrincipalAngleMat (topColumns r hr D.U) (topColumns r hr D'.U)))
        (Real.sin (maxPrincipalAngleMat (topColumns r hr D.V) (topColumns r hr D'.V))) ≤
      (H'.singularValue (r - 1) - H.singularValue r)⁻¹ *
        max (Matrix.spectralNorm ((H - H') * topColumns r hr D'.V))
            (Matrix.spectralNorm ((H - H')ᵀ * topColumns r hr D'.U)) := by
  have hDc := (Matrix.CompactSVD.isOrderedThinSVD_def D H).mp hD
  have hD'c := (Matrix.CompactSVD.isOrderedThinSVD_def D' H').mp hD'
  let U_r := topColumns r hr D.U; let V_r := topColumns r hr D.V
  let U' := topColumns r hr D'.U; let V' := topColumns r hr D'.V
  let d' : Fin r → ℝ := fun i ↦ D'.s (Fin.castLE hr i)
  have hU_r := isOrthonormalCols_topColumns hr hDc.1.1
  have hV_r := isOrthonormalCols_topColumns hr hDc.1.2.1
  have hU' := isOrthonormalCols_topColumns hr hD'c.1.1
  have hV' := isOrthonormalCols_topColumns hr hD'c.1.2.1
  obtain ⟨U_perp, hUp_orth, hU_Up, hU_sum⟩ := Matrix.exists_isOrthonormalCols_compl hU_r
  obtain ⟨V_perp, hVp_orth, hV_Vp, hV_sum⟩ := Matrix.exists_isOrthonormalCols_compl hV_r
  have hUp_U : U_perpᵀ * U_r = 0 := by
    rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose, hU_Up]
  have hVp_V : V_perpᵀ * V_r = 0 := by
    rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_transpose, hV_Vp]
  let M₂ := U_perpᵀ * H * V_perp
  have hUp_H : U_perpᵀ * H = M₂ * V_perpᵀ := by
    have h0 : U_perpᵀ * H * V_r = 0 := by
      rw [Matrix.mul_assoc, hDc.1.2.2.2, eval_mul_topColumns_V hr hDc.1.2.1, ← Matrix.mul_assoc,
        hUp_U, Matrix.zero_mul]
    rw [← Matrix.mul_one (U_perpᵀ * H), ← hV_sum, Matrix.mul_add, ← Matrix.mul_assoc, h0,
      Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
  have hVp_HT : V_perpᵀ * Hᵀ = M₂ᵀ * U_perpᵀ := by
    have h0 : V_perpᵀ * Hᵀ * U_r = 0 := by
      rw [Matrix.mul_assoc, hDc.1.2.2.2, transpose_eval_mul_topColumns_U hr hDc.1.1,
        ← Matrix.mul_assoc, hVp_V, Matrix.zero_mul]
    rw [← Matrix.mul_one (V_perpᵀ * Hᵀ), ← hU_sum, Matrix.mul_add, ← Matrix.mul_assoc, h0,
      Matrix.zero_mul, zero_add]
    simp only [M₂, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hM₂_norm : Matrix.spectralNorm M₂ ≤ H.singularValue r := by
    let s_tail : Fin (min qO qR) → ℝ := fun k ↦ if (k : ℕ) < r then 0 else D.s k
    have htail_eq : (U_perpᵀ * D.U) * Matrix.diagonal D.s =
        (U_perpᵀ * D.U) * Matrix.diagonal s_tail := by
      rw [← Matrix.ext_iff]; intro i k; simp only [Matrix.mul_diagonal]
      by_cases hk : (k : ℕ) < r
      · have hcol0 : (U_perpᵀ * D.U) i k = 0 := by
          simpa [U_r, Matrix.mul_apply, topColumns_apply] using
            congrFun (congrFun hUp_U i) ⟨k.1, hk⟩
        simp [s_tail, hk, hcol0]
      · simp [s_tail, hk]
    have hM₂_tail : M₂ = U_perpᵀ * (D.U * Matrix.diagonal s_tail * D.Vᵀ) * V_perp := by
      dsimp only [M₂]; rw [hDc.1.2.2.2, Matrix.CompactSVD.eval_def]
      calc U_perpᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) * V_perp
          = ((U_perpᵀ * D.U) * Matrix.diagonal D.s) * D.Vᵀ * V_perp := by simp [Matrix.mul_assoc]
        _ = U_perpᵀ * (D.U * Matrix.diagonal s_tail * D.Vᵀ) * V_perp := by
            rw [htail_eq]; simp [Matrix.mul_assoc]
    have hst_le : ∀ k : Fin (min qO qR), |s_tail k| ≤ H.singularValue r := fun k ↦ by
      by_cases hk : (k : ℕ) < r
      · simp [s_tail, hk, Matrix.singularValue_nonneg]
      · have hr_le : r ≤ (k : ℕ) := Nat.le_of_not_lt hk
        let r_fin : Fin (min qO qR) := ⟨r, lt_of_le_of_lt hr_le k.isLt⟩
        have hr_sv := (hD.singularValues_eq r_fin).trans (Matrix.singularValue_def H r).symm
        simp only [s_tail, hk, ↓reduceIte]
        rw [abs_of_nonneg (hDc.1.2.2.1 k), ← hr_sv]; exact hDc.2 hr_le
    rw [hM₂_tail]; refine (Matrix.spectralNorm_transpose_mul_mul_le hUp_orth hVp_orth _).trans ?_
    rw [hDc.1.2.1.spectralNorm_mul_transpose_right, hDc.1.1.spectralNorm_mul_left]
    exact spectralNorm_diagonal_le (Matrix.singularValue_nonneg H r) hst_le
  let X_U := U_perpᵀ * U'; let X_V := V_perpᵀ * V'
  let S' := Matrix.diagonal d'; let S'_inv := Matrix.diagonal fun i : Fin r ↦ (d' i)⁻¹
  let σ_min := H'.singularValue (r - 1)
  have hd'_ge : ∀ i : Fin r, σ_min ≤ d' i := singularValue_sub_one_le_top_s hD' hr_pos hr
  have hσ_pos : 0 < σ_min := lt_of_le_of_lt (Matrix.singularValue_nonneg H r) (sub_pos.mp hε)
  have hd'_pos : ∀ i : Fin r, 0 < d' i := fun i ↦ lt_of_lt_of_le hσ_pos (hd'_ge i)
  have hS_inv_norm : Matrix.spectralNorm S'_inv ≤ σ_min⁻¹ :=
    spectralNorm_diagonal_le (inv_nonneg.mpr hσ_pos.le) fun i ↦ by
      rw [abs_of_pos (inv_pos.mpr (hd'_pos i))]; exact inv_anti₀ hσ_pos (hd'_ge i)
  let μ := max (Matrix.spectralNorm X_U) (Matrix.spectralNorm X_V)
  let ρ := max (Matrix.spectralNorm ((H - H') * V')) (Matrix.spectralNorm ((H - H')ᵀ * U'))
  have hstep : ∀ {s : ℕ} (X₀ B : Matrix (Fin s) (Fin r) ℝ),
      X₀ * S' = B → Matrix.spectralNorm B ≤ H.singularValue r * μ + ρ →
      σ_min * Matrix.spectralNorm X₀ ≤ H.singularValue r * μ + ρ := fun X₀ B hXB hB ↦ by
    have h1 : Matrix.spectralNorm X₀ ≤ Matrix.spectralNorm B * σ_min⁻¹ := by
      rw [← Matrix.mul_one X₀, ← diagonal_mul_inv_eq_one hd'_pos, ← Matrix.mul_assoc, hXB]
      exact (Matrix.spectralNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hS_inv_norm (Matrix.spectralNorm_nonneg _))
    have hm := mul_le_mul_of_nonneg_left h1 hσ_pos.le
    rw [← mul_assoc, mul_comm σ_min (Matrix.spectralNorm B), mul_assoc,
      mul_inv_cancel₀ hσ_pos.ne', mul_one] at hm; exact hm.trans hB
  have hH'V : H' * V' = U' * S' := by rw [hD'c.1.2.2.2]; exact eval_mul_topColumns_V hr hD'c.1.2.1
  have hH'U : H'ᵀ * U' = V' * S' := by
    rw [hD'c.1.2.2.2]; exact transpose_eval_mul_topColumns_U hr hD'c.1.1
  have hXU_id : X_U * S' = M₂ * X_V - U_perpᵀ * ((H - H') * V') := by
    rw [Matrix.mul_assoc U_perpᵀ U' S', ← hH'V,
      show H' * V' = H * V' - (H - H') * V' by rw [Matrix.sub_mul, sub_sub_cancel],
      Matrix.mul_sub, ← Matrix.mul_assoc U_perpᵀ H, hUp_H, Matrix.mul_assoc]
  have hXV_id : X_V * S' = M₂ᵀ * X_U - V_perpᵀ * ((H - H')ᵀ * U') := by
    rw [Matrix.mul_assoc V_perpᵀ V' S', ← hH'U,
      show H'ᵀ * U' = Hᵀ * U' - (H - H')ᵀ * U' by
        rw [Matrix.transpose_sub, Matrix.sub_mul, sub_sub_cancel],
      Matrix.mul_sub, ← Matrix.mul_assoc V_perpᵀ Hᵀ, hVp_HT, Matrix.mul_assoc]
  have hXU_bound := hstep X_U _ hXU_id <| (Matrix.spectralNorm_sub_le _ _).trans <| add_le_add
    ((Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul hM₂_norm (le_max_right _ _)
      (Matrix.spectralNorm_nonneg _) (Matrix.singularValue_nonneg H r)))
    ((spectralNorm_transpose_orth_mul_le hUp_orth _).trans (le_max_left _ _))
  have hXV_bound := hstep X_V _ hXV_id <| (Matrix.spectralNorm_sub_le _ _).trans <| add_le_add
    ((Matrix.spectralNorm_mul_le _ _).trans (by
      rw [Matrix.spectralNorm_transpose]
      exact mul_le_mul hM₂_norm (le_max_left _ _) (Matrix.spectralNorm_nonneg _)
        (Matrix.singularValue_nonneg H r)))
    ((spectralNorm_transpose_orth_mul_le hVp_orth _).trans (le_max_right _ _))
  have hμ_ineq : (σ_min - H.singularValue r) * μ ≤ ρ := by
    have hmax : σ_min * μ ≤ H.singularValue r * μ + ρ := by
      rcases max_cases (Matrix.spectralNorm X_U) (Matrix.spectralNorm X_V) with ⟨h, _⟩ | ⟨h, _⟩
      · simpa only [μ, h] using hXU_bound
      · simpa only [μ, h] using hXV_bound
    linarith
  rw [sin_maxPrincipalAngleMat_of_isOrthonormalCols hU_r hU', (eq_sub_of_add_eq' hU_sum).symm,
    Matrix.mul_assoc, hUp_orth.spectralNorm_mul_left,
    sin_maxPrincipalAngleMat_of_isOrthonormalCols hV_r hV', (eq_sub_of_add_eq' hV_sum).symm,
    Matrix.mul_assoc, hVp_orth.spectralNorm_mul_left]
  exact (le_inv_mul_iff₀ hε).mpr (by simpa only [mul_comm] using hμ_ineq)

/-- Hankel singular-subspace `sin θ` bound: for `H = Yᵀ X` and `H̃ = (Π Y)ᵀ X` with
`Π = orthProjRange X₀` and `0 < σ_{r-1}(H̃) - σ_r(H)`, both `sin θ_max(U_r, Ũ_r)` and
`sin θ_max(V_r, Ṽ_r)` are bounded by `ε⁻¹ * δ_O * δ_R`. -/
theorem hankel_singularSubspace_sinTheta_bound {n qO qR l r : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} {Y : Matrix (Fin n) (Fin qO) ℝ} (X₀ : Matrix (Fin n) (Fin l) ℝ)
    {D D' : Matrix.CompactSVD qO qR (min qO qR)} (hD : D.IsOrderedThinSVD (Yᵀ * X))
    (hD' : D'.IsOrderedThinSVD ((orthProjRange X₀ * Y)ᵀ * X)) (hr_pos : 1 ≤ r)
    (hr : r ≤ min qO qR)
    (hε : 0 < ((orthProjRange X₀ * Y)ᵀ * X).singularValue (r - 1) - (Yᵀ * X).singularValue r) :
    max (Real.sin (maxPrincipalAngleMat (topColumns r hr D.U) (topColumns r hr D'.U)))
        (Real.sin (maxPrincipalAngleMat (topColumns r hr D.V) (topColumns r hr D'.V))) ≤
      (((orthProjRange X₀ * Y)ᵀ * X).singularValue (r - 1) - (Yᵀ * X).singularValue r)⁻¹ *
        (gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
          gramianResidual (orthProjRange X₀) (X * Xᵀ)) := by
  have hD'c := (Matrix.CompactSVD.isOrderedThinSVD_def D' _).mp hD'
  have hΔ : Matrix.spectralNorm (Yᵀ * X - (orthProjRange X₀ * Y)ᵀ * X) ≤
      gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
        gramianResidual (orthProjRange X₀) (X * Xᵀ) := by
    rw [Matrix.spectralNorm_sub_rev]; exact hankel_perturbation_spectralNorm_le X Y X₀
  have hR := (spectralNorm_mul_orth_le _ (isOrthonormalCols_topColumns hr hD'c.1.2.1)).trans hΔ
  have hL := (spectralNorm_mul_orth_le _ (isOrthonormalCols_topColumns hr hD'c.1.1)).trans
    ((Matrix.spectralNorm_transpose _).trans_le hΔ)
  exact (residual_wedin_sinTheta_bound hD hD' hr_pos hr hε).trans
    (mul_le_mul_of_nonneg_left (max_le hR hL) (inv_nonneg.mpr hε.le))

/-! ### 3. Theorem 1: Balanced Truncation Bounds and Exact Recovery (`L439–486`, `L1052–1077`) -/

private lemma isUnit_diagonal_of_ne_zero {r : ℕ} {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)

private lemma maxPrincipalAngle_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U₁ U₂ V₁ V₂ : Submodule ℝ E} [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection]
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (hU : U₁ = U₂) (hV : V₁ = V₂) : U₁.maxPrincipalAngle V₁ = U₂.maxPrincipalAngle V₂ := by
  subst hU; subst hV; rfl

private lemma maxPrincipalAngleMat_mul_isUnit {n r₁ r₂ : ℕ}
    (M : Matrix (Fin n) (Fin r₁) ℝ) (N : Matrix (Fin n) (Fin r₂) ℝ)
    {R₁ : Matrix (Fin r₁) (Fin r₁) ℝ} {R₂ : Matrix (Fin r₂) (Fin r₂) ℝ}
    (hR₁ : IsUnit R₁) (hR₂ : IsUnit R₂) :
    maxPrincipalAngleMat (M * R₁) (N * R₂) = maxPrincipalAngleMat M N := by
  have hrange : ∀ {k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) {R : Matrix (Fin k) (Fin k) ℝ},
      IsUnit R → LinearMap.range (A * R).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
    intro k A R hR
    have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
    refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨R.toEuclideanLin x,
      (mul_toEuclideanLin_apply' A R x).symm⟩) fun _ ⟨y, hy⟩ ↦ ⟨R⁻¹.toEuclideanLin y, by
      rw [← hy, mul_toEuclideanLin_apply', ← mul_toEuclideanLin_apply' R R⁻¹ y,
        Matrix.mul_nonsing_inv R hdet, one_toEuclideanLin_apply']⟩
  rw [maxPrincipalAngleMat_def, maxPrincipalAngleMat_def]
  exact maxPrincipalAngle_congr (hrange M hR₁) (hrange N hR₂)

private lemma transpose_mul_mul_topColumns_U {n q qR r : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (Z_O : Matrix (Fin n) (Fin q) ℝ) {D₀ : Matrix.CompactSVD q qR (min q qR)} (hr : r ≤ min q qR)
    (hD₀ : D₀.IsCompactSVD (Z_Oᵀ * X)) : Xᵀ * (Z_O * topColumns r hr D₀.U) =
      topColumns r hr D₀.V * Matrix.diagonal fun i : Fin r ↦ D₀.s (Fin.castLE hr i) := by
  have hD₀c := (Matrix.CompactSVD.isCompactSVD_def D₀ _).mp hD₀
  rw [← Matrix.mul_assoc, show Xᵀ * Z_O = (Z_Oᵀ * X)ᵀ by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose], hD₀c.2.2.2]
  exact transpose_eval_mul_topColumns_U hr hD₀c.1

private lemma pos_topSingularValues_of_gap {n qO qR l r : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} (hWR : (X * Xᵀ).PosDef)
    {Y : Matrix (Fin n) (Fin qO) ℝ} (X₀ : Matrix (Fin n) (Fin l) ℝ)
    {D D' : Matrix.CompactSVD qO qR (min qO qR)} (hD : D.IsOrderedThinSVD (Yᵀ * X))
    (hD' : D'.IsOrderedThinSVD ((orthProjRange X₀ * Y)ᵀ * X)) (hr_pos : 1 ≤ r) (hr : r ≤ min qO qR)
    (hε : 0 < ((orthProjRange X₀ * Y)ᵀ * X).singularValue (r - 1) - (Yᵀ * X).singularValue r) :
    (∀ i : Fin r, 0 < D.s (Fin.castLE hr i)) ∧ (∀ i : Fin r, 0 < D'.s (Fin.castLE hr i)) := by
  have hσ_pos : 0 < ((orthProjRange X₀ * Y)ᵀ * X).singularValue (r - 1) :=
    lt_of_le_of_lt (Matrix.singularValue_nonneg _ r) (sub_pos.mp hε)
  have hrank_lt : r - 1 < ((orthProjRange X₀ * Y)ᵀ * X).rank :=
    (Matrix.singularValue_pos_iff _ _).mp hσ_pos
  have hWR_det : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hWR.isUnit
  have hfactor : (orthProjRange X₀ * Y)ᵀ * X =
      (Yᵀ * X) * (Xᵀ * (X * Xᵀ)⁻¹ * orthProjRange X₀ * X) := by
    rw [Matrix.transpose_mul, (isSymm_orthProjRange X₀).eq]
    calc Yᵀ * orthProjRange X₀ * X
        = Yᵀ * ((X * Xᵀ) * (X * Xᵀ)⁻¹) * orthProjRange X₀ * X := by
          rw [Matrix.mul_nonsing_inv _ hWR_det, Matrix.mul_one]
      _ = (Yᵀ * X) * (Xᵀ * (X * Xᵀ)⁻¹ * orthProjRange X₀ * X) := by simp only [Matrix.mul_assoc]
  have hrank_le : ((orthProjRange X₀ * Y)ᵀ * X).rank ≤ (Yᵀ * X).rank :=
    hfactor ▸ Matrix.rank_mul_le_left _ _
  exact ⟨fun i ↦ (hD.singularValues_pos_iff_lt_rank _).mpr
    (lt_of_le_of_lt (Nat.le_sub_one_of_lt i.isLt) (lt_of_lt_of_le hrank_lt hrank_le)),
    fun i ↦ lt_of_lt_of_le hσ_pos (singularValue_sub_one_le_top_s hD' hr_pos hr i)⟩

private lemma gramian_mul_balancedPsi {n q qR r : ℕ} (X : Matrix (Fin n) (Fin qR) ℝ)
    (Z_O : Matrix (Fin n) (Fin q) ℝ) {D₀ : Matrix.CompactSVD q qR (min q qR)} (hr : r ≤ min q qR)
    (hD₀ : D₀.IsCompactSVD (Z_Oᵀ * X)) (hpos : ∀ i : Fin r, 0 < D₀.s (Fin.castLE hr i)) :
    (X * Xᵀ) * balancedPsi Z_O D₀ hr =
      X * topColumns r hr D₀.V *
        Matrix.diagonal fun i : Fin r ↦ Real.sqrt (D₀.s (Fin.castLE hr i)) := by
  rw [balancedPsi_def, Matrix.mul_assoc X Xᵀ, ← Matrix.mul_assoc Xᵀ,
    transpose_mul_mul_topColumns_U X Z_O hr hD₀]
  calc X * (topColumns r hr D₀.V * Matrix.diagonal (fun i ↦ D₀.s (Fin.castLE hr i)) *
        Matrix.diagonal fun i ↦ (Real.sqrt (D₀.s (Fin.castLE hr i)))⁻¹)
      = X * topColumns r hr D₀.V * ((Matrix.diagonal fun i ↦ D₀.s (Fin.castLE hr i)) *
          Matrix.diagonal fun i ↦ (Real.sqrt (D₀.s (Fin.castLE hr i)))⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = X * topColumns r hr D₀.V *
          Matrix.diagonal fun i : Fin r ↦ Real.sqrt (D₀.s (Fin.castLE hr i)) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 2; funext i
        have hne := (Real.sqrt_pos.mpr (hpos i)).ne'
        field_simp [hne]; exact (Real.sq_sqrt (hpos i).le).symm

/-- Balanced-truncation trial and test subspace bounds: for positive definite `W_R = X Xᵀ`,
`Π = orthProjRange X₀`, `Ỹ = Π Y`, `H = Yᵀ X`, `H̃ = Ỹᵀ X`, ordered thin SVDs `D` and `D'`, and
singular-value gap `ε = σ_{r-1}(H̃) - σ_r(H) > 0`,
`sin θ_max^{W_R⁻¹}(Φ, Φ̃) = sin θ_max(V_r, Ṽ_r) = sin θ_max^{W_R}(Ψ, Ψ̃) ≤ ε⁻¹ * δ_O * δ_R`. -/
theorem balanced_truncation_bounds {n qO qR l r : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} (hWR : (X * Xᵀ).PosDef)
    {Y : Matrix (Fin n) (Fin qO) ℝ} (X₀ : Matrix (Fin n) (Fin l) ℝ)
    {D D' : Matrix.CompactSVD qO qR (min qO qR)} (hD : D.IsOrderedThinSVD (Yᵀ * X))
    (hD' : D'.IsOrderedThinSVD ((orthProjRange X₀ * Y)ᵀ * X)) (hr_pos : 1 ≤ r)
    (hr : r ≤ min qO qR)
    (hε : 0 < ((orthProjRange X₀ * Y)ᵀ * X).singularValue (r - 1) - (Yᵀ * X).singularValue r) :
    Real.sin (weightedMaxPrincipalAngleMat (X * Xᵀ)⁻¹
        (balancedPhi X D hr) (balancedPhi X D' hr)) =
      Real.sin (maxPrincipalAngleMat (topColumns r hr D.V) (topColumns r hr D'.V)) ∧
    Real.sin (weightedMaxPrincipalAngleMat (X * Xᵀ)
        (balancedPsi Y D hr) (balancedPsi (orthProjRange X₀ * Y) D' hr)) =
      Real.sin (maxPrincipalAngleMat (topColumns r hr D.V) (topColumns r hr D'.V)) ∧
    Real.sin (maxPrincipalAngleMat (topColumns r hr D.V) (topColumns r hr D'.V)) ≤
      (((orthProjRange X₀ * Y)ᵀ * X).singularValue (r - 1) - (Yᵀ * X).singularValue r)⁻¹ *
        (gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
          gramianResidual (orthProjRange X₀) (X * Xᵀ)) := by
  obtain ⟨hposD, hposD'⟩ := pos_topSingularValues_of_gap hWR X₀ hD hD' hr_pos hr hε
  have hDc := (Matrix.CompactSVD.isOrderedThinSVD_def D _).mp hD
  have hD'c := (Matrix.CompactSVD.isOrderedThinSVD_def D' _).mp hD'
  let W_R := X * Xᵀ; let W_R_inv_sqrt := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) W_R
  let T := W_R_inv_sqrt * X; let V_r := topColumns r hr D.V; let V' := topColumns r hr D'.V
  have hWR_det : IsUnit W_R.det := (Matrix.isUnit_iff_isUnit_det _).mp hWR.isUnit
  have hWinv_symm : W_R_inv_sqrtᵀ = W_R_inv_sqrt := (Matrix.isSymm_posSemidefRpow _ _).eq
  have hWinv_sq : W_R_inv_sqrt * W_R_inv_sqrt = W_R⁻¹ := by
    dsimp only [W_R_inv_sqrt]; rw [posSemidefRpow_neg_half_eq_posSemidefRpow_half_inv hWR,
      Matrix.posSemidefRpow_mul_posSemidefRpow hWR.inv.posSemidef, add_halves,
      Matrix.posSemidefRpow_one hWR.inv.isHermitian]
  have hTT_XT : Tᵀ * T * Xᵀ = Xᵀ := by
    calc Tᵀ * T * Xᵀ = Xᵀ * (W_R_inv_sqrt * W_R_inv_sqrt) * W_R := by
          simp only [T, W_R, Matrix.transpose_mul, hWinv_symm, Matrix.mul_assoc]
      _ = Xᵀ := by rw [hWinv_sq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hWR_det, Matrix.mul_one]
  have hTT_fix : ∀ (Z_O : Matrix (Fin n) (Fin qO) ℝ) {D₀ : Matrix.CompactSVD qO qR (min qO qR)},
      D₀.IsCompactSVD (Z_Oᵀ * X) → (∀ i : Fin r, 0 < D₀.s (Fin.castLE hr i)) →
      Tᵀ * T * topColumns r hr D₀.V = topColumns r hr D₀.V := fun Z_O {D₀} hD₀ hpos₀ ↦ by
    let S₀_inv := Matrix.diagonal fun i : Fin r ↦ (D₀.s (Fin.castLE hr i))⁻¹
    have hV₀ : topColumns r hr D₀.V = Xᵀ * (Z_O * topColumns r hr D₀.U * S₀_inv) := by
      rw [← Matrix.mul_one (topColumns r hr D₀.V), ← diagonal_mul_inv_eq_one hpos₀,
        ← Matrix.mul_assoc, ← transpose_mul_mul_topColumns_U X Z_O hr hD₀]
      simp only [S₀_inv, Matrix.mul_assoc]
    conv_lhs => rw [hV₀]
    rw [← Matrix.mul_assoc (Tᵀ * T), hTT_XT, ← hV₀]
  have hTT_Vr : Tᵀ * T * V_r = V_r := hTT_fix Y hDc.1 hposD
  have hTT_V' : Tᵀ * T * V' = V' := hTT_fix (orthProjRange X₀ * Y) hD'c.1 hposD'
  have hVr_orth : V_r.IsOrthonormalCols := isOrthonormalCols_topColumns hr hDc.1.2.1
  have hV'_orth : V'.IsOrthonormalCols := isOrthonormalCols_topColumns hr hD'c.1.2.1
  have hTVr_orth : (T * V_r).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᵀ, hTT_Vr, Matrix.isOrthonormalCols_iff.mp hVr_orth]
  have hTV'_orth : (T * V').IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᵀ, hTT_V', Matrix.isOrthonormalCols_iff.mp hV'_orth]
  have hsin_TV : Real.sin (maxPrincipalAngleMat (T * V_r) (T * V')) =
      Real.sin (maxPrincipalAngleMat V_r V') := by
    let Z := (1 - V_r * V_rᵀ) * V'
    have hproj_eq : (1 - (T * V_r) * (T * V_r)ᵀ) * (T * V') = T * Z := by
      calc (1 - (T * V_r) * (T * V_r)ᵀ) * (T * V')
          = T * V' - T * V_r * V_rᵀ * (Tᵀ * T * V') := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = T * Z := by
            rw [hTT_V']; simp only [Z, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
              Matrix.mul_assoc]
    have hTT_Z : Tᵀ * T * Z = Z := by
      calc Tᵀ * T * ((1 - V_r * V_rᵀ) * V')
          = (Tᵀ * T * V') - (Tᵀ * T * V_r) * (V_rᵀ * V') := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
        _ = Z := by
            rw [hTT_V', hTT_Vr]; simp only [Z, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hTZ_norm : Matrix.spectralNorm (T * Z) = Matrix.spectralNorm Z :=
      (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)).mp (by
        rw [← Matrix.spectralNorm_transpose_mul_self, ← Matrix.spectralNorm_transpose_mul_self,
          Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, hTT_Z])
    rw [sin_maxPrincipalAngleMat_of_isOrthonormalCols hTVr_orth hTV'_orth,
      sin_maxPrincipalAngleMat_of_isOrthonormalCols hVr_orth hV'_orth, hproj_eq, hTZ_norm]
  have hPhi_eq : weightedMaxPrincipalAngleMat W_R⁻¹
      (balancedPhi X D hr) (balancedPhi X D' hr) = maxPrincipalAngleMat (T * V_r) (T * V') := by
    rw [weightedMaxPrincipalAngleMat_def, ← posSemidefRpow_neg_half_eq_posSemidefRpow_half_inv hWR,
      balancedPhi_def, balancedPhi_def]
    have hassoc : ∀ (V₀ : Matrix (Fin qR) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ),
        W_R_inv_sqrt * (X * V₀ * S₀) = (T * V₀) * S₀ := fun _ _ ↦ by simp only [T, Matrix.mul_assoc]
    rw [hassoc, hassoc]
    exact maxPrincipalAngleMat_mul_isUnit _ _
      (isUnit_diagonal_of_ne_zero fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hposD i)).ne')
      (isUnit_diagonal_of_ne_zero fun i ↦ inv_ne_zero (Real.sqrt_pos.mpr (hposD' i)).ne')
  have hPsi_eq : weightedMaxPrincipalAngleMat W_R
      (balancedPsi Y D hr) (balancedPsi (orthProjRange X₀ * Y) D' hr) =
        maxPrincipalAngleMat (T * V_r) (T * V') := by
    have hW_sqrt : Matrix.posSemidefRpow (1 / 2 : ℝ) W_R = W_R_inv_sqrt * W_R := by
      rw [show (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 by norm_num,
        ← Matrix.posSemidefRpow_mul_posSemidefRpow hWR.posSemidef,
        Matrix.posSemidefRpow_one hWR.isHermitian]
    have hR : ∀ (Z_O : Matrix (Fin n) (Fin qO) ℝ) {D₀ : Matrix.CompactSVD qO qR (min qO qR)},
        D₀.IsCompactSVD (Z_Oᵀ * X) → (∀ i : Fin r, 0 < D₀.s (Fin.castLE hr i)) →
        (W_R_inv_sqrt * W_R) * balancedPsi Z_O D₀ hr = (T * topColumns r hr D₀.V) *
          Matrix.diagonal fun i : Fin r ↦ Real.sqrt (D₀.s (Fin.castLE hr i)) :=
      fun Z_O {D₀} hD₀ hpos₀ ↦ by
        rw [Matrix.mul_assoc, gramian_mul_balancedPsi X Z_O hr hD₀ hpos₀]
        simp only [T, Matrix.mul_assoc]
    rw [weightedMaxPrincipalAngleMat_def, hW_sqrt, hR Y hDc.1 hposD,
      hR (orthProjRange X₀ * Y) hD'c.1 hposD']
    exact maxPrincipalAngleMat_mul_isUnit _ _
      (isUnit_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (hposD i)).ne')
      (isUnit_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (hposD' i)).ne')
  exact ⟨by rw [hPhi_eq, hsin_TV], by rw [hPsi_eq, hsin_TV],
    (le_max_right _ _).trans (hankel_singularSubspace_sinTheta_bound X₀ hD hD' hr_pos hr hε)⟩

private lemma maxPrincipalAngleMat_eq_zero_of_sin_le_zero {n r₁ r₂ : ℕ}
    {M : Matrix (Fin n) (Fin r₁) ℝ} {N : Matrix (Fin n) (Fin r₂) ℝ}
    (hsin : Real.sin (maxPrincipalAngleMat M N) ≤ 0) : maxPrincipalAngleMat M N = 0 := by
  rw [maxPrincipalAngleMat_def] at hsin ⊢; rw [Submodule.sin_maxPrincipalAngle] at hsin
  refine le_antisymm ?_ (Submodule.maxPrincipalAngle_nonneg _ _)
  rw [Submodule.maxPrincipalAngle_def, ← Real.arcsin_zero]; exact Real.monotone_arcsin hsin

private lemma range_mulVecLin_eq_of_range_toEuclideanLin_eq {n r : ℕ}
    {M N : Matrix (Fin n) (Fin r) ℝ}
    (h : LinearMap.range M.toEuclideanLin = LinearMap.range N.toEuclideanLin) :
    LinearMap.range M.mulVecLin = LinearMap.range N.mulVecLin := by
  ext v
  have hv : WithLp.toLp 2 v ∈ LinearMap.range M.toEuclideanLin ↔
      WithLp.toLp 2 v ∈ LinearMap.range N.toEuclideanLin := by rw [h]
  exact ⟨fun ⟨c, hc⟩ ↦ let ⟨d, hd⟩ := hv.mp ⟨WithLp.toLp 2 c, congrArg (WithLp.toLp 2) hc⟩
    ⟨d.ofLp, congrArg WithLp.ofLp hd⟩,
    fun ⟨d, hd⟩ ↦ let ⟨c, hc⟩ := hv.mpr ⟨WithLp.toLp 2 d, congrArg (WithLp.toLp 2) hd⟩
    ⟨c.ofLp, congrArg WithLp.ofLp hc⟩⟩

/-- Exact balanced-truncation recovery: when `δ_R = 0` (`range W_R ≤ range X₀`) or `δ_O = 0`
(`range W_O ≤ range X₀`), the projected balanced-truncation oblique projector `obliqueProj Φ̃ Ψ̃`
coincides identically with classical balanced truncation `obliqueProj Φ Ψ`. -/
theorem exact_balanced_truncation_recovery {n qO qR l r : ℕ}
    {X : Matrix (Fin n) (Fin qR) ℝ} (hWR : (X * Xᵀ).PosDef)
    {Y : Matrix (Fin n) (Fin qO) ℝ} (X₀ : Matrix (Fin n) (Fin l) ℝ)
    {D D' : Matrix.CompactSVD qO qR (min qO qR)} (hD : D.IsOrderedThinSVD (Yᵀ * X))
    (hD' : D'.IsOrderedThinSVD ((orthProjRange X₀ * Y)ᵀ * X)) (hr_pos : 1 ≤ r)
    (hr : r ≤ min qO qR)
    (hε : 0 < ((orthProjRange X₀ * Y)ᵀ * X).singularValue (r - 1) - (Yᵀ * X).singularValue r)
    (hzero : gramianResidual (orthProjRange X₀) (X * Xᵀ) = 0 ∨
      gramianResidual (orthProjRange X₀) (Y * Yᵀ) = 0) :
    obliqueProj (balancedPhi X D hr) (balancedPsi Y D hr) =
      obliqueProj (balancedPhi X D' hr) (balancedPsi (orthProjRange X₀ * Y) D' hr) := by
  obtain ⟨hposD, _⟩ := pos_topSingularValues_of_gap hWR X₀ hD hD' hr_pos hr hε
  obtain ⟨hPhi_sin, hPsi_sin, hV_bound⟩ := balanced_truncation_bounds hWR X₀ hD hD' hr_pos hr hε
  have hprod_zero : gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
      gramianResidual (orthProjRange X₀) (X * Xᵀ) = 0 :=
    hzero.elim (fun h ↦ by rw [h, mul_zero]) (fun h ↦ by rw [h, zero_mul])
  have hsin_le : Real.sin (maxPrincipalAngleMat (topColumns r hr D.V) (topColumns r hr D'.V)) ≤
      0 := by simpa only [hprod_zero, mul_zero] using hV_bound
  have hPhi_zero : weightedMaxPrincipalAngleMat (X * Xᵀ)⁻¹
      (balancedPhi X D hr) (balancedPhi X D' hr) = 0 := by
    rw [weightedMaxPrincipalAngleMat_def] at hPhi_sin ⊢
    exact maxPrincipalAngleMat_eq_zero_of_sin_le_zero (hPhi_sin.trans_le hsin_le)
  have hPsi_zero : weightedMaxPrincipalAngleMat (X * Xᵀ)
      (balancedPsi Y D hr) (balancedPsi (orthProjRange X₀ * Y) D' hr) = 0 := by
    rw [weightedMaxPrincipalAngleMat_def] at hPsi_sin ⊢
    exact maxPrincipalAngleMat_eq_zero_of_sin_le_zero (hPsi_sin.trans_le hsin_le)
  have hbi : IsUnit ((balancedPsi Y D hr)ᵀ * balancedPhi X D hr) := by
    rw [balancedPsi_transpose_mul_balancedPhi hr
      ((Matrix.CompactSVD.isOrderedThinSVD_def D _).mp hD).1 hposD]; exact isUnit_one
  exact obliqueProj_eq_of_range_eq hbi
    (range_mulVecLin_eq_of_range_toEuclideanLin_eq
      ((weightedMaxPrincipalAngleMat_eq_zero_iff hWR.inv _ _).mp hPhi_zero))
    (range_mulVecLin_eq_of_range_toEuclideanLin_eq
      ((weightedMaxPrincipalAngleMat_eq_zero_iff hWR _ _).mp hPsi_zero))

/-! ### 4. Minimum-Energy Encoder Dual Norm Identity (`L479`) -/

/-- Minimum-energy encoder dual norm identity: for positive definite `W_R`, the `W_R`-weighted
norm `‖ψ‖_{W_R}` equals the maximum of `ψᵀ x` over `{x | ‖x‖_{W_R⁻¹} ≤ 1}`. -/
theorem weightedNorm_dual_isGreatest {n : ℕ} {W_R : Matrix (Fin n) (Fin n) ℝ}
    (hWR : W_R.PosDef) (ψ : EuclideanSpace ℝ (Fin n)) :
    IsGreatest
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ψ.ofLp ⬝ᵥ x.ofLp) '' Matrix.weightedClosedBall W_R⁻¹ 0 1)
      (Matrix.weightedNorm W_R ψ) := by
  let S := Matrix.posSemidefRpow (1 / 2 : ℝ) W_R
  let S_inv := Matrix.posSemidefRpow (-(1 / 2 : ℝ)) W_R
  have hS_symm : Sᵀ = S := (Matrix.isSymm_posSemidefRpow _ _).eq
  have hS_gram : Sᵀ * S = W_R := by
    rw [hS_symm, Matrix.posSemidefRpow_mul_posSemidefRpow hWR.posSemidef, add_halves,
      Matrix.posSemidefRpow_one hWR.isHermitian]
  have hSinv_gram : S_invᵀ * S_inv = W_R⁻¹ := by
    rw [(Matrix.isSymm_posSemidefRpow _ _).eq]; dsimp only [S_inv]
    rw [posSemidefRpow_neg_half_eq_posSemidefRpow_half_inv hWR,
      Matrix.posSemidefRpow_mul_posSemidefRpow hWR.inv.posSemidef, add_halves,
      Matrix.posSemidefRpow_one hWR.inv.isHermitian]
  have hS_mul_inv : S * S_inv = 1 := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hWR.posSemidef,
      show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by ring, Matrix.posSemidefRpow_zero_of_posDef hWR]
  have hball_iff : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ Matrix.weightedClosedBall W_R⁻¹ 0 1 ↔ ‖S_inv.toEuclideanLin x‖ ≤ 1 := fun x ↦ by
    rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_def, zero_sub,
      Matrix.weightedNorm_neg, Matrix.weightedNorm_eq_norm_toEuclideanLin hSinv_gram]
  have hpair_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      ψ.ofLp ⬝ᵥ x.ofLp = ⟪S.toEuclideanLin ψ, S_inv.toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hx_id : x = S.toEuclideanLin (S_inv.toEuclideanLin x) := by
      rw [← mul_toEuclideanLin_apply' S S_inv x, hS_mul_inv, one_toEuclideanLin_apply']
    have hS_conj : S = Sᴴ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm]
    rw [show ψ.ofLp ⬝ᵥ x.ofLp = ⟪ψ, x⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
    conv_lhs => rw [hx_id, hS_conj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact LinearMap.adjoint_inner_right S.toEuclideanLin ψ (S_inv.toEuclideanLin x)
  have hnorm_ψ := Matrix.weightedNorm_eq_norm_toEuclideanLin hS_gram ψ
  refine ⟨?_, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ by
    dsimp only; rw [hpair_eq, hnorm_ψ]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left ((hball_iff x).mp hx) (norm_nonneg _)).trans_eq (mul_one _))⟩
  by_cases hψ : ψ = 0
  · exact ⟨0, Matrix.mem_weightedClosedBall_self zero_le_one, by simp [hψ]⟩
  · let c := Matrix.weightedNorm W_R ψ
    have hc_pos : 0 < c := lt_of_le_of_ne (Matrix.weightedNorm_nonneg W_R ψ)
      (Ne.symm ((Matrix.weightedNorm_eq_zero_iff_of_posDef hWR).not.mpr hψ))
    let x_opt : EuclideanSpace ℝ (Fin n) := c⁻¹ • W_R.toEuclideanLin ψ
    have hSinv_x : S_inv.toEuclideanLin x_opt = c⁻¹ • S.toEuclideanLin ψ := by
      have hSinv_W : S_inv * W_R = S := by
        rw [← hS_gram, hS_symm, ← Matrix.mul_assoc, Matrix.posSemidefRpow_mul_posSemidefRpow
          hWR.posSemidef, show -(1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 by ring,
          Matrix.posSemidefRpow_zero_of_posDef hWR, Matrix.one_mul]
      rw [map_smul, ← mul_toEuclideanLin_apply' S_inv W_R ψ, hSinv_W]
    refine ⟨x_opt, ?_, ?_⟩
    · rw [hball_iff, hSinv_x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
        ← hnorm_ψ, inv_mul_cancel₀ hc_pos.ne']
    · dsimp only; rw [hpair_eq, hSinv_x, inner_smul_right, real_inner_self_eq_norm_sq, ← hnorm_ψ]
      change c⁻¹ * c ^ 2 = c; field_simp [hc_pos.ne']

/-! ### 5. Non-Degenerate `2 × 2` Witness for Theorem 1 -/

/-- Concrete `2 × 2` non-vacuity witness (`r = 1`) for `balanced_truncation_bounds`: constructs
explicit matrices `X, Y : Matrix (Fin 2) (Fin 2) ℝ` and `X₀ : Matrix (Fin 2) (Fin 1) ℝ` with
`(X * Xᵀ).PosDef`, strictly positive singular-value gap `σ_0(H̃) - σ_1(H) = 135 > 0`, and strictly
positive right singular subspace deviation `0 < sin θ_max(V_r, Ṽ_r)`. -/
theorem balanced_truncation_bounds_fin_two_witness :
    ∃ (X Y : Matrix (Fin 2) (Fin 2) ℝ) (X₀ : Matrix (Fin 2) (Fin 1) ℝ)
      (D D' : Matrix.CompactSVD 2 2 (min 2 2)),
      let V_r := topColumns 1 (by decide) D.V
      let V'_r := topColumns 1 (by decide) D'.V
      (X * Xᵀ).PosDef ∧ D.IsOrderedThinSVD (Yᵀ * X) ∧
      D'.IsOrderedThinSVD ((orthProjRange X₀ * Y)ᵀ * X) ∧
      0 < ((orthProjRange X₀ * Y)ᵀ * X).singularValue 0 - (Yᵀ * X).singularValue 1 ∧
      0 < Real.sin (maxPrincipalAngleMat V_r V'_r) ∧
      Real.sin (weightedMaxPrincipalAngleMat (X * Xᵀ)⁻¹
          (balancedPhi (r := 1) X D (by decide)) (balancedPhi (r := 1) X D' (by decide))) =
        Real.sin (maxPrincipalAngleMat V_r V'_r) ∧
      Real.sin (weightedMaxPrincipalAngleMat (X * Xᵀ) (balancedPsi (r := 1) Y D (by decide))
          (balancedPsi (r := 1) (orthProjRange X₀ * Y) D' (by decide))) =
        Real.sin (maxPrincipalAngleMat V_r V'_r) ∧
      Real.sin (maxPrincipalAngleMat V_r V'_r) ≤
        (((orthProjRange X₀ * Y)ᵀ * X).singularValue 0 - (Yᵀ * X).singularValue 1)⁻¹ *
          (gramianResidual (orthProjRange X₀) (Y * Yᵀ) *
            gramianResidual (orthProjRange X₀) (X * Xᵀ)) := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![80, 25]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5, 5]
  let X₀ : Matrix (Fin 2) (Fin 1) ℝ := !![3 / 5; 4 / 5]
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let D : Matrix.CompactSVD 2 2 (min 2 2) := ⟨I₂, ![400, 125], I₂⟩
  let U' : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5]
  let V' : Matrix (Fin 2) (Fin 2) ℝ := !![12 / 13, -(5 / 13); 5 / 13, 12 / 13]
  let D' : Matrix.CompactSVD 2 2 (min 2 2) := ⟨U', ![260, 0], V'⟩
  have hsum2 : ∀ f : Fin (min 2 2) → ℝ, ∑ x, f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    Fin.sum_univ_two
  have hWR : (X * Xᵀ).PosDef := by
    have hXX : X * Xᵀ = Matrix.diagonal ![6400, 625] := by
      rw [← Matrix.ext_iff]; intro i j
      fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hXX, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hI₂ : I₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]; intro i j
    fin_cases i <;> fin_cases j <;> simp [I₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hD : D.IsOrderedThinSVD (Yᵀ * X) := by
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_def]
    refine ⟨⟨hI₂, hI₂, fun i ↦ by fin_cases i <;> simp [D], ?_⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢; norm_num⟩
    rw [← Matrix.ext_iff]; intro i j
    fin_cases i <;> fin_cases j <;> simp [D, I₂, X, Y, Matrix.mul_apply, hsum2] <;> norm_num
  have hX₀_orth : X₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]; intro i j
    fin_cases i; fin_cases j; simp [X₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hP0 := orthProjRange_eq_mul_transpose_of_isOrthonormalCols hX₀_orth
  have hD' : D'.IsOrderedThinSVD ((orthProjRange X₀ * Y)ᵀ * X) := by
    have hU' : U'.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]; intro i j
      fin_cases i <;> fin_cases j <;> simp [U', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hV' : V'.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]; intro i j
      fin_cases i <;> fin_cases j <;> simp [V', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_def]
    refine ⟨⟨hU', hV', fun i ↦ by fin_cases i <;> simp [D'], ?_⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [D'] at hij ⊢⟩
    rw [hP0, ← Matrix.ext_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [D', U', V', X, Y, X₀, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        hsum2, Matrix.vecHead, Function.swap] <;> norm_num
  have hε : 0 < ((orthProjRange X₀ * Y)ᵀ * X).singularValue 0 - (Yᵀ * X).singularValue 1 := by
    have h0 : ((orthProjRange X₀ * Y)ᵀ * X).singularValue 0 = 260 := by
      rw [Matrix.singularValue_def, ← hD'.singularValues_eq ⟨0, by decide⟩]; simp [D']
    have h1 : (Yᵀ * X).singularValue 1 = 125 := by
      rw [Matrix.singularValue_def, ← hD.singularValues_eq ⟨1, by decide⟩]; simp [D]
    rw [h0, h1]; norm_num
  have hsin_pos : 0 < Real.sin (maxPrincipalAngleMat
      (topColumns 1 (by decide) D.V) (topColumns 1 (by decide) D'.V)) := by
    have hDc := (Matrix.CompactSVD.isOrderedThinSVD_def D _).mp hD
    have hD'c := (Matrix.CompactSVD.isOrderedThinSVD_def D' _).mp hD'
    rw [sin_maxPrincipalAngleMat_of_isOrthonormalCols
      (isOrthonormalCols_topColumns (by decide) hDc.1.2.1)
      (isOrthonormalCols_topColumns (by decide) hD'c.1.2.1)]
    refine lt_of_le_of_ne (Matrix.spectralNorm_nonneg _) (Ne.symm ?_)
    rw [Ne, Matrix.spectralNorm_eq_zero_iff]; intro hzero
    have h10 := congrFun (congrFun hzero 1) 0
    simp [D, D', I₂, V', topColumns_apply, Matrix.mul_apply, Matrix.one_apply] at h10
  obtain ⟨h1, h2, h3⟩ := balanced_truncation_bounds hWR X₀ hD hD' (r := 1) le_rfl (by decide) hε
  exact ⟨X, Y, X₀, D, D', hWR, hD, hD', hε, hsin_pos, h1, h2, h3⟩

end Papers.arxiv_2610_15219
