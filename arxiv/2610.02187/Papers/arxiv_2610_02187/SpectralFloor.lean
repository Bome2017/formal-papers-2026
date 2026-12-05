module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.Analysis.Matrix.RealSpectralSplitting
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.InformationCriteria
public import Papers.arxiv_2610_02187.MeasuredEnclosure
public import Papers.arxiv_2610_02187.MinimumDuration
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.RecordDuality
public import Papers.arxiv_2610_02187.RecordMargin
public import Papers.arxiv_2610_02187.SpectralFloorCompact
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Geometry Floor for Shortest Universal Experiments

This module proves the uniform short-experiment robustness floor (`\label{thm:short-floor}`,
`\eqref{eq:short-guarantee}`) from Section 4-B and Appendix E of
Peregudin and Dinh (`arXiv:2610.02187v1`), establishing that the shortest universal pulse
sequences `U_exact` and `U_meas` retain a fixed positive fraction `α(n, m, M) > 0` of the
controllability scale `σ_min(𝒞)` via the data-normalized certificate procedures, building on the
coordinate-change and compactness bounds in `SpectralFloorCompact`.

## Main declarations

- `short_experiment_floor`: uniform lower bounds on `E_exact` and `E_meas^κ` together with
  explicit guarantees for `dataNormalizedExactCert` and `dataNormalizedMeasuredCert`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 4-B (`\label{thm:short-floor}`, `\eqref{eq:short-guarantee}`): `short_experiment_floor`.
- Appendix E: `short_experiment_floor` (with coordinate normalization
  and compactness estimates in `SpectralFloorCompact`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Uniform Short-Experiment Guarantee (`thm:short-floor`) -/

section ShortExperimentFloor

private lemma prevBlock_mul_left_sf {n T : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : prevBlock (L * X) = L * prevBlock X := by
  ext i t; simp [prevBlock_apply, Matrix.mul_apply]

private lemma nextBlock_mul_left_sf {n T : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : nextBlock (L * X) = L * nextBlock X := by
  ext i t; simp [nextBlock_apply, Matrix.mul_apply]

private lemma l2OpNorm_fromRows_le_add {n m T : ℕ}
    (E : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    ‖Matrix.fromRows E U‖ ≤ ‖E‖ + ‖U‖ := by
  refine l2OpNorm_le_of_mulVec (by positivity) fun v ↦ ?_
  have h1 : ‖(EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
      ((Matrix.fromRows E (0 : Matrix (Fin m) (Fin T) ℝ)) *ᵥ v.ofLp)‖ ≤ ‖E‖ * ‖v‖ := by
    have hsq : ‖(EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
        ((Matrix.fromRows E (0 : Matrix (Fin m) (Fin T) ℝ)) *ᵥ v.ofLp)‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (E *ᵥ v.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [Matrix.mulVec, dotProduct]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]; exact E.l2_opNorm_mulVec v
  have h2 : ‖(EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
      ((Matrix.fromRows (0 : Matrix (Fin n) (Fin T) ℝ) U) *ᵥ v.ofLp)‖ ≤ ‖U‖ * ‖v‖ := by
    have hsq : ‖(EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
        ((Matrix.fromRows (0 : Matrix (Fin n) (Fin T) ℝ) U) *ᵥ v.ofLp)‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (U *ᵥ v.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [Matrix.mulVec, dotProduct]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]; exact U.l2_opNorm_mulVec v
  have hsplit : (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm ((Matrix.fromRows E U) *ᵥ v.ofLp) =
      (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
        ((Matrix.fromRows E (0 : Matrix (Fin m) (Fin T) ℝ)) *ᵥ v.ofLp) +
      (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
        ((Matrix.fromRows (0 : Matrix (Fin n) (Fin T) ℝ) U) *ᵥ v.ofLp) := by
    ext (i | i) <;> simp [Matrix.mulVec, dotProduct]
  rw [hsplit]; exact (norm_add_le _ _).trans (by nlinarith)

private lemma mul_le_of_le_inv_mul_pos {a b s c : ℝ} (hb : 0 ≤ b) (hs : 0 < s)
    (ha : a ≤ s⁻¹) (hb_le : b ≤ c * s) : a * b ≤ c :=
  (mul_le_mul ha hb_le hb (inv_nonneg.mpr hs.le)).trans_eq (by field_simp [hs.ne'])

private lemma leastSingularValue_sub_ge_half {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [DecidableEq c] {X X0 : Matrix r c ℝ}
    {m0 δ : ℝ} (hm : m0 ≤ Matrix.leastSingularValue X0) (hdiff : ‖X - X0‖ ≤ δ)
    (hδ : δ ≤ m0 / 2) : m0 / 2 ≤ Matrix.leastSingularValue X := by
  have habs := Matrix.abs_leastSingularValue_sub_le_l2OpNorm X0 (X - X0)
  rw [add_sub_cancel] at habs; linarith [(abs_le.mp habs).1]

private lemma l2OpNorm_le_add_one_of_diff {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {X X0 : Matrix r c ℝ}
    {M0 δ : ℝ} (hM : ‖X0‖ ≤ M0) (hdiff : ‖X - X0‖ ≤ δ) (hδ : δ ≤ 1) : ‖X‖ ≤ M0 + 1 := by
  have htri := norm_add_le X0 (X - X0); rw [add_sub_cancel] at htri; linarith

private lemma l2OpNorm_submatrix_inl_le {n m : ℕ} (M : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ) :
    ‖M.submatrix id Sum.inl‖ ≤ ‖M‖ := by
  refine l2OpNorm_le_of_mulVec (norm_nonneg M) fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin n ⊕ Fin m) := WithLp.toLp 2 (Sum.elim v.ofLp 0)
  have hw : ‖w‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp [w]
  have hmul : M.submatrix id Sum.inl *ᵥ v.ofLp = M *ᵥ w.ofLp := by
    ext i; simp [mulVec, dotProduct, Fintype.sum_sum_type, w]
  calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M.submatrix id Sum.inl *ᵥ v.ofLp)‖
      = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M *ᵥ w.ofLp)‖ := by rw [hmul]
    _ ≤ ‖M‖ * ‖w‖ := M.l2_opNorm_mulVec w
    _ = ‖M‖ * ‖v‖ := by rw [hw]

private lemma pinv_fromBlocks_left_of_mul_pinv_eq_one {n m T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {Z : Matrix (Fin n ⊕ Fin m) (Fin T) ℝ} (hZ : Z * Z.pinv = 1) :
    (fromBlocks S⁻¹ 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) * Z).pinv =
      Z.pinv * fromBlocks S 0 0 (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let D : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks S⁻¹ 0 0 1
  let Dinv : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks S 0 0 1
  have hDDinv : D * Dinv = 1 := by
    dsimp [D, Dinv]; rw [fromBlocks_multiply,
      ← fromBlocks_one]; simp [Matrix.nonsing_inv_mul S hS_det]
  have hDinvD : Dinv * D = 1 := by
    dsimp [D, Dinv]; rw [fromBlocks_multiply,
      ← fromBlocks_one]; simp [Matrix.mul_nonsing_inv S hS_det]
  symm; refine Matrix.IsMoorePenroseInverse.eq_pinv (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_,
    ?_, ?_⟩)
  · calc (D * Z) * (Z.pinv * Dinv) * (D * Z)
        = D * ((Z * Z.pinv) * ((Dinv * D) * Z)) := by simp only [Matrix.mul_assoc]
      _ = D * Z := by rw [hZ, hDinvD, Matrix.one_mul, Matrix.one_mul]
  · calc (Z.pinv * Dinv) * (D * Z) * (Z.pinv * Dinv)
        = Z.pinv * ((Dinv * D) * (Z * Z.pinv)) * Dinv := by simp only [Matrix.mul_assoc]
      _ = Z.pinv * Dinv := by rw [hDinvD, hZ, Matrix.one_mul, Matrix.mul_one]
  · have heq : (D * Z) * (Z.pinv * Dinv) = 1 := by
      calc (D * Z) * (Z.pinv * Dinv) = D * ((Z * Z.pinv) * Dinv) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hZ, Matrix.one_mul, hDDinv]
    rw [heq]; exact Matrix.isHermitian_one
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dinv D Z, hDinvD, Matrix.one_mul]
    exact Matrix.isHermitian_pinv_mul Z

private lemma lsFit_inv_mul_of_mul_pinv_eq_one {n m T : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {X Y : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hZ : regressorMat X U * (regressorMat X U).pinv = 1) :
    lsFitA (S⁻¹ * X) (S⁻¹ * Y) U = S⁻¹ * lsFitA X Y U * S ∧
    lsFitY (S⁻¹ * X) (S⁻¹ * Y) U = S⁻¹ * lsFitY X Y U := by
  let D : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks S⁻¹ 0 0 1
  let Dinv : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks S 0 0 1
  have hZc : regressorMat (S⁻¹ * X) U = D * regressorMat X U := by
    rw [regressorMat_def, regressorMat_def]
    ext (i | i) t <;> simp [D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hAB : lsFitAB (S⁻¹ * X) (S⁻¹ * Y) U = S⁻¹ * lsFitAB X Y U * Dinv := by
    dsimp only [Dinv]; rw [lsFitAB_def, lsFitAB_def, hZc,
      pinv_fromBlocks_left_of_mul_pinv_eq_one hS hZ]
    simp only [Matrix.mul_assoc]
  have hA : lsFitA (S⁻¹ * X) (S⁻¹ * Y) U = S⁻¹ * lsFitA X Y U * S := by
    ext i j; rw [lsFitA_def, Matrix.submatrix_apply, id_eq, hAB]
    simp only [Dinv, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      lsFitA_def, Matrix.submatrix_apply, id_eq]
  have hDD : Dinv * D = 1 := by
    have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
    dsimp [D, Dinv]; rw [fromBlocks_multiply, ← fromBlocks_one]; simp [hSSinv]
  have hY : lsFitY (S⁻¹ * X) (S⁻¹ * Y) U = S⁻¹ * lsFitY X Y U := by
    rw [lsFitY_def, lsFitY_def, hAB, hZc, Matrix.mul_assoc (S⁻¹ * lsFitAB X Y U),
      ← Matrix.mul_assoc Dinv D, hDD, Matrix.one_mul, Matrix.mul_assoc]
  exact ⟨hA, hY⟩

private lemma physicalRun_analysis_block_diff {n m T : ℕ}
    {A Abar : Matrix (Fin n) (Fin n) ℝ} {B Bbar : Matrix (Fin n) (Fin m) ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hLLinv : L * L⁻¹ = 1)
    (hAbar : Abar = L⁻¹ * A * L) (hBbar : Bbar = L⁻¹ * B)
    {C_A : ℝ} (hAbar_norm : ‖Abar‖ ≤ C_A)
    {U : Matrix (Fin m) (Fin T) ℝ} {W : Matrix (Fin n) (Fin T) ℝ}
    {V : Matrix (Fin n) (Fin (T + 1)) ℝ} {x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hrun : IsPhysicalRun (predeterminedPolicy U) A B W V x xTilde U)
    {ζw ζv : ℝ} (hW : ‖L⁻¹ * W‖ ≤ ζw) (hV : ‖L⁻¹ * V‖ ≤ ζv) :
    let Xbar := prevBlock (L⁻¹ * xTilde)
    let Ybar := nextBlock (L⁻¹ * xTilde)
    let X0bar := prevBlock (stateTrajMat Abar Bbar U 0)
    let Y0bar := nextBlock (stateTrajMat Abar Bbar U 0)
    let Δ := Real.sqrt (T + 1 : ℝ) * (1 + C_A) ^ T * ζw + ζv
    ‖Xbar - X0bar‖ ≤ Δ ∧ ‖Ybar - Y0bar‖ ≤ Δ := by
  rw [isPhysicalRun_iff] at hrun
  let xbar : Matrix (Fin n) (Fin (T + 1)) ℝ := L⁻¹ * x
  let x0bar : Matrix (Fin n) (Fin (T + 1)) ℝ := stateTrajMat Abar Bbar U 0
  have hdyn_bar : nextBlock xbar = Abar * prevBlock xbar + Bbar * U + L⁻¹ * W := by
    dsimp only [xbar]
    rw [nextBlock_mul_left_sf, prevBlock_mul_left_sf, hrun.2.2.2,
      Matrix.mul_add, Matrix.mul_add]
    congr 1; congr 1
    · calc L⁻¹ * (A * prevBlock x) = (L⁻¹ * A * (L * L⁻¹)) * prevBlock x := by
            rw [hLLinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Abar * (L⁻¹ * prevBlock x) := by rw [hAbar]; simp only [Matrix.mul_assoc]
    · rw [hBbar]; simp only [Matrix.mul_assoc]
  have hxbar0 : ∀ i : Fin n, xbar i 0 = 0 := fun i ↦ by
    dsimp only [xbar]; simp [Matrix.mul_apply, hrun.1]
  have hx0bar0 : ∀ i : Fin n, x0bar i 0 = 0 := stateTrajMat_zero Abar Bbar U 0
  have hdyn0 : nextBlock x0bar = Abar * prevBlock x0bar + Bbar * U :=
    (nextBlock_stateTrajMat Abar Bbar U 0).trans (add_zero _)
  have hdiff := l2OpNorm_sub_traj_le (x0 := x0bar) (x := xbar) hx0bar0 hxbar0 hdyn0 hdyn_bar
  have hCA_nonneg : 0 ≤ 1 + C_A := by linarith [norm_nonneg Abar]
  have htc : trajPerturbConst Abar T ≤ Real.sqrt (T + 1 : ℝ) * (1 + C_A) ^ T := by
    rw [trajPerturbConst_def]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hAbar_norm 1) T) (Real.sqrt_nonneg _)
  have hxt_diff : ‖L⁻¹ * xTilde - x0bar‖ ≤ Real.sqrt (T + 1 : ℝ) * (1 + C_A) ^ T * ζw + ζv := by
    rw [show L⁻¹ * xTilde - x0bar = (xbar - x0bar) + L⁻¹ * V by
      dsimp only [xbar]; rw [hrun.2.1, Matrix.mul_add]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      (hdiff.trans (mul_le_mul htc hW (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hCA_nonneg T)))) hV)
  refine ⟨?_, ?_⟩
  · simpa only [show prevBlock (L⁻¹ * xTilde - x0bar) =
    prevBlock (L⁻¹ * xTilde) - prevBlock x0bar by
      ext i t; simp] using (l2OpNorm_prevBlock_le _).trans hxt_diff
  · simpa only [show nextBlock (L⁻¹ * xTilde - x0bar) =
    nextBlock (L⁻¹ * xTilde) - nextBlock x0bar by
      ext i t; simp] using (l2OpNorm_nextBlock_le _).trans hxt_diff

private lemma exists_dataNormFactor_analysis_pullback {n T : ℕ} [NeZero n]
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_unit : IsUnit L)
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {Xbar Ybar : Matrix (Fin n) (Fin T) ℝ}
    (hX_eq : prevBlock xTilde = L * Xbar) (hY_eq : nextBlock xTilde = L * Ybar)
    {mX MX : ℝ} (hmX : 0 < mX) (hX_sing : mX / 2 ≤ Matrix.leastSingularValue Xbar)
    (hX_norm : ‖Xbar‖ ≤ MX + 1) :
    ∃ (S Sbar : Matrix (Fin n) (Fin n) ℝ),
      IsUnit S ∧ S * Sᵀ = prevBlock xTilde * (prevBlock xTilde)ᵀ ∧ IsUnit Sbar ∧
      S⁻¹ * prevBlock xTilde = Sbar⁻¹ * Xbar ∧ S⁻¹ * nextBlock xTilde = Sbar⁻¹ * Ybar ∧
      ‖S⁻¹‖ ≤ (2 / mX) * ‖L⁻¹‖ ∧ ‖Sbar‖ ≤ MX + 1 ∧ ‖Sbar⁻¹‖ ≤ 2 / mX := by
  have hL_det := (Matrix.isUnit_iff_isUnit_det L).mp hL_unit
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_det
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_det
  have hXbar_pos : 0 < Matrix.leastSingularValue Xbar := lt_of_lt_of_le (half_pos hmX) hX_sing
  have hX_pd : (prevBlock xTilde * (prevBlock xTilde)ᵀ).PosDef := by
    have hXbar_pd : (Xbar * Xbarᵀ).PosDef :=
      (Matrix.leastSingularValue_pos_iff_posDef_mul_transpose Xbar).mp hXbar_pos
    rw [hX_eq, transpose_mul, show L * Xbar * (Xbarᵀ * Lᵀ) = (Lᵀ)ᵀ * (Xbar * Xbarᵀ) * Lᵀ by
      rw [transpose_transpose]; simp only [Matrix.mul_assoc]]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]
      simp only [Matrix.mul_assoc]
    · have hLv : Lᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
        have h1 : (L⁻¹)ᵀ *ᵥ (Lᵀ *ᵥ v) = v := by
          rw [Matrix.mulVec_mulVec, ← transpose_mul, hLLinv, transpose_one, Matrix.one_mulVec]
        simpa [h0] using h1.symm
      have hdot : v ⬝ᵥ ((Lᵀ)ᵀ * (Xbar * Xbarᵀ) * Lᵀ) *ᵥ v =
          (Lᵀ *ᵥ v) ⬝ᵥ (Xbar * Xbarᵀ) *ᵥ (Lᵀ *ᵥ v) := by
        simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simpa only [star_trivial, hdot] using hXbar_pd.dotProduct_mulVec_pos hLv
  obtain ⟨S, _, hS_unit, hS_gram⟩ := dataNormFactor_of_posDef hX_pd
  let Sbar := L⁻¹ * S
  have hLinv_unit : IsUnit L⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]; exact hL_det.ringInverse
  have hSbar_unit : IsUnit Sbar := hLinv_unit.mul hS_unit
  have hLSbar : L * Sbar = S := by dsimp [Sbar]; rw [← Matrix.mul_assoc, hLLinv, Matrix.one_mul]
  have hSbar_gram : Sbar * Sbarᵀ = Xbar * Xbarᵀ := by
    dsimp [Sbar]; rw [transpose_mul]
    calc L⁻¹ * S * (Sᵀ * (L⁻¹)ᵀ) = L⁻¹ * (S * Sᵀ) * (L⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (L * Xbar * (L * Xbar)ᵀ) * (L⁻¹)ᵀ := by rw [hS_gram, hX_eq]
      _ = (L⁻¹ * L) * (Xbar * Xbarᵀ) * (L⁻¹ * L)ᵀ := by
          rw [transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Xbar * Xbarᵀ := by rw [hLinvL, transpose_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨hSbar_norm, hSbar_inv_fn⟩ := l2OpNorm_inv_le_of_mul_transpose_eq hSbar_unit hSbar_gram
  have hSbar_inv_le : ‖Sbar⁻¹‖ ≤ 2 / mX :=
    (hSbar_inv_fn hXbar_pos).trans
      ((inv_anti₀ (half_pos hmX) hX_sing).trans_eq (by field_simp [hmX.ne']))
  have hSinv_eq : S⁻¹ = Sbar⁻¹ * L⁻¹ := Matrix.inv_eq_right_inv <| by
    calc S * (Sbar⁻¹ * L⁻¹) = L * ((Sbar * Sbar⁻¹) * L⁻¹) := by
          rw [← hLSbar]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv Sbar ((Matrix.isUnit_iff_isUnit_det Sbar).mp hSbar_unit),
            Matrix.one_mul, hLLinv]
  refine ⟨S, Sbar, hS_unit, hS_gram, hSbar_unit, ?_, ?_, ?_, hSbar_norm ▸ hX_norm, hSbar_inv_le⟩
  · rw [hSinv_eq, hX_eq, Matrix.mul_assoc, ← Matrix.mul_assoc L⁻¹ L, hLinvL, Matrix.one_mul]
  · rw [hSinv_eq, hY_eq, Matrix.mul_assoc, ← Matrix.mul_assoc L⁻¹ L, hLinvL, Matrix.one_mul]
  · rw [hSinv_eq]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hSbar_inv_le (norm_nonneg _))

private lemma recordMargin_congr_lower {n T : ℕ} [NeZero n]
    {Sbar : Matrix (Fin n) (Fin n) ℝ} (hSbar : IsUnit Sbar)
    {Xbar Ybar : Matrix (Fin n) (Fin T) ℝ} {mr MX : ℝ} (hMX : 1 ≤ MX)
    (hrm : mr / 2 ≤ recordMargin Xbar Ybar) (hSbar_norm : ‖Sbar‖ ≤ MX + 1) :
    mr / (2 * (MX + 1)) ≤ recordMargin (Sbar⁻¹ * Xbar) (Sbar⁻¹ * Ybar) := by
  have h1 : mr / 2 ≤ (MX + 1) * recordMargin (Sbar⁻¹ * Xbar) (Sbar⁻¹ * Ybar) :=
    hrm.trans ((recordMargin_le_l2OpNorm_mul_inv_mul hSbar Xbar Ybar).trans
      (mul_le_mul_of_nonneg_right hSbar_norm (recordMargin_nonneg _ _)))
  rw [div_le_iff₀ (by positivity)]; linarith

private lemma exists_exact_zeta_bound (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    ∃ ζe : ℝ, 0 < ζe ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        A.IsControllable B → A.realSpectralRadius ≤ M →
        ∀ {δw : ℝ} {W : Matrix (Fin n) (Fin (m * n + 1)) ℝ}
          {V : Matrix (Fin n) (Fin (m * n + 1 + 1)) ℝ}
          {x xTilde : Matrix (Fin n) (Fin (m * n + 1 + 1)) ℝ}
          {U : Matrix (Fin m) (Fin (m * n + 1)) ℝ},
          0 ≤ δw → δw ≤ ζe * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) →
          IsPhysicalRun (predeterminedPolicy (exactPulseInput n m)) A B W V x xTilde U →
          ‖W‖ ≤ δw → ‖V‖ ≤ 0 →
          ∃ K P, dataNormalizedExactCert xTilde (exactPulseInput n m) δw = some (K, P) ∧
            IsCertificate (compatibilitySet δw 0 xTilde (exactPulseInput n m)) K P := by
  let Ue := exactPulseInput n m; let Te := m * n + 1
  obtain ⟨mX, MX, mr, hmX, hMX, hmr, hbd⟩ := exists_exact_uniform_bounds n m hM
  let C_A := 1 + (1 + M) ^ n; let C_traj := Real.sqrt (Te + 1 : ℝ) * (1 + C_A) ^ Te
  let δ0 := min (min (mX / 2) 1) (mr / 4); let ζ1 := δ0 / C_traj
  let ζ2 := mX * mr / (8 * (MX + 1))
  refine ⟨min ζ1 ζ2, by positivity, fun A B hctrl hρ δw W V x xTilde U hδw hδw_le hrun hW hV ↦ ?_⟩
  obtain ⟨L, hL_unit, hLinv_le, hCbar_gram, hBbar_norm, hAbar_norm⟩ :=
    exists_analysisCoords_of_isControllable hM hctrl hρ
  have hLLinv : L * L⁻¹ = 1 :=
    Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit)
  obtain ⟨hmX_p, hMX_p, hmr_p⟩ := hbd (L⁻¹ * A * L, L⁻¹ * B) ⟨hAbar_norm, hBbar_norm, hCbar_gram⟩
  have hU_eq : U = Ue :=
    (isPhysicalRun_iff.mp hrun).2.2.1.trans (predeterminedPolicy_apply Ue xTilde)
  rw [hU_eq] at hrun
  have hζ_le : ‖L⁻¹‖ * δw ≤ min ζ1 ζ2 :=
    mul_le_of_le_inv_mul_pos hδw (leastSingularValue_controllabilityMatrix_pos hctrl)
      hLinv_le hδw_le
  obtain ⟨hX_diff0, hY_diff0⟩ := physicalRun_analysis_block_diff (ζw := ‖L⁻¹‖ * δw) (ζv := 0)
    hLLinv rfl rfl hAbar_norm hrun
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _)))
    (by simp [norm_le_zero_iff.mp hV])
  have hΔ_le : C_traj * (‖L⁻¹‖ * δw) + 0 ≤ δ0 := by
    have h1 := hζ_le.trans (min_le_left _ _)
    calc C_traj * (‖L⁻¹‖ * δw) + 0 ≤ C_traj * ζ1 := by nlinarith [show 0 < C_traj by positivity]
      _ = δ0 := mul_div_cancel₀ δ0 (by positivity)
  let Xbar := prevBlock (L⁻¹ * xTilde); let Ybar := nextBlock (L⁻¹ * xTilde)
  let X0bar := prevBlock (stateTrajMat (L⁻¹ * A * L) (L⁻¹ * B) Ue 0)
  let Y0bar := nextBlock (stateTrajMat (L⁻¹ * A * L) (L⁻¹ * B) Ue 0)
  have hX_diff : ‖Xbar - X0bar‖ ≤ δ0 := hX_diff0.trans hΔ_le
  have hY_diff : ‖Ybar - Y0bar‖ ≤ δ0 := hY_diff0.trans hΔ_le
  have hXbar_sing : mX / 2 ≤ Matrix.leastSingularValue Xbar :=
    leastSingularValue_sub_ge_half hmX_p hX_diff ((min_le_left _ _).trans (min_le_left _ _))
  have hXbar_norm : ‖Xbar‖ ≤ MX + 1 :=
    l2OpNorm_le_add_one_of_diff hMX_p hX_diff ((min_le_left _ _).trans (min_le_right _ _))
  have hrm_bar : mr / 2 ≤ recordMargin Xbar Ybar := by
    have habs := abs_recordMargin_sub_le X0bar Y0bar (Xbar - X0bar) (Ybar - Y0bar)
    rw [add_sub_cancel, add_sub_cancel] at habs
    have h1 : δ0 ≤ mr / 4 := min_le_right _ _; linarith [(abs_le.mp habs).1]
  have hX_eq : prevBlock xTilde = L * Xbar := by
    dsimp [Xbar]; rw [← prevBlock_mul_left_sf, ← Matrix.mul_assoc, hLLinv, Matrix.one_mul]
  have hY_eq : nextBlock xTilde = L * Ybar := by
    dsimp [Ybar]; rw [← nextBlock_mul_left_sf, ← Matrix.mul_assoc, hLLinv, Matrix.one_mul]
  obtain ⟨S, Sbar, hS_unit, hS_gram, hSbar_unit, hXc_eq, hYc_eq, hSinv_le, hSbar_norm, _⟩ :=
    exists_dataNormFactor_analysis_pullback hL_unit hX_eq hY_eq hmX hXbar_sing hXbar_norm
  have hmargin_c : mr / (2 * (MX + 1)) ≤
    recordMargin (S⁻¹ * prevBlock xTilde) (S⁻¹ * nextBlock xTilde) := by
    rw [hXc_eq, hYc_eq]; exact recordMargin_congr_lower hSbar_unit hMX hrm_bar hSbar_norm
  have hδwc_lt : ‖S⁻¹‖ * δw < recordMargin (S⁻¹ * prevBlock xTilde) (S⁻¹ * nextBlock xTilde) := by
    have h1 : ‖S⁻¹‖ * δw ≤ (2 / mX) * ζ2 := by
      nlinarith [mul_le_mul_of_nonneg_right hSinv_le hδw,
        mul_le_mul_of_nonneg_left (hζ_le.trans (min_le_right _ _)) (show 0 ≤ 2 / mX by positivity)]
    have h2 : (2 / mX) * ζ2 < mr / (2 * (MX + 1)) := by
      have hcalc : (2 / mX) * ζ2 = mr / (4 * (MX + 1)) := by dsimp [ζ2]; field_simp [hmX.ne']; ring
      rw [hcalc]; exact div_lt_div_of_pos_left hmr (by positivity) (by linarith)
    linarith
  obtain ⟨K, P, hcert, _, hcompat⟩ := dataNormalizedExactCert_of_test (U :=
    Ue) hδw hS_unit hS_gram hδwc_lt
  exact ⟨K, P, hcert, hcompat⟩

private lemma mul_pinv_eq_one_of_pos_sf {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [Nonempty r] {Z : Matrix r c ℝ} (hZ_pos : 0 < Matrix.leastSingularValue Z) :
    Z * Z.pinv = 1 := by
  have hpd : (Z * Zᵀ).PosDef :=
    (Matrix.leastSingularValue_pos_iff_posDef_mul_transpose Z).mp hZ_pos
  have hunit : IsUnit (Z * Zᴴ) := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hpd.det_pos.ne'
  rw [Matrix.pinv_eq_of_vecMul_injective
    ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Z).mp hunit), ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (Z * Zᴴ) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private lemma l2OpNorm_pinv_bounds_of_diff {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [DecidableEq c] {Z Z0 : Matrix r c ℝ} {mZ δ0 : ℝ} (hmZ : 0 < mZ)
    (hmZ_p : mZ ≤ Matrix.leastSingularValue Z0) (hZ_diff : ‖Z - Z0‖ ≤ δ0) (hδ0_Z : δ0 ≤ mZ / 2) :
    0 < Matrix.leastSingularValue Z ∧
    ‖Z.pinv‖ ≤ 2 / mZ ∧
    ‖Z0.pinv‖ ≤ mZ⁻¹ ∧
    ‖Z.pinv - Z0.pinv‖ ≤ (4 / mZ ^ 2) * δ0 := by
  have hZ_sing : mZ / 2 ≤ Matrix.leastSingularValue Z :=
    leastSingularValue_sub_ge_half hmZ_p hZ_diff hδ0_Z
  have hZ_pos : 0 < Matrix.leastSingularValue Z := lt_of_lt_of_le (half_pos hmZ) hZ_sing
  have hZ_pinv_norm : ‖Z.pinv‖ ≤ 2 / mZ :=
    (Matrix.l2OpNorm_pinv_le_inv_leastSingularValue hZ_pos).trans
      ((inv_anti₀ (half_pos hmZ) hZ_sing).trans_eq (by field_simp [hmZ.ne']))
  have hZ0_pinv_norm : ‖Z0.pinv‖ ≤ mZ⁻¹ :=
    (Matrix.l2OpNorm_pinv_le_inv_leastSingularValue (lt_of_lt_of_le hmZ hmZ_p)).trans
      (inv_anti₀ hmZ hmZ_p)
  have hpinv_diff : ‖Z.pinv - Z0.pinv‖ ≤ (4 / mZ ^ 2) * δ0 := by
    have h2 : 2 * (Matrix.leastSingularValue Z0)⁻¹ * (Matrix.leastSingularValue Z)⁻¹ ≤
        4 / mZ ^ 2 := by
      calc 2 * (Matrix.leastSingularValue Z0)⁻¹ * (Matrix.leastSingularValue Z)⁻¹
          ≤ 2 * mZ⁻¹ * (mZ / 2)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ hmZ hmZ_p) zero_le_two)
              (inv_anti₀ (half_pos hmZ) hZ_sing) (by positivity) (by positivity)
        _ = 4 / mZ ^ 2 := by field_simp [hmZ.ne']; ring
    exact (Matrix.l2OpNorm_pinv_sub_pinv_le_of_pos (lt_of_lt_of_le hmZ hmZ_p) hZ_pos).trans
      (mul_le_mul h2 hZ_diff (norm_nonneg _) (by positivity))
  exact ⟨hZ_pos, hZ_pinv_norm, hZ0_pinv_norm, hpinv_diff⟩

private lemma measured_analysis_Z_pinv_bounds {n m : ℕ}
    {Xbar X0bar : Matrix (Fin n) (Fin (m * (n + 1))) ℝ}
    {Um : Matrix (Fin m) (Fin (m * (n + 1))) ℝ}
    {mZ δ0 : ℝ} (hmZ : 0 < mZ)
    (hmZ_p : mZ ≤ Matrix.leastSingularValue (regressorMat X0bar Um))
    (hX_diff : ‖Xbar - X0bar‖ ≤ δ0) (hδ0_Z : δ0 ≤ mZ / 2) :
    ‖regressorMat Xbar Um - regressorMat X0bar Um‖ ≤ δ0 ∧
    0 < Matrix.leastSingularValue (regressorMat Xbar Um) ∧
    ‖(regressorMat Xbar Um).pinv‖ ≤ 2 / mZ ∧
    ‖(regressorMat X0bar Um).pinv‖ ≤ mZ⁻¹ ∧
    ‖(regressorMat Xbar Um).pinv - (regressorMat X0bar Um).pinv‖ ≤ (4 / mZ ^ 2) * δ0 := by
  have hZ_diff : ‖regressorMat Xbar Um - regressorMat X0bar Um‖ ≤ δ0 := by
    rw [show regressorMat Xbar Um - regressorMat X0bar Um = Matrix.fromRows (Xbar - X0bar) 0 by
      ext (i | i) t <;> simp [regressorMat_def]]
    exact (l2OpNorm_fromRows_le_add _ _).trans (by simp [hX_diff])
  exact ⟨hZ_diff, l2OpNorm_pinv_bounds_of_diff hmZ hmZ_p hZ_diff hδ0_Z⟩

private lemma measured_analysis_Z_bounds {n m : ℕ} [NeZero n]
    {Xbar Ybar X0bar Y0bar : Matrix (Fin n) (Fin (m * (n + 1))) ℝ}
    {Um : Matrix (Fin m) (Fin (m * (n + 1))) ℝ}
    {mZ MY δ0 : ℝ} (hmZ : 0 < mZ) (hMY : 0 ≤ MY) (hδ0 : 0 < δ0)
    (hMY_p : ‖Y0bar‖ ≤ MY) (hmZ_p : mZ ≤ Matrix.leastSingularValue (regressorMat X0bar Um))
    (hX_diff : ‖Xbar - X0bar‖ ≤ δ0) (hY_diff : ‖Ybar - Y0bar‖ ≤ δ0) (hδ0_Z : δ0 ≤ mZ / 2) :
    ‖regressorMat Xbar Um - regressorMat X0bar Um‖ ≤ δ0 ∧
    0 < Matrix.leastSingularValue (regressorMat Xbar Um) ∧
    regressorMat Xbar Um * (regressorMat Xbar Um).pinv = 1 ∧
    ‖(regressorMat X0bar Um).pinv‖ ≤ mZ⁻¹ ∧
    ‖lsFitAB Xbar Ybar Um - lsFitAB X0bar Y0bar Um‖ ≤ (2 / mZ + MY * (4 / mZ ^ 2)) * δ0 := by
  obtain ⟨hZ_diff, hZ_pos, hZ_pinv_norm, hZ0_pinv_norm, hpinv_diff⟩ :=
    measured_analysis_Z_pinv_bounds hmZ hmZ_p hX_diff hδ0_Z
  let Z := regressorMat Xbar Um
  let Z0 := regressorMat X0bar Um
  have hAB_diff : ‖lsFitAB Xbar Ybar Um - lsFitAB X0bar Y0bar Um‖ ≤
      (2 / mZ + MY * (4 / mZ ^ 2)) * δ0 := by
    rw [show lsFitAB Xbar Ybar Um - lsFitAB X0bar Y0bar Um =
        (Ybar - Y0bar) * Z.pinv + Y0bar * (Z.pinv - Z0.pinv) by
      rw [lsFitAB_def, lsFitAB_def]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
    calc ‖(Ybar - Y0bar) * Z.pinv + Y0bar * (Z.pinv - Z0.pinv)‖
        ≤ δ0 * (2 / mZ) + MY * ((4 / mZ ^ 2) * δ0) :=
          (norm_add_le _ _).trans (add_le_add
            ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul hY_diff hZ_pinv_norm (norm_nonneg _) hδ0.le))
            ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul hMY_p hpinv_diff (norm_nonneg _) (by positivity))))
      _ = (2 / mZ + MY * (4 / mZ ^ 2)) * δ0 := by ring
  exact ⟨hZ_diff, hZ_pos, mul_pinv_eq_one_of_pos_sf hZ_pos, hZ0_pinv_norm, hAB_diff⟩

private lemma measured_analysis_estimates {n m : ℕ} [NeZero n]
    {Xbar Ybar X0bar Y0bar : Matrix (Fin n) (Fin (m * (n + 1))) ℝ}
    {Um : Matrix (Fin m) (Fin (m * (n + 1))) ℝ}
    {mX MX MY mPerp mZ MAhat mr δ0 : ℝ}
    (hmZ : 0 < mZ) (hMY : 0 ≤ MY) (hδ0 : 0 < δ0)
    (hmX_p : mX ≤ Matrix.leastSingularValue X0bar) (hMX_p : ‖X0bar‖ ≤ MX)
    (hMY_p : ‖Y0bar‖ ≤ MY) (hmPerp_p : mPerp ≤ sigmaPerp X0bar Um)
    (hmZ_p : mZ ≤ Matrix.leastSingularValue (regressorMat X0bar Um))
    (hMAhat_p : ‖lsFitA X0bar Y0bar Um‖ ≤ MAhat)
    (hmr_p : mr ≤ recordMargin X0bar (lsFitY X0bar Y0bar Um))
    (hX_diff : ‖Xbar - X0bar‖ ≤ δ0) (hY_diff : ‖Ybar - Y0bar‖ ≤ δ0)
    (hδ0_mX : δ0 ≤ mX / 2) (hδ0_1 : δ0 ≤ 1)
    (hδ0_perp : δ0 ≤ mPerp / 2) (hδ0_Z : δ0 ≤ mZ / 2)
    (hδ0_AB : δ0 ≤ 1 / (2 / mZ + MY * (4 / mZ ^ 2) + 1))
    (hδ0_mr : δ0 ≤ mr / (2 * (1 + ((2 / mZ + MY * (4 / mZ ^ 2)) * (MX + 1 + ‖Um‖) +
      MY * mZ⁻¹)))) :
    mX / 2 ≤ Matrix.leastSingularValue Xbar ∧
    ‖Xbar‖ ≤ MX + 1 ∧
    mPerp / 2 ≤ sigmaPerp Xbar Um ∧
    0 < Matrix.leastSingularValue (regressorMat Xbar Um) ∧
    regressorMat Xbar Um * (regressorMat Xbar Um).pinv = 1 ∧
    ‖lsFitA Xbar Ybar Um‖ ≤ MAhat + 1 ∧
    mr / 2 ≤ recordMargin Xbar (lsFitY Xbar Ybar Um) := by
  let C_AB := 2 / mZ + MY * (4 / mZ ^ 2)
  let C_Yhat := C_AB * (MX + 1 + ‖Um‖) + MY * mZ⁻¹
  have hXbar_sing : mX / 2 ≤ Matrix.leastSingularValue Xbar :=
    leastSingularValue_sub_ge_half hmX_p hX_diff hδ0_mX
  have hXbar_norm : ‖Xbar‖ ≤ MX + 1 := l2OpNorm_le_add_one_of_diff hMX_p hX_diff hδ0_1
  have hperp_bar : mPerp / 2 ≤ sigmaPerp Xbar Um := by
    rw [sigmaPerp_def]
    have habs := Matrix.abs_leastSingularValue_sub_le_l2OpNorm (X0bar * inputNullProj Um)
      ((Xbar - X0bar) * inputNullProj Um)
    rw [← Matrix.add_mul, add_sub_cancel] at habs
    have hnorm_p : ‖(Xbar - X0bar) * inputNullProj Um‖ ≤ δ0 :=
      (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (l2OpNorm_inputNullProj_le_one Um)).trans hX_diff)
    rw [sigmaPerp_def] at hmPerp_p
    linarith [(abs_le.mp habs).1, hnorm_p, hδ0_perp]
  obtain ⟨hZ_diff, hZ_pos, hZ_pinv_one, hZ0_pinv_norm, hAB_diff⟩ :=
    measured_analysis_Z_bounds hmZ hMY hδ0 hMY_p hmZ_p hX_diff hY_diff hδ0_Z
  have hMX_nonneg : 0 ≤ MX := (norm_nonneg _).trans hMX_p
  have hAhat_bar : ‖lsFitA Xbar Ybar Um‖ ≤ MAhat + 1 := by
    have hsub_le : ‖lsFitA Xbar Ybar Um - lsFitA X0bar Y0bar Um‖ ≤ C_AB * δ0 := by
      rw [show lsFitA Xbar Ybar Um - lsFitA X0bar Y0bar Um =
          (lsFitAB Xbar Ybar Um - lsFitAB X0bar Y0bar Um).submatrix id Sum.inl by
        ext i j; simp [lsFitA_def]]
      exact (l2OpNorm_submatrix_inl_le _).trans hAB_diff
    have hCAB_le : C_AB * δ0 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hδ0_AB (by positivity)).trans
        (by rw [mul_one_div]; exact (div_le_one (by positivity)).mpr (by linarith))
    exact l2OpNorm_le_add_one_of_diff hMAhat_p (hsub_le.trans hCAB_le) le_rfl
  have hYhat_diff : ‖lsFitY Xbar Ybar Um - lsFitY X0bar Y0bar Um‖ ≤ C_Yhat * δ0 := by
    let Z := regressorMat Xbar Um
    let Z0 := regressorMat X0bar Um
    have hZ_norm : ‖Z‖ ≤ MX + 1 + ‖Um‖ := by
      rw [show Z = regressorMat Xbar Um from rfl, regressorMat_def]
      exact (l2OpNorm_fromRows_le_add _ _).trans (by linarith)
    have hAB0_norm : ‖lsFitAB X0bar Y0bar Um‖ ≤ MY * mZ⁻¹ := by
      rw [lsFitAB_def]; exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hMY_p hZ0_pinv_norm (norm_nonneg _) (by positivity))
    rw [show lsFitY Xbar Ybar Um - lsFitY X0bar Y0bar Um =
        (lsFitAB Xbar Ybar Um - lsFitAB X0bar Y0bar Um) * Z + lsFitAB X0bar Y0bar Um * (Z - Z0) by
      rw [lsFitY_def, lsFitY_def]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel]
    calc ‖(lsFitAB Xbar Ybar Um - lsFitAB X0bar Y0bar Um) * Z + lsFitAB X0bar Y0bar Um * (Z - Z0)‖
        ≤ (C_AB * δ0) * (MX + 1 + ‖Um‖) + (MY * mZ⁻¹) * δ0 :=
          (norm_add_le _ _).trans (add_le_add
            ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul hAB_diff hZ_norm (norm_nonneg _) (by positivity)))
            ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul hAB0_norm hZ_diff (norm_nonneg _) (by positivity))))
      _ = C_Yhat * δ0 := by dsimp [C_Yhat]; ring
  have hrm_bar : mr / 2 ≤ recordMargin Xbar (lsFitY Xbar Ybar Um) := by
    have habs := abs_recordMargin_sub_le X0bar (lsFitY X0bar Y0bar Um)
      (Xbar - X0bar) (lsFitY Xbar Ybar Um - lsFitY X0bar Y0bar Um)
    rw [add_sub_cancel, add_sub_cancel] at habs
    have h1 : δ0 ≤ (mr / 2) / (1 + C_Yhat) := by
      rw [div_div]; exact hδ0_mr
    have hCY_nonneg : 0 ≤ C_Yhat := by positivity
    have hmul : (1 + C_Yhat) * δ0 ≤ mr / 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (mul_div_cancel₀ (mr / 2) (by positivity))
    linarith [(abs_le.mp habs).1]
  exact ⟨hXbar_sing, hXbar_norm, hperp_bar, hZ_pos, hZ_pinv_one, hAhat_bar, hrm_bar⟩

private lemma measured_pullback_cert {n m T : ℕ} [NeZero n]
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_unit : IsUnit L)
    {xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {Um : Matrix (Fin m) (Fin T) ℝ}
    {mX MX mPerp MAhat mr δw δv ζ2 ζ3 : ℝ}
    (hmX : 0 < mX) (hMX : 1 ≤ MX) (hmPerp : 0 < mPerp) (hMAhat : 1 ≤ MAhat) (hmr : 0 < mr)
    (hδw : 0 ≤ δw) (hδv : 0 ≤ δv)
    (hζ2_def : ζ2 = mX * mPerp / (8 * (MX + 1)))
    (hζ3_def : ζ3 = mX * mr / (16 * (MX + 1) * (2 + (2 / mX) * (MAhat + 1) * (MX + 1))))
    (hLw2 : ‖L⁻¹‖ * δw ≤ ζ3) (hLv2 : ‖L⁻¹‖ * δv ≤ ζ2) (hLv3 : ‖L⁻¹‖ * δv ≤ ζ3)
    (hXbar_sing : mX / 2 ≤ Matrix.leastSingularValue (prevBlock (L⁻¹ * xTilde)))
    (hXbar_norm : ‖prevBlock (L⁻¹ * xTilde)‖ ≤ MX + 1)
    (hperp_bar : mPerp / 2 ≤ sigmaPerp (prevBlock (L⁻¹ * xTilde)) Um)
    (hZ_pinv_one :
      regressorMat (prevBlock (L⁻¹ * xTilde)) Um *
        (regressorMat (prevBlock (L⁻¹ * xTilde)) Um).pinv = 1)
    (hAhat_bar : ‖lsFitA (prevBlock (L⁻¹ * xTilde)) (nextBlock (L⁻¹ * xTilde)) Um‖ ≤ MAhat + 1)
    (hrm_bar :
      mr / 2 ≤
        recordMargin (prevBlock (L⁻¹ * xTilde))
          (lsFitY (prevBlock (L⁻¹ * xTilde)) (nextBlock (L⁻¹ * xTilde)) Um)) :
    ∃ K P, dataNormalizedMeasuredCert xTilde Um δw δv = some (K, P) ∧
      IsCertificate (compatibilitySet δw δv xTilde Um) K P := by
  have hLLinv : L * L⁻¹ = 1 :=
    Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit)
  let Xbar := prevBlock (L⁻¹ * xTilde)
  let Ybar := nextBlock (L⁻¹ * xTilde)
  let M_Ac := (2 / mX) * (MAhat + 1) * (MX + 1)
  have hX_eq : prevBlock xTilde = L * Xbar := by
    dsimp [Xbar]; rw [← prevBlock_mul_left_sf, ← Matrix.mul_assoc, hLLinv, Matrix.one_mul]
  have hY_eq : nextBlock xTilde = L * Ybar := by
    dsimp [Ybar]; rw [← nextBlock_mul_left_sf, ← Matrix.mul_assoc, hLLinv, Matrix.one_mul]
  obtain ⟨S, Sbar, hS_unit, hS_gram, hSbar_unit, hXc_eq, hYc_eq, hSinv_le, hSbar_norm,
    hSbar_inv_le⟩ :=
    exists_dataNormFactor_analysis_pullback hL_unit hX_eq hY_eq hmX hXbar_sing hXbar_norm
  let Xc := S⁻¹ * prevBlock xTilde; let Yc := S⁻¹ * nextBlock xTilde
  have hSinv_w : ‖S⁻¹‖ * δw ≤ (2 / mX) * (‖L⁻¹‖ * δw) := by
    nlinarith [mul_le_mul_of_nonneg_right hSinv_le hδw]
  have hSinv_v : ‖S⁻¹‖ * δv ≤ (2 / mX) * (‖L⁻¹‖ * δv) := by
    nlinarith [mul_le_mul_of_nonneg_right hSinv_le hδv]
  have hσ_c : mPerp / (2 * (MX + 1)) ≤ sigmaPerp Xc Um := by
    dsimp [Xc]; rw [hXc_eq, sigmaPerp_def, Matrix.mul_assoc]
    change mPerp / 2 ≤ sigmaPerp Xbar Um at hperp_bar
    rw [sigmaPerp_def] at hperp_bar
    have h1 : mPerp / 2 ≤
        (MX + 1) * Matrix.leastSingularValue (Sbar⁻¹ * (Xbar * inputNullProj Um)) :=
      hperp_bar.trans ((Matrix.leastSingularValue_le_l2OpNorm_mul_leastSingularValue_inv_mul
        hSbar_unit (Xbar * inputNullProj Um)).trans
        (mul_le_mul_of_nonneg_right hSbar_norm (Matrix.leastSingularValue_nonneg _)))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hSinv_v_le : ‖S⁻¹‖ * δv ≤ mPerp / (4 * (MX + 1)) := by
    calc ‖S⁻¹‖ * δv ≤ (2 / mX) * ζ2 :=
      hSinv_v.trans (mul_le_mul_of_nonneg_left hLv2 (by positivity))
      _ = mPerp / (4 * (MX + 1)) := by rw [hζ2_def]; field_simp [hmX.ne']; ring
  have hσ_lt : ‖S⁻¹‖ * δv < sigmaPerp Xc Um :=
    hSinv_v_le.trans_lt
      ((div_lt_div_of_pos_left hmPerp (by positivity) (by linarith)).trans_le hσ_c)
  have hden_ge : 1 / 2 ≤ 1 - (‖S⁻¹‖ * δv) / sigmaPerp Xc Um := by
    have hdiv : (‖S⁻¹‖ * δv) / sigmaPerp Xc Um ≤ 1 / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hσ_c)]
      have h3 : (1 / 2 : ℝ) * (mPerp / (2 * (MX + 1))) = mPerp / (4 * (MX + 1)) := by
        field_simp; ring
      exact hSinv_v_le.trans (h3.symm.trans_le (mul_le_mul_of_nonneg_left hσ_c (by norm_num)))
    linarith
  obtain ⟨hAc_eq, hYc_fit⟩ := lsFit_inv_mul_of_mul_pinv_eq_one hSbar_unit hZ_pinv_one
  have hAc_norm : ‖lsFitA Xc Yc Um‖ ≤ M_Ac := by
    dsimp [Xc, Yc]; rw [hXc_eq, hYc_eq, hAc_eq]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
      ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hSbar_inv_le hAhat_bar (norm_nonneg _) (by positivity)))
      hSbar_norm (norm_nonneg _) (by positivity))
  have hmargin_c : mr / (2 * (MX + 1)) ≤ recordMargin Xc (lsFitY Xc Yc Um) := by
    dsimp [Xc, Yc]; rw [hXc_eq, hYc_eq, hYc_fit]
    exact recordMargin_congr_lower hSbar_unit hMX hrm_bar hSbar_norm
  have hη_lt :
      enclosureRadius (‖S⁻¹‖ * δw) (‖S⁻¹‖ * δv) Xc Yc Um < recordMargin Xc (lsFitY Xc Yc Um) := by
    rw [enclosureRadius_def]
    have hMAc_nonneg : 0 ≤ M_Ac :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have hζ3_nonneg : 0 ≤ ζ3 := by
      rw [hζ3_def]
      exact div_nonneg (mul_nonneg hmX.le hmr.le)
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith [hMAc_nonneg]))
    have hnum_le :
        ‖S⁻¹‖ * δw + (1 + ‖lsFitA Xc Yc Um‖) * (‖S⁻¹‖ * δv) ≤ (2 / mX) * (2 + M_Ac) * ζ3 := by
      calc ‖S⁻¹‖ * δw + (1 + ‖lsFitA Xc Yc Um‖) * (‖S⁻¹‖ * δv)
          ≤ (2 / mX) * ζ3 + (1 + M_Ac) * ((2 / mX) * ζ3) :=
            add_le_add (hSinv_w.trans (mul_le_mul_of_nonneg_left hLw2 (by positivity)))
              (mul_le_mul (add_le_add_right hAc_norm 1)
                (hSinv_v.trans (mul_le_mul_of_nonneg_left hLv3 (by positivity)))
                (by positivity) (by positivity))
        _ = (2 / mX) * (2 + M_Ac) * ζ3 := by ring
    have hlt_rhs : ((2 / mX) * (2 + M_Ac) * ζ3) / (1 / 2) < mr / (2 * (MX + 1)) := by
      have heq : ((2 / mX) * (2 + M_Ac) * ζ3) / (1 / 2) = mr / (4 * (MX + 1)) := by
        rw [hζ3_def]; dsimp [M_Ac]; field_simp [hmX.ne', show 2 + M_Ac ≠ 0 by linarith]; ring
      rw [heq]; exact div_lt_div_of_pos_left hmr (by positivity) (by linarith)
    exact ((div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge).trans_lt hlt_rhs).trans_le
      hmargin_c
  exact dataNormalizedMeasuredCert_of_test hδw hδv hS_unit hS_gram hσ_lt hη_lt

private lemma exists_measured_zeta_bound (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    ∃ ζm : ℝ, 0 < ζm ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        A.IsControllable B → A.realSpectralRadius ≤ M →
        ∀ {δw δv : ℝ} {W : Matrix (Fin n) (Fin (m * (n + 1))) ℝ}
          {V : Matrix (Fin n) (Fin (m * (n + 1) + 1)) ℝ}
          {x xTilde : Matrix (Fin n) (Fin (m * (n + 1) + 1)) ℝ}
          {U : Matrix (Fin m) (Fin (m * (n + 1))) ℝ},
          0 ≤ δw → 0 ≤ δv →
          δw ≤ ζm * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) →
          δv ≤ ζm * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) →
          IsPhysicalRun (predeterminedPolicy (measPulseInput n m)) A B W V x xTilde U →
          ‖W‖ ≤ δw → ‖V‖ ≤ δv →
          ∃ K P, dataNormalizedMeasuredCert xTilde (measPulseInput n m) δw δv = some (K, P) ∧
            IsCertificate (compatibilitySet δw δv xTilde (measPulseInput n m)) K P := by
  let Um := measPulseInput n m; let Tm := m * (n + 1)
  obtain ⟨mX, MX, MY, mPerp, mZ, MAhat, mr, hmX, hMX, hMY, hmPerp, hmZ, hMAhat, hmr, hbd⟩ :=
    exists_measured_uniform_bounds n m hM
  let C_A := 1 + (1 + M) ^ n; let C_traj := Real.sqrt (Tm + 1 : ℝ) * (1 + C_A) ^ Tm
  let C_AB := 2 / mZ + MY * (4 / mZ ^ 2); let C_Yhat := C_AB * (MX + 1 + ‖Um‖) + MY * mZ⁻¹
  let δ0 := min (min (min (mX / 2) 1) (min (mPerp / 2) (mZ / 2)))
    (min (1 / (C_AB + 1)) (mr / (2 * (1 + C_Yhat))))
  have hδ0 : 0 < δ0 := by positivity
  let M_Ac := (2 / mX) * (MAhat + 1) * (MX + 1); let ζ1 := δ0 / (C_traj + 1)
  let ζ2 := mX * mPerp / (8 * (MX + 1)); let ζ3 := mX * mr / (16 * (MX + 1) * (2 + M_Ac))
  refine ⟨min (min ζ1 ζ2) ζ3, by positivity,
    fun A B hctrl hρ δw δv W V x xTilde U hδw hδv hδw_le hδv_le hrun hW hV ↦ ?_⟩
  obtain ⟨L, hL_unit, hLinv_le, hCbar_gram, hBbar_norm, hAbar_norm⟩ :=
    exists_analysisCoords_of_isControllable hM hctrl hρ
  have hLLinv : L * L⁻¹ = 1 :=
    Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit)
  obtain ⟨hmX_p, hMX_p, hMY_p, hmPerp_p, hmZ_p, hMAhat_p, hmr_p⟩ :=
    hbd (L⁻¹ * A * L, L⁻¹ * B) ⟨hAbar_norm, hBbar_norm, hCbar_gram⟩
  have hU_eq : U = Um :=
    (isPhysicalRun_iff.mp hrun).2.2.1.trans (predeterminedPolicy_apply Um xTilde)
  rw [hU_eq] at hrun
  have hs_pos := leastSingularValue_controllabilityMatrix_pos hctrl
  have hζw_le : ‖L⁻¹‖ * δw ≤ min (min ζ1 ζ2) ζ3 :=
    mul_le_of_le_inv_mul_pos hδw hs_pos hLinv_le hδw_le
  have hζv_le : ‖L⁻¹‖ * δv ≤ min (min ζ1 ζ2) ζ3 :=
    mul_le_of_le_inv_mul_pos hδv hs_pos hLinv_le hδv_le
  obtain ⟨hX_diff0, hY_diff0⟩ := physicalRun_analysis_block_diff (ζw := ‖L⁻¹‖ * δw)
    (ζv := ‖L⁻¹‖ * δv) hLLinv rfl rfl hAbar_norm hrun
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _)))
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _)))
  have hΔ_le : C_traj * (‖L⁻¹‖ * δw) + ‖L⁻¹‖ * δv ≤ δ0 := by
    have hw1 : ‖L⁻¹‖ * δw ≤ ζ1 := hζw_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hv1 : ‖L⁻¹‖ * δv ≤ ζ1 := hζv_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    calc C_traj * (‖L⁻¹‖ * δw) + ‖L⁻¹‖ * δv
        ≤ (C_traj + 1) * ζ1 := by
          nlinarith [mul_le_mul_of_nonneg_left hw1 (show 0 ≤ C_traj by positivity)]
      _ = δ0 := mul_div_cancel₀ δ0 (by positivity)
  obtain ⟨hXbar_sing, hXbar_norm, hperp_bar, _, hZ_pinv_one, hAhat_bar, hrm_bar⟩ :=
    measured_analysis_estimates hmZ (by positivity) hδ0 hmX_p hMX_p hMY_p hmPerp_p hmZ_p
      hMAhat_p hmr_p (hX_diff0.trans hΔ_le) (hY_diff0.trans hΔ_le)
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  have hLw3 : ‖L⁻¹‖ * δw ≤ ζ3 := hζw_le.trans (min_le_right _ _)
  have hLv2' : ‖L⁻¹‖ * δv ≤ ζ2 := hζv_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hLv3' : ‖L⁻¹‖ * δv ≤ ζ3 := hζv_le.trans (min_le_right _ _)
  exact measured_pullback_cert (ζ2 := ζ2) (ζ3 := ζ3) hL_unit hmX hMX hmPerp hMAhat hmr hδw hδv
    rfl rfl hLw3 hLv2' hLv3' hXbar_sing hXbar_norm hperp_bar hZ_pinv_one hAhat_bar hrm_bar

/-- Uniform short-experiment floor (`\label{thm:short-floor}`, `\eqref{eq:short-guarantee}`):
for fixed `n, m ≥ 1` and `M ≥ 0`, there exists `α > 0` depending only on `n, m, M` such that
every controllable real pair `(A, B)` with `ρ(A) ≤ M` satisfies
`E_exact ≥ α * σ_min(𝒞)` and `E_meas^κ ≥ α * σ_min(𝒞) / max 1 κ`, with every admissible
physical record certified by `dataNormalizedExactCert` and `dataNormalizedMeasuredCert`. -/
theorem short_experiment_floor (n m : ℕ) [NeZero n] [NeZero m] {M : ℝ} (hM : 0 ≤ M) :
    ∃ α : ℝ, 0 < α ∧
      ∀ {κ : ℝ}, 0 ≤ κ →
        ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
          A.IsControllable B → A.realSpectralRadius ≤ M →
            α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) ≤
              exactPulseTolerance A B ∧
            α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) / max 1 κ ≤
              measPulseTolerance κ A B ∧
            (∀ {eps : ℝ} {W : Matrix (Fin n) (Fin (m * n + 1)) ℝ}
                {V : Matrix (Fin n) (Fin (m * n + 1 + 1)) ℝ}
                {x xTilde : Matrix (Fin n) (Fin (m * n + 1 + 1)) ℝ}
                {U : Matrix (Fin m) (Fin (m * n + 1)) ℝ},
              0 ≤ eps →
              eps ≤
                α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) →
              IsPhysicalRun (predeterminedPolicy (exactPulseInput n m)) A B W V x xTilde U →
              ‖W‖ ≤ eps * Real.sqrt (m * n + 1 : ℝ) →
              ‖V‖ ≤ 0 * eps * Real.sqrt (m * n + 1 : ℝ) →
              ∃ K P,
                dataNormalizedExactCert xTilde (exactPulseInput n m)
                  (eps * Real.sqrt (m * n + 1 : ℝ)) = some (K, P) ∧
                IsCertificate
                  (compatibilitySet (eps * Real.sqrt (m * n + 1 : ℝ)) 0 xTilde
                    (exactPulseInput n m)) K P) ∧
            (∀ {eps : ℝ} {W : Matrix (Fin n) (Fin (m * (n + 1))) ℝ}
                {V : Matrix (Fin n) (Fin (m * (n + 1) + 1)) ℝ}
                {x xTilde : Matrix (Fin n) (Fin (m * (n + 1) + 1)) ℝ}
                {U : Matrix (Fin m) (Fin (m * (n + 1))) ℝ},
              0 ≤ eps →
              eps * max 1 κ ≤
                α * Matrix.leastSingularValue (Matrix.controllabilityMatrix A B) →
              IsPhysicalRun (predeterminedPolicy (measPulseInput n m)) A B W V x xTilde U →
              ‖W‖ ≤ eps * Real.sqrt (m * (n + 1) : ℝ) →
              ‖V‖ ≤ κ * eps * Real.sqrt (m * (n + 1) : ℝ) →
              ∃ K P,
                dataNormalizedMeasuredCert xTilde (measPulseInput n m)
                  (eps * Real.sqrt (m * (n + 1) : ℝ))
                  (κ * eps * Real.sqrt (m * (n + 1) : ℝ)) = some (K, P) ∧
                IsCertificate
                  (compatibilitySet (eps * Real.sqrt (m * (n + 1) : ℝ))
                    (κ * eps * Real.sqrt (m * (n + 1) : ℝ)) xTilde
                    (measPulseInput n m)) K P) := by
  obtain ⟨ζe, hζe, hexact⟩ := exists_exact_zeta_bound n m hM
  obtain ⟨ζm, hζm, hmeas⟩ := exists_measured_zeta_bound n m hM
  let sqe := Real.sqrt (m * n + 1 : ℝ); let sqm := Real.sqrt (m * (n + 1) : ℝ)
  have hsqe : 0 < sqe := Real.sqrt_pos.mpr (by positivity)
  have hsqm : 0 < sqm := Real.sqrt_pos.mpr
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))) (by positivity))
  let α := min (min (ζe / sqe) (ζm / sqm)) (min ζe ζm)
  have hα : 0 < α := lt_min (lt_min (div_pos hζe hsqe) (div_pos hζm hsqm)) (lt_min hζe hζm)
  refine ⟨α, hα, fun {κ} hκ A B hctrl hρ ↦ ?_⟩
  let sC := Matrix.leastSingularValue (Matrix.controllabilityMatrix A B)
  have hsC : 0 ≤ sC := Matrix.leastSingularValue_nonneg _
  refine ⟨?_, ?_, fun {eps W V x xTilde U} heps hle hrun hW hV ↦ ?_,
    fun {eps W V x xTilde U} heps hle hrun hW hV ↦ ?_⟩
  · rw [exactPulseTolerance_def]
    refine le_tolerance_of_forall_lt le_rfl
      (isCausalPolicy_predeterminedPolicy (exactPulseInput_colVec_norm_le_one n m))
      fun eps heps0 heps ↦ isCertifiedLevel_iff.mpr ⟨heps0, fun W V x xTilde U hrun hW hV ↦ ?_⟩
    have hU_eq : U = exactPulseInput n m :=
      (isPhysicalRun_iff.mp hrun).2.2.1.trans (predeterminedPolicy_apply _ _)
    rw [hU_eq] at hrun ⊢
    have hα_sqe : α * sqe ≤ ζe :=
      (le_div_iff₀ hsqe).mp ((min_le_left _ _).trans (min_le_left (ζe / sqe) _))
    have hprod : eps * sqe ≤ ζe * sC := by
      nlinarith [hα_sqe, mul_le_mul_of_nonneg_right heps.le hsqe.le]
    have hW' : ‖W‖ ≤ eps * sqe := by simpa [sqe] using hW
    have hV' : ‖V‖ ≤ 0 := by
      have hv0 : ‖V‖ ≤ 0 * eps * Real.sqrt (↑(m * n + 1)) := hV; simpa using hv0
    obtain ⟨K, P, _, hKP⟩ := hexact A B hctrl hρ (mul_nonneg heps0 hsqe.le) hprod hrun hW' hV'
    simpa [sqe] using isCertifiable_iff.mpr ⟨⟨(A, B), hrun.mem_compatibilitySet hW' hV'⟩, K, P, hKP⟩
  · rw [measPulseTolerance_def]
    refine le_tolerance_of_forall_lt hκ
      (isCausalPolicy_predeterminedPolicy (measPulseInput_colVec_norm_le_one n m))
      fun eps heps0 heps ↦ isCertifiedLevel_iff.mpr ⟨heps0, fun W V x xTilde U hrun hW hV ↦ ?_⟩
    have hU_eq : U = measPulseInput n m :=
      (isPhysicalRun_iff.mp hrun).2.2.1.trans (predeterminedPolicy_apply _ _)
    rw [hU_eq] at hrun ⊢
    have hmax_pos : 0 < max 1 κ := lt_of_lt_of_le zero_lt_one (le_max_left 1 κ)
    have hα_sqm : α * sqm ≤ ζm :=
      (le_div_iff₀ hsqm).mp ((min_le_left _ _).trans (min_le_right (ζe / sqe) _))
    have hmain : (eps * max 1 κ) * sqm ≤ ζm * sC := by
      nlinarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ hmax_pos).mp heps.le) hsqm.le]
    have hw_bd : eps * sqm ≤ ζm * sC :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right heps0 (le_max_left 1 κ))
        hsqm.le).trans hmain
    have hv_bd : κ * eps * sqm ≤ ζm * sC :=
      (mul_le_mul_of_nonneg_right
        (by rw [mul_comm κ eps]; exact mul_le_mul_of_nonneg_left (le_max_right 1 κ) heps0)
        hsqm.le).trans hmain
    have hW' : ‖W‖ ≤ eps * sqm := by simpa [sqm] using hW
    have hV' : ‖V‖ ≤ κ * eps * sqm := by simpa [sqm] using hV
    obtain ⟨K, P, _, hKP⟩ := hmeas A B hctrl hρ
      (mul_nonneg heps0 hsqm.le) (mul_nonneg (mul_nonneg hκ heps0) hsqm.le) hw_bd hv_bd hrun hW' hV'
    simpa [sqm] using isCertifiable_iff.mpr ⟨⟨(A, B), hrun.mem_compatibilitySet hW' hV'⟩, K, P, hKP⟩
  · have hα_sqe : α * sqe ≤ ζe :=
      (le_div_iff₀ hsqe).mp ((min_le_left _ _).trans (min_le_left (ζe / sqe) _))
    have hprod : eps * sqe ≤ ζe * sC := by
      nlinarith [hα_sqe, mul_le_mul_of_nonneg_right hle hsqe.le]
    exact hexact A B hctrl hρ (mul_nonneg heps hsqe.le) hprod hrun hW (by simpa using hV)
  · have hα_sqm : α * sqm ≤ ζm :=
      (le_div_iff₀ hsqm).mp ((min_le_left _ _).trans (min_le_right (ζe / sqe) _))
    have hbound : eps * sqm * max 1 κ ≤ ζm * sC := by
      have h1 : (eps * max 1 κ) * sqm ≤ (α * sC) * sqm :=
        mul_le_mul_of_nonneg_right hle hsqm.le
      have h2 : (α * sC) * sqm = (α * sqm) * sC := by ring
      have h3 : (α * sqm) * sC ≤ ζm * sC := mul_le_mul_of_nonneg_right hα_sqm hsC
      nlinarith
    have hv_bound : κ * eps * sqm ≤ ζm * sC := by
      calc κ * eps * sqm = (eps * sqm) * κ := by ring
        _ ≤ eps * sqm * max 1 κ :=
          mul_le_mul_of_nonneg_left (le_max_right 1 κ) (mul_nonneg heps hsqm.le)
        _ ≤ ζm * sC := hbound
    exact hmeas A B hctrl hρ (mul_nonneg heps hsqm.le) (mul_nonneg (mul_nonneg hκ heps) hsqm.le)
      ((le_mul_of_one_le_right (mul_nonneg heps hsqm.le) (le_max_left 1 κ)).trans hbound)
      hv_bound hrun hW hV

end ShortExperimentFloor

end Papers.arxiv_2610_02187
