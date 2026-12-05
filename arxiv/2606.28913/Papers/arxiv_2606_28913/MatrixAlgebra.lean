module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Guo, Ji-Feng Zhang, "Distributed
   recursive binary identification under tampering and non-persistent excitation",
   arXiv:2606.28913, https://arxiv.org/abs/2606.28913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28913.Defs

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Prestability
import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Matrix Algebra, Positive Definiteness, Projection Bounds, and Log-Determinant Estimates

This module formalizes the deterministic matrix-algebraic foundations of Section 3 of
arXiv:2606.28913:
1. Strict positivity and sign identities for `betaBar` and `betaNode`.
2. Gain bounds `0 < a_{k,i} ≤ 1`, positive definiteness preservation along the ATC covariance
   recursion (`matP`, `barP`, `blockP`, `blockBarP`), and the Sherman–Morrison–Woodbury inverse
   identity `(barP_{k+1,i})⁻¹ = P_{k,i}⁻¹ + β_i^2 φ_{k,i} φ_{k,i}ᵀ`.
3. The cross-term and quadratic gain identities (`\eqref{eq:B-identity}`,
   `\eqref{eq:key-identity-B}`) and the stacked estimation error recursion
   (`\eqref{eq:block_err_rec}`).
4. Uniform boundedness (`\ref{lem:bounded}`): unconditional norm bound `‖ψ_{k+1,i}‖ ≤ L`, the
   sharp one-dimensional (`p = 1`) bound `‖θ_{k+1,i}‖ ≤ L`, and an explicit `n = 2, p = 2`
   counterexample showing that the matrix-weighted combination can exit `Ω` when `p ≥ 2`.
5. Covariance Loewner and determinant inequalities (`\ref{lem:P-rel}`), the log-determinant
   sum bound (`\eqref{eq:logdet-bound-B}`), and the logarithmic growth bound (`\eqref{bound2}`).
-/

namespace Papers.arxiv_2606_28913

open scoped Matrix MatrixOrder

public section

/-! ### Curvature Gain Constants `betaBar` and `betaNode` -/

private lemma signType_sign_of_neg {x : ℝ} (hx : x < 0) : SignType.sign x = SignType.neg := by
  change (if 0 < x then SignType.pos else if x < 0 then SignType.neg else SignType.zero) =
    SignType.neg
  split_ifs
  · linarith
  · rfl

private lemma signType_sign_of_pos {x : ℝ} (hx : 0 < x) : SignType.sign x = SignType.pos := by
  change (if 0 < x then SignType.pos else if x < 0 then SignType.neg else SignType.zero) =
    SignType.pos
  split_ifs
  rfl

/-- Strict positivity `β̄ > 0` when `f_min > 0` and `p_j + q_j ≠ 1` for all `j`. -/
theorem betaBar_pos {n : ℕ} [NeZero n] (tp : TamperingParams n) {fMin : ℝ}
    (hfMin : 0 < fMin) : 0 < betaBar tp fMin := by
  rw [betaBar_def, Finset.lt_inf'_iff]
  intro j _
  have hne : 1 - (tp.p j + tp.q j) ≠ 0 := sub_ne_zero.mpr (Ne.symm (tp.hident j))
  exact mul_pos (abs_pos.mpr hne) hfMin

/-- Every signed node gain satisfies `β_i^2 = β̄^2`. -/
theorem betaNode_sq {n : ℕ} [NeZero n] (tp : TamperingParams n) (fMin : ℝ) (i : Fin n) :
    (betaNode tp fMin i) ^ 2 = (betaBar tp fMin) ^ 2 := by
  rw [betaNode_def]
  have hne : 1 - (tp.p i + tp.q i) ≠ 0 := sub_ne_zero.mpr (Ne.symm (tp.hident i))
  rcases lt_trichotomy (1 - (tp.p i + tp.q i)) 0 with hlt | heq | hgt
  · rw [signType_sign_of_neg hlt]; simp
  · exact absurd heq hne
  · rw [signType_sign_of_pos hgt]; simp

/-- Signed gain alignment `β_i (1 - (p_i + q_i)) = β̄ |1 - (p_i + q_i)|`. -/
theorem betaNode_mul_one_sub_add {n : ℕ} [NeZero n]
    (tp : TamperingParams n) (fMin : ℝ) (i : Fin n) :
    betaNode tp fMin i * (1 - (tp.p i + tp.q i)) =
      betaBar tp fMin * |1 - (tp.p i + tp.q i)| := by
  rw [betaNode_def]
  have hne : 1 - (tp.p i + tp.q i) ≠ 0 := sub_ne_zero.mpr (Ne.symm (tp.hident i))
  rcases lt_trichotomy (1 - (tp.p i + tp.q i)) 0 with hlt | heq | hgt
  · rw [signType_sign_of_neg hlt, abs_of_neg hlt]
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg, SignType.coe_one]
    ring
  · exact absurd heq hne
  · rw [signType_sign_of_pos hgt, abs_of_pos hgt]
    simp only [SignType.pos_eq_one, SignType.coe_one]
    ring

/-! ### Positive Definiteness, Scalar Gain Bounds, and Woodbury Inversion -/

private lemma posDef_dotProduct_nonneg {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ}
    (hP : P.PosDef) (v : Fin p → ℝ) :
    0 ≤ dotProduct v (P *ᵥ v) := by
  simpa only [RCLike.re_to_real, star_trivial] using hP.posSemidef.re_dotProduct_nonneg v

private lemma posDef_isSymm {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    P.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq

private lemma posDef_inv_inv {p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) :
    (P⁻¹)⁻¹ = P :=
  Matrix.nonsing_inv_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)

private lemma posSemidef_vecMulVec_self {p : ℕ} (v : Fin p → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

/-- Scalar adaptation gain `a_{k,i} = (1 + β^2 φᵀ P φ)⁻¹` is strictly positive for `P > 0`. -/
theorem aGain_pos {p : ℕ} (β : ℝ) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (φ : EuclideanSpace ℝ (Fin p)) :
    0 < aGain β P φ := by
  rw [aGain_def]
  have hq : 0 ≤ dotProduct φ.ofLp (P *ᵥ φ.ofLp) := posDef_dotProduct_nonneg hP φ.ofLp
  exact inv_pos.mpr (by nlinarith [sq_nonneg β])

/-- Scalar adaptation gain satisfies `a_{k,i} ≤ 1` for `P > 0`. -/
theorem aGain_le_one {p : ℕ} (β : ℝ) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (φ : EuclideanSpace ℝ (Fin p)) :
    aGain β P φ ≤ 1 := by
  rw [aGain_def]
  have hq : 0 ≤ dotProduct φ.ofLp (P *ᵥ φ.ofLp) := posDef_dotProduct_nonneg hP φ.ofLp
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg β])

/-- Sherman–Morrison–Woodbury inverse formula for the adapted covariance update:
`(barPMat β P φ)⁻¹ = P⁻¹ + β^2 • (φ φᵀ)`. -/
theorem barPMat_inv_eq {p : ℕ} (β : ℝ) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (φ : EuclideanSpace ℝ (Fin p)) :
    (barPMat β P φ)⁻¹ = P⁻¹ + (β ^ 2) • Matrix.vecMulVec φ.ofLp φ.ofLp := by
  have hM_pd : (P⁻¹ + (β ^ 2) • Matrix.vecMulVec φ.ofLp φ.ofLp).PosDef :=
    hP.inv.add_posSemidef ((posSemidef_vecMulVec_self φ.ofLp).smul (sq_nonneg β))
  have hP_inv_inv : (P⁻¹)⁻¹ = P := posDef_inv_inv hP
  have hq : 0 ≤ dotProduct φ.ofLp (P *ᵥ φ.ofLp) := posDef_dotProduct_nonneg hP φ.ofLp
  have hden : 1 + β ^ 2 * dotProduct φ.ofLp ((P⁻¹)⁻¹ *ᵥ φ.ofLp) ≠ 0 := by
    rw [hP_inv_inv]; nlinarith [sq_nonneg β]
  have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec hP.inv.isUnit (β ^ 2) hden
  have hvecMul : φ.ofLp ᵥ* P = P *ᵥ φ.ofLp := by
    rw [← Matrix.mulVec_transpose, (posDef_isSymm hP).eq]
  have hMinv : (P⁻¹ + (β ^ 2) • Matrix.vecMulVec φ.ofLp φ.ofLp)⁻¹ = barPMat β P φ := by
    rw [hsm, hP_inv_inv, hvecMul, barPMat_def, aGain_def, div_eq_mul_inv]
  rw [← hMinv]
  exact posDef_inv_inv hM_pd

/-- Adapted covariance update `barPMat β P φ` is positive definite whenever `P` is. -/
theorem barPMat_posDef {p : ℕ} (β : ℝ) {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (φ : EuclideanSpace ℝ (Fin p)) :
    (barPMat β P φ).PosDef := by
  have hM_pd : (P⁻¹ + (β ^ 2) • Matrix.vecMulVec φ.ofLp φ.ofLp).PosDef :=
    hP.inv.add_posSemidef ((posSemidef_vecMulVec_self φ.ofLp).smul (sq_nonneg β))
  have hinv_pd : (barPMat β P φ)⁻¹.PosDef := by
    rw [barPMat_inv_eq β hP φ]
    exact hM_pd
  have hdet_unit : IsUnit (barPMat β P φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_nonsing_inv_iff (A := barPMat β P φ)).mp hinv_pd.isUnit)
  rw [← Matrix.nonsing_inv_nonsing_inv (barPMat β P φ) hdet_unit]
  exact hinv_pd.inv

/-- Information-form covariance combination preserves positive definiteness for any doubly
stochastic matrix `A`. -/
theorem nextPMat_posDef {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) {barPs : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hbar : ∀ j : Fin n, (barPs j).PosDef) (i : Fin n) :
    (nextPMat A barPs i).PosDef := by
  rw [nextPMat_def]
  suffices hS : (∑ j : Fin n, A i j • (barPs j)⁻¹).PosDef from hS.inv
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext r c
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(posDef_isSymm (hbar j).inv).apply]
  · have hrow : ∑ j : Fin n, A i j = 1 := sum_row_of_mem_doublyStochastic hA i
    have hex : ∃ j₀ : Fin n, 0 < A i j₀ := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ j : Fin n, A i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (nonneg_of_mem_doublyStochastic hA)
      linarith
    rcases hex with ⟨j₀, hj₀⟩
    have hsum :
        dotProduct (star x) ((∑ j : Fin n, A i j • (barPs j)⁻¹) *ᵥ x) =
          ∑ j : Fin n, A i j * dotProduct x ((barPs j)⁻¹ *ᵥ x) := by
      simp only [star_trivial, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
        dotProduct_smul, smul_eq_mul]
    rw [hsum]
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hA)
      (posDef_dotProduct_nonneg (hbar j).inv x)) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    have hq₀ : 0 < dotProduct x ((barPs j₀)⁻¹ *ᵥ x) := by
      simpa only [RCLike.re_to_real, star_trivial] using (hbar j₀).inv.re_dotProduct_pos hx
    exact mul_pos hj₀ hq₀

/-- Every node covariance matrix `P_{k,i}` along `atcRun` is positive definite when `P_{0,i} > 0`.
-/
theorem matP_posDef {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    (matP comm tp paramSet plant F fMin st0 ω k i).PosDef := by
  induction k generalizing i with
  | zero => simpa only [matP_zero] using hP0 i
  | succ k ih =>
    rw [matP_succ]
    exact nextPMat_posDef comm.hA_ds
      (fun j ↦ barPMat_posDef (betaNode tp fMin j) (ih j) (plant.φ k j ω)) i

/-- Every intermediate covariance matrix `P̄_{k+1,i}` along `atcRun` is positive definite. -/
theorem barP_posDef {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    (barP comm tp paramSet plant F fMin st0 ω k i).PosDef :=
  barPMat_posDef (betaNode tp fMin i) (matP_posDef hP0 ω k i) (plant.φ k i ω)

private lemma blockDiagSquare_posDef {n p : ℕ} {M : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ i : Fin n, (M i).PosDef) :
    (blockDiagSquare M).PosDef := by
  rw [blockDiagSquare_def, Matrix.reindex_apply]
  exact (Matrix.PosDef.blockDiagonal hM).submatrix (Equiv.prodComm (Fin p) (Fin n)).symm.injective

/-- Block-diagonal covariance matrix `𝒫_k` is positive definite for all `k`. -/
theorem blockP_posDef {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    (blockP comm tp paramSet plant F fMin st0 ω k).PosDef :=
  blockDiagSquare_posDef fun i ↦ matP_posDef hP0 ω k i

/-- Block-diagonal intermediate covariance matrix `P̄_{k+1}` is positive definite for all `k`. -/
theorem blockBarP_posDef {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    (blockBarP comm tp paramSet plant F fMin st0 ω k).PosDef :=
  blockDiagSquare_posDef fun i ↦ barP_posDef hP0 ω k i

/-- Woodbury inverse formula along `atcRun`:
`(barP_{k+1,i})⁻¹ = P_{k,i}⁻¹ + β_i^2 • (φ_{k,i} φ_{k,i}ᵀ)`. -/
theorem barP_inv_eq {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    (barP comm tp paramSet plant F fMin st0 ω k i)⁻¹ =
      (matP comm tp paramSet plant F fMin st0 ω k i)⁻¹ +
        (betaNode tp fMin i) ^ 2 •
          Matrix.vecMulVec (plant.φ k i ω).ofLp (plant.φ k i ω).ofLp :=
  barPMat_inv_eq (betaNode tp fMin i) (matP_posDef hP0 ω k i) (plant.φ k i ω)

private lemma matP_succ_inv {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    (matP comm tp paramSet plant F fMin st0 ω (k + 1) i)⁻¹ =
      ∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ := by
  rw [matP_succ, nextPMat_def]
  have hS_inv :
      (∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹)⁻¹.PosDef := by
    rw [← nextPMat_def]
    exact nextPMat_posDef comm.hA_ds
      (fun j ↦ barP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
        (F := F) (fMin := fMin) hP0 ω k j) i
  have hS_det :
      IsUnit (∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_nonsing_inv_iff
        (A := ∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹)).mp
        hS_inv.isUnit)
  exact Matrix.nonsing_inv_nonsing_inv _ hS_det

/-! ### Gain Identities and Stacked Error Recursion -/

/-- Cross-term gain identity (`\eqref{eq:B-identity}`):
`P̄_{k+1,i}⁻¹ (a_{k,i} β_i P_{k,i} φ_{k,i}) = β_i φ_{k,i}`. -/
theorem barP_inv_mul_gain_vec {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    (barP comm tp paramSet plant F fMin st0 ω k i)⁻¹ *ᵥ
        ((aGainAt comm tp paramSet plant F fMin st0 ω k i * betaNode tp fMin i) •
          ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp)) =
      betaNode tp fMin i • (plant.φ k i ω).ofLp := by
  have hP := matP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
    (F := F) (fMin := fMin) hP0 ω k i
  set P := matP comm tp paramSet plant F fMin st0 ω k i
  set β := betaNode tp fMin i
  set u := (plant.φ k i ω).ofLp
  set a := aGainAt comm tp paramSet plant F fMin st0 ω k i
  have hinv_mul : P⁻¹ *ᵥ (P *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), Matrix.one_mulVec]
  have hvec_mul : Matrix.vecMulVec u u *ᵥ (P *ᵥ u) = dotProduct u (P *ᵥ u) • u := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  have hden : 1 + β ^ 2 * dotProduct u (P *ᵥ u) ≠ 0 := by
    have hq := posDef_dotProduct_nonneg hP u
    nlinarith [sq_nonneg β]
  have ha_mul : a * (1 + β ^ 2 * dotProduct u (P *ᵥ u)) = 1 := by
    rw [show a = (1 + β ^ 2 * dotProduct u (P *ᵥ u))⁻¹ from rfl, inv_mul_cancel₀ hden]
  rw [barP_inv_eq hP0 ω k i, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    hinv_mul, hvec_mul]
  have hlin : (a * β) • (u + betaNode tp fMin i ^ 2 • (dotProduct u (P *ᵥ u) • u)) =
      ((a * (1 + β ^ 2 * dotProduct u (P *ᵥ u))) * β) • u := by
    ext r
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, β]
    ring
  rw [hlin, ha_mul, one_mul]

/-- Quadratic gain identity (`\eqref{eq:key-identity-B}`):
`(a_{k,i} β_i)^2 (P_{k,i} φ_{k,i})ᵀ P̄_{k+1,i}⁻¹ (P_{k,i} φ_{k,i}) =`
`β_i^2 a_{k,i} φ_{k,i}ᵀ P_{k,i} φ_{k,i}`. -/
theorem quad_gain_barP_inv {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    (aGainAt comm tp paramSet plant F fMin st0 ω k i * betaNode tp fMin i) ^ 2 *
        dotProduct ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp)
          ((barP comm tp paramSet plant F fMin st0 ω k i)⁻¹ *ᵥ
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp)) =
      (betaNode tp fMin i) ^ 2 * aGainAt comm tp paramSet plant F fMin st0 ω k i *
        dotProduct (plant.φ k i ω).ofLp
          ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) := by
  set P := matP comm tp paramSet plant F fMin st0 ω k i
  set β := betaNode tp fMin i
  set u := (plant.φ k i ω).ofLp
  set a := aGainAt comm tp paramSet plant F fMin st0 ω k i
  have hid := barP_inv_mul_gain_vec (comm := comm) (tp := tp) (paramSet := paramSet)
    (plant := plant) (F := F) (fMin := fMin) hP0 ω k i
  change (barP comm tp paramSet plant F fMin st0 ω k i)⁻¹ *ᵥ ((a * β) • (P *ᵥ u)) = β • u at hid
  rw [Matrix.mulVec_smul] at hid
  calc
    (a * β) ^ 2 * dotProduct (P *ᵥ u) ((barP comm tp paramSet plant F fMin st0 ω k i)⁻¹ *ᵥ (P *ᵥ u))
        = (a * β) * dotProduct (P *ᵥ u) ((a * β) •
            ((barP comm tp paramSet plant F fMin st0 ω k i)⁻¹ *ᵥ (P *ᵥ u))) := by
          rw [dotProduct_smul, smul_eq_mul]; ring
    _ = (a * β) * dotProduct (P *ᵥ u) (β • u) := by rw [hid]
    _ = β ^ 2 * a * dotProduct u (P *ᵥ u) := by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

private lemma blockDiagSquare_inv {n p : ℕ} {M : Fin n → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ i : Fin n, IsUnit (M i)) :
    (blockDiagSquare M)⁻¹ = blockDiagSquare fun i ↦ (M i)⁻¹ := by
  have hmul : blockDiagSquare M * blockDiagSquare (fun i ↦ (M i)⁻¹) = 1 := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagSquare_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      have hrow : (∑ l : Fin n, ∑ m : Fin p,
          (if i = l then M i r m else 0) * (if l = i then (M l)⁻¹ m c else 0)) =
          (M i * (M i)⁻¹) r c := by
        rw [Finset.sum_eq_single i]
        · simp [Matrix.mul_apply]
        · intro l _ hli; simp [Ne.symm hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hrow, Matrix.mul_nonsing_inv (M i) ((Matrix.isUnit_iff_isUnit_det (M i)).mp (hM i)),
        Matrix.one_apply]
      simp
    · have hzero : (∑ l : Fin n, ∑ m : Fin p,
          (if i = l then M i r m else 0) * (if l = j then (M l)⁻¹ m c else 0)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hil : i = l
        · subst hil; simp [hij]
        · simp [hil]
      rw [hzero]; simp [hij]
  exact Matrix.inv_eq_right_inv hmul

private lemma blockDiagSquare_mulVec {n p : ℕ} (M : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (v : Fin n × Fin p → ℝ) (i : Fin n) (r : Fin p) :
    (blockDiagSquare M *ᵥ v) (i, r) = (M i *ᵥ fun c ↦ v (i, c)) r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagSquare_apply, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma blockCommA_mulVec {n : ℕ} (comm : CommunicationGraph n) (p : ℕ)
    (v : Fin n × Fin p → ℝ) (i : Fin n) (r : Fin p) :
    (blockCommA comm p *ᵥ v) (i, r) = ∑ j : Fin n, comm.A i j * v (j, r) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockCommA_apply, ite_mul,
    zero_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro c _ hcr; simp [Ne.symm hcr]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Stacked estimation error recursion (`\eqref{eq:block_err_rec}`):
`Θ̃_{k+1} = 𝒫_{k+1} 𝒜 P̄_{k+1}⁻¹ Ψ̃_{k+1}`. -/
theorem stackedThetaErr_succ {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    stackedThetaErr comm tp paramSet plant F fMin st0 ω (k + 1) =
      WithLp.toLp 2
        ((blockP comm tp paramSet plant F fMin st0 ω (k + 1) * blockCommA comm p *
          (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹) *ᵥ
            (stackedPsiErr comm tp paramSet plant F fMin st0 ω k).ofLp) := by
  ext ⟨i, r⟩
  have hPnext := matP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
    (F := F) (fMin := fMin) hP0 ω (k + 1) i
  have hbar_unit : ∀ j : Fin n, IsUnit (barP comm tp paramSet plant F fMin st0 ω k j) :=
    fun j ↦ (barP_posDef hP0 ω k j).isUnit
  have hblockBar_inv :
      (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹ =
        blockDiagSquare fun j ↦ (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ := by
    rw [blockBarP_def]; exact blockDiagSquare_inv hbar_unit
  have hθ_fix :
      (matP comm tp paramSet plant F fMin st0 ω (k + 1) i *ᵥ
          ∑ j : Fin n, comm.A i j •
            ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ plant.θ.ofLp)) =
        plant.θ.ofLp := by
    have hsum :
        (∑ j : Fin n, comm.A i j •
            ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ plant.θ.ofLp)) =
          (matP comm tp paramSet plant F fMin st0 ω (k + 1) i)⁻¹ *ᵥ plant.θ.ofLp := by
      rw [matP_succ_inv hP0 ω k i, Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun j _ ↦ (Matrix.smul_mulVec _ _ _).symm
    rw [hsum, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPnext.isUnit),
      Matrix.one_mulVec]
  have hlhs :
      (stackedThetaErr comm tp paramSet plant F fMin st0 ω (k + 1)).ofLp (i, r) =
        (matP comm tp paramSet plant F fMin st0 ω (k + 1) i *ᵥ
          ∑ j : Fin n, comm.A i j •
            ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ
              (psiErr comm tp paramSet plant F fMin st0 ω k j).ofLp)) r := by
    rw [stackedThetaErr_apply, thetaErr_def, PiLp.sub_apply, thetaEst_succ, nextThetaVec_def]
    have hdiff :
        (matP comm tp paramSet plant F fMin st0 ω (k + 1) i *ᵥ
            ∑ j : Fin n, comm.A i j • ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ
              (psiEst comm tp paramSet plant F fMin st0 ω k j).ofLp)) -
          (matP comm tp paramSet plant F fMin st0 ω (k + 1) i *ᵥ
            ∑ j : Fin n, comm.A i j •
              ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ plant.θ.ofLp)) =
          matP comm tp paramSet plant F fMin st0 ω (k + 1) i *ᵥ
            ∑ j : Fin n, comm.A i j •
              ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ
                (psiErr comm tp paramSet plant F fMin st0 ω k j).ofLp) := by
      rw [← Matrix.mulVec_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_sub, ← Matrix.mulVec_sub, psiErr_def]; rfl
    have hval := congrFun hdiff r
    dsimp only [Pi.sub_apply] at hval
    rw [hθ_fix] at hval
    exact hval
  have hrhs :
      ((blockP comm tp paramSet plant F fMin st0 ω (k + 1) * blockCommA comm p *
          (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹) *ᵥ
            (stackedPsiErr comm tp paramSet plant F fMin st0 ω k).ofLp) (i, r) =
        (matP comm tp paramSet plant F fMin st0 ω (k + 1) i *ᵥ
          ∑ j : Fin n, comm.A i j •
            ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ
              (psiErr comm tp paramSet plant F fMin st0 ω k j).ofLp)) r := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, blockP_def, blockDiagSquare_mulVec]
    congr 1
    ext c
    rw [← Matrix.mulVec_mulVec, blockCommA_mulVec, hblockBar_inv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagSquare_mulVec]; rfl
  rw [hlhs, ← hrhs]

/-! ### Uniform Boundedness (Lemma 3.1): Unconditional `ψ`, `p = 1` Repair, `p = 2` Witness -/

/-- Feasibility of the projected local adaptation estimate: `ψ_{k+1,i} ∈ Ω` for all `k, i, ω`. -/
theorem psiEst_mem {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    psiEst comm tp paramSet plant F fMin st0 ω k i ∈ paramSet.Ω := by
  rw [psiEst_def, psiVec_def]
  exact projQ_mem paramSet (barP_posDef hP0 ω k i).inv _

/-- Unconditional uniform norm bound `‖ψ_{k+1,i}‖ ≤ L` (first half of Lemma 3.1) for all
dimensions `p`. -/
theorem norm_psiEst_le {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    ‖psiEst comm tp paramSet plant F fMin st0 ω k i‖ ≤ paramSet.L :=
  paramSet.hL_bound _ (psiEst_mem hP0 ω k i)

/-- Sharp one-dimensional (`p = 1`) feasibility of the combined estimate `θ_{k,i} ∈ Ω`. -/
theorem thetaEst_mem_of_dim_one {Ω : Type*} {n p : ℕ} [NeZero n] (hp : p = 1)
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hθ0 : ∀ i : Fin n, st0.theta i ∈ paramSet.Ω)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    thetaEst comm tp paramSet plant F fMin st0 ω k i ∈ paramSet.Ω := by
  subst hp
  cases k with
  | zero => rw [thetaEst_zero]; exact hθ0 i
  | succ k =>
    rw [thetaEst_succ, nextThetaVec_def]
    set Pnext := matP comm tp paramSet plant F fMin st0 ω (k + 1) i
    set d : Fin n → ℝ := fun j ↦ (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ 0 0
    have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦ by
      have hpd := (barP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
        (F := F) (fMin := fMin) hP0 ω k j).inv
      have hq := hpd.re_dotProduct_pos (x := ![1]) (by intro h; simpa using congrFun h 0)
      simpa [d, dotProduct, Matrix.mulVec, RCLike.re_to_real] using hq
    have hPnext_inv : Pnext⁻¹ 0 0 = ∑ j : Fin n, comm.A i j * d j := by
      have hinv := matP_succ_inv (comm := comm) (tp := tp) (paramSet := paramSet)
        (plant := plant) (F := F) (fMin := fMin) hP0 ω k i
      change (matP comm tp paramSet plant F fMin st0 ω (k + 1) i)⁻¹ 0 0 = _
      rw [hinv]
      simp [d, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hS_pos : 0 < ∑ j : Fin n, comm.A i j * d j := by
      rw [← hPnext_inv]
      have hpd := (matP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
        (F := F) (fMin := fMin) hP0 ω (k + 1) i).inv
      have hq := hpd.re_dotProduct_pos (x := ![1]) (by intro h; simpa using congrFun h 0)
      simpa [Pnext, dotProduct, Matrix.mulVec, RCLike.re_to_real] using hq
    have hPnext_entry : Pnext 0 0 = (∑ j : Fin n, comm.A i j * d j)⁻¹ := by
      have hpd := matP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
        (F := F) (fMin := fMin) hP0 ω (k + 1) i
      have hmul : Pnext 0 0 * Pnext⁻¹ 0 0 = 1 := by
        have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv Pnext
          ((Matrix.isUnit_iff_isUnit_det Pnext).mp hpd.isUnit)) 0) 0
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      rw [hPnext_inv] at hmul
      exact eq_inv_of_mul_eq_one_left hmul
    set w : Fin n → ℝ := fun j ↦ (comm.A i j * d j) / (∑ l : Fin n, comm.A i l * d l)
    have hw_nonneg : ∀ j ∈ Finset.univ, 0 ≤ w j := fun j _ ↦
      div_nonneg (mul_nonneg (nonneg_of_mem_doublyStochastic comm.hA_ds) (hd_pos j).le) hS_pos.le
    have hw_sum : ∑ j ∈ Finset.univ, w j = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self hS_pos.ne'
    have hcomb :
        WithLp.toLp 2
            (Pnext *ᵥ
              (∑ j : Fin n, comm.A i j •
                ((barP comm tp paramSet plant F fMin st0 ω k j)⁻¹ *ᵥ
                  (psiEst comm tp paramSet plant F fMin st0 ω k j).ofLp))) =
          ∑ j ∈ Finset.univ, w j • psiEst comm tp paramSet plant F fMin st0 ω k j := by
      ext r
      fin_cases r
      have h0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = 0 := rfl
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, h0, hPnext_entry, w, d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb]
    exact paramSet.hΩ_conv.sum_mem hw_nonneg hw_sum fun j _ ↦ psiEst_mem hP0 ω k j

/-- Sharp one-dimensional (`p = 1`) uniform norm bound `‖θ_{k,i}‖ ≤ L` (repaired Lemma 3.1). -/
theorem norm_thetaEst_le_of_dim_one {Ω : Type*} {n p : ℕ} [NeZero n] (hp : p = 1)
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hθ0 : ∀ i : Fin n, st0.theta i ∈ paramSet.Ω)
    (ω : Ω) (k : ℕ) (i : Fin n) :
    ‖thetaEst comm tp paramSet plant F fMin st0 ω k i‖ ≤ paramSet.L :=
  paramSet.hL_bound _ (thetaEst_mem_of_dim_one hp hP0 hθ0 ω k i)

/-- Explicit `n = 2, p = 2` counterexample showing that the matrix-weighted combination
`θ_{k+1,i} = P_{k+1,i} ∑_j a_{ij} P̄_{k+1,j}⁻¹ ψ_{k+1,j}` can violate both `θ_{k+1,i} ∈ Ω` and
`‖θ_{k+1,i}‖ ≤ L` when `p ≥ 2` (here `‖θ_{1,0}‖ = 10√2 / 11 > 1 = L`). -/
theorem exists_counterexample_lemma3_1_finTwo :
    ∃ (comm : CommunicationGraph 2) (paramSet : ParameterSet 2)
      (barPs : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (psis : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      paramSet.Ω = Metric.closedBall 0 1 ∧
      paramSet.L = 1 ∧
      comm.A = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]] ∧
      barPs 0 = Matrix.diagonal ![(1 / 10 : ℝ), 1] ∧
      barPs 1 = Matrix.diagonal ![1, (1 / 10 : ℝ)] ∧
      psis 0 = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      psis 1 = WithLp.toLp 2 ![(0 : ℝ), 1] ∧
      (∀ j : Fin 2, (barPs j).PosDef) ∧
      (∀ j : Fin 2, psis j ∈ paramSet.Ω) ∧
      (∀ j : Fin 2, ‖psis j‖ ≤ paramSet.L) ∧
      nextThetaVec comm.A (nextPMat comm.A barPs 0) barPs psis 0 ∉ paramSet.Ω ∧
      ‖nextThetaVec comm.A (nextPMat comm.A barPs 0) barPs psis 0‖ = 10 * Real.sqrt 2 / 11 ∧
      paramSet.L < ‖nextThetaVec comm.A (nextPMat comm.A barPs 0) barPs psis 0‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![1 / 2, 1 / 2]]
  have hA_symm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA_ds : A ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [A]
    · fin_cases i <;> norm_num [A, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [A, Fin.sum_univ_two]
  let comm : CommunicationGraph 2 :=
    { G := ⊤, A := A, hA_symm := hA_symm, hA_ds := hA_ds,
      hA_adj := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
      hG_conn := SimpleGraph.connected_top }
  let paramSet : ParameterSet 2 :=
    { Ω := Metric.closedBall 0 1, hΩ_ne := ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
      hΩ_compact := isCompact_closedBall 0 1, hΩ_conv := convex_closedBall 0 1,
      L := 1, hL_nonneg := zero_le_one,
      hL_bound := fun η hη ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hη }
  let barPs : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![(1 / 10 : ℝ), 1], Matrix.diagonal ![1, (1 / 10 : ℝ)]]
  let psis : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 1]]
  have hbar_pd : ∀ j : Fin 2, (barPs j).PosDef := fun j ↦ by
    fin_cases j <;> exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hbar0_inv : (barPs 0)⁻¹ = Matrix.diagonal ![(10 : ℝ), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [barPs]
  have hbar1_inv : (barPs 1)⁻¹ = Matrix.diagonal ![(1 : ℝ), 10] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [barPs]
  have hPnext0 : nextPMat comm.A barPs 0 = Matrix.diagonal ![(2 / 11 : ℝ), 2 / 11] := by
    rw [nextPMat_def, Fin.sum_univ_two]
    change ((1 / 2 : ℝ) • (barPs 0)⁻¹ + (1 / 2 : ℝ) • (barPs 1)⁻¹)⁻¹ = _
    rw [hbar0_inv, hbar1_inv]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have htheta0 :
      nextThetaVec comm.A (nextPMat comm.A barPs 0) barPs psis 0 =
        WithLp.toLp 2 ![(10 / 11 : ℝ), 10 / 11] := by
    rw [nextThetaVec_def, hPnext0, Fin.sum_univ_two]
    ext r
    fin_cases r <;>
      norm_num [comm, A, hbar0_inv, hbar1_inv, psis, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm_sq : ‖WithLp.toLp 2 ![(10 / 11 : ℝ), 10 / 11]‖ ^ 2 = (10 * Real.sqrt 2 / 11) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnorm_eq : ‖nextThetaVec comm.A (nextPMat comm.A barPs 0) barPs psis 0‖ =
      10 * Real.sqrt 2 / 11 := by
    rw [htheta0]
    have hpos : 0 ≤ 10 * Real.sqrt 2 / 11 := by positivity
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(10 / 11 : ℝ), 10 / 11]), hnorm_sq]
  have hnorm_gt : paramSet.L < ‖nextThetaVec comm.A (nextPMat comm.A barPs 0) barPs psis 0‖ := by
    rw [hnorm_eq]
    change (1 : ℝ) < 10 * Real.sqrt 2 / 11
    have hsq : (1 : ℝ) ^ 2 < (10 * Real.sqrt 2 / 11) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [show 0 ≤ 10 * Real.sqrt 2 / 11 by positivity]
  refine ⟨comm, paramSet, barPs, psis, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbar_pd, ?_, ?_, ?_,
    hnorm_eq, hnorm_gt⟩
  · intro j
    fin_cases j <;>
    · simp only [paramSet, Metric.mem_closedBall, dist_zero_right, psis]
      rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
  · intro j
    fin_cases j <;>
    · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [paramSet, psis]
  · intro hmem
    have hle : ‖nextThetaVec comm.A (nextPMat comm.A barPs 0) barPs psis 0‖ ≤ paramSet.L := by
      simpa [paramSet, Metric.mem_closedBall, dist_zero_right] using hmem
    linarith

/-! ### Loewner and Log-Determinant Inequalities (Lemma 3.2, `eq:logdet-bound-B`, `bound2`) -/

private def rowBlockA {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    Matrix (Fin p) (Fin n × Fin p) ℝ :=
  Matrix.of fun c ir ↦ if c = ir.2 then A l ir.1 else 0

private def singleBlockA {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l j : Fin n) :
    Matrix (Fin p) (Fin n × Fin p) ℝ :=
  Matrix.of fun c ir ↦ if ir.1 = j ∧ c = ir.2 then A l j else 0

private lemma rowBlockA_eq_sum_singleBlockA {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (l : Fin n) :
    rowBlockA A l =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < A l j), singleBlockA (p := p) A l j := by
  ext c ⟨i, r⟩
  simp only [rowBlockA, singleBlockA, Matrix.of_apply, Matrix.sum_apply, Finset.sum_filter]
  by_cases hcr : c = r
  · subst hcr
    simp only [↓reduceIte, and_true]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      split_ifs with hpos
      · rfl
      · exact le_antisymm (not_lt.mp hpos) (nonneg_of_mem_doublyStochastic hA)
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp [hcr]

private lemma inv_real_smul_mat {p : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · let _ : Invertible c := invertibleOfNonzero hc
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
    · have hcdet : ¬ IsUnit (c • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

private lemma quadOverLin_rowBlockA_apply {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin p) ℝ) (l i i' : Fin n) (r r' : Fin p) :
    Matrix.quadOverLin (rowBlockA (p := p) A l) D (i, r) (i', r') =
      A l i * D⁻¹ r r' * A l i' := by
  rw [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowBlockA, Matrix.of_apply]
  rw [Finset.sum_eq_single r']
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [hcr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · intro c' _ hc'r'; simp [hc'r']
  · intro hr'; exact absurd (Finset.mem_univ r') hr'

private lemma quadOverLin_singleBlockA_apply {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {barPs : Fin n → Matrix (Fin p) (Fin p) ℝ} (hbar : ∀ j : Fin n, (barPs j).PosDef)
    (l j i i' : Fin n) (r r' : Fin p) (hj : 0 < A l j) :
    Matrix.quadOverLin (singleBlockA (p := p) A l j) (A l j • (barPs j)⁻¹) (i, r) (i', r') =
      if i = j ∧ i' = j then A l j * barPs j r r' else 0 := by
  have hinv : (A l j • (barPs j)⁻¹)⁻¹ = (A l j)⁻¹ • barPs j := by
    rw [inv_real_smul_mat, posDef_inv_inv (hbar j)]
  rw [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial, hinv]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, singleBlockA,
    Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j ∧ i' = j
  · rcases hij with ⟨rfl, rfl⟩
    simp only [↓reduceIte, true_and]
    rw [Finset.sum_eq_single r']
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        field_simp [hj.ne']
      · intro c _ hcr; simp [hcr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro c' _ hc'r'; simp [hc'r']
    · intro hr'; exact absurd (Finset.mem_univ r') hr'
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    by_cases hi' : i' = j ∧ c' = r'
    · simp only [hi']
      have hne : i ≠ j := fun h ↦ hij ⟨h, hi'.1⟩
      simp [hne]
    · simp only [hi', ↓reduceIte, mul_zero]

private lemma one_le_prod_one_add {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i : Fin n, 0 ≤ f i) (i₀ : Fin n) :
    1 + f i₀ ≤ ∏ i : Fin n, (1 + f i) := by
  have hge1 : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, (1 + f i) := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ihs ↦ ?_
    rw [Finset.prod_insert ha]
    nlinarith [hf a]
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ 1 + f i) (Finset.mem_univ i₀)]
  nlinarith [hf i₀, hge1 (Finset.univ.erase i₀)]

private lemma prod_univ_le_pow {n : ℕ} {f : Fin n → ℝ} {c : ℝ}
    (hf0 : ∀ i : Fin n, 0 ≤ f i) (hfc : ∀ i : Fin n, f i ≤ c) :
    ∏ i : Fin n, f i ≤ c ^ n := by
  have hgen : ∀ s : Finset (Fin n), ∏ i ∈ s, f i ≤ c ^ s.card := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ihs ↦ ?_
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfc a) ihs (Finset.prod_nonneg fun i _ ↦ hf0 i)
      (le_trans (hf0 a) (hfc a))
  simpa using hgen Finset.univ

/-- Covariance Loewner inequality (`\ref{lem:P-rel}`, first part):
`𝒜 𝒫_{k+1} 𝒜 ⪯ P̄_{k+1}`. -/
theorem blockCommA_mul_blockP_mul_blockCommA_le {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    blockCommA comm p * blockP comm tp paramSet plant F fMin st0 ω (k + 1) *
        blockCommA comm p ≤
      blockBarP comm tp paramSet plant F fMin st0 ω k := by
  set barPs := barP comm tp paramSet plant F fMin st0 ω k
  have hbar : ∀ j : Fin n, (barPs j).PosDef := fun j ↦ barP_posDef hP0 ω k j
  have hterm : ∀ l : Fin n,
      Matrix.quadOverLin (rowBlockA (p := p) comm.A l)
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < comm.A l j),
            comm.A l j • (barPs j)⁻¹) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < comm.A l j),
          Matrix.quadOverLin (singleBlockA (p := p) comm.A l j) (comm.A l j • (barPs j)⁻¹) := by
    intro l
    have hs_ne : (Finset.univ.filter (fun j : Fin n ↦ 0 < comm.A l j)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∑ j : Fin n, comm.A l j = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (0 < comm.A l j) := fun hpos ↦ by
          have hmem : j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < comm.A l j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty j hmem
        exact le_antisymm (not_lt.mp hnot) (nonneg_of_mem_doublyStochastic comm.hA_ds)
      linarith [sum_row_of_mem_doublyStochastic comm.hA_ds l]
    rw [rowBlockA_eq_sum_singleBlockA comm.hA_ds l]
    exact Matrix.quadOverLin_sum_le hs_ne (singleBlockA (p := p) comm.A l) fun j hj ↦
      (hbar j).inv.smul (Finset.mem_filter.mp hj).2
  have hlhs_eq :
      blockCommA comm p * blockP comm tp paramSet plant F fMin st0 ω (k + 1) *
          blockCommA comm p =
        ∑ l : Fin n,
          Matrix.quadOverLin (rowBlockA (p := p) comm.A l)
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < comm.A l j),
              comm.A l j • (barPs j)⁻¹) := by
    ext ⟨i, r⟩ ⟨i', r'⟩
    simp only [Matrix.sum_apply, quadOverLin_rowBlockA_apply]
    have hdenom : ∀ l : Fin n,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < comm.A l j),
            comm.A l j • (barPs j)⁻¹)⁻¹ =
          matP comm tp paramSet plant F fMin st0 ω (k + 1) l := by
      intro l
      rw [matP_succ, nextPMat_def]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hpos
      · rfl
      · have hz : comm.A l j = 0 :=
          le_antisymm (not_lt.mp hpos) (nonneg_of_mem_doublyStochastic comm.hA_ds)
        simp [hz]
    simp only [hdenom, Matrix.mul_apply, Fintype.sum_prod_type, blockCommA_apply, blockP_apply]
    have hrow_eval : ∀ (l : Fin n) (c' : Fin p),
        (∑ j : Fin n, ∑ c : Fin p,
          (if r = c then comm.A i j else 0) *
            (if j = l then matP comm tp paramSet plant F fMin st0 ω (k + 1) j c c' else 0)) =
          comm.A i l * matP comm tp paramSet plant F fMin st0 ω (k + 1) l r c' := by
      intro l c'
      rw [Finset.sum_eq_single l]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp
        · intro c _ hcr; simp [Ne.symm hcr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro j _ hjl
        exact Finset.sum_eq_zero fun c _ ↦ by simp [hjl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    simp_rw [hrow_eval]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_eq_single r']
    · simp only [↓reduceIte, comm.hA_symm.apply, mul_assoc]
    · intro c' _ hc'r'; simp [hc'r']
    · intro hr'; exact absurd (Finset.mem_univ r') hr'
  have hrhs_eq :
      (∑ l : Fin n,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < comm.A l j),
            Matrix.quadOverLin (singleBlockA (p := p) comm.A l j) (comm.A l j • (barPs j)⁻¹)) =
        blockBarP comm tp paramSet plant F fMin st0 ω k := by
    ext ⟨i, r⟩ ⟨i', r'⟩
    simp only [Matrix.sum_apply, blockBarP_apply, Finset.sum_filter, Matrix.ite_apply,
      Matrix.zero_apply]
    have hinner : ∀ l j : Fin n,
        (if 0 < comm.A l j then
            Matrix.quadOverLin (singleBlockA (p := p) comm.A l j) (comm.A l j • (barPs j)⁻¹)
              (i, r) (i', r')
          else 0) =
          if i = j ∧ i' = j then comm.A l j * barPs j r r' else 0 := by
      intro l j
      by_cases hpos : 0 < comm.A l j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
        exact quadOverLin_singleBlockA_apply hbar l j i i' r r' hpos
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]
        have hz : comm.A l j = 0 :=
          le_antisymm (not_lt.mp hpos) (nonneg_of_mem_doublyStochastic comm.hA_ds)
        simp [hz]
    have hsum_eq :
        (∑ l : Fin n, ∑ j : Fin n,
          if 0 < comm.A l j then
            Matrix.quadOverLin (singleBlockA (p := p) comm.A l j) (comm.A l j • (barPs j)⁻¹)
              (i, r) (i', r')
          else 0) =
        ∑ l : Fin n, ∑ j : Fin n,
          if i = j ∧ i' = j then comm.A l j * barPs j r r' else 0 :=
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ hinner l j
    rw [hsum_eq]
    by_cases hii' : i = i'
    · subst hii'
      simp only [↓reduceIte, and_self]
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp only [↓reduceIte, ← Finset.sum_mul, sum_col_of_mem_doublyStochastic comm.hA_ds i,
          one_mul]
        rfl
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hii', ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · have hi'j : i' ≠ j := fun h ↦ hii' (hij.trans h.symm)
        simp [hi'j]
      · simp [hij]
  rw [hlhs_eq, ← hrhs_eq]
  exact Finset.sum_le_sum fun l _ ↦ hterm l

private lemma det_blockDiagSquare {n p : ℕ} (M : Fin n → Matrix (Fin p) (Fin p) ℝ) :
    (blockDiagSquare M).det = ∏ i : Fin n, (M i).det := by
  rw [blockDiagSquare_def, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

/-- Determinant monotonicity (`\ref{lem:P-rel}`, second part):
`|P̄_{k+1}⁻¹| ≤ |𝒫_{k+1}⁻¹|`. -/
theorem det_blockBarP_inv_le_det_blockP_inv {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det ≤
      (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det := by
  have hbar_pd : ∀ j : Fin n, (barP comm tp paramSet plant F fMin st0 ω k j).PosDef :=
    fun j ↦ barP_posDef hP0 ω k j
  have hPnext_pd : ∀ i : Fin n, (matP comm tp paramSet plant F fMin st0 ω (k + 1) i).PosDef :=
    fun i ↦ matP_posDef hP0 ω (k + 1) i
  have hlog_step : ∀ i : Fin n,
      ∑ j : Fin n, comm.A i j * Real.log (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹.det ≤
        Real.log (matP comm tp paramSet plant F fMin st0 ω (k + 1) i)⁻¹.det := by
    intro i
    have hconc := Matrix.concaveOn_log_det_posDef.le_map_sum
      (t := Finset.univ) (w := fun j ↦ comm.A i j)
      (p := fun j ↦ (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹)
      (fun j _ ↦ nonneg_of_mem_doublyStochastic comm.hA_ds)
      (sum_row_of_mem_doublyStochastic comm.hA_ds i)
      (fun j _ ↦ (hbar_pd j).inv)
    have hsum_eq := matP_succ_inv (comm := comm) (tp := tp) (paramSet := paramSet)
      (plant := plant) (F := F) (fMin := fMin) hP0 ω k i
    simpa only [smul_eq_mul, ← hsum_eq] using hconc
  have hlog_sum :
      Real.log (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det ≤
        Real.log (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det := by
    have hdet_bar :
        (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det =
          ∏ j : Fin n, (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹.det := by
      rw [blockBarP_def, blockDiagSquare_inv (fun j ↦ (hbar_pd j).isUnit), det_blockDiagSquare]
    have hdet_next :
        (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det =
          ∏ i : Fin n, (matP comm tp paramSet plant F fMin st0 ω (k + 1) i)⁻¹.det := by
      rw [blockP_def, blockDiagSquare_inv (fun i ↦ (hPnext_pd i).isUnit), det_blockDiagSquare]
    rw [hdet_bar, hdet_next,
      Real.log_prod (fun j _ ↦ (hbar_pd j).inv.det_pos.ne'),
      Real.log_prod (fun i _ ↦ (hPnext_pd i).inv.det_pos.ne')]
    have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hlog_step i
    rw [Finset.sum_comm] at hsum_all
    have hcol :
        (∑ j : Fin n, ∑ i : Fin n,
            comm.A i j * Real.log (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹.det) =
          ∑ j : Fin n, Real.log (barP comm tp paramSet plant F fMin st0 ω k j)⁻¹.det := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic comm.hA_ds j, one_mul]
    linarith
  exact (Real.log_le_log_iff (blockBarP_posDef hP0 ω k).inv.det_pos
    (blockP_posDef hP0 ω (k + 1)).inv.det_pos).mp hlog_sum

/-- Log-determinant cumulative gain bound (`\eqref{eq:logdet-bound-B}`):
`∑_{k=0}^t max_{i ∈ [n]} (φ_{k,i}ᵀ P_{k,i} φ_{k,i}) / (1 + β_i^2 φ_{k,i}ᵀ P_{k,i} φ_{k,i}) ≤
 β̄⁻² (log |𝒫_{t+1}⁻¹| - log |𝒫_0⁻¹|)`. -/
theorem sum_max_gain_quad_le_log_det {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ} (hfMin : 0 < fMin)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1),
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) /
            (1 + (betaNode tp fMin i) ^ 2 *
              dotProduct (plant.φ k i ω).ofLp
                ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp))) ≤
      (betaBar tp fMin)⁻¹ ^ 2 *
        (Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det -
          Real.log (blockP comm tp paramSet plant F fMin st0 ω 0)⁻¹.det) := by
  have hβ_pos : 0 < betaBar tp fMin := betaBar_pos tp hfMin
  have hstep : ∀ k : ℕ,
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) /
          (1 + (betaNode tp fMin i) ^ 2 *
            dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp))) ≤
      (betaBar tp fMin)⁻¹ ^ 2 *
        (Real.log (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det -
          Real.log (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det) := by
    intro k
    set q : Fin n → ℝ := fun i ↦
      dotProduct (plant.φ k i ω).ofLp
        ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp)
    have hq_nonneg : ∀ i : Fin n, 0 ≤ q i := fun i ↦
      posDef_dotProduct_nonneg (matP_posDef hP0 ω k i) (plant.φ k i ω).ofLp
    have hdet_bar :
        (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det =
          (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det *
            ∏ i : Fin n, (1 + (betaBar tp fMin) ^ 2 * q i) := by
      have hbar_unit : ∀ i : Fin n, IsUnit (barP comm tp paramSet plant F fMin st0 ω k i) :=
        fun i ↦ (barP_posDef hP0 ω k i).isUnit
      have hP_unit : ∀ i : Fin n, IsUnit (matP comm tp paramSet plant F fMin st0 ω k i) :=
        fun i ↦ (matP_posDef hP0 ω k i).isUnit
      rw [blockBarP_def, blockDiagSquare_inv hbar_unit, det_blockDiagSquare,
        blockP_def, blockDiagSquare_inv hP_unit, det_blockDiagSquare, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hP_pd := matP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
        (F := F) (fMin := fMin) hP0 ω k i
      have hsmul :
          (betaNode tp fMin i) ^ 2 •
              Matrix.vecMulVec (plant.φ k i ω).ofLp (plant.φ k i ω).ofLp =
            Matrix.vecMulVec ((betaNode tp fMin i) ^ 2 • (plant.φ k i ω).ofLp)
              (plant.φ k i ω).ofLp := by
        ext r c; simp [Matrix.vecMulVec_apply, mul_assoc]
      rw [barP_inv_eq hP0 ω k i, hsmul, Matrix.det_add_vecMulVec hP_pd.inv.isUnit,
        posDef_inv_inv hP_pd, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, betaNode_sq]
    have hsup_le :
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ q i / (1 + (betaNode tp fMin i) ^ 2 * q i)) ≤
          (betaBar tp fMin)⁻¹ ^ 2 *
            (1 - (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det /
              (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det) := by
      rw [Finset.sup'_le_iff]
      intro i₀ _
      rw [betaNode_sq]
      have hden_pos : 0 < 1 + (betaBar tp fMin) ^ 2 * q i₀ := by nlinarith [hq_nonneg i₀]
      have hprod_ge :
          1 + (betaBar tp fMin) ^ 2 * q i₀ ≤ ∏ i : Fin n, (1 + (betaBar tp fMin) ^ 2 * q i) :=
        one_le_prod_one_add (fun i ↦ mul_nonneg (sq_nonneg _) (hq_nonneg i)) i₀
      have hdetP_pos : 0 < (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det :=
        (blockP_posDef hP0 ω k).inv.det_pos
      have hratio :
          (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det /
              (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det =
            (∏ i : Fin n, (1 + (betaBar tp fMin) ^ 2 * q i))⁻¹ := by
        rw [hdet_bar, div_mul_cancel_left₀ hdetP_pos.ne']
      have hinv_le :
          (∏ i : Fin n, (1 + (betaBar tp fMin) ^ 2 * q i))⁻¹ ≤
            (1 + (betaBar tp fMin) ^ 2 * q i₀)⁻¹ :=
        inv_anti₀ hden_pos hprod_ge
      have hfrac_eq :
          q i₀ / (1 + (betaBar tp fMin) ^ 2 * q i₀) =
            (betaBar tp fMin)⁻¹ ^ 2 * (1 - (1 + (betaBar tp fMin) ^ 2 * q i₀)⁻¹) := by
        have hβne : betaBar tp fMin ≠ 0 := hβ_pos.ne'
        have hdne : 1 + (betaBar tp fMin) ^ 2 * q i₀ ≠ 0 := hden_pos.ne'
        have hdne' : 1 + q i₀ * (betaBar tp fMin) ^ 2 ≠ 0 := by linarith
        field_simp [hβne, hdne, hdne']
        ring
      rw [hfrac_eq, hratio]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hinv_le 1) (sq_nonneg _)
    have hdetP_k_pos : 0 < (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det :=
      (blockP_posDef hP0 ω k).inv.det_pos
    have hdetBar_pos : 0 < (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det :=
      (blockBarP_posDef hP0 ω k).inv.det_pos
    have hdetP_next_pos : 0 < (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det :=
      (blockP_posDef hP0 ω (k + 1)).inv.det_pos
    have hlem32 := det_blockBarP_inv_le_det_blockP_inv (comm := comm) (tp := tp)
      (paramSet := paramSet) (plant := plant) (F := F) (fMin := fMin) hP0 ω k
    have hdiv_le :
        (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det⁻¹ *
            (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det ≤
          (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det⁻¹ *
            (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hdetBar_pos hlem32) hdetP_k_pos.le
    have hlog_ineq :
        1 - (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det /
            (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det ≤
          Real.log (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det -
            Real.log (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hdetP_k_pos hdetP_next_pos)
      rw [Real.log_div hdetP_k_pos.ne' hdetP_next_pos.ne'] at h1
      linarith
    have hcomb_step :
        1 - (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det /
            (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det ≤
          Real.log (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det -
            Real.log (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det := by
      have h1 :
          (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det /
              (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det ≤
            (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det /
              (blockBarP comm tp paramSet plant F fMin st0 ω k)⁻¹.det := by
        simpa only [div_eq_inv_mul] using hdiv_le
      linarith
    exact hsup_le.trans (mul_le_mul_of_nonneg_left hcomb_step (sq_nonneg _))
  calc
    ∑ k ∈ Finset.range (t + 1),
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) /
            (1 + (betaNode tp fMin i) ^ 2 *
              dotProduct (plant.φ k i ω).ofLp
                ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp)))
        ≤ ∑ k ∈ Finset.range (t + 1),
            (betaBar tp fMin)⁻¹ ^ 2 *
              (Real.log (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det -
                Real.log (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (betaBar tp fMin)⁻¹ ^ 2 *
          ∑ k ∈ Finset.range (t + 1),
            (Real.log (blockP comm tp paramSet plant F fMin st0 ω (k + 1))⁻¹.det -
              Real.log (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det) := by
          rw [← Finset.mul_sum]
    _ = (betaBar tp fMin)⁻¹ ^ 2 *
          (Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det -
            Real.log (blockP comm tp paramSet plant F fMin st0 ω 0)⁻¹.det) := by
          rw [Finset.sum_range_sub
            (fun k ↦ Real.log (blockP comm tp paramSet plant F fMin st0 ω k)⁻¹.det) (t + 1)]

section SpectralBounds

open scoped InnerProductSpace Matrix.Norms.L2Operator

private lemma isHermitian_eigenvalues₀_zero_congr {p : ℕ} [NeZero p]
    {A B : Matrix (Fin p) (Fin p) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  subst h; rfl

private lemma realMaxEig_eq_maxEigenvalue {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) :
    realMaxEig M = (Matrix.isHermitian_iff_isSymm.mpr hM).maxEigenvalue := by
  rw [realMaxEig_def, Matrix.IsHermitian.maxEigenvalue_def]
  exact isHermitian_eigenvalues₀_zero_congr (symPart_of_isSymm hM) _ _

private lemma realMaxEig_add_le {p : ℕ} [NeZero p]
    {M N : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) (hN : N.IsSymm) :
    realMaxEig (M + N) ≤ realMaxEig M + realMaxEig N := by
  rw [realMaxEig_eq_maxEigenvalue (hM.add hN), realMaxEig_eq_maxEigenvalue hM,
    realMaxEig_eq_maxEigenvalue hN]
  exact (Matrix.isHermitian_iff_isSymm.mpr hM).maxEigenvalue_add_le
    (Matrix.isHermitian_iff_isSymm.mpr hN)

private lemma realMaxEig_smul_le_of_posSemidef {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    realMaxEig (c • M) ≤ c * realMaxEig M := by
  have hsym : M.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
  have hSM_psd : (c • M).PosSemidef := hM.smul hc
  have hSM_sym : (c • M).IsSymm := hsym.smul c
  rw [realMaxEig_eq_maxEigenvalue hSM_sym, realMaxEig_eq_maxEigenvalue hsym,
    ← hSM_psd.l2_opNorm_eq_maxEigenvalue, ← hM.l2_opNorm_eq_maxEigenvalue, norm_smul,
    Real.norm_of_nonneg hc]

private lemma realMaxEig_vecMulVec_le {p : ℕ} [NeZero p] (φ : EuclideanSpace ℝ (Fin p)) :
    realMaxEig (Matrix.vecMulVec φ.ofLp φ.ofLp) ≤ ‖φ‖ ^ 2 := by
  set M := Matrix.vecMulVec φ.ofLp φ.ofLp
  have hM : M.IsSymm := by ext r c; simp [M, Matrix.vecMulVec_apply, mul_comm]
  rw [realMaxEig_eq_maxEigenvalue hM]
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [hH.maxEigenvalue_def]
  let i₀ : Fin p :=
    Fintype.equivOfCardEq
      (by simp : Fintype.card (Fin (Fintype.card (Fin p))) = Fintype.card (Fin p))
      (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin p)))
  have heig0 : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = hH.eigenvalues i₀ := by
    simp [Matrix.IsHermitian.eigenvalues, i₀]
  rw [heig0]
  set v := hH.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have heig : hH.eigenvalues i₀ = dotProduct v.ofLp (M *ᵥ v.ofLp) := by
    rw [hH.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul]
    have hv_dot : dotProduct v.ofLp v.ofLp = 1 := by
      have hn : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [dotProduct, sq] using hn
    rw [hv_dot, mul_one]
  rw [heig]
  have hinner : dotProduct v.ofLp (M *ᵥ v.ofLp) = (inner ℝ φ v) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, M, Matrix.vecMulVec_apply]
    have hfactor : ∀ r : Fin p,
        v.ofLp r * (∑ c : Fin p, φ.ofLp r * φ.ofLp c * v.ofLp c) =
          (v.ofLp r * φ.ofLp r) * (∑ c : Fin p, v.ofLp c * φ.ofLp c) := by
      intro r
      have hpull : (∑ c : Fin p, φ.ofLp r * φ.ofLp c * v.ofLp c) =
          φ.ofLp r * ∑ c : Fin p, v.ofLp c * φ.ofLp c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hpull]; ring
    simp only [hfactor, ← Finset.sum_mul, sq]
  rw [hinner]
  have hcs : |inner ℝ φ v| ≤ ‖φ‖ * ‖v‖ := abs_real_inner_le_norm φ v
  rw [hv_norm, mul_one] at hcs
  nlinarith [sq_abs (inner ℝ φ v), abs_nonneg (inner ℝ φ v)]

private lemma posDef_det_le_realMaxEig_pow {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    0 < realMaxEig M ∧ M.det ≤ (realMaxEig M) ^ p := by
  have hsym : M.IsSymm := posDef_isSymm hM
  rw [realMaxEig_eq_maxEigenvalue hsym]
  set hH := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hpos : 0 < hH.maxEigenvalue :=
    lt_of_lt_of_le (hM.eigenvalues_pos ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩)
      (hH.eigenvalues_le_maxEigenvalue _)
  refine ⟨hpos, ?_⟩
  rw [hH.det_eq_prod_eigenvalues]
  exact prod_univ_le_pow (fun i ↦ (hM.eigenvalues_pos i).le)
    (fun i ↦ hH.eigenvalues_le_maxEigenvalue i)

/-- Logarithmic upper bound on `log |𝒫_{t+1}⁻¹|` (`\eqref{bound2}`):
`log |𝒫_{t+1}⁻¹| ≤ n p log (max_{i ∈ [n]} λ_max(P_{0,i}⁻¹) + β̄^2 ∑_{j=1}^n ∑_{k=0}^t ‖φ_{k,j}‖^2)`.
-/
theorem log_det_blockP_inv_le {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (t : ℕ) :
    Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det ≤
      ((n * p : ℕ) : ℝ) *
        Real.log
          (Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω 0 i)⁻¹) +
            (betaBar tp fMin) ^ 2 *
              ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1), ‖plant.φ k j ω‖ ^ 2) := by
  have heig_bound : ∀ m : ℕ,
      (Finset.univ.sup' Finset.univ_nonempty
          fun i ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω m i)⁻¹) ≤
        (Finset.univ.sup' Finset.univ_nonempty
            fun i ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω 0 i)⁻¹) +
          (betaBar tp fMin) ^ 2 *
            ∑ j : Fin n, ∑ k ∈ Finset.range m, ‖plant.φ k j ω‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hbar_eig : ∀ j : Fin n,
          realMaxEig (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹ ≤
            (Finset.univ.sup' Finset.univ_nonempty
                fun l ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω m l)⁻¹) +
              (betaBar tp fMin) ^ 2 * ∑ l : Fin n, ‖plant.φ m l ω‖ ^ 2 := by
        intro j
        have hP_symm := posDef_isSymm (matP_posDef (comm := comm) (tp := tp)
          (paramSet := paramSet) (plant := plant) (F := F) (fMin := fMin) hP0 ω m j).inv
        have hphi_psd := posSemidef_vecMulVec_self (plant.φ m j ω).ofLp
        have hphi_symm : (Matrix.vecMulVec (plant.φ m j ω).ofLp (plant.φ m j ω).ofLp).IsSymm := by
          ext r c; simp [Matrix.vecMulVec_apply, mul_comm]
        rw [barP_inv_eq hP0 ω m j, betaNode_sq]
        have h1 := realMaxEig_add_le hP_symm (hphi_symm.smul ((betaBar tp fMin) ^ 2))
        have h2 := realMaxEig_smul_le_of_posSemidef hphi_psd (sq_nonneg (betaBar tp fMin))
        have h3 := realMaxEig_vecMulVec_le (plant.φ m j ω)
        have hsup1 :
            realMaxEig (matP comm tp paramSet plant F fMin st0 ω m j)⁻¹ ≤
              Finset.univ.sup' Finset.univ_nonempty
                fun l ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω m l)⁻¹ :=
          Finset.le_sup' (fun l ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω m l)⁻¹)
            (Finset.mem_univ j)
        have hsum1 : ‖plant.φ m j ω‖ ^ 2 ≤ ∑ l : Fin n, ‖plant.φ m l ω‖ ^ 2 :=
          Finset.single_le_sum (f := fun l : Fin n ↦ ‖plant.φ m l ω‖ ^ 2)
            (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)
        nlinarith [sq_nonneg (betaBar tp fMin)]
      have hnext_eig : ∀ i : Fin n,
          realMaxEig (matP comm tp paramSet plant F fMin st0 ω (m + 1) i)⁻¹ ≤
            (Finset.univ.sup' Finset.univ_nonempty
                fun l ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω m l)⁻¹) +
              (betaBar tp fMin) ^ 2 * ∑ l : Fin n, ‖plant.φ m l ω‖ ^ 2 := by
        intro i
        rw [matP_succ_inv (comm := comm) (tp := tp) (paramSet := paramSet)
          (plant := plant) (F := F) (fMin := fMin) hP0 ω m i]
        have hsum_le :
            realMaxEig
                (∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹) ≤
              ∑ j : Fin n,
                comm.A i j * realMaxEig (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹ := by
          refine Finset.univ.induction_on ?_ ?_
          · have hzero_symm : (0 : Matrix (Fin p) (Fin p) ℝ).IsSymm := by ext r c; rfl
            rw [Finset.sum_empty, Finset.sum_empty, realMaxEig_eq_maxEigenvalue hzero_symm,
              Matrix.IsHermitian.maxEigenvalue_zero]
          · intro a s ha ihs
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have ha_psd := (barP_posDef (comm := comm) (tp := tp) (paramSet := paramSet)
              (plant := plant) (F := F) (fMin := fMin) hP0 ω m a).inv.posSemidef
            have ha_symm : (comm.A i a • (barP comm tp paramSet plant F fMin st0 ω m a)⁻¹).IsSymm :=
              (posDef_isSymm (barP_posDef hP0 ω m a).inv).smul (comm.A i a)
            have hs_symm :
                (∑ j ∈ s,
                  comm.A i j • (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹).IsSymm := by
              ext r c
              simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [(posDef_isSymm (barP_posDef hP0 ω m j).inv).apply]
            calc
              realMaxEig (comm.A i a • (barP comm tp paramSet plant F fMin st0 ω m a)⁻¹ +
                  ∑ j ∈ s, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹)
                  ≤ realMaxEig (comm.A i a • (barP comm tp paramSet plant F fMin st0 ω m a)⁻¹) +
                      realMaxEig
                        (∑ j ∈ s,
                          comm.A i j • (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹) :=
                    realMaxEig_add_le ha_symm hs_symm
              _ ≤ comm.A i a * realMaxEig (barP comm tp paramSet plant F fMin st0 ω m a)⁻¹ +
                    ∑ j ∈ s,
                      comm.A i j *
                        realMaxEig (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹ :=
                    add_le_add (realMaxEig_smul_le_of_posSemidef ha_psd
                      (nonneg_of_mem_doublyStochastic comm.hA_ds)) ihs
        calc
          realMaxEig
              (∑ j : Fin n, comm.A i j • (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹)
              ≤ ∑ j : Fin n,
                  comm.A i j * realMaxEig (barP comm tp paramSet plant F fMin st0 ω m j)⁻¹ :=
                hsum_le
          _ ≤ ∑ j : Fin n, comm.A i j *
                ((Finset.univ.sup' Finset.univ_nonempty
                    fun l ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω m l)⁻¹) +
                  (betaBar tp fMin) ^ 2 * ∑ l : Fin n, ‖plant.φ m l ω‖ ^ 2) :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hbar_eig j) (nonneg_of_mem_doublyStochastic comm.hA_ds)
          _ = (Finset.univ.sup' Finset.univ_nonempty
                  fun l ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω m l)⁻¹) +
                (betaBar tp fMin) ^ 2 * ∑ l : Fin n, ‖plant.φ m l ω‖ ^ 2 := by
                rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic comm.hA_ds i, one_mul]
      rw [Finset.sup'_le_iff]
      intro i _
      have hsplit :
          (∑ j : Fin n, ∑ k ∈ Finset.range (m + 1), ‖plant.φ k j ω‖ ^ 2) =
            (∑ j : Fin n, ∑ k ∈ Finset.range m, ‖plant.φ k j ω‖ ^ 2) +
              ∑ j : Fin n, ‖plant.φ m j ω‖ ^ 2 := by
        simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
      rw [hsplit]
      linarith [hnext_eig i, ih]
  set R : ℝ :=
    (Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω 0 i)⁻¹) +
      (betaBar tp fMin) ^ 2 *
        ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1), ‖plant.φ k j ω‖ ^ 2
  have hdet_le :
      (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det ≤ R ^ (n * p) := by
    have hP_unit : ∀ i : Fin n, IsUnit (matP comm tp paramSet plant F fMin st0 ω (t + 1) i) :=
      fun i ↦ (matP_posDef hP0 ω (t + 1) i).isUnit
    rw [blockP_def, blockDiagSquare_inv hP_unit, det_blockDiagSquare]
    have h0 : ∀ i : Fin n, 0 ≤ (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹.det :=
      fun i ↦ (matP_posDef hP0 ω (t + 1) i).inv.det_pos.le
    have hle : ∀ i : Fin n, (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹.det ≤ R ^ p := by
      intro i
      obtain ⟨heig_pos, hdet_i⟩ := posDef_det_le_realMaxEig_pow
        (matP_posDef (comm := comm) (tp := tp) (paramSet := paramSet) (plant := plant)
          (F := F) (fMin := fMin) hP0 ω (t + 1) i).inv
      have hle_R :
          realMaxEig (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹ ≤ R :=
        (Finset.le_sup'
          (fun j ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω (t + 1) j)⁻¹)
          (Finset.mem_univ i)).trans (heig_bound (t + 1))
      exact hdet_i.trans (pow_le_pow_left₀ heig_pos.le hle_R p)
    calc
      ∏ i : Fin n, (matP comm tp paramSet plant F fMin st0 ω (t + 1) i)⁻¹.det
          ≤ (R ^ p) ^ n := prod_univ_le_pow h0 hle
      _ = R ^ (n * p) := by rw [← pow_mul, mul_comm]
  calc
    Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det
        ≤ Real.log (R ^ (n * p)) :=
          Real.log_le_log (blockP_posDef hP0 ω (t + 1)).inv.det_pos hdet_le
    _ = ((n * p : ℕ) : ℝ) * Real.log R := Real.log_pow R (n * p)

end SpectralBounds

end

end Papers.arxiv_2606_28913
