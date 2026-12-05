module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_02614.NonNormalIndex
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# 2D Non-Normal Ornstein--Uhlenbeck Counterexample, Residue Growth, and Table 1

Formalizes Sections 4.1--4.3, 4.5, and Table 1 (`\label{sec:nonnormal}`) of Chekroun and
Lucarini (`arXiv:2609.02614v1`):
1. **Model & frozen spectrum (Eqs. 51--53)**: drift `A_κ = !![-α, κ⁻¹; κ, -α]`, `κ`-independent
   eigenvalues `λ_± = -α ± 1`, gap `Δ_RP = α - 1`, biorthogonal eigenvectors `v_±, ℓ_±`,
   spectral projectors `P_±`, `exp(t • A_κ)`, projector norm `‖P_±‖ = (1 + κ²)/(2|κ|)`, and
   eigenbasis conditioning `cond(V_κ) = κ` (`1 ≤ κ`).
2. **Stationary covariance & Lyapunov equation (Eqs. 64--65)**: closed-form `Σ_κ`, Lyapunov
   identity `A_κ Σ_κ + Σ_κ A_κᵀ = -2δ I`, and positive definiteness `Σ_κ.PosDef`.
3. **Residues, blind mode, reversible control & Table 1 (Eqs. 54--56, 62--68)**: linear
   observables `f(x) = ⟨c, x⟩`, mean-field `r = ![0, 1]` closed forms, sign change of `𝒜_-^r` at
   `κ² = 2α + 1`, `τ_int(r)` saturation, blind Kolmogorov mode `ψ_+` (`𝒜_-^{ψ_+} = 0`),
   reversible family `κ = 1` bounds `[(α-1)/(α+1), 1]`, Table 1 rational identities, general-`κ`
   Rayleigh eigenvalue extrema, and VAR(1) OLS/matrix-log recovery. (The genuine 2D Gaussian
   `𝒩(0, Σ_κ)` OU generator and `Lp` non-normality bridge live in `NonNormalOUGenerator.lean`.)

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Real
open scoped Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section ModelAndFrozenSpectrum

/-- Non-normal 2D Ornstein--Uhlenbeck drift matrix `A_κ = !![-α, κ⁻¹; κ, -α]` (Eq. 51). -/
def nonNormalDrift (κ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-α, κ⁻¹; κ, -α]

theorem nonNormalDrift_def (κ α : ℝ) :
    nonNormalDrift κ α = !![-α, κ⁻¹; κ, -α] := by rw [nonNormalDrift]

/-- Leading RP resonance `λ_+ = -α + 1` (Eq. 52, `κ`-independent). -/
def lamPlus (α : ℝ) : ℝ := -α + 1

theorem lamPlus_def (α : ℝ) : lamPlus α = -α + 1 := by rw [lamPlus]

/-- Second RP resonance `λ_- = -α - 1` (Eq. 52, `κ`-independent). -/
def lamMinus (α : ℝ) : ℝ := -α - 1

theorem lamMinus_def (α : ℝ) : lamMinus α = -α - 1 := by rw [lamMinus]

/-- Frozen spectral gap `Δ_RP = α - 1 = -λ_+` (independent of `κ`). -/
def rpGapOU (α : ℝ) : ℝ := α - 1

theorem rpGapOU_def (α : ℝ) : rpGapOU α = α - 1 := by rw [rpGapOU]

/-- Right eigenvector `v_+ = ![1, κ]` of `A_κ` (Eq. 52'). -/
def rightEigPlus (κ : ℝ) : Fin 2 → ℝ := ![1, κ]

theorem rightEigPlus_def (κ : ℝ) : rightEigPlus κ = ![1, κ] := by rw [rightEigPlus]

/-- Right eigenvector `v_- = ![1, -κ]` of `A_κ`. -/
def rightEigMinus (κ : ℝ) : Fin 2 → ℝ := ![1, -κ]

theorem rightEigMinus_def (κ : ℝ) : rightEigMinus κ = ![1, -κ] := by rw [rightEigMinus]

/-- Left eigenvector `ℓ_+ = ![1, κ⁻¹]` of `A_κ`. -/
def leftEigPlus (κ : ℝ) : Fin 2 → ℝ := ![1, κ⁻¹]

theorem leftEigPlus_def (κ : ℝ) : leftEigPlus κ = ![1, κ⁻¹] := by rw [leftEigPlus]

/-- Left eigenvector `ℓ_- = ![1, -κ⁻¹]` of `A_κ`. -/
def leftEigMinus (κ : ℝ) : Fin 2 → ℝ := ![1, -κ⁻¹]

theorem leftEigMinus_def (κ : ℝ) : leftEigMinus κ = ![1, -κ⁻¹] := by rw [leftEigMinus]

/-- Right and left eigenvalue equations for `A_κ` on `v_±` and `ℓ_±` (Eq. 52). -/
theorem nonNormalDrift_eigenvectors {κ : ℝ} (hκ : κ ≠ 0) (α : ℝ) :
    nonNormalDrift κ α *ᵥ rightEigPlus κ = lamPlus α • rightEigPlus κ ∧
    nonNormalDrift κ α *ᵥ rightEigMinus κ = lamMinus α • rightEigMinus κ ∧
    leftEigPlus κ ᵥ* nonNormalDrift κ α = lamPlus α • leftEigPlus κ ∧
    leftEigMinus κ ᵥ* nonNormalDrift κ α = lamMinus α • leftEigMinus κ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [nonNormalDrift_def, rightEigPlus_def, lamPlus_def, Matrix.mulVec, dotProduct, hκ];
      ring
  · ext i; fin_cases i <;>
      simp [nonNormalDrift_def, rightEigMinus_def, lamMinus_def, Matrix.mulVec, dotProduct, hκ] <;>
      ring
  · ext j; fin_cases j <;>
      simp [nonNormalDrift_def, leftEigPlus_def, lamPlus_def, Matrix.vecMul, dotProduct, hκ];
      ring
  · ext j; fin_cases j <;>
      simp [nonNormalDrift_def, leftEigMinus_def, lamMinus_def, Matrix.vecMul, dotProduct, hκ] <;>
      ring

/-- Biorthogonality relations `⟨ℓ_±, v_±⟩ = 2` and `⟨ℓ_±, v_∓⟩ = 0`. -/
theorem biorthogonal_eigenvectors {κ : ℝ} (hκ : κ ≠ 0) :
    leftEigPlus κ ⬝ᵥ rightEigPlus κ = 2 ∧
    leftEigMinus κ ⬝ᵥ rightEigMinus κ = 2 ∧
    leftEigPlus κ ⬝ᵥ rightEigMinus κ = 0 ∧
    leftEigMinus κ ⬝ᵥ rightEigPlus κ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [leftEigPlus_def, leftEigMinus_def, rightEigPlus_def, rightEigMinus_def, dotProduct] <;>
    field_simp [hκ] <;> ring

/-- Spectral projector `P_+ = (1/2) v_+ ℓ_+ᵀ` onto the leading mode (Eq. 55). -/
def projPlus (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec (rightEigPlus κ) (leftEigPlus κ)

theorem projPlus_def (κ : ℝ) :
    projPlus κ = (1 / 2 : ℝ) • Matrix.vecMulVec (rightEigPlus κ) (leftEigPlus κ) := by
  rw [projPlus]

/-- Spectral projector `P_- = (1/2) v_- ℓ_-ᵀ` onto the fast mode (Eq. 55). -/
def projMinus (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec (rightEigMinus κ) (leftEigMinus κ)

theorem projMinus_def (κ : ℝ) :
    projMinus κ = (1 / 2 : ℝ) • Matrix.vecMulVec (rightEigMinus κ) (leftEigMinus κ) := by
  rw [projMinus]

/-- Idempotence, orthogonality, completeness, and spectral decomposition of `A_κ`. -/
theorem proj_spectral_algebra {κ : ℝ} (hκ : κ ≠ 0) (α : ℝ) :
    projPlus κ * projPlus κ = projPlus κ ∧
    projMinus κ * projMinus κ = projMinus κ ∧
    projPlus κ * projMinus κ = 0 ∧
    projMinus κ * projPlus κ = 0 ∧
    projPlus κ + projMinus κ = 1 ∧
    nonNormalDrift κ α = lamPlus α • projPlus κ + lamMinus α • projMinus κ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [projPlus_def, projMinus_def, rightEigPlus_def, rightEigMinus_def,
          leftEigPlus_def, leftEigMinus_def, nonNormalDrift_def, lamPlus_def, lamMinus_def,
          Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [hκ] <;> ring

/-- Right-eigenvector matrix `V_κ = [v_+ | v_-]` for diagonalizing `A_κ`. -/
def eigenBasisMat (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; κ, -κ]

theorem eigenBasisMat_def (κ : ℝ) : eigenBasisMat κ = !![1, 1; κ, -κ] := by rw [eigenBasisMat]

/-- Inverse eigenbasis matrix `V_κ⁻¹ = (1/2) [ℓ_+ᵀ; ℓ_-ᵀ]`. -/
def eigenBasisInv (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, κ⁻¹; 1, -κ⁻¹]

theorem eigenBasisInv_def (κ : ℝ) :
    eigenBasisInv κ = (1 / 2 : ℝ) • !![1, κ⁻¹; 1, -κ⁻¹] := by rw [eigenBasisInv]

private lemma eigenBasisMat_mul_inv {κ : ℝ} (hκ : κ ≠ 0) :
    eigenBasisMat κ * eigenBasisInv κ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenBasisMat_def, eigenBasisInv_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hκ] <;> ring

private lemma eigenBasisInv_mul_self {κ : ℝ} (hκ : κ ≠ 0) :
    eigenBasisInv κ * eigenBasisMat κ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenBasisMat_def, eigenBasisInv_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hκ] <;> ring

private lemma exp_fin2_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    NormedSpace.exp v i = Real.exp (v i) := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [Pi.tsum_apply (NormedSpace.expSeries_summable' (𝕂 := ℝ) v)]
  congr 1

/-- **Exact matrix exponential of the 2D OU drift**:
`exp(t • A_κ) = exp(t λ_+) • P_+ + exp(t λ_-) • P_-` for all `t : ℝ` and `κ ≠ 0`. -/
theorem exp_nonNormalDrift {κ : ℝ} (hκ : κ ≠ 0) (α t : ℝ) :
    NormedSpace.exp (t • nonNormalDrift κ α) =
      Real.exp (t * lamPlus α) • projPlus κ + Real.exp (t * lamMinus α) • projMinus κ := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![t * lamPlus α, t * lamMinus α]
  have hunit : IsUnit (eigenBasisMat κ) :=
    ⟨⟨eigenBasisMat κ, eigenBasisInv κ, eigenBasisMat_mul_inv hκ, eigenBasisInv_mul_self hκ⟩, rfl⟩
  have hinv : (eigenBasisMat κ)⁻¹ = eigenBasisInv κ :=
    Matrix.inv_eq_right_inv (eigenBasisMat_mul_inv hκ)
  have hconj : t • nonNormalDrift κ α = eigenBasisMat κ * D * (eigenBasisMat κ)⁻¹ := by
    rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, eigenBasisMat_def, eigenBasisInv_def, nonNormalDrift_def, lamPlus_def, lamMinus_def,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Matrix.of_apply,
        Fin.sum_univ_two] <;>
      field_simp [hκ] <;> ring
  rw [hconj, Matrix.exp_conj (eigenBasisMat κ) D hunit, Matrix.exp_diagonal, hinv]
  have hdiag : NormedSpace.exp ![t * lamPlus α, t * lamMinus α] =
      ![Real.exp (t * lamPlus α), Real.exp (t * lamMinus α)] := by
    ext i; rw [exp_fin2_apply]; fin_cases i <;> rfl
  rw [hdiag]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [eigenBasisMat_def, eigenBasisInv_def, projPlus_def, projMinus_def, rightEigPlus_def,
      rightEigMinus_def, leftEigPlus_def, leftEigMinus_def, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_two] <;>
    ring

section ProjectorNorm

open scoped Matrix.Norms.L2Operator

private lemma euc2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma sqrt_one_add_inv_sq {κ : ℝ} (hκ : κ ≠ 0) :
    √(1 + (κ⁻¹) ^ 2) = √(1 + κ ^ 2) / |κ| := by
  rw [inv_pow, show (1 : ℝ) + (κ ^ 2)⁻¹ = (1 + κ ^ 2) / κ ^ 2 by field_simp [hκ]; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]

/-- Euclidean `ℓ²`-operator norm of a 2D rank-1 matrix `u ⊗ v` equals `‖u‖₂ * ‖v‖₂`. -/
theorem l2_opNorm_vecMulVec (u v : Fin 2 → ℝ) :
    ‖Matrix.vecMulVec u v‖ = √(u 0 ^ 2 + u 1 ^ 2) * √(v 0 ^ 2 + v 1 ^ 2) := by
  let uE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u
  let vE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 v
  have hu : ‖uE‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg uE), euc2_norm_sq uE]
  have hv : ‖vE‖ = √(v 0 ^ 2 + v 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg vE), euc2_norm_sq vE]
  rw [← hu, ← hv, ← Matrix.l2_opNorm_toEuclideanCLM]
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec u v)
  have hT : ∀ x : EuclideanSpace ℝ (Fin 2), T x = (v 0 * x 0 + v 1 * x 1) • uE := fun x ↦ by
    apply WithLp.ofLp_injective 2; ext i; change (Matrix.vecMulVec u v *ᵥ x.ofLp) i = _
    fin_cases i <;>
      simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, uE] <;> ring
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (by positivity) fun x ↦ ?_
    rw [hT x, norm_smul, Real.norm_eq_abs]
    have hcs : |v 0 * x 0 + v 1 * x 1| ≤ ‖vE‖ * ‖x‖ := by
      refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
      rw [sq_abs, mul_pow, euc2_norm_sq vE, euc2_norm_sq x]
      change (v 0 * x 0 + v 1 * x 1) ^ 2 ≤ (v 0 ^ 2 + v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2)
      nlinarith [sq_nonneg (v 0 * x 1 - v 1 * x 0)]
    calc |v 0 * x 0 + v 1 * x 1| * ‖uE‖ ≤ (‖vE‖ * ‖x‖) * ‖uE‖ := by gcongr
      _ = ‖uE‖ * ‖vE‖ * ‖x‖ := by ring
  · by_cases hv0 : ‖vE‖ = 0
    · rw [hv0, mul_zero]; exact norm_nonneg T
    · have hvpos : 0 < ‖vE‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      have hle := T.le_opNorm vE
      rw [hT vE, norm_smul, Real.norm_eq_abs] at hle
      have hdot : v 0 * vE 0 + v 1 * vE 1 = ‖vE‖ ^ 2 := by rw [euc2_norm_sq vE]; simp [vE, sq]
      rw [hdot, abs_of_nonneg (sq_nonneg _), sq, mul_right_comm, mul_comm ‖vE‖ ‖uE‖] at hle
      exact le_of_mul_le_mul_right hle hvpos

/-- **Euclidean norm of spectral projectors `P_±` (Eq. 53)**:
`‖P_+‖ = (1 + κ²) / (2 |κ|)` and `‖P_-‖ = (1 + κ²) / (2 |κ|)`. -/
theorem l2_opNorm_projPlus_and_projMinus {κ : ℝ} (hκ : κ ≠ 0) :
    ‖projPlus κ‖ = (1 + κ ^ 2) / (2 * |κ|) ∧ ‖projMinus κ‖ = (1 + κ ^ 2) / (2 * |κ|) := by
  have : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.l2OpNormedAlgebraReal
  constructor
  · rw [projPlus_def, norm_smul, Real.norm_of_nonneg (by norm_num),
      l2_opNorm_vecMulVec (rightEigPlus κ) (leftEigPlus κ)]
    simp only [rightEigPlus_def, leftEigPlus_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, sqrt_one_add_inv_sq hκ]
    rw [← mul_div_assoc, Real.mul_self_sqrt (by positivity)]; ring
  · rw [projMinus_def, norm_smul, Real.norm_of_nonneg (by norm_num),
      l2_opNorm_vecMulVec (rightEigMinus κ) (leftEigMinus κ)]
    simp only [rightEigMinus_def, leftEigMinus_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, neg_sq, sqrt_one_add_inv_sq hκ]
    rw [← mul_div_assoc, Real.mul_self_sqrt (by positivity)]; ring

/-- **Eigenbasis condition number (Table 1 col. 2)**: for `1 ≤ κ`,
`‖V_κ‖ * ‖V_κ⁻¹‖ = (√2 * κ) * (√2)⁻¹ = κ`. -/
theorem cond_eigenBasisMat_eq {κ : ℝ} (hκ : 1 ≤ κ) :
    ‖eigenBasisMat κ‖ * ‖eigenBasisInv κ‖ = κ := by
  have hκ0 : κ ≠ 0 := by linarith
  have hV_norm : ‖eigenBasisMat κ‖ = √2 * κ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (eigenBasisMat κ)
    have hsq : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖T x‖ ^ 2 = (x 0 + x 1) ^ 2 + κ ^ 2 * (x 0 - x 1) ^ 2 := fun x ↦ by
      rw [euc2_norm_sq (T x)]
      have h0 : (T x) 0 = x 0 + x 1 := by
        change (eigenBasisMat κ *ᵥ x.ofLp) 0 = _
        simp [eigenBasisMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (T x) 1 = κ * (x 0 - x 1) := by
        change (eigenBasisMat κ *ᵥ x.ofLp) 1 = _
        simp [eigenBasisMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [h0, h1, mul_pow]
    refine le_antisymm ?_ ?_
    · refine T.opNorm_le_bound (by positivity) fun x ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hsq x, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, euc2_norm_sq x]
      have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x 0 + x 1)]
    · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
      have hw : ‖w‖ = √2 := by
        rw [← Real.sqrt_sq (norm_nonneg w), euc2_norm_sq w]; norm_num [w]
      have hTw : ‖T w‖ = 2 * κ := by
        rw [← Real.sqrt_sq (norm_nonneg (T w)), hsq w,
          show (w 0 + w 1) ^ 2 + κ ^ 2 * (w 0 - w 1) ^ 2 = (2 * κ) ^ 2 by simp [w]; ring,
          Real.sqrt_sq (by linarith)]
      have hle := T.le_opNorm w; rw [hTw, hw] at hle
      exact le_of_mul_le_mul_right (by
        calc (√2 * κ) * √2 = (√2 * √2) * κ := by ring
          _ = 2 * κ := by rw [Real.mul_self_sqrt zero_le_two]
          _ ≤ ‖T‖ * √2 := hle) (Real.sqrt_pos.mpr zero_lt_two)
  have hVi_norm : ‖eigenBasisInv κ‖ = (√2)⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    set S := Matrix.toEuclideanCLM (𝕜 := ℝ) (eigenBasisInv κ)
    have hsq : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖S y‖ ^ 2 = (1 / 2 : ℝ) * (y 0 ^ 2 + κ⁻¹ ^ 2 * y 1 ^ 2) := fun y ↦ by
      rw [euc2_norm_sq (S y)]
      have h0 : (S y) 0 = (1 / 2 : ℝ) * (y 0 + κ⁻¹ * y 1) := by
        change (eigenBasisInv κ *ᵥ y.ofLp) 0 = _
        simp [eigenBasisInv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have h1 : (S y) 1 = (1 / 2 : ℝ) * (y 0 - κ⁻¹ * y 1) := by
        change (eigenBasisInv κ *ᵥ y.ofLp) 1 = _
        simp [eigenBasisInv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [h0, h1]; ring
    refine le_antisymm ?_ ?_
    · refine S.opNorm_le_bound (by positivity) fun y ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hsq y, mul_pow, inv_pow, inv_pow, Real.sq_sqrt zero_le_two, euc2_norm_sq y]
      have hκinv : (κ ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ (by nlinarith)).mpr (by nlinarith)
      nlinarith [sq_nonneg (y 1)]
    · let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he0 : ‖e0‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg e0), euc2_norm_sq e0]; norm_num [e0]
      have hSe0 : ‖S e0‖ = (√2)⁻¹ := by
        rw [← Real.sqrt_sq (norm_nonneg (S e0)), hsq e0,
          show (1 / 2 : ℝ) * (e0 0 ^ 2 + κ⁻¹ ^ 2 * e0 1 ^ 2) = 2⁻¹ by simp [e0],
          Real.sqrt_inv]
      simpa [he0, hSe0] using S.le_opNorm e0
  rw [hV_norm, hVi_norm, mul_right_comm, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two),
    one_mul]

end ProjectorNorm

end ModelAndFrozenSpectrum

section StationaryCovarianceAndLyapunov

/-- **Closed-form stationary covariance `Σ_κ`** of the 2D non-normal OU process (Eq. 64),
with `β = 2 α² - 1`. -/
def stationaryCov (δ κ α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let β := 2 * α ^ 2 - 1
  (δ / (2 * α * (α ^ 2 - 1))) •
    !![β + κ⁻¹ ^ 2, α * (κ + κ⁻¹); α * (κ + κ⁻¹), β + κ ^ 2]

theorem stationaryCov_def (δ κ α : ℝ) :
    stationaryCov δ κ α =
      (δ / (2 * α * (α ^ 2 - 1))) •
        !![2 * α ^ 2 - 1 + κ⁻¹ ^ 2, α * (κ + κ⁻¹); α * (κ + κ⁻¹), 2 * α ^ 2 - 1 + κ ^ 2] := by
  rw [stationaryCov]

/-- Symmetry of the stationary covariance `Σ_κ`. -/
theorem stationaryCov_isSymm (δ κ α : ℝ) : (stationaryCov δ κ α).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stationaryCov_def]

/-- **Continuous-time Lyapunov identity**: `A_κ Σ_κ + Σ_κ A_κᵀ = -2δ I` for `1 < α`, `κ ≠ 0`. -/
theorem stationaryCov_lyapunov (δ : ℝ) {κ α : ℝ} (hκ : κ ≠ 0) (hα : 1 < α) :
    nonNormalDrift κ α * stationaryCov δ κ α +
      stationaryCov δ κ α * (nonNormalDrift κ α)ᵀ =
        -((2 * δ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have ha0 : α ≠ 0 := by linarith
  have ha2 : α ^ 2 - 1 ≠ 0 := by nlinarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonNormalDrift_def, stationaryCov_def, Matrix.vecHead, Matrix.vecTail, Function.swap] <;>
    field_simp [hκ, ha0, ha2] <;> ring

/-- **Positive definiteness of `Σ_κ`** for `δ > 0, α > 1, κ ≠ 0`. -/
theorem stationaryCov_posDef {δ κ α : ℝ} (hδ : 0 < δ) (_hκ : κ ≠ 0) (hα : 1 < α) :
    (stationaryCov δ κ α).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (stationaryCov_isSymm δ κ α) fun x hx ↦ ?_
  have hden : 0 < 2 * α * (α ^ 2 - 1) := by nlinarith
  have hpref : 0 < δ / (2 * α * (α ^ 2 - 1)) := div_pos hδ hden
  have hxsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    exact hx (funext fun i ↦ by rw [Pi.zero_apply]; fin_cases i <;> assumption)
  have hquad : x ⬝ᵥ (stationaryCov δ κ α *ᵥ x) =
      (δ / (2 * α * (α ^ 2 - 1))) *
        ((α * x 0 + κ * x 1) ^ 2 + (κ⁻¹ * x 0 + α * x 1) ^ 2 +
          (α ^ 2 - 1) * (x 0 ^ 2 + x 1 ^ 2)) := by
    simp only [stationaryCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  change 0 < x ⬝ᵥ (stationaryCov δ κ α *ᵥ x); rw [hquad]
  exact mul_pos hpref (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (by nlinarith) hxsq))

end StationaryCovarianceAndLyapunov

section LinearObservablesAndResidues

/-- Variance `cᵀ S c` of a centered linear observable `f(x) = ⟨c, x⟩`. -/
def varCov (S : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) : ℝ := c ⬝ᵥ (S *ᵥ c)

theorem varCov_def (S : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    varCov S c = c ⬝ᵥ (S *ᵥ c) := by rw [varCov]

/-- Dirichlet form `ℰ(f, f) = δ |c|²` for a linear observable `f(x) = ⟨c, x⟩`. -/
def dirichletOU (δ : ℝ) (c : Fin 2 → ℝ) : ℝ := δ * (c ⬝ᵥ c)

theorem dirichletOU_def (δ : ℝ) (c : Fin 2 → ℝ) :
    dirichletOU δ c = δ * (c ⬝ᵥ c) := by rw [dirichletOU]

/-- Leading correlation residue `𝒜_+^c(κ) = cᵀ P_+ Σ_κ c` (Eq. 54). -/
def corrResiduePlus (δ κ α : ℝ) (c : Fin 2 → ℝ) : ℝ :=
  c ⬝ᵥ ((projPlus κ * stationaryCov δ κ α) *ᵥ c)

theorem corrResiduePlus_def (δ κ α : ℝ) (c : Fin 2 → ℝ) :
    corrResiduePlus δ κ α c = c ⬝ᵥ ((projPlus κ * stationaryCov δ κ α) *ᵥ c) := by
  rw [corrResiduePlus]

/-- Fast correlation residue `𝒜_-^c(κ) = cᵀ P_- Σ_κ c` (Eq. 54). -/
def corrResidueMinus (δ κ α : ℝ) (c : Fin 2 → ℝ) : ℝ :=
  c ⬝ᵥ ((projMinus κ * stationaryCov δ κ α) *ᵥ c)

theorem corrResidueMinus_def (δ κ α : ℝ) (c : Fin 2 → ℝ) :
    corrResidueMinus δ κ α c = c ⬝ᵥ ((projMinus κ * stationaryCov δ κ α) *ᵥ c) := by
  rw [corrResidueMinus]

/-- Autocovariance `C_c(t) = cᵀ exp(t A_κ) Σ_κ c` for linear observables `f(x) = ⟨c, x⟩`. -/
def autocovOU (δ κ α : ℝ) (c : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  c ⬝ᵥ ((NormedSpace.exp (t • nonNormalDrift κ α) * stationaryCov δ κ α) *ᵥ c)

theorem autocovOU_def (δ κ α : ℝ) (c : Fin 2 → ℝ) (t : ℝ) :
    autocovOU δ κ α c t =
      c ⬝ᵥ ((NormedSpace.exp (t • nonNormalDrift κ α) * stationaryCov δ κ α) *ᵥ c) := by
  rw [autocovOU]

/-- Integrated autocovariance `ℐ_c = 𝒜_+^c / (-λ_+) + 𝒜_-^c / (-λ_-)`. -/
def intAutocorrOU (δ κ α : ℝ) (c : Fin 2 → ℝ) : ℝ :=
  corrResiduePlus δ κ α c / (-lamPlus α) + corrResidueMinus δ κ α c / (-lamMinus α)

theorem intAutocorrOU_def (δ κ α : ℝ) (c : Fin 2 → ℝ) :
    intAutocorrOU δ κ α c =
      corrResiduePlus δ κ α c / (-lamPlus α) + corrResidueMinus δ κ α c / (-lamMinus α) := by
  rw [intAutocorrOU]

/-- Normalized integrated correlation time `τ_int(c) = ℐ_c / Var(c)`. Under totalized real
division (`0 / 0 = 0`), intended for `0 < δ`, `κ ≠ 0`, `1 < α`, and `c ≠ 0` where
`0 < varCov (stationaryCov δ κ α) c`. -/
def tauIntOU (δ κ α : ℝ) (c : Fin 2 → ℝ) : ℝ :=
  intAutocorrOU δ κ α c / varCov (stationaryCov δ κ α) c

theorem tauIntOU_def (δ κ α : ℝ) (c : Fin 2 → ℝ) :
    tauIntOU δ κ α c = intAutocorrOU δ κ α c / varCov (stationaryCov δ κ α) c := by
  rw [tauIntOU]

theorem varCov_stationaryCov_pos {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    {c : Fin 2 → ℝ} (hc : c ≠ 0) : 0 < varCov (stationaryCov δ κ α) c := by
  rw [varCov_def]
  exact (stationaryCov_posDef hδ hκ hα).dotProduct_mulVec_pos hc

theorem dirichletOU_pos {δ : ℝ} (hδ : 0 < δ) {c : Fin 2 → ℝ} (hc : c ≠ 0) :
    0 < dirichletOU δ c := by
  rw [dirichletOU_def]
  refine mul_pos hδ ?_
  have hdot : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
  rw [hdot]
  by_contra hle
  have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (c 0), sq_nonneg (c 1)])
  have hc1 : c 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (c 0), sq_nonneg (c 1)])
  exact hc (funext fun i ↦ by fin_cases i <;> assumption)

theorem tauIntOU_eq {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    {c : Fin 2 → ℝ} (hc : c ≠ 0) :
    0 < varCov (stationaryCov δ κ α) c ∧
    tauIntOU δ κ α c =
      (corrResiduePlus δ κ α c / (α - 1) + corrResidueMinus δ κ α c / (α + 1)) /
        varCov (stationaryCov δ κ α) c := by
  refine ⟨varCov_stationaryCov_pos hδ hκ hα hc, ?_⟩
  rw [tauIntOU_def, intAutocorrOU_def, lamPlus_def, lamMinus_def]
  congr 1; congr 1
  · rw [show -(-α + 1) = α - 1 by ring]
  · rw [show -(-α - 1) = α + 1 by ring]

/-- **RP non-normality index `𝒩(c)`** for linear observables (Eq. 62). Under totalized real
division (`0 / 0 = 0`), intended for `0 < δ` and `c ≠ 0` where `0 < dirichletOU δ c`. -/
def nonNormalityIndexOU (δ κ α : ℝ) (c : Fin 2 → ℝ) : ℝ :=
  nonNormalityIndex (rpGapOU α) (varCov (stationaryCov δ κ α) c) (dirichletOU δ c)

theorem nonNormalityIndexOU_def (δ κ α : ℝ) (c : Fin 2 → ℝ) :
    nonNormalityIndexOU δ κ α c =
      nonNormalityIndex (rpGapOU α) (varCov (stationaryCov δ κ α) c) (dirichletOU δ c) := by
  rw [nonNormalityIndexOU]

/-- Closed-form ratio `𝒩(c) = (α - 1) (cᵀ Σ_κ c) / (δ |c|²)` and nonzero Dirichlet denominator
for `δ ≠ 0, c ≠ 0` (Eq. 62). -/
theorem nonNormalityIndexOU_eq (δ κ α : ℝ) (hδ : δ ≠ 0) (c : Fin 2 → ℝ) (hc : c ≠ 0) :
    dirichletOU δ c ≠ 0 ∧
    nonNormalityIndexOU δ κ α c =
      (α - 1) * (c ⬝ᵥ (stationaryCov δ κ α *ᵥ c)) / (δ * (c ⬝ᵥ c)) := by
  have hcc : c ⬝ᵥ c ≠ 0 := by
    intro h0
    have hdot : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hdot] at h0
    have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (c 0), sq_nonneg (c 1)])
    have hc1 : c 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (c 0), sq_nonneg (c 1)])
    exact hc (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨by rw [dirichletOU_def]; exact mul_ne_zero hδ hcc, ?_⟩
  rw [nonNormalityIndexOU_def, nonNormalityIndex_def, rpGapOU_def, varCov_def, dirichletOU_def]

/-- Equal-time variance splits as the sum of the two correlation residues:
`Var(c) = 𝒜_+^c + 𝒜_-^c`. -/
theorem varCov_stationaryCov_eq_add_corrResidues (δ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (α : ℝ)
    (c : Fin 2 → ℝ) :
    varCov (stationaryCov δ κ α) c = corrResiduePlus δ κ α c + corrResidueMinus δ κ α c := by
  have hcomp := (proj_spectral_algebra hκ α).2.2.2.2.1
  rw [varCov_def, corrResiduePlus_def, corrResidueMinus_def,
    ← dotProduct_add, ← Matrix.add_mulVec, ← Matrix.add_mul, hcomp, Matrix.one_mul]

/-- **Two-block autocovariance expansion**:
`C_c(t) = 𝒜_+^c exp(λ_+ t) + 𝒜_-^c exp(λ_- t)` for all `t : ℝ` and `κ ≠ 0`. -/
theorem autocovOU_eq (δ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (α : ℝ) (c : Fin 2 → ℝ) (t : ℝ) :
    autocovOU δ κ α c t =
      corrResiduePlus δ κ α c * Real.exp (lamPlus α * t) +
        corrResidueMinus δ κ α c * Real.exp (lamMinus α * t) := by
  rw [autocovOU_def, exp_nonNormalDrift hκ α t, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm t (lamPlus α), mul_comm t (lamMinus α),
    ← corrResiduePlus_def, ← corrResidueMinus_def, mul_comm (Real.exp _), mul_comm (Real.exp _)]

/-- **Improper time-integral identity**: `∫₀^∞ C_c(t) dt = ℐ_c` for `1 < α`, `κ ≠ 0`. -/
theorem integral_Ioi_autocovOU_eq_intAutocorrOU (δ : ℝ) {κ α : ℝ} (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    ∫ t in Set.Ioi 0, autocovOU δ κ α c t = intAutocorrOU δ κ α c := by
  have hp : 0 < -lamPlus α := by rw [lamPlus_def]; linarith
  have hm : 0 < -lamMinus α := by rw [lamMinus_def]; linarith
  have hfun : (fun t ↦ autocovOU δ κ α c t) =
      fun t ↦ corrResiduePlus δ κ α c * (t ^ 0 * Real.exp (-((-lamPlus α) * t))) +
        corrResidueMinus δ κ α c * (t ^ 0 * Real.exp (-((-lamMinus α) * t))) := by
    ext t; rw [autocovOU_eq δ hκ α c t]; simp [neg_neg]
  rw [hfun, integral_add
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hp).const_mul _)
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hm).const_mul _),
    integral_const_mul, integral_const_mul,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hp, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hm,
    intAutocorrOU_def]
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]; ring

/-- **Symmetrized Lyapunov and one-sided Dirichlet identities (Eq. 68, TeX line 1219)**:
`-(1/2) cᵀ (A_κ Σ_κ + Σ_κ A_κᵀ) c = -cᵀ (A_κ Σ_κ) c = δ |c|² = ℰ(f, f)`. -/
theorem dirichletOU_eq_neg_half_lyapunov (δ : ℝ) {κ α : ℝ} (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    -(1 / 2 : ℝ) * (c ⬝ᵥ ((nonNormalDrift κ α * stationaryCov δ κ α +
      stationaryCov δ κ α * (nonNormalDrift κ α)ᵀ) *ᵥ c)) = dirichletOU δ c ∧
    -(c ⬝ᵥ ((nonNormalDrift κ α * stationaryCov δ κ α) *ᵥ c)) = dirichletOU δ c := by
  have hlyap : -(1 / 2 : ℝ) * (c ⬝ᵥ ((nonNormalDrift κ α * stationaryCov δ κ α +
      stationaryCov δ κ α * (nonNormalDrift κ α)ᵀ) *ᵥ c)) = dirichletOU δ c := by
    rw [stationaryCov_lyapunov δ hκ hα, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_neg, dotProduct_smul, smul_eq_mul, dirichletOU_def]; ring
  have hsym_eq : c ⬝ᵥ ((stationaryCov δ κ α * (nonNormalDrift κ α)ᵀ) *ᵥ c) =
      c ⬝ᵥ ((nonNormalDrift κ α * stationaryCov δ κ α) *ᵥ c) := by
    have htr : (nonNormalDrift κ α * stationaryCov δ κ α)ᵀ =
        stationaryCov δ κ α * (nonNormalDrift κ α)ᵀ := by
      rw [Matrix.transpose_mul, (stationaryCov_isSymm δ κ α).eq]
    rw [← htr, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  refine ⟨hlyap, ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, hsym_eq] at hlyap
  linarith

/-- **Discrete VAR(1) exact eigenmode relation (Eq. 67)**:
`exp(Δt • A_κ) *ᵥ v_± = exp(Δt * λ_±) • v_±`. -/
theorem exp_smul_nonNormalDrift_mulVec_eigenvectors {κ : ℝ} (hκ : κ ≠ 0) (α Δt : ℝ) :
    NormedSpace.exp (Δt • nonNormalDrift κ α) *ᵥ rightEigPlus κ =
      Real.exp (Δt * lamPlus α) • rightEigPlus κ ∧
    NormedSpace.exp (Δt • nonNormalDrift κ α) *ᵥ rightEigMinus κ =
      Real.exp (Δt * lamMinus α) • rightEigMinus κ := by
  rw [exp_nonNormalDrift hκ α Δt]
  have h1 : projPlus κ *ᵥ rightEigPlus κ = rightEigPlus κ := by
    rw [projPlus_def, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      (biorthogonal_eigenvectors hκ).1]
    ext i; simp; ring
  have h2 : projMinus κ *ᵥ rightEigPlus κ = 0 := by
    rw [projMinus_def, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      (biorthogonal_eigenvectors hκ).2.2.2]; simp
  have h3 : projPlus κ *ᵥ rightEigMinus κ = 0 := by
    rw [projPlus_def, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      (biorthogonal_eigenvectors hκ).2.2.1]; simp
  have h4 : projMinus κ *ᵥ rightEigMinus κ = rightEigMinus κ := by
    rw [projMinus_def, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      (biorthogonal_eigenvectors hκ).2.1]
    ext i; simp; ring
  exact ⟨by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h1, h2, smul_zero, add_zero],
    by rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, h3, h4, smul_zero, zero_add]⟩

/-- Mean-field observable `r = ![0, 1]` of the 2D OU system (Eq. 51 / Table 1). -/
def meanFieldObs : Fin 2 → ℝ := ![0, 1]

theorem meanFieldObs_def : meanFieldObs = ![0, 1] := by rw [meanFieldObs]

/-- **Exact closed forms for the mean-field observable `r = ![0, 1]` (Eqs. 64--65, Table 1)**. -/
theorem meanField_closed_forms (δ : ℝ) {κ α : ℝ} (hκ : κ ≠ 0) (hα : 1 < α) :
    corrResiduePlus δ κ α meanFieldObs =
      δ * (κ ^ 2 + 2 * α - 1) / (4 * α * (α - 1)) ∧
    corrResidueMinus δ κ α meanFieldObs =
      δ * (2 * α + 1 - κ ^ 2) / (4 * α * (α + 1)) ∧
    varCov (stationaryCov δ κ α) meanFieldObs =
      δ * (κ ^ 2 + 2 * α ^ 2 - 1) / (2 * α * (α ^ 2 - 1)) ∧
    intAutocorrOU δ κ α meanFieldObs =
      δ * (κ ^ 2 + α ^ 2) / (α ^ 2 - 1) ^ 2 ∧
    (0 < δ → tauIntOU δ κ α meanFieldObs =
      2 * α * (κ ^ 2 + α ^ 2) / ((α ^ 2 - 1) * (κ ^ 2 + 2 * α ^ 2 - 1))) ∧
    (δ ≠ 0 → nonNormalityIndexOU δ κ α meanFieldObs =
      (κ ^ 2 + 2 * α ^ 2 - 1) / (2 * α * (α + 1))) := by
  have ha0 : α ≠ 0 := by linarith
  have hap : α + 1 ≠ 0 := by linarith
  have ham : α - 1 ≠ 0 := by linarith
  have ha2 : α ^ 2 - 1 ≠ 0 := by nlinarith
  have hAp : corrResiduePlus δ κ α meanFieldObs =
      δ * (κ ^ 2 + 2 * α - 1) / (4 * α * (α - 1)) := by
    simp only [corrResiduePlus_def, projPlus_def, stationaryCov_def, rightEigPlus_def,
      leftEigPlus_def, meanFieldObs_def, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Matrix.of_apply]
    field_simp [hκ, ha0, ham, hap]; ring
  have hAm : corrResidueMinus δ κ α meanFieldObs =
      δ * (2 * α + 1 - κ ^ 2) / (4 * α * (α + 1)) := by
    simp only [corrResidueMinus_def, projMinus_def, stationaryCov_def, rightEigMinus_def,
      leftEigMinus_def, meanFieldObs_def, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Matrix.of_apply]
    field_simp [hκ, ha0, ham, hap]; ring
  have hVar : varCov (stationaryCov δ κ α) meanFieldObs =
      δ * (κ ^ 2 + 2 * α ^ 2 - 1) / (2 * α * (α ^ 2 - 1)) := by
    simp only [varCov_def, stationaryCov_def, meanFieldObs_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [ha0, ha2]; ring
  have hI : intAutocorrOU δ κ α meanFieldObs = δ * (κ ^ 2 + α ^ 2) / (α ^ 2 - 1) ^ 2 := by
    have hlp : -lamPlus α = α - 1 := by rw [lamPlus_def]; ring
    have hlm : -lamMinus α = α + 1 := by rw [lamMinus_def]; ring
    rw [intAutocorrOU_def, hAp, hAm, hlp, hlm]; field_simp [ha0, ham, hap]; ring
  refine ⟨hAp, hAm, hVar, hI, fun hδ ↦ ?_, fun hδ ↦ ?_⟩
  · have hpos : κ ^ 2 + 2 * α ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg κ]
    rw [tauIntOU_def, hI, hVar]; field_simp [hδ.ne', ha0, ha2, hpos]
  · have hmf : meanFieldObs ≠ 0 := fun h ↦ by
      have := congrFun h 1; simp [meanFieldObs_def] at this
    rw [(nonNormalityIndexOU_eq δ κ α hδ meanFieldObs hmf).2, ← varCov_def, hVar]
    have hdot : meanFieldObs ⬝ᵥ meanFieldObs = 1 := by simp [meanFieldObs_def, dotProduct]
    rw [hdot, mul_one]; field_simp [hδ, ha0, ham, hap]; ring

/-- **Mean-field residue zero, sign change, `τ_int` overshoot & saturation, and `𝒩(r) > 1`**:
for `δ > 0, α > 1, κ ≠ 0`:
`𝒜_-^r = 0 ↔ κ² = 2α + 1`, `𝒜_-^r < 0 ↔ 2α + 1 < κ²`, `(α - 1)⁻¹ < τ_int(r) ↔ 2α + 1 < κ²`,
`τ_int(r) < 2α / (α² - 1)` for all `κ`, and `1 < 𝒩(r) ↔ 2α + 1 < κ²`. -/
theorem meanField_regime_threshold {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    (corrResidueMinus δ κ α meanFieldObs = 0 ↔ κ ^ 2 = 2 * α + 1) ∧
    (corrResidueMinus δ κ α meanFieldObs < 0 ↔ 2 * α + 1 < κ ^ 2) ∧
    ((α - 1)⁻¹ < tauIntOU δ κ α meanFieldObs ↔ 2 * α + 1 < κ ^ 2) ∧
    tauIntOU δ κ α meanFieldObs < 2 * α / (α ^ 2 - 1) ∧
    (1 < nonNormalityIndexOU δ κ α meanFieldObs ↔ 2 * α + 1 < κ ^ 2) := by
  obtain ⟨_, hAm, _, _, hTau, hN⟩ := meanField_closed_forms δ hκ hα
  have hT := hTau hδ; have hN' := hN hδ.ne'
  have hden1 : 0 < 4 * α * (α + 1) := by nlinarith
  have hden2 : 0 < (α ^ 2 - 1) * (κ ^ 2 + 2 * α ^ 2 - 1) :=
    mul_pos (by nlinarith) (by nlinarith [sq_nonneg κ])
  have hden3 : 0 < 2 * α * (α + 1) := by nlinarith
  have hm1 : 0 < α - 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hAm, div_eq_zero_iff, mul_eq_zero]
    simp only [hδ.ne', hden1.ne', false_or, or_false]; constructor <;> intro h <;> linarith
  · rw [hAm, div_neg_iff]; constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact absurd hden1 (not_lt.mpr h2.le)
      · nlinarith
    · intro hlt; right; exact ⟨mul_neg_of_pos_of_neg hδ (by linarith), hden1⟩
  · rw [hT, inv_eq_one_div, div_lt_div_iff₀ hm1 hden2]
    have heq : (α - 1) * (2 * α * (κ ^ 2 + α ^ 2)) - (α ^ 2 - 1) * (κ ^ 2 + 2 * α ^ 2 - 1) =
        (α - 1) ^ 2 * (κ ^ 2 - (2 * α + 1)) := by ring
    rw [← sub_pos, one_mul, mul_comm (2 * α * (κ ^ 2 + α ^ 2)) (α - 1), heq,
      mul_pos_iff_of_pos_left (sq_pos_of_pos hm1), sub_pos]
  · rw [hT, div_lt_div_iff₀ hden2 (by nlinarith)]
    nlinarith [mul_pos (show 0 < 2 * α from by linarith)
      (sq_pos_of_ne_zero (show α ^ 2 - 1 ≠ 0 by nlinarith))]
  · rw [hN', one_lt_div hden3]; constructor <;> intro h <;> linarith

/-- **Blind Kolmogorov mode `ψ_+(x) = ⟨ℓ_+, x⟩` (Eq. 56)**:
`𝒜_-^{ψ_+} = 0` identically for all `κ ≠ 0`, `C_{ψ_+}(t)/C_{ψ_+}(0) = exp(λ_+ t)`,
and `τ_int(ψ_+) = (α - 1)⁻¹` independent of `κ` and `δ`. -/
theorem blindMode_leftEigPlus {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    leftEigPlus κ ᵥ* projMinus κ = 0 ∧
    corrResidueMinus δ κ α (leftEigPlus κ) = 0 ∧
    0 < varCov (stationaryCov δ κ α) (leftEigPlus κ) ∧
    (∀ t : ℝ, autocovOU δ κ α (leftEigPlus κ) t /
      varCov (stationaryCov δ κ α) (leftEigPlus κ) = Real.exp (lamPlus α * t)) ∧
    tauIntOU δ κ α (leftEigPlus κ) = (α - 1)⁻¹ := by
  have hvec : leftEigPlus κ ᵥ* projMinus κ = 0 := by
    ext j; fin_cases j <;>
      simp [leftEigPlus_def, projMinus_def, rightEigMinus_def, leftEigMinus_def, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two] <;> field_simp [hκ] <;> ring
  have hAm0 : corrResidueMinus δ κ α (leftEigPlus κ) = 0 := by
    rw [corrResidueMinus_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec,
      zero_dotProduct]
  have hne : leftEigPlus κ ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [leftEigPlus_def] at this
  have hvar_pos : 0 < varCov (stationaryCov δ κ α) (leftEigPlus κ) := by
    rw [varCov_def]; exact (stationaryCov_posDef hδ hκ hα).dotProduct_mulVec_pos hne
  have hAp : corrResiduePlus δ κ α (leftEigPlus κ) =
      varCov (stationaryCov δ κ α) (leftEigPlus κ) := by
    rw [varCov_stationaryCov_eq_add_corrResidues δ hκ α, hAm0, add_zero]
  refine ⟨hvec, hAm0, hvar_pos, fun t ↦ ?_, ?_⟩
  · rw [autocovOU_eq δ hκ α, hAp, hAm0, zero_mul, add_zero, mul_div_cancel_left₀ _ hvar_pos.ne']
  · rw [tauIntOU_def, intAutocorrOU_def, hAp, hAm0, zero_div, add_zero, lamPlus_def]
    rw [show -(-α + 1) = α - 1 by ring, div_div, mul_comm, ← div_div, div_self hvar_pos.ne',
      one_div]

/-- **Reversible control `κ = 1` (Eq. 66)**:
`A_1` is symmetric, `(α - 1) / (α + 1) ≤ 𝒩(c) ≤ 1` for every `c ≠ 0`, and both extremes
are attained on `v_-` and `v_+`. -/
theorem reversible_control_one {δ α : ℝ} (hδ : 0 < δ) (hα : 1 < α) :
    (nonNormalDrift 1 α).IsSymm ∧
    (∀ c : Fin 2 → ℝ, c ≠ 0 →
      (α - 1) / (α + 1) ≤ nonNormalityIndexOU δ 1 α c ∧ nonNormalityIndexOU δ 1 α c ≤ 1) ∧
    nonNormalityIndexOU δ 1 α (rightEigPlus 1) = 1 ∧
    nonNormalityIndexOU δ 1 α (rightEigMinus 1) = (α - 1) / (α + 1) := by
  have hsym : (nonNormalDrift 1 α).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonNormalDrift_def]
  have hap : α + 1 ≠ 0 := by linarith
  have ham : α - 1 ≠ 0 := by linarith
  have ha2 : α ^ 2 - 1 ≠ 0 := by nlinarith
  have hsq_pos : ∀ c : Fin 2 → ℝ, c ≠ 0 → 0 < c 0 ^ 2 + c 1 ^ 2 := fun c hc ↦ by
    by_contra hle
    have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by linarith [hle, sq_nonneg (c 0), sq_nonneg (c 1)])
    have hc1 : c 1 = 0 := sq_eq_zero_iff.mp (by linarith [hle, sq_nonneg (c 0), sq_nonneg (c 1)])
    exact hc (funext fun i ↦ by rw [Pi.zero_apply]; fin_cases i <;> assumption)
  have hN_formula : ∀ c : Fin 2 → ℝ, c ≠ 0 →
      nonNormalityIndexOU δ 1 α c =
        ((c 0 + c 1) ^ 2 + ((α - 1) / (α + 1)) * (c 0 - c 1) ^ 2) /
          (2 * (c 0 ^ 2 + c 1 ^ 2)) := by
    intro c hc
    have hdot : c ⬝ᵥ c = c 0 ^ 2 + c 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
    have hpos : c 0 ^ 2 + c 1 ^ 2 ≠ 0 := (hsq_pos c hc).ne'
    have hcov : c ⬝ᵥ (stationaryCov δ 1 α *ᵥ c) =
        (δ / (2 * (α ^ 2 - 1))) * ((c 0 + c 1) ^ 2 * (α + 1) + (c 0 - c 1) ^ 2 * (α - 1)) := by
      simp only [stationaryCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        inv_one, one_pow]
      field_simp [show α ≠ 0 by linarith, ha2, hap, ham]; ring
    rw [(nonNormalityIndexOU_eq δ 1 α hδ.ne' c hc).2, hcov, hdot]
    field_simp [hδ.ne', ha2, hap, ham, hpos]; ring
  refine ⟨hsym, fun c hc ↦ ?_, ?_, ?_⟩
  · have hpos := hsq_pos c hc
    have h2pos : 0 < 2 * (c 0 ^ 2 + c 1 ^ 2) := by positivity
    rw [hN_formula c hc, div_le_one h2pos, le_div_iff₀ h2pos]
    have hq : (c 0 + c 1) ^ 2 + (c 0 - c 1) ^ 2 = 2 * (c 0 ^ 2 + c 1 ^ 2) := by ring
    have hrat : (α - 1) / (α + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    constructor
    · have h1 : (α - 1) / (α + 1) * (2 * (c 0 ^ 2 + c 1 ^ 2)) =
          ((α - 1) / (α + 1)) * (c 0 + c 1) ^ 2 + ((α - 1) / (α + 1)) * (c 0 - c 1) ^ 2 := by
        rw [← hq]; ring
      nlinarith [sq_nonneg (c 0 + c 1), mul_le_mul_of_nonneg_right hrat (sq_nonneg (c 0 + c 1))]
    · nlinarith [sq_nonneg (c 0 - c 1), mul_le_mul_of_nonneg_right hrat (sq_nonneg (c 0 - c 1))]
  · rw [hN_formula _ (fun h ↦ by have := congrFun h 0; simp [rightEigPlus_def] at this)]
    simp [rightEigPlus_def]; norm_num
  · rw [hN_formula _ (fun h ↦ by have := congrFun h 0; simp [rightEigMinus_def] at this)]
    simp [rightEigMinus_def]; field_simp [hap]; ring

/-- **Table 1 exact rational identities** (`α = 3/2, δ = 1/2, κ ∈ {1, 3, 10, 30, 100}`). -/
theorem table1_nonnormal_values :
    let δ : ℝ := 1 / 2; let α : ℝ := 3 / 2
    let rowSpec := fun κ c p m v t ↦
      (open scoped Matrix.Norms.L2Operator in ‖eigenBasisMat κ‖ * ‖eigenBasisInv κ‖ = c) ∧
      corrResiduePlus δ κ α meanFieldObs = p ∧ corrResidueMinus δ κ α meanFieldObs = m ∧
      varCov (stationaryCov δ κ α) meanFieldObs = v ∧ tauIntOU δ κ α meanFieldObs = t ∧
      tauIntOU δ κ α (leftEigPlus κ) = 2
    rowSpec 1 1 (1 / 2) (1 / 10) (3 / 5) (26 / 15) ∧
    rowSpec 3 3 (11 / 6) (-1 / 6) (5 / 3) (54 / 25) ∧
    rowSpec 10 10 17 (-16 / 5) (69 / 5) (818 / 345) ∧
    rowSpec 30 30 (451 / 3) (-448 / 15) (1807 / 15) (21654 / 9035) ∧
    rowSpec 100 100 1667 (-1666 / 5) (6669 / 5) (80018 / 33345) ∧
    nonNormalityIndexOU δ 100 α meanFieldObs = 6669 / 5 := by
  intro δ α rowSpec
  have mkRow {κ c p m v t : ℝ} (hκ1 : 1 ≤ κ) (hp : (κ ^ 2 + 2) / 6 = p)
      (hm : (4 - κ ^ 2) / 30 = m) (hv : (2 * κ ^ 2 + 7) / 15 = v)
      (ht : 12 * (4 * κ ^ 2 + 9) / (5 * (4 * κ ^ 2 + 14)) = t) (hc : κ = c) :
      rowSpec κ c p m v t := by
    have hκ : κ ≠ 0 := by linarith
    obtain ⟨hAp, hAm, hVar, _, hTau, _⟩ := meanField_closed_forms δ (α := α) hκ (by norm_num [α])
    have hblind := (blindMode_leftEigPlus (δ := δ) (κ := κ) (α := α) (by norm_num) hκ
      (by norm_num)).2.2.2.2
    refine ⟨by rw [← hc]; exact cond_eigenBasisMat_eq hκ1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAp, ← hp]; norm_num; ring
    · rw [hAm, ← hm]; norm_num; ring
    · rw [hVar, ← hv]; norm_num; ring
    · rw [hTau (by norm_num), ← ht]; dsimp only [α]
      have hd1 : ((3 / 2 : ℝ) ^ 2 - 1) * (κ ^ 2 + 2 * (3 / 2 : ℝ) ^ 2 - 1) ≠ 0 := by
        nlinarith [sq_nonneg κ]
      have hd2 : (5 : ℝ) * (4 * κ ^ 2 + 14) ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2]; ring
    · rw [hblind]; norm_num [α]
  refine ⟨mkRow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl,
    mkRow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl,
    mkRow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl,
    mkRow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl,
    mkRow (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl, ?_⟩
  have hN := (meanField_closed_forms δ (κ := 100) (α := α) (by norm_num) (by norm_num)).2.2.2.2.2
    (by norm_num)
  rw [hN]; norm_num [α]

end LinearObservablesAndResidues

section GeneralKappaRayleighExtremes

private lemma euc2_dotProduct_eq_inner (u v : Fin 2 → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma varCov_eq_eigen_sum {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (c : Fin 2 → ℝ) :
    let hH := hS.isHermitian
    let b := hH.eigenvectorBasis
    let cE := WithLp.toLp 2 c
    varCov S c = ∑ i : Fin 2, hH.eigenvalues i * (b.repr cE i) ^ 2 ∧
      c ⬝ᵥ c = ∑ i : Fin 2, (b.repr cE i) ^ 2 := by
  intro hH b cE
  have hnorm_c : c ⬝ᵥ c = ∑ i : Fin 2, (b.repr cE i) ^ 2 := by
    rw [euc2_dotProduct_eq_inner, ← b.repr.inner_map_map cE cE,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hSeig : ∀ i : Fin 2, Matrix.toEuclideanCLM (𝕜 := ℝ) S (b i) = hH.eigenvalues i • b i := by
    intro i
    apply WithLp.ofLp_injective 2
    change S *ᵥ (b i).ofLp = (hH.eigenvalues i • b i).ofLp
    rw [hH.mulVec_eigenvectorBasis i]
    rfl
  have hc_exp : cE = ∑ i : Fin 2, (b.repr cE).ofLp i • b i := (b.sum_repr cE).symm
  have hvar : varCov S c = ∑ i : Fin 2, hH.eigenvalues i * (b.repr cE i) ^ 2 := by
    rw [varCov_def, ← Matrix.inner_toEuclideanCLM S cE cE]
    conv_lhs => rhs; rw [hc_exp]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hSeig i, smul_smul, inner_smul_right, real_inner_comm,
      OrthonormalBasis.repr_apply_apply]
    ring
  exact ⟨hvar, hnorm_c⟩

/-- **Rayleigh covariance eigenvalue bounds for general `κ`**
(`eq:index_extremes`, TeX lines 1154--1156): `λ_min(Σ_κ) |c|² ≤ cᵀ Σ_κ c ≤ λ_max(Σ_κ) |c|²`. -/
theorem varCov_stationaryCov_eigen_bounds {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    (c : Fin 2 → ℝ) :
    let hH := (stationaryCov_posDef hδ hκ hα).isHermitian
    (Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues) * (c ⬝ᵥ c) ≤
        varCov (stationaryCov δ κ α) c ∧
      varCov (stationaryCov δ κ α) c ≤
        (Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues) * (c ⬝ᵥ c) := by
  intro hH
  obtain ⟨hvar, hnorm⟩ := varCov_eq_eigen_sum (stationaryCov_posDef hδ hκ hα) c
  rw [hvar, hnorm, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ ?_, Finset.sum_le_sum fun i _ ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg _)

/-- **General-`κ` RP non-normality index eigenvalue extrema**
(`eq:index_extremes`, TeX lines 1154--1156): for any `c ≠ 0` (`δ > 0, κ ≠ 0, α > 1`),
`((α - 1) / δ) * λ_min(Σ_κ) ≤ 𝒩(c) ≤ ((α - 1) / δ) * λ_max(Σ_κ)`. -/
theorem nonNormalityIndexOU_eigen_bounds {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α)
    {c : Fin 2 → ℝ} (hc : c ≠ 0) :
    let hH := (stationaryCov_posDef hδ hκ hα).isHermitian
    ((α - 1) / δ) * Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues ≤
        nonNormalityIndexOU δ κ α c ∧
      nonNormalityIndexOU δ κ α c ≤
        ((α - 1) / δ) * Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := by
  intro hH
  obtain ⟨hlo, hhi⟩ := varCov_stationaryCov_eigen_bounds hδ hκ hα c
  have hdir_pos : 0 < dirichletOU δ c := dirichletOU_pos hδ hc
  have hcc_pos : 0 < c ⬝ᵥ c := by
    rw [dirichletOU_def] at hdir_pos
    exact (mul_pos_iff_of_pos_left hδ).mp hdir_pos
  have ha1 : 0 < α - 1 := by linarith
  rw [(nonNormalityIndexOU_eq δ κ α hδ.ne' c hc).2, ← varCov_def]
  constructor
  · rw [le_div_iff₀ (mul_pos hδ hcc_pos)]
    calc ((α - 1) / δ) * Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues * (δ * (c ⬝ᵥ c))
        = (α - 1) * (Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues * (c ⬝ᵥ c)) := by
          field_simp [hδ.ne']
      _ ≤ (α - 1) * varCov (stationaryCov δ κ α) c := mul_le_mul_of_nonneg_left hlo ha1.le
  · rw [div_le_iff₀ (mul_pos hδ hcc_pos)]
    calc (α - 1) * varCov (stationaryCov δ κ α) c
        ≤ (α - 1) * (Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues * (c ⬝ᵥ c)) :=
          mul_le_mul_of_nonneg_left hhi ha1.le
      _ = ((α - 1) / δ) * Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues *
            (δ * (c ⬝ᵥ c)) := by
          field_simp [hδ.ne']

/-- Evaluating `nonNormalityIndexOU` along each `Σ_κ`-eigenvector attains
`((α - 1) / δ) * λ_i(Σ_κ)`. -/
theorem nonNormalityIndexOU_eigenvectorBasis_eq {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0)
    (hα : 1 < α) (i : Fin 2) :
    let hH := (stationaryCov_posDef hδ hκ hα).isHermitian
    let v := (hH.eigenvectorBasis i).ofLp
    v ≠ 0 ∧ nonNormalityIndexOU δ κ α v = ((α - 1) / δ) * hH.eigenvalues i := by
  intro hH v
  let b := hH.eigenvectorBasis
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hb : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [euc2_dotProduct_eq_inner]
    change ⟪b i, b i⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  have hvar : v ⬝ᵥ (stationaryCov δ κ α *ᵥ v) = hH.eigenvalues i := by
    change (b i).ofLp ⬝ᵥ (stationaryCov δ κ α *ᵥ (b i).ofLp) = _
    rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  refine ⟨hv_ne, ?_⟩
  rw [(nonNormalityIndexOU_eq δ κ α hδ.ne' v hv_ne).2, hvar, hv_norm, mul_one]
  field_simp [hδ.ne']

/-- **Exact attainment of the general-`κ` Rayleigh extremes**
(`eq:index_extremes`, TeX lines 1154--1156): there exist nonzero vectors `c_min, c_max` attaining
`min_{c ≠ 0} 𝒩(c) = ((α - 1)/δ) λ_min(Σ_κ)` and `max_{c ≠ 0} 𝒩(c) = ((α - 1)/δ) λ_max(Σ_κ)`. -/
theorem exists_min_max_nonNormalityIndexOU {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) :
    let hH := (stationaryCov_posDef hδ hκ hα).isHermitian
    ∃ c_min c_max : Fin 2 → ℝ, c_min ≠ 0 ∧ c_max ≠ 0 ∧
      nonNormalityIndexOU δ κ α c_min =
        ((α - 1) / δ) * Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues ∧
      nonNormalityIndexOU δ κ α c_max =
        ((α - 1) / δ) * Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues ∧
      (∀ c : Fin 2 → ℝ, c ≠ 0 →
        nonNormalityIndexOU δ κ α c_min ≤ nonNormalityIndexOU δ κ α c ∧
        nonNormalityIndexOU δ κ α c ≤ nonNormalityIndexOU δ κ α c_max) := by
  intro hH
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
  obtain ⟨hmin_ne, hmin_eq⟩ := nonNormalityIndexOU_eigenvectorBasis_eq hδ hκ hα imin
  obtain ⟨hmax_ne, hmax_eq⟩ := nonNormalityIndexOU_eigenvectorBasis_eq hδ hκ hα imax
  have hmin_val : nonNormalityIndexOU δ κ α (hH.eigenvectorBasis imin).ofLp =
      ((α - 1) / δ) * Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues :=
    hmin_eq.trans (by rw [himin])
  have hmax_val : nonNormalityIndexOU δ κ α (hH.eigenvectorBasis imax).ofLp =
      ((α - 1) / δ) * Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues :=
    hmax_eq.trans (by rw [himax])
  refine ⟨_, _, hmin_ne, hmax_ne, hmin_val, hmax_val, fun c hc ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := nonNormalityIndexOU_eigen_bounds hδ hκ hα hc
  exact ⟨hmin_val.symm ▸ hlo, hmax_val.symm ▸ hhi⟩

end GeneralKappaRayleighExtremes

section VAR1OLSEstimator

/-- **VAR(1) population OLS recovery identity (Eq. 67, TeX line 1199)**:
with population lag-1 cross-covariance `Φ Σ_κ` (`Φ = exp(Δt • A_κ)`) and invertible stationary
covariance `Σ_κ`, the least-squares matrix `(Φ Σ_κ) Σ_κ⁻¹` recovers `Φ` identically. -/
theorem var1_ols_population_eq {δ κ α : ℝ} (hδ : 0 < δ) (hκ : κ ≠ 0) (hα : 1 < α) (Δt : ℝ) :
    let Φ := NormedSpace.exp (Δt • nonNormalDrift κ α)
    let S := stationaryCov δ κ α
    (Φ * S) * S⁻¹ = Φ := by
  intro Φ S
  have hunit : IsUnit S.det := (stationaryCov_posDef hδ hκ hα).det_pos.ne'.isUnit
  exact Matrix.mul_nonsing_inv_cancel_right S Φ hunit

/-- **VAR(1) matrix-logarithm recovery & principal-branch gap recovery (Eq. 67, TeX line 1201)**:
for `Φ = exp(Δt • A_κ)` with `Δt ≠ 0`, `Δt⁻¹ • (V_κ diag(log ρ_+, log ρ_-) V_κ⁻¹) = A_κ`
where `ρ_± = exp(Δt λ_±)`, and for `0 < Δt`, `-log ρ_+ / Δt = Δ_RP = α - 1`. In general over `ℂ`,
principal logarithm recovers `ζ` whenever `-π < Δt Im ζ ≤ π`. -/
theorem var1_matrixLog_recovery {κ α Δt : ℝ} (hκ : κ ≠ 0) (hΔt : Δt ≠ 0) :
    let Φ := NormedSpace.exp (Δt • nonNormalDrift κ α)
    let rhoPlus := Real.exp (Δt * lamPlus α)
    let rhoMinus := Real.exp (Δt * lamMinus α)
    Φ = eigenBasisMat κ * Matrix.diagonal ![rhoPlus, rhoMinus] * eigenBasisInv κ ∧
      Δt⁻¹ • (eigenBasisMat κ * Matrix.diagonal ![Real.log rhoPlus, Real.log rhoMinus] *
        eigenBasisInv κ) = nonNormalDrift κ α ∧
      (0 < Δt → -Real.log rhoPlus / Δt = rpGapOU α) ∧
      (∀ ζ : ℂ, 0 < Δt → -Real.pi < Δt * ζ.im → Δt * ζ.im ≤ Real.pi →
        (Δt : ℂ)⁻¹ * Complex.log (Complex.exp ((Δt : ℂ) * ζ)) = ζ) := by
  intro Φ rhoPlus rhoMinus
  have hΦ : Φ = eigenBasisMat κ * Matrix.diagonal ![rhoPlus, rhoMinus] * eigenBasisInv κ := by
    rw [show Φ = NormedSpace.exp (Δt • nonNormalDrift κ α) from rfl, exp_nonNormalDrift hκ α Δt]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [projPlus_def, projMinus_def, rightEigPlus_def, rightEigMinus_def,
        leftEigPlus_def, leftEigMinus_def, eigenBasisMat_def, eigenBasisInv_def,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.of_apply,
        Fin.sum_univ_two, rhoPlus, rhoMinus] <;>
      ring
  have hA : Δt⁻¹ • (eigenBasisMat κ *
      Matrix.diagonal ![Real.log rhoPlus, Real.log rhoMinus] * eigenBasisInv κ) =
      nonNormalDrift κ α := by
    simp only [rhoPlus, rhoMinus, Real.log_exp]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [eigenBasisMat_def, eigenBasisInv_def, nonNormalDrift_def, lamPlus_def, lamMinus_def,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Matrix.of_apply,
        Fin.sum_univ_two] <;>
      field_simp [hκ, hΔt] <;> ring
  refine ⟨hΦ, hA, fun _ ↦ ?_, fun ζ hpos h1 h2 ↦ ?_⟩
  · simp only [rhoPlus, Real.log_exp, lamPlus_def, rpGapOU_def]
    field_simp [hΔt]; ring
  · have him : ((Δt : ℂ) * ζ).im = Δt * ζ.im := by simp [Complex.mul_im]
    rw [Complex.log_exp (him ▸ h1) (him ▸ h2),
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]

end VAR1OLSEstimator

end Papers.arxiv_2609_02614

end
