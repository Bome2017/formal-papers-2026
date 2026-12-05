module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kiruluta, "Filtering Beats Fine
   Tuning: A Bayesian Kalman View of In Context Learning in LLMs", arXiv:2601.06100 (v1),
   https://arxiv.org/abs/2601.06100. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Probability.Filtering.KalmanRecursion

import Mathlib.Analysis.Matrix.Order

/-!
# Linearized Adaptation Parameterization, Information Filter, and Observability Contraction

Formalization of Sections 1, 3, 4.3–4.4, 5, 6.1–6.3, and Appendix C of Andrew J. Kiruluta,
*Filtering Beats Fine-Tuning: A Bayesian Kalman View of In-Context Learning in LLMs*
(`arXiv:2601.06100v1`):

1. Low-rank latent adaptation parameterization $\theta_t = \theta_0 + B x_t$, induced token
   observation operator $H_t = g_t^\top B$, projected Fisher information $B^\top F_t B$,
   and spectral coefficient observation model $y = \sum_{k=1}^K a_k c_k + v$.
2. Information-form (precision) Kalman filter: precision matrices $\Lambda_{t|t} = P_{t|t}^{-1}$
   and $\Lambda_{t+1|t} = P_{t+1|t}^{-1}$, information vectors $\eta_{t|t} = P_{t|t}^{-1}\mu_{t|t}$
   and $\eta_{t+1|t} = P_{t+1|t}^{-1}\mu_{t+1|t}$, additive measurement precision update
   $\Lambda_{t+1|t+1} = \Lambda_{t+1|t} + H_t^\top R_t^{-1} H_t$, and additive information
   vector update $\eta_{t+1|t+1} = \eta_{t+1|t} + H_t^\top R_t^{-1} z_t$.
3. Finite-horizon observability Gramian
   $W_{t,T} = \sum_{k=0}^{T-1} (A^k)^\top H_{t+k}^\top R_{t+k}^{-1} H_{t+k} A^k$,
   and the static-state ($A = I$, $Q = 0$) information accumulation and covariance contraction
   lemmas under $W_{t,T} \succeq \alpha I$.

## Main declarations

- `Papers.arxiv_2601_06100.effectiveParams`,
  `Papers.arxiv_2601_06100.inducedObsMatrix`,
  `Papers.arxiv_2601_06100.projectedFisherInfo`,
  `Papers.arxiv_2601_06100.spectralObservation`,
  `Papers.arxiv_2601_06100.kalmanAdaptationState`,
  `Papers.arxiv_2601_06100.kalmanAdaptationCov`.
- `Papers.arxiv_2601_06100.filteredPrecision`,
  `Papers.arxiv_2601_06100.predictedPrecision`,
  `Papers.arxiv_2601_06100.filteredInfoVec`,
  `Papers.arxiv_2601_06100.predictedInfoVec`,
  `Papers.arxiv_2601_06100.filteredPrecision_succ_eq_add`,
  `Papers.arxiv_2601_06100.filteredInfoVec_succ_eq_add`.
- `Papers.arxiv_2601_06100.finiteHorizonObsGramian`,
  `Papers.arxiv_2601_06100.filteredPrecision_add_gramian_of_identity_noiseless`,
  `Papers.arxiv_2601_06100.information_accumulation_loewner`,
  `Papers.arxiv_2601_06100.covariance_contraction_loewner`.

## Source correspondence

- Section 1 (eq. (1)) & Section 6.1 (eq. (25)): `effectiveParams`.
- Section 1 (eq. (4)), Section 6.2 (eq. (29)), & Figure 1:
  `inducedObsMatrix`.
- Section 6.3 (eqs. (30)–(31)): `projectedFisherInfo`, `posSemidef_projectedFisherInfo`.
- Section 4.3 (eqs. (18)–(20)): `filteredPrecision`, `predictedPrecision`,
  `filteredInfoVec`, `predictedInfoVec`, `filteredPrecision_succ_eq_add`,
  `filteredInfoVec_succ_eq_add`.
- Section 4.4 (eq. (21)): `finiteHorizonObsGramian`,
  `posSemidef_finiteHorizonObsGramian`, `posDef_finiteHorizonObsGramian_of_lower`.
- Section 4.4 Lemma (Information accumulation) & Lemma (Covariance contraction) (eqs. (22)–(24)):
  `filteredPrecision_add_gramian_of_identity_noiseless`, `information_accumulation_loewner`,
  `covariance_contraction_loewner`.
- Section 3 (eq. (6)) & Section 5 Algorithm 1: `kalmanAdaptationState`, `kalmanAdaptationCov`.
- Appendix C (Spectral reasoning models, eqs. (54)–(55)): `spectralObservation`.
-/

@[expose] public section

open Matrix ProbabilityTheory
open scoped MatrixOrder BigOperators

namespace Papers.arxiv_2601_06100

section Parameterization

/-- Effective parameter vector $\theta_t = \theta_0 + B x_t \in \mathbb{R}^D$ induced by a
low-dimensional latent adaptation state $x_t \in \mathbb{R}^d$ and embedding $B \in \mathbb{R}^{D
\times d}$. -/
def effectiveParams {nD nd : Type*} [Fintype nd] (θ₀ : nD → ℝ) (B : Matrix nD nd ℝ)
    (x : nd → ℝ) : nD → ℝ :=
  θ₀ + B *ᵥ x

/-- Definitional unfolding of `effectiveParams`. -/
lemma effectiveParams_def {nD nd : Type*} [Fintype nd] (θ₀ : nD → ℝ) (B : Matrix nD nd ℝ)
    (x : nd → ℝ) : effectiveParams θ₀ B x = θ₀ + B *ᵥ x := rfl

/-- Coordinatewise evaluation of `effectiveParams`. -/
@[simp, grind =]
lemma effectiveParams_apply {nD nd : Type*} [Fintype nd] (θ₀ : nD → ℝ) (B : Matrix nD nd ℝ)
    (x : nd → ℝ) (i : nD) : effectiveParams θ₀ B x i = θ₀ i + (B *ᵥ x) i := rfl

/-- Zero latent state recovers the frozen pretrained backbone parameters $\theta_0$. -/
@[simp]
lemma effectiveParams_zero {nD nd : Type*} [Fintype nd] (θ₀ : nD → ℝ) (B : Matrix nD nd ℝ) :
    effectiveParams θ₀ B 0 = θ₀ := by
  ext i; simp

/-- Projected scalar observation operator $H_t = g_t^\top B \in \mathbb{R}^{1 \times d}$ obtained
by restricting a parameter-space gradient $g_t \in \mathbb{R}^D$ along the subspace $B$. -/
def inducedObsMatrix {nD nd : Type*} [Fintype nD] (g : nD → ℝ) (B : Matrix nD nd ℝ) :
    Matrix Unit nd ℝ :=
  Matrix.of fun _ j ↦ ∑ i : nD, g i * B i j

/-- Definitional unfolding of `inducedObsMatrix`. -/
lemma inducedObsMatrix_def {nD nd : Type*} [Fintype nD] (g : nD → ℝ) (B : Matrix nD nd ℝ) :
    inducedObsMatrix g B = Matrix.of fun _ j ↦ ∑ i : nD, g i * B i j := rfl

/-- Entry `((), j)` of `inducedObsMatrix g B`. -/
@[simp, grind =]
lemma inducedObsMatrix_apply {nD nd : Type*} [Fintype nD] (g : nD → ℝ) (B : Matrix nD nd ℝ)
    (u : Unit) (j : nd) : inducedObsMatrix g B u j = ∑ i : nD, g i * B i j := rfl

/-- Action of `inducedObsMatrix g B` on a latent adaptation vector $x \in \mathbb{R}^d$ equals
the directional derivative $g \cdot (B x)$. -/
theorem inducedObsMatrix_mulVec {nD nd : Type*} [Fintype nD] [Fintype nd] (g : nD → ℝ)
    (B : Matrix nD nd ℝ) (x : nd → ℝ) :
    inducedObsMatrix g B *ᵥ x = fun _ ↦ g ⬝ᵥ (B *ᵥ x) := by
  ext u
  simp only [Matrix.mulVec, dotProduct, inducedObsMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Projected Fisher information matrix $B^\top F_t B \in \mathbb{R}^{d \times d}$ along the
low-dimensional adaptation subspace $B$. -/
def projectedFisherInfo {nD nd : Type*} [Fintype nD] (B : Matrix nD nd ℝ)
    (F : Matrix nD nD ℝ) : Matrix nd nd ℝ :=
  Bᵀ * F * B

/-- Definitional unfolding of `projectedFisherInfo`. -/
lemma projectedFisherInfo_def {nD nd : Type*} [Fintype nD] (B : Matrix nD nd ℝ)
    (F : Matrix nD nD ℝ) : projectedFisherInfo B F = Bᵀ * F * B := rfl

/-- Entry `(i, j)` of `projectedFisherInfo B F`. -/
@[simp, grind =]
lemma projectedFisherInfo_apply {nD nd : Type*} [Fintype nD] (B : Matrix nD nd ℝ)
    (F : Matrix nD nD ℝ) (i j : nd) : projectedFisherInfo B F i j = (Bᵀ * F * B) i j := rfl

/-- Projected Fisher information $B^\top F B$ is positive semidefinite whenever $F \succeq 0$. -/
theorem posSemidef_projectedFisherInfo {nD nd : Type*} [Fintype nD] [Finite nd]
    (B : Matrix nD nd ℝ) {F : Matrix nD nD ℝ} (hF : F.PosSemidef) :
    (projectedFisherInfo B F).PosSemidef := by
  rw [projectedFisherInfo_def, ← conjTranspose_eq_transpose_of_trivial]
  exact hF.conjTranspose_mul_mul_same B

/-- Rank-one gradient outer product matches $(g^\top B)^\top (g^\top B)$ under
`inducedObsMatrix`. -/
theorem transpose_inducedObsMatrix_mul_self {nD nd : Type*} [Fintype nD]
    (g : nD → ℝ) (B : Matrix nD nd ℝ) :
    (inducedObsMatrix g B)ᵀ * inducedObsMatrix g B =
      projectedFisherInfo B (Matrix.of fun i j ↦ g i * g j) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, inducedObsMatrix_apply, Fintype.univ_punit,
    Finset.sum_singleton, projectedFisherInfo_apply, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Spectral reasoning observation $y = \sum_{k} a_k c_k + v$ for spectral modulation coefficients
$a$, signal spectrum $c$, and observation noise $v$. -/
def spectralObservation {nK : Type*} [Fintype nK] (a c : nK → ℝ) (v : ℝ) : ℝ :=
  a ⬝ᵥ c + v

/-- Definitional unfolding of `spectralObservation`. -/
lemma spectralObservation_def {nK : Type*} [Fintype nK] (a c : nK → ℝ) (v : ℝ) :
    spectralObservation a c v = a ⬝ᵥ c + v := rfl

/-- Specialization of `filteredCov` to a random-walk latent state ($F_k = I$, $G_k = I$) with
constant process noise covariance $Q$. -/
noncomputable def kalmanAdaptationCov {nd nz : Type*} [Fintype nd] [Fintype nz]
    [DecidableEq nd] [DecidableEq nz]
    (P₀ Q : Matrix nd nd ℝ) (H : ℕ → Matrix nz nd ℝ) (R : ℕ → Matrix nz nz ℝ) :
    ℕ → Matrix nd nd ℝ :=
  filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Q) H R

/-- Definitional unfolding of `kalmanAdaptationCov`. -/
lemma kalmanAdaptationCov_def {nd nz : Type*} [Fintype nd] [Fintype nz]
    [DecidableEq nd] [DecidableEq nz]
    (P₀ Q : Matrix nd nd ℝ) (H : ℕ → Matrix nz nd ℝ) (R : ℕ → Matrix nz nz ℝ) :
    kalmanAdaptationCov P₀ Q H R =
      filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Q) H R := rfl

/-- Specialization of `filteredState` to a zero-drift random-walk latent state ($F_k = I$,
$G_k = I$, $u_k = 0$) with constant process noise covariance $Q$. -/
noncomputable def kalmanAdaptationState {nd nz : Type*} [Fintype nd] [Fintype nz]
    [DecidableEq nd] [DecidableEq nz]
    (α₀ : nd → ℝ) (P₀ Q : Matrix nd nd ℝ) (H : ℕ → Matrix nz nd ℝ) (R : ℕ → Matrix nz nz ℝ)
    (z : ℕ → nz → ℝ) : ℕ → nd → ℝ :=
  filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nd nd ℝ)) (fun _ ↦ 0)
    (fun _ ↦ 1) (fun _ ↦ Q) H R z

/-- Definitional unfolding of `kalmanAdaptationState`. -/
lemma kalmanAdaptationState_def {nd nz : Type*} [Fintype nd] [Fintype nz]
    [DecidableEq nd] [DecidableEq nz]
    (α₀ : nd → ℝ) (P₀ Q : Matrix nd nd ℝ) (H : ℕ → Matrix nz nd ℝ) (R : ℕ → Matrix nz nz ℝ)
    (z : ℕ → nz → ℝ) :
    kalmanAdaptationState α₀ P₀ Q H R z =
      filteredState α₀ P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nd nd ℝ)) (fun _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ Q) H R z := rfl

end Parameterization

section InformationForm

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- Filtered information (precision) matrix $\Lambda_{k|k} = P_{k|k}^{-1}$. -/
noncomputable def filteredPrecision (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  (filteredCov P₀ F G Θ H R k)⁻¹

/-- Definitional unfolding of `filteredPrecision`. -/
lemma filteredPrecision_def (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) :
    filteredPrecision P₀ F G Θ H R k = (filteredCov P₀ F G Θ H R k)⁻¹ := rfl

/-- Predicted information (precision) matrix $\Lambda_{k+1|k} = P_{k+1|k}^{-1}$. -/
noncomputable def predictedPrecision (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) : Matrix nx nx ℝ :=
  (predictedCov P₀ F G Θ H R k)⁻¹

/-- Definitional unfolding of `predictedPrecision`. -/
lemma predictedPrecision_def (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (k : ℕ) :
    predictedPrecision P₀ F G Θ H R k = (predictedCov P₀ F G Θ H R k)⁻¹ := rfl

/-- Filtered information vector $\eta_{k|k} = \Lambda_{k|k} \hat{x}_{k|k}$. -/
noncomputable def filteredInfoVec (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (k : ℕ) : nx → ℝ :=
  filteredPrecision P₀ F G Θ H R k *ᵥ filteredState m₀ P₀ F B u G Θ H R z k

/-- Definitional unfolding of `filteredInfoVec`. -/
lemma filteredInfoVec_def (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    filteredInfoVec m₀ P₀ F B u G Θ H R z k =
      filteredPrecision P₀ F G Θ H R k *ᵥ filteredState m₀ P₀ F B u G Θ H R z k := rfl

/-- Predicted information vector $\eta_{k+1|k} = \Lambda_{k+1|k} \hat{x}_{k+1|k}$. -/
noncomputable def predictedInfoVec (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (k : ℕ) : nx → ℝ :=
  predictedPrecision P₀ F G Θ H R k *ᵥ predictedState m₀ P₀ F B u G Θ H R z k

/-- Definitional unfolding of `predictedInfoVec`. -/
lemma predictedInfoVec_def (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (z : ℕ → nz → ℝ) (k : ℕ) :
    predictedInfoVec m₀ P₀ F B u G Θ H R z k =
      predictedPrecision P₀ F G Θ H R k *ᵥ predictedState m₀ P₀ F B u G Θ H R z k := rfl

/-- Information-form precision measurement update:
$\Lambda_{k+1|k+1} = \Lambda_{k+1|k} + H_k^\top R_k^{-1} H_k$. -/
theorem filteredPrecision_succ_eq_add {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ} {H : ℕ → Matrix nz nx ℝ}
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) {k : ℕ}
    (hPpred : (predictedCov P₀ F G Θ H R k).PosDef) :
    filteredPrecision P₀ F G Θ H R (k + 1) =
      predictedPrecision P₀ F G Θ H R k + (H k)ᵀ * (R k)⁻¹ * H k := by
  rw [filteredPrecision_def, filteredCov_succ,
    inv_kalmanMeasUpdateCov_eq_precision (H k) hPpred (hCov.2.2 k), predictedPrecision_def]

/-- Information-form vector measurement update:
$\eta_{k+1|k+1} = \eta_{k+1|k} + H_k^\top R_k^{-1} z_k$. -/
theorem filteredInfoVec_succ_eq_add (m₀ : nx → ℝ) {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) {G : ℕ → Matrix nx nw ℝ}
    {Θ : ℕ → Matrix nw nw ℝ} {H : ℕ → Matrix nz nx ℝ} {R : ℕ → Matrix nz nz ℝ}
    (z : ℕ → nz → ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Θ R) {k : ℕ}
    (hPpred : (predictedCov P₀ F G Θ H R k).PosDef) :
    filteredInfoVec m₀ P₀ F B u G Θ H R z (k + 1) =
      predictedInfoVec m₀ P₀ F B u G Θ H R z k + ((H k)ᵀ * (R k)⁻¹) *ᵥ z k := by
  set Psucc := filteredCov P₀ F G Θ H R (k + 1)
  have hPsucc : Psucc.PosDef := posDef_filteredCov_succ_of_posDef_predictedCov hCov hPpred
  have hPsuccInv : Psucc⁻¹ * Psucc = 1 :=
    Matrix.nonsing_inv_mul Psucc ((Matrix.isUnit_iff_isUnit_det _).mp hPsucc.isUnit)
  have hK := seqKalmanGain_eq_filteredCov_succ_mul_inv (P₀ := P₀) F G H hCov k
  rw [filteredInfoVec_def, filteredPrecision_def, filteredState_succ, seqInnovation_apply,
    mulVec_add, mulVec_mulVec, hK,
    ← Matrix.mul_assoc Psucc⁻¹ (Psucc * (H k)ᵀ) (R k)⁻¹,
    ← Matrix.mul_assoc Psucc⁻¹ Psucc (H k)ᵀ, hPsuccInv, Matrix.one_mul,
    mulVec_sub, mulVec_mulVec]
  rw [← add_sub_assoc, add_comm ((filteredCov P₀ F G Θ H R (k + 1))⁻¹ *ᵥ _),
    add_sub_assoc, ← sub_mulVec, ← filteredPrecision_def,
    filteredPrecision_succ_eq_add hCov hPpred, add_sub_cancel_right,
    predictedInfoVec_def, add_comm]

end InformationForm

section GramianAndContraction

variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Finite-horizon observability Gramian over window $[t, t + T - 1]$:
$$W_{t,T} = \sum_{k=0}^{T-1} (A^k)^\top H_{t+k}^\top R_{t+k}^{-1} H_{t+k} A^k.$$ -/
noncomputable def finiteHorizonObsGramian (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (t T : ℕ) : Matrix nx nx ℝ :=
  ∑ k ∈ Finset.range T, (A ^ k)ᵀ * (H (t + k))ᵀ * (R (t + k))⁻¹ * H (t + k) * (A ^ k)

/-- Definitional unfolding of `finiteHorizonObsGramian`. -/
lemma finiteHorizonObsGramian_def (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (t T : ℕ) :
    finiteHorizonObsGramian A H R t T =
      ∑ k ∈ Finset.range T,
        (A ^ k)ᵀ * (H (t + k))ᵀ * (R (t + k))⁻¹ * H (t + k) * (A ^ k) := rfl

/-- Zero-horizon observability Gramian vanishes. -/
@[simp]
lemma finiteHorizonObsGramian_zero (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (t : ℕ) :
    finiteHorizonObsGramian A H R t 0 = 0 := by
  simp [finiteHorizonObsGramian_def]

/-- Window step expansion for `finiteHorizonObsGramian`. -/
lemma finiteHorizonObsGramian_succ (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (t T : ℕ) :
    finiteHorizonObsGramian A H R t (T + 1) =
      finiteHorizonObsGramian A H R t T +
        (A ^ T)ᵀ * (H (t + T))ᵀ * (R (t + T))⁻¹ * H (t + T) * (A ^ T) := by
  simp [finiteHorizonObsGramian_def, Finset.sum_range_succ]

/-- Every term of `finiteHorizonObsGramian` is positive semidefinite when $R_k \succ 0$. -/
theorem posSemidef_finiteHorizonObsGramian (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef) (t T : ℕ) :
    (finiteHorizonObsGramian A H R t T).PosSemidef := by
  rw [finiteHorizonObsGramian_def]
  refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun k _ ↦ ?_
  have hM : (H (t + k) * A ^ k)ᴴ * (R (t + k))⁻¹ * (H (t + k) * A ^ k) =
      (A ^ k)ᵀ * (H (t + k))ᵀ * (R (t + k))⁻¹ * H (t + k) * (A ^ k) := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hM]
  exact (hR (t + k)).inv.posSemidef.conjTranspose_mul_mul_same _

/-- Uniform observability $W_{t,T} \succeq \alpha I$ with $\alpha > 0$ implies $W_{t,T} \succ 0$. -/
theorem posDef_finiteHorizonObsGramian_of_lower (A : Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) {t T : ℕ} {α : ℝ} (hα : 0 < α)
    (hobs : α • (1 : Matrix nx nx ℝ) ≤ finiteHorizonObsGramian A H R t T) :
    (finiteHorizonObsGramian A H R t T).PosDef := by
  have hαI : (α • (1 : Matrix nx nx ℝ)).PosDef := Matrix.PosDef.one.smul hα
  simpa only [add_sub_cancel] using hαI.add_posSemidef (Matrix.le_iff.mp hobs)

/-- For a static latent state ($A = 1$, $Q = 0$) with $P_0 \succ 0$ and $R_k \succ 0$,
`filteredCov` remains strictly positive definite at every step $k$. -/
theorem posDef_filteredCov_of_identity_noiseless {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef) (k : ℕ) :
    (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k).PosDef := by
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ)) R :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hR⟩
  induction k with
  | zero => simpa using hP₀
  | succ k ih =>
    have hpred :
        predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k =
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R k := by
      simp [predictedCov_apply, kalmanTimeUpdateCov_def]
    refine posDef_filteredCov_succ_of_posDef_predictedCov hCov ?_
    rwa [hpred]

/-- Exact additive precision identity for a static latent state ($A = 1$, $Q = 0$):
$$\Lambda_{t+T} = \Lambda_t + W_{t,T}.$$ -/
theorem filteredPrecision_add_gramian_of_identity_noiseless {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef) (t T : ℕ) :
    filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T) =
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t +
        finiteHorizonObsGramian 1 H R t T := by
  have hCov : IsWellPosedStateSpaceCov P₀ (fun _ ↦ (0 : Matrix nx nx ℝ)) R :=
    ⟨hP₀.posSemidef, fun _ ↦ PosSemidef.zero, hR⟩
  induction T with
  | zero => simp
  | succ T ih =>
    have hpred :
        predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T) =
          filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T) := by
      simp [predictedCov_apply, kalmanTimeUpdateCov_def]
    have hpredPos : (predictedCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
        (fun _ ↦ 0) H R (t + T)).PosDef := by
      rw [hpred]; exact posDef_filteredCov_of_identity_noiseless hP₀ H hR (t + T)
    have hpredPrec : predictedPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
        (fun _ ↦ 0) H R (t + T) =
          filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ))
            (fun _ ↦ 0) H R (t + T) := by
      rw [predictedPrecision_def, filteredPrecision_def, hpred]
    rw [← Nat.add_assoc, filteredPrecision_succ_eq_add hCov hpredPos, hpredPrec, ih,
      finiteHorizonObsGramian_succ, one_pow, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      add_assoc]

/-- Information accumulation in the static noiseless regime ($A = 1$, $Q = 0$): whenever
$W_{t,T} \succeq \alpha I$, precision grows by at least $\alpha I$:
$$\Lambda_{t+T} \succeq \Lambda_t + \alpha I.$$ -/
theorem information_accumulation_loewner {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef)
    {t T : ℕ} {α : ℝ} (hobs : α • (1 : Matrix nx nx ℝ) ≤ finiteHorizonObsGramian 1 H R t T) :
    filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t +
        α • (1 : Matrix nx nx ℝ) ≤
      filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T) := by
  rw [filteredPrecision_add_gramian_of_identity_noiseless hP₀ H hR t T]
  exact add_le_add_right hobs _

/-- Covariance contraction in the static noiseless regime ($A = 1$, $Q = 0$): under uniform
finite-horizon observability $W_{t,T} \succeq \alpha I$ with $\alpha \ge 0$,
$$P_{t+T} \preccurlyeq (\Lambda_t + \alpha I)^{-1}.$$ -/
theorem covariance_contraction_loewner {P₀ : Matrix nx nx ℝ} (hP₀ : P₀.PosDef)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (hR : ∀ k, (R k).PosDef)
    {t T : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hobs : α • (1 : Matrix nx nx ℝ) ≤ finiteHorizonObsGramian 1 H R t T) :
    filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T) ≤
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t +
        α • (1 : Matrix nx nx ℝ))⁻¹ := by
  have hPt :
      (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t).PosDef :=
    posDef_filteredCov_of_identity_noiseless hP₀ H hR t
  have hPtT :
      (filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T)).PosDef :=
    posDef_filteredCov_of_identity_noiseless hP₀ H hR (t + T)
  have hLowerPos :
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t +
        α • (1 : Matrix nx nx ℝ)).PosDef := by
    rw [filteredPrecision_def]
    exact hPt.inv.add_posSemidef (Matrix.PosSemidef.one.smul hα)
  have hInv :
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T))⁻¹ ≤
        (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R t +
          α • (1 : Matrix nx nx ℝ))⁻¹ :=
    hLowerPos.inv_le_inv (information_accumulation_loewner hP₀ H hR hobs)
  have hInvCancel :
      (filteredPrecision P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T))⁻¹ =
        filteredCov P₀ (fun _ ↦ 1) (fun _ ↦ (0 : Matrix nx nx ℝ)) (fun _ ↦ 0) H R (t + T) := by
    rw [filteredPrecision_def]
    exact nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPtT.isUnit)
  rwa [hInvCancel] at hInv

end GramianAndContraction

end Papers.arxiv_2601_06100
