module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Nayak, Julia White, Urchade
   Zaratiana, Kelton Zhang, Henrijs Princis, Dhruv Atreja, Henry Fawcett, Matthew Thomas, George
   Hurn-Maloney, Ash Lewis, "Correcting Stochastic Update Bias in Preconditioned Language Model
   Optimizers", arXiv:2605.20756 (v1), https://arxiv.org/abs/2605.20756v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2605_20756.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bias-Corrected Preconditioned Optimizer Instantiations

Formalization of Algorithm 1, Section 4, and Appendices A & D of
`arXiv:2605.20756v1` (*Correcting Stochastic Update Bias in Preconditioned Language Model
Optimizers*, in Lean 4 with standard Lean axioms):

1. Generic bias-corrected preconditioned steps (`bcPrecondDiagStep`, `bcPrecondMatStep`) and
   nonnegativity / spectral-clipping PSD invariants.
2. Global L2/Frobenius norm clipping (`clipNorm`, `clipL2Norm`, `clipFrobeniusNorm`) and
   decoupled weight decay (`decoupledWeightDecayStep`).
3. Corrected AdamW: four-way ablations (`adamW_std`,
   `adamW_cf`, `adamW_inv`, `adamW_full`), denominator positivity, leave-one-out fold equivalence
   (`looFoldGrad_eq_looMicrobatchMean`), mean preservation (`microbatchMean_looFoldGrad`), and
   `adamW_loo` / `adamW_looJensen` with sign-preserving clamp (`clampSameSign`).
4. Corrected Sophia-G: scalar interval clipping
   (`clipInterval`), exact clip-sign identity, lazy `K`-step curvature schedule, denominator
   positivity/monotonicity, and four-way ablations.
5. Corrected Shampoo: PSD/PosDef invariants of left/right
   statistics under EMA and cumulative AdaGrad updates, `α = 1/4` second-derivative curvature
   identity, spectral clamping bounds, and four-way ablations.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2605_20756

/-! ### 1. Generic Bias-Corrected Steps (Algorithm 1) and Spectral Invariants -/

section AlgorithmOne

/-- Generic diagonal bias-corrected preconditioned step from independent numerator batch `A`
and denominator microbatches `P_B`. -/
def bcPrecondDiagStep {α ι κ : Type*} [Fintype ι] (theta : κ → ℝ) (eta lam : ℝ)
    (A : Finset α) (g : α → κ → ℝ) (P_B : ι → κ → ℝ) : κ → ℝ :=
  theta - eta • diagPrecondUpdate (diagCorrectedInvVec lam P_B) (batchAvg A g)

/-- Coordinatewise evaluation of `bcPrecondDiagStep`. -/
@[simp, grind =]
theorem bcPrecondDiagStep_apply {α ι κ : Type*} [Fintype ι] (theta : κ → ℝ) (eta lam : ℝ)
    (A : Finset α) (g : α → κ → ℝ) (P_B : ι → κ → ℝ) (k : κ) :
    bcPrecondDiagStep theta eta lam A g P_B k =
      theta k - eta * (diagCorrectedInvVec lam P_B k * batchAvg A g k) := by
  rw [bcPrecondDiagStep]; simp [diagPrecondUpdate_apply]

/-- Every coordinate of the clipped diagonal corrected inverse preconditioner is nonnegative. -/
theorem diagCorrectedInvVec_nonneg (lam : ℝ) {ι κ : Type*} [Fintype ι] (P_B : ι → κ → ℝ)
    (k : κ) : 0 ≤ diagCorrectedInvVec lam P_B k := by
  rw [diagCorrectedInvVec_apply]; exact diagCorrectedInvClipped_nonneg lam _

/-- The microbatch mean of symmetric real matrices is symmetric. -/
theorem microbatchMean_isSymm {ι d : Type*} [Fintype ι] {P : ι → Matrix d d ℝ}
    (hP : ∀ j : ι, (P j).IsSymm) : (microbatchMean P).IsSymm := by
  rw [microbatchMean_apply, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hP j).eq

/-- Generic matrix bias-corrected inverse-root step on `d → ℝ`. -/
def bcPrecondMatStep {α ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (theta : d → ℝ) (eta alpha lam0 : ℝ) (dMax : Option ℝ) (A : Finset α) (g : α → d → ℝ)
    {P_B : ι → Matrix d d ℝ} (hPbar : (microbatchMean P_B).IsSymm) : d → ℝ :=
  theta - eta • matrixPrecondUpdate (matrixCorrectedInvRoot alpha lam0 dMax hPbar) (batchAvg A g)

/-- Coordinatewise evaluation of `bcPrecondMatStep`. -/
@[simp, grind =]
theorem bcPrecondMatStep_apply {α ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (theta : d → ℝ) (eta alpha lam0 : ℝ) (dMax : Option ℝ) (A : Finset α) (g : α → d → ℝ)
    {P_B : ι → Matrix d d ℝ} (hPbar : (microbatchMean P_B).IsSymm) (k : d) :
    bcPrecondMatStep theta eta alpha lam0 dMax A g hPbar k =
      theta k - eta * (matrixCorrectedInvRoot alpha lam0 dMax hPbar *ᵥ batchAvg A g) k := by
  rw [bcPrecondMatStep]; simp [matrixPrecondUpdate_apply]

/-- Spectral clipping `clipSpectrum dMax x` is nonnegative when any upper cap is nonnegative. -/
theorem clipSpectrum_nonneg {dMax : Option ℝ} (hdMax : ∀ M ∈ dMax, 0 ≤ M) (x : ℝ) :
    0 ≤ clipSpectrum dMax x := by
  cases dMax with
  | none => rw [clipSpectrum_none]; exact le_max_left 0 x
  | some M => rw [clipSpectrum_some]; exact le_min (hdMax M rfl) (le_max_left 0 x)

/-- Capped spectral clipping satisfies `0 ≤ clipSpectrum (some M) x ≤ M` whenever `0 ≤ M`. -/
theorem clipSpectrum_some_bounds {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    0 ≤ clipSpectrum (some M) x ∧ clipSpectrum (some M) x ≤ M := by
  rw [clipSpectrum_some]; exact ⟨le_min hM (le_max_left 0 x), min_le_left M _⟩

/-- The bias-corrected matrix inverse-root preconditioner is positive semidefinite whenever
any spectral cap `dMax` is nonnegative. -/
theorem matrixCorrectedInvRoot_posSemidef (alpha lam0 : ℝ) {dMax : Option ℝ}
    (hdMax : ∀ M ∈ dMax, 0 ≤ M) {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) :
    (matrixCorrectedInvRoot alpha lam0 dMax hPbar).PosSemidef := by
  rw [matrixCorrectedInvRoot_def]; dsimp only
  set Q : Matrix d d ℝ := ↑(Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvectorUnitary
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal fun k ↦ clipSpectrum_nonneg hdMax _).mul_mul_conjTranspose_same Q

/-- With `0 ≤ dMax`, `matrixCorrectedInvRoot` is symmetric, positive semidefinite, and
spectrally bounded above by `dMax • I`. -/
theorem matrixCorrectedInvRoot_some_posSemidef_and_le (alpha lam0 : ℝ) {dMax : ℝ}
    (hdMax : 0 ≤ dMax) {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) :
    (matrixCorrectedInvRoot alpha lam0 (some dMax) hPbar).IsSymm ∧
      (matrixCorrectedInvRoot alpha lam0 (some dMax) hPbar).PosSemidef ∧
      (dMax • (1 : Matrix d d ℝ) -
        matrixCorrectedInvRoot alpha lam0 (some dMax) hPbar).PosSemidef := by
  refine ⟨matrixCorrectedInvRoot_isSymm alpha lam0 (some dMax) hPbar,
    matrixCorrectedInvRoot_posSemidef alpha lam0 (fun _ h ↦ Option.some.inj h ▸ hdMax) hPbar, ?_⟩
  rw [matrixCorrectedInvRoot_def]; dsimp only
  set hH := Matrix.isHermitian_iff_isSymm.mpr hPbar
  set Q : Matrix d d ℝ := ↑hH.eigenvectorUnitary
  set dVec : d → ℝ := fun k ↦ clipSpectrum (some dMax) (matrixInvRootEig alpha lam0 hPbar k)
  have hQQt : Q * Qᵀ = 1 := by
    simpa only [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hdiag : Matrix.diagonal (fun _ : d ↦ dMax) = dMax • (1 : Matrix d d ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiff : dMax • (1 : Matrix d d ℝ) - Q * Matrix.diagonal dVec * Qᵀ =
      Q * Matrix.diagonal (fun k ↦ dMax - dVec k) * Qᵀ := by
    calc dMax • (1 : Matrix d d ℝ) - Q * Matrix.diagonal dVec * Qᵀ
        = Q * (dMax • (1 : Matrix d d ℝ)) * Qᵀ - Q * Matrix.diagonal dVec * Qᵀ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
      _ = Q * (Matrix.diagonal (fun _ : d ↦ dMax) - Matrix.diagonal dVec) * Qᵀ := by
          rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
      _ = Q * Matrix.diagonal (fun k ↦ dMax - dVec k) * Qᵀ := by rw [← Matrix.diagonal_sub]
  rw [hdiff]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal fun k ↦ sub_nonneg.mpr
      (clipSpectrum_some_bounds hdMax _).2).mul_mul_conjTranspose_same Q

end AlgorithmOne

/-! ### 2. Global Norm Clipping and Decoupled Weight Decay -/

section ClippingAndWeightDecay

/-- Global norm clipping `u ↦ min 1 (c / ‖u‖) • u` on any real seminormed space. -/
def clipNorm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) (u : E) : E :=
  min 1 (c / ‖u‖) • u

/-- Clipping to threshold `c ≥ 0` bounds the norm by `c` and never increases `‖u‖`. -/
theorem norm_clipNorm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 ≤ c) (u : E) : ‖clipNorm c u‖ ≤ c ∧ ‖clipNorm c u‖ ≤ ‖u‖ := by
  rw [clipNorm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (le_min zero_le_one (div_nonneg hc (norm_nonneg u)))]
  refine ⟨?_, (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg u)).trans_eq (one_mul _)⟩
  by_cases hu : ‖u‖ = 0
  · simp [hu, hc]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg u)).trans_eq
      (div_mul_cancel₀ c hu)

/-- Vectors already inside the norm ball `‖u‖ ≤ c` are fixed by `clipNorm c`. -/
theorem clipNorm_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} {u : E}
    (hu : ‖u‖ ≤ c) : clipNorm c u = u := by
  rw [clipNorm]
  by_cases h0 : u = 0
  · subst h0; simp
  · rw [min_eq_left ((one_le_div (norm_pos_iff.mpr h0)).mpr hu), one_smul]

/-- Global L2 norm clipping on `EuclideanSpace ℝ κ`. -/
def clipL2Norm {κ : Type*} [Fintype κ] (c : ℝ) (u : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ := clipNorm c u

/-- L2 norm bound `‖clipL2Norm c u‖ ≤ c` (`0 ≤ c`) and identity on `‖u‖ ≤ c`. -/
theorem clipL2Norm_bounds {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ κ) : ‖clipL2Norm c u‖ ≤ c ∧ (‖u‖ ≤ c → clipL2Norm c u = u) :=
  ⟨(norm_clipNorm_le hc u).1, clipNorm_eq_self⟩

/-- Global L2 norm clipping acting directly on coordinate vectors `κ → ℝ`. -/
def clipL2NormFun {κ : Type*} [Fintype κ] (c : ℝ) (u : κ → ℝ) : κ → ℝ :=
  (clipL2Norm c (WithLp.toLp 2 u)).ofLp

/-- L2 norm bound `‖WithLp.toLp 2 (clipL2NormFun c u)‖ ≤ c` (`0 ≤ c`) and identity on the ball. -/
theorem clipL2NormFun_bounds {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 ≤ c) (u : κ → ℝ) :
    ‖WithLp.toLp 2 (clipL2NormFun c u)‖ ≤ c ∧
      (‖WithLp.toLp 2 u‖ ≤ c → clipL2NormFun c u = u) := by
  refine ⟨?_, fun hu ↦ ?_⟩
  · rw [clipL2NormFun, WithLp.toLp_ofLp]; exact (clipL2Norm_bounds hc (WithLp.toLp 2 u)).1
  · rw [clipL2NormFun, (clipL2Norm_bounds hc (WithLp.toLp 2 u)).2 hu]

/-- Global Frobenius norm clipping on `Matrix d₁ d₂ ℝ`. -/
def clipFrobeniusNorm {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (c : ℝ)
    (U : Matrix d₁ d₂ ℝ) : Matrix d₁ d₂ ℝ :=
  open scoped Matrix.Norms.Frobenius in clipNorm c U

/-- Frobenius norm bound `‖clipFrobeniusNorm c U‖_F ≤ c` (`0 ≤ c`) and identity on the ball. -/
theorem clipFrobeniusNorm_bounds {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] {c : ℝ}
    (hc : 0 ≤ c) (U : Matrix d₁ d₂ ℝ) :
    open scoped Matrix.Norms.Frobenius in
      ‖clipFrobeniusNorm c U‖ ≤ c ∧ (‖U‖ ≤ c → clipFrobeniusNorm c U = U) := by
  open scoped Matrix.Norms.Frobenius in exact ⟨(norm_clipNorm_le hc U).1, clipNorm_eq_self⟩

/-- Decoupled weight decay update `(1 - η λ_wd) • θ - η • u`. -/
def decoupledWeightDecayStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (eta lamWd : ℝ) (theta u : E) : E := (1 - eta * lamWd) • theta - eta • u

/-- Two-stage weight-decay form `(θ - (η λ_wd) • θ) - η • u`. -/
theorem decoupledWeightDecayStep_eq_two_stage {E : Type*} [AddCommGroup E] [Module ℝ E]
    (eta lamWd : ℝ) (theta u : E) :
    decoupledWeightDecayStep eta lamWd theta u = (theta - (eta * lamWd) • theta) - eta • u := by
  rw [decoupledWeightDecayStep, sub_smul, one_smul]

/-- Coordinatewise evaluation of `decoupledWeightDecayStep` on `κ → ℝ`. -/
@[simp, grind =]
theorem decoupledWeightDecayStep_fun_apply {κ : Type*} (eta lamWd : ℝ) (theta u : κ → ℝ)
    (k : κ) :
    decoupledWeightDecayStep eta lamWd theta u k = (1 - eta * lamWd) * theta k - eta * u k := by
  rw [decoupledWeightDecayStep]; simp

end ClippingAndWeightDecay

/-! ### 3. Corrected AdamW and Leave-One-Out -/

section CorrectedAdamW

/-- Bias-corrected first moment `(β₁ m_{t-1} + (1 - β₁) g) / (1 - β₁ ^ t)` (`t = st.step + 1`). -/
def adamFirstMomentHatUpdate {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (g : κ → ℝ) (k : κ) : ℝ :=
  (cfg.beta1 * st.firstMoment k + (1 - cfg.beta1) * g k) / (1 - cfg.beta1 ^ (st.step + 1))

/-- Bias-corrected second moment `(β₂ v_{t-1} + (1 - β₂) s) / (1 - β₂ ^ t)`
(`t = st.step + 1`). -/
def adamSecondMomentHatUpdate {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (s : κ → ℝ) (k : κ) : ℝ :=
  (cfg.beta2 * st.secondMoment k + (1 - cfg.beta2) * s k) / (1 - cfg.beta2 ^ (st.step + 1))

/-- Hypothetical microbatch denominator `p_{t,j}(k) = √(v̂_{t,j}(k))` from microbatch `gB j`. -/
def adamMicrobatchDenom {ι κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gB : ι → κ → ℝ) (j : ι) (k : κ) : ℝ :=
  Real.sqrt (adamSecondMomentHatUpdate cfg st (fun k' ↦ (gB j k') ^ 2) k)

/-- Corrected AdamW inverse denominator `p̃_t^{-1}` from microbatch denominators and `cfg.eps`. -/
def adamCorrectedInv {ι κ : Type*} [Fintype ι] (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gB : ι → κ → ℝ) : κ → ℝ :=
  diagCorrectedInvVec cfg.eps (adamMicrobatchDenom cfg st gB)

/-- Coordinatewise evaluation of `adamCorrectedInv`. -/
@[simp, grind =]
theorem adamCorrectedInv_apply {ι κ : Type*} [Fintype ι] (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gB : ι → κ → ℝ) (k : κ) :
    adamCorrectedInv cfg st gB k =
      diagCorrectedInvClipped cfg.eps (fun j ↦ adamMicrobatchDenom cfg st gB j k) := by
  rw [adamCorrectedInv, diagCorrectedInvVec_apply]

/-- Standard AdamW update direction `m̂_t / (√v̂_t + ε)`. -/
def adamW_std {κ : Type*} (cfg : Optimization.AdamParams) (st : Optimization.AdamState κ)
    (g : κ → ℝ) : κ → ℝ :=
  fun k ↦ adamFirstMomentHatUpdate cfg st g k /
    (Real.sqrt (adamSecondMomentHatUpdate cfg st (fun k' ↦ (g k') ^ 2) k) + cfg.eps)

/-- `adamW_std` reproduces the update direction of `Optimization.adamStep`. -/
theorem adamStep_params_eq_adamW_std {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (g : κ → ℝ) (k : κ) :
    (Optimization.adamStep cfg st g).params k = st.params k - cfg.lr * adamW_std cfg st g k := by
  rw [Optimization.adamStep_params, adamW_std, adamFirstMomentHatUpdate,
    adamSecondMomentHatUpdate]

/-- Cross-fitted uncorrected AdamW update direction `m̂_{A,t} / (√v̂_{B,t} + ε)`. -/
def adamW_cf {ι κ : Type*} [Fintype ι] (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gA : κ → ℝ) (gB : ι → κ → ℝ) : κ → ℝ :=
  fun k ↦ adamFirstMomentHatUpdate cfg st gA k /
    (Real.sqrt (adamSecondMomentHatUpdate cfg st
      (fun k' ↦ microbatchMean (fun j ↦ (gB j k') ^ 2)) k) + cfg.eps)

/-- Inverse-corrected (non-cross-fitted) AdamW update direction `m̂_t ⊙ p̃_t^{-1}`. -/
def adamW_inv {ι κ : Type*} [Fintype ι] (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (g : ι → κ → ℝ) : κ → ℝ :=
  diagPrecondUpdate (adamCorrectedInv cfg st g)
    (adamFirstMomentHatUpdate cfg st (microbatchMean g))

/-- Full bias-corrected AdamW update direction `m̂_{A,t} ⊙ p̃_{B,t}^{-1}`. -/
def adamW_full {ι κ : Type*} [Fintype ι] (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gA : κ → ℝ) (gB : ι → κ → ℝ) : κ → ℝ :=
  diagPrecondUpdate (adamCorrectedInv cfg st gB) (adamFirstMomentHatUpdate cfg st gA)

/-- Coordinatewise evaluation of `adamW_full`. -/
@[simp, grind =]
theorem adamW_full_apply {ι κ : Type*} [Fintype ι] (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (gA : κ → ℝ) (gB : ι → κ → ℝ) (k : κ) :
    adamW_full cfg st gA gB k =
      adamCorrectedInv cfg st gB k * adamFirstMomentHatUpdate cfg st gA k := by
  rw [adamW_full, diagPrecondUpdate_apply]

/-- Complete AdamW parameter step with global L2 norm clipping and decoupled weight decay. -/
def adamWStep {ι κ : Type*} [Fintype ι] [Fintype κ] (cfg : Optimization.AdamParams)
    (lamWd clipNormMax : ℝ) (st : Optimization.AdamState κ) (gA : κ → ℝ)
    (gB : ι → κ → ℝ) : κ → ℝ :=
  decoupledWeightDecayStep cfg.lr lamWd st.params
    (clipL2NormFun clipNormMax (adamW_full cfg st gA gB))

/-- Under `cfg.IsAdmissible`, `1 - β₂ ^ t > 0` (`1 ≤ t`), `v̂_t(k) ≥ 0`, `√v̂_t(k) + ε > 0`,
`p̄_t(k) + ε > 0`, and `adamCorrectedInv cfg st gB k ≥ 0`. -/
theorem adamW_positivity_invariants {ι κ : Type*} [Fintype ι] {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (st : Optimization.AdamState κ) {s : κ → ℝ} (gB : ι → κ → ℝ)
    (k : κ) {t : ℕ} (ht : 1 ≤ t) (hv : 0 ≤ st.secondMoment k) (hs : 0 ≤ s k) :
    0 < 1 - cfg.beta2 ^ t ∧ 0 ≤ adamSecondMomentHatUpdate cfg st s k ∧
      0 < Real.sqrt (adamSecondMomentHatUpdate cfg st s k) + cfg.eps ∧
      0 < microbatchMean (fun j ↦ adamMicrobatchDenom cfg st gB j k) + cfg.eps ∧
      0 ≤ adamCorrectedInv cfg st gB k := by
  refine ⟨Optimization.one_sub_beta2_pow_pos hcfg (Nat.ne_of_gt ht), ?_,
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hcfg.eps_pos, ?_, ?_⟩
  · rw [adamSecondMomentHatUpdate]
    exact div_nonneg (add_nonneg (mul_nonneg hcfg.beta2_nonneg hv)
      (mul_nonneg (sub_nonneg.mpr hcfg.beta2_lt_one.le) hs))
      (Optimization.one_sub_beta2_pow_succ_pos hcfg st.step).le
  · rw [microbatchMean_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _)) hcfg.eps_pos
  · rw [adamCorrectedInv_apply]; exact diagCorrectedInvClipped_nonneg cfg.eps _

/-- Leave-one-out fold gradient `g_{-r} = n⁻¹ • ((n + 1) • ḡ - g r)` on `n + 1` microbatches. -/
def looFoldGrad {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Fin (n + 1) → E) (r : Fin (n + 1)) : E :=
  (n : ℝ)⁻¹ • (((n + 1 : ℕ) : ℝ) • microbatchMean g - g r)

/-- Scalar division form of `looFoldGrad` on `ℝ`. -/
theorem looFoldGrad_real {n : ℕ} (g : Fin (n + 1) → ℝ) (r : Fin (n + 1)) :
    looFoldGrad g r = (((n + 1 : ℕ) : ℝ) * microbatchMean g - g r) / (n : ℝ) := by
  rw [looFoldGrad, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

/-- Exact equivalence between `looFoldGrad` and `looMicrobatchMean`. -/
theorem looFoldGrad_eq_looMicrobatchMean {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : Fin (n + 1) → E) (r : Fin (n + 1)) :
    looFoldGrad g r = looMicrobatchMean g r := by
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [looFoldGrad, looMicrobatchMean_apply, microbatchMean_apply, Fintype.card_fin,
    smul_smul, mul_inv_cancel₀ hm, one_smul, Fin.sum_univ_succAbove g r]
  simp only [Fin.removeNth_apply, add_sub_cancel_left]

/-- Exact mean preservation `microbatchMean (looFoldGrad g) = microbatchMean g` for `0 < n`. -/
theorem microbatchMean_looFoldGrad {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hn : 0 < n) (g : Fin (n + 1) → E) :
    microbatchMean (looFoldGrad g) = microbatchMean g := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hsum : ∑ r : Fin (n + 1), g r = ((n + 1 : ℕ) : ℝ) • microbatchMean g := by
    rw [microbatchMean_apply, Fintype.card_fin, smul_smul, mul_inv_cancel₀ hm, one_smul]
  rw [microbatchMean_apply, Fintype.card_fin]
  simp_rw [looFoldGrad]
  rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, hsum, smul_smul, smul_smul,
    show (((n + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ)⁻¹) •
        ((((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) • microbatchMean g -
          ((n + 1 : ℕ) : ℝ) • microbatchMean g) =
      (((n + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (n : ℝ))) •
        microbatchMean g by
      rw [← sub_smul, smul_smul]; congr 1; push_cast; ring,
    show ((n + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (n : ℝ)) = 1 by
      field_simp [hm, hn0],
    one_smul]

/-- Fold sample variance `(m - 1)⁻¹ ∑ (p_r - p̄_LOO)^2` across `m = n + 1` LOO folds. -/
def foldSampleVar {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleVariance p

/-- Explicit sum-of-squares evaluation of `foldSampleVar`. -/
@[simp, grind =]
theorem foldSampleVar_apply {n : ℕ} (p : Fin (n + 1) → ℝ) :
    foldSampleVar p = (∑ r : Fin (n + 1), (p r - microbatchMean p) ^ 2) / (n : ℝ) := by
  rw [foldSampleVar, ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin,
    ← microbatchMean_real]
  congr 2; push_cast; ring

/-- `foldSampleVar p` is always nonnegative. -/
theorem foldSampleVar_nonneg {n : ℕ} (p : Fin (n + 1) → ℝ) : 0 ≤ foldSampleVar p :=
  ProbabilityTheory.unbiasedSampleVariance_nonneg p

/-- Sign-preserving clamp keeping `u` when `0 ≤ m * u` and zeroing sign reversals. -/
def clampSameSign (m u : ℝ) : ℝ := if 0 ≤ m * u then u else 0

/-- Pointwise evaluation of `clampSameSign`. -/
@[simp, grind =]
theorem clampSameSign_apply (m u : ℝ) :
    clampSameSign m u = if 0 ≤ m * u then u else 0 := by rfl

/-- `m * clampSameSign m u` is always nonnegative. -/
theorem mul_clampSameSign_nonneg (m u : ℝ) : 0 ≤ m * clampSameSign m u := by
  rw [clampSameSign_apply]; split_ifs with h <;> [exact h; simp]

/-- When `m = 0`, `clampSameSign 0 u = u`. -/
theorem clampSameSign_zero_left (u : ℝ) : clampSameSign 0 u = u := by
  rw [clampSameSign_apply, zero_mul]; exact ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim

/-- Whenever `m ≠ 0`, `Real.sign (clampSameSign m u)` is either `0` or `Real.sign m`. -/
theorem sign_clampSameSign_mem {m : ℝ} (hm : m ≠ 0) (u : ℝ) :
    Real.sign (clampSameSign m u) = 0 ∨ Real.sign (clampSameSign m u) = Real.sign m := by
  rw [clampSameSign_apply]; split_ifs with h
  · by_cases hu : u = 0
    · left; simp [hu]
    · right; obtain hm' | hm' := lt_or_gt_of_ne hm
      · rw [Real.sign_of_neg (lt_of_not_ge fun hge ↦ (mul_neg_of_neg_of_pos hm'
          (lt_of_le_of_ne hge (Ne.symm hu))).not_ge h), Real.sign_of_neg hm']
      · rw [Real.sign_of_pos (lt_of_not_ge fun hle ↦ (mul_neg_of_pos_of_neg hm'
          (lt_of_le_of_ne hle hu)).not_ge h), Real.sign_of_pos hm']
  · left; exact Real.sign_zero

/-- LOO fold denominator `p_r = √(v̂_{-r}) + ε` using `looFoldGrad g r`. -/
def adamLooDenom {n : ℕ} {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (g : Fin (n + 1) → κ → ℝ) (r : Fin (n + 1)) (k : κ) : ℝ :=
  Real.sqrt (adamSecondMomentHatUpdate cfg st (fun k' ↦ (looFoldGrad g r k') ^ 2) k) + cfg.eps

/-- Strict positivity of `adamLooDenom` under admissible Adam hyperparameters. -/
theorem adamLooDenom_pos {n : ℕ} {κ : Type*} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (st : Optimization.AdamState κ) (g : Fin (n + 1) → κ → ℝ)
    (r : Fin (n + 1)) (k : κ) : 0 < adamLooDenom cfg st g r k :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hcfg.eps_pos

/-- Leave-one-out AdamW update `u_LOO = m⁻¹ ∑_r m̂_r / p_r`. -/
def adamW_loo {n : ℕ} {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (g : Fin (n + 1) → κ → ℝ) : κ → ℝ :=
  microbatchMean (fun r k ↦ adamFirstMomentHatUpdate cfg st (g r) k / adamLooDenom cfg st g r k)

/-- Leave-one-out AdamW update with fold-variance Jensen inverse correction and
sign-preserving clamp. -/
def adamW_looJensen {n : ℕ} {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (g : Fin (n + 1) → κ → ℝ) : κ → ℝ :=
  let vFold : κ → ℝ := fun k ↦ foldSampleVar (fun r ↦ adamLooDenom cfg st g r k)
  microbatchMean fun r k ↦
    let mHat := adamFirstMomentHatUpdate cfg st (g r) k
    let p := adamLooDenom cfg st g r k
    clampSameSign mHat (mHat / p - vFold k * (mHat / p ^ 3))

/-- Coordinatewise evaluation of `adamW_looJensen`. -/
@[simp, grind =]
theorem adamW_looJensen_apply {n : ℕ} {κ : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState κ) (g : Fin (n + 1) → κ → ℝ) (k : κ) :
    adamW_looJensen cfg st g k = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ r : Fin (n + 1),
      clampSameSign (adamFirstMomentHatUpdate cfg st (g r) k)
        (adamFirstMomentHatUpdate cfg st (g r) k / adamLooDenom cfg st g r k -
          foldSampleVar (fun r' ↦ adamLooDenom cfg st g r' k) *
            (adamFirstMomentHatUpdate cfg st (g r) k / adamLooDenom cfg st g r k ^ 3)) := by
  rw [adamW_looJensen, microbatchMean_apply, Fintype.card_fin]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

end CorrectedAdamW

/-! ### 4. Corrected Sophia-G -/

section CorrectedSophiaG

/-- Interval clamp `x ↦ max lo (min hi x)`. -/
def clipInterval (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- Pointwise evaluation of `clipInterval`. -/
@[simp, grind =]
theorem clipInterval_apply (lo hi x : ℝ) : clipInterval lo hi x = max lo (min hi x) := by rfl

/-- Unit interval clipping satisfies `|clipInterval (-1) 1 x| ≤ 1`. -/
theorem abs_clipInterval_neg_one_one_le (x : ℝ) : |clipInterval (-1) 1 x| ≤ 1 := by
  rw [clipInterval_apply]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Exact Sophia-G clip-sign identity for `0 ≤ pInv`:
`max (-1) (min 1 (m * pInv)) = Real.sign m * min (|m| * pInv) 1`. -/
theorem sophia_clip_eq_sign_mul_min {m pInv : ℝ} (hp : 0 ≤ pInv) :
    max (-1 : ℝ) (min 1 (m * pInv)) = Real.sign m * min (|m| * pInv) 1 := by
  obtain hm | rfl | hm := lt_trichotomy m 0
  · rw [Real.sign_of_neg hm, abs_of_neg hm,
      min_eq_right ((mul_nonpos_of_nonpos_of_nonneg hm.le hp).trans zero_le_one)]
    by_cases hbound : -1 ≤ m * pInv
    · rw [max_eq_right hbound, min_eq_left (by linarith)]; ring
    · rw [max_eq_left (lt_of_not_ge hbound).le, min_eq_right (by linarith)]; ring
  · simp
  · rw [Real.sign_of_pos hm, abs_of_pos hm, one_mul, min_comm 1 (m * pInv)]
    exact max_eq_right (le_min (le_trans (by norm_num) (mul_nonneg hm.le hp)) (by norm_num))

/-- Any clipped Sophia-G ratio satisfies `|max (-1) (min 1 (m * pInv))| ≤ 1`. -/
theorem abs_sophia_clip_le_one (m pInv : ℝ) : |max (-1 : ℝ) (min 1 (m * pInv))| ≤ 1 :=
  abs_clipInterval_neg_one_one_le (m * pInv)

/-- Coordinatewise EMA update `β * prev + (1 - β) * cur`. -/
def sophiaEMA {κ : Type*} (beta : ℝ) (prev cur : κ → ℝ) : κ → ℝ :=
  fun k ↦ beta * prev k + (1 - beta) * cur k

/-- Sophia-G scalar denominator `ρ * b * h + ε`. -/
def sophiaDenom (rho b eps h : ℝ) : ℝ := rho * b * h + eps

/-- Positivity of `ρ * b * h + ε` when `0 < ρ`, `0 ≤ b`, `0 ≤ h`, `0 < ε`. -/
theorem sophiaDenom_pos {rho b eps h : ℝ} (hrho : 0 < rho) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (heps : 0 < eps) : 0 < sophiaDenom rho b eps h :=
  add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hrho.le hb) hh) heps

/-- Monotonicity of `sophiaDenom rho b eps` in `h` when `0 ≤ rho` and `0 ≤ b`. -/
theorem sophiaDenom_mono {rho b eps h₁ h₂ : ℝ} (hrho : 0 ≤ rho) (hb : 0 ≤ b) (hh : h₁ ≤ h₂) :
    sophiaDenom rho b eps h₁ ≤ sophiaDenom rho b eps h₂ := by
  rw [sophiaDenom, sophiaDenom]; linarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hrho hb)]

/-- Strict monotonicity of `sophiaDenom rho b eps` in `h` when `0 < rho` and `0 < b`. -/
theorem sophiaDenom_strictMono {rho b eps h₁ h₂ : ℝ} (hrho : 0 < rho) (hb : 0 < b)
    (hh : h₁ < h₂) : sophiaDenom rho b eps h₁ < sophiaDenom rho b eps h₂ := by
  rw [sophiaDenom, sophiaDenom]; nlinarith [mul_pos hrho hb]

/-- Lazy `K`-step Hessian schedule: uses `hNew` when `step % K = 0` and reuses `hPrev`. -/
def sophiaLazyHessian {κ : Type*} (step K : ℕ) (hPrev hNew : κ → ℝ) : κ → ℝ :=
  if step % K = 0 then hNew else hPrev

/-- Lazy `K`-step cached inverse-curvature preconditioner schedule. -/
def sophiaLazyInvDenom {κ : Type*} (step K : ℕ) (pInvPrev pInvNew : κ → ℝ) : κ → ℝ :=
  if step % K = 0 then pInvNew else pInvPrev

/-- Nonnegativity preservation under `sophiaLazyInvDenom`. -/
theorem sophiaLazyInvDenom_nonneg {κ : Type*} (step K : ℕ) {pInvPrev pInvNew : κ → ℝ} (k : κ)
    (h1 : 0 ≤ pInvPrev k) (h2 : 0 ≤ pInvNew k) :
    0 ≤ sophiaLazyInvDenom step K pInvPrev pInvNew k := by
  rw [sophiaLazyInvDenom]; split_ifs <;> assumption

/-- Corrected inverse curvature `p̃_t^{-1}` for Sophia-G from microbatch estimates `rGNB`. -/
def sophiaCorrectedInv {ι κ : Type*} [Fintype ι] (beta2 rho b eps : ℝ) (hPrev : κ → ℝ)
    (rGNB : ι → κ → ℝ) : κ → ℝ :=
  diagCorrectedInvVec 0 (fun j k ↦ sophiaDenom rho b eps (sophiaEMA beta2 hPrev (rGNB j) k))

/-- Shifting damping `ε` into `diagCorrectedInvVec` leaves `sophiaCorrectedInv` invariant. -/
theorem sophiaCorrectedInv_eq_diagCorrectedInvVec {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (beta2 rho b eps : ℝ) (hPrev : κ → ℝ) (rGNB : ι → κ → ℝ) :
    sophiaCorrectedInv beta2 rho b eps hPrev rGNB =
      diagCorrectedInvVec eps (fun j k ↦ rho * b * sophiaEMA beta2 hPrev (rGNB j) k) := by
  ext k
  rw [sophiaCorrectedInv, diagCorrectedInvVec_apply, diagCorrectedInvVec_apply,
    diagCorrectedInvClipped_apply, diagCorrectedInvClipped_apply, diagCorrectedInv_apply,
    diagCorrectedInv_apply]
  simp only [sophiaDenom, ProbabilityTheory.sampleMean_add_const, add_zero,
    ProbabilityTheory.sampleVarOfMean_add_const]

/-- `sophiaCorrectedInv` is unconditionally nonnegative. -/
theorem sophiaCorrectedInv_nonneg {ι κ : Type*} [Fintype ι] (beta2 rho b eps : ℝ)
    (hPrev : κ → ℝ) (rGNB : ι → κ → ℝ) (k : κ) :
    0 ≤ sophiaCorrectedInv beta2 rho b eps hPrev rGNB k := by
  rw [sophiaCorrectedInv, diagCorrectedInvVec_apply]; exact diagCorrectedInvClipped_nonneg 0 _

/-- Standard Sophia-G direction `clip(m_t / (ρ b h_t + ε), -1, 1)` with lazy `K`-step update. -/
def sophiaG_std {κ : Type*} (beta1 beta2 rho b eps : ℝ) (step K : ℕ)
    (mPrev hPrev g rGNB : κ → ℝ) : κ → ℝ :=
  fun k ↦ clipInterval (-1) 1 (sophiaEMA beta1 mPrev g k /
    sophiaDenom rho b eps (sophiaLazyHessian step K hPrev (sophiaEMA beta2 hPrev rGNB) k))

/-- Cross-fitted uncorrected Sophia-G direction from numerator `gA` and microbatches `rGNB_B`. -/
def sophiaG_cf {ι κ : Type*} [Fintype ι] (beta1 beta2 rho b eps : ℝ) (step K : ℕ)
    (mPrev hPrev gA : κ → ℝ) (rGNB_B : ι → κ → ℝ) : κ → ℝ :=
  fun k ↦ clipInterval (-1) 1 (sophiaEMA beta1 mPrev gA k /
    sophiaDenom rho b eps
      (sophiaLazyHessian step K hPrev (sophiaEMA beta2 hPrev (microbatchMean rGNB_B)) k))

/-- Inverse-corrected (non-cross-fitted) Sophia-G direction with lazy `K`-step schedule. -/
def sophiaG_inv {ι κ : Type*} [Fintype ι] (beta1 beta2 rho b eps : ℝ) (step K : ℕ)
    (mPrev hPrev pInvPrev : κ → ℝ) (g : ι → κ → ℝ) (rGNB : ι → κ → ℝ) : κ → ℝ :=
  fun k ↦ clipInterval (-1) 1 (sophiaEMA beta1 mPrev (microbatchMean g) k *
    sophiaLazyInvDenom step K pInvPrev (sophiaCorrectedInv beta2 rho b eps hPrev rGNB) k)

/-- Full bias-corrected Sophia-G direction using `gA` and `rGNB_B` with lazy `K`-step reuse. -/
def sophiaG_full {ι κ : Type*} [Fintype ι] (beta1 beta2 rho b eps : ℝ) (step K : ℕ)
    (mPrev hPrev pInvPrev gA : κ → ℝ) (rGNB_B : ι → κ → ℝ) : κ → ℝ :=
  fun k ↦ clipInterval (-1) 1 (sophiaEMA beta1 mPrev gA k *
    sophiaLazyInvDenom step K pInvPrev (sophiaCorrectedInv beta2 rho b eps hPrev rGNB_B) k)

/-- Full Sophia-G parameter step with decoupled weight decay. -/
def sophiaGStep {ι κ : Type*} [Fintype ι] (eta lamWd beta1 beta2 rho b eps : ℝ) (step K : ℕ)
    (theta mPrev hPrev pInvPrev gA : κ → ℝ) (rGNB_B : ι → κ → ℝ) : κ → ℝ :=
  decoupledWeightDecayStep eta lamWd theta
    (sophiaG_full beta1 beta2 rho b eps step K mPrev hPrev pInvPrev gA rGNB_B)

/-- Every coordinate of `sophiaG_full` lies in `[-1, 1]` and matches the sign-magnitude form
when `0 ≤ pInvPrev k`. -/
theorem sophiaG_full_bounds_and_sign {ι κ : Type*} [Fintype ι] (beta1 beta2 rho b eps : ℝ)
    (step K : ℕ) (mPrev hPrev : κ → ℝ) {pInvPrev : κ → ℝ} (gA : κ → ℝ) (rGNB_B : ι → κ → ℝ)
    (k : κ) :
    |sophiaG_full beta1 beta2 rho b eps step K mPrev hPrev pInvPrev gA rGNB_B k| ≤ 1 ∧
      (0 ≤ pInvPrev k →
        sophiaG_full beta1 beta2 rho b eps step K mPrev hPrev pInvPrev gA rGNB_B k =
          Real.sign (sophiaEMA beta1 mPrev gA k) * min (|sophiaEMA beta1 mPrev gA k| *
            sophiaLazyInvDenom step K pInvPrev
              (sophiaCorrectedInv beta2 rho b eps hPrev rGNB_B) k) 1) := by
  refine ⟨abs_clipInterval_neg_one_one_le _, fun hp ↦ ?_⟩
  rw [sophiaG_full, clipInterval_apply]
  exact sophia_clip_eq_sign_mul_min (sophiaLazyInvDenom_nonneg step K k hp
    (sophiaCorrectedInv_nonneg beta2 rho b eps hPrev rGNB_B k))

end CorrectedSophiaG

/-! ### 5. Corrected Shampoo -/

section CorrectedShampoo

/-- Left Shampoo second-moment statistic `G * Gᵀ`. -/
def shampooLeftStat {d₁ d₂ : Type*} [Fintype d₂] (G : Matrix d₁ d₂ ℝ) : Matrix d₁ d₁ ℝ := G * Gᵀ

/-- Right Shampoo second-moment statistic `Gᵀ * G`. -/
def shampooRightStat {d₁ d₂ : Type*} [Fintype d₁] (G : Matrix d₁ d₂ ℝ) : Matrix d₂ d₂ ℝ := Gᵀ * G

/-- `shampooLeftStat G = G * Gᵀ` is always positive semidefinite. -/
theorem shampooLeftStat_posSemidef {d₁ d₂ : Type*} [Finite d₁] [Fintype d₂]
    (G : Matrix d₁ d₂ ℝ) : (shampooLeftStat G).PosSemidef := by
  simpa only [shampooLeftStat, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose G

/-- `shampooRightStat G = Gᵀ * G` is always positive semidefinite. -/
theorem shampooRightStat_posSemidef {d₁ d₂ : Type*} [Fintype d₁] [Finite d₂]
    (G : Matrix d₁ d₂ ℝ) : (shampooRightStat G).PosSemidef := by
  simpa only [shampooRightStat, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self G

/-- Microbatch-averaged left Shampoo statistic `S_B^L = m⁻¹ ∑_j G_{B_j} G_{B_j}ᵀ`. -/
def shampooAvgLeftStat {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₂]
    (G_B : ι → Matrix d₁ d₂ ℝ) : Matrix d₁ d₁ ℝ :=
  microbatchMean (fun j ↦ shampooLeftStat (G_B j))

/-- Microbatch-averaged right Shampoo statistic `S_B^R = m⁻¹ ∑_j G_{B_j}ᵀ G_{B_j}`. -/
def shampooAvgRightStat {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₁]
    (G_B : ι → Matrix d₁ d₂ ℝ) : Matrix d₂ d₂ ℝ :=
  microbatchMean (fun j ↦ shampooRightStat (G_B j))

/-- Averaging positive semidefinite matrices across microbatches preserves `PosSemidef`. -/
theorem microbatchMean_posSemidef {ι d : Type*} [Fintype ι] {P : ι → Matrix d d ℝ}
    (hP : ∀ j : ι, (P j).PosSemidef) : (microbatchMean P).PosSemidef := by
  rw [microbatchMean_apply]
  exact (Matrix.posSemidef_sum Finset.univ fun j _ ↦ hP j).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- `shampooAvgLeftStat` and `shampooAvgRightStat` are always positive semidefinite. -/
theorem shampooAvgStat_posSemidef {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₁] [Fintype d₂]
    (G_B : ι → Matrix d₁ d₂ ℝ) :
    (shampooAvgLeftStat G_B).PosSemidef ∧ (shampooAvgRightStat G_B).PosSemidef :=
  ⟨microbatchMean_posSemidef fun j ↦ shampooLeftStat_posSemidef (G_B j),
    microbatchMean_posSemidef fun j ↦ shampooRightStat_posSemidef (G_B j)⟩

/-- Accumulation mode for Shampoo preconditioner statistics: EMA (`β₂`) or cumulative. -/
inductive ShampooSchedule where
  /-- Exponential moving average with decay `β₂ ∈ [0, 1]`. -/
  | ema (beta2 : ℝ)
  /-- Cumulative AdaGrad-style preconditioner accumulation `P_{t-1} + S_t`. -/
  | cumulative

/-- Admissibility of a Shampoo accumulation schedule (`β₂ ∈ [0, 1]` for EMA). -/
def ShampooSchedule.IsAdmissible : ShampooSchedule → Prop
  | .ema beta2 => 0 ≤ beta2 ∧ beta2 ≤ 1
  | .cumulative => True

/-- Characterization of `ShampooSchedule.IsAdmissible` in EMA mode. -/
@[simp, grind =]
theorem ShampooSchedule.isAdmissible_ema_iff (beta2 : ℝ) :
    (ShampooSchedule.ema beta2).IsAdmissible ↔ 0 ≤ beta2 ∧ beta2 ≤ 1 := Iff.rfl

/-- `ShampooSchedule.cumulative` is always admissible. -/
@[simp]
theorem ShampooSchedule.isAdmissible_cumulative :
    ShampooSchedule.cumulative.IsAdmissible := trivial

/-- Unified Shampoo preconditioner update dispatching between EMA and cumulative modes. -/
def shampooUpdateMat {d : Type*} (mode : ShampooSchedule) (Pprev S : Matrix d d ℝ) :
    Matrix d d ℝ :=
  match mode with
  | .ema beta2 => beta2 • Pprev + (1 - beta2) • S
  | .cumulative => Pprev + S

/-- Definitional equality for `shampooUpdateMat` in EMA mode. -/
@[simp, grind =]
theorem shampooUpdateMat_ema {d : Type*} (beta2 : ℝ) (Pprev S : Matrix d d ℝ) :
    shampooUpdateMat (.ema beta2) Pprev S = beta2 • Pprev + (1 - beta2) • S := by rfl

/-- Definitional equality for `shampooUpdateMat` in cumulative mode. -/
@[simp, grind =]
theorem shampooUpdateMat_cumulative {d : Type*} (Pprev S : Matrix d d ℝ) :
    shampooUpdateMat .cumulative Pprev S = Pprev + S := by rfl

/-- Any admissible `shampooUpdateMat` preserves `Matrix.PosSemidef`. -/
theorem shampooUpdateMat_posSemidef {d : Type*} {mode : ShampooSchedule}
    (hmode : mode.IsAdmissible) {Pprev S : Matrix d d ℝ} (hP : Pprev.PosSemidef)
    (hS : S.PosSemidef) : (shampooUpdateMat mode Pprev S).PosSemidef := by
  cases mode with
  | ema beta2 => exact (hP.smul hmode.1).add (hS.smul (sub_nonneg.mpr hmode.2))
  | cumulative => exact hP.add hS

/-- Symmetry preservation of `shampooUpdateMat`. -/
theorem shampooUpdateMat_isSymm {d : Type*} (mode : ShampooSchedule) {Pprev S : Matrix d d ℝ}
    (hP : Pprev.IsSymm) (hS : S.IsSymm) : (shampooUpdateMat mode Pprev S).IsSymm := by
  cases mode with
  | ema beta2 => rw [shampooUpdateMat_ema, Matrix.IsSymm, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, hP.eq, hS.eq]
  | cumulative =>
    rw [shampooUpdateMat_cumulative, Matrix.IsSymm, Matrix.transpose_add, hP.eq, hS.eq]

/-- Adding `λ I` (`0 < λ`) to any PSD matrix gives a symmetric positive definite matrix whose
eigenvalues are strictly positive, making `invRootDamped (1 / 4) 0` strictly valid. -/
theorem posDef_add_smul_one_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (A + lam • (1 : Matrix d d ℝ)).PosDef ∧ (A + lam • (1 : Matrix d d ℝ)).IsSymm ∧
      ∀ hS : (A + lam • (1 : Matrix d d ℝ)).IsSymm, ∀ k : d,
        0 < (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues k ∧
        0 < invRootDamped (1 / 4) 0 ((Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues k) := by
  have hPD := Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hlam)
  refine ⟨hPD, hPD.isHermitian.isSymm, fun _ k ↦ ⟨hPD.eigenvalues_pos k, ?_⟩⟩
  rw [invRootDamped_apply, add_zero]; exact Real.rpow_pos_of_pos (hPD.eigenvalues_pos k) _

/-- Damping any admissible Shampoo updated matrix by `lam • 1` (`0 < lam`) yields a strictly
positive definite matrix. -/
theorem shampooDamped_posDef {d : Type*} [DecidableEq d] {mode : ShampooSchedule}
    (hmode : mode.IsAdmissible) {Pprev S : Matrix d d ℝ} (hP : Pprev.PosSemidef)
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (shampooUpdateMat mode Pprev S + lam • (1 : Matrix d d ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (shampooUpdateMat_posSemidef hmode hP hS)
    (Matrix.PosDef.one.smul hlam)

/-- Uncorrected spectral inverse root `Q diag(clip(λ_k^(-α))) Qᵀ` for symmetric `A`. -/
def matrixInvRoot (alpha : ℝ) (dMax : Option ℝ) {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) : Matrix d d ℝ :=
  let hH := Matrix.isHermitian_iff_isSymm.mpr hA
  let Q : Matrix d d ℝ := ↑hH.eigenvectorUnitary
  Q * Matrix.diagonal (fun k ↦ clipSpectrum dMax (hH.eigenvalues k ^ (-alpha))) * Qᵀ

/-- `matrixInvRoot` is symmetric and positive semidefinite for any nonnegative spectral cap. -/
theorem matrixInvRoot_isSymm_and_posSemidef (alpha : ℝ) {dMax : Option ℝ}
    (hdMax : ∀ M ∈ dMax, 0 ≤ M) {d : Type*} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) :
    (matrixInvRoot alpha dMax hA).IsSymm ∧ (matrixInvRoot alpha dMax hA).PosSemidef := by
  rw [matrixInvRoot]
  set hH := Matrix.isHermitian_iff_isSymm.mpr hA
  set Q : Matrix d d ℝ := ↑hH.eigenvectorUnitary
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc], ?_⟩
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal fun k ↦ clipSpectrum_nonneg hdMax
      (hH.eigenvalues k ^ (-alpha))).mul_mul_conjTranspose_same Q

/-- First derivative of `invRootDamped alpha lam0` on `{x | 0 < x + lam0}`. -/
theorem invRootDamped_hasDerivAt (alpha lam0 : ℝ) {x : ℝ} (hx : 0 < x + lam0) :
    HasDerivAt (invRootDamped alpha lam0) (-alpha * (x + lam0) ^ (-alpha - 1)) x := by
  have h := ((hasDerivAt_id x).add_const lam0).rpow_const (p := -alpha) (Or.inl hx.ne')
  rw [invRootDamped_def]; simpa only [id_eq, one_mul] using h

/-- Second derivative `iteratedDeriv 2 (invRootDamped alpha lam0) x` on `{x | 0 < x + lam0}`. -/
theorem iteratedDeriv_two_invRootDamped (alpha lam0 : ℝ) {x : ℝ} (hx : 0 < x + lam0) :
    iteratedDeriv 2 (invRootDamped alpha lam0) x = invRootDampedDeriv2 alpha lam0 x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (invRootDamped alpha lam0) =ᶠ[nhds x]
      fun t ↦ -alpha * (t + lam0) ^ (-alpha - 1) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hx]
      with t ht
    exact (invRootDamped_hasDerivAt alpha lam0 ht).deriv
  have h1 := (((hasDerivAt_id x).add_const lam0).rpow_const (p := -alpha - 1)
    (Or.inl hx.ne')).const_mul (-alpha)
  have h2 : HasDerivAt (fun t : ℝ ↦ -alpha * (t + lam0) ^ (-alpha - 1))
      (invRootDampedDeriv2 alpha lam0 x) x := by
    convert h1 using 1
    · ext t; simp [id_eq]
    · rw [invRootDampedDeriv2_apply]; simp only [id_eq, one_mul]
      rw [show (-alpha - 1 - 1 : ℝ) = -alpha - 2 by ring]; ring
  exact (h2.congr_of_eventuallyEq hev).deriv

/-- Exact Shampoo `α = 1 / 4` curvature coefficient: `(1/2) f''(x) = (5/32) x^(-9/4)`. -/
theorem half_invRootDampedDeriv2_quarter (x : ℝ) :
    (1 / 2 : ℝ) * invRootDampedDeriv2 (1 / 4) 0 x = (5 / 32 : ℝ) * x ^ (-9 / 4 : ℝ) := by
  rw [invRootDampedDeriv2_apply, add_zero, show (-(1 / 4 : ℝ) - 2 : ℝ) = -9 / 4 by norm_num]; ring

/-- Exact Shampoo `α = 1 / 4` inverse-root eigenvalue correction formula. -/
theorem matrixInvRootEig_quarter {ι d : Type*} [Fintype ι] [Nonempty ι] [Fintype d]
    [DecidableEq d] {P : ι → Matrix d d ℝ} (hPbar : (microbatchMean P).IsSymm) (k : d) :
    matrixInvRootEig (1 / 4) 0 hPbar k =
      ((Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvalues k) ^ (-1 / 4 : ℝ) -
        (5 / 32 : ℝ) * ((Matrix.isHermitian_iff_isSymm.mpr hPbar).eigenvalues k) ^ (-9 / 4 : ℝ) *
          ProbabilityTheory.sampleVarOfMean (fun j ↦ projMicrobatchDiag hPbar j k) := by
  rw [matrixInvRootEig_apply, add_zero,
    show -(1 / 4 : ℝ) = -1 / 4 by norm_num, show (-1 / 4 : ℝ) - 2 = -9 / 4 by norm_num]; ring

/-- Momentum matrix EMA update `β₁ M_prev + (1 - β₁) G_A`. -/
def shampooMomentumUpdate {d₁ d₂ : Type*} (beta1 : ℝ) (MPrev G_A : Matrix d₁ d₂ ℝ) :
    Matrix d₁ d₂ ℝ := beta1 • MPrev + (1 - beta1) • G_A

private lemma shampooDampedMicrobatch_isSymm {ι d : Type*} [Fintype ι] [DecidableEq d]
    (mode : ShampooSchedule) (lam : ℝ) {Pprev : Matrix d d ℝ} (hP : Pprev.IsSymm)
    {S_j : ι → Matrix d d ℝ} (hS : ∀ j, (S_j j).IsSymm) :
    (microbatchMean fun j ↦
      shampooUpdateMat mode Pprev (S_j j) + lam • (1 : Matrix d d ℝ)).IsSymm :=
  microbatchMean_isSymm fun j ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      (shampooUpdateMat_isSymm mode hP (hS j)).eq]

private lemma shampooDampedSingle_isSymm {d : Type*} [DecidableEq d] (mode : ShampooSchedule)
    (lam : ℝ) {Pprev S : Matrix d d ℝ} (hP : Pprev.IsSymm) (hS : S.IsSymm) :
    (shampooUpdateMat mode Pprev S + lam • (1 : Matrix d d ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    (shampooUpdateMat_isSymm mode hP hS).eq]

/-- Standard Shampoo update `P_L * M_t * P_R` from full-batch gradient `G`. -/
def shampoo_std {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (mode : ShampooSchedule) (beta1 lam : ℝ) (dMax : Option ℝ) (MPrev : Matrix d₁ d₂ ℝ)
    {LPrev : Matrix d₁ d₁ ℝ} {RPrev : Matrix d₂ d₂ ℝ} (hL : LPrev.IsSymm) (hR : RPrev.IsSymm)
    (G : Matrix d₁ d₂ ℝ) : Matrix d₁ d₂ ℝ :=
  matrixInvRoot (1 / 4) dMax
      (shampooDampedSingle_isSymm mode lam hL (shampooLeftStat_posSemidef G).1.isSymm) *
    shampooMomentumUpdate beta1 MPrev G * matrixInvRoot (1 / 4) dMax
      (shampooDampedSingle_isSymm mode lam hR (shampooRightStat_posSemidef G).1.isSymm)

/-- Cross-fitted uncorrected Shampoo update `P_{B,t}^L * M_{A,t} * P_{B,t}^R`. -/
def shampoo_cf {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] (mode : ShampooSchedule) (beta1 lam : ℝ) (dMax : Option ℝ)
    (MPrev : Matrix d₁ d₂ ℝ) {LPrev : Matrix d₁ d₁ ℝ} {RPrev : Matrix d₂ d₂ ℝ}
    (hL : LPrev.IsSymm) (hR : RPrev.IsSymm) (G_A : Matrix d₁ d₂ ℝ) (G_B : ι → Matrix d₁ d₂ ℝ) :
    Matrix d₁ d₂ ℝ :=
  matrixInvRoot (1 / 4) dMax
      (shampooDampedSingle_isSymm mode lam hL (shampooAvgStat_posSemidef G_B).1.1.isSymm) *
    shampooMomentumUpdate beta1 MPrev G_A * matrixInvRoot (1 / 4) dMax
      (shampooDampedSingle_isSymm mode lam hR (shampooAvgStat_posSemidef G_B).2.1.isSymm)

/-- Inverse-corrected (non-cross-fitted) Shampoo update `P̃_t^L * M_t * P̃_t^R`. -/
def shampoo_inv {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] (mode : ShampooSchedule) (beta1 lam : ℝ) (dMax : Option ℝ)
    (MPrev : Matrix d₁ d₂ ℝ) {LPrev : Matrix d₁ d₁ ℝ} {RPrev : Matrix d₂ d₂ ℝ}
    (hL : LPrev.IsSymm) (hR : RPrev.IsSymm) (G : ι → Matrix d₁ d₂ ℝ) : Matrix d₁ d₂ ℝ :=
  matrixCorrectedInvRoot (1 / 4) 0 dMax (shampooDampedMicrobatch_isSymm mode lam hL
      fun j ↦ (shampooLeftStat_posSemidef (G j)).1.isSymm) *
    shampooMomentumUpdate beta1 MPrev (microbatchMean G) *
    matrixCorrectedInvRoot (1 / 4) 0 dMax (shampooDampedMicrobatch_isSymm mode lam hR
      fun j ↦ (shampooRightStat_posSemidef (G j)).1.isSymm)

/-- Full bias-corrected Shampoo update `P̃_{B,t}^L * M_{A,t} * P̃_{B,t}^R`. -/
def shampoo_full {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] (mode : ShampooSchedule) (beta1 lam : ℝ) (dMax : Option ℝ)
    (MPrev : Matrix d₁ d₂ ℝ) {LPrev : Matrix d₁ d₁ ℝ} {RPrev : Matrix d₂ d₂ ℝ}
    (hL : LPrev.IsSymm) (hR : RPrev.IsSymm) (G_A : Matrix d₁ d₂ ℝ) (G_B : ι → Matrix d₁ d₂ ℝ) :
    Matrix d₁ d₂ ℝ :=
  matrixCorrectedInvRoot (1 / 4) 0 dMax (shampooDampedMicrobatch_isSymm mode lam hL
      fun j ↦ (shampooLeftStat_posSemidef (G_B j)).1.isSymm) *
    shampooMomentumUpdate beta1 MPrev G_A *
    matrixCorrectedInvRoot (1 / 4) 0 dMax (shampooDampedMicrobatch_isSymm mode lam hR
      fun j ↦ (shampooRightStat_posSemidef (G_B j)).1.isSymm)

/-- Full Shampoo parameter step applying `shampoo_full`, Frobenius clipping, and weight decay. -/
def shampooStep {ι d₁ d₂ : Type*} [Fintype ι] [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] (mode : ShampooSchedule) (eta lamWd clipMax beta1 lam : ℝ)
    (dMax : Option ℝ) (WPrev MPrev : Matrix d₁ d₂ ℝ) {LPrev : Matrix d₁ d₁ ℝ}
    {RPrev : Matrix d₂ d₂ ℝ} (hL : LPrev.IsSymm) (hR : RPrev.IsSymm) (G_A : Matrix d₁ d₂ ℝ)
    (G_B : ι → Matrix d₁ d₂ ℝ) : Matrix d₁ d₂ ℝ :=
  decoupledWeightDecayStep eta lamWd WPrev
    (clipFrobeniusNorm clipMax (shampoo_full mode beta1 lam dMax MPrev hL hR G_A G_B))

end CorrectedShampoo

/-! ### 6. Non-Vacuity and Exactness Witnesses -/

section Witnesses

/-- Nontrivial L2 clipping witness on `Fin 2 → ℝ`. -/
theorem clipL2Norm_fin2_witness :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    ‖clipL2Norm 1 u‖ ≤ 1 := (clipL2Norm_bounds zero_le_one _).1

/-- Nontrivial 3-fold LOO mean-preservation and fold-variance witness on `Fin 3 → ℝ`. -/
theorem looFoldGrad_fin3_witness :
    let g : Fin 3 → ℝ := ![1, 2, 6]
    microbatchMean (looFoldGrad g) = microbatchMean g ∧
      looFoldGrad g 0 = 4 ∧ 0 ≤ foldSampleVar g := by
  refine ⟨microbatchMean_looFoldGrad (by omega) ![1, 2, 6], ?_, foldSampleVar_nonneg _⟩
  rw [looFoldGrad_real, microbatchMean_apply, Fintype.card_fin]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]; norm_num

/-- Nontrivial sign-preserving clamp and Sophia clip-sign identity witness. -/
theorem sophia_and_clamp_witness :
    clampSameSign 2 (-1) = 0 ∧ max (-1 : ℝ) (min 1 ((-3 : ℝ) * (1 / 2 : ℝ))) =
        Real.sign (-3 : ℝ) * min (|(-3 : ℝ)| * (1 / 2 : ℝ)) 1 :=
  ⟨by rw [clampSameSign_apply]; norm_num, sophia_clip_eq_sign_mul_min (by norm_num)⟩

/-- Nontrivial `2 × 2` damped Shampoo preconditioner `PosDef` and EMA admissibility witness. -/
theorem shampoo_fin2_posDef_witness :
    (ShampooSchedule.ema (9 / 10)).IsAdmissible ∧
      (shampooUpdateMat (.ema (9 / 10)) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (shampooLeftStat !![1, 2; 0, 1]) + (1 / 10 : ℝ) • 1).PosDef := by
  rw [ShampooSchedule.isAdmissible_ema_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, shampooDamped_posDef
    (by rw [ShampooSchedule.isAdmissible_ema_iff]; norm_num) Matrix.PosSemidef.zero
    (shampooLeftStat_posSemidef _) (by norm_num)⟩

end Witnesses

end Papers.arxiv_2605_20756

end
