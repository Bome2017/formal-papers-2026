module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04246.UDCExistence
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Karush–Kuhn–Tucker Multipliers and Deterministic Policy Optimality for UDC
Constructs the explicit KKT adjoint trajectory and block PSD LMI multipliers along global
minimizers of the lifted UDC SDP, proves Schur factorization, complementary slackness, and
stationarity, deduces deterministic affine feedback optimality under positive-definite state
covariances, and instantiates the 1D simulation benchmark under standard Lean axioms.
## Main declarations
* `Papers.arxiv_2605_04246.udcKKTCostate`, `Papers.arxiv_2605_04246.udcKKTL`,
  `Papers.arxiv_2605_04246.udcKKTM00`, `Papers.arxiv_2605_04246.udcKKTM01`,
  `Papers.arxiv_2605_04246.udcKKTM10`, `Papers.arxiv_2605_04246.udcKKTM11`,
  `Papers.arxiv_2605_04246.udcKKTM`, `Papers.arxiv_2605_04246.lmi_block_schur_factorization`,
  `Papers.arxiv_2605_04246.udc_schurSlack_eq_zero_of_kkt`,
  `Papers.arxiv_2605_04246.udc_kkt_conditions_of_posDef_cov`,
  `Papers.arxiv_2605_04246.udc_deterministic_policy_of_posDef_cov`,
  `Papers.arxiv_2605_04246.udc_deterministic_policy_of_isMin_extendedCost`,
  `Papers.arxiv_2605_04246.udcAlgorithmPolicy_eq_dirac_of_posDef_cov`,
  `Papers.arxiv_2605_04246.udcStationaryCond_sign_discrepancy`,
  `Papers.arxiv_2605_04246.udcSimRef`, `Papers.arxiv_2605_04246.udcSimSys`,
  `Papers.arxiv_2605_04246.udcSim_exists_deterministic_optimal`,
  `Papers.arxiv_2605_04246.udc_deterministic_nonvacuous_horizon_three`.
## Source correspondence & errata
* `\label{thm:sigma-psd-and-deterministic-policy}`, `\eqref{eq:sigma-t-u-zero}`,
  `\eqref{eq:complementary-slackness}`, `\eqref{eq:stationary-cond-Y_t}`,
  `\eqref{eq:stationary-cond-S_t}`, `\eqref{eq:LMI-factorization}`, `\eqref{eq:m00}`,
  `\eqref{eq:m01}`, `\eqref{eq:control-noise-zero-step}` in `sections/4-Glob_Sol_UDC.tex`, and
  `\label{subsec:simulation-udc}` in `sections/6-Numerics.tex` (`arXiv:2605.04246`).
* Source discrepancies (`arXiv:2605.04246`): `\eqref{eq:stationary-cond-S_t}` writes `+ M_t^{00}`
  whereas compatibility with `\eqref{eq:complementary-slackness}` and
  `\eqref{eq:stationary-cond-Y_t}` requires `- M_t^{00}` (`udcStationaryCond_sign_discrepancy`);
  `\eqref{eq:LMI-factorization}` and the closing display omit or transpose `S_t^\top` in
  `Y_t - S_t \Sigma_t^{-1} S_t^\top`.
-/
public section
open Filter MeasureTheory ProbabilityTheory InformationTheory Matrix Real Set Topology
open scoped ENNReal NNReal MatrixOrder
namespace Papers.arxiv_2605_04246
section DeterministicOptimality
variable {d d' T : ℕ}

/-! ### 1. Schur block factorization and explicit KKT multiplier construction -/
private noncomputable def backwardLyapunovAux (PT : Matrix (Fin d) (Fin d) ℝ)
    (Acl Q : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => PT
  | k + 1 => if hk : T - 1 - (k + 1) < T - 1 then
      let s : Fin (T - 1) := ⟨T - 1 - (k + 1), hk⟩
      Q s + (Acl s)ᵀ * backwardLyapunovAux PT Acl Q k * Acl s else PT
private noncomputable def backwardLyapunov (PT : Matrix (Fin d) (Fin d) ℝ)
    (Acl Q : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  backwardLyapunovAux PT Acl Q (T - 1 - t.val)
private lemma backwardLyapunov_stepCurrIdx (PT : Matrix (Fin d) (Fin d) ℝ)
    (Acl Q : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (s : Fin (T - 1)) :
    backwardLyapunov PT Acl Q (stepCurrIdx s) =
      Q s + (Acl s)ᵀ * backwardLyapunov PT Acl Q (stepNextIdx s) * Acl s := by
  let k : ℕ := T - 1 - (s.val + 1); have hk : T - 1 - (k + 1) < T - 1 := by omega
  have hs : (⟨T - 1 - (k + 1), hk⟩ : Fin (T - 1)) = s := Fin.ext (by dsimp [k]; omega)
  simp only [backwardLyapunov, show T - 1 - (stepCurrIdx s).val = k + 1 by simp [k]; omega,
    show T - 1 - (stepNextIdx s).val = k by simp [k], backwardLyapunovAux, hk, ↓reduceDIte, hs]
private lemma transpose_backwardLyapunov {PT : Matrix (Fin d) (Fin d) ℝ}
    {Acl Q : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ} (hPT : PTᵀ = PT)
    (hQ : ∀ s, (Q s)ᵀ = Q s) (t : Fin T) :
    (backwardLyapunov PT Acl Q t)ᵀ = backwardLyapunov PT Acl Q t := by
  suffices ∀ k, (backwardLyapunovAux PT Acl Q k)ᵀ = backwardLyapunovAux PT Acl Q k from this _
  intro k; induction k with
  | zero => exact hPT
  | succ k ih =>
    dsimp only [backwardLyapunovAux]; split_ifs with hk
    · rw [transpose_add, hQ, transpose_mul, transpose_mul, transpose_transpose, ih,
        Matrix.mul_assoc]
    · exact hPT
section KKTDefs
variable [NeZero T] (sys : LinearControlSystem d d') (ref : ReferenceGaussianPair d) (γ : ℝ)
  (z : UDCLiftedTrajectory d d' T) (s : Fin (T - 1))
/-- Backward Lyapunov costate trajectory initialized at `(γ/2) • (covβ⁻¹ - cov_T⁻¹)`. -/
noncomputable def udcKKTCostate : Fin T → Matrix (Fin d) (Fin d) ℝ :=
  backwardLyapunov ((γ * 2⁻¹) • (ref.covβ⁻¹ - (z.cov (terminalIdx T))⁻¹))
    (fun u ↦ sys.A + sys.B * (z.S u * (z.cov (stepCurrIdx u))⁻¹))
    (fun u ↦ (z.S u * (z.cov (stepCurrIdx u))⁻¹)ᵀ * (z.S u * (z.cov (stepCurrIdx u))⁻¹))
/-- Terminal boundary condition of `udcKKTCostate`. -/
@[simp, grind =] theorem udcKKTCostate_terminalIdx : udcKKTCostate sys ref γ z (terminalIdx T) =
    (γ * 2⁻¹) • (ref.covβ⁻¹ - (z.cov (terminalIdx T))⁻¹) := by
  simp [udcKKTCostate, backwardLyapunov, backwardLyapunovAux]
/-- Backward recursion step of `udcKKTCostate`. -/
theorem udcKKTCostate_stepCurrIdx : udcKKTCostate sys ref γ z (stepCurrIdx s) =
    (z.S s * (z.cov (stepCurrIdx s))⁻¹)ᵀ * (z.S s * (z.cov (stepCurrIdx s))⁻¹) +
      (sys.A + sys.B * (z.S s * (z.cov (stepCurrIdx s))⁻¹))ᵀ *
        udcKKTCostate sys ref γ z (stepNextIdx s) *
        (sys.A + sys.B * (z.S s * (z.cov (stepCurrIdx s))⁻¹)) :=
  backwardLyapunov_stepCurrIdx _ _ _ s
/-- Symmetry of `udcKKTCostate` whenever `z.cov (terminalIdx T)` is symmetric. -/
theorem transpose_udcKKTCostate {z : UDCLiftedTrajectory d d' T}
    (hT : (z.cov (terminalIdx T)).IsHermitian) (t : Fin T) :
    (udcKKTCostate sys ref γ z t)ᵀ = udcKKTCostate sys ref γ z t :=
  transpose_backwardLyapunov (by rw [transpose_smul, transpose_sub,
    (isHermitian_iff_isSymm.mp ref.hcovβ.inv.isHermitian).eq,
    (isHermitian_iff_isSymm.mp hT.inv).eq]) (fun _ ↦ by simp [Matrix.mul_assoc]) t
/-- Lagrange multiplier `L_s = -P_{s+1}` for the affine covariance dynamics constraint. -/
noncomputable def udcKKTL : Matrix (Fin d) (Fin d) ℝ := -udcKKTCostate sys ref γ z (stepNextIdx s)
/-- Stepwise evaluation of `udcKKTL`. -/
@[simp, grind =] theorem udcKKTL_apply :
    udcKKTL sys ref γ z s = -udcKKTCostate sys ref γ z (stepNextIdx s) := by rfl
/-- Symmetry of `udcKKTL` whenever `z.cov (terminalIdx T)` is symmetric. -/
theorem transpose_udcKKTL {z : UDCLiftedTrajectory d d' T}
    (hT : (z.cov (terminalIdx T)).IsHermitian) (s : Fin (T - 1)) :
    (udcKKTL sys ref γ z s)ᵀ = udcKKTL sys ref γ z s := by
  rw [udcKKTL_apply, transpose_neg, transpose_udcKKTCostate sys ref γ hT]
/-- Upper-left `(0, 0)` block `M_s^{00} = I - Bᵀ L_s B` of the LMI dual multiplier. -/
noncomputable def udcKKTM00 : Matrix (Fin d') (Fin d') ℝ :=
  1 - sys.Bᵀ * udcKKTL sys ref γ z s * sys.B
/-- Stepwise evaluation of `udcKKTM00`. -/
@[simp, grind =] theorem udcKKTM00_apply :
    udcKKTM00 sys ref γ z s = 1 - sys.Bᵀ * udcKKTL sys ref γ z s * sys.B := by rfl
/-- Upper-right `(0, 1)` block `M_s^{01} = -Bᵀ L_s A` of the LMI dual multiplier. -/
noncomputable def udcKKTM01 : Matrix (Fin d') (Fin d) ℝ :=
  -(sys.Bᵀ * udcKKTL sys ref γ z s * sys.A)
/-- Stepwise evaluation of `udcKKTM01`. -/
@[simp, grind =] theorem udcKKTM01_apply :
    udcKKTM01 sys ref γ z s = -(sys.Bᵀ * udcKKTL sys ref γ z s * sys.A) := by rfl
/-- Lower-left `(1, 0)` block `M_s^{10} = (M_s^{01})ᵀ` of the LMI dual multiplier. -/
noncomputable def udcKKTM10 : Matrix (Fin d) (Fin d') ℝ := (udcKKTM01 sys ref γ z s)ᵀ
/-- Stepwise evaluation of `udcKKTM10`. -/
@[simp, grind =] theorem udcKKTM10_apply :
    udcKKTM10 sys ref γ z s = (udcKKTM01 sys ref γ z s)ᵀ := by rfl
/-- Lower-right `(1, 1)` block `M_s^{11} = K_sᵀ M_s^{00} K_s` of the LMI dual multiplier. -/
noncomputable def udcKKTM11 : Matrix (Fin d) (Fin d) ℝ :=
  (z.S s * (z.cov (stepCurrIdx s))⁻¹)ᵀ * udcKKTM00 sys ref γ z s *
    (z.S s * (z.cov (stepCurrIdx s))⁻¹)
/-- Stepwise evaluation of `udcKKTM11`. -/
@[simp, grind =] theorem udcKKTM11_apply :
    udcKKTM11 sys ref γ z s = (z.S s * (z.cov (stepCurrIdx s))⁻¹)ᵀ * udcKKTM00 sys ref γ z s *
      (z.S s * (z.cov (stepCurrIdx s))⁻¹) := by rfl
/-- Full block LMI dual multiplier `M_s = fromBlocks M_s^{00} M_s^{01} M_s^{10} M_s^{11}`. -/
noncomputable def udcKKTM : Matrix (Fin d' ⊕ Fin d) (Fin d' ⊕ Fin d) ℝ :=
  fromBlocks (udcKKTM00 sys ref γ z s) (udcKKTM01 sys ref γ z s)
    (udcKKTM10 sys ref γ z s) (udcKKTM11 sys ref γ z s)
/-- Stepwise evaluation of `udcKKTM`. -/
@[simp, grind =] theorem udcKKTM_apply :
    udcKKTM sys ref γ z s = fromBlocks (udcKKTM00 sys ref γ z s) (udcKKTM01 sys ref γ z s)
      (udcKKTM10 sys ref γ z s) (udcKKTM11 sys ref γ z s) := by rfl
end KKTDefs
/-- **Block Schur-complement factorization**: for `C.PosDef`, `fromBlocks Y S Sᵀ C` factors by
unit-triangular congruence around `fromBlocks (Y - S C⁻¹ Sᵀ) 0 0 C`. -/
theorem lmi_block_schur_factorization (Y : Matrix (Fin d') (Fin d') ℝ)
    (S : Matrix (Fin d') (Fin d) ℝ) {C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef) :
    fromBlocks Y S Sᵀ C = fromBlocks 1 (S * C⁻¹) 0 1 *
      fromBlocks (Y - S * C⁻¹ * Sᵀ) 0 0 C * fromBlocks 1 0 (C⁻¹ * Sᵀ) 1 := by
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.mul_assoc S C⁻¹ C, nonsing_inv_mul C hu, Matrix.mul_one, ← Matrix.mul_assoc C C⁻¹ Sᵀ,
    mul_nonsing_inv C hu, Matrix.one_mul, ← Matrix.mul_assoc S C⁻¹ Sᵀ, sub_add_cancel]
/-- **Consequence of LMI complementary slackness and Schur factorization**: if `fromBlocks M00 M01
M10 M11` annihilates `fromBlocks Y S Sᵀ C` (`C.PosDef`), `M00` and `M10` kill `Y - S C⁻¹ Sᵀ`. -/
theorem udc_kkt_blocks_mul_schurSlack_eq_zero {M00 Y : Matrix (Fin d') (Fin d') ℝ}
    {M01 S : Matrix (Fin d') (Fin d) ℝ} {M10 : Matrix (Fin d) (Fin d') ℝ}
    {M11 C : Matrix (Fin d) (Fin d) ℝ} (hC : C.PosDef)
    (hcs : fromBlocks M00 M01 M10 M11 * fromBlocks Y S Sᵀ C = 0) :
    M00 * (Y - S * C⁻¹ * Sᵀ) = 0 ∧ M10 * (Y - S * C⁻¹ * Sᵀ) = 0 := by
  let Rinv : Matrix (Fin d' ⊕ Fin d) (Fin d' ⊕ Fin d) ℝ := fromBlocks 1 0 (-(C⁻¹ * Sᵀ)) 1
  rw [lmi_block_schur_factorization Y S hC] at hcs; have hmul := congrArg (· * Rinv) hcs
  rw [Matrix.zero_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ Rinv,
    show fromBlocks (1 : Matrix (Fin d') (Fin d') ℝ) 0 (C⁻¹ * Sᵀ) 1 * Rinv = 1 by
      simp [Rinv, fromBlocks_multiply], Matrix.mul_one] at hmul
  simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero] at hmul
  exact ⟨Matrix.ext fun i j ↦ by simpa using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hmul,
    Matrix.ext fun i j ↦ by simpa using congrArg (fun M ↦ M (Sum.inr i) (Sum.inl j)) hmul⟩
/-- **Invertible-state-matrix cancellation step**: if `Lᵀ = L`, `Bᵀ L A + M01 = 0`, and
`M01ᵀ Δ = 0` for `sys : LinearControlSystem d d'` (`IsUnit sys.A.det`), then `L B Δ = 0`. -/
theorem udc_kkt_cov_multiplier_mul_B_mul_schurSlack_eq_zero (sys : LinearControlSystem d d')
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : Lᵀ = L) {M01 : Matrix (Fin d') (Fin d) ℝ}
    {Δ : Matrix (Fin d') (Fin d') ℝ} (hstat01 : sys.Bᵀ * L * sys.A + M01 = 0)
    (hm01 : M01ᵀ * Δ = 0) : L * sys.B * Δ = 0 := by
  rw [eq_neg_of_add_eq_zero_right hstat01, transpose_neg, transpose_mul, transpose_mul, hL,
    transpose_transpose, Matrix.neg_mul, neg_eq_zero, Matrix.mul_assoc, Matrix.mul_assoc] at hm01
  have hcancel := congrArg ((sys.Aᵀ)⁻¹ * ·) hm01
  rwa [← Matrix.mul_assoc, nonsing_inv_mul sys.Aᵀ (by simpa only [det_transpose] using sys.hA),
    Matrix.one_mul, Matrix.mul_zero, ← Matrix.mul_assoc] at hcancel
/-- **Algebraic KKT deduction of zero Schur-complement control covariance**: if symmetric `L` and
`fromBlocks M00 M01 M01ᵀ M11` satisfy complementary slackness and `Bᵀ L A + M01 = 0`,
`1 - Bᵀ L B - M00 = 0` with `C.PosDef`, then `Y - S C⁻¹ Sᵀ = 0`. -/
theorem udc_schurSlack_eq_zero_of_kkt (sys : LinearControlSystem d d')
    {L M11 C : Matrix (Fin d) (Fin d) ℝ} (hL : Lᵀ = L) {M00 Y : Matrix (Fin d') (Fin d') ℝ}
    {M01 S : Matrix (Fin d') (Fin d) ℝ} (hC : C.PosDef)
    (hcs : fromBlocks M00 M01 M01ᵀ M11 * fromBlocks Y S Sᵀ C = 0)
    (hstat01 : sys.Bᵀ * L * sys.A + M01 = 0) (hstat00 : 1 - sys.Bᵀ * L * sys.B - M00 = 0) :
    Y - S * C⁻¹ * Sᵀ = 0 := by
  obtain ⟨hm00, hm01⟩ := udc_kkt_blocks_mul_schurSlack_eq_zero hC hcs
  have hLB := udc_kkt_cov_multiplier_mul_B_mul_schurSlack_eq_zero sys hL hstat01 hm01
  rwa [(sub_eq_zero.mp hstat00).symm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc sys.Bᵀ L,
    Matrix.mul_assoc sys.Bᵀ (L * sys.B), hLB, Matrix.mul_zero, sub_zero] at hm00

/-! ### 2. Variational derivation of the KKT conditions via convex combinations -/
private lemma trace_mul_transpose_of_symm {n : ℕ} {S X : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) :
    (S * Xᵀ).trace = (S * X).trace := by
  rw [← trace_transpose (S * Xᵀ), transpose_mul, transpose_transpose, hS, trace_mul_comm]
private lemma trace_mul_transpose_self_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : (X * Xᵀ).trace = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.zero_mul, trace_zero]⟩
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    sq_nonneg (X i j)).mp (by simpa [Matrix.trace, Matrix.mul_apply, sq] using h)
  ext i j; exact sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sq_nonneg (X i k)).mp (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
private lemma mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (htr : (A * B).trace = 0) : A * B = 0 := by
  let R := CFC.sqrt A; let S := CFC.sqrt B
  have hR :=
    (isHermitian_iff_isSymm.mp (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian).eq
  have hS :=
    (isHermitian_iff_isSymm.mp (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian).eq
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hRS : R * S = 0 := (trace_mul_transpose_self_eq_zero_iff (R * S)).mp <| by
    rw [transpose_mul, hR, hS, Matrix.mul_assoc R S (S * R), ← Matrix.mul_assoc S S R,
      hSS, trace_mul_comm R (B * R), Matrix.mul_assoc, hRR, trace_mul_comm, htr]
  rw [← hRR, ← hSS, Matrix.mul_assoc R R (S * S), ← Matrix.mul_assoc R S S, hRS,
    Matrix.zero_mul, Matrix.mul_zero]
private lemma posSemidef_of_trace_mul_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM_sym : Mᵀ = M) (htr : ∀ H : Matrix (Fin n) (Fin n) ℝ, H.PosSemidef → 0 ≤ (M * H).trace) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hM_sym) fun u ↦ ?_
  let U : Matrix (Fin n) (Fin 1) ℝ := of fun i _ ↦ u i
  have h0 := htr (U * Uᵀ) (by simpa only [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial]
    using (PosSemidef.one (n := Fin 1) (R := ℝ)).mul_mul_conjTranspose_same U)
  suffices (M * (U * Uᵀ)).trace = star u ⬝ᵥ M.mulVec u by rwa [this] at h0
  simp only [U, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, star_trivial,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma deriv_nonneg_of_Ioo {g : ℝ → ℝ} {g' : ℝ}
    (hderiv : HasDerivAt g g' 0) (hle : ∀ t, 0 < t → t < 1 → g 0 ≤ g t) : 0 ≤ g' := by
  let x : ℕ → ℝ := fun n ↦ 2⁻¹ / ((n : ℝ) + 1)
  have hx_pos : ∀ n, 0 < x n := fun n ↦ div_pos (by positivity) (by positivity)
  have hx_lt : ∀ n, x n < 1 := fun n ↦ (div_le_div_of_nonneg_left (by positivity) zero_lt_one
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt (by norm_num)
  have hx_tendsto : Tendsto x atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Filter.Eventually.of_forall fun n ↦ (hx_pos n).ne'⟩
    simpa [x] using (tendsto_const_nhds (x := (2⁻¹ : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp hx_tendsto)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_def, smul_eq_mul, zero_add]
  exact mul_nonneg (inv_nonneg.mpr (hx_pos n).le) (sub_nonneg.mpr (hle _ (hx_pos n) (hx_lt n)))
private lemma lifted_directional_stationarity [NeZero T] (ref : ReferenceGaussianPair d)
    {sys : LinearControlSystem d d'} (γ : ℝ) {zStar z : UDCLiftedTrajectory d d' T}
    (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z' : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z' →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z')
    (hz : IsFeasibleUDCLifted sys z) (hinit : z.cov (initialIdx T) = zStar.cov (initialIdx T))
    (hpsdT : (z.cov (terminalIdx T)).PosSemidef) :
    0 ≤ (∑ s, (z.Y s - zStar.Y s).trace) + (udcKKTCostate sys ref γ zStar
      (terminalIdx T) * (z.cov (terminalIdx T) - zStar.cov (terminalIdx T))).trace := by
  let CT := zStar.cov (terminalIdx T); let ZT := z.cov (terminalIdx T)
  let c₁ : ℝ := (∑ s, (z.Y s - zStar.Y s).trace) + γ * 2⁻¹ * (ref.covβ⁻¹ * (ZT - CT)).trace
  let g : ℝ → ℝ := fun t ↦ t * c₁ - γ * 2⁻¹ * (log ((1 - t) • CT + t • ZT).det - log CT.det)
  have hg_nn : ∀ t : ℝ, 0 < t → t < 1 → g 0 ≤ g t := fun t ht0 ht1 ↦ by
    let zt : UDCLiftedTrajectory d d' T := ⟨zStar.m, fun u ↦ (1 - t) • zStar.cov u + t • z.cov u,
      zStar.v, fun s ↦ (1 - t) • zStar.S s + t • z.S s, fun s ↦ (1 - t) • zStar.Y s + t • z.Y s⟩
    have hzt_feas : IsFeasibleUDCLifted sys zt := ⟨hzStar.feasible.mean_step, fun s ↦ by
        have h12 := congrArg₂ (· + ·) (congrArg ((1 - t) • ·) (hzStar.feasible.cov_step s))
          (congrArg (t • ·) (hz.cov_step s))
        dsimp only [zt]; simp only [Matrix.mul_add, Matrix.add_mul, transpose_add, transpose_smul,
          Matrix.mul_smul, Matrix.smul_mul]; rw [h12]; simp only [smul_add]; abel,
      fun s ↦ by
        have hcong : fromBlocks (zt.Y s) (zt.S s) (zt.S s)ᵀ (zt.cov (stepCurrIdx s)) =
            (1 - t) • fromBlocks (zStar.Y s) (zStar.S s) (zStar.S s)ᵀ
              (zStar.cov (stepCurrIdx s)) +
            t • fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (z.cov (stepCurrIdx s)) := by
          ext (i | i) (j | j) <;> simp [zt]
        exact hcong ▸ ((hzStar.feasible.lmi s).smul (sub_pos.mpr ht1).le).add
          ((hz.lmi s).smul ht0.le)⟩
    have hzt_init : zt.cov (initialIdx T) = zStar.cov (initialIdx T) := by
      dsimp only [zt]; rw [hinit, ← add_smul, sub_add_cancel, one_smul]
    have hle := sub_nonneg.mpr <| hmin zt ⟨hzt_feas, hzt_init.symm ▸ hzStar.posDef_cov_init,
      (hzStar.posDef_cov_term.smul (sub_pos.mpr ht1)).add_posSemidef (hpsdT.smul ht0.le)⟩
    have hY : ∀ s, (‖zStar.v s‖ ^ 2 + (zt.Y s).trace) - (‖zStar.v s‖ ^ 2 + (zStar.Y s).trace) =
        t * (z.Y s - zStar.Y s).trace := fun s ↦ by
      dsimp only [zt]; simp only [trace_add, trace_smul, trace_sub, smul_eq_mul]; ring
    have hT : (ref.covβ⁻¹ * zt.cov (terminalIdx T)).trace =
        (ref.covβ⁻¹ * CT).trace + t * (ref.covβ⁻¹ * (ZT - CT)).trace := by
      dsimp only [zt, CT, ZT]; simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
        trace_add, trace_sub, trace_smul, smul_eq_mul]; ring
    have hcost : udcLiftedCost ref γ zt - udcLiftedCost ref γ zStar = g t := by
      rw [udcLiftedCost_def, udcLiftedCost_def, show zt.m = zStar.m from rfl,
        show zt.v = zStar.v from rfl, hzt_init,
        show ∀ a b c a' c' : ℝ, (a + b + c) - (a' + b + c') = (a - a') + (c - c') by intros; ring,
        ← Finset.sum_sub_distrib]
      simp only [hY, ← Finset.mul_sum, udcEndpointCovCost_def, hT]; dsimp only [g, c₁, zt, CT, ZT]
      set L₀ := log (zStar.cov (initialIdx T)).det; set LT := log (zStar.cov (terminalIdx T)).det
      set Lt := log ((1 - t) • zStar.cov (terminalIdx T) + t • z.cov (terminalIdx T)).det
      set Tα := (ref.covα⁻¹ * zStar.cov (initialIdx T)).trace
      set Tβ := (ref.covβ⁻¹ * zStar.cov (terminalIdx T)).trace; ring
    rw [hcost] at hle; simpa [g] using hle
  have hd : HasDerivAt g (c₁ - γ * 2⁻¹ * (CT⁻¹ * (ZT - CT)).trace) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const c₁).sub (((hasDerivAt_log_det_segment
      hzStar.posDef_cov_term ZT).sub_const (log CT.det)).const_mul
      (γ * 2⁻¹))).congr_deriv (by dsimp only [CT, ZT]; ring)
  have hnn := deriv_nonneg_of_Ioo hd hg_nn
  rw [udcKKTCostate_terminalIdx, Matrix.smul_mul, Matrix.sub_mul, trace_smul, trace_sub,
    smul_eq_mul, mul_sub]; dsimp only [c₁, CT, ZT] at hnn; linarith
private noncomputable def forwardLyapunovAux (C₀ : Matrix (Fin d) (Fin d) ℝ)
    (Acl F : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => C₀
  | n + 1 => if hn : n < T - 1 then
      Acl ⟨n, hn⟩ * forwardLyapunovAux C₀ Acl F n * (Acl ⟨n, hn⟩)ᵀ + F ⟨n, hn⟩ else 0
private noncomputable def forwardLyapunov (C₀ : Matrix (Fin d) (Fin d) ℝ)
    (Acl F : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  forwardLyapunovAux C₀ Acl F t.val
private lemma forwardLyapunov_stepNextIdx (C₀ : Matrix (Fin d) (Fin d) ℝ)
    (Acl F : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (s : Fin (T - 1)) :
    forwardLyapunov C₀ Acl F (stepNextIdx s) =
      Acl s * forwardLyapunov C₀ Acl F (stepCurrIdx s) * (Acl s)ᵀ + F s := by
  simp [forwardLyapunov, forwardLyapunovAux, s.isLt]
private lemma posSemidef_forwardLyapunov {C₀ : Matrix (Fin d) (Fin d) ℝ} (hC₀ : C₀.PosSemidef)
    (Acl : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) {F : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ s, (F s).PosSemidef) (t : Fin T) : (forwardLyapunov C₀ Acl F t).PosSemidef := by
  rcases t with ⟨n, hn⟩; induction n with
  | zero => exact hC₀
  | succ n ih =>
    let s : Fin (T - 1) := ⟨n, by omega⟩
    have hc : (forwardLyapunov C₀ Acl F (stepCurrIdx s)).PosSemidef := by
      simpa [show stepCurrIdx s = ⟨n, by omega⟩ from Fin.ext (by simp [s])] using ih (by omega)
    have h1 : (Acl s * forwardLyapunov C₀ Acl F (stepCurrIdx s) * (Acl s)ᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hc.mul_mul_conjTranspose_same (Acl s)
    rw [show (⟨n + 1, hn⟩ : Fin T) = stepNextIdx s from Fin.ext (by simp [s]),
      forwardLyapunov_stepNextIdx]; exact h1.add (hF s)
private lemma single_step_bellman_nonneg [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) {zStar : UDCLiftedTrajectory d d' T}
    (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z)
    (hpd : ∀ t : Fin T, (zStar.cov t).PosDef) (s₀ : Fin (T - 1))
    (K : Matrix (Fin d') (Fin d) ℝ) {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
    let w := zStar.toFeedback; let Cs₀ := zStar.cov (stepCurrIdx s₀)
    0 ≤ (udcKKTM00 sys ref γ zStar s₀ *
          (K * Cs₀ * Kᵀ + Q - (w.K s₀ * Cs₀ * (w.K s₀)ᵀ + w.covU s₀))).trace +
        2 * ((udcKKTM01 sys ref γ zStar s₀)ᵀ * ((K - w.K s₀) * Cs₀)).trace := by
  intro w Cs₀; have hw : IsFeasibleUDCFeedback sys w := hzStar.toFeedback
  have hw_cov : w.cov = zStar.cov := UDCLiftedTrajectory.toFeedback_cov zStar
  let Ks : Fin (T - 1) → Matrix (Fin d') (Fin d) ℝ := fun s ↦ if s = s₀ then K else w.K s
  let Qs : Fin (T - 1) → Matrix (Fin d') (Fin d') ℝ := fun s ↦ if s = s₀ then Q else w.covU s
  have hQs : ∀ s, (Qs s).PosSemidef := fun s ↦ by
    by_cases hs : s = s₀ <;> simp [Qs, hs, hQ, hw.posSemidef_covU s]
  let C := forwardLyapunov (zStar.cov (initialIdx T)) (fun s ↦ sys.A + sys.B * Ks s)
    (fun s ↦ sys.B * Qs s * sys.Bᵀ)
  have hC0 : C (initialIdx T) = zStar.cov (initialIdx T) := by
    simp [C, forwardLyapunov, forwardLyapunovAux]
  have hstepC : ∀ s, C (stepNextIdx s) = (sys.A + sys.B * Ks s) * C (stepCurrIdx s) *
      (sys.A + sys.B * Ks s)ᵀ + sys.B * Qs s * sys.Bᵀ := forwardLyapunov_stepNextIdx _ _ _
  have hC_psd : ∀ u, (C u).PosSemidef := posSemidef_forwardLyapunov
    hzStar.posDef_cov_init.posSemidef _ fun s ↦ by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (hQs s).mul_mul_conjTranspose_same sys.B
  let z : UDCLiftedTrajectory d d' T := ⟨zStar.m, C, zStar.v, fun s ↦ Ks s * C (stepCurrIdx s),
    fun s ↦ Ks s * C (stepCurrIdx s) * (Ks s)ᵀ + Qs s⟩
  have hz : IsFeasibleUDCLifted sys z := ⟨hzStar.feasible.mean_step, fun s ↦ by
      have hsym := (isHermitian_iff_isSymm.mp (hC_psd (stepCurrIdx s)).isHermitian).eq
      dsimp only [z]; rw [hstepC s]; simp only [transpose_add, transpose_mul, hsym,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel, fun s ↦ by
      have hsym := (isHermitian_iff_isSymm.mp (hC_psd (stepCurrIdx s)).isHermitian).eq
      let L : Matrix (Fin d' ⊕ Fin d) (Fin d' ⊕ Fin d) ℝ := fromBlocks 1 (Ks s) 0 1
      have hcong : L * fromBlocks (Qs s) 0 0 (C (stepCurrIdx s)) * Lᴴ =
          fromBlocks (z.Y s) (z.S s) (z.S s)ᵀ (C (stepCurrIdx s)) := by
        dsimp only [z, L]; simp only [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
          transpose_one, transpose_zero, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_mul, hsym,
          Matrix.mul_assoc, add_comm (Qs s)]
      exact hcong ▸ (posSemidef_fromBlocks_zero_iff.mpr
        ⟨hQs s, hC_psd (stepCurrIdx s)⟩).mul_mul_conjTranspose_same L⟩
  have hstat := lifted_directional_stationarity ref γ hzStar hmin hz hC0 (hC_psd (terminalIdx T))
  have hC_s₀ : C (stepCurrIdx s₀) = Cs₀ := by
    suffices ∀ (n : ℕ) (hn : n < T), n ≤ s₀.val → C ⟨n, hn⟩ = zStar.cov ⟨n, hn⟩ from
      this _ (stepCurrIdx s₀).isLt (le_of_eq (val_stepCurrIdx s₀))
    intro n; induction n with
    | zero => intro hn _; simpa [show (⟨0, hn⟩ : Fin T) = initialIdx T from Fin.ext (by simp)]
        using hC0
    | succ n ih =>
      intro hn hle; let s : Fin (T - 1) := ⟨n, by omega⟩
      have hne : s ≠ s₀ := Fin.ne_of_lt (Fin.mk_lt_of_lt_val (by omega))
      have ih_s : C (stepCurrIdx s) = zStar.cov (stepCurrIdx s) := by
        simpa [show stepCurrIdx s = ⟨n, by omega⟩ from Fin.ext (by simp [s])] using
          ih (by omega) (by omega)
      rw [show (⟨n + 1, hn⟩ : Fin T) = stepNextIdx s from Fin.ext (by simp [s]),
        hstepC s, ih_s, ← hw_cov, hw.cov_step s]; simp [Ks, Qs, hne]
  let P := udcKKTCostate sys ref γ zStar; let E := C - zStar.cov
  have hzY : ∀ s,
      zStar.Y s = w.K s * zStar.cov (stepCurrIdx s) * (w.K s)ᵀ + w.covU s := fun s ↦ by
    dsimp only [w]; simpa only [UDCFeedbackTrajectory.toLifted_Y,
      UDCLiftedTrajectory.toFeedback_cov] using
      congrFun (congrArg UDCLiftedTrajectory.Y hzStar.feasible.toLifted_toFeedback.symm) s
  have htel : (∑ s, ((P (stepNextIdx s) * E (stepNextIdx s)).trace -
        (P (stepCurrIdx s) * E (stepCurrIdx s)).trace)) =
      (P (terminalIdx T) * E (terminalIdx T)).trace := by
    let g : ℕ → ℝ := fun n ↦ if hn : n < T then (P ⟨n, hn⟩ * E ⟨n, hn⟩).trace else 0
    have h1 : ∀ s : Fin (T - 1), (P (stepNextIdx s) * E (stepNextIdx s)).trace -
        (P (stepCurrIdx s) * E (stepCurrIdx s)).trace = g (s.val + 1) - g s.val := fun s ↦ by
      simp [g, show s.val + 1 < T by omega, show s.val < T by omega,
        show stepNextIdx s = ⟨s.val + 1, by omega⟩ from Fin.ext (val_stepNextIdx s),
        show stepCurrIdx s = ⟨s.val, by omega⟩ from Fin.ext (val_stepCurrIdx s)]
    simp_rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i), Finset.sum_range_sub]
    simp only [g, Nat.sub_lt (NeZero.pos T) Nat.zero_lt_one, NeZero.pos T, ↓reduceDIte,
      show (⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.zero_lt_one⟩ : Fin T) = terminalIdx T from
        Fin.ext (val_terminalIdx T).symm,
      show (⟨0, NeZero.pos T⟩ : Fin T) = initialIdx T from Fin.ext (val_initialIdx T).symm,
      show E (initialIdx T) = 0 from sub_eq_zero.mpr hC0, Matrix.mul_zero, trace_zero, sub_zero]
  have hstep : ∀ s, ((P (stepNextIdx s) * E (stepNextIdx s)).trace -
        (P (stepCurrIdx s) * E (stepCurrIdx s)).trace) + (z.Y s - zStar.Y s).trace =
      if s = s₀ then (z.Y s₀ - zStar.Y s₀).trace + (P (stepNextIdx s₀) * E (stepNextIdx s₀)).trace
      else 0 := fun s ↦ by
    by_cases hs : s = s₀
    · subst hs; simp [show E (stepCurrIdx s) = 0 from sub_eq_zero.mpr hC_s₀]; ring
    · let WK := sys.A + sys.B * w.K s; let Es := E (stepCurrIdx s)
      have hE_s : E (stepNextIdx s) = WK * Es * WKᵀ := by
        dsimp only [E, Pi.sub_apply, WK, Es]; rw [hstepC s, ← hw_cov, hw.cov_step s, hw_cov]
        simp only [Ks, Qs, hs, ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul]; abel
      have hY_s : (z.Y s - zStar.Y s).trace = ((w.K s)ᵀ * w.K s * Es).trace := by
        dsimp only [z, E, Pi.sub_apply, Es]; rw [hzY s]
        simp only [Ks, Qs, hs, ↓reduceIte, add_sub_add_right_eq_sub]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, trace_mul_comm, Matrix.mul_assoc]
      have hP_s : P (stepCurrIdx s) = (w.K s)ᵀ * w.K s + WKᵀ * P (stepNextIdx s) * WK := by
        dsimp only [P, WK]; rw [udcKKTCostate_stepCurrIdx,
          ← UDCLiftedTrajectory.toFeedback_K_of_posDef zStar (hpd (stepCurrIdx s))]
      have hcyc : (P (stepNextIdx s) * (WK * Es * WKᵀ)).trace =
          ((WKᵀ * P (stepNextIdx s) * WK) * Es).trace := by
        rw [← Matrix.mul_assoc (P _), trace_mul_comm _ WKᵀ, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs, hE_s, hY_s, hP_s, hcyc,
        Matrix.add_mul ((w.K s)ᵀ * w.K s), trace_add]; ring
  have hsum_eq : (∑ s, (z.Y s - zStar.Y s).trace) +
      (P (terminalIdx T) * E (terminalIdx T)).trace =
      (z.Y s₀ - zStar.Y s₀).trace + (P (stepNextIdx s₀) * E (stepNextIdx s₀)).trace := by
    rw [← htel, add_comm, ← Finset.sum_add_distrib]
    simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let dY := z.Y s₀ - zStar.Y s₀; let dS := z.S s₀ - zStar.S s₀
  have hdY : dY = K * Cs₀ * Kᵀ + Q - (w.K s₀ * Cs₀ * (w.K s₀)ᵀ + w.covU s₀) := by
    dsimp only [dY, z]; rw [hzY s₀, hC_s₀]; simp [Ks, Qs, Cs₀]
  have hdS : dS = (K - w.K s₀) * Cs₀ := by
    have hzS := congrFun (congrArg UDCLiftedTrajectory.S
      hzStar.feasible.toLifted_toFeedback.symm) s₀; rw [UDCFeedbackTrajectory.toLifted_S,
      hw_cov] at hzS; change Ks s₀ * C (stepCurrIdx s₀) - zStar.S s₀ = _
    rw [hzS, hC_s₀]; simp only [Ks, ↓reduceIte, Matrix.sub_mul]; rfl
  have hE_s₀ : E (stepNextIdx s₀) =
      sys.B * dS * sys.Aᵀ + (sys.B * dS * sys.Aᵀ)ᵀ + sys.B * dY * sys.Bᵀ := by
    change z.cov (stepNextIdx s₀) - zStar.cov (stepNextIdx s₀) = _
    rw [hz.cov_step s₀, hzStar.feasible.cov_step s₀,
      show z.cov (stepCurrIdx s₀) = zStar.cov (stepCurrIdx s₀) from hC_s₀]; dsimp only [dY, dS]
    simp only [Matrix.mul_sub, Matrix.sub_mul, transpose_sub, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]; abel
  let L₀ := udcKKTL sys ref γ zStar s₀
  have hL_sym : L₀ᵀ = L₀ := transpose_udcKKTL sys ref γ hzStar.posDef_cov_term.isHermitian s₀
  have htY : dY.trace + (-L₀ * (sys.B * dY * sys.Bᵀ)).trace =
      (udcKKTM00 sys ref γ zStar s₀ * dY).trace := by
    have hc : (L₀ * (sys.B * dY * sys.Bᵀ)).trace = (sys.Bᵀ * L₀ * sys.B * dY).trace := by
      simpa only [Matrix.mul_assoc] using trace_mul_comm (L₀ * (sys.B * dY)) sys.Bᵀ
    rw [Matrix.neg_mul, trace_neg, hc, udcKKTM00_apply, Matrix.sub_mul, Matrix.one_mul,
      trace_sub dY (sys.Bᵀ * udcKKTL sys ref γ zStar s₀ * sys.B * dY)]; dsimp only [L₀]; ring
  have htS1 : (-L₀ * (sys.B * dS * sys.Aᵀ)).trace =
      ((udcKKTM01 sys ref γ zStar s₀)ᵀ * dS).trace := by
    have hc : (L₀ * (sys.B * dS * sys.Aᵀ)).trace = (sys.Aᵀ * L₀ * sys.B * dS).trace := by
      simpa only [Matrix.mul_assoc] using trace_mul_comm (L₀ * (sys.B * dS)) sys.Aᵀ
    rw [Matrix.neg_mul, trace_neg, hc, udcKKTM01_apply, transpose_neg, transpose_mul,
      transpose_mul, hL_sym, transpose_transpose, Matrix.neg_mul, trace_neg]
    dsimp only [L₀]; simp only [Matrix.mul_assoc]
  have htS2 : (-L₀ * (sys.B * dS * sys.Aᵀ)ᵀ).trace =
      ((udcKKTM01 sys ref γ zStar s₀)ᵀ * dS).trace :=
    (trace_mul_transpose_of_symm (by rw [transpose_neg, hL_sym])).trans htS1
  change 0 ≤ (∑ s, _) + (P _ * E _).trace at hstat
  rw [hsum_eq, show z.Y s₀ - zStar.Y s₀ = dY from rfl, hE_s₀,
    show P (stepNextIdx s₀) = -L₀ by simp [P, L₀], Matrix.mul_add, Matrix.mul_add, trace_add,
    trace_add, htS1, htS2] at hstat; rw [← hdY, ← hdS]; linarith [htY]
/-- **Full KKT optimality conditions for the lifted UDC SDP**: for any global minimizer `zStar` of
`udcLiftedCost ref γ` over `IsPosDefEndpointUDCLifted sys` with positive-definite covariances,
`(udcKKTL, udcKKTM)` satisfies symmetry, dual PSD, stationarity, and complementary slackness. -/
theorem udc_kkt_conditions_of_posDef_cov [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) {zStar : UDCLiftedTrajectory d d' T}
    (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z)
    (hpd : ∀ t : Fin T, (zStar.cov t).PosDef) (s : Fin (T - 1)) :
    (udcKKTL sys ref γ zStar s)ᵀ = udcKKTL sys ref γ zStar s ∧
      (udcKKTM00 sys ref γ zStar s).PosSemidef ∧ (udcKKTM sys ref γ zStar s).PosSemidef ∧
      sys.Bᵀ * udcKKTL sys ref γ zStar s * sys.A + udcKKTM01 sys ref γ zStar s = 0 ∧
      1 - sys.Bᵀ * udcKKTL sys ref γ zStar s * sys.B - udcKKTM00 sys ref γ zStar s = 0 ∧
      -udcKKTCostate sys ref γ zStar (stepCurrIdx s) -
          sys.Aᵀ * udcKKTL sys ref γ zStar s * sys.A - udcKKTM11 sys ref γ zStar s = 0 ∧
      udcKKTM sys ref γ zStar s *
        fromBlocks (zStar.Y s) (zStar.S s) (zStar.S s)ᵀ (zStar.cov (stepCurrIdx s)) = 0 := by
  let w := zStar.toFeedback; have hw : IsFeasibleUDCFeedback sys w := hzStar.toFeedback
  let Cs := zStar.cov (stepCurrIdx s); let Ks := w.K s; let Δs := w.covU s
  let L := udcKKTL sys ref γ zStar s; let M00 := udcKKTM00 sys ref γ zStar s
  let M01 := udcKKTM01 sys ref γ zStar s; let M10 := udcKKTM10 sys ref γ zStar s
  let M11 := udcKKTM11 sys ref γ zStar s
  have hL_sym : Lᵀ = L := transpose_udcKKTL sys ref γ hzStar.posDef_cov_term.isHermitian s
  have hCs_sym : Csᵀ = Cs := (isHermitian_iff_isSymm.mp (hpd (stepCurrIdx s)).isHermitian).eq
  have hM00_sym : M00ᵀ = M00 := by dsimp only [M00]; rw [udcKKTM00_apply, transpose_sub,
    transpose_one, transpose_mul, transpose_mul, hL_sym, transpose_transpose, Matrix.mul_assoc]
  have hQ_var {Q : Matrix (Fin d') (Fin d') ℝ} (hQ : Q.PosSemidef) :
      0 ≤ (M00 * (Q - Δs)).trace := by
    have hb := single_step_bellman_nonneg ref sys γ hzStar hmin hpd s Ks hQ; dsimp only at hb
    rwa [add_sub_add_left_eq_sub, sub_self, Matrix.zero_mul, Matrix.mul_zero, trace_zero,
      mul_zero, add_zero] at hb
  have hM00_psd : M00.PosSemidef := posSemidef_of_trace_mul_nonneg hM00_sym fun H hH ↦ by
    simpa [Δs] using hQ_var ((hw.posSemidef_covU s).add hH)
  have htr_le : (M00 * Δs).trace ≤ 0 := by
    have h0 := hQ_var PosSemidef.zero; rw [zero_sub, Matrix.mul_neg, trace_neg] at h0; linarith
  have htr_ge : 0 ≤ (M00 * Δs).trace := by
    simpa [Δs] using hQ_var ((hw.posSemidef_covU s).add (hw.posSemidef_covU s))
  have hM00_Δ : M00 * Δs = 0 :=
    mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero hM00_psd (hw.posSemidef_covU s) (by linarith)
  let G := M00 * Ks + M01; let X := G * Cs
  have hquad : ∀ t : ℝ, 0 ≤ -2 * t * (X * Xᵀ).trace + t ^ 2 * (M00 * (X * Cs * Xᵀ)).trace := by
    intro t; have hb := single_step_bellman_nonneg ref sys γ hzStar hmin hpd s (Ks + (-t) • X)
      (hw.posSemidef_covU s); dsimp only at hb
    change 0 ≤ (M00 * (_ - _)).trace + 2 * (M01ᵀ * _).trace at hb
    have h1 : (Ks + (-t) • X) * Cs * (Ks + (-t) • X)ᵀ + Δs - (Ks * Cs * Ksᵀ + Δs) =
        (-t) • (Ks * Cs * Xᵀ + X * Cs * Ksᵀ) + t ^ 2 • (X * Cs * Xᵀ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, transpose_add, transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, show (-t) * (-t) = t ^ 2 by ring, smul_add]; abel
    have htK : (M00 * (X * Cs * Ksᵀ)).trace = (M00 * (Ks * Cs * Xᵀ)).trace := by
      have hT : X * Cs * Ksᵀ = (Ks * Cs * Xᵀ)ᵀ := by
        simp [transpose_mul, hCs_sym, Matrix.mul_assoc]
      rw [hT]; exact trace_mul_transpose_of_symm hM00_sym
    have htM : (M01ᵀ * ((Ks + (-t) • X - Ks) * Cs)).trace = -t * (M01 * (Cs * Xᵀ)).trace := by
      rw [add_sub_cancel_left, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
        ← trace_transpose (M01ᵀ * (X * Cs))]
      simp only [transpose_mul, transpose_transpose, hCs_sym]; rw [trace_mul_comm _ M01]
    have hGX : (M00 * (Ks * Cs * Xᵀ)).trace + (M01 * (Cs * Xᵀ)).trace = (X * Xᵀ).trace := by
      rw [← trace_add]; dsimp only [X, G]; simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [h1, htM, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, trace_add,
      trace_smul, trace_smul, trace_add, smul_eq_mul, smul_eq_mul, htK] at hb
    rwa [show (-t * ((M00 * (Ks * Cs * Xᵀ)).trace + (M00 * (Ks * Cs * Xᵀ)).trace) +
          t ^ 2 * (M00 * (X * Cs * Xᵀ)).trace) + 2 * (-t * (M01 * (Cs * Xᵀ)).trace) =
        -2 * t * (X * Xᵀ).trace + t ^ 2 * (M00 * (X * Cs * Xᵀ)).trace by rw [← hGX]; ring] at hb
  have hX0 : X = 0 := (trace_mul_transpose_self_eq_zero_iff X).mp <| by
    set a := (X * Xᵀ).trace; set b := (M00 * (X * Cs * Xᵀ)).trace
    have ha_nn : 0 ≤ a := by
      simpa [a, Matrix.trace, Matrix.mul_apply, sq] using Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (X i j)
    by_contra hne; have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm hne)
    let t := a / (|b| + 1); have ht_pos : 0 < t := div_pos ha_pos (by positivity)
    have hlt : t * |b| < a := by
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg b]
    nlinarith [hquad t, mul_le_mul_of_nonneg_left (le_abs_self b) ht_pos.le]
  have hK_stat : M00 * Ks + M01 = 0 := by
    have hm := congrArg (· * Cs⁻¹) hX0; dsimp only [X, G] at hm
    rwa [Matrix.mul_assoc, mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (hpd (stepCurrIdx s)).det_pos.ne'), Matrix.mul_one,
      Matrix.zero_mul] at hm
  have hKs : Ks = zStar.S s * Cs⁻¹ :=
    UDCLiftedTrajectory.toFeedback_K_of_posDef zStar (hpd (stepCurrIdx s))
  have hΔs : Δs = zStar.Y s - zStar.S s * Cs⁻¹ * (zStar.S s)ᵀ :=
    UDCLiftedTrajectory.toFeedback_covU_of_posDef zStar (hpd (stepCurrIdx s))
  have hM01_eq : M01 = -(M00 * Ks) := eq_neg_of_add_eq_zero_right hK_stat
  have hM10_eq : M10 = -(Ksᵀ * M00) := by
    dsimp only [M10]; rw [udcKKTM10_apply, show udcKKTM01 sys ref γ zStar s = M01 from rfl,
      hM01_eq, transpose_neg, transpose_mul, hM00_sym]
  have hM11_eq : M11 = Ksᵀ * M00 * Ks := by dsimp only [M11]; rw [udcKKTM11_apply, ← hKs]
  have hM_psd : (udcKKTM sys ref γ zStar s).PosSemidef := by
    let F : Matrix (Fin d' ⊕ Fin d) (Fin d' ⊕ Fin d) ℝ := fromBlocks 1 0 (-Ksᵀ) 0
    have hcong : F * fromBlocks M00 0 0 (0 : Matrix (Fin d) (Fin d) ℝ) * Fᴴ =
        udcKKTM sys ref γ zStar s := by
      rw [udcKKTM_apply]; change _ = fromBlocks M00 M01 M10 M11; rw [hM01_eq, hM10_eq, hM11_eq]
      simp only [F, M00, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
        transpose_one, transpose_zero, transpose_neg, transpose_transpose, fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        add_zero, Matrix.mul_assoc]
    exact hcong ▸ (posSemidef_fromBlocks_zero_iff.mpr
      ⟨hM00_psd, .zero⟩).mul_mul_conjTranspose_same F
  have hstat_cov :
      -udcKKTCostate sys ref γ zStar (stepCurrIdx s) - sys.Aᵀ * L * sys.A - M11 = 0 := by
    have hBLA : sys.Bᵀ * L * sys.A = M00 * Ks := by
      have h := hM01_eq; dsimp only [M01] at h; rwa [udcKKTM01_apply, neg_inj] at h
    have hALB : sys.Aᵀ * L * sys.B = Ksᵀ * M00 := by
      have h := congrArg transpose hBLA; rwa [transpose_mul, transpose_mul, hL_sym,
        transpose_transpose, ← Matrix.mul_assoc, transpose_mul, hM00_sym] at h
    rw [udcKKTCostate_stepCurrIdx, ← hKs,
      show udcKKTCostate sys ref γ zStar (stepNextIdx s) = -L by dsimp only [L]; simp, hM11_eq]
    have hexp : -(Ksᵀ * Ks + (sys.A + sys.B * Ks)ᵀ * (-L) * (sys.A + sys.B * Ks)) -
          sys.Aᵀ * L * sys.A =
        (sys.Aᵀ * L * sys.B) * Ks + Ksᵀ * (sys.Bᵀ * L * sys.A) - Ksᵀ * M00 * Ks := by
      dsimp only [M00, L]; rw [udcKKTM00_apply]; simp only [transpose_add, transpose_mul,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
    rw [hexp, hALB, hBLA]; simp only [Matrix.mul_assoc]; abel
  have hcs : udcKKTM sys ref γ zStar s *
      fromBlocks (zStar.Y s) (zStar.S s) (zStar.S s)ᵀ Cs = 0 := by
    have hM10_K : M10 * Ks + M11 = 0 := by rw [hM10_eq, hM11_eq, Matrix.neg_mul, neg_add_cancel]
    have hM10_Δ : M10 * Δs = 0 := by
      rw [hM10_eq, Matrix.neg_mul, Matrix.mul_assoc, hM00_Δ, Matrix.mul_zero, neg_zero]
    rw [lmi_block_schur_factorization (zStar.Y s) (zStar.S s) (hpd (stepCurrIdx s)),
      ← hΔs, ← hKs, udcKKTM_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hleft : fromBlocks M00 M01 M10 M11 * fromBlocks 1 Ks 0 1 = fromBlocks M00 0 M10 0 := by
      simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero]
      exact congrArg₂ (fromBlocks M00 · M10 ·) hK_stat hM10_K
    have hmid : fromBlocks M00 0 M10 0 * fromBlocks Δs 0 0 Cs = 0 := by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, hM00_Δ, hM10_Δ,
        fromBlocks_zero]
    change fromBlocks M00 M01 M10 M11 * _ * _ * _ = 0; rw [hleft, hmid, Matrix.zero_mul]
  exact ⟨hL_sym, hM00_psd, hM_psd, by rw [udcKKTM01_apply, add_neg_cancel],
    by rw [udcKKTM00_apply, sub_self], hstat_cov, hcs⟩
/-! ### 3. Deterministic policy optimality for UDC -/
/-- **Deterministic policy optimality for the lifted UDC SDP**: if a global minimizer `zStar` of
`udcLiftedCost ref γ` over `IsPosDefEndpointUDCLifted sys` has positive-definite covariances, its
Schur-complement control covariance vanishes at every step (`covU s = 0`). -/
theorem udc_deterministic_policy_of_posDef_cov [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) {zStar : UDCLiftedTrajectory d d' T}
    (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z)
    (hpd : ∀ t : Fin T, (zStar.cov t).PosDef) :
    (∀ s, zStar.Y s - zStar.S s * (zStar.cov (stepCurrIdx s))⁻¹ * (zStar.S s)ᵀ = 0) ∧
      ∀ s, zStar.toFeedback.covU s = 0 := by
  have hzero : ∀ s, zStar.Y s - zStar.S s * (zStar.cov (stepCurrIdx s))⁻¹ * (zStar.S s)ᵀ = 0 := by
    intro s; obtain ⟨hL_sym, _, _, hstat01, hstat00, _, hcs⟩ :=
      udc_kkt_conditions_of_posDef_cov ref sys γ hzStar hmin hpd s
    rw [udcKKTM_apply, udcKKTM10_apply] at hcs
    exact udc_schurSlack_eq_zero_of_kkt sys hL_sym (hpd (stepCurrIdx s)) hcs hstat01 hstat00
  exact ⟨hzero, fun s ↦ by
    rw [UDCLiftedTrajectory.toFeedback_covU_of_posDef zStar (hpd (stepCurrIdx s)), hzero s]⟩
/-- **Deterministic policy optimality for `udcLiftedExtendedCost` minimizers**: any feasible
trajectory `zStar` minimizing `udcLiftedExtendedCost ref γ` over `IsFeasibleUDCLifted sys`
(`0 < γ`) with `(zStar.cov (stepCurrIdx s)).PosDef` for all `s` has zero `covU` at every step. -/
theorem udc_deterministic_policy_of_isMin_extendedCost [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') {γ : ℝ} (hγ : 0 < γ) {zStar : UDCLiftedTrajectory d d' T}
    (hzStarF : IsFeasibleUDCLifted sys zStar)
    (hminExt : ∀ z : UDCLiftedTrajectory d d' T, IsFeasibleUDCLifted sys z →
      udcLiftedExtendedCost ref γ zStar ≤ udcLiftedExtendedCost ref γ z)
    (hpd_step : ∀ s : Fin (T - 1), (zStar.cov (stepCurrIdx s)).PosDef) :
    IsPosDefEndpointUDCLifted sys zStar ∧ (∀ t : Fin T, (zStar.cov t).PosDef) ∧
      (∀ s, zStar.Y s - zStar.S s * (zStar.cov (stepCurrIdx s))⁻¹ * (zStar.S s)ᵀ = 0) ∧
      ∀ s, zStar.toFeedback.covU s = 0 := by
  obtain ⟨z₀, hz₀⟩ := exists_posDefEndpointUDCLifted (T := T) sys
  have hne_top : udcLiftedExtendedCost ref γ zStar ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [udcLiftedExtendedCost_of_posDef ref γ hz₀.posDef_cov_init hz₀.posDef_cov_term]
        exact EReal.coe_ne_top _) (hminExt z₀ hz₀.feasible)
  have hend : (zStar.cov (initialIdx T)).PosDef ∧ (zStar.cov (terminalIdx T)).PosDef := by
    by_contra hnot; exact hne_top (udcLiftedExtendedCost_eq_top_of_not_posDef ref hγ hnot)
  have hzStar : IsPosDefEndpointUDCLifted sys zStar := ⟨hzStarF, hend.1, hend.2⟩
  have hpd : ∀ t : Fin T, (zStar.cov t).PosDef := fun t ↦ by
    by_cases ht : t.val < T - 1
    · simpa [show stepCurrIdx ⟨t.val, ht⟩ = t from Fin.ext (val_stepCurrIdx _)] using
        hpd_step ⟨t.val, ht⟩
    · simpa [show terminalIdx T = t from Fin.ext (by simp; omega)] using hend.2
  have hmin : ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z := fun z hz ↦ by
    have h := hminExt z hz.feasible
    rwa [udcLiftedExtendedCost_of_posDef ref γ hzStar.posDef_cov_init hzStar.posDef_cov_term,
      udcLiftedExtendedCost_of_posDef ref γ hz.posDef_cov_init hz.posDef_cov_term,
      EReal.coe_le_coe_iff] at h
  exact ⟨hzStar, hpd, udc_deterministic_policy_of_posDef_cov ref sys γ hzStar hmin hpd⟩
/-- **Dirac Markov kernel form of the optimal UDC feedback policy**: under the hypotheses of
`udc_deterministic_policy_of_posDef_cov`, `udcAlgorithmPolicy zStar` is a Dirac kernel at every
step `s` and state `x`. -/
theorem udcAlgorithmPolicy_eq_dirac_of_posDef_cov [NeZero T] (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) {zStar : UDCLiftedTrajectory d d' T}
    (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z : UDCLiftedTrajectory d d' T, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z)
    (hpd : ∀ t : Fin T, (zStar.cov t).PosDef) (s : Fin (T - 1)) (x : EuclideanSpace ℝ (Fin d)) :
    udcAlgorithmPolicy zStar s x = Measure.dirac (zStar.v s +
      (zStar.S s * (zStar.cov (stepCurrIdx s))⁻¹).toEuclideanLin (x - zStar.m (stepCurrIdx s))) :=
  by rw [udcAlgorithmPolicy_def, UDCFeedbackTrajectory.policy_apply,
      (udc_deterministic_policy_of_posDef_cov ref sys γ hzStar hmin hpd).2 s,
      UDCLiftedTrajectory.toFeedback_K_of_posDef zStar (hpd (stepCurrIdx s)),
      UDCLiftedTrajectory.toFeedback_m, UDCLiftedTrajectory.toFeedback_v,
      affineGaussianKernel_apply, TauCeti.Probability.multivariateGaussian_zero_right]
/-! ### 4. KKT sign-erratum counterexample, simulation benchmark, and witnesses -/
private lemma std_unit_isMin_udcLifted [NeZero T] {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    let ref := ReferenceGaussianPair.std d; let sys : LinearControlSystem d d := ⟨1, 1, by simp⟩
    let zStar : UDCLiftedTrajectory d d T := ⟨0, fun _ ↦ 1, 0, 0, 0⟩
    IsPosDefEndpointUDCLifted sys zStar ∧ (∀ t : Fin T, (zStar.cov t).PosDef) ∧
      ∀ z : UDCLiftedTrajectory d d T, IsPosDefEndpointUDCLifted sys z →
        udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z := by
  intro ref sys zStar; have hcovα : ref.covα = 1 := rfl; have hcovβ : ref.covβ = 1 := rfl
  have hmα : ref.mα = 0 := rfl; have hmβ : ref.mβ = 0 := rfl
  refine ⟨⟨⟨fun _ ↦ by simp [zStar, sys], fun _ ↦ by simp [zStar, sys],
      fun _ ↦ posSemidef_fromBlocks_zero_iff.mpr ⟨.zero, PosDef.one.posSemidef⟩⟩, .one, .one⟩,
    fun _ ↦ .one, fun z hz ↦ ?_⟩
  have hb₁ := (trace_inv_mul_sub_log_det_bounds ref.hcovα hz.posDef_cov_init).1
  have hbT := (trace_inv_mul_sub_log_det_bounds ref.hcovβ hz.posDef_cov_term).1
  rw [hcovα] at hb₁; rw [hcovβ] at hbT
  simp only [Fintype.card_fin, det_one, log_one, sub_zero] at hb₁ hbT
  have hS_ge : (d : ℝ) ≤ udcEndpointCovCost ref (z.cov (initialIdx T)) (z.cov (terminalIdx T)) :=
    by rw [udcEndpointCovCost_def, hcovα, hcovβ]; linarith
  have hsum_nn : 0 ≤ ∑ s : Fin (T - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace) := Finset.sum_nonneg
    fun s _ ↦ add_nonneg (sq_nonneg _)
      (entry_abs_le_trace_of_posSemidef (lmi_blocks_posSemidef_and_bound hz.feasible s).1).1
  have hM_nn := udcEndpointMeanCost_nonneg ref (z.m (initialIdx T)) (z.m (terminalIdx T))
  have hstar : udcLiftedCost ref γ zStar = (d : ℝ) * γ := by
    rw [udcLiftedCost_def, udcEndpointMeanCost_def, udcEndpointCovCost_def, hcovα, hcovβ, hmα,
      hmβ]; simp [zStar]; ring
  rw [hstar, udcLiftedCost_def]; nlinarith
/-- **Counterexample to the `+ M_t^{00}` sign discrepancy in `\eqref{eq:stationary-cond-S_t}`**:
on `d = d' = 1, T = 2, A = B = 1, γ = 8` with `covα = (4/5) • 1, covβ = 8 • 1`, the global
minimizer `zStar` (`cov = ![1, 4 • 1], S = 1, Y = 1`) satisfies `1 - Bᵀ L B - M00 = 0` under
`(udcKKTL, udcKKTM)`, while no matrices `(L, M)` (regardless of multiplier sign convention) can
simultaneously satisfy `\eqref{eq:complementary-slackness}`, `\eqref{eq:stationary-cond-Y_t}`,
and `1 - Bᵀ L B + M00 = 0`. -/
theorem udcStationaryCond_sign_discrepancy :
    let ref : ReferenceGaussianPair 1 := ⟨1, 1, zero_lt_one, zero_lt_one, 0, 0,
      ((4 : ℝ) / 5) • 1, (8 : ℝ) • 1, PosDef.one.smul (by norm_num), PosDef.one.smul (by norm_num)⟩
    let sys : LinearControlSystem 1 1 := ⟨1, 1, by simp⟩
    let zStar : UDCLiftedTrajectory 1 1 2 := ⟨0, ![1, (4 : ℝ) • 1], 0, fun _ ↦ 1, fun _ ↦ 1⟩
    IsPosDefEndpointUDCLifted sys zStar ∧ (∀ t : Fin 2, (zStar.cov t).PosDef) ∧
      (∀ z : UDCLiftedTrajectory 1 1 2, IsPosDefEndpointUDCLifted sys z →
        udcLiftedCost ref 8 zStar ≤ udcLiftedCost ref 8 z) ∧
      (udcKKTM sys ref 8 zStar 0).PosSemidef ∧
      1 - sys.Bᵀ * udcKKTL sys ref 8 zStar 0 * sys.B - udcKKTM00 sys ref 8 zStar 0 = 0 ∧
      ¬ ∃ (L M00 M01 M10 M11 : Matrix (Fin 1) (Fin 1) ℝ),
          fromBlocks M00 M01 M10 M11 * fromBlocks (zStar.Y 0) (zStar.S 0) (zStar.S 0)ᵀ
            (zStar.cov (stepCurrIdx 0)) = 0 ∧
          sys.Bᵀ * L * sys.A + M01 = 0 ∧ 1 - sys.Bᵀ * L * sys.B + M00 = 0 := by
  intro ref sys zStar
  have hcurr : stepCurrIdx (0 : Fin (2 - 1)) = 0 := rfl
  have hnext : stepNextIdx (0 : Fin (2 - 1)) = 1 := rfl
  have hinit : initialIdx 2 = 0 := rfl; have hterm : terminalIdx 2 = 1 := rfl
  have hpd : ∀ t : Fin 2, (zStar.cov t).PosDef := fun t ↦ by
    fin_cases t <;> simp [zStar, PosDef.one, PosDef.one.smul (by norm_num : (0 : ℝ) < 4)]
  have hlmi : ∀ s : Fin (2 - 1),
      (fromBlocks (zStar.Y s) (zStar.S s) (zStar.S s)ᵀ (zStar.cov (stepCurrIdx s))).PosSemidef :=
    fun s ↦ by
      fin_cases s; refine posSemidef_iff_dotProduct_mulVec.mpr ⟨by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [zStar, hcurr], fun v ↦
        le_trans (sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0))) (le_of_eq ?_)⟩
      simp [zStar, hcurr, dotProduct, mulVec, Fintype.sum_sum_type]; ring
  have hzStar : IsPosDefEndpointUDCLifted sys zStar := ⟨⟨fun _ ↦ by simp [zStar, sys],
    fun s ↦ by fin_cases s; ext i j; fin_cases i; fin_cases j; simp [zStar, sys, hcurr, hnext]
               norm_num, hlmi⟩, hpd _, hpd _⟩
  have hmin : ∀ z : UDCLiftedTrajectory 1 1 2, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref 8 zStar ≤ udcLiftedCost ref 8 z := fun z hz ↦ by
    have hx : 0 < z.cov 0 0 0 := det_fin_one (z.cov 0) ▸ hinit ▸ hz.posDef_cov_init.det_pos
    have hy : 0 < z.cov 1 0 0 := det_fin_one (z.cov 1) ▸ hterm ▸ hz.posDef_cov_term.det_pos
    have hq := (hz.feasible.lmi 0).dotProduct_mulVec_nonneg (Sum.elim 1 (-1))
    have hdyn := congrArg (fun M ↦ M 0 0) (hz.feasible.cov_step 0)
    simp only [sys, hcurr, hnext, star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
      Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      transpose_apply, transpose_one, Matrix.add_apply, mul_one, one_mul] at hq hdyn
    have hlogx := Real.log_le_sub_one_of_pos hx
    have hlogy := Real.log_le_sub_one_of_pos (div_pos hy (by norm_num : (0 : ℝ) < 4))
    rw [Real.log_div hy.ne' (by norm_num)] at hlogy
    have hM := udcEndpointMeanCost_nonneg ref (z.m 0) (z.m 1)
    have hv := sq_nonneg ‖z.v 0‖
    have hstar : udcLiftedCost ref 8 zStar = 8 - 4 * Real.log 4 := by
      rw [udcLiftedCost_def, udcEndpointMeanCost_def, udcEndpointCovCost_def, hinit, hterm]
      simp [zStar, ref, Ring.inverse]; ring
    have hcovα : ref.covα = ((4 : ℝ) / 5) • 1 := rfl
    have hcovβ : ref.covβ = (8 : ℝ) • 1 := rfl
    rw [hstar, udcLiftedCost_def, udcEndpointCovCost_def, hinit, hterm, hcovα, hcovβ,
      show (∑ s : Fin (2 - 1), (‖z.v s‖ ^ 2 + (z.Y s).trace)) = ‖z.v 0‖ ^ 2 + (z.Y 0).trace by
        exact Fin.sum_univ_one _]
    simp only [det_fin_one, trace_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Matrix.inv_def, adjugate_fin_one, Ring.inverse]
    norm_num; linarith
  have hkkt := udc_kkt_conditions_of_posDef_cov ref sys 8 hzStar hmin hpd 0
  refine ⟨hzStar, hpd, hmin, hkkt.2.2.1, hkkt.2.2.2.2.1, ?_⟩
  rintro ⟨L, M00, M01, M10, M11, hcs, h1, h2⟩
  have hblk := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
    M (Sum.inl 0) (Sum.inl 0)) hcs
  have he1 := congrArg (fun M ↦ M 0 0) h1; have he2 := congrArg (fun M ↦ M 0 0) h2
  simp only [zStar, sys, hcurr, Matrix.cons_val_zero, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_one, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, transpose_one,
    Matrix.zero_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq, mul_one,
    one_mul] at hblk he1 he2; linarith
/-- **Unconditional deterministic policy optimality at horizon `T = 2`**: every global minimizer
of `udcLiftedCost` over `IsPosDefEndpointUDCLifted` has `cov t` pos-def and `covU 0 = 0`. -/
theorem udc_deterministic_policy_horizon_two (ref : ReferenceGaussianPair d)
    (sys : LinearControlSystem d d') (γ : ℝ) {zStar : UDCLiftedTrajectory d d' 2}
    (hzStar : IsPosDefEndpointUDCLifted sys zStar)
    (hmin : ∀ z : UDCLiftedTrajectory d d' 2, IsPosDefEndpointUDCLifted sys z →
      udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z) :
    (∀ t : Fin 2, (zStar.cov t).PosDef) ∧
      zStar.Y 0 - zStar.S 0 * (zStar.cov (stepCurrIdx 0))⁻¹ * (zStar.S 0)ᵀ = 0 ∧
      zStar.toFeedback.covU 0 = 0 := by
  have hpd : ∀ t : Fin 2, (zStar.cov t).PosDef := fun t ↦ by
    fin_cases t <;> [simpa [show initialIdx 2 = (0 : Fin 2) from Fin.ext (by simp)] using
      hzStar.posDef_cov_init; simpa [show terminalIdx 2 = (1 : Fin 2) from Fin.ext (by simp)]
      using hzStar.posDef_cov_term]
  obtain ⟨hschur, hcovU⟩ := udc_deterministic_policy_of_posDef_cov ref sys γ hzStar hmin hpd
  exact ⟨hpd, hschur 0, hcovU 0⟩
/-- One-dimensional unbalanced Gaussian reference pair `α = 1.0 N(-4.0, 0.9²)`,
`β = 0.4 N(4.0, 0.6²)` from the UDC numerical simulation benchmark. -/
noncomputable def udcSimRef : ReferenceGaussianPair 1 := ⟨1.0, 0.4, by norm_num, by norm_num,
  WithLp.toLp 2 fun _ ↦ -4.0, WithLp.toLp 2 fun _ ↦ 4.0, ((0.9 : ℝ) ^ 2) • 1, ((0.6 : ℝ) ^ 2) • 1,
  PosDef.one.smul (by norm_num), PosDef.one.smul (by norm_num)⟩
/-- One-dimensional scalar integrator control system `A = 1`, `B = 1`. -/
def udcSimSys : LinearControlSystem 1 1 := ⟨1, 1, by simp⟩
/-- State-transition matrix of `udcSimSys`. -/
@[simp, grind =] theorem udcSimSys_A : udcSimSys.A = 1 := by rfl
/-- Control-input matrix of `udcSimSys`. -/
@[simp, grind =] theorem udcSimSys_B : udcSimSys.B = 1 := by rfl
/-- **Existence of a deterministic globally optimal UDC policy on `(udcSimRef, udcSimSys)`**: for
`0 < γ` at `T = 2`, `exists_minimizer_udcLifted` yields a deterministic global minimizer. -/
theorem udcSim_exists_deterministic_optimal {γ : ℝ} (hγ : 0 < γ) :
    ∃ zStar : UDCLiftedTrajectory 1 1 2,
      IsPosDefEndpointUDCLifted udcSimSys zStar ∧ (∀ t : Fin 2, (zStar.cov t).PosDef) ∧
      zStar.toFeedback.covU 0 = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), udcAlgorithmPolicy zStar 0 x = Measure.dirac (zStar.v 0 +
        (zStar.S 0 * (zStar.cov (stepCurrIdx 0))⁻¹).toEuclideanLin
          (x - zStar.m (stepCurrIdx 0)))) ∧
      IsAdmissibleUDC udcSimSys (udcAlgorithmInit udcSimRef γ zStar) (udcAlgorithmPolicy zStar) ∧
      ∀ (p1 : Measure (EuclideanSpace ℝ (Fin 1))) (U : ControlPolicy 1 1 2),
        IsAdmissibleUDC udcSimSys p1 U →
        udcObjective udcSimRef udcSimSys γ (udcAlgorithmInit udcSimRef γ zStar)
          (udcAlgorithmPolicy zStar) ≤ udcObjective udcSimRef udcSimSys γ p1 U := by
  obtain ⟨zStar, hzStar, _, hmin⟩ := exists_minimizer_udcLifted (T := 2) udcSimRef udcSimSys hγ
  obtain ⟨hpd, _, hcovU⟩ := udc_deterministic_policy_horizon_two udcSimRef udcSimSys γ hzStar hmin
  obtain ⟨hadm, _, _, hopt⟩ := udcAlgorithm_optimal udcSimRef udcSimSys hγ hzStar hmin
  exact ⟨zStar, hzStar, hpd, hcovU,
    udcAlgorithmPolicy_eq_dirac_of_posDef_cov udcSimRef udcSimSys γ hzStar hmin hpd 0, hadm, hopt⟩
/-- **Multi-step 2D witness (`d = d' = 2`, `T = 3`)**: on `ReferenceGaussianPair.std 2` and
`A = B = I₂` (`0 < γ`), `⟨0, 1, 0, 0, 0⟩` satisfies `udc_deterministic_policy_of_posDef_cov`. -/
theorem udc_deterministic_nonvacuous_horizon_three {γ : ℝ} (hγ : 0 < γ) :
    let ref := ReferenceGaussianPair.std 2; let sys : LinearControlSystem 2 2 := ⟨1, 1, by simp⟩
    ∃ zStar : UDCLiftedTrajectory 2 2 3,
      IsPosDefEndpointUDCLifted sys zStar ∧ (∀ t : Fin 3, (zStar.cov t).PosDef) ∧
      (∀ z : UDCLiftedTrajectory 2 2 3, IsPosDefEndpointUDCLifted sys z →
        udcLiftedCost ref γ zStar ≤ udcLiftedCost ref γ z) ∧
      ∀ s : Fin 2, zStar.toFeedback.covU s = 0 := by
  obtain ⟨hzStar, hpd, hmin⟩ := std_unit_isMin_udcLifted (T := 3) (d := 2) hγ
  exact ⟨⟨0, fun _ ↦ 1, 0, 0, 0⟩, hzStar, hpd, hmin,
    (udc_deterministic_policy_of_posDef_cov _ _ γ hzStar hmin hpd).2⟩
end DeterministicOptimality
end Papers.arxiv_2605_04246
