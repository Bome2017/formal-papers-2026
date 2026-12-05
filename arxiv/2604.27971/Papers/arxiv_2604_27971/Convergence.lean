module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Güttel, Lauri Nyman, "Flexible
   GMRES converges in two phases", arXiv:2604.27971, https://arxiv.org/abs/2604.27971.
   Original paper copyright (c) 2026 Stefan Güttel, Lauri Nyman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27971.Recurrence
public import Papers.arxiv_2604_27971.FgmresProcess

/-!
# Two-Phase Convergence Bounds for Flexible GMRES and FFOM

This module combines the scalar contraction recurrences from
`Papers.«arxiv-2604.27971».Recurrence` with the constructive MGS FGMRES/FFOM identities from
`Papers.«arxiv-2604.27971».FgmresProcess` to establish the convergence bounds of Section 3 of
Güttel and Nyman (2026) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `fgmres_nonbreakdown_of_gammaSeq_lt_one`, `norm_fgmresResidual_le_gammaSeq_mul_of_lt`,
  `norm_fgmresResidual_le_gammaSeq_mul`: recursive inhomogeneous contraction bound
  `‖r_m^{FG}‖ ≤ γ_m ‖r_{m-1}^{FG}‖` and automatic non-breakdown whenever `γ_j < 1`.
* `norm_fgmresResidual_le_omegaSeq_mul_of_le_muThresh`, `norm_fgmresResidual_le_omegaSeq_mul`,
  `isUnit_fgmresH_of_lt_muThresh`, `isUnit_fgmresH_of_le_half`, `fgmresResidual_card_eq_zero`:
  uniform-tolerance recursive contraction `‖r_m^{FG}‖ ≤ ω_m ‖r_{m-1}^{FG}‖`, breakdown-freeness,
  and finite termination in at most `N` steps for `0 < μ ≤ 1 / 2`.
* `norm_fgmresResidual_le_prod_omegaSeq_of_le_muThresh`, `norm_fgmresResidual_le_prod_omegaSeq`,
  `norm_fgmresResidual_le_cheb_bound_of_le_muThresh`, `norm_fgmresResidual_muThresh_le`,
  `norm_fgmresResidual_le_cheb_bound`, `norm_fgmresResidual_le_explicit_bound`,
  `norm_fgmresResidual_half`: product, Chebyshev, characteristic-root (`0 < μ < 1 / 2`), and
  endpoint (`μ = 1 / 2`) a priori residual bounds, together with the threshold extension
  `0 < μ ≤ μ_m`.
* `norm_fgmresResidual_le_local_rate_of_le_muThresh`, `norm_fgmresResidual_le_local_rate`:
  explicit Chebyshev-ratio local contraction rate between successive FGMRES residuals.
* `norm_ffomResidual_le_cheb_bound`, `norm_ffomResidual_le_cheb_bound_of_ne_zero`,
  `norm_ffomResidual_le_explicit_bound`, `norm_ffomResidual_half`: a priori FFOM residual bounds
  assuming `IsUnit (fgmresH A b x₀ P m)` (or nonvanishing `fgmresResidual A b x₀ P m`).
* `exists_fgmres_convergence_witness_fin_three`: concrete `Fin 3` system with non-diagonal
  invertible matrix `A`, nonzero `b`, and genuinely varying invertible preconditioners
  `matrixPrecondSolver M` (`M 0 ≠ M 1`) strictly realizing all main bounds at `μ = 1 / 4`.

## Source correspondence

* `main_rev1.tex` (`arXiv:2604.27971v2`):
  * Section 3.1 (`\label{prop:recurrence_gamma}`): `norm_fgmresResidual_le_gammaSeq_mul`.
  * Section 3.2 (`\label{prop:recurrence}`, `\label{thm:explicit_bound}`, `\eqref{eq:bound}`,
    `\eqref{eq:cheb_bound}`, `\eqref{eq:bound_with_r}`): `norm_fgmresResidual_le_omegaSeq_mul`,
    `norm_fgmresResidual_le_prod_omegaSeq`, `norm_fgmresResidual_le_cheb_bound`,
    `norm_fgmresResidual_le_explicit_bound`, `norm_fgmresResidual_half`.
  * Section 3.3 (`\label{cor:localrate}`, finite termination at step `N`):
    `norm_fgmresResidual_le_local_rate`, `fgmresResidual_card_eq_zero`.
  * Section 3.4 (`\eqref{eq:FFOM_full}`): `norm_ffomResidual_le_cheb_bound`,
    `norm_ffomResidual_le_cheb_bound_of_ne_zero`, `norm_ffomResidual_le_explicit_bound`,
    `norm_ffomResidual_half`.
  * Section 3.5 (poor preconditioners `0 < μ ≤ μ_m`):
    `norm_fgmresResidual_le_cheb_bound_of_le_muThresh`, `norm_fgmresResidual_muThresh_le`.
-/

public section

namespace Papers.arxiv_2604_27971

open scoped Matrix InnerProductSpace

section ConvergenceBounds

variable {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (b x₀ : EuclideanSpace ℂ (Fin N))
  (P : ℕ → EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N))

/-! ### Section 1: Non-Breakdown and the Inhomogeneous `gammaSeq` Recurrence -/

/-- The FGMRES residual norm is unconditionally bounded above by the FFOM residual norm at every
step `m`. -/
theorem norm_fgmresResidual_le_norm_ffomResidual (m : ℕ) :
    ‖fgmresResidual A b x₀ P m‖ ≤ ‖ffomResidual A b x₀ P m‖ := by
  rw [ffomResidual_def, ffomIter_def]
  exact norm_fgmresResidual_le_sub A b x₀ P m (ffomCoeff A b x₀ P m)

/-- If `H_{k+1}` is invertible and the `k`-th subdiagonal norm `h_{k+1, k}` vanishes, then FGMRES
has already converged to residual `0` at step `k + 1`. -/
theorem fgmresResidual_eq_zero_of_isUnit_fgmresH_of_subdiag_eq_zero {k : ℕ}
    (hunit : IsUnit (fgmresH A b x₀ P (k + 1))) (hsub : fgmresSubdiag A b x₀ P k = 0) :
    fgmresResidual A b x₀ P (k + 1) = 0 := by
  let β : ℂ := (‖b - A.toEuclideanLin x₀‖ : ℂ)
  let rhs : EuclideanSpace ℂ (Fin (k + 1)) :=
    WithLp.toLp 2 fun i : Fin (k + 1) ↦ if (i : ℕ) = 0 then β else 0
  let y : EuclideanSpace ℂ (Fin (k + 1)) := ffomCoeff A b x₀ P (k + 1)
  have hdet : IsUnit (fgmresH A b x₀ P (k + 1)).det :=
    (fgmresH A b x₀ P (k + 1)).isUnit_iff_isUnit_det.mp hunit
  have hy_top : (fgmresH A b x₀ P (k + 1)).toEuclideanLin y = rhs := by
    dsimp only [y]
    rw [ffomCoeff_def]
    have hmul : (fgmresH A b x₀ P (k + 1)) * (fgmresH A b x₀ P (k + 1))⁻¹ = 1 :=
      (fgmresH A b x₀ P (k + 1)).mul_nonsing_inv hdet
    have hcomp := congr_arg Matrix.toEuclideanLin hmul
    have happ := LinearMap.congr_fun hcomp rhs
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_one,
      LinearMap.id_apply] using happ
  have hrect_eq : (fgmresRectH A b x₀ P (k + 1)).toEuclideanLin y =
      β • EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℂ) := by
    apply WithLp.ofLp_injective 2
    ext i
    cases i using Fin.lastCases with
    | last =>
      have hne : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) :=
        Fin.ne_of_gt (by simp [Fin.lt_def])
      have hrhs : (β • EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℂ)).ofLp
          (Fin.last (k + 1)) = 0 := by
        simp [EuclideanSpace.single, hne]
      rw [hrhs]
      change ∑ c : Fin (k + 1),
        fgmresRectH A b x₀ P (k + 1) (Fin.last (k + 1)) c * y.ofLp c = 0
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      cases c using Fin.lastCases with
      | last => simp [hsub]
      | cast s => simp
    | cast s =>
      have hs := congr_fun (congr_arg WithLp.ofLp hy_top) s
      change ∑ c : Fin (k + 1), fgmresH A b x₀ P (k + 1) s c * y.ofLp c =
          if (s : ℕ) = 0 then β else 0 at hs
      have hs0 : s.castSucc = (0 : Fin (k + 2)) ↔ (s : ℕ) = 0 := by
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]
      have hleft : ((fgmresRectH A b x₀ P (k + 1)).toEuclideanLin y).ofLp s.castSucc =
          ∑ c : Fin (k + 1), fgmresH A b x₀ P (k + 1) s c * y.ofLp c := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hleft, hs]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply, hs0, smul_eq_mul]
      split_ifs <;> ring
  have hle := norm_fgmresResidual_le_sub A b x₀ P (k + 1) y
  rw [norm_sub_fgmresZ_eq, hrect_eq, sub_self, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

private lemma norm_ffomResidual_le_div_sqrt_of_le {m : ℕ} (hm : 1 ≤ m)
    (hunit : IsUnit (fgmresH A b x₀ P m)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hle : ‖fgmresResidual A b x₀ P m‖ ≤ η * ‖fgmresResidual A b x₀ P (m - 1)‖) :
    ‖ffomResidual A b x₀ P m‖ ≤ ‖fgmresResidual A b x₀ P m‖ / Real.sqrt (1 - η ^ 2) := by
  rw [norm_ffomResidual_eq A b x₀ P hm hunit]
  rcases eq_or_ne (fgmresResidual A b x₀ P m) 0 with hr0 | hr_ne
  · simp [hr0]
  · have hlt : ‖fgmresResidual A b x₀ P m‖ < ‖fgmresResidual A b x₀ P (m - 1)‖ :=
      norm_fgmresResidual_lt_of_isUnit_fgmresH A b x₀ P hm hunit
    have hprev_pos : 0 < ‖fgmresResidual A b x₀ P (m - 1)‖ :=
      lt_of_le_of_lt (norm_nonneg _) hlt
    have hratio_nonneg : 0 ≤ ‖fgmresResidual A b x₀ P m‖ / ‖fgmresResidual A b x₀ P (m - 1)‖ :=
      div_nonneg (norm_nonneg _) hprev_pos.le
    have hratio_le : ‖fgmresResidual A b x₀ P m‖ / ‖fgmresResidual A b x₀ P (m - 1)‖ ≤ η :=
      (div_le_iff₀ hprev_pos).mpr hle
    have hsq_le : (‖fgmresResidual A b x₀ P m‖ / ‖fgmresResidual A b x₀ P (m - 1)‖) ^ 2 ≤ η ^ 2 :=
      pow_le_pow_left₀ hratio_nonneg hratio_le 2
    have hrad_pos : 0 < 1 - η ^ 2 := by nlinarith
    have hsqrt_pos : 0 < Real.sqrt (1 - η ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hsqrt_le : Real.sqrt (1 - η ^ 2) ≤
        Real.sqrt (1 - (‖fgmresResidual A b x₀ P m‖ / ‖fgmresResidual A b x₀ P (m - 1)‖) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    exact div_le_div_of_nonneg_left (norm_nonneg _) hsqrt_pos hsqrt_le

private lemma fgmresResidual_norm_succ_step {k : ℕ} (hunit : IsUnit (fgmresH A b x₀ P k))
    (hk : 1 ≤ k → ‖fgmresResidual A b x₀ P k‖ ≤
      gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) k *
        ‖fgmresResidual A b x₀ P (k - 1)‖)
    (hγk : gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) k < 1) :
    ‖fgmresResidual A b x₀ P (k + 1)‖ ≤
      gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) (k + 1) *
        ‖fgmresResidual A b x₀ P k‖ := by
  let rPnorm : ℕ → ℝ := fun i ↦ ‖precondResidual A b x₀ P i‖
  have hγk0 : 0 ≤ gammaSeq rPnorm k := gammaSeq_nonneg fun _ _ ↦ norm_nonneg _
  have hbase : ‖fgmresResidual A b x₀ P (k + 1)‖ ≤
      ‖ffomResidual A b x₀ P k‖ * rPnorm k := by
    simpa [Nat.add_sub_cancel, rPnorm] using
      norm_fgmresResidual_le_norm_ffomResidual_mul_precondResidual A b x₀ P (Nat.succ_pos k) hunit
  cases k with
  | zero =>
    rw [ffomResidual_zero, ← fgmresResidual_zero A b x₀ P] at hbase
    rw [gammaSeq_one]
    linarith [mul_comm ‖fgmresResidual A b x₀ P 0‖ (rPnorm 0)]
  | succ j =>
    have hffom := norm_ffomResidual_le_div_sqrt_of_le A b x₀ P (Nat.succ_pos j) hunit
      hγk0 hγk (hk (Nat.succ_pos j))
    have hmul := mul_le_mul_of_nonneg_right hffom (norm_nonneg (precondResidual A b x₀ P (j + 1)))
    calc
      ‖fgmresResidual A b x₀ P (j + 2)‖
        ≤ ‖ffomResidual A b x₀ P (j + 1)‖ * rPnorm (j + 1) := hbase
      _ ≤ (‖fgmresResidual A b x₀ P (j + 1)‖ /
            Real.sqrt (1 - gammaSeq rPnorm (j + 1) ^ 2)) * rPnorm (j + 1) := hmul
      _ = (rPnorm (j + 1) / Real.sqrt (1 - gammaSeq rPnorm (j + 1) ^ 2)) *
            ‖fgmresResidual A b x₀ P (j + 1)‖ := by ring
      _ = gammaSeq rPnorm (j + 2) * ‖fgmresResidual A b x₀ P (j + 1)‖ := by
          rw [← gammaSeq_succ rPnorm (j + 1)]

private lemma fgmres_nonbreakdown_and_gamma_le_aux (m : ℕ)
    (hγ : ∀ j ≤ m, gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) j < 1) :
    (1 ≤ m → ‖fgmresResidual A b x₀ P m‖ ≤
      gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) m *
        ‖fgmresResidual A b x₀ P (m - 1)‖) ∧
      (fgmresResidual A b x₀ P m = 0 ∨
        (b - A.toEuclideanLin x₀ ≠ 0 ∧ (∀ j < m, fgmresSubdiag A b x₀ P j ≠ 0) ∧
          IsUnit (fgmresH A b x₀ P m))) := by
  let rPnorm : ℕ → ℝ := fun i ↦ ‖precondResidual A b x₀ P i‖
  induction m with
  | zero =>
    refine ⟨fun hm ↦ by omega, ?_⟩
    by_cases h0 : fgmresResidual A b x₀ P 0 = 0
    · exact Or.inl h0
    · refine Or.inr ⟨?_, fun j hj ↦ by omega, isUnit_fgmresH_zero A b x₀ P⟩
      simpa [fgmresResidual_zero] using h0
  | succ k ih =>
    obtain ⟨ih_bound, ih_inv⟩ := ih fun j hj ↦ hγ j (hj.trans (Nat.le_succ k))
    have hstep : ‖fgmresResidual A b x₀ P (k + 1)‖ ≤
        gammaSeq rPnorm (k + 1) * ‖fgmresResidual A b x₀ P k‖ := by
      rcases ih_inv with hrk0 | ⟨_, _, hunit_k⟩
      · have hrk1 : fgmresResidual A b x₀ P (k + 1) = 0 :=
          fgmresResidual_eq_zero_of_le A b x₀ P (Nat.le_succ k) hrk0
        simp [hrk0, hrk1]
      · exact fgmresResidual_norm_succ_step A b x₀ P hunit_k ih_bound (hγ k (Nat.le_succ k))
    refine ⟨fun _ ↦ by simpa [Nat.add_sub_cancel] using hstep, ?_⟩
    by_cases hrk1 : fgmresResidual A b x₀ P (k + 1) = 0
    · exact Or.inl hrk1
    · have hrk_ne : fgmresResidual A b x₀ P k ≠ 0 := fun hrk0 ↦
        hrk1 (fgmresResidual_eq_zero_of_le A b x₀ P (Nat.le_succ k) hrk0)
      rcases ih_inv with hrk0 | ⟨hr0, hsub_k, _⟩
      · exact absurd hrk0 hrk_ne
      · have hrk_pos : 0 < ‖fgmresResidual A b x₀ P k‖ := norm_pos_iff.mpr hrk_ne
        have hγk1 : gammaSeq rPnorm (k + 1) < 1 := hγ (k + 1) (le_refl (k + 1))
        have hlt : ‖fgmresResidual A b x₀ P (k + 1)‖ < ‖fgmresResidual A b x₀ P k‖ :=
          hstep.trans_lt (by nlinarith)
        have hunit1 : IsUnit (fgmresH A b x₀ P (k + 1)) := by
          refine (isUnit_fgmresH_iff_norm_fgmresResidual_lt A b x₀ P (Nat.succ_pos k) hr0
            (by simpa [Nat.add_sub_cancel] using hsub_k)).mpr ?_
          simpa [Nat.add_sub_cancel] using hlt
        refine Or.inr ⟨hr0, fun j hj ↦ ?_, hunit1⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
        · exact hsub_k j hj_lt
        · intro hsub_eq
          exact hrk1 (fgmresResidual_eq_zero_of_isUnit_fgmresH_of_subdiag_eq_zero
            A b x₀ P hunit1 hsub_eq)

/-- Under the strict scalar condition `γ_j < 1` for all `j ≤ m`, if FGMRES has not yet reached
residual zero at step `m`, then `b - A x₀ ≠ 0`, all subdiagonal entries `h_{j+1, j}` (`j < m`) are
nonzero, and `H_m` is invertible. -/
theorem fgmres_nonbreakdown_of_gammaSeq_lt_one {m : ℕ}
    (hγ : ∀ j ≤ m, gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) j < 1)
    (hr : fgmresResidual A b x₀ P m ≠ 0) :
    b - A.toEuclideanLin x₀ ≠ 0 ∧ (∀ j < m, fgmresSubdiag A b x₀ P j ≠ 0) ∧
      IsUnit (fgmresH A b x₀ P m) :=
  ((fgmres_nonbreakdown_and_gamma_le_aux A b x₀ P m hγ).2).resolve_left hr

/-- Generalized recursive `gammaSeq` bound: if `1 ≤ m` and `γ_j < 1` for all strictly earlier steps
`j < m`, then `‖r_m^{FG}‖ ≤ γ_m ‖r_{m-1}^{FG}‖`. -/
theorem norm_fgmresResidual_le_gammaSeq_mul_of_lt {m : ℕ} (hm : 1 ≤ m)
    (hγ : ∀ j < m, gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) j < 1) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) m *
        ‖fgmresResidual A b x₀ P (m - 1)‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one]
  obtain ⟨ih_bound, ih_inv⟩ :=
    fgmres_nonbreakdown_and_gamma_le_aux A b x₀ P k fun j hj ↦ hγ j (Nat.lt_succ_of_le hj)
  rcases ih_inv with hrk0 | ⟨_, _, hunit_k⟩
  · have hrk1 : fgmresResidual A b x₀ P (k + 1) = 0 :=
      fgmresResidual_eq_zero_of_le A b x₀ P (Nat.le_succ k) hrk0
    simp [hrk0, hrk1]
  · exact fgmresResidual_norm_succ_step A b x₀ P hunit_k ih_bound (hγ k (Nat.lt_succ_self k))

/-- Recursive `gammaSeq` bound for FGMRES residuals: for every `1 ≤ m` satisfying `γ_j < 1` for
all `j ≤ m`, `‖r_m^{FG}‖ ≤ γ_m ‖r_{m-1}^{FG}‖`. -/
theorem norm_fgmresResidual_le_gammaSeq_mul {m : ℕ} (hm : 1 ≤ m)
    (hγ : ∀ j ≤ m, gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) j < 1) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      gammaSeq (fun i ↦ ‖precondResidual A b x₀ P i‖) m *
        ‖fgmresResidual A b x₀ P (m - 1)‖ :=
  norm_fgmresResidual_le_gammaSeq_mul_of_lt A b x₀ P hm fun j hj ↦ hγ j hj.le

/-! ### Section 2: Uniform Tolerance Recurrence, Breakdown-Freeness, and Finite Termination -/

/-- Threshold extension of the recursive `omegaSeq` bound: for `1 ≤ m` and `0 < μ ≤ μ_m`, if
`‖r_{j+1}^P‖ ≤ μ` for all `j < m`, then `‖r_m^{FG}‖ ≤ ω_m ‖r_{m-1}^{FG}‖`. -/
theorem norm_fgmresResidual_le_omegaSeq_mul_of_le_muThresh {m : ℕ} (hm : 1 ≤ m) {μ : ℝ}
    (hμ0 : 0 < μ) (hμm : μ ≤ muThresh m)
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤ omegaSeq μ m * ‖fgmresResidual A b x₀ P (m - 1)‖ := by
  let rPnorm : ℕ → ℝ := fun i ↦ ‖precondResidual A b x₀ P i‖
  have hω : ∀ j < m, omegaSeq μ j < 1 := fun j hj ↦
    omegaSeq_lt_one_of_le_muThresh hm hμ0 hμm hj
  have hγ_le : ∀ j ≤ m, gammaSeq rPnorm j ≤ omegaSeq μ j :=
    gammaSeq_le_omegaSeq (fun j hj ↦ ⟨norm_nonneg _, hrP j hj⟩) hω
  have hγ_lt : ∀ j < m, gammaSeq rPnorm j < 1 := fun j hj ↦
    lt_of_le_of_lt (hγ_le j hj.le) (hω j hj)
  calc
    ‖fgmresResidual A b x₀ P m‖
      ≤ gammaSeq rPnorm m * ‖fgmresResidual A b x₀ P (m - 1)‖ :=
        norm_fgmresResidual_le_gammaSeq_mul_of_lt A b x₀ P hm hγ_lt
    _ ≤ omegaSeq μ m * ‖fgmresResidual A b x₀ P (m - 1)‖ :=
        mul_le_mul_of_nonneg_right (hγ_le m (le_refl m)) (norm_nonneg _)

/-- Uniform recursive `omegaSeq` bound on FGMRES residuals: for `1 ≤ m` and `0 < μ ≤ 1 / 2`, if
`‖r_{j+1}^P‖ ≤ μ` for all `j < m`, then `‖r_m^{FG}‖ ≤ ω_m ‖r_{m-1}^{FG}‖`. -/
theorem norm_fgmresResidual_le_omegaSeq_mul {m : ℕ} (hm : 1 ≤ m) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤ omegaSeq μ m * ‖fgmresResidual A b x₀ P (m - 1)‖ :=
  norm_fgmresResidual_le_omegaSeq_mul_of_le_muThresh A b x₀ P hm hμ0
    (hμ1.trans (half_lt_muThresh hm).le) hrP

/-- Below the threshold (`1 ≤ m`, `0 < μ < μ_m`), if `‖r_{j+1}^P‖ ≤ μ` for all `j < m` and the
`m`-th FGMRES residual is nonzero, then `H_m` is invertible and all subdiagonal norms `h_{j+1, j}`
(`j < m`) are nonzero. -/
theorem isUnit_fgmresH_of_lt_muThresh {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ0 : 0 < μ)
    (hμm : μ < muThresh m) (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ)
    (hr : fgmresResidual A b x₀ P m ≠ 0) :
    IsUnit (fgmresH A b x₀ P m) ∧ ∀ j < m, fgmresSubdiag A b x₀ P j ≠ 0 := by
  let rPnorm : ℕ → ℝ := fun i ↦ ‖precondResidual A b x₀ P i‖
  have hω_lt : ∀ j < m, omegaSeq μ j < 1 := fun j hj ↦
    omegaSeq_lt_one_of_le_muThresh hm hμ0 hμm.le hj
  have hω_le : ∀ j ≤ m, omegaSeq μ j < 1 := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hj_lt | rfl
    · exact hω_lt j hj_lt
    · exact omegaSeq_lt_one_of_lt_muThresh hm hμ0 hμm
  have hγ_le : ∀ j ≤ m, gammaSeq rPnorm j ≤ omegaSeq μ j :=
    gammaSeq_le_omegaSeq (fun j hj ↦ ⟨norm_nonneg _, hrP j hj⟩) hω_lt
  have hγ_lt : ∀ j ≤ m, gammaSeq rPnorm j < 1 := fun j hj ↦
    lt_of_le_of_lt (hγ_le j hj) (hω_le j hj)
  obtain ⟨-, hsub, hunit⟩ := fgmres_nonbreakdown_of_gammaSeq_lt_one A b x₀ P hγ_lt hr
  exact ⟨hunit, hsub⟩

/-- Breakdown-freeness for `0 < μ ≤ 1 / 2`: whenever `‖r_{j+1}^P‖ ≤ μ` for all `j < m` and
`fgmresResidual A b x₀ P m ≠ 0`, `H_m` is invertible and all subdiagonal entries `h_{j+1, j}`
(`j < m`) are nonzero. -/
theorem isUnit_fgmresH_of_le_half {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) (hr : fgmresResidual A b x₀ P m ≠ 0) :
    IsUnit (fgmresH A b x₀ P m) ∧ ∀ j < m, fgmresSubdiag A b x₀ P j ≠ 0 := by
  cases m with
  | zero => exact ⟨isUnit_fgmresH_zero A b x₀ P, fun j hj ↦ by omega⟩
  | succ k =>
    exact isUnit_fgmresH_of_lt_muThresh A b x₀ P (Nat.succ_pos k) hμ0
      (hμ1.trans_lt (half_lt_muThresh (Nat.succ_pos k))) hrP hr

/-- Finite termination in at most `N` steps: if `0 < μ ≤ 1 / 2` and `‖r_{j+1}^P‖ ≤ μ` for all
`j < N`, then `fgmresResidual A b x₀ P N = 0`. -/
theorem fgmresResidual_card_eq_zero {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hrP : ∀ j < N, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    fgmresResidual A b x₀ P N = 0 := by
  by_contra hne
  have hr₀ : b - A.toEuclideanLin x₀ ≠ 0 := fun h0 ↦
    hne (fgmresResidual_eq_zero_of_le A b x₀ P (Nat.zero_le N) (by simpa [fgmresResidual_zero]))
  have hsub := (isUnit_fgmresH_of_le_half A b x₀ P hμ0 hμ1 hrP hne).2
  let v : Fin (N + 1) → EuclideanSpace ℂ (Fin N) := fun s ↦ fgmresVVec A b x₀ P s
  have hv_orth : Orthonormal ℂ v := by
    refine ⟨fun s ↦ ?_, fun {s t} hst ↦ ?_⟩
    · exact norm_fgmresVVec_eq_one_of A b x₀ P hr₀ fun r hr ↦ hsub r (lt_of_lt_of_le hr (by omega))
    · exact fgmresVVec_pairwise_orthogonal A b x₀ P (Fin.val_ne_of_ne hst)
  have hcard := hv_orth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

/-! ### Section 3: Explicit Product, Chebyshev, Root, and Poor-Preconditioner Bounds -/

private lemma muThresh_antitoneOn : AntitoneOn muThresh (Set.Ici 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (muThresh_strictAnti ha hlt).le

/-- Product bound up to the threshold `μ_M`: if `1 ≤ M`, `0 < μ ≤ μ_M`, `m ≤ M`, and
`‖r_{j+1}^P‖ ≤ μ` for all `j < m`, then `‖r_m^{FG}‖ ≤ ‖r_0‖ ∏_{j=1}^m ω_j`. -/
theorem norm_fgmresResidual_le_prod_omegaSeq_of_le_muThresh {M : ℕ} (hM : 1 ≤ M) {μ : ℝ}
    (hμ0 : 0 < μ) (hμM : μ ≤ muThresh M) {m : ℕ} (hm : m ≤ M)
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * ∏ j ∈ Finset.Icc 1 m, omegaSeq μ j := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ M := Nat.le_of_succ_le hm
    have ih' := ih hk_le fun j hj ↦ hrP j (hj.trans (Nat.lt_succ_self k))
    have hμk : μ ≤ muThresh (k + 1) :=
      hμM.trans (muThresh_antitoneOn (Nat.succ_pos k) hM hm)
    have hstep := norm_fgmresResidual_le_omegaSeq_mul_of_le_muThresh A b x₀ P
      (Nat.succ_pos k) hμ0 hμk hrP
    rw [Nat.succ_sub_one] at hstep
    have hmul := mul_le_mul_of_nonneg_left ih' (omegaSeq_nonneg hμ0.le (k + 1))
    calc
      ‖fgmresResidual A b x₀ P (k + 1)‖
        ≤ omegaSeq μ (k + 1) * ‖fgmresResidual A b x₀ P k‖ := hstep
      _ ≤ omegaSeq μ (k + 1) *
            (‖fgmresResidual A b x₀ P 0‖ * ∏ j ∈ Finset.Icc 1 k, omegaSeq μ j) := hmul
      _ = ‖fgmresResidual A b x₀ P 0‖ *
            ((∏ j ∈ Finset.Icc 1 k, omegaSeq μ j) * omegaSeq μ (k + 1)) := by ring
      _ = ‖fgmresResidual A b x₀ P 0‖ * ∏ j ∈ Finset.Icc 1 (k + 1), omegaSeq μ j := by
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]

/-- Product bound for `0 < μ ≤ 1 / 2`: if `‖r_{j+1}^P‖ ≤ μ` for all `j < m`, then
`‖r_m^{FG}‖ ≤ ‖r_0‖ ∏_{j=1}^m ω_j`. -/
theorem norm_fgmresResidual_le_prod_omegaSeq {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * ∏ j ∈ Finset.Icc 1 m, omegaSeq μ j := by
  let M := max m 1
  have hM : 1 ≤ M := le_max_right m 1
  exact norm_fgmresResidual_le_prod_omegaSeq_of_le_muThresh A b x₀ P hM hμ0
    (hμ1.trans (half_lt_muThresh hM).le) (le_max_left m 1) hrP

/-- Poor-preconditioner Chebyshev bound: for `1 ≤ m` and `0 < μ ≤ μ_m`, if `‖r_{j+1}^P‖ ≤ μ` for
all `j < m`, then `‖r_m^{FG}‖ ≤ ‖r_0‖ μ^{m/2} / √(U_m(1 / (2μ)))`. -/
theorem norm_fgmresResidual_le_cheb_bound_of_le_muThresh {m : ℕ} (hm : 1 ≤ m) {μ : ℝ}
    (hμ0 : 0 < μ) (hμm : μ ≤ muThresh m) (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ *
        (μ ^ ((m : ℝ) / 2) /
          Real.sqrt ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (1 / (2 * μ)))) := by
  have hprod := norm_fgmresResidual_le_prod_omegaSeq_of_le_muThresh A b x₀ P hm hμ0 hμm
    (le_refl m) hrP
  rwa [prod_omegaSeq_eq_div_sqrt_chebU_of_le_muThresh hm hμ0 hμm (le_refl m)] at hprod

/-- Threshold total contraction bound: at `μ = μ_m` (`1 ≤ m`), if `‖r_{j+1}^P‖ ≤ μ_m` for all
`j < m`, then `‖r_m^{FG}‖ ≤ ‖r_0‖ μ_m^{m/2}`. -/
theorem norm_fgmresResidual_muThresh_le {m : ℕ} (hm : 1 ≤ m)
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ muThresh m) :
    ‖fgmresResidual A b x₀ P m‖ ≤ ‖fgmresResidual A b x₀ P 0‖ * (muThresh m) ^ ((m : ℝ) / 2) := by
  have h := norm_fgmresResidual_le_cheb_bound_of_le_muThresh A b x₀ P hm (muThresh_pos hm)
    (le_refl _) hrP
  rwa [chebU_muThresh_eq_one m, Real.sqrt_one, div_one] at h

/-- Main Chebyshev convergence bound: for `0 < μ ≤ 1 / 2` and any `m : ℕ`, if `‖r_{j+1}^P‖ ≤ μ` for
all `j < m`, then `‖r_m^{FG}‖ ≤ ‖r_0‖ μ^{m/2} / √(U_m(1 / (2μ)))`. -/
theorem norm_fgmresResidual_le_cheb_bound {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ *
        (μ ^ ((m : ℝ) / 2) /
          Real.sqrt ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (1 / (2 * μ)))) := by
  have hprod := norm_fgmresResidual_le_prod_omegaSeq A b x₀ P hμ0 hμ1 hrP
  rwa [prod_omegaSeq_eq_div_sqrt_chebU hμ0 hμ1 m] at hprod

/-- Explicit characteristic-root convergence bound for `0 < μ < 1 / 2`: if `‖r_{j+1}^P‖ ≤ μ` for
all `j < m`, then `‖r_m^{FG}‖ ≤ ‖r_0‖ μ^m √((r_+ - r_-) / (r_+^{m+1} - r_-^{m+1}))`. -/
theorem norm_fgmresResidual_le_explicit_bound {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * μ ^ m *
        Real.sqrt ((rPlus μ - rMinus μ) / (rPlus μ ^ (m + 1) - rMinus μ ^ (m + 1))) := by
  have hprod := norm_fgmresResidual_le_prod_omegaSeq A b x₀ P hμ0 hμ1.le hrP
  rw [prod_omegaSeq_eq_mul_sqrt_rPlus_rMinus hμ0.le hμ1 m, ← mul_assoc] at hprod
  exact hprod

/-- Exact endpoint bound at `μ = 1 / 2`: if `‖r_{j+1}^P‖ ≤ 1 / 2` for all `j < m`, then
`‖r_m^{FG}‖ ≤ ‖r_0‖ (1 / 2)^{m/2} / √(m + 1)`. -/
theorem norm_fgmresResidual_half {m : ℕ}
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ 1 / 2) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * (1 / 2 : ℝ) ^ ((m : ℝ) / 2) / Real.sqrt (m + 1) := by
  have h := norm_fgmresResidual_le_cheb_bound A b x₀ P (by norm_num) (le_refl _) hrP
  have harg : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [harg, Polynomial.Chebyshev.U_eval_one, ← mul_div_assoc] at h
  exact_mod_cast h

/-! ### Section 4: Explicit Local Contraction Rate (`cor:localrate`) -/

/-- Threshold local contraction rate: for `1 ≤ m` and `0 < μ ≤ μ_m`, if `‖r_{j+1}^P‖ ≤ μ` for all
`j < m`, then `‖r_m^{FG}‖ ≤ ‖r_{m-1}^{FG}‖ √μ √(U_{m-1}(1 / (2μ)) / U_m(1 / (2μ)))`. -/
theorem norm_fgmresResidual_le_local_rate_of_le_muThresh {m : ℕ} (hm : 1 ≤ m) {μ : ℝ}
    (hμ0 : 0 < μ) (hμm : μ ≤ muThresh m) (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P (m - 1)‖ *
        (Real.sqrt μ *
          Real.sqrt ((Polynomial.Chebyshev.U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 / (2 * μ)) /
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (1 / (2 * μ)))) := by
  have h := norm_fgmresResidual_le_omegaSeq_mul_of_le_muThresh A b x₀ P hm hμ0 hμm hrP
  rwa [omegaSeq_eq_sqrt_mu_mul_chebU_ratio hm hμ0 hμm, mul_comm] at h

/-- Explicit local contraction rate: for `1 ≤ m` and `0 < μ ≤ 1 / 2`, if `‖r_{j+1}^P‖ ≤ μ` for all
`j < m`, then `‖r_m^{FG}‖ ≤ ‖r_{m-1}^{FG}‖ √μ √(U_{m-1}(1 / (2μ)) / U_m(1 / (2μ)))`. -/
theorem norm_fgmresResidual_le_local_rate {m : ℕ} (hm : 1 ≤ m) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2) (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖fgmresResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P (m - 1)‖ *
        (Real.sqrt μ *
          Real.sqrt ((Polynomial.Chebyshev.U ℝ ((m - 1 : ℕ) : ℤ)).eval (1 / (2 * μ)) /
            (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (1 / (2 * μ)))) :=
  norm_fgmresResidual_le_local_rate_of_le_muThresh A b x₀ P hm hμ0
    (hμ1.trans (half_lt_muThresh hm).le) hrP

/-! ### Section 5: A Priori FFOM Convergence Bounds -/

private lemma norm_ffomResidual_le_div_sqrt_bSeq {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hunit : IsUnit (fgmresH A b x₀ P m))
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖ffomResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * (μ ^ m / Real.sqrt (bSeq μ (m + 1))) := by
  cases m with
  | zero => simp [ffomResidual_zero, fgmresResidual_zero]
  | succ k =>
    have hstep := norm_fgmresResidual_le_omegaSeq_mul A b x₀ P (Nat.succ_pos k) hμ0 hμ1 hrP
    have hinv : (1 / Real.sqrt 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hω_lt : omegaSeq μ (k + 1) < 1 :=
      (omegaSeq_lt_inv_sqrt_two hμ0.le hμ1 (k + 1)).trans hinv
    have hffom := norm_ffomResidual_le_div_sqrt_of_le A b x₀ P (Nat.succ_pos k) hunit
      (omegaSeq_nonneg hμ0.le (k + 1)) hω_lt hstep
    have hfgmres := norm_fgmresResidual_le_prod_omegaSeq A b x₀ P hμ0 hμ1 hrP
    rw [prod_omegaSeq_eq_div_sqrt_bSeq hμ0.le hμ1 (k + 1)] at hfgmres
    have h1sub : 1 - omegaSeq μ (k + 1) ^ 2 = bSeq μ (k + 2) / bSeq μ (k + 1) :=
      one_sub_omegaSeq_sq_eq_bSeq_succ_div_bSeq hμ0.le hμ1 (k + 1)
    have hb1 : 0 < bSeq μ (k + 1) := bSeq_pos_of_le_half hμ0.le hμ1 (k + 1)
    have hrad_pos : 0 < 1 - omegaSeq μ (k + 1) ^ 2 := by nlinarith [omegaSeq_nonneg hμ0.le (k + 1)]
    have hsqrt_pos : 0 < Real.sqrt (1 - omegaSeq μ (k + 1) ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hden :
        Real.sqrt (bSeq μ (k + 1)) * Real.sqrt (1 - omegaSeq μ (k + 1) ^ 2) =
          Real.sqrt (bSeq μ (k + 2)) := by
      rw [h1sub, ← Real.sqrt_mul hb1.le, mul_div_cancel₀ _ hb1.ne']
    calc
      ‖ffomResidual A b x₀ P (k + 1)‖
        ≤ ‖fgmresResidual A b x₀ P (k + 1)‖ / Real.sqrt (1 - omegaSeq μ (k + 1) ^ 2) := hffom
      _ ≤ (‖fgmresResidual A b x₀ P 0‖ * (μ ^ (k + 1) / Real.sqrt (bSeq μ (k + 1)))) /
            Real.sqrt (1 - omegaSeq μ (k + 1) ^ 2) :=
          div_le_div_of_nonneg_right hfgmres hsqrt_pos.le
      _ = ‖fgmresResidual A b x₀ P 0‖ * (μ ^ (k + 1) /
            (Real.sqrt (bSeq μ (k + 1)) * Real.sqrt (1 - omegaSeq μ (k + 1) ^ 2))) := by ring
      _ = ‖fgmresResidual A b x₀ P 0‖ * (μ ^ (k + 1) / Real.sqrt (bSeq μ (k + 2))) := by
          rw [hden]

private lemma pow_div_sqrt_pow_succ_eq_rpow {μ : ℝ} (hμ : 0 < μ) (m : ℕ) :
    μ ^ m / Real.sqrt (μ ^ (m + 1)) = μ ^ (((m : ℝ) - 1) / 2) := by
  have hsqrt : Real.sqrt (μ ^ (m + 1)) = μ ^ (((m : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast μ (m + 1), ← Real.rpow_mul hμ.le]
    push_cast
    ring_nf
  rw [hsqrt, ← Real.rpow_natCast μ m, ← Real.rpow_sub hμ]
  congr 1
  ring

/-- Chebyshev FFOM convergence bound: for `0 < μ ≤ 1 / 2`, whenever `H_m` is invertible and
`‖r_{j+1}^P‖ ≤ μ` for all `j < m`,
`‖r_m^{FF}‖ ≤ ‖r_0‖ μ^{(m-1)/2} / √(U_{m+1}(1 / (2μ)))`. -/
theorem norm_ffomResidual_le_cheb_bound {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hunit : IsUnit (fgmresH A b x₀ P m))
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖ffomResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ *
        (μ ^ (((m : ℝ) - 1) / 2) /
          Real.sqrt ((Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval (1 / (2 * μ)))) := by
  have h := norm_ffomResidual_le_div_sqrt_bSeq A b x₀ P hμ0 hμ1 hunit hrP
  rw [bSeq_eq_chebU hμ0.ne' (m + 1), Real.sqrt_mul (pow_pos hμ0 (m + 1)).le, ← div_div,
    pow_div_sqrt_pow_succ_eq_rpow hμ0 m] at h
  exact h

/-- Chebyshev FFOM convergence bound assuming `fgmresResidual A b x₀ P m ≠ 0` instead of explicit
invertibility of `H_m` (since `0 < μ ≤ 1 / 2` guarantees `IsUnit H_m` automatically). -/
theorem norm_ffomResidual_le_cheb_bound_of_ne_zero {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1 / 2) (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ)
    (hr : fgmresResidual A b x₀ P m ≠ 0) :
    ‖ffomResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ *
        (μ ^ (((m : ℝ) - 1) / 2) /
          Real.sqrt ((Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).eval (1 / (2 * μ)))) :=
  norm_ffomResidual_le_cheb_bound A b x₀ P hμ0 hμ1
    (isUnit_fgmresH_of_le_half A b x₀ P hμ0 hμ1 hrP hr).1 hrP

/-- Explicit characteristic-root FFOM convergence bound for `0 < μ < 1 / 2`: whenever `H_m` is
invertible and `‖r_{j+1}^P‖ ≤ μ` for all `j < m`,
`‖r_m^{FF}‖ ≤ ‖r_0‖ μ^m √((r_+ - r_-) / (r_+^{m+2} - r_-^{m+2}))`. -/
theorem norm_ffomResidual_le_explicit_bound {m : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    (hunit : IsUnit (fgmresH A b x₀ P m))
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ μ) :
    ‖ffomResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * μ ^ m *
        Real.sqrt ((rPlus μ - rMinus μ) / (rPlus μ ^ (m + 2) - rMinus μ ^ (m + 2))) := by
  have h := norm_ffomResidual_le_div_sqrt_bSeq A b x₀ P hμ0 hμ1.le hunit hrP
  have hb_pos : 0 < bSeq μ (m + 1) := bSeq_pos_of_le_half hμ0.le hμ1.le (m + 1)
  have h4 : 0 < 1 - 4 * μ ^ 2 := by nlinarith
  have hdiff_pos : 0 < rPlus μ - rMinus μ := by
    rw [rPlus_sub_rMinus]
    exact Real.sqrt_pos.mpr h4
  have hb_eq := bSeq_eq_rPlus_rMinus hμ0.le hμ1 (m + 1)
  have hnum_pos : 0 < rPlus μ ^ (m + 2) - rMinus μ ^ (m + 2) := by
    rw [hb_eq] at hb_pos
    exact (div_pos_iff_of_pos_right hdiff_pos).mp hb_pos
  rw [div_eq_mul_inv, ← Real.sqrt_inv, hb_eq, inv_div, ← mul_assoc] at h
  exact h

/-- Exact endpoint FFOM bound at `μ = 1 / 2`: whenever `H_m` is invertible and
`‖r_{j+1}^P‖ ≤ 1 / 2` for all `j < m`,
`‖r_m^{FF}‖ ≤ ‖r_0‖ (1 / 2)^{(m - 1) / 2} / √(m + 2)`. -/
theorem norm_ffomResidual_half {m : ℕ} (hunit : IsUnit (fgmresH A b x₀ P m))
    (hrP : ∀ j < m, ‖precondResidual A b x₀ P j‖ ≤ 1 / 2) :
    ‖ffomResidual A b x₀ P m‖ ≤
      ‖fgmresResidual A b x₀ P 0‖ * (1 / 2 : ℝ) ^ (((m : ℝ) - 1) / 2) / Real.sqrt (m + 2) := by
  have h := norm_ffomResidual_le_cheb_bound A b x₀ P (by norm_num) (le_refl _) hunit hrP
  have harg : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [harg, Polynomial.Chebyshev.U_eval_one, ← mul_div_assoc] at h
  have hcast : ((((m + 1 : ℕ) : ℤ) : ℝ) + 1) = (m : ℝ) + 2 := by
    push_cast
    ring
  rwa [hcast] at h

end ConvergenceBounds

/-! ### Section 6: Concrete `Fin 3` Joint Non-Vacuity Witness -/

private lemma isUnit_and_inv_of_mul_eq_one {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ)
    (hMN : M * N = 1) : IsUnit M ∧ M⁻¹ = N := by
  have hdet_mul := congrArg Matrix.det hMN
  rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
  exact ⟨M.isUnit_iff_isUnit_det.mpr (IsUnit.of_mul_eq_one N.det hdet_mul),
    Matrix.inv_eq_right_inv hMN⟩

private lemma eucl3_norm_sq_eq (w : EuclideanSpace ℂ (Fin 3)) :
    ‖w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 + ‖w.ofLp 1‖ ^ 2 + ‖w.ofLp 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

private lemma eucl3_single_ne_zero (i : Fin 3) :
    EuclideanSpace.single i (1 : ℂ) ≠ 0 := by
  intro h
  have hi := congr_fun (congr_arg WithLp.ofLp h) i
  simp [EuclideanSpace.single] at hi

private lemma eucl3_inner_eq (x y : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ x y =
      star (x.ofLp 0) * y.ofLp 0 + star (x.ofLp 1) * y.ofLp 1 + star (x.ofLp 2) * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply]
  ring

/-- Concrete joint non-vacuity witness in dimension `3`: exhibits a non-diagonal invertible matrix
`A : Matrix (Fin 3) (Fin 3) ℂ`, nonzero right-hand side `b`, and genuinely varying invertible
matrix preconditioners `M 0 ≠ M 1` (`P = matrixPrecondSolver M`) satisfying `‖r_{j+1}^P‖ ≤ 1 / 4`
for `j < 2`, `r_1^{FG} ≠ 0`, `IsUnit H_2`, and all main FGMRES and FFOM convergence bounds at
step `m = 2`. -/
theorem exists_fgmres_convergence_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (b : EuclideanSpace ℂ (Fin 3))
      (M : ℕ → Matrix (Fin 3) (Fin 3) ℂ),
      IsUnit A ∧ b ≠ 0 ∧ M 0 ≠ M 1 ∧ (∀ j : ℕ, IsUnit (M j)) ∧
        let P := matrixPrecondSolver M
        let μ : ℝ := 1 / 4
        (∀ j < 2, ‖precondResidual A b 0 P j‖ ≤ μ) ∧
          fgmresResidual A b 0 P 1 ≠ 0 ∧ IsUnit (fgmresH A b 0 P 2) ∧
          ‖fgmresResidual A b 0 P 2‖ ≤ ‖fgmresResidual A b 0 P 0‖ *
            (μ ^ ((2 : ℝ) / 2) /
              Real.sqrt ((Polynomial.Chebyshev.U ℝ (2 : ℤ)).eval (1 / (2 * μ)))) ∧
          ‖fgmresResidual A b 0 P 2‖ ≤ ‖fgmresResidual A b 0 P 0‖ * μ ^ 2 *
            Real.sqrt ((rPlus μ - rMinus μ) / (rPlus μ ^ 3 - rMinus μ ^ 3)) ∧
          ‖ffomResidual A b 0 P 2‖ ≤ ‖fgmresResidual A b 0 P 0‖ *
            (μ ^ (((2 : ℝ) - 1) / 2) /
              Real.sqrt ((Polynomial.Chebyshev.U ℝ (3 : ℤ)).eval (1 / (2 * μ)))) ∧
          ‖fgmresResidual A b 0 P 2‖ ≤ ‖fgmresResidual A b 0 P 1‖ *
            (Real.sqrt μ *
              Real.sqrt ((Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval (1 / (2 * μ)) /
                (Polynomial.Chebyshev.U ℝ (2 : ℤ)).eval (1 / (2 * μ)))) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else if i = 0 ∧ j = 2 then 1 else 0
  let Ainv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else if i = 0 ∧ j = 2 then -1 else 0
  let M0 : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -(1 / 8 : ℂ) else 0
  let M0inv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then (1 / 8 : ℂ) else 0
  let M1 : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else if i = 2 ∧ j = 1 then -(1 / 8 : ℂ) else 0
  let M1inv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else if i = 2 ∧ j = 1 then (1 / 8 : ℂ) else 0
  let M : ℕ → Matrix (Fin 3) (Fin 3) ℂ := fun j ↦ if j = 0 then M0 else M1
  let b : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  have hA_mul : A * Ainv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_three]
  have hM0_mul : M0 * M0inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M0, M0inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hM1_mul : M1 * M1inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M1, M1inv, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨hA_unit, _⟩ := isUnit_and_inv_of_mul_eq_one A Ainv hA_mul
  obtain ⟨hM0_unit, hM0_inv⟩ := isUnit_and_inv_of_mul_eq_one M0 M0inv hM0_mul
  obtain ⟨hM1_unit, hM1_inv⟩ := isUnit_and_inv_of_mul_eq_one M1 M1inv hM1_mul
  have hM_ne : M 0 ≠ M 1 := by
    intro h
    have h10 := congr_fun (congr_fun h 1) 0
    norm_num [M, M0, M1] at h10
  have hM_unit : ∀ j : ℕ, IsUnit (M j) := fun j ↦ by
    cases j with
    | zero => simpa [M] using hM0_unit
    | succ _ => simpa [M] using hM1_unit
  have hb_ne : b ≠ 0 := eucl3_single_ne_zero 0
  let e0 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let z0 : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, (1 / 8 : ℂ), 0]
  let z1 : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 1, (1 / 8 : ℂ)]
  let v : ℕ → EuclideanSpace ℂ (Fin 3)
    | 0 => e0
    | 1 => e1
    | _ => e2
  let z : ℕ → EuclideanSpace ℂ (Fin 3)
    | 0 => z0
    | _ => z1
  let c : ℕ → ℝ := fun _ ↦ 1 / 8
  let P := matrixPrecondSolver M
  have hv0 : v 0 = (‖b - A.toEuclideanLin 0‖ : ℂ)⁻¹ • (b - A.toEuclideanLin 0) := by
    simp [v, b, e0]
  have hz_match : ∀ j < 2, P j (v j) = z j := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [P, matrixPrecondSolver_apply, M, hM0_inv, M0inv, v, z, z0, e0,
          Matrix.toLpLin_apply, Function.swap]
    · apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [P, matrixPrecondSolver_apply, M, hM1_inv, M1inv, v, z, z1, e1,
          Matrix.toLpLin_apply, Function.swap]
  have hAz0 : A.toEuclideanLin z0 = WithLp.toLp 2 ![1, (1 / 8 : ℂ), 0] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [A, z0, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  have hAz1 : A.toEuclideanLin z1 = WithLp.toLp 2 ![(1 / 8 : ℂ), 1, (1 / 8 : ℂ)] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [A, z1, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail]
  have hres_match : ∀ j < 2,
      InnerProductSpace.mgsFinalRes ℂ (fun s : Fin (j + 1) ↦ v s) (A.toEuclideanLin (z j)) =
        (c j : ℂ) • v (j + 1) := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · have hpair : Pairwise fun a b' : Fin 1 ↦ inner ℂ (v a) (v b') = 0 := fun a b' hab ↦ by
        fin_cases a; fin_cases b'; exact absurd rfl hab
      change InnerProductSpace.mgsFinalRes ℂ (fun s : Fin 1 ↦ v s) (A.toEuclideanLin z0) =
        (c 0 : ℂ) • v 1
      rw [InnerProductSpace.mgsFinalRes_eq_sub_sum]
      simp_rw [InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair]
      rw [Fin.sum_univ_one]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [v, hAz0, eucl3_inner_eq, e0, e1, c]
    · have hpair : Pairwise fun a b' : Fin 2 ↦ inner ℂ (v a) (v b') = 0 := by
        intro a b' hab
        fin_cases a <;> fin_cases b'
        · exact absurd rfl hab
        · simp [v, e0, e1, eucl3_inner_eq, EuclideanSpace.single]
        · simp [v, e0, e1, eucl3_inner_eq, EuclideanSpace.single]
        · exact absurd rfl hab
      change InnerProductSpace.mgsFinalRes ℂ (fun s : Fin 2 ↦ v s) (A.toEuclideanLin z1) =
        (c 1 : ℂ) • v 2
      rw [InnerProductSpace.mgsFinalRes_eq_sub_sum]
      simp_rw [InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal hpair]
      rw [Fin.sum_univ_two]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [v, hAz1, eucl3_inner_eq, e0, e1, e2, c]
  have hv_norm : ∀ j < 2, ‖v (j + 1)‖ = 1 := by
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> simp [v, e1, e2]
  obtain ⟨hV_eq, hZ_eq⟩ := fgmresVVec_eq_of_step A b 0 P v z c hv0 hz_match
    (fun _ _ ↦ by norm_num [c]) hv_norm hres_match
  have hrP : ∀ j < 2, ‖precondResidual A b 0 P j‖ ≤ (1 / 4 : ℝ) := by
    intro j hj
    have hVj : fgmresVVec A b 0 P j = v j := hV_eq j hj.le
    have hZj : fgmresZVec A b 0 P j = z j := (hZ_eq j hj).1
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · have hsq : ‖precondResidual A b 0 P 0‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [precondResidual_def, hVj, hZj, eucl3_norm_sq_eq]
        simp [v, z, hAz0, e0, EuclideanSpace.single]
        norm_num
      nlinarith [norm_nonneg (precondResidual A b 0 P 0)]
    · have hsq : ‖precondResidual A b 0 P 1‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [precondResidual_def, hVj, hZj, eucl3_norm_sq_eq]
        simp [v, z, hAz1, e1, EuclideanSpace.single]
        norm_num
      nlinarith [norm_nonneg (precondResidual A b 0 P 1)]
  have hr2_ne : fgmresResidual A b 0 P 2 ≠ 0 := by
    intro h0
    have hcoeff := fgmresResidual_def A b 0 P 2
    rw [fgmresIter_def, Matrix.fgmresUpdate_def, zero_add] at hcoeff
    let y := Matrix.fgmresCoeff (fgmresRectH A b 0 P 2) (‖b - A.toEuclideanLin 0‖ : ℂ)
    have hsub : b = A.toEuclideanLin ((fgmresZ A b 0 P 2).toEuclideanLin y) :=
      sub_eq_zero.mp (hcoeff.symm.trans h0)
    have hZy : (fgmresZ A b 0 P 2).toEuclideanLin y =
        y.ofLp 0 • z0 + y.ofLp 1 • z1 := by
      apply WithLp.ofLp_injective 2
      ext i
      have h0' : fgmresZVec A b 0 P 0 = z0 := (hZ_eq 0 (by omega)).1
      have h1' : fgmresZVec A b 0 P 1 = z1 := (hZ_eq 1 (by omega)).1
      fin_cases i <;>
        (simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0', h1']; ring)
    rw [hZy, map_add, map_smul, map_smul, hAz0, hAz1] at hsub
    have h_coord2 := congr_fun (congr_arg WithLp.ofLp hsub) 2
    have hy1 : y.ofLp 1 = 0 := by
      simpa [b, EuclideanSpace.single] using h_coord2
    have h_coord1 := congr_fun (congr_arg WithLp.ofLp hsub) 1
    have hy0 : y.ofLp 0 = 0 := by
      simpa [b, EuclideanSpace.single, hy1] using h_coord1
    have h_coord0 := congr_fun (congr_arg WithLp.ofLp hsub) 0
    simp [b, EuclideanSpace.single, hy0, hy1] at h_coord0
  have hr1_ne : fgmresResidual A b 0 P 1 ≠ 0 := fun hr1 ↦
    hr2_ne (fgmresResidual_eq_zero_of_le A b 0 P (by omega : 1 ≤ 2) hr1)
  have hunit2 : IsUnit (fgmresH A b 0 P 2) :=
    (isUnit_fgmresH_of_le_half A b 0 P (by norm_num) (by norm_num) hrP hr2_ne).1
  refine ⟨A, b, M, hA_unit, hb_ne, hM_ne, hM_unit, hrP, hr1_ne, hunit2, ?_, ?_, ?_, ?_⟩
  · exact norm_fgmresResidual_le_cheb_bound A b 0 P (by norm_num) (by norm_num) hrP
  · exact norm_fgmresResidual_le_explicit_bound A b 0 P (by norm_num) (by norm_num) hrP
  · exact norm_ffomResidual_le_cheb_bound A b 0 P (by norm_num) (by norm_num) hunit2 hrP
  · exact norm_fgmresResidual_le_local_rate A b 0 P (by omega) (by norm_num) (by norm_num) hrP

end Papers.arxiv_2604_27971
