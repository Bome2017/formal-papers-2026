module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Thinh Do, Trung B. Tran, Jing Sun, Ilya
   Kolmanovsky, "Computationally Efficient Near-Optimal Control for Current Ripple Reduction and
   Optimization of Three-Phase Motors via LMIs", arXiv:2607.01215,
   https://arxiv.org/abs/2607.01215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01215.Defs

/-!
# Structural Properties of the Three-Phase PMSM Model, FCS-MPC, and Quadratic Value Functions

This module establishes the structural properties of the three-phase permanent-magnet synchronous
motor (PMSM) model, finite-control-set inverter transformations, sampled-data tracking-error
dynamics, finite-horizon FCS-MPC attainment, quadratic value function convexity/compactness, and
electric-vehicle (EV) numerical benchmark of Huu-Thinh Do, Trung B. Tran, Jing Sun, and Ilya
Kolmanovsky, *Computationally Efficient Near-Optimal Control for Current Ripple Reduction and
Optimization of Three-Phase Motors via LMIs* (`arXiv:2607.01215`, Section II and Subsection IV-A):

1. **VSI switching states, Clarke transform, and Park rotation**: cardinality `N_level ^ 3` of
   `switchStateSet`, common-mode nullification `stationaryVoltage_const`, fundamental phase-`a`
   norm `norm_stationaryVoltage_e0`, $2\pi$-periodicity, angle addition, $\mathrm{SO}(2)$
   determinant, and Euclidean norm preservation of `parkRotationMatrix` and `rotorVoltage`.
2. **Sampled-data discretization and finite control set**: invertibility `isUnit_pmsmDiscreteB`,
   strict asymmetry `not_isSymm_pmsmDiscreteA` and
   `sub_transpose_pmsmDiscreteA_toEuclideanLin_ne_zero`, non-degeneracy
   `exists_ne_zero_mem_inverterFCS`, and exact cardinality `7` at `N_level = 2`
   (`card_inverterFCS_two`).
3. **Tracking-error equivalence and FCS-MPC attainment**: Euler drift identity
   `pmsmErrorOffset_euler`, exact trajectory shift `pmsmCurrentStep_sub_eq_pmsmErrorStep`,
   angle rollout `stateRollout_pmsmAugStep_snd`, and finite-set minimizer existence
   `exists_isMinOn_fcsMpcCost`.
4. **Quadratic value function structure and EV benchmark**: LMI nonnegativity equivalence
   `QuadValueParam.posSemidef_homogMatrix_iff`, Schur-complement positive definiteness
   `QuadValueParam.posDef_homogMatrix_iff_of_posDef`, global quadratic growth bound, convexity and
   compactness of `omegaDelta`, and the Subsection IV-A EV PMSM benchmark constants and properties.

## Main declarations

- `Papers.arxiv_2607_01215.isSymm_pmsmMatrixB`, `Papers.arxiv_2607_01215.card_switchStateSet`,
  `Papers.arxiv_2607_01215.stationaryVoltage_const`,
  `Papers.arxiv_2607_01215.norm_stationaryVoltage_e0`,
  `Papers.arxiv_2607_01215.parkRotationMatrix_add`,
  `Papers.arxiv_2607_01215.parkRotationMatrix_periodic`,
  `Papers.arxiv_2607_01215.transpose_mul_parkRotationMatrix`,
  `Papers.arxiv_2607_01215.det_parkRotationMatrix`, `Papers.arxiv_2607_01215.norm_rotorVoltage`.
- `Papers.arxiv_2607_01215.isUnit_pmsmDiscreteB`,
  `Papers.arxiv_2607_01215.not_isSymm_pmsmDiscreteA`,
  `Papers.arxiv_2607_01215.sub_transpose_pmsmDiscreteA_toEuclideanLin_ne_zero`,
  `Papers.arxiv_2607_01215.exists_ne_zero_mem_inverterFCS`,
  `Papers.arxiv_2607_01215.card_inverterFCS_two`.
- `Papers.arxiv_2607_01215.pmsmErrorOffset_euler`,
  `Papers.arxiv_2607_01215.pmsmCurrentStep_sub_eq_pmsmErrorStep`,
  `Papers.arxiv_2607_01215.stateRollout_pmsmAugStep_snd`,
  `Papers.arxiv_2607_01215.exists_isMinOn_fcsMpcCost`.
- `Papers.arxiv_2607_01215.QuadValueParam.posSemidef_homogMatrix_iff`,
  `Papers.arxiv_2607_01215.QuadValueParam.posDef_homogMatrix_iff_of_posDef`,
  `Papers.arxiv_2607_01215.QuadValueParam.exists_abs_eval_le_norm_sq`,
  `Papers.arxiv_2607_01215.QuadValueParam.bddBelow_range_eval`,
  `Papers.arxiv_2607_01215.isClosed_omegaDelta`, `Papers.arxiv_2607_01215.convex_omegaDelta`,
  `Papers.arxiv_2607_01215.isCompact_omegaDelta`.
- `Papers.arxiv_2607_01215.evPMSMParams`, `Papers.arxiv_2607_01215.evRefCurrent`,
  `Papers.arxiv_2607_01215.evBusVoltage`, `Papers.arxiv_2607_01215.evSamplingTime`,
  `Papers.arxiv_2607_01215.isUnit_pmsmDiscreteB_ev`,
  `Papers.arxiv_2607_01215.not_isSymm_pmsmDiscreteA_ev`,
  `Papers.arxiv_2607_01215.pmsmErrorOffset_ev_ne_zero`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2607.01215`):
- Section II-A (`\label{sec:prelim}`): `\eqref{eq:dqrmodel_CT}`, `\eqref{eq:swtState_abc}`,
  `\eqref{eq:clrkS}`, `\eqref{eq:clrk}`, `\eqref{eq:motor_discrete}`, `\eqref{eq:fcs_alpha_beta}`.
- Section II-B: `\eqref{eq:org_infty_cost}`, `\eqref{eq:error_dyna}`.
- Section III-B & III-C: `\eqref{eq:basisQuad}`, `\eqref{eq:reducedHatV}`,
  `\eqref{eq:invariant_cond}`.
- Section IV-A (`\label{subsec:numSet}`): EV PMSM numerical setup and `\eqref{eq:FCSMPC}`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2607_01215

/-! ### 1. Matrix Symmetry, Switch-State Counting, Clarke & Park Properties -/

/-- Symmetry of the diagonal continuous-time input matrix `pmsmMatrixB`. -/
theorem isSymm_pmsmMatrixB (p : PMSMParams) : (pmsmMatrixB p).IsSymm :=
  Matrix.isSymm_diagonal _

/-- For `1 ≤ N_level`, membership in `switchStateSet N_level` is equivalent to
`∀ j, S_abc j < N_level`. -/
theorem mem_switchStateSet_iff_lt {N_level : ℕ} (hN : 1 ≤ N_level) {S_abc : Fin 3 → ℕ} :
    S_abc ∈ switchStateSet N_level ↔ ∀ j : Fin 3, S_abc j < N_level := by
  rw [mem_switchStateSet]
  exact forall_congr' fun _ ↦ by omega

/-- For `1 ≤ N_level`, `switchStateSet N_level` has cardinality `N_level ^ 3`. -/
theorem card_switchStateSet {N_level : ℕ} (hN : 1 ≤ N_level) :
    (switchStateSet N_level).card = N_level ^ 3 := by
  rw [switchStateSet_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.card_Icc]
  congr 1
  omega

/-- The all-zero switching state `0` belongs to `switchStateSet N_level` for every `N_level`. -/
theorem zero_mem_switchStateSet (N_level : ℕ) : (0 : Fin 3 → ℕ) ∈ switchStateSet N_level := by simp

/-- `switchStateSet N_level` is nonempty for every `N_level`. -/
theorem switchStateSet_nonempty (N_level : ℕ) : (switchStateSet N_level).Nonempty :=
  ⟨0, zero_mem_switchStateSet N_level⟩

private lemma clarkeMatrix_mulVec_const (r : ℝ) : clarkeMatrix *ᵥ (fun _ : Fin 3 ↦ r) = 0 := by
  ext i
  fin_cases i
  · change (clarkeMatrix *ᵥ fun _ : Fin 3 ↦ r) 0 = 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, clarkeMatrix_zero_zero,
      clarkeMatrix_zero_one, clarkeMatrix_zero_two]
    ring
  · change (clarkeMatrix *ᵥ fun _ : Fin 3 ↦ r) 1 = 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, clarkeMatrix_one_zero,
      clarkeMatrix_one_one, clarkeMatrix_one_two]
    ring

/-- Every common-mode constant switch state `fun _ ↦ c` produces zero stationary-frame voltage. -/
theorem stationaryVoltage_const (V_bus : ℝ) (N_level c : ℕ) :
    stationaryVoltage V_bus N_level (fun _ ↦ c) = 0 := by
  ext i
  rw [stationaryVoltage_apply, inverterGainMatrix_def, Matrix.smul_mulVec,
    clarkeMatrix_mulVec_const, smul_zero]
  rfl

/-- The all-zero switch state `0` produces zero stationary-frame voltage. -/
@[simp, grind =]
theorem stationaryVoltage_zero (V_bus : ℝ) (N_level : ℕ) :
    stationaryVoltage V_bus N_level 0 = 0 :=
  stationaryVoltage_const V_bus N_level 0

/-- For `2 ≤ N_level`, the fundamental phase-`a` switching vector `![1, 0, 0]` produces a
stationary-frame voltage of Euclidean norm `(2 / 3) * |V_bus| / ((N_level : ℝ) - 1)`. -/
theorem norm_stationaryVoltage_e0 {V_bus : ℝ} {N_level : ℕ} (hN : 2 ≤ N_level) :
    ‖stationaryVoltage V_bus N_level ![1, 0, 0]‖ =
      (2 / 3) * |V_bus| / ((N_level : ℝ) - 1) := by
  have hN_pos : 0 < (N_level : ℝ) - 1 := by
    have hN_cast : (2 : ℝ) ≤ (N_level : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hvec :
      inverterGainMatrix V_bus N_level *ᵥ (fun j : Fin 3 ↦ ((![1, 0, 0] j : ℕ) : ℝ)) =
        ![(2 / 3) * V_bus / ((N_level : ℝ) - 1), 0] := by
    ext i
    fin_cases i
    · change (inverterGainMatrix V_bus N_level *ᵥ fun j : Fin 3 ↦ ((![1, 0, 0] j : ℕ) : ℝ)) 0 =
        (2 / 3) * V_bus / ((N_level : ℝ) - 1)
      rw [inverterGainMatrix_def, Matrix.smul_mulVec]
      simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        clarkeMatrix_zero_zero, clarkeMatrix_zero_one, clarkeMatrix_zero_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, Nat.cast_zero, smul_eq_mul]
      ring
    · change (inverterGainMatrix V_bus N_level *ᵥ fun j : Fin 3 ↦ ((![1, 0, 0] j : ℕ) : ℝ)) 1 = 0
      rw [inverterGainMatrix_def, Matrix.smul_mulVec]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [stationaryVoltage_apply, hvec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, abs_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, sq_abs]
  rw [Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
    abs_of_pos hN_pos]

/-- At electrical angle `0`, `parkRotationMatrix 0` is the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem parkRotationMatrix_zero : parkRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Negating the electrical angle transposes `parkRotationMatrix`. -/
theorem parkRotationMatrix_neg (θ : ℝ) : parkRotationMatrix (-θ) = (parkRotationMatrix θ)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Angle-addition group homomorphism law for `parkRotationMatrix`. -/
theorem parkRotationMatrix_add (θ₁ θ₂ : ℝ) :
    parkRotationMatrix (θ₁ + θ₂) = parkRotationMatrix θ₁ * parkRotationMatrix θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- `parkRotationMatrix` is $2\pi$-periodic. -/
theorem parkRotationMatrix_periodic : Function.Periodic parkRotationMatrix (2 * Real.pi) := by
  intro θ; ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_periodic θ, Real.sin_periodic θ]

/-- Orthonormality `(parkRotationMatrix θ)ᵀ * parkRotationMatrix θ = 1`. -/
@[simp, grind =]
theorem transpose_mul_parkRotationMatrix (θ : ℝ) :
    (parkRotationMatrix θ)ᵀ * parkRotationMatrix θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- Orthonormality `parkRotationMatrix θ * (parkRotationMatrix θ)ᵀ = 1`. -/
@[simp, grind =]
theorem parkRotationMatrix_mul_transpose (θ : ℝ) :
    parkRotationMatrix θ * (parkRotationMatrix θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

/-- `parkRotationMatrix θ` lies in $\mathrm{SO}(2)$: its determinant is `1`. -/
@[simp, grind =]
theorem det_parkRotationMatrix (θ : ℝ) : (parkRotationMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [parkRotationMatrix_zero_zero, parkRotationMatrix_zero_one,
    parkRotationMatrix_one_zero, parkRotationMatrix_one_one]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- At angle `0`, `rotorVoltage` is the identity on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem rotorVoltage_zero_angle (u : EuclideanSpace ℝ (Fin 2)) : rotorVoltage 0 u = u := by
  simp [rotorVoltage_apply, Matrix.toEuclideanLin]

/-- Zero stationary voltage maps to zero rotor voltage at every electrical angle. -/
@[simp, grind =]
theorem rotorVoltage_zero_vec (θ : ℝ) : rotorVoltage θ 0 = 0 := by simp [rotorVoltage_apply]

/-- For every stationary voltage vector `u`, `θ ↦ rotorVoltage θ u` is $2\pi$-periodic. -/
theorem rotorVoltage_periodic (u : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun θ ↦ rotorVoltage θ u) (2 * Real.pi) := fun θ ↦ by
  simp only [rotorVoltage_apply, parkRotationMatrix_periodic θ]

/-- The Park rotation `rotorVoltage` preserves the Euclidean $\ell_2$ norm at every `θ`. -/
@[simp, grind =]
theorem norm_rotorVoltage (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ‖rotorVoltage θ u‖ = ‖u‖ := by
  rw [rotorVoltage_apply]
  have hgram :
      (parkRotationMatrix θ)ᵀ * parkRotationMatrix θ =
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp
  simpa [Matrix.toEuclideanLin] using Matrix.norm_toEuclideanLin_eq_of_transpose_mul_self_eq hgram u

/-! ### 2. Sampled-Data Matrices & Finite Control Set Cardinality -/

/-- Symmetry of the diagonal discrete-time input matrix `pmsmDiscreteB`. -/
theorem isSymm_pmsmDiscreteB (p : PMSMParams) (T_s : ℝ) : (pmsmDiscreteB p T_s).IsSymm :=
  (isSymm_pmsmMatrixB p).smul T_s

/-- Closed-form determinant `(pmsmDiscreteB p T_s).det = T_s ^ 2 / (p.L_d * p.L_q)`. -/
theorem det_pmsmDiscreteB (p : PMSMParams) (T_s : ℝ) :
    (pmsmDiscreteB p T_s).det = T_s ^ 2 / (p.L_d * p.L_q) := by
  rw [Matrix.det_fin_two]
  simp only [pmsmDiscreteB_zero_zero, pmsmDiscreteB_zero_one, pmsmDiscreteB_one_zero,
    pmsmDiscreteB_one_one, mul_zero, sub_zero, div_eq_mul_inv, mul_inv]
  ring

/-- For nonzero sampling period and nonzero $d$- and $q$-axis inductances, `pmsmDiscreteB p T_s` is
invertible (`IsUnit`). -/
theorem isUnit_pmsmDiscreteB {p : PMSMParams} {T_s : ℝ} (hTs : T_s ≠ 0) (hLd : p.L_d ≠ 0)
    (hLq : p.L_q ≠ 0) : IsUnit (pmsmDiscreteB p T_s) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_pmsmDiscreteB]
  exact div_ne_zero (pow_ne_zero 2 hTs) (mul_ne_zero hLd hLq)

private lemma pmsmDiscreteA_skew_entry_ne_zero {p : PMSMParams} {T_s : ℝ}
    (hTs : T_s ≠ 0) (hω : p.ω_re ≠ 0) (hLd : 0 < p.L_d) (hLq : 0 < p.L_q) :
    pmsmDiscreteA p T_s 0 1 - pmsmDiscreteA p T_s 1 0 ≠ 0 := by
  rw [pmsmDiscreteA_zero_one, pmsmDiscreteA_one_zero]
  have hfac :
      T_s * (p.ω_re * p.L_q / p.L_d) - T_s * (-p.ω_re * p.L_d / p.L_q) =
        T_s * p.ω_re * (p.L_q / p.L_d + p.L_d / p.L_q) := by ring
  rw [hfac]
  have hpos : 0 < p.L_q / p.L_d + p.L_d / p.L_q := add_pos (div_pos hLq hLd) (div_pos hLd hLq)
  exact mul_ne_zero (mul_ne_zero hTs hω) hpos.ne'

/-- At nonzero sampling time and nonzero electrical rotor speed with positive inductances,
`pmsmDiscreteA p T_s` is strictly non-symmetric. -/
theorem not_isSymm_pmsmDiscreteA {p : PMSMParams} {T_s : ℝ} (hTs : T_s ≠ 0) (hω : p.ω_re ≠ 0)
    (hLd : 0 < p.L_d) (hLq : 0 < p.L_q) : ¬ (pmsmDiscreteA p T_s).IsSymm := by
  intro hSymm
  exact pmsmDiscreteA_skew_entry_ne_zero hTs hω hLd hLq (sub_eq_zero.mpr (hSymm.apply 0 1).symm)

/-- At nonzero sampling time and nonzero electrical rotor speed with positive inductances, the
skew-symmetric part `pmsmDiscreteA p T_s - (pmsmDiscreteA p T_s)ᵀ` maps every nonzero vector `q` to
a nonzero vector. -/
theorem sub_transpose_pmsmDiscreteA_toEuclideanLin_ne_zero {p : PMSMParams} {T_s : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hTs : T_s ≠ 0) (hω : p.ω_re ≠ 0) (hLd : 0 < p.L_d)
    (hLq : 0 < p.L_q) (hq : q ≠ 0) :
    (pmsmDiscreteA p T_s - (pmsmDiscreteA p T_s)ᵀ).toEuclideanLin q ≠ 0 := by
  intro hzero
  have hc : pmsmDiscreteA p T_s 0 1 - pmsmDiscreteA p T_s 1 0 ≠ 0 :=
    pmsmDiscreteA_skew_entry_ne_zero hTs hω hLd hLq
  have h0 : ((pmsmDiscreteA p T_s - (pmsmDiscreteA p T_s)ᵀ).toEuclideanLin q).ofLp 0 = 0 := by
    rw [hzero]; rfl
  have h1 : ((pmsmDiscreteA p T_s - (pmsmDiscreteA p T_s)ᵀ).toEuclideanLin q).ofLp 1 = 0 := by
    rw [hzero]; rfl
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.transpose_apply, sub_self, zero_mul,
    zero_add, add_zero] at h0 h1
  have hq1 : q.ofLp 1 = 0 := (mul_eq_zero.mp h0).resolve_left hc
  have hneg : pmsmDiscreteA p T_s 1 0 - pmsmDiscreteA p T_s 0 1 ≠ 0 := fun h ↦ hc (by linarith)
  have hq0 : q.ofLp 0 = 0 := (mul_eq_zero.mp h1).resolve_left hneg
  apply hq
  ext i; fin_cases i
  · exact hq0
  · exact hq1

/-- The zero stationary voltage vector `0` always belongs to `inverterFCS V_bus N_level`. -/
theorem zero_mem_inverterFCS (V_bus : ℝ) (N_level : ℕ) : 0 ∈ inverterFCS V_bus N_level :=
  mem_inverterFCS.mpr ⟨0, zero_mem_switchStateSet N_level, stationaryVoltage_zero V_bus N_level⟩

/-- The finite control set `inverterFCS V_bus N_level` is nonempty for all `V_bus` and `N_level`. -/
theorem inverterFCS_nonempty (V_bus : ℝ) (N_level : ℕ) : (inverterFCS V_bus N_level).Nonempty :=
  ⟨0, zero_mem_inverterFCS V_bus N_level⟩

/-- Whenever `V_bus ≠ 0` and `2 ≤ N_level`, `inverterFCS V_bus N_level` contains a nonzero
stationary voltage vector. -/
theorem exists_ne_zero_mem_inverterFCS {V_bus : ℝ} {N_level : ℕ} (hV : V_bus ≠ 0)
    (hN : 2 ≤ N_level) : ∃ u ∈ inverterFCS V_bus N_level, u ≠ 0 := by
  refine ⟨stationaryVoltage V_bus N_level ![1, 0, 0], ?_, ?_⟩
  · refine mem_inverterFCS.mpr ⟨![1, 0, 0], mem_switchStateSet.mpr fun j ↦ ?_, rfl⟩
    fin_cases j
    · simp; omega
    · simp
    · simp
  · intro h0
    have hnorm := norm_stationaryVoltage_e0 (V_bus := V_bus) hN
    rw [h0, norm_zero] at hnorm
    have hN_pos : 0 < (N_level : ℝ) - 1 := by
      have hN_cast : (2 : ℝ) ≤ (N_level : ℝ) := Nat.ofNat_le_cast.mpr hN
      linarith
    have hpos : 0 < (2 / 3) * |V_bus| / ((N_level : ℝ) - 1) :=
      div_pos (mul_pos (by norm_num) (abs_pos.mpr hV)) hN_pos
    linarith

private lemma stationaryVoltage_sub_const_of_eq {V_bus : ℝ} {N_level : ℕ} (hV : V_bus ≠ 0)
    (hN : (N_level : ℝ) - 1 ≠ 0) {S₁ S₂ : Fin 3 → ℕ}
    (heq : stationaryVoltage V_bus N_level S₁ = stationaryVoltage V_bus N_level S₂) :
    ∀ i j : Fin 3, (S₁ i : ℝ) - (S₂ i : ℝ) = (S₁ j : ℝ) - (S₂ j : ℝ) := by
  have hgain : V_bus * ((N_level : ℝ) - 1)⁻¹ ≠ 0 := mul_ne_zero hV (inv_ne_zero hN)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  simp only [stationaryVoltage_apply, inverterGainMatrix_def, WithLp.ofLp_toLp, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul] at h0 h1
  have hc0 : (clarkeMatrix *ᵥ fun j ↦ (S₁ j : ℝ)) 0 = (clarkeMatrix *ᵥ fun j ↦ (S₂ j : ℝ)) 0 :=
    mul_left_cancel₀ hgain h0
  have hc1 : (clarkeMatrix *ᵥ fun j ↦ (S₁ j : ℝ)) 1 = (clarkeMatrix *ᵥ fun j ↦ (S₂ j : ℝ)) 1 :=
    mul_left_cancel₀ hgain h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, clarkeMatrix_zero_zero,
    clarkeMatrix_zero_one, clarkeMatrix_zero_two, clarkeMatrix_one_zero, clarkeMatrix_one_one,
    clarkeMatrix_one_two, zero_mul, zero_add] at hc0 hc1
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hd12_mul : (Real.sqrt 3 / 3) * (((S₁ 1 : ℝ) - (S₂ 1 : ℝ)) - ((S₁ 2 : ℝ) - (S₂ 2 : ℝ))) =
      0 := by linarith
  have hd12 : (S₁ 1 : ℝ) - (S₂ 1 : ℝ) = (S₁ 2 : ℝ) - (S₂ 2 : ℝ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd12_mul).resolve_left (div_ne_zero hrt3 (by norm_num)))
  have hd01 : (S₁ 0 : ℝ) - (S₂ 0 : ℝ) = (S₁ 1 : ℝ) - (S₂ 1 : ℝ) := by linarith
  have hbase : ∀ i : Fin 3, (S₁ i : ℝ) - (S₂ i : ℝ) = (S₁ 0 : ℝ) - (S₂ 0 : ℝ) := fun i ↦ by
    fin_cases i
    · rfl
    · exact hd01.symm
    · exact hd12.symm.trans hd01.symm
  intro i j
  rw [hbase i, hbase j]

/-- For a two-level three-phase inverter (`N_level = 2`) with nonzero bus voltage `V_bus ≠ 0`,
`inverterFCS V_bus 2` contains exactly `7` distinct voltage vectors. -/
theorem card_inverterFCS_two {V_bus : ℝ} (hV : V_bus ≠ 0) :
    (inverterFCS V_bus 2).card = 7 := by
  let ones : Fin 3 → ℕ := fun _ ↦ 1
  have hones_mem : ones ∈ switchStateSet 2 := by simp [ones]
  have hzero_erase : (0 : Fin 3 → ℕ) ∈ (switchStateSet 2).erase ones := by
    refine Finset.mem_erase.mpr ⟨fun h01 ↦ ?_, zero_mem_switchStateSet 2⟩
    have h0 := congrFun h01 0; simp [ones] at h0
  have himg_eq :
      inverterFCS V_bus 2 = ((switchStateSet 2).erase ones).image (stationaryVoltage V_bus 2) := by
    rw [inverterFCS_def, ← Finset.insert_erase hones_mem, Finset.image_insert]
    refine Finset.insert_eq_of_mem ?_
    rw [stationaryVoltage_const V_bus 2 1]
    exact Finset.mem_image.mpr ⟨0, hzero_erase, stationaryVoltage_zero V_bus 2⟩
  have hinj :
      Set.InjOn (stationaryVoltage V_bus 2) ((switchStateSet 2).erase ones : Set (Fin 3 → ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rcases Finset.mem_erase.mp hS₁ with ⟨hS₁_ne, hS₁_mem⟩
    rcases Finset.mem_erase.mp hS₂ with ⟨hS₂_ne, hS₂_mem⟩
    have hex₁ : ∃ i : Fin 3, S₁ i = 0 := by
      by_contra! hall; apply hS₁_ne; ext j
      have hle := mem_switchStateSet.mp hS₁_mem j; have hne := hall j; dsimp [ones]; omega
    have hex₂ : ∃ j : Fin 3, S₂ j = 0 := by
      by_contra! hall; apply hS₂_ne; ext j
      have hle := mem_switchStateSet.mp hS₂_mem j; have hne := hall j; dsimp [ones]; omega
    obtain ⟨i₀, hi₀⟩ := hex₁
    obtain ⟨j₀, hj₀⟩ := hex₂
    have hconst := stationaryVoltage_sub_const_of_eq hV (by norm_num : ((2 : ℕ) : ℝ) - 1 ≠ 0) heq
    ext k
    have hki := hconst k i₀
    have hkj := hconst k j₀
    rw [hi₀, Nat.cast_zero, zero_sub] at hki
    rw [hj₀, Nat.cast_zero, sub_zero] at hkj
    have hle : (S₁ k : ℝ) - (S₂ k : ℝ) ≤ 0 := by
      rw [hki]; linarith [Nat.cast_nonneg (α := ℝ) (S₂ i₀)]
    have hge : 0 ≤ (S₁ k : ℝ) - (S₂ k : ℝ) := by rw [hkj]; exact Nat.cast_nonneg (S₁ j₀)
    exact Nat.cast_injective (by linarith : (S₁ k : ℝ) = (S₂ k : ℝ))
  rw [himg_eq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hones_mem,
    card_switchStateSet (by omega : 1 ≤ 2)]
  norm_num

/-! ### 3. Tracking Error Equivalence, Rollout & FCS-MPC Attainment -/

/-- Under forward-Euler discretization, `pmsmErrorOffset` equals `T_s` times the continuous-time
open-loop drift `A i_star + E` at reference current `i_star`. -/
theorem pmsmErrorOffset_euler (p : PMSMParams) (T_s : ℝ) (i_star : EuclideanSpace ℝ (Fin 2)) :
    pmsmErrorOffset (pmsmDiscreteA p T_s) (pmsmDiscreteE p T_s) i_star =
      T_s • ((pmsmMatrixA p).toEuclideanLin i_star + pmsmFluxVec p) := by
  rw [pmsmErrorOffset_apply, pmsmDiscreteA_def, pmsmDiscreteE_def, add_sub_cancel_right]
  ext i; simp [Matrix.toEuclideanLin, smul_add]

/-- `pmsmErrorStep` is $2\pi$-periodic in the electrical angle `θ`. -/
theorem pmsmErrorStep_periodic (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar ξ : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun θ ↦ pmsmErrorStep A_d B_d x_bar ξ θ u) (2 * Real.pi) := fun θ ↦ by
  simp only [pmsmErrorStep_apply, rotorVoltage_periodic u θ]

/-- **Exact tracking-error equivalence**: subtracting `i_star` from `pmsmCurrentStep` yields
`pmsmErrorStep` at `ξ = i_r - i_star` with offset `pmsmErrorOffset`. -/
theorem pmsmCurrentStep_sub_eq_pmsmErrorStep (p : PMSMParams) (T_s : ℝ)
    (i_r i_star : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    pmsmCurrentStep p T_s i_r θ u - i_star =
      pmsmErrorStep (pmsmDiscreteA p T_s) (pmsmDiscreteB p T_s)
        (pmsmErrorOffset (pmsmDiscreteA p T_s) (pmsmDiscreteE p T_s) i_star)
        (i_r - i_star) θ u := by
  have hsub :
      (pmsmDiscreteA p T_s - 1).toEuclideanLin i_star =
        (pmsmDiscreteA p T_s).toEuclideanLin i_star - i_star := by
    ext j; simp [Matrix.toEuclideanLin, LinearMap.sub_apply]
  rw [pmsmCurrentStep_apply, pmsmErrorStep_apply, pmsmErrorOffset_apply, map_sub, hsub]
  abel

/-- Along any input sequence `uSeq`, the angle coordinate of `stateRollout` under `pmsmAugStep`
advances affinely as `θ₀ + k * (ω_re * T_s)`. -/
theorem stateRollout_pmsmAugStep_snd (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (ω_re T_s : ℝ) (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (Dynamics.stateRollout (fun _ ↦ pmsmAugStep A_d B_d x_bar ω_re T_s) (ξ₀, θ₀) uSeq k).2 =
      θ₀ + (k : ℝ) * (ω_re * T_s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.stateRollout_succ, pmsmAugStep_apply, ih, Nat.cast_add, Nat.cast_one]; ring

/-- `rippleStageCost` vanishes at zero tracking error. -/
theorem rippleStageCost_zero : rippleStageCost 0 = 0 := by simp

/-- `rippleStageCost` is everywhere nonnegative. -/
theorem rippleStageCost_nonneg (ξ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rippleStageCost ξ :=
  sq_nonneg ‖ξ‖

/-- Inner-product representation `rippleStageCost ξ = ⟪ξ, ξ⟫_ℝ`. -/
theorem rippleStageCost_eq_inner_self (ξ : EuclideanSpace ℝ (Fin 2)) :
    rippleStageCost ξ = ⟪ξ, ξ⟫_ℝ :=
  (real_inner_self_eq_norm_sq ξ).symm

/-- Continuity of `rippleStageCost`. -/
theorem continuous_rippleStageCost : Continuous rippleStageCost := continuous_norm.pow 2

/-- Nonnegativity of the finite-horizon FCS-MPC objective `fcsMpcCost`. -/
theorem fcsMpcCost_nonneg (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (ω_re T_s : ℝ) (N_p : ℕ) (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (uBar : Fin N_p → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ fcsMpcCost A_d B_d x_bar ω_re T_s N_p ξ₀ θ₀ uBar :=
  Finset.sum_nonneg fun _ _ ↦ rippleStageCost_nonneg _

/-- **Existence of an optimal FCS-MPC control sequence**: for every nonempty finite control set
`𝕌 : Finset (EuclideanSpace ℝ (Fin 2))`, `fcsMpcCost` attains its minimum over
`{uBar : Fin N_p → EuclideanSpace ℝ (Fin 2) | ∀ s, uBar s ∈ 𝕌}`. -/
theorem exists_isMinOn_fcsMpcCost (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (ω_re T_s : ℝ) (N_p : ℕ)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))}
    (h𝕌 : 𝕌.Nonempty) :
    ∃ uStar ∈ {uBar : Fin N_p → EuclideanSpace ℝ (Fin 2) | ∀ s, uBar s ∈ 𝕌},
      IsMinOn (fcsMpcCost A_d B_d x_bar ω_re T_s N_p ξ₀ θ₀)
        {uBar : Fin N_p → EuclideanSpace ℝ (Fin 2) | ∀ s, uBar s ∈ 𝕌} uStar := by
  let F : Finset (Fin N_p → EuclideanSpace ℝ (Fin 2)) := Fintype.piFinset fun _ : Fin N_p ↦ 𝕌
  obtain ⟨u₀, hu₀⟩ := h𝕌
  have hF : F.Nonempty := ⟨fun _ ↦ u₀, Fintype.mem_piFinset.mpr fun _ ↦ hu₀⟩
  obtain ⟨uStar, huStarF, hmin⟩ :=
    Finset.exists_min_image F (fcsMpcCost A_d B_d x_bar ω_re T_s N_p ξ₀ θ₀) hF
  exact ⟨uStar, Fintype.mem_piFinset.mp huStarF,
    fun uBar huBar ↦ hmin uBar (Fintype.mem_piFinset.mpr huBar)⟩

/-! ### 4. Quadratic Value Function Structure & Sublevel Set Topology -/

namespace QuadValueParam

/-- Coordinate identification between `QuadValueParam.eval` on `EuclideanSpace ℝ (Fin 2)` and
`Matrix.inhomogQuad` on `Fin 2 → ℝ`. -/
theorem eval_eq_inhomogQuad (Θ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Θ.eval ξ = Matrix.inhomogQuad Θ.P Θ.q.ofLp Θ.r ξ.ofLp := by
  rw [eval_apply, Matrix.inhomogQuad_apply, Matrix.inner_toEuclideanLin_eq_dotProduct]
  have hlin : ⟪Θ.q, ξ⟫_ℝ = Θ.q.ofLp ⬝ᵥ ξ.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hlin]

@[grind =]
theorem zero_eval (ξ : EuclideanSpace ℝ (Fin 2)) : (0 : QuadValueParam).eval ξ = 0 := by
  simp [Matrix.toEuclideanLin]

@[grind =]
theorem add_eval (Θ₁ Θ₂ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (Θ₁ + Θ₂).eval ξ = Θ₁.eval ξ + Θ₂.eval ξ := by
  simp only [eval_eq_inhomogQuad, add_P, add_q, add_r, WithLp.ofLp_add, Matrix.inhomogQuad_add]

@[grind =]
theorem sub_eval (Θ₁ Θ₂ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (Θ₁ - Θ₂).eval ξ = Θ₁.eval ξ - Θ₂.eval ξ := by
  simp only [eval_eq_inhomogQuad, sub_P, sub_q, sub_r, WithLp.ofLp_sub, Matrix.inhomogQuad_sub]

@[grind =]
theorem neg_eval (Θ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (-Θ).eval ξ = -Θ.eval ξ := by
  simp only [eval_eq_inhomogQuad, neg_P, neg_q, neg_r, WithLp.ofLp_neg, Matrix.inhomogQuad_neg]

@[grind =]
theorem smul_eval (c : ℝ) (Θ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (c • Θ).eval ξ = c * Θ.eval ξ := by
  simp only [eval_eq_inhomogQuad, smul_P, smul_q, smul_r, WithLp.ofLp_smul,
    Matrix.inhomogQuad_smul]

/-- Expansion of `Θ.eval (x + y)` when `Θ.P` is symmetric. -/
theorem eval_add_of_isSymm {Θ : QuadValueParam} (hP : Θ.P.IsSymm)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Θ.eval (x + y) =
      ⟪x, Θ.P.toEuclideanLin x⟫_ℝ + 2 * ⟪x, Θ.P.toEuclideanLin y + Θ.q⟫_ℝ + Θ.eval y := by
  simp only [eval_apply, map_add, inner_add_left, inner_add_right]
  rw [Matrix.inner_toEuclideanLin_comm_of_isSymm hP y x, real_inner_comm Θ.q x]
  ring

/-- Every quadratic value function `Θ.eval` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_eval (Θ : QuadValueParam) : Continuous Θ.eval := by
  rw [eval_def]
  have hquad : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ) :=
    continuous_id.inner (LinearMap.continuous_of_finiteDimensional Θ.P.toEuclideanLin)
  have hlin : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 2 * ⟪Θ.q, ξ⟫_ℝ) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  exact (hquad.add hlin).add continuous_const

/-- When `Θ.P` is positive semidefinite, `Θ.eval` is convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_eval {Θ : QuadValueParam} (hP : Θ.P.PosSemidef) :
    ConvexOn ℝ Set.univ Θ.eval := by
  have hSymm : Θ.P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  have hdiff :
      a * Θ.eval x + b * Θ.eval y - Θ.eval (a • x + b • y) =
        a * b * ⟪x - y, Θ.P.toEuclideanLin (x - y)⟫_ℝ := by
    simp only [eval_apply, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [Matrix.inner_sub_toEuclideanLin_sub_of_isSymm hSymm x y,
      Matrix.inner_toEuclideanLin_comm_of_isSymm hSymm y x, hb_eq]
    ring
  have hnonneg : 0 ≤ ⟪x - y, Θ.P.toEuclideanLin (x - y)⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (x - y).ofLp
  have hprod : 0 ≤ a * b * ⟪x - y, Θ.P.toEuclideanLin (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg ha hb) hnonneg
  linarith

/-- `Θ.homogMatrix` is positive semidefinite if and only if `Θ.P` is symmetric and `0 ≤ Θ.eval ξ`
for all `ξ : EuclideanSpace ℝ (Fin 2)`. -/
theorem posSemidef_homogMatrix_iff (Θ : QuadValueParam) :
    Θ.homogMatrix.PosSemidef ↔ Θ.P.IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin 2), 0 ≤ Θ.eval ξ := by
  have hle : Θ.homogMatrix.PosSemidef ↔ (-Θ).homogMatrix ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, homogMatrix_def, homogMatrix_def, neg_P, neg_q, neg_r,
      WithLp.ofLp_neg]
    have hneg :
        -Matrix.homogQuadMatrix (-Θ.P) (-Θ.q.ofLp) (-Θ.r) =
          Matrix.homogQuadMatrix Θ.P Θ.q.ofLp Θ.r := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
    rw [hneg]
  rw [hle, homogMatrix_def, Matrix.homogQuadMatrix_le_zero_iff, neg_P, neg_q, neg_r]
  have hsymm : (-Θ.P).IsSymm ↔ Θ.P.IsSymm := ⟨fun h ↦ neg_neg Θ.P ▸ h.neg, Matrix.IsSymm.neg⟩
  rw [hsymm]
  refine and_congr_right fun _ ↦ ⟨fun h ξ ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h ξ.ofLp
    rwa [WithLp.ofLp_neg, Matrix.inhomogQuad_neg, neg_nonpos, ← eval_eq_inhomogQuad] at hx
  · have hξ := h (WithLp.toLp 2 x)
    rw [eval_eq_inhomogQuad, WithLp.ofLp_toLp] at hξ
    rwa [WithLp.ofLp_neg, Matrix.inhomogQuad_neg, neg_nonpos]

/-- Schur-complement characterization of positive definiteness of `Θ.homogMatrix` when `Θ.P` is
positive definite. -/
theorem posDef_homogMatrix_iff_of_posDef {Θ : QuadValueParam} (hP : Θ.P.PosDef) :
    Θ.homogMatrix.PosDef ↔ 0 < Θ.r - Θ.q.ofLp ⬝ᵥ Θ.P⁻¹ *ᵥ Θ.q.ofLp := by
  let B : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ Θ.q.ofLp i
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ Θ.r
  let α : ℝ := Θ.r - Θ.q.ofLp ⬝ᵥ Θ.P⁻¹ *ᵥ Θ.q.ofLp
  change Θ.homogMatrix.PosDef ↔ 0 < α
  have hEq : Θ.homogMatrix = -Matrix.fromBlocks (-Θ.P) (-B) (-B)ᵀ (-D) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [B, D, Function.swap]
  rw [hEq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hP (-B) (-D)]
  have hschur :
      -((-D) + (-B)ᵀ * Θ.P⁻¹ * (-B)) = Matrix.of fun (_ : Unit) (_ : Unit) ↦ α := by
    ext ⟨⟩ ⟨⟩
    dsimp [α]
    simp only [B, D, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hschur, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, hpos⟩
    have hne : (fun _ : Unit ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h ())
    have h1 := hpos hne
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_unique] using h1
  · intro hr
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext ⟨⟩ ⟨⟩; rfl
    · have hx0 : x default ≠ 0 := fun h0 ↦ hx (funext fun ⟨⟩ ↦ h0)
      have hsq : 0 < x default * x default := mul_self_pos.mpr hx0
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.of_apply]
      have hprod : 0 < α * (x default * x default) := mul_pos hr hsq
      linarith

/-- Sufficient condition for positive definiteness of `Θ.homogMatrix`: if `Θ.P` is positive
definite and `0 < Θ.r - Θ.q.ofLp ⬝ᵥ Θ.P⁻¹ *ᵥ Θ.q.ofLp`, then `Θ.homogMatrix` is positive definite.
-/
theorem posDef_homogMatrix_of_posDef {Θ : QuadValueParam} (hP : Θ.P.PosDef)
    (hr : 0 < Θ.r - Θ.q.ofLp ⬝ᵥ Θ.P⁻¹ *ᵥ Θ.q.ofLp) : Θ.homogMatrix.PosDef :=
  (posDef_homogMatrix_iff_of_posDef hP).mpr hr

/-- Global quadratic growth bound for any `Θ : QuadValueParam`: there exist `C₁, C₀ ≥ 0` such that
`|Θ.eval ξ| ≤ C₁ * ‖ξ‖ ^ 2 + C₀` for all `ξ : EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_abs_eval_le_norm_sq (Θ : QuadValueParam) :
    ∃ C₁ ≥ 0, ∃ C₀ ≥ 0, ∀ ξ : EuclideanSpace ℝ (Fin 2), |Θ.eval ξ| ≤ C₁ * ‖ξ‖ ^ 2 + C₀ := by
  refine ⟨‖Θ.P‖ + 1, by positivity, ‖Θ.q‖ ^ 2 + |Θ.r|, by positivity, fun ξ ↦ ?_⟩
  have htri :
      |Θ.eval ξ| ≤ |⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ| + |2 * ⟪Θ.q, ξ⟫_ℝ| + |Θ.r| := by
    rw [eval_apply]
    linarith [abs_add_le (⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ + 2 * ⟪Θ.q, ξ⟫_ℝ) Θ.r,
      abs_add_le ⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ (2 * ⟪Θ.q, ξ⟫_ℝ)]
  have hquad : |⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ| ≤ ‖Θ.P‖ * ‖ξ‖ ^ 2 := by
    calc |⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ|
        ≤ ‖ξ‖ * ‖Θ.P.toEuclideanLin ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖Θ.P‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le Θ.P ξ) (norm_nonneg ξ)
      _ = ‖Θ.P‖ * ‖ξ‖ ^ 2 := by ring
  have hlin : |2 * ⟪Θ.q, ξ⟫_ℝ| ≤ ‖ξ‖ ^ 2 + ‖Θ.q‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : 2 * |⟪Θ.q, ξ⟫_ℝ| ≤ 2 * (‖Θ.q‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    nlinarith [sq_nonneg (‖ξ‖ - ‖Θ.q‖)]
  linarith

/-- Completing-the-square identity for `Θ.eval` when `Θ.P` is positive definite around center
`c = -(Θ.P⁻¹.toEuclideanLin Θ.q)`. -/
theorem eval_eq_inner_sub_center {Θ : QuadValueParam} (hP : Θ.P.PosDef)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    let c : EuclideanSpace ℝ (Fin 2) := -(Θ.P⁻¹.toEuclideanLin Θ.q)
    Θ.eval ξ =
      ⟪ξ - c, Θ.P.toEuclideanLin (ξ - c)⟫_ℝ + (Θ.r - ⟪Θ.q, Θ.P⁻¹.toEuclideanLin Θ.q⟫_ℝ) := by
  intro c
  let _ : Invertible Θ.P := hP.isUnit.invertible
  have hSymm : Θ.P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hPc : Θ.P.toEuclideanLin c = -Θ.q := by
    dsimp [c]
    rw [map_neg, ← Matrix.mul_toEuclideanLin_apply, Matrix.mul_inv_of_invertible,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hexp :
      ⟪ξ - c, Θ.P.toEuclideanLin (ξ - c)⟫_ℝ =
        ⟪ξ, Θ.P.toEuclideanLin ξ⟫_ℝ + 2 * ⟪Θ.q, ξ⟫_ℝ + ⟪Θ.q, Θ.P⁻¹.toEuclideanLin Θ.q⟫_ℝ := by
    rw [Matrix.inner_sub_toEuclideanLin_sub_of_isSymm hSymm ξ c, hPc, inner_neg_right,
      inner_neg_right, real_inner_comm ξ Θ.q]
    have hcq : ⟪c, Θ.q⟫_ℝ = -⟪Θ.q, Θ.P⁻¹.toEuclideanLin Θ.q⟫_ℝ := by
      dsimp [c]; rw [inner_neg_left, real_inner_comm]
    rw [hcq]; ring
  rw [hexp, eval_apply]; ring

/-- When `Θ.P` is positive definite, `Set.range Θ.eval` is bounded below. -/
theorem bddBelow_range_eval {Θ : QuadValueParam} (hP : Θ.P.PosDef) :
    BddBelow (Set.range Θ.eval) := by
  refine ⟨Θ.r - ⟪Θ.q, Θ.P⁻¹.toEuclideanLin Θ.q⟫_ℝ, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  rw [eval_eq_inner_sub_center hP ξ]
  have hnonneg :
      0 ≤ ⟪ξ - -(Θ.P⁻¹.toEuclideanLin Θ.q),
        Θ.P.toEuclideanLin (ξ - -(Θ.P⁻¹.toEuclideanLin Θ.q))⟫_ℝ := by
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg _
  linarith

end QuadValueParam

/-- Monotonicity of `omegaDelta` in the threshold `δ`. -/
theorem omegaDelta_mono {Θ : QuadValueParam} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    omegaDelta Θ δ₁ ⊆ omegaDelta Θ δ₂ :=
  fun _ hξ ↦ hξ.trans hδ

/-- Every sublevel set `omegaDelta Θ δ` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_omegaDelta (Θ : QuadValueParam) (δ : ℝ) : IsClosed (omegaDelta Θ δ) :=
  isClosed_le Θ.continuous_eval continuous_const

/-- When `Θ.P` is positive semidefinite, every sublevel set `omegaDelta Θ δ` is convex. -/
theorem convex_omegaDelta {Θ : QuadValueParam} (hP : Θ.P.PosSemidef) (δ : ℝ) :
    Convex ℝ (omegaDelta Θ δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_omegaDelta_iff] at hx hy ⊢
  calc Θ.eval (a • x + b • y)
      ≤ a * Θ.eval x + b * Θ.eval y := (Θ.convexOn_eval hP).2 trivial trivial ha hb hab
    _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- When `Θ.P` is positive definite, every sublevel set `omegaDelta Θ δ` is compact in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_omegaDelta {Θ : QuadValueParam} (hP : Θ.P.PosDef) (δ : ℝ) :
    IsCompact (omegaDelta Θ δ) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := hP.posSemidef.choleskyLower
  have hLL : Lᵀ * L = Θ.P := hP.posSemidef.transpose_choleskyLower_mul_self
  have hL_unit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    have hPdet : Θ.P.det = 0 := by rw [← hLL, Matrix.det_mul, hdet0, mul_zero]
    exact hP.det_pos.ne' hPdet
  let _ : Invertible L := hL_unit.invertible
  let c : EuclideanSpace ℝ (Fin 2) := -(Θ.P⁻¹.toEuclideanLin Θ.q)
  let m : ℝ := Θ.r - ⟪Θ.q, Θ.P⁻¹.toEuclideanLin Θ.q⟫_ℝ
  let R : ℝ := ‖L⁻¹‖ * Real.sqrt (max 0 (δ - m))
  refine (isCompact_closedBall c R).of_isClosed_subset (isClosed_omegaDelta Θ δ) fun ξ hξ ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hquad : ⟪ξ - c, Θ.P.toEuclideanLin (ξ - c)⟫_ℝ ≤ max 0 (δ - m) := by
    have heval : Θ.eval ξ ≤ δ := hξ
    rw [Θ.eval_eq_inner_sub_center hP ξ] at heval
    exact (le_sub_iff_add_le.mpr heval).trans (le_max_right 0 (δ - m))
  have hLnorm : ‖L.toEuclideanLin (ξ - c)‖ ≤ Real.sqrt (max 0 (δ - m)) := by
    rw [hP.posSemidef.norm_choleskyLower_toEuclideanLin_real (ξ - c)]
    exact Real.sqrt_le_sqrt hquad
  have hrec : L⁻¹.toEuclideanLin (L.toEuclideanLin (ξ - c)) = ξ - c := by
    rw [← Matrix.mul_toEuclideanLin_apply, Matrix.inv_mul_of_invertible, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply]
  calc ‖ξ - c‖
      = ‖L⁻¹.toEuclideanLin (L.toEuclideanLin (ξ - c))‖ := by rw [hrec]
    _ ≤ ‖L⁻¹‖ * ‖L.toEuclideanLin (ξ - c)‖ := Matrix.norm_toEuclideanLin_le L⁻¹ _
    _ ≤ ‖L⁻¹‖ * Real.sqrt (max 0 (δ - m)) := mul_le_mul_of_nonneg_left hLnorm (norm_nonneg L⁻¹)

/-! ### 5. Electric-Vehicle PMSM Benchmark Parameters -/

/-- Representative electric-vehicle (EV) interior PMSM physical parameters extracted from
finite-element analysis ($R = 0.032\,\Omega$, $L_d = 0.46\,\mathrm{mH}$, $L_q = 1.40\,\mathrm{mH}$,
$\Lambda_{\mathrm{PM}} = 0.1539\,\mathrm{Wb}$, $6$ poles at $15000\,\mathrm{RPM}$). -/
def evPMSMParams : PMSMParams where
  R := 0.032
  L_d := 0.46e-3
  L_q := 1.40e-3
  Λ_PM := 0.1539
  ω_re := Real.pi * 15000 * 6 / 60

/-- Definitional expansion of `evPMSMParams`. -/
lemma evPMSMParams_def :
    evPMSMParams =
      { R := 0.032, L_d := 0.46e-3, L_q := 1.40e-3, Λ_PM := 0.1539,
        ω_re := Real.pi * 15000 * 6 / 60 } := rfl

@[simp, grind =] lemma evPMSMParams_R : evPMSMParams.R = 0.032 := rfl
@[simp, grind =] lemma evPMSMParams_L_d : evPMSMParams.L_d = 0.46e-3 := rfl
@[simp, grind =] lemma evPMSMParams_L_q : evPMSMParams.L_q = 1.40e-3 := rfl
@[simp, grind =] lemma evPMSMParams_Λ_PM : evPMSMParams.Λ_PM = 0.1539 := rfl
@[simp, grind =] lemma evPMSMParams_ω_re : evPMSMParams.ω_re = Real.pi * 15000 * 6 / 60 := rfl

/-- Commanded steady-state rotor-frame current vector $i_{dq}^{r\star} = [-194.59, 52.53]^\top$
($\mathrm{A}$) for the EV PMSM benchmark. -/
def evRefCurrent : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-194.59, 52.53]

/-- Definitional expansion of `evRefCurrent`. -/
lemma evRefCurrent_def : evRefCurrent = WithLp.toLp 2 ![-194.59, 52.53] := rfl

@[simp, grind =] lemma evRefCurrent_zero : evRefCurrent.ofLp 0 = -194.59 := rfl
@[simp, grind =] lemma evRefCurrent_one : evRefCurrent.ofLp 1 = 52.53 := rfl

/-- DC-link bus voltage $V_{\mathrm{bus}} = 800\,\mathrm{V}$ for the EV PMSM benchmark. -/
def evBusVoltage : ℝ := 800

/-- Definitional expansion of `evBusVoltage`. -/
lemma evBusVoltage_def : evBusVoltage = 800 := rfl

/-- Benchmark $50\,\mathrm{kHz}$ sampling period $T_s = 1 / 50000\,\mathrm{s}$. -/
def evSamplingTime : ℝ := 1 / 50000

/-- Definitional expansion of `evSamplingTime`. -/
lemma evSamplingTime_def : evSamplingTime = 1 / 50000 := rfl

/-- The EV benchmark discrete-time input matrix `pmsmDiscreteB evPMSMParams evSamplingTime` is
invertible (`IsUnit`). -/
theorem isUnit_pmsmDiscreteB_ev : IsUnit (pmsmDiscreteB evPMSMParams evSamplingTime) :=
  isUnit_pmsmDiscreteB (by norm_num [evSamplingTime_def]) (by norm_num) (by norm_num)

/-- The EV benchmark discrete-time state matrix `pmsmDiscreteA evPMSMParams evSamplingTime` is
strictly non-symmetric. -/
theorem not_isSymm_pmsmDiscreteA_ev : ¬ (pmsmDiscreteA evPMSMParams evSamplingTime).IsSymm := by
  refine not_isSymm_pmsmDiscreteA (by norm_num [evSamplingTime_def]) ?_ (by norm_num) (by norm_num)
  rw [evPMSMParams_ω_re]
  exact ne_of_gt (by positivity)

/-- The EV benchmark steady-state tracking error offset is nonzero. -/
theorem pmsmErrorOffset_ev_ne_zero :
    pmsmErrorOffset (pmsmDiscreteA evPMSMParams evSamplingTime)
      (pmsmDiscreteE evPMSMParams evSamplingTime) evRefCurrent ≠ 0 := by
  intro h0
  have hcoord0 :
      (pmsmErrorOffset (pmsmDiscreteA evPMSMParams evSamplingTime)
        (pmsmDiscreteE evPMSMParams evSamplingTime) evRefCurrent).ofLp 0 = 0 := by
    rw [h0]; rfl
  rw [pmsmErrorOffset_euler] at hcoord0
  simp only [PiLp.smul_apply, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, pmsmMatrixA_zero_zero,
    pmsmMatrixA_zero_one, evPMSMParams_R, evPMSMParams_L_d, evPMSMParams_L_q, evPMSMParams_ω_re,
    evRefCurrent_zero, evRefCurrent_one, pmsmFluxVec_zero, add_zero, evSamplingTime_def,
    smul_eq_mul] at hcoord0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm1 : (0 : ℝ) < (-0.032 / 0.46e-3) * -194.59 := by norm_num
  have hterm2 : (0 : ℝ) < (Real.pi * 15000 * 6 / 60 * 1.40e-3 / 0.46e-3) * 52.53 := by positivity
  have hpos :
      (0 : ℝ) < (1 / 50000) * ((-0.032 / 0.46e-3) * -194.59 +
        (Real.pi * 15000 * 6 / 60 * 1.40e-3 / 0.46e-3) * 52.53) :=
    mul_pos (by norm_num) (add_pos hterm1 hterm2)
  linarith

end Papers.arxiv_2607_01215

end
