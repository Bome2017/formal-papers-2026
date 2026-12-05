module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25300.PerturbationStability
public import Papers.arxiv_2608_25300.SpatialConsistency
public import Papers.arxiv_2608_25300.TemporalTruncation

/-!
# Projected Reference Trajectory Residuals for CARE-SAV

Formalization of the fully discrete step residuals produced by inserting the projected exact
gradient-flow trajectory into the reduced CARE-SAV equations, combining temporal Taylor
truncation bounds with the spatial consistency estimate.

## Main declarations

- `careSAVRefResidualC`, `careSAVRefResidualD`, `careSAVRefResidualR`,
  `isPerturbedCARESAVStep_projected_trajectory`, `careSAVTemporalResidualConst`,
  `careSAVStartupResidualConst`, `isNodalSamplingInjective_graphLift`,
  `careSAV_reference_residual_succ_le`, `careSAV_reference_residual_startup_le`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 5.3, Theorem `\label{thm:fully-discrete-error-estimate}`, Eq.
    `\label{eq:reference-residual-bound}` (lines 856--863).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_25300

section ReferenceTrajectoryResiduals
variable {Ω H : Type*} {N M K : ℕ}

/-- Mobility step residual `dt⁻¹ • (c_*((n+1)dt) - c_*(n dt)) - G_K d_*(n dt + dt/2)` of a
reference trajectory `(c_*, d_*)` at step `n`. -/
noncomputable def careSAVRefResidualC (G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)) (n : ℕ) : EuclideanSpace ℝ (Fin K) :=
  dt⁻¹ • (c_star (((n + 1 : ℕ) : ℝ) * dt) - c_star ((n : ℝ) * dt)) -
    G_K.toEuclideanLin (d_star ((n : ℝ) * dt + dt / 2))

theorem careSAVRefResidualC_def (G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)) (n : ℕ) :
    careSAVRefResidualC G_K dt c_star d_star n =
      dt⁻¹ • (c_star (((n + 1 : ℕ) : ℝ) * dt) - c_star ((n : ℝ) * dt)) -
        G_K.toEuclideanLin (d_star ((n : ℝ) * dt + dt / 2)) := by rfl

/-- Chemical-potential step residual of a reference trajectory `(c_*, d_*, r)` at step `n` using
`careSAVExtrapolate n`. -/
noncomputable def careSAVRefResidualD (L_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)) (r : ℝ → ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin K) :=
  let c_ext := careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt))
  d_star ((n : ℝ) * dt + dt / 2) -
    L_K.toEuclideanLin
      ((1 / 2 : ℝ) • (c_star (((n + 1 : ℕ) : ℝ) * dt) + c_star ((n : ℝ) * dt))) -
    ((1 / 2 : ℝ) * (r (((n + 1 : ℕ) : ℝ) * dt) + r ((n : ℝ) * dt))) • b_K c_ext

theorem careSAVRefResidualD_def (L_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)) (r : ℝ → ℝ) (n : ℕ) :
    careSAVRefResidualD L_K dt b_K c_star d_star r n =
      let c_ext := careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt))
      d_star ((n : ℝ) * dt + dt / 2) -
        L_K.toEuclideanLin
          ((1 / 2 : ℝ) • (c_star (((n + 1 : ℕ) : ℝ) * dt) + c_star ((n : ℝ) * dt))) -
        ((1 / 2 : ℝ) * (r (((n + 1 : ℕ) : ℝ) * dt) + r ((n : ℝ) * dt))) • b_K c_ext := by rfl

/-- Scalar SAV step residual of a reference trajectory `(c_*, r)` at step `n` using
`careSAVExtrapolate n`. -/
noncomputable def careSAVRefResidualR (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star : ℝ → EuclideanSpace ℝ (Fin K)) (r : ℝ → ℝ) (n : ℕ) : ℝ :=
  let c_ext := careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt))
  dt⁻¹ * (r (((n + 1 : ℕ) : ℝ) * dt) - r ((n : ℝ) * dt)) -
    (1 / 2 : ℝ) * ⟪b_K c_ext, dt⁻¹ • (c_star (((n + 1 : ℕ) : ℝ) * dt) - c_star ((n : ℝ) * dt))⟫_ℝ

theorem careSAVRefResidualR_def (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star : ℝ → EuclideanSpace ℝ (Fin K)) (r : ℝ → ℝ) (n : ℕ) :
    careSAVRefResidualR dt b_K c_star r n =
      let c_ext := careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt))
      dt⁻¹ * (r (((n + 1 : ℕ) : ℝ) * dt) - r ((n : ℝ) * dt)) -
        (1 / 2 : ℝ) *
          ⟪b_K c_ext, dt⁻¹ • (c_star (((n + 1 : ℕ) : ℝ) * dt) - c_star ((n : ℝ) * dt))⟫_ℝ := by rfl

/-- Any continuous reference trajectory `(c_*, d_*, r)` sampled on the uniform grid `t_n = n * dt`
and `t_{n+1/2} = n * dt + dt / 2` satisfies `IsPerturbedCARESAVStep` with residuals
`(careSAVRefResidualC, careSAVRefResidualD, careSAVRefResidualR)`. -/
theorem isPerturbedCARESAVStep_projected_trajectory (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (dt : ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (c_star d_star : ℝ → EuclideanSpace ℝ (Fin K)) (r : ℝ → ℝ) (n : ℕ) :
    IsPerturbedCARESAVStep L_K G_K dt
      (b_K (careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt))))
      (c_star ((n : ℝ) * dt)) (r ((n : ℝ) * dt))
      (c_star (((n + 1 : ℕ) : ℝ) * dt)) (d_star ((n : ℝ) * dt + dt / 2))
      (r (((n + 1 : ℕ) : ℝ) * dt))
      (careSAVRefResidualC G_K dt c_star d_star n)
      (careSAVRefResidualD L_K dt b_K c_star d_star r n)
      (careSAVRefResidualR dt b_K c_star r n) := by
  rw [isPerturbedCARESAVStep_iff, careSAVRefResidualC_def, careSAVRefResidualD_def,
    careSAVRefResidualR_def]
  exact ⟨by abel, by dsimp only; abel, by dsimp only; ring⟩

section ResidualBounds
open scoped Matrix.Norms.L2Operator
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit `dt`-independent second-order temporal truncation constant combining the
Crank--Nicolson midpoint, centered difference, and two-step Adams--Bashforth coefficients. -/
noncomputable def careSAVTemporalResidualConst (L_K : Matrix (Fin K) (Fin K) ℝ)
    (L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 : ℝ) : ℝ :=
  (1 + (1 / 2 : ℝ) * B_b) * (M_c3 / 24) + ‖L_K‖ * (M_c2 / 8) +
    B_b * (M_r2 / 8) + M_r3 / 24 +
    (B_r + (1 / 2 : ℝ) * M_c1) * L_b * ((3 / 8 : ℝ) * M_c2)

theorem careSAVTemporalResidualConst_def (L_K : Matrix (Fin K) (Fin K) ℝ)
    (L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 : ℝ) :
    careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 =
      (1 + (1 / 2 : ℝ) * B_b) * (M_c3 / 24) + ‖L_K‖ * (M_c2 / 8) +
        B_b * (M_r2 / 8) + M_r3 / 24 +
        (B_r + (1 / 2 : ℝ) * M_c1) * L_b * ((3 / 8 : ℝ) * M_c2) := by rfl

theorem careSAVTemporalResidualConst_nonneg (L_K : Matrix (Fin K) (Fin K) ℝ)
    {L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 : ℝ}
    (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b) (hB_r : 0 ≤ B_r)
    (hMc1 : 0 ≤ M_c1) (hMc2 : 0 ≤ M_c2) (hMc3 : 0 ≤ M_c3)
    (hMr2 : 0 ≤ M_r2) (hMr3 : 0 ≤ M_r3) :
    0 ≤ careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 := by
  rw [careSAVTemporalResidualConst_def]
  have hL := norm_nonneg L_K
  positivity

/-- Explicit `dt`-independent startup extrapolation residual constant at step `n = 0`. -/
noncomputable def careSAVStartupResidualConst (L_b B_r M_c1 : ℝ) : ℝ :=
  (B_r + (1 / 2 : ℝ) * M_c1) * L_b * (M_c1 / 2)

theorem careSAVStartupResidualConst_def (L_b B_r M_c1 : ℝ) :
    careSAVStartupResidualConst L_b B_r M_c1 =
      (B_r + (1 / 2 : ℝ) * M_c1) * L_b * (M_c1 / 2) := by rfl

theorem careSAVStartupResidualConst_nonneg {L_b B_r M_c1 : ℝ}
    (hL_b : 0 ≤ L_b) (hB_r : 0 ≤ B_r) (hMc1 : 0 ≤ M_c1) :
    0 ≤ careSAVStartupResidualConst L_b B_r M_c1 := by
  rw [careSAVStartupResidualConst_def]; positivity

private lemma isNodalSamplingInjective_graphLift
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H) (A : H →ₗ[ℝ] H)
    (hinj : IsNodalSamplingInjective Q φ ι) :
    IsNodalSamplingInjective Q φ (graphLift A ι) := by
  rw [isNodalSamplingInjective_def] at hinj ⊢
  intro v hv hq
  rw [norm_graphLift, norm_eq_zero.mp (hinj v hv hq), graphNorm_zero]

private lemma careSAV_reference_residual_core
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (b_K : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (S : Set (EuclideanSpace ℝ (Fin K))) {dt T L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 : ℝ}
    (hdt : 0 < dt) (hL_b : 0 ≤ L_b)
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S, ‖b_K x - b_K y‖ ≤ L_b * ‖x - y‖)
    (hb_S_bdd : ∀ x ∈ S, ‖b_K x‖ ≤ B_b)
    {c_star c_star' c_star'' c_star''' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' r'' r''' : ℝ → ℝ}
    (hc_star_S : ∀ t ∈ Set.Icc 0 T, c_star t ∈ S)
    (hc_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star (c_star' t) (Set.Icc 0 T) t)
    (hc_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star' (c_star'' t) (Set.Icc 0 T) t)
    (hc_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star'' (c_star''' t) (Set.Icc 0 T) t)
    (hc1_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star' t‖ ≤ M_c1)
    (hc2_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star'' t‖ ≤ M_c2)
    (hc3_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star''' t‖ ≤ M_c3)
    (hr_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (r' t) (Set.Icc 0 T) t)
    (hr_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r' (r'' t) (Set.Icc 0 T) t)
    (hr_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r'' (r''' t) (Set.Icc 0 T) t)
    (hr_bdd : ∀ t ∈ Set.Icc 0 T, |r t| ≤ B_r)
    (hr2_bdd : ∀ t ∈ Set.Icc 0 T, |r'' t| ≤ M_r2)
    (hr3_bdd : ∀ t ∈ Set.Icc 0 T, |r''' t| ≤ M_r3)
    {n N_t : ℕ} (hn_lt : n < N_t) (hNt_dt : (N_t : ℝ) * dt ≤ T)
    (hc_ext_S :
      careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt)) ∈ S)
    {δ_ext : ℝ}
    (hext_err :
      ‖careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt)) -
        c_star ((n : ℝ) * dt + dt / 2)‖ ≤ δ_ext) :
    let t_half := (n : ℝ) * dt + dt / 2
    careSAVResidualNorm (careSAVRefResidualC G_K dt c_star d_star n)
        (careSAVRefResidualD L_K dt b_K c_star d_star r n)
        (careSAVRefResidualR dt b_K c_star r n) ≤
      ((1 + (1 / 2 : ℝ) * B_b) * (M_c3 / 24) + ‖L_K‖ * (M_c2 / 8) +
          B_b * (M_r2 / 8) + M_r3 / 24) * dt ^ 2 +
        (B_r + (1 / 2 : ℝ) * M_c1) * L_b * δ_ext +
        (‖careMobilityDefect G_K c_star' d_star t_half‖ +
          ‖carePotentialDefect L_K b_K c_star d_star r t_half‖ +
          |careScalarDefect b_K c_star c_star' r' t_half|) := by
  intro t_half
  set t_n := (n : ℝ) * dt
  have htn_nn : 0 ≤ t_n := mul_nonneg (Nat.cast_nonneg n) hdt.le
  have htn_next_eq : ((n + 1 : ℕ) : ℝ) * dt = t_n + dt := by push_cast; ring
  have htn_dt_le : t_n + dt ≤ T := by
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (N_t : ℝ) := Nat.cast_le.mpr hn_lt
    exact (htn_next_eq ▸ mul_le_mul_of_nonneg_right hn1_le hdt.le).trans hNt_dt
  have hsub : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 T :=
    fun s hs ↦ ⟨htn_nn.trans hs.1, hs.2.trans htn_dt_le⟩
  have htn_mem : t_n ∈ Set.Icc 0 T := hsub ⟨le_rfl, by linarith⟩
  have htn1_mem : t_n + dt ∈ Set.Icc 0 T := hsub ⟨by linarith, le_rfl⟩
  have hthalf_mem : t_half ∈ Set.Icc 0 T := by
    change t_n + dt / 2 ∈ Set.Icc 0 T
    exact hsub ⟨by linarith, by linarith⟩
  have hB_b : 0 ≤ B_b := (norm_nonneg _).trans (hb_S_bdd _ (hc_star_S t_n htn_mem))
  have hB_r : 0 ≤ B_r := (abs_nonneg _).trans (hr_bdd t_n htn_mem)
  have hMc1 : 0 ≤ M_c1 := (norm_nonneg _).trans (hc1_bdd t_n htn_mem)
  have hδ_nn : 0 ≤ δ_ext := (norm_nonneg _).trans hext_err
  have hc_diff : ‖dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - c_star' t_half‖ ≤
      (M_c3 / 24) * dt ^ 2 :=
    norm_discreteDiff_sub_deriv_le hdt
      (fun s hs ↦ (hc_deriv1 s (hsub hs)).mono hsub)
      (fun s hs ↦ (hc_deriv2 s (hsub hs)).mono hsub)
      (fun s hs ↦ (hc_deriv3 s (hsub hs)).mono hsub)
      (fun s hs ↦ hc3_bdd s (hsub hs))
  have hc_mid : ‖cnMidpoint (c_star (t_n + dt)) (c_star t_n) - c_star t_half‖ ≤
      (M_c2 / 8) * dt ^ 2 :=
    norm_cnMidpoint_sub_eval_le hdt.le
      (fun s hs ↦ (hc_deriv1 s (hsub hs)).mono hsub)
      (fun s hs ↦ (hc_deriv2 s (hsub hs)).mono hsub)
      (fun s hs ↦ hc2_bdd s (hsub hs))
  have hr_diff : |dt⁻¹ * (r (t_n + dt) - r t_n) - r' t_half| ≤ (M_r3 / 24) * dt ^ 2 := by
    have h := norm_discreteDiff_sub_deriv_le (E := ℝ) hdt
      (fun s hs ↦ (hr_deriv1 s (hsub hs)).mono hsub)
      (fun s hs ↦ (hr_deriv2 s (hsub hs)).mono hsub)
      (fun s hs ↦ (hr_deriv3 s (hsub hs)).mono hsub)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hr3_bdd s (hsub hs))
    simpa only [Real.norm_eq_abs, smul_eq_mul] using h
  have hr_mid : |(1 / 2 : ℝ) * (r (t_n + dt) + r t_n) - r t_half| ≤ (M_r2 / 8) * dt ^ 2 := by
    have h := norm_cnMidpoint_sub_eval_le (E := ℝ) hdt.le
      (fun s hs ↦ (hr_deriv1 s (hsub hs)).mono hsub)
      (fun s hs ↦ (hr_deriv2 s (hsub hs)).mono hsub)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hr2_bdd s (hsub hs))
    rw [cnMidpoint_def, smul_eq_mul, Real.norm_eq_abs] at h
    exact h
  have hDt_c : ‖dt⁻¹ • (c_star (t_n + dt) - c_star t_n)‖ ≤ M_c1 := by
    have hsub_norm := norm_sub_le_of_hasDerivWithinAt_le
      (fun s hs ↦ (hc_deriv1 s (hsub hs)).mono hsub)
      (fun s hs ↦ hc1_bdd s (hsub hs)) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    rw [show t_n + dt - t_n = dt by ring, abs_of_pos hdt] at hsub_norm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdt.le)]
    calc dt⁻¹ * ‖c_star (t_n + dt) - c_star t_n‖
        ≤ dt⁻¹ * (M_c1 * dt) := mul_le_mul_of_nonneg_left hsub_norm (inv_nonneg.mpr hdt.le)
      _ = M_c1 := by field_simp [hdt.ne']
  set c_ext := careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star t_n)
  have hb_diff : ‖b_K c_ext - b_K (c_star t_half)‖ ≤ L_b * δ_ext :=
    (hb_lip _ hc_ext_S _ (hc_star_S t_half hthalf_mem)).trans
      (mul_le_mul_of_nonneg_left hext_err hL_b)
  have hb_half : ‖b_K (c_star t_half)‖ ≤ B_b := hb_S_bdd _ (hc_star_S t_half hthalf_mem)
  have hr_avg : |(1 / 2 : ℝ) * (r (t_n + dt) + r t_n)| ≤ B_r := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_add_le (r (t_n + dt)) (r t_n), hr_bdd _ htn1_mem, hr_bdd _ htn_mem]
  have hρ_c : ‖careSAVRefResidualC G_K dt c_star d_star n‖ ≤
      (M_c3 / 24) * dt ^ 2 + ‖careMobilityDefect G_K c_star' d_star t_half‖ := by
    rw [careSAVRefResidualC_def, htn_next_eq,
      show dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - G_K.toEuclideanLin (d_star t_half) =
        (dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - c_star' t_half) +
          careMobilityDefect G_K c_star' d_star t_half by
        rw [careMobilityDefect_def]; abel]
    exact (norm_add_le _ _).trans (add_le_add hc_diff le_rfl)
  have hρ_d : ‖careSAVRefResidualD L_K dt b_K c_star d_star r n‖ ≤
      ‖carePotentialDefect L_K b_K c_star d_star r t_half‖ +
        ‖L_K‖ * ((M_c2 / 8) * dt ^ 2) + B_b * ((M_r2 / 8) * dt ^ 2) + B_r * (L_b * δ_ext) := by
    rw [careSAVRefResidualD_def]; dsimp only
    rw [htn_next_eq, ← cnMidpoint_def,
      show d_star t_half - L_K.toEuclideanLin (cnMidpoint (c_star (t_n + dt)) (c_star t_n)) -
          ((1 / 2 : ℝ) * (r (t_n + dt) + r t_n)) • b_K c_ext =
        carePotentialDefect L_K b_K c_star d_star r t_half -
          L_K.toEuclideanLin (cnMidpoint (c_star (t_n + dt)) (c_star t_n) - c_star t_half) -
          ((1 / 2 : ℝ) * (r (t_n + dt) + r t_n) - r t_half) • b_K (c_star t_half) -
          ((1 / 2 : ℝ) * (r (t_n + dt) + r t_n)) • (b_K c_ext - b_K (c_star t_half)) by
        rw [carePotentialDefect_def, map_sub, sub_smul, smul_sub]; abel]
    have hd1 : ‖L_K.toEuclideanLin (cnMidpoint (c_star (t_n + dt)) (c_star t_n) -
        c_star t_half)‖ ≤ ‖L_K‖ * ((M_c2 / 8) * dt ^ 2) :=
      (L_K.l2_opNorm_mulVec (cnMidpoint (c_star (t_n + dt)) (c_star t_n) - c_star t_half)).trans
        (mul_le_mul_of_nonneg_left hc_mid (norm_nonneg L_K))
    have hd2 : ‖((1 / 2 : ℝ) * (r (t_n + dt) + r t_n) - r t_half) • b_K (c_star t_half)‖ ≤
        B_b * ((M_r2 / 8) * dt ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hr_mid hb_half (norm_nonneg _)
        ((abs_nonneg _).trans hr_mid)).trans_eq (mul_comm _ _)
    have hd3 : ‖((1 / 2 : ℝ) * (r (t_n + dt) + r t_n)) • (b_K c_ext - b_K (c_star t_half))‖ ≤
        B_r * (L_b * δ_ext) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hr_avg hb_diff (norm_nonneg _) hB_r
    have htri1 := norm_sub_le
      (carePotentialDefect L_K b_K c_star d_star r t_half -
        L_K.toEuclideanLin (cnMidpoint (c_star (t_n + dt)) (c_star t_n) - c_star t_half) -
        ((1 / 2 : ℝ) * (r (t_n + dt) + r t_n) - r t_half) • b_K (c_star t_half))
      (((1 / 2 : ℝ) * (r (t_n + dt) + r t_n)) • (b_K c_ext - b_K (c_star t_half)))
    have htri2 := norm_sub_le
      (carePotentialDefect L_K b_K c_star d_star r t_half -
        L_K.toEuclideanLin (cnMidpoint (c_star (t_n + dt)) (c_star t_n) - c_star t_half))
      (((1 / 2 : ℝ) * (r (t_n + dt) + r t_n) - r t_half) • b_K (c_star t_half))
    have htri3 := norm_sub_le (carePotentialDefect L_K b_K c_star d_star r t_half)
      (L_K.toEuclideanLin (cnMidpoint (c_star (t_n + dt)) (c_star t_n) - c_star t_half))
    linarith
  have hρ_r : |careSAVRefResidualR dt b_K c_star r n| ≤
      |careScalarDefect b_K c_star c_star' r' t_half| + (M_r3 / 24) * dt ^ 2 +
        (1 / 2 : ℝ) * B_b * ((M_c3 / 24) * dt ^ 2) +
        (1 / 2 : ℝ) * M_c1 * (L_b * δ_ext) := by
    rw [careSAVRefResidualR_def]; dsimp only
    rw [htn_next_eq,
      show dt⁻¹ * (r (t_n + dt) - r t_n) -
          (1 / 2 : ℝ) * ⟪b_K c_ext, dt⁻¹ • (c_star (t_n + dt) - c_star t_n)⟫_ℝ =
        careScalarDefect b_K c_star c_star' r' t_half +
          (dt⁻¹ * (r (t_n + dt) - r t_n) - r' t_half) -
          (1 / 2 : ℝ) *
            ⟪b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - c_star' t_half⟫_ℝ -
          (1 / 2 : ℝ) *
            ⟪b_K c_ext - b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n)⟫_ℝ by
        rw [careScalarDefect_def, inner_sub_right, inner_sub_left]; ring]
    have hr1 : |(1 / 2 : ℝ) *
        ⟪b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - c_star' t_half⟫_ℝ| ≤
        (1 / 2 : ℝ) * B_b * ((M_c3 / 24) * dt ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) *
            |⟪b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - c_star' t_half⟫_ℝ|
          ≤ (1 / 2 : ℝ) *
              (‖b_K (c_star t_half)‖ *
                ‖dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - c_star' t_half‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (B_b * ((M_c3 / 24) * dt ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hb_half hc_diff (norm_nonneg _) hB_b) (by norm_num)
        _ = _ := by ring
    have hr2 : |(1 / 2 : ℝ) *
        ⟪b_K c_ext - b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n)⟫_ℝ| ≤
        (1 / 2 : ℝ) * M_c1 * (L_b * δ_ext) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) *
            |⟪b_K c_ext - b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n)⟫_ℝ|
          ≤ (1 / 2 : ℝ) *
              (‖b_K c_ext - b_K (c_star t_half)‖ * ‖dt⁻¹ • (c_star (t_n + dt) - c_star t_n)‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((L_b * δ_ext) * M_c1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hb_diff hDt_c (norm_nonneg _) (mul_nonneg hL_b hδ_nn)) (by norm_num)
        _ = _ := by ring
    set s1 := careScalarDefect b_K c_star c_star' r' t_half
    set s2 := dt⁻¹ * (r (t_n + dt) - r t_n) - r' t_half
    set s3 := (1 / 2 : ℝ) *
      ⟪b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n) - c_star' t_half⟫_ℝ
    set s4 := (1 / 2 : ℝ) *
      ⟪b_K c_ext - b_K (c_star t_half), dt⁻¹ • (c_star (t_n + dt) - c_star t_n)⟫_ℝ
    linarith [abs_sub (s1 + s2 - s3) s4, abs_sub (s1 + s2) s3, abs_add_le s1 s2]
  rw [careSAVResidualNorm_def]
  linarith

/-- Second-order reference step residual bound for `1 ≤ n < N_t`: combining Taylor truncation of
Crank--Nicolson midpoint, centered difference, and two-step Adams--Bashforth extrapolation with
`care_spatial_consistency_explicit_le` bounds `careSAVResidualNorm` by
`C_res * (dt ^ 2 + 𝔄_{M,N,K}(T) + 𝔔_{M,N,K}(T))`. -/
theorem careSAV_reference_residual_succ_le
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min) (hL_b : 0 ≤ L_b)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ}
    {c_star c_star' c_star'' c_star''' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' r'' r''' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T))
    (hc_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star (c_star' t) (Set.Icc 0 T) t)
    (hc_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star' (c_star'' t) (Set.Icc 0 T) t)
    (hc_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star'' (c_star''' t) (Set.Icc 0 T) t)
    (hc1_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star' t‖ ≤ M_c1)
    (hc2_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star'' t‖ ≤ M_c2)
    (hc3_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star''' t‖ ≤ M_c3)
    (hr_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (r' t) (Set.Icc 0 T) t)
    (hr_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r' (r'' t) (Set.Icc 0 T) t)
    (hr_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r'' (r''' t) (Set.Icc 0 T) t)
    (hr_bdd : ∀ t ∈ Set.Icc 0 T, |r t| ≤ B_r)
    (hr2_bdd : ∀ t ∈ Set.Icc 0 T, |r'' t| ≤ M_r2)
    (hr3_bdd : ∀ t ∈ Set.Icc 0 T, |r''' t| ≤ M_r3)
    (S : Set (EuclideanSpace ℝ (Fin K)))
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x -
        careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ y‖ ≤ L_b * ‖x - y‖)
    (hb_S_bdd : ∀ x ∈ S, ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x‖ ≤ B_b)
    (hc_star_S : ∀ t ∈ Set.Icc 0 T, c_star t ∈ S)
    {dt : ℝ} {n N_t : ℕ} (hdt : 0 < dt) (hn : 1 ≤ n) (hn_lt : n < N_t)
    (hNt_dt : (N_t : ℝ) * dt ≤ T)
    (hc_ext_S : cnExtrapolate (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star ((n : ℝ) * dt)) ∈ S) :
    let ψ := careBasisFun φ T_mat
    let b_K := careSAVDirVec Q ψ E₁_Q U C₀
    let C_res := careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 +
      careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
    careSAVResidualNorm (careSAVRefResidualC G_K dt c_star d_star n)
        (careSAVRefResidualD L_K dt b_K c_star d_star r n)
        (careSAVRefResidualR dt b_K c_star r n) ≤
      C_res * (dt ^ 2 + careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
        careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) := by
  intro ψ b_K C_res
  set t_n := (n : ℝ) * dt
  have hprev_eq : ((n - 1 : ℕ) : ℝ) * dt = t_n - dt := by
    rw [Nat.cast_sub hn]; push_cast; ring
  have htn_prev_nn : 0 ≤ t_n - dt := by
    rw [← hprev_eq]; exact mul_nonneg (Nat.cast_nonneg _) hdt.le
  have htn_dt_le : t_n + dt ≤ T := by
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (N_t : ℝ) := Nat.cast_le.mpr hn_lt
    calc t_n + dt = ((n + 1 : ℕ) : ℝ) * dt := by push_cast; ring
      _ ≤ (N_t : ℝ) * dt := mul_le_mul_of_nonneg_right hn1_le hdt.le
      _ ≤ T := hNt_dt
  have hsub2 : Set.Icc (t_n - dt) (t_n + dt) ⊆ Set.Icc 0 T :=
    fun s hs ↦ ⟨htn_prev_nn.trans hs.1, hs.2.trans htn_dt_le⟩
  have hthalf_mem : t_n + dt / 2 ∈ Set.Icc 0 T := hsub2 ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, htn_prev_nn.trans (by linarith)⟩
  have hB_L : 0 ≤ B_L := (norm_nonneg _).trans (hL_bdd 0 h0_mem)
  have hB_ϕ' : 0 ≤ B_ϕ' := (norm_nonneg _).trans (hϕ'_bdd 0 h0_mem)
  have hB_U : 0 ≤ B_U := (norm_nonneg _).trans (hU_bdd 0 h0_mem)
  have hB_b : 0 ≤ B_b := (norm_nonneg _).trans (hb_S_bdd _ (hc_star_S 0 h0_mem))
  have hB_r : 0 ≤ B_r := (abs_nonneg _).trans (hr_bdd 0 h0_mem)
  have hMc1 : 0 ≤ M_c1 := (norm_nonneg _).trans (hc1_bdd 0 h0_mem)
  have hMc2 : 0 ≤ M_c2 := (norm_nonneg _).trans (hc2_bdd 0 h0_mem)
  have hMc3 : 0 ≤ M_c3 := (norm_nonneg _).trans (hc3_bdd 0 h0_mem)
  have hMr2 : 0 ≤ M_r2 := (abs_nonneg _).trans (hr2_bdd 0 h0_mem)
  have hMr3 : 0 ≤ M_r3 := (abs_nonneg _).trans (hr3_bdd 0 h0_mem)
  have hext_eq : careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star t_n) =
      cnExtrapolate (c_star (t_n - dt)) (c_star t_n) := by
    rw [careSAVExtrapolate_of_ne_zero (Nat.ne_of_gt hn), hprev_eq, cnExtrapolate_def]
  have hc_ext_S' :
      careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star t_n) ∈ S := by
    rwa [careSAVExtrapolate_of_ne_zero (Nat.ne_of_gt hn), ← cnExtrapolate_def]
  have hext_err :
      ‖careSAVExtrapolate n (c_star (((n - 1 : ℕ) : ℝ) * dt)) (c_star t_n) -
        c_star (t_n + dt / 2)‖ ≤ (3 / 8 : ℝ) * M_c2 * dt ^ 2 := by
    rw [hext_eq]
    exact norm_cnExtrapolate_sub_eval_le hdt.le
      (fun s hs ↦ (hc_deriv1 s (hsub2 hs)).mono hsub2)
      (fun s hs ↦ (hc_deriv2 s (hsub2 hs)).mono hsub2)
      (fun s hs ↦ hc2_bdd s (hsub2 hs))
  have hcore := careSAV_reference_residual_core L_K G_K b_K S hdt hL_b hb_lip hb_S_bdd
    (d_star := d_star) hc_star_S hc_deriv1 hc_deriv2 hc_deriv3 hc1_bdd hc2_bdd hc3_bdd
    hr_deriv1 hr_deriv2 hr_deriv3 hr_bdd hr2_bdd hr3_bdd hn_lt hNt_dt hc_ext_S' hext_err
  have hsp := care_spatial_consistency_explicit_le Q φ hT_mat hQ_K ι L G L_H G_H D hcare_D
    hL_int hG_int L_K G_K E₁ E₁_Q U C₀ T hinj_H
    (isNodalSamplingInjective_graphLift Q φ ι L_H hinj_H)
    (isNodalSamplingInjective_graphLift Q φ ι G_H hinj_H)
    hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b hstab_H hstab_L hstab_G heq_norm
    hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq hc hc' hd hr_lb hr_hat_lb hU_lip
    hL_bdd hG_bdd hϕ'_bdd hU_bdd
    (fun t ht ↦ hb_S_bdd _ (hc_star_S t ht)) hQ_bdd hthalf_mem
  have hC_time_nn := careSAVTemporalResidualConst_nonneg L_K hL_b hB_b hB_r hMc1 hMc2 hMc3
    hMr2 hMr3
  have hC_sp_nn := careSpatialConsistencyConst_nonneg hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b
  have hA_nn := careTrajectoryApproxError_nonneg Q Q_K φ ι L_H G_H ϕ ϕ' μ T
  have hQ_nn := careQuadratureConsistencyError_nonneg Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T
  dsimp only [t_n] at hsp
  dsimp only [C_res, ψ, b_K] at *
  set C_time := careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3
  set C_sp := careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
  set ErrA := careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T
  set ErrQ := careQuadratureConsistencyError Q (careBasisFun φ T_mat) ι L G L_K G_K E₁ E₁_Q U
    ϕ ϕ' μ T
  have hterm_eq : ((1 + (1 / 2 : ℝ) * B_b) * (M_c3 / 24) + ‖L_K‖ * (M_c2 / 8) +
        B_b * (M_r2 / 8) + M_r3 / 24) * dt ^ 2 +
      (B_r + (1 / 2 : ℝ) * M_c1) * L_b * ((3 / 8 : ℝ) * M_c2 * dt ^ 2) = C_time * dt ^ 2 := by
    dsimp only [C_time]; rw [careSAVTemporalResidualConst_def]; ring
  rw [hterm_eq] at hcore
  have h1 : C_time * dt ^ 2 ≤ C_time * (dt ^ 2 + ErrA + ErrQ) :=
    mul_le_mul_of_nonneg_left (by linarith [hA_nn, hQ_nn]) hC_time_nn
  have h2 : C_sp * (ErrA + ErrQ) ≤ C_sp * (dt ^ 2 + ErrA + ErrQ) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg dt]) hC_sp_nn
  linarith

/-- Startup-step (`n = 0`, `0 < N_t`) reference residual bound: the first-order startup
extrapolation defect `c_*(0) - c_*(dt / 2)` contributes `C_start * dt` on top of
`C_res * (dt ^ 2 + 𝔄_{M,N,K}(T) + 𝔔_{M,N,K}(T))`. -/
theorem careSAV_reference_residual_startup_le
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min) (hL_b : 0 ≤ L_b)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ}
    {c_star c_star' c_star'' c_star''' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' r'' r''' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T))
    (hc_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star (c_star' t) (Set.Icc 0 T) t)
    (hc_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star' (c_star'' t) (Set.Icc 0 T) t)
    (hc_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star'' (c_star''' t) (Set.Icc 0 T) t)
    (hc1_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star' t‖ ≤ M_c1)
    (hc2_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star'' t‖ ≤ M_c2)
    (hc3_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star''' t‖ ≤ M_c3)
    (hr_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (r' t) (Set.Icc 0 T) t)
    (hr_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r' (r'' t) (Set.Icc 0 T) t)
    (hr_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r'' (r''' t) (Set.Icc 0 T) t)
    (hr_bdd : ∀ t ∈ Set.Icc 0 T, |r t| ≤ B_r)
    (hr2_bdd : ∀ t ∈ Set.Icc 0 T, |r'' t| ≤ M_r2)
    (hr3_bdd : ∀ t ∈ Set.Icc 0 T, |r''' t| ≤ M_r3)
    (S : Set (EuclideanSpace ℝ (Fin K)))
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x -
        careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ y‖ ≤ L_b * ‖x - y‖)
    (hb_S_bdd : ∀ x ∈ S, ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x‖ ≤ B_b)
    (hc_star_S : ∀ t ∈ Set.Icc 0 T, c_star t ∈ S)
    {dt : ℝ} {N_t : ℕ} (hdt : 0 < dt) (hNt_pos : 0 < N_t) (hNt_dt : (N_t : ℝ) * dt ≤ T) :
    let ψ := careBasisFun φ T_mat
    let b_K := careSAVDirVec Q ψ E₁_Q U C₀
    let C_start := careSAVStartupResidualConst L_b B_r M_c1
    let C_res := careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 +
      careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
    careSAVResidualNorm (careSAVRefResidualC G_K dt c_star d_star 0)
        (careSAVRefResidualD L_K dt b_K c_star d_star r 0)
        (careSAVRefResidualR dt b_K c_star r 0) ≤
      C_start * dt + C_res * (dt ^ 2 + careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
        careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) := by
  intro ψ b_K C_start C_res
  have hdt_le_T : dt ≤ T := by
    have h1 : (1 : ℝ) ≤ (N_t : ℝ) := Nat.one_le_cast.mpr hNt_pos
    calc dt = 1 * dt := (one_mul dt).symm
      _ ≤ (N_t : ℝ) * dt := mul_le_mul_of_nonneg_right h1 hdt.le
      _ ≤ T := hNt_dt
  have hsub0 : Set.Icc (0 : ℝ) (0 + dt) ⊆ Set.Icc 0 T :=
    fun s hs ↦ ⟨hs.1, hs.2.trans (by linarith)⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hdt.le.trans hdt_le_T⟩
  have hhalf_mem : (0 : ℕ) * dt + dt / 2 ∈ Set.Icc 0 T := by
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact ⟨by linarith, by linarith⟩
  have hB_L : 0 ≤ B_L := (norm_nonneg _).trans (hL_bdd 0 h0_mem)
  have hB_ϕ' : 0 ≤ B_ϕ' := (norm_nonneg _).trans (hϕ'_bdd 0 h0_mem)
  have hB_U : 0 ≤ B_U := (norm_nonneg _).trans (hU_bdd 0 h0_mem)
  have hB_b : 0 ≤ B_b := (norm_nonneg _).trans (hb_S_bdd _ (hc_star_S 0 h0_mem))
  have hB_r : 0 ≤ B_r := (abs_nonneg _).trans (hr_bdd 0 h0_mem)
  have hMc1 : 0 ≤ M_c1 := (norm_nonneg _).trans (hc1_bdd 0 h0_mem)
  have hMc2 : 0 ≤ M_c2 := (norm_nonneg _).trans (hc2_bdd 0 h0_mem)
  have hMc3 : 0 ≤ M_c3 := (norm_nonneg _).trans (hc3_bdd 0 h0_mem)
  have hMr2 : 0 ≤ M_r2 := (abs_nonneg _).trans (hr2_bdd 0 h0_mem)
  have hMr3 : 0 ≤ M_r3 := (abs_nonneg _).trans (hr3_bdd 0 h0_mem)
  have hc0_S : careSAVExtrapolate 0 (c_star (((0 - 1 : ℕ) : ℝ) * dt))
      (c_star ((0 : ℕ) * dt)) ∈ S := by
    simp only [careSAVExtrapolate_zero, Nat.cast_zero, zero_mul]
    exact hc_star_S 0 h0_mem
  have hext_err : ‖careSAVExtrapolate 0 (c_star (((0 - 1 : ℕ) : ℝ) * dt))
      (c_star ((0 : ℕ) * dt)) - c_star ((0 : ℕ) * dt + dt / 2)‖ ≤ (M_c1 / 2) * dt := by
    simp only [careSAVExtrapolate_zero, Nat.cast_zero, zero_mul]
    exact norm_startup_sub_midpoint_le hdt.le
      (fun s hs ↦ (hc_deriv1 s (hsub0 hs)).mono hsub0)
      (fun s hs ↦ hc1_bdd s (hsub0 hs))
  have hcore := careSAV_reference_residual_core L_K G_K b_K S hdt hL_b hb_lip hb_S_bdd
    (d_star := d_star) hc_star_S hc_deriv1 hc_deriv2 hc_deriv3 hc1_bdd hc2_bdd hc3_bdd
    hr_deriv1 hr_deriv2 hr_deriv3 hr_bdd hr2_bdd hr3_bdd hNt_pos hNt_dt hc0_S hext_err
  have hsp := care_spatial_consistency_explicit_le Q φ hT_mat hQ_K ι L G L_H G_H D hcare_D
    hL_int hG_int L_K G_K E₁ E₁_Q U C₀ T hinj_H
    (isNodalSamplingInjective_graphLift Q φ ι L_H hinj_H)
    (isNodalSamplingInjective_graphLift Q φ ι G_H hinj_H)
    hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b hstab_H hstab_L hstab_G heq_norm
    hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq hc hc' hd hr_lb hr_hat_lb hU_lip
    hL_bdd hG_bdd hϕ'_bdd hU_bdd
    (fun t ht ↦ hb_S_bdd _ (hc_star_S t ht)) hQ_bdd hhalf_mem
  have hC_time_nn := careSAVTemporalResidualConst_nonneg L_K hL_b hB_b hB_r hMc1 hMc2 hMc3
    hMr2 hMr3
  have hC_sp_nn := careSpatialConsistencyConst_nonneg hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b
  have hA_nn := careTrajectoryApproxError_nonneg Q Q_K φ ι L_H G_H ϕ ϕ' μ T
  have hQ_nn := careQuadratureConsistencyError_nonneg Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T
  have hextra_nn : 0 ≤ (B_r + (1 / 2 : ℝ) * M_c1) * L_b * ((3 / 8 : ℝ) * M_c2) * dt ^ 2 := by
    positivity
  dsimp only [C_start, C_res, ψ, b_K] at *
  set C_time := careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3
  set C_sp := careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
  set ErrA := careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T
  set ErrQ := careQuadratureConsistencyError Q (careBasisFun φ T_mat) ι L G L_K G_K E₁ E₁_Q U
    ϕ ϕ' μ T
  have htime_le : ((1 + (1 / 2 : ℝ) * B_b) * (M_c3 / 24) + ‖L_K‖ * (M_c2 / 8) +
        B_b * (M_r2 / 8) + M_r3 / 24) * dt ^ 2 ≤ C_time * dt ^ 2 := by
    have hC_time_eq : C_time = ((1 + (1 / 2 : ℝ) * B_b) * (M_c3 / 24) + ‖L_K‖ * (M_c2 / 8) +
        B_b * (M_r2 / 8) + M_r3 / 24) +
        (B_r + (1 / 2 : ℝ) * M_c1) * L_b * ((3 / 8 : ℝ) * M_c2) := by
      dsimp only [C_time]; rw [careSAVTemporalResidualConst_def]
    linarith [show C_time * dt ^ 2 = ((1 + (1 / 2 : ℝ) * B_b) * (M_c3 / 24) +
      ‖L_K‖ * (M_c2 / 8) + B_b * (M_r2 / 8) + M_r3 / 24) * dt ^ 2 +
      (B_r + (1 / 2 : ℝ) * M_c1) * L_b * ((3 / 8 : ℝ) * M_c2) * dt ^ 2 by rw [hC_time_eq]; ring]
  have hstart_eq : (B_r + (1 / 2 : ℝ) * M_c1) * L_b * (M_c1 / 2 * dt) =
      careSAVStartupResidualConst L_b B_r M_c1 * dt := by
    rw [careSAVStartupResidualConst_def]; ring
  rw [hstart_eq] at hcore
  have h1 : C_time * dt ^ 2 ≤ C_time * (dt ^ 2 + ErrA + ErrQ) :=
    mul_le_mul_of_nonneg_left (by linarith [hA_nn, hQ_nn]) hC_time_nn
  have h2 : C_sp * (ErrA + ErrQ) ≤ C_sp * (dt ^ 2 + ErrA + ErrQ) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg dt]) hC_sp_nn
  linarith

end ResidualBounds

end ReferenceTrajectoryResiduals

end Papers.arxiv_2608_25300
