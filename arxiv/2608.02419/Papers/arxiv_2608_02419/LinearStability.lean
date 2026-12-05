module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.Scheme
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

/-!
# General Linear Stability Analysis of the GPI Scheme

Formalization of Section 3.0 of `GPI_Scheme.tex`: mesoscopic and macroscopic error amplification
factors on the non-autonomous Dahlquist test problem `du/dt = λ(t) u`, exact linear rollout for
general, Forward Euler, perfect (`exp`), and order-`q` explicit Runge--Kutta inner integrators,
exact agreement with `ButcherTableau.stabilityFunction`, polynomial degree and boundedness of the
`ρ`-plane stability region via `Dahlquist.stabilityRegion`, `2πi`-periodicity and unboundedness of
the `Θ`-plane stability region under perfect inner integration versus boundedness under numerical
explicit RK inner integrators (`expTaylorPoly q`, `q ≥ 1`), and an intended-domain non-vacuity
witness on `ℝ × ℝ`.

## Main declarations

  - `mesoAmplification`, `macroAmplification`, `constRhoMacroAmplification`,
    `macroAmplification_const_eq`: linear amplification factors over meso and macro steps.
  - `gpiMesoStep_linear`, `gpiMacroStep_linear`, `gpiMacroStep_euler_linear`,
    `gpiMacroStep_exp_linear`, `gpiMacroStep_expTaylor_linear`: exact scalar linear error rollout.
  - `det_gpiButcherTableau_stabilityPencil`, `gpiButcherTableau_stabilityFunction_eq`: exact
    identification with `ButcherTableau.stabilityFunction`.
  - `constRhoMacroPolynomial`, `natDegree_constRhoMacroPolynomial`, `gpiStabilityRegion`,
    `isBounded_gpiStabilityRegion`, `isBounded_gpiStabilityRegion_of_nonneg`: polynomial degree and
    boundedness in the `ρ`-plane.
  - `gpiThetaStabilityRegion`, `constRhoMacroAmplification_one`,
    `gpiThetaStabilityRegion_exp_periodic`, `not_isBounded_gpiThetaStabilityRegion_exp`,
    `isBounded_gpiThetaStabilityRegion_expTaylorPoly`, `isBounded_gpiThetaStabilityRegion_euler`,
    `not_isAStableAmplification_gpi_expTaylorPoly`: `Θ`-plane periodicity/unboundedness for `exp`
    vs boundedness and non-$A$-stability for explicit numerical inner integrators.
  - `gpiNonVacuityWitness`: non-vacuity check on `ℝ × ℝ`.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Test_eqn}`--`\label{eqn:Stability_Gap_Const_lam_delT}` and the discussion of
    Figures `\label{fig:Stability_Perfect_Inner}`--`\label{fig:Stability_NonPerfect_Inner}`.

## Formalization Notes

None in Section 3.0.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2608_02419

/-! ### Linear Stability Amplification Factors and Error Rollout -/

section AmplificationFactors

/-- Complex mesoscopic linear amplification factor `((R + 1) * ρ M - R) * ∏_{p < M} ρ p`. -/
noncomputable def mesoAmplification (R : ℝ) (M : ℕ) (ρ : Fin (M + 1) → ℂ) : ℂ :=
  ((↑R + 1) * ρ (Fin.last M) - ↑R) * ∏ p : Fin M, ρ p.castSucc
lemma mesoAmplification_def (R : ℝ) (M : ℕ) (ρ : Fin (M + 1) → ℂ) :
    mesoAmplification R M ρ = ((↑R + 1) * ρ (Fin.last M) - ↑R) * ∏ p : Fin M, ρ p.castSucc := rfl
@[simp, grind =] lemma mesoAmplification_apply (R : ℝ) (M : ℕ) (ρ : Fin (M + 1) → ℂ) :
    mesoAmplification R M ρ = ((↑R + 1) * ρ (Fin.last M) - ↑R) * ∏ p : Fin M, ρ p.castSucc := rfl

/-- Complex macroscopic linear amplification factor `∏_{m < l} σ^{n,m}`. -/
noncomputable def macroAmplification (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (ρ : (m : Fin l) → Fin (M m + 1) → ℂ) : ℂ :=
  ∏ m : Fin l, mesoAmplification (R m) (M m) (ρ m)
lemma macroAmplification_def (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (ρ : (m : Fin l) → Fin (M m + 1) → ℂ) :
    macroAmplification l M R ρ = ∏ m : Fin l, mesoAmplification (R m) (M m) (ρ m) := rfl
@[simp, grind =] lemma macroAmplification_apply (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (ρ : (m : Fin l) → Fin (M m + 1) → ℂ) :
    macroAmplification l M R ρ = ∏ m : Fin l, mesoAmplification (R m) (M m) (ρ m) := rfl
lemma macroAmplification_zero (M : Fin 0 → ℕ) (R : Fin 0 → ℝ)
    (ρ : (m : Fin 0) → Fin (M m + 1) → ℂ) : macroAmplification 0 M R ρ = 1 := by simp
lemma macroAmplification_succ (l : ℕ) (M : Fin (l + 1) → ℕ) (R : Fin (l + 1) → ℝ)
    (ρ : (m : Fin (l + 1)) → Fin (M m + 1) → ℂ) :
    macroAmplification (l + 1) M R ρ =
      mesoAmplification (R 0) (M 0) (ρ 0) *
        macroAmplification l (fun m ↦ M m.succ) (fun m ↦ R m.succ) (fun m ↦ ρ m.succ) := by
  simp [Fin.prod_univ_succ]

/-- Constant-`ρ` macroscopic amplification `(∏ m, ((R m + 1) * ρ - R m)) * ρ ^ ∑ m, M m`. -/
noncomputable def constRhoMacroAmplification (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (ρ : ℂ) : ℂ :=
  (∏ m : Fin l, ((↑(R m) + 1) * ρ - ↑(R m))) * ρ ^ (∑ m : Fin l, M m)
lemma constRhoMacroAmplification_def (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) (ρ : ℂ) :
    constRhoMacroAmplification l M R ρ =
      (∏ m : Fin l, ((↑(R m) + 1) * ρ - ↑(R m))) * ρ ^ (∑ m : Fin l, M m) := rfl
@[simp, grind =] lemma constRhoMacroAmplification_apply (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (ρ : ℂ) :
    constRhoMacroAmplification l M R ρ =
      (∏ m : Fin l, ((↑(R m) + 1) * ρ - ↑(R m))) * ρ ^ (∑ m : Fin l, M m) := rfl

/-- Specialization of `macroAmplification` to a uniform micro amplification `ρ`. -/
theorem macroAmplification_const_eq (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) (ρ : ℂ) :
    macroAmplification l M R (fun _ _ ↦ ρ) = constRhoMacroAmplification l M R ρ := by
  simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- At `ρ = 1`, `constRhoMacroAmplification l M R 1 = 1` unconditionally for all parameters. -/
@[grind =] theorem constRhoMacroAmplification_one (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) :
    constRhoMacroAmplification l M R 1 = 1 := by
  simp [constRhoMacroAmplification_apply]

end AmplificationFactors

section LinearErrorRollout

private lemma gpiMicroStates_linear {E : Type*} [AddCommGroup E] [Module ℂ E]
    (μ : ℝ → ℝ → ℂ) (t₀ : ℝ) (δT : ℕ → ℝ) (u₀ : E) (k : ℕ) :
    gpiMicroStates (fun t h u ↦ μ t h • u) t₀ δT u₀ k =
      (∏ p : Fin k, μ (gpiMicroTimes t₀ δT p.1) (δT p.1)) • u₀ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [gpiMicroStates_succ, ih, smul_smul, Fin.prod_univ_castSucc, mul_comm]; rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

private lemma real_smul_eq_ofReal_smul (r : ℝ) (v : E) : r • v = (↑r : ℂ) • v := by
  have h : (↑r : ℂ) • v = r • (1 : ℂ) • v := by rw [← smul_assoc, Complex.real_smul]; simp
  rw [h, one_smul]

/-- Mesoscopic error/state rollout for a linear inner integrator `u ↦ μ(t, h) • u`. -/
theorem gpiMesoStep_linear (μ : ℝ → ℝ → ℂ) (M : ℕ) (t₀ dT : ℝ) (δT : Fin (M + 1) → ℝ)
    (u₀ : E) (hlast : δT (Fin.last M) ≠ 0) :
    gpiMesoStep (fun t h u ↦ μ t h • u) M t₀ dT δT u₀ =
      mesoAmplification (gpiRatio M dT δT) M
        (fun p ↦ μ (gpiMicroTimes t₀ (gpiExtendMicroSteps δT) p.1) (δT p)) • u₀ := by
  rw [gpiMesoStep_eq_extrapolationForm _ M t₀ dT δT u₀ hlast, gpiExtrapolationForm_apply,
    gpiMicroStates_succ, gpiExtendMicroSteps_of_lt δT (Nat.lt_succ_self M), gpiMicroStates_linear]
  have hlastIdx : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = Fin.last M := rfl
  have hprod : (∏ p : Fin M, μ (gpiMicroTimes t₀ (gpiExtendMicroSteps δT) p.1)
      (gpiExtendMicroSteps δT p.1)) =
      ∏ p : Fin M, μ (gpiMicroTimes t₀ (gpiExtendMicroSteps δT) p.1) (δT p.castSucc) :=
    Finset.prod_congr rfl fun p _ ↦ by
      rw [gpiExtendMicroSteps_of_lt δT (Nat.lt_succ_of_lt p.2)]; rfl
  rw [hlastIdx, hprod, real_smul_eq_ofReal_smul (gpiRatio M dT δT + 1),
    real_smul_eq_ofReal_smul (gpiRatio M dT δT), smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1; simp only [mesoAmplification_apply, Complex.ofReal_add, Complex.ofReal_one,
    Fin.val_castSucc, Fin.val_last]
  ring

/-- Macroscopic error/state rollout for a linear inner integrator `u ↦ μ(t, h) • u`. -/
theorem gpiMacroStep_linear (μ : ℝ → ℝ → ℂ) (l : ℕ) (t₀ : ℝ) (dT : Fin l → ℝ)
    (M : Fin l → ℕ) (δT : (m : Fin l) → Fin (M m + 1) → ℝ) (u₀ : E)
    (hlast : ∀ m : Fin l, δT m (Fin.last (M m)) ≠ 0) :
    gpiMacroStep (fun t h u ↦ μ t h • u) l t₀ dT M δT u₀ =
      macroAmplification l M (fun m ↦ gpiRatio (M m) (dT m) (δT m))
        (fun m p ↦ μ (gpiMicroTimes (gpiMesoStartTime t₀ dT m)
          (gpiExtendMicroSteps (δT m)) p.1) (δT m p)) • u₀ := by
  induction l generalizing t₀ u₀ with
  | zero => simp
  | succ k ih =>
    rw [gpiMacroStep_succ, gpiMesoStep_linear _ _ _ _ _ _ (hlast 0),
      ih (t₀ + dT 0) _ _ _ _ (fun m ↦ hlast m.succ), smul_smul, macroAmplification_succ]
    congr 1; simp only [gpiMesoStartTime_zero, gpiMesoStartTime_succ]; ring

/-- Forward Euler linear macro rollout for the scalar test equation `u' = lam(t) u`. -/
theorem gpiMacroStep_euler_linear (lam : ℝ → ℂ) (l : ℕ) (t₀ : ℝ) (dT : Fin l → ℝ)
    (M : Fin l → ℕ) (δT : (m : Fin l) → Fin (M m + 1) → ℝ) (u₀ : E)
    (hlast : ∀ m : Fin l, δT m (Fin.last (M m)) ≠ 0) :
    gpiMacroStep (gpiEulerMicroStep (fun t u ↦ lam t • u)) l t₀ dT M δT u₀ =
      macroAmplification l M (fun m ↦ gpiRatio (M m) (dT m) (δT m))
        (fun m p ↦ 1 + ↑(δT m p) * lam (gpiMicroTimes (gpiMesoStartTime t₀ dT m)
          (gpiExtendMicroSteps (δT m)) p.1)) • u₀ := by
  have hfun : gpiEulerMicroStep (fun t (u : E) ↦ lam t • u) =
      fun t (h : ℝ) (u : E) ↦ (1 + (↑h : ℂ) * lam t) • u := by
    ext t h u
    rw [gpiEulerMicroStep_apply, real_smul_eq_ofReal_smul h, smul_smul, add_smul, one_smul]
  exact (congrArg (fun Φ ↦ gpiMacroStep Φ l t₀ dT M δT u₀) hfun).trans
    (gpiMacroStep_linear _ l t₀ dT M δT u₀ hlast)

/-- Perfect-inner-integrator (`exp(h * lam(t))`) linear macro rollout for the test equation. -/
theorem gpiMacroStep_exp_linear (lam : ℝ → ℂ) (l : ℕ) (t₀ : ℝ) (dT : Fin l → ℝ)
    (M : Fin l → ℕ) (δT : (m : Fin l) → Fin (M m + 1) → ℝ) (u₀ : E)
    (hlast : ∀ m : Fin l, δT m (Fin.last (M m)) ≠ 0) :
    gpiMacroStep (fun t h (u : E) ↦ Complex.exp (↑h * lam t) • u) l t₀ dT M δT u₀ =
      macroAmplification l M (fun m ↦ gpiRatio (M m) (dT m) (δT m))
        (fun m p ↦ Complex.exp (↑(δT m p) * lam (gpiMicroTimes (gpiMesoStartTime t₀ dT m)
          (gpiExtendMicroSteps (δT m)) p.1))) • u₀ :=
  gpiMacroStep_linear (fun t h ↦ Complex.exp (↑h * lam t)) l t₀ dT M δT u₀ hlast

/-- General order-`q` explicit Runge--Kutta inner-integrator linear macro rollout using
`Dahlquist.expTaylorPoly q`. -/
theorem gpiMacroStep_expTaylor_linear (q : ℕ) (lam : ℝ → ℂ) (l : ℕ) (t₀ : ℝ) (dT : Fin l → ℝ)
    (M : Fin l → ℕ) (δT : (m : Fin l) → Fin (M m + 1) → ℝ) (u₀ : E)
    (hlast : ∀ m : Fin l, δT m (Fin.last (M m)) ≠ 0) :
    gpiMacroStep (fun t h (u : E) ↦ Dahlquist.expTaylorPoly q (↑h * lam t) • u) l t₀ dT M δT u₀ =
      macroAmplification l M (fun m ↦ gpiRatio (M m) (dT m) (δT m))
        (fun m p ↦ Dahlquist.expTaylorPoly q
          (↑(δT m p) * lam (gpiMicroTimes (gpiMesoStartTime t₀ dT m)
            (gpiExtendMicroSteps (δT m)) p.1))) • u₀ :=
  gpiMacroStep_linear (fun t h ↦ Dahlquist.expTaylorPoly q (↑h * lam t)) l t₀ dT M δT u₀ hlast

end LinearErrorRollout

/-! ### Link to `ButcherTableau.stabilityFunction` -/

section StabilityFunctionLink

private lemma sum_fin_lt_eq_sum_range_c {α : Type*} [AddCommMonoid α] {M : ℕ}
    (f : ℕ → α) (k : Fin (M + 1)) :
    (∑ j : Fin (M + 1), if j < k then f j.1 else 0) = ∑ p ∈ Finset.range k.1, f p := by
  simp_rw [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun p ↦ if p < k.1 then f p else 0) (M + 1),
    ← Finset.sum_filter]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans h k.2, h⟩⟩

/-- Determinant of the stability pencil `I - z A` of `gpiButcherTableau` is identically `1`. -/
theorem det_gpiButcherTableau_stabilityPencil {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ) (z : ℂ) :
    ((gpiButcherTableau dT δT).stabilityPencil z).det = 1 := by
  have htri : ((gpiButcherTableau dT δT).stabilityPencil z)ᵀ.BlockTriangular id := fun i j h ↦ by
    have hlt : j < i := h
    simp [Matrix.transpose_apply, Matrix.one_apply_ne hlt.ne, not_lt_of_gt hlt]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ by simp

private lemma sum_range_mul_prod_sub (ρ : ℕ → ℂ) (k : ℕ) :
    ∑ p ∈ Finset.range k, (ρ p - 1) * ∏ q ∈ Finset.range p, ρ q =
      (∏ q ∈ Finset.range k, ρ q) - 1 := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]; ring

/-- **Exact Link to `ButcherTableau.stabilityFunction`**: for `dT ≠ 0` and `δT (Fin.last M) ≠ 0`,
evaluating `ButcherTableau.stabilityFunction` of `gpiButcherTableau dT δT` at `lam * dT` equals
`mesoAmplification (gpiRatio M dT δT) M (fun p ↦ 1 + lam * δT p)`. -/
theorem gpiButcherTableau_stabilityFunction_eq {M : ℕ} (dT : ℝ) (δT : Fin (M + 1) → ℝ)
    (lam : ℂ) (hdT : dT ≠ 0) (hlast : δT (Fin.last M) ≠ 0) :
    (gpiButcherTableau dT δT).stabilityFunction (lam * ↑dT) =
      mesoAmplification (gpiRatio M dT δT) M (fun p ↦ 1 + lam * ↑(δT p)) := by
  let T := gpiButcherTableau dT δT; let z : ℂ := lam * ↑dT
  let ρ : Fin (M + 1) → ℂ := fun p ↦ 1 + lam * ↑(δT p)
  let ρnat : ℕ → ℂ := fun p ↦ if hp : p < M + 1 then ρ ⟨p, hp⟩ else 1
  let Ynat : ℕ → ℂ := fun k ↦ ∏ p ∈ Finset.range k, ρnat p
  let Y : Fin (M + 1) → ℂ := fun i ↦ Ynat i.1
  have hdT_c : (↑dT : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdT
  have hpencil : T.stabilityPencil z *ᵥ Y = 1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, ButcherTableau.stabilityPencil_apply,
      sub_mul, Finset.sum_sub_distrib, Pi.one_apply]
    have hdiag : (∑ j : Fin (M + 1), (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i j * Y j) =
        Y i := by simp [Matrix.one_apply]
    have hsub : (∑ j : Fin (M + 1), z * ↑(T.matrix i j) * Y j) = Y i - 1 := by
      have hterm : ∀ j : Fin (M + 1), z * ↑(T.matrix i j) * Y j =
          if j < i then (ρnat j.1 - 1) * Ynat j.1 else 0 := fun j ↦ by
        rw [show T = gpiButcherTableau dT δT from rfl, gpiButcherTableau_matrix_apply]
        split_ifs with hji
        · simp only [z, ρnat, ρ, j.2, ↓reduceDIte, Y, Complex.ofReal_div]
          rw [mul_assoc lam (↑dT : ℂ), mul_div_cancel₀ _ hdT_c]; ring
        · simp
      simp_rw [hterm, sum_fin_lt_eq_sum_range_c (fun p ↦ (ρnat p - 1) * Ynat p) i]
      exact sum_range_mul_prod_sub ρnat i.1
    rw [hdiag, hsub]; ring
  have hdet : (T.stabilityPencil z).det ≠ 0 := by
    rw [det_gpiButcherTableau_stabilityPencil]; exact one_ne_zero
  have hinv : (T.stabilityPencil z)⁻¹ *ᵥ 1 = Y := by
    calc (T.stabilityPencil z)⁻¹ *ᵥ 1
        = (T.stabilityPencil z)⁻¹ *ᵥ ((T.stabilityPencil z) *ᵥ Y) := by rw [hpencil]
      _ = ((T.stabilityPencil z)⁻¹ * T.stabilityPencil z) *ᵥ Y := Matrix.mulVec_mulVec _ _ _
      _ = Y := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hY_last : Y (Fin.last M) = ∏ p : Fin M, ρ p.castSucc := by
    dsimp [Y, Ynat]; rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun p _ ↦ by simp [ρnat]; rfl
  have hdot_init : (∑ j : Fin M, z * (T.complexWeights j.castSucc * Y j.castSucc)) =
      Y (Fin.last M) - 1 := by
    have hterm : ∀ j : Fin M,
        z * (T.complexWeights j.castSucc * Y j.castSucc) = (ρnat j.1 - 1) * Ynat j.1 := fun j ↦ by
      rw [ButcherTableau.complexWeights_apply, show T = gpiButcherTableau dT δT from rfl,
        gpiButcherTableau_weights_castSucc]
      simp only [z, ρnat, ρ, Nat.lt_succ_of_lt j.2, ↓reduceDIte, Complex.ofReal_div, Y,
        Fin.val_castSucc]
      rw [← mul_assoc, mul_assoc lam (↑dT : ℂ), mul_div_cancel₀ _ hdT_c]
      have hcast : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (M + 1)) = j.castSucc := rfl
      rw [hcast]; ring
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun p ↦ (ρnat p - 1) * Ynat p) M]
    exact sum_range_mul_prod_sub ρnat M
  have hdot_last : z * (T.complexWeights (Fin.last M) * Y (Fin.last M)) =
      lam * (↑dT - ∑ j : Fin M, ↑(δT j.castSucc)) * Y (Fin.last M) := by
    rw [ButcherTableau.complexWeights_apply, show T = gpiButcherTableau dT δT from rfl,
      gpiButcherTableau_weights_last]
    simp only [z, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_div]
    have hmul : (↑dT : ℂ) * (1 - ∑ j : Fin M, (↑(δT j.castSucc) : ℂ) / ↑dT) =
        ↑dT - ∑ j : Fin M, ↑(δT j.castSucc) := by
      rw [mul_sub, mul_one, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ _ hdT_c)
    rw [← mul_assoc, mul_assoc lam ↑dT, hmul]
  have hlast_c : (↑(δT (Fin.last M)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlast
  have hcoeff : (↑(gpiRatio M dT δT) + 1) * ρ (Fin.last M) - ↑(gpiRatio M dT δT) =
      1 + lam * (↑dT - ∑ j : Fin M, ↑(δT j.castSucc)) := by
    rw [gpiRatio_apply, Fin.sum_univ_castSucc]; simp only [ρ]; push_cast
    field_simp [hlast_c]; ring
  rw [T.stabilityFunction_of_det_ne_zero hdet, hinv, dotProduct, Fin.sum_univ_castSucc,
    mul_add, Finset.mul_sum, hdot_init, hdot_last, mesoAmplification_apply, ← hY_last, hcoeff]; ring

end StabilityFunctionLink

/-! ### Stability Regions in the `ρ`-Plane and `Θ`-Plane -/

section StabilityRegions

/-- Polynomial representation of the constant-`ρ` macroscopic amplification factor `σ^n(ρ)`. -/
noncomputable def constRhoMacroPolynomial (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) :
    Polynomial ℂ :=
  (∏ m : Fin l, (Polynomial.C ((↑(R m) : ℂ) + 1) * Polynomial.X - Polynomial.C (↑(R m) : ℂ))) *
    Polynomial.X ^ (∑ m : Fin l, M m)
lemma constRhoMacroPolynomial_def (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) :
    constRhoMacroPolynomial l M R =
      (∏ m : Fin l, (Polynomial.C ((↑(R m) : ℂ) + 1) * Polynomial.X -
        Polynomial.C (↑(R m) : ℂ))) * Polynomial.X ^ (∑ m : Fin l, M m) := rfl
@[simp, grind =] lemma constRhoMacroPolynomial_eval (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (ρ : ℂ) :
    (constRhoMacroPolynomial l M R).eval ρ = constRhoMacroAmplification l M R ρ := by
  simp [constRhoMacroPolynomial_def, Polynomial.eval_prod]

/-- Natural degree of `constRhoMacroPolynomial l M R` equals `l + ∑ m, M m` whenever
`∀ m, R m ≠ -1`. -/
theorem natDegree_constRhoMacroPolynomial (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (hR : ∀ m : Fin l, R m ≠ -1) :
    (constRhoMacroPolynomial l M R).natDegree = l + ∑ m : Fin l, M m := by
  let lin : Fin l → Polynomial ℂ := fun m ↦
    Polynomial.C ((↑(R m) : ℂ) + 1) * Polynomial.X - Polynomial.C (↑(R m) : ℂ)
  have hlin_deg : ∀ m : Fin l, (lin m).natDegree = 1 := fun m ↦ by
    have hne : (↑(R m) : ℂ) + 1 ≠ 0 := fun h0 ↦
      hR m (by exact_mod_cast eq_neg_of_add_eq_zero_left h0)
    simpa [lin, Polynomial.natDegree_sub_C] using Polynomial.natDegree_C_mul_X _ hne
  have hlin_ne : ∀ m : Fin l, lin m ≠ 0 := fun m hm ↦ by simpa [hm] using hlin_deg m
  have hprod_ne : (∏ m : Fin l, lin m) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlin_ne m
  have hprod_deg : (∏ m : Fin l, lin m).natDegree = l := by
    rw [Polynomial.natDegree_prod _ _ (fun m _ ↦ hlin_ne m)]; simp [hlin_deg]
  have hpow_ne : (Polynomial.X ^ (∑ m : Fin l, M m) : Polynomial ℂ) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [constRhoMacroPolynomial_def, Polynomial.natDegree_mul hprod_ne hpow_ne, hprod_deg,
    Polynomial.natDegree_X_pow]

/-- Complex stability region `{ρ ∈ ℂ | ‖constRhoMacroAmplification l M R ρ‖ ≤ 1}` in the
amplification-factor plane via `Dahlquist.stabilityRegion`. -/
noncomputable def gpiStabilityRegion (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) : Set ℂ :=
  Dahlquist.stabilityRegion (constRhoMacroAmplification l M R)
lemma gpiStabilityRegion_def (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) :
    gpiStabilityRegion l M R = Dahlquist.stabilityRegion (constRhoMacroAmplification l M R) := rfl
@[simp, grind =] lemma mem_gpiStabilityRegion_iff {l : ℕ} {M : Fin l → ℕ} {R : Fin l → ℝ}
    {ρ : ℂ} :
    ρ ∈ gpiStabilityRegion l M R ↔ ‖constRhoMacroAmplification l M R ρ‖ ≤ 1 :=
  Dahlquist.mem_stabilityRegion_iff

/-- Boundedness of the GPI stability region via `Dahlquist.isBounded_stabilityRegion_poly` whenever
`1 ≤ l + ∑ m, M m` and `∀ m, R m ≠ -1`. -/
theorem isBounded_gpiStabilityRegion (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (hlM : 1 ≤ l + ∑ m : Fin l, M m) (hR : ∀ m : Fin l, R m ≠ -1) :
    Bornology.IsBounded (gpiStabilityRegion l M R) := by
  have heq : gpiStabilityRegion l M R =
      Dahlquist.stabilityRegion (constRhoMacroPolynomial l M R).eval := by ext ρ; simp
  rw [heq]
  exact Dahlquist.isBounded_stabilityRegion_poly
    (by rw [natDegree_constRhoMacroPolynomial l M R hR]; exact hlM)

/-- Corollary: `gpiStabilityRegion l M R` is bounded whenever `1 ≤ l + ∑ m, M m` and all
extrapolation ratios `R m` are nonnegative. -/
theorem isBounded_gpiStabilityRegion_of_nonneg (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (hlM : 1 ≤ l + ∑ m : Fin l, M m) (hR : ∀ m : Fin l, 0 ≤ R m) :
    Bornology.IsBounded (gpiStabilityRegion l M R) :=
  isBounded_gpiStabilityRegion l M R hlM fun m hm ↦ by linarith [hR m]

/-- Complex stability region in the `Θ = λ δT` plane for a chosen inner amplification map
`innerAmp : ℂ → ℂ`, defined via `Dahlquist.stabilityRegion`. -/
noncomputable def gpiThetaStabilityRegion (innerAmp : ℂ → ℂ) (l : ℕ) (M : Fin l → ℕ)
    (R : Fin l → ℝ) : Set ℂ :=
  Dahlquist.stabilityRegion (fun Θ ↦ constRhoMacroAmplification l M R (innerAmp Θ))
lemma gpiThetaStabilityRegion_def (innerAmp : ℂ → ℂ) (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) :
    gpiThetaStabilityRegion innerAmp l M R =
      Dahlquist.stabilityRegion (fun Θ ↦ constRhoMacroAmplification l M R (innerAmp Θ)) := rfl
@[simp, grind =] lemma mem_gpiThetaStabilityRegion_iff {innerAmp : ℂ → ℂ} {l : ℕ}
    {M : Fin l → ℕ} {R : Fin l → ℝ} {Θ : ℂ} :
    Θ ∈ gpiThetaStabilityRegion innerAmp l M R ↔
      ‖constRhoMacroAmplification l M R (innerAmp Θ)‖ ≤ 1 :=
  Dahlquist.mem_stabilityRegion_iff

/-- Under perfect inner integration `Complex.exp`, the `Θ`-plane stability region is invariant
under imaginary shifts by integer multiples of `2 π i`. -/
theorem gpiThetaStabilityRegion_exp_periodic (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (k : ℤ) (Θ : ℂ) :
    Θ + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ gpiThetaStabilityRegion Complex.exp l M R ↔
      Θ ∈ gpiThetaStabilityRegion Complex.exp l M R := by
  have hexp : Complex.exp (Θ + (k : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp Θ := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp [hexp]

/-- Under perfect inner integration `Complex.exp`, the `Θ`-plane stability region is unbounded
along the imaginary axis (containing `2 k π i` for every integer `k`). -/
theorem not_isBounded_gpiThetaStabilityRegion_exp (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ) :
    ¬ Bornology.IsBounded (gpiThetaStabilityRegion Complex.exp l M R) := by
  intro hbdd
  obtain ⟨B, hB⟩ := hbdd.subset_closedBall (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (2 * Real.pi))
  let Θ : ℂ := ((n : ℕ) : ℂ) * (2 * Real.pi * Complex.I)
  have hmem : Θ ∈ gpiThetaStabilityRegion Complex.exp l M R := by
    simp [Θ]
  have hnorm : ‖Θ‖ ≤ B := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hB hmem
  have hΘ_norm : ‖Θ‖ = (n : ℝ) * (2 * Real.pi) := by
    simp only [Θ, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlt : B < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hn
  linarith

/-- Under any order-`q` (`1 ≤ q`) explicit Runge--Kutta inner integrator
(`Dahlquist.expTaylorPoly q`), the `Θ`-plane stability region is bounded whenever `1 ≤ l + ∑ m, M m`
and `∀ m, R m ≠ -1`. -/
theorem isBounded_gpiThetaStabilityRegion_expTaylorPoly {q : ℕ} (hq : 1 ≤ q)
    (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (hlM : 1 ≤ l + ∑ m : Fin l, M m) (hR : ∀ m : Fin l, R m ≠ -1) :
    Bornology.IsBounded (gpiThetaStabilityRegion (Dahlquist.expTaylorPoly q) l M R) := by
  let P : Polynomial ℂ := (constRhoMacroPolynomial l M R).comp (Dahlquist.expTaylorPolynomial q)
  have hP_eval : ∀ Θ : ℂ, P.eval Θ =
      constRhoMacroAmplification l M R (Dahlquist.expTaylorPoly q Θ) := fun Θ ↦ by
    simp [P, Polynomial.eval_comp, Dahlquist.expTaylorPoly_eq_eval]
  have hP_deg : 1 ≤ P.natDegree := by
    rw [Polynomial.natDegree_comp, natDegree_constRhoMacroPolynomial l M R hR,
      Dahlquist.natDegree_expTaylorPolynomial]
    exact Nat.mul_pos hlM hq
  have heq : gpiThetaStabilityRegion (Dahlquist.expTaylorPoly q) l M R =
      Dahlquist.stabilityRegion P.eval := by ext Θ; simp [hP_eval]
  rw [heq]
  exact Dahlquist.isBounded_stabilityRegion_poly hP_deg

/-- Under Forward Euler inner integration `Θ ↦ 1 + Θ`, the `Θ`-plane stability region is bounded
whenever `1 ≤ l + ∑ m, M m` and `∀ m, R m ≠ -1`. -/
theorem isBounded_gpiThetaStabilityRegion_euler (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (hlM : 1 ≤ l + ∑ m : Fin l, M m) (hR : ∀ m : Fin l, R m ≠ -1) :
    Bornology.IsBounded (gpiThetaStabilityRegion (fun Θ : ℂ ↦ 1 + Θ) l M R) := by
  have hfun : (fun Θ : ℂ ↦ 1 + Θ) = Dahlquist.expTaylorPoly 1 := by
    ext Θ; simp [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero]
  rw [hfun]
  exact isBounded_gpiThetaStabilityRegion_expTaylorPoly le_rfl l M R hlM hR

/-- No order-`q` (`1 ≤ q`) explicit Runge--Kutta inner integrator yields an $A$-stable GPI
amplification in the `Θ`-plane when `1 ≤ l + ∑ m, M m` and `∀ m, R m ≠ -1`. -/
theorem not_isAStableAmplification_gpi_expTaylorPoly {q : ℕ} (hq : 1 ≤ q)
    (l : ℕ) (M : Fin l → ℕ) (R : Fin l → ℝ)
    (hlM : 1 ≤ l + ∑ m : Fin l, M m) (hR : ∀ m : Fin l, R m ≠ -1) :
    ¬ Dahlquist.IsAStableAmplification
        (fun Θ ↦ constRhoMacroAmplification l M R (Dahlquist.expTaylorPoly q Θ)) := by
  let P : Polynomial ℂ := (constRhoMacroPolynomial l M R).comp (Dahlquist.expTaylorPolynomial q)
  have hP_eval : (fun Θ ↦ constRhoMacroAmplification l M R (Dahlquist.expTaylorPoly q Θ)) =
      P.eval := funext fun Θ ↦ by simp [P, Polynomial.eval_comp, Dahlquist.expTaylorPoly_eq_eval]
  have hP_deg : 1 ≤ P.natDegree := by
    rw [Polynomial.natDegree_comp, natDegree_constRhoMacroPolynomial l M R hR,
      Dahlquist.natDegree_expTaylorPolynomial]
    exact Nat.mul_pos hlM hq
  rw [hP_eval]
  exact Dahlquist.not_isAStableAmplification_poly hP_deg

end StabilityRegions

/-! ### Non-Vacuity Witness on ℝ × ℝ -/

section NonVacuity

/-- Concrete non-uniform 2-meso, 3-micro-step GPI parameter witness on `ℝ × ℝ` simultaneously
satisfying positive step sizes, nonnegative extrapolation ratios, Butcher explicitness and
order-1 consistency, exact non-autonomous Butcher equivalence, bounded `ρ`- and Euler `Θ`-plane
stability regions, and unbounded perfect-`exp` `Θ`-plane stability region. -/
theorem gpiNonVacuityWitness :
    ∃ (dT : Fin 2 → ℝ) (δT : Fin 2 → Fin 3 → ℝ) (F : ℝ → ℝ × ℝ → ℝ × ℝ),
      (∀ m : Fin 2, 0 < dT m) ∧
      (∑ m : Fin 2, dT m = 1) ∧
      (∀ m : Fin 2, ∀ p : Fin 3, 0 < δT m p) ∧
      (∀ m : Fin 2, 0 ≤ gpiRatio 2 (dT m) (δT m)) ∧
      (∀ m : Fin 2,
        (gpiButcherTableau (dT m) (δT m)).IsExplicit ∧
        (gpiButcherTableau (dT m) (δT m)).IsNodeConsistent ∧
        (gpiButcherTableau (dT m) (δT m)).IsOrderOne ∧
        (∀ i : Fin 3, 0 ≤ (gpiButcherTableau (dT m) (δT m)).weights i)) ∧
      (gpiMesoStep (gpiEulerMicroStep F) 2 0 (dT 0) (δT 0) (1, 1) =
        (gpiButcherTableau (dT 0) (δT 0)).explicitStepNonauto F 0 (dT 0) (1, 1)) ∧
      Bornology.IsBounded
        (gpiStabilityRegion 2 (fun _ ↦ 2) (fun m ↦ gpiRatio 2 (dT m) (δT m))) ∧
      Bornology.IsBounded
        (gpiThetaStabilityRegion (fun Θ : ℂ ↦ 1 + Θ) 2 (fun _ ↦ 2)
          (fun m ↦ gpiRatio 2 (dT m) (δT m))) ∧
      ¬ Bornology.IsBounded
        (gpiThetaStabilityRegion Complex.exp 2 (fun _ ↦ 2)
          (fun m ↦ gpiRatio 2 (dT m) (δT m))) := by
  let dT : Fin 2 → ℝ := ![2 / 5, 3 / 5]
  let δT : Fin 2 → Fin 3 → ℝ := ![ ![1 / 20, 1 / 20, 1 / 10], ![1 / 20, 1 / 10, 1 / 10] ]
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t u ↦ (-t * u.1, u.2 - u.1)
  have hdT : ∀ m : Fin 2, 0 < dT m := fun m ↦ by fin_cases m <;> norm_num [dT]
  have hsumdT : ∑ m : Fin 2, dT m = 1 := by norm_num [Fin.sum_univ_two, dT]
  have hδT : ∀ m : Fin 2, ∀ p : Fin 3, 0 < δT m p := fun m p ↦ by
    fin_cases m <;> fin_cases p <;> norm_num [δT]
  have hsum_le : ∀ m : Fin 2, ∑ p : Fin 3, δT m p ≤ dT m := fun m ↦ by
    fin_cases m <;> norm_num [Fin.sum_univ_three, dT, δT]
  have hR : ∀ m : Fin 2, 0 ≤ gpiRatio 2 (dT m) (δT m) := fun m ↦
    div_nonneg (sub_nonneg.mpr (hsum_le m)) (hδT m (Fin.last 2)).le
  have hR_ne : ∀ m : Fin 2, gpiRatio 2 (dT m) (δT m) ≠ -1 := fun m hm ↦ by linarith [hR m]
  have htab : ∀ m : Fin 2,
      (gpiButcherTableau (dT m) (δT m)).IsExplicit ∧
      (gpiButcherTableau (dT m) (δT m)).IsNodeConsistent ∧
      (gpiButcherTableau (dT m) (δT m)).IsOrderOne ∧
      (∀ i : Fin 3, 0 ≤ (gpiButcherTableau (dT m) (δT m)).weights i) := fun m ↦
    ⟨gpiButcherTableau_isExplicit _ _, gpiButcherTableau_isNodeConsistent _ _,
      gpiButcherTableau_isOrderOne _ _,
      gpiButcherTableau_weights_nonneg (hdT m) (fun p ↦ (hδT m p).le) (hsum_le m)⟩
  exact ⟨dT, δT, F, hdT, hsumdT, hδT, hR, htab,
    gpiMesoStep_euler_eq_nonAutExplicitStep F 2 0 (dT 0) (δT 0) (1, 1) (hdT 0).ne'
      (hδT 0 (Fin.last 2)).ne',
    isBounded_gpiStabilityRegion_of_nonneg 2 (fun _ ↦ 2)
      (fun m ↦ gpiRatio 2 (dT m) (δT m)) (by decide) hR,
    isBounded_gpiThetaStabilityRegion_euler 2 (fun _ ↦ 2)
      (fun m ↦ gpiRatio 2 (dT m) (δT m)) (by decide) hR_ne,
    not_isBounded_gpiThetaStabilityRegion_exp 2 (fun _ ↦ 2)
      (fun m ↦ gpiRatio 2 (dT m) (δT m))⟩

end NonVacuity

end Papers.arxiv_2608_02419
