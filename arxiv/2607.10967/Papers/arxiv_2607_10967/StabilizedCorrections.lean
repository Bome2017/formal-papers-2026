module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Herrera, John Driscoll, Sigal Gottlieb,
   Zachary J. Grant, Tej Sai Kakumanu, and Andrew Christlieb, "Performance Evaluation of Stabilized
   Corrections for Mixed Precision Runge--Kutta Methods", arXiv:2607.10967,
   https://arxiv.org/abs/2607.10967. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   models, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10967.CorrectionMethods

/-!
# Linearly Implicit Stabilized Corrections and Static $\Phi_J$ / $\Phi_{\mathrm{EIN}}$ Analysis

Formalization of Section 2.3 of Herrera,
Driscoll, Gottlieb, Grant, Kakumanu, and Christlieb (`arXiv:2607.10967`):

1. **Residual preconditioning equivalence & explicit recovery**: `isStabCorrStep_iff_of_equiv`,
   `stabCorrUpdate_eq_self_iff_of_equiv`, and `stabCorrUpdate_explicit_recovery`.
2. **Static Jacobian preconditioning $\Phi_J$**: Neumann-series and dissipative Lax–Milgram
   resolvents (`neumannResolventEquiv`, `staticJacobianPrecondNeumann`,
   `staticJacobianPrecondDissipative`), 1-step affine exactness
   (`staticJacobian_affine_one_step`, `sdirk_staticJacobian_affine_exact`), and SDIRK4 nonlinear
   `O(ε * dt ^ (k + 1))` error mitigation (`sdirk4Tableau_staticJacobian_neumann_global_error_le`,
   `sdirk4Tableau_staticJacobian_dissipative_global_error_le`).
3. **Static differential-operator preconditioning $\Phi_{\mathrm{EIN}}$**: Lax–Milgram resolvent
   `staticEINPrecond` (`‖Φ_EIN‖ ≤ 1`), `‖L₀‖`-independent single-stage convergence
   (`tendsto_stabCorrIter_staticEIN`), nonstiff multi-stage error bound
   (`sdirkTableau_ein_global_error_le`), stiff multi-stage construction (`stiffExactStages`,
   `stiffRKStep`, `stiffMPDirkStabCorrStages`, `stiffMPDirkStabCorrStep`) with SDIRK2/3/4
   mitigation independent of `‖L₀‖`, `PrecisionPairing` specializations
   (`sdirk4Tableau_stiffEIN_error_of_pairing_le`, `sdirk4Tableau_stiffEIN_pairQuadHalf_error_lt`),
   and the separation witness `exists_stiff_sdirk_explicit_diverges_and_ein_mitigates`.

## Main declarations

- `Papers.arxiv_2607_10967.isStabCorrStep_iff_of_equiv`,
  `Papers.arxiv_2607_10967.stabCorrUpdate_eq_self_iff_of_equiv`,
  `Papers.arxiv_2607_10967.stabCorrUpdate_explicit_recovery`.
- `Papers.arxiv_2607_10967.neumannResolventEquiv`,
  `Papers.arxiv_2607_10967.staticJacobianPrecondNeumann`,
  `Papers.arxiv_2607_10967.staticJacobianPrecondDissipative`,
  `Papers.arxiv_2607_10967.staticJacobian_affine_one_step`,
  `Papers.arxiv_2607_10967.sdirk_staticJacobian_affine_exact`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_staticJacobian_neumann_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_staticJacobian_dissipative_global_error_le`.
- `Papers.arxiv_2607_10967.staticEINPrecond`,
  `Papers.arxiv_2607_10967.norm_staticEINPrecond_le_one`,
  `Papers.arxiv_2607_10967.norm_stabCorrIter_staticEIN_sub_le`,
  `Papers.arxiv_2607_10967.tendsto_stabCorrIter_staticEIN`,
  `Papers.arxiv_2607_10967.sdirkTableau_ein_global_error_le`,
  `Papers.arxiv_2607_10967.einStageMap`,
  `Papers.arxiv_2607_10967.stiffExactStages`, `Papers.arxiv_2607_10967.stiffRKStep`,
  `Papers.arxiv_2607_10967.stiffMPDirkStabCorrStages`,
  `Papers.arxiv_2607_10967.stiffMPDirkStabCorrStep`,
  `Papers.arxiv_2607_10967.norm_stiffMPDirkStabCorrStep_iterate_sub_stiffRKStep_iterate_le`,
  `Papers.arxiv_2607_10967.sdirk2Tableau_stiffEIN_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk3Tableau_stiffEIN_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_stiffEIN_global_error_le`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_stiffEIN_error_of_pairing_le`,
  `Papers.arxiv_2607_10967.sdirk4Tableau_stiffEIN_pairQuadHalf_error_lt`,
  `Papers.arxiv_2607_10967.exists_stiff_sdirk_explicit_diverges_and_ein_mitigates`.

## Source correspondence

- `conference_101719.tex`, Section 2.3 (`\label{eq:stab-corr}`, lines 174–211).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10967

open scoped NNReal Topology

private lemma fin_fun_ext_lt_helper {s : ℕ} {α : Type*} {Y Z : Fin s → α}
    (h : ∀ i : Fin s, (∀ j : Fin s, j.1 < i.1 → Y j = Z j) → Y i = Z i) : Y = Z := by
  ext i; suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k → Y m = Z m from hrec i.1 i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih => intro m hm; exact h m fun j hj ↦ ih j.1 (hm ▸ hj) j rfl

private lemma sum_diag_split {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (f₀ f₁ : Fin s → E) (i : Fin s) :
    (∑ j : Fin s, if j.1 < i.1 then T.matrix i j • f₀ j else
        if j = i then T.matrix i i • f₁ i else 0) =
      (∑ j : Fin s, if j.1 < i.1 then T.matrix i j • f₀ j else 0) + T.matrix i i • f₁ i := by
  rw [show T.matrix i i • f₁ i = ∑ j : Fin s, if j = i then T.matrix i i • f₁ i else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < i.1
  · simp [hj, show j ≠ i from fun heq ↦ (lt_irrefl i.1) (heq ▸ hj)]
  · by_cases hji : j = i <;> simp [hj, hji]

/-! ### Section 2.3 (`eq:stab-corr`, `eq:stab-update`): Equivalence & Explicit Recovery -/

section StabilizedCorrectionsEquivalence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivalence `eq:stab-corr` ↔ `eq:stab-update` for `M : E ≃L[ℝ] E` representing
`I - (α * dt) • J`. -/
theorem isStabCorrStep_iff_of_equiv {f : E → E} {dt α : ℝ} {yExp : E} {J : E →L[ℝ] E}
    (M : E ≃L[ℝ] E) (hM : (M : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - (α * dt) • J)
    (yPrev yNext : E) :
    ButcherTableau.IsStabCorrStep f dt α yExp J yPrev yNext ↔
      yNext = ButcherTableau.stabCorrUpdate f dt α yExp M.symm.toContinuousLinearMap yPrev := by
  have hR : (ContinuousLinearMap.id ℝ E - (α * dt) • J) * M.symm.toContinuousLinearMap = 1 := by
    rw [← hM]; ext w; exact M.apply_symm_apply w
  have hL : M.symm.toContinuousLinearMap * (ContinuousLinearMap.id ℝ E - (α * dt) • J) = 1 := by
    rw [← hM]; ext w; exact M.symm_apply_apply w
  exact ButcherTableau.isStabCorrStep_iff_eq_stabCorrUpdate f dt α yExp J
    M.symm.toContinuousLinearMap hR hL yPrev yNext

/-- Fixed-point consistency of `stabCorrUpdate` under an invertible stabilization map `M`. -/
theorem stabCorrUpdate_eq_self_iff_of_equiv {f : E → E} {dt α : ℝ} {yExp : E}
    (M : E ≃L[ℝ] E) (yStar : E) :
    ButcherTableau.stabCorrUpdate f dt α yExp M.symm.toContinuousLinearMap yStar = yStar ↔
      yStar = yExp + (α * dt) • f yStar :=
  ButcherTableau.stabCorrUpdate_eq_self_iff M.symm.injective yStar

/-- Setting `Φ = I` (`J = 0`) recovers the explicit correction update `explicitCorrStep`. -/
theorem stabCorrUpdate_explicit_recovery (f : E → E) (dt α : ℝ) (yExp yPrev yNext : E) :
    ButcherTableau.stabCorrUpdate f dt α yExp 1 yPrev =
        ButcherTableau.explicitCorrStep f dt α yExp yPrev ∧
      (ButcherTableau.IsStabCorrStep f dt α yExp 0 yPrev yNext ↔
        yNext = ButcherTableau.explicitCorrStep f dt α yExp yPrev) :=
  ⟨ButcherTableau.stabCorrUpdate_one f dt α yExp yPrev,
    ButcherTableau.isStabCorrStep_zero_iff f dt α yExp yPrev yNext⟩

end StabilizedCorrectionsEquivalence

/-! ### Static Jacobian Preconditioner $\Phi_J = (I - \alpha \Delta t J_0)^{-1}$ -/

section StaticJacobianPreconditioner

section NeumannResolvent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Neumann-series resolvent equivalence `(I - c • J) : E ≃L[ℝ] E` when `‖c • J‖ < 1`. -/
noncomputable def neumannResolventEquiv (J : E →L[ℝ] E) {c : ℝ} (hc : ‖c • J‖ < 1) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (c • J) hc)

lemma neumannResolventEquiv_def (J : E →L[ℝ] E) {c : ℝ} (hc : ‖c • J‖ < 1) :
    neumannResolventEquiv J hc = ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (c • J) hc) :=
  rfl

@[simp, grind =] lemma neumannResolventEquiv_apply (J : E →L[ℝ] E) {c : ℝ} (hc : ‖c • J‖ < 1)
    (u : E) : neumannResolventEquiv J hc u = u - c • J u := by
  rw [neumannResolventEquiv_def, ContinuousLinearEquiv.unitsEquiv_apply, Units.val_oneSub]; simp

/-- Right-inverse identity `(I - c • J) * (neumannResolventEquiv J hc)⁻¹ = 1`. -/
theorem neumannResolventEquiv_mul_symm (J : E →L[ℝ] E) {c : ℝ} (hc : ‖c • J‖ < 1) :
    (ContinuousLinearMap.id ℝ E - c • J) *
      (neumannResolventEquiv J hc).symm.toContinuousLinearMap = 1 := by
  have hM : (neumannResolventEquiv J hc : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - c • J := by
    ext u; simp
  rw [← hM]; ext u; exact (neumannResolventEquiv J hc).apply_symm_apply u

/-- Left-inverse identity `(neumannResolventEquiv J hc)⁻¹ * (I - c • J) = 1`. -/
theorem neumannResolventEquiv_symm_mul (J : E →L[ℝ] E) {c : ℝ} (hc : ‖c • J‖ < 1) :
    (neumannResolventEquiv J hc).symm.toContinuousLinearMap *
      (ContinuousLinearMap.id ℝ E - c • J) = 1 := by
  have hM : (neumannResolventEquiv J hc : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - c • J := by
    ext u; simp
  rw [← hM]; ext u; exact (neumannResolventEquiv J hc).symm_apply_apply u

/-- Invertibility `IsUnit (I - c • J)` in `E →L[ℝ] E` when `‖c • J‖ < 1`. -/
theorem isUnit_id_sub_smul_of_norm_lt_one (J : E →L[ℝ] E) {c : ℝ} (hc : ‖c • J‖ < 1) :
    IsUnit (ContinuousLinearMap.id ℝ E - c • J) :=
  ⟨⟨ContinuousLinearMap.id ℝ E - c • J,
      (neumannResolventEquiv J hc).symm.toContinuousLinearMap,
      neumannResolventEquiv_mul_symm J hc,
      neumannResolventEquiv_symm_mul J hc⟩,
    rfl⟩

/-- Neumann operator-norm bound `‖(I - c • J)⁻¹‖ ≤ (1 - ‖c • J‖)⁻¹`. -/
theorem norm_neumannResolventEquiv_symm_le (J : E →L[ℝ] E) {c : ℝ} (hc : ‖c • J‖ < 1) :
    ‖(neumannResolventEquiv J hc).symm.toContinuousLinearMap‖ ≤ (1 - ‖c • J‖)⁻¹ := by
  have hts : (neumannResolventEquiv J hc).symm.toContinuousLinearMap = ∑' n : ℕ, (c • J) ^ n := by
    ext u; rfl
  rw [hts]; have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith [tsum_geometric_le_of_norm_lt_one (c • J) hc]

/-- Static Jacobian preconditioner `Φ_J = (I - (α * dt) • f' y_init)⁻¹` via Neumann series. -/
noncomputable def staticJacobianPrecondNeumann (f' : E → E →L[ℝ] E) (y_init : E) {L α dt : ℝ}
    (hbound : ‖f' y_init‖ ≤ L) (hlt : |α * dt| * L < 1) : E →L[ℝ] E :=
  (neumannResolventEquiv (f' y_init) (c := α * dt) (by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hbound
      (abs_nonneg _)).trans_lt hlt)).symm.toContinuousLinearMap

lemma staticJacobianPrecondNeumann_def (f' : E → E →L[ℝ] E) (y_init : E) {L α dt : ℝ}
    (hbound : ‖f' y_init‖ ≤ L) (hlt : |α * dt| * L < 1) :
    staticJacobianPrecondNeumann f' y_init hbound hlt =
      (neumannResolventEquiv (f' y_init) (c := α * dt) (by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hbound
          (abs_nonneg _)).trans_lt hlt)).symm.toContinuousLinearMap := rfl

/-- Left-inverse identity for `staticJacobianPrecondNeumann`. -/
theorem staticJacobianPrecondNeumann_symm_mul (f' : E → E →L[ℝ] E) (y_init : E) {L α dt : ℝ}
    (hbound : ‖f' y_init‖ ≤ L) (hlt : |α * dt| * L < 1) :
    staticJacobianPrecondNeumann f' y_init hbound hlt *
      (ContinuousLinearMap.id ℝ E - (α * dt) • f' y_init) = 1 :=
  neumannResolventEquiv_symm_mul _ _

/-- Operator-norm bound `‖Φ_J‖ ≤ (1 - |α * dt| * L)⁻¹` for `staticJacobianPrecondNeumann`. -/
theorem norm_staticJacobianPrecondNeumann_le (f' : E → E →L[ℝ] E) (y_init : E) {L α dt : ℝ}
    (hbound : ‖f' y_init‖ ≤ L) (hlt : |α * dt| * L < 1) :
    ‖staticJacobianPrecondNeumann f' y_init hbound hlt‖ ≤ (1 - |α * dt| * L)⁻¹ := by
  rw [staticJacobianPrecondNeumann_def]
  have hnorm : ‖(α * dt) • f' y_init‖ ≤ |α * dt| * L := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
  exact (norm_neumannResolventEquiv_symm_le _ _).trans (inv_anti₀ (sub_pos.mpr hlt) (by linarith))

end NeumannResolvent

section DissipativeStaticJac
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → H} {f' : H → H →L[ℝ] H} {L α dt : ℝ}

/-- Unconditional static Jacobian preconditioner `Φ_J = (I - (α * dt) • f' y_init)⁻¹` on `H`. -/
noncomputable def staticJacobianPrecondDissipative (h : IsContractiveBoundedDeriv f f' L)
    (y_init : H) (hαdt : 0 ≤ α * dt) : H →L[ℝ] H :=
  (ButcherTableau.dissipativeResolventEquiv (f' y_init) (h.fderiv_dissipative y_init)
    hαdt).symm.toContinuousLinearMap

lemma staticJacobianPrecondDissipative_def (h : IsContractiveBoundedDeriv f f' L)
    (y_init : H) (hαdt : 0 ≤ α * dt) :
    staticJacobianPrecondDissipative h y_init hαdt =
      (ButcherTableau.dissipativeResolventEquiv (f' y_init) (h.fderiv_dissipative y_init)
        hαdt).symm.toContinuousLinearMap := rfl

/-- Left-inverse identity for `staticJacobianPrecondDissipative`. -/
theorem staticJacobianPrecondDissipative_symm_mul (h : IsContractiveBoundedDeriv f f' L)
    (y_init : H) (hαdt : 0 ≤ α * dt) :
    staticJacobianPrecondDissipative h y_init hαdt *
      (ContinuousLinearMap.id ℝ H - (α * dt) • f' y_init) = 1 :=
  ButcherTableau.dissipativeResolventEquiv_symm_mul (f' y_init) (h.fderiv_dissipative y_init) hαdt

/-- Unconditional contraction bound `‖staticJacobianPrecondDissipative‖ ≤ 1`. -/
theorem norm_staticJacobianPrecondDissipative_le (h : IsContractiveBoundedDeriv f f' L)
    (y_init : H) (hαdt : 0 ≤ α * dt) : ‖staticJacobianPrecondDissipative h y_init hαdt‖ ≤ 1 :=
  ButcherTableau.norm_dissipativeResolventEquiv_le_one (f' y_init)
    (h.fderiv_dissipative y_init) hαdt

end DissipativeStaticJac

/-- Exact 1-step linear convergence for static Jacobian preconditioning on `f(y) = J₀ y + c`. -/
theorem staticJacobian_affine_one_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J₀ : E →L[ℝ] E) (c : E) {dt α : ℝ} {yExp y₀ yStar : E} {Φ_J : E →L[ℝ] E}
    (hinv : Φ_J * (ContinuousLinearMap.id ℝ E - (α * dt) • J₀) = 1)
    (hyStar : yStar = yExp + (α * dt) • (J₀ yStar + c)) (k : ℕ) :
    ButcherTableau.stabCorrIter (fun y ↦ J₀ y + c) dt α yExp Φ_J y₀ (k + 1) = yStar :=
  ButcherTableau.stabCorrIter_affine_eq hinv hyStar y₀ k

/-- Multi-stage affine exactness: on `f(y) = J₀ y + c`, for every `k ≥ 1`, `mpDirkStabCorrStep`
recovers the exact `rkStep` in a single stabilized sweep. -/
theorem sdirk_staticJacobian_affine_exact {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ButcherTableau s} (hT : T.IsSDIRK)
    (J₀ : E →L[ℝ] E) (c : E) {fPert : E → E} {L Lp θ θp dt α : ℝ}
    (hdiag : ∀ i : Fin s, T.matrix i i = α)
    (hf : ∀ u v : E, ‖(J₀ u + c) - (J₀ v + c)‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * T.rowSumNorm * L ≤ θ)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hdtp : ∀ i : Fin s, |dt * T.matrix i i| * Lp ≤ θp)
    {Φ_J : E →L[ℝ] E} (hinv : Φ_J * (ContinuousLinearMap.id ℝ E - (α * dt) • J₀) = 1)
    (k : ℕ) (y₀ : E) :
    T.mpDirkStabCorrStep (fun y ↦ J₀ y + c) hfPert hLp hθp hdtp (fun _ ↦ Φ_J) (k + 1) y₀ =
      T.rkStep hf hL hθ hdt y₀ := by
  have hstages :
      T.mpDirkStabCorrStages (fun y ↦ J₀ y + c) hfPert hLp hθp hdtp (fun _ ↦ Φ_J) (k + 1) y₀ =
        T.stages hf hL hθ hdt y₀ := by
    refine fin_fun_ext_lt_helper fun m hm ↦ ?_; rw [T.mpDirkStabCorrStages_apply]
    have hsum : (∑ j : Fin s, if j.1 < m.1 then
          T.matrix m j • (J₀ (T.mpDirkStabCorrStages (fun y ↦ J₀ y + c) hfPert hLp hθp hdtp
            (fun _ ↦ Φ_J) (k + 1) y₀ j) + c) else 0) =
        ∑ j : Fin s, if j.1 < m.1 then T.matrix m j • (J₀ (T.stages hf hL hθ hdt y₀ j) + c)
          else 0 := Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j.1 < m.1 <;> [simp [hj, hm j hj]; simp [hj]]
    have hZ_eq : T.stages hf hL hθ hdt y₀ m = (y₀ + dt • ∑ j : Fin s,
        if j.1 < m.1 then T.matrix m j • (J₀ (T.stages hf hL hθ hdt y₀ j) + c) else 0) +
        (T.matrix m m * dt) • (J₀ (T.stages hf hL hθ hdt y₀ m) + c) := by
      have hZm := (T.isMPDIRKStageSolution_self_iff hT.isDiagonallyImplicit).mpr
        (T.isStageSolution_stages hf hL hθ hdt y₀) m
      nth_rw 1 [hZm]
      rw [sum_diag_split T (fun j ↦ J₀ (T.stages hf hL hθ hdt y₀ j) + c)
        (fun j ↦ J₀ (T.stages hf hL hθ hdt y₀ j) + c) m, smul_add, ← add_assoc, smul_smul,
        mul_comm dt (T.matrix m m)]
    have hinvm : Φ_J * (ContinuousLinearMap.id ℝ E - (T.matrix m m * dt) • J₀) = 1 := by
      rw [hdiag m]; exact hinv
    rw [hsum]; exact staticJacobian_affine_one_step J₀ c hinvm hZ_eq k
  rw [T.mpDirkStabCorrStep_apply, T.rkStep_apply, hstages]

/-- SDIRK4 nonlinear stabilized error bound with Neumann-series static Jacobian `Φ_J`
(`O(ε * dt ^ (k + 1))` for every `k : ℕ`, including `k ∈ sdirk4SweepCounts`). -/
theorem sdirk4Tableau_staticJacobian_neumann_global_error_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f fPert : E → E} {f' : E → E →L[ℝ] E}
    {L L_rem Lp θ θp θs ε dt T_end : ℝ} {n : ℕ} (y_init : E)
    (hL : 0 ≤ L) (hf_deriv : ∀ y : E, HasFDerivAt f (f' y) y) (hf_bound : ∀ y : E, ‖f' y‖ ≤ L)
    (hLrem : 0 ≤ L_rem) (hf_rem : ∀ y : E, ‖f' y - f' y_init‖ ≤ L_rem)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * ((5 + 7 * sdirk4Alpha) / 2) * L ≤ θ)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hdtp : |dt * sdirk4Diag| * Lp ≤ θp)
    (hltJ : |sdirk4Diag * dt| * L < 1) (hθs : θs ∈ Set.Ico (0 : ℝ) 1)
    (hhs : (1 - |sdirk4Diag * dt| * L)⁻¹ * |sdirk4Diag * dt| * L_rem ≤ θs)
    (hdt_pos : 0 < dt) (hnT : (n : ℝ) * dt ≤ T_end) (k : ℕ) (y₀ : E) :
    let Φ_J := staticJacobianPrecondNeumann f' y_init (hf_bound y_init) hltJ
    let MΦ := (1 - |sdirk4Diag * dt| * L)⁻¹
    ‖(sdirk4Tableau.mpDirkStabCorrStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp) (fun _ ↦ Φ_J) k)^[n] y₀ -
        (sdirk4Tableau.rkStep (h := dt) (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound) hL
          hθ (by simpa [sdirk4Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) * L *
        (MΦ * ((5 + 7 * sdirk4Alpha) / 2) * L_rem) ^ k *
        (1 + ((1 - θs)⁻¹ * MΦ + (1 - θ)⁻¹) * θ) ^ 2 *
        gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt ^ (k + 1) := by
  intro Φ_J MΦ
  have hΦ_norm : ∀ _ : Fin 3, ‖Φ_J‖ ≤ MΦ := fun _ ↦
    norm_staticJacobianPrecondNeumann_le f' y_init (hf_bound y_init) hltJ
  have hinv : ∀ i : Fin 3,
      Φ_J * (ContinuousLinearMap.id ℝ E - (sdirk4Tableau.matrix i i * dt) • f' y_init) = 1 :=
    fun i ↦ by rw [sdirk4Tableau_diag]; exact staticJacobianPrecondNeumann_symm_mul ..
  have hdts : ∀ i : Fin 3, ‖Φ_J‖ * |sdirk4Tableau.matrix i i * dt| * L_rem ≤ θs := fun i ↦ by
    rw [sdirk4Tableau_diag]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hΦ_norm i) (abs_nonneg _)) hLrem).trans hhs
  have hbd := sdirk4Tableau.norm_mpDirkStabCorrStep_iterate_sub_rkStep_iterate_le (k := k)
    sdirk4Tableau_isDiagonallyImplicit (lipschitz_of_hasFDerivAt_norm_le hL hf_deriv hf_bound)
    hL hfPert hLp hpert hε hθ (by simpa [sdirk4Tableau_rowSumNorm] using hdt) hθp
    (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp) hinv hLrem
    (fun _ u v ↦ norm_sub_fderiv_apply_le hf_deriv hf_rem u v)
    (inv_nonneg.mpr (sub_pos.mpr hltJ).le) hΦ_norm hθs hdts hdt_pos hnT y₀
  refine hbd.trans_eq ?_; rw [sdirk4Tableau_weightNorm, sdirk4Tableau_rowSumNorm]
  dsimp only [MΦ]; simp only [Nat.reduceSub, one_mul, mul_one]

/-- SDIRK4 nonlinear stabilized error bound with dissipative static Jacobian `Φ_J` (`‖Φ_J‖ ≤ 1`)
for every sweep count `k : ℕ` (including `k ∈ sdirk4SweepCounts = {1, 2, 3, 4}`). -/
theorem sdirk4Tableau_staticJacobian_dissipative_global_error_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f fPert : H → H}
    {f' : H → H →L[ℝ] H} {L L_rem Lp θ θp θs ε dt T_end : ℝ} {n : ℕ} (y_init : H)
    (h : IsContractiveBoundedDeriv f f' L) (hLrem : 0 ≤ L_rem)
    (hf_rem : ∀ y : H, ‖f' y - f' y_init‖ ≤ L_rem)
    (hfPert : ∀ u v : H, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hpert : ∀ y : H, ‖fPert y - f y‖ ≤ ε) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * ((5 + 7 * sdirk4Alpha) / 2) * L ≤ θ)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hdtp : |dt * sdirk4Diag| * Lp ≤ θp)
    (hθs : θs ∈ Set.Ico (0 : ℝ) 1) (hhs : |sdirk4Diag * dt| * L_rem ≤ θs)
    (hdt_pos : 0 < dt) (hnT : (n : ℝ) * dt ≤ T_end) (k : ℕ) (y₀ : H) :
    let hαdt : 0 ≤ sdirk4Diag * dt := mul_nonneg sdirk4Diag_pos.le hdt_pos.le
    let Φ_J := staticJacobianPrecondDissipative h y_init hαdt
    ‖(sdirk4Tableau.mpDirkStabCorrStep (h := dt) f hfPert hLp hθp
          (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp) (fun _ ↦ Φ_J) k)^[n] y₀ -
        (sdirk4Tableau.rkStep (h := dt) h.lipschitz h.2.1.le hθ
          (by simpa [sdirk4Tableau_rowSumNorm] using hdt))^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) * L *
        (((5 + 7 * sdirk4Alpha) / 2) * L_rem) ^ k *
        (1 + ((1 - θs)⁻¹ + (1 - θ)⁻¹) * θ) ^ 2 *
        gronwallEnvelope (L / (1 - θ)) T_end) * ε * dt ^ (k + 1) := by
  intro hαdt Φ_J
  have hΦ_norm : ∀ _ : Fin 3, ‖Φ_J‖ ≤ 1 := fun _ ↦
    norm_staticJacobianPrecondDissipative_le h y_init hαdt
  have hinv : ∀ i : Fin 3,
      Φ_J * (ContinuousLinearMap.id ℝ H - (sdirk4Tableau.matrix i i * dt) • f' y_init) = 1 :=
    fun i ↦ by rw [sdirk4Tableau_diag]; exact staticJacobianPrecondDissipative_symm_mul ..
  have hdts : ∀ i : Fin 3, ‖Φ_J‖ * |sdirk4Tableau.matrix i i * dt| * L_rem ≤ θs := fun i ↦ by
    rw [sdirk4Tableau_diag]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hΦ_norm i) (abs_nonneg _)).trans_eq (one_mul _)) hLrem).trans
      hhs
  have hbd := sdirk4Tableau.norm_mpDirkStabCorrStep_iterate_sub_rkStep_iterate_le (k := k)
    sdirk4Tableau_isDiagonallyImplicit h.lipschitz h.2.1.le hfPert hLp hpert hε hθ
    (by simpa [sdirk4Tableau_rowSumNorm] using hdt) hθp
    (fun i ↦ by simpa [sdirk4Tableau_diag] using hdtp) hinv hLrem
    (fun _ u v ↦ norm_sub_fderiv_apply_le h.2.2.1 hf_rem u v) zero_le_one hΦ_norm
    hθs hdts hdt_pos hnT y₀
  refine hbd.trans_eq ?_; rw [sdirk4Tableau_weightNorm, sdirk4Tableau_rowSumNorm]
  simp only [Nat.reduceSub, one_mul, mul_one]

end StaticJacobianPreconditioner

/-! ### Static EIN Preconditioner $\Phi_{\mathrm{EIN}} = (I - \alpha \Delta t \mathcal{L})^{-1}$ -/

section StaticEINPreconditioner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Static EIN preconditioner `Φ_EIN = (I - (α * dt) • L₀)⁻¹` via Lax–Milgram. -/
noncomputable def staticEINPrecond (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {α dt : ℝ} (hαdt : 0 ≤ α * dt) : H →L[ℝ] H :=
  (ButcherTableau.dissipativeResolventEquiv L₀ hL₀ hαdt).symm.toContinuousLinearMap

lemma staticEINPrecond_def (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {α dt : ℝ} (hαdt : 0 ≤ α * dt) :
    staticEINPrecond L₀ hL₀ hαdt =
      (ButcherTableau.dissipativeResolventEquiv L₀ hL₀ hαdt).symm.toContinuousLinearMap := rfl

/-- Left-inverse identity for `staticEINPrecond`. -/
theorem staticEINPrecond_mul_left (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {α dt : ℝ} (hαdt : 0 ≤ α * dt) :
    staticEINPrecond L₀ hL₀ hαdt * (ContinuousLinearMap.id ℝ H - (α * dt) • L₀) = 1 :=
  ButcherTableau.dissipativeResolventEquiv_symm_mul L₀ hL₀ hαdt

/-- Right-inverse identity for `staticEINPrecond`. -/
theorem staticEINPrecond_mul_right (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {α dt : ℝ} (hαdt : 0 ≤ α * dt) :
    (ContinuousLinearMap.id ℝ H - (α * dt) • L₀) * staticEINPrecond L₀ hL₀ hαdt = 1 :=
  ButcherTableau.dissipativeResolventEquiv_mul_symm L₀ hL₀ hαdt

/-- Unconditional resolvent contraction `‖staticEINPrecond‖ ≤ 1`. -/
theorem norm_staticEINPrecond_le_one (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {α dt : ℝ} (hαdt : 0 ≤ α * dt) : ‖staticEINPrecond L₀ hL₀ hαdt‖ ≤ 1 :=
  ButcherTableau.norm_dissipativeResolventEquiv_le_one L₀ hL₀ hαdt

/-- Stiff single-stage EIN contraction rate `(α * dt * Lg) ^ k` independent of `‖L₀‖`. -/
theorem norm_stabCorrIter_staticEIN_sub_le (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {g : H → H} {Lg dt α : ℝ} (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hαdt : 0 ≤ α * dt) {yExp y₀ yStar : H}
    (hyStar : yStar = yExp + (α * dt) • (L₀ yStar + g yStar)) (k : ℕ) :
    ‖ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt α yExp
        (staticEINPrecond L₀ hL₀ hαdt) y₀ k - yStar‖ ≤ (α * dt * Lg) ^ k * ‖y₀ - yStar‖ :=
  ButcherTableau.norm_stabCorrIter_ein_sub_le L₀ hL₀ hg hLg hαdt hyStar k

/-- Stiff single-stage EIN convergence independent of `‖L₀‖` when `α * dt * Lg < 1`. -/
theorem tendsto_stabCorrIter_staticEIN (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {g : H → H} {Lg dt α : ℝ} (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hαdt : 0 ≤ α * dt) (hlt : α * dt * Lg < 1) {yExp y₀ yStar : H}
    (hyStar : yStar = yExp + (α * dt) • (L₀ yStar + g yStar)) :
    Filter.Tendsto (fun k ↦ ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt α yExp
        (staticEINPrecond L₀ hL₀ hαdt) y₀ k) Filter.atTop (nhds yStar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hαdt hLg) hlt).mul_const
    ‖y₀ - yStar‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_stabCorrIter_staticEIN_sub_le L₀ hL₀ hg hLg hαdt hyStar) (by simpa using htend)

/-- Nonstiff-regime SDIRK static EIN global `O(ε * dt ^ (k + 1))` error mitigation. -/
theorem sdirkTableau_ein_global_error_le {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsDiagonallyImplicit) {α : ℝ} (hdiag : ∀ i : Fin s, T.matrix i i = α)
    (hα : 0 ≤ α) (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {g fPert : H → H} {L Lg Lp θ θp θg ε dt T_end : ℝ} {n : ℕ}
    (hf : ∀ u v : H, ‖(L₀ u + g u) - (L₀ v + g v)‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hfPert : ∀ u v : H, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hLp : 0 ≤ Lp)
    (hpert : ∀ y : H, ‖fPert y - (L₀ y + g y)‖ ≤ ε) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hdt : |dt| * T.rowSumNorm * L ≤ θ)
    (hθp : θp ∈ Set.Ico (0 : ℝ) 1) (hdtp : |dt * α| * Lp ≤ θp)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hdtg : |α * dt| * Lg ≤ θg)
    (hdt_pos : 0 < dt) (hnT : (n : ℝ) * dt ≤ T_end) (k : ℕ) (y₀ : H) :
    let hαdt : 0 ≤ α * dt := mul_nonneg hα hdt_pos.le
    let Φ_ein := staticEINPrecond L₀ hL₀ hαdt
    ‖(T.mpDirkStabCorrStep (h := dt) (fun y ↦ L₀ y + g y) hfPert hLp hθp
          (fun i ↦ by simpa [hdiag i] using hdtp) (fun _ ↦ Φ_ein) k)^[n] y₀ -
        (T.rkStep (h := dt) hf hL hθ hdt)^[n] y₀‖ ≤
      ((1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * (T.rowSumNorm * Lg) ^ k *
        (1 + ((1 - θg)⁻¹ + (1 - θ)⁻¹) * θ) ^ (s - 1) *
        gronwallEnvelope (T.weightNorm * L / (1 - θ)) T_end) * ε * dt ^ (k + 1) := by
  intro hαdt Φ_ein
  have hΦ_norm : ∀ _ : Fin s, ‖Φ_ein‖ ≤ 1 := fun _ ↦ norm_staticEINPrecond_le_one L₀ hL₀ hαdt
  have hinv : ∀ i : Fin s,
      Φ_ein * (ContinuousLinearMap.id ℝ H - (T.matrix i i * dt) • L₀) = 1 := fun i ↦ by
    rw [hdiag i]; exact staticEINPrecond_mul_left L₀ hL₀ hαdt
  have hrem : ∀ _ : Fin s, ∀ u v : H,
      ‖((L₀ u + g u) - (L₀ v + g v)) - L₀ (u - v)‖ ≤ Lg * ‖u - v‖ := fun _ u v ↦ by
    rw [show (L₀ u + g u) - (L₀ v + g v) - L₀ (u - v) = g u - g v by rw [map_sub]; abel]
    exact hg u v
  have hdts : ∀ i : Fin s, ‖Φ_ein‖ * |T.matrix i i * dt| * Lg ≤ θg := fun i ↦ by
    rw [hdiag i]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hΦ_norm i) (abs_nonneg _)).trans_eq (one_mul _)) hLg).trans
      hdtg
  have hbd := T.norm_mpDirkStabCorrStep_iterate_sub_rkStep_iterate_le (k := k) hT hf hL hfPert
    hLp hpert hε hθ hdt hθp (fun i ↦ by simpa [hdiag i] using hdtp) hinv hLg hrem zero_le_one
    hΦ_norm hθg hdts hdt_pos hnT y₀
  simpa only [one_mul, mul_one] using hbd

end StaticEINPreconditioner

/-! ### Stiff-Regime Hilbert-Space Multi-Stage EIN Theory (`α * dt * ‖L₀‖ ≥ 1`) -/

section StiffMultiStageEIN
variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- EIN-preconditioned single-stage map `z ↦ (I - (α * dt) • L₀)⁻¹ (yExp + (α * dt) • g z)`. -/
noncomputable def einStageMap (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    (g : H → H) {α dt : ℝ} (hαdt : 0 ≤ α * dt) (yExp z : H) : H :=
  staticEINPrecond L₀ hL₀ hαdt (yExp + (α * dt) • g z)

lemma einStageMap_def (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    (g : H → H) {α dt : ℝ} (hαdt : 0 ≤ α * dt) (yExp : H) :
    einStageMap L₀ hL₀ g hαdt yExp =
      fun z ↦ staticEINPrecond L₀ hL₀ hαdt (yExp + (α * dt) • g z) := rfl

@[simp, grind =] lemma einStageMap_apply (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    (g : H → H) {α dt : ℝ} (hαdt : 0 ≤ α * dt) (yExp z : H) :
    einStageMap L₀ hL₀ g hαdt yExp z =
      staticEINPrecond L₀ hL₀ hαdt (yExp + (α * dt) • g z) := rfl

/-- Contraction of `einStageMap` under `α * dt * Lg ≤ θg < 1`, independent of `‖L₀‖`. -/
theorem contractingWith_einStageMap (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    {g : H → H} {Lg α dt θg : ℝ} (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖)
    (hαdt : 0 ≤ α * dt) (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hρ : α * dt * Lg ≤ θg) (yExp : H) :
    ContractingWith ⟨θg, hθg.1⟩ (einStageMap L₀ hL₀ g hαdt yExp) := by
  refine ⟨by exact_mod_cast hθg.2, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (einStageMap L₀ hL₀ g hαdt yExp u) (einStageMap L₀ hL₀ g hαdt yExp v) ≤ θg * dist u v
  rw [dist_eq_norm, dist_eq_norm, einStageMap_apply, einStageMap_apply, ← map_sub,
    add_sub_add_left_eq_sub, ← smul_sub]
  have hΦ := norm_staticEINPrecond_le_one L₀ hL₀ hαdt
  calc ‖staticEINPrecond L₀ hL₀ hαdt ((α * dt) • (g u - g v))‖
      ≤ 1 * ‖(α * dt) • (g u - g v)‖ := ((staticEINPrecond L₀ hL₀ hαdt).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hΦ (norm_nonneg _))
    _ = α * dt * ‖g u - g v‖ := by rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hαdt]
    _ ≤ α * dt * (Lg * ‖u - v‖) := mul_le_mul_of_nonneg_left (hg u v) hαdt
    _ ≤ θg * ‖u - v‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)

private lemma einStageMap_fixedPt_iff (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0)
    (g : H → H) {α dt : ℝ} (hαdt : 0 ≤ α * dt) (yExp z : H) :
    einStageMap L₀ hL₀ g hαdt yExp z = z ↔ z = yExp + (α * dt) • (L₀ z + g z) := by
  rw [einStageMap_apply]
  let Φ := staticEINPrecond L₀ hL₀ hαdt; let M := ContinuousLinearMap.id ℝ H - (α * dt) • L₀
  constructor
  · intro hz
    have hMz : M z = yExp + (α * dt) • g z := (congrArg M hz).symm.trans
      (DFunLike.congr_fun (staticEINPrecond_mul_right L₀ hL₀ hαdt) _)
    simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply] at hMz
    calc z = (z - (α * dt) • L₀ z) + (α * dt) • L₀ z := by abel
      _ = yExp + (α * dt) • (L₀ z + g z) := by rw [hMz, smul_add]; abel
  · intro hz
    have hMz : M z = yExp + (α * dt) • g z := by
      simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      nth_rw 1 [hz]; rw [smul_add]; abel
    exact (congrArg Φ hMz).symm.trans
      (DFunLike.congr_fun (staticEINPrecond_mul_left L₀ hL₀ hαdt) z)

/-- Unconditional stiff Hilbert-space DIRK exact stages `Z : Fin s → H` for `f = L₀ + g`,
requiring only `T.matrix i i * dt * Lg ≤ θg < 1` (independent of `‖L₀‖`). -/
noncomputable def stiffExactStages (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g : H → H) {Lg θg dt : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hdt_nn : 0 ≤ dt)
    (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i) (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg) (y₀ : H) : Fin s → H
  | i =>
    let yExp : H := y₀ + dt • ∑ j : Fin s, if _ : j.1 < i.1 then
      T.matrix i j • (L₀ (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀ j) +
        g (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀ j)) else 0
    (contractingWith_einStageMap L₀ hL₀ hg (mul_nonneg (hdiag i) hdt_nn) hθg (hhg i)
      yExp).fixedPoint (einStageMap L₀ hL₀ g (mul_nonneg (hdiag i) hdt_nn) yExp)
termination_by i => i.1

lemma stiffExactStages_apply (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g : H → H) {Lg θg dt : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hdt_nn : 0 ≤ dt)
    (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i) (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg) (y₀ : H) (i : Fin s) :
    stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀ i =
      let yExp : H := y₀ + dt • ∑ j : Fin s, if j.1 < i.1 then
        T.matrix i j • (L₀ (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀ j) +
          g (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀ j)) else 0
      (contractingWith_einStageMap L₀ hL₀ hg (mul_nonneg (hdiag i) hdt_nn) hθg (hhg i)
        yExp).fixedPoint (einStageMap L₀ hL₀ g (mul_nonneg (hdiag i) hdt_nn) yExp) := by
  conv_lhs => rw [stiffExactStages]
  rfl

/-- `stiffExactStages` solves `IsStageSolution` even when `α * dt * ‖L₀‖ ≥ 1`. -/
theorem isStageSolution_stiffExactStages (T : ButcherTableau s) (hT : T.IsDiagonallyImplicit)
    (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g : H → H) {Lg θg dt : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hdt_nn : 0 ≤ dt)
    (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i) (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg) (y₀ : H) :
    T.IsStageSolution (fun y ↦ L₀ y + g y) dt y₀
      (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀) := by
  rw [ButcherTableau.isStageSolution_iff_forall]; intro i
  let Z := stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀
  let yExp : H := y₀ + dt • ∑ j : Fin s,
    if j.1 < i.1 then T.matrix i j • (L₀ (Z j) + g (Z j)) else 0
  have hfp := (contractingWith_einStageMap L₀ hL₀ hg (mul_nonneg (hdiag i) hdt_nn) hθg
    (hhg i) yExp).fixedPoint_isFixedPt
  have hZ_eq : Z i = (contractingWith_einStageMap L₀ hL₀ hg (mul_nonneg (hdiag i) hdt_nn) hθg
      (hhg i) yExp).fixedPoint (einStageMap L₀ hL₀ g (mul_nonneg (hdiag i) hdt_nn) yExp) :=
    stiffExactStages_apply T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀ i
  rw [← hZ_eq] at hfp
  have heq := (einStageMap_fixedPt_iff L₀ hL₀ g (mul_nonneg (hdiag i) hdt_nn) yExp (Z i)).mp hfp
  have hsum : (∑ j : Fin s, T.matrix i j • (L₀ (Z j) + g (Z j))) =
      (∑ j : Fin s, if j.1 < i.1 then T.matrix i j • (L₀ (Z j) + g (Z j)) else 0) +
        T.matrix i i • (L₀ (Z i) + g (Z i)) := by
    rw [← sum_diag_split T (fun j ↦ L₀ (Z j) + g (Z j)) (fun j ↦ L₀ (Z j) + g (Z j)) i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp
      · have hij : i < j := Fin.lt_def.mpr
          (lt_of_le_of_ne (Nat.le_of_not_lt hj) fun heq ↦ hji (Fin.ext heq.symm))
        simp [hj, hji, (ButcherTableau.isDiagonallyImplicit_iff.mp hT) i j hij]
  change y₀ + dt • ∑ j : Fin s, T.matrix i j • (L₀ (Z j) + g (Z j)) = Z i
  rw [hsum, smul_add, ← add_assoc, smul_smul, mul_comm dt (T.matrix i i)]; exact heq.symm

/-- Stiff exact Runge–Kutta one-step map `T.stageOut (L₀ + g) dt y₀ (stiffExactStages ...)`. -/
noncomputable def stiffRKStep (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g : H → H) {Lg θg dt : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hdt_nn : 0 ≤ dt)
    (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i) (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg) (y₀ : H) : H :=
  T.stageOut (fun y ↦ L₀ y + g y) dt y₀ (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀)

lemma stiffRKStep_def (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g : H → H) {Lg θg dt : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hdt_nn : 0 ≤ dt)
    (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i) (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg) :
    stiffRKStep T L₀ hL₀ g hg hdt_nn hdiag hθg hhg = fun y₀ ↦
      T.stageOut (fun y ↦ L₀ y + g y) dt y₀
        (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀) := rfl

@[simp, grind =] lemma stiffRKStep_apply (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g : H → H) {Lg θg dt : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hdt_nn : 0 ≤ dt)
    (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i) (hθg : θg ∈ Set.Ico (0 : ℝ) 1)
    (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg) (y₀ : H) :
    stiffRKStep T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀ =
      T.stageOut (fun y ↦ L₀ y + g y) dt y₀
        (stiffExactStages T L₀ hL₀ g hg hdt_nn hdiag hθg hhg y₀) := rfl

/-- Stiff Hilbert-space EIN-stabilized mixed-precision DIRK stages for `f = L₀ + g` and
`fPert = L₀ + gPert`. -/
noncomputable def stiffMPDirkStabCorrStages (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H) {LgPert θgp dt : ℝ}
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hdt_nn : 0 ≤ dt) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hhgp : ∀ i : Fin s, T.matrix i i * dt * LgPert ≤ θgp)
    (k : ℕ) (y₀ : H) : Fin s → H
  | i =>
    let yExp : H := y₀ + dt • ∑ j : Fin s, if _ : j.1 < i.1 then
      T.matrix i j • (L₀ (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag
          hθgp hhgp k y₀ j) +
        g (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k y₀ j))
      else 0
    let yInit : H := (contractingWith_einStageMap L₀ hL₀ hgPert
      (mul_nonneg (hdiag i) hdt_nn) hθgp (hhgp i) yExp).fixedPoint
      (einStageMap L₀ hL₀ gPert (mul_nonneg (hdiag i) hdt_nn) yExp)
    ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt (T.matrix i i) yExp
      (staticEINPrecond L₀ hL₀ (mul_nonneg (hdiag i) hdt_nn)) yInit k
termination_by i => i.1

lemma stiffMPDirkStabCorrStages_apply (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H) {LgPert θgp dt : ℝ}
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hdt_nn : 0 ≤ dt) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hhgp : ∀ i : Fin s, T.matrix i i * dt * LgPert ≤ θgp)
    (k : ℕ) (y₀ : H) (i : Fin s) :
    stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k y₀ i =
      let yExp : H := y₀ + dt • ∑ j : Fin s, if j.1 < i.1 then
        T.matrix i j • (L₀ (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag
            hθgp hhgp k y₀ j) +
          g (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k y₀ j))
        else 0
      let yInit : H := (contractingWith_einStageMap L₀ hL₀ hgPert
        (mul_nonneg (hdiag i) hdt_nn) hθgp (hhgp i) yExp).fixedPoint
        (einStageMap L₀ hL₀ gPert (mul_nonneg (hdiag i) hdt_nn) yExp)
      ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt (T.matrix i i) yExp
        (staticEINPrecond L₀ hL₀ (mul_nonneg (hdiag i) hdt_nn)) yInit k := by
  conv_lhs => rw [stiffMPDirkStabCorrStages]
  rfl

/-- One-step map for stiff Hilbert-space EIN-stabilized mixed-precision DIRK. -/
noncomputable def stiffMPDirkStabCorrStep (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H) {LgPert θgp dt : ℝ}
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hdt_nn : 0 ≤ dt) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hhgp : ∀ i : Fin s, T.matrix i i * dt * LgPert ≤ θgp)
    (k : ℕ) (y₀ : H) : H :=
  T.stageOut (fun y ↦ L₀ y + g y) dt y₀
    (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k y₀)

lemma stiffMPDirkStabCorrStep_def (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H) {LgPert θgp dt : ℝ}
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hdt_nn : 0 ≤ dt) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hhgp : ∀ i : Fin s, T.matrix i i * dt * LgPert ≤ θgp)
    (k : ℕ) :
    stiffMPDirkStabCorrStep T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k = fun y₀ ↦
      T.stageOut (fun y ↦ L₀ y + g y) dt y₀
        (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k y₀) := rfl

@[simp, grind =] lemma stiffMPDirkStabCorrStep_apply (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H) {LgPert θgp dt : ℝ}
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hdt_nn : 0 ≤ dt) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hhgp : ∀ i : Fin s, T.matrix i i * dt * LgPert ≤ θgp)
    (k : ℕ) (y₀ : H) :
    stiffMPDirkStabCorrStep T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k y₀ =
      T.stageOut (fun y ↦ L₀ y + g y) dt y₀
        (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_nn hdiag hθgp hhgp k y₀) := rfl

private lemma norm_stiffSingleStage_sub_exact_le {T : ButcherTableau s} (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) {g gPert : H → H} {Lg θg α dt ε : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hpert : ∀ y : H, ‖gPert y - g y‖ ≤ ε) (hε : 0 ≤ ε)
    (hα0 : 0 ≤ α) (hdt0 : 0 ≤ dt) (hα_le : α ≤ T.rowSumNorm)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hρ : α * dt * Lg ≤ θg) {yExp₁ yExp₂ yInit yExact : H}
    (hInit : yInit = yExp₁ + (α * dt) • (L₀ yInit + gPert yInit))
    (hExact : yExact = yExp₂ + (α * dt) • (L₀ yExact + g yExact)) (k : ℕ) :
    ‖ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt α yExp₁
          (staticEINPrecond L₀ hL₀ (mul_nonneg hα0 hdt0)) yInit k - yExact‖ ≤
      (1 - θg)⁻¹ * ‖yExp₁ - yExp₂‖ +
        (1 - θg)⁻¹ * T.rowSumNorm * (T.rowSumNorm * Lg) ^ k * ε * dt ^ (k + 1) := by
  have hαdt : 0 ≤ α * dt := mul_nonneg hα0 hdt0; let Φ := staticEINPrecond L₀ hL₀ hαdt
  have hΦ := norm_staticEINPrecond_le_one L₀ hL₀ hαdt
  have hinv := staticEINPrecond_mul_left L₀ hL₀ hαdt; have h1θg : 0 < 1 - θg := sub_pos.mpr hθg.2
  have hinit_bd : ‖yInit - yExact‖ ≤ (1 - θg)⁻¹ * (‖yExp₁ - yExp₂‖ + (α * dt) * ε) := by
    have hM : (ContinuousLinearMap.id ℝ H - (α * dt) • L₀) (yInit - yExact) =
        (yExp₁ - yExp₂) + (α * dt) • ((gPert yInit - g yInit) + (g yInit - g yExact)) := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]
      nth_rw 1 [hInit, hExact]; rw [map_sub L₀ yInit yExact]; module
    have hsplit : yInit - yExact = Φ ((yExp₁ - yExp₂) + (α * dt) •
        ((gPert yInit - g yInit) + (g yInit - g yExact))) :=
      (DFunLike.congr_fun hinv (yInit - yExact)).symm.trans (congrArg Φ hM)
    have hnorm : ‖yInit - yExact‖ ≤ ‖yExp₁ - yExp₂‖ + (α * dt) * (ε + Lg * ‖yInit - yExact‖) := by
      calc ‖yInit - yExact‖
          ≤ 1 * ‖(yExp₁ - yExp₂) + (α * dt) • ((gPert yInit - g yInit) + (g yInit - g yExact))‖ :=
            hsplit ▸ (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΦ (norm_nonneg _))
        _ ≤ ‖yExp₁ - yExp₂‖ + (α * dt) * (ε + Lg * ‖yInit - yExact‖) := by
            rw [one_mul]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαdt]
            exact mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add (hpert yInit) (hg yInit yExact))) hαdt
    have hmul : α * dt * Lg * ‖yInit - yExact‖ ≤ θg * ‖yInit - yExact‖ :=
      mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    rw [inv_mul_eq_div, le_div_iff₀ h1θg]
    linarith [show α * dt * (ε + Lg * ‖yInit - yExact‖) =
      α * dt * ε + α * dt * Lg * ‖yInit - yExact‖ by ring]
  let ρ : ℝ := α * dt * Lg; have hρ0 : 0 ≤ ρ := mul_nonneg hαdt hLg
  have hstep : ∀ q : ℕ, ‖ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt α yExp₁ Φ yInit
        (q + 1) - yExact‖ ≤ ‖yExp₁ - yExp₂‖ + ρ * ‖ButcherTableau.stabCorrIter
        (fun y ↦ L₀ y + g y) dt α yExp₁ Φ yInit q - yExact‖ := fun q ↦ by
    rw [ButcherTableau.stabCorrIter_succ, ButcherTableau.stabCorrUpdate_sub_eq
      (f := fun y ↦ L₀ y + g y) (yExp := yExp₁) hinv hExact]
    have hrem : ∀ z : H, (L₀ z + g z - (L₀ yExact + g yExact)) - L₀ (z - yExact) = g z - g yExact :=
      fun z ↦ by rw [map_sub]; abel
    rw [hrem]; refine (norm_add_le _ _).trans (add_le_add ((Φ.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hΦ)) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαdt]
    exact (mul_le_mul_of_nonneg_left ((Φ.le_opNorm _).trans (mul_le_mul hΦ (hg _ _)
      (norm_nonneg _) zero_le_one)) hαdt).trans_eq (by dsimp only [ρ]; ring)
  have hrec : ∀ q : ℕ, ‖ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt α yExp₁ Φ yInit q -
        yExact‖ ≤ (1 - θg)⁻¹ * ‖yExp₁ - yExp₂‖ + ρ ^ q * (1 - θg)⁻¹ * (α * dt * ε) := by
    intro q; induction q with
    | zero =>
      simp only [ButcherTableau.stabCorrIter_zero, pow_zero, one_mul]
      exact hinit_bd.trans_eq (by ring)
    | succ m ih =>
      have h1 : 1 + ρ * (1 - θg)⁻¹ ≤ (1 - θg)⁻¹ := by
        have hmul : (1 + ρ * (1 - θg)⁻¹) * (1 - θg) ≤ 1 := by
          rw [add_mul, mul_assoc, inv_mul_cancel₀ h1θg.ne', mul_one]; linarith
        rw [inv_eq_one_div, le_div_iff₀ h1θg]; simpa [one_div] using hmul
      calc _ ≤ ‖yExp₁ - yExp₂‖ + ρ * ((1 - θg)⁻¹ * ‖yExp₁ - yExp₂‖ +
                ρ ^ m * (1 - θg)⁻¹ * (α * dt * ε)) :=
              (hstep m).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hρ0))
        _ = (1 + ρ * (1 - θg)⁻¹) * ‖yExp₁ - yExp₂‖ + ρ ^ (m + 1) * (1 - θg)⁻¹ * (α * dt * ε) := by
              rw [pow_succ']; ring
        _ ≤ (1 - θg)⁻¹ * ‖yExp₁ - yExp₂‖ + ρ ^ (m + 1) * (1 - θg)⁻¹ * (α * dt * ε) :=
              add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) le_rfl
  have hpow_bd : ρ ^ k ≤ (T.rowSumNorm * Lg) ^ k * dt ^ k :=
    (pow_le_pow_left₀ hρ0 ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le hdt0)
      hLg).trans_eq (by ring)) k).trans_eq (mul_pow _ _ k)
  exact (hrec k).trans (add_le_add le_rfl ((mul_le_mul (mul_le_mul_of_nonneg_right hpow_bd
    (inv_nonneg.mpr h1θg.le)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le hdt0)
      hε) (mul_nonneg hαdt hε) (by have := T.rowSumNorm_nonneg; positivity)).trans_eq
    (by rw [pow_succ]; ring)))

private lemma norm_stiffMPDirkStabCorrStages_sub_le (T : ButcherTableau s) (L₀ : H →L[ℝ] H)
    (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H) {Lg LgPert θg θgp ε dt dt₀ : ℝ}
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hpert : ∀ y : H, ‖gPert y - g y‖ ≤ ε) (hε : 0 ≤ ε)
    (hdt_pos : 0 < dt) (hdt_le : dt ≤ dt₀) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg)
    (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hhgp : ∀ i : Fin s, T.matrix i i * dt * LgPert ≤ θgp)
    (k : ℕ) (w : H) (i : Fin s) :
    ‖stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_pos.le hdiag hθgp hhgp k w i -
        stiffExactStages T L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg w i‖ ≤
      ((1 - θg)⁻¹ * T.rowSumNorm * (T.rowSumNorm * Lg) ^ k * ε * dt ^ (k + 1)) *
        (1 + (1 - θg)⁻¹ * dt₀ * T.rowSumNorm * (‖L₀‖ + Lg)) ^ i.1 := by
  let L_tot := ‖L₀‖ + Lg; let f : H → H := fun y ↦ L₀ y + g y
  have hf : ∀ u v : H, ‖f u - f v‖ ≤ L_tot * ‖u - v‖ := fun u v ↦ by
    rw [show f u - f v = L₀ (u - v) + (g u - g v) by dsimp only [f]; rw [map_sub]; abel]
    exact (norm_add_le _ _).trans
      ((add_le_add (L₀.le_opNorm _) (hg u v)).trans_eq (by dsimp only [L_tot]; ring))
  have hLtot_nn : 0 ≤ L_tot := add_nonneg (norm_nonneg _) hLg
  have hc0 : 0 ≤ (1 - θg)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθg.2).le
  have hdt0_nn : 0 ≤ dt₀ := hdt_pos.le.trans hdt_le
  let β : ℝ := (1 - θg)⁻¹ * dt₀ * T.rowSumNorm * L_tot
  have hβ0 : 0 ≤ β := by have := T.rowSumNorm_nonneg; positivity
  let A_k : ℝ := (1 - θg)⁻¹ * T.rowSumNorm * (T.rowSumNorm * Lg) ^ k * ε * dt ^ (k + 1)
  have hAk0 : 0 ≤ A_k := by have := T.rowSumNorm_nonneg; positivity
  let Y := stiffMPDirkStabCorrStages T L₀ hL₀ g gPert hgPert hdt_pos.le hdiag hθgp hhgp k w
  let Z := stiffExactStages T L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg w
  change ‖Y i - Z i‖ ≤ A_k * (1 + β) ^ i.1
  suffices hrec : ∀ m : ℕ, ∀ j : Fin s, j.1 = m → ‖Y j - Z j‖ ≤ A_k * (1 + β) ^ j.1 from
    hrec i.1 i rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro j hj
    let yExpY : H := w + dt • ∑ r : Fin s, if r.1 < j.1 then T.matrix j r • f (Y r) else 0
    let yExpZ : H := w + dt • ∑ r : Fin s, if r.1 < j.1 then T.matrix j r • f (Z r) else 0
    let yInit : H := (contractingWith_einStageMap L₀ hL₀ hgPert
      (mul_nonneg (hdiag j) hdt_pos.le) hθgp (hhgp j) yExpY).fixedPoint
      (einStageMap L₀ hL₀ gPert (mul_nonneg (hdiag j) hdt_pos.le) yExpY)
    have hYj : Y j = ButcherTableau.stabCorrIter f dt (T.matrix j j) yExpY
        (staticEINPrecond L₀ hL₀ (mul_nonneg (hdiag j) hdt_pos.le)) yInit k :=
      stiffMPDirkStabCorrStages_apply T L₀ hL₀ g gPert hgPert hdt_pos.le hdiag hθgp hhgp k w j
    have hInit_eq := (einStageMap_fixedPt_iff L₀ hL₀ gPert (mul_nonneg (hdiag j) hdt_pos.le)
      yExpY yInit).mp ((contractingWith_einStageMap L₀ hL₀ hgPert (mul_nonneg (hdiag j) hdt_pos.le)
        hθgp (hhgp j) yExpY).fixedPoint_isFixedPt)
    have hZj : Z j = (contractingWith_einStageMap L₀ hL₀ hg (mul_nonneg (hdiag j) hdt_pos.le)
        hθg (hhg j) yExpZ).fixedPoint (einStageMap L₀ hL₀ g (mul_nonneg (hdiag j) hdt_pos.le)
          yExpZ) :=
      stiffExactStages_apply T L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg w j
    have hZ_rel : Z j = yExpZ + (T.matrix j j * dt) • (L₀ (Z j) + g (Z j)) := by
      rw [hZj]; exact (einStageMap_fixedPt_iff L₀ hL₀ g (mul_nonneg (hdiag j) hdt_pos.le)
        yExpZ _).mp ((contractingWith_einStageMap L₀ hL₀ hg (mul_nonneg (hdiag j) hdt_pos.le)
          hθg (hhg j) yExpZ).fixedPoint_isFixedPt)
    have hα_le : T.matrix j j ≤ T.rowSumNorm := (le_abs_self _).trans ((Finset.single_le_sum
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (T.sum_abs_matrix_le_rowSumNorm j))
    have hsingle := norm_stiffSingleStage_sub_exact_le L₀ hL₀ hg hLg hpert hε (hdiag j)
      hdt_pos.le hα_le hθg (hhg j) hInit_eq hZ_rel k
    rw [← hYj] at hsingle
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · have hyExp_eq : yExpY = yExpZ := by
        simp only [yExpY, yExpZ, hj0]
        rw [Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega),
          Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)]
      simpa [hyExp_eq, hj0] using hsingle
    · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
      have hexp_sub : yExpY - yExpZ =
          dt • ∑ r : Fin s, if r.1 < j.1 then T.matrix j r • (f (Y r) - f (Z r)) else 0 := by
        dsimp only [yExpY, yExpZ]
        rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
        exact congrArg (dt • ·) (Finset.sum_congr rfl fun r _ ↦ by
          by_cases hr : r.1 < j.1 <;> simp [hr, smul_sub])
      have hsum_le : ∑ r : Fin s,
            ‖if r.1 < j.1 then T.matrix j r • (f (Y r) - f (Z r)) else 0‖ ≤
          ∑ r : Fin s, |T.matrix j r| * (L_tot * (A_k * (1 + β) ^ p)) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases hr : r.1 < j.1
        · rw [ite_eq_left hr, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((hf (Y r) (Z r)).trans (mul_le_mul_of_nonneg_left
            ((ih r.1 (hj ▸ hr) r rfl).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith) (by omega)) hAk0)) hLtot_nn)) (abs_nonneg _)
        · rw [ite_eq_right hr, norm_zero]; positivity
      have hexp_bd : ‖yExpY - yExpZ‖ ≤ dt₀ * T.rowSumNorm * L_tot * (A_k * (1 + β) ^ p) := by
        rw [hexp_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hdt_pos]
        have hsum_bd : ‖∑ r : Fin s, if r.1 < j.1 then
              T.matrix j r • (f (Y r) - f (Z r)) else 0‖ ≤
            T.rowSumNorm * (L_tot * (A_k * (1 + β) ^ p)) :=
          (norm_sum_le _ _).trans (hsum_le.trans (by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm j) (by positivity)))
        exact ((mul_le_mul_of_nonneg_left hsum_bd hdt_pos.le).trans (mul_le_mul_of_nonneg_right
          hdt_le (by have := T.rowSumNorm_nonneg; positivity))).trans_eq (by ring)
      have h1 : A_k ≤ A_k * (1 + β) ^ p := le_mul_of_one_le_right hAk0 (one_le_pow₀ (by linarith))
      calc ‖Y j - Z j‖ ≤ (1 - θg)⁻¹ * ‖yExpY - yExpZ‖ + A_k := hsingle
        _ ≤ (1 - θg)⁻¹ * (dt₀ * T.rowSumNorm * L_tot * (A_k * (1 + β) ^ p)) + A_k :=
              add_le_add (mul_le_mul_of_nonneg_left hexp_bd hc0) le_rfl
        _ ≤ β * (A_k * (1 + β) ^ p) + A_k * (1 + β) ^ p := by dsimp only [β]; linarith
        _ = A_k * (1 + β) ^ j.1 := by rw [hp, pow_succ']; ring

/-- Unconditional stiff Hilbert-space EIN global `O(ε * dt ^ (k + 1))` mitigation for
algebraically stable DIRK schemes (`sdirk2Tableau`, `sdirk3Tableau`, `sdirk4Tableau`), requiring
**NO** smallness bound on `α * dt * ‖L₀‖` (`α * dt * ‖L₀‖ ≥ 1` allowed). -/
theorem norm_stiffMPDirkStabCorrStep_iterate_sub_stiffRKStep_iterate_le
    (T : ButcherTableau s) (hT : T.IsDiagonallyImplicit) (hAlg : T.IsAlgebraicallyStable)
    (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H)
    {Lg LgPert θg θgp ε dt dt₀ T_end : ℝ} {k n : ℕ}
    (hdiss : ∀ u v : H, inner ℝ ((L₀ u + g u) - (L₀ v + g v)) (u - v) ≤ 0)
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hpert : ∀ y : H, ‖gPert y - g y‖ ≤ ε) (hε : 0 ≤ ε)
    (hdt_pos : 0 < dt) (hdt_le : dt ≤ dt₀) (hdiag : ∀ i : Fin s, 0 ≤ T.matrix i i)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hhg : ∀ i : Fin s, T.matrix i i * dt * Lg ≤ θg)
    (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hhgp : ∀ i : Fin s, T.matrix i i * dt * LgPert ≤ θgp)
    (hnT : (n : ℝ) * dt ≤ T_end) (y₀ : H) :
    let L_tot := ‖L₀‖ + Lg
    ‖(stiffMPDirkStabCorrStep T L₀ hL₀ g gPert hgPert hdt_pos.le hdiag hθgp hhgp k)^[n] y₀ -
        (stiffRKStep T L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg)^[n] y₀‖ ≤
      ((1 - θg)⁻¹ * T.weightNorm * T.rowSumNorm * L_tot * (T.rowSumNorm * Lg) ^ k *
        (1 + (1 - θg)⁻¹ * dt₀ * T.rowSumNorm * L_tot) ^ (s - 1) * T_end) * ε * dt ^ (k + 1) := by
  intro L_tot; let f : H → H := fun y ↦ L₀ y + g y
  have hf : ∀ u v : H, ‖f u - f v‖ ≤ L_tot * ‖u - v‖ := fun u v ↦ by
    rw [show f u - f v = L₀ (u - v) + (g u - g v) by dsimp only [f]; rw [map_sub]; abel]
    exact (norm_add_le _ _).trans
      ((add_le_add (L₀.le_opNorm _) (hg u v)).trans_eq (by dsimp only [L_tot]; ring))
  have hLtot_nn : 0 ≤ L_tot := add_nonneg (norm_nonneg _) hLg
  have h1θg : 0 < 1 - θg := sub_pos.mpr hθg.2; have hdt0_nn : 0 ≤ dt₀ := hdt_pos.le.trans hdt_le
  let β : ℝ := (1 - θg)⁻¹ * dt₀ * T.rowSumNorm * L_tot
  have hβ0 : 0 ≤ β := by have := T.rowSumNorm_nonneg; positivity
  let A_k : ℝ := (1 - θg)⁻¹ * T.rowSumNorm * (T.rowSumNorm * Lg) ^ k * ε * dt ^ (k + 1)
  have hAk0 : 0 ≤ A_k := by have := T.rowSumNorm_nonneg; positivity
  let C_step : ℝ := (1 - θg)⁻¹ * T.weightNorm * T.rowSumNorm * L_tot * (T.rowSumNorm * Lg) ^ k *
    (1 + β) ^ (s - 1)
  have hstep_bd : ∀ w : H,
      ‖stiffMPDirkStabCorrStep T L₀ hL₀ g gPert hgPert hdt_pos.le hdiag hθgp hhgp k w -
          stiffRKStep T L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg w‖ ≤ C_step * ε * dt ^ (k + 2) := by
    intro w
    rw [stiffMPDirkStabCorrStep_apply, stiffRKStep_apply, ButcherTableau.stageOut_apply,
      ButcherTableau.stageOut_apply, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    change ‖dt • ∑ i : Fin s, (T.weights i • f _ - T.weights i • f _)‖ ≤ _
    simp_rw [← smul_sub]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt_pos]
    have hsum : ‖∑ i : Fin s, T.weights i • (f (stiffMPDirkStabCorrStages T L₀ hL₀ g gPert
          hgPert hdt_pos.le hdiag hθgp hhgp k w i) -
          f (stiffExactStages T L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg w i))‖ ≤
        T.weightNorm * (L_tot * (A_k * (1 + β) ^ (s - 1))) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, ButcherTableau.weightNorm_def]))
      rw [norm_smul, Real.norm_eq_abs]
      have hst := norm_stiffMPDirkStabCorrStages_sub_le T L₀ hL₀ g gPert hg hLg hgPert hpert hε
        hdt_pos hdt_le hdiag hθg hhg hθgp hhgp k w i
      exact mul_le_mul_of_nonneg_left ((hf _ _).trans (mul_le_mul_of_nonneg_left
        (hst.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (Nat.le_sub_one_of_lt i.2)) hAk0)) hLtot_nn))
        (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsum hdt_pos.le).trans_eq ?_
    dsimp only [C_step, A_k]; rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']; ring
  let Φ_rk := stiffRKStep T L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg
  let Φ_ein := stiffMPDirkStabCorrStep T L₀ hL₀ g gPert hgPert hdt_pos.le hdiag hθgp hhgp k
  have hBstab : ∀ u v : H, ‖Φ_rk u - Φ_rk v‖ ≤ (1 + dt * 0) * ‖u - v‖ := fun u v ↦ by
    rw [mul_zero, add_zero, one_mul]
    exact T.norm_stageOut_sub_le_of_dissipative hAlg hdt_pos.le hdiss
      (isStageSolution_stiffExactStages T hT L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg u)
      (isStageSolution_stiffExactStages T hT L₀ hL₀ g hg hdt_pos.le hdiag hθg hhg v)
  let y_ref : ℝ → H := fun t ↦ Φ_ein^[⌊t / dt⌋₊] y₀
  have hC_nn : 0 ≤ C_step * ε := by
    have := T.weightNorm_nonneg; have := T.rowSumNorm_nonneg; dsimp only [C_step]; positivity
  have hgron := norm_iterate_sub_le_gronwallEnvelope (Φ := fun _ ↦ Φ_rk) (φ := fun _ ↦ Φ_ein)
    (y := y_ref) (p := k + 1) (n := n) y₀ hdt_pos.le le_rfl hC_nn hBstab
    (fun m _ ↦ by
      have hm1 : (((m : ℝ) + 1) * dt) / dt = ((m + 1 : ℕ) : ℝ) := by
        rw [mul_div_cancel_right₀ _ hdt_pos.ne']; push_cast; ring
      simp only [y_ref, hm1, mul_div_cancel_right₀ _ hdt_pos.ne', Nat.floor_natCast,
        Function.iterate_succ_apply'])
    (fun m _ ↦ by rw [localTruncationDefect_apply, norm_sub_rev]; exact hstep_bd (y_ref (m * dt)))
  have hy0 : y_ref 0 = y₀ := by simp [y_ref]
  have hyn : y_ref (n * dt) = Φ_ein^[n] y₀ := by simp [y_ref, mul_div_cancel_right₀ _ hdt_pos.ne']
  rw [hy0, hyn, sub_self, norm_zero, mul_zero, zero_add, norm_sub_rev,
    gronwallEnvelope_zero_left] at hgron
  exact (hgron.trans (mul_le_mul_of_nonneg_left hnT
    (mul_nonneg hC_nn (pow_nonneg hdt_pos.le (k + 1))))).trans_eq (by dsimp only [C_step, β]; ring)

section StiffSDIRKSpecializations
variable (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H)
  {Lg LgPert θg θgp ε dt dt₀ T_end : ℝ} {n : ℕ}
  (hdiss : ∀ u v : H, inner ℝ ((L₀ u + g u) - (L₀ v + g v)) (u - v) ≤ 0)
  (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
  (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
  (hpert : ∀ y : H, ‖gPert y - g y‖ ≤ ε) (hε : 0 ≤ ε)
  (hdt_pos : 0 < dt) (hdt_le : dt ≤ dt₀)
  (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1) (hnT : (n : ℝ) * dt ≤ T_end)
include hdiss hLg hpert hε hdt_le hnT

/-- Unconditional stiff Hilbert-space EIN global `O(ε * dt ^ 2)` mitigation for `sdirk2Tableau`. -/
theorem sdirk2Tableau_stiffEIN_global_error_le (hhg : sdirk2Diag * dt * Lg ≤ θg)
    (hhgp : sdirk2Diag * dt * LgPert ≤ θgp) (y₀ : H) :
    let hd : ∀ i : Fin 1, 0 ≤ sdirk2Tableau.matrix i i := fun i ↦ by
      rw [sdirk2Tableau_diag]; exact sdirk2Diag_pos.le
    ‖(stiffMPDirkStabCorrStep sdirk2Tableau L₀ hL₀ g gPert hgPert hdt_pos.le hd hθgp
          (fun i ↦ by simpa [sdirk2Tableau_diag] using hhgp) (explicitCorrectionCount 2))^[n] y₀ -
        (stiffRKStep sdirk2Tableau L₀ hL₀ g hg hdt_pos.le hd hθg
          (fun i ↦ by simpa [sdirk2Tableau_diag] using hhg))^[n] y₀‖ ≤
      ((1 - θg)⁻¹ * sdirk2Diag ^ 2 * (‖L₀‖ + Lg) * Lg * T_end) * ε * dt ^ 2 := by
  intro hd
  have hbd := norm_stiffMPDirkStabCorrStep_iterate_sub_stiffRKStep_iterate_le sdirk2Tableau
    sdirk2Tableau_isDiagonallyImplicit sdirk2Tableau_isAlgebraicallyStable L₀ hL₀ g gPert
    (k := explicitCorrectionCount 2) (dt₀ := dt₀) hdiss hg hLg hgPert hpert hε hdt_pos hdt_le hd
    hθg (fun i ↦ by simpa [sdirk2Tableau_diag] using hhg) hθgp
    (fun i ↦ by simpa [sdirk2Tableau_diag] using hhgp) hnT y₀
  rw [explicitCorrectionCount_two] at hbd; refine hbd.trans_eq ?_
  rw [sdirk2Tableau_weightNorm, sdirk2Tableau_rowSumNorm]
  simp only [Nat.sub_self, pow_zero, mul_one, pow_one]; ring

/-- Unconditional stiff Hilbert-space EIN global `O(ε * dt ^ 3)` mitigation for `sdirk3Tableau`. -/
theorem sdirk3Tableau_stiffEIN_global_error_le (hhg : sdirk3Diag * dt * Lg ≤ θg)
    (hhgp : sdirk3Diag * dt * LgPert ≤ θgp) (y₀ : H) :
    let hd : ∀ i : Fin 2, 0 ≤ sdirk3Tableau.matrix i i := fun i ↦ by
      rw [sdirk3Tableau_diag]; exact sdirk3Diag_pos.le
    ‖(stiffMPDirkStabCorrStep sdirk3Tableau L₀ hL₀ g gPert hgPert hdt_pos.le hd hθgp
          (fun i ↦ by simpa [sdirk3Tableau_diag] using hhgp) (explicitCorrectionCount 3))^[n] y₀ -
        (stiffRKStep sdirk3Tableau L₀ hL₀ g hg hdt_pos.le hd hθg
          (fun i ↦ by simpa [sdirk3Tableau_diag] using hhg))^[n] y₀‖ ≤
      ((1 - θg)⁻¹ * (3 * sdirk3Diag - 1) ^ 3 * (‖L₀‖ + Lg) * Lg ^ 2 *
        (1 + (1 - θg)⁻¹ * dt₀ * (3 * sdirk3Diag - 1) * (‖L₀‖ + Lg)) * T_end) * ε * dt ^ 3 := by
  intro hd
  have hbd := norm_stiffMPDirkStabCorrStep_iterate_sub_stiffRKStep_iterate_le sdirk3Tableau
    sdirk3Tableau_isDiagonallyImplicit sdirk3Tableau_isAlgebraicallyStable L₀ hL₀ g gPert
    (k := explicitCorrectionCount 3) (dt₀ := dt₀) hdiss hg hLg hgPert hpert hε hdt_pos hdt_le hd
    hθg (fun i ↦ by simpa [sdirk3Tableau_diag] using hhg) hθgp
    (fun i ↦ by simpa [sdirk3Tableau_diag] using hhgp) hnT y₀
  rw [explicitCorrectionCount_three] at hbd; refine hbd.trans_eq ?_
  rw [sdirk3Tableau_weightNorm, sdirk3Tableau_rowSumNorm]; simp only [Nat.reduceSub, pow_one]; ring

/-- Unconditional stiff Hilbert-space EIN global `O(ε * dt ^ 4)` mitigation for `sdirk4Tableau`. -/
theorem sdirk4Tableau_stiffEIN_global_error_le (hhg : sdirk4Diag * dt * Lg ≤ θg)
    (hhgp : sdirk4Diag * dt * LgPert ≤ θgp) (y₀ : H) :
    let hd : ∀ i : Fin 3, 0 ≤ sdirk4Tableau.matrix i i := fun i ↦ by
      rw [sdirk4Tableau_diag]; exact sdirk4Diag_pos.le
    ‖(stiffMPDirkStabCorrStep sdirk4Tableau L₀ hL₀ g gPert hgPert hdt_pos.le hd hθgp
          (fun i ↦ by simpa [sdirk4Tableau_diag] using hhgp) (explicitCorrectionCount 4))^[n] y₀ -
        (stiffRKStep sdirk4Tableau L₀ hL₀ g hg hdt_pos.le hd hθg
          (fun i ↦ by simpa [sdirk4Tableau_diag] using hhg))^[n] y₀‖ ≤
      ((1 - θg)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) ^ 4 * (‖L₀‖ + Lg) * Lg ^ 3 *
        (1 + (1 - θg)⁻¹ * dt₀ * ((5 + 7 * sdirk4Alpha) / 2) * (‖L₀‖ + Lg)) ^ 2 * T_end) *
        ε * dt ^ 4 := by
  intro hd
  have hbd := norm_stiffMPDirkStabCorrStep_iterate_sub_stiffRKStep_iterate_le sdirk4Tableau
    sdirk4Tableau_isDiagonallyImplicit sdirk4Tableau_isAlgebraicallyStable L₀ hL₀ g gPert
    (k := explicitCorrectionCount 4) (dt₀ := dt₀) hdiss hg hLg hgPert hpert hε hdt_pos hdt_le hd
    hθg (fun i ↦ by simpa [sdirk4Tableau_diag] using hhg) hθgp
    (fun i ↦ by simpa [sdirk4Tableau_diag] using hhgp) hnT y₀
  rw [explicitCorrectionCount_four] at hbd; refine hbd.trans_eq ?_
  rw [sdirk4Tableau_weightNorm, sdirk4Tableau_rowSumNorm]; simp only [Nat.reduceSub]; ring

end StiffSDIRKSpecializations

/-- Stiff Hilbert-space EIN-stabilized SDIRK4 error bound instantiated on any IEEE-standard
precision pairing `P` (`P.IsIEEEStandard`) with reduced-precision Newton stopping tolerance
`newtonStoppingTol P.reducedSignificandBits`. -/
theorem sdirk4Tableau_stiffEIN_error_of_pairing_le
    {P : PrecisionPairing} (hP : P.IsIEEEStandard)
    (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H)
    {Lg LgPert θg θgp dt dt₀ T_end : ℝ} {n : ℕ}
    (hdiss : ∀ u v : H, inner ℝ ((L₀ u + g u) - (L₀ v + g v)) (u - v) ≤ 0)
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 ≤ Lg)
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hpert : ∀ y : H, ‖gPert y - g y‖ ≤ newtonStoppingTol P.reducedSignificandBits)
    (hdt_pos : 0 < dt) (hdt_le : dt ≤ dt₀)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1)
    (hnT : (n : ℝ) * dt ≤ T_end) (hhg : sdirk4Diag * dt * Lg ≤ θg)
    (hhgp : sdirk4Diag * dt * LgPert ≤ θgp) (y₀ : H) :
    let hd : ∀ i : Fin 3, 0 ≤ sdirk4Tableau.matrix i i := fun i ↦ by
      rw [sdirk4Tableau_diag]; exact sdirk4Diag_pos.le
    newtonStoppingTol P.fullSignificandBits ≤ newtonStoppingTol P.reducedSignificandBits ∧
      newtonStoppingTol P.reducedSignificandBits < (1e-2 : ℝ) ∧
      ‖(stiffMPDirkStabCorrStep sdirk4Tableau L₀ hL₀ g gPert hgPert hdt_pos.le hd hθgp
            (fun i ↦ by simpa [sdirk4Tableau_diag] using hhgp)
            (explicitCorrectionCount 4))^[n] y₀ -
          (stiffRKStep sdirk4Tableau L₀ hL₀ g hg hdt_pos.le hd hθg
            (fun i ↦ by simpa [sdirk4Tableau_diag] using hhg))^[n] y₀‖ ≤
        ((1 - θg)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) ^ 4 * (‖L₀‖ + Lg) * Lg ^ 3 *
          (1 + (1 - θg)⁻¹ * dt₀ * ((5 + 7 * sdirk4Alpha) / 2) * (‖L₀‖ + Lg)) ^ 2 * T_end) *
          newtonStoppingTol P.reducedSignificandBits * dt ^ 4 := by
  intro hd
  have h11 : fp16Precision ≤ P.reducedSignificandBits := by
    rw [PrecisionPairing.reducedSignificandBits_def, fp16Precision_def]
    exact eleven_le_precisionSignificandBits_of_mem hP.2.1
  have htol_le : newtonStoppingTol P.fullSignificandBits ≤
      newtonStoppingTol P.reducedSignificandBits := by
    rw [PrecisionPairing.fullSignificandBits_def, PrecisionPairing.reducedSignificandBits_def]
    exact newtonStoppingTol_antitone (precisionSignificandBits_le_of_le hP.2.1 hP.1 hP.2.2)
  have htol_lt : newtonStoppingTol P.reducedSignificandBits < (1e-2 : ℝ) :=
    (newtonStoppingTol_antitone h11).trans_lt newtonStoppingTol_fp16_bounds.2
  exact ⟨htol_le, htol_lt, sdirk4Tableau_stiffEIN_global_error_le L₀ hL₀ g gPert hdiss hg hLg
    hgPert hpert (newtonStoppingTol_pos _).le hdt_pos hdt_le hθg hθgp hnT hhg hhgp y₀⟩

/-- Specialization of stiff SDIRK4 EIN stabilization to the quadruple/half precision pairing
`pairQuadHalf` (`128/16`): since `newtonStoppingTol pairQuadHalf.reducedSignificandBits < 10⁻²`,
the global mixed-precision error at 3 stabilized sweeps is strictly below `C * 10⁻² * dt ^ 4`. -/
theorem sdirk4Tableau_stiffEIN_pairQuadHalf_error_lt
    (L₀ : H →L[ℝ] H) (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (g gPert : H → H)
    {Lg LgPert θg θgp dt dt₀ T_end : ℝ} {n : ℕ}
    (hdiss : ∀ u v : H, inner ℝ ((L₀ u + g u) - (L₀ v + g v)) (u - v) ≤ 0)
    (hg : ∀ u v : H, ‖g u - g v‖ ≤ Lg * ‖u - v‖) (hLg : 0 < Lg)
    (hgPert : ∀ u v : H, ‖gPert u - gPert v‖ ≤ LgPert * ‖u - v‖)
    (hpert : ∀ y : H, ‖gPert y - g y‖ ≤ newtonStoppingTol pairQuadHalf.reducedSignificandBits)
    (hdt_pos : 0 < dt) (hdt_le : dt ≤ dt₀)
    (hθg : θg ∈ Set.Ico (0 : ℝ) 1) (hθgp : θgp ∈ Set.Ico (0 : ℝ) 1)
    (hT : 0 < T_end) (hnT : (n : ℝ) * dt ≤ T_end) (hhg : sdirk4Diag * dt * Lg ≤ θg)
    (hhgp : sdirk4Diag * dt * LgPert ≤ θgp) (y₀ : H) :
    let hd : ∀ i : Fin 3, 0 ≤ sdirk4Tableau.matrix i i := fun i ↦ by
      rw [sdirk4Tableau_diag]; exact sdirk4Diag_pos.le
    newtonStoppingTol pairQuadHalf.reducedSignificandBits < (1e-2 : ℝ) ∧
      ‖(stiffMPDirkStabCorrStep sdirk4Tableau L₀ hL₀ g gPert hgPert hdt_pos.le hd hθgp
            (fun i ↦ by simpa [sdirk4Tableau_diag] using hhgp)
            (explicitCorrectionCount 4))^[n] y₀ -
          (stiffRKStep sdirk4Tableau L₀ hL₀ g hg hdt_pos.le hd hθg
            (fun i ↦ by simpa [sdirk4Tableau_diag] using hhg))^[n] y₀‖ <
        ((1 - θg)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) ^ 4 * (‖L₀‖ + Lg) * Lg ^ 3 *
          (1 + (1 - θg)⁻¹ * dt₀ * ((5 + 7 * sdirk4Alpha) / 2) * (‖L₀‖ + Lg)) ^ 2 * T_end) *
          (1e-2 : ℝ) * dt ^ 4 := by
  intro hd
  obtain ⟨_, htol_lt, hbd⟩ := sdirk4Tableau_stiffEIN_error_of_pairing_le
    pairQuadHalf_isIEEEStandard L₀ hL₀ g gPert hdiss hg hLg.le hgPert hpert hdt_pos hdt_le
    hθg hθgp hnT hhg hhgp y₀
  have h1θg : 0 < 1 - θg := sub_pos.mpr hθg.2
  have ha4 : 0 < (5 + 7 * sdirk4Alpha) / 2 := by
    have := sdirk4Alpha_eq_crouzeixSdirk4Alpha ▸ crouzeixSdirk4Alpha_pos; positivity
  have hdt0 : 0 < dt₀ := hdt_pos.trans_le hdt_le
  have hC_pos : 0 < (1 - θg)⁻¹ * ((5 + 7 * sdirk4Alpha) / 2) ^ 4 * (‖L₀‖ + Lg) * Lg ^ 3 *
      (1 + (1 - θg)⁻¹ * dt₀ * ((5 + 7 * sdirk4Alpha) / 2) * (‖L₀‖ + Lg)) ^ 2 * T_end := by
    positivity
  refine ⟨htol_lt, hbd.trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htol_lt hC_pos) (pow_pos hdt_pos 4)

/-- Direct separation contrast on any nontrivial real Hilbert space `H` at `dt = 10⁻²`:
for `f y = L₀ y + g y` (`L₀ = (-300) • I`, `g y = 50 • y`), `α * dt * ‖L₀‖ ≥ 1` holds for every
study diagonal (`sdirk2Diag`, `sdirk3Diag`, `sdirk4Diag`), explicit corrections diverge to `∞`,
while single-stage EIN converges to `0` and multi-stage EIN mitigates error to `O(ε * dt^p)` for
SDIRK2/3/4. -/
theorem exists_stiff_sdirk_explicit_diverges_and_ein_mitigates [Nontrivial H]
    {ε T_end : ℝ} (hε : 0 ≤ ε) (hT : (0 : ℝ) ≤ T_end) :
    let dt : ℝ := (10 : ℝ) ^ (-2 : ℤ)
    let L₀ : H →L[ℝ] H := (-300 : ℝ) • ContinuousLinearMap.id ℝ H
    let g : H → H := fun y ↦ (50 : ℝ) • y
    ∃ (hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0) (gPert : H → H) (y₀ : H)
      (hθg : (13 / 24 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
      (hg : ∀ u v : H, ‖g u - g v‖ ≤ (50 : ℝ) * ‖u - v‖)
      (hgP : ∀ u v : H, ‖gPert u - gPert v‖ ≤ (50 : ℝ) * ‖u - v‖),
      (∀ u v : H, inner ℝ ((L₀ u + g u) - (L₀ v + g v)) (u - v) ≤ 0) ∧
      (∀ y : H, ‖gPert y - g y‖ ≤ ε) ∧
      (∀ α ∈ ({sdirk2Diag, sdirk3Diag, sdirk4Diag} : Finset ℝ), 1 ≤ α * dt * ‖L₀‖ ∧
        Filter.Tendsto
          (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y ↦ L₀ y + g y) dt α 0 y₀ k‖)
          Filter.atTop Filter.atTop ∧
        ∃ hαdt : 0 ≤ α * dt, Filter.Tendsto
          (fun k ↦ ButcherTableau.stabCorrIter (fun y ↦ L₀ y + g y) dt α 0
            (staticEINPrecond L₀ hL₀ hαdt) y₀ k) Filter.atTop (nhds 0)) ∧
      (∃ (hd2 : ∀ i : Fin 1, 0 ≤ sdirk2Tableau.matrix i i)
          (hd3 : ∀ i : Fin 2, 0 ≤ sdirk3Tableau.matrix i i)
          (hd4 : ∀ i : Fin 3, 0 ≤ sdirk4Tableau.matrix i i)
          (hhg2 : ∀ i : Fin 1, sdirk2Tableau.matrix i i * dt * 50 ≤ (13 / 24 : ℝ))
          (hhg3 : ∀ i : Fin 2, sdirk3Tableau.matrix i i * dt * 50 ≤ (13 / 24 : ℝ))
          (hhg4 : ∀ i : Fin 3, sdirk4Tableau.matrix i i * dt * 50 ≤ (13 / 24 : ℝ))
          (C₂ C₃ C₄ : ℝ), 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ ∀ n : ℕ, (n : ℝ) * dt ≤ T_end →
        ‖(stiffMPDirkStabCorrStep sdirk2Tableau L₀ hL₀ g gPert hgP
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (-2 : ℤ)) hd2 hθg hhg2
              (explicitCorrectionCount 2))^[n] y₀ -
            (stiffRKStep sdirk2Tableau L₀ hL₀ g hg
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (-2 : ℤ)) hd2 hθg hhg2)^[n] y₀‖ ≤
          C₂ * ε * dt ^ 2 ∧
        ‖(stiffMPDirkStabCorrStep sdirk3Tableau L₀ hL₀ g gPert hgP
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (-2 : ℤ)) hd3 hθg hhg3
              (explicitCorrectionCount 3))^[n] y₀ -
            (stiffRKStep sdirk3Tableau L₀ hL₀ g hg
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (-2 : ℤ)) hd3 hθg hhg3)^[n] y₀‖ ≤
          C₃ * ε * dt ^ 3 ∧
        ‖(stiffMPDirkStabCorrStep sdirk4Tableau L₀ hL₀ g gPert hgP
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (-2 : ℤ)) hd4 hθg hhg4
              (explicitCorrectionCount 4))^[n] y₀ -
            (stiffRKStep sdirk4Tableau L₀ hL₀ g hg
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (-2 : ℤ)) hd4 hθg hhg4)^[n] y₀‖ ≤
          C₄ * ε * dt ^ 4) := by
  intro dt L₀ g; obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H); let e₀ : H := (‖y₀‖⁻¹) • y₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
  have hL₀ : ∀ u : H, inner ℝ (L₀ u) u ≤ 0 := fun u ↦ by
    simp only [L₀, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖u‖]
  let gPert : H → H := fun y ↦ g y + ε • e₀
  have hθg : (13 / 24 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg_lip : ∀ u v : H, ‖g u - g v‖ ≤ (50 : ℝ) * ‖u - v‖ := fun u v ↦ by
    dsimp only [g]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hgP_lip : ∀ u v : H, ‖gPert u - gPert v‖ ≤ (50 : ℝ) * ‖u - v‖ := fun u v ↦ by
    dsimp only [gPert, g]
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h2_sc : sdirk2Diag * dt * 50 ≤ (13 / 24 : ℝ) := by
    rw [sdirk2Diag_def]; dsimp only [dt]; norm_num
  have h3_sc : sdirk3Diag * dt * 50 ≤ (13 / 24 : ℝ) := by
    have := sdirk3Diag_bounds.2; dsimp only [dt]; norm_num; linarith
  have h4_sc : sdirk4Diag * dt * 50 ≤ (13 / 24 : ℝ) := by
    have := sdirk4Diag_lt; dsimp only [dt]; norm_num; linarith
  have hdiss : ∀ u v : H, inner ℝ ((L₀ u + g u) - (L₀ v + g v)) (u - v) ≤ 0 := fun u v ↦ by
    have hlin : (L₀ u + g u) - (L₀ v + g v) = (-250 : ℝ) • (u - v) := by
      simp only [L₀, g, smul_apply, ContinuousLinearMap.id_apply]; module
    rw [hlin, real_inner_smul_left, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖u - v‖]
  have hpert : ∀ y : H, ‖gPert y - g y‖ ≤ ε := fun y ↦ by
    have hsub : gPert y - g y = ε • e₀ := by dsimp only [gPert]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, he₀, mul_one]
  have hL₀_norm : ‖L₀‖ = 300 := by
    simp only [L₀, norm_smul, Real.norm_eq_abs, abs_neg, ContinuousLinearMap.norm_id, mul_one]
    norm_num
  have hdt_nn : 0 ≤ dt := zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (-2 : ℤ)
  have hdt_pos : 0 < dt := by dsimp only [dt]; positivity
  refine ⟨hL₀, gPert, y₀, hθg, hg_lip, hgP_lip, hdiss, hpert, ?_, ?_⟩
  · intro α hα
    have hα_bd : 0 ≤ α ∧ 1 < α * dt * 250 ∧ α * dt * 50 < 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl
      · exact ⟨sdirk2Diag_pos.le, by rw [sdirk2Diag_def]; dsimp only [dt]; norm_num,
          by rw [sdirk2Diag_def]; dsimp only [dt]; norm_num⟩
      · exact ⟨sdirk3Diag_pos.le,
          by have := sdirk3Diag_bounds.1; dsimp only [dt]; norm_num; linarith,
          by have := sdirk3Diag_bounds.2; dsimp only [dt]; norm_num; linarith⟩
      · exact ⟨sdirk4Diag_pos.le, by have := one_lt_sdirk4Diag; dsimp only [dt]; norm_num; linarith,
          by have := sdirk4Diag_lt; dsimp only [dt]; norm_num; linarith⟩
    refine ⟨by rw [hL₀_norm]; linarith [mul_nonneg hα_bd.1 hdt_nn], ?_,
      mul_nonneg hα_bd.1 hdt_nn, tendsto_stabCorrIter_staticEIN L₀ hL₀ hg_lip (by norm_num)
        (mul_nonneg hα_bd.1 hdt_nn) hα_bd.2.2 (by simp [g])⟩
    have hf_app : ∀ y : H, L₀ y + g y = (-250 : ℝ) • y := fun y ↦ by
      simp only [L₀, g, smul_apply, ContinuousLinearMap.id_apply]; module
    have hseq : ∀ k : ℕ, ButcherTableau.explicitCorrIter (fun y ↦ L₀ y + g y) dt α 0 y₀ k =
        (-(α * dt * 250)) ^ k • y₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [ButcherTableau.explicitCorrIter_succ, ButcherTableau.explicitCorrStep_apply, ih,
          hf_app, zero_add, smul_smul, smul_smul, pow_succ']; congr 1; ring
    have hnorm : (fun k ↦ ‖ButcherTableau.explicitCorrIter (fun y ↦ L₀ y + g y) dt α 0 y₀ k‖) =
        fun k ↦ (α * dt * 250) ^ k * ‖y₀‖ := by
      ext k; rw [hseq, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
        abs_of_pos (by linarith [hα_bd.2.1])]
    rw [hnorm]; exact (tendsto_pow_atTop_atTop_of_one_lt hα_bd.2.1).atTop_mul_const
      (norm_pos_iff.mpr hy₀)
  · have h3pos : 0 ≤ 3 * sdirk3Diag - 1 := by linarith [sdirk3Diag_bounds.1]
    have ha4 : 0 ≤ (5 + 7 * sdirk4Alpha) / 2 := by
      have := sdirk4Alpha_eq_crouzeixSdirk4Alpha ▸ crouzeixSdirk4Alpha_pos; positivity
    have h2pos := sdirk2Diag_pos.le
    refine ⟨fun i ↦ by rw [sdirk2Tableau_diag]; exact sdirk2Diag_pos.le,
      fun i ↦ by rw [sdirk3Tableau_diag]; exact sdirk3Diag_pos.le,
      fun i ↦ by rw [sdirk4Tableau_diag]; exact sdirk4Diag_pos.le,
      fun i ↦ by simpa [sdirk2Tableau_diag] using h2_sc,
      fun i ↦ by simpa [sdirk3Tableau_diag] using h3_sc,
      fun i ↦ by simpa [sdirk4Tableau_diag] using h4_sc,
      _, _, _, by positivity, by positivity, by positivity, fun n hnT ↦
      ⟨sdirk2Tableau_stiffEIN_global_error_le L₀ hL₀ g gPert (dt₀ := dt) hdiss hg_lip (by norm_num)
          hgP_lip hpert hε hdt_pos le_rfl hθg hθg hnT h2_sc h2_sc y₀,
       sdirk3Tableau_stiffEIN_global_error_le L₀ hL₀ g gPert (dt₀ := dt) hdiss hg_lip (by norm_num)
          hgP_lip hpert hε hdt_pos le_rfl hθg hθg hnT h3_sc h3_sc y₀,
       sdirk4Tableau_stiffEIN_global_error_le L₀ hL₀ g gPert (dt₀ := dt) hdiss hg_lip (by norm_num)
          hgP_lip hpert hε hdt_pos le_rfl hθg hθg hnT h4_sc h4_sc y₀⟩⟩

end StiffMultiStageEIN

end Papers.arxiv_2607_10967
