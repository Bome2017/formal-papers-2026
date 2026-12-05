module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Shen, Mengxin Yu, "Conditional
   Predictive Inference for General Structured Data with Group Symmetries", arXiv:2605.17934
   (v1), https://arxiv.org/abs/2605.17934. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17934.RKHSClass

/-!
# RKHS Counterexamples and Non-Vacuity Witness for C-SymmPI

This module formalizes the Section 5 errata counterexamples and joint non-vacuity witness for
Appendix D and Section G.5 of `arXiv:2605.17934v1` under standard Lean axioms, separated from
`Papers.arxiv_2605_17934.RKHSClass`.

## Source correspondence

* `exists_rkhsCSymmpi_ballConstrained_counterexample`: counterexample to the ball-constrained
  optimization formulation in equation (D.1) versus the unconstrained
  first-order stationarity step in Section G.5.
* `exists_rkhsCSymmpi_marginalDensity_counterexample`: counterexample showing that assuming only a
  bounded marginal density $p_\psi \le b_\psi$ in Theorem D.1 is
  insufficient without the conditional density bound given $\hat{t}_Z^{-e}(Z_{\mathrm{obs}})$ used
  in Section G.5.
* `exists_rkhsCSymmpi_nonvacuous_witness`: joint non-vacuity witness verifying that all hypotheses
  of `rkhsCSymmpi_near_conditional_coverage` hold simultaneously on an independent
  continuous-density product model.
-/

public section

namespace Papers.arxiv_2605_17934

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace Matrix ENNReal

private def ConstUnitRKHS : Type := ℝ

private noncomputable instance instNormedAddCommGroupConstUnit : NormedAddCommGroup ConstUnitRKHS :=
  inferInstanceAs (NormedAddCommGroup ℝ)
private noncomputable instance instInnerProductSpaceConstUnit :
    InnerProductSpace ℝ ConstUnitRKHS :=
  inferInstanceAs (InnerProductSpace ℝ ℝ)
private instance instCompleteSpaceConstUnit : CompleteSpace ConstUnitRKHS :=
  inferInstanceAs (CompleteSpace ℝ)

private noncomputable instance instRKHSConstUnit : RKHS ℝ ConstUnitRKHS Unit ℝ where
  coeCLM := ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ
  coeCLM_injective _ _ h := congr_fun h ()

private def mkConstUnit (r : ℝ) : ConstUnitRKHS := r
private def constUnitVal (c : ConstUnitRKHS) : ℝ := c

private theorem constUnitVal_mkConstUnit (r : ℝ) : constUnitVal (mkConstUnit r) = r := rfl

private theorem constUnitRKHS_apply (c : ConstUnitRKHS) (u : Unit) :
    c u = constUnitVal c := rfl

private theorem mkConstUnit_apply (r : ℝ) (u : Unit) :
    (mkConstUnit r) u = r := rfl

private theorem constUnitRKHS_norm_sq (c : ConstUnitRKHS) :
    ‖c‖ ^ 2 = (constUnitVal c) ^ 2 := by
  change |(constUnitVal c)| ^ 2 = _; exact sq_abs _

private theorem isBoundedKernel_constUnitRKHS : IsBoundedKernel ConstUnitRKHS 1 := by
  rw [isBoundedKernel_def]
  refine ⟨one_pos, fun _ ↦ ?_⟩
  let oneC : ConstUnitRKHS := mkConstUnit 1
  have h1 : ⟪oneC, rkhsFeature ConstUnitRKHS ()⟫_ℝ = oneC () := inner_rkhsFeature oneC ()
  have h2 : ⟪oneC, rkhsFeature ConstUnitRKHS ()⟫_ℝ =
      constUnitVal (rkhsFeature ConstUnitRKHS ()) := by
    change constUnitVal (rkhsFeature ConstUnitRKHS ()) * (1 : ℝ) = _; ring
  have hc : constUnitVal (rkhsFeature ConstUnitRKHS ()) = 1 := by
    rw [← h2, h1, mkConstUnit_apply]
  rw [← rkhsFeature_apply, constUnitRKHS_apply, hc]; norm_num

/-- Counterexample to ball-constrained optimization in equation (D.1): for `ConstUnitRKHS` with
$\kappa = 1, M = 1/10, b_\psi = 1, m = 100, \alpha = 1/10$ and $\psi(V(z)) \ge 1$, every
ball-constrained $\hat{t}_z^K \in B_M(\mathcal{F}_K)$ yields residual $9/100 > 12/1000$. -/
theorem exists_rkhsCSymmpi_ballConstrained_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H Unit ℝ) (m : ℕ) (κ M b_ψ α : ℝ) (f_test : H),
      m = 100 ∧ 0 < m ∧ κ = 1 ∧ M = 1 / 10 ∧ b_ψ = 1 ∧ α = 1 / 10 ∧
      IsBoundedKernel H κ ∧ f_test ∈ rkhsBall H M ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
        (obs : Z → Unit) (V : Z → ℝ) (ψ : ℝ → ℝ) (t_hat : Z → H),
        (∀ z : Z, t_hat z ∈ rkhsBall H M) → (∀ z : Z, 1 ≤ ψ (V z)) →
        |∫ z, f_test (obs z) *
          (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| >
            (2 * M ^ 2 + b_ψ * κ ^ 3 * M) / Real.sqrt (m : ℝ) := by
  let f₀ : ConstUnitRKHS := mkConstUnit (1 / 10)
  have hf₀_mem : f₀ ∈ rkhsBall ConstUnitRKHS (1 / 10) := by
    rw [mem_rkhsBall_iff]; change ‖(1 / 10 : ℝ)‖ ≤ 1 / 10; norm_num
  refine ⟨ConstUnitRKHS, inferInstance, inferInstance, inferInstance, inferInstance,
    100, 1, 1 / 10, 1, 1 / 10, f₀, rfl, by decide, rfl, rfl, rfl, rfl,
    isBoundedKernel_constUnitRKHS, hf₀_mem, ?_⟩
  intro Z _ P _ obs V ψ t_hat ht_hat hψ
  have hcov_zero : ∀ z : Z, covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z = 0 := fun z ↦ by
    apply covIndicator_of_notMem; intro hmem
    have habs := abs_rkhs_apply_le_of_mem_rkhsBall isBoundedKernel_constUnitRKHS
      (ht_hat z) (obs z)
    linarith [le_abs_self ((t_hat z) (obs z)), (mem_rkhsCSymmpiSet_iff.mp hmem).1, hψ z]
  have hint_eq : (∫ z, f₀ (obs z) *
      (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - 1 / 10)) ∂P) = -(9 / 100) := by
    simp_rw [hcov_zero, show ∀ u : Unit, f₀ u = 1 / 10 from fun _ ↦ rfl]; simp; norm_num
  have hsqrt : Real.sqrt ((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hint_eq, hsqrt]; norm_num

private instance instMulActionShiftZMod (m : ℕ) :
    MulAction (Multiplicative (ZMod m)) (ZMod m → ℝ) where
  smul g z i := z (i - Multiplicative.toAdd g)
  one_smul z := by
    ext i
    change z (i - Multiplicative.toAdd (1 : Multiplicative (ZMod m))) = z i
    simp
  mul_smul g₁ g₂ z := by
    ext i
    change z (i - Multiplicative.toAdd (g₁ * g₂)) =
      z ((i - Multiplicative.toAdd g₁) - Multiplicative.toAdd g₂)
    rw [toAdd_mul, sub_sub]

/-- Counterexample showing that assuming only a bounded marginal density $p_\psi \le b_\psi$ for
$\psi(V(Z))$ is insufficient for Theorem D.1 without a conditional density bound given
$\hat{t}_Z^{-e}(Z_{\mathrm{obs}})$: with `ConstUnitRKHS`, $G = C_{121}$, $m = 121$, $\kappa = 1$,
$M = 2$, $b_\psi = 1$, $\alpha = 1/2$, $\lambda = 1/11$, and $Z = (U, \dots, U)$ for
$U \sim \mathrm{Unif}[1, 2]$, the marginal density is $\mathbf{1}_{[1, 2]} \le 1$, yet the
coverage residual is $1 > 10/11$. -/
theorem exists_rkhsCSymmpi_marginalDensity_counterexample :
    ∃ (G Z O Ztilde H : Type) (_ : Group G) (_ : MulAction G Z) (_ : Fintype G)
      (_ : MeasurableSpace Z) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H O ℝ) (P : Measure Z) (_ : IsProbabilityMeasure P)
      (m : ℕ) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G)
      (κ M b_ψ α : ℝ) (t_hat : Z → H) (f : H),
      m = 121 ∧ 0 < m ∧ κ = 1 ∧ M = 2 ∧ b_ψ = 1 ∧ α = 1 / 2 ∧
      IsBoundedKernel H κ ∧
      (∀ i : Fin m, Measurable (fun z : Z ↦ g_rep i • z)) ∧
      IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P ∧
      (funcOrbit G (fun z : Z ↦ (obs z, ψ (V z)))).ncard = m ∧
      (∀ z : Z, t_hat z ∈ rkhsBall H M) ∧
      (∀ (i : Fin m) (z : Z), t_hat (g_rep i • z) = t_hat z) ∧
      (∀ (z : Z) (t : H),
        (∑ i : Fin m, (1 / (m : ℝ)) *
          pinballLoss α ((t_hat z) (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
            rkhsPenalty (1 / Real.sqrt (m : ℝ)) (t_hat z) ≤
        (∑ i : Fin m, (1 / (m : ℝ)) *
          pinballLoss α (t (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
            rkhsPenalty (1 / Real.sqrt (m : ℝ)) t) ∧
      Measurable (fun z : Z ↦ ψ (V z)) ∧
      (∃ p : ℝ → ℝ, Measurable p ∧ (∀ y : ℝ, 0 ≤ p y ∧ p y ≤ b_ψ) ∧
        P.map (fun z : Z ↦ ψ (V z)) = volume.withDensity (fun y ↦ ENNReal.ofReal (p y))) ∧
      f ∈ rkhsBall H M ∧
      Integrable (fun z : Z ↦ f (obs z) *
        (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α))) P ∧
      |∫ z, f (obs z) * (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| >
        (2 * M ^ 2 + b_ψ * κ ^ 3 * M) / Real.sqrt (m : ℝ) := by
  let m : ℕ := 121
  let lam : ℝ := 1 / Real.sqrt (m : ℝ)
  have hsqrt : Real.sqrt (m : ℝ) = 11 := by
    rw [show (m : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam_eq : lam = 1 / 11 := by dsimp [lam]; rw [hsqrt]
  have hlam_pos : 0 < lam := by rw [hlam_eq]; norm_num
  let ν : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let diag : ℝ → ZMod 121 → ℝ := fun u _ ↦ u
  have hdiag_meas : Measurable diag := Measurable.of_eval fun _ ↦ measurable_id
  let P : Measure (ZMod 121 → ℝ) := ν.map diag
  let obs : (ZMod 121 → ℝ) → Unit := fun _ ↦ ()
  let V : (ZMod 121 → ℝ) → (ZMod 121 → ℝ) := id
  let ψ : (ZMod 121 → ℝ) → ℝ := fun w ↦ max 1 (min 2 (w 0))
  let g_rep : Fin 121 → Multiplicative (ZMod 121) := fun i ↦ Multiplicative.ofAdd (i : ZMod 121)
  let t_hat : (ZMod 121 → ℝ) → ConstUnitRKHS := fun z ↦
    rkhsWeightedPinballMinimizer ConstUnitRKHS (1 / 2) lam (fun _ : Fin 121 ↦ 1 / (121 : ℝ))
      (fun i ↦ obs (g_rep i • z)) (fun i ↦ ψ (V (g_rep i • z)))
  let f : ConstUnitRKHS := mkConstUnit 2
  have hw : ∀ _ : Fin 121, (0 : ℝ) ≤ 1 / (121 : ℝ) := fun _ ↦ by positivity
  have hopt : ∀ (z : ZMod 121 → ℝ) (t : ConstUnitRKHS),
      (∑ i : Fin 121, (1 / (121 : ℝ)) *
        pinballLoss (1 / 2) ((t_hat z) (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty lam (t_hat z) ≤
      (∑ i : Fin 121, (1 / (121 : ℝ)) *
        pinballLoss (1 / 2) (t (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty lam t := fun z t ↦
    rkhsWeightedPinballMinimizer_isMin (by norm_num) (by norm_num) hw hlam_pos _ _ t
  have ht_ball : ∀ z : ZMod 121 → ℝ, t_hat z ∈ rkhsBall ConstUnitRKHS 2 := fun z ↦ by
    rw [mem_rkhsBall_iff]; change |constUnitVal (t_hat z)| ≤ 2
    have hs_mem : ∀ i : Fin 121, ψ (V (g_rep i • z)) ∈ Set.Icc (1 : ℝ) 2 := fun i ↦
      ⟨le_max_left 1 _, max_le (by norm_num) (min_le_left 2 _)⟩
    have hle2 : constUnitVal (t_hat z) ≤ 2 := by
      by_contra hgt; push Not at hgt
      have hmin2 := hopt z (mkConstUnit 2)
      have hsum_le : ∑ i : Fin 121, (1 / (121 : ℝ)) *
            pinballLoss (1 / 2) (2 : ℝ) (ψ (V (g_rep i • z))) ≤
          ∑ i : Fin 121, (1 / (121 : ℝ)) *
            pinballLoss (1 / 2) (constUnitVal (t_hat z)) (ψ (V (g_rep i • z))) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          rw [pinballLoss_eq_of_ge _ _ _ (hs_mem i).2,
            pinballLoss_eq_of_ge _ _ _ ((hs_mem i).2.trans hgt.le)]; linarith) (by positivity)
      have hpen : rkhsPenalty lam (mkConstUnit 2) < rkhsPenalty lam (t_hat z) := by
        rw [rkhsPenalty_def, rkhsPenalty_def, constUnitRKHS_norm_sq, constUnitRKHS_norm_sq,
          constUnitVal_mkConstUnit]
        exact mul_lt_mul_of_pos_left (by nlinarith) hlam_pos
      simp only [constUnitRKHS_apply, constUnitVal_mkConstUnit] at hmin2; linarith
    have hge1 : 1 ≤ constUnitVal (t_hat z) := by
      by_contra hlt; push Not at hlt
      have hmin1 := hopt z (mkConstUnit 1)
      have hsum_diff :
          (∑ i : Fin 121, (1 / (121 : ℝ)) *
              pinballLoss (1 / 2) (constUnitVal (t_hat z)) (ψ (V (g_rep i • z)))) -
            (∑ i : Fin 121, (1 / (121 : ℝ)) *
              pinballLoss (1 / 2) (1 : ℝ) (ψ (V (g_rep i • z)))) =
          (1 / 2) * (1 - constUnitVal (t_hat z)) := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ i : Fin 121,
            (1 / (121 : ℝ)) *
                pinballLoss (1 / 2) (constUnitVal (t_hat z)) (ψ (V (g_rep i • z))) -
              (1 / (121 : ℝ)) * pinballLoss (1 / 2) (1 : ℝ) (ψ (V (g_rep i • z))) =
            (1 / (121 : ℝ)) * ((1 / 2) * (1 - constUnitVal (t_hat z))) := fun i ↦ by
          rw [← mul_sub, pinballLoss_eq_of_le _ _ _ (hlt.le.trans (hs_mem i).1),
            pinballLoss_eq_of_le _ _ _ (hs_mem i).1]; ring
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hpen_diff : rkhsPenalty lam (t_hat z) - rkhsPenalty lam (mkConstUnit 1) =
          (1 / 11 : ℝ) * ((constUnitVal (t_hat z)) ^ 2 - 1) := by
        rw [rkhsPenalty_def, rkhsPenalty_def, hlam_eq, constUnitRKHS_norm_sq,
          constUnitRKHS_norm_sq, constUnitVal_mkConstUnit]; ring
      simp only [constUnitRKHS_apply, constUnitVal_mkConstUnit] at hmin1
      nlinarith
    exact abs_le.mpr ⟨by linarith, hle2⟩
  have ht_inv : ∀ (i : Fin 121) (z : ZMod 121 → ℝ), t_hat (g_rep i • z) = t_hat z := by
    intro i z
    let σ : Fin 121 ≃ Fin 121 := (ZMod.finEquiv 121).toEquiv.trans
      ((Equiv.addRight (i : ZMod 121)).trans (ZMod.finEquiv 121).toEquiv.symm)
    have hσ : ∀ j : Fin 121, g_rep (σ j) • z = g_rep j • (g_rep i • z) := fun j ↦ by
      have hgrp : g_rep (σ j) = g_rep j * g_rep i := by
        apply Multiplicative.toAdd.injective
        change ((σ j : Fin 121) : ZMod 121) = (j : ZMod 121) + (i : ZMod 121)
        have hfin : ∀ k : Fin 121, (k : ZMod 121) = ZMod.finEquiv 121 k := fun _ ↦ rfl
        rw [hfin (σ j), hfin j]
        dsimp only [σ, Equiv.trans_apply]
        exact (ZMod.finEquiv 121).toEquiv.apply_symm_apply _
      rw [hgrp, mul_smul]
    have hsum_shift : ∀ t : ConstUnitRKHS,
        (∑ j : Fin 121, (1 / (121 : ℝ)) *
          pinballLoss (1 / 2) (t (obs (g_rep j • (g_rep i • z))))
            (ψ (V (g_rep j • (g_rep i • z))))) =
        (∑ j : Fin 121, (1 / (121 : ℝ)) *
          pinballLoss (1 / 2) (t (obs (g_rep j • z))) (ψ (V (g_rep j • z)))) := fun t ↦ by
      rw [← Equiv.sum_comp σ (fun j ↦ (1 / (121 : ℝ)) *
        pinballLoss (1 / 2) (t (obs (g_rep j • z))) (ψ (V (g_rep j • z))))]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hσ j]
    refine rkhsWeightedPinballMinimizer_eq_of_isMin (by norm_num) (by norm_num) hw hlam_pos _ _
      fun t ↦ ?_
    rw [← hsum_shift t, ← hsum_shift (t_hat (g_rep i • z))]
    exact hopt (g_rep i • z) t
  have hact : ∀ i : Fin 121, Measurable (fun z : ZMod 121 → ℝ ↦ g_rep i • z) := fun i ↦
    Measurable.of_eval fun j ↦ measurable_pi_apply (j - Multiplicative.toAdd (g_rep i))
  have hdist : IsDistInvariant (fun (g : Multiplicative (ZMod 121)) (z : ZMod 121 → ℝ) ↦ g • z)
      P := (isDistInvariant_def _ P).mpr fun g ↦ by
    have hsmul_meas : Measurable (fun z : ZMod 121 → ℝ ↦ g • z) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply (j - Multiplicative.toAdd g)
    rw [Measure.map_map hsmul_meas hdiag_meas]
    have hcomp : (fun z : ZMod 121 → ℝ ↦ g • z) ∘ diag = diag := by ext u j; rfl
    rw [hcomp]
  have hstab_bot : funcStabilizer (Multiplicative (ZMod 121))
      (fun z : ZMod 121 → ℝ ↦ (obs z, ψ (V z))) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]; intro g hg
    have hg' := (mem_funcStabilizer_iff_forall.mp hg)
      (fun j : ZMod 121 ↦ if j = 0 then (2 : ℝ) else 1)
    have hψ_eq := congrArg Prod.snd hg'
    by_cases h0 : -Multiplicative.toAdd g = 0
    · exact Multiplicative.toAdd.injective (by simpa using neg_eq_zero.mp h0)
    · exfalso
      simp [V, ψ, HSMul.hSMul, SMul.smul, h0] at hψ_eq
  have horb_card : (funcOrbit (Multiplicative (ZMod 121))
      (fun z : ZMod 121 → ℝ ↦ (obs z, ψ (V z)))).ncard = 121 := by
    rw [ncard_funcOrbit_eq_div, hstab_bot, Subgroup.card_bot, Nat.div_one,
      Fintype.card_multiplicative, ZMod.card]
  have hψV_meas : Measurable (fun z : ZMod 121 → ℝ ↦ ψ (V z)) :=
    (continuous_const.max (continuous_const.min (continuous_apply 0))).measurable
  have hmap_ψV : P.map (fun z : ZMod 121 → ℝ ↦ ψ (V z)) = ν := by
    rw [Measure.map_map hψV_meas hdiag_meas]
    have hae : (fun z : ZMod 121 → ℝ ↦ ψ (V z)) ∘ diag =ᵐ[ν] id := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      change max 1 (min 2 u) = u
      rw [min_eq_right hu.2, max_eq_right hu.1]
    rw [Measure.map_congr hae, Measure.map_id]
  have hdens : ∃ p : ℝ → ℝ, Measurable p ∧ (∀ y : ℝ, 0 ≤ p y ∧ p y ≤ 1) ∧
      P.map (fun z : ZMod 121 → ℝ ↦ ψ (V z)) =
        volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) := by
    refine ⟨(Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)),
      measurable_const.indicator measurableSet_Icc, fun y ↦ by
        by_cases hy : y ∈ Set.Icc (1 : ℝ) 2 <;> simp [hy], ?_⟩
    rw [hmap_ψV]; dsimp [ν]
    rw [← withDensity_indicator_one measurableSet_Icc]
    congr 1; ext y; by_cases hy : y ∈ Set.Icc (1 : ℝ) 2 <;> simp [hy]
  have hf_mem : f ∈ rkhsBall ConstUnitRKHS 2 := by
    rw [mem_rkhsBall_iff]; change ‖(2 : ℝ)‖ ≤ 2; norm_num
  have hdiag_hat : ∀ u ∈ Set.Icc (1 : ℝ) 2, t_hat (diag u) = mkConstUnit u := fun u hu ↦ by
    symm
    refine rkhsWeightedPinballMinimizer_eq_of_isMin (by norm_num) (by norm_num) hw hlam_pos _ _
      fun t ↦ ?_
    have hψ_diag : ∀ i : Fin 121, ψ (V (g_rep i • diag u)) = u := fun i ↦ by
      change max 1 (min 2 u) = u; rw [min_eq_right hu.2, max_eq_right hu.1]
    have hpin := mul_sub_le_pinballLoss (α := 1 / 2) (lam := (2 / 11 : ℝ) * u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ (constUnitVal t) u
    have hsum_t : (∑ i : Fin 121, (1 / (121 : ℝ)) *
          pinballLoss (1 / 2) (t (obs (g_rep i • diag u))) (ψ (V (g_rep i • diag u)))) =
        pinballLoss (1 / 2) (constUnitVal t) u := by
      simp_rw [hψ_diag, constUnitRKHS_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    have hsum_u : (∑ i : Fin 121, (1 / (121 : ℝ)) *
          pinballLoss (1 / 2) ((mkConstUnit u) (obs (g_rep i • diag u)))
            (ψ (V (g_rep i • diag u)))) = 0 := by
      simp [hψ_diag, mkConstUnit_apply]
    rw [hsum_t, hsum_u, zero_add, rkhsPenalty_def, rkhsPenalty_def, hlam_eq,
      constUnitRKHS_norm_sq, constUnitRKHS_norm_sq, constUnitVal_mkConstUnit]
    nlinarith [sq_nonneg (constUnitVal t - u)]
  let D : Set (ZMod 121 → ℝ) :=
    {z : ZMod 121 → ℝ | (∀ i : ZMod 121, z i = z 0) ∧ z 0 ∈ Set.Icc (1 : ℝ) 2}
  have hD_eq : D = (⋂ i : ZMod 121, {z : ZMod 121 → ℝ | z i = z 0}) ∩
      (fun z : ZMod 121 → ℝ ↦ z 0) ⁻¹' Set.Icc (1 : ℝ) 2 := by
    ext z; simp [D]
  have hD_meas : MeasurableSet D := by
    rw [hD_eq]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun (f := fun z : ZMod 121 → ℝ ↦ z i)
      (g := fun z : ZMod 121 → ℝ ↦ z 0) (measurable_pi_apply i)
      (measurable_pi_apply 0)).inter (measurableSet_Icc.preimage (measurable_pi_apply 0))
  have hD_ae : ∀ᵐ z ∂P, z ∈ D := by
    rw [ae_iff]
    dsimp [P]
    change (Measure.map diag ν) Dᶜ = 0
    rw [Measure.map_apply hdiag_meas hD_meas.compl]
    have hpre : diag ⁻¹' Dᶜ = (Set.Icc (1 : ℝ) 2)ᶜ := by ext u; simp [D, diag]
    rw [hpre]; exact ae_restrict_mem measurableSet_Icc
  have hae_int : (fun z : ZMod 121 → ℝ ↦ f (obs z) *
      (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - 1 / 2))) =ᵐ[P]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hD_ae] with z hz
    have hcov : covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z = 1 := by
      apply covIndicator_of_mem
      rw [mem_rkhsCSymmpiSet_iff, show z = diag (z 0) from funext fun i ↦ hz.1 i,
        hdiag_hat (z 0) hz.2]
      refine ⟨?_, rfl⟩
      change max 1 (min 2 (z 0)) ≤ z 0; rw [min_eq_right hz.2.2, max_eq_right hz.2.1]
    have hf_val : f (obs z) = 2 := rfl
    rw [hcov, hf_val]; norm_num
  have hint : Integrable (fun z : ZMod 121 → ℝ ↦ f (obs z) *
      (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - 1 / 2))) P :=
    (integrable_const (1 : ℝ)).congr hae_int.symm
  have hint_val : ∫ z, f (obs z) *
      (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - 1 / 2)) ∂P = 1 := by
    rw [integral_congr_ae hae_int]; simp
  refine ⟨Multiplicative (ZMod 121), ZMod 121 → ℝ, Unit, ZMod 121 → ℝ, ConstUnitRKHS,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, P, inferInstance, 121, obs, V, ψ, g_rep, 1, 2, 1, 1 / 2, t_hat,
    f, rfl, by decide, rfl, rfl, rfl, rfl, isBoundedKernel_constUnitRKHS, hact, hdist, horb_card,
    ht_ball, ht_inv, hopt, hψV_meas, hdens, hf_mem, hint, ?_⟩
  rw [hint_val, hsqrt]; norm_num

private instance instMulActionSwapProd :
    MulAction (Multiplicative (ZMod 2)) (ℝ × ℝ) where
  smul g z := if Multiplicative.toAdd g = 0 then z else (z.2, z.1)
  one_smul z := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then z else (z.2, z.1)) = z
    simp
  mul_smul g₁ g₂ z := by
    rcases z with ⟨z₁, z₂⟩
    change (if Multiplicative.toAdd (g₁ * g₂) = 0 then (z₁, z₂) else (z₂, z₁)) =
      if Multiplicative.toAdd g₁ = 0 then
        (if Multiplicative.toAdd g₂ = 0 then (z₁, z₂) else (z₂, z₁))
      else
        ((if Multiplicative.toAdd g₂ = 0 then (z₁, z₂) else (z₂, z₁)).2,
         (if Multiplicative.toAdd g₂ = 0 then (z₁, z₂) else (z₂, z₁)).1)
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
    rcases h2 (Multiplicative.toAdd g₂) with h₂ | h₂ <;>
    simp [toAdd_mul, h₁, h₂, show (1 : ZMod 2) + 1 = 0 by decide,
      show (1 : ZMod 2) ≠ 0 by decide]

/-- Joint non-vacuity witness verifying that all hypotheses of
`rkhsCSymmpi_near_conditional_coverage` hold simultaneously on an independent continuous-density
product model (`Z = ℝ × ℝ`, `P = ν × ν`, `G = C₂`, `ConstUnitRKHS`). -/
theorem exists_rkhsCSymmpi_nonvacuous_witness :
    ∃ (G Z O Ztilde H : Type) (_ : Group G) (_ : MulAction G Z) (_ : Fintype G)
      (_ : MeasurableSpace Z) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H O ℝ) (P : Measure Z) (_ : IsProbabilityMeasure P)
      (m : ℕ) (obs : Z → O) (V : Z → Ztilde) (ψ : Ztilde → ℝ) (g_rep : Fin m → G) (e : Fin m)
      (κ M b_ψ α : ℝ) (t_hat : Z → H) (f : H),
      0 < m ∧ IsBoundedKernel H κ ∧ 0 ≤ M ∧ 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ b_ψ ∧
      (∀ i : Fin m, Measurable (fun z : Z ↦ g_rep i • z)) ∧
      IsDistInvariant (fun (g : G) (z : Z) ↦ g • z) P ∧
      (∀ z : Z, t_hat z ∈ rkhsBall H M) ∧
      (∀ (i : Fin m) (z : Z), t_hat (g_rep i • z) = t_hat z) ∧
      (∀ (z : Z) (t : H),
        (∑ i : Fin m, (1 / (m : ℝ)) *
          pinballLoss α ((t_hat z) (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
            rkhsPenalty (1 / Real.sqrt (m : ℝ)) (t_hat z) ≤
        (∑ i : Fin m, (1 / (m : ℝ)) *
          pinballLoss α (t (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
            rkhsPenalty (1 / Real.sqrt (m : ℝ)) t) ∧
      Measurable (fun z : Z ↦
        (rkhsLooThreshold H obs V ψ g_rep α (1 / Real.sqrt (m : ℝ)) e z) (obs z)) ∧
      Measurable (fun z : Z ↦ ψ (V z)) ∧
      (∀ᵐ x ∂(P.map (fun z : Z ↦
          (rkhsLooThreshold H obs V ψ g_rep α (1 / Real.sqrt (m : ℝ)) e z) (obs z))),
        ∀ s : Set ℝ, MeasurableSet s →
          ProbabilityTheory.condDistrib (fun z : Z ↦ ψ (V z))
            (fun z : Z ↦
              (rkhsLooThreshold H obs V ψ g_rep α (1 / Real.sqrt (m : ℝ)) e z) (obs z)) P x s ≤
            ENNReal.ofReal b_ψ * volume s) ∧
      f ∈ rkhsBall H M ∧
      Integrable (fun z : Z ↦ f (obs z) *
        (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α))) P ∧
      |∫ z, f (obs z) * (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - α)) ∂P| ≤
        (2 * M ^ 2 + b_ψ * κ ^ 3 * M) / Real.sqrt (m : ℝ) := by
  let ν : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 2)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, one_div]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let P : Measure (ℝ × ℝ) := ν.prod ν
  let obs : ℝ × ℝ → Unit := fun _ ↦ ()
  let V : ℝ × ℝ → ℝ × ℝ := id
  let ψ₁ : ℝ → ℝ := fun u ↦ max 0 (min 2 u)
  let ψ : ℝ × ℝ → ℝ := fun z ↦ ψ₁ z.1
  let g_rep : Fin 2 → Multiplicative (ZMod 2) := fun i ↦ Multiplicative.ofAdd (i : ZMod 2)
  let lam : ℝ := 1 / Real.sqrt (2 : ℝ)
  let t_hat : ℝ × ℝ → ConstUnitRKHS := fun z ↦
    mkConstUnit (min (min (ψ₁ z.1) (ψ₁ z.2)) (1 / (2 * Real.sqrt 2)))
  let f : ConstUnitRKHS := mkConstUnit 2
  have hψ₁_mem : ∀ u : ℝ, ψ₁ u ∈ Set.Icc (0 : ℝ) 2 := fun u ↦
    ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 2 _)⟩
  have hsqrt_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hlam_pos : 0 < lam := div_pos one_pos hsqrt_pos
  have hg0 : ∀ z : ℝ × ℝ, g_rep 0 • z = z := fun z ↦ by
    change (if (0 : ZMod 2) = 0 then z else (z.2, z.1)) = z; simp
  have hg1 : ∀ z : ℝ × ℝ, g_rep 1 • z = (z.2, z.1) := fun z ↦ by
    change (if (1 : ZMod 2) = 0 then z else (z.2, z.1)) = (z.2, z.1)
    simp [show (1 : ZMod 2) ≠ 0 by decide]
  have hact : ∀ i : Fin 2, Measurable (fun z : ℝ × ℝ ↦ g_rep i • z) := fun i ↦ by
    fin_cases i
    · change Measurable fun z : ℝ × ℝ ↦ g_rep 0 • z
      simp_rw [hg0]; exact measurable_id
    · change Measurable fun z : ℝ × ℝ ↦ g_rep 1 • z
      simp_rw [hg1]; exact measurable_snd.prodMk measurable_fst
  have hdist : IsDistInvariant (fun (g : Multiplicative (ZMod 2)) (z : ℝ × ℝ) ↦ g • z) P :=
    (isDistInvariant_def _ P).mpr fun g ↦ by
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 (Multiplicative.toAdd g) with hg | hg
      · have hid : (fun z : ℝ × ℝ ↦ g • z) = id := funext fun z ↦ by
          change (if Multiplicative.toAdd g = 0 then z else (z.2, z.1)) = z; simp [hg]
        rw [hid, Measure.map_id]
      · have hsw : (fun z : ℝ × ℝ ↦ g • z) = Prod.swap := funext fun z ↦ by
          change (if Multiplicative.toAdd g = 0 then z else (z.2, z.1)) = (z.2, z.1)
          simp [hg, show (1 : ZMod 2) ≠ 0 by decide]
        rw [hsw, Measure.prod_swap]
  have ht_ball : ∀ z : ℝ × ℝ, t_hat z ∈ rkhsBall ConstUnitRKHS 2 := fun z ↦ by
    rw [mem_rkhsBall_iff]; change |min (min (ψ₁ z.1) (ψ₁ z.2)) (1 / (2 * Real.sqrt 2))| ≤ 2
    rw [abs_of_nonneg (le_min (le_min (hψ₁_mem z.1).1 (hψ₁_mem z.2).1) (by positivity))]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (hψ₁_mem z.1).2)
  have ht_inv : ∀ (i : Fin 2) (z : ℝ × ℝ), t_hat (g_rep i • z) = t_hat z := fun i z ↦ by
    fin_cases i
    · simp [hg0]
    · change mkConstUnit (min (min (ψ₁ (g_rep 1 • z).1) (ψ₁ (g_rep 1 • z).2))
          (1 / (2 * Real.sqrt 2))) =
        mkConstUnit (min (min (ψ₁ z.1) (ψ₁ z.2)) (1 / (2 * Real.sqrt 2)))
      rw [hg1, min_comm (ψ₁ z.2) (ψ₁ z.1)]
  have hopt_two : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ),
      let t₀ := min (min a b) (1 / (2 * Real.sqrt 2))
      (1 / 2 : ℝ) * pinballLoss (1 / 2) t₀ a + (1 / 2 : ℝ) * pinballLoss (1 / 2) t₀ b +
          lam * t₀ ^ 2 ≤
        (1 / 2 : ℝ) * pinballLoss (1 / 2) t a + (1 / 2 : ℝ) * pinballLoss (1 / 2) t b +
          lam * t ^ 2 := by
    intro a b ha hb t t₀
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    by_cases hc : 1 / (2 * Real.sqrt 2) ≤ min a b
    · have ht0 : t₀ = 1 / (2 * Real.sqrt 2) := min_eq_right hc
      have hca : t₀ ≤ a := ht0.symm ▸ hc.trans (min_le_left a b)
      have hcb : t₀ ≤ b := ht0.symm ▸ hc.trans (min_le_right a b)
      have hpa := mul_sub_le_pinballLoss (α := 1 / 2) (lam := 1 / 2) ⟨by norm_num, by norm_num⟩ t a
      have hpb := mul_sub_le_pinballLoss (α := 1 / 2) (lam := 1 / 2) ⟨by norm_num, by norm_num⟩ t b
      rw [pinballLoss_eq_of_le _ _ _ hca, pinballLoss_eq_of_le _ _ _ hcb]
      have hid : lam * (t - t₀) ^ 2 = (1 / 2 : ℝ) * (t₀ - t) + lam * (t ^ 2 - t₀ ^ 2) := by
        have hlam_t0 : 2 * lam * t₀ = 1 / 2 := by
          dsimp [lam]; rw [ht0]; field_simp [hsqrt_pos.ne']; linarith [hsq2]
        calc lam * (t - t₀) ^ 2
            = 2 * lam * t₀ * (t₀ - t) + lam * (t ^ 2 - t₀ ^ 2) := by ring
          _ = (1 / 2 : ℝ) * (t₀ - t) + lam * (t ^ 2 - t₀ ^ 2) := by rw [hlam_t0]
      nlinarith [mul_nonneg hlam_pos.le (sq_nonneg (t - t₀))]
    · push Not at hc
      have ht0_u : t₀ = min a b := min_eq_left hc.le
      have hmin_le : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x < 1 / (2 * Real.sqrt 2) →
          (1 / 2 : ℝ) * pinballLoss (1 / 2) x x + (1 / 2 : ℝ) * pinballLoss (1 / 2) x y +
            lam * x ^ 2 ≤
          (1 / 2 : ℝ) * pinballLoss (1 / 2) t x + (1 / 2 : ℝ) * pinballLoss (1 / 2) t y +
            lam * t ^ 2 := by
        intro x y hx hxy hxc
        have hlam_x : 2 * Real.sqrt 2 * x - 1 / 2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 - 1 / 2) := by
          refine ⟨by nlinarith, ?_⟩
          have h1 : 2 * Real.sqrt 2 * x ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hxc.le (by positivity : 0 ≤ 2 * Real.sqrt 2)
            rwa [mul_div_cancel₀ _ (by positivity : 2 * Real.sqrt 2 ≠ 0)] at this
          linarith
        have hpx := mul_sub_le_pinballLoss hlam_x t x
        have hpy := mul_sub_le_pinballLoss (α := 1 / 2) (lam := 1 / 2)
          ⟨by norm_num, by norm_num⟩ t y
        rw [pinballLoss_self, pinballLoss_eq_of_le _ _ _ hxy]
        have hid : lam * (t - x) ^ 2 =
            (1 / 2 : ℝ) * ((2 * Real.sqrt 2 * x - 1 / 2) * (x - t) + (1 / 2) * (y - t) -
              (1 - 1 / 2) * (y - x)) + lam * (t ^ 2 - x ^ 2) := by
          have hlam_rel : 2 * lam = Real.sqrt 2 := by
            dsimp [lam]; field_simp [hsqrt_pos.ne']; linarith [hsq2]
          calc lam * (t - x) ^ 2
              = 2 * lam * x * (x - t) + lam * (t ^ 2 - x ^ 2) := by ring
            _ = Real.sqrt 2 * x * (x - t) + lam * (t ^ 2 - x ^ 2) := by rw [hlam_rel]
            _ = (1 / 2 : ℝ) * ((2 * Real.sqrt 2 * x - 1 / 2) * (x - t) + (1 / 2) * (y - t) -
                  (1 - 1 / 2) * (y - x)) + lam * (t ^ 2 - x ^ 2) := by ring
        nlinarith [mul_nonneg hlam_pos.le (sq_nonneg (t - x))]
      rcases le_total a b with hab | hba
      · have hx : t₀ = a := ht0_u.trans (min_eq_left hab)
        rw [hx]; exact hmin_le a b ha hab (by simpa [min_eq_left hab] using hc)
      · have hx : t₀ = b := ht0_u.trans (min_eq_right hba)
        rw [hx]
        have := hmin_le b a hb hba (by simpa [min_eq_right hba] using hc)
        linarith
  have hopt : ∀ (z : ℝ × ℝ) (t : ConstUnitRKHS),
      (∑ i : Fin 2, (1 / (2 : ℝ)) *
        pinballLoss (1 / 2) ((t_hat z) (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty lam (t_hat z) ≤
      (∑ i : Fin 2, (1 / (2 : ℝ)) *
        pinballLoss (1 / 2) (t (obs (g_rep i • z))) (ψ (V (g_rep i • z)))) +
          rkhsPenalty lam t := fun z t ↦ by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hg0, hg1, rkhsPenalty_def, rkhsPenalty_def,
      constUnitRKHS_norm_sq, constUnitRKHS_norm_sq]
    simp only [constUnitRKHS_apply, t_hat, constUnitVal_mkConstUnit]
    exact hopt_two (ψ₁ z.1) (ψ₁ z.2) (hψ₁_mem z.1).1 (hψ₁_mem z.2).1 (constUnitVal t)
  let φ : ℝ → ℝ := fun y ↦ min (ψ₁ y) (1 / (4 * Real.sqrt 2))
  have hX_eq : (fun z : ℝ × ℝ ↦
      (rkhsLooThreshold ConstUnitRKHS obs V ψ g_rep (1 / 2) lam 0 z) (obs z)) =
      fun z : ℝ × ℝ ↦ φ z.2 := by
    ext z
    rw [rkhsLooThreshold_apply, constUnitRKHS_apply]
    symm
    have heq := rkhsLooEstimator_eq_of_isMin (H := ConstUnitRKHS) (α := 1 / 2) (lam := lam)
      (by norm_num) (by norm_num) hlam_pos (fun i ↦ obs (g_rep i • z))
      (fun i ↦ ψ (V (g_rep i • z))) 0 (u := mkConstUnit (φ z.2)) fun t ↦ ?_
    · exact congrArg constUnitVal heq
    · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [herase, Finset.sum_singleton, Finset.sum_singleton, hg1, rkhsPenalty_def, rkhsPenalty_def,
        constUnitRKHS_norm_sq, constUnitRKHS_norm_sq]
      simp only [constUnitRKHS_apply, constUnitVal_mkConstUnit]
      change (1 / 2 : ℝ) * pinballLoss (1 / 2) (φ z.2) (ψ₁ z.2) + lam * (φ z.2) ^ 2 ≤
        (1 / 2 : ℝ) * pinballLoss (1 / 2) (constUnitVal t) (ψ₁ z.2) + lam * (constUnitVal t) ^ 2
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      by_cases hc : 1 / (4 * Real.sqrt 2) ≤ ψ₁ z.2
      · have hφ : φ z.2 = 1 / (4 * Real.sqrt 2) := min_eq_right hc
        have hps := mul_sub_le_pinballLoss (α := 1 / 2) (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
          (constUnitVal t) (ψ₁ z.2)
        rw [pinballLoss_eq_of_le _ _ _ (hφ.symm ▸ hc)]
        have hid : lam * (constUnitVal t - φ z.2) ^ 2 =
            (1 / 2 : ℝ) * ((1 / 2) * ((ψ₁ z.2) - constUnitVal t) -
              (1 - 1 / 2) * ((ψ₁ z.2) - φ z.2)) + lam * ((constUnitVal t) ^ 2 - (φ z.2) ^ 2) := by
          have hlam_φ : 2 * lam * φ z.2 = 1 / 4 := by
            dsimp [lam]; rw [hφ]; field_simp [hsqrt_pos.ne']; linarith [hsq2]
          calc lam * (constUnitVal t - φ z.2) ^ 2
              = 2 * lam * φ z.2 * (φ z.2 - constUnitVal t) +
                  lam * ((constUnitVal t) ^ 2 - (φ z.2) ^ 2) := by ring
            _ = (1 / 4 : ℝ) * (φ z.2 - constUnitVal t) +
                  lam * ((constUnitVal t) ^ 2 - (φ z.2) ^ 2) := by rw [hlam_φ]
            _ = (1 / 2 : ℝ) * ((1 / 2) * ((ψ₁ z.2) - constUnitVal t) -
                  (1 - 1 / 2) * ((ψ₁ z.2) - φ z.2)) +
                  lam * ((constUnitVal t) ^ 2 - (φ z.2) ^ 2) := by ring
        nlinarith [mul_nonneg hlam_pos.le (sq_nonneg (constUnitVal t - φ z.2))]
      · push Not at hc
        have hφ : φ z.2 = ψ₁ z.2 := min_eq_left hc.le
        have hlam_s : 2 * Real.sqrt 2 * ψ₁ z.2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 - 1 / 2) := by
          have hnonneg : 0 ≤ 2 * Real.sqrt 2 * ψ₁ z.2 :=
            mul_nonneg (by positivity) (hψ₁_mem z.2).1
          refine ⟨by linarith, ?_⟩
          have h1 : 2 * Real.sqrt 2 * ψ₁ z.2 ≤ 1 / 2 := by
            have := mul_le_mul_of_nonneg_left hc.le (by positivity : 0 ≤ 2 * Real.sqrt 2)
            have heq : 2 * Real.sqrt 2 * (1 / (4 * Real.sqrt 2)) = 1 / 2 := by
              field_simp [hsqrt_pos.ne']; norm_num
            linarith
          linarith
        have hps := mul_sub_le_pinballLoss hlam_s (constUnitVal t) (ψ₁ z.2)
        rw [hφ, pinballLoss_self]
        have hid : lam * (constUnitVal t - ψ₁ z.2) ^ 2 =
            (1 / 2 : ℝ) * ((2 * Real.sqrt 2 * ψ₁ z.2) * (ψ₁ z.2 - constUnitVal t)) +
              lam * ((constUnitVal t) ^ 2 - (ψ₁ z.2) ^ 2) := by
          have hlam_rel : 2 * lam = Real.sqrt 2 := by
            dsimp [lam]; field_simp [hsqrt_pos.ne']; linarith [hsq2]
          calc lam * (constUnitVal t - ψ₁ z.2) ^ 2
              = 2 * lam * ψ₁ z.2 * (ψ₁ z.2 - constUnitVal t) +
                  lam * ((constUnitVal t) ^ 2 - (ψ₁ z.2) ^ 2) := by ring
            _ = Real.sqrt 2 * ψ₁ z.2 * (ψ₁ z.2 - constUnitVal t) +
                  lam * ((constUnitVal t) ^ 2 - (ψ₁ z.2) ^ 2) := by rw [hlam_rel]
            _ = (1 / 2 : ℝ) * ((2 * Real.sqrt 2 * ψ₁ z.2) * (ψ₁ z.2 - constUnitVal t)) +
                  lam * ((constUnitVal t) ^ 2 - (ψ₁ z.2) ^ 2) := by ring
        nlinarith [mul_nonneg hlam_pos.le (sq_nonneg (constUnitVal t - ψ₁ z.2))]
  have hψ₁_meas : Measurable ψ₁ :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  have hφ_meas : Measurable φ := (hψ₁_meas.min measurable_const)
  have hX_meas : Measurable (fun z : ℝ × ℝ ↦
      (rkhsLooThreshold ConstUnitRKHS obs V ψ g_rep (1 / 2) lam 0 z) (obs z)) := by
    rw [hX_eq]; exact hφ_meas.comp measurable_snd
  have hψV_meas : Measurable (fun z : ℝ × ℝ ↦ ψ (V z)) := hψ₁_meas.comp measurable_fst
  have hν_map_ψ₁ : ν.map ψ₁ = ν := by
    have hae : ψ₁ =ᵐ[ν] id := by
      have hae_vol : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) 2), ψ₁ u = u := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        dsimp [ψ₁]; rw [min_eq_right hu.2, max_eq_right hu.1]
      change ∀ᵐ a ∂ν, ψ₁ a = a
      rw [ae_iff]
      change ((1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) 2)) {a | ψ₁ a ≠ a} = 0
      rw [smul_apply, smul_eq_mul, ae_iff.mp hae_vol, mul_zero]
    rw [Measure.map_congr hae, Measure.map_id]
  have hcond : ∀ᵐ x ∂(P.map (fun z : ℝ × ℝ ↦
        (rkhsLooThreshold ConstUnitRKHS obs V ψ g_rep (1 / 2) lam 0 z) (obs z))),
      ∀ s : Set ℝ, MeasurableSet s →
        ProbabilityTheory.condDistrib (fun z : ℝ × ℝ ↦ ψ (V z))
          (fun z : ℝ × ℝ ↦
            (rkhsLooThreshold ConstUnitRKHS obs V ψ g_rep (1 / 2) lam 0 z) (obs z)) P x s ≤
          ENNReal.ofReal (1 / 2) * volume s := by
    have hmap_pair : P.map (fun z : ℝ × ℝ ↦ (φ z.2, ψ₁ z.1)) =
        P.map (fun z : ℝ × ℝ ↦ φ z.2) ⊗ₘ Kernel.const ℝ ν := by
      have h1 : (fun z : ℝ × ℝ ↦ (φ z.2, ψ₁ z.1)) = Prod.map φ ψ₁ ∘ Prod.swap := rfl
      have h2 : P.map (fun z : ℝ × ℝ ↦ φ z.2) = ν.map φ := by
        rw [show (fun z : ℝ × ℝ ↦ φ z.2) = φ ∘ Prod.snd from rfl,
          ← Measure.map_map hφ_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
      rw [h1, ← Measure.map_map (hφ_meas.prodMap hψ₁_meas) measurable_swap,
        show P.map Prod.swap = P from Measure.prod_swap,
        ← Measure.map_prod_map ν ν hφ_meas hψ₁_meas, hν_map_ψ₁, h2, Measure.compProd_const]
    have hcd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := P)
      (hφ_meas.comp measurable_snd) hψV_meas hmap_pair
    rw [hX_eq]
    have hX_comp : (fun z : ℝ × ℝ ↦ φ z.2) = φ ∘ Prod.snd := rfl
    rw [hX_comp]
    filter_upwards [hcd] with x hx s hs
    rw [hx, Kernel.const_apply]
    calc ν s = (1 / 2 : ℝ≥0∞) * (volume.restrict (Set.Icc (0 : ℝ) 2)) s := rfl
      _ ≤ (1 / 2 : ℝ≥0∞) * volume s :=
          mul_le_mul_of_nonneg_left (Measure.restrict_le_self _) (by positivity)
      _ = ENNReal.ofReal (1 / 2) * volume s := by
          rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
  have hf_mem : f ∈ rkhsBall ConstUnitRKHS 2 := by
    rw [mem_rkhsBall_iff]; change ‖(2 : ℝ)‖ ≤ 2; norm_num
  have ht_hat_meas : Measurable (fun z : ℝ × ℝ ↦ (t_hat z) (obs z)) := by
    simp only [t_hat, mkConstUnit_apply]
    exact ((hψ₁_meas.comp measurable_fst).min (hψ₁_meas.comp measurable_snd)).min measurable_const
  have hcov_meas : MeasurableSet (covSet obs (rkhsCSymmpiSet obs V ψ t_hat)) := by
    have heq : covSet obs (rkhsCSymmpiSet obs V ψ t_hat) =
        {z : ℝ × ℝ | ψ (V z) ≤ (t_hat z) (obs z)} := by
      ext z; exact mem_covSet_rkhsCSymmpiSet_iff
    rw [heq]; exact measurableSet_le hψV_meas ht_hat_meas
  have hint : Integrable (fun z : ℝ × ℝ ↦ f (obs z) *
      (covIndicator obs (rkhsCSymmpiSet obs V ψ t_hat) z - (1 - 1 / 2))) P := by
    have hf_val : ∀ z : ℝ × ℝ, f (obs z) = 2 := fun _ ↦ rfl
    simp_rw [covIndicator_apply, hf_val]
    exact (((integrable_const (1 : ℝ)).indicator hcov_meas).sub (integrable_const _)).const_mul _
  exact ⟨Multiplicative (ZMod 2), ℝ × ℝ, Unit, ℝ × ℝ, ConstUnitRKHS,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, P, inferInstance, 2, obs, V, ψ, g_rep, 0, 1, 2, 1 / 2, 1 / 2,
    t_hat, f, by decide, isBoundedKernel_constUnitRKHS, by norm_num, by norm_num, by norm_num,
    by norm_num, hact, hdist, ht_ball, ht_inv, hopt, hX_meas, hψV_meas, hcond, hf_mem, hint,
    rkhsCSymmpi_near_conditional_coverage P (by decide) obs V ψ g_rep 0
      isBoundedKernel_constUnitRKHS (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hact hdist t_hat ht_ball ht_inv hopt hX_meas hψV_meas hcond hf_mem hint⟩

end Papers.arxiv_2605_17934
