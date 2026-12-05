module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606 (v1), https://arxiv.org/abs/2608.05606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.CoupledOperators

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Energy Balance, Uniform A Priori Energy Bound, and Weak-Solution Uniqueness Reduction

Formalizes the energy identity for variation-of-constants solutions, the uniform horizon-independent
a priori energy and state bound, and the uniqueness reduction from `WeakSolution` to
`CoupledVoCSolution` from Section 5 of `paper_weak.tex`
(`arXiv:2608.05606`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `coupledVoCSolution_energy_balance`: exact electromagnetic--mechanical energy balance on `[0, t]`
  for any `CoupledVoCSolution`.
* `exists_coupledVoCSolution_apriori_bound`: existence of a uniform brake-dependent constant `C > 0`
  bounding `‖B(t)‖_{X_B}^2 + |L(t)|^2` in terms of initial data and input norms on `[0, δ]`.
* `weakSolution_unique_of_voc_unique`: uniqueness of all components of `WeakSolution` from equality
  of their associated `CoupledVoCSolution` trajectories.

Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

/-! ### 1. Energy Balance for Coupled Variation-of-Constants Solutions -/

section VoCEnergyBalance

/-- Exact electromagnetic--mechanical energy balance on $[0, t]$ for any
`CoupledVoCSolution` on $[0, \delta]$. -/
theorem coupledVoCSolution_energy_balance {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {δ : ℝ} {hδ : 0 < δ} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : CoupledVoCSolution b inp hδ B₀ L₀) (t : Set.Icc 0 δ) :
    totalEnergy b (sol.magCont t) (sol.angMom t) +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        (‖FiniteDissipationSpace.currentL b (sol.magVal τ)‖ ^ 2 +
         ‖FiniteDissipationSpace.bdryFieldL b (sol.magVal τ)‖ ^ 2)) =
    totalEnergy b B₀ L₀ +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
            (windingApplyL b (inp.coilCurrent τ)),
          lpRestrictL b.geom.electromagnet_subset_conducting
            (FiniteDissipationSpace.currentL b (sol.magVal τ))⟫_ℝ) +
      (∫ τ in (0 : ℝ)..(t : ℝ),
        b.inertia⁻¹ * sol.angMom (Set.projIcc 0 δ hδ.le τ) * inp.externalTorque τ) := by
  let w := voc_to_weakSolution sol
  obtain ⟨hval, hmag, hang, -, -⟩ := voc_to_weakSolution_components sol
  have he := energy_balance_weak_solution w t
  dsimp only [w] at he
  rw [hval, hmag, hang] at he
  exact he

end VoCEnergyBalance

/-! ### 2. Uniform A Priori Energy and State Bound -/

section UniformAPrioriBound

private def emCouplingConst {m : ℕ} (b : EddyCurrentBrake m) : ℝ :=
  ‖lpMulMatrixL
      b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp‖ *
    ‖windingApplyL b‖ + 1

private lemma emCouplingConst_pos {m : ℕ} (b : EddyCurrentBrake m) :
    0 < emCouplingConst b := by
  unfold emCouplingConst; positivity

private lemma em_forcing_inner_bound {m : ℕ} (b : EddyCurrentBrake m)
    (ι : EuclideanSpace ℝ (Fin m)) (v : FiniteDissipationSpace b) :
    ⟪lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
        (windingApplyL b ι),
      lpRestrictL b.geom.electromagnet_subset_conducting
        (FiniteDissipationSpace.currentL b v)⟫_ℝ ≤
      (1 / 2) * ‖FiniteDissipationSpace.currentL b v‖ ^ 2 +
        (emCouplingConst b ^ 2 / 2) * ‖ι‖ ^ 2 := by
  let M := lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
  let q := FiniteDissipationSpace.currentL b v
  have h1 : ⟪M (windingApplyL b ι),
      lpRestrictL b.geom.electromagnet_subset_conducting q⟫_ℝ ≤
      ‖M (windingApplyL b ι)‖ *
        ‖lpRestrictL b.geom.electromagnet_subset_conducting q‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hM : ‖M (windingApplyL b ι)‖ ≤ emCouplingConst b * ‖ι‖ := by
    calc ‖M (windingApplyL b ι)‖
        ≤ ‖M‖ * ‖windingApplyL b ι‖ := M.le_opNorm _
      _ ≤ ‖M‖ * (‖windingApplyL b‖ * ‖ι‖) :=
          mul_le_mul_of_nonneg_left ((windingApplyL b).le_opNorm ι) (norm_nonneg M)
      _ = (‖M‖ * ‖windingApplyL b‖) * ‖ι‖ := by ring
      _ ≤ emCouplingConst b * ‖ι‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [emCouplingConst, M]; linarith) (norm_nonneg ι)
  have hq : ‖lpRestrictL b.geom.electromagnet_subset_conducting q‖ ≤ ‖q‖ :=
    norm_lpRestrictL_le _ _
  have hprod : ‖M (windingApplyL b ι)‖ *
      ‖lpRestrictL b.geom.electromagnet_subset_conducting q‖ ≤
      (emCouplingConst b * ‖ι‖) * ‖q‖ :=
    mul_le_mul hM hq (norm_nonneg _) (mul_nonneg (emCouplingConst_pos b).le (norm_nonneg ι))
  have hyoung : (emCouplingConst b * ‖ι‖) * ‖q‖ ≤
      (1 / 2) * ‖q‖ ^ 2 + (emCouplingConst b ^ 2 / 2) * ‖ι‖ ^ 2 := by
    nlinarith [sq_nonneg (emCouplingConst b * ‖ι‖ - ‖q‖)]
  linarith

private lemma intervalIntegral_coilCurrent_norm_sq_le {m : ℕ} (inp : BrakeInputs m)
    {δ : ℝ} (hδ : 0 < δ) (t : Set.Icc 0 δ) :
    (∫ τ in (0 : ℝ)..(t : ℝ), ‖inp.coilCurrent τ‖ ^ 2) ≤
      ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 δ)
  let fLp := (inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent
  have hLp_eq : ‖fLp‖ ^ 2 = ∫ τ, ‖inp.coilCurrent τ‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(inp.coilCurrent_locL2 δ hδ).coeFn_toLp] with τ hτ
    change ⟪fLp τ, fLp τ⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq, hτ]
  have hint : IntegrableOn (fun τ ↦ ‖inp.coilCurrent τ‖ ^ 2) (Set.Ioo 0 δ) volume :=
    (inp.coilCurrent_locL2 δ hδ).norm.integrable_sq
  rw [hLp_eq, intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_set hint
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ h ↦ Set.Ioo_subset_Ioo_right t.2.2 h)

private lemma totalEnergy_nonneg {m : ℕ} (b : EddyCurrentBrake m)
    (B : MagneticEnergySpace b) (L : ℝ) :
    0 ≤ totalEnergy b B L := by
  rw [totalEnergy_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖B‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / (2 * b.inertia)) * L ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two b.inertia_pos.le)) (sq_nonneg L)
  linarith

private lemma inertia_inv_abs_angMom_le_sqrt_totalEnergy {m : ℕ} (b : EddyCurrentBrake m)
    (B : MagneticEnergySpace b) (L : ℝ) :
    b.inertia⁻¹ * |L| ≤
      (b.inertia⁻¹ * Real.sqrt (2 * b.inertia)) * Real.sqrt (totalEnergy b B L) := by
  have hI : 0 < b.inertia := b.inertia_pos
  have h2I : 0 < 2 * b.inertia := by linarith
  have hL2 : L ^ 2 ≤ (2 * b.inertia) * totalEnergy b B L := by
    rw [totalEnergy_def]
    have hB : 0 ≤ (1 / 2 : ℝ) * ‖B‖ ^ 2 := by positivity
    have hmul : (2 * b.inertia) * ((1 / (2 * b.inertia)) * L ^ 2) = L ^ 2 := by
      field_simp [hI.ne']
    nlinarith
  have hsqrt : |L| ≤ Real.sqrt (2 * b.inertia) * Real.sqrt (totalEnergy b B L) := by
    rw [← Real.sqrt_sq_eq_abs L, ← Real.sqrt_mul h2I.le]
    exact Real.sqrt_le_sqrt hL2
  calc b.inertia⁻¹ * |L|
      ≤ b.inertia⁻¹ * (Real.sqrt (2 * b.inertia) * Real.sqrt (totalEnergy b B L)) :=
        mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr hI.le)
    _ = (b.inertia⁻¹ * Real.sqrt (2 * b.inertia)) * Real.sqrt (totalEnergy b B L) := by ring

private lemma integrable_inner_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun τ ↦ ⟪f τ, g τ⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun τ ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f τ) (g τ))

private lemma coupledVoCSolution_totalEnergy_le {m : ℕ} {b : EddyCurrentBrake m}
    {inp : BrakeInputs m} {δ : ℝ} {hδ : 0 < δ} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (sol : CoupledVoCSolution b inp hδ B₀ L₀) (t : Set.Icc 0 δ) :
    totalEnergy b (sol.magCont t) (sol.angMom t) ≤
      2 * (totalEnergy b B₀ L₀ +
        (emCouplingConst b ^ 2 / 2) * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2) +
      ((b.inertia⁻¹ * Real.sqrt (2 * b.inertia)) *
        ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ^ 2 := by
  let eFun : Set.Icc 0 δ → ℝ := fun s ↦ Real.sqrt (totalEnergy b (sol.magCont s) (sol.angMom s))
  have heFun_cont : Continuous eFun := by
    have h_eq : eFun = fun s ↦
        Real.sqrt ((1 / 2) * ‖sol.magCont s‖ ^ 2 + (1 / (2 * b.inertia)) * sol.angMom s ^ 2) :=
      funext fun s ↦ by dsimp only [eFun]; rw [totalEnergy_def]
    rw [h_eq]
    exact ((continuous_const.mul (sol.magCont.continuous.norm.pow 2)).add
      (continuous_const.mul (sol.angMom.continuous.pow 2))).sqrt
  have heFun_bdd : BddAbove (Set.range eFun) := (isCompact_range heFun_cont).bddAbove
  let Y : ℝ := sSup (Set.range eFun)
  let s₀ : Set.Icc 0 δ := ⟨0, left_mem_Icc.mpr hδ.le⟩
  have hY_nonneg : 0 ≤ Y :=
    (Real.sqrt_nonneg _).trans (le_csSup heFun_bdd ⟨s₀, rfl⟩)
  let c_χ : ℝ := emCouplingConst b
  let κ : ℝ := b.inertia⁻¹ * Real.sqrt (2 * b.inertia)
  have hκ_nonneg : 0 ≤ κ := mul_nonneg (inv_nonneg.mpr b.inertia_pos.le) (Real.sqrt_nonneg _)
  let a : ℝ := totalEnergy b B₀ L₀ +
    (c_χ ^ 2 / 2) * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2
  let β : ℝ := κ * ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|
  have ha_nonneg : 0 ≤ a := by
    have h1 := totalEnergy_nonneg b B₀ L₀
    have h2 : 0 ≤ (c_χ ^ 2 / 2) * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2 := by
      positivity
    exact add_nonneg h1 h2
  have hstep : ∀ s : Set.Icc 0 δ, totalEnergy b (sol.magCont s) (sol.angMom s) ≤ a + β * Y := by
    intro s
    let μ : Measure ℝ := volume.restrict (Set.Ioo 0 δ)
    let q : ℝ → L2On b.geom.conducting := fun τ ↦ FiniteDissipationSpace.currentL b (sol.magVal τ)
    let h : ℝ → b.WeightedTangentialL2 := fun τ ↦ FiniteDissipationSpace.bdryFieldL b (sol.magVal τ)
    let wEm : ℝ → L2On b.geom.electromagnet := fun τ ↦
      lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
        (windingApplyL b (inp.coilCurrent τ))
    let qEm : ℝ → L2On b.geom.electromagnet := fun τ ↦
      lpRestrictL b.geom.electromagnet_subset_conducting (q τ)
    have hq_memLp : MemLp q 2 μ :=
      (FiniteDissipationSpace.currentL b).comp_memLp' (Lp.memLp sol.magVal)
    have hh_memLp : MemLp h 2 μ :=
      (FiniteDissipationSpace.bdryFieldL b).comp_memLp' (Lp.memLp sol.magVal)
    have hwEm_memLp : MemLp wEm 2 μ :=
      ((lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
        ).comp (windingApplyL b)).comp_memLp' (inp.coilCurrent_locL2 δ hδ)
    have hqEm_memLp : MemLp qEm 2 μ :=
      (lpRestrictL b.geom.electromagnet_subset_conducting).comp_memLp' hq_memLp
    have toInt : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioo 0 δ) volume →
        IntervalIntegrable f volume 0 s.1 := fun hf ↦
      (intervalIntegrable_iff_integrableOn_Ioo_of_le s.2.1).mpr
        (hf.mono_set (Set.Ioo_subset_Ioo_right s.2.2))
    have hq_sq_int : IntervalIntegrable (fun τ ↦ ‖q τ‖ ^ 2) volume 0 s.1 :=
      toInt hq_memLp.norm.integrable_sq
    have hh_sq_int : IntervalIntegrable (fun τ ↦ ‖h τ‖ ^ 2) volume 0 s.1 :=
      toInt hh_memLp.norm.integrable_sq
    have hi_sq_int : IntervalIntegrable (fun τ ↦ ‖inp.coilCurrent τ‖ ^ 2) volume 0 s.1 :=
      toInt (inp.coilCurrent_locL2 δ hδ).norm.integrable_sq
    have hem_int : IntervalIntegrable (fun τ ↦ ⟪wEm τ, qEm τ⟫_ℝ) volume 0 s.1 :=
      toInt (integrable_inner_two hwEm_memLp hqEm_memLp)
    have hbal := coupledVoCSolution_energy_balance sol s
    have hdiss_split :
        (∫ τ in (0 : ℝ)..(s : ℝ), (‖q τ‖ ^ 2 + ‖h τ‖ ^ 2)) =
          (∫ τ in (0 : ℝ)..(s : ℝ), ‖q τ‖ ^ 2) + ∫ τ in (0 : ℝ)..(s : ℝ), ‖h τ‖ ^ 2 :=
      intervalIntegral.integral_add hq_sq_int hh_sq_int
    have hq_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..(s : ℝ), ‖q τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg s.2.1 fun _ _ ↦ sq_nonneg _
    have hh_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..(s : ℝ), ‖h τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg s.2.1 fun _ _ ↦ sq_nonneg _
    have hem_le : (∫ τ in (0 : ℝ)..(s : ℝ), ⟪wEm τ, qEm τ⟫_ℝ) ≤
        (1 / 2) * (∫ τ in (0 : ℝ)..(s : ℝ), ‖q τ‖ ^ 2) +
          (c_χ ^ 2 / 2) * ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2 := by
      have hmono := intervalIntegral.integral_mono_on s.2.1 hem_int
        ((hq_sq_int.const_mul (1 / 2)).add (hi_sq_int.const_mul (c_χ ^ 2 / 2)))
        fun τ _ ↦ em_forcing_inner_bound b (inp.coilCurrent τ) (sol.magVal τ)
      rw [intervalIntegral.integral_add (hq_sq_int.const_mul (1 / 2))
          (hi_sq_int.const_mul (c_χ ^ 2 / 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      have hi_bound := intervalIntegral_coilCurrent_norm_sq_le inp hδ s
      have hc2 : 0 ≤ c_χ ^ 2 / 2 := by positivity
      nlinarith
    have hL_cont : Continuous (fun τ : ℝ ↦ b.inertia⁻¹ * sol.angMom (Set.projIcc 0 δ hδ.le τ)) :=
      continuous_const.mul (sol.angMom.continuous.comp continuous_projIcc)
    obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont.continuousOn
    have hext_int : IntervalIntegrable
        (fun τ ↦ b.inertia⁻¹ * sol.angMom (Set.projIcc 0 δ hδ.le τ) * inp.externalTorque τ)
        volume 0 s.1 :=
      toInt <| (inp.externalTorque_locL1 δ hδ).bdd_mul hL_cont.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ hML τ ⟨hτ.1.le, hτ.2.le⟩)
    have habsM_int_δ : IntervalIntegrable (fun τ ↦ |inp.externalTorque τ|) volume 0 δ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr
        (inp.externalTorque_locL1 δ hδ).norm
    have habsM_int_s : IntervalIntegrable (fun τ ↦ |inp.externalTorque τ|) volume 0 s.1 :=
      toInt (inp.externalTorque_locL1 δ hδ).norm
    have hext_le : (∫ τ in (0 : ℝ)..(s : ℝ),
        b.inertia⁻¹ * sol.angMom (Set.projIcc 0 δ hδ.le τ) * inp.externalTorque τ) ≤ β * Y := by
      have hmono1 := intervalIntegral.integral_mono_on s.2.1 hext_int
        (habsM_int_s.const_mul (κ * Y))
        fun τ hτ ↦ by
          let sτ : Set.Icc 0 δ := ⟨τ, ⟨hτ.1, hτ.2.trans s.2.2⟩⟩
          have hproj : Set.projIcc 0 δ hδ.le τ = sτ := Set.projIcc_of_mem hδ.le sτ.2
          rw [hproj]
          have h1 : b.inertia⁻¹ * sol.angMom sτ * inp.externalTorque τ ≤
              |b.inertia⁻¹ * sol.angMom sτ * inp.externalTorque τ| := le_abs_self _
          have habs : |b.inertia⁻¹ * sol.angMom sτ * inp.externalTorque τ| =
              (b.inertia⁻¹ * |sol.angMom sτ|) * |inp.externalTorque τ| := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr b.inertia_pos)]
          have h2 : b.inertia⁻¹ * |sol.angMom sτ| ≤ κ * Y :=
            (inertia_inv_abs_angMom_le_sqrt_totalEnergy b (sol.magCont sτ) (sol.angMom sτ)).trans
              (mul_le_mul_of_nonneg_left (le_csSup heFun_bdd ⟨sτ, rfl⟩) hκ_nonneg)
          calc b.inertia⁻¹ * sol.angMom sτ * inp.externalTorque τ
              ≤ (b.inertia⁻¹ * |sol.angMom sτ|) * |inp.externalTorque τ| := h1.trans_eq habs
            _ ≤ (κ * Y) * |inp.externalTorque τ| :=
                mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hmono1
      have hmono2 : (∫ τ in (0 : ℝ)..(s : ℝ), |inp.externalTorque τ|) ≤
          ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| :=
        intervalIntegral.integral_mono_interval (le_refl 0) s.2.1 s.2.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) habsM_int_δ
      have hκY : 0 ≤ κ * Y := mul_nonneg hκ_nonneg hY_nonneg
      calc (∫ τ in (0 : ℝ)..(s : ℝ),
            b.inertia⁻¹ * sol.angMom (Set.projIcc 0 δ hδ.le τ) * inp.externalTorque τ)
          ≤ (κ * Y) * ∫ τ in (0 : ℝ)..(s : ℝ), |inp.externalTorque τ| := hmono1
        _ ≤ (κ * Y) * ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| :=
            mul_le_mul_of_nonneg_left hmono2 hκY
        _ = β * Y := by dsimp [β]; ring
    change totalEnergy b (sol.magCont s) (sol.angMom s) +
        (∫ τ in (0 : ℝ)..(s : ℝ), (‖q τ‖ ^ 2 + ‖h τ‖ ^ 2)) =
      totalEnergy b B₀ L₀ + (∫ τ in (0 : ℝ)..(s : ℝ), ⟪wEm τ, qEm τ⟫_ℝ) +
        (∫ τ in (0 : ℝ)..(s : ℝ),
          b.inertia⁻¹ * sol.angMom (Set.projIcc 0 δ hδ.le τ) * inp.externalTorque τ) at hbal
    dsimp only [a]
    linarith
  have habsM_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| :=
    intervalIntegral.integral_nonneg hδ.le fun _ _ ↦ abs_nonneg _
  have hβ_nonneg : 0 ≤ β := mul_nonneg hκ_nonneg habsM_nonneg
  have hrhs_nonneg : 0 ≤ a + β * Y := by nlinarith
  have hY_le : Y ≤ Real.sqrt (a + β * Y) :=
    csSup_le ⟨eFun s₀, s₀, rfl⟩ (by rintro _ ⟨s, rfl⟩; exact Real.sqrt_le_sqrt (hstep s))
  have hY_sq : Y ^ 2 ≤ a + β * Y :=
    (sq_le_sq₀ hY_nonneg (Real.sqrt_nonneg _)).mpr hY_le |>.trans_eq (Real.sq_sqrt hrhs_nonneg)
  have hquad : Y ^ 2 ≤ 2 * a + β ^ 2 := by
    nlinarith [sq_nonneg (Y - β)]
  have ht_le : totalEnergy b (sol.magCont t) (sol.angMom t) ≤ Y ^ 2 := by
    have h1 : eFun t ≤ Y := le_csSup heFun_bdd ⟨t, rfl⟩
    have h2 : eFun t ^ 2 ≤ Y ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hY_nonneg).mpr h1
    rwa [Real.sq_sqrt (totalEnergy_nonneg b (sol.magCont t) (sol.angMom t))] at h2
  exact ht_le.trans hquad

/-- Uniform horizon-independent a priori energy and state bound for `CoupledVoCSolution`
(`paper_weak.tex`, lines 3167–3276): there exists a constant `C > 0` depending only on `b`
bounding `‖B(t)‖_{X_B}^2 + |L(t)|^2` for all $t \in [0, \delta]$ and all $\delta > 0$. -/
theorem exists_coupledVoCSolution_apriori_bound {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ C > 0, ∀ (inp : BrakeInputs m) {δ : ℝ} (hδ : 0 < δ)
      (B₀ : MagneticEnergySpace b) (L₀ : ℝ)
      (sol : CoupledVoCSolution b inp hδ B₀ L₀) (t : Set.Icc 0 δ),
      ‖sol.magCont t‖ ^ 2 + |sol.angMom t| ^ 2 ≤
        C * (‖B₀‖ ^ 2 + |L₀| ^ 2 +
          ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2 +
          (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ^ 2) := by
  let c_χ : ℝ := emCouplingConst b
  let κ : ℝ := b.inertia⁻¹ * Real.sqrt (2 * b.inertia)
  let c_min : ℝ := min (1 / 2) (1 / (2 * b.inertia))
  have hc_min : 0 < c_min :=
    lt_min (by norm_num) (one_div_pos.mpr (mul_pos zero_lt_two b.inertia_pos))
  let c_max : ℝ := max (max 1 b.inertia⁻¹) (max (c_χ ^ 2) (κ ^ 2))
  have hc_max : 0 < c_max :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 b.inertia⁻¹).trans (le_max_left _ _))
  refine ⟨c_min⁻¹ * c_max, mul_pos (inv_pos.mpr hc_min) hc_max,
    fun inp {δ} hδ B₀ L₀ sol t ↦ ?_⟩
  let iNormSq : ℝ := ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2
  let mNormSq : ℝ := (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ^ 2
  have hE := coupledVoCSolution_totalEnergy_le sol t
  have hLHS : c_min * (‖sol.magCont t‖ ^ 2 + |sol.angMom t| ^ 2) ≤
      totalEnergy b (sol.magCont t) (sol.angMom t) := by
    rw [totalEnergy_def, sq_abs]
    have h1 : c_min ≤ 1 / 2 := min_le_left _ _
    have h2 : c_min ≤ 1 / (2 * b.inertia) := min_le_right _ _
    nlinarith [sq_nonneg ‖sol.magCont t‖, sq_nonneg (sol.angMom t)]
  have hRHS :
      2 * (totalEnergy b B₀ L₀ + (c_χ ^ 2 / 2) * iNormSq) +
        (κ * ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ^ 2 ≤
      c_max * (‖B₀‖ ^ 2 + |L₀| ^ 2 + iNormSq + mNormSq) := by
    rw [totalEnergy_def, sq_abs]
    have hfac : 2 * ((1 / 2) * ‖B₀‖ ^ 2 + (1 / (2 * b.inertia)) * L₀ ^ 2 +
        (c_χ ^ 2 / 2) * iNormSq) +
        (κ * ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ^ 2 =
      1 * ‖B₀‖ ^ 2 + b.inertia⁻¹ * L₀ ^ 2 + c_χ ^ 2 * iNormSq + κ ^ 2 * mNormSq := by
      dsimp only [mNormSq]
      field_simp [b.inertia_pos.ne']
    rw [hfac]
    have hc1 : (1 : ℝ) ≤ c_max := (le_max_left 1 b.inertia⁻¹).trans (le_max_left _ _)
    have hc2 : b.inertia⁻¹ ≤ c_max := (le_max_right 1 b.inertia⁻¹).trans (le_max_left _ _)
    have hc3 : c_χ ^ 2 ≤ c_max := (le_max_left (c_χ ^ 2) (κ ^ 2)).trans (le_max_right _ _)
    have hc4 : κ ^ 2 ≤ c_max := (le_max_right (c_χ ^ 2) (κ ^ 2)).trans (le_max_right _ _)
    nlinarith [sq_nonneg ‖B₀‖, sq_nonneg L₀,
      norm_nonneg ((inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent),
      sq_nonneg (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|)]
  have hcomb : c_min * (‖sol.magCont t‖ ^ 2 + |sol.angMom t| ^ 2) ≤
      c_max * (‖B₀‖ ^ 2 + |L₀| ^ 2 + iNormSq + mNormSq) :=
    hLHS.trans (hE.trans hRHS)
  calc ‖sol.magCont t‖ ^ 2 + |sol.angMom t| ^ 2
      = c_min⁻¹ * (c_min * (‖sol.magCont t‖ ^ 2 + |sol.angMom t| ^ 2)) := by
        field_simp [hc_min.ne']
    _ ≤ c_min⁻¹ * (c_max * (‖B₀‖ ^ 2 + |L₀| ^ 2 + iNormSq + mNormSq)) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc_min.le)
    _ = (c_min⁻¹ * c_max) * (‖B₀‖ ^ 2 + |L₀| ^ 2 + iNormSq + mNormSq) := by ring

end UniformAPrioriBound

/-! ### 3. Uniqueness Reduction for Weak Solutions -/

section WeakSolutionUniqueness

/-- Uniqueness reduction for `WeakSolution` (`paper_weak.tex`, lines 3301–3309): if two weak
solutions on `[0, T]` induce the same `CoupledVoCSolution`, then all of their components agree
(with `angMomDeriv` agreeing a.e. on `(0, T)`). -/
theorem weakSolution_unique_of_voc_unique {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    {w₁ w₂ : WeakSolution b inp hT B₀ L₀}
    (hvoc : weakSolution_to_voc w₁ = weakSolution_to_voc w₂) :
    w₁.mag = w₂.mag ∧ w₁.magCont = w₂.magCont ∧ w₁.angMom = w₂.angMom ∧
    w₁.elec = w₂.elec ∧ w₁.diskCurr = w₂.diskCurr ∧
    (w₁.angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T)] w₂.angMomDeriv) := by
  obtain ⟨hv1, hm1, ha1, hd1, he1⟩ := weakSolution_to_voc_components w₁
  obtain ⟨hv2, hm2, ha2, hd2, he2⟩ := weakSolution_to_voc_components w₂
  have hval : EvolutionSpace.value w₁.mag = EvolutionSpace.value w₂.mag := by
    rw [← hv1, ← hv2]; exact congrArg CoupledVoCSolution.magVal hvoc
  have hmagCont : w₁.magCont = w₂.magCont := by
    rw [← hm1, ← hm2]; exact congrArg CoupledVoCSolution.magCont hvoc
  have hangMom : w₁.angMom = w₂.angMom := by
    rw [← ha1, ← ha2]; exact congrArg CoupledVoCSolution.angMom hvoc
  have hmag : w₁.mag = w₂.mag := EvolutionSpace.ext hval
  have hdiskCurr : w₁.diskCurr = w₂.diskCurr := by
    rw [hd1, hd2, hval]
  have helec : w₁.elec = w₂.elec := by
    rw [he1, he2, hval, hmagCont, hangMom]
  have hangMomDeriv : w₁.angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T)] w₂.angMomDeriv := by
    filter_upwards [w₁.angMom_balance, w₂.angMom_balance] with t h1 h2
    rw [h1, h2, hval, hdiskCurr]
  exact ⟨hmag, hmagCont, hangMom, helec, hdiskCurr, hangMomDeriv⟩

end WeakSolutionUniqueness

end Papers.arxiv_2608_05606
end
