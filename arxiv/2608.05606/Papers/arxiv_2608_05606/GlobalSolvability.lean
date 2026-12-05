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

public import Papers.arxiv_2608_05606.LocalSolvability
public import Papers.arxiv_2608_05606.EnergyBound

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global Solvability, Uniqueness, and Non-Vacuity for the Coupled Eddy Current Brake

Formalizes **Theorem `thm:weak_solvability`** (Global solvability and uniqueness of weak
solutions, `paper_weak.tex`, lines 3049–3309) together with
global coherent weak solutions on $[0, \infty)$ (`GlobalWeakSolution`) and an unconditional
non-degenerate three-dimensional instantiation on `twoBallBrake` and `twoBallInputs`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `maximalVoCSolution_global`: rules out finite-time blow-up (`msol.tMax = none`) by combining
  the uniform a priori energy estimate with the blow-up alternative.
* `existsUnique_global_voc_solution`: global existence and uniqueness of `CoupledVoCSolution`
  on $[0, T]$ for every $T > 0$.
* `weakSolution_unique`: uniqueness of all components of `WeakSolution` on $[0, T]$.
* `exists_weakSolution_apriori_bound`: uniform horizon-independent a priori estimate
  $\sup_{t \in [0, T]} (\|\bm B(t)\|_{X_B}^2 + |L(t)|^2) \le C (\|\bm B_0\|_{X_B}^2 + |L_0|^2 +
  \|i\|_{L^2([0, T])}^2 + \|M_{\mathrm{ext}}\|_{L^1([0, T])}^2)$.
* `weak_solvability`: full statement of **Theorem `thm:weak_solvability`**.
* `existsUnique_globalWeakSolution`: existence and uniqueness of a coherent `GlobalWeakSolution`
  on $[0, \infty)$.
* `exists_nondegenerate_weakSolution_twoBallBrake`: unconditional non-vacuity witness on
  `twoBallBrake` with nonzero initial magnetic field, nonzero initial angular momentum, and
  nonzero inputs.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

/-! ### 1. Global Existence of Variation-of-Constants Solutions -/

section GlobalVoC

private lemma coilCurrent_norm_sq_mono {m : ℕ} (inp : BrakeInputs m)
    {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) (hle : δ ≤ T) :
    ‖(inp.coilCurrent_locL2 δ hδ).toLp inp.coilCurrent‖ ^ 2 ≤
      ‖(inp.coilCurrent_locL2 T hT).toLp inp.coilCurrent‖ ^ 2 := by
  have hsq : ∀ {s : ℝ} (hs : 0 < s),
      ‖(inp.coilCurrent_locL2 s hs).toLp inp.coilCurrent‖ ^ 2 =
        ∫ τ in Set.Ioo 0 s, ‖inp.coilCurrent τ‖ ^ 2 := fun {s} hs ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(inp.coilCurrent_locL2 s hs).coeFn_toLp] with τ hτ
    change ⟪((inp.coilCurrent_locL2 s hs).toLp inp.coilCurrent) τ,
      ((inp.coilCurrent_locL2 s hs).toLp inp.coilCurrent) τ⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq, hτ]
  rw [hsq hδ, hsq hT]
  exact setIntegral_mono_set (inp.coilCurrent_locL2 T hT).norm.integrable_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ h ↦ Set.Ioo_subset_Ioo_right hle h)

private lemma externalTorque_l1_mono {m : ℕ} (inp : BrakeInputs m)
    {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) (hle : δ ≤ T) :
    (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ≤
      ∫ τ in (0 : ℝ)..T, |inp.externalTorque τ| := by
  have hintT : IntervalIntegrable (fun τ ↦ |inp.externalTorque τ|) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (inp.externalTorque_locL1 T hT).norm
  exact intervalIntegral.integral_mono_interval le_rfl hδ.le hle
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hintT

/-- Non-blow-up of maximal variation-of-constants solutions (`paper_weak.tex`, lines 3278–3290):
the uniform a priori energy estimate prevents finite-time blow-up, so $t_{\max} = \infty$. -/
theorem maximalVoCSolution_global {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (msol : MaximalVoCSolution b inp B₀ L₀) :
    msol.tMax = none := by
  cases hT : msol.tMax with
  | none => rfl
  | some T =>
    exfalso
    have hT_pos : 0 < T := msol.tMax_pos T hT
    obtain ⟨C, hC_pos, hC⟩ := exists_coupledVoCSolution_apriori_bound b
    let K : ℝ := C * (‖B₀‖ ^ 2 + |L₀| ^ 2 +
      ‖(inp.coilCurrent_locL2 T hT_pos).toLp inp.coilCurrent‖ ^ 2 +
      (∫ τ in (0 : ℝ)..T, |inp.externalTorque τ|) ^ 2)
    obtain ⟨t, ht, hgt⟩ := msol.unbounded_of_tMax_some hT (K + 2)
    let δ : ℝ := (t + T) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith [ht.1, ht.2]
    have hδ_lt : δ < T := by dsimp [δ]; linarith [ht.2]
    have ht_le : t ≤ δ := by dsimp [δ]; linarith [ht.2]
    have hδT : ∀ T', msol.tMax = some T' → δ < T' := fun T' hT' ↦ by
      rw [hT, Option.some.injEq] at hT'; subst hT'; exact hδ_lt
    let sol := msol.solOn δ hδ_pos hδT
    let ts : Set.Icc 0 δ := ⟨t, ht.1, ht_le⟩
    have hmag_eq : msol.mag t = sol.magCont ts := msol.mag_eq_solOn δ hδ_pos hδT ts
    have hang_eq : msol.angMom t = sol.angMom ts := msol.angMom_eq_solOn δ hδ_pos hδT ts
    have hbd := hC inp hδ_pos B₀ L₀ sol ts
    rw [← hmag_eq, ← hang_eq] at hbd
    have hi_le := coilCurrent_norm_sq_mono inp hδ_pos hT_pos hδ_lt.le
    have hm_le := externalTorque_l1_mono inp hδ_pos hT_pos hδ_lt.le
    have hm_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ| :=
      intervalIntegral.integral_nonneg hδ_pos.le fun _ _ ↦ abs_nonneg _
    have hm_sq_le : (∫ τ in (0 : ℝ)..δ, |inp.externalTorque τ|) ^ 2 ≤
        (∫ τ in (0 : ℝ)..T, |inp.externalTorque τ|) ^ 2 :=
      pow_le_pow_left₀ hm_nonneg hm_le 2
    have hsq_le_K : ‖msol.mag t‖ ^ 2 + |msol.angMom t| ^ 2 ≤ K := by
      refine hbd.trans ?_
      dsimp only [K]
      exact mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
    nlinarith [sq_nonneg (‖msol.mag t‖ - 1 / 2), sq_nonneg (|msol.angMom t| - 1 / 2)]

/-- Global existence and uniqueness of a coupled variation-of-constants solution on $[0, T]$ for
every $T > 0$ (`thm:weak_solvability`, `paper_weak.tex`, lines 3051–3059). -/
theorem existsUnique_global_voc_solution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    {T : ℝ} (hT : 0 < T) (B₀ : MagneticEnergySpace b) (L₀ : ℝ) :
    ∃ sol : CoupledVoCSolution b inp hT B₀ L₀,
      ∀ sol' : CoupledVoCSolution b inp hT B₀ L₀, sol' = sol := by
  obtain ⟨msol⟩ := exists_maximal_voc_solution b inp B₀ L₀
  have hnone := maximalVoCSolution_global msol
  refine ⟨msol.solOn T hT (fun _ h ↦ by simp [hnone] at h), fun sol' ↦ ?_⟩
  exact coupledVoCSolution_unique sol' _

end GlobalVoC

/-! ### 2. Global Solvability, Uniqueness, and A Priori Estimate for Weak Solutions -/

section WeakSolvability

/-- Uniqueness of weak solutions on $[0, T]$ (`thm:weak_solvability`, `paper_weak.tex`,
lines 3301–3309): all components of any two weak solutions coincide (with `angMomDeriv` agreeing
a.e. on $(0, T)$). -/
theorem weakSolution_unique {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {T : ℝ} {hT : 0 < T} {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    (w₁ w₂ : WeakSolution b inp hT B₀ L₀) :
    w₁.mag = w₂.mag ∧ w₁.magCont = w₂.magCont ∧ w₁.angMom = w₂.angMom ∧
    w₁.elec = w₂.elec ∧ w₁.diskCurr = w₂.diskCurr ∧
    (w₁.angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T)] w₂.angMomDeriv) :=
  weakSolution_unique_of_voc_unique
    (coupledVoCSolution_unique (weakSolution_to_voc w₁) (weakSolution_to_voc w₂))

/-- Uniform horizon-independent a priori estimate for weak solutions (`thm:weak_solvability`,
`paper_weak.tex`, lines 3073–3089), stated both pointwise and as a supremum over $[0, T]$. -/
theorem exists_weakSolution_apriori_bound {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ C > 0, ∀ (inp : BrakeInputs m) {T : ℝ} (hT : 0 < T)
      (B₀ : MagneticEnergySpace b) (L₀ : ℝ) (w : WeakSolution b inp hT B₀ L₀),
      sSup (Set.range fun t : Set.Icc 0 T ↦ ‖w.magCont t‖ ^ 2 + |w.angMom t| ^ 2) ≤
        C * (‖B₀‖ ^ 2 + |L₀| ^ 2 +
          ‖(inp.coilCurrent_locL2 T hT).toLp inp.coilCurrent‖ ^ 2 +
          (∫ τ in (0 : ℝ)..T, |inp.externalTorque τ|) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_coupledVoCSolution_apriori_bound b
  refine ⟨C, hC_pos, fun inp {T} hT B₀ L₀ w ↦ ?_⟩
  let sol := weakSolution_to_voc w
  obtain ⟨-, hmag, hang, -, -⟩ := weakSolution_to_voc_components w
  have hne : (Set.range fun t : Set.Icc 0 T ↦ ‖w.magCont t‖ ^ 2 + |w.angMom t| ^ 2).Nonempty :=
    ⟨‖w.magCont ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 + |w.angMom ⟨0, left_mem_Icc.mpr hT.le⟩| ^ 2,
      ⟨0, left_mem_Icc.mpr hT.le⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, rfl⟩
  have hbd := hC inp hT B₀ L₀ sol t
  simpa only [sol, hmag, hang] using hbd

/-- **Theorem `thm:weak_solvability`** (Global solvability and uniqueness of weak solutions,
`paper_weak.tex`, lines 3049–3309): there exists a uniform constant $C > 0$, depending only on
the material and geometric data and $I_{\mathrm d}$, such that for every input $(i,
M_{\mathrm{ext}})$,
every horizon $T > 0$, and every initial state $(\bm B_0, L_0) \in X_B \times \mathbb{R}$,
1. the integrated variation-of-constants system has a unique solution `sol` on $[0, T]$;
2. the reconstructed quadruple `w := voc_to_weakSolution sol` is the unique weak solution on
   $[0, T]$ in the sense of Definition `def:weak_solution` (carrying the regularity spaces
   $L^2(0, T; V_B) \cap H^1(0, T; V_B') \cap C([0, T]; X_B)$, $W^{1,1}(0, T)$,
   $L^2(0, T; L^2(\Omega_{\mathrm c}; \mathbb{R}^3))$, and
   $L^2(0, T; L^2(\Omega_{\mathrm d}; \mathbb{R}^3))$);
3. `w` satisfies the uniform a priori energy estimate on $[0, T]$; and
4. `w` satisfies the exact energy balance of Proposition `prop:energy_balance_weak_solution`. -/
theorem weak_solvability {m : ℕ} (b : EddyCurrentBrake m) :
    ∃ C > 0, ∀ (inp : BrakeInputs m) {T : ℝ} (hT : 0 < T)
      (B₀ : MagneticEnergySpace b) (L₀ : ℝ),
      ∃ sol : CoupledVoCSolution b inp hT B₀ L₀,
        (∀ sol' : CoupledVoCSolution b inp hT B₀ L₀, sol' = sol) ∧
        (let w := voc_to_weakSolution sol
         (∀ w' : WeakSolution b inp hT B₀ L₀,
           w'.mag = w.mag ∧ w'.magCont = w.magCont ∧ w'.angMom = w.angMom ∧
           w'.elec = w.elec ∧ w'.diskCurr = w.diskCurr ∧
           (w'.angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T)] w.angMomDeriv)) ∧
         (sSup (Set.range fun t : Set.Icc 0 T ↦ ‖w.magCont t‖ ^ 2 + |w.angMom t| ^ 2) ≤
           C * (‖B₀‖ ^ 2 + |L₀| ^ 2 +
             ‖(inp.coilCurrent_locL2 T hT).toLp inp.coilCurrent‖ ^ 2 +
             (∫ τ in (0 : ℝ)..T, |inp.externalTorque τ|) ^ 2)) ∧
         (∀ t : Set.Icc 0 T,
           totalEnergy b (w.magCont t) (w.angMom t) +
             (∫ τ in (0 : ℝ)..(t : ℝ),
               (‖FiniteDissipationSpace.currentL b (EvolutionSpace.value w.mag τ)‖ ^ 2 +
                ‖FiniteDissipationSpace.bdryFieldL b (EvolutionSpace.value w.mag τ)‖ ^ 2)) =
           totalEnergy b B₀ L₀ +
             (∫ τ in (0 : ℝ)..(t : ℝ),
               ⟪lpMulMatrixL
                   b.emConductivity_posDef.uniformPosDefField_sqrt.uniformPosDefField_inv.memLp
                   (windingApplyL b (inp.coilCurrent τ)),
                 lpRestrictL b.geom.electromagnet_subset_conducting
                   (FiniteDissipationSpace.currentL b (EvolutionSpace.value w.mag τ))⟫_ℝ) +
             (∫ τ in (0 : ℝ)..(t : ℝ),
               b.inertia⁻¹ * w.angMom (Set.projIcc 0 T hT.le τ) *
                 inp.externalTorque τ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_weakSolution_apriori_bound b
  refine ⟨C, hC_pos, fun inp {T} hT B₀ L₀ ↦ ?_⟩
  obtain ⟨sol, huniq⟩ := existsUnique_global_voc_solution b inp hT B₀ L₀
  refine ⟨sol, huniq, ?_⟩
  dsimp only
  let w := voc_to_weakSolution sol
  exact ⟨fun w' ↦ weakSolution_unique w' w, hC inp hT B₀ L₀ w,
    fun t ↦ energy_balance_weak_solution w t⟩

end WeakSolvability

/-! ### 3. Coherent Global Weak Solution on $[0, \infty)$ -/

section GlobalWeakSol

private lemma weakSolution_restrict_agree {m : ℕ} {b : EddyCurrentBrake m} {inp : BrakeInputs m}
    {B₀ : MagneticEnergySpace b} {L₀ : ℝ}
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hle : T₁ ≤ T₂)
    (w₁ : WeakSolution b inp hT₁ B₀ L₀) (w₂ : WeakSolution b inp hT₂ B₀ L₀) :
    (∀ t : Set.Icc 0 T₁, w₂.magCont ⟨t.1, t.2.1, t.2.2.trans hle⟩ = w₁.magCont t) ∧
    (∀ t : Set.Icc 0 T₁, w₂.angMom ⟨t.1, t.2.1, t.2.2.trans hle⟩ = w₁.angMom t) ∧
    (w₂.angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T₁)] w₁.angMomDeriv) ∧
    ((w₂.elec : ℝ → L2On b.geom.conducting) =ᵐ[volume.restrict (Set.Ioo 0 T₁)] w₁.elec) ∧
    ((w₂.diskCurr : ℝ → L2On b.geom.disk) =ᵐ[volume.restrict (Set.Ioo 0 T₁)] w₁.diskCurr) := by
  let s₁ := weakSolution_to_voc w₁
  let s₂ := weakSolution_to_voc w₂
  have huniq : s₂.restrict hT₁ hle = s₁ := coupledVoCSolution_unique (s₂.restrict hT₁ hle) s₁
  obtain ⟨hv1, hm1, ha1, hd1, he1⟩ := weakSolution_to_voc_components w₁
  obtain ⟨hv2, hm2, ha2, hd2, he2⟩ := weakSolution_to_voc_components w₂
  have hmagCont : ∀ t : Set.Icc 0 T₁,
      w₂.magCont ⟨t.1, t.2.1, t.2.2.trans hle⟩ = w₁.magCont t := fun t ↦ by
    have h1 := congrArg (fun s ↦ s.magCont t) huniq
    rw [CoupledVoCSolution.restrict_magCont] at h1
    simpa only [s₁, s₂, hm1, hm2] using h1
  have hangMom : ∀ t : Set.Icc 0 T₁,
      w₂.angMom ⟨t.1, t.2.1, t.2.2.trans hle⟩ = w₁.angMom t := fun t ↦ by
    have h1 := congrArg (fun s ↦ s.angMom t) huniq
    rw [CoupledVoCSolution.restrict_angMom] at h1
    simpa only [s₁, s₂, ha1, ha2] using h1
  have hval_ae : (EvolutionSpace.value w₂.mag : ℝ → FiniteDissipationSpace b) =ᵐ[
      volume.restrict (Set.Ioo 0 T₁)] EvolutionSpace.value w₁.mag := by
    have h1 := EvolutionSpace.value_ae_eq_toContinuousMap hT₁ w₁.mag
    have h2 := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hle) le_rfl)
      (EvolutionSpace.value_ae_eq_toContinuousMap hT₂ w₂.mag)
    filter_upwards [h2, h1, ae_restrict_mem measurableSet_Ioo] with t ht2 ht1 htIoo
    apply FiniteDissipationSpace.fieldL_injective b
    have ht1' : t ∈ Set.Icc 0 T₁ := ⟨htIoo.1.le, htIoo.2.le⟩
    have ht2' : t ∈ Set.Icc 0 T₂ := ⟨htIoo.1.le, htIoo.2.le.trans hle⟩
    have h1' : FiniteDissipationSpace.fieldL b (EvolutionSpace.value w₁.mag t) =
        w₁.magCont ⟨t, ht1'⟩ := by
      rw [ht1, ← WeakSolution.magCont_def, Set.projIcc_of_mem hT₁.le ht1']
    have h2' : FiniteDissipationSpace.fieldL b (EvolutionSpace.value w₂.mag t) =
        w₂.magCont ⟨t, ht2'⟩ := by
      rw [ht2, ← WeakSolution.magCont_def, Set.projIcc_of_mem hT₂.le ht2']
    rw [h2', h1']
    exact hmagCont ⟨t, ht1'⟩
  have hdisk_ae : (w₂.diskCurr : ℝ → L2On b.geom.disk) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      w₁.diskCurr := by
    have hr1 : (w₁.diskCurr : ℝ → L2On b.geom.disk) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
        fun t ↦ diskCurrentObsL b (EvolutionSpace.value w₁.mag t) := by
      rw [hd1]; exact reconstructDiskCurr_apply_ae b (EvolutionSpace.value w₁.mag)
    have hr2 : (w₂.diskCurr : ℝ → L2On b.geom.disk) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
        fun t ↦ diskCurrentObsL b (EvolutionSpace.value w₂.mag t) := by
      rw [hd2]
      exact ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hle) le_rfl)
        (reconstructDiskCurr_apply_ae b (EvolutionSpace.value w₂.mag))
    filter_upwards [hr2, hr1, hval_ae] with t h2 h1 hv
    rw [h2, h1, hv]
  have helec_ae : (w₂.elec : ℝ → L2On b.geom.conducting) =ᵐ[volume.restrict (Set.Ioo 0 T₁)]
      w₁.elec := by
    have hem1 := reconstructElec_restrict_em_ae b inp hT₁
      (EvolutionSpace.value w₁.mag) w₁.magCont w₁.angMom
    have hdk1 := reconstructElec_restrict_disk_ae b inp hT₁
      (EvolutionSpace.value w₁.mag) w₁.magCont w₁.angMom
    have hem2 := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hle) le_rfl)
      (reconstructElec_restrict_em_ae b inp hT₂
        (EvolutionSpace.value w₂.mag) w₂.magCont w₂.angMom)
    have hdk2 := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hle) le_rfl)
      (reconstructElec_restrict_disk_ae b inp hT₂
        (EvolutionSpace.value w₂.mag) w₂.magCont w₂.angMom)
    rw [← he1] at hem1 hdk1
    rw [← he2] at hem2 hdk2
    filter_upwards [hem2, hem1, hdk2, hdk1, hval_ae, ae_restrict_mem measurableSet_Ioo] with
      t h2em h1em h2dk h1dk hv htIoo
    apply sub_eq_zero.mp
    apply eq_zero_of_restrict_disk_electromagnet b.geom
    · have ht1' : t ∈ Set.Icc 0 T₁ := ⟨htIoo.1.le, htIoo.2.le⟩
      have ht2' : t ∈ Set.Icc 0 T₂ := ⟨htIoo.1.le, htIoo.2.le.trans hle⟩
      have hm_eq : w₂.magCont (Set.projIcc 0 T₂ hT₂.le t) =
          w₁.magCont (Set.projIcc 0 T₁ hT₁.le t) := by
        rw [Set.projIcc_of_mem hT₂.le ht2', Set.projIcc_of_mem hT₁.le ht1']
        exact hmagCont ⟨t, ht1'⟩
      have ha_eq : w₂.angMom (Set.projIcc 0 T₂ hT₂.le t) =
          w₁.angMom (Set.projIcc 0 T₁ hT₁.le t) := by
        rw [Set.projIcc_of_mem hT₂.le ht2', Set.projIcc_of_mem hT₁.le ht1']
        exact hangMom ⟨t, ht1'⟩
      have hdk_eq : lpRestrictL b.geom.disk_subset_conducting (w₂.elec t) =
          lpRestrictL b.geom.disk_subset_conducting (w₁.elec t) :=
        h2dk.trans <| (congrArg₂ Sub.sub
          (congrArg (lpMulMatrixL b.diskConductivity_posDef.uniformPosDefField_inv.memLp)
            (congrArg (diskCurrentObsL b) hv))
          (congrArg₂ (fun a m ↦ diskVelocityCrossL b a m) ha_eq hm_eq)).trans h1dk.symm
      exact (map_sub (lpRestrictL b.geom.disk_subset_conducting) (w₂.elec t) (w₁.elec t)).trans
        (sub_eq_zero.mpr hdk_eq)
    · have hem_eq : lpRestrictL b.geom.electromagnet_subset_conducting (w₂.elec t) =
          lpRestrictL b.geom.electromagnet_subset_conducting (w₁.elec t) :=
        h2em.trans <| (congrArg
          (lpMulMatrixL b.emConductivity_posDef.uniformPosDefField_inv.memLp)
          (congrArg (· - windingApplyL b (inp.coilCurrent t))
            (congrArg (emCurrentObsL b) hv))).trans h1em.symm
      exact (map_sub (lpRestrictL b.geom.electromagnet_subset_conducting)
        (w₂.elec t) (w₁.elec t)).trans (sub_eq_zero.mpr hem_eq)
  have hderiv_ae : w₂.angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T₁)] w₁.angMomDeriv := by
    have hb2 := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hle) le_rfl)
      w₂.angMom_balance
    filter_upwards [hb2, w₁.angMom_balance, hval_ae, hdisk_ae] with t h2 h1 hv hd
    exact h2.trans <| (congrArg (· + inp.externalTorque t)
      (congrArg₂ (fun m j ↦ torqueMap b m j)
        (congrArg (FiniteDissipationSpace.fieldL b) hv) hd)).trans h1.symm
  exact ⟨hmagCont, hangMom, hderiv_ae, helec_ae, hdisk_ae⟩

/-- Existence and uniqueness of a coherent `GlobalWeakSolution` on $[0, \infty)$ for every brake,
input, and initial state (`def:weak_solution` & `thm:weak_solvability`). -/
theorem existsUnique_globalWeakSolution {m : ℕ} (b : EddyCurrentBrake m) (inp : BrakeInputs m)
    (B₀ : MagneticEnergySpace b) (L₀ : ℝ) :
    ∃ g : GlobalWeakSolution b inp B₀ L₀,
      ∀ (g' : GlobalWeakSolution b inp B₀ L₀) (T : ℝ) (hT : 0 < T),
        (g'.restrict T hT).mag = (g.restrict T hT).mag ∧
        (g'.restrict T hT).magCont = (g.restrict T hT).magCont ∧
        (g'.restrict T hT).angMom = (g.restrict T hT).angMom ∧
        (g'.restrict T hT).elec = (g.restrict T hT).elec ∧
        (g'.restrict T hT).diskCurr = (g.restrict T hT).diskCurr ∧
        ((g'.restrict T hT).angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 T)]
          (g.restrict T hT).angMomDeriv) := by
  let wFam : ∀ (T : ℝ) (hT : 0 < T), WeakSolution b inp hT B₀ L₀ := fun T hT ↦
    voc_to_weakSolution (Classical.choose (existsUnique_global_voc_solution b inp hT B₀ L₀))
  refine ⟨{
    restrict := wFam
    magCont_agree := fun hT₁ hT₂ hle t ↦
      (weakSolution_restrict_agree hT₁ hT₂ hle (wFam _ hT₁) (wFam _ hT₂)).1 t
    angMom_agree := fun hT₁ hT₂ hle t ↦
      (weakSolution_restrict_agree hT₁ hT₂ hle (wFam _ hT₁) (wFam _ hT₂)).2.1 t
    angMomDeriv_agree := fun hT₁ hT₂ hle ↦
      (weakSolution_restrict_agree hT₁ hT₂ hle (wFam _ hT₁) (wFam _ hT₂)).2.2.1
    elec_agree := fun hT₁ hT₂ hle ↦
      (weakSolution_restrict_agree hT₁ hT₂ hle (wFam _ hT₁) (wFam _ hT₂)).2.2.2.1
    diskCurr_agree := fun hT₁ hT₂ hle ↦
      (weakSolution_restrict_agree hT₁ hT₂ hle (wFam _ hT₁) (wFam _ hT₂)).2.2.2.2
  }, fun g' T hT ↦ weakSolution_unique (g'.restrict T hT) (wFam T hT)⟩

end GlobalWeakSol

/-! ### 4. Unconditional Non-Degenerate Non-Vacuity Witness -/

section NonVacuity

/-- Unconditional non-degenerate non-vacuity witness for **Theorem `thm:weak_solvability`**:
on the concrete three-dimensional eddy current brake `twoBallBrake` ($\Omega = B(0, 10)$,
$\Omega_{\mathrm d} = B((-3, 0, 0), 1)$, $\Omega_{\mathrm{em}} = B((3, 0, 0), 1)$, $\zeta \equiv 1$,
$I_{\mathrm d} = 1$) driven by the nonzero inputs `twoBallInputs`, there exist a nonzero initial
magnetic field $\bm B_0 \neq 0$ in $X_B$, nonzero initial angular momentum $L_0 = 1$, and a
unique nontrivial weak solution on $[0, 1]$ (as well as a coherent global weak solution on
$[0, \infty)$) satisfying `w.magCont 0 ≠ 0` and `w.angMom 0 = 1`. -/
theorem exists_nondegenerate_weakSolution_twoBallBrake :
    ∃ (B₀ : MagneticEnergySpace twoBallBrake)
      (w : WeakSolution twoBallBrake twoBallInputs zero_lt_one B₀ 1)
      (_g : GlobalWeakSolution twoBallBrake twoBallInputs B₀ 1),
      B₀ ≠ 0 ∧
      w.magCont ⟨0, left_mem_Icc.mpr zero_le_one⟩ ≠ 0 ∧
      w.angMom ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 1 ∧
      ∀ w' : WeakSolution twoBallBrake twoBallInputs zero_lt_one B₀ 1,
        w'.mag = w.mag ∧ w'.magCont = w.magCont ∧ w'.angMom = w.angMom ∧
        w'.elec = w.elec ∧ w'.diskCurr = w.diskCurr ∧
        (w'.angMomDeriv =ᵐ[volume.restrict (Set.Ioo 0 1)] w.angMomDeriv) := by
  have : Nontrivial (MagneticEnergySpace twoBallBrake) :=
    nontrivial_magneticEnergySpace_twoBallBrake
  obtain ⟨B₀, hB₀⟩ := exists_ne (0 : MagneticEnergySpace twoBallBrake)
  obtain ⟨_, _, hmain⟩ := weak_solvability twoBallBrake
  obtain ⟨sol, -, huniq, -, -⟩ := hmain twoBallInputs zero_lt_one B₀ 1
  obtain ⟨g, -⟩ := existsUnique_globalWeakSolution twoBallBrake twoBallInputs B₀ 1
  let w := voc_to_weakSolution sol
  refine ⟨B₀, w, g, hB₀, ?_, ?_, huniq⟩
  · rw [WeakSolution.magCont_def, w.mag_init]; exact hB₀
  · exact w.angMom_init

end NonVacuity

end Papers.arxiv_2608_05606
end
