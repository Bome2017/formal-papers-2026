module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Papers.arxiv_2604_11448.Reduced1D

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Geometric Comparability and Critical Phase Regimes

Formalization of Sections 4 and 5 of arXiv:2604.11448 together with the main comparability and
critical-threshold theorems from the introduction:

- Upper bound by fibered restriction (`relativeCapacity_le_reducedCapacity`): comparing the full
  geometric capacity $\mathrm{Cap}_{p,\Omega}(E_a, F_b)$ against $\mathrm{cap}_{p,\theta}(a, b)$
  via Lipschitz approximation and truncated composition.
- Two-sided design bounds (`energyWeight_between_of_gradient_bounds`,
  `reducedResistance_between_of_gradient_bounds`, `reducedCapacity_between_of_gradient_bounds`)
  and the exact eikonal design regime (`energyWeight_eikonal_eq`, `reducedCapacity_eikonal_eq`,
  `reducedCapacity_eikonal_eq_inv`), using Eilenberg's coarea inequality to transfer
  $\mathrm{vol}$-a.e. gradient bounds onto $\mathcal{H}^{n-1}$-a.e. fiber bounds.
- Local critical lower bound from a Łojasiewicz-type gradient estimate and geometric fiber
  collapse (`localEnergyWeight_ge_of_lojasiewicz`), local reduced transmissibility criterion
  (`localReducedResistance_lt_top_iff`), supercritical vanishing of reduced and geometric
  capacities (`supercritical_reducedCapacity_eq_zero`, `supercritical_relativeCapacity_eq_zero`),
  and the global local transmissibility threshold (`local_transmissibility_threshold`).

## Main declarations

- `relativeCapacity_le_reducedCapacity`
- `energyWeight_between_of_gradient_bounds`, `reducedResistance_between_of_gradient_bounds`,
  `reducedCapacity_between_of_gradient_bounds`
- `energyWeight_eikonal_eq`, `reducedCapacity_eikonal_eq`, `reducedCapacity_eikonal_eq_inv`
- `localEnergyWeight_ge_of_lojasiewicz`, `localReducedResistance_lt_top_iff`
- `supercritical_reducedCapacity_eq_zero`, `supercritical_relativeCapacity_eq_zero`,
  `local_transmissibility_threshold`

## Source correspondence

- `00_intro_capacidad_fase.tex` (Theorem 1.2, Theorem 1.3).
- `30_comparabilidad_geometrica.tex` (Proposition 4.1, Corollary 4.2).
- `40_regimenes_criticos_theta.tex` (Lemma 5.3, Lemma 5.6, Lemma 5.8).
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter TopologicalSpace TauCeti

section FiberedUpperBound

variable {n : ℕ}

/-- **Upper bound by fibered restriction** (`\label{thm:cota-superior-fibrada}`,
`\eqref{eq:cota-superior-fibrada-intro}`): for a Lipschitz phase $\theta$ on $\overline{\Omega}$
and admissible levels $a < b$, the relative $p$-capacity of $(E_a, F_b)$ in $\Omega$ is bounded
above by the reduced capacity $\mathrm{cap}_{p,\theta}(a, b)$. -/
theorem relativeCapacity_le_reducedCapacity {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {a b : ℝ} (hadm : IsAdmissibleLevels (Ω : Set (EuclideanSpace ℝ (Fin n))) θ a b) :
    relativeCapacity p Ω (sublevelPlate (Ω : Set _) θ a)
      (superlevelPlate (Ω : Set _) θ b) ≤
      reducedCapacity p (Ω : Set _) θ a b := by
  have hab : a < b := hadm.1
  rw [reducedCapacity_eq_sInf_lipschitz hp Ω.isOpen.measurableSet θ hab]
  refine le_sInf ?_
  rintro c ⟨K, w, hw_lip, hwa, hwb, _, rfl⟩
  obtain ⟨u, hu_val, _⟩ :=
    mem_w1p_comp_phase_and_gradient_ae (p := p) hΩ hθ hab hw_lip hwa hwb
  let ut : EuclideanSpace ℝ (Fin n) → ℝ := fun x => truncatedProfile a b w (θ x)
  have hut_cont : ContinuousOn ut (Ω : Set _) :=
    (lipschitzWith_truncatedProfile hab hw_lip hwa hwb).continuous.comp_continuousOn
      (hθ.mono subset_closure).continuousOn
  have hu_qc : IsQuasiContinuousRep p u ut :=
    isQuasiContinuousRep_of_continuousOn hp.le u hut_cont hu_val
  have hu_Ea : QuasiEverywhereOn p (sublevelPlate (Ω : Set _) θ a) (fun x => ut x ≤ 0) := by
    refine ⟨∅, sobolevCapacity_empty hp.le, fun x hx => ?_⟩
    have hxa : θ x ≤ a := (mem_sublevelPlate_iff.mp hx.1).2
    simp only [ut, truncatedProfile_of_le w hxa, le_refl]
  have hu_Fb : QuasiEverywhereOn p (superlevelPlate (Ω : Set _) θ b) (fun x => 1 ≤ ut x) := by
    refine ⟨∅, sobolevCapacity_empty hp.le, fun x hx => ?_⟩
    have hxb : b ≤ θ x := (mem_superlevelPlate_iff.mp hx.1).2
    simp only [ut, truncatedProfile_of_ge hab w hxb, le_refl]
  have hu_adm : u ∈ AdmissibleCondenserClass p Ω
      (sublevelPlate (Ω : Set _) θ a) (superlevelPlate (Ω : Set _) θ b) :=
    ⟨ut, hu_qc, hu_Ea, hu_Fb⟩
  have henergy := dirichletEnergy_comp_phase_eq_reducedEnergy hp hθ hab hw_lip hwa hwb u hu_val
  rw [← henergy, relativeCapacity_def]
  exact sInf_le ⟨u, hu_adm, rfl⟩

end FiberedUpperBound

section TwoSidedDesign

variable {n : ℕ}

private theorem measurableSet_inter_preimage_of_lipschitzOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ Ω) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (Ω ∩ θ ⁻¹' B) := by
  have hcont : Continuous (Ω.domRestrict θ) :=
    continuousOn_iff_continuous_domRestrict.mp hθ.continuousOn
  have heq : Ω ∩ θ ⁻¹' B = Subtype.val '' ((Ω.domRestrict θ) ⁻¹' B) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Set.domRestrict_apply]
    exact ⟨fun ⟨hxΩ, hxB⟩ => ⟨⟨x, hxΩ⟩, hxB, rfl⟩,
      fun ⟨⟨_, hyΩ⟩, hyB, hyx⟩ => ⟨hyx ▸ hyΩ, hyx ▸ hyB⟩⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hΩ).measurableSet_image.mpr (hcont.measurable hB)

private theorem ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_volume_eq_zero
    {Ω N : Set (EuclideanSpace ℝ (Fin n))} (hN_sub : N ⊆ Ω) (hN_vol : volume N = 0)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ Ω) :
    ∀ᵐ t : ℝ, μHE[n - 1] (N ∩ θ ⁻¹' {t}) = 0 := by
  have hH_zero : μH[n] N = 0 := by
    rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure n, smul_apply, smul_eq_mul,
      mul_eq_zero] at hN_vol
    exact hN_vol.resolve_left (EuclideanSpace.volume_ball_div_two_pow_ne_zero n)
  by_cases hn : n = 0
  · subst hn
    have hN_empty : N = ∅ := by
      by_contra hne
      have hnonempty : N.Nonempty := nonempty_iff_ne_empty.mpr hne
      have h1 : (1 : ℝ≥0∞) ≤ μH[0] N := by
        simpa using Measure.one_le_hausdorffMeasure_zero_of_nonempty hnonempty
      rw [Nat.cast_zero] at hH_zero
      rw [hH_zero] at h1
      exact not_le.mpr zero_lt_one h1
    refine Eventually.of_forall fun t => ?_
    simp [hN_empty]
  · have hHE_zero : μHE[n] N = 0 :=
      Measure.euclideanHausdorffMeasure_eq_zero_iff.mpr hH_zero
    have hdim : Module.finrank ℝ ℝ + (n - 1) = n := by
      rw [Module.finrank_self]
      omega
    have hHE_dim : μHE[Module.finrank ℝ ℝ + (n - 1)] N = 0 := by
      rw [hdim]
      exact hHE_zero
    exact (hθ.mono hN_sub).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero volume hHE_dim

private theorem energyWeight_between_on_set {p : ℝ} (hp : 1 < p)
    {Ω S : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Ω) {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ Ω)
    {a b : ℝ} (hS_fib : ∀ t ∈ Ioo a b, levelFiber Ω θ t ⊆ S)
    {Γlow Γhigh : ℝ → ℝ} {m M : ℝ → ℝ≥0∞}
    (hΓ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ Γlow t ∧ 0 ≤ Γhigh t)
    (hgrad : ∀ᵐ x ∂volume.restrict S,
      Γlow (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh (θ x))
    (hfiber : ∀ᵐ t ∂volume.restrict (Ioo a b),
      m t ≤ fiberSize Ω θ t ∧ fiberSize Ω θ t ≤ M t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ENNReal.ofReal (Γlow t ^ (p - 1)) * m t ≤ energyWeight p Ω θ t ∧
        energyWeight p Ω θ t ≤ ENNReal.ofReal (Γhigh t ^ (p - 1)) * M t := by
  let N : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ S | ¬ (Γlow (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh (θ x))}
  have hN_sub_S : N ⊆ S := fun _ hx => hx.1
  have hN_sub_Ω : N ⊆ Ω := hN_sub_S.trans hS_sub
  have hN_vol : volume N = 0 := by
    have hbad : (volume.restrict S)
        {x : EuclideanSpace ℝ (Fin n) |
          ¬ (Γlow (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh (θ x))} = 0 :=
      ae_iff.mp hgrad
    have hrest : (volume.restrict S) N = 0 :=
      measure_mono_null (fun _ hx => hx.2) hbad
    rwa [Measure.restrict_apply_eq_zero' hS_meas.nullMeasurableSet,
      inter_eq_left.mpr hN_sub_S] at hrest
  have hN_fib : ∀ᵐ t : ℝ, μHE[n - 1] (N ∩ θ ⁻¹' {t}) = 0 :=
    ae_euclideanHausdorffMeasure_inter_preimage_eq_zero_of_volume_eq_zero hN_sub_Ω hN_vol hθ
  have hN_fib_ioo : ∀ᵐ t ∂volume.restrict (Ioo a b), μHE[n - 1] (N ∩ θ ⁻¹' {t}) = 0 :=
    ae_restrict_of_ae hN_fib
  have hmem_ioo : ∀ᵐ t ∂volume.restrict (Ioo a b), t ∈ Ioo a b :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem_ioo, hΓ_nonneg, hfiber, hN_fib_ioo] with t ht hΓt hmt hNt
  have hp1_nonneg : 0 ≤ p - 1 := by linarith
  have hfib_meas : MeasurableSet (levelFiber Ω θ t) := by
    rw [levelFiber_def]
    exact measurableSet_inter_preimage_of_lipschitzOn hΩ hθ (measurableSet_singleton t)
  have hfib_N : (μHE[n - 1].restrict (levelFiber Ω θ t)) N = 0 := by
    rw [Measure.restrict_apply_eq_zero' hfib_meas.nullMeasurableSet]
    refine measure_mono_null (fun x hx => ?_) hNt
    exact ⟨hx.1, (mem_levelFiber_iff.mp hx.2).2⟩
  have hae_not_N : ∀ᵐ x ∂μHE[n - 1].restrict (levelFiber Ω θ t), x ∉ N :=
    ae_iff.mpr (by simpa using hfib_N)
  have hae_mem_fib : ∀ᵐ x ∂μHE[n - 1].restrict (levelFiber Ω θ t), x ∈ levelFiber Ω θ t :=
    ae_restrict_mem hfib_meas
  have hae_grad : ∀ᵐ x ∂μHE[n - 1].restrict (levelFiber Ω θ t),
      Γlow t ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh t := by
    filter_upwards [hae_mem_fib, hae_not_N] with x hx_fib hx_not_N
    have hx_S : x ∈ S := hS_fib t ht hx_fib
    have hx_t : θ x = t := (mem_levelFiber_iff.mp hx_fib).2
    have hx_ok : Γlow (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh (θ x) := by
      by_contra hbad
      exact hx_not_N ⟨hx_S, hbad⟩
    simpa [hx_t] using hx_ok
  have hlow_fib :
      ENNReal.ofReal (Γlow t ^ (p - 1)) * fiberSize Ω θ t ≤ energyWeight p Ω θ t := by
    calc
      ENNReal.ofReal (Γlow t ^ (p - 1)) * fiberSize Ω θ t
        = ∫⁻ _ in levelFiber Ω θ t, ENNReal.ofReal (Γlow t ^ (p - 1)) ∂μHE[n - 1] := by
            rw [setLIntegral_const, fiberSize_def]
      _ ≤ ∫⁻ x in levelFiber Ω θ t,
            ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_grad] with x hx
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hΓt.1 hx.1 hp1_nonneg)
      _ = energyWeight p Ω θ t := (energyWeight_def p Ω θ t).symm
  have hup_fib :
      energyWeight p Ω θ t ≤ ENNReal.ofReal (Γhigh t ^ (p - 1)) * fiberSize Ω θ t := by
    calc
      energyWeight p Ω θ t
        = ∫⁻ x in levelFiber Ω θ t,
            ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] :=
            energyWeight_def p Ω θ t
      _ ≤ ∫⁻ _ in levelFiber Ω θ t, ENNReal.ofReal (Γhigh t ^ (p - 1)) ∂μHE[n - 1] := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_grad] with x hx
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hx.2 hp1_nonneg)
      _ = ENNReal.ofReal (Γhigh t ^ (p - 1)) * fiberSize Ω θ t := by
            rw [setLIntegral_const, fiberSize_def]
  exact ⟨le_trans (by gcongr; exact hmt.1) hlow_fib,
    hup_fib.trans (by gcongr; exact hmt.2)⟩

/-- **Two-sided design of the energy weight** (`\label{prop:diseno-bilateral-peso-cantidad}`,
`\eqref{eq:diseno-bilateral-peso}`): two-sided gradient bounds on $\{x \in \Omega : a \le \theta(x)
\le b\}$ and fiber-size bounds on $(a, b)$ yield the two-sided estimate
$\Gamma_-(t)^{p-1} m(t) \le A_{p,\theta}(t) \le \Gamma_+(t)^{p-1} M(t)$ for almost every
$t \in (a, b)$. -/
theorem energyWeight_between_of_gradient_bounds {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ Ω)
    {a b : ℝ} {Γlow Γhigh : ℝ → ℝ} {m M : ℝ → ℝ≥0∞}
    (hΓ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ Γlow t ∧ 0 ≤ Γhigh t)
    (hgrad : ∀ᵐ x ∂volume.restrict {x ∈ Ω | a ≤ θ x ∧ θ x ≤ b},
      Γlow (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh (θ x))
    (hfiber : ∀ᵐ t ∂volume.restrict (Ioo a b),
      m t ≤ fiberSize Ω θ t ∧ fiberSize Ω θ t ≤ M t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ENNReal.ofReal (Γlow t ^ (p - 1)) * m t ≤ energyWeight p Ω θ t ∧
        energyWeight p Ω θ t ≤ ENNReal.ofReal (Γhigh t ^ (p - 1)) * M t := by
  have hS_eq : {x ∈ Ω | a ≤ θ x ∧ θ x ≤ b} = Ω ∩ θ ⁻¹' Icc a b := rfl
  have hS_meas : MeasurableSet {x ∈ Ω | a ≤ θ x ∧ θ x ≤ b} := by
    rw [hS_eq]
    exact measurableSet_inter_preimage_of_lipschitzOn hΩ hθ measurableSet_Icc
  exact energyWeight_between_on_set hp hΩ hS_meas (fun _ hx => hx.1) hθ
    (fun _ ht _ hx => ⟨hx.1, ht.1.le.trans_eq hx.2.symm, hx.2.le.trans ht.2.le⟩)
    hΓ_nonneg hgrad hfiber

/-- **Two-sided design of the reduced resistance**: under the hypotheses of
`energyWeight_between_of_gradient_bounds`, the reduced resistance $R_{p,\theta}(a, b)$ is
sandwiched between the corresponding upper and lower design integrals. -/
theorem reducedResistance_between_of_gradient_bounds {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ Ω)
    {a b : ℝ} {Γlow Γhigh : ℝ → ℝ} {m M : ℝ → ℝ≥0∞}
    (hΓ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ Γlow t ∧ 0 ≤ Γhigh t)
    (hgrad : ∀ᵐ x ∂volume.restrict {x ∈ Ω | a ≤ θ x ∧ θ x ≤ b},
      Γlow (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh (θ x))
    (hfiber : ∀ᵐ t ∂volume.restrict (Ioo a b),
      m t ≤ fiberSize Ω θ t ∧ fiberSize Ω θ t ≤ M t) :
    (∫⁻ t in Ioo a b,
      (ENNReal.ofReal (Γhigh t ^ (p - 1)) * M t) ^ (-(1 / (p - 1)))) ≤
      reducedResistance p Ω θ a b ∧
    reducedResistance p Ω θ a b ≤
      ∫⁻ t in Ioo a b,
        (ENNReal.ofReal (Γlow t ^ (p - 1)) * m t) ^ (-(1 / (p - 1))) := by
  have hA := energyWeight_between_of_gradient_bounds hp hΩ hθ hΓ_nonneg hgrad hfiber
  have hexp : -(1 / (p - 1)) ≤ 0 := by
    have : 0 < p - 1 := by linarith
    exact neg_nonpos.mpr (one_div_nonneg.mpr this.le)
  rw [reducedResistance_def]
  constructor
  · refine lintegral_mono_ae ?_
    filter_upwards [hA] with t ht
    exact ENNReal.rpow_le_rpow_of_nonpos ht.2 hexp
  · refine lintegral_mono_ae ?_
    filter_upwards [hA] with t ht
    exact ENNReal.rpow_le_rpow_of_nonpos ht.1 hexp

/-- **Two-sided design of the reduced capacity** (`\label{prop:diseno-bilateral-peso-cantidad}`,
`\eqref{eq:diseno-bilateral-capacidad-inferior}`, `\eqref{eq:diseno-bilateral-capacidad-superior}`):
two-sided bounds on $|\nabla\theta|$ and $S_\theta$ translate into two-sided bounds on
$\mathrm{cap}_{p,\theta}(a, b)$. -/
theorem reducedCapacity_between_of_gradient_bounds {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ Ω)
    {a b : ℝ} (hab : a < b) {Γlow Γhigh : ℝ → ℝ} {m M : ℝ → ℝ≥0∞}
    (hΓ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ Γlow t ∧ 0 ≤ Γhigh t)
    (hgrad : ∀ᵐ x ∂volume.restrict {x ∈ Ω | a ≤ θ x ∧ θ x ≤ b},
      Γlow (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γhigh (θ x))
    (hfiber : ∀ᵐ t ∂volume.restrict (Ioo a b),
      m t ≤ fiberSize Ω θ t ∧ fiberSize Ω θ t ≤ M t) :
    (∫⁻ t in Ioo a b,
      (ENNReal.ofReal (Γlow t ^ (p - 1)) * m t) ^ (-(1 / (p - 1)))) ^ (1 - p) ≤
      reducedCapacity p Ω θ a b ∧
    reducedCapacity p Ω θ a b ≤
      (∫⁻ t in Ioo a b,
        (ENNReal.ofReal (Γhigh t ^ (p - 1)) * M t) ^ (-(1 / (p - 1)))) ^ (1 - p) := by
  have hR := reducedResistance_between_of_gradient_bounds hp hΩ hθ hΓ_nonneg hgrad hfiber
  have hexp : 1 - p ≤ 0 := by linarith
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab]
  exact ⟨ENNReal.rpow_le_rpow_of_nonpos hR.2 hexp,
    ENNReal.rpow_le_rpow_of_nonpos hR.1 hexp⟩

/-- **Exact design regime for the energy weight** (`\label{cor:regimen-exacto-diseno}`,
`\eqref{eq:regimen-exacto-peso}`): if $|\nabla\theta(x)| = \Gamma(\theta(x))$ for a.e.
$x \in \{a < \theta < b\}$, then $A_{p,\theta}(t) = \Gamma(t)^{p-1} S_\theta(t)$ for a.e.
$t \in (a, b)$. -/
theorem energyWeight_eikonal_eq {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ Ω)
    {a b : ℝ} {Γ : ℝ → ℝ}
    (hΓ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ Γ t)
    (hgrad : ∀ᵐ x ∂volume.restrict {x ∈ Ω | a < θ x ∧ θ x < b},
      ‖_root_.gradient θ x‖ = Γ (θ x)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      energyWeight p Ω θ t = ENNReal.ofReal (Γ t ^ (p - 1)) * fiberSize Ω θ t := by
  have hS_eq : {x ∈ Ω | a < θ x ∧ θ x < b} = Ω ∩ θ ⁻¹' Ioo a b := rfl
  have hS_meas : MeasurableSet {x ∈ Ω | a < θ x ∧ θ x < b} := by
    rw [hS_eq]
    exact measurableSet_inter_preimage_of_lipschitzOn hΩ hθ measurableSet_Ioo
  have hgrad2 : ∀ᵐ x ∂volume.restrict {x ∈ Ω | a < θ x ∧ θ x < b},
      Γ (θ x) ≤ ‖_root_.gradient θ x‖ ∧ ‖_root_.gradient θ x‖ ≤ Γ (θ x) := by
    filter_upwards [hgrad] with x hx
    exact ⟨hx.ge, hx.le⟩
  have hbtw := energyWeight_between_on_set hp hΩ hS_meas (fun _ hx => hx.1) hθ
    (fun _ ht _ hx => ⟨hx.1, hx.2 ▸ ht⟩)
    (hΓ_nonneg.mono fun _ h => ⟨h, h⟩) hgrad2
    (Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
  filter_upwards [hbtw] with t ht
  exact le_antisymm ht.2 ht.1

/-- **Exact design regime for the reduced capacity** (`\label{cor:regimen-exacto-diseno}`,
`\eqref{eq:regimen-exacto-cantidad-reducida}`): unconditional $\overline{\mathbb{R}}_+$-version
under $|\nabla\theta(x)| = \Gamma(\theta(x))$ a.e. on $\{a < \theta < b\}$. -/
theorem reducedCapacity_eikonal_eq {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ Ω)
    {a b : ℝ} (hab : a < b) {Γ : ℝ → ℝ}
    (hΓ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ Γ t)
    (hgrad : ∀ᵐ x ∂volume.restrict {x ∈ Ω | a < θ x ∧ θ x < b},
      ‖_root_.gradient θ x‖ = Γ (θ x)) :
    reducedCapacity p Ω θ a b =
      (∫⁻ t in Ioo a b,
        (ENNReal.ofReal (Γ t ^ (p - 1)) * fiberSize Ω θ t) ^ (-(1 / (p - 1)))) ^ (1 - p) := by
  have hA := energyWeight_eikonal_eq hp hΩ hθ hΓ_nonneg hgrad
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ hab, reducedResistance_def]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hA] with t ht
  rw [ht]

/-- **Factored exact design formula for the reduced capacity**
(`\label{cor:regimen-exacto-diseno}`, `\eqref{eq:regimen-exacto-cantidad-reducida}`):
when $\Gamma(t) > 0$ or $S_\theta(t) < \infty$ a.e. on $(a, b)$,
$\mathrm{cap}_{p,\theta}(a, b) = \left(\int_a^b \Gamma(t)^{-1}
S_\theta(t)^{-\frac{1}{p-1}}\,\mathrm{d}t\right)^{1-p}$. -/
theorem reducedCapacity_eikonal_eq_inv {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0} (hθ : LipschitzOnWith Kθ θ Ω)
    {a b : ℝ} (hab : a < b) {Γ : ℝ → ℝ}
    (hΓ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ Γ t)
    (hgrad : ∀ᵐ x ∂volume.restrict {x ∈ Ω | a < θ x ∧ θ x < b},
      ‖_root_.gradient θ x‖ = Γ (θ x))
    (hfin : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 < Γ t ∨ fiberSize Ω θ t < ⊤) :
    reducedCapacity p Ω θ a b =
      (∫⁻ t in Ioo a b,
        (ENNReal.ofReal (Γ t))⁻¹ * (fiberSize Ω θ t) ^ (-(1 / (p - 1)))) ^ (1 - p) := by
  rw [reducedCapacity_eikonal_eq hp hΩ hθ hab hΓ_nonneg hgrad]
  congr 1
  refine lintegral_congr_ae ?_
  have hp1_pos : 0 < p - 1 := by linarith
  have hexp_neg : -(1 / (p - 1)) < 0 := neg_neg_of_pos (one_div_pos.mpr hp1_pos)
  filter_upwards [hΓ_nonneg, hfin] with t hΓt hft
  rcases eq_or_lt_of_le hΓt with h0 | hpos
  · have hSt_top : fiberSize Ω θ t < ⊤ := hft.resolve_left (by linarith)
    rw [← h0, Real.zero_rpow hp1_pos.ne', ENNReal.ofReal_zero, zero_mul,
      ENNReal.zero_rpow_of_neg hexp_neg, ENNReal.inv_zero]
    have hpow_ne0 : (fiberSize Ω θ t) ^ (-(1 / (p - 1))) ≠ 0 := by
      by_cases hS0 : fiberSize Ω θ t = 0
      · rw [hS0, ENNReal.zero_rpow_of_neg hexp_neg]
        simp
      · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hSt_top.ne).ne'
    rw [ENNReal.top_mul hpow_ne0]
  · have hpow_pos : 0 < Γ t ^ (p - 1) := Real.rpow_pos_of_pos hpos (p - 1)
    have hcoeff_pos : 0 < ENNReal.ofReal (Γ t ^ (p - 1)) := ENNReal.ofReal_pos.mpr hpow_pos
    have hcoeff_rpow :
        (ENNReal.ofReal (Γ t ^ (p - 1))) ^ (-(1 / (p - 1))) = (ENNReal.ofReal (Γ t))⁻¹ := by
      rw [ENNReal.ofReal_rpow_of_pos hpow_pos, ← Real.rpow_mul hpos.le,
        show (p - 1) * -(1 / (p - 1)) = -1 by field_simp, Real.rpow_neg_one,
        ENNReal.ofReal_inv_of_pos hpos]
    by_cases hS0 : fiberSize Ω θ t = 0
    · rw [hS0, mul_zero, ENNReal.zero_rpow_of_neg hexp_neg,
        ENNReal.mul_top (by rw [ENNReal.inv_ne_zero]; exact ENNReal.ofReal_ne_top)]
    · by_cases hStop : fiberSize Ω θ t = ⊤
      · rw [hStop, ENNReal.mul_top hcoeff_pos.ne', ENNReal.top_rpow_of_neg hexp_neg, mul_zero]
      · rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hStop, hcoeff_rpow]

end TwoSidedDesign

section CriticalRegimes

variable {n : ℕ}

/-- **Local lower bound for the critical energy weight**
(`\label{lem:cota-local-inferior-peso-critico}`, `\eqref{eq:cota-local-peso-critico}`):
a pointwise Łojasiewicz-type gradient lower bound
$|\nabla\theta(x)| \ge C_0 |\theta(x) - t_0|^\alpha$ on $U$ together with
$S_\theta^U(t) \ge c_S |t - t_0|^\nu$ on $(t_0, t_0 + \delta_0)$ yields
$A_{p,\theta}^U(t) \ge C_0^{p-1} c_S (t - t_0)^{\alpha(p-1) + \nu}$. -/
theorem localEnergyWeight_ge_of_lojasiewicz {p : ℝ} (hp : 1 < p)
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ δ₀ C₀ c_S α ν : ℝ} (hC₀ : 0 ≤ C₀)
    (hgrad : ∀ x ∈ U, C₀ * |θ x - t₀| ^ α ≤ ‖_root_.gradient θ x‖)
    (hfiber : ∀ t ∈ Ioo t₀ (t₀ + δ₀),
      ENNReal.ofReal (c_S * |t - t₀| ^ ν) ≤ localFiberSize U θ t)
    {t : ℝ} (ht : t ∈ Ioo t₀ (t₀ + δ₀)) :
    ENNReal.ofReal (C₀ ^ (p - 1) * c_S * (t - t₀) ^ (α * (p - 1) + ν)) ≤
      localEnergyWeight p U θ t := by
  have ht_pos : 0 < t - t₀ := sub_pos.mpr ht.1
  have hp1_nonneg : 0 ≤ p - 1 := by linarith
  have hpow_nonneg : 0 ≤ (t - t₀) ^ (α * (p - 1)) := Real.rpow_nonneg ht_pos.le _
  have hc_eq : C₀ ^ (p - 1) * (t - t₀) ^ (α * (p - 1)) = (C₀ * |t - t₀| ^ α) ^ (p - 1) := by
    rw [abs_of_pos ht_pos, Real.mul_rpow hC₀ (Real.rpow_nonneg ht_pos.le α),
      ← Real.rpow_mul ht_pos.le]
  have hsplit : C₀ ^ (p - 1) * c_S * (t - t₀) ^ (α * (p - 1) + ν) =
      (C₀ ^ (p - 1) * (t - t₀) ^ (α * (p - 1))) * (c_S * |t - t₀| ^ ν) := by
    rw [abs_of_pos ht_pos, Real.rpow_add ht_pos]
    ring
  have hlow_fib :
      ENNReal.ofReal (C₀ ^ (p - 1) * (t - t₀) ^ (α * (p - 1))) * localFiberSize U θ t ≤
        localEnergyWeight p U θ t := by
    calc
      ENNReal.ofReal (C₀ ^ (p - 1) * (t - t₀) ^ (α * (p - 1))) * localFiberSize U θ t
        = ∫⁻ _ in levelFiber U θ t,
            ENNReal.ofReal (C₀ ^ (p - 1) * (t - t₀) ^ (α * (p - 1))) ∂μHE[n - 1] := by
            rw [setLIntegral_const, localFiberSize_def, fiberSize_def]
      _ ≤ ∫⁻ x in levelFiber U θ t,
            ENNReal.ofReal (‖_root_.gradient θ x‖ ^ (p - 1)) ∂μHE[n - 1] := by
            refine setLIntegral_mono
              (((TauCeti.measurable_gradient θ).norm.pow_const (p - 1)).ennreal_ofReal)
              fun x hx => ?_
            obtain ⟨hxU, hxt⟩ := mem_levelFiber_iff.mp hx
            have hgx : C₀ * |t - t₀| ^ α ≤ ‖_root_.gradient θ x‖ := by
              simpa [hxt] using hgrad x hxU
            rw [hc_eq]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (mul_nonneg hC₀ (Real.rpow_nonneg (abs_nonneg _) _))
                hgx hp1_nonneg)
      _ = localEnergyWeight p U θ t := by rw [localEnergyWeight_def, energyWeight_def]
  calc
    ENNReal.ofReal (C₀ ^ (p - 1) * c_S * (t - t₀) ^ (α * (p - 1) + ν))
      = ENNReal.ofReal (C₀ ^ (p - 1) * (t - t₀) ^ (α * (p - 1))) *
          ENNReal.ofReal (c_S * |t - t₀| ^ ν) := by
          rw [hsplit, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hC₀ _) hpow_nonneg)]
    _ ≤ ENNReal.ofReal (C₀ ^ (p - 1) * (t - t₀) ^ (α * (p - 1))) * localFiberSize U θ t := by
          gcongr
          exact hfiber t ht
    _ ≤ localEnergyWeight p U θ t := hlow_fib

/-- **Local threshold for reduced transmissibility**
(`\label{lem:umbral-local-transmisibilidad-reducida}`, `\eqref{eq:criterio-umbral-local}`,
`\eqref{eq:transmisibilidad-local-criterio}`): under the two-sided power profile
$c_1 (t - t_0)^{\alpha(p-1)+\nu} \le A_{p,\theta}^U(t) \le c_2 (t - t_0)^{\alpha(p-1)+\nu}$ a.e.
on $(t_0, t_0 + \delta_0)$ with $c_1, c_2 > 0$, we have $R_{p,\theta}^U(t_0, \delta) < \infty$ iff
$\alpha + \nu / (p - 1) < 1$ for every $\delta \in (0, \delta_0)$. -/
theorem localReducedResistance_lt_top_iff {p : ℝ} (hp : 1 < p)
    {U : Set (EuclideanSpace ℝ (Fin n))} {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ δ₀ c₁ c₂ α ν : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + δ₀)),
      ENNReal.ofReal (c₁ * (t - t₀) ^ (α * (p - 1) + ν)) ≤ localEnergyWeight p U θ t ∧
        localEnergyWeight p U θ t ≤ ENNReal.ofReal (c₂ * (t - t₀) ^ (α * (p - 1) + ν)))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₀) :
    localReducedResistance p U θ t₀ δ < ⊤ ↔ α + ν / (p - 1) < 1 := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hexp_nonpos : -(1 / (p - 1)) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr hp1_pos.le)
  have hsub : Ioo t₀ (t₀ + δ) ⊆ Ioo t₀ (t₀ + δ₀) :=
    Ioo_subset_Ioo_right (by linarith [hδ.2])
  have hA_sub := ae_restrict_of_ae_restrict_of_subset hsub hA
  let γ : ℝ := α + ν / (p - 1)
  have hpow_rel : (α * (p - 1) + ν) * -(1 / (p - 1)) = -γ := by
    dsimp only [γ]
    field_simp
  let K₁ : ℝ≥0∞ := ENNReal.ofReal (c₂ ^ (-(1 / (p - 1))))
  let K₂ : ℝ≥0∞ := ENNReal.ofReal (c₁ ^ (-(1 / (p - 1))))
  have hK₁_pos : 0 < K₁ := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc₂ _)
  have hK₂_top : K₂ < ⊤ := ENNReal.ofReal_lt_top
  let J : ℝ≥0∞ := ∫⁻ t in Ioo t₀ (t₀ + δ), ENNReal.ofReal ((t - t₀) ^ (-γ))
  have hmem : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + δ)), t ∈ Ioo t₀ (t₀ + δ) :=
    ae_restrict_mem measurableSet_Ioo
  have hR_low : K₁ * J ≤ localReducedResistance p U θ t₀ δ := by
    rw [localReducedResistance_def, reducedResistance_def,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hmem, hA_sub] with t ht hAt
    have ht_pos : 0 < t - t₀ := sub_pos.mpr ht.1
    have hprod_pos : 0 < c₂ * (t - t₀) ^ (α * (p - 1) + ν) :=
      mul_pos hc₂ (Real.rpow_pos_of_pos ht_pos _)
    have hK_eq : K₁ * ENNReal.ofReal ((t - t₀) ^ (-γ)) =
        (ENNReal.ofReal (c₂ * (t - t₀) ^ (α * (p - 1) + ν))) ^ (-(1 / (p - 1))) := by
      rw [ENNReal.ofReal_rpow_of_pos hprod_pos,
        Real.mul_rpow hc₂.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le,
        hpow_rel, ENNReal.ofReal_mul (Real.rpow_nonneg hc₂.le _)]
    rw [hK_eq]
    exact ENNReal.rpow_le_rpow_of_nonpos hAt.2 hexp_nonpos
  have hR_up : localReducedResistance p U θ t₀ δ ≤ K₂ * J := by
    rw [localReducedResistance_def, reducedResistance_def,
      ← lintegral_const_mul' _ _ hK₂_top.ne]
    refine lintegral_mono_ae ?_
    filter_upwards [hmem, hA_sub] with t ht hAt
    have ht_pos : 0 < t - t₀ := sub_pos.mpr ht.1
    have hprod_pos : 0 < c₁ * (t - t₀) ^ (α * (p - 1) + ν) :=
      mul_pos hc₁ (Real.rpow_pos_of_pos ht_pos _)
    have hK_eq : K₂ * ENNReal.ofReal ((t - t₀) ^ (-γ)) =
        (ENNReal.ofReal (c₁ * (t - t₀) ^ (α * (p - 1) + ν))) ^ (-(1 / (p - 1))) := by
      rw [ENNReal.ofReal_rpow_of_pos hprod_pos,
        Real.mul_rpow hc₁.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le,
        hpow_rel, ENNReal.ofReal_mul (Real.rpow_nonneg hc₁.le _)]
    rw [hK_eq]
    exact ENNReal.rpow_le_rpow_of_nonpos hAt.1 hexp_nonpos
  have hR_iff_J : localReducedResistance p U θ t₀ δ < ⊤ ↔ J < ⊤ := by
    constructor
    · intro hR_top
      have hKJ : K₁ * J < ⊤ := lt_of_le_of_lt hR_low hR_top
      by_contra hJ_top
      rw [not_lt, top_le_iff] at hJ_top
      rw [hJ_top, ENNReal.mul_top hK₁_pos.ne'] at hKJ
      exact (lt_irrefl ⊤) hKJ
    · intro hJ_top
      exact lt_of_le_of_lt hR_up (ENNReal.mul_lt_top hK₂_top hJ_top)
  have hJ_shift : J = ∫⁻ s in Ioo 0 δ, ENNReal.ofReal (s ^ (-γ)) := by
    have himg : (· + t₀) '' Ioo 0 δ = Ioo t₀ (t₀ + δ) := by
      ext y
      simp only [mem_image, mem_Ioo]
      exact ⟨fun ⟨s, hs, hsy⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨hy1, hy2⟩ => ⟨y - t₀, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) t₀).setLIntegral_comp_emb
      (measurableEmbedding_addRight t₀) (fun t => ENNReal.ofReal ((t - t₀) ^ (-γ))) (Ioo 0 δ)
    rw [himg] at hmp
    simpa [J] using hmp.symm
  have hJ_iff_int : J < ⊤ ↔ IntegrableOn (fun s : ℝ => s ^ (-γ)) (Ioo 0 δ) := by
    rw [hJ_shift]
    have hmeas : AEStronglyMeasurable (fun s : ℝ => s ^ (-γ)) (volume.restrict (Ioo 0 δ)) :=
      (measurable_id.pow_const (-γ)).aestronglyMeasurable
    have hnonneg : ∀ᵐ s ∂volume.restrict (Ioo 0 δ), 0 ≤ s ^ (-γ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact Real.rpow_nonneg hs.1.le _
    constructor
    · intro hfin
      exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).mpr hfin⟩
    · intro hint
      exact (hasFiniteIntegral_iff_ofReal hnonneg).mp hint.2
  rw [hR_iff_J, hJ_iff_int, intervalIntegral.integrableOn_Ioo_rpow_iff hδ.1]
  change -1 < -γ ↔ γ < 1
  exact neg_lt_neg_iff

/-- **Critical or supercritical local regime and vanishing of the reduced capacity**
(`\label{lem:regimen-supercritico-capacidad-cero}`,
`\eqref{eq:capacidad-reducida-cero-supercritico}`):
if $A_{p,\theta}(t)$ satisfies the two-sided power profile on $(t_0, t_0 + \delta_0)$ with
$\alpha + \nu / (p - 1) \ge 1$, then $\mathrm{cap}_{p,\theta}(t_0, t_0 + \delta) = 0$ for every
$\delta \in (0, \delta_0)$. -/
theorem supercritical_reducedCapacity_eq_zero {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ δ₀ c₁ c₂ α ν : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + δ₀)),
      ENNReal.ofReal (c₁ * (t - t₀) ^ (α * (p - 1) + ν)) ≤ energyWeight p Ω θ t ∧
        energyWeight p Ω θ t ≤ ENNReal.ofReal (c₂ * (t - t₀) ^ (α * (p - 1) + ν)))
    (hcrit : 1 ≤ α + ν / (p - 1))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₀) :
    reducedCapacity p Ω θ t₀ (t₀ + δ) = 0 := by
  have hiff := localReducedResistance_lt_top_iff (U := Ω) (θ := θ) hp hc₁ hc₂ hA hδ
  have hnot : ¬ (reducedResistance p Ω θ t₀ (t₀ + δ) < ⊤) := by
    rw [← localReducedResistance_def, hiff]
    exact not_lt.mpr hcrit
  have hR_top : reducedResistance p Ω θ t₀ (t₀ + δ) = ⊤ :=
    top_le_iff.mp (not_lt.mp hnot)
  rw [reducedCapacity_eq_rpow_reducedResistance hp hΩ θ (by linarith [hδ.1]), hR_top,
    ENNReal.top_rpow_of_neg (by linarith : 1 - p < 0)]

/-- **Critical or supercritical local regime and vanishing of the geometric capacity**
(`\label{lem:regimen-supercritico-capacidad-cero}`,
`\eqref{eq:capacidad-geometrica-cero-supercritico}`): under the hypotheses of
`supercritical_reducedCapacity_eq_zero`, whenever $\theta$ is Lipschitz on $\overline{\Omega}$
and $(t_0, t_0 + \delta)$ is an admissible level pair on bounded open $\Omega$,
$\mathrm{Cap}_{p,\Omega}(E_{t_0}, F_{t_0 + \delta}) = 0$. -/
theorem supercritical_relativeCapacity_eq_zero {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {θ : EuclideanSpace ℝ (Fin n) → ℝ} {Kθ : ℝ≥0}
    (hθ : LipschitzOnWith Kθ θ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t₀ δ₀ c₁ c₂ α ν : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + δ₀)),
      ENNReal.ofReal (c₁ * (t - t₀) ^ (α * (p - 1) + ν)) ≤ energyWeight p (Ω : Set _) θ t ∧
        energyWeight p (Ω : Set _) θ t ≤
          ENNReal.ofReal (c₂ * (t - t₀) ^ (α * (p - 1) + ν)))
    (hcrit : 1 ≤ α + ν / (p - 1))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₀)
    (hadm : IsAdmissibleLevels (Ω : Set (EuclideanSpace ℝ (Fin n))) θ t₀ (t₀ + δ)) :
    relativeCapacity p Ω (sublevelPlate (Ω : Set _) θ t₀)
      (superlevelPlate (Ω : Set _) θ (t₀ + δ)) = 0 := by
  have hle := relativeCapacity_le_reducedCapacity hp hΩ hθ hadm
  rw [supercritical_reducedCapacity_eq_zero hp Ω.isOpen.measurableSet hc₁ hc₂ hA hcrit hδ] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- **Local transmissibility threshold** (`\label{thm:umbral-local-transmisibilidad}`):
under the two-sided power profile on $(t_0, t_0 + \delta_0)$ with $c_1, c_2 > 0$,
$R_{p,\theta}(t_0, t_0 + \delta) < \infty \iff \alpha + \nu / (p - 1) < 1$ for every
$\delta \in (0, \delta_0)$, and in the supercritical/critical regime
$\alpha + \nu / (p - 1) \ge 1$ the reduced capacity vanishes:
$\mathrm{cap}_{p,\theta}(t_0, t_0 + \delta) = 0$. -/
theorem local_transmissibility_threshold {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {t₀ δ₀ c₁ c₂ α ν : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + δ₀)),
      ENNReal.ofReal (c₁ * (t - t₀) ^ (α * (p - 1) + ν)) ≤ energyWeight p Ω θ t ∧
        energyWeight p Ω θ t ≤ ENNReal.ofReal (c₂ * (t - t₀) ^ (α * (p - 1) + ν))) :
    (∀ δ ∈ Ioo 0 δ₀, reducedResistance p Ω θ t₀ (t₀ + δ) < ⊤ ↔ α + ν / (p - 1) < 1) ∧
      (1 ≤ α + ν / (p - 1) → ∀ δ ∈ Ioo 0 δ₀, reducedCapacity p Ω θ t₀ (t₀ + δ) = 0) :=
  ⟨fun _ hδ => localReducedResistance_lt_top_iff hp hc₁ hc₂ hA hδ,
   fun hcrit _ hδ => supercritical_reducedCapacity_eq_zero hp hΩ hc₁ hc₂ hA hcrit hδ⟩

end CriticalRegimes

end Papers.arxiv_2604_11448
