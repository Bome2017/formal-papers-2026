module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Kieran Ricardo, Oswald
   Knoth, Peter Spichtinger, Hendrik Ranocha, "Entropy-Stable and Well-Balanced Discontinuous
   Galerkin Methods for the Compressible Euler Equations in Vector-Invariant Form",
   arXiv:2610.05820, https://arxiv.org/abs/2610.05820. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.NonconservativeFlux
public import Papers.arxiv_2610_05820.DGSEMOperators
public import Papers.arxiv_2610_05820.Defs
public import Papers.arxiv_2610_05820.HydrostaticBalance
public import Papers.arxiv_2610_05820.RiemannSolvers

import Papers.arxiv_2610_05820.ConservativeAndStableFluxes

/-!
# Curvilinear Multi-Element DGSEM Entropy Stability, Conservation, and Well-Balancedness

Formalizes Theorem 7.1, periodic ETEC dual conservation
(Subsection 8.1), and curvilinear well-balancedness on both hydrostatic manifolds (Section 7)
for `arXiv:2610.05820` (`2_vector_invariant_form.tex`, Section 7, and
`3_numerical_examples.tex`, Subsection 8.1), under standard Lean axioms.

## Formalization Notes
None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05820

open NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin (gllRefWeights)

private lemma etecNonconsMat_comm (cp : ℝ) (l : Fin 2) (uL uR : Fin 5 → ℝ) :
    etecNonconsMat cp l uR uL = etecNonconsMat cp l uL uR := by
  rw [etecNonconsMat_apply, etecNonconsMat_apply, tecNonconsMat_apply, tecNonconsMat_apply,
    densityWeightedVel_comm 0, densityWeightedVel_comm 1, etecThetaFlux_comm]

/-! ### 1. Global Thermodynamic Entropy Stability and Periodic Dual Conservation -/

/-- Global thermodynamic entropy stability: on any multi-element
curvilinear GLL mesh satisfying discrete metric identities (`SatisfiesMetricIdentities`), with
volume operators `(etecFlux, etecNonconsMat cp)` and surface fluxes
`(esNormalFlux, etecNonconsMat)`, interior interface pairing `mate`, and slip-wall
`mirroredWallState` boundary conditions (including periodic meshes when `∀ f, isBdry f = false`),
the total discrete thermodynamic entropy time derivative is nonpositive (`≤ 0`). -/
theorem dgsem_curvilinear_thermoEntropy_stable {E P : ℕ} (hP : 1 ≤ P) {cp cv p0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (isBdry : Fin E × Fin 2 × Fin 2 → Bool)
    (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
    (J : Fin E → (Fin 2 → Fin (P + 1)) → ℝ)
    (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (u : Fin E → ℝ → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (dut : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ) (t : ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hmate_mem : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      isBdry ((mate x).1, (mate x).2.1, (mate x).2.2.1) = false)
    (hmate_invol : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false → mate (mate x) = x)
    (hmate_wt : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      gllRefWeights P (mate x).2.2.2 = gllRefWeights P x.2.2.2)
    (hmate_norm : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      outwardNormal2D (Ja (mate x).1) (mate x).2.1 (mate x).2.2.1 (faceNode2D P (mate x).2.1
        (mate x).2.2.1 (mate x).2.2.2) = -outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
          (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
    (hqExt_int : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        u (mate x).1 t (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2))
    (hqExt_bdry : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = true →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        mirroredWallState (u x.1 t (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
          (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)))
    (hu_adm : ∀ e idx, u e t idx ∈ admissibleAugSet2D)
    (hdu : ∀ e idx, HasDerivAt (fun τ ↦ u e τ idx) (dut e idx) t)
    (hsde : ∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0)
        etecFlux (etecNonconsMat cp) (u e t) idx + dgsemSurfTerm (Ja e) viPhysFlux
          (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0) (etecNonconsMat cp)
          (gllRefWeights P) (u e t) (qExt e) idx = 0) :
    let rate := ∑ e : Fin E, tensorInner (gllRefWeights P)
      (fun idx ↦ thermoEntropyVars cp cv p0 (u e t idx)) (fun idx ↦ J e idx • dut e idx)
    HasDerivAt (fun τ ↦ ∑ e : Fin E, tensorScalarInner (gllRefWeights P) (J e)
      (fun idx ↦ thermoEntropy2D cp cv p0 (u e τ idx))) rate t ∧ rate ≤ 0 := by
  have hderiv := hasDerivAt_dgsem_thermoEntropy hP hcv hcp hp0 J Ja (esNormalFlux cp cv p0)
    (etecNonconsMat cp) u dut qExt t hmetric hu_adm hdu hsde
  have hrate_eq : (∑ e : Fin E, tensorInner (gllRefWeights P)
      (fun idx ↦ thermoEntropyVars cp cv p0 (u e t idx)) (fun idx ↦ J e idx • dut e idx)) =
      -∑ e : Fin E, ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm (thermoEntropyVars cp cv p0) (fun _ _ ↦ 0)
          (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0) (etecNonconsMat cp)
          (u e t (faceNode2D P α side j)) (qExt e α side j)
          (outwardNormal2D (Ja e) α side (faceNode2D P α side j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ dgsem_elem_thermoEntropy_rate hP hcp hp0
      (esNormalFlux cp cv p0) (etecNonconsMat cp) (qExt e) (hmetric e) (hu_adm e) (hsde e)
  have hglobal_eq : (∑ e : Fin E, tensorInner (gllRefWeights P)
      (fun idx ↦ thermoEntropyVars cp cv p0 (u e t idx)) (fun idx ↦ J e idx • dut e idx)) =
      -∑ e : Fin E, tensorInner (gllRefWeights P)
        (fun idx ↦ thermoEntropyVars cp cv p0 (u e t idx))
        (dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (u e t) +
          dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0)
            (etecNonconsMat cp) (gllRefWeights P) (u e t) (qExt e)) := by
    rw [hrate_eq]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [tensorInner_dgsemVolTerm_add_surfTerm hP (esNormalFlux cp cv p0) (etecNonconsMat cp)
      (qExt e) (hmetric e) (fun l ↦ isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 l)
      (hu_adm e)]
    simp only [nonconsOneSidedFaceTerm_apply]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun j _ ↦ congrArg (gllRefWeights P j * ·) (congrArg (_ - ·)
        (Finset.sum_congr rfl fun l _ ↦ by rw [fluxPotential_thermoEntropy2D cp cv p0 l
          (hu_adm _ _)]))
  have hle : (∑ e : Fin E, tensorInner (gllRefWeights P)
      (fun idx ↦ thermoEntropyVars cp cv p0 (u e t idx)) (fun idx ↦ J e idx • dut e idx)) ≤ 0 := by
    rw [hglobal_eq]
    refine dgsem_global_entropy_rate_le_zero hP isBdry mate (esNormalFlux cp cv p0)
      (etecNonconsMat cp) qExt hmetric
      (fun l ↦ isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 l) hu_adm
      hmate_mem hmate_invol hmate_wt hmate_norm hqExt_int
      (fun uL uR n ↦ esNormalFlux_swap_neg cp cv p0 uL uR n)
      (fun l uL uR ↦ etecNonconsMat_comm cp l uL uR) ?_ ?_
    · intro x hx
      have hx' := hmate_mem x hx
      have huL : u x.1 t (faceNode2D P x.2.1 x.2.2.1 x.2.2.2) ∈ admissibleAugSet2D :=
        hu_adm _ _
      have huR : u (mate x).1 t (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2) ∈
          admissibleAugSet2D := hu_adm _ _
      rw [hqExt_int x hx]
      have htad := (esNormalFlux_tadmor_thermoEntropy hcv hcp hp0 huL huR
        (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))).2
      refine htad.trans_eq (Eq.symm (Finset.sum_eq_zero fun l _ ↦ ?_))
      rw [fluxPotential_thermoEntropy2D cp cv p0 l huR,
        fluxPotential_thermoEntropy2D cp cv p0 l huL, sub_self, mul_zero]
    · intro x hx
      rw [hqExt_bdry x hx]
      have huL : u x.1 t (faceNode2D P x.2.1 x.2.2.1 x.2.2.2) ∈ admissibleAugSet2D :=
        hu_adm _ _
      have h0 := (wall_boundary_term_mirroredWallState cp cv p0
        (u x.1 t (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
        (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))).ge
      refine h0.trans_eq ?_
      simp only [nonconsOneSidedFaceTerm_apply]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
      rw [fluxPotential_thermoEntropy2D cp cv p0 l huL]
  exact ⟨hrate_eq ▸ hderiv, hle⟩

/-- Periodic multi-element ETEC dual conservation (Subsection 8.1): when all faces are interior
(`∀ f, isBdry f = false`) and both the volume and surface operators use the ETEC flux (`etecFlux`
in the volume, `etecNormalFlux` on interfaces), BOTH total discrete thermodynamic entropy and total
discrete energy have zero time derivative simultaneously on general curvilinear GLL meshes. -/
theorem dgsem_curvilinear_periodic_etec_dual_conservation {E P : ℕ} (hP : 1 ≤ P) {cp cv p0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
    (J : Fin E → (Fin 2 → Fin (P + 1)) → ℝ)
    (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (u : Fin E → ℝ → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (dut : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ) (t : ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hmate_invol : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), mate (mate x) = x)
    (hmate_wt : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      gllRefWeights P (mate x).2.2.2 = gllRefWeights P x.2.2.2)
    (hmate_norm : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      outwardNormal2D (Ja (mate x).1) (mate x).2.1 (mate x).2.2.1 (faceNode2D P (mate x).2.1
        (mate x).2.2.1 (mate x).2.2.2) = -outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
          (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
    (hqExt_int : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
      u (mate x).1 t (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2))
    (hu_adm : ∀ e idx, u e t idx ∈ admissibleAugSet2D)
    (hdu : ∀ e idx, HasDerivAt (fun τ ↦ u e τ idx) (dut e idx) t)
    (hsde : ∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0)
        etecFlux (etecNonconsMat cp) (u e t) idx + dgsemSurfTerm (Ja e) viPhysFlux
          (viPhysNonconsVec cp cv p0) etecNormalFlux (etecNonconsMat cp)
          (gllRefWeights P) (u e t) (qExt e) idx = 0) :
    HasDerivAt (fun τ ↦ ∑ e : Fin E, tensorScalarInner (gllRefWeights P) (J e)
      (fun idx ↦ thermoEntropy2D cp cv p0 (u e τ idx))) 0 t ∧
    HasDerivAt (fun τ ↦ ∑ e : Fin E, tensorScalarInner (gllRefWeights P) (J e)
      (fun idx ↦ totalEnergy2D cp cv p0 (u e τ idx))) 0 t := by
  let isBdry : Fin E × Fin 2 × Fin 2 → Bool := fun _ ↦ false
  have hrate_s : (-∑ e : Fin E, ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
      nonconsOneSidedFaceTerm (thermoEntropyVars cp cv p0) (fun _ _ ↦ 0)
        (viPhysNonconsVec cp cv p0) etecNormalFlux (etecNonconsMat cp)
        (u e t (faceNode2D P α side j)) (qExt e α side j)
        (outwardNormal2D (Ja e) α side (faceNode2D P α side j))) = 0 := by
    have hvol : (∑ e : Fin E, ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm (thermoEntropyVars cp cv p0) (fun _ _ ↦ 0)
          (viPhysNonconsVec cp cv p0) etecNormalFlux (etecNonconsMat cp)
          (u e t (faceNode2D P α side j)) (qExt e α side j)
          (outwardNormal2D (Ja e) α side (faceNode2D P α side j))) =
        ∑ e : Fin E, tensorInner (gllRefWeights P)
          (fun idx ↦ thermoEntropyVars cp cv p0 (u e t idx))
          (dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (u e t) +
            dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0) etecNormalFlux
              (etecNonconsMat cp) (gllRefWeights P) (u e t) (qExt e)) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [tensorInner_dgsemVolTerm_add_surfTerm hP etecNormalFlux (etecNonconsMat cp)
        (qExt e) (hmetric e) (fun l ↦ isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 l)
        (hu_adm e)]
      simp only [nonconsOneSidedFaceTerm_apply]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun j _ ↦ congrArg (gllRefWeights P j * ·) (congrArg (_ - ·)
          (Finset.sum_congr rfl fun l _ ↦ by rw [fluxPotential_thermoEntropy2D cp cv p0 l
            (hu_adm _ _)]))
    rw [hvol]
    refine dgsem_global_entropy_rate_eq_zero hP isBdry mate etecNormalFlux
      (etecNonconsMat cp) qExt hmetric
      (fun l ↦ isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 l) hu_adm
      (fun _ _ ↦ rfl) (fun x _ ↦ hmate_invol x) (fun x _ ↦ hmate_wt x)
      (fun x _ ↦ hmate_norm x) (fun x _ ↦ hqExt_int x)
      etecNormalFlux_swap_neg (fun l uL uR ↦ etecNonconsMat_comm cp l uL uR) ?_
      (fun x hx ↦ by simp [isBdry] at hx)
    intro x _
    rw [hqExt_int x, etecNormalFlux_tadmor_thermoEntropy_eq_zero hcp hp0 (hu_adm _ _) (hu_adm _ _)]
    refine Eq.symm (Finset.sum_eq_zero fun l _ ↦ ?_)
    rw [fluxPotential_thermoEntropy2D cp cv p0 l (hu_adm _ _),
      fluxPotential_thermoEntropy2D cp cv p0 l (hu_adm _ _), sub_self, mul_zero]
  have hrate_E : (-∑ e : Fin E, ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
      nonconsOneSidedFaceTerm (totalEnergyEntropyVars cp cv p0) totalEnergyPotential2D
        (viPhysNonconsVec cp cv p0) etecNormalFlux (etecNonconsMat cp)
        (u e t (faceNode2D P α side j)) (qExt e α side j)
        (outwardNormal2D (Ja e) α side (faceNode2D P α side j))) = 0 := by
    have hvol : (∑ e : Fin E, ∑ α : Fin 2, ∑ side : Fin 2, ∑ j : Fin (P + 1), gllRefWeights P j *
        nonconsOneSidedFaceTerm (totalEnergyEntropyVars cp cv p0) totalEnergyPotential2D
          (viPhysNonconsVec cp cv p0) etecNormalFlux (etecNonconsMat cp)
          (u e t (faceNode2D P α side j)) (qExt e α side j)
          (outwardNormal2D (Ja e) α side (faceNode2D P α side j))) =
        ∑ e : Fin E, tensorInner (gllRefWeights P)
          (fun idx ↦ totalEnergyEntropyVars cp cv p0 (u e t idx))
          (dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (u e t) +
            dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0) etecNormalFlux
              (etecNonconsMat cp) (gllRefWeights P) (u e t) (qExt e)) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [tensorInner_dgsemVolTerm_add_surfTerm hP etecNormalFlux (etecNonconsMat cp)
        (qExt e) (hmetric e)
        (fun l ↦ isNonconsEntropyConservative_etecFlux_totalEnergy hcv hcp hp0 l) (hu_adm e)]
      simp only [nonconsOneSidedFaceTerm_apply]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun j _ ↦ congrArg (gllRefWeights P j * ·) (congrArg (_ - ·)
          (Finset.sum_congr rfl fun l _ ↦ by rw [fluxPotential_totalEnergy2D hcv hcp hp0 l
            (hu_adm _ _)]))
    rw [hvol]
    refine dgsem_global_entropy_rate_eq_zero hP isBdry mate etecNormalFlux
      (etecNonconsMat cp) qExt hmetric
      (fun l ↦ isNonconsEntropyConservative_etecFlux_totalEnergy hcv hcp hp0 l) hu_adm
      (fun _ _ ↦ rfl) (fun x _ ↦ hmate_invol x) (fun x _ ↦ hmate_wt x)
      (fun x _ ↦ hmate_norm x) (fun x _ ↦ hqExt_int x)
      etecNormalFlux_swap_neg (fun l uL uR ↦ etecNonconsMat_comm cp l uL uR) ?_
      (fun x hx ↦ by simp [isBdry] at hx)
    intro x _
    rw [hqExt_int x, etecNormalFlux_tadmor_totalEnergy_eq cp cv p0]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fluxPotential_totalEnergy2D hcv hcp hp0 l (hu_adm _ _),
      fluxPotential_totalEnergy2D hcv hcp hp0 l (hu_adm _ _)]
  exact ⟨hrate_s ▸ hasDerivAt_dgsem_thermoEntropy hP hcv hcp hp0 J Ja etecNormalFlux
      (etecNonconsMat cp) u dut qExt t hmetric hu_adm hdu hsde,
    hrate_E ▸ hasDerivAt_dgsem_totalEnergy hP hcv hcp hp0 J Ja etecNormalFlux
      (etecNonconsMat cp) u dut qExt t hmetric hu_adm hdu hsde⟩

/-! ### 2. Curvilinear Hydrostatic Well-Balancedness and Theorem 7.1 -/

private theorem dgsem_curvilinear_wellBalanced_of_rest {E P : ℕ} {cp cv p0 : ℝ}
    (isBdry : Fin E × Fin 2 × Fin 2 → Bool)
    (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
    (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    {S : Set (Fin 5 → ℝ)} (q : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hq : ∀ e idx, q e idx ∈ S) (hrest : ∀ u ∈ S, u 1 = 0 ∧ u 2 = 0)
    (hwbVol : ∀ l : Fin 2, ∀ uL ∈ S, ∀ uR ∈ S, etecFlux l uL uR + (2⁻¹ : ℝ) •
      (etecNonconsMat cp l uL uR *ᵥ (viPhysNonconsVec cp cv p0 l uR -
        viPhysNonconsVec cp cv p0 l uL)) = viPhysFlux l uL)
    (hfNum_zero : ∀ uL ∈ S, ∀ uR ∈ S, ∀ n : Fin 2 → ℝ, esNormalFlux cp cv p0 uL uR n = 0)
    (hHSurf_zero : ∀ l : Fin 2, ∀ uL ∈ S, ∀ uR ∈ S, etecNonconsMat cp l uL uR *ᵥ
      (viPhysNonconsVec cp cv p0 l uR - viPhysNonconsVec cp cv p0 l uL) = 0)
    (hqExt_int : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        q (mate x).1 (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2))
    (hqExt_bdry : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = true →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        mirroredWallState (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
          (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) :
    ∀ e, dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (q e) = 0 ∧
      dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0)
        (etecNonconsMat cp) (gllRefWeights P) (q e) (qExt e) = 0 := by
  intro e
  have hqExt_mem : ∀ α side j, qExt e α side j ∈ S := fun α side j ↦ by
    cases hb : isBdry (e, α, side)
    · rw [hqExt_int (e, α, side, j) hb]; exact hq _ _
    · rw [hqExt_bdry (e, α, side, j) hb,
        mirroredWallState_of_rest (hrest _ (hq _ _)).1 (hrest _ (hq _ _)).2]
      exact hq _ _
  exact dgsem_elem_wellBalanced_of_rest (hmetric e) (hq e) hqExt_mem hwbVol
    (fun l u hu ↦ viPhysFlux_eq_zero_of_rest (hrest u hu).1 (hrest u hu).2 l)
    hfNum_zero hHSurf_zero

/-- Local and global curvilinear well-balancedness on isothermal hydrostatic atmospheres
`isothermalRestSet2D cp cv p0 T0 C0` under interior pairing or slip-wall `mirroredWallState`
boundary conditions. -/
theorem dgsem_curvilinear_wellBalanced_isothermal {E P : ℕ} {cp cv p0 T0 C0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (isBdry : Fin E × Fin 2 × Fin 2 → Bool)
    (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
    (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (q : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hq : ∀ e idx, q e idx ∈ isothermalRestSet2D cp cv p0 T0 C0)
    (hqExt_int : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        q (mate x).1 (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2))
    (hqExt_bdry : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = true →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        mirroredWallState (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
          (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) :
    ∀ e, dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (q e) = 0 ∧
      dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0)
        (etecNonconsMat cp) (gllRefWeights P) (q e) (qExt e) = 0 :=
  dgsem_curvilinear_wellBalanced_of_rest isBdry mate Ja q qExt hmetric hq
    (fun _ h ↦ ⟨(mem_isothermalRestSet2D_iff.mp h).2.1, (mem_isothermalRestSet2D_iff.mp h).2.2.1⟩)
    (fun l ↦ (etecFlux_wellBalanced_isothermal hcv hcp hp0 l).1)
    (fun _ hL _ hR n ↦
      ((esNormalFlux_eq_zero_of_rest (θ0 := 0) (Pi0 := 0) hcv hcp hp0).1 _ hL _ hR n).2.1)
    (fun l _ hL _ hR ↦
      ((esNormalFlux_eq_zero_of_rest (θ0 := 0) (Pi0 := 0) hcv hcp hp0).1 _ hL _ hR 0).2.2 l)
    hqExt_int hqExt_bdry

/-- Local and global curvilinear well-balancedness on isentropic hydrostatic atmospheres
`isentropicRestSet2D cp cv p0 θ0 Pi0` under interior pairing or slip-wall `mirroredWallState`
boundary conditions. -/
theorem dgsem_curvilinear_wellBalanced_isentropic {E P : ℕ} {cp cv p0 θ0 Pi0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (isBdry : Fin E × Fin 2 × Fin 2 → Bool)
    (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
    (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (q : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
    (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hq : ∀ e idx, q e idx ∈ isentropicRestSet2D cp cv p0 θ0 Pi0)
    (hqExt_int : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        q (mate x).1 (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2))
    (hqExt_bdry : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = true →
      qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
        mirroredWallState (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
          (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) :
    ∀ e, dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (q e) = 0 ∧
      dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0)
        (etecNonconsMat cp) (gllRefWeights P) (q e) (qExt e) = 0 :=
  dgsem_curvilinear_wellBalanced_of_rest isBdry mate Ja q qExt hmetric hq
    (fun _ h ↦ ⟨(mem_isentropicRestSet2D_iff.mp h).2.1, (mem_isentropicRestSet2D_iff.mp h).2.2.1⟩)
    (fun l ↦ (etecFlux_wellBalanced_isentropic (hcv.trans hcp).ne' l).1)
    (fun _ hL _ hR n ↦
      ((esNormalFlux_eq_zero_of_rest (T0 := 0) (C0 := 0) hcv hcp hp0).2 _ hL _ hR n).2.1)
    (fun l _ hL _ hR ↦
      ((esNormalFlux_eq_zero_of_rest (T0 := 0) (C0 := 0) hcv hcp hp0).2 _ hL _ hR 0).2.2 l)
    hqExt_int hqExt_bdry

private lemma dut_zero_of_semidiscrete_zero {P : ℕ} {cp cv p0 : ℝ}
    {J : (Fin 2 → Fin (P + 1)) → ℝ} {Ja : Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ}
    {fNumDir : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 2 → ℝ) → Fin 5 → ℝ}
    {q dut : (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ}
    {qExt : Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ}
    (hvol : dgsemVolTerm Ja (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) q = 0)
    (hsurf : dgsemSurfTerm Ja viPhysFlux (viPhysNonconsVec cp cv p0) fNumDir (etecNonconsMat cp)
      (gllRefWeights P) q qExt = 0)
    (hsde : ∀ idx, J idx • dut idx + dgsemVolTerm Ja (viPhysNonconsVec cp cv p0) etecFlux
      (etecNonconsMat cp) q idx + dgsemSurfTerm Ja viPhysFlux (viPhysNonconsVec cp cv p0)
        fNumDir (etecNonconsMat cp) (gllRefWeights P) q qExt idx = 0)
    {idx : Fin 2 → Fin (P + 1)} (hJ : J idx ≠ 0) : dut idx = 0 := by
  have h := hsde idx
  rw [hvol, hsurf] at h
  simp only [Pi.zero_apply, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left hJ

/-- **Theorem 7.1**: On any multi-element curvilinear GLL mesh
whose discrete metric terms satisfy `SatisfiesMetricIdentities` and whose interior faces are paired
by `mate` (covering both periodic and slip-wall `mirroredWallState` boundary conditions), the
vector-invariant DGSEM semidiscretization using `(etecFlux, etecNonconsMat)` in the volume and
`(esNormalFlux, etecNonconsMat)` at element interfaces is:
1. Globally thermodynamic-entropy-stable (`HasDerivAt ... rate t` with `rate ≤ 0`);
2. Locally and globally well-balanced (`VOL = 0`, `SURF = 0`, and `∂_t u = 0` wherever `J ≠ 0`) on
   isothermal hydrostatic atmospheres `isothermalRestSet2D`; and
3. Locally and globally well-balanced on isentropic hydrostatic atmospheres
   `isentropicRestSet2D`. -/
theorem thm_dgsem_curvilinear {E P : ℕ} (hP : 1 ≤ P) {cp cv p0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (isBdry : Fin E × Fin 2 × Fin 2 → Bool)
    (mate : Fin E × Fin 2 × Fin 2 × Fin (P + 1) → Fin E × Fin 2 × Fin 2 × Fin (P + 1))
    (Ja : Fin E → Fin 2 → Fin 2 → (Fin 2 → Fin (P + 1)) → ℝ)
    (hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix P) (Ja e))
    (hmate_mem : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      isBdry ((mate x).1, (mate x).2.1, (mate x).2.2.1) = false)
    (hmate_invol : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false → mate (mate x) = x)
    (hmate_wt : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      gllRefWeights P (mate x).2.2.2 = gllRefWeights P x.2.2.2)
    (hmate_norm : ∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1),
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      outwardNormal2D (Ja (mate x).1) (mate x).2.1 (mate x).2.2.1 (faceNode2D P (mate x).2.1
        (mate x).2.2.1 (mate x).2.2.2) = -outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
          (faceNode2D P x.2.1 x.2.2.1 x.2.2.2)) :
    (∀ (J : Fin E → (Fin 2 → Fin (P + 1)) → ℝ)
        (u : Fin E → ℝ → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
        (dut : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
        (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ) (t : ℝ),
        (∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), isBdry (x.1, x.2.1, x.2.2.1) = false →
          qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
          u (mate x).1 t (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2)) →
        (∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), isBdry (x.1, x.2.1, x.2.2.1) = true →
          qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
          mirroredWallState (u x.1 t (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
            (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) →
        (∀ e idx, u e t idx ∈ admissibleAugSet2D) →
        (∀ e idx, HasDerivAt (fun τ ↦ u e τ idx) (dut e idx) t) →
        (∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0)
            etecFlux (etecNonconsMat cp) (u e t) idx + dgsemSurfTerm (Ja e) viPhysFlux
              (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0) (etecNonconsMat cp)
              (gllRefWeights P) (u e t) (qExt e) idx = 0) →
        let rate := ∑ e : Fin E, tensorInner (gllRefWeights P)
          (fun idx ↦ thermoEntropyVars cp cv p0 (u e t idx)) (fun idx ↦ J e idx • dut e idx)
        HasDerivAt (fun τ ↦ ∑ e : Fin E, tensorScalarInner (gllRefWeights P) (J e)
          (fun idx ↦ thermoEntropy2D cp cv p0 (u e τ idx))) rate t ∧ rate ≤ 0) ∧
    (∀ (T0 C0 : ℝ) (J : Fin E → (Fin 2 → Fin (P + 1)) → ℝ)
        (q dut : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
        (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ),
        (∀ e idx, q e idx ∈ isothermalRestSet2D cp cv p0 T0 C0) →
        (∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), isBdry (x.1, x.2.1, x.2.2.1) = false →
          qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
          q (mate x).1 (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2)) →
        (∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), isBdry (x.1, x.2.1, x.2.2.1) = true →
          qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
          mirroredWallState (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
            (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) →
        (∀ e, dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (q e)
            = 0 ∧ dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0)
              (esNormalFlux cp cv p0) (etecNonconsMat cp) (gllRefWeights P) (q e) (qExt e) = 0) ∧
          ((∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0)
              etecFlux (etecNonconsMat cp) (q e) idx + dgsemSurfTerm (Ja e) viPhysFlux
                (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0) (etecNonconsMat cp)
                (gllRefWeights P) (q e) (qExt e) idx = 0) →
            ∀ e idx, J e idx ≠ 0 → dut e idx = 0)) ∧
    (∀ (θ0 Pi0 : ℝ) (J : Fin E → (Fin 2 → Fin (P + 1)) → ℝ)
        (q dut : Fin E → (Fin 2 → Fin (P + 1)) → Fin 5 → ℝ)
        (qExt : Fin E → Fin 2 → Fin 2 → Fin (P + 1) → Fin 5 → ℝ),
        (∀ e idx, q e idx ∈ isentropicRestSet2D cp cv p0 θ0 Pi0) →
        (∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), isBdry (x.1, x.2.1, x.2.2.1) = false →
          qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
          q (mate x).1 (faceNode2D P (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2)) →
        (∀ x : Fin E × Fin 2 × Fin 2 × Fin (P + 1), isBdry (x.1, x.2.1, x.2.2.1) = true →
          qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
          mirroredWallState (q x.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))
            (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D P x.2.1 x.2.2.1 x.2.2.2))) →
        (∀ e, dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0) etecFlux (etecNonconsMat cp) (q e)
            = 0 ∧ dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec cp cv p0)
              (esNormalFlux cp cv p0) (etecNonconsMat cp) (gllRefWeights P) (q e) (qExt e) = 0) ∧
          ((∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec cp cv p0)
              etecFlux (etecNonconsMat cp) (q e) idx + dgsemSurfTerm (Ja e) viPhysFlux
                (viPhysNonconsVec cp cv p0) (esNormalFlux cp cv p0) (etecNonconsMat cp)
                (gllRefWeights P) (q e) (qExt e) idx = 0) →
            ∀ e idx, J e idx ≠ 0 → dut e idx = 0)) := by
  refine ⟨fun J u dut qExt t hqi hqb hadm hdu hsde ↦
      dgsem_curvilinear_thermoEntropy_stable hP hcv hcp hp0 isBdry mate J Ja u dut qExt t
        hmetric hmate_mem hmate_invol hmate_wt hmate_norm hqi hqb hadm hdu hsde,
    fun T0 C0 J q dut qExt hq hqi hqb ↦ ?_,
    fun θ0 Pi0 J q dut qExt hq hqi hqb ↦ ?_⟩
  · have hwb := dgsem_curvilinear_wellBalanced_isothermal hcv hcp hp0 isBdry mate Ja q qExt
      hmetric hq hqi hqb
    exact ⟨hwb, fun hsde e idx hJ ↦
      dut_zero_of_semidiscrete_zero (hwb e).1 (hwb e).2 (hsde e) hJ⟩
  · have hwb := dgsem_curvilinear_wellBalanced_isentropic hcv hcp hp0 isBdry mate Ja q qExt
      hmetric hq hqi hqb
    exact ⟨hwb, fun hsde e idx hJ ↦
      dut_zero_of_semidiscrete_zero (hwb e).1 (hwb e).2 (hsde e) hJ⟩

end Papers.arxiv_2610_05820
