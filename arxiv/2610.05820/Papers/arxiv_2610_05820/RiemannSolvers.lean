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

public import PaperLib.Analysis.Real.StolarskyMean
public import PaperLib.NumericalAnalysis.SummationByParts.NonconservativeFlux
public import Papers.arxiv_2610_05820.ConservativeAndStableFluxes
public import Papers.arxiv_2610_05820.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_05820.HydrostaticBalance

/-!
# Entropy-Stable and Well-Balanced Riemann Solvers and Slip-Wall Interface Fluxes

Numerical fluxes for 2D compressible Euler equations in vector-invariant and conservative forms
from `arXiv:2610.05820` (`2_vector_invariant_form.tex`, Subsection 5.2 and Sections 6–7):
`\label{th:ec_tec_wb}`, Remark 5.7, normal flux
`\eqref{eq:es_flux_normal}`, slip-wall boundary `\eqref{eq:wall_boundary_term}`, and
`etecNormalFlux`. Proved under standard Lean axioms. Source discrepancies: None.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2610_05820
open NumericalAnalysis.SummationByParts

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
private lemma fin5_ext {x y : Fin 5 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (h3 : x 3 = y 3) (h4 : x 4 = y 4) : x = y := by ext c; fin_cases c <;> assumption
private lemma vecNorm2D_basis : vecNorm2D ![1, 0] = 1 ∧ vecNorm2D ![0, 1] = 1 :=
  ⟨by rw [vecNorm2D_apply]; norm_num, by rw [vecNorm2D_apply]; norm_num⟩
private lemma etecFlux_eq_tecFlux (j : Fin 2) : etecFlux j = tecFlux etecThetaFlux j := by
  ext uL uR c; rw [etecFlux_apply]
private lemma etecNonconsMat_eq_tecNonconsMat (cp : ℝ) (j : Fin 2) :
    etecNonconsMat cp j = tecNonconsMat cp etecThetaFlux j := by
  ext uL uR r c; rw [etecNonconsMat_apply]
private lemma rest_iso {cp cv p0 T0 C0 : ℝ} {u : Fin 5 → ℝ}
    (h : u ∈ isothermalRestSet2D cp cv p0 T0 C0) : u 1 = 0 ∧ u 2 = 0 :=
  ⟨(mem_isothermalRestSet2D_iff.mp h).2.1, (mem_isothermalRestSet2D_iff.mp h).2.2.1⟩
private lemma rest_isen {cp cv p0 θ0 Pi0 : ℝ} {u : Fin 5 → ℝ}
    (h : u ∈ isentropicRestSet2D cp cv p0 θ0 Pi0) : u 1 = 0 ∧ u 2 = 0 :=
  ⟨(mem_isentropicRestSet2D_iff.mp h).2.1, (mem_isentropicRestSet2D_iff.mp h).2.2.1⟩
private lemma etecNonconsMat_mulVec_zero_three (cp cv p0 : ℝ) (l : Fin 2) (uL uR : Fin 5 → ℝ) :
    (etecNonconsMat cp l uL uR *ᵥ (viPhysNonconsVec cp cv p0 l uR -
      viPhysNonconsVec cp cv p0 l uL)) 0 = 0 ∧ (etecNonconsMat cp l uL uR *ᵥ
      (viPhysNonconsVec cp cv p0 l uR - viPhysNonconsVec cp cv p0 l uL)) 3 = 0 := by
  rw [etecNonconsMat_apply, tecNonconsMat_apply]
  exact ⟨viNonconsMatFrom_mulVec_zero .., viNonconsMatFrom_mulVec_three ..⟩
private lemma mem_adm5 {a b c d e : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (![a, b, c, d, e] : Fin 5 → ℝ) ∈ admissibleAugSet2D :=
  mem_admissibleAugSet2D_iff.mpr ⟨by simpa using ha, by simpa using hd⟩
private def IsViHydrostaticRest (cp cv p0 : ℝ) (S : Set (Fin 5 → ℝ)) : Prop :=
  (∀ u ∈ S, u 1 = 0 ∧ u 2 = 0) ∧ ∀ uL ∈ S, ∀ uR ∈ S, cp * etecThetaFlux uL uR * twoPointJump
    (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3)) +
    twoPointJump (uL 4) (uR 4) = 0
private lemma iso_hydro {cp cv p0 T0 C0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) :
    IsViHydrostaticRest cp cv p0 (isothermalRestSet2D cp cv p0 T0 C0) :=
  ⟨fun _ hu ↦ rest_iso hu, fun _ huL _ huR ↦ lemma_wb_temperature hcv hcp hp0 huL huR⟩
private lemma isen_hydro {cp cv p0 θ0 Pi0 : ℝ} (hcp_ne : cp ≠ 0) :
    IsViHydrostaticRest cp cv p0 (isentropicRestSet2D cp cv p0 θ0 Pi0) :=
  ⟨fun _ hu ↦ rest_isen hu, fun _ huL _ huR ↦ lemma_wb_theta_etecThetaFlux hcp_ne huL huR⟩

private lemma vi_wb_core {cp cv p0 : ℝ} {S : Set (Fin 5 → ℝ)}
    (hS : IsViHydrostaticRest cp cv p0 S) :
    (∀ j : Fin 2, (∀ uL ∈ S, ∀ uR ∈ S, etecNonconsMat cp j uL uR *ᵥ
        (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL) = 0) ∧
      (∀ uL ∈ S, ∀ uR ∈ S, etecFlux j uL uR + (2⁻¹ : ℝ) • (etecNonconsMat cp j uL uR *ᵥ
        (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL)) = viPhysFlux j uL) ∧
      (∀ uL ∈ S, ∀ uC ∈ S, ∀ uR ∈ S, fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j)
        (etecFlux j) (etecNonconsMat cp j) uL uC uR = 0)) ∧
    (∀ j : Fin 2, (∀ uL ∈ S, ∀ uR ∈ S, esWbInterfaceVel cp cv p0 j uL uR = 0 ∧
        esWbFlux cp cv p0 j uL uR = 0) ∧
      (∀ uL ∈ S, ∀ uR ∈ S, esWbFlux cp cv p0 j uL uR + (2⁻¹ : ℝ) • (etecNonconsMat cp j uL uR *ᵥ
        (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL)) = viPhysFlux j uL) ∧
      (∀ uL ∈ S, ∀ uC ∈ S, ∀ uR ∈ S, fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j)
        (esWbFlux cp cv p0 j) (etecNonconsMat cp j) uL uC uR = 0)) ∧
    (∀ uL ∈ S, ∀ uR ∈ S, ∀ n : Fin 2 → ℝ, esNormalInterfaceVel cp cv p0 uL uR n = 0 ∧
      esNormalFlux cp cv p0 uL uR n = 0 ∧ ∀ l : Fin 2, etecNonconsMat cp l uL uR *ᵥ
        (viPhysNonconsVec cp cv p0 l uR - viPhysNonconsVec cp cv p0 l uL) = 0) := by
  have het : ∀ j : Fin 2, _ := fun j ↦ by
    have hf : ∀ uL ∈ S, ∀ uR ∈ S, tecFlux etecThetaFlux j uL uR = 0 := fun uL huL uR huR ↦ by
      rcases fin2_cases j with rfl | rfl <;> refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;>
        simp [(hS.1 uL huL).1, (hS.1 uL huL).2, (hS.1 uR huR).1, (hS.1 uR huR).2]
    have hwb := lemma_wb (cp := cp) (cv := cv) (p0 := p0) (j := j) (θNum := etecThetaFlux)
      (v1Num := densityWeightedVel 0) (v3Num := densityWeightedVel 1) hS.1 hf (fun uL huL uR huR ↦
      by simp [(hS.1 uL huL).1, (hS.1 uR huR).1]) (fun uL huL uR huR ↦ by
      simp [(hS.1 uL huL).2, (hS.1 uR huR).2]) hS.2
    rwa [← etecFlux_eq_tecFlux j, show (fun uL uR ↦ viNonconsMatFrom cp j (densityWeightedVel 0
      uL uR) (densityWeightedVel 1 uL uR) (etecThetaFlux uL uR)) = etecNonconsMat cp j from by
      ext uL uR r c; rw [etecNonconsMat_apply, tecNonconsMat_apply]] at hwb
  have hjump : ∀ uL ∈ S, ∀ uR ∈ S, twoPointJump (uL 4) (uR 4) = -(cp * etecThetaFlux uL uR *
      twoPointJump (exnerPressure cp cv p0 (uL 3)) (exnerPressure cp cv p0 (uR 3))) :=
    fun uL huL uR huR ↦ by linarith [hS.2 uL huL uR huR]
  refine ⟨het, fun j ↦ ?_, fun uL huL uR huR n ↦ ?_⟩
  · have hv : ∀ uL ∈ S, ∀ uR ∈ S, esWbInterfaceVel cp cv p0 j uL uR = 0 := fun uL huL uR huR ↦ by
      rcases fin2_cases j with rfl | rfl <;> simp only [esWbInterfaceVel_apply, dirVel2D_zero,
        dirVel2D_one, (hS.1 uL huL).1, (hS.1 uL huL).2, (hS.1 uR huR).1, (hS.1 uR huR).2,
        twoPointMean_self, hjump uL huL uR huR] <;> ring
    have hf : ∀ uL ∈ S, ∀ uR ∈ S, esWbFlux cp cv p0 j uL uR = 0 := fun uL huL uR huR ↦ by
      rcases fin2_cases j with rfl | rfl <;> refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp only [
        esWbFlux_zero, esWbFlux_one, esWbFlux_two, esWbFlux_three, esWbFlux_four, hv uL huL uR huR,
        upwindDensityFlux_zero, zero_mul, (hS.1 uL huL).1, (hS.1 uL huL).2, (hS.1 uR huR).1,
        (hS.1 uR huR).2, twoPointMean_self, mul_zero, twoPointJump_self, kineticEnergy2D_apply,
        sub_zero, Pi.zero_apply, ↓reduceIte, one_ne_zero] <;> norm_num
    exact ⟨fun uL huL uR huR ↦ ⟨hv uL huL uR huR, hf uL huL uR huR⟩, fun uL huL uR huR ↦ by
      rw [hf uL huL uR huR, (het j).1 uL huL uR huR, smul_zero, add_zero,
        viPhysFlux_eq_zero_of_rest (hS.1 uL huL).1 (hS.1 uL huL).2 j], fun uL huL uC huC uR huR ↦
      by rw [fvNonconsFluxDiff_apply, hf uC huC uR huR, hf uL huL uC huC, (het j).1 uC huC uR huR,
        (het j).1 uL huL uC huC, sub_zero, add_zero, smul_zero, add_zero]⟩
  · have hL := hS.1 uL huL; have hR := hS.1 uR huR
    have hvInt : esNormalInterfaceVel cp cv p0 uL uR n = 0 := by rw [esNormalInterfaceVel_apply,
      hL.1, hL.2, hR.1, hR.2, twoPointMean_self, hjump uL huL uR huR]; ring
    refine ⟨hvInt, fin5_ext ?_ ?_ ?_ ?_ ?_, fun l ↦ (het l).1 uL huL uR huR⟩ <;> simp only [
      esNormalFlux_zero, esNormalFlux_one, esNormalFlux_two, esNormalFlux_three, esNormalFlux_four,
      hvInt, upwindDensityFlux_zero, zero_mul, hL.1, hL.2, hR.1, hR.2, twoPointMean_self,
      mul_zero, twoPointJump_self, kineticEnergy2D_apply, add_zero, sub_zero, Pi.zero_apply] <;>
      norm_num

/-! ### 1. Simultaneous EC, TEC, and Well-Balancedness of `etecFlux` -/

/-- Well-balancedness of `(etecFlux j, etecNonconsMat cp j)` on isothermal atmospheres at rest. -/
theorem etecFlux_wellBalanced_isothermal {cp cv p0 T0 C0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) : let I := isothermalRestSet2D cp cv p0 T0 C0
    (∀ uL ∈ I, ∀ uR ∈ I, etecFlux j uL uR + (2⁻¹ : ℝ) • (etecNonconsMat cp j uL uR *ᵥ
      (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL)) = viPhysFlux j uL) ∧
    (∀ uL ∈ I, ∀ uC ∈ I, ∀ uR ∈ I, fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) (etecFlux j)
      (etecNonconsMat cp j) uL uC uR = 0) :=
  ((vi_wb_core (iso_hydro hcv hcp hp0)).1 j).2

/-- Well-balancedness of `(etecFlux j, etecNonconsMat cp j)` on isentropic atmospheres at rest. -/
theorem etecFlux_wellBalanced_isentropic {cp cv p0 θ0 Pi0 : ℝ} (hcp_ne : cp ≠ 0) (j : Fin 2) :
    let J := isentropicRestSet2D cp cv p0 θ0 Pi0
    (∀ uL ∈ J, ∀ uR ∈ J, etecFlux j uL uR + (2⁻¹ : ℝ) • (etecNonconsMat cp j uL uR *ᵥ
      (viPhysNonconsVec cp cv p0 j uR - viPhysNonconsVec cp cv p0 j uL)) = viPhysFlux j uL) ∧
    (∀ uL ∈ J, ∀ uC ∈ J, ∀ uR ∈ J, fvNonconsFluxDiff (viPhysNonconsVec cp cv p0 j) (etecFlux j)
      (etecNonconsMat cp j) uL uC uR = 0) :=
  ((vi_wb_core (isen_hydro hcp_ne)).1 j).2

/-- `(etecFlux j, etecNonconsMat cp j)` is consistent, symmetric, TEC, EC, and WB on rest sets. -/
theorem thm_ec_tec_wb {cp cv p0 T0 C0 θ0 Pi0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (j : Fin 2) : let g := viPhysNonconsVec cp cv p0 j; let H := etecNonconsMat cp j
    let f := etecFlux j; let wb := fun S ↦ (∀ uL ∈ S, ∀ uR ∈ S, f uL uR + (2⁻¹ : ℝ) • (H uL uR *ᵥ
      (g uR - g uL)) = viPhysFlux j uL) ∧ (∀ uL ∈ S, ∀ uC ∈ S, ∀ uR ∈ S, fvNonconsFluxDiff g f H uL
      uC uR = 0)
    (IsConsistentFlux admissibleAugSet2D (viPhysFlux j) f ∧ IsSymmetricFlux admissibleAugSet2D f ∧
      IsConsistentFlux admissibleAugSet2D (viPhysNonconsMat cp j) H ∧ IsSymmetricFlux
      admissibleAugSet2D H) ∧ IsNonconsEntropyConservative admissibleAugSet2D (viPhysFlux j)
      (totalEnergyFlux2D cp cv p0 j) (totalEnergyEntropyVars cp cv p0) (viPhysNonconsMat cp j) g f
      H ∧ IsNonconsEntropyConservative admissibleAugSet2D (viPhysFlux j) (thermoEntropyFlux2D cp cv
      p0 j) (thermoEntropyVars cp cv p0) (viPhysNonconsMat cp j) g f H ∧
    wb (isothermalRestSet2D cp cv p0 T0 C0) ∧ wb (isentropicRestSet2D cp cv p0 θ0 Pi0) := by
  have hT := isNonconsEntropyConservative_etecFlux_totalEnergy hcv hcp hp0 j
  exact ⟨⟨hT.isConsistent_flux, hT.isSymmetric_flux, hT.isConsistent_mat, hT.isSymmetric_mat⟩, hT,
    isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 j, etecFlux_wellBalanced_isothermal
    hcv hcp hp0 j, etecFlux_wellBalanced_isentropic (hcv.trans hcp).ne' j⟩

/-! ### 2. Impossibility of Simultaneous Isothermal and Isentropic WB in Conservative Form -/

/-- Consistent, symmetric, WB conservative flux on `S` forces `⟦p⟧ + ρNum * ⟦φ⟧ = 0`. -/
theorem consGravity_wb_unique_densityMean {cp cv p0 : ℝ} (j : Fin 2) {S : Set (Fin 5 → ℝ)}
    {fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ)} {ρNum : ℝ → ℝ → ℝ}
    (hcf : IsConsistentFlux S (consPhysFlux cp cv p0 j) fNum) (hsf : IsSymmetricFlux S fNum)
    (hsH : IsSymmetricFlux S (fun a b ↦ consGravityMatFrom j (ρNum (a 0) (b 0))))
    (hwb : ∀ qL ∈ S, ∀ qC ∈ S, ∀ qR ∈ S, fvNonconsFluxDiff consPhysGravityVec fNum (fun a b ↦
      consGravityMatFrom j (ρNum (a 0) (b 0))) qL qC qR = 0) {qL qR : Fin 5 → ℝ} (hqL : qL ∈ S)
    (hqR : qR ∈ S) (hrestL : qL 1 = 0 ∧ qL 2 = 0) (hrestR : qR 1 = 0 ∧ qR 2 = 0) :
    twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) +
      ρNum (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4) = 0 := by
  have heq := (fvNonconsFluxDiff_eq_zero_iff hcf hsf hsH).mp hwb
  have hsymF := hsf.apply hqR hqL; have hsymH := hsH.apply hqR hqL
  rcases fin2_cases j with rfl | rfl
  · have hL := congr_fun (heq qL hqL qR hqR) 1; have hR := congr_fun (heq qR hqR qL hqL) 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, consGravityMatFrom_mulVec_one, ↓reduceIte,
      Pi.sub_apply, consPhysGravityVec_zero, consPhysFlux_one, hrestL.1, hrestR.1, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add] at hL hR
    rw [hsymF, show ρNum (qR 0) (qL 0) = ρNum (qL 0) (qR 0) from by
      simpa using congr_fun (congr_fun hsymH 1) 0] at hR
    rw [twoPointJump_apply, twoPointJump_apply]; linarith
  · have hL := congr_fun (heq qL hqL qR hqR) 2; have hR := congr_fun (heq qR hqR qL hqL) 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, consGravityMatFrom_mulVec_two,
      one_ne_zero, ↓reduceIte, Pi.sub_apply, consPhysGravityVec_zero, consPhysFlux_two, hrestL.2,
      hrestR.2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
      at hL hR
    rw [hsymF, show ρNum (qR 0) (qL 0) = ρNum (qL 0) (qR 0) from by
      simpa using congr_fun (congr_fun hsymH 2) 0] at hR
    rw [twoPointJump_apply, twoPointJump_apply]; linarith

/-- No consistent symmetric conservative-form gravity mean can be simultaneously WB on both
isothermal and isentropic atmospheres. -/
theorem remark_conservative_no_simultaneous_wb {cp cv p0 T0 C0 θ0 Pi0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (hT0 : 0 < T0) (hθ0 : 0 < θ0) (j : Fin 2)
    (ρMean : ℝ → ℝ → ℝ) (hρ_sym : ∀ a b : ℝ, 0 < a → 0 < b → ρMean a b = ρMean b a)
    (fNum : (Fin 5 → ℝ) → (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hcfIso : IsConsistentFlux (isothermalRestSet2D cp cv p0 T0 C0) (consPhysFlux cp cv p0 j) fNum)
    (hsfIso : IsSymmetricFlux (isothermalRestSet2D cp cv p0 T0 C0) fNum)
    (hcfIsen : IsConsistentFlux (isentropicRestSet2D cp cv p0 θ0 Pi0) (consPhysFlux cp cv p0 j)
      fNum) (hsfIsen : IsSymmetricFlux (isentropicRestSet2D cp cv p0 θ0 Pi0) fNum) :
    let HNum := fun a b : Fin 5 → ℝ ↦ consGravityMatFrom j (ρMean (a 0) (b 0))
    let I := isothermalRestSet2D cp cv p0 T0 C0; let J := isentropicRestSet2D cp cv p0 θ0 Pi0
    ¬ ((∀ qL ∈ I, ∀ qC ∈ I, ∀ qR ∈ I, fvNonconsFluxDiff consPhysGravityVec fNum HNum qL qC qR = 0)
      ∧ (∀ qL ∈ J, ∀ qC ∈ J, ∀ qR ∈ J,
        fvNonconsFluxDiff consPhysGravityVec fNum HNum qL qC qR = 0)) := by
  rintro HNum I J ⟨hwbIso, hwbIsen⟩
  let q := mkIsothermalRestState cp cv p0 T0 1 (-C0)
  have hmem (z : ℝ) : q z ∈ I := by
    have hm := mkIsothermalRestState_mem (φ0 := -C0) hcv hcp hp0 hT0 zero_lt_one z
    rwa [show cp * T0 * Real.log 1 - -C0 = C0 by simp] at hm
  have hq0 := hmem 0; have hq1 := hmem 1
  have hinj := mkIsothermalRestState_injective_of_ne (φ0 := -C0) hcv hcp hp0 hT0 zero_lt_one
    (zero_ne_one : (0 : ℝ) ≠ 1)
  have ha := (mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp hq0).1).1
  have hb := (mem_admissibleAugSet2D_iff.mp (mem_isothermalRestSet2D_iff.mp hq1).1).1
  have hsymH : ∀ S, (∀ u ∈ S, u ∈ admissibleAugSet2D) → IsSymmetricFlux S HNum :=
    fun S hS a ha b hb ↦ by dsimp only [HNum]; rw [hρ_sym _ _
      (mem_admissibleAugSet2D_iff.mp (hS a ha)).1 (mem_admissibleAugSet2D_iff.mp (hS b hb)).1]
  have hρ_log : ρMean (q 0 0) (q 1 0) = Real.logMean (q 0 0) (q 1 0) := mul_right_cancel₀
    (b := twoPointJump (q 0 4) (q 1 4))
    (by rw [twoPointJump_apply]; exact sub_ne_zero.mpr hinj.2.2.2.symm) (by
      linarith [consGravity_wb_unique_densityMean j hcfIso hsfIso
        (hsymH I fun _ h ↦ (mem_isothermalRestSet2D_iff.mp h).1) hwbIso hq0 hq1 (rest_iso hq0)
        (rest_iso hq1), isothermal_conservative_pressure_jump hcv hcp hp0 hq0 hq1])
  let R := gasConst cp cv; have hR_pos := gasConst_pos hcp
  let φ_of : ℝ → ℝ := fun ρ ↦ cp * θ0 * (Pi0 - (ρ * θ0 * R / p0) ^ (R / cv))
  have hφ_lt (ρ : ℝ) (hρ : 0 < ρ) : φ_of ρ < cp * θ0 * Pi0 := by
    have := Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos hρ hθ0) hR_pos) hp0) (R / cv)
    have := mul_pos (hcv.trans hcp) hθ0; dsimp only [φ_of]; nlinarith
  have hmk_ρ (ρ : ℝ) (hρ : 0 < ρ) : mkIsentropicRestState cp cv p0 θ0 Pi0 (φ_of ρ) 0 = ρ := by
    have hcpθ := (mul_pos (hcv.trans hcp) hθ0).ne'; have hR : R ≠ 0 := hR_pos.ne'
    rw [mkIsentropicRestState_zero, show Pi0 - φ_of ρ / (cp * θ0) = (ρ * θ0 * R / p0) ^ (R / cv)
        from by dsimp only [φ_of]; rw [mul_div_cancel_left₀ _ hcpθ]; ring, ← Real.rpow_mul
      (div_pos (mul_pos (mul_pos hρ hθ0) hR_pos) hp0).le, show R / cv * (cv / gasConst cp cv) =
      1 from by change R / cv * (cv / R) = 1; rw [div_mul_div_cancel₀ hcv.ne', div_self hR],
      Real.rpow_one]
    have := hp0.ne'; have := hθ0.ne'; change (p0 / R) * (ρ * θ0 * R / p0) / θ0 = ρ; field_simp
  let q' := mkIsentropicRestState cp cv p0 θ0 Pi0
  have hqL' := mkIsentropicRestState_mem hcv hcp hp0 hθ0 (hφ_lt _ ha)
  have hqR' := mkIsentropicRestState_mem hcv hcp hp0 hθ0 (hφ_lt _ hb)
  have hφ_isen : twoPointJump (q' (φ_of (q 0 0)) 4) (q' (φ_of (q 1 0)) 4) ≠ 0 := fun heq ↦
    hinj.1 <| by
      rw [twoPointJump_apply, sub_eq_zero] at heq
      exact (hmk_ρ _ ha).symm.trans ((congr_fun (show q' (φ_of (q 0 0)) = q' (φ_of (q 1 0)) by
        dsimp only [q']; rw [show φ_of (q 0 0) = φ_of (q 1 0) by
          simpa only [q', mkIsentropicRestState_four] using heq.symm]) 0).trans (hmk_ρ _ hb))
  have hρ_stol : ρMean (q 0 0) (q 1 0) =
      Real.stolarskyDiffMean (heatRatio cp cv) (q 0 0) (q 1 0) :=
    mul_right_cancel₀ hφ_isen (by
      have h1 := consGravity_wb_unique_densityMean j hcfIsen hsfIsen
        (hsymH J fun _ h ↦ (mem_isentropicRestSet2D_iff.mp h).1) hwbIsen hqL' hqR'
        (rest_isen hqL') (rest_isen hqR')
      have h2 := isentropic_conservative_pressure_jump hcv hcp hp0 hqL' hqR'
      rw [hmk_ρ _ ha, hmk_ρ _ hb] at h1 h2; linarith)
  have hlt := (Real.logMean_eq_logarithmicMean_of_pos ha hb).trans_lt
    (Real.logarithmicMean_lt_stolarskyDiffMean (one_lt_heatRatio hcv hcp) ha.le hb.le hinj.1)
  linarith

/-! ### 3. Vector-Invariant Entropy-Stable and Well-Balanced Solver `esWbFlux` -/

/-- Consistency of `esWbFlux cp cv p0 j` with `viPhysFlux j` on `admissibleAugSet2D`. -/
theorem isConsistentFlux_esWbFlux (cp cv p0 : ℝ) (j : Fin 2) :
    IsConsistentFlux admissibleAugSet2D (viPhysFlux j) (esWbFlux cp cv p0 j) := by
  rw [isConsistentFlux_iff]; intro u hu
  have hρ : u 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).1.ne'
  refine fin5_ext (by simp [esWbFlux_zero]) (by rcases fin2_cases j with rfl | rfl <;> simp)
    (by rcases fin2_cases j with rfl | rfl <;> simp) ?_ (by rw [esWbFlux_four, viPhysFlux_four])
  rw [esWbFlux_three]; dsimp only
  rw [esWbInterfaceVel_self, upwindDensityFlux_self, esThetaFluxVal_self, viPhysFlux_three,
    potentialTemp_apply]; field_simp

/-- On both isothermal and isentropic rest manifolds, `esWbInterfaceVel` and `esWbFlux` vanish. -/
theorem esWbFlux_eq_zero_of_rest {cp cv p0 T0 C0 θ0 Pi0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (j : Fin 2) :
    (∀ uL ∈ isothermalRestSet2D cp cv p0 T0 C0, ∀ uR ∈ isothermalRestSet2D cp cv p0 T0 C0,
      esWbInterfaceVel cp cv p0 j uL uR = 0 ∧ esWbFlux cp cv p0 j uL uR = 0) ∧
    (∀ uL ∈ isentropicRestSet2D cp cv p0 θ0 Pi0, ∀ uR ∈ isentropicRestSet2D cp cv p0 θ0 Pi0,
      esWbInterfaceVel cp cv p0 j uL uR = 0 ∧ esWbFlux cp cv p0 j uL uR = 0) :=
  ⟨((vi_wb_core (iso_hydro hcv hcp hp0)).2.1 j).1,
    ((vi_wb_core (isen_hydro (hcv.trans hcp).ne')).2.1 j).1⟩

/-- `(esWbFlux cp cv p0 j, etecNonconsMat cp j)` is thermodynamic-entropy-stable and WB. -/
theorem thm_es_wb {cp cv p0 T0 C0 θ0 Pi0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (j : Fin 2) : let g := viPhysNonconsVec cp cv p0 j; let H := etecNonconsMat cp j
    let f := esWbFlux cp cv p0 j; let wb := fun S ↦ (∀ uL ∈ S, ∀ uR ∈ S, f uL uR + (2⁻¹ : ℝ) •
      (H uL uR *ᵥ (g uR - g uL)) = viPhysFlux j uL) ∧ (∀ uL ∈ S, ∀ uC ∈ S, ∀ uR ∈ S,
      fvNonconsFluxDiff g f H uL uC uR = 0)
    (IsNonconsEntropyStable admissibleAugSet2D (viPhysFlux j) (thermoEntropyFlux2D cp cv p0 j)
        (thermoEntropyVars cp cv p0) (viPhysNonconsMat cp j) g f H ∧
      (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        let θL := potentialTemp (uL 0) (uL 3); let θR := potentialTemp (uR 0) (uR 3)
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) g f H uL uR = -(heatRatio cp cv /
          (heatRatio cp cv - 1)) * (min θL θR / (2 * twoPointMean θL θR)) *
          (twoPointJump θL θR ^ 2 / (θL * θR)) * |f uL uR 0|) ∧
      (∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D,
        let θL := potentialTemp (uL 0) (uL 3); let θR := potentialTemp (uR 0) (uR 3)
        esThetaFluxVal θL θR (f uL uR 0) ∈ Set.Icc (min θL θR) (max θL θR)) ∧
      (∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ, IsConsistentFlux admissibleAugSet2D
        (thermoEntropyFlux2D cp cv p0 j) Fhat ∧ ∀ uL ∈ admissibleAugSet2D,
        ∀ uC ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, Fhat uC uR - Fhat uL uC ≤
          thermoEntropyVars cp cv p0 uC ⬝ᵥ fvNonconsFluxDiff g f H uL uC uR)) ∧
    wb (isothermalRestSet2D cp cv p0 T0 C0) ∧ wb (isentropicRestSet2D cp cv p0 θ0 Pi0) := by
  have hcf := isConsistentFlux_esWbFlux cp cv p0 j
  have hf3 : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, esWbFlux cp cv p0 j uL uR 3 =
      esWbFlux cp cv p0 j uL uR 0 * esThetaFluxVal (potentialTemp (uL 0) (uL 3))
        (potentialTemp (uR 0) (uR 3)) (esWbFlux cp cv p0 j uL uR 0) := fun uL huL uR huR ↦ by
    rw [esWbFlux_three, esWbFlux_zero]; dsimp only; rw [esThetaFluxVal_upwindDensityFlux
      (mem_admissibleAugSet2D_iff.mp huL).1 (mem_admissibleAugSet2D_iff.mp huR).1]
  have hH : ∀ uL ∈ admissibleAugSet2D, ∀ uR ∈ admissibleAugSet2D, ∀ col : Fin 3,
      etecNonconsMat cp j uL uR 0 col = 0 ∧ etecNonconsMat cp j uL uR 3 col = 0 :=
    fun _ _ _ _ c ↦ by rw [etecNonconsMat_apply, tecNonconsMat_apply]; exact
      ⟨viNonconsMatFrom_row_zero cp j _ _ _ c, viNonconsMatFrom_row_three cp j _ _ _ c⟩
  have hes := thm_es (HNum := etecNonconsMat cp j) hcv hcp hp0 j hcf (by
    rw [etecNonconsMat_eq_tecNonconsMat]
    exact isConsistentFlux_tecNonconsMat cp j (fun u _ ↦ etecThetaFlux_self u)) hf3 hH
  exact ⟨⟨hes.1, hes.2.1, hes.2.2, fv_thermoEntropy_stable_of_esThetaFluxVal hcv hcp hp0 j
      (fun u hu ↦ by rw [hcf.apply hu, viPhysFlux_zero]) hf3 hH⟩,
    ((vi_wb_core (iso_hydro hcv hcp hp0)).2.1 j).2,
    ((vi_wb_core (isen_hydro (hcv.trans hcp).ne')).2.1 j).2⟩

/-! ### 4. Conservative-Form Entropy-Stable and Well-Balanced Solver `esWbConsFlux` -/

/-- Consistency of `esWbConsFlux cp cv p0 ρMean j` with `consPhysFlux cp cv p0 j`. -/
theorem isConsistentFlux_esWbConsFlux (cp cv p0 : ℝ) (ρMean : ℝ → ℝ → ℝ) (j : Fin 2) :
    IsConsistentFlux admissibleAugSet2D (consPhysFlux cp cv p0 j)
      (esWbConsFlux cp cv p0 ρMean j) := by
  rw [isConsistentFlux_iff]; intro q hq
  have hρ : q 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hq).1.ne'
  have hv : esWbConsInterfaceVel cp cv p0 ρMean j q q = dirVel2D j (q 1 / q 0) (q 2 / q 0) :=
    by simp
  have hp : esWbConsPressure cp cv p0 j q q = pressure cp cv p0 (q 3) := by simp
  refine fin5_ext ?_ ?_ ?_ ?_ (by rw [esWbConsFlux_four, consPhysFlux_four])
  · rw [esWbConsFlux_zero, hv, upwindDensityFlux_self, consPhysFlux_zero]
    rcases fin2_cases j with rfl | rfl <;> simp [mul_div_cancel₀ _ hρ]
  · rw [esWbConsFlux_one]; dsimp only; rw [hv, hp, upwindDensityFlux_self, consPhysFlux_one]
    rcases fin2_cases j with rfl | rfl <;> simp <;> ring
  · rw [esWbConsFlux_two]; dsimp only; rw [hv, hp, upwindDensityFlux_self, consPhysFlux_two]
    rcases fin2_cases j with rfl | rfl <;> simp <;> ring
  · rw [esWbConsFlux_three]; dsimp only; rw [hv, upwindDensityFlux_self, esThetaFluxVal_self,
      consPhysFlux_three, potentialTemp_apply]
    rcases fin2_cases j with rfl | rfl <;> (simp only [dirVel2D_zero, dirVel2D_one]; field_simp)

/-- Consistency of `consGravityMatFrom j (ρMean (qL 0) (qR 0))` with `consPhysGravityMat j`. -/
theorem isConsistentFlux_consGravityMatFrom (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    (hρ_cons : ∀ ρ : ℝ, 0 < ρ → ρMean ρ ρ = ρ) :
    IsConsistentFlux admissibleAugSet2D (consPhysGravityMat j)
      (fun qL qR ↦ consGravityMatFrom j (ρMean (qL 0) (qR 0))) := fun q hq ↦ by
  dsimp only; rw [consPhysGravityMat_apply, hρ_cons (q 0) (mem_admissibleAugSet2D_iff.mp hq).1]

/-- Thermodynamic entropy stability and FV inequality for `(esWbConsFlux, consGravityMatFrom)`. -/
theorem esWbConsFlux_entropyStable {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0)
    (ρMean : ℝ → ℝ → ℝ) (j : Fin 2) (hρ_cons : ∀ ρ : ℝ, 0 < ρ → ρMean ρ ρ = ρ) :
    let HNum := fun qL qR : Fin 5 → ℝ ↦ consGravityMatFrom j (ρMean (qL 0) (qR 0))
    let fNum := esWbConsFlux cp cv p0 ρMean j
    IsNonconsEntropyStable admissibleAugSet2D (consPhysFlux cp cv p0 j)
        (consThermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0)
        (consPhysGravityMat j) consPhysGravityVec fNum HNum ∧
      (∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
        let θL := potentialTemp (qL 0) (qL 3); let θR := potentialTemp (qR 0) (qR 3)
        nonconsTadmorLHS (thermoEntropyVars cp cv p0) consPhysGravityVec fNum HNum qL qR =
          -(heatRatio cp cv / (heatRatio cp cv - 1)) * (min θL θR / (2 * twoPointMean θL θR)) *
          (twoPointJump θL θR ^ 2 / (θL * θR)) * |fNum qL qR 0|) ∧
      (∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
        let θL := potentialTemp (qL 0) (qL 3); let θR := potentialTemp (qR 0) (qR 3)
        esThetaFluxVal θL θR (fNum qL qR 0) ∈ Set.Icc (min θL θR) (max θL θR)) ∧
      (∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ, IsConsistentFlux admissibleAugSet2D
        (consThermoEntropyFlux2D cp cv p0 j) Fhat ∧ ∀ qL ∈ admissibleAugSet2D,
        ∀ qC ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, Fhat qC qR - Fhat qL qC ≤
          thermoEntropyVars cp cv p0 qC ⬝ᵥ fvNonconsFluxDiff consPhysGravityVec fNum HNum qL qC qR)
      := by
  intro HNum fNum
  have hcf := isConsistentFlux_esWbConsFlux cp cv p0 ρMean j
  have hf3 : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, fNum qL qR 3 = fNum qL qR 0 *
      esThetaFluxVal (potentialTemp (qL 0) (qL 3)) (potentialTemp (qR 0) (qR 3))
        (fNum qL qR 0) := fun qL hqL qR hqR ↦ by
    dsimp only [fNum]; rw [esWbConsFlux_three, esWbConsFlux_zero]; dsimp only
    rw [esThetaFluxVal_upwindDensityFlux (mem_admissibleAugSet2D_iff.mp hqL).1
      (mem_admissibleAugSet2D_iff.mp hqR).1]
  have hH : ∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, ∀ col : Fin 1,
      HNum qL qR 0 col = 0 ∧ HNum qL qR 3 col = 0 := fun _ _ _ _ col ↦
    ⟨consGravityMatFrom_row_zero j _ col, consGravityMatFrom_row_three j _ col⟩
  have hes := thm_es_conservative hcv hcp hp0 j hcf
    (isConsistentFlux_consGravityMatFrom ρMean j hρ_cons) hf3 hH
  exact ⟨hes.1, hes.2.1, hes.2.2, fv_consThermoEntropy_stable_of_esThetaFluxVal hcv hcp hp0 j
    (fun q hq ↦ by dsimp only [fNum]; rw [hcf.apply hq]) hf3 hH⟩

private lemma esWbConsFlux_wb_of_jump {cp cv p0 : ℝ} (ρMean : ℝ → ℝ → ℝ) (j : Fin 2)
    {S : Set (Fin 5 → ℝ)} (hadm : ∀ q ∈ S, q ∈ admissibleAugSet2D)
    (hrest : ∀ q ∈ S, q 1 = 0 ∧ q 2 = 0)
    (hρ_sym : ∀ a b : ℝ, 0 < a → 0 < b → ρMean a b = ρMean b a)
    (hρ_ne : ∀ a b : ℝ, 0 < a → 0 < b → ρMean a b ≠ 0)
    (hjump : ∀ qL ∈ S, ∀ qR ∈ S, twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0
      (qR 3)) + ρMean (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4) = 0) :
    let HNum := fun qL qR : Fin 5 → ℝ ↦ consGravityMatFrom j (ρMean (qL 0) (qR 0))
    (∀ qL ∈ S, ∀ qR ∈ S, esWbConsFlux cp cv p0 ρMean j qL qR + (2⁻¹ : ℝ) • (HNum qL qR *ᵥ
      (consPhysGravityVec qR - consPhysGravityVec qL)) = consPhysFlux cp cv p0 j qL) ∧
    (∀ qL ∈ S, ∀ qC ∈ S, ∀ qR ∈ S, fvNonconsFluxDiff consPhysGravityVec
      (esWbConsFlux cp cv p0 ρMean j) HNum qL qC qR = 0) := by
  intro HNum
  have hdir0 : ∀ q ∈ S, dirVel2D j (q 1 / q 0) (q 2 / q 0) = 0 := fun q hq ↦ by
    rcases fin2_cases j with rfl | rfl <;> simp [(hrest q hq).1, (hrest q hq).2]
  have hvInt : ∀ qL ∈ S, ∀ qR ∈ S, esWbConsInterfaceVel cp cv p0 ρMean j qL qR = 0 :=
    fun qL hqL qR hqR ↦ by
      have hρm := hρ_ne (qL 0) (qR 0) (mem_admissibleAugSet2D_iff.mp (hadm qL hqL)).1
        (mem_admissibleAugSet2D_iff.mp (hadm qR hqR)).1
      rw [esWbConsInterfaceVel_apply, hdir0 qL hqL, hdir0 qR hqR, twoPointMean_self,
        show twoPointJump (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) =
          -(ρMean (qL 0) (qR 0) * twoPointJump (qL 4) (qR 4)) by linarith [hjump qL hqL qR hqR]]
      field_simp; ring
  have hpNum : ∀ qL ∈ S, ∀ qR ∈ S, esWbConsPressure cp cv p0 j qL qR =
      twoPointMean (pressure cp cv p0 (qL 3)) (pressure cp cv p0 (qR 3)) := fun qL hqL qR hqR ↦ by
    rw [esWbConsPressure_apply, hdir0 qL hqL, hdir0 qR hqR, twoPointJump_self, mul_zero, sub_zero]
  have h2pt : ∀ qL ∈ S, ∀ qR ∈ S, esWbConsFlux cp cv p0 ρMean j qL qR + (2⁻¹ : ℝ) • (HNum qL qR
      *ᵥ (consPhysGravityVec qR - consPhysGravityVec qL)) = consPhysFlux cp cv p0 j qL :=
    fun qL hqL qR hqR ↦ by
      have hL := hrest qL hqL; have hv0 := hvInt qL hqL qR hqR; have hp0_eq := hpNum qL hqL qR hqR
      have hj := hjump qL hqL qR hqR; rw [twoPointJump_apply, twoPointJump_apply] at hj
      dsimp only [HNum]; refine fin5_ext ?_ ?_ ?_ ?_ ?_
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, esWbConsFlux_zero, hv0,
          upwindDensityFlux_zero, consGravityMatFrom_mulVec_zero, mul_zero, add_zero,
          consPhysFlux_zero]
        rcases fin2_cases j with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero, hL.1, hL.2]
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, esWbConsFlux_one]; dsimp only
        simp only [hv0, hp0_eq, upwindDensityFlux_zero, consGravityMatFrom_mulVec_one,
          Pi.sub_apply, consPhysGravityVec_zero, consPhysFlux_one, hL.1, twoPointMean_apply,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add, mul_zero]
        rcases fin2_cases j with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero] <;> linarith
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, esWbConsFlux_two]; dsimp only
        simp only [hv0, hp0_eq, upwindDensityFlux_zero, consGravityMatFrom_mulVec_two,
          Pi.sub_apply, consPhysGravityVec_zero, consPhysFlux_two, hL.2, twoPointMean_apply,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add, mul_zero]
        rcases fin2_cases j with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero] <;> linarith
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, esWbConsFlux_three]; dsimp only
        rw [hv0, upwindDensityFlux_zero, zero_mul, consGravityMatFrom_mulVec_three, mul_zero,
          add_zero, consPhysFlux_three, hdir0 qL hqL, mul_zero]
      · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, esWbConsFlux_four,
          consGravityMatFrom_mulVec_four, mul_zero, add_zero, consPhysFlux_four]
  have hsf : IsSymmetricFlux S (esWbConsFlux cp cv p0 ρMean j) := fun qL hqL qR hqR ↦ by
    have hvL := hvInt qL hqL qR hqR; have hvR := hvInt qR hqR qL hqL
    have hpL := hpNum qL hqL qR hqR; have hpR := hpNum qR hqR qL hqL
    refine fin5_ext ?_ ?_ ?_ ?_ (by rw [esWbConsFlux_four, esWbConsFlux_four])
    · rw [esWbConsFlux_zero, esWbConsFlux_zero, hvL, hvR, upwindDensityFlux_zero,
        upwindDensityFlux_zero]
    · rw [esWbConsFlux_one, esWbConsFlux_one]; dsimp only
      simp only [hvL, hvR, hpL, hpR, upwindDensityFlux_zero, twoPointMean_comm]
    · rw [esWbConsFlux_two, esWbConsFlux_two]; dsimp only
      simp only [hvL, hvR, hpL, hpR, upwindDensityFlux_zero, twoPointMean_comm]
    · rw [esWbConsFlux_three, esWbConsFlux_three]; dsimp only
      simp only [hvL, hvR, upwindDensityFlux_zero, zero_mul]
  have hsH : IsSymmetricFlux S HNum := fun qL hqL qR hqR ↦ by
    dsimp only [HNum]; rw [hρ_sym _ _ (mem_admissibleAugSet2D_iff.mp (hadm qL hqL)).1
      (mem_admissibleAugSet2D_iff.mp (hadm qR hqR)).1]
  exact ⟨h2pt, (fvNonconsFluxDiff_eq_zero_iff
    ((isConsistentFlux_esWbConsFlux cp cv p0 ρMean j).mono hadm) hsf hsH).mpr h2pt⟩

/-- Isothermal well-balancedness of `esWbConsFlux` with `Real.logMean`. -/
theorem esWbConsFlux_wb_isothermal {cp cv p0 T0 C0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (j : Fin 2) :
    let HNum := fun qL qR : Fin 5 → ℝ ↦ consGravityMatFrom j (Real.logMean (qL 0) (qR 0))
    let I := isothermalRestSet2D cp cv p0 T0 C0
    (∀ qL ∈ I, ∀ qR ∈ I, esWbConsFlux cp cv p0 Real.logMean j qL qR +
      (2⁻¹ : ℝ) • (HNum qL qR *ᵥ (consPhysGravityVec qR - consPhysGravityVec qL)) =
      consPhysFlux cp cv p0 j qL) ∧
    (∀ qL ∈ I, ∀ qC ∈ I, ∀ qR ∈ I, fvNonconsFluxDiff consPhysGravityVec
      (esWbConsFlux cp cv p0 Real.logMean j) HNum qL qC qR = 0) :=
  esWbConsFlux_wb_of_jump Real.logMean j (fun _ hq ↦ (mem_isothermalRestSet2D_iff.mp hq).1)
    (fun _ hq ↦ rest_iso hq) (fun a b _ _ ↦ Real.logMean_comm a b)
    (fun _ _ ha hb ↦ Real.logMean_ne_zero ha hb)
    (fun _ hqL _ hqR ↦ isothermal_conservative_pressure_jump hcv hcp hp0 hqL hqR)

/-- Isentropic well-balancedness of `esWbConsFlux` with `Real.stolarskyDiffMean (heatRatio cp cv)`.
-/
theorem esWbConsFlux_wb_isentropic {cp cv p0 θ0 Pi0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) (j : Fin 2) :
    let ρMean := Real.stolarskyDiffMean (heatRatio cp cv)
    let HNum := fun qL qR : Fin 5 → ℝ ↦ consGravityMatFrom j (ρMean (qL 0) (qR 0))
    let J := isentropicRestSet2D cp cv p0 θ0 Pi0
    (∀ qL ∈ J, ∀ qR ∈ J, esWbConsFlux cp cv p0 ρMean j qL qR +
      (2⁻¹ : ℝ) • (HNum qL qR *ᵥ (consPhysGravityVec qR - consPhysGravityVec qL)) =
      consPhysFlux cp cv p0 j qL) ∧
    (∀ qL ∈ J, ∀ qC ∈ J, ∀ qR ∈ J,
      fvNonconsFluxDiff consPhysGravityVec (esWbConsFlux cp cv p0 ρMean j) HNum qL qC qR = 0) :=
  esWbConsFlux_wb_of_jump (Real.stolarskyDiffMean (heatRatio cp cv)) j
    (fun _ hq ↦ (mem_isentropicRestSet2D_iff.mp hq).1) (fun _ hq ↦ rest_isen hq)
    (fun a b _ _ ↦ Real.stolarskyDiffMean_comm (heatRatio cp cv) a b)
    (fun _ _ ha hb ↦ (Real.stolarskyDiffMean_pos (one_lt_heatRatio hcv hcp) ha hb).ne')
    (fun _ hqL _ hqR ↦ isentropic_conservative_pressure_jump hcv hcp hp0 hqL hqR)

/-- Complete entropy-stability and well-balancedness theorem for `esWbConsFlux`. -/
theorem thm_es_wb_cons {cp cv p0 T0 C0 θ0 Pi0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) (j : Fin 2) : let γ := heatRatio cp cv
    let pkg := fun (ρMean : ℝ → ℝ → ℝ) (S : Set (Fin 5 → ℝ)) ↦
      let f := esWbConsFlux cp cv p0 ρMean j
      let H := fun qL qR : Fin 5 → ℝ ↦ consGravityMatFrom j (ρMean (qL 0) (qR 0))
      IsNonconsEntropyStable admissibleAugSet2D (consPhysFlux cp cv p0 j)
          (consThermoEntropyFlux2D cp cv p0 j) (thermoEntropyVars cp cv p0)
          (consPhysGravityMat j) consPhysGravityVec f H ∧
        (∀ qL ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D,
          let θL := potentialTemp (qL 0) (qL 3); let θR := potentialTemp (qR 0) (qR 3)
          nonconsTadmorLHS (thermoEntropyVars cp cv p0) consPhysGravityVec f H qL qR =
            -(γ / (γ - 1)) * (min θL θR / (2 * twoPointMean θL θR)) *
            (twoPointJump θL θR ^ 2 / (θL * θR)) * |f qL qR 0|) ∧
        (∃ Fhat : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ, IsConsistentFlux admissibleAugSet2D
          (consThermoEntropyFlux2D cp cv p0 j) Fhat ∧ ∀ qL ∈ admissibleAugSet2D,
          ∀ qC ∈ admissibleAugSet2D, ∀ qR ∈ admissibleAugSet2D, Fhat qC qR - Fhat qL qC ≤
            thermoEntropyVars cp cv p0 qC ⬝ᵥ fvNonconsFluxDiff consPhysGravityVec f H qL qC qR) ∧
        (∀ qL ∈ S, ∀ qR ∈ S, f qL qR + (2⁻¹ : ℝ) • (H qL qR *ᵥ
          (consPhysGravityVec qR - consPhysGravityVec qL)) = consPhysFlux cp cv p0 j qL) ∧
        (∀ qL ∈ S, ∀ qC ∈ S, ∀ qR ∈ S, fvNonconsFluxDiff consPhysGravityVec f H qL qC qR = 0)
    pkg Real.logMean (isothermalRestSet2D cp cv p0 T0 C0) ∧
    pkg (Real.stolarskyDiffMean γ) (isentropicRestSet2D cp cv p0 θ0 Pi0) := by
  have hL := esWbConsFlux_entropyStable hcv hcp hp0 Real.logMean j (fun ρ _ ↦ Real.logMean_self ρ)
  have hS := esWbConsFlux_entropyStable hcv hcp hp0 (Real.stolarskyDiffMean (heatRatio cp cv)) j
    (fun _ hρ ↦ Real.stolarskyDiffMean_self (one_lt_heatRatio hcv hcp) hρ.le)
  have hwbL := esWbConsFlux_wb_isothermal (T0 := T0) (C0 := C0) hcv hcp hp0 j
  have hwbS := esWbConsFlux_wb_isentropic (θ0 := θ0) (Pi0 := Pi0) hcv hcp hp0 j
  exact ⟨⟨hL.1, hL.2.1, hL.2.2.2, hwbL.1, hwbL.2⟩, ⟨hS.1, hS.2.1, hS.2.2.2, hwbS.1, hwbS.2⟩⟩

/-! ### 5. Directional Normal Fluxes and Slip-Wall Boundary Stability -/

/-- At Cartesian unit normals, `esNormalInterfaceVel` matches `esWbInterfaceVel`. -/
theorem esNormalInterfaceVel_basis (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) :
    esNormalInterfaceVel cp cv p0 uL uR ![1, 0] = esWbInterfaceVel cp cv p0 0 uL uR ∧
    esNormalInterfaceVel cp cv p0 uL uR ![0, 1] = esWbInterfaceVel cp cv p0 1 uL uR :=
  ⟨by rw [esNormalInterfaceVel_apply, esWbInterfaceVel_apply, vecNorm2D_basis.1]; simp; ring,
   by rw [esNormalInterfaceVel_apply, esWbInterfaceVel_apply, vecNorm2D_basis.2]; simp; ring⟩

/-- At Cartesian unit normals, `esNormalFlux` matches `esWbFlux`. -/
theorem esNormalFlux_basis (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) :
    esNormalFlux cp cv p0 uL uR ![1, 0] = esWbFlux cp cv p0 0 uL uR ∧
    esNormalFlux cp cv p0 uL uR ![0, 1] = esWbFlux cp cv p0 1 uL uR := by
  have hv := esNormalInterfaceVel_basis cp cv p0 uL uR
  refine ⟨fin5_ext (by rw [esNormalFlux_zero, esWbFlux_zero, hv.1])
      (by rw [esNormalFlux_one, esWbFlux_one, vecNorm2D_basis.1]; simp)
      (by rw [esNormalFlux_two, esWbFlux_two, vecNorm2D_basis.1]; simp)
      (by rw [esNormalFlux_three, esWbFlux_three]; dsimp only; rw [hv.1])
      (by rw [esNormalFlux_four, esWbFlux_four]),
    fin5_ext (by rw [esNormalFlux_zero, esWbFlux_zero, hv.2])
      (by rw [esNormalFlux_one, esWbFlux_one, vecNorm2D_basis.2]; simp)
      (by rw [esNormalFlux_two, esWbFlux_two, vecNorm2D_basis.2]; simp)
      (by rw [esNormalFlux_three, esWbFlux_three]; dsimp only; rw [hv.2])
      (by rw [esNormalFlux_four, esWbFlux_four])⟩

/-- On equal states, `esNormalInterfaceVel` evaluates to the normal velocity `v · n`. -/
theorem esNormalInterfaceVel_self (cp cv p0 : ℝ) (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalInterfaceVel cp cv p0 u u n = u 1 * n 0 + u 2 * n 1 := by
  rw [esNormalInterfaceVel_apply, twoPointJump_self, twoPointJump_self]; simp

/-- Directional consistency of `esNormalFlux` on `admissibleAugSet2D`. -/
theorem esNormalFlux_consistent (cp cv p0 : ℝ) {u : Fin 5 → ℝ} (hu : u ∈ admissibleAugSet2D)
    (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 u u n = n 0 • viPhysFlux 0 u + n 1 • viPhysFlux 1 u := by
  have hρ : u 0 ≠ 0 := (mem_admissibleAugSet2D_iff.mp hu).1.ne'
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    esNormalFlux_zero, esNormalFlux_one, esNormalFlux_two, esNormalFlux_three, esNormalFlux_four,
    esNormalInterfaceVel_self, upwindDensityFlux_self, esThetaFluxVal_self, viPhysFlux_zero,
    viPhysFlux_one, viPhysFlux_two, viPhysFlux_three, viPhysFlux_four, dirVel2D_zero,
    dirVel2D_one, twoPointMean_self, twoPointJump_self, potentialTemp_apply, ↓reduceIte,
    one_ne_zero, mul_zero, add_zero] <;> field_simp <;> ring

/-- Skew-symmetry of `esNormalFlux` under state swap and normal reversal. -/
theorem esNormalFlux_swap_neg (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 uR uL (-n) = -esNormalFlux cp cv p0 uL uR n := by
  have hvel := esNormalInterfaceVel_swap_neg cp cv p0 uL uR n
  have habs : |twoPointMean (uR 1) (uL 1) * -n 0 + twoPointMean (uR 2) (uL 2) * -n 1| =
      |twoPointMean (uL 1) (uR 1) * n 0 + twoPointMean (uL 2) (uR 2) * n 1| := by
    rw [twoPointMean_comm (uR 1), twoPointMean_comm (uR 2), show twoPointMean (uL 1) (uR 1) * -n 0
      + twoPointMean (uL 2) (uR 2) * -n 1 = -(twoPointMean (uL 1) (uR 1) * n 0 +
      twoPointMean (uL 2) (uR 2) * n 1) by ring, abs_neg]
  refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp only [Pi.neg_apply, esNormalFlux_zero, esNormalFlux_one,
    esNormalFlux_three, esNormalFlux_two, esNormalFlux_four, hvel, upwindDensityFlux_swap,
    esThetaFluxVal_swap, vecNorm2D_neg, habs, twoPointMean_comm (kineticEnergy2D (uR 1) (uR 2)),
    twoPointMean_comm (soundSpeed cp cv p0 (uR 0) (uR 3)), twoPointMean_comm (uR 0),
    twoPointJump_swap (uL 0 * uL 1), twoPointJump_swap (uL 0 * uL 2), neg_zero] <;> ring

/-- Directional Tadmor entropy-stability and dissipation for `(esNormalFlux, etecNonconsMat)`. -/
theorem esNormalFlux_tadmor_thermoEntropy {cp cv p0 : ℝ} (hcv : 0 < cv) (hcp : cv < cp)
    (hp0 : 0 < p0) {uL uR : Fin 5 → ℝ} (huL : uL ∈ admissibleAugSet2D)
    (huR : uR ∈ admissibleAugSet2D) (n : Fin 2 → ℝ) :
    let θL := potentialTemp (uL 0) (uL 3); let θR := potentialTemp (uR 0) (uR 3)
    let lhs := (thermoEntropyVars cp cv p0 uR - thermoEntropyVars cp cv p0 uL) ⬝ᵥ
        esNormalFlux cp cv p0 uL uR n - ((2⁻¹ : ℝ) • (thermoEntropyVars cp cv p0 uL +
        thermoEntropyVars cp cv p0 uR)) ⬝ᵥ (∑ l : Fin 2, n l • (etecNonconsMat cp l uL uR *ᵥ
        (viPhysNonconsVec cp cv p0 l uR - viPhysNonconsVec cp cv p0 l uL)))
    (lhs = -(heatRatio cp cv / (heatRatio cp cv - 1)) * (min θL θR / (2 * twoPointMean θL θR)) *
        (twoPointJump θL θR ^ 2 / (θL * θR)) * |esNormalFlux cp cv p0 uL uR n 0|) ∧ lhs ≤ 0 := by
  intro θL θR lhs
  have ⟨hρL, hmθL⟩ := mem_admissibleAugSet2D_iff.mp huL
  have ⟨hρR, hmθR⟩ := mem_admissibleAugSet2D_iff.mp huR
  have hθL := potentialTemp_pos hρL hmθL; have hθR := potentialTemp_pos hρR hmθR
  have hH := fun l ↦ etecNonconsMat_mulVec_zero_three cp cv p0 l uL uR; dsimp only [lhs]
  rw [show ((2⁻¹ : ℝ) • (thermoEntropyVars cp cv p0 uL + thermoEntropyVars cp cv p0 uR)) ⬝ᵥ
        (∑ l : Fin 2, n l • (etecNonconsMat cp l uL uR *ᵥ (viPhysNonconsVec cp cv p0 l uR -
        viPhysNonconsVec cp cv p0 l uL))) = 0 by simp only [dotProduct, Fin.sum_univ_five,
        Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, thermoEntropyVars_one,
        thermoEntropyVars_two, thermoEntropyVars_four, Finset.sum_apply, (hH 0).1, (hH 0).2,
        (hH 1).1, (hH 1).2, mul_zero, zero_mul, add_zero], sub_zero,
    show (thermoEntropyVars cp cv p0 uR - thermoEntropyVars cp cv p0 uL) ⬝ᵥ
      esNormalFlux cp cv p0 uL uR n = (heatRatio cp cv / (heatRatio cp cv - 1)) *
        (twoPointJump (Real.log θL⁻¹) (Real.log θR⁻¹) * esNormalFlux cp cv p0 uL uR n 0 -
          twoPointJump θL⁻¹ θR⁻¹ * esNormalFlux cp cv p0 uL uR n 3) from by
      simp only [dotProduct, Fin.sum_univ_five, Pi.sub_apply, thermoEntropyVars_zero,
        thermoEntropyVars_one, thermoEntropyVars_two, thermoEntropyVars_three,
        thermoEntropyVars_four, sub_zero, zero_mul, add_zero]
      rw [show -(specificEntropy cp cv p0 (uR 0) (uR 3) - heatRatio cp cv) / (heatRatio cp cv - 1)
          - -(specificEntropy cp cv p0 (uL 0) (uL 3) - heatRatio cp cv) / (heatRatio cp cv - 1) =
          -(specificEntropy cp cv p0 (uR 0) (uR 3) - specificEntropy cp cv p0 (uL 0) (uL 3)) /
            (heatRatio cp cv - 1) by ring,
        specificEntropy_sub_eq hcp hp0 hρL hmθL hρR hmθR, twoPointJump_apply, twoPointJump_apply,
        Real.log_inv, Real.log_inv]
      dsimp only [θL, θR]; rw [potentialTemp_apply, potentialTemp_apply, inv_div, inv_div]; ring,
    show esNormalFlux cp cv p0 uL uR n 3 = esNormalFlux cp cv p0 uL uR n 0 *
        esThetaFluxVal θL θR (esNormalFlux cp cv p0 uL uR n 0) from by
      rw [esNormalFlux_three, esNormalFlux_zero]; dsimp only
      rw [esThetaFluxVal_upwindDensityFlux hρL hρR]]
  refine ⟨by rw [esThetaFluxVal_entropy_dissipation hθL hθR]; ring, mul_nonpos_of_nonneg_of_nonpos
    (div_pos (heatRatio_pos hcv hcp) (heatRatio_sub_one_pos hcv hcp)).le
    (esThetaFluxVal_entropy_dissipation_nonpos hθL hθR _)⟩

/-- On rest manifolds, `esNormalInterfaceVel`, `esNormalFlux`, and noncons fluctuations vanish. -/
theorem esNormalFlux_eq_zero_of_rest {cp cv p0 T0 C0 θ0 Pi0 : ℝ}
    (hcv : 0 < cv) (hcp : cv < cp) (hp0 : 0 < p0) :
    let prop := fun S : Set (Fin 5 → ℝ) ↦ ∀ uL ∈ S, ∀ uR ∈ S, ∀ n : Fin 2 → ℝ,
      esNormalInterfaceVel cp cv p0 uL uR n = 0 ∧ esNormalFlux cp cv p0 uL uR n = 0 ∧
      ∀ l : Fin 2, etecNonconsMat cp l uL uR *ᵥ
        (viPhysNonconsVec cp cv p0 l uR - viPhysNonconsVec cp cv p0 l uL) = 0
    prop (isothermalRestSet2D cp cv p0 T0 C0) ∧ prop (isentropicRestSet2D cp cv p0 θ0 Pi0) :=
  ⟨(vi_wb_core (iso_hydro hcv hcp hp0)).2.2, (vi_wb_core (isen_hydro (hcv.trans hcp).ne')).2.2⟩

/-- At rest (`u 1 = 0 ∧ u 2 = 0`), the slip-wall reflected state leaves `u` fixed. -/
theorem mirroredWallState_of_rest {u : Fin 5 → ℝ} (hv1 : u 1 = 0) (hv3 : u 2 = 0)
    (n : Fin 2 → ℝ) : mirroredWallState u n = u :=
  fin5_ext (mirroredWallState_zero u n) (by rw [mirroredWallState_one, hv1, hv3]; ring)
    (by rw [mirroredWallState_two, hv1, hv3]; ring)
    (mirroredWallState_three u n) (mirroredWallState_four u n)

/-- The arithmetic-mean normal velocity between `u` and `mirroredWallState u n` vanishes. -/
theorem mirroredWallState_dot_normal (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    twoPointMean (u 1) (mirroredWallState u n 1) * n 0 +
      twoPointMean (u 2) (mirroredWallState u n 2) * n 1 = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnorm := (vecNorm2D_pos_of_ne_zero hn).ne'
    have hsq : vecNorm2D n ^ 2 = n 0 ^ 2 + n 1 ^ 2 := by
      rw [vecNorm2D_apply, Real.sq_sqrt (by positivity)]
    rw [mirroredWallState_one, mirroredWallState_two, twoPointMean_apply, twoPointMean_apply,
      show (u 1 + (u 1 - 2 * (u 1 * (n 0 / vecNorm2D n) + u 2 * (n 1 / vecNorm2D n)) *
          (n 0 / vecNorm2D n))) / 2 * n 0 + (u 2 + (u 2 - 2 * (u 1 * (n 0 / vecNorm2D n) +
          u 2 * (n 1 / vecNorm2D n)) * (n 1 / vecNorm2D n))) / 2 * n 1 =
        (u 1 * n 0 + u 2 * n 1) * (1 - (n 0 ^ 2 + n 1 ^ 2) / vecNorm2D n ^ 2) by
        field_simp; ring, ← hsq, div_self (pow_ne_zero 2 hnorm), sub_self, mul_zero]

/-- On `(u, mirroredWallState u n)`, the normal interface velocity vanishes identically. -/
theorem esNormalInterfaceVel_mirroredWallState (cp cv p0 : ℝ) (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalInterfaceVel cp cv p0 u (mirroredWallState u n) n = 0 := by
  rw [esNormalInterfaceVel_apply, mirroredWallState_dot_normal, mirroredWallState_three,
    mirroredWallState_four, twoPointJump_self, twoPointJump_self]; ring

/-- On `(u, mirroredWallState u n)`, both density and `ρθ` components of `esNormalFlux` vanish. -/
theorem esNormalFlux_mirroredWallState_zero_three (cp cv p0 : ℝ) (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    esNormalFlux cp cv p0 u (mirroredWallState u n) n 0 = 0 ∧
    esNormalFlux cp cv p0 u (mirroredWallState u n) n 3 = 0 := by
  have hv := esNormalInterfaceVel_mirroredWallState cp cv p0 u n
  exact ⟨by rw [esNormalFlux_zero, hv, upwindDensityFlux_zero],
    by rw [esNormalFlux_three]; dsimp only; rw [hv, upwindDensityFlux_zero, zero_mul]⟩

/-- Exact vanishing of the one-sided slip-wall boundary entropy term via `esNormalFlux`. -/
theorem wall_boundary_term_mirroredWallState (cp cv p0 : ℝ) (u : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    nonconsOneSidedFaceTerm (thermoEntropyVars cp cv p0) (fun _ _ ↦ 0)
      (viPhysNonconsVec cp cv p0) (fun a b n' ↦ esNormalFlux cp cv p0 a b n')
      (etecNonconsMat cp) u (mirroredWallState u n) n = 0 := by
  have h03 := esNormalFlux_mirroredWallState_zero_three cp cv p0 u n
  have hH := fun l ↦ etecNonconsMat_mulVec_zero_three cp cv p0 l u (mirroredWallState u n)
  simp only [nonconsOneSidedFaceTerm_apply, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, thermoEntropyVars_one, thermoEntropyVars_two,
    thermoEntropyVars_four, h03.1, h03.2, (hH 0).1, (hH 0).2, (hH 1).1, (hH 1).2, mul_zero,
    zero_mul, add_zero, zero_sub, neg_zero]

/-- Directional volume numerical flux `n₀ • etecFlux 0 uL uR + n₁ • etecFlux 1 uL uR`. -/
noncomputable def etecNormalFlux (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) : Fin 5 → ℝ :=
  n 0 • etecFlux 0 uL uR + n 1 • etecFlux 1 uL uR

/-- Definitional equation for `etecNormalFlux`. -/
theorem etecNormalFlux_def :
    etecNormalFlux = fun uL uR n ↦ n 0 • etecFlux 0 uL uR + n 1 • etecFlux 1 uL uR := by rfl

/-- Evaluation rule for `etecNormalFlux`. -/
@[simp, grind =]
theorem etecNormalFlux_apply (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    etecNormalFlux uL uR n = n 0 • etecFlux 0 uL uR + n 1 • etecFlux 1 uL uR := by rfl

/-- Directional consistency of `etecNormalFlux` on `admissibleAugSet2D`. -/
theorem etecNormalFlux_consistent {u : Fin 5 → ℝ} (hu : u ∈ admissibleAugSet2D) (n : Fin 2 → ℝ) :
    etecNormalFlux u u n = n 0 • viPhysFlux 0 u + n 1 • viPhysFlux 1 u := by
  rw [etecNormalFlux_apply, etecFlux_eq_tecFlux 0, etecFlux_eq_tecFlux 1,
    (isConsistentFlux_tecFlux (θNum := etecThetaFlux) 0 (fun v _ ↦ etecThetaFlux_self v)).apply
      hu, (isConsistentFlux_tecFlux (θNum := etecThetaFlux) 1
      (fun v _ ↦ etecThetaFlux_self v)).apply hu]

/-- Skew-symmetry of `etecNormalFlux` under state swap and normal reversal. -/
theorem etecNormalFlux_swap_neg (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    etecNormalFlux uR uL (-n) = -etecNormalFlux uL uR n := by
  have hcomm : ∀ j : Fin 2, etecFlux j uR uL = etecFlux j uL uR := fun j ↦ by
    refine fin5_ext ?_ ?_ ?_ ?_ ?_ <;> simp only [etecFlux_apply, tecFlux_zero, tecFlux_one,
      tecFlux_two, tecFlux_three, tecFlux_four, twoPointMean_comm, etecThetaFlux_comm]
  rw [etecNormalFlux_apply, etecNormalFlux_apply, hcomm 0, hcomm 1, Pi.neg_apply, Pi.neg_apply,
    neg_smul, neg_smul, neg_add]

/-- Vanishing directional Tadmor residual for `etecNormalFlux` wrt thermodynamic entropy. -/
theorem etecNormalFlux_tadmor_thermoEntropy_eq_zero {cp cv p0 : ℝ} (hcp : cv < cp)
    (hp0 : 0 < p0) {uL uR : Fin 5 → ℝ} (huL : uL ∈ admissibleAugSet2D)
    (huR : uR ∈ admissibleAugSet2D) (n : Fin 2 → ℝ) :
    (thermoEntropyVars cp cv p0 uR - thermoEntropyVars cp cv p0 uL) ⬝ᵥ etecNormalFlux uL uR n -
      ((2⁻¹ : ℝ) • (thermoEntropyVars cp cv p0 uL + thermoEntropyVars cp cv p0 uR)) ⬝ᵥ
        (∑ l : Fin 2, n l • (etecNonconsMat cp l uL uR *ᵥ
          (viPhysNonconsVec cp cv p0 l uR - viPhysNonconsVec cp cv p0 l uL))) = 0 := by
  have h0 := (isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 0).tadmor_eq huL huR
  have h1 := (isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 1).tadmor_eq huL huR
  rw [fluxPotential_thermoEntropy2D cp cv p0 0 huR, fluxPotential_thermoEntropy2D cp cv p0 0 huL,
    sub_self, nonconsTadmorLHS_apply] at h0
  rw [fluxPotential_thermoEntropy2D cp cv p0 1 huR, fluxPotential_thermoEntropy2D cp cv p0 1 huL,
    sub_self, nonconsTadmorLHS_apply] at h1
  rw [etecNormalFlux_apply, Fin.sum_univ_two]; simp only [dotProduct_add, dotProduct_smul,
    smul_eq_mul]; linear_combination n 0 * h0 + n 1 * h1

/-- Directional Tadmor identity for `etecNormalFlux` wrt total energy. -/
theorem etecNormalFlux_tadmor_totalEnergy_eq (cp cv p0 : ℝ) (uL uR : Fin 5 → ℝ) (n : Fin 2 → ℝ) :
    (totalEnergyEntropyVars cp cv p0 uR - totalEnergyEntropyVars cp cv p0 uL) ⬝ᵥ
        etecNormalFlux uL uR n - ((2⁻¹ : ℝ) • (totalEnergyEntropyVars cp cv p0 uL +
        totalEnergyEntropyVars cp cv p0 uR)) ⬝ᵥ (∑ l : Fin 2, n l • (etecNonconsMat cp l uL uR *ᵥ
        (viPhysNonconsVec cp cv p0 l uR - viPhysNonconsVec cp cv p0 l uL))) =
      ∑ l : Fin 2, n l * (totalEnergyPotential2D l uR - totalEnergyPotential2D l uL) := by
  have hT0 := tecFlux_tadmor_potential_eq cp cv p0 etecThetaFlux 0 uL uR
  have hT1 := tecFlux_tadmor_potential_eq cp cv p0 etecThetaFlux 1 uL uR
  rw [← etecFlux_eq_tecFlux, ← etecNonconsMat_eq_tecNonconsMat, nonconsTadmorLHS_apply] at hT0 hT1
  rw [etecNormalFlux_apply, Fin.sum_univ_two, Fin.sum_univ_two]; simp only [dotProduct_add,
    dotProduct_smul, smul_eq_mul]; change _ = n 0 * (totalEnergyPotential2D 0 uR -
    totalEnergyPotential2D 0 uL) + n 1 * (totalEnergyPotential2D 1 uR -
    totalEnergyPotential2D 1 uL); linear_combination n 0 * hT0 + n 1 * hT1

/-! ### 6. Concrete Dry-Air Non-Vacuity and Oblique Slip-Wall Witnesses -/

/-- Dry-air well-balancedness witness across distinct geopotentials on both rest manifolds. -/
theorem dryAir_isothermal_isen_wb_witness (j : Fin 2) :
    let g := viPhysNonconsVec 1004 717 100000 j; let H := etecNonconsMat 1004 j
    (∃ C0 : ℝ, ∃ uL ∈ isothermalRestSet2D 1004 717 100000 250 C0,
      ∃ uR ∈ isothermalRestSet2D 1004 717 100000 250 C0, uL 4 = 0 ∧ uR 4 = 9810 ∧ uL 0 ≠ uR 0 ∧
        fvNonconsFluxDiff g (etecFlux j) H uL uL uR = 0 ∧ fvNonconsFluxDiff g
        (esWbFlux 1004 717 100000 j) H uL uL uR = 0 ∧ fvNonconsFluxDiff consPhysGravityVec
        (esWbConsFlux 1004 717 100000 Real.logMean j) (fun a b ↦ consGravityMatFrom j
        (Real.logMean (a 0) (b 0))) uL uL uR = 0) ∧
    (∃ uL ∈ isentropicRestSet2D 1004 717 100000 300 1,
      ∃ uR ∈ isentropicRestSet2D 1004 717 100000 300 1, uL 4 = 0 ∧ uR 4 = 9810 ∧ uL 0 ≠ uR 0 ∧
        fvNonconsFluxDiff g (etecFlux j) H uL uL uR = 0 ∧ fvNonconsFluxDiff g
        (esWbFlux 1004 717 100000 j) H uL uL uR = 0 ∧ fvNonconsFluxDiff consPhysGravityVec
        (esWbConsFlux 1004 717 100000 (Real.stolarskyDiffMean (heatRatio 1004 717)) j)
        (fun a b ↦ consGravityMatFrom j
          (Real.stolarskyDiffMean (heatRatio 1004 717) (a 0) (b 0))) uL uL uR = 0)
    := by
  have ⟨hcv, hcp, hp0, hT0, hθ0⟩ : (0 : ℝ) < 717 ∧ (717 : ℝ) < 1004 ∧ (0 : ℝ) < 100000 ∧
      (0 : ℝ) < 250 ∧ (0 : ℝ) < 300 := by norm_num
  let C0 : ℝ := 1004 * 250 * Real.log 300
  have hETEC := thm_ec_tec_wb (T0 := 250) (C0 := C0) (θ0 := 300) (Pi0 := 1) hcv hcp hp0 j
  have hES := thm_es_wb (T0 := 250) (C0 := C0) (θ0 := 300) (Pi0 := 1) hcv hcp hp0 j
  have hCons := thm_es_wb_cons (T0 := 250) (C0 := C0) (θ0 := 300) (Pi0 := 1) hcv hcp hp0 j
  have hI (φ : ℝ) : mkIsothermalRestState 1004 717 100000 250 300 0 φ ∈
      isothermalRestSet2D 1004 717 100000 250 C0 := by
    simpa [C0] using mkIsothermalRestState_mem (φ0 := 0) hcv hcp hp0 hT0 hθ0 φ
  let qL := mkIsentropicRestState 1004 717 100000 300 1 0
  let qR := mkIsentropicRestState 1004 717 100000 300 1 9810
  have hqL := mkIsentropicRestState_mem hcv hcp hp0 hθ0 (by norm_num : (0 : ℝ) < 1004 * 300 * 1)
  have hqR :=
    mkIsentropicRestState_mem hcv hcp hp0 hθ0 (by norm_num : (9810 : ℝ) < 1004 * 300 * 1)
  exact ⟨⟨C0, _, hI 0, _, hI 9810, mkIsothermalRestState_four .., mkIsothermalRestState_four ..,
      (mkIsothermalRestState_injective_of_ne (φ0 := 0) hcv hcp hp0 hT0 hθ0
        (by norm_num : (0 : ℝ) ≠ 9810)).1, hETEC.2.2.2.1.2 _ (hI 0) _ (hI 0) _ (hI 9810),
      hES.2.1.2 _ (hI 0) _ (hI 0) _ (hI 9810), hCons.1.2.2.2.2 _ (hI 0) _ (hI 0) _ (hI 9810)⟩,
    ⟨qL, hqL, qR, hqR, mkIsentropicRestState_four .., mkIsentropicRestState_four ..,
      (mkIsentropicRestState_injective_of_ne hcv hcp hp0 hθ0
        (by norm_num : (0 : ℝ) < 1004 * 300 * 1)
        (by norm_num : (9810 : ℝ) < 1004 * 300 * 1) (by norm_num : (0 : ℝ) ≠ 9810)).1,
      hETEC.2.2.2.2.2 qL hqL qL hqL qR hqR, hES.2.2.2 qL hqL qL hqL qR hqR,
      hCons.2.2.2.2.2 qL hqL qL hqL qR hqR⟩⟩

private lemma dryAir_diss_neg {θL θR : ℝ} (hθL : 0 < θL) (hθR : 0 < θR) (hne : θL ≠ θR) :
    -(heatRatio 1004 717 / (heatRatio 1004 717 - 1)) * (min θL θR / (2 * twoPointMean θL θR)) *
      (twoPointJump θL θR ^ 2 / (θL * θR)) * |(10 : ℝ)| < 0 := by
  have ⟨hcv, hcp⟩ : (0 : ℝ) < 717 ∧ (717 : ℝ) < 1004 := by norm_num
  have hmin : 0 < min θL θR / (2 * twoPointMean θL θR) := by
    rw [twoPointMean_apply]; exact div_pos (lt_min hθL hθR) (by linarith)
  have hsq : 0 < twoPointJump θL θR ^ 2 / (θL * θR) :=
    div_pos (sq_pos_of_ne_zero (by rw [twoPointJump_apply]; exact sub_ne_zero.mpr hne.symm))
      (mul_pos hθL hθR)
  linarith [mul_pos (mul_pos (mul_pos (div_pos (heatRatio_pos hcv hcp)
    (heatRatio_sub_one_pos hcv hcp)) hmin) hsq) (by norm_num : (0 : ℝ) < |(10 : ℝ)|)]

/-- Dry-air strict entropy-dissipation witness for `esWbFlux` and `esWbConsFlux`. -/
theorem dryAir_es_dissipation_witness (j : Fin 2) :
    (∃ uL ∈ admissibleAugSet2D, ∃ uR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars 1004 717 100000) (viPhysNonconsVec 1004 717 100000 j)
        (esWbFlux 1004 717 100000 j) (etecNonconsMat 1004 j) uL uR < 0) ∧
    (∃ qL ∈ admissibleAugSet2D, ∃ qR ∈ admissibleAugSet2D,
      nonconsTadmorLHS (thermoEntropyVars 1004 717 100000) consPhysGravityVec
        (esWbConsFlux 1004 717 100000 Real.logMean j)
        (fun a b ↦ consGravityMatFrom j (Real.logMean (a 0) (b 0))) qL qR < 0) := by
  have ⟨hcv, hcp, hp0⟩ : (0 : ℝ) < 717 ∧ (717 : ℝ) < 1004 ∧ (0 : ℝ) < 100000 := by norm_num
  let uL : Fin 5 → ℝ := ![1, 10, 10, 300, 0]; let uR : Fin 5 → ℝ := ![2, 10, 10, 300, 0]
  let qR : Fin 5 → ℝ := ![2, 20, 20, 300, 0]
  have huL : uL ∈ admissibleAugSet2D := mem_adm5 (by norm_num) (by norm_num)
  have huR : uR ∈ admissibleAugSet2D := mem_adm5 (by norm_num) (by norm_num)
  have hqR : qR ∈ admissibleAugSet2D := mem_adm5 (by norm_num) (by norm_num)
  have hup : upwindDensityFlux 1 2 10 = 10 := by rw [upwindDensityFlux_eq_max_min]; norm_num
  have hf0 : esWbFlux 1004 717 100000 j uL uR 0 = 10 := by
    have : esWbInterfaceVel 1004 717 100000 j uL uR = 10 := by
      rcases fin2_cases j with rfl | rfl <;> simp [uL, uR]
    rw [esWbFlux_zero, this]; exact hup
  have hf0c : esWbConsFlux 1004 717 100000 Real.logMean j uL qR 0 = 10 := by
    have : esWbConsInterfaceVel 1004 717 100000 Real.logMean j uL qR = 10 := by
      rcases fin2_cases j with rfl | rfl <;> simp [uL, qR] <;> norm_num
    rw [esWbConsFlux_zero, this]; exact hup
  refine ⟨⟨uL, huL, uR, huR, ?_⟩, ⟨uL, huL, qR, hqR, ?_⟩⟩
  · rw [(thm_es_wb (T0 := 0) (C0 := 0) (θ0 := 1) (Pi0 := 1) hcv hcp hp0 j).1.2.1 uL huL uR huR,
      hf0]; exact dryAir_diss_neg (by norm_num [uL]) (by norm_num [uR]) (by norm_num [uL, uR])
  · rw [(thm_es_wb_cons (T0 := 0) (C0 := 0) (θ0 := 1) (Pi0 := 1) hcv hcp hp0 j).1.2.1 uL huL
      qR hqR, hf0c]; exact dryAir_diss_neg (by norm_num [uL]) (by norm_num [qR])
      (by norm_num [uL, qR])

/-- Concrete oblique slip-wall reflection witness at normal `n = ![3, 4]` for dry air. -/
theorem dryAir_slipWall_witness :
    let u : Fin 5 → ℝ := ![1, 2, -1, 300, 100]; let n : Fin 2 → ℝ := ![3, 4]
    u ∈ admissibleAugSet2D ∧ vecNorm2D n = 5 ∧ mirroredWallState u n ≠ u ∧
      esNormalInterfaceVel 1004 717 100000 u (mirroredWallState u n) n = 0 ∧
      nonconsOneSidedFaceTerm (thermoEntropyVars 1004 717 100000) (fun _ _ ↦ 0)
        (viPhysNonconsVec 1004 717 100000) (fun a b n' ↦ esNormalFlux 1004 717 100000 a b n')
        (etecNonconsMat 1004) u (mirroredWallState u n) n = 0 := by
  intro u n
  have hnorm : vecNorm2D n = 5 := by
    rw [vecNorm2D_apply, show n 0 ^ 2 + n 1 ^ 2 = (5 : ℝ) ^ 2 by norm_num [n],
      Real.sqrt_sq (by norm_num)]
  refine ⟨mem_adm5 (by norm_num) (by norm_num), hnorm, fun h ↦ by
      have h1 := congr_fun h 1; rw [mirroredWallState_one, hnorm] at h1; norm_num [u, n] at h1,
    esNormalInterfaceVel_mirroredWallState 1004 717 100000 u n,
    wall_boundary_term_mirroredWallState 1004 717 100000 u n⟩

end Papers.arxiv_2610_05820
