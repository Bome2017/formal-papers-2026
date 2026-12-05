module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17645.Type1Stability
public import Papers.arxiv_2607_17645.Type2Stability
public import Papers.arxiv_2607_17645.Type2Switching
public import Papers.arxiv_2607_17645.UnitCirclePeriodicOrbit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witnesses Across All Four Quadrants

This module verifies that the standing and local hypotheses of the paper's main propositions and
bifurcation regimes are jointly inhabited on concrete, non-degenerate parameter sets sampling all
four quadrants of the `(κ, η)`-plane (including Table 1 Set 2):

* **Quadrant I (`κ = 1, η = 16 / 9`, `z⋆ = -1 / 3`)**: unique type 2 delay-free center satisfying
  `13 b₂ < 5 a₂`, exhibiting Dirac stability switching on `(0, τ₁^{(2)}) ∪ (τ₂^{(2)}, τ₃^{(2)})`
  and all-delay asymptotic stability under both weak and strong Gamma kernels.
* **Quadrant II (`κ = -1 / 10, η = 23 / 20`, `z⋆ = 0`)**: unique type 2 delay-free center at the
  origin (`z⋆ = 0`, exercising Cartesian linearization) satisfying `-5 b₂ < 3 a₂` and `η + 4 κ > 0`,
  simultaneously exhibiting Dirac delay-induced stabilization on `(τ₁^{(2)}, τ₂^{(2)})` and a
  nonconstant unit-circle periodic orbit for every `τ ≥ 0`.
* **Table 1 Set 2 (`κ = -1 / 10, η = 9 / 10`)**: coexistence of a unique type 2 delay-free center
  and a nonconstant unit-circle periodic orbit for every Dirac delay `τ ≥ 0`.
* **Quadrant III (`κ = -1, η = -1 / 20`)**: six type 1 equilibria with two delay-free
  asymptotically stable lower-semicircle equilibria (`(N₁, S₁) = (6, 2)`), both remaining
  delay-independently asymptotically stable for every admissible delay kernel and every `τ ≥ 0`.
* **Quadrant IV (`κ = 2, η = -7 / 8`)**: simultaneous membership in the Dirac type 1 Hopf region
  (unique lower type 1 equilibrium destabilizing at `τ₀^{(1)}`) and the two-type-2-equilibrium
  region (a type 2 center undergoing small-delay stabilization and Dirac Hopf bifurcations
  coexisting with a delay-independently unstable type 2 saddle).

All proofs hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17645.witness_quadrantI_type2_switching`
* `Papers.arxiv_2607_17645.witness_quadrantII_stabilization_and_unitCircle`
* `Papers.arxiv_2607_17645.witness_table1_set2_unitCircle`
* `Papers.arxiv_2607_17645.witness_quadrantIII_six_type1_delayIndep`
* `Papers.arxiv_2607_17645.witness_quadrantIV_coexistence_hopf`

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 6, Section 7, and joint instantiation of Propositions 4.1–4.3,
  5.1–5.4, Remark 5.5, and Proposition B.1.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory Set
open scoped Complex

namespace Papers.arxiv_2607_17645

/-- Quadrant I intended-domain witness `(κ, η) = (1, 16 / 9)` with nonzero type 2 delay-free center
`z⋆ = -1 / 3`: exhibits Dirac stability switching across `(0, τ₁^{(2)})`, `(τ₁^{(2)}, τ₂^{(2)})`,
and `(τ₂^{(2)}, τ₃^{(2)})`, as well as all-delay asymptotic stability for both the weak and strong
Gamma kernels. -/
theorem witness_quadrantI_type2_switching :
    let κ : ℝ := 1
    let η : ℝ := 16 / 9
    let z : ℝ := -1 / 3
    IsType2Equilibrium η κ z ∧
      IsDelayFreeType2Center κ z ∧
      (∀ τ ∈ Ioo 0 (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1),
        IsSpectrallyAsympStable
          (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ)) ∧
      (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2 <
          diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3 ∧
        ∀ τ ∈ Ioo (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2)
            (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 3),
          IsSpectrallyAsympStable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ)) ∧
      (∀ τ > 0,
        IsSpectrallyAsympStable
          (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes weakGammaRefMeasure) s τ) ∧
        IsSpectrallyAsympStable
          (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes strongGammaRefMeasure) s τ)) := by
  dsimp only
  have hz : (-1 / 3 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have heq : IsType2Equilibrium (16 / 9 : ℝ) 1 (-1 / 3) := by
    rw [isType2Equilibrium_iff_type2EquilFn hz, type2EquilFn_apply]; norm_num
  have hc : IsDelayFreeType2Center (1 : ℝ) (-1 / 3) := by
    rw [isDelayFreeType2Center_iff, a2Coeff_apply, b2Coeff_apply]
    exact ⟨hz, by norm_num⟩
  have hsw : 13 * b2Coeff (1 : ℝ) (-1 / 3) < 5 * a2Coeff (-1 / 3) := by
    rw [a2Coeff_apply, b2Coeff_apply]; norm_num
  have h1 := type2_dirac_kappa_pos_stable_first heq hc zero_lt_one
  have h2 := type2_dirac_kappa_pos_restabilization heq hc zero_lt_one hsw
  refine ⟨heq, hc, fun τ hτ ↦ (h1.2 τ hτ).2, ⟨h2.1, fun τ hτ ↦ (h2.2 τ hτ).2⟩, fun τ hτ ↦
    ⟨type2_weakGamma_all_delays_stable_of_kappa_pos heq hc zero_lt_one hτ,
     type2_strongGamma_all_delays_stable_of_kappa_pos heq hc zero_lt_one hτ⟩⟩

/-- Quadrant II intended-domain witness `(κ, η) = (-1 / 10, 23 / 20)` with type 2 delay-free center
at `z⋆ = 0`: simultaneously exhibits Dirac delay-induced stabilization on `(τ₁^{(2)}, τ₂^{(2)})`
and a nonconstant periodic orbit on the invariant unit circle for every `τ ≥ 0`. -/
theorem witness_quadrantII_stabilization_and_unitCircle :
    let κ : ℝ := -1 / 10
    let η : ℝ := 23 / 20
    let z : ℝ := 0
    IsType2Equilibrium η κ z ∧
      IsDelayFreeType2Center κ z ∧
      (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1 <
          diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2 ∧
        ∀ τ ∈ Ioo (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 1)
            (diracCritDelay2 (a2Coeff z) (b2Coeff κ z) 2),
          IsSpectrallyAsympStable
            (fun s ↦ cartesianCharDet η κ z (laplaceStieltjes diracRefMeasure) s τ)) ∧
      (∀ τ : ℝ, 0 ≤ τ →
        ∃ (T : ℝ) (w : ℝ → ℂ),
          0 < T ∧ Periodic w T ∧ (∃ t, w t ≠ w 0) ∧ (∀ t, ‖w t‖ = 1) ∧
            IsReducedComplexSol η κ (diracDelayFamily τ) w) := by
  dsimp only
  have hz : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have heq : IsType2Equilibrium (23 / 20 : ℝ) (-1 / 10) 0 := by
    rw [isType2Equilibrium_iff_type2EquilFn hz, type2EquilFn_apply]; norm_num
  have hc : IsDelayFreeType2Center (-1 / 10 : ℝ) 0 := by
    rw [isDelayFreeType2Center_iff, a2Coeff_apply, b2Coeff_apply]
    exact ⟨hz, by norm_num⟩
  have hsw : -5 * b2Coeff (-1 / 10 : ℝ) 0 < 3 * a2Coeff 0 := by
    rw [a2Coeff_apply, b2Coeff_apply]; norm_num
  have hstab := type2_dirac_kappa_neg_stabilization heq hc (by norm_num) hsw
  refine ⟨heq, hc, ⟨hstab.1, fun τ hτ ↦ (hstab.2 τ hτ).2⟩, fun τ hτ ↦ ?_⟩
  obtain ⟨T, _, w, hT, _, hper, hnc, hnorm, _, hsol⟩ :=
    exists_unitCircle_periodicOrbit_dirac (η := 23 / 20) (κ := -1 / 10) hτ (by norm_num)
      (by norm_num)
  exact ⟨T, w, hT, hper, hnc, hnorm, hsol⟩

/-- Table 1 Set 2 witness `(κ, η) = (-1 / 10, 9 / 10)`: admits both a unique type 2 delay-free
center and, for every discrete Dirac delay `τ ≥ 0`, a nonconstant periodic orbit on the unit
circle. -/
theorem witness_table1_set2_unitCircle :
    (∃! z : ℝ, IsType2Equilibrium (9 / 10 : ℝ) (-1 / 10) z ∧
        IsDelayFreeType2Center (-1 / 10) z) ∧
      (∀ τ : ℝ, 0 ≤ τ →
        ∃ (T : ℝ) (w : ℝ → ℂ),
          0 < T ∧ Periodic w T ∧ (∃ t, w t ≠ w 0) ∧ (∀ t, ‖w t‖ = 1) ∧
            IsReducedComplexSol (9 / 10) (-1 / 10) (diracDelayFamily τ) w) := by
  refine ⟨existsUnique_type2_of_eta_pos (by norm_num), fun τ hτ ↦ ?_⟩
  obtain ⟨T, _, w, hT, _, hper, hnc, hnorm, _, hsol⟩ :=
    exists_unitCircle_periodicOrbit_dirac (η := 9 / 10) (κ := -1 / 10) hτ (by norm_num)
      (by norm_num)
  exact ⟨T, w, hT, hper, hnc, hnorm, hsol⟩

/-- Quadrant III six-equilibrium witness `(κ, η) = (-1, -1 / 20)`: has `(N₁, S₁) = (6, 2)` type 1
equilibria in the delay-free system, and every delay-free stable lower-semicircle equilibrium
remains delay-independently asymptotically stable for every admissible delay kernel and every
`τ ≥ 0`. -/
theorem witness_quadrantIII_six_type1_delayIndep :
    (Nat.card (type1EquilibriumSet (-1 / 20 : ℝ) (-1)),
      Nat.card (type1StableEquilibriumSet (-1 / 20 : ℝ) (-1))) = (6, 2) ∧
      ∀ {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ φ τ : ℝ},
        IsAdmissibleDelayKernel l μ σ →
        φ ∈ type1StableEquilibriumSet (-1 / 20 : ℝ) (-1) →
        0 ≤ τ →
        IsSpectrallyAsympStable
          (fun s ↦ polarCharDet (-1 / 20) (-1) 1 φ (laplaceStieltjes μ) s τ) := by
  have hκ : (-1 : ℝ) < -27 / 32 := by norm_num
  have hηp : type1EtaPlus (-1 : ℝ) = 0 := type1UpperBranchParam_neg_one.2
  have hηm : type1EtaMinus (-1 : ℝ) < -1 / 20 := by
    have hlow := type1LowerBranchParam_spec hκ
    have hmono := type1EquilFn_piecewise_mono hκ
    have hle : type1EquilFn (-1 : ℝ) (type1LowerBranchParam (-1)) ≤ type1EquilFn (-1) (1 / 2) := by
      rcases le_total (1 / 2 : ℝ) (type1LowerBranchParam (-1)) with h | h
      · exact hmono.2.1.antitoneOn
          ⟨by linarith [type1UpperBranchParam_neg_one.1], h⟩
          ⟨by linarith [type1UpperBranchParam_neg_one.1, hlow.1.1], le_rfl⟩ h
      · exact hmono.2.2.monotoneOn
          ⟨le_rfl, hlow.1.2.le⟩ ⟨h, by norm_num⟩ h
    rw [type1EquilFn_lowerBranchParam hκ] at hle
    have hval : type1EquilFn (-1 : ℝ) (1 / 2) = -1 / 12 := by rw [type1EquilFn_apply]; norm_num
    linarith
  have hreg3 := type1_delayFree_region3 hκ hηm (lt_min (by norm_num) (by linarith))
  refine ⟨Prod.ext hreg3.1 hreg3.2, ?_⟩
  intro l μ σ φ τ hadm hmem hτ
  rw [mem_type1StableEquilibriumSet_iff] at hmem
  have heq : IsType1Equilibrium (-1 / 20 : ℝ) (-1) φ :=
    ((isDelayFreeType1AsympStable_iff (-1 / 20) (-1) φ).mp hmem).1
  have hφ_neg : φ ∈ Ioo (-Real.pi) 0 :=
    ((isDelayFreeType1AsympStable_iff_lower_and_deriv_pos heq).mp hmem).1
  exact (type1_delayIndep_asympStable (by norm_num) hφ_neg heq hadm hmem hτ).1

/-- Quadrant IV coexistence witness `(κ, η) = (2, -7 / 8)`: lies simultaneously in the Dirac
type 1 Hopf region (`z_a⋆` destabilizing at `τ₀^{(1)}`) and the two-type-2-equilibrium region
(`z_c⋆` undergoing small-delay stabilization and Dirac Hopf bifurcations, coexisting with a
delay-independently unstable saddle `z_s⋆`). -/
theorem witness_quadrantIV_coexistence_hopf :
    let κ : ℝ := 2
    let η : ℝ := -7 / 8
    (κ, η) ∈ type1DiracHopfRegion ∧
      (∀ τ : ℝ, 0 ≤ τ →
        (IsSpectrallyAsympStable
            (fun s ↦ polarCharDet η κ 1 (lowerType1Equil η κ)
              (laplaceStieltjes diracRefMeasure) s τ) ↔
          τ ∈ Ico 0 (type1DiracCritDelay η κ 0))) ∧
      (∃ z_c z_s : ℝ, z_c < z_s ∧ type2EquilibriumSet η κ = {z_c, z_s} ∧
        IsDelayFreeType2Center κ z_c ∧ IsDelayFreeType2Saddle κ z_s) ∧
      (∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀,
        IsSpectrallyAsympStable
          (fun s ↦ cartesianCharDet η κ (type2CenterEquil η κ)
            (laplaceStieltjes diracRefMeasure) s τ)) ∧
      (∀ τ : ℝ, 0 ≤ τ →
        IsSpectrallyUnstable
          (fun s ↦ cartesianCharDet η κ (type2SaddleEquil η κ)
            (laplaceStieltjes diracRefMeasure) s τ)) := by
  dsimp only
  have hparam : type1DiracHopfParam (-7 / 8 : ℝ) = 1 / 2 := by
    rw [type1DiracHopfParam_apply]
    have hsq : Real.sqrt (9 - 8 * (-7 / 8 : ℝ)) = 4 := by
      rw [show (9 - 8 * (-7 / 8 : ℝ)) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  have hreg1 : ((2 : ℝ), (-7 / 8 : ℝ)) ∈ type1DiracHopfRegion := by
    rw [mem_type1DiracHopfRegion_iff, hparam, type1DiracHopfBoundKappa_apply]
    norm_num
  have hsn2 : type2SaddleNodeEtaFn (2 : ℝ) = -2 := by
    have hk0 : type2SaddleNodeKappa (0 : ℝ) = 2 := by rw [type2SaddleNodeKappa_apply]; norm_num
    rw [type2SaddleNodeEtaFn_apply, ← hk0, type2SaddleNodeParam_comp_kappa (by norm_num),
      type2SaddleNodeEta_apply]
    norm_num
  have hηgt : type2SaddleNodeEtaFn (2 : ℝ) < -7 / 8 := by rw [hsn2]; norm_num
  have hsmall := type2CenterEquil_small_delay_effect (isAdmissibleDelayKernel_dirac zero_lt_one)
    (Or.inr ⟨by norm_num, hηgt, by norm_num⟩) (by norm_num)
  obtain ⟨τ₀, hτ₀, hst⟩ := hsmall
  refine ⟨hreg1, fun τ hτ ↦ type1_dirac_asympStable_iff hreg1 hτ,
    type2_delayFree_two_equilibria (by norm_num) hηgt (by norm_num),
    ⟨τ₀, hτ₀, fun τ hτ ↦ (hst τ hτ).1 (by norm_num)⟩,
    fun τ hτ ↦ type2SaddleEquil_delayIndep_unstable
      (isAdmissibleDelayKernel_dirac zero_lt_one) (by norm_num) hηgt (by norm_num) hτ⟩

end Papers.arxiv_2607_17645
