module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leticia Becher, "A Data-Constrained
   Framework for Marine Biogeochemistry Modeling with Applications to the Paranaguá Estuarine
   Complex", arXiv:2603.15580 (v1), https://arxiv.org/abs/2603.15580. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Marine Biogeochemical SMS Dynamics and Knudsen Estuarine Box Models

Formalization of the marine biogeochemical source-minus-sink (SMS) differential equations,
control-volume advection–diffusion conservation, environmental growth-limitation factors, Knudsen
two-box estuarine circulation conservation laws, and coupled Paranaguá Estuarine Complex (PEC)
upper-box nitrate–phytoplankton dynamics under standard Lean axioms.

## Main declarations

- **Monod nutrient limitation**: `Papers.«arxiv-2603.15580».monodFactor`,
  `Papers.«arxiv-2603.15580».monodFactor_self`,
  `Papers.«arxiv-2603.15580».monodFactor_strictMonoOn`.
- **Single-box NP SMS dynamics & Cauchy trajectories**:
  `Papers.«arxiv-2603.15580».singleBoxNitrateSMS`,
  `Papers.«arxiv-2603.15580».singleBoxPhytoSMS`,
  `Papers.«arxiv-2603.15580».singleBoxNitrateSMS_neg_iff`,
  `Papers.«arxiv-2603.15580».singleBoxNitrateSMS_neg_iff_of_pos`,
  `Papers.«arxiv-2603.15580».IsSingleBoxNPSolution`,
  `Papers.«arxiv-2603.15580».IsSingleBoxNPSolution.totalNitrogen_conserved`,
  `Papers.«arxiv-2603.15580».IsSingleBoxNPSolution.totalNitrogen_antitone`,
  `Papers.«arxiv-2603.15580».singleBoxSMS_eq_zero_iff_of_export`,
  `Papers.«arxiv-2603.15580».singleBoxSMS_eq_zero_iff_of_closed`,
  `Papers.«arxiv-2603.15580».isSingleBoxNPSolution_positive_steadyState`,
  `Papers.«arxiv-2603.15580».isSingleBoxNPSolution_positive_steadyState_witness`,
  `Papers.«arxiv-2603.15580».isSingleBoxNPSolution_decay_trajectory`,
  `Papers.«arxiv-2603.15580».IsSingleBoxNPSolution.eqOn_Ici_of_nonneg`,
  `Papers.«arxiv-2603.15580».exonebox02_cauchy_unique`.
- **Control-volume transport & three-box conservation**:
  `Papers.«arxiv-2603.15580».controlVolumeTransportRHS`,
  `Papers.«arxiv-2603.15580».controlVolumeAdvectionOnlyRHS`,
  `Papers.«arxiv-2603.15580».threeBoxAdvectionConservation`,
  `Papers.«arxiv-2603.15580».threeBoxAdvectionDiffusionConservation`.
- **PEC allometric conversions & limiting factors**:
  `Papers.«arxiv-2603.15580».sphereVolumeFromDiameter`,
  `Papers.«arxiv-2603.15580».sphereVolumeFromDiameter_eq_pi_mul_cube_div_six`,
  `Papers.«arxiv-2603.15580».sphereVolumeFromDiameter_pos`,
  `Papers.«arxiv-2603.15580».sphereVolumeFromDiameter_strictMonoOn`,
  `Papers.«arxiv-2603.15580».diatomCellCarbon`, `Papers.«arxiv-2603.15580».otherPhytoCellCarbon`,
  `Papers.«arxiv-2603.15580».cellChlorophyllA`, `Papers.«arxiv-2603.15580».pecTempFactor`,
  `Papers.«arxiv-2603.15580».pecSalinityFactor`, `Papers.«arxiv-2603.15580».pecIrradianceFactor`,
  `Papers.«arxiv-2603.15580».pecTotalLimitingFactor`.
- **Knudsen estuarine box model**:
  `Papers.«arxiv-2603.15580».pecLayerHeight`, `Papers.«arxiv-2603.15580».pecBoxVolume`,
  `Papers.«arxiv-2603.15580».IsKnudsenBalance`,
  `Papers.«arxiv-2603.15580».isKnudsenBalance_iff_fluxes`,
  `Papers.«arxiv-2603.15580».isKnudsenBalance_iff_salinity`.
- **Coupled PEC upper-box model & stationary nitrate calibration**:
  `Papers.«arxiv-2603.15580».twoSpeciesVmax`, `Papers.«arxiv-2603.15580».pecNitrateRHS`,
  `Papers.«arxiv-2603.15580».pecNitrateRHS_calibrated_river_weight`,
  `Papers.«arxiv-2603.15580».pecPhytoRHS`, `Papers.«arxiv-2603.15580».IsPecCoupledSolution`,
  `Papers.«arxiv-2603.15580».IsPecCoupledSolution.hasDerivAt_totalNitrogen`,
  `Papers.«arxiv-2603.15580».IsPecStationaryState`,
  `Papers.«arxiv-2603.15580».IsPecStationaryState.totalNitrogen_balance`,
  `Papers.«arxiv-2603.15580».IsPecStationaryState.washout_or_biomass_branch`,
  `Papers.«arxiv-2603.15580».IsPecStationaryState.cPhy_pos_of_inflow`,
  `Papers.«arxiv-2603.15580».isPecCoupledSolution_const_iff_isPecStationaryState`,
  `Papers.«arxiv-2603.15580».pecStationaryNitrate`,
  `Papers.«arxiv-2603.15580».existsUnique_nonneg_pecNitrateRHS_eq_zero`,
  `Papers.«arxiv-2603.15580».pecStationaryNitrate_lt_of_wRiver_lt`,
  `Papers.«arxiv-2603.15580».pecStationaryNitrate_strictMonoOn_wRiver`,
  `Papers.«arxiv-2603.15580».IsPecNitrateOnlySolution`,
  `Papers.«arxiv-2603.15580».isPecNitrateOnlySolution_const_iff`,
  `Papers.«arxiv-2603.15580».pecRiverWeightFeasibleInterval`,
  `Papers.«arxiv-2603.15580».pecRiverWeightFeasibleInterval_eq`,
  `Papers.«arxiv-2603.15580».calibrated_river_weight_mem_feasibleInterval`,
  `Papers.«arxiv-2603.15580».isPecStationaryState_positive_witness`.

## Source correspondence

- `SymbolsAndAcronyms.tex` (lines 10–48): biogeochemical tracer, limiting-factor, and box-model
  notations in `arXiv:2603.15580v1`.
- `chapterModel.tex` (lines 88–188, Examples 1.2–1.4, Eqs. `eqN01`–`eqP01`, `generaltransporteq`,
  Figure `adv_eixox.tikz`): single-box NP SMS system, Cauchy problem trajectories and uniqueness,
  and control-volume advection–diffusion conservation across a three-box scheme.
- `chapterPEC.tex` (lines 79–281, 403–416, Eqs. `smsPHYcapmodel`, `limitP`, `smsTemp`, `smsSal`,
  `smsNcapmodel`, `fluxo`, `fluxosal`, `EstuarioN`, `EstuarioP`, `estacionario`, Box 2.2):
  spherical cell volume, allometric carbon/chlorophyll conversion, PEC limiting factors, Knudsen
  two-box circulation, and coupled upper-box ODEs.
- `chapterCalibratingEstuary.tex` (lines 36–40, 542–594, 692–728, Eqs. `assumption1Case7`–
  `assumption3Case7`, `ODEcase7calibration01`–`03`, `ODEnitratecalibration01`–`03`): two-species
  diatom maximum growth weighting and riverine nitrate load calibration.

## Formalization notes

- In `chapterPEC.tex` line 147 immediately below Eq. (`smsSal`), the explanatory prose states
  "considering $\beta(10)=0$ and $\beta(20)=0$", whereas Eq. (`smsSal`) itself and Figure 2.5
  (`betaS.pdf`) evaluate to $\beta(20) = 1$ and $\beta(10) = 3/10$, with $\beta(S) = 0$ iff
  $S \le 40/7$. We formalize Eq. (`smsSal`) verbatim and prove `pecSalinityFactor_twenty` and
  `pecSalinityFactor_ten`.
-/

public section

namespace Papers.arxiv_2603_15580

/-! ### Monod Nutrient Limitation -/

/-- Monod saturating nutrient-limitation factor `cN / (K + cN)`. -/
noncomputable def monodFactor (K cN : ℝ) : ℝ := cN / (K + cN)
/-- Function-level unfolding of `monodFactor`. -/
theorem monodFactor_def : monodFactor = fun K cN ↦ cN / (K + cN) := by rfl
/-- Pointwise evaluation of `monodFactor`. -/
@[simp] theorem monodFactor_apply (K cN : ℝ) : monodFactor K cN = cN / (K + cN) := by rfl
/-- At zero nutrient concentration, the Monod limitation factor vanishes. -/
theorem monodFactor_zero (K : ℝ) : monodFactor K 0 = 0 := by simp

/-- At the half-saturation concentration `cN = K > 0`, the Monod factor equals `1 / 2`. -/
theorem monodFactor_self {K : ℝ} (hK : 0 < K) : monodFactor K K = 1 / 2 := by
  rw [monodFactor_apply]
  have hK0 : K ≠ 0 := hK.ne'
  field_simp [hK0]; ring

/-- Non-negativity of the Monod factor for `0 < K` and `0 ≤ cN`. -/
theorem monodFactor_nonneg {K cN : ℝ} (hK : 0 < K) (hcN : 0 ≤ cN) : 0 ≤ monodFactor K cN := by
  rw [monodFactor_apply]; exact div_nonneg hcN (by linarith)

/-- Strict positivity of the Monod factor for `0 < K` and `0 < cN`. -/
theorem monodFactor_pos {K cN : ℝ} (hK : 0 < K) (hcN : 0 < cN) : 0 < monodFactor K cN := by
  rw [monodFactor_apply]; exact div_pos hcN (by linarith)

/-- Strict upper bound `monodFactor K cN < 1` for `0 < K` and `0 ≤ cN`. -/
theorem monodFactor_lt_one {K cN : ℝ} (hK : 0 < K) (hcN : 0 ≤ cN) : monodFactor K cN < 1 := by
  rw [monodFactor_apply, div_lt_one (by linarith)]; linarith

/-- Upper bound `monodFactor K cN ≤ 1` for `0 < K` and `0 ≤ cN`. -/
theorem monodFactor_le_one {K cN : ℝ} (hK : 0 < K) (hcN : 0 ≤ cN) : monodFactor K cN ≤ 1 :=
  (monodFactor_lt_one hK hcN).le

/-- Strict monotonicity of `monodFactor K` on `[0, ∞)` whenever `0 < K`. -/
theorem monodFactor_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (monodFactor K) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  rw [monodFactor_apply, monodFactor_apply, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### Single-Box Nitrate–Phytoplankton SMS Equations and Trajectories -/

/-- Single-box nitrate source-minus-sink tendency combining Monod uptake and remineralization. -/
noncomputable def singleBoxNitrateSMS (vMax K r lam cN cPhy : ℝ) : ℝ :=
  -vMax * monodFactor K cN * cPhy + r * lam * cPhy
/-- Function-level unfolding of `singleBoxNitrateSMS`. -/
theorem singleBoxNitrateSMS_def :
    singleBoxNitrateSMS =
      fun vMax K r lam cN cPhy ↦ -vMax * monodFactor K cN * cPhy + r * lam * cPhy := by rfl
/-- Pointwise evaluation of `singleBoxNitrateSMS`. -/
@[simp] theorem singleBoxNitrateSMS_apply (vMax K r lam cN cPhy : ℝ) :
    singleBoxNitrateSMS vMax K r lam cN cPhy =
      -vMax * monodFactor K cN * cPhy + r * lam * cPhy := by rfl

/-- Single-box phytoplankton source-minus-sink tendency combining Monod growth and mortality. -/
noncomputable def singleBoxPhytoSMS (vMax K lam cN cPhy : ℝ) : ℝ :=
  vMax * monodFactor K cN * cPhy - lam * cPhy
/-- Function-level unfolding of `singleBoxPhytoSMS`. -/
theorem singleBoxPhytoSMS_def :
    singleBoxPhytoSMS = fun vMax K lam cN cPhy ↦ vMax * monodFactor K cN * cPhy - lam * cPhy := by
  rfl
/-- Pointwise evaluation of `singleBoxPhytoSMS`. -/
@[simp] theorem singleBoxPhytoSMS_apply (vMax K lam cN cPhy : ℝ) :
    singleBoxPhytoSMS vMax K lam cN cPhy = vMax * monodFactor K cN * cPhy - lam * cPhy := by rfl

/-- Nitrate accumulates iff remineralization exceeds phytoplankton uptake. -/
theorem singleBoxNitrateSMS_pos_iff (vMax K r lam cN cPhy : ℝ) :
    0 < singleBoxNitrateSMS vMax K r lam cN cPhy ↔
      vMax * monodFactor K cN * cPhy < r * lam * cPhy := by
  rw [singleBoxNitrateSMS_apply]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `0 < cPhy`, nitrate accumulates iff specific uptake is strictly below `r * lam`. -/
theorem singleBoxNitrateSMS_pos_iff_of_pos {vMax K r lam cN cPhy : ℝ} (hcPhy : 0 < cPhy) :
    0 < singleBoxNitrateSMS vMax K r lam cN cPhy ↔ vMax * monodFactor K cN < r * lam := by
  rw [singleBoxNitrateSMS_pos_iff, mul_lt_mul_iff_left₀ hcPhy]

/-- Nitrate depletes iff remineralization is strictly below phytoplankton uptake. -/
theorem singleBoxNitrateSMS_neg_iff (vMax K r lam cN cPhy : ℝ) :
    singleBoxNitrateSMS vMax K r lam cN cPhy < 0 ↔
      r * lam * cPhy < vMax * monodFactor K cN * cPhy := by
  rw [singleBoxNitrateSMS_apply]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `0 < cPhy`, nitrate depletes iff remineralization rate `r * lam` is strictly below
specific uptake. -/
theorem singleBoxNitrateSMS_neg_iff_of_pos {vMax K r lam cN cPhy : ℝ} (hcPhy : 0 < cPhy) :
    singleBoxNitrateSMS vMax K r lam cN cPhy < 0 ↔ r * lam < vMax * monodFactor K cN := by
  rw [singleBoxNitrateSMS_neg_iff, mul_lt_mul_iff_left₀ hcPhy]

/-- For `0 < cPhy`, phytoplankton accumulates iff Monod growth exceeds mortality `lam`. -/
theorem singleBoxPhytoSMS_pos_iff_of_pos {vMax K lam cN cPhy : ℝ} (hcPhy : 0 < cPhy) :
    0 < singleBoxPhytoSMS vMax K lam cN cPhy ↔ lam < vMax * monodFactor K cN := by
  rw [singleBoxPhytoSMS_apply]
  refine ⟨fun h ↦ (mul_lt_mul_iff_left₀ hcPhy).mp (by linarith), fun h ↦ ?_⟩
  linarith [(mul_lt_mul_iff_left₀ hcPhy).mpr h]

/-- For `0 < cPhy`, phytoplankton declines iff mortality `lam` exceeds Monod specific growth. -/
theorem singleBoxPhytoSMS_neg_iff_of_pos {vMax K lam cN cPhy : ℝ} (hcPhy : 0 < cPhy) :
    singleBoxPhytoSMS vMax K lam cN cPhy < 0 ↔ vMax * monodFactor K cN < lam := by
  rw [singleBoxPhytoSMS_apply]
  refine ⟨fun h ↦ (mul_lt_mul_iff_left₀ hcPhy).mp (by linarith), fun h ↦ ?_⟩
  linarith [(mul_lt_mul_iff_left₀ hcPhy).mpr h]

/-- Trajectory predicate for solutions `(cN, cPhy)` of the single-box NP ODE system on `ℝ`. -/
def IsSingleBoxNPSolution (vMax K r lam : ℝ) (cN cPhy : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt cN (singleBoxNitrateSMS vMax K r lam (cN t) (cPhy t)) t ∧
      HasDerivAt cPhy (singleBoxPhytoSMS vMax K lam (cN t) (cPhy t)) t
/-- Function-level unfolding of `IsSingleBoxNPSolution`. -/
theorem isSingleBoxNPSolution_def :
    IsSingleBoxNPSolution = fun vMax K r lam cN cPhy ↦
      ∀ t : ℝ, HasDerivAt cN (singleBoxNitrateSMS vMax K r lam (cN t) (cPhy t)) t ∧
        HasDerivAt cPhy (singleBoxPhytoSMS vMax K lam (cN t) (cPhy t)) t := by rfl
/-- Pointwise characterization of `IsSingleBoxNPSolution`. -/
@[simp] theorem isSingleBoxNPSolution_iff (vMax K r lam : ℝ) (cN cPhy : ℝ → ℝ) :
    IsSingleBoxNPSolution vMax K r lam cN cPhy ↔
      ∀ t : ℝ, HasDerivAt cN (singleBoxNitrateSMS vMax K r lam (cN t) (cPhy t)) t ∧
        HasDerivAt cPhy (singleBoxPhytoSMS vMax K lam (cN t) (cPhy t)) t := by rfl

/-- Sum of single-box nitrate and phytoplankton SMS tendencies equals `-(1 - r) * lam * cPhy`. -/
theorem singleBoxSMS_add (vMax K r lam cN cPhy : ℝ) :
    singleBoxNitrateSMS vMax K r lam cN cPhy + singleBoxPhytoSMS vMax K lam cN cPhy =
      -(1 - r) * lam * cPhy := by
  simp only [singleBoxNitrateSMS_apply, singleBoxPhytoSMS_apply]; ring

/-- Along any single-box NP trajectory, `cN + cPhy` has derivative `-(1 - r) * lam * cPhy`. -/
theorem IsSingleBoxNPSolution.hasDerivAt_totalNitrogen {vMax K r lam : ℝ} {cN cPhy : ℝ → ℝ}
    (hsol : IsSingleBoxNPSolution vMax K r lam cN cPhy) (t : ℝ) :
    HasDerivAt (fun s ↦ cN s + cPhy s) (-(1 - r) * lam * cPhy t) t := by
  rw [← singleBoxSMS_add vMax K r lam (cN t) (cPhy t)]
  exact (hsol t).1.add (hsol t).2

private theorem eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 := by
  have hdiff : Differentiable ℝ f := fun s ↦ (hf s).differentiableAt
  have hmono : Monotone f := monotone_of_deriv_nonneg hdiff fun s ↦ by rw [(hf s).deriv]
  have hanti : Antitone f := antitone_of_deriv_nonpos hdiff fun s ↦ by rw [(hf s).deriv]
  rcases le_total t 0 with ht | ht
  · exact le_antisymm (hmono ht) (hanti ht)
  · exact le_antisymm (hanti ht) (hmono ht)

/-- Under complete remineralization (`r = 1`), total nitrogen `cN t + cPhy t` is conserved. -/
theorem IsSingleBoxNPSolution.totalNitrogen_conserved {vMax K lam : ℝ} {cN cPhy : ℝ → ℝ}
    (hsol : IsSingleBoxNPSolution vMax K 1 lam cN cPhy) (t : ℝ) :
    cN t + cPhy t = cN 0 + cPhy 0 := by
  refine eq_at_zero_of_hasDerivAt_zero (f := fun s ↦ cN s + cPhy s) (fun s ↦ ?_) t
  have h := hsol.hasDerivAt_totalNitrogen s
  have hzero : -(1 - (1 : ℝ)) * lam * cPhy s = 0 := by ring
  rwa [hzero] at h

/-- When `r ≤ 1`, `0 ≤ lam`, and biomass stays non-negative, total nitrogen `cN + cPhy` is
antitone in time. -/
theorem IsSingleBoxNPSolution.totalNitrogen_antitone {vMax K r lam : ℝ} {cN cPhy : ℝ → ℝ}
    (hsol : IsSingleBoxNPSolution vMax K r lam cN cPhy)
    (hr1 : r ≤ 1) (hlam : 0 ≤ lam) (hcPhy : ∀ t, 0 ≤ cPhy t) :
    Antitone (fun t ↦ cN t + cPhy t) := by
  refine antitone_of_deriv_nonpos (fun t ↦ (hsol.hasDerivAt_totalNitrogen t).differentiableAt) ?_
  intro t
  rw [(hsol.hasDerivAt_totalNitrogen t).deriv]
  have hprod : 0 ≤ (1 - r) * lam * cPhy t :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1) hlam) (hcPhy t)
  linarith

/-- With export loss (`r < 1`) and `0 < lam`, single-box equilibria occur iff `cPhy = 0`. -/
theorem singleBoxSMS_eq_zero_iff_of_export {vMax K r lam cN cPhy : ℝ}
    (hlam : 0 < lam) (hr : r < 1) :
    singleBoxNitrateSMS vMax K r lam cN cPhy = 0 ∧
      singleBoxPhytoSMS vMax K lam cN cPhy = 0 ↔ cPhy = 0 := by
  refine ⟨fun ⟨hN, hP⟩ ↦ ?_, ?_⟩
  · have hsum := singleBoxSMS_add vMax K r lam cN cPhy
    rw [hN, hP, add_zero] at hsum
    have hpos : 0 < (1 - r) * lam := mul_pos (sub_pos.mpr hr) hlam
    nlinarith
  · rintro rfl; simp

/-- Under complete recycling (`r = 1`) with `0 < K`, `0 ≤ cN`, and `0 < lam < vMax`, single-box
equilibria hold iff `cPhy = 0` or `cN = lam * K / (vMax - lam)`. -/
theorem singleBoxSMS_eq_zero_iff_of_closed {vMax K lam cN cPhy : ℝ}
    (hK : 0 < K) (hcN : 0 ≤ cN) (hlam : 0 < lam) (hvMax : lam < vMax) :
    singleBoxNitrateSMS vMax K 1 lam cN cPhy = 0 ∧
      singleBoxPhytoSMS vMax K lam cN cPhy = 0 ↔
      cPhy = 0 ∨ cN = lam * K / (vMax - lam) := by
  have hKcN : (K + cN) ≠ 0 := by linarith
  have hvsub : vMax - lam ≠ 0 := by linarith
  simp only [singleBoxNitrateSMS_apply, singleBoxPhytoSMS_apply, monodFactor_apply]
  constructor
  · rintro ⟨_, hP⟩
    by_cases hc : cPhy = 0
    · exact Or.inl hc
    · right
      have hfactor : (vMax * (cN / (K + cN)) - lam) * cPhy = 0 := by linarith
      have hrate : vMax * (cN / (K + cN)) = lam :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hc)
      have hlin : (vMax - lam) * cN = lam * K := by field_simp [hKcN] at hrate; linarith
      exact eq_div_of_mul_eq hvsub (by linarith)
  · rintro (rfl | rfl)
    · simp
    · have hdenom : K + lam * K / (vMax - lam) = vMax * K / (vMax - lam) := by
        field_simp [hvsub]; ring
      have hK_ne : K ≠ 0 := hK.ne'
      have hv_ne : vMax ≠ 0 := by linarith
      constructor <;> { rw [hdenom]; field_simp [hvsub, hK_ne, hv_ne]; ring }

/-- Initial tendencies for the single-box Cauchy benchmark (`cN = 80`, `cPhy = 50`, `vMax = 1.4`,
`K = 0.1`, `r = 0.7`, `lam = 0.05`). -/
theorem singleBox_benchmark_initial_tendencies :
    0 < singleBoxPhytoSMS 1.4 0.1 0.05 80 50 ∧
      singleBoxNitrateSMS 1.4 0.1 0.7 0.05 80 50 < 0 ∧
      singleBoxNitrateSMS 1.4 0.1 0.7 0.05 80 50 +
        singleBoxPhytoSMS 1.4 0.1 0.05 80 50 = -3 / 4 := by
  simp only [singleBoxPhytoSMS_apply, singleBoxNitrateSMS_apply, monodFactor_apply]; norm_num

/-- Under complete remineralization (`r = 1`) with `0 < K` and `0 < lam < vMax`, the constant
state `(cNStar, cPhy0)` with `cNStar = lam * K / (vMax - lam) > 0` solves the single-box NP
ODE system. -/
theorem isSingleBoxNPSolution_positive_steadyState {vMax K lam : ℝ} (cPhy0 : ℝ)
    (hK : 0 < K) (hlam : 0 < lam) (hvMax : lam < vMax) :
    let cNStar := lam * K / (vMax - lam)
    0 < cNStar ∧ IsSingleBoxNPSolution vMax K 1 lam (fun _ ↦ cNStar) (fun _ ↦ cPhy0) := by
  dsimp only
  refine ⟨div_pos (mul_pos hlam hK) (sub_pos.mpr hvMax), fun t ↦ ?_⟩
  obtain ⟨hN0, hP0⟩ :=
    (singleBoxSMS_eq_zero_iff_of_closed hK (div_pos (mul_pos hlam hK) (sub_pos.mpr hvMax)).le
      hlam hvMax (cPhy := cPhy0)).mpr (Or.inr rfl)
  exact ⟨hN0 ▸ hasDerivAt_const t _, hP0 ▸ hasDerivAt_const t cPhy0⟩

/-- Concrete positive-biomass steady-state witness instantiating
`isSingleBoxNPSolution_positive_steadyState` at `cPhy0 = 50`, `vMax = 1.4`, `K = 0.1`,
`lam = 0.05` (`cNStar = 1 / 270 > 0`). -/
theorem isSingleBoxNPSolution_positive_steadyState_witness :
    let cNStar : ℝ := 0.05 * 0.1 / (1.4 - 0.05)
    0 < cNStar ∧ (0 : ℝ) < 50 ∧
      IsSingleBoxNPSolution 1.4 0.1 1 0.05 (fun _ ↦ cNStar) (fun _ ↦ 50) := by
  have h := isSingleBoxNPSolution_positive_steadyState (vMax := 1.4) (K := 0.1) (lam := 0.05)
    50 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, by norm_num, h.2⟩

/-- Explicit closed-form exponential decay trajectory for the zero-uptake (`vMax = 0`),
complete-remineralization (`r = 1`) single-box NP system. -/
theorem isSingleBoxNPSolution_decay_trajectory (lam K cN0 cPhy0 : ℝ) :
    IsSingleBoxNPSolution 0 K 1 lam
      (fun t ↦ cN0 + cPhy0 * (1 - Real.exp (-lam * t)))
      (fun t ↦ cPhy0 * Real.exp (-lam * t)) := by
  intro t
  have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t :=
    (Real.hasDerivAt_exp (-lam * t)).comp t hlin
  refine ⟨?_, ?_⟩
  · convert ((hasDerivAt_const t cN0).add
      ((hasDerivAt_const t cPhy0).mul ((hasDerivAt_const t (1 : ℝ)).sub hexp))) using 1
    simp only [singleBoxNitrateSMS_apply]
    ring
  · convert ((hasDerivAt_const t cPhy0).mul hexp) using 1
    simp only [singleBoxPhytoSMS_apply]
    ring

private theorem monodFactor_abs_sub_le {K x y : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |monodFactor K x - monodFactor K y| ≤ |x - y| / K := by
  have hKx : 0 < K + x := by linarith
  have hKy : 0 < K + y := by linarith
  have hdiff : monodFactor K x - monodFactor K y = K * (x - y) / ((K + x) * (K + y)) := by
    simp only [monodFactor_apply]
    field_simp [hKx.ne', hKy.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos hK, abs_of_pos (mul_pos hKx hKy)]
  have hden : K ^ 2 ≤ (K + x) * (K + y) := by nlinarith
  calc
    K * |x - y| / ((K + x) * (K + y))
        ≤ K * |x - y| / K ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hK) hden
    _ = |x - y| / K := by
          have hK0 : K ≠ 0 := hK.ne'
          field_simp [hK0]

/-- Uniqueness of non-negative-nitrate solutions to the single-box NP Cauchy problem on `[0, ∞)`
via Grönwall's inequality. -/
theorem IsSingleBoxNPSolution.eqOn_Ici_of_nonneg {vMax K r lam : ℝ}
    {cN1 cPhy1 cN2 cPhy2 : ℝ → ℝ}
    (hK : 0 < K) (hvMax : 0 ≤ vMax) (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (h1 : IsSingleBoxNPSolution vMax K r lam cN1 cPhy1)
    (h2 : IsSingleBoxNPSolution vMax K r lam cN2 cPhy2)
    (hcN1 : ∀ t ≥ 0, 0 ≤ cN1 t) (hcN2 : ∀ t ≥ 0, 0 ≤ cN2 t)
    (hN0 : cN1 0 = cN2 0) (hP0 : cPhy1 0 = cPhy2 0) :
    ∀ t ≥ 0, cN1 t = cN2 t ∧ cPhy1 t = cPhy2 t := by
  intro t ht
  let diff : ℝ → ℝ × ℝ := fun s ↦ (cN1 s - cN2 s, cPhy1 s - cPhy2 s)
  let diff' : ℝ → ℝ × ℝ := fun s ↦
    (singleBoxNitrateSMS vMax K r lam (cN1 s) (cPhy1 s) -
       singleBoxNitrateSMS vMax K r lam (cN2 s) (cPhy2 s),
     singleBoxPhytoSMS vMax K lam (cN1 s) (cPhy1 s) -
       singleBoxPhytoSMS vMax K lam (cN2 s) (cPhy2 s))
  have hPhy1_cont : Continuous cPhy1 :=
    continuous_iff_continuousAt.mpr fun s ↦ (h1 s).2.differentiableAt.continuousAt
  have hdiff_cont : Continuous diff :=
    (continuous_iff_continuousAt.mpr fun s ↦
      ((h1 s).1.sub (h2 s).1).differentiableAt.continuousAt).prodMk
      (continuous_iff_continuousAt.mpr fun s ↦
        ((h1 s).2.sub (h2 s).2).differentiableAt.continuousAt)
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hPhy1_cont.continuousOn
  set M := max M0 0
  have hM : ∀ s ∈ Set.Icc (0 : ℝ) t, |cPhy1 s| ≤ M := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM0 s hs).trans (le_max_left M0 0)
  have hM_nn : 0 ≤ M := le_max_right M0 0
  set L := vMax * (M / K + 1) + (r + 1) * lam
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := diff) (f' := diff') (K := L) (a := 0) (b := t)
    hdiff_cont.continuousOn
    (fun s _ ↦ (((h1 s).1.sub (h2 s).1).prodMk ((h1 s).2.sub (h2 s).2)).hasDerivWithinAt)
    (by simp [diff, hN0, hP0])
    (fun s hs ↦ ?_)
    t (Set.right_mem_Icc.mpr ht)
  · simp only [diff, Prod.mk_eq_zero, sub_eq_zero] at hzero
    exact hzero
  · have hs_icc : s ∈ Set.Icc (0 : ℝ) t := Set.Ico_subset_Icc_self hs
    have hs0 : 0 ≤ s := hs.1
    have hN_le : |cN1 s - cN2 s| ≤ ‖diff s‖ := by simp [diff, Real.norm_eq_abs]
    have hP_le : |cPhy1 s - cPhy2 s| ≤ ‖diff s‖ := by simp [diff, Real.norm_eq_abs]
    have hPhy1_s : |cPhy1 s| ≤ M := hM s hs_icc
    have hnorm_nn : 0 ≤ ‖diff s‖ := norm_nonneg _
    set m1 := monodFactor K (cN1 s)
    set m2 := monodFactor K (cN2 s)
    have hm2_abs : |m2| ≤ 1 := by
      rw [abs_of_nonneg (monodFactor_nonneg hK (hcN2 s hs0))]
      exact monodFactor_le_one hK (hcN2 s hs0)
    have hm_diff : |m1 - m2| ≤ |cN1 s - cN2 s| / K :=
      monodFactor_abs_sub_le hK (hcN1 s hs0) (hcN2 s hs0)
    have hprod : |m1 * cPhy1 s - m2 * cPhy2 s| ≤ (M / K + 1) * ‖diff s‖ := by
      have hid : m1 * cPhy1 s - m2 * cPhy2 s =
          (m1 - m2) * cPhy1 s + m2 * (cPhy1 s - cPhy2 s) := by ring
      rw [hid]
      calc
        |(m1 - m2) * cPhy1 s + m2 * (cPhy1 s - cPhy2 s)|
            ≤ |(m1 - m2) * cPhy1 s| + |m2 * (cPhy1 s - cPhy2 s)| := abs_add_le _ _
        _ = |m1 - m2| * |cPhy1 s| + |m2| * |cPhy1 s - cPhy2 s| := by
              rw [abs_mul, abs_mul]
        _ ≤ (|cN1 s - cN2 s| / K) * M + 1 * |cPhy1 s - cPhy2 s| := by
              gcongr
        _ ≤ (‖diff s‖ / K) * M + 1 * ‖diff s‖ := by
              gcongr
        _ = (M / K + 1) * ‖diff s‖ := by ring
    have h1_bound : ‖(diff' s).1‖ ≤ L * ‖diff s‖ := by
      rw [Real.norm_eq_abs]
      have hid1 : (diff' s).1 =
          -vMax * (m1 * cPhy1 s - m2 * cPhy2 s) + r * lam * (cPhy1 s - cPhy2 s) := by
        simp only [diff', singleBoxNitrateSMS_apply, m1, m2]
        ring
      rw [hid1]
      calc
        |-vMax * (m1 * cPhy1 s - m2 * cPhy2 s) + r * lam * (cPhy1 s - cPhy2 s)|
            ≤ |-vMax * (m1 * cPhy1 s - m2 * cPhy2 s)| +
                |r * lam * (cPhy1 s - cPhy2 s)| := abs_add_le _ _
        _ = vMax * |m1 * cPhy1 s - m2 * cPhy2 s| +
              (r * lam) * |cPhy1 s - cPhy2 s| := by
              rw [abs_mul, abs_neg, abs_of_nonneg hvMax, abs_mul,
                abs_of_nonneg (mul_nonneg hr hlam)]
        _ ≤ vMax * ((M / K + 1) * ‖diff s‖) + (r * lam) * ‖diff s‖ := by
              gcongr
        _ ≤ (vMax * (M / K + 1) + (r + 1) * lam) * ‖diff s‖ := by
              have hlam_nn : 0 ≤ lam * ‖diff s‖ := mul_nonneg hlam hnorm_nn
              nlinarith
    have h2_bound : ‖(diff' s).2‖ ≤ L * ‖diff s‖ := by
      rw [Real.norm_eq_abs]
      have hid2 : (diff' s).2 =
          vMax * (m1 * cPhy1 s - m2 * cPhy2 s) - lam * (cPhy1 s - cPhy2 s) := by
        simp only [diff', singleBoxPhytoSMS_apply, m1, m2]
        ring
      rw [hid2]
      calc
        |vMax * (m1 * cPhy1 s - m2 * cPhy2 s) - lam * (cPhy1 s - cPhy2 s)|
            ≤ |vMax * (m1 * cPhy1 s - m2 * cPhy2 s)| +
                |lam * (cPhy1 s - cPhy2 s)| := abs_sub _ _
        _ = vMax * |m1 * cPhy1 s - m2 * cPhy2 s| +
              lam * |cPhy1 s - cPhy2 s| := by
              rw [abs_mul, abs_of_nonneg hvMax, abs_mul, abs_of_nonneg hlam]
        _ ≤ vMax * ((M / K + 1) * ‖diff s‖) + lam * ‖diff s‖ := by
              gcongr
        _ ≤ (vMax * (M / K + 1) + (r + 1) * lam) * ‖diff s‖ := by
              have hrlam_nn : 0 ≤ r * lam * ‖diff s‖ :=
                mul_nonneg (mul_nonneg hr hlam) hnorm_nn
              nlinarith
    exact (Prod.norm_def (diff' s)).trans_le (max_le h1_bound h2_bound)

/-- Uniqueness on `[0, ∞)` for the Example 1.3 single-box NP Cauchy problem (`vMax = 1.4`,
`K = 0.1`, `r = 0.7`, `lam = 0.05`, `cN(0) = 80`, `cPhy(0) = 50`). -/
theorem exonebox02_cauchy_unique {cN1 cPhy1 cN2 cPhy2 : ℝ → ℝ}
    (h1 : IsSingleBoxNPSolution 1.4 0.1 0.7 0.05 cN1 cPhy1)
    (h2 : IsSingleBoxNPSolution 1.4 0.1 0.7 0.05 cN2 cPhy2)
    (hcN1 : ∀ t ≥ 0, 0 ≤ cN1 t) (hcN2 : ∀ t ≥ 0, 0 ≤ cN2 t)
    (hN0 : cN1 0 = 80) (hP0 : cPhy1 0 = 50)
    (hN0' : cN2 0 = 80) (hP0' : cPhy2 0 = 50) :
    ∀ t ≥ 0, cN1 t = cN2 t ∧ cPhy1 t = cPhy2 t :=
  h1.eqOn_Ici_of_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h2 hcN1 hcN2 (hN0.trans hN0'.symm) (hP0.trans hP0'.symm)

/-! ### Control-Volume Advection–Diffusion Conservation and Three-Box Scheme -/

/-- Control-volume tracer conservation tendency decomposing transport into advection, diffusion,
and local biogeochemical source-minus-sink processes. -/
noncomputable def controlVolumeTransportRHS (advRate diffRate smsRate : ℝ) : ℝ :=
  advRate + diffRate + smsRate

/-- Function-level unfolding of `controlVolumeTransportRHS`. -/
theorem controlVolumeTransportRHS_def :
    controlVolumeTransportRHS = fun advRate diffRate smsRate ↦ advRate + diffRate + smsRate := by
  rfl

/-- Pointwise evaluation of `controlVolumeTransportRHS`. -/
@[simp] theorem controlVolumeTransportRHS_apply (advRate diffRate smsRate : ℝ) :
    controlVolumeTransportRHS advRate diffRate smsRate = advRate + diffRate + smsRate := by rfl

/-- Control-volume tracer tendency under pure advection `(advIn - advOut) / vol` and local
biogeochemical source-minus-sink rate `smsRate`. -/
noncomputable def controlVolumeAdvectionOnlyRHS (advIn advOut vol smsRate : ℝ) : ℝ :=
  (advIn - advOut) / vol + smsRate

/-- Function-level unfolding of `controlVolumeAdvectionOnlyRHS`. -/
theorem controlVolumeAdvectionOnlyRHS_def :
    controlVolumeAdvectionOnlyRHS =
      fun advIn advOut vol smsRate ↦ (advIn - advOut) / vol + smsRate := by rfl

/-- Pointwise evaluation of `controlVolumeAdvectionOnlyRHS`. -/
@[simp] theorem controlVolumeAdvectionOnlyRHS_apply (advIn advOut vol smsRate : ℝ) :
    controlVolumeAdvectionOnlyRHS advIn advOut vol smsRate =
      (advIn - advOut) / vol + smsRate := by rfl

/-- Discrete tracer mass conservation across three serially coupled control volumes: interior
advective fluxes `f12` and `f23` telescope so total tracer change equals boundary inflow `f01`
minus outflow `f34` plus total internal SMS production. -/
theorem threeBoxAdvectionConservation {v1 v2 v3 : ℝ}
    (f01 f12 f23 f34 s1 s2 s3 : ℝ) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0) :
    v1 * controlVolumeAdvectionOnlyRHS f01 f12 v1 s1 +
      v2 * controlVolumeAdvectionOnlyRHS f12 f23 v2 s2 +
      v3 * controlVolumeAdvectionOnlyRHS f23 f34 v3 s3 =
      (f01 - f34) + (v1 * s1 + v2 * s2 + v3 * s3) := by
  simp only [controlVolumeAdvectionOnlyRHS_apply]
  field_simp [hv1, hv2, hv3]
  ring

/-- Discrete tracer mass conservation across three serially coupled control volumes combining
advective fluxes `f01, f12, f23, f34`, diffusive fluxes `d01, d12, d23, d34`, and local SMS
rates `s1, s2, s3` (`generaltransporteq`): interior fluxes telescope so total weighted rate equals
net boundary advective and diffusive inflow plus total internal SMS production. -/
theorem threeBoxAdvectionDiffusionConservation {v1 v2 v3 : ℝ}
    (f01 f12 f23 f34 d01 d12 d23 d34 s1 s2 s3 : ℝ)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0) :
    v1 * controlVolumeTransportRHS ((f01 - f12) / v1) ((d01 - d12) / v1) s1 +
      v2 * controlVolumeTransportRHS ((f12 - f23) / v2) ((d12 - d23) / v2) s2 +
      v3 * controlVolumeTransportRHS ((f23 - f34) / v3) ((d23 - d34) / v3) s3 =
      (f01 - f34) + (d01 - d34) + (v1 * s1 + v2 * s2 + v3 * s3) := by
  simp only [controlVolumeTransportRHS_apply]
  field_simp [hv1, hv2, hv3]
  ring

/-! ### PEC Allometric Conversions and Environmental Limiting Factors -/

/-- Volume `(4 / 3) * π * (d / 2) ^ 3` of a spherical phytoplankton cell of diameter `d`. -/
noncomputable def sphereVolumeFromDiameter (d : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * (d / 2) ^ 3

/-- Function-level unfolding of `sphereVolumeFromDiameter`. -/
theorem sphereVolumeFromDiameter_def :
    sphereVolumeFromDiameter = fun d ↦ (4 / 3 : ℝ) * Real.pi * (d / 2) ^ 3 := by rfl

/-- Pointwise evaluation of `sphereVolumeFromDiameter`. -/
@[simp] theorem sphereVolumeFromDiameter_apply (d : ℝ) :
    sphereVolumeFromDiameter d = (4 / 3 : ℝ) * Real.pi * (d / 2) ^ 3 := by rfl

/-- Equivalent diameter-cubed form `π * d ^ 3 / 6` of `sphereVolumeFromDiameter d`. -/
theorem sphereVolumeFromDiameter_eq_pi_mul_cube_div_six (d : ℝ) :
    sphereVolumeFromDiameter d = Real.pi * d ^ 3 / 6 := by
  rw [sphereVolumeFromDiameter_apply]
  ring

/-- Strict positivity of spherical cell volume for positive diameter `0 < d`. -/
theorem sphereVolumeFromDiameter_pos {d : ℝ} (hd : 0 < d) :
    0 < sphereVolumeFromDiameter d := by
  rw [sphereVolumeFromDiameter_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Strict monotonicity of `sphereVolumeFromDiameter` on `[0, ∞)`. -/
theorem sphereVolumeFromDiameter_strictMonoOn :
    StrictMonoOn sphereVolumeFromDiameter (Set.Ici 0) := by
  intro x _ y _ hxy
  rw [sphereVolumeFromDiameter_eq_pi_mul_cube_div_six,
    sphereVolumeFromDiameter_eq_pi_mul_cube_div_six]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcube : x ^ 3 < y ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hxy
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcube hpi) (by norm_num)

/-- Allometric cellular carbon mass for diatoms as a function of cell volume `V`. -/
noncomputable def diatomCellCarbon (V : ℝ) : ℝ := 0.288 / V ^ (0.811 : ℝ)
/-- Function-level unfolding of `diatomCellCarbon`. -/
theorem diatomCellCarbon_def : diatomCellCarbon = fun V ↦ 0.288 / V ^ (0.811 : ℝ) := by rfl
/-- Pointwise evaluation of `diatomCellCarbon`. -/
@[simp] theorem diatomCellCarbon_apply (V : ℝ) :
    diatomCellCarbon V = 0.288 / V ^ (0.811 : ℝ) := by rfl

/-- Allometric cellular carbon mass for non-diatom phytoplankton as a function of volume `V`. -/
noncomputable def otherPhytoCellCarbon (V : ℝ) : ℝ := 0.216 / V ^ (0.939 : ℝ)
/-- Function-level unfolding of `otherPhytoCellCarbon`. -/
theorem otherPhytoCellCarbon_def :
    otherPhytoCellCarbon = fun V ↦ 0.216 / V ^ (0.939 : ℝ) := by rfl
/-- Pointwise evaluation of `otherPhytoCellCarbon`. -/
@[simp] theorem otherPhytoCellCarbon_apply (V : ℝ) :
    otherPhytoCellCarbon V = 0.216 / V ^ (0.939 : ℝ) := by rfl

/-- Cellular chlorophyll-a mass from cellular carbon mass at fixed `0.02` ratio. -/
noncomputable def cellChlorophyllA (cMass : ℝ) : ℝ := 0.02 * cMass
/-- Function-level unfolding of `cellChlorophyllA`. -/
theorem cellChlorophyllA_def : cellChlorophyllA = fun cMass ↦ 0.02 * cMass := by rfl
/-- Pointwise evaluation of `cellChlorophyllA`. -/
@[simp] theorem cellChlorophyllA_apply (cMass : ℝ) : cellChlorophyllA cMass = 0.02 * cMass := by
  rfl

/-- Positivity of diatom cellular carbon and chlorophyll-a mass for `0 < V`. -/
theorem diatomCellCarbon_pos {V : ℝ} (hV : 0 < V) :
    0 < diatomCellCarbon V ∧ 0 < cellChlorophyllA (diatomCellCarbon V) := by
  have hc : 0 < diatomCellCarbon V := by
    rw [diatomCellCarbon_apply]; exact div_pos (by norm_num) (Real.rpow_pos_of_pos hV _)
  exact ⟨hc, by rw [cellChlorophyllA_apply]; positivity⟩

/-- Positivity of non-diatom phytoplankton cellular carbon and chlorophyll-a mass for `0 < V`. -/
theorem otherPhytoCellCarbon_pos {V : ℝ} (hV : 0 < V) :
    0 < otherPhytoCellCarbon V ∧ 0 < cellChlorophyllA (otherPhytoCellCarbon V) := by
  have hc : 0 < otherPhytoCellCarbon V := by
    rw [otherPhytoCellCarbon_apply]; exact div_pos (by norm_num) (Real.rpow_pos_of_pos hV _)
  exact ⟨hc, by rw [cellChlorophyllA_apply]; positivity⟩

/-- Piecewise-linear upper-box water temperature growth-limitation factor. -/
noncomputable def pecTempFactor (T : ℝ) : ℝ := min 1 (0.6 + 0.08 * (30 - T))
/-- Function-level unfolding of `pecTempFactor`. -/
theorem pecTempFactor_def : pecTempFactor = fun T ↦ min 1 (0.6 + 0.08 * (30 - T)) := by rfl
/-- Pointwise evaluation of `pecTempFactor`. -/
@[simp] theorem pecTempFactor_apply (T : ℝ) :
    pecTempFactor T = min 1 (0.6 + 0.08 * (30 - T)) := by rfl
/-- Temperatures `T ≤ 25` impose no thermal growth limitation (`pecTempFactor T = 1`). -/
theorem pecTempFactor_eq_one_of_le {T : ℝ} (hT : T ≤ 25) : pecTempFactor T = 1 := by
  rw [pecTempFactor_apply, min_eq_left]; linarith
/-- On the winter temperature range `[18, 25]`, `pecTempFactor` equals `1`. -/
theorem pecTempFactor_eq_one_on_winter {T : ℝ} (hT : T ∈ Set.Icc 18 25) : pecTempFactor T = 1 :=
  pecTempFactor_eq_one_of_le hT.2
/-- Exact value `pecTempFactor 25 = 1` at the onset of summer thermal limitation. -/
theorem pecTempFactor_twentyFive : pecTempFactor 25 = 1 := by rw [pecTempFactor_apply]; norm_num
/-- Exact value `pecTempFactor 30 = 3 / 5` (`60%` growth ceiling at `30 °C`). -/
theorem pecTempFactor_thirty : pecTempFactor 30 = 3 / 5 := by rw [pecTempFactor_apply]; norm_num
/-- Universal upper bound `pecTempFactor T ≤ 1`. -/
theorem pecTempFactor_le_one (T : ℝ) : pecTempFactor T ≤ 1 := by
  rw [pecTempFactor_apply]; exact min_le_left _ _

/-- Exact non-negativity characterization `0 ≤ pecTempFactor T ↔ T ≤ 75 / 2`. -/
theorem pecTempFactor_nonneg_iff (T : ℝ) : 0 ≤ pecTempFactor T ↔ T ≤ 75 / 2 := by
  rw [pecTempFactor_apply, le_min_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨by norm_num, by linarith⟩⟩

/-- `pecTempFactor` is antitone across all temperatures `T : ℝ`. -/
theorem pecTempFactor_antitone : Antitone pecTempFactor := fun _ _ hxy ↦ by
  simp only [pecTempFactor_apply]; exact min_le_min_left 1 (by linarith)

/-- `pecTempFactor` is continuous on `ℝ`. -/
theorem pecTempFactor_continuous : Continuous pecTempFactor := by
  rw [pecTempFactor_def]
  exact continuous_const.min
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))

/-- Piecewise-linear upper-box salinity growth-limitation factor clamped to `[0, 1]`. -/
noncomputable def pecSalinityFactor (S : ℝ) : ℝ := max 0 (min 1 (1 - 0.07 * (20 - S)))
/-- Function-level unfolding of `pecSalinityFactor`. -/
theorem pecSalinityFactor_def :
    pecSalinityFactor = fun S ↦ max 0 (min 1 (1 - 0.07 * (20 - S))) := by rfl
/-- Pointwise evaluation of `pecSalinityFactor`. -/
@[simp] theorem pecSalinityFactor_apply (S : ℝ) :
    pecSalinityFactor S = max 0 (min 1 (1 - 0.07 * (20 - S))) := by rfl
/-- Universal non-negativity `0 ≤ pecSalinityFactor S`. -/
theorem pecSalinityFactor_nonneg (S : ℝ) : 0 ≤ pecSalinityFactor S := by
  rw [pecSalinityFactor_apply]; exact le_max_left _ _
/-- Universal upper bound `pecSalinityFactor S ≤ 1`. -/
theorem pecSalinityFactor_le_one (S : ℝ) : pecSalinityFactor S ≤ 1 := by
  rw [pecSalinityFactor_apply]; exact max_le (by norm_num) (min_le_left _ _)
/-- Salinities `20 ≤ S` impose no osmotic growth limitation (`pecSalinityFactor S = 1`). -/
theorem pecSalinityFactor_eq_one_of_ge {S : ℝ} (hS : 20 ≤ S) : pecSalinityFactor S = 1 := by
  rw [pecSalinityFactor_apply, min_eq_left (by linarith), max_eq_right (by norm_num)]
/-- On the ideal marine salinity interval `[20, 35]`, `pecSalinityFactor` equals `1`. -/
theorem pecSalinityFactor_eq_one_on_ideal {S : ℝ} (hS : S ∈ Set.Icc 20 35) :
    pecSalinityFactor S = 1 := pecSalinityFactor_eq_one_of_ge hS.1

/-- Exact vanishing locus `pecSalinityFactor S = 0 ↔ S ≤ 40 / 7`. -/
theorem pecSalinityFactor_eq_zero_iff (S : ℝ) : pecSalinityFactor S = 0 ↔ S ≤ 40 / 7 := by
  rw [pecSalinityFactor_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases min_le_iff.mp ((max_le_iff.mp (le_of_eq h)).2) with h1 | h2 <;> linarith
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Extreme low-salinity scenarios `S ≤ 5` clamp `pecSalinityFactor S` to `0`. -/
theorem pecSalinityFactor_eq_zero_of_le_five {S : ℝ} (hS : S ≤ 5) : pecSalinityFactor S = 0 :=
  (pecSalinityFactor_eq_zero_iff S).mpr (by linarith)
/-- Exact evaluation `pecSalinityFactor 20 = 1` (hence non-zero). -/
theorem pecSalinityFactor_twenty : pecSalinityFactor 20 = 1 ∧ pecSalinityFactor 20 ≠ 0 := by
  rw [pecSalinityFactor_apply]; norm_num
/-- Exact evaluation `pecSalinityFactor 10 = 3 / 10` (hence non-zero). -/
theorem pecSalinityFactor_ten : pecSalinityFactor 10 = 3 / 10 ∧ pecSalinityFactor 10 ≠ 0 := by
  rw [pecSalinityFactor_apply]; norm_num

/-- `pecSalinityFactor` is monotone across all salinities `S : ℝ`. -/
theorem pecSalinityFactor_monotone : Monotone pecSalinityFactor := fun _ _ hxy ↦ by
  simp only [pecSalinityFactor_apply]; exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

/-- `pecSalinityFactor` is continuous on `ℝ`. -/
theorem pecSalinityFactor_continuous : Continuous pecSalinityFactor := by
  rw [pecSalinityFactor_def]
  exact continuous_const.max
    (continuous_const.min
      (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))))

/-- Non-limiting estuarine solar irradiance factor, identically equal to `1`. -/
def pecIrradianceFactor (_I : ℝ) : ℝ := 1
/-- Function-level unfolding of `pecIrradianceFactor`. -/
theorem pecIrradianceFactor_def : pecIrradianceFactor = fun _I ↦ 1 := by rfl
/-- Pointwise evaluation of `pecIrradianceFactor`. -/
@[simp] theorem pecIrradianceFactor_apply (I : ℝ) : pecIrradianceFactor I = 1 := by rfl

/-- Multiplicative four-factor environmental phytoplankton growth limitation function. -/
noncomputable def pecTotalLimitingFactor (K cN T S I : ℝ) : ℝ :=
  monodFactor K cN * pecTempFactor T * pecSalinityFactor S * pecIrradianceFactor I
/-- Function-level unfolding of `pecTotalLimitingFactor`. -/
theorem pecTotalLimitingFactor_def :
    pecTotalLimitingFactor = fun K cN T S I ↦
      monodFactor K cN * pecTempFactor T * pecSalinityFactor S * pecIrradianceFactor I := by rfl
/-- Pointwise evaluation of `pecTotalLimitingFactor`. -/
@[simp] theorem pecTotalLimitingFactor_apply (K cN T S I : ℝ) :
    pecTotalLimitingFactor K cN T S I =
      monodFactor K cN * pecTempFactor T * pecSalinityFactor S * pecIrradianceFactor I := by rfl

/-- Specific phytoplankton growth rate equals `vMax * pecTotalLimitingFactor K cN T sUp I`. -/
theorem pecGrowthRate_eq_mul_pecTotalLimitingFactor (vMax K cN T sUp I : ℝ) :
    pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K)) =
      vMax * pecTotalLimitingFactor K cN T sUp I := by
  rw [pecTotalLimitingFactor_apply, monodFactor_apply, pecIrradianceFactor_apply, add_comm K cN]
  ring

/-- For `0 < K`, `0 ≤ cN`, and `T ≤ 75 / 2`, the total limiting factor lies in `[0, 1]`. -/
theorem pecTotalLimitingFactor_bounds {K cN T : ℝ} (S I : ℝ)
    (hK : 0 < K) (hcN : 0 ≤ cN) (hT : T ≤ 75 / 2) :
    0 ≤ pecTotalLimitingFactor K cN T S I ∧ pecTotalLimitingFactor K cN T S I ≤ 1 := by
  rw [pecTotalLimitingFactor_apply, pecIrradianceFactor_apply, mul_one]
  have hm0 := monodFactor_nonneg hK hcN; have hm1 := monodFactor_le_one hK hcN
  have ht0 := (pecTempFactor_nonneg_iff T).mpr hT; have ht1 := pecTempFactor_le_one T
  have hs0 := pecSalinityFactor_nonneg S; have hs1 := pecSalinityFactor_le_one S
  refine ⟨mul_nonneg (mul_nonneg hm0 ht0) hs0, ?_⟩
  have hmt : monodFactor K cN * pecTempFactor T ≤ 1 := by
    simpa using mul_le_mul hm1 ht1 ht0 zero_le_one
  simpa using mul_le_mul hmt hs1 hs0 zero_le_one

/-! ### Knudsen Two-Box Estuarine Circulation Model -/

/-- Equal layer depth `H / 2` of the upper and lower boxes in the two-box discretization. -/
noncomputable def pecLayerHeight (H : ℝ) : ℝ := H / 2
/-- Function-level unfolding of `pecLayerHeight`. -/
theorem pecLayerHeight_def : pecLayerHeight = fun H ↦ H / 2 := by rfl
/-- Pointwise evaluation of `pecLayerHeight`. -/
@[simp] theorem pecLayerHeight_apply (H : ℝ) : pecLayerHeight H = H / 2 := by rfl

/-- Volume `Lx * Ly * (H / 2)` of each equal-height box in the two-layer estuarine domain. -/
noncomputable def pecBoxVolume (Lx Ly H : ℝ) : ℝ := Lx * Ly * (H / 2)
/-- Function-level unfolding of `pecBoxVolume`. -/
theorem pecBoxVolume_def : pecBoxVolume = fun Lx Ly H ↦ Lx * Ly * (H / 2) := by rfl
/-- Pointwise evaluation of `pecBoxVolume`. -/
@[simp] theorem pecBoxVolume_apply (Lx Ly H : ℝ) : pecBoxVolume Lx Ly H = Lx * Ly * (H / 2) := by
  rfl

/-- Box volume equals horizontal area `Lx * Ly` times `pecLayerHeight H`, partitioning total
estuarine water volume `Lx * Ly * H` into two equal halves. -/
theorem two_mul_pecBoxVolume (Lx Ly H : ℝ) :
    pecBoxVolume Lx Ly H = Lx * Ly * pecLayerHeight H ∧
      2 * pecBoxVolume Lx Ly H = Lx * Ly * H := by
  rw [pecBoxVolume_apply, pecLayerHeight_apply]
  exact ⟨rfl, by ring⟩

/-- Volume and salt conservation balance of the Knudsen two-box estuarine circulation model. -/
def IsKnudsenBalance (qRiver qOcean qEbm sUp sLow : ℝ) : Prop :=
  qEbm = qRiver + qOcean ∧ sUp * qEbm = sLow * qOcean
/-- Function-level unfolding of `IsKnudsenBalance`. -/
theorem isKnudsenBalance_def :
    IsKnudsenBalance = fun qRiver qOcean qEbm sUp sLow ↦
      qEbm = qRiver + qOcean ∧ sUp * qEbm = sLow * qOcean := by rfl
/-- Pointwise characterization of `IsKnudsenBalance`. -/
@[simp] theorem isKnudsenBalance_iff (qRiver qOcean qEbm sUp sLow : ℝ) :
    IsKnudsenBalance qRiver qOcean qEbm sUp sLow ↔
      qEbm = qRiver + qOcean ∧ sUp * qEbm = sLow * qOcean := by rfl

/-- Unique solution of the Knudsen conservation system for `(qOcean, qEbm)` when `sLow ≠ sUp`. -/
theorem isKnudsenBalance_iff_fluxes {qRiver qOcean qEbm sUp sLow : ℝ} (hs : sLow ≠ sUp) :
    IsKnudsenBalance qRiver qOcean qEbm sUp sLow ↔
      qOcean = sUp / (sLow - sUp) * qRiver ∧ qEbm = sLow / (sLow - sUp) * qRiver := by
  have hsub : sLow - sUp ≠ 0 := sub_ne_zero.mpr hs
  rw [isKnudsenBalance_iff]
  constructor
  · rintro ⟨hq, hsal⟩
    have hOcean : qOcean = sUp / (sLow - sUp) * qRiver := by
      rw [hq] at hsal; field_simp [hsub]; linarith
    refine ⟨hOcean, ?_⟩
    rw [hq, hOcean]; field_simp [hsub]; ring
  · rintro ⟨hOcean, hEbm⟩
    refine ⟨?_, ?_⟩
    · rw [hOcean, hEbm]; field_simp [hsub]; ring
    · rw [hOcean, hEbm]; field_simp [hsub]

/-- Positivity of oceanic inflow and estuarine outflow when `0 < qRiver` and `0 < sUp < sLow`. -/
theorem IsKnudsenBalance.fluxes_pos {qRiver qOcean qEbm sUp sLow : ℝ}
    (h : IsKnudsenBalance qRiver qOcean qEbm sUp sLow)
    (hqR : 0 < qRiver) (hsUp : 0 < sUp) (hs : sUp < sLow) :
    0 < qOcean ∧ 0 < qEbm := by
  obtain ⟨hOcean, hEbm⟩ := (isKnudsenBalance_iff_fluxes hs.ne').mp h
  have hdiff : 0 < sLow - sUp := sub_pos.mpr hs
  rw [hOcean, hEbm]
  exact ⟨mul_pos (div_pos hsUp hdiff) hqR, mul_pos (div_pos (lt_trans hsUp hs) hdiff) hqR⟩

/-- Extrapolation of upper-box salinity `sUp` from volume fluxes and ocean salinity `sLow`. -/
theorem isKnudsenBalance_iff_salinity {qRiver qOcean qEbm sUp sLow : ℝ}
    (hq : qRiver + qOcean ≠ 0) :
    IsKnudsenBalance qRiver qOcean qEbm sUp sLow ↔
      qEbm = qRiver + qOcean ∧ sUp = sLow * qOcean / (qRiver + qOcean) := by
  rw [isKnudsenBalance_iff]
  refine ⟨fun ⟨hEbm, hsal⟩ ↦ ⟨hEbm, eq_div_of_mul_eq hq (by rwa [hEbm] at hsal)⟩, ?_⟩
  rintro ⟨hEbm, hsUp⟩
  exact ⟨hEbm, by rw [hEbm, hsUp, div_mul_cancel₀ _ hq]⟩

/-- Extrapolated upper-box salinity satisfies `0 ≤ sUp ≤ sLow` under non-negative inflows. -/
theorem IsKnudsenBalance.sUp_bounds {qRiver qOcean qEbm sUp sLow : ℝ}
    (h : IsKnudsenBalance qRiver qOcean qEbm sUp sLow)
    (hqR : 0 ≤ qRiver) (hqO : 0 ≤ qOcean) (hqPos : 0 < qRiver + qOcean) (hsLow : 0 ≤ sLow) :
    0 ≤ sUp ∧ sUp ≤ sLow := by
  obtain ⟨_, hsUp⟩ := (isKnudsenBalance_iff_salinity hqPos.ne').mp h
  rw [hsUp]
  exact ⟨div_nonneg (mul_nonneg hsLow hqO) hqPos.le, (div_le_iff₀ hqPos).mpr (by nlinarith)⟩

/-! ### Coupled PEC Biogeochemical Model and Stationary Nitrate Calibration -/

/-- Weighted effective maximum specific growth rate for a two-species diatom assemblage. -/
noncomputable def twoSpeciesVmax (wPhy vMax1 vMax2 : ℝ) : ℝ :=
  wPhy * vMax1 + (1 - wPhy) * vMax2

/-- Function-level unfolding of `twoSpeciesVmax`. -/
theorem twoSpeciesVmax_def :
    twoSpeciesVmax = fun wPhy vMax1 vMax2 ↦ wPhy * vMax1 + (1 - wPhy) * vMax2 := by rfl

/-- Pointwise evaluation of `twoSpeciesVmax`. -/
@[simp] theorem twoSpeciesVmax_apply (wPhy vMax1 vMax2 : ℝ) :
    twoSpeciesVmax wPhy vMax1 vMax2 = wPhy * vMax1 + (1 - wPhy) * vMax2 := by rfl

/-- Partition of total phytoplankton concentration into proportions `wPhy` and `1 - wPhy` and
exact aggregation of species-specific maximum growth rates into `twoSpeciesVmax`. -/
theorem twoSpecies_biomass_partition (wPhy cPhy vMax1 vMax2 : ℝ) :
    wPhy * cPhy + (1 - wPhy) * cPhy = cPhy ∧
      (wPhy * cPhy) * vMax1 + ((1 - wPhy) * cPhy) * vMax2 =
        twoSpeciesVmax wPhy vMax1 vMax2 * cPhy := by
  rw [twoSpeciesVmax_apply]
  exact ⟨by ring, by ring⟩

/-- Convex-combination bounds for `twoSpeciesVmax` when `0 ≤ wPhy ≤ 1`. -/
theorem twoSpeciesVmax_bounds {wPhy : ℝ} (vMax1 vMax2 : ℝ) (hw0 : 0 ≤ wPhy) (hw1 : wPhy ≤ 1) :
    min vMax1 vMax2 ≤ twoSpeciesVmax wPhy vMax1 vMax2 ∧
      twoSpeciesVmax wPhy vMax1 vMax2 ≤ max vMax1 vMax2 := by
  rw [twoSpeciesVmax_apply]
  have h1w : 0 ≤ 1 - wPhy := sub_nonneg.mpr hw1
  have hmin1 := min_le_left vMax1 vMax2; have hmin2 := min_le_right vMax1 vMax2
  have hmax1 := le_max_left vMax1 vMax2; have hmax2 := le_max_right vMax1 vMax2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Coupled PEC upper-box nitrate right-hand side. -/
noncomputable def pecNitrateRHS
    (wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy : ℝ) : ℝ :=
  (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox + r * lam * cPhy
    - pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * cN / (cN + K))
    - (cN * qEbm) / volBox
/-- Function-level unfolding of `pecNitrateRHS`. -/
theorem pecNitrateRHS_def :
    pecNitrateRHS =
      fun wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy ↦
        (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox + r * lam * cPhy
          - pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * cN / (cN + K))
          - (cN * qEbm) / volBox := by rfl
/-- Pointwise evaluation of `pecNitrateRHS`. -/
@[simp] theorem pecNitrateRHS_apply
    (wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy : ℝ) :
    pecNitrateRHS wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy =
      (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox + r * lam * cPhy
        - pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * cN / (cN + K))
        - (cN * qEbm) / volBox := by rfl

/-- The calibrated riverine nitrate multiplier `0.588` equals `40%` of the baseline `1.47`
multiplier, matching the specialized `0.588` upper-box nitrate RHS. -/
theorem pecNitrateRHS_calibrated_river_weight
    (volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy : ℝ) :
    (0.588 : ℝ) = 0.4 * 1.47 ∧
      pecNitrateRHS 0.588 volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy =
        pecNitrateRHS (0.4 * 1.47) volBox r lam K vMax T sUp
          cNRiver qRiver cNLow qOcean qEbm cN cPhy := by
  have hw : (0.588 : ℝ) = 0.4 * 1.47 := by norm_num
  exact ⟨hw, by rw [hw]⟩

/-- Coupled PEC upper-box phytoplankton right-hand side. -/
noncomputable def pecPhytoRHS
    (volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy : ℝ) : ℝ :=
  cPhy * (pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K)) - lam - qEbm / volBox)
    + (cPhyLow * qOcean) / volBox
/-- Function-level unfolding of `pecPhytoRHS`. -/
theorem pecPhytoRHS_def :
    pecPhytoRHS = fun volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy ↦
      cPhy * (pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K)) - lam -
        qEbm / volBox) + (cPhyLow * qOcean) / volBox := by rfl
/-- Pointwise evaluation of `pecPhytoRHS`. -/
@[simp] theorem pecPhytoRHS_apply (volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy : ℝ) :
    pecPhytoRHS volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy =
      cPhy * (pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K)) - lam -
        qEbm / volBox) + (cPhyLow * qOcean) / volBox := by rfl

/-- Trajectory predicate for the non-autonomous coupled PEC upper-box ODE system. -/
def IsPecCoupledSolution (wRiver volBox r lam K : ℝ)
    (vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt cN (pecNitrateRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
      (cNRiver t) (qRiver t) (cNLow t) (qOcean t) (qEbm t) (cN t) (cPhy t)) t ∧
    HasDerivAt cPhy (pecPhytoRHS volBox lam K (vMax t) (T t) (sUp t)
      (cPhyLow t) (qOcean t) (qEbm t) (cN t) (cPhy t)) t
/-- Function-level unfolding of `IsPecCoupledSolution`. -/
theorem isPecCoupledSolution_def :
    IsPecCoupledSolution = fun wRiver volBox r lam K
        vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy ↦
      ∀ t : ℝ,
        HasDerivAt cN (pecNitrateRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
          (cNRiver t) (qRiver t) (cNLow t) (qOcean t) (qEbm t) (cN t) (cPhy t)) t ∧
        HasDerivAt cPhy (pecPhytoRHS volBox lam K (vMax t) (T t) (sUp t)
          (cPhyLow t) (qOcean t) (qEbm t) (cN t) (cPhy t)) t := by rfl
/-- Pointwise characterization of `IsPecCoupledSolution`. -/
@[simp] theorem isPecCoupledSolution_iff (wRiver volBox r lam K : ℝ)
    (vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ → ℝ) :
    IsPecCoupledSolution wRiver volBox r lam K
        vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy ↔
      ∀ t : ℝ,
        HasDerivAt cN (pecNitrateRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
          (cNRiver t) (qRiver t) (cNLow t) (qOcean t) (qEbm t) (cN t) (cPhy t)) t ∧
        HasDerivAt cPhy (pecPhytoRHS volBox lam K (vMax t) (T t) (sUp t)
          (cPhyLow t) (qOcean t) (qEbm t) (cN t) (cPhy t)) t := by rfl

/-- Stationary-state condition for the coupled PEC upper-box model. -/
def IsPecStationaryState
    (wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ) :
    Prop :=
  pecNitrateRHS wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy = 0 ∧
    pecPhytoRHS volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy = 0
/-- Function-level unfolding of `IsPecStationaryState`. -/
theorem isPecStationaryState_def :
    IsPecStationaryState =
      fun wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy ↦
        pecNitrateRHS wRiver volBox r lam K vMax T sUp
          cNRiver qRiver cNLow qOcean qEbm cN cPhy = 0 ∧
          pecPhytoRHS volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy = 0 := by rfl
/-- Pointwise characterization of `IsPecStationaryState`. -/
@[simp] theorem isPecStationaryState_iff
    (wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ) :
    IsPecStationaryState wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy ↔
      pecNitrateRHS wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cN cPhy = 0 ∧
        pecPhytoRHS volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy = 0 := by rfl

/-- Constant concentrations `(fun _ ↦ cN, fun _ ↦ cPhy)` solve the coupled PEC ODE system iff
`(cN, cPhy)` satisfies `IsPecStationaryState` at every time `t`. -/
theorem isPecCoupledSolution_const_iff_isPecStationaryState (wRiver volBox r lam K cN cPhy : ℝ)
    (vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm : ℝ → ℝ) :
    IsPecCoupledSolution wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow cPhyLow qOcean qEbm (fun _ ↦ cN) (fun _ ↦ cPhy) ↔
      ∀ t : ℝ, IsPecStationaryState wRiver volBox r lam K (vMax t) (T t) (sUp t)
        (cNRiver t) (qRiver t) (cNLow t) (cPhyLow t) (qOcean t) (qEbm t) cN cPhy := by
  rw [isPecCoupledSolution_iff]
  refine forall_congr' fun t ↦ ?_
  rw [isPecStationaryState_iff]
  exact ⟨fun ⟨hN, hP⟩ ↦ ⟨hN.unique (hasDerivAt_const t cN), hP.unique (hasDerivAt_const t cPhy)⟩,
    fun ⟨hN, hP⟩ ↦ ⟨hN ▸ hasDerivAt_const t cN, hP ▸ hasDerivAt_const t cPhy⟩⟩

/-- Non-negativity of upper-box tendencies along the orthant boundary `cN = 0` and `cPhy = 0`. -/
theorem pecRHS_boundary_nonneg
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ}
    (hvol : 0 < volBox) (hwR : 0 ≤ wRiver) (hcNR : 0 ≤ cNRiver) (hqR : 0 ≤ qRiver)
    (hcNL : 0 ≤ cNLow) (hcPL : 0 ≤ cPhyLow) (hqO : 0 ≤ qOcean) (hr : 0 ≤ r) (hlam : 0 ≤ lam)
    (hcPhy : 0 ≤ cPhy) :
    0 ≤ pecNitrateRHS wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm 0 cPhy ∧
      0 ≤ pecPhytoRHS volBox lam K vMax T sUp cPhyLow qOcean qEbm cN 0 := by
  simp only [pecNitrateRHS_apply, pecPhytoRHS_apply, mul_zero, zero_div, zero_mul, sub_zero,
    zero_add]
  exact ⟨by positivity, by positivity⟩

/-- Upper-box total nitrogen balance canceling nonlinear biological uptake identically. -/
theorem pecNitrateRHS_add_pecPhytoRHS
    (wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ) :
    pecNitrateRHS wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy +
      pecPhytoRHS volBox lam K vMax T sUp cPhyLow qOcean qEbm cN cPhy =
      (wRiver * cNRiver * qRiver) / volBox + ((cNLow + cPhyLow) * qOcean) / volBox
        - (1 - r) * lam * cPhy - ((cN + cPhy) * qEbm) / volBox := by
  simp only [pecNitrateRHS_apply, pecPhytoRHS_apply]; ring

/-- Along any coupled PEC upper-box trajectory, total upper-box nitrogen `cN + cPhy`
differentiates to net external riverine and oceanic supply minus un-remineralized mortality and
estuarine flushing export. -/
theorem IsPecCoupledSolution.hasDerivAt_totalNitrogen {wRiver volBox r lam K : ℝ}
    {vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ → ℝ}
    (hsol : IsPecCoupledSolution wRiver volBox r lam K vMax T sUp
      cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy) (t : ℝ) :
    HasDerivAt (fun s ↦ cN s + cPhy s)
      ((wRiver * cNRiver t * qRiver t) / volBox +
        ((cNLow t + cPhyLow t) * qOcean t) / volBox -
        (1 - r) * lam * cPhy t - ((cN t + cPhy t) * qEbm t) / volBox) t := by
  rw [← pecNitrateRHS_add_pecPhytoRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
    (cNRiver t) (qRiver t) (cNLow t) (cPhyLow t) (qOcean t) (qEbm t) (cN t) (cPhy t)]
  exact (hsol t).1.add (hsol t).2

/-- At any stationary state of the coupled PEC upper-box model, total nitrogen export via
un-remineralized mortality and estuarine flushing balances riverine and oceanic nitrogen supply. -/
theorem IsPecStationaryState.totalNitrogen_balance
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ}
    (hst : IsPecStationaryState wRiver volBox r lam K vMax T sUp
      cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy) :
    ((1 - r) * lam + qEbm / volBox) * cPhy + (qEbm / volBox) * cN =
      (wRiver * cNRiver * qRiver) / volBox + ((cNLow + cPhyLow) * qOcean) / volBox := by
  obtain ⟨hN, hP⟩ := (isPecStationaryState_iff wRiver volBox r lam K vMax T sUp
    cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy).mp hst
  have hsum := pecNitrateRHS_add_pecPhytoRHS wRiver volBox r lam K vMax T sUp
    cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy
  rw [hN, hP, zero_add] at hsum
  have halg :
      (wRiver * cNRiver * qRiver) / volBox + ((cNLow + cPhyLow) * qOcean) / volBox -
        (1 - r) * lam * cPhy - ((cN + cPhy) * qEbm) / volBox =
      (wRiver * cNRiver * qRiver) / volBox + ((cNLow + cPhyLow) * qOcean) / volBox -
        (((1 - r) * lam + qEbm / volBox) * cPhy + (qEbm / volBox) * cN) := by ring
  linarith

/-- Without lower-box phytoplankton inflow (`cPhyLow = 0`), every non-negative-mortality
stationary state of the coupled PEC upper-box model lies on either the phytoplankton washout branch
`cPhy = 0` or the positive-biomass `R*` branch where maximum temperature-and-salinity-limited
specific growth exceeds `lam + qEbm / volBox`. -/
theorem IsPecStationaryState.washout_or_biomass_branch
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy : ℝ}
    (hst : IsPecStationaryState wRiver volBox r lam K vMax T sUp
      cNRiver qRiver cNLow 0 qOcean qEbm cN cPhy)
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm) (hlam : 0 ≤ lam) (hcN : 0 ≤ cN) :
    cPhy = 0 ∧ cN = (wRiver * cNRiver * qRiver + cNLow * qOcean) / qEbm ∨
      (cPhy ≠ 0 ∧ lam + qEbm / volBox < pecTempFactor T * pecSalinityFactor sUp * vMax ∧
        cN = ((lam + qEbm / volBox) * K) /
          (pecTempFactor T * pecSalinityFactor sUp * vMax - (lam + qEbm / volBox))) := by
  obtain ⟨hN, hP⟩ := (isPecStationaryState_iff wRiver volBox r lam K vMax T sUp
    cNRiver qRiver cNLow 0 qOcean qEbm cN cPhy).mp hst
  by_cases hcPhy : cPhy = 0
  · left
    refine ⟨hcPhy, ?_⟩
    simp only [hcPhy, pecNitrateRHS_apply, mul_zero, zero_mul, zero_div, add_zero, sub_zero] at hN
    have hvol0 : volBox ≠ 0 := hvol.ne'
    have hqEbm0 : qEbm ≠ 0 := hqEbm.ne'
    have hlin : wRiver * cNRiver * qRiver + cNLow * qOcean - cN * qEbm = 0 := by
      field_simp [hvol0] at hN
      linarith
    exact eq_div_of_mul_eq hqEbm0 (by linarith)
  · right
    rw [pecPhytoRHS_apply, zero_mul, zero_div, add_zero] at hP
    have hrate_eq :
        (pecTempFactor T * pecSalinityFactor sUp * vMax) * (cN / (cN + K)) =
          lam + qEbm / volBox := by
      have hfac := (mul_eq_zero.mp hP).resolve_left hcPhy
      have halg :
          pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K)) - lam -
            qEbm / volBox =
          (pecTempFactor T * pecSalinityFactor sUp * vMax) * (cN / (cN + K)) -
            (lam + qEbm / volBox) := by ring
      linarith
    have hloss_pos : 0 < lam + qEbm / volBox := by linarith [div_pos hqEbm hvol]
    have hcK_pos : 0 < cN + K := by linarith
    have hmonod_nn : 0 ≤ cN / (cN + K) := div_nonneg hcN hcK_pos.le
    have hmonod_lt : cN / (cN + K) < 1 := (div_lt_one hcK_pos).mpr (by linarith)
    have hgMax_pos : 0 < pecTempFactor T * pecSalinityFactor sUp * vMax := by
      by_contra! hgMax_le
      have hprod_le :
          (pecTempFactor T * pecSalinityFactor sUp * vMax) * (cN / (cN + K)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hgMax_le hmonod_nn
      linarith
    have hlt : lam + qEbm / volBox < pecTempFactor T * pecSalinityFactor sUp * vMax := by
      calc
        lam + qEbm / volBox
            = (pecTempFactor T * pecSalinityFactor sUp * vMax) * (cN / (cN + K)) :=
          hrate_eq.symm
        _ < (pecTempFactor T * pecSalinityFactor sUp * vMax) * 1 :=
          mul_lt_mul_of_pos_left hmonod_lt hgMax_pos
        _ = pecTempFactor T * pecSalinityFactor sUp * vMax := mul_one _
    refine ⟨hcPhy, hlt, ?_⟩
    have hcK_ne : cN + K ≠ 0 := hcK_pos.ne'
    have hdiff_ne :
        pecTempFactor T * pecSalinityFactor sUp * vMax - (lam + qEbm / volBox) ≠ 0 := by
      linarith
    have hmul :
        (pecTempFactor T * pecSalinityFactor sUp * vMax) * cN =
          (lam + qEbm / volBox) * (cN + K) := by
      calc
        (pecTempFactor T * pecSalinityFactor sUp * vMax) * cN
            = (pecTempFactor T * pecSalinityFactor sUp * vMax) *
                ((cN / (cN + K)) * (cN + K)) := by
              rw [div_mul_cancel₀ _ hcK_ne]
        _ = (pecTempFactor T * pecSalinityFactor sUp * vMax) * (cN / (cN + K)) * (cN + K) := by
              ring
        _ = (lam + qEbm / volBox) * (cN + K) := by rw [hrate_eq]
    exact eq_div_of_mul_eq hdiff_ne (by linarith)

/-- Closed-form non-negative stationary upper-box nitrate concentration solving
`pecNitrateRHS ... cN cPhy = 0` for prescribed `cPhy` and positive flushing. -/
noncomputable def pecStationaryNitrate
    (wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy : ℝ) : ℝ :=
  let supply := (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox + r * lam * cPhy
  let uptake := pecTempFactor T * pecSalinityFactor sUp * vMax * cPhy
  let flush := qEbm / volBox; let linCoeff := flush * K + uptake - supply
  (-linCoeff + Real.sqrt (linCoeff ^ 2 + 4 * flush * supply * K)) / (2 * flush)
/-- Function-level unfolding of `pecStationaryNitrate`. -/
theorem pecStationaryNitrate_def :
    pecStationaryNitrate = fun wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean
        qEbm cPhy ↦
      let supply := (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox +
        r * lam * cPhy
      let uptake := pecTempFactor T * pecSalinityFactor sUp * vMax * cPhy
      let flush := qEbm / volBox; let linCoeff := flush * K + uptake - supply
      (-linCoeff + Real.sqrt (linCoeff ^ 2 + 4 * flush * supply * K)) / (2 * flush) := by rfl
/-- Pointwise evaluation of `pecStationaryNitrate`. -/
@[simp] theorem pecStationaryNitrate_apply
    (wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy : ℝ) :
    pecStationaryNitrate wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy =
      let supply := (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox +
        r * lam * cPhy
      let uptake := pecTempFactor T * pecSalinityFactor sUp * vMax * cPhy
      let flush := qEbm / volBox; let linCoeff := flush * K + uptake - supply
      (-linCoeff + Real.sqrt (linCoeff ^ 2 + 4 * flush * supply * K)) / (2 * flush) := by rfl

/-- `pecStationaryNitrate` is non-negative and solves `pecNitrateRHS ... cN cPhy = 0`. -/
theorem pecStationaryNitrate_spec
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm)
    (hSupply : 0 ≤ (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox +
      r * lam * cPhy) :
    0 ≤ pecStationaryNitrate wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy ∧
      pecNitrateRHS wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm
        (pecStationaryNitrate wRiver volBox r lam K vMax T sUp
          cNRiver qRiver cNLow qOcean qEbm cPhy) cPhy = 0 := by
  rw [pecStationaryNitrate_apply]
  set S0 := (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox + r * lam * cPhy
  set U := pecTempFactor T * pecSalinityFactor sUp * vMax * cPhy
  set a := qEbm / volBox; set B := a * K + U - S0
  set cStar := (-B + Real.sqrt (B ^ 2 + 4 * a * S0 * K)) / (2 * a)
  have ha : 0 < a := div_pos hqEbm hvol
  have h4 : 0 ≤ 4 * a * S0 * K := by positivity
  have hsqrt_ge : B ≤ Real.sqrt (B ^ 2 + 4 * a * S0 * K) :=
    (le_abs_self B).trans ((Real.sqrt_sq_eq_abs B).symm ▸ Real.sqrt_le_sqrt (by linarith))
  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
  have h2a_ne : 2 * a ≠ 0 := by linarith
  have hlin : 2 * a * cStar + B = Real.sqrt (B ^ 2 + 4 * a * S0 * K) := by
    dsimp [cStar]; field_simp [h2a_ne]; ring
  have hsq : (2 * a * cStar + B) ^ 2 = B ^ 2 + 4 * a * S0 * K := by
    rw [hlin, Real.sq_sqrt (by positivity)]
  have h4a : 4 * a * (a * cStar ^ 2 + B * cStar - S0 * K) = 0 := by linarith
  have hquad : a * cStar ^ 2 + B * cStar - S0 * K = 0 :=
    (mul_eq_zero.mp h4a).resolve_left (by linarith)
  have hcK : cStar + K ≠ 0 := by linarith [div_nonneg (by linarith : 0 ≤ -B +
      Real.sqrt (B ^ 2 + 4 * a * S0 * K)) (by linarith : 0 ≤ 2 * a)]
  rw [pecNitrateRHS_apply]
  have hU_eq : pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * cStar / (cStar + K)) =
      U * cStar / (cStar + K) := by dsimp [U]; ring
  have ha_eq : (cStar * qEbm) / volBox = a * cStar := by dsimp [a]; ring
  change S0 - pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * cStar / (cStar + K)) -
      (cStar * qEbm) / volBox = 0
  rw [hU_eq, ha_eq]; field_simp [hcK]; dsimp [B] at hquad; linarith

/-- Strict decrease of `pecNitrateRHS` in `cN` on `[0, ∞)`. -/
theorem pecNitrateRHS_strictAntiOn
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm)
    (hvMax : 0 ≤ vMax) (hcPhy : 0 ≤ cPhy) (hT : T ≤ 75 / 2) :
    StrictAntiOn
      (fun cN ↦ pecNitrateRHS wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cN cPhy) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy; simp only [pecNitrateRHS_apply]
  have ht0 : 0 ≤ pecTempFactor T := (pecTempFactor_nonneg_iff T).mpr hT
  have hs0 : 0 ≤ pecSalinityFactor sUp := pecSalinityFactor_nonneg sUp
  have hU : 0 ≤ pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy) := by positivity
  have hmonod : x / (x + K) ≤ y / (y + K) := by
    simpa only [monodFactor_apply, add_comm K] using (monodFactor_strictMonoOn hK hx hy hxy).le
  have hbio :
      pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * x / (x + K)) ≤
        pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * y / (y + K)) := by
    have h1 : pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * x / (x + K)) =
        (pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy)) * (x / (x + K)) := by ring
    have h2 : pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy * y / (y + K)) =
        (pecTempFactor T * pecSalinityFactor sUp * (vMax * cPhy)) * (y / (y + K)) := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hmonod hU
  linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hqEbm) hvol]

/-- For `0 ≤ cN`, `pecNitrateRHS` vanishes iff `cN = pecStationaryNitrate ...`. -/
theorem pecNitrateRHS_eq_zero_iff_eq_pecStationaryNitrate
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm)
    (hvMax : 0 ≤ vMax) (hcPhy : 0 ≤ cPhy) (hT : T ≤ 75 / 2)
    (hSupply : 0 ≤ (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox +
      r * lam * cPhy) (hcN : 0 ≤ cN) :
    pecNitrateRHS wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cN cPhy = 0 ↔
      cN = pecStationaryNitrate wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy := by
  obtain ⟨hcStar0, hcStarEq⟩ := pecStationaryNitrate_spec hvol hK hqEbm hSupply
  have hanti := pecNitrateRHS_strictAntiOn (wRiver := wRiver) (r := r) (lam := lam) (sUp := sUp)
    (cNRiver := cNRiver) (qRiver := qRiver) (cNLow := cNLow) (qOcean := qOcean)
    hvol hK hqEbm hvMax hcPhy hT
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hcStarEq⟩
  rcases lt_trichotomy cN (pecStationaryNitrate wRiver volBox r lam K vMax T sUp
      cNRiver qRiver cNLow qOcean qEbm cPhy) with hlt | heq | hgt
  · linarith [hanti hcN hcStar0 hlt]
  · exact heq
  · linarith [hanti hcStar0 hcN hgt]

/-- Existence and uniqueness of a non-negative stationary upper-box nitrate concentration. -/
theorem existsUnique_nonneg_pecNitrateRHS_eq_zero
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm)
    (hvMax : 0 ≤ vMax) (hcPhy : 0 ≤ cPhy) (hT : T ≤ 75 / 2)
    (hSupply : 0 ≤ (wRiver * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox +
      r * lam * cPhy) :
    ∃! cN : ℝ, 0 ≤ cN ∧
      pecNitrateRHS wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cN cPhy = 0 :=
  ⟨pecStationaryNitrate wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy,
    pecStationaryNitrate_spec hvol hK hqEbm hSupply,
    fun _ ⟨hcN, h0⟩ ↦ (pecNitrateRHS_eq_zero_iff_eq_pecStationaryNitrate
      hvol hK hqEbm hvMax hcPhy hT hSupply hcN).mp h0⟩

/-- Strict monotonicity of `pecStationaryNitrate` in `wRiver` when `0 < cNRiver * qRiver`. -/
theorem pecStationaryNitrate_lt_of_wRiver_lt
    {w1 w2 volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm)
    (hvMax : 0 ≤ vMax) (hcPhy : 0 ≤ cPhy) (hT : T ≤ 75 / 2) (hRiverPos : 0 < cNRiver * qRiver)
    (hSupply1 : 0 ≤ (w1 * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox +
      r * lam * cPhy) (hw : w1 < w2) :
    pecStationaryNitrate w1 volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy <
      pecStationaryNitrate w2 volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy := by
  have hdiff_pos : 0 < ((w2 - w1) * (cNRiver * qRiver)) / volBox :=
    div_pos (mul_pos (sub_pos.mpr hw) hRiverPos) hvol
  have hSupply2 :
      0 ≤ (w2 * cNRiver * qRiver) / volBox + (cNLow * qOcean) / volBox + r * lam * cPhy := by
    have heq : (w2 * cNRiver * qRiver) / volBox - (w1 * cNRiver * qRiver) / volBox =
        ((w2 - w1) * (cNRiver * qRiver)) / volBox := by ring
    linarith
  obtain ⟨hc1_0, hc1_eq⟩ := pecStationaryNitrate_spec (wRiver := w1) hvol hK hqEbm hSupply1
  obtain ⟨hc2_0, hc2_eq⟩ := pecStationaryNitrate_spec (wRiver := w2) hvol hK hqEbm hSupply2
  set c1 := pecStationaryNitrate w1 volBox r lam K vMax T sUp
    cNRiver qRiver cNLow qOcean qEbm cPhy
  set c2 := pecStationaryNitrate w2 volBox r lam K vMax T sUp
    cNRiver qRiver cNLow qOcean qEbm cPhy
  have hshift :
      pecNitrateRHS w2 volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm c1 cPhy -
        pecNitrateRHS w1 volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm c1 cPhy =
        ((w2 - w1) * (cNRiver * qRiver)) / volBox := by simp only [pecNitrateRHS_apply]; ring
  have hpos_at_c1 : 0 < pecNitrateRHS w2 volBox r lam K vMax T sUp
      cNRiver qRiver cNLow qOcean qEbm c1 cPhy := by linarith
  by_contra! hle
  have hanti := pecNitrateRHS_strictAntiOn (wRiver := w2) (r := r) (lam := lam) (sUp := sUp)
    (cNRiver := cNRiver) (qRiver := qRiver) (cNLow := cNLow) (qOcean := qOcean)
    hvol hK hqEbm hvMax hcPhy hT
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hc2_eq; linarith
  · linarith [hanti hc2_0 hc1_0 hlt]

/-- `StrictMonoOn` packaging of `pecStationaryNitrate` in `wRiver` on `[0, ∞)` when background
oceanic and remineralization nitrate supply is non-negative and `0 < cNRiver * qRiver`. -/
theorem pecStationaryNitrate_strictMonoOn_wRiver
    {volBox r lam K vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhy : ℝ}
    (hvol : 0 < volBox) (hK : 0 < K) (hqEbm : 0 < qEbm)
    (hvMax : 0 ≤ vMax) (hcPhy : 0 ≤ cPhy) (hT : T ≤ 75 / 2) (hRiverPos : 0 < cNRiver * qRiver)
    (hBgSupply : 0 ≤ (cNLow * qOcean) / volBox + r * lam * cPhy) :
    StrictMonoOn
      (fun wRiver ↦ pecStationaryNitrate wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy) (Set.Ici 0) := by
  intro w1 hw1 w2 _ hw
  rw [Set.mem_Ici] at hw1
  have hR : 0 ≤ (w1 * cNRiver * qRiver) / volBox := by
    rw [mul_assoc]; exact div_nonneg (mul_nonneg hw1 hRiverPos.le) hvol.le
  exact pecStationaryNitrate_lt_of_wRiver_lt hvol hK hqEbm hvMax hcPhy hT hRiverPos (by linarith)
    hw

/-- Positive oceanic phytoplankton inflow (`0 < cPhyLow`, `0 < qOcean`) forces strictly positive
upper-box phytoplankton concentration `0 < cPhy` at any stationary state whose net specific
growth rate stays strictly below `lam + qEbm / volBox`. -/
theorem IsPecStationaryState.cPhy_pos_of_inflow
    {wRiver volBox r lam K vMax T sUp cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy : ℝ}
    (hst : IsPecStationaryState wRiver volBox r lam K vMax T sUp
      cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy)
    (hvol : 0 < volBox) (hcPhyLow : 0 < cPhyLow) (hqOcean : 0 < qOcean)
    (hsub : pecTempFactor T * pecSalinityFactor sUp * vMax * (cN / (cN + K)) <
      lam + qEbm / volBox) :
    0 < cPhy := by
  obtain ⟨_, hP⟩ := (isPecStationaryState_iff wRiver volBox r lam K vMax T sUp
    cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy).mp hst
  rw [pecPhytoRHS_apply] at hP
  have hinflow : 0 < (cPhyLow * qOcean) / volBox := div_pos (mul_pos hcPhyLow hqOcean) hvol
  have hloss : 0 < lam + qEbm / volBox -
      pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K)) := by
    have halg : pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K)) =
        pecTempFactor T * pecSalinityFactor sUp * vMax * (cN / (cN + K)) := by ring
    linarith
  have hprod : cPhy * (lam + qEbm / volBox -
      pecTempFactor T * pecSalinityFactor sUp * (vMax * cN / (cN + K))) =
      (cPhyLow * qOcean) / volBox := by linarith
  exact pos_of_mul_pos_left (hprod.symm ▸ hinflow) hloss.le

/-- Trajectory predicate for the nitrate-only calibration ODE (`ODEnitratecalibration01`) with
prescribed upper-box phytoplankton concentration `cPhyUp`. -/
def IsPecNitrateOnlySolution (wRiver volBox r lam K : ℝ)
    (vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhyUp cN : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt cN (pecNitrateRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
      (cNRiver t) (qRiver t) (cNLow t) (qOcean t) (qEbm t) (cN t) (cPhyUp t)) t

/-- Function-level unfolding of `IsPecNitrateOnlySolution`. -/
theorem isPecNitrateOnlySolution_def :
    IsPecNitrateOnlySolution = fun wRiver volBox r lam K
        vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhyUp cN ↦
      ∀ t : ℝ,
        HasDerivAt cN (pecNitrateRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
          (cNRiver t) (qRiver t) (cNLow t) (qOcean t) (qEbm t) (cN t) (cPhyUp t)) t := by rfl

/-- Pointwise characterization of `IsPecNitrateOnlySolution`. -/
@[simp] theorem isPecNitrateOnlySolution_iff (wRiver volBox r lam K : ℝ)
    (vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhyUp cN : ℝ → ℝ) :
    IsPecNitrateOnlySolution wRiver volBox r lam K
        vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhyUp cN ↔
      ∀ t : ℝ,
        HasDerivAt cN (pecNitrateRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
          (cNRiver t) (qRiver t) (cNLow t) (qOcean t) (qEbm t) (cN t) (cPhyUp t)) t := by rfl

/-- A constant nitrate profile `fun _ ↦ cN` solves the nitrate-only calibration ODE iff
`pecNitrateRHS` vanishes along `(cN, cPhyUp t)` at every instant `t` (`ODEnitratecalibration03`).
-/
theorem isPecNitrateOnlySolution_const_iff (wRiver volBox r lam K cN : ℝ)
    (vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhyUp : ℝ → ℝ) :
    IsPecNitrateOnlySolution wRiver volBox r lam K
        vMax T sUp cNRiver qRiver cNLow qOcean qEbm cPhyUp (fun _ ↦ cN) ↔
      ∀ t : ℝ,
        pecNitrateRHS wRiver volBox r lam K (vMax t) (T t) (sUp t)
          (cNRiver t) (qRiver t) (cNLow t) (qOcean t) (qEbm t) cN (cPhyUp t) = 0 := by
  rw [isPecNitrateOnlySolution_iff]
  refine forall_congr' fun t ↦ ?_
  exact ⟨fun hN ↦ hN.unique (hasDerivAt_const t cN), fun hN ↦ hN ▸ hasDerivAt_const t cN⟩

/-- Conservative search interval `[0.4 * 1.47, 0.6 * 1.47]` (`40%` to `60%` of the baseline `1.47`
riverine nitrate multiplier) used in the Section 5.4 calibration of `w_river`. -/
def pecRiverWeightFeasibleInterval : Set ℝ :=
  Set.Icc (0.4 * 1.47 : ℝ) (0.6 * 1.47)

/-- Function-level unfolding of `pecRiverWeightFeasibleInterval`. -/
theorem pecRiverWeightFeasibleInterval_def :
    pecRiverWeightFeasibleInterval = Set.Icc (0.4 * 1.47 : ℝ) (0.6 * 1.47) := by rfl

/-- Explicit decimal endpoints `[0.588, 0.882]` of `pecRiverWeightFeasibleInterval`. -/
theorem pecRiverWeightFeasibleInterval_eq :
    pecRiverWeightFeasibleInterval = Set.Icc (0.588 : ℝ) 0.882 := by
  rw [pecRiverWeightFeasibleInterval_def]
  norm_num

/-- The calibrated riverine nitrate multiplier `0.588` lies at the lower endpoint of
`pecRiverWeightFeasibleInterval`. -/
theorem calibrated_river_weight_mem_feasibleInterval :
    (0.588 : ℝ) ∈ pecRiverWeightFeasibleInterval := by
  rw [pecRiverWeightFeasibleInterval_eq, Set.mem_Icc]
  norm_num

/-- Non-degenerate positive stationary-state witness for the coupled PEC upper-box model and
Knudsen estuarine circulation (`wRiver = 0.588`, `volBox = 1e9`, `r = 0.7`, `lam = 0.05`,
`K = 0.1`, `vMax = 1.4`, `T = 25`, `sUp = 20`, `sLow = 30`, `cNRiver = 25`, `qRiver = 1e8`,
`cNLow = 4.9375`, `cPhyLow = 3.5`, `qOcean = 2e8`, `qEbm = 3e8`, `cN = 0.025`, `cPhy = 10`). -/
theorem isPecStationaryState_positive_witness :
    let wRiver : ℝ := 0.588
    let volBox : ℝ := 1e9
    let r : ℝ := 0.7
    let lam : ℝ := 0.05
    let K : ℝ := 0.1
    let vMax : ℝ := 1.4
    let T : ℝ := 25
    let sUp : ℝ := 20
    let cNRiver : ℝ := 25
    let qRiver : ℝ := 1e8
    let cNLow : ℝ := 4.9375
    let cPhyLow : ℝ := 3.5
    let qOcean : ℝ := 2e8
    let qEbm : ℝ := qRiver + qOcean
    let cN : ℝ := 0.025
    let cPhy : ℝ := 10
    wRiver ∈ pecRiverWeightFeasibleInterval ∧
      0 < cNRiver ∧ 0 < qRiver ∧ 0 < cNLow ∧ 0 < cPhyLow ∧ 0 < qOcean ∧
      IsKnudsenBalance qRiver qOcean qEbm sUp 30 ∧
      0 < cN ∧ 0 < cPhy ∧
      IsPecStationaryState wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow cPhyLow qOcean qEbm cN cPhy ∧
      pecStationaryNitrate wRiver volBox r lam K vMax T sUp
        cNRiver qRiver cNLow qOcean qEbm cPhy = cN ∧
      pecTempFactor T * pecSalinityFactor sUp * vMax * (cN / (cN + K)) <
        lam + qEbm / volBox := by
  dsimp only
  have hN : pecNitrateRHS 0.588 1e9 0.7 0.05 0.1 1.4 25 20
      25 1e8 4.9375 2e8 (1e8 + 2e8) 0.025 10 = 0 := by
    rw [pecNitrateRHS_apply, pecTempFactor_twentyFive, pecSalinityFactor_twenty.1]
    norm_num
  have hP : pecPhytoRHS 1e9 0.05 0.1 1.4 25 20 3.5 2e8 (1e8 + 2e8) 0.025 10 = 0 := by
    rw [pecPhytoRHS_apply, pecTempFactor_twentyFive, pecSalinityFactor_twenty.1]
    norm_num
  have hStat : IsPecStationaryState 0.588 1e9 0.7 0.05 0.1 1.4 25 20
      25 1e8 4.9375 3.5 2e8 (1e8 + 2e8) 0.025 10 :=
    (isPecStationaryState_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hN, hP⟩
  have hcStar : pecStationaryNitrate 0.588 1e9 0.7 0.05 0.1 1.4 25 20
      25 1e8 4.9375 2e8 (1e8 + 2e8) 10 = 0.025 :=
    ((pecNitrateRHS_eq_zero_iff_eq_pecStationaryNitrate (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hN).symm
  refine ⟨calibrated_river_weight_mem_feasibleInterval,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨rfl, by norm_num⟩, by norm_num, by norm_num, hStat, hcStar, ?_⟩
  rw [pecTempFactor_twentyFive, pecSalinityFactor_twenty.1]
  norm_num

end Papers.arxiv_2603_15580
