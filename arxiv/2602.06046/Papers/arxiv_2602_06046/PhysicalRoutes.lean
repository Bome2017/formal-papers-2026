module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadeus Brandes, "The Preservation
   Tradeoff: A Thermodynamic Bound in the Diminishing-Returns Regime", arXiv:2602.06046 (v2),
   https://arxiv.org/abs/2602.06046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06046.PreservationBand
public import PaperLib.InformationTheory.ChannelCapacity.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Physical Derivations, Validation Models, and Falsifiability

This module formalizes Section 3 (Physical Derivation of the Diminishing-Returns Regime),
Section 6 (Illustrative Examples and Scope, including Falsifiability), and Appendix B
(Thermodynamic Bound on the Rate Parameter) of Amadeus Brandes's *"The Preservation Tradeoff:
A Thermodynamic Bound in the Diminishing-Returns Regime"* (`arXiv:2602.06046v2`):

1. **Information-Theoretic Route (Section 3.1, Eqs. 4–5)**: connecting Gallager's finite-blocklength
   error exponent $P_{\mathrm{error}} = \exp(-n E(r))$ at coding rate $r < C$ on a
   `InformationTheory.DiscreteChannel` with redundancy scaling $n = \beta \kappa$ to the
   exponential-saturation form $R(\kappa) = 1 - \exp(-\beta E(r) \kappa)$, together with the
   concavity-driven monotonicity of the error exponent as $r \to C^-$.
2. **Thermodynamic Route & Extensive/Intensive Normalization (Section 3.2 & Appendix B, Eqs. 6–10,
   29–30)**: Landauer's bit-erasure cost $k_B T \ln 2$, Crooks's fluctuation odds ratio
   $P_F / P_R = \exp((W - \Delta F) / (k_B T))$, thermodynamic reliability
   $R(\kappa) = 1 - \exp(-\beta \gamma \kappa)$, information-dissipation and rate-parameter
   bounds, and the biophysical ATP/GTP extensive-intensive decomposition
   $W_{\mathrm{diss}} = n_{\mathrm{ATP}} \Delta\mu$,
   $\kappa = W_{\mathrm{diss}} / W_{\mathrm{budget}}$, and
   $a = \eta_{\mathrm{cpl}} W_{\mathrm{budget}} / (k_B T) \in [2, 3]$.
3. **Dual-Route Convergence (Section 3.3, Eq. 11)**: exact equivalence of the
   information-theoretic and thermodynamic reliability curves under matched coupling
   $a = \beta_{\mathrm{info}} E(r) = \beta_{\mathrm{th}} \gamma$.
4. **ARQ / TCP Normalized Reliability Improvement & Falsifiability (Section 6, Eqs. 17–19,
   Sec. 6.2)**:
   isomorphism of the ARQ reliability model $R(n) = 1 - p^n$ under baseline normalization
   $\tilde{R}(\kappa) = (R(\kappa) - R_0) / (1 - R_0)$ with $a = n_{\max} \ln(1 / p)$, and a
   convex-exponent threshold witness $g(\kappa) = \kappa^2$ exhibiting $\mathcal{S}_{1/2} < 1$
   and $T_{\mathrm{eff}}(3/5) > T_{\mathrm{eff}}(1/2)$.

## Main declarations

* `Papers.arxiv_2602_06046.gallagerErrorProb`,
  `Papers.arxiv_2602_06046.gallagerReliability`,
  `Papers.arxiv_2602_06046.gallagerReliability_eq_expSaturation`,
  `Papers.arxiv_2602_06046.isDiminishingReturnsRegime_gallager`,
  `Papers.arxiv_2602_06046.errorExponent_strictAntiOn_of_concave`,
  `Papers.arxiv_2602_06046.gallager_optimum_strictMono_rate`.
* `Papers.arxiv_2602_06046.landauerBitCost`,
  `Papers.arxiv_2602_06046.crooksOddsRatio`,
  `Papers.arxiv_2602_06046.thermoReliability`,
  `Papers.arxiv_2602_06046.thermoReliability_eq_expSaturation`,
  `Papers.arxiv_2602_06046.isDiminishingReturnsRegime_thermo`,
  `Papers.arxiv_2602_06046.infoDissipationBound`,
  `Papers.arxiv_2602_06046.thermoRateBound`,
  `Papers.arxiv_2602_06046.dissipatedWork`,
  `Papers.arxiv_2602_06046.maintenanceFractionOfWork`,
  `Papers.arxiv_2602_06046.biophysicalRateParam`,
  `Papers.arxiv_2602_06046.biophysicalExponent_eq`,
  `Papers.arxiv_2602_06046.biophysical_frontier_bounds`,
  `Papers.arxiv_2602_06046.dual_route_convergence`.
* `Papers.arxiv_2602_06046.arqReliability`,
  `Papers.arxiv_2602_06046.arqMaintenance`,
  `Papers.arxiv_2602_06046.normalizedReliabilityImprovement`,
  `Papers.arxiv_2602_06046.normalizedStiffness`,
  `Papers.arxiv_2602_06046.arq_normalizedReliability_eq_expSaturation`,
  `Papers.arxiv_2602_06046.arq_normalizedStiffness_gt_one`,
  `Papers.arxiv_2602_06046.falsifiability_convex_exponent_witness`.

## Source correspondence

In `main.tex` (`arXiv:2602.06046v2`):
* Section 3.1 (Eqs. 4–5):
  `gallagerErrorProb`, `gallagerReliability`, `gallagerReliability_eq_expSaturation`,
  `isDiminishingReturnsRegime_gallager`, `errorExponent_strictAntiOn_of_concave`,
  `gallager_optimum_strictMono_rate`.
* Section 3.2 (Eqs. 6–10):
  `landauerBitCost`, `crooksOddsRatio`, `thermoReliability`, `isDiminishingReturnsRegime_thermo`,
  `infoDissipationBound`, `thermoRateBound`.
* Section 3.3 (Eq. 11):
  `dual_route_convergence`.
* Section 6 (Eqs. 17–19, Section 6.2):
  `arqReliability`, `arqMaintenance`, `normalizedReliabilityImprovement`, `normalizedStiffness`,
  `arq_normalizedReliability_eq_expSaturation`, `arq_normalizedStiffness_gt_one`,
  `falsifiability_convex_exponent_witness`.
* Appendix B (Eqs. 29–30):
  `dissipatedWork`, `maintenanceFractionOfWork`, `biophysicalRateParam`,
  `biophysicalExponent_eq`, `biophysical_frontier_bounds`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_06046

open Filter Set InformationTheory

/-! ### Section 3.1: Information-Theoretic Route -/

/-- Gallager finite-blocklength error probability $\varepsilon(\kappa) = \exp(-\beta \kappa E(r))$
under redundancy scaling $n = \beta \kappa$ (Eqs. 4–5). -/
def gallagerErrorProb (β E κ : ℝ) : ℝ :=
  Real.exp (-β * κ * E)

/-- Definitional unfolding of `gallagerErrorProb`. -/
theorem gallagerErrorProb_def (β E κ : ℝ) :
    gallagerErrorProb β E κ = Real.exp (-β * κ * E) :=
  rfl

/-- Information-theoretic reliability $R(\kappa) = 1 - \exp(-\beta \kappa E(r))$. -/
def gallagerReliability (β E κ : ℝ) : ℝ :=
  1 - gallagerErrorProb β E κ

/-- Definitional unfolding of `gallagerReliability`. -/
theorem gallagerReliability_def (β E κ : ℝ) :
    gallagerReliability β E κ = 1 - gallagerErrorProb β E κ :=
  rfl

/-- The Gallager reliability function matches exponential-saturation reliability with linear
exponent $g(\kappa) = (\beta E) \kappa$. -/
theorem gallagerReliability_eq_expSaturation (β E : ℝ) :
    gallagerReliability β E = expSaturationReliability (fun κ ↦ β * E * κ) := by
  ext κ
  rw [gallagerReliability_def, gallagerErrorProb_def, expSaturationReliability_def]
  ring_nf

/-- For any discrete memoryless channel `W : DiscreteChannel X Y`, coding rate $r < C(W)$ with
positive error exponent $E(r) > 0$, and positive redundancy scale $\beta > 0$, the Gallager
reliability exponent $g(\kappa) = \beta E(r) \kappa$ lies in the diminishing-returns regime. -/
theorem isDiminishingReturnsRegime_gallager {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {r : ℝ} {E : ℝ → ℝ}
    (hEpos : ∀ {r' : ℝ}, r' < infoCapacity W → 0 < E r')
    (hr : r < infoCapacity W) {β : ℝ} (hβ : 0 < β) :
    IsDiminishingReturnsRegime (fun κ ↦ β * E r * κ) :=
  isDiminishingReturnsRegime_linear (mul_pos hβ (hEpos hr))

/-- Concavity of the reliability function $E(r)$ on $(-\infty, C]$ with $E(C) = 0$ and
$E(r_{\mathrm{crit}}) > E(r)$ for $r > r_{\mathrm{crit}}$ implies that $E(r)$ is strictly
antitone on $[r_{\mathrm{crit}}, C]$. -/
theorem errorExponent_strictAntiOn_of_concave {C r_crit : ℝ} (hrc : r_crit < C)
    {E : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Iic C) E)
    (hEC : E C = 0) (hEpos : ∀ {r : ℝ}, r < C → 0 < E r)
    (hEdrop : ∀ {r : ℝ}, r_crit < r → r ≤ C → E r < E r_crit) :
    StrictAntiOn E (Set.Icc r_crit C) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rcases eq_or_lt_of_le hr₂.2 with rfl | hr₂C
  · rw [hEC]
    exact hEpos (hr₁₂.trans_le hr₂.2)
  · rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_gt
    · exact hEdrop hr₁₂ hr₂.2
    · have hnum : 0 < r₁ - r_crit := sub_pos.mpr hr₁_gt
      have hden : 0 < r₂ - r_crit := sub_pos.mpr (hr₁_gt.trans hr₁₂)
      set t : ℝ := (r₁ - r_crit) / (r₂ - r_crit)
      have ht0 : 0 < t := div_pos hnum hden
      have ht1 : t < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hr₁₂ r_crit)
      have hcomb : (1 - t) * r_crit + t * r₂ = r₁ := by
        dsimp only [t]
        field_simp [hden.ne']
        ring
      have hconv := hconc.2 hrc.le hr₂.2
        (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, hcomb] at hconv
      have hdrop1 : E r₁ < E r_crit := hEdrop hr₁_gt hr₁.2
      nlinarith

/-- As coding rate $r$ increases toward channel capacity $C(W)$ on $[r_{\mathrm{crit}}, C(W))$,
the rate parameter $a(r) = \beta E(r)$ decreases strictly and the optimal maintenance fraction
$\kappa^*(\beta E(r))$ increases strictly. -/
theorem gallager_optimum_strictMono_rate {X Y : Type*} [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {r_crit r₁ r₂ : ℝ} (hrc : r_crit < infoCapacity W)
    {E : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Iic (infoCapacity W)) E)
    (hEC : E (infoCapacity W) = 0) (hEpos : ∀ {r : ℝ}, r < infoCapacity W → 0 < E r)
    (hEdrop : ∀ {r : ℝ}, r_crit < r → r ≤ infoCapacity W → E r < E r_crit)
    {β : ℝ} (hβ : 0 < β)
    (hr₁ : r₁ ∈ Set.Ico r_crit (infoCapacity W))
    (hr₂ : r₂ ∈ Set.Ico r_crit (infoCapacity W))
    (hr₁₂ : r₁ < r₂) :
    linearReferenceOptimum (β * E r₁) < linearReferenceOptimum (β * E r₂) := by
  have hanti := errorExponent_strictAntiOn_of_concave hrc hconc hEC hEpos hEdrop
  have hE_lt : E r₂ < E r₁ :=
    hanti ⟨hr₁.1, hr₁.2.le⟩ ⟨hr₂.1, hr₂.2.le⟩ hr₁₂
  have ha₁ : 0 < β * E r₁ := mul_pos hβ (hEpos hr₁.2)
  have ha₂ : 0 < β * E r₂ := mul_pos hβ (hEpos hr₂.2)
  exact linearReferenceOptimum_strictAntiOn ha₂ ha₁ (mul_lt_mul_of_pos_left hE_lt hβ)

/-! ### Section 3.2 & Appendix B: Thermodynamic Route and Normalization -/

/-- Landauer's bit-erasure dissipation bound $k_B T \ln 2$. -/
def landauerBitCost (kB T : ℝ) : ℝ :=
  kB * T * Real.log 2

/-- Definitional unfolding of `landauerBitCost`. -/
theorem landauerBitCost_def (kB T : ℝ) :
    landauerBitCost kB T = kB * T * Real.log 2 :=
  rfl

/-- At positive temperature $T > 0$ with $k_B > 0$, Landauer's erasure cost is strictly positive. -/
theorem landauerBitCost_pos {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    0 < landauerBitCost kB T := by
  rw [landauerBitCost_def]
  exact mul_pos (mul_pos hkB hT) (Real.log_pos one_lt_two)

/-- Crooks fluctuation odds ratio $P_F / P_R = \exp((W - \Delta F) / (k_B T))$
(Section 3.2). -/
def crooksOddsRatio (W ΔF kB T : ℝ) : ℝ :=
  Real.exp ((W - ΔF) / (kB * T))

/-- Definitional unfolding of `crooksOddsRatio`. -/
theorem crooksOddsRatio_def (W ΔF kB T : ℝ) :
    crooksOddsRatio W ΔF kB T = Real.exp ((W - ΔF) / (kB * T)) :=
  rfl

/-- For symmetric target macrostates ($\Delta F = 0$) and inverse thermal energy
$\beta = (k_B T)^{-1}$, Crooks's odds ratio reduces to $\exp(\beta W)$. -/
theorem crooksOddsRatio_zero_deltaF (W kB T : ℝ) :
    crooksOddsRatio W 0 kB T = Real.exp ((kB * T)⁻¹ * W) := by
  rw [crooksOddsRatio_def, sub_zero, div_eq_inv_mul]

/-- Thermodynamic reliability function $R(\kappa) = 1 - \exp(-\beta \gamma \kappa)$
under dissipation scaling $W = \gamma \kappa$ (Eqs. 8–9). -/
def thermoReliability (β γ κ : ℝ) : ℝ :=
  1 - Real.exp (-β * γ * κ)

/-- Definitional unfolding of `thermoReliability`. -/
theorem thermoReliability_def (β γ κ : ℝ) :
    thermoReliability β γ κ = 1 - Real.exp (-β * γ * κ) :=
  rfl

/-- The thermodynamic reliability function matches exponential-saturation reliability with
linear exponent $g(\kappa) = (\beta \gamma) \kappa$. -/
theorem thermoReliability_eq_expSaturation (β γ : ℝ) :
    thermoReliability β γ = expSaturationReliability (fun κ ↦ β * γ * κ) := by
  ext κ
  rw [thermoReliability_def, expSaturationReliability_def]
  ring_nf

/-- For positive inverse temperature $\beta = (k_B T)^{-1} > 0$ and free-energy coupling
$\gamma > 0$, the thermodynamic reliability exponent $g(\kappa) = \beta \gamma \kappa$ lies in
the diminishing-returns regime. -/
theorem isDiminishingReturnsRegime_thermo {kB T γ : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hγ : 0 < γ) :
    IsDiminishingReturnsRegime (fun κ ↦ (kB * T)⁻¹ * γ * κ) :=
  isDiminishingReturnsRegime_linear (mul_pos (inv_pos.mpr (mul_pos hkB hT)) hγ)

/-- Stochastic-thermodynamic information-dissipation bound
$I_{\mathrm{gained}} \le W_{\mathrm{diss}} / (k_B T \ln 2)$ (Eq. 6). -/
def infoDissipationBound (I_gained W_diss kB T : ℝ) : Prop :=
  I_gained ≤ W_diss / landauerBitCost kB T

/-- Thermodynamic upper bound on the rate parameter
$a \le \Delta G_{\mathrm{available}} / (k_B T \cdot \text{unit})$
(Eq. 10). -/
def thermoRateBound (a ΔG_avail kB T unit : ℝ) : Prop :=
  a ≤ ΔG_avail / (kB * T * unit)

/-- Extensive dissipated work per discrimination event
$W_{\mathrm{diss}} = n_{\mathrm{ATP}} \Delta\mu$ (Appendix B). -/
def dissipatedWork (n_ATP Δμ : ℝ) : ℝ :=
  n_ATP * Δμ

/-- Dimensionless maintenance fraction $\kappa = W_{\mathrm{diss}} / W_{\mathrm{budget}}$
(Appendix B). -/
def maintenanceFractionOfWork (W_diss W_budget : ℝ) : ℝ :=
  W_diss / W_budget

/-- Intensive biophysical coupling rate parameter
$a = \eta_{\mathrm{cpl}} W_{\mathrm{budget}} / (k_B T)$ (Eq. 30). -/
def biophysicalRateParam (η_cpl W_budget kBT : ℝ) : ℝ :=
  η_cpl * (W_budget / kBT)

/-- Extensive-intensive normalization identity (Appendix B):
$\eta_{\mathrm{cpl}} (W_{\mathrm{diss}} / (k_B T)) = a \cdot \kappa$ whenever
$W_{\mathrm{budget}} \neq 0$, separating intensive coupling $a$ from extensive maintenance
share $\kappa$. -/
theorem biophysicalExponent_eq {η_cpl W_diss W_budget kBT : ℝ} (hW : W_budget ≠ 0) :
    η_cpl * (W_diss / kBT) =
      biophysicalRateParam η_cpl W_budget kBT * maintenanceFractionOfWork W_diss W_budget := by
  rw [biophysicalRateParam, maintenanceFractionOfWork]
  field_simp [hW]

/-- Empirical characterization of the biophysical efficiency frontier (Appendix B): for
$W_{\mathrm{budget}} \in [40, 60]\, k_B T$ and $\eta_{\mathrm{cpl}} \in [0.04, 0.08]$,
$a \in [1.6, 4.8]$. -/
theorem biophysical_frontier_bounds {η_cpl W_budget kBT : ℝ} (hkBT : 0 < kBT)
    (hW_lo : 40 * kBT ≤ W_budget) (hW_hi : W_budget ≤ 60 * kBT)
    (hη_lo : 4 / 100 ≤ η_cpl) (hη_hi : η_cpl ≤ 8 / 100) :
    biophysicalRateParam η_cpl W_budget kBT ∈ Set.Icc (16 / 10) (48 / 10) := by
  rw [biophysicalRateParam]
  have hratio_lo : (40 : ℝ) ≤ W_budget / kBT := (le_div_iff₀ hkBT).mpr hW_lo
  have hratio_hi : W_budget / kBT ≤ 60 := (div_le_iff₀ hkBT).mpr hW_hi
  refine ⟨?_, ?_⟩ <;> nlinarith

/-! ### Section 3.3: Convergence of Information-Theoretic and Thermodynamic Routes -/

/-- **Dual-Route Convergence (Section 3.3, Eq. 11)**: when the
information-theoretic coupling $\beta_{\mathrm{info}} E(r)$ matches the thermodynamic coupling
$\beta_{\mathrm{th}} \gamma = a$, both routes yield the identical exponential-saturation
reliability function $R(\kappa) = 1 - e^{-a\kappa}$. -/
theorem dual_route_convergence {β_info E β_th γ a : ℝ}
    (hinfo : β_info * E = a) (hthermo : β_th * γ = a) :
    gallagerReliability β_info E = thermoReliability β_th γ ∧
      thermoReliability β_th γ = expSaturationReliability (fun κ ↦ a * κ) := by
  rw [gallagerReliability_eq_expSaturation, thermoReliability_eq_expSaturation, hinfo, hthermo]
  exact ⟨rfl, rfl⟩

/-! ### Section 6: ARQ Normalization and Falsifiability -/

/-- Stylized ARQ link reliability $R(n) = 1 - p^n$ after up to $n$ transmission attempts
with independent packet loss probability $p$ (Eq. 17). -/
def arqReliability (p n : ℝ) : ℝ :=
  1 - p ^ n

/-- Normalized ARQ maintenance fraction $\kappa(n) = (n - 1) / n_{\max}$. -/
def arqMaintenance (n n_max : ℝ) : ℝ :=
  (n - 1) / n_max

/-- Baseline-normalized reliability improvement
$\tilde{R}(\kappa) = (R(\kappa) - R(0)) / (1 - R(0))$ (Section 6, Eq. 19). -/
def normalizedReliabilityImprovement (R : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (R κ - R 0) / (1 - R 0)

/-- Normalized preservation stiffness $\tilde{\mathcal{S}}_\kappa$ of the incremental
reliability improvement $\tilde{R}$ (Section 6). -/
def normalizedStiffness (R : ℝ → ℝ) (κ : ℝ) : ℝ :=
  preservationStiffness (normalizedReliabilityImprovement R) κ

/-- Isomorphism of the ARQ reliability model with the linear diminishing-returns ansatz:
for $p > 0$ and $n_{\max} > 0$, the baseline-normalized ARQ reliability improvement satisfies
$\tilde{R}_{\mathrm{ARQ}}(\kappa) = 1 - \exp(-a\kappa)$ with $a = n_{\max} \ln(1 / p)$. -/
theorem arq_normalizedReliability_eq_expSaturation {p n_max : ℝ} (hp0 : 0 < p) :
    normalizedReliabilityImprovement (fun κ ↦ arqReliability p (1 + κ * n_max)) =
      expSaturationReliability (fun κ ↦ (n_max * Real.log (1 / p)) * κ) := by
  ext κ
  rw [normalizedReliabilityImprovement, arqReliability, arqReliability,
    expSaturationReliability_def]
  simp only [zero_mul, add_zero, Real.rpow_one]
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1mp : 1 - (1 - p) = p := by ring
  rw [h1mp]
  have hsub : 1 - p ^ (1 + κ * n_max) - (1 - p) = p * (1 - p ^ (κ * n_max)) := by
    rw [Real.rpow_add hp0, Real.rpow_one]
    ring
  rw [hsub, mul_div_cancel_left₀ _ hp_ne]
  have hpow_eq : p ^ (κ * n_max) = Real.exp (-(n_max * Real.log (1 / p) * κ)) := by
    rw [Real.rpow_def_of_pos hp0, one_div, Real.log_inv]
    ring_nf
  rw [hpow_eq]

/-- Normalized ARQ stiffness exceeds $1$ for all $\kappa > 0$ when $0 < p < 1$ and
$n_{\max} > 0$. -/
theorem arq_normalizedStiffness_gt_one {p n_max κ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hn : 0 < n_max) (hκ : 0 < κ) :
    1 < normalizedStiffness (fun x ↦ arqReliability p (1 + x * n_max)) κ := by
  rw [normalizedStiffness, arq_normalizedReliability_eq_expSaturation hp0]
  have ha : 0 < n_max * Real.log (1 / p) :=
    mul_pos hn (Real.log_pos ((one_lt_div hp0).mpr hp1))
  exact theorem_one_stiffness_gt_one (isDiminishingReturnsRegime_linear ha) hκ

/-- **Falsifiability / Regime-Boundary Witness (Section 6.2)**: for the strictly
convex threshold exponent $g(\kappa) = \kappa^2$ (excluded from Definition 1 because
$g''(\kappa) = 2 > 0$), at $\kappa = 1/2$ the stiffness satisfies $\mathcal{S}_{1/2} < 1$ and the
effective throughput at $\kappa = 3/5$ strictly exceeds that at $\kappa = 1/2$, confirming that
$\mathcal{S}_\kappa \le 1$ diagnoses departure from the diminishing-returns regime. -/
theorem falsifiability_convex_exponent_witness :
    preservationStiffness (expSaturationReliability (fun κ ↦ κ ^ 2)) (1 / 2) < 1 ∧
      effectiveThroughput (expSaturationReliability (fun κ ↦ κ ^ 2)) (1 / 2) <
        effectiveThroughput (expSaturationReliability (fun κ ↦ κ ^ 2)) (3 / 5) := by
  have hg : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (1 / 2 : ℝ)) (1 / 2) := by
    simpa using (hasDerivAt_pow 2 (1 / 2 : ℝ))
  have hstiff_eq :
      preservationStiffness (expSaturationReliability (fun κ ↦ κ ^ 2)) (1 / 2) =
        2 * (Real.exp (1 / 4) - 1) := by
    rw [preservationStiffness_expSaturation_eq (by norm_num) hg (by norm_num)]
    norm_num
    ring
  have hexp_quarter_lt : Real.exp (1 / 4) < 129 / 100 := by
    have hhi := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (by norm_num : 0 < 4)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hhi
    norm_num at hhi
    linarith
  have hexp_9_25_gt : (143 / 100 : ℝ) < Real.exp (9 / 25) := by
    have hpos := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 25) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hpos
    norm_num at hpos
    linarith
  have hexp_9_25_lt : Real.exp (-(9 / 25 : ℝ)) < 70 / 100 := by
    have hinv : Real.exp (9 / 25) * Real.exp (-(9 / 25 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (9 / 25), Real.exp_pos (-(9 / 25 : ℝ))]
  have hexp_neg_quarter_gt : (77 / 100 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
    have hinv : Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 4), Real.exp_pos (-(1 / 4 : ℝ))]
  refine ⟨?_, ?_⟩
  · rw [hstiff_eq]
    linarith
  · rw [effectiveThroughput_def, effectiveThroughput_def,
      expSaturationReliability_def, expSaturationReliability_def]
    norm_num
    linarith

end Papers.arxiv_2602_06046
