module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Jha, Ali Jaffri, Frank Fabozzi,
   "Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian
   Financial Intermediaries", arXiv:2606.11566 (v1), https://arxiv.org/abs/2606.11566v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11566.StaticEquilibrium
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dynamic Average Treatment Effects, Decomposition, and Counterfactuals

Formalization of Section 3.7 and Appendix A.8–A.11 of Jha, Jaffri, and Fabozzi
(`arXiv:2606.11566v1`): Definition 1 (`DIATE`), Proposition 3 (`prop:decomp`), policy backstop
multiplier (`eq:mult`), Brazil-to-U.S. counterfactual (`eq:cf_br_us`), Proposition 4 (`prop:rho`),
and Proposition 5 (`prop:psi`).

## Source correspondence

- `eq:crisis_path`, `eq:irf` (Section 3.6); `eq:diate` (Section 3.7)
- Definition 1 (`DIATE`), Proposition 3 (`prop:decomp`), `eq:mult`, `eq:cf_br_us`,
  Proposition 4 (`prop:rho`), Proposition 5 (`prop:psi`) (Appendix A.8–A.11)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11566

open MeasureTheory ProbabilityTheory

/-! ### 1. Definition 1: Dynamic Average Treatment Effect (`DIATE`) -/

/-- Pointwise log-lending treatment response `log L*(1) - log L*(0)` (`eq:diate`). -/
noncomputable def logLendingDiff (Lstar1 Lstar0 : ℝ) : ℝ := Real.log Lstar1 - Real.log Lstar0

theorem logLendingDiff_def (Lstar1 Lstar0 : ℝ) :
    logLendingDiff Lstar1 Lstar0 = Real.log Lstar1 - Real.log Lstar0 := rfl

@[simp]
theorem logLendingDiff_self (Lstar : ℝ) : logLendingDiff Lstar Lstar = 0 := sub_self _

theorem logLendingDiff_eq_log_div {Lstar1 Lstar0 : ℝ} (h1 : Lstar1 ≠ 0) (h0 : Lstar0 ≠ 0) :
    logLendingDiff Lstar1 Lstar0 = Real.log (Lstar1 / Lstar0) := (Real.log_div h1 h0).symm

theorem logLendingDiff_nonpos_of_le {Lstar1 Lstar0 : ℝ} (h1 : 0 < Lstar1) (hle : Lstar1 ≤ Lstar0) :
    logLendingDiff Lstar1 Lstar0 ≤ 0 := sub_nonpos.mpr (Real.log_le_log h1 hle)

theorem logLendingDiff_neg_of_lt {Lstar1 Lstar0 : ℝ} (h1 : 0 < Lstar1) (hlt : Lstar1 < Lstar0) :
    logLendingDiff Lstar1 Lstar0 < 0 := sub_neg.mpr (Real.log_lt_log h1 hlt)

theorem logLendingDiff_mono_left {L1 L1' L0 : ℝ} (h1 : 0 < L1) (hle : L1 ≤ L1') :
    logLendingDiff L1 L0 ≤ logLendingDiff L1' L0 := sub_le_sub_right (Real.log_le_log h1 hle) _

theorem logLendingDiff_strictMono_left {L1 L1' L0 : ℝ} (h1 : 0 < L1) (hlt : L1 < L1') :
    logLendingDiff L1 L0 < logLendingDiff L1' L0 := sub_lt_sub_right (Real.log_lt_log h1 hlt) _

/-- Conditioning event `{ω | C_t ω = 1 ∧ 0 < muHat ω}` (Definition 1, Appendix A.8). -/
def diateConditioningEvent {Ω : Type*} (C_t muHat : Ω → ℝ) : Set Ω :=
  {ω | C_t ω = 1 ∧ 0 < muHat ω}

theorem diateConditioningEvent_def {Ω : Type*} (C_t muHat : Ω → ℝ) :
    diateConditioningEvent C_t muHat = {ω | C_t ω = 1 ∧ 0 < muHat ω} := rfl

@[simp]
theorem mem_diateConditioningEvent {Ω : Type*} {C_t muHat : Ω → ℝ} {ω : Ω} :
    ω ∈ diateConditioningEvent C_t muHat ↔ C_t ω = 1 ∧ 0 < muHat ω := Iff.rfl

/-- Event-conditioned Dynamic Average Treatment Effect (`DIATE`, Definition 1, Appendix A.8):
`(P.real E)⁻¹ * ∫ ω in E, (log L*(1)(ω) - log L*(0)(ω)) ∂P`. -/
noncomputable def diateEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (Lstar1 Lstar0 : Ω → ℝ) : ℝ :=
  (P.real E)⁻¹ * ∫ ω in E, logLendingDiff (Lstar1 ω) (Lstar0 ω) ∂P

theorem diateEvent_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (Lstar1 Lstar0 : Ω → ℝ) :
    diateEvent P E Lstar1 Lstar0 =
      (P.real E)⁻¹ * ∫ ω in E, logLendingDiff (Lstar1 ω) (Lstar0 ω) ∂P := rfl

@[simp]
theorem diateEvent_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (Lstar : Ω → ℝ) : diateEvent P E Lstar Lstar = 0 := by simp [diateEvent_def]

/-- Conditional-expectation formulation `P[log L*(1) - log L*(0) | m]` of `DIATE` (Def. 1). -/
noncomputable def diateCondExp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) (m : MeasurableSpace Ω) (Lstar1 Lstar0 : Ω → ℝ) : Ω → ℝ :=
  P[fun ω ↦ logLendingDiff (Lstar1 ω) (Lstar0 ω) | m]

theorem diateCondExp_def {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure Ω) (m : MeasurableSpace Ω) (Lstar1 Lstar0 : Ω → ℝ) :
    diateCondExp P m Lstar1 Lstar0 = P[fun ω ↦ logLendingDiff (Lstar1 ω) (Lstar0 ω) | m] := rfl

/-- Linearity of `diateCondExp`: `P[log L*(1) - log L*(0) | m] =ᵐ[P] P[log L*(1) | m] -
P[log L*(0) | m]`. -/
theorem diateCondExp_eq_sub {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {m : MeasurableSpace Ω} {Lstar1 Lstar0 : Ω → ℝ}
    (h1 : Integrable (fun ω ↦ Real.log (Lstar1 ω)) P)
    (h0 : Integrable (fun ω ↦ Real.log (Lstar0 ω)) P) :
    diateCondExp P m Lstar1 Lstar0 =ᵐ[P]
      P[fun ω ↦ Real.log (Lstar1 ω) | m] - P[fun ω ↦ Real.log (Lstar0 ω) | m] :=
  condExp_sub h1 h0 m

/-- `DIATE` is nonpositive whenever `0 < L*(1) ≤ L*(0)` across `E`. -/
theorem diateEvent_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {Lstar1 Lstar0 : Ω → ℝ} (hE : MeasurableSet E)
    (hpos : ∀ ω ∈ E, 0 < Lstar1 ω) (hle : ∀ ω ∈ E, Lstar1 ω ≤ Lstar0 ω) :
    diateEvent P E Lstar1 Lstar0 ≤ 0 := by
  rw [diateEvent_def]
  have hint : ∫ ω in E, logLendingDiff (Lstar1 ω) (Lstar0 ω) ∂P ≤ 0 := by
    by_cases hfi : IntegrableOn (fun ω ↦ logLendingDiff (Lstar1 ω) (Lstar0 ω)) E P
    · have h0 : (∫ _ in E, (0 : ℝ) ∂P) = 0 := by simp
      rw [← h0]
      exact setIntegral_mono_on hfi integrableOn_zero hE
        (fun ω hω ↦ logLendingDiff_nonpos_of_le (hpos ω hω) (hle ω hω))
    · simp [integral_undef hfi]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ENNReal.toReal_nonneg) hint

/-- `diateEvent` is monotone nondecreasing in `L*(1)`. -/
theorem diateEvent_mono_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {Lstar1 Lstar1' Lstar0 : Ω → ℝ} (hE : MeasurableSet E)
    (h1 : IntegrableOn (fun ω ↦ logLendingDiff (Lstar1 ω) (Lstar0 ω)) E P)
    (h1' : IntegrableOn (fun ω ↦ logLendingDiff (Lstar1' ω) (Lstar0 ω)) E P)
    (hpos : ∀ ω ∈ E, 0 < Lstar1 ω) (hle : ∀ ω ∈ E, Lstar1 ω ≤ Lstar1' ω) :
    diateEvent P E Lstar1 Lstar0 ≤ diateEvent P E Lstar1' Lstar0 := by
  rw [diateEvent_def, diateEvent_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  exact setIntegral_mono_on h1 h1' hE (fun ω hω ↦ logLendingDiff_mono_left (hpos ω hω) (hle ω hω))

/-- `diateEvent` is strictly increasing in `L*(1)` when `L*(1) < L*(1')` on a positive-measure
subset of `E`. -/
theorem diateEvent_strictMono_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {Lstar1 Lstar1' Lstar0 : Ω → ℝ}
    (hPE : 0 < P.real E) (hE : MeasurableSet E)
    (h1 : IntegrableOn (fun ω ↦ logLendingDiff (Lstar1 ω) (Lstar0 ω)) E P)
    (h1' : IntegrableOn (fun ω ↦ logLendingDiff (Lstar1' ω) (Lstar0 ω)) E P)
    (hpos : ∀ ω ∈ E, 0 < Lstar1 ω) (hle : ∀ ω ∈ E, Lstar1 ω ≤ Lstar1' ω)
    (hstrict : 0 < P ({ω | Lstar1 ω < Lstar1' ω} ∩ E)) :
    diateEvent P E Lstar1 Lstar0 < diateEvent P E Lstar1' Lstar0 := by
  rw [diateEvent_def, diateEvent_def]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hPE)
  rw [← sub_pos, ← integral_sub h1' h1]
  have hnonneg : ∀ᵐ ω ∂P.restrict E,
      (0 : ℝ) ≤ logLendingDiff (Lstar1' ω) (Lstar0 ω) - logLendingDiff (Lstar1 ω) (Lstar0 ω) := by
    rw [ae_restrict_iff' hE]
    exact Filter.Eventually.of_forall fun ω hω ↦
      sub_nonneg.mpr (logLendingDiff_mono_left (hpos ω hω) (hle ω hω))
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg (h1'.sub h1)]
  refine lt_of_lt_of_le hstrict (measure_mono fun ω ⟨hlt, hω⟩ ↦ ⟨?_, hω⟩)
  change logLendingDiff (Lstar1' ω) (Lstar0 ω) - logLendingDiff (Lstar1 ω) (Lstar0 ω) ≠ 0
  exact (sub_pos.mpr (logLendingDiff_strictMono_left (hpos ω hω) hlt)).ne'

/-! ### 2. Proposition 3: Dynamic Decomposition (`prop:decomp`) -/

/-- Funding-cost channel `DIATE^{cost}(h)` holding capacity at baseline while shifting `ω₀ ↦ ω₁`. -/
noncomputable def diateCostChannel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (Lstar_10 Lstar_00 : Ω → ℝ) : ℝ := diateEvent P E Lstar_10 Lstar_00

/-- Capacity-constraint channel `DIATE^{constr}(h)` holding `ω₁` fixed while shifting `λ₀ ↦ λ₁`. -/
noncomputable def diateConstrChannel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (Lstar_11 Lstar_10 : Ω → ℝ) : ℝ := diateEvent P E Lstar_11 Lstar_10

/-- Proposition 3 (`prop:decomp`, exact decomposition):
`DIATE(h) = DIATE^{cost}(h) + DIATE^{constr}(h)`. -/
theorem diateEvent_eq_cost_add_constr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {Lstar_11 Lstar_10 Lstar_00 : Ω → ℝ}
    (hcost : IntegrableOn (fun ω ↦ logLendingDiff (Lstar_10 ω) (Lstar_00 ω)) E P)
    (hconstr : IntegrableOn (fun ω ↦ logLendingDiff (Lstar_11 ω) (Lstar_10 ω)) E P) :
    diateEvent P E Lstar_11 Lstar_00 =
      diateCostChannel P E Lstar_10 Lstar_00 + diateConstrChannel P E Lstar_11 Lstar_10 := by
  have hsplit : ∀ ω, logLendingDiff (Lstar_11 ω) (Lstar_00 ω) =
      logLendingDiff (Lstar_10 ω) (Lstar_00 ω) + logLendingDiff (Lstar_11 ω) (Lstar_10 ω) := by
    intro ω; simp only [logLendingDiff_def]; ring
  rw [diateEvent_def, diateCostChannel, diateConstrChannel, diateEvent_def, diateEvent_def]
  simp_rw [hsplit]; rw [integral_add hcost hconstr, mul_add]

/-- Conditional expectation version of Proposition 3 (`prop:decomp`). -/
theorem diateCondExp_eq_cost_add_constr {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {m : MeasurableSpace Ω} {Lstar_11 Lstar_10 Lstar_00 : Ω → ℝ}
    (hcost : Integrable (fun ω ↦ logLendingDiff (Lstar_10 ω) (Lstar_00 ω)) P)
    (hconstr : Integrable (fun ω ↦ logLendingDiff (Lstar_11 ω) (Lstar_10 ω)) P) :
    diateCondExp P m Lstar_11 Lstar_00 =ᵐ[P]
      diateCondExp P m Lstar_10 Lstar_00 + diateCondExp P m Lstar_11 Lstar_10 := by
  have hsplit : (fun ω ↦ logLendingDiff (Lstar_11 ω) (Lstar_00 ω)) =
      (fun ω ↦ logLendingDiff (Lstar_10 ω) (Lstar_00 ω)) +
        (fun ω ↦ logLendingDiff (Lstar_11 ω) (Lstar_10 ω)) := by
    ext ω; simp only [Pi.add_apply, logLendingDiff_def]; ring
  rw [diateCondExp_def, diateCondExp_def, diateCondExp_def, hsplit]
  exact condExp_add hcost hconstr m

/-- First-order constraint-channel approximation
`IRF_λ(h) · E[BL_{t+h}] / E[D_{t+h} + λ^{(1)}_{t+h} BL_{t+h}]` (Proposition 3, Appendix A.9). -/
noncomputable def diateConstrApprox (irfLam meanBL meanCap : ℝ) : ℝ := irfLam * meanBL / meanCap

theorem diateConstrApprox_def (irfLam meanBL meanCap : ℝ) :
    diateConstrApprox irfLam meanBL meanCap = irfLam * meanBL / meanCap := rfl

/-- First-order cost-channel approximation
`-(θ₂ · IRF_{r^{BL}}(h) / φ) · E[∂ log L^U / ∂ ω]` (Proposition 3, Appendix A.8). -/
noncomputable def diateCostApprox (θ₂ φ irfRBL meanDLogLU : ℝ) : ℝ :=
  -(θ₂ * irfRBL / φ) * meanDLogLU

theorem diateCostApprox_def (θ₂ φ irfRBL meanDLogLU : ℝ) :
    diateCostApprox θ₂ φ irfRBL meanDLogLU = -(θ₂ * irfRBL / φ) * meanDLogLU := rfl

/-- Log-lending sensitivity to `λ` in the interior binding regime `D + λ BL < L^U` (App. A.9). -/
theorem hasDerivAt_log_equilibriumLending_lam_binding {A χ φ ζ Z ω D lam BL : ℝ}
    (hpos : 0 < capacityBound D lam BL)
    (hbd : capacityBound D lam BL < unconstrainedLending A χ φ ζ Z ω) :
    HasDerivAt (fun x ↦ Real.log (equilibriumLending A χ φ ζ Z ω D x BL))
      (BL / capacityBound D lam BL) lam := by
  refine (hasDerivAt_log_capacityBound_lam hpos).congr_of_eventuallyEq ?_
  have hcont : Continuous fun x ↦ capacityBound D x BL := by simp only [capacityBound_def]; fun_prop
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hbd)] with x hx
  rw [equilibriumLending_def, min_eq_right hx.le]

/-- Log-lending sensitivity to `ω` in the interior slack regime `L^U < D + λ BL` (App. A.8). -/
theorem hasDerivAt_log_equilibriumLending_ω_slack {A χ φ ζ Z ω D lam BL : ℝ}
    (h1χφ : 1 + χ * φ ≠ 0) (hpos : 0 < unconstrainedLending A χ φ ζ Z ω)
    (hsl : unconstrainedLending A χ φ ζ Z ω < capacityBound D lam BL) :
    HasDerivAt (fun w ↦ Real.log (equilibriumLending A χ φ ζ Z w D lam BL))
      (-χ / (A - χ * ω + ζ * Z)) ω := by
  refine (hasDerivAt_log_unconstrainedLending_ω h1χφ hpos).congr_of_eventuallyEq ?_
  have hcont : Continuous fun w ↦ unconstrainedLending A χ φ ζ Z w := by
    simp only [unconstrainedLending_def]; fun_prop
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hsl)] with w hw
  rw [equilibriumLending_def, min_eq_left hw.le]

/-! ### 3. Policy Backstop Multiplier (`eq:mult`) -/

/-- Cumulative persistence-weighted backstop sum `∑_{j=0}^{min(h, T)} ρ^{h-j}` (`eq:mult`). -/
def backstopDiscountSum (ρ : ℝ) (h T : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min h T + 1), ρ ^ (h - j)

theorem backstopDiscountSum_def (ρ : ℝ) (h T : ℕ) :
    backstopDiscountSum ρ h T = ∑ j ∈ Finset.range (min h T + 1), ρ ^ (h - j) := rfl

/-- Capacity path under policy backstop `Ξ* > Ξ₀` active for `T` periods (`eq:mult`, App. A.10). -/
def backstopCapacityPath (lam1 γ_Ξ Ξ_star Ξ_0 ρ : ℝ) (h T : ℕ) : ℝ :=
  lam1 + γ_Ξ * (Ξ_star - Ξ_0) * backstopDiscountSum ρ h T

theorem backstopCapacityPath_def (lam1 γ_Ξ Ξ_star Ξ_0 ρ : ℝ) (h T : ℕ) :
    backstopCapacityPath lam1 γ_Ξ Ξ_star Ξ_0 ρ h T =
      lam1 + γ_Ξ * (Ξ_star - Ξ_0) * backstopDiscountSum ρ h T := rfl

/-- Law-of-motion-scaled policy backstop capacity path (`eq:lom` iteration with `1 - ρ`). -/
def backstopCapacityPathScaled (lam1 γ_Ξ Ξ_star Ξ_0 ρ : ℝ) (h T : ℕ) : ℝ :=
  lam1 + (1 - ρ) * γ_Ξ * (Ξ_star - Ξ_0) * backstopDiscountSum ρ h T

theorem backstopCapacityPathScaled_def (lam1 γ_Ξ Ξ_star Ξ_0 ρ : ℝ) (h T : ℕ) :
    backstopCapacityPathScaled lam1 γ_Ξ Ξ_star Ξ_0 ρ h T =
      lam1 + (1 - ρ) * γ_Ξ * (Ξ_star - Ξ_0) * backstopDiscountSum ρ h T := rfl

/-- Implied policy backstop multiplier `M^Ξ(h) = γ_Ξ · sensitivity · ∑_{j=0}^{min(h,T)} ρ^{h-j}`
(`eq:mult`, Appendix A.10). -/
def policyBackstopMultiplier (γ_Ξ ρ sensitivity : ℝ) (h T : ℕ) : ℝ :=
  γ_Ξ * sensitivity * backstopDiscountSum ρ h T

theorem policyBackstopMultiplier_def (γ_Ξ ρ sensitivity : ℝ) (h T : ℕ) :
    policyBackstopMultiplier γ_Ξ ρ sensitivity h T =
      γ_Ξ * sensitivity * backstopDiscountSum ρ h T := rfl

theorem backstopDiscountSum_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (h T : ℕ) :
    0 ≤ backstopDiscountSum ρ h T := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ _

theorem backstopDiscountSum_pos {ρ : ℝ} (hρ : 0 < ρ) (h T : ℕ) :
    0 < backstopDiscountSum ρ h T :=
  Finset.sum_pos (fun _ _ ↦ pow_pos hρ _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

/-- During the active backstop window `h ≤ T`, `backstopDiscountSum ρ h T = ∑_{k=0}^h ρ^k`. -/
theorem backstopDiscountSum_eq_geomSum_of_le (ρ : ℝ) {h T : ℕ} (hhT : h ≤ T) :
    backstopDiscountSum ρ h T = ∑ k ∈ Finset.range (h + 1), ρ ^ k := by
  rw [backstopDiscountSum_def, Nat.min_eq_left hhT]
  refine Finset.sum_bij (fun j _ ↦ h - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le h j))
  · intro j₁ hj₁ j₂ hj₂ _
    have h₁ : j₁ ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
    have h₂ : j₂ ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
    omega
  · intro k hk
    have hk' : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨h - k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le h k)), by omega⟩

theorem backstopDiscountSum_mono_rho {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (h T : ℕ) :
    backstopDiscountSum ρ₁ h T ≤ backstopDiscountSum ρ₂ h T :=
  Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hρ₁ hρ _

theorem backstopDiscountSum_mono_T {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ℕ) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    backstopDiscountSum ρ h T₁ ≤ backstopDiscountSum ρ h T₂ := by
  rw [backstopDiscountSum_def, backstopDiscountSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (min_le_min_left h hT) 1))
    (fun _ _ _ ↦ pow_nonneg hρ _)

theorem backstopDiscountSum_mono_h_of_le_T {ρ : ℝ} (hρ : 0 ≤ ρ) {h₁ h₂ T : ℕ}
    (hh : h₁ ≤ h₂) (hhT : h₂ ≤ T) :
    backstopDiscountSum ρ h₁ T ≤ backstopDiscountSum ρ h₂ T := by
  rw [backstopDiscountSum_eq_geomSum_of_le ρ (hh.trans hhT),
    backstopDiscountSum_eq_geomSum_of_le ρ hhT]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hh 1)) (fun _ _ _ ↦ pow_nonneg hρ _)

theorem policyBackstopMultiplier_mono_γ {γ₁ γ₂ ρ sensitivity : ℝ}
    (hγ : γ₁ ≤ γ₂) (hρ : 0 ≤ ρ) (hs : 0 ≤ sensitivity) (h T : ℕ) :
    policyBackstopMultiplier γ₁ ρ sensitivity h T ≤
      policyBackstopMultiplier γ₂ ρ sensitivity h T :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ hs) (backstopDiscountSum_nonneg hρ h T)

theorem policyBackstopMultiplier_mono_ρ {γ_Ξ ρ₁ ρ₂ sensitivity : ℝ}
    (hγ : 0 ≤ γ_Ξ) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hs : 0 ≤ sensitivity) (h T : ℕ) :
    policyBackstopMultiplier γ_Ξ ρ₁ sensitivity h T ≤
      policyBackstopMultiplier γ_Ξ ρ₂ sensitivity h T :=
  mul_le_mul_of_nonneg_left (backstopDiscountSum_mono_rho hρ₁ hρ h T) (mul_nonneg hγ hs)

theorem policyBackstopMultiplier_mono_sensitivity {γ_Ξ ρ s₁ s₂ : ℝ}
    (hγ : 0 ≤ γ_Ξ) (hρ : 0 ≤ ρ) (hs : s₁ ≤ s₂) (h T : ℕ) :
    policyBackstopMultiplier γ_Ξ ρ s₁ h T ≤ policyBackstopMultiplier γ_Ξ ρ s₂ h T :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hγ) (backstopDiscountSum_nonneg hρ h T)

theorem policyBackstopMultiplier_mono_bindingShare {γ_Ξ ρ share₁ share₂ sensBind : ℝ}
    (hγ : 0 ≤ γ_Ξ) (hρ : 0 ≤ ρ) (hshare : share₁ ≤ share₂) (hs : 0 ≤ sensBind) (h T : ℕ) :
    policyBackstopMultiplier γ_Ξ ρ (share₁ * sensBind) h T ≤
      policyBackstopMultiplier γ_Ξ ρ (share₂ * sensBind) h T :=
  policyBackstopMultiplier_mono_sensitivity hγ hρ (mul_le_mul_of_nonneg_right hshare hs) h T

theorem policyBackstopMultiplier_mono_T {γ_Ξ ρ sensitivity : ℝ}
    (hγ : 0 ≤ γ_Ξ) (hρ : 0 ≤ ρ) (hs : 0 ≤ sensitivity) (h : ℕ) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    policyBackstopMultiplier γ_Ξ ρ sensitivity h T₁ ≤
      policyBackstopMultiplier γ_Ξ ρ sensitivity h T₂ :=
  mul_le_mul_of_nonneg_left (backstopDiscountSum_mono_T hρ h hT) (mul_nonneg hγ hs)

theorem policyBackstopMultiplier_mono_h {γ_Ξ ρ sensitivity : ℝ}
    (hγ : 0 ≤ γ_Ξ) (hρ : 0 ≤ ρ) (hs : 0 ≤ sensitivity) {h₁ h₂ T : ℕ}
    (hh : h₁ ≤ h₂) (hhT : h₂ ≤ T) :
    policyBackstopMultiplier γ_Ξ ρ sensitivity h₁ T ≤
      policyBackstopMultiplier γ_Ξ ρ sensitivity h₂ T :=
  mul_le_mul_of_nonneg_left (backstopDiscountSum_mono_h_of_le_T hρ hh hhT) (mul_nonneg hγ hs)

/-! ### 4. Cross-Country Counterfactual (`eq:cf_br_us`) -/

/-- No-policy post-crisis capacity path `λ^{SS} + ρ^h α_λ` (`eq:crisis_path`). -/
def noPolicyCrisisPath (lamSS ρ α_lam : ℝ) (h : ℕ) : ℝ := lamSS + ρ ^ h * α_lam

theorem noPolicyCrisisPath_def (lamSS ρ α_lam : ℝ) (h : ℕ) :
    noPolicyCrisisPath lamSS ρ α_lam h = lamSS + ρ ^ h * α_lam := rfl

@[simp]
theorem noPolicyCrisisPath_zero (lamSS ρ α_lam : ℝ) :
    noPolicyCrisisPath lamSS ρ α_lam 0 = lamSS + α_lam := by simp [noPolicyCrisisPath_def]

/-- Brazil-with-U.S.-persistence counterfactual capacity path
`λ^{BR → US}_{i,t+h} = λ^{SS}_{BR} + ρ_{US}^h α_{λ,BR}` (`eq:cf_br_us`, Appendix A.11). -/
def brazilToUSCounterfactual (lamSS_BR ρ_US α_BR : ℝ) (h : ℕ) : ℝ :=
  noPolicyCrisisPath lamSS_BR ρ_US α_BR h

theorem brazilToUSCounterfactual_def (lamSS_BR ρ_US α_BR : ℝ) (h : ℕ) :
    brazilToUSCounterfactual lamSS_BR ρ_US α_BR h = lamSS_BR + ρ_US ^ h * α_BR := rfl

@[simp]
theorem brazilToUSCounterfactual_zero (lamSS_BR ρ_US α_BR : ℝ) :
    brazilToUSCounterfactual lamSS_BR ρ_US α_BR 0 = lamSS_BR + α_BR := by
  simp [brazilToUSCounterfactual_def]

theorem brazilToUSCounterfactual_eq_baseline_zero (lamSS_BR ρ_US ρ_BR α_BR : ℝ) :
    brazilToUSCounterfactual lamSS_BR ρ_US α_BR 0 =
      noPolicyCrisisPath lamSS_BR ρ_BR α_BR 0 := by simp

/-- Cross-country counterfactual comparison (`eq:cf_br_us`, Appendix A.11): for
`0 < ρ_{US} < ρ_{BR}` and `α_{λ,BR} < 0`, faster mean reversion produces strictly higher
post-crisis capacity than baseline while remaining strictly below steady state for `h ≥ 1`. -/
theorem brazilToUSCounterfactual_gt_baseline {lamSS_BR ρ_US ρ_BR α_BR : ℝ}
    (hρ_pos : 0 < ρ_US) (hρ_lt : ρ_US < ρ_BR) (hα : α_BR < 0) {h : ℕ} (hh : 1 ≤ h) :
    noPolicyCrisisPath lamSS_BR ρ_BR α_BR h < brazilToUSCounterfactual lamSS_BR ρ_US α_BR h ∧
      brazilToUSCounterfactual lamSS_BR ρ_US α_BR h < lamSS_BR := by
  rw [noPolicyCrisisPath_def, brazilToUSCounterfactual_def]
  have hpow : ρ_US ^ h < ρ_BR ^ h := pow_lt_pow_left₀ hρ_lt hρ_pos.le (by omega)
  have hpow_pos : 0 < ρ_US ^ h := pow_pos hρ_pos h
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### 5. Proposition 4: Persistence and `DIATE` Profile (`prop:rho`) -/

/-- Cumulative `DIATE` sum `∑_{h=0}^H DIATE(h)` over a finite horizon `H` (Proposition 4). -/
def cumulativeDiate (diate : ℕ → ℝ) (H : ℕ) : ℝ := ∑ h ∈ Finset.range (H + 1), diate h

theorem cumulativeDiate_def (diate : ℕ → ℝ) (H : ℕ) :
    cumulativeDiate diate H = ∑ h ∈ Finset.range (H + 1), diate h := rfl

/-- Proposition 4 (`prop:rho`, impact invariance): at `h = 0`, `ρ` has no effect on `DIATE(0)`. -/
theorem diate_impact_invariant_rho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω)
    (A χ φ ζ Z ω D BL lam0 α_lam : Ω → ℝ) (ρ₁ ρ₂ : ℝ) :
    diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) 0) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i)) =
    diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) 0) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i)) := by
  simp [noPolicyCrisisPath_zero]

/-- Proposition 4 (`prop:rho`, horizon monotonicity): for `0 ≤ ρ₁ ≤ ρ₂`, `α_λ ≤ 0`, `BL ≥ 0`,
`DIATE(h; ρ₂) ≤ DIATE(h; ρ₁) ≤ 0` and `|DIATE(h; ρ₁)| ≤ |DIATE(h; ρ₂)|`. -/
theorem diate_abs_mono_rho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    {A χ φ ζ Z ω D BL lam0 α_lam : Ω → ℝ} {ρ₁ ρ₂ : ℝ}
    (hE : MeasurableSet E) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (h : ℕ)
    (hBL : ∀ i ∈ E, 0 ≤ BL i) (hα : ∀ i ∈ E, α_lam i ≤ 0)
    (hpos : ∀ i ∈ E, 0 < equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
      (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i))
    (hint₁ : IntegrableOn (fun i ↦ logLendingDiff
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i))
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))) E P)
    (hint₂ : IntegrableOn (fun i ↦ logLendingDiff
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i))
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))) E P) :
    diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i)) ≤
    diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i)) ∧
    |diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))| ≤
    |diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))| := by
  have hL_le : ∀ i ∈ E, equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i) ≤
      equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i) := fun i hi ↦ by
    refine equilibriumLending_monotone_lam (hBL i hi) ?_
    rw [noPolicyCrisisPath_def, noPolicyCrisisPath_def]
    have hpow : ρ₁ ^ h ≤ ρ₂ ^ h := pow_le_pow_left₀ hρ₁ hρ h; nlinarith [hα i hi]
  have hL_le₀ : ∀ i ∈ E, equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i) ≤
      equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i) := fun i hi ↦ by
    refine equilibriumLending_monotone_lam (hBL i hi) ?_
    rw [noPolicyCrisisPath_def]; have hpow_nonneg : 0 ≤ ρ₁ ^ h := pow_nonneg hρ₁ h
    nlinarith [hα i hi]
  have hmono := diateEvent_mono_left hE hint₂ hint₁ hpos hL_le
  have hnonpos₁ :=
    diateEvent_nonpos (P := P) hE (fun i hi ↦ lt_of_lt_of_le (hpos i hi) (hL_le i hi)) hL_le₀
  have hnonpos₂ := hmono.trans hnonpos₁
  refine ⟨hmono, ?_⟩; rw [abs_of_nonpos hnonpos₁, abs_of_nonpos hnonpos₂]; linarith

/-- Proposition 4 (`prop:rho`, strict monotonicity for `h ≥ 1`): when `0 ≤ ρ₁ < ρ₂` and a
positive-measure subset of `E` has `BL > 0`, `α_λ < 0`, and a binding constraint at `ρ₁`,
`|DIATE(h; ρ₁)| < |DIATE(h; ρ₂)|`. -/
theorem diate_strict_abs_mono_rho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    {A χ φ ζ Z ω D BL lam0 α_lam : Ω → ℝ} {ρ₁ ρ₂ : ℝ}
    (hPE : 0 < P.real E) (hE : MeasurableSet E)
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂) {h : ℕ} (hh : 1 ≤ h)
    (hBL : ∀ i ∈ E, 0 ≤ BL i) (hα : ∀ i ∈ E, α_lam i ≤ 0)
    (hpos : ∀ i ∈ E, 0 < equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
      (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i))
    (hint₁ : IntegrableOn (fun i ↦ logLendingDiff
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i))
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))) E P)
    (hint₂ : IntegrableOn (fun i ↦ logLendingDiff
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i))
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))) E P)
    (hbind : 0 < P ({i | 0 < BL i ∧ α_lam i < 0 ∧
      capacityBound (D i) (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i) ≤
        unconstrainedLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i)} ∩ E)) :
    |diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))| <
    |diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i))| := by
  have hpow : ρ₁ ^ h < ρ₂ ^ h := pow_lt_pow_left₀ hρ hρ₁ (by omega)
  have hL_le : ∀ i ∈ E, equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i) ≤
      equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i) := fun i hi ↦ by
    refine equilibriumLending_monotone_lam (hBL i hi) ?_
    rw [noPolicyCrisisPath_def, noPolicyCrisisPath_def]; nlinarith [hα i hi]
  have hL_le₀ : ∀ i ∈ E, equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i) ≤
      equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i) (lam0 i) (BL i) := fun i hi ↦ by
    refine equilibriumLending_monotone_lam (hBL i hi) ?_
    rw [noPolicyCrisisPath_def]; have hpow_nonneg : 0 ≤ ρ₁ ^ h := pow_nonneg hρ₁ h
    nlinarith [hα i hi]
  have hstrict_L : 0 < P ({i |
      equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₂ (α_lam i) h) (BL i) <
      equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lam0 i) ρ₁ (α_lam i) h) (BL i)} ∩ E) := by
    refine lt_of_lt_of_le hbind (measure_mono fun i ⟨⟨hBLi, hαi, hbdi⟩, hi⟩ ↦ ⟨?_, hi⟩)
    refine equilibriumLending_strictMono_lam_of_binding hBLi ?_ hbdi
    rw [noPolicyCrisisPath_def, noPolicyCrisisPath_def]; nlinarith
  have hlt := diateEvent_strictMono_left hPE hE hint₂ hint₁ hpos hL_le hstrict_L
  have hnonpos₁ :=
    diateEvent_nonpos (P := P) hE (fun i hi ↦ lt_of_lt_of_le (hpos i hi) (hL_le i hi)) hL_le₀
  have hnonpos₂ := hlt.le.trans hnonpos₁
  rw [abs_of_nonpos hnonpos₁, abs_of_nonpos hnonpos₂]; linarith

/-- Proposition 4 (`prop:rho`, cumulative horizon monotonicity):
`|∑_{h=0}^H diate₁ h| ≤ |∑_{h=0}^H diate₂ h|` whenever `diate₂ h ≤ diate₁ h ≤ 0`. -/
theorem diate_cumul_abs_mono_rho {diate₁ diate₂ : ℕ → ℝ}
    (hle : ∀ h, diate₂ h ≤ diate₁ h) (hnonpos : ∀ h, diate₁ h ≤ 0) (H : ℕ) :
    |cumulativeDiate diate₁ H| ≤ |cumulativeDiate diate₂ H| := by
  rw [cumulativeDiate_def, cumulativeDiate_def]
  have hsum_le : ∑ h ∈ Finset.range (H + 1), diate₂ h ≤ ∑ h ∈ Finset.range (H + 1), diate₁ h :=
    Finset.sum_le_sum fun h _ ↦ hle h
  have hsum_nonpos₁ : ∑ h ∈ Finset.range (H + 1), diate₁ h ≤ 0 :=
    Finset.sum_nonpos fun h _ ↦ hnonpos h
  have hsum_nonpos₂ := hsum_le.trans hsum_nonpos₁
  rw [abs_of_nonpos hsum_nonpos₁, abs_of_nonpos hsum_nonpos₂]; linarith

/-! ### 6. Proposition 5: Capital Buffer `ψ` and Steady State (`prop:psi`) -/

/-- Steady-state mean lending capacity `λ^{SS} = \bar{λ} + γ_Ξ Ξ₀ + ψ k^{SS}` (`eq:ss`). -/
def steadyStateMeanCapacity (lamBar γ_Ξ Ξ_0 ψ k_SS : ℝ) : ℝ := lamBar + γ_Ξ * Ξ_0 + ψ * k_SS

theorem steadyStateMeanCapacity_def (lamBar γ_Ξ Ξ_0 ψ k_SS : ℝ) :
    steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ k_SS = lamBar + γ_Ξ * Ξ_0 + ψ * k_SS := rfl

theorem steadyStateMeanCapacity_shift_psi (lamBar γ_Ξ Ξ_0 ψ₁ ψ₂ k_SS : ℝ) :
    steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₂ k_SS =
      steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₁ k_SS + (ψ₂ - ψ₁) * k_SS := by
  rw [steadyStateMeanCapacity_def, steadyStateMeanCapacity_def]; ring

theorem noPolicyCrisisPath_shift_psi (lamBar γ_Ξ Ξ_0 ψ₁ ψ₂ k_SS ρ α_lam : ℝ) (h : ℕ) :
    noPolicyCrisisPath (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₂ k_SS) ρ α_lam h =
      noPolicyCrisisPath (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₁ k_SS) ρ α_lam h +
        (ψ₂ - ψ₁) * k_SS := by
  rw [noPolicyCrisisPath_def, noPolicyCrisisPath_def,
    steadyStateMeanCapacity_def, steadyStateMeanCapacity_def]; ring

private theorem log_equilibriumLending_diff_mono_shift {A χ φ ζ Z ω D BL lam1 lam0 Δ : ℝ}
    (hBL : 0 ≤ BL) (hlam : lam1 ≤ lam0) (hΔ : 0 ≤ Δ)
    (hpos : 0 < equilibriumLending A χ φ ζ Z ω D lam1 BL) :
    logLendingDiff (equilibriumLending A χ φ ζ Z ω D lam1 BL)
        (equilibriumLending A χ φ ζ Z ω D lam0 BL) ≤
      logLendingDiff (equilibriumLending A χ φ ζ Z ω D (lam1 + Δ) BL)
        (equilibriumLending A χ φ ζ Z ω D (lam0 + Δ) BL) := by
  have h1_le_1Δ : equilibriumLending A χ φ ζ Z ω D lam1 BL ≤
      equilibriumLending A χ φ ζ Z ω D (lam1 + Δ) BL :=
    equilibriumLending_monotone_lam hBL (by linarith)
  have h0_le_0Δ : equilibriumLending A χ φ ζ Z ω D lam0 BL ≤
      equilibriumLending A χ φ ζ Z ω D (lam0 + Δ) BL :=
    equilibriumLending_monotone_lam hBL (by linarith)
  have h1_le_0 : equilibriumLending A χ φ ζ Z ω D lam1 BL ≤
      equilibriumLending A χ φ ζ Z ω D lam0 BL := equilibriumLending_monotone_lam hBL hlam
  have h1Δ_le_0Δ : equilibriumLending A χ φ ζ Z ω D (lam1 + Δ) BL ≤
      equilibriumLending A χ φ ζ Z ω D (lam0 + Δ) BL :=
    equilibriumLending_monotone_lam hBL (by linarith)
  have hpos1Δ : 0 < equilibriumLending A χ φ ζ Z ω D (lam1 + Δ) BL := lt_of_lt_of_le hpos h1_le_1Δ
  have hpos0 : 0 < equilibriumLending A χ φ ζ Z ω D lam0 BL := lt_of_lt_of_le hpos h1_le_0
  have hpos0Δ : 0 < equilibriumLending A χ φ ζ Z ω D (lam0 + Δ) BL :=
    lt_of_lt_of_le hpos1Δ h1Δ_le_0Δ
  rw [logLendingDiff_def, logLendingDiff_def,
    ← Real.log_div hpos.ne' hpos0.ne', ← Real.log_div hpos1Δ.ne' hpos0Δ.ne']
  refine Real.log_le_log (div_pos hpos hpos0) ?_
  rw [div_le_div_iff₀ hpos0 hpos0Δ]
  by_cases hsl : unconstrainedLending A χ φ ζ Z ω ≤ capacityBound D (lam1 + Δ) BL
  · have heq1Δ : equilibriumLending A χ φ ζ Z ω D (lam1 + Δ) BL =
        unconstrainedLending A χ φ ζ Z ω := by rw [equilibriumLending_def, min_eq_left hsl]
    have heq0Δ : equilibriumLending A χ φ ζ Z ω D (lam0 + Δ) BL =
        unconstrainedLending A χ φ ζ Z ω := by
      rw [equilibriumLending_def, min_eq_left]; rw [capacityBound_def] at hsl ⊢; nlinarith
    rw [heq1Δ, heq0Δ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1_le_0) (lt_of_lt_of_le hpos1Δ heq1Δ.le).le]
  · push Not at hsl
    have hbd1Δ : capacityBound D (lam1 + Δ) BL ≤ unconstrainedLending A χ φ ζ Z ω := hsl.le
    have hbd1 : capacityBound D lam1 BL ≤ unconstrainedLending A χ φ ζ Z ω := by
      rw [capacityBound_def] at hbd1Δ ⊢; nlinarith
    have heq1 : equilibriumLending A χ φ ζ Z ω D lam1 BL = capacityBound D lam1 BL := by
      rw [equilibriumLending_def, min_eq_right hbd1]
    have heq1Δ : equilibriumLending A χ φ ζ Z ω D (lam1 + Δ) BL =
        capacityBound D (lam1 + Δ) BL := by rw [equilibriumLending_def, min_eq_right hbd1Δ]
    rw [heq1, heq1Δ]
    by_cases hsl0Δ : unconstrainedLending A χ φ ζ Z ω ≤ capacityBound D (lam0 + Δ) BL
    · have heq0Δ : equilibriumLending A χ φ ζ Z ω D (lam0 + Δ) BL =
          unconstrainedLending A χ φ ζ Z ω := by rw [equilibriumLending_def, min_eq_left hsl0Δ]
      rw [heq0Δ]
      rcases le_total (unconstrainedLending A χ φ ζ Z ω) (capacityBound D lam0 BL) with hsl0 | hbd0
      · have heq0 : equilibriumLending A χ φ ζ Z ω D lam0 BL =
            unconstrainedLending A χ φ ζ Z ω := by rw [equilibriumLending_def, min_eq_left hsl0]
        rw [heq0, capacityBound_def, capacityBound_def]
        nlinarith [mul_nonneg (mul_nonneg hΔ hBL) (lt_of_lt_of_le hpos0 heq0.le).le]
      · have heq0 : equilibriumLending A χ φ ζ Z ω D lam0 BL = capacityBound D lam0 BL := by
          rw [equilibriumLending_def, min_eq_right hbd0]
        rw [heq0]
        have h1 : capacityBound D lam1 BL * unconstrainedLending A χ φ ζ Z ω ≤
            capacityBound D lam1 BL * capacityBound D (lam0 + Δ) BL :=
          mul_le_mul_of_nonneg_left hsl0Δ (lt_of_lt_of_le hpos heq1.le).le
        simp only [capacityBound_def] at h1 ⊢
        have h3 : 0 ≤ (lam0 - lam1) * Δ * BL ^ 2 := by positivity
        linarith
    · push Not at hsl0Δ
      have heq0Δ : equilibriumLending A χ φ ζ Z ω D (lam0 + Δ) BL =
          capacityBound D (lam0 + Δ) BL := by rw [equilibriumLending_def, min_eq_right hsl0Δ.le]
      have hbd0 : capacityBound D lam0 BL ≤ unconstrainedLending A χ φ ζ Z ω := by
        rw [capacityBound_def] at hsl0Δ ⊢; nlinarith
      have heq0 : equilibriumLending A χ φ ζ Z ω D lam0 BL = capacityBound D lam0 BL := by
        rw [equilibriumLending_def, min_eq_right hbd0]
      rw [heq0, heq0Δ]; simp only [capacityBound_def]
      have h3 : 0 ≤ (lam0 - lam1) * Δ * BL ^ 2 := by positivity
      linarith

/-- Proposition 5 (`prop:psi`, monotonicity in `ψ`): raising `ψ₁ ≤ ψ₂` (with `k^{SS} ≥ 0`,
`α_λ ≤ 0`, `ρ ≥ 0`, `BL ≥ 0`) shifts `DIATE(h; ψ)` upward at every horizon `h ≥ 0`. -/
theorem diate_mono_psi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    {A χ φ ζ Z ω D BL lamBase α_lam : Ω → ℝ} {k_SS ρ ψ₁ ψ₂ : ℝ}
    (hE : MeasurableSet E) (hk : 0 ≤ k_SS) (hψ : ψ₁ ≤ ψ₂) (hρ : 0 ≤ ρ) (h : ℕ)
    (hBL : ∀ i ∈ E, 0 ≤ BL i) (hα : ∀ i ∈ E, α_lam i ≤ 0)
    (hpos : ∀ i ∈ E, 0 < equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
      (noPolicyCrisisPath (lamBase i + ψ₁ * k_SS) ρ (α_lam i) h) (BL i))
    (hint₁ : IntegrableOn (fun i ↦ logLendingDiff
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lamBase i + ψ₁ * k_SS) ρ (α_lam i) h) (BL i))
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (lamBase i + ψ₁ * k_SS) (BL i))) E P)
    (hint₂ : IntegrableOn (fun i ↦ logLendingDiff
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lamBase i + ψ₂ * k_SS) ρ (α_lam i) h) (BL i))
      (equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (lamBase i + ψ₂ * k_SS) (BL i))) E P) :
    diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lamBase i + ψ₁ * k_SS) ρ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (lamBase i + ψ₁ * k_SS) (BL i)) ≤
    diateEvent P E (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (noPolicyCrisisPath (lamBase i + ψ₂ * k_SS) ρ (α_lam i) h) (BL i))
      (fun i ↦ equilibriumLending (A i) (χ i) (φ i) (ζ i) (Z i) (ω i) (D i)
        (lamBase i + ψ₂ * k_SS) (BL i)) := by
  rw [diateEvent_def, diateEvent_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  refine setIntegral_mono_on hint₁ hint₂ hE fun i hi ↦ ?_
  have h1 : noPolicyCrisisPath (lamBase i + ψ₂ * k_SS) ρ (α_lam i) h =
      noPolicyCrisisPath (lamBase i + ψ₁ * k_SS) ρ (α_lam i) h + (ψ₂ - ψ₁) * k_SS := by
    rw [noPolicyCrisisPath_def, noPolicyCrisisPath_def]; ring
  have h0 : lamBase i + ψ₂ * k_SS = (lamBase i + ψ₁ * k_SS) + (ψ₂ - ψ₁) * k_SS := by ring
  rw [h1, h0]
  refine log_equilibriumLending_diff_mono_shift (hBL i hi) ?_ (mul_nonneg (sub_nonneg.mpr hψ) hk)
    (hpos i hi)
  rw [noPolicyCrisisPath_def]; have hpow : 0 ≤ ρ ^ h := pow_nonneg hρ h; nlinarith [hα i hi]

/-- Proposition 5 (`prop:psi`, proportional scaling of log-linearized `DIATE` profile):
for `ψ₁ < ψ₂` with `0 < k^{SS}` and `0 < BL`, the log-linearized constraint-channel `DIATE`
scales across all horizons `h` by `(D + λ^{SS}(ψ₁) BL) / (D + λ^{SS}(ψ₂) BL) ∈ (0, 1)`. -/
theorem diateConstrApprox_prop_psi {lamBar γ_Ξ Ξ_0 ψ₁ ψ₂ k_SS D BL ρ α_lam : ℝ}
    (hk : 0 < k_SS) (hψ : ψ₁ < ψ₂) (hBL : 0 < BL) (hα : α_lam ≠ 0) (hρ : ρ ≠ 0)
    (hcap₁ : 0 < capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₁ k_SS) BL)
    (h : ℕ) :
    diateConstrApprox (ρ ^ h * α_lam) BL
        (capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₂ k_SS) BL) /
      diateConstrApprox (ρ ^ h * α_lam) BL
        (capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₁ k_SS) BL) =
      capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₁ k_SS) BL /
        capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₂ k_SS) BL ∧
      capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₁ k_SS) BL /
        capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₂ k_SS) BL < 1 := by
  have hshift : capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₂ k_SS) BL =
      capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₁ k_SS) BL +
        (ψ₂ - ψ₁) * k_SS * BL := by
    rw [capacityBound_def, capacityBound_def,
      steadyStateMeanCapacity_def, steadyStateMeanCapacity_def]; ring
  have hcap₂ : 0 < capacityBound D (steadyStateMeanCapacity lamBar γ_Ξ Ξ_0 ψ₂ k_SS) BL := by
    nlinarith [mul_pos (mul_pos (sub_pos.mpr hψ) hk) hBL]
  have hirf : ρ ^ h * α_lam ≠ 0 := mul_ne_zero (pow_ne_zero h hρ) hα
  refine ⟨?_, ?_⟩
  · rw [diateConstrApprox_def, diateConstrApprox_def]
    field_simp [hirf, hBL.ne', hcap₁.ne', hcap₂.ne']
  · rw [div_lt_one hcap₂]
    nlinarith [mul_pos (mul_pos (sub_pos.mpr hψ) hk) hBL]

end Papers.arxiv_2606_11566
