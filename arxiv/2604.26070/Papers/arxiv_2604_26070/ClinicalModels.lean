module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Wendland, Nicolas Freitag, Maik
   Kschischo, "Observable Neural ODEs for Identifiable Causal Forecasting in Continuous Time",
   arXiv:2604.26070 (v3), https://arxiv.org/abs/2604.26070. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26070.StateSpaceObservability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clinical and Benchmark Dynamical Models

This module formalizes the mathematical definitions and structural properties of the three
experimental data-generating and clinical outcome models studied in the computational benchmarks:
1. The coupled Gompertz tumor growth and logistic net body weight continuous-time state-space
   model with confounded chemotherapy and radiotherapy dosing policies, including uniform
   observability of the `(V, W)` measurement map and exponential positivity of tumor volume
   trajectories.
2. The semi-synthetic sepsis outcome and confounded treatment-propensity data-generating process.
3. The six-organ Sequential Organ Failure Assessment (SOFA) clinical dysfunction scoring system
   and its sharp `[0, 24]` range bounds.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `logisticSigmoid`: standard logistic sigmoid `x ↦ 1 / (1 + exp (-x))`, together with strict
  monotonicity and `(0, 1)` range bounds.
- `tumorVolumeDeriv`, `netBodyWeightDeriv`, `cancerStateVectorField`, and `cancerObservation`:
  coupled tumor volume and net body weight ODE vector field and total body weight observation map,
  with `cancerObservation_injective`, `cancerSystem_uniformlyObservable`,
  `gompertzTumorVolume_pos_on`, and `gompertzTumorVolume_eq_mul_exp`.
- `chemoDosePolicy` and `radioDosePolicy`: confounded chemotherapy and radiotherapy dose policies
  with range bounds in `(0, Cmax)` and `(0, dmax)` and strict monotonicity in mean tumor diameter.
- `semiSyntheticUntreatedOutcome`, `semiSyntheticTreatmentPropensity`, and
  `semiSyntheticTreatedOutcome`: semi-synthetic sepsis outcome and treatment assignment equations.
- `respirationSofaSubscore`, `coagulationSofaSubscore`, `liverSofaSubscore`,
  `cardiovascularSofaSubscore`, `cnsSofaSubscore`, `renalSofaSubscore`, and `totalSofaScore`:
  the six SOFA organ subscores and total score, together with `totalSofaScore_le`.

## Source correspondence

- Appendix A.3.1 (`\label{subsec: tumor_growth_simulator}`, Equations `(10a)`–`(10b)` and
  `\eqref{eqapp:dose_prob}` of `arXiv:2604.26070v3`): `logisticSigmoid`, `tumorVolumeDeriv`,
  `netBodyWeightDeriv`, `cancerStateVectorField`, `cancerObservation`, `chemoDosePolicy`,
  `radioDosePolicy`, `gompertzTumorVolume_pos_on`, `gompertzTumorVolume_eq_mul_exp`.
- Appendix A.3.2 (`\label{subsec:semi_synthetic_data_simulation}`, Equations
  `\eqref{eqapp:semi_untreatedOutcomes}`–`(14)` of `arXiv:2604.26070v3`):
  `semiSyntheticUntreatedOutcome`, `semiSyntheticTreatmentPropensity`,
  `semiSyntheticTreatedOutcome`.
- Appendix A.3.3 (`\label{subsec:mimicIV_data}`, Table 5 of `arXiv:2604.26070v3`):
  `respirationSofaSubscore`, `coagulationSofaSubscore`, `liverSofaSubscore`,
  `cardiovascularSofaSubscore`, `cnsSofaSubscore`, `renalSofaSubscore`, `totalSofaScore`.
-/

public section

namespace Papers.arxiv_2604_26070

/-! ### Logistic sigmoid link function -/

/-- Standard logistic sigmoid function `σ(x) = 1 / (1 + exp (-x))`. -/
noncomputable def logisticSigmoid (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

/-- Function-level definitional identity for `logisticSigmoid`. -/
theorem logisticSigmoid_def :
    logisticSigmoid = fun x ↦ 1 / (1 + Real.exp (-x)) := by
  rfl

/-- Pointwise evaluation of `logisticSigmoid`. -/
@[simp]
theorem logisticSigmoid_apply (x : ℝ) :
    logisticSigmoid x = 1 / (1 + Real.exp (-x)) := by
  rfl

/-- Positivity of `logisticSigmoid`. -/
theorem logisticSigmoid_pos (x : ℝ) : 0 < logisticSigmoid x :=
  div_pos zero_lt_one (add_pos zero_lt_one (Real.exp_pos (-x)))

/-- Strict upper bound `logisticSigmoid x < 1`. -/
theorem logisticSigmoid_lt_one (x : ℝ) : logisticSigmoid x < 1 :=
  (div_lt_one (add_pos zero_lt_one (Real.exp_pos (-x)))).mpr
    (lt_add_of_pos_right 1 (Real.exp_pos (-x)))

/-- Range inclusion `logisticSigmoid x ∈ (0, 1)`. -/
theorem logisticSigmoid_mem_Ioo (x : ℝ) : logisticSigmoid x ∈ Set.Ioo 0 1 :=
  ⟨logisticSigmoid_pos x, logisticSigmoid_lt_one x⟩

/-- Strict monotonicity of `logisticSigmoid` on `ℝ`. -/
theorem logisticSigmoid_strictMono : StrictMono logisticSigmoid := by
  intro x y hxy
  have hexp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
  exact one_div_lt_one_div_of_lt (add_pos zero_lt_one (Real.exp_pos (-y))) (by linarith)

/-! ### Synthetic tumor growth and net body weight state-space model (Appendix A.3.1) -/

/-- Instantaneous rate of change `dV/dt` of tumor volume `V` under Gompertz growth with carrying
capacity `K`, intrinsic growth rate `ρ`, chemotherapy cell-kill sensitivity `β_c`,
linear-quadratic radiotherapy parameters `(α_r, β_r)`, process noise `ε`, and doses `(C, d)`. -/
noncomputable def tumorVolumeDeriv (rho K betaC alphaR betaR eps V C d : ℝ) : ℝ :=
  (rho * Real.log (K / V) - betaC * C - (alphaR * d + betaR * d ^ 2) + eps) * V

/-- Function-level definitional identity for `tumorVolumeDeriv`. -/
theorem tumorVolumeDeriv_def :
    tumorVolumeDeriv = fun rho K betaC alphaR betaR eps V C d ↦
      (rho * Real.log (K / V) - betaC * C - (alphaR * d + betaR * d ^ 2) + eps) * V := by
  rfl

/-- Pointwise evaluation of `tumorVolumeDeriv`. -/
@[simp]
theorem tumorVolumeDeriv_apply (rho K betaC alphaR betaR eps V C d : ℝ) :
    tumorVolumeDeriv rho K betaC alphaR betaR eps V C d =
      (rho * Real.log (K / V) - betaC * C - (alphaR * d + betaR * d ^ 2) + eps) * V := by
  rfl

/-- Instantaneous rate of change `dW^{net}/dt` of net body weight `W^{net}` under logistic growth
with rate `k_g` and saturation `G`, reduced by chemotherapy (`β_{wc} C`), radiotherapy
(`α_{wr} d`), and tumor burden (`λ V`). -/
noncomputable def netBodyWeightDeriv (kg G betaWC alphaWR lam Wnet V C d : ℝ) : ℝ :=
  kg * Wnet * (1 - Wnet / G) - betaWC * C - alphaWR * d - lam * V

/-- Function-level definitional identity for `netBodyWeightDeriv`. -/
theorem netBodyWeightDeriv_def :
    netBodyWeightDeriv = fun kg G betaWC alphaWR lam Wnet V C d ↦
      kg * Wnet * (1 - Wnet / G) - betaWC * C - alphaWR * d - lam * V := by
  rfl

/-- Pointwise evaluation of `netBodyWeightDeriv`. -/
@[simp]
theorem netBodyWeightDeriv_apply (kg G betaWC alphaWR lam Wnet V C d : ℝ) :
    netBodyWeightDeriv kg G betaWC alphaWR lam Wnet V C d =
      kg * Wnet * (1 - Wnet / G) - betaWC * C - alphaWR * d - lam * V := by
  rfl

/-- Coupled two-dimensional state-space vector field on `z = (V, W^{net})` driven by treatment
controls `a = (C, d)` and noise level `ε`. -/
noncomputable def cancerStateVectorField
    (rho K betaC alphaR betaR kg G betaWC alphaWR lam eps : ℝ)
    (z : Fin 2 → ℝ) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![tumorVolumeDeriv rho K betaC alphaR betaR eps (z 0) (a 0) (a 1),
    netBodyWeightDeriv kg G betaWC alphaWR lam (z 1) (z 0) (a 0) (a 1)]

/-- Function-level definitional identity for `cancerStateVectorField`. -/
theorem cancerStateVectorField_def :
    cancerStateVectorField = fun rho K betaC alphaR betaR kg G betaWC alphaWR lam eps z a ↦
      ![tumorVolumeDeriv rho K betaC alphaR betaR eps (z 0) (a 0) (a 1),
        netBodyWeightDeriv kg G betaWC alphaWR lam (z 1) (z 0) (a 0) (a 1)] := by
  rfl

/-- Pointwise evaluation of `cancerStateVectorField`. -/
@[simp]
theorem cancerStateVectorField_apply
    (rho K betaC alphaR betaR kg G betaWC alphaWR lam eps : ℝ)
    (z : Fin 2 → ℝ) (a : Fin 2 → ℝ) :
    cancerStateVectorField rho K betaC alphaR betaR kg G betaWC alphaWR lam eps z a =
      ![tumorVolumeDeriv rho K betaC alphaR betaR eps (z 0) (a 0) (a 1),
        netBodyWeightDeriv kg G betaWC alphaWR lam (z 1) (z 0) (a 0) (a 1)] := by
  rfl

/-- Observation map `h(V, W^{net}) = (V, W^{net} + ρ_d V)` returning tumor volume and total body
weight `W = W^{net} + ρ_d V`. -/
noncomputable def cancerObservation (rhoD : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 0, z 1 + rhoD * z 0]

/-- Function-level definitional identity for `cancerObservation`. -/
theorem cancerObservation_def :
    cancerObservation = fun rhoD (z : Fin 2 → ℝ) ↦ ![z 0, z 1 + rhoD * z 0] := by
  rfl

/-- Pointwise evaluation of `cancerObservation`. -/
@[simp]
theorem cancerObservation_apply (rhoD : ℝ) (z : Fin 2 → ℝ) :
    cancerObservation rhoD z = ![z 0, z 1 + rhoD * z 0] := by
  rfl

/-- The clinical observation map `(V, W^{net}) ↦ (V, W^{net} + ρ_d V)` is injective for every
tumor density `ρ_d : ℝ`. -/
theorem cancerObservation_injective (rhoD : ℝ) :
    Function.Injective (cancerObservation rhoD) := by
  intro z₁ z₂ h
  have h0 : z₁ 0 = z₂ 0 := by simpa using congr_fun h 0
  have h1 : z₁ 1 + rhoD * z₁ 0 = z₂ 1 + rhoD * z₂ 0 := by simpa using congr_fun h 1
  have hprod : rhoD * z₁ 0 = rhoD * z₂ 0 := by rw [h0]
  ext i
  fin_cases i
  · exact h0
  · dsimp
    linarith

/-- Because `cancerObservation rhoD` is injective, the synthetic cancer state-space system is
uniformly observable on every open state domain `U`. -/
theorem cancerSystem_uniformlyObservable
    (rho K betaC alphaR betaR kg G betaWC alphaWR lam eps rhoD : ℝ)
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) :
    UniformlyObservable
      (cancerStateVectorField rho K betaC alphaR betaR kg G betaWC alphaWR lam eps)
      (cancerObservation rhoD) U :=
  uniformlyObservable_iff.mpr
    ⟨hU, fun _ hT _ _ _ _ _ _ _ hy ↦
      cancerObservation_injective rhoD (by simpa using hy 0 ⟨le_rfl, le_of_lt hT⟩)⟩

/-- Confounded chemotherapy dose assignment `C(t) = C_{max} σ((γ_c α_c / D_{max})(D̄ - δ_c))`. -/
noncomputable def chemoDosePolicy (Cmax gammaC alphaC Dmax deltaC Dbar : ℝ) : ℝ :=
  Cmax * logisticSigmoid (gammaC * alphaC / Dmax * (Dbar - deltaC))

/-- Function-level definitional identity for `chemoDosePolicy`. -/
theorem chemoDosePolicy_def :
    chemoDosePolicy = fun Cmax gammaC alphaC Dmax deltaC Dbar ↦
      Cmax * logisticSigmoid (gammaC * alphaC / Dmax * (Dbar - deltaC)) := by
  rfl

/-- Pointwise evaluation of `chemoDosePolicy`. -/
@[simp]
theorem chemoDosePolicy_apply (Cmax gammaC alphaC Dmax deltaC Dbar : ℝ) :
    chemoDosePolicy Cmax gammaC alphaC Dmax deltaC Dbar =
      Cmax * logisticSigmoid (gammaC * alphaC / Dmax * (Dbar - deltaC)) := by
  rfl

/-- Confounded radiotherapy dose assignment `d(t) = d_{max} σ((γ_r α_r / D_{max})(D̄ - δ_r))`. -/
noncomputable def radioDosePolicy (dmax gammaR alphaR Dmax deltaR Dbar : ℝ) : ℝ :=
  dmax * logisticSigmoid (gammaR * alphaR / Dmax * (Dbar - deltaR))

/-- Function-level definitional identity for `radioDosePolicy`. -/
theorem radioDosePolicy_def :
    radioDosePolicy = fun dmax gammaR alphaR Dmax deltaR Dbar ↦
      dmax * logisticSigmoid (gammaR * alphaR / Dmax * (Dbar - deltaR)) := by
  rfl

/-- Pointwise evaluation of `radioDosePolicy`. -/
@[simp]
theorem radioDosePolicy_apply (dmax gammaR alphaR Dmax deltaR Dbar : ℝ) :
    radioDosePolicy dmax gammaR alphaR Dmax deltaR Dbar =
      dmax * logisticSigmoid (gammaR * alphaR / Dmax * (Dbar - deltaR)) := by
  rfl

/-- For `Cmax > 0`, the assigned chemotherapy dose lies strictly inside `(0, Cmax)`. -/
theorem chemoDosePolicy_mem_Ioo {Cmax : ℝ} (hC : 0 < Cmax)
    (gammaC alphaC Dmax deltaC Dbar : ℝ) :
    chemoDosePolicy Cmax gammaC alphaC Dmax deltaC Dbar ∈ Set.Ioo 0 Cmax := by
  have hs := logisticSigmoid_mem_Ioo (gammaC * alphaC / Dmax * (Dbar - deltaC))
  exact ⟨mul_pos hC hs.1, by simpa using mul_lt_mul_of_pos_left hs.2 hC⟩

/-- For `dmax > 0`, the assigned radiotherapy dose lies strictly inside `(0, dmax)`. -/
theorem radioDosePolicy_mem_Ioo {dmax : ℝ} (hd : 0 < dmax)
    (gammaR alphaR Dmax deltaR Dbar : ℝ) :
    radioDosePolicy dmax gammaR alphaR Dmax deltaR Dbar ∈ Set.Ioo 0 dmax := by
  have hs := logisticSigmoid_mem_Ioo (gammaR * alphaR / Dmax * (Dbar - deltaR))
  exact ⟨mul_pos hd hs.1, by simpa using mul_lt_mul_of_pos_left hs.2 hd⟩

/-- Under positive parameters `Cmax, γ_c, α_c, Dmax > 0`, the chemotherapy dose policy is strictly
increasing in the mean tumor diameter `D̄`. -/
theorem chemoDosePolicy_strictMono_Dbar {Cmax gammaC alphaC Dmax : ℝ}
    (hC : 0 < Cmax) (hgamma : 0 < gammaC) (halpha : 0 < alphaC) (hD : 0 < Dmax) (deltaC : ℝ) :
    StrictMono (fun Dbar ↦ chemoDosePolicy Cmax gammaC alphaC Dmax deltaC Dbar) := by
  intro x y hxy
  have hk : 0 < gammaC * alphaC / Dmax := div_pos (mul_pos hgamma halpha) hD
  have harg : gammaC * alphaC / Dmax * (x - deltaC) <
      gammaC * alphaC / Dmax * (y - deltaC) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hxy deltaC) hk
  exact mul_lt_mul_of_pos_left (logisticSigmoid_strictMono harg) hC

/-- Under positive parameters `dmax, γ_r, α_r, Dmax > 0`, the radiotherapy dose policy is strictly
increasing in the mean tumor diameter `D̄`. -/
theorem radioDosePolicy_strictMono_Dbar {dmax gammaR alphaR Dmax : ℝ}
    (hd : 0 < dmax) (hgamma : 0 < gammaR) (halpha : 0 < alphaR) (hD : 0 < Dmax) (deltaR : ℝ) :
    StrictMono (fun Dbar ↦ radioDosePolicy dmax gammaR alphaR Dmax deltaR Dbar) := by
  intro x y hxy
  have hk : 0 < gammaR * alphaR / Dmax := div_pos (mul_pos hgamma halpha) hD
  have harg : gammaR * alphaR / Dmax * (x - deltaR) <
      gammaR * alphaR / Dmax * (y - deltaR) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hxy deltaR) hk
  exact mul_lt_mul_of_pos_left (logisticSigmoid_strictMono harg) hd

/-! ### Exponential positivity representation for Gompertz tumor trajectories -/

/-- Any differentiable Gompertz tumor volume trajectory `V` with `V 0 > 0`, carrying capacity
`K > 0`, and continuous controls and noise on `[0, t]` remains strictly positive on `[0, t]`. -/
theorem gompertzTumorVolume_pos_on {rho K betaC alphaR betaR t : ℝ}
    {V C d eps : ℝ → ℝ}
    (hK : 0 < K) (hV₀ : 0 < V 0)
    (hC : ContinuousOn C (Set.Icc 0 t))
    (hd : ContinuousOn d (Set.Icc 0 t))
    (heps : ContinuousOn eps (Set.Icc 0 t))
    (hV : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt V (tumorVolumeDeriv rho K betaC alphaR betaR (eps s) (V s) (C s) (d s)) s) :
    ∀ s ∈ Set.Icc 0 t, 0 < V s := by
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    fun s hs ↦ (hV s hs).continuousAt.continuousWithinAt
  by_contra hnot
  push Not at hnot
  obtain ⟨s₁, hs₁, hVs₁⟩ := hnot
  let S : Set ℝ := Set.Icc 0 t ∩ V ⁻¹' Set.Iic 0
  have hS_ne : S.Nonempty := ⟨s₁, hs₁, hVs₁⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S :=
    hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₀ : ℝ := sInf S
  have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_mem.1.1 ?_
    intro h0
    have h0' : V 0 ≤ 0 := by simpa [s₀, ← h0] using hs₀_mem.2
    linarith
  have hV_pos_ico : ∀ s ∈ Set.Ico 0 s₀, 0 < V s := by
    intro s hs
    have hs_t : s ∈ Set.Icc 0 t := ⟨hs.1, le_trans (le_of_lt hs.2) hs₀_mem.1.2⟩
    have hnotS : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
    by_contra hle
    exact hnotS ⟨hs_t, not_lt.mp hle⟩
  let g : ℝ → ℝ := fun s ↦ betaC * C s + (alphaR * d s + betaR * d s ^ 2) - eps s
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    ((continuousOn_const.mul hC).add
      ((continuousOn_const.mul hd).add (continuousOn_const.mul (hd.pow 2)))).sub heps
  let rhs : ℝ → ℝ := fun u ↦ (rho * Real.log K - g u) * Real.exp (rho * u)
  have hrhs_cont : ContinuousOn rhs (Set.Icc 0 s₀) := by
    refine ((continuousOn_const.sub (hg_cont.mono ?_)).mul ?_)
    · exact fun u hu ↦ ⟨hu.1, le_trans hu.2 hs₀_mem.1.2⟩
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hrhs_cont
  let φ : ℝ → ℝ := fun s ↦ Real.log (V s) * Real.exp (rho * s)
  have hφ_bound : ∀ s ∈ Set.Ioo 0 s₀,
      ‖φ s - φ 0‖ ≤ max B 0 * s₀ := by
    intro s hs
    have hderiv_Icc : ∀ u ∈ Set.Icc 0 s, HasDerivWithinAt φ (rhs u) (Set.Icc 0 s) u := by
      intro u hu
      have hu_ico : u ∈ Set.Ico 0 s₀ := ⟨hu.1, lt_of_le_of_lt hu.2 hs.2⟩
      have hu_t : u ∈ Set.Icc 0 t := ⟨hu.1, le_trans (le_of_lt hu_ico.2) hs₀_mem.1.2⟩
      have hVu_pos : 0 < V u := hV_pos_ico u hu_ico
      have hVu_ne : V u ≠ 0 := ne_of_gt hVu_pos
      have hlog : HasDerivAt (fun x ↦ Real.log (V x))
          (tumorVolumeDeriv rho K betaC alphaR betaR (eps u) (V u) (C u) (d u) / V u) u :=
        (hV u hu_t).log hVu_ne
      have hexp : HasDerivAt (fun x ↦ Real.exp (rho * x)) (Real.exp (rho * u) * rho) u := by
        simpa using ((hasDerivAt_id u).const_mul rho).exp
      have hprod := hlog.mul hexp
      have hrate :
          tumorVolumeDeriv rho K betaC alphaR betaR (eps u) (V u) (C u) (d u) / V u *
              Real.exp (rho * u) +
            Real.log (V u) * (Real.exp (rho * u) * rho) = rhs u := by
        simp only [tumorVolumeDeriv_apply, rhs, g]
        rw [Real.log_div (ne_of_gt hK) hVu_ne]
        field_simp [hVu_ne]
        ring
      rw [hrate] at hprod
      exact hprod.hasDerivWithinAt
    have hmvt := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_Icc
      (fun u hu ↦ (hB u ⟨hu.1, le_trans hu.2 (le_of_lt hs.2)⟩).trans (le_max_left B 0))
      ⟨le_rfl, le_of_lt hs.1⟩ ⟨le_of_lt hs.1, le_rfl⟩
    have hnorm_s : ‖s - 0‖ ≤ s₀ := by
      rw [sub_zero, Real.norm_of_nonneg (le_of_lt hs.1)]
      exact le_of_lt hs.2
    exact hmvt.trans (mul_le_mul_of_nonneg_left hnorm_s (le_max_right B 0))
  let C₀ : ℝ := |φ 0| + max B 0 * s₀
  let M₀ : ℝ := -C₀ * max 1 (Real.exp (-rho * s₀))
  have hV_lower : ∀ s ∈ Set.Ioo 0 s₀, Real.exp M₀ ≤ V s := by
    intro s hs
    have hdiff : |φ s| ≤ C₀ := by
      have h1 : |φ s| - |φ 0| ≤ |φ s - φ 0| := abs_sub_abs_le_abs_sub (φ s) (φ 0)
      have h2 : |φ s - φ 0| ≤ max B 0 * s₀ := by simpa [Real.norm_eq_abs] using hφ_bound s hs
      linarith
    have hφ_ge : -C₀ ≤ φ s := neg_le_of_abs_le hdiff
    have hexp_inv : Real.exp (-rho * s) ≤ max 1 (Real.exp (-rho * s₀)) := by
      by_cases hrho : 0 ≤ rho
      · have hle : -rho * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrho) (le_of_lt hs.1)
        exact (Real.exp_le_one_iff.mpr hle).trans (le_max_left _ _)
      · push Not at hrho
        have hle : -rho * s ≤ -rho * s₀ :=
          mul_le_mul_of_nonneg_left (le_of_lt hs.2) (by linarith)
        exact (Real.exp_le_exp.mpr hle).trans (le_max_right _ _)
    have hlog_ge : M₀ ≤ Real.log (V s) := by
      have h1 : Real.log (V s) = φ s * Real.exp (-rho * s) := by
        simp only [φ]
        rw [mul_assoc, ← Real.exp_add, show rho * s + -rho * s = 0 by ring,
          Real.exp_zero, mul_one]
      have hC₀_nonneg : 0 ≤ C₀ := by
        have : 0 ≤ max B 0 * s₀ := mul_nonneg (le_max_right B 0) (le_of_lt hs₀_pos)
        linarith [abs_nonneg (φ 0)]
      have h2 : -C₀ * max 1 (Real.exp (-rho * s₀)) ≤ -C₀ * Real.exp (-rho * s) :=
        mul_le_mul_of_nonpos_left hexp_inv (neg_nonpos.mpr hC₀_nonneg)
      have h3 : -C₀ * Real.exp (-rho * s) ≤ φ s * Real.exp (-rho * s) :=
        mul_le_mul_of_nonneg_right hφ_ge (le_of_lt (Real.exp_pos _))
      linarith
    calc
      Real.exp M₀ ≤ Real.exp (Real.log (V s)) := Real.exp_le_exp.mpr hlog_ge
      _ = V s := Real.exp_log (hV_pos_ico s ⟨le_of_lt hs.1, hs.2⟩)
  have hs₀_nhds : (nhdsWithin s₀ (Set.Ioo 0 s₀)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hs₀_pos)]
    exact ⟨le_of_lt hs₀_pos, le_rfl⟩
  have htend : Filter.Tendsto V (nhdsWithin s₀ (Set.Ioo 0 s₀)) (nhds (V s₀)) :=
    (hV s₀ hs₀_mem.1).continuousAt.continuousWithinAt
  have hVs₀_ge : Real.exp M₀ ≤ V s₀ :=
    ge_of_tendsto htend (eventually_nhdsWithin_of_forall hV_lower)
  have hVs₀_le : V s₀ ≤ 0 := hs₀_mem.2
  linarith [Real.exp_pos M₀, hVs₀_le]

/-- Exponential representation and strict positivity of Gompertz tumor volume trajectories:
`V(t) = V(0) * exp (∫_0^t r(s) ds) > 0` for `0 ≤ t`, where `r(s)` is the instantaneous net growth
rate. -/
theorem gompertzTumorVolume_eq_mul_exp {rho K betaC alphaR betaR t : ℝ}
    {V C d eps : ℝ → ℝ}
    (ht : 0 ≤ t) (hK : 0 < K) (hV₀ : 0 < V 0)
    (hC : ContinuousOn C (Set.Icc 0 t))
    (hd : ContinuousOn d (Set.Icc 0 t))
    (heps : ContinuousOn eps (Set.Icc 0 t))
    (hV : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt V (tumorVolumeDeriv rho K betaC alphaR betaR (eps s) (V s) (C s) (d s)) s) :
    V t = V 0 * Real.exp (∫ s in (0 : ℝ)..t,
        (rho * Real.log (K / V s) - betaC * C s - (alphaR * d s + betaR * d s ^ 2) + eps s)) ∧
      0 < V t := by
  have hV_pos := gompertzTumorVolume_pos_on hK hV₀ hC hd heps hV
  have hV_cont : ContinuousOn V (Set.Icc 0 t) :=
    fun s hs ↦ (hV s hs).continuousAt.continuousWithinAt
  let r : ℝ → ℝ := fun s ↦
    rho * Real.log (K / V s) - betaC * C s - (alphaR * d s + betaR * d s ^ 2) + eps s
  have hr_cont : ContinuousOn r (Set.Icc 0 t) := by
    have hlog : ContinuousOn (fun s ↦ Real.log (K / V s)) (Set.Icc 0 t) :=
      (continuousOn_const.div hV_cont (fun s hs ↦ ne_of_gt (hV_pos s hs))).log
        (fun s hs ↦ ne_of_gt (div_pos hK (hV_pos s hs)))
    exact (((continuousOn_const.mul hlog).sub (continuousOn_const.mul hC)).sub
      ((continuousOn_const.mul hd).add (continuousOn_const.mul (hd.pow 2)))).add heps
  have hr_int : IntervalIntegrable r MeasureTheory.volume 0 t :=
    hr_cont.intervalIntegrable_of_Icc ht
  let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, r u
  have hF_cont : ContinuousOn F (Set.Icc 0 t) := by
    have hr_uIcc : MeasureTheory.IntegrableOn r (Set.uIcc 0 t) MeasureTheory.volume := by
      rw [Set.uIcc_of_le ht]
      exact hr_cont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hr_uIcc
    simpa [Set.uIcc_of_le ht] using h
  let u : ℝ → ℝ := fun s ↦ V s * Real.exp (-F s)
  have hu_cont : ContinuousOn u (Set.Icc 0 t) :=
    hV_cont.mul (Real.continuous_exp.comp_continuousOn hF_cont.neg)
  have hu_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u 0 s := by
    intro s hs
    have hs_t : s ∈ Set.Icc 0 t := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le (le_of_lt hs.1), Set.uIcc_of_le ht]
      exact Set.Icc_subset_Icc_right (le_of_lt hs.2)
    have hr_at : ContinuousAt r s := hr_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hsm : StronglyMeasurableAtFilter r (nhds s) MeasureTheory.volume := by
      rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]
      exact hr_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s
    have hF_deriv : HasDerivAt F (r s) s :=
      intervalIntegral.integral_hasDerivAt_right (hr_int.mono_set hsub) hsm hr_at
    have hprod : HasDerivAt (fun x ↦ V x * Real.exp (-F x))
        (tumorVolumeDeriv rho K betaC alphaR betaR (eps s) (V s) (C s) (d s) * Real.exp (-F s) +
          V s * (Real.exp (-F s) * -r s)) s :=
      (hV s hs_t).mul hF_deriv.neg.exp
    have hzero :
        tumorVolumeDeriv rho K betaC alphaR betaR (eps s) (V s) (C s) (d s) * Real.exp (-F s) +
          V s * (Real.exp (-F s) * -r s) = 0 := by
      simp only [tumorVolumeDeriv_apply, r]
      ring
    rw [hzero] at hprod
    exact hprod
  have hu_eq : u t = u 0 := by
    rcases ht.eq_or_lt with rfl | hlt
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope u (fun _ ↦ (0 : ℝ)) hlt hu_cont hu_deriv
      have hsub : u t - u 0 = 0 :=
        (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
      exact sub_eq_zero.mp hsub
  have hVt : V t = V 0 * Real.exp (F t) := by
    have h0 : u 0 = V 0 := by simp [u, F]
    change V t * Real.exp (-F t) = u 0 at hu_eq
    rw [h0] at hu_eq
    calc
      V t = (V t * Real.exp (-F t)) * Real.exp (F t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = V 0 * Real.exp (F t) := by rw [hu_eq]
  exact ⟨hVt, hV_pos t ⟨ht, le_rfl⟩⟩

/-! ### Semi-synthetic sepsis data-generating process (Appendix A.3.2) -/

/-- Untreated outcome model
`\tilde{Y}_t^{j,(i)} = α_s B-spline(t) + α_g g(t) + α_φ φ_Y(ε_t) + η_t`
from Equation `\eqref{eqapp:semi_untreatedOutcomes}`. -/
noncomputable def semiSyntheticUntreatedOutcome
    (alphaS bSplineVal alphaG gpVal alphaPhi rffVal noise : ℝ) : ℝ :=
  alphaS * bSplineVal + alphaG * gpVal + alphaPhi * rffVal + noise

/-- Function-level definitional identity for `semiSyntheticUntreatedOutcome`. -/
theorem semiSyntheticUntreatedOutcome_def :
    semiSyntheticUntreatedOutcome =
      fun alphaS bSplineVal alphaG gpVal alphaPhi rffVal noise ↦
        alphaS * bSplineVal + alphaG * gpVal + alphaPhi * rffVal + noise := by
  rfl

/-- Pointwise evaluation of `semiSyntheticUntreatedOutcome`. -/
@[simp]
theorem semiSyntheticUntreatedOutcome_apply
    (alphaS bSplineVal alphaG gpVal alphaPhi rffVal noise : ℝ) :
    semiSyntheticUntreatedOutcome alphaS bSplineVal alphaG gpVal alphaPhi rffVal noise =
      alphaS * bSplineVal + alphaG * gpVal + alphaPhi * rffVal + noise := by
  rfl

/-- Confounded Bernoulli treatment propensity `P_{A_t^l} = σ(γ_A Ȳ_{t-1} + γ_ε Φ_ε(ε_t) + b_l)`
from Appendix A.3.2. -/
noncomputable def semiSyntheticTreatmentPropensity (gammaA yBar gammaEps phiEps bias : ℝ) : ℝ :=
  logisticSigmoid (gammaA * yBar + gammaEps * phiEps + bias)

/-- Function-level definitional identity for `semiSyntheticTreatmentPropensity`. -/
theorem semiSyntheticTreatmentPropensity_def :
    semiSyntheticTreatmentPropensity = fun gammaA yBar gammaEps phiEps bias ↦
      logisticSigmoid (gammaA * yBar + gammaEps * phiEps + bias) := by
  rfl

/-- Pointwise evaluation of `semiSyntheticTreatmentPropensity`. -/
@[simp]
theorem semiSyntheticTreatmentPropensity_apply (gammaA yBar gammaEps phiEps bias : ℝ) :
    semiSyntheticTreatmentPropensity gammaA yBar gammaEps phiEps bias =
      logisticSigmoid (gammaA * yBar + gammaEps * phiEps + bias) := by
  rfl

/-- Treatment propensity always lies strictly inside `(0, 1)` (positivity / overlap). -/
theorem semiSyntheticTreatmentPropensity_mem_Ioo (gammaA yBar gammaEps phiEps bias : ℝ) :
    semiSyntheticTreatmentPropensity gammaA yBar gammaEps phiEps bias ∈ Set.Ioo 0 1 :=
  logisticSigmoid_mem_Ioo _

/-- Additive treated outcome `Y_t^{j,(i)} = \tilde{Y}_t^{j,(i)} + E_t^j` from Equation `(14)`. -/
noncomputable def semiSyntheticTreatedOutcome (untreated effect : ℝ) : ℝ :=
  untreated + effect

/-- Function-level definitional identity for `semiSyntheticTreatedOutcome`. -/
theorem semiSyntheticTreatedOutcome_def :
    semiSyntheticTreatedOutcome = fun untreated effect ↦ untreated + effect := by
  rfl

/-- Pointwise evaluation of `semiSyntheticTreatedOutcome`. -/
@[simp]
theorem semiSyntheticTreatedOutcome_apply (untreated effect : ℝ) :
    semiSyntheticTreatedOutcome untreated effect = untreated + effect := by
  rfl

/-- Individual causal treatment contrast `Y_t^{j,(i)} - \tilde{Y}_t^{j,(i)} = E_t^j`. -/
theorem semiSyntheticTreatedOutcome_sub_untreated (untreated effect : ℝ) :
    semiSyntheticTreatedOutcome untreated effect - untreated = effect := by
  simp

/-! ### SOFA clinical organ dysfunction score (Appendix A.3.3, Table 5) -/

/-- Respiration SOFA subscore based on `PaO₂ / FiO₂` (mmHg), scored in `{0, 1, 2, 3, 4}`. -/
noncomputable def respirationSofaSubscore (pao2Fio2 : ℝ) : ℕ :=
  if pao2Fio2 < 100 then 4
  else if pao2Fio2 < 200 then 3
  else if pao2Fio2 < 300 then 2
  else if pao2Fio2 < 400 then 1
  else 0

/-- Coagulation SOFA subscore based on platelet count (`10³ / μL`), scored in
`{0, 1, 2, 3, 4}`. -/
noncomputable def coagulationSofaSubscore (platelets : ℝ) : ℕ :=
  if platelets < 20 then 4
  else if platelets < 50 then 3
  else if platelets < 100 then 2
  else if platelets < 150 then 1
  else 0

/-- Liver SOFA subscore based on total bilirubin (mg/dl), scored in `{0, 1, 2, 3, 4}`. -/
noncomputable def liverSofaSubscore (bilirubin : ℝ) : ℕ :=
  if bilirubin > 12 then 4
  else if bilirubin ≥ 6 then 3
  else if bilirubin ≥ 2 then 2
  else if bilirubin ≥ 1.2 then 1
  else 0

/-- Cardiovascular SOFA subscore based on mean arterial pressure `MAP` (mmHg) and vasopressor
infusion rates (`μg/kg/min`), scored in `{0, 1, 2, 3, 4}`. -/
noncomputable def cardiovascularSofaSubscore (map dopam epineph norepin dobutam : ℝ) : ℕ :=
  if dopam > 15 ∨ epineph > 0.1 ∨ norepin > 0.1 then 4
  else if dopam > 5 ∨ epineph > 0 ∨ norepin > 0 then 3
  else if dopam > 0 ∨ dobutam > 0 then 2
  else if map < 70 then 1
  else 0

/-- Central nervous system SOFA subscore based on Glasgow Coma Scale `GCS`, scored in
`{0, 1, 2, 3, 4}`. -/
def cnsSofaSubscore (gcs : ℕ) : ℕ :=
  if gcs < 6 then 4
  else if gcs ≤ 9 then 3
  else if gcs ≤ 12 then 2
  else if gcs ≤ 14 then 1
  else 0

/-- Renal SOFA subscore based on serum creatinine (mg/dl) and daily urine output (ml/day), scored
in `{0, 1, 2, 3, 4}`. -/
noncomputable def renalSofaSubscore (creatinine urineMlDay : ℝ) : ℕ :=
  if creatinine > 5.9 ∨ urineMlDay < 200 then 4
  else if creatinine ≥ 3.5 ∨ urineMlDay < 500 then 3
  else if creatinine ≥ 2.0 then 2
  else if creatinine ≥ 1.2 then 1
  else 0

/-- Total Sequential Organ Failure Assessment (SOFA) clinical score summing the six organ-system
subscores (Table 5). -/
noncomputable def totalSofaScore
    (pao2Fio2 platelets bilirubin map dopam epineph norepin dobutam : ℝ)
    (gcs : ℕ) (creatinine urineMlDay : ℝ) : ℕ :=
  respirationSofaSubscore pao2Fio2 +
    coagulationSofaSubscore platelets +
    liverSofaSubscore bilirubin +
    cardiovascularSofaSubscore map dopam epineph norepin dobutam +
    cnsSofaSubscore gcs +
    renalSofaSubscore creatinine urineMlDay

/-- Function-level definitional identity for `totalSofaScore`. -/
theorem totalSofaScore_def :
    totalSofaScore =
      fun pao2Fio2 platelets bilirubin map dopam epineph norepin dobutam gcs creatinine
          urineMlDay ↦
        respirationSofaSubscore pao2Fio2 +
          coagulationSofaSubscore platelets +
          liverSofaSubscore bilirubin +
          cardiovascularSofaSubscore map dopam epineph norepin dobutam +
          cnsSofaSubscore gcs +
          renalSofaSubscore creatinine urineMlDay := by
  rfl

/-- Pointwise evaluation of `totalSofaScore`. -/
@[simp]
theorem totalSofaScore_apply
    (pao2Fio2 platelets bilirubin map dopam epineph norepin dobutam : ℝ)
    (gcs : ℕ) (creatinine urineMlDay : ℝ) :
    totalSofaScore pao2Fio2 platelets bilirubin map dopam epineph norepin dobutam
        gcs creatinine urineMlDay =
      respirationSofaSubscore pao2Fio2 +
        coagulationSofaSubscore platelets +
        liverSofaSubscore bilirubin +
        cardiovascularSofaSubscore map dopam epineph norepin dobutam +
        cnsSofaSubscore gcs +
        renalSofaSubscore creatinine urineMlDay := by
  rfl

/-- Upper bound `respirationSofaSubscore pao2Fio2 ≤ 4`. -/
theorem respirationSofaSubscore_le (pao2Fio2 : ℝ) : respirationSofaSubscore pao2Fio2 ≤ 4 := by
  unfold respirationSofaSubscore
  split_ifs <;> omega

/-- Upper bound `coagulationSofaSubscore platelets ≤ 4`. -/
theorem coagulationSofaSubscore_le (platelets : ℝ) : coagulationSofaSubscore platelets ≤ 4 := by
  unfold coagulationSofaSubscore
  split_ifs <;> omega

/-- Upper bound `liverSofaSubscore bilirubin ≤ 4`. -/
theorem liverSofaSubscore_le (bilirubin : ℝ) : liverSofaSubscore bilirubin ≤ 4 := by
  unfold liverSofaSubscore
  split_ifs <;> omega

/-- Upper bound `cardiovascularSofaSubscore map dopam epineph norepin dobutam ≤ 4`. -/
theorem cardiovascularSofaSubscore_le (map dopam epineph norepin dobutam : ℝ) :
    cardiovascularSofaSubscore map dopam epineph norepin dobutam ≤ 4 := by
  unfold cardiovascularSofaSubscore
  split_ifs <;> omega

/-- Upper bound `cnsSofaSubscore gcs ≤ 4`. -/
theorem cnsSofaSubscore_le (gcs : ℕ) : cnsSofaSubscore gcs ≤ 4 := by
  unfold cnsSofaSubscore
  split_ifs <;> omega

/-- Upper bound `renalSofaSubscore creatinine urineMlDay ≤ 4`. -/
theorem renalSofaSubscore_le (creatinine urineMlDay : ℝ) :
    renalSofaSubscore creatinine urineMlDay ≤ 4 := by
  unfold renalSofaSubscore
  split_ifs <;> omega

/-- Sharp clinical upper bound `totalSofaScore ≤ 24` across all six organ systems. -/
theorem totalSofaScore_le (pao2Fio2 platelets bilirubin map dopam epineph norepin dobutam : ℝ)
    (gcs : ℕ) (creatinine urineMlDay : ℝ) :
    totalSofaScore pao2Fio2 platelets bilirubin map dopam epineph norepin dobutam
      gcs creatinine urineMlDay ≤ 24 := by
  have h1 := respirationSofaSubscore_le pao2Fio2
  have h2 := coagulationSofaSubscore_le platelets
  have h3 := liverSofaSubscore_le bilirubin
  have h4 := cardiovascularSofaSubscore_le map dopam epineph norepin dobutam
  have h5 := cnsSofaSubscore_le gcs
  have h6 := renalSofaSubscore_le creatinine urineMlDay
  unfold totalSofaScore
  omega

/-- Normal physiological organ function yields total SOFA score `0`. -/
theorem totalSofaScore_normal :
    totalSofaScore 450 200 0.8 80 0 0 0 0 15 0.9 1500 = 0 := by
  unfold totalSofaScore respirationSofaSubscore coagulationSofaSubscore liverSofaSubscore
    cardiovascularSofaSubscore cnsSofaSubscore renalSofaSubscore
  norm_num

/-- Maximal multi-organ dysfunction across all six systems attains the upper bound `24`. -/
theorem totalSofaScore_max :
    totalSofaScore 80 10 15 55 20 0.2 0.2 0 4 6.5 100 = 24 := by
  unfold totalSofaScore respirationSofaSubscore coagulationSofaSubscore liverSofaSubscore
    cardiovascularSofaSubscore cnsSofaSubscore renalSofaSubscore
  norm_num

end Papers.arxiv_2604_26070
