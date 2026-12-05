module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_10632.FiniteElementBasis
public import Papers.arxiv_2603_10632.M1MomentModel
public import Papers.arxiv_2603_10632.PhysicalModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proton Beam Boundary Conditions, Trapezoidal Dose Accumulation, and Reference Solution

Gaussian monoenergetic proton beam inflow boundary conditions, realizable initial conditions at
`E_{\max}`, residual low-energy stopping power `S_0 = E_{\min} / R(E_{\min})`, composite
trapezoidal energy quadrature for nodal and finite element dose calculation, strict positivity
of discrete dose on realizable trajectories, and the method-of-characteristics PDE derivation of
the analytical reference dose solution `D_{\mathrm{ref}}(x)` from the 1D collimated continuous
slowing-down transport equation.

## Main declarations

* Inflow & initial conditions: `gaussian1D`, `gaussian1D_pos`, `beamCollimationDefault`,
  `beamInflowZerothMoment`, `beamInflowState`, `beamInflowState_mem_realizable`,
  `initialFluenceState`, `initialFluenceState_mem_realizable`.
* Discrete dose accumulation: `residualStoppingPower`,
  `residualStoppingPower_eq_mul_stoppingPower`, `residualStoppingPower_pos`,
  `trapezoidalEnergySum`, `discreteNodalDose`, `discreteFEMDose`, `discreteNodalDose_pos`,
  `discreteFEMDose_pos`, `trapezoidalEnergySum_const`.
* Method-of-characteristics PDE & reference dose: `characteristicInflowEnergy`,
  `braggKleemanRange_characteristic`, `analyticalCollimatedFluence`,
  `analyticalCollimatedFluence_zero_left`, `analyticalCollimatedFluence_satisfies_csd_pde`,
  `analyticalRefDose`, `analyticalRefDose_eq_stoppingPower_integral`,
  `dose_integral_analyticalCollimatedFluence_eq_analyticalRefDose`,
  `csd_pde_solution_eq_analyticalRefDose`, `analyticalRefDose_pos`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:dose}`, and `\label{eq:refSol}`,
  lines 678–741 and 765–781 of `arXiv:2603.10632`).
-/

public section

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2603_10632

/-! ### 1. Gaussian Proton Beam Inflow and Initial Conditions -/

/-- Normalized one-dimensional Gaussian density
`(1 / (√(2π) σ)) exp(-(x - μ)^2 / (2 σ^2))`. -/
def gaussian1D (mean sigma x : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * sigma)) * Real.exp (-((x - mean) ^ 2) / (2 * sigma ^ 2))

theorem gaussian1D_def (mean sigma x : ℝ) :
    gaussian1D mean sigma x =
      (1 / (Real.sqrt (2 * Real.pi) * sigma)) *
        Real.exp (-((x - mean) ^ 2) / (2 * sigma ^ 2)) := by rfl

/-- Strict positivity of `gaussian1D` for any `σ > 0`. -/
theorem gaussian1D_pos (mean : ℝ) {sigma : ℝ} (hσ : 0 < sigma) (x : ℝ) :
    0 < gaussian1D mean sigma x := by
  rw [gaussian1D_def]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact mul_pos (one_div_pos.mpr (mul_pos hpi hσ)) (Real.exp_pos _)

/-- Default beam collimation factor `f = 0.9999`. -/
def beamCollimationDefault : ℝ := 0.9999

theorem beamCollimationDefault_def : beamCollimationDefault = 0.9999 := by rfl

theorem abs_beamCollimationDefault_lt_one : |beamCollimationDefault| < 1 := by
  rw [beamCollimationDefault_def]; norm_num

/-- Prescribed inflow zeroth moment `\hat{ψ}^{(0)}(x, E)` of a monoenergetic proton beam with
total fluence `ψ_0`, mean energy `E_0`, energy spread `σ_E`, isocenter `x_0`, and transverse
widths `σ_k` (`k ≥ 1` in `Fin (d + 1)`). -/
def beamInflowZerothMoment {d : ℕ} (ψ₀ E₀ σ_E : ℝ) (x₀ σ_x : Fin (d + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (E : ℝ) : ℝ :=
  ψ₀ * gaussian1D E₀ σ_E E *
    ∏ k ∈ Finset.univ.erase (0 : Fin (d + 1)), gaussian1D (x₀ k) (σ_x k) (x k)

theorem beamInflowZerothMoment_def {d : ℕ} (ψ₀ E₀ σ_E : ℝ) (x₀ σ_x : Fin (d + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (E : ℝ) :
    beamInflowZerothMoment ψ₀ E₀ σ_E x₀ σ_x x E =
      ψ₀ * gaussian1D E₀ σ_E E *
        ∏ k ∈ Finset.univ.erase (0 : Fin (d + 1)), gaussian1D (x₀ k) (σ_x k) (x k) := by rfl

/-- Prescribed inflow $M_1$ boundary state
`(\hat{ψ}^{(0)}(x, E), f_{\mathrm{collim}} \hat{ψ}^{(0)}(x, E) \mathbf{e}_1)`. -/
def beamInflowState {d : ℕ} (fCollim ψ₀ E₀ σ_E : ℝ) (x₀ σ_x : Fin (d + 1) → ℝ)
    (e₁ : EuclideanSpace ℝ (Fin (d + 1))) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (E : ℝ) : M1State (d + 1) :=
  let ψ0 := beamInflowZerothMoment ψ₀ E₀ σ_E x₀ σ_x x E
  (ψ0, (fCollim * ψ0) • e₁)

theorem beamInflowState_def {d : ℕ} (fCollim ψ₀ E₀ σ_E : ℝ) (x₀ σ_x : Fin (d + 1) → ℝ)
    (e₁ : EuclideanSpace ℝ (Fin (d + 1))) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (E : ℝ) :
    beamInflowState fCollim ψ₀ E₀ σ_E x₀ σ_x e₁ x E =
      let ψ0 := beamInflowZerothMoment ψ₀ E₀ σ_E x₀ σ_x x E
      (ψ0, (fCollim * ψ0) • e₁) := by rfl

/-- Realizability of the Gaussian proton beam inflow state `\hat{u}(x, E) ∈ \mathcal{R}_1`
for all `(x, E)` whenever `0 < ψ_0`, `0 < σ_E`, `0 < σ_x k` (`k ≠ 0`), `|fCollim| < 1`, and
`‖e_1‖ ≤ 1`. -/
theorem beamInflowState_mem_realizable {d : ℕ} {fCollim ψ₀ E₀ σ_E : ℝ}
    (hf : |fCollim| < 1) (hψ : 0 < ψ₀) (hσE : 0 < σ_E)
    {x₀ σ_x : Fin (d + 1) → ℝ} (hσx : ∀ k ≠ (0 : Fin (d + 1)), 0 < σ_x k)
    {e₁ : EuclideanSpace ℝ (Fin (d + 1))} (he₁ : ‖e₁‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (E : ℝ) :
    IsRealizable (beamInflowState fCollim ψ₀ E₀ σ_E x₀ σ_x e₁ x E) := by
  rw [beamInflowState_def, isRealizable_iff]
  set ψ0 := beamInflowZerothMoment ψ₀ E₀ σ_E x₀ σ_x x E
  have hψ0_pos : 0 < ψ0 := by
    dsimp [ψ0]; rw [beamInflowZerothMoment_def]
    refine mul_pos (mul_pos hψ (gaussian1D_pos E₀ hσE E)) ?_
    exact Finset.prod_pos fun k hk ↦ gaussian1D_pos (x₀ k) (hσx k (Finset.ne_of_mem_erase hk)) (x k)
  refine ⟨hψ0_pos, ?_⟩
  change ‖(fCollim * ψ0) • e₁‖ < ψ0
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hψ0_pos]
  calc |fCollim| * ψ0 * ‖e₁‖ ≤ |fCollim| * ψ0 * 1 :=
        mul_le_mul_of_nonneg_left he₁ (mul_nonneg (abs_nonneg _) hψ0_pos.le)
    _ = |fCollim| * ψ0 := mul_one _
    _ < 1 * ψ0 := mul_lt_mul_of_pos_right hf hψ0_pos
    _ = ψ0 := one_mul _

/-- Strictly realizable uniform initial condition at `E_{\max}`:
`ψ^{(0)}(E_{\max}) = 10^{-15}` and `\boldsymbol{ψ}^{(1)}(E_{\max}) = 0`. -/
def initialFluenceState (d : ℕ) : M1State d :=
  ((10 : ℝ) ^ (-(15 : ℤ)), 0)

theorem initialFluenceState_def (d : ℕ) :
    initialFluenceState d = ((10 : ℝ) ^ (-(15 : ℤ)), 0) := by rfl

/-- Both `u(E_{\max})` and `(S(E_{\max}) u(E_{\max}))` belong to `\mathcal{R}_1` for any
`0 < S(E_{\max})`. -/
theorem initialFluenceState_mem_realizable (d : ℕ) {S_max : ℝ} (hS : 0 < S_max) :
    IsRealizable (initialFluenceState d) ∧
      IsRealizable (S_max • initialFluenceState d) := by
  have hu : IsRealizable (initialFluenceState d) := by
    rw [initialFluenceState_def, isRealizable_iff]
    constructor <;> norm_num
  exact ⟨hu, isRealizable_smul hS hu⟩

/-! ### 2. Residual Low-Energy Stopping Power and Composite Trapezoidal Dose -/

/-- Residual low-energy stopping power `S_0 = E_{\min} / R(E_{\min})` replacing `S(E)` on
`[0, E_{\min}]` under the local residual energy deposition assumption. -/
def residualStoppingPower (β p E_min : ℝ) : ℝ :=
  E_min / braggKleemanRange β p E_min

theorem residualStoppingPower_def (β p E_min : ℝ) :
    residualStoppingPower β p E_min = E_min / braggKleemanRange β p E_min := by rfl

/-- Exact algebraic relation `S_0 = p S(E_{\min})` for `β ≠ 0`, `p ≠ 0`, and `0 < E_{\min}`. -/
theorem residualStoppingPower_eq_mul_stoppingPower {β p E_min : ℝ} (hβ : β ≠ 0) (hp : p ≠ 0)
    (hE : 0 < E_min) :
    residualStoppingPower β p E_min = p * braggKleemanStoppingPower β p E_min := by
  rw [residualStoppingPower_def, braggKleemanRange_def, braggKleemanStoppingPower_def]
  have h1 : E_min = E_min ^ (1 : ℝ) := (rpow_one E_min).symm
  have hsub : E_min ^ (1 : ℝ) / E_min ^ p = E_min ^ (1 - p) := (rpow_sub hE 1 p).symm
  calc E_min / (β * E_min ^ p) = (1 / β) * (E_min ^ (1 : ℝ) / E_min ^ p) := by
        rw [← h1]; ring
    _ = (1 / β) * E_min ^ (1 - p) := by rw [hsub]
    _ = p * ((1 / (β * p)) * E_min ^ (1 - p)) := by field_simp [hβ, hp]

/-- Strict positivity `S_0 > 0` for `β > 0` and `E_{\min} > 0`. -/
theorem residualStoppingPower_pos {β p E_min : ℝ} (hβ : 0 < β) (hE : 0 < E_min) :
    0 < residualStoppingPower β p E_min := by
  rw [residualStoppingPower_def]
  exact div_pos hE (braggKleemanRange_pos hβ hE)

/-- Composite trapezoidal rule approximation to `\int_{E_{\min}}^{E_{\max}} (S ψ^{(0)})_i dE`
over an energy grid `E_{\min} = E^0 < E^1 < \cdots < E^N = E_{\max}`. -/
def trapezoidalEnergySum {N : ℕ} (E Sψ0 : Fin (N + 1) → ℝ) : ℝ :=
  ∑ n : Fin N, ((Sψ0 n.castSucc + Sψ0 n.succ) / 2) * (E n.succ - E n.castSucc)

theorem trapezoidalEnergySum_def {N : ℕ} (E Sψ0 : Fin (N + 1) → ℝ) :
    trapezoidalEnergySum E Sψ0 =
      ∑ n : Fin N, ((Sψ0 n.castSucc + Sψ0 n.succ) / 2) * (E n.succ - E n.castSucc) := by rfl

/-- Exactness of `trapezoidalEnergySum` on constant integrands `Sψ0 ≡ c`: the sum telescopes
to `c * (E_{\max} - E_{\min})`. -/
theorem trapezoidalEnergySum_const {N : ℕ} (E : Fin (N + 1) → ℝ) (c : ℝ) :
    trapezoidalEnergySum E (fun _ ↦ c) = c * (E (Fin.last N) - E 0) := by
  rw [trapezoidalEnergySum_def]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [ih (fun k : Fin (N + 1) ↦ E k.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Discrete nodal dose `D_i = \frac{1}{\rho_i}(S_0 ψ_i^{(0),0} E_{\min} +
\sum_{n=0}^{N-1} \frac{(S ψ^{(0)})_i^n + (S ψ^{(0)})_i^{n+1}}{2}(E^{n+1} - E^n))`
with `ψ_i^{(0),0} = (S ψ^{(0)})_i^0 / S_i(E_{\min})`. -/
def discreteNodalDose {N : ℕ} (ρ_i S₀ S_min : ℝ) (E Sψ0 : Fin (N + 1) → ℝ) : ℝ :=
  (1 / ρ_i) * (S₀ * (Sψ0 0 / S_min) * E 0 + trapezoidalEnergySum E Sψ0)

theorem discreteNodalDose_def {N : ℕ} (ρ_i S₀ S_min : ℝ) (E Sψ0 : Fin (N + 1) → ℝ) :
    discreteNodalDose ρ_i S₀ S_min E Sψ0 =
      (1 / ρ_i) * (S₀ * (Sψ0 0 / S_min) * E 0 + trapezoidalEnergySum E Sψ0) := by rfl

/-- Continuous finite element dose reconstruction `D_h(x) = \sum_{i=1}^{N_h} D_i φ_i(x)`. -/
def discreteFEMDose {d N_h : ℕ} (D_node : Fin N_h → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N_h, D_node i * φ i x

theorem discreteFEMDose_def {d N_h : ℕ} (D_node : Fin N_h → ℝ)
    (φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    discreteFEMDose D_node φ x = ∑ i : Fin N_h, D_node i * φ i x := by rfl

/-- Strict positivity of the discrete nodal dose `D_i > 0` on any realizable energy trajectory
(`0 < Sψ0 n`) over an increasing energy grid `0 < E 0 < E 1 < \cdots < E N`. -/
theorem discreteNodalDose_pos {N : ℕ} {ρ_i S₀ S_min : ℝ} (hρ : 0 < ρ_i) (hS₀ : 0 < S₀)
    (hSmin : 0 < S_min) {E : Fin (N + 1) → ℝ} (hE_mono : StrictMono E) (hE0 : 0 < E 0)
    {Sψ0 : Fin (N + 1) → ℝ} (hSψ : ∀ n, 0 < Sψ0 n) :
    0 < discreteNodalDose ρ_i S₀ S_min E Sψ0 := by
  rw [discreteNodalDose_def, trapezoidalEnergySum_def]
  have hres_pos : 0 < S₀ * (Sψ0 0 / S_min) * E 0 :=
    mul_pos (mul_pos hS₀ (div_pos (hSψ 0) hSmin)) hE0
  have htrap_nn : 0 ≤ ∑ n : Fin N,
      ((Sψ0 n.castSucc + Sψ0 n.succ) / 2) * (E n.succ - E n.castSucc) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (by linarith [hSψ n.castSucc, hSψ n.succ])
      (sub_nonneg.mpr (hE_mono n.castSucc_lt_succ).le)
  exact mul_pos (one_div_pos.mpr hρ) (by linarith)

/-- Strict positivity of the continuous finite element dose `D_h(x) > 0` at every spatial point
`x ∈ D` whenever all nodal doses `D_i` are strictly positive. -/
theorem discreteFEMDose_pos {d N_h : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin N_h → EuclideanSpace ℝ (Fin d)} {φ : Fin N_h → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin N_h → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsConformingLagrangeBasis D nodes φ gradφ]
    {D_node : Fin N_h → ℝ} (hD : ∀ i, 0 < D_node i)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    0 < discreteFEMDose D_node φ x := by
  have hB : IsConformingLagrangeBasis D nodes φ gradφ := inferInstance
  rw [discreteFEMDose_def]
  have hex : ∃ i₀ : Fin N_h, 0 < φ i₀ x := by
    by_contra hnot
    push Not at hnot
    have hle0 : ∑ i : Fin N_h, φ i x ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnot i
    rw [hB.partition_of_unity x hx] at hle0
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hD i).le (hB.basis_nonneg i x hx))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hD i₀) hi₀⟩

/-! ### 3. Analytical Characteristic Reference Dose Solution (Section 4.1) -/

/-- Characteristic entrance energy `E_{\mathrm{in}}(x, E) = (E^p + x / β)^{1/p}` obtained by
inverting the Bragg--Kleeman range law `R(E_{\mathrm{in}}) = R(E) + x`. -/
def characteristicInflowEnergy (β p x E : ℝ) : ℝ :=
  (E ^ p + x / β) ^ (1 / p)

theorem characteristicInflowEnergy_def (β p x E : ℝ) :
    characteristicInflowEnergy β p x E = (E ^ p + x / β) ^ (1 / p) := by rfl

/-- Exact range-addition identity `R(E_{\mathrm{in}}(x, E)) = R(E) + x` along characteristics
for `0 < β`, `p ≠ 0`, `0 ≤ x`, and `0 ≤ E`. -/
theorem braggKleemanRange_characteristic {β p x E : ℝ} (hβ : 0 < β) (hp : p ≠ 0)
    (hx : 0 ≤ x) (hE : 0 ≤ E) :
    braggKleemanRange β p (characteristicInflowEnergy β p x E) =
      braggKleemanRange β p E + x := by
  rw [braggKleemanRange_def, braggKleemanRange_def, characteristicInflowEnergy_def]
  have hnn : 0 ≤ E ^ p + x / β := add_nonneg (rpow_nonneg hE p) (div_nonneg hx hβ.le)
  rw [← rpow_mul hnn, one_div_mul_cancel hp, rpow_one]
  field_simp [hβ.ne']

/-- Entrance energy identity at the inflow boundary `x = 0`: `E_{\mathrm{in}}(0, E) = E` for
`0 < p` and `0 ≤ E`. -/
theorem characteristicInflowEnergy_zero_left (β : ℝ) {p E : ℝ} (hp : 0 < p) (hE : 0 ≤ E) :
    characteristicInflowEnergy β p 0 E = E := by
  rw [characteristicInflowEnergy_def, zero_div, add_zero, ← rpow_mul hE,
    mul_one_div_cancel hp.ne', rpow_one]

/-- Strict positivity `E_{\mathrm{in}}(x, E) > 0` for `0 < β`, `0 ≤ x`, and `0 < E`. -/
theorem characteristicInflowEnergy_pos {β p x E : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) (hE : 0 < E) :
    0 < characteristicInflowEnergy β p x E := by
  rw [characteristicInflowEnergy_def]
  exact rpow_pos_of_pos (add_pos_of_pos_of_nonneg (rpow_pos_of_pos hE p) (div_nonneg hx hβ.le)) _

/-- Spatial derivative along characteristics:
`\partial_x E_{\mathrm{in}}(x, E) = S(E_{\mathrm{in}}(x, E))` for `0 < β`, `0 < p`, `0 ≤ x`,
and `0 < E`. -/
theorem hasDerivAt_characteristicInflowEnergy_x {β p x E : ℝ} (hβ : 0 < β) (hp : 0 < p)
    (hx : 0 ≤ x) (hE : 0 < E) :
    HasDerivAt (fun x' : ℝ ↦ characteristicInflowEnergy β p x' E)
      (braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E)) x := by
  have hbase : 0 < E ^ p + x / β :=
    add_pos_of_pos_of_nonneg (rpow_pos_of_pos hE p) (div_nonneg hx hβ.le)
  have hd_in : HasDerivAt (fun x' : ℝ ↦ E ^ p + x' / β) (1 / β) x := by
    simpa using ((hasDerivAt_id x).div_const β).const_add (E ^ p)
  have hd_out : HasDerivAt (fun u : ℝ ↦ u ^ (1 / p))
      ((1 / p) * (E ^ p + x / β) ^ (1 / p - 1)) (E ^ p + x / β) :=
    Real.hasDerivAt_rpow_const (Or.inl hbase.ne')
  have hd := hd_out.comp x hd_in
  rw [show (fun u : ℝ ↦ u ^ (1 / p)) ∘ (fun x' : ℝ ↦ E ^ p + x' / β) =
      fun x' : ℝ ↦ characteristicInflowEnergy β p x' E from rfl] at hd
  refine hd.congr_deriv ?_
  rw [braggKleemanStoppingPower_def, characteristicInflowEnergy_def, ← rpow_mul hbase.le]
  have hexp : 1 / p * (1 - p) = 1 / p - 1 := by field_simp [hp.ne']
  rw [hexp]; ring

/-- Energy derivative along characteristics:
`\partial_E E_{\mathrm{in}}(x, E) = S(E_{\mathrm{in}}(x, E)) / S(E)` for `0 < β`, `0 < p`,
`0 ≤ x`, and `0 < E`. -/
theorem hasDerivAt_characteristicInflowEnergy_E {β p x E : ℝ} (hβ : 0 < β) (hp : 0 < p)
    (hx : 0 ≤ x) (hE : 0 < E) :
    HasDerivAt (characteristicInflowEnergy β p x)
      (braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E) /
        braggKleemanStoppingPower β p E) E := by
  have hbase : 0 < E ^ p + x / β :=
    add_pos_of_pos_of_nonneg (rpow_pos_of_pos hE p) (div_nonneg hx hβ.le)
  have hd_in : HasDerivAt (fun e : ℝ ↦ e ^ p + x / β) (p * E ^ (p - 1)) E :=
    (Real.hasDerivAt_rpow_const (Or.inl hE.ne')).add_const (x / β)
  have hd_out : HasDerivAt (fun u : ℝ ↦ u ^ (1 / p))
      ((1 / p) * (E ^ p + x / β) ^ (1 / p - 1)) (E ^ p + x / β) :=
    Real.hasDerivAt_rpow_const (Or.inl hbase.ne')
  have hd := hd_out.comp E hd_in
  rw [show (fun u : ℝ ↦ u ^ (1 / p)) ∘ (fun e : ℝ ↦ e ^ p + x / β) =
      characteristicInflowEnergy β p x from rfl] at hd
  refine hd.congr_deriv ?_
  have hSE_ne : braggKleemanStoppingPower β p E ≠ 0 :=
    (braggKleemanStoppingPower_pos hβ hp hE).ne'
  rw [eq_div_iff hSE_ne, braggKleemanStoppingPower_def, braggKleemanStoppingPower_def,
    characteristicInflowEnergy_def, ← rpow_mul hbase.le]
  have hexp : 1 / p * (1 - p) = 1 / p - 1 := by field_simp [hp.ne']
  rw [hexp]
  have hpow : E ^ (p - 1) * E ^ (1 - p) = 1 := by
    rw [← rpow_add hE]
    have hz : p - 1 + (1 - p) = 0 := by ring
    rw [hz, rpow_zero]
  calc 1 / p * (E ^ p + x / β) ^ (1 / p - 1) * (p * E ^ (p - 1)) *
          (1 / (β * p) * E ^ (1 - p))
      = (1 / p * p) * (1 / (β * p)) * (E ^ p + x / β) ^ (1 / p - 1) *
          (E ^ (p - 1) * E ^ (1 - p)) := by ring
    _ = 1 / (β * p) * (E ^ p + x / β) ^ (1 / p - 1) := by
          rw [one_div_mul_cancel hp.ne', hpow]; ring

/-- Analytical collimated fluence `\psi(x, E) = (S(E_{\mathrm{in}}(x, E)) / S(E))
g(E_{\mathrm{in}}(x, E))` solving the 1D continuous slowing-down transport equation
`\partial_x \psi(x, E) - \partial_E (S(E) \psi(x, E)) = 0` with inflow `\psi(0, E) = g(E)`. -/
def analyticalCollimatedFluence (β p : ℝ) (g : ℝ → ℝ) (x E : ℝ) : ℝ :=
  (braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E) /
    braggKleemanStoppingPower β p E) * g (characteristicInflowEnergy β p x E)

theorem analyticalCollimatedFluence_def (β p : ℝ) (g : ℝ → ℝ) (x E : ℝ) :
    analyticalCollimatedFluence β p g x E =
      (braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E) /
        braggKleemanStoppingPower β p E) * g (characteristicInflowEnergy β p x E) := by rfl

/-- Exact inflow boundary condition `\psi(0, E) = g(E)` at `x = 0` for `0 < E`. -/
theorem analyticalCollimatedFluence_zero_left {β p : ℝ} (hβ : 0 < β) (hp : 0 < p)
    (g : ℝ → ℝ) {E : ℝ} (hE : 0 < E) :
    analyticalCollimatedFluence β p g 0 E = g E := by
  rw [analyticalCollimatedFluence_def, characteristicInflowEnergy_zero_left β hp hE.le,
    div_self (braggKleemanStoppingPower_pos hβ hp hE).ne', one_mul]

/-- Stopping-power flux conservation along characteristics: for `0 < E`,
`S(E) \psi(x, E) = S(E_{\mathrm{in}}(x, E)) g(E_{\mathrm{in}}(x, E))`. -/
theorem stoppingPower_mul_analyticalCollimatedFluence {β p : ℝ} (hβ : 0 < β) (hp : 0 < p)
    (g : ℝ → ℝ) (x : ℝ) {E : ℝ} (hE : 0 < E) :
    braggKleemanStoppingPower β p E * analyticalCollimatedFluence β p g x E =
      braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E) *
        g (characteristicInflowEnergy β p x E) := by
  rw [analyticalCollimatedFluence_def, ← mul_assoc,
    mul_div_cancel₀ _ (braggKleemanStoppingPower_pos hβ hp hE).ne']

/-- Forward PDE verification for `analyticalCollimatedFluence`: for any inflow `g` differentiable
at `E_{\mathrm{in}}(x, E)` (`0 < β`, `0 < p`, `0 ≤ x`, `0 < E`), `\psi(x, E)` is differentiable
in `x`, `S(E) \psi(x, E)` is differentiable in `E`, and `\psi` satisfies the 1D collimated
continuous slowing-down transport PDE `\partial_x \psi(x, E) - \partial_E (S(E) \psi(x, E)) = 0`. -/
theorem analyticalCollimatedFluence_satisfies_csd_pde {β p x E : ℝ} (hβ : 0 < β) (hp : 0 < p)
    (hx : 0 ≤ x) (hE : 0 < E) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g (characteristicInflowEnergy β p x E)) :
    DifferentiableAt ℝ (fun x' ↦ analyticalCollimatedFluence β p g x' E) x ∧
      DifferentiableAt ℝ
        (fun e ↦ braggKleemanStoppingPower β p e * analyticalCollimatedFluence β p g x e) E ∧
      deriv (fun x' ↦ analyticalCollimatedFluence β p g x' E) x -
        deriv (fun e ↦ braggKleemanStoppingPower β p e * analyticalCollimatedFluence β p g x e) E =
        0 := by
  set u₀ := characteristicInflowEnergy β p x E
  have hu₀ : 0 < u₀ := characteristicInflowEnergy_pos hβ hx hE
  have hS_deriv : HasDerivAt (braggKleemanStoppingPower β p)
      ((1 / (β * p)) * ((1 - p) * u₀ ^ (1 - p - 1))) u₀ := by
    rw [show braggKleemanStoppingPower β p = fun y ↦ (1 / (β * p)) * y ^ (1 - p) from
      funext (braggKleemanStoppingPower_def β p)]
    exact (Real.hasDerivAt_rpow_const (Or.inl hu₀.ne')).const_mul (1 / (β * p))
  set H : ℝ → ℝ := fun u ↦ braggKleemanStoppingPower β p u * g u
  have hH := hS_deriv.mul hg.hasDerivAt
  set H' := (1 / (β * p)) * ((1 - p) * u₀ ^ (1 - p - 1)) * g u₀ +
    braggKleemanStoppingPower β p u₀ * deriv g u₀
  have hH' : HasDerivAt H H' u₀ := hH
  have hd_x : HasDerivAt (fun x' ↦ analyticalCollimatedFluence β p g x' E)
      ((1 / braggKleemanStoppingPower β p E) *
        (H' * braggKleemanStoppingPower β p u₀)) x := by
    have hcomp := (hH'.comp x (hasDerivAt_characteristicInflowEnergy_x hβ hp hx hE)).const_mul
      (1 / braggKleemanStoppingPower β p E)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_)
    dsimp [H, analyticalCollimatedFluence]; ring
  have hd_E : HasDerivAt
      (fun e ↦ braggKleemanStoppingPower β p e * analyticalCollimatedFluence β p g x e)
      (H' * (braggKleemanStoppingPower β p u₀ / braggKleemanStoppingPower β p E)) E := by
    have hcomp := hH'.comp E (hasDerivAt_characteristicInflowEnergy_E hβ hp hx hE)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hE] with e he
    exact stoppingPower_mul_analyticalCollimatedFluence hβ hp g x he
  refine ⟨hd_x.differentiableAt, hd_E.differentiableAt, ?_⟩
  rw [hd_x.deriv, hd_E.deriv]; ring

/-- Analytical reference dose `D_{\mathrm{ref}}(x) = \frac{1}{\beta p \rho}
\int_0^{E_{\max}} (E^p + x / \beta)^{(1 - p) / p} g((E^p + x / \beta)^{1 / p}) dE`
derived from the 1D collimated continuous slowing-down transport equation. -/
def analyticalRefDose (β p ρ E_max : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (β * p * ρ)) *
    ∫ E in (0 : ℝ)..E_max,
      (E ^ p + x / β) ^ ((1 - p) / p) * g (characteristicInflowEnergy β p x E)

theorem analyticalRefDose_def (β p ρ E_max : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    analyticalRefDose β p ρ E_max g x =
      (1 / (β * p * ρ)) *
        ∫ E in (0 : ℝ)..E_max,
          (E ^ p + x / β) ^ ((1 - p) / p) * g (characteristicInflowEnergy β p x E) := by rfl

/-- Exact characteristic stopping-power representation of the analytical reference dose:
`D_{\mathrm{ref}}(x) = \frac{1}{\rho} \int_0^{E_{\max}} S(E_{\mathrm{in}}(x, E))
g(E_{\mathrm{in}}(x, E)) dE` whenever `0 < β`, `p ≠ 0`, `ρ ≠ 0`, `0 ≤ x`, and `0 ≤ E_{\max}`. -/
theorem analyticalRefDose_eq_stoppingPower_integral {β p ρ E_max : ℝ} (hβ : 0 < β) (hp : p ≠ 0)
    (hρ : ρ ≠ 0) {x : ℝ} (hx : 0 ≤ x) (hEmax : 0 ≤ E_max) (g : ℝ → ℝ) :
    analyticalRefDose β p ρ E_max g x =
      (1 / ρ) *
        ∫ E in (0 : ℝ)..E_max,
          braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E) *
            g (characteristicInflowEnergy β p x E) := by
  rw [analyticalRefDose_def]
  have hcongr :
      (∫ E in (0 : ℝ)..E_max,
        (E ^ p + x / β) ^ ((1 - p) / p) * g (characteristicInflowEnergy β p x E)) =
      (β * p) *
        ∫ E in (0 : ℝ)..E_max,
          braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E) *
            g (characteristicInflowEnergy β p x E) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun E hE ↦ ?_
    rw [Set.uIcc_of_le hEmax] at hE
    have hbase : 0 ≤ E ^ p + x / β := add_nonneg (rpow_nonneg hE.1 p) (div_nonneg hx hβ.le)
    rw [braggKleemanStoppingPower_def, characteristicInflowEnergy_def, ← rpow_mul hbase,
      one_div_mul_eq_div]
    field_simp [hβ.ne', hp]
  rw [hcongr]
  field_simp [hβ.ne', hp, hρ]

/-- Exact dose integral identity connecting `analyticalCollimatedFluence` to Eq. (51):
`\frac{1}{\rho} \int_0^{E_{\max}} S(E) \psi(x, E) dE = D_{\mathrm{ref}}(x)`. -/
theorem dose_integral_analyticalCollimatedFluence_eq_analyticalRefDose
    {β p ρ E_max : ℝ} (hβ : 0 < β) (hp : 0 < p) (hρ : ρ ≠ 0)
    {x : ℝ} (hx : 0 ≤ x) (hEmax : 0 ≤ E_max) (g : ℝ → ℝ) :
    (1 / ρ) *
      (∫ E in (0 : ℝ)..E_max,
        braggKleemanStoppingPower β p E * analyticalCollimatedFluence β p g x E) =
      analyticalRefDose β p ρ E_max g x := by
  rcases eq_or_lt_of_le hEmax with rfl | hEpos
  · simp [analyticalRefDose_def]
  · rw [analyticalRefDose_eq_stoppingPower_integral hβ hp.ne' hρ hx hEmax g]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with E hE
    rw [Set.uIoc_of_le hEmax] at hE
    exact stoppingPower_mul_analyticalCollimatedFluence hβ hp g x hE.1

/-- Method-of-characteristics uniqueness and PDE-to-dose derivation of Eq. (51): any classical
solution `\psi(x, E)` of the 1D collimated continuous slowing-down transport PDE
`\partial_x \psi(x, E) - \partial_E (S(E) \psi(x, E)) = 0` (`x ≥ 0`, `E > 0`) with joint
differentiability of `(x, E) ↦ S(E) \psi(x, E)` on `{x ≥ 0, E > 0}` and inflow boundary condition
`\psi(0, E) = g(E)` (`E > 0`) is uniquely given by `analyticalCollimatedFluence β p g x E`, and its
absorbed dose `\frac{1}{\rho} \int_0^{E_{\max}} S(E) \psi(x, E) dE` equals Eq. (51)
(`analyticalRefDose β p ρ E_max g x`). -/
theorem csd_pde_solution_eq_analyticalRefDose {β p ρ E_max : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hρ : ρ ≠ 0) (hEmax : 0 ≤ E_max)
    {ψ : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hQ_diff : ∀ x' ≥ 0, ∀ e > 0,
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ braggKleemanStoppingPower β p q.2 * ψ q.1 q.2) (x', e))
    (hpde : ∀ x' ≥ 0, ∀ e > 0,
      deriv (fun s ↦ ψ s e) x' -
        deriv (fun s ↦ braggKleemanStoppingPower β p s * ψ x' s) e = 0)
    (hbc : ∀ e > 0, ψ 0 e = g e) :
    (∀ x ≥ 0, ∀ E > 0, ψ x E = analyticalCollimatedFluence β p g x E) ∧
      (∀ x ≥ 0,
        (1 / ρ) * (∫ E in (0 : ℝ)..E_max, braggKleemanStoppingPower β p E * ψ x E) =
          analyticalRefDose β p ρ E_max g x) := by
  have hsol : ∀ x ≥ 0, ∀ E > 0, ψ x E = analyticalCollimatedFluence β p g x E := by
    intro x hx E hE
    let ℰ : ℝ → ℝ := fun ξ ↦ characteristicInflowEnergy β p (x - ξ) E
    let Q : ℝ × ℝ → ℝ := fun q ↦ braggKleemanStoppingPower β p q.2 * ψ q.1 q.2
    let q : ℝ → ℝ := fun ξ ↦ Q (ξ, ℰ ξ)
    have hq_deriv : ∀ ξ ∈ Set.Icc (0 : ℝ) x, HasDerivAt q 0 ξ := fun ξ hξ ↦ by
      have hsub : 0 ≤ x - ξ := sub_nonneg.mpr hξ.2
      have hℰ_pos : 0 < ℰ ξ := characteristicInflowEnergy_pos hβ hsub hE
      have hS_pos : 0 < braggKleemanStoppingPower β p (ℰ ξ) :=
        braggKleemanStoppingPower_pos hβ hp hℰ_pos
      have hd_ℰ : HasDerivAt ℰ (-braggKleemanStoppingPower β p (ℰ ξ)) ξ := by
        have hc := ((hasDerivAt_characteristicInflowEnergy_x hβ hp hsub hE).scomp ξ
          ((hasDerivAt_id ξ).const_sub x))
        refine hc.congr_deriv ?_
        simp [ℰ]
      have hF := (hQ_diff ξ hξ.1 (ℰ ξ) hℰ_pos).hasFDerivAt
      set L := fderiv ℝ Q (ξ, ℰ ξ)
      have hd1 : HasDerivAt (fun s ↦ braggKleemanStoppingPower β p (ℰ ξ) * ψ s (ℰ ξ))
          (L (1, 0)) ξ :=
        (hF.comp_hasDerivAt ξ
          (HasDerivAt.prodMk (hasDerivAt_id ξ) (hasDerivAt_const ξ (ℰ ξ)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ rfl)
      have hd1_ψ : HasDerivAt (fun s ↦ ψ s (ℰ ξ))
          ((1 / braggKleemanStoppingPower β p (ℰ ξ)) * L (1, 0)) ξ :=
        (hd1.const_mul (1 / braggKleemanStoppingPower β p (ℰ ξ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by
            dsimp; rw [← mul_assoc, one_div_mul_cancel hS_pos.ne', one_mul])
      have hL1 : L (1, 0) = braggKleemanStoppingPower β p (ℰ ξ) *
          deriv (fun s ↦ ψ s (ℰ ξ)) ξ := by
        rw [hd1_ψ.deriv, ← mul_assoc, mul_one_div_cancel hS_pos.ne', one_mul]
      have hd2 : HasDerivAt (fun s ↦ braggKleemanStoppingPower β p s * ψ ξ s)
          (L (0, 1)) (ℰ ξ) :=
        (hF.comp_hasDerivAt (ℰ ξ)
          (HasDerivAt.prodMk (hasDerivAt_const (ℰ ξ) ξ)
            (hasDerivAt_id (ℰ ξ)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ rfl)
      have hL2 : L (0, 1) =
          deriv (fun s ↦ braggKleemanStoppingPower β p s * ψ ξ s) (ℰ ξ) := hd2.deriv.symm
      have hd_q : HasDerivAt q (L (1, -braggKleemanStoppingPower β p (ℰ ξ))) ξ :=
        (hF.comp_hasDerivAt ξ (HasDerivAt.prodMk (hasDerivAt_id ξ) hd_ℰ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ rfl)
      refine hd_q.congr_deriv ?_
      have hlin : (1, -braggKleemanStoppingPower β p (ℰ ξ)) =
          ((1 : ℝ), (0 : ℝ)) - braggKleemanStoppingPower β p (ℰ ξ) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hlin, map_sub, map_smul, smul_eq_mul, hL1, hL2, ← mul_sub,
        hpde ξ hξ.1 (ℰ ξ) hℰ_pos, mul_zero]
    have hq_eq : q x = q 0 := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rfl
      · have hcont : ContinuousOn q (Set.Icc 0 x) :=
          fun ξ hξ ↦ (hq_deriv ξ hξ).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ q (Set.Ioo 0 x) := fun ξ hξ ↦
          (hq_deriv ξ (Set.Ioo_subset_Icc_self hξ)).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope q hx_pos hcont hdiff
        rw [(hq_deriv c (Set.Ioo_subset_Icc_self hc)).deriv, sub_zero,
          eq_div_iff hx_pos.ne', zero_mul] at hslope
        linarith
    have hqx : q x = braggKleemanStoppingPower β p E * ψ x E := by
      dsimp [q, Q, ℰ]
      rw [sub_self, characteristicInflowEnergy_zero_left β hp hE.le]
    have hq0 : q 0 = braggKleemanStoppingPower β p (characteristicInflowEnergy β p x E) *
        g (characteristicInflowEnergy β p x E) := by
      dsimp [q, Q, ℰ]
      rw [sub_zero, hbc _ (characteristicInflowEnergy_pos hβ hx hE)]
    rw [hqx, hq0] at hq_eq
    have hSE_ne : braggKleemanStoppingPower β p E ≠ 0 :=
      (braggKleemanStoppingPower_pos hβ hp hE).ne'
    rw [analyticalCollimatedFluence_def, div_mul_eq_mul_div, eq_div_iff hSE_ne]
    linarith
  refine ⟨hsol, fun x hx ↦ ?_⟩
  rw [← dose_integral_analyticalCollimatedFluence_eq_analyticalRefDose hβ hp hρ hx hEmax g]
  rcases eq_or_lt_of_le hEmax with rfl | hEpos
  · simp
  · congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with E hE
    rw [Set.uIoc_of_le hEmax] at hE
    rw [hsol x hx E hE.1]

/-- Strict positivity of the analytical reference dose `D_{\mathrm{ref}}(x) > 0` for any
continuous strictly positive inflow spectrum `g` on `[0, E_{\max}]` with `0 < E_{\max}`, `0 ≤ x`,
and Bragg--Kleeman exponent `1 ≤ p < 2`. -/
theorem analyticalRefDose_pos {β p ρ E_max : ℝ} (hβ : 0 < β) (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hρ : 0 < ρ) (hEmax : 0 < E_max) {x : ℝ} (hx : 0 ≤ x) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ E, 0 < g E) :
    0 < analyticalRefDose β p ρ E_max g x := by
  have hp : 0 < p := by linarith
  rw [analyticalRefDose_def]
  set f : ℝ → ℝ := fun E ↦
    (E ^ p + x / β) ^ ((1 - p) / p) * g (characteristicInflowEnergy β p x E)
  have hf_nonneg : ∀ E ∈ Set.Icc (0 : ℝ) E_max, 0 ≤ f E := fun E hE ↦ by
    dsimp [f]
    have hbase : 0 ≤ E ^ p + x / β := add_nonneg (rpow_nonneg hE.1 p) (div_nonneg hx hβ.le)
    exact mul_nonneg (rpow_nonneg hbase _) (hg_pos _).le
  have hf_cont_pos : ContinuousOn f (Set.Ioc 0 E_max) := by
    have hbase_cont : ContinuousOn (fun E : ℝ ↦ E ^ p + x / β) (Set.Ioc 0 E_max) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp.le).add continuous_const).continuousOn
    have hbase_ne : ∀ E ∈ Set.Ioc (0 : ℝ) E_max, E ^ p + x / β ≠ 0 := fun E hE ↦
      (add_pos_of_pos_of_nonneg (rpow_pos_of_pos hE.1 p) (div_nonneg hx hβ.le)).ne'
    have hpow1 : ContinuousOn (fun E : ℝ ↦ (E ^ p + x / β) ^ ((1 - p) / p)) (Set.Ioc 0 E_max) :=
      hbase_cont.rpow_const fun E hE ↦ Or.inl (hbase_ne E hE)
    have hchar : ContinuousOn (characteristicInflowEnergy β p x) (Set.Ioc 0 E_max) :=
      hbase_cont.rpow_const fun E hE ↦ Or.inl (hbase_ne E hE)
    exact hpow1.mul (hg_cont.comp_continuousOn hchar)
  have hf_int : IntervalIntegrable f volume 0 E_max := by
    have h1p : -1 < 1 - p := by linarith
    have hchar_cont : Continuous (characteristicInflowEnergy β p x) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp.le).add continuous_const).rpow_const
        fun E ↦ Or.inr (div_nonneg zero_le_one hp.le)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg_cont.comp hchar_cont).continuousOn
    have hdom : IntervalIntegrable (fun E : ℝ ↦ max M 0 * E ^ (1 - p)) volume 0 E_max :=
      (intervalIntegral.intervalIntegrable_rpow' h1p).const_mul (max M 0)
    refine hdom.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le hEmax.le]
      exact hf_cont_pos.aestronglyMeasurable measurableSet_Ioc
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hEmax.le]
      filter_upwards with E hE
      have hE_Icc : E ∈ Set.Icc (0 : ℝ) E_max := ⟨hE.1.le, hE.2⟩
      rw [Real.norm_of_nonneg (hf_nonneg E hE_Icc)]
      dsimp [f]
      have hbase_ge : E ^ p ≤ E ^ p + x / β := le_add_of_nonneg_right (div_nonneg hx hβ.le)
      have hexp_le : (1 - p) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
      have hpow_le : (E ^ p + x / β) ^ ((1 - p) / p) ≤ E ^ (1 - p) := by
        calc (E ^ p + x / β) ^ ((1 - p) / p)
            ≤ (E ^ p) ^ ((1 - p) / p) :=
              rpow_le_rpow_of_nonpos (rpow_pos_of_pos hE.1 p) hbase_ge hexp_le
          _ = E ^ (p * ((1 - p) / p)) := (rpow_mul hE.1.le p ((1 - p) / p)).symm
          _ = E ^ (1 - p) := by field_simp [hp.ne']
      have hg_le : g (characteristicInflowEnergy β p x E) ≤ max M 0 := by
        have hb := hM E hE_Icc
        rw [Function.comp_apply, Real.norm_of_nonneg (hg_pos _).le] at hb
        exact hb.trans (le_max_left M 0)
      calc (E ^ p + x / β) ^ ((1 - p) / p) * g (characteristicInflowEnergy β p x E)
          ≤ E ^ (1 - p) * max M 0 :=
            mul_le_mul hpow_le hg_le (hg_pos _).le (rpow_nonneg hE.1.le _)
        _ = max M 0 * E ^ (1 - p) := mul_comm _ _
  have hInt1 : IntervalIntegrable f volume 0 (E_max / 2) :=
    hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hInt2 : IntervalIntegrable f volume (E_max / 2) E_max :=
    hf_int.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
  have hpart1 : 0 ≤ ∫ E in (0 : ℝ)..(E_max / 2), f E :=
    intervalIntegral.integral_nonneg (by linarith) fun E hE ↦ hf_nonneg E ⟨hE.1, by linarith [hE.2]⟩
  have hf_cont2 : ContinuousOn f (Set.Icc (E_max / 2) E_max) :=
    hf_cont_pos.mono fun E hE ↦ ⟨by linarith [hE.1], hE.2⟩
  have hpart2 : 0 < ∫ E in (E_max / 2)..E_max, f E := by
    refine intervalIntegral.integral_pos (by linarith) hf_cont2
      (fun E hE ↦ hf_nonneg E ⟨by linarith [hE.1], hE.2⟩)
      ⟨E_max, ⟨by linarith, le_rfl⟩, ?_⟩
    dsimp [f]
    have hbase_pos : 0 < E_max ^ p + x / β :=
      add_pos_of_pos_of_nonneg (rpow_pos_of_pos hEmax p) (div_nonneg hx hβ.le)
    exact mul_pos (rpow_pos_of_pos hbase_pos _) (hg_pos _)
  have htot_pos : 0 < ∫ E in (0 : ℝ)..E_max, f E := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
    linarith
  exact mul_pos (one_div_pos.mpr (mul_pos (mul_pos hβ hp) hρ)) htot_pos

end Papers.arxiv_2603_10632
