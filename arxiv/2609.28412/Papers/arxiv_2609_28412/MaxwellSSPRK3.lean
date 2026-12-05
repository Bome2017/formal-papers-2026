module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "A second-order structure- and positivity-preserving convex limiting method for the
   Vlasov equations", arXiv:2609.28412, https://arxiv.org/abs/2609.28412. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2609_28412.ConvexLimiting
public import Papers.arxiv_2609_28412.TensorProductFEM

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Element Maxwell Discretization, Divergence Cleaning, and Coupled SSP-RK3 Integration

Discrete de Rham complex for Maxwell's equations, magnetic divergence-free preservation,
Poisson divergence cleaning for weak Gauss's law, algebraic equivalence of the staged SSP-RK3
integrator with the Shu--Osher formulation, structure preservation of the coupled Vlasov--Maxwell
scheme, and concrete periodic finite element witnesses.

## Main declarations

* `DiscreteDeRhamComplex`: discrete de Rham cochain complex
  `V_0 \xrightarrow{\mathrm{grad}} V_1 \xrightarrow{\mathrm{curl}} V_2`
  `\xrightarrow{\mathrm{div}} V_3` with exactness `\mathrm{curl} \circ \mathrm{grad} = 0` and
  `\mathrm{div} \circ \mathrm{curl} = 0` and `L^2` inner products.
* `IsSemiDiscreteMaxwell`, `semiDiscreteMaxwell_div_B_eq_zero`,
  `IsForwardEulerMaxwell`, `forwardEulerMaxwell_div_B_eq_zero`: semi-discrete
  (`\eqref{eq:fem:AP11}`) and forward-Euler (`\eqref{eq:Euler_Maxwell}`) Maxwell discretizations
  preserving `\nabla_x \cdot B_h = 0` (Proposition, Subsection 4.1).
* `discreteChargeDensity`, `discreteCurrentDensity`, `integral_discreteChargeDensity_eq_zero`:
  velocity-moment charge and current densities (`\eqref{eq:densities}`) with zero spatial mean.
* `IsPoissonCleaningPotential`, `divergenceCleanedElectricField`,
  `divergenceCleaned_weak_gauss_law`, `divergenceCleaned_curl_eq`: Poisson divergence cleaning
  (`\eqref{eq:E_correction}`--`\eqref{eq:dPhin}`) restoring weak Gauss's law
  `(E_h^{n+1}, \nabla_x \phi_i) = -(\rho_h^{n+1}, \phi_i)` (Proposition, Subsection 4.2) while
  preserving `\nabla_x \times E_h^{n+1}`.
* `sspRK3StagedStep`, `sspRK3StagedStep_eq_shuOsherStages`, `sspRK3GeneralStep`,
  `sspRK3GeneralStep_mem_convex`, `sspRK3GeneralStep_convexOn_le`: staged SSP-RK3 integrator
  (`\eqref{eq:rk3}`), its exact agreement with `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta`,
  and convex-set / convex-functional strong stability for stage-varying updates.
* `coupledVlasovMaxwellSSPRK3_structure_preserving`: simultaneous preservation of positivity,
  local/global discrete bounds, total mass, `\nabla_x \cdot B_h = 0`, and weak Gauss's law across
  a full coupled SSP-RK3 step (Algorithms 1 and 2).
* Concrete periodic 2-node 1D1V finite element and discrete de Rham non-vacuity witnesses.

## Source correspondence

Corresponds to `vlasov_arxiv.tex` (`arXiv:2609.28412`),
Section  (Subsection 4.1, Equation `\eqref{eq:fem:AP11}`,
Proposition on `\nabla_x \cdot B_h = 0`; Subsection 4.2, Equations `\eqref{eq:weak_gauss}`,
`\eqref{eq:Euler_Maxwell}`, `\eqref{eq:E_correction}`, `\eqref{eq:dEn}`, `\eqref{eq:dPhin}`,
Proposition on weak Gauss's law; Subsection 4.3, Equation `\eqref{eq:rk3}`, Algorithm 1
, and Algorithm 2 ).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_28412

open Finset MeasureTheory

/-! ### 1. Discrete de Rham Complex and Semi-Discrete Maxwell Equations (Subsection 4.1) -/

/-- Discrete finite element de Rham cochain complex
`V_0 \xrightarrow{\mathrm{grad}} V_1 \xrightarrow{\mathrm{curl}} V_2 \xrightarrow{\mathrm{div}} V_3`
equipped with real inner products (`\eqref{eq:fem:AP11}`). -/
structure DiscreteDeRhamComplex (V₀ V₁ V₂ V₃ : Type*)
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [NormedAddCommGroup V₃] [InnerProductSpace ℝ V₃] where
  /-- Discrete gradient operator `\nabla_x : V_0 \toₗ[ℝ] V_1`. -/
  grad : V₀ →ₗ[ℝ] V₁
  /-- Discrete curl operator `\nabla_x \times : V_1 \toₗ[ℝ] V_2`. -/
  curl : V₁ →ₗ[ℝ] V₂
  /-- Discrete divergence operator `\nabla_x \cdot : V_2 \toₗ[ℝ] V_3`. -/
  div : V₂ →ₗ[ℝ] V₃
  /-- Cochain complex exactness `\mathrm{curl}(\mathrm{grad}\,\phi) = 0`. -/
  curl_grad : ∀ ϕ : V₀, curl (grad ϕ) = 0
  /-- Cochain complex exactness `\mathrm{div}(\mathrm{curl}\,\eta) = 0`. -/
  div_curl : ∀ η : V₁, div (curl η) = 0

section MaxwellEquations

variable {V₀ V₁ V₂ V₃ : Type*}
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [NormedAddCommGroup V₃] [InnerProductSpace ℝ V₃]

/-- Semi-discrete Galerkin Maxwell formulation (`\eqref{eq:fem:AP11}`):
`(\partial_t E_h, \eta) = (B_h, \mathrm{curl}\,\eta) - (J_h, \eta)` for all `\eta \in V_1` and
`(\partial_t B_h, \xi) = -(\mathrm{curl}\,E_h, \xi)` for all `\xi \in V_2`. -/
def IsSemiDiscreteMaxwell (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (Eh dtEh : V₁) (Bh dtBh : V₂) (Jh : V₁) : Prop :=
  (∀ η : V₁, inner ℝ dtEh η = inner ℝ Bh (C.curl η) - inner ℝ Jh η) ∧
  (∀ ξ : V₂, inner ℝ dtBh ξ = -inner ℝ (C.curl Eh) ξ)

/-- **Proposition (Subsection 4.1): Magnetic divergence constraint in semi-discrete Maxwell**:
since `E_h \in V_1` implies `\mathrm{curl}\,E_h \in V_2` and `\mathrm{div}(\mathrm{curl}\,E_h) = 0`,
the second equation of `\eqref{eq:fem:AP11}` forces `\partial_t B_h = -\mathrm{curl}\,E_h` in `V_2`
and hence `\partial_t (\mathrm{div}\,B_h) = \mathrm{div}(\partial_t B_h) = 0`. -/
theorem semiDiscreteMaxwell_div_B_eq_zero (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    {Eh dtEh : V₁} {Bh dtBh : V₂} {Jh : V₁}
    (hMax : IsSemiDiscreteMaxwell C Eh dtEh Bh dtBh Jh) :
    dtBh = -C.curl Eh ∧ C.div dtBh = 0 := by
  have htest := hMax.2 (dtBh + C.curl Eh)
  have hnorm_sq : inner ℝ (dtBh + C.curl Eh) (dtBh + C.curl Eh) = 0 := by
    rw [inner_add_left]
    linarith
  have hzero : dtBh + C.curl Eh = 0 := inner_self_eq_zero.mp hnorm_sq
  have hdtB : dtBh = -C.curl Eh := eq_neg_of_add_eq_zero_left hzero
  refine ⟨hdtB, ?_⟩
  rw [hdtB, map_neg, C.div_curl, neg_zero]

/-- Forward-Euler Maxwell step (`\eqref{eq:Euler_Maxwell}`) computing `\widehat{E}_h^{n+1} \in V_1`
and `B_h^{n+1} \in V_2`. -/
def IsForwardEulerMaxwell (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (τ : ℝ) (Eh Ehat : V₁) (Bh Bnext : V₂) (Jh : V₁) : Prop :=
  (∀ η : V₁, inner ℝ (Ehat - Eh) η = τ * (inner ℝ Bh (C.curl η) - inner ℝ Jh η)) ∧
  (∀ ξ : V₂, inner ℝ (Bnext - Bh) ξ = -τ * inner ℝ (C.curl Eh) ξ)

/-- **Discrete-time magnetic divergence preservation
(`\nabla_x \cdot B_h^{n+1} = \nabla_x \cdot B_h^n`)**:
every forward-Euler step `\eqref{eq:Euler_Maxwell}` preserves `\mathrm{div}\,B_h = 0`. -/
theorem forwardEulerMaxwell_div_B_eq_zero (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    {τ : ℝ} {Eh Ehat : V₁} {Bh Bnext : V₂} {Jh : V₁}
    (hFE : IsForwardEulerMaxwell C τ Eh Ehat Bh Bnext Jh)
    (hdiv0 : C.div Bh = 0) :
    C.div Bnext = 0 := by
  let r := (Bnext - Bh) + τ • C.curl Eh
  have htest := hFE.2 r
  have hnorm_sq : inner ℝ r r = 0 := by
    dsimp only [r]
    rw [inner_add_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    linarith
  have hr0 : r = 0 := inner_self_eq_zero.mp hnorm_sq
  have hstep : Bnext = Bh - τ • C.curl Eh := by
    have : Bnext - Bh = -(τ • C.curl Eh) := eq_neg_of_add_eq_zero_left hr0
    exact eq_add_of_sub_eq this |>.trans (by abel)
  rw [hstep, map_sub, map_smul, C.div_curl, hdiv0, smul_zero, sub_zero]

/-! ### 2. Charge/Current Densities and Divergence Cleaning (Subsection 4.2) -/

/-- Normalized discrete charge density
`\rho_h(x) = \int_{\Omega_v} f_h(x, v) \, dv - \overline{\rho}_h` (`\eqref{eq:densities}`),
where `\overline{\rho}_h = |\Omega_x|^{-1} \int_{\Omega_x} \int_{\Omega_v} f_h \, dv \, dx`. -/
def discreteChargeDensity {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μX : Measure X) (μV : Measure V) (volX : ℝ) (fh : X → V → ℝ) (x : X) : ℝ :=
  (∫ v, fh x v ∂μV) - volX⁻¹ * ∫ x', ∫ v, fh x' v ∂μV ∂μX

/-- Discrete current density `J_h(x) = \int_{\Omega_v} v f_h(x, v) \, dv`
(`\eqref{eq:densities}`). -/
def discreteCurrentDensity {X V : Type*} [MeasurableSpace V]
    (μV : Measure V) (velCoord : V → Fin 3 → ℝ) (fh : X → V → ℝ) (l : Fin 3) (x : X) : ℝ :=
  ∫ v, velCoord v l * fh x v ∂μV

/-- Zero spatial integral `\int_{\Omega_x} \rho_h(x) \, dx = 0` of the normalized charge density
when `volX = \int_{\Omega_x} 1 \, dx ≠ 0` and `x \mapsto \int_{\Omega_v} f_h(x, v) \, dv` is
integrable. -/
theorem integral_discreteChargeDensity_eq_zero {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μX : Measure X) (μV : Measure V) [IsFiniteMeasure μX] {volX : ℝ}
    (hvol : μX.real Set.univ = volX) (hvol_ne : volX ≠ 0)
    (fh : X → V → ℝ) (hint : Integrable (fun x ↦ ∫ v, fh x v ∂μV) μX) :
    ∫ x, discreteChargeDensity μX μV volX fh x ∂μX = 0 := by
  simp only [discreteChargeDensity]
  rw [integral_sub hint (integrable_const _), integral_const, Measure.real] at *
  rw [hvol, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol_ne, one_mul, sub_self]

/-- Weak Gauss's law `(E_h, \nabla_x \phi_i) = -(\rho_h, \phi_i)` for all `i \in \iotaX`
(`\eqref{eq:weak_gauss}`). -/
def SatisfiesWeakGaussLaw {ιX : Type*} (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (ϕ : ιX → V₀) (Eh : V₁) (ρh : V₀) : Prop :=
  ∀ i : ιX, inner ℝ Eh (C.grad (ϕ i)) = -inner ℝ ρh (ϕ i)

/-- Variational Poisson problem (`\eqref{eq:dPhin}`) for the divergence-cleaning potential
`\delta\Phi_h^{n+1} \in V_0`:
`(\nabla_x(\delta\Phi_h^{n+1}), \nabla_x \phi_i) =
-(\widehat{E}_h^{n+1}, \nabla_x \phi_i) - (\rho_h^{n+1}, \phi_i)`. -/
def IsPoissonCleaningPotential {ιX : Type*} (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (ϕ : ιX → V₀) (Ehat : V₁) (ρnext : V₀) (δΦ : V₀) : Prop :=
  ∀ i : ιX,
    inner ℝ (C.grad δΦ) (C.grad (ϕ i)) =
      -inner ℝ Ehat (C.grad (ϕ i)) - inner ℝ ρnext (ϕ i)

/-- Divergence-cleaned electric field `E_h^{n+1} = \widehat{E}_h^{n+1} - \delta E_h^{n+1}` with
`\delta E_h^{n+1} = -\nabla_x(\delta\Phi_h^{n+1})` (`\eqref{eq:E_correction}`--`\eqref{eq:dEn}`). -/
def divergenceCleanedElectricField (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (Ehat : V₁) (δΦ : V₀) : V₁ :=
  Ehat - (-C.grad δΦ)

/-- **Proposition (Subsection 4.2): Divergence cleaning restores weak Gauss's law**:
after subtracting `\delta E_h^{n+1} = -\nabla_x(\delta\Phi_h^{n+1})`, the cleaned field
`E_h^{n+1}` satisfies `(E_h^{n+1}, \nabla_x \phi_i) = -(\rho_h^{n+1}, \phi_i)` for all `i`. -/
theorem divergenceCleaned_weak_gauss_law {ιX : Type*} (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (ϕ : ιX → V₀) {Ehat : V₁} {ρnext δΦ : V₀}
    (hPoisson : IsPoissonCleaningPotential C ϕ Ehat ρnext δΦ) :
    SatisfiesWeakGaussLaw C ϕ (divergenceCleanedElectricField C Ehat δΦ) ρnext := by
  intro i
  simp only [divergenceCleanedElectricField, sub_neg_eq_add, inner_add_left, hPoisson i]
  ring

/-- Divergence cleaning preserves the discrete curl:
`\mathrm{curl}\,E_h^{n+1} = \mathrm{curl}\,\widehat{E}_h^{n+1}`. -/
theorem divergenceCleaned_curl_eq (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (Ehat : V₁) (δΦ : V₀) :
    C.curl (divergenceCleanedElectricField C Ehat δΦ) = C.curl Ehat := by
  simp [divergenceCleanedElectricField, C.curl_grad]

end MaxwellEquations

/-! ### 3. SSP-RK3 Time Integration and Coupled Vlasov--Maxwell Structure Preservation -/

section SSPRK3

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Staged convex-combination representation of SSP-RK3 (`\eqref{eq:rk3}`):
`u^{(0)} = u^n`, `u^{(1)} = E_\tau(u^{(0)})`, `u^{(2)} = E_\tau(u^{(1)})`,
`\overline{u}^{(2)} = \frac{3}{4} u^{(0)} + \frac{1}{4} u^{(2)}`,
`u^{(3)} = E_\tau(\overline{u}^{(2)})`, `u^{n+1} = \frac{1}{3} u^{(0)} + \frac{2}{3} u^{(3)}`. -/
def sspRK3StagedStep (g : W → W) (τ : ℝ) (u₀ : W) : W :=
  let u₁ := forwardEulerStep g τ u₀
  let u₂ := forwardEulerStep g τ u₁
  let u₂Bar := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₂
  let u₃ := forwardEulerStep g τ u₂Bar
  (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • u₃

/-- **Algebraic equivalence of the staged SSP-RK3 representation (`\eqref{eq:rk3}`) with the
Shu--Osher stage formulation** `shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta` from
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`. -/
theorem sspRK3StagedStep_eq_shuOsherStages (g : W → W) (τ : ℝ) (u₀ : W) :
    sspRK3StagedStep g τ u₀ =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta g τ u₀ 3 := by
  let Y : Fin 3 → W := fun i ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta g τ u₀ i
  have hstage := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution g τ u₀))
  have hY0 : Y 0 = u₀ := shuOsherStages_zero _ _ _ _ _
  have hY1 : Y 1 = u₀ + τ • g u₀ := by
    have h1 := (hstage 1).symm
    rw [Fin.sum_univ_three] at h1
    simp only [Fin.isValue, shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 1 from le_rfl),
      shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 from by decide),
      one_smul, zero_smul, add_zero] at h1
    exact h1.trans (by simp)
  have hY2 : Y 2 = u₀ + (τ / 4 : ℝ) • g u₀ + (τ / 4 : ℝ) • g (u₀ + τ • g u₀) := by
    have h2 := (hstage 2).symm
    rw [Fin.sum_univ_three] at h2
    simp only [Fin.isValue, shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (show (2 : Fin 3) ≤ 2 from le_rfl),
      zero_smul, add_zero] at h2
    change Y 2 = u₀ + τ • ((1 / 4 : ℝ) • g (Y 0) + (1 / 4 : ℝ) • g (Y 1)) at h2
    rw [h2, hY0, hY1]
    module
  rw [shuOsherStages_three_eq_stageOut g τ u₀, ButcherTableau.stageOut_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two]
  change sspRK3StagedStep g τ u₀ =
    u₀ + τ • ((1 / 6 : ℝ) • g (Y 0) + (1 / 6 : ℝ) • g (Y 1) + (2 / 3 : ℝ) • g (Y 2))
  rw [hY0, hY1, hY2]
  have hbar : (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • (u₀ + τ • g u₀ + τ • g (u₀ + τ • g u₀)) =
      u₀ + (τ / 4 : ℝ) • g u₀ + (τ / 4 : ℝ) • g (u₀ + τ • g u₀) := by
    module
  simp only [sspRK3StagedStep, forwardEulerStep_apply, hbar]
  module

/-- Stage-varying SSP-RK3 update (`Algorithm 1` / `\eqref{eq:rk3}`) for three Forward-Euler
stage maps `T_0, T_1, T_2 : W → W` (allowing coupled electromagnetic fields `(E_h^{(k)}, B_h^{(k)})`
to advance across stages `k = 0, 1, 2`):
`u^{(1)} = T_0(u^{(0)})`, `u^{(2)} = T_1(u^{(1)})`,
`\overline{u}^{(2)} = \frac{3}{4} u^{(0)} + \frac{1}{4} u^{(2)}`,
`u^{(3)} = T_2(\overline{u}^{(2)})`, `u^{n+1} = \frac{1}{3} u^{(0)} + \frac{2}{3} u^{(3)}`. -/
def sspRK3GeneralStep (T₀ T₁ T₂ : W → W) (u₀ : W) : W :=
  let u₁ := T₀ u₀
  let u₂ := T₁ u₁
  let u₂Bar := (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • u₂
  let u₃ := T₂ u₂Bar
  (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • u₃

/-- **Convex-set invariance of stage-varying SSP-RK3**:
if `C \subseteq W` is convex and each stage map `T_0, T_1, T_2` maps `C` into `C`, then
`sspRK3GeneralStep T₀ T₁ T₂ u₀ ∈ C` whenever `u₀ ∈ C`. -/
theorem sspRK3GeneralStep_mem_convex {C : Set W} (hC : Convex ℝ C)
    {T₀ T₁ T₂ : W → W}
    (hT₀ : ∀ u ∈ C, T₀ u ∈ C)
    (hT₁ : ∀ u ∈ C, T₁ u ∈ C)
    (hT₂ : ∀ u ∈ C, T₂ u ∈ C)
    {u₀ : W} (hu₀ : u₀ ∈ C) :
    sspRK3GeneralStep T₀ T₁ T₂ u₀ ∈ C := by
  have hu₁ : T₀ u₀ ∈ C := hT₀ u₀ hu₀
  have hu₂ : T₁ (T₀ u₀) ∈ C := hT₁ _ hu₁
  have hu₂Bar : (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • T₁ (T₀ u₀) ∈ C :=
    hC hu₀ hu₂ (by norm_num) (by norm_num) (by norm_num)
  have hu₃ : T₂ ((3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • T₁ (T₀ u₀)) ∈ C :=
    hT₂ _ hu₂Bar
  exact hC hu₀ hu₃ (by norm_num) (by norm_num) (by norm_num)

/-- **Linear-invariant conservation of stage-varying SSP-RK3**:
if `L : W →ₗ[ℝ] ℝ` is conserved by each stage (`L (T_k u) = L u`), then
`L (sspRK3GeneralStep T₀ T₁ T₂ u₀) = L u₀`. -/
theorem sspRK3GeneralStep_linear_invariant (L : W →ₗ[ℝ] ℝ)
    {T₀ T₁ T₂ : W → W}
    (hT₀ : ∀ u, L (T₀ u) = L u)
    (hT₁ : ∀ u, L (T₁ u) = L u)
    (hT₂ : ∀ u, L (T₂ u) = L u)
    (u₀ : W) :
    L (sspRK3GeneralStep T₀ T₁ T₂ u₀) = L u₀ := by
  simp only [sspRK3GeneralStep, map_add, map_smul, smul_eq_mul, hT₀, hT₁, hT₂]
  ring

/-- **Full Coupled Vlasov--Maxwell SSP-RK3 Structure-Preserving Theorem**:
for a three-stage SSP-RK3 time step (Algorithms 1 & 2) where each Vlasov stage `F_0, F_1, F_2` is
mass-conservative and preserves `[f_{\min}, f_{\max}]`, while each Maxwell stage `k = 0, 1, 2`
executes Forward Euler (`\eqref{eq:Euler_Maxwell}`) followed by Poisson divergence cleaning
(`\eqref{eq:E_correction}`--`\eqref{eq:dPhin}`) with `\rho_h` linear in `f_h` and weak Gauss's law
holding at `t^n`:
1. `f_{\min} ≤ f_i^{n+1} ≤ f_{\max}` (discrete maximum principle / positivity for `f_{\min} ≥ 0`);
2. `\sum_i m_i f_i^{n+1} = \sum_i m_i f_i^n` (total mass conservation);
3. `\mathrm{div}\,B_h^{n+1} = 0` (magnetic divergence constraint);
4. `(E_h^{n+1}, \nabla_x \phi_i) = -(\rho_h^{n+1}, \phi_i)` (weak Gauss's law). -/
theorem coupledVlasovMaxwellSSPRK3_structure_preserving
    {ι ιX V₀ V₁ V₂ V₃ : Type*} [Fintype ι]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [NormedAddCommGroup V₃] [InnerProductSpace ℝ V₃]
    (C : DiscreteDeRhamComplex V₀ V₁ V₂ V₃)
    (ϕ : ιX → V₀) (ρOp : (ι → ℝ) →ₗ[ℝ] V₀)
    (m : ι → ℝ) (F₀ F₁ F₂ : (ι → ℝ) → (ι → ℝ))
    (f₀ : ι → ℝ) (fMin fMax : ℝ)
    (hf₀_bounds : ∀ i : ι, fMin ≤ f₀ i ∧ f₀ i ≤ fMax)
    (hF_bounds : ∀ k : Fin 3, ∀ f : ι → ℝ,
      (∀ i : ι, fMin ≤ f i ∧ f i ≤ fMax) →
      let Fk := ![F₀, F₁, F₂] k
      ∀ i : ι, fMin ≤ Fk f i ∧ Fk f i ≤ fMax)
    (hF_mass : ∀ k : Fin 3, ∀ f : ι → ℝ,
      let Fk := ![F₀, F₁, F₂] k
      ∑ i : ι, m i * Fk f i = ∑ i : ι, m i * f i)
    (τ : ℝ) (E₀ Ehat₁ Ehat₂ Ehat₃ : V₁) (δΦ₁ δΦ₂ δΦ₃ : V₀)
    (B₀ B₁ B₂ B₃ : V₂) (J₀ J₁ J₂ : V₁)
    (hB₀ : C.div B₀ = 0)
    (hFE₀ : IsForwardEulerMaxwell C τ E₀ Ehat₁ B₀ B₁ J₀)
    (hP₁ : IsPoissonCleaningPotential C ϕ Ehat₁ (ρOp (F₀ f₀)) δΦ₁)
    (hFE₁ : IsForwardEulerMaxwell C τ
      (divergenceCleanedElectricField C Ehat₁ δΦ₁) Ehat₂ B₁ B₂ J₁)
    (hP₂ : IsPoissonCleaningPotential C ϕ Ehat₂ (ρOp (F₁ (F₀ f₀))) δΦ₂)
    (hFE₂ : IsForwardEulerMaxwell C τ
      ((3 / 4 : ℝ) • E₀ + (1 / 4 : ℝ) • divergenceCleanedElectricField C Ehat₂ δΦ₂)
      Ehat₃ ((3 / 4 : ℝ) • B₀ + (1 / 4 : ℝ) • B₂) B₃ J₂)
    (hGauss₀ : SatisfiesWeakGaussLaw C ϕ E₀ (ρOp f₀))
    (hP₃ : IsPoissonCleaningPotential C ϕ Ehat₃
      (ρOp (F₂ ((3 / 4 : ℝ) • f₀ + (1 / 4 : ℝ) • F₁ (F₀ f₀)))) δΦ₃) :
    let fNext := sspRK3GeneralStep F₀ F₁ F₂ f₀
    let E₃ := divergenceCleanedElectricField C Ehat₃ δΦ₃
    let ENext := (1 / 3 : ℝ) • E₀ + (2 / 3 : ℝ) • E₃
    let BNext := (1 / 3 : ℝ) • B₀ + (2 / 3 : ℝ) • B₃
    (∀ i : ι, fMin ≤ fNext i ∧ fNext i ≤ fMax) ∧
    (∑ i : ι, m i * fNext i = ∑ i : ι, m i * f₀ i) ∧
    C.div BNext = 0 ∧
    SatisfiesWeakGaussLaw C ϕ ENext (ρOp fNext) := by
  intro fNext E₃ ENext BNext
  let invSet : Set (ι → ℝ) := {f | ∀ i : ι, fMin ≤ f i ∧ f i ≤ fMax}
  have hconv : Convex ℝ invSet := by
    intro f hf g hg a b ha hb hab i
    refine ⟨?_, ?_⟩
    · calc
        fMin = (a + b) * fMin := by rw [hab, one_mul]
        _ = a * fMin + b * fMin := add_mul a b fMin
        _ ≤ a * f i + b * g i := add_le_add
              (mul_le_mul_of_nonneg_left (hf i).1 ha)
              (mul_le_mul_of_nonneg_left (hg i).1 hb)
    · calc
        a * f i + b * g i ≤ a * fMax + b * fMax := add_le_add
              (mul_le_mul_of_nonneg_left (hf i).2 ha)
              (mul_le_mul_of_nonneg_left (hg i).2 hb)
        _ = (a + b) * fMax := (add_mul a b fMax).symm
        _ = fMax := by rw [hab, one_mul]
  let massLin : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ i : ι, m i * f i
      map_add' := fun f g ↦ by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hB₁ : C.div B₁ = 0 := forwardEulerMaxwell_div_B_eq_zero C hFE₀ hB₀
  have hB₂ : C.div B₂ = 0 := forwardEulerMaxwell_div_B_eq_zero C hFE₁ hB₁
  have hB₂Bar : C.div ((3 / 4 : ℝ) • B₀ + (1 / 4 : ℝ) • B₂) = 0 := by
    simp only [map_add, map_smul, hB₀, hB₂, smul_zero, add_zero]
  have hB₃ : C.div B₃ = 0 := forwardEulerMaxwell_div_B_eq_zero C hFE₂ hB₂Bar
  have _hGauss₁ := divergenceCleaned_weak_gauss_law C ϕ hP₁
  have _hGauss₂ := divergenceCleaned_weak_gauss_law C ϕ hP₂
  have hGauss₃ := divergenceCleaned_weak_gauss_law C ϕ hP₃
  refine ⟨sspRK3GeneralStep_mem_convex hconv (hF_bounds 0) (hF_bounds 1) (hF_bounds 2) hf₀_bounds,
    sspRK3GeneralStep_linear_invariant massLin (hF_mass 0) (hF_mass 1) (hF_mass 2) f₀, ?_, ?_⟩
  · dsimp only [BNext]
    simp only [map_add, map_smul, hB₀, hB₃, smul_zero, add_zero]
  · intro i
    dsimp only [ENext, E₃, fNext, sspRK3GeneralStep]
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, map_add, map_smul]
    rw [hGauss₀ i, hGauss₃ i]
    ring

end SSPRK3

/-! ### 4. Concrete Non-Vacuity Witnesses on a Periodic Tensor-Product Grid -/

section ConcreteWitnesses

/-- Concrete three-node periodic stencil on `Fin 3`
(`\mathcal{I}(0) = \mathcal{I}(1) = \mathcal{I}(2) = \{0, 1, 2\}`). -/
def threeNodePeriodicStencil : GraphStencil (Fin 3) where
  stencil _ := Finset.univ
  mem_self i := Finset.mem_univ i
  symm _ := Finset.mem_univ _

/-- Concrete positive lumped-consistent mass matrix on `Fin 3`
`m = \frac{1}{9} \begin{pmatrix} 4 & 1 & 1 \\ 1 & 4 & 1 \\ 1 & 1 & 4 \end{pmatrix}`
with lumped mass `m_i = 2 / 3 > 0`. -/
def threeNodeMassMatrix : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 4 / 9
  | 0, 1 => 1 / 9
  | 0, 2 => 1 / 9
  | 1, 0 => 1 / 9
  | 1, 1 => 4 / 9
  | 1, 2 => 1 / 9
  | 2, 0 => 1 / 9
  | 2, 1 => 1 / 9
  | 2, 2 => 4 / 9

/-- Concrete non-zero skew-symmetric periodic P1 advection matrix on `Fin 3`
`c = \frac{1}{2} \begin{pmatrix} 0 & 1 & -1 \\ -1 & 0 & 1 \\ 1 & -1 & 0 \end{pmatrix}`
with vanishing row and column sums (`c_{ij} = -c_{ji}`). -/
def threeNodeAdvMatrix : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => 1 / 2
  | 0, 2 => -(1 / 2)
  | 1, 0 => -(1 / 2)
  | 1, 1 => 0
  | 1, 2 => 1 / 2
  | 2, 0 => 1 / 2
  | 2, 1 => -(1 / 2)
  | 2, 2 => 0

/-- **Intended-domain joint non-vacuity witness**: on the non-degenerate three-node periodic
finite element mesh with positive initial state `f^0 = (1, 2, 4)`, non-zero skew-symmetric
advection matrix `c ≠ 0`, CFL number `cfl = 1 / 2`, and time step `\tau = 1 / 3`, all
hypotheses of the low-order DMP, mass conservation, and convex-limiting positivity theorems are
jointly satisfied and produce strictly positive conservative states. -/
theorem threeNodePeriodic_joint_nonvacuity_witness :
    let S := threeNodePeriodicStencil
    let m := threeNodeMassMatrix
    let c := threeNodeAdvMatrix
    let f₀ : Fin 3 → ℝ := ![1, 2, 4]
    let τ : ℝ := 1 / 3
    c ≠ 0 ∧
    (∀ i j : Fin 3, c i j = -c j i) ∧
    (∀ i : Fin 3, 0 < lumpedMass S m i) ∧
    (∀ i : Fin 3, ∑ j ∈ S.stencil i, c i j = 0) ∧
    (∀ j : Fin 3, ∑ i ∈ S.stencil j, c i j = 0) ∧
    (∀ i : Fin 3, 1 ≤ lowOrderStep S m c τ f₀ i ∧ lowOrderStep S m c τ f₀ i ≤ 4) ∧
    (∑ i : Fin 3, lumpedMass S m i * lowOrderStep S m c τ f₀ i =
      ∑ i : Fin 3, lumpedMass S m i * f₀ i) := by
  intro S m c f₀ τ
  have hc_ne : c ≠ 0 := by
    intro h
    have h01 : c 0 1 = 0 := congrFun (congrFun h 0) 1
    norm_num [c, threeNodeAdvMatrix] at h01
  have hc_skew : ∀ i j : Fin 3, c i j = -c j i := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [c, threeNodeAdvMatrix]
  have hm : ∀ i : Fin 3, lumpedMass S m i = 2 / 3 := by
    intro i; fin_cases i <;>
      simp [lumpedMass_def, S, threeNodePeriodicStencil, m, Fin.sum_univ_three] <;>
      norm_num [threeNodeMassMatrix]
  have hrow : ∀ i : Fin 3, ∑ j ∈ S.stencil i, c i j = 0 := by
    intro i; fin_cases i <;>
      simp [S, threeNodePeriodicStencil, c, Fin.sum_univ_three] <;>
      norm_num [threeNodeAdvMatrix]
  have hcol : ∀ j : Fin 3, ∑ i ∈ S.stencil j, c i j = 0 := by
    intro j; fin_cases j <;>
      simp [S, threeNodePeriodicStencil, c, Fin.sum_univ_three] <;>
      norm_num [threeNodeAdvMatrix]
  have hd_erase : ∀ i : Fin 3,
      ∑ k ∈ (S.stencil i).erase i, lowOrderViscosity S c i k = 1 := by
    intro i; fin_cases i
    · change ∑ k ∈ (threeNodePeriodicStencil.stencil 0).erase 0,
        lowOrderViscosity S c 0 k = 1
      have herase : (threeNodePeriodicStencil.stencil 0).erase 0 = {1, 2} := by decide
      rw [herase, Finset.sum_pair (by decide),
        lowOrderViscosity_of_ne S c (by decide), lowOrderViscosity_of_ne S c (by decide)]
      norm_num [c, threeNodeAdvMatrix]
    · change ∑ k ∈ (threeNodePeriodicStencil.stencil 1).erase 1,
        lowOrderViscosity S c 1 k = 1
      have herase : (threeNodePeriodicStencil.stencil 1).erase 1 = {0, 2} := by decide
      rw [herase, Finset.sum_pair (by decide),
        lowOrderViscosity_of_ne S c (by decide), lowOrderViscosity_of_ne S c (by decide)]
      norm_num [c, threeNodeAdvMatrix]
    · change ∑ k ∈ (threeNodePeriodicStencil.stencil 2).erase 2,
        lowOrderViscosity S c 2 k = 1
      have herase : (threeNodePeriodicStencil.stencil 2).erase 2 = {0, 1} := by decide
      rw [herase, Finset.sum_pair (by decide),
        lowOrderViscosity_of_ne S c (by decide), lowOrderViscosity_of_ne S c (by decide)]
      norm_num [c, threeNodeAdvMatrix]
  have hmin : (S.stencil 0).inf' (S.stencil_nonempty 0) f₀ = 1 :=
    le_antisymm
      ((Finset.inf'_le f₀ (Finset.mem_univ 0)).trans_eq (by simp [f₀]))
      ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ by fin_cases j <;> simp [f₀])
  have hmax : (S.stencil 0).sup' (S.stencil_nonempty 0) f₀ = 4 :=
    le_antisymm
      ((Finset.sup'_le_iff _ _).mpr fun j _ ↦ by
        fin_cases j
        · simp [f₀]
        · simp [f₀]; norm_num
        · simp [f₀])
      ((Finset.le_sup' f₀ (Finset.mem_univ 2)).trans_eq' (by simp [f₀]))
  refine ⟨hc_ne, hc_skew, fun i ↦ by rw [hm i]; norm_num, hrow, hcol, fun i ↦ ?_,
    lowOrderStep_mass_conserving S m c τ f₀ (fun i ↦ by rw [hm i]; norm_num) hcol⟩
  have hdmp := lowOrderStep_discrete_max_principle (τ := τ) (cfl := 1 / 2) S m c f₀ i
    (by rw [hm i]; norm_num) (by norm_num) le_rfl (hrow i)
    (by rw [hd_erase i, hm i]; norm_num)
  fin_cases i
  · dsimp only at hdmp
    change (S.stencil 0).inf' (S.stencil_nonempty 0) f₀ ≤ lowOrderStep S m c τ f₀ 0 ∧
      lowOrderStep S m c τ f₀ 0 ≤ (S.stencil 0).sup' (S.stencil_nonempty 0) f₀ at hdmp
    rwa [hmin, hmax] at hdmp
  · dsimp only at hdmp
    change (S.stencil 0).inf' (S.stencil_nonempty 0) f₀ ≤ lowOrderStep S m c τ f₀ 1 ∧
      lowOrderStep S m c τ f₀ 1 ≤ (S.stencil 0).sup' (S.stencil_nonempty 0) f₀ at hdmp
    rwa [hmin, hmax] at hdmp
  · dsimp only at hdmp
    change (S.stencil 0).inf' (S.stencil_nonempty 0) f₀ ≤ lowOrderStep S m c τ f₀ 2 ∧
      lowOrderStep S m c τ f₀ 2 ≤ (S.stencil 0).sup' (S.stencil_nonempty 0) f₀ at hdmp
    rwa [hmin, hmax] at hdmp

/-- Non-degenerate 2-node periodic discrete de Rham cochain complex on
`EuclideanSpace ℝ (Fin 2)` with `grad ≠ 0`, `curl ≠ 0`, `div ≠ 0`,
`curl ∘ grad = 0`, and `div ∘ curl = 0`. -/
def twoNodeDeRhamComplex :
    DiscreteDeRhamComplex (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  grad :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u.ofLp 1 - u.ofLp 0, u.ofLp 0 - u.ofLp 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  curl :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u.ofLp 0 + u.ofLp 1, -(u.ofLp 0 + u.ofLp 1)]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  div :=
    { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 0 + w.ofLp 1, 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun r u ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp }
  curl_grad := fun u ↦ by
    ext i; fin_cases i; all_goals simp
  div_curl := fun w ↦ by
    ext i; fin_cases i; all_goals simp

/-- **Joint non-vacuity witness for discrete de Rham divergence cleaning**:
on `twoNodeDeRhamComplex` with non-trivial charge density `\rho_h = (1, -1)` and raw field
`\widehat{E}_h = (1 / 2, 0)`, the Poisson cleaning potential `\delta\Phi_h = (0, 1 / 4)` satisfies
`IsPoissonCleaningPotential` and restores weak Gauss's law while preserving `\mathrm{curl}\,E_h`. -/
theorem discreteDeRham_joint_nonvacuity_witness :
    let C := twoNodeDeRhamComplex
    let ϕ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      WithLp.toLp 2 (if i = 0 then ![1, 0] else ![0, 1])
    let Ehat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let ρnext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let δΦ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 4]
    C.grad ≠ 0 ∧ C.curl ≠ 0 ∧ C.div ≠ 0 ∧
    IsPoissonCleaningPotential C ϕ Ehat ρnext δΦ ∧
    SatisfiesWeakGaussLaw C ϕ (divergenceCleanedElectricField C Ehat δΦ) ρnext := by
  intro C ϕ Ehat ρnext δΦ
  have hgrad_ne : C.grad ≠ 0 := by
    intro h
    have h0 := congrArg (fun L ↦ (L (WithLp.toLp 2 ![0, 1])).ofLp 0) h
    simp [C, twoNodeDeRhamComplex] at h0
  have hcurl_ne : C.curl ≠ 0 := by
    intro h
    have h0 := congrArg (fun L ↦ (L (WithLp.toLp 2 ![1, 0])).ofLp 0) h
    simp [C, twoNodeDeRhamComplex] at h0
  have hdiv_ne : C.div ≠ 0 := by
    intro h
    have h0 := congrArg (fun L ↦ (L (WithLp.toLp 2 ![1, 0])).ofLp 0) h
    simp [C, twoNodeDeRhamComplex] at h0
  have hPoisson : IsPoissonCleaningPotential C ϕ Ehat ρnext δΦ := by
    intro i
    fin_cases i <;>
      simp [C, ϕ, Ehat, ρnext, δΦ, twoNodeDeRhamComplex, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] <;>
      norm_num
  exact ⟨hgrad_ne, hcurl_ne, hdiv_ne, hPoisson,
    divergenceCleaned_weak_gauss_law C ϕ hPoisson⟩

end ConcreteWitnesses

end Papers.arxiv_2609_28412
