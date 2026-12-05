module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.MultiCommutator
public import Papers.arxiv_2610_25249.SwitchingWitness
public import Papers.arxiv_2610_25249.WeaklyInteracting

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.InghamFilter
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Adiabatic Switching, Evolution Dynamics, Inverse Liouvillian, and Filter Realization

This helper module defines or transparently recalls the dynamical objects, filter functions,
inverse Liouvillian, Kubo coefficient, explicit Ingham filter and smooth switching witnesses,
unitary adiabatic and Heisenberg evolutions, and density-matrix trace bounds used in
`ResponseTheory.lean` and `ResponseTheoryAllOrders.lean` for Theorems 6.1, 3.1, and 1.1 of
Henheik–Lemm–Wessel (`arXiv:2610.25249v1`) under standard Lean axioms:

- **Adiabatic switching & evolution (`\eqref{eq:H(t)intro}`,
  `\eqref{eq:Schrödinger-equation-switchingintro}`, line 1403)**:
  `IsSwitchingFunction` (recalling `QuantumSpin.IsSwitchingFunction`), `timeDependentHamiltonian`,
  `IsAdiabaticEvolution`, `IsHeisenbergEvolution`, and `responseFunctional`.
- **Filter functions, inverse Liouvillian, and Kubo's formula (`\eqref{eq:Kubo}`,
  `\eqref{eq:wbound}`)**:
  `IsFilterFunction` (recalling `QuantumSpin.IsFilterFunction`), `inverseLiouvillian` (recalling
  `QuantumSpin.inverseLiouvillian`), `kuboCoefficient`, `exists_isFilterFunction` (via
  `QuantumSpin.isFilterFunction_inghamFilter`), and `exists_isSwitchingFunction`.
- **Unitary adiabatic & Heisenberg dynamics**:
  `adiabaticEvolution` (recalling `QuantumSpin.adiabaticUnitaryState`), `heisenbergEvolution`,
  `commute_gibbsDensityMatrix`, `commute_groundStateProj`,
  `isAdiabaticEvolution_adiabaticEvolution`, `eq_adiabaticEvolution_of_isAdiabaticEvolution`,
  `l2_opNorm_heisenbergEvolution`, and `isHeisenbergEvolution_heisenbergEvolution`.
- **Operator-norm and density-matrix trace estimates**:
  `norm_expectation_le`, `norm_trace_mul_gibbsDensityMatrix_le`,
  `norm_trace_mul_groundStateProj_le`, and `norm_trace_mul_gibbs_sub_ground_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Adiabatic Switching, Evolution Equations, Inverse Liouvillian, and Kubo's Formula -/

section ResponseDefinitions

/-- Smooth adiabatic switching function `f : ℝ → [0, 1]` vanishing for `t ≤ -1`, equal to `1`
for `t ≥ 0`, and having all derivatives up to order `k` bounded by `Cswitch`
(`\eqref{eq:H(t)intro}`, Theorem 1.1 & Theorem 3.1). -/
abbrev IsSwitchingFunction (f : ℝ → ℝ) (k : ℕ) (Cswitch : ℝ) : Prop :=
  QuantumSpin.IsSwitchingFunction f k Cswitch

/-- Time-dependent Hamiltonian `H_ε(t) = H₀ + ε f(t) V` (`\eqref{eq:H(t)intro}`). -/
def timeDependentHamiltonian {Λ S : Type*} {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : LocalAlg S Y :=
  H₀ + (ε * f t) • V

theorem timeDependentHamiltonian_def {Λ S : Type*} {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    timeDependentHamiltonian H₀ V ε f t = H₀ + (ε * f t) • V :=
  rfl

/-- Solution `ρ(t)` to the time-dependent adiabatic von Neumann / Schrödinger equation
`i η dρ/dt = [H_ε(t), ρ(t)]` with initial datum `ρ(t) = ρ₀` for `t ≤ -1`
(`\eqref{eq:Schrödinger-equation-switchingintro}`). -/
def IsAdiabaticEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S] {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (ε η : ℝ) (f : ℝ → ℝ) (ρ₀ : LocalAlg S Y)
    (ρ : ℝ → LocalAlg S Y) : Prop :=
  (∀ t : ℝ, t ≤ -1 → ρ t = ρ₀) ∧
  Differentiable ℝ ρ ∧
  ∀ t : ℝ,
    (Complex.I * (η : ℂ)) • deriv ρ t = comm (timeDependentHamiltonian H₀ V ε f t) (ρ t)

theorem isAdiabaticEvolution_def {Λ S : Type*} [DecidableEq Λ] [Fintype S] {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (ε η : ℝ) (f : ℝ → ℝ) (ρ₀ : LocalAlg S Y)
    (ρ : ℝ → LocalAlg S Y) :
    IsAdiabaticEvolution H₀ V ε η f ρ₀ ρ ↔
      (∀ t : ℝ, t ≤ -1 → ρ t = ρ₀) ∧
      Differentiable ℝ ρ ∧
      ∀ t : ℝ,
        (Complex.I * (η : ℂ)) • deriv ρ t = comm (timeDependentHamiltonian H₀ V ε f t) (ρ t) :=
  Iff.rfl

/-- Heisenberg time evolution `τ_{t,s}` generated by `H_ε(·) / η`, characterized as a
two-parameter family of `ℂ`-linear maps satisfying Schrödinger–Heisenberg trace duality
`\mathrm{tr}(A ρ(t)) = \mathrm{tr}(τ_{t,-1}(A) ρ₀)` for any adiabatic evolution `ρ` starting
from `ρ₀` (Section 6, line 1403). -/
def IsHeisenbergEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S] {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (ε η : ℝ) (f : ℝ → ℝ)
    (τ : ℝ → ℝ → LocalAlg S Y → LocalAlg S Y) : Prop :=
  (∀ t s : ℝ, IsLinearMap ℂ (τ t s)) ∧
  ∀ (ρ₀ : LocalAlg S Y) (ρ : ℝ → LocalAlg S Y),
    IsAdiabaticEvolution H₀ V ε η f ρ₀ ρ →
    ∀ (t : ℝ) (A : LocalAlg S Y),
      (A * ρ t).trace = (τ t (-1) A * ρ₀).trace

theorem isHeisenbergEvolution_def {Λ S : Type*} [DecidableEq Λ] [Fintype S] {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (ε η : ℝ) (f : ℝ → ℝ)
    (τ : ℝ → ℝ → LocalAlg S Y → LocalAlg S Y) :
    IsHeisenbergEvolution H₀ V ε η f τ ↔
      (∀ t s : ℝ, IsLinearMap ℂ (τ t s)) ∧
      ∀ (ρ₀ : LocalAlg S Y) (ρ : ℝ → LocalAlg S Y),
        IsAdiabaticEvolution H₀ V ε η f ρ₀ ρ →
        ∀ (t : ℝ) (A : LocalAlg S Y),
          (A * ρ t).trace = (τ t (-1) A * ρ₀).trace :=
  Iff.rfl

/-- Response functional
`\Sigma_{\rho_0, A}^{\varepsilon, \eta, f}(t) := \mathrm{tr}(A \rho(t)) - \mathrm{tr}(A \rho_0)`. -/
def responseFunctional {Λ S : Type*} [DecidableEq Λ] [Fintype S] {Y : Finset Λ}
    (ρ₀ : LocalAlg S Y) (ρ : ℝ → LocalAlg S Y) (A : LocalAlg S Y) (t : ℝ) : ℂ :=
  (A * ρ t).trace - (A * ρ₀).trace

theorem responseFunctional_def {Λ S : Type*} [DecidableEq Λ] [Fintype S] {Y : Finset Λ}
    (ρ₀ : LocalAlg S Y) (ρ : ℝ → LocalAlg S Y) (A : LocalAlg S Y) (t : ℝ) :
    responseFunctional ρ₀ ρ A t = (A * ρ t).trace - (A * ρ₀).trace :=
  rfl

/-- Filter function `w_g ∈ L^1(ℝ)` (`\label{rmk:explicit-response-coefficients}`,
`\eqref{eq:wbound}`): nonnegative, normalized to `∫ w_g = 1`, with Fourier transform supported in
`[-g, g]`, and sub-exponential decay `|w_g(t)| ≤ C exp(-|t|^p)` for every `p ∈ (0, 1)`. -/
abbrev IsFilterFunction (w : ℝ → ℝ) (g : ℝ) : Prop :=
  QuantumSpin.IsFilterFunction w g

/-- Quasi-local inverse of the Liouvillian
`\mathcal{I}_{H, g}(O) := \int_{\mathbb{R}} \mathrm{d}t \, w_g(t) \int_0^t \mathrm{d}s \,`
`e^{\mathrm{i} H s} O e^{-\mathrm{i} H s}`. -/
abbrev inverseLiouvillian {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} (H : LocalAlg S Y) (w : ℝ → ℝ) (O : LocalAlg S Y) : LocalAlg S Y :=
  QuantumSpin.inverseLiouvillian H w O

/-- First-order Kubo response coefficient
`\sigma_{\rho, 1}^A = -\mathrm{i} \, \mathrm{tr}([\mathcal{I}_{H_0, g}(V), A] \rho)`
(`\eqref{eq:Kubo}`). -/
def kuboCoefficient {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S] {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (w : ℝ → ℝ) (ρ : LocalAlg S Y) (A : LocalAlg S Y) : ℂ :=
  -Complex.I * (comm (inverseLiouvillian H₀ w V) A * ρ).trace

theorem kuboCoefficient_def {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} (H₀ V : LocalAlg S Y) (w : ℝ → ℝ) (ρ : LocalAlg S Y) (A : LocalAlg S Y) :
    kuboCoefficient H₀ V w ρ A =
      -Complex.I * (comm (inverseLiouvillian H₀ w V) A * ρ).trace :=
  rfl

end ResponseDefinitions

/-! ### 2. Explicit Filter/Switching Realizations and Unitary Dynamics -/

section FilterSwitchingAndDynamics

/-- Existence of an even bandlimited sub-exponential filter function for every `g > 0`. -/
theorem exists_isFilterFunction {g : ℝ} (hg : 0 < g) :
    ∃ w : ℝ → ℝ, IsFilterFunction w g ∧ ∀ t : ℝ, w (-t) = w t :=
  ⟨Fourier.inghamFilter g, QuantumSpin.isFilterFunction_inghamFilter hg⟩

/-- Non-vacuity witness for `IsSwitchingFunction` at every derivative order `k : ℕ`. -/
theorem exists_isSwitchingFunction (k : ℕ) :
    ∃ Cswitch > 0, IsSwitchingFunction smoothSwitch k Cswitch := by
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_iteratedDeriv_smoothSwitch k
  exact ⟨C, hC_pos, (QuantumSpin.isSwitchingFunction_def smoothSwitch k C).mpr
    ⟨contDiff_smoothSwitch k, smoothSwitch_mem_Icc,
      smoothSwitch_eq_zero_of_le, smoothSwitch_eq_one_of_nonneg, hC⟩⟩

/-- Unitary adiabatic evolution `ρ(t) = U_{ε,η,f}(t, -1) ρ₀ U_{ε,η,f}(t, -1)ᴴ` generated by the
scaled time-dependent Hamiltonian `η⁻¹ (H₀ + ε f(u) V)`. -/
abbrev adiabaticEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} (H₀ V : LocalAlg S Y) (ε η : ℝ) (f : ℝ → ℝ)
    (ρ₀ : LocalAlg S Y) (t : ℝ) : LocalAlg S Y :=
  QuantumSpin.adiabaticUnitaryState H₀ V ε η f ρ₀ t

/-- Unitary Heisenberg evolution `τ_{t,s}(A) = U_{ε,η,f}(t, s)ᴴ A U_{ε,η,f}(t, s)` generated by
`η⁻¹ (H₀ + ε f(u) V)`. -/
def heisenbergEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} (H₀ V : LocalAlg S Y) (ε η : ℝ) (f : ℝ → ℝ)
    (t s : ℝ) (A : LocalAlg S Y) : LocalAlg S Y :=
  QuantumSpin.timeDepHeisenberg
    (fun u => (η⁻¹ : ℝ) • timeDependentHamiltonian H₀ V ε f u) t s A

theorem heisenbergEvolution_def {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} (H₀ V : LocalAlg S Y) (ε η : ℝ) (f : ℝ → ℝ)
    (t s : ℝ) (A : LocalAlg S Y) :
    heisenbergEvolution H₀ V ε η f t s A =
      QuantumSpin.timeDepHeisenberg
        (fun u => (η⁻¹ : ℝ) • timeDependentHamiltonian H₀ V ε f u) t s A :=
  rfl

/-- Any Hermitian Hamiltonian `K` commutes with its Gibbs density matrix
`gibbsDensityMatrix K β`. -/
theorem commute_gibbsDensityMatrix {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian) (β : ℝ) :
    K * gibbsDensityMatrix K β = gibbsDensityMatrix K β * K := by
  rw [gibbsDensityMatrix_eq_trace_inv_smul_exp hK β, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hcomm : Commute K (-(β • K)) := by
    rw [← Complex.coe_smul β K, ← neg_smul]
    exact (Commute.refl K).smul_right _
  exact (hcomm.exp_right).eq

/-- Any Hermitian Hamiltonian `K` commutes with its normalized ground-state projection
`groundStateProj hK`. -/
theorem commute_groundStateProj {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    [Nonempty S] {Y : Finset Λ} {K : LocalAlg S Y} (hK : K.IsHermitian) :
    K * groundStateProj hK = groundStateProj hK * K := by
  let U : Matrix (Y → S) (Y → S) ℂ := hK.eigenvectorUnitary
  let n : ℕ := Fintype.card (↥Y → S)
  have hn : 0 < n := @Fintype.card_pos (↥Y → S) inferInstance inferInstance
  let emin : ℝ := hK.eigenvalues₀ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let mult : ℕ := (Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card
  let D_eig : Matrix (Y → S) (Y → S) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hK.eigenvalues)
  let D_gs : Matrix (Y → S) (Y → S) ℂ :=
    Matrix.diagonal fun i => if hK.eigenvalues i = emin then ((mult : ℂ))⁻¹ else 0
  have hK_eq : K = U * D_eig * Uᴴ := hK.spectral_theorem
  have hgs_eq : groundStateProj hK = U * D_gs * Uᴴ := QuantumSpin.groundStateProj_def hK
  have hunit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK.eigenvectorUnitary
  have hdiag_comm : D_eig * D_gs = D_gs * D_eig := by
    ext i j
    simp only [D_eig, D_gs, Matrix.diagonal_mul_diagonal, mul_comm]
  calc K * groundStateProj hK
      = (U * D_eig * Uᴴ) * (U * D_gs * Uᴴ) := by rw [← hK_eq, ← hgs_eq]
    _ = U * D_eig * (Uᴴ * U) * D_gs * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D_eig * D_gs) * Uᴴ := by rw [hunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (D_gs * D_eig) * Uᴴ := by rw [hdiag_comm]
    _ = U * D_gs * (Uᴴ * U) * D_eig * Uᴴ := by
        rw [hunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U * D_gs * Uᴴ) * (U * D_eig * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = groundStateProj hK * K := by rw [← hK_eq, ← hgs_eq]

private lemma continuous_scaledTimeDepHam {Λ S : Type*} {Y : Finset Λ}
    (H₀ V : LocalAlg S Y) (ε η : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun u => (η⁻¹ : ℝ) • timeDependentHamiltonian H₀ V ε f u := by
  have hV_term : Continuous fun u : ℝ => (ε * f u) • V :=
    (continuous_const.mul hf).smul continuous_const
  have hH : Continuous (timeDependentHamiltonian H₀ V ε f) :=
    continuous_const.add hV_term
  exact (continuous_const : Continuous fun _ : ℝ => (η⁻¹ : ℝ)).smul hH

private lemma isHermitian_scaledTimeDepHam {Λ S : Type*} {Y : Finset Λ}
    {H₀ V : LocalAlg S Y} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (ε η : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    ((η⁻¹ : ℝ) • timeDependentHamiltonian H₀ V ε f u).IsHermitian := by
  have hV' : ((ε * f u) • V).IsHermitian :=
    ((IsSelfAdjoint.all (ε * f u)).smul hV.isSelfAdjoint).isHermitian
  exact ((IsSelfAdjoint.all η⁻¹).smul (hH₀.add hV').isSelfAdjoint).isHermitian

/-- `adiabaticEvolution` solves the adiabatic von Neumann equation `IsAdiabaticEvolution`
whenever `H₀, V` are Hermitian, `η > 0`, `f` is continuous with `f(t) = 0` for `t ≤ -1`,
and `[H₀, ρ₀] = 0`. -/
theorem isAdiabaticEvolution_adiabaticEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] {Y : Finset Λ} {H₀ V : LocalAlg S Y}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) {ε η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_zero : ∀ t : ℝ, t ≤ -1 → f t = 0)
    {ρ₀ : LocalAlg S Y} (hcomm : H₀ * ρ₀ = ρ₀ * H₀) :
    IsAdiabaticEvolution H₀ V ε η f ρ₀ (adiabaticEvolution H₀ V ε η f ρ₀) := by
  let H_s : ℝ → LocalAlg S Y := fun u => (η⁻¹ : ℝ) • timeDependentHamiltonian H₀ V ε f u
  have hH_cont : Continuous H_s := continuous_scaledTimeDepHam H₀ V ε η hf_cont
  have hH_herm : ∀ u, (H_s u).IsHermitian := isHermitian_scaledTimeDepHam hH₀ hV ε η f
  have had_eq : adiabaticEvolution H₀ V ε η f ρ₀ = fun t =>
      QuantumSpin.timeDepUnitary H_s t (-1) * ρ₀ *
        (QuantumSpin.timeDepUnitary H_s t (-1))ᴴ :=
    funext fun t => QuantumSpin.adiabaticUnitaryState_def H₀ V ε η f ρ₀ t
  have hd_ρ : ∀ t : ℝ, HasDerivAt (adiabaticEvolution H₀ V ε η f ρ₀)
      (-(Complex.I • (H_s t * adiabaticEvolution H₀ V ε η f ρ₀ t -
        adiabaticEvolution H₀ V ε η f ρ₀ t * H_s t))) t := fun t => by
    have hdU := QuantumSpin.hasDerivAt_timeDepUnitary hH_cont (-1) t
    have hdU_adj := QuantumSpin.hasDerivAt_timeDepUnitary_conjTranspose hH_cont hH_herm (-1) t
    rw [had_eq]
    refine ((hdU.mul_const ρ₀).mul hdU_adj).congr_deriv ?_
    change (-(Complex.I • H_s t) * QuantumSpin.timeDepUnitary H_s t (-1)) * ρ₀ *
          (QuantumSpin.timeDepUnitary H_s t (-1))ᴴ +
        QuantumSpin.timeDepUnitary H_s t (-1) * ρ₀ *
          ((QuantumSpin.timeDepUnitary H_s t (-1))ᴴ * (Complex.I • H_s t)) =
      -(Complex.I • (H_s t * (QuantumSpin.timeDepUnitary H_s t (-1) * ρ₀ *
          (QuantumSpin.timeDepUnitary H_s t (-1))ᴴ) -
        (QuantumSpin.timeDepUnitary H_s t (-1) * ρ₀ *
          (QuantumSpin.timeDepUnitary H_s t (-1))ᴴ) * H_s t))
    simp only [Matrix.mul_assoc, Matrix.neg_mul,
      smul_mul_assoc, mul_smul_comm, ← smul_neg, ← smul_add]
    congr 1
    abel
  refine ⟨?_, fun t => (hd_ρ t).differentiableAt, fun t => ?_⟩
  · intro t ht
    dsimp only [adiabaticEvolution]
    rw [QuantumSpin.adiabaticUnitaryState_def]
    refine QuantumSpin.timeDepUnitary_conj_eq_self_of_commute hH_cont hH_herm fun u hu => ?_
    have hus : u ≤ -1 := (Set.uIcc_of_ge ht ▸ hu).2
    have hHu : H_s u = (η⁻¹ : ℝ) • H₀ := by
      simp [H_s, timeDependentHamiltonian_def, hf_zero u hus]
    rw [hHu, Matrix.smul_mul, Matrix.mul_smul, hcomm]
  · rw [(hd_ρ t).deriv]
    have hHs_comm : (η : ℂ) • (H_s t * adiabaticEvolution H₀ V ε η f ρ₀ t -
        adiabaticEvolution H₀ V ε η f ρ₀ t * H_s t) =
        comm (timeDependentHamiltonian H₀ V ε f t) (adiabaticEvolution H₀ V ε η f ρ₀ t) := by
      simp only [H_s, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← Complex.coe_smul,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hη.ne', Complex.ofReal_one,
        one_smul, comm_def]
    calc (Complex.I * (η : ℂ)) •
          (-(Complex.I • (H_s t * adiabaticEvolution H₀ V ε η f ρ₀ t -
            adiabaticEvolution H₀ V ε η f ρ₀ t * H_s t)))
        = (-(Complex.I * Complex.I)) •
            ((η : ℂ) • (H_s t * adiabaticEvolution H₀ V ε η f ρ₀ t -
              adiabaticEvolution H₀ V ε η f ρ₀ t * H_s t)) := by
          rw [smul_neg, ← neg_smul, smul_smul, smul_smul]
          congr 1
          ring
      _ = comm (timeDependentHamiltonian H₀ V ε f t) (adiabaticEvolution H₀ V ε η f ρ₀ t) := by
          rw [Complex.I_mul_I, neg_neg, one_smul, hHs_comm]

/-- Uniqueness of adiabatic evolution: any solution `ρ` of `IsAdiabaticEvolution` coincides
everywhere with `adiabaticEvolution`. -/
theorem eq_adiabaticEvolution_of_isAdiabaticEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] {Y : Finset Λ} {H₀ V : LocalAlg S Y}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) {ε η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {ρ₀ : LocalAlg S Y} {ρ : ℝ → LocalAlg S Y}
    (hρ : IsAdiabaticEvolution H₀ V ε η f ρ₀ ρ) :
    ρ = adiabaticEvolution H₀ V ε η f ρ₀ := by
  let H_s : ℝ → LocalAlg S Y := fun u => (η⁻¹ : ℝ) • timeDependentHamiltonian H₀ V ε f u
  have hH_cont : Continuous H_s := continuous_scaledTimeDepHam H₀ V ε η hf_cont
  have hH_herm : ∀ u, (H_s u).IsHermitian := isHermitian_scaledTimeDepHam hH₀ hV ε η f
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hode : ∀ u : ℝ, HasDerivAt ρ (-(Complex.I • (H_s u * ρ u - ρ u * H_s u))) u := fun u => by
    refine (hρ.2.1 u).hasDerivAt.congr_deriv ?_
    have h1 := congrArg (fun x => (Complex.I * (η : ℂ))⁻¹ • x) (hρ.2.2 u)
    have hmul : (Complex.I * (η : ℂ))⁻¹ * (Complex.I * (η : ℂ)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero hη_ne)
    rw [smul_smul, hmul, one_smul] at h1
    rw [h1]
    simp only [H_s, comm_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← Complex.coe_smul,
      smul_smul, Complex.ofReal_inv]
    rw [← neg_smul]
    congr 1
    rw [mul_inv, Complex.inv_I]
    ring
  funext t
  dsimp only [adiabaticEvolution]
  rw [QuantumSpin.eq_timeDepUnitary_conj_of_hasDerivAt hH_cont hH_herm hode (-1) t,
    hρ.1 (-1) le_rfl, QuantumSpin.adiabaticUnitaryState_def]
  rfl

/-- `heisenbergEvolution` preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_heisenbergEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {Y : Finset Λ} {H₀ V : LocalAlg S Y} (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    {ε η : ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f) (t s : ℝ) (B : LocalAlg S Y) :
    ‖heisenbergEvolution H₀ V ε η f t s B‖ = ‖B‖ :=
  QuantumSpin.l2_opNorm_timeDepHeisenberg
    (continuous_scaledTimeDepHam H₀ V ε η hf_cont)
    (isHermitian_scaledTimeDepHam hH₀ hV ε η f) t s B

/-- `heisenbergEvolution` satisfies `IsHeisenbergEvolution` (linearity and Schrödinger–Heisenberg
trace duality with any adiabatic evolution). -/
theorem isHeisenbergEvolution_heisenbergEvolution {Λ S : Type*} [DecidableEq Λ] [Fintype S]
    [DecidableEq S] {Y : Finset Λ} {H₀ V : LocalAlg S Y}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) {ε η : ℝ} (hη : 0 < η)
    {f : ℝ → ℝ} (hf_cont : Continuous f) :
    IsHeisenbergEvolution H₀ V ε η f (heisenbergEvolution H₀ V ε η f) := by
  let H_s : ℝ → LocalAlg S Y := fun u => (η⁻¹ : ℝ) • timeDependentHamiltonian H₀ V ε f u
  have hH_cont : Continuous H_s := continuous_scaledTimeDepHam H₀ V ε η hf_cont
  have hH_herm : ∀ u, (H_s u).IsHermitian := isHermitian_scaledTimeDepHam hH₀ hV ε η f
  have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  refine ⟨fun t s => ⟨QuantumSpin.timeDepHeisenberg_add H_s t s,
    QuantumSpin.timeDepHeisenberg_smul H_s t s⟩, fun ρ₀ ρ hρ t A => ?_⟩
  have hρ_ode : ∀ u : ℝ, Complex.I • deriv ρ u = H_s u * ρ u - ρ u * H_s u := fun u => by
    have h1 := congrArg (fun x => ((η : ℂ))⁻¹ • x) (hρ.2.2 u)
    rw [smul_smul, show ((η : ℂ))⁻¹ * (Complex.I * (η : ℂ)) = Complex.I by
      field_simp [hη_ne]] at h1
    rw [h1]
    simp only [H_s, comm_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, ← Complex.coe_smul,
      Complex.ofReal_inv]
  have hdual := QuantumSpin.trace_mul_eq_timeDepHeisenberg_trace
    hH_cont hH_herm hρ.2.1 hρ_ode t (-1) A
  rw [hρ.1 (-1) le_rfl] at hdual
  rw [Matrix.trace_mul_comm A (ρ t), hdual,
    Matrix.trace_mul_comm ρ₀ (QuantumSpin.timeDepHeisenberg H_s t (-1) A),
    heisenbergEvolution_def]

end FilterSwitchingAndDynamics

/-! ### 3. Operator-Norm and Density-Matrix Trace Helper Bounds -/

section TraceAndExpectationHelpers

variable {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]

/-- `TauCeti.QuantumSpin.expectation h` is contractive in the `L²`-operator norm. -/
theorem norm_expectation_le [Nonempty S] {X Y : Finset Λ} (h : X ⊆ Y) (F : LocalAlg S Y) :
    ‖TauCeti.QuantumSpin.expectation h F‖ ≤ ‖F‖ := by
  let E : LocalAlg S X := TauCeti.QuantumSpin.expectation h F
  have hcond_eq : condExp h F = localEmbed h E := rfl
  have hE_le_cond : ‖E‖ ≤ ‖localEmbed h E‖ := by
    let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
    let K := {i : Y // (i : Λ) ∉ X}
    obtain ⟨s₀⟩ := ‹Nonempty S›
    let ζ₀ : K → S := fun _ => s₀
    let M : Matrix ((X → S) × (K → S)) ((X → S) × (K → S)) ℂ :=
      E ⊗ₖ (1 : Matrix (K → S) (K → S) ℂ)
    have hentry : ∀ i i' : Y → S, (localEmbed h E) i i' = M (e i) (e i') := by
      intro i i'
      have hsub := congrFun (congrFun (TauCeti.QuantumSpin.submatrix_inclusion h E) (e i)) (e i')
      change (TauCeti.QuantumSpin.inclusion h E) i i' = M (e i) (e i')
      simpa [M, e] using hsub
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
    intro u
    let w : EuclideanSpace ℂ (Y → S) :=
      WithLp.toLp 2 fun i => if (e i).2 = ζ₀ then u.ofLp (e i).1 else 0
    have hw_norm : ‖w‖ = ‖u‖ := by
      have hsq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single ζ₀]
        · simp [w]
        · intro ζ _ hζ
          simp [w, hζ]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg u)).mp hsq
    have hmul : ∀ σ : X → S,
        ((localEmbed h E) *ᵥ w.ofLp) (e.symm (σ, ζ₀)) = (E *ᵥ u.ofLp) σ := by
      intro σ
      simp only [Matrix.mulVec, dotProduct, hentry, w]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      rw [Finset.sum_eq_single ζ₀]
      · simp [M]
      · intro ζ _ hζ
        simp [hζ]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hlhs_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E u‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h E) w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun σ _ => ?_
      have hterm : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) E u).ofLp σ‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h E) w).ofLp (e.symm (σ, ζ₀))‖ ^ 2 := by
        change ‖(E *ᵥ u.ofLp) σ‖ ^ 2 = ‖((localEmbed h E) *ᵥ w.ofLp) (e.symm (σ, ζ₀))‖ ^ 2
        rw [hmul]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun ζ : K → S =>
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h E) w).ofLp (e.symm (σ, ζ))‖ ^ 2)
        (fun ζ _ => sq_nonneg _) (Finset.mem_univ ζ₀)
    have hEw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h E) w‖ ≤
        ‖localEmbed h E‖ * ‖w‖ := by
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
        ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h E)) w
    have hlhs_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E u‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h E) w‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlhs_sq
    exact hlhs_le.trans (hEw.trans_eq (by rw [hw_norm]))
  exact hE_le_cond.trans ((le_of_eq (congrArg norm hcond_eq.symm)).trans (norm_condExp_le h F))

/-- Diagonal entries in the eigenbasis of a Hermitian matrix are bounded by its operator norm. -/
private lemma norm_eigenvectorUnitary_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℂ} (hK : K.IsHermitian) (M : Matrix ι ι ℂ) (i : ι) :
    ‖(((hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * M *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)) i i)‖ ≤ ‖M‖ := by
  let U : Matrix ι ι ℂ := hK.eigenvectorUnitary
  let v : EuclideanSpace ℂ ι := hK.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := (hK.eigenvectorBasis.orthonormal).1 i
  have hinner : ((Uᴴ * M * U) i i) = inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) M v) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, v, U, Matrix.IsHermitian.eigenvectorUnitary_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change star ((hK.eigenvectorBasis i).ofLp a) * M a b * (hK.eigenvectorBasis i).ofLp b =
      M a b * (hK.eigenvectorBasis i).ofLp b * star ((hK.eigenvectorBasis i).ofLp a)
    ring
  rw [hinner]
  calc ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) M v)‖
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ := norm_inner_le_norm _ _
    _ ≤ ‖M‖ := by
        have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) v
        rw [hv_norm, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at h1
        rw [hv_norm, one_mul]
        exact h1

/-- Trace of `M * gibbsDensityMatrix K β` is bounded in norm by `‖M‖`. -/
theorem norm_trace_mul_gibbsDensityMatrix_le [Nonempty S] {Y : Finset Λ}
    {K : LocalAlg S Y} (hK : K.IsHermitian) (β : ℝ) (M : LocalAlg S Y) :
    ‖(M * gibbsDensityMatrix K β).trace‖ ≤ ‖M‖ := by
  let U := hK.eigenvectorUnitary
  let w : (Y → S) → ℝ := fun i => Real.exp (-β * hK.eigenvalues i)
  let Z : ℝ := ∑ i : Y → S, w i
  have hw_pos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ => hw_pos i) Finset.univ_nonempty
  have hexp : NormedSpace.exp (-(β • K)) =
      (U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ)) *
        (U : Matrix (Y → S) (Y → S) ℂ)ᴴ := by
    let e := Unitary.conjStarAlgAut ℂ (Matrix (Y → S) (Y → S) ℂ) U
    have hK_diag : -(β • K) =
        e (Matrix.diagonal (fun i => ((-β * hK.eigenvalues i : ℝ) : ℂ))) := by
      conv_lhs => rw [hK.spectral_theorem]
      ext i j
      simp only [e, Unitary.conjStarAlgAut_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Function.comp_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.ofReal_mul, Complex.ofReal_neg]
      rw [Complex.real_smul, ← neg_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : b = a
      · subst ha
        simp only [↓reduceIte]
        change -(β : ℂ) * ((U : Matrix (Y → S) (Y → S) ℂ) i b * (hK.eigenvalues b : ℂ)) =
          (U : Matrix (Y → S) (Y → S) ℂ) i b * (-(β : ℂ) * (hK.eigenvalues b : ℂ))
        ring
      · simp only [ha, ↓reduceIte, mul_zero]
    have he_cont : Continuous e := by
      change Continuous fun N : Matrix (Y → S) (Y → S) ℂ =>
        (U : Matrix (Y → S) (Y → S) ℂ) * N * star (U : Matrix (Y → S) (Y → S) ℂ)
      fun_prop
    have hexp0 : NormedSpace.exp (-(β • K)) =
        e (NormedSpace.exp (Matrix.diagonal (fun i => ((-β * hK.eigenvalues i : ℝ) : ℂ)))) := by
      rw [hK_diag]
      exact (map_exp_of_mem_ball (𝕂 := ℂ) e he_cont _ (by simp [expSeries_radius_eq_top])).symm
    rw [hexp0, Matrix.exp_diagonal]
    simp only [e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, w]
    congr 2
    ext k j
    simp [Matrix.diagonal_apply, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have htrace_exp : (NormedSpace.exp (-(β • K))).trace = (Z : ℂ) := by
    rw [hexp]
    calc ((U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ)) *
            (U : Matrix (Y → S) (Y → S) ℂ)ᴴ).trace
        = (((U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ))) *
            (U : Matrix (Y → S) (Y → S) ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((U : Matrix (Y → S) (Y → S) ℂ)ᴴ *
            ((U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
      _ = (((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * (U : Matrix (Y → S) (Y → S) ℂ)) *
            Matrix.diagonal (fun i => (w i : ℂ))).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (w i : ℂ))).trace := by
          have hunit : (U : Matrix (Y → S) (Y → S) ℂ)ᴴ * (U : Matrix (Y → S) (Y → S) ℂ) = 1 :=
            Unitary.coe_star_mul_self hK.eigenvectorUnitary
          rw [hunit, Matrix.one_mul]
      _ = (Z : ℂ) := by simp [Matrix.trace, Matrix.diag, Z]
  have htrace_M : (M * gibbsDensityMatrix K β).trace =
      ∑ i : Y → S, (((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * M *
        (U : Matrix (Y → S) (Y → S) ℂ)) i i) * ((w i / Z : ℝ) : ℂ) := by
    rw [gibbsDensityMatrix_eq_trace_inv_smul_exp hK β, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, htrace_exp, hexp]
    have hcyc : (M * ((U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ)) *
          (U : Matrix (Y → S) (Y → S) ℂ)ᴴ)).trace =
        ∑ i : Y → S, (((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * M *
          (U : Matrix (Y → S) (Y → S) ℂ)) i i) * (w i : ℂ) := by
      calc (M * ((U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ)) *
              (U : Matrix (Y → S) (Y → S) ℂ)ᴴ)).trace
          = ((M * (U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ))) *
              (U : Matrix (Y → S) (Y → S) ℂ)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = ((U : Matrix (Y → S) (Y → S) ℂ)ᴴ *
              (M * (U : Matrix (Y → S) (Y → S) ℂ) * Matrix.diagonal (fun i => (w i : ℂ)))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * M * (U : Matrix (Y → S) (Y → S) ℂ)) *
              Matrix.diagonal (fun i => (w i : ℂ))).trace := by simp only [Matrix.mul_assoc]
        _ = ∑ i : Y → S, (((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * M *
              (U : Matrix (Y → S) (Y → S) ℂ)) i i) * (w i : ℂ) := by
              simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hcyc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [htrace_M]
  calc ‖∑ i : Y → S, (((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * M *
          (U : Matrix (Y → S) (Y → S) ℂ)) i i) * ((w i / Z : ℝ) : ℂ)‖
      ≤ ∑ i : Y → S, ‖(((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * M *
          (U : Matrix (Y → S) (Y → S) ℂ)) i i) * ((w i / Z : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : Y → S, ‖(((U : Matrix (Y → S) (Y → S) ℂ)ᴴ * M *
          (U : Matrix (Y → S) (Y → S) ℂ)) i i)‖ * (w i / Z) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hw_pos i).le hZ_pos.le)]
    _ ≤ ∑ i : Y → S, ‖M‖ * (w i / Z) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (norm_eigenvectorUnitary_diag_le hK M i)
            (div_nonneg (hw_pos i).le hZ_pos.le)
    _ = ‖M‖ * (∑ i : Y → S, w i / Z) := by rw [← Finset.mul_sum]
    _ = ‖M‖ := by rw [← Finset.sum_div, div_self hZ_pos.ne', mul_one]

/-- Trace of `M * groundStateProj hK` is bounded in norm by `‖M‖`. -/
theorem norm_trace_mul_groundStateProj_le [Nonempty S] {Y : Finset Λ}
    {K : LocalAlg S Y} (hK : K.IsHermitian) (M : LocalAlg S Y) :
    ‖(M * groundStateProj hK).trace‖ ≤ ‖M‖ := by
  let U : Matrix (Y → S) (Y → S) ℂ := hK.eigenvectorUnitary
  let n : ℕ := Fintype.card (↥Y → S)
  have hn : 0 < n := @Fintype.card_pos (↥Y → S) inferInstance inferInstance
  let emin : ℝ := hK.eigenvalues₀ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let mult : ℕ := (Finset.univ.filter fun j : Fin n => hK.eigenvalues₀ j = emin).card
  have hmult_pos : 0 < mult := by
    refine Finset.card_pos.mpr ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_⟩
    simp [emin]
  let d : (Y → S) → ℝ := fun i => if hK.eigenvalues i = emin then (mult : ℝ)⁻¹ else 0
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i => by
    dsimp only [d]
    split_ifs <;> positivity
  have hd_sum : (∑ i : Y → S, d i) = 1 := by
    let e : Fin n ≃ (Y → S) := Fintype.equivOfCardEq (Fintype.card_fin n)
    have hcard_eq : (Finset.univ.filter fun i : Y → S => hK.eigenvalues i = emin).card = mult := by
      dsimp only [mult]
      refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro a _ b _ h
        exact e.symm.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨e j, ?_, e.symm_apply_apply j⟩
        have heq : hK.eigenvalues (e j) = hK.eigenvalues₀ j :=
          hK.eigenvalues_apply_equivOfCardEq j
        rw [heq]
        exact hj
    have hsum_sub : (∑ i ∈ Finset.univ.filter (fun i : Y → S => hK.eigenvalues i = emin), d i) =
        ∑ i : Y → S, d i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hne : hK.eigenvalues i ≠ emin := fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [d, hne]
    calc ∑ i : Y → S, d i
        = ∑ i ∈ Finset.univ.filter (fun i : Y → S => hK.eigenvalues i = emin), d i := hsum_sub.symm
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Y → S => hK.eigenvalues i = emin), (mult : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hmem : hK.eigenvalues i = emin := (Finset.mem_filter.mp hi).2
          simp [d, hmem]
      _ = (mult : ℝ) * (mult : ℝ)⁻¹ := by rw [Finset.sum_const, hcard_eq, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hmult_pos.ne')
  have htrace_M : (M * groundStateProj hK).trace =
      ∑ i : Y → S, ((Uᴴ * M * U) i i) * (d i : ℂ) := by
    change (M * QuantumSpin.groundStateProj hK).trace = _
    rw [QuantumSpin.groundStateProj_def]
    dsimp only
    calc (M * (U * Matrix.diagonal (fun i =>
            if hK.eigenvalues i = emin then ((mult : ℂ))⁻¹ else 0) * Uᴴ)).trace
        = ((M * U * Matrix.diagonal (fun i => (d i : ℂ))) * Uᴴ).trace := by
            have hd_cast : (fun i : Y → S =>
                if hK.eigenvalues i = emin then ((mult : ℂ))⁻¹ else 0) =
                fun i => (d i : ℂ) := by
              ext i
              dsimp only [d]
              split_ifs <;> simp
            rw [hd_cast]
            simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (M * U * Matrix.diagonal (fun i => (d i : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * M * U) * Matrix.diagonal (fun i => (d i : ℂ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Y → S, ((Uᴴ * M * U) i i) * (d i : ℂ) := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htrace_M]
  calc ‖∑ i : Y → S, ((Uᴴ * M * U) i i) * (d i : ℂ)‖
      ≤ ∑ i : Y → S, ‖((Uᴴ * M * U) i i) * (d i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : Y → S, ‖((Uᴴ * M * U) i i)‖ * d i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd_nonneg i)]
    _ ≤ ∑ i : Y → S, ‖M‖ * d i :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (norm_eigenvectorUnitary_diag_le hK M i) (hd_nonneg i)
    _ = ‖M‖ * ∑ i : Y → S, d i := by rw [← Finset.mul_sum]
    _ = ‖M‖ := by rw [hd_sum, mul_one]

/-- Trace of `M * (gibbsDensityMatrix K β - groundStateProj hK)` is bounded in norm by `2 ‖M‖`. -/
theorem norm_trace_mul_gibbs_sub_ground_le [Nonempty S] {Y : Finset Λ}
    {K : LocalAlg S Y} (hK : K.IsHermitian) (β : ℝ) (M : LocalAlg S Y) :
    ‖(M * (gibbsDensityMatrix K β - groundStateProj hK)).trace‖ ≤ 2 * ‖M‖ := by
  rw [Matrix.mul_sub, Matrix.trace_sub]
  calc ‖(M * gibbsDensityMatrix K β).trace - (M * groundStateProj hK).trace‖
      ≤ ‖(M * gibbsDensityMatrix K β).trace‖ + ‖(M * groundStateProj hK).trace‖ :=
        norm_sub_le _ _
    _ ≤ ‖M‖ + ‖M‖ :=
        add_le_add (norm_trace_mul_gibbsDensityMatrix_le hK β M)
          (norm_trace_mul_groundStateProj_le hK M)
    _ = 2 * ‖M‖ := by ring

end TraceAndExpectationHelpers

end Papers.arxiv_2610_25249
