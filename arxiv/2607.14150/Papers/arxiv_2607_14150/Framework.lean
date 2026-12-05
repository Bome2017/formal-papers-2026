module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Binandeh Dehaghani, Rafal Wisniewski,
   A. Pedro Aguiar, "Tensor Network Methods for Advection-Diffusion-Reaction Systems Using
   Quantum-Inspired Representations", arXiv:2607.14150, https://arxiv.org/abs/2607.14150v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nahid Binandeh Dehaghani, Rafal Wisniewski,
and A. Pedro Aguiar, "Tensor Network Methods for Advection-Diffusion-Reaction Systems Using
Quantum-Inspired Representations", arXiv:2607.14150 (v1), https://arxiv.org/abs/2607.14150v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY 4.0,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_14150/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ProjectedStep
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2607_14150.Background

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tensor-Network Discretization Framework for Advection–Diffusion–Reaction Equations

Continuous `p`-dimensional advection–diffusion–reaction (ADR) partial differential equations,
general `p`-dimensional matrix product operator (MPO) assembly and untruncated MPS explicit Euler
updates, explicit bond-dimension-3 Kazeev–Khoromskij binary finite-difference tridiagonal MPOs,
one- and two-dimensional centered advection/Laplacian/ADR MPO specializations, and discrete
inner-product and operator-norm bounds on `EuclideanSpace ℝ (Fin (2 ^ L))`.

## Main declarations

* `Papers.arxiv_2607_14150.coordDeriv1`, `coordDeriv2`, `continuousADROp`,
  `IsContinuousADRSolution`, `adrDispersionRate`, `adrExpMode`,
  `isContinuousADRSolution_adrExpMode`.
* `Papers.arxiv_2607_14150.mpoFinSum`, `adrMPO`, `adrEulerMPS`, `toKet_adrEulerMPS`,
  `toGrid_adrEulerMPS`, `decodeKet_toKet_adrEulerMPS_apply`.
* `Papers.arxiv_2607_14150.tridiagBondDim`, `tridiagCoreEntry`, `tridiagMPO`,
  `maxBondDim_tridiagMPO_le`, `maxBondDim_tridiagMPO_eq_three`, `toGridLinearMap_tridiagMPO_apply`.
* `Papers.arxiv_2607_14150.centeredLaplacian1DMPO`, `centeredAdvection1DMPO`, `adr1DMPO`,
  `centeredAdvection2DXMPO`, `centeredAdvection2DYMPO`, `centeredLaplacian2DXMPO`,
  `centeredLaplacian2DYMPO`, `adr2DMPO`.
* `Papers.arxiv_2607_14150.inner_centeredAdvection1DMPO_self_eq_zero`,
  `inner_centeredLaplacian1DMPO_self_nonpos`, `norm_centeredAdvection1DMPO_le`,
  `norm_centeredLaplacian1DMPO_le`.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2607.14150v1`):
* Section `\label{sec:QTN}` and `\label{eq:adr}` (continuous `p`-dimensional, 1D, and 2D ADR PDEs):
  `coordDeriv1`, `coordDeriv2`, `continuousADROp`, `IsContinuousADRSolution`,
  `IsContinuousADRSolution.deriv_time_eq_continuousADROp`,
  `isContinuousADRSolution_iff_continuousADROp`, `adrDispersionRate`, `adrExpMode`,
  `isContinuousADRSolution_adrExpMode`, `exists_nonzero_isContinuousADRSolution`.
* Section `\label{sec:QTN}` (`p`-dimensional ADR MPO, explicit Euler MPS update, grid decoding):
  `mpoFinSum`, `toGridLinearMap_mpoFinSum`, `toKetLinearMap_mpoFinSum`, `adrMPO`,
  `toGridLinearMap_adrMPO`, `toKetLinearMap_adrMPO`, `adrEulerMPS`, `toKet_adrEulerMPS`,
  `toGrid_adrEulerMPS`, `decodeKet_toKet_adrEulerMPS_apply`.
* Section `\label{sec:QTN}` and Section `\label{sec:experiments}` (bond-3 finite-difference MPOs
  in 1D and 2D row-major QTT encoding, skew-symmetry, dissipativity, and norm bounds):
  `tridiagMPO`, `maxBondDim_tridiagMPO_le`, `maxBondDim_tridiagMPO_eq_three`,
  `toGridLinearMap_tridiagMPO_apply`, `centeredLaplacian1DMPO`,
  `toGridLinearMap_centeredLaplacian1DMPO_interior`, `centeredAdvection1DMPO`,
  `toGridLinearMap_centeredAdvection1DMPO_interior`, `adr1DMPO`,
  `toGridLinearMap_adr1DMPO_eq_adrMPO`, `centeredAdvection2DXMPO`, `centeredAdvection2DYMPO`,
  `centeredLaplacian2DXMPO`, `centeredLaplacian2DYMPO`, `adr2DMPO`,
  `inner_centeredAdvection1DMPO_self_eq_zero`, `inner_centeredLaplacian1DMPO_self_nonpos`,
  `norm_centeredAdvection1DMPO_le`, `norm_centeredLaplacian1DMPO_le`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped InnerProductSpace Matrix TensorProduct
open PaperLib
namespace Papers.arxiv_2607_14150

/-! ### 1. Continuous `p`-dimensional advection–diffusion–reaction PDE -/
section ContinuousPDE
variable {p : ℕ}
/-- First coordinate partial derivative `∂_{x_j} u(x)` of `u : (Fin p → ℝ) → ℝ` at `x`. -/
noncomputable def coordDeriv1 (j : Fin p) (u : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) : ℝ :=
  deriv (fun s ↦ u (Function.update x j s)) (x j)
theorem coordDeriv1_def (j : Fin p) (u : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :
    coordDeriv1 j u x = deriv (fun s ↦ u (Function.update x j s)) (x j) := rfl
/-- Second unmixed coordinate partial derivative `∂²_{x_j x_j} u(x)` of `u` at `x`. -/
noncomputable def coordDeriv2 (j : Fin p) (u : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) : ℝ :=
  deriv (fun s' ↦ deriv (fun s ↦ u (Function.update x j s)) s') (x j)
theorem coordDeriv2_def (j : Fin p) (u : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :
    coordDeriv2 j u x = deriv (fun s' ↦ deriv (fun s ↦ u (Function.update x j s)) s') (x j) := rfl
/-- Spatial `p`-dimensional linear ADR differential operator `-c · ∇u(x) + ν Δu(x) + λ u(x)`. -/
noncomputable def continuousADROp (c : Fin p → ℝ) (ν lam : ℝ) (u : (Fin p → ℝ) → ℝ)
    (x : Fin p → ℝ) : ℝ :=
  - ∑ j : Fin p, c j * coordDeriv1 j u x + ν * ∑ j : Fin p, coordDeriv2 j u x + lam * u x
theorem continuousADROp_def (c : Fin p → ℝ) (ν lam : ℝ) (u : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :
    continuousADROp c ν lam u x =
      - ∑ j : Fin p, c j * coordDeriv1 j u x + ν * ∑ j : Fin p, coordDeriv2 j u x + lam * u x := rfl
/-- Classical pointwise solution predicate on `[0, T] × Ω` for the `p`-dimensional constant-velocity
ADR PDE `u_t + c · ∇u = ν Δu + λ u`, guarding time and first/second coordinate differentiability. -/
def IsContinuousADRSolution (Ω : Set (Fin p → ℝ)) (T : ℝ) (c : Fin p → ℝ) (ν lam : ℝ)
    (u : ℝ → (Fin p → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
    (∀ j : Fin p, DifferentiableAt ℝ (fun s ↦ u t (Function.update x j s)) (x j) ∧
      DifferentiableAt ℝ (fun s' ↦ deriv (fun s ↦ u t (Function.update x j s)) s') (x j)) ∧
    deriv (fun τ ↦ u τ x) t + ∑ j : Fin p, c j * coordDeriv1 j (u t) x =
      ν * ∑ j : Fin p, coordDeriv2 j (u t) x + lam * u t x
theorem isContinuousADRSolution_def (Ω : Set (Fin p → ℝ)) (T : ℝ) (c : Fin p → ℝ) (ν lam : ℝ)
    (u : ℝ → (Fin p → ℝ) → ℝ) :
    IsContinuousADRSolution Ω T c ν lam u ↔
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∀ j : Fin p, DifferentiableAt ℝ (fun s ↦ u t (Function.update x j s)) (x j) ∧
          DifferentiableAt ℝ (fun s' ↦ deriv (fun s ↦ u t (Function.update x j s)) s') (x j)) ∧
        deriv (fun τ ↦ u τ x) t + ∑ j : Fin p, c j * coordDeriv1 j (u t) x =
          ν * ∑ j : Fin p, coordDeriv2 j (u t) x + lam * u t x := Iff.rfl
@[simp, grind =] theorem isContinuousADRSolution_iff {Ω : Set (Fin p → ℝ)} {T : ℝ}
    {c : Fin p → ℝ} {ν lam : ℝ} {u : ℝ → (Fin p → ℝ) → ℝ} :
    IsContinuousADRSolution Ω T c ν lam u ↔
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∀ j : Fin p, DifferentiableAt ℝ (fun s ↦ u t (Function.update x j s)) (x j) ∧
          DifferentiableAt ℝ (fun s' ↦ deriv (fun s ↦ u t (Function.update x j s)) s') (x j)) ∧
        deriv (fun τ ↦ u τ x) t + ∑ j : Fin p, c j * coordDeriv1 j (u t) x =
          ν * ∑ j : Fin p, coordDeriv2 j (u t) x + lam * u t x := Iff.rfl
/-- Algebraic equivalence between `u_t + c · ∇u = ν Δu + λ u` and `u_t = continuousADROp`. -/
theorem deriv_time_add_advection_eq_iff (c : Fin p → ℝ) (ν lam : ℝ) (u : ℝ → (Fin p → ℝ) → ℝ)
    (t : ℝ) (x : Fin p → ℝ) :
    deriv (fun τ ↦ u τ x) t + ∑ j : Fin p, c j * coordDeriv1 j (u t) x =
        ν * ∑ j : Fin p, coordDeriv2 j (u t) x + lam * u t x ↔
      deriv (fun τ ↦ u τ x) t = continuousADROp c ν lam (u t) x := by
  rw [continuousADROp_def]; constructor <;> intro h <;> linarith
/-- Every classical ADR solution satisfies `∂_t u(t, x) = continuousADROp c ν lam (u t) x` on
`[0, T] × Ω`. -/
theorem IsContinuousADRSolution.deriv_time_eq_continuousADROp {Ω : Set (Fin p → ℝ)} {T : ℝ}
    {c : Fin p → ℝ} {ν lam : ℝ} {u : ℝ → (Fin p → ℝ) → ℝ}
    (hu : IsContinuousADRSolution Ω T c ν lam u) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {x : Fin p → ℝ} (hx : x ∈ Ω) :
    deriv (fun τ ↦ u τ x) t = continuousADROp c ν lam (u t) x :=
  (deriv_time_add_advection_eq_iff c ν lam u t x).mp (hu t ht x hx).2.2
/-- Equivalence between `IsContinuousADRSolution` and the evolution equation
`∂_t u(t, x) = continuousADROp c ν lam (u t) x` with time and coordinate differentiability. -/
theorem isContinuousADRSolution_iff_continuousADROp {Ω : Set (Fin p → ℝ)} {T : ℝ}
    {c : Fin p → ℝ} {ν lam : ℝ} {u : ℝ → (Fin p → ℝ) → ℝ} :
    IsContinuousADRSolution Ω T c ν lam u ↔
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∀ j : Fin p, DifferentiableAt ℝ (fun s ↦ u t (Function.update x j s)) (x j) ∧
          DifferentiableAt ℝ (fun s' ↦ deriv (fun s ↦ u t (Function.update x j s)) s') (x j)) ∧
        deriv (fun τ ↦ u τ x) t = continuousADROp c ν lam (u t) x := by
  rw [isContinuousADRSolution_iff]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ deriv_time_add_advection_eq_iff c ν lam u t x
/-- Dispersion/growth rate `-∑_j c_j k_j + ν ∑_j k_j² + λ` of an exponential mode `e^{ω t + k · x}`
for the `p`-dimensional ADR equation. -/
def adrDispersionRate (c : Fin p → ℝ) (ν lam : ℝ) (k : Fin p → ℝ) : ℝ :=
  - ∑ j : Fin p, c j * k j + ν * ∑ j : Fin p, k j ^ 2 + lam
theorem adrDispersionRate_def (c : Fin p → ℝ) (ν lam : ℝ) (k : Fin p → ℝ) :
    adrDispersionRate c ν lam k = - ∑ j : Fin p, c j * k j + ν * ∑ j : Fin p, k j ^ 2 + lam := rfl
/-- Exact smooth exponential wave/reaction mode
`u(t, x) = u₀ exp((-c · k + ν ‖k‖² + λ) t + k · x)` solving the `p`-dimensional ADR PDE. -/
noncomputable def adrExpMode (c : Fin p → ℝ) (ν lam : ℝ) (k : Fin p → ℝ) (u₀ : ℝ)
    (t : ℝ) (x : Fin p → ℝ) : ℝ :=
  u₀ * Real.exp (adrDispersionRate c ν lam k * t + ∑ j : Fin p, k j * x j)
theorem adrExpMode_def (c : Fin p → ℝ) (ν lam : ℝ) (k : Fin p → ℝ) (u₀ : ℝ)
    (t : ℝ) (x : Fin p → ℝ) :
    adrExpMode c ν lam k u₀ t x =
      u₀ * Real.exp (adrDispersionRate c ν lam k * t + ∑ j : Fin p, k j * x j) := rfl
private lemma hasDerivAt_adrExpMode_time (c : Fin p → ℝ) (ν lam : ℝ) (k : Fin p → ℝ) (u₀ : ℝ)
    (t : ℝ) (x : Fin p → ℝ) :
    HasDerivAt (fun τ ↦ adrExpMode c ν lam k u₀ τ x)
      (adrDispersionRate c ν lam k * adrExpMode c ν lam k u₀ t x) t := by
  have hlin : HasDerivAt (fun τ ↦ adrDispersionRate c ν lam k * τ + ∑ j : Fin p, k j * x j)
      (adrDispersionRate c ν lam k) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul (adrDispersionRate c ν lam k)).add_const
      (∑ j : Fin p, k j * x j)
  exact (hlin.exp.const_mul u₀).congr_deriv (by rw [adrExpMode_def]; ring)
private lemma sum_mul_update_eq (k x : Fin p → ℝ) (j : Fin p) (s : ℝ) :
    ∑ i : Fin p, k i * Function.update x j s i =
      (∑ i ∈ Finset.univ.erase j, k i * x i) + k j * s := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ k i * Function.update x j s i)
    (Finset.mem_univ j), Function.update_self, add_comm]
  exact congr_arg (· + k j * s) (Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
private lemma hasDerivAt_adrExpMode_update (c : Fin p → ℝ) (ν lam : ℝ) (k : Fin p → ℝ) (u₀ : ℝ)
    (t : ℝ) (x : Fin p → ℝ) (j : Fin p) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ adrExpMode c ν lam k u₀ t (Function.update x j s))
      (k j * adrExpMode c ν lam k u₀ t (Function.update x j s₀)) s₀ := by
  let C := adrDispersionRate c ν lam k * t + ∑ i ∈ Finset.univ.erase j, k i * x i
  have hlin : HasDerivAt (fun s ↦ C + k j * s) (k j) s₀ := by
    simpa [mul_one] using ((hasDerivAt_id s₀).const_mul (k j)).const_add C
  have hexp : HasDerivAt (fun s ↦ u₀ * Real.exp (C + k j * s))
      (k j * adrExpMode c ν lam k u₀ t (Function.update x j s₀)) s₀ :=
    (hlin.exp.const_mul u₀).congr_deriv (by
      rw [adrExpMode_def, sum_mul_update_eq]; dsimp [C]; rw [add_assoc]; ring)
  exact hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp [C]; rw [adrExpMode_def, sum_mul_update_eq, add_assoc])
/-- For every dimension `p`, spatial domain `Ω`, horizon `T`, velocity `c`, diffusivity `ν`,
reaction rate `lam`, wavevector `k`, and amplitude `u₀`, `adrExpMode c ν lam k u₀` is a classical
solution of the `p`-dimensional ADR equation on `[0, T] × Ω`. -/
theorem isContinuousADRSolution_adrExpMode (Ω : Set (Fin p → ℝ)) (T : ℝ) (c : Fin p → ℝ)
    (ν lam : ℝ) (k : Fin p → ℝ) (u₀ : ℝ) :
    IsContinuousADRSolution Ω T c ν lam (adrExpMode c ν lam k u₀) := by
  intro t _ x _
  have ht := hasDerivAt_adrExpMode_time c ν lam k u₀ t x
  have hsd : ∀ j : Fin p,
      (fun s' ↦ deriv (fun s ↦ adrExpMode c ν lam k u₀ t (Function.update x j s)) s') =
        fun s' ↦ k j * adrExpMode c ν lam k u₀ t (Function.update x j s') :=
    fun j ↦ funext fun s' ↦ (hasDerivAt_adrExpMode_update c ν lam k u₀ t x j s').deriv
  refine ⟨ht.differentiableAt, fun j ↦ ⟨(hasDerivAt_adrExpMode_update c ν lam k u₀ t x j
      (x j)).differentiableAt, ?_⟩, ?_⟩
  · rw [hsd j]
    exact ((hasDerivAt_adrExpMode_update c ν lam k u₀ t x j (x j)).const_mul (k j)).differentiableAt
  · have hc1 : ∀ j : Fin p,
        coordDeriv1 j (adrExpMode c ν lam k u₀ t) x = k j * adrExpMode c ν lam k u₀ t x :=
      fun j ↦ by
        rw [coordDeriv1_def, (hasDerivAt_adrExpMode_update c ν lam k u₀ t x j (x j)).deriv,
          Function.update_eq_self]
    have hc2 : ∀ j : Fin p,
        coordDeriv2 j (adrExpMode c ν lam k u₀ t) x = k j ^ 2 * adrExpMode c ν lam k u₀ t x :=
      fun j ↦ by
        rw [coordDeriv2_def, hsd j,
          (((hasDerivAt_adrExpMode_update c ν lam k u₀ t x j (x j)).const_mul (k j))).deriv,
          Function.update_eq_self]; ring
    rw [ht.deriv]; simp only [hc1, hc2, ← mul_assoc, ← Finset.sum_mul, adrDispersionRate_def]; ring
/-- Concrete non-vacuity witness: for all `p, Ω, T, c, ν, lam`, there exists a smooth classical
ADR solution `u` that is strictly positive everywhere on `ℝ × ℝ^p`. -/
theorem exists_nonzero_isContinuousADRSolution (Ω : Set (Fin p → ℝ)) (T : ℝ) (c : Fin p → ℝ)
    (ν lam : ℝ) :
    ∃ u : ℝ → (Fin p → ℝ) → ℝ,
      (∀ t x, 0 < u t x) ∧ IsContinuousADRSolution Ω T c ν lam u :=
  ⟨adrExpMode c ν lam (fun _ ↦ 1) 1,
    fun t x ↦ by rw [adrExpMode_def, one_mul]; exact Real.exp_pos _,
    isContinuousADRSolution_adrExpMode Ω T c ν lam (fun _ ↦ 1) 1⟩
end ContinuousPDE

/-! ### 2. General `p`-dimensional tensor-network ADR MPO and explicit Euler MPS update -/
section GeneralADRMPO
private lemma toKet_add_mps {d L : ℕ} (ψ₁ ψ₂ : MPSState d L) (hL : 0 < L) :
    (ψ₁.add ψ₂).toKet = ψ₁.toKet + ψ₂.toKet := by
  rw [MPSState.toKet_def, MPSState.toKet_def, MPSState.toKet_def, MPSState.toGrid_add ψ₁ ψ₂ hL,
    map_add]
private lemma toKet_smul_mps {d L : ℕ} (c : ℝ) (ψ : MPSState d L) (hL : 0 < L) :
    (ψ.smul c).toKet = c • ψ.toKet := by
  rw [MPSState.toKet_def, MPSState.toKet_def, MPSState.toGrid_smul c ψ hL, map_smul]
private lemma toKetLinearMap_idOp (d L : ℕ) :
    (MPOOperator.idOp d L).toKetLinearMap = LinearMap.id := by
  rw [MPOOperator.toKetLinearMap_def, MPOOperator.toGridLinearMap_idOp]; ext Ψ; simp
private lemma toKetLinearMap_smul {d L : ℕ} (c : ℝ) (W : MPOOperator d L) (hL : 0 < L) :
    (W.smul c).toKetLinearMap = c • W.toKetLinearMap := by
  rw [MPOOperator.toKetLinearMap_def, MPOOperator.toKetLinearMap_def,
    MPOOperator.toGridLinearMap_smul c W hL]; ext Ψ; simp
private lemma toKetLinearMap_reactionOp (d L : ℕ) (lam : ℝ) (hL : 0 < L) :
    (MPOOperator.reactionOp d L lam).toKetLinearMap = lam • LinearMap.id := by
  rw [MPOOperator.reactionOp_def, toKetLinearMap_smul lam (MPOOperator.idOp d L) hL,
    toKetLinearMap_idOp]
private lemma toKetLinearMap_add {d L : ℕ} (W₁ W₂ : MPOOperator d L) (hL : 0 < L) :
    (W₁.add W₂).toKetLinearMap = W₁.toKetLinearMap + W₂.toKetLinearMap := by
  rw [MPOOperator.toKetLinearMap_def, MPOOperator.toKetLinearMap_def,
    MPOOperator.toKetLinearMap_def, MPOOperator.toGridLinearMap_add W₁ W₂ hL]; ext Ψ; simp
/-- Finite `p`-fold direct-sum assembly of an indexed family `F : Fin p → MPOOperator d L`, with
base `MPOOperator.reactionOp d L 0` at `p = 0`. -/
def mpoFinSum (d L : ℕ) : (p : ℕ) → (Fin p → MPOOperator d L) → MPOOperator d L
  | 0, _ => MPOOperator.reactionOp d L 0
  | p + 1, F => (F 0).add (mpoFinSum d L p (Fin.tail F))
@[simp, grind =] theorem mpoFinSum_zero (d L : ℕ) (F : Fin 0 → MPOOperator d L) :
    mpoFinSum d L 0 F = MPOOperator.reactionOp d L 0 := rfl
@[simp, grind =] theorem mpoFinSum_succ (d L p : ℕ) (F : Fin (p + 1) → MPOOperator d L) :
    mpoFinSum d L (p + 1) F = (F 0).add (mpoFinSum d L p (Fin.tail F)) := rfl
/-- Subadditive bond-dimension bound `(mpoFinSum d L p F).maxBondDim ≤ ∑ j, (F j).maxBondDim + 1`.
-/
theorem maxBondDim_mpoFinSum_le {d L p : ℕ} (F : Fin p → MPOOperator d L) :
    (mpoFinSum d L p F).maxBondDim ≤ (∑ j : Fin p, (F j).maxBondDim) + 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [mpoFinSum_succ, Fin.sum_univ_succ, add_assoc]
    exact ((F 0).maxBondDim_add_le _).trans (Nat.add_le_add_left (ih (Fin.tail F)) _)
/-- Physical-grid linearity `(mpoFinSum d L p F).toGridLinearMap = ∑ j, (F j).toGridLinearMap` for
`0 < L`. -/
theorem toGridLinearMap_mpoFinSum {d L p : ℕ} (F : Fin p → MPOOperator d L) (hL : 0 < L) :
    (mpoFinSum d L p F).toGridLinearMap = ∑ j : Fin p, (F j).toGridLinearMap := by
  induction p with
  | zero => rw [mpoFinSum_zero, MPOOperator.toGridLinearMap_reactionOp d L 0 hL, zero_smul]; simp
  | succ p ih =>
    rw [mpoFinSum_succ, MPOOperator.toGridLinearMap_add _ _ hL, ih (Fin.tail F), Fin.sum_univ_succ]
    rfl
/-- Composite-ket linearity `(mpoFinSum d L p F).toKetLinearMap = ∑ j, (F j).toKetLinearMap` for
`0 < L`. -/
theorem toKetLinearMap_mpoFinSum {d L p : ℕ} (F : Fin p → MPOOperator d L) (hL : 0 < L) :
    (mpoFinSum d L p F).toKetLinearMap = ∑ j : Fin p, (F j).toKetLinearMap := by
  induction p with
  | zero => rw [mpoFinSum_zero, toKetLinearMap_reactionOp d L 0 hL, zero_smul]; simp
  | succ p ih =>
    rw [mpoFinSum_succ, toKetLinearMap_add _ _ hL, ih (Fin.tail F), Fin.sum_univ_succ]; rfl
/-- Combined `p`-dimensional discretized ADR matrix product operator
`ℒ_ADR = -∑_j c_j 𝒟_j + ν ∑_j 𝒟_{jj} + λ I` assembled from directional first- and second-derivative
MPO families `D1` and `D2`. -/
def adrMPO {d L p : ℕ} (c : Fin p → ℝ) (ν lam : ℝ) (D1 D2 : Fin p → MPOOperator d L) :
    MPOOperator d L :=
  ((mpoFinSum d L p (fun j ↦ (D1 j).smul (- c j))).add
    (mpoFinSum d L p (fun j ↦ (D2 j).smul ν))).add (MPOOperator.reactionOp d L lam)
theorem adrMPO_def {d L p : ℕ} (c : Fin p → ℝ) (ν lam : ℝ) (D1 D2 : Fin p → MPOOperator d L) :
    adrMPO c ν lam D1 D2 =
      ((mpoFinSum d L p (fun j ↦ (D1 j).smul (- c j))).add
        (mpoFinSum d L p (fun j ↦ (D2 j).smul ν))).add (MPOOperator.reactionOp d L lam) := rfl
/-- Grid-operator expansion of `adrMPO` into advection, diffusion, and reaction components when
`0 < L`. -/
theorem toGridLinearMap_adrMPO {d L p : ℕ} (c : Fin p → ℝ) (ν lam : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (hL : 0 < L) :
    (adrMPO c ν lam D1 D2).toGridLinearMap =
      - ∑ j : Fin p, c j • (D1 j).toGridLinearMap +
        ν • ∑ j : Fin p, (D2 j).toGridLinearMap + lam • LinearMap.id := by
  rw [adrMPO_def, MPOOperator.toGridLinearMap_add _ _ hL, MPOOperator.toGridLinearMap_add _ _ hL,
    toGridLinearMap_mpoFinSum _ hL, toGridLinearMap_mpoFinSum _ hL,
    MPOOperator.toGridLinearMap_reactionOp d L lam hL]
  have h1 : ∑ j : Fin p, ((D1 j).smul (- c j)).toGridLinearMap =
      - ∑ j : Fin p, c j • (D1 j).toGridLinearMap := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [MPOOperator.toGridLinearMap_smul (- c j) (D1 j) hL, neg_smul]
  have h2 : ∑ j : Fin p, ((D2 j).smul ν).toGridLinearMap =
      ν • ∑ j : Fin p, (D2 j).toGridLinearMap := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ MPOOperator.toGridLinearMap_smul ν (D2 j) hL
  rw [h1, h2]
/-- Composite-ket action `(adrMPO c ν lam D1 D2).toKetLinearMap Ψ` decomposing into transport,
diffusion, and linear reaction terms when `0 < L`. -/
theorem toKetLinearMap_adrMPO {d L p : ℕ} (c : Fin p → ℝ) (ν lam : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (hL : 0 < L) (Ψ : ⨂[ℝ] (_ : Fin L), (Fin d → ℝ)) :
    (adrMPO c ν lam D1 D2).toKetLinearMap Ψ =
      - ∑ j : Fin p, c j • (D1 j).toKetLinearMap Ψ +
        ν • ∑ j : Fin p, (D2 j).toKetLinearMap Ψ + lam • Ψ := by
  rw [adrMPO_def, toKetLinearMap_add _ _ hL, toKetLinearMap_add _ _ hL,
    toKetLinearMap_mpoFinSum _ hL, toKetLinearMap_mpoFinSum _ hL,
    toKetLinearMap_reactionOp d L lam hL]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.id_apply, toKetLinearMap_smul _ _ hL, neg_smul, Finset.sum_neg_distrib,
    ← Finset.smul_sum]
/-- Untruncated single-step explicit Euler update `|Ψ̃_{k+1}⟩ = |Ψ_k⟩ + Δt ℒ_ADR |Ψ_k⟩` performed
directly in `MPSState d L` via MPO–MPS contraction, scalar scaling, and MPS direct sum. -/
def adrEulerMPS {d L p : ℕ} (c : Fin p → ℝ) (ν lam Δt : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (ψ : MPSState d L) : MPSState d L :=
  ψ.add (((adrMPO c ν lam D1 D2).applyMPS ψ).smul Δt)
theorem adrEulerMPS_def {d L p : ℕ} (c : Fin p → ℝ) (ν lam Δt : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (ψ : MPSState d L) :
    adrEulerMPS c ν lam Δt D1 D2 ψ = ψ.add (((adrMPO c ν lam D1 D2).applyMPS ψ).smul Δt) := rfl
/-- Intermediate MPS bond-dimension bound for one untruncated `adrEulerMPS` step prior to SVD
compression. -/
theorem maxBondDim_adrEulerMPS_le {d L p : ℕ} (c : Fin p → ℝ) (ν lam Δt : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (ψ : MPSState d L) :
    (adrEulerMPS c ν lam Δt D1 D2 ψ).maxBondDim ≤
      ψ.maxBondDim + (adrMPO c ν lam D1 D2).maxBondDim * ψ.maxBondDim := by
  rw [adrEulerMPS_def]
  exact (ψ.maxBondDim_add_le _).trans (Nat.add_le_add_left (by
    rw [MPSState.maxBondDim_smul]
    exact (adrMPO c ν lam D1 D2).maxBondDim_applyMPS_le ψ) _)
/-- Exact composite-ket evolution equation for one untruncated `adrEulerMPS` step (`0 < L`). -/
theorem toKet_adrEulerMPS {d L p : ℕ} (c : Fin p → ℝ) (ν lam Δt : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (ψ : MPSState d L) (hL : 0 < L) :
    (adrEulerMPS c ν lam Δt D1 D2 ψ).toKet =
      ψ.toKet + Δt • (- ∑ j : Fin p, c j • (D1 j).toKetLinearMap ψ.toKet +
        ν • ∑ j : Fin p, (D2 j).toKetLinearMap ψ.toKet + lam • ψ.toKet) := by
  rw [adrEulerMPS_def, toKet_add_mps _ _ hL, toKet_smul_mps _ _ hL, MPOOperator.toKet_applyMPS,
    toKetLinearMap_adrMPO c ν lam D1 D2 hL ψ.toKet]
/-- Exact equivalence between `adrEulerMPS` on `MPSState d L` and the physical-grid linear explicit
Euler step `NumericalAnalysis.explicitEulerLinear` (`0 < L`). -/
theorem toGrid_adrEulerMPS {d L p : ℕ} (c : Fin p → ℝ) (ν lam Δt : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (ψ : MPSState d L) (hL : 0 < L) :
    (adrEulerMPS c ν lam Δt D1 D2 ψ).toGrid =
      NumericalAnalysis.explicitEulerLinear (adrMPO c ν lam D1 D2).toGridLinearMap Δt ψ.toGrid := by
  rw [adrEulerMPS_def, MPSState.toGrid_add _ _ hL, MPSState.toGrid_smul _ _ hL,
    MPOOperator.toGrid_applyMPS, NumericalAnalysis.explicitEulerLinear_apply]
/-- Pointwise physical-space reconstruction `decode(|Ψ_{k+1}⟩)[i] = u(x_i, t_{k+1})` of the
explicit Euler MPS state. -/
theorem decodeKet_toKet_adrEulerMPS_apply {d L p : ℕ} (c : Fin p → ℝ) (ν lam Δt : ℝ)
    (D1 D2 : Fin p → MPOOperator d L) (ψ : MPSState d L) (i : Fin (d ^ L)) :
    decodeKet d L (adrEulerMPS c ν lam Δt D1 D2 ψ).toKet i =
      (adrEulerMPS c ν lam Δt D1 D2 ψ).toGrid i := by
  rw [decodeKet_apply, MPSState.tensorizeEquiv_symm_toKet]
end GeneralADRMPO

/-! ### 3. Explicit Kazeev–Khoromskij bond-3 binary finite-difference MPOs -/
section TridiagMPO
/-- Virtual bond-dimension profile of the 3-channel binary tridiagonal MPO: `1` at boundaries
`k = 0` and `k = L`, and `3` at all interior cuts `0 < k < L`. -/
def tridiagBondDim (L : ℕ) (k : Fin (L + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = L then 1 else 3
theorem tridiagBondDim_def (L : ℕ) (k : Fin (L + 1)) :
    tridiagBondDim L k = if k.1 = 0 ∨ k.1 = L then 1 else 3 := rfl
@[simp, grind =] theorem tridiagBondDim_zero (L : ℕ) : tridiagBondDim L 0 = 1 := by
  simp [tridiagBondDim]
@[simp, grind =] theorem tridiagBondDim_last (L : ℕ) : tridiagBondDim L (Fin.last L) = 1 := by
  simp [tridiagBondDim]
/-- Interior operator bond dimension `tridiagBondDim L k = 3` for `0 < k < L`. -/
theorem tridiagBondDim_interior {L : ℕ} {k : Fin (L + 1)} (hk0 : 0 < k.1) (hkL : k.1 < L) :
    tridiagBondDim L k = 3 := by
  rw [tridiagBondDim_def, ite_eq_right]; omega
/-- Site-local core entry of the 3-channel Kazeev–Khoromskij binary tridiagonal MPO at site `p`
and virtual bond indices `(α, β)` for stencil `[am1, a0, ap1]`. -/
def tridiagCoreEntry (am1 a0 ap1 : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, 0, 0, 0 | 0, _, 0, 1, 1 => a0
  | 0, _, 0, 1, 0 | 0, _, 1, 0, 1 => am1
  | 0, _, 0, 0, 1 | 0, _, 2, 1, 0 => ap1
  | 0, _, _, _, _ => 0
  | _ + 1, 0, 0, 0, 0 | _ + 1, 0, 0, 1, 1 => 1
  | _ + 1, 1, 0, 1, 0 | _ + 1, 2, 2, 1, 0 => 1
  | _ + 1, 2, 0, 0, 1 | _ + 1, 1, 1, 0, 1 => 1
  | _ + 1, _, _, _, _ => 0
/-- Explicit 3-channel Kazeev–Khoromskij binary (`d = 2`) tridiagonal MPO on `2 ^ L` grid points
for stencil `[am1, a0, ap1]` with zero-fill at boundaries `0` and `2 ^ L - 1`. -/
def tridiagMPO (L : ℕ) (am1 a0 ap1 : ℝ) : MPOOperator 2 L where
  bondDim := tridiagBondDim L
  bondDim_zero := tridiagBondDim_zero L
  bondDim_last := tridiagBondDim_last L
  op := { cores p α s s' β := tridiagCoreEntry am1 a0 ap1 p.1 α.1 β.1 s.1 s'.1 }
theorem tridiagMPO_def (L : ℕ) (am1 a0 ap1 : ℝ) :
    tridiagMPO L am1 a0 ap1 =
      { bondDim := tridiagBondDim L, bondDim_zero := tridiagBondDim_zero L,
        bondDim_last := tridiagBondDim_last L,
        op := { cores p α s s' β := tridiagCoreEntry am1 a0 ap1 p.1 α.1 β.1 s.1 s'.1 } } := rfl
@[simp, grind =] theorem bondDim_tridiagMPO (L : ℕ) (am1 a0 ap1 : ℝ) :
    (tridiagMPO L am1 a0 ap1).bondDim = tridiagBondDim L := rfl
private lemma cores_tridiagMPO (L : ℕ) (am1 a0 ap1 : ℝ) (p : Fin L)
    (α : Fin ((tridiagMPO L am1 a0 ap1).bondDim p.castSucc)) (s s' : Fin 2)
    (β : Fin ((tridiagMPO L am1 a0 ap1).bondDim p.succ)) :
    (tridiagMPO L am1 a0 ap1).op.cores p α s s' β =
      tridiagCoreEntry am1 a0 ap1 p.1 α.1 β.1 s.1 s'.1 := rfl
/-- At `L = 0`, `tridiagMPO 0 am1 a0 ap1` coincides with `MPOOperator.reactionOp 2 0 a0`. -/
theorem tridiagMPO_zero (am1 a0 ap1 : ℝ) :
    tridiagMPO 0 am1 a0 ap1 = MPOOperator.reactionOp 2 0 a0 := by
  cases h1 : tridiagMPO 0 am1 a0 ap1 with | mk b1 hz1 _ op1 =>
  cases h2 : MPOOperator.reactionOp 2 0 a0 with | mk b2 hz2 _ op2 =>
  have hb : b1 = b2 := funext fun k ↦ by fin_cases k; exact hz1.trans hz2.symm
  subst hb; congr 1; ext p; exact p.elim0
/-- Uniform grid-independent operator bond-dimension bound
`(tridiagMPO L am1 a0 ap1).maxBondDim ≤ 3` for all `L : ℕ`. -/
theorem maxBondDim_tridiagMPO_le (L : ℕ) (am1 a0 ap1 : ℝ) :
    (tridiagMPO L am1 a0 ap1).maxBondDim ≤ 3 := by
  refine MPOOperator.maxBondDim_le_iff.mpr fun k ↦ ?_
  rw [bondDim_tridiagMPO, tridiagBondDim_def]; split_ifs <;> omega
/-- For `2 ≤ L`, `(tridiagMPO L am1 a0 ap1).maxBondDim` equals `3`. -/
theorem maxBondDim_tridiagMPO_eq_three {L : ℕ} (hL : 2 ≤ L) (am1 a0 ap1 : ℝ) :
    (tridiagMPO L am1 a0 ap1).maxBondDim = 3 := by
  refine le_antisymm (maxBondDim_tridiagMPO_le L am1 a0 ap1) ?_
  have h1 := (tridiagMPO L am1 a0 ap1).bondDim_le_maxBondDim ⟨1, by omega⟩
  rwa [bondDim_tridiagMPO, tridiagBondDim_interior (by dsimp; omega) (by dsimp; omega)] at h1
private def prefixBitsToNat {L : ℕ} (k : ℕ) (hk : k ≤ L) (s : Fin L → Fin 2) : ℕ :=
  ∑ r : Fin k, (s ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩).1 * 2 ^ r.1
private lemma prefixBitsToNat_succ {L : ℕ} (k : ℕ) (hk : k + 1 ≤ L) (s : Fin L → Fin 2) :
    prefixBitsToNat (k + 1) hk s =
      prefixBitsToNat k (Nat.le_of_succ_le hk) s + (s ⟨k, hk⟩).1 * 2 ^ k := by
  simp [prefixBitsToNat, Fin.sum_univ_castSucc]
private lemma prefixBitsToNat_lt {L : ℕ} (k : ℕ) (hk : k ≤ L) (s : Fin L → Fin 2) :
    prefixBitsToNat k hk s < 2 ^ k := by
  induction k with
  | zero => simp [prefixBitsToNat]
  | succ k ih =>
    rw [prefixBitsToNat_succ, pow_succ']
    calc prefixBitsToNat k (Nat.le_of_succ_le hk) s + (s ⟨k, hk⟩).1 * 2 ^ k
      _ < 2 ^ k + (s ⟨k, hk⟩).1 * 2 ^ k := Nat.add_lt_add_right (ih (Nat.le_of_succ_le hk)) _
      _ ≤ 2 ^ k + 1 * 2 ^ k := Nat.add_le_add_left
          (Nat.mul_le_mul_right (2 ^ k) (Nat.le_of_lt_succ (s ⟨k, hk⟩).2)) _
      _ = 2 * 2 ^ k := by ring
private def tridiagTargetP (am1 a0 ap1 : ℝ) (P v v' β : ℕ) : ℝ :=
  match β with
  | 0 => (if v = v' + 1 then am1 else 0) + (if v = v' then a0 else 0) +
      (if v + 1 = v' then ap1 else 0)
  | 1 => if v = 0 ∧ v' + 1 = P then am1 else 0
  | 2 => if v + 1 = P ∧ v' = 0 then ap1 else 0
  | _ => 0
private lemma tridiag_step_aux (am1 a0 ap1 : ℝ) (m P v v' b b' β : ℕ)
    (hv : v < P) (hv' : v' < P) (hb : b < 2) (hb' : b' < 2) (hβ : β < 3) :
    tridiagTargetP am1 a0 ap1 P v v' 0 * tridiagCoreEntry am1 a0 ap1 (m + 1) 0 β b b' +
      tridiagTargetP am1 a0 ap1 P v v' 1 * tridiagCoreEntry am1 a0 ap1 (m + 1) 1 β b b' +
      tridiagTargetP am1 a0 ap1 P v v' 2 * tridiagCoreEntry am1 a0 ap1 (m + 1) 2 β b b' =
      tridiagTargetP am1 a0 ap1 (2 * P) (v + b * P) (v' + b' * P) β := by
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2) with rfl | rfl | rfl
  · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : b' = 0 ∨ b' = 1) with rfl | rfl <;>
      simp only [tridiagCoreEntry, tridiagTargetP]
    · rw [Nat.zero_mul, add_zero v, add_zero v']; ring
    · rw [Nat.zero_mul, Nat.one_mul, add_zero v, mul_zero, mul_zero, mul_one, zero_add, zero_add,
        ite_eq_right (show ¬ (v = v' + P + 1) by omega),
        ite_eq_right (show ¬ (v = v' + P) by omega), zero_add, zero_add]
      exact if_congr (by omega) rfl rfl
    · rw [Nat.one_mul, Nat.zero_mul, add_zero v', mul_zero, mul_one, mul_zero, zero_add, add_zero,
        ite_eq_right (show ¬ (v + P = v') by omega),
        ite_eq_right (show ¬ (v + P + 1 = v') by omega), add_zero, add_zero]
      exact if_congr (by omega) rfl rfl
    · rw [Nat.one_mul, mul_one, mul_zero, mul_zero, add_zero, add_zero]
      exact congr_arg₂ (· + ·)
        (congr_arg₂ (· + ·) (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl))
        (if_congr (by omega) rfl rfl)
  · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : b' = 0 ∨ b' = 1) with rfl | rfl <;>
      simp only [tridiagCoreEntry, tridiagTargetP]
    · rw [Nat.zero_mul, add_zero v, add_zero v',
        ite_eq_right (show ¬ (v = 0 ∧ v' + 1 = 2 * P) by omega)]; ring
    · rw [Nat.zero_mul, Nat.one_mul, add_zero v, mul_zero, mul_one, mul_zero, zero_add, add_zero]
      exact if_congr (by omega) rfl rfl
    · rw [Nat.one_mul, Nat.zero_mul, add_zero v',
        ite_eq_right (show ¬ (v + P = 0 ∧ v' + 1 = 2 * P) by omega)]; ring
    · rw [Nat.one_mul, ite_eq_right (show ¬ (v + P = 0 ∧ v' + P + 1 = 2 * P) by omega)]; ring
  · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : b' = 0 ∨ b' = 1) with rfl | rfl <;>
      simp only [tridiagCoreEntry, tridiagTargetP]
    · rw [Nat.zero_mul, add_zero v, add_zero v',
        ite_eq_right (show ¬ (v + 1 = 2 * P ∧ v' = 0) by omega)]; ring
    · rw [Nat.zero_mul, Nat.one_mul, add_zero v,
        ite_eq_right (show ¬ (v + 1 = 2 * P ∧ v' + P = 0) by omega)]; ring
    · rw [Nat.one_mul, Nat.zero_mul, add_zero v', mul_zero, mul_zero, mul_one, zero_add, zero_add]
      exact if_congr (by omega) rfl rfl
    · rw [Nat.one_mul, ite_eq_right (show ¬ (v + P + 1 = 2 * P ∧ v' + P = 0) by omega)]; ring
private lemma prefixMat_tridiagMPO_eq {L : ℕ} (am1 a0 ap1 : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ L)
    (s s' : Fin L → Fin 2)
    (α : Fin ((tridiagMPO L am1 a0 ap1).bondDim ⟨0, Nat.zero_lt_succ L⟩))
    (β : Fin ((tridiagMPO L am1 a0 ap1).bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (tridiagMPO L am1 a0 ap1).op.prefixMat k hk s s' α β =
      tridiagTargetP am1 a0 ap1 (2 ^ k)
        (prefixBitsToNat k hk s) (prefixBitsToNat k hk s') β.1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hβ3 : β.1 < 3 := by
      have h : β.1 < tridiagBondDim L ⟨k + 1, Nat.lt_succ_of_le hk⟩ := β.2
      rw [tridiagBondDim_def] at h; split_ifs at h <;> omega
    by_cases hk0 : k = 0
    · subst hk0
      rw [TensorTrain.TTOperator.prefixMat_succ, TensorTrain.TTOperator.prefixMat_zero,
        Matrix.one_mul, TensorTrain.TTOperator.slice_apply, cores_tridiagMPO]
      have hv : prefixBitsToNat 1 hk s = (s ⟨0, hk⟩).1 := by simp [prefixBitsToNat]
      have hv' : prefixBitsToNat 1 hk s' = (s' ⟨0, hk⟩).1 := by simp [prefixBitsToNat]
      rw [hv, hv']
      obtain ⟨b, hb⟩ := s ⟨0, hk⟩; obtain ⟨b', hb'⟩ := s' ⟨0, hk⟩
      rcases (by omega : β.1 = 0 ∨ β.1 = 1 ∨ β.1 = 2) with hβ | hβ | hβ <;> rw [hβ] <;>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        rcases (by omega : b' = 0 ∨ b' = 1) with rfl | rfl <;>
        simp [tridiagCoreEntry, tridiagTargetP]
    · have hk_pos : 1 ≤ k := by omega
      have hk_le : k ≤ L := Nat.le_of_succ_le hk
      have hdim3 : (tridiagMPO L am1 a0 ap1).bondDim ⟨k, Nat.lt_succ_of_le hk_le⟩ = 3 := by
        rw [bondDim_tridiagMPO]
        exact tridiagBondDim_interior (by dsimp; omega) (by dsimp; omega)
      rw [TensorTrain.TTOperator.prefixMat_succ, Matrix.mul_apply,
        ← (finCongr hdim3).symm.sum_comp, Fin.sum_univ_three]
      simp only [ih hk_pos hk_le, TensorTrain.TTOperator.slice_apply, cores_tridiagMPO]
      have hγ0 : ((finCongr hdim3).symm 0).1 = 0 := rfl
      have hγ1 : ((finCongr hdim3).symm 1).1 = 1 := rfl
      have hγ2 : ((finCongr hdim3).symm 2).1 = 2 := rfl
      rw [hγ0, hγ1, hγ2, prefixBitsToNat_succ k hk s, prefixBitsToNat_succ k hk s', pow_succ' 2 k]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact tridiag_step_aux am1 a0 ap1 m (2 ^ (m + 1)) _ _ (s ⟨m + 1, hk⟩).1 (s' ⟨m + 1, hk⟩).1
        β.1 (prefixBitsToNat_lt _ hk_le s) (prefixBitsToNat_lt _ hk_le s')
        (s ⟨m + 1, hk⟩).2 (s' ⟨m + 1, hk⟩).2 hβ3
/-- Exact multi-index matrix-element formula of `tridiagMPO` in terms of little-endian binary
values `baseDigitsToNat 2 L` (`0 < L`). -/
theorem coeff_tridiagMPO {L : ℕ} (hL : 0 < L) (am1 a0 ap1 : ℝ) (s s' : Fin L → Fin 2) :
    (tridiagMPO L am1 a0 ap1).coeff s s' =
      (if baseDigitsToNat 2 L s = baseDigitsToNat 2 L s' + 1 then am1 else 0) +
      (if baseDigitsToNat 2 L s = baseDigitsToNat 2 L s' then a0 else 0) +
      (if baseDigitsToNat 2 L s + 1 = baseDigitsToNat 2 L s' then ap1 else 0) := by
  rw [MPOOperator.coeff_def, TensorTrain.TTOperator.eval_def,
    prefixMat_tridiagMPO_eq am1 a0 ap1 L hL le_rfl s s']
  have hv : prefixBitsToNat L le_rfl s = baseDigitsToNat 2 L s :=
    (baseDigitsToNat_eq_sum 2 L s).symm
  have hv' : prefixBitsToNat L le_rfl s' = baseDigitsToNat 2 L s' :=
    (baseDigitsToNat_eq_sum 2 L s').symm
  rw [hv, hv']; rfl
/-- Exact physical-grid tridiagonal stencil theorem: for `0 < L`, `tridiagMPO L am1 a0 ap1` acts on
`u : EuclideanSpace ℝ (Fin (2 ^ L))` as the tridiagonal stencil `[am1, a0, ap1]` with zero-fill at
the grid endpoints `0` and `2 ^ L - 1`. -/
theorem toGridLinearMap_tridiagMPO_apply {L : ℕ} (hL : 0 < L) (am1 a0 ap1 : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 ^ L))) (i : Fin (2 ^ L)) :
    ((tridiagMPO L am1 a0 ap1).toGridLinearMap u) i =
      (if h : 0 < i.1 then
        am1 * u ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt h zero_lt_one) i.2⟩ else 0) +
      a0 * u i +
      (if h : i.1 + 1 < 2 ^ L then ap1 * u ⟨i.1 + 1, h⟩ else 0) := by
  have hval : ∀ k : Fin (2 ^ L), baseDigitsToNat 2 L ((baseDigitEquiv 2 L).symm k) = k.1 := fun k ↦
    by rw [baseDigitsToNat_eq_sum, ← baseDigitEquiv_apply_val, Equiv.apply_symm_apply]
  rw [MPOOperator.toGridLinearMap_apply]
  simp only [coeff_tridiagMPO hL, hval, add_mul, Finset.sum_add_distrib]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · split_ifs with hi0
    · let jm1 : Fin (2 ^ L) := ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi0 zero_lt_one) i.2⟩
      rw [Finset.sum_eq_single jm1
        (fun j _ hne ↦ by
          rw [ite_eq_right (fun h ↦ hne (Fin.ext (by dsimp [jm1]; omega))), zero_mul])
        (fun h ↦ False.elim (h (Finset.mem_univ jm1))),
        ite_eq_left (by dsimp [jm1]; omega)]
    · exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), zero_mul]
  · rw [Finset.sum_eq_single i
      (fun j _ hne ↦ by rw [ite_eq_right (fun h ↦ hne (Fin.ext h.symm)), zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ i))), ite_eq_left rfl]
  · split_ifs with hi1
    · let jp1 : Fin (2 ^ L) := ⟨i.1 + 1, hi1⟩
      rw [Finset.sum_eq_single jp1
        (fun j _ hne ↦ by rw [ite_eq_right (fun h ↦ hne (Fin.ext h.symm)), zero_mul])
        (fun h ↦ False.elim (h (Finset.mem_univ jp1))), ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun j _ ↦ by have := j.2; rw [ite_eq_right (by omega), zero_mul]
end TridiagMPO

/-! ### 4. 1D and 2D finite-difference ADR MPO specializations -/
section Specializations
/-- One-dimensional second-order centered Laplacian MPO `𝒟_{xx}` with stencil
`[1 / Δx², -2 / Δx², 1 / Δx²]` on `2 ^ L` binary QTT grid points. -/
noncomputable def centeredLaplacian1DMPO (L : ℕ) (Δx : ℝ) : MPOOperator 2 L :=
  tridiagMPO L (1 / Δx ^ 2) (-2 / Δx ^ 2) (1 / Δx ^ 2)
theorem centeredLaplacian1DMPO_def (L : ℕ) (Δx : ℝ) :
    centeredLaplacian1DMPO L Δx = tridiagMPO L (1 / Δx ^ 2) (-2 / Δx ^ 2) (1 / Δx ^ 2) := rfl
/-- Bond-dimension bound `(centeredLaplacian1DMPO L Δx).maxBondDim ≤ 3` for all `L : ℕ`. -/
theorem maxBondDim_centeredLaplacian1DMPO_le (L : ℕ) (Δx : ℝ) :
    (centeredLaplacian1DMPO L Δx).maxBondDim ≤ 3 := maxBondDim_tridiagMPO_le L _ _ _
/-- Exact bond dimension `(centeredLaplacian1DMPO L Δx).maxBondDim = 3` for `2 ≤ L`. -/
theorem maxBondDim_centeredLaplacian1DMPO_eq_three {L : ℕ} (hL : 2 ≤ L) (Δx : ℝ) :
    (centeredLaplacian1DMPO L Δx).maxBondDim = 3 := maxBondDim_tridiagMPO_eq_three hL _ _ _
/-- Interior second-order centered Laplacian stencil
`(𝒟_{xx} u)_i = (1 / Δx²) (u_{i-1} - 2 u_i + u_{i+1})` for `0 < i < 2 ^ L - 1`. -/
theorem toGridLinearMap_centeredLaplacian1DMPO_interior {L : ℕ} (Δx : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 ^ L))) (i : Fin (2 ^ L))
    (hi0 : 0 < i.1) (hi1 : i.1 + 1 < 2 ^ L) :
    ((centeredLaplacian1DMPO L Δx).toGridLinearMap u) i =
      (1 / Δx ^ 2) *
        (u ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ - 2 * u i + u ⟨i.1 + 1, hi1⟩) := by
  have hL : 0 < L := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hi1
  rw [centeredLaplacian1DMPO_def, toGridLinearMap_tridiagMPO_apply hL,
    dite_eq_left hi0, dite_eq_left hi1]; ring
/-- One-dimensional second-order centered first-derivative MPO `𝒟_x` with stencil
`[-1 / (2 Δx), 0, 1 / (2 Δx)]` on `2 ^ L` binary QTT grid points. -/
noncomputable def centeredAdvection1DMPO (L : ℕ) (Δx : ℝ) : MPOOperator 2 L :=
  tridiagMPO L (-1 / (2 * Δx)) 0 (1 / (2 * Δx))
theorem centeredAdvection1DMPO_def (L : ℕ) (Δx : ℝ) :
    centeredAdvection1DMPO L Δx = tridiagMPO L (-1 / (2 * Δx)) 0 (1 / (2 * Δx)) := rfl
/-- Bond-dimension bound `(centeredAdvection1DMPO L Δx).maxBondDim ≤ 3` for all `L : ℕ`. -/
theorem maxBondDim_centeredAdvection1DMPO_le (L : ℕ) (Δx : ℝ) :
    (centeredAdvection1DMPO L Δx).maxBondDim ≤ 3 := maxBondDim_tridiagMPO_le L _ _ _
/-- Exact bond dimension `(centeredAdvection1DMPO L Δx).maxBondDim = 3` for `2 ≤ L`. -/
theorem maxBondDim_centeredAdvection1DMPO_eq_three {L : ℕ} (hL : 2 ≤ L) (Δx : ℝ) :
    (centeredAdvection1DMPO L Δx).maxBondDim = 3 := maxBondDim_tridiagMPO_eq_three hL _ _ _
/-- Interior second-order centered first-derivative stencil
`(𝒟_x u)_i = (u_{i+1} - u_{i-1}) / (2 Δx)` for `0 < i < 2 ^ L - 1`. -/
theorem toGridLinearMap_centeredAdvection1DMPO_interior {L : ℕ} (Δx : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 ^ L))) (i : Fin (2 ^ L))
    (hi0 : 0 < i.1) (hi1 : i.1 + 1 < 2 ^ L) :
    ((centeredAdvection1DMPO L Δx).toGridLinearMap u) i =
      (u ⟨i.1 + 1, hi1⟩ - u ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩) / (2 * Δx) := by
  have hL : 0 < L := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hi1
  rw [centeredAdvection1DMPO_def, toGridLinearMap_tridiagMPO_apply hL,
    dite_eq_left hi0, dite_eq_left hi1]; ring
/-- Compressed bond-3 one-dimensional combined ADR MPO `-c 𝒟_x + ν 𝒟_{xx} + λ I` encoded as a
single tridiagonal MPO on `2 ^ L` grid points. -/
noncomputable def adr1DMPO (L : ℕ) (Δx c ν lam : ℝ) : MPOOperator 2 L :=
  tridiagMPO L (c / (2 * Δx) + ν / Δx ^ 2) (-2 * ν / Δx ^ 2 + lam) (-c / (2 * Δx) + ν / Δx ^ 2)
theorem adr1DMPO_def (L : ℕ) (Δx c ν lam : ℝ) :
    adr1DMPO L Δx c ν lam =
      tridiagMPO L (c / (2 * Δx) + ν / Δx ^ 2) (-2 * ν / Δx ^ 2 + lam)
        (-c / (2 * Δx) + ν / Δx ^ 2) := rfl
/-- Bond-dimension bound `(adr1DMPO L Δx c ν lam).maxBondDim ≤ 3` for all `L : ℕ`. -/
theorem maxBondDim_adr1DMPO_le (L : ℕ) (Δx c ν lam : ℝ) :
    (adr1DMPO L Δx c ν lam).maxBondDim ≤ 3 := maxBondDim_tridiagMPO_le L _ _ _
/-- Exact bond dimension `(adr1DMPO L Δx c ν lam).maxBondDim = 3` for `2 ≤ L`. -/
theorem maxBondDim_adr1DMPO_eq_three {L : ℕ} (hL : 2 ≤ L) (Δx c ν lam : ℝ) :
    (adr1DMPO L Δx c ν lam).maxBondDim = 3 := maxBondDim_tridiagMPO_eq_three hL _ _ _
/-- Exact operator equality between the compressed bond-3 `adr1DMPO` and the general `p = 1`
`adrMPO` assembly (`0 < L`). -/
theorem toGridLinearMap_adr1DMPO_eq_adrMPO {L : ℕ} (hL : 0 < L) (Δx c ν lam : ℝ) :
    (adr1DMPO L Δx c ν lam).toGridLinearMap =
      (adrMPO (fun _ : Fin 1 ↦ c) ν lam (fun _ ↦ centeredAdvection1DMPO L Δx)
        (fun _ ↦ centeredLaplacian1DMPO L Δx)).toGridLinearMap := by
  ext u i
  rw [toGridLinearMap_adrMPO _ _ _ _ _ hL, Fin.sum_univ_one, Fin.sum_univ_one,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    adr1DMPO_def, centeredAdvection1DMPO_def, centeredLaplacian1DMPO_def,
    toGridLinearMap_tridiagMPO_apply hL, toGridLinearMap_tridiagMPO_apply hL,
    toGridLinearMap_tridiagMPO_apply hL]
  split_ifs <;> ring
/-- Two-dimensional row-major `x`-directional centered first-derivative MPO
`𝒟_x = 𝒟_x^{(1D)} ⊗ I_y` on a `2 ^ Lx × 2 ^ Ly` grid. -/
noncomputable def centeredAdvection2DXMPO (Lx Ly : ℕ) (Δx : ℝ) : MPOOperator 2 (Lx + Ly) :=
  (centeredAdvection1DMPO Lx Δx).append (MPOOperator.idOp 2 Ly)
theorem centeredAdvection2DXMPO_def (Lx Ly : ℕ) (Δx : ℝ) :
    centeredAdvection2DXMPO Lx Ly Δx =
      (centeredAdvection1DMPO Lx Δx).append (MPOOperator.idOp 2 Ly) := rfl
/-- Two-dimensional row-major `y`-directional centered first-derivative MPO
`𝒟_y = I_x ⊗ 𝒟_y^{(1D)}` on a `2 ^ Lx × 2 ^ Ly` grid. -/
noncomputable def centeredAdvection2DYMPO (Lx Ly : ℕ) (Δy : ℝ) : MPOOperator 2 (Lx + Ly) :=
  (MPOOperator.idOp 2 Lx).append (centeredAdvection1DMPO Ly Δy)
theorem centeredAdvection2DYMPO_def (Lx Ly : ℕ) (Δy : ℝ) :
    centeredAdvection2DYMPO Lx Ly Δy =
      (MPOOperator.idOp 2 Lx).append (centeredAdvection1DMPO Ly Δy) := rfl
/-- Two-dimensional row-major `x`-directional centered second-derivative MPO
`𝒟_{xx} = 𝒟_{xx}^{(1D)} ⊗ I_y` on a `2 ^ Lx × 2 ^ Ly` grid. -/
noncomputable def centeredLaplacian2DXMPO (Lx Ly : ℕ) (Δx : ℝ) : MPOOperator 2 (Lx + Ly) :=
  (centeredLaplacian1DMPO Lx Δx).append (MPOOperator.idOp 2 Ly)
theorem centeredLaplacian2DXMPO_def (Lx Ly : ℕ) (Δx : ℝ) :
    centeredLaplacian2DXMPO Lx Ly Δx =
      (centeredLaplacian1DMPO Lx Δx).append (MPOOperator.idOp 2 Ly) := rfl
/-- Two-dimensional row-major `y`-directional centered second-derivative MPO
`𝒟_{yy} = I_x ⊗ 𝒟_{yy}^{(1D)}` on a `2 ^ Lx × 2 ^ Ly` grid. -/
noncomputable def centeredLaplacian2DYMPO (Lx Ly : ℕ) (Δy : ℝ) : MPOOperator 2 (Lx + Ly) :=
  (MPOOperator.idOp 2 Lx).append (centeredLaplacian1DMPO Ly Δy)
theorem centeredLaplacian2DYMPO_def (Lx Ly : ℕ) (Δy : ℝ) :
    centeredLaplacian2DYMPO Lx Ly Δy =
      (MPOOperator.idOp 2 Lx).append (centeredLaplacian1DMPO Ly Δy) := rfl
/-- Combined two-dimensional ADR MPO `-c_x 𝒟_x - c_y 𝒟_y + ν (𝒟_{xx} + 𝒟_{yy}) + λ I` on a
`2 ^ Lx × 2 ^ Ly` row-major binary QTT grid. -/
noncomputable def adr2DMPO (Lx Ly : ℕ) (Δx Δy cx cy ν lam : ℝ) : MPOOperator 2 (Lx + Ly) :=
  adrMPO ![cx, cy] ν lam
    ![centeredAdvection2DXMPO Lx Ly Δx, centeredAdvection2DYMPO Lx Ly Δy]
    ![centeredLaplacian2DXMPO Lx Ly Δx, centeredLaplacian2DYMPO Lx Ly Δy]
theorem adr2DMPO_def (Lx Ly : ℕ) (Δx Δy cx cy ν lam : ℝ) :
    adr2DMPO Lx Ly Δx Δy cx cy ν lam =
      adrMPO ![cx, cy] ν lam
        ![centeredAdvection2DXMPO Lx Ly Δx, centeredAdvection2DYMPO Lx Ly Δy]
        ![centeredLaplacian2DXMPO Lx Ly Δx, centeredLaplacian2DYMPO Lx Ly Δy] := rfl
/-- Bond-dimension bound `(centeredAdvection2DXMPO Lx Ly Δx).maxBondDim ≤ 3`. -/
theorem maxBondDim_centeredAdvection2DXMPO_le (Lx Ly : ℕ) (Δx : ℝ) :
    (centeredAdvection2DXMPO Lx Ly Δx).maxBondDim ≤ 3 := by
  rw [centeredAdvection2DXMPO_def, MPOOperator.maxBondDim_append_idOp]
  exact maxBondDim_centeredAdvection1DMPO_le Lx Δx
/-- Bond-dimension bound `(centeredAdvection2DYMPO Lx Ly Δy).maxBondDim ≤ 3`. -/
theorem maxBondDim_centeredAdvection2DYMPO_le (Lx Ly : ℕ) (Δy : ℝ) :
    (centeredAdvection2DYMPO Lx Ly Δy).maxBondDim ≤ 3 := by
  rw [centeredAdvection2DYMPO_def, MPOOperator.maxBondDim_idOp_append]
  exact maxBondDim_centeredAdvection1DMPO_le Ly Δy
/-- Bond-dimension bound `(centeredLaplacian2DXMPO Lx Ly Δx).maxBondDim ≤ 3`. -/
theorem maxBondDim_centeredLaplacian2DXMPO_le (Lx Ly : ℕ) (Δx : ℝ) :
    (centeredLaplacian2DXMPO Lx Ly Δx).maxBondDim ≤ 3 := by
  rw [centeredLaplacian2DXMPO_def, MPOOperator.maxBondDim_append_idOp]
  exact maxBondDim_centeredLaplacian1DMPO_le Lx Δx
/-- Bond-dimension bound `(centeredLaplacian2DYMPO Lx Ly Δy).maxBondDim ≤ 3`. -/
theorem maxBondDim_centeredLaplacian2DYMPO_le (Lx Ly : ℕ) (Δy : ℝ) :
    (centeredLaplacian2DYMPO Lx Ly Δy).maxBondDim ≤ 3 := by
  rw [centeredLaplacian2DYMPO_def, MPOOperator.maxBondDim_idOp_append]
  exact maxBondDim_centeredLaplacian1DMPO_le Ly Δy
/-- Row-major `x`-slice action of `centeredAdvection2DXMPO`. -/
theorem toGridLinearMap_centeredAdvection2DXMPO_rowMajorEquiv (Lx Ly : ℕ) (Δx : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 ^ (Lx + Ly)))) (ℓx : Fin (2 ^ Lx)) (ℓy : Fin (2 ^ Ly)) :
    (centeredAdvection2DXMPO Lx Ly Δx).toGridLinearMap u (rowMajorEquiv 2 Lx Ly (ℓx, ℓy)) =
      (centeredAdvection1DMPO Lx Δx).toGridLinearMap
        (WithLp.toLp 2 fun ℓx' ↦ u (rowMajorEquiv 2 Lx Ly (ℓx', ℓy))) ℓx :=
  MPOOperator.toGridLinearMap_append_idOp_rowMajorEquiv _ Ly u ℓx ℓy
/-- Row-major `y`-slice action of `centeredAdvection2DYMPO`. -/
theorem toGridLinearMap_centeredAdvection2DYMPO_rowMajorEquiv (Lx Ly : ℕ) (Δy : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 ^ (Lx + Ly)))) (ℓx : Fin (2 ^ Lx)) (ℓy : Fin (2 ^ Ly)) :
    (centeredAdvection2DYMPO Lx Ly Δy).toGridLinearMap u (rowMajorEquiv 2 Lx Ly (ℓx, ℓy)) =
      (centeredAdvection1DMPO Ly Δy).toGridLinearMap
        (WithLp.toLp 2 fun ℓy' ↦ u (rowMajorEquiv 2 Lx Ly (ℓx, ℓy'))) ℓy :=
  MPOOperator.toGridLinearMap_idOp_append_rowMajorEquiv Lx _ u ℓx ℓy
/-- Row-major `x`-slice action of `centeredLaplacian2DXMPO`. -/
theorem toGridLinearMap_centeredLaplacian2DXMPO_rowMajorEquiv (Lx Ly : ℕ) (Δx : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 ^ (Lx + Ly)))) (ℓx : Fin (2 ^ Lx)) (ℓy : Fin (2 ^ Ly)) :
    (centeredLaplacian2DXMPO Lx Ly Δx).toGridLinearMap u (rowMajorEquiv 2 Lx Ly (ℓx, ℓy)) =
      (centeredLaplacian1DMPO Lx Δx).toGridLinearMap
        (WithLp.toLp 2 fun ℓx' ↦ u (rowMajorEquiv 2 Lx Ly (ℓx', ℓy))) ℓx :=
  MPOOperator.toGridLinearMap_append_idOp_rowMajorEquiv _ Ly u ℓx ℓy
/-- Row-major `y`-slice action of `centeredLaplacian2DYMPO`. -/
theorem toGridLinearMap_centeredLaplacian2DYMPO_rowMajorEquiv (Lx Ly : ℕ) (Δy : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 ^ (Lx + Ly)))) (ℓx : Fin (2 ^ Lx)) (ℓy : Fin (2 ^ Ly)) :
    (centeredLaplacian2DYMPO Lx Ly Δy).toGridLinearMap u (rowMajorEquiv 2 Lx Ly (ℓx, ℓy)) =
      (centeredLaplacian1DMPO Ly Δy).toGridLinearMap
        (WithLp.toLp 2 fun ℓy' ↦ u (rowMajorEquiv 2 Lx Ly (ℓx, ℓy'))) ℓy :=
  MPOOperator.toGridLinearMap_idOp_append_rowMajorEquiv Lx _ u ℓx ℓy
end Specializations

/-! ### 5. Discrete inner-product and operator-norm bounds -/
section EnergyAndNormBounds
private lemma sum_shift_up_eq {m : ℕ} (g : Fin (m + 1) → Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), if h : i.1 + 1 < m + 1 then g i ⟨i.1 + 1, h⟩ else 0) =
      ∑ k : Fin m, g k.castSucc k.succ := by
  rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left (by simp)]; rfl
private lemma sum_shift_down_eq {m : ℕ} (g : Fin (m + 1) → Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1),
        if h : 0 < i.1 then g i ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt h zero_lt_one) i.2⟩ else 0) =
      ∑ k : Fin m, g k.succ k.castSucc := by
  rw [Fin.sum_univ_succ, dite_eq_right (by simp), zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left (by simp)]; rfl
private lemma tridiag_skew_sum_eq_zero (N : ℕ) (α : ℝ) (w : Fin N → ℝ) :
    (∑ i : Fin N,
      ((if h : 0 < i.1 then -α * w ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt h zero_lt_one) i.2⟩ else 0) +
       0 * w i + (if h : i.1 + 1 < N then α * w ⟨i.1 + 1, h⟩ else 0)) * w i) = 0 := by
  cases N with
  | zero => simp
  | succ m =>
    simp only [zero_mul, add_zero, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin (m + 1),
        (if h : 0 < i.1 then -α * w ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt h zero_lt_one) i.2⟩
         else 0) * w i) = -α * ∑ k : Fin m, w k.castSucc * w k.succ := by
      rw [show (∑ k : Fin m, w k.castSucc * w k.succ) = ∑ k : Fin m, w k.succ * w k.castSucc from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
        ← sum_shift_down_eq (fun a b ↦ w a * w b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have h2 : (∑ i : Fin (m + 1),
        (if h : i.1 + 1 < m + 1 then α * w ⟨i.1 + 1, h⟩ else 0) * w i) =
        α * ∑ k : Fin m, w k.castSucc * w k.succ := by
      rw [← sum_shift_up_eq (fun a b ↦ w a * w b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [h1, h2]; ring
private lemma tridiag_laplacian_sum_nonpos (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) (w : Fin N → ℝ) :
    (∑ i : Fin N,
      ((if h : 0 < i.1 then β * w ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt h zero_lt_one) i.2⟩ else 0) +
       (-2 * β) * w i + (if h : i.1 + 1 < N then β * w ⟨i.1 + 1, h⟩ else 0)) * w i) ≤ 0 := by
  cases N with
  | zero => simp
  | succ m =>
    have h1 : (∑ i : Fin (m + 1),
        (if h : 0 < i.1 then β * w ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt h zero_lt_one) i.2⟩
         else 0) * w i) = β * ∑ k : Fin m, w k.succ * w k.castSucc := by
      rw [← sum_shift_down_eq (fun a b ↦ w a * w b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have h2 : (∑ i : Fin (m + 1), (-2 * β) * w i * w i) = -2 * β * ∑ i : Fin (m + 1), w i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ i : Fin (m + 1),
        (if h : i.1 + 1 < m + 1 then β * w ⟨i.1 + 1, h⟩ else 0) * w i) =
        β * ∑ k : Fin m, w k.castSucc * w k.succ := by
      rw [← sum_shift_up_eq (fun a b ↦ w a * w b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    simp only [add_mul, Finset.sum_add_distrib]; rw [h1, h2, h3]
    have hsq1 : (∑ i : Fin (m + 1), w i ^ 2) = w 0 ^ 2 + ∑ k : Fin m, w k.succ ^ 2 :=
      Fin.sum_univ_succ _
    have hsq2 : (∑ i : Fin (m + 1), w i ^ 2) =
        (∑ k : Fin m, w k.castSucc ^ 2) + w (Fin.last m) ^ 2 := Fin.sum_univ_castSucc _
    have hdiff : (∑ k : Fin m, (w k.succ - w k.castSucc) ^ 2) =
        (∑ k : Fin m, w k.succ ^ 2) - (∑ k : Fin m, w k.succ * w k.castSucc) -
        (∑ k : Fin m, w k.castSucc * w k.succ) + (∑ k : Fin m, w k.castSucc ^ 2) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcore : (∑ k : Fin m, w k.succ * w k.castSucc) - 2 * (∑ i : Fin (m + 1), w i ^ 2) +
        (∑ k : Fin m, w k.castSucc * w k.succ) =
        -(w 0 ^ 2 + w (Fin.last m) ^ 2 + ∑ k : Fin m, (w k.succ - w k.castSucc) ^ 2) := by linarith
    have hsbp : β * (∑ k : Fin m, w k.succ * w k.castSucc) +
        -2 * β * (∑ i : Fin (m + 1), w i ^ 2) + β * (∑ k : Fin m, w k.castSucc * w k.succ) =
        -β * (w 0 ^ 2 + w (Fin.last m) ^ 2 + ∑ k : Fin m, (w k.succ - w k.castSucc) ^ 2) := by
      linear_combination β * hcore
    rw [hsbp]
    have hpos : 0 ≤ w 0 ^ 2 + w (Fin.last m) ^ 2 + ∑ k : Fin m, (w k.succ - w k.castSucc) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
/-- Skew-symmetry quadratic-form identity `⟪w, 𝒟_x w⟫_ℝ = 0` for the 1D centered advection MPO on
`EuclideanSpace ℝ (Fin (2 ^ L))` (`0 < L`). -/
theorem inner_centeredAdvection1DMPO_self_eq_zero {L : ℕ} (hL : 0 < L) (Δx : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 ^ L))) :
    ⟪w, (centeredAdvection1DMPO L Δx).toGridLinearMap w⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, centeredAdvection1DMPO_def,
    toGridLinearMap_tridiagMPO_apply hL]
  rw [show -1 / (2 * Δx) = -(1 / (2 * Δx)) by ring]
  exact tridiag_skew_sum_eq_zero (2 ^ L) (1 / (2 * Δx)) w
/-- Negative semidefiniteness `⟪w, 𝒟_{xx} w⟫_ℝ ≤ 0` of the 1D centered Laplacian MPO on
`EuclideanSpace ℝ (Fin (2 ^ L))` (`0 < L`) for all `Δx : ℝ`. -/
theorem inner_centeredLaplacian1DMPO_self_nonpos {L : ℕ} (hL : 0 < L) (Δx : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 ^ L))) :
    ⟪w, (centeredLaplacian1DMPO L Δx).toGridLinearMap w⟫_ℝ ≤ 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, centeredLaplacian1DMPO_def,
    toGridLinearMap_tridiagMPO_apply hL]
  rw [show -2 / Δx ^ 2 = -2 * (1 / Δx ^ 2) by ring]
  exact tridiag_laplacian_sum_nonpos (2 ^ L) (1 / Δx ^ 2) (div_nonneg zero_le_one (sq_nonneg Δx)) w
private def gridShiftDown {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    if 0 < i.1 then w ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ else 0
private def gridShiftUp {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ if h : i.1 + 1 < N then w ⟨i.1 + 1, h⟩ else 0
private lemma norm_gridShiftDown_le {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    ‖gridShiftDown w‖ ≤ ‖w‖ := by
  have hsq : ‖gridShiftDown w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    cases N with
    | zero => simp
    | succ m =>
      simp only [Real.norm_eq_abs, sq_abs, gridShiftDown]
      have hlhs : (∑ x : Fin (m + 1),
          (if 0 < x.1 then w ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le x.1 1) x.2⟩
           else 0) ^ 2) = ∑ k : Fin m, w k.castSucc ^ 2 := by
        rw [Fin.sum_univ_succ, ite_eq_right (by simp), sq, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [ite_eq_left (by simp)]; rfl
      rw [hlhs, Fin.sum_univ_castSucc]; linarith [sq_nonneg (w (Fin.last m))]
  nlinarith [norm_nonneg (gridShiftDown w), norm_nonneg w]
private lemma norm_gridShiftUp_le {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    ‖gridShiftUp w‖ ≤ ‖w‖ := by
  have hsq : ‖gridShiftUp w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    cases N with
    | zero => simp
    | succ m =>
      simp only [Real.norm_eq_abs, sq_abs, gridShiftUp]
      have hlhs : (∑ x : Fin (m + 1),
          (if h : x.1 + 1 < m + 1 then w ⟨x.1 + 1, h⟩ else 0) ^ 2) =
          ∑ k : Fin m, w k.succ ^ 2 := by
        rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), sq, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [dite_eq_left (by simp)]; rfl
      rw [hlhs, Fin.sum_univ_succ]; linarith [sq_nonneg (w 0)]
  nlinarith [norm_nonneg (gridShiftUp w), norm_nonneg w]
/-- General Euclidean `L²` operator-norm bound `(|am1| + |a0| + |ap1|) * ‖w‖` for `tridiagMPO`
(`0 < L`). -/
theorem norm_tridiagMPO_toGridLinearMap_le {L : ℕ} (hL : 0 < L) (am1 a0 ap1 : ℝ)
    (w : EuclideanSpace ℝ (Fin (2 ^ L))) :
    ‖(tridiagMPO L am1 a0 ap1).toGridLinearMap w‖ ≤ (|am1| + |a0| + |ap1|) * ‖w‖ := by
  have hdecomp : (tridiagMPO L am1 a0 ap1).toGridLinearMap w =
      am1 • gridShiftDown w + a0 • w + ap1 • gridShiftUp w := by
    ext i; rw [toGridLinearMap_tridiagMPO_apply hL]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridShiftDown, gridShiftUp]
    split_ifs <;> ring
  rw [hdecomp]
  calc ‖am1 • gridShiftDown w + a0 • w + ap1 • gridShiftUp w‖
    _ ≤ ‖am1 • gridShiftDown w‖ + ‖a0 • w‖ + ‖ap1 • gridShiftUp w‖ := by
        linarith [norm_add_le (am1 • gridShiftDown w + a0 • w) (ap1 • gridShiftUp w),
          norm_add_le (am1 • gridShiftDown w) (a0 • w)]
    _ = |am1| * ‖gridShiftDown w‖ + |a0| * ‖w‖ + |ap1| * ‖gridShiftUp w‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |am1| * ‖w‖ + |a0| * ‖w‖ + |ap1| * ‖w‖ := by
        gcongr
        · exact norm_gridShiftDown_le w
        · exact norm_gridShiftUp_le w
    _ = (|am1| + |a0| + |ap1|) * ‖w‖ := by ring
/-- Euclidean `L²` operator-norm bound `‖𝒟_x w‖ ≤ (1 / Δx) ‖w‖` for the 1D centered advection MPO
(`0 < L`, `0 < Δx`). -/
theorem norm_centeredAdvection1DMPO_le {L : ℕ} (hL : 0 < L) {Δx : ℝ} (hΔx : 0 < Δx)
    (w : EuclideanSpace ℝ (Fin (2 ^ L))) :
    ‖(centeredAdvection1DMPO L Δx).toGridLinearMap w‖ ≤ (1 / Δx) * ‖w‖ := by
  rw [centeredAdvection1DMPO_def]
  refine (norm_tridiagMPO_toGridLinearMap_le hL (-1 / (2 * Δx)) 0 (1 / (2 * Δx)) w).trans ?_
  have hpos : 0 < 2 * Δx := by positivity
  have habs1 : |-1 / (2 * Δx)| = 1 / (2 * Δx) := by
    rw [show -1 / (2 * Δx) = -(1 / (2 * Δx)) by ring, abs_neg, abs_of_pos (div_pos one_pos hpos)]
  have habs2 : |1 / (2 * Δx)| = 1 / (2 * Δx) := abs_of_pos (div_pos one_pos hpos)
  rw [habs1, abs_zero, habs2]; exact le_of_eq (by ring)
/-- Euclidean `L²` operator-norm bound `‖𝒟_{xx} w‖ ≤ (4 / Δx²) ‖w‖` for the 1D centered Laplacian
MPO (`0 < L`, `0 < Δx`). -/
theorem norm_centeredLaplacian1DMPO_le {L : ℕ} (hL : 0 < L) {Δx : ℝ} (hΔx : 0 < Δx)
    (w : EuclideanSpace ℝ (Fin (2 ^ L))) :
    ‖(centeredLaplacian1DMPO L Δx).toGridLinearMap w‖ ≤ (4 / Δx ^ 2) * ‖w‖ := by
  rw [centeredLaplacian1DMPO_def]
  refine (norm_tridiagMPO_toGridLinearMap_le hL (1 / Δx ^ 2) (-2 / Δx ^ 2) (1 / Δx ^ 2) w).trans ?_
  have hsq : 0 < Δx ^ 2 := sq_pos_of_pos hΔx
  have habs1 : |1 / Δx ^ 2| = 1 / Δx ^ 2 := abs_of_pos (div_pos one_pos hsq)
  have habs2 : |-2 / Δx ^ 2| = 2 / Δx ^ 2 := by
    rw [show -2 / Δx ^ 2 = -(2 / Δx ^ 2) by ring, abs_neg, abs_of_pos (div_pos two_pos hsq)]
  rw [habs1, habs2]; exact le_of_eq (by ring)
end EnergyAndNormBounds

end Papers.arxiv_2607_14150
