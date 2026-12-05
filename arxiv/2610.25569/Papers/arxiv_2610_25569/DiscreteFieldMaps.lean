module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.ChebyshevFieldMaps
public import Papers.arxiv_2610_25569.PodReduction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Field Maps, Chebyshev Surrogates, and Online Assembly Bounds

Formalization of Section 4.4 (, lines 375–440) and its Chebyshev
approximation and convergence bridge for Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for
the High-Field Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Discrete macroscopic half-flux maps**: `H0Plus`, `H0Plus_def`, `H0Plus_apply`,
  `H0Plus_nonneg`, `H0Minus`, `H0Minus_def`, `H0Minus_apply`,
  `H0Minus_nonneg`, `kfvsFlux_sampledMaxwellian_eq`,
  `velMoment_upwindMatrix_sampledMaxwellian_eq`.
- **Discrete projected Maxwellian field maps**:
  `xvInner_upwindMatrix_eq_transpose`, `H1Grid`, `H1Grid_def`,
  `H1Grid_apply`, `H2Grid`, `H2Grid_def`, `H2Grid_apply`, `dEH2Grid`,
  `dEH2Grid_def`, `dEH2Grid_apply`, `hasDerivAt_H2Grid`,
  `deriv_H2Grid_eq_dEH2Grid`, `J1hGrid_eq_sum_H1Grid`, `J2hGrid_eq_sum_H2Grid`,
  `J3hGrid_eq_sum_H2Grid`, `J3hGrid_eq_sum_j_sum_H2Grid`.
- **Chebyshev surrogate field maps and spectral convergence**: `H0PlusApprox`,
  `H0PlusApprox_def`, `H0MinusApprox`, `H0MinusApprox_def`, `H1GridApprox`,
  `H1GridApprox_def`, `H2GridApprox`, `H2GridApprox_def`, `dEH2GridApprox`,
  `dEH2GridApprox_def`, `abs_eval_H0PlusApprox_sub_le`,
  `abs_eval_H0MinusApprox_sub_le`, `abs_eval_H1GridApprox_sub_le`,
  `abs_eval_H2GridApprox_sub_le`, `abs_eval_dEH2GridApprox_sub_le`.
- **Online Chebyshev assembly, discrete conservation, and error bounds**: `kfvsFluxApprox`,
  `kfvsFluxApprox_def`, `kfvsFluxApprox_apply`, `macroFluxDivApprox`,
  `macroFluxDivApprox_def`, `macroFluxDivApprox_apply`, `macroFluxDivApprox_eq`,
  `sum_macroFluxDivApprox_eq_zero`, `J1hGridApprox`, `J1hGridApprox_def`,
  `J1hGridApprox_apply`, `J2hGridApprox`, `J2hGridApprox_def`,
  `J2hGridApprox_apply`, `J3hGridApprox`, `J3hGridApprox_def`,
  `J3hGridApprox_apply`, `xNorm_discretePoisson_le`,
  `xNorm_discretePoisson_diff_le`, `abs_discretePoisson_le`, `abs_H2Grid_le`,
  `abs_dEH2Grid_le`, `abs_kfvsFluxApprox_sub_le`, `abs_macroFluxDivApprox_sub_le`,
  `abs_J1hGridApprox_sub_le`, `abs_J2hGridApprox_sub_le`, `abs_J3hGridApprox_sub_le`.
- **Concrete witness**: `paperTestGrid_dipoleMode_fieldMap_witness`.

## Source correspondence

Coverage of `main_final.tex`:
- Section 4.4 (, lines 375–440):
  - , , and :
    `H0Plus`, `H0Minus`, `kfvsFlux_sampledMaxwellian_eq`, and
    `velMoment_upwindMatrix_sampledMaxwellian_eq`.
  - , , ,
    , and :
    `xvInner_upwindMatrix_eq_transpose`, `H1Grid`, `H2Grid`, `dEH2Grid`,
    `hasDerivAt_H2Grid`, `deriv_H2Grid_eq_dEH2Grid`, `J1hGrid_eq_sum_H1Grid`,
    `J2hGrid_eq_sum_H2Grid`, `J3hGrid_eq_sum_H2Grid`, and
    `J3hGrid_eq_sum_j_sum_H2Grid`.
  - Online Chebyshev assembly ( steps 1–3, discrete mass
    conservation , and Bernstein-ellipse $O(\rho^{-K})$
    convergence from Section 3.2): `H0PlusApprox`, `H0MinusApprox`,
    `H1GridApprox`, `H2GridApprox`, `dEH2GridApprox`,
    `abs_eval_H0PlusApprox_sub_le` through `abs_eval_dEH2GridApprox_sub_le`,
    `kfvsFluxApprox`, `macroFluxDivApprox`, `sum_macroFluxDivApprox_eq_zero`,
    `J1hGridApprox`, `J2hGridApprox`, `J3hGridApprox`, and
    `abs_kfvsFluxApprox_sub_le` through `abs_J3hGridApprox_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open scoped BigOperators Matrix Polynomial ZMod

/-! ### 1. Discrete Macro Flux Maps -/

section MacroFluxMaps

/-- Discrete positive half-flux map
$H_0^+(E) := \frac{\Delta v}{\sqrt{2\pi}} \sum_q v_q^+ e^{-(v_q - E)^2 / 2}$ (`eq:flux_maps_def`).
-/
noncomputable def H0Plus (G : PhaseSpaceGrid) (E : ℝ) : ℝ :=
  (G.dv / Real.sqrt (2 * Real.pi)) *
    ∑ q : Fin G.nv, vPos (G.vNode q) * Real.exp (-((G.vNode q - E) ^ 2) / 2)

/-- Function-level definitional formula for `H0Plus`. -/
theorem H0Plus_def (G : PhaseSpaceGrid) :
    H0Plus G = fun E : ℝ ↦ (G.dv / Real.sqrt (2 * Real.pi)) *
      ∑ q : Fin G.nv, vPos (G.vNode q) * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Pointwise evaluation formula for `H0Plus`. -/
@[simp, grind =]
theorem H0Plus_apply (G : PhaseSpaceGrid) (E : ℝ) :
    H0Plus G E = (G.dv / Real.sqrt (2 * Real.pi)) *
      ∑ q : Fin G.nv, vPos (G.vNode q) * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Nonnegativity of `H0Plus`. -/
theorem H0Plus_nonneg (G : PhaseSpaceGrid) (E : ℝ) : 0 ≤ H0Plus G E := by
  rw [H0Plus_apply]
  refine mul_nonneg (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _)) ?_
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (vPos_nonneg _) (Real.exp_pos _).le

/-- Discrete negative half-flux map
$H_0^-(E) := \frac{\Delta v}{\sqrt{2\pi}} \sum_q v_q^- e^{-(v_q - E)^2 / 2}$ (`eq:flux_maps_def`).
-/
noncomputable def H0Minus (G : PhaseSpaceGrid) (E : ℝ) : ℝ :=
  (G.dv / Real.sqrt (2 * Real.pi)) *
    ∑ q : Fin G.nv, vNeg (G.vNode q) * Real.exp (-((G.vNode q - E) ^ 2) / 2)

/-- Function-level definitional formula for `H0Minus`. -/
theorem H0Minus_def (G : PhaseSpaceGrid) :
    H0Minus G = fun E : ℝ ↦ (G.dv / Real.sqrt (2 * Real.pi)) *
      ∑ q : Fin G.nv, vNeg (G.vNode q) * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Pointwise evaluation formula for `H0Minus`. -/
@[simp, grind =]
theorem H0Minus_apply (G : PhaseSpaceGrid) (E : ℝ) :
    H0Minus G E = (G.dv / Real.sqrt (2 * Real.pi)) *
      ∑ q : Fin G.nv, vNeg (G.vNode q) * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Nonnegativity of `H0Minus`. -/
theorem H0Minus_nonneg (G : PhaseSpaceGrid) (E : ℝ) : 0 ≤ H0Minus G E := by
  rw [H0Minus_apply]
  refine mul_nonneg (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _)) ?_
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (vNeg_nonneg _) (Real.exp_pos _).le

private lemma sum_halfFlux_mul_sampledMaxwellian (G : PhaseSpaceGrid) (vHalf : ℝ → ℝ)
    (ρ E : Fin G.nx → ℝ) (p : Fin G.nx) :
    G.dv * ∑ q : Fin G.nv, vHalf (G.vNode q) *
        ((ρ p / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q - E p) ^ 2) / 2)) =
      ρ p * ((G.dv / Real.sqrt (2 * Real.pi)) *
        ∑ q : Fin G.nv, vHalf (G.vNode q) * Real.exp (-((G.vNode q - E p) ^ 2) / 2)) := by
  have hterm : ∀ q : Fin G.nv, vHalf (G.vNode q) *
        ((ρ p / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q - E p) ^ 2) / 2)) =
      (ρ p / Real.sqrt (2 * Real.pi)) *
        (vHalf (G.vNode q) * Real.exp (-((G.vNode q - E p) ^ 2) / 2)) := fun q ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Field-map expression for the KFVS interface flux on a sampled Maxwellian (`eq:flux_maps_new`):
$F_{p+1/2} = \rho_p H_0^+(E_p) - \rho_{p+1} H_0^-(E_{p+1})$. -/
theorem kfvsFlux_sampledMaxwellian_eq (G : PhaseSpaceGrid) (ρ E : Fin G.nx → ℝ)
    (p : Fin G.nx) :
    kfvsFlux G (sampledMaxwellian G ρ E) p =
      ρ p * H0Plus G (E p) - ρ (p + 1) * H0Minus G (E (p + 1)) := by
  rw [kfvsFlux_apply, H0Plus_apply, H0Minus_apply]
  simp only [sampledMaxwellian_apply, Finset.sum_sub_distrib, mul_sub]
  rw [sum_halfFlux_mul_sampledMaxwellian G vPos ρ E p,
    sum_halfFlux_mul_sampledMaxwellian G vNeg ρ E (p + 1)]

/-- Field-map expression for the macroscopic flux divergence
$\langle A\mathbf{M} \rangle_{\Delta v}$ (`eq:macro_flux_maps_new`). -/
theorem velMoment_upwindMatrix_sampledMaxwellian_eq (G : PhaseSpaceGrid) (ρ E : Fin G.nx → ℝ)
    (p : Fin G.nx) :
    velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E) p =
      (ρ p * H0Plus G (E p) - ρ (p + 1) * H0Minus G (E (p + 1)) -
        ρ (p - 1) * H0Plus G (E (p - 1)) + ρ p * H0Minus G (E p)) / G.dx := by
  rw [velMoment_upwindMatrix_eq_kfvsFlux_diff, kfvsFlux_sampledMaxwellian_eq,
    kfvsFlux_sampledMaxwellian_eq, sub_add_cancel]
  ring

end MacroFluxMaps

/-! ### 2. Discrete Projected Maxwellian Field Maps -/

section ProjectedFieldMaps

/-- Adjoint identity for the discrete upwind matrix under `xvInner`:
$\langle \mathbf{u}, A\mathbf{w} \rangle_{\Delta x\Delta v} =
\langle A^{\mathsf{T}} \mathbf{u}, \mathbf{w} \rangle_{\Delta x\Delta v}$. -/
theorem xvInner_upwindMatrix_eq_transpose (G : PhaseSpaceGrid)
    (u w : Fin G.nx × Fin G.nv → ℝ) :
    xvInner G u (upwindMatrix G *ᵥ w) = xvInner G ((upwindMatrix G)ᵀ *ᵥ u) w := by
  rw [xvInner_apply, xvInner_apply, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Discrete first projected field map
$H_{1,i}(x_p, E) := \frac{\Delta v}{\sqrt{2\pi}} \sum_q (A^{\mathsf{T}} \boldsymbol{\phi}_i)_{p,q}
e^{-(v_q - E)^2 / 2}$ (`eq:h1_grid_def`). -/
noncomputable def H1Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) : ℝ :=
  (G.dv / Real.sqrt (2 * Real.pi)) *
    ∑ q : Fin G.nv, ((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q) *
      Real.exp (-((G.vNode q - E) ^ 2) / 2)

/-- Function-level definitional formula for `H1Grid`. -/
theorem H1Grid_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) :
    H1Grid G Φ i p = fun E : ℝ ↦
      (G.dv / Real.sqrt (2 * Real.pi)) *
        ∑ q : Fin G.nv, ((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q) *
          Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Pointwise evaluation formula for `H1Grid`. -/
@[simp, grind =]
theorem H1Grid_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) :
    H1Grid G Φ i p E =
      (G.dv / Real.sqrt (2 * Real.pi)) *
        ∑ q : Fin G.nv, ((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q) *
          Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Discrete second projected field map
$H_{2,i}(x_p, E) := \frac{\Delta v}{\sqrt{2\pi}} \sum_q \phi_{i,p,q}\,
e^{-(v_q - E)^2 / 2}$ (`eq:h2_grid_def`). -/
noncomputable def H2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) : ℝ :=
  (G.dv / Real.sqrt (2 * Real.pi)) *
    ∑ q : Fin G.nv, Φ (p, q) i * Real.exp (-((G.vNode q - E) ^ 2) / 2)

/-- Function-level definitional formula for `H2Grid`. -/
theorem H2Grid_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) :
    H2Grid G Φ i p = fun E : ℝ ↦
      (G.dv / Real.sqrt (2 * Real.pi)) *
        ∑ q : Fin G.nv, Φ (p, q) i * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Pointwise evaluation formula for `H2Grid`. -/
@[simp, grind =]
theorem H2Grid_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) :
    H2Grid G Φ i p E =
      (G.dv / Real.sqrt (2 * Real.pi)) *
        ∑ q : Fin G.nv, Φ (p, q) i * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Field derivative of `H2Grid`:
$\partial_E H_{2,i}(x_p, E) = \frac{\Delta v}{\sqrt{2\pi}} \sum_q \phi_{i,p,q}\,(v_q - E)\,
e^{-(v_q - E)^2 / 2}$ (`eq:h2_grid_def`). -/
noncomputable def dEH2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) : ℝ :=
  (G.dv / Real.sqrt (2 * Real.pi)) *
    ∑ q : Fin G.nv, Φ (p, q) i * (G.vNode q - E) * Real.exp (-((G.vNode q - E) ^ 2) / 2)

/-- Function-level definitional formula for `dEH2Grid`. -/
theorem dEH2Grid_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) :
    dEH2Grid G Φ i p = fun E : ℝ ↦
      (G.dv / Real.sqrt (2 * Real.pi)) *
        ∑ q : Fin G.nv, Φ (p, q) i * (G.vNode q - E) * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Pointwise evaluation formula for `dEH2Grid`. -/
@[simp, grind =]
theorem dEH2Grid_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) :
    dEH2Grid G Φ i p E =
      (G.dv / Real.sqrt (2 * Real.pi)) *
        ∑ q : Fin G.nv, Φ (p, q) i * (G.vNode q - E) * Real.exp (-((G.vNode q - E) ^ 2) / 2) := rfl

/-- Exact differentiation of `H2Grid G Φ i p` with respect to the scalar field `E`
(`eq:h2_grid_def`). -/
theorem hasDerivAt_H2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) :
    HasDerivAt (H2Grid G Φ i p) (dEH2Grid G Φ i p E) E := by
  have hterm :
      ∀ q : Fin G.nv, HasDerivAt
          (fun e : ℝ ↦ Φ (p, q) i * Real.exp (-((G.vNode q - e) ^ 2) / 2))
          (Φ (p, q) i * (G.vNode q - E) * Real.exp (-((G.vNode q - E) ^ 2) / 2)) E := fun q ↦ by
    have hsq : HasDerivAt (fun e : ℝ ↦ -((G.vNode q - e) ^ 2) / 2) (G.vNode q - E) E := by
      convert ((((hasDerivAt_id' E).const_sub (G.vNode q)).pow 2).neg).div_const 2 using 1
      ring
    convert hsq.exp.const_mul (Φ (p, q) i) using 1
    ring
  have hsum : HasDerivAt
      (fun e : ℝ ↦ ∑ q : Fin G.nv, Φ (p, q) i * Real.exp (-((G.vNode q - e) ^ 2) / 2))
      (∑ q : Fin G.nv, Φ (p, q) i * (G.vNode q - E) * Real.exp (-((G.vNode q - E) ^ 2) / 2)) E :=
    HasDerivAt.fun_sum fun q _ ↦ hterm q
  rw [H2Grid_def, dEH2Grid_apply]
  exact hsum.const_mul (G.dv / Real.sqrt (2 * Real.pi))

/-- `deriv` form of `hasDerivAt_H2Grid`. -/
theorem deriv_H2Grid_eq_dEH2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) :
    deriv (H2Grid G Φ i p) E = dEH2Grid G Φ i p E :=
  (hasDerivAt_H2Grid G Φ i p E).deriv

/-- Field-map representation of $\mathcal{J}_{1,i,h}$ (`eq:transport_maps`):
$\mathcal{J}_{1,i,h} = \Delta x \sum_p \rho_p H_{1,i}(x_p, E_p)$. -/
theorem J1hGrid_eq_sum_H1Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (ρ E : Fin G.nx → ℝ) (i : Fin r) :
    J1hGrid G Φ ρ E i = G.dx * ∑ p : Fin G.nx, ρ p * H1Grid G Φ i p (E p) := by
  rw [J1hGrid_def, xvInner_upwindMatrix_eq_transpose, xvInner_apply, dotProduct,
    Fintype.sum_prod_type]
  simp_rw [sampledMaxwellian_apply, H1Grid_apply]
  rw [mul_assoc, Finset.mul_sum]
  refine congrArg (G.dx * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  have hterm :
      ∀ q : Fin G.nv, ((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q) *
          ((ρ p / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q - E p) ^ 2) / 2)) =
        (ρ p / Real.sqrt (2 * Real.pi)) *
          (((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q) *
            Real.exp (-((G.vNode q - E p) ^ 2) / 2)) := fun q ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

private lemma xvInner_tangent_eq_sum_H2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (ρ E u v : Fin G.nx → ℝ) (i : Fin r) :
    xvInner G (fun pq ↦ Φ pq i)
        (cellMul (dRhoMaxwellianGrid G E) u + cellMul (dEMaxwellianGrid G ρ E) v) =
      G.dx * ∑ p : Fin G.nx,
        (u p * H2Grid G Φ i p (E p) + ρ p * v p * dEH2Grid G Φ i p (E p)) := by
  rw [xvInner_apply, dotProduct, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]
  refine congrArg (G.dx * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  simp only [Pi.add_apply, cellMul_apply, dRhoMaxwellianGrid_apply, dEMaxwellianGrid_apply,
    sampledMaxwellian_apply, H2Grid_apply, dEH2Grid_apply]
  have hterm :
      ∀ q : Fin G.nv, Φ (p, q) i *
          ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((G.vNode q - E p) ^ 2) / 2) * u p +
            (G.vNode q - E p) * ((ρ p / Real.sqrt (2 * Real.pi)) *
              Real.exp (-((G.vNode q - E p) ^ 2) / 2)) * v p) =
        (u p / Real.sqrt (2 * Real.pi)) *
            (Φ (p, q) i * Real.exp (-((G.vNode q - E p) ^ 2) / 2)) +
          (ρ p * v p / Real.sqrt (2 * Real.pi)) *
            (Φ (p, q) i * (G.vNode q - E p) *
              Real.exp (-((G.vNode q - E p) ^ 2) / 2)) := fun q ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Field-map representation of $\mathcal{J}_{2,i,h}$ (`eq:tangent_grid`). -/
theorem J2hGrid_eq_sum_H2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (ρ E : Fin G.nx → ℝ) (i : Fin r) :
    let dFluxM := velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E)
    J2hGrid G Φ ρ E i = G.dx * ∑ p : Fin G.nx,
      (dFluxM p * H2Grid G Φ i p (E p) +
        ρ p * discretePoisson G dFluxM p * dEH2Grid G Φ i p (E p)) := by
  rw [J2hGrid_def]; exact xvInner_tangent_eq_sum_H2Grid G Φ ρ E _ _ i

/-- Field-map representation of $\mathcal{J}_{3,i,h}$ (`eq:micro_tangent_grid`). -/
theorem J3hGrid_eq_sum_H2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ)
    (i : Fin r) :
    let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
    J3hGrid G Φ ρ E a i = G.dx * ∑ p : Fin G.nx,
      (dFluxG p * H2Grid G Φ i p (E p) +
        ρ p * discretePoisson G dFluxG p * dEH2Grid G Φ i p (E p)) := by
  rw [J3hGrid_def]; exact xvInner_tangent_eq_sum_H2Grid G Φ ρ E _ _ i

/-- Factored field-map representation of $\mathcal{J}_{3,i,h}$ over reduced modes `j : Fin r`,
obtained via linearity of `discretePoisson`. -/
theorem J3hGrid_eq_sum_j_sum_H2Grid (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ)
    (i : Fin r) :
    J3hGrid G Φ ρ E a i = ∑ j : Fin r, a j * (G.dx * ∑ p : Fin G.nx,
      (velMomentMat G (upwindMatrix G * Φ) p j * H2Grid G Φ i p (E p) +
        ρ p * discretePoisson G (fun p' ↦ velMomentMat G (upwindMatrix G * Φ) p' j) p *
          dEH2Grid G Φ i p (E p))) := by
  let col : Fin r → Fin G.nx → ℝ := fun j p ↦ velMomentMat G (upwindMatrix G * Φ) p j
  have hdFlux : velMomentMat G (upwindMatrix G * Φ) *ᵥ a = ∑ j : Fin r, a j • col j := by
    ext p; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [col, smul_eq_mul, mul_comm]
  have hP : discretePoisson G (velMomentMat G (upwindMatrix G * Φ) *ᵥ a) =
      ∑ j : Fin r, a j • discretePoisson G (col j) := by
    rw [hdFlux, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul (discretePoisson G) (a j) (col j)
  have hpt :
      ∀ p : Fin G.nx,
        (velMomentMat G (upwindMatrix G * Φ) *ᵥ a) p * H2Grid G Φ i p (E p) +
          ρ p * discretePoisson G (velMomentMat G (upwindMatrix G * Φ) *ᵥ a) p *
            dEH2Grid G Φ i p (E p) =
          ∑ j : Fin r, a j * (col j p * H2Grid G Φ i p (E p) +
            ρ p * discretePoisson G (col j) p * dEH2Grid G Φ i p (E p)) := fun p ↦ by
    rw [hP, hdFlux]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [J3hGrid_eq_sum_H2Grid G Φ ρ E a i]
  change G.dx * ∑ p : Fin G.nx,
      ((velMomentMat G (upwindMatrix G * Φ) *ᵥ a) p * H2Grid G Φ i p (E p) +
        ρ p * discretePoisson G (velMomentMat G (upwindMatrix G * Φ) *ᵥ a) p *
          dEH2Grid G Φ i p (E p)) = _
  simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum]; ring

end ProjectedFieldMaps

/-! ### 3. Chebyshev Surrogate Field Maps and Spectral Convergence -/

section ChebyshevSurrogates

/-- Degree-`K` affine Chebyshev polynomial surrogate for `H0Plus G` on `[eMin, eMax]`. -/
noncomputable def H0PlusApprox (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) : ℝ[X] :=
  chebyshevFieldMapApprox eMin eMax he K (H0Plus G)

/-- Definitional formula for `H0PlusApprox`. -/
theorem H0PlusApprox_def (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) :
    H0PlusApprox G eMin eMax he K = chebyshevFieldMapApprox eMin eMax he K (H0Plus G) := rfl

/-- Degree-`K` affine Chebyshev polynomial surrogate for `H0Minus G` on `[eMin, eMax]`. -/
noncomputable def H0MinusApprox (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) : ℝ[X] :=
  chebyshevFieldMapApprox eMin eMax he K (H0Minus G)

/-- Definitional formula for `H0MinusApprox`. -/
theorem H0MinusApprox_def (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) :
    H0MinusApprox G eMin eMax he K = chebyshevFieldMapApprox eMin eMax he K (H0Minus G) := rfl

/-- Degree-`K` affine Chebyshev polynomial surrogate for `H1Grid G Φ i p` on `[eMin, eMax]`. -/
noncomputable def H1GridApprox (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) : ℝ[X] :=
  chebyshevFieldMapApprox eMin eMax he K (H1Grid G Φ i p)

/-- Definitional formula for `H1GridApprox`. -/
theorem H1GridApprox_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) :
    H1GridApprox G Φ i p eMin eMax he K =
      chebyshevFieldMapApprox eMin eMax he K (H1Grid G Φ i p) := rfl

/-- Degree-`K` affine Chebyshev polynomial surrogate for `H2Grid G Φ i p` on `[eMin, eMax]`. -/
noncomputable def H2GridApprox (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) : ℝ[X] :=
  chebyshevFieldMapApprox eMin eMax he K (H2Grid G Φ i p)

/-- Definitional formula for `H2GridApprox`. -/
theorem H2GridApprox_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) :
    H2GridApprox G Φ i p eMin eMax he K =
      chebyshevFieldMapApprox eMin eMax he K (H2Grid G Φ i p) := rfl

/-- Degree-`K` affine Chebyshev polynomial surrogate for `dEH2Grid G Φ i p` on `[eMin, eMax]`.
-/
noncomputable def dEH2GridApprox (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) : ℝ[X] :=
  chebyshevFieldMapApprox eMin eMax he K (dEH2Grid G Φ i p)

/-- Definitional formula for `dEH2GridApprox`. -/
theorem dEH2GridApprox_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ) :
    dEH2GridApprox G Φ i p eMin eMax he K =
      chebyshevFieldMapApprox eMin eMax he K (dEH2Grid G Φ i p) := rfl

private lemma abs_dv_div_sqrt_two_pi (G : PhaseSpaceGrid) :
    |G.dv / Real.sqrt (2 * Real.pi)| = G.dv / Real.sqrt (2 * Real.pi) :=
  abs_of_pos (div_pos G.dv_pos (Real.sqrt_pos.mpr (by positivity)))

/-- Spectral $O(\rho^{-K})$ convergence of `H0PlusApprox` on `[eMin, eMax]`. -/
theorem abs_eval_H0PlusApprox_sub_le (G : PhaseSpaceGrid) {eMin eMax ρ : ℝ}
    (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {e : ℝ} (he_mem : e ∈ Set.Icc eMin eMax) :
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vPos (G.vNode q)) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  have h := abs_eval_chebyshevFieldMapApprox_sub_le_of_gaussianSum
    (Finset.univ : Finset (Fin G.nv)) (G.dv / Real.sqrt (2 * Real.pi))
    (fun q ↦ vPos (G.vNode q)) G.vNode he hρ K he_mem
  have habs : ∑ q : Fin G.nv, |vPos (G.vNode q)| = ∑ q : Fin G.nv, vPos (G.vNode q) :=
    Finset.sum_congr rfl fun q _ ↦ abs_of_nonneg (vPos_nonneg _)
  dsimp only at h; rw [abs_dv_div_sqrt_two_pi, habs] at h
  simpa only [H0PlusApprox_def, H0Plus_def] using h

/-- Spectral $O(\rho^{-K})$ convergence of `H0MinusApprox` on `[eMin, eMax]`. -/
theorem abs_eval_H0MinusApprox_sub_le (G : PhaseSpaceGrid) {eMin eMax ρ : ℝ}
    (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {e : ℝ} (he_mem : e ∈ Set.Icc eMin eMax) :
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vNeg (G.vNode q)) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  have h := abs_eval_chebyshevFieldMapApprox_sub_le_of_gaussianSum
    (Finset.univ : Finset (Fin G.nv)) (G.dv / Real.sqrt (2 * Real.pi))
    (fun q ↦ vNeg (G.vNode q)) G.vNode he hρ K he_mem
  have habs : ∑ q : Fin G.nv, |vNeg (G.vNode q)| = ∑ q : Fin G.nv, vNeg (G.vNode q) :=
    Finset.sum_congr rfl fun q _ ↦ abs_of_nonneg (vNeg_nonneg _)
  dsimp only at h; rw [abs_dv_div_sqrt_two_pi, habs] at h
  simpa only [H0MinusApprox_def, H0Minus_def] using h

/-- Spectral $O(\rho^{-K})$ convergence of `H1GridApprox` on `[eMin, eMax]`. -/
theorem abs_eval_H1GridApprox_sub_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {e : ℝ}
    (he_mem : e ∈ Set.Icc eMin eMax) :
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) *
      (∑ q : Fin G.nv, |((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q)|) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    |(H1GridApprox G Φ i p eMin eMax he K).eval e - H1Grid G Φ i p e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  have h := abs_eval_chebyshevFieldMapApprox_sub_le_of_gaussianSum
    (Finset.univ : Finset (Fin G.nv)) (G.dv / Real.sqrt (2 * Real.pi))
    (fun q ↦ ((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q)) G.vNode he hρ K he_mem
  dsimp only at h; rw [abs_dv_div_sqrt_two_pi] at h
  simpa only [H1GridApprox_def, H1Grid_def] using h

/-- Spectral $O(\rho^{-K})$ convergence of `H2GridApprox` on `[eMin, eMax]`. -/
theorem abs_eval_H2GridApprox_sub_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {e : ℝ}
    (he_mem : e ∈ Set.Icc eMin eMax) :
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, |Φ (p, q) i|) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    |(H2GridApprox G Φ i p eMin eMax he K).eval e - H2Grid G Φ i p e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  have h := abs_eval_chebyshevFieldMapApprox_sub_le_of_gaussianSum
    (Finset.univ : Finset (Fin G.nv)) (G.dv / Real.sqrt (2 * Real.pi))
    (fun q ↦ Φ (p, q) i) G.vNode he hρ K he_mem
  dsimp only at h; rw [abs_dv_div_sqrt_two_pi] at h
  simpa only [H2GridApprox_def, H2Grid_def] using h

/-- Spectral $O(\rho^{-K})$ convergence of `dEH2GridApprox` on `[eMin, eMax]`. -/
theorem abs_eval_dEH2GridApprox_sub_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {e : ℝ}
    (he_mem : e ∈ Set.Icc eMin eMax) :
    let B : ℝ := ((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, |Φ (p, q) i|) *
      (1 + B) * Real.exp (B ^ 2 / 2)
    |(dEH2GridApprox G Φ i p eMin eMax he K).eval e - dEH2Grid G Φ i p e| ≤
      4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  have h := abs_eval_chebyshevFieldMapApprox_sub_le_of_derivGaussianSum
    (Finset.univ : Finset (Fin G.nv)) (G.dv / Real.sqrt (2 * Real.pi))
    (fun q ↦ Φ (p, q) i) G.vNode he hρ K he_mem
  dsimp only at h; rw [abs_dv_div_sqrt_two_pi] at h
  simpa only [dEH2GridApprox_def, dEH2Grid_def] using h

end ChebyshevSurrogates

/-! ### 4. Online Chebyshev Assembly, Discrete Conservation, and Error Bounds -/

section OnlineAssembly

/-- Chebyshev-evaluated online KFVS interface flux (`eq:flux_maps_new`, Algorithm 1 step 1). -/
noncomputable def kfvsFluxApprox (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (p : Fin G.nx) : ℝ :=
  ρ p * (H0PlusApprox G eMin eMax he K).eval (E p) -
    ρ (p + 1) * (H0MinusApprox G eMin eMax he K).eval (E (p + 1))

/-- Function-level definitional formula for `kfvsFluxApprox`. -/
theorem kfvsFluxApprox_def (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) :
    kfvsFluxApprox G eMin eMax he K ρ E = fun p : Fin G.nx ↦
      ρ p * (H0PlusApprox G eMin eMax he K).eval (E p) -
        ρ (p + 1) * (H0MinusApprox G eMin eMax he K).eval (E (p + 1)) := rfl

/-- Pointwise evaluation formula for `kfvsFluxApprox`. -/
@[simp, grind =]
theorem kfvsFluxApprox_apply (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (p : Fin G.nx) :
    kfvsFluxApprox G eMin eMax he K ρ E p =
      ρ p * (H0PlusApprox G eMin eMax he K).eval (E p) -
        ρ (p + 1) * (H0MinusApprox G eMin eMax he K).eval (E (p + 1)) := rfl

/-- Chebyshev-evaluated online macroscopic flux divergence (`eq:macro_flux_maps_new`,
Algorithm 1 step 1). -/
noncomputable def macroFluxDivApprox (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (p : Fin G.nx) : ℝ :=
  (kfvsFluxApprox G eMin eMax he K ρ E p - kfvsFluxApprox G eMin eMax he K ρ E (p - 1)) / G.dx

/-- Function-level definitional formula for `macroFluxDivApprox`. -/
theorem macroFluxDivApprox_def (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) :
    macroFluxDivApprox G eMin eMax he K ρ E = fun p : Fin G.nx ↦
      (kfvsFluxApprox G eMin eMax he K ρ E p -
        kfvsFluxApprox G eMin eMax he K ρ E (p - 1)) / G.dx := rfl

/-- Pointwise evaluation formula for `macroFluxDivApprox`. -/
@[simp, grind =]
theorem macroFluxDivApprox_apply (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (p : Fin G.nx) :
    macroFluxDivApprox G eMin eMax he K ρ E p =
      (kfvsFluxApprox G eMin eMax he K ρ E p -
        kfvsFluxApprox G eMin eMax he K ρ E (p - 1)) / G.dx := rfl

/-- Expanded stencil formula for `macroFluxDivApprox` mirroring `eq:macro_flux_maps_new`. -/
theorem macroFluxDivApprox_eq (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (p : Fin G.nx) :
    macroFluxDivApprox G eMin eMax he K ρ E p =
      (ρ p * (H0PlusApprox G eMin eMax he K).eval (E p) -
        ρ (p + 1) * (H0MinusApprox G eMin eMax he K).eval (E (p + 1)) -
        ρ (p - 1) * (H0PlusApprox G eMin eMax he K).eval (E (p - 1)) +
        ρ p * (H0MinusApprox G eMin eMax he K).eval (E p)) / G.dx := by
  rw [macroFluxDivApprox_apply, kfvsFluxApprox_apply, kfvsFluxApprox_apply, sub_add_cancel]; ring

/-- Identical telescoping discrete mass conservation of `macroFluxDivApprox` for every degree
`K`, density `ρ`, and field `E`:
$\sum_p (\widetilde{\langle A\mathbf{M} \rangle}_{\Delta v})_p = 0$. -/
theorem sum_macroFluxDivApprox_eq_zero (G : PhaseSpaceGrid) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) :
    ∑ p : Fin G.nx, macroFluxDivApprox G eMin eMax he K ρ E p = 0 := by
  simp only [macroFluxDivApprox_apply, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hsub : ∑ p : Fin G.nx, kfvsFluxApprox G eMin eMax he K ρ E (p - 1) =
      ∑ p : Fin G.nx, kfvsFluxApprox G eMin eMax he K ρ E p :=
    Fintype.sum_equiv (Equiv.subRight (1 : Fin G.nx)) _ _ fun _ ↦ rfl
  rw [hsub, sub_self, zero_div]

/-- Chebyshev-evaluated online approximation of $\mathcal{J}_{1,i,h}$ (`eq:transport_maps`,
Algorithm 1 step 3). -/
noncomputable def J1hGridApprox (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (i : Fin r) : ℝ :=
  G.dx * ∑ p : Fin G.nx, ρ p * (H1GridApprox G Φ i p eMin eMax he K).eval (E p)

/-- Function-level definitional formula for `J1hGridApprox`. -/
theorem J1hGridApprox_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) :
    J1hGridApprox G Φ eMin eMax he K ρ E = fun i : Fin r ↦
      G.dx * ∑ p : Fin G.nx, ρ p * (H1GridApprox G Φ i p eMin eMax he K).eval (E p) := rfl

/-- Pointwise evaluation formula for `J1hGridApprox`. -/
@[simp, grind =]
theorem J1hGridApprox_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (i : Fin r) :
    J1hGridApprox G Φ eMin eMax he K ρ E i =
      G.dx * ∑ p : Fin G.nx, ρ p * (H1GridApprox G Φ i p eMin eMax he K).eval (E p) := rfl

/-- Chebyshev-evaluated online approximation of $\mathcal{J}_{2,i,h}$ (`eq:tangent_grid`,
Algorithm 1 steps 1–3), consuming `macroFluxDivApprox`. -/
noncomputable def J2hGridApprox (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (i : Fin r) : ℝ :=
  let dFluxMApprox := macroFluxDivApprox G eMin eMax he K ρ E
  G.dx * ∑ p : Fin G.nx,
    (dFluxMApprox p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
      ρ p * discretePoisson G dFluxMApprox p *
        (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p))

/-- Function-level definitional formula for `J2hGridApprox`. -/
theorem J2hGridApprox_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) :
    J2hGridApprox G Φ eMin eMax he K ρ E = fun i : Fin r ↦
      let dFluxMApprox := macroFluxDivApprox G eMin eMax he K ρ E
      G.dx * ∑ p : Fin G.nx,
        (dFluxMApprox p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
          ρ p * discretePoisson G dFluxMApprox p *
            (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)) := rfl

/-- Pointwise evaluation formula for `J2hGridApprox`. -/
@[simp, grind =]
theorem J2hGridApprox_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (i : Fin r) :
    J2hGridApprox G Φ eMin eMax he K ρ E i =
      let dFluxMApprox := macroFluxDivApprox G eMin eMax he K ρ E
      G.dx * ∑ p : Fin G.nx,
        (dFluxMApprox p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
          ρ p * discretePoisson G dFluxMApprox p *
            (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)) := rfl

/-- Chebyshev-evaluated online approximation of $\mathcal{J}_{3,i,h}$ (`eq:micro_tangent_grid`,
Algorithm 1 steps 2–3). -/
noncomputable def J3hGridApprox (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ) (i : Fin r) : ℝ :=
  let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
  G.dx * ∑ p : Fin G.nx,
    (dFluxG p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
      ρ p * discretePoisson G dFluxG p *
        (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p))

/-- Function-level definitional formula for `J3hGridApprox`. -/
theorem J3hGridApprox_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ) :
    J3hGridApprox G Φ eMin eMax he K ρ E a = fun i : Fin r ↦
      let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
      G.dx * ∑ p : Fin G.nx,
        (dFluxG p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
          ρ p * discretePoisson G dFluxG p *
            (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)) := rfl

/-- Pointwise evaluation formula for `J3hGridApprox`. -/
@[simp, grind =]
theorem J3hGridApprox_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ) (i : Fin r) :
    J3hGridApprox G Φ eMin eMax he K ρ E a i =
      let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
      G.dx * ∑ p : Fin G.nx,
        (dFluxG p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
          ρ p * discretePoisson G dFluxG p *
            (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)) := rfl

private lemma finEquiv_symm_eq {n : ℕ} [NeZero n] (j : ZMod n) :
    (ZMod.finEquiv n).symm j = ⟨j.val, ZMod.val_lt j⟩ := by
  cases n with | zero => exact absurd rfl (NeZero.ne 0) | succ n => rfl

private lemma one_le_abs_centeredWaveNumber {nx : ℕ} [NeZero nx] {k : ZMod nx}
    (hk : centeredWaveNumber nx k ≠ 0) :
    1 ≤ |centeredWaveNumber nx k| := by
  rw [centeredWaveNumber_apply] at hk ⊢
  split_ifs at hk ⊢ with h0 hlt
  · exact absurd rfl hk
  · have hkpos : 1 ≤ k.val := by
      by_contra hlt1
      exact h0 (Or.inl (by omega))
    exact (show (1 : ℝ) ≤ (k.val : ℝ) by exact_mod_cast hkpos).trans (le_abs_self _)
  · have hklt : k.val < nx := ZMod.val_lt k
    have hkne : 2 * k.val ≠ nx := fun h ↦ h0 (Or.inr h)
    have hsub : 1 ≤ nx - k.val := by omega
    have hcast : (1 : ℝ) ≤ (nx : ℝ) - (k.val : ℝ) := by
      rw [← Nat.cast_sub hklt.le]; exact_mod_cast hsub
    exact (show (1 : ℝ) ≤ -((k.val : ℝ) - (nx : ℝ)) by linarith).trans (neg_le_abs _)

private lemma norm_discretePoissonMult_le (G : PhaseSpaceGrid) (k : ZMod G.nx) :
    ‖discretePoissonMult G k‖ ≤ (G.xmax - G.xmin) / (2 * Real.pi) := by
  rw [discretePoissonMult_apply]
  by_cases hc : centeredWaveNumber G.nx k = 0
  · simp only [hc, mul_zero, Complex.ofReal_zero, div_zero, norm_zero]
    exact div_nonneg (sub_pos.mpr G.hxmin_lt).le (by positivity)
  · have h1 : 1 ≤ |centeredWaveNumber G.nx k| := one_le_abs_centeredWaveNumber hc
    have hlen : 0 < G.xmax - G.xmin := sub_pos.mpr G.hxmin_lt
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlen,
      abs_mul, abs_of_pos hpi, ← div_div]
    exact div_le_self (div_nonneg hlen.le hpi.le) h1

private lemma norm_discretePoissonMult_mul_one_sub_stdAddChar_le (G : PhaseSpaceGrid)
    (k : ZMod G.nx) :
    ‖discretePoissonMult G k * (1 - ZMod.stdAddChar (-k))‖ ≤ G.dx := by
  by_cases hc : centeredWaveNumber G.nx k = 0
  · rw [discretePoissonMult_apply, hc]; simp [G.dx_pos.le]
  · have h0 : ¬(k.val = 0 ∨ 2 * k.val = G.nx) := fun h ↦ by
      apply hc; rw [centeredWaveNumber_apply]; simp only [h, ↓reduceIte]
    let m : ℤ := if 2 * k.val < G.nx then (k.val : ℤ) else (k.val : ℤ) - (G.nx : ℤ)
    have hm_real : (m : ℝ) = centeredWaveNumber G.nx k := by
      rw [centeredWaveNumber_apply]; simp only [h0, ↓reduceIte]; dsimp only [m]
      split_ifs <;> push_cast <;> rfl
    have hm_zmod : (m : ZMod G.nx) = k := by dsimp only [m]; split_ifs <;> simp
    have hmc : (m : ℂ) = (centeredWaveNumber G.nx k : ℂ) := by exact_mod_cast hm_real
    have hchar : ZMod.stdAddChar (-k) = Complex.exp
        (Complex.I * ((-(2 * Real.pi * centeredWaveNumber G.nx k / G.nx) : ℝ) : ℂ)) := by
      rw [show -k = ((-m : ℤ) : ZMod G.nx) by rw [← hm_zmod, Int.cast_neg], ZMod.stdAddChar_coe]
      congr 1; push_cast; rw [hmc]; ring
    have hnx_abs : |(G.nx : ℝ)| = G.nx := abs_of_pos (Nat.cast_pos.mpr G.hnx_pos)
    have hdiff_le : ‖1 - ZMod.stdAddChar (-k)‖ ≤
        2 * Real.pi * |centeredWaveNumber G.nx k| / (G.nx : ℝ) := by
      rw [← norm_neg, neg_sub, hchar]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), hnx_abs]
    have hmult_norm : ‖discretePoissonMult G k‖ =
        (G.xmax - G.xmin) / (2 * Real.pi * |centeredWaveNumber G.nx k|) := by
      rw [discretePoissonMult_apply, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr G.hxmin_lt), abs_mul, abs_of_pos (by positivity)]
    have hmult_nn : 0 ≤ (G.xmax - G.xmin) / (2 * Real.pi * |centeredWaveNumber G.nx k|) :=
      div_nonneg (sub_pos.mpr G.hxmin_lt).le (mul_nonneg (by positivity) (abs_nonneg _))
    rw [norm_mul, hmult_norm]
    calc ((G.xmax - G.xmin) / (2 * Real.pi * |centeredWaveNumber G.nx k|)) *
          ‖1 - ZMod.stdAddChar (-k)‖
        ≤ ((G.xmax - G.xmin) / (2 * Real.pi * |centeredWaveNumber G.nx k|)) *
            (2 * Real.pi * |centeredWaveNumber G.nx k| / (G.nx : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_le hmult_nn
      _ = G.dx := by
          have hc_abs : |centeredWaveNumber G.nx k| ≠ 0 := abs_ne_zero.mpr hc
          have hnx_ne : (G.nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.hnx_pos.ne'
          rw [PhaseSpaceGrid.dx_def]; field_simp [hc_abs, hnx_ne, Real.pi_ne_zero]

private lemma xNorm_discretePoisson_le_of_mult_bound (G : PhaseSpaceGrid)
    (y F : Fin G.nx → ℝ) (g : ZMod G.nx → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hspec : ∀ k : ZMod G.nx,
      discretePoissonMult G k *
          ZMod.dft (fun j : ZMod G.nx ↦ (y ⟨j.val, ZMod.val_lt j⟩ : ℂ)) k =
        g k)
    (hbound : ∀ k : ZMod G.nx,
      ‖g k‖ ≤ C * ‖ZMod.dft (fun j : ZMod G.nx ↦ (F ⟨j.val, ZMod.val_lt j⟩ : ℂ)) k‖) :
    xNorm G (discretePoisson G y) ≤ C * xNorm G F := by
  let fF : ZMod G.nx → ℂ := fun j ↦ (F ⟨j.val, ZMod.val_lt j⟩ : ℂ)
  have hre_le : ∀ p : Fin G.nx,
      (discretePoisson G y p) ^ 2 ≤
        ‖discretePoissonAux G y (ZMod.finEquiv G.nx p)‖ ^ 2 := fun p ↦ by
    rw [discretePoisson_apply, ← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (discretePoissonAux G y (ZMod.finEquiv G.nx p)).re,
      Complex.abs_re_le_norm (discretePoissonAux G y (ZMod.finEquiv G.nx p))])
      (Complex.abs_re_le_norm _)
  have h1 : ∑ p : Fin G.nx, (discretePoisson G y p) ^ 2 ≤
      ∑ j : ZMod G.nx, ‖discretePoissonAux G y j‖ ^ 2 :=
    (Finset.sum_le_sum fun p _ ↦ hre_le p).trans_eq
      (Fintype.sum_equiv (ZMod.finEquiv G.nx).toEquiv _ _ fun _ ↦ rfl)
  have h2 : ∑ j : ZMod G.nx, ‖discretePoissonAux G y j‖ ^ 2 =
      (G.nx : ℝ)⁻¹ * ∑ k : ZMod G.nx, ‖g k‖ ^ 2 := by
    have haux : discretePoissonAux G y = 𝓕⁻ g := by
      rw [discretePoissonAux_def]; congr 1; ext k; exact hspec k
    rw [haux, ZMod.sum_norm_invDFT_sq_eq]
  have h3 : (G.nx : ℝ)⁻¹ * ∑ k : ZMod G.nx, ‖g k‖ ^ 2 ≤
      C ^ 2 * ((G.nx : ℝ)⁻¹ * ∑ k : ZMod G.nx, ‖ZMod.dft fF k‖ ^ 2) := by
    rw [← mul_assoc, mul_comm (C ^ 2) (G.nx : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_pow]
    exact sq_le_sq' (by linarith [norm_nonneg (g k), hbound k]) (hbound k)
  have h4 : (G.nx : ℝ)⁻¹ * ∑ k : ZMod G.nx, ‖ZMod.dft fF k‖ ^ 2 =
      ∑ p : Fin G.nx, (F p) ^ 2 := by
    have hnx_ne : (G.nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.hnx_pos.ne'
    rw [ZMod.sum_norm_dft_sq_eq, ← mul_assoc, inv_mul_cancel₀ hnx_ne, one_mul]
    refine Fintype.sum_equiv (ZMod.finEquiv G.nx).symm.toEquiv _ _ fun j ↦ ?_
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, fF, finEquiv_symm_eq,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h4] at h3
  have hsq : ∑ p : Fin G.nx, (discretePoisson G y p) ^ 2 ≤ C ^ 2 * ∑ p : Fin G.nx, (F p) ^ 2 :=
    h1.trans (h2.le.trans h3)
  rw [xNorm_apply, xNorm_apply]
  have hmul : G.dx * dotProduct (discretePoisson G y) (discretePoisson G y) ≤
      C ^ 2 * (G.dx * dotProduct F F) := by
    simp only [dotProduct, ← sq]
    rw [← mul_assoc, mul_comm (C ^ 2) G.dx, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq G.dx_pos.le
  refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

/-- Stability of `discretePoisson` in the discrete spatial norm `xNorm`:
$\|\mathcal{P} \mathbf{q}\|_{\Delta x} \le \frac{x_{\max} - x_{\min}}{2\pi}
\|\mathbf{q}\|_{\Delta x}$. -/
theorem xNorm_discretePoisson_le (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) :
    xNorm G (discretePoisson G q) ≤ ((G.xmax - G.xmin) / (2 * Real.pi)) * xNorm G q :=
  xNorm_discretePoisson_le_of_mult_bound G q q _ ((G.xmax - G.xmin) / (2 * Real.pi))
    (div_nonneg (sub_pos.mpr G.hxmin_lt).le (by positivity)) (fun _ ↦ rfl) fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_discretePoissonMult_le G k) (norm_nonneg _)

/-- Sharp $\Delta x$-independent stability of `discretePoisson` composed with the periodic
backward difference $(F_p - F_{p-1}) / \Delta x$:
$\|\mathcal{P}(D_- \mathbf{F})\|_{\Delta x} \le \|\mathbf{F}\|_{\Delta x}$. -/
theorem xNorm_discretePoisson_diff_le (G : PhaseSpaceGrid) (F : Fin G.nx → ℝ) :
    xNorm G (discretePoisson G (fun p ↦ (F p - F (p - 1)) / G.dx)) ≤ xNorm G F := by
  let y : Fin G.nx → ℝ := fun p ↦ (F p - F (p - 1)) / G.dx
  let fF : ZMod G.nx → ℂ := fun j ↦ (F ⟨j.val, ZMod.val_lt j⟩ : ℂ)
  let fy : ZMod G.nx → ℂ := fun j ↦ (y ⟨j.val, ZMod.val_lt j⟩ : ℂ)
  have hfy : fy = (G.dx : ℂ)⁻¹ • (fF - ZMod.cyclicTranslate 1 fF) := by
    ext j
    have hj1 : ⟨(j - 1 : ZMod G.nx).val, ZMod.val_lt (j - 1)⟩ =
        (⟨j.val, ZMod.val_lt j⟩ : Fin G.nx) - 1 := by
      rw [← finEquiv_symm_eq, ← finEquiv_symm_eq, map_sub, map_one]
    simp only [fy, y, fF, Pi.smul_apply, Pi.sub_apply, ZMod.cyclicTranslate_apply, hj1,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub]
    ring
  have hspec : ∀ k : ZMod G.nx, discretePoissonMult G k * ZMod.dft fy k =
      ((G.dx : ℂ)⁻¹ * (discretePoissonMult G k * (1 - ZMod.stdAddChar (-k)))) *
        ZMod.dft fF k := fun k ↦ by
    rw [hfy, map_smul, Pi.smul_apply, map_sub, Pi.sub_apply, ZMod.dft_cyclicTranslate, one_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  simpa only [one_mul] using xNorm_discretePoisson_le_of_mult_bound G y F
    (fun k ↦ ((G.dx : ℂ)⁻¹ * (discretePoissonMult G k * (1 - ZMod.stdAddChar (-k)))) *
      ZMod.dft fF k)
    1 zero_le_one hspec fun k ↦ by
      rw [one_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos G.dx_pos]
      have hle : G.dx⁻¹ * ‖discretePoissonMult G k * (1 - ZMod.stdAddChar (-k))‖ ≤ 1 := by
        rw [inv_mul_le_one₀ G.dx_pos]
        exact norm_discretePoissonMult_mul_one_sub_stdAddChar_le G k
      exact mul_le_of_le_one_left (norm_nonneg _) hle

/-- Pointwise bound on `discretePoisson` in terms of the $\ell^1$ sum of the source:
$|\mathcal{P}(\mathbf{q})_p| \le \frac{x_{\max} - x_{\min}}{2\pi} \sum_{p'} |q_{p'}|$. -/
theorem abs_discretePoisson_le (G : PhaseSpaceGrid) (q : Fin G.nx → ℝ) (p : Fin G.nx) :
    |discretePoisson G q p| ≤ ((G.xmax - G.xmin) / (2 * Real.pi)) * ∑ p' : Fin G.nx, |q p'| := by
  have hC : 0 ≤ (G.xmax - G.xmin) / (2 * Real.pi) :=
    div_nonneg (sub_pos.mpr G.hxmin_lt).le (by positivity)
  have hnorm := xNorm_discretePoisson_le G q
  rw [xNorm_apply, xNorm_apply] at hnorm
  have hdx_pos : 0 < Real.sqrt G.dx := Real.sqrt_pos.mpr G.dx_pos
  have hsq_le : Real.sqrt (∑ p' : Fin G.nx, (discretePoisson G q p') ^ 2) ≤
      ((G.xmax - G.xmin) / (2 * Real.pi)) * Real.sqrt (∑ p' : Fin G.nx, (q p') ^ 2) := by
    have hnorm' : Real.sqrt G.dx * Real.sqrt (∑ p' : Fin G.nx, (discretePoisson G q p') ^ 2) ≤
        Real.sqrt G.dx *
          (((G.xmax - G.xmin) / (2 * Real.pi)) * Real.sqrt (∑ p' : Fin G.nx, (q p') ^ 2)) := by
      simp only [dotProduct, ← sq] at hnorm
      rw [Real.sqrt_mul G.dx_pos.le, Real.sqrt_mul G.dx_pos.le] at hnorm; linarith
    exact le_of_mul_le_mul_left hnorm' hdx_pos
  have hpt : |discretePoisson G q p| ≤
      Real.sqrt (∑ p' : Fin G.nx, (discretePoisson G q p') ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p))
  have hl1 : Real.sqrt (∑ p' : Fin G.nx, (q p') ^ 2) ≤ ∑ p' : Fin G.nx, |q p'| := by
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    rw [show ∑ p' : Fin G.nx, (q p') ^ 2 = ∑ p' : Fin G.nx, |q p'| ^ 2 from
      Finset.sum_congr rfl fun p' _ ↦ (sq_abs (q p')).symm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
  exact hpt.trans (hsq_le.trans (mul_le_mul_of_nonneg_left hl1 hC))

/-- Uniform pointwise bound on `H2Grid G Φ i p E` for all `E : ℝ`. -/
theorem abs_H2Grid_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) :
    |H2Grid G Φ i p E| ≤ (G.dv / Real.sqrt (2 * Real.pi)) * ∑ q : Fin G.nv, |Φ (p, q) i| := by
  rw [H2Grid_apply, abs_mul, abs_dv_div_sqrt_two_pi]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos G.dv_pos (Real.sqrt_pos.mpr (by positivity))).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (G.vNode q - E)]))

/-- Uniform pointwise bound on `dEH2Grid G Φ i p E` for all `E : ℝ`. -/
theorem abs_dEH2Grid_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r) (p : Fin G.nx) (E : ℝ) :
    |dEH2Grid G Φ i p E| ≤ (G.dv / Real.sqrt (2 * Real.pi)) * ∑ q : Fin G.nv, |Φ (p, q) i| := by
  rw [dEH2Grid_apply, abs_mul, abs_dv_div_sqrt_two_pi]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos G.dv_pos (Real.sqrt_pos.mpr (by positivity))).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hu : |G.vNode q - E| * Real.exp (-((G.vNode q - E) ^ 2) / 2) ≤ 1 := by
    have h1 : |G.vNode q - E| ≤ 1 + (G.vNode q - E) ^ 2 / 2 := by
      nlinarith [sq_nonneg (1 - |G.vNode q - E|), sq_abs (G.vNode q - E)]
    rw [show Real.exp (-((G.vNode q - E) ^ 2) / 2) = (Real.exp ((G.vNode q - E) ^ 2 / 2))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1.trans (by linarith [Real.add_one_le_exp ((G.vNode q - E) ^ 2 / 2)])
  exact mul_le_of_le_one_right (abs_nonneg _) hu

private lemma abs_dx_sum_mul_le (G : PhaseSpaceGrid) (c d : Fin G.nx → ℝ) {err : ℝ}
    (herr : ∀ p : Fin G.nx, |d p| ≤ err) :
    |G.dx * ∑ p : Fin G.nx, c p * d p| ≤ (G.dx * ∑ p : Fin G.nx, |c p|) * err := by
  rw [abs_mul, abs_of_pos G.dx_pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) G.dx_pos.le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (herr p) (abs_nonneg _)

/-- Surrogate assembly error bound for `kfvsFluxApprox` in terms of uniform field-map errors on
`Set.Icc eMin eMax`. -/
theorem abs_kfvsFluxApprox_sub_le (G : PhaseSpaceGrid) {eMin eMax : ℝ} (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax)
    {errPlus errMinus : ℝ}
    (hPlus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤ errPlus)
    (hMinus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤ errMinus)
    (p : Fin G.nx) :
    |kfvsFluxApprox G eMin eMax he K ρ E p - kfvsFlux G (sampledMaxwellian G ρ E) p| ≤
      |ρ p| * errPlus + |ρ (p + 1)| * errMinus := by
  rw [kfvsFluxApprox_apply, kfvsFlux_sampledMaxwellian_eq]
  rw [show (ρ p * (H0PlusApprox G eMin eMax he K).eval (E p) -
        ρ (p + 1) * (H0MinusApprox G eMin eMax he K).eval (E (p + 1))) -
      (ρ p * H0Plus G (E p) - ρ (p + 1) * H0Minus G (E (p + 1))) =
      ρ p * ((H0PlusApprox G eMin eMax he K).eval (E p) - H0Plus G (E p)) -
        ρ (p + 1) * ((H0MinusApprox G eMin eMax he K).eval (E (p + 1)) -
          H0Minus G (E (p + 1))) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hPlus (E p) (hE p)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hMinus (E (p + 1)) (hE (p + 1))) (abs_nonneg _))

/-- Surrogate assembly error bound for `macroFluxDivApprox` in terms of uniform field-map
errors on `Set.Icc eMin eMax`. -/
theorem abs_macroFluxDivApprox_sub_le (G : PhaseSpaceGrid) {eMin eMax : ℝ} (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax)
    {errPlus errMinus : ℝ}
    (hPlus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤ errPlus)
    (hMinus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤ errMinus)
    (p : Fin G.nx) :
    |macroFluxDivApprox G eMin eMax he K ρ E p -
        velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E) p| ≤
      ((|ρ p| + |ρ (p - 1)|) * errPlus + (|ρ (p + 1)| + |ρ p|) * errMinus) / G.dx := by
  rw [macroFluxDivApprox_apply, velMoment_upwindMatrix_eq_kfvsFlux_diff, ← sub_div, abs_div,
    abs_of_pos G.dx_pos]
  refine div_le_div_of_nonneg_right ?_ G.dx_pos.le
  have h1 := abs_kfvsFluxApprox_sub_le G he K ρ E hE hPlus hMinus p
  have h2 := abs_kfvsFluxApprox_sub_le G he K ρ E hE hPlus hMinus (p - 1)
  rw [sub_add_cancel] at h2
  rw [show (kfvsFluxApprox G eMin eMax he K ρ E p -
        kfvsFluxApprox G eMin eMax he K ρ E (p - 1)) -
      (kfvsFlux G (sampledMaxwellian G ρ E) p - kfvsFlux G (sampledMaxwellian G ρ E) (p - 1)) =
      (kfvsFluxApprox G eMin eMax he K ρ E p - kfvsFlux G (sampledMaxwellian G ρ E) p) -
        (kfvsFluxApprox G eMin eMax he K ρ E (p - 1) -
          kfvsFlux G (sampledMaxwellian G ρ E) (p - 1)) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Surrogate assembly error bound for `J1hGridApprox` in terms of uniform field-map errors on
`Set.Icc eMin eMax`. -/
theorem abs_J1hGridApprox_sub_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {eMin eMax : ℝ} (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (i : Fin r) (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax)
    {err1 : ℝ}
    (h1 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(H1GridApprox G Φ i p eMin eMax he K).eval e - H1Grid G Φ i p e| ≤ err1) :
    |J1hGridApprox G Φ eMin eMax he K ρ E i - J1hGrid G Φ ρ E i| ≤
      (G.dx * ∑ p : Fin G.nx, |ρ p|) * err1 := by
  rw [J1hGridApprox_apply, J1hGrid_eq_sum_H1Grid, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact abs_dx_sum_mul_le G ρ
    (fun p ↦ (H1GridApprox G Φ i p eMin eMax he K).eval (E p) - H1Grid G Φ i p (E p))
    fun p ↦ h1 p (E p) (hE p)

/-- Surrogate assembly error bound for `J3hGridApprox` in terms of uniform field-map errors on
`Set.Icc eMin eMax`. -/
theorem abs_J3hGridApprox_sub_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {eMin eMax : ℝ} (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (a : Fin r → ℝ) (i : Fin r)
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) {err2 errdE2 : ℝ}
    (h2 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(H2GridApprox G Φ i p eMin eMax he K).eval e - H2Grid G Φ i p e| ≤ err2)
    (hdE2 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(dEH2GridApprox G Φ i p eMin eMax he K).eval e - dEH2Grid G Φ i p e| ≤ errdE2) :
    let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
    |J3hGridApprox G Φ eMin eMax he K ρ E a i - J3hGrid G Φ ρ E a i| ≤
      (G.dx * ∑ p : Fin G.nx, |dFluxG p|) * err2 +
        (G.dx * ∑ p : Fin G.nx, |ρ p * discretePoisson G dFluxG p|) * errdE2 := by
  intro dFluxG
  rw [J3hGridApprox_apply, J3hGrid_eq_sum_H2Grid, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsplit :
      G.dx * ∑ p : Fin G.nx,
          ((dFluxG p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
              ρ p * discretePoisson G dFluxG p *
                (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)) -
            (dFluxG p * H2Grid G Φ i p (E p) +
              ρ p * discretePoisson G dFluxG p * dEH2Grid G Φ i p (E p))) =
        (G.dx * ∑ p : Fin G.nx,
            dFluxG p * ((H2GridApprox G Φ i p eMin eMax he K).eval (E p) - H2Grid G Φ i p (E p))) +
          (G.dx * ∑ p : Fin G.nx,
            (ρ p * discretePoisson G dFluxG p) *
              ((dEH2GridApprox G Φ i p eMin eMax he K).eval (E p) -
                dEH2Grid G Φ i p (E p))) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (G.dx * ·) (Finset.sum_congr rfl fun p _ ↦ by ring)
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_dx_sum_mul_le G dFluxG _ fun p ↦ h2 p (E p) (hE p))
    (abs_dx_sum_mul_le G (fun p ↦ ρ p * discretePoisson G dFluxG p) _ fun p ↦ hdE2 p (E p) (hE p)))

private lemma sum_abs_macroFluxDivApprox_sub_le (G : PhaseSpaceGrid) {eMin eMax : ℝ}
    (he : eMin < eMax) (K : ℕ) (ρ E : Fin G.nx → ℝ)
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) {errPlus errMinus : ℝ}
    (hPlus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤ errPlus)
    (hMinus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤ errMinus) :
    G.dx * ∑ p : Fin G.nx,
        |macroFluxDivApprox G eMin eMax he K ρ E p -
          velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E) p| ≤
      2 * (∑ p : Fin G.nx, |ρ p|) * (errPlus + errMinus) := by
  calc G.dx * ∑ p : Fin G.nx,
        |macroFluxDivApprox G eMin eMax he K ρ E p -
          velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E) p|
      ≤ G.dx * ∑ p : Fin G.nx,
          (((|ρ p| + |ρ (p - 1)|) * errPlus + (|ρ (p + 1)| + |ρ p|) * errMinus) / G.dx) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p _ ↦ abs_macroFluxDivApprox_sub_le G he K ρ E hE hPlus hMinus p)
          G.dx_pos.le
    _ = ∑ p : Fin G.nx,
          ((|ρ p| + |ρ (p - 1)|) * errPlus + (|ρ (p + 1)| + |ρ p|) * errMinus) := by
        rw [← Finset.sum_div, mul_div_cancel₀ _ G.dx_ne_zero]
    _ = 2 * (∑ p : Fin G.nx, |ρ p|) * (errPlus + errMinus) := by
        have hsub : ∑ p : Fin G.nx, |ρ (p - 1)| = ∑ p : Fin G.nx, |ρ p| :=
          Fintype.sum_equiv (Equiv.subRight (1 : Fin G.nx)) _ _ fun _ ↦ rfl
        have hadd : ∑ p : Fin G.nx, |ρ (p + 1)| = ∑ p : Fin G.nx, |ρ p| :=
          Fintype.sum_equiv (Equiv.addRight (1 : Fin G.nx)) _ _ fun _ ↦ rfl
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsub, hadd]; ring

private lemma xNorm_kfvsFluxApprox_sub_le (G : PhaseSpaceGrid) {eMin eMax : ℝ} (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax)
    {errPlus errMinus : ℝ}
    (hPlus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤ errPlus)
    (hMinus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤ errMinus) :
    xNorm G (fun p ↦ kfvsFluxApprox G eMin eMax he K ρ E p -
        kfvsFlux G (sampledMaxwellian G ρ E) p) ≤
      (errPlus + errMinus) * xNorm G ρ := by
  have herrPlus_nn : 0 ≤ errPlus := (abs_nonneg _).trans (hPlus eMin ⟨le_rfl, he.le⟩)
  have herrMinus_nn : 0 ≤ errMinus := (abs_nonneg _).trans (hMinus eMin ⟨le_rfl, he.le⟩)
  let u₁ : Fin G.nx → ℝ := fun p ↦ errPlus * |ρ p|
  let u₂ : Fin G.nx → ℝ := fun p ↦ errMinus * |ρ (p + 1)|
  have hle_sum : xNorm G (fun p ↦ kfvsFluxApprox G eMin eMax he K ρ E p -
      kfvsFlux G (sampledMaxwellian G ρ E) p) ≤ xNorm G (u₁ + u₂) := by
    rw [xNorm_apply, xNorm_apply]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ G.dx_pos.le)
    simp only [dotProduct, ← sq, Pi.add_apply]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← sq_abs (_ - _)]
    have hpt : |kfvsFluxApprox G eMin eMax he K ρ E p - kfvsFlux G (sampledMaxwellian G ρ E) p| ≤
        u₁ p + u₂ p := by
      simpa only [u₁, u₂, mul_comm errPlus, mul_comm errMinus] using
        abs_kfvsFluxApprox_sub_le G he K ρ E hE hPlus hMinus p
    exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
  have htri : xNorm G (u₁ + u₂) ≤ xNorm G u₁ + xNorm G u₂ := by
    rw [xNorm_eq_qNorm, xNorm_eq_qNorm, xNorm_eq_qNorm]
    exact Matrix.qNorm_add_le (xWeightMatrix_posDef G).posSemidef u₁ u₂
  have hu₁ : xNorm G u₁ = errPlus * xNorm G ρ := by
    rw [xNorm_apply, xNorm_apply]
    have hsq : G.dx * dotProduct u₁ u₁ = errPlus ^ 2 * (G.dx * dotProduct ρ ρ) := by
      simp only [dotProduct, u₁, ← sq]
      simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq herrPlus_nn]
  have hu₂ : xNorm G u₂ = errMinus * xNorm G ρ := by
    rw [xNorm_apply, xNorm_apply]
    have hsq : G.dx * dotProduct u₂ u₂ = errMinus ^ 2 * (G.dx * dotProduct ρ ρ) := by
      simp only [dotProduct, u₂, ← sq]
      simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]
      rw [Fintype.sum_equiv (Equiv.addRight (1 : Fin G.nx))
        (fun p ↦ ρ (p + 1) ^ 2) (fun p ↦ ρ p ^ 2) fun _ ↦ rfl]
      ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq herrMinus_nn]
  calc xNorm G _ ≤ xNorm G (u₁ + u₂) := hle_sum
    _ ≤ xNorm G u₁ + xNorm G u₂ := htri
    _ = (errPlus + errMinus) * xNorm G ρ := by rw [hu₁, hu₂]; ring

/-- Surrogate assembly error bound for `J2hGridApprox` in terms of uniform field-map errors on
`Set.Icc eMin eMax`. Uses `xNorm_discretePoisson_diff_le` to keep the Poisson coupling term
independent of $1 / \Delta x$. -/
theorem abs_J2hGridApprox_sub_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {eMin eMax : ℝ} (he : eMin < eMax)
    (K : ℕ) (ρ E : Fin G.nx → ℝ) (i : Fin r) (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax)
    {errPlus errMinus err2 errdE2 : ℝ}
    (hPlus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤ errPlus)
    (hMinus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤ errMinus)
    (h2 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(H2GridApprox G Φ i p eMin eMax he K).eval e - H2Grid G Φ i p e| ≤ err2)
    (hdE2 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(dEH2GridApprox G Φ i p eMin eMax he K).eval e - dEH2Grid G Φ i p e| ≤ errdE2) :
    let dFluxM := velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E)
    let mΦ := (G.dv / Real.sqrt (2 * Real.pi)) *
      Finset.univ.sup' ⟨⟨0, G.hnx_pos⟩, Finset.mem_univ _⟩ (fun p ↦ ∑ q : Fin G.nv, |Φ (p, q) i|)
    |J2hGridApprox G Φ eMin eMax he K ρ E i - J2hGrid G Φ ρ E i| ≤
      (G.dx * ∑ p : Fin G.nx, |dFluxM p|) * err2 +
        (G.dx * ∑ p : Fin G.nx, |ρ p * discretePoisson G dFluxM p|) * errdE2 +
        (2 * (∑ p : Fin G.nx, |ρ p|) * (mΦ + err2) +
          xNorm G ρ ^ 2 * (mΦ + errdE2)) * (errPlus + errMinus) := by
  intro dFluxM mΦ
  let dFluxMApprox := macroFluxDivApprox G eMin eMax he K ρ E
  let δF : Fin G.nx → ℝ := fun p ↦
    kfvsFluxApprox G eMin eMax he K ρ E p - kfvsFlux G (sampledMaxwellian G ρ E) p
  let δFlux : Fin G.nx → ℝ := fun p ↦ dFluxMApprox p - dFluxM p
  have hδFlux_eq : δFlux = fun p ↦ (δF p - δF (p - 1)) / G.dx := by
    ext p; simp only [δFlux, dFluxMApprox, macroFluxDivApprox_apply, dFluxM,
      velMoment_upwindMatrix_eq_kfvsFlux_diff, δF]; ring
  have hP_sub : discretePoisson G dFluxMApprox - discretePoisson G dFluxM =
      discretePoisson G δFlux := by rw [← map_sub]; rfl
  have hmΦ_h2 : ∀ p : Fin G.nx, |H2Grid G Φ i p (E p)| ≤ mΦ := fun p ↦
    (abs_H2Grid_le G Φ i p (E p)).trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun p' ↦ ∑ q : Fin G.nv, |Φ (p', q) i|) (Finset.mem_univ p))
      (div_pos G.dv_pos (Real.sqrt_pos.mpr (by positivity))).le)
  have hmΦ_dE2 : ∀ p : Fin G.nx, |dEH2Grid G Φ i p (E p)| ≤ mΦ := fun p ↦
    (abs_dEH2Grid_le G Φ i p (E p)).trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun p' ↦ ∑ q : Fin G.nv, |Φ (p', q) i|) (Finset.mem_univ p))
      (div_pos G.dv_pos (Real.sqrt_pos.mpr (by positivity))).le)
  have herr2_nn : 0 ≤ err2 := (abs_nonneg _).trans (h2 ⟨0, G.hnx_pos⟩ eMin ⟨le_rfl, he.le⟩)
  have herrdE2_nn : 0 ≤ errdE2 := (abs_nonneg _).trans (hdE2 ⟨0, G.hnx_pos⟩ eMin ⟨le_rfl, he.le⟩)
  have hmΦ_nn : 0 ≤ mΦ := (abs_nonneg _).trans (hmΦ_h2 ⟨0, G.hnx_pos⟩)
  have hδFlux_sum := sum_abs_macroFluxDivApprox_sub_le G he K ρ E hE hPlus hMinus
  have hP_xNorm : xNorm G (discretePoisson G δFlux) ≤ (errPlus + errMinus) * xNorm G ρ := by
    rw [hδFlux_eq]
    exact (xNorm_discretePoisson_diff_le G δF).trans
      (xNorm_kfvsFluxApprox_sub_le G he K ρ E hE hPlus hMinus)
  rw [J2hGridApprox_apply, J2hGrid_eq_sum_H2Grid, ← mul_sub, ← Finset.sum_sub_distrib]
  have hsplit :
      G.dx * ∑ p : Fin G.nx,
          ((dFluxMApprox p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p) +
              ρ p * discretePoisson G dFluxMApprox p *
                (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)) -
            (dFluxM p * H2Grid G Φ i p (E p) +
              ρ p * discretePoisson G dFluxM p * dEH2Grid G Φ i p (E p))) =
        (G.dx * ∑ p : Fin G.nx,
            dFluxM p * ((H2GridApprox G Φ i p eMin eMax he K).eval (E p) - H2Grid G Φ i p (E p))) +
          (G.dx * ∑ p : Fin G.nx,
            (ρ p * discretePoisson G dFluxM p) *
              ((dEH2GridApprox G Φ i p eMin eMax he K).eval (E p) - dEH2Grid G Φ i p (E p))) +
          (G.dx * ∑ p : Fin G.nx,
            δFlux p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p)) +
          (G.dx * ∑ p : Fin G.nx,
            ρ p * discretePoisson G δFlux p *
              (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)) := by
    simp_rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (G.dx * ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
    have hdp : discretePoisson G dFluxMApprox p =
        discretePoisson G dFluxM p + discretePoisson G δFlux p := by
      have hsub := congrFun hP_sub p; rw [Pi.sub_apply] at hsub; linarith
    have hdm : dFluxMApprox p = dFluxM p + δFlux p := by dsimp only [δFlux]; ring
    rw [hdp, hdm]; ring
  rw [hsplit]
  have hA1 := abs_dx_sum_mul_le G dFluxM
    (fun p ↦ (H2GridApprox G Φ i p eMin eMax he K).eval (E p) - H2Grid G Φ i p (E p))
    fun p ↦ h2 p (E p) (hE p)
  have hA2 := abs_dx_sum_mul_le G (fun p ↦ ρ p * discretePoisson G dFluxM p)
    (fun p ↦ (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p) - dEH2Grid G Φ i p (E p))
    fun p ↦ hdE2 p (E p) (hE p)
  have hB1 :
      |G.dx * ∑ p : Fin G.nx, δFlux p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p)| ≤
        2 * (∑ p : Fin G.nx, |ρ p|) * (mΦ + err2) * (errPlus + errMinus) := by
    rw [abs_mul, abs_of_pos G.dx_pos]
    have hH2A : ∀ p : Fin G.nx, |(H2GridApprox G Φ i p eMin eMax he K).eval (E p)| ≤ mΦ + err2 :=
      fun p ↦ by
        rw [show (H2GridApprox G Φ i p eMin eMax he K).eval (E p) =
          ((H2GridApprox G Φ i p eMin eMax he K).eval (E p) - H2Grid G Φ i p (E p)) +
            H2Grid G Φ i p (E p) by ring]
        exact (abs_add_le _ _).trans (by linarith [h2 p (E p) (hE p), hmΦ_h2 p])
    calc G.dx * |∑ p : Fin G.nx, δFlux p * (H2GridApprox G Φ i p eMin eMax he K).eval (E p)|
        ≤ G.dx * ∑ p : Fin G.nx, |δFlux p| * (mΦ + err2) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hH2A p) (abs_nonneg _))) G.dx_pos.le
      _ = (G.dx * ∑ p : Fin G.nx, |δFlux p|) * (mΦ + err2) := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ (2 * (∑ p : Fin G.nx, |ρ p|) * (errPlus + errMinus)) * (mΦ + err2) :=
          mul_le_mul_of_nonneg_right hδFlux_sum (add_nonneg hmΦ_nn herr2_nn)
      _ = 2 * (∑ p : Fin G.nx, |ρ p|) * (mΦ + err2) * (errPlus + errMinus) := by ring
  have hB2 :
      |G.dx * ∑ p : Fin G.nx, ρ p * discretePoisson G δFlux p *
          (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)| ≤
        xNorm G ρ ^ 2 * (mΦ + errdE2) * (errPlus + errMinus) := by
    have hdEA : ∀ p : Fin G.nx,
        |(dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)| ≤ mΦ + errdE2 := fun p ↦ by
      rw [show (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p) =
        ((dEH2GridApprox G Φ i p eMin eMax he K).eval (E p) - dEH2Grid G Φ i p (E p)) +
          dEH2Grid G Φ i p (E p) by ring]
      exact (abs_add_le _ _).trans (by linarith [hdE2 p (E p) (hE p), hmΦ_dE2 p])
    let w : Fin G.nx → ℝ := fun p ↦ ρ p * (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p)
    have hqinner :
        G.dx * ∑ p : Fin G.nx, ρ p * discretePoisson G δFlux p *
            (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p) =
          Matrix.qInner (xWeightMatrix G) w (discretePoisson G δFlux) := by
      rw [Matrix.qInner_def, xWeightMatrix_def, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct]
      refine congrArg (G.dx * ·) (Finset.sum_congr rfl fun p _ ↦ ?_); dsimp only [w]; ring
    have hw_le : xNorm G w ≤ (mΦ + errdE2) * xNorm G ρ := by
      rw [xNorm_apply, xNorm_apply]
      have hsq : G.dx * dotProduct w w ≤ (mΦ + errdE2) ^ 2 * (G.dx * dotProduct ρ ρ) := by
        simp only [dotProduct, ← sq, w]
        rw [← mul_assoc, mul_comm ((mΦ + errdE2) ^ 2) G.dx, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ G.dx_pos.le
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [mul_pow, mul_comm ((mΦ + errdE2) ^ 2) _]
        exact mul_le_mul_of_nonneg_left
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdEA p) 2) (sq_nonneg _)
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (add_nonneg hmΦ_nn herrdE2_nn)]
    rw [hqinner]
    have hcs : |Matrix.qInner (xWeightMatrix G) w (discretePoisson G δFlux)| ≤
        xNorm G w * xNorm G (discretePoisson G δFlux) := by
      rw [xNorm_eq_qNorm, xNorm_eq_qNorm]
      exact Matrix.abs_qInner_le_qNorm_mul_qNorm (xWeightMatrix_posDef G).posSemidef _ _
    calc |Matrix.qInner (xWeightMatrix G) w (discretePoisson G δFlux)|
        ≤ xNorm G w * xNorm G (discretePoisson G δFlux) := hcs
      _ ≤ ((mΦ + errdE2) * xNorm G ρ) * ((errPlus + errMinus) * xNorm G ρ) :=
          mul_le_mul hw_le hP_xNorm (by rw [xNorm_eq_qNorm]; exact Matrix.qNorm_nonneg _ _)
            (mul_nonneg (add_nonneg hmΦ_nn herrdE2_nn)
              (by rw [xNorm_eq_qNorm]; exact Matrix.qNorm_nonneg _ _))
      _ = xNorm G ρ ^ 2 * (mΦ + errdE2) * (errPlus + errMinus) := by ring
  have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hA1 hA2)) hB1)) hB2)
  exact htot.trans_eq (by ring)

end OnlineAssembly

/-! ### 5. Concrete Witness -/

section Witnesses

private lemma paperTestGrid_H0Plus_pos : 0 < H0Plus paperTestGrid 0 := by
  let G := paperTestGrid
  have hnv_eq : G.nv = 128 := rfl
  have hdv_eq : G.dv = 3 / 16 := by
    rw [PhaseSpaceGrid.dv_def, show G.vmin = -12 from rfl, show G.vmax = 12 from rfl, hnv_eq]
    norm_num
  rw [H0Plus_apply]
  refine mul_pos (div_pos G.dv_pos (Real.sqrt_pos.mpr (by positivity))) ?_
  let qTop : Fin G.nv := ⟨127, by omega⟩
  have hvTop : G.vNode qTop = 381 / 32 := by
    rw [PhaseSpaceGrid.vNode_apply, hdv_eq, show G.vmin = -12 from rfl,
      show (qTop : ℕ) = 127 from rfl]
    norm_num
  have hterm_pos : 0 < vPos (G.vNode qTop) * Real.exp (-((G.vNode qTop - 0) ^ 2) / 2) := by
    rw [hvTop, vPos_apply, max_eq_left (by norm_num)]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (f := fun q : Fin G.nv ↦ vPos (G.vNode q) * Real.exp (-((G.vNode q - 0) ^ 2) / 2))
    (fun q _ ↦ mul_nonneg (vPos_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ qTop))

private lemma paperTestGrid_dEH2Grid_pos :
    0 < dEH2Grid paperTestGrid (Matrix.of (dipoleMode paperTestGrid))
      0 ⟨0, paperTestGrid.hnx_pos⟩ 0 := by
  let G := paperTestGrid
  let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ := Matrix.of (dipoleMode G)
  let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩
  change 0 < dEH2Grid G Φ 0 p0 0
  have hnv_eq : G.nv = 128 := rfl
  have hdv_eq : G.dv = 3 / 16 := by
    rw [PhaseSpaceGrid.dv_def, show G.vmin = -12 from rfl, show G.vmax = 12 from rfl, hnv_eq]
    norm_num
  rw [dEH2Grid_apply]
  refine mul_pos (div_pos G.dv_pos (Real.sqrt_pos.mpr (by positivity))) ?_
  let q0 : Fin G.nv := ⟨0, G.hnx_pos⟩
  let q1 : Fin G.nv := ⟨1, by omega⟩
  have hq01 : q0 ≠ q1 := fun h ↦ by have hv := congrArg Fin.val h; simp [q0, q1] at hv
  have hq1_mem : q1 ∈ Finset.univ.erase q0 := Finset.mem_erase.mpr ⟨hq01.symm, Finset.mem_univ _⟩
  have hzero : ∑ q ∈ (Finset.univ.erase q0).erase q1,
      Φ (p0, q) 0 * (G.vNode q - 0) * Real.exp (-((G.vNode q - 0) ^ 2) / 2) = 0 :=
    Finset.sum_eq_zero fun q hq ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
      have h0v : q.val ≠ 0 := fun h ↦ hq.2 (Fin.ext h)
      have h1v : q.val ≠ 1 := fun h ↦ hq.1 (Fin.ext h)
      simp [Φ, dipoleMode_apply, h0v, h1v]
  have hsum_eq : ∑ q : Fin G.nv,
        Φ (p0, q) 0 * (G.vNode q - 0) * Real.exp (-((G.vNode q - 0) ^ 2) / 2) =
      (Real.sqrt (2 * G.dx * G.dv))⁻¹ *
        (G.vNode q0 * Real.exp (-((G.vNode q0) ^ 2) / 2) -
          G.vNode q1 * Real.exp (-((G.vNode q1) ^ 2) / 2)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q0),
      ← Finset.add_sum_erase (Finset.univ.erase q0) _ hq1_mem, hzero, add_zero]
    have hp0 : p0.val = 0 := rfl
    rw [show Φ (p0, q0) 0 = (Real.sqrt (2 * G.dx * G.dv))⁻¹ by simp [Φ, dipoleMode_apply, hp0, q0],
      show Φ (p0, q1) 0 = -(Real.sqrt (2 * G.dx * G.dv))⁻¹ by simp [Φ, dipoleMode_apply, hp0, q1]]
    simp only [sub_zero]; ring
  have hv0 : G.vNode q0 = -(381 / 32) := by
    rw [PhaseSpaceGrid.vNode_apply, hdv_eq, show G.vmin = -12 from rfl, show (q0 : ℕ) = 0 from rfl]
    norm_num
  have hv1 : G.vNode q1 = -(375 / 32) := by
    rw [PhaseSpaceGrid.vNode_apply, hdv_eq, show G.vmin = -12 from rfl, show (q1 : ℕ) = 1 from rfl]
    norm_num
  have hdiff_pos : 0 < G.vNode q0 * Real.exp (-((G.vNode q0) ^ 2) / 2) -
      G.vNode q1 * Real.exp (-((G.vNode q1) ^ 2) / 2) := by
    rw [hv0, hv1]
    have hexp_ratio : Real.exp (-((-(375 / 32 : ℝ)) ^ 2) / 2) =
        Real.exp ((381 / 32 : ℝ) ^ 2 / 2 - (375 / 32 : ℝ) ^ 2 / 2) *
          Real.exp (-((-(381 / 32 : ℝ)) ^ 2) / 2) := by rw [← Real.exp_add]; congr 1; ring
    have hexp2 : (3 : ℝ) < Real.exp ((381 / 32 : ℝ) ^ 2 / 2 - (375 / 32 : ℝ) ^ 2 / 2) := by
      have h2 : (3 : ℝ) < Real.exp 2 := by
        linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      exact h2.trans_le (Real.exp_le_exp.mpr (by norm_num))
    have hexp0_pos : 0 < Real.exp (-((-(381 / 32 : ℝ)) ^ 2) / 2) := Real.exp_pos _
    rw [hexp_ratio]
    have hmul_ineq :
        (375 / 32 : ℝ) * Real.exp ((381 / 32 : ℝ) ^ 2 / 2 - (375 / 32 : ℝ) ^ 2 / 2) > 381 / 32 := by
      nlinarith
    nlinarith
  rw [hsum_eq]
  exact mul_pos (by positivity [G.dx_pos, G.dv_pos]) hdiff_pos

private lemma paperTestGrid_dipole_field_mem_Icc (p : Fin paperTestGrid.nx) :
    let G := paperTestGrid
    let ρ : Fin G.nx → ℝ := fun q ↦ if q.val = 0 then 2 else if q.val = 1 then 0 else 1
    let η : Fin G.nx → ℝ := fun _ ↦ 1
    discretePoisson G (ρ - η) p ∈ Set.Icc (-1 : ℝ) 1 := by
  let G := paperTestGrid
  let ρ : Fin G.nx → ℝ := fun q ↦ if q.val = 0 then 2 else if q.val = 1 then 0 else 1
  let η : Fin G.nx → ℝ := fun _ ↦ 1
  let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩
  have hnx_eq : G.nx = 128 := rfl
  let p1 : Fin G.nx := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := fun h ↦ by have hv := congrArg Fin.val h; simp [p0, p1] at hv
  have hp1_mem : p1 ∈ Finset.univ.erase p0 := Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ _⟩
  have hsum_src : ∑ p' : Fin G.nx, |(ρ - η) p'| = 2 := by
    have hzero : ∑ p' ∈ (Finset.univ.erase p0).erase p1, |(ρ - η) p'| = 0 :=
      Finset.sum_eq_zero fun p' hp' ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp'
        have h0v : p'.val ≠ 0 := fun h ↦ hp'.2 (Fin.ext h)
        have h1v : p'.val ≠ 1 := fun h ↦ hp'.1 (Fin.ext h)
        dsimp only [Pi.sub_apply, ρ, η]
        simp only [h0v, h1v, ↓reduceIte, sub_self, abs_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p0),
      ← Finset.add_sum_erase (Finset.univ.erase p0) _ hp1_mem, hzero, add_zero]
    rw [show |(ρ - η) p0| = 1 by dsimp only [Pi.sub_apply, ρ, η, p0]; norm_num,
      show |(ρ - η) p1| = 1 by dsimp only [Pi.sub_apply, ρ, η, p1]; norm_num]
    norm_num
  have hle := abs_discretePoisson_le G (ρ - η) p
  rw [hsum_src, show G.xmax = 1 from rfl, show G.xmin = 0 from rfl] at hle
  have hbd : ((1 - 0) / (2 * Real.pi)) * 2 ≤ 1 := by
    rw [sub_zero, one_div, mul_comm, ← div_eq_mul_inv,
      show (2 : ℝ) / (2 * Real.pi) = Real.pi⁻¹ by field_simp [Real.pi_pos.ne']]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  exact Set.mem_Icc.mpr (abs_le.mp (hle.trans hbd))

/-- Concrete non-vacuity and exactness witness on `paperTestGrid` ($[0, 1] \times [-12, 12]$,
$N_x = N_v = 128$) and `dipoleMode`:
- `H0Plus paperTestGrid 0 > 0` and
  `dEH2Grid paperTestGrid (Matrix.of (dipoleMode paperTestGrid)) 0 ⟨0, _⟩ 0 > 0`;
- for a mean-neutral density jump `ρ - η` and self-consistent field `E = discretePoisson G (ρ - η)`,
  `E p ∈ Set.Icc (-1) 1` everywhere on `Fin G.nx`;
- exact identities `velMoment_upwindMatrix_sampledMaxwellian_eq`, `J1hGrid_eq_sum_H1Grid`,
  `J2hGrid_eq_sum_H2Grid`, `J3hGrid_eq_sum_H2Grid`, and `J3hGrid_eq_sum_j_sum_H2Grid` hold;
- degree-`6` Chebyshev surrogate flux divergence conserves total mass identically
  (`sum_macroFluxDivApprox_eq_zero`);
- `H0PlusApprox` and `dEH2GridApprox` satisfy explicit $O(2^{-K})$ error bounds on
  `Set.Icc (-1) 1`. -/
theorem paperTestGrid_dipoleMode_fieldMap_witness (K : ℕ) :
    let G := paperTestGrid
    let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ := Matrix.of (dipoleMode G)
    let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩
    let ρ : Fin G.nx → ℝ := fun p ↦ if p.val = 0 then 2 else if p.val = 1 then 0 else 1
    let η : Fin G.nx → ℝ := fun _ ↦ 1
    let E : Fin G.nx → ℝ := discretePoisson G (ρ - η)
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let dFluxM := velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρ E)
    let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ a
    let he : (-1 : ℝ) < 1 := by norm_num
    0 < H0Plus G 0 ∧
      0 < dEH2Grid G Φ 0 p0 0 ∧
      (∀ p : Fin G.nx, E p ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ p : Fin G.nx, dFluxM p =
        (ρ p * H0Plus G (E p) - ρ (p + 1) * H0Minus G (E (p + 1)) -
          ρ (p - 1) * H0Plus G (E (p - 1)) + ρ p * H0Minus G (E p)) / G.dx) ∧
      J1hGrid G Φ ρ E 0 = G.dx * ∑ p : Fin G.nx, ρ p * H1Grid G Φ 0 p (E p) ∧
      J2hGrid G Φ ρ E 0 = G.dx * ∑ p : Fin G.nx,
        (dFluxM p * H2Grid G Φ 0 p (E p) +
          ρ p * discretePoisson G dFluxM p * dEH2Grid G Φ 0 p (E p)) ∧
      J3hGrid G Φ ρ E a 0 = G.dx * ∑ p : Fin G.nx,
        (dFluxG p * H2Grid G Φ 0 p (E p) +
          ρ p * discretePoisson G dFluxG p * dEH2Grid G Φ 0 p (E p)) ∧
      J3hGrid G Φ ρ E a 0 = ∑ j : Fin 1, a j * (G.dx * ∑ p : Fin G.nx,
        (velMomentMat G (upwindMatrix G * Φ) p j * H2Grid G Φ 0 p (E p) +
          ρ p * discretePoisson G (fun p' ↦ velMomentMat G (upwindMatrix G * Φ) p' j) p *
            dEH2Grid G Φ 0 p (E p))) ∧
      ∑ p : Fin G.nx, macroFluxDivApprox G (-1) 1 he 6 ρ E p = 0 ∧
      (∀ e ∈ Set.Icc (-1 : ℝ) 1,
        |(H0PlusApprox G (-1) 1 he K).eval e - H0Plus G e| ≤
          4 * ((G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vPos (G.vNode q)) *
            Real.exp (9 / 32)) * (2 : ℝ) ^ (-(K : ℤ))) ∧
      (∀ e ∈ Set.Icc (-1 : ℝ) 1,
        |(dEH2GridApprox G Φ 0 p0 (-1) 1 he K).eval e - dEH2Grid G Φ 0 p0 e| ≤
          4 * ((G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, |Φ (p0, q) 0|) *
            (7 / 4) * Real.exp (9 / 32)) * (2 : ℝ) ^ (-(K : ℤ))) := by
  let G := paperTestGrid
  let Φ : Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ := Matrix.of (dipoleMode G)
  let p0 : Fin G.nx := ⟨0, G.hnx_pos⟩
  let ρ : Fin G.nx → ℝ := fun p ↦ if p.val = 0 then 2 else if p.val = 1 then 0 else 1
  let η : Fin G.nx → ℝ := fun _ ↦ 1
  let E : Fin G.nx → ℝ := discretePoisson G (ρ - η)
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let he : (-1 : ℝ) < 1 := by norm_num
  have hsemi : Complex.bernsteinSemiMinor 2 = 3 / 4 := by
    rw [Complex.bernsteinSemiMinor_def]; norm_num
  have hH0_conv : ∀ e ∈ Set.Icc (-1 : ℝ) 1,
      |(H0PlusApprox G (-1) 1 he K).eval e - H0Plus G e| ≤
        4 * ((G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vPos (G.vNode q)) *
          Real.exp (9 / 32)) * (2 : ℝ) ^ (-(K : ℤ)) := fun e he_mem ↦ by
    have h := abs_eval_H0PlusApprox_sub_le G he (by norm_num : (1 : ℝ) < 2) K he_mem
    dsimp only at h; rw [hsemi] at h
    rw [show ((1 - (-1)) * (3 / 4 : ℝ)) ^ 2 / 8 = 9 / 32 by norm_num] at h
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using h
  have hdEH2_conv : ∀ e ∈ Set.Icc (-1 : ℝ) 1,
      |(dEH2GridApprox G Φ 0 p0 (-1) 1 he K).eval e - dEH2Grid G Φ 0 p0 e| ≤
        4 * ((G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, |Φ (p0, q) 0|) *
          (7 / 4) * Real.exp (9 / 32)) * (2 : ℝ) ^ (-(K : ℤ)) := fun e he_mem ↦ by
    have h := abs_eval_dEH2GridApprox_sub_le G Φ 0 p0 he (by norm_num : (1 : ℝ) < 2) K he_mem
    dsimp only at h; rw [hsemi] at h
    rw [show (1 : ℝ) + (1 - (-1)) / 2 * (3 / 4) = 7 / 4 by norm_num,
      show (((1 - (-1)) / 2 * (3 / 4 : ℝ)) ^ 2 / 2) = 9 / 32 by norm_num] at h
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using h
  exact ⟨paperTestGrid_H0Plus_pos, paperTestGrid_dEH2Grid_pos,
    paperTestGrid_dipole_field_mem_Icc,
    fun p ↦ velMoment_upwindMatrix_sampledMaxwellian_eq G ρ E p,
    J1hGrid_eq_sum_H1Grid G Φ ρ E 0,
    J2hGrid_eq_sum_H2Grid G Φ ρ E 0,
    J3hGrid_eq_sum_H2Grid G Φ ρ E a 0,
    J3hGrid_eq_sum_j_sum_H2Grid G Φ ρ E a 0,
    sum_macroFluxDivApprox_eq_zero G (-1) 1 he 6 ρ E,
    hH0_conv, hdEH2_conv⟩

end Witnesses

end Papers.arxiv_2610_25569
