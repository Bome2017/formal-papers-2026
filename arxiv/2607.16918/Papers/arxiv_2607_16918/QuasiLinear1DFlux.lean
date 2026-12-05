module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Pingyao Feng, Vadim A.
   Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko, "Novel Adaptive Methods for Hyperbolic
   Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes",
   arXiv:2607.16918, https://arxiv.org/abs/2607.16918v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16918.QuasiLinear1DBasic
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Quasi-Linear Three-Stage Scheme and Conservative Numerical-Flux Form

This module formalizes the three-stage Gottlieb–Shu–Osher quasi-linear (QL) odd-order schemes of
order $r = 2\ell - 1$ ($\ell \ge 1$) for 1-D hyperbolic conservation laws, their conservative
numerical-flux representation, discrete mass conservation, constant-state preservation, and exact
rational stencils for $\ell \in \{4, 5\}$, all proved under standard Lean axioms.

## Main declarations

* **Three-stage QL scheme and Shu–Osher connection**: `qlStageI1D`, `qlStageII1D`, `qlStep1D`,
  `qlStep1D_zero_viscosity_eq_shuOsherStages`.
* **Conservative numerical-flux representation**: `qlNumFluxL1D`, `qlViscosityFlux1D`,
  `qlViscosityFlux1D_eq_sum_Icc`, `qlFluxStageI1D`, `qlFluxStageII1D`, `qlFluxStep1D`,
  `qlNumFluxL1D_sub_prev`, `qlViscosityFlux1D_sub_prev`, `qlFluxStep1D_eq_qlStep1D`.
* **Conservation and explicit $\ell \in \{4, 5\}$ specializations**:
  `sum_Icc_qlFluxStep1D_eq_boundary`, `sum_Ico_qlFluxStep1D_periodic`, `qlFluxStep1D_const`,
  `qlStep1D_const`, `qlNumFluxL1D_four_eq`, `qlViscosityFlux1D_four_eq`, `qlNumFluxL1D_five_eq`,
  `qlViscosityFlux1D_five_eq`.

## Source correspondence

`Chu_Feng_Kolotilov_Kurganov_Ostapenko.tex`:
* `\label{2.1a}`, `\label{2.1cc}`: `qlStageI1D`, `qlStageII1D`, `qlStep1D`,
  `qlNumFluxL1D`, `qlViscosityFlux1D`, `qlFluxStageI1D`, `qlFluxStageII1D`, `qlFluxStep1D`,
  `qlFluxStep1D_eq_qlStep1D`.
* `\label{2.1bb1}`, `\label{2.1bb2}`: `qlNumFluxL1D_four_eq`, `qlViscosityFlux1D_four_eq`,
  `qlNumFluxL1D_five_eq`, `qlViscosityFlux1D_five_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2607_16918

/-! ### 4. Three-Stage Quasi-Linear Scheme and Conservative Numerical-Flux Form -/

section ThreeStageAndFluxForm1D

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Stage I of the one-dimensional quasi-linear odd-order scheme:
$U_j^{\mathrm{I}} = U_j^n - \Delta t (F_x)_j^n$. -/
noncomputable def qlStageI1D (ℓ : ℕ) (dt dx : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  U j - dt • qlCentralFluxDeriv ℓ dx F U j

/-- Stage II of the one-dimensional quasi-linear odd-order scheme:
$U_j^{\mathrm{II}} = \frac{3}{4} U_j^n + \frac{1}{4}[U_j^{\mathrm{I}} - \Delta t
(F_x)_j^{\mathrm{I}}]$. -/
noncomputable def qlStageII1D (ℓ : ℕ) (dt dx : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  (3 / 4 : ℝ) • U j +
    (1 / 4 : ℝ) •
      (qlStageI1D ℓ dt dx F U j - dt • qlCentralFluxDeriv ℓ dx F (qlStageI1D ℓ dt dx F U) j)

/-- Full one-step update $U_j^{n+1}$ of the one-dimensional quasi-linear scheme of order
$r = 2\ell - 1$ with high-order artificial viscosity parameter $B$:
$U_j^{n+1} = \frac{1}{3} U_j^n + \frac{2}{3}[U_j^{\mathrm{II}} - \Delta t ((F_x)_j^{\mathrm{II}}
+ (-1)^\ell \frac{3(\Delta x)^{2\ell}}{2\Delta t} B (D_x^{2\ell} U)_j^n)]$. -/
noncomputable def qlStep1D (ℓ : ℕ) (dt dx B : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) •
    (qlStageII1D ℓ dt dx F U j - dt •
      (qlCentralFluxDeriv ℓ dx F (qlStageII1D ℓ dt dx F U) j +
        ((-1 : ℝ) ^ ℓ * (3 * dx ^ (2 * ℓ) / (2 * dt)) * B) • qlViscosityDiff ℓ dx U j))

lemma qlStageI1D_def (ℓ : ℕ) (dt dx : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlStageI1D ℓ dt dx F U j = U j - dt • qlCentralFluxDeriv ℓ dx F U j := rfl

lemma qlStageII1D_def (ℓ : ℕ) (dt dx : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlStageII1D ℓ dt dx F U j =
      (3 / 4 : ℝ) • U j + (1 / 4 : ℝ) •
        (qlStageI1D ℓ dt dx F U j - dt • qlCentralFluxDeriv ℓ dx F (qlStageI1D ℓ dt dx F U) j) :=
  rfl

lemma qlStep1D_def (ℓ : ℕ) (dt dx B : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlStep1D ℓ dt dx B F U j =
      (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) •
        (qlStageII1D ℓ dt dx F U j - dt •
          (qlCentralFluxDeriv ℓ dx F (qlStageII1D ℓ dt dx F U) j +
            ((-1 : ℝ) ^ ℓ * (3 * dx ^ (2 * ℓ) / (2 * dt)) * B) • qlViscosityDiff ℓ dx U j)) := rfl

/-- At zero artificial viscosity $B = 0$, the three-stage QL scheme coincides with the optimal
three-stage Gottlieb–Shu–Osher RK3 integrator applied to `-qlCentralFluxDeriv ℓ dx F`. -/
theorem qlStep1D_zero_viscosity_eq_shuOsherStages (ℓ : ℕ) (dt dx : ℝ) (F : V → V) (U : ℤ → V) :
    qlStep1D ℓ dt dx 0 F U =
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun W : ℤ → V ↦ -qlCentralFluxDeriv ℓ dx F W) dt U 3 := by
  let L : (ℤ → V) → (ℤ → V) := fun W ↦ -qlCentralFluxDeriv ℓ dx F W
  let stages : Fin 3 → (ℤ → V) := fun i ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U i
  have hsol := shuOsherRK3Tableau_isStageSolution L dt U
  rw [ButcherTableau.isStageSolution_iff_forall] at hsol
  have h0 : stages 0 = U := by
    change shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt U 0 = U
    exact shuOsherStages_zero _ _ _ _ _
  have h1 : stages 1 = qlStageI1D ℓ dt dx F U := by
    have hs1 := hsol 1
    rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_one_zero,
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 1),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2),
      one_smul, zero_smul, add_zero, zero_smul, add_zero] at hs1
    change U + dt • L (stages 0) = stages 1 at hs1
    rw [← hs1, h0]
    ext j
    simp only [L, qlStageI1D, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_neg, sub_eq_add_neg]
  have h2 : stages 2 = qlStageII1D ℓ dt dx F U := by
    have hs2 := hsol 2
    rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero] at hs2
    change U + dt • ((1 / 4 : ℝ) • L (stages 0) + (1 / 4 : ℝ) • L (stages 1)) = stages 2 at hs2
    rw [← hs2, h0, h1]
    ext j
    simp only [L, qlStageII1D, qlStageI1D, Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
    module
  rw [shuOsherStages_three_eq_stageOut L dt U, ButcherTableau.stageOut_apply, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two]
  change qlStep1D ℓ dt dx 0 F U =
    U + dt • ((1 / 6 : ℝ) • L (stages 0) + (1 / 6 : ℝ) • L (stages 1) +
      (2 / 3 : ℝ) • L (stages 2))
  rw [h0, h1, h2]
  ext j
  simp only [L, qlStep1D, qlStageII1D, qlStageI1D, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    mul_zero, zero_smul, add_zero]
  module

/-- Conservative central numerical-flux operator
$\mathcal{L}_{j+1/2}[U] = \sum_{i = 1 - \ell}^\ell b_i F(U_{j+i})$. -/
noncomputable def qlNumFluxL1D (ℓ : ℕ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  ∑ i ∈ Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ), qlFluxWeight ℓ i • F (U (j + i))

lemma qlNumFluxL1D_def (ℓ : ℕ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlNumFluxL1D ℓ F U j =
      ∑ i ∈ Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ), qlFluxWeight ℓ i • F (U (j + i)) := rfl

/-- Repaired high-order artificial-viscosity numerical flux
$\omega_{j+1/2}^n = \frac{3B}{2\lambda} \sum_{q=0}^{2\ell - 1} (-1)^{q + \ell}
\binom{2\ell - 1}{q} U_{j + q + 1 - \ell}^n$. -/
noncomputable def qlViscosityFlux1D (ℓ : ℕ) (B lam : ℝ) (U : ℤ → V) (j : ℤ) : V :=
  ((3 * B) / (2 * lam)) • ∑ q ∈ Finset.range (2 * ℓ),
    ((-1 : ℝ) ^ (q + ℓ) * (Nat.choose (2 * ℓ - 1) q : ℝ)) • U (j + (q : ℤ) + 1 - (ℓ : ℤ))

lemma qlViscosityFlux1D_def (ℓ : ℕ) (B lam : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityFlux1D ℓ B lam U j =
      ((3 * B) / (2 * lam)) • ∑ q ∈ Finset.range (2 * ℓ),
        ((-1 : ℝ) ^ (q + ℓ) * (Nat.choose (2 * ℓ - 1) q : ℝ)) • U (j + (q : ℤ) + 1 - (ℓ : ℤ)) :=
  rfl

/-- Equivalence of `qlViscosityFlux1D` with the stencil-offset sum over $i \in [1 - \ell, \ell]$
carrying the repaired sign $(-1)^{i + 1}$ via `zpow`. -/
theorem qlViscosityFlux1D_eq_sum_Icc (ℓ : ℕ) (B lam : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityFlux1D ℓ B lam U j =
      ((3 * B) / (2 * lam)) • ∑ i ∈ Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ),
        ((-1 : ℝ) ^ (i + 1) * (Nat.choose (2 * ℓ - 1) (i + (ℓ : ℤ) - 1).natAbs : ℝ)) •
          U (j + i) := by
  rw [qlViscosityFlux1D]
  congr 1
  refine Finset.sum_nbij (fun q : ℕ ↦ (q : ℤ) + 1 - (ℓ : ℤ))
    (fun q hq ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hq ⊢; omega)
    (fun _ _ _ _ hq ↦ by dsimp at hq; omega)
    (fun i hi ↦ ⟨(i + (ℓ : ℤ) - 1).natAbs,
      by simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega,
      by simp only [Finset.mem_coe, Finset.mem_Icc] at hi; dsimp; omega⟩)
    fun q _ ↦ ?_
  have hnat : ((q : ℤ) + 1 - (ℓ : ℤ) + (ℓ : ℤ) - 1).natAbs = q := by
    have h1 : (q : ℤ) + 1 - (ℓ : ℤ) + (ℓ : ℤ) - 1 = (q : ℤ) := by ring
    rw [h1, Int.natAbs_natCast]
  have hsign : (-1 : ℝ) ^ ((q : ℤ) + 1 - (ℓ : ℤ) + 1) = (-1 : ℝ) ^ (q + ℓ) := by
    have hprod : (-1 : ℝ) ^ ((q : ℤ) + 1 - (ℓ : ℤ) + 1) * (-1 : ℝ) ^ (q + ℓ) = 1 := by
      rw [← zpow_natCast (-1 : ℝ) (q + ℓ), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      have hexp : (q : ℤ) + 1 - (ℓ : ℤ) + 1 + ((q + ℓ : ℕ) : ℤ) = 2 * ((q : ℤ) + 1) := by
        push_cast; ring
      rw [hexp, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    have hsq : (-1 : ℝ) ^ (q + ℓ) * (-1 : ℝ) ^ (q + ℓ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ ((q : ℤ) + 1 - (ℓ : ℤ) + 1)
        = ((-1 : ℝ) ^ ((q : ℤ) + 1 - (ℓ : ℤ) + 1) * (-1 : ℝ) ^ (q + ℓ)) *
            (-1 : ℝ) ^ (q + ℓ) := by rw [mul_assoc, hsq, mul_one]
      _ = (-1 : ℝ) ^ (q + ℓ) := by rw [hprod, one_mul]
  have hidx : j + ((q : ℤ) + 1 - (ℓ : ℤ)) = j + (q : ℤ) + 1 - (ℓ : ℤ) := by ring
  rw [hnat, hsign, hidx]

/-- Stage I of the conservative flux-difference form:
$U_j^{\mathrm{I}} = U_j^n - \lambda (\mathcal{L}_{j+1/2}[U^n] - \mathcal{L}_{j-1/2}[U^n])$. -/
noncomputable def qlFluxStageI1D (ℓ : ℕ) (lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  U j - lam • (qlNumFluxL1D ℓ F U j - qlNumFluxL1D ℓ F U (j - 1))

/-- Stage II of the conservative flux-difference form:
$U_j^{\mathrm{II}} = \frac{3}{4} U_j^n + \frac{1}{4}[U_j^{\mathrm{I}} - \lambda
(\mathcal{L}_{j+1/2}[U^{\mathrm{I}}] - \mathcal{L}_{j-1/2}[U^{\mathrm{I}}])]$. -/
noncomputable def qlFluxStageII1D (ℓ : ℕ) (lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  (3 / 4 : ℝ) • U j + (1 / 4 : ℝ) •
    (qlFluxStageI1D ℓ lam F U j -
      lam • (qlNumFluxL1D ℓ F (qlFluxStageI1D ℓ lam F U) j -
        qlNumFluxL1D ℓ F (qlFluxStageI1D ℓ lam F U) (j - 1)))

/-- Full one-step update of the conservative flux-difference form with repaired viscosity flux
$\mathcal{F}_{j+1/2}^{\mathrm{II}} = \mathcal{L}_{j+1/2}[U^{\mathrm{II}}] - \omega_{j+1/2}^n$. -/
noncomputable def qlFluxStep1D (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  let FII : ℤ → V := fun m ↦ qlNumFluxL1D ℓ F (qlFluxStageII1D ℓ lam F U) m -
    qlViscosityFlux1D ℓ B lam U m
  (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) • (qlFluxStageII1D ℓ lam F U j - lam • (FII j - FII (j - 1)))

lemma qlFluxStageI1D_def (ℓ : ℕ) (lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlFluxStageI1D ℓ lam F U j =
      U j - lam • (qlNumFluxL1D ℓ F U j - qlNumFluxL1D ℓ F U (j - 1)) := rfl

lemma qlFluxStageII1D_def (ℓ : ℕ) (lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlFluxStageII1D ℓ lam F U j =
      (3 / 4 : ℝ) • U j + (1 / 4 : ℝ) •
        (qlFluxStageI1D ℓ lam F U j -
          lam • (qlNumFluxL1D ℓ F (qlFluxStageI1D ℓ lam F U) j -
            qlNumFluxL1D ℓ F (qlFluxStageI1D ℓ lam F U) (j - 1))) := rfl

lemma qlFluxStep1D_def (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlFluxStep1D ℓ B lam F U j =
      (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) • (qlFluxStageII1D ℓ lam F U j -
        lam • ((qlNumFluxL1D ℓ F (qlFluxStageII1D ℓ lam F U) j - qlViscosityFlux1D ℓ B lam U j) -
          (qlNumFluxL1D ℓ F (qlFluxStageII1D ℓ lam F U) (j - 1) -
            qlViscosityFlux1D ℓ B lam U (j - 1)))) := rfl

/-- Exact flux-difference telescoping of `qlNumFluxL1D` into the unscaled central-difference sum. -/
theorem qlNumFluxL1D_sub_prev {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlNumFluxL1D ℓ F U j - qlNumFluxL1D ℓ F U (j - 1) =
      ∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i • (F (U (j + (i : ℤ))) - F (U (j - (i : ℤ)))) := by
  have h1 : qlNumFluxL1D ℓ F U j =
      ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        (if 1 - (ℓ : ℤ) ≤ k then qlFluxWeight ℓ k else 0) • F (U (j + k)) := by
    rw [qlNumFluxL1D]
    have hsub : Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ) ⊆ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) := by
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    rw [← Finset.sum_subset hsub (fun k _ hnot ↦ by
      rw [ite_eq_right (fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨hle, by
        rw [Finset.mem_Icc] at *; omega⟩)), zero_smul])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left (Finset.mem_Icc.mp hk).1]
  have h2 : qlNumFluxL1D ℓ F U (j - 1) =
      ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        (if k ≤ (ℓ : ℤ) - 1 then qlFluxWeight ℓ (k + 1) else 0) • F (U (j + k)) := by
    rw [qlNumFluxL1D]
    have hfilt : ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
          (if k ≤ (ℓ : ℤ) - 1 then qlFluxWeight ℓ (k + 1) else 0) • F (U (j + k)) =
        ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) ((ℓ : ℤ) - 1),
          qlFluxWeight ℓ (k + 1) • F (U (j + k)) := by
      have hsplit : Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) =
          insert (ℓ : ℤ) (Finset.Icc (-(ℓ : ℤ)) ((ℓ : ℤ) - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ite_eq_right (by omega), zero_smul, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_Icc.mp hk).2]
    rw [hfilt]
    refine Finset.sum_nbij (fun i : ℤ ↦ i - 1)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ hab ↦ by dsimp at hab; omega)
      (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega,
        by dsimp; ring⟩)
      fun i _ ↦ ?_
    congr 1
    · rw [sub_add_cancel]
    · congr 2; ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      (if 1 - (ℓ : ℤ) ≤ k then qlFluxWeight ℓ k else 0) • F (U (j + k)) -
        (if k ≤ (ℓ : ℤ) - 1 then qlFluxWeight ℓ (k + 1) else 0) • F (U (j + k)) =
      (qlFluxWeight ℓ k - qlFluxWeight ℓ (k + 1)) • F (U (j + k)) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have ha : (if 1 - (ℓ : ℤ) ≤ k then qlFluxWeight ℓ k else 0) = qlFluxWeight ℓ k := by
      split_ifs with h
      · rfl
      · exact (qlFluxWeight_eq_zero_of_not_mem_Icc (by rw [Finset.mem_Icc]; omega)).symm
    have hb : (if k ≤ (ℓ : ℤ) - 1 then qlFluxWeight ℓ (k + 1) else 0) =
        qlFluxWeight ℓ (k + 1) := by
      split_ifs with h
      · rfl
      · exact (qlFluxWeight_eq_zero_of_not_mem_Icc (by rw [Finset.mem_Icc]; omega)).symm
    rw [ha, hb, sub_smul]
  rw [Finset.sum_congr rfl hterm]
  have hpart1 : Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ) =
      Finset.Icc (-(ℓ : ℤ)) (-1) ∪ insert (0 : ℤ) (Finset.Icc 1 (ℓ : ℤ)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  rw [hpart1, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega),
    Finset.sum_insert (by simp), show (0 : ℤ) + 1 = 1 by rfl, qlFluxWeight_sub_succ_zero,
    zero_smul, zero_add]
  have hpos : ∑ k ∈ Finset.Icc (1 : ℤ) (ℓ : ℤ),
        (qlFluxWeight ℓ k - qlFluxWeight ℓ (k + 1)) • F (U (j + k)) =
      ∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i • F (U (j + (i : ℤ))) := by
    refine (Finset.sum_nbij (fun i : ℕ ↦ (i : ℤ))
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ hab ↦ Int.ofNat.inj hab)
      (fun k hk ↦ ⟨k.natAbs, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega,
        by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩)
      fun i hi ↦ ?_).symm
    rw [Finset.mem_Icc] at hi
    rw [qlFluxWeight_sub_succ_pos hi.1 hi.2]
  have hneg : ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) (-1),
        (qlFluxWeight ℓ k - qlFluxWeight ℓ (k + 1)) • F (U (j + k)) =
      ∑ i ∈ Finset.Icc 1 ℓ, -(qlDiffWeight ℓ i • F (U (j - (i : ℤ)))) := by
    refine (Finset.sum_nbij (fun i : ℕ ↦ -(i : ℤ))
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ hab ↦ by dsimp at hab; omega)
      (fun k hk ↦ ⟨(-k).natAbs, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega,
        by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩)
      fun i hi ↦ ?_).symm
    rw [Finset.mem_Icc] at hi
    rw [qlFluxWeight_sub_succ_neg hi.1 hi.2, neg_smul, ← sub_eq_add_neg]
  rw [hneg, hpos, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_eq_add_neg, ← smul_sub]

/-- Exact flux-difference telescoping of the repaired viscosity flux `qlViscosityFlux1D` into the
$(2\ell)$-th centered difference stencil via Pascal's identity. -/
theorem qlViscosityFlux1D_sub_prev {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B lam : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityFlux1D ℓ B lam U j - qlViscosityFlux1D ℓ B lam U (j - 1) =
      -((-1 : ℝ) ^ ℓ * ((3 * B) / (2 * lam))) •
        ∑ q ∈ Finset.range (2 * ℓ + 1),
          ((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ)) • U (j + (q : ℤ) - (ℓ : ℤ)) := by
  set S : ℤ → V := fun m ↦ ∑ q ∈ Finset.range (2 * ℓ),
    ((-1 : ℝ) ^ (q + ℓ) * (Nat.choose (2 * ℓ - 1) q : ℝ)) • U (m + (q : ℤ) + 1 - (ℓ : ℤ))
  have hS1 : S j = ∑ r ∈ Finset.range (2 * ℓ + 1),
      (if 1 ≤ r then (-1 : ℝ) ^ (r - 1 + ℓ) * (Nat.choose (2 * ℓ - 1) (r - 1) : ℝ) else 0) •
        U (j + (r : ℤ) - (ℓ : ℤ)) := by
    rw [Finset.sum_range_succ' _ (2 * ℓ), ite_eq_right (by omega), zero_smul, add_zero]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ite_eq_left (by omega : 1 ≤ q + 1), Nat.add_sub_cancel]
    congr 2; push_cast; ring
  have hS2 : S (j - 1) = ∑ r ∈ Finset.range (2 * ℓ + 1),
      (if r < 2 * ℓ then (-1 : ℝ) ^ (r + ℓ) * (Nat.choose (2 * ℓ - 1) r : ℝ) else 0) •
        U (j + (r : ℤ) - (ℓ : ℤ)) := by
    rw [Finset.sum_range_succ _ (2 * ℓ), ite_eq_right (by omega), zero_smul, add_zero]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    rw [ite_eq_left hq]
    congr 2; ring
  have hdiff : S j - S (j - 1) = -((-1 : ℝ) ^ ℓ) • ∑ r ∈ Finset.range (2 * ℓ + 1),
      ((-1 : ℝ) ^ r * (Nat.choose (2 * ℓ) r : ℝ)) • U (j + (r : ℤ) - (ℓ : ℤ)) := by
    rw [hS1, hS2, ← Finset.sum_sub_distrib, neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [← sub_smul, smul_smul, ← neg_smul]
    congr 1
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [ite_eq_right (by omega : ¬ 1 ≤ 0), ite_eq_left (by omega : 0 < 2 * ℓ), zero_sub,
        pow_zero, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, mul_one,
        zero_add, one_mul, mul_one]
    · by_cases hr_top : r = 2 * ℓ
      · subst hr_top
        rw [ite_eq_left (by omega : 1 ≤ 2 * ℓ), ite_eq_right (by omega : ¬ 2 * ℓ < 2 * ℓ),
          sub_zero, Nat.choose_self, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
        have hexp : ℓ + 2 * ℓ = (2 * ℓ - 1 + ℓ) + 1 := by omega
        rw [← pow_add, hexp, pow_succ]; ring
      · rw [ite_eq_left (by omega : 1 ≤ r), ite_eq_left (by omega : r < 2 * ℓ)]
        have hpas_nat : Nat.choose (2 * ℓ) r =
            Nat.choose (2 * ℓ - 1) (r - 1) + Nat.choose (2 * ℓ - 1) r := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hr0)
          rw [show 2 * ℓ = (2 * ℓ - 1) + 1 by omega, Nat.add_sub_cancel,
            Nat.choose_succ_succ (2 * ℓ - 1) m, show m + 1 - 1 = m by omega]
        have hpas : (Nat.choose (2 * ℓ) r : ℝ) =
            (Nat.choose (2 * ℓ - 1) (r - 1) : ℝ) + (Nat.choose (2 * ℓ - 1) r : ℝ) := by
          exact_mod_cast hpas_nat
        have hexp1 : r + ℓ = (r - 1 + ℓ) + 1 := by omega
        have h1 : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (r + ℓ) := by
          rw [← pow_add, add_comm]
        have h2 : (-1 : ℝ) ^ (r + ℓ) = -((-1 : ℝ) ^ (r - 1 + ℓ)) := by
          rw [hexp1, pow_succ]; ring
        have h3 : (-1 : ℝ) ^ (r + ℓ) * (Nat.choose (2 * ℓ - 1) r : ℝ) =
            -((-1 : ℝ) ^ (r - 1 + ℓ) * (Nat.choose (2 * ℓ - 1) r : ℝ)) := by
          rw [h2]; ring
        rw [hpas, mul_add]
        calc (-1 : ℝ) ^ (r - 1 + ℓ) * (Nat.choose (2 * ℓ - 1) (r - 1) : ℝ) -
              (-1 : ℝ) ^ (r + ℓ) * (Nat.choose (2 * ℓ - 1) r : ℝ)
            = (-1 : ℝ) ^ (r - 1 + ℓ) * (Nat.choose (2 * ℓ - 1) (r - 1) : ℝ) +
                (-1 : ℝ) ^ (r - 1 + ℓ) * (Nat.choose (2 * ℓ - 1) r : ℝ) := by rw [h3]; ring
          _ = -((-1 : ℝ) ^ ℓ * ((-1 : ℝ) ^ r * (Nat.choose (2 * ℓ - 1) (r - 1) : ℝ) +
                (-1 : ℝ) ^ r * (Nat.choose (2 * ℓ - 1) r : ℝ))) := by
                rw [← mul_add, mul_add ((-1 : ℝ) ^ ℓ), ← mul_assoc ((-1 : ℝ) ^ ℓ),
                  ← mul_assoc ((-1 : ℝ) ^ ℓ), h1, h2]; ring
  rw [qlViscosityFlux1D, qlViscosityFlux1D, ← smul_sub, hdiff, neg_smul, smul_neg, smul_smul,
    ← neg_smul]
  congr 1; ring

/-- Exact equivalence between the conservative flux-difference form `qlFluxStep1D` and the
central-difference quasi-linear scheme `qlStep1D` for all $\ell \ge 1$, $\Delta t \neq 0$, and
$\Delta x \neq 0$. -/
theorem qlFluxStep1D_eq_qlStep1D {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {dt dx : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) (B : ℝ) (F : V → V) (U : ℤ → V) :
    qlFluxStep1D ℓ B (dt / dx) F U = qlStep1D ℓ dt dx B F U := by
  have hflux_deriv : ∀ W : ℤ → V, ∀ j : ℤ,
      (dt / dx) • (qlNumFluxL1D ℓ F W j - qlNumFluxL1D ℓ F W (j - 1)) =
        dt • qlCentralFluxDeriv ℓ dx F W j := fun W j ↦ by
    rw [qlNumFluxL1D_sub_prev hℓ, qlCentralFluxDeriv_def, smul_smul, div_eq_mul_inv]
  have hI : qlFluxStageI1D ℓ (dt / dx) F U = qlStageI1D ℓ dt dx F U := by
    ext j; rw [qlFluxStageI1D, hflux_deriv, qlStageI1D]
  have hII : qlFluxStageII1D ℓ (dt / dx) F U = qlStageII1D ℓ dt dx F U := by
    ext j; rw [qlFluxStageII1D, hI, hflux_deriv, qlStageII1D]
  ext j
  rw [qlFluxStep1D_def, hII, qlStep1D_def]
  congr 1; congr 1; congr 1
  have hsplit : (dt / dx) •
      ((qlNumFluxL1D ℓ F (qlStageII1D ℓ dt dx F U) j - qlViscosityFlux1D ℓ B (dt / dx) U j) -
        (qlNumFluxL1D ℓ F (qlStageII1D ℓ dt dx F U) (j - 1) -
          qlViscosityFlux1D ℓ B (dt / dx) U (j - 1))) =
      (dt / dx) • (qlNumFluxL1D ℓ F (qlStageII1D ℓ dt dx F U) j -
        qlNumFluxL1D ℓ F (qlStageII1D ℓ dt dx F U) (j - 1)) -
      (dt / dx) • (qlViscosityFlux1D ℓ B (dt / dx) U j -
        qlViscosityFlux1D ℓ B (dt / dx) U (j - 1)) := by
    rw [← smul_sub]; congr 1; abel
  rw [hsplit, hflux_deriv, qlViscosityFlux1D_sub_prev hℓ, neg_smul, smul_neg, sub_neg_eq_add,
    smul_add]
  congr 1
  rw [qlViscosityDiff_def, smul_smul, smul_smul, smul_smul]
  congr 1
  have hlam : dt / dx ≠ 0 := div_ne_zero hdt hdx
  have hpow_dx : dx ^ (2 * ℓ) ≠ 0 := pow_ne_zero (2 * ℓ) hdx
  field_simp [hdt, hdx, hlam, hpow_dx]

omit [Module ℝ V] in
private lemma sum_Icc_sub_prev_eq_boundary {a b : ℤ} (hab : a ≤ b) (Φ : ℤ → V) :
    ∑ j ∈ Finset.Icc a b, (Φ j - Φ (j - 1)) = Φ b - Φ (a - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + (n : ℤ) :=
    ⟨(b - a).natAbs, by omega⟩
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + ((n + 1 : ℕ) : ℤ)) (Finset.Icc a (a + (n : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have hprev : a + ((n + 1 : ℕ) : ℤ) - 1 = a + (n : ℤ) := by push_cast; ring
    rw [hprev]; abel

/-- Exact discrete conservation on any finite cell interval $[a, b] \cap \mathbb{Z}$ ($a \le b$):
the cell-sum of `qlFluxStep1D` differs from $\sum_{j=a}^b U_j^n$ solely by boundary numerical
fluxes across $a - 1/2$ and $b + 1/2$. -/
theorem sum_Icc_qlFluxStep1D_eq_boundary {a b : ℤ} (hab : a ≤ b)
    (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → V) :
    let F_net : ℤ → V := fun m ↦
      (1 / 6 : ℝ) • qlNumFluxL1D ℓ F U m +
        (1 / 6 : ℝ) • qlNumFluxL1D ℓ F (qlFluxStageI1D ℓ lam F U) m +
        (2 / 3 : ℝ) • (qlNumFluxL1D ℓ F (qlFluxStageII1D ℓ lam F U) m -
          qlViscosityFlux1D ℓ B lam U m)
    ∑ j ∈ Finset.Icc a b, qlFluxStep1D ℓ B lam F U j =
      (∑ j ∈ Finset.Icc a b, U j) - lam • (F_net b - F_net (a - 1)) := by
  intro F_net
  have hpt : ∀ j : ℤ, qlFluxStep1D ℓ B lam F U j =
      U j - lam • (F_net j - F_net (j - 1)) := fun j ↦ by
    simp only [qlFluxStep1D_def, qlFluxStageII1D_def, qlFluxStageI1D_def, F_net]
    module
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_Icc_sub_prev_eq_boundary hab]

/-- Zero net mass defect of `qlFluxStep1D` over one period $[0, N)$ on any $N$-periodic grid state
($N \ge 1$). -/
theorem sum_Ico_qlFluxStep1D_periodic {N : ℕ} (hN : 1 ≤ N)
    (ℓ : ℕ) (B lam : ℝ) (F : V → V) {U : ℤ → V} (hper : ∀ j : ℤ, U (j + (N : ℤ)) = U j) :
    ∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), qlFluxStep1D ℓ B lam F U j =
      ∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), U j := by
  have hL_per : ∀ W : ℤ → V, (∀ j : ℤ, W (j + (N : ℤ)) = W j) →
      ∀ j : ℤ, qlNumFluxL1D ℓ F W (j + (N : ℤ)) = qlNumFluxL1D ℓ F W j := fun W hW j ↦ by
    simp only [qlNumFluxL1D]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show j + (N : ℤ) + i = (j + i) + (N : ℤ) by ring, hW]
  have hω_per : ∀ j : ℤ,
      qlViscosityFlux1D ℓ B lam U (j + (N : ℤ)) = qlViscosityFlux1D ℓ B lam U j := fun j ↦ by
    simp only [qlViscosityFlux1D]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show j + (N : ℤ) + (q : ℤ) + 1 - (ℓ : ℤ) =
      (j + (q : ℤ) + 1 - (ℓ : ℤ)) + (N : ℤ) by ring, hper]
  have hI_per : ∀ j : ℤ,
      qlFluxStageI1D ℓ lam F U (j + (N : ℤ)) = qlFluxStageI1D ℓ lam F U j := fun j ↦ by
    rw [qlFluxStageI1D, hper, hL_per U hper,
      show j + (N : ℤ) - 1 = (j - 1) + (N : ℤ) by ring, hL_per U hper, ← qlFluxStageI1D]
  have hII_per : ∀ j : ℤ,
      qlFluxStageII1D ℓ lam F U (j + (N : ℤ)) = qlFluxStageII1D ℓ lam F U j := fun j ↦ by
    rw [qlFluxStageII1D, hper, hI_per, hL_per _ hI_per,
      show j + (N : ℤ) - 1 = (j - 1) + (N : ℤ) by ring, hL_per _ hI_per, ← qlFluxStageII1D]
  have hIco_eq : Finset.Ico (0 : ℤ) (N : ℤ) = Finset.Icc (0 : ℤ) ((N : ℤ) - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq, sum_Icc_qlFluxStep1D_eq_boundary (by omega : (0 : ℤ) ≤ (N : ℤ) - 1)]
  have h1 : (N : ℤ) - 1 = (-1 : ℤ) + (N : ℤ) := by ring
  have h2 : (0 : ℤ) - 1 = -1 := by ring
  dsimp only
  rw [h1, h2, hL_per U hper (-1), hL_per _ hI_per (-1), hL_per _ hII_per (-1), hω_per (-1),
    sub_self, smul_zero, sub_zero]

/-- Constant-state preservation for `qlFluxStep1D` (and `qlStep1D`) for every $\ell \ge 1$. -/
@[simp] theorem qlFluxStep1D_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B lam : ℝ) (F : V → V) (u₀ : V) (j : ℤ) :
    qlFluxStep1D ℓ B lam F (fun _ ↦ u₀) j = u₀ := by
  have hL : ∀ k : ℤ, qlNumFluxL1D ℓ F (fun _ ↦ u₀) k = F u₀ := fun k ↦ by
    rw [qlNumFluxL1D, ← Finset.sum_smul, sum_qlFluxWeight_eq_one hℓ, one_smul]
  have hω : ∀ k : ℤ, qlViscosityFlux1D ℓ B lam (fun _ ↦ u₀) k =
      ((3 * B) / (2 * lam)) • ∑ q ∈ Finset.range (2 * ℓ),
        ((-1 : ℝ) ^ (q + ℓ) * (Nat.choose (2 * ℓ - 1) q : ℝ)) • u₀ := fun _ ↦ rfl
  have hI : qlFluxStageI1D ℓ lam F (fun _ ↦ u₀) = fun _ ↦ u₀ := by
    ext k; simp [qlFluxStageI1D, hL]
  have hII : qlFluxStageII1D ℓ lam F (fun _ ↦ u₀) = fun _ ↦ u₀ := by
    ext k; rw [qlFluxStageII1D, hI]; simp only [hL, sub_self, smul_zero, sub_zero]; module
  rw [qlFluxStep1D_def, hII]; simp only [hL, hω, sub_self, smul_zero, sub_zero]; module

@[simp] theorem qlStep1D_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (dt dx B : ℝ) (F : V → V) (u₀ : V) (j : ℤ) :
    qlStep1D ℓ dt dx B F (fun _ ↦ u₀) j = u₀ := by
  have hI : qlStageI1D ℓ dt dx F (fun _ ↦ u₀) = fun _ ↦ u₀ := by
    ext k; simp [qlStageI1D]
  have hII : qlStageII1D ℓ dt dx F (fun _ ↦ u₀) = fun _ ↦ u₀ := by
    ext k; rw [qlStageII1D, hI]; simp only [qlCentralFluxDeriv_const, smul_zero, sub_zero]; module
  rw [qlStep1D_def, hII]
  simp only [qlCentralFluxDeriv_const, qlViscosityDiff_const hℓ, add_zero, smul_zero, sub_zero]
  module

/-- Exact specialization of the conservative central numerical flux `qlNumFluxL1D` at $\ell = 4$
(seventh-order QL scheme). -/
theorem qlNumFluxL1D_four_eq (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlNumFluxL1D 4 F U j = (1 / 840 : ℝ) •
      ((-3 : ℝ) • F (U (j + 4)) + (29 : ℝ) • F (U (j + 3)) - (139 : ℝ) • F (U (j + 2)) +
        (533 : ℝ) • F (U (j + 1)) + (533 : ℝ) • F (U j) - (139 : ℝ) • F (U (j - 1)) +
        (29 : ℝ) • F (U (j - 2)) - (3 : ℝ) • F (U (j - 3))) := by
  have hw := qlFluxWeight_four_values
  have hset : Finset.Icc (1 - ((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ) =
      ({-3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ) := by decide
  rw [qlNumFluxL1D, hset]
  simp only [Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, -1, 0, 1, 2, 3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3, 4} : Finset ℤ)),
    Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4} : Finset ℤ)),
    Finset.sum_singleton, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2, add_zero, ← sub_eq_add_neg]
  module

/-- Exact specialization of the repaired artificial-viscosity numerical flux `qlViscosityFlux1D` at
$\ell = 4$, $B = 1/256$ (optimal seventh-order QL scheme). -/
theorem qlViscosityFlux1D_four_eq (lam : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityFlux1D 4 (1 / 256) lam U j = (3 / (512 * lam)) •
      (-U (j + 4) + (7 : ℝ) • U (j + 3) - (21 : ℝ) • U (j + 2) + (35 : ℝ) • U (j + 1) -
        (35 : ℝ) • U j + (21 : ℝ) • U (j - 1) - (7 : ℝ) • U (j - 2) + U (j - 3)) := by
  rw [qlViscosityFlux1D, show (3 * (1 / 256 : ℝ)) / (2 * lam) = 3 / (512 * lam) by ring]
  congr 1
  simp only [show 2 * 4 = 8 by norm_num, show 8 - 1 = 7 by norm_num, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]
  have h0 : j + 1 - 4 = j - 3 := by ring
  have h1 : j + 1 + 1 - 4 = j - 2 := by ring
  have h2 : j + 2 + 1 - 4 = j - 1 := by ring
  have h3 : j + 3 + 1 - 4 = j := by ring
  have h4 : j + 4 + 1 - 4 = j + 1 := by ring
  have h5 : j + 5 + 1 - 4 = j + 2 := by ring
  have h6 : j + 6 + 1 - 4 = j + 3 := by ring
  have h7 : j + 7 + 1 - 4 = j + 4 := by ring
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  module

/-- Exact specialization of the conservative central numerical flux `qlNumFluxL1D` at $\ell = 5$
(ninth-order QL scheme). -/
theorem qlNumFluxL1D_five_eq (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlNumFluxL1D 5 F U j = (1 / 2520 : ℝ) •
      ((2 : ℝ) • F (U (j + 5)) - (23 : ℝ) • F (U (j + 4)) + (127 : ℝ) • F (U (j + 3)) -
        (473 : ℝ) • F (U (j + 2)) + (1627 : ℝ) • F (U (j + 1)) + (1627 : ℝ) • F (U j) -
        (473 : ℝ) • F (U (j - 1)) + (127 : ℝ) • F (U (j - 2)) - (23 : ℝ) • F (U (j - 3)) +
        (2 : ℝ) • F (U (j - 4))) := by
  have hw := qlFluxWeight_five_values
  have hset : Finset.Icc (1 - ((5 : ℕ) : ℤ)) ((5 : ℕ) : ℤ) =
      ({-4, -3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ) := by decide
  rw [qlNumFluxL1D, hset]
  simp only [
    Finset.sum_insert (by decide : (-4 : ℤ) ∉ ({-3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3, 4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3, 4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3, 4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3, 4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3, 4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4, 5} : Finset ℤ)),
    Finset.sum_insert (by decide : (4 : ℤ) ∉ ({5} : Finset ℤ)),
    Finset.sum_singleton, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2,
    add_zero, ← sub_eq_add_neg]
  module

/-- Exact specialization of the repaired artificial-viscosity numerical flux `qlViscosityFlux1D` at
$\ell = 5$, $B = 1/1024$ (optimal ninth-order QL scheme). -/
theorem qlViscosityFlux1D_five_eq (lam : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityFlux1D 5 (1 / 1024) lam U j = (3 / (2048 * lam)) •
      (U (j + 5) - (9 : ℝ) • U (j + 4) + (36 : ℝ) • U (j + 3) - (84 : ℝ) • U (j + 2) +
        (126 : ℝ) • U (j + 1) - (126 : ℝ) • U j + (84 : ℝ) • U (j - 1) -
        (36 : ℝ) • U (j - 2) + (9 : ℝ) • U (j - 3) - U (j - 4)) := by
  rw [qlViscosityFlux1D, show (3 * (1 / 1024 : ℝ)) / (2 * lam) = 3 / (2048 * lam) by ring]
  congr 1
  simp only [show 2 * 5 = 10 by norm_num, show 10 - 1 = 9 by norm_num, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]
  have h0 : j + 1 - 5 = j - 4 := by ring
  have h1 : j + 1 + 1 - 5 = j - 3 := by ring
  have h2 : j + 2 + 1 - 5 = j - 2 := by ring
  have h3 : j + 3 + 1 - 5 = j - 1 := by ring
  have h4 : j + 4 + 1 - 5 = j := by ring
  have h5 : j + 5 + 1 - 5 = j + 1 := by ring
  have h6 : j + 6 + 1 - 5 = j + 2 := by ring
  have h7 : j + 7 + 1 - 5 = j + 3 := by ring
  have h8 : j + 8 + 1 - 5 = j + 4 := by ring
  have h9 : j + 9 + 1 - 5 = j + 5 := by ring
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  module

end ThreeStageAndFluxForm1D

end Papers.arxiv_2607_16918
