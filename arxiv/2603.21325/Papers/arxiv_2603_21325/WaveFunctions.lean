module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.SymmetryAlgebra
public import Papers.arxiv_2603_21325.ConformalAlgebra
public import Papers.arxiv_2603_21325.DeformedHarmonics
public import Papers.arxiv_2603_21325.LaguerreIdentities

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calogero--Coulomb Stationary Wave Functions and Angular Separation

Formalizes the quantum numbers, angular and Casimir eigenvalue equations, unit-sphere angular
separation, smooth radial operator bridge, stationary wave functions `\Psi_{m,k}` and bosonic
states `\Psi^{\mathrm{sym}}`, and non-vanishing from Section 5 of `arXiv:2603.21325v2`.
The Schrödinger equations and `so(1,2)` ladder actions (`\eqref{Theta-psi}`, `\eqref{Hpsik}`,
`\eqref{Krho}`--`\eqref{K1'psi}`) are proved in `WaveFunctionLadder.lean`.

## Main declarations

- `angEigval`, `alphaQuantum`, `conformalSpin`, `principalQuantum`, `symPrincipalQuantum`,
  `energyLevel`, `gammaEigval`: Section 5 quantum numbers, conformal spin, and energy spectra.
- `nsym_printed_ne_principalQuantum`, `nsym_printed_counterexample`: Case-1 refutation of the
  duplicated `l +` term in printed `\eqref{nsym}` alongside repaired `symPrincipalQuantum`.
- `angHamOp_calogeroJastrow_mul_deformedHarmonicFun`,
  `angHamOp_calogeroJastrow_mul_symDeformedHarmonicFun`, `angHarmFun`, `symAngHarmFun`,
  `confCasimir_angHarmFun`, `confCasimir_symAngHarmFun`: Angular and Casimir eigenvalue
  equations (`\eqref{phihn}`, `\eqref{phihns}`, `\eqref{Ksq-hn}`) and unit-sphere separation.
- `radFunOf`, `momSqOp_radFunOf_mul`: Smooth radial-angular Dunkl Laplacian reduction.
- `radialModeFun`, `waveFun`, `symWaveFun`, `symWaveFunIndexed`, `symWaveFun_isSymmetric`,
  `waveFun_ne_zero`, `symWaveFun_ne_zero`: Stationary wave functions, bosonic symmetry, and
  non-vanishing.

## Formalization notes

- `\eqref{nsym}` (`dynCoul-archiv-final.tex:1170`): printed
  `n = l + k_1 + k_2 + ∑_{i=3}^N i k_i + 1` duplicates `l +` when substituting `\eqref{lsym}` into
  `\eqref{n}`; repaired in `symPrincipalQuantum` and refuted when `symOrbitalDeg k ≠ 0`
  (`nsym_printed_ne_principalQuantum`).
-/

namespace Papers.arxiv_2603_21325
public section
open scoped ContDiff RealInnerProductSpace

/-! ### Quantum Numbers, Conformal Spin, and Energy Spectra -/

/-- Angular eigenvalue `\mathcal{E}_l = (c_g + l)(c_g + l + N - 2)` (`\eqref{epsilon}`). -/
noncomputable def angEigval (N : ℕ) (g : ℝ) (l : ℕ) : ℝ :=
  (calogeroCoupling N g + (l : ℝ)) * (calogeroCoupling N g + (l : ℝ) + (N : ℝ) - 2)
theorem angEigval_def (N : ℕ) (g : ℝ) (l : ℕ) : angEigval N g l =
    (calogeroCoupling N g + (l : ℝ)) * (calogeroCoupling N g + (l : ℝ) + (N : ℝ) - 2) := by
  rw [angEigval]

/-- Conformal parameter `\alpha_l = c_g + l + N/2 - 1` (`\eqref{alpha}`). -/
noncomputable def alphaQuantum (N : ℕ) (g : ℝ) (l : ℕ) : ℝ :=
  calogeroCoupling N g + (l : ℝ) + (N : ℝ) / 2 - 1
theorem alphaQuantum_def (N : ℕ) (g : ℝ) (l : ℕ) :
    alphaQuantum N g l = calogeroCoupling N g + (l : ℝ) + (N : ℝ) / 2 - 1 := by rw [alphaQuantum]

/-- Conformal spin `s = \alpha_l + 1/2 = c_g + l + (N - 1)/2` (`\eqref{s}`). -/
noncomputable def conformalSpin (N : ℕ) (g : ℝ) (l : ℕ) : ℝ := alphaQuantum N g l + 1 / 2
theorem conformalSpin_def (N : ℕ) (g : ℝ) (l : ℕ) :
    conformalSpin N g l = alphaQuantum N g l + 1 / 2 := by rw [conformalSpin]
theorem conformalSpin_eq (N : ℕ) (g : ℝ) (l : ℕ) :
    conformalSpin N g l = calogeroCoupling N g + (l : ℝ) + ((N : ℝ) - 1) / 2 := by
  rw [conformalSpin_def, alphaQuantum_def]; ring
theorem angEigval_add_dim_shift (N : ℕ) (g : ℝ) (l : ℕ) :
    angEigval N g l + ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4 = alphaQuantum N g l ^ 2 - 1 / 4 := by
  rw [angEigval_def, alphaQuantum_def]; ring
/-- Casimir spin relation `s(s - 1) = \alpha_l^2 - 1/4` (`\eqref{s}`). -/
theorem conformalSpin_mul_sub_one (N : ℕ) (g : ℝ) (l : ℕ) :
    conformalSpin N g l * (conformalSpin N g l - 1) = alphaQuantum N g l ^ 2 - 1 / 4 := by
  rw [conformalSpin_def]; ring

/-- Principal quantum number `n = l + k + 1` (`\eqref{n}`). -/
def principalQuantum (l k : ℕ) : ℕ := l + k + 1
theorem principalQuantum_def (l k : ℕ) : principalQuantum l k = l + k + 1 := by
  rw [principalQuantum]
/-- Principal quantum number via conformal spin: `n = s + k - c_g - (N - 3)/2` (`\eqref{n-s}`). -/
theorem principalQuantum_eq_conformalSpin (N : ℕ) (g : ℝ) (l k : ℕ) :
    (principalQuantum l k : ℝ) =
      conformalSpin N g l + (k : ℝ) - calogeroCoupling N g - ((N : ℝ) - 3) / 2 := by
  rw [principalQuantum_def, conformalSpin_eq]; push_cast; ring

/-- Repaired symmetric principal quantum number `n = k_1 + k_2 + ∑_{i=3}^N i k_i + 1`
(`\eqref{nsym}`, removing the duplicated `l +`). -/
def symPrincipalQuantum {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ) : ℕ :=
  symOrbitalDeg k + k ⟨1, hN⟩ + 1
theorem symPrincipalQuantum_def {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ) :
    symPrincipalQuantum hN k = symOrbitalDeg k + k ⟨1, hN⟩ + 1 := by rw [symPrincipalQuantum]
theorem symPrincipalQuantum_eq_principalQuantum {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ) :
    symPrincipalQuantum hN k = principalQuantum (symOrbitalDeg k) (k ⟨1, hN⟩) := by
  rw [symPrincipalQuantum_def, principalQuantum_def]
theorem symPrincipalQuantum_eq_sum {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ) :
    symPrincipalQuantum hN k = k ⟨0, Nat.lt_of_lt_of_le (by omega) hN⟩ + k ⟨1, hN⟩ +
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 2 ≤ i.val), (i.val + 1) * k i) + 1 := by
  rw [symPrincipalQuantum_def, symOrbitalDeg_eq_sum_filter (by omega) k]; omega

/-- Discrepancy refutation for printed `\eqref{nsym}` (`dynCoul-archiv-final.tex:1170`). -/
theorem nsym_printed_ne_principalQuantum {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ)
    (hl : symOrbitalDeg k ≠ 0) :
    symOrbitalDeg k + k ⟨0, Nat.lt_of_lt_of_le (by omega) hN⟩ + k ⟨1, hN⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 2 ≤ i.val), (i.val + 1) * k i) + 1 ≠
      symPrincipalQuantum hN k := by
  rw [symPrincipalQuantum_eq_sum hN k]; omega

/-- Concrete `N = 2` counterexample refuting printed `\eqref{nsym}`
(`dynCoul-archiv-final.tex:1170`). -/
theorem nsym_printed_counterexample :
    let k : Fin 2 → ℕ := ![1, 0]
    symOrbitalDeg k + k ⟨0, by omega⟩ + k ⟨1, by omega⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 2 ≤ i.val), (i.val + 1) * k i) + 1 = 3 ∧
      symPrincipalQuantum (by omega : 2 ≤ 2) k = 2 := by
  intro k
  have hempty : Finset.univ.filter (fun i : Fin 2 ↦ 2 ≤ i.val) = ∅ := by
    ext i; simp; omega
  have hl : symOrbitalDeg k = 1 := by
    rw [symOrbitalDeg_eq_sum_filter (by omega), hempty, Finset.sum_empty, add_zero]; rfl
  rw [symPrincipalQuantum_def, hl, hempty, Finset.sum_empty]; simp [k]

/-- Energy level `E_n = -\gamma^2 / (2(c_g + n + (N - 3)/2)^2)` (`\eqref{En}`). -/
noncomputable def energyLevel (N : ℕ) (g γ : ℝ) (n : ℕ) : ℝ :=
  -(γ ^ 2) / (2 * (calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2) ^ 2)
theorem energyLevel_def (N : ℕ) (g γ : ℝ) (n : ℕ) : energyLevel N g γ n =
    -(γ ^ 2) / (2 * (calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2) ^ 2) := by
  rw [energyLevel]
theorem energyLevel_neg {N : ℕ} {g γ : ℝ} {n : ℕ} (hγ : γ ≠ 0)
    (hden : calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2 ≠ 0) :
    energyLevel N g γ n < 0 := by
  rw [energyLevel_def, neg_div, neg_lt_zero]
  exact div_pos (sq_pos_of_ne_zero hγ) (mul_pos two_pos (sq_pos_of_ne_zero hden))

/-- Equidistant eigenvalue `\gamma_n = \sqrt{-2E}(c_g + n + (N - 3)/2)` (`\eqref{gn}`). -/
noncomputable def gammaEigval (N : ℕ) (g E : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (-2 * E) * (calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2)
theorem gammaEigval_def (N : ℕ) (g E : ℝ) (n : ℕ) : gammaEigval N g E n =
    Real.sqrt (-2 * E) * (calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2) := by
  rw [gammaEigval]
theorem sqrt_neg_two_mul_energyLevel {N : ℕ} {g γ : ℝ} {n : ℕ} (hγ : 0 ≤ γ)
    (hden : 0 < calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2) :
    Real.sqrt (-2 * energyLevel N g γ n) =
      γ / (calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2) := by
  rw [energyLevel_def, show -2 * (-(γ ^ 2) / (2 * (calogeroCoupling N g + (n : ℝ) +
    ((N : ℝ) - 3) / 2) ^ 2)) = (γ / (calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2)) ^ 2
    by field_simp [hden.ne'], Real.sqrt_sq (div_nonneg hγ hden.le)]
/-- Equivalence of `\eqref{En}` and `\eqref{gn}` (`dynCoul-archiv-final.tex:1108-1109`). -/
theorem gammaEigval_energyLevel {N : ℕ} {g γ : ℝ} {n : ℕ} (hγ : 0 ≤ γ)
    (hden : 0 < calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2) :
    gammaEigval N g (energyLevel N g γ n) n = γ := by
  rw [gammaEigval_def, sqrt_neg_two_mul_energyLevel hγ hden, div_mul_cancel₀ _ hden.ne']
theorem gammaEigval_eq_sqrt_mul_alphaQuantum (N : ℕ) (g E : ℝ) (l k : ℕ) :
    gammaEigval N g E (principalQuantum l k) =
      Real.sqrt (-2 * E) * (alphaQuantum N g l + (k : ℝ) + 1 / 2) := by
  rw [gammaEigval_def, principalQuantum_def, alphaQuantum_def]; congr 1; push_cast; ring

/-! ### Angular and Conformal Casimir Eigenvalues and Unit-Sphere Separation -/

private lemma confCasimir_eq_angHamOp_add_aux (N : ℕ) (g : ℝ) :
    confCasimir N g = angHamOp N g + (((N : ℂ) - 1) * ((N : ℂ) - 3) / 4) • 1 := by
  rw [confCasimir_eq_radSq_momSq_add_euler_shift, angHamOp_eq_radSq_momSq_add_euler]

private lemma angHamOp_of_momSq_euler {N : ℕ} {g : ℝ} {l : ℕ} {Φ : RegFun N}
    (hπ : momSqOp N g Φ = 0)
    (heul : eulerOp N Φ = ((calogeroCoupling N g + (l : ℝ) : ℝ) : ℂ) • Φ) :
    angHamOp N g Φ = (angEigval N g l : ℂ) • Φ := by
  rw [angHamOp_eq_radSq_momSq_add_euler, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, hπ, map_zero, map_zero, zero_add, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.smul_apply, one_apply_eq_self, heul, ← add_smul, map_smul, heul, smul_smul,
    angEigval_def]
  congr 1; push_cast; ring

/-- Angular Schrödinger equation `H_Ω(\phi h_m) = \mathcal{E}_l \phi h_m` (`\eqref{phihn}`). -/
theorem angHamOp_calogeroJastrow_mul_deformedHarmonicFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    angHamOp N g (calogeroJastrowFun N g * deformedHarmonicFun N g m) =
      (angEigval N g (∑ i : Fin N, m i) : ℂ) •
        (calogeroJastrowFun N g * deformedHarmonicFun N g m) :=
  angHamOp_of_momSq_euler (momSqOp_calogeroJastrow_mul_deformedHarmonicFun N g m)
    (eulerOp_calogeroJastrow_mul_deformedHarmonicFun N g m)

/-- Symmetrized angular Schrödinger equation `H_Ω(\phi h^{\mathrm{sym}}_k) = \mathcal{E}_l
\phi h^{\mathrm{sym}}_k` (`\eqref{phihns}`). -/
theorem angHamOp_calogeroJastrow_mul_symDeformedHarmonicFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    angHamOp N g (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) =
      (angEigval N g (symOrbitalDeg k) : ℂ) •
        (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) :=
  angHamOp_of_momSq_euler (momSqOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k)
    (eulerOp_calogeroJastrow_mul_symDeformedHarmonicFun N g k)

theorem confCasimir_calogeroJastrow_mul_deformedHarmonicFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    confCasimir N g (calogeroJastrowFun N g * deformedHarmonicFun N g m) =
      ((alphaQuantum N g (∑ i : Fin N, m i) ^ 2 - 1 / 4 : ℝ) : ℂ) •
        (calogeroJastrowFun N g * deformedHarmonicFun N g m) := by
  rw [confCasimir_eq_angHamOp_add_aux, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, angHamOp_calogeroJastrow_mul_deformedHarmonicFun, ← add_smul,
    ← angEigval_add_dim_shift N g (∑ i : Fin N, m i)]
  congr 1; push_cast; ring

theorem confCasimir_calogeroJastrow_mul_symDeformedHarmonicFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    confCasimir N g (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) =
      ((alphaQuantum N g (symOrbitalDeg k) ^ 2 - 1 / 4 : ℝ) : ℂ) •
        (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) := by
  rw [confCasimir_eq_angHamOp_add_aux, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, angHamOp_calogeroJastrow_mul_symDeformedHarmonicFun, ← add_smul,
    ← angEigval_add_dim_shift N g (symOrbitalDeg k)]
  congr 1; push_cast; ring

theorem commOp_angHamOp_radPowOp (N : ℕ) (g α : ℝ) :
    commOp (angHamOp N g) (radPowOp N α) = 0 := by
  have hL : commOp (angMomSqOp N g) (radPowOp N α) = 0 := by
    rw [angMomSqOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← commOp_def, commOp_mul_left, commOp_dunklAngMomOp_radPowOp, mul_zero, zero_mul,
        add_zero]
  rw [angHamOp_def, commOp_add_left, hL, zero_add, commOp_mul_left, commOp_sub_left,
    commOp_exchangeSumOp_radPowOp, commOp_smul_left, commOp_one_left, smul_zero, sub_zero,
    zero_mul, mul_zero, add_zero]

theorem commOp_confCasimir_radPowOp (N : ℕ) (g α : ℝ) :
    commOp (confCasimir N g) (radPowOp N α) = 0 := by
  rw [confCasimir_eq_angHamOp_add_aux, commOp_add_left, commOp_angHamOp_radPowOp, commOp_smul_left,
    commOp_one_left, smul_zero, add_zero]

private lemma regFun_eq_of_comm_radPowOp {N : ℕ} {A : Op N} {α : ℝ}
    (h : commOp A (radPowOp N α) = 0) (f : RegFun N) :
    A (radPowFun N α * f) = radPowFun N α * A f := by
  have hc := congrArg (fun X : Op N ↦ X f) h
  rw [commOp_apply, LinearMap.zero_apply, sub_eq_zero] at hc
  have hr (u : RegFun N) : radPowOp N α u = radPowFun N α * u := by
    apply RegFun.ext_mem; intro x hx
    rw [radPowOp_apply_of_mem α u hx, RegFun.extend_mul, radPowFun_apply_of_mem α hx]
  simpa [hr] using hc

/-- Unit-sphere normalized deformed harmonic `\phi(u) h_m(u)` with `u_i = x_i / r`. -/
noncomputable def angHarmFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) : RegFun N :=
  radPowFun N (-(calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ))) *
    (calogeroJastrowFun N g * deformedHarmonicFun N g m)
theorem angHarmFun_def (N : ℕ) (g : ℝ) (m : Fin N → ℕ) : angHarmFun N g m =
    radPowFun N (-(calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ))) *
      (calogeroJastrowFun N g * deformedHarmonicFun N g m) := by rw [angHarmFun]

/-- Unit-sphere normalized symmetrized deformed harmonic `\phi(u) h^{\mathrm{sym}}_k(u)`. -/
noncomputable def symAngHarmFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) : RegFun N :=
  radPowFun N (-(calogeroCoupling N g + (symOrbitalDeg k : ℝ))) *
    (calogeroJastrowFun N g * symDeformedHarmonicFun N g k)
theorem symAngHarmFun_def (N : ℕ) (g : ℝ) (k : Fin N → ℕ) : symAngHarmFun N g k =
    radPowFun N (-(calogeroCoupling N g + (symOrbitalDeg k : ℝ))) *
      (calogeroJastrowFun N g * symDeformedHarmonicFun N g k) := by rw [symAngHarmFun]

private lemma card_pairs_lt (N : ℕ) :
    ((∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card : ℕ) : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hsplit (i : Fin N) : (Finset.univ.erase i).card =
      (Finset.univ.filter (fun j : Fin N ↦ i < j)).card +
        (Finset.univ.filter (fun j : Fin N ↦ j < i)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ↦ lt_asymm)]
    congr 1; ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact (ne_iff_lt_or_gt).trans or_comm
  have hswap : (∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ j < i)).card) =
      ∑ i : Fin N, (Finset.univ.filter (fun j : Fin N ↦ i < j)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hsplit i)
  have htot : (∑ i : Fin N, (Finset.univ.erase i).card) = N * (N - 1) := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
  rw [htot, Finset.sum_add_distrib, hswap, ← two_mul] at hs
  have hr := congrArg ((↑) : ℕ → ℝ) hs.symm; push_cast at hr
  cases N with | zero => simp | succ n => push_cast at hr ⊢; linarith

private lemma calogeroJastrowFun_smul {N : ℕ} (g : ℝ) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (calogeroJastrowFun N g).extend (t • x) =
      ((t ^ calogeroCoupling N g : ℝ) : ℂ) * (calogeroJastrowFun N g).extend x := by
  rw [calogeroJastrowFun_apply_of_mem g (mem_regDomain_smul hx ht.ne'),
    calogeroJastrowFun_apply_of_mem g hx, ← Complex.ofReal_mul]; congr 1
  have hprod : (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        |(t • x) i - (t • x) j| ^ g) =
      (∏ i : Fin N, ∏ _j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), t ^ g) *
        (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), |x i - x j| ^ g) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
  have hsum_rpow (S : Finset (Fin N)) (u : Fin N → ℝ) :
      (∏ i ∈ S, t ^ u i) = t ^ ∑ i ∈ S, u i := by
    classical induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, Real.rpow_add ht]
  rw [hprod]; congr 1
  simp_rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  rw [hsum_rpow, ← Finset.mul_sum, ← Nat.cast_sum, card_pairs_lt, calogeroCoupling_def]
  congr 1; ring

private lemma mvPolyRegFun_smul_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous d) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) :
    (mvPolyRegFun N P).extend (t • x) = (t : ℂ) ^ d * (mvPolyRegFun N P).extend x := by
  rw [mvPolyRegFun_apply_of_mem P (mem_regDomain_smul hx ht.ne'), mvPolyRegFun_apply_of_mem P hx,
    MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i : Fin N, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP (MvPolynomial.mem_support_iff.mp hm)
  simp_rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]; ring

private lemma scaled_product_smul_invariant {N : ℕ} (g : ℝ) (d : ℕ) (Φ : RegFun N)
    (hΦ : ∀ {t : ℝ} {x : EuclideanSpace ℝ (Fin N)}, 0 < t → x ∈ regDomain N →
      Φ.extend (t • x) = ((t ^ (calogeroCoupling N g + (d : ℝ)) : ℝ) : ℂ) * Φ.extend x)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    (radPowFun N (-(calogeroCoupling N g + (d : ℝ))) * Φ).extend (t • x) =
      (radPowFun N (-(calogeroCoupling N g + (d : ℝ))) * Φ).extend x := by
  by_cases hx : x ∈ regDomain N
  · rw [RegFun.extend_mul, RegFun.extend_mul, radPowFun_apply_of_mem _ (mem_regDomain_smul hx
      ht.ne'), radPowFun_apply_of_mem _ hx, norm_smul, Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_nonneg x), hΦ ht hx, Complex.ofReal_mul, mul_assoc,
      mul_left_comm ((‖x‖ ^ (-(calogeroCoupling N g + (d : ℝ))) : ℝ) : ℂ), ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
      Complex.ofReal_one, one_mul]
  · have hnot : t • x ∉ regDomain N := fun hmem ↦ hx (by
      simpa [smul_smul, (inv_mul_cancel₀ ht.ne')] using
        mem_regDomain_smul hmem (inv_ne_zero ht.ne'))
    rw [RegFun.extend_apply_of_notMem _ hnot, RegFun.extend_apply_of_notMem _ hx]

private lemma unitSphere_scaled_eq {N : ℕ} (α : ℝ) (Φ : RegFun N)
    {x : EuclideanSpace ℝ (Fin N)}
    (hsmul : ∀ {t : ℝ}, 0 < t →
      (radPowFun N (-α) * Φ).extend (t • x) = (radPowFun N (-α) * Φ).extend x)
    (hx : x ∈ regDomain N) : (radPowFun N (-α) * Φ).extend x = Φ.extend (‖x‖⁻¹ • x) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
  rw [← hsmul (inv_pos.mpr hnorm_pos), RegFun.extend_mul,
    radPowFun_apply_of_mem _ (mem_regDomain_smul hx (inv_ne_zero hnorm_pos.ne')), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne',
    Real.one_rpow, Complex.ofReal_one, one_mul]

/-- Positive radial scaling invariance `angHarmFun N g m (t • x) = angHarmFun N g m x` (`t > 0`). -/
theorem angHarmFun_smul {N : ℕ} (g : ℝ) (m : Fin N → ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) :
    (angHarmFun N g m).extend (t • x) = (angHarmFun N g m).extend x := by
  rw [angHarmFun_def]
  obtain ⟨P, hP_hom, hP_eq⟩ := deformedHarmonicFun_eq_mvPolyRegFun N g m
  refine scaled_product_smul_invariant g (∑ i : Fin N, m i) _ (fun {s} {y} hs hy ↦ ?_) ht x
  rw [RegFun.extend_mul, RegFun.extend_mul, calogeroJastrowFun_smul g hs hy, hP_eq,
    mvPolyRegFun_smul_of_isHomogeneous hP_hom hs hy, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    Real.rpow_add hs, Complex.ofReal_mul]; ring

/-- Unit-sphere evaluation `angHarmFun N g m x = (φ * h_m)(x / ‖x‖)` (`\eqref{psik'}`). -/
theorem angHarmFun_eq_unitSphere {N : ℕ} (g : ℝ) (m : Fin N → ℕ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) :
    (angHarmFun N g m).extend x =
      (calogeroJastrowFun N g * deformedHarmonicFun N g m).extend (‖x‖⁻¹ • x) := by
  rw [angHarmFun_def]
  exact unitSphere_scaled_eq _ _ (fun ht ↦ by
    rw [← angHarmFun_def]; exact angHarmFun_smul g m ht x) hx

/-- Positive radial scaling invariance `symAngHarmFun N g k (t • x) = symAngHarmFun N g k x`. -/
theorem symAngHarmFun_smul {N : ℕ} (g : ℝ) (k : Fin N → ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin N)) :
    (symAngHarmFun N g k).extend (t • x) = (symAngHarmFun N g k).extend x := by
  rw [symAngHarmFun_def]
  obtain ⟨P, hP_hom, _, hP_eq⟩ := symDeformedHarmonicFun_eq_mvPolyRegFun N g k
  refine scaled_product_smul_invariant g (symOrbitalDeg k) _ (fun {s} {y} hs hy ↦ ?_) ht x
  rw [RegFun.extend_mul, RegFun.extend_mul, calogeroJastrowFun_smul g hs hy, hP_eq,
    mvPolyRegFun_smul_of_isHomogeneous hP_hom hs hy, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    Real.rpow_add hs, Complex.ofReal_mul]; ring

/-- Unit-sphere evaluation `symAngHarmFun N g k x = (φ * h^{sym}_k)(x / ‖x‖)`. -/
theorem symAngHarmFun_eq_unitSphere {N : ℕ} (g : ℝ) (k : Fin N → ℕ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) :
    (symAngHarmFun N g k).extend x =
      (calogeroJastrowFun N g * symDeformedHarmonicFun N g k).extend (‖x‖⁻¹ • x) := by
  rw [symAngHarmFun_def]
  exact unitSphere_scaled_eq _ _ (fun ht ↦ by
    rw [← symAngHarmFun_def]; exact symAngHarmFun_smul g k ht x) hx

theorem symAngHarmFun_isSymmetric (N : ℕ) (g : ℝ) (k : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    permOp σ (symAngHarmFun N g k) = symAngHarmFun N g k := by
  apply RegFun.ext_mem; intro x hx
  rw [permOp_apply, symAngHarmFun_def, RegFun.extend_mul, RegFun.extend_mul, RegFun.extend_mul,
    RegFun.extend_mul, radPowFun_apply_of_mem _ (mem_regDomain_permVec hx σ⁻¹),
    radPowFun_apply_of_mem _ hx, norm_permVec, ← permOp_apply, permOp_calogeroJastrowFun,
    ← permOp_apply, symDeformedHarmonicFun_isSymmetric]

theorem angHamOp_angHarmFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    angHamOp N g (angHarmFun N g m) =
      (angEigval N g (∑ i : Fin N, m i) : ℂ) • angHarmFun N g m := by
  rw [angHarmFun_def, regFun_eq_of_comm_radPowOp (commOp_angHamOp_radPowOp N g _),
    angHamOp_calogeroJastrow_mul_deformedHarmonicFun, mul_smul_comm]

theorem angHamOp_symAngHarmFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    angHamOp N g (symAngHarmFun N g k) =
      (angEigval N g (symOrbitalDeg k) : ℂ) • symAngHarmFun N g k := by
  rw [symAngHarmFun_def, regFun_eq_of_comm_radPowOp (commOp_angHamOp_radPowOp N g _),
    angHamOp_calogeroJastrow_mul_symDeformedHarmonicFun, mul_smul_comm]

/-- Conformal Casimir eigenvalue `K^2 (\phi(u) h_m(u)) = (\alpha_l^2 - 1/4) \phi(u) h_m(u)`
(`\eqref{Ksq-hn}`). -/
theorem confCasimir_angHarmFun (N : ℕ) (g : ℝ) (m : Fin N → ℕ) :
    confCasimir N g (angHarmFun N g m) =
      ((alphaQuantum N g (∑ i : Fin N, m i) ^ 2 - 1 / 4 : ℝ) : ℂ) • angHarmFun N g m := by
  rw [angHarmFun_def, regFun_eq_of_comm_radPowOp (commOp_confCasimir_radPowOp N g _),
    confCasimir_calogeroJastrow_mul_deformedHarmonicFun, mul_smul_comm]

theorem confCasimir_symAngHarmFun (N : ℕ) (g : ℝ) (k : Fin N → ℕ) :
    confCasimir N g (symAngHarmFun N g k) =
      ((alphaQuantum N g (symOrbitalDeg k) ^ 2 - 1 / 4 : ℝ) : ℂ) • symAngHarmFun N g k := by
  rw [symAngHarmFun_def, regFun_eq_of_comm_radPowOp (commOp_confCasimir_radPowOp N g _),
    confCasimir_calogeroJastrow_mul_symDeformedHarmonicFun, mul_smul_comm]

/-! ### Smooth Radial Functions and Operator Reductions -/

/-- Composition of a smooth function on `(0, ∞)` with Euclidean norm on `regDomain N`. -/
theorem contDiffOn_radFun_comp {N : ℕ} {F : ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ F ‖x‖) (regDomain N) :=
  hF.comp (fun _ hx ↦ (contDiffAt_norm (n := ∞) ℝ
    (mem_regDomain_iff.mp hx).1).contDiffWithinAt) fun _ hx ↦
      norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1

/-- Smooth radial `RegFun N` obtained from `F : ℝ → ℂ` smooth on `(0, ∞)` via `x ↦ F ‖x‖`. -/
noncomputable def radFunOf (N : ℕ) (F : ℝ → ℂ) (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) : RegFun N :=
  mkRegFun (fun x ↦ F ‖x‖) (contDiffOn_radFun_comp hF)
theorem radFunOf_def (N : ℕ) (F : ℝ → ℂ) (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) :
    radFunOf N F hF = mkRegFun (fun x ↦ F ‖x‖) (contDiffOn_radFun_comp hF) := by rw [radFunOf]
theorem radFunOf_apply_of_mem (N : ℕ) (F : ℝ → ℂ) (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (radFunOf N F hF).extend x = F ‖x‖ := by
  rw [radFunOf_def, mkRegFun_apply_of_mem _ _ hx]

theorem swapOp_radFunOf_mul {N : ℕ} (i j : Fin N) (F : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (f : RegFun N) :
    swapOp i j (radFunOf N F hF * f) = radFunOf N F hF * swapOp i j f := by
  apply RegFun.ext_mem; intro x hx
  rw [swapOp_apply, RegFun.extend_mul, RegFun.extend_mul,
    radFunOf_apply_of_mem N F hF (mem_regDomain_swapVec hx i j), radFunOf_apply_of_mem N F hF hx,
    norm_swapVec, swapOp_apply]

theorem permOp_radFunOf_mul {N : ℕ} (σ : Equiv.Perm (Fin N)) (F : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (f : RegFun N) :
    permOp σ (radFunOf N F hF * f) = radFunOf N F hF * permOp σ f := by
  apply RegFun.ext_mem; intro x hx
  rw [permOp_apply, RegFun.extend_mul, RegFun.extend_mul,
    radFunOf_apply_of_mem N F hF (mem_regDomain_permVec hx σ⁻¹), radFunOf_apply_of_mem N F hF hx,
    norm_permVec, permOp_apply]

private lemma contDiffOn_inv_mul_Ioi {F : ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ) * F r) (Set.Ioi 0) :=
  (Complex.ofRealCLM.contDiff.contDiffOn.comp (contDiffOn_id.inv fun _ hr ↦ ne_of_gt hr)
    (Set.mapsTo_univ _ _)).mul hF

private lemma pderivOp_radFunOf_eq {N : ℕ} (i : Fin N) (F F' : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (hF' : ContDiffOn ℝ ∞ F' (Set.Ioi 0))
    (hd : ∀ r > 0, HasDerivAt F (F' r) r) :
    pderivOp i (radFunOf N F hF) = coordOp i (radInvOp N (radFunOf N F' hF')) := by
  apply RegFun.ext_mem; intro x hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1
  have hnsq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := (1 / 2 : ℝ))
    (Or.inl (pow_pos hnorm_pos 2).ne')).congr_fderiv (show _ = (‖x‖⁻¹ : ℝ) • innerSL ℝ x by
      ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [show (‖x‖ ^ 2) ^ ((1 / 2 : ℝ) - 1) = ‖x‖⁻¹ by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnorm_pos.le]; push_cast
        rw [show (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by ring, Real.rpow_neg_one]]; ring)
  have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖)
      ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := hnsq.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y ↦ by
      dsimp only; rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]; norm_num)
  rw [pderivOp_eq_of_eqOn i hx (fun _ hy ↦ radFunOf_apply_of_mem N F hF hy)
      (((hd ‖x‖ hnorm_pos).hasFDerivAt).comp x hnorm_fd),
    coordOp_apply, radInvOp_apply_of_mem _ hx, radFunOf_apply_of_mem N F' hF' hx]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, innerSL_apply_apply, inner_basisVec_right, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv]
  ring

theorem dunklOp_radFunOf_mul {N : ℕ} (g : ℝ) (i : Fin N) (F F' : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (hF' : ContDiffOn ℝ ∞ F' (Set.Ioi 0))
    (hd : ∀ r > 0, HasDerivAt F (F' r) r) (f : RegFun N) :
    dunklOp g i (radFunOf N F hF * f) =
      coordOp i (radInvOp N (radFunOf N F' hF') * f) + radFunOf N F hF * dunklOp g i f := by
  have hmul_c (a : RegFun N) : coordOp i a * f = coordOp i (a * f) := by
    apply RegFun.ext_mem; intro x _; simp; ring
  have htail : (∑ j ∈ Finset.univ.erase i, invDiffOp i j (swapOp i j (radFunOf N F hF * f))) =
      radFunOf N F hF * ∑ j ∈ Finset.univ.erase i, invDiffOp i j (swapOp i j f) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [swapOp_radFunOf_mul]
    apply RegFun.ext_mem; intro x hx
    rw [invDiffOp_apply_of_mem (Finset.mem_erase.mp hj).1.symm _ hx, RegFun.extend_mul,
      RegFun.extend_mul, invDiffOp_apply_of_mem (Finset.mem_erase.mp hj).1.symm _ hx]
    ring
  rw [dunklOp_def, LinearMap.sub_apply, LinearMap.sub_apply, pderivOp_mulReg,
    pderivOp_radFunOf_eq i F F' hF hF' hd, hmul_c, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]
  simp_rw [mul_apply_eq_comp]; rw [htail, mul_sub, mul_smul_comm]; abel

theorem eulerOp_radFunOf_mul {N : ℕ} (F F' : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (hF' : ContDiffOn ℝ ∞ F' (Set.Ioi 0))
    (hd : ∀ r > 0, HasDerivAt F (F' r) r) (f : RegFun N) :
    eulerOp N (radFunOf N F hF * f) =
      radOp N (radFunOf N F' hF') * f + radFunOf N F hF * eulerOp N f := by
  have heul_mul : eulerOp N (radFunOf N F hF * f) =
      eulerOp N (radFunOf N F hF) * f + radFunOf N F hF * eulerOp N f := by
    rw [eulerOp_def, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, pderivOp_mulReg, map_add]
    congr 1 <;> (apply RegFun.ext_mem; intro x _; simp; ring)
  rw [heul_mul]; congr 1
  rw [eulerOp_def, LinearMap.sum_apply]
  simp_rw [mul_apply_eq_comp, pderivOp_radFunOf_eq _ F F' hF hF' hd]
  have hsum : (∑ i : Fin N, coordOp i (coordOp i (radInvOp N (radFunOf N F' hF')))) =
      (∑ i : Fin N, coordOp i * coordOp i) (radInvOp N (radFunOf N F' hF')) := by
    rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_apply_eq_comp]
  rw [hsum, ← radOp_sq_eq_sum_coordOp_sq, mul_apply_eq_comp]
  apply RegFun.ext_mem; intro x hx
  have hr_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr
    (mem_regDomain_iff.mp hx).1).ne'
  rw [RegFun.extend_mul, RegFun.extend_mul, radOp_apply_of_mem _ hx, radOp_apply_of_mem _ hx,
    radInvOp_apply_of_mem _ hx, radFunOf_apply_of_mem N F' hF' hx, radOp_apply_of_mem _ hx,
    radFunOf_apply_of_mem N F' hF' hx]
  push_cast; field_simp

/-- Radial-angular Dunkl Laplacian decomposition:
`π^2 (F(r) f) = F(r) π^2 f - F''(r) f - r^{-1} F'(r) (2 r∂_r f + (N - 1) f)`. -/
theorem momSqOp_radFunOf_mul {N : ℕ} (g : ℝ) (F F' F'' : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (hF' : ContDiffOn ℝ ∞ F' (Set.Ioi 0))
    (hF'' : ContDiffOn ℝ ∞ F'' (Set.Ioi 0))
    (hd1 : ∀ r > 0, HasDerivAt F (F' r) r) (hd2 : ∀ r > 0, HasDerivAt F' (F'' r) r)
    (f : RegFun N) :
    momSqOp N g (radFunOf N F hF * f) =
      radFunOf N F hF * momSqOp N g f -
        (radFunOf N F'' hF'' * f +
          radInvOp N (radFunOf N F' hF') * ((2 : ℂ) • eulerOp N f + ((N : ℂ) - 1) • f)) := by
  let G : ℝ → ℂ := fun r ↦ ((r⁻¹ : ℝ) : ℂ) * F' r
  have hG : ContDiffOn ℝ ∞ G (Set.Ioi 0) := contDiffOn_inv_mul_Ioi hF'
  let G' : ℝ → ℂ := fun r ↦ ((r⁻¹ : ℝ) : ℂ) * (F'' r - ((r⁻¹ : ℝ) : ℂ) * F' r)
  have hG' : ContDiffOn ℝ ∞ G' (Set.Ioi 0) :=
    contDiffOn_inv_mul_Ioi (hF''.sub (contDiffOn_inv_mul_Ioi hF'))
  have hdG : ∀ r > 0, HasDerivAt G (G' r) r := fun r hr ↦ by
    have hinv : HasDerivAt (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) ((-(r ^ 2)⁻¹ : ℝ) : ℂ) r :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_inv hr.ne')).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine (hinv.mul (hd2 r hr)).congr_deriv ?_
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp only [G']; push_cast; field_simp; ring
  let H : ℝ → ℂ := fun r ↦ ((r⁻¹ : ℝ) : ℂ) * G' r
  have hH : ContDiffOn ℝ ∞ H (Set.Ioi 0) := contDiffOn_inv_mul_Ioi hG'
  have hR_G : radFunOf N G hG = radInvOp N (radFunOf N F' hF') := by
    apply RegFun.ext_mem; intro x hx
    rw [radFunOf_apply_of_mem N G hG hx, radInvOp_apply_of_mem _ hx,
      radFunOf_apply_of_mem N F' hF' hx]
  have hR_H : radInvOp N (radFunOf N G' hG') = radFunOf N H hH := by
    apply RegFun.ext_mem; intro x hx
    rw [radInvOp_apply_of_mem _ hx, radFunOf_apply_of_mem N G' hG' hx,
      radFunOf_apply_of_mem N H hH hx]
  have hex_comm (i : Fin N) (u : RegFun N) :
      exchangeMatOp g i i (radFunOf N G hG * u) = radFunOf N G hG * exchangeMatOp g i i u := by
    rw [exchangeMatOp_def, ite_eq_left rfl, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.smul_apply, LinearMap.sum_apply, mul_add, mul_smul_comm, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ swapOp_radFunOf_mul i k G hG u
  have hterm (i : Fin N) :
      (dunklOp g i * dunklOp g i) (radFunOf N F hF * f) =
        (coordOp i * coordOp i) (radFunOf N H hH * f) +
          (2 : ℂ) • (radFunOf N G hG * (coordOp i * dunklOp g i) f) +
          radFunOf N G hG * exchangeMatOp g i i f +
          radFunOf N F hF * (dunklOp g i * dunklOp g i) f := by
    have hcomm := congrArg (fun A : Op N ↦ A (radFunOf N G hG * f)) (commOp_dunklOp_coordOp g i i)
    rw [commOp_apply, sub_eq_iff_eq_add] at hcomm
    have hmul_c (u : RegFun N) : coordOp i (radInvOp N (radFunOf N F' hF') * u) =
        radInvOp N (radFunOf N F' hF') * coordOp i u := by
      apply RegFun.ext_mem; intro x _; simp; ring
    rw [mul_apply_eq_comp, dunklOp_radFunOf_mul g i F F' hF hF' hd1 f, map_add, ← hR_G, hcomm,
      dunklOp_radFunOf_mul g i G G' hG hG' hdG f, hR_H, map_add, hex_comm,
      dunklOp_radFunOf_mul g i F F' hF hF' hd1 (dunklOp g i f), hR_G, hmul_c,
      ← mul_apply_eq_comp (coordOp i) (coordOp i), mul_apply_eq_comp (coordOp i) (dunklOp g i),
      two_smul ℂ]
    abel
  have hH_eq : (radOp N * radOp N) (radFunOf N H hH * f) =
      radFunOf N F'' hF'' * f - radFunOf N G hG * f := by
    apply RegFun.ext_mem; intro x hx
    have hr_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr
      (mem_regDomain_iff.mp hx).1).ne'
    rw [mul_apply_eq_comp, radOp_apply_of_mem _ hx, radOp_apply_of_mem _ hx, RegFun.extend_mul,
      radFunOf_apply_of_mem N H hH hx, RegFun.extend_sub, RegFun.extend_mul, RegFun.extend_mul,
      radFunOf_apply_of_mem N F'' hF'' hx, radFunOf_apply_of_mem N G hG hx]
    dsimp only [H, G', G]; push_cast; field_simp
  have hneg : (∑ i : Fin N, (dunklOp g i * dunklOp g i) f) = -momSqOp N g f := by
    rw [momSqOp_eq_neg_sum_dunklOp_sq, LinearMap.neg_apply, LinearMap.sum_apply, neg_neg]
  rw [momSqOp_eq_neg_sum_dunklOp_sq, LinearMap.neg_apply, LinearMap.sum_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
    ← LinearMap.sum_apply, ← radOp_sq_eq_sum_coordOp_sq, hH_eq, sum_coordOp_mul_dunklOp,
    sum_exchangeMatOp_diag, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self]
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, hneg, hR_G, mul_add, mul_sub, mul_neg,
    mul_smul_comm, smul_add]; module

/-! ### Stationary Wave Functions, Separation of Variables, and Non-Vanishing -/

/-- Smoothness of the radial mode `(2κr)^β e^{-κr} L_k^{(a)}(2κr)` on `regDomain N`. -/
theorem contDiffOn_radialModeRaw (κ β a : ℝ) (k N : ℕ) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦
      (((2 * κ * ‖x‖) ^ β * Real.exp (-(κ * ‖x‖)) *
        (Polynomial.genLaguerre ℝ a k).eval (2 * κ * ‖x‖) : ℝ) : ℂ)) (regDomain N) := by
  by_cases hκ : κ = 0
  · subst hκ
    exact (contDiffOn_const (c := (((0 : ℝ) ^ β * 1 *
      (Polynomial.genLaguerre ℝ a k).eval 0 : ℝ) : ℂ))).congr fun _ _ ↦ by simp
  · refine Complex.ofRealCLM.contDiff.contDiffOn.comp (fun x hx ↦ ?_) (Set.mapsTo_univ _ _)
    have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) x :=
      contDiffAt_norm ℝ (mem_regDomain_iff.mp hx).1
    have hlin : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ 2 * κ * ‖y‖) x :=
      (contDiffAt_const (c := 2 * κ)).mul hnorm
    have hne : 2 * κ * ‖x‖ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hκ)
      (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
    have hpow := (Real.contDiffAt_rpow_const_of_ne (p := β) hne).comp x hlin
    have hexp := Real.contDiff_exp.contDiffAt.comp x ((contDiffAt_const (c := κ)).mul hnorm).neg
    have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ (Polynomial.genLaguerre ℝ a k).eval t) := by
      simp_rw [Polynomial.eval_eq_sum_range]
      exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
    exact ((hpow.mul hexp).mul (hpoly.contDiffAt.comp x hlin)).contDiffWithinAt

/-- Radial wave-function factor `(2κr)^β e^{-κr} L_k^{(a)}(2κr)` on `regDomain N`. -/
noncomputable def radialModeFun (κ β a : ℝ) (k N : ℕ) : RegFun N :=
  mkRegFun (fun x : EuclideanSpace ℝ (Fin N) ↦
    (((2 * κ * ‖x‖) ^ β * Real.exp (-(κ * ‖x‖)) *
      (Polynomial.genLaguerre ℝ a k).eval (2 * κ * ‖x‖) : ℝ) : ℂ))
    (contDiffOn_radialModeRaw κ β a k N)
theorem radialModeFun_def (κ β a : ℝ) (k N : ℕ) : radialModeFun κ β a k N =
    mkRegFun (fun x : EuclideanSpace ℝ (Fin N) ↦
      (((2 * κ * ‖x‖) ^ β * Real.exp (-(κ * ‖x‖)) *
        (Polynomial.genLaguerre ℝ a k).eval (2 * κ * ‖x‖) : ℝ) : ℂ))
      (contDiffOn_radialModeRaw κ β a k N) := by rw [radialModeFun]
theorem radialModeFun_apply_of_mem (κ β a : ℝ) (k N : ℕ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ regDomain N) :
    (radialModeFun κ β a k N).extend x =
      (((2 * κ * ‖x‖) ^ β * Real.exp (-(κ * ‖x‖)) *
        (Polynomial.genLaguerre ℝ a k).eval (2 * κ * ‖x‖) : ℝ) : ℂ) := by
  rw [radialModeFun_def, mkRegFun_apply_of_mem _ _ hx]

/-- Stationary Calogero--Coulomb wave function `\Psi_{m_1\dots m_N, k}(x)`
(`\eqref{psik'}`, `\eqref{rhoE}`). -/
noncomputable def waveFun (N : ℕ) (g E : ℝ) (m : Fin N → ℕ) (k : ℕ) : RegFun N :=
  radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ))
    (2 * alphaQuantum N g (∑ i : Fin N, m i)) k N * angHarmFun N g m
theorem waveFun_def (N : ℕ) (g E : ℝ) (m : Fin N → ℕ) (k : ℕ) : waveFun N g E m k =
    radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ))
      (2 * alphaQuantum N g (∑ i : Fin N, m i)) k N * angHarmFun N g m := by rw [waveFun]

/-- Symmetrized bosonic stationary wave function `\Psi^{\mathrm{sym}}_{k_r; k_1 k_3\dots k_N}(x)`
(`\eqref{psik'sym}`). -/
noncomputable def symWaveFun (N : ℕ) (g E : ℝ) (k_r : ℕ) (k : Fin N → ℕ) : RegFun N :=
  radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (symOrbitalDeg k : ℝ))
    (2 * alphaQuantum N g (symOrbitalDeg k)) k_r N * symAngHarmFun N g k
theorem symWaveFun_def (N : ℕ) (g E : ℝ) (k_r : ℕ) (k : Fin N → ℕ) : symWaveFun N g E k_r k =
    radialModeFun (Real.sqrt (-2 * E)) (calogeroCoupling N g + (symOrbitalDeg k : ℝ))
      (2 * alphaQuantum N g (symOrbitalDeg k)) k_r N * symAngHarmFun N g k := by rw [symWaveFun]

/-- Indexed bosonic wave function `\Psi^{\mathrm{sym}}_{k_1 k_2 k_3\dots k_N}(x)` with `k_r = k_2`
(`\eqref{psik'sym}`). -/
noncomputable def symWaveFunIndexed {N : ℕ} (hN : 2 ≤ N) (g E : ℝ) (k : Fin N → ℕ) : RegFun N :=
  symWaveFun N g E (k ⟨1, hN⟩) k
theorem symWaveFunIndexed_def {N : ℕ} (hN : 2 ≤ N) (g E : ℝ) (k : Fin N → ℕ) :
    symWaveFunIndexed hN g E k = symWaveFun N g E (k ⟨1, hN⟩) k := by rw [symWaveFunIndexed]

private lemma radPowFun_add_cancel {N : ℕ} (a b : ℝ) (h : a + b = 0) :
    radPowFun N a * radPowFun N b = 1 := by
  apply RegFun.ext_mem; intro x hx
  rw [RegFun.extend_mul, radPowFun_apply_of_mem _ hx, radPowFun_apply_of_mem _ hx,
    RegFun.extend_one_of_mem hx, ← Complex.ofReal_mul,
    ← Real.rpow_add (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1), h, Real.rpow_zero,
    Complex.ofReal_one]

theorem radialModeFun_eq_smul_radPow_zero {κ : ℝ} (hκ : 0 < κ) (β a : ℝ) (k N : ℕ) :
    radialModeFun κ β a k N =
      (((2 * κ) ^ β : ℝ) : ℂ) • (radPowFun N β * radialModeFun κ 0 a k N) := by
  apply RegFun.ext_mem; intro x hx
  rw [radialModeFun_apply_of_mem _ _ _ _ _ hx, RegFun.extend_smul, RegFun.extend_mul,
    radPowFun_apply_of_mem _ hx, radialModeFun_apply_of_mem _ _ _ _ _ hx, Real.rpow_zero, one_mul,
    Real.mul_rpow (by linarith) (norm_nonneg x), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; ring

/-- Equivalence of Cartesian `\eqref{psik}` and spherical `\eqref{psik'}` forms of `\Psi_{m,k}`. -/
theorem waveFun_eq_radialModeFun_zero_mul (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0)
    (m : Fin N → ℕ) (k : ℕ) :
    waveFun N g E m k =
      (((2 * Real.sqrt (-2 * E)) ^ (calogeroCoupling N g + ((∑ i : Fin N, m i : ℕ) : ℝ)) : ℝ) :
        ℂ) • (radialModeFun (Real.sqrt (-2 * E)) 0 (2 * alphaQuantum N g (∑ i : Fin N, m i)) k N *
          (calogeroJastrowFun N g * deformedHarmonicFun N g m)) := by
  rw [waveFun_def, angHarmFun_def, radialModeFun_eq_smul_radPow_zero (Real.sqrt_pos.mpr
    (by linarith)), smul_mul_assoc, mul_assoc, mul_left_comm (radialModeFun _ 0 _ k N),
    ← mul_assoc (radPowFun N _), radPowFun_add_cancel _ _ (add_neg_cancel _), one_mul]

/-- Equivalence of Cartesian and spherical forms of `\Psi^{\mathrm{sym}}`. -/
theorem symWaveFun_eq_radialModeFun_zero_mul (N : ℕ) (g : ℝ) {E : ℝ} (hE : E < 0)
    (k_r : ℕ) (k : Fin N → ℕ) :
    symWaveFun N g E k_r k =
      (((2 * Real.sqrt (-2 * E)) ^ (calogeroCoupling N g + (symOrbitalDeg k : ℝ)) : ℝ) : ℂ) •
        (radialModeFun (Real.sqrt (-2 * E)) 0 (2 * alphaQuantum N g (symOrbitalDeg k)) k_r N *
          (calogeroJastrowFun N g * symDeformedHarmonicFun N g k)) := by
  rw [symWaveFun_def, symAngHarmFun_def, radialModeFun_eq_smul_radPow_zero (Real.sqrt_pos.mpr
    (by linarith)), smul_mul_assoc, mul_assoc, mul_left_comm (radialModeFun _ 0 _ k_r N),
    ← mul_assoc (radPowFun N _), radPowFun_add_cancel _ _ (add_neg_cancel _), one_mul]

/-- Equivalence of `\eqref{rho}` and `\eqref{rhoE}` at `E = E_n`. -/
theorem waveFun_energyLevel_radial_coord {N : ℕ} {g γ : ℝ} {n : ℕ} (hγ : 0 ≤ γ)
    (hden : 0 < calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2)
    (x : EuclideanSpace ℝ (Fin N)) :
    2 * Real.sqrt (-2 * energyLevel N g γ n) * ‖x‖ =
      2 * γ * ‖x‖ / (calogeroCoupling N g + (n : ℝ) + ((N : ℝ) - 3) / 2) := by
  rw [sqrt_neg_two_mul_energyLevel hγ hden]; ring

/-- Bosonic permutation invariance of `symWaveFun`. -/
theorem symWaveFun_isSymmetric (N : ℕ) (g E : ℝ) (k_r : ℕ) (k : Fin N → ℕ)
    (σ : Equiv.Perm (Fin N)) :
    permOp σ (symWaveFun N g E k_r k) = symWaveFun N g E k_r k := by
  apply RegFun.ext_mem; intro x hx
  rw [permOp_apply, symWaveFun_def, RegFun.extend_mul, RegFun.extend_mul,
    radialModeFun_apply_of_mem _ _ _ _ _ (mem_regDomain_permVec hx σ⁻¹),
    radialModeFun_apply_of_mem _ _ _ _ _ hx, norm_permVec, ← permOp_apply,
    symAngHarmFun_isSymmetric]

theorem symWaveFun_swapOp (N : ℕ) (g E : ℝ) (k_r : ℕ) (k : Fin N → ℕ) (i j : Fin N) :
    swapOp i j (symWaveFun N g E k_r k) = symWaveFun N g E k_r k := by
  rw [swapOp_def, symWaveFun_isSymmetric]

theorem symWaveFunIndexed_isSymmetric {N : ℕ} (hN : 2 ≤ N) (g E : ℝ) (k : Fin N → ℕ)
    (σ : Equiv.Perm (Fin N)) :
    permOp σ (symWaveFunIndexed hN g E k) = symWaveFunIndexed hN g E k := by
  rw [symWaveFunIndexed_def, symWaveFun_isSymmetric]

theorem calogeroJastrowFun_ne_zero_of_mem {N : ℕ} (g : ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (calogeroJastrowFun N g).extend x ≠ 0 := by
  rw [calogeroJastrowFun_apply_of_mem g hx, Complex.ofReal_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr
      ((mem_regDomain_iff.mp hx).2 i j (Finset.mem_filter.mp hj).2.ne))) g).ne'

theorem deformedHarmonicFun_zero (N : ℕ) (g : ℝ) : deformedHarmonicFun N g 0 = 1 := by
  rw [deformedHarmonicFun_def, dunklPrimeWordOp_def]
  have h1 : ((List.finRange N).map fun i ↦ dunklPrimeOp g i ^ (0 : Fin N → ℕ) i).prod = 1 :=
    List.prod_eq_one fun _ h ↦ by rcases List.mem_map.mp h with ⟨i, _, rfl⟩; simp
  rw [h1, one_apply_eq_self]
  exact radPowFun_add_cancel _ _ (by simp)

theorem symDeformedHarmonicFun_zero (N : ℕ) (g : ℝ) : symDeformedHarmonicFun N g 0 = 1 := by
  rw [symDeformedHarmonicFun_def, symDunklPrimeWordOp_def]
  have h1 : ((List.finRange N).map fun i ↦ if i.val = 1 then (1 : Op N)
      else powerSumDunklPrime N g (i.val + 1) ^ (0 : Fin N → ℕ) i).prod = 1 :=
    List.prod_eq_one fun _ h ↦ by rcases List.mem_map.mp h with ⟨i, _, rfl⟩; split_ifs <;> simp
  have hdeg : symOrbitalDeg (0 : Fin N → ℕ) = 0 := by rw [symOrbitalDeg_def]; simp
  rw [h1, one_apply_eq_self, hdeg]
  exact radPowFun_add_cancel _ _ (by simp)

private lemma ground_mode_ne_zero {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0)
    (β a : ℝ) {h : RegFun N} (hh : h = 1) :
    (((2 * Real.sqrt (-2 * E)) ^ β : ℝ) : ℂ) •
      (radialModeFun (Real.sqrt (-2 * E)) 0 a 0 N * (calogeroJastrowFun N g * h)) ≠ 0 := by
  obtain ⟨x, hx⟩ := nonempty_regDomain hN; intro hz
  have hv := congrArg (fun f : RegFun N ↦ f.extend x) hz
  rw [RegFun.extend_zero, RegFun.extend_smul, RegFun.extend_mul, RegFun.extend_mul,
    radialModeFun_apply_of_mem _ _ _ _ _ hx, hh, RegFun.extend_one_of_mem hx, mul_one,
    Real.rpow_zero, one_mul, Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one] at hv
  have hκ : 0 < Real.sqrt (-2 * E) := Real.sqrt_pos.mpr (by linarith)
  exact absurd hv (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mul_pos two_pos
    hκ) _).ne') (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (calogeroJastrowFun_ne_zero_of_mem g hx)))

/-- Non-vanishing of the ground-mode wave function `\Psi_{0,0} \ne 0` for `N ≥ 1` and `E < 0`. -/
theorem waveFun_ne_zero {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0) :
    waveFun N g E 0 0 ≠ 0 := by
  rw [waveFun_eq_radialModeFun_zero_mul N g hE]
  exact ground_mode_ne_zero hN g hE _ _ (deformedHarmonicFun_zero N g)

/-- Non-vanishing of the bosonic ground-mode wave function `\Psi^{\mathrm{sym}}_{0;0} \ne 0`. -/
theorem symWaveFun_ne_zero {N : ℕ} (hN : 1 ≤ N) (g : ℝ) {E : ℝ} (hE : E < 0) :
    symWaveFun N g E 0 0 ≠ 0 := by
  rw [symWaveFun_eq_radialModeFun_zero_mul N g hE]
  exact ground_mode_ne_zero hN g hE _ _ (symDeformedHarmonicFun_zero N g)

end

end Papers.arxiv_2603_21325
