module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathy K. R., Rickmoy Samanta,
   "Dissipative Vortex Binaries in Compact Fluid Domains with Geometric Corrections",
   arXiv:2604.23857 (v2), https://arxiv.org/abs/2604.23857v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QDigamma
public import PaperLib.Analysis.QCalculus.QGamma
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Schottky--Klein Prime Function, $q$-Digamma Representation, and Torus Interaction Kernel

Formalizes the hydrodynamic interaction kernel on a rectangular flat torus with periods $2\pi$ and
$-\log \rho$ ($0 < \rho < 1$) from Section 2 and Appendix A of Aswathy K. R. and Rickmoy Samanta
(`arXiv:2604.23857v2`).

## Main declarations

* `schottkyKleinPrime`, `schottkyKleinKernel`, `qDigamma`, `torusGreenPair`,
  `torusInteractionF`: core kernel definitions and their `_def` / `_apply` APIs.
* `qGamma_eq_tprod`, `differentiableAt_qGamma`, `logDeriv_qGamma_eq_qDigamma`,
  `qGamma_denom_eq_zero_iff`, `qGamma_regular_at_neg_one_zero`: infinite-product,
  logarithmic-derivative, and denominator-zero results for `QCalculus.qGamma`.
* `differentiableAt_schottkyKleinPrime`, `schottkyKleinPrime_inv`, `torusGreenPair_inv`,
  `differentiableAt_torusGreenPair`, `wirtingerDeriv_torusGreenPair`: symmetry, regularity, and
  Wirtinger-derivative identity $\zeta \partial_\zeta G = F / 2$.
* `logDeriv_schottkyKleinPrime`, `schottkyKleinKernel_sub_pole_isBigO_one`,
  `schottkyKleinKernel_inv`, `torusInteractionF_inv`: logarithmic derivative, simple-pole
  asymptotic at $\zeta = 1$, and antisymmetry relations.
* `qDigamma_shift`, `schottkyKleinKernel_exp_eq_qDigamma`, `schottkyKleinKernel_eq_qDigamma_log`,
  `schottkyKleinKernel_I_im_neg`, `torusInteractionF_I_im_neg`: $q$-digamma identities and
  strict negativity of $\mathrm{Im}\,K(i, \sqrt{\rho})$ and $\mathrm{Im}\,F(i)$.

## Source correspondence

* Appendix A: `\label{eq:Pfunction_new}`, `\label{eq:qgamma_new}`.
* Section 2: `\label{eq:summary_kernel}`, and the pair Green's function $G(\zeta; \sqrt{\rho})$.

## Formalization notes

* In Appendix A (`\label{app1}` of `arXiv:2604.23857v2`), the pole lattice
  $z_{n,k} = -n + \frac{2\pi i k}{\ln\rho}$ of $\Gamma_\rho(z)$ is stated for $n, k \in \mathbb{Z}$,
  whereas the defining product has denominator factors $1 - \rho^{n+z}$ only for $n \in \mathbb{N}$;
  at $n = -1, k = 0$ ($z_{-1,0} = 1$), $\Gamma_\rho$ is complex-differentiable with
  $\Gamma_\rho(1) = 1$ (`qGamma_regular_at_neg_one_zero`).
-/

namespace Papers.arxiv_2604_23857

public section

open Complex Filter Topology

/-- Infinite-product factor $(1 - \rho^{k+1}\zeta)(1 - \rho^{k+1}/\zeta)$ of the Schottky--Klein
prime function on the annular domain with modulus $\rho$. -/
noncomputable def schottkyKleinFactor (ρ : ℝ) (ζ : ℂ) (k : ℕ) : ℂ :=
  (1 - (ρ : ℂ) ^ (k + 1) * ζ) * (1 - (ρ : ℂ) ^ (k + 1) / ζ)

/-- The Schottky--Klein prime function $P(\zeta, \sqrt{\rho}) = (1 - \zeta) \prod_{k=1}^{\infty}
(1 - \rho^k \zeta)(1 - \rho^k / \zeta)$ for modulus $\rho \in (0, 1)$, defined transparently via
`TauCeti.qTheta`. -/
noncomputable abbrev schottkyKleinPrime (ρ : ℝ) (ζ : ℂ) : ℂ :=
  TauCeti.qTheta (ρ : ℂ) ζ

/-- $k$-th summand $\frac{-\rho^{k+1}\zeta}{1 - \rho^{k+1}\zeta} +
\frac{\rho^{k+1}/\zeta}{1 - \rho^{k+1}/\zeta}$ of the Schottky--Klein kernel series. -/
noncomputable def schottkyKleinKernelTerm (ρ : ℝ) (ζ : ℂ) (k : ℕ) : ℂ :=
  -(ρ : ℂ) ^ (k + 1) * ζ / (1 - (ρ : ℂ) ^ (k + 1) * ζ) +
    ((ρ : ℂ) ^ (k + 1) / ζ) / (1 - (ρ : ℂ) ^ (k + 1) / ζ)

/-- The Schottky--Klein logarithmic-derivative kernel
$K(\zeta, \sqrt{\rho}) = \frac{\zeta}{\zeta - 1} + \sum_{k=1}^{\infty}
\left[\frac{-\rho^k \zeta}{1 - \rho^k \zeta} + \frac{\rho^k / \zeta}{1 - \rho^k / \zeta}\right]$. -/
noncomputable def schottkyKleinKernel (ρ : ℝ) (ζ : ℂ) : ℂ :=
  ζ / (ζ - 1) + ∑' k : ℕ, schottkyKleinKernelTerm ρ ζ k

/-- The $q$-digamma function $\psi_\rho(z) = -\log(1 - \rho) +
(\log \rho) \sum_{n=0}^{\infty} \frac{\rho^{n+z}}{1 - \rho^{n+z}}$ for base $\rho \in (0, 1)$,
defined transparently via `QCalculus.qDigamma`. -/
noncomputable abbrev qDigamma (ρ : ℝ) (z : ℂ) : ℂ :=
  QCalculus.qDigamma ρ z

/-- Pair hydrodynamic Green's function
$G(\zeta; \sqrt{\rho}) = \frac{1}{2\pi}\log|P(\zeta, \sqrt{\rho})| - \frac{1}{4\pi}\log|\zeta| +
\frac{1}{4\pi\log\rho}(\log|\zeta|)^2$ on the flat torus. -/
noncomputable def torusGreenPair (ρ : ℝ) (ζ : ℂ) : ℝ :=
  Real.log ‖schottkyKleinPrime ρ ζ‖ / (2 * Real.pi) - Real.log ‖ζ‖ / (4 * Real.pi) +
    (Real.log ‖ζ‖) ^ 2 / (4 * Real.pi * Real.log ρ)

/-- Torus vortex-interaction kernel
$F(\zeta) = \frac{1}{2\pi} K(\zeta, \sqrt{\rho}) - \frac{1}{4\pi} +
\frac{1}{2\pi\log\rho}\log|\zeta|$. -/
noncomputable def torusInteractionF (ρ : ℝ) (ζ : ℂ) : ℂ :=
  schottkyKleinKernel ρ ζ / (2 * Real.pi) - 1 / (4 * Real.pi) +
    ((Real.log ‖ζ‖ / (2 * Real.pi * Real.log ρ) : ℝ) : ℂ)

theorem schottkyKleinFactor_def :
    schottkyKleinFactor = fun (ρ : ℝ) (ζ : ℂ) (k : ℕ) ↦
      (1 - (ρ : ℂ) ^ (k + 1) * ζ) * (1 - (ρ : ℂ) ^ (k + 1) / ζ) := by
  rfl

@[simp]
theorem schottkyKleinFactor_apply (ρ : ℝ) (ζ : ℂ) (k : ℕ) :
    schottkyKleinFactor ρ ζ k = (1 - (ρ : ℂ) ^ (k + 1) * ζ) * (1 - (ρ : ℂ) ^ (k + 1) / ζ) := by
  rfl

theorem schottkyKleinPrime_def :
    schottkyKleinPrime = fun (ρ : ℝ) (ζ : ℂ) ↦
      (1 - ζ) * ∏' k : ℕ, schottkyKleinFactor ρ ζ k := by
  ext ρ ζ
  simp only [schottkyKleinFactor_apply, TauCeti.qTheta_def, div_eq_mul_inv]

theorem schottkyKleinPrime_apply (ρ : ℝ) (ζ : ℂ) :
    schottkyKleinPrime ρ ζ = (1 - ζ) * ∏' k : ℕ, schottkyKleinFactor ρ ζ k := by
  simp only [schottkyKleinFactor_apply, TauCeti.qTheta_def, div_eq_mul_inv]

theorem schottkyKleinKernelTerm_def :
    schottkyKleinKernelTerm = fun (ρ : ℝ) (ζ : ℂ) (k : ℕ) ↦
      -(ρ : ℂ) ^ (k + 1) * ζ / (1 - (ρ : ℂ) ^ (k + 1) * ζ) +
        ((ρ : ℂ) ^ (k + 1) / ζ) / (1 - (ρ : ℂ) ^ (k + 1) / ζ) := by
  rfl

@[simp]
theorem schottkyKleinKernelTerm_apply (ρ : ℝ) (ζ : ℂ) (k : ℕ) :
    schottkyKleinKernelTerm ρ ζ k =
      -(ρ : ℂ) ^ (k + 1) * ζ / (1 - (ρ : ℂ) ^ (k + 1) * ζ) +
        ((ρ : ℂ) ^ (k + 1) / ζ) / (1 - (ρ : ℂ) ^ (k + 1) / ζ) := by
  rfl

theorem schottkyKleinKernel_def :
    schottkyKleinKernel =
      fun (ρ : ℝ) (ζ : ℂ) ↦ ζ / (ζ - 1) + ∑' k : ℕ, schottkyKleinKernelTerm ρ ζ k := by
  rfl

@[simp]
theorem schottkyKleinKernel_apply (ρ : ℝ) (ζ : ℂ) :
    schottkyKleinKernel ρ ζ = ζ / (ζ - 1) + ∑' k : ℕ, schottkyKleinKernelTerm ρ ζ k := by
  rfl

theorem qDigamma_def :
    qDigamma = fun (ρ : ℝ) (z : ℂ) ↦
      -((Real.log (1 - ρ) : ℝ) : ℂ) +
        ((Real.log ρ : ℝ) : ℂ) *
          ∑' n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + z) / (1 - (ρ : ℂ) ^ ((n : ℂ) + z)) := by
  ext ρ z
  exact QCalculus.qDigamma_def ρ z

theorem qDigamma_apply (ρ : ℝ) (z : ℂ) :
    qDigamma ρ z =
      -((Real.log (1 - ρ) : ℝ) : ℂ) +
        ((Real.log ρ : ℝ) : ℂ) *
          ∑' n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + z) / (1 - (ρ : ℂ) ^ ((n : ℂ) + z)) := by
  exact QCalculus.qDigamma_def ρ z

theorem torusGreenPair_def :
    torusGreenPair = fun (ρ : ℝ) (ζ : ℂ) ↦
      Real.log ‖schottkyKleinPrime ρ ζ‖ / (2 * Real.pi) - Real.log ‖ζ‖ / (4 * Real.pi) +
        (Real.log ‖ζ‖) ^ 2 / (4 * Real.pi * Real.log ρ) := by
  rfl

@[simp]
theorem torusGreenPair_apply (ρ : ℝ) (ζ : ℂ) :
    torusGreenPair ρ ζ =
      Real.log ‖schottkyKleinPrime ρ ζ‖ / (2 * Real.pi) - Real.log ‖ζ‖ / (4 * Real.pi) +
        (Real.log ‖ζ‖) ^ 2 / (4 * Real.pi * Real.log ρ) := by
  rfl

theorem torusInteractionF_def :
    torusInteractionF = fun (ρ : ℝ) (ζ : ℂ) ↦
      schottkyKleinKernel ρ ζ / (2 * Real.pi) - 1 / (4 * Real.pi) +
        ((Real.log ‖ζ‖ / (2 * Real.pi * Real.log ρ) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem torusInteractionF_apply (ρ : ℝ) (ζ : ℂ) :
    torusInteractionF ρ ζ =
      schottkyKleinKernel ρ ζ / (2 * Real.pi) - 1 / (4 * Real.pi) +
        ((Real.log ‖ζ‖ / (2 * Real.pi * Real.log ρ) : ℝ) : ℂ) := by
  rfl

/-! ### Prime Function, Regularity, Symmetry, and Logarithmic Derivative -/

private lemma norm_ofReal_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ‖(ρ : ℂ)‖ < 1 := by
  rwa [Complex.norm_of_nonneg hρ0.le]

private lemma norm_pow_succ_ofReal {ρ : ℝ} (hρ0 : 0 ≤ ρ) (k : ℕ) :
    ‖(ρ : ℂ) ^ (k + 1)‖ = ρ ^ (k + 1) := by
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0]

private lemma ofReal_cpow_eq_exp {ρ : ℝ} (hρ0 : 0 < ρ) (w : ℂ) :
    (ρ : ℂ) ^ w = Complex.exp (((Real.log ρ : ℝ) : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne'), Complex.ofReal_log hρ0.le,
    mul_comm]

private lemma ofReal_pow_eq_exp {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) :
    (ρ : ℂ) ^ n = Complex.exp (((Real.log ρ : ℝ) : ℂ) * (n : ℂ)) := by
  rw [mul_comm, Complex.exp_nat_mul, Complex.ofReal_log hρ0.le,
    Complex.exp_log (Complex.ofReal_ne_zero.mpr hρ0.ne')]

/-- Identification of `schottkyKleinPrime ρ ζ` with the theta product `TauCeti.qTheta (ρ : ℂ) ζ`. -/
theorem schottkyKleinPrime_eq_qTheta (ρ : ℝ) (ζ : ℂ) :
    schottkyKleinPrime ρ ζ = TauCeti.qTheta (ρ : ℂ) ζ := by
  rfl

/-- The Schottky--Klein prime function vanishes at $\zeta = 1$. -/
theorem schottkyKleinPrime_one (ρ : ℝ) : schottkyKleinPrime ρ 1 = 0 :=
  TauCeti.qTheta_one (ρ : ℂ)

/-- The infinite product defining $P(\zeta, \sqrt{\rho})$ converges for every $0 < \rho < 1$ and
$\zeta \in \mathbb{C}$. -/
theorem multipliable_schottkyKleinPrime {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ζ : ℂ) :
    Multipliable (schottkyKleinFactor ρ ζ) := by
  convert TauCeti.multipliable_qTheta (norm_ofReal_lt_one hρ0 hρ1) ζ using 1
  ext k
  simp [schottkyKleinFactor_apply, div_eq_mul_inv]

private lemma schottkyKleinFactor_ne_zero {ρ : ℝ} (hρ0 : 0 < ρ) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) (k : ℕ) : schottkyKleinFactor ρ ζ k ≠ 0 := by
  simp only [schottkyKleinFactor_apply, mul_ne_zero_iff, sub_ne_zero]
  refine ⟨fun h ↦ havoid (-(k + 1 : ℕ)) ?_, fun h ↦ havoid (k + 1 : ℕ) ?_⟩
  · have hρk : ((ρ : ℂ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ0.ne')
    rw [zpow_neg, zpow_natCast]
    calc ζ = ((ρ : ℂ) ^ (k + 1))⁻¹ * ((ρ : ℂ) ^ (k + 1) * ζ) := by field_simp [hρk]
      _ = ((ρ : ℂ) ^ (k + 1))⁻¹ := by rw [← h, mul_one]
  · rw [zpow_natCast]
    simpa using ((div_eq_iff hζ).mp h.symm).symm

/-- The infinite product $\prod_{k=1}^{\infty} (1 - \rho^k \zeta)(1 - \rho^k / \zeta)$ is nonzero
whenever $0 < \rho < 1$ and $\zeta \notin \{0\} \cup \rho^{\mathbb{Z}}$. -/
theorem tprod_schottkyKleinFactor_ne_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) : ∏' k : ℕ, schottkyKleinFactor ρ ζ k ≠ 0 := by
  have hρ := norm_ofReal_lt_one hρ0 hρ1
  have hfac := fun k ↦ schottkyKleinFactor_ne_zero hρ0 hζ havoid k
  simp only [schottkyKleinFactor_apply, mul_ne_zero_iff, div_eq_mul_inv] at hfac ⊢
  rw [(TauCeti.multipliable_one_sub_pow_mul hρ ζ).tprod_mul
      (TauCeti.multipliable_one_sub_pow_mul hρ ζ⁻¹)]
  exact mul_ne_zero (TauCeti.tprod_one_sub_pow_mul_ne_zero hρ fun k ↦ (hfac k).1)
    (TauCeti.tprod_one_sub_pow_mul_ne_zero hρ fun k ↦ (hfac k).2)

/-- For $0 < \rho < 1$ and $\zeta \neq 0$ avoiding $\rho^k$ ($k \in \mathbb{Z}$), the prime
function $P(\zeta, \sqrt{\rho})$ is nonzero. -/
theorem schottkyKleinPrime_ne_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ}
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) : schottkyKleinPrime ρ ζ ≠ 0 :=
  TauCeti.qTheta_ne_zero (norm_ofReal_lt_one hρ0 hρ1) havoid

/-- Complex differentiability of $\zeta \mapsto P(\zeta, \sqrt{\rho})$ on $\mathbb{C} \setminus
\{0\}$ for $0 < \rho < 1$. -/
theorem differentiableAt_schottkyKleinPrime {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ}
    (hζ : ζ ≠ 0) : DifferentiableAt ℂ (schottkyKleinPrime ρ) ζ :=
  (TauCeti.differentiableOn_qTheta (norm_ofReal_lt_one hρ0 hρ1)).differentiableAt
    (isOpen_compl_singleton.mem_nhds hζ)

/-- Inversion symmetry $P(\zeta^{-1}, \sqrt{\rho}) = -\zeta^{-1} P(\zeta, \sqrt{\rho})$ of the
Schottky--Klein prime function for $\zeta \neq 0$. -/
theorem schottkyKleinPrime_inv (ρ : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    schottkyKleinPrime ρ ζ⁻¹ = -ζ⁻¹ * schottkyKleinPrime ρ ζ := by
  have hfac : ∀ k : ℕ, schottkyKleinFactor ρ ζ⁻¹ k = schottkyKleinFactor ρ ζ k := fun k ↦ by
    simp only [schottkyKleinFactor_apply, div_inv_eq_mul, ← div_eq_mul_inv]; ring
  simp only [schottkyKleinPrime_apply, tprod_congr hfac]
  rw [show (1 - ζ⁻¹ : ℂ) = -ζ⁻¹ * (1 - ζ) by field_simp [hζ]; ring, mul_assoc]

private lemma summable_geom_div_one_sub {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (c : ℂ) :
    Summable fun k : ℕ ↦ (ρ : ℂ) ^ (k + 1) * c / (1 - (ρ : ℂ) ^ (k + 1) * c) := by
  have htend : Tendsto (fun k : ℕ ↦ ‖(ρ : ℂ) ^ (k + 1) * c‖) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ‖(ρ : ℂ) ^ (k + 1) * c‖) = fun k : ℕ ↦ ρ ^ k * (ρ * ‖c‖) := by
      ext k; rw [norm_mul, norm_pow_succ_ofReal hρ0.le, pow_succ']; ring
    rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const (ρ * ‖c‖)
  have hev : ∀ᶠ k : ℕ in atTop,
      ‖(ρ : ℂ) ^ (k + 1) * c / (1 - (ρ : ℂ) ^ (k + 1) * c)‖ ≤ 2 * (ρ * ‖c‖) * ρ ^ k := by
    filter_upwards [htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    have hlow : (1 / 2 : ℝ) ≤ ‖1 - (ρ : ℂ) ^ (k + 1) * c‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) ^ (k + 1) * c)
      rw [norm_one] at htri; linarith
    rw [norm_div, norm_mul, norm_pow_succ_ofReal hρ0.le]
    calc ρ ^ (k + 1) * ‖c‖ / ‖1 - (ρ : ℂ) ^ (k + 1) * c‖ ≤ ρ ^ (k + 1) * ‖c‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hρ0.le _) (norm_nonneg _))
            (by norm_num) hlow
      _ = 2 * (ρ * ‖c‖) * ρ ^ k := by rw [pow_succ']; ring
  rw [← Nat.cofinite_eq_atTop] at hev
  exact Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (2 * (ρ * ‖c‖))) hev

/-- The infinite series defining $K(\zeta, \sqrt{\rho})$ converges for $0 < \rho < 1$ and
$\zeta \neq 0$ avoiding $\rho^k$ ($k \in \mathbb{Z}$). -/
theorem summable_schottkyKleinKernel {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ} (_hζ : ζ ≠ 0)
    (_havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) : Summable (schottkyKleinKernelTerm ρ ζ) := by
  refine ((summable_geom_div_one_sub hρ0 hρ1 ζ).neg.add
    (summable_geom_div_one_sub hρ0 hρ1 ζ⁻¹)).congr fun k ↦ ?_
  simp only [schottkyKleinKernelTerm_apply, div_eq_mul_inv, neg_mul]

/-- The logarithmic derivative $\zeta \partial_\zeta P(\zeta, \sqrt{\rho}) / P(\zeta, \sqrt{\rho})$
equals the series $K(\zeta, \sqrt{\rho})$. -/
theorem logDeriv_schottkyKleinPrime {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) :
    ζ * logDeriv (schottkyKleinPrime ρ) ζ = schottkyKleinKernel ρ ζ := by
  have hρ := norm_ofReal_lt_one hρ0 hρ1
  let f₁ : ℕ → ℂ → ℂ := fun k z ↦ 1 - (ρ : ℂ) ^ (k + 1) * z
  let f₂ : ℕ → ℂ → ℂ := fun k z ↦ 1 - (ρ : ℂ) ^ (k + 1) * z⁻¹
  let p₁ : ℂ → ℂ := fun z ↦ ∏' k : ℕ, f₁ k z
  let p₂ : ℂ → ℂ := fun z ↦ ∏' k : ℕ, f₂ k z
  have hfac := fun k ↦ schottkyKleinFactor_ne_zero hρ0 hζ havoid k
  simp only [schottkyKleinFactor_apply, mul_ne_zero_iff, div_eq_mul_inv] at hfac
  have hp₁_ne : p₁ ζ ≠ 0 := TauCeti.tprod_one_sub_pow_mul_ne_zero hρ fun k ↦ (hfac k).1
  have hp₂_ne : p₂ ζ ≠ 0 := TauCeti.tprod_one_sub_pow_mul_ne_zero hρ fun k ↦ (hfac k).2
  have hp₁_diff : DifferentiableAt ℂ p₁ ζ :=
    ((TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_univ (differentiableOn_const _)
      (fun _ _ ↦ hρ) differentiableOn_id) ζ (Set.mem_univ ζ)).differentiableAt Filter.univ_mem
  have hp₂_diff : DifferentiableAt ℂ p₂ ζ :=
    ((TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const _) (fun _ _ ↦ hρ)
      (differentiableOn_inv.mono fun _ h ↦ h)).differentiableAt
        (isOpen_compl_singleton.mem_nhds hζ))
  have hmu₁ : MultipliableLocallyUniformlyOn f₁ Set.univ :=
    (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_univ continuousOn_const
      (fun _ _ ↦ hρ) continuousOn_id).multipliableLocallyUniformlyOn
  have hmu₂ : MultipliableLocallyUniformlyOn f₂ ({0}ᶜ) :=
    (TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_compl_singleton continuousOn_const
      (fun _ _ ↦ hρ) (continuousOn_inv₀.mono fun _ h ↦ h)).multipliableLocallyUniformlyOn
  have hld₁ : ∀ k : ℕ, logDeriv (f₁ k) ζ = -(ρ : ℂ) ^ (k + 1) / (1 - (ρ : ℂ) ^ (k + 1) * ζ) :=
    fun k ↦ by
      have hd : HasDerivAt (f₁ k) (-(ρ : ℂ) ^ (k + 1)) ζ := by
        simpa [f₁] using ((hasDerivAt_id ζ).const_mul ((ρ : ℂ) ^ (k + 1))).const_sub (1 : ℂ)
      rw [logDeriv_apply, hd.deriv]
  have hld₂ : ∀ k : ℕ,
      logDeriv (f₂ k) ζ = ((ρ : ℂ) ^ (k + 1) / ζ ^ 2) / (1 - (ρ : ℂ) ^ (k + 1) * ζ⁻¹) :=
    fun k ↦ by
      have hd : HasDerivAt (f₂ k) ((ρ : ℂ) ^ (k + 1) / ζ ^ 2) ζ := by
        simpa [f₂, div_eq_mul_inv] using
          ((hasDerivAt_inv hζ).const_mul ((ρ : ℂ) ^ (k + 1))).const_sub (1 : ℂ)
      rw [logDeriv_apply, hd.deriv]
  have hsum₁ : Summable fun k : ℕ ↦ logDeriv (f₁ k) ζ := by
    refine ((summable_geom_div_one_sub hρ0 hρ1 ζ).mul_left (-ζ⁻¹)).congr fun k ↦ ?_
    rw [hld₁ k]; field_simp [hζ]
  have hsum₂ : Summable fun k : ℕ ↦ logDeriv (f₂ k) ζ := by
    refine ((summable_geom_div_one_sub hρ0 hρ1 ζ⁻¹).mul_left ζ⁻¹).congr fun k ↦ ?_
    rw [hld₂ k, sq]; field_simp [hζ]
  have hlog₁ : logDeriv p₁ ζ = ∑' k : ℕ, logDeriv (f₁ k) ζ :=
    logDeriv_tprod_eq_tsum isOpen_univ (Set.mem_univ ζ) (fun k ↦ (hfac k).1)
      (fun k ↦ by dsimp [f₁]; fun_prop) hsum₁ hmu₁ hp₁_ne
  have hlog₂ : logDeriv p₂ ζ = ∑' k : ℕ, logDeriv (f₂ k) ζ :=
    logDeriv_tprod_eq_tsum isOpen_compl_singleton hζ (fun k ↦ (hfac k).2)
      (fun k z hz ↦ ((differentiableAt_const _).sub
        ((differentiableAt_const _).mul (differentiableAt_inv hz))).differentiableWithinAt)
      hsum₂ hmu₂ hp₂_ne
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (by simpa using (havoid 0).symm)
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using havoid 0)
  have hfn : schottkyKleinPrime ρ = fun z ↦ (1 - z) * (p₁ z * p₂ z) := by
    ext z; rw [schottkyKleinPrime_eq_qTheta, TauCeti.qTheta_eq_mul_tprod_mul_tprod hρ z]
  rw [hfn, logDeriv_fun_mul (f := fun z : ℂ ↦ 1 - z) (g := fun z ↦ p₁ z * p₂ z) ζ h1ζ
      (mul_ne_zero hp₁_ne hp₂_ne) ((differentiableAt_const _).sub differentiableAt_id)
      (hp₁_diff.mul hp₂_diff),
    logDeriv_fun_mul (f := p₁) (g := p₂) ζ hp₁_ne hp₂_ne hp₁_diff hp₂_diff,
    logDeriv_apply, (by simp : deriv (fun z : ℂ ↦ 1 - z) ζ = -1),
    hlog₁, hlog₂, mul_add, mul_add, schottkyKleinKernel_apply,
    ← hsum₁.tsum_mul_left, ← hsum₂.tsum_mul_left, ← (hsum₁.mul_left ζ).tsum_add (hsum₂.mul_left ζ)]
  rw [show ζ * (-1 / (1 - ζ)) = ζ / (ζ - 1) by field_simp [h1ζ, hζ1]; ring]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [hld₁ k, hld₂ k, schottkyKleinKernelTerm_apply]
  field_simp [hζ, (hfac k).1, (hfac k).2]

/-- Antisymmetry $K(1/\zeta, \sqrt{\rho}) = 1 - K(\zeta, \sqrt{\rho})$ of the Schottky--Klein
kernel. -/
theorem schottkyKleinKernel_inv {ρ : ℝ} (_hρ0 : 0 < ρ) (_hρ1 : ρ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) :
    schottkyKleinKernel ρ ζ⁻¹ = 1 - schottkyKleinKernel ρ ζ := by
  have hterm : ∀ k : ℕ, schottkyKleinKernelTerm ρ ζ⁻¹ k = -schottkyKleinKernelTerm ρ ζ k :=
    fun k ↦ by simp only [schottkyKleinKernelTerm_apply, inv_inv, div_eq_mul_inv]; ring
  simp only [schottkyKleinKernel_apply]
  rw [tsum_congr hterm, tsum_neg]
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (by simpa using (havoid 0).symm)
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using havoid 0)
  have hζinv1 : ζ⁻¹ - 1 ≠ 0 := fun h ↦
    h1ζ (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp h)).symm)
  field_simp [hζ, h1ζ, hζ1, hζinv1]; ring

/-- Antisymmetry $F(1/\zeta) = -F(\zeta)$ of the flat-torus vortex interaction kernel. -/
theorem torusInteractionF_inv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) :
    torusInteractionF ρ ζ⁻¹ = -torusInteractionF ρ ζ := by
  simp only [torusInteractionF_apply, schottkyKleinKernel_inv hρ0 hρ1 hζ havoid, norm_inv,
    Real.log_inv]
  push_cast; ring

/-- Inversion symmetry $G(1/\zeta; \sqrt{\rho}) = G(\zeta; \sqrt{\rho})$ of the pair hydrodynamic
Green's function. -/
theorem torusGreenPair_inv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) :
    torusGreenPair ρ ζ⁻¹ = torusGreenPair ρ ζ := by
  have hp_ne := schottkyKleinPrime_ne_zero hρ0 hρ1 havoid
  simp only [torusGreenPair_apply, schottkyKleinPrime_inv ρ hζ, norm_mul, norm_neg, norm_inv,
    Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hζ)) (norm_ne_zero_iff.mpr hp_ne),
    Real.log_inv]
  ring

private lemma differentiableAt_log_norm {f : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℂ f ζ)
    (hf0 : f ζ ≠ 0) : DifferentiableAt ℝ (fun z ↦ Real.log ‖f z‖) ζ := by
  let g : ℂ → ℂ := fun z ↦ f z / f ζ
  have hg : DifferentiableAt ℂ g ζ := hf.div_const (f ζ)
  have hg_slit : ∀ᶠ z in 𝓝 ζ, g z ∈ Complex.slitPlane :=
    hg.continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by simp [g, hf0, Complex.one_mem_slitPlane]))
  have heq : (fun z ↦ Real.log ‖f z‖) =ᶠ[𝓝 ζ]
      (fun z ↦ Real.log ‖f ζ‖ + (Complex.log (g z)).re) := by
    filter_upwards [hg_slit] with z hz
    have hgz0 : g z ≠ 0 := Complex.slitPlane_ne_zero hz
    have hfz : f z = f ζ * g z := by simp only [g, mul_div_cancel₀ _ hf0]
    rw [Complex.log_re, hfz, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hgz0)]
  have hlog : DifferentiableAt ℂ (fun z ↦ Complex.log (g z)) ζ :=
    hg.clog (by simp [g, hf0, Complex.one_mem_slitPlane])
  exact ((Complex.reCLM.differentiableAt.comp ζ (hlog.restrictScalars ℝ)).const_add
    (Real.log ‖f ζ‖)).congr_of_eventuallyEq heq

private lemma wirtingerDeriv_log_norm {f : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℂ f ζ)
    (hf0 : f ζ ≠ 0) :
    TauCeti.wirtingerDeriv (fun z ↦ (Real.log ‖f z‖ : ℂ)) ζ 1 = logDeriv f ζ / 2 := by
  let g : ℂ → ℂ := fun z ↦ f z / f ζ
  let h : ℂ → ℂ := fun z ↦ Complex.log (g z)
  have hg : DifferentiableAt ℂ g ζ := hf.div_const (f ζ)
  have hg1 : g ζ = 1 := div_self hf0
  have hg_slit : ∀ᶠ z in 𝓝 ζ, g z ∈ Complex.slitPlane :=
    hg.continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by simp [hg1, Complex.one_mem_slitPlane]))
  have heq : (fun z ↦ (Real.log ‖f z‖ : ℂ)) =ᶠ[𝓝 ζ]
      ((fun _ : ℂ ↦ ((Real.log ‖f ζ‖ : ℝ) : ℂ)) + (2 : ℂ)⁻¹ • (h + star h)) := by
    filter_upwards [hg_slit] with z hz
    have hre : (((Complex.log (g z)).re : ℝ) : ℂ) = (2 : ℂ)⁻¹ * (h z + star (h z)) := by
      have hconj := Complex.add_conj (h z); rw [← Complex.star_def] at hconj
      change ((h z).re : ℂ) = (2 : ℂ)⁻¹ * (h z + star (h z))
      rw [hconj]; push_cast; ring
    simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    rw [show f z = f ζ * g z from by simp only [g, mul_div_cancel₀ _ hf0], norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero hz)),
      ← Complex.log_re (g z), Complex.ofReal_add, hre]
  have hh : DifferentiableAt ℂ h ζ := hg.clog (by simp [hg1, Complex.one_mem_slitPlane])
  have hstar0 : TauCeti.wirtingerDeriv (fun z ↦ star (h z)) ζ 1 = 0 := by
    have hconj : star (TauCeti.conjWirtingerDeriv h ζ 1) = 0 := by
      rw [hh.conjWirtingerDeriv_eq_zero, zero_apply, star_zero]
    rw [TauCeti.conjWirtingerDeriv_apply] at hconj
    rw [TauCeti.wirtingerDeriv_apply]
    simp only [fderiv_star, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      starL'_apply]
    have hconj' : (2 : ℂ)⁻¹ *
        (star ((fderiv ℝ h ζ) 1) - Complex.I * star ((fderiv ℝ h ζ) Complex.I)) = 0 := by
      simpa [smul_eq_mul, Complex.star_def, Complex.conj_I, sub_eq_add_neg] using hconj
    simpa [smul_eq_mul, sub_eq_add_neg] using hconj'
  have hh_deriv : TauCeti.wirtingerDeriv h ζ 1 = logDeriv f ζ := by
    rw [hh.wirtingerDeriv_eq_fderiv]
    have hdh : HasDerivAt h (deriv f ζ / f ζ / g ζ) ζ :=
      (hf.hasDerivAt.div_const (f ζ)).clog
        (by change g ζ ∈ Complex.slitPlane; rw [hg1]; exact Complex.one_mem_slitPlane)
    rw [hg1, div_one, ← logDeriv_apply] at hdh
    rw [hdh.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hconst_w : ∀ (c : ℂ) (φ : ℂ → ℂ), DifferentiableAt ℝ φ ζ →
      TauCeti.wirtingerDeriv (c • φ) ζ 1 = c * TauCeti.wirtingerDeriv φ ζ 1 := by
    intro c φ hφ
    change TauCeti.wirtingerDeriv (fun y ↦ c • φ y) ζ 1 = c * TauCeti.wirtingerDeriv φ ζ 1
    rw [TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const c) hφ,
      (differentiableAt_const (𝕜 := ℂ) c).wirtingerDeriv_eq_fderiv, fderiv_const_apply,
      zero_apply, zero_smul, add_zero, smul_eq_mul]
  have hsum_d : DifferentiableAt ℝ (h + star h) ζ :=
    (hh.restrictScalars ℝ).add (hh.restrictScalars ℝ).star
  rw [heq.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_add (differentiableAt_const _)
      (hsum_d.const_smul _), add_apply,
    (differentiableAt_const (𝕜 := ℂ) (((Real.log ‖f ζ‖ : ℝ) : ℂ))).wirtingerDeriv_eq_fderiv,
    fderiv_const_apply, zero_apply, zero_add,
    hconst_w (2 : ℂ)⁻¹ (h + star h) hsum_d]
  change (2 : ℂ)⁻¹ * (TauCeti.wirtingerDeriv (h + fun y ↦ star (h y)) ζ) 1 = logDeriv f ζ / 2
  rw [TauCeti.wirtingerDeriv_add (hh.restrictScalars ℝ)
      (hh.restrictScalars ℝ).star, add_apply, hh_deriv, hstar0, add_zero,
    div_eq_mul_inv, mul_comm]

/-- Real differentiability of the pair Green's function $G(\zeta; \sqrt{\rho})$ away from $0$ and
the image lattice $\rho^{\mathbb{Z}}$. -/
theorem differentiableAt_torusGreenPair {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) : DifferentiableAt ℝ (torusGreenPair ρ) ζ := by
  have h1 := differentiableAt_log_norm (differentiableAt_schottkyKleinPrime hρ0 hρ1 hζ)
    (schottkyKleinPrime_ne_zero hρ0 hρ1 havoid)
  have h2 : DifferentiableAt ℝ (fun z : ℂ ↦ Real.log ‖z‖) ζ :=
    differentiableAt_log_norm (differentiableAt_id : DifferentiableAt ℂ id ζ) hζ
  have h2sq : DifferentiableAt ℝ (fun z : ℂ ↦ Real.log ‖z‖ * Real.log ‖z‖) ζ := h2.mul h2
  have heq : torusGreenPair ρ = fun z ↦
      Real.log ‖schottkyKleinPrime ρ z‖ * (2 * Real.pi)⁻¹ - Real.log ‖z‖ * (4 * Real.pi)⁻¹ +
        (Real.log ‖z‖ * Real.log ‖z‖) * (4 * Real.pi * Real.log ρ)⁻¹ := by
    ext z; simp [torusGreenPair_apply, sq, div_eq_mul_inv]
  rw [heq]
  exact ((h1.mul_const _).sub (h2.mul_const _)).add (h2sq.mul_const _)

/-- Holomorphic Wirtinger derivative of the pair Green's function:
$\zeta \frac{\partial G}{\partial \zeta}(\zeta; \sqrt{\rho}) = \frac{1}{2} F(\zeta)$. -/
theorem wirtingerDeriv_torusGreenPair {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) :
    ζ * TauCeti.wirtingerDeriv (fun z ↦ (torusGreenPair ρ z : ℂ)) ζ 1 =
      torusInteractionF ρ ζ / 2 := by
  have hp_diff := differentiableAt_log_norm (differentiableAt_schottkyKleinPrime hρ0 hρ1 hζ)
    (schottkyKleinPrime_ne_zero hρ0 hρ1 havoid)
  have hz_diff : DifferentiableAt ℝ (fun z : ℂ ↦ Real.log ‖z‖) ζ :=
    differentiableAt_log_norm (differentiableAt_id : DifferentiableAt ℂ id ζ) hζ
  have hz2_diff : DifferentiableAt ℝ (fun z : ℂ ↦ (Real.log ‖z‖) ^ 2) ζ := hz_diff.pow 2
  have hp_w := wirtingerDeriv_log_norm (differentiableAt_schottkyKleinPrime hρ0 hρ1 hζ)
    (schottkyKleinPrime_ne_zero hρ0 hρ1 havoid)
  have hz_w : TauCeti.wirtingerDeriv (fun z : ℂ ↦ (Real.log ‖z‖ : ℂ)) ζ 1 = 1 / ζ / 2 := by
    have h := wirtingerDeriv_log_norm (differentiableAt_id : DifferentiableAt ℂ id ζ) hζ
    rwa [logDeriv_id] at h
  have hz2_w : TauCeti.wirtingerDeriv (fun z ↦ ((Real.log ‖z‖) ^ 2 : ℂ)) ζ 1 =
      ((Real.log ‖ζ‖ : ℝ) : ℂ) / ζ := by
    have hsm : (fun z : ℂ ↦ ((Real.log ‖z‖) ^ 2 : ℂ)) =
        fun z ↦ ((Real.log ‖z‖ : ℝ) : ℂ) • ((Real.log ‖z‖ : ℝ) : ℂ) := by
      ext z; rw [sq, smul_eq_mul]
    rw [hsm, TauCeti.wirtingerDeriv_smul_apply hz_diff.ofReal_comp hz_diff.ofReal_comp, hz_w,
      smul_eq_mul, smul_eq_mul]
    ring
  let c₁ : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let c₂ : ℂ := ((1 / (4 * Real.pi) : ℝ) : ℂ)
  let c₃ : ℂ := ((1 / (4 * Real.pi * Real.log ρ) : ℝ) : ℂ)
  let g₁ : ℂ → ℂ := fun z ↦ c₁ • ((Real.log ‖schottkyKleinPrime ρ z‖ : ℝ) : ℂ)
  let g₂ : ℂ → ℂ := fun z ↦ c₂ • ((Real.log ‖z‖ : ℝ) : ℂ)
  let g₃ : ℂ → ℂ := fun z ↦ c₃ • ((Real.log ‖z‖) ^ 2 : ℂ)
  have heq : (fun z ↦ (torusGreenPair ρ z : ℂ)) = (g₁ - g₂) + g₃ := by
    ext z; simp only [torusGreenPair_apply, Pi.add_apply, Pi.sub_apply, g₁, g₂, g₃, c₁, c₂, c₃,
      smul_eq_mul, div_eq_mul_inv]; push_cast; ring
  have hz2_ofReal : DifferentiableAt ℝ (fun z : ℂ ↦ ((Real.log ‖z‖) ^ 2 : ℂ)) ζ := by
    convert hz2_diff.ofReal_comp using 1
    ext z
    push_cast
    rfl
  have hd1 : DifferentiableAt ℝ g₁ ζ := hp_diff.ofReal_comp.const_smul c₁
  have hd2 : DifferentiableAt ℝ g₂ ζ := hz_diff.ofReal_comp.const_smul c₂
  have hd3 : DifferentiableAt ℝ g₃ ζ := hz2_ofReal.const_smul c₃
  have hcw : ∀ (c : ℂ) (g : ℂ → ℂ), DifferentiableAt ℝ g ζ →
      TauCeti.wirtingerDeriv (fun z ↦ c • g z) ζ 1 = c * TauCeti.wirtingerDeriv g ζ 1 := by
    intro c g hg
    rw [TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const c) hg,
      (differentiableAt_const (𝕜 := ℂ) c).wirtingerDeriv_eq_fderiv, fderiv_const_apply,
      zero_apply, zero_smul, add_zero, smul_eq_mul]
  have hw1 : TauCeti.wirtingerDeriv g₁ ζ 1 = c₁ * (logDeriv (schottkyKleinPrime ρ) ζ / 2) := by
    rw [hcw c₁ _ hp_diff.ofReal_comp, hp_w]
  have hw2 : TauCeti.wirtingerDeriv g₂ ζ 1 = c₂ * (1 / ζ / 2) := by
    rw [hcw c₂ _ hz_diff.ofReal_comp, hz_w]
  have hw3 : TauCeti.wirtingerDeriv g₃ ζ 1 = c₃ * (((Real.log ‖ζ‖ : ℝ) : ℂ) / ζ) := by
    rw [hcw c₃ _ hz2_ofReal, hz2_w]
  rw [heq, TauCeti.wirtingerDeriv_add (hd1.sub hd2) hd3, add_apply,
    TauCeti.wirtingerDeriv_sub hd1 hd2, sub_apply, hw1, hw2, hw3]
  have hlog_p := logDeriv_schottkyKleinPrime hρ0 hρ1 hζ havoid
  simp only [c₁, c₂, c₃, torusInteractionF_apply, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (1 / (4 * (Real.pi : ℂ))) * hlog_p +
    (by field_simp [hζ]; ring :
      ζ * (1 / (2 * (Real.pi : ℂ)) * (logDeriv (schottkyKleinPrime ρ) ζ / 2) -
        1 / (4 * (Real.pi : ℂ)) * (1 / ζ / 2) +
        1 / (4 * (Real.pi : ℂ) * (Real.log ρ : ℂ)) * ((Real.log ‖ζ‖ : ℂ) / ζ)) -
        1 / (4 * (Real.pi : ℂ)) * (ζ * logDeriv (schottkyKleinPrime ρ) ζ) =
      (schottkyKleinKernel ρ ζ / (2 * (Real.pi : ℂ)) - 1 / (4 * (Real.pi : ℂ)) +
        (Real.log ‖ζ‖ : ℂ) / (2 * (Real.pi : ℂ) * (Real.log ρ : ℂ))) / 2 -
        1 / (4 * (Real.pi : ℂ)) * schottkyKleinKernel ρ ζ)

/-- Near the singular point $\zeta = 1$, $K(\zeta, \sqrt{\rho}) - (\zeta - 1)^{-1} = O(1)$. -/
theorem schottkyKleinKernel_sub_pole_isBigO_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (fun ζ : ℂ ↦ schottkyKleinKernel ρ ζ - 1 / (ζ - 1))
      =O[nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ] (fun _ ↦ (1 : ℂ)) := by
  let r₀ : ℝ := max (ρ * (5 - ρ) / 4) (4 * ρ / (3 + ρ))
  have hr₀_nn : 0 ≤ r₀ :=
    le_max_of_le_left (div_nonneg (mul_nonneg hρ0.le (by linarith)) (by norm_num))
  have hr₀_lt : r₀ < 1 := max_lt
    (by
      have hpos : 0 < (4 - ρ) * (1 - ρ) / 4 :=
        div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
      linarith)
    ((div_lt_one (by linarith)).mpr (by linarith))
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + (2 * r₀ / (1 - r₀)) / (1 - ρ), ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ)
      (div_pos (sub_pos.mpr hρ1) (by norm_num : (0 : ℝ) < 4)))] with ζ hζ1 hball
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hζ1
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hζ_le : ‖ζ‖ ≤ (5 - ρ) / 4 := by
    have h := norm_le_norm_sub_add ζ 1; rw [norm_one] at h; linarith
  have hζ_ge : (3 + ρ) / 4 ≤ ‖ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ; rw [norm_one, norm_sub_rev] at h; linarith
  have hζ_inv : ‖ζ‖⁻¹ ≤ 4 / (3 + ρ) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith), mul_comm]
    calc (1 : ℝ) = ((3 + ρ) / 4) * (4 / (3 + ρ)) := by
          have : 3 + ρ ≠ 0 := by linarith
          field_simp
      _ ≤ ‖ζ‖ * (4 / (3 + ρ)) := by gcongr
  have hterm : ∀ k : ℕ, ‖schottkyKleinKernelTerm ρ ζ k‖ ≤ (2 * r₀ / (1 - r₀)) * ρ ^ k := fun k ↦ by
    have h1 : ‖(ρ : ℂ) ^ (k + 1) * ζ‖ ≤ r₀ * ρ ^ k := by
      rw [norm_mul, norm_pow_succ_ofReal hρ0.le, pow_succ']
      calc ρ * ρ ^ k * ‖ζ‖ ≤ ρ * ρ ^ k * ((5 - ρ) / 4) := by gcongr
        _ = (ρ * (5 - ρ) / 4) * ρ ^ k := by ring
        _ ≤ r₀ * ρ ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ0.le _)
    have h2 : ‖(ρ : ℂ) ^ (k + 1) / ζ‖ ≤ r₀ * ρ ^ k := by
      rw [norm_div, norm_pow_succ_ofReal hρ0.le, pow_succ', div_eq_mul_inv]
      calc ρ * ρ ^ k * ‖ζ‖⁻¹ ≤ ρ * ρ ^ k * (4 / (3 + ρ)) := by gcongr
        _ = (4 * ρ / (3 + ρ)) * ρ ^ k := by ring
        _ ≤ r₀ * ρ ^ k := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le _)
    have hpow_le : r₀ * ρ ^ k ≤ r₀ := mul_le_of_le_one_right hr₀_nn (pow_le_one₀ hρ0.le hρ1.le)
    have hlow₁ : 1 - r₀ ≤ ‖1 - (ρ : ℂ) ^ (k + 1) * ζ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) ^ (k + 1) * ζ); rw [norm_one] at h; linarith
    have hlow₂ : 1 - r₀ ≤ ‖1 - (ρ : ℂ) ^ (k + 1) / ζ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) ^ (k + 1) / ζ); rw [norm_one] at h; linarith
    rw [schottkyKleinKernelTerm_apply]
    calc ‖-(ρ : ℂ) ^ (k + 1) * ζ / (1 - (ρ : ℂ) ^ (k + 1) * ζ) +
          ((ρ : ℂ) ^ (k + 1) / ζ) / (1 - (ρ : ℂ) ^ (k + 1) / ζ)‖
        ≤ ‖-(ρ : ℂ) ^ (k + 1) * ζ / (1 - (ρ : ℂ) ^ (k + 1) * ζ)‖ +
          ‖((ρ : ℂ) ^ (k + 1) / ζ) / (1 - (ρ : ℂ) ^ (k + 1) / ζ)‖ := norm_add_le _ _
      _ = ‖(ρ : ℂ) ^ (k + 1) * ζ‖ / ‖1 - (ρ : ℂ) ^ (k + 1) * ζ‖ +
          ‖(ρ : ℂ) ^ (k + 1) / ζ‖ / ‖1 - (ρ : ℂ) ^ (k + 1) / ζ‖ := by
            rw [norm_div, neg_mul, norm_neg, norm_div]
      _ ≤ (r₀ * ρ ^ k) / (1 - r₀) + (r₀ * ρ ^ k) / (1 - r₀) := by gcongr
      _ = (2 * r₀ / (1 - r₀)) * ρ ^ k := by ring
  have hmaj : Summable fun k : ℕ ↦ (2 * r₀ / (1 - r₀)) * ρ ^ k :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left _
  have hsum : Summable (schottkyKleinKernelTerm ρ ζ) := Summable.of_norm_bounded hmaj hterm
  have htsum : ‖∑' k : ℕ, schottkyKleinKernelTerm ρ ζ k‖ ≤ (2 * r₀ / (1 - r₀)) / (1 - ρ) := by
    calc ‖∑' k : ℕ, schottkyKleinKernelTerm ρ ζ k‖ ≤ ∑' k : ℕ, ‖schottkyKleinKernelTerm ρ ζ k‖ :=
          norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' k : ℕ, (2 * r₀ / (1 - r₀)) * ρ ^ k := hsum.norm.tsum_le_tsum hterm hmaj
      _ = (2 * r₀ / (1 - r₀)) / (1 - ρ) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ1]; ring
  have hdecomp : schottkyKleinKernel ρ ζ - 1 / (ζ - 1) =
      1 + ∑' k : ℕ, schottkyKleinKernelTerm ρ ζ k := by
    rw [schottkyKleinKernel_apply]
    linear_combination (by rw [← sub_div, div_self (sub_ne_zero.mpr hζ1)] :
      ζ / (ζ - 1) - 1 / (ζ - 1) = 1)
  rw [hdecomp, norm_one, mul_one]
  exact (norm_add_le _ _).trans (by rw [norm_one]; gcongr)

/-! ### $q$-Gamma Product, Logarithmic Derivative, and Pole Structure -/

/-- Infinite-product representation of `QCalculus.qGamma`:
$\Gamma_\rho(z) = (1 - \rho)^{1 - z} \prod_{n=0}^{\infty} \frac{1 - \rho^{n+1}}{1 - \rho^{n+z}}$. -/
theorem qGamma_eq_tprod {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ}
    (havoid : ∀ n : ℕ, 1 - (ρ : ℂ) ^ ((n : ℂ) + z) ≠ 0) :
    QCalculus.qGamma ρ z = ((1 - ρ : ℝ) : ℂ) ^ ((1 : ℂ) - z) *
      ∏' n : ℕ, (1 - (ρ : ℂ) ^ (n + 1)) / (1 - (ρ : ℂ) ^ ((n : ℂ) + z)) := by
  have hq := QCalculus.qGamma_eq_mul_tprod hρ0 hρ1 havoid
  have h1ρ : ((1 - ρ : ℝ) : ℂ) = 1 - (ρ : ℂ) := by push_cast; rfl
  rw [hq, h1ρ]
  congr 1
  refine tprod_congr fun n ↦ ?_
  simp only [← Complex.cpow_natCast, Nat.cast_add, Nat.cast_one]

/-- Complex differentiability of $z \mapsto \Gamma_\rho(z)$ away from the denominator zeros. -/
theorem differentiableAt_qGamma {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ}
    (havoid : ∀ n : ℕ, 1 - (ρ : ℂ) ^ ((n : ℂ) + z) ≠ 0) :
    DifferentiableAt ℂ (QCalculus.qGamma ρ) z :=
  (QCalculus.hasDerivAt_qGamma hρ0 hρ1 havoid).differentiableAt

/-- Logarithmic derivative of `QCalculus.qGamma` equals `qDigamma`:
$\frac{\Gamma_\rho'(z)}{\Gamma_\rho(z)} = \psi_\rho(z)$ away from the denominator zeros. -/
theorem logDeriv_qGamma_eq_qDigamma {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ}
    (havoid : ∀ n : ℕ, 1 - (ρ : ℂ) ^ ((n : ℂ) + z) ≠ 0) :
    logDeriv (QCalculus.qGamma ρ) z = qDigamma ρ z :=
  QCalculus.logDeriv_qGamma hρ0 hρ1 havoid

/-- Exact characterization of the denominator zeros $1 - \rho^{n+z} = 0$ for $n \in \mathbb{N}$:
$1 - \rho^{n+z} = 0 \iff \exists k \in \mathbb{Z},\, z = -n + \frac{2\pi i k}{\log \rho}$. -/
theorem qGamma_denom_eq_zero_iff {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) (z : ℂ) :
    1 - (ρ : ℂ) ^ ((n : ℂ) + z) = 0 ↔
      ∃ k : ℤ, z = -(n : ℂ) + 2 * Real.pi * Complex.I * (k : ℂ) / ((Real.log ρ : ℝ) : ℂ) := by
  have hre_term : ∀ k : ℤ,
      (2 * Real.pi * Complex.I * (k : ℂ) / ((Real.log ρ : ℝ) : ℂ)).re = 0 := fun k ↦ by
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) =
        (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.div_ofReal_re]
    simp
  constructor
  · intro hz
    have hre : ((n : ℂ) + z).re = 0 := by
      have h1 : (ρ : ℂ) ^ ((n : ℂ) + z) = 1 := (sub_eq_zero.mp hz).symm
      have hnorm : ρ ^ ((n : ℂ) + z).re = 1 := by
        simpa [Complex.norm_cpow_eq_rpow_re_of_pos hρ0] using congrArg norm h1
      have hlog : Real.log (ρ ^ ((n : ℂ) + z).re) = Real.log 1 := congrArg Real.log hnorm
      rw [Real.log_rpow hρ0, Real.log_one, mul_eq_zero] at hlog
      exact hlog.resolve_right (Real.log_neg hρ0 hρ1).ne
    have hnreg : ¬ QCalculus.IsQGammaRegular ρ ((n : ℂ) + z) := fun hreg ↦
      hreg 0 (by simpa using hz)
    rw [QCalculus.isQGammaRegular_iff_ne_lattice hρ0 hρ1] at hnreg
    push Not at hnreg
    obtain ⟨m, k, hmk⟩ := hnreg
    have hm0 : m = 0 := by
      have hmre := congrArg Complex.re hmk
      rw [hre, Complex.add_re, Complex.neg_re, Complex.natCast_re, hre_term, add_zero] at hmre
      exact_mod_cast (neg_eq_zero.mp hmre.symm)
    subst hm0
    refine ⟨k, ?_⟩
    linear_combination hmk
  · rintro ⟨k, rfl⟩
    have hreg1 : QCalculus.IsQGammaRegular ρ (((n : ℂ) + (-(n : ℂ) +
        2 * Real.pi * Complex.I * (k : ℂ) / ((Real.log ρ : ℝ) : ℂ))) + 1) := by
      refine QCalculus.isQGammaRegular_of_re_pos hρ0 hρ1 ?_
      simp [hre_term k]
    have hnreg : ¬ QCalculus.IsQGammaRegular ρ ((n : ℂ) + (-(n : ℂ) +
        2 * Real.pi * Complex.I * (k : ℂ) / ((Real.log ρ : ℝ) : ℂ))) := by
      rw [QCalculus.isQGammaRegular_iff_ne_lattice hρ0 hρ1]
      push Not
      exact ⟨0, k, by simp⟩
    rw [QCalculus.isQGammaRegular_def] at hnreg
    push Not at hnreg
    obtain ⟨m, hm⟩ := hnreg
    rcases m with _ | m
    · simpa using hm
    · exfalso
      exact hreg1 m (by convert hm using 2; push_cast; ring_nf)

/-- Counterexample showing the pole lattice $z_{n,k}$ in Appendix A holds only for
$n \in \mathbb{N}$ rather than all $n \in \mathbb{Z}$: at $n = -1, k = 0$ ($z_{-1,0} = 1$),
$\Gamma_\rho$ is complex-differentiable and satisfies $\Gamma_\rho(1) = 1$. -/
theorem qGamma_regular_at_neg_one_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableAt ℂ (QCalculus.qGamma ρ) 1 ∧ QCalculus.qGamma ρ 1 = 1 :=
  ⟨differentiableAt_qGamma hρ0 hρ1 (QCalculus.isQGammaRegular_one hρ0 hρ1),
    QCalculus.qGamma_one hρ0 hρ1⟩

/-! ### $q$-Digamma Shift, Closed-Form Representation, and Evaluation at $\zeta = i$ -/

/-- Shift identity $\psi_\rho(u + 1) - \psi_\rho(u) = -\frac{(\log \rho)\rho^u}{1 - \rho^u}$
for the $q$-digamma function ($0 < \rho < 1$). -/
theorem qDigamma_shift {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : ℂ}
    (havoid : ∀ n : ℕ, 1 - (ρ : ℂ) ^ ((n : ℂ) + u) ≠ 0) :
    qDigamma ρ (u + 1) - qDigamma ρ u =
      -(((Real.log ρ : ℝ) : ℂ) * (ρ : ℂ) ^ u) / (1 - (ρ : ℂ) ^ u) :=
  QCalculus.qDigamma_add_one_sub hρ0 hρ1 havoid (by simpa using havoid 0)

/-- Closed-form $q$-digamma representation of the Schottky--Klein kernel
$K(e^z, \sqrt{\rho}) = \frac{1}{1 - e^z} + \frac{1}{\log \rho}
\left[\psi_\rho\left(-\frac{z}{\log \rho}\right) -
\psi_\rho\left(\frac{z}{\log \rho}\right)\right]$. -/
theorem schottkyKleinKernel_exp_eq_qDigamma {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : ℂ}
    (havoid : ∀ k : ℤ, Complex.exp z ≠ (ρ : ℂ) ^ k) :
    schottkyKleinKernel ρ (Complex.exp z) =
      1 / (1 - Complex.exp z) +
        (qDigamma ρ (-z / ((Real.log ρ : ℝ) : ℂ)) - qDigamma ρ (z / ((Real.log ρ : ℝ) : ℂ))) /
          ((Real.log ρ : ℝ) : ℂ) := by
  have hL : ((Real.log ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hρ0 hρ1.ne)
  have hpos : ∀ n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + z / ((Real.log ρ : ℝ) : ℂ)) =
      (ρ : ℂ) ^ n * Complex.exp z := fun n ↦ by
    rw [ofReal_cpow_eq_exp hρ0, ofReal_pow_eq_exp hρ0, ← Complex.exp_add]
    congr 1; field_simp [hL]
  have hneg : ∀ n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + (-z / ((Real.log ρ : ℝ) : ℂ))) =
      (ρ : ℂ) ^ n / Complex.exp z := fun n ↦ by
    rw [ofReal_cpow_eq_exp hρ0, ofReal_pow_eq_exp hρ0, div_eq_mul_inv, ← Complex.exp_sub]
    congr 1; field_simp [hL]; ring
  have hreg_pos : QCalculus.IsQGammaRegular ρ (z / ((Real.log ρ : ℝ) : ℂ)) := by
    intro n h
    rw [hpos n] at h
    apply havoid (-(n : ℤ))
    have hρn : ((ρ : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ0.ne')
    rw [zpow_neg, zpow_natCast]
    calc Complex.exp z = ((ρ : ℂ) ^ n)⁻¹ * ((ρ : ℂ) ^ n * Complex.exp z) := by field_simp [hρn]
      _ = ((ρ : ℂ) ^ n)⁻¹ := by rw [(sub_eq_zero.mp h).symm, mul_one]
  have hreg_neg : QCalculus.IsQGammaRegular ρ (-z / ((Real.log ρ : ℝ) : ℂ)) := by
    intro n h
    rw [hneg n] at h
    apply havoid (n : ℤ)
    rw [zpow_natCast]
    have hez : Complex.exp z ≠ 0 := Complex.exp_ne_zero _
    calc Complex.exp z = Complex.exp z * ((ρ : ℂ) ^ n / Complex.exp z) := by
          rw [(sub_eq_zero.mp h).symm, mul_one]
      _ = (ρ : ℂ) ^ n := by field_simp [hez]
  have hsum_pos : Summable fun n : ℕ ↦
      (ρ : ℂ) ^ ((n : ℂ) + z / ((Real.log ρ : ℝ) : ℂ)) /
        (1 - (ρ : ℂ) ^ ((n : ℂ) + z / ((Real.log ρ : ℝ) : ℂ))) :=
    QCalculus.summable_qDigammaTerm hρ0 hρ1 hreg_pos
  have hsum_neg : Summable fun n : ℕ ↦
      (ρ : ℂ) ^ ((n : ℂ) + (-z / ((Real.log ρ : ℝ) : ℂ))) /
        (1 - (ρ : ℂ) ^ ((n : ℂ) + (-z / ((Real.log ρ : ℝ) : ℂ)))) :=
    QCalculus.summable_qDigammaTerm hρ0 hρ1 hreg_neg
  have hsum_comb : Summable fun n : ℕ ↦
      ((ρ : ℂ) ^ n / Complex.exp z) / (1 - (ρ : ℂ) ^ n / Complex.exp z) -
        ((ρ : ℂ) ^ n * Complex.exp z) / (1 - (ρ : ℂ) ^ n * Complex.exp z) :=
    (hsum_neg.sub hsum_pos).congr fun n ↦ by rw [hpos n, hneg n]
  simp only [qDigamma_apply]
  have hdiff : ((-((Real.log (1 - ρ) : ℝ) : ℂ) + ((Real.log ρ : ℝ) : ℂ) *
      ∑' n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + -z / ((Real.log ρ : ℝ) : ℂ)) /
        (1 - (ρ : ℂ) ^ ((n : ℂ) + -z / ((Real.log ρ : ℝ) : ℂ)))) -
      (-((Real.log (1 - ρ) : ℝ) : ℂ) + ((Real.log ρ : ℝ) : ℂ) *
        ∑' n : ℕ, (ρ : ℂ) ^ ((n : ℂ) + z / ((Real.log ρ : ℝ) : ℂ)) /
          (1 - (ρ : ℂ) ^ ((n : ℂ) + z / ((Real.log ρ : ℝ) : ℂ))))) /
      ((Real.log ρ : ℝ) : ℂ) =
      ∑' n : ℕ, (((ρ : ℂ) ^ n / Complex.exp z) / (1 - (ρ : ℂ) ^ n / Complex.exp z) -
        ((ρ : ℂ) ^ n * Complex.exp z) / (1 - (ρ : ℂ) ^ n * Complex.exp z)) := by
    rw [show ∀ a b : ℂ, (-((Real.log (1 - ρ) : ℝ) : ℂ) + ((Real.log ρ : ℝ) : ℂ) * a) -
        (-((Real.log (1 - ρ) : ℝ) : ℂ) + ((Real.log ρ : ℝ) : ℂ) * b) =
        ((Real.log ρ : ℝ) : ℂ) * (a - b) from fun _ _ ↦ by ring,
      mul_div_cancel_left₀ _ hL, ← hsum_neg.tsum_sub hsum_pos]
    exact tsum_congr fun n ↦ by rw [hpos n, hneg n]
  rw [hdiff, hsum_comb.tsum_eq_zero_add, schottkyKleinKernel_apply]
  simp only [pow_zero, one_mul, schottkyKleinKernelTerm_apply]
  have h1ez : 1 - Complex.exp z ≠ 0 := sub_ne_zero.mpr (by simpa using (havoid 0).symm)
  have hez1 : Complex.exp z - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using havoid 0)
  have h1ez_inv : 1 - 1 / Complex.exp z ≠ 0 := fun h ↦ h1ez (by
    have hq : 1 / Complex.exp z = 1 := (sub_eq_zero.mp h).symm
    rw [one_div, inv_eq_one] at hq
    rw [hq, sub_self])
  have hhead : 1 / (1 - Complex.exp z) +
      ((1 / Complex.exp z) / (1 - 1 / Complex.exp z) - Complex.exp z / (1 - Complex.exp z)) =
      Complex.exp z / (Complex.exp z - 1) := by
    field_simp [Complex.exp_ne_zero z, h1ez, hez1, h1ez_inv]; ring
  have htail : (∑' k : ℕ, (((ρ : ℂ) ^ (k + 1) / Complex.exp z) /
      (1 - (ρ : ℂ) ^ (k + 1) / Complex.exp z) -
        ((ρ : ℂ) ^ (k + 1) * Complex.exp z) / (1 - (ρ : ℂ) ^ (k + 1) * Complex.exp z))) =
      ∑' k : ℕ, (-(ρ : ℂ) ^ (k + 1) * Complex.exp z / (1 - (ρ : ℂ) ^ (k + 1) * Complex.exp z) +
        ((ρ : ℂ) ^ (k + 1) / Complex.exp z) / (1 - (ρ : ℂ) ^ (k + 1) / Complex.exp z)) :=
    tsum_congr fun k ↦ by ring
  rw [htail, ← add_assoc, hhead]

/-- Closed-form $\zeta$-variable $q$-digamma representation of $K(\zeta, \sqrt{\rho})$ for all
$\zeta \neq 0$ avoiding the lattice $\rho^{\mathbb{Z}}$. -/
theorem schottkyKleinKernel_eq_qDigamma_log {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ζ : ℂ}
    (hζ : ζ ≠ 0) (havoid : ∀ k : ℤ, ζ ≠ (ρ : ℂ) ^ k) :
    schottkyKleinKernel ρ ζ =
      1 / (1 - ζ) +
        (qDigamma ρ (Complex.log ζ⁻¹ / ((Real.log ρ : ℝ) : ℂ)) -
          qDigamma ρ (Complex.log ζ / ((Real.log ρ : ℝ) : ℂ))) /
          ((Real.log ρ : ℝ) : ℂ) := by
  have hexp : Complex.exp (Complex.log ζ) = ζ := Complex.exp_log hζ
  have h := schottkyKleinKernel_exp_eq_qDigamma hρ0 hρ1 (fun k ↦ by rw [hexp]; exact havoid k)
  rw [hexp] at h
  have hlog_inv : qDigamma ρ (Complex.log ζ⁻¹ / ((Real.log ρ : ℝ) : ℂ)) =
      qDigamma ρ (-Complex.log ζ / ((Real.log ρ : ℝ) : ℂ)) := by
    have hL : ((Real.log ρ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hρ0 hρ1.ne)
    have hpow : ∀ n : ℕ,
        (ρ : ℂ) ^ ((n : ℂ) + Complex.log ζ⁻¹ / ((Real.log ρ : ℝ) : ℂ)) =
          (ρ : ℂ) ^ ((n : ℂ) + -Complex.log ζ / ((Real.log ρ : ℝ) : ℂ)) := fun n ↦ by
      rw [ofReal_cpow_eq_exp hρ0, ofReal_cpow_eq_exp hρ0, mul_add, mul_add,
        mul_div_cancel₀ _ hL, mul_div_cancel₀ _ hL, Complex.exp_add, Complex.exp_add,
        Complex.exp_log (inv_ne_zero hζ), Complex.exp_neg, hexp]
    simp only [qDigamma_apply]
    congr 2
    exact tsum_congr fun n ↦ by rw [hpow n]
  rwa [hlog_inv]

/-- The point $\zeta = i$ avoids every integral power $\rho^k$ for $\rho \in \mathbb{R}$. -/
theorem I_ne_ofReal_zpow (ρ : ℝ) (k : ℤ) :
    Complex.I ≠ (ρ : ℂ) ^ k := by
  intro h; have him := congrArg Complex.im h; simp [← Complex.ofReal_zpow] at him

/-- Strict negativity $\mathrm{Im}\,K(i, \sqrt{\rho}) < 0$ for all $0 < \rho < 1$. -/
theorem schottkyKleinKernel_I_im_neg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (schottkyKleinKernel ρ Complex.I).im < 0 := by
  have hsum := summable_schottkyKleinKernel hρ0 hρ1 Complex.I_ne_zero (I_ne_ofReal_zpow ρ)
  have hterm : ∀ k : ℕ, (schottkyKleinKernelTerm ρ Complex.I k).im =
      -2 * ρ ^ (k + 1) / (1 + ρ ^ (2 * (k + 1))) := fun k ↦ by
    let a : ℝ := ρ ^ (k + 1)
    have ha_pos : 0 < a := pow_pos hρ0 (k + 1)
    have hden1 : 1 - (a : ℂ) * Complex.I ≠ 0 := fun h ↦
      ha_pos.ne' (by simpa using congrArg Complex.im h)
    have hden2 : 1 + (a : ℂ) * Complex.I ≠ 0 := fun h ↦
      ha_pos.ne' (by simpa using congrArg Complex.im h)
    have ha2 : (1 + (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : 1 + a ^ 2 ≠ 0)
    have halg : schottkyKleinKernelTerm ρ Complex.I k =
        ((-2 * a / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [schottkyKleinKernelTerm_apply, show (ρ : ℂ) ^ (k + 1) = (a : ℂ) by simp [a],
        show (a : ℂ) / Complex.I = -(a : ℂ) * Complex.I by rw [div_eq_mul_inv, Complex.inv_I]; ring,
        show 1 - -(a : ℂ) * Complex.I = 1 + (a : ℂ) * Complex.I by ring]
      push_cast
      field_simp [hden1, hden2, ha2]
      ring_nf; rw [Complex.I_sq]; ring
    rw [halg]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    dsimp [a]; ring_nf
  have htsum_nonpos : (∑' k : ℕ, schottkyKleinKernelTerm ρ Complex.I k).im ≤ 0 := by
    change Complex.imCLM (∑' k : ℕ, schottkyKleinKernelTerm ρ Complex.I k) ≤ 0
    rw [Complex.imCLM.map_tsum hsum]
    refine tsum_nonpos fun k ↦ ?_
    change (schottkyKleinKernelTerm ρ Complex.I k).im ≤ 0
    rw [hterm k]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [pow_pos hρ0 (k + 1)]) (by positivity)
  have hhead : (Complex.I / (Complex.I - 1)).im = -(1 / 2 : ℝ) := by
    have hI1 : Complex.I - 1 ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    rw [show Complex.I / (Complex.I - 1) = (1 - Complex.I) / 2 by
      field_simp [hI1]; linear_combination Complex.I_sq]
    norm_num
  rw [schottkyKleinKernel_apply, Complex.add_im, hhead]
  linarith

/-- Strict negativity $\mathrm{Im}\,F(i) < 0$ for all $0 < \rho < 1$. -/
theorem torusInteractionF_I_im_neg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (torusInteractionF ρ Complex.I).im < 0 := by
  have hk := schottkyKleinKernel_I_im_neg hρ0 hρ1
  rw [torusInteractionF_apply, Complex.norm_I, Real.log_one, zero_div, Complex.ofReal_zero,
    add_zero, Complex.sub_im,
    show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    show (1 / (4 * (Real.pi : ℂ))) = ((1 / (4 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_im, Complex.ofReal_im, sub_zero]
  exact div_neg_of_neg_of_pos hk (by positivity)

end

end Papers.arxiv_2604_23857
