module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.HigherOrderTime
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gravitational Source Transform, Second-Order Accuracy, and Hydrostatic Reconstruction

Formalization of Sections 4.1 and 4.2 of Artiano, Ranocha, and Samantaray, *Asymptotic-Preserving
and Well-Balanced Linearly Implicit IMEX Schemes for the Anelastic Limit of the Isentropic Euler
Equations with Gravity* (`arXiv:2604.11573`):

- `staggeredDiff` ($\delta_{x_1}$) and `staggeredAvg` ($\mu_{x_1}$): 1D staggered finite-difference
  operators on interface/cell-centered grid functions;
- `gravTransformH` ($H(x_1)$ in `\label{eq:source_transform}`): gravitational exponential
  potential transform satisfying $\rho\,\partial_{x_1}\phi = -p e^{-H}\partial_x e^H$;
- `discreteGravSource` ($\mathcal{S}_i$ in `\label{eq:grav_sour_disc}`) and
  `discretePenalizationSource` ($\tilde{\mathcal{S}}_i$ in `\label{eq:num_source}`):
  well-balanced cell-centered gravitational and penalization source discretizations;
- `discreteGravSource_secondOrder_error_bound`: rigorous $\mathcal{O}(\Delta x_1^2)$ Taylor
  remainder bound showing that `discreteGravSource` approximates $\rho(x_i)\phi'(x_i)$ to
  second order when $\beta$ satisfies the pointwise potential relation, together with the
  explicit counterexamples `source_2ndo_printed_eq_false` and
  `discreteGravSource_nonEquilibrium_counterexample`;
- `balancePreservingVar`, `reconstructPressure`, `reconstructDensity`: balance-preserving
  variables $\boldsymbol{\omega} = (p e^{-H}, u)$ and hydrostatic
  interface reconstruction preserving steady states (`u = 0`, `p e^{-H} = const`) identically.

## Main declarations

- `Papers.arxiv_2604_11573.staggeredDiff`, `Papers.arxiv_2604_11573.staggeredAvg`,
  `Papers.arxiv_2604_11573.staggeredDiff_const`, `Papers.arxiv_2604_11573.staggeredAvg_const`.
- `Papers.arxiv_2604_11573.gravTransformBeta`, `Papers.arxiv_2604_11573.gravTransformH`,
  `Papers.arxiv_2604_11573.exp_gravTransformH_eq`,
  `Papers.arxiv_2604_11573.isentropicPressure_eqDensity_eq_exp_gravTransformH`,
  `Papers.arxiv_2604_11573.neg_pressure_mul_exp_neg_gravTransformH_deriv_exp`.
- `Papers.arxiv_2604_11573.discreteGravSource`,
  `Papers.arxiv_2604_11573.discretePenalizationSource`,
  `Papers.arxiv_2604_11573.discreteGravSource_eq_pow_diff`,
  `Papers.arxiv_2604_11573.centeredDiff_deriv_error_bound`,
  `Papers.arxiv_2604_11573.discreteGravSource_secondOrder_error_bound`,
  `Papers.arxiv_2604_11573.source_2ndo_printed_eq_false`,
  `Papers.arxiv_2604_11573.discreteGravSource_nonEquilibrium_counterexample`.
- `Papers.arxiv_2604_11573.balancePreservingVar`,
  `Papers.arxiv_2604_11573.balancePreservingVar_eqDensity_eq`,
  `Papers.arxiv_2604_11573.reconstructPressure`, `Papers.arxiv_2604_11573.reconstructDensity`,
  `Papers.arxiv_2604_11573.linearReconstructLeft`,
  `Papers.arxiv_2604_11573.linearReconstructRight`,
  `Papers.arxiv_2604_11573.balancePreservingReconstruction_preserves_steadyState`.

## Source correspondence

- `ex_article.tex`:
  - Section 4: `staggeredDiff`, `staggeredAvg`.
  - Section 4.1:
    `gravTransformBeta`, `gravTransformH`,
    `neg_pressure_mul_exp_neg_gravTransformH_deriv_exp`, `discreteGravSource`,
    `discreteGravSource_secondOrder_error_bound`.
  - Section 4.2:
    `balancePreservingVar`, `reconstructPressure`, `reconstructDensity`,
    `balancePreservingReconstruction_preserves_steadyState`.

## Formalization Notes

- `\label{eq:source_2ndo}` (`ex_article.tex:663–667`): the printed right-hand side carries an
  erroneous factor $p_i^{1/(\gamma-1)}$ and mismatched $(\gamma - 1)/\gamma$ factor, refuted in
  `source_2ndo_printed_eq_false`; furthermore, second-order consistency of `discreteGravSource`
  with $\rho_i \phi'(x_i)$ requires $\beta - \phi(x_i) = \frac{\gamma}{\gamma - 1}
  \rho_i^{\gamma - 1}$ (`discreteGravSource_nonEquilibrium_counterexample`).
-/

open MeasureTheory NumericalAnalysis.FiniteVolume
open scoped Topology

namespace Papers.arxiv_2604_11573

public section

section DiscreteOperators

/-- Staggered finite difference $\delta_{x_1} \omega_i = \omega_{i+1/2} - \omega_{i-1/2}$
between right interface $i$ and left interface $i - 1$ of cell $i$. -/
@[expose] def staggeredDiff (ω : ℤ → ℝ) (i : ℤ) : ℝ :=
  ω i - ω (i - 1)

lemma staggeredDiff_def (ω : ℤ → ℝ) (i : ℤ) :
    staggeredDiff ω i = ω i - ω (i - 1) := rfl

lemma staggeredDiff_apply (ω : ℤ → ℝ) (i : ℤ) :
    staggeredDiff ω i = ω i - ω (i - 1) := rfl

/-- Staggered cell-center average $\mu_{x_1} \omega_i = (\omega_{i+1/2} + \omega_{i-1/2}) / 2$. -/
@[expose] noncomputable def staggeredAvg (ω : ℤ → ℝ) (i : ℤ) : ℝ :=
  (ω i + ω (i - 1)) / 2

lemma staggeredAvg_def (ω : ℤ → ℝ) (i : ℤ) :
    staggeredAvg ω i = (ω i + ω (i - 1)) / 2 := rfl

lemma staggeredAvg_apply (ω : ℤ → ℝ) (i : ℤ) :
    staggeredAvg ω i = (ω i + ω (i - 1)) / 2 := rfl

@[simp]
theorem staggeredDiff_const (c : ℝ) (i : ℤ) :
    staggeredDiff (fun _ ↦ c) i = 0 := by
  simp [staggeredDiff_apply]

@[simp]
theorem staggeredAvg_const (c : ℝ) (i : ℤ) :
    staggeredAvg (fun _ ↦ c) i = c := by
  simp [staggeredAvg_apply]

end DiscreteOperators

section GravitationalSourceTransform

/-- Potential constant $\beta = \frac{\gamma}{\gamma - 1}\rho_{\mathrm{eq}}^{\gamma - 1}(x) +
\phi(x)$ appearing in `\label{eq:source_transform}` (for $\rho_{\mathrm{eq}} =
\left(C_0 - \frac{\gamma-1}{\gamma}\phi\right)^{1/(\gamma-1)}$, $\beta = \frac{\gamma}{\gamma-1}
C_0$). -/
@[expose] noncomputable def gravTransformBeta (γ C₀ : ℝ) : ℝ :=
  γ / (γ - 1) * C₀

lemma gravTransformBeta_def (γ C₀ : ℝ) :
    gravTransformBeta γ C₀ = γ / (γ - 1) * C₀ := rfl

/-- On any point where $C_0 - \frac{\gamma-1}{\gamma}\phi(x) > 0$, the local formula
$\frac{\gamma}{\gamma-1}\rho_{\mathrm{eq}}(x)^{\gamma-1} + \phi(x)$ equals the constant
`gravTransformBeta γ C₀`. -/
theorem gravTransformBeta_eq_of_eqDensity
    {γ C₀ : ℝ} (hγ : 1 < γ) {φ : ℝ → ℝ} {x : ℝ}
    (hbase : 0 < C₀ - (γ - 1) / γ * φ x) :
    γ / (γ - 1) * ((C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))) ^ (γ - 1) + φ x =
      gravTransformBeta γ C₀ := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hrpow : ((C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))) ^ (γ - 1) =
      C₀ - (γ - 1) / γ * φ x := by
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hγ1, Real.rpow_one]
  rw [hrpow, gravTransformBeta_def]
  field_simp [hγ0, hγ1]
  ring

/-- Exponential gravitational potential transform $H(x) := \frac{\gamma}{\gamma - 1} \log
\left(\frac{\gamma - 1}{\gamma}(\beta - \phi(x))\right)$. -/
@[expose] noncomputable def gravTransformH (γ β : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  γ / (γ - 1) * Real.log ((γ - 1) / γ * (β - φ x))

lemma gravTransformH_def (γ β : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    gravTransformH γ β φ x = γ / (γ - 1) * Real.log ((γ - 1) / γ * (β - φ x)) := rfl

/-- Exponential of `gravTransformH`: $e^{H(x)} = \left(\frac{\gamma - 1}{\gamma}
(\beta - \phi(x))\right)^{\frac{\gamma}{\gamma - 1}}$ whenever $\frac{\gamma - 1}{\gamma}
(\beta - \phi(x)) > 0$. -/
theorem exp_gravTransformH_eq {γ β : ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hpos : 0 < (γ - 1) / γ * (β - φ x)) :
    Real.exp (gravTransformH γ β φ x) =
      ((γ - 1) / γ * (β - φ x)) ^ (γ / (γ - 1)) := by
  rw [gravTransformH_def, mul_comm, Real.exp_mul, Real.exp_log hpos]

/-- Equilibrium pressure identity: for $\beta = \frac{\gamma}{\gamma-1} C_0$, the equilibrium
density $\rho_{\mathrm{eq}}(x) = \left(C_0 - \frac{\gamma-1}{\gamma}\phi(x)\right)^{1/(\gamma-1)}$
satisfies $P(\rho_{\mathrm{eq}}(x)) = e^{H(x)}$, so $P(\rho_{\mathrm{eq}}(x)) e^{-H(x)} = 1$. -/
theorem isentropicPressure_eqDensity_eq_exp_gravTransformH
    {γ C₀ : ℝ} (hγ : 1 < γ) {φ : ℝ → ℝ} {x : ℝ}
    (hbase : 0 < C₀ - (γ - 1) / γ * φ x) :
    isentropicPressure γ ((C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))) =
      Real.exp (gravTransformH γ (gravTransformBeta γ C₀) φ x) := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have harg : (γ - 1) / γ * (gravTransformBeta γ C₀ - φ x) = C₀ - (γ - 1) / γ * φ x := by
    rw [gravTransformBeta_def]
    field_simp [hγ0, hγ1]
  rw [exp_gravTransformH_eq (by rw [harg]; exact hbase), harg, isentropicPressure_apply,
    ← Real.rpow_mul hbase.le, one_div_mul_eq_div]

/-- Continuous gravitational source identity: when $\beta =
\frac{\gamma}{\gamma - 1} C_0$ matches the equilibrium density $\rho(x) =
\left(C_0 - \frac{\gamma-1}{\gamma}\phi(x)\right)^{1/(\gamma-1)}$ (or at any state with
$\beta - \phi(x) = \frac{\gamma}{\gamma-1}\rho(x)^{\gamma-1}$),
$-p e^{-H(x)} \frac{\mathrm{d}}{\mathrm{d}x} e^{H(x)} = \rho \phi'(x)$. -/
theorem neg_pressure_mul_exp_neg_gravTransformH_deriv_exp
    {γ β ρ : ℝ} (hγ : 1 < γ) {φ : ℝ → ℝ} {φ' x : ℝ}
    (hφ : HasDerivAt φ φ' x)
    (hρ_pos : 0 < ρ)
    (hβ_rel : β - φ x = γ / (γ - 1) * ρ ^ (γ - 1)) :
    HasDerivAt (fun y ↦ Real.exp (gravTransformH γ β φ y))
      (-(ρ * φ' * Real.exp (gravTransformH γ β φ x) / isentropicPressure γ ρ)) x ∧
    -(isentropicPressure γ ρ) * Real.exp (-gravTransformH γ β φ x) *
        deriv (fun y ↦ Real.exp (gravTransformH γ β φ y)) x = ρ * φ' := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have harg_val : (γ - 1) / γ * (β - φ x) = ρ ^ (γ - 1) := by
    rw [hβ_rel]
    field_simp [hγ0, hγ1]
  have harg_pos : 0 < (γ - 1) / γ * (β - φ x) := by
    rw [harg_val]
    exact Real.rpow_pos_of_pos hρ_pos _
  have harg_deriv : HasDerivAt (fun y ↦ (γ - 1) / γ * (β - φ y))
      (-((γ - 1) / γ * φ')) x := by
    have h1 := (hasDerivAt_const x β).sub hφ
    simpa [mul_neg] using h1.const_mul ((γ - 1) / γ)
  have hlog_deriv : HasDerivAt (fun y ↦ Real.log ((γ - 1) / γ * (β - φ y)))
      ((-((γ - 1) / γ * φ')) / ((γ - 1) / γ * (β - φ x))) x :=
    harg_deriv.log harg_pos.ne'
  have hH_deriv : HasDerivAt (gravTransformH γ β φ)
      (-(φ' / ((γ - 1) / γ * (β - φ x)))) x := by
    change HasDerivAt (fun y ↦ γ / (γ - 1) * Real.log ((γ - 1) / γ * (β - φ y))) _ x
    refine (hlog_deriv.const_mul (γ / (γ - 1))).congr_deriv ?_
    field_simp [hγ0, hγ1]
  have hexp_deriv : HasDerivAt (fun y ↦ Real.exp (gravTransformH γ β φ y))
      (Real.exp (gravTransformH γ β φ x) * (-(φ' / ((γ - 1) / γ * (β - φ x))))) x :=
    hH_deriv.exp
  have hpow_rel : isentropicPressure γ ρ = ρ * ρ ^ (γ - 1) := by
    rw [isentropicPressure_apply]
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hρ_pos, Real.rpow_one]
  have hexp_deriv' : HasDerivAt (fun y ↦ Real.exp (gravTransformH γ β φ y))
      (-(ρ * φ' * Real.exp (gravTransformH γ β φ x) / isentropicPressure γ ρ)) x := by
    refine hexp_deriv.congr_deriv ?_
    rw [harg_val, hpow_rel]
    have hρ1_ne : ρ ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hρ_pos _).ne'
    field_simp [hρ_pos.ne', hρ1_ne]
  refine ⟨hexp_deriv', ?_⟩
  rw [hexp_deriv'.deriv, Real.exp_neg]
  have hexp_pos : Real.exp (gravTransformH γ β φ x) ≠ 0 := (Real.exp_pos _).ne'
  have hp_ne : isentropicPressure γ ρ ≠ 0 := by
    rw [isentropicPressure_apply]
    exact (Real.rpow_pos_of_pos hρ_pos _).ne'
  field_simp [hexp_pos, hp_ne]

/-- Cell-centered well-balanced gravitational source discretization:
$\mathcal{S}_i := -p_i e^{-H_i} \frac{e^{H_{i+1/2}} - e^{H_{i-1/2}}}{\Delta x_1}$ on cell $i$ with
center $x_i = i\,\Delta x_1$ and interfaces $x_{i\pm 1/2} = (i \pm 1/2)\,\Delta x_1$. -/
@[expose] noncomputable def discreteGravSource
    (γ β dx : ℝ) (φ : ℝ → ℝ) (p : ℤ → ℝ) (i : ℤ) : ℝ :=
  -(p i) * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) *
    ((Real.exp (gravTransformH γ β φ (cellRightEdge dx i)) -
      Real.exp (gravTransformH γ β φ (cellLeftEdge dx i))) / dx)

lemma discreteGravSource_def (γ β dx : ℝ) (φ : ℝ → ℝ) (p : ℤ → ℝ) (i : ℤ) :
    discreteGravSource γ β dx φ p i =
      -(p i) * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) *
        ((Real.exp (gravTransformH γ β φ (cellRightEdge dx i)) -
          Real.exp (gravTransformH γ β φ (cellLeftEdge dx i))) / dx) := rfl

/-- Penalization source discretization:
$\tilde{\mathcal{S}}_i := \frac{\rho_i}{\rho_{\mathrm{eq}, i}} \frac{\rho_{\mathrm{eq}, i+1} -
\rho_{\mathrm{eq}, i-1}}{2\,\Delta x_1}$. -/
@[expose] noncomputable def discretePenalizationSource
    (dx : ℝ) (ρeq ρ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (ρ i / ρeq i) * centralDiff dx ρeq i

lemma discretePenalizationSource_def (dx : ℝ) (ρeq ρ : ℤ → ℝ) (i : ℤ) :
    discretePenalizationSource dx ρeq ρ i =
      (ρ i / ρeq i) * centralDiff dx ρeq i := rfl

/-- Auxiliary rewriting of the difference quotient
$\frac{e^{H_{i+1/2}} - e^{H_{i-1/2}}}{\Delta x_1}$ using `gravTransformH` directly
(`\label{eq:source_2ndo}` corrected): rewriting each exponential factor
`Real.exp (gravTransformH ...)` as a fractional power of
$\frac{\gamma - 1}{\gamma}(\beta - \phi(x))$. -/
theorem discreteGravSource_eq_pow_diff
    {γ β dx : ℝ} {φ : ℝ → ℝ} {p : ℤ → ℝ} {i : ℤ}
    (hposC : 0 < (γ - 1) / γ * (β - φ (cellCenter dx i)))
    (hposR : 0 < (γ - 1) / γ * (β - φ (cellRightEdge dx i)))
    (hposL : 0 < (γ - 1) / γ * (β - φ (cellLeftEdge dx i))) :
    discreteGravSource γ β dx φ p i =
      -(p i) * ((γ - 1) / γ * (β - φ (cellCenter dx i))) ^ (-(γ / (γ - 1))) *
        ((((γ - 1) / γ * (β - φ (cellRightEdge dx i))) ^ (γ / (γ - 1)) -
          ((γ - 1) / γ * (β - φ (cellLeftEdge dx i))) ^ (γ / (γ - 1))) / dx) := by
  rw [discreteGravSource_def, exp_gravTransformH_eq hposR, exp_gravTransformH_eq hposL,
    Real.exp_neg, exp_gravTransformH_eq hposC, ← Real.rpow_neg hposC.le]

/-- Second-order Taylor bound for centered differences of any $C^3$ function $g$ on an open interval
$U \supseteq [x_0 - h, x_0 + h]$:
$\left|\frac{g(x_0 + h) - g(x_0 - h)}{2 h} - g'(x_0)\right| \le \frac{M}{6} h^2$ when
$|g'''(y)| \le M$ on $[x_0 - h, x_0 + h]$ and $h > 0$. -/
theorem centeredDiff_deriv_error_bound
    {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {x₀ h M : ℝ} (hh : 0 < h)
    (hsub : Set.Icc (x₀ - h) (x₀ + h) ⊆ U)
    (hg : ContDiffOn ℝ 3 g U)
    (hM : ∀ y ∈ Set.Icc (x₀ - h) (x₀ + h), |iteratedDeriv 3 g y| ≤ M) :
    |(g (x₀ + h) - g (x₀ - h)) / (2 * h) - deriv g x₀| ≤ M / 6 * h ^ 2 := by
  let fPos : ℝ → ℝ := fun t ↦ g (x₀ + t)
  let fNeg : ℝ → ℝ := fun t ↦ g (x₀ - t)
  have hIcc_pos : Set.Icc 0 h ⊆ (fun t : ℝ ↦ x₀ + t) ⁻¹' U := fun t ht ↦
    hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_neg : Set.Icc 0 h ⊆ (fun t : ℝ ↦ x₀ - t) ⁻¹' U := fun t ht ↦
    hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfPos_U : ContDiffOn ℝ 3 fPos ((fun t : ℝ ↦ x₀ + t) ⁻¹' U) :=
    hg.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ ht ↦ ht)
  have hfNeg_U : ContDiffOn ℝ 3 fNeg ((fun t : ℝ ↦ x₀ - t) ⁻¹' U) :=
    hg.comp (contDiff_const.sub contDiff_id).contDiffOn (fun _ ht ↦ ht)
  have hfPos_Icc : ContDiffOn ℝ 3 fPos (Set.Icc 0 h) := hfPos_U.mono hIcc_pos
  have hfNeg_Icc : ContDiffOn ℝ 3 fNeg (Set.Icc 0 h) := hfNeg_U.mono hIcc_neg
  have hU_pos : IsOpen ((fun t : ℝ ↦ x₀ + t) ⁻¹' U) :=
    hU.preimage (continuous_const.add continuous_id)
  have hU_neg : IsOpen ((fun t : ℝ ↦ x₀ - t) ⁻¹' U) :=
    hU.preimage (continuous_const.sub continuous_id)
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 h) := uniqueDiffOn_Icc hh
  have hx₀_U : x₀ ∈ U := hsub ⟨by linarith, by linarith⟩
  have hg_at : ContDiffAt ℝ 3 g x₀ := hg.contDiffAt (hU.mem_nhds hx₀_U)
  have hfPos_at0 : ContDiffAt ℝ 3 fPos 0 :=
    hfPos_U.contDiffAt (hU_pos.mem_nhds (by simpa using hx₀_U))
  have hfNeg_at0 : ContDiffAt ℝ 3 fNeg 0 :=
    hfNeg_U.contDiffAt (hU_neg.mem_nhds (by simpa using hx₀_U))
  have hfPos_d1 : iteratedDeriv 1 fPos 0 = deriv g x₀ := by
    rw [iteratedDeriv_one]
    have hcomp : HasDerivAt fPos (deriv g (x₀ + 0) * 1) 0 := by
      have hg1 : DifferentiableAt ℝ g (x₀ + 0) := by
        simpa using (hg_at.of_le (by norm_num)).differentiableAt one_ne_zero
      exact hg1.hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add x₀)
    simpa using hcomp.deriv
  have hfNeg_d1 : iteratedDeriv 1 fNeg 0 = -deriv g x₀ := by
    rw [iteratedDeriv_one]
    have hcomp : HasDerivAt fNeg (deriv g (x₀ - 0) * (-1)) 0 := by
      have hg1 : DifferentiableAt ℝ g (x₀ - 0) := by
        simpa using (hg_at.of_le (by norm_num)).differentiableAt one_ne_zero
      have hsub0 : HasDerivAt (fun t : ℝ ↦ x₀ - t) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub x₀
      exact hg1.hasDerivAt.comp 0 hsub0
    simpa using hcomp.deriv
  have hfPos_d2 : iteratedDeriv 2 fPos 0 = iteratedDeriv 2 g x₀ := by
    change iteratedDeriv 2 (fun t ↦ g (x₀ + t)) 0 = iteratedDeriv 2 g x₀
    have h1 := congrFun (iteratedDeriv_comp_const_add 2 g x₀) 0
    simpa using h1
  have hfNeg_d2 : iteratedDeriv 2 fNeg 0 = iteratedDeriv 2 g x₀ := by
    have hfNeg_eq : fNeg = fun t ↦ (fun z ↦ g (x₀ + z)) (-t) := by
      ext t; simp [fNeg, sub_eq_add_neg]
    rw [hfNeg_eq, iteratedDeriv_comp_neg 2 (fun z ↦ g (x₀ + z)) 0, smul_eq_mul]
    have h1 := congrFun (iteratedDeriv_comp_const_add 2 g x₀) 0
    norm_num at h1 ⊢
    exact h1
  have hx0_mem : (0 : ℝ) ∈ Set.Icc 0 h := Set.left_mem_Icc.mpr hh.le
  obtain ⟨ξ₁, hξ₁, hTR⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := fPos) (x := h)
    (x₀ := 0) hh.ne (by rwa [Set.uIcc_of_le hh.le])
  obtain ⟨ξ₂, hξ₂, hTL⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := fNeg) (x := h)
    (x₀ := 0) hh.ne (by rwa [Set.uIcc_of_le hh.le])
  rw [Set.uIcc_of_le hh.le] at hTR hTL
  have hP_pos : taylorWithinEval fPos 2 (Set.Icc 0 h) 0 h =
      g x₀ + h * deriv g x₀ + (1 / 2 : ℝ) * h ^ 2 * iteratedDeriv 2 g x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hd0 : iteratedDerivWithin 0 fPos (Set.Icc 0 h) 0 = g x₀ := by simp [fPos]
    have hd1 : iteratedDerivWithin 1 fPos (Set.Icc 0 h) 0 = deriv g x₀ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hfPos_at0.of_le (by norm_num)) hx0_mem,
        hfPos_d1]
    have hd2 : iteratedDerivWithin 2 fPos (Set.Icc 0 h) 0 = iteratedDeriv 2 g x₀ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hfPos_at0.of_le (by norm_num)) hx0_mem,
        hfPos_d2]
    rw [hd0, hd1, hd2]
    norm_num [Nat.factorial]
  have hP_neg : taylorWithinEval fNeg 2 (Set.Icc 0 h) 0 h =
      g x₀ - h * deriv g x₀ + (1 / 2 : ℝ) * h ^ 2 * iteratedDeriv 2 g x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hd0 : iteratedDerivWithin 0 fNeg (Set.Icc 0 h) 0 = g x₀ := by simp [fNeg]
    have hd1 : iteratedDerivWithin 1 fNeg (Set.Icc 0 h) 0 = -deriv g x₀ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hfNeg_at0.of_le (by norm_num)) hx0_mem,
        hfNeg_d1]
    have hd2 : iteratedDerivWithin 2 fNeg (Set.Icc 0 h) 0 = iteratedDeriv 2 g x₀ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hfNeg_at0.of_le (by norm_num)) hx0_mem,
        hfNeg_d2]
    rw [hd0, hd1, hd2]
    norm_num [Nat.factorial]
    ring
  have hξ₁_Icc : ξ₁ ∈ Set.Icc 0 h := by
    rw [Set.uIoo_of_le hh.le] at hξ₁
    exact ⟨hξ₁.1.le, hξ₁.2.le⟩
  have hξ₂_Icc : ξ₂ ∈ Set.Icc 0 h := by
    rw [Set.uIoo_of_le hh.le] at hξ₂
    exact ⟨hξ₂.1.le, hξ₂.2.le⟩
  have hbound₁ : |iteratedDeriv 3 fPos ξ₁| ≤ M := by
    have h3 : iteratedDeriv 3 fPos ξ₁ = iteratedDeriv 3 g (x₀ + ξ₁) := by
      simpa using congrFun (iteratedDeriv_comp_const_add 3 g x₀) ξ₁
    rw [h3]
    exact hM (x₀ + ξ₁) ⟨by linarith [hξ₁_Icc.1], by linarith [hξ₁_Icc.2]⟩
  have hbound₂ : |iteratedDeriv 3 fNeg ξ₂| ≤ M := by
    have hfNeg_eq : fNeg = fun t ↦ (fun z ↦ g (x₀ + z)) (-t) := by
      ext t; simp [fNeg, sub_eq_add_neg]
    have h3 : iteratedDeriv 3 fNeg ξ₂ = -iteratedDeriv 3 g (x₀ - ξ₂) := by
      rw [hfNeg_eq, iteratedDeriv_comp_neg 3 (fun z ↦ g (x₀ + z)) ξ₂, smul_eq_mul]
      have hc := congrFun (iteratedDeriv_comp_const_add 3 g x₀) (-ξ₂)
      norm_num at hc ⊢
      rw [hc, sub_eq_add_neg]
    rw [h3, abs_neg]
    exact hM (x₀ - ξ₂) ⟨by linarith [hξ₂_Icc.2], by linarith [hξ₂_Icc.1]⟩
  have hremR : |fPos h - taylorWithinEval fPos 2 (Set.Icc 0 h) 0 h| ≤ M / 6 * h ^ 3 := by
    rw [hTR]
    have hf3 : iteratedDeriv 3 fPos ξ₁ * (h - 0) ^ 3 / ↑(Nat.factorial 3) =
        iteratedDeriv 3 fPos ξ₁ * h ^ 3 / 6 := by
      norm_num [Nat.factorial]
    rw [hf3, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbound₁ (pow_nonneg hh.le 3)) (by norm_num : (0 : ℝ) ≤ 6)
    linarith
  have hremL : |fNeg h - taylorWithinEval fNeg 2 (Set.Icc 0 h) 0 h| ≤ M / 6 * h ^ 3 := by
    rw [hTL]
    have hf3 : iteratedDeriv 3 fNeg ξ₂ * (h - 0) ^ 3 / ↑(Nat.factorial 3) =
        iteratedDeriv 3 fNeg ξ₂ * h ^ 3 / 6 := by
      norm_num [Nat.factorial]
    rw [hf3, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbound₂ (pow_nonneg hh.le 3)) (by norm_num : (0 : ℝ) ≤ 6)
    linarith
  rw [hP_pos] at hremR
  rw [hP_neg] at hremL
  have hadd : |(fPos h - (g x₀ + h * deriv g x₀ + (1 / 2 : ℝ) * h ^ 2 * iteratedDeriv 2 g x₀)) -
      (fNeg h - (g x₀ - h * deriv g x₀ + (1 / 2 : ℝ) * h ^ 2 * iteratedDeriv 2 g x₀))| ≤
      M / 3 * h ^ 3 := by
    have hle := (abs_sub _ _).trans (add_le_add hremR hremL)
    linarith
  have hdiff_id : (fPos h - (g x₀ + h * deriv g x₀ + (1 / 2 : ℝ) * h ^ 2 * iteratedDeriv 2 g x₀)) -
      (fNeg h - (g x₀ - h * deriv g x₀ + (1 / 2 : ℝ) * h ^ 2 * iteratedDeriv 2 g x₀)) =
      (2 * h) * ((g (x₀ + h) - g (x₀ - h)) / (2 * h) - deriv g x₀) := by
    simp only [fPos, fNeg]
    field_simp [hh.ne']
    ring
  rw [hdiff_id, abs_mul, abs_of_pos (by linarith : 0 < 2 * h)] at hadd
  have hdiv := div_le_div_of_nonneg_right hadd (by linarith : (0 : ℝ) ≤ 2 * h)
  have hlhs : 2 * h * |(g (x₀ + h) - g (x₀ - h)) / (2 * h) - deriv g x₀| / (2 * h) =
      |(g (x₀ + h) - g (x₀ - h)) / (2 * h) - deriv g x₀| := by
    field_simp [hh.ne']
  have hrhs : M / 3 * h ^ 3 / (2 * h) = M / 6 * h ^ 2 := by
    field_simp [hh.ne']
    ring
  rwa [hlhs, hrhs] at hdiv

/-- Lemma in Section 4.1 (`\label{eq:grav_sour_disc}`, corrected accuracy statement):
when $g(x) := \exp(H(x))$ is $C^3$ on an open interval $U \supseteq [x_{i-1/2}, x_{i+1/2}]$
with $|g'''(y)| \le M$, $\beta - \phi(x_i) = \frac{\gamma}{\gamma - 1}\rho_i^{\gamma - 1}$
(with $\rho_i > 0$, $p_i = \rho_i^\gamma$), and $\Delta x_1 > 0$, `discreteGravSource` approximates
$\rho_i \phi'(x_i)$ to **second order** in $\Delta x_1$:
$|\mathcal{S}_i - \rho_i \phi'(x_i)| \le p_i e^{-H_i} \frac{M}{24} \Delta x_1^2$. -/
theorem discreteGravSource_secondOrder_error_bound
    {γ β dx ρi φ' : ℝ} (hγ : 1 < γ) (hdx : 0 < dx) (hρi : 0 < ρi)
    {φ : ℝ → ℝ} {p : ℤ → ℝ} {i : ℤ} {U : Set ℝ} {M : ℝ}
    (hU : IsOpen U)
    (hsub : Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i) ⊆ U)
    (hg_c3 : ContDiffOn ℝ 3 (fun y ↦ Real.exp (gravTransformH γ β φ y)) U)
    (hM : ∀ y ∈ Set.Icc (cellLeftEdge dx i) (cellRightEdge dx i),
      |iteratedDeriv 3 (fun z ↦ Real.exp (gravTransformH γ β φ z)) y| ≤ M)
    (hφ : HasDerivAt φ φ' (cellCenter dx i))
    (hp : p i = isentropicPressure γ ρi)
    (hβ_rel : β - φ (cellCenter dx i) = γ / (γ - 1) * ρi ^ (γ - 1)) :
    |discreteGravSource γ β dx φ p i - ρi * φ'| ≤
      p i * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) * (M / 24 * dx ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (gravTransformH γ β φ y)
  have hh : 0 < dx / 2 := half_pos hdx
  have hleft : cellLeftEdge dx i = cellCenter dx i - dx / 2 := by
    rw [cellLeftEdge_def, cellCenter_def]; ring
  have hright : cellRightEdge dx i = cellCenter dx i + dx / 2 := by
    rw [cellRightEdge_def, cellCenter_def]; ring
  have hsub' : Set.Icc (cellCenter dx i - dx / 2) (cellCenter dx i + dx / 2) ⊆ U := by
    simpa only [← hleft, ← hright] using hsub
  have hM' : ∀ y ∈ Set.Icc (cellCenter dx i - dx / 2) (cellCenter dx i + dx / 2),
      |iteratedDeriv 3 g y| ≤ M := by
    simpa only [← hleft, ← hright] using hM
  have htay := centeredDiff_deriv_error_bound hU hh hsub' hg_c3 hM'
  have hquo : (g (cellCenter dx i + dx / 2) - g (cellCenter dx i - dx / 2)) / (2 * (dx / 2)) =
      (g (cellRightEdge dx i) - g (cellLeftEdge dx i)) / dx := by
    rw [← hleft, ← hright, mul_div_cancel₀ _ two_ne_zero]
  rw [hquo] at htay
  obtain ⟨_, hcont_id⟩ := neg_pressure_mul_exp_neg_gravTransformH_deriv_exp hγ hφ hρi hβ_rel
  have hp_pos : 0 < p i := by
    rw [hp, isentropicPressure_apply]
    exact Real.rpow_pos_of_pos hρi _
  have hc_pos : 0 < p i * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) :=
    mul_pos hp_pos (Real.exp_pos _)
  have hid : discreteGravSource γ β dx φ p i - ρi * φ' =
      -(p i * Real.exp (-gravTransformH γ β φ (cellCenter dx i))) *
        ((g (cellRightEdge dx i) - g (cellLeftEdge dx i)) / dx - deriv g (cellCenter dx i)) := by
    rw [discreteGravSource_def, ← hcont_id, hp]
    change -(isentropicPressure γ ρi) * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) *
        ((g (cellRightEdge dx i) - g (cellLeftEdge dx i)) / dx) -
        (-(isentropicPressure γ ρi) * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) *
          deriv g (cellCenter dx i)) = _
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos hc_pos]
  calc
    p i * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) *
        |(g (cellRightEdge dx i) - g (cellLeftEdge dx i)) / dx - deriv g (cellCenter dx i)|
      ≤ p i * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) * (M / 6 * (dx / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left htay hc_pos.le
    _ = p i * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) * (M / 24 * dx ^ 2) := by
        ring

/-- Counterexample to the algebraic identity `\label{eq:source_2ndo}` printed in Section 4.1
(`ex_article.tex:663–667`): for $\gamma = 2$, $C_0 = 2$ ($\beta = 4$), $\phi(x) = x$,
$\Delta x_1 = 1$, and $\rho_0 = 2$ ($p_0 = 4$) at $i = 0$, the printed left-hand side equals $-1$
while the printed right-hand side with the stray $p_0^{1/(\gamma - 1)}$ factor equals $-16$. -/
theorem source_2ndo_printed_eq_false :
    let γ : ℝ := 2
    let C₀ : ℝ := 2
    let β : ℝ := gravTransformBeta γ C₀
    let dx : ℝ := 1
    let φ : ℝ → ℝ := id
    let p : ℤ → ℝ := fun _ ↦ 4
    let i : ℤ := 0
    (γ - 1) / γ * p i * Real.exp (-gravTransformH γ β φ (cellCenter dx i)) *
        ((Real.exp (gravTransformH γ β φ (cellRightEdge dx i)) -
          Real.exp (gravTransformH γ β φ (cellLeftEdge dx i))) / dx) ≠
      (γ - 1) / γ * (p i) ^ (1 / (γ - 1)) *
        (((β - φ (cellRightEdge dx i)) ^ (γ / (γ - 1)) -
          (β - φ (cellLeftEdge dx i)) ^ (γ / (γ - 1))) / dx) := by
  dsimp only
  have hβ : gravTransformBeta 2 2 = 4 := by
    rw [gravTransformBeta_def]; norm_num
  have hC : Real.exp (gravTransformH 2 (gravTransformBeta 2 2) id (cellCenter 1 0)) = 4 := by
    rw [hβ, exp_gravTransformH_eq (by rw [cellCenter_def]; norm_num), cellCenter_def]
    norm_num
  have hR :
      Real.exp (gravTransformH 2 (gravTransformBeta 2 2) id (cellRightEdge 1 0)) = 49 / 16 := by
    rw [hβ, exp_gravTransformH_eq (by rw [cellRightEdge_def]; norm_num), cellRightEdge_def]
    norm_num
  have hL :
      Real.exp (gravTransformH 2 (gravTransformBeta 2 2) id (cellLeftEdge 1 0)) = 81 / 16 := by
    rw [hβ, exp_gravTransformH_eq (by rw [cellLeftEdge_def]; norm_num), cellLeftEdge_def]
    norm_num
  rw [Real.exp_neg, hC, hR, hL, hβ, cellRightEdge_def, cellLeftEdge_def]
  norm_num

/-- Counterexample showing that if $\beta$ is fixed to the equilibrium background value
$\frac{\gamma}{\gamma - 1} C_0$ while $p_i = \rho_i^\gamma$ is evaluated off equilibrium
($\rho_i \neq \rho_{\mathrm{eq}}(x_i)$), `discreteGravSource` does not converge to
$\rho_i \phi'(x_i)$: for $\gamma = 2$, $C_0 = 1$, $\phi(x) = x$, and $\rho_0 = 2 \neq 1 =
\rho_{\mathrm{eq}}(0)$, $\mathcal{S}_0 = 4 \neq 2 = \rho_0 \phi'(0)$ for every
$\Delta x_1 \in (0, 2)$. -/
theorem discreteGravSource_nonEquilibrium_counterexample
    {dx : ℝ} (hdx0 : 0 < dx) (hdx2 : dx < 2) :
    let γ : ℝ := 2
    let β : ℝ := gravTransformBeta γ 1
    let φ : ℝ → ℝ := id
    let ρ₀ : ℝ := 2
    let p : ℤ → ℝ := fun _ ↦ isentropicPressure γ ρ₀
    discreteGravSource γ β dx φ p 0 = 4 ∧ ρ₀ * (1 : ℝ) = 2 ∧
      discreteGravSource γ β dx φ p 0 ≠ ρ₀ * (1 : ℝ) := by
  dsimp only
  have hβ : gravTransformBeta 2 1 = 2 := by rw [gravTransformBeta_def]; norm_num
  have hC : Real.exp (gravTransformH 2 (gravTransformBeta 2 1) id (cellCenter dx 0)) = 1 := by
    rw [hβ, exp_gravTransformH_eq (by rw [cellCenter_def]; norm_num), cellCenter_def]
    norm_num
  have hR : Real.exp (gravTransformH 2 (gravTransformBeta 2 1) id (cellRightEdge dx 0)) =
      ((2 - dx / 2) / 2) ^ (2 : ℝ) := by
    rw [hβ, exp_gravTransformH_eq (by rw [cellRightEdge_def]; norm_num; linarith),
      cellRightEdge_def]
    norm_num
    ring_nf
  have hL : Real.exp (gravTransformH 2 (gravTransformBeta 2 1) id (cellLeftEdge dx 0)) =
      ((2 + dx / 2) / 2) ^ (2 : ℝ) := by
    rw [hβ, exp_gravTransformH_eq (by rw [cellLeftEdge_def]; norm_num; linarith),
      cellLeftEdge_def]
    norm_num
    ring_nf
  have hp0 : isentropicPressure 2 2 = 4 := by
    rw [isentropicPressure_apply]; norm_num
  have hs : discreteGravSource 2 (gravTransformBeta 2 1) dx id
      (fun _ ↦ isentropicPressure 2 2) 0 = 4 := by
    rw [discreteGravSource_def, Real.exp_neg, hC, hR, hL, hp0]
    norm_num
    field_simp [hdx0.ne']
    ring
  refine ⟨hs, by norm_num, ?_⟩
  rw [hs]
  norm_num

end GravitationalSourceTransform

section BalancePreservingReconstruction

/-- Balance-preserving state variables $\boldsymbol{\omega} = (p e^{-H}, u)$ used for
hydrostatic finite-volume interface reconstruction. -/
@[expose] noncomputable def balancePreservingVar
    (γ β : ℝ) (φ : ℝ → ℝ) (x ρ u : ℝ) : ℝ × ℝ :=
  (isentropicPressure γ ρ * Real.exp (-gravTransformH γ β φ x), u)

lemma balancePreservingVar_def (γ β : ℝ) (φ : ℝ → ℝ) (x ρ u : ℝ) :
    balancePreservingVar γ β φ x ρ u =
      (isentropicPressure γ ρ * Real.exp (-gravTransformH γ β φ x), u) := rfl

@[simp, grind =]
lemma balancePreservingVar_fst (γ β : ℝ) (φ : ℝ → ℝ) (x ρ u : ℝ) :
    (balancePreservingVar γ β φ x ρ u).1 =
      isentropicPressure γ ρ * Real.exp (-gravTransformH γ β φ x) := rfl

@[simp, grind =]
lemma balancePreservingVar_snd (γ β : ℝ) (φ : ℝ → ℝ) (x ρ u : ℝ) :
    (balancePreservingVar γ β φ x ρ u).2 = u := rfl

/-- At hydrostatic equilibrium
$\rho_{\mathrm{eq}}(x) = (C_0 - \frac{\gamma-1}{\gamma}\phi(x))^{1/(\gamma-1)}$ with $u = 0$ and
$\beta = \frac{\gamma}{\gamma - 1} C_0$, the balance-preserving variable
`\label{eq:steady_state_var}` is the constant $(1, 0)$. -/
theorem balancePreservingVar_eqDensity_eq
    {γ C₀ : ℝ} (hγ : 1 < γ) {φ : ℝ → ℝ} {x : ℝ}
    (hbase : 0 < C₀ - (γ - 1) / γ * φ x) :
    balancePreservingVar γ (gravTransformBeta γ C₀) φ x
      ((C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))) 0 = (1, 0) := by
  ext
  · simp only [balancePreservingVar_fst,
      isentropicPressure_eqDensity_eq_exp_gravTransformH hγ hbase,
      Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne']
  · simp

/-- Interface pressure recovered from reconstructed equilibrium variable $w_1^\pm$ via
$p_{i + 1/2}^\pm = e^{H_{i + 1/2}} w_{1, i + 1/2}^\pm$ (Section 4.2). -/
@[expose] noncomputable def reconstructPressure
    (γ β : ℝ) (φ : ℝ → ℝ) (xIface w₁ : ℝ) : ℝ :=
  Real.exp (gravTransformH γ β φ xIface) * w₁

lemma reconstructPressure_def (γ β : ℝ) (φ : ℝ → ℝ) (xIface w₁ : ℝ) :
    reconstructPressure γ β φ xIface w₁ = Real.exp (gravTransformH γ β φ xIface) * w₁ := rfl

/-- Interface density recovered from reconstructed interface pressure via
$\varrho_{i + 1/2}^\pm = (p_{i + 1/2}^\pm)^{1/\gamma}$ (Section 4.2). -/
@[expose] noncomputable def reconstructDensity (γ pIface : ℝ) : ℝ :=
  pIface ^ (1 / γ)

lemma reconstructDensity_def (γ pIface : ℝ) :
    reconstructDensity γ pIface = pIface ^ (1 / γ) := rfl

/-- Left interface trace at $x_{i + 1/2}$ from piecewise linear finite-volume reconstruction:
`w i + (dx / 2) * slope i`. -/
@[expose] noncomputable def linearReconstructLeft (dx : ℝ) (w slope : ℤ → ℝ) (i : ℤ) : ℝ :=
  w i + (dx / 2) * slope i

/-- Right interface trace at $x_{i + 1/2}$ from piecewise linear finite-volume reconstruction:
`w (i + 1) - (dx / 2) * slope (i + 1)`. -/
@[expose] noncomputable def linearReconstructRight (dx : ℝ) (w slope : ℤ → ℝ) (i : ℤ) : ℝ :=
  w (i + 1) - (dx / 2) * slope (i + 1)

/-- For any piecewise linear reconstruction whose slope vanishes on constant cell values (such as
`minmod` or `minAbsDerivSelector`), a constant cell array $w_i \equiv c$ is reconstructed
identically at every cell interface: $w_{i+1/2}^- = w_{i+1/2}^+ = c$. -/
theorem linearReconstruct_const
    (dx c : ℝ) {w slope : ℤ → ℝ}
    (hw : ∀ j, w j = c) (hslope : ∀ j, slope j = 0) (i : ℤ) :
    linearReconstructLeft dx w slope i = c ∧ linearReconstructRight dx w slope i = c := by
  simp [linearReconstructLeft, linearReconstructRight, hw, hslope]

/-- Exact steady-state preservation by balance-preserving reconstruction (Remark in Section 4.2):
at hydrostatic equilibrium $(\rho_i, u_i) = (\rho_{\mathrm{eq}}(x_i), 0)$, both interface values of
the reconstructed balance-preserving variable $\omega_1 = p e^{-H}$ equal $1$, so the recovered left
and right interface pressures satisfy
$p_{i+1/2}^- = p_{i+1/2}^+ = P(\rho_{\mathrm{eq}}(x_{i+1/2}))$ and the recovered interface
densities satisfy $\varrho_{i+1/2}^- = \varrho_{i+1/2}^+ = \rho_{\mathrm{eq}}(x_{i+1/2})$. -/
theorem balancePreservingReconstruction_preserves_steadyState
    {γ C₀ dx : ℝ} (hγ : 1 < γ) {φ : ℝ → ℝ}
    {slope : ℤ → ℝ} (hslope : ∀ j, slope j = 0)
    (hbase_center : ∀ j, 0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j, 0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (i : ℤ) :
    let β := gravTransformBeta γ C₀
    let ρeqAt := fun x ↦ (C₀ - (γ - 1) / γ * φ x) ^ (1 / (γ - 1))
    let w₁ := fun j ↦ (balancePreservingVar γ β φ (cellCenter dx j)
      (ρeqAt (cellCenter dx j)) 0).1
    let w₁L := linearReconstructLeft dx w₁ slope i
    let w₁R := linearReconstructRight dx w₁ slope i
    let pL := reconstructPressure γ β φ (cellRightEdge dx i) w₁L
    let pR := reconstructPressure γ β φ (cellRightEdge dx i) w₁R
    pL = isentropicPressure γ (ρeqAt (cellRightEdge dx i)) ∧
    pR = isentropicPressure γ (ρeqAt (cellRightEdge dx i)) ∧
    reconstructDensity γ pL = ρeqAt (cellRightEdge dx i) ∧
    reconstructDensity γ pR = ρeqAt (cellRightEdge dx i) := by
  dsimp only
  have hw : ∀ j, (balancePreservingVar γ (gravTransformBeta γ C₀) φ (cellCenter dx j)
      ((C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1))) 0).1 = 1 := by
    intro j
    exact congrArg Prod.fst (balancePreservingVar_eqDensity_eq hγ (hbase_center j))
  obtain ⟨hwL, hwR⟩ := linearReconstruct_const dx 1 hw hslope i
  have hp_eq : Real.exp (gravTransformH γ (gravTransformBeta γ C₀) φ (cellRightEdge dx i)) =
      isentropicPressure γ ((C₀ - (γ - 1) / γ * φ (cellRightEdge dx i)) ^ (1 / (γ - 1))) :=
    (isentropicPressure_eqDensity_eq_exp_gravTransformH hγ (hbase_iface i)).symm
  have hpL : reconstructPressure γ (gravTransformBeta γ C₀) φ (cellRightEdge dx i)
      (linearReconstructLeft dx (fun j ↦ (balancePreservingVar γ (gravTransformBeta γ C₀) φ
        (cellCenter dx j) ((C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1))) 0).1)
        slope i) =
      isentropicPressure γ ((C₀ - (γ - 1) / γ * φ (cellRightEdge dx i)) ^ (1 / (γ - 1))) := by
    rw [reconstructPressure_def, hwL, mul_one, hp_eq]
  have hpR : reconstructPressure γ (gravTransformBeta γ C₀) φ (cellRightEdge dx i)
      (linearReconstructRight dx (fun j ↦ (balancePreservingVar γ (gravTransformBeta γ C₀) φ
        (cellCenter dx j) ((C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1))) 0).1)
        slope i) =
      isentropicPressure γ ((C₀ - (γ - 1) / γ * φ (cellRightEdge dx i)) ^ (1 / (γ - 1))) := by
    rw [reconstructPressure_def, hwR, mul_one, hp_eq]
  have hγ0 : γ ≠ 0 := by linarith
  have hdens_eq : reconstructDensity γ
      (isentropicPressure γ ((C₀ - (γ - 1) / γ * φ (cellRightEdge dx i)) ^ (1 / (γ - 1)))) =
      (C₀ - (γ - 1) / γ * φ (cellRightEdge dx i)) ^ (1 / (γ - 1)) := by
    rw [reconstructDensity_def, isentropicPressure_apply,
      ← Real.rpow_mul (Real.rpow_nonneg (hbase_iface i).le _), mul_one_div_cancel hγ0,
      Real.rpow_one]
  refine ⟨hpL, hpR, ?_, ?_⟩
  · rw [hpL]; exact hdens_eq
  · rw [hpR]; exact hdens_eq

end BalancePreservingReconstruction

end

end Papers.arxiv_2604_11573
