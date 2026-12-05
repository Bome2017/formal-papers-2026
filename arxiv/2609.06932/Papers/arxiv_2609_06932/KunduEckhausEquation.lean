module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez, "Commutative
   Factorization of Nonlinear Second-Order Differential Equations: Theory and Applications",
   arXiv:2609.06932 (v1), https://arxiv.org/abs/2609.06932. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06932.Defs
public import PaperLib.Analysis.ODE.LienardCenter.Basic
public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Analysis.Complex.Basic

import Papers.arxiv_2609_06932.RiccatiBernoulliBacklund
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kundu–Eckhaus Equation: Reduction, Factorization, and Errata (`arXiv:2609.06932v1`, Sec. 4.2)

Formalizes the first two parts of Section 4.2 (`Example 2. Kundu-Eckhaus Equation`, equations
`eq30`–`eq33` and the line-340 sign erratum) of Gabriel Gonzalez, *"Commutative Factorization of
Nonlinear Second-Order Differential Equations: Theory and Applications"* (`arXiv:2609.06932v1`,
2026), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Traveling-wave reduction** (`eq30` ↔ `eq31`): `keeTravelingWave`,
   `isKunduEckhausSolOn_travelingWave_of_isLienardSolOn`, and
   `isKunduEckhausSolOn_travelingWave_iff`.
2. **Commutative factorization (`eq32`), Bernoulli reduction (`eq33`), shared helpers, and
   line-340 erratum**: `kee_eq32_iff_eq31`, `kee_of_bernoulli_eq33`,
   `kee_travelingWave_of_bernoulli_eq33`, `hasDerivWithinAt_kee_bernoulli_of_denom`,
   `IsKeeSolutionChainOn`, `kee_package_of_bernoulli`, `kee_line340_counterexample`,
   `kee_coeff_comparison_repaired`, and `kee_coeff_comparison_repaired_family`.

Exact solutions (`eq34`–`eq37`) and the Bäcklund step (`eq38`–`39`) are formalized in
`Papers/arxiv_2609_06932/KunduEckhausSolutions.lean`.

## Main declarations

* `Papers.arxiv_2609_06932.keeTravelingWave`,
  `Papers.arxiv_2609_06932.isKunduEckhausSolOn_travelingWave_of_isLienardSolOn`,
  `Papers.arxiv_2609_06932.isKunduEckhausSolOn_travelingWave_iff`
* `Papers.arxiv_2609_06932.kee_eq32_iff_eq31`,
  `Papers.arxiv_2609_06932.kee_of_bernoulli_eq33`,
  `Papers.arxiv_2609_06932.kee_travelingWave_of_bernoulli_eq33`,
  `Papers.arxiv_2609_06932.hasDerivWithinAt_kee_bernoulli_of_denom`,
  `Papers.arxiv_2609_06932.IsKeeSolutionChainOn`,
  `Papers.arxiv_2609_06932.kee_package_of_bernoulli`
* `Papers.arxiv_2609_06932.kee_line340_counterexample`,
  `Papers.arxiv_2609_06932.kee_coeff_comparison_repaired`,
  `Papers.arxiv_2609_06932.kee_coeff_comparison_repaired_family`

## Formalization Notes

1. Line 340 (`CommutativeFactorizationTheory1.tex`) prints `-(a_1 - b_1)` instead of
   `+(a_1 - b_1)` in the intermediate coefficient-comparison equation
   (`kee_line340_counterexample`, `kee_coeff_comparison_repaired`). Also line 343 writes
   `\varphi_1(u) = u^2/k` instead of `-u^2/k` under the `[D - \varphi_1(u)]` convention of
   `eq01`, though `eq32` itself correctly displays `[D + u^2/k]^2 u = ((\alpha^2 + \beta)/k^2) u`.
-/

public section

namespace Papers.arxiv_2609_06932

open Filter Topology

/-! ### 1. Traveling-Wave Reduction (`eq30` ↔ `eq31`) -/

section TravelingWave

/-- Traveling-wave ansatz $\Psi(x, t) = u(k(x - 2\alpha t)) e^{i(\alpha x + \beta t)}$ for the
Kundu–Eckhaus PDE (`eq30`). -/
noncomputable def keeTravelingWave (k α β : ℝ) (u : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (u (k * (p.1 - 2 * α * p.2)) : ℂ) *
    Complex.exp (Complex.I * ((α : ℂ) * p.1 + (β : ℂ) * p.2))

/-- Defining equality for `keeTravelingWave`. -/
theorem keeTravelingWave_def (k α β : ℝ) (u : ℝ → ℝ) :
    keeTravelingWave k α β u = fun p ↦
      (u (k * (p.1 - 2 * α * p.2)) : ℂ) *
        Complex.exp (Complex.I * ((α : ℂ) * p.1 + (β : ℂ) * p.2)) := by rfl

/-- Pointwise evaluation formula for `keeTravelingWave`. -/
@[simp, grind =]
theorem keeTravelingWave_apply (k α β : ℝ) (u : ℝ → ℝ) (p : ℝ × ℝ) :
    keeTravelingWave k α β u p =
      (u (k * (p.1 - 2 * α * p.2)) : ℂ) *
        Complex.exp (Complex.I * ((α : ℂ) * p.1 + (β : ℂ) * p.2)) := by rfl

private lemma normSq_keePhase (a b x t : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * ((a : ℂ) * x + (b : ℂ) * t))) = 1 := by
  have harg : Complex.I * ((a : ℂ) * x + (b : ℂ) * t) =
      ((a * x + b * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma hasDerivAt_keePhase_x (α β t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * t)))
      ((Complex.I * (α : ℂ)) *
        Complex.exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * t))) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * ((α : ℂ) * y + (β : ℂ) * t))
      (Complex.I * (α : ℂ)) x := by
    have hy := ((hasDerivAt_id x).ofReal_comp.const_mul (α : ℂ)).add_const
      ((β : ℂ) * (t : ℂ))
    exact (hy.const_mul Complex.I).congr_deriv (by push_cast; ring)
  simpa [Function.comp_def, smul_eq_mul] using
    (Complex.hasDerivAt_exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * t))).scomp x harg

private lemma hasDerivAt_keePhase_t (α β x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * s)))
      ((Complex.I * (β : ℂ)) *
        Complex.exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * t))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((α : ℂ) * x + (β : ℂ) * s))
      (Complex.I * (β : ℂ)) t := by
    have hs := (((hasDerivAt_id t).ofReal_comp.const_mul (β : ℂ)).const_add
      ((α : ℂ) * (x : ℂ))).const_mul Complex.I
    exact hs.congr_deriv (by push_cast; ring)
  simpa [Function.comp_def, smul_eq_mul] using
    (Complex.hasDerivAt_exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * t))).scomp t harg

private lemma hasDerivAt_keeWave_x {k α β : ℝ} {u : ℝ → ℝ} {x t u'v : ℝ}
    (hu : HasDerivAt u u'v (k * (x - 2 * α * t))) :
    HasDerivAt (fun y ↦ keeTravelingWave k α β u (y, t))
      ((((k * u'v : ℝ) : ℂ) +
        Complex.I * (α : ℂ) * (u (k * (x - 2 * α * t)) : ℂ)) *
        Complex.exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * t))) x := by
  have hξ : HasDerivAt (fun y : ℝ ↦ k * (y - 2 * α * t)) k x :=
    (((hasDerivAt_id x).sub_const (2 * α * t)).const_mul k).congr_deriv (by ring)
  have hu_comp := (hu.comp x hξ).ofReal_comp
  have hmul := hu_comp.fun_mul (hasDerivAt_keePhase_x α β t x)
  have hfn : (fun y ↦ keeTravelingWave k α β u (y, t)) =ᶠ[𝓝 x] fun y ↦
      (u ((fun y ↦ k * (y - 2 * α * t)) y) : ℂ) *
        Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * t)) :=
    .of_forall fun y ↦ keeTravelingWave_apply k α β u (y, t)
  refine (hmul.congr_of_eventuallyEq hfn).congr_deriv ?_
  simp only [Function.comp_apply]
  push_cast
  ring

private lemma hasDerivAt_keeWave_t {k α β : ℝ} {u : ℝ → ℝ} {x t u'v : ℝ}
    (hu : HasDerivAt u u'v (k * (x - 2 * α * t))) :
    HasDerivAt (fun s ↦ keeTravelingWave k α β u (x, s))
      ((((-2 * α * k * u'v : ℝ) : ℂ) +
        Complex.I * (β : ℂ) * (u (k * (x - 2 * α * t)) : ℂ)) *
        Complex.exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * t))) t := by
  have hξ : HasDerivAt (fun s : ℝ ↦ k * (x - 2 * α * s)) (-2 * α * k) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ x - 2 * α * s) (-(2 * α)) t :=
      (((hasDerivAt_id t).const_mul (2 * α)).const_sub x).congr_deriv (by ring)
    exact (hlin.const_mul k).congr_deriv (by ring)
  have hu_comp := (hu.comp t hξ).ofReal_comp
  have hmul := hu_comp.fun_mul (hasDerivAt_keePhase_t α β x t)
  have hfn : (fun s ↦ keeTravelingWave k α β u (x, s)) =ᶠ[𝓝 t] fun s ↦
      (u ((fun s ↦ k * (x - 2 * α * s)) s) : ℂ) *
        Complex.exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * s)) :=
    .of_forall fun s ↦ keeTravelingWave_apply k α β u (x, s)
  refine (hmul.congr_of_eventuallyEq hfn).congr_deriv ?_
  simp only [Function.comp_apply]
  push_cast
  ring

private lemma keeWave_pde_algebra (α β k u₀ u₁ u₂ : ℝ) (E : ℂ) :
    Complex.I * ((((-2 * α * k * u₁ : ℝ) : ℂ) + Complex.I * (β : ℂ) * (u₀ : ℂ)) * E) +
      ((((k * (k * u₂) : ℝ) : ℂ) + Complex.I * (α : ℂ) * ((k * u₁ : ℝ) : ℂ)) * E +
        (((k * u₁ : ℝ) : ℂ) + Complex.I * (α : ℂ) * (u₀ : ℂ)) * ((Complex.I * (α : ℂ)) * E)) +
      2 * ((2 * u₀ * (u₁ * k) : ℝ) : ℂ) * ((u₀ : ℂ) * E) +
      (((u₀ * u₀) ^ 2 : ℝ) : ℂ) * ((u₀ : ℂ) * E) =
      (((k ^ 2 * u₂ + 4 * k * u₀ ^ 2 * u₁ - (α ^ 2 + β) * u₀ + u₀ ^ 5 : ℝ) : ℂ)) * E := by
  have hI : Complex.I ^ 2 + 1 = 0 := by
    rw [Complex.I_sq]
    norm_num
  push_cast
  linear_combination (((β : ℂ) * (u₀ : ℂ) + (α : ℂ) ^ 2 * (u₀ : ℂ)) * E) * hI

/-- Forward traveling-wave reduction (`eq31` → `eq30`): for `k ≠ 0` and an open interval/set
`S ⊆ ℝ`, any solution `u` of `eq31` on `S` yields a classical solution `keeTravelingWave k α β u`
of the Kundu–Eckhaus PDE on `{p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S}`. -/
theorem isKunduEckhausSolOn_travelingWave_of_isLienardSolOn {k α β : ℝ} {S : Set ℝ}
    {u : ℝ → ℝ} (hk : k ≠ 0) (hS : IsOpen S)
    (hu : ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k)
      (fun u₀ ↦ -(α ^ 2 + β) / k ^ 2 * u₀ + u₀ ^ 5 / k ^ 2) S u) :
    IsKunduEckhausSolOn {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S}
      (keeTravelingWave k α β u) := by
  rw [ODE.isLienardSolOn_iff] at hu
  rcases hu with ⟨u', hu', hu''⟩
  have hu_der : ∀ ξ ∈ S, HasDerivAt u (u' ξ) ξ :=
    fun ξ hξ ↦ (hu' ξ hξ).hasDerivAt (hS.mem_nhds hξ)
  have hu'_der : ∀ ξ ∈ S, HasDerivAt u'
      (-(4 * u ξ ^ 2 / k * u' ξ + (-(α ^ 2 + β) / k ^ 2 * u ξ + u ξ ^ 5 / k ^ 2))) ξ :=
    fun ξ hξ ↦ (hu'' ξ hξ).hasDerivAt (hS.mem_nhds hξ)
  rw [isKunduEckhausSolOn_iff]
  dsimp only
  rintro ⟨x, t⟩ (hξ₀ : k * (x - 2 * α * t) ∈ S)
  set ξ₀ := k * (x - 2 * α * t)
  set u''₀ := -(4 * u ξ₀ ^ 2 / k * u' ξ₀ + (-(α ^ 2 + β) / k ^ 2 * u ξ₀ + u ξ₀ ^ 5 / k ^ 2))
  have ht_der := hasDerivAt_keeWave_t (α := α) (β := β) (hu_der ξ₀ hξ₀)
  have hx_der := hasDerivAt_keeWave_x (α := α) (β := β) (hu_der ξ₀ hξ₀)
  have hmem : ∀ᶠ y in 𝓝 x, k * (y - 2 * α * t) ∈ S := by
    have hcont : ContinuousAt (fun y : ℝ ↦ k * (y - 2 * α * t)) x :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
    exact hcont.eventually_mem (hS.mem_nhds hξ₀)
  have hx_ev : (fun y ↦ deriv (fun z ↦ keeTravelingWave k α β u (z, t)) y) =ᶠ[𝓝 x]
      fun y ↦ (((k * u' (k * (y - 2 * α * t)) : ℝ) : ℂ) +
        Complex.I * (α : ℂ) * (u (k * (y - 2 * α * t)) : ℂ)) *
        Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * t)) :=
    hmem.mono fun y hy ↦ (hasDerivAt_keeWave_x (α := α) (β := β) (hu_der _ hy)).deriv
  have hξ_lin : HasDerivAt (fun y : ℝ ↦ k * (y - 2 * α * t)) k x :=
    (((hasDerivAt_id x).sub_const (2 * α * t)).const_mul k).congr_deriv (by ring)
  have hcoeff : HasDerivAt
      (fun y : ℝ ↦ ((k * u' (k * (y - 2 * α * t)) : ℝ) : ℂ) +
        Complex.I * (α : ℂ) * (u (k * (y - 2 * α * t)) : ℂ))
      (((k * (k * u''₀) : ℝ) : ℂ) + Complex.I * (α : ℂ) * ((k * u' ξ₀ : ℝ) : ℂ)) x := by
    have h1 := (((hu'_der ξ₀ hξ₀).comp x hξ_lin).const_mul k).ofReal_comp
    have h2 := (((hu_der ξ₀ hξ₀).comp x hξ_lin).ofReal_comp).const_mul (Complex.I * (α : ℂ))
    refine (h1.fun_add h2).congr_of_eventuallyEq (.of_forall fun y ↦ ?_) |>.congr_deriv ?_
    · simp only [Function.comp_apply]
    · dsimp only [u''₀]
      push_cast
      field_simp [hk]
  have hxx_prod := (hcoeff.fun_mul (hasDerivAt_keePhase_x α β t x)).congr_of_eventuallyEq hx_ev
  have hmod_eq : (fun y : ℝ ↦ Complex.normSq (keeTravelingWave k α β u (y, t))) =
      fun y ↦ (u (k * (y - 2 * α * t))) ^ 2 := by
    ext y
    rw [keeTravelingWave_apply, Complex.normSq_mul, Complex.normSq_ofReal,
      normSq_keePhase, mul_one, sq]
  have hmod_der : HasDerivAt (fun y : ℝ ↦ Complex.normSq (keeTravelingWave k α β u (y, t)))
      (2 * u ξ₀ * (u' ξ₀ * k)) x := by
    rw [hmod_eq]
    refine (((hu_der ξ₀ hξ₀).comp x hξ_lin).fun_pow 2).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  refine ⟨ht_der.differentiableAt, hx_der.differentiableAt, hxx_prod.differentiableAt,
    hmod_der.differentiableAt, ?_⟩
  rw [ht_der.deriv, hxx_prod.deriv, hmod_der.deriv, keeTravelingWave_apply,
    Complex.normSq_mul, Complex.normSq_ofReal, normSq_keePhase, mul_one]
  dsimp only
  have hcalc := keeWave_pde_algebra α β k (u ξ₀) (u' ξ₀) u''₀
    (Complex.exp (Complex.I * ((α : ℂ) * x + (β : ℂ) * t)))
  dsimp only [ξ₀] at hcalc
  rw [hcalc]
  have hode : k ^ 2 * u''₀ + 4 * k * u ξ₀ ^ 2 * u' ξ₀ - (α ^ 2 + β) * u ξ₀ +
      u ξ₀ ^ 5 = 0 := by
    dsimp only [u''₀]
    field_simp [hk]
    ring
  rw [hode, Complex.ofReal_zero, zero_mul]

/-- Full traveling-wave equivalence (`eq30` ↔ `eq31`): when `k ≠ 0` and `S : Set ℝ` is open,
`keeTravelingWave k α β u` solves the Kundu–Eckhaus PDE on
`{p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S}` if and only if `u` solves `eq31` on `S`. -/
theorem isKunduEckhausSolOn_travelingWave_iff {k α β : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hk : k ≠ 0) (hS : IsOpen S) :
    IsKunduEckhausSolOn {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S}
      (keeTravelingWave k α β u) ↔
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k)
        (fun u₀ ↦ -(α ^ 2 + β) / k ^ 2 * u₀ + u₀ ^ 5 / k ^ 2) S u := by
  refine ⟨fun hΨ ↦ ?_, isKunduEckhausSolOn_travelingWave_of_isLienardSolOn hk hS⟩
  rw [isKunduEckhausSolOn_iff] at hΨ
  dsimp only at hΨ
  have hmem_zero : ∀ η ∈ S, (η / k, (0 : ℝ)) ∈ {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S} :=
    fun η hη ↦ by
      change k * (η / k - 2 * α * 0) ∈ S
      simpa [mul_div_cancel₀ _ hk] using hη
  have hu_diff : ∀ η ∈ S, DifferentiableAt ℝ u η := by
    intro η hη
    have hx_diff := (hΨ (η / k, 0) (hmem_zero η hη)).2.1
    dsimp only at hx_diff
    have hinv_diff : DifferentiableAt ℝ
        (fun y : ℝ ↦ (Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * (0 : ℝ))))⁻¹)
        (η / k) :=
      (hasDerivAt_keePhase_x α β 0 (η / k)).differentiableAt.inv (Complex.exp_ne_zero _)
    have hmul_diff : DifferentiableAt ℝ
        (fun y : ℝ ↦ keeTravelingWave k α β u (y, 0) *
          (Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * (0 : ℝ))))⁻¹) (η / k) :=
      hx_diff.fun_mul hinv_diff
    have hcomp_eq : (fun y : ℝ ↦ (u (k * y) : ℂ)) = fun y : ℝ ↦
        keeTravelingWave k α β u (y, 0) *
          (Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * (0 : ℝ))))⁻¹ := by
      ext y
      rw [keeTravelingWave_apply, mul_zero, sub_zero, mul_assoc,
        mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
    have hcu_k : DifferentiableAt ℝ (fun y : ℝ ↦ (u (k * y) : ℂ)) (η / k) :=
      hcomp_eq ▸ hmul_diff
    have hz_div : DifferentiableAt ℝ (fun z : ℝ ↦ z / k) η := differentiableAt_id.div_const k
    have hcu : DifferentiableAt ℝ (fun z : ℝ ↦ (u z : ℂ)) η := by
      have hcomp := hcu_k.comp η hz_div
      simpa only [Function.comp_def, mul_div_cancel₀ _ hk] using hcomp
    have hre := Complex.reCLM.differentiableAt.comp η hcu
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hre
  have hu_der : ∀ η ∈ S, HasDerivAt u (deriv u η) η :=
    fun η hη ↦ (hu_diff η hη).hasDerivAt
  have hu'_diff : ∀ ξ ∈ S, DifferentiableAt ℝ (deriv u) ξ := by
    intro ξ hξ
    have hxx_diff := (hΨ (ξ / k, 0) (hmem_zero ξ hξ)).2.2.1
    dsimp only at hxx_diff
    have hmem : ∀ᶠ y in 𝓝 (ξ / k), k * y ∈ S := by
      have hcont : ContinuousAt (fun y : ℝ ↦ k * y) (ξ / k) :=
        (continuous_const.mul continuous_id).continuousAt
      exact hcont.eventually_mem (by simpa [mul_div_cancel₀ _ hk] using hS.mem_nhds hξ)
    have hx_ev : (fun y : ℝ ↦ deriv (fun z ↦ keeTravelingWave k α β u (z, 0)) y) =ᶠ[𝓝 (ξ / k)]
        fun y ↦ (((k * deriv u (k * y) : ℝ) : ℂ) +
          Complex.I * (α : ℂ) * (u (k * y) : ℂ)) *
          Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * (0 : ℝ))) :=
      hmem.mono fun y hy ↦ by
        have hd := hasDerivAt_keeWave_x (α := α) (β := β) (t := 0)
          (hu_der _ (by simpa [mul_zero, sub_zero] using hy))
        simpa only [mul_zero, sub_zero] using hd.deriv
    have hprod_diff : DifferentiableAt ℝ (fun y : ℝ ↦
        (((k * deriv u (k * y) : ℝ) : ℂ) +
          Complex.I * (α : ℂ) * (u (k * y) : ℂ)) *
          Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * (0 : ℝ)))) (ξ / k) :=
      hxx_diff.congr_of_eventuallyEq hx_ev.symm
    have hinv_diff : DifferentiableAt ℝ
        (fun y : ℝ ↦ (Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * (0 : ℝ))))⁻¹)
        (ξ / k) :=
      (hasDerivAt_keePhase_x α β 0 (ξ / k)).differentiableAt.inv (Complex.exp_ne_zero _)
    have hsum_diff : DifferentiableAt ℝ (fun y : ℝ ↦
        ((k * deriv u (k * y) : ℝ) : ℂ) +
          Complex.I * (α : ℂ) * (u (k * y) : ℂ)) (ξ / k) := by
      refine (hprod_diff.fun_mul hinv_diff).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_inv_cancel_right₀ (Complex.exp_ne_zero _), mul_assoc]
    have hlin_u : DifferentiableAt ℝ (fun y : ℝ ↦ Complex.I * (α : ℂ) * (u (k * y) : ℂ))
        (ξ / k) := by
      have harg : DifferentiableAt ℝ (fun y : ℝ ↦ k * y) (ξ / k) :=
        differentiableAt_id.const_mul k
      have hu_k : DifferentiableAt ℝ u (k * (ξ / k)) := by
        rw [mul_div_cancel₀ _ hk]
        exact hu_diff ξ hξ
      have hcu := Complex.ofRealCLM.differentiableAt.comp (ξ / k) (hu_k.comp (ξ / k) harg)
      exact hcu.const_mul (Complex.I * (α : ℂ))
    have hku_diff : DifferentiableAt ℝ (fun y : ℝ ↦ ((k * deriv u (k * y) : ℝ) : ℂ))
        (ξ / k) :=
      (hsum_diff.fun_sub hlin_u).congr_of_eventuallyEq (.of_forall fun y ↦ by ring)
    have hz_div : DifferentiableAt ℝ (fun z : ℝ ↦ z / k) ξ := differentiableAt_id.div_const k
    have hku : DifferentiableAt ℝ (fun z : ℝ ↦ ((k * deriv u z : ℝ) : ℂ)) ξ := by
      have hcomp := hku_diff.comp ξ hz_div
      simpa only [Function.comp_def, mul_div_cancel₀ _ hk] using hcomp
    have hre := (Complex.reCLM.differentiableAt.comp ξ hku).const_mul k⁻¹
    refine hre.congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re,
      inv_mul_cancel_left₀ hk]
  rw [ODE.isLienardSolOn_iff]
  refine ⟨deriv u, fun ξ hξ ↦ (hu_der ξ hξ).hasDerivWithinAt, fun ξ hξ ↦ ?_⟩
  refine ((hu'_diff ξ hξ).hasDerivAt.hasDerivWithinAt).congr_deriv ?_
  have hpde := (hΨ (ξ / k, 0) (hmem_zero ξ hξ)).2.2.2.2
  dsimp only at hpde
  have hmem : ∀ᶠ y in 𝓝 (ξ / k), k * y ∈ S := by
    have hcont : ContinuousAt (fun y : ℝ ↦ k * y) (ξ / k) :=
      (continuous_const.mul continuous_id).continuousAt
    exact hcont.eventually_mem (by simpa [mul_div_cancel₀ _ hk] using hS.mem_nhds hξ)
  have hu_at0 : HasDerivAt u (deriv u (k * (ξ / k - 2 * α * 0))) (k * (ξ / k - 2 * α * 0)) := by
    rw [mul_zero, sub_zero, mul_div_cancel₀ _ hk]
    exact hu_der ξ hξ
  have ht_der := hasDerivAt_keeWave_t (α := α) (β := β) hu_at0
  have hx_ev : (fun y : ℝ ↦ deriv (fun z ↦ keeTravelingWave k α β u (z, 0)) y) =ᶠ[𝓝 (ξ / k)]
      fun y ↦ (((k * deriv u (k * y) : ℝ) : ℂ) +
        Complex.I * (α : ℂ) * (u (k * y) : ℂ)) *
        Complex.exp (Complex.I * ((α : ℂ) * y + (β : ℂ) * (0 : ℝ))) :=
    hmem.mono fun y hy ↦ by
      have hd := hasDerivAt_keeWave_x (α := α) (β := β) (t := 0)
        (hu_der _ (by simpa [mul_zero, sub_zero] using hy))
      simpa only [mul_zero, sub_zero] using hd.deriv
  have hξ_lin : HasDerivAt (fun y : ℝ ↦ k * y) k (ξ / k) :=
    ((hasDerivAt_id (ξ / k)).const_mul k).congr_deriv (by ring)
  have hu'_k : HasDerivAt (deriv u) (deriv (deriv u) (k * (ξ / k))) (k * (ξ / k)) := by
    rw [mul_div_cancel₀ _ hk]
    exact (hu'_diff ξ hξ).hasDerivAt
  have hu_k : HasDerivAt u (deriv u (k * (ξ / k))) (k * (ξ / k)) := by
    rw [mul_div_cancel₀ _ hk]
    exact hu_der ξ hξ
  have hcoeff : HasDerivAt
      (fun y : ℝ ↦ ((k * deriv u (k * y) : ℝ) : ℂ) +
        Complex.I * (α : ℂ) * (u (k * y) : ℂ))
      (((k * (k * deriv (deriv u) ξ) : ℝ) : ℂ) +
        Complex.I * (α : ℂ) * ((k * deriv u ξ : ℝ) : ℂ)) (ξ / k) := by
    have h1 := ((hu'_k.comp (ξ / k) hξ_lin).const_mul k).ofReal_comp
    have h2 := ((hu_k.comp (ξ / k) hξ_lin).ofReal_comp).const_mul (Complex.I * (α : ℂ))
    refine (h1.fun_add h2).congr_of_eventuallyEq (.of_forall fun y ↦ ?_) |>.congr_deriv ?_
    · simp only [Function.comp_apply]
    · simp only [mul_div_cancel₀ _ hk]
      push_cast
      ring
  have hxx_der :=
    (hcoeff.fun_mul (hasDerivAt_keePhase_x α β 0 (ξ / k))).congr_of_eventuallyEq hx_ev
  have hmod_eq : (fun y : ℝ ↦ Complex.normSq (keeTravelingWave k α β u (y, 0))) =
      fun y ↦ (u (k * y)) ^ 2 := by
    ext y
    rw [keeTravelingWave_apply, mul_zero, sub_zero, Complex.normSq_mul, Complex.normSq_ofReal,
      normSq_keePhase, mul_one, sq]
  have hmod_der : HasDerivAt (fun y : ℝ ↦ Complex.normSq (keeTravelingWave k α β u (y, 0)))
      (2 * u ξ * (deriv u ξ * k)) (ξ / k) := by
    rw [hmod_eq]
    refine ((hu_k.comp (ξ / k) hξ_lin).fun_pow 2).congr_deriv ?_
    simp only [Function.comp_apply, mul_div_cancel₀ _ hk]
    ring
  rw [ht_der.deriv, hxx_der.deriv, hmod_der.deriv, keeTravelingWave_apply,
    Complex.normSq_mul, Complex.normSq_ofReal, normSq_keePhase, mul_one] at hpde
  simp only [mul_zero, sub_zero, mul_div_cancel₀ _ hk] at hpde
  rw [keeWave_pde_algebra] at hpde
  have hreal : k ^ 2 * deriv (deriv u) ξ + 4 * k * u ξ ^ 2 * deriv u ξ -
      (α ^ 2 + β) * u ξ + u ξ ^ 5 = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hpde).resolve_right (Complex.exp_ne_zero _))
  field_simp [hk]
  linarith [hreal]

end TravelingWave

/-! ### 2. Factorization (`eq32`), Bernoulli Reduction (`eq33`), and Line-340 Erratum -/

section FactorizationAndErratum

/-- Equivalence between the factored second-order form `eq32`
$[D + u^2 / k]^2 u = \frac{\alpha^2 + \beta}{k^2} u$ (i.e., `IsExtendedFactoredODEOn` with
`φ₁(u) = -u^2 / k`, `a₁ = b₁ = C₁ = C₂ = 0`, `C₀ = (α^2 + β)/k^2`) and `eq31`
(`ODE.IsLienardSolOn`). -/
theorem kee_eq32_iff_eq31 (k α β : ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / k) 0 0 ((α ^ 2 + β) / k ^ 2) 0 0 S u ↔
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k)
        (fun u₀ ↦ -(α ^ 2 + β) / k ^ 2 * u₀ + u₀ ^ 5 / k ^ 2) S u := by
  rw [isExtendedFactoredODEOn_iff, ODE.isLienardSolOn_iff]
  constructor <;> rintro ⟨u', hu, hu'⟩ <;> refine ⟨u', hu, fun ξ hξ ↦ ?_⟩
  · have hder := (hu' ξ hξ).2
    have hcube : HasDerivWithinAt (fun s ↦ u s ^ 3 / k) (3 * u ξ ^ 2 * u' ξ / k) S ξ :=
      (((hu ξ hξ).fun_pow 3).div_const k).congr_deriv (by ring)
    refine ((hder.fun_sub hcube).congr (fun s _ ↦ by ring) (by ring)).congr_deriv ?_
    ring
  · refine ⟨Or.inl rfl, ?_⟩
    have hder := hu' ξ hξ
    have hcube : HasDerivWithinAt (fun s ↦ u s ^ 3 / k) (3 * u ξ ^ 2 * u' ξ / k) S ξ :=
      (((hu ξ hξ).fun_pow 3).div_const k).congr_deriv (by ring)
    refine ((hder.fun_add hcube).congr (fun s _ ↦ by ring) (by ring)).congr_deriv ?_
    ring

/-- **Bernoulli reduction (`eq33` → `eq32`, `eq31`)**: if `w` solves the scalar Riccati equation
`w' = (α^2 + β) / k^2 - w^2` on `S` and `u` solves `[D + u^2 / k] u = u * w` within `S`, then
`u` solves both `eq32` (`IsExtendedFactoredODEOn`) and `eq31` (`ODE.IsLienardSolOn`). -/
theorem kee_of_bernoulli_eq33 {k α β : ℝ} {S : Set ℝ} {w u : ℝ → ℝ}
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ (α ^ 2 + β) / k ^ 2) 0 (fun _ ↦ -1) w S)
    (hu : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ) :
    IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / k) 0 0 ((α ^ 2 + β) / k ^ 2) 0 0 S u ∧
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k)
        (fun u₀ ↦ -(α ^ 2 + β) / k ^ 2 * u₀ + u₀ ^ 5 / k ^ 2) S u := by
  have hw' : ODE.IsRiccatiSolOn (fun _ ↦ (α ^ 2 + β) / k ^ 2)
      (fun _ ↦ 0 - 2 * 0) (fun _ ↦ 0 - 1) w S :=
    hw.congr (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ rfl)
  have hext :
      IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / k) 0 0 ((α ^ 2 + β) / k ^ 2) 0 0 S u :=
    isExtendedFactoredODEOn_of_isRiccatiSolOn (c₁ := 0) (by norm_num) hw' fun ξ hξ ↦
      ⟨Or.inl rfl, (hu ξ hξ).congr_deriv (by ring)⟩
  exact ⟨hext, (kee_eq32_iff_eq31 k α β S u).mp hext⟩

/-- Lifting a Bernoulli solution `u` (`eq33`) on an open set `S` (`k ≠ 0`) directly to a
classical solution `keeTravelingWave k α β u` of the Kundu–Eckhaus PDE (`eq30`). -/
theorem kee_travelingWave_of_bernoulli_eq33 {k α β : ℝ} {S : Set ℝ} {w u : ℝ → ℝ}
    (hk : k ≠ 0) (hS : IsOpen S)
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ (α ^ 2 + β) / k ^ 2) 0 (fun _ ↦ -1) w S)
    (hu : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ) :
    IsKunduEckhausSolOn {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S}
      (keeTravelingWave k α β u) :=
  isKunduEckhausSolOn_travelingWave_of_isLienardSolOn hk hS (kee_of_bernoulli_eq33 hw hu).2

/-- Shared denominator-to-Bernoulli derivative criterion for `u = A / √D`: if `k ≠ 0`,
`A ^ 2 = k * c`, `0 < D ξ` on `S`, and `D' + 2 * w * D = 2 * c` on `S`, then `u` solves the
Kundu–Eckhaus Bernoulli equation `[D + u^2 / k] u = u * w` (`eq33`) on `S`. -/
theorem hasDerivWithinAt_kee_bernoulli_of_denom {k c A : ℝ} {w D u : ℝ → ℝ} {S : Set ℝ}
    (hk : k ≠ 0) (hA : A ^ 2 = k * c) (hD_pos : ∀ ξ ∈ S, 0 < D ξ)
    (hD_der : ∀ ξ ∈ S, ∃ D' : ℝ, HasDerivWithinAt D D' S ξ ∧ D' + 2 * w ξ * D ξ = 2 * c)
    (hu_eq : ∀ ξ ∈ S, u ξ = A / Real.sqrt (D ξ)) :
    ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ := by
  intro ξ hξ
  obtain ⟨D', hD, hode⟩ := hD_der ξ hξ
  have hDp : 0 < D ξ := hD_pos ξ hξ
  have hrp : 0 < Real.sqrt (D ξ) := Real.sqrt_pos.mpr hDp
  have hsq : Real.sqrt (D ξ) ^ 2 = D ξ := Real.sq_sqrt hDp.le
  have hsqrt_der : HasDerivWithinAt (fun s ↦ Real.sqrt (D s))
      (1 / (2 * Real.sqrt (D ξ)) * D') S ξ :=
    (Real.hasDerivAt_sqrt hDp.ne').comp_hasDerivWithinAt ξ hD
  have hinv_der : HasDerivWithinAt (fun s ↦ (Real.sqrt (D s))⁻¹)
      (-(1 / (2 * Real.sqrt (D ξ)) * D') / Real.sqrt (D ξ) ^ 2) S ξ :=
    hsqrt_der.fun_inv hrp.ne'
  have hquot_der : HasDerivWithinAt (fun s ↦ A / Real.sqrt (D s))
      (A * (-(1 / (2 * Real.sqrt (D ξ)) * D') / Real.sqrt (D ξ) ^ 2)) S ξ := by
    simpa only [div_eq_mul_inv] using hinv_der.const_mul A
  refine (hquot_der.congr hu_eq (hu_eq ξ hξ)).congr_deriv ?_
  rw [hu_eq ξ hξ]
  have hr_ne : Real.sqrt (D ξ) ≠ 0 := hrp.ne'
  have hD_ne : D ξ ≠ 0 := hDp.ne'
  have hD'_eq : D' = 2 * c - 2 * w ξ * D ξ := eq_sub_of_add_eq hode
  field_simp [hk, hr_ne, hD_ne]
  rw [hsq, hD'_eq]
  linear_combination 2 * A * hA

/-- Full Kundu–Eckhaus Bernoulli-to-PDE solution chain (`eq33`, `eq32`, `eq31`, `eq30`) on an open
set `S`: `S` is open, `w` solves `w' = C₀ - w^2`, `u` solves `[D + u^2 / k] u = u * w` (`eq33`),
`u` solves `eq32` (`IsExtendedFactoredODEOn`) and `eq31` (`ODE.IsLienardSolOn`), and
`keeTravelingWave k α β u` solves the Kundu–Eckhaus PDE (`eq30`). -/
abbrev IsKeeSolutionChainOn (C₀ k α β : ℝ) (S : Set ℝ) (w u : ℝ → ℝ) : Prop :=
  IsOpen S ∧
    ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S ∧
    (∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ) ∧
    IsExtendedFactoredODEOn (fun u₀ ↦ -u₀ ^ 2 / k) 0 0 C₀ 0 0 S u ∧
    ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k)
      (fun u₀ ↦ -C₀ * u₀ + u₀ ^ 5 / k ^ 2) S u ∧
    IsKunduEckhausSolOn {p : ℝ × ℝ | k * (p.1 - 2 * α * p.2) ∈ S}
      (keeTravelingWave k α β u)

/-- Shared packaging theorem for Kundu–Eckhaus Bernoulli solutions (`eq33` → `eq32` → `eq31` →
`eq30`): given `k ≠ 0`, `(α ^ 2 + β) / k ^ 2 = C₀`, an open set `S : Set ℝ`, a Riccati solution
`w` to `w' = C₀ - w^2` on `S`, and a Bernoulli solution `u` to `[D + u^2 / k] u = u * w` on `S`,
packages the full chain of solution witnesses on `S`. -/
theorem kee_package_of_bernoulli {C₀ k α β : ℝ} {S : Set ℝ} {w u : ℝ → ℝ}
    (hk : k ≠ 0) (hαβ : (α ^ 2 + β) / k ^ 2 = C₀) (hS : IsOpen S)
    (hw : ODE.IsRiccatiSolOn (fun _ ↦ C₀) 0 (fun _ ↦ -1) w S)
    (hu : ∀ ξ ∈ S, HasDerivWithinAt u (u ξ * w ξ - u ξ ^ 3 / k) S ξ) :
    IsKeeSolutionChainOn C₀ k α β S w u := by
  have hw' : ODE.IsRiccatiSolOn (fun _ ↦ (α ^ 2 + β) / k ^ 2) 0 (fun _ ↦ -1) w S :=
    hαβ ▸ hw
  have hmain := kee_of_bernoulli_eq33 (α := α) (β := β) hw' hu
  have hwave := kee_travelingWave_of_bernoulli_eq33 hk hS hw' hu
  have hcoeff : -(α ^ 2 + β) / k ^ 2 = -C₀ := by
    rw [← hαβ]
    ring
  refine ⟨hS, hw, hu, hαβ ▸ hmain.1, ?_, hwave⟩
  simpa only [hcoeff] using hmain.2

/-- **Counterexample to the line-340 sign typo** (`CommutativeFactorizationTheory1.tex:340`):
1. Taking `a₁ = 1, b₁ = 0, k = 1, α = 0, β = 0, C₀ = 0` and `φ₁(u₀) = -u₀ ^ 2 + 1 / 2`, the
   literal line-340 equation `2 * φ₁ u₀ + u₀ * φ₁' u₀ - (a₁ - b₁) = -4 * u₀ ^ 2 / k` holds
   identically, yet `u(ξ) = √(1 / (2 * ξ))` solves `eq31` on `Set.Ioi 0` while failing
   `IsExtendedFactoredODEOn φ₁ 1 0 0 0 0 (Set.Ioi 0) u`.
2. Conversely, the repaired family `φ₁_rep(u₀) = -u₀ ^ 2 - 1 / 2` satisfies
   `IsExtendedFactoredODEOn φ₁_rep 1 0 (-1 / 4) 0 0 = eq31`, yet violates literal line 340 at
   `u₀ = 0`. -/
theorem kee_line340_counterexample :
    let φ₁ : ℝ → ℝ := fun u₀ ↦ -u₀ ^ 2 + 1 / 2
    let φ₁' : ℝ → ℝ := fun u₀ ↦ -2 * u₀
    let u : ℝ → ℝ := fun ξ ↦ Real.sqrt (1 / (2 * ξ))
    (∀ u₀ : ℝ, 2 * φ₁ u₀ + u₀ * φ₁' u₀ - (1 - 0) = -(4 * u₀ ^ 2 / 1)) ∧
    ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / 1)
      (fun u₀ ↦ -(0 ^ 2 + 0) / 1 ^ 2 * u₀ + u₀ ^ 5 / 1 ^ 2) (Set.Ioi 0) u ∧
    ¬ IsExtendedFactoredODEOn φ₁ 1 0 0 0 0 (Set.Ioi 0) u ∧
    (let φ₁_rep : ℝ → ℝ := fun u₀ ↦ -u₀ ^ 2 - 1 / 2
     2 * φ₁_rep 0 + 0 * φ₁' 0 - (1 - 0) ≠ -(4 * (0 : ℝ) ^ 2 / 1)) := by
  intro φ₁ φ₁' u
  have hu_pos : ∀ ξ ∈ Set.Ioi (0 : ℝ), 0 < u ξ := fun ξ (hξ : 0 < ξ) ↦
    Real.sqrt_pos.mpr (by positivity)
  have hu_der : ∀ ξ ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt u (-u ξ ^ 3) (Set.Ioi 0) ξ := by
    intro ξ (hξ : 0 < ξ)
    have h2 : 2 * ξ ≠ 0 := by positivity
    have hdiv : HasDerivAt (fun s : ℝ ↦ 1 / (2 * s)) (-2 / (2 * ξ) ^ 2) ξ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 ξ :=
        ((hasDerivAt_id ξ).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact ((hlin.fun_inv h2).congr_of_eventuallyEq
        (.of_forall fun s ↦ one_div (2 * s))).congr_deriv (by ring)
    have hsq : u ξ ^ 2 = 1 / (2 * ξ) := Real.sq_sqrt (by positivity)
    refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasDerivWithinAt ξ
      hdiv.hasDerivWithinAt).congr_deriv ?_
    have hne : u ξ ≠ 0 := (hu_pos ξ hξ).ne'
    calc
      1 / (2 * u ξ) * (-2 / (2 * ξ) ^ 2)
          = -(1 / (2 * ξ)) ^ 2 / u ξ := by field_simp [h2, hne]
      _ = -(u ξ ^ 2) ^ 2 / u ξ := by rw [hsq]
      _ = -u ξ ^ 3 := by field_simp [hne]
  have hlien : ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / 1)
      (fun u₀ ↦ -(0 ^ 2 + 0) / 1 ^ 2 * u₀ + u₀ ^ 5 / 1 ^ 2) (Set.Ioi 0) u :=
    (kee_of_bernoulli_eq33 (k := 1) (α := 0) (β := 0) (S := Set.Ioi 0)
      (w := fun _ ↦ 0) (u := u)
      (by
        rw [ODE.isRiccatiSolOn_iff]
        intro t _
        exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_deriv (by norm_num))
      (fun ξ hξ ↦ (hu_der ξ hξ).congr_deriv (by ring))).2
  refine ⟨fun u₀ ↦ by dsimp only [φ₁, φ₁']; ring, hlien, ?_, by dsimp only [φ₁']; norm_num⟩
  intro hext
  rw [isExtendedFactoredODEOn_iff] at hext
  rcases hext with ⟨u', hu', hΦ'⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hu'1 : HasDerivAt u (u' (1 / 2)) (1 / 2) :=
    (hu' (1 / 2) hmem).hasDerivAt (Ioi_mem_nhds hmem)
  have hu1 : HasDerivAt u (-u (1 / 2) ^ 3) (1 / 2) :=
    (hu_der (1 / 2) hmem).hasDerivAt (Ioi_mem_nhds hmem)
  have hu_val : u (1 / 2) = 1 := by simp [u]
  have hu'_val : u' (1 / 2) = -1 := by
    have := hu'1.unique hu1
    rw [hu_val] at this
    linarith
  have hΦ_eq : ∀ ξ ∈ Set.Ioi (0 : ℝ),
      u' ξ - (φ₁ (u ξ) + 1) * u ξ = -(3 / 2 : ℝ) * u ξ := by
    intro ξ hξ
    have h1 := (hu' ξ hξ).hasDerivAt (Ioi_mem_nhds hξ)
    have h2 := (hu_der ξ hξ).hasDerivAt (Ioi_mem_nhds hξ)
    have hu'ξ : u' ξ = -u ξ ^ 3 := h1.unique h2
    rw [hu'ξ]
    dsimp only [φ₁]
    ring
  have hΦ_der_true : HasDerivAt (fun s ↦ -(3 / 2 : ℝ) * u s) (3 / 2) (1 / 2) := by
    have h1 := hu1.const_mul (-(3 / 2 : ℝ))
    refine h1.congr_deriv ?_
    rw [hu_val]
    norm_num
  have hΦ_der_ext := (hΦ' (1 / 2) hmem).2.hasDerivAt (Ioi_mem_nhds hmem)
  have hΦ_der_congr := hΦ_der_ext.congr_of_eventuallyEq
    ((isOpen_Ioi.eventually_mem hmem).mono fun s hs ↦ (hΦ_eq s hs).symm)
  have heq_deriv := hΦ_der_true.unique hΦ_der_congr
  rw [hu_val, hu'_val] at heq_deriv
  dsimp only [φ₁] at heq_deriv
  norm_num at heq_deriv

/-- **Repaired coefficient comparison** for lines 340–341:
1. Under the corrected sign `2 * φ₁ y + y * φ₁' y + (a₁ - b₁) = -(4 * y ^ 2 / k)` together with
   line 341 (`φ₁ y ^ 2 + (a₁ - b₁) * φ₁ y - a₁ * b₁ - C₀ = -(α ^ 2 + β) / k ^ 2 + y ^ 4 / k ^ 2`),
   `IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ 0 0 S u` is equivalent to `eq31`.
2. For all `a₁, b₁, k, α, β : ℝ`, the choice `φ₁ u₀ = -u₀ ^ 2 / k - (a₁ - b₁) / 2` and
   `C₀ = (α ^ 2 + β) / k ^ 2 - ((a₁ + b₁) / 2) ^ 2` satisfies both repaired coefficient identities
   and hence gives `IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ 0 0 S u ↔ eq31`. -/
theorem kee_coeff_comparison_repaired {φ₁ φ₁' : ℝ → ℝ} {a₁ b₁ C₀ k α β : ℝ}
    {S : Set ℝ} {u : ℝ → ℝ} (hφ₁ : ∀ ξ ∈ S, HasDerivAt φ₁ (φ₁' (u ξ)) (u ξ))
    (hc_damp : ∀ y, 2 * φ₁ y + y * φ₁' y + (a₁ - b₁) = -(4 * y ^ 2 / k))
    (hc_rest : ∀ y, φ₁ y ^ 2 + (a₁ - b₁) * φ₁ y - a₁ * b₁ - C₀ =
      -(α ^ 2 + β) / k ^ 2 + y ^ 4 / k ^ 2) :
    IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ 0 0 S u ↔
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k)
        (fun u₀ ↦ -(α ^ 2 + β) / k ^ 2 * u₀ + u₀ ^ 5 / k ^ 2) S u := by
  rw [isExtendedFactoredODEOn_iff, ODE.isLienardSolOn_iff]
  constructor <;> rintro ⟨u', hu, hu'⟩ <;> refine ⟨u', hu, fun ξ hξ ↦ ?_⟩
  · have hcomp : HasDerivWithinAt (fun s ↦ (φ₁ (u s) + a₁) * u s)
        ((φ₁' (u ξ) * u' ξ) * u ξ + (φ₁ (u ξ) + a₁) * u' ξ) S ξ :=
      (((hφ₁ ξ hξ).comp_hasDerivWithinAt ξ (hu ξ hξ)).add_const a₁).fun_mul (hu ξ hξ)
    have hder := ((hu' ξ hξ).2.fun_add hcomp).congr (fun s _ ↦ by ring) (by ring)
    refine hder.congr_deriv ?_
    have hd := hc_damp (u ξ)
    have hr := hc_rest (u ξ)
    linear_combination u' ξ * hd - u ξ * hr
  · refine ⟨Or.inl rfl, ?_⟩
    have hcomp : HasDerivWithinAt (fun s ↦ (φ₁ (u s) + a₁) * u s)
        ((φ₁' (u ξ) * u' ξ) * u ξ + (φ₁ (u ξ) + a₁) * u' ξ) S ξ :=
      (((hφ₁ ξ hξ).comp_hasDerivWithinAt ξ (hu ξ hξ)).add_const a₁).fun_mul (hu ξ hξ)
    refine ((hu' ξ hξ).fun_sub hcomp).congr_deriv ?_
    have hd := hc_damp (u ξ)
    have hr := hc_rest (u ξ)
    linear_combination -(u' ξ * hd) + u ξ * hr

/-- Canonical `(a₁, b₁)` family solving the repaired coefficient comparison for `eq31`:
`φ₁(u₀) = -u₀ ^ 2 / k - (a₁ - b₁) / 2` and `C₀ = (α ^ 2 + β) / k ^ 2 - ((a₁ + b₁) / 2) ^ 2`. -/
theorem kee_coeff_comparison_repaired_family (a₁ b₁ k α β : ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    let φ₁ : ℝ → ℝ := fun u₀ ↦ -u₀ ^ 2 / k - (a₁ - b₁) / 2
    let φ₁' : ℝ → ℝ := fun u₀ ↦ -2 * u₀ / k
    let C₀ : ℝ := (α ^ 2 + β) / k ^ 2 - ((a₁ + b₁) / 2) ^ 2
    (∀ u₀, 2 * φ₁ u₀ + u₀ * φ₁' u₀ + (a₁ - b₁) = -(4 * u₀ ^ 2 / k)) ∧
    (∀ u₀, φ₁ u₀ ^ 2 + (a₁ - b₁) * φ₁ u₀ - a₁ * b₁ - C₀ =
      -(α ^ 2 + β) / k ^ 2 + u₀ ^ 4 / k ^ 2) ∧
    (IsExtendedFactoredODEOn φ₁ a₁ b₁ C₀ 0 0 S u ↔
      ODE.IsLienardSolOn (fun u₀ ↦ 4 * u₀ ^ 2 / k)
        (fun u₀ ↦ -(α ^ 2 + β) / k ^ 2 * u₀ + u₀ ^ 5 / k ^ 2) S u) := by
  intro φ₁ φ₁' C₀
  refine ⟨fun u₀ ↦ by dsimp only [φ₁, φ₁']; ring,
    fun u₀ ↦ by dsimp only [φ₁, C₀]; ring, ?_⟩
  refine kee_coeff_comparison_repaired (φ₁' := φ₁') ?_
    (fun u₀ ↦ by dsimp only [φ₁, φ₁']; ring)
    (fun u₀ ↦ by dsimp only [φ₁, C₀]; ring)
  intro ξ _
  have hd : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / k - (a₁ - b₁) / 2) (-(2 * u ξ) / k) (u ξ) :=
    (((hasDerivAt_pow 2 (u ξ)).neg.div_const k).sub_const _).congr_deriv (by ring)
  exact hd.congr_deriv (by dsimp only [φ₁']; ring)

end FactorizationAndErratum

end Papers.arxiv_2609_06932
