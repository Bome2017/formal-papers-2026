module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Domoshnitsky, Oleg Kupervasser,
   Anatoly Polonsky, "Integro-differential equations in angular stabilization of drone motion by
   distributed feedback control", arXiv:2607.18251 (v1), https://arxiv.org/abs/2607.18251.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_18251/README.md.
-/

public import Papers.arxiv_2607_18251.Defs
public import PaperLib.Analysis.IntegralEquation.Volterra.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-!
# Reduction of Volterra Integro-Differential Equations to ODE Systems (Section 3)

Formalization of Section 3 (*"Method for studies of integro-differential equations"*) of
Domoshnitsky, Kupervasser, and Polonsky, *"Integro-differential equations in angular stabilization
of drone motion by distributed feedback control"* (`arXiv:2607.18251v1`, lines 509–655).

## Main declarations

- `Papers.arxiv_2607_18251.expVolterraIntegral`: scalar Volterra integral operator with
  exponential kernel `∫ s in 0..t, Real.exp (-γ * (t - s)) * u s`, together with its
  identification with `MeasureTheory.volterraOp` (`expVolterraIntegral_eq_volterraOp`).
- `Papers.arxiv_2607_18251.hasDerivAt_expVolterraIntegral`,
  `Papers.arxiv_2607_18251.eq_expVolterraIntegral_add_mul_exp`,
  `Papers.arxiv_2607_18251.expVolterraIntegral_iff_hasDerivAt`: variation-of-constants / Cauchy
  function identities (eqs. 3.4–3.5 and 3.8).
- `Papers.arxiv_2607_18251.finiteRank_integroDiff_iff_odeSystem`: exact equivalence between the
  `n`-th order integro-differential equation (3.1) with finite-rank separable exponential kernels
  (Remark 3.3, eq. 3.9) and the finite-dimensional auxiliary ODE system (3.6)–(3.8).
- `Papers.arxiv_2607_18251.series_integroDiff_iff_odeSystem` and
  `Papers.arxiv_2607_18251.doubleSeries_integroDiff_iff_odeSystem`: exact equivalence
  (Theorem 3.1, eqs. 3.1–3.8) between the integro-differential equation with countable /
  double-series exponential kernels and the countable auxiliary ODE system under dominated `L¹`
  summability.
- `Papers.arxiv_2607_18251.not_isHurwitzStable_system44Matrix_zero`,
  `Papers.arxiv_2607_18251.not_isGloballyExpStable_system44Matrix_zero`: impossibility of
  exponential stabilization of `x''(t) + β₁ ∫₀ᵗ e^{-γ₁(t-s)} x(s) ds = 0` (Remark 3.4, eq. 3.10).
- `Papers.arxiv_2607_18251.isHurwitzStable_system411Matrix_zero_iff`,
  `Papers.arxiv_2607_18251.isHurwitzStable_system411Matrix_seven_four_iff`,
  `Papers.arxiv_2607_18251.isHurwitzStable_system411Matrix_remark34_example`,
  `Papers.arxiv_2607_18251.isGloballyExpStable_system411Matrix_remark34_example`: exponential
  stabilization of `x''(t) + β₁ ∫₀ᵗ e^{-γ₁(t-s)} x(s) ds + β₂ ∫₀ᵗ e^{-γ₂(t-s)} x(s) ds = 0`
  (Remark 3.4, eq. 3.11), exact Hurwitz zone for `(γ₁, γ₂) = (7, 4)`, and the witness
  `(β₁, β₂) = (50, -28)`.

## Source correspondence

- Equations (3.1)–(3.8) and Theorem 3.1 (`drone_stability.tex`, lines 513–572).
- Remark 3.3, equation (3.9) (`drone_stability.tex`, lines 600–615).
- Remark 3.4, equations (3.10)–(3.11) (`drone_stability.tex`, lines 616–647).

## Formalization Notes

- In equation (3.7) (`drone_stability.tex`, line 554), the right-hand side is written
  `\beta_j^{*m}(t) x(t)` for all `m = 0, \dots, n - 1`, whereas equation (3.1) integrates
  `k^m(t, s) x^{(m)}(s)`; the mathematically exact forcing is `\beta_j^{*m}(t) x^{(m)}(t)`
  (`xDeriv m t`).
- In Remark 3.4 (`drone_stability.tex`, line 647), the lower bound on `\beta_1` for
  `\gamma_1 = 7, \gamma_2 = 4` is printed as `-1.75 < \beta_1` with the factor `\beta_2`
  omitted; the exact Routh–Hurwitz condition is `\max(0, -(7/4)\beta_2) < \beta_1` (i.e.
  `-1.75 \beta_2 < \beta_1` since `\beta_2 < 0`).
-/

public section

namespace Papers.arxiv_2607_18251

open Matrix Polynomial MeasureTheory intervalIntegral

/-! ### 1. Exponential-Kernel Volterra Operators and Variation of Constants -/

/-- The scalar Volterra integral operator with exponential kernel `e^{-γ (t - s)}` anchored at
`0`: `(expVolterraIntegral γ u) t = ∫ s in 0..t, Real.exp (-γ * (t - s)) * u s`. -/
@[expose] noncomputable def expVolterraIntegral (γ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * u s

/-- Function-level definitional equation for `expVolterraIntegral`. -/
theorem expVolterraIntegral_def (γ : ℝ) (u : ℝ → ℝ) :
    expVolterraIntegral γ u = fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * u s := rfl

/-- Pointwise evaluation equation for `expVolterraIntegral`. -/
@[simp]
theorem expVolterraIntegral_apply (γ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    expVolterraIntegral γ u t = ∫ s in (0 : ℝ)..t, Real.exp (-γ * (t - s)) * u s := rfl

/-- At `t = 0`, `expVolterraIntegral γ u 0 = 0`. -/
theorem expVolterraIntegral_zero (γ : ℝ) (u : ℝ → ℝ) : expVolterraIntegral γ u 0 = 0 := by
  simp [expVolterraIntegral_apply]

/-- On the zero function, `expVolterraIntegral γ 0 t = 0`. -/
theorem expVolterraIntegral_zero_fn (γ t : ℝ) : expVolterraIntegral γ 0 t = 0 := by
  simp [expVolterraIntegral_apply]

/-- Scalar multiplication in the integrand commutes with `expVolterraIntegral`. -/
theorem expVolterraIntegral_const_mul (γ c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    expVolterraIntegral γ (fun s ↦ c * u s) t = c * expVolterraIntegral γ u t := by
  simp only [expVolterraIntegral_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Identification of `expVolterraIntegral γ` with `MeasureTheory.volterraOp` on `ℝ` for the
exponential continuous-linear-map kernel `t s ↦ Real.exp (-γ * (t - s)) • id`. -/
theorem expVolterraIntegral_eq_volterraOp (γ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    expVolterraIntegral γ u t =
      MeasureTheory.volterraOp
        (fun t s ↦ Real.exp (-γ * (t - s)) • ContinuousLinearMap.id ℝ ℝ) 0 u t := by
  simp [expVolterraIntegral_apply, MeasureTheory.volterraOp_apply]

/-- Factorization of `expVolterraIntegral γ z t` as `e^{-γ t} ∫₀ᵗ e^{γ s} z(s) ds`. -/
theorem expVolterraIntegral_eq_exp_mul_integral (γ : ℝ) (z : ℝ → ℝ) (t : ℝ) :
    expVolterraIntegral γ z t =
      Real.exp (-γ * t) * ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * z s := by
  rw [expVolterraIntegral_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Cauchy-function differentiation (eqs. 3.4 and 3.8)**: for any continuous forcing `z : ℝ → ℝ`,
`v(t) = ∫₀ᵗ e^{-γ(t-s)} z(s) ds` solves `v'(t) = -γ v(t) + z(t)` for all `t ∈ ℝ`. -/
theorem hasDerivAt_expVolterraIntegral (γ : ℝ) {z : ℝ → ℝ} (hz : Continuous z) (t : ℝ) :
    HasDerivAt (expVolterraIntegral γ z) (-γ * expVolterraIntegral γ z t + z t) t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * z s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hz
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  have hG : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hexp : HasDerivAt (fun u ↦ Real.exp (-γ * u)) (-γ * Real.exp (-γ * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-γ)))
  have hprod :
      HasDerivAt (fun u ↦ Real.exp (-γ * u) * G u)
        ((-γ * Real.exp (-γ * t)) * G t + Real.exp (-γ * t) * g t) t := hexp.mul hG
  have hfun : (fun u ↦ Real.exp (-γ * u) * G u) = expVolterraIntegral γ z := by
    ext u; exact (expVolterraIntegral_eq_exp_mul_integral γ z u).symm
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have hcancel : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero]
  calc
    (-γ * Real.exp (-γ * t)) * G t + Real.exp (-γ * t) * g t
        = -γ * (Real.exp (-γ * t) * G t) + (Real.exp (-γ * t) * Real.exp (γ * t)) * z t := by
          dsimp only [g]; ring
    _ = -γ * expVolterraIntegral γ z t + z t := by
          rw [← expVolterraIntegral_eq_exp_mul_integral, hcancel, one_mul]

/-- **Variation-of-constants representation (eq. 3.5)**: every global solution of
`v'(t) + γ v(t) = z(t)` with continuous `z` satisfies
`v(t) = ∫₀ᵗ e^{-γ(t-s)} z(s) ds + v(0) e^{-γ t}`. -/
theorem eq_expVolterraIntegral_add_mul_exp (γ : ℝ) {z v : ℝ → ℝ} (hz : Continuous z)
    (hv : ∀ t : ℝ, HasDerivAt v (-γ * v t + z t) t) (t : ℝ) :
    v t = expVolterraIntegral γ z t + v 0 * Real.exp (-γ * t) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * v s
  have hF : ∀ s : ℝ, HasDerivAt F (Real.exp (γ * s) * z s) s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (γ * u)) (γ * Real.exp (γ * s)) s := by
      simpa [Function.comp_def, mul_comm] using
        ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul γ))
    refine (hexp.mul (hv s)).congr_deriv ?_
    ring
  have hint : ∫ s in (0 : ℝ)..t, Real.exp (γ * s) * z s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hz).intervalIntegrable
        0 t)
  have hcancel : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero]
  have hF0 : F 0 = v 0 := by simp [F]
  rw [expVolterraIntegral_eq_exp_mul_integral, hint, hF0]
  dsimp only [F]
  have hident :
      Real.exp (-γ * t) * (Real.exp (γ * t) * v t - v 0) + v 0 * Real.exp (-γ * t) = v t := by
    calc
      Real.exp (-γ * t) * (Real.exp (γ * t) * v t - v 0) + v 0 * Real.exp (-γ * t)
          = (Real.exp (-γ * t) * Real.exp (γ * t)) * v t := by ring
      _ = v t := by rw [hcancel, one_mul]
  exact hident.symm

/-- Uniqueness of the zero-initial-value solution (eqs. 3.4 and 3.8): if `v(0) = 0` and
`v'(t) = -γ v(t) + z(t)` for continuous `z`, then `v = expVolterraIntegral γ z`. -/
theorem eq_expVolterraIntegral_of_hasDerivAt (γ : ℝ) {z v : ℝ → ℝ} (hz : Continuous z)
    (hv0 : v 0 = 0) (hv : ∀ t : ℝ, HasDerivAt v (-γ * v t + z t) t) :
    v = expVolterraIntegral γ z := by
  ext t
  have h := eq_expVolterraIntegral_add_mul_exp γ hz hv t
  rw [hv0, zero_mul, add_zero] at h
  exact h

/-- Equivalence between `v = expVolterraIntegral γ z` and the initial-value ODE problem
`v(0) = 0`, `v'(t) = -γ v(t) + z(t)` for continuous `z`. -/
theorem expVolterraIntegral_iff_hasDerivAt (γ : ℝ) {z v : ℝ → ℝ} (hz : Continuous z) :
    v = expVolterraIntegral γ z ↔ v 0 = 0 ∧ ∀ t : ℝ, HasDerivAt v (-γ * v t + z t) t := by
  constructor
  · rintro rfl; exact ⟨expVolterraIntegral_zero γ z, hasDerivAt_expVolterraIntegral γ hz⟩
  · rintro ⟨hv0, hv⟩; exact eq_expVolterraIntegral_of_hasDerivAt γ hz hv0 hv

/-! ### 2. Finite-Rank Separable Exponential Kernel Reduction (Remark 3.3, Eq. 3.9) -/

/-- Finite-rank separable exponential kernel (Remark 3.3, eq. 3.9):
`k^m(t, s) = ∑ p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s`. -/
@[expose] noncomputable def finiteRankExpKernel {n : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    (βStar : Fin n → ι → ℝ → ℝ) (m : Fin n) (t s : ℝ) : ℝ :=
  ∑ p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s

/-- Function-level definitional equation for `finiteRankExpKernel`. -/
theorem finiteRankExpKernel_def {n : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    (βStar : Fin n → ι → ℝ → ℝ) :
    finiteRankExpKernel c β γ βStar =
      fun m t s ↦ ∑ p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s := rfl

/-- Pointwise evaluation equation for `finiteRankExpKernel`. -/
@[simp]
theorem finiteRankExpKernel_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    (βStar : Fin n → ι → ℝ → ℝ) (m : Fin n) (t s : ℝ) :
    finiteRankExpKernel c β γ βStar m t s =
      ∑ p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s := rfl

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint : ∀ (t : Finset ι), (∀ i ∈ t, Continuous (f i)) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert i t hi ih =>
      intro ht
      have h1 : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
        ext x; exact Finset.sum_insert hi
      rw [h1]
      exact ((ht i (Finset.mem_insert_self i t)).intervalIntegrable a b).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | @insert i s hi ih =>
    have h1 : (∫ x in a..b, ∑ j ∈ insert i s, f j x) =
        ∫ x in a..b, (f i x + ∑ j ∈ s, f j x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [Finset.sum_insert hi]
    rw [h1, intervalIntegral.integral_add
        ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
        (hint s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- Decomposition of the Volterra integral with a finite-rank separable exponential kernel into
a finite sum of `expVolterraIntegral` terms. -/
theorem intervalIntegral_finiteRankExpKernel_mul {n : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    {βStar : Fin n → ι → ℝ → ℝ} (hβStar : ∀ m p, Continuous (βStar m p))
    {u : ℝ → ℝ} (hu : Continuous u) (m : Fin n) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, finiteRankExpKernel c β γ βStar m t s * u s =
      ∑ p : ι, c m p * β m p t *
        expVolterraIntegral (γ m p) (fun s ↦ βStar m p s * u s) t := by
  have hcongr :
      ∫ s in (0 : ℝ)..t, finiteRankExpKernel c β γ βStar m t s * u s =
        ∫ s in (0 : ℝ)..t,
          ∑ p : ι, (c m p * β m p t) * (Real.exp (-γ m p * (t - s)) * (βStar m p s * u s)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [finiteRankExpKernel_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hcongr, intervalIntegral_finset_sum_cont]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, expVolterraIntegral_apply]
  · intro p _
    exact continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        ((hβStar m p).mul hu))

/-- **Theorem 3.1 / Remark 3.3 (Finite-rank ODE reduction, eqs. 3.1, 3.6–3.9)**:
For any order `n : ℕ`, finite index type `ι`, and kernel
`k m t s = ∑ p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s`,
a tuple of continuous functions `xDeriv : Fin n → ℝ → ℝ` and `xNth : ℝ → ℝ` solves the `n`-th
order integro-differential equation (3.1) if and only if there exist auxiliary states
`v : Fin n → ι → ℝ → ℝ` solving the ODE system (3.6)–(3.7) with initial conditions `v m p 0 = 0`
(3.8). (Using the exact forcing `βStar m p t * xDeriv m t` in eq. 3.7 for each derivative order
`m`.) -/
theorem finiteRank_integroDiff_iff_odeSystem {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    {βStar : Fin n → ι → ℝ → ℝ} (hβStar : ∀ m p, Continuous (βStar m p))
    (k : Fin n → ℝ → ℝ → ℝ)
    (hk : ∀ m t s, k m t s = ∑ p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s)
    {xDeriv : Fin n → ℝ → ℝ} {xNth : ℝ → ℝ}
    (hxDeriv_cont : ∀ m, Continuous (xDeriv m)) :
    (∀ t : ℝ,
      xNth t = f t (fun m ↦ xDeriv m t)
        (fun m ↦ ∫ s in (0 : ℝ)..t, k m t s * xDeriv m s)) ↔
    ∃ v : Fin n → ι → ℝ → ℝ,
      (∀ m p, v m p 0 = 0) ∧
      (∀ m p t, HasDerivAt (v m p) (-γ m p * v m p t + βStar m p t * xDeriv m t) t) ∧
      (∀ t : ℝ,
        xNth t = f t (fun m ↦ xDeriv m t)
          (fun m ↦ ∑ p : ι, c m p * β m p t * v m p t)) := by
  have hk_eq : k = finiteRankExpKernel c β γ βStar := by ext m t s; exact hk m t s
  subst hk_eq
  constructor
  · intro hode
    refine ⟨fun m p ↦ expVolterraIntegral (γ m p) (fun s ↦ βStar m p s * xDeriv m s),
      fun _ _ ↦ expVolterraIntegral_zero _ _,
      fun m p t ↦ hasDerivAt_expVolterraIntegral (γ m p) ((hβStar m p).mul (hxDeriv_cont m)) t,
      fun t ↦ ?_⟩
    rw [hode t]
    congr 1
    ext m
    exact intervalIntegral_finiteRankExpKernel_mul c β γ hβStar (hxDeriv_cont m) m t
  · rintro ⟨v, hv0, hv_deriv, hsys⟩ t
    have hv_eq : ∀ m p, v m p = expVolterraIntegral (γ m p) (fun s ↦ βStar m p s * xDeriv m s) :=
      fun m p ↦ eq_expVolterraIntegral_of_hasDerivAt (γ m p) ((hβStar m p).mul (hxDeriv_cont m))
        (hv0 m p) (hv_deriv m p)
    rw [hsys t]
    congr 1
    ext m
    rw [intervalIntegral_finiteRankExpKernel_mul c β γ hβStar (hxDeriv_cont m) m t]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hv_eq m p]

/-! ### 3. Countable Infinite-Series Kernel Reduction (Theorem 3.1, Eqs. 3.1–3.8) -/

/-- Dominated convergence for exchanging a countable `tsum` and an interval integral on `a..b`
when the `L¹` norms on `Set.uIoc a b` are summable. -/
theorem intervalIntegral_tsum_of_summable_integral_norm {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℝ} {a b : ℝ} (hF_cont : ∀ p : ι, Continuous (F p))
    (hF_sum : Summable fun p : ι ↦ ∫ s in Set.uIoc a b, ‖F p s‖) :
    ∫ s in a..b, ∑' p : ι, F p s = ∑' p : ι, ∫ s in a..b, F p s := by
  have h_sub_sum (u v : ℝ) (hsub : Set.Ioc u v ⊆ Set.uIoc a b) :
      Summable fun p : ι ↦ ∫ s in Set.Ioc u v, ‖F p s‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ MeasureTheory.setIntegral_mono_set ((hF_cont p).norm.integrableOn_uIoc)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (MeasureTheory.ae_of_all _ fun _ hx ↦ hsub hx)) hF_sum
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab]
    simp_rw [intervalIntegral.integral_of_le hab]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun p ↦ (hF_cont p).integrableOn_Ioc) (h_sub_sum a b Set.Ioc_subset_uIoc)).symm
  · rw [intervalIntegral.integral_of_ge hba]
    simp_rw [intervalIntegral.integral_of_ge hba]
    rw [tsum_neg, neg_inj]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun p ↦ (hF_cont p).integrableOn_Ioc) (h_sub_sum b a Set.Ioc_subset_uIoc')).symm

/-- Countable infinite-series separable exponential kernel (Theorem 3.1, eq. 3.3):
`k^m(t, s) = ∑' p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s`. -/
@[expose] noncomputable def seriesExpKernel {n : ℕ} {ι : Type*}
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    (βStar : Fin n → ι → ℝ → ℝ) (m : Fin n) (t s : ℝ) : ℝ :=
  ∑' p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s

/-- Function-level definitional equation for `seriesExpKernel`. -/
theorem seriesExpKernel_def {n : ℕ} {ι : Type*}
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    (βStar : Fin n → ι → ℝ → ℝ) :
    seriesExpKernel c β γ βStar =
      fun m t s ↦ ∑' p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s := rfl

/-- Pointwise evaluation equation for `seriesExpKernel`. -/
@[simp]
theorem seriesExpKernel_apply {n : ℕ} {ι : Type*}
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    (βStar : Fin n → ι → ℝ → ℝ) (m : Fin n) (t s : ℝ) :
    seriesExpKernel c β γ βStar m t s =
      ∑' p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s := rfl

/-- Term-by-term interval integration of `seriesExpKernel m t s * u s` under `L¹` summability on
`Set.uIoc 0 t`. -/
theorem intervalIntegral_seriesExpKernel_mul {n : ℕ} {ι : Type*} [Countable ι]
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    {βStar : Fin n → ι → ℝ → ℝ} (hβStar : ∀ m p, Continuous (βStar m p))
    {u : ℝ → ℝ} (hu : Continuous u) (m : Fin n) (t : ℝ)
    (hsum : Summable fun p : ι ↦
      ‖c m p * β m p t‖ *
        ∫ s in Set.uIoc (0 : ℝ) t, Real.exp (-γ m p * (t - s)) * ‖βStar m p s * u s‖) :
    ∫ s in (0 : ℝ)..t, seriesExpKernel c β γ βStar m t s * u s =
      ∑' p : ι, c m p * β m p t *
        expVolterraIntegral (γ m p) (fun s ↦ βStar m p s * u s) t := by
  let F : ι → ℝ → ℝ := fun p s ↦
    (c m p * β m p t) * (Real.exp (-γ m p * (t - s)) * (βStar m p s * u s))
  have hF_cont : ∀ p : ι, Continuous (F p) := fun p ↦
    continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        ((hβStar m p).mul hu))
  have hF_sum : Summable fun p : ι ↦ ∫ s in Set.uIoc (0 : ℝ) t, ‖F p s‖ := by
    refine hsum.congr fun p ↦ ?_
    have hnorm : ∀ s : ℝ,
        ‖F p s‖ = ‖c m p * β m p t‖ *
          (Real.exp (-γ m p * (t - s)) * ‖βStar m p s * u s‖) := fun s ↦ by
      dsimp only [F]
      rw [norm_mul (c m p * β m p t), norm_mul (Real.exp (-γ m p * (t - s))),
        Real.norm_of_nonneg (Real.exp_pos _).le]
    simp_rw [hnorm, MeasureTheory.integral_const_mul]
  have hcongr :
      ∫ s in (0 : ℝ)..t, seriesExpKernel c β γ βStar m t s * u s =
        ∫ s in (0 : ℝ)..t, ∑' p : ι, F p s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [seriesExpKernel_apply, ← tsum_mul_right]
    exact tsum_congr fun p ↦ by dsimp only [F]; ring
  rw [hcongr, intervalIntegral_tsum_of_summable_integral_norm hF_cont hF_sum]
  refine tsum_congr fun p ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, expVolterraIntegral_apply]

/-- **Theorem 3.1 (Infinite-series ODE reduction, eqs. 3.1–3.8)**:
For any order `n : ℕ`, countable index type `ι`, and series kernel
`k m t s = ∑' p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s`,
under dominated `L¹` summability of the kernel series on `Set.uIoc 0 t`, a tuple of continuous
functions `xDeriv : Fin n → ℝ → ℝ` and `xNth : ℝ → ℝ` solves the `n`-th order integro-differential
equation (3.1) if and only if there exist auxiliary states `v : Fin n → ι → ℝ → ℝ` solving the
countable ODE system (3.6)–(3.7) with initial conditions `v m p 0 = 0` (3.8). -/
theorem series_integroDiff_iff_odeSystem {n : ℕ} {ι : Type*} [Countable ι]
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (c : Fin n → ι → ℝ) (β : Fin n → ι → ℝ → ℝ) (γ : Fin n → ι → ℝ)
    {βStar : Fin n → ι → ℝ → ℝ} (hβStar : ∀ m p, Continuous (βStar m p))
    (k : Fin n → ℝ → ℝ → ℝ)
    (hk : ∀ m t s, k m t s = ∑' p : ι, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s)
    {xDeriv : Fin n → ℝ → ℝ} {xNth : ℝ → ℝ}
    (hxDeriv_cont : ∀ m, Continuous (xDeriv m))
    (hsum : ∀ (m : Fin n) (t : ℝ), Summable fun p : ι ↦
      ‖c m p * β m p t‖ *
        ∫ s in Set.uIoc (0 : ℝ) t, Real.exp (-γ m p * (t - s)) * ‖βStar m p s * xDeriv m s‖) :
    (∀ t : ℝ,
      xNth t = f t (fun m ↦ xDeriv m t)
        (fun m ↦ ∫ s in (0 : ℝ)..t, k m t s * xDeriv m s)) ↔
    ∃ v : Fin n → ι → ℝ → ℝ,
      (∀ m p, v m p 0 = 0) ∧
      (∀ m p t, HasDerivAt (v m p) (-γ m p * v m p t + βStar m p t * xDeriv m t) t) ∧
      (∀ t : ℝ,
        xNth t = f t (fun m ↦ xDeriv m t)
          (fun m ↦ ∑' p : ι, c m p * β m p t * v m p t)) := by
  have hk_eq : k = seriesExpKernel c β γ βStar := by ext m t s; exact hk m t s
  subst hk_eq
  constructor
  · intro hode
    refine ⟨fun m p ↦ expVolterraIntegral (γ m p) (fun s ↦ βStar m p s * xDeriv m s),
      fun _ _ ↦ expVolterraIntegral_zero _ _,
      fun m p t ↦ hasDerivAt_expVolterraIntegral (γ m p) ((hβStar m p).mul (hxDeriv_cont m)) t,
      fun t ↦ ?_⟩
    rw [hode t]
    congr 1
    ext m
    exact intervalIntegral_seriesExpKernel_mul c β γ hβStar (hxDeriv_cont m) m t (hsum m t)
  · rintro ⟨v, hv0, hv_deriv, hsys⟩ t
    have hv_eq : ∀ m p, v m p = expVolterraIntegral (γ m p) (fun s ↦ βStar m p s * xDeriv m s) :=
      fun m p ↦ eq_expVolterraIntegral_of_hasDerivAt (γ m p) ((hβStar m p).mul (hxDeriv_cont m))
        (hv0 m p) (hv_deriv m p)
    rw [hsys t]
    congr 1
    ext m
    rw [intervalIntegral_seriesExpKernel_mul c β γ hβStar (hxDeriv_cont m) m t (hsum m t)]
    exact tsum_congr fun p ↦ by rw [hv_eq m p]

/-- Specialization of `series_integroDiff_iff_odeSystem` to `ℕ × ℕ`, matching the double series
`∑_{i, j} c_{ij}^m β_i^m(t) e^{-γ_{ij}^m (t - s)} β_j^{*m}(s)` in eqs. (3.2)–(3.8). -/
theorem doubleSeries_integroDiff_iff_odeSystem {n : ℕ}
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (c : Fin n → ℕ × ℕ → ℝ) (β : Fin n → ℕ × ℕ → ℝ → ℝ) (γ : Fin n → ℕ × ℕ → ℝ)
    {βStar : Fin n → ℕ × ℕ → ℝ → ℝ} (hβStar : ∀ m p, Continuous (βStar m p))
    (k : Fin n → ℝ → ℝ → ℝ)
    (hk : ∀ m t s, k m t s =
      ∑' p : ℕ × ℕ, c m p * β m p t * Real.exp (-γ m p * (t - s)) * βStar m p s)
    {xDeriv : Fin n → ℝ → ℝ} {xNth : ℝ → ℝ}
    (hxDeriv_cont : ∀ m, Continuous (xDeriv m))
    (hsum : ∀ (m : Fin n) (t : ℝ), Summable fun p : ℕ × ℕ ↦
      ‖c m p * β m p t‖ *
        ∫ s in Set.uIoc (0 : ℝ) t, Real.exp (-γ m p * (t - s)) * ‖βStar m p s * xDeriv m s‖) :
    (∀ t : ℝ,
      xNth t = f t (fun m ↦ xDeriv m t)
        (fun m ↦ ∫ s in (0 : ℝ)..t, k m t s * xDeriv m s)) ↔
    ∃ v : Fin n → ℕ × ℕ → ℝ → ℝ,
      (∀ m p, v m p 0 = 0) ∧
      (∀ m p t, HasDerivAt (v m p) (-γ m p * v m p t + βStar m p t * xDeriv m t) t) ∧
      (∀ t : ℝ,
        xNth t = f t (fun m ↦ xDeriv m t)
          (fun m ↦ ∑' p : ℕ × ℕ, c m p * β m p t * v m p t)) :=
  series_integroDiff_iff_odeSystem f c β γ hβStar k hk hxDeriv_cont hsum

/-! ### 4. Single-Kernel Impossibility and Two-Kernel Stabilization (Remark 3.4) -/

/-- Trajectory equivalence for equation (3.10): a twice-differentiable function `x` with
continuous `x` solves `x''(t) + β₁ ∫₀ᵗ e^{-γ₁(t-s)} x(s) ds = 0` if and only if there exists
`y₁ : ℝ → ℝ` with `y₁(0) = 0` such that `Y(t) = ![x(t), x'(t), y₁(t)]` solves the 3D linear ODE
`Y'(t) = system44Matrix 0 0 γ₁ (-β₁) *ᵥ Y(t)`. -/
theorem eq310_iff_system44 (β₁ γ₁ : ℝ) {x x' x'' : ℝ → ℝ} (hx_cont : Continuous x)
    (hx' : ∀ t : ℝ, HasDerivAt x (x' t) t) (hx'' : ∀ t : ℝ, HasDerivAt x' (x'' t) t) :
    (∀ t : ℝ, x'' t + β₁ * expVolterraIntegral γ₁ x t = 0) ↔
    ∃ y₁ : ℝ → ℝ, y₁ 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ ![x s, x' s, y₁ s])
        (system44Matrix 0 0 γ₁ (-β₁) *ᵥ ![x t, x' t, y₁ t]) t := by
  constructor
  · intro heq
    let y₁ : ℝ → ℝ := fun t ↦ -β₁ * expVolterraIntegral γ₁ x t
    refine ⟨y₁, by simp [y₁], fun t ↦ ?_⟩
    have hy₁ : HasDerivAt y₁ (-γ₁ * y₁ t + -β₁ * x t) t :=
      ((hasDerivAt_expVolterraIntegral γ₁ hx_cont t).const_mul (-β₁)).congr_deriv (by
        dsimp only [y₁]; ring)
    have hx''_eq : x'' t = y₁ t := by have h0 := heq t; dsimp only [y₁]; linarith
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [system44Matrix_apply, mulVec, dotProduct, Fin.sum_univ_three] using hx' t
    · refine (hx'' t).congr_deriv ?_
      simp [hx''_eq, system44Matrix_apply, mulVec, dotProduct, Fin.sum_univ_three]
    · refine hy₁.congr_deriv ?_
      simp [system44Matrix_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · rintro ⟨y₁, hy₁0, hY⟩ t
    have hy₁_deriv : ∀ s : ℝ, HasDerivAt y₁ (-γ₁ * y₁ s + (-β₁ * x s)) s := fun s ↦ by
      refine ((hasDerivAt_pi.1 (hY s)) 2).congr_deriv ?_
      simp [system44Matrix_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hy₁_eq : y₁ = expVolterraIntegral γ₁ (fun s ↦ -β₁ * x s) :=
      eq_expVolterraIntegral_of_hasDerivAt γ₁ (continuous_const.mul hx_cont) hy₁0 hy₁_deriv
    have hx''_eq : x'' t = y₁ t := by
      have h1' := (hx'' t).unique ((hasDerivAt_pi.1 (hY t)) 1)
      simpa [system44Matrix_apply, mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.vecHead, Matrix.vecTail] using h1'
    rw [hx''_eq, hy₁_eq, expVolterraIntegral_const_mul]; ring

/-- Characteristic polynomial of the reduced 3D system for equation (3.10) (Remark 3.4):
`λ³ + γ₁ λ² + β₁`. -/
theorem charpoly_system44Matrix_zero (β₁ γ₁ : ℝ) :
    (system44Matrix 0 0 γ₁ (-β₁)).charpoly = X ^ 3 + C γ₁ * X ^ 2 + C β₁ := by
  rw [charpoly_system44Matrix]
  simp only [zero_add, mul_zero, add_zero, zero_sub, map_zero, zero_mul, RingHom.map_neg]
  ring

/-- **Remark 3.4 (Single-kernel impossibility, eq. 3.10)**: for all `β₁, γ₁ ∈ ℝ`, the reduced
3D matrix `system44Matrix 0 0 γ₁ (-β₁)` is never Hurwitz stable (its characteristic polynomial
`λ³ + γ₁ λ² + β₁` lacks a linear term, violating the Routh–Hurwitz criterion). -/
theorem not_isHurwitzStable_system44Matrix_zero (β₁ γ₁ : ℝ) :
    ¬ (system44Matrix 0 0 γ₁ (-β₁)).IsHurwitzStable := by
  rw [isHurwitzStable_system44Matrix_iff]
  rintro ⟨_, h2, _, _⟩
  linarith

/-- Corollary of `not_isHurwitzStable_system44Matrix_zero`: equation (3.10) is never globally
exponentially stable for any `β₁, γ₁ ∈ ℝ`. -/
theorem not_isGloballyExpStable_system44Matrix_zero (β₁ γ₁ : ℝ) :
    ¬ IsGloballyExpStable (system44Matrix 0 0 γ₁ (-β₁)) := by
  rw [isGloballyExpStable_iff_isHurwitzStable]
  exact not_isHurwitzStable_system44Matrix_zero β₁ γ₁

/-- Trajectory equivalence for equation (3.11): a twice-differentiable function `x` with
continuous `x` solves `x''(t) + β₁ ∫₀ᵗ e^{-γ₁(t-s)} x(s) ds + β₂ ∫₀ᵗ e^{-γ₂(t-s)} x(s) ds = 0`
if and only if there exist `y₁, y₂ : ℝ → ℝ` with `y₁(0) = y₂(0) = 0` such that
`Y(t) = ![x(t), x'(t), y₁(t), y₂(t)]` solves
`Y'(t) = system411Matrix 0 0 γ₁ γ₂ (-β₁) (-β₂) *ᵥ Y(t)`. -/
theorem eq311_iff_system411 (β₁ β₂ γ₁ γ₂ : ℝ) {x x' x'' : ℝ → ℝ} (hx_cont : Continuous x)
    (hx' : ∀ t : ℝ, HasDerivAt x (x' t) t) (hx'' : ∀ t : ℝ, HasDerivAt x' (x'' t) t) :
    (∀ t : ℝ,
      x'' t + β₁ * expVolterraIntegral γ₁ x t + β₂ * expVolterraIntegral γ₂ x t = 0) ↔
    ∃ y₁ y₂ : ℝ → ℝ, y₁ 0 = 0 ∧ y₂ 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ ![x s, x' s, y₁ s, y₂ s])
        (system411Matrix 0 0 γ₁ γ₂ (-β₁) (-β₂) *ᵥ ![x t, x' t, y₁ t, y₂ t]) t := by
  constructor
  · intro heq
    let y₁ : ℝ → ℝ := fun t ↦ -β₁ * expVolterraIntegral γ₁ x t
    let y₂ : ℝ → ℝ := fun t ↦ -β₂ * expVolterraIntegral γ₂ x t
    refine ⟨y₁, y₂, by simp [y₁], by simp [y₂], fun t ↦ ?_⟩
    have hy₁ : HasDerivAt y₁ (-γ₁ * y₁ t + -β₁ * x t) t :=
      ((hasDerivAt_expVolterraIntegral γ₁ hx_cont t).const_mul (-β₁)).congr_deriv (by
        dsimp only [y₁]; ring)
    have hy₂ : HasDerivAt y₂ (-γ₂ * y₂ t + -β₂ * x t) t :=
      ((hasDerivAt_expVolterraIntegral γ₂ hx_cont t).const_mul (-β₂)).congr_deriv (by
        dsimp only [y₂]; ring)
    have hx''_eq : x'' t = y₁ t + y₂ t := by have h0 := heq t; dsimp only [y₁, y₂]; linarith
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [system411Matrix_apply, mulVec, dotProduct, Fin.sum_univ_four] using hx' t
    · refine (hx'' t).congr_deriv ?_
      simp [hx''_eq, system411Matrix_apply, mulVec, dotProduct, Fin.sum_univ_four]
    · refine hy₁.congr_deriv ?_
      simp [system411Matrix_apply, mulVec, dotProduct, Fin.sum_univ_four]; ring
    · refine hy₂.congr_deriv ?_
      simp [system411Matrix_apply, mulVec, dotProduct, Fin.sum_univ_four]; ring
  · rintro ⟨y₁, y₂, hy₁0, hy₂0, hY⟩ t
    have hy₁_deriv : ∀ s : ℝ, HasDerivAt y₁ (-γ₁ * y₁ s + (-β₁ * x s)) s := fun s ↦ by
      refine ((hasDerivAt_pi.1 (hY s)) 2).congr_deriv ?_
      simp [system411Matrix_apply, mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hy₂_deriv : ∀ s : ℝ, HasDerivAt y₂ (-γ₂ * y₂ s + (-β₂ * x s)) s := fun s ↦ by
      refine ((hasDerivAt_pi.1 (hY s)) 3).congr_deriv ?_
      simp [system411Matrix_apply, mulVec, dotProduct, Fin.sum_univ_four]; ring
    have hy₁_eq : y₁ = expVolterraIntegral γ₁ (fun s ↦ -β₁ * x s) :=
      eq_expVolterraIntegral_of_hasDerivAt γ₁ (continuous_const.mul hx_cont) hy₁0 hy₁_deriv
    have hy₂_eq : y₂ = expVolterraIntegral γ₂ (fun s ↦ -β₂ * x s) :=
      eq_expVolterraIntegral_of_hasDerivAt γ₂ (continuous_const.mul hx_cont) hy₂0 hy₂_deriv
    have hx''_eq : x'' t = y₁ t + y₂ t := by
      have h1' := (hx'' t).unique ((hasDerivAt_pi.1 (hY t)) 1)
      simpa [system411Matrix_apply, mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.vecHead, Matrix.vecTail] using h1'
    rw [hx''_eq, hy₁_eq, hy₂_eq, expVolterraIntegral_const_mul, expVolterraIntegral_const_mul]
    ring

/-- Characteristic polynomial of the reduced 4D system for equation (3.11) (Remark 3.4):
`λ⁴ + (γ₁ + γ₂) λ³ + γ₁ γ₂ λ² + (β₁ + β₂) λ + (γ₂ β₁ + γ₁ β₂)`. -/
theorem charpoly_system411Matrix_zero (γ₁ γ₂ β₁ β₂ : ℝ) :
    (system411Matrix 0 0 γ₁ γ₂ (-β₁) (-β₂)).charpoly =
      X ^ 4 + C (γ₁ + γ₂) * X ^ 3 + C (γ₁ * γ₂) * X ^ 2 +
        C (β₁ + β₂) * X + C (γ₂ * β₁ + γ₁ * β₂) := by
  rw [charpoly_system411Matrix]
  simp only [zero_add, mul_zero, add_zero, sub_neg_eq_add, zero_sub, map_add, map_sub,
    RingHom.map_neg, map_mul]
  ring

/-- General Routh–Hurwitz stability criterion for the two-kernel equation (3.11)
(`system411Matrix 0 0 γ₁ γ₂ (-β₁) (-β₂)`). -/
theorem isHurwitzStable_system411Matrix_zero_iff (γ₁ γ₂ β₁ β₂ : ℝ) :
    (system411Matrix 0 0 γ₁ γ₂ (-β₁) (-β₂)).IsHurwitzStable ↔
      0 < γ₁ + γ₂ ∧
      0 < γ₁ * γ₂ ∧
      0 < β₁ + β₂ ∧
      0 < γ₂ * β₁ + γ₁ * β₂ ∧
      β₁ + β₂ < (γ₁ + γ₂) * (γ₁ * γ₂) ∧
      (β₁ + β₂) ^ 2 + (γ₁ + γ₂) ^ 2 * (γ₂ * β₁ + γ₁ * β₂) <
        (γ₁ + γ₂) * (γ₁ * γ₂) * (β₁ + β₂) := by
  rw [isHurwitzStable_system411Matrix_iff]
  simp only [zero_add, mul_zero, add_zero, sub_neg_eq_add, zero_sub]
  constructor <;> intro h <;>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Remark 3.4 (Exact Hurwitz stability zone for `(γ₁, γ₂) = (7, 4)`, eq. 3.11)**:
`(system411Matrix 0 0 7 4 (-β₁) (-β₂)).IsHurwitzStable` holds if and only if
`-1232 / 3 < β₂ < 0` and
`max 0 (-(7 / 4) * β₂) < β₁ < -β₂ - 88 + 11 * Real.sqrt (-3 * β₂ + 64)`. -/
theorem isHurwitzStable_system411Matrix_seven_four_iff (β₁ β₂ : ℝ) :
    (system411Matrix 0 0 7 4 (-β₁) (-β₂)).IsHurwitzStable ↔
      -1232 / 3 < β₂ ∧ β₂ < 0 ∧
        max 0 (-(7 / 4) * β₂) < β₁ ∧ β₁ < -β₂ - 88 + 11 * Real.sqrt (-3 * β₂ + 64) := by
  rw [isHurwitzStable_system411Matrix_zero_iff]
  constructor
  · rintro ⟨_, _, hsum, hconst, hupper_lin, hquad⟩
    have hquad' : (β₁ + β₂ + 88) ^ 2 < 121 * (-3 * β₂ + 64) := by nlinarith
    have hrad_pos : 0 < -3 * β₂ + 64 := by
      have hsq : 0 ≤ (β₁ + β₂ + 88) ^ 2 := sq_nonneg _
      linarith
    have hsqrt_pos : 0 < 11 * Real.sqrt (-3 * β₂ + 64) := by
      have : 0 < Real.sqrt (-3 * β₂ + 64) := Real.sqrt_pos.2 hrad_pos
      linarith
    have hsq_eq : (11 * Real.sqrt (-3 * β₂ + 64)) ^ 2 = 121 * (-3 * β₂ + 64) := by
      calc
        (11 * Real.sqrt (-3 * β₂ + 64)) ^ 2 = 121 * (Real.sqrt (-3 * β₂ + 64)) ^ 2 := by ring
        _ = 121 * (-3 * β₂ + 64) := by rw [Real.sq_sqrt hrad_pos.le]
    have habs :
        -(11 * Real.sqrt (-3 * β₂ + 64)) < β₁ + β₂ + 88 ∧
          β₁ + β₂ + 88 < 11 * Real.sqrt (-3 * β₂ + 64) := by
      have hdiff :
          (β₁ + β₂ + 88 - 11 * Real.sqrt (-3 * β₂ + 64)) *
            (β₁ + β₂ + 88 + 11 * Real.sqrt (-3 * β₂ + 64)) < 0 := by nlinarith [hquad', hsq_eq]
      rcases mul_neg_iff.1 hdiff with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exfalso; linarith
      · exact ⟨by linarith, by linarith⟩
    have hβ₁_upper : β₁ < -β₂ - 88 + 11 * Real.sqrt (-3 * β₂ + 64) := by linarith [habs.2]
    have hβ₂_neg : β₂ < 0 := by
      by_contra hge
      push Not at hge
      have hsqrt_le : Real.sqrt (-3 * β₂ + 64) ≤ 8 :=
        (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
      linarith
    have hβ₁_low : max 0 (-(7 / 4) * β₂) < β₁ := max_lt_iff.2 ⟨by linarith, by linarith⟩
    have hgap : 88 - (3 / 4) * β₂ < 11 * Real.sqrt (-3 * β₂ + 64) := by
      have hlow2 : -(7 / 4) * β₂ < β₁ := (max_lt_iff.1 hβ₁_low).2
      linarith
    have hgap_sq : (88 - (3 / 4) * β₂) ^ 2 < 121 * (-3 * β₂ + 64) := by
      have hgap_nonneg : 0 ≤ 88 - (3 / 4) * β₂ := by linarith
      have hlt : (88 - (3 / 4) * β₂) ^ 2 < (11 * Real.sqrt (-3 * β₂ + 64)) ^ 2 := by nlinarith
      linarith [hsq_eq]
    have hβ₂_lower : -1232 / 3 < β₂ := by
      have hfac : β₂ * ((9 / 16) * β₂ + 231) < 0 := by linarith
      rcases mul_neg_iff.1 hfac with ⟨hpos, _⟩ | ⟨_, hpos⟩
      · exfalso; linarith
      · linarith
    exact ⟨hβ₂_lower, hβ₂_neg, hβ₁_low, hβ₁_upper⟩
  · rintro ⟨hβ₂_lower, hβ₂_neg, hβ₁_low, hβ₁_upper⟩
    obtain ⟨hβ₁_pos, hβ₁_lin⟩ := max_lt_iff.1 hβ₁_low
    have hrad_pos : 0 < -3 * β₂ + 64 := by linarith
    have hsqrt_pos : 0 < 11 * Real.sqrt (-3 * β₂ + 64) := by
      have : 0 < Real.sqrt (-3 * β₂ + 64) := Real.sqrt_pos.2 hrad_pos
      linarith
    have hsq_eq : (11 * Real.sqrt (-3 * β₂ + 64)) ^ 2 = 121 * (-3 * β₂ + 64) := by
      calc
        (11 * Real.sqrt (-3 * β₂ + 64)) ^ 2 = 121 * (Real.sqrt (-3 * β₂ + 64)) ^ 2 := by ring
        _ = 121 * (-3 * β₂ + 64) := by rw [Real.sq_sqrt hrad_pos.le]
    have hsqrt_lt : Real.sqrt (-3 * β₂ + 64) < 36 :=
      (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    have hquad' : (β₁ + β₂ + 88) ^ 2 < 121 * (-3 * β₂ + 64) := by
      have hprod_neg :
          (β₁ + β₂ + 88 - 11 * Real.sqrt (-3 * β₂ + 64)) *
            (β₁ + β₂ + 88 + 11 * Real.sqrt (-3 * β₂ + 64)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith [hsq_eq]
    refine ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by nlinarith⟩

/-- **Remark 3.4 (Concrete two-kernel stabilization witness, eq. 3.11)**:
For `γ₁ = 7`, `γ₂ = 4`, `β₁ = 50`, and `β₂ = -28`, the reduced 4D matrix
`system411Matrix 0 0 7 4 (-50) 28` is Hurwitz stable. -/
theorem isHurwitzStable_system411Matrix_remark34_example :
    (system411Matrix 0 0 7 4 (-50) 28).IsHurwitzStable := by
  have h28 : (28 : ℝ) = -(-28) := by norm_num
  rw [h28, isHurwitzStable_system411Matrix_zero_iff]
  norm_num

/-- Global exponential stability of the concrete two-kernel witness
`(γ₁, γ₂, β₁, β₂) = (7, 4, 50, -28)` in Remark 3.4. -/
theorem isGloballyExpStable_system411Matrix_remark34_example :
    IsGloballyExpStable (system411Matrix 0 0 7 4 (-50) 28) :=
  isGloballyExpStable_of_isHurwitzStable isHurwitzStable_system411Matrix_remark34_example

end Papers.arxiv_2607_18251
