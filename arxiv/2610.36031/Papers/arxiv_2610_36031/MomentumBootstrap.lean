module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2610_36031.CircleCurrentAndDispersion
public import Papers.arxiv_2610_36031.MomentRecursion

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Momentum Bootstrap Recursion, Even Window Isomorphism, and Integrated Dispersion

Higher-order eigenstate smoothness, canonical vs. kinetic commutator insensitivity, repaired
mode anticommutator expectation, iterated kinetic momentum recursion and observable determination
from `(t_n, ⟨p̃⟩)`, `(k + 1)`-dimensional even recurrence isomorphism, and integrated inverse
Hellmann–Feynman dispersion under standard Lean axioms.

## Main declarations

* `CircleSchrodinger.IsCircleEigenstate.contDiff_add_two`,
  `CircleSchrodinger.trigCosPotential_contDiff_eigenstate`
* `CircleSchrodinger.canonicalMomentum`,
  `CircleSchrodinger.mul_comm_canonicalMomentum_eq_mul_comm_kinMomentum`,
  `CircleSchrodinger.coord_comm_canonicalMomentum_eq_coord_comm_kinMomentum`
* `CircleSchrodinger.expectation_kinMomentum_anticomm_exp_eq_zero`
* `CircleSchrodinger.kinMomentumIter`, `CircleSchrodinger.kinMomentumIter_exp_mul`,
  `CircleSchrodinger.expectation_exp_mul_kinMomentumIter_add_two`,
  `CircleSchrodinger.expectation_exp_mul_kinMomentumIter_eq_of_moments_eq`
* `CircleSchrodinger.IsTrigRecurrenceSol.comp_neg`, `CircleSchrodinger.evenTrigRecurrenceEquiv`,
  `CircleSchrodinger.holonomy_sub_eq_integral_inv_current`

## Source correspondence & errata (`arXiv:2610.36031v1`, `qmc_draft_v1.tex`)

- Lines 107, 110, 118, 216, 318; Eqs. `(135)` `\label{eq:prob_cons}` and `(202)`
  `\label{hellfeyn-1}`.
- **Eq. `(135)` erratum**: `⟨[\hat{H}, e^{\mathrm{i} n \theta}]⟩ = 0` yields the plus-sign
  anticommutator `⟨n \tilde{p} e^{\mathrm{i} n \theta} + n e^{\mathrm{i} n \theta} \tilde{p}⟩ = 0`
  (`expectation_kinMomentum_anticomm_exp_eq_zero`).
-/

public section

open Complex MeasureTheory Set
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2610_36031
namespace CircleSchrodinger

/-! ### 1. Higher-Order Smoothness of Circle Eigenstates -/

/-- Higher-order regularity: if `V` is `C^r`, every circle eigenstate `ψ` is `C^{r + 2}`. -/
theorem IsCircleEigenstate.contDiff_add_two {V : ℝ → ℝ} {a E : ℝ} {ψ : ℝ → ℂ} {r : ℕ}
    (hψ : IsCircleEigenstate V a E ψ) (hV : ContDiff ℝ r V) : ContDiff ℝ (r + 2) ψ := by
  induction r with
  | zero => simpa using hψ.contDiff_two hV.continuous
  | succ r ih =>
    have hr2 : (r : ℕ∞ω) + 2 = ((r + 1 : ℕ) : ℕ∞ω) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]; rfl
    have hr3 : ((r + 1 : ℕ) : ℕ∞ω) + 2 = ((r : ℕ∞ω) + 2) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_right_comm]
    have hψ1 := hr2 ▸ ih (hV.of_le (by exact_mod_cast Nat.le_succ r))
    have hVc : ContDiff ℝ (r + 1 : ℕ) (fun θ : ℝ ↦ (V θ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hV
    have hddψ : ContDiff ℝ (r + 1 : ℕ) (deriv (deriv ψ)) := by
      rw [funext hψ.deriv_deriv_eq]
      exact (contDiff_const.mul (contDiff_succ_iff_deriv.mp hψ1).2.2).add
        (((contDiff_const.add (contDiff_const.mul hVc)).sub contDiff_const).mul
          (hψ1.of_le le_self_add))
    have hdψ : ContDiff ℝ ((r : ℕ∞ω) + 2) (deriv ψ) :=
      hr2.symm ▸ contDiff_succ_iff_deriv.mpr ⟨hψ.2.2.1, (by simp), hddψ⟩
    exact hr3.symm ▸ contDiff_succ_iff_deriv.mpr ⟨hψ.2.1, (by simp), hdψ⟩

/-- Every circle eigenstate of `trigCosPotential c` is `C^m` for all finite orders `m : ℕ`. -/
theorem trigCosPotential_contDiff_eigenstate {k : ℕ} (c : Fin k → ℝ) {a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ) (m : ℕ) : ContDiff ℝ m ψ :=
  (hψ.contDiff_add_two (contDiff_trigCosPotential c m)).of_le le_self_add

/-! ### 2. Canonical vs. Kinetic Momentum Commutator Insensitivity -/

/-- Canonical momentum operator `p ψ = -i ∂_θ ψ`, defined as `kinMomentum 0 ψ`. -/
noncomputable def canonicalMomentum (ψ : ℝ → ℂ) (θ : ℝ) : ℂ := kinMomentum 0 ψ θ

/-- Definitional characterization of `CircleSchrodinger.canonicalMomentum`. -/
theorem canonicalMomentum_def : canonicalMomentum = kinMomentum 0 := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.canonicalMomentum`. -/
@[simp, grind =]
theorem canonicalMomentum_apply (ψ : ℝ → ℂ) (θ : ℝ) :
    canonicalMomentum ψ θ = kinMomentum 0 ψ θ := by rfl

/-- Explicit differential formula `canonicalMomentum ψ θ = -i * deriv ψ θ`. -/
theorem canonicalMomentum_eq (ψ : ℝ → ℂ) (θ : ℝ) :
    canonicalMomentum ψ θ = -Complex.I * deriv ψ θ := by
  rw [canonicalMomentum_apply, kinMomentum_eq]; simp

/-- Holonomy insensitivity `[f(θ), p] ψ = [f(θ), p̃] ψ = i f'(θ) ψ(θ)` independent of `a`. -/
theorem mul_comm_canonicalMomentum_eq_mul_comm_kinMomentum (a : ℝ) {f ψ : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hψ : DifferentiableAt ℝ ψ θ) :
    (f θ * canonicalMomentum ψ θ - canonicalMomentum (fun t : ℝ ↦ f t * ψ t) θ =
        f θ * kinMomentum a ψ θ - kinMomentum a (fun t : ℝ ↦ f t * ψ t) θ) ∧
      (f θ * kinMomentum a ψ θ - kinMomentum a (fun t : ℝ ↦ f t * ψ t) θ =
        Complex.I * deriv f θ * ψ θ) := by
  have hd := (hf.hasDerivAt.fun_mul hψ.hasDerivAt).deriv
  have hkin : ∀ b : ℝ, f θ * kinMomentum b ψ θ - kinMomentum b (fun t : ℝ ↦ f t * ψ t) θ =
      Complex.I * deriv f θ * ψ θ := fun b ↦ by rw [kinMomentum_eq, kinMomentum_eq, hd]; ring
  exact ⟨by rw [canonicalMomentum_apply, canonicalMomentum_apply, hkin 0, hkin a], hkin a⟩

/-- Coordinate-momentum commutator insensitivity `[θ, p] ψ = [θ, p̃] ψ = i ψ` on `ℝ`. -/
theorem coord_comm_canonicalMomentum_eq_coord_comm_kinMomentum (a : ℝ) {ψ : ℝ → ℂ} {θ : ℝ}
    (hψ : DifferentiableAt ℝ ψ θ) :
    ((θ : ℂ) * canonicalMomentum ψ θ - canonicalMomentum (fun t : ℝ ↦ (t : ℂ) * ψ t) θ =
        (θ : ℂ) * kinMomentum a ψ θ - kinMomentum a (fun t : ℝ ↦ (t : ℂ) * ψ t) θ) ∧
      ((θ : ℂ) * kinMomentum a ψ θ - kinMomentum a (fun t : ℝ ↦ (t : ℂ) * ψ t) θ =
        Complex.I * ψ θ) := by
  have hf : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ :=
    (hasDerivAt_id θ).ofReal_comp.congr_deriv (by simp)
  have hcomm := mul_comm_canonicalMomentum_eq_mul_comm_kinMomentum a hf.differentiableAt hψ
  exact ⟨hcomm.1, by rw [hcomm.2, hf.deriv, mul_one]⟩

/-! ### 3. Repaired Mode Anticommutator Expectation -/

private lemma hasDerivAt_exp_I_mul (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ)))
      (Complex.I * c * Complex.exp (Complex.I * c * (θ : ℂ))) θ :=
  (((hasDerivAt_id θ).ofReal_comp.const_mul (Complex.I * c)).congr_deriv
    (mul_one _)).cexp.congr_deriv (mul_comm _ _)

private lemma contDiff_exp_I_mul (c : ℂ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ ↦ Complex.exp (Complex.I * c * (t : ℂ))) :=
  Complex.contDiff_exp.comp (ContDiff.mul contDiff_const Complex.ofRealCLM.contDiff)

private lemma periodic_exp_I_mul_int (n : ℤ) :
    Function.Periodic (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) (2 * Real.pi) :=
  fun θ ↦ by
    have h : Complex.I * (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) * (θ : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    dsimp only; rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Stationary mode anticommutator expectation `⟨n p̃ e^{i n θ} + n e^{i n θ} p̃⟩ = 0` for any
circle eigenstate `ψ` of a continuous potential `V`. -/
theorem expectation_kinMomentum_anticomm_exp_eq_zero {V : ℝ → ℝ} (hV : Continuous V)
    {a E : ℝ} {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate V a E ψ) (n : ℤ) :
    (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
        ((n : ℂ) * kinMomentum a
            (fun t : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ +
          (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ)) = 0 := by
  let O : (ℝ → ℂ) → (ℝ → ℂ) := fun φ θ ↦ Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * φ θ
  have hcz := expectation_commutator_eq_zero hV hψ O ((periodic_exp_I_mul_int n).mul hψ.1)
    ((contDiff_exp_I_mul (n : ℂ) 2).mul (hψ.contDiff_two hV)) (by ext θ; dsimp only [O]; ring)
  rw [← mul_zero (2 : ℂ), ← hcz, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm := schrodingerOp_comm_exp V a n (Filter.Eventually.of_forall hψ.2.1) (hψ.2.2.1 θ)
  dsimp only [O]; rw [hcm.1.trans hcm.2.symm]; ring

/-! ### 4. Higher-Power Kinetic Momentum Recursion & Complete Observable Determination -/

/-- `m`-fold iterated gauge-covariant kinetic momentum operator `p̃^m`. -/
noncomputable def kinMomentumIter (a : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, ψ => ψ
  | m + 1, ψ => kinMomentum a (kinMomentumIter a m ψ)

/-- Structural recursion equation for `CircleSchrodinger.kinMomentumIter`. -/
theorem kinMomentumIter_def (a : ℝ) (m : ℕ) (ψ : ℝ → ℂ) :
    kinMomentumIter a m ψ = match m with
      | 0 => ψ | r + 1 => kinMomentum a (kinMomentumIter a r ψ) := by cases m <;> rfl

/-- Zeroth iterate `kinMomentumIter a 0 ψ = ψ`. -/
@[simp, grind =]
theorem kinMomentumIter_zero (a : ℝ) (ψ : ℝ → ℂ) : kinMomentumIter a 0 ψ = ψ := by rfl

/-- Successor iterate `kinMomentumIter a (m + 1) ψ = kinMomentum a (kinMomentumIter a m ψ)`. -/
@[simp, grind =]
theorem kinMomentumIter_succ (a : ℝ) (m : ℕ) (ψ : ℝ → ℂ) :
    kinMomentumIter a (m + 1) ψ = kinMomentum a (kinMomentumIter a m ψ) := by rfl

/-- First iterate `kinMomentumIter a 1 ψ = kinMomentum a ψ`. -/
theorem kinMomentumIter_one (a : ℝ) (ψ : ℝ → ℂ) :
    kinMomentumIter a 1 ψ = kinMomentum a ψ := by rfl

/-- Addition law `p̃^{m + r} ψ = p̃^m (p̃^r ψ)` for iterated kinetic momentum. -/
theorem kinMomentumIter_add (a : ℝ) (m r : ℕ) (ψ : ℝ → ℂ) :
    kinMomentumIter a (m + r) ψ = kinMomentumIter a m (kinMomentumIter a r ψ) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

/-- Iterated kinetic momentum preserves `2π`-periodicity for all orders `m : ℕ`. -/
theorem periodic_kinMomentumIter (a : ℝ) (m : ℕ) {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ (2 * Real.pi)) :
    Function.Periodic (kinMomentumIter a m ψ) (2 * Real.pi) := by
  induction m with
  | zero => exact hper
  | succ m ih =>
    intro θ; simp only [kinMomentumIter_succ, kinMomentum_eq,
      ← deriv_comp_add_const _ (2 * Real.pi) θ, funext ih, ih θ]

/-- Smoothness preservation: if `ψ` is `C^{m + r}`, then `kinMomentumIter a m ψ` is `C^r`. -/
theorem contDiff_kinMomentumIter (a : ℝ) (m r : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ (m + r) ψ) : ContDiff ℝ r (kinMomentumIter a m ψ) := by
  induction m generalizing r with
  | zero => simpa using hψ
  | succ m ih =>
    have hmr : ((m + 1 : ℕ) : ℕ∞ω) + (r : ℕ∞ω) = (m : ℕ∞ω) + ((r + 1 : ℕ) : ℕ∞ω) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 (r : ℕ∞ω)]
    have h1 := ih (r + 1) (hmr ▸ hψ)
    rw [Nat.cast_add, Nat.cast_one] at h1
    rw [kinMomentumIter_succ, funext (kinMomentum_eq a _)]
    exact (contDiff_const.mul (contDiff_succ_iff_deriv.mp h1).2.2).add
      (contDiff_const.mul (h1.of_le le_self_add))

private lemma differentiable_kinMomentumIter (a : ℝ) (m : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ (m + 1 : ℕ) ψ) : Differentiable ℝ (kinMomentumIter a m ψ) :=
  (contDiff_kinMomentumIter a m 1 (by
    rw [← Nat.cast_add]; exact hψ)).differentiable one_ne_zero

private lemma kinMomentum_finset_sum {ι : Type*} (a : ℝ) (s : Finset ι) (f : ι → ℝ → ℂ)
    {θ : ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ) :
    kinMomentum a (fun t : ℝ ↦ ∑ i ∈ s, f i t) θ = ∑ i ∈ s, kinMomentum a (f i) θ := by
  rw [kinMomentum_eq, (HasDerivAt.fun_sum fun i hi ↦ (hf i hi).hasDerivAt).deriv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (kinMomentum_eq a (f i) θ).symm

private lemma kinMomentum_exp_mul (a : ℝ) (d : ℤ) {ψ : ℝ → ℂ} {θ : ℝ}
    (h1 : DifferentiableAt ℝ ψ θ) :
    kinMomentum a (fun t : ℝ ↦ Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * ψ t) θ =
      Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) * (kinMomentum a ψ θ + (d : ℂ) * ψ θ) := by
  have hd := ((hasDerivAt_exp_I_mul (d : ℂ) θ).fun_mul h1.hasDerivAt).deriv
  rw [kinMomentum_eq, kinMomentum_eq, hd]; ring_nf; simp only [Complex.I_sq]; ring

/-- Exponential shift binomial expansion for `p̃^m`:
`p̃^m (e^{i d θ} ψ)(θ) = e^{i d θ} ∑_{j = 0}^m C(m, j) d^{m - j} (p̃^j ψ)(θ)`. -/
theorem kinMomentumIter_exp_mul (a : ℝ) (d : ℤ) (m : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ m ψ) (θ : ℝ) :
    kinMomentumIter a m (fun t : ℝ ↦ Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * ψ t) θ =
      Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) * ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℂ) * (d : ℂ) ^ (m - j) * kinMomentumIter a j ψ θ := by
  induction m generalizing θ with
  | zero => simp
  | succ m ih =>
    have hfun : kinMomentumIter a m
        (fun t : ℝ ↦ Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * ψ t) =
        fun t : ℝ ↦ ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j : ℂ) * (d : ℂ) ^ (m - j)) *
          (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * kinMomentumIter a j ψ t) := by
      ext t; rw [ih (hψ.of_le (by exact_mod_cast Nat.le_succ m)) t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hkj : ∀ j ∈ Finset.range (m + 1), DifferentiableAt ℝ (kinMomentumIter a j ψ) θ :=
      fun j hj ↦ differentiable_kinMomentumIter a j
        (hψ.of_le (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj))) θ
    have hexp_d := (hasDerivAt_exp_I_mul (d : ℂ) θ).differentiableAt
    rw [kinMomentumIter_succ, hfun, kinMomentum_finset_sum a (Finset.range (m + 1)) _
      (fun j hj ↦ ((hexp_d.fun_mul (hkj j hj)).const_mul _))]
    let F : ℕ → ℂ := fun j ↦ (d : ℂ) ^ (m + 1 - j) * kinMomentumIter a j ψ θ
    have hterm : ∀ j ∈ Finset.range (m + 1),
        kinMomentum a (fun t : ℝ ↦ ((Nat.choose m j : ℂ) * (d : ℂ) ^ (m - j)) *
          (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) * kinMomentumIter a j ψ t)) θ =
        Complex.exp (Complex.I * (d : ℂ) * (θ : ℂ)) *
          ((Nat.choose m j : ℂ) * F (j + 1) + (Nat.choose m j : ℂ) * F j) := fun j hj ↦ by
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [kinMomentum_const_mul a _ (hexp_d.fun_mul (hkj j hj)),
        kinMomentum_exp_mul a d (hkj j hj)]
      dsimp only [F]
      rw [Nat.succ_sub_succ_eq_sub m j, Nat.succ_sub hj_le, pow_succ, kinMomentumIter_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun j _ ↦ mul_assoc ((Nat.choose (m + 1) j : ℂ)) _ _ :
        ∀ j ∈ Finset.range (m + 1 + 1),
          (Nat.choose (m + 1) j : ℂ) * (d : ℂ) ^ (m + 1 - j) * kinMomentumIter a j ψ θ =
            (Nat.choose (m + 1) j : ℂ) * F j)]
    congr 1
    rw [Finset.sum_range_succ (fun j ↦ (Nat.choose m j : ℂ) * F (j + 1)) m,
      Finset.sum_range_succ' (fun j ↦ (Nat.choose m j : ℂ) * F j) m,
      Finset.sum_range_succ (fun j ↦ (Nat.choose (m + 1) j : ℂ) * F j) (m + 1),
      Finset.sum_range_succ' (fun j ↦ (Nat.choose (m + 1) j : ℂ) * F j) m,
      show (∑ j ∈ Finset.range m, (Nat.choose (m + 1) (j + 1) : ℂ) * F (j + 1)) =
          (∑ j ∈ Finset.range m, (Nat.choose m j : ℂ) * F (j + 1)) +
          ∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℂ) * F (j + 1) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_succ_succ m j, Nat.cast_add]; ring]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul]; ring

private lemma kinMomentumIter_linear_comb {ι : Type*} (a : ℝ) (c₀ : ℂ) (s : Finset ι)
    (w : ι → ℂ) (f₀ : ℝ → ℂ) (f g : ι → ℝ → ℂ) (m : ℕ) (hf₀ : ContDiff ℝ m f₀)
    (hf : ∀ i ∈ s, ContDiff ℝ m (f i)) (hg : ∀ i ∈ s, ContDiff ℝ m (g i)) :
    kinMomentumIter a m (fun t : ℝ ↦ c₀ * f₀ t - ∑ i ∈ s, w i * (f i t + g i t)) =
      fun t : ℝ ↦ c₀ * kinMomentumIter a m f₀ t -
        ∑ i ∈ s, w i * (kinMomentumIter a m (f i) t + kinMomentumIter a m (g i) t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext θ
    have hle : (m : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ m
    rw [kinMomentumIter_succ, ih (hf₀.of_le hle) (fun i hi ↦ (hf i hi).of_le hle)
      (fun i hi ↦ (hg i hi).of_le hle)]
    have hd := (((differentiable_kinMomentumIter a m hf₀ θ).hasDerivAt.const_mul c₀).fun_sub
      (HasDerivAt.fun_sum fun i hi ↦ (((differentiable_kinMomentumIter a m (hf i hi) θ).hasDerivAt
        |>.fun_add (differentiable_kinMomentumIter a m (hg i hi) θ).hasDerivAt)).const_mul
        (w i))).deriv
    rw [kinMomentum_eq, hd, kinMomentumIter_succ a m f₀,
      kinMomentum_eq a (kinMomentumIter a m f₀) θ]
    have hsum_eq : -Complex.I * (∑ i ∈ s, w i * (deriv (kinMomentumIter a m (f i)) θ +
          deriv (kinMomentumIter a m (g i)) θ)) +
        (a : ℂ) * (∑ i ∈ s, w i * (kinMomentumIter a m (f i) θ + kinMomentumIter a m (g i) θ)) =
        ∑ i ∈ s, w i *
          (kinMomentumIter a (m + 1) (f i) θ + kinMomentumIter a (m + 1) (g i) θ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [kinMomentumIter_succ, kinMomentum_eq]; ring
    linear_combination -hsum_eq

private lemma intervalIntegrable_finset_sum_fn {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume (-Real.pi) Real.pi) :
    IntervalIntegrable (fun θ : ℝ ↦ ∑ i ∈ s, f i θ) volume (-Real.pi) Real.pi ∧
      (∫ θ in -Real.pi..Real.pi, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in -Real.pi..Real.pi, f i θ := by
  have hfn : (fun θ : ℝ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, f i := by ext; simp
  exact ⟨hfn ▸ IntervalIntegrable.sum s hf, hfn ▸ intervalIntegral.integral_finsetSum hf⟩

/-- Two-step momentum reduction identity expressing `⟨e^{i n θ} p̃^{m + 2}⟩` in terms of
`⟨e^{i n' θ} p̃^j⟩` with `j ≤ m` for any circle eigenstate of `trigCosPotential c`. -/
theorem expectation_exp_mul_kinMomentumIter_add_two {k : ℕ} (c : Fin k → ℝ) {a E : ℝ}
    {ψ : ℝ → ℂ} (hψ : IsCircleEigenstate (trigCosPotential c) a E ψ) (m : ℕ) (n : ℤ) :
    (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentumIter a (m + 2) ψ θ) =
      2 * (E : ℂ) * (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentumIter a m ψ θ) -
      ∑ s : Fin k, 2 * (c s : ℂ) * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℂ) *
        ((((s : ℕ) + 1 : ℂ) ^ (m - j)) * (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
            Complex.exp (Complex.I * ((n + ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            kinMomentumIter a j ψ θ) +
         ((-(((s : ℕ) + 1 : ℂ))) ^ (m - j)) * (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
            Complex.exp (Complex.I * ((n - ((s : ℕ) + 1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            kinMomentumIter a j ψ θ)) := by
  have hψ_cm : ContDiff ℝ m ψ := trigCosPotential_contDiff_eigenstate c hψ m
  let eMode : ℤ → ℝ → ℂ := fun d t ↦ Complex.exp (Complex.I * (d : ℂ) * (t : ℂ))
  let sZ : Fin k → ℤ := fun s ↦ ((s : ℕ) + 1 : ℤ)
  have hp2_fn : kinMomentumIter a 2 ψ = fun t : ℝ ↦ (2 * (E : ℂ)) * ψ t -
      ∑ s : Fin k, (2 * (c s : ℂ)) * (eMode (sZ s) t * ψ t + eMode (-sZ s) t * ψ t) := by
    ext t
    have h1 := schrodingerOp_eq_half_kinMomentum_sq (trigCosPotential c) a (hψ.2.1 t) (hψ.2.2.1 t)
    have hp2 : kinMomentumIter a 2 ψ t = 2 * ((E : ℂ) - (trigCosPotential c t : ℂ)) * ψ t := by
      change kinMomentum a (kinMomentum a ψ) t = _; linear_combination 2 * hψ.2.2.2 t - 2 * h1
    rw [hp2, trigCosPotential_apply, Complex.ofReal_sum, mul_sub, sub_mul, Finset.mul_sum,
      Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      show (2 : ℂ) * ((2 : ℂ) * (c s : ℂ) * Complex.cos _) * ψ t =
        (c s : ℂ) * (2 * Complex.cos _) * (2 * ψ t) by ring, Complex.two_cos]
    dsimp only [eMode, sZ]; push_cast
    rw [show (((s : ℕ) + 1 : ℂ) * (t : ℂ)) * Complex.I =
        Complex.I * ((s : ℕ) + 1 : ℂ) * (t : ℂ) by ring,
      show -(((s : ℕ) + 1 : ℂ) * (t : ℂ)) * Complex.I =
        Complex.I * (-((s : ℕ) + 1 : ℂ)) * (t : ℂ) by ring]; ring
  have hmc (d : ℤ) : ContDiff ℝ m (fun t : ℝ ↦ eMode d t * ψ t) :=
    (contDiff_exp_I_mul (d : ℂ) m).mul hψ_cm
  let obsFn : ℤ → ℕ → ℝ → ℂ := fun d j θ ↦
    starRingEnd ℂ (ψ θ) * eMode d θ * kinMomentumIter a j ψ θ
  let termFn : Fin k → ℕ → ℝ → ℂ := fun s j θ ↦
    (Nat.choose m j : ℂ) * ((((s : ℕ) + 1 : ℂ) ^ (m - j)) * obsFn (n + sZ s) j θ +
      ((-(((s : ℕ) + 1 : ℂ))) ^ (m - j)) * obsFn (n - sZ s) j θ)
  have hpt : obsFn n (m + 2) = fun θ : ℝ ↦ 2 * (E : ℂ) * obsFn n m θ -
      ∑ s : Fin k, 2 * (c s : ℂ) * ∑ j ∈ Finset.range (m + 1), termFn s j θ := by
    ext θ; dsimp only [obsFn]
    have hiter := congrFun (kinMomentumIter_linear_comb a (2 * (E : ℂ)) Finset.univ
      (fun s ↦ 2 * (c s : ℂ)) ψ (fun s t ↦ eMode (sZ s) t * ψ t)
      (fun s t ↦ eMode (-sZ s) t * ψ t) m hψ_cm (fun _ _ ↦ hmc _) (fun _ _ ↦ hmc _)) θ
    rw [kinMomentumIter_add a m 2 ψ, hp2_fn, hiter, mul_sub,
      show starRingEnd ℂ (ψ θ) * eMode n θ * (2 * (E : ℂ) * kinMomentumIter a m ψ θ) =
        2 * (E : ℂ) * (starRingEnd ℂ (ψ θ) * eMode n θ * kinMomentumIter a m ψ θ) by ring,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hexp (d : ℤ) : eMode n θ * eMode d θ = eMode (n + d) θ := by
      dsimp only [eMode]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hc1 : (sZ s : ℂ) = ((s : ℕ) + 1 : ℂ) := by dsimp [sZ]; push_cast; ring
    have hk1 := kinMomentumIter_exp_mul a (sZ s) m hψ_cm θ
    have hk2 := kinMomentumIter_exp_mul a (-sZ s) m hψ_cm θ
    dsimp only [eMode] at hk1 hk2 ⊢; rw [hk1, hk2]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [termFn, obsFn, eMode] at hexp ⊢
    rw [sub_eq_add_neg n (sZ s), ← hexp (sZ s), ← hexp (-sZ s), Int.cast_neg, hc1]; ring
  have hi_obs (d : ℤ) {j : ℕ} (hj : j ≤ m) :
      IntervalIntegrable (obsFn d j) volume (-Real.pi) Real.pi :=
    (((Complex.continuous_conj.comp hψ_cm.continuous).mul
      (contDiff_exp_I_mul (d : ℂ) 0).continuous).mul
      (contDiff_kinMomentumIter a j 0
        (by simpa using hψ_cm.of_le (by exact_mod_cast hj))).continuous).intervalIntegrable _ _
  have hi_in (s : Fin k) := intervalIntegrable_finset_sum_fn (Finset.range (m + 1)) (termFn s)
    fun j hj ↦ (((hi_obs _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _).add
      ((hi_obs _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _)).const_mul _
  have hi_out := intervalIntegrable_finset_sum_fn Finset.univ
    (fun s θ ↦ 2 * (c s : ℂ) * ∑ j ∈ Finset.range (m + 1), termFn s j θ)
    (fun s _ ↦ (hi_in s).1.const_mul _)
  change (∫ θ in -Real.pi..Real.pi, obsFn n (m + 2) θ) = _
  rw [hpt, intervalIntegral.integral_sub ((hi_obs n le_rfl).const_mul _) hi_out.1,
    intervalIntegral.integral_const_mul, hi_out.2]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, (hi_in s).2]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only [termFn]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hi_obs _ hj_le).const_mul _) ((hi_obs _ hj_le).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Complete bootstrap observable determination: two eigenstates of `trigCosPotential c` at
energy `E` sharing all Fourier moments `t_r` and `⟨p̃⟩` agree on all `⟨e^{i n θ} p̃^m⟩`. -/
theorem expectation_exp_mul_kinMomentumIter_eq_of_moments_eq {k : ℕ} (c : Fin k → ℝ)
    {a₁ a₂ E : ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (hψ₁ : IsCircleEigenstate (trigCosPotential c) a₁ E ψ₁)
    (hψ₂ : IsCircleEigenstate (trigCosPotential c) a₂ E ψ₂)
    (ht : ∀ r : ℤ, fourierMoment ψ₁ r = fourierMoment ψ₂ r)
    (hp : (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ₁ θ) * kinMomentum a₁ ψ₁ θ) =
      ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ₂ θ) * kinMomentum a₂ ψ₂ θ)
    (m : ℕ) (n : ℤ) :
    (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ₁ θ) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentumIter a₁ m ψ₁ θ) =
      ∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ₂ θ) *
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentumIter a₂ m ψ₂ θ := by
  induction m using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    match m with
    | 0 =>
      have hm0 (a : ℝ) (ψ : ℝ → ℂ) : (∫ θ in -Real.pi..Real.pi, starRingEnd ℂ (ψ θ) *
          Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) * kinMomentumIter a 0 ψ θ) =
          fourierMoment ψ n := by
        rw [fourierMoment_apply]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [kinMomentumIter_zero, probDensity_apply, Complex.normSq_eq_conj_mul_self]; ring
      rw [hm0 a₁ ψ₁, hm0 a₂ ψ₂, ht n]
    | 1 =>
      simp only [kinMomentumIter_one]
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa using hp
      · have h1 := two_mul_expectation_exp_mul_kinMomentum (continuous_trigCosPotential c) hψ₁ n
        have h2 := two_mul_expectation_exp_mul_kinMomentum (continuous_trigCosPotential c) hψ₂ n
        rw [ht n] at h1
        exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hn0))
          (h1.trans h2.symm)
    | m₀ + 2 =>
      rw [expectation_exp_mul_kinMomentumIter_add_two c hψ₁ m₀ n,
        expectation_exp_mul_kinMomentumIter_add_two c hψ₂ m₀ n, ih m₀ (by omega) n]
      congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m₀ + 2 := by have := Finset.mem_range.mp hj; omega
      rw [ih j hj_lt (n + ((s : ℕ) + 1 : ℤ)), ih j hj_lt (n - ((s : ℕ) + 1 : ℤ))]

/-! ### 5. `(k + 1)`-Dimensional Linear Isomorphism for Even Recurrence Solutions -/

/-- Index reflection invariance `m ↦ -m` of the `(2k + 1)`-term moment recurrence. -/
theorem IsTrigRecurrenceSol.comp_neg {k : ℕ} {c : Fin k → ℝ} {E : ℝ} {u : ℤ → ℂ}
    (hu : IsTrigRecurrenceSol c E u) : IsTrigRecurrenceSol c E (fun m : ℤ ↦ u (-m)) := by
  rw [isTrigRecurrenceSol_iff] at hu ⊢; intro n
  have hneg := hu (-n)
  rw [show (∑ s : Fin k, (c s : ℂ) *
      ((2 * ((-n : ℤ) : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (-n + ((s : ℕ) + 1 : ℤ)) +
       (2 * ((-n : ℤ) : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (-n - ((s : ℕ) + 1 : ℤ)))) =
      -(∑ s : Fin k, (c s : ℂ) *
        ((2 * (n : ℂ) + ((s : ℕ) + 1 : ℂ)) * u (-(n + ((s : ℕ) + 1 : ℤ))) +
         (2 * (n : ℂ) - ((s : ℕ) + 1 : ℂ)) * u (-(n - ((s : ℕ) + 1 : ℤ))))) by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show -n + ((s : ℕ) + 1 : ℤ) = -(n - ((s : ℕ) + 1 : ℤ)) by omega,
      show -n - ((s : ℕ) + 1 : ℤ) = -(n + ((s : ℕ) + 1 : ℤ)) by omega, Int.cast_neg]; ring,
    Int.cast_neg] at hneg
  linear_combination -hneg

private noncomputable def symWindowSol {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ)
    (w : Fin (k + 1) → ℂ) : trigRecurrenceSubmodule c E :=
  (trigRecurrenceEquiv hk c hc E).symm
    (fun j ↦ w ⟨((j : ℤ) - ((k - 1 : ℕ) : ℤ)).natAbs, by omega⟩)

private lemma symWindowSol_win {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ) (w : Fin (k + 1) → ℂ)
    (m : ℤ) (hm1 : -((k - 1 : ℕ) : ℤ) ≤ m) (hm2 : m ≤ (k : ℤ)) :
    (symWindowSol hk c hc E w).1 m = w ⟨m.natAbs, by omega⟩ := by
  let j : Fin (2 * k) := ⟨(m + ((k - 1 : ℕ) : ℤ)).toNat, by omega⟩
  have hj_eq : (j : ℤ) - ((k - 1 : ℕ) : ℤ) = m := by dsimp [j]; omega
  have happ := congrFun ((trigRecurrenceEquiv hk c hc E).apply_symm_apply
    (fun i : Fin (2 * k) ↦ w ⟨((i : ℤ) - ((k - 1 : ℕ) : ℤ)).natAbs, by omega⟩)) j
  rw [trigRecurrenceEquiv_apply] at happ
  exact (congrArg (symWindowSol hk c hc E w).1 hj_eq.symm).trans
    (happ.trans (congrArg w (Fin.ext (by simp [hj_eq]))))

private noncomputable def evenInitExtend {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ)
    (w : Fin (k + 1) → ℂ) : evenTrigRecurrenceSubmodule c E :=
  ⟨(symWindowSol hk c hc E w).1, by
    let u := symWindowSol hk c hc E w
    refine (mem_evenTrigRecurrenceSubmodule c E u.1).mpr
      ⟨(mem_trigRecurrenceSubmodule c E u.1).mp u.2, ?_⟩
    have hrec0 := ((isTrigRecurrenceSol_iff c E u.1).mp
      ((mem_trigRecurrenceSubmodule c E u.1).mp u.2)) 0
    set s₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀),
      Finset.sum_eq_zero fun s hs ↦ by
        have hs_lt : (s : ℕ) < k - 1 := by
          have : (s : ℕ) ≠ k - 1 := fun h ↦ Finset.ne_of_mem_erase hs (Fin.ext (by simp [s₀, h]))
          omega
        have heq : u.1 (-((s : ℕ) + 1 : ℤ)) = u.1 ((s : ℕ) + 1 : ℤ) :=
          (symWindowSol_win hk c hc E w _ (by omega) (by omega)).trans
            ((congrArg w (Fin.ext (Int.natAbs_neg ((s : ℕ) + 1 : ℤ)))).trans
              (symWindowSol_win hk c hc E w _ (by omega) (by omega)).symm)
        rw [zero_add, zero_sub, heq, Int.cast_zero]; ring] at hrec0
    have hs₀_nat : (s₀ : ℕ) + 1 = k := by simp [s₀]; omega
    rw [add_zero, Int.cast_zero, zero_add, zero_sub,
      (by exact_mod_cast hs₀_nat : ((s₀ : ℕ) : ℤ) + 1 = (k : ℤ)),
      (by exact_mod_cast hs₀_nat : ((s₀ : ℕ) : ℂ) + 1 = (k : ℂ))] at hrec0
    have hk_sym : u.1 (-(k : ℤ)) = u.1 (k : ℤ) := (sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -hrec0 : ((c s₀ : ℂ) * (k : ℂ)) * (u.1 (k : ℤ) - u.1 (-(k : ℤ))) =
        0)).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc)
          (Nat.cast_ne_zero.mpr (by omega))))).symm
    let uNeg : trigRecurrenceSubmodule c E := ⟨fun m : ℤ ↦ u.1 (-m),
      (mem_trigRecurrenceSubmodule c E _).mpr
        (((mem_trigRecurrenceSubmodule c E u.1).mp u.2).comp_neg)⟩
    have heq_win : trigRecurrenceEquiv hk c hc E uNeg = trigRecurrenceEquiv hk c hc E u := by
      ext j; rw [trigRecurrenceEquiv_apply, trigRecurrenceEquiv_apply]
      set m : ℤ := (j : ℤ) - ((k - 1 : ℕ) : ℤ); change u.1 (-m) = u.1 m
      rcases eq_or_ne m (k : ℤ) with hmk | hmk
      · rw [hmk, hk_sym]
      · rw [symWindowSol_win hk c hc E w (-m) (by omega) (by omega),
          symWindowSol_win hk c hc E w m (by omega) (by omega)]
        exact congrArg w (Fin.ext (Int.natAbs_neg m))
    exact fun m ↦ congrArg (fun x : trigRecurrenceSubmodule c E ↦ x.1 m)
      ((trigRecurrenceEquiv hk c hc E).injective heq_win)⟩

/-- Full `(k + 1)`-dimensional `ℂ`-linear isomorphism
`evenTrigRecurrenceSubmodule c E ≃ₗ[ℂ] (Fin (k + 1) → ℂ)` via `(u 0, ..., u k)`. -/
noncomputable def evenTrigRecurrenceEquiv {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ) :
    evenTrigRecurrenceSubmodule c E ≃ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun u j := u.1 (j : ℤ)
  map_add' u v := by ext j; simp
  map_smul' a u := by ext j; simp
  invFun := evenInitExtend hk c hc E
  left_inv u := Subtype.ext <| evenTrigRecurrence_eq_of_init_eq hk c hc E
    (evenInitExtend hk c hc E (fun j : Fin (k + 1) ↦ u.1 (j : ℤ))).2 u.2
    fun r hr ↦ (symWindowSol_win hk c hc E (fun j : Fin (k + 1) ↦ u.1 (j : ℤ))
      (r : ℤ) (by omega) (by omega)).trans (by simp)
  right_inv w := funext fun r ↦ (symWindowSol_win hk c hc E w (r : ℤ) (by omega) (by omega)).trans
    (congrArg w (Fin.ext (by simp)))

/-- Forward evaluation characterization of `CircleSchrodinger.evenTrigRecurrenceEquiv`. -/
theorem evenTrigRecurrenceEquiv_def {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ)
    (u : evenTrigRecurrenceSubmodule c E) :
    evenTrigRecurrenceEquiv hk c hc E u = fun j : Fin (k + 1) ↦ u.1 (j : ℤ) := by rfl

/-- Coordinate evaluation of `CircleSchrodinger.evenTrigRecurrenceEquiv`. -/
@[simp, grind =]
theorem evenTrigRecurrenceEquiv_apply {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℝ)
    (hc : c ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ≠ 0) (E : ℝ)
    (u : evenTrigRecurrenceSubmodule c E) (j : Fin (k + 1)) :
    evenTrigRecurrenceEquiv hk c hc E u j = u.1 (j : ℤ) := by rfl

/-! ### 6. Integral Form of Inverse Hellmann–Feynman Relation -/

/-- Integrated inverse Hellmann–Feynman formula `a(E₂) - a(E₁) = ∫ E in E₁..E₂, 1 / (2π J(E))`. -/
theorem holonomy_sub_eq_integral_inv_current {aFun : ℝ → ℝ} {J : ℝ → ℝ} {E₁ E₂ : ℝ}
    (ha_deriv : ∀ E ∈ Set.uIcc E₁ E₂, HasDerivAt aFun (1 / (2 * Real.pi * J E)) E)
    (hJ_cont : ContinuousOn J (Set.uIcc E₁ E₂)) (hJ_ne : ∀ E ∈ Set.uIcc E₁ E₂, J E ≠ 0) :
    aFun E₂ - aFun E₁ = ∫ E in E₁..E₂, 1 / (2 * Real.pi * J E) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt ha_deriv
    (continuousOn_const.div (continuousOn_const.mul hJ_cont) fun E hE ↦
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hJ_ne E hE)).intervalIntegrable).symm

end CircleSchrodinger
end Papers.arxiv_2610_36031
