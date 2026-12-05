module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real-Analytic Product, Integral, and Asymptotic Estimates

This module establishes the deterministic real-analytic estimates underlying the upper and lower
laws of the iterated logarithm for the range of once-reinforced random walk on `ℤ`:

1. Closed-form hyperbolic and trigonometric product expressions `phiClosedProd`, `psiClosedProd`,
   and `phiBlockClosedProd`, together with positivity and step-recursion identities.
2. Uniform upper bounds for the trigonometric product `psiClosedProd c k (μ / k)` for
   `μ ∈ (0, π)` and sufficiently large `k`.
3. Integration of `Real.tanh`, two-sided Riemann-sum comparison for `Real.tanh`, and two-sided
   quartic Taylor bounds for `Real.log (Real.cosh x)` and `Real.log (Real.cos x)`.
4. Logarithmic little-`o` asymptotics for `phiClosedProd` and `phiBlockClosedProd` when
   `μ_n → ∞` with `μ_n = o(k_n)`, together with asymptotic properties of the super-exponential
   block sequence `k_n = n ^ n`.

## Main declarations

* `Papers.arxiv_2610_36790.phiClosedProd`, `Papers.arxiv_2610_36790.psiClosedProd`,
  `Papers.arxiv_2610_36790.phiBlockClosedProd`: closed-form hyperbolic, trigonometric, and
  block hyperbolic generating-function products.
* `Papers.arxiv_2610_36790.exists_psiClosedProd_uniform_bound`: uniform upper bound on
  `psiClosedProd c k (μ / k)` for `μ ∈ (0, π)` and `k ≥ k₀`.
* `Papers.arxiv_2610_36790.intervalIntegrable_tanh`,
  `Papers.arxiv_2610_36790.integral_tanh`, `Papers.arxiv_2610_36790.integral_zero_tanh`,
  `Papers.arxiv_2610_36790.tanh_integral_sub_sum_bounds`: definite integrals of `Real.tanh`
  and two-sided Riemann-sum comparison for `∫ u in (a * h)..(k * h), Real.tanh u`.
* `Papers.arxiv_2610_36790.log_phiClosedProd_sub_two_mul_log_cosh_isLittleO`,
  `Papers.arxiv_2610_36790.log_phiClosedProd_add_mul_isLittleO`,
  `Papers.arxiv_2610_36790.log_phiBlockClosedProd_sub_two_mul_log_cosh_isLittleO`,
  `Papers.arxiv_2610_36790.log_phiBlockClosedProd_add_mul_isLittleO`: logarithmic little-`o`
  asymptotics for full and block hyperbolic products.
* `Papers.arxiv_2610_36790.log_cosh_bounds`, `Papers.arxiv_2610_36790.log_cos_bounds`,
  `Papers.arxiv_2610_36790.log_cosh_mul_sub_log_cosh_isLittleO`: two-sided quartic Taylor
  estimates for `Real.log (Real.cosh x)` and `Real.log (Real.cos x)` and second-order increment
  asymptotics.
* `Papers.arxiv_2610_36790.strictMonoOn_self_pow`,
  `Papers.arxiv_2610_36790.tendsto_ll_self_pow_atTop`,
  `Papers.arxiv_2610_36790.tendsto_self_pow_prev_mul_ll_div`,
  `Papers.arxiv_2610_36790.tendsto_self_pow_prev_sq_mul_ll_sq_div`,
  `Papers.arxiv_2610_36790.tendsto_ll_self_pow_div_log`,
  `Papers.arxiv_2610_36790.ll_self_pow_isLittleO_self_pow`: subsequence growth and iterated
  logarithm asymptotics for `n ↦ n ^ n`.

## Source correspondence

* Lemma 2.2 (`\label{lem-2.2}`, Equations `\eqref{2.3}` and `\eqref{2.4}`), Lemma 3.3
  (`\label{lem-3.3}`, Equation `\eqref{3.1}`), Equation `\eqref{e:er}`, Lemma 4.3, Lemma 4.4
  (`\label{lem-4.4}`, Equation `\eqref{4.3}`), Lemma 4.5
  (`\label{lem-4.5}`, Equations `\eqref{4.12}` and `\eqref{4.16}`), and subsequence estimates in
  Propositions 3.1, 3.2, 4.1, and 4.2 of `arXiv:2610.36790v1` (proved under standard Lean axioms).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Closed-form generating product expressions and positivity -/

/-- Closed-form hyperbolic product `(cosh θ)⁻¹ ^ k * ∏_{1 ≤ i < k} (1 + c tanh θ tanh(i θ / 2))⁻¹`
associated with the inverse range generating function at level `k`. -/
noncomputable def phiClosedProd (c : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (Real.cosh θ)⁻¹ ^ k *
    ∏ i ∈ Finset.Ico 1 k, (1 / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)))

/-- Closed-form trigonometric product `(cos θ)⁻¹ ^ k * ∏_{1 ≤ i < k} (1 - c tan θ tan(i θ / 2))⁻¹`
associated with the trigonometric inverse range generating function at level `k`. -/
noncomputable def psiClosedProd (c : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (Real.cos θ)⁻¹ ^ k *
    ∏ i ∈ Finset.Ico 1 k, (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2)))

/-- Closed-form hyperbolic block product over an index interval `[a, b)`:
`(cosh θ)⁻¹ ^ (b - a) * ∏_{a ≤ i < b} (1 + c tanh θ tanh(i θ / 2))⁻¹`. -/
noncomputable def phiBlockClosedProd (c : ℝ) (a b : ℕ) (θ : ℝ) : ℝ :=
  (Real.cosh θ)⁻¹ ^ (b - a) *
    ∏ i ∈ Finset.Ico a b, (1 / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)))

theorem phiClosedProd_def (c : ℝ) (k : ℕ) (θ : ℝ) :
    phiClosedProd c k θ =
      (Real.cosh θ)⁻¹ ^ k *
        ∏ i ∈ Finset.Ico 1 k, (1 / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2))) := by
  rfl

theorem psiClosedProd_def (c : ℝ) (k : ℕ) (θ : ℝ) :
    psiClosedProd c k θ =
      (Real.cos θ)⁻¹ ^ k *
        ∏ i ∈ Finset.Ico 1 k, (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2))) := by
  rfl

theorem phiBlockClosedProd_def (c : ℝ) (a b : ℕ) (θ : ℝ) :
    phiBlockClosedProd c a b θ =
      (Real.cosh θ)⁻¹ ^ (b - a) *
        ∏ i ∈ Finset.Ico a b, (1 / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2))) := by
  rfl

@[simp]
theorem phiClosedProd_zero (c θ : ℝ) : phiClosedProd c 0 θ = 1 := by simp [phiClosedProd]

@[simp]
theorem phiClosedProd_one (c θ : ℝ) : phiClosedProd c 1 θ = (Real.cosh θ)⁻¹ := by
  simp [phiClosedProd]

@[simp]
theorem psiClosedProd_zero (c θ : ℝ) : psiClosedProd c 0 θ = 1 := by simp [psiClosedProd]

@[simp]
theorem psiClosedProd_one (c θ : ℝ) : psiClosedProd c 1 θ = (Real.cos θ)⁻¹ := by
  simp [psiClosedProd]

@[simp]
theorem phiBlockClosedProd_self (c : ℝ) (a : ℕ) (θ : ℝ) : phiBlockClosedProd c a a θ = 1 := by
  simp [phiBlockClosedProd]

/-- Step recursion for `phiClosedProd` from level `k ≥ 1` to `k + 1`. -/
theorem phiClosedProd_succ (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    phiClosedProd c (k + 1) θ =
      phiClosedProd c k θ *
        ((Real.cosh θ)⁻¹ / (1 + c * Real.tanh θ * Real.tanh ((k : ℝ) * θ / 2))) := by
  rw [phiClosedProd_def, phiClosedProd_def, pow_succ, Finset.prod_Ico_succ_top hk]; ring

/-- Step recursion for `psiClosedProd` from level `k ≥ 1` to `k + 1`. -/
theorem psiClosedProd_succ (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    psiClosedProd c (k + 1) θ =
      psiClosedProd c k θ *
        ((Real.cos θ)⁻¹ / (1 - c * Real.tan θ * Real.tan ((k : ℝ) * θ / 2))) := by
  rw [psiClosedProd_def, psiClosedProd_def, pow_succ, Finset.prod_Ico_succ_top hk]; ring

/-- Step recursion for `phiBlockClosedProd` at the upper endpoint when `a ≤ b`. -/
theorem phiBlockClosedProd_succ_right (c : ℝ) {a b : ℕ} (hab : a ≤ b) (θ : ℝ) :
    phiBlockClosedProd c a (b + 1) θ =
      phiBlockClosedProd c a b θ *
        ((Real.cosh θ)⁻¹ / (1 + c * Real.tanh θ * Real.tanh ((b : ℝ) * θ / 2))) := by
  rw [phiBlockClosedProd_def, phiBlockClosedProd_def, Nat.sub_add_comm hab, pow_succ,
    Finset.prod_Ico_succ_top hab]
  ring

/-- For `k ≥ 1`, `phiClosedProd c k θ` coincides with `phiBlockClosedProd c 0 k θ`. -/
theorem phiClosedProd_eq_phiBlockClosedProd_zero (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    phiClosedProd c k θ = phiBlockClosedProd c 0 k θ := by
  rw [phiClosedProd_def, phiBlockClosedProd_def, Nat.sub_zero]
  congr 1
  have h0 : Finset.Ico 0 k = insert 0 (Finset.Ico 1 k) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [h0, Finset.prod_insert (by simp)]; simp

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_le_one (x : ℝ) : Real.tanh x ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos x)]
  have hdiff : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  linarith [Real.exp_pos (-x)]

private lemma tan_mul_div_two_bounds {θ : ℝ} (hθ : 0 < θ) {i k : ℕ} (hik : i < k)
    (hkm1 : ((k - 1 : ℕ) : ℝ) * θ / 2 < Real.pi / 2) :
    0 ≤ Real.tan ((i : ℝ) * θ / 2) ∧
      Real.tan ((i : ℝ) * θ / 2) ≤ Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) := by
  have hi_le : (i : ℝ) * θ / 2 ≤ ((k - 1 : ℕ) : ℝ) * θ / 2 := by
    have : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hi_mem : (i : ℝ) * θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ (i : ℝ) * θ / 2 by positivity],
      hi_le.trans_lt hkm1⟩
  have hk_mem : ((k - 1 : ℕ) : ℝ) * θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * θ / 2 by positivity], hkm1⟩
  refine ⟨?_, Real.strictMonoOn_tan.monotoneOn hi_mem hk_mem hi_le⟩
  simpa using Real.strictMonoOn_tan.monotoneOn h0_mem hi_mem (by positivity)

/-- Positivity of `phiBlockClosedProd c a b θ` for `c > 0` and `θ > 0`. -/
theorem phiBlockClosedProd_pos {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (a b : ℕ) :
    0 < phiBlockClosedProd c a b θ := by
  rw [phiBlockClosedProd_def]
  refine mul_pos (pow_pos (inv_pos.mpr (Real.cosh_pos θ)) _) (Finset.prod_pos fun i _ ↦ ?_)
  have ht1 : 0 < Real.tanh θ := tanh_pos_of_pos hθ
  have ht2 : 0 ≤ Real.tanh ((i : ℝ) * θ / 2) := tanh_nonneg_of_nonneg (by positivity)
  exact div_pos one_pos (by positivity)

/-- Positivity of `phiClosedProd c k θ` for `c > 0` and `θ > 0`. -/
theorem phiClosedProd_pos {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (k : ℕ) :
    0 < phiClosedProd c k θ := by
  rcases k with _ | k
  · simp
  · rw [phiClosedProd_eq_phiBlockClosedProd_zero c (Nat.succ_pos k) θ]
    exact phiBlockClosedProd_pos hc hθ 0 (k + 1)

/-- Positivity of `psiClosedProd c k θ` in the admissible trigonometric parameter regime. -/
theorem psiClosedProd_pos {c θ : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) (hθ0 : 0 < θ)
    (hθ1 : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2))
    (htan : c * Real.tan θ * Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) < 1) :
    0 < psiClosedProd c k θ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hθ_pik : θ < Real.pi / (k : ℝ) := (lt_min_iff.mp hθ1).1
  have hθ_pi2 : θ < Real.pi / 2 := (lt_min_iff.mp hθ1).2
  have hkm1_lt : ((k - 1 : ℕ) : ℝ) * θ / 2 < Real.pi / 2 := by
    have hkθ : θ * (k : ℝ) < Real.pi := (lt_div_iff₀ hk_pos).mp hθ_pik
    have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    nlinarith
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_pi2⟩
  have htanθ : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ_pi2
  rw [psiClosedProd_def]
  refine mul_pos (pow_pos (inv_pos.mpr hcos) _) (Finset.prod_pos fun i hi ↦ ?_)
  have htan_i := (tan_mul_div_two_bounds hθ0 (Finset.mem_Ico.mp hi).2 hkm1_lt).2
  have hle : c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2) ≤
      c * Real.tan θ * Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) :=
    mul_le_mul_of_nonneg_left htan_i (by positivity)
  exact div_pos one_pos (by linarith)

/-! ### 2. Elementary calculus helpers and uniform trigonometric bound -/

private lemma hasDerivAt_tanh_local (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have heq : Real.sinh / Real.cosh = Real.tanh :=
    funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
  rw [heq] at h
  convert h using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']; linarith

private lemma continuous_tanh_local : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh_local x).continuousAt

private lemma monotone_tanh_local : Monotone Real.tanh := by
  refine monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_tanh_local x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_tanh_local x).deriv]; positivity

private lemma nonneg_of_hasDerivAt_nonneg (g g' : ℝ → ℝ) (hg0 : g 0 = 0)
    (hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt g (g' u) u) (hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ g' u)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hm : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by rw [(hd u (interior_subset hu)).deriv]; exact hnn u (interior_subset hu)
  simpa [hg0] using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx

private lemma one_sub_inv_cosh_sq (u : ℝ) : 1 - 1 / Real.cosh u ^ 2 = Real.tanh u ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hsq := Real.cosh_sq_sub_sinh_sq u
  field_simp [(Real.cosh_pos u).ne']; linarith

private lemma tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  suffices 0 ≤ x - Real.tanh x by linarith
  refine nonneg_of_hasDerivAt_nonneg (fun u ↦ u - Real.tanh u)
    (fun u ↦ 1 - 1 / Real.cosh u ^ 2) (by simp)
    (fun u _ ↦ (hasDerivAt_id u).sub (hasDerivAt_tanh_local u)) (fun u _ ↦ ?_) hx
  rw [one_sub_inv_cosh_sq]; positivity

private lemma self_sub_tanh_le_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - Real.tanh x ≤ x ^ 2 := by
  suffices 0 ≤ x ^ 2 - (x - Real.tanh x) by linarith
  refine nonneg_of_hasDerivAt_nonneg (fun u ↦ u ^ 2 - (u - Real.tanh u))
    (fun u ↦ 2 * u - (1 - 1 / Real.cosh u ^ 2)) (by simp) (fun u _ ↦ ?_) (fun u hu ↦ ?_) hx
  · have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact hp.sub ((hasDerivAt_id u).sub (hasDerivAt_tanh_local u))
  · rw [one_sub_inv_cosh_sq]
    nlinarith [tanh_nonneg_of_nonneg hu, tanh_le_one u, tanh_le_self_of_nonneg hu]

private lemma self_sub_cube_le_tanh_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 ≤ Real.tanh x := by
  suffices 0 ≤ Real.tanh x - (x - x ^ 3) by linarith
  refine nonneg_of_hasDerivAt_nonneg (fun u ↦ Real.tanh u - (u - u ^ 3))
    (fun u ↦ 1 / Real.cosh u ^ 2 - (1 - 3 * u ^ 2)) (by simp) (fun u _ ↦ ?_) (fun u hu ↦ ?_) hx
  · have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * u ^ 2) u := by
      convert hasDerivAt_pow 3 u using 1
    exact (hasDerivAt_tanh_local u).sub ((hasDerivAt_id u).sub hp)
  · nlinarith [one_sub_inv_cosh_sq u, tanh_nonneg_of_nonneg hu, tanh_le_self_of_nonneg hu]

private lemma cos_ge_half_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ Real.cos x := by
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := x), hx.1, hx.2]

private lemma tan_le_two_mul_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.tan x ≤ 2 * x := by
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith [cos_ge_half_of_mem_Icc hx])]
  nlinarith [cos_ge_half_of_mem_Icc hx, Real.sin_le hx.1, hx.1]

private lemma tan_le_self_add_cube_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.tan x ≤ x + x ^ 3 := by
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith [cos_ge_half_of_mem_Icc hx])]
  have h1 : (x + x ^ 3) * (1 - x ^ 2 / 2) - x = x ^ 3 * (1 - x ^ 2) / 2 := by ring
  have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  nlinarith [Real.sin_le hx.1, pow_nonneg hx.1 3, add_nonneg hx.1 (pow_nonneg hx.1 3)]

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans ?_
  rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [hpos.ne']; ring, div_le_iff₀ hpos]
  nlinarith

private lemma abs_log_one_add_sub_self_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 / 2 := by
  have hlo : 0 ≤ Real.log (1 + x) - (x - x ^ 2 / 2) := by
    refine nonneg_of_hasDerivAt_nonneg (fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2))
      (fun u ↦ (1 + u)⁻¹ - (1 - u)) (by simp) (fun u hu ↦ ?_) (fun u hu ↦ ?_) hx
    · have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) ((1 + u)⁻¹) u := by
        simpa using ((hasDerivAt_id u).const_add 1).log (by linarith : 1 + u ≠ 0)
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
        convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
      exact hlog.sub ((hasDerivAt_id u).sub hp)
    · rw [show (1 + u)⁻¹ - (1 - u) = u ^ 2 / (1 + u) by
        field_simp [(by linarith : 1 + u ≠ 0)]; ring]
      positivity
  rw [abs_le]
  exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]⟩

/-- For every `c > 0` and `μ ∈ (0, π)`, there exist `k₀ ≥ 2` and `C > 0` such that for all
`k ≥ k₀`, `μ / k` lies in the admissible trigonometric domain and `psiClosedProd c k (μ / k) ≤ C`
uniformly. -/
theorem exists_psiClosedProd_uniform_bound {c μ : ℝ} (hc : 0 < c) (hμ0 : 0 < μ)
    (hμπ : μ < Real.pi) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ k ≥ k₀,
      0 < μ / (k : ℝ) ∧
      μ / (k : ℝ) < min (Real.pi / (k : ℝ)) (Real.pi / 2) ∧
      c * Real.tan (μ / (k : ℝ)) * Real.tan (((k - 1 : ℕ) : ℝ) * (μ / (k : ℝ)) / 2) ≤ 1 / 2 ∧
      psiClosedProd c k (μ / (k : ℝ)) ≤ C := by
  have hμ2_lt : μ / 2 < Real.pi / 2 := by linarith
  have htan_μ2_pos : 0 < Real.tan (μ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) hμ2_lt
  let B : ℝ := max 2 (max μ (4 * c * μ * Real.tan (μ / 2)))
  obtain ⟨k₀, hk₀B⟩ := exists_nat_ge B
  have hk₀2 : 2 ≤ k₀ := by
    exact_mod_cast (le_max_left 2 (max μ (4 * c * μ * Real.tan (μ / 2)))).trans hk₀B
  refine ⟨k₀, hk₀2, Real.exp (μ ^ 2 + 4 * c * μ * Real.tan (μ / 2)),
    Real.exp_pos _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := hk₀2.trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge_B : B ≤ (k : ℝ) := hk₀B.trans (Nat.cast_le.mpr hk)
  have hμ_le_k : μ ≤ (k : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hk_ge_B)
  have h4_le_k : 4 * c * μ * Real.tan (μ / 2) ≤ (k : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hk_ge_B)
  set θ : ℝ := μ / (k : ℝ)
  have hθ_pos : 0 < θ := div_pos hμ0 hk_pos
  have hθ_le_one : θ ≤ 1 := (div_le_one hk_pos).mpr hμ_le_k
  have hθ_lt_pik : θ < Real.pi / (k : ℝ) := div_lt_div_of_pos_right hμπ hk_pos
  have hθ_lt_pi2 : θ < Real.pi / 2 := hθ_lt_pik.trans_le
    (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hk2))
  have hθ_min : θ < min (Real.pi / (k : ℝ)) (Real.pi / 2) := lt_min hθ_lt_pik hθ_lt_pi2
  have htanθ_le : Real.tan θ ≤ 2 * θ := tan_le_two_mul_of_mem_Icc ⟨hθ_pos.le, hθ_le_one⟩
  have htanθ_nn : 0 ≤ Real.tan θ := (Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt_pi2).le
  have hkm1_le : ((k - 1 : ℕ) : ℝ) * θ / 2 ≤ μ / 2 := by
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    have hkθ : (k : ℝ) * θ = μ := mul_div_cancel₀ μ hk_pos.ne'
    nlinarith
  have hkm1_lt : ((k - 1 : ℕ) : ℝ) * θ / 2 < Real.pi / 2 := hkm1_le.trans_lt hμ2_lt
  have htan_km1_le : Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) ≤ Real.tan (μ / 2) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * θ / 2 by positivity], hkm1_lt⟩
      ⟨by linarith [Real.pi_pos], hμ2_lt⟩ hkm1_le
  have htan_km1_nn : 0 ≤ Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) :=
    (tan_mul_div_two_bounds hθ_pos (by omega : k - 1 < k) hkm1_lt).1
  have hprod_half : c * Real.tan θ * Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2) ≤ 1 / 2 := by
    calc c * Real.tan θ * Real.tan (((k - 1 : ℕ) : ℝ) * θ / 2)
        ≤ c * ((2 * θ) * Real.tan (μ / 2)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul htanθ_le htan_km1_le htan_km1_nn (by positivity)) hc.le
      _ = (2 * c * μ * Real.tan (μ / 2)) / (k : ℝ) := by dsimp only [θ]; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hk_pos]; linarith
  refine ⟨hθ_pos, hθ_min, hprod_half, ?_⟩
  rw [← Real.exp_log (psiClosedProd_pos hc (by omega) hθ_pos hθ_min (by linarith)),
    Real.exp_le_exp]
  have hcos_lb : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hθ2_half : θ ^ 2 / 2 ≤ 1 / 2 := by nlinarith [hθ_pos, hθ_le_one]
  have hcos_pos : 0 < Real.cos θ := by linarith
  have hlog_inv_cos : Real.log ((Real.cos θ)⁻¹ ^ k) ≤ μ ^ 2 := by
    rw [Real.log_pow, Real.log_inv]
    have hneg_log : -Real.log (Real.cos θ) ≤ θ ^ 2 := by
      linarith [Real.log_le_log (by linarith) hcos_lb,
        neg_log_one_sub_le_two_mul (by positivity) hθ2_half]
    calc (k : ℝ) * -Real.log (Real.cos θ)
        ≤ (k : ℝ) * θ ^ 2 := mul_le_mul_of_nonneg_left hneg_log hk_pos.le
      _ = μ ^ 2 / (k : ℝ) := by dsimp only [θ]; field_simp [hk_pos.ne']
      _ ≤ μ ^ 2 := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k))
  have hfactor : ∀ i ∈ Finset.Ico 1 k,
      0 < 1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2)) ∧
        Real.log (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2))) ≤
          (4 * c * μ * Real.tan (μ / 2)) / (k : ℝ) := by
    intro i hi
    have hti := tan_mul_div_two_bounds hθ_pos (Finset.mem_Ico.mp hi).2 hkm1_lt
    set xi := c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2)
    have hxi0 : 0 ≤ xi := mul_nonneg (mul_nonneg hc.le htanθ_nn) hti.1
    have hxi_half : xi ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hti.2 (mul_nonneg hc.le htanθ_nn)).trans hprod_half
    refine ⟨div_pos one_pos (by linarith), ?_⟩
    rw [one_div, Real.log_inv]
    calc -Real.log (1 - xi)
        ≤ 2 * xi := neg_log_one_sub_le_two_mul hxi0 hxi_half
      _ ≤ 2 * (c * ((2 * θ) * Real.tan (μ / 2))) := by
          dsimp only [xi]; rw [mul_assoc c]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul htanθ_le (hti.2.trans htan_km1_le) hti.1 (by positivity)) hc.le)
            (by norm_num)
      _ = (4 * c * μ * Real.tan (μ / 2)) / (k : ℝ) := by dsimp only [θ]; ring
  rw [psiClosedProd_def, Real.log_mul (pow_pos (inv_pos.mpr hcos_pos) _).ne'
    (Finset.prod_pos fun i hi ↦ (hfactor i hi).1).ne',
    Real.log_prod fun i hi ↦ (hfactor i hi).1.ne']
  have hsum : ∑ i ∈ Finset.Ico 1 k,
      Real.log (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2))) ≤
      4 * c * μ * Real.tan (μ / 2) := by
    calc ∑ i ∈ Finset.Ico 1 k,
          Real.log (1 / (1 - c * Real.tan θ * Real.tan ((i : ℝ) * θ / 2)))
        ≤ ∑ _i ∈ Finset.Ico 1 k, (4 * c * μ * Real.tan (μ / 2)) / (k : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ (hfactor i hi).2
      _ = ((k - 1 : ℕ) : ℝ) * ((4 * c * μ * Real.tan (μ / 2)) / (k : ℝ)) := by simp
      _ ≤ (k : ℝ) * ((4 * c * μ * Real.tan (μ / 2)) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) (by positivity)
      _ = 4 * c * μ * Real.tan (μ / 2) := mul_div_cancel₀ _ hk_pos.ne'
  linarith

/-! ### 3. Integral of `tanh`, Riemann-sum comparison, and Taylor bounds -/

/-- `Real.tanh` is interval integrable over every bounded interval `[u, v]`. -/
theorem intervalIntegrable_tanh (u v : ℝ) : IntervalIntegrable Real.tanh volume u v :=
  continuous_tanh_local.intervalIntegrable u v

/-- Fundamental theorem of calculus identity
`∫ x in u..v, tanh x = log (cosh v) - log (cosh u)`. -/
theorem integral_tanh (u v : ℝ) :
    ∫ x in u..v, Real.tanh x = Real.log (Real.cosh v) - Real.log (Real.cosh u) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.log (Real.cosh x))
    (fun x _ ↦ ?_) (intervalIntegrable_tanh u v)
  have h := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at h

/-- Definite integral `∫ u in 0..x, tanh u = log (cosh x)`. -/
theorem integral_zero_tanh (x : ℝ) : ∫ u in (0 : ℝ)..x, Real.tanh u = Real.log (Real.cosh x) := by
  rw [integral_tanh, Real.cosh_zero, Real.log_one, sub_zero]

private lemma integral_tanh_Ico_sum (h : ℝ) {a k : ℕ} (hak : a ≤ k) :
    ∫ u in ((a : ℝ) * h)..((k : ℝ) * h), Real.tanh u =
      ∑ i ∈ Finset.Ico a k,
        ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), Real.tanh u := by
  induction k, hak using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    rw [Finset.sum_Ico_succ_top ham, ← ih,
      intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_tanh _ _)
        (intervalIntegrable_tanh _ _)]

/-- Two-sided Riemann-sum comparison for `Real.tanh` over `[a * h, k * h]` with step `h > 0` and
`a < k`. -/
theorem tanh_integral_sub_sum_bounds {h : ℝ} (hh : 0 < h) {a k : ℕ} (hak : a < k) :
    0 ≤ (∫ u in ((a : ℝ) * h)..((k : ℝ) * h), Real.tanh u) -
        h * (∑ i ∈ Finset.Ico a k, Real.tanh ((i : ℝ) * h)) ∧
      (∫ u in ((a : ℝ) * h)..((k : ℝ) * h), Real.tanh u) -
        h * (∑ i ∈ Finset.Ico a k, Real.tanh ((i : ℝ) * h)) ≤ h := by
  rw [integral_tanh_Ico_sum h hak.le, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsub : ∀ i ∈ Finset.Ico a k,
      0 ≤ (∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), Real.tanh u) -
          h * Real.tanh ((i : ℝ) * h) ∧
        (∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), Real.tanh u) -
          h * Real.tanh ((i : ℝ) * h) ≤
          h * (Real.tanh (((i + 1 : ℕ) : ℝ) * h) - Real.tanh ((i : ℝ) * h)) := by
    intro i _
    have hlen : (((i + 1 : ℕ) : ℝ) * h) - ((i : ℝ) * h) = h := by push_cast; ring
    have hle : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by linarith
    have hlo : h * Real.tanh ((i : ℝ) * h) ≤
        ∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), Real.tanh u := by
      have hc : ∫ _u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), Real.tanh ((i : ℝ) * h) =
          h * Real.tanh ((i : ℝ) * h) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (intervalIntegrable_tanh _ _) fun u hu ↦ monotone_tanh_local hu.1
    have hhi : (∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), Real.tanh u) ≤
        h * Real.tanh (((i + 1 : ℕ) : ℝ) * h) := by
      have hc : ∫ _u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h),
          Real.tanh (((i + 1 : ℕ) : ℝ) * h) = h * Real.tanh (((i + 1 : ℕ) : ℝ) * h) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hle (intervalIntegrable_tanh _ _)
        intervalIntegrable_const fun u hu ↦ monotone_tanh_local hu.2
    exact ⟨by linarith, by linarith⟩
  refine ⟨Finset.sum_nonneg fun i hi ↦ (hsub i hi).1, ?_⟩
  calc ∑ i ∈ Finset.Ico a k,
        ((∫ u in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), Real.tanh u) -
          h * Real.tanh ((i : ℝ) * h))
      ≤ ∑ i ∈ Finset.Ico a k,
          h * (Real.tanh (((i + 1 : ℕ) : ℝ) * h) - Real.tanh ((i : ℝ) * h)) :=
        Finset.sum_le_sum fun i hi ↦ (hsub i hi).2
    _ = h * (Real.tanh ((k : ℝ) * h) - Real.tanh ((a : ℝ) * h)) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun i : ℕ ↦ Real.tanh ((i : ℝ) * h)) hak.le]
    _ ≤ h * (1 - 0) := mul_le_mul_of_nonneg_left
        (by linarith [tanh_le_one ((k : ℝ) * h),
          tanh_nonneg_of_nonneg (show (0 : ℝ) ≤ (a : ℝ) * h by positivity)]) hh.le
    _ = h := by ring

private lemma integral_zero_linear_cubic (y : ℝ) :
    (∫ u in (0 : ℝ)..y, u = y ^ 2 / 2) ∧
      (∫ u in (0 : ℝ)..y, (u - u ^ 3) = y ^ 2 / 2 - y ^ 4 / 4) ∧
      (∫ u in (0 : ℝ)..y, (u + u ^ 3) = y ^ 2 / 2 + y ^ 4 / 4) := by
  have hp2 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := fun u ↦ by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
  have hp4 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (u ^ 3) u := fun u ↦ by
    convert (hasDerivAt_pow 4 u).div_const 4 using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hp2 u) (continuous_id'.intervalIntegrable 0 y)).trans (by ring)
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hp2 u).sub (hp4 u))
      ((continuous_id'.sub (continuous_pow 3)).intervalIntegrable 0 y)).trans (by simp)
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (hp2 u).add (hp4 u))
      ((continuous_id'.add (continuous_pow 3)).intervalIntegrable 0 y)).trans (by simp)

/-- Two-sided quartic Taylor estimate for `Real.log (Real.cosh x)` valid for all `x : ℝ`. -/
theorem log_cosh_bounds (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 2 ≤ Real.log (Real.cosh x) ∧
      Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
  set y : ℝ := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hsq : y ^ 2 = x ^ 2 := sq_abs x
  have hpow4 : y ^ 4 = x ^ 4 := by calc y ^ 4 = (y ^ 2) ^ 2 := by ring
    _ = x ^ 4 := by rw [hsq]; ring
  rw [← Real.cosh_abs x, ← integral_zero_tanh y]
  obtain ⟨hint_id, hint_cub, _⟩ := integral_zero_linear_cubic y
  have hhi : (∫ u in (0 : ℝ)..y, Real.tanh u) ≤ y ^ 2 / 2 := by
    rw [← hint_id]
    exact intervalIntegral.integral_mono_on hy0 (intervalIntegrable_tanh 0 y)
      (continuous_id'.intervalIntegrable 0 y) fun u hu ↦ tanh_le_self_of_nonneg hu.1
  have hlo : y ^ 2 / 2 - y ^ 4 / 4 ≤ ∫ u in (0 : ℝ)..y, Real.tanh u := by
    rw [← hint_cub]
    exact intervalIntegral.integral_mono_on hy0
      ((continuous_id'.sub (continuous_pow 3)).intervalIntegrable 0 y)
      (intervalIntegrable_tanh 0 y) fun u hu ↦ self_sub_cube_le_tanh_of_nonneg hu.1
  have hx4 : 0 ≤ x ^ 4 := by positivity
  rw [hsq] at hhi; rw [hsq, hpow4] at hlo
  exact ⟨by linarith, hhi⟩

/-- Two-sided quartic Taylor estimate for `Real.log (Real.cos x)` valid for `|x| ≤ 1`. -/
theorem log_cos_bounds {x : ℝ} (hx : |x| ≤ 1) :
    -x ^ 2 / 2 - x ^ 4 ≤ Real.log (Real.cos x) ∧
      Real.log (Real.cos x) ≤ -x ^ 2 / 2 := by
  set y : ℝ := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hsq : y ^ 2 = x ^ 2 := sq_abs x
  have hpow4 : y ^ 4 = x ^ 4 := by calc y ^ 4 = (y ^ 2) ^ 2 := by ring
    _ = x ^ 4 := by rw [hsq]; ring
  have hpi2 : 1 < Real.pi / 2 := by
    by_contra hle
    have hc := cos_ge_half_of_mem_Icc (x := Real.pi / 2) ⟨by positivity, by linarith⟩
    rw [Real.cos_pi_div_two] at hc
    norm_num at hc
  have hcont_tan : ContinuousOn (fun u ↦ -Real.tan u) (uIcc 0 y) := by
    rw [uIcc_of_le hy0]
    refine ContinuousOn.neg fun u hu ↦ ?_
    have hcos_u : Real.cos u ≠ 0 := by linarith [cos_ge_half_of_mem_Icc ⟨hu.1, hu.2.trans hx⟩]
    exact (Real.hasDerivAt_tan hcos_u).continuousAt.continuousWithinAt
  have hint_tan_int : IntervalIntegrable (fun u ↦ -Real.tan u) volume 0 y :=
    hcont_tan.intervalIntegrable
  have hint_tan : ∫ u in (0 : ℝ)..y, (-Real.tan u) = Real.log (Real.cos y) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ Real.log (Real.cos u))
      (fun u hu ↦ ?_) hint_tan_int).trans (by simp)
    rw [uIcc_of_le hy0] at hu
    have hcos_u : Real.cos u ≠ 0 := by linarith [cos_ge_half_of_mem_Icc ⟨hu.1, hu.2.trans hx⟩]
    convert (Real.hasDerivAt_cos u).log hcos_u using 1
    rw [Real.tan_eq_sin_div_cos]; ring
  obtain ⟨hint_id, _, hint_add⟩ := integral_zero_linear_cubic y
  rw [← Real.cos_abs x, ← hint_tan]
  have hhi : (∫ u in (0 : ℝ)..y, (-Real.tan u)) ≤ -(y ^ 2 / 2) := by
    rw [← hint_id, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hy0 hint_tan_int
      (continuous_id'.neg.intervalIntegrable 0 y) fun u hu ↦
        neg_le_neg (Real.le_tan hu.1 (by linarith [hu.2, hx]))
  have hlo : -(y ^ 2 / 2 + y ^ 4 / 4) ≤ ∫ u in (0 : ℝ)..y, (-Real.tan u) := by
    rw [← hint_add, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on hy0
      ((continuous_id'.add (continuous_pow 3)).neg.intervalIntegrable 0 y) hint_tan_int
      fun u hu ↦ by linarith [tan_le_self_add_cube_of_mem_Icc ⟨hu.1, hu.2.trans hx⟩]
  have hx4 : 0 ≤ x ^ 4 := by positivity
  rw [hsq] at hhi; rw [hsq, hpow4] at hlo
  exact ⟨by linarith, by linarith⟩

/-- Second-order asymptotic difference for
`Real.log (Real.cosh (r * θ_n)) - Real.log (Real.cosh θ_n)` as `θ_n → 0`. -/
theorem log_cosh_mul_sub_log_cosh_isLittleO (r : ℝ) {θ : ℕ → ℝ} (hθ : Tendsto θ atTop (𝓝 0)) :
    (fun n : ℕ ↦
      Real.log (Real.cosh (r * θ n)) - Real.log (Real.cosh (θ n)) -
        (r ^ 2 - 1) * (θ n) ^ 2 / 2) =o[atTop] (fun n : ℕ ↦ (θ n) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hsq0 : Tendsto (fun n : ℕ ↦ ((r ^ 4 + 1) / 2) * (θ n) ^ 2) atTop (𝓝 0) := by
    simpa using (hθ.pow 2).const_mul ((r ^ 4 + 1) / 2)
  filter_upwards [(tendsto_order.mp hsq0).2 ε hε] with n hn
  have hb1 := log_cosh_bounds (r * θ n)
  have hb2 := log_cosh_bounds (θ n)
  have herr : |Real.log (Real.cosh (r * θ n)) - Real.log (Real.cosh (θ n)) -
      (r ^ 2 - 1) * (θ n) ^ 2 / 2| ≤ ((r ^ 4 + 1) / 2) * (θ n) ^ 4 := by
    rw [abs_le]
    have hr2 : (r * θ n) ^ 2 = r ^ 2 * (θ n) ^ 2 := by ring
    have hr4 : (r * θ n) ^ 4 = r ^ 4 * (θ n) ^ 4 := by ring
    rw [hr2, hr4] at hb1
    constructor <;>
      linarith [hb1.1, hb1.2, hb2.1, hb2.2, show 0 ≤ (θ n) ^ 4 by positivity,
        show 0 ≤ r ^ 4 * (θ n) ^ 4 by positivity]
  simp only [Real.norm_eq_abs, abs_sq]
  calc |Real.log (Real.cosh (r * θ n)) - Real.log (Real.cosh (θ n)) -
        (r ^ 2 - 1) * (θ n) ^ 2 / 2|
      ≤ (((r ^ 4 + 1) / 2) * (θ n) ^ 2) * (θ n) ^ 2 := by linarith
    _ ≤ ε * (θ n) ^ 2 := mul_le_mul_of_nonneg_right hn.le (sq_nonneg _)

/-! ### 4. Logarithmic little-`o` asymptotics for hyperbolic generating products -/

private lemma abs_log_phiBlockClosedProd_sub_le {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    {a b : ℕ} (hab : a < b) :
    |Real.log (phiBlockClosedProd c a b θ) -
        (-2 * c * (Real.log (Real.cosh ((b : ℝ) * θ / 2)) -
          Real.log (Real.cosh ((a : ℝ) * θ / 2))))| ≤
      ((1 + c) ^ 2 / 2) * (b : ℝ) * θ ^ 2 + c * θ := by
  have hfactor_pos : ∀ i ∈ Finset.Ico a b,
      0 < 1 / (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)) := fun i _ ↦ by
    have ht1 : 0 < Real.tanh θ := tanh_pos_of_pos hθ
    have ht2 : 0 ≤ Real.tanh ((i : ℝ) * θ / 2) := tanh_nonneg_of_nonneg (by positivity)
    exact div_pos one_pos (by positivity)
  have hlog_exp : Real.log (phiBlockClosedProd c a b θ) =
      -((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ) -
        ∑ i ∈ Finset.Ico a b, Real.log (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)) := by
    rw [phiBlockClosedProd_def,
      Real.log_mul (pow_pos (inv_pos.mpr (Real.cosh_pos θ)) _).ne'
        (Finset.prod_pos hfactor_pos).ne',
      Real.log_pow, Real.log_inv, Real.log_prod fun i hi ↦ (hfactor_pos i hi).ne']
    simp only [one_div, Real.log_inv, Finset.sum_neg_distrib]; ring
  have hba_le : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.sub_le b a)
  have hterm1 : |-((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ)| ≤ (b : ℝ) * (θ ^ 2 / 2) := by
    have hlog_nn : 0 ≤ Real.log (Real.cosh θ) := Real.log_nonneg (Real.one_le_cosh θ)
    rw [abs_of_nonpos (by nlinarith)]; nlinarith [(log_cosh_bounds θ).2]
  set S_log := ∑ i ∈ Finset.Ico a b,
    Real.log (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2))
  set S_tanh := ∑ i ∈ Finset.Ico a b, (c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2))
  set S_lin := ∑ i ∈ Finset.Ico a b, (c * θ * Real.tanh ((i : ℝ) * θ / 2))
  set I_int := 2 * c * (Real.log (Real.cosh ((b : ℝ) * θ / 2)) -
    Real.log (Real.cosh ((a : ℝ) * θ / 2)))
  have hterm2 : |S_log - S_tanh| ≤ (b : ℝ) * (c ^ 2 * θ ^ 2 / 2) := by
    dsimp only [S_log, S_tanh]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ i ∈ Finset.Ico a b,
        |Real.log (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)) -
          c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)| ≤ c ^ 2 * θ ^ 2 / 2 := fun i _ ↦ by
      set xi := c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)
      have ht1 : 0 ≤ Real.tanh θ := (tanh_pos_of_pos hθ).le
      have ht2 : 0 ≤ Real.tanh ((i : ℝ) * θ / 2) := tanh_nonneg_of_nonneg (by positivity)
      have hxi0 : 0 ≤ xi := by positivity
      have hxi_le : xi ≤ c * θ := by
        dsimp only [xi]; rw [mul_assoc]
        calc c * (Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2))
            ≤ c * (θ * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (tanh_le_self_of_nonneg hθ.le) (tanh_le_one _) ht2 hθ.le) hc.le
          _ = c * θ := by ring
      exact (abs_log_one_add_sub_self_le hxi0).trans (by nlinarith)
    calc ∑ i ∈ Finset.Ico a b,
          |Real.log (1 + c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)) -
            c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2)|
        ≤ ∑ _i ∈ Finset.Ico a b, (c ^ 2 * θ ^ 2 / 2) := Finset.sum_le_sum hpt
      _ = ((b - a : ℕ) : ℝ) * (c ^ 2 * θ ^ 2 / 2) := by simp
      _ ≤ (b : ℝ) * (c ^ 2 * θ ^ 2 / 2) := mul_le_mul_of_nonneg_right hba_le (by positivity)
  have hterm3 : |S_tanh - S_lin| ≤ c * (b : ℝ) * θ ^ 2 := by
    dsimp only [S_tanh, S_lin]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ i ∈ Finset.Ico a b,
        |c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2) -
          c * θ * Real.tanh ((i : ℝ) * θ / 2)| ≤ c * θ ^ 2 := fun i _ ↦ by
      have heq : c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2) -
          c * θ * Real.tanh ((i : ℝ) * θ / 2) =
          -(c * ((θ - Real.tanh θ) * Real.tanh ((i : ℝ) * θ / 2))) := by ring
      have hd0 : 0 ≤ θ - Real.tanh θ := sub_nonneg.mpr (tanh_le_self_of_nonneg hθ.le)
      have ht2_0 : 0 ≤ Real.tanh ((i : ℝ) * θ / 2) := tanh_nonneg_of_nonneg (by positivity)
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      calc c * ((θ - Real.tanh θ) * Real.tanh ((i : ℝ) * θ / 2))
          ≤ c * (θ ^ 2 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (self_sub_tanh_le_sq_of_nonneg hθ.le) (tanh_le_one _)
              ht2_0 (by positivity)) hc.le
        _ = c * θ ^ 2 := by ring
    calc ∑ i ∈ Finset.Ico a b,
          |c * Real.tanh θ * Real.tanh ((i : ℝ) * θ / 2) -
            c * θ * Real.tanh ((i : ℝ) * θ / 2)|
        ≤ ∑ _i ∈ Finset.Ico a b, (c * θ ^ 2) := Finset.sum_le_sum hpt
      _ = ((b - a : ℕ) : ℝ) * (c * θ ^ 2) := by simp
      _ ≤ (b : ℝ) * (c * θ ^ 2) := mul_le_mul_of_nonneg_right hba_le (by positivity)
      _ = c * (b : ℝ) * θ ^ 2 := by ring
  have hterm4 : |S_lin - I_int| ≤ c * θ := by
    have her := tanh_integral_sub_sum_bounds (by positivity : 0 < θ / 2) hab
    have hint_eq : ∫ u in ((a : ℝ) * (θ / 2))..((b : ℝ) * (θ / 2)), Real.tanh u =
        Real.log (Real.cosh ((b : ℝ) * θ / 2)) - Real.log (Real.cosh ((a : ℝ) * θ / 2)) := by
      rw [show (a : ℝ) * (θ / 2) = (a : ℝ) * θ / 2 by ring,
        show (b : ℝ) * (θ / 2) = (b : ℝ) * θ / 2 by ring, integral_tanh]
    have hSlin_eq : S_lin =
        2 * c * ((θ / 2) * ∑ i ∈ Finset.Ico a b, Real.tanh ((i : ℝ) * (θ / 2))) := by
      dsimp only [S_lin]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (i : ℝ) * (θ / 2) = (i : ℝ) * θ / 2 by ring]; ring
    rw [hSlin_eq]; dsimp only [I_int]; rw [← hint_eq]
    have hdiff_eq :
        2 * c * ((θ / 2) * ∑ i ∈ Finset.Ico a b, Real.tanh ((i : ℝ) * (θ / 2))) -
          2 * c * (∫ u in ((a : ℝ) * (θ / 2))..((b : ℝ) * (θ / 2)), Real.tanh u) =
        -(2 * c * ((∫ u in ((a : ℝ) * (θ / 2))..((b : ℝ) * (θ / 2)), Real.tanh u) -
          (θ / 2) * ∑ i ∈ Finset.Ico a b, Real.tanh ((i : ℝ) * (θ / 2)))) := by ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) her.1)]
    nlinarith [her.2]
  rw [hlog_exp, show -2 * c * (Real.log (Real.cosh ((b : ℝ) * θ / 2)) -
      Real.log (Real.cosh ((a : ℝ) * θ / 2))) = -I_int by dsimp only [I_int]; ring,
    show -((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ) - S_log - (-I_int) =
      (-((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ)) - (S_log - S_tanh) -
        (S_tanh - S_lin) - (S_lin - I_int) by ring]
  have htri1 := abs_sub ((-((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ)) - (S_log - S_tanh) -
    (S_tanh - S_lin)) (S_lin - I_int)
  have htri2 := abs_sub ((-((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ)) - (S_log - S_tanh))
    (S_tanh - S_lin)
  have htri3 := abs_sub (-((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ)) (S_log - S_tanh)
  linarith [show (b : ℝ) * (θ ^ 2 / 2) + (b : ℝ) * (c ^ 2 * θ ^ 2 / 2) +
      c * (b : ℝ) * θ ^ 2 + c * θ = ((1 + c) ^ 2 / 2) * (b : ℝ) * θ ^ 2 + c * θ by ring]

private lemma abs_log_cosh_sub_self_le_log_two {u : ℝ} (hu : 0 ≤ u) :
    |Real.log (Real.cosh u) - u| ≤ Real.log 2 := by
  have hlo : Real.exp u / 2 ≤ Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
  have hhi : Real.cosh u ≤ Real.exp u := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
  have hlog_lo : u - Real.log 2 ≤ Real.log (Real.cosh u) := by
    have h := Real.log_le_log (by positivity) hlo
    rwa [Real.log_div (Real.exp_pos u).ne' two_ne_zero, Real.log_exp] at h
  have hlog_hi : Real.log (Real.cosh u) ≤ u := by
    have h := Real.log_le_log (Real.cosh_pos u) hhi; rwa [Real.log_exp] at h
  rw [abs_le]
  exact ⟨by linarith, by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]⟩

private lemma neg_two_mul_log_cosh_sub_neg_mul_isLittleO (c : ℝ) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) :
    (fun n : ℕ ↦ (-2 * c * Real.log (Real.cosh (μ n / 2))) - (-c * μ n)) =o[atTop] μ := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := 2 * |c| * Real.log 2)).div_atTop hμ_top)
    filter_upwards [hμ_top.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    rw [show (-2 * c * Real.log (Real.cosh (μ n / 2))) - (-c * μ n) =
        -2 * c * (Real.log (Real.cosh (μ n / 2)) - μ n / 2) by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_log_cosh_sub_self_le_log_two (by positivity))
      (by positivity)
  · filter_upwards [hμ_top.eventually_gt_atTop 0] with n hn h0; linarith

/-- Logarithmic little-`o` asymptotic expansion
`log (phiClosedProd c k (μ_k / k)) = -2 c log (cosh (μ_k / 2)) + o(μ_k)` when `μ_k → ∞` and
`μ_k = o(k)`. -/
theorem log_phiClosedProd_sub_two_mul_log_cosh_isLittleO {c : ℝ} (hc : 0 < c) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) (hμ_o : μ =o[atTop] (fun k : ℕ ↦ (k : ℝ))) :
    (fun k : ℕ ↦ Real.log (phiClosedProd c k (μ k / (k : ℝ))) -
      (-2 * c * Real.log (Real.cosh (μ k / 2)))) =o[atTop] μ := by
  have hbound_zero : Tendsto
      (fun k : ℕ ↦ ((1 + c) ^ 2 / 2) * (μ k / (k : ℝ)) + c / (k : ℝ)) atTop (𝓝 0) := by
    simpa using (hμ_o.tendsto_div_nhds_zero.const_mul ((1 + c) ^ 2 / 2)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [eventually_ge_atTop 1, hμ_top.eventually_gt_atTop 0] with k hk1 hμk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [phiClosedProd_eq_phiBlockClosedProd_zero c hk1, Real.norm_eq_abs, abs_div,
      abs_of_pos hμk, div_le_iff₀ hμk]
    have hb := abs_log_phiBlockClosedProd_sub_le hc (div_pos hμk hk_pos) hk1 (θ := μ k / (k : ℝ))
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.cosh_zero, Real.log_one, sub_zero] at hb
    rw [show (k : ℝ) * (μ k / (k : ℝ)) / 2 = μ k / 2 by field_simp [hk_pos.ne']] at hb
    calc |Real.log (phiBlockClosedProd c 0 k (μ k / (k : ℝ))) -
            -2 * c * Real.log (Real.cosh (μ k / 2))|
        ≤ ((1 + c) ^ 2 / 2) * (k : ℝ) * (μ k / (k : ℝ)) ^ 2 + c * (μ k / (k : ℝ)) := hb
      _ = (((1 + c) ^ 2 / 2) * (μ k / (k : ℝ)) + c / (k : ℝ)) * μ k := by
          field_simp [hk_pos.ne']
  · filter_upwards [hμ_top.eventually_gt_atTop 0] with k hμk h0; linarith

/-- Logarithmic linear asymptotic expansion
`log (phiClosedProd c k (μ_k / k)) = -c μ_k + o(μ_k)` when `μ_k → ∞` and `μ_k = o(k)`. -/
theorem log_phiClosedProd_add_mul_isLittleO {c : ℝ} (hc : 0 < c) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) (hμ_o : μ =o[atTop] (fun k : ℕ ↦ (k : ℝ))) :
    (fun k : ℕ ↦ Real.log (phiClosedProd c k (μ k / (k : ℝ))) - (-c * μ k)) =o[atTop] μ := by
  convert (log_phiClosedProd_sub_two_mul_log_cosh_isLittleO hc hμ_top hμ_o).add
    (neg_two_mul_log_cosh_sub_neg_mul_isLittleO c hμ_top) using 1
  ext k; ring

private lemma strictMonoOn_ge_id {k : ℕ → ℕ} (hk_mono : StrictMonoOn k (Set.Ici 1))
    (hk_pos : ∀ n ≥ 1, 1 ≤ k n) {n : ℕ} (hn : 1 ≤ n) :
    n ≤ k n := by
  induction n, hn using Nat.le_induction with
  | base => exact hk_pos 1 le_rfl
  | succ m hm ih =>
    have hlt : k m < k (m + 1) := hk_mono hm (Nat.le_succ_of_le hm) (Nat.lt_succ_self m)
    omega

/-- Block logarithmic little-`o` asymptotic expansion
`log (phiBlockClosedProd c k_{n-1} k_n (μ_n / k_n)) = -2 c log (cosh (μ_n / 2)) + o(μ_n)` for a
strictly increasing positive integer sequence `k_n` and positive sequence `μ_n → ∞` with
`μ_n = o(k_n)` and `k_{n-1} μ_n / k_n → 0`. -/
theorem log_phiBlockClosedProd_sub_two_mul_log_cosh_isLittleO {c : ℝ} (hc : 0 < c)
    {k : ℕ → ℕ} (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0)) :
    (fun n : ℕ ↦ Real.log (phiBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) -
      (-2 * c * Real.log (Real.cosh (μ n / 2)))) =o[atTop] μ := by
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast strictMonoOn_ge_id hk_mono hk_pos hn
  have hprev_log : Tendsto
      (fun n : ℕ ↦ 2 * c * Real.log (Real.cosh (((k (n - 1) : ℝ) * μ n / (k n : ℝ)) / 2)) / μ n)
      atTop (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ ↦ 2 * c * Real.log (Real.cosh (u / 2))) :=
      continuous_const.mul
        ((Real.continuous_cosh.comp (continuous_id'.div_const 2)).log fun _ ↦
          (Real.cosh_pos _).ne')
    have h0 : 2 * c * Real.log (Real.cosh ((0 : ℝ) / 2)) = 0 := by simp
    exact ((h0 ▸ (hcont.tendsto 0).comp hμ_prev)).div_atTop hμ_top
  have hbound_zero : Tendsto
      (fun n : ℕ ↦ ((1 + c) ^ 2 / 2) * (μ n / (k n : ℝ)) + c / (k n : ℝ) +
        2 * c * Real.log (Real.cosh (((k (n - 1) : ℝ) * μ n / (k n : ℝ)) / 2)) / μ n)
      atTop (𝓝 0) := by
    simpa using ((hμ_o.tendsto_div_nhds_zero.const_mul ((1 + c) ^ 2 / 2)).add
      (tendsto_const_nhds.div_atTop hk_top)).add hprev_log
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : 1 ≤ n := by omega
    have hlt_k : k (n - 1) < k n := hk_mono (by omega : 1 ≤ n - 1) hn1 (by omega)
    have hkn_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (hk_pos n hn1)
    have hμn_pos : 0 < μ n := hμ_pos n hn2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμn_pos, div_le_iff₀ hμn_pos]
    have hb := abs_log_phiBlockClosedProd_sub_le hc (div_pos hμn_pos hkn_pos) hlt_k
      (θ := μ n / (k n : ℝ))
    rw [show (k n : ℝ) * (μ n / (k n : ℝ)) / 2 = μ n / 2 by field_simp [hkn_pos.ne'],
      show (k (n - 1) : ℝ) * (μ n / (k n : ℝ)) / 2 =
        ((k (n - 1) : ℝ) * μ n / (k n : ℝ)) / 2 by ring] at hb
    set L_prev := 2 * c * Real.log (Real.cosh (((k (n - 1) : ℝ) * μ n / (k n : ℝ)) / 2))
    set D_blk := Real.log (phiBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) -
      (-2 * c * (Real.log (Real.cosh (μ n / 2)) -
        Real.log (Real.cosh (((k (n - 1) : ℝ) * μ n / (k n : ℝ)) / 2))))
    have hL_nn : 0 ≤ L_prev := mul_nonneg (by positivity) (Real.log_nonneg (Real.one_le_cosh _))
    rw [show Real.log (phiBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) -
          (-2 * c * Real.log (Real.cosh (μ n / 2))) = D_blk + L_prev by
      dsimp only [D_blk, L_prev]; ring]
    calc |D_blk + L_prev| ≤ |D_blk| + |L_prev| := abs_add_le _ _
      _ ≤ (((1 + c) ^ 2 / 2) * (k n : ℝ) * (μ n / (k n : ℝ)) ^ 2 +
            c * (μ n / (k n : ℝ))) + L_prev := by rw [abs_of_nonneg hL_nn]; linarith
      _ = (((1 + c) ^ 2 / 2) * (μ n / (k n : ℝ)) + c / (k n : ℝ) + L_prev / μ n) * μ n := by
          field_simp [hkn_pos.ne', hμn_pos.ne']
  · filter_upwards [eventually_ge_atTop 2] with n hn2 h0; linarith [hμ_pos n hn2]

/-- Block logarithmic linear asymptotic expansion
`log (phiBlockClosedProd c k_{n-1} k_n (μ_n / k_n)) = -c μ_n + o(μ_n)` under the block growth
conditions. -/
theorem log_phiBlockClosedProd_add_mul_isLittleO {c : ℝ} (hc : 0 < c)
    {k : ℕ → ℕ} (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n : ℕ ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0)) :
    (fun n : ℕ ↦ Real.log (phiBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) -
      (-c * μ n)) =o[atTop] μ := by
  convert (log_phiBlockClosedProd_sub_two_mul_log_cosh_isLittleO
    hc hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev).add
    (neg_two_mul_log_cosh_sub_neg_mul_isLittleO c hμ_top) using 1
  ext n; ring

/-! ### 5. Subsequence and iterated-logarithm asymptotics -/

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private lemma ll_self_pow_bounds {n : ℕ} (hn : 3 ≤ n) :
    Real.log (n : ℝ) ≤ Real.log (Real.log ((n ^ n : ℕ) : ℝ)) ∧
      Real.log (Real.log ((n ^ n : ℕ) : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he3 : Real.exp 1 < (n : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) hn_pos]
  rw [Nat.cast_pow, Real.log_pow]
  refine ⟨Real.log_le_log hn_pos (le_mul_of_one_le_right hn_pos.le hlog_gt1.le), ?_⟩
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
  calc Real.log ((n : ℝ) * Real.log (n : ℝ))
      ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num

/-- The sequence `n ↦ n ^ n` is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictMonoOn_self_pow : StrictMonoOn (fun n : ℕ ↦ n ^ n) (Set.Ici 1) := by
  intro a ha b _hb hab
  have ha1 : 1 ≤ a := ha
  exact (Nat.pow_le_pow_left hab.le a).trans_lt (Nat.pow_lt_pow_right (by omega) hab)

/-- As `n → ∞`, `log (log (n ^ n)) / log n → 1`. -/
theorem tendsto_ll_self_pow_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n ^ n : ℕ) : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ 1 + Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_log_div_self_atTop.comp hlog_top)
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  rw [Nat.cast_pow, Real.log_pow, Real.log_mul (by positivity) hlog_pos.ne']
  field_simp [hlog_pos.ne']

/-- The iterated logarithm `log (log (n ^ n))` tends to `+∞` as `n → ∞`. -/
theorem tendsto_ll_self_pow_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n ^ n : ℕ) : ℝ))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (ll_self_pow_bounds hn).1

/-- As `n → ∞`, `((n - 1) ^ (n - 1)) * log (log (n ^ n)) / (n ^ n) → 0`. -/
theorem tendsto_self_pow_prev_mul_ll_div :
    Tendsto (fun n : ℕ ↦
      ((n - 1) ^ (n - 1) : ℝ) * Real.log (Real.log ((n ^ n : ℕ) : ℝ)) / ((n ^ n : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop).const_mul 2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hll_nn : 0 ≤ Real.log (Real.log ((n ^ n : ℕ) : ℝ)) :=
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))).trans (ll_self_pow_bounds hn).1
    have hnm1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpow_nn : (0 : ℝ) ≤ ((n : ℝ) - 1) ^ (n - 1) := pow_nonneg hnm1 _
    positivity
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hll_nn : 0 ≤ Real.log (Real.log ((n ^ n : ℕ) : ℝ)) :=
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))).trans (ll_self_pow_bounds hn).1
    have hcast : ((n : ℝ) - 1) ^ (n - 1) = (((n - 1) ^ (n - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have hratio : ((n : ℝ) - 1) ^ (n - 1) / ((n ^ n : ℕ) : ℝ) ≤ 1 / (n : ℝ) := by
      rw [hcast]
      have hp_nat : (n - 1) ^ (n - 1) * n ≤ n ^ n := by
        calc (n - 1) ^ (n - 1) * n
            ≤ n ^ (n - 1) * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by omega) _)
          _ = n ^ (n - 1 + 1) := (Nat.pow_succ n (n - 1)).symm
          _ = n ^ n := by congr 1; omega
      have hp_real : (((n - 1) ^ (n - 1) : ℕ) : ℝ) * (n : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by
        exact_mod_cast hp_nat
      have hnn_pos : (0 : ℝ) < ((n ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow]; positivity
      rw [div_le_div_iff₀ hnn_pos hn_pos]; linarith
    calc ((n : ℝ) - 1) ^ (n - 1) * Real.log (Real.log ((n ^ n : ℕ) : ℝ)) / ((n ^ n : ℕ) : ℝ)
        = (((n : ℝ) - 1) ^ (n - 1) / ((n ^ n : ℕ) : ℝ)) *
            Real.log (Real.log ((n ^ n : ℕ) : ℝ)) := by ring
      _ ≤ (1 / (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul hratio (ll_self_pow_bounds hn).2 hll_nn (by positivity)
      _ = 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring

/-- As `n → ∞`, `(((n - 1) ^ (n - 1)) / (n ^ n)) ^ 2 * (log (log (n ^ n))) ^ 2 → 0`. -/
theorem tendsto_self_pow_prev_sq_mul_ll_sq_div :
    Tendsto (fun n : ℕ ↦
      (((n - 1) ^ (n - 1) : ℝ) / ((n ^ n : ℕ) : ℝ)) ^ 2 *
        (Real.log (Real.log ((n ^ n : ℕ) : ℝ))) ^ 2)
      atTop (𝓝 0) := by
  have h := tendsto_self_pow_prev_mul_ll_div.pow 2
  simp only [zero_pow (by norm_num : 2 ≠ 0)] at h
  exact h.congr fun n ↦ by ring

/-- The iterated logarithm `log (log (n ^ n))` is `o(n ^ n)` as `n → ∞`. -/
theorem ll_self_pow_isLittleO_self_pow :
    (fun n : ℕ ↦ Real.log (Real.log ((n ^ n : ℕ) : ℝ))) =o[atTop]
      (fun n : ℕ ↦ ((n ^ n : ℕ) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' ?_ tendsto_self_pow_prev_mul_ll_div
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hll_nn : 0 ≤ Real.log (Real.log ((n ^ n : ℕ) : ℝ)) :=
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))).trans (ll_self_pow_bounds hn).1
    have hp1 : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ (n - 1) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact one_le_pow₀ (by linarith)
    have hnn_pos : (0 : ℝ) < ((n ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hll_nn hnn_pos.le)]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hll_nn hp1) hnn_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hpos : (0 : ℝ) < ((n ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow]; positivity
    linarith

end Papers.arxiv_2610_36790
