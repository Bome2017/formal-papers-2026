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

public import Papers.arxiv_2610_36790.AnalyticEstimates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Half-Line Hyperbolic Generating Product Asymptotics

This module develops the closed-form hyperbolic generating products and logarithmic little-`o`
asymptotics for the hitting times of a once-reinforced random walk on `ℤ₊` reflected at `0`,
where the factors `tanh (j * θ)` replace `tanh (i * θ / 2)` from the two-sided walk on `ℤ`:

1. Closed-form hyperbolic full and block products `phiHalfLineClosedProd` and
   `phiHalfLineBlockClosedProd`, together with step-recursion identities and positivity.
2. Logarithmic little-`o` asymptotics `log (phiHalfLineClosedProd c n (μ_n / n)) =
   -c * log (cosh μ_n) + o(μ_n) = -c * μ_n + o(μ_n)` and the corresponding block asymptotics
   along strictly increasing sequences `k_n` with `μ_n → ∞`, `μ_n = o(k_n)`, and
   `k_{n-1} μ_n / k_n → 0`, yielding the same leading small-deviation slope `-c * μ_n` as on `ℤ`.

## Main declarations

* `Papers.arxiv_2610_36790.phiHalfLineClosedProd`,
  `Papers.arxiv_2610_36790.phiHalfLineBlockClosedProd`: closed-form hyperbolic full and block
  generating products for the reflected half-line walk.
* `Papers.arxiv_2610_36790.phiHalfLineClosedProd_pos`,
  `Papers.arxiv_2610_36790.phiHalfLineBlockClosedProd_pos`,
  `Papers.arxiv_2610_36790.phiHalfLineClosedProd_eq_phiHalfLineBlockClosedProd_zero`: positivity
  and zero-based block identification.
* `Papers.arxiv_2610_36790.log_phiHalfLineClosedProd_sub_mul_log_cosh_isLittleO`,
  `Papers.arxiv_2610_36790.log_phiHalfLineClosedProd_add_mul_isLittleO`,
  `Papers.arxiv_2610_36790.log_phiHalfLineBlockClosedProd_sub_mul_log_cosh_isLittleO`,
  `Papers.arxiv_2610_36790.log_phiHalfLineBlockClosedProd_add_mul_isLittleO`: logarithmic
  little-`o` asymptotics for full and block half-line hyperbolic products.

## Source correspondence

* Remark 1.2 / 1.4 (`\label{rem-1.2}`, `LIL-ORRW-Hu-Song-Wang-10-27.tex:233-244`) and
  Remark 2.3 (`\label{rem-2.3}`, Equation `\eqref{2.5}`, `LIL-ORRW-Hu-Song-Wang-10-27.tex:324-345`)
  of `arXiv:2610.36790v1` (proved under standard Lean axioms).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36790

open Asymptotics Filter Finset MeasureTheory Set Topology
open scoped BigOperators

/-! ### 1. Half-line closed-form hyperbolic products and positivity -/

/-- Closed-form hyperbolic product `(cosh θ)⁻¹ ^ n * ∏_{1 ≤ j < n} (1 + c tanh θ tanh (j θ))⁻¹`
associated with the hitting-time generating function at level `n` on the half-line. -/
noncomputable def phiHalfLineClosedProd (c : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  (Real.cosh θ)⁻¹ ^ n *
    ∏ j ∈ Finset.Ico 1 n, (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)))

/-- Closed-form half-line hyperbolic block product over an index interval `[a, b)`:
`(cosh θ)⁻¹ ^ (b - a) * ∏_{a ≤ j < b} (1 + c tanh θ tanh (j θ))⁻¹`. -/
noncomputable def phiHalfLineBlockClosedProd (c : ℝ) (a b : ℕ) (θ : ℝ) : ℝ :=
  (Real.cosh θ)⁻¹ ^ (b - a) *
    ∏ j ∈ Finset.Ico a b, (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)))

theorem phiHalfLineClosedProd_def (c : ℝ) (n : ℕ) (θ : ℝ) :
    phiHalfLineClosedProd c n θ =
      (Real.cosh θ)⁻¹ ^ n *
        ∏ j ∈ Finset.Ico 1 n, (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ))) := by
  rfl

theorem phiHalfLineBlockClosedProd_def (c : ℝ) (a b : ℕ) (θ : ℝ) :
    phiHalfLineBlockClosedProd c a b θ =
      (Real.cosh θ)⁻¹ ^ (b - a) *
        ∏ j ∈ Finset.Ico a b, (1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ))) := by
  rfl

@[simp]
theorem phiHalfLineClosedProd_zero (c θ : ℝ) : phiHalfLineClosedProd c 0 θ = 1 := by
  simp [phiHalfLineClosedProd]

@[simp]
theorem phiHalfLineClosedProd_one (c θ : ℝ) :
    phiHalfLineClosedProd c 1 θ = (Real.cosh θ)⁻¹ := by
  simp [phiHalfLineClosedProd]

@[simp]
theorem phiHalfLineBlockClosedProd_self (c : ℝ) (a : ℕ) (θ : ℝ) :
    phiHalfLineBlockClosedProd c a a θ = 1 := by
  simp [phiHalfLineBlockClosedProd]

/-- Step recursion for `phiHalfLineClosedProd` from level `n ≥ 1` to `n + 1`. -/
theorem phiHalfLineClosedProd_succ (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    phiHalfLineClosedProd c (n + 1) θ =
      phiHalfLineClosedProd c n θ *
        ((Real.cosh θ)⁻¹ / (1 + c * Real.tanh θ * Real.tanh ((n : ℝ) * θ))) := by
  rw [phiHalfLineClosedProd_def, phiHalfLineClosedProd_def, pow_succ,
    Finset.prod_Ico_succ_top hn]
  ring

/-- Step recursion for `phiHalfLineBlockClosedProd` at the upper endpoint when `a ≤ b`. -/
theorem phiHalfLineBlockClosedProd_succ_right (c : ℝ) {a b : ℕ} (hab : a ≤ b) (θ : ℝ) :
    phiHalfLineBlockClosedProd c a (b + 1) θ =
      phiHalfLineBlockClosedProd c a b θ *
        ((Real.cosh θ)⁻¹ / (1 + c * Real.tanh θ * Real.tanh ((b : ℝ) * θ))) := by
  rw [phiHalfLineBlockClosedProd_def, phiHalfLineBlockClosedProd_def, Nat.sub_add_comm hab,
    pow_succ, Finset.prod_Ico_succ_top hab]
  ring

/-- Identification of `phiHalfLineClosedProd c n θ` with `phiHalfLineBlockClosedProd c 0 n θ`. -/
theorem phiHalfLineClosedProd_eq_phiHalfLineBlockClosedProd_zero (c : ℝ) (n : ℕ) (θ : ℝ) :
    phiHalfLineClosedProd c n θ = phiHalfLineBlockClosedProd c 0 n θ := by
  rcases n with _ | n
  · simp
  · rw [phiHalfLineClosedProd_def, phiHalfLineBlockClosedProd_def, Nat.sub_zero]
    congr 1
    have h0 : Finset.Ico 0 (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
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

/-- Positivity of `phiHalfLineBlockClosedProd c a b θ` for `c > 0` and `θ > 0`. -/
theorem phiHalfLineBlockClosedProd_pos {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (a b : ℕ) :
    0 < phiHalfLineBlockClosedProd c a b θ := by
  rw [phiHalfLineBlockClosedProd_def]
  refine mul_pos (pow_pos (inv_pos.mpr (Real.cosh_pos θ)) _) (Finset.prod_pos fun j _ ↦ ?_)
  have ht1 : 0 < Real.tanh θ := tanh_pos_of_pos hθ
  have ht2 : 0 ≤ Real.tanh ((j : ℝ) * θ) := tanh_nonneg_of_nonneg (by positivity)
  exact div_pos one_pos (by positivity)

/-- Positivity of `phiHalfLineClosedProd c n θ` for `c > 0` and `θ > 0`. -/
theorem phiHalfLineClosedProd_pos {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (n : ℕ) :
    0 < phiHalfLineClosedProd c n θ := by
  rw [phiHalfLineClosedProd_eq_phiHalfLineBlockClosedProd_zero]
  exact phiHalfLineBlockClosedProd_pos hc hθ 0 n

/-! ### 2. Elementary calculus bounds and block error estimate -/

private lemma hasDerivAt_tanh_local (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have heq : Real.sinh / Real.cosh = Real.tanh :=
    funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
  rw [heq] at h
  convert h using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']; linarith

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
    (fun u ↦ 2 * u - (1 - 1 / Real.cosh u ^ 2)) (by simp)
    (fun u _ ↦ ?_) (fun u hu ↦ ?_) hx
  · have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact hp.sub ((hasDerivAt_id u).sub (hasDerivAt_tanh_local u))
  · rw [one_sub_inv_cosh_sq]
    nlinarith [tanh_nonneg_of_nonneg hu, tanh_le_one u, tanh_le_self_of_nonneg hu]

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

private lemma abs_log_phiHalfLineBlockClosedProd_sub_le {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    {a b : ℕ} (hab : a < b) :
    |Real.log (phiHalfLineBlockClosedProd c a b θ) -
        (-c * (Real.log (Real.cosh ((b : ℝ) * θ)) -
          Real.log (Real.cosh ((a : ℝ) * θ))))| ≤
      ((1 + c) ^ 2 / 2) * (b : ℝ) * θ ^ 2 + c * θ := by
  have hfactor_pos : ∀ j ∈ Finset.Ico a b,
      0 < 1 / (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)) := fun j _ ↦ by
    have ht1 : 0 < Real.tanh θ := tanh_pos_of_pos hθ
    have ht2 : 0 ≤ Real.tanh ((j : ℝ) * θ) := tanh_nonneg_of_nonneg (by positivity)
    exact div_pos one_pos (by positivity)
  have hlog_exp : Real.log (phiHalfLineBlockClosedProd c a b θ) =
      -((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ) -
        ∑ j ∈ Finset.Ico a b, Real.log (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)) := by
    rw [phiHalfLineBlockClosedProd_def,
      Real.log_mul (pow_pos (inv_pos.mpr (Real.cosh_pos θ)) _).ne'
        (Finset.prod_pos hfactor_pos).ne',
      Real.log_pow, Real.log_inv, Real.log_prod fun j hj ↦ (hfactor_pos j hj).ne']
    simp only [one_div, Real.log_inv, Finset.sum_neg_distrib]; ring
  have hba_le : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (Nat.sub_le b a)
  have hterm1 : |-((b - a : ℕ) : ℝ) * Real.log (Real.cosh θ)| ≤ (b : ℝ) * (θ ^ 2 / 2) := by
    have hlog_nn : 0 ≤ Real.log (Real.cosh θ) := Real.log_nonneg (Real.one_le_cosh θ)
    rw [abs_of_nonpos (by nlinarith)]; nlinarith [(log_cosh_bounds θ).2]
  set S_log := ∑ j ∈ Finset.Ico a b,
    Real.log (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ))
  set S_tanh := ∑ j ∈ Finset.Ico a b, (c * Real.tanh θ * Real.tanh ((j : ℝ) * θ))
  set S_lin := ∑ j ∈ Finset.Ico a b, (c * θ * Real.tanh ((j : ℝ) * θ))
  set I_int := c * (Real.log (Real.cosh ((b : ℝ) * θ)) - Real.log (Real.cosh ((a : ℝ) * θ)))
  have hterm2 : |S_log - S_tanh| ≤ (b : ℝ) * (c ^ 2 * θ ^ 2 / 2) := by
    dsimp only [S_log, S_tanh]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ j ∈ Finset.Ico a b,
        |Real.log (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)) -
          c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)| ≤ c ^ 2 * θ ^ 2 / 2 := fun j _ ↦ by
      set xj := c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)
      have ht1 : 0 ≤ Real.tanh θ := (tanh_pos_of_pos hθ).le
      have ht2 : 0 ≤ Real.tanh ((j : ℝ) * θ) := tanh_nonneg_of_nonneg (by positivity)
      have hxj0 : 0 ≤ xj := by positivity
      have hxj_le : xj ≤ c * θ := by
        dsimp only [xj]; rw [mul_assoc]
        calc c * (Real.tanh θ * Real.tanh ((j : ℝ) * θ))
            ≤ c * (θ * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (tanh_le_self_of_nonneg hθ.le) (tanh_le_one _) ht2 hθ.le) hc.le
          _ = c * θ := by ring
      exact (abs_log_one_add_sub_self_le hxj0).trans (by nlinarith)
    calc ∑ j ∈ Finset.Ico a b,
          |Real.log (1 + c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)) -
            c * Real.tanh θ * Real.tanh ((j : ℝ) * θ)|
        ≤ ∑ _j ∈ Finset.Ico a b, (c ^ 2 * θ ^ 2 / 2) := Finset.sum_le_sum hpt
      _ = ((b - a : ℕ) : ℝ) * (c ^ 2 * θ ^ 2 / 2) := by simp
      _ ≤ (b : ℝ) * (c ^ 2 * θ ^ 2 / 2) := mul_le_mul_of_nonneg_right hba_le (by positivity)
  have hterm3 : |S_tanh - S_lin| ≤ c * (b : ℝ) * θ ^ 2 := by
    dsimp only [S_tanh, S_lin]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ j ∈ Finset.Ico a b,
        |c * Real.tanh θ * Real.tanh ((j : ℝ) * θ) -
          c * θ * Real.tanh ((j : ℝ) * θ)| ≤ c * θ ^ 2 := fun j _ ↦ by
      have heq : c * Real.tanh θ * Real.tanh ((j : ℝ) * θ) -
          c * θ * Real.tanh ((j : ℝ) * θ) =
          -(c * ((θ - Real.tanh θ) * Real.tanh ((j : ℝ) * θ))) := by ring
      have hd0 : 0 ≤ θ - Real.tanh θ := sub_nonneg.mpr (tanh_le_self_of_nonneg hθ.le)
      have ht2_0 : 0 ≤ Real.tanh ((j : ℝ) * θ) := tanh_nonneg_of_nonneg (by positivity)
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      calc c * ((θ - Real.tanh θ) * Real.tanh ((j : ℝ) * θ))
          ≤ c * (θ ^ 2 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (self_sub_tanh_le_sq_of_nonneg hθ.le) (tanh_le_one _)
              ht2_0 (by positivity)) hc.le
        _ = c * θ ^ 2 := by ring
    calc ∑ j ∈ Finset.Ico a b,
          |c * Real.tanh θ * Real.tanh ((j : ℝ) * θ) -
            c * θ * Real.tanh ((j : ℝ) * θ)|
        ≤ ∑ _j ∈ Finset.Ico a b, (c * θ ^ 2) := Finset.sum_le_sum hpt
      _ = ((b - a : ℕ) : ℝ) * (c * θ ^ 2) := by simp
      _ ≤ (b : ℝ) * (c * θ ^ 2) := mul_le_mul_of_nonneg_right hba_le (by positivity)
      _ = c * (b : ℝ) * θ ^ 2 := by ring
  have hterm4 : |S_lin - I_int| ≤ c * θ := by
    have her := tanh_integral_sub_sum_bounds hθ hab
    have hint_eq : ∫ u in ((a : ℝ) * θ)..((b : ℝ) * θ), Real.tanh u =
        Real.log (Real.cosh ((b : ℝ) * θ)) - Real.log (Real.cosh ((a : ℝ) * θ)) :=
      integral_tanh _ _
    have hSlin_eq : S_lin = c * (θ * ∑ j ∈ Finset.Ico a b, Real.tanh ((j : ℝ) * θ)) := by
      dsimp only [S_lin]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hSlin_eq]; dsimp only [I_int]; rw [← hint_eq]
    have hdiff_eq :
        c * (θ * ∑ j ∈ Finset.Ico a b, Real.tanh ((j : ℝ) * θ)) -
          c * (∫ u in ((a : ℝ) * θ)..((b : ℝ) * θ), Real.tanh u) =
        -(c * ((∫ u in ((a : ℝ) * θ)..((b : ℝ) * θ), Real.tanh u) -
          θ * ∑ j ∈ Finset.Ico a b, Real.tanh ((j : ℝ) * θ))) := by ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg hc.le her.1)]
    nlinarith [her.2]
  rw [hlog_exp, show -c * (Real.log (Real.cosh ((b : ℝ) * θ)) -
      Real.log (Real.cosh ((a : ℝ) * θ))) = -I_int by dsimp only [I_int]; ring,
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

/-! ### 3. Logarithmic little-`o` asymptotics for half-line hyperbolic products -/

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

private lemma neg_mul_log_cosh_sub_neg_mul_isLittleO (c : ℝ) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) :
    (fun n : ℕ ↦ (-c * Real.log (Real.cosh (μ n))) - (-c * μ n)) =o[atTop] μ := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := |c| * Real.log 2)).div_atTop hμ_top)
    filter_upwards [hμ_top.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    rw [show (-c * Real.log (Real.cosh (μ n))) - (-c * μ n) =
        -c * (Real.log (Real.cosh (μ n)) - μ n) by ring,
      abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_log_cosh_sub_self_le_log_two hn.le) (abs_nonneg c)
  · filter_upwards [hμ_top.eventually_gt_atTop 0] with n hn h0; linarith

private lemma strictMonoOn_ge_id {k : ℕ → ℕ} (hk_mono : StrictMonoOn k (Set.Ici 1))
    (hk_pos : ∀ n ≥ 1, 1 ≤ k n) {n : ℕ} (hn : 1 ≤ n) :
    n ≤ k n := by
  induction n, hn using Nat.le_induction with
  | base => exact hk_pos 1 le_rfl
  | succ m hm ih =>
    have hlt : k m < k (m + 1) := hk_mono hm (Nat.le_succ_of_le hm) (Nat.lt_succ_self m)
    omega

/-- Logarithmic little-`o` asymptotic expansion
`log (phiHalfLineClosedProd c n (μ_n / n)) = -c log (cosh μ_n) + o(μ_n)` when `μ_n → ∞` and
`μ_n = o(n)`. -/
theorem log_phiHalfLineClosedProd_sub_mul_log_cosh_isLittleO {c : ℝ} (hc : 0 < c) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ Real.log (phiHalfLineClosedProd c n (μ n / (n : ℝ))) -
      (-c * Real.log (Real.cosh (μ n)))) =o[atTop] μ := by
  have hbound_zero : Tendsto
      (fun n : ℕ ↦ ((1 + c) ^ 2 / 2) * (μ n / (n : ℝ)) + c / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hμ_o.tendsto_div_nhds_zero.const_mul ((1 + c) ^ 2 / 2)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [eventually_ge_atTop 1, hμ_top.eventually_gt_atTop 0] with n hn1 hμn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [phiHalfLineClosedProd_eq_phiHalfLineBlockClosedProd_zero c n, Real.norm_eq_abs, abs_div,
      abs_of_pos hμn, div_le_iff₀ hμn]
    have hb := abs_log_phiHalfLineBlockClosedProd_sub_le hc (div_pos hμn hn_pos) hn1
      (θ := μ n / (n : ℝ))
    simp only [Nat.cast_zero, zero_mul, Real.cosh_zero, Real.log_one, sub_zero] at hb
    rw [show (n : ℝ) * (μ n / (n : ℝ)) = μ n by field_simp [hn_pos.ne']] at hb
    calc |Real.log (phiHalfLineBlockClosedProd c 0 n (μ n / (n : ℝ))) -
            -c * Real.log (Real.cosh (μ n))|
        ≤ ((1 + c) ^ 2 / 2) * (n : ℝ) * (μ n / (n : ℝ)) ^ 2 + c * (μ n / (n : ℝ)) := hb
      _ = (((1 + c) ^ 2 / 2) * (μ n / (n : ℝ)) + c / (n : ℝ)) * μ n := by
          field_simp [hn_pos.ne']
  · filter_upwards [hμ_top.eventually_gt_atTop 0] with n hμn h0; linarith

/-- Logarithmic linear asymptotic expansion
`log (phiHalfLineClosedProd c n (μ_n / n)) + c μ_n = o(μ_n)` when `μ_n → ∞` and `μ_n = o(n)`. -/
theorem log_phiHalfLineClosedProd_add_mul_isLittleO {c : ℝ} (hc : 0 < c) {μ : ℕ → ℝ}
    (hμ_top : Tendsto μ atTop atTop) (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ Real.log (phiHalfLineClosedProd c n (μ n / (n : ℝ))) + c * μ n) =o[atTop] μ := by
  convert (log_phiHalfLineClosedProd_sub_mul_log_cosh_isLittleO hc hμ_top hμ_o).add
    (neg_mul_log_cosh_sub_neg_mul_isLittleO c hμ_top) using 1
  ext n; ring

/-- Block logarithmic little-`o` asymptotic expansion
`log (phiHalfLineBlockClosedProd c k_{n-1} k_n (μ_n / k_n)) = -c log (cosh μ_n) + o(μ_n)` for a
strictly increasing positive integer sequence `k_n` and positive sequence `μ_n → ∞` with
`μ_n = o(k_n)` and `k_{n-1} μ_n / k_n → 0`. -/
theorem log_phiHalfLineBlockClosedProd_sub_mul_log_cosh_isLittleO {c : ℝ} (hc : 0 < c)
    {k : ℕ → ℕ} (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0)) :
    (fun n : ℕ ↦
      Real.log (phiHalfLineBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) -
        (-c * Real.log (Real.cosh (μ n)))) =o[atTop] μ := by
  have hk_top : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast strictMonoOn_ge_id hk_mono hk_pos hn
  have hprev_log : Tendsto
      (fun n : ℕ ↦ c * Real.log (Real.cosh ((k (n - 1) : ℝ) * μ n / (k n : ℝ))) / μ n)
      atTop (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ ↦ c * Real.log (Real.cosh u)) :=
      continuous_const.mul (Real.continuous_cosh.log fun _ ↦ (Real.cosh_pos _).ne')
    have h0 : c * Real.log (Real.cosh 0) = 0 := by simp
    exact ((h0 ▸ (hcont.tendsto 0).comp hμ_prev)).div_atTop hμ_top
  have hbound_zero : Tendsto
      (fun n : ℕ ↦ ((1 + c) ^ 2 / 2) * (μ n / (k n : ℝ)) + c / (k n : ℝ) +
        c * Real.log (Real.cosh ((k (n - 1) : ℝ) * μ n / (k n : ℝ))) / μ n)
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
    have hb := abs_log_phiHalfLineBlockClosedProd_sub_le hc (div_pos hμn_pos hkn_pos) hlt_k
      (θ := μ n / (k n : ℝ))
    rw [show (k n : ℝ) * (μ n / (k n : ℝ)) = μ n by field_simp [hkn_pos.ne'],
      show (k (n - 1) : ℝ) * (μ n / (k n : ℝ)) =
        (k (n - 1) : ℝ) * μ n / (k n : ℝ) by ring] at hb
    set L_prev := c * Real.log (Real.cosh ((k (n - 1) : ℝ) * μ n / (k n : ℝ)))
    set D_blk := Real.log (phiHalfLineBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) -
      (-c * (Real.log (Real.cosh (μ n)) -
        Real.log (Real.cosh ((k (n - 1) : ℝ) * μ n / (k n : ℝ)))))
    have hL_nn : 0 ≤ L_prev := mul_nonneg hc.le (Real.log_nonneg (Real.one_le_cosh _))
    rw [show Real.log (phiHalfLineBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) -
          (-c * Real.log (Real.cosh (μ n))) = D_blk + L_prev by
      dsimp only [D_blk, L_prev]; ring]
    calc |D_blk + L_prev| ≤ |D_blk| + |L_prev| := abs_add_le _ _
      _ ≤ (((1 + c) ^ 2 / 2) * (k n : ℝ) * (μ n / (k n : ℝ)) ^ 2 +
            c * (μ n / (k n : ℝ))) + L_prev := by rw [abs_of_nonneg hL_nn]; linarith
      _ = (((1 + c) ^ 2 / 2) * (μ n / (k n : ℝ)) + c / (k n : ℝ) + L_prev / μ n) * μ n := by
          field_simp [hkn_pos.ne', hμn_pos.ne']
  · filter_upwards [eventually_ge_atTop 2] with n hn2 h0; linarith [hμ_pos n hn2]

/-- Block logarithmic linear asymptotic expansion
`log (phiHalfLineBlockClosedProd c k_{n-1} k_n (μ_n / k_n)) + c μ_n = o(μ_n)` under the block
growth conditions. -/
theorem log_phiHalfLineBlockClosedProd_add_mul_isLittleO {c : ℝ} (hc : 0 < c)
    {k : ℕ → ℕ} (hk_mono : StrictMonoOn k (Set.Ici 1)) (hk_pos : ∀ n ≥ 1, 1 ≤ k n)
    {μ : ℕ → ℝ} (hμ_pos : ∀ n ≥ 2, 0 < μ n) (hμ_top : Tendsto μ atTop atTop)
    (hμ_o : μ =o[atTop] (fun n : ℕ ↦ (k n : ℝ)))
    (hμ_prev : Tendsto (fun n ↦ (k (n - 1) : ℝ) * μ n / (k n : ℝ)) atTop (𝓝 0)) :
    (fun n : ℕ ↦
      Real.log (phiHalfLineBlockClosedProd c (k (n - 1)) (k n) (μ n / (k n : ℝ))) +
        c * μ n) =o[atTop] μ := by
  convert (log_phiHalfLineBlockClosedProd_sub_mul_log_cosh_isLittleO
    hc hk_mono hk_pos hμ_pos hμ_top hμ_o hμ_prev).add
    (neg_mul_log_cosh_sub_neg_mul_isLittleO c hμ_top) using 1
  ext n; ring

end Papers.arxiv_2610_36790
