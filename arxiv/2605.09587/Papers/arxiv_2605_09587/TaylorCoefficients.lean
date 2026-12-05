module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Biharmonic rotational surfaces
   in the four-dimensional Euclidean space are minimal", arXiv:2605.09587 (v1),
   https://arxiv.org/abs/2605.09587v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_09587/README.md.
-/

public import Papers.arxiv_2605_09587.Reparametrization

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Order Taylor Coefficients and Algebraic Elimination System

This module formalizes Claim `\ref{Clm:r}` and the Taylor-series coefficient equations of
Sections `\label{secB3}` and `\label{secB4}` in `arXiv:2605.09587v1`:

1. **Higher derivatives of $r(\tau)$ at $\tau = 0$ (`taylor_r_derivs`)**:
   exact polynomial expressions for $r^{(2)}(0), \dots, r^{(7)}(0)$ in terms of
   $r_0 = r(0)$, $r_1 = \dot{r}(0)$, $c_0 = c(0)$, and $c_1 = \dot{c}(0)$ derived from
   $\ddot{r} = r + c r^2$ and $\ddot{c} = c$.
2. **Higher derivatives of $x(\tau)$ and $y(\tau)$ at $\tau = 0$ (`taylor_xy_derivs`)**:
   exact formulas for $x^{(2)}(0), \dots, x^{(6)}(0)$ and $y^{(2)}(0), \dots, y^{(7)}(0)$
   when $a(\tau) = \alpha\tau$ and $b(\tau) = \beta$.
3. **Compatibility coefficient hierarchy (`compat_deriv_hierarchy`)**:
   the seven equations at orders $0, 1, 2, 3, 4, 5, 6$ obtained by differentiating
   $\alpha\tau\dot{x}(\tau) + \beta\dot{y}(\tau) + c(\tau)\dot{r}(\tau) = 0$ at $\tau = 0$.
4. **Case (VII) polynomial system (`polyE0`, `polyE2`, `polyE3`, `polyE4`, `polyE5`, `polyE6`,
   `caseVII_poly_system`)**: derivation of $E_0 = E_2 = E_3 = E_4 = E_5 = E_6 = 0$ in
   $A = \alpha^2 r_0^2$, $B = \beta^2 r_0^2$, $p = r_1/r_0$, $t = c_0 r_0$, $u = c_1 r_0$.

## Main declarations

- `Papers.arxiv_2605_09587.taylor_r_derivs`,
  `Papers.arxiv_2605_09587.taylor_xy_derivs`,
  `Papers.arxiv_2605_09587.compat_deriv_hierarchy`.
- `Papers.arxiv_2605_09587.polyE0`, `Papers.arxiv_2605_09587.polyE2`,
  `Papers.arxiv_2605_09587.polyE3`, `Papers.arxiv_2605_09587.polyE4`,
  `Papers.arxiv_2605_09587.polyE5`, `Papers.arxiv_2605_09587.polyE6`,
  `Papers.arxiv_2605_09587.caseVII_poly_system`.

## Source correspondence

- Sections `\label{secB3}` and `\label{secB4}`
  (`Biharmonic_rotational_surfaces_in_the_four-dimensional_Euclidean_space_are_minimal.tex`,
  lines 634–867): Claim `\ref{Clm:r}` (`\eqref{eq-r2}`, `\eqref{eq-r3}`), Taylor coefficients of
  $x$ and $y$, and `\eqref{eq:E0}`–`\eqref{eq:E5}` plus $E_6 = 0$.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2605_09587

/-! ### 1. General Leibniz rules for `iteratedDeriv` up to order 6 -/

private lemma iteratedDeriv_two_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    iteratedDeriv 2 f t = deriv (deriv f) t := by
  have _ := hf
  rw [iteratedDeriv_succ', iteratedDeriv_one]

private lemma iteratedDeriv_add_two (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 2) f t = iteratedDeriv k (iteratedDeriv 2 f) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, iteratedDeriv_succ, funext ih]
    exact congrFun (iteratedDeriv_succ (n := k) (f := iteratedDeriv 2 f)).symm t

private lemma iteratedDeriv_add_top {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u ↦ f u + g u) t = iteratedDeriv n f t + iteratedDeriv n g t :=
  iteratedDeriv_add (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))

private lemma iteratedDeriv_const_mul_top (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u ↦ c * f u) t = c * iteratedDeriv n f t :=
  iteratedDeriv_const_mul c (hf.contDiffAt.of_le (by simp))

private lemma iteratedDeriv_mul_top {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u ↦ f u * g u) t =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k f t * iteratedDeriv (n - k) g t := by
  change iteratedDeriv n (f * g) t = _
  rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))]

private lemma iteratedDeriv_id_mul_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv (n + 1) (fun u ↦ u * f u) 0 = (n + 1 : ℝ) * iteratedDeriv n f 0 := by
  rw [show (fun u ↦ u * f u) = fun u ↦ id u * f u from rfl,
    iteratedDeriv_mul_top contDiff_id hf (n + 1) 0, Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (id : ℝ → ℝ) 0 = 0 := rfl
  have h1 : iteratedDeriv 1 (id : ℝ → ℝ) 0 = 1 := by simp [iteratedDeriv_one]
  have hd_id : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by ext; simp
  have hd_one : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := by ext; simp
  have hhi : ∀ k ∈ Finset.range (n + 1),
      (((n + 1).choose (k + 1) : ℝ) * iteratedDeriv (k + 1) (id : ℝ → ℝ) 0 *
        iteratedDeriv (n + 1 - (k + 1)) f 0) =
      if k = 0 then (n + 1 : ℝ) * iteratedDeriv n f 0 else 0 := by
    intro k _
    rcases k with _ | k
    · simp [h1]
    · have hk2 : iteratedDeriv (k + 2) (id : ℝ → ℝ) 0 = 0 := by
        rw [iteratedDeriv_succ', hd_id, iteratedDeriv_succ', hd_one]
        simp
      simp [hk2]
  rw [Finset.sum_congr rfl hhi, Finset.sum_ite_eq']
  simp [h0]

/-! ### 2. Claim `\ref{Clm:r}`: higher Taylor derivatives of $r(\tau)$ at $\tau = 0$ -/

/-- **Claim `\ref{Clm:r}`**: exact formulas for $r^{(2)}(0), \dots, r^{(7)}(0)$ in terms of
$r_0 = r(0)$, $r_1 = \dot{r}(0)$, $c_0 = c(0)$, and $c_1 = \dot{c}(0)$. -/
theorem taylor_r_derivs (S : BiharmonicTauSystem) :
    let r₀ := S.r 0; let r₁ := deriv S.r 0; let c₀ := S.c 0; let c₁ := deriv S.c 0
    iteratedDeriv 2 S.r 0 = r₀ + c₀ * r₀ ^ 2 ∧
    iteratedDeriv 3 S.r 0 = r₁ + 2 * c₀ * r₀ * r₁ + c₁ * r₀ ^ 2 ∧
    iteratedDeriv 4 S.r 0 =
      r₀ + 4 * c₀ * r₀ ^ 2 + 2 * c₀ ^ 2 * r₀ ^ 3 + 2 * c₀ * r₁ ^ 2 + 4 * c₁ * r₀ * r₁ ∧
    iteratedDeriv 5 S.r 0 =
      r₁ + 16 * c₀ * r₀ * r₁ + 10 * c₀ ^ 2 * r₀ ^ 2 * r₁ +
        8 * c₀ * c₁ * r₀ ^ 3 + 8 * c₁ * r₀ ^ 2 + 6 * c₁ * r₁ ^ 2 ∧
    iteratedDeriv 6 S.r 0 =
      r₀ + 25 * c₀ * r₀ ^ 2 + 34 * c₀ ^ 2 * r₀ ^ 3 + 10 * c₀ ^ 3 * r₀ ^ 4 +
        22 * c₀ * r₁ ^ 2 + 20 * c₀ ^ 2 * r₀ * r₁ ^ 2 +
        44 * c₁ * r₀ * r₁ + 56 * c₀ * c₁ * r₀ ^ 2 * r₁ + 8 * c₁ ^ 2 * r₀ ^ 3 ∧
    iteratedDeriv 7 S.r 0 =
      r₁ + 138 * c₀ * r₀ * r₁ + 242 * c₀ ^ 2 * r₀ ^ 2 * r₁ + 80 * c₀ ^ 3 * r₀ ^ 3 * r₁ +
        69 * c₁ * r₀ ^ 2 + 184 * c₀ * c₁ * r₀ ^ 3 + 86 * c₀ ^ 2 * c₁ * r₀ ^ 4 +
        66 * c₁ * r₁ ^ 2 + 152 * c₀ * c₁ * r₀ * r₁ ^ 2 +
        80 * c₁ ^ 2 * r₀ ^ 2 * r₁ + 20 * c₀ ^ 2 * r₁ ^ 3 := by
  intro r₀ r₁ c₀ c₁
  have hr := S.contDiff_infty_r
  have hc := S.contDiff_infty_c
  have hc_step : ∀ k, iteratedDeriv (k + 2) S.c 0 = iteratedDeriv k S.c 0 := by
    intro k
    have heq : iteratedDeriv 2 S.c = S.c := funext fun t ↦ by
      rw [iteratedDeriv_two_eq hc t, S.ode_c t]
    rw [iteratedDeriv_add_two, heq]
  have hc0 : iteratedDeriv 0 S.c 0 = c₀ := rfl
  have hc1 : iteratedDeriv 1 S.c 0 = c₁ := by rw [iteratedDeriv_one]
  have hc2 : iteratedDeriv 2 S.c 0 = c₀ := hc_step 0
  have hc3 : iteratedDeriv 3 S.c 0 = c₁ := by rw [hc_step 1, hc1]
  have hc4 : iteratedDeriv 4 S.c 0 = c₀ := by rw [hc_step 2, hc2]
  have hc5 : iteratedDeriv 5 S.c 0 = c₁ := by rw [hc_step 3, hc3]
  have hr0 : iteratedDeriv 0 S.r 0 = r₀ := rfl
  have hr1 : iteratedDeriv 1 S.r 0 = r₁ := by rw [iteratedDeriv_one]
  have hr_step : ∀ k, iteratedDeriv (k + 2) S.r 0 =
      iteratedDeriv k S.r 0 +
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * iteratedDeriv j S.c 0 *
          (∑ m ∈ Finset.range (k - j + 1), ((k - j).choose m : ℝ) *
            iteratedDeriv m S.r 0 * iteratedDeriv (k - j - m) S.r 0) := by
    intro k
    have heq : iteratedDeriv 2 S.r = fun u ↦ S.r u + S.c u * (S.r u * S.r u) := funext fun t ↦ by
      rw [iteratedDeriv_two_eq hr t, S.ode_r t]; ring
    rw [iteratedDeriv_add_two, heq,
      iteratedDeriv_add_top hr (hc.mul (hr.mul hr)) k 0,
      iteratedDeriv_mul_top hc (hr.mul hr) k 0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_mul_top hr hr (k - j) 0]
  have hr2 : iteratedDeriv 2 S.r 0 = r₀ + c₀ * r₀ ^ 2 := by
    have h := hr_step 0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_self, Nat.cast_one, Nat.sub_zero, one_mul, hr0, hc0] at h
    linarith
  have hr3 : iteratedDeriv 3 S.r 0 = r₁ + 2 * c₀ * r₀ * r₁ + c₁ * r₀ ^ 2 := by
    have h := hr_step 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, hr0, hr1, hc0, hc1] at h
    norm_num at h
    linarith
  have hr4 : iteratedDeriv 4 S.r 0 =
      r₀ + 4 * c₀ * r₀ ^ 2 + 2 * c₀ ^ 2 * r₀ ^ 3 + 2 * c₀ * r₁ ^ 2 + 4 * c₁ * r₀ * r₁ := by
    have h := hr_step 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2, hc0, hc1, hc2] at h
    norm_num at h
    linarith
  have hr5 : iteratedDeriv 5 S.r 0 =
      r₁ + 16 * c₀ * r₀ * r₁ + 10 * c₀ ^ 2 * r₀ ^ 2 * r₁ +
        8 * c₀ * c₁ * r₀ ^ 3 + 8 * c₁ * r₀ ^ 2 + 6 * c₁ * r₁ ^ 2 := by
    have h := hr_step 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3] at h
    norm_num at h
    linarith
  have hr6 : iteratedDeriv 6 S.r 0 =
      r₀ + 25 * c₀ * r₀ ^ 2 + 34 * c₀ ^ 2 * r₀ ^ 3 + 10 * c₀ ^ 3 * r₀ ^ 4 +
        22 * c₀ * r₁ ^ 2 + 20 * c₀ ^ 2 * r₀ * r₁ ^ 2 +
        44 * c₁ * r₀ * r₁ + 56 * c₀ * c₁ * r₀ ^ 2 * r₁ + 8 * c₁ ^ 2 * r₀ ^ 3 := by
    have h := hr_step 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2, hr3, hr4, hc0, hc1, hc2, hc3, hc4] at h
    norm_num at h
    linarith
  have hr7 : iteratedDeriv 7 S.r 0 =
      r₁ + 138 * c₀ * r₀ * r₁ + 242 * c₀ ^ 2 * r₀ ^ 2 * r₁ + 80 * c₀ ^ 3 * r₀ ^ 3 * r₁ +
        69 * c₁ * r₀ ^ 2 + 184 * c₀ * c₁ * r₀ ^ 3 + 86 * c₀ ^ 2 * c₁ * r₀ ^ 4 +
        66 * c₁ * r₁ ^ 2 + 152 * c₀ * c₁ * r₀ * r₁ ^ 2 +
        80 * c₁ ^ 2 * r₀ ^ 2 * r₁ + 20 * c₀ ^ 2 * r₁ ^ 3 := by
    have h := hr_step 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2, hr3, hr4, hr5, hc0, hc1, hc2, hc3, hc4, hc5] at h
    norm_num at h
    linarith
  exact ⟨hr2, hr3, hr4, hr5, hr6, hr7⟩

/-! ### 3. Higher Taylor derivatives of $x(\tau)$ and $y(\tau)$ at $\tau = 0$ -/

/-- Exact Taylor derivative formulas for $x^{(2)}(0), \dots, x^{(6)}(0)$ and
$y^{(2)}(0), \dots, y^{(7)}(0)$ when $a(\tau) = \alpha\tau$ and $b(\tau) = \beta$. -/
theorem taylor_xy_derivs (S : BiharmonicTauSystem) {α β : ℝ}
    (ha : ∀ τ, S.a τ = α * τ) (hb : ∀ τ, S.b τ = β) :
    let r₀ := S.r 0; let r₁ := deriv S.r 0; let c₀ := S.c 0; let c₁ := deriv S.c 0
    (iteratedDeriv 2 S.x 0 = 0 ∧
     iteratedDeriv 3 S.x 0 = α * r₀ ^ 2 ∧
     iteratedDeriv 4 S.x 0 = 4 * α * r₀ * r₁ ∧
     iteratedDeriv 5 S.x 0 = 6 * α * r₁ ^ 2 + 6 * α * r₀ ^ 2 + 6 * α * c₀ * r₀ ^ 3 ∧
     iteratedDeriv 6 S.x 0 =
       32 * α * r₀ * r₁ + 40 * α * c₀ * r₀ ^ 2 * r₁ + 8 * α * c₁ * r₀ ^ 3) ∧
    (iteratedDeriv 2 S.y 0 = β * r₀ ^ 2 ∧
     iteratedDeriv 3 S.y 0 = 2 * β * r₀ * r₁ ∧
     iteratedDeriv 4 S.y 0 = 2 * β * r₁ ^ 2 + 2 * β * r₀ ^ 2 + 2 * β * c₀ * r₀ ^ 3 ∧
     iteratedDeriv 5 S.y 0 = 8 * β * r₀ * r₁ + 10 * β * c₀ * r₀ ^ 2 * r₁ + 2 * β * c₁ * r₀ ^ 3 ∧
     iteratedDeriv 6 S.y 0 =
       8 * β * r₀ ^ 2 + 20 * β * c₀ * r₀ ^ 3 + 10 * β * c₀ ^ 2 * r₀ ^ 4 +
         8 * β * r₁ ^ 2 + 20 * β * c₀ * r₀ * r₁ ^ 2 + 16 * β * c₁ * r₀ ^ 2 * r₁ ∧
     iteratedDeriv 7 S.y 0 =
       32 * β * r₀ * r₁ + 132 * β * c₀ * r₀ ^ 2 * r₁ + 36 * β * c₁ * r₀ ^ 3 +
         80 * β * c₀ ^ 2 * r₀ ^ 3 * r₁ + 36 * β * c₀ * c₁ * r₀ ^ 4 +
         20 * β * c₀ * r₁ ^ 3 + 52 * β * c₁ * r₀ * r₁ ^ 2) := by
  intro r₀ r₁ c₀ c₁
  have hx := S.contDiff_infty_x
  have hy := S.contDiff_infty_y
  have hr := S.contDiff_infty_r
  obtain ⟨hr2, hr3, hr4, hr5, _, _⟩ := taylor_r_derivs S
  have hr0 : iteratedDeriv 0 S.r 0 = r₀ := rfl
  have hr1 : iteratedDeriv 1 S.r 0 = r₁ := by rw [iteratedDeriv_one]
  -- r^2 derivatives at 0 for orders 0..5
  have hr2_sq : ∀ k, iteratedDeriv k (fun u ↦ S.r u * S.r u) 0 =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        iteratedDeriv j S.r 0 * iteratedDeriv (k - j) S.r 0 := fun k ↦
    iteratedDeriv_mul_top hr hr k 0
  have hsq0 : iteratedDeriv 0 (fun u ↦ S.r u * S.r u) 0 = r₀ ^ 2 := by
    simpa [hr0, sq] using hr2_sq 0
  have hsq1 : iteratedDeriv 1 (fun u ↦ S.r u * S.r u) 0 = 2 * r₀ * r₁ := by
    have h := hr2_sq 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      one_mul, hr0, hr1] at h
    linarith
  have hsq2 : iteratedDeriv 2 (fun u ↦ S.r u * S.r u) 0 =
      2 * r₁ ^ 2 + 2 * r₀ ^ 2 + 2 * c₀ * r₀ ^ 3 := by
    have h := hr2_sq 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2] at h
    norm_num at h; linarith
  have hsq3 : iteratedDeriv 3 (fun u ↦ S.r u * S.r u) 0 =
      8 * r₀ * r₁ + 10 * c₀ * r₀ ^ 2 * r₁ + 2 * c₁ * r₀ ^ 3 := by
    have h := hr2_sq 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2, hr3] at h
    norm_num at h; linarith
  have hsq4 : iteratedDeriv 4 (fun u ↦ S.r u * S.r u) 0 =
      8 * r₀ ^ 2 + 20 * c₀ * r₀ ^ 3 + 10 * c₀ ^ 2 * r₀ ^ 4 +
        8 * r₁ ^ 2 + 20 * c₀ * r₀ * r₁ ^ 2 + 16 * c₁ * r₀ ^ 2 * r₁ := by
    have h := hr2_sq 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2, hr3, hr4] at h
    norm_num at h; linarith
  have hsq5 : iteratedDeriv 5 (fun u ↦ S.r u * S.r u) 0 =
      32 * r₀ * r₁ + 132 * c₀ * r₀ ^ 2 * r₁ + 36 * c₁ * r₀ ^ 3 +
        80 * c₀ ^ 2 * r₀ ^ 3 * r₁ + 36 * c₀ * c₁ * r₀ ^ 4 +
        20 * c₀ * r₁ ^ 3 + 52 * c₁ * r₀ * r₁ ^ 2 := by
    have h := hr2_sq 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hr0, hr1, hr2, hr3, hr4, hr5] at h
    norm_num at h; linarith
  have hx_eq : iteratedDeriv 2 S.x = fun u ↦ α * (u * (S.r u * S.r u)) := funext fun t ↦ by
    rw [iteratedDeriv_two_eq hx t, S.ode_x t, ha t]; ring
  have hy_eq : iteratedDeriv 2 S.y = fun u ↦ β * (S.r u * S.r u) := funext fun t ↦ by
    rw [iteratedDeriv_two_eq hy t, S.ode_y t, hb t]; ring
  have hx2 : iteratedDeriv 2 S.x 0 = 0 := by rw [hx_eq]; simp
  have hid : ContDiff ℝ ∞ (fun u : ℝ ↦ u) := contDiff_id
  have hx3 : iteratedDeriv 3 S.x 0 = α * r₀ ^ 2 := by
    rw [iteratedDeriv_add_two S.x 1 0, hx_eq,
      iteratedDeriv_const_mul_top α (hid.mul (hr.mul hr)) 1 0,
      iteratedDeriv_id_mul_zero (hr.mul hr) 0, hsq0]; norm_num
  have hx4 : iteratedDeriv 4 S.x 0 = 4 * α * r₀ * r₁ := by
    rw [iteratedDeriv_add_two S.x 2 0, hx_eq,
      iteratedDeriv_const_mul_top α (hid.mul (hr.mul hr)) 2 0,
      iteratedDeriv_id_mul_zero (hr.mul hr) 1, hsq1]; norm_num; ring
  have hx5 : iteratedDeriv 5 S.x 0 = 6 * α * r₁ ^ 2 + 6 * α * r₀ ^ 2 + 6 * α * c₀ * r₀ ^ 3 := by
    rw [iteratedDeriv_add_two S.x 3 0, hx_eq,
      iteratedDeriv_const_mul_top α (hid.mul (hr.mul hr)) 3 0,
      iteratedDeriv_id_mul_zero (hr.mul hr) 2, hsq2]; norm_num; ring
  have hx6 : iteratedDeriv 6 S.x 0 =
      32 * α * r₀ * r₁ + 40 * α * c₀ * r₀ ^ 2 * r₁ + 8 * α * c₁ * r₀ ^ 3 := by
    rw [iteratedDeriv_add_two S.x 4 0, hx_eq,
      iteratedDeriv_const_mul_top α (hid.mul (hr.mul hr)) 4 0,
      iteratedDeriv_id_mul_zero (hr.mul hr) 3, hsq3]; norm_num; ring
  have hy2 : iteratedDeriv 2 S.y 0 = β * r₀ ^ 2 := by
    rw [hy_eq]; dsimp [r₀]; ring
  have hy3 : iteratedDeriv 3 S.y 0 = 2 * β * r₀ * r₁ := by
    rw [iteratedDeriv_add_two S.y 1 0, hy_eq,
      iteratedDeriv_const_mul_top β (hr.mul hr) 1 0, hsq1]; ring
  have hy4 : iteratedDeriv 4 S.y 0 = 2 * β * r₁ ^ 2 + 2 * β * r₀ ^ 2 + 2 * β * c₀ * r₀ ^ 3 := by
    rw [iteratedDeriv_add_two S.y 2 0, hy_eq,
      iteratedDeriv_const_mul_top β (hr.mul hr) 2 0, hsq2]; ring
  have hy5 : iteratedDeriv 5 S.y 0 =
      8 * β * r₀ * r₁ + 10 * β * c₀ * r₀ ^ 2 * r₁ + 2 * β * c₁ * r₀ ^ 3 := by
    rw [iteratedDeriv_add_two S.y 3 0, hy_eq,
      iteratedDeriv_const_mul_top β (hr.mul hr) 3 0, hsq3]; ring
  have hy6 : iteratedDeriv 6 S.y 0 =
      8 * β * r₀ ^ 2 + 20 * β * c₀ * r₀ ^ 3 + 10 * β * c₀ ^ 2 * r₀ ^ 4 +
        8 * β * r₁ ^ 2 + 20 * β * c₀ * r₀ * r₁ ^ 2 + 16 * β * c₁ * r₀ ^ 2 * r₁ := by
    rw [iteratedDeriv_add_two S.y 4 0, hy_eq,
      iteratedDeriv_const_mul_top β (hr.mul hr) 4 0, hsq4]; ring
  have hy7 : iteratedDeriv 7 S.y 0 =
      32 * β * r₀ * r₁ + 132 * β * c₀ * r₀ ^ 2 * r₁ + 36 * β * c₁ * r₀ ^ 3 +
        80 * β * c₀ ^ 2 * r₀ ^ 3 * r₁ + 36 * β * c₀ * c₁ * r₀ ^ 4 +
        20 * β * c₀ * r₁ ^ 3 + 52 * β * c₁ * r₀ * r₁ ^ 2 := by
    rw [iteratedDeriv_add_two S.y 5 0, hy_eq,
      iteratedDeriv_const_mul_top β (hr.mul hr) 5 0, hsq5]; ring
  exact ⟨⟨hx2, hx3, hx4, hx5, hx6⟩, ⟨hy2, hy3, hy4, hy5, hy6, hy7⟩⟩

/-! ### 4. Compatibility derivative hierarchy at $\tau = 0$ -/

/-- Differentiating $\alpha\tau\dot{x}(\tau) + \beta\dot{y}(\tau) + c(\tau)\dot{r}(\tau) = 0$
at $\tau = 0$ for orders $0, 1, 2, 3, 4, 5, 6$ yields seven exact polynomial relations in
$(\alpha, \beta, r_0, r_1, c_0, c_1, x_1, y_1)$. -/
theorem compat_deriv_hierarchy (S : BiharmonicTauSystem) {α β : ℝ}
    (ha : ∀ τ, S.a τ = α * τ) (hb : ∀ τ, S.b τ = β) :
    let r₀ := S.r 0; let r₁ := deriv S.r 0; let c₀ := S.c 0; let c₁ := deriv S.c 0
    let x₁ := deriv S.x 0; let y₁ := deriv S.y 0
    (β * y₁ + c₀ * r₁ = 0) ∧
    (α * x₁ + β ^ 2 * r₀ ^ 2 + c₀ ^ 2 * r₀ ^ 2 + c₀ * r₀ + c₁ * r₁ = 0) ∧
    (2 * β ^ 2 * r₀ * r₁ + 3 * c₀ * c₁ * r₀ ^ 2 + 2 * c₀ ^ 2 * r₀ * r₁ +
      2 * c₁ * r₀ + 2 * c₀ * r₁ = 0) ∧
    (3 * α ^ 2 * r₀ ^ 2 + 2 * β ^ 2 * c₀ * r₀ ^ 3 + 2 * β ^ 2 * r₀ ^ 2 + 2 * β ^ 2 * r₁ ^ 2 +
      2 * c₀ ^ 3 * r₀ ^ 3 + 7 * c₀ ^ 2 * r₀ ^ 2 + 3 * c₁ ^ 2 * r₀ ^ 2 +
      10 * c₀ * c₁ * r₀ * r₁ + 4 * c₀ * r₀ + 2 * c₀ ^ 2 * r₁ ^ 2 + 4 * c₁ * r₁ = 0) ∧
    (16 * α ^ 2 * r₀ * r₁ + 2 * β ^ 2 * c₁ * r₀ ^ 3 + 10 * β ^ 2 * c₀ * r₀ ^ 2 * r₁ +
      8 * β ^ 2 * r₀ * r₁ + 16 * c₀ ^ 2 * c₁ * r₀ ^ 3 + 10 * c₀ ^ 3 * r₀ ^ 2 * r₁ +
      34 * c₀ * c₁ * r₀ ^ 2 + 28 * c₀ ^ 2 * r₀ * r₁ + 16 * c₁ ^ 2 * r₀ * r₁ +
      8 * c₁ * r₀ + 14 * c₀ * c₁ * r₁ ^ 2 + 8 * c₀ * r₁ = 0) ∧
    (30 * α ^ 2 * c₀ * r₀ ^ 3 + 30 * α ^ 2 * r₀ ^ 2 + 30 * α ^ 2 * r₁ ^ 2 +
      10 * β ^ 2 * c₀ ^ 2 * r₀ ^ 4 + 20 * β ^ 2 * c₀ * r₀ ^ 3 + 16 * β ^ 2 * c₁ * r₀ ^ 2 * r₁ +
      8 * β ^ 2 * r₀ ^ 2 + 20 * β ^ 2 * c₀ * r₀ * r₁ ^ 2 + 8 * β ^ 2 * r₁ ^ 2 +
      10 * c₀ ^ 4 * r₀ ^ 4 + 54 * c₀ ^ 3 * r₀ ^ 3 + 48 * c₀ * c₁ ^ 2 * r₀ ^ 3 +
      106 * c₀ ^ 2 * c₁ * r₀ ^ 2 * r₁ + 70 * c₀ ^ 2 * r₀ ^ 2 + 50 * c₁ ^ 2 * r₀ ^ 2 +
      20 * c₀ ^ 3 * r₀ * r₁ ^ 2 + 184 * c₀ * c₁ * r₀ * r₁ + 16 * c₀ * r₀ +
      42 * c₀ ^ 2 * r₁ ^ 2 + 30 * c₁ ^ 2 * r₁ ^ 2 + 16 * c₁ * r₁ = 0) ∧
    (48 * α ^ 2 * c₁ * r₀ ^ 3 + 240 * α ^ 2 * c₀ * r₀ ^ 2 * r₁ + 192 * α ^ 2 * r₀ * r₁ +
      36 * β ^ 2 * c₀ * c₁ * r₀ ^ 4 + 80 * β ^ 2 * c₀ ^ 2 * r₀ ^ 3 * r₁ +
      36 * β ^ 2 * c₁ * r₀ ^ 3 + 132 * β ^ 2 * c₀ * r₀ ^ 2 * r₁ +
      52 * β ^ 2 * c₁ * r₀ * r₁ ^ 2 + 32 * β ^ 2 * r₀ * r₁ + 20 * β ^ 2 * c₀ * r₁ ^ 3 +
      146 * c₀ ^ 3 * c₁ * r₀ ^ 4 + 80 * c₀ ^ 4 * r₀ ^ 3 * r₁ + 548 * c₀ ^ 2 * c₁ * r₀ ^ 3 +
      48 * c₁ ^ 3 * r₀ ^ 3 + 392 * c₀ ^ 3 * r₀ ^ 2 * r₁ + 416 * c₀ * c₁ ^ 2 * r₀ ^ 2 * r₁ +
      440 * c₀ * c₁ * r₀ ^ 2 + 272 * c₀ ^ 2 * c₁ * r₀ * r₁ ^ 2 + 408 * c₀ ^ 2 * r₀ * r₁ +
      344 * c₁ ^ 2 * r₀ * r₁ + 32 * c₁ * r₀ + 20 * c₀ ^ 3 * r₁ ^ 3 +
      328 * c₀ * c₁ * r₁ ^ 2 + 32 * c₀ * r₁ = 0) := by
  intro r₀ r₁ c₀ c₁ x₁ y₁
  have hx := S.contDiff_infty_x
  have hy := S.contDiff_infty_y
  have hr := S.contDiff_infty_r
  have hc := S.contDiff_infty_c
  obtain ⟨hr2, hr3, hr4, hr5, hr6, hr7⟩ := taylor_r_derivs S
  obtain ⟨⟨hx2, hx3, hx4, hx5, hx6⟩, ⟨hy2, hy3, hy4, hy5, hy6, hy7⟩⟩ :=
    taylor_xy_derivs S ha hb
  have hc_step : ∀ k, iteratedDeriv (k + 2) S.c 0 = iteratedDeriv k S.c 0 := by
    intro k
    have heq : iteratedDeriv 2 S.c = S.c := funext fun t ↦ by
      rw [iteratedDeriv_two_eq hc t, S.ode_c t]
    rw [iteratedDeriv_add_two, heq]
  have hc0 : iteratedDeriv 0 S.c 0 = c₀ := rfl
  have hc1 : iteratedDeriv 1 S.c 0 = c₁ := by rw [iteratedDeriv_one]
  have hc2 : iteratedDeriv 2 S.c 0 = c₀ := hc_step 0
  have hc3 : iteratedDeriv 3 S.c 0 = c₁ := by rw [hc_step 1, hc1]
  have hc4 : iteratedDeriv 4 S.c 0 = c₀ := by rw [hc_step 2, hc2]
  have hc5 : iteratedDeriv 5 S.c 0 = c₁ := by rw [hc_step 3, hc3]
  have hc6 : iteratedDeriv 6 S.c 0 = c₀ := by rw [hc_step 4, hc4]
  have hd_r : ∀ k, iteratedDeriv k (deriv S.r) 0 = iteratedDeriv (k + 1) S.r 0 := fun k ↦ by
    rw [iteratedDeriv_succ']
  have hd_x : ∀ k, iteratedDeriv k (deriv S.x) 0 = iteratedDeriv (k + 1) S.x 0 := fun k ↦ by
    rw [iteratedDeriv_succ']
  have hd_y : ∀ k, iteratedDeriv k (deriv S.y) 0 = iteratedDeriv (k + 1) S.y 0 := fun k ↦ by
    rw [iteratedDeriv_succ']
  have hdx1 : iteratedDeriv 0 (deriv S.x) 0 = x₁ := rfl
  have hdy1 : iteratedDeriv 0 (deriv S.y) 0 = y₁ := rfl
  have hdr1 : iteratedDeriv 0 (deriv S.r) 0 = r₁ := rfl
  have hdx_top : ContDiff ℝ ∞ (deriv S.x) := (contDiff_succ_iff_deriv.mp hx).2.2
  have hdy_top : ContDiff ℝ ∞ (deriv S.y) := (contDiff_succ_iff_deriv.mp hy).2.2
  have hdr_top : ContDiff ℝ ∞ (deriv S.r) := (contDiff_succ_iff_deriv.mp hr).2.2
  have hid_top : ContDiff ℝ ∞ (fun u : ℝ ↦ u) := contDiff_id
  let compFn : ℝ → ℝ := fun u ↦ α * (u * deriv S.x u) + β * deriv S.y u + S.c u * deriv S.r u
  have hcomp_zero : ∀ u, compFn u = 0 := fun u ↦ by
    have := S.comp_eq u; rw [ha u, hb u] at this; dsimp [compFn]; linarith
  have hcomp_deriv : ∀ n, iteratedDeriv n compFn 0 = 0 := by
    intro n
    have heq : compFn = fun _ ↦ (0 : ℝ) := funext hcomp_zero
    rw [heq]; simp
  have hcomp_expand : ∀ n,
      α * iteratedDeriv n (fun u ↦ u * deriv S.x u) 0 +
        β * iteratedDeriv n (deriv S.y) 0 +
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          iteratedDeriv j S.c 0 * iteratedDeriv (n - j) (deriv S.r) 0 = 0 := by
    intro n
    have h0 := hcomp_deriv n
    dsimp [compFn] at h0
    rw [iteratedDeriv_add_top ((contDiff_const.mul (hid_top.mul hdx_top)).add
        (contDiff_const.mul hdy_top)) (hc.mul hdr_top) n 0,
      iteratedDeriv_add_top (contDiff_const.mul (hid_top.mul hdx_top))
        (contDiff_const.mul hdy_top) n 0,
      iteratedDeriv_const_mul_top α (hid_top.mul hdx_top) n 0,
      iteratedDeriv_const_mul_top β hdy_top n 0,
      iteratedDeriv_mul_top hc hdr_top n 0] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hcomp_expand 0
    simp only [iteratedDeriv_zero, zero_mul, mul_zero, zero_add, Finset.range_one,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one, Nat.sub_zero, one_mul, hdy1, hdr1] at h
    exact h
  · have h := hcomp_expand 1
    rw [iteratedDeriv_id_mul_zero hdx_top 0] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      hdx1, hd_y, hd_r, hy2, hr2, hc0, hc1] at h
    norm_num at h; linarith
  · have h := hcomp_expand 2
    rw [iteratedDeriv_id_mul_zero hdx_top 1] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hd_x, hd_y, hd_r, hx2, hy3, hr2, hr3, hc0, hc1, hc2] at h
    norm_num at h; linarith
  · have h := hcomp_expand 3
    rw [iteratedDeriv_id_mul_zero hdx_top 2] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hd_x, hd_y, hd_r, hx3, hy4, hr2, hr3, hr4, hc0, hc1, hc2,
      hc3] at h
    norm_num at h; linarith
  · have h := hcomp_expand 4
    rw [iteratedDeriv_id_mul_zero hdx_top 3] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hd_x, hd_y, hd_r, hx4, hy5, hr2, hr3, hr4, hr5, hc0, hc1,
      hc2, hc3, hc4] at h
    norm_num at h; linarith
  · have h := hcomp_expand 5
    rw [iteratedDeriv_id_mul_zero hdx_top 4] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hd_x, hd_y, hd_r, hx5, hy6, hr2, hr3, hr4, hr5, hr6,
      hc0, hc1, hc2, hc3, hc4, hc5] at h
    norm_num at h; linarith
  · have h := hcomp_expand 6
    rw [iteratedDeriv_id_mul_zero hdx_top 5] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_succ,
      Nat.sub_zero, Nat.sub_self, hd_x, hd_y, hd_r, hx6, hy7, hr2, hr3, hr4, hr5, hr6, hr7,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6] at h
    norm_num at h; linarith

/-! ### 5. The six polynomials $E_0, E_2, E_3, E_4, E_5, E_6$ of Case (VII) -/

/-- Polynomial $E_0(A, B, u, p, t) := B(B + p u + t + t^2)^2 + A p^2 (B + t^2) - A B$
(`\eqref{eq:E0}`). -/
def polyE0 (A B u p t : ℝ) : ℝ :=
  B * (B + p * u + t + t ^ 2) ^ 2 + A * p ^ 2 * (B + t ^ 2) - A * B

/-- Polynomial $E_2(A, B, u, p, t) := 2 B p + 2 p t^2 + 2 p t + 3 t u + 2 u$
(`\eqref{eq:E2}`). -/
def polyE2 (_A B u p t : ℝ) : ℝ :=
  2 * B * p + 2 * p * t ^ 2 + 2 * p * t + 3 * t * u + 2 * u

/-- Polynomial $E_3(A, B, u, p, t)$ (`\eqref{eq:E3}`). -/
def polyE3 (A B u p t : ℝ) : ℝ :=
  3 * A + 2 * B * p ^ 2 + 2 * B * t + 2 * B + 2 * p ^ 2 * t ^ 2 +
    10 * p * t * u + 4 * p * u + 2 * t ^ 3 + 7 * t ^ 2 + 4 * t + 3 * u ^ 2

/-- Polynomial $E_4(A, B, u, p, t)$ (`\eqref{eq:E4}`). -/
def polyE4 (A B u p t : ℝ) : ℝ :=
  8 * A * p + 5 * B * p * t + 4 * B * p + B * u + 7 * p ^ 2 * t * u +
    5 * p * t ^ 3 + 14 * p * t ^ 2 + 4 * p * t + 8 * p * u ^ 2 +
    8 * t ^ 2 * u + 17 * t * u + 4 * u

/-- Polynomial $E_5(A, B, u, p, t)$ (`\eqref{eq:E5}`). -/
def polyE5 (A B u p t : ℝ) : ℝ :=
  15 * A * p ^ 2 + 15 * A * t + 15 * A + 10 * B * p ^ 2 * t + 4 * B * p ^ 2 + 8 * B * p * u +
    5 * B * t ^ 2 + 10 * B * t + 4 * B + 10 * p ^ 2 * t ^ 3 + 21 * p ^ 2 * t ^ 2 +
    15 * p ^ 2 * u ^ 2 + 53 * p * t ^ 2 * u + 92 * p * t * u + 8 * p * u +
    5 * t ^ 4 + 27 * t ^ 3 + 35 * t ^ 2 + 24 * t * u ^ 2 + 8 * t + 25 * u ^ 2

/-- Polynomial $E_6(A, B, u, p, t)$ (Case (VII), order 6). -/
def polyE6 (A B u p t : ℝ) : ℝ :=
  120 * A * p * t + 96 * A * p + 24 * A * u + 10 * B * p ^ 3 * t +
    26 * B * p ^ 2 * u + 40 * B * p * t ^ 2 + 66 * B * p * t + 16 * B * p +
    18 * B * t * u + 18 * B * u + 10 * p ^ 3 * t ^ 3 + 136 * p ^ 2 * t ^ 2 * u +
    164 * p ^ 2 * t * u + 40 * p * t ^ 4 + 196 * p * t ^ 3 + 204 * p * t ^ 2 +
    208 * p * t * u ^ 2 + 16 * p * t + 172 * p * u ^ 2 +
    73 * t ^ 3 * u + 274 * t ^ 2 * u + 220 * t * u + 24 * u ^ 3 + 16 * u

@[simp] theorem polyE0_apply (A B u p t : ℝ) :
    polyE0 A B u p t = B * (B + p * u + t + t ^ 2) ^ 2 + A * p ^ 2 * (B + t ^ 2) - A * B := rfl

@[simp] theorem polyE2_apply (A B u p t : ℝ) :
    polyE2 A B u p t = 2 * B * p + 2 * p * t ^ 2 + 2 * p * t + 3 * t * u + 2 * u := rfl

@[simp] theorem polyE3_apply (A B u p t : ℝ) :
    polyE3 A B u p t = 3 * A + 2 * B * p ^ 2 + 2 * B * t + 2 * B + 2 * p ^ 2 * t ^ 2 +
      10 * p * t * u + 4 * p * u + 2 * t ^ 3 + 7 * t ^ 2 + 4 * t + 3 * u ^ 2 := rfl

@[simp] theorem polyE4_apply (A B u p t : ℝ) :
    polyE4 A B u p t = 8 * A * p + 5 * B * p * t + 4 * B * p + B * u + 7 * p ^ 2 * t * u +
      5 * p * t ^ 3 + 14 * p * t ^ 2 + 4 * p * t + 8 * p * u ^ 2 +
      8 * t ^ 2 * u + 17 * t * u + 4 * u := rfl

@[simp] theorem polyE5_apply (A B u p t : ℝ) :
    polyE5 A B u p t = 15 * A * p ^ 2 + 15 * A * t + 15 * A + 10 * B * p ^ 2 * t + 4 * B * p ^ 2 +
      8 * B * p * u + 5 * B * t ^ 2 + 10 * B * t + 4 * B + 10 * p ^ 2 * t ^ 3 +
      21 * p ^ 2 * t ^ 2 + 15 * p ^ 2 * u ^ 2 + 53 * p * t ^ 2 * u + 92 * p * t * u +
      8 * p * u + 5 * t ^ 4 + 27 * t ^ 3 + 35 * t ^ 2 + 24 * t * u ^ 2 + 8 * t + 25 * u ^ 2 := rfl

@[simp] theorem polyE6_apply (A B u p t : ℝ) :
    polyE6 A B u p t = 120 * A * p * t + 96 * A * p + 24 * A * u + 10 * B * p ^ 3 * t +
      26 * B * p ^ 2 * u + 40 * B * p * t ^ 2 + 66 * B * p * t + 16 * B * p +
      18 * B * t * u + 18 * B * u + 10 * p ^ 3 * t ^ 3 + 136 * p ^ 2 * t ^ 2 * u +
      164 * p ^ 2 * t * u + 40 * p * t ^ 4 + 196 * p * t ^ 3 + 204 * p * t ^ 2 +
      208 * p * t * u ^ 2 + 16 * p * t + 172 * p * u ^ 2 +
      73 * t ^ 3 * u + 274 * t ^ 2 * u + 220 * t * u + 24 * u ^ 3 + 16 * u := rfl

/-- **Case (VII) polynomial system**: setting $A = \alpha^2 r_0^2$, $B = \beta^2 r_0^2$,
$p = r_1/r_0$, $t = c_0 r_0$, and $u = c_1 r_0$, the parameters
$(A, B, u, p, t)$ satisfy $E_0 = E_2 = E_3 = E_4 = E_5 = E_6 = 0$. -/
theorem caseVII_poly_system (S : BiharmonicTauSystem) {α β : ℝ}
    (ha : ∀ τ, S.a τ = α * τ) (hb : ∀ τ, S.b τ = β) :
    let r₀ := S.r 0; let r₁ := deriv S.r 0; let c₀ := S.c 0; let c₁ := deriv S.c 0
    let A := α ^ 2 * r₀ ^ 2; let B := β ^ 2 * r₀ ^ 2
    let p := r₁ / r₀; let t := c₀ * r₀; let u := c₁ * r₀
    polyE0 A B u p t = 0 ∧ polyE2 A B u p t = 0 ∧ polyE3 A B u p t = 0 ∧
    polyE4 A B u p t = 0 ∧ polyE5 A B u p t = 0 ∧ polyE6 A B u p t = 0 := by
  intro r₀ r₁ c₀ c₁ A B p t u
  have hr₀ : r₀ ≠ 0 := S.ne_zero_r 0
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := compat_deriv_hierarchy S ha hb
  have harc := S.arc_eq 0
  set x₁ := deriv S.x 0; set y₁ := deriv S.y 0
  change x₁ ^ 2 + y₁ ^ 2 + r₁ ^ 2 = r₀ ^ 2 at harc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- E0 = 0 from hc0, hc1, and harc
    dsimp [polyE0, A, B, p, t, u]
    field_simp [hr₀]
    -- Multiply harc by α^2 * β^2 * r₀^2 and substitute β*y₁ = -c₀*r₁ and α*x₁ = -(...)
    have h1 : β * y₁ = -(c₀ * r₁) := by linarith
    have h2 : α * x₁ = -(β ^ 2 * r₀ ^ 2 + c₀ ^ 2 * r₀ ^ 2 + c₀ * r₀ + c₁ * r₁) := by linarith
    calc r₀ ^ 2 *
          (β ^ 2 * (β ^ 2 * r₀ ^ 2 + r₁ * c₁ + r₀ * c₀ + r₀ ^ 2 * c₀ ^ 2) ^ 2 +
            r₁ ^ 2 * α ^ 2 * (β ^ 2 + c₀ ^ 2) - β ^ 2 * r₀ ^ 2 * α ^ 2)
      _ = r₀ ^ 2 * (β ^ 2 * (α * x₁) ^ 2 + α ^ 2 * (β * y₁) ^ 2 +
            α ^ 2 * β ^ 2 * r₁ ^ 2 - α ^ 2 * β ^ 2 * r₀ ^ 2) := by rw [h1, h2]; ring
      _ = α ^ 2 * β ^ 2 * r₀ ^ 2 * (x₁ ^ 2 + y₁ ^ 2 + r₁ ^ 2 - r₀ ^ 2) := by ring
      _ = 0 := by rw [harc]; ring
  · dsimp [polyE2, A, B, p, t, u]; field_simp [hr₀]; linear_combination hc2
  · dsimp [polyE3, A, B, p, t, u]; field_simp [hr₀]; linear_combination hc3
  · dsimp [polyE4, A, B, p, t, u]; field_simp [hr₀]; linear_combination (1 / 2 : ℝ) * hc4
  · dsimp [polyE5, A, B, p, t, u]; field_simp [hr₀]; linear_combination (1 / 2 : ℝ) * hc5
  · dsimp [polyE6, A, B, p, t, u]; field_simp [hr₀]; linear_combination (1 / 2 : ℝ) * hc6

end Papers.arxiv_2605_09587
