module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A fixed-point iteration
   method for the number Pi with arbitrary odd order of convergence based on the sine function",
   arXiv:2603.15680 (v1), https://arxiv.org/abs/2603.15680. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15680.Convergence

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Practical Fixed-Point Iteration Scheme, Termination Criterion, and Specializations

Formalizes the index-shifted recurrence, termination criterion and a posteriori error bound, and
the closed-form formulas and asymptotic error constants for the $P = 1$ (cubic, order $3$) and
$P = 4$ (nonic, order $9$) specializations.

## Main declarations

- `Papers.arxiv_2603_15680.shiftedIterate`: the index-shifted iteration sequence $x_n$ where
  $n$ counts the number of completed iteration steps.
- `Papers.arxiv_2603_15680.shiftedIterate_eq_iterate`: equivalence
  $x_n = S_P^{[n]}(x_0)$.
- `Papers.arxiv_2603_15680.exists_shiftedIterate_diff_lt`: eventual satisfaction of the
  termination criterion $|x_{n+1} - x_n| < \varepsilon$ for every $\varepsilon > 0$.
- `Papers.arxiv_2603_15680.abs_sub_pi_le_of_step_diff`: a posteriori error bound
  $|x - \pi| \le 2 |S_P(x) - x|$ on the contraction neighborhood.
- `Papers.arxiv_2603_15680.fixedPointFun_one`,
  `Papers.arxiv_2603_15680.asymptoticErrorConst_one`: closed-form map $S_1(x) = x + \sin(x)$
  and asymptotic error constant $1/6$ for order $3$.
- `Papers.arxiv_2603_15680.fixedPointFun_four`,
  `Papers.arxiv_2603_15680.asymptoticErrorConst_four`: closed-form map
  $S_4(x) = x + \sin(x) + \frac{1}{6}\sin(x)^3 + \frac{3}{40}\sin(x)^5 + \frac{5}{112}\sin(x)^7$
  and asymptotic error constant $35/1152$ for order $9$.

## Source correspondence

Formalizes Section 3 (index-shifted recurrence and stopping criterion
$|x_n - x_{n-1}| < \varepsilon$), Section 3.1 ($P = 1$ cubic scheme $S_1(x) = x + \sin(x)$),
and Section 3.2 ($P = 4$ nonic scheme $S_4(x)$ with coefficients
$c_1 = 1, c_2 = 1/6, c_3 = 3/40, c_4 = 5/112$) of Alois Schiessl, *A fixed-point iteration method
for the number Pi with arbitrary odd order of convergence based on the sine function*
(`arXiv:2603.15680v1`).
-/

public section

namespace Papers.arxiv_2603_15680

open Filter Set Topology

/-- Index-shifted iteration sequence $x_0, x_1, x_2, \dots$ where $n$ equals the iteration count:
$x_n = x_{n-1} + \sum_{k=1}^{P} c_k \sin(x_{n-1})^{2k-1}$. -/
noncomputable def shiftedIterate (P : ℕ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
      shiftedIterate P x₀ n +
        ∑ k ∈ Finset.Icc 1 P, coeff k * Real.sin (shiftedIterate P x₀ n) ^ (2 * k - 1)

@[simp]
theorem shiftedIterate_zero (P : ℕ) (x₀ : ℝ) : shiftedIterate P x₀ 0 = x₀ := by
  simp [shiftedIterate]

theorem shiftedIterate_succ (P : ℕ) (x₀ : ℝ) (n : ℕ) :
    shiftedIterate P x₀ (n + 1) = fixedPointFun P (shiftedIterate P x₀ n) := by
  rw [fixedPointFun_def]
  simp [shiftedIterate]

/-- Equivalence between the index-shifted recurrence `shiftedIterate P x₀ n` and $n$-fold
composition `(fixedPointFun P)^[n] x₀`. -/
theorem shiftedIterate_eq_iterate (P : ℕ) (x₀ : ℝ) (n : ℕ) :
    shiftedIterate P x₀ n = (fixedPointFun P)^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shiftedIterate_succ, ih, Function.iterate_succ_apply']

/-- Eventual satisfaction of the termination criterion $|x_{n+1} - x_n| < \varepsilon$ for every
$\varepsilon > 0$ when $x_0$ lies in the convergence neighborhood of $\pi$. -/
theorem exists_shiftedIterate_diff_lt {P : ℕ} (hP : 1 ≤ P) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - Real.pi| ≤ δ → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        |shiftedIterate P x₀ (n + 1) - shiftedIterate P x₀ n| < ε := by
  obtain ⟨δ, hδ_pos, hconv⟩ := iterate_fixedPointFun_tendsto_pi hP
  refine ⟨δ, hδ_pos, fun x₀ hx₀ ε hε => ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ => shiftedIterate P x₀ n) Filter.atTop (nhds Real.pi) := by
    simpa only [shiftedIterate_eq_iterate] using (hconv x₀ hx₀).1
  have hdiff_tend :
      Filter.Tendsto (fun n : ℕ => shiftedIterate P x₀ (n + 1) - shiftedIterate P x₀ n)
        Filter.atTop (nhds 0) := by
    simpa using (htend.comp (Filter.tendsto_add_atTop_nat 1)).sub htend
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      |shiftedIterate P x₀ (n + 1) - shiftedIterate P x₀ n| < ε := by
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hdiff_tend
    simpa only [Real.norm_eq_abs] using hnorm.eventually (gt_mem_nhds hε)
  exact Filter.eventually_atTop.mp hev

/-- A posteriori error bound on a $(1/2)$-contraction neighborhood $[\pi - \delta, \pi + \delta]$:
the distance $|x - \pi|$ is bounded by $2 |S_P(x) - x|$. -/
theorem abs_sub_pi_le_of_step_diff {P : ℕ} {δ x : ℝ}
    (hderiv : ∀ y ∈ Set.Icc (Real.pi - δ) (Real.pi + δ), |deriv (fixedPointFun P) y| ≤ 1 / 2)
    (hx : x ∈ Set.Icc (Real.pi - δ) (Real.pi + δ)) :
    |x - Real.pi| ≤ 2 * |fixedPointFun P x - x| := by
  have hdiff : ∀ z ∈ Set.Icc (Real.pi - δ) (Real.pi + δ),
      DifferentiableAt ℝ (fixedPointFun P) z :=
    fun z _ => ((contDiff_fixedPointFun P).differentiable (by simp)) z
  have hbound : ∀ z ∈ Set.Icc (Real.pi - δ) (Real.pi + δ),
      ‖deriv (fixedPointFun P) z‖ ≤ 1 / 2 := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact hderiv z hz
  have hpi_mem : Real.pi ∈ Set.Icc (Real.pi - δ) (Real.pi + δ) := by
    rw [Set.mem_Icc] at hx ⊢
    constructor <;> linarith
  have hmv := (convex_Icc (Real.pi - δ) (Real.pi + δ)).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound hpi_mem hx
  rw [fixedPointFun_pi, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have htri : |x - Real.pi| ≤ |fixedPointFun P x - x| + |fixedPointFun P x - Real.pi| := by
    calc
      |x - Real.pi| = |(x - fixedPointFun P x) + (fixedPointFun P x - Real.pi)| := by ring_nf
      _ ≤ |x - fixedPointFun P x| + |fixedPointFun P x - Real.pi| := abs_add_le _ _
      _ = |fixedPointFun P x - x| + |fixedPointFun P x - Real.pi| := by rw [abs_sub_comm]
  linarith

/-- Closed-form fixed-point map for $P = 1$ (Section 3.1): $S_1(x) = x + \sin(x)$. -/
theorem fixedPointFun_one (x : ℝ) : fixedPointFun 1 x = x + Real.sin x := by
  rw [fixedPointFun_def]
  simp [coeff_one]

/-- Step recurrence for $P = 1$ (Section 3.1): $x_{n+1} = x_n + \sin(x_n)$. -/
theorem shiftedIterate_one_succ (x₀ : ℝ) (n : ℕ) :
    shiftedIterate 1 x₀ (n + 1) = shiftedIterate 1 x₀ n + Real.sin (shiftedIterate 1 x₀ n) := by
  rw [shiftedIterate_succ, fixedPointFun_one]

/-- Asymptotic error constant for $P = 1$ (cubic convergence, order $3$): $1/6$. -/
theorem asymptoticErrorConst_one : asymptoticErrorConst 1 = 1 / 6 := by
  rw [asymptoticErrorConst_def, oddProd_def]
  norm_num [Nat.factorial]

/-- Closed-form fixed-point map for $P = 4$ (Section 3.2):
$S_4(x) = x + \sin(x) + \frac{1}{6}\sin(x)^3 + \frac{3}{40}\sin(x)^5 + \frac{5}{112}\sin(x)^7$. -/
theorem fixedPointFun_four (x : ℝ) :
    fixedPointFun 4 x =
      x + Real.sin x + (1 / 6) * Real.sin x ^ 3 + (3 / 40) * Real.sin x ^ 5 +
        (5 / 112) * Real.sin x ^ 7 := by
  rw [fixedPointFun_def]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, coeff_one, coeff_two,
    coeff_three, coeff_four]
  norm_num
  ring

/-- Asymptotic error constant for $P = 4$ (nonic convergence, order $9$): $35/1152$. -/
theorem asymptoticErrorConst_four : asymptoticErrorConst 4 = 35 / 1152 := by
  rw [asymptoticErrorConst_def, oddProd_def]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  norm_num [Nat.factorial]

end Papers.arxiv_2603_15680

end
